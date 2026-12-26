#!/usr/bin/env ruby
# register.rb - proofgraph register instrument, ported from rubygraph's
# bin/register.rb (v1.2 logic, byte-for-byte in behavior): append-only,
# hash-chained writer and recompute-verifier. Corrections are NEW
# ENTRIES, never edits.

require "digest"
require "fileutils"
require "json"
require "time"

def last_hash(path)
  return "GENESIS" unless File.exist?(path)
  File.foreach(path).map { |l| JSON.parse(l).fetch("hash") }.last
end

def register_append(path, type, payload)
  # correction 67: mkdir_p the register's own dirname (File.open("a")
  # does not create the directory; this exact lesson is forthgraph's
  # correction 5, which the port failed to carry).
  FileUtils.mkdir_p(File.dirname(path))
  entry = {
    "ts" => Time.now.utc.iso8601,
    "type" => type,            # "prereg" | "run" | "verdict" | "correction" | "note"
    "payload" => payload,
  }
  entry["prev"] = last_hash(path)
  entry["hash"] = Digest::SHA256.hexdigest(JSON.generate(entry))
  File.open(path, "a") { |f| f.puts JSON.generate(entry) }
  entry["hash"]
end

def register_verify(path)
  return [false, 0, "absent"] unless File.exist?(path)
  prev = "GENESIS"
  n = 0
  File.foreach(path) do |line|
    e = JSON.parse(line)
    recomputed = e.delete("hash")
    return [false, n, "hash mismatch"] unless
      Digest::SHA256.hexdigest(JSON.generate(e)) == recomputed
    return [false, n, "chain break"] unless e["prev"] == prev
    prev = recomputed
    n += 1
  end
  [true, n, "ok"]
end

if $PROGRAM_NAME == __FILE__
  path = ENV.fetch("PROOFGRAPH_REGISTER",
                   File.join("register", "proofgraph.jsonl"))
  case ARGV[0]
  when "verify" then puts "register verify: #{register_verify(path).inspect}"
  when "append" then puts register_append(path, ARGV[1], JSON.parse(ARGV[2]))
  else abort "usage: register.rb verify | append <type> <json-payload>"
  end
end
