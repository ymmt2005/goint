module github.com/ymmt2005/goint/oss/etcd

go 1.27.0

replace github.com/ymmt2005/goint => ../..

require (
	github.com/ymmt2005/goint v0.0.0-00010101000000-000000000000
	go.etcd.io/raft/v3 v3.7.0-rc.0.0.20261211101619-2acdff9d79e3
)

require google.golang.org/protobuf v1.36.12 // indirect
