module github.com/ymmt2005/goint/oss/kafka

go 1.27.0

replace github.com/ymmt2005/goint => ../..

require (
	github.com/twmb/franz-go v1.22.6-0.20261231053241-b6f40ecbbee8
	github.com/twmb/franz-go/pkg/kfake v0.0.0-20261231053241-b6f40ecbbee8
	github.com/twmb/franz-go/pkg/kmsg v1.15.3
	github.com/ymmt2005/goint v0.0.0-00010101000000-000000000000
)

require (
	github.com/klauspost/compress v1.20.5 // indirect
	github.com/pierrec/lz4/v4 v4.1.34 // indirect
)
