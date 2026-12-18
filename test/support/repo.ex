defmodule Probably.TestRepo do
  @moduledoc false
  use Ecto.Repo, otp_app: :probably, adapter: Ecto.Adapters.Postgres
end

defmodule Probably.DailyStats do
  @moduledoc false
  use Ecto.Schema

  schema "daily_stats" do
    field :day, :date
    field :visitors, Probably.HLL.Ecto, precision: 12
    field :seen_events, Probably.Bloom.Ecto, items: 10_000
    field :page_views, Probably.CountMin.Ecto, error: 0.005
    field :buyers, Probably.MinHash.Ecto, slots: 256
    field :top_pages, Probably.MisraGries.Ecto, size: 10_000
    field :sampled_visits, Probably.Reservoir.Ecto, size: 10_000
    field :response_times, Probably.KLL.Ecto, size: 20_000
    field :customer_ids, Probably.IBLT.Ecto, differences: 20
    field :blocked_addresses, Probably.BinaryFuse.Ecto, bits: 16
    timestamps(type: :utc_datetime_usec)
  end
end

defmodule Probably.CreateDailyStats do
  @moduledoc false
  use Ecto.Migration

  def change do
    create table(:daily_stats) do
      add :day, :date, null: false
      add :visitors, :binary
      timestamps(type: :utc_datetime_usec)
    end

    create unique_index(:daily_stats, [:day])
  end
end

# Migrations of their own, as there are test databases from before these sketches.
defmodule Probably.AddSeenEvents do
  @moduledoc false
  use Ecto.Migration

  def change do
    alter table(:daily_stats) do
      add :seen_events, :binary
    end
  end
end

defmodule Probably.AddPageViews do
  @moduledoc false
  use Ecto.Migration

  def change do
    alter table(:daily_stats) do
      add :page_views, :binary
    end
  end
end

defmodule Probably.AddBuyers do
  @moduledoc false
  use Ecto.Migration

  def change do
    alter table(:daily_stats) do
      add :buyers, :binary
    end
  end
end

defmodule Probably.AddTopPages do
  @moduledoc false
  use Ecto.Migration

  def change do
    alter table(:daily_stats) do
      add :top_pages, :binary
    end
  end
end

defmodule Probably.AddSampledVisits do
  @moduledoc false
  use Ecto.Migration

  def change do
    alter table(:daily_stats) do
      add :sampled_visits, :binary
    end
  end
end

defmodule Probably.AddResponseTimes do
  @moduledoc false
  use Ecto.Migration

  def change do
    alter table(:daily_stats) do
      add :response_times, :binary
    end
  end
end

defmodule Probably.AddCustomerIds do
  @moduledoc false
  use Ecto.Migration

  def change do
    alter table(:daily_stats) do
      add :customer_ids, :binary
    end
  end
end

defmodule Probably.AddBlockedAddresses do
  @moduledoc false
  use Ecto.Migration

  def change do
    alter table(:daily_stats) do
      add :blocked_addresses, :binary
    end
  end
end
