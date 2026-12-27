import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1
import Mathlib
namespace Q7.Orbit013446
def adjacent (p x : Nat) : Bool := [1,2,4,8,16,32].contains (p ^^^ x)

def odd6 (x : Nat) : Bool :=
  ((List.range 6).countP x.testBit % 2 == 1)


-- Only the disjoint successive pairs of the projected walk are needed.
def paired : List Nat → Prop
  | [] => True
  | [_] => False
  | x :: y :: xs => adjacent x y = true ∧ paired xs




private theorem flip (x y : Nat) (hx : x < 64) (a : adjacent x y) :
    odd6 x != odd6 y := by
  have all : ∀ i : Fin 64, [1,2,4,8,16,32].all
      (fun k => odd6 i.val != odd6 (i.val ^^^ k)) = true := by decide
  have t := List.all_eq_true.mp (all ⟨x,hx⟩) (x ^^^ y) (List.contains_iff_mem.mp a)
  simp only [← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor] at t
  exact t

private theorem balance (w : List Nat) (bounds : ∀ x ∈ w, x < 64)
    (pairs : paired w) : 2 * w.countP odd6 = w.length := by
  match w with
  | [] => simp
  | [_] => exact False.elim pairs
  | x :: y :: xs =>
    have ih := balance xs (fun z hz => bounds z (by simp [hz])) pairs.2
    have f := flip x y (bounds x (by simp)) pairs.1
    cases ex : odd6 x <;> cases ey : odd6 y <;>
      simp [ex,ey] at f ⊢ <;> omega

def columns (b : Bool) := (List.range 64).filter (fun x => odd6 x == b)
def missing (w l : List Nat) := (l.filter (fun x => !w.contains x)).length

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem balanceBoth (w : List Nat) (bounds : ∀ x ∈ w, x < 64) (nd : w.Nodup)
    (size : w.length = 48) (pairs : paired w) (b : Bool) : missing w (columns b) = 8 := by
  have no : (columns b).Nodup := List.nodup_range.sublist List.filter_sublist
  have bal := balance w bounds pairs
  have cnt : w.countP (fun x => odd6 x == b) = 24 := by
    have splitCount (l : List Nat) :
        l.countP odd6 + l.countP (fun x => !odd6 x) = l.length := by
      induction l with
      | nil => simp
      | cons x xs ih => cases e : odd6 x <;> simp [e] <;> omega
    have := splitCount w
    cases b
    · simp; change w.countP (fun x => !odd6 x) = 24; omega
    · simp; change w.countP odd6 = 24; omega
  have eq : ((columns b).filter w.contains).length = w.countP (fun x => odd6 x == b) := by
    rw [List.countP_eq_length_filter]
    apply Nat.le_antisymm
    · apply List.Nodup.length_le_of_subset (no.sublist List.filter_sublist)
      intro x hx
      simp only [columns,List.mem_filter,List.contains_iff_mem] at hx ⊢
      exact ⟨hx.2,hx.1.2⟩
    · apply List.Nodup.length_le_of_subset (nd.sublist List.filter_sublist)
      intro x hx
      simp only [columns,List.mem_filter,List.contains_iff_mem,List.mem_range] at hx ⊢
      exact ⟨⟨bounds x hx.1,hx.2⟩,hx.1⟩
  have part := partition (columns b) w (fun _ => true)
  have trivialFilter (l : List Nat) : l.filter (fun _ => true) = l := by
    induction l with
    | nil => rfl
    | cons x xs ih => simp [ih]
  simp only [List.countP_eq_length_filter, trivialFilter] at part
  have total : (columns b).length = 32 := by cases b <;> decide
  unfold missing
  omega

def mult (z : Nat) := (adjacent 0 z).toNat + (adjacent 6 z).toNat + (adjacent 36 z).toNat
def bad (w : List Nat) (z : Nat) : Bool :=
  if w.contains z then decide (2 ≤ mult z) else decide (mult z = 0)
def costly (w : List Nat) (z : Nat) : Bool := w.contains z && decide (3 ≤ mult z)
def allowance : Nat := 1

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem charge (w l : List Nat) :
    l.countP (fun z => decide (0 < mult z)) + l.countP (bad w) + l.countP (costly w) ≤
      missing w l + (l.filter w.contains).countP (adjacent 0) +
      (l.filter w.contains).countP (adjacent 6) +
      (l.filter w.contains).countP (adjacent 36) := by
  unfold missing
  induction l with
  | nil => simp
  | cons z l ih =>
    cases hz : w.contains z <;>
      simp only [List.filter_cons,hz,Bool.not_true,Bool.not_false,if_true,
        Bool.false_eq_true,if_false,List.length_cons,List.countP_cons,bad,costly,mult,
        Bool.true_and,Bool.false_and] at * <;>
      rcases Bool.eq_false_or_eq_true (adjacent 0 z) with a|a <;>
      rcases Bool.eq_false_or_eq_true (adjacent 6 z) with b|b <;>
      rcases Bool.eq_false_or_eq_true (adjacent 36 z) with c|c <;>
      simp only [a,b,c,decide_eq_true_eq,Bool.toNat_true,Bool.toNat_false,ite_true,
        Bool.false_eq_true,ite_false] <;> (repeat' split) <;> omega

def PoolCut (w : List Nat) (_ : Bool) :=
  (columns true).countP (bad w) + (columns true).countP (costly w) ≤ allowance

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem geometry (w : List Nat) (bounds : ∀ x ∈ w, x < 64) (nd : w.Nodup)
    (size : w.length = 48) (pairs : paired w)
    (degree : ∀ p ∈ [0, 6, 36, 56], w.countP (adjacent p) ≤ 2) (b : Bool) : PoolCut w b := by
  have eight := balanceBoth w bounds nd size pairs true
  have paid := charge w (columns true)
  have total : (columns true).countP (fun z => decide (0 < mult z)) + allowance = 14 := by decide +kernel
  have bound (p : Nat) (hp : p ∈ [0, 6, 36, 56]) :
      ((columns true).filter w.contains).countP (adjacent p) ≤ 2 :=
    Nat.le_trans (subsetCount _ _ _ (by decide)) (degree p hp)
  have h0 := bound 0 (by decide)
  have h1 := bound 6 (by decide)
  have h2 := bound 36 (by decide)
  unfold PoolCut
  omega
end Q7.Orbit013446
namespace Q7.Orbit013446
abbrev Path := Fin 52 → Bool × Fin 64
abbrev pack (x : Fin 64) := x.val
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem pack_lt (x : Fin 64) : pack x < 64 := x.isLt
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem pack_injective : Function.Injective pack := fun _ _ e => Fin.ext e
abbrev col (p : Path) (i : Fin 52) := pack (p i).2
abbrev Good (p : Path) := Function.Injective p ∧ ∀ i j,
  ((p i).1=(p j).1 ∧ adjacent (col p i) (col p j)) ∨ ((p i).1≠(p j).1 ∧ (p i).2=(p j).2) ↔
  i.val+1=j.val ∨ j.val+1=i.val
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem adj_pack (x y : Fin 64) : adjacent (pack x) (pack y) ↔ adjacent (pack x) (pack y) := Iff.rfl
def Ports (p : Path) (a b c d e : Nat) (len : a+b+c+d+e=47) :=
  [col p ⟨a,by omega⟩,col p ⟨a+1+b+1,by omega⟩,
   col p ⟨a+1+b+1+c,by omega⟩,col p ⟨a+1+b+1+c+1+d+1,by omega⟩]

def side (p : Path) (k l m n : Nat) (i : Nat) :=
  if i ≤ k ∨ (l < i ∧ i ≤ m) ∨ n < i then (p 0).1 else !(p 0).1


def Shape (p : Path) (a b c d e : Nat) :=
    ∀ i, (p i).1 = side p a (a+b+1) (a+b+c+2) (a+b+c+d+3) i.val
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem sides (p : Path) (a b c d e : Nat) (_ : a+b+c+d+e=47) (sh : Shape p a b c d e) :
    ∀ i, (p i).1 = side p a (a+b+1) (a+b+c+2) (a+b+c+d+3) i.val := sh
structure Cuts where
  k : Nat
  l : Nat
  m : Nat
  n : Nat
  kl : k+1 < l
  lm : l+1 < m
  mn : m+1 < n
  hi : n < 51

def Cuts.cross (t : Cuts) (i : Nat) := i=t.k ∨ i=t.l ∨ i=t.m ∨ i=t.n
def Cuts.rank (t : Cuts) (i : Nat) :=
  if i ≤ t.k then i else if i ≤ t.l then i-1 else if i ≤ t.m then i-2 else if i ≤ t.n then i-3 else i-4

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem step (t : Cuts) (p : Path) (ord : Good p)
    (sh : ∀ i, (p i).1 = side p t.k t.l t.m t.n i.val)
    (i j : Fin 52) (ij : i.val+1=j.val) :
    (t.cross i.val ∧ t.rank i.val = t.rank j.val ∧ col p i = col p j ∧ (p i).1 ≠ (p j).1) ∨
    (¬t.cross i.val ∧ t.rank i.val + 1 = t.rank j.val ∧ adjacent (col p i) (col p j)) := by
  have a := t.kl
  have b := t.lm
  have c := t.mn
  have dh : (p i).1 ≠ (p j).1 ↔ t.cross i.val := by
    rw [sh,sh]
    unfold side Cuts.cross
    split <;> split <;> simp <;> omega
  rcases (ord.2 i j).mpr (Or.inl ij) with h | h
  · have nc := mt dh.mpr (fun z => z h.1)
    refine Or.inr ⟨nc,?_,(adj_pack _ _).mpr h.2⟩
    unfold Cuts.cross at nc
    unfold Cuts.rank
    repeat' first | omega | split
  · have cr := dh.mp h.1
    refine Or.inl ⟨cr,?_,congrArg pack h.2,h.1⟩
    unfold Cuts.cross at cr
    unfold Cuts.rank
    repeat' first | omega | split

def Cuts.pick (t : Cuts) (i : Fin 48) : Fin 52 :=
  ⟨if i.val ≤ t.k then i.val else if i.val+1 ≤ t.l then i.val+1 else
    if i.val+2 ≤ t.m then i.val+2 else if i.val+3 ≤ t.n then i.val+3 else i.val+4,
    by repeat' first | omega | split⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Cuts.right (t : Cuts) (i : Fin 48) : t.rank (t.pick i) = i.val := by
  unfold pick rank
  simp only
  repeat' first | omega | split

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Cuts.bound (t : Cuts) (i : Fin 52) : t.rank i.val < 48 := by
  have := t.kl; have := t.lm; have := t.mn; have := t.hi
  unfold rank
  repeat' first | omega | split

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Cuts.fiber (t : Cuts) (i j : Fin 52) (le : i.val < j.val) :
    t.rank i.val = t.rank j.val → i.val+1=j.val := by
  have := t.kl; have := t.lm; have := t.mn
  unfold rank
  repeat' first | omega | split | intro

structure Trace (t : Cuts) (p : Path) : Prop where
  ord : Good p
  sh : ∀ i, (p i).1 = side p t.k t.l t.m t.n i.val

variable {t : Cuts} {p : Path}
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Trace.same (h : Trace t p) (i j : Fin 52) :
    col p i = col p j ↔ t.rank i.val = t.rank j.val := by
  have f : ∀ u v : Fin 52, u.val + 1 = v.val →
      (col p u = col p v ↔ t.rank u.val = t.rank v.val) := by
    intro u v uv
    rcases step t p h.ord h.sh u v uv with a|a
    · exact iff_of_true a.2.2.1 a.2.1
    · have ne : col p u ≠ col p v := by
        intro eq
        have ad := a.2.2
        rw [eq, adjacent,Nat.xor_self] at ad
        contradiction
      exact iff_of_false ne (by have := a.2.1; omega)
  constructor
  · intro eq
    by_cases s : (p i).1 = (p j).1
    · rw [h.ord.1 (Prod.ext s (pack_injective eq))]
    rcases (h.ord.2 i j).mp (Or.inr ⟨s,pack_injective eq⟩) with a|a
    · exact (f i j a).mp eq
    · exact ((f j i a).mp eq.symm).symm
  · intro e
    by_cases l : i.val < j.val
    · exact (f i j (t.fiber i j l e)).mpr e
    by_cases g : j.val < i.val
    · exact ((f j i (t.fiber j i g e.symm)).mpr e.symm).symm
    rw [show i=j from Fin.ext (by omega)]

def walk (t : Cuts) (p : Path) := List.ofFn fun i : Fin 48 => col p (t.pick i)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Trace.mem (h : Trace t p) (x : Nat) : x ∈ walk t p ↔ ∃ i, col p i = x := by
  rw [walk,List.mem_ofFn]
  constructor
  · rintro ⟨i,rfl⟩; exact ⟨_,rfl⟩
  · rintro ⟨i,rfl⟩
    exact ⟨⟨_,t.bound i⟩,(h.same _ _).mpr (t.right _)⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Trace.nd (h : Trace t p) : (walk t p).Nodup := by
  apply List.pairwise_iff_getElem.mpr
  intro i j hi hj lt eq
  simp only [walk,List.getElem_ofFn] at eq
  have e := (h.same _ _).mp eq
  rw [t.right,t.right] at e
  exact Nat.ne_of_lt lt e

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem paired_fn {n : Nat} (f : Fin n → Nat) (even : n%2 = 0)
    (adj : ∀ i j, i.val+1=j.val → adjacent (f i) (f j)) : paired (List.ofFn f) := by
  match n with
  | 0 => simp [paired]
  | 1 => omega
  | n+2 =>
    rw [List.ofFn_succ,List.ofFn_succ,paired]
    exact ⟨adj 0 (Fin.succ 0) rfl,paired_fn _ (by omega) (fun i j e =>
      adj i.succ.succ j.succ.succ (by simp; omega))⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Trace.pairs (h : Trace t p) : paired (walk t p) := by
  apply paired_fn _ (by decide)
  intro i j ij
  have r := t.right j
  have pos : 0 < (t.pick j).val := by
    apply Classical.byContradiction; intro e
    rw [show (t.pick j).val=0 by omega] at r
    simp [Cuts.rank] at r
    omega
  let v : Fin 52 := ⟨(t.pick j).val - 1,by omega⟩
  have ev : v.val+1=(t.pick j).val := by simp [v]; omega
  rcases step t p h.ord h.sh v (t.pick j) ev with a|a
  · have ne : (t.pick j).val ≠ 0 := by omega
    have pick_first : ∀ u : Fin 52, t.rank u.val = j.val → (t.pick j).val ≤ u.val := by
      intro u
      unfold Cuts.rank Cuts.pick
      simp only
      repeat' first | omega | split | intro
    have := pick_first v (a.2.1.trans r)
    omega
  · have eq := (h.same v (t.pick i)).mpr (by rw [t.right]; have := a.2.1; omega)
    rw [← eq]
    exact a.2.2

def Double (p : Path) (x : Nat) := ∃ i j : Fin 52, i.val+1=j.val ∧
  col p i = x ∧ col p j = x ∧ (p i).1 ≠ (p j).1

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Trace.doubled (h : Trace t p) (i : Fin 52) (cr : t.cross i.val) : Double p (col p i) := by
  have b : i.val < 51 := by
    have := t.kl; have := t.lm; have := t.mn; have := t.hi
    unfold Cuts.cross at cr
    omega
  let j : Fin 52 := ⟨i.val+1,by omega⟩
  rcases step t p h.ord h.sh i j rfl with a|a
  · exact ⟨i,j,rfl,rfl,a.2.2.1.symm,a.2.2.2⟩
  · exact (a.1 cr).elim

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Trace.degree (h : Trace t p) (x : Nat) (dbl : Double p x) :
    (walk t p).countP (adjacent x) ≤ 2 := by
  obtain ⟨i,j,ij,ci,cj,ne⟩ := dbl
  let l : Fin 52 := ⟨i.val-1,by omega⟩
  let r : Fin 52 := ⟨(j.val+1)%52,by omega⟩
  rw [List.countP_eq_length_filter]
  suffices sub : (walk t p).filter (adjacent x) ⊆ [col p l,col p r] from
    (h.nd.sublist List.filter_sublist).length_le_of_subset sub
  intro y mem
  obtain ⟨m,a⟩ := List.mem_filter.mp mem
  obtain ⟨v,rfl⟩ := (h.mem y).mp m
  have sep : col p v ≠ x := by
    intro eq
    rw [eq,adjacent,Nat.xor_self] at a
    contradiction
  have vi : v ≠ i := fun e => sep (e ▸ ci)
  have vj : v ≠ j := fun e => sep (e ▸ cj)
  have close : ∀ u, col p u = x → (p u).1 = (p v).1 →
      u.val+1=v.val ∨ v.val+1=u.val := by
    intro u c s
    rw [← c] at a
    exact (h.ord.2 u v).mp (Or.inl ⟨s,(adj_pack _ _).mp a⟩)
  by_cases si : (p i).1 = (p v).1
  · have := close i ci si
    have eq : v = l := Fin.ext (by simp [l]; omega)
    exact List.mem_cons.mpr (Or.inl (congrArg (col p) eq))
  · have sj : (p j).1 = (p v).1 := by
      cases e : (p i).1 <;> cases f : (p j).1 <;> cases g : (p v).1 <;> simp_all
    have := close j cj sj
    have eq : v = r := Fin.ext (by simp [r,Nat.mod_eq_of_lt (show j.val+1<52 by omega)]; omega)
    simp [eq]

def cutsOf (a b c d e : Nat) (len : a+b+c+d+e=47) (hb : 2≤b) (hc : 2≤c) (hd : 2≤d) :
    Cuts := ⟨a,a+b+1,a+b+c+2,a+b+c+d+3,by omega,by omega,by omega,by omega⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem port_double {a b c d e : Nat} {len : a+b+c+d+e=47} {hb : 2≤b} {hc : 2≤c} {hd : 2≤d}
    (h : Trace (cutsOf a b c d e len hb hc hd) p) (x : Nat)
    (hx : x ∈ Ports p a b c d e len) : Double p x := by
  simp only [Ports,List.mem_cons,List.not_mem_nil,or_false] at hx
  have after : ∀ i : Fin 52, i.val = a+1+b+1 ∨ i.val = a+1+b+1+c+1+d+1 → Double p (col p i) := by
    intro i e1
    let j : Fin 52 := ⟨i.val-1,by omega⟩
    have cr : (cutsOf a b c d e len hb hc hd).cross j.val := by
      simp only [Cuts.cross,cutsOf,j]
      rcases e1 with e1|e1
      · right; left; omega
      · right; right; right; omega
    rcases step _ _ h.ord h.sh j i (by simp [j]; omega) with g|g
    · rw [← g.2.2.1]; exact h.doubled j cr
    · exact (g.1 cr).elim
  rcases hx with rfl|rfl|rfl|rfl
  · exact h.doubled _ (Or.inl rfl)
  · exact after _ (Or.inl rfl)
  · apply h.doubled; right; right; left; simp [cutsOf]; omega
  · exact after _ (Or.inr rfl)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem bridge (p : Path) (a b c d e : Nat) (len : a+b+c+d+e=47)
    (ord : Good p) (sh : Shape p a b c d e) (hb : 2≤b) (hc : 2≤c) (hd : 2≤d)
    (ports : Ports p a b c d e len = [0, 6, 36, 56]) :
    let w := walk (cutsOf a b c d e len hb hc hd) p
    (∀ x, x ∈ w ↔ ∃ i, col p i = x) ∧ ∀ color : Bool, PoolCut w color := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h.mem,geometry _ ?_ h.nd List.length_ofFn h.pairs ?_⟩
  · intro x hx
    obtain ⟨i,rfl⟩ := (h.mem x).mp hx
    exact pack_lt (p i).2
  · intro x hx
    exact h.degree x (port_double h x (ports.symm ▸ hx))

end Q7.Orbit013446
namespace Cert013446
def Valid (f : Nat → Bool) (c : Nat) : Prop :=
  ∃ k, c.testBit k ∧ f (k / 2) = (k % 2 == 0)

def pos (i : Nat) := 2^(2*i)
def neg (i : Nat) := 2^(2*i+1)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem resolve (f : Nat → Bool) (a b i : Nat) (u : Valid f a) (v : Valid f b) :
    Valid f ((a ^^^ pos i) ||| (b ^^^ neg i)) := by
  obtain ⟨x,hx,ex⟩ := u
  obtain ⟨y,hy,ey⟩ := v
  by_cases h : 2*i=x
  · by_cases g : 2*i+1=y
    · subst x y
      rw [show 2*i/2=i by omega,show 2*i%2=0 by omega] at ex
      rw [show (2*i+1)/2=i by omega,show (2*i+1)%2=1 by omega] at ey
      simp_all
    · exact ⟨y,by simp [Nat.testBit_or,Nat.testBit_xor,neg,g,hy],ey⟩
  · exact ⟨x,by simp [Nat.testBit_or,Nat.testBit_xor,pos,h,hx],ex⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem empty (f : Nat → Bool) (h : Valid f 0) : False := by
  obtain ⟨k,hk,_⟩ := h
  simp at hk
end Cert013446
namespace Cert013446
open Q7.Orbit013446
abbrev Assignment := Nat → Bool
def slot (x s : Nat) := 1+x+64*s
def endpoint (x : Nat) := 129+x
def digit (x i : Nat) := 193+12*(odd6 x).toNat + 2*i + (x.testBit i).toNat
def ports : List Nat := [0, 6, 36, 56]
def pin (x : Nat) := ports.contains x
def goodNs (x : Nat) (ns : List Nat) : Prop :=
  ns.Nodup ∧ ∀ y ∈ ns, adjacent x y = true
instance (x ns) : Decidable (goodNs x ns) := by unfold goodNs; infer_instance

def present (f : Assignment) (x : Nat) := f (slot x 0) = true ∨ f (slot x 1) = true

def project (x : Nat) := (x-1)%64
def sheet (x : Nat) := (x-1)/64
def near (x y : Nat) : Bool :=
  if sheet x = sheet y then adjacent (project x) (project y) else project x == project y
def cycleOK (xs : List Nat) := xs ≠ [] ∧ xs.Nodup ∧
    ∀ x ∈ xs, 1 ≤ x ∧ x ≤ 128 ∧ 2 ≤ (xs.filter (near x)).length
instance (xs) : Decidable (cycleOK xs) := by unfold cycleOK; infer_instance

def eligible (x s : Nat) := x ∈ columns true ∧ s<2 ∧ mult x ≠ 1
instance (x s) : Decidable (eligible x s) := by unfold eligible; infer_instance
def satisfied (f : Assignment) (x s : Nat) :=
  if mult x = 0 then present f x else f (slot x s) ≠ true

structure Model (f : Assignment) : Prop where
  port : ∀ x s, x ∈ ports → s < 2 → f (slot x s) = true
  sep : ∀ x, x < 64 → x ∉ ports → f (slot x 0) = true → f (slot x 1) = true → False
  upper : ∀ x s ns, x < 64 → s < 2 → goodNs x ns →
    ns.length = (if pin x then 2 else 3) → f (slot x s) = true →
    (∀ y ∈ ns, f (slot y s) = true) → False
  lower : ∀ x s ns, x < 64 → s < 2 → goodNs x ns →
    ns.length = (if pin x then 6 else 5) → f (slot x s) = true →
    (s = 0 ∧ f (endpoint x) = true) ∨ ∃ y ∈ ns, f (slot y s) = true
  bit : ∀ x i, x < 64 → i < 6 → f (endpoint x) = true → f (digit x i) = true
  conflict : ∀ k, k < 12 → f (193+2*k) = true → f (194+2*k) = true → False
  forest : ∀ xs, cycleOK xs → (∀ x ∈ xs, f x = true) → False
  unit : ∀ x s, eligible x s → allowance = 0 ∨ 3 ≤ mult x → satisfied f x s
  pair : ∀ x s y t, eligible x s → eligible y t → x ≠ y → satisfied f x s ∨ satisfied f y t

def lits (g : Nat → Nat) : List Nat → Nat
  | [] => 0
  | x::xs => g x ||| lits g xs

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem left {f : Assignment} {a b} (h : Valid f a) : Valid f (a ||| b) := by
  obtain ⟨k,t,e⟩ := h
  exact ⟨k,by simp [Nat.testBit_or,t],e⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem right {f : Assignment} {a b} (h : Valid f b) : Valid f (a ||| b) := by
  rw [Nat.or_comm]; exact left h
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem posOk {f : Assignment} {i} (h : f i = true) : Valid f (pos i) :=
  ⟨2*i,by simp [pos],by rw [show 2*i/2=i by omega,show 2*i%2=0 by omega];exact h⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem negOk {f : Assignment} {i} (h : f i ≠ true) : Valid f (neg i) :=
  ⟨2*i+1,by simp [neg],by rw [show (2*i+1)/2=i by omega,show (2*i+1)%2=1 by omega];exact Bool.eq_false_iff.mpr h⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem anyOk {f : Assignment} {g xs x} (mem : x ∈ xs) (h : Valid f (g x)) : Valid f (lits g xs) := by
  induction xs with
  | nil => contradiction
  | cons y ys ih =>
    rw [lits]
    rcases List.mem_cons.mp mem with rfl|m
    · exact left h
    · exact right (ih m)

namespace Model
variable {f : Assignment} (m : Model f)
include m
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem pinC (x s : Nat) (h : x ∈ ports ∧ s < 2) : Valid f (pos (slot x s)) :=
  posOk (m.port x s h.1 h.2)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem sepC (x : Nat) (h : x < 64 ∧ x ∉ ports) : Valid f (neg (slot x 0) ||| neg (slot x 1)) := by
  by_cases a : f (slot x 0)
  · exact right (negOk (m.sep x h.1 h.2 a))
  exact left (negOk a)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem upC (x s : Nat) (ns : List Nat)
    (h : x < 64 ∧ s < 2 ∧ goodNs x ns ∧ ns.length = (if pin x then 2 else 3)) :
    Valid f (neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) := by
  by_cases a : f (slot x s)
  · apply right
    apply Classical.byContradiction
    intro no
    apply m.upper x s ns h.1 h.2.1 h.2.2.1 h.2.2.2 a
    intro y hy
    exact Classical.byContradiction (fun ne => no (anyOk (g:=fun z => neg (slot z s)) hy (negOk ne)))
  exact left (negOk a)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem lowC (x s : Nat) (ns : List Nat)
    (h : x < 64 ∧ s < 2 ∧ goodNs x ns ∧ ns.length = (if pin x then 6 else 5)) :
    Valid f (neg (slot x s) ||| (if s = 0 then pos (endpoint x) else 0) |||
      lits (fun y => pos (slot y s)) ns) := by
  by_cases a : f (slot x s)
  · rcases m.lower x s ns h.1 h.2.1 h.2.2.1 h.2.2.2 a with ⟨rfl,b⟩|⟨y,hy,b⟩
    · exact left (right (posOk b))
    · exact right (anyOk (g:=fun z => pos (slot z s)) hy (posOk b))
  exact left (left (negOk a))
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem bitC (x i : Nat) (h : x < 64 ∧ i < 6) : Valid f (neg (endpoint x) ||| pos (digit x i)) := by
  by_cases a : f (endpoint x)
  · exact right (posOk (m.bit x i h.1 h.2 a))
  exact left (negOk a)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem conC (k : Nat) (h : k < 12) : Valid f (neg (193+2*k) ||| neg (194+2*k)) := by
  by_cases a : f (193+2*k)
  · exact right (negOk (m.conflict k h a))
  exact left (negOk a)
def both (x : Nat) := pos (slot x 0) ||| pos (slot x 1)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem cycleC (xs : List Nat) (h : cycleOK xs) : Valid f (lits neg xs) := by
  apply Classical.byContradiction
  intro no
  apply m.forest xs h
  intro x hx
  exact Classical.byContradiction (fun ne => no (anyOk (g:=neg) hx (negOk ne)))
def atom (x s : Nat) := if mult x = 0 then both x else neg (slot x s)
omit m in
theorem atomOk (x s : Nat) (h : satisfied f x s) : Valid f (atom x s) := by
  unfold satisfied at h
  unfold atom
  split
  · rename_i z
    rw [if_pos z] at h
    exact h.elim (fun a => left (posOk a)) (fun a => right (posOk a))
  · rename_i z
    rw [if_neg z] at h
    exact negOk h
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem unitC (x s : Nat) (h : eligible x s ∧ (allowance = 0 ∨ 3 ≤ mult x)) :
    Valid f (atom x s) := atomOk _ _ (m.unit x s h.1 h.2)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem pairC (x s y t : Nat) (h : eligible x s ∧ eligible y t ∧ x ≠ y) :
    Valid f (atom x s ||| atom y t) := by
  rcases m.pair x s y t h.1 h.2.1 h.2.2 with a|a
  · exact left (atomOk _ _ a)
  · exact right (atomOk _ _ a)
end Model
end Cert013446
namespace Q7.Orbit013446
open Cert013446
def layer (p : Path) (i : Fin 52) : Nat := if (p i).1 = (p 0).1 then 0 else 1
def Seen (p : Path) (x s : Nat) := ∃ i, col p i = x ∧ layer p i = s
def EndAt (p : Path) (x : Nat) := col p 0 = x ∨ col p 51 = x

structure Physical (t : Cuts) (p : Path) : Prop extends Trace t p where
  dbl : ∀ x ∈ ports, Double p x
  only : ∀ i : Fin 52, t.cross i.val → col p i ∈ ports

variable {p : Path} {t : Cuts}

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem physical {a b c d e : Nat} (len : a+b+c+d+e=47) (ord : Good p) (sh : Shape p a b c d e)
    (hb : 2≤b) (hc : 2≤c) (hd : 2≤d) (portsEq : Ports p a b c d e len = ports) :
    Physical (cutsOf a b c d e len hb hc hd) p := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h, fun x hx => port_double h x (portsEq.symm ▸ hx), ?_⟩
  intro i cr
  have hit : ∀ j : Fin 52, i.val+1=j.val → col p i = col p j := by
    intro j e1
    rcases step _ _ ord h.sh i j e1 with g|g
    · exact g.2.2.1
    · exact (g.1 cr).elim
  rw [←portsEq]
  simp only [Ports,List.mem_cons,List.not_mem_nil,or_false]
  simp only [Cuts.cross,cutsOf] at cr
  rcases cr with f|f|f|f
  · left; exact congrArg (col p) (Fin.ext f)
  · right; left; apply hit; simp; omega
  · right; right; left; apply congrArg (col p); apply Fin.ext; simp; omega
  · right; right; right; apply hit; simp; omega

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem layer_eq (p : Path) (i j : Fin 52) : layer p i = layer p j ↔ (p i).1 = (p j).1 := by
  unfold layer
  cases (p i).1 <;> cases (p j).1 <;> cases (p 0).1 <;> decide

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem layer_lt (p : Path) (i : Fin 52) : layer p i < 2 := by unfold layer; split <;> decide

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem col_lt (p : Path) (i : Fin 52) : col p i < 64 := pack_lt (p i).2

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.endLayer (h : Physical t p) : layer p 51 = 0 := by
  have e := h.sh 51
  rw [side,if_pos (by right; right; exact t.hi)] at e
  exact if_pos e

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.both (h : Physical t p) (x s : Nat) (hx : x ∈ ports) (hs : s < 2) :
    Seen p x s := by
  obtain ⟨i,j,_,a,b,c⟩ := h.dbl x hx
  have ne := mt (layer_eq p i j).mp c
  have := layer_lt p i
  have := layer_lt p j
  by_cases g : layer p i = s
  · exact ⟨i,a,g⟩
  exact ⟨j,b,by omega⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.sameCol (h : Physical t p) (i j : Fin 52) (eq : col p i = col p j) (ne : i ≠ j) :
    col p i ∈ ports := by
  have dif : (p i).1 ≠ (p j).1 := fun e => ne (h.ord.1 (Prod.ext e (pack_injective eq)))
  have cross : ∀ u v : Fin 52, u.val+1=v.val → col p u = col p v → col p u ∈ ports := by
    intro u v uv e
    rcases step _ _ h.ord h.sh u v uv with g|g
    · exact h.only u g.1
    · have := (h.toTrace.same u v).mp e
      have := g.2.1
      omega
  rcases (h.ord.2 i j).mp (Or.inr ⟨dif,pack_injective eq⟩) with a|a
  · exact cross i j a eq
  · rw [eq]; exact cross j i a eq.symm

def color (p : Path) (i : Fin 52) : Bool := odd6 (col p i) != (p i).1

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
private theorem flipSix (x y : Nat) (hx : x < 64) (a : adjacent x y) :
    odd6 x != odd6 y := by
  have all : ∀ i : Fin 64, [1,2,4,8,16,32].all
      (fun k => odd6 i.val != odd6 (i.val ^^^ k)) = true := by decide
  have t := List.all_eq_true.mp (all ⟨x,hx⟩) (x ^^^ y) (List.contains_iff_mem.mp a)
  simp only [← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor] at t
  exact t

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.opp (h : Physical t p) : odd6 (col p 0) ≠ odd6 (col p 51) := by
  have flip : ∀ i j : Fin 52, i.val+1=j.val → color p j = !(color p i) := by
    intro i j ij
    unfold color
    rcases (h.ord.2 i j).mpr (Or.inl ij) with ⟨s,a⟩|⟨s,a⟩
    · have e := flipSix _ _ (col_lt p i) ((adj_pack _ _).mpr a)
      rw [s]
      revert e
      change (odd6 (col p i) != odd6 (col p j)) = true → _
      cases odd6 (col p i) <;> cases odd6 (col p j) <;> cases (p j).1 <;> decide
    · rw [show col p i = col p j from congrArg pack a,Bool.eq_not_of_ne s]
      cases odd6 (col p j) <;> cases (p j).1 <;> decide
  have parity : ∀ n (hn : n < 52), color p ⟨n,hn⟩ =
      if n%2=0 then color p 0 else !(color p 0) := by
    intro n
    induction n with
    | zero => intro; rfl
    | succ n ih =>
      intro hn
      rw [flip ⟨n,by omega⟩ ⟨n+1,hn⟩ rfl,ih]
      split <;> split <;> first | omega | simp
  have e : color p 51 = !(color p 0) := parity 51 (by decide)
  have s : (p 51).1 = (p 0).1 := (layer_eq p 51 0).mp (by rw [h.endLayer];simp [layer])
  intro eq
  unfold color at e
  rw [eq,s] at e
  exact (Bool.not_eq_self _).mp e.symm

open scoped Classical
noncomputable def assign (p : Path) (n : Nat) : Bool := by
  classical
  exact decide (if n ≤ 128 then Seen p ((n-1)%64) ((n-1)/64)
                else if n ≤ 192 then EndAt p (n-129)
                else ∃ x i, EndAt p x ∧ i < 6 ∧ digit x i = n)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem cell {x s : Nat} (hx : x < 64) (hs : s < 2) :
    assign p (slot x s) = true ↔ Seen p x s := by
  unfold assign slot
  rw [decide_eq_true_eq,if_pos (by omega),show (1+x+64*s-1)%64 = x by omega,
    show (1+x+64*s-1)/64 = s by omega]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem atEnd {x : Nat} (hx : x < 64) : assign p (endpoint x) = true ↔ EndAt p x := by
  unfold assign endpoint
  rw [decide_eq_true_eq,if_neg (by omega),if_pos (by omega),show 129+x-129=x by omega]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem bits {x i : Nat} (hx : x < 64) (hi : i < 6) (a : assign p (endpoint x) = true) :
    assign p (digit x i) = true := by
  have lo : 192 < digit x i := by unfold digit; omega
  unfold assign
  rw [decide_eq_true_eq,if_neg (by omega),if_neg (by omega)]
  exact ⟨x,i,(atEnd hx).mp a,hi,rfl⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.conflict (h : Physical t p) (k : Nat) (_ : k < 12)
    (a : assign p (193+2*k) = true) (b : assign p (194+2*k) = true) : False := by
  unfold assign at a b
  rw [decide_eq_true_eq,if_neg (by omega),if_neg (by omega)] at a b
  obtain ⟨x,i,ex,hi,dx⟩ := a
  obtain ⟨y,j,ey,hj,dy⟩ := b
  unfold digit at dx dy
  have eq : odd6 x = odd6 y ∧ i = j := by
    cases px : odd6 x <;> cases py : odd6 y <;>
      cases bx : x.testBit i <;> cases byy : y.testBit j <;>
      simp only [px,py,bx,byy,Bool.toNat_false,Bool.toNat_true] at dx dy <;> simp <;> omega
  have xy : x = y := by
    have neq := h.opp
    rcases ex with rfl|rfl <;> rcases ey with rfl|rfl <;> first | rfl | exact (neq eq.1).elim | exact (neq eq.1.symm).elim
  rw [xy,eq.2] at dx
  omega

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.present_iff (h : Physical t p) {x : Nat} (hx : x<64) :
    present (assign p) x ↔ x ∈ walk t p := by
  rw [present, cell hx (by decide),cell hx (by decide), h.toTrace.mem]
  constructor
  · rintro (⟨i,e,_⟩ | ⟨i,e,_⟩) <;> exact ⟨i,e⟩
  · rintro ⟨i,e⟩
    have := layer_lt p i
    by_cases a : layer p i = 0
    · exact Or.inl ⟨i,e,a⟩
    · exact Or.inr ⟨i,e,by omega⟩
end Q7.Orbit013446
namespace Q7.Orbit013446
open Cert013446
variable {p : Path} {t : Cuts}

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem adjBound {x y : Nat} (bx : x < 64) (a : adjacent x y) : y < 64 := by
  have all : ∀ i : Fin 64, [1,2,4,8,16,32].all
      (fun k => decide ((i.val ^^^ k) < 64)) = true := by decide
  have g := List.all_eq_true.mp (all ⟨x,bx⟩) (x ^^^ y) (List.contains_iff_mem.mp a)
  simp [← Nat.xor_assoc] at g
  exact g

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem sixCap {x : Nat} {ys : List Nat} (nd : ys.Nodup) (ad : ∀ y ∈ ys, adjacent x y) :
    ys.length ≤ 6 := by
  apply List.Nodup.length_le_of_subset nd (l₂:=[1,2,4,8,16,32].map (fun z => x ^^^ z))
  intro y hy
  exact List.mem_map.mpr ⟨x ^^^ y,List.contains_iff_mem.mp (ad y hy),
    by rw [← Nat.xor_assoc,Nat.xor_self,Nat.zero_xor]⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.upper (h : Physical t p) (x s : Nat) (ns : List Nat)
    (bx : x<64) (bs : s<2) (n : goodNs x ns) (sz : ns.length = if pin x then 2 else 3)
    (a : assign p (slot x s)) (all : ∀ y ∈ ns, assign p (slot y s) = true) : False := by
  obtain ⟨i,ci,li⟩ := (cell bx bs).mp a
  let l : Fin 52 := ⟨i.val-1,by omega⟩
  let r : Fin 52 := ⟨(i.val+1)%52,by omega⟩
  have close : ∀ j : Fin 52, (i.val+1=j.val ∨ j.val+1=i.val) →
      col p j ∈ [col p l,col p r] := by
    intro j e
    rcases e with e|e
    · have g : j=r := Fin.ext (by simp [r,Nat.mod_eq_of_lt (show i.val+1<52 by omega)]; omega)
      simp [g]
    · have g : j=l := Fin.ext (by simp [l]; omega)
      simp [g]
  have sub : ns ⊆ [col p l,col p r] := by
    intro y hy
    have adj := n.2 y hy
    obtain ⟨j,cj,lj⟩ := (cell (adjBound bx adj) bs).mp (all y hy)
    rw [← ci,← cj] at adj
    rw [← cj]
    exact close j ((h.ord.2 i j).mp (Or.inl ⟨(layer_eq p i j).mp (li.trans lj.symm),
      (adj_pack _ _).mp adj⟩))
  split at sz
  · rename_i hit
    have hp : x ∈ ports := List.contains_iff_mem.mp hit
    have xx : x ∉ ns := by
      intro hx
      have ad := n.2 x hx
      rw [adjacent,Nat.xor_self] at ad; contradiction
    have ox : x ∈ [col p l,col p r] := by
      obtain ⟨j,cj,lj⟩ := h.both x (1-s) hp (by omega)
      have dif : (p i).1 ≠ (p j).1 := by
        intro e
        have := (layer_eq p i j).mpr e
        omega
      rw [← cj]
      exact close j ((h.ord.2 i j).mp (Or.inr ⟨dif,pack_injective (ci.trans cj.symm)⟩))
    have b := (List.nodup_cons.mpr ⟨xx,n.1⟩).length_le_of_subset (List.cons_subset.mpr ⟨ox,sub⟩)
    simp [sz] at b
  · have b := n.1.length_le_of_subset sub
    simp [sz] at b

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.lower (h : Physical t p) (x s : Nat) (ns : List Nat)
    (bx : x<64) (bs : s<2) (n : goodNs x ns) (sz : ns.length = if pin x then 6 else 5)
    (a : assign p (slot x s)) :
    (s = 0 ∧ assign p (endpoint x) = true) ∨ ∃ y ∈ ns, assign p (slot y s) = true := by
  obtain ⟨i,ci,li⟩ := (cell bx bs).mp a
  by_cases lo : i = 0
  · subst i
    exact Or.inl ⟨by simpa [layer] using li.symm,(atEnd bx).mpr (Or.inl ci)⟩
  by_cases hi : i = 51
  · subst i
    exact Or.inl ⟨li.symm.trans h.endLayer,(atEnd bx).mpr (Or.inr ci)⟩
  right
  let l : Fin 52 := ⟨i.val-1,by omega⟩
  let r : Fin 52 := ⟨i.val+1,by omega⟩
  have le : l.val+1=i.val := by simp [l]; omega
  have re : i.val+1=r.val := rfl
  have lr : col p l ≠ col p r := by
    intro eq
    have := t.fiber l r (by omega) ((h.toTrace.same l r).mp eq)
    omega
  apply Classical.byContradiction
  intro no
  have near : ∀ j : Fin 52, i.val+1=j.val ∨ j.val+1=i.val →
      (col p j = x ∧ x ∈ ports) ∨ (adjacent x (col p j) = true ∧ col p j ∉ ns) := by
    intro j ij
    rcases (h.ord.2 i j).mpr ij with ⟨sl,adj⟩|⟨dif,eq⟩
    · right
      refine ⟨ci ▸ (adj_pack _ _).mpr adj,?_⟩
      intro mem
      exact no ⟨_,mem,(cell (col_lt p j) bs).mpr ⟨j,rfl,((layer_eq p i j).mpr sl).symm.trans li⟩⟩
    · have same : col p i = col p j := congrArg pack eq
      exact Or.inl ⟨same.symm.trans ci,ci ▸ h.sameCol i j same (by omega)⟩
  have six : ∀ y, adjacent x y → y ∉ ns → ns.length ≤ 5 := by
    intro y ad ny
    have b := sixCap (x:=x) (List.nodup_cons.mpr ⟨ny,n.1⟩) (by
      intro z hz
      rcases List.mem_cons.mp hz with rfl|m
      · exact ad
      exact n.2 _ m)
    simp at b
    omega
  have u := near l (Or.inr le)
  have v := near r (Or.inl re)
  simp only [pin,List.contains_iff_mem] at sz
  rcases u with ⟨u,hp⟩|⟨u,nu⟩ <;> rcases v with ⟨v,hq⟩|⟨v,nv⟩
  · exact lr (u.trans v.symm)
  · rw [if_pos hp] at sz; have := six _ v nv; omega
  · rw [if_pos hq] at sz; have := six _ u nu; omega
  · have nd : (col p l :: col p r :: ns).Nodup :=
      List.nodup_cons.mpr ⟨by simp [lr,nu],List.nodup_cons.mpr ⟨nv,n.1⟩⟩
    have b := sixCap (x:=x) nd (by
      intro z hz
      simp only [List.mem_cons] at hz
      rcases hz with rfl|rfl|m
      · exact u
      · exact v
      exact n.2 _ m)
    simp at b
    split at sz <;> omega
end Q7.Orbit013446
namespace Q7.Orbit013446
open Cert013446

variable {p : Path} {t : Cuts}

-- Three nonzero words supply bits 1, 2 and 4 of each column mask.
def encode (v x y : Nat) : List Nat :=
  (List.range 6).map fun i => (v.testBit i).toNat + 2*(x.testBit i).toNat + 4*(y.testBit i).toNat

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem tuple_digits : encode 6 36 56 = [0, 1, 3, 4, 4, 6] := by decide

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.forest (h : Physical t p) (xs : List Nat) (ok : cycleOK xs)
    (all : ∀ x ∈ xs, assign p x = true) : False := by
  have slotEq (x : Nat) (hx : x ∈ xs) : slot (project x) (sheet x) = x := by
    have := ok.2.2 x hx
    unfold slot project sheet
    omega
  have seen (x : Nat) (hx : x ∈ xs) : Seen p (project x) (sheet x) := by
    have := ok.2.2 x hx
    apply (cell (by unfold project; omega) (by unfold sheet; omega)).mp
    rw [slotEq x hx]; exact all x hx
  have earlier (n : Nat) : ∀ i : Fin 52, i.val < n → ∀ x ∈ xs,
      col p i = project x → layer p i = sheet x → False := by
    induction n with
    | zero => intros; omega
    | succ n ih =>
      intro i hi x hx ci li
      let r : Fin 52 := ⟨(i.val+1)%52,by omega⟩
      have sub : xs.filter (near x) ⊆ [slot (col p r) (layer p r)] := by
        intro y hy
        obtain ⟨mem,edge⟩ := List.mem_filter.mp hy
        obtain ⟨j,cj,lj⟩ := seen y mem
        have close : i.val+1=j.val ∨ j.val+1=i.val := by
          apply (h.ord.2 i j).mp
          unfold near at edge
          rw [← ci,← cj,← li,← lj] at edge
          split at edge
          · rename_i eq
            exact Or.inl ⟨(layer_eq p i j).mp eq,(adj_pack _ _).mp edge⟩
          · rename_i ne
            exact Or.inr ⟨mt (layer_eq p i j).mpr ne,pack_injective (beq_iff_eq.mp edge)⟩
        rcases close with f|f
        · have jr : j = r := Fin.ext (by simp [r,Nat.mod_eq_of_lt (show i.val+1<52 by omega)];omega)
          subst j
          rw [cj,lj,slotEq y mem]
          exact List.mem_cons_self
        · exact (ih j (by omega) y mem cj lj).elim
      have b := List.Nodup.length_le_of_subset (ok.2.1.sublist List.filter_sublist) sub
      have a := (ok.2.2 x hx).2.2
      simp only [List.length_cons,List.length_nil] at b
      omega
  obtain ⟨x,hx⟩ := List.exists_mem_of_ne_nil xs ok.1
  obtain ⟨i,ci,li⟩ := seen x hx
  exact earlier 52 i i.isLt x hx ci li

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.failure (h : Physical t p) (x s : Nat) (hx : eligible x s)
    (no : ¬satisfied (assign p) x s) : bad (walk t p) x := by
  have bx := List.mem_range.mp (List.mem_filter.mp hx.1).1
  have cond := hx.2.2
  unfold satisfied at no
  by_cases z : mult x = 0
  · rw [if_pos z] at no
    have nw := mt (h.present_iff bx).mpr no
    simp [bad,nw,z]
  · rw [if_neg z] at no
    have yes := Classical.byContradiction no
    have hit : present (assign p) x := by
      have := hx.2.1
      rcases (show s=0 ∨ s=1 by omega) with rfl|rfl
      · exact Or.inl yes
      · exact Or.inr yes
    simp [bad,(h.present_iff bx).mp hit,show 2 ≤ mult x by omega]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.model (h : Physical t p) (cut : ∀ b, PoolCut (walk t p) b) :
    Model (assign p) := by
  refine ⟨?_,?_,h.upper,h.lower,fun _ _ => bits,h.conflict,h.forest,?_,?_⟩
  · intro x s hx hs
    have bx : x<64 := by
      simp [ports] at hx;omega
    exact (cell bx hs).mpr (h.both x s hx hs)
  · intro x bx out a b
    obtain ⟨i,ci,li⟩ := (cell bx (by decide)).mp a
    obtain ⟨j,cj,lj⟩ := (cell bx (by decide)).mp b
    apply out
    rw [← ci]
    exact h.sameCol i j (ci.trans cj.symm) (by intro e; subst j;omega)
  · intro x s hx free
    apply Classical.byContradiction
    intro no
    have cap := cut true
    unfold PoolCut at cap
    have b := h.failure x s hx no
    have pay := List.countP_pos_iff.mpr ⟨x,hx.1,b⟩
    have one : allowance ≤ 1 := by decide
    have expensive : 3 ≤ mult x := by omega
    have occ : (walk t p).contains x = true := by
      unfold bad at b
      split at b
      · assumption
      simp at b
      omega
    have e : costly (walk t p) x := by rw [costly,occ]; simp [expensive]
    have more := List.countP_pos_iff.mpr ⟨x,hx.1,e⟩
    omega
  · intro x s y u hx hy ne
    by_cases a : satisfied (assign p) x s
    · exact Or.inl a
    right
    apply Classical.byContradiction
    intro no
    have cap := cut true
    unfold PoolCut at cap
    have one : allowance ≤ 1 := by decide
    have sub : [x,y] ⊆ (columns true).filter (bad (walk t p)) := by
      intro v hv
      rcases List.mem_cons.mp hv with rfl | hv
      · exact List.mem_filter.mpr ⟨hx.1,h.failure _ _ hx a⟩
      rw [List.mem_singleton.mp hv]
      exact List.mem_filter.mpr ⟨hy.1,h.failure _ _ hy no⟩
    have m := List.Nodup.length_le_of_subset (by simp [ne]) sub
    rw [List.countP_eq_length_filter] at cap
    simp only [List.length_cons,List.length_nil] at m
    omega
end Q7.Orbit013446

namespace Q7.Orbit013446
open Cert013446
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem physicalSet {p : Path} {a b c d e : Nat} (len : a+b+c+d+e=47) (ord : Good p) (sh : Shape p a b c d e)
    (hb : 2≤b) (hc : 2≤c) (hd : 2≤d) (portsEq : ∀ x, x ∈ Ports p a b c d e len ↔ x ∈ ports) :
    Physical (cutsOf a b c d e len hb hc hd) p := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h, fun x hx => port_double h x ((portsEq x).mpr hx), ?_⟩
  intro i cr
  have hit : ∀ j : Fin 52, i.val+1=j.val → col p i = col p j := by
    intro j e1
    rcases step _ _ ord h.sh i j e1 with g|g
    · exact g.2.2.1
    · exact (g.1 cr).elim
  apply (portsEq _).mp
  simp only [Ports,List.mem_cons,List.not_mem_nil,or_false]
  simp only [Cuts.cross,cutsOf] at cr
  rcases cr with f|f|f|f
  · left; exact congrArg (col p) (Fin.ext f)
  · right; left; apply hit; simp; omega
  · right; right; left; apply congrArg (col p); apply Fin.ext; simp; omega
  · right; right; right; apply hit; simp; omega


set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem bridgeSet (p : Path) (a b c d e : Nat) (len : a+b+c+d+e=47)
    (ord : Good p) (sh : Shape p a b c d e) (hb : 2≤b) (hc : 2≤c) (hd : 2≤d)
    (ports : ∀ x, x ∈ Ports p a b c d e len ↔ x ∈ [0, 6, 36, 56]) :
    let w := walk (cutsOf a b c d e len hb hc hd) p
    (∀ x, x ∈ w ↔ ∃ i, col p i = x) ∧ ∀ color : Bool, PoolCut w color := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h.mem,geometry _ ?_ h.nd List.length_ofFn h.pairs ?_⟩
  · intro x hx
    obtain ⟨i,rfl⟩ := (h.mem x).mp hx
    exact pack_lt (p i).2
  · intro x hx
    exact h.degree x (port_double h x ((ports x).mpr hx))


end Q7.Orbit013446


open Q7.Orbit013446 Cert013446


namespace ReplayFast

def Sat (f : Nat → Bool) (m : Nat) : Prop :=
  ∃ i, m.testBit i = true ∧ f (i / 2) = (i % 2 == 0)

def merge (x y k : Nat) : Nat :=
  (x ^^^ (2 ^ (2 * k))) ||| (y ^^^ (2 ^ (2 * k + 1)))

theorem merge_sound {f : Nat → Bool} {x y : Nat} (a : Sat f x) (b : Sat f y) (k : Nat) :
    Sat f (merge x y k) := by
  obtain ⟨i, h, e⟩ := a
  obtain ⟨j, g, d⟩ := b
  by_cases u : 2 * k = i
  · by_cases v : 2 * k + 1 = j
    · subst i j
      have e' : f k = true := by simpa [Nat.mul_div_cancel_left _ (by decide : 0 < 2)] using e
      have d' : f k = false := by
        have h1 : (2 * k + 1) / 2 = k := by omega
        have h2 : (2 * k + 1) % 2 = 1 := by omega
        rw [h1, h2] at d
        exact d
      rw [e'] at d'; cases d'
    · refine ⟨j, ?_, d⟩
      simp [merge, Nat.testBit_or, Nat.testBit_xor, Nat.testBit_two_pow, v, g]
  · refine ⟨i, ?_, e⟩
    simp [merge, Nat.testBit_or, Nat.testBit_xor, Nat.testBit_two_pow, u, h]

theorem or_sound {f : Nat → Bool} {x y : Nat} (a : Sat f x) : Sat f (x ||| y) := by
  obtain ⟨i, h, e⟩ := a
  exact ⟨i, by simp [Nat.testBit_or, h], e⟩

theorem refute {f : Nat → Bool} (h : Sat f 0) : False := by
  obtain ⟨i, a, _⟩ := h
  simp at a

def evenMask (n : Nat) : Nat := (4 ^ n - 1) / 3

theorem evenMask_succ (n : Nat) : evenMask (n + 1) = 1 + 4 * evenMask n := by
  have hdiv : ∀ t, 3 ∣ (4 ^ t - 1) := by
    intro t
    induction t with
    | zero => exact ⟨0, rfl⟩
    | succ k ih =>
      obtain ⟨q, hq⟩ := ih
      have hgk : 1 ≤ 4 ^ k := Nat.one_le_pow k 4 (by decide)
      refine ⟨4 * q + 1, ?_⟩
      rw [Nat.pow_succ, Nat.mul_comm]
      omega
  unfold evenMask
  have h4 : 4 ^ (n + 1) = 4 * 4 ^ n := by rw [Nat.pow_succ, Nat.mul_comm]
  have hge : 1 ≤ 4 ^ n := Nat.one_le_pow n 4 (by decide)
  obtain ⟨q, hq⟩ := hdiv n
  omega

theorem evenMask_even (n : Nat) : ∀ k, (evenMask n).testBit k = true → k % 2 = 0 := by
  induction n with
  | zero => intro k hk; simp [evenMask] at hk
  | succ n ih =>
    intro k hk
    rw [evenMask_succ] at hk
    match k with
    | 0 => rfl
    | 1 =>
      have : (1 + 4 * evenMask n).testBit 1 = false := by
        rw [Nat.testBit_succ]
        have h1 : (1 + 4 * evenMask n) / 2 = 2 * evenMask n := by omega
        rw [h1, Nat.testBit_zero]
        have h2 : (2 * evenMask n) % 2 = 0 := by omega
        simp [h2]
      rw [this] at hk; cases hk
    | k + 2 =>
      rw [Nat.testBit_succ, Nat.testBit_succ] at hk
      have hdiv : (1 + 4 * evenMask n) / 2 / 2 = evenMask n := by omega
      rw [hdiv] at hk
      have := ih k hk
      omega

def res (mask x y : Nat) : Nat :=
  let m := (x &&& (y >>> 1)) &&& mask
  if m != 0 then
    let p := m ^^^ (m &&& (m - 1))
    (x ^^^ p) ||| (y ^^^ (p * 2))
  else
    let m2 := ((x >>> 1) &&& y) &&& mask
    if m2 != 0 then
      let p := m2 ^^^ (m2 &&& (m2 - 1))
      (y ^^^ p) ||| (x ^^^ (p * 2))
    else
      x ||| y

theorem res_sound {f : Nat → Bool} {n x y : Nat} (a : Sat f x) (b : Sat f y) :
    Sat f (res (evenMask n) x y) := by
  unfold res; dsimp only; split
  · rename_i hm
    have hm0 : ((x &&& (y >>> 1)) &&& evenMask n) ≠ 0 := by intro h; simp [h] at hm
    obtain ⟨j, hj_bit, hj_eq⟩ := lsb_pow2 _ hm0
    have hmask : (evenMask n).testBit j = true := by simp [Nat.testBit_and] at hj_bit; exact hj_bit.2
    have hev : j % 2 = 0 := evenMask_even n j hmask
    have hj2 : j = 2 * (j / 2) := by omega
    rw [hj_eq, hj2, show 2 ^ (2 * (j / 2)) * 2 = 2 ^ (2 * (j / 2) + 1) by rw [Nat.pow_succ]]
    exact merge_sound a b (j / 2)
  · split
    · rename_i hm2
      have hm0 : (((x >>> 1) &&& y) &&& evenMask n) ≠ 0 := by intro h; simp [h] at hm2
      obtain ⟨j, hj_bit, hj_eq⟩ := lsb_pow2 _ hm0
      have hmask : (evenMask n).testBit j = true := by simp [Nat.testBit_and] at hj_bit; exact hj_bit.2
      have hev : j % 2 = 0 := evenMask_even n j hmask
      have hj2 : j = 2 * (j / 2) := by omega
      rw [hj_eq, hj2, show 2 ^ (2 * (j / 2)) * 2 = 2 ^ (2 * (j / 2) + 1) by rw [Nat.pow_succ]]
      exact merge_sound b a (j / 2)
    · exact or_sound a

/-- Compact sparse clause decoder: packs 13-bit literal indices (supports up to 4,096 vars). -/
def mkLits : Nat → Nat → Nat
  | 0, _ => 0
  | n + 1, v => if v == 0 then 0 else (1 <<< (v &&& 8191)) ||| mkLits n (v >>> 13)

inductive Store4 where
  | tip : Nat → Store4
  | node : Store4 → Store4 → Store4 → Store4 → Store4

def lf (v : Nat) : Store4 := .tip (mkLits 64 v)

def get4 : Store4 → Nat → Nat
  | .tip v, _ => v
  | .node a b c d, i =>
    let r := i % 4; let q := i / 4
    if r < 2 then if r == 0 then get4 a q else get4 b q
    else if r == 2 then get4 c q else get4 d q

def put4 : Nat → Store4 → Nat → Nat → Store4
  | 0, _, _, x => .tip x
  | n + 1, .tip v, i, x =>
    let t := Store4.tip v; let r := i % 4; let q := i / 4
    if r < 2 then
      if r == 0 then .node (put4 n t q x) t t t else .node t (put4 n t q x) t t
    else
      if r == 2 then .node t t (put4 n t q x) t else .node t t t (put4 n t q x)
  | n + 1, .node a b c d, i, x =>
    let r := i % 4; let q := i / 4
    if r < 2 then
      if r == 0 then .node (put4 n a q x) b c d else .node a (put4 n b q x) c d
    else
      if r == 2 then .node a b (put4 n c q x) d else .node a b c (put4 n d q x)

def Good4 (f : Nat → Bool) (s : Store4) : Prop := ∀ i, Sat f (get4 s i)

theorem put4_sound {f : Nat → Bool} (n : Nat) {s : Store4} (h : Good4 f s) (i : Nat) {x : Nat} (hx : Sat f x) :
    Good4 f (put4 n s i x) := by
  induction n generalizing s i with
  | zero => intro _; exact hx
  | succ n ih =>
    cases s with
    | tip v =>
      have hv : Good4 f (.tip v) := h
      have t := ih hv (i / 4)
      intro k; simp only [put4]
      split <;> split <;> (rw [get4]; split <;> split <;> first | exact t (k / 4) | exact hv 0)
    | node a b c d =>
      have ha : Good4 f a := fun j => by
        have := h (4 * j); simpa [get4, show (4 * j) % 4 = 0 by omega, show (4 * j) / 4 = j by omega] using this
      have hb : Good4 f b := fun j => by
        have := h (4 * j + 1); simpa [get4, show (4 * j + 1) % 4 = 1 by omega, show (4 * j + 1) / 4 = j by omega] using this
      have hc : Good4 f c := fun j => by
        have := h (4 * j + 2); simpa [get4, show (4 * j + 2) % 4 = 2 by omega, show (4 * j + 2) / 4 = j by omega] using this
      have hd : Good4 f d := fun j => by
        have := h (4 * j + 3); simpa [get4, show (4 * j + 3) % 4 = 3 by omega, show (4 * j + 3) / 4 = j by omega] using this
      intro k; simp only [put4]
      split <;> split <;> (rw [get4]; split <;> split <;> first
        | exact ih ha (i / 4) (k / 4) | exact ih hb (i / 4) (k / 4)
        | exact ih hc (i / 4) (k / 4) | exact ih hd (i / 4) (k / 4)
        | exact ha (k / 4) | exact hb (k / 4) | exact hc (k / 4) | exact hd (k / 4))

def Claims4 (f : Nat → Bool) : Store4 → Prop
  | .tip m => Sat f m
  | .node a b c d => Claims4 f a ∧ Claims4 f b ∧ Claims4 f c ∧ Claims4 f d

theorem init4 {s : Store4} {f : Nat → Bool} (h : Claims4 f s) : Good4 f s := by
  induction s with
  | tip m => exact fun _ => h
  | node a b c d iha ihb ihc ihd =>
    obtain ⟨ha, hb, hc, hd⟩ := h; intro i; rw [get4]
    split <;> split
    · exact iha ha _
    · exact ihb hb _
    · exact ihc hc _
    · exact ihd hd _

inductive Prog where
  | w4 : Nat → Nat → Nat → Nat → Prog
  | seq : Prog → Prog → Prog

def stepTok (depth : Nat) (mask : Nat) (st : Store4 × Nat) (tok : Nat) : Store4 × Nat :=
  let tag := tok &&& 3
  let slot := tok >>> 2
  if tag == 0 then st
  else if tag == 1 then (st.1, get4 st.1 slot)
  else if tag == 2 then (st.1, res mask st.2 (get4 st.1 slot))
  else (put4 depth st.1 slot st.2, st.2)

def stepWord (depth : Nat) (mask : Nat) (st : Store4 × Nat) (w : Nat) : Store4 × Nat :=
  let st := stepTok depth mask st (w &&& 32767)
  let w := w >>> 15
  let st := stepTok depth mask st (w &&& 32767)
  let w := w >>> 15
  let st := stepTok depth mask st (w &&& 32767)
  stepTok depth mask st (w >>> 15)

def runProg (depth : Nat) (mask : Nat) : Store4 × Nat → Prog → Store4 × Nat
  | st, .w4 a b c d =>
    let st := stepWord depth mask st a
    let st := stepWord depth mask st b
    let st := stepWord depth mask st c
    stepWord depth mask st d
  | st, .seq p q => runProg depth mask (runProg depth mask st p) q

theorem stepTok_sound {f : Nat → Bool} (depth n : Nat) {st : Store4 × Nat}
    (hs : Good4 f st.1) (ha : Sat f st.2) (tok : Nat) :
    Good4 f (stepTok depth (evenMask n) st tok).1 ∧ Sat f (stepTok depth (evenMask n) st tok).2 := by
  unfold stepTok; dsimp only; split
  · exact ⟨hs, ha⟩
  · split
    · exact ⟨hs, hs _⟩
    · split
      · exact ⟨hs, res_sound ha (hs _)⟩
      · exact ⟨put4_sound depth hs _ ha, ha⟩

theorem stepWord_sound {f : Nat → Bool} (depth n : Nat) {st : Store4 × Nat}
    (hs : Good4 f st.1) (ha : Sat f st.2) (w : Nat) :
    Good4 f (stepWord depth (evenMask n) st w).1 ∧ Sat f (stepWord depth (evenMask n) st w).2 := by
  unfold stepWord; dsimp only
  have h1 := stepTok_sound depth n hs ha (w &&& 32767)
  have h2 := stepTok_sound depth n h1.1 h1.2 ((w >>> 15) &&& 32767)
  have h3 := stepTok_sound depth n h2.1 h2.2 (((w >>> 15) >>> 15) &&& 32767)
  exact stepTok_sound depth n h3.1 h3.2 (((w >>> 15) >>> 15) >>> 15)

theorem runProg_sound {f : Nat → Bool} (depth n : Nat) {st : Store4 × Nat}
    (hs : Good4 f st.1) (ha : Sat f st.2) (p : Prog) :
    Good4 f (runProg depth (evenMask n) st p).1 ∧ Sat f (runProg depth (evenMask n) st p).2 := by
  induction p generalizing st with
  | w4 a b c d =>
    unfold runProg; dsimp only
    have h1 := stepWord_sound depth n hs ha a
    have h2 := stepWord_sound depth n h1.1 h1.2 b
    have h3 := stepWord_sound depth n h2.1 h2.2 c
    exact stepWord_sound depth n h3.1 h3.2 d
  | seq p q ihp ihq =>
    unfold runProg
    have h1 := ihp hs ha
    exact ihq h1.1 h1.2

/-- Chunked splice: transfers ONLY the changed live slots between independent kernel theorems,
    resetting Lean's WHNF cache so peak RAM stays flat across arbitrary numbers of chunks! -/
def fits4 (s : Store4) : List (Nat × Nat) → Bool
  | [] => true
  | (i, v) :: t => (get4 s i == mkLits 64 v) && fits4 s t

def carry4 (depth : Nat) (s : Store4) : List (Nat × Nat) → Store4
  | [] => s
  | (i, v) :: t => put4 depth (carry4 depth s t) i (mkLits 64 v)

theorem splice4 {f : Nat → Bool} {depth n : Nat} {s : Store4} (hs : Good4 f s)
    {p : Prog} {a : List (Nat × Nat)}
    (ok : fits4 (runProg depth (evenMask n) (s, get4 s 0) p).1 a = true) :
    Good4 f (carry4 depth s a) := by
  have r := (runProg_sound (st := (s, get4 s 0)) depth n hs (hs 0) p).1
  induction a with
  | nil => exact hs
  | cons hd tl ih =>
    rcases hd with ⟨i, v⟩
    simp only [fits4, Bool.and_eq_true, beq_iff_eq] at ok
    apply put4_sound depth (ih ok.2) i
    rw [← ok.1]
    exact r i

theorem finish_prog {f : Nat → Bool} (depth n : Nat) {s : Store4} (hs : Good4 f s) (p : Prog)
    (he : (runProg depth (evenMask n) (s, get4 s 0) p).2 = 0) : False := by
  have h := (runProg_sound (st := (s, get4 s 0)) depth n hs (hs 0) p).2
  rw [he] at h
  exact refute h

theorem finish_target {f : Nat → Bool} (depth n : Nat) {s : Store4} (hs : Good4 f s) (p : Prog)
    {m : Nat} (he : (runProg depth (evenMask n) (s, get4 s 0) p).2 = m) : Sat f m := by
  have h := (runProg_sound (st := (s, get4 s 0)) depth n hs (hs 0) p).2
  rw [he] at h
  exact h


-- A source-format decoder only: returns the existing certified Prog, preserving each w4.
def packedGroup : Nat → Nat → Prog
  | 0, x =>
    let mask : Nat := 1152921504606846975
    .w4 (x &&& mask) ((x >>> 60) &&& mask)
      ((x >>> 120) &&& mask) (x >>> 180)
  | d + 1, x =>
    let n := 240 * 2 ^ d
    .seq (packedGroup d (x &&& ((1 <<< n) - 1))) (packedGroup d (x >>> n))

end ReplayFast

open ReplayFast ReplayFast.Store4
private abbrev w := ReplayFast.Prog.w4
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 524288 in
private def s2296180 : Store4 := (node (node (node (node (node (lf 286725) (lf 102816082665643) (lf 14832853147) (lf 3391803)) (node (lf 7748434236364146507923) (lf 1466419) (lf 15906726059) (lf 3482023)) (node (lf 121506840682651) (lf 139101174472891) (lf 7986667575) (lf 2080894)) (node (lf 24741763391523) (lf 9445602264933595480224) (lf 3260675) (lf 24741763391523))) (node (node (lf 11074117765) (lf 130304007577765) (lf 6376087639) (lf 3408201)) (node (lf 10256777031044749778962) (lf 20669939732) (lf 8389500973) (lf 3539325)) (node (lf 10805829787) (lf 69823350956087) (lf 8523833403) (lf 10805829787)) (node (lf 94569275629730) (lf 181426532859980) (lf 3260687) (lf 94569275629730))) (node (node (lf 83572548509828) (lf 12819243183) (lf 23623073824) (lf 3490139)) (node (lf 1261025489527668744) (lf 828762948696850582) (lf 140203773485231) (lf 139648446742556)) (node (lf 4362346527) (lf 106115691372719) (lf 208915598770268) (lf 4362346527)) (node (lf 127005875298467) (lf 6107619411) (lf 3522845) (lf 127005875298467))) (node (node (lf 1187857) (lf 35737416572945) (lf 13208400242012121219110) (lf 3457381)) (node (lf 32437673631771) (lf 11585104751532957909018) (lf 1007699) (lf 102266795671606)) (node (lf 106113677861009) (lf 9371806279240076607646) (lf 141304358887615) (lf 106113677861009)) (node (lf 128104447385737) (lf 999917878962176150) (lf 3457325) (lf 128104447385737)))) (node (node (node (lf 1335443) (lf 129205167022243) (lf 8389369947) (lf 3350935)) (node (lf 1946361877) (lf 417811) (lf 893035) (lf 3424627)) (node (lf 8117288054694580748428) (lf 106115557073053) (lf 17248755897) (lf 138553901154406)) (node (lf 3020202019) (lf 630853) (lf 3350935) (lf 3020202019))) (node (node (lf 1122313) (lf 8707709976289488486540) (lf 12913288357382577635358) (lf 3539273)) (node (lf 118208171548823) (lf 1499191) (lf 139104127393965) (lf 3441023)) (node (lf 10671579287) (lf 69823216705591) (lf 16980599003) (lf 10671579287)) (node (lf 30239724216359) (lf 15705260236) (lf 3211543) (lf 30239724216359))) (node (node (lf 9887797112474236461060) (lf 16040452267) (lf 811043) (lf 3318163)) (node (lf 119307817394327) (lf 106115288719513) (lf 139654017663150) (lf 1376296)) (node (lf 2214830097) (lf 140200686117023) (lf 1153060609606779068) (lf 2214830097)) (node (lf 1035927981531652258) (lf 14430134419) (lf 3227943) (lf 1035927981531652258))) (node (node (lf 10805715081) (lf 91880723694654925561987088) (lf 131407143297191) (lf 3408231)) (node (lf 10404368998033204142098) (lf 105015911276699) (lf 13651140118577370775602) (lf 126456051843126)) (node (lf 864779649611399312) (lf 175926223028272) (lf 1153061709118423230) (lf 864779649611399312)) (node (lf 8560118009301034123428) (lf 14564384921) (lf 3391797) (lf 8560118009301034123428)))) (node (node (node (lf 1409359877) (lf 11068262641749675245580) (lf 8389369885) (lf 3473729)) (node (lf 86321931657363) (lf 3959840787) (lf 68726792478765) (lf 3187075)) (node (lf 8117414157133615890572) (lf 1135011022429847708) (lf 15571026104) (lf 8117414157133615890572)) (node (lf 3020234789) (lf 6912925767) (lf 3514795) (lf 3020234789))) (node (node (lf 22541666230281) (lf 3288719403) (lf 140202699579551) (lf 3342667)) (node (lf 819742003801809042) (lf 11437512784544503578662) (lf 138554371571884) (lf 100065759117336)) (node (lf 14966579351) (lf 69823216672799) (lf 17114816699) (lf 14966579351)) (node (lf 10847144907794660253730) (lf 14832771277) (lf 3473689) (lf 10847144907794660253730))) (node (node (lf 95118293049477) (lf 8781505959783715651750) (lf 15772442787) (lf 3440993)) (node (lf 119309428072601) (lf 12416639129) (lf 202317522370608) (lf 139649252048936)) (node (lf 4362346513) (lf 140200551866543) (lf 69826975096895) (lf 4362346513)) (node (lf 1333091880732508168) (lf 12618104422856248672278) (lf 3457321) (lf 1333091880732508168))) (node (node (lf 7674638256168252833928) (lf 106114751766697) (lf 1071984270166769830) (lf 3539303)) (node (lf 102814874558611) (lf 7010609527555859234970) (lf 1859763) (lf 1572928)) (node (lf 6644080675) (lf 175926222913568) (lf 141304359002305) (lf 6644080675)) (node (lf 8560118009301034107016) (lf 6241869851) (lf 3522869) (lf 8560118009301034107016)))) (node (node (node (lf 4630683653) (lf 103915728511147) (lf 139103053652125) (lf 3211591)) (node (lf 30238247673875) (lf 12550824099) (lf 8389501005) (lf 3416479)) (node (lf 6375596059) (lf 35738356244511) (lf 8389615707) (lf 6375596059)) (node (lf 368677) (lf 4765294601) (lf 3244301) (lf 368677))) (node (node (lf 84122371432581) (lf 4228243495) (lf 23623090268) (lf 3424599)) (node (lf 13745439023113) (lf 100617327796375) (lf 8523735143) (lf 138548666662936)) (node (lf 35736342749213) (lf 106115691405495) (lf 1711436586065690716) (lf 35736342749213)) (node (lf 100617059377319) (lf 15906611405) (lf 3244315) (lf 100617059377319))) (node (node (lf 1302673) (lf 35737416605737) (lf 195720318058532) (lf 3539297)) (node (lf 7969822186296669536392) (lf 12416524441) (lf 1007735) (lf 1409068)) (node (lf 106113677910169) (lf 9371810785588751548590) (lf 14093884496544365527102) (lf 106113677910169)) (node (lf 128105521160359) (lf 119311441748167) (lf 3244331) (lf 128105521160359))) (node (node (lf 1812127763) (lf 864788446912544936) (lf 7315742763) (lf 3375473)) (node (lf 1286173) (lf 9224218816401005428890) (lf 8523800663) (lf 139650862661696)) (node (lf 15235063971) (lf 141300197744801) (lf 3162371) (lf 15235063971)) (node (lf 58827831877675) (lf 104576584825608357357961242) (lf 3473719) (lf 58827831877675))))) (node (node (node (node (lf 141839281831940) (lf 102815948431523) (lf 14967070875) (lf 3440955)) (node (lf 1220629) (lf 450611) (lf 16040943787) (lf 3506545)) (node (lf 121506572230797) (lf 103916399599773) (lf 13798732086115580952630) (lf 126458199326806)) (node (lf 2751766563) (lf 9445602264933327044768) (lf 3285391) (lf 2751766563))) (node (node (lf 11074183301) (lf 130304812884133) (lf 8523604059) (lf 3424585)) (node (lf 100615582834835) (lf 169328146415636) (lf 7315497005) (lf 3359103)) (node (lf 10805829783) (lf 69823350956079) (lf 8255266875) (lf 10805829783)) (node (lf 94569275629700) (lf 1794253) (lf 3326223) (lf 94569275629700))) (node (node (lf 24740957921293) (lf 16040468655) (lf 1859683) (lf 3539291)) (node (lf 119307280507029) (lf 855785096552431766) (lf 140203773452463) (lf 94569274638376)) (node (lf 35736342732825) (lf 106115691372703) (lf 141304224653533) (lf 35736342732825)) (node (lf 127005875364007) (lf 5839151123) (lf 3277089) (lf 127005875364007))) (node (node (lf 1140957193) (lf 4362477609) (lf 13208400238163494748198) (lf 3506533)) (node (lf 32437539397651) (lf 11585104749883086422042) (lf 1007667) (lf 105565330604086)) (node (lf 864779649745649816) (lf 1581121) (lf 141304358756543) (lf 864779649745649816)) (node (lf 128105521225897) (lf 972895731106496662) (lf 3522861) (lf 128105521225897)))) (node (node (node (lf 10872832132) (lf 1053937981860438178) (lf 6241869853) (lf 3375425)) (node (lf 1677893637) (lf 3959873587) (lf 8389501035) (lf 3252619)) (node (lf 8117414157133615939732) (lf 139101174472877) (lf 17181769944) (lf 139653412798566)) (node (lf 303139) (lf 565253) (lf 3416479) (lf 303139))) (node (node (lf 22541666164741) (lf 8707709974640019669132) (lf 140202699612375) (lf 3195211)) (node (lf 118209782161559) (lf 34638307581975) (lf 138554371817676) (lf 3539327)) (node (lf 12819095707) (lf 69823216705583) (lf 16980598971) (lf 12819095707)) (node (lf 56628540153895) (lf 1679437) (lf 3375385) (lf 56628540153895))) (node (node (lf 86321394720901) (lf 12819226791) (lf 7181492323) (lf 3342687)) (node (lf 119307280507017) (lf 12953526455) (lf 139654017630382) (lf 117659019165736)) (node (lf 4362346525) (lf 105015911309487) (lf 1139548160517701820) (lf 4362346525)) (node (lf 1384489) (lf 119861130453138) (lf 3260711) (lf 1384489))) (node (node (lf 11879456905) (lf 97318524526761) (lf 1071984270166999238) (lf 3424615)) (node (lf 87421711769747) (lf 105015911211163) (lf 2056419) (lf 138550679928886)) (node (lf 1335331) (lf 175926223028256) (lf 1153061708313116862) (lf 1335331)) (node (lf 8560081976655523119240) (lf 14564376728) (lf 3424565) (lf 8560081976655523119240)))) (node (node (node (lf 2483101701) (lf 11068532859376786292772) (lf 68725718491165) (lf 3506497)) (node (lf 86321931657349) (lf 12550856883) (lf 1024109) (lf 3219847)) (node (lf 4228128799) (lf 1564735) (lf 2056315) (lf 4228128799)) (node (lf 2751766533) (lf 179227241136199) (lf 3547567) (lf 2751766533))) (node (node (lf 1677860873) (lf 4228259887) (lf 122610177982622) (lf 3227987)) (node (lf 963857191877664914) (lf 11437512784544503578646) (lf 1957999) (lf 1245208)) (node (lf 14966841503) (lf 96111964126363120197550110) (lf 16846250171) (lf 14966841503)) (node (lf 10847144912193109418018) (lf 15906513101) (lf 3490073) (lf 10847144912193109418018))) (node (node (lf 112710479093893) (lf 1450033) (lf 195720318304324) (lf 3473761)) (node (lf 6789122479188201341064) (lf 106115288604825) (lf 202317522370608) (lf 100067101294636)) (node (lf 87045020344130017658339344) (lf 140200551866527) (lf 14093884496544902529118) (lf 87045020344130017658339344)) (node (lf 1333091880732491784) (lf 12618104419007622332438) (lf 3506473) (lf 1333091880732491784))) (node (node (lf 1204243) (lf 97318390276241) (lf 1071983720075411622) (lf 3359083)) (node (lf 120409073885339) (lf 9224227824150620029098) (lf 1728691) (lf 117660629778496)) (node (lf 2886000675) (lf 106115691421873) (lf 17249067201) (lf 2886000675)) (node (lf 1400875) (lf 8255168603) (lf 3359031) (lf 1400875)))) (node (node (node (lf 9463472261) (lf 97318390292621) (lf 138553297944780) (lf 3227975)) (node (lf 30238650343447) (lf 12550824083) (lf 8389500973) (lf 3441021)) (node (lf 4228112407) (lf 69823350956091) (lf 8389615675) (lf 4228112407)) (node (lf 303109) (lf 22012280900) (lf 3162383) (lf 303109))) (node (node (lf 92918464454789) (lf 7449468967) (lf 193520355475488) (lf 3490135)) (node (lf 18143619751945) (lf 105015642742935) (lf 8523735087) (lf 139648178307096)) (node (lf 2214846493) (lf 106115691405487) (lf 208915598884972) (lf 2214846493)) (node (lf 127005338443943) (lf 14832738445) (lf 3277083) (lf 127005338443943))) (node (node (lf 1433745) (lf 26941055115281) (lf 1892455) (lf 3375461)) (node (lf 7969822190145161576584) (lf 864792845495894168) (lf 974947) (lf 126455380754476)) (node (lf 88521223381137) (lf 9371810785588751548574) (lf 14093884494345342271550) (lf 88521223381137)) (node (lf 128104447402121) (lf 122610110881943) (lf 3309867) (lf 128104447402121))) (node (node (lf 82814444134824463330082835) (lf 864788446912544912) (lf 7449960491) (lf 3408241)) (node (lf 10478164982626875818004) (lf 9224227823600260169882) (lf 8523800631) (lf 1753174)) (node (lf 11476983971) (lf 7121298999747529801888) (lf 3195139) (lf 11476983971)) (node (lf 10994520702001000833058) (lf 14967087323) (lf 3506487) (lf 10994520702001000833058))))) (node (node (node (node (lf 1204357) (lf 129205167038635) (lf 9224371956933029675162) (lf 3522875)) (node (lf 1677893651) (lf 483379) (lf 9224444023324234498218) (lf 3539313)) (node (lf 121508719730829) (lf 139100906021037) (lf 17248887001) (lf 138552827412566)) (node (lf 2751766563) (lf 9445602263833815416992) (lf 3293443) (lf 2751766563))) (node (node (lf 13221798021) (lf 130303739076749) (lf 8523604055) (lf 3457353)) (node (lf 118207768879251) (lf 169328146415636) (lf 68726792233005) (lf 3383707)) (node (lf 12819112095) (lf 69823350956063) (lf 17114833147) (lf 12819112095)) (node (lf 1368103) (lf 1925325) (lf 3358995) (lf 1368103))) (node (node (lf 24740957888517) (lf 11745452199) (lf 843875) (lf 3277149)) (node (lf 88520954929289) (lf 855784546461073558) (lf 139654017663206) (lf 100066832859176)) (node (lf 2214830105) (lf 140200686117047) (lf 1153060609606910172) (lf 2214830105)) (node (lf 819750800968704162) (lf 1522266157846519826) (lf 3391779) (lf 819750800968704162))) (node (node (lf 2214731785) (lf 3288670225) (lf 131407277777063) (lf 3539301)) (node (lf 50031738724379) (lf 105016045559987) (lf 811091) (lf 1490998)) (node (lf 864779649745649808) (lf 35738356162593) (lf 1153061709118554334) (lf 864779649745649808)) (node (lf 128105521160329) (lf 999917878962077846) (lf 3178801) (lf 128105521160329)))) (node (node (node (lf 1089541) (lf 1417261) (lf 8389369933) (lf 3408193)) (node (lf 1946329093) (lf 3691405347) (lf 7315742765) (lf 3277175)) (node (lf 8117414157133615939724) (lf 139101174472861) (lf 17181769912) (lf 139654889193596)) (node (lf 3020234789) (lf 1671365) (lf 3449251) (lf 3020234789))) (node (node (lf 1677795333) (lf 8707709976289488437388) (lf 122610245099679) (lf 3244363)) (node (lf 118209782145171) (lf 65425170161703) (lf 138554371817644) (lf 92369177608216)) (node (lf 14966579355) (lf 69823216705567) (lf 17114816747) (lf 14966579355)) (node (lf 56628540137507) (lf 5167947789) (lf 3408153) (lf 56628540137507))) (node (node (lf 95117487743109) (lf 16040452263) (lf 15772475619) (lf 3375457)) (node (lf 88520954912905) (lf 101717107875993) (lf 24696963180) (lf 126455112319016)) (node (lf 2214797329) (lf 105015911309471) (lf 1153060608667254972) (lf 2214797329)) (node (lf 1333091880732508196) (lf 1761367) (lf 3408169) (lf 1333091880732508196))) (node (node (lf 11879587985) (lf 106114751783085) (lf 1071984270166999206) (lf 3457383)) (node (lf 102815008792731) (lf 102816351084699) (lf 2056403) (lf 139650191573046)) (node (lf 2617548835) (lf 1441187619047604256) (lf 1148555359906676926) (lf 2617548835)) (node (lf 8560118005452542083208) (lf 6376104027) (lf 3473717) (lf 8560118005452542083208)))) (node (node (node (lf 4630618117) (lf 11068532859376786243596) (lf 12839492372788972978204) (lf 3522881)) (node (lf 83572884127876) (lf 12282388643) (lf 893005) (lf 3375485)) (node (lf 6375612447) (lf 35738356244535) (lf 8523849851) (lf 6375612447)) (node (lf 335909) (lf 1753287) (lf 3383707) (lf 335909))) (node (node (lf 2751602697) (lf 7449485359) (lf 139652943790238) (lf 3277139)) (node (lf 963870386419851410) (lf 11437512780695877238806) (lf 7449960551) (lf 117657945423896)) (node (lf 8191210140627843104918) (lf 96114251527134608856825886) (lf 16846119099) (lf 8191210140627843104918)) (node (lf 100616656707747) (lf 14832738501) (lf 3522841) (lf 100616656707747))) (node (node (lf 112711552966797) (lf 3288719401) (lf 195720318304292) (lf 3490145)) (node (lf 7969714099905612644488) (lf 12953526441) (lf 24696963120) (lf 102266124582956)) (node (lf 88521357631641) (lf 140200551833775) (lf 14093884496544902529086) (lf 88521357631641)) (node (lf 92919941079177) (lf 12618104422856248573974) (lf 3522857) (lf 92919941079177))) (node (node (lf 1543675923) (lf 106114751766673) (lf 15638257833) (lf 3441003)) (node (lf 120409073868947) (lf 9224227824150620029082) (lf 137454121795762) (lf 126456722931776)) (node (lf 87650737709102135901454371) (lf 106115691389089) (lf 17249050817) (lf 87650737709102135901454371)) (node (lf 32438747504683) (lf 6376087579) (lf 3408183) (lf 32438747504683)))) (node (node (node (lf 10000343173) (lf 103915460059301) (lf 121510666272924) (lf 3260743)) (node (lf 47832447000599) (lf 3422855189) (lf 7315497005) (lf 3473789)) (node (lf 6375596055) (lf 35738356211759) (lf 8523833451) (lf 6375596055)) (node (lf 95119098552483) (lf 22012280840) (lf 3211535) (lf 95119098552483))) (node (node (lf 92919001325701) (lf 7449600047) (lf 193520355475488) (lf 3539287)) (node (lf 1261025489527685140) (lf 855785096552530086) (lf 140203773485287) (lf 1277980)) (node (lf 35736342749209) (lf 106115691405471) (lf 208915598884956) (lf 35736342749209)) (node (lf 127005875314855) (lf 8707854109071898083468) (lf 3326235) (lf 127005875314855))) (node (node (lf 1433759) (lf 3288703017) (lf 61029808136231) (lf 3391845)) (node (lf 7969822190145161560200) (lf 1531963) (lf 974899) (lf 138550008840236)) (node (lf 106113677893785) (lf 9371810785588751483038) (lf 141304358985919) (lf 106113677893785)) (node (lf 128104984289445) (lf 119311441649815) (lf 3391789) (lf 128104984289445))) (node (node (lf 10403111059) (lf 864788446912512144) (lf 109412288176133265261609002) (lf 3441009)) (node (lf 10478164982626875768844) (lf 106115557187757) (lf 7986798679) (lf 1884262)) (node (lf 8338730055520019054755) (lf 9445602264933595545776) (lf 3227907) (lf 8338730055520019054755)) (node (lf 10994736874783114616866) (lf 14832853203) (lf 3522871) (lf 10994736874783114616866))))) (node (node (node (node (lf 1335429) (lf 129205167055019) (lf 1810525) (lf 3277119)) (node (lf 1946329107) (lf 417827) (lf 1941613) (lf 3359091)) (node (lf 6936696433977169445004) (lf 139100906021021) (lf 17248886969) (lf 139652339056726)) (node (lf 3020202019) (lf 1613893) (lf 3326211) (lf 3020202019))) (node (node (lf 7231862348606289805445) (lf 6936768500368374268044) (lf 8523603999) (lf 3490121)) (node (lf 100615985504407) (lf 20669825044) (lf 139104127639725) (lf 3408255)) (node (lf 14966595743) (lf 34638576148511) (lf 16980599019) (lf 14966595743)) (node (lf 30239321546787) (lf 1925339) (lf 3178773) (lf 30239321546787))) (node (node (lf 42334217805837) (lf 12819226795) (lf 876643) (lf 3211615)) (node (lf 101715631349911) (lf 106115288719529) (lf 131407344877742) (lf 105564391079976)) (node (lf 35736342732817) (lf 140200686117039) (lf 1153060609606910140) (lf 35736342732817)) (node (lf 1035927981531660455) (lf 14698602707) (lf 3211559) (lf 1035927981531660455))) (node (node (lf 11879456909) (lf 4362477585) (lf 128108608413863) (lf 3359079)) (node (lf 10404224882845128286226) (lf 103916399648923) (lf 811059) (lf 117659958689846)) (node (lf 864779649745617040) (lf 1441187619047604256) (lf 1153061709118554302) (lf 864779649745617040)) (node (lf 6789194545579406164104) (lf 999917328870719638) (lf 3375413) (lf 6789194545579406164104)))) (node (node (node (lf 872488965) (lf 26941055131685) (lf 6241755165) (lf 3440961)) (node (lf 10182728842672787832836) (lf 3691405331) (lf 7315742765) (lf 3449251)) (node (lf 8117414155484147122316) (lf 139100905906333) (lf 17181638840) (lf 8117414155484147122316)) (node (lf 24741763391493) (lf 1630279) (lf 3482023) (lf 24741763391493))) (node (node (lf 2751537157) (lf 1433647) (lf 140202699612319) (lf 3260747)) (node (lf 118209782210711) (lf 65425170161687) (lf 130307833036972) (lf 94568200896536)) (node (lf 12819095703) (lf 69823216672815) (lf 17114816731) (lf 12819095703)) (node (lf 56628540203047) (lf 7315628109) (lf 3424537) (lf 56628540203047))) (node (node (lf 95118293082253) (lf 16040583343) (lf 15504007331) (lf 3408225)) (node (lf 101715094446217) (lf 12416639145) (lf 202317522370608) (lf 138549740404776)) (node (lf 4362346521) (lf 140200551866551) (lf 2089087) (lf 4362346521)) (node (lf 1333088032240467976) (lf 12618104422856248672326) (lf 3424553) (lf 1333088032240467976))) (node (node (lf 14027071633) (lf 106114751783081) (lf 1044962122311188646) (lf 3506535)) (node (lf 120407194837147) (lf 138001260044443) (lf 2056371) (lf 1523770)) (node (lf 2885984291) (lf 1441187619047604256) (lf 17249067261) (lf 2885984291)) (node (lf 8560118009301034123400) (lf 6241869907) (lf 3506485) (lf 8560118009301034123400)))) (node (node (node (lf 2483200005) (lf 97318390292645) (lf 139103053766813) (lf 3547567)) (node (lf 1237015) (lf 12282388627) (lf 892973) (lf 3391869)) (node (lf 2080595991) (lf 35738356244527) (lf 8389615723) (lf 2080595991)) (node (lf 2751766533) (lf 1884359) (lf 3178765) (lf 2751766533))) (node (node (lf 2751668233) (lf 7449468971) (lf 6376103969) (lf 3359063)) (node (lf 1253401) (lf 105015642841255) (lf 8523735147) (lf 126454038577176)) (node (lf 1318945) (lf 96114251522628260181950494) (lf 2072701) (lf 1318945)) (node (lf 127004935774371) (lf 15906480325) (lf 3195163) (lf 127004935774371))) (node (node (lf 148437157003280) (lf 4362477615) (lf 195719646969892) (lf 3514795)) (node (lf 7969822190145161576596) (lf 12953526425) (lf 24696946736) (lf 105564659515436)) (node (lf 106113677910173) (lf 140200551833759) (lf 14093884496544902398014) (lf 106113677910173)) (node (lf 128104984289447) (lf 122610110882003) (lf 3195179) (lf 128104984289447))) (node (node (lf 1812111379) (lf 106114751733905) (lf 15638249640) (lf 3285391)) (node (lf 981871590655615122) (lf 9224227824150619963546) (lf 8523800679) (lf 138551351017536)) (node (lf 11208532131) (lf 141300197744817) (lf 141304291885248) (lf 11208532131)) (node (lf 32438613270563) (lf 6107586587) (lf 3424567) (lf 32438613270563)))) (node (node (node (lf 11074084997) (lf 130303739125925) (lf 1826911) (lf 3342663)) (node (lf 47832446984211) (lf 20669939748) (lf 8389501005) (lf 3506557)) (node (lf 6375858207) (lf 35738356211743) (lf 8523833435) (lf 6375858207)) (node (lf 95119098552453) (lf 22012264456) (lf 3244303) (lf 95119098552453))) (node (node (lf 92919001391241) (lf 11879702695) (lf 23623090208) (lf 3359067)) (node (lf 1261025489527685128) (lf 855785096552530070) (lf 131407411994799) (lf 117658213859356)) (node (lf 2214846489) (lf 140200686117051) (lf 1711436586065690716) (lf 2214846489)) (node (lf 127005338427555) (lf 1712332) (lf 3490077) (lf 127005338427555))) (node (node (lf 11678236816) (lf 4362477613) (lf 13208400242012121219142) (lf 3424613)) (node (lf 1269787) (lf 11585104751532957909034) (lf 1007715) (lf 139649520484396)) (node (lf 106113677893777) (lf 9371810785588483047582) (lf 141304358887647) (lf 106113677893777)) (node (lf 128105521160357) (lf 122609976533143) (lf 3440941) (lf 128105521160357))) (node (node (lf 12013723795) (lf 864788446778294416) (lf 16040960235) (lf 3457393)) (node (lf 88521223397517) (lf 106115557187741) (lf 7986798647) (lf 2064508)) (node (lf 1351717) (lf 9445602264933595545760) (lf 3252619) (lf 1351717)) (node (lf 10994736881380318601250) (lf 16846135515) (lf 3359035) (lf 10994736881380318601250))))))
set_option maxRecDepth 524288 in
private def p2296180 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x15e34880568bab185c2ea45e38c2e178a274c68f09d1188e347862282eb1a640ba46018d3218022cfc6570b3d18ee32b863a8c4f195c31346358d0219fa319c6810cd9189634086248b8b1a942e243f98d4a0fe203dc6a500f5140e346850289d31a24274447d8cea11f22e2c67308f90fe631f83f88b4b190c1fc459f8c820fe21e2c6330789166e31a83c482eb17140ba407b8b4a01ea02bc59b00ad16162cf80568007161400145818b02000a2c3c5870005211e2b0847f09910cd613183348ea70b343a9479f85261e7a3e7c293057d1e8e25387ce8b7f0a4c2df448385161e8a124c24909051186222846085ef0bdc02b457b8af6000a422c0cf00e11dce25982508c0b185c30245ff8d4a17fa162c06d0ee5031e15e80c70589210e2738454908302b415f46878d4a1a1a41fc20305e515f629982f286b703a4001857d0b710d661ad805d06b120f605782be907713bc2b443ff87fe0fec2b443bb87720eec11448398e660a9a41bc4ef057920d605583e490670a4c299820505e520c6299847f0acd169e25e85668b43145429e433584aa099419a85a700ad0bde33b85a085e30bdc27782f0905f0a0c3c4482d87fe100417a482b809e041a414c0a507c11d4e15f82bd014e1d4a413c1b9057917ae28a85ea904b0c4c04b82c290470d0c1a0805e90430a0c39e481f84ee1db21aac35506ae017a3d6c083054117ae2f587ad0a79120e241820a903b067410182269037080c0be48198a2a155a40bc04f02b604423e1c4ed0a92151c1fe87c2902b042c08383fd0776106a3bac2c70ee9204e1f183e5078e10d2408c70b09fe1bb2407c7070a021bb2406c27106f9202e28d8631882214f21d0c631074120262bb850e8fd306540e947c7888a1f1c3f484548cbb1a6432e474381821d0c150480785060ad23b8c2c1057e092c3b8480589c6139c29f88038be61152400c283053d1ffe04d80990e411ff60ca876f85060a8a2e8c76f0ba11fee29d87f98ea2135a3fbc09d0a020aca3bec39108c5179613a826d00bd09a613485e500ad198629d84530be71df433045b5892614ea2d7c68f0b5d164e2c985b48b3b167402b45958be61654305836a8feb0e44222845e8fe71c7415247f18a4a1c022c7c58f0ba11f4e25487d28fdf06f415e45cf8d1e173a3f6c0ad058118b631683a08fd703042e886810b611fa63b385cc8fcf02ac1f147e585b20fa428847e384c60dc23f0c0ab057d1f7e16b87dd87d2143a3edc1450fb300dc06047d782960dc23eac2cd057d031606281e68c5f06d415e418f831e074a2c1c3a10b0618ba3e9c055045916ce32b85b286cf0b0415e8097062602f41b387238e4616ba3e8c53f09be11523e7c305040a08aa3e6c2850e791f2e05582c08f1313fc0d582b08d2f146c19484fb0f1214ea32ec65d0d2e1f2622a84df0a751f1e0d581cc8e9b138c26e874c8f8b06ac0e74637829e1d5c29d41a38d4a18da0d0c1a1000e068a3e1c3b909020ea23e0c16104ee0b4c1c1433780ae0cdc2d3c5a10cee181a2bcc06d00bd023e001808f0af21a442d347bf814e017a3dec13706d51eee0bf829e8e831d042ff46a38d461a942f347b980da090c02f47b7897210942ac47b5850a0a7a3d9c44508a91ec628a853a8f5f1ccc29d47ad8d1e1a6a0b4c47f0992093c12482f282c7058c02c81688ab704b420184348ab3156c26c85588f57148416f47a989ba138c2ab47a78e3a0a7a3d2c24d048607ba3d1c4fb06520aca3d0c4e30a791e7e2df805f0f3b03b41a682f48b7f08042df479b897213323acc5710eb118ae31583a08b7f0d2c17945918b2216fa3ccc56f0a911e5e1a8835300bd1e5610182f8867b0cec19e4793884a155a3c8c26b00bd1e3e18385488f1b0d3c15f478b8422085423c81fe8f13155c3c3c74b0d291d862ba850c8ccf1d84333478586720afa3a9c1b900bd17a61b88765054d162e2f4858b0ea51e0e29285448c3b19dc30e47818a2a128429d477f8a3614f23bec6810d391dee0da829505811de62ba850e8eef0d142b3433d867a017a3bac1b906820b0a3b9c2410ee3049402f476f8b1e17b22e0c5930b81178634085e08edb09bc02f476b89ae11643b4c67b0ecf1a6432e45a98b5216de34985b68bbb1a642ee47658e2618322ebc6930bad197e347865e8b9719dc2e5474d8e9a0da23b1c74b0c991d8635286788ebf02f42f986a50b551d7602b83a10b3a1a4c315475b857a0b0409780b28eb314942a347578e5a0dc232ac6570ca91d5621d864f8d2e1a6432747538c1a0dc23a8c72b0cf51d3e3a586788e9b15543a2c7450d4519ae347866a8bfb164c2fe474b8d4a1a8a3a4c12900fa02c23a3c6a90bef1a3c2fb46398d521a3c31c47458d4a182a2f8c5930be11d0e2f486990b591d0635286948e7f0b5c28646878d0e13a230fc04f0459168e30f858980ae16242d1473d831a0a7a39dc199053d1ce60ca829e8e6f053c1b54735850a14fc15087338b1a1a6a398c28505411cbe1b5872d8c1a1cae34c86968e531a9433347278c161c9635285f28e471a3c30747218006015c2bd86930b3915fe001857d8afe15f238fc4550e3b17b438dc6810cc11c6614182a08c2b164c30a471780060e842be868b0c5916362c685ea8e2b146c29d47138d3217a22f2c59b0d221792388c30305d608a2387c25f06d1) (q (ReplayFast.packedGroup 6 0x1c94395860b12970dac24cc31f09321024206891e8a2f145c248853a893314f42a08519093101060f481ef003e01023c8c5f30f61126624c87909293102420686168b6318d42d849478352069c390428d851a0ad244cc31306d121f643684b911311f1e0ca87c68737114c43e839a928b11d428849438e56241a4a0c40d093215021d7c53d0a760ebc204862c927f183438986d4927b135c3fc87fb0d0a102420685170c2a24e23e2c4ff03561f141cc84629277124c22c493986d20dc4473831d02a21d72130c26102a20dc249bc131016924d612e87f892670a9c14f808b0d0124c62ce85850af624be3408085054124b6421829e910b098c0a783710c1e173c442492b8926135a494c7770ad614bc219483b8246049c41d47f98ff21502493c49b0a81249616788f492470e441cd49218926115248ec48b1239247e12b87910eba247628b853a923712ec25b875c8eab1d5429e48258c2a164c1b58825017d24662f8829e922f11d423849158ac2093c1ae491389261fea327c64f0a8124463068767121f124c47c478789261e1c3d8490d81561f9c1f284f30ac60afa485c5390c9e10e2484c19508b1241e28a85b4920b101c29e483b90760afa3afc75f0c9123de30786510cfa1aa41b785590f2605040a884bb096e147c3ae84d7075e10e2409c5fb0bee18ec35488f68e47172c1b8459787ca0f8c40984f3026620f202bc0570b2e0122269c36f0e46134a481c51d0a3e1d722d1c42510d2168c1c4839a920318541b448ff879e139422f48fd889a13d247dc72908bd23e60ca87b291ef0f44270879287ab0e3c1ea48f588ea143239cc497099d1b5614187388a5314a436a48f3884a10e2466c089054d22fe0a7836e8cdf063447546678cce117a335c45f0cde19ac31d86a9079e1384466476d85aa23c445f882302ae1db41be48f182be09dc1c248ef8ade159a476c56f0a1d1896312865291d7098c43348e989d21a6a473c31f02820daa470c4d70e4718d43084013811617a41b880130e45091612288e091cb066c151483f853220fa471c29b01e20bd22e5c5cb0c2523860bd820a91bf234421f48dd8596143a46dc28306420aca3c2c2930f09236622d847680ff01fc05a48d78592208c45ec2bd057e070c3df448f891e22f246ac3c107861c5a147c19104ba125c3e3428d851a0a3c2bd47578eae15023a7c5530e9e1332469c4c10acd1d463d88751099d23462d78650919f1c6c34e853a919b13e42128552919714ec3a884cc9193124c0ca853b0e660a7a463c4a110f10936237846b049a07122dec2e100f20b7c170847901d216f41d048c5893609743fd48c38ae61432460c2cb068a15cc1bf48bf8596208c1bf48bd888e21e2458c28b013622c245dc62d089215fa45cc5b701d122de09f809b017d22d625b85549167045c170418f84ca135a0c2c449030900ae015818e830306040d381cc90a30ac442882b291630c9c15948af863611ea12dc25b03a522b612e82630dad22ae198832f0b3906160c2845491530524220489b82960daa42ac31b10a9172e32a843e8b7704f418c836a8477044c08a855683631484213889a82e7148419584bb0aa9026629084fb062a0a2c1b5860b0e4a17fc3a5848305621eac17088730aae155404c809b047605cc1fa80e90362172c2dd4873863621ca453c30b1119229631a84d4914717240d948a18912111c22a489f812e02f244ec4b70912133a44dc32d0aad22663a784ce912f1d9414f4895862612cc2b348938c1a1c4c448c1950f69223e07182e2911b0e141bf83430bc9222e165850c910f1cc418d888691131d941b4458b8b161cc2443c76506d5221601b87e8910706342f4488186460c942c247eb8fd61fa243fc14f06e121f63b3862090f7148418d879290f3064422a48778ed2133a43ac5210f2521ce290886c8c73154c31c83ce8ed7097424b876a8e8b148418d83690e8a21b2438c655088121be25d85848f2713e43c9486d89ee12e42aa486b872a11ba434c423084e1d72433c03703a5219601581ce8087096c02182148fb702243ed4863861614a2430c5750ade1be242fc5d50c5107f60fe80c08e8f13ec0d484bb05621d1c2aa485d90aa216e30687130e79216604482a08bb70a84389860d0e6d11ee131836883fb18942d8400388f6000c2ed81fc8b5301e4050c0e90b52028242bc48709ad215612c83688a9b00dc1ce45298a921534293852909520ea2428c1a910a1214e189841f0ad121460d387fe909f097426b45a38b460e4a426c25f09ad1c8e39180c0909706440e9484989f60ac2423c12900fa02d23cfc303009e089a3c8c25709161d7230fc3030c3d1a962c4864a8d3312f422684848d2709cc3c8469186720bf4164837b0bca029c3e7468f84e20b4c1bd468d840615f41d4468b8a6a1012344c29b0532002a340c287051215fa1a6c0ed069a0bc233fc293069e19de29882f28ceb0bf413682750cd919ce21184250742160c2cd858708921a1a336c33d00be03b417840f5880214d407a865785320be2324c2830565190e14182b081eb14d400580f505360be207ac0f50015190610283a88c7f15fc24f862c8c570c0c3cf4609849e211a2c3c6090b0d16f630485bc8007192400145818cee16021e2c68b0789172634585c88c371a2c30d46178d2618aa2bdc6930af5) (ReplayFast.packedGroup 6 0x80c18182250cea14d4095853711f2044404a86910c6608a4243817b089e0e3c1d983ab13420cf4304822f00e10eae1c08385108a0cf21c7c1fb000e00241018303044a19d429a812b0a6e23e408880950d2218cc114848702f6113c1d4868d08fe0cf4117833b877e01c2117c02908e60e3c1178621073908be36489b90dc907ee18180070a6a080c33a8633044a05ec14c867702560b740b5813702ba2544117833b04a220fc34684b30a260eac364822702fe08a4243820d0d661c044e184090b62022c04285870afe0e842ec88a1088e07ec2e245b18fb216c426649c388b6168a4d0c007001204444d0837a9383121c18189bd0de226fe101865d062620fc289853b11921a6c273865f136924fe1818203044a04ac114867502fe124c378865d062620fc289853b11921a6c2cac4e70cbe11520dfc203044a0c0c11480070a6a0ea43468595037d236e190893e8257001c29a812b11b61bfa4dec2cb0c4523e61dd841a90ef21dc47c410d8772043245fc4e709b60ac2095c12b0dfd132629985310991158612184c88257080c1128303045219d437883030a56152c1818203044a08a433a852b04560a64179824105f204ac189825302f205dc0038535001210641d484850966151c2b0835f09ea0f2c4dd86b3117e229430849bb85a21f2a4dcc7130e561ff429c8083080e044232ec47b0cba1832112c0070a6a0c0c02a82250d1918ce0db86328ea3094c25c8750936f1a4c40e49b58452089c243817f08a924464d589110df126ae28a886d13561a9a4d9c6cf0da225cc366490f8dea1e263718789121d26c63fe86e8935f1b4443e86cc9223244423d49ad8a2a21b23c9c5150f251fde14187f6844b080c003853506060a6402a804f07520cf43cb84510cae14cc095862b06be091c1278225090926ae3b3896a91b712a425383a8837f09040df47898506236c3c441bf8cea0d7a0bdc17702f606fc3cf866c8bd302240a185e893530fa41ca493f927e0da24d3c56f0a4a26962a383b90a91212619488488f2b02343404535860603cc29a86890f290956132825510d119de19f867690ef12e443b49a3872e0f9a4d0c2d70129267e2ab823d0aa5195e2998656933b0804113457d8a6a03cc17a4481890215f24cdc38d004d20a61e48828933310342a0481b8a2a24743d8853d093e10243ae41838326060c2bf47c586260c542b485310ddd18ce14c844f033a206a2fcc195088a0a0c27f81ab056a115e2fa85f90ece163c31987c508ad247e18182f491b717f4332476b89f6236a335c0f30d1512c60c8876a895b11d4335427f895a0e94258427984f2016c13f48f7884a23da41dc267123d19b617f866c8d1b0a64346466b859e19aa34cc35710751746167894486db0b3c1b645958a5a1a621dec5d1053d087e10282f8843b129c2a342178b2a190a012c7330a8100160268005004a007c10e8217043e0bd403883bd020203da2e2c5c50cb5188e19c82930579168e28a84930a72242c34d869d0d3e109c31186350caa133422084b7097605342d1499790c61b623b4c49713221da43cd4995904620f402f434b852606e41a582bc93270a4c37749918332125c3d9476d8aea0c343b6480d861620324c7c37d06fe09bc4a84579897215e24c6c44f036e11b2335c66b0a211df6222877c931724741d7446387120e2c38b41898a620d3c2b341758516111427f81ad03ee062423181750cd111f625a81f908f91fce24b81990fe61eca4c4c04b020d261e26c853a8ccf199c266464f8822052c3274985828a1044327c64f088107b60f481ed04f5260e24988cf12d526060f4801f03dd25fe238846f09861fb24bec273007618be0cf81f081670a54317407d80fa02ca43ec515092621f24bdc32910e91d46249875092f31b742b786de92ef1bc412f86d892eb1bd412f86da92e7124c3c8896a92e30dec128895092df1bc42ba86fe92db15bc286496b89261eca4b4c4fb1156167421385568e43124c28a853909ee12e4118c6950e521182094c15106ca0b7c0b782310e4102ce09480b2805b022c01680c092cf0a540e082c0803b035c00e80da922b119c1cb47a5852a002a226c46f089a11c20f6c1e900d607b21b6c1bd08ea0db43d282bd09e221aa42cc0890d651e9623a87a5037a093c43587ed91ea06f422647a5837a0e5448b47558a2a10443aa46318a2a18c21b6c1bd06da0f7614b87ec86db11d4288866b11ea06f41b681ed03de1e940de844d08de0f7416082c3052a0a4c1bb800b122a067c02c827a889b13c422682bd0ac21322335c1bd08ea245c23683dd09e20b021b6c4750a220fa40de866b07ba0b041618281052a0c4c005801f007607a441182530d7a1bc40a5836d0c1a1c4c42c86b28cd706f423a891708de13c422782c1057a002c097824f0076017a31cc7130e560a7c271853e89c313842a94579872213e4212866b09be139431c4121824215e2123c247049605f24b2c19505120214151459b8c5a166c28e868692c7101c2204961834a079a45dc4471175257e169827704de208c02f8803814e0b0a3c0c8030f012576205895b884610e24acc4c3068e159a4abc0dd024603622e4c5c90b0925560c5819b0d0215ec04382a092a7062c2bf495182be055c02f4405868a0dfc1be883b0f7103be0778404929f094c0f7494d8bea))) (q (q (ReplayFast.packedGroup 6 0x6fe028810e82fb1e54153417b8b9206ca0bcc26311b505ae131872282d30ebc0428182823b1d3442d83688207127404a40f5831a0a9a067c1510b11031e1458848817706540e7409584b206341094041859e07a2004c71d0f69001e0038041012a02ec06380090df1031e05d86f500321da436b40bb85aa15d405d4095800e031c00c83630dfa12e44bb80950db1031e00c80c6801314ac1838299001215bc4d385470a92105c1d484510412120423f865709ea1e5c2b2810102060f2c1eb850b0a1e078c0f2833a818f0d8c02083070a56001c14c80c70db625d438581990ade269c2a384af0412120433f83130dd2222440040c780820c1c29582990012031c067811d0ade269c2a38549095e105c228848108fe13d407a856507960f5c28581d90a1d047608686de81eb0104295829909ea031c0678307001204344bc86df134e03d42a385490f8612bc20b817d08fe0f2c0ef856507ae142a086c283132206643d340f58a560a6427a83070ade269c3cb85490f86143417c817d03c2077408081030675031e0da80c6819f0c1c29582990da61bb412f89910ade269c3328547095e185444c8480818f0a6416782bd06260d3c36f825f1322240433240418082031c37b4041800e1c2400c86dd132219942f8819905320d8c40086eb059e06d415e834f0dee097c24b870d09720102063c0190dba001c38482d5017615cc3b4870c81770bfc478833d131d025624b8041899e19ec3b38990800f113c0db847508da010405d82cf0dfe113c14c80070a560c1c27a80950ade269c25e85490f8603d41d44095860e14ac14c80948177010422781b708ea11bc236829900121bfc29583070a2213d447a89a907b215bc3ad809582d20252020c2d5089e06dc23a846f08da0a644618511135202ec1ec84f50a6613242b0805b008102ee22781b710d50256227829909da152c1fe84190752082432b8485097e0bcc076835e8033070400c4065823602f200cc12b0606080c086867f044a00641a683a5098a033c0b58253023a0c4c41f851305e226dc154829905ba06fc04a80c7080e0ee41158177057a0b440bc81130a7a1a842f885d5054e074c0e680bb00ca08e419b89730d6d02561018303000e0894086867f069a26dc00c816b074a1314067811d062620fc2758299001205fc11581fb077201b4088817b012906fe36887510d9905ee16887cf0186048623b8510818f14dc4d98253062605ec063811101060a9c2c6869b0b69031e090823f018d05ee0038009012a05e409b811082f305ec1b8860d0e5616d20b5c3030406089400c810d069a0e9433f84c5019e26dc0958537044e05fc4d986f10406089c0bf8229090e26fa08ec303044a080c086834d136e19fc00c83a5025613140678537060605e44d9816b090e08a4129811d0dea21f437c4179860605fc1138195037d05ae29b89b30cba05aa067c339019d05ae48886f4821b00641d2812b0606080c1128299021a19d433b881d044e0eec0bf84c5019e0c4c19e815f0222020c1c786c90ffa179c392882f0df9033e1018303044a19d41138177003208a41d983bb000e00244b882510cda25440388111019e0252086c01902560c0c101822502d608bc12082c502f206744db822b01da04320bcc22f06060894095801902d6090416286c50d8e0c0c12082530626080c0e3817904560ee4088808306d2091e3b287188483080c40e822702f2071a117c16b025614dc1818203044a20fc178853101da26dc36386c50da20c840df822702fe26ca0dfc253135d05ae0ca816a82f71bd437c849310ed05ae0958493045d0476249865c803304ac18180070a6a080c11283a90d1a11442998313003208a424282530cea0904259816b023a132c33f890f08f6184431a8493099d047600c82030606001c29a83a90cae03b408e81be82d7080c18180070a6a0ea432b80ed044a26dc228868d048e04aa00cc303044a080c00385350752195c07689b70d1a0c4c095829904fa006436386750cee05ec11386d10d9a05fc4d54019832a09f418180070a6a1a34189812b040600640e086f5122219fc3c44019800e14d42438303044a080c346831302560a640b586750cee05ec19c801906790e3e37489ab0dd900660af806100321ecc37e40198cca17c432d838f0dd21c2c4d8851500310e3e3a58725105e26b4376427d800e14d41d48303044a080c32b80ed136e1a34228812b04fa091e0e081c78d9a071c0bf896b0cca17c44c184e3053d071e18982030532089c0be824704a6071c33f89ae84fb04ac0038535090e0c0c3468313032a19720fdc22702fa08fc13e41c183820654095811d038207ec243822f84421b5437242218bda163438d869b0f9107ee1128203060624fc11541c18c661b2208ec203023a0a6422781c102fa0884319893f0d910476112812b0c660c0c1018299089e07040be817f04522704364401983f60a0c0418111080e089c0bf8229090e14e44dc869b0bea1a9c32f893b136a006426d88bf10a20acc35d80750aae04744a341fb8506020c0888407044e05fc114848701f202dc29c89b90d3617d432f893b136a006426d82b300ea023a0bdc1fb0606001c29a82030cea18cc11282990cee04ac29b800911f2044404180950d2205ec26f85150da21bb43fe871d136905ee0fd80070012) (ReplayFast.packedGroup 6 0x11d437f816906f21b9427d847a86f315cc0558597122a26ec161836f06f200720b4c02d0d7605a435643398ae615d4239853509b2174427f84f906721b4227fc7070d9605a60b484930f2111ce38684f90e090cee16b82cb08e5048609084ff0676048403684750fca1322054c0d701ba02a401f805e863b0c7412b83688b33056c02f45878c6a0a2a2b0c3050a8d089629288ee8383024c005412182420cec0e084c907d2089427544dd80be0d5441e444d86aa1d4a0e0c533038206f423a82cf0ba226a44bf41c1859e23d401682cf08ea25b435c81bd09ba070435085f1053e1cec0bf86af03d209ac1ca844c89d70fa4168890d0a1d0cee378833b024215bc364852509ba065414f826309d5156e049803901b913561aa88bc82530504094428b84c61352090c1210515154640884f709f61ba2145c28b0e0114d640784fb09f21b9a239c6bb09f61ac2090c4730241143601e801d01b20b1401181e688e70b3c016847309920fa4281c0ab0b2e0896112850188ea0e5a239c2cf069a11d40de84730ba226a427ac46f08e213c415e824f0fd912260a5888688e71aec27c86b488cf119c2cb4121824211cc287835d89920fa40b2c4f50e0104862bb8473005a059423b834d07d204820b2c53708e6132428083e9015614442cb846713760b0c11c84f306de1bbc1f0855b02660d7421a805b07f600740b2896f055e137404980d701b204dc00d8251021e183418787130911140629b82af09eb13e437d44c9805a1aca24ac3e901560e5c2cb434d869a13dc27c870288ef1aec27b86b688e700b416886b287b710ac2b443d7837a26041b7439f860e0bd21b7c2970f4905a626d83d6823f0a4c3c640fd84420a7a036c6fb0a021b92016c39f06de047c0b4802d09b203f424a86f109fe01b437e86ff092626144c186bd0332090618486d881fb05a4016836f073e047c12084d909ea03f41a684c9068a124c48988cb04a612cc2398382873f0dbc0b4802d0a1e09043f8849508ee140c1cf850d061a13fc1a287770ad20f6c2158775098e0e9423f841d0f05143612087f1080a13fa281c11f0de111de1b7847680db0d14460837d00da101427782bd047e2652202c4050eed0dbe0b4802d0a1a11d41b7833b86761b221b7c53702d200b4287850d016e0fac1e6824108ea1c0422d811f0a6a17bc31386c904821c042a683930c3a140c154836f0de11226262829e86770cec37f44738d3224a208fc4730912053c26c811f0dfd122601684950a4a122429ac525005a14d2244c14f0bde163432a860f087e214c1b5447782d200b423b850c88e705a4016850d08ea11ca016c4950ae600b4378411f8dfa124c4c18913130e066c0c5826704ae1a8434f86150be219541b58931023e10fa016c14f0912136426e84931226261c13382570d421a7c30a85f10b2619541b5829f005a10fc0c5811f12610d361a6870a89130904157447b86761b421a6c4fd0e0d0b6e03e82f4855f1c042b786fe82d30b6c16a82cf09b2137437286f1029e05a437f848905420a7c0458085031615fc4c586a10c2a164c43f88e706d608cc157847b126105a616d82d50de20b3c3728501029e09041a6849502d2149429ac4dd05420a7c04481990d7a1b6418789a707f905de0bb81c48a671bf427e86fa89db097c43f44cb9146166216dc6c9099602dc16d849506760dbe01b84db0dca1bfc36a81950bda0dbc38d825d08aa13b436c44ff8dca13fc37e44cb88e60b2c378447388e61b22264c4cb099113d637984fd0de913b6243830b0eb113ae2f6858d0c6a183c26a889506d1132e27f84ca89931ba4280870281fb13243824015802a03f2265c4fd0dcd132627e8708898b06640ca86c2897f151420f8407087905a624a856f0ae61bc40b482cf0dfe136426e86e503ca1634150829f0116062c2498637130e099c12b86a11262185447341e5829e183c34d81e5129621fa1a6c5ef0b1a195430788e703ca0dc412b85890c9610fc22083ed085105a624a85730ade1bc436484d909ba053c37f82630c6e21fc1a6848b0c1a1c4c3958169054112662c6860f0fc5125612087008913053c2f7858d0b66183c34d887f06d60abc24c847b806602fa239c14f04c606541a644518e3e0a7a1fec547094e15241ecc41707510f5e0ca8920879f015411383bb004604421dec83307510906120828b89f61b92120c4f70dfa0a2c12084f909b21bfc37d84ad09660ece24988ca84830a2c16784750ec213e4120439f816e0faa120c475059e06f437d86f1095a053c25982410cb21a1421f84d5099a108c213825704ce1254244875c84831854120825113250a2e14586c8871f17ac14f428b876613e414584f7006e065419d86ff12de0ef431486590cca0e741cf838f11420e4c1c486d90c32218c30b840712b50ef60ca84dd12310ece14586f0871f136c1c743ab826e02f21c7c49710f10dbe26e83bd03a50a2e0ca828b11d50d3626e889706e10cee26c833989ba2322145c14f04c6174c2e786550c1e0dbc2a8843e84fb14ac2a5425186360daa120c5930c2a0b0415e8097062602fc1b78029129d08e614982c0845f10944094225859e1442104c5750602151a0fdc301137a0ce43b081d706f907960a8826706e1078e0ae868e83bf145425c88ca83b30e441e741c786261ef20e0c493130d)) (q (ReplayFast.packedGroup 6 0x1834389860b0e96053c0428187053a1ea42138178830f1d2c36c8977053e05fc0c381b70afe160437e84b910da1edc26f851f0b361274269411d8db213b430687130bba25dc0c6811d096e12ec42e824512660a1c21181fe838714ac0b58293073e03cc1de404188ea06f402041b7859e11d40de81ec82fb2164244417984be1c3c3068713053e1a04437874c82d71064254854a82ab106420b83a90c82129c11441398a3e108c2ab412b8c1a1c4c39d40258e761284012400d801a1c02068c475089e06da050c60d0e260664400409f827201562ce858512aa05f2006c6f1001a1b9419080550dfe02dc14183d9013e1bec3c986ab0be217f438c829f056210143b5409f80aa05e416c81c280ab1194378817905b2015404f89450dfa08e425c86f10642028435e889b0c161c943a5876b0ab21edc04b841f07ca1bea050c6f1060e0c3c37789770e89027e1f486fb084a0c8414180d1060e0c3c37786d910f61aac30a860506d21eac107816a80ab1194378832102f20b640068055128a1bf425c809f1136182c392874b0ed615643db8097083e1bec11c83e4813f05e416c800d08ca01544a286fd0b7a1af40bc82d9128a1bf43788465001a14443b486d90256028202ac6f106420fa437d8425045e025c04f805501a31af40a585cb113501561f486fb0de20a0c19080d100aa1bbc43d816b0d56066c30a85f10c0a055202ac537000e0152068c6f106421b644bb819911ee1634400405580aa034400540a185060f3419082d9016e0282054c497109902861ac86ef0a4202842f3860b0e6209441b48083026e094c06e80d703b6025c05486490bea17dc30086a905be15540f98772825713e429b812b0016067c1ed40d1812603420dfc0f3082e06fa050c52105060c8439285ff0e961dac17081b10aae01e41fa80a082ab148412884d90f6903460cf803d00a2009c1e980d102aa0e3413587d287bb0c1c1ee44f985b20f2405285110a020f8a0dbc1b708dd0f6e18782d9007a024c028895701ba009c0ad805f04d60f6c1c6447784d62672202c16d013e15821ecc14b08221012117c22f0c9105e60bc86f086bf246c481855482f31b240bc846480ab14ac1838091053603c447182f9040a08041af8107021601541ec421f853603c410f83a888cb003437241ff8bb218b40ff8102848f091c1b541bf812606fa228c5f10ff9033e0a080ce880b1cbc2d042c185360b021afc12506bd0f7607984f887a7014423b42c187921012040c9490b390036380800d01021744040800d0a5e0b3428142398a0214420e3c4e309be1142040c0810de1070e2bb87dc82d70c6c1e988748103003404082d110110206364800d05a216c428881c708ca05ac1688537060e070c37d80810db1071e168800d01560f742cb85a7122a007416182c104720c4c27986ef07c2148420f85570d5618540e345b18b6214ba2dec5790df516c61cb859785a202ac2cb45a78156259c005450f81da143a2ccc445118d036605580d901ae01a43b843d38d461ed21e1c3c300ea0f4a0cec19d0d26079a2b5c03d001505562a881548ac3005c047415582aa017a2a8c03f02b6034a29ac1550b31003600687008a6714ac2b0400d801a14ca122c259048914ce1f4852f8df615e437e450f82aa041a1aec41706b913fe078882b00bd13e620b810a82fb05f414f44f580a2002a26cc12906d1135620c8053022113262f98458801b0034239c2cd037a26a423a84f4801b0fa400686f10e021b240b5c6fb0d7a10940a5816a801b0034378870108e6145436488c50db20c0c23244738d92119418386fe801b1c0437886c9001a119637783cb912622ba006c2d1001a1bec04086ff0db2070e295829303850206212820d04b21bfc0408313048b0da4305860d0e961c4c3d4873c8387006431581c1009e056c40b8107082e106407883cb08ca0ea2040c52b0526238c1cf82bd05e603cc12283cb08c9003614982d10a6e145437d88c50db200640e08081001a002c305860d00a21d2c39587930a7a0c4c20382bf019204420e0c0910381003600c85150a6e0a4c168808100160034028847306260afc15e80a70192032c0e1805f02220184203882d110214f420d86810d420ed42f887bb004d11ce28a879306d61a9c09b872b120a0442040c293014603c404084731029125612c888288f706343da876510a911de088802708320e32239c0d102b61dc2233c8b30b79119629388fc87bb02b423383dc880b03c404043db895208b21aec41907510d36049803902b60352188c2cd037a0b0a0f7c1bd12bd05a629783da824314b42d34047893a011c10a40c3837a257c0f7406782c2056402f402d824205a4264802d08e60fa4299402d89920b5c3ee802d09920d341ae847300da0b5c1a2847712b21ddc2b48465137a0b0c06180c9014e10141c1805f0866179403383fb08060424188447789de14bc26a82bd00b21194219856a88e713241bcc2d70a1d0d7626482d7118600b21a6c4c905ae00b43b088ed11ea01b42928959068a1ddc2b4846505860af405180c3019603240538295114e0e0c02f84330342019c1d1899b00150cee2498339919e1152016c02d02ca0ce41f486b2867300b419d850e82d304840168573067605a423b834d092a15420b4c1210ae60d740908339005a15cc19d85750a22) (ReplayFast.packedGroup 6 0x43e0a782cf04d606e40f380290b6a20943504095852e2102036c53105260d3c1a5811f00320c0c2be84dd11c60794005403b8226020c37f86c9013202dc372803b0df601b404e88590116021414186bd012a1bbc28d83150fee17d42fd87130c0218ec40082df05c205bc087813d06460d6a087c315064902560a78303003214c437d809d06360c4c471800b033e014423b812300be03b4178810f020e081420381270ada131c23a80950cb21102091c051033e09cc30f879f056608141db84aa80771b9408986ff0d92026401d86ef062a02c60a783248077053c05b80830dca216435e8283011600b400c81af01620c4c1a883530e6e0c6c0ed805f0c16183404b81a500c209cc3928713058206b4400800b0dfa05fc01d847503d502c618180190a62238c005819f00a211dc05882470a0a14244be805f086203b42b682f105ea043c10284f3080e131c1f384691302094c14e40b18e9202c40918106848f0064298830311c6002c0cf805108ee0af40f2805f086203b41f084f305e90796028819f03c906be05b808310b21af4042808b079a153c12387370636076c306861301361c4c3958655100224740b6857b0afe191c1d78519035d091e18180190a620c4c3e288e3085610c4005819f00a211dc02f81e584e6187c159879f076e1902089c6ff0226079208fc53105260d3c08f830305b5044e364814f02260b3c377811f012e02f42d687130e560ac41504113864a0c6408941e58dfe1b9438c858d03c905c6142814f0e621d0c2f786550882102c12340e9850a00b434a86a10bfe18542f88371053e099c2ce89310b6e05c40b7868705c60f0407441138e620c842c5858d081a10240894325850a146c1b5860b0c1a17fc389872b05be0b8439887b50efe14ec0b7847900ee0fc4045863e86470fdc1fa83d0817f0c54405872d1135026605f86bd01321b62190c77f0e661cc215ac4110a8100260cc8009132102fe36c82b501f2126c276848d093a184c32a80be856b097c47084ec817f053c21f844107da160c3228414812b0a0c01686150be2164c2fe8371100202fc15a825302fe025218dc36b0e4e05f215fc19b12a503be21780ee857b0f1c21583e0856700ec0cf80268563138c2da429d89261d5a13ec283050a1b82128c72f0a75091e21f80330d4a10a2122c2cf07d623b211cc67d09a108c621085a4839b06440e641138d3620ea032c11300c906be214843e835b0ac415981af035a1ffa117c631011220e2114c52101c2109c3d482e08133097c04c421f8812085e2528491074107ce0cc81f28423112c22f411d805a0472107c1430112091a105c2671225082621f86250739001e016800683ff06940c141f389421e0207bc02d01ed07b623985d0800b0e8c00241bf891a06fa002c0590009030e16380c283b700b410b4063865e1d1a02bc06300ad070e18184fe837f148c23e41b7805a1d7a0c3c303037d05ae187816a830713f43be417d805a19220bcc02d0c85059e2958208815f02bc02f414784ce051c1b8409f8c2a17c41b4836b04ce095c04f4163892614544654155807e0372081c25f0e7103de1b1854f000d015e0078056815b15242958528800f001c37840a18a561e3a03ec681078a1a1a003c007001a1acc37f80a106421b9418d86ef05260c4c28a8577015a03dc36482cf057a24940d2849300fa1bf207bc263032621fc31b860d09161c4c39583af125e060a056c323064a14540568267110224cc2c6869b103502b643f86370c1a122c389872b12660eba050c7371286183204ac1a5005207aa03ec4b904621ec2003c00d0d66053c003807d0dde148418d82510c161d2c2aa84b3012a05f435e409586361acc0a782510c161d2c439860f0b9e03e418780a10db101f618283070db225dc04c86bc800f003400386bd00fa05f4377407d8d7a058c359852b012a0c4c19086e505260bd4081883f0b7e055436482cf057e01f405680af0016017c07b86930076013403883a3077d055613181950bd1040e36c8977013306642f440958d7a022444d860d0e260a9c0ca86c900261af444d860d0e26182c3a5836d030e0a82009c7190dc9001e003801306260c8418d86e503861bba009c0f9001a1acc0a780130dde1484128860b0e9621d443985550df61bf425983cb0d92026425686e480270034359814f0e6e004c37d84250b95004e00686b30e6e184c32a86110c6a1834389860b0e96001c295816b0026094c04a854b094e0ea407983c70d16107c21687a90f5a040a08ec09d045d040e07983dd021e013c0b34095803214ac20b8155043e13d2009c52b029e110420388570a95001e00686b3029e14dc36c897709da184c32a801306260c8418d832506461b9437782930a561e7417a82f301e602543648007059e0d2c105848112c609f204ac1f309da18342ee80f9029e063424a809502060844045848700ae09f4030841900be081c1d44013801a1acc36c84ed0c1e173c305874b12ee03e40a780130dde14843a285550966028605086e5023a072c04c40a189da182c3a588750df61bf4256847b0d91004e00686d900261b9435980a109d90476359866f0d91004e29582dd001a1acc149879d023a1b24167834b00be018416786d909da182c3a58977029e004c0bc83670bb606f40c3c4e310da1bf20bcc6d909da)))) (q (q (q (ReplayFast.packedGroup 6 0x7637d82cd01b6007406c80cd01960b1401181f1024a140441a41258196007437d812502aa1f9c1e384eb08690556065801d058a0b3437d80db01b20334011850103e1036e06586fb01560b3415b850d06dd007606586fb01560b3406d801d007e0dbc3e581b9037a017c09982b31069032e37d83e901560b343f0831109e60acc3f340c9888a124c28d8660818b00f431740c3850a1fca053c2cd014e02ac3ba815900ce06d2053c0cb014e031406480c3103e08fc0aa40c5818a05fc06188dd0ae615d4380857912e61c120acc0c5059a075401f88230585032e062877500ce032c061815582b21bea065c573047e077444540c582aa1bec16680cb018a07bc0dac3e901b5032e10881b9019606d2108c0cb018a08441668351103e0dcc40141b5814e0aec3e0805e82ab055406181598af21c02062c26f018905560658159089a0d143e040cb8ae6032c14a81a5036a06e40aa815900ce0a5c15a80c306c60ae443081c10e1a1b0420884930a821a5439481828573032c14a81a5036a06e40aa815900ce0a5c15a857901850ad606181c10ae615d435f87070e0a10443904297859a02ac1cb838e82ab019c16681550f7e035a14ac2cd06da079c0f7c03f104605643a940cb859a032c4118377007e0a52065c2cd03de029c065881f052b14140f841ef82b21f520f0c6bd0dfe124c15a41d787f610ca0acc2cd03c205640f381f1018a0ae415b83830a0a036a0acc2cd12be075c461881f02b2078416680a701a6020c138828101860a5427b81ee852b1fcc36f41ef92be069413880c309721184334876713221b620f0c297052a15aa061c1ef008207bc16680c3007e078419c831a81870b8c0614351859a079c062803f0719070e29883030122238c3cb835106a6056c0e14069803201a2137c26f00cd0b6e0d282ab07aa0b6a163c2c7037a188a0c9c19301161dba0cbc19710c90ede0168806839b00c40e6408f8786023a1c7c823104e2652177c3ff0751085e10b899881c7038c072871685d712bc1d3841c8403146c39a41af8d260d4c2b6812d035d01be208838e80d307041e5400585de080432082eb00be01bc0348005004e0edc11643cb8032042c08880f109e90f260c6825d10ce217c2a643c58caa10f21dec5e70e9625ea13ac49304e9081628d820482e314840b840af89fa02ba062c2d30189076627e81d8847f0b2c11f415585a60552108c2c70421001e4b68761000d050e079891e800f050c003407585fa01d2135c49304d50ebe0ca8972847f15cc1a28382818b019c0dc80c50ee9000e142851b005a1dfc190838f0d2a1c942ff874b000505560b0815482ef08fc0bb43ad82c20c6a1d1c0dd01a604c41cfc3e901690e760e5803a83f70b1c0fd4397807e036a114c30104510e36411838286db0b4c1bb8803103d0d2e166834a86d70b5c3b0436780121bba1adc2d506490916019839c80eb091403a81590bc906b621281ac84ff083413f410186060ec41dc805101da04042f283cf045a1c4410082ef05da001402f423b884e08ec21d4095812a1bf21acc98d0df907b60f686fc86971fbc37e4343928a1bf2020c0410df9034606886fc83df07bc37e433987ae1bf2188c3110df9048609086fc8187030c37e432d8c661bf2195c9170df90c9647a86fc8647249437e424d849a1bf218dc8d70df906ee0dd86fc862f130c37e430f897a1bf217dc44f0df906f60de86fc85c711d437e42dd88b6131a0e4c45b03910b6e23886fc859f11b437e42c188de1bf215ec46b0df90ace22d83968563022c47242a585a60c0403a837f04ee0cf2110c80504420a9214ec73b0332125c42142758d3e198c3e8421d86160872139c49b033203f2135c19501f9020618c831701021dfa064c06701921dd2123c2630fad043e48d810f099d09161c2837f04ea0cf211bc49b126908ce29583010aea1522056c20d05ba0c1400680ac84530b4c03a407d805a01f210fc519081214e2015c25d0055086600f807084230e141bf8343103d083e196822881470b3405182970aa21132102c2e10e8214ea0b6c49301f900362ba8017001904f629e821f0a7502961e480a507c5031e208892680eb0e141be81610679005e2928798800704f400b83290906031c3d5855500ea05b400141e584fa0a7a0edc52d11a507462518215075a116207ec0fd038e139c19c41cd84ca0742091c285024506be17a821905f5001e00386f8835b05143aa419d91d214fa0b8c32d05c204642ab416f896a08420a7c2850e75050e07b8700827b0cac16f82370aa9048e28d88c8823f1654152411384ba0732087c5530ab208cc48140e9836a067204cc4330ad900ee364803b013215bc292854f016e02c435e814301d21bbc42c810f048a0f34398858b0b1a095c0b8860f0b75043e292856f016203a437786bd0dca0c5410740e98a4a15bc05886bd060a14cc4d38549094e0ea41ff8313069e083c37240b1861e05ac1fe40af8c7a19c447f4095859e11d40de87ef09e211ba036c4ef0ad900ee37f81130076020c05b88590116021405b86c9059e026435e806d0dde02c40a786ef012a1bec28d8317063203a42da40958a361b241678099029e0c941898317063202cc04a800b033e043c08f84dd015e017c27982c3086206f44d1411f833e0184139859d008215ec37e818b1305) (ReplayFast.packedGroup 6 0x16e07b870109de13c42b3809907d2156c1a68507012e0b3c06786c8803f03ac00f81fb00a2024c0068111020e1004176850f01560ba4203829309de13c402d810b01420ea4137810102ee090c00785670372075c1f480dd01aa141c04b82cf0d92043c067c5f9019e1baa087c5f90dc5042e0fd809300a200340888107001e0e9402d82ed080213bc27884c1025e12142a1841a81d707ec0288093001a0444083840105da089c1dc83a9046a106a055c289033e0772006c535001a042c0ae86f1026e0a0407540a189de061c0b583a8801b043c18380ab06ba00b400680a0821f05740a88281026e1b240ca8499053d03ae12f812b06e102ae0878535040e13bc27880ab090a03ac13f810b83f6014408540eb821e03aa0a8c2970ded03ae07586fe825f1e5c0ed410f8156056c00787970449042e0cf827081d709ac36440ab8a6a1304007407f898206e203ac2d700e900be42382f905e204bc03f400f801e1c0407b86f112de1f7c37d802d05ae1bfc07580b7032a1094017899700ea06d420386ef0dca23cc3b1897a805f03dc378802f09621af405583890dde14840a940eb801e1c0407b896f0de21b243ef82d70b7a0c92068c22b021a0e12007c70101ee14540a883e913521bc437d816505ae10942bc849312161d3c203841109661af40ae810f0d92029c17180d106560af40e081bb088607cc115824103c60314034810b06c203ac007410f8e0203dc0a886f107d2124c0ca82d70e021454483833b051a043c377429784d61b1a0a8c1510e0203dc1bc86f082a314dc380857702a20b5c24989070d3a18d43cd834282a31c0429b857702a21bbc36482d70926241c146c195005a1a5434d869d0d3e1d2c32f86350caa2284484828d12560e240b3825304aa2064189837b026e057414b843c82a3054429b8577053a0b5c1a1429d82461b2214bc4110d790a5612086bc851f0144013416f8722111424987150a36032434a83890e521a1c0b788d4851b097424d84d6808f09740c68046849722443774233849607220dac2c9021a06d4033834104660df20b8c7670539043e26d84e70a361bec3808493120e109434a869d0ff6242c2ff874b0c6a0994206840902e2043a123c24705260eb2066c19501990a2e28d8251040a22e40474001831a096414f85ed0b1a163c307800103a5087622088d10fb10836293821c83c7078c36c40c5818a1b62055c20d015500be106802e835f06bc36c406980d21b62002c0050db1070e0e186d880eb01d436c414382861b62144c6930db10a1e44686d884f70cb436c421d843a1b62056c0ad0db1040608086d884f3247c36c40e981d21b62138c4770db102c605886d882d705ac36c4187830e1b62137c3cf0db1006600c86d884db083413c4263901a1b62130c20d1159096e34786d8849f179436c424987761b62123c6910db108fe1068248846b1e8c36c404f809e1b62026c04d0db1086e10d86d8846709b436c4231894e1b62116c20d095d014602886d88407080c36c422b84e21b62114c20d04f5089e11586d8844712a436c41a1841a068210bc22d0db1084611186d8841f0c1436c419f833e1b620fdc3030db100c6018825a83df093c16e41e38612078a096c12d0451077611386d883b3147445a41d58b321c120a9c49702921d3c33c86850d0612dc25d85ff0e96178c32a820f0086054a0e6c2630296091c30886130c6a195414584d70966121c25f8564837f097439c415385ee21a43ae85c3087e25740a9413d90460df207ac4930c9d033e13184930ff1020626b823509990046293847f0a8d000e03787b500061024008406f850601ba008c58d0d36179c2ff872505061454194877f0e2a120c2068466801f0bec0054001800209641b4818d047a229434e85ed0a2e03d414f801105120a1c3d08409081a1c5a000c25906e205041308369031a16742c285d700021a0414f858d0d3603dc1b483710282033c28b8081066e04f428c8217127100060008011001e0a9c2f6858d0bc21a6c3c58517010100ee01d86ac837b112c0df41b98a621e5c2b641b5914e1b620cec4fb066222ac4a3828c832f24743ae416785fa1b620acc2ab039a065c3ff41558a661b620a8c4930e2a1a7431a879b0e0104ee24384970a8e043618586d881f315d40fd40e783460f0434383f303b1023e0a081510b3900be01786d9021a1b2437880f905960b5c37286b3098a0974141828f006e219c24b85cd0ba6175438987670b661f344b282b108aa228409d81850dde118c2bf857b09be139411985b90c32101c1e488b70726039c118402f8db20434364853712de1b6412e818d005a03e424b81550cf21a1433d81a30be217543b388670fd2115409d81850d6600bc27383990fba0a8c04786fa82ab1b640a4c497109d0436378853712de1db41ad810d0dc9051e3ee85bc8277066422c412d84de0a92092c403025a10ca04fc149027609a202ac5f10c2a027c0a3831d063e0152072c3dd01261a22070c30f0ad9036e01987fe81b3046c19a40cd89261c4c3b3872b12ca061448488a1043e118a065c1ab076d02ae119816707720baa052c0a505c20fc41fb819c814b180c2ff84e90d2a0fbc29f406d86aa01b4226402381ca03843ae401d8df60fa416686fb01561dec00e8023014a002a011c6fb059a036c3e582b30379)) (q (ReplayFast.packedGroup 6 0x39a00cc997002d0006000896e802f000437840118e0215bc2a3400583f61af2000c00101521a1433d85f102e1000601286b301ee1c0400084b3000a1bfc157852501621af400884870a8a101c07b87010a4a00b40a581cd0d920b6419287dd088a1bec220839111f61932008c0f70e021494259802d039a1b2416c83250fba111433383910df5001600084b301ee1c0401286b30a6e09ac01786c88003001407b8701004a1acc00086ff0a4a089405885650d7a107c099814b039a1b2416c832505121f7437d81d7087e0e4400b85450c9a08241088729005225840c14001800a00b407b8701004a1acc249826b0d9200ec00081890646007437780c90a360a141c58983031605ba000c53704d61b242498001004a1acc372828301fa24f40bf819b0316095c01f80110dde146c38a820504a21a8404785f10af601dc38c401181ee1c0429880190072159a002c00101ee1c0401286b3055e15bc249826b0d920b64017803b000a158c01386e5002203f449e817f0336062c12b8039007a1bbc00c803f8d7a078402a86a0807b0a0c28d8205017e09441fa8119086e0a2c03b832080730b6407b8701007200f401f800b0f2e01cc377857b0a36023c128403983e2079c11982e2804f0d3c03683570dde00fc0748285040a03d406f86bd0382056c027807101420422002c6b3000a03dc38082af04d61b2401d82d90ada107c00886e5003a02cc1e6839501ea025435e8445072207041cd80a3070e002c01e8051033e009a008c0f7055e24f412b8267002217d44a6872b0282087c4a08196802303dc15780fd0316066c0bf82830d6609ac36482d9005a05f40bc8097034a07a40f3850505c600a422e80110dde082409b814b01ae1af400c81c08023111428d8205017e05bc05281170b51001607b8701055e09ac36485130a6215742da87fb0dde1a543508285040a1c942ff87290be20014372817d1002094403c819b0251001616c81ed003a07fc41b4001805a009435980f70e02004437f849304d61b2401c802f000214c43778285062a03f4372819b031607b40b7801c800303dc38080110dfe09ac3648313007608f42b6841f0096102420684110d7a001400086ef0a360c6418a820b0eba1b9425a81ec800b004437f840d081208f413586c9062603dc38080050dde146c18c831504161d7437284b50695012e2a087f90d3e0d941e24005880e104435e8143038600640fd82790382002c179806901da03fc002403b84a6244c3fc85130a36104437786bd000206ba01cc0f70e02009435980110dfe09ac36484b3005f1bfc24984cd119619ec26f851b0ece1cac37787c908a607840e1801902fe0e1c00581c1007a0a3a008c313005a03dc38085250ade08942b480b10966107c35e814b00221bbc18a86e505a21f7437d843f039a193436487290fea0c92008c2250ade00b410780ad0022269c177402581ee1c0405b839d110a00ea011c5850eba15fc0fc8291111d008608886bc803f105c35e401b8df60274372400f85be0b840fa802280030a6c14c80010015003642586ce8003007c006809305360a4c0078099007215cc00d802102a2008414084f104be1b240c6873d0bce17b4392858f000200a40e94001801e157c1d185090a0e035404b8131016a0f7c15e80cb00021baa010c03d05b20e8a00dc099003e003c01c85730126003402d829b052613bc140856d0966006c012805901260b642a8839f0ab5006e2778093001a003c02d856d0966026400f80390ae60a0400d80210a220b64012c15103320a7c2f686350205008600785730126141c06e8029007a1b240cc80ab0e79006e0108299003e13bc049800d001e016c2b6823f007215cc04c829b05260a0427885050a120fa44d4801b01260094014803d03321b24126829f0bda163c0e781d303560964371402581a6025c05a884700ba042411482dd080e0b0412681a503e205fc14f85e70e4a0edc01286ea80370034049829309e613bc029801b0752034c3358105005d00862778093001a003c02d8099003e00e42b9829905260a041d283a700fe038420d805f0452072407681350212025c00d8021015e14140f5804a815f255c16c804b83321b2414f810f0bce000439280cb0dd500e6049800d001e016c04c801f05360a6414984f309de0a042b3823f0072012c17882ff0126003c2b480e5019e024c007856901ca107c2b384b3020a014c07583a901de05a402f8199015e0c5a075c41f0966003c09081db00be10c40cc80af853e17b42f886c90e3607541c880ae819f003c049810907fe106c1da80ce81cb00f416c80d30fba24da067c1a103321b24013829f005202ae2f6858f04c2074a025c039001e13bc049800d00b6159c2b480ed00be0c5c09287dd07d20b6446c850a807313bc0078093001a016c2b4801f0072012c06782e7024a04443ef80aa819f13bc02c8093001a003c02d804b007215a400f810702120bfc0eb80ab8fba0b64136807101430ec41df405b8f2e0b9402d4099801e003404984ef060e039426a856f0752151c418879700b70ba44c4401f803e028411881550ade003a00fc1fb00a2024c287800d020e0bb405582930532007c0e2811108020ba402d841b02021bc202dc05f00a202ac0498111020e1004203805b09661b2404c826b0dd5026636a85870bd9) (ReplayFast.packedGroup 6 0x5c16a80130dfe002400b82d5000e15d413180d1062604dc00c840708821934329874b0c6a21b43cd851302750046034801e80171b2400480110a2a14dc00380f7002e0b5c11580a70926007417186e5018a008400586310822232c489869f0976027c438402185c61bbc34b84250df60fa4011400b80ee0a5412d822b04f60cf4005806d0041008e28a86ef0d2e232c20f84b310520d64005401d8022005624981df00110046364801705ae0044009c00106490046004801705ae00040a34007819209cc37f8009002e1da4003400f88260e24264853e8013008c0088009002e003c04481450822124c2a086a10be2170407d80df04020a843778281004e00ec0b382f4801f002400b8013004600740088009002e124c091802f0dde009c0148031001e023c03c805f015e00540264031819a19ea00ec009002e0074009c29500260164047824f00520df2009c2950096093c0148012803b0074364402f852a0c4c01d8039007e0dd4377827d009e1c5410286a101be17c43d680908047008c1358010802b06540d587c7002a05e406c83b68047004401184110012005c1b184930a821a7434f86350caa22a421c80810ff2110408a8268801f00ec14a838104a6133c259800e8047002400b802f00520a54011801304561ab2017c2d705aa1ab2011c01300ee02da00ac44508ad004637f80310012005c08687f1005e008c0168859007a1acc0a28011090e088c11880190752101c1fd80a100a61b94189803f05061ff403085e70bde1c942c88099002a214201ec03d000f1b2416a8006807b043401787f1002208c403d854907f6024a018c009002e04343f8802f05ae00c4008809d00f615241fd805500a600f40258067016500c601780d104c6058401f402b852a01fa011c01700521bfc0048017052a1fc400882230195003e01380b4801b1b2405386e4801302b40068009012a1bfa004c7f1002e00a400680ad0332002424b825d0146177c0238043042a084c022802b0dde092c14281f703f207d42f385ed0b1e1c6c089845509ca008c00780e302f606cc08d85c700d615ea015c0170fe200bc18080bf0169008e24b8199104217b438d845509ca163c08981a9091e09740c085e70506028c2ef8215008a011c0218603038e003c0718313064e014c011841f08160fe2006c0ad0332005c028805d005200343778027016a12cc24b826b04ba1ae443385cf0471003600480ad00a20174091825d092e072c0cc802d0d72053c05185e70bda177c392858f0e36061410a821303a20034089802b006207d402b80491162132a02ec051015a005c01482d700e61bbc24b825d00ba1bfa028c0ad002e00bc3f880710a9202fc05580b500aa0144189804b007e075c03087df04fa066401681e50bce17b4392858f0d661b940158850815b02b40cc80b10d9e125c07e40b18012005c014835a815b002400b802f06b61b2200ec2d5002d004e1be838500f200fa004c017002600a44c8865f0cfa00243778027016a12cc0df40138332004c24b801d01fa1b3a00ec013132219942f880170052007435681990fe202b405f8071060202c2056c0ab016a0792009c199003a005c00980ad1322199432f85f10d36031c46686b8815b00a416a836700e7009c01d8073016a014c1bf837d024e1ee2009c01d002e02b400986b301f202c604480c30ddd004e4c886650be2216400940ad802e1fc4017807105aa02fc028804b007e207c058401d802e00740e588d900521cfa04ec0ad002d00764c8865f0d36027406386ff002e02b400b802f013a264432f86630c4e196c053812d0dde09f406181bd010e1b9400b82d3088a1de41f486fb0722248c00e817508c5027600b809d0d9200a416980771322197c33e869b092e1bfc495871504a61bbc01d8382813b005c04e80ad91b20daa04ec07705a600bc038837f015a0272008c7f10021032e2a48231003f007c1d4407b844601ea064c191092e028c33e8148800f0b8c00340bf8a8e269423f822c801f125c0c880a3038e180c2ef82df008e07e400740af807a0142026c04d0dc901fe16480ae80f708c41d4406b810e01ea02ec51b0ff50166014837e800b00140278021012201ac06e80d307d2211a026c295059602ba010c04f0042024402e80590836092402680be80b701dc14a837b049e016c17882030436024403f806d001502fe101800a816f0dfc025824e816b00ec02840b3849e0e12058c079070902be143808f00f2093c09e40ad84ee00fa055c03900a1013602683b90762086410b40a987560dea051c58d01450296350869b0be2028e32f892c807f012c01f805e814300e4029409d85a601dc1c24099832a1e9c48440978a361ebc3984095882208da012c74b034600b404e8425004a0f4425984e0804b068c392809d084a047401283b6806f00dc0ca8089028a1f6c3f5821d0b5a16bc20787670ca2228412a843e812701540f780528123041c35e408f82ae1af2027c04f0d7901fe04986bc80f3057c35e407782ba1af2039c2ff0d7901c618686bc80db024435e406988321af202ec0f30d79016e07686bc80b303c435e40558aca1c02029c5690e0101462b3870080970d24380403f868e1c0201ec3170e0100ee19f870080730d14380402f8ae21c02014c5730e01009e2988700804b0ab416d401d89fa))) (q (q (ReplayFast.packedGroup 4 0x13ec00d85390c720214045869b0bea173432f8851033a06140ac4003800a1acc00182a90022003437f83af001100460038003002214dc35980010055004600182a9000e0a54359800d00ee0b2412386ef00121bfc28a802d032a124c3d8833b11961fec34a869b088e12ec12982650e96197c1bd81b112760c4c2ce83890272185a001c003000b14dc003800100320834008400380161b9437f802d0d66124c0108009050614540318077000e065400186ef003a0b5c211842700b60c4c19e80050106006c3fe840d0bce1d2c1af402184ca063c01a86850baa1fa200ec077000e002416b805b06260cf440c80050d56020c228401b8012145424985390d421a6c2f8811e8027002438b857b03b2227413288aa801f127c007400b8d92004c00b80070456124c00586e5002a0b1c02086ef02fe029438a400b8012001c005801700261acc24982d50456145400a82e30b461024206801b0116021445d83b3096e18b415f84550cb6009403e401b8012168c206840900360f3400e84bb096e0e8430b86190726007c4558589027e026c0db401f806605340fe8244803b0a0c0168493001214543a784cd086e19e4342874b0be2164c2aa82b10ede02f4060832f0316036a00dc2a9000e002400d86fb035a04740128295062616ac05440138d92) (ReplayFast.packedGroup 3 0x9ac016800d0926002428a85390d3e195434e86350d2a1d2c00183630476001c220808109ae0534134400d802a002400684b702c60022006c003001a00243c38409081a18b40088085057e05b2008c40d0812160c3038009092600b428a80111032267c04b82a906c60ccc09f88df00c90046316861b059600240168425084e10dc1c98011003e1d72008c08102e61a143778593113e1e12006c00300121b9437f800b09f614542498195050600c4031818f001a10242068011019a064c3fe89650bea1734353801310a206740d380b90175004600485e70bda1d2c38d89691142185a006c0090a2a0a0c03181950926)) (q (ReplayFast.packedGroup 2 0xb400581950012001400b80030a2a1044318800d092609d419d88050d2a1acc11084e5088e1124123808d010e1bbc00788bb0ce6038c2cf400d832a000c1178008800b1b9400680050d6500360018009000e002c0ca806f0002005c3ef80750df6092c1de86ee800b000c00480370015000e00b80050dfe) (ReplayFast.packedGroup 1 0xb800500160b2c0e5800100061bfc46c876080070054000c0050012005c003800b0006003437f8001036a00dc359400d800e)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2296180 : (runProg 6 (evenMask 217) (s2296180,get4 s2296180 0) p2296180).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z698 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1360 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3024 := (m.lowC 58 0 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3921 := (m.pairC 2 0 41 0 (by decide))
  have Z3922 := (m.pairC 2 1 41 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3990 := (m.pairC 19 0 41 0 (by decide))
  have Z3991 := (m.pairC 19 0 42 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4041 := (m.pairC 26 0 41 0 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4086 := (m.pairC 32 1 41 0 (by decide))
  have Z4114 := (m.pairC 38 0 41 0 (by decide))
  have Z4115 := (m.pairC 38 1 41 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4160 := (m.pairC 50 0 61 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h26 h28 h30 h36 h42 h44 h48 h50 h56 h58 h64 h90 h100 h106 h122 h123 h124
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u42 := negOk (f:=f) (i:=42) (fun eq => h42 ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u37 := Z1871
  have u101 := Z1872
  have u40 := (R u56 (R u48 (R u36 Z2028 36) 48) 56)
  have u112 := (R u48 Z2435 48)
  have u114 := (R u50 Z2541 50)
  have u52 := (R u56 (R u50 (R u36 Z2659 36) 50) 56)
  have u120 := (R u56 Z2859 56)
  have u57 := Z2912
  have u121 := Z2913
  have u60 := (R u124 Z3052 124)
  have u5 := Z3893
  have u69 := Z3894
  have u3 := (R (R Z3921 u42 42) u106 106)
  have u67 := (R (R Z3922 u42 42) u106 106)
  have u33 := (R (R Z4085 u42 42) u106 106)
  have u97 := (R (R Z4086 u42 42) u106 106)
  have u39 := (R (R Z4114 u42 42) u106 106)
  have u103 := (R (R Z4115 u42 42) u106 106)
  have good : Claims4 f s2296180 := ⟨⟨⟨⟨⟨(R u1 Z6 1),Z1051,(R u101 Z2311 101),Z3591⟩,⟨Z436,Z1235,(R u101 Z2736 101),Z3830⟩,⟨Z682,Z1530,(R u57 Z3015 57),(R (R Z4139 u42 42) u106 106)⟩,⟨Z865,Z1656,Z3323,Z865⟩⟩,⟨⟨(R u65 Z67 65),Z1115,(R u48 Z2383 48),Z3653⟩,⟨(R Z515 u3 3),(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58),(R u50 Z2771 50),Z3879⟩,⟨(R u71 Z733 71),Z1560,(R u57 Z3118 57),(R u71 Z733 71)⟩,⟨(R (R Z912 u90 90) u114 114),(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u39 39),Z3386,(R (R Z912 u90 90) u114 114)⟩⟩,⟨⟨(R (R Z189 u67 67) u100 100),(R u71 Z1163 71),(R (R u48 (R (R Z2461 u40 40) u44 44) 48) u64 64),Z3739⟩,⟨(R (R Z572 u28 28) u44 44),(R Z1391 u123 123),Z2847,Z3979⟩,⟨(R u48 Z768 48),Z1584,(R (R (R Z3184 u30 30) u58 58) u64 64),(R u48 Z768 48)⟩,⟨Z958,(R u57 Z2076 57),Z3458,Z958⟩⟩,⟨⟨Z334,Z1199,(R Z2616 u52 52),Z3780⟩,⟨Z602,(R Z1470 u30 30),(R u57 Z2924 57),Z4034⟩,⟨Z801,Z1605,Z3246,Z801⟩,⟨Z1012,(R Z2219 u123 123),Z3531,Z1012⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z1067,(R u48 Z2332 48),Z3613⟩,⟨(R u26 Z452 26),(R u57 (R u26 Z1245 26) 57),(R u56 (R u50 Z2754 50) 56),Z3837⟩,⟨Z700,Z1540,(R u124 Z3097 124),Z4160⟩,⟨(R u50 Z871 50),(R u50 (R u36 Z1724 36) 50),Z3328,(R u50 Z871 50)⟩⟩,⟨⟨Z141,Z1126,(R Z2408 u39 39),Z3660⟩,⟨Z526,Z1341,Z2799,Z3883⟩,⟨(R u71 Z742 71),Z1566,(R u121 Z3137 121),(R u71 Z742 71)⟩,⟨Z922,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u103 103),Z3424,Z922⟩⟩,⟨⟨(R Z269 u5 5),(R u71 Z1171 71),(R u57 (R u50 Z2497 50) 57),Z3756⟩,⟨Z579,Z1426,(R (R Z2856 u103 103) u120 120),(R (R Z3990 u42 42) u106 106)⟩,⟨(R u48 Z773 48),Z1589,(R Z3207 u122 122),(R u48 Z773 48)⟩,⟨(R Z969 u67 67),(R u121 Z2106 121),Z3501,(R Z969 u67 67)⟩⟩,⟨⟨(R u71 Z365 71),Z1203,Z2639,Z3786⟩,⟨(R Z621 u5 5),Z1485,(R (R u57 Z2929 57) u58 58),Z4045⟩,⟨(R Z810 u112 112),(R (R (R Z1628 u28 28) u30 30) u64 64),(R Z3260 u123 123),(R Z810 u112 112)⟩,⟨Z1018,(R u124 Z2259 124),Z3564,Z1018⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z1097 u30 30),(R u48 Z2345 48),Z3617⟩,⟨Z467,(R u57 Z1254 57),Z2762,Z3866⟩,⟨Z704,(R Z1551 u90 90),(R u124 (R (R Z3102 u122 122) u123 123) 124),Z704⟩,⟨(R u50 Z877 50),(R u36 Z1773 36),Z3337,(R u50 Z877 50)⟩⟩,⟨⟨Z158,(R u7 Z1132 7),Z2427,Z3670⟩,⟨(R Z540 u67 67),(R Z1363 u28 28),(R (R Z2805 u114 114) u120 120),Z3943⟩,⟨(R u71 Z749 71),Z1572,(R u121 Z3144 121),(R u71 Z749 71)⟩,⟨(R Z940 u3 3),(R u101 Z1933 101),Z3436,(R Z940 u3 3)⟩⟩,⟨⟨Z290,Z1177,(R u121 Z2532 121),Z3760⟩,⟨Z591,(R u124 Z1430 124),(R u56 (R (R Z2882 u40 40) u52 52) 56),Z3998⟩,⟨(R u48 Z778 48),Z1594,Z3230,(R u48 Z778 48)⟩,⟨(R (R Z995 u28 28) u52 52),(R Z2193 u44 44),Z3512,(R (R Z995 u28 28) u52 52)⟩⟩,⟨⟨Z386,Z1219,(R Z2645 u123 123),Z3792⟩,⟨Z631,Z1494,(R u121 Z2943 121),(R (R Z4070 u42 42) u106 106)⟩,⟨(R u1 Z821 1),(R (R (R Z1632 u28 28) u30 30) u64 64),Z3294,(R u1 Z821 1)⟩,⟨Z1022,(R u37 Z2285 37),Z3570,Z1022⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z1104,Z2375,Z3644⟩,⟨Z496,(R u121 Z1279 121),(R u56 Z2767 56),Z3875⟩,⟨(R u7 Z720 7),Z1556,(R u57 Z3111 57),(R u7 Z720 7)⟩,⟨(R u50 (R u26 Z882 26) 50),(R u36 Z1822 36),Z3375,(R u50 (R u26 Z882 26) 50)⟩⟩,⟨⟨Z178,(R u7 Z1146 7),(R (R u48 (R (R Z2456 u40 40) u44 44) 48) u64 64),Z3719⟩,⟨Z548,Z1381,(R u56 Z2811 56),Z3958⟩,⟨Z761,Z1580,(R (R Z3179 u58 58) u64 64),Z761⟩,⟨Z948,(R u101 Z1939 101),Z3445,Z948⟩⟩,⟨⟨(R u71 Z320 71),Z1193,(R (R (R u50 Z2567 50) u52 52) u58 58),Z3764⟩,⟨Z596,(R u124 Z1440 124),(R u57 Z2919 57),(R (R Z4008 u42 42) u106 106)⟩,⟨Z790,Z1601,(R Z3235 u64 64),Z790⟩,⟨Z1005,Z2198,Z3521,Z1005⟩⟩,⟨⟨(R u1 Z398 1),(R Z1230 u120 120),(R u37 Z2710 37),Z3826⟩,⟨Z652,Z1498,(R u57 Z3011 57),Z4078⟩,⟨(R u65 Z847 65),Z1642,Z3317,(R u65 Z847 65)⟩,⟨Z1032,Z2299,Z3577,Z1032⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),Z1054,(R u101 Z2317 101),Z3593⟩,⟨Z440,(R u57 (R u26 Z1239 26) 57),(R u101 Z2742 101),Z3831⟩,⟨Z687,Z1534,(R Z3024 u60 60),Z4142⟩,⟨(R u26 Z866 26),Z1657,Z3324,(R u26 Z866 26)⟩⟩,⟨⟨(R u65 Z69 65),Z1120,(R u48 Z2385 48),Z3654⟩,⟨Z522,(R (R (R u26 Z1312 26) u28 28) u58 58),(R u50 Z2772 50),Z3880⟩,⟨(R u71 Z736 71),Z1562,(R u57 Z3123 57),(R u71 Z736 71)⟩,⟨(R (R Z916 u90 90) u114 114),(R u101 Z1891 101),Z3390,(R (R Z916 u90 90) u114 114)⟩⟩,⟨⟨Z261,(R u71 Z1165 71),Z2488,Z3741⟩,⟨Z576,(R Z1392 u123 123),Z2850,Z3980⟩,⟨Z770,Z1585,Z3198,Z770⟩,⟨Z961,(R u57 Z2080 57),Z3472,Z961⟩⟩,⟨⟨(R u7 Z335 7),(R u56 Z1200 56),(R Z2618 u52 52),Z3782⟩,⟨Z605,(R Z1472 u30 30),(R u57 Z2925 57),Z4035⟩,⟨(R Z807 u112 112),Z1606,Z3247,(R Z807 u112 112)⟩,⟨Z1014,(R Z2220 u123 123),Z3534,Z1014⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97),(R Z1072 u69 69),(R u48 Z2333 48),Z3614⟩,⟨(R u26 Z454 26),(R u57 Z1248 57),(R u56 Z2755 56),Z3854⟩,⟨Z701,Z1541,(R u124 (R (R Z3099 u122 122) u123 123) 124),Z4161⟩,⟨(R u50 (R u26 Z873 26) 50),(R u50 (R u36 Z1728 36) 50),Z3331,(R u50 (R u26 Z873 26) 50)⟩⟩,⟨⟨Z155,Z1127,Z2420,Z3663⟩,⟨Z529,Z1358,(R (R Z2800 u114 114) u120 120),Z3886⟩,⟨(R u71 Z745 71),Z1568,(R u121 Z3138 121),(R u71 Z745 71)⟩,⟨Z926,Z1905,Z3432,Z926⟩⟩,⟨⟨Z284,(R u71 Z1172 71),(R u57 Z2499 57),Z3757⟩,⟨Z581,(R u124 Z1427 124),(R (R Z2857 u103 103) u120 120),Z3991⟩,⟨(R u48 Z774 48),Z1590,(R Z3209 u122 122),(R u48 Z774 48)⟩,⟨Z970,(R (R Z2112 u97 97) u106 106),Z3503,Z970⟩⟩,⟨⟨(R u71 Z366 71),Z1209,(R Z2641 u123 123),Z3787⟩,⟨Z626,Z1487,(R u121 Z2939 121),Z4048⟩,⟨Z811,(R (R (R Z1629 u28 28) u30 30) u64 64),(R Z3262 u123 123),Z811⟩,⟨Z1019,(R (R (R Z2271 u100 100) u106 106) u112 112),Z3566,Z1019⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z1098 u30 30),Z2349,Z3618⟩,⟨Z477,(R u121 Z1274 121),(R u56 (R u50 Z2764 50) 56),Z3868⟩,⟨(R u7 Z713 7),Z1553,Z3105,(R u7 Z713 7)⟩,⟨(R u26 Z878 26),(R (R (R Z1791 u3 3) u33 33) u39 39),Z3339,(R u26 Z878 26)⟩⟩,⟨⟨(R u36 Z159 36),(R u7 Z1137 7),(R (R Z2430 u103 103) u112 112),Z3701⟩,⟨(R Z541 u67 67),(R Z1364 u28 28),Z2806,(R (R Z3951 u42 42) u106 106)⟩,⟨(R u71 Z751 71),Z1574,(R u121 Z3149 121),(R u71 Z751 71)⟩,⟨(R Z943 u3 3),(R u101 Z1934 101),Z3437,(R Z943 u3 3)⟩⟩,⟨⟨Z291,Z1182,(R (R (R u50 Z2562 50) u52 52) u58 58),Z3761⟩,⟨Z593,Z1437,(R (R u56 (R Z2883 u40 40) 56) u64 64),Z4000⟩,⟨Z779,Z1595,(R Z3232 u64 64),Z779⟩,⟨(R (R Z996 u28 28) u52 52),(R Z2194 u44 44),Z3514,(R (R Z996 u28 28) u52 52)⟩⟩,⟨⟨Z387,Z1220,(R Z2646 u123 123),Z3801⟩,⟨Z635,Z1495,(R u121 Z2944 121),Z4071⟩,⟨(R u1 Z823 1),Z1634,(R u124 Z3297 124),(R u1 Z823 1)⟩,⟨Z1023,(R u37 Z2290 37),Z3572,Z1023⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z1105,(R (R Z2376 u106 106) u112 112),Z3645⟩,⟨Z499,(R u121 Z1280 121),(R u56 Z2768 56),Z3876⟩,⟨(R u7 Z722 7),Z1557,(R u57 Z3112 57),(R u7 Z722 7)⟩,⟨(R u50 (R u26 Z884 26) 50),(R (R (R (R u36 Z1839 36) u40 40) u44 44) u52 52),Z3382,(R u50 (R u26 Z884 26) 50)⟩⟩,⟨⟨Z179,(R u7 Z1148 7),(R (R u48 (R Z2458 u44 44) 48) u64 64),Z3722⟩,⟨Z557,Z1384,(R u56 Z2815 56),Z3959⟩,⟨(R u48 Z762 48),Z1581,(R (R (R Z3180 u30 30) u58 58) u64 64),(R u48 Z762 48)⟩,⟨Z950,(R u101 Z1940 101),Z3446,Z950⟩⟩,⟨⟨(R u71 Z321 71),Z1194,Z2594,Z3775⟩,⟨Z597,(R Z1441 u90 90),(R u57 Z2920 57),Z4012⟩,⟨Z795,Z1602,(R Z3236 u64 64),Z795⟩,⟨Z1006,Z2203,Z3524,Z1006⟩⟩,⟨⟨Z410,(R Z1232 u120 120),(R u37 Z2716 37),Z3827⟩,⟨(R Z675 u30 30),Z1499,(R u57 Z3012 57),(R (R Z4132 u42 42) u106 106)⟩,⟨(R u65 Z849 65),Z1653,Z3319,(R u65 Z849 65)⟩,⟨(R Z1044 u5 5),(R u101 Z2304 101),Z3578,(R Z1044 u5 5)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z1058,Z2325,Z3596⟩,⟨(R u26 Z443 26),(R u57 (R u26 Z1242 26) 57),Z2748,Z3832⟩,⟨Z698,Z1535,(R u124 Z3095 124),Z4145⟩,⟨(R u50 Z868 50),Z1658,Z3325,(R u50 Z868 50)⟩⟩,⟨⟨(R u65 Z71 65),Z1121,(R u48 Z2388 48),Z3656⟩,⟨Z523,(R (R (R u26 Z1313 26) u30 30) u58 58),Z2773,Z3881⟩,⟨(R u71 Z739 71),Z1563,(R u121 Z3132 121),(R u71 Z739 71)⟩,⟨Z917,(R u101 Z1892 101),Z3401,Z917⟩⟩,⟨⟨Z264,(R u71 Z1167 71),(R u57 (R u50 Z2490 50) 57),Z3746⟩,⟨Z577,(R Z1393 u123 123),(R (R Z2853 u103 103) u120 120),Z3982⟩,⟨(R u48 Z771 48),Z1586,(R Z3205 u122 122),(R u48 Z771 48)⟩,⟨(R Z964 u67 67),(R (R Z2086 u33 33) u42 42),Z3479,(R Z964 u67 67)⟩⟩,⟨⟨(R u7 Z339 7),(R u56 Z1201 56),Z2627,Z3783⟩,⟨Z609,Z1474,(R u57 Z2926 57),(R (R Z4041 u42 42) u106 106)⟩,⟨(R Z808 u112 112),Z1614,(R Z3258 u123 123),(R Z808 u112 112)⟩,⟨Z1016,(R Z2221 u123 123),Z3545,Z1016⟩⟩⟩,⟨⟨⟨Z35,Z1076,(R u48 Z2343 48),Z3615⟩,⟨(R u26 Z457 26),(R u57 Z1250 57),(R u56 Z2757 56),Z3855⟩,⟨Z702,Z1542,(R u124 (R (R Z3100 u122 122) u123 123) 124),Z4167⟩,⟨(R u26 Z875 26),(R (R (R (R Z1759 u97 97) u100 100) u106 106) u114 114),Z3333,(R u26 Z875 26)⟩⟩,⟨⟨(R u36 Z156 36),Z1128,Z2421,Z3665⟩,⟨Z535,Z1359,(R (R Z2801 u114 114) u120 120),Z3940⟩,⟨(R u71 Z746 71),Z1569,(R u121 Z3142 121),(R u71 Z746 71)⟩,⟨Z932,(R u37 Z1912 37),Z3433,Z932⟩⟩,⟨⟨Z285,(R u71 Z1174 71),(R u121 Z2525 121),Z3758⟩,⟨Z583,Z1428,(R (R u56 (R (R Z2880 u40 40) u52 52) 56) u64 64),Z3994⟩,⟨(R u48 Z776 48),Z1591,(R Z3210 u122 122),(R u48 Z776 48)⟩,⟨(R (R Z992 u28 28) u52 52),Z2170,Z3509,(R (R Z992 u28 28) u52 52)⟩⟩,⟨⟨(R u71 Z368 71),Z1210,(R Z2642 u123 123),Z3789⟩,⟨Z628,Z1490,(R u121 Z2940 121),Z4049⟩,⟨(R u1 Z814 1),(R (R Z1630 u30 30) u64 64),(R Z3263 u123 123),(R u1 Z814 1)⟩,⟨Z1020,(R u37 Z2278 37),Z3568,Z1020⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z1102 u30 30),(R Z2354 u42 42),Z3619⟩,⟨(R (R Z490 u90 90) u106 106),(R u121 Z1276 121),(R u56 (R u50 Z2765 50) 56),Z3873⟩,⟨(R u7 Z714 7),Z1554,(R u57 Z3106 57),(R u7 Z714 7)⟩,⟨(R u50 (R u26 Z879 26) 50),(R (R (R (R Z1813 u67 67) u97 97) u100 100) u103 103),Z3341,(R u50 (R u26 Z879 26) 50)⟩⟩,⟨⟨(R u36 Z160 36),(R u7 Z1139 7),(R (R Z2432 u103 103) u112 112),Z3703⟩,⟨(R Z545 u67 67),(R Z1365 u28 28),(R u56 Z2807 56),Z3952⟩,⟨Z754,Z1577,(R u121 Z3150 121),Z754⟩,⟨Z945,(R u101 Z1936 101),Z3439,Z945⟩⟩,⟨⟨Z293,(R u56 Z1189 56),(R (R (R u50 Z2563 50) u52 52) u58 58),Z3762⟩,⟨Z594,(R u124 Z1438 124),(R (R u56 (R (R Z2884 u40 40) u52 52) 56) u64 64),Z4001⟩,⟨Z785,Z1597,(R Z3233 u64 64),Z785⟩,⟨Z999,(R Z2195 u44 44),Z3515,Z999⟩⟩,⟨⟨(R u1 Z389 1),Z1222,(R u124 Z2682 124),Z3805⟩,⟨Z644,Z1496,(R (R (R u121 Z2945 121) u122 122) u123 123),Z4074⟩,⟨Z833,Z1638,(R u124 Z3303 124),Z833⟩,⟨Z1025,(R u37 Z2291 37),Z3574,Z1025⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z1107,(R (R Z2377 u106 106) u112 112),Z3647⟩,⟨Z503,(R u26 Z1296 26),(R u56 Z2769 56),Z3877⟩,⟨(R u7 Z723 7),Z1558,(R u57 Z3116 57),(R u7 Z723 7)⟩,⟨Z891,(R (R (R (R u36 Z1843 36) u40 40) u44 44) u52 52),Z3384,Z891⟩⟩,⟨⟨Z181,(R u7 Z1149 7),(R (R u48 (R Z2459 u40 40) 48) u64 64),Z3724⟩,⟨(R (R Z569 u28 28) u44 44),(R Z1389 u123 123),Z2843,(R (R Z3971 u42 42) u106 106)⟩,⟨Z764,Z1582,(R (R (R Z3181 u30 30) u58 58) u64 64),Z764⟩,⟨Z952,Z1957,Z3449,Z952⟩⟩,⟨⟨(R u71 Z330 71),(R u56 Z1195 56),Z2613,Z3776⟩,⟨Z598,Z1447,(R u57 Z2922 57),Z4015⟩,⟨Z796,Z1603,Z3241,Z796⟩,⟨Z1009,Z2205,Z3528,Z1009⟩⟩,⟨⟨(R u65 Z424 65),(R Z1233 u120 120),Z2722,Z3828⟩,⟨(R Z678 u30 30),Z1528,(R u57 Z3013 57),(R (R Z4135 u42 42) u106 106)⟩,⟨Z859,Z1654,Z3321,Z859⟩,⟨(R Z1046 u5 5),(R u101 Z2307 101),Z3579,(R Z1046 u5 5)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z1064,Z2329,Z3610⟩,⟨(R u26 Z446 26),(R u57 (R u26 Z1244 26) 57),Z2753,Z3833⟩,⟨Z699,Z1536,(R u124 Z3096 124),Z4146⟩,⟨(R u26 Z869 26),Z1712,Z3327,(R u26 Z869 26)⟩⟩,⟨⟨Z87,Z1123,(R u48 Z2392 48),Z3658⟩,⟨Z525,(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58),Z2788,Z3882⟩,⟨(R u71 Z740 71),Z1565,(R u121 Z3136 121),(R u71 Z740 71)⟩,⟨Z919,(R u101 Z1901 101),Z3412,Z919⟩⟩,⟨⟨Z267,(R u71 Z1169 71),(R u57 (R u50 Z2493 50) 57),Z3752⟩,⟨Z578,Z1425,(R (R Z2855 u103 103) u120 120),Z3984⟩,⟨Z772,Z1588,(R Z3206 u122 122),Z772⟩,⟨(R Z968 u67 67),(R u121 Z2102 121),Z3500,(R Z968 u67 67)⟩⟩,⟨⟨(R u71 Z363 71),(R u56 Z1202 56),Z2630,Z3784⟩,⟨(R Z620 u5 5),Z1479,(R u57 Z2927 57),Z4042⟩,⟨(R Z809 u112 112),(R (R Z1627 u28 28) u30 30),(R Z3259 u123 123),(R Z809 u112 112)⟩,⟨Z1017,(R Z2222 u123 123),Z3563,Z1017⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z1077,(R u48 Z2344 48),Z3616⟩,⟨(R Z462 u42 42),(R u57 Z1251 57),(R u50 Z2760 50),Z3861⟩,⟨Z703,Z1546,(R u124 (R (R Z3101 u122 122) u123 123) 124),Z703⟩,⟨Z876,Z1765,Z3335,Z876⟩⟩,⟨⟨(R u36 Z157 36),Z1129,Z2424,Z3666⟩,⟨Z538,Z1360,(R (R Z2802 u114 114) u120 120),Z3941⟩,⟨(R u71 Z748 71),Z1571,(R u121 Z3143 121),(R u71 Z748 71)⟩,⟨Z935,(R u37 Z1913 37),Z3434,Z935⟩⟩,⟨⟨Z287,(R u71 Z1175 71),(R u121 Z2529 121),Z3759⟩,⟨Z586,(R u124 Z1429 124),(R (R u56 (R Z2881 u52 52) 56) u64 64),Z3997⟩,⟨(R u48 Z777 48),Z1592,Z3211,(R u48 Z777 48)⟩,⟨(R (R Z994 u28 28) u52 52),(R Z2191 u44 44),Z3510,(R (R Z994 u28 28) u52 52)⟩⟩,⟨⟨(R u71 Z369 71),Z1213,(R Z2644 u123 123),Z3791⟩,⟨Z629,Z1493,(R u121 Z2941 121),(R (R Z4056 u42 42) u106 106)⟩,⟨(R u1 Z817 1),(R (R Z1631 u28 28) u64 64),(R u124 Z3291 124),(R u1 Z817 1)⟩,⟨Z1021,(R u37 Z2281 37),Z3569,Z1021⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z1103,Z2365,Z3620⟩,⟨Z493,(R u121 Z1277 121),(R u56 (R u50 Z2766 50) 56),Z3874⟩,⟨(R u7 Z716 7),Z1555,(R u57 Z3110 57),(R u7 Z716 7)⟩,⟨(R u50 Z880 50),(R (R (R (R Z1814 u67 67) u97 97) u100 100) u103 103),Z3372,(R u50 Z880 50)⟩⟩,⟨⟨(R u36 Z161 36),(R u7 Z1145 7),(R u48 Z2439 48),Z3716⟩,⟨Z546,Z1378,(R u56 Z2808 56),Z3955⟩,⟨Z758,Z1579,Z3158,Z758⟩,⟨Z947,(R u101 Z1937 101),Z3443,Z947⟩⟩,⟨⟨(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39),(R u56 Z1191 56),(R (R (R u50 Z2565 50) u52 52) u58 58),Z3763⟩,⟨Z595,(R u124 Z1439 124),(R (R u56 (R (R Z2885 u40 40) u52 52) 56) u64 64),Z4002⟩,⟨Z787,Z1598,(R Z3234 u64 64),Z787⟩,⟨Z1003,Z2197,Z3519,Z1003⟩⟩,⟨⟨(R u1 Z392 1),Z1225,(R (R (R Z2696 u100 100) u114 114) u120 120),Z3823⟩,⟨(R Z647 u69 69),Z1497,(R u57 Z3010 57),Z4077⟩,⟨(R u65 Z840 65),Z1641,(R (R Z3314 u112 112) u120 120),(R u65 Z840 65)⟩,⟨Z1028,(R u37 Z2294 37),Z3575,Z1028⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z1109,Z2382,Z3651⟩,⟨Z509,(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58),(R u50 Z2770 50),Z3878⟩,⟨(R u7 Z725 7),Z1559,(R u57 Z3117 57),(R u7 Z725 7)⟩,⟨Z902,(R (R (R (R u36 Z1844 36) u40 40) u44 44) u52 52),Z3385,Z902⟩⟩,⟨⟨Z184,(R u71 Z1161 71),(R (R u48 (R (R Z2460 u40 40) u44 44) 48) u64 64),Z3733⟩,⟨(R (R Z571 u28 28) u44 44),(R Z1390 u123 123),Z2845,Z3972⟩,⟨(R u48 Z765 48),Z1583,(R (R Z3183 u30 30) u58 58),(R u48 Z765 48)⟩,⟨Z956,(R (R (R (R Z2058 u100 100) u103 103) u112 112) u120 120),Z3456,Z956⟩⟩,⟨⟨(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103),(R u56 Z1197 56),(R Z2615 u52 52),Z3778⟩,⟨Z599,(R Z1469 u30 30),(R u57 Z2923 57),Z4016⟩,⟨Z798,Z1604,Z3245,Z798⟩,⟨Z1011,Z2214,Z3530,Z1011⟩⟩,⟨⟨(R u65 Z427 65),(R Z1234 u120 120),(R u101 Z2729 101),Z3829⟩,⟨Z680,Z1529,(R u57 Z3014 57),(R (R Z4138 u42 42) u106 106)⟩,⟨Z864,Z1655,Z3322,Z864⟩,⟨(R Z1049 u5 5),(R u101 Z2310 101),Z3589,(R Z1049 u5 5)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2296180 ok2296180)
