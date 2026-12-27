import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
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
private def s1141834 : Store4 := (node (node (node (node (node (lf 141839281831940) (lf 20669825044) (lf 1657385142991847472) (lf 141839281831940)) (node (lf 1946329093) (lf 55531042086981) (lf 3309863) (lf 1946329093)) (node (lf 12819095703) (lf 1540282755513368598) (lf 3449251) (lf 12819095703)) (node (lf 10920940892388331929608) (lf 12986944728738600517712) (lf 10920940892388331929608) (lf 10920940892388331929608))) (node (node (lf 7231862348606289805445) (lf 106115557187757) (lf 1007707) (lf 7231862348606289805445)) (node (lf 1677910035) (lf 99135754527527676485861384) (lf 3506487) (lf 1677910035)) (node (lf 53330676293649) (lf 15101272265) (lf 105563317338136) (lf 53330676293649)) (node (lf 129205167022243) (lf 13134568226422339960868) (lf 129205167022243) (lf 129205167022243))) (node (node (lf 24740957888517) (lf 4362592315) (lf 17249050849) (lf 24740957888517)) (node (lf 7969822190145161576596) (lf 14027432133) (lf 3260747) (lf 7969822190145161576596)) (node (lf 2885984291) (lf 53332555702301) (lf 116561118134336) (lf 2885984291)) (node (lf 7449468967) (lf 7315742763) (lf 7449468967) (lf 7449468967))) (node (node (lf 11879587985) (lf 105015844126878) (lf 3383707) (lf 11879587985)) (node (lf 121508719730837) (lf 6107603027) (lf 3490145) (lf 121508719730837)) (node (lf 125905424130211) (lf 139103053717661) (lf 125905424130211) (lf 125905424130211)) (node (lf 35737416572945) (lf 139104127639725) (lf 35737416572945) (lf 35737416572945)))) (node (node (node (lf 10872832132) (lf 106115288604825) (lf 811091) (lf 10872832132)) (node (lf 86321931657363) (lf 125908377215173) (lf 3195179) (lf 86321931657363)) (node (lf 35736342749213) (lf 5973385241) (lf 3391869) (lf 35736342749213)) (node (lf 8560118009301034123428) (lf 12986944727638820388896) (lf 8560118009301034123428) (lf 8560118009301034123428))) (node (node (lf 40133852274697) (lf 139100906021037) (lf 208915598884972) (lf 40133852274697)) (node (lf 253975) (lf 1044953874766045380) (lf 3350935) (lf 253975)) (node (lf 106113677910173) (lf 6376087579) (lf 92369446043676) (lf 106113677910173)) (node (lf 130303739125925) (lf 129757741613220) (lf 130303739125925) (lf 130303739125925))) (node (node (lf 148437157003280) (lf 4362592303) (lf 141304157438144) (lf 148437157003280)) (node (lf 32437539397651) (lf 13758931085) (lf 3424597) (lf 32437539397651)) (node (lf 93469629776035) (lf 68725718491165) (lf 123158724870216) (lf 93469629776035)) (node (lf 11745452199) (lf 130857723322538) (lf 11745452199) (lf 11745452199))) (node (node (lf 1812127763) (lf 175926223028256) (lf 3293455) (lf 1812127763)) (node (lf 8117414155484147122316) (lf 51132995510293) (lf 3424613) (lf 8117414155484147122316)) (node (lf 125905424130181) (lf 9298167940976811278492) (lf 125905424130181) (lf 125905424130181)) (node (lf 97318524526761) (lf 139104127393965) (lf 97318524526761) (lf 97318524526761)))) (node (node (node (lf 2483200005) (lf 1414197357364863018) (lf 2105529) (lf 2483200005)) (node (lf 117108525703317) (lf 1026937276964864197) (lf 3391797) (lf 117108525703317)) (node (lf 35736342732825) (lf 53332287332425) (lf 3506557) (lf 35736342732825)) (node (lf 1400875) (lf 7181475939) (lf 1400875) (lf 1400875))) (node (node (lf 110511187370117) (lf 139101174472861) (lf 140754468831452) (lf 110511187370117)) (node (lf 10330573015638421454868) (lf 8560262142083443753096) (lf 3506497) (lf 10330573015638421454868)) (node (lf 123705863938201) (lf 53332555817045) (lf 94569274638376) (lf 123705863938201)) (node (lf 8707655931444491223180) (lf 7047258153) (lf 8707655931444491223180) (lf 8707655931444491223180))) (node (node (lf 11678236816) (lf 516155) (lf 3252619) (lf 11678236816)) (node (lf 120409073885339) (lf 6510223437) (lf 3359063) (lf 120409073885339)) (node (lf 6778298403) (lf 121510733455517) (lf 123159530176596) (lf 6778298403)) (node (lf 8781505959783715651750) (lf 8389501029) (lf 8781505959783715651750) (lf 8781505959783715651750))) (node (node (lf 1220629) (lf 7121298999747529801888) (lf 3490073) (lf 1220629)) (node (lf 6375596059) (lf 12544200349672429617172) (lf 3285391) (lf 6375596059)) (node (lf 3154452519) (lf 6510338139) (lf 3154452519) (lf 3154452519)) (node (lf 97318390276241) (lf 1958122) (lf 97318390276241) (lf 97318390276241)))) (node (node (node (lf 13221568645) (lf 104466222637226) (lf 8389615723) (lf 13221568645)) (node (lf 954846693886673028) (lf 21878079559) (lf 3522869) (lf 954846693886673028)) (node (lf 53330676293661) (lf 15101272277) (lf 3408255) (lf 53330676293661)) (node (lf 102816082665643) (lf 55531981545509) (lf 102816082665643) (lf 102816082665643))) (node (node (lf 756688309946753156) (lf 1135012671898615964) (lf 210014909087838) (lf 756688309946753156)) (node (lf 101715094446217) (lf 1925339) (lf 3342663) (lf 101715094446217)) (node (lf 123708011454617) (lf 53332555767885) (lf 125355869110316) (lf 123708011454617)) (node (lf 3288719403) (lf 15638241449) (lf 3288719403) (lf 3288719403))) (node (node (lf 3288604689) (lf 516127) (lf 3449251) (lf 3288604689)) (node (lf 88521223397517) (lf 123709085524113) (lf 3318163) (lf 88521223397517)) (node (lf 6778331173) (lf 139103322218701) (lf 138553498501216) (lf 6778331173)) (node (lf 4362477615) (lf 8389500973) (lf 4362477615) (lf 4362477615))) (node (node (lf 1946361877) (lf 9445602263833815416992) (lf 3490077) (lf 1946361877)) (node (lf 10805829783) (lf 120960574849172) (lf 3457393) (lf 10805829783)) (node (lf 1384489) (lf 778331) (lf 1384489) (lf 1384489)) (node (lf 20669825044) (lf 7449747505) (lf 20669825044) (lf 20669825044))))) (node (node (node (node (lf 1204357) (lf 20804255782) (lf 1657384043480219696) (lf 1204357)) (node (lf 5704491029) (lf 55531042021381) (lf 3408169) (lf 5704491029)) (node (lf 14966579351) (lf 1777753) (lf 3187075) (lf 14966579351)) (node (lf 10920940892388331913224) (lf 12986944728738600517664) (lf 10920940892388331913224) (lf 10920940892388331913224))) (node (node (lf 1122313) (lf 106115557187741) (lf 1007675) (lf 1122313)) (node (lf 2080579607) (lf 128107132035269) (lf 3522871) (lf 2080579607)) (node (lf 87046200935750735069642768) (lf 15101272217) (lf 116558433779736) (lf 87046200935750735069642768)) (node (lf 1053944579064422562) (lf 130307766132933) (lf 1053944579064422562) (lf 1053944579064422562))) (node (node (lf 95118293082253) (lf 4362592303) (lf 17249050817) (lf 95118293082253)) (node (lf 7969822186296669536392) (lf 15906513101) (lf 3342667) (lf 7969822186296669536392)) (node (lf 2886000675) (lf 68725987057693) (lf 123158187999296) (lf 2886000675)) (node (lf 7449600047) (lf 7449960491) (lf 7449600047) (lf 7449600047))) (node (node (lf 14027202705) (lf 1581121) (lf 3162383) (lf 14027202705)) (node (lf 6936696433977169445004) (lf 745555) (lf 3514795) (lf 6936696433977169445004)) (node (lf 125905692565667) (lf 139103053652125) (lf 125905692565667) (lf 125905692565667)) (node (lf 4362477609) (lf 139104127590605) (lf 4362477609) (lf 4362477609)))) (node (node (node (lf 1089541) (lf 12953526441) (lf 203417839222866) (lf 1089541)) (node (lf 117108257235091) (lf 117111478853765) (lf 3309867) (lf 117108257235091)) (node (lf 35736342749209) (lf 6510288969) (lf 3416479) (lf 35736342749209)) (node (lf 8560118005452542083208) (lf 9445746397716005191840) (lf 8560118005452542083208) (lf 8560118005452542083208))) (node (node (lf 40134926016521) (lf 139100906021021) (lf 208915598884956) (lf 40134926016521)) (node (lf 10604437650) (lf 972891882211803272) (lf 3375425) (lf 10604437650)) (node (lf 106113677910169) (lf 14967087323) (lf 125354795368476) (lf 106113677910169)) (node (lf 130303739076749) (lf 1062977070777794724) (lf 130303739076749) (lf 130303739076749))) (node (node (lf 1302673) (lf 4362592287) (lf 3162371) (lf 1302673)) (node (lf 10404368998033204142098) (lf 15906611405) (lf 3473749) (lf 10404368998033204142098)) (node (lf 1351717) (lf 105180088500219139439820828) (lf 125357748158536) (lf 1351717)) (node (lf 12819226795) (lf 1941613) (lf 12819226795) (lf 12819226795))) (node (node (lf 10134659219) (lf 1441187619047604256) (lf 3178773) (lf 10134659219)) (node (lf 8117414157133615890572) (lf 12544200349672429731908) (lf 3457381) (lf 8117414157133615890572)) (node (lf 125905692565637) (lf 9298154428528259072156) (lf 125905692565637) (lf 125905692565637)) (node (lf 106114751783085) (lf 1135037413930598604) (lf 106114751783085) (lf 106114751783085)))) (node (node (node (lf 4630683653) (lf 1414197357364863002) (lf 17248886969) (lf 4630683653)) (node (lf 117108257235077) (lf 954875284611965060) (lf 3424565) (lf 117108257235077)) (node (lf 53328528777241) (lf 53332287332377) (lf 3539325) (lf 53328528777241)) (node (lf 58827831861283) (lf 6778806307) (lf 58827831861283) (lf 58827831861283))) (node (node (lf 92919001391241) (lf 139100905906333) (lf 140754468831420) (lf 92919001391241)) (node (lf 10330573011789929414664) (lf 181426532859980) (lf 3522881) (lf 10330573011789929414664)) (node (lf 106113677893777) (lf 68725987057755) (lf 125355600674856) (lf 106113677893777)) (node (lf 8707709976289488486540) (lf 57731139051561) (lf 8707709976289488486540) (lf 8707709976289488486540))) (node (node (lf 1187857) (lf 4228341807) (lf 3285391) (lf 1187857)) (node (lf 981871590655615122) (lf 53331750395921) (lf 3424599) (lf 981871590655615122)) (node (lf 3020234789) (lf 139103053766813) (lf 1736788) (lf 3020234789)) (node (lf 1450033) (lf 7315693645) (lf 1450033) (lf 1450033))) (node (node (lf 1677893651) (lf 9445602264933595545776) (lf 3522841) (lf 1677893651)) (node (lf 4228112407) (lf 120960776315076) (lf 3375473) (lf 4228112407)) (node (lf 1324083581899038754) (lf 6510338139) (lf 1324083581899038754) (lf 1324083581899038754)) (node (lf 106114751766673) (lf 1958062) (lf 106114751766673) (lf 106114751766673)))) (node (node (node (lf 10000375941) (lf 104466222637210) (lf 8389615707) (lf 10000375941)) (node (lf 954848892909928580) (lf 1646665) (lf 3359031) (lf 954848892909928580)) (node (lf 35736342700049) (lf 123709622493337) (lf 3441023) (lf 35736342700049)) (node (lf 102815948431523) (lf 13134568226422340206660) (lf 102815948431523) (lf 102815948431523))) (node (node (lf 900803498022609028) (lf 1564735) (lf 210014909087806) (lf 900803498022609028)) (node (lf 119309428072601) (lf 15705260236) (lf 3490121) (lf 119309428072601)) (node (lf 123708011454609) (lf 68725987057749) (lf 1409068) (lf 123708011454609)) (node (lf 7449485359) (lf 15638012073) (lf 7449485359) (lf 7449485359))) (node (node (lf 5436088337) (lf 106115691405487) (lf 3482023) (lf 5436088337)) (node (lf 86322065875085) (lf 114912656949392) (lf 3375457) (lf 86322065875085)) (node (lf 6778363941) (lf 139103322218653) (lf 1867876) (lf 6778363941)) (node (lf 35737416605737) (lf 68726792429613) (lf 35737416605737) (lf 35737416605737))) (node (node (lf 46731190542357) (lf 1613893) (lf 3178785) (lf 46731190542357)) (node (lf 12819112095) (lf 1540282755513466950) (lf 3482023) (lf 12819112095)) (node (lf 26940786663461) (lf 14967062686) (lf 26940786663461) (lf 26940786663461)) (node (lf 2523172) (lf 7315529777) (lf 2523172) (lf 2523172))))) (node (node (node (node (lf 1335429) (lf 20804255766) (lf 1007715) (lf 1335429)) (node (lf 5704425477) (lf 117111747322053) (lf 3424553) (lf 5704425477)) (node (lf 14966841503) (lf 6510288981) (lf 3219847) (lf 14966841503)) (node (lf 128104984289417) (lf 12986944728738600452128) (lf 128104984289417) (lf 128104984289417))) (node (node (lf 40134925950981) (lf 139101174472891) (lf 2072701) (lf 40134925950981)) (node (lf 204823) (lf 128106595131529) (lf 3359035) (lf 204823)) (node (lf 87046201075363972919820304) (lf 14564270233) (lf 123155503644696) (lf 87046201075363972919820304)) (node (lf 1417261) (lf 129757943210148) (lf 1417261) (lf 1417261))) (node (node (lf 95118293049477) (lf 4362592287) (lf 141304224555201) (lf 95118293049477)) (node (lf 7969822190145161576584) (lf 14832738501) (lf 3375445) (lf 7969822190145161576584)) (node (lf 11208532131) (lf 68725718556749) (lf 125357211287616) (lf 11208532131)) (node (lf 11879702695) (lf 109412288176133265261609002) (lf 11879702695) (lf 11879702695))) (node (node (lf 7674638256168252833928) (lf 35738356162593) (lf 3211535) (lf 7674638256168252833928)) (node (lf 8117414157133615939732) (lf 1744981) (lf 3539297) (lf 8117414157133615939732)) (node (lf 95119098552453) (lf 9298167940976811344076) (lf 95119098552453) (lf 95119098552453)) (node (lf 3288670225) (lf 139104127590573) (lf 3288670225) (lf 3288670225)))) (node (node (node (lf 2483101701) (lf 12953526425) (lf 2105577) (lf 2483101701)) (node (lf 117108525670547) (lf 125908377247941) (lf 3457325) (lf 117108525670547)) (node (lf 53328528793625) (lf 6510288921) (lf 3441021) (lf 53328528793625)) (node (lf 8560118009301034123400) (lf 9445746397715736690848) (lf 8560118009301034123400) (lf 8560118009301034123400))) (node (node (lf 40134926082057) (lf 106115557073053) (lf 1711436586065690716) (lf 40134926082057)) (node (lf 1253401) (lf 1044953874296242312) (lf 3408193) (lf 1253401)) (node (lf 88521223381137) (lf 14832853147) (lf 1277980) (lf 88521223381137)) (node (lf 6936768500368374268044) (lf 1908841) (lf 6936768500368374268044) (lf 6936768500368374268044))) (node (node (lf 1433745) (lf 4228341807) (lf 3195139) (lf 1433745)) (node (lf 102815008792731) (lf 14832738445) (lf 3490133) (lf 102815008792731)) (node (lf 24741763391523) (lf 139103322218715) (lf 1638472) (lf 24741763391523)) (node (lf 12819226791) (lf 7315742821) (lf 12819226791) (lf 12819226791))) (node (node (lf 10403094675) (lf 175926222913568) (lf 3408153) (lf 10403094675)) (node (lf 4228128799) (lf 12544200349672429731860) (lf 3539301) (lf 4228128799)) (node (lf 1368103) (lf 9298167940976408625308) (lf 1368103) (lf 1368103)) (node (lf 106114751783081) (lf 909419) (lf 106114751783081) (lf 106114751783081)))) (node (node (node (lf 10000343173) (lf 105015911211163) (lf 140753059381432) (lf 10000343173)) (node (lf 117108525670533) (lf 1026932878649892996) (lf 3473717) (lf 117108525670533)) (node (lf 35736342732817) (lf 48933972287513) (lf 3359103) (lf 35736342732817)) (node (lf 10994736874783114616866) (lf 7181459491) (lf 10994736874783114616866) (lf 10994736874783114616866))) (node (node (lf 110511187435657) (lf 1135012671898730668) (lf 140754468700348) (lf 110511187435657)) (node (lf 10330573015638421454856) (lf 1794253) (lf 3547567) (lf 10330573015638421454856)) (node (lf 123708011454621) (lf 68725718605909) (lf 1376296) (lf 123708011454621)) (node (lf 8707709974640019669132) (lf 7047028777) (lf 8707709974640019669132) (lf 8707709974640019669132))) (node (node (lf 2214731785) (lf 4228341791) (lf 3293443) (lf 2214731785)) (node (lf 1286173) (lf 6510223433) (lf 3490135) (lf 1286173)) (node (lf 55528357437477) (lf 139103322218709) (lf 138552693194836) (lf 55528357437477)) (node (lf 35737416622121) (lf 7315693613) (lf 35737416622121) (lf 35737416622121))) (node (node (lf 1946329107) (lf 9445602264933595545760) (lf 3277083) (lf 1946329107)) (node (lf 6375596055) (lf 120960776315028) (lf 3408241) (lf 6375596055)) (node (lf 11678318759) (lf 794719) (lf 11678318759) (lf 11678318759)) (node (lf 106114751733905) (lf 7449976881) (lf 106114751733905) (lf 106114751733905)))) (node (node (node (lf 13221666949) (lf 855787295844155546) (lf 8389615675) (lf 13221666949)) (node (lf 954848893111279748) (lf 44535120453701) (lf 3408183) (lf 954848893111279748)) (node (lf 53328528744465) (lf 14564368585) (lf 3506559) (lf 53328528744465)) (node (lf 129205167038635) (lf 13134568226422340206628) (lf 129205167038635) (lf 129205167038635))) (node (node (lf 900812294115631236) (lf 4362592315) (lf 210014908956734) (lf 900812294115631236)) (node (lf 6789122479188201341064) (lf 6241787981) (lf 3195211) (lf 6789122479188201341064)) (node (lf 1335331) (lf 53332555767837) (lf 138550008840236) (lf 1335331)) (node (lf 7449468971) (lf 1925227) (lf 7449468971) (lf 7449468971))) (node (node (lf 11879456905) (lf 106115691405471) (lf 3514795) (lf 11879456905)) (node (lf 121506572230805) (lf 123159329734800) (lf 3408225) (lf 121506572230805)) (node (lf 6778298373) (lf 139103053717709) (lf 138553766936676) (lf 6778298373)) (node (lf 3288703017) (lf 139104127639781) (lf 3288703017) (lf 3288703017))) (node (node (lf 1677893637) (lf 46734412161093) (lf 3211553) (lf 1677893637)) (node (lf 10671579287) (lf 1540282755513466902) (lf 3359091) (lf 10671579287)) (node (lf 22542605918217) (lf 1843297) (lf 22542605918217) (lf 22542605918217)) (node (lf 2523156) (lf 1657385143260479568) (lf 2523156) (lf 2523156))))) (node (node (node (node (lf 1335443) (lf 20804059158) (lf 1007699) (lf 1335443)) (node (lf 83418980732527781374738436) (lf 125907840344261) (lf 3457321) (lf 83418980732527781374738436)) (node (lf 1318945) (lf 5973385289) (lf 3375485) (lf 1318945)) (node (lf 6789194545579406164104) (lf 12986944728738332016672) (lf 6789194545579406164104) (lf 6789194545579406164104))) (node (node (lf 22541666230281) (lf 103916399599773) (lf 1711436586065690716) (lf 22541666230281)) (node (lf 188435) (lf 128107132035209) (lf 3522875) (lf 188435)) (node (lf 88521357631641) (lf 6376104027) (lf 1245208) (lf 88521357631641)) (node (lf 11068532859376786292772) (lf 127558718357668) (lf 11068532859376786292772) (lf 11068532859376786292772))) (node (node (lf 112711552966797) (lf 532543) (lf 17248821441) (lf 112711552966797)) (node (lf 7969822190145161560200) (lf 15906480325) (lf 3391829) (lf 7969822190145161560200)) (node (lf 11476983971) (lf 68725718556701) (lf 1572928) (lf 11476983971)) (node (lf 12819243183) (lf 15906726059) (lf 12819243183) (lf 12819243183))) (node (node (lf 1543675923) (lf 175926223028272) (lf 3244303) (lf 1543675923)) (node (lf 8117414157133615939724) (lf 46734814781461) (lf 3391845) (lf 8117414157133615939724)) (node (lf 125905692598437) (lf 9298167940976811344028) (lf 125905692598437) (lf 125905692598437)) (node (lf 4362477585) (lf 130307497500845) (lf 4362477585) (lf 4362477585)))) (node (node (node (lf 4630585349) (lf 12416524441) (lf 2105561) (lf 4630585349)) (node (lf 86321931657349) (lf 125908377182341) (lf 3375413) (lf 86321931657349)) (node (lf 53330676293663) (lf 5973286937) (lf 3473789) (lf 53330676293663)) (node (lf 8560118009301034107016) (lf 9445746396616225063072) (lf 8560118009301034107016) (lf 8560118009301034107016))) (node (node (lf 92919001325701) (lf 139101174472877) (lf 208915598770268) (lf 92919001325701)) (node (lf 18143619768341) (lf 1044953874766045320) (lf 3440961) (lf 18143619768341)) (node (lf 106113677893785) (lf 1810525) (lf 138548935098396) (lf 106113677893785)) (node (lf 8707709976289488486564) (lf 7047258185) (lf 8707709976289488486564) (lf 8707709976289488486564))) (node (node (lf 1433759) (lf 4228341791) (lf 3227907) (lf 1433759)) (node (lf 102814874558611) (lf 1712209) (lf 3539285) (lf 102814874558611)) (node (lf 2751766563) (lf 139103053766869) (lf 138551887888456) (lf 2751766563)) (node (lf 16040583343) (lf 8389501035) (lf 16040583343) (lf 16040583343))) (node (node (lf 10403111059) (lf 141300197630113) (lf 3424537) (lf 10403111059)) (node (lf 6375612447) (lf 12544182333624451366932) (lf 3359083) (lf 6375612447)) (node (lf 2751782947) (lf 1826911) (lf 2751782947) (lf 2751782947)) (node (lf 106114751766697) (lf 909359) (lf 106114751766697) (lf 106114751766697)))) (node (node (node (lf 11074084997) (lf 855787295844155546) (lf 1024123) (lf 11074084997)) (node (lf 954848893111279762) (lf 1026937276696404100) (lf 3506485) (lf 954848893111279762)) (node (lf 53328528777233) (lf 53332287234073) (lf 3383707) (lf 53328528777233)) (node (lf 10994736881380318601250) (lf 1876069) (lf 10994736881380318601250) (lf 10994736881380318601250))) (node (node (lf 110512261243017) (lf 1135011022429847708) (lf 139104060407996) (lf 110512261243017)) (node (lf 10330573015638421438472) (lf 1925325) (lf 3227975) (lf 10330573015638421438472)) (node (lf 106113677861009) (lf 68725718605853) (lf 138549740404776) (lf 106113677861009)) (node (lf 8707709976289488437388) (lf 15638241481) (lf 8707709976289488437388) (lf 8707709976289488437388))) (node (node (lf 5435957257) (lf 516143) (lf 3326211) (lf 5435957257)) (node (lf 10478164982626875768844) (lf 6510223377) (lf 3277149) (lf 10478164982626875768844)) (node (lf 2751766533) (lf 123709890928797) (lf 1835104) (lf 2751766533)) (node (lf 3288719401) (lf 8389501005) (lf 3288719401) (lf 3288719401))) (node (node (lf 5704425491) (lf 9445602264933327044768) (lf 3326235) (lf 5704425491)) (node (lf 6375858207) (lf 118761551593620) (lf 3441009) (lf 6375858207)) (node (lf 11678310562) (lf 6510338079) (lf 11678310562) (lf 11678310562)) (node (lf 797232803100295312) (lf 7449944113) (lf 797232803100295312) (lf 797232803100295312)))) (node (node (node (lf 13221798021) (lf 103366643761306) (lf 1007723) (lf 13221798021)) (node (lf 1237015) (lf 40136939708425) (lf 3424567) (lf 1237015)) (node (lf 53330676293657) (lf 14564368537) (lf 3539327) (lf 53330676293657)) (node (lf 102816082649251) (lf 13134550210374361710628) (lf 102816082649251) (lf 102816082649251))) (node (node (lf 24740957921293) (lf 35738356244511) (lf 210014103650366) (lf 24740957921293)) (node (lf 7969714099905612644488) (lf 7315628109) (lf 3244363) (lf 7969714099905612644488)) (node (lf 2617548835) (lf 68725987057741) (lf 1523770) (lf 2617548835)) (node (lf 4228243495) (lf 7449976939) (lf 4228243495) (lf 4228243495))) (node (node (lf 14026940553) (lf 105565935485086) (lf 3547567) (lf 14026940553)) (node (lf 121506572230797) (lf 696403) (lf 3440993) (lf 121506572230797)) (node (lf 95119098552483) (lf 121510330736797) (lf 2064508) (lf 95119098552483)) (node (lf 4362477613) (lf 130307900350637) (lf 4362477613) (lf 4362477613))) (node (node (lf 5704458261) (lf 55531042054213) (lf 3260711) (lf 5704458261)) (node (lf 12819095707) (lf 1540279456575832086) (lf 3252619) (lf 12819095707)) (node (lf 10920940892388331929636) (lf 53332690051105) (lf 10920940892388331929636) (lf 10920940892388331929636)) (node (lf 20669825044) (lf 1657385143260479536) (lf 20669825044) (lf 20669825044))))))
set_option maxRecDepth 524288 in
private def p1141834 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x100c12682d708c911d608c826885a30b4419c8380847f042c11f826887ff108c1bb864a849b100c1ff82d1049908f6211825302870fbc21d40a3879a0e8414084788143108c11e82690956126c252859b097a080c2f38213087a10ec05080a30382050c19480cb02e611fc23a43cd879a0e441ce42e185c20cc4176464b84aa10f2324c5bb03f518e631c85568c8f07f412086408c730b7c31c462b82a618aa322c2330869190e1f284308b9b17340fe46418b7609a231fc2490496115231ec3e5086d18ee21182410bc118e6189807b067a0bb2300c4230bc10bfe03b80850ad9093e090814f02ae18c2126c3ed08f1009e052848f092e126c06984710bee0bfc059824f049a00b401384b788aa12dc14c45fd814a0b7c189848f092e034c23884cd0bda180417643b3876609fc2fe4637888610d21b9c37306ee16ba31ac07f0bfd18ce21185f7093e146c2f0459582e20fbc1018595087517fe2fa81fc83b7076c25685670b0d17d6230848e8a2f0f542ff450585a216ba245c3c300030004245819483b7076c13340fd84a203f425e450382e205bc30444ff874e0e94163829281fb03f4304816f04050986130804b03ed03f60b8820280df03f403780aa89f707bc104827089f3140c15d44ef819e086a16cc2d900c9138e10281fd0ace12720f5c22103d607cc10b44d987a214ca10bc4eb042e014226ac32d043d12a629481590a55115e254845688ef12a423b404989b20122000c4d9000112de27f84b688f3141423c444d8a0a113225dc4e309a911a627184ba88cf13ec27c43c58a2e13bc1e2404988d2012222ac4670091000622a800088af115c000429d86160a7209dc1f3027517b618485ec8b7f08342df45c387c217d20e4c20d0b85051e0e4814680db037403645ed85be029417e45c1868e17b2226c44d000112d61fe840307da07942d744a7896a129a252c5170949018603085c08c6301dc228462f8336086210ac215035918a616582cd03651816302842a8a07067410c447b8c520baa231c46300910a761c0829d05f5118e231850308f517b604185ec8c5b105c215462b82b214e21b2c2cb06c9134620b85ec8277012c09d84d1044209e2314c40905ce0e7a313c2df05d9124e20b84928c4b04bc09c82b48c470404028456b82b6054c299450b83ea142a1b6c2b70ad50d9e16f82fe856b0db415a83668bdb07f4249c4930bda10aa1b8c15f033606b2171c2e306e20bea310c4170879187e05280b28c3b07f430dc58f05d9186620e84c3868610aa159c4c3056515d62ba82688c2f05641d881828c2b02dc24881fc8c270d8417a460f8c1e17942154611864a0eec01b82ac8c1f0cec176460d8aea17da305c3210829182605180a108a1181e0ac81fe8c0b17941764603885217e62c984028bef02941024217819a085a2b4c1f303d601421c4c3170711140618b85f888e70f44214446f8a0211ba22fc45f08e511962328048890f0c7c17a446188c202942b4445b88b6121a27ec3e90bed1216280848487130b541c444bf897e0aca263c4fd098d18061bf80b08bff09fc1d783a08bfb0e7c20482ee85e30c4417845bd84fe16f2178c27f05e117e608985f88bf7059c1d245f9805a02da260c4d708a70acc22984c08bef011c0db447189c611c22fac229033a06d22f9c3ad0742056c29d44d1809a07cc130827688d715e4133444b873a101421440d38a2e1342036c06d065a034a0c5c3b902d2062a043c001010e112c281846a8be3091c13345ef882e10a22f6c5010a1917ae16f82fc8bd301fc0fe45e7884608422b9c57303f5179628684c98a02132225ec251040911e625e82b288bb117423c45e38336087a0cfc19f043113ae12d84ea8bc30dd421e45df83d201422eec22b086916de10783bb0b6d176e1ad84348bb30d842ebc2310869175621e859b0a0d174e0c68145031d174617785cf8b1e08022e6c5bb04d9172e11784348b930b1c16284308b8f0c8c2da4287855a0abc14382dc87b7105c1ed84288b8b107421545c382720c8c06244eb84ba0142265c4eb09f6132a2e0c1c701f601422dfc3250b65123627d848c8a1707b402844e78a16139a2dec2df05dd16862d084c68b77159c25645b985120e9a244c505091116de19284148b6b110420a45b388861052274c50109d113c6222838e88ff13c423f45b184a210f22d7c0490566119428284bc85730ae41b445ad863216ae1ab82f48b4f0c642d345a986c210d22d3c35505e9169625884e189c613822d1c3830a1314242d0c50b09b9164e2bb84f489e7166c27945158876164c28a44a388be128a2cfc3b90749167619e81190705166e28b85148b330dd41c14597822209b22cac51b093f140424f44d38a02134a2c9c5170955126622f84988b2302cc248c49109fb142c236440b881610ac27e85170a0d163e26684968b1b0d1c215458b808606da2c4c04300a1161e0a981fa8b0b056c0fd4147828e05da2c1c15903f516060fe857f88b21432266c45d099915f601180648af709a42bcc4ad0aef142c28445758956126e28b849a88a30004024844d0a0a1192227c00108a2113a2b9c4950ae313ec27544b388be12ca2b7c50b098d15b600082b3089e13fc25f456b85720daa22cc459092515a624d82048acf142c248456581520914102456385120bca2b0c1df04cd) (ReplayFast.packedGroup 6 0x80c1028067087a03d43344491892202c206ec3730afa03742af40e78596039a2bec227033606ac0d981eb0432071c342821e881f06cc0d683cb0296100c0c182cf0af90f9e2b385770c0e109c038832f01d50f7e1d8847f095a139c2bb844a8357089c0d5862e83e30dc40f885de858f06cc0d683cb02960e72162c6070ab503fe0b181cf036902fe07f8061038e014402e806f017d0a3620b85e0839f0f7c14641ab83360dcc113804700860aec275821f01fe097c0e581cf03560f2206ec3e90c9d036e0cd822701b6086418c831f081e08ec2d480dc851b0f9c15d40dd8aae0dd42af86210a3e128c33740db83360dcc113828d0c0a0aec317821f01fe0b1416380db0b1206cc0a583e106e2036c06e827b0d1206cc1e58687065e0bd403885350ab6037e1d0865509d9036e06f80db05e90b1e0e382c68d0f06cc1e586870d1314d41d8855a8d0f157c20b84270a1a13a41d0855a8b13066c11381cb035a0b1e0f5825e81bb0bcc06e82f6858b0a24163428d83360dcc1138653058a058c0e582c7051a0aec1ef821f036a03fc2c442c782c60bcc1d4835f07be0aea162c653033600141138675058a0bcc06e821e858b066c1138005052a0b1c16282c9036601840e381eb01ce1a1607f825e8ca7089c317464d87620ed42a5462387a20e82302c28506be0bca2ddc2670b76160a2f1c25104050ae615b82b886e7089c06885e284b707940eb8372843b096c10e41c3887a070c21c45eb841a0c8c20a421b81a2086a2d2c3c7043113de13c8275038e01743114463863a158a1bdc64d09ee12aa198c34705be0c1c302431b82ae053c227412388c6048a17dc0d101d10a7619e808305be0c1430e403b845a00ea02dc33b082e10ac283859b08ee0c1406982df06ea0bec28684c905d61444270829d0bc2070c2f580f307060e0402d84b6849b0dd4126403b841600ea14bc37506610a4e149829684fb0c4413e400d810a003216cc3050b49085e111821684cb083c13241c58636194a0c7c04305b1062e1c6832b06f505de017818b031e07140bb4505863e000c049802f041e141407c80aa8d070edc2dc4681833a087a33fc3e108651746052830d0ba115d62ba8202818b012c01980ab0189190e1aa86428cfb01c427145ed86ea17b233dc49909c919e6270833883db09cc13a81ed0c810e9e13d83a6885b089c06780e8856710b428684c909d20aca33bc15b040119d617b82f5058a0a52300c3d90bdd16d619085b48ba70eec190866a86ef0944300427184e20744320425784ae11941bb843c87f7174c0bb43f9882e0dd41fd847707f20fd425043fb8a3214742bb84e1084e0fec1c04673861a155a338c67106120c342a846718a460c142924265877600dc0c741b9824209941088141037211422d1c0c1002a03122d0c3430b45130e20b84c2839b16841c040b7805a0c5c05b41cb839607340a4466f8bee149a333c2d507010cde19b866681f3031c07c80c28cdb05440ae844d00eb01d40fe4641826604a4028405780ae01541c345918c8207f228dc3ed05ad0f3618480a500fe16442f44327882e02942fb84e3093a127c03c85770a3617bc215862108760c9c15f83bf079919ae1058447082919a60b8816f08a104d61ab85ab026a0bcc1c7809505820a52332c1fd0cca10aa0bdc4b30932128c0bd82668ccf106c215417b840605ec0fd437f882e199c101817b03f6123c22c859b0a1a0dfa333c417093a127c2bb851b06ff10ac1bf86208bf307742fc466580e20cbc17a466388ca1134330c07303f9197e241856703f517e62fc842e8c3701fc2c0807f085617a4203861a8c670ec40ac817e88330f3c20c84288c1f0fbc1f685ae8b4b0b7c19d860e8b47168c21544f78b3618820f9c49903f506261dc8167031100ee1dc81ef02ce063c0f983ab003200ea279c4e1053a0baa250c42707c714241c0429385260f8c162843686730b541c342ed887e13cc176424d895e137c27b851b04d610fc2f0810f02420fbc1f684210b5e093416b82bf07010bf6250849f0976146c17e42d18b4a0e1a124c24907de0764319843e84fb0ce413e82d10b4316841754659883e196232ec2df05f5196e12481d904d5196621085ae8a0b024c17b801901850b5e16b85048a0301e42804331861a193425580d30b360bf617e84070bc10bfe198833905fd10062d2826a85db0b541da8400813b046419e81e304da12b42b782df060a020c1764097812e000c04e41f5826607d413c45fd80fe17f42f445cb8ace07f21acc35305750d362e5822f06b20d34219864f87c20aea2e8c113016109161aa84410869003e122810f04d10036006800f0ba117b62fb864f0bd9195e12382048cab1264303465386ae024417a4593803a0a52237c46f09bd11de1ba843887fb10a42c983fc878315fc0fd42b38736102417540cb8422084c1e080cb08ee0aca305c3b70c1519461ec81dd0c05193e25d84a08c6713cc200459783c6165a2c6c3090c4d162e12886328347072c0d141f383e6162a281c41d0b19050e23c8257028616ba0eac1d50492099a260c25108750f4e0f0811b04d90f36260834a868b0d141eb8426829b05340b7817e8787080c28182048303060c09f8180832b0f0c0ca40a3879a028c1e984788c9b047c134464b848211fe0f1826684af096412b8464849b)) (q (ReplayFast.packedGroup 6 0x3417280ad01aa021e146851f0932128c0fd865701fe07f409f80a7010d041e123800f021e003417280ad020e12ac256849b0ace195c07f816f022a0512083c475020e14ba087c247001a035400782e5015a043c25584ad0936159c32b80ff02de05160fd81fd02ae0e4a087c55f020f099c1bf8268801f041c006800f06ea091c0f08529023211d42ba84ab095a12c424d859b0ace138432b85e1087e029c054841f084207040fd81fd027e00442278451097e0d041698384820f003400781e1048e14b408c84750aea05ec25584ad02e2139428f849b0ace195c0fe807105ea0cbc1ba843d070a107c21080a905ad03ee08c8343028900360068546814707b4102409d82320732006c00d0a6901a621f843d07de101c13e8658801b003404e8552801b14b41ba800d0abe015e123817b0a3e1882006c55306ea0032018c423048e076c32583c30b2a0fb4255814f02ae126c25284bd042608440348000801b091c006853f084610f40bd851e801b003c018830500ae003400fc22b0112033c277821f033a066407d80e301ca011c1ac400d814600340f1824700260024005801f09b6139424d84b30aca09ac0908372801b152c0ac800c8147078c12383b503960b5417682df049a043c090824907da09f424f84c906e616bc04282e080af091c0ed82c50a72003616f824703c60ec4051824d090a116424f86330c2e181c2b2817102de003402b8630806308ac01880130c7a08a41b18353001203460678681057500c612381db0a75007e115801f065e10dc0ba83e907c2034415d401f80620114047822b07060e0408382cf01d6031c1b18353003e0aea114c22b0c7a0d4c1b1804502d6170c15d40a389b6139426e859b0966139c21e843f04d610841f781210146043c232401f87c2170c114801f08260ac20e6c0830b2105d60478174801f0c7c00741cb83c6100419c400f8aae151c00783030a5a091c2a98475096213841ba859c828b15ec316400f863e003a03bc2d50969003e2ab85350a8e003c1ef83b2801f0c942a9800f05be091c181825f028a152c32681e3049a121422c84d30c2e18cc30382ff001a05bc03b81ca828b1934123830305be0dd42ad851505e209fc0f182d5049a14640e6845909d2051212fc54d048e076c1ba853b0c7a0cbc333817b09c9072e0e5829881f703ec12f43b3848e15540bd851f0519003e115800f0a7d0e461f2822886e7080c10280a70cd10aae0228372849f0b3c15540f5880a03d20f0c0910c2507563248268822b157c08a85130985045624c84b30229033606683b2822b045403ac075072104560ea811504d20784136400f8c76147c259849903ea0754007824f03f5049e1f38126810f00440434127824e01421f3c033025a02f21b8c12706e10f7e02d855e8767049c071439f867a020c313439380ce021a0f0c1e10c7d0456084811508a90e4618d81fa85ff0dd432e42f184fe139c2b7815905e1093e12781fc837306e413342f1873e0bc41d9839107260bfa178c27f09ce15bc23d82f0879307cc28f43c38c92192a1d0c2df0a3214742b784bb09e50e7620b85a0870f105c2e0437381d600841b18290825704dc09580508487090c0ec826686e304b40284229845210ca01ac03506e106e608781b886e304b4063433b80ee0c6a17ec07100f216ac29742e9889607ea150c27b05410b462bb8664858f0c3c2a6411f823e0b4413442c58ad618ac29842bd874610c200ec2f3003a0bd215bc2f305ea17242c942838afe17a2140c4990bd1063602f8063031909c624981fa84b70ec41ce421787060af41c341f5848209a20f8c2470c6907b61ba82fc83a3110c11284328397115c25c41b5825e13ea0a4c2df029106ae19d861a833704fc1034175808a03a20b0c3d90851052613f83d105d6179421341458bc210140ff82e9073d03fe123820281eb15cc1ce40f383f6091c2fa40e78be215e42f740db8bfa149a05cc4410bb5026611181f509d607b2032c1610b3d018607980b08027004c15b80db044e00141b9819b035603fc003806103d60dc40d981ad0c520f2c161814b07e202e4275813300ca03ac0388099006a14d4344855b0c0e12542b883a10aa609fc2a640b98336089c0d581eb035a051400981b3058618a406d8005000e09c40e882170c82019407580b9013101860098227033606ac07a8653029201840ba815f03e206d406680e682eb03d429a414986e214d207ac22706e6066c0d580ff0a2a089c317823b0a8e192423f4013844e0dcc0cd81ab057618bc00981b30792071c1f94013844e06ac0cd821f019a07c429a82270356066c1b9821f019a07c40a4817501fe03d40094175844e0dcc0cd81ab01fe1a2207ac227029606b40f581590a89004e0a4854706e60aec1e582270356066c317823b077a037406d80ff03d613ac2ad813300a6004c16383a10aa61014141828104fe15341f3849d090613d428c83c3081e10f4293825b01ea155a009c4ed09320b1420b80128293089c0d5819b043e03340f88535044e06ac0cd821f019a07c431783df0292072c0ba451582b2156a1efc2270356066c1b980ff01ba0f2c317823b02960f7c2ad444b892a11642b8850d0895063e20b851508fd03d601a818e80270ec403880eb065e06b40a581b30796109c1f3850d093a146427486230026) (ReplayFast.packedGroup 6 0x76123801d0062009200ec01d026200bc12285568063029418680a2805f015c2af4017863a0edc14482ad0552017c01c80170b7100760128059003a155a00fc41708e5007600e80250262169c03882470bfd007605382630062007c017801d077601a411a401d809a098c0538031005e091c1908025022a007411c406982ce16e2017c04d0aba00c400f80a902b614f40a8815d014e091c0bc80250642007403a80a10a7d007e2af8031014e007c01785130a6a12cc0798024805f18b41978462803f007c2ae80ef0a6d007e0128263082e007c29f823504820694017853309b2032c239823f04ce0314283806903b21194252859b05d212242f3843b02a20652017c0cb0c95007e06a8533005e14a4113801f0a6100be20b84730a261264259811100ea09b432d824b03ce00ba06ac0d50236144c2f7860107ae14e407382270a5500c6018804d0aa9039e20c8597066e12b407384be823712cc079c0f308fd04561ab8462814f091c01280a70216046c08a8556814f04c412380a7004a169c03885fe8237042c08d411f878e087a08dc0810a91045616a8375023d039e2b380e681e3085407140a7804a015c05380570062155418c8247004a118424782fd03f9032e07880ca82170c3c186854881e3044403c86468197090420b84ab095a12942cd85670aee084c31081fd0bde1714078832900e6032a07fc535076a1532079c4b309320f4c31f80e783f6198418d40a7814e153a050c0a10216046c073848f0936166c102823d0c11039e12086630c1a090a00ec075003a14ba054c0f30049029e2ac8317048e020204ec09501d5015e012824700ad01d608880790b21015e02b8114803b004c1ab85ab003a02340044059848e029414b405786ea0dea026c37d004a091c08a402584c6149c096813101fe009410783b9001a171c2af8247009a126c02c82030a7605b40b38189074a074c1e580e6804b03fc09885270a6a098c00680570882041c2a6824703c617c41da84ab095e126c2428203040a029c05480250306054c321853a80af157c131800d06fa0b9420b81e3013a091c02b85f1079e0f5c0bd8379095a12fc22985130ace135c21580750695041e1aa846281ff156c07f85270262098c006812d028a083c2af844106aa041a0a2c0ef0a6900ae2cd81c2804b009401540ff8ab6149c131800d06fa03fa083c107056d04c60188552825b0c8c006404d882e0132093c35f06a20342065c2bf0195048e0678008800b05a40024121860a0e7a03bc3b500ed045631a8326821f0c2c1d040d1844e0342084c4470bd500ce0198186818b046c0f3826a8187027c1b340698a0e144c2cd84b308760fdc133405983be11ac3004031806201641dc80690186042406240c383e2157c034803100b2091c20b85c107720df406186010bde14ec1e585fa8213083c2e3405980b2156a07dc30703fa163c2de405981f601640348031017203160f88526817311042db854c80b307c4123827f00d21104018805906b6031429f84230a4e0c8c10785c702620e2c1b780b9086210f411983cb0a32139c2f94059860e14b40418059099e16f2083c3bb0b6903fe1e885ef0a26091c02c80c281f7156c2af80fb07a20a0c2f740fb81f6157a02cc4b30932016207dc41707a217bc034837d0b82091c06140dd860e16f204ec0e70abd00c629a8069013a03740348441048e05ec0ed851f0a760e4429f8423006210ea077c1e3048e16ea06ec44103c6091c2f885bb03b612b429c856703f607f404184a906b61912062c35b0bb9030e20b85070a26166c259843b0c42099c13483ef01de079c091409d8abe14d420b81e3048e05ec23f818f01ce144c25683ed07ae10ac2b3833503f607f419d84be810f0cd4215406985ca098c00680690a8614842fe8540810b125c266858c80d3091c0348551001a148c3388081814a028a034c00d00d207c42924069848e17b40068526805700ac334404d891e141c3324005800a013202cc26704d2090c02c8109005d00360068556809b0ee41078176803f16142bf83da801b151c00f800d048e157c20b831f051a147c28c849905a1003600f800d009a091c034852d023211d42ba84ab095a12c424d859b0ace138432b83750bc2029c20f842103aa07f409f8081010a0c2c2a64085842e15b2034c31f03c101361078021863e00dc1dd8611055e0a14010402f88ca19b40fd401f805e1504123801f0aaa02b407d8086805f0f7c00fc01f0aa5008616e804d00c60fec0c6401f8a8e0c14123809d003e008429f822b0a590086123802e803f0c14123809d001a0084123852d010a0034107801f006e0eec30882af0582031416e401f80d2109429d80dd003e030c0044021848e0084042c53f005f028c31d80a70a3e12cc24c84a703fa02140174021864a01a4010852c80d3091c03484ab0ac101a612380a301520dd42cd854d0ac201a425881210cf1008612380a3013e0c94212853b01ba007c01083b907ca059c114829307550086004808f004103e61d7839a817704fc0b9402f884607d40dc81fa80430594017804500420aac05d8127052207a427e40c5825a00d404480c48187083c017808f015703e405580c281ab078c1e880e6801b155c0068546801f0dd41858666801b041c123800f0a6e003407d8528801b041c123800f0a6e))) (q (q (ReplayFast.packedGroup 6 0x8bc33f403b861a00ec022855f00260cbc1b0835306c6154c15d801d00fe151c118843307c20f7429d855b02b602140fc404d8aa60d842964045816203142a98013065e01342a680450a5a01e408985cb09ba0e22022c0c50aa601342a6837d0216004c19780290a760f6403a842e80530b54062855300260cbc05280450a0e144c288849b0932117c27085f7040e07ec0148389070203dc0df8058808b0cbc2e2842f0a7e0f2c022404d863a10541dd83b700e5004e009853f012e0232009c0b1012e149c0478013007714b403c804c8027020404b8527012a157c06285530076019411180130a7601f4033809d00ee0362040c0970a4e023c11d8080813b019c10d82c9017a0aea03ec0950abe019404b803b0a4e03142a980130a76088c07480eb019e04cc32084eb00ce01dc0cf800880ef0f64145828f0a9a156c0ad83af05d1019e04b8527012a157c062855300ca0be2009c2230026010c033842d025204cc32080090ad213ac0cc8273035a082c0b580738112156a01dc0950abe105c04b8527011e03142a9803b0a6a0224039855b002e02842a6853f005a01a40fe8615067e0ccc247811d021a166c3078476807702542af80970a4e023c04e8065018a0dd4073852d0aa6105c01d842900ea153418e82f480eb105c283859b08ee14442708375001e0ce419f8333023a0434307403b87960f441ec855b0a76118c01d4073812e149c039807d012a157c062855306ea023c0bc80890ab6005c050854d01fe14fc16a802d00ee0f5c1e7807501520ccc1f1862c815312fc2b6831b0cbe060203ac3d706ea105c0eb81e507f20fd4199847700ea1474086867880ef0b5420b84290c060ff425085070a1e06ec19f83330b36119c1ff807681130f4404440a1812a157c04b8527011e027403280c506ea039c296822302f2154c20b80170a9a03fc16a86510a76019c021826f019602840e7409d812a0df4224409581ca025c04e8553012a0c7400e85470bb214b408a853f0a9a023c091409d812e036a04ac0970a4e02542fe8552812f019404b84870aa5025e1be809700b6157c06f81150a7e175c2968121098a166c1bb409786fa003204ac06505e9023e1818065060a0bd42a94089872e14d4344851505d1019e113809c80cb01940338089012e00742a3808f0bae157a047c0650aa602240628526811301942a983df011214d4033837d001a10d4032855300e208c4117852d0a7604840a985ce811301942a9805b0abe019c2db854d00ca154c1be800d022a10d429f823106ea14b4077833d021d019e032855300ce0df406f855f00e2105c16c40318112023c018409187b217e2033c0650aa6149c00e8547088603142af406580ca019c04a806501aa14fc04880a881bf110c00640a986060df400e8411081a151c12885b301510256032830301aa14fc04a830b0a9a16dc29a856306ea03bc28a83c8812b0194033c37d0ce6149a032c0b101aa14fc04680650a9a0c7406a853f00e20df4048820d0a5a008429a80670abe16fc22183ad076e156c28a82f3086209ec1e580de80cf0dd421183430c32019c1ce802b0a0e144412a811701a6166c27084b708ee0e04171851a80cb035429f807100ca156c04a855f083a1604239409580ca01c404a852d01620a6c221804d0a4e0c7c15b404d8226013204ac0d50a7e0244046c58b0a4d019616a80d50a7e01c408c8527024614b404a808d001201942af80b1046218da032c29b083a07f424b845908d214342148161079614ec03281630a6a03fc1d4802d0541048e293811306ea0ce426d811b8b3603ba08cc0d50a7e01c4048852d023614d4091854703c604642e64123863e08341ba81230abe16cc221843107460bca091c3430c321424333411b863e083c00e83b90a8e16cc2af825100cd035606a853b0236157c1ec807103fa116428685ee823702c408ac2250c6d0446007854c81cb110c05840d58162035429680710442039431b855e81cb160426140d5812a02340184045802608b4093835f06a2002415d804501a9027600980e5013a048a03dc07b0aa50366277800881971904065819901b206ca07cc20d063e1052077c4230b6102ee20e81610a7502ce1d382ea814f029c28b407b86fa18e4263807a816300742a3409d808a0272015c4170c5a00ac283405983fa03bc057819a80ab0f4407c4049814a01fc26284cf0936126422f85f7040e07fc05980b100b206fc02a8049090202ea079c27904e604dc27540ab827614ea054c5570abe019c29640038cea0bdc00180aa80cf0a3428c857709850046054801104a212f42f185e70876019c09f848a817705f405d40ef8022198a05ac423098100a6014811d016903b612884e281cf044c1ce40ab803202aa023c3750601010e023804309d6086c27c40dd89d6169206ac19d03d606ca065c2270c82066410e40c5862606aa03dc07b0ba102f60d082188153094c10881bd0875029e26580dc81470d54179406183ba0182017c32f005d015e16f830900fe015c31a83cd0c3a03b402a8347024901be03780bc81430d4417d40878afe11ca03ac4650b5e113420e8419079e0e540c983c50a0d01a62c085c4809b01340fe4061876205540bf405981da018202bc07f0bd20c24026c0a5092100e620d80868063004c004402f861a1662012c14b03e5) (ReplayFast.packedGroup 6 0x151c10680050aae04e401580710182027c102402b8cee08042ad8153004a14d200ac029003a151c11183870a59001e2af8029001e00142ab801d0a8e0424106802105ca009c09c838f071a0cbc1b7802d000e088400a82770056061402e804f03ed005611d84170baa10aa003c02d004200142ab800f003a151c09c8027071e0e34195836f065e157c014820d0a7e171428385130b36126400380c10206005413b823b0c41005600e85470ad2142c29d85870a69001e007801d0a8e083401080050aae04e4038801501c2080404d836d06d608dc0a5800705960b3401781ef00ba14d401e860b0a2900be13b81a3036100b60028557001e00742a38139004e00841c681c9020600ae00e8547004200142ab800f0272009c0154029801e00742a3820d0042009c0028557027209e413a81c700520144031802b83160e3a014c20d027209d413c810900960414080838d0392168c0c282a70079009e00780050646155a012c00f000a155c0108323041e0ee420a401f801e00842db4017800a041c2ab4013844608b405d853e802300142ab8445000a0d342ab400f8a4e00442af80130a6a00742a3800f0a5a01e400f8553068e005c14084ce803f00142ab83190cd60ee40fe8417010e156a007c0130a6a00742a3820b000a155c2e98021013214fc0078553063219ac1dc8134801f003c293401780fe1632009c0170aa600442af801303fa116428680b104c6149c0028417068a00e420c847908fa015a00bc0110abe004c0fe84590a1a00940bc8017003e156a012c01303fa125c23885270a9a00b429382c70c3d00860028557088e02c2009c52700fe154c03880050aae01e42d6852c802302c400285570a4e00442a98355022a14fc2d380a504a219f2008c0050aae00442e985350a4e01fc18482df0092163419781150a7e009c0fe40118a9a149c18a807f0092163419781150a7e003e1288634801b14ec1ea85f2800b00a4293837d001a0044014852700260df4106800501be074411280f30596003c2a9834f063e0aec2d2811f04ba01b405f400f8052149c002820d0022074400982cb06fa037c11280f3065e0c1416f829d0c3a14b40388353025e0aec06e811f00ba01ba002c013065e157c249855f000a02242ad853500260cbc2c381fb03fa14ec0a5807100421a0c2a6862d0a221384007402180220884014852700260df415a86250086038c066832d0ad20d940db4011800a14d4009832f0a7e00842af85c5083a01a42838513093612942cd84990b0e00440fd40218052149c1be80df0a7e00742a3820d000a004c0108553053a14b4097823106a60d8c13a82790576071c0228260804300a4293837d01be00742a38013065e0d741a780f9057601141ba853b01de147c28e849909c21614007855b076e1532002c0210aa600142ad802b0abe00a42938013065e0df406f85b7060a0b7c2a6827f05d6132426f800e804300a4293837d001a00a429382090056157c009834f06ba0aec002855b065e0df406f8021008a153429d800f0cf61612002c02b0abe00a4293837d000a007406f83b901f2151a002c02b0abe00a42938013065e0df406f83b90b6e1534002800f09fe0094272402b8052149c009832f06fa1094015853f00d201c4018802f0aa60ad4019854d041e0ee401b8325006a0a1a017c02b0a7e004c19785c50a221384014802f0a4d00ce018802b0a7e004c19785c50a2612640fd814b0a1a132418883b905be02ca018c013065e00ac29f841d0052149c2ad803106060c7c192855302921532018c013065e00ac29f85c50a1a156c28984990b0a14ec1e881fb029613a40348071083a1094014852706fa00c42a683af00660e6401d85530a0a19d201dc311056500ce0388013065e102c02a82e704f60bdc2a94031841e00dc1328021018e07a41b882b480570df401485270056083c010805b0aa500ae2a682d50056004c197853b07b210bc28884e10052149c017855306220dd41c0402f81620824009832f06fa0084088402b8052149c1be800d0052149c009832f005600bc0a581670ab60f441e0842e805f07bc1108209035e066409584fb028e00cc275402b83de0884014852704121094009837d059600ac017836905720fac0c4814709a900be0f78221025e06d4018804301e100ae00982cb06fa06a40b3816502be0fac26a800901a20ae2014c0b1061a004c19780290082157c31685070a22034c270802f023a0434057803b05360dd4023802b096d00ee009832f022100be0178012805300a4009832f088613442af4029807602b401f855f018a154c014852d00f2044c05885cb041611b429a8089016e156c00b854c805300ec01f855f018a154c05680b1041602242ad80170a9a0c5c009803f0abe03142a9803b0162082c29a80ad0112156c00b80ff065e153416a8091005214ea01fc013007e010603c807f009900fe058803b041614d4009832f007e14b41b0835306c608c42a982bb08660c4c2f4861d07960f7424a84090ab614542b8825a807f00ec058820b0a6a004c1978113007e15341c4846f0a0100fe03d8113016200ec1058535015a004c197835d069e005c15d855b0a2a1a241de8583091e125c24a849b0b36117422d848d01ae011429d81dd029a0f54030803f0082069c07a817101fa065c2448256808b)) (q (ReplayFast.packedGroup 4 0x8940ad853f0402046c2474003801e024c0028557004e00742a3800102720d54278800700060422003c001000a155c01380a2800700142ab801d0a8e111416082bd05290006013801d0a8e003c00285570abe001c2a9820d0052071420b852d0016009400f85050ab6000c23980710116141c2898009094a166c24c813d040219dc0ae853b044214fc128823d016a084c10883ed01920002005c0050aae00742a380070aa6003c0108109041a157c01381390a6a002c06382f505ee006419782a504e200f40a980aa801700142ab800f000e154c00e854700420714296855f082e0424013813900e207f424784590b36143431685ef066e0cbc1a4838f07160bcc15182c106de188421c8259077e0b6c0298142800f157c00e8547001e00142ab8109075a00a400382cf002a14fc20e80130016074c30183d90a7608b42e0852c802700a400e85470a06004c296400b803a151c0028557001e04e4106802104ee08ec00a853f083a0b3c0148109075a0b9401385070a26126c2528499042608440c8802b0a7608b42968083019208040a58141005a0724063806b0136002c00d81b107960ff430181bb091500b6014801d0a8e009c00a853f0a0e126c2898499083a00ac29d822d0a5a020c00780050aae042415383310a9900ae11d800f003a) (q (ReplayFast.packedGroup 3 0xc1c0c182ef00460a7c06181c88017000400780050aae00742a380090a6a000c008853b0b0e1254233857108b6054c08483ad000e01c42a9802701f615340ee800d07aa060c201827b0046093a004c01d0a8e0004008853b000a003c2ab800700e2000c2a980b9004a156c0ad80a6800f000c2a98001000a155c003835b0a5a020c00e8547088a009c0078139041a0304063809f09ee0894076853e800f00142ab801d0a8e00042228027001e04e4278820d0212031c153805f08620b0c16d4003800a155c000802706aa0bd40028557004e00742a38001088a003c09c835507160dbc008853b00e2000c00b84350ab6) (ReplayFast.packedGroup 1 0x1d0a8e003c00285570002000c2a9800700e2042400883ad05be14ec00485350b0e054c2478497092a034c266845b0016156c1db854d03ba)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok1141834 : (runProg 5 (evenMask 217) (s1141834,get4 s1141834 0) p1141834).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z697 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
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
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2506 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3929 := (m.pairC 2 0 50 0 (by decide))
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 50 0 (by decide))
  have Z4094 := (m.pairC 32 1 50 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4122 := (m.pairC 38 0 50 0 (by decide))
  have Z4123 := (m.pairC 38 1 50 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4156 := (m.pairC 49 0 61 0 (by decide))
  have Z4160 := (m.pairC 50 0 61 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  intro h26 h27 h28 h30 h43 h51 h56 h58 h64 h90 h123 h124
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u43 := posOk (f:=f) (i:=43) ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mpr h43)
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u91 := (R u27 Z1341 27)
  have u37 := Z1871
  have u101 := Z1872
  have u107 := (R u43 Z2170 43)
  have u120 := (R u56 Z2859 56)
  have u57 := Z2912
  have u121 := Z2913
  have u122 := (R u123 (R u121 Z2930 121) 123)
  have u125 := (R u123 (R u121 Z2935 121) 123)
  have u113 := (R u123 (R u121 Z2936 121) 123)
  have u105 := (R u123 (R u121 Z2937 121) 123)
  have u89 := (R u123 (R u121 Z2938 121) 123)
  have u59 := (R u123 Z2999 123)
  have u127 := (R u124 (R u123 (R u121 Z3026 121) 123) 124)
  have u115 := (R u124 (R u123 (R u121 Z3027 121) 123) 124)
  have u5 := Z3893
  have u69 := Z3894
  have u3 := (R (R Z3929 u51 51) u115 115)
  have u67 := (R (R Z3930 u51 51) u115 115)
  have u33 := (R (R Z4093 u51 51) u115 115)
  have u97 := (R (R Z4094 u51 51) u115 115)
  have u39 := (R (R Z4122 u51 51) u115 115)
  have u103 := (R (R Z4123 u51 51) u115 115)
  have u63 := (R (R (R Z4161 u51 51) u115 115) u127 127)
  have u25 := (R u57 (R u27 (R u26 Z1239 26) 27) 57)
  have u99 := (R (R (R (R (R Z1817 u67 67) u97 97) u103 103) u107 107) u115 115)
  have good : Claims4 f s1141834 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),(R (R (R u26 (R Z1313 u25 25) 26) u30 30) u58 58),(R (R u56 Z2884 56) u64 64),(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33)⟩,⟨(R u26 Z457 26),Z1729,Z3505,(R u26 Z457 26)⟩,⟨(R u71 Z748 71),(R (R u43 Z2195 43) u59 59),Z3861,(R u71 Z748 71)⟩,⟨(R Z995 u28 28),(R Z2456 u64 64),(R Z995 u28 28),(R Z995 u28 28)⟩⟩,⟨⟨Z87,Z1528,(R u63 (R u57 Z3117 57) 63),Z87⟩,⟨(R u27 Z496 27),Z1844,Z3578,(R u27 Z496 27)⟩,⟨Z778,(R u124 Z2266 124),Z3945,Z778⟩,⟨Z1067,(R Z2567 u58 58),Z1067,Z1067⟩⟩,⟨⟨Z264,(R u63 Z1557 63),(R u124 Z3302 124),Z264⟩,⟨Z595,(R u101 Z1932 101),Z3666,Z595⟩,⟨(R u1 Z817 1),Z2344,Z4070,(R u1 Z817 1)⟩,⟨(R u7 Z1148 7),(R u37 Z2710 37),(R u7 Z1148 7),(R u7 Z1148 7)⟩⟩,⟨⟨(R u71 Z368 71),(R (R Z1605 u91 91) u127 127),Z3341,(R u71 Z368 71)⟩,⟨Z697,(R u57 Z2070 57),Z3762,Z697⟩,⟨Z894,Z2374,Z894,Z894⟩,⟨Z1199,Z2788,Z1199,Z1199⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97),Z1437,(R u57 Z2926 57),(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97)⟩,⟨Z467,Z1752,Z3519,Z467⟩,⟨Z761,(R u43 Z2227 43),Z3874,Z761⟩,⟨Z1018,(R Z2461 u64 64),Z1018,Z1018⟩⟩,⟨⟨Z159,Z1535,(R (R (R Z3180 u30 30) u58 58) u64 64),Z159⟩,⟨(R u43 (R u27 Z512 27) 43),(R Z1865 u99 99),Z3613,(R u43 (R u27 Z512 27) 43)⟩,⟨Z787,(R u37 Z2291 37),Z3960,Z787⟩,⟨Z1109,(R (R Z2592 u113 113) u122 122),Z1109,Z1109⟩⟩,⟨⟨(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39),(R u63 Z1562 63),(R (R Z3314 u120 120) u127 127),(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39)⟩,⟨Z605,(R u101 Z1938 101),Z3710,Z605⟩,⟨(R (R Z859 u89 89) u113 113),Z2349,Z4107,(R (R Z859 u89 89) u113 113)⟩,⟨(R u71 Z1167 71),(R (R Z2748 u113 113) u125 125),(R u71 Z1167 71),(R u71 Z1167 71)⟩⟩,⟨⟨(R u1 Z398 1),(R (R (R Z1629 u28 28) u30 30) u64 64),Z3388,(R u1 Z398 1)⟩,⟨Z703,Z2135,Z3778,Z703⟩,⟨Z906,Z2379,Z906,Z906⟩,⟨Z1209,Z2799,Z1209,Z1209⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z1469 u25 25) u30 30),(R u124 (R u123 Z3085 123) 124),(R u1 Z43 1)⟩,⟨Z479,(R Z1759 u97 97),Z3564,Z479⟩,⟨Z770,Z2234,Z3878,Z770⟩,⟨Z1023,(R u57 Z2493 57),Z1023,Z1023⟩⟩,⟨⟨Z182,Z1542,(R (R Z3205 u122 122) u125 125),Z182⟩,⟨(R Z569 u28 28),Z1870,Z3618,(R Z569 u28 28)⟩,⟨Z797,Z2330,Z3980,Z797⟩,⟨Z1125,(R u56 Z2660 56),Z1125,Z1125⟩⟩,⟨⟨(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103),(R u63 (R u27 Z1566 27) 63),Z3322,(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103)⟩,⟨Z635,(R u56 Z2025 56),Z3716,Z635⟩,⟨(R u26 Z873 26),Z2362,Z4133,(R u26 Z873 26)⟩,⟨Z1177,(R u56 Z2764 56),Z1177,Z1177⟩⟩,⟨⟨Z440,Z1653,Z3437,Z440⟩,⟨(R u7 Z720 7),(R Z2143 u58 58),Z3823,(R u7 Z720 7)⟩,⟨(R u27 Z922 27),(R u43 Z2383 43),(R u27 Z922 27),(R u27 Z922 27)⟩,⟨Z1220,(R (R (R (R Z2853 u103 103) u115 115) u120 120) u127 127),Z1220,Z1220⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z1495 u89 89) u125 125),(R u57 Z3110 57),(R u65 Z65 65)⟩,⟨(R Z490 u90 90),(R (R (R (R Z1788 u3 3) u33 33) u39 39) u51 51),Z3570,(R Z490 u90 90)⟩,⟨Z774,(R u124 Z2261 124),Z3882,Z774⟩,⟨Z1051,Z2551,Z1051,Z1051⟩⟩,⟨⟨(R Z188 u67 67),(R Z1552 u90 90),(R (R u63 (R Z3232 u59 59) 63) u64 64),(R Z188 u67 67)⟩,⟨Z586,(R u101 Z1901 101),Z3651,Z586⟩,⟨Z803,Z2340,Z4011,Z803⟩,⟨(R u7 Z1132 7),(R u124 Z2688 124),(R u7 Z1132 7),(R u7 Z1132 7)⟩⟩,⟨⟨(R u7 Z342 7),(R u63 (R u27 Z1572 27) 63),Z3333,(R u7 Z342 7)⟩,⟨Z680,Z2055,Z3756,Z680⟩,⟨(R u26 Z879 26),Z2369,Z4151,(R u26 Z879 26)⟩,⟨(R u56 Z1191 56),(R u56 Z2768 56),(R u56 Z1191 56),(R u56 Z1191 56)⟩⟩,⟨⟨(R u26 Z452 26),Z1658,Z3456,(R u26 Z452 26)⟩,⟨(R u71 Z736 71),(R (R Z2168 u105 105) u122 122),Z3829,(R u71 Z736 71)⟩,⟨Z970,(R u63 (R u43 Z2394 43) 63),Z970,Z970⟩,⟨(R (R (R u26 (R Z1309 u25 25) 26) u28 28) u30 30),(R u56 Z2869 56),(R (R (R u26 (R Z1309 u25 25) 26) u28 28) u30 30),(R (R (R u26 (R Z1309 u25 25) 26) u28 28) u30 30)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R (R u27 (R Z1363 u25 25) 27) u28 28) u59 59),(R (R u56 Z2885 56) u64 64),(R u65 Z21 65)⟩,⟨(R u26 Z459 26),Z1732,Z3509,(R u26 Z459 26)⟩,⟨(R u71 Z749 71),Z2223,Z3866,(R u71 Z749 71)⟩,⟨(R Z996 u28 28),(R Z2458 u64 64),(R Z996 u28 28),(R Z996 u28 28)⟩⟩,⟨⟨Z141,Z1529,(R u63 (R u57 Z3118 57) 63),Z141⟩,⟨(R u27 Z499 27),Z1856,Z3579,(R u27 Z499 27)⟩,⟨Z780,(R u124 Z2268 124),Z3951,Z780⟩,⟨(R Z1075 u69 69),Z2579,(R Z1075 u69 69),(R Z1075 u69 69)⟩⟩,⟨⟨Z287,(R u27 Z1558 27),(R u124 Z3303 124),Z287⟩,⟨Z596,(R u101 Z1934 101),Z3670,Z596⟩,⟨(R u1 Z823 1),Z2345,Z4072,(R u1 Z823 1)⟩,⟨(R u7 Z1149 7),(R u37 Z2716 37),(R u7 Z1149 7),(R u7 Z1149 7)⟩⟩,⟨⟨(R u71 Z370 71),Z1606,Z3382,(R u71 Z370 71)⟩,⟨Z699,(R u57 (R u43 Z2076 43) 57),Z3763,Z699⟩,⟨Z897,Z2375,Z897,Z897⟩,⟨(R u56 Z1200 56),Z2796,(R u56 Z1200 56),(R u56 Z1200 56)⟩⟩⟩,⟨⟨⟨Z35,(R u124 Z1438 124),(R (R (R u57 (R Z2929 u25 25) 57) u58 58) u59 59),Z35⟩,⟨Z470,Z1753,Z3524,Z470⟩,⟨Z764,(R u43 Z2228 43),Z3875,Z764⟩,⟨Z1020,Z2484,Z1020,Z1020⟩⟩,⟨⟨Z160,Z1536,(R (R (R Z3181 u30 30) u58 58) u64 64),Z160⟩,⟨(R (R (R Z545 u67 67) u91 91) u107 107),(R Z1866 u99 99),Z3614,(R (R (R Z545 u67 67) u91 91) u107 107)⟩,⟨Z790,(R u101 Z2304 101),Z3974,Z790⟩,⟨Z1121,(R Z2593 u122 122),Z1121,Z1121⟩⟩,⟨⟨(R u71 Z320 71),(R u63 Z1563 63),Z3317,(R u71 Z320 71)⟩,⟨(R Z621 u5 5),(R u101 Z1939 101),Z3712,(R Z621 u5 5)⟩,⟨Z864,Z2351,Z4108,Z864⟩,⟨(R u71 Z1169 71),Z2753,(R u71 Z1169 71),(R u71 Z1169 71)⟩⟩,⟨⟨(R u65 Z415 65),(R (R Z1631 u28 28) u64 64),Z3412,(R u65 Z415 65)⟩,⟨Z704,(R Z2138 u58 58),Z3780,Z704⟩,⟨Z909,Z2380,Z909,Z909⟩,⟨Z1210,(R Z2800 u120 120),Z1210,Z1210⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z1470 u25 25) u30 30),(R u124 Z3096 124),(R u1 Z44 1)⟩,⟨Z481,(R Z1760 u97 97),Z3566,Z481⟩,⟨Z771,Z2236,Z3879,Z771⟩,⟨Z1041,(R u57 Z2497 57),Z1041,Z1041⟩⟩,⟨⟨Z184,Z1546,(R (R Z3206 u122 122) u125 125),Z184⟩,⟨(R Z570 u28 28),(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u39 39),Z3619,(R Z570 u28 28)⟩,⟨Z798,Z2332,Z3993,Z798⟩,⟨Z1126,Z2663,Z1126,Z1126⟩⟩,⟨⟨Z334,(R u63 Z1568 63),Z3324,Z334⟩,⟨(R Z647 u69 69),Z2026,Z3719,(R Z647 u69 69)⟩,⟨(R u26 Z875 26),Z2365,(R (R Z4135 u51 51) u115 115),(R u26 Z875 26)⟩,⟨Z1182,(R u56 Z2765 56),Z1182,Z1182⟩⟩,⟨⟨(R u26 Z443 26),Z1654,Z3439,(R u26 Z443 26)⟩,⟨(R u7 Z722 7),(R (R Z2164 u105 105) u122 122),Z3826,(R u7 Z722 7)⟩,⟨(R (R Z940 u3 3) u51 51),(R u63 Z2385 63),(R (R Z940 u3 3) u51 51),(R (R Z940 u3 3) u51 51)⟩,⟨Z1222,(R (R (R (R Z2857 u103 103) u115 115) u120 120) u127 127),Z1222,Z1222⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z1496 u89 89) u125 125),(R u57 Z3111 57),(R u65 Z66 65)⟩,⟨(R Z491 u90 90),Z1818,Z3572,(R Z491 u90 90)⟩,⟨Z775,Z2262,Z3883,Z775⟩,⟨Z1054,(R Z2562 u58 58),Z1054,Z1054⟩⟩,⟨⟨(R Z189 u67 67),Z1553,(R (R u63 (R Z3233 u59 59) 63) u64 64),(R Z189 u67 67)⟩,⟨Z591,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u103 103),Z3658,Z591⟩,⟨Z804,Z2341,(R (R Z4012 u51 51) u115 115),Z804⟩,⟨(R u7 Z1139 7),(R u124 Z2693 124),(R u7 Z1139 7),(R u7 Z1139 7)⟩⟩,⟨⟨(R u7 Z343 7),Z1581,Z3335,(R u7 Z343 7)⟩,⟨Z683,(R (R Z2060 u103 103) u120 120),Z3758,Z683⟩,⟨(R u26 Z882 26),Z2371,(R (R Z4153 u51 51) u115 115),(R u26 Z882 26)⟩,⟨Z1193,Z2771,Z1193,Z1193⟩⟩,⟨⟨Z453,Z1712,Z3469,Z453⟩,⟨(R u71 Z739 71),(R (R u43 Z2191 43) u59 59),Z3830,(R u71 Z739 71)⟩,⟨Z971,(R (R (R Z2434 u103 103) u107 107) u127 127),Z971,Z971⟩,⟨(R (R (R (R u26 (R Z1310 u25 25) 26) u28 28) u30 30) u58 58),(R u56 Z2875 56),(R (R (R (R u26 (R Z1310 u25 25) 26) u28 28) u30 30) u58 58),(R (R (R (R u26 (R Z1310 u25 25) 26) u28 28) u30 30) u58 58)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R (R u27 (R Z1364 u25 25) 27) u28 28) u59 59),(R u57 Z2923 57),(R u65 Z22 65)⟩,⟨(R u26 Z460 26),Z1749,Z3510,(R u26 Z460 26)⟩,⟨(R u71 Z751 71),(R u43 Z2224 43),Z3868,(R u71 Z751 71)⟩,⟨Z1015,(R Z2459 u64 64),Z1015,Z1015⟩⟩,⟨⟨Z157,Z1530,Z3158,Z157⟩,⟨(R u43 (R u27 Z503 27) 43),Z1860,Z3589,(R u43 (R u27 Z503 27) 43)⟩,⟨Z782,(R u124 Z2269 124),Z3953,Z782⟩,⟨Z1076,(R (R Z2589 u113 113) u122 122),Z1076,Z1076⟩⟩,⟨⟨Z290,(R u27 Z1559 27),Z3306,Z290⟩,⟨Z597,(R u101 Z1936 101),Z3707,Z597⟩,⟨(R u65 Z840 65),Z2346,Z4073,(R u65 Z840 65)⟩,⟨(R u71 Z1161 71),Z2722,(R u71 Z1161 71),(R u71 Z1161 71)⟩⟩,⟨⟨Z386,Z1614,Z3384,Z386⟩,⟨Z701,Z2117,Z3764,Z701⟩,⟨Z902,Z2376,Z902,Z902⟩,⟨(R u56 Z1201 56),Z2797,(R u56 Z1201 56),(R u56 Z1201 56)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R u124 Z1439 124),(R u124 (R u123 Z3083 123) 124),(R u1 Z38 1)⟩,⟨Z473,Z1755,Z3531,Z473⟩,⟨Z765,(R u43 Z2230 43),Z3876,Z765⟩,⟨Z1021,Z2486,Z1021,Z1021⟩⟩,⟨⟨Z161,Z1540,(R (R Z3183 u30 30) u58 58),Z161⟩,⟨Z546,(R Z1868 u99 99),Z3615,Z546⟩,⟨Z795,(R u101 Z2311 101),(R (R Z3975 u51 51) u115 115),Z795⟩,⟨Z1123,Z2647,Z1123,Z1123⟩⟩,⟨⟨(R u71 Z321 71),(R u27 Z1564 27),Z3319,(R u71 Z321 71)⟩,⟨Z628,(R u101 Z1940 101),Z3713,Z628⟩,⟨Z865,Z2358,(R (R Z4109 u51 51) u115 115),Z865⟩,⟨(R u71 Z1172 71),(R u56 Z2754 56),(R u71 Z1172 71),(R u71 Z1172 71)⟩⟩,⟨⟨(R u65 Z418 65),(R (R (R Z1632 u28 28) u30 30) u64 64),Z3433,(R u65 Z418 65)⟩,⟨(R u7 Z713 7),(R Z2140 u58 58),Z3783,(R u7 Z713 7)⟩,⟨Z917,Z2381,Z917,Z917⟩,⟨Z1213,(R u63 (R u56 Z2808 56) 63),Z1213,Z1213⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z1487,(R u124 (R Z3104 u122 122) 124),(R u65 Z63 65)⟩,⟨Z484,(R Z1761 u97 97),Z3568,Z484⟩,⟨Z772,Z2238,Z3880,Z772⟩,⟨(R Z1046 u5 5),(R u57 Z2506 57),(R Z1046 u5 5),(R Z1046 u5 5)⟩⟩,⟨⟨Z185,(R Z1548 u90 90),(R (R Z3207 u122 122) u125 125),Z185⟩,⟨(R Z571 u28 28),(R u101 Z1891 101),Z3620,(R Z571 u28 28)⟩,⟨Z800,Z2335,(R (R Z3994 u51 51) u115 115),Z800⟩,⟨Z1127,(R u56 Z2666 56),Z1127,Z1127⟩⟩,⟨⟨(R u7 Z339 7),(R u63 Z1569 63),Z3325,(R u7 Z339 7)⟩,⟨Z652,(R u56 Z2028 56),Z3722,Z652⟩,⟨Z877,Z2367,Z4138,Z877⟩,⟨Z1187,(R u56 Z2766 56),Z1187,Z1187⟩⟩,⟨⟨(R u26 Z446 26),Z1655,Z3446,(R u26 Z446 26)⟩,⟨(R u7 Z723 7),(R (R Z2166 u105 105) u122 122),Z3827,(R u7 Z723 7)⟩,⟨(R (R (R Z968 u67 67) u91 91) u115 115),(R u63 (R u43 Z2388 43) 63),(R (R (R Z968 u67 67) u91 91) u115 115),(R (R (R Z968 u67 67) u91 91) u115 115)⟩,⟨Z1225,(R u56 Z2863 56),Z1225,Z1225⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z1497 u125 125),(R u57 Z3112 57),(R u65 Z70 65)⟩,⟨(R Z492 u90 90),Z1819,Z3574,(R Z492 u90 90)⟩,⟨Z776,(R u124 Z2263 124),Z3885,Z776⟩,⟨Z1058,(R Z2563 u58 58),Z1058,Z1058⟩⟩,⟨⟨(R Z190 u67 67),(R u27 Z1554 27),(R (R u63 (R Z3234 u59 59) 63) u64 64),(R Z190 u67 67)⟩,⟨Z593,(R u37 Z1907 37),Z3663,Z593⟩,⟨Z811,Z2342,Z4015,Z811⟩,⟨(R u7 Z1145 7),Z2700,(R u7 Z1145 7),(R u7 Z1145 7)⟩⟩,⟨⟨(R u71 Z366 71),Z1582,Z3337,(R u71 Z366 71)⟩,⟨Z685,(R (R Z2061 u103 103) u120 120),Z3759,Z685⟩,⟨(R u26 Z884 26),Z2372,Z4156,(R u26 Z884 26)⟩,⟨(R u56 Z1195 56),Z2784,(R u56 Z1195 56),(R u56 Z1195 56)⟩⟩,⟨⟨(R u26 Z454 26),Z1723,Z3470,(R u26 Z454 26)⟩,⟨(R u71 Z742 71),(R (R u43 Z2193 43) u59 59),Z3833,(R u71 Z742 71)⟩,⟨Z973,Z2435,Z973,Z973⟩,⟨(R (R (R (R u26 (R Z1311 u25 25) 26) u28 28) u30 30) u58 58),(R (R u56 Z2880 56) u64 64),(R (R (R (R u26 (R Z1311 u25 25) 26) u28 28) u30 30) u58 58),(R (R (R (R u26 (R Z1311 u25 25) 26) u28 28) u30 30) u58 58)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R (R u27 (R Z1365 u25 25) 27) u28 28) u59 59),(R u57 Z2924 57),(R u65 Z31 65)⟩,⟨Z462,Z1750,Z3512,Z462⟩,⟨Z758,(R u43 Z2225 43),Z3873,Z758⟩,⟨Z1017,(R Z2460 u64 64),Z1017,Z1017⟩⟩,⟨⟨Z158,Z1534,(R (R Z3179 u58 58) u64 64),Z158⟩,⟨(R u43 (R u27 Z509 27) 43),Z1863,Z3596,(R u43 (R u27 Z509 27) 43)⟩,⟨Z785,(R u37 Z2278 37),(R (R Z3955 u51 51) u115 115),Z785⟩,⟨(R Z1098 u30 30),(R (R Z2591 u113 113) u122 122),(R Z1098 u30 30),(R Z1098 u30 30)⟩⟩,⟨⟨Z293,(R u63 (R u27 Z1560 27) 63),(R u124 Z3309 124),Z293⟩,⟨Z598,(R u101 Z1937 101),Z3708,Z598⟩,⟨(R u65 Z849 65),Z2348,(R (R Z4074 u51 51) u115 115),(R u65 Z849 65)⟩,⟨(R u71 Z1163 71),(R u101 Z2736 101),(R u71 Z1163 71),(R u71 Z1163 71)⟩⟩,⟨⟨(R u1 Z389 1),(R (R (R Z1628 u28 28) u30 30) u64 64),Z3385,(R u1 Z389 1)⟩,⟨Z702,Z2126,Z3776,Z702⟩,⟨Z903,Z2378,Z903,Z903⟩,⟨(R u56 Z1202 56),Z2798,(R u56 Z1202 56),(R u56 Z1202 56)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R u124 Z1440 124),(R u124 (R u123 Z3084 123) 124),(R u1 Z39 1)⟩,⟨Z477,Z1758,Z3563,Z477⟩,⟨Z768,(R u43 Z2232 43),Z3877,Z768⟩,⟨Z1022,Z2487,Z1022,Z1022⟩⟩,⟨⟨Z181,Z1541,(R (R (R Z3184 u30 30) u58 58) u64 64),Z181⟩,⟨Z547,(R Z1869 u99 99),Z3616,Z547⟩,⟨Z796,Z2329,Z3978,Z796⟩,⟨Z1124,(R u56 Z2659 56),Z1124,Z1124⟩⟩,⟨⟨(R u71 Z330 71),(R u27 Z1565 27),Z3321,(R u71 Z330 71)⟩,⟨Z631,Z2011,Z3715,Z631⟩,⟨(R u26 Z866 26),Z2361,Z4112,(R u26 Z866 26)⟩,⟨(R u71 Z1175 71),(R u56 Z2755 56),(R u71 Z1175 71),(R u71 Z1175 71)⟩⟩,⟨⟨(R u65 Z424 65),Z1652,Z3434,(R u65 Z424 65)⟩,⟨(R u7 Z714 7),(R Z2141 u58 58),Z3801,(R u7 Z714 7)⟩,⟨(R u27 Z919 27),Z2382,(R u27 Z919 27),(R u27 Z919 27)⟩,⟨Z1219,(R u63 (R u56 Z2815 56) 63),Z1219,Z1219⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z1494 u89 89),(R u63 (R u57 Z3106 57) 63),(R u65 Z64 65)⟩,⟨(R Z489 u90 90),(R Z1762 u97 97),Z3569,(R Z489 u90 90)⟩,⟨Z773,Z2241,Z3881,Z773⟩,⟨(R Z1049 u5 5),Z2541,(R Z1049 u5 5),(R Z1049 u5 5)⟩⟩,⟨⟨Z187,(R Z1551 u90 90),(R (R Z3209 u122 122) u125 125),Z187⟩,⟨(R Z572 u28 28),(R u101 Z1892 101),Z3645,(R Z572 u28 28)⟩,⟨Z801,Z2339,Z3997,Z801⟩,⟨Z1128,(R u124 Z2687 124),Z1128,Z1128⟩⟩,⟨⟨(R u7 Z341 7),(R u63 (R u27 Z1571 27) 63),Z3327,(R u7 Z341 7)⟩,⟨(R Z678 u30 30),(R u56 Z2031 56),Z3746,(R Z678 u30 30)⟩,⟨(R u26 Z878 26),Z2368,(R (R Z4148 u51 51) u115 115),(R u26 Z878 26)⟩,⟨(R u56 Z1189 56),(R u56 Z2767 56),(R u56 Z1189 56),(R u56 Z1189 56)⟩⟩,⟨⟨(R u26 Z450 26),Z1657,Z3449,(R u26 Z450 26)⟩,⟨(R u7 Z725 7),(R (R Z2167 u105 105) u122 122),Z3828,(R u7 Z725 7)⟩,⟨(R (R (R Z969 u67 67) u91 91) u115 115),(R u63 Z2392 63),(R (R (R Z969 u67 67) u91 91) u115 115),(R (R (R Z969 u67 67) u91 91) u115 115)⟩,⟨(R Z1231 u120 120),(R u56 Z2866 56),(R Z1231 u120 120),(R Z1231 u120 120)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z1498 u89 89) u125 125),(R u63 (R u57 Z3116 57) 63),(R u65 Z71 65)⟩,⟨Z493,Z1822,Z3575,Z493⟩,⟨Z777,(R u124 Z2265 124),Z3886,Z777⟩,⟨Z1060,(R Z2565 u58 58),Z1060,Z1060⟩⟩,⟨⟨Z261,Z1556,(R (R u63 (R Z3236 u59 59) 63) u64 64),Z261⟩,⟨Z594,(R u37 Z1913 37),Z3665,Z594⟩,⟨(R u1 Z814 1),Z2343,(R (R Z4060 u51 51) u115 115),(R u1 Z814 1)⟩,⟨(R u7 Z1146 7),(R u37 Z2703 37),(R u7 Z1146 7),(R u7 Z1146 7)⟩⟩,⟨⟨(R u71 Z367 71),(R (R Z1604 u91 91) u127 127),Z3339,(R u71 Z367 71)⟩,⟨Z687,(R u57 (R u43 Z2067 43) 57),Z3760,Z687⟩,⟨Z891,Z2373,(R (R Z4160 u51 51) u115 115),Z891⟩,⟨(R u56 Z1197 56),Z2786,(R u56 Z1197 56),(R u56 Z1197 56)⟩⟩,⟨⟨(R u26 Z456 26),Z1726,Z3503,(R u26 Z456 26)⟩,⟨(R u71 Z745 71),(R (R u43 Z2194 43) u59 59),Z3854,(R u71 Z745 71)⟩,⟨(R Z992 u28 28),Z2439,(R Z992 u28 28),(R Z992 u28 28)⟩,⟨(R (R (R u26 (R Z1312 u25 25) 26) u28 28) u58 58),(R (R u56 Z2881 56) u64 64),(R (R (R u26 (R Z1312 u25 25) 26) u28 28) u58 58),(R (R (R u26 (R Z1312 u25 25) 26) u28 28) u58 58)⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p1141834 ok1141834)
