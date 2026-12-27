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
private def s2478545 : Store4 := (node (node (node (node (node (node (lf 9518817198302440767492) (lf 3359079) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 123708011454623) (lf 55530236715013) (lf 7449894983)) (node (node (lf 112711552966797) (lf 16912449543) (lf 112711552966797) (lf 112711552966797)) (lf 26940786647049) (lf 15906513101) (lf 69826438324271)) (node (node (lf 86321931657349) (lf 116560715481146) (lf 86321931657349) (lf 86321931657349)) (lf 12819243183) (lf 1540282755110715414) (lf 17248821441)) (node (lf 51129505521677) (lf 139100906021037) (lf 121510330736797) (lf 3522869))) (node (node (node (lf 2483200005) (lf 3391859) (lf 2483200005) (lf 2483200005)) (lf 2886000675) (lf 8412634141899923931268) (lf 7047258153)) (node (node (lf 927837191354318982) (lf 125354526933016) (lf 927837191354318982) (lf 927837191354318982)) (lf 1400875) (lf 1958095) (lf 1007715)) (node (node (lf 253975) (lf 13423370312) (lf 253975) (lf 253975)) (lf 35737416605713) (lf 119311307448473) (lf 3547567)) (node (lf 8117414157133615939724) (lf 4362592287) (lf 123710025195679) (lf 3473729))) (node (node (node (lf 1122439) (lf 3383707) (lf 1122439) (lf 1122439)) (lf 3020201989) (lf 128107132035269) (lf 130857723322538)) (node (node (lf 14026940553) (lf 10470015004) (lf 14026940553) (lf 14026940553)) (lf 1417261) (lf 6107603027) (lf 8389615723)) (node (node (lf 88520954912905) (lf 123158724870216) (lf 88520954912905) (lf 88520954912905)) (lf 864788446912544912) (lf 53332555817045) (lf 3424537)) (node (lf 12819112095) (lf 1581121) (lf 141302345474257) (lf 3391821))) (node (node (node (lf 110511187370117) (lf 12885426183) (lf 110511187370117) (lf 110511187370117)) (lf 1026915284316102788) (lf 1794255) (lf 139104127639781)) (node (node (lf 46730922074131) (lf 11543273516) (lf 46730922074131) (lf 46730922074131)) (lf 8707709976289488486540) (lf 121510330671253) (lf 139104127525053)) (node (node (lf 50031738724379) (lf 138552693194836) (lf 50031738724379) (lf 50031738724379)) (lf 105565532782744) (lf 105180088500219139439820828) (lf 3506473)) (node (lf 35736342732825) (lf 9445602264933595545760) (lf 59930162274341) (lf 3244383)))) (node (node (node (node (lf 1597573) (lf 3506535) (lf 1597573) (lf 1597573)) (lf 106113677893777) (lf 97926090784102505085681668) (lf 1612349146718289990)) (node (node (lf 385031) (lf 85772107743256) (lf 385031) (lf 385031)) (lf 10920940892388331913224) (lf 13758931085) (lf 7449976913)) (node (node (lf 702645114753925252) (lf 12483280954) (lf 702645114753925252) (lf 702645114753925252)) (lf 16040452263) (lf 5973385241) (lf 3227907)) (node (lf 88521223397525) (lf 139101174472861) (lf 8265136760400524181660) (lf 3473719))) (node (node (node (lf 13221568645) (lf 3252619) (lf 13221568645) (lf 13221568645)) (lf 11476983971) (lf 598087) (lf 15638241449)) (node (node (lf 2214731785) (lf 94568469331996) (lf 2214731785) (lf 2214731785)) (lf 10994736874783114616866) (lf 6510223437) (lf 2105577)) (node (node (lf 86871553228934) (lf 14228676692) (lf 86871553228934) (lf 86871553228934)) (lf 4362477609) (lf 15101272217) (lf 3178765)) (node (lf 2214846491) (lf 4228341807) (lf 53332690051105) (lf 3178821))) (node (node (node (lf 1122313) (lf 3506559) (lf 1122313) (lf 1122313)) (lf 88255274378863047984037892) (lf 8560262142083443769540) (lf 7315742765)) (node (node (lf 7674638256168252833928) (lf 11274838056) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 97318390292645) (lf 1744981) (lf 8523833435)) (node (node (lf 119307280490633) (lf 14227767375) (lf 119307280490633) (lf 119307280490633)) (lf 20669825044) (lf 51133398294557) (lf 3162395)) (node (lf 12819095703) (lf 1441187619047604256) (lf 8302034753247350751392) (lf 3424597))) (node (node (node (lf 110512261243017) (lf 1597575) (lf 110512261243017) (lf 110512261243017)) (lf 3154452519) (lf 1925339) (lf 139104127590573)) (node (node (lf 1946361877) (lf 13892943916) (lf 1946361877) (lf 1946361877)) (lf 3288719403) (lf 118761551593620) (lf 1153060608667254972)) (node (node (lf 102814874558611) (lf 15033417824) (lf 102814874558611) (lf 102814874558611)) (lf 11585104751532957843482) (lf 139103322218715) (lf 3260715)) (node (lf 53330676293661) (lf 1597507) (lf 13134568226422339960868) (lf 3408225)))) (node (node (node (node (lf 1597587) (lf 3375473) (lf 1597587) (lf 1597587)) (lf 123708011454617) (lf 125908377215173) (lf 1908841)) (node (node (lf 1302673) (lf 105563317338136) (lf 1302673) (lf 1302673)) (lf 128105521160357) (lf 1695823) (lf 7315726385)) (node (node (lf 954848893111279748) (lf 12885549120) (lf 954848893111279748) (lf 954848893111279748)) (lf 26941189365801) (lf 53332287332425) (lf 3326211)) (node (lf 103914386186389) (lf 1135012671898730652) (lf 69825498701915) (lf 3391803))) (node (node (node (lf 13221666949) (lf 3375485) (lf 13221666949) (lf 13221666949)) (lf 55528088969251) (lf 40136939708425) (lf 1925227)) (node (node (lf 5436088337) (lf 13087506460) (lf 5436088337) (lf 5436088337)) (lf 102815948431523) (lf 53331750363153) (lf 1908921)) (node (node (lf 18143619768329) (lf 15302418532) (lf 18143619768329) (lf 18143619768329)) (lf 97318524526761) (lf 8255152219) (lf 3260687)) (node (lf 2080595991) (lf 69823216705567) (lf 12986944728738600517712) (lf 3457353))) (node (node (node (lf 22541666230281) (lf 10469212167) (lf 22541666230281) (lf 22541666230281)) (lf 95119098552453) (lf 8560262142083443769480) (lf 8389501029)) (node (node (lf 1812127763) (lf 13892911144) (lf 1812127763) (lf 1812127763)) (lf 130303739125925) (lf 51132995510293) (lf 1711436586065690716)) (node (node (lf 7969714099905612644488) (lf 15301640271) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 20804255782) (lf 53332555767837) (lf 3490077)) (node (lf 1318945) (lf 141300197744825) (lf 9445746396616225063072) (lf 3359063))) (node (node (node (lf 24740957921293) (lf 1105999) (lf 24740957921293) (lf 24740957921293)) (lf 96218610196643) (lf 7315529805) (lf 1135037413930401964)) (node (node (lf 5704458261) (lf 138550008840236) (lf 5704458261) (lf 5704458261)) (lf 3154468903) (lf 6376022087) (lf 1720444884832075870)) (node (lf 120409073868947) (lf 104466222637210) (lf 139103053766813) (lf 3522861)) (node (lf 53330676293649) (lf 811075) (lf 130307497435301) (lf 3514795)))) (node (node (node (node (lf 1409359877) (lf 3482023) (lf 1409359877) (lf 1409359877)) (lf 8265006124671624741008) (lf 125907840311429) (lf 860233)) (node (node (lf 1433735) (lf 10201194520) (lf 1433735) (lf 1433735)) (lf 8560081976655523119240) (lf 909391) (lf 13577299093589848621104)) (node (node (lf 2080579607) (lf 125357211287616) (lf 2080579607) (lf 2080579607)) (lf 3288719401) (lf 123709622493385) (lf 3457285)) (node (lf 103914654638229) (lf 35738356244527) (lf 8523604059) (lf 3350935))) (node (node (node (lf 73735) (lf 3473789) (lf 73735) (lf 73735)) (lf 55528357437477) (lf 99135754491495030974873608) (lf 7449960547)) (node (node (lf 11879456909) (lf 116558702215196) (lf 11879456909) (lf 11879456909)) (lf 129205167055019) (lf 123709085524113) (lf 17248755897)) (node (node (lf 10330573015638421454856) (lf 1597566) (lf 10330573015638421454856) (lf 10330573015638421454856)) (lf 97318390276241) (lf 14832853147) (lf 3178773)) (node (lf 6375596055) (lf 106115691405487) (lf 12986944728738332016672) (lf 3244363))) (node (node (node (lf 79790579942186610048679940) (lf 11543085063) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 774711505958748292) (lf 1695949) (lf 8389500973)) (node (node (lf 10403111059) (lf 138549740404776) (lf 10403111059) (lf 10403111059)) (lf 130304812884133) (lf 12544200348022960848916) (lf 1711436586065690716)) (node (node (lf 7969822190145161560200) (lf 1032271) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 106115288604825) (lf 68725718556749) (lf 3375401)) (node (lf 35736342749209) (lf 141300197695665) (lf 876643) (lf 3490135))) (node (node (node (lf 9887797112474236461060) (lf 15033171975) (lf 9887797112474236461060) (lf 9887797112474236461060)) (lf 1384489) (lf 7315496973) (lf 1040495)) (node (node (lf 83418980732527781374738436) (lf 13087752250) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 7449468967) (lf 1540282755513466950) (lf 14093884496544365527102)) (node (lf 1286173) (lf 106115557187757) (lf 139103322218701) (lf 3391797)) (node (lf 88521357631641) (lf 46734412161093) (lf 129757741613220) (lf 3424613))))) (node (node (node (node (node (lf 1106053) (lf 3408231) (lf 1106053) (lf 1106053)) (lf 88521223381137) (lf 55531042086981) (lf 7449894951)) (node (node (lf 918820095555379332) (lf 16912539772) (lf 918820095555379332) (lf 918820095555379332)) (lf 10920940892388331929636) (lf 14027432077) (lf 8523735087)) (node (node (lf 117108525703317) (lf 123157785346106) (lf 117108525703317) (lf 117108525703317)) (lf 11745452199) (lf 1777753) (lf 141304157438144)) (node (lf 10478164982626875818004) (lf 139100906021021) (lf 139103053717661) (lf 3359031))) (node (node (node (lf 78582687194285503361908741) (lf 3424627) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (lf 6644097059) (lf 8412670170696942895236) (lf 57731139051561)) (node (node (lf 1187857) (lf 138548666662936) (lf 1187857) (lf 1187857)) (lf 32438747504683) (lf 1712209) (lf 1007699)) (node (node (lf 87421443301523) (lf 1695811) (lf 87421443301523) (lf 87421443301523)) (lf 4362477613) (lf 14564368537) (lf 3383707)) (node (lf 8117414155484147122316) (lf 8523358271) (lf 122610177917086) (lf 3506497))) (node (node (node (lf 1237127) (lf 3408255) (lf 1237127) (lf 1237127)) (lf 6778363941) (lf 114912455598217) (lf 1941613)) (node (node (lf 11879587985) (lf 94569274638376) (lf 11879587985) (lf 11879587985)) (lf 11068262641749675245580) (lf 5704933395) (lf 8389615707)) (node (node (lf 101715631349909) (lf 125357748158536) (lf 101715631349909) (lf 101715631349909)) (lf 20669825044) (lf 68725987057755) (lf 3473689)) (node (lf 10671579287) (lf 35738356162593) (lf 141302345474209) (lf 3342673))) (node (node (node (lf 92919001391241) (lf 12886007872) (lf 92919001391241) (lf 92919001391241)) (lf 1368103) (lf 1925327) (lf 130307900350637)) (node (node (lf 1946329107) (lf 13087637548) (lf 1946329107) (lf 1946329107)) (lf 8707709974640019669132) (lf 120960776315076) (lf 140754468831452)) (node (node (lf 10404368998033204142098) (lf 14228111444) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 1414197357364863018) (lf 105181121531399715726917660) (lf 3522857)) (node (lf 53328528777241) (lf 9445602264933595480224) (lf 13134568226422340206660) (lf 3318163)))) (node (node (node (node (lf 1204359) (lf 3539303) (lf 1204359) (lf 1204359)) (lf 123708011454621) (lf 97926681079912863791333380) (lf 1612349146718289958)) (node (node (lf 385055) (lf 92369177608216) (lf 385055) (lf 385055)) (lf 101716168335497) (lf 15906611405) (lf 7449976881)) (node (node (lf 954848893111279762) (lf 12885450816) (lf 954848893111279762) (lf 954848893111279762)) (lf 16040583343) (lf 6510288969) (lf 3252619)) (node (lf 88521223397517) (lf 139100905906333) (lf 9298167940976811278492) (lf 3506487))) (node (node (node (lf 10000375941) (lf 3449251) (lf 10000375941) (lf 10000375941)) (lf 93469629776035) (lf 113263053914246) (lf 128108474212521)) (node (node (lf 3288473609) (lf 102265050841116) (lf 3288473609) (lf 3288473609)) (lf 10994736881380318601250) (lf 53331750395921) (lf 2105561)) (node (node (lf 1253401) (lf 15033172035) (lf 1253401) (lf 1253401)) (lf 3288670225) (lf 14564270233) (lf 3162383)) (node (lf 2214846487) (lf 4228341791) (lf 53332690018385) (lf 3375433))) (node (node (node (lf 22541666164741) (lf 3539327) (lf 22541666164741) (lf 22541666164741)) (lf 95119098552483) (lf 7969930299079227113608) (lf 68726792478821)) (node (node (lf 1204243) (lf 13087604776) (lf 1204243) (lf 1204243)) (lf 103915728511147) (lf 51132995624981) (lf 8523833403)) (node (node (lf 119307817394313) (lf 14228774996) (lf 119307817394313) (lf 119307817394313)) (lf 20669825044) (lf 68725718605853) (lf 3277083)) (node (lf 14966579351) (lf 1441187619047604256) (lf 9445746397716005191840) (lf 3473749))) (node (node (node (lf 6198790635083801870468) (lf 13422362631) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 335911) (lf 1053962173398220994) (lf 130307497500845)) (node (node (lf 46731190542357) (lf 116559775957036) (lf 46731190542357) (lf 46731190542357)) (lf 3288719399) (lf 120960574849172) (lf 139104060407996)) (node (node (lf 120409073885339) (lf 138553766936676) (lf 120409073885339) (lf 120409073885339)) (lf 105015911211163) (lf 123709890977949) (lf 3309867)) (node (lf 35736342700049) (lf 565315) (lf 130307766132933) (lf 3440993)))) (node (node (node (node (lf 1597603) (lf 3408241) (lf 1597603) (lf 1597603)) (lf 123708011454609) (lf 117111478853765) (lf 860261)) (node (node (lf 1433745) (lf 10201096216) (lf 1433745) (lf 1433745)) (lf 128104984289417) (lf 663631) (lf 7315529777)) (node (node (lf 1237015) (lf 13893107776) (lf 1237015) (lf 1237015)) (lf 35737416622125) (lf 53332287332377) (lf 3350935)) (node (lf 121506572230805) (lf 1135012671898615964) (lf 8523620447) (lf 3440955))) (node (node (node (lf 13221798021) (lf 3391869) (lf 13221798021) (lf 13221798021)) (lf 3020202019) (lf 44535120437257) (lf 7449976939)) (node (node (lf 5436219409) (lf 109961632350236) (lf 5436219409) (lf 5436219409)) (lf 129204227498147) (lf 5436416017) (lf 1777849)) (node (node (lf 10330320810210796666888) (lf 16912449603) (lf 10330320810210796666888) (lf 10330320810210796666888)) (lf 106114751783085) (lf 6241869851) (lf 3293455)) (node (lf 4228112411) (lf 8523341871) (lf 106389051217826615441096736) (lf 3490121))) (node (node (node (lf 40133852274697) (lf 10470088732) (lf 40133852274697) (lf 40133852274697)) (lf 125905692598437) (lf 8560262142083443753096) (lf 7315693645)) (node (node (lf 10109185061857406386195) (lf 116559507521576) (lf 10109185061857406386195) (lf 10109185061857406386195)) (lf 130303739125901) (lf 12544200349672429731908) (lf 208915598884972)) (node (node (lf 7969822190145161576596) (lf 15302516836) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 20804255766) (lf 68725987057741) (lf 3178785)) (node (lf 18144022470681) (lf 141300197744817) (lf 827491) (lf 3408215))) (node (node (node (lf 42334217707533) (lf 1695879) (lf 42334217707533) (lf 42334217707533)) (lf 92370185240710) (lf 6241755205) (lf 1957999)) (node (node (lf 1946329093) (lf 11543756844) (lf 1946329093) (lf 1946329093)) (lf 4228243499) (lf 6376022039) (lf 1720444884832075838)) (node (lf 981871590655615122) (lf 855787295844155546) (lf 123709890928845) (lf 3178801)) (node (lf 87045020344130017658339344) (lf 1614019) (lf 129757943210180) (lf 3539297)))) (node (node (node (node (lf 2483101701) (lf 3506545) (lf 2483101701) (lf 2483101701)) (lf 1335331) (lf 125908377182341) (lf 860201)) (node (node (lf 1433759) (lf 13892780056) (lf 1433759) (lf 1433759)) (lf 8560118005452542083208) (lf 1712335) (lf 1657385143260282928)) (node (node (lf 204823) (lf 138551351017536) (lf 204823) (lf 204823)) (lf 4362477615) (lf 15101272277) (lf 3482023)) (node (lf 121506840682637) (lf 35738356244511) (lf 6376087583) (lf 3375425))) (node (node (node (lf 188423) (lf 3506557) (lf 188423) (lf 188423)) (lf 2751766533) (lf 99135754527523827993837576) (lf 7449960491)) (node (node (lf 14026940557) (lf 123155772080156) (lf 14026940557) (lf 14026940557)) (lf 129205167022243) (lf 941365585509941392) (lf 15638143161)) (node (node (lf 10330573015638421438472) (lf 13422420040) (lf 10330573015638421438472) (lf 10330573015638421438472)) (lf 106114751766673) (lf 14967070875) (lf 3326229)) (node (lf 6375858207) (lf 106115691405471) (lf 12986944727638820388896) (lf 3260747))) (node (node (node (lf 79791760533807327459983364) (lf 11543830572) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 1026915284316102818) (lf 1679555) (lf 68726792429645)) (node (node (lf 84672462880915) (lf 11275321384) (lf 84672462880915) (lf 84672462880915)) (lf 130303739076749) (lf 12544200349672429617172) (lf 208915598770268)) (node (node (lf 1269787) (lf 1695870) (lf 1269787) (lf 1269787)) (lf 12953526441) (lf 51132995575837) (lf 3408169)) (node (lf 53328528793625) (lf 141300197695649) (lf 811043) (lf 3539287))) (node (node (node (lf 95117487743109) (lf 15033491552) (lf 95117487743109) (lf 95117487743109)) (lf 26940786663461) (lf 100344827939109294114897932) (lf 909359)) (node (node (lf 86321931657363) (lf 109963645616186) (lf 86321931657363) (lf 86321931657363)) (lf 7449600047) (lf 1540282755513466902) (lf 17249050849)) (node (lf 51129505521691) (lf 106115557187741) (lf 123709890863261) (lf 3424565)) (node (lf 106113677910173) (lf 55530505183301) (lf 1062977070777794724) (lf 3457381))))) (node (node (node (node (node (lf 1204357) (lf 3424615) (lf 1204357) (lf 1204357)) (lf 106113677893785) (lf 55530505150469) (lf 6644359207)) (node (node (lf 918828891648401540) (lf 1032199) (lf 918828891648401540) (lf 918828891648401540)) (lf 10920940888539839889416) (lf 14832738501) (lf 16040935630)) (node (node (lf 117108257235077) (lf 125356808634426) (lf 117108257235077) (lf 117108257235077)) (lf 12819226795) (lf 6510288981) (lf 3162371)) (node (lf 10478164982626875817996) (lf 106115557073053) (lf 139103053652125) (lf 3408183))) (node (node (node (lf 10000343173) (lf 3473779) (lf 10000343173) (lf 10000343173)) (lf 11208532131) (lf 8412670172895966150788) (lf 7047028777)) (node (node (lf 1140957193) (lf 10201579544) (lf 1140957193) (lf 1140957193)) (lf 32438613270563) (lf 53331750395977) (lf 811091)) (node (node (lf 83573018345606) (lf 1695939) (lf 83573018345606) (lf 83573018345606)) (lf 3288702993) (lf 15101272265) (lf 3178761)) (node (lf 8117414157133615890572) (lf 69823350956079) (lf 1843297) (lf 3522881))) (node (node (node (lf 1368199) (lf 3441023) (lf 1368199) (lf 1368199)) (lf 55528357404677) (lf 119310502109321) (lf 7315742821)) (node (node (lf 14027071633) (lf 102265856147496) (lf 14027071633) (lf 14027071633)) (lf 11068532859376786292772) (lf 745555) (lf 8389615675)) (node (node (lf 119307817394325) (lf 138551887888456) (lf 119307817394325) (lf 119307817394325)) (lf 2523172) (lf 53332555816989) (lf 3490073)) (node (lf 12819095707) (lf 175926223028272) (lf 141302345375905) (lf 3375445))) (node (node (node (lf 110511187435657) (lf 1597447) (lf 110511187435657) (lf 110511187435657)) (lf 2751782947) (lf 1794243) (lf 139104127639725)) (node (node (lf 5704425491) (lf 109962706092076) (lf 5704425491) (lf 5704425491)) (lf 8707709976289488437388) (lf 990910679573102740) (lf 140754468831420)) (node (node (lf 10404369013426501148690) (lf 125359358771296) (lf 10404369013426501148690) (lf 10404369013426501148690)) (lf 1414197357364863002) (lf 105181121517887267174711324) (lf 3195179)) (node (lf 35736342732817) (lf 9445602264933327044768) (lf 13134568226422340206628) (lf 3342687)))) (node (node (node (node (lf 1335431) (lf 3441003) (lf 1335431) (lf 1335431)) (lf 106113677861009) (lf 117111747322053) (lf 1612345847780524070)) (node (node (lf 9961593105864873607174) (lf 94568200896536) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 128104447402121) (lf 14832738445) (lf 7449944113)) (node (node (lf 954846693886673028) (lf 13087801408) (lf 954846693886673028) (lf 954846693886673028)) (lf 8781505959783715651750) (lf 6510288921) (lf 3285391)) (node (lf 121506840682651) (lf 864795044787617948) (lf 1826911) (lf 3522871))) (node (node (node (lf 13221601413) (lf 3187075) (lf 13221601413) (lf 13221601413)) (lf 1351717) (lf 1646665) (lf 15638012073)) (node (node (lf 5435957257) (lf 105563585773596) (lf 5435957257) (lf 5435957257)) (lf 96218878664867) (lf 5436448785) (lf 2105529)) (node (node (lf 18143619768341) (lf 15033983072) (lf 18143619768341) (lf 18143619768341)) (lf 4362477585) (lf 1794139) (lf 3211535)) (node (lf 4228128799) (lf 8523341883) (lf 53332689952801) (lf 3408201))) (node (node (node (lf 40133852209157) (lf 10200743943) (lf 40133852209157) (lf 40133852209157)) (lf 125905424130211) (lf 8560226109437932765320) (lf 59930565189677)) (node (node (lf 1543675923) (lf 109962437656616) (lf 1543675923) (lf 1543675923)) (lf 97318390292621) (lf 46734814781461) (lf 8255266875)) (node (node (lf 119309428072601) (lf 15033172047) (lf 119309428072601) (lf 119309428072601)) (lf 20669825044) (lf 53332555767885) (lf 3326235)) (node (lf 14966841503) (lf 175926222913568) (lf 9445746397716005126304) (lf 3490133))) (node (node (node (lf 7379382255801213173892) (lf 13422878792) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 319523) (lf 1679437) (lf 139104127393965)) (node (node (lf 1677893637) (lf 123156845821996) (lf 1677893637) (lf 1677893637)) (lf 4228259887) (lf 990910679573102740) (lf 69827243663423)) (node (node (lf 102815008776339) (lf 15301853284) (lf 102815008776339) (lf 102815008776339)) (lf 855787295844155546) (lf 139103053766869) (lf 3440941)) (node (lf 53328528744465) (lf 581699) (lf 130307766132901) (lf 3473761)))) (node (node (node (node (lf 873787397950718084) (lf 3441009) (lf 873787397950718084) (lf 873787397950718084)) (lf 8264866511433774596240) (lf 125907571875973) (lf 7047258185)) (node (node (lf 1695889) (lf 13087473688) (lf 1695889) (lf 1695889)) (lf 6789194545579406164104) (lf 647239) (lf 1657385143260479568)) (node (node (lf 1677910035) (lf 116561118134336) (lf 1677910035) (lf 1677910035)) (lf 3288719405) (lf 48933972287513) (lf 3416479)) (node (lf 121506572230797) (lf 1564735) (lf 6510338079) (lf 3522875))) (node (node (node (lf 7231862348606289805445) (lf 3416479) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 6778298403) (lf 57729796874249) (lf 8255283307)) (node (node (lf 9731940489) (lf 10469629980) (lf 9731940489) (lf 9731940489)) (lf 129205167038635) (lf 6510223377) (lf 17248887001)) (node (node (lf 10330573015638421454868) (lf 16913031292) (lf 10330573015638421454868) (lf 10330573015638421454868)) (lf 106114751783081) (lf 6376087579) (lf 3326223)) (node (lf 6375596059) (lf 8523341855) (lf 12986944728738600517664) (lf 3539273))) (node (node (node (lf 40134926016521) (lf 11274616839) (lf 40134926016521) (lf 40134926016521)) (lf 125905424130181) (lf 876635) (lf 7315693613)) (node (node (lf 10134659219) (lf 123156577386536) (lf 10134659219) (lf 10134659219)) (lf 130304007577765) (lf 12544200349672429731860) (lf 208915598884956)) (node (node (lf 7969822186296669536392) (lf 16912449615) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 20804059158) (lf 53332555702301) (lf 3178789)) (node (lf 35736342749213) (lf 141300197744801) (lf 7181475939) (lf 3424599))) (node (node (node (lf 24740957888517) (lf 14227767303) (lf 24740957888517) (lf 24740957888517)) (lf 95668787273862) (lf 7315497029) (lf 909419)) (node (node (lf 5704491029) (lf 105565599039546) (lf 5704491029) (lf 5704491029)) (lf 7449468971) (lf 5570617367) (lf 1720444884831944766)) (node (lf 981886983952629915) (lf 103366643761306) (lf 139103322218709) (lf 3211569)) (node (lf 87046200935750735069642768) (lf 1630403) (lf 129757943210148) (lf 3375461)))) (node (node (node (node (lf 4630585349) (lf 3539313) (lf 4630585349) (lf 4630585349)) (lf 2617548835) (lf 8412670172896167502018) (lf 7047028777)) (node (node (lf 1695903) (lf 116558433779736) (lf 1695903) (lf 1695903)) (lf 8560118009301034123400) (lf 1695943) (lf 1657385142991847472)) (node (node (lf 2080563219) (lf 12885934144) (lf 2080563219) (lf 2080563219)) (lf 35737416605737) (lf 123709622493337) (lf 3514795)) (node (lf 6936696433977169445004) (lf 69823350956091) (lf 8523603999) (lf 3408193))) (node (node (node (lf 319495) (lf 3539325) (lf 319495) (lf 319495)) (lf 6778331173) (lf 99135754527527676485877768) (lf 109412288176133265261609002)) (node (node (lf 10805715081) (lf 125354795368476) (lf 10805715081) (lf 10805715081)) (lf 1053937981860438178) (lf 1008921229322190992) (lf 140753059381432)) (node (node (lf 88520954929289) (lf 13893173320) (lf 88520954929289) (lf 88520954929289)) (lf 106114751733905) (lf 122060556427418) (lf 3375385)) (node (lf 10805829787) (lf 105565935485086) (lf 123710025212065) (lf 3293515))) (node (node (node (lf 79791760605864921497911300) (lf 12482723847) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 1026913085091496068) (lf 1794253) (lf 68726792429613)) (node (node (lf 1220629) (lf 102266124582956) (lf 1220629) (lf 1220629)) (lf 6936768500368374268044) (lf 121510599237829) (lf 141304224653533)) (node (node (lf 32437673631771) (lf 123159530176596) (lf 32437673631771) (lf 32437673631771)) (lf 12953526425) (lf 68725718556701) (lf 3424553)) (node (lf 53330676293663) (lf 7121298999747529801888) (lf 1876069) (lf 3277149))) (node (node (node (lf 95118293082253) (lf 15301640199) (lf 95118293082253) (lf 95118293082253)) (lf 22542605918217) (lf 14027432133) (lf 8523735087)) (node (node (lf 117108257235091) (lf 12482895930) (lf 117108257235091) (lf 117108257235091)) (lf 11879702699) (lf 1540279456575832086) (lf 17249050817)) (node (lf 51129237069845) (lf 139101174472891) (lf 139103322218653) (lf 3473717)) (node (lf 106113677910169) (lf 55531042054213) (lf 7449944103) (lf 3506533))))) (node (node (node (node (node (lf 1335429) (lf 3457383) (lf 1335429) (lf 1335429)) (lf 123705863938201) (lf 55531042021381) (lf 7449665575)) (node (node (lf 385041) (lf 1106046) (lf 385041) (lf 385041)) (lf 10920940892388331929608) (lf 15906480325) (lf 16040706222)) (node (node (lf 117108525670533) (lf 138550948364346) (lf 117108525670533) (lf 117108525670533)) (lf 12819226791) (lf 5973385289) (lf 3195139)) (node (lf 10478164982626875768844) (lf 139101174472877) (lf 9298167940976811344076) (lf 3424567))) (node (node (node (lf 11074084997) (lf 3539315) (lf 11074084997) (lf 11074084997)) (lf 11476967587) (lf 1630279) (lf 15638241481)) (node (node (lf 3288473613) (lf 92369446043676) (lf 3288473613) (lf 3288473613)) (lf 58827831877675) (lf 5436448841) (lf 203417839222866)) (node (node (lf 86871620378758) (lf 14227767363) (lf 86871620378758) (lf 86871620378758)) (lf 35737416572945) (lf 123709622395033) (lf 3227913)) (node (lf 1302559) (lf 69823350956063) (lf 53332690051153) (lf 3547567))) (node (node (node (lf 1630343) (lf 3473791) (lf 1630343) (lf 1630343)) (lf 6778298373) (lf 128107132035209) (lf 8389501035)) (node (node (lf 14027202705) (lf 105564391079976) (lf 14027202705) (lf 14027202705)) (lf 11068532859376786243596) (lf 679955) (lf 8523833451)) (node (node (lf 101715094446217) (lf 13422805064) (lf 101715094446217) (lf 101715094446217)) (lf 2523156) (lf 68725718605909) (lf 3522841)) (node (lf 14966579355) (lf 175926223028256) (lf 9445746397716005191888) (lf 3391829))) (node (node (node (lf 110512261177481) (lf 1105987) (lf 110512261177481) (lf 110512261177481)) (lf 3154452519) (lf 1925315) (lf 139104127590605)) (node (node (lf 15944596496389) (lf 11543371820) (lf 15944596496389) (lf 15944596496389)) (lf 1433647) (lf 120960776315028) (lf 140754468700348)) (node (node (lf 102815008792731) (lf 138553498501216) (lf 102815008792731) (lf 102815008792731)) (lf 1414197357163397146) (lf 123709890978005) (lf 3244331)) (node (lf 53328528777233) (lf 9445602263833815416992) (lf 13134550210374361710628) (lf 3375457)))) (node (node (node (node (lf 1335443) (lf 3285391) (lf 1335443) (lf 1335443)) (lf 123705863905425) (lf 125907840344261) (lf 1612349146718060582)) (node (node (lf 1187975) (lf 102264782405656) (lf 1187975) (lf 1187975)) (lf 101716168319113) (lf 15906480269) (lf 7449747505)) (node (node (lf 954848892909928580) (lf 109964048269376) (lf 954848892909928580) (lf 954848892909928580)) (lf 1450033) (lf 5973286937) (lf 3293443)) (node (lf 86322065875085) (lf 1135012671898730668) (lf 6510338139) (lf 3359035))) (node (node (node (lf 11074183301) (lf 3219847) (lf 11074183301) (lf 11074183301)) (lf 2751766563) (lf 44535120453701) (lf 128108407095464)) (node (node (lf 3288604689) (lf 10469531676) (lf 3288604689) (lf 3288604689)) (lf 102816082665643) (lf 6510223433) (lf 1908953)) (node (node (lf 13745439023113) (lf 15301640259) (lf 13745439023113) (lf 13745439023113)) (lf 91880723694654925561987088) (lf 6376104027) (lf 3244303)) (node (lf 6375612447) (lf 69823216705583) (lf 53332555735073) (lf 3424585))) (node (node (node (lf 40134925950981) (lf 10201653272) (lf 40134925950981) (lf 40134925950981)) (lf 125905692565667) (lf 8560262138234951729288) (lf 68726792478765)) (node (node (lf 1812111379) (lf 11274936360) (lf 1812111379) (lf 1812111379)) (lf 130304007577771) (lf 51133264076821) (lf 2072701)) (node (node (lf 6789122479188201341064) (lf 15034081376) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 4228177943) (lf 68725987057749) (lf 3473693)) (node (lf 8191210140627843104918) (lf 106115691389105) (lf 9445746397715736690848) (lf 3539285))) (node (node (node (lf 7379454313395251101828) (lf 1695751) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 385063) (lf 6241787981) (lf 1067481769849749676)) (node (node (lf 46730922074117) (lf 125355869110316) (lf 46730922074117) (lf 46730922074117)) (lf 7449485359) (lf 5973270551) (lf 69827243532351)) (node (node (lf 120409073901723) (lf 16912466044) (lf 120409073901723) (lf 120409073901723)) (lf 104466222637226) (lf 121510733455517) (lf 3457325)) (node (lf 53330676293657) (lf 680003) (lf 128108474179749) (lf 3490145)))) (node (node (node (node (lf 1089541) (lf 3457393) (lf 1089541) (lf 1089541)) (lf 8265006124671624773776) (lf 125908377247941) (lf 7047258153)) (node (node (lf 1302663) (lf 109961363914776) (lf 1302663) (lf 1302663)) (lf 8560118009301034123428) (lf 778319) (lf 1657385143260479536)) (node (node (lf 1677910035) (lf 123158187999296) (lf 1677910035) (lf 1677910035)) (lf 35737416622121) (lf 53332287234073) (lf 3449251)) (node (lf 88521223348365) (lf 4362592315) (lf 69825498701855) (lf 3277119))) (node (node (node (lf 1105927) (lf 3441021) (lf 1105927) (lf 1105927)) (lf 3020234789) (lf 99135754527527676485877828) (lf 7315742763)) (node (node (lf 10805715085) (lf 13892812828) (lf 10805715085) (lf 10805715085)) (lf 102816082649251) (lf 101553310987325458780586000) (lf 17248886969)) (node (node (lf 10330573011789929414664) (lf 1032259) (lf 10330573011789929414664) (lf 10330573011789929414664)) (lf 106114751766697) (lf 14967087323) (lf 3358995)) (node (lf 4228112407) (lf 96114251527134608856825886) (lf 12986944728738600452128) (lf 3195211))) (node (node (node (lf 40134926082057) (lf 11275395112) (lf 40134926082057) (lf 40134926082057)) (lf 125905692565637) (lf 12175328519692063703106) (lf 8389501005)) (node (node (lf 10403094675) (lf 125355600674856) (lf 10403094675) (lf 10403094675)) (lf 130304812916909) (lf 12544182333624451366932) (lf 1711436586065690716)) (node (node (lf 7969822190145161576584) (lf 16913129596) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 170428463366166) (lf 68725987057693) (lf 3326245)) (node (lf 53328528793629) (lf 106115288670369) (lf 6778806307) (lf 3473751))) (node (node (node (lf 42334217805837) (lf 14228185172) (lf 42334217805837) (lf 42334217805837)) (lf 95668720124038) (lf 7315628109) (lf 8523735147)) (node (node (lf 5704425477) (lf 12482797626) (lf 5704425477) (lf 5704425477)) (lf 4228243495) (lf 6375923735) (lf 1720444884026638398)) (node (lf 981886983952621714) (lf 104466155389082) (lf 123709890928797) (lf 3375413)) (node (lf 87046201075363972919820304) (lf 1613893) (lf 127558718357668) (lf 3391845)))) (node (node (node (node (lf 1409392645) (lf 3359091) (lf 1409392645) (lf 1409392645)) (lf 2885984291) (lf 7822338331541218279556) (lf 7047258185)) (node (node (lf 1695919) (lf 123155503644696) (lf 1695919) (lf 1695919)) (lf 8560118009301034107016) (lf 1827023) (lf 1657384043480219696)) (node (node (lf 188435) (lf 13422362691) (lf 188435) (lf 188435)) (lf 3288703017) (lf 14564368585) (lf 3522821)) (node (lf 8117414157133615939732) (lf 4362592303) (lf 105785658228184424664121374) (lf 3440961))) (node (node (node (lf 581639) (lf 3359103) (lf 581639) (lf 581639)) (lf 55528088969221) (lf 99135754527527676485861384) (lf 15906726059)) (node (node (lf 11879456905) (lf 138548935098396) (lf 11879456905) (lf 11879456905)) (lf 1053944579064430763) (lf 696403) (lf 8523849851)) (node (node (lf 119307817394327) (lf 116561655005256) (lf 119307817394327) (lf 119307817394327)) (lf 797232803100295312) (lf 1810525) (lf 3408153)) (node (lf 10805829783) (lf 105015844126878) (lf 141302345490641) (lf 3342667))) (node (node (node (lf 92919001325701) (lf 12483354682) (lf 92919001325701) (lf 92919001325701)) (lf 1026915284114751620) (lf 1925325) (lf 59930162339885)) (node (node (lf 1677893651) (lf 105564659515436) (lf 1677893651) (lf 1677893651)) (lf 8707709976289488486564) (lf 121510599237781) (lf 141304224522429)) (node (node (lf 32437539397651) (lf 125358553464916) (lf 32437539397651) (lf 32437539397651)) (lf 12416524441) (lf 68725718491165) (lf 3457321)) (node (lf 18143888220177) (lf 9445602264933595545776) (lf 57731139018789) (lf 3211615))) (node (node (node (lf 95118293049477) (lf 15301927012) (lf 95118293049477) (lf 95118293049477)) (lf 26940786663433) (lf 14832771277) (lf 8523735147)) (node (node (lf 117108525670547) (lf 13893058618) (lf 117108525670547) (lf 117108525670547)) (lf 11879702695) (lf 1540282755513368598) (lf 141304224555201)) (node (lf 51129505521685) (lf 103916399599773) (lf 139103053717709) (lf 3506485)) (node (lf 123705863954585) (lf 46734143692805) (lf 7047012391) (lf 3539301))))))
set_option maxRecDepth 524288 in
private def p2478545 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x2a7426a4b33847a25b2595c62916552cc63698b2f93da1a7a596c11b06a52cae328896c86db059c1b64b298c5217da593c33b066602823b9c32f0ee6023252cc5e30ff729643fd4b258a2e2c4257fc51715fd1d1e32886d28e8320ac3a047218e421d1a396c72d01192c8e1a189cd02752c862148b1f8ba6182258ec39507c92616081852309cd1c8e391811b13092c6e3cf878712f91c6e38d875e963319b457a4b1785fa0afa4cac99505111d76415875c962b1bec4b44b1385120f2c4cac9950eb92c4625785ba8f731ee422b49cb83c20f1a3e3c9cb0f8d2c3e3fb875a961b16a409a4b0b87fa187c2f44b0991e6090c30885d30bcd2c1e2f386a509ad2c0e2888b02960b0ff45174b0387fa136a57fc1e315fd2c0628a8aff80ae04ea57ec3870dfa1ba257dc0f109ad2be620785f295ef0e2410286e9091e06923ddc7dd0e1b115c38687ba95eb020417247458fe21d12579c4150bed2bc64ca87408e2f1dec3be87170e3620dc3fd8aef8db21a842f2420f87020ad417141ff83fe083a576c625095e10f2575c3230cb22b8a574c61115cf174c2f14ae581260cec1df83e495c71b141cb86d315c326941e24adf807600f41aa4add8bca1a843694adb8c2e09ac1414ad984d6187414244ed8aea146c27647d181e20d32130c8410fa1096e12d800704c12b5e06b8ad58a7205ca569c20d067a0d641f247978e62203c3cb4ad18c52095414d4acf8186028239cc00101f21c144168738959b095420d85f6959707441e34ac9845a0d12563c3a3078927264e4878e958b26ac55b483f907e21043bb4ac3932e20c22fec5fd0de52b0608284e8957f0184209844e957b19e42c986f69577174c2f24ab986a60d4408f826f04da1c2a55bc6bf0da52ad64d586d2956720ac41b4ab1874625f2557c0ab01520f2a31cc6330c72178a556c4bf09f52aae21d80ad086d2aa60788346954f1b2c1b14aa58d422a8e2f38aa193260d1254fc205040e245a54ec8370f9320ac3e44217837e085a54bc337152d2a6e1d683528f6f19e434a47518f6e115a38ec71d0ea12a661d6891c952f092c14a4a9585620dd2549c3a3121129161dc8a449523164c37a4a7586e20dd40e08a74951f0cc40504a8d87061b9a0c8c36f03220dda161c35f0c5a287a155c2c3058e18dc1554a8b8afa1b9a544c583082213b2543c583150b0e243734a8393c220c2540c29d044a0a7a506c54f0b752006506880094ff29dc26b4a7b8a4629ea53ec9c709ad29ee081815494f3094c14f4a77938e0d2a53ac305014129ce51383cc94e3011c2154a6f870e1b9a536c6690be929ae3bc83cc94d3190c533c53f0dc52996150864094c7121c24286e294c314a450e4a5f947a113c228840f0979297635f865d0da5296e36286d494ab295451a42178b8a085a52cc8191071295e3c0834894ab1144227840d0979294e108852902ad29462f38a4f8ff61c6c3be834a949b0054525c3f307ea113a524c2dd05be123c0414a47897e1362522c3bb0141290e3fd88190f95290618081c1014128fe38d877c947b126c24e8450947714ac50d476f90321dba51cc335014128de40987f7906a1fda51ac451089e11f42124a338e2e1faa518c6790d7e1bca517c4bf09ad1d3e3b788190e9d1db63bd882b0ed928b6295815693df27bc3e34a2b86ba1af2514c6690dc9289e4c1879c944b148407e8154944710442fb4765905e1d92510c5a10a79287e29586bc8ef31e7438ac7150ef20d0a494c9290029287637d86bc94371bf435e4a19882217ca50bc877129602823fcc82b0ff123e647c885f0029285648c821112c91da63a5880f0ed1284e293821102ad284637889e10fcd283e4cb8758941b21044084a0b875a1bd2504c135140f1e0c420873c940b19ec33a8a03811a115c396882f0f6d162e234858a94030fdc27449ff8a3627f62bb84e693f3146c4fc49fb8b061b9a4fcc57509cd27de4d283cc93eb0e8c4cd83c493e71e8c3f7c7f10fdd27c62da8833906627be41a87e893db268c40949eb93c220424e8c9d1107d201641588048f1b1c843c649e98cd2094c4f3c6290be927962a881e90b69278e3fa89e1908220fa4efc805105621124eec5930b69276e0f083cc93b321143c3c82b0f0d275e42289d590561f524e9c1c50a792746420879a8f031c843c049cf826e27363bc89cb906a1cfa4e4c8411061271e3e6877e938b03f427349c38aba1b5240fc22d053d083e10780a08e4b207c353405d811a0174395882d0e4927060b38370937f14fc368473580fa0b92389c08d0e261cd24dec07d014126ee2ab85b4937308dc1a249b784860d124dac22904ed26ce1fb84d6936308f41a249af8db226b61a389ab931220da3e6c71d0f9926a610785290b9d269e1e389a58f3a268e41a88329343174c11c826b0bca182c4cfc7f5133b2104400499b86a226663cd899790821e0a4cac82b0f3d1c2e000808d0e0e20bc396470980021c2c38449938efa264640c87fa8f4b1c843d2498f906a1f1a4c6c00108ae1c2441487b8931715d437149898e2e1dea4c3c6c50da526163c18352930720d43bc47738e5620b43b9498186fe0dac170497f91f6241448083fd09a5119e233801492fb09ac1a8497b8236143427e497984de19ec3054977895215542dd49758a8a163c2da49738822138a4b8c3230789) (ReplayFast.packedGroup 6 0x2fa618e83c497cf25f4507828292630eb44988a9a91f3004c00888f897cb004c008881697c703ac09d8135009601445f185510b76136c24983eb12612f8e495894d126120be009882e9753099c5d44be180ae2bc2496c3a912592f6e37e86fb122d2eee151870a9753099459d4b478caa2682578c137140e2a6a525c75d102928862fb85f5090e107a49ac935072e237447d831d00ae0f3449ccaf1027524d61e3879b0f3e265c3a081350276012c02b8051123e24ec498c92d167609941a8433f81220cfa496c26706a1070e46788c90e1503660e180d9025124a61bf807d05b9249614c8147052d2486495894d10f21c2a486c31b0c8e280a145c26306aa044c0a8828b02a5238e19b835907b9232e5dd8010916305a41b8489586a621de1a3887393061e12434c48b090e13aa41ac83506e121960b7856714410cce1bc833306760db242dc65111ad05b6091816d01b50db6522836d0141214e36d86d30a96157c36087b88a7314e41ba4841914e08f445e483582e21192417c011104920b601680828eab1c1438487550f72196c124482b92260ad4004891305620ad40088818904f297c52543f5893a0fd200ac87b0029208e44188229043213c410481990c62062412c8771251205e4298816901b21fc4064807910e201a3f8c8570fe11f8e42d87e28fb321b43ec446b90e611aa3ccc0370f310fa643383e88d0b0114342442b893a10aa3d3c8730f4d11ae434846a8027004c2354009801211aa008c01108d500564968014904724d400a4821912a005240cc90d0029205e4588014901b24c400a4807927200523f8c8cb00291f8e47180148fb3248400a47a7924a00523ccc86500291196232801487d30fa400a445b88b600521f9c3f300291c463cc87108eaf1e643ab474d8f321d3239dc7990e75115e3f18456811b1f8c04640018fc600023a8c82f0ea11c1e41787068e3f20b438f4749905a1d22011c7a700451d8e3d387628ee31e9c3b8472f90561cba3d7c82b0f5d1cae41a872a88f720d423d4791906a1e423e0c7f10fb11ece3f887b28e1f206438747bd9032205a3d8c819100d1cde40c87b081a7210406946a7904a1a9a399c8270d4d1cbe41186a68e572084353463d901a18f223dc7c108f5115e3de845681a71cdc069408d8e66023238fc72b01191c66397808c80471c7c011470f8e32008a000c70f00011c46388800094ab0fe45a3442f8a1610ba525ca4b14a91e5e1948796967700ec59d4ae581222b925a2c3f1168928d65258a349343185c4d0405d8072017257bc50917b529c62c28af687eb0fd45384a3b86ba28ea55fc521157d083e332820e842f031410b4a5386ba294a205c3eb0815167e24b859e88130fac204405b8072016a02cc03900b112de24984b6936b126c5d4441f87e6107a037c04100dd01ae020806a80db010403644bb893612ea25ec49b097904a60218128824f010c0934685860626d213ac04504e909de0228276883b0fcc20e442187e61082211c3f30845128625086848d0f128434345a3893e168a215c3f5085509ce0228272824b010c09241418082050256bc19315ad2f3624f849b17992f7e33c8bdd8ba6182a5edc4bf023613ea398c73101192ec62ae8bb097b3098c5ebc11b06a91c1e383800097ab02cc3b94bd38f2220d44214bd18542190c16f4bcf81ba067a5e6c5c9129d2f2e135828497930acc16f4bc7907a2f161b287958f4e1e52520c3650eee1e3e420878e8187030c5204bc389020322392c8410e492f06158836e977f122c24682e0977b002c02180030082043c0a74b35966a1b52559c8ff15652eee15a836e977316742cc8a02899b13342694bb7976e0232217c5b1085e13e20f9c08d03e62ede395882d0ea52ed612985fa9767024c04883be976303d45c24baf893e126c2e74bad84d619e43074bab8d7e1b52407c04902a11e5e18c832b076f0edc3cb808c8e63203c3984ba988fe12f25d3c6430da12e9611e88ee9747122c2c34ba18a720dc25cfc9030b2624225cec07d033910961f9842497370d243af8282973301fc12882e2899b1a9426685e6972f12fc26a477b8d7e1dea5cac48508fe11225c9c3f708912e46121823711ad28e619e8a38971f0dec1f04b8d8daa1a8c2694b8b897e13f25c4c4af0d3d2e1e0248284970b1dec1a34ab390be02823bdc77b15661b525c1c2550be92e0612582b105b92dfe262858f09f12df635f86f48e0b20b4382800096f71b6c414c9ab06951c9e414872696f314ac316806908a52dde30c8429086e13e45bac2610f5528ce2da87d594661f525b9c0e916c52dc619b83de828302f4012814100d92dbe4ce883096db0d1c5b5c9c709a92da6214843c96cf0ff44b64b658aae1b523dfc7bf08ad2d8e1a389cd026526664cc83c696c308f4310828896bf04e457883cc96bb0d8435e4b0f8ba6185c56d8b0f0bc92d6e4e6834696b3190c3754b5786b6286a3c1c8410f060d525aac58309cd2d4e2bb851909c92d46258843c969f0f1c1cb8908969b1fec2f24b4b897e141c1fe84d71486178a5a4c52b0c5a01a42274b478c320ffc5a2860d0c1209b433a898c968b17642ed898c9687153c26a4b4193322cb259fc5250d792cf635184d49677046408a870a967308f41a44b378a9e25a2573c3cd03c2230251fc3fd15cd1d7e51f875e966b)) (q (ReplayFast.packedGroup 6 0xd1266cc4d70f8e04da068c36501a2335e1b183650c6e1d360b1874d0f7d2cfe3138b3e99ab1f043c54cd393d61a72508ca110b6128be2848a2e998b144c2a78cc50da1276e19489da99a314245cb4a0d8a2612d40f68a0c940b1a7c34b84b509522812667c54f097e164c5a184fb025a16d2602c3ad180933364ec8b2c99971ebc41b4cc98a262d0a663c3ad12fa276461243ab87560ea438c4cc5906e1f2426d4cb38f92134a39ac94d19650e6e19d873483530e6c0d483c69987130c39541a983520d9264fc119193d3306352860c997f1ee42eb870898e31d446478c71140532f632788dc997716745014cb9845e1c1a65bc633140532d61d686f2996721e44958a0299630c9c0f583cc995f076c08c81388f7719dc37945618f7615820d8c1b106c932b62ac86570da132ae24984990d2908c62eb823099530c8c4614ca780a604ea652c26109f92ea61a88ba906a5328e03f803485130a2410e8286994318ec1544c9f87560d4a64ec6530c8a17843df87110986038426b4c9b92ae004c0048011104532660f783c6992f0e7464ac3290789324e1958718905f252c4174c91863e0ca446f4c8f876a0ecc39647d1870e1f4411b88dc846308c42f243698d3e0da425a872c991b07a41e34c8b98f613542b1cc810ac53226141801b050d321e01d80390271321624984970b71320e254854d0b61320626a847309ad158e38687dd0ac531fe1f783eb09ad0e660ec839b078d0c5e18b8399078931f60ec81b9026931ee260852f09a9102e38f872d0f521c1c26184d509ae11cc2054c79835a06bc37a41f7976e07da63bc499092e1bc263ac3ef07e21c921b4c69f0d2e12a41b44c738d960ebc638c67d0de5021e0438c7098cb23446324c71918a236c1d688d3181e222a637c8470f621822636c72f108931ae1cb83c70f3631a64f08c6298cf03c46254c658012004c00887f098c70e746124c6190361a725c4c6251711317e3de877c98bb19e43784c5b81ae043262cc5b90d1e1bda62bc6450baa179262ac4c10a821352629c6770c8a1a5a628c9eb0d2d313e33086ea989b289c1a2482f801220ba4e5c39d139530264898c0898970d1c1ce8c4097cb00245f24ba5846e2e92624c03b007204da623c23717c5311633486e2988729cc1a34c41944e0f1a61fc7b10ef930f611b8a6a98770e941d38718987319a43754c378ba630d630b85e498671fdc3d64c318ffe179a617c6cb073a2a42616c1ef03c222ea615c2610e7930a651b869690371fbc40d4c278d962a42612c6cb0229308e07280f7131930863788c1f93ae13e260ec5410a9a1efa542c6cb073a0f144e8811486d319dc3a841158cf21bca043c087150a2584451890706d204544b74b0d823612fc28987770efe09843a287cd1619306e3d78814983309ac5f0c5d30c192c3657b8b0d09a904560788be102292c1e31183fd160d2f861d686cb17c2172c2c686f5109630463c6897c97c3140c292894502362f821b4c91b0e0204564b3896f12aa24cc44089770f0a04541b44977875a2cb21b4c0f1075a1b2c5ff85130f0a1e2c4cb878713061e444c7874512ee21141a48c110dea1bcc117823b0b2e164433b8bef06d216a46064a85810e2a1447a8901111e1bf453788dd01e208dc1a487770efe1df44cb87450f9a1dbc37e8a6f11ba30541c48c19115523e600488f89833060460bc6430dc5305637e86e686d30234398876b0e960aa40b18368982716442cb8a02982301440f6813a97c7015c312828892ef15440f18bff0a261cf43e287e717c625dc2da85bb0f0e164442286f30cee165c603c4b514052fbe09d813500a22cea542c08717de2a141d68963075a302c37186430dce03c455487770efe1df44cb87450f9a1dbc48e838711e608dc60381818a12046c0c08355026e09fc163404b80960a12603c3891181060628484bf023613540c08134950b301c5428c108e1f0ffc3874a85981e29bc4758237150a1e145964a8593060d0c54280e911712f8e28985a503c62f8a5f8c00917e1304648a8c0f81e22f3a606c4c309a9302e37e891c9813004c00880091031301e37e8bdb123a30163658c0198022cb2601c7630f6930063c3884515212ffe133867d06a227643794bef91222fbc1d688a497df1bf4537888d17f626e2043c08712c2228c5ff8906979f1da41a34087810e24044478bef179e2374554831d17eb260c3ce8bed95260f125e7c8fd10ba1b9c1c58aa91156260c0f0879d078e0f341d183a10f2d021e1cb808717da2fd45548bcf11d52fb64468bcf97d21e7408ac9831371021e1608bcf022a2fd455488b901d20d0c11d80868ed31c8c3bb4115979e0b041cb817907161b9c37d8bff12c62fb4365879b132e1e3c4f08a9b06a22a9c1b286f50de6045408c826704ca18ec29a81630ed20aa25ffc0f1068e2fd63bb899717e92f3e1cb889d179e22245fec0f5068e2fee5f58776979f0e5c1c588a50d960ca4563879b0f3a1e3c4c18365068e056c5e74bf98caa2c2a5fbc7370e852fbe37d8903121207bc1d1832917dd2fb65f6895c97eb0e5c59649318952280a043c39710ea249c4a488b912c6272c365879b132e1e3c4f08a9b12620d4455386f3022a021c1328bf38c760006000876b05512fc600880130fc52fbe1e5879b132e2ac25f6c1ef06520f2a5f5c99712f9) (ReplayFast.packedGroup 6 0x1b9c2b88d1b0dc916b60c089030b5a28ec44787d1118a2d5c28f890111f303c469247d18b5a28ec447818104d6240c4848b9f0a1a046c1aa878b0f8213ec3528d2e8b5b23e40c0890311f61f441ae835b111e231413580570b59281e1aa8a07026d16b628b842902360d543c4878b0e6e1d143e0843d027216b427f47d191f61bf40c0890314362e7c2148d33071222ac3e880f501d22404291888e8fa3140c3e8888f0a462404574c55115d11f4608d87d1068d34ce28186e70dca14fc6998d4f120203d425f88ab09f215c43e98d1b131e35026a7c5230b06223c07488aa9a6714fc2818ae91202148c2b68d31111e346c46e811b120a090c1a487d18fa213fa574c4bf09aa329427c48f991f2186447d48f991f206044818a3b111e2ba428f89011a4b2c345544ca5931e1f4a574c8f916ae23141358a89823621de43b835494d3260c1a348f98c26241406e861911f628ec44780f101d22404455851f15111f1e0788b0d16711a0e2b888f883031f1c0c08a69120a2ba450d852511f618543414ae98c221bec3e38ae911ba29a448289090d0618b44628b478cf22d1a574c8ff14de0e1c2bc8569194a1b92341c90914d2241457489010df612fc3e3885d11ee23f447d85071a660ff432186e50dc60e1c29f88dd12fe197c3414a6995d224043e386fb1a4a0e241c388ab11ba03d453486110c52231418f8d4d846e352e1358b9a94d31bec0c08ae912022cfc47d850708521f1c25f8a1b0a52223c08d8aa909fa1f463e0877e83031f1c1ad88c51a960e1c46e8237071222ac37d8ae912020d7444787d10efa1dbc3bf87cd0e8a1ddc4cb80f119a229a40c04d4b8df61f1c574890106ba223c1ad88c50fa21dfc3e680f11a871b9c680c53f19a11f4607887d1167234944824ae98f8e1bec2ba8a6f11ba2ba41ad88c5046e340444789f901ba34d6135811b069b0d34439835495d31bec3e3851b0aea286c37184e313f2190c1fb85eb01ba0d1c482877d13222ba2680c5750a361bec108835d0ba2286c37184e313f212042f5844119e91f1e37d88f51a021f1c480851b0d7a27e448480dd0746225408d8347111e1ddc1af899712fa2312688c7cd0f151f1e37d87c70c8623d469a852511f634cc482866911ba0c8c30c8d11121134ce30a8d329a6b34043e388f50df61af44848d351a86352c4824d439a021bec48488f50746350c35e4d4b8cd2237430d8323118a2b1c1af879d1a0a223a69acd010df6242447a83a30d7a1f1c3218d43120a19a469a4d439a86303c4474d3d81e2225269ac8dd0646344633c8d11158d34063e3864311ea1bec3088d01120234f469289051a6634d447d4d338ba612fc2838d3307fa14fc6a4c5e31a8f290c2694d3d8f8e1b8468089010df6184432188f51a6a23ec2148d33120a18a44628d3d121135163af8be29a67141c21484bf0ba60ff45a585e30fea1ff413087b309fa13e421b843b0b1a128c09785c70a52223a680c7c711ea146c2ba84e313f217ac24380311a6a1082652c66511f11f1e37d87c7131624023e3cd330f8e23d2533c0f11a011a0e3e589910e6e1f144ce82610ba610a42f184f90c122aac319868317711f1e37d84bf0f8e184448288ff10ba23dc47e86e3121214fc2bc85690ba634d46a088f911f61f143e5863107fa141c2148261133a1cdc4c885e309f2182421b8aab0b321674341847114051f1e26489050df612fc3e38a6719491f1e37d84bf0dc6242429f857d074622ac6a1888f0a12046c07581e109aa1f1c09a4d4386be231411e826b06a221cc1a24d41897e132447d850712fd34d631688c51a762422652ca1d0a0614a4292888f11f625fc08d8429194a1f12699c6fb1a4a35044808d35118a18a42fa82531a660e326a0c6fb131534fe4cb8a9312f934d669a88f49a7b19e41d18cfa9a6b0ca430d8d351a7223ea69dc32907462c6c5634d398c36242433c83a31a6f10a467d4d358df6189c2fa86e3045a15f413588ab01ea2e6a699c57d0dc5344668886969a2f198468b86e69a631b9437386651a2d30ae27d8c2b026934be30d826b0cf20d5467b860a9a2f23fc2b68d169a5b078c09a4cef885233ba695c4850bf534a63e088089a4f276408a4d258dce1b942b48d1a9a4715d437d86e69a43314466f4d1f8d561b8a68ec24f04ae119a68dc8ff0cc2199c47c4d19933a18324cac9950799345e2bf88f88daf1b5c4f6869a93370e844cd8d158742344e0ee83c687930f2434f8d118f7a1e8249cc0ed14d60f3400d893894ff091c1a4401d8036007453f4d0f965a335457b4d0d81ea0e8c44a4d0b87460d4a684c3fd0ba614542148b4b145e1f143e5899d0e6e182434484369a0f30a42f14d0593062aa2680c23d1a021a9453f4d038f022ce2680c23d14a133fe2bb8cfd8206139a67dc26b12fa33e63078cf78f621e2267ac031084133ce26284c71319166e27e84ff098e1c242cd4cf1857608aa2cdc7b90b361c6208eca030f721654384811d155908e611c831f0caa2c3a677c61d19de1a944be8cd509f133be1358c118c1a30444054a338a2628cc57b49f793ee1b6a676c6f113d727ac34a4ceb847a1792674cab713da1a5a673c5cb0ba2163425184f916ea10f2672c7410fd5338e4dc82370efa1c6c56c4ce1932220e43694cdf8b261bc266ec6d313da1a5266dc6d31356))) (q (q (ReplayFast.packedGroup 6 0x1e943c0876306aa0f341a382870226074406e880e9b4b1a7c32d8b31103a150c2a986c10f4a35ba69cc35d1a7223d26d1c803131e134a6cfcd6b120136761358ad9086218325bacb75111d35be1e283cd1a2a0e7c0f88a0299cf0ffc1fc8b44970b19e46b74b7592122dd469d88f496eb10a430e842d0222241c6cf8ce7120236744818d6912122e14216861d0852367c67389011b3a240c2148111120e24245cf86bf0a1613a41fb8b7503a227c25bac15902a60124089843b16ea13fa6cec2790e0208444848d9d0a7e159c5c2815909d200a403780910182168c2e74b858222241c35f80dd1709367613584e701ba0d1c3bb8679133a183a673cd9f085218741358111120e12fc2838d9d12061c041088da30a7e157467385cb115601240ac8a5301f6072c0944da38a0e12fc2148111120e242435f86791842183c2c688031012173c4c787b3094613545b480dd009205626cec507097e10a408889070b4a36726cfc5030a52240c2918901097e044448384291b3b153c6cf84d307f2368c3eb8d9c9b47240c214861d04d6217447b88fd0e6e1ec4306860f0bb210a42578aed0cf601542ca8da18faa16c22cac5950b1e280a6cfc4bf08521f141308d9d973e13e26cdc7b10f9535062a78d409b3303a40f08b229b2f037429f84e69b2b1cb43838d9381be0d1a6c8c23d16c2363e3ad898306892cbe328823d1575196e59786da823b0ff430a85d3085228fc2f38b7f15561824306865b0c96091c11a82f90239363607889ad01e21b5455486a316d5299e1fe8a66954b08f42f48aa519c1362e310823d050536263088111120e18a46b689049b0f2adc3218651143224126c2c4c50b3219e42148c209b0703c44804d7f8c8e35fa6c0c31b121a280c6bfc6c10da535f64848b9f0d7e31726bdc67d0cee280a5a1c4bf01e22d0a4f8c9f10da935e60148033053535de3148253052d35d625786190f6d26ee0f189ba9ae7098c3074d4f9a9e1fa26b8c65115062ada60dc05509662da460d869c9adf04544ef860e9adb19445908b6f156d2da630c8b689ad712fc481854f12122e7c35f86d5106220dc41d82610f9210be3f7842f09a51f563ea84f89ad314fc2ab84e7020622aa58fc6130cf22c7a5efc61317bd2c8633c8b209acf19444824d65956e0e8c4d34d6387ee178a6b0cd2909fd357e20f8667090a1baa6aec5f70bea199c20f4bf5895e16e2504ca0906a50e3608a86a10c1104461c686ad022127ce3cf87eb102a21141e586f7152207740f8867d0cee1b245018369103e11dc2d849ef8f161e1c3e0884517e926164f985b88e5327bc2da471f930a17ca03cc71f0e5201e26adc15702b203540944cd3874a19f418d8cd30ded35662a683f91906355e4f784d29a631b1c6984d55897e13e26a9c4370c1226743d54d51874a0c6c1e54c61896a07c41968c610b7134fe33c81150dee1b1c6094d318d92280a2ffc22d00920c3c14a41818d4a1822088c181022223d42ff838c957f0414274802902a92ac62b684e692631b24378481f896a24c22ffc909120623fc42f842b0d521aac5cf83a3157a212c421878d0fee2ac44628b2d111e17fc282850b120223ec5a48069157e0fdc2088451104e241406386130ba6207c2f345ff92062af4425878d10921f04596888f108e1ef43d8867906a217fc27c86a5097e182448086190c2623ec4828d1788222d222ffc263085217fc47d806908a20a74251830f0d39310e4818909173e046c1d18c2295ff03a457f4c37847a30da611c50d19321e6c13089e117eb13ec3518a9097db2b242fa49d18a82153461149858066107a1c6c38d118a044447a8181120624241d18abd10961e344c288fb05862cb444749858302240c25786190302240c484811111ea0e8c55e88470f7a21243f78b9f130a0c8c46e87b70c861b94371838b0a7e22ac0f485b6930b0604481898511f612bc08888f50c32274434e881d0f4a2fb24e8c679121126161c688c5022223d40c089030586223c0f7890907460f2c341c9d115790e360c08903022223d41948683071a24044c288ab071623745fa89b897131e7c5f64a73895e189434e498583d203d46214935944e0d1a1c6c683022223d4194818112060e344828d51071622ac4d881e914e50e36341811111ea0ca40c08903071a0e2c45581e9079a34fc3cd438d8d06044449a8583071924d634186e3022223d419481811206190c3708985079a1e843de8d17111e24d428f8b8911f524d6273897301ba23ec28b89349a2f148c2738103071926160f781e9111e261445546838d06240469886e51aa2345c48247d18ada1b9a341c11111ea06044818683115607a42a88329079a1e744c784bf0a0a03d426a46838dca1f444828d531aaa23fc373866d0d0535566a889049aa719946a8c23911b9353e4c784d499d71fdc6754d3383de0f2a2d6c8010c1104462d686110302240c4848b9f02222314314862d120a23ec2e986790852142c692cd250c1104462d686110302240c1358111120a189c47d84290a1619e43078d25901220143e0884509f2301e3518cde8223174c13585ad0c221bf40c0890310ba23dc47e86790472182c46e8809133a20141c38d310fde204442286e512022af466f86430a0a0ecc1da86c70d921edc6418c068217042c00281109a37082419e83e68fa3) (ReplayFast.packedGroup 6 0x8040fd8903115636dc2ab8b9f13e1046648482491a2223146dd835b0232046c4818db90222241c42e88f711fa1afc2c98c01072a0ecc1ee81d102721cf43a0826113c21fac27d8cdf0b72131433b881e9b7736e468888c506b62dcc1248111120e1c046da83df07ce22ac1ca81d1121236ec48080eb0aba04ec39f898f19a136ee08889070d7e3444462851b1b5e1844549828a9b73344446282490a0636dc4818daf0c5a143c47d4db78a1a09226dac70104160f9a6d9c7fb156d2dce5b98dad8492273e284811b01e2273c5544b7392022dcc621c9091202240c28d8d11118a36246d78c4311e9362668888c50c5a362447d4c438492044448388f711fa310a6b3cd11118a0924088890711ee23f41ad88f518870e8c297c6bf02362cb444a87850f0e03a44d18845156e1b545be86f30a5e11dc319856096e734444628b73188623d408889071ace147c31686bd121235f45418d869acf0c3c2d282490a1a23ec6d68d669b63024c0364dad8492046c3558909173e3004214839509fe0f943ed81d11b571c8409c4d678492143408d85a51a222314088890712122e7c21484ff0fa627544d188451acd310e2d28c4304912dce12485a51a2223141ad8c4311e9243636986db1afe1b0c2a98a0283b7195c4864119849204646d6873d1b562dcc09b813901ba076c0e981af120622ac68789ff93fe24025b9c2491b5a1cf408c8d11118a140c28785090a1a23ec48089030c5a36bc47a81d90266037412489fd16e622aa6d7c35b0e021af26d6c249132e2cb46d5c3b5121136a63ef859e84cf099c132870a84fb09f409b4d9f868e365c36a4d1184920444483826b1b3e36a428185250a3e240c480811b168634441aa4da98c36367c13582490222241c42f842b02360d543c2898f0fee2cbc48286271b52240425f80f10a12135c50383f70092113a6bec111120e1c046be4da984d60d543c289a31b3e04444838d871211367e135824911f635c630e8d6b8236143c6b4c4291a83341c27e86a506aa33dc3064d078fb61e341aa4ca5994a334265bc26b196e0452600c111120e1afc1248c01120533ae390884a996f27641ab4c51823610a45c54bed90861fdc2f14b758ca2341a077c0e101de1c1a145c1150cf23142124c24911ea24241458d3b11890926484828b118a092447d8111120e2dd43088627120a194413586790ba6182c675880296eb223c1ae824911f6287c38089030222241c35f828b118a217447b88fd173e09ac30d867919be212c42188470f021e344d187b10c16174c2ec890506a20ecc1da8b750c862fb25bac6bf0da233b42a1881e851724241458cb70222241c35f86d11062278408889070d7e2dd4481828d8cf2337a145ccb70222241c48486bf0daa223c12488fb0a560d7c4848831107a27843d2828d051623d265bcb751206092447d888f0a560444483854f1ad224025bac24911f6223c161852b0222241c42e88f711fa1c0448488f50d7e0e8c145879b0f3a265c4f0898313460d141a386d5196e1b4a4bfc9e1022909264478b75118a09244bf4c338bc630cc21b411d84c2267439b899102392a4e0888d41120d25fe1af890915260444483828b11ea25fc3e287c913c220dc6b3cab7051b242408889070d7e19e4378828d0d7a35063148d66996f11dc01086bf06a20d4c5be86f3043a0334297863313190a2e1af8111120e1afc42e88f711fa0e8c1e283c7051618a433c89051ae21bca145c1d1015e0c3c35f8d410daa2adc23b8d6b0eee0d141a3822d01ba0a5c1458787108a2df43798c790a5e0bbc65b4d6b88ee1afc4cb89e106a22df43798c7905f214bc65b4d41906220f44cb878106a20d1469cc263045a0a5a4bfc35f12122a4c08889070d7e25fc4808d390d7a1c044818d69173e12bc33c850b142134e66c4890892ff0d7c4848a930222241c35f8bb1115608144bf853f0a9e240c38085d10d7a172c25186110c5219e42c689050ca233b24bfc50706be2a4c25f84c9085a0444483897f0c521af43808d6a952704446cf8906851b1c045cf42498f3a1e6c4cb8b75118a223c124835106aa044c1468d39152623d269cc7a30fde1e744d1835f0222241c380890912061afc2578d391a8224046d48b65115536a6102810302a535063ce89a30a9e1b5269cc9030222241c2818523173e24042a785b0851b04444838a9311ea367c4c1835f068e03741a2822d0fee1af40aa8629051a241469c89b711b909263ce89a30fee263c4c188c506be10b4088890704920d1c06e8da9120a350435e86110ba619442f186db147e0fdc29f84e51201350608889070a52148c4818d41120136a61af8111120e18a435e8d9f8a0614a42918d9e9a730d7c0888907066e35dc14b89050c22174c32885e3147e0fdc480852309d109263ce8111120e23dc47e8d3911ea1c0448489030d7e268c4c18345068e2adc6bf86d5004208742a182489a731e744c18345068e008410e8a931a711d5e36186d48493194432c865704921d5c3df4d398f36265c088890710ba23dc47e8353019a1c4469c89089b4f1b5436984770a861ee269cc79d13461e6c4f086bf16fa1bcc55b86d50a5e18cc23b87be8b531afc69c835104f60d143bb898913c220dc2d44d398d7e1e143c389a3108a16a636a85a916f92dd65ba8d39111d203e418883d132e)) (q (ReplayFast.packedGroup 6 0x19541218a4f1af93586214811b1ac21822419c517095e20ca6edc243069516b62d686948fab165467987d517e917fe32885d3106220dc41c899d0f5e1fe43de860d087a361c34f82630bfd2e364c789a317191fee27484e707ee14fc2f187fb0db5376627484e7090a1082419c1e30aae16ec41986da9baf0a5c5f283409bab1b4c35184fc9ba7186459886d3061e20dc14f87af00922da268ccd190f552b0e56186d09ba3196455b4d218c2619e46904dcf890212f26a7c1e90aa2353a6e6c5251439372e282854f0b261afc41b87eb108a1b442d8868919bd01e617a80789b9318b42928dae9b8f0eb46134dc58ca233a26e1c3f7145d31b63658c6d185d370624384249b7f245419188ea9b7b246419188ee9b6719446d98d869b770dec12483dc9b730f7418682489b6f245437e89609b5b0eb46124dab97b6259a6c4c3050579361e3288d7c9b07323c39685970de935f62e986130bc9353e6a785b49acf0a746b2ca8104ed355e32886bf1aad2dbe5b786d09aaf1b4433c8831133a3492603c5930cf2349440488050f82211460384fa9a4b174c309860a9a233444284850d12b9344644e8505113d33063168069053d0f0e033829e85d307c41e18363043e0ba43854abb83de2aea65fc0ed009a04ea65ec97d15861b5264ec06f02ad310e0a9802502ad31062ae8cd094cf14543118a6698030014007825c97cb0a5c05f829a97af03d4074889c96cb1afc5b248b7916e2f925cfc53f16d92e266ab85b096e7201442288090f8213e435186f0969b10a428585931a4a1a843528c20959f06f45674abb80ae145c09d4ab5860a0c1c1154aaf81ae14f213ec27d06a9178611e80df069113062f08c9d0982135a549c39506a515162a285910b6929e625785b093ff175465f47a9969a29723abc54b0ead1c162a285910b6111d623a84098e0a1ea420449f182b206fc0aa49bb8aea23ee27384e301ba0fdc528485f85de0bac305485d846a091c383869b81c60d1a327c2350e11123611e85e8849308240fd80a08263067c0ce848d010902b605680a90b71046666084f882233444462824902322424088835b11ea0e8c0988d3d06a6359c4cb879b193104c609781310b5f31041a341118b5e1aa408c80491a22231408889070c9e1a6c47a86590ca22374482833714f11a6e3278111120e242435f81190492217447b88fd07461a6c3cd8831158e326455783c70daa310c0ec84770a8e360234dc909074604640248d11118a265c34d830f158e1e744c1835104c62b2414d469b8232012468888c5053a098c1a8464f9212044448386bf0232012468888c504921b4c41889970c9e0c3c14e82630d3623d41d18d6502620d5a34dc111120e16bc48486bf0da620c438089031b6e240c088890712121afc1248b9f02361a6a327c111120e16bc48486bf0da620f43d2883113c22b1c6be88f48b5f242408889070d7e16bc47a83a312fe24242d788f507460464124879b19320f1c62181311a7916be48481190092344446282490222241c2d7833711ba196447d8ab7106220f44cb8781068e0d14097822d06aa098c14d45af82320124124885f11ba16bc1f383e5070a0e5445580e9068e1ddc3be899713220d44131864e90bf04640248d11118a23ec14e826310bd23ee088890712121afc68888c50c522a4c4828ab5136d217e08c80491a222314124829f045a0d143bb899717ad16be08c8049049216bc45580e9068e1ddc3be899713222f64327cd11118a0a746bb82950c222a4c482822d157516be48481190092344446288ff10be08240fd838501420f7c1838d89053904b61d0812d0a86154c6c041db8d82193c369412d8daa1b6c36181da823304444838d11118a046447a8b73049204b4284850f120223ec316890907460f143ce89a31b0d04b6124811b025a046447a8b7316be078445585af026e03746d689fe8b5f046447a8b730e822e22096c11911ea2dcc124890303de0f343cf87410236143409c411992123444462812d152616bc4818db70222241c35f81190492217447b88fd173e046c60083b507661a6c39e87e7106204e44dd86d503da22ac2a18553070a32f4501469b932e09844f084ff19be181c1aa45af9a22231412485af1b5d04b609689030e02044448386bf0da620f43908d11118a0d6c124811b1b121af4281851b1b0604da2d7c51b139e2402096c111120e1afc369883d0e4209246db8caf1b6e044448381190d7e1b4c41e87811062265c124885d11ee23f42d7869b03da078c455838511ba0d1c1a280ed025a08cc1a983b31b291a6e2d2883b0fde2e7c2da45af9b6e044448386bf0da620e43de883d0e422dcc124885d11ee23f42a185530b5e046c09c41199a2223141248111120e23fc42f885d11ee23f408c8337066a0cf446e80a10cb2069c48486bf13e21c044818db7173e046c34d8811103a204c13089e10e42268c27d8cdf02721b44262867703da154c638469b8492217c68888c513e21c0408d89031b6e0444483811911fe242435f833d066a02840d3833711ba19645b9885d11ee23f46be884b1086268c36885430aa636ac2d7c1ed0b5e35ec34d49f193e204444838d11118a0464484833711ba19641ad824907c20e5408d8ab71062265c1a949f18222241c68888c50232217c47f89090d7e0cf419a80a103a2) (ReplayFast.packedGroup 6 0xd7c46d826b1661050e10d851b12b2221449b80dd08da138c1fb82d706be0d74356814311b624742e884a3068e187413584290eee1dfc4cb87b312fa0d5421c81b7073e047c31cc055009e1c2a16bc4290a36256444289370c721af430886290bd6236c4c5826b12de0b5c1a3854b0abe1ddc3be8997133a1c6c4be83550c1e18340db811f0cf619d45018b450656322231cc4290d521c0437d896f0c320d1c3bb8989133a20dc31c86d30d421b14306811104c609ac46d824d02de08ac15b8dd68c73190c32c85f5049e23ca236c0dd085214fc2ba84e112de0b5c2fb85f3045a190c5bd42d78c2218a446d826b138e0d1a0ffc51b082225cc313844909d2113c2e08109028e2cfa0c1c123001e146c460895b12da07fc23688a50212046c07484e70a7e243416b8895068e236c1ca877f1b921c7448e81e1072e060c088815b05760dda236c51b110e10ac16b88db06be18b40348939143a2a0422880dd12de0c3c25186130ca20d1c62f869e83ff048c007851b1bb207fc08442cb8122018c156c12902ad07fe28d8dd901ba25b44a386150852174c10d888712b625644428937068e1ddc3be899d13222f8430482630ce6074c165822d048608ac47982ad05620acc484890d09c60fdc210863908da11f4679872503fe174436286fb12dd24362b3857300250b2e4ad88fb0bca26ec2b385730c8625bc00986410cba0acc47941d38802091c2f3405983a204ac02480a902ae04a40d387190e4e0164200801b0bcd048e28d88c112b2221449b88070196048c4b6890d0596251c6ec861501ba03f4452811b1ad61dc4287834704de09b40ef81d30efe1c643a28709009a04da165c5d30a36221c215862d1b92247449c80dd01ae03f41a388a50eee1df408d81e1132e264444a8b6306aa0e541cb804904c60444227837106ee0fdc3098df50bce23cc11682cb053124e64fc896f0ba6146c3fdc6510c261fea486c96d11b60b5e30b85d30a3608f44dd834512de1df44c88d868247201c16b8807121a247446d826b0246037407e8a891149048e38088db04d6146c27484e70822159c4a3861d1ad622941ae821102b2054c03781230182168c4d4490d91b6201c28d890d16be09ac1aa87850f12260c4d187b11272346606e8346988b15d4622493984d6146c27484e713f2104429f896f128e10a430e893896bf044c08d88a501fa054c2748155017a1044037490d91b609ac28d895b0d62243445280fd09d2139c4fc8411082e14fc2b3896f128e00442148b318c3a271c573c9b9068a23cc1168a658cc617d24e3c7771312267441b89398c1a1a8436a490d878204ac1b042d78a362304443842b0c5236bc48e82d706be229408d80e903c21dc44a3841110cb288c147844e8ee3143c5ad813485af146c3148daf123a256c50e86bd12de05bc47982d70faa0c8c45280fd09d2139c20884170a7e159c2e189470db600440a98619107a20e406c87710f7a1a5c33988650bea18fc1c9837515c62422432c22d0be2299416242d78c52146c3ea816f11e636bc48e8323159a1cec126880705ae1e7457387e581fe27f239dc12b0c522b3451189470c320e466b582631bed05be2d2816f0c52094c2fa86430bee0fdc1ad835f0d66247445282d70f0a1f4c3d68b2d073e0e841c8896301e22aa44e38a2e8723046c31482530bea198c2fb848707ee25644428a23159a251c36086190852143c2968aab09fe1c4c3f2859e85af260c4d18aa9068e1b6c6cb896282df05bc131839082df18a412985f50cb6247433185f7090e190c443895b121a35dc5f28d7915c60cc416782d70d8204440b780a0872318a412985f50cb6247433185f7090e190c367888712b61a141c8830f05fe0ce416b8ae3014209dc088801302df05bc1ba43918c52094c2fa86630bee121c14f804900521b041c884111982258c4e788a4872300a4342888712b6251c20f86191ad6146c452806319fe29241c8856710ca139c05080fd04e2201a360c95b00260044403465b8c52094c2fb85f5090e1f5419b8d77053e098c014865b12d236bc6e4851b083d196e314829f00920fdc3608947095e186432d46c1882233044b188f91149196e214850b1ba610e43508d1881f31a7c32d8b31102220742a785570a86154c36089970f021efc1aa8347068a1cec066811b004203e23eac6430cb217d412988f28bff142c2148619095e256444289370d9e16941e085ff0e0625b431486bd0a46229408d81ef1ad6098c137826d121a24e46d28b5f0c8e195c02987d4921b0c3c1918d7711e517fe28584290c3212bc32885d30bfe369461986db06360cb41fb853f121a04b4275812101ba2252705cdef128538263cf83ca954b19445524e0788fa12ea702c5d30c2a17926c4c5931a1d05c60b8800f000a11a441a8d8906e9380e1b8837507720af2700c61908520606130899d030213f21e1c33d078537fe4f586f69bfb198437249b38d4a26cc2fb44c1846a13026fdc379022137e632a8df5146e1eda6fbcbe500da0a6a6fac2430caa35f25b8c38716e137ce61281109be30f7c1f08335049137be30c867916992a0e5418c2497c318545f04ded896216e26f5c3fb080226326f4c3fd0bcd379e2c98a911bcb1a8c27c4de38d7e1bc26f0c99f0c1118f633a82a70c79377e3e087fc879307bc25783c89bbb)))) (q (q (q (ReplayFast.packedGroup 6 0x1cf439f8111132e260c1aa834904c6090c11582b111e50a66316851f12b60d6c1e188270092281c09b82630e7e0a5c4c18337136e23ca0ffc947030a25b402c851f09ce160c4b785d30ff506160c281ff128e147c10bc41109d107fe0c28059042e08b4155896f0c521f5421481ff114a148c27484e713fa0fdc14c41ff8c521f54214811b0a1e0d143bb898903fd0aae2c184eb09ce17c468f4217830a016410b88f3055625bc2c184e70d66148c39d88a4855718a42fa864305560d7c359835b114a139c4fe891d0a7e25a40f7832313ed0aae31485f707ee17d432184290e76229429184e713fa0a6629f89690db6142c66580f2842f061431485f510d20164334866312de1b040b7856f12d2139c359865b0bfe24720c2c62900b2037408180ff114a201c08d824d14461cec2fa85f7128e1ab41ad848709c210a42878619123a3504131822b030a0ac44848187872e22520c2c63f0ce21b9c1c18b17057e36c414c412380d20564228821702a90166460812312d2016445280a781d202965ad825880b3016405388c1024625a4443842b12b6148c27484e707ee14fc09689471bb210a4285862901e61eb43d789a30fd602944b787d50db504b61af862d00d2056441380c508a102963148b57082224744a381e90a162c4202cc8c10246029c06e80a512d2061413c8959110a0d0c3bb877f0efa26743a287b30fde264412c88a50a4603f4096891d030e25bc5ab86110c5a18a44a3896d0852142c25785d311f610f44bc853f00b216ea0c3c989106e1df44c885571b0e1b6c4b68b2b0fa904b6460812312d2037405283430efe1d1412c88a50a46262441b879f12b2221449b81e914d60f1c191832d072a0e5c4798111064e04b44b7418586be0d0c452877f0e8a09620b6c6650dc9029611680dd014e09e4460812312d2221c2158959110a24dc1a387770efe1df44ce87450e3a1ecc3f7899102da25b42e9824311e6061412c88a50a4603f41af84e30a7e2d244a38613095e10a4285897916d210dc304805907f619d40c385b3014a165212cc11b0a1a34b20c2c8c1024625a405380dd068e05b44b689890f3e1df44c883f709c2174c30985e30c8619444b786e30dd6302c1c081e9169d05b63bf87b30c5217dc51183f7128e10a428580f3895e186421b40a781e61e144c18d1901e61e2439b87851306029c4b788db0612048c4b484e9076e0fdc4dc8345136223cc116896d0cca17d42088611128e10a428584af086d03ce053896f11b60c2413588c1024625a44ac8885126e0d441aa83950242047c08d88a5062207a41cf839702220c9c4798237063a0bcc0b68a6b01ba03cc27383b70a7e1b840c282590bea25b44d8875f15b5061610d87070e120aec396876706ee01c40ad82ab0e9e06120b6c8c111b60c24053896f04d60d441ca835502362294188839702220c9c47982f3063a08dc091896903d2044c1b7816d05760edc06e8a6a876f13a427384850ada1b020b6c36f11b60c24193888712b6201c41a825901fa05b427484e7090a1b0431f82b90bea1b940508dd90d5a01945124327910e0e041b782b1056a201c41a86c101fa15fc273431184d60d5408d88a506a20e54443895b123a302c1ae86bd05e623cc1c383df07c207f459342f38c2205961358237063e038e6c78282814f236c13588c1024625a44ac88850aae038c05383b70eee1df44c489970e361dbc41b835106aa0484193823702ca09ac18882f305062b6c16286110c3a25b43218a19128d0c9e46d826b076e1ddc4cb8351072a0d5405388c1024625a4071891d0aae0c24479846d064e24b4484446d823622941ae888706f20dbc15882b5100e20d407e8b5f0d8213a42068dd8876f2304091896911b6038c48e830904d626c41a3896d01ba03a427488a508220d744a384290a1618746a0811302a60554106806e864f256444287771312265c41b835106aa04840b2ca5b076d029e460812312d2236c2ab826b03ce05943bf877d0e3a1c6c19380dd030e029c052861b050d0c9e460812312d2236c071891d04d605943bb899706aa046c452835d0226028c2ab830909d20554037841112da08f430b86510e2d059605188c1024625a446d80e3123a0c2413589b1068e25b406e80e909d222941fb841106ba251c03784290a1618740aa8aab02261e0c3d540e38aae0c241358959110a24dc0f4899b08da170c1cf80e306aa047c0b28327079a27dc3ce898313460d1c1a28d9f0eae03cc11786350e22195c3df41658e621c4c396874b0bde1dfc4c4871d106e1b6c36a87570c6a05943df8479030917be1a3834501e632e2071c785132e260c3cd8347068a0f3407980e3045e0c9c38545c393320d42236c6c5072e32f2184c51f0a46251c16bc14311490ace32886150852174c2f187f50ff207fe13088371ba9060e6b184e2828709ac6b841238246003c28d88c1110e10ac0c181ff128e050c4528109023603a427482d70ee20d1c0f08777123a265c1ad835504d6236a0a1c51b1182256c0a184e909ce27e429f890d12de10e423685c311b62b9c4dc85ef0bd623cc159864104560c2434345c392de003c314824d1b5e05bc35e85f5123a23cc1c985c30c7e054c575812903920dbc088446d8852262441b846d11b618a412685f50c861b6a236c26b0c3a271a21cc4290d62) (ReplayFast.packedGroup 6 0x258c2838429097e2564442852902de36bc479891d0cb2186419183450eee1dfc3be82610f661f343b787bd09fa10dc55584d7058e0b1434b8121094e03d407b8078830f0d7c0c3411d8066258c28381d3114a0d7c4ac8885126e174c30a83fd06221aac193896f023a25a432882b31696044c1bbc0dd01ea054c10388c0864f0ff430a85d30a0e10a425f8959110a24dc50e8c0b12d203cc25787b51866354c5bb87a50c8a194c345858f1add0c46019896307fa18542e981d3114a0d7c4ac8885126e1af42948969023a25bc18888f304862a8a08ec3fd0a0e12fc2a784d30f8a04743e541d3914a0d7c019896312b2221449b86110d521abc3168629128e25b421485070ba60b5c1fe8243048e08d4479831112de2cac51f8b4b18661fd40e980e509662674090870912f21c62188c03312c60ff428384bf06120e2c46080f514fa0d1a184c3fd0dca1b9c321853f1a8e28fa17fcd9b09ad0bce0e8815285af141c21484bf0ba618541fe85e70fea1ff413087b30f9a13f421d84d7057f044c02480dd02a90aae40582998ec60a0a12ecb6b0695061e2fb85f5090e107c003818580be2b4407cc29f05fe09da02cc523030d00ce0c288db006603e44b68059002e2564442893704ba140c35786b30a3e148c28d8947114a25a421486151ad6046c131826f04da0a6c02482ab05321cf409b8caf01be1c2a14cc99704c20d4c27f84fd03760a62155c4b103da10f45fb813884bb061446d80f912da016400b88870856061c452811b04ba03740838031004a2304149899704c20d4c15589470c5a113a155c11b12b2221449b84290c2a143c6b5826f04da13fc27e81bb098a131c38387df0e5a167c258805304b22fdc21e42938eee0d1a12ec059030a236c0c388a5023603e44b6801712b2221449b84e909ce0fdc2098029128e10a430a850f1ad609bc136829306b6247412e87f50ffa265c13087b306a613f455583a10533131c385425d81f225b430a811b0ba6178c328825c852703e44b686151ad609b4131850f0236061446d80330ba6016400b8959110a24dc14d829503a62c242f183370ca2247412ec96f0b0627e44608c2d01d21dc20e9c4290fea1ff41308e010f6613f433a8437094e33ca0c3c005020a017c1af8abf13e204a20c2c0f912da174c02c826b0c2e08f41848185114a041427483f70826179c4a387f5085226745f04185861209ac07c896d00b2046c0a18355128e1e14209898309d2037459c403380b200cc01784e901f225b4116830911b6094414c40f980b2106c07c8255005e236c18484e881f3016420d81ff0bee251c31486af11b613a408282d680b301640c288db04d6061c0e9896d061207fc4a3842902861874452810319fe13a42738969090a160c2b7850b12de1b046a0811301f217d43588a7b02a602f403740f992b224dc321866311e612bc18f80f883ff189c51141d3830a236c02c81d3114a148c08184e907ee185c2e9823d1545074e0c288db0c2e174c135811b061208f41aa878513061fdc59c85e701ba28020c3c18511b609ac264818712da174c30b81d3114a046c0a181fe84370ad41ba41ff91b625b41168885126e097410d83550f0a260c3fb8b390bc2179c2f280ed08e9074e0c288db030e25b430b85d3045a09ac02c8179099204ac291810309d20fdc2f387f50ffe265c3c08763050a25b446d8885126e097459c821b06aa033400c8738830f061c0c288db04d60164127880701fe0aac184896f0fca13a42738969090a104429f856f128e1b0421481430c3a142c4528d4108722d7a0c3c18511b6221c215818703a622940a18309128e189c2088449089e030403541d3830e23cc0c288db04d60164291810319fe13a427382ab12d21214208853f0ade25bc4a386c1085218742858d4119c610e4089804914f5061e12d818580b206144b681ff085a0bcc0c381d3045a0a4c15f8299853223ca15fc24b06fe201c0b488b101b60724093429985320d12149c1d3045a061c02c818503fe10b417988a50236037407f88070692089c3bb8191132e2a4a0e9c18700b206140ff842d05e622944b68615057e03fc4038d6b0436098c137822b0562074a138cc0b0dcd061e02c818503fe10b417988a5023625b430a890904e20afc06e80ff100e061c6b5821b123a098c137835b1bee1aa41498a9703a723cc12181d285270a4c0a0806d17660f9215fc059030a07fc21682f3114a25b430a8dd90d5e1acc1c8427180b206140ff842d05e622941168271100e03fc6ec86b30d560afc443895b072a0e5c48e8df1070a097a138c22d00b206140ff842d05e6229410d824b11e60afc1ca827085e7148c0818dd8857f1da41a24271830a25b40ff842d00b2221c4ad8397075224741ad81d31bb21aac6f883891bea19544b786c519c1074e30a84290ba62564442893701ba040c1a588a50eee1dfc3be811b0a1e09843a28991026e38140e980530c9a197c2cd41ff830a25b402c81ff01ba03fc4038271045a092c1a488f305331df44c88df484e301640ff8103114a046c0c2896d01fe201c4a380dd0c5a147c2e982990aee36bc48e8187022209c447982430c2623ea138c2b106fe0dd4115836f02ce09c41de429980b207fc08188a5023606144b680ff100e251c06e8887085625a42868299123a07bc5048135072e)) (q (ReplayFast.packedGroup 6 0x16561f58dea8a63143c6b044239abe108a270c4991af51316249881e8963125c2ca4267807a099a23cc5111ab1007607b801c88eb125c5dc446d892e304a221ca3d104d10ee30d8b2e88130fac2044439800e3572215c6c91b090ede1f78cf287431864684436d86f60db20e1c85503850e6e3098b208723141c62843778a262d0a03cc66300f10d3630a8a3e864f0d7c6604311870a0e6a179c51d19fd04b64748bf081c712244164079849e2f22019c03312c601e4078812d123a0bcc46d80e30066258c03c850906921ddc586826112d231446e4894685e7038c019896300f2074e08d81d28567186c1948282825b00cc4b180790236038c09681d384d605be078834c825b01e4071803312c6142408d84bf12b203c41a487770efe265c130874506aa2bdc6288135026e31f413780a9003a0172079cb2d0f1a1cca071c0790066258c07180f3028608f44a3862712d903ce4ac88db01e618b43148b67128d038e03c803312c603c411685090236221c215895901c603cc1fb85f712da0ff44a3812d140e0124227852511f225a2096c94711b601e40198963110e10ac131812d0092273a096c44f0d660a6a079c0f10a12046c25f8cd915f6006c3e287cf132e09843908b2d06aa2bdc628813504de06ec054805c81c701e4019896301e208b408d826b047a0d544b687850bee263c6e1407980f2236c13588a50c3604b41ae891d0652038c079894700f2236c452812d06ba247419486ad0d661ac430d826b0066258c116823d046e25b447985f50bee190c33586690cc610544b786c1101e2b8c36d81110a7e153c2ae89691182081c1bf816b0b960dc41ba85a1060a0ef2079c07911b62294096835d123a0ca435986b10c3609ac019896312b2221449b842d0852141c6a081130242047c0b7822d047a08bc11b823b12da1c2438888f30bea28842fb80f30c8619a4014803112d225bc0a88207101e214c460416f8066258c283807911b6186c13584291a82047c0908959110a24dc0e9412d80f2236c30d826b114a25644428937025a140c295894708523504090811f02de074e0e9834485030abc1b7416f8a0601e446d861b04d6229429589470852350408f81210a5225a4019896312b2221449b823d045e08ec4b687090e2203ca096c07911b622940198963025a251c0b78b3300f2236c0198963114a251c0b7823b110a24dc283861b04d610a46a0811f045e1c243f087110242044c25f895901e625a41bb82b30eee1dfc13087cd09f231ec2cf40f38a0e10a430d826b097e03cc3d587ad04c226744c78b7f0c1e295433a8c1d09a503ce257822d0c3603cc57683f700aa0a042fc87190c8619ec34c88010c1d0ace0198963128e141c03c88db04d610a46a08113114a0ddc1a3416f8a0e186c13584291a82047c090811312b2221449b816f12d2074c1bb834883a7186c13587770efa265c4ce871b12fa183414182850f2e176c195804f0e120eaa0b7c5070c3609ac2148d41023e044c257816f0092055406e82b3069105be56c8c03087904b603c88db04d600cc4b1812d12d205bc35481d31306263c3fb83110eb21d844cb899d0fde0d54193896d05e60d12193c5050c3609ac2e9823d1672179469285e70c1a1a2426884f70b610c460e987f702de01e446d861b04d60c444b6823d165e0a0c4b7832918150c460e9898f130605bc354812d12d201e446d861b04d62294443842b05e60a141a4804901ba114452f80c502b10bce01989630a0a01e446d84bf045a08dc2fb85f511e60fdc33484d30a9e25ba0e9c16f0d5204b44b4807911b6186c13588a50066258c443842b12b2221449b87850eb6204c1aa81130242047c0e9896d05e608b41178237047617dc2fa870911e6103c20a86430cc61b042968a050632324a179c283050a0ca4024891d02ae083452f41d384d61e141aa81210fd21d6c40185050c36174c11e8d250c1a25e40e9828282df00cc4b1812d12d2141403c88db0c3609ac4ac8885126e1af4313896d0ba608f40b7878510061d6c3f483551a4a18344bc82830242074e33a84f706561a3c2d88713183904b603c88db0c3609ac452812d0c4e25b411e816f0f0a1d6c1aa8283050a044c1948049142624720b7c07911b6260c4d8412d80f2236c30d826b114a221c21586bd0e022474194812d08a2012414387590eb61d744cb89830f3e0d541a383cd02260374179412d80f2236c35e8701123a0ca430d826b114a1714096804908863644143896d0eb617dc4c18ac8825b05640ab80dd022621da03cc8a50066221c215835f03a601e44a3852b05862d240348451025a25a46e486fb097217144b7815902ae00c406a8129146a201c04d816f06822a02096c52b00d211444ad85a5169211f4295835f097a04b406282ca825b00145a4847d00d214ac1af84bd025a031408ec0d502ad01e60e988a506be00cc4b1842d023a25b40c3822d04aa093440380cb00f225bc53089690a0e10a44ac8885126e0d14159c7770efe09844ce87b316fe29540794079823a25b401988a503a610b40c38255049a201c065822d12c610a44ac8885126e0d143bb8989133a20dc03c83f70be6190c52a86db0a621b4a03cc033114a074c216811d12da061c11683450efe1f344b18507097e01e459b84d280f300cc45281d3085a04744b68187045a) (ReplayFast.packedGroup 6 0x35f430987f50ff2278440a86f70d2e0c8c2c988ec93cf0934125866e8d0f1bec545430b86161a1a4e3c3c11b7a21da496c6130cf224b41918dbf11ca0d343fc881511da12bc3db492d8c261a5c40987f7099623ac1a688e491b70c8c26548279c162592407c9570186203c1bd891b006623c41918679099625ac12686290bea17dc243867119e2098c4fa44cb8caa132a407c9570186203c4b5824d0c5217d42fb84870ce20aec3df8375156a059c1de8957001a203c4b5824d0c5217d406185f7090e19c43df8ab505760dd40b380a106b60f0c51c8033128a36d46f78966901f255c06188f10ff737d43ff8781136d132e6fa861318510db61bd8d1b148a37c2145c24d13cd08ae585861f0ff220542578694844b06dc09a41958ff635f20a3c95f01e22282061c28b08be0b5403c837f001a203c1588827137a030c1998b8105c20b745df8643045a12840a38395148a08240d280dd032a2fec1a4414785620dfc413800d06660b74112828b05c212045df8079000e003c6dc830d06da092406481a5028e04320cac8db11ae234c35f85d31afa1fd43ff87f90e4a1e0441b86d109960d22061c28b05aa0dfc006880f0562209c4de8195125a271c061822b049628041718167144908ae496837f104e203c15889bd05aa065411549c7970208aa4cdc143121d06561bf880f0562209c4de899b047a06544b6499b86fe203c1588827137a0b545e08395138e313464a428b86fe203c158882700262f0414582e10c820c04343428b86fe209c158800d101e0dd40b38a0117820e5416a89bd0516266c46b88c706660b7446d822d0d7e27cc6c3499b86fe209c158800d101e0a2c4de899b06fe08b416e8333047a24624cdc80f0c860dfc41382b117820e5416a89bd133527ce4bf87f49337266c4b6897d0d7e349a4cdc99b1af90a2e407837f104e0ac41ba816714022f044de82d5051608ae367822b045a27ca115c2b104550a2e1bf882705620dd40b38a0117820a2c115c22b156a09d2145c37f104e0ac4407837502ce28044de89e305aa0f043218bc1072a08b41454a559362292e3be8989132220dc56e4a3f90861bca513c0f10a9e20a641486d0939b273409a493794961a5a16ac37f101e0ac441389bd126e190c05a896b05aa2e0446c836f072a266c61b4a058c421fec61b42d586fe203c1588827137a24dc05a864305aa281446c8a0102ce0dd2512c48b03412816187896b0c420ac411e8a050eb6284e3fb8c36941f0e8c507493786fe0ac4006882705c20ccc1b78301126e0dd2507cadb141e25f2502c28304c608aa413c37f104e2f02500c00d17020ce454749a985c20b74321822d0bc90a2e14589a912390a2e35f81150516210c19487f713ef361c48c49f391ae23646d988da938f24644cd843a937b093c2f782e2935332543cd879d13c21fdc21d8a3112d9266619488d4928f0f8c35c83dc92731afc5484909921a187c46b45ef8cc617ba413c2b1001a203c1bf808100fa004c5228375038a0ef455a830b05b6190220bc917121e063e6f7891c816b19b4332801280f30ac4006880f06fe063c1b783750a36148c28f86b30d5e1aac1ca81c513f6251c03c80b5082e064a05ac00715022e0405a806c80f3093c03c85f50bdf19ac0094417921a105c4a08965113e046c2f74417806637bc4a288970d7e27da0c9c8d5104e23320c7c2b1001a203c1bf84171212004c5e08375072a07142d18939128e063c4cc82e1045a19945c0818f05c2190c0c983f7006613244f189a90b4a0bcc2bb89fd01ba06242e58701137a233c46488d90a5e222a4dec9f3032926a64f182e10c8626f429f84e701ba040c4e389a90d7e27cc45089f7823632da4f9c5e91a061ffa4e3c9e3138d065669d8918831f06540c784e6928f0c044a349bd85c2190c4de89e38c36184c46b49bd937a271e46a88d70bd2278c55e49bd93521afc4ddc6d117d620c24d4c96b0bd2266e39f897c93330ac41bf800d156a0b744a3c3330779064e271819309d124e62088946882f0ac4006880f06fe24b449c824f156a251c20b80130cc60dd417181c51379251e12784e30bf216043318012927324b4158800706fe376449c84e303260dd249cc2b106fe00340038421090e121424482e101860c0419981a1126f07141de492d86fe2f02486c6210c4a250a484c40d0b02138a209c413020e13a2442c0e903c229aa43bcc4d158d214e1e28a27136120d6372848b0dcd20b602a8b50904f37bc46d481f875a0d422c5c45f0b15203e1bf816b152913060788a7f09820d22070c0e1181911b6195831908d920061dc83728ff719e461447e580fe0b9215cc3b905720dba3f0c35d0a521af23efc2af05b91f560b583708f7f18fc1b747b58ae21b9a3d7c51f12e51e5e1d1896c8f07157425f850716691d9e11d822f0e111d865db81f48e9f174c1358617182117be11e85d304d60d543c287890fee1c6c3d885ef0bcd1cee30b873a8e7f1e343ff473b8ba609ac59c8c3f0c191c762a880f5097e14145b6471182d614f2326cc7f0c9917fe1f685fe8b770cac2dd4171801605c2360c54f0d331afc36a868f90621a264f0828c8ce7164c4f9465f865a3602205cc7f0815196e63b8c708c9b125c645463587d629522ffc497197517be30e8d9c8b77189460d45b38b26308a2cfc505199d))) (q (q (ReplayFast.packedGroup 6 0x1e14093c7f71be9042e041813300a6255c37e8461013a18a41458b57024e1b8c3728b830be60e243d384dd02ea042c06d4095810623fc02989570dfa04cc1ad895b08c6116404a8b710cde18a45ab83ad0282226c5968c0f0f0e252c422851b11a1050602989570dfa04cc1ad862912b62984161813d8d32253a04ac083013e02741df408380a6255c37e813306b6256c04e846306fa2a4c3738445012a1e143c4878713061fdc3d88845010618a43348a951c060dbc56b8395157a253c53089f911362aa44a54095888a014c4ab86fd02660d6c1be8a9312b6027c23189e70fea020c3148669057a0dbc1ca8b2d11362984545894e81070254099805312ae1bf41ad845915260f0438882cf000a020c1be82770c86118c4a9866f0c26174c6be833716e208b414b83e7052a26a4316814100da0dac09e80da859f04cc02989570dfa0d6c54983c10e2211141be82770c86118404e84630f4e05cc1ba8e0305a20b3c514829707ce0a544a9862d0d5e0504014893d09d20d344a549e7888a27844ce813306b6014c4ab837d12b62a541b7839513ce2af44a78a61165a226a4f3c95b026618a44f34a9580a6255c37e813306b60df413b8a9312b6027c23182bd05a20b3c514829713cf254c316839b1279111602989570dfa04cc1ad837d04ee11643738a9308c20274231800f000e08a44f3817306ea0ac433786290bee2d5c14d84dd088a108a13bc0530266118404f809d04ee1a14007822902e60dd2549c6fd12470df437248e387021baa0c0c6190852143c08d818091a32af44a7486f840a238a2cfc30f07bd107e1da8bd480a7107c48981330936127c4ad86bf0cf2167c4a787011b92284c49e889b0a1e046c700883100a6252c28d8daf0b8e18a429f89530ca21b42029c41f122604cc4ad859f129e372449e87011426226c287867902363804418873d0852186435f892310de12fc1c88cad18421f5c3d886090c1e1764137847500a603c409b459f8266127424d86bf0cf237bc66f893d108618b43fb859f1296147c22483f70822254c32885d30b9b184c2f1459f8d7e19e466f88490fde1f04421898f1bde24f4099849b097e14142a7859f09a6226c1fb8b78826704cc4684491885213e220fc95b0746256c35f841f022a212c3d283c6883f07444ad86bf0266234404f84591526253c2e684910da61b5432186510cb214fc4a988e9179a094c314828b0d72149428d85fb04ee35e420f44918d7e20c441e899713c21e943c083510de62b1c1a2834705f20cb424845cd8936127c2e785cd0a0614a428d853f113636344a54a9392b60f0436785a503de1c0c44d8a8b82662344161869889230084491886f09220f1c1a98351019a06ac544c21d0e15297e32b86da8cb70ed432d455f8cae157c36d4a2d8cb21b4a1d2c26b17bd04ce09983a512ae1bf454443a592b61afc1d2846d9a4e25f21d2ca9310221d6452f8913074a256c663811106f619e435f826b0c362a2c4a7892310de0ecc1da8a2d06aa34bc3c385d9108a31742c884c50f6e1a7432b846c945b0e544898113145a046c44d4a2d9516253c1d2835d040a0f74187828714e60124516893c9527256c33c86bf1516253c547c9e119bd2a2e09987011513256c69d891294fb1a8c62e46999bde24f21d2c3a512ae04cc52f891312b611642308463116e1c044a785570d3129ee41889e1147b1afc14643a582661bf4489845908c2118c45b86fb129e07a419483cd0f421ef43cd89e112b6248c437861b0cf21a7455e8cdf074a0e9c36386c9098928061fe865109a627ce54e86d08267256c52f891313e6226c509894f06ba04cc1ca8def075a24f40888a1f0c22189c4a982390ba619e413588e90c160de440583df0ec60c3c6c549f3947a28044a7852513e528065008057127a147c47c894a9403046c2818a0104d6252c0788a06947b04ac4ad8279093a025424d8143023624f469785d312a6189c2248a3d082a01aa099c133129e256c4be8a6b93b22af2099ca5f12261184231849b093e1164509889b165a046c3c2878b13061d14535893d0a4a173c0e8820b116e03a459c813312a601243138a3c94d7297c4898a131136143c02b8139026e07440788baf0a36252a509c5291425297e69d895a8e4f08dc1a1405b80b61c9c38c47e584a21f92512c5750b8d284e1088bae9403148c28f889b13e7050c49e49c79426200a4d2c23d050924b60348a3c901f0e8c1a84641868a0e8c3b4436d958e269455b430b847a2a8461b4229901e0c2c1c18687001a00cc38880c306da245c46f8229072a2af442187f71bea2464126828b156a199c33083bd0c8230221b6c35b0dfa0db2388c03307061a1c22c846308c2244c4a786fd0b2637bc4fd86e7127a20bc29f862d1476226c0788ca515ed0c2e40783830d0e0f04019830b013a027c4a783bd07462af45e0884b11d21e941918ac686170f04114830b049a0a2c55a86670cc20ef40098641839a15c4388422981860e0c1b8836f02d6089c11482bb056e004c41a86ad0d52375a185c0c307ea0f041c18687000e0e5418586eb0dce190c35486ab0c82138c243866f05760dd40b389c68c83190c1e08641125a209a320cdc1089228d40608dce86170c2c1ca80c307820e0c34385850ae2004c15d83750c82059c32189c7877a2ad411689c70cf2) (ReplayFast.packedGroup 6 0x31660f48a3898a308b46be41dd8b26077261ec4e11a621bca614c6f70dea1b24270444589c2187c66984451bfd308e62c83ca83bb2cc446983a310aa232446786790dee212c42188490f4a1e343e087ef101e09bc1e381dd03e212fc28285d719061814698872a981b03946064173838a05ca5c9c4a31725304e365881f13b21bd2266c51109992cc62c98b3097fb0e0c07d816911620dd415a82af182606740cf80810ae200424ebc4950932175c4eb86f697bb05a410d801096630e8c588cb1112f9083e1c18c390ae2161403f8257041e0022588c6790f0e211437b4ae984d62f72268c23d1672039407b84d113fe179a55ac26b103d28e607a85ae880f08fc203406180c22ad2339c5230ce527962b68a388ce719cc4f2891711760e8c46a8bfd12b92796339850313ca22b42958593121e24542148ae8898703d41a484d509861d9a4f2c6730a062c44339852b0a062cc41d18c23191a1e8c3f7859313c9304607a8346966314ac2818c291165269e4d38baa86af00ec01e83568ce7148c339467f805a1082339c673122e14ac4a08b3111a919ce29581930a5619cc095890f122a2184485891102f2140c33f8c108ce714ac3394c23984624fa339c5030ce5283e11e8329141d30ce01d810b15bd19ce1d18c2910d6247c49d897d0f0e0ca430d867298530e8c611c59319dd2cde2da8b370b61306e35f8cad09c1304e0e083bc96630e8c214861d0cf233ea581c16b166119fe1d983b50b2609ac214861d0bae1f5c13087370f621f9c416860f03e6323c33f8b02982310a44be8cd50bad300e332801100121f625fbc383022111663e586a108b1123e3348aa0810b0694375848f010906c603f81b0880f101c2f34bf191de0ff447244b1905a12c255ac41504ae2ad25f5c99d13c2182c3508c5c94fb29f427d48db8cf2236a5f0c06917ab1044315844e979b01040aa4bc99bde1f625dcc5d908e92ede45c8b350bad2d560818b54975f08f45844ba59bde22ca5cec32915092e5e6f788e4970703741a1492d8ada24b25bfc2370ef22fa234dc69b162d25d60a0897514052de604f88b896ef313404e42ff897e0ff417f839a96d718a41cd896496cf174c5b1c39b0d4f1ec43534b159bde2c52574c0f515d12d7e1e383c5015e0c4c3b04b5b82022d6a0fccb4f03f11ce6010873896b703ec00a4b5193c209845be8b51128907e60fc80a096a310a46f34b4f80c6080c0a74b438ba60ff46a385e6947f176433f872b147d2cde05881f2966b10a44594a9d80822a72599c00b02d22e740504b318ae2067a597c55101ea2e5a595c38b13f52c9e06687389643079c6f64b178ece0d12583c38118712c0e2da81410a821d424e8c3a71a25175e2c98d548bab30bc48344cd87fa1fdc4c7823d09990ba617483c4899b179c2668b070baa175c4e844cd87fa1fdc4c784cd16052c2e4b08b0b117d2c5658588b29623234c4538b0b8b262b8a584cc4d192d10be25f88431092263c3e0842e95db03ec080882295c712fc571431d863a30f2575c6bf176106c60d280350b0a1072068c1b101a12b9e2518cdc95c703d46a74add91e20e1445f4a29870e28a2555c00900262aaa56bc4a3086d2b0620d8ac08bf3095c2fc4ad1841a07f40504acf82b213a40148dd8957f1eb421b4ab58202328a536c25314d92aae0088820873f0e7c18d83c495470024008801310192a861c086e492af229c4ab88c2952f1414285893e80cb019454b42e983ba0ba254ec06501412a5e1018158952b268c5d54a8b83d2312a49ec93d107929d606e80e913fa22fa522c6610bf128e62bf8a24946f05ac512413d8992027c09e41bf833e068c0df80b704312896008800900260052509c46b0022004c1f949ef81ba04da4f3ca4b068926f61a68964930b25742be88b892b7251451488e492af15c44a9c66518c9253e48e870112d1252e58a896e927b1e044dc40838a2a020a496c57f1811244e2ba846091ff268c6cf48e98c2e185446648d183de26141e348cb97222e9446140c38bd61b8a029c053018522de0298a38816b014c05a45ef80a617ba44dc05313790b5602982d480f3014c03c47a780a636ea3bdc053159d1c460298df08493014c124400980a60022008c05300211abe02988ca8d33014c593433380a60cca009c0530025127e0298a74893b014c52240a180a6028224dc02f034910663358257083217ea237c38313f5118e271803109cd118627184e714c633d222cc9910bc511163228a02859f26ac55442bd8f022aa213bc0c1018e0a720bac77b068905062da846f0b7104f64b088bf0b0215bc64d409f8b0615b42bf88b6813b0e741e3408387fa2bea029c05312ae126c24f809f129e1bec041894b0a362892041c09f129e027444d80831226256c099c3a3181d027602989570df6256c099849b093e0d7c294809d14c2171c49e86290a7e15d4214895312962c7c1fe8507097e368a085c59313dd027e041891312b604cc24e849b1bde24f4316809d113607bc04f850d1296147c228804902360e8c09c8ceb1579027e4ad8083122637bc49e809d1136164c1d18af713ae2af204ec1330c5a14ac4964095869a28dc34a4083812a014c4ab86fd0266256c04182c3142604f2041c10b12a6226c04188ff00a6255c37e813306b6256c04f809d077e0eb45b88b2d11d2)) (q (ReplayFast.packedGroup 6 0x253404288bb01ea343451c8b6d068e047c09081e50ab61ddc3bf8989132e1f343cf880f09ae0f1417583ff124234c41118724810b01e4032852b12ba245c1c1808517fa014c0d84085897e0d7c28183a311da080c37386b512e20c8c3cd879d13ea265c4c1826306a60d14089822d169e0a6c0a5805f0109080e29f85710b0a28944b8879d1306263c1a284d3045a090c1fb8a4512c907e607a876083630054107803482a726dc4d58a5c80cb054c032807907ea066420b4155952a210a0a9c06500f206c41d181530d7e148c49c884b10861e0447f415387ea0d7c29181990b262554440893307462514285815518be2d4445f81130f36040c56581528363019403c83f503320e8c0d88203174906c62918b5483330d7c063c52300d218b45a48451081a031a0aac3a318be04842c9827682031cb442e834480cb040448a83a300ca2584493887502560da449c884b0f021e341a3834506a209ec685410180ca07e436080650362040403c80690a560d7c1d1850518be2c2c08981550332055a080c06503622a5c23c86c1161604441bf8100836301940d881f98d82246a0d8c50507463164360806512aa220449980790c020e8c1af88bf08f2044462f811303f223c42ea81b083f3220c16a8aed02aa054c02f81f910460abc0b483748c031b042e1c52b03e337bc4a2410191e2164c4aa888112660e8c5a881b080cb040448a83a3040601e40f8810100ca22e22a0c91507060e2c0888dbf150907c60808915074607c4101c683191907c6080807906be07c448a83a311720fd462f8def022624fc034862d1692080c228427783d232342e1879b0f4627843f78a910dee2c8436382f912e907c6295814d9bde24fa04ec7a50f021e5404e4101820207c403c835f07ea105c09fc0690c5a2d24228847d018f12f404980c71aca09da080c1f10a56105a01ac101029a04fc01a41f18a0a0e8c62c81f100f21504300420388fa12f410181568c0311e45fb86068a8314ac1d18c3308f204441c18381116a22bc45481b104c22eda23cc3a3186615020f8c50503e10196281835f152e0fd403241f180f207c403c83a31866181c23c86008c0f0fd41d1835f18be2c5408980690c5a2d240ab8451018a11f425e447980f20d7c1fa847900cb01a43168b4908a211f403284bc88f311e41af860707461b3c33987850f16263c3f7859318be2e5c08982d517fa1bb438546738c0e1b3c6858113172e0b545fe86730e1712ac3ec46738b260d7c33987c50fce1bb637680dd02022c1440646ed82a607445fa467384c210a42eb460793d211e45cb41f1874630cc0f88601822215062c984bf18be30bc4eb8c6d023e212c1f887a50f021e541a380f7013907c6295847903e22c5223cc3a30c0211163cd897083e30e8c62f81210226164c4eb84bf186614ac3678b9705aa2ff430087e70c0e00d41f487d9101a12bc23c831717ea15040f884448c0f18a43348253041e108e21185fa8c030e8c2eac593132e09844f0880f0bae181c37b4035820200d2189c6610be90ba636581b113c22a420d8c7770f360d1c68a80e506250276365809d05d20d120a6c05f04a206c201ac25100be01fc01a8003029a06c22dbc345083b20fc617414d829a07e420e833116310c8624c84970ded0c4e3bb879b068e0d141e280f704660c84189870a8b530e0c58140658406019407d82ca89a3164c2828ae289570d7c02f810108ab27c4094815486db0cc43ef41dd865219441b6407980f2245c69d88d482331f043d88118838722c440c407980f219cc0ee8b11118e0fd4135845501ba12ac59c873b0eee265c0e184f506a912ae48c85930c36105c5f584110c4e07fc3ac844f045a2e1a22ac079118e09ac33981dd162213a41fb8455123208f430b85d30bce1fd44cb899d03860d5427a8c1888ab13a420884168233142c30e842902310c5e2c9850b14f1070e30b85d3133a1c943768ae880f301e41d181c311b20c5c1b488a6862f01e41d181c311b20774264812b02f224e442587810f1a215446483451a16203c1a3827b843a047c39c40798746070c03c8b1b191a12ac45f4079874607740bc81c3099219cc09580790f361e744cb898306ae342c407826504f60d141a3823b164d09ee49986bf18e901e60bc8be9095622044aa80790b2604442ea86cb18260c5c04e83c513a2212c132827b03e21e043c6879506861cc40468d0b06c60d94066874b0ed6058c22a82a889570f142d483c680f312ac03c837f0206220c2c984e709d216042b78bdd07e6104c4a2850b19dd12ae5f483c5078e16a447841c39662077433985930746215446488cf16aa229c0f48c8d0b861e6c3ce87a3132e27844c187ef1a162a4437b811f02421b1c36482f9068a0d1c10e80210e12070c3dc8555095616da0b9c36f02e60dd2261c62714310da60f48557134d07760ee891506d2246c2a786bf18e20ecc1da8861122204ac5d885930a0a12fc59b87e704c2278439285d70c02378a1b4c1dd122a31c41d688f5118e0ecc1da812b0a0a164c430890b122209ac30d8beb0eee1f143f387f51022130c5978c830a7e150445684d1070624643758c390c8632441b442998c1e237c64882991015130e3f387c50eee16c459b84b509861c625f5c67917d50a6611b829898e30774588c5931622231a62fc10b06a5) (ReplayFast.packedGroup 6 0x1afc08a855b94d2210a1c6c6bf12a221f426d85a50f2e045442588430f4a1e344d183c5078e270c196831b0ec206ac685405f80be156c1d186071a1e136c2d280f10a12046c5968d0d0f0a263c1c64607999a04522adc05f0ca20b3c55b405f8e6a136c2d2805f06be228c42688990d7e19441d18ab71762193202fc73509b61d2c440893312aa228c29488db11e20e8c02f84d9117d017e0298aed040e0dfc0ac805f0c0e208a26cc0f5027e1f3c42581150d461b1c364834713121e7c1e283c7065a0c6c0ea8a030806156c26c413f8f4a1e0409f47558a0e2c123a5c6790ca21afc55b883113c20e8c37947359a76136c12287350266233c42a86fb0b4a0e8c0a481110d6a123c45388c301ea1cee49a89708e6b34ec26d82450e6a2aa44c4879f02561bec36784c90e76044463389cb03a2229c2be80868e771ad438588a71186232c19188848e7304544ef839a8e6b34ec26d82450746233c42a85a50e6a052408847358df61ad445380f5068e26243cf870b12e2230a385c38115421c2c33286e70ad23192399c1110d6a22ca398c66702591c3647280b518051c2e2bc866d0dd11bb644486b58afa2a32340c4bf092a126424b8c208ce706bc3b043eb87d60fc42f1464d8d7e20c441e89e10f4a1bcc5be83c5078e19f40d7832d0ec1181e0b48607033d18ce1f5892f0c422a92305c057050d181e2b5857b17b9091612286039a762362122c6bf1a76215446488cf0746045442587a50f021e341a28353078e0d1c032c1ab00c905261ce8148804701d4122804d004630c2300c425089503e607c8d788bfb018c0ac45d587da0fc43044491897e141c24845478a8e1b522b2c6790c2637122b1c67919d113ce2838429171634a430744db899206fe1e0802c81b705a40df80da89a31fbc642441d8b0a1072267c563167912ae3a08e0888f318a43348bb488e7195c270443985ee182a211c66d181100b601a802d122e224447c891485a70b4c3bf441d8cce1baa189c62906250da62c2857118110b4e3e68cd0805b00d401682d3113a25744b082ef87460ba2056c0ad02710ba664c879b13c228c2169c02d05a60ba44b383a301e20d1c35f8777131227843cf88370de60f1c1e28ab717560bbc0f581d908ee18cc2a3873485d30e8c17442d3806a0b4a174c035005a3624169c89f0d82228a016c3a3005a257401a889d1a220ace08d8c5e841f1e8c3f7879b13c2050415985b4805b00d40168133113d00b61d18d890059027620184da805b0e8c0168035013a0e2c1c0888905a6223a04ec035041e027444742d397ae2a2a04ec09d083a0d1a04ec84d1126226407b80e5013a212c61342198b0a15c4555420f806a083c4448bd7126a3232107c035005a083c174836904320b4c06e81d10b5d0ba6450888b0652214a016c035111a1344444802d0706223c426889311320ba2016c035111a00b44478323150900b601a802d09a22222016c88d12e21e74534888d0d9e0374211822d046e090c44588a10c5208a401685850ae20c4c555402d8dd6313c3338aab02d605c40d18821005a17da211cc4d12e10b5633686ea85a71bac3368665155605ac0d082d306e9083e36782d51872083c2c2857117ba208210cc6eb0cda1994555816b0b52068c03e82d3043207041b9440b803603c411e805100ae08bc20543ff8e7a1d044f0879f0fd6308a1c6c6a30d8e1932159c2b30aca1f7438686c70dea1bcc2cb86810e610da636782d50b0a15c45ee8aab1042199415a8b9885671b242c886f484f70fbc1f5892715f6224a13bc47308ee17a2032c02106a603340324035806a00ca0fcc26b056501961e283c706a202bc1758a88806b07e4032803512ce1afc48b82038a4607960f287771062367a0f2c6bf0746265c4f081e506a613cc5be4185800e06120fcc07900ca245c01a896712ba21e4495894d04f204ac0a5c4bf0d7e2ec41d18a3f03ca1ddc3cd8831068a0d1c0a58ab71756008407285470ab21d545a2821d0e661e3440741e58746265c4f08725101e180c37941b18eee20c41a384cf175506661d1899713c217f4407414b87460f1c5af81ab18f227646854035806a019448b83a310f224ac4a680790a460fd40cc89410c3210a404287770f3625c447689e912ca04fc5aa88ba827f0f141e3839f015e075408040858cf226744f0838c806b01e401a83f5027e01944ae8917074621e44a6812b010a0524481413f86be04fa0a4c6cb18c62a14425832d06361e943c08795078e0d1c0d481f8810b01944a0891712ba01e401a8679074621e4495894d010a22ec07a8a39068e07940ea87770efe26244f087cd0f3e1bcc1cf86a31a62141c6404085922e1b3c114808511da0c8c3fd887712ca08b431481b0810b1b3c1148bfd0956005201ac065122e2574295894100f20d7c28183a3006a240c04280dd02920d1c3bb877f1312265c3e6879f101e2c141e2826312ca0c3c314829c806b257425f850307461b2c01a88bb01ea28e45b6834702f6290201ac6cb12ba12fc295894102f2052c476838b006a080c5b38964840718a43348253084500d61c5852b000e00d4128818482971b2c1d18879129a04ac0a58345045a090c4b28629087206c651081858c520d7c0c2414b8eee26243c7879f03522d7a042c065122e257425f852b1282140c1d188791256))))) (q (q (q (q (ReplayFast.packedGroup 6 0xe7e63581d903d60e7c3bb899713c20d4c6398b3a873f0e74440893312aa36545a0839e8e17220c2d785cd117d192602984d08c83190400f4647874616ce0748bce89a316cc27342ef92ce145c1d182b285d3007c32382e905de2502174c6bf0a1e13441d1864905d1191e35f83a30c92191c6668c768c930fbc1f880f28c8f169420544d18d7e31dc4a6884903de13422d7c1e101d216ba174c2e90815180e07f8107002912ae0f080e90ef20f1a09cc4ab02711736029857713fa16ce271846301fe0fca2cdc3a3023616ca27ac2610b3511ee02f896100be249c4a483c1005a169400f841b8746102a101c65d0f5107963158a2281cf106c08284e4815f19e430c8608803f0f0400f8357015e039c101835f0c520fd401a8a6117c219e40f289450746186421480850f3625c456388f1061e35dc1318cf906a1079635f81e48407007c05780e7078200d410186fb08f234ec46683a30c3210a4042879b12e2311446144798aea1eba179c7811705080e1018602827f19e435f899d100a204442286970d3a31743238657096611d2073c0af0782007c1ab80350406039c4b58d3b11ae0d7c0d741238686037455840e78406007c05783c1006a0d5c073835f035e0e8c1e08035110224cc4aa82f3117e04fc405812305860e6c4a24123878219e41d18881126625541af88bf027e202c4258b1f0dee109c1cd84f7128a225431680dd024506be37d8575035d101637d8ab109da298c4a9898a81cf0f0400f8203006a169446d8d3b119e215446488d911861bec1d1870b0222318c42587a5027e039a101c01f015e1afc10141af835e1182057c3c1003e00d402f80af080a258423c8629029511e669d88d2880b0e8c02f86bf1a76234c3148133022a23ac4218253134617d43218ab6815f017c1e083a3124e252443a80350b4a257c3a58961141e234c1af81af127e19e41cd880b100a1e9409f8845073e02bc37b43578a5200d200fcd3b11161cd43a488a3003e0e8c1ab889f00be22746f78abd112e212c20887a508f225c444643578c52017c44e83a30aea29b44468973112e10a430c897104ef02143cd401f8e6a1d2445188a11132224c42685cd113e164c2e983a30cf2184c55e884b1086211c3c0878d0fee1ec41a98b1f12f2048427784f518c2192439583570d9234c41238a7f003e13143298277080a11ea2e6c5d300be227437d857513f2138c37180dd07ee190c1a3877d132217323a4c7350d7e017c0f2889c8e6b017c44e851b0e6a227a39dc5d311f512de07f81071041036e06d85810ade12da39ac51f1bde225a399c47719ad00fe01f803d0c191bb60b4836b021a00bc49446cd870207844ed8ca9079919ce47b86cb18e906ae0d583528b5303742d441a987060e0445440e7878a0f1c64a832d0636233c42a88c50ec202bc36586f517a606a2057c3c7078a02bc339402381ce008a324c6c7147d18f630a8b42830b09540c245d78c9218f2297c505165d133628285d68817303c29740398072102a1abc3571571019635f80648803188c26640238802008a217c50b085d1a4630c8d6c832b184c0ca42ff8a0e0bfa04ac619012917fe01f85fe8d1b0ecc5ff4681875a304a33fc3f113fd19361bf8b328c7b1b3431e46078c2637e226dc61715d113662458956899f08f458744b786fe2f72244c57513c911c6216890888571c043f04323891219fa184c0e5068d09ee34b869d08e212da0fac6430d2d06c619880a0833307ac19683ca82c704542e98bec829320c441e89e10f4a1bcc34683c482670c8c5708dd080cb1b1c36486a3099d017e39a805f0c52136c032814b02661bec2d284c9109a22640a483a302221ad42478889111a2f5c39d414b86be2982032c1330e6a09e426d85a500ca0d7c451884d112622640a5406582c6136c39a805f0c520fd41d185a5099201944408955114625140a48529058601a45a4811108a210542e2815702b203544118229021d019635f806503321e6c41883c50d222ada0b1c1b107461454078812b0e6a017c31484c90cf2186425f84290856021439e879b0f8a2044624897115f609ec64083f702c6255447882530bf626cc32186090d2e20145b9832d063621142ce8c3c83630e8c02f87350c5210b4264861900ca228c21480850f3625c40fa88f080cb19e435f81151096211c4f087a50f021e343d881b1078e0d1c1a2835306ae1754340806483eb094c0c3405f83ea136c02f86fb0e6a1e5c18489430586303c450430983ea1e5c607861903ea1e5c26d805f12a221f437d85a50292044435a88bd085203d4042829283eb017c18484db0e6a04cc37d85a503ea0b0c49d886b123e0e8c0a484d90e650c2602f8309071b34143e983908613185426d86fb0e6a07d4294835f097e141c16b830904860e3408886cb16cd0e3628386b5070222a407a82fe83eb1bec2d2884d112622640a483a30222136437641af8c5a37320b1c3a30c0d017e26d805f02221b2c1ce816312d621f449781af18ce2aa40ec81eb0eee26243c789e1106e0d943798b7d0a6a306a0d7c95110fa16940a4416382c62aa4634877682c7136c2d28163110225540a44163873a1b2c26d85a50ca21b4c418883d0f1e27843d2878116fa0f141e381af065a0d1c07280f506ca07d429a81630e921d4a02fc05f12d60e343cb860781e2) (ReplayFast.packedGroup 6 0x348c0cc41bf88c6138c2068a12833334ec0cc416380be22e20a0c51f0c4e0fd4099c411089e1124060806b004e288a046c163011a021400f8141037e04cc2cd89650746046c0ee887306a504ce28f862d03c204ca0f7c1ff051e2f520eec345068e090c07488ed071622ea0a0c163010a007c09583c10282147c0ee862716ba078636f87ae83bb007c2cd808d11aa283c4b2419980be234a0b1c08d003e058c2cd896682c7007c046859b029324ac4a6841a828302340df413388221af41fa886482031afc3a3408d810a023437d805f003e04ac1e081010c4e11e459f854106c20e8c45c872314da07843cd8dbf07950406046801f020227e406e81328277184c0b1413387462f3a080c08d00be007c1e0895f0a82236c45c88eb0e660e04088408d810a0f040f78101011a04ec3168133071d04ee0a083c1010a07bc04683a30a4a007c09d870b0725050635f808503de02340ee883113c231dc080862d0b4a007c13b81410267094c511408d811a25ac0f78641048623c411a8247010a0e8c4998955003e1494385839f0221023635f801f0b4a0f04174813302220e3c1d1853507320b041e281990636064c3a3814910621dac4cb8adf0119064e497841a82931afc3288747106205243c789e10326279a099c2e9074604cc0fa42e98d7e31dc4a8884313461d1a0fac14106fe16bc205414191c2106a080c0850202189c0f7814111b204ec19480850822007c45f89db110a1e8411686790c361ef40fa85fa828307bc042810103ba20c44f08a31073a0444042852503de007c080841103ba20f435f883113c231dc0a0878104ee230c1bf88a7056703a41a3427787820b0409d839282831e9400f80850282325464b89db022209dc3a4803710b21734428427790ce22bc2e688e083bb2eac29f87ae82830f041608dd1046e0e4c41e82f316a50406080896b141e2362080c01f07821afc0808111071e0e741608141119e215446b885b0a6a1d1c1cc83c5033220c40a4831b0e5a1e3c4f089e70eca064e55386f3046a32820a0c1dd192e254429a41018282233c42a88c911ae0404453837f02a6230a080c6bf0e8e20f43c087a503c216bc1e68d51074e0cb408041418c66077443e8951028220f455b8dd10cae23bc0c9837f117907be02f875312c1064e6bf89db0eae1e7417787b882831e943a48c94827715dc3d7410b82162cb209cc5af1175021609d813907460ba400f814103de02140888b2d0f0e211463140858f2e0214159811b11da064c1298b070626027a042c9710f36278455e89410852186404241ef82760e8c174801f13f203745e741418746007c0a0882704ee1e5c0f7427782360d4c107ccf70735050609d873505d104ee09d813907460ba400f805f028218a45368b2d11d6265c222419383c203a450441418782017c01686fb003e257c32388b90d6a044436587388277017c49f413987460ba400f813b027204445ce805f11a6064c37d898b150a19a46544139827223342878141056623520a0c05f11a6233437d86b51a46229c214876104ee1b3209cc141041e1e5c09c81ef8566250209cc20f027207440f78c2d0b060e0c20e8b07189e23b451285a916fd04e619480570f2e046c09c420f8df61ad44c5848f041e22cc19088e4841f190c1074321846e12aa107c62506520f143d087bd0cf21a5a0ecc661105d04ee1d182e9003e0764088805f027623344a1893f047a16dc4a0851b0aea23a439d413b82761e5c10788d5095e164c468420f80ae0ca464b879b0f3e27843ae8c2f16c2259209dc05f0d961bec09d88d30a3615d410781d10b96163437a884b0f4a1e044b8834711860374202420f8a36312c5bb80dd080a232a09dc057041e143c2ba851b0df61b2c194813b03a2172c2c686f510961e941e2420f80be2ebc4af413b8aea146c37d83cb0f361e7c4f087410dea04ec2c680dd0b96171c276847d018a12ea0f5c05f12b9076621987350f2e132436781d9119a24ec48f886b128625044868329047a164c0f78d33110a2c4c028820e83b311c419081d911ae233c46488d50b2607bc25783ff17ea334c65f87e70fe61fa413089e10f4a1fdc54886f70796066435086a30d16179427d823516750766238832900ae1ea42c186eb0c860f240ec81eb03de259443c892b047a2d843ac875b0eba27843fb8815091a315c34b83fb0cfa11d461443c980ae0ca4589823d07922592190c383070230b41e3879b0f3e27843a08321190e1ea446588d7114e045c46a44338782017c469893f005a1bec3d1431d89ba17ca0a0c05f0782234c01686fb0d6a123c45c88eb03c203a418e41178b2603a45918343009a1dfc3be87450fde264409a81410a8a16e408b867f086a10cc2f347a988e20ca402b8c2d079a26543cf823d10821d044b280e915751e8e4af823d0782234c01680570a1e1ad46cc88b88e6b1bec28d89128407090c10142ef93061cd2174c01f05d20bbc174805f12c2146c1d1801f0e461ddc53a83468a6b1ccc35f879b18ea14d23cbc50f0a1a25023bcc14312811d9e2ec8608881722bc45a840a8e6707840748c4a8a6b0e7435f879b0f3a1e3c4f0898313460d945be8347156e296c0da853501be1cca3b0c6190c3623323a9c01f0b4a017c4a4892708351d263d28781196230ec39ac3451b261d9a177c2ef1289)) (q (ReplayFast.packedGroup 6 0x187413583450eee1df44cb899d0e3625f41aa860d15b20ed41d9811f0bb618e2238c7db0f020d1a22ac5d30c2e378461b43cd82360eb444a43c78b4a1324016c02d1239035e06b837081df153c35f8593097e064c08d8a3315ee0ed41d981ed0fb61f4c396878d131e03bc66443c594b21b42014c02908a90ebe5c68abe86330cac18c8a0287271b0401942f580a6223216cc59309fd0aee3ea86ae836b0ec41b281b50de90a4633a876683ab1d5c1e283c703aa197a12fc2b506660b8212dc37f04920abc40040db80a6036c08388188323237c6488c46822f0aec1b74079923a096c48c8117005e01e40c880fd020620641278392832301e448d86bf04b624640c888c701ba08b44308911121622440a08343121e1ddc3be898913c21c6c41b8be309be2adc5d58d7f06560c6445686570d16152c50186f303761bc203cc191118e037411684ab04b624640c8852300f20a442f8843084b706444638117005e037411685dd04b6300416c891d04be00d4148891b0c2e1732148c5a50aea2f6c371425f81ba04241a1838b1312246c41b8100832308b412f824d12320bd414881910a3624740d78db31235064601a819104bd0bd608b825f04960bd40c8c00f03210bd6081835f0a460e4c23d86bc84bf00bc40c80ff022e037411683430efa264412f891b0726094c4fb425f81ba045c11683430eee265c017881901fa224412f838111ea25dc48e425f81ba08b41a18781005e206407f88ad04be0bd43d783af0dc6302c1ff8bda875f17c4271851b082d0bd62ba83cd0065089e1d7836305ea1bca0c8c91d112200bc11688190212089c06e83490eee265c08d8b2d15360e540c888f4822f045c48784710c4e11c408b890f0f5e045c48784711432190c06e822d0a7e127c5bd891a893f1b7423c44719232045c487822d0a3e03741a1877d13221e042e986131b0e23ec48d85750a8224721cec4db0d162b6a08bc471022e246c1ce849f118d137e017822d020603fc448881917c6093c648449f81ba08b41a18989106e1ddc017891d156e196446f824f103203f424f8890873b03741168343131220dc12988df0cb22adc48e411788e2045c01780dd045a137c1af824d1122206407f88ad06861dfc3a2839c89bf11c423c847b0a8911e637386e5106a15b43308c0888e324642388479118d11ee37d803488e3246408b80dd045a0d7c1a4877d132211ec23888ac88f700bc07f8819049637d446f447181ba0d243bf87451122187c12c89171a4611c21cecd2304b2245a08bc02f045a11ec29a82530496206407e80ff115a16bc48788911232037443089110b6e140c26f851b122e078c1ce891b022e09c22dbc9190c3e16dc48d85cd8ca2292c1a545b7835e063c48b45af9232037428f803306861e042e986131b6623ec48d81af0a8114d623d802f045a14d4126881901fa2244314859b07ea16bc2db890f0a3e28643d78b950c7e1b7433845b781ba143c019867902360d0c70087768b5f08b406e802f08f614d4126881901fa224406b803306ea23d41a185a9875a1da22cdc6290d7a1536019851f0a3619e448789170c322d3229ac8df045a14d22a3cdf5133e0e6a29ac0dd1232293c6fa44ed81ae086a23dc4ed08f6348c29a8c0b00f21516448822d01ba34d446345418b060f3445645358dce1b9426f85ed0d7913b623d802f123613b440c824f11be196406e8033135a2ada276c8c701ba08b407e84ab9a6a224224fc11b083511ee463891908f30374222cb390eee26742224471923619444f34445874a00ca21ac45d08d219ba219ca430ea910c62ba84e28837265c205c26b06a9101637886f705da34c21ffcdef121d0f3648b80351122078c3f9853f0109076e0ed8da681b703fc06d43cb8f020aca1e4c01f0dfa237a07cc02901f10e9e0218bcc86a706e41a940db86fe036a1cfc65112bd06c65f281b1052d0e763288832873326b452d4139868e037c09c438f84863812196c5d30a6109de13b83468653091c32743218236282218dc43117150c4e36886a118690a26144828704d22cea179c0eb18810bbe472866d0e190ba64b2894114ce235204ec54d0139089600f803283eb06b411240ef81de07d4395428f81e22aa4284827782362732122c77704c22bda111c4951aa907d6111835483d7163457b41e18ab2297a0eec6c30a8d068e1528aa68333068c0cf807d093d058e38f85f4829309041a141398e1208cc1a2410b8016000c410408d86a20d4c137826d1675021628689dc803f02140cc862d011a0fd4085851f0292348c00f841117aa112403389b50f5d007e1d181390326007a09cc085011a042c0a48d230a3e007c08d83a306a61e1c42283a312ca21ec00f87fb18c604e447681110b0619220a4c01f02c6166c0a441938236143462f41498292259a0b1c0850216147c1fa81990c5a058c2088bd5089207fc3d7828f0b821af20b1c10b0746007c2d2816312a2064c4b54163810a147c00f874b0236342c3fd878711e221143858df28217007c09583a3023611ec0b181eb1a22042a0b1c01f0236023468586870f0a058c4c182b2833302141228199003e04ac0ee81e107ea04cc1d181f5003e0ca43418d3283eb007c4cc896511b6281411e88ed0c862c2444281111176160c47141e18b362352099c51f0c4e04ca0eec245011a) (ReplayFast.packedGroup 6 0x1c3440c86fd100e208c027852b01de2082027c10b0106023c25e80470082000c22186270c01010e006800300161084410804306ba1cea021c70b001a000c0058083002a023c04c8097142e1084410829d0fb214443f880410086112c1d3804f0902053a027c61d04d635a408f812108520034001800b010600544338871006e03740a283e707c20c3c1ca8b9b06a233ec1178789023219ec33a87370b1e013a14ec10b000614ac50f829d0c4e1092225c00d0016000c2108821011e026404b8a17001a000c0058083002a112c240c2050e3a205a225c00d0006002c0418015011e026404b8a170a22023c04c8097142e003400580030082010c25f814f01ba020c00a8b6d177a153c1c48822884300340058003011e026404b8a17010623e400a429d8106042c0478047008212f42254083801a000c005829d0a4a14a43ec8821090200340058003053a14a4410808f0132025c28d8a170a4a1f6425f850310e203c400d8083101a18a41c88a210fb608b452b429d801a000c005873b053a042c006800300160d6c6e48daf0fb218a440684210e8206bc403882309c60e6c32886bf0a7e2dba240c1430fe10a76006800b0006010c020870b14a620843f8829d02861f6214ec70b0006003400587f1100e120414e880c8903000c006800b008601043858a531042026404b808f008e21c40998627142e113c28484bf07ee006c57d429d8e420e9432189c682171cb4436871f0ae6190c022804110e20034001800b0902140c294851b0216209439a873910ae03c400d875510fe199c3148883053a00cc30c830f0ac51ce6006871f0a52042c39687388e6b0894431835b0286215a240c00d0006002c39d809708ba1c7c2b9848109161c042d185c68e5b1c7c2b98481090e011c020852508951c7e2b98481090e011c020800d0006002c00a872d0e9221b4225844d0a3e18b431388250e3e215a396c84f0e6a1cb222cc3fd0a22153c500845909a51cd62b98481090e011c020852b08951cb643687350e1515ce0068003001615cc39d470b801a002c001873a8ae70034001800b0ae6005438588570132025c04780470082219c43880370e9621b431684430a3e14ac412810b110e03bc602872c8e9715cc3a4c00d0006002c00a8def110d15ce3858857001a000c00587490e76146c2b9845d012e1c042d184e308fa171a3a4c871001a000c0058825097e1d0428185250a5221b408580f100361d5457d887f07ee18a42f94741801a002c00188250082010c112886314a637246d7810b10da18a443f83a181e20e82385c00d0006002c385873b9032007c40343a78082000c021800b02ae0e9c102810e8e171c2c4438099012e023c020800d0006010c005867904d61cec4278a530e6a0054436862710fe2f7c4028593108a11ec6f1872c8e77221c390887f0c4e1ce60a1886c8e5b2acc54988828e170034396886d0e161cd64438041001a000c021800b14a61cce6f780148e5b221c57c887f0e4309ac5ef88030fee202c3c68099012e023c40f8ab3152610ec441471f8f8e21fa386c01f110d1c2e0a1810a8907120c25d46058c0a1c92382c057179502b60f680ac8e0703b453f40cf8f1e27843c08347019e0d1237bc35906fa179c1f0833d09391b8631486bc8dbb1b1451646cd875a303a361c39719291ad636580cc818f0fd406346a1896a0cac34f431390761ff4189468b8f9a2cf20b6c38702d91a1e28f84e68d07169438145b9947600d22aac25106d90ca638c8329140513862578705062e164c2aa85b91642075c27084050d3919fe1c38c388cbf01a41ac829e86530ca462b464f89c2101434b464987ce0f8419d849c8c8f26b43a346418dc617ac271463b86fa30520fac38103ea1b9a31cc9ad16c918ce3b4834883b70d642f341498492096c157818b05c104e60ed813901da0522306c35d0a461af2305c6c30a861b42064c027019111ee3658a0a886710cc5fc42ad812202fc15642f786ca2724369427d86fe096c0d041f58dfa11ea02ec91b0cb2247435f893d0da5006e08d80f10f8a1f3c4cb82610f021c84596835517160d2409b813503ea0bdc13e801b015210a402e45ed8d961c92252c237063e0d2c3b682c6887b09ac30d860c809f20b4501872d094a1c1c027843c8bcf0f9c1ef820d0939087610e86f90d4a307a0aec6cb06ca2a9c0ae815f1775089e6218c9c805337642748005005104663c481190f15087e0818205159d087663786f8833305ac0cc40cf844e008455383650de618ec10f80cf000103361138021075a2a6c40f8aa70de6033410e8bf2824b035409245e58846237a235c46b0026002400883f309c5176e13089e114f917362d2802d0b6f147c1ff42698cf609a430745af80aa11e6195828685330a642d785750df61b8c23c85eb0dc2138a2d7c2990c4e105a14cc5af082e16bc48785b7118e189448e86fb131619a433c826b08520a622dbc5af121e247433c84170c3227e42ba86fb0296037444884290236143c700877108621eac0e883f715ae17422d7c4111432288c3308079125a13922cdc6cb1969152e33586631811151646f8c91050708dc14145418df600b229ac91d0b4a1c0c01a802d0b3605041ff44ff81d2096226fc2bf1015108e3328422857f1e043c6876306920d5415f828489571874305449f8852))) (q (q (ReplayFast.packedGroup 6 0xee41ca837b00a601f4087853f03aa0674326836b13020054494864304a226ec46a41d5821e14fc45d8053004625a435f804f072a2d6c44f81d50622190c36887231061075606e822d0c65043e45d804f00fa014c104837b034a09f45ad86030dd904160478119059a059c13e400f801e235401188791256041435e86110c4e00cc4a080350d7e19e4214826b19f61a3430783950b3e04fa082c00f11aa0374087895d020a03f400a861b08b609ac1a381110eee1df44cb871b12fa061c1ca8bc111d9043e354800f11aa037401186cf006617d42fb80350d7e121c22d8bb1022222ec5ad805304ea19c2007c02303aa25740078b5b11761574087862907ea00d40c284651441043e01189650ba6194430986db106e1fe44de85e312820fdc1fa8b48801f257406e800f000e043c233896508860b0c4a082ff0065110e2e98007001e184c011865107ea1aa401a820516960b2c4a080690885119e003862907ea288401a846580d20f0c22141d58046041407e801503aa25940f286290516250401986430d7e1b4c21486190cf2158c418830f133a35cc49241d58046040c45d80fd020a005406e88791256253423384650d7e1b144a781110ff60d1c476898917821e7c41b83950abe0752232c0dd08c9119e01182c312821a4401944658c8e008a22dc34713121e7c3618cc7129d116638b834a85e715744f982f28617007c4b44283839a0f82124c335049105760d1815c84bb013c1b8421d86fa076a0c3c31f050501de11689b28047259c011895d00ee2f6c02f894a80ef008c4ae807700be25a203bc02312ce25a448b895d00ee061c44f821d06fa1b34088421d92ba01dc48b8187113e03c44a68d110036350a0c3c965043a061c4a086e7070e0e2447688bb048603d453b8754830f061c53788ec843b0d7425f89650a7e0874476838705720444365825d12820b0c46a85d30d4e0e9212ec9650a7e0874476835d070e0ae408884bf07fa141c26987c50ba617b210ec4bf0486061c4a085070c79061e161823911a901de48b895d00ee14fc10e811115260df424788350cc223b45128571117603d4151889f030e25043138a3a830f257425f842d0a0e061c12e42a381ea0b4c608421d92ba01dc48b830b12ba0a8c29f8879129a11644a0821d0696061c51488ec8547037407a88bb071229c42b88dfd1449087628384bf0d961ddc3bf82610e4a1f3424884d3181a16646734187845a08dc46a8629030d01de48b8879125618ec08886e70dc619fc1c4864311da22ec07a84591282087431488d5046e0c7c252834b00ee01c43bb877d04c21dbc16282a3054e11d4248421d8c760444373845912821b8c3308667144a0e2445d86cb075a303c44f835d0d7a10a433c86190a0608742c6853d02b60d943c98989182111663138a3b06171b3444f402392ce25a400f8dab003e245c01184890616108444f8a6f11da18ec0888879125625343d78a8712821e5c45d83ad023610a40748619165a0c846a08af10f0a077c136804d0f220572210c5230c821832185c0230912259418588d50842148c16184608843007c48b8023091229bc476863b0222227c2d489b68617008c2448c170615008e21080230dc619844b28941003e245c0b6854711d9108600f891702da23b428f83fb12ca08e446a862d16ad0fee33084c28047007c48b816d11da2a1c45d8879125625344a08023113e18341fd88d5046e127a1fdc01f122e10845b5812712c9008e4a084290c62007c48b88791256253407487790f2e046c46a877103be10844b282430c2a174c4db88951ad6008c5288777076609b41fd84f48843198431485f309ba2d5a093c127100502ae2148b8b1bbe0d3202dc26b06aa25f40db8adb134a0bb4055805a8573109421081fd023109d615c827519e105ce00782b100a605ca226c4870916138a225c0e90c71000e00186f6884b000c32441db8006076a0a4c003029109f6001827c84bf000c12f41998006066212dc00304b5108600185e68363000c0d843f3800613421e2c00315a10e9e00188b68667000c3d3424980061dea0a7c0030e21051600182488273000c68e411980061a62085c00307e5028600184648133000c52640978006119a047c0030665020e001845a809f000c24e404780060282022c59718f216d2021c51f09d101060748d2c806f163437c400d8d7e04e2005c54f0c3e0ff432884590d461a941e24003801a000c0058807001a000c0058043006e18b408c87d8806f0034001800b010600544038bc9006e042c041808f097a011c020852b08a100de00680030016020c00a80430e16201c022804106b60a6c085808f097a026404b804710ce21c401b88211bde1f64228844d180a147c21285f10222285c54980ef1045010e006800b0006013c00f8819010600540218593028a1f6428f87f1011e011c020826b029e1bf433c88230886378c3138847101a0a763d88bde829f000c006800b0fe209ac027801f1032010c0a287d90a3e053c306835d0c22189c40683a5047a137a0a7c003001a002c3f8826b009e010c0a287d90106005402388210266046c2868c071019013e006800b0006201a021c003001a002c021804f0fb2051600680030016201c0068003001604660418732809f023c04c8097142e0034001800b010600544338871006e) (ReplayFast.packedGroup 6 0x10a44a0401792d2065c481895d0466017c48b8379002e009c06888bb03660094051808f02920f72047c2c9011d028e0cb890312ba017c48b80d10466005c45d81b3004a009c1bc80a313820462068c95d15d6008a013c95d00461afc0138bb11175009e0cb890312ba017c48b81790466005c0d9802506f2008c36787d5174604141408332804b08cc1e981d4802f065c481823312ba017c48b837900461afc3678bb11176014c00b83d107b60f640138025002a1f540b48ba30d5e020413e4025832e240c119837901a2008c367807f05ba0ad415780250faa2e8a012c23300fe0de40d2827d004a059c0b5804717862892068c233032e240c02980230d9e0b4416d837302d205ac00a8ba30935009e4ae805f122e005c1ec83db07a21ae435b80230d7e2ec445d835d113e065c481823306f201b405180e300fe00bc12b8027034a034422182e881c708cc02988b10029028e119837905ca2bd4071401792ba017c48b835d113e03c401186bf176222ec0cb89030466028c082853f05a6028c119895d00be245c01186bf176222ec0cb89030232059c0d383cf061e005c1ae889f01e201b446a868d129a24ac43c8349047608bc30d826b021e0144143875908362fac089858d039d043e33c861b00be1c4c0fb8b3b0f86106c39e8811160209ea051c01712ba017c48b835d113e03c401186bf176222ec0cb890304660de403688d5129a24ac1f18395009e043c051853f028a0d24116823b06222ea43218ac2828b0e540368bfb11a9005e11981971206008c35f895d00be2ec445d8053122e0d7444f80f100da23543468379129a24ac0e883d7028a096c0a482af02d2062c321801505ba005c1168257069225943bf877d0c421d144c882311a222fba0d9c379084a07ec0a2811907720f7a0cbc96900da331c46a40e38466014c03f807d002a013c15d40d18466067412f8a36819f08f40e940cb86720cc4023406d92d2008c065890304660b04495887900da0eb4067406d804601b445d80cb1206296c1d686c5184a212c3c08795068e05f41b240cf8d8a20c4067883c8197034403688bb0616245c1198379066e0d6c071889f01d20d1c3bb8989132e20dc0cb80a301960f7c1ca8b2c8197008c1a38989106e1ddc4f0892b10f2253c3ab855f1afe032c35f865a832f0c2c48b835b04660de403683370046013c10a83df037a253c1b9810112ca1a146bb40e380460c2c48b823306f20cdc0ed81fd078a08341ea894f055e1afc1b980e3131220dc3a38ab712ca190c12982de81c708cc157830b122e0de403688bb066e30441a3834512ba0374116836d1492038c0028ad509d50346185891704660de403688bb066e008c495887906b60f9c1ee894f072a013c35f80a31762257406580dd01d2227c291845a81971afc1a388950eee26244f088370dea1bcc3ab86d3037211ca036c2330616245c19b8179070a01b448180cb06b607541ee40cb8466014c1c2814504b605a40c58555002901b6119830b122e0e14065806d06b6053a036c233004601b41168253068a25944c48837020225a2036c0d10616245c11983850196071419b82dd00fe01f41ad83e7028a0c1c14b82950c5a01b2068c30b122e08cc1c280cb066e0c140a280cd86b60f9a065c1c5113e08cc1858917066e008c06587930f1e26244188aa9068e0d144c3895d01ba08b406680d103662592065c2330616245c19b80cb032e03361ea80cc832f008c0cb8987106220f44cb89e10f020d1c1a2823306160b0449588790d6a253a0d9c1c504660c2c48b8385066e07941ad862907ba2b3414f820900d9065e119830b122e0e1419b82f704660c2c48b8385066e190c3f281c5028a08241ed819701a225920cbc25305be0c0c14b82950c5601b2068c6510045032e01186c5038a227c119830b122e0e140bc8337129a24ac06e83470732262441b89870c8611dc3f280d108ce065c17282e10496094c150801512ca0d8c1b380cb0c9606cc299874c88cf08cc1858917070a0cdc17bc35b07b9034623b80230d8a05e44a6892b072a0d8c1b286370a6615840688d3c838b08cc1858917070a05e419b8023153e21bc1ca81d512061b1406680dd16b60d1c125877713121e3c41b836317a2261a066c0230d8a0e541198385058224ac43c846700fa25a4066853f033e056c0e282f706ca011c3218793060a262456482de819b1b1452d839902ea20c44cb878f13c20332233c6c5034a067429f815b178e296a0f2c23304a60792232c62b15e5116e10685fc88a724dc0c34443890a11fc22943a387ea345a13ac0f50aba2db2119c02311da1964119827512ca26dc4c48837156e25a213ac0230cb20e8c1a28989106e09d21d1c89f00461964116823711aa0c2c314891706b600cc55b8831107a265c3c08aa912ba07fc5668bd91bed08ce476823311aa26e44c488370046110c476423388b608cc1d180328467008c476865908b60e54367894d10f2245c2328965006618a41d686bf156e0ed41d98903106220f441b89e10f0219e462e8599068a0d1c116824104660374233895d097e03943978b451242156419284ad0dad119e29185f509ce21a4338858b06f61efa232c243004636cc4b4445b91da008c01986bf0cb22adc4bf88308887196413acab70065075601189690d7e22ec02782090776)) (q (ReplayFast.packedGroup 6 0x242c43080e501ea03dc07888ad11220da4546835f0222231c4dc8c91046e1ddc3be89970ede0b1416382a5054e1c241ed807306ce25f2169c2d3118e0c7448a83030dca186c20b80f5115a0e2c46f89b904d61df438d8544883f32446a64417863a0c0c48a83470efe1f343588416883712fc28384d4882f1b8c29f85f307ee291a18ec2990d721aec18e42d38c520d7c44882d305321ae418ec31d0dc50b4e48a830301e21b8c29f815d85a62aa2016c02d02b9016e016805a880b00b4270400d805a0032194c02d06511006016849e81df00b4077401b805a006a18cc02d06310fce016840487b700b44c6408d805a0232032c02d00c900e6016803887b300b469841f3805a07ca1ebc02d09810f4e016877287a300b42ca43b7805a30721d5c02d1b050e660168d3e84cf00b41334383805a36521b3c02d075507de01681f686c300b45d44359805a323a19fc02d08ad0ce60168750866300b4389432d805a1ee2189c02d0e310c460168b44861700b431a4177805a2cea043c1a50122082404381a101f605da183c3ad04d62f9a181c6fd0a810bde04d833e821305e408442e98eee27846e342db863e08dc6a2872685b3089446f42018402011a15fc1db0426003a141c6e703ab082c0ea82830b450aee0a586e6857332ac32742a18ca20c4a0dac6cb036906ae0d681aa853f00b420042898dfa1082134c61b04d10a1e31285ae85030d6422d427d8296261210ac5a5042909ee2d2858884bf16942c3425b8b4a12f2007c5cf001d08e62e4800e8467172c00742298b8e003a111c5d1001d084e109800e8403080400742118ad6003a105c569001d081e2b3800e83f3084400741ef8a4e003a0f4c5c1001d07962e2800e83b712e400741d58b7a003a0e2c5bf001d06f62d0800e836715ec00741af8af2003a0d3c577001d0666103800e832f15f4007417f8a3a003a0a5c575001d0526294800e828b1c04007410f8a36003a073c20b001d038e37d800e81b71bfc00740c78a32003a051c48b1a5500d6292800e805b00b401a80a3119e036c4a88629044a24441af849709321254215800f12b2378c6f7884912761f0406384cd1291036e0168499092a124c2e986510c2616b2061c9b1187e136a051c02d092e126424a89591bc6211c3d8861b01c500d60168899006a003c24b8499092a00cc6f1850d023621243e082d8806b226401a84970a3614944a4893b01e211c42484035806a226424b8499014637246d786291276184419689508147226408d8497092a233c1358d0706aa14043c486a50f6210f201ac911003e2562016c02d006a24ec051850f1131028e06d80c3006610ac05140c381b600d449d802d0a06255406185071291030e37d85750862030c23040db806a24ec016850b001d00d64aa8035020a233c01685030932125413580db0c22189c3078951101608f43b182bf03f20d7448840db806628ec051c01f122100d6016850312aa226406d8035143a00cc00f89110a120d6c4a488cf0282028c4a840358df6126424a86110c5a189c46789510ba6115411e80350c86202c3c0898b069203c44a440db805a1434007402d92aa00b44a480db119e039c0828899044a24446e488f9001d0416316814b0b71039e0168949092e24ec082895101ce226411182bd0fb5041624c84950926174c30a83fd1aa5039e4aa802d1292036c467849704461f6c3c08629030a2b2451040db892e126424a82230fae1ec406d893b0c3a038a06dc49704461f5c3d887db0f02036c48880e715522262073c499092a28ec30880e384d6183a06dc05f12b1028e24c849508aa1d3c32183ad15260442016c955005a003c4ac85750a36125c00f89110c7623f4340826b119e2d5c1ad8629035d00b64aa85a501461f9c4f0802d01461f9c130853f12b2125c24c84950926379450840a392aa036c24b84930b6214fc3bb89e112aa1694016c033005a31dc31d80a281b7125c24985b10a7e32142d280e301ce254406d88b503d2078c48884211131039e07388b502fe0d1a073c9b71656239a071c6fd0059036e2d28a870059029e3af818681471b2c47e4035892a1264304402d844a003c01680a3014e246429a8035118e105c28f83f503dd00d600780a3014e246429a803504f20d82053c0a31236005c051891b0ca2247435f80351122054c007891d10c2244433c86130b26064c6908ced0766107a051c00f123a00d444880d10d9e00d4007802d123a029c2c183830b9a028c14c83f311be24641148239118d029e45680351122029c00740d1980a0442051c58301b61bac0cc842280db1bcc37883b308e9009e1bc82b8804b14fc5d340238da220c44ce83a4802f1944310823d13cd0056276813914c9003e4b4800f113e005403688d50c36008c35f8679011e259400b860f1016200c404876313461ecc3e08d7f0daa1b4c29f8026802f005c036842702660092007c06d11aa008c4b4800f12ca023e11e8db2801f0c2c48b801712d219e4011835d032e240c00a806d11aa186c1198379001e14fc5d58831133a183c0ba822d03fe009200ac06d04d62352007c0170a4608cc4e280e7002a093c00784e6804f005c3d7894100da235431280230cae2534495887900ae023c11d822f0a1e10a41db802709fa1a4c2598288811f01b446a86250e09009e2878b68804b) (ReplayFast.packedGroup 6 0x15c0a082770a26154400d8cd080af230c00580e9007223844728aff0e7a1d0c4cb871b0a2e015c30e826b12fa2b6450384ab05da08bc11d805102ed01c61c486e50dce15c40e940398072043c475803511ca0e34005403985b2051400580330236084c321810311de174c01c88eb0a1202ac47280a905b634bc4614039807223c416c8145001604ac038410385b200e447880330426002c0e9820b0c7623741d68c0f11d607dc09688e50206286a109c03911e20b640a2800b08462a4c47586cd11b9074e3308730825b199c09640a985b20d6c461823d007223c40a2800b0256074c475807184260aea01cc2d9028a00e405486bd00e223943168627118623bc0a283c880e300e416c814501521af4308800b00e2230c31488ef0ca2174c01986bf0cf20e6c21485ad0a62200c251858d134626fc11440a9806a239416c86190852043c47584bf0a060f04005885900661afc33c811b1842380427980f10b3a1cf41378275015100e616c800b06b6230c01c80350286239201cc03902070b641ad88c300e3050c005403985b20d6c461800b025623941358071028200cc47586bf023614240788cb70d1a05bc503801b076a00e2038c2d9028a0d6c46188ef053a00ca005c103079a040c09d807111d6002c47788f30a9e09ec32184690a9e189c2f984bf0a0a372c1fb8cb284f719e435f86d100472a3c418400b820604ec47986bf111a01c4475854f0016230c3288022820700cc144810300e22234005801f11be0d7413d8b970c4e287a13dc40711d623bc25f827b11ba1b2c6e388430ba61caa13dc63b1526122c13d440791de0d744618389040a0f9c18786e50c86133a144c8f3111a052403888eb0016230c00f88df06ba07e435e86110cf209ac14488ef0c4e239421484f30c1e0e960898809044e055c3e080c108b61242144c611118621642ee85d3074a18bc4058803085a1e343b187f7080e1774465805a82070a2447788f1111a002c461810302920f26479829d84d6194431086bf074a355c4ce88050a7e2044422841685132234081814911e2002c46188e110b2186c03a88df06ba07e435e8627006609ac09f88e48207040c47782890c4e11a2144c88d0512287c2344289911a0d7416c4103911a23c40058017118501c64468103053a23c403882d8825b19842f5812d0ada138a038c3c90016230c479841f0296108c1448070883f09ac3088b97074e331c31387f5022223bc61b864315250a7644681030792002c461807511be23cc35f867904d6107c5cb8cdf0c4e211c14e88ee883f23cc1ae86110a46238442c81f9027e239431388ef1aae14fc20f84e2827f19e435f84290c1e2e141ca83b307ca0c3c09f43c98c1a0b62081c88d11e604ec081800b003e0f2446f44618d7e1a3c3a343c9828a1afc29188c30d121fd421d88ef09d21044234413b91e20f244794103820622a406e807511be051431c88f2801723cc005862911de174c31688e50c220d7c00f867911be2e5c0fc814508c223ac5f8846711e2194435f8b7502760c3c58e44678ba6000c46e86cb097e2d8a230c145029223bc472869111e20a6e0a5846080170d7c233800b11e60f241618b9680170d7c23388f108e223cc35f800b11d6148c1fa84690b2601a432886790c2633b42518450801723cc1af854f0d7e002c3288d5711ca1b441318069106e0a6c3fc8c5088e323bc478835f08ce00cc00f88df08e2183436088ea88e300cc2c983f508d21aac1d18069169223ac22883f70a9e12fc28284a3171111a65cb88f288cf052435e83cd828a0b62109c88d00ea237c1be838911ba22a447980e9079901d600f88f280e323bc3218c370ffe1e044d888ee805b01d4038802c8403036c109820107c9080e30a82028427084c06d83e4815f10a433c86f91092211c3e087b109f21a94057446595061b7222dc58d001d115e29780f514ed00c6018815888ab199c330801088870ce46d4444191821b0445f417f83f205fc0ac443d8ba618546f444319bde25b2215cba51181109e03481ef02ad0f165e48806874f164c5f541f3898e047c27d40b1816207cc2da42f5911e222417a84b6866b0cd41e242df8a4225ca09ac25508c902c62da80b10b6102a609a80a9026d0a9632e83a6854308ec0768348852f0cdc314835b04a60b7c3428296852b051415240b786f2109419b8b71009e02dc05e82dd0d0a0a5211fc5130a9e03c411e865105421a2c513404b847e012a1d3c24313cd01460288478867b0e9c19e816704b9108e0a586e28843114423e844e883f110411144178cf2317434a83a98b1a128c1144369809e0dba1b3c20b035e20ba18ec1af0dc50c6e33c89eb18490b6e31680350d79057e0af816107b509ee337846904f50b1e0e082c685a71b144d742c7860a011a162c1490d7a0514153c915003e258a13bc89d03c62f5c286827682eb155c0ba42a586f210941ef8213009d07de103897281cb03a416d407380e62454359829880e70b4c33488df00e60394448835f118e186c20f40e585a601cc3338661181207dc48784c906062aa4586820b01c907de2848aa90036273c08d8777145e098418d40f7868e1ddc4cb8c9f161a2cb414789cf075202a605481f681cb1ddc1308af7161a0a3c2c6803503a208ca039c4c906060b4c3338661181214b433488df0c86)))) (q (q (q (ReplayFast.packedGroup 6 0x49c5ef42af855e002a10ec5510b260dda001c00304390be617c82fb06a10b760dd835285270b7400541b98d8e1eea0acc11b111103561cb8a98814f0e1c0dc80a70015016e0ab80d502b1006613584db047a202c3c0878d0ec62ce400c805a82ef190c33481770d2d06e61c389b9001500e64d1803882ef0c7c00541638dfa058a0afc15f02c7224400f88a482bf038c1d48035021e225c44e817711420f341c483871112002c5eb815f0dc614fc0d7841b0f9e058c3c08629069608dc445415f81c605dc45083cd06fa223c1d4810f113a0e244448bd7070e002c01a88970a06199c3308aab0a5a0a4c2148619097e2134130899d09fa047c18584d70f9e1f2c3e487810e6e0d2c21b8241094e09843c784bf109a224c2148491066a13f40dc8443075a057a0bbc0e302ee0a140bb83a9021e00d444b80e3113a1b9c1c4824311122f5c21941778752043c44e8035112e0ff425f850301c614fc26981f702ed0ea607183c90dce038c1e483cd1142065c0a583a9111205b40058bd71bb90f363738dfd07510f26071838906fa0e1c444888f00160f2450d88a50c220eb433c83cd1bba228416c8627111634dc44b43cd81ba2f5c0a584e687930e1c005837d111e0d6c445826b0c36061c3ac8997156a22921d8c785130630421d4c20b035e2aaa1c1cc3900150afe4b5862911b107be0f782be84a718ac129865e86f3082c55141378236142409b42b992da0aae00f8918843308644444281872a0eb46fd83de84db196466d424f8c4a24fa106c24f0015010e18f8237015609ac155403187ea24cc440814512de37bc2c9894500620474451811b015a14342ed89610e7a147c5ea8411009227bc02140ad83260ecc1da811b0b2619e42828af70bb6275439e87e7108a320c05683d919bd0476316852b169201a4207845104b60834165811d050100c64a2862d12d609b44b082b90a5601a401884510842096a15cc2b9114509b64a2837904da228a1bcc51f0c5a2d24034840d08a2096c10682cb01fa0a021bbc7290a5d0ae6499888103db03c42c984bf0a26064c08d8af700362c341da8c2b0fae27541a484d719020f5c62a81ed0f7a21142ef82b884db2514316896b1266220428f86bd028a14340c9811b0b260ed41d98c070bb609b439e87770fce02b43818382869f251430886fd006609ac4a28679198e04441be892312b6190c18f845280bf017c48789450dfa09ac5f58759030e1a0400581a912b50d161ad86bd0a460b0c1c9893e8143094c00540838106028412f433d8292055c113800f088e1af219ac5d90bad0cce1d68aa685bf0df403842d986b61b8215bc5f900150a7636583ad156a276437c4297852e002a144c54f0da1099e1da826706a90a16537800a82ef1f2c4c8834c80a30de4005404b869e0144025817684f71afc41b8815108a1b4434a86f10a7e0ea20fec09103fa072c11342778c861954062caa1001500c62288a35089e0314018426f8236102a012c2df004a286211dc3e107ce2ecc0e48301008d08be32886c5078209e42e98613045e1d1c4188839133a27843de80330cf21bcc639803f07620292054c145015108be0198229875a119204fc8bd013e2302109c3870ff6002a0fbc6430caa1b940e9c3870015027e0e988bf03ee1b2c2e986fd0736200c3fb872b1bea12fc00588b9070e027a0fbc6fd06b622cc08282db11120766602803283a7184c3288987106e1fe40e98df50015074e1e088c1058219444c388390f7a20c44f0878f10a209e40da8c73037f19e4052409f8dce05b404f41a986f20e1c48341a38b2224c20c7c2fb0871057e36583650346057a0a7c51f037d00ae015810c827704ec005891507121b3c6db87fb12be1b9c20e86e50ae2076209dc00b0276053c1c4810f05321fec48c414f8712063a09dc13b0dfa2a1a09dc13b0016053c48c858304e212bc303414f8b061b9c35582988277038c4fd4003866a000a096c5e313260d1a081c0c703ed02ce60881a880431ad41a240198032008414240a58d2e029434a40a981ce0f9a052c0b307a501c606d82ba8073157c01c40578ca2029201cc7570d3635fc196400b80ae23c401c800b05b201c4479844b115101c603886ad015102ae30d8bac815300e405488c308d2015c478800b007202ac03a88ea815723cc01c800b0a3e104c0c98c05072a04441bd88b106de0cf43f182b7066502a6479800b025609e405488eb02060fd409980aa820723cc02b88f1011e23ba055cb97007102962f086210fee02942f482310e06102203ac51300e901c602b88f10072002c286811b00e223ac03ac01b06ed01c603a88df01560d6c461807111ca015c478800b02560504477826b08761cfc1aa40ab80e2239408188ef0c4e02aa081c103118600e4005850d0066046c1358c06820701c4472862d01571af428f88eb0153015c47880390016238442c80ef11e50296328862513061fdc4d185e10462123462b860b07a101c621684690071015e16c80711152015c367813b07120d6c0a788f3072a00e40058d890149015e03888a90016015c47786cf027600e446187c7014b2a1c4754071801603a4052803880af1b3c09d8039001601c445481e300ae18a40198b570a06046c0748a09072a0eb4088863b06fa2a4c5d081d280af002c367813b00e222a401c812b01d2) (ReplayFast.packedGroup 6 0x16416182d91bb203f4165830b0b1a317442189a30daa14fc2718e07044504fe09f809f028a00cc46982c305b224fc4af822f0ba60444101824c827f027c0a2835d0d7a07e4019827902fe072c49f892710ea0d7435e861104d604fa0e5c0330c4e023c4af417f828a0d7435e861103f200cc35f867900de05fc2238223001e14fc0aac58d02aa31720bfc1f900b6055c09481cb039208cc00783e50a7e128c1878bab13da1a72037c14506ba1af40fc862f158205fc07e806f02ae04a404881fd061501be03780910182088c00782070b4505fe0fc817f09ce01bc10380910182168c007409f84aa027a15ec01f07fd027e04f8033003e24541ae86bd08c2257c313814c85770b646fa895e813f1b3c019868306ba095404f82bb07ea04740a642bb803e09e443a86bf12be0e7c0808831106e20e44ce89e10ff21ef433c86130ba631746fa89790b2e029204fc0330d9e1a0c12a809f0222234c1ae8a7b16ca00941bd82050c361afc51e846d04d6212c1ca876307ba0dc40c381670231027e0198255029a09543678683057600cc1d6822f08ca027c4af42bb8066095435f88d3052b0eb4236427d8182096a12ac0330d7e095436a8a7b0065095629f855719fa0092129c353004909361ad8294842711bc01241ff834e00920f0c9a300ed07762ae80f508b100e64c1803881cf039c01241af835e0b5207ccb2d114503be17c869705d60bb41a840b181b6108a04fc33704a501de18481dd03c235fc58b832c804b230403b801f115a19e404f88a70c3602c401288bf04d603bc1d388bd102205dc5498cc7022101de460801f115a02c401288bf01f201dc45c827d021e138c50d84e700e2108c06e81d30bd6377445e407781f2009445f88c1003e22b433c809f114e186c0588077029207e450d826b01de22f431388b3166a056627983a5015503be1358d2503ee271a058c025117e1bf412a40259182009445e809f011e229a012c8c10cf21afc00f80ef0256027c453861b10a209ac34681590856164c66f83a70c4e212c42387e710621e343d88025081602ac45c84ef0242153c0584159813e229c135801f115a186c07c88af10a205240a281f90d7a04fc31388b281df095404f88a701de0564313844282b3051407c809f114e1af401a844281df027c07788b9028210aa077c8c101de222207cc07706ba095203bc09f114e110c460809f114e03e445f808f117a189c13588890282056445c8509003634bc0b780f100ed03e604f88a704d619e400f88ad11121bf407c81ff117a050400588b902b208dc0b741ff8dfa10b404f88a7086e084c15d88b881f3007c45686fd085a19e404f88a7198e22ac549863b0c8603e445e8437134205b45bc40f99112027c4578851028207fa04fc09f06b6095204fc25501f222f404f88ab049a0a5432a88c1028a0b6c459839b10061fdc1c74295866e0a52126c8c1174a03e445e824d0ca218b446086bf0cf211e466f830f1086211c3fb87b11afa34e45ef424d8c5a03e404f88ab115e214445f8a1b0dfa000c019851f111207fe05688b881f322bc4288629049a0954460800703fe0af445c88bf085628ec0568888800f0d6c314814505b60b640878b291442001c07c42bd83fe0af445c41ff849a07fc21542bd8d9e1102126c24d04ab22b400f88c0849b18a442883c106b62304126811104aa22fc50d82bd0292043c44480f711710af61ad867914361b2c5d28cdf1476147c4258889057a22e212ac47d118109361268255102e028400f88ad02e211f445f417195260df40b8845488fb028411686bf04d911e635f86511a4111de4b5895f0d8225b202bc23d00ad09161228aa888eb144c00d852e872309841c840ef90a222bc07744738efe1f342974005800a01bc02d40198c2e0062238c15f114510f6445807511b110de30b80cf109a006216bc43d0ffa1ecc3fa826107fa10a416b8507097e12440a484370b4e18f2234c8f91141119e37388351bfa082c604445b921e1bf44a244538c4e2bca042c1e3010a339412c44398872228a221c8b30286222221cc143128910d608c81cd067903ce25f80f285e71944179441d883a17d2005ca290015094e129800a85030a0400542c1858210d209dc2c1027506a60d4800a85ab0b540054295852a002a05bc0b700150bde16082f6802b00540054027804e002a0b9c1730015032e065800a82db05b400541f583ea002a212c425001510ce2a5800a83230b040c84131858204c21b6c36d001506c60d8800a8437086c0054421891e002a030c0610015107e326800a80a7014c00544198832002a05ac0b5001510762f7800a882f26a400544139782002a206c89b001505c6160817088132dc400541398272002a203c82b00150f5e357800a8233046400543d1977e002a1e6cb8100150f26572800a87532bf4005407d80fa002a03dc07b00150b26164800a859b0b3400542b5856a002a1cbc66500150e2e331800a85a30b44005407f80fe002a158c2b100150e1e1c5800a866f0cdc005434185820d02171c2e300150b86170800a8103020400543858cd6002a1c0c66d00150b96172800a86ff19a400543778702002a128c2510015092e125800a84af095c005433b8676002a1a9c38500150cd61bf800a86170524007823308fe12ea07bc0f101ed0bee31d8110824f)) (q (ReplayFast.packedGroup 6 0x10bc05c853f010d016637e835d152618ec01386430a7e0c7c34f881b0b61010e0a48033005214ac30d86cf1bde164c02f4037805200140a4852b00661b040f84003800a052429581a7029200cc014835706ba14ac264867900b218a40c286ab144208b40508043000604442cd80371096056c3c0834b01ba03d401282050712346c0984043829214ac6f78345128900de365859b075a2f14425400580521324019801f000a00dc15c862700c601bc34186ad07ea010c463818500d211440f481e5038a076c213805b0252036440c809b0a7a0a2c54083410865010e019801f00521324031891b0d7e017423680d5176223d4012833500c2010a029c777106201da021c19900a6206407d8169033e0dd4108804280df00cc00f80290992018c48d86bf0586231c5d88cc700ba11b401288f5072a018419a80530385018e313830300e6287a01bc005005200cc1ae8037028a287c16d86110c4e235c031896b04d601b405381f907c20f9c141830105ee07bc023406d83a605b40d783790dcd018e1ae8145143e189c16d88d703f201ba01bc0330052001401b892f10fa0d7403681110122009410280628123164c28286790a5e08740f387c50f92075c4f087eb19be2af464183b307b101b6019802909921b2c23b83ad08da041446b406380c60eec1dc8a9d1ab500de1ae862707ea28ec33c811d006e23642c9826b0c360a745f581110eb21f140c3852f004a0814030805300c62bb441183bb0772107a01bc679006d018e1bd88b107ba0ab41bd825d06d2059c17e8046806f153c35f8dcb097e14142c987c914222e4c26940058066001401b86bf005219e4036801f12320d740a286bd0c5e28544a184bf0a0e10a4610858d0616018c02d82ca80db00a4048850700d902460148033003e243c1ae81f9028a0b6403788cc80db00cc33c86bf00521864048853f0aba00940cc806d06ba051416c82230466128c2c681fd0b4633b422e86590976009c1e4406d805202442ae8025033214fc019801f10c2242c30c86790d7e12fc214806d1842231c2c6862903962b9c11c4091806600a435f84c9003e0244485886100da231c3148185144208b413680a080db10a433c85bb00d9024601986bf02aa05140fc835d0616003c04880c11ab501be35f846d1762331c1ca8025171e0442036c4bf0cf21afc0558803100a268c3958845195a176403640438366101a01bc029072600160198037000a010c1ae8a1b034e1bf416c80591bde0d3a02ccdef1199010e002803b857a00ca002c037005200cc00f80e3000a242c430890f0572119c03986bd0c3219e43148429118e02ac2008cfb101608dc06a8781016623d2002c03701c600a401981f9000a000c16c811112861b2c1d68507015e16341858bb315a500161ae81f91436038c317800b0076010c094805b000a05c404980bf17660802021c09b03920bdc100403b83f2089c0ab8093017e08041f3837d176500de0148033003e246c4b5894506ba186433c8037028a07e435e82d9057e10a41358158806f07c401940298086027c019803b01fa177402c8029003e246c1ae842d0a46087a014c025007610b40218523006e09e4019801f013e016448d806f06ba24cc44080fd0c4605342ee8b3901ba00a20a6c50b0eee1dfc3be89e10fde1ef4202405981fa177401d842d008600dc13c80330a4618bc02c86ad06ba0af414d40598a46016450d82bc81fb00ec21680430a4600dc13c809f01fa01bc6f780328077010c2918037013e00ec07e835d029a25144b584110c4e130c1fa86bd089a1124227827d028905361ae85230dfa286c308814d0c4e0d3a0a6c16503a605b437388350ada2a8a07ec033003e246c14c82b8807700dc019812b0ba619e4697803b0031010e01b809f0066007c095887512c22454021842d1476189c33c801912bd010e04f8033003e36dc4b08037049e24fc00f891506ba09e46f78429058a18bc021800a806f027c019801f006e25846db891511a60d74082893f1bde05240fc82d912be0e6c40187f7057602d619b81d307cd00de04f8033003e148c01b891b118e0a6408282bd00b3148c071829a806f00cc04f835d006e016446c814d02fe0b0c19b894507ce37bc0fc405986ba148c37e8071106a1b9c372856d0376041416c8059005203f40d480b5078906ee63281bb07f60e5c3fd88d6806f0d740198523006e286c0e9837d022219e436581a9075a06ec31388d70ba637d43fa899d13c217b458f84f10df106ee2918033119a37bc03741a986ba148c37e810505b200a414d80dd1bba069e2188942806f0d74019809f0a46236433c814d03521b2c1d6817f0c1a0b0c16c82bf128a00a46f7839b01fa07e440282cb108a00dc185417f86ba027c018414d91b20d7401888d90c1a0b0c15f8547128904fe1618944813f00cc04f852b0a4605340a4409f8066007c04f813f122a05fc0d38cfc82ff00cc00f86bf02fe24643288101106220dc41c899d13c21fe43de8017003e218433c85d30c26317408a8df5031e02960dd80a482ff00cc00f886112161afc0bf88c70c520e8c33c890f0c3210a40e58ab719ba20c425984a7133a2784148806c8397190c32c80a10be905fe019801f004a218448586bf00721e14401884318ba102c27b80aa827f00cc04f86bf06ba05140fc813f02fe) (ReplayFast.packedGroup 6 0x9a42584059808a231c02c805d0092246431384c912162184039830300c600cc35e8891015a00d202cc05911ea01144638cc70065016602489190992016402d83030841016e48d8aeb00650166024891901c2189c053805900b604c41ba82b11031016605380491232189c02288c7023a086c077803306e20dd41ca830512fa29ac02c40ef88662be460440e184ae114a02dc43301aa016c40c409d823a086a032c679006501260c68045019e231a022c045121e063c48c83a1031901160198049031e24644858861008a246c08281ed11210116024818f1232242c43086cf0a9e194435f86830da20b0c418883d106e20e441d8891132e27843c087c90ff21ef43f780f10a260d240228c55141a331404e80e10bbe03bc194405982d601641de4049831e2464000889101e201946ee804901e203cc019801b19a203ec29f891b06ee1b9a079c4c90606253c575891a80cb174c47a80330d960eb40794049806a000444880f10c5a063c48c890b097e142400d8afb07ee174c1fa844f009204dc39e872500ca00ca0c7c3c7000222440c7891b01c601cc16d838d121d063e0c780330c5206460e58ab6831f00041678890831b0004448418b8b1a12420bcc179042900960ce8024831306840124185833e00920bfc387004905c60d9802482d70844012416983f6009203ec07d0049059e0cd802480ff01fc0124107820e00920b0c18900490566104802482af081401241558b0600920a9c37b004905361c4802481ff03fc01240818102009209fc581004904ee2c28024826305ac012412b831a0092094c1670049049e0c58024823b05a40124057847e015a07bc22501ed01b606d806c81fb141410e40fb8d7e0bca00dc50900350366112819081ab083420e40cb850a0a9a028c0510849030e0e98adc817f08946db40bb8176120a05cc98303c102ce15a8372815315fc16a40a7866a009204fc0e901e204ec012409b81d21c9a048c20709cd022e0d2802481130ec440f408780a20dba03bc02506a6067a037c6bf046e09b2034c571004901862b78024804300841a3405f866e0f7202dc415056d00161b18365055205840024059837a274a02ac977120900f60a583668063032c1288292805309441b64027803e231a002c33f0ed5000e01281970dcd00060138111000200140718003005200cc018803d032e009407a805506ba07e40e983e703aa0f2411d8337067900f60198029000600040028027022200c4071803d0dce0e1c01280f500ab19e400f82ff121e030c16188c6807b038c0a4835d03f2074c14182328063174c6fa87f5097e17b2013c001000a038c01980290006007c13b802700621ffc3c0803d151a009407a8dda807b000c1218029032e009407a834a8063090c6be402781c607d4062820b0bca00661ae8026800b00cc33c80030c26174c00080290992007c00286c70d961b24088830304ee00640fa853f006208f41238235007a200c4ce8805131e1fdc408884507d6178c3db8697080612d419c8775065e022404583db07e616ac606403d800600cc00f80290992000400286cb02221b1c364830304ee00640fa853f0d46184c33c85d50ba600fc0188235048e164c2828d4908060f6c60687c504c207ca018c6790c26174c6be81950fea1ff43fc899d13c21fbc40a803f0baa217c3db84c5096a12a42cb8399035a14142da40198cf2184c6fa81270996181c3fa803d062a0c942548261133a278458f85d50bfe13141cc81b70a0a2ab2002c5d3051a211425f872e8003000c0148033003e000400286bf0ca20a244188837107226744f087f90f7a174c30986791bea10ec01f8c5d022a1edc34b8597031e12d41e940058066000400285c3003218b40f84019803e246c1ae80310d7900160198003000a10b446c8881025619e400c400591b224cc4408001006600a40018945053e1eb4310851107fa12bc21f80550fd21e14002867d0cee016419883b7062d016616e81ab17e9001614f87ad0c4214441fe84af087e210c4098785047a08ac53981a30c8a194c13f8319076a0d42000c0330006007c0a4805912360d740a286bd0002236444085dd025619e4317842d0031000601980290006007c02c891b000a0d740a2802702221b2c0a486bd0c2207e44998881066e0b6c1e483e707ca0a044a285d30cf20c2c56e83fd0b1a073407a86f9008e2944425884305ce091c11a87950fee330c199834d0c6e000202cc0050066000c02c805b028a009c088822f028a009c0888033000619444c388310f1e27840da8c7310721ef40a486bd03f200a402f802506a60f2405483e1047610d202fc6110ca2007c0ee823d10aa06fa02dc0330006001402c80030066040441e8781029200a400f89b1118e017c316806900c208b412582510696026407a803700b50186193830f0ac9017e0198003020220dc328800300521fe4019801f069a243a02cc01f06be0d74021c017118d0016001803302a6001201bc19900490016019801f12360d740a481450d7a184400180290486195433c89a105ae04fc46c4003800609e4014800506ae0d740a4852b0a0600cc01b86fd0086250c48684af0b260164088805f03a605b423d871d085e009429f87b50dd20e04551405f8d96164c36784c91722115c012820507121ed41f383e105ee0e5418086f5008e))) (q (q (ReplayFast.packedGroup 6 0x204440e8813132e1e040798adf0aa6015a07dc613006d03ce4d187f715dd03be1ae835b1115038e2e987850f121fdc38d87b1073a30d2070c0b711450376034882e812305a404840d98566225a036c38100d903260bf86e509b21b9a05cc04318b6022a054c0e702a60f8a03bc6c513061e444d1834706ca1b6406e815b02fa14fc03b40a781ce094c1f140a58ca2005c4c38087859e234a03ac20b18c901b61cb8c6480c302040c44055844a003a01bc05500da25ac01b80330002112c450403780ea00cc02a800100c200dc4504083828a0d6c16d407580ea00cc155833700aa05141ad8281000216cc450407591ae01b44b58055125e21f401c80010f0a09bc450405580ea01b44b580330d7e0154347806080eb00cc02a807503fe018441e8781068e037408784e680eb000445080550066257c5548989106e01860368dd112d50156112805480b3029c1b840558002228402a80831209015602c80751232094c02a83d502b205a402382af06e604ac0b086ab09cd015603a805b019201d448c82530152015405280b9030a045c0988aa280ab246412980750152018455182b5010e0004450803300aa0e540c9405981c2241448c805902ae0362070c91900b205640b48047006601d41298055009e0abc1b9812b02c2139c28f8e0a80b30164482800101b32284041c033180a015202cc91900b201441ad80d911ad016648c825307c6020c08c82b100b10366036896b0066021635f8084810701d448c825307c60294030813f02322a8c09480b280e701f404580250262047412f83d100e6020a03ac0011142257c03a805481070ac4041407580da01d44b540a5814a032607f8107101902e612980b9009d00ee094803a814b029c0c2808b023a029205cc07d0086022c098811d020e05cc406405580aa00cc0a282aa80ab02e415c890501ce0324000810f03fe2284119858d006611ec4ec80548193257c43e800101ee228205cc225123201b44b580330d7e093446b807b010b0e54236407b814e039c1f1807b023101b615c86fd00da0df448280c9000222840a681e301d21434042406d80da24140648001114203644af850d0dce055407481e3010b0c841d6803280db032400088a1010a0d6c06c895f0a1a02e403682c107820114109848b01d2078c55183210c7e0e541f083df04920dca06cc0c9000211a2064c001114202141ad82db128603241c6895e8193043c14d40c58a7e02de078815c8137074c05b82d10a71021604288d700da000445089e3018a026c0a640c591ae2284234895f0136030e0aa86e68137026c3be871b0181021646b806d063e00045c88085029618ec482803313c60c1a042c8d7028e278c6a5406d83a602e41cb838115461f444af806d0e3a0212060c26b030d02e600086e30a7e1b9405c895f029a0a8c45040b991422a4c48281d9016102a609f80810115029603f880c8123056402340858dca1b9c41a839700d22a8a03dc0a702520dc203cc10f012101ce03d848b08fe03241724067818601f403f804f0826208c08e825c80cb04744114049838e168a022c63b0089010e03e8188807706241668372806f0f2c41e400f8086246400782a70002224401d88c7006e10444cd4037806e019201dc0011122010c48c8037008a246c024800f054e18a4019803b03962b1415940378002224403388c70086246401b899a80cf03740218919008a246c3148347131220dc0c880328077085c273803b03fd0196024800f09d20a9a02ec44f0892019c12d40438066184c022891b00860a9413c86510ba6218435f805d00c719e44188839133a27843de897918ba029408a405d808a2adc48d4043808a010c48d405b814e0ac40b9813106e9016609483728093003c2a682a6808b003c153803300b216dc00782a7053200cc02c8919000222440228243007607640c988f5072a01241bb837106de02a4098840680b3003c153810f0296038c14c89190c26174c27184e708460fdc06e8643025901163fd805b0ba6184c02e8c0b001e0a9c02c88c7000222446f7850d0b26046c48785db0e7a1fd40228d7d02aa2d6202ec00f054e1b7c47d405b800222442e9861300b6179406281d911e9016e00782a70ada23ea02cc23d00b601644c18001112203a41a4405b80b630dc3ff8781001e0a9c0aa823d00ba1bac03186e70bca1aac091406380b630dc3ff878100ba003c1538155168e09c202ec9b702fd016e00782a702aa190c32a817f0dd50166032880309b5012600782a70a3e01240008891001e0a9c01984e70a1a164c06e811b04b2014e2ed873c809314fc0198001112203a40424045820a13fc4484037801e0a9c31384110a3e288c03c84e8801f012448c8045118e132402c890f001e0c0c000889101e2145402984bf006d014e11b8d8f01b100de1bf8b9f0dc5003e02c890f008a231c48588611236014c48d805900b6268c4878045118e242c43084bf0852141c00786790d7e1a342dd8c21195a2ee4395400f921e141c25f8275008a231c0a18891006e186c13584291a82048408f811300b6263c4c1890b10c2253c007818b0fb61f5c3b187b1050e09a458b8312801f0524007830b0466030429f815101ba106a02dc045118e243c4018429015600ca029c511085212bc30d854f075e0fe425f8da100a602e44ce87ad0522) (ReplayFast.packedGroup 6 0x13c095406782aa05fc0334097806e11aa003c15302620622001c0070005024e0508002811f04e4001408982ee000a005c00b000501f614b800280e31034001406d81aa000a033c3830005019616c800280c737f4001405b8206000a00ac0150005015e09a800280a7028c001404b8282000a023c1330005010e20c8002807f26cc001403d8716000a01bc661000500c61c28002804f199c001401f8bf6000a00cc40f0005005e2088002801f18ac00140058c4e000e002800f000600c444e4003800a009c0198123000602d401b823d02ea02fc07f801913620ba4088400f806603fc0918001001e005c0138033000600dc11e8175114603a4222400f806603fc0008123001e005e37e81d30fa205b400b80311555005e01980ff02460e042bf83a8801f00dc30980330006174c00f8027024600c400b800f0d7e2d943288062806300cc0018027005314342c984ff0236014a013c03301fe00140918027124e0004014825302aa3052014c8930066000c1f883ef07da24cc35f872b0fa625ea013c03d0052009c01880fb007e190c01983ad000600dc612831b109612d43c0878d0e06023201fc0290246009c0aa83a88063055417d4029807a000c019804300ae00fc46c80d106b6048c19b825300ce047c1e680fd006205a40ac83d5008e0abc014806506e500c6091833704a60f341ad804b07ba009409e83bb023a0dac0188096807f015c1e080370ba6184c02d8adf19ee00fa02dc033006e184c32885d30d7e048c04d405780e200f2028c25302d2056408c804f008e0abc08982e08097048c02d808b0a3e0c8c2754043800a000c019803710ea258405a86bf0ca208f431081050d1a1a8402185430aa6012c02b82a1167217843c2875b108602ec1b0826704ca04bc4d2404b800600cc01b87770efa27844c883ab18ae0ce2021c0330d7e1a3401b8621047a194403686d101e6037c07688370f0a1d6c3fc836104ce08c4025403d807a0f0402180011146000c01986bf006e21342e98123011e194430980630da2261c29f82f51bde1a1c44b4043800a25840018033006e023c05a403d8246094c013800102c6030a013c6cf000a048c05f80cb02da0252010c07d009d003e000884c800b132400780f5000600dc002809308e62ce2007c00f006e000c26480050f8e024a007c1230066132400f800f0042009c0018005198e024a013c6fd02da094c08886e700320862010c005002f00044514005806e001400180330d7e194414488370ff210ea002c4c9016a000e0918033004e007c0078003028a00144b080cb02da00f2002c003004e048c019801f001e0e7c00b88d3049a24044c38831107a1e040104003800200cc013801f0006003c0a28123000a094c0738045011200bc29f8043002f005c01b4043816e222a017c0e700a2094c05283cf009e01f402180b901160dac0178292814b039c01d80a68113048c0198027003e003c002825301ce05140228003006e04440478037014a222a036c0330d7e00dc32888288077094c01d8118800711c40918033003e003c078800501ce094c01b8145008a01b45338b390eee0984001894501c200d429f81eb0465000e0a28253000501b606488d8808b0cdc066400580662bac01b8471000a033c019801f001e048c044824d11b201b41058044811300cc00f800f0246093454988d8800b0444044803713621ddc3be8991186e00cc3658c750f1e0012044c0370112157407a865105a502260198037003e003c23880eb15521dfc3e680e31a020372002c0370ca6191401986cb02460eb4044833305e2001206ec1230066007c06e800e81c703ac46c80830eaa251206ec1d301b61b9a05dc033006e0f6c38381b918a60cac1ac40278002009a002c2210009009e01380370c4200dc013823d0176194452a40bb88e2009c038c037047a038c1374027806601c401380010175016e02d80dc817700dc0388123020223643288033111602ec063814501f6174c33c80f904f607fc3fc8182817701c44458123020223640a2810f01f201260ff825301ce088c11980bb031214ec024410183a6036c0a587d100da1ba2038c03300e203fe00f800e80e3020c03840f9806e00cc15989ab0201037604584e5030a01fc08e810a80e30004019801f0246037400780f903a601c207cc123049a04440198037128a0eb410780f881fb03fc083882281bb003c0918033006e0404418883d0f020934010c99715be27843c78033024604443398020817b0abc18640b581260e4c019812310ea00dc32886bf003e174c309809b80c61d1a049c0010066007c007812301262364469888b0dfa03240f180fc812700040498961114600cc499888103da00da049c033003e003c1ad8123006e1bf420480b502da07440e08093113a032c29f809502f2026c59287ed0f7a07dc6ba409b8066007c04d409582760372049c033003e003c1ad81230dfa102405a81c10cf200dc096817901260efc04d8277095e025204dc35b02461bf405a80bd012610240e083371ace0efc3168a93008a026c177412d86b6048c37e80b508120e540e980370c26174c0198337023e056408882c7184a210c3fb841702ce1b9a095c047055e0dca091c7fb006d04860a2814d0005047e1f383df02b2013a08bc145029228aa089c12706e504163288621047a)) (q (ReplayFast.packedGroup 5 0xaa009c679056606043bb40118ab636b2007ce01127d002e70089448013077c653400781260244018812706d9001600386fd0016001451d800902be0484074800f046e0c7c30d8d4a801f001c00286fd001600240078083006600440908a3b02be03a442a8c110a120a3c08d84bf016e273c1228c0f00361ddc0bd8c810a920074377872501a60c42008c8d30c360592004c033002a001c37e83f5000a28ec004800b0cf200440098237063e186c00c8bd71a95006600386fd000a28ec30d800b046e00540a686e50dce018c41a808900d22aac40980f10e29004e4458855119202b2008c0150e3a001c02b800514761bf40a686e700c620d4034801300222aac1f48799015900560198005000e28ec1fa8009113a143408d85930bb6301439e811100822a4c31d80370129003e00380db004e016c063814b012e02c2003c007002a001404181170066012c5eb801911b2228c4b085090236006c135800e80331afc5d8889d10ea249c4698017823600e43c2840a802b000400380171146005423a8960802f001c00a80330e3a112c44e401587ea0026023851f002e001402e8b9509c5001e0008005000e020c019804b0012228c46c896104d6142400d811b01e2003e697816f045a00fa004c005006a0514041804b0d7a00cc004865900de2adc04380ee8013001401a81450106012c35e803300121afc663846d02220e5403d4009828a03bc42a88d3016e14fc01780f70221001e0198007110224cc45183f5001202b44b04007800e1afc33c865900461b4a004c005002e147c023805d08ba117c09f814e800f001c451800f12c224cc44080ac800f001c048800f04a600240128cc70222014401882af007a04c40938071094209cc00c400982d20464129800506b6024c03e81b10c86098c3428293024e00c408889871062265c40f4007808602140218cc7022209e4010800f04a600141fa801f000e2e545d0825e800f003c1298005007600540038009021a0f5c08e8060800f035c003403b80e60614045811d026201fc036806b0131008635f800f04a600144a3801f052a044200fc253023200ec094802106e6049416481cf0a6e007a021c00f0086009621e88d28043094c01280210102097a021c6bf04a600141ad809300fa00ac1e18643072a013c08a811100ee210a007c005002e147c1fa8047001e0172015c35b00bd001e0988153000e00ac0c2403182a6026a00cc15902d2024402781190179003e049800f00620062004c043001101662c68aae804f009c18e405381b6002a01dc33b009e00ea010c253026201640108024803f014c12f40198032007a04dc15902d2) (q (ReplayFast.packedGroup 4 0x1c35f86591ba2158c418883d061e27843c08115072a0acc0a280a904520442008c00d000e00540088bd7002611c444e86bf0f05004e0098011800e05140738253008a0044238888b0d7e11b466383950222029c052811902e205ac09480b315550046008814300190046003814504a6039c022801511a603c40088111005e05c40b58c65007a05cc04e82b50fe2023c03f82e2802b00340038145021e019400a801708e2224c426888b0072200c21480aa802f001c0a2810f002a004e009800c802b0014024400d800a001c44b800d002a24fc0a28017128a048406c87770efa1c6c00c87610182233200cc261132e0194281811b181e091425f8b8b06aa1bbc3024017859e374200ac005028a043c032876102ca2332006c005112e001c0298945001a24fc00a855d175620f43c080d8802b00140038897001a24fc0a280e704a601144668cc702220314017400d800a014c4a286bf10d6247c0a2810f00ca2334663846d02220e5400b81ff0149001e6f78007000a225c002891f10d602b449f4007800a00546f78007000a0f0444b891f10d6164c08d850d180a176c0888777106200340f8845b0425001e0028007002b37bc0148896800f001403381f10d7e37bc1298679000a225c0c9811b180a337c1ca811110961e3420588cd000e) (ReplayFast.packedGroup 3 0x1540198001000e004400284711ba201bc41e888b0f022b240014005802a003400880070cf2004c005812101ca0f0404f800511a62154464851518221ddc3bf877d132e1e3c3a28009001e04441d6808d005a0904026870e801f0514013837d0c76018c03a4005800a19e400a8007001a0044009800b028a019428183c1013e000c11683430eee0e4408d800e802b003400386790026002c0908145004e043c0a580b105be00dc088846b0d960eb403c84630212143c02c80ae8017001421c8145000a23640018065045a140c0878961023603c400587770691004e008800d0c32)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2478545 : (runProg 6 (evenMask 217) (s2478545,get4 s2478545 0) p2478545).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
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
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z451 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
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
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z506 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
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
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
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
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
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
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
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
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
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
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1899 := (m.upC 36 1 [32, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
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
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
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
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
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
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3334 := (m.bitC 1 3 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3338 := (m.bitC 1 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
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
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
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
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 2 0 11 0 (by decide))
  have Z3896 := (m.pairC 2 1 11 0 (by decide))
  have Z3897 := (m.pairC 2 0 13 0 (by decide))
  have Z3898 := (m.pairC 2 1 13 0 (by decide))
  have Z3899 := (m.pairC 2 0 19 0 (by decide))
  have Z3900 := (m.pairC 2 1 19 0 (by decide))
  have Z3901 := (m.pairC 2 0 21 0 (by decide))
  have Z3902 := (m.pairC 2 1 21 0 (by decide))
  have Z3907 := (m.pairC 2 0 28 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3912 := (m.pairC 2 0 32 1 (by decide))
  have Z3913 := (m.pairC 2 1 32 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3915 := (m.pairC 2 0 35 0 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
  have Z3918 := (m.pairC 2 0 38 1 (by decide))
  have Z3919 := (m.pairC 2 1 38 0 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
  have Z3921 := (m.pairC 2 0 41 0 (by decide))
  have Z3922 := (m.pairC 2 1 41 0 (by decide))
  have Z3925 := (m.pairC 2 0 47 0 (by decide))
  have Z3926 := (m.pairC 2 1 47 0 (by decide))
  have Z3927 := (m.pairC 2 0 49 0 (by decide))
  have Z3928 := (m.pairC 2 1 49 0 (by decide))
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
  have Z3937 := (m.pairC 2 0 62 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3946 := (m.pairC 11 0 32 0 (by decide))
  have Z3947 := (m.pairC 11 0 32 1 (by decide))
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3949 := (m.pairC 11 0 38 0 (by decide))
  have Z3950 := (m.pairC 11 0 38 1 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3966 := (m.pairC 13 0 32 0 (by decide))
  have Z3967 := (m.pairC 13 0 32 1 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
  have Z3969 := (m.pairC 13 0 38 0 (by decide))
  have Z3970 := (m.pairC 13 0 38 1 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3985 := (m.pairC 19 0 32 0 (by decide))
  have Z3986 := (m.pairC 19 0 32 1 (by decide))
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
  have Z3988 := (m.pairC 19 0 38 0 (by decide))
  have Z3989 := (m.pairC 19 0 38 1 (by decide))
  have Z3990 := (m.pairC 19 0 41 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4003 := (m.pairC 21 0 32 0 (by decide))
  have Z4004 := (m.pairC 21 0 32 1 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4006 := (m.pairC 21 0 38 0 (by decide))
  have Z4007 := (m.pairC 21 0 38 1 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4053 := (m.pairC 28 0 35 0 (by decide))
  have Z4054 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 38 1 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 49 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 38 0 (by decide))
  have Z4069 := (m.pairC 31 0 38 1 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4082 := (m.pairC 32 0 38 1 (by decide))
  have Z4084 := (m.pairC 32 1 38 1 (by decide))
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4086 := (m.pairC 32 1 41 0 (by decide))
  have Z4089 := (m.pairC 32 0 47 0 (by decide))
  have Z4090 := (m.pairC 32 1 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 49 0 (by decide))
  have Z4092 := (m.pairC 32 1 49 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
  have Z4104 := (m.pairC 35 0 38 1 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 38 0 41 0 (by decide))
  have Z4115 := (m.pairC 38 1 41 0 (by decide))
  have Z4118 := (m.pairC 38 0 47 0 (by decide))
  have Z4119 := (m.pairC 38 1 47 0 (by decide))
  have Z4120 := (m.pairC 38 0 49 0 (by decide))
  have Z4121 := (m.pairC 38 1 49 0 (by decide))
  have Z4128 := (m.pairC 38 0 61 0 (by decide))
  have Z4129 := (m.pairC 38 1 61 0 (by decide))
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4147 := (m.pairC 47 0 49 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4156 := (m.pairC 49 0 61 0 (by decide))
  have Z4157 := (m.pairC 49 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h26 h27 h28 h30 h43 h51 h56 h58 h64 h90 h123 h124
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u43 := posOk (f:=f) (i:=43) ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mpr h43)
  have u51 := posOk (f:=f) (i:=51) ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mpr h51)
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
  have u115 := (R u51 Z2594 51)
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
  have u5 := Z3893
  have u69 := Z3894
  have u25 := (R u57 (R u27 (R u26 Z1239 26) 27) 57)
  have good : Claims4 f s2478545 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3784,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z794,Z1728,(R u51 Z2606 51)⟩,⟨⟨Z293,Z3935,Z293,Z293⟩,Z982,(R u101 Z1934 101),Z2821⟩,⟨⟨Z477,Z4056,Z477,Z477⟩,(R u71 Z1163 71),(R (R u43 Z2196 43) u59 59),(R u124 Z3309 124)⟩,⟨Z667,Z1535,Z2373,Z3570⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3835,(R u1 Z43 1),(R u1 Z43 1)⟩,(R u1 Z823 1),Z1761,(R u56 Z2660 56)⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z3954,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,Z1023,(R u101 (R u71 Z2000 71) 101),(R u57 Z2923 57)⟩,⟨⟨(R u43 (R u27 Z512 27) 43),Z4080,(R u43 (R u27 Z512 27) 43),(R u43 (R u27 Z512 27) 43)⟩,Z1196,Z2264,Z3339⟩,⟨Z702,(R u27 Z1559 27),Z2412,Z3617⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3881,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R u26 Z881 26),Z1856,(R (R Z2748 u113 113) u125 125)⟩,⟨⟨(R u71 Z367 71),(R Z3979 u127 127),(R u71 Z367 71),(R u71 Z367 71)⟩,Z1076,(R u57 Z2070 57),(R u57 Z3110 57)⟩,⟨⟨Z583,Z4107,Z583,Z583⟩,(R Z1232 u120 120),Z2330,Z3434⟩,⟨(R u71 Z739 71),Z1606,Z2475,Z3672⟩⟩,⟨⟨⟨Z182,Z3909,Z182,Z182⟩,(R Z916 u90 90),(R u101 Z1895 101),Z2784⟩,⟨⟨Z444,Z4003,Z444,Z444⟩,Z1126,Z2161,Z3204⟩,⟨⟨Z609,Z4138,Z609,Z609⟩,(R (R Z1441 u90 90) u91 91),Z2351,Z3514⟩,⟨Z770,Z1655,Z2560,Z3753⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3791,(R u65 Z23 65),(R u65 Z23 65)⟩,Z798,Z1734,(R (R u51 Z2615 51) u59 59)⟩,⟨⟨(R u7 Z312 7),Z3939,(R u7 Z312 7),(R u7 Z312 7)⟩,(R Z996 u28 28),(R u101 Z1938 101),(R u56 Z2862 56)⟩,⟨⟨(R Z487 u90 90),(R Z4064 u127 127),(R Z487 u90 90),(R Z487 u90 90)⟩,(R u71 Z1174 71),(R u43 Z2227 43),Z3321⟩,⟨Z679,Z1542,Z2377,Z3577⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3854,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u65 Z849 65),(R u51 (R u43 Z1773 43) 51),(R u124 Z2688 124)⟩,⟨⟨(R u7 Z339 7),Z3961,(R u7 Z339 7),(R u7 Z339 7)⟩,(R Z1046 u5 5),(R u56 Z2025 56),(R u124 (R u123 Z3083 123) 124)⟩,⟨⟨(R (R Z545 u91 91) u107 107),Z4086,(R (R Z545 u91 91) u107 107),(R (R Z545 u91 91) u107 107)⟩,(R u56 Z1200 56),(R u124 Z2268 124),Z3372⟩,⟨(R u7 Z707 7),(R u27 Z1564 27),Z2439,Z3632⟩⟩,⟨⟨⟨Z141,Z3885,Z141,Z141⟩,Z887,Z1865,(R u56 Z2757 56)⟩,⟨⟨Z386,Z3985,Z386,Z386⟩,Z1103,Z2117,(R u57 Z3117 57)⟩,⟨⟨Z587,Z4114,Z587,Z587⟩,(R (R (R u26 (R Z1312 u25 25) 26) u28 28) u58 58),Z2336,Z3441⟩,⟨(R u71 Z748 71),(R (R Z1630 u30 30) u64 64),Z2483,Z3710⟩⟩,⟨⟨⟨Z187,Z3914,Z187,Z187⟩,(R u51 Z924 51),(R u101 Z1901 101),Z2797⟩,⟨⟨(R u26 Z452 26),Z4007,(R u26 Z452 26),(R u26 Z452 26)⟩,(R u7 Z1132 7),(R (R Z2167 u105 105) u122 122),(R Z3208 u125 125)⟩,⟨⟨Z631,(R Z4152 u127 127),Z631,Z631⟩,(R Z1473 u25 25),Z2358,Z3522⟩,⟨Z774,Z1659,(R Z2567 u58 58),Z3759⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3826,(R u65 Z32 65),(R u65 Z32 65)⟩,Z803,Z1752,Z2647⟩,⟨⟨(R u71 Z320 71),Z3945,(R u71 Z320 71),(R u71 Z320 71)⟩,Z1011,Z1958,(R u56 Z2872 56)⟩,⟨⟨(R Z492 u90 90),Z4068,(R Z492 u90 90),(R Z492 u90 90)⟩,Z1183,Z2234,Z3327⟩,⟨Z684,(R Z1549 u90 90),Z2385,Z3591⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3873,(R u65 Z70 65),(R u65 Z70 65)⟩,Z868,Z1822,Z2700⟩,⟨⟨(R u7 Z343 7),Z3967,(R u7 Z343 7),(R u7 Z343 7)⟩,Z1054,Z2029,(R u124 (R u123 Z3087 123) 124)⟩,⟨⟨Z551,Z4092,Z551,Z551⟩,Z1209,(R u37 Z2284 37),Z3386⟩,⟨(R u7 Z716 7),Z1569,(R Z2456 u64 64),Z3656⟩⟩,⟨⟨⟨Z158,Z3897,Z158,Z158⟩,Z902,Z1869,(R u56 Z2764 56)⟩,⟨⟨(R u1 Z398 1),Z3989,(R u1 Z398 1),(R u1 Z398 1)⟩,Z1109,Z2135,(R (R Z3179 u58 58) u64 64)⟩,⟨⟨Z594,Z4120,Z594,Z594⟩,(R (R (R u27 (R Z1363 u25 25) 27) u28 28) u59 59),Z2342,Z3456⟩,⟨Z758,Z1639,Z2487,Z3716⟩⟩,⟨⟨⟨Z261,Z3919,Z261,Z261⟩,Z944,(R u37 Z1908 37),(R Z2803 u120 120)⟩,⟨⟨(R u26 Z456 26),Z4015,(R u26 Z456 26),(R u26 Z456 26)⟩,(R u7 Z1141 7),(R u43 Z2181 43),(R (R Z3232 u59 59) u64 64)⟩,⟨Z644,(R (R Z1496 u89 89) u125 125),Z2365,Z3534⟩,⟨Z778,(R u37 (R u1 Z1678 1) 37),Z2586,Z3763⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3830,(R u1 Z37 1),(R u1 Z37 1)⟩,Z809,Z1757,(R u56 (R u51 Z2653 51) 56)⟩,⟨⟨(R u71 Z328 71),Z3949,(R u71 Z328 71),(R u71 Z328 71)⟩,Z1019,(R u37 (R u7 Z1974 7) 37),(R u56 Z2882 56)⟩,⟨⟨(R u27 Z499 27),Z4073,(R u27 Z499 27),(R u27 Z499 27)⟩,(R u56 Z1189 56),Z2260,Z3334⟩,⟨Z690,Z1555,(R u43 Z2394 43),Z3613⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3877,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z877,Z1841,(R u37 Z2712 37)⟩,⟨⟨(R u71 Z363 71),Z3971,(R u71 Z363 71),(R u71 Z363 71)⟩,Z1064,Z2055,(R u124 Z3097 124)⟩,⟨⟨(R Z571 u28 28),(R Z4102 u127 127),(R Z571 u28 28),(R Z571 u28 28)⟩,Z1220,(R u101 Z2311 101),Z3412⟩,⟨(R u7 Z723 7),Z1581,(R Z2460 u64 64),Z3665⟩⟩,⟨⟨⟨Z162,Z3901,Z162,Z162⟩,(R Z911 u90 90),(R u101 Z1889 101),(R u56 Z2768 56)⟩,⟨⟨(R u65 Z424 65),Z3997,(R u65 Z424 65),(R u65 Z424 65)⟩,Z1120,(R Z2142 u58 58),(R (R Z3183 u30 30) u58 58)⟩,⟨⟨Z598,(R Z4130 u127 127),Z598,Z598⟩,Z1437,Z2346,Z3508⟩,⟨Z764,Z1650,(R u57 (R u51 Z2499 51) 57),Z3722⟩⟩,⟨⟨⟨(R Z269 u5 5),Z3925,(R Z269 u5 5),(R Z269 u5 5)⟩,Z970,(R u37 Z1915 37),(R u56 (R u51 Z2811 51) 56)⟩,⟨⟨Z462,Z4052,Z462,Z462⟩,(R u7 Z1148 7),(R (R u43 Z2191 43) u59 59),(R Z3237 u59 59)⟩,⟨Z652,Z1528,Z2369,Z3564⟩,⟨Z785,Z1723,(R (R Z2592 u113 113) u122 122),Z3778⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3786,(R u65 Z19 65),(R u65 Z19 65)⟩,Z795,Z1729,(R u51 Z2607 51)⟩,⟨⟨(R Z295 u69 69),Z3936,(R Z295 u69 69),(R Z295 u69 69)⟩,(R Z992 u28 28),(R u101 Z1935 101),(R u51 Z2824 51)⟩,⟨⟨Z479,Z4058,Z479,Z479⟩,(R u71 Z1167 71),Z2223,(R (R Z3314 u120 120) u127 127)⟩,⟨(R Z675 u30 30),Z1536,Z2374,Z3572⟩⟩,⟨⟨⟨Z61,Z3837,Z61,Z61⟩,(R u1 Z827 1),Z1762,Z2663⟩,⟨⟨Z334,Z3958,Z334,Z334⟩,Z1025,Z2011,(R u57 Z2924 57)⟩,⟨⟨Z520,Z4082,Z520,Z520⟩,(R u56 Z1197 56),(R u124 Z2265 124),Z3341⟩,⟨Z703,(R u27 Z1560 27),(R (R Z2434 u107 107) u127 127),Z3618⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3882,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R u26 Z882 26),Z1857,Z2753⟩,⟨⟨(R u71 Z368 71),Z3980,(R u71 Z368 71),(R u71 Z368 71)⟩,(R Z1097 u30 30),(R u57 Z2074 57),(R u57 Z3111 57)⟩,⟨⟨Z584,Z4108,Z584,Z584⟩,(R (R (R u26 (R Z1309 u25 25) 26) u28 28) u30 30),Z2332,Z3436⟩,⟨(R u71 Z742 71),Z1614,Z2477,Z3696⟩⟩,⟨⟨⟨Z184,Z3910,Z184,Z184⟩,Z917,(R u101 Z1896 101),Z2786⟩,⟨⟨(R u26 Z446 26),Z4004,(R u26 Z446 26),(R u26 Z446 26)⟩,Z1127,(R (R Z2164 u105 105) u122 122),(R (R Z3205 u122 122) u125 125)⟩,⟨⟨(R Z621 u5 5),(R Z4139 u127 127),(R Z621 u5 5),(R Z621 u5 5)⟩,(R (R Z1469 u25 25) u30 30),Z2353,Z3515⟩,⟨Z771,Z1656,(R Z2562 u58 58),Z3756⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3792,(R u65 Z25 65),(R u65 Z25 65)⟩,Z800,Z1735,(R (R u51 Z2616 51) u59 59)⟩,⟨⟨(R u7 Z314 7),Z3940,(R u7 Z314 7),(R u7 Z314 7)⟩,Z1004,(R u101 Z1939 101),(R u56 Z2863 56)⟩,⟨⟨(R Z489 u90 90),Z4065,(R Z489 u90 90),(R Z489 u90 90)⟩,(R u71 Z1175 71),(R u43 Z2228 43),Z3322⟩,⟨Z680,Z1546,Z2379,Z3578⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3861,(R u65 Z66 65),(R u65 Z66 65)⟩,(R (R Z859 u89 89) u113 113),(R (R Z1817 u107 107) u115 115),Z2689⟩,⟨⟨(R u7 Z340 7),Z3964,(R u7 Z340 7),(R u7 Z340 7)⟩,(R Z1049 u5 5),Z2026,(R u124 (R u123 Z3084 123) 124)⟩,⟨⟨Z546,Z4089,Z546,Z546⟩,(R u56 Z1201 56),(R u124 Z2269 124),Z3382⟩,⟨(R u7 Z710 7),(R u27 Z1565 27),Z2440,Z3652⟩⟩,⟨⟨⟨Z155,Z3886,Z155,Z155⟩,Z891,Z1866,Z2758⟩,⟨⟨Z387,Z3986,Z387,Z387⟩,Z1104,Z2124,(R u57 Z3118 57)⟩,⟨⟨Z590,Z4115,Z590,Z590⟩,(R (R (R u26 (R Z1313 u25 25) 26) u30 30) u58 58),Z2339,Z3446⟩,⟨(R u71 Z749 71),(R (R Z1631 u28 28) u64 64),Z2484,Z3712⟩⟩,⟨⟨⟨Z188,Z3915,Z188,Z188⟩,(R u51 (R u27 Z926 27) 51),(R u101 (R Z1904 u69 69) 101),Z2798⟩,⟨⟨Z453,Z4008,Z453,Z453⟩,(R u7 Z1135 7),(R (R Z2168 u105 105) u122 122),(R (R Z3209 u122 122) u125 125)⟩,⟨⟨Z635,Z4156,Z635,Z635⟩,Z1487,Z2359,Z3524⟩,⟨Z775,(R u37 (R u1 Z1666 1) 37),Z2579,Z3760⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3827,(R u65 Z33 65),(R u65 Z33 65)⟩,Z804,Z1753,(R u56 (R u51 Z2648 51) 56)⟩,⟨⟨(R u71 Z321 71),Z3946,(R u71 Z321 71),(R u71 Z321 71)⟩,Z1015,(R u37 (R u7 Z1962 7) 37),(R u56 Z2875 56)⟩,⟨⟨Z493,Z4069,Z493,Z493⟩,Z1184,Z2236,Z3328⟩,⟨Z685,(R Z1552 u90 90),(R u43 Z2388 43),Z3593⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3874,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u26 Z869 26),Z1831,(R u37 Z2703 37)⟩,⟨⟨(R u7 Z344 7),Z3968,(R u7 Z344 7),(R u7 Z344 7)⟩,Z1056,(R u56 Z2030 56),(R u124 (R u123 Z3088 123) 124)⟩,⟨⟨(R Z567 u28 28),Z4099,(R Z567 u28 28),(R Z567 u28 28)⟩,Z1210,(R u37 Z2285 37),Z3388⟩,⟨(R u7 Z719 7),(R u27 Z1571 27),Z2457,Z3658⟩⟩,⟨⟨⟨Z159,Z3898,Z159,Z159⟩,Z903,Z1870,(R u56 Z2765 56)⟩,⟨⟨(R Z410 u25 25),Z3990,(R Z410 u25 25),(R Z410 u25 25)⟩,Z1112,(R Z2138 u58 58),(R (R (R Z3180 u30 30) u58 58) u64 64)⟩,⟨⟨Z595,Z4121,Z595,Z595⟩,(R (R (R u27 (R Z1364 u25 25) 27) u28 28) u59 59),Z2343,Z3469⟩,⟨Z759,Z1641,(R u57 (R u51 Z2490 51) 57),Z3718⟩⟩,⟨⟨⟨Z263,Z3920,Z263,Z263⟩,(R (R Z967 u91 91) u115 115),(R u37 Z1910 37),Z2806⟩,⟨⟨(R u26 Z457 26),(R Z4016 u127 127),(R u26 Z457 26),(R u26 Z457 26)⟩,(R u7 Z1143 7),(R u43 Z2183 43),(R (R Z3233 u59 59) u64 64)⟩,⟨(R Z647 u69 69),(R Z1497 u125 125),Z2366,Z3545⟩,⟨Z779,(R u101 (R u65 Z1692 65) 101),(R (R Z2588 u113 113) u122 122),Z3764⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3831,(R u1 Z38 1),(R u1 Z38 1)⟩,Z811,Z1758,(R u56 (R u51 Z2654 51) 56)⟩,⟨⟨(R u71 Z330 71),Z3950,(R u71 Z330 71),(R u71 Z330 71)⟩,Z1020,(R u101 (R u71 Z1988 71) 101),(R (R u56 Z2883 56) u64 64)⟩,⟨⟨(R u43 (R u27 Z503 27) 43),Z4077,(R u43 (R u27 Z503 27) 43),(R u43 (R u27 Z503 27) 43)⟩,(R u56 Z1191 56),(R u124 Z2261 124),Z3335⟩,⟨Z693,Z1556,(R u43 Z2395 43),Z3614⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3878,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R u26 Z878 26),Z1842,(R u37 Z2716 37)⟩,⟨⟨(R u71 Z364 71),Z3973,(R u71 Z364 71),(R u71 Z364 71)⟩,Z1067,(R Z2060 u120 120),(R u124 Z3098 124)⟩,⟨⟨(R Z572 u28 28),Z4103,(R Z572 u28 28),(R Z572 u28 28)⟩,Z1222,(R u101 Z2317 101),Z3420⟩,⟨(R u7 Z725 7),Z1582,(R Z2461 u64 64),Z3666⟩⟩,⟨⟨⟨Z163,Z3902,Z163,Z163⟩,(R Z912 u90 90),(R u101 Z1890 101),Z2770⟩,⟨⟨(R (R Z436 u89 89) u105 105),(R Z3998 u127 127),(R (R Z436 u89 89) u105 105),(R (R Z436 u89 89) u105 105)⟩,Z1121,(R Z2143 u58 58),(R (R (R Z3184 u30 30) u58 58) u64 64)⟩,⟨⟨Z599,(R Z4131 u127 127),Z599,Z599⟩,(R u124 Z1438 124),Z2347,Z3509⟩,⟨Z765,Z1651,(R u57 (R u51 Z2503 51) 57),Z3724⟩⟩,⟨⟨⟨Z285,Z3926,Z285,Z285⟩,Z971,Z1931,(R u56 (R u51 Z2813 51) 56)⟩,⟨⟨Z467,Z4053,Z467,Z467⟩,(R u7 Z1149 7),(R (R u43 Z2193 43) u59 59),(R u124 Z3302 124)⟩,⟨Z656,Z1529,Z2370,Z3566⟩,⟨Z787,Z1724,(R Z2593 u122 122),Z3780⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3787,(R u65 Z21 65),(R u65 Z21 65)⟩,Z796,Z1731,(R u51 Z2610 51)⟩,⟨⟨(R Z296 u69 69),(R Z3937 u127 127),(R Z296 u69 69),(R Z296 u69 69)⟩,(R Z994 u28 28),(R u101 Z1936 101),(R (R (R Z2853 u115 115) u120 120) u127 127)⟩,⟨⟨Z481,Z4059,Z481,Z481⟩,(R u71 Z1169 71),(R u43 Z2224 43),Z3317⟩,⟨(R Z676 u30 30),Z1540,Z2375,Z3574⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3839,(R u65 Z63 65),(R u65 Z63 65)⟩,(R u65 Z840 65),Z1763,(R u56 Z2666 56)⟩,⟨⟨(R u7 Z335 7),(R Z3959 u127 127),(R u7 Z335 7),(R u7 Z335 7)⟩,Z1028,Z2022,(R u57 Z2926 57)⟩,⟨⟨(R (R Z543 u91 91) u107 107),Z4084,(R (R Z543 u91 91) u107 107),(R (R Z543 u91 91) u107 107)⟩,(R u56 Z1198 56),(R u124 Z2266 124),Z3351⟩,⟨Z704,Z1562,Z2435,Z3619⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3883,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z883,Z1859,(R u56 Z2754 56)⟩,⟨⟨(R u71 Z369 71),Z3983,(R u71 Z369 71),(R u71 Z369 71)⟩,(R Z1098 u30 30),(R u57 (R u43 Z2076 43) 57),(R u57 Z3112 57)⟩,⟨⟨Z585,Z4112,Z585,Z585⟩,(R (R (R (R u26 (R Z1310 u25 25) 26) u28 28) u30 30) u58 58),Z2333,Z3437⟩,⟨(R u71 Z745 71),(R (R (R Z1628 u28 28) u30 30) u64 64),Z2481,Z3707⟩⟩,⟨⟨⟨Z185,Z3912,Z185,Z185⟩,(R u27 Z919 27),(R u101 Z1898 101),Z2788⟩,⟨⟨(R u26 Z450 26),Z4005,(R u26 Z450 26),(R u26 Z450 26)⟩,Z1128,(R Z2165 u105 105),(R (R Z3206 u122 122) u125 125)⟩,⟨⟨(R Z625 u5 5),Z4147,(R Z625 u5 5),(R Z625 u5 5)⟩,(R (R Z1470 u25 25) u30 30),Z2354,Z3519⟩,⟨Z772,Z1657,(R Z2563 u58 58),Z3757⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3805,(R u65 Z26 65),(R u65 Z26 65)⟩,Z801,Z1749,(R (R u51 Z2618 51) u59 59)⟩,⟨⟨(R u7 (R Z317 u5 5) 7),Z3941,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,Z1006,(R u101 Z1940 101),(R u56 Z2866 56)⟩,⟨⟨(R Z490 u90 90),Z4066,(R Z490 u90 90),(R Z490 u90 90)⟩,Z1177,(R u43 Z2230 43),Z3324⟩,⟨Z682,(R Z1547 u90 90),Z2382,Z3579⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3866,(R u65 Z68 65),(R u65 Z68 65)⟩,Z864,Z1818,(R u124 Z2693 124)⟩,⟨⟨(R u7 Z341 7),Z3965,(R u7 Z341 7),(R u7 Z341 7)⟩,Z1050,(R u56 Z2027 56),(R u124 (R u123 Z3085 123) 124)⟩,⟨⟨Z547,Z4090,Z547,Z547⟩,(R u56 Z1202 56),Z2276,Z3384⟩,⟨(R u7 Z713 7),(R u27 Z1566 27),Z2444,Z3653⟩⟩,⟨⟨⟨Z156,Z3895,Z156,Z156⟩,Z894,Z1867,Z2760⟩,⟨⟨(R u1 Z389 1),Z3987,(R u1 Z389 1),(R u1 Z389 1)⟩,Z1105,Z2126,(R u57 Z3123 57)⟩,⟨⟨Z591,Z4118,Z591,Z591⟩,(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58),Z2340,Z3449⟩,⟨(R u71 Z751 71),(R (R (R Z1632 u28 28) u30 30) u64 64),Z2485,Z3713⟩⟩,⟨⟨⟨Z189,Z3916,Z189,Z189⟩,(R u51 (R u27 Z932 27) 51),Z1905,Z2799⟩,⟨⟨(R u26 Z454 26),Z4010,(R u26 Z454 26),(R u26 Z454 26)⟩,(R u7 Z1137 7),(R Z2169 u122 122),Z3226⟩,⟨⟨Z637,(R Z4157 u127 127),Z637,Z637⟩,(R Z1494 u89 89),Z2361,Z3530⟩,⟨Z776,(R u37 (R u1 Z1672 1) 37),Z2580,Z3761⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3828,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z806,Z1754,(R u51 Z2650 51)⟩,⟨⟨(R u71 Z322 71),Z3947,(R u71 Z322 71),(R u71 Z322 71)⟩,Z1017,(R u37 (R u7 Z1971 7) 37),(R (R u56 Z2880 56) u64 64)⟩,⟨⟨(R u27 Z496 27),Z4070,(R u27 Z496 27),(R u27 Z496 27)⟩,(R u56 Z1186 56),Z2238,Z3331⟩,⟨Z687,Z1553,(R u43 Z2389 43),Z3596⟩⟩,⟨⟨⟨Z87,Z3875,Z87,Z87⟩,(R u26 Z873 26),Z1837,(R u37 Z2708 37)⟩,⟨⟨(R u71 Z361 71),Z3969,(R u71 Z361 71),(R u71 Z361 71)⟩,Z1058,(R u56 Z2031 56),(R u124 Z3095 124)⟩,⟨⟨(R Z569 u28 28),Z4100,(R Z569 u28 28),(R Z569 u28 28)⟩,Z1213,(R u37 Z2291 37),Z3390⟩,⟨(R u7 Z720 7),(R u27 Z1572 27),(R Z2458 u64 64),Z3660⟩⟩,⟨⟨⟨Z160,Z3899,Z160,Z160⟩,Z906,(R u37 Z1885 37),(R u56 Z2766 56)⟩,⟨⟨(R u65 Z415 65),Z3992,(R u65 Z415 65),(R u65 Z415 65)⟩,Z1115,(R Z2140 u58 58),(R (R (R Z3181 u30 30) u58 58) u64 64)⟩,⟨⟨Z596,Z4128,Z596,Z596⟩,(R (R (R u27 (R Z1365 u25 25) 27) u28 28) u59 59),Z2344,Z3488⟩,⟨Z761,Z1642,(R u57 Z2493 57),Z3719⟩⟩,⟨⟨⟨Z264,Z3921,Z264,Z264⟩,(R (R Z968 u91 91) u115 115),(R u37 Z1911 37),(R u56 (R u51 Z2807 51) 56)⟩,⟨⟨(R u26 Z459 26),Z4050,(R u26 Z459 26),(R u26 Z459 26)⟩,(R u7 Z1145 7),(R u43 Z2185 43),(R (R Z3234 u59 59) u64 64)⟩,⟨(R Z649 u69 69),(R (R Z1498 u89 89) u125 125),Z2367,Z3546⟩,⟨Z780,(R u101 (R u65 Z1698 65) 101),(R (R Z2589 u113 113) u122 122),Z3775⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3832,(R u1 Z39 1),(R u1 Z39 1)⟩,(R u1 Z814 1),Z1759,(R u51 Z2657 51)⟩,⟨⟨(R u71 Z331 71),Z3951,(R u71 Z331 71),(R u71 Z331 71)⟩,Z1021,(R u101 (R u71 Z1997 71) 101),(R (R u56 Z2884 56) u64 64)⟩,⟨⟨(R u43 Z506 43),(R Z4078 u127 127),(R u43 Z506 43),(R u43 Z506 43)⟩,Z1193,Z2262,Z3337⟩,⟨Z699,Z1557,(R u43 Z2401 43),Z3615⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3879,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R u26 Z879 26),Z1843,Z2722⟩,⟨⟨(R u71 Z365 71),Z3974,(R u71 Z365 71),(R u71 Z365 71)⟩,(R Z1072 u69 69),(R Z2061 u120 120),(R u124 (R Z3104 u122 122) 124)⟩,⟨⟨Z577,Z4104,Z577,Z577⟩,Z1225,(R (R Z2325 u105 105) u125 125),Z3432⟩,⟨(R u71 Z733 71),(R (R Z1604 u91 91) u127 127),Z2465,Z3668⟩⟩,⟨⟨⟨Z164,Z3907,Z164,Z164⟩,(R Z914 u90 90),(R u101 Z1891 101),Z2771⟩,⟨⟨Z440,Z4001,Z440,Z440⟩,Z1123,Z2154,Z3198⟩,⟨⟨Z602,Z4133,Z602,Z602⟩,(R u124 Z1439 124),Z2348,Z3510⟩,⟨Z768,Z1653,Z2541,Z3746⟩⟩,⟨⟨⟨Z287,Z3927,Z287,Z287⟩,Z973,(R u101 Z1932 101),(R u56 Z2815 56)⟩,⟨⟨Z470,Z4054,Z470,Z470⟩,(R u71 Z1158 71),(R (R u43 Z2194 43) u59 59),(R u124 Z3303 124)⟩,⟨Z659,Z1530,Z2371,Z3568⟩,⟨Z790,Z1726,(R u51 Z2601 51),Z3782⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),Z3789,(R u65 Z22 65),(R u65 Z22 65)⟩,Z797,Z1732,(R u51 Z2613 51)⟩,⟨⟨(R u7 Z305 7),(R Z3938 u127 127),(R u7 Z305 7),(R u7 Z305 7)⟩,(R Z995 u28 28),(R u101 Z1937 101),(R (R (R Z2857 u115 115) u120 120) u127 127)⟩,⟨⟨Z484,Z4063,Z484,Z484⟩,(R u71 Z1172 71),(R u43 Z2225 43),Z3319⟩,⟨(R Z678 u30 30),Z1541,Z2376,Z3575⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3841,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u65 Z843 65),Z1765,(R u124 Z2687 124)⟩,⟨⟨(R u7 Z337 7),Z3960,(R u7 Z337 7),(R u7 Z337 7)⟩,Z1032,(R u56 Z2023 56),(R (R (R u57 (R Z2929 u25 25) 57) u58 58) u59 59)⟩,⟨⟨(R (R Z544 u91 91) u107 107),Z4085,(R (R Z544 u91 91) u107 107),(R (R Z544 u91 91) u107 107)⟩,Z1199,Z2267,Z3353⟩,⟨Z705,Z1563,Z2437,Z3620⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3884,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R u26 Z884 26),Z1863,(R u56 Z2755 56)⟩,⟨⟨(R u71 Z370 71),Z3984,(R u71 Z370 71),(R u71 Z370 71)⟩,(R Z1102 u30 30),(R u57 (R u43 Z2080 43) 57),(R u57 Z3116 57)⟩,⟨⟨Z586,(R Z4113 u127 127),Z586,Z586⟩,(R (R (R (R u26 (R Z1311 u25 25) 26) u28 28) u30 30) u58 58),Z2335,Z3439⟩,⟨(R u71 Z746 71),(R (R (R Z1629 u28 28) u30 30) u64 64),Z2482,Z3708⟩⟩,⟨⟨⟨Z186,Z3913,Z186,Z186⟩,(R u27 Z922 27),(R u101 Z1899 101),Z2796⟩,⟨⟨Z451,Z4006,Z451,Z451⟩,Z1129,(R (R Z2166 u105 105) u122 122),(R (R Z3207 u122 122) u125 125)⟩,⟨⟨Z628,Z4151,Z628,Z628⟩,(R (R Z1472 u25 25) u30 30),Z2356,Z3521⟩,⟨Z773,Z1658,(R Z2565 u58 58),Z3758⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3823,(R u65 Z31 65),(R u65 Z31 65)⟩,Z802,Z1750,(R (R u51 Z2619 51) u59 59)⟩,⟨⟨(R u71 Z319 71),Z3944,(R u71 Z319 71),(R u71 Z319 71)⟩,Z1010,(R u101 Z1941 101),(R u56 Z2869 56)⟩,⟨⟨(R Z491 u90 90),Z4067,(R Z491 u90 90),(R Z491 u90 90)⟩,Z1182,(R u43 Z2232 43),Z3325⟩,⟨Z683,(R Z1548 u90 90),(R u43 Z2383 43),Z3589⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3868,(R u65 Z69 65),(R u65 Z69 65)⟩,(R u26 Z866 26),Z1819,(R (R Z2696 u115 115) u120 120)⟩,⟨⟨(R u7 Z342 7),Z3966,(R u7 Z342 7),(R u7 Z342 7)⟩,Z1051,(R u56 Z2028 56),(R u124 (R u123 Z3086 123) 124)⟩,⟨⟨Z548,Z4091,Z548,Z548⟩,Z1203,(R u37 Z2278 37),Z3385⟩,⟨(R u7 Z714 7),Z1568,Z2450,Z3654⟩⟩,⟨⟨⟨Z157,Z3896,Z157,Z157⟩,Z897,Z1868,Z2762⟩,⟨⟨(R u1 Z392 1),Z3988,(R u1 Z392 1),(R u1 Z392 1)⟩,Z1106,Z2130,Z3158⟩,⟨⟨Z593,Z4119,Z593,Z593⟩,(R u27 Z1358 27),Z2341,Z3455⟩,⟨Z754,Z1637,Z2486,Z3715⟩⟩,⟨⟨⟨Z190,Z3918,Z190,Z190⟩,(R u51 (R u27 Z935 27) 51),(R u37 Z1907 37),(R Z2802 u120 120)⟩,⟨⟨Z455,Z4011,Z455,Z455⟩,(R u7 Z1139 7),(R u43 Z2179 43),Z3227⟩,⟨⟨Z641,(R Z4167 u127 127),Z641,Z641⟩,(R (R Z1495 u89 89) u125 125),Z2362,Z3531⟩,⟨Z777,(R u37 (R u1 Z1677 1) 37),Z2583,Z3762⟩⟩⟩,⟨⟨⟨⟨Z35,Z3829,Z35,Z35⟩,Z808,Z1755,(R u51 Z2651 51)⟩,⟨⟨(R u71 Z327 71),Z3948,(R u71 Z327 71),(R u71 Z327 71)⟩,Z1018,(R u37 (R u7 Z1973 7) 37),(R (R u56 Z2881 56) u64 64)⟩,⟨⟨(R u43 Z497 43),Z4072,(R u43 Z497 43),(R u43 Z497 43)⟩,Z1187,Z2241,Z3333⟩,⟨Z689,(R u27 Z1554 27),Z2392,Z3610⟩⟩,⟨⟨⟨Z88,Z3876,Z88,Z88⟩,(R u26 Z875 26),Z1839,(R u37 Z2710 37)⟩,⟨⟨(R u71 Z362 71),Z3970,(R u71 Z362 71),(R u71 Z362 71)⟩,Z1060,Z2033,(R u124 Z3096 124)⟩,⟨⟨(R Z570 u28 28),(R Z4101 u127 127),(R Z570 u28 28),(R Z570 u28 28)⟩,Z1219,(R u101 Z2304 101),Z3401⟩,⟨(R u7 Z722 7),Z1577,(R Z2459 u64 64),Z3663⟩⟩,⟨⟨⟨Z161,Z3900,Z161,Z161⟩,Z909,(R u37 (R Z1888 u5 5) 37),(R u56 Z2767 56)⟩,⟨⟨(R u65 Z418 65),Z3993,(R u65 Z418 65),(R u65 Z418 65)⟩,Z1117,(R Z2141 u58 58),(R (R Z3182 u30 30) u64 64)⟩,⟨⟨Z597,Z4129,Z597,Z597⟩,(R (R (R u27 Z1366 27) u28 28) u59 59),Z2345,Z3496⟩,⟨Z762,Z1649,(R u57 Z2497 57),Z3721⟩⟩,⟨⟨⟨Z267,Z3922,Z267,Z267⟩,(R (R Z969 u91 91) u115 115),(R u37 Z1913 37),(R u56 Z2808 56)⟩,⟨⟨(R u26 Z460 26),Z4051,(R u26 Z460 26),(R u26 Z460 26)⟩,(R u7 Z1146 7),(R u43 Z2188 43),(R (R Z3236 u59 59) u64 64)⟩,⟨(R Z651 u69 69),(R (R Z1499 u89 89) u125 125),Z2368,Z3563⟩,⟨Z782,Z1712,(R (R Z2591 u113 113) u122 122),Z3776⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),Z3833,(R u1 Z40 1),(R u1 Z40 1)⟩,(R u1 Z817 1),Z1760,(R u56 Z2659 56)⟩,⟨⟨(R u71 Z332 71),Z3953,(R u71 Z332 71),(R u71 Z332 71)⟩,Z1022,(R u101 (R u71 Z1999 71) 101),(R (R u56 Z2885 56) u64 64)⟩,⟨⟨(R u43 (R u27 Z509 27) 43),Z4079,(R u43 (R u27 Z509 27) 43),(R u43 (R u27 Z509 27) 43)⟩,(R u56 Z1195 56),(R u124 Z2263 124),Z3338⟩,⟨Z701,(R u27 Z1558 27),Z2406,Z3616⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3880,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z880,Z1844,(R u101 Z2736 101)⟩,⟨⟨(R u71 Z366 71),Z3978,(R u71 Z366 71),(R u71 Z366 71)⟩,(R Z1073 u69 69),(R u57 (R u43 Z2067 43) 57),(R u57 Z3106 57)⟩,⟨⟨Z579,Z4105,Z579,Z579⟩,(R Z1231 u120 120),Z2329,Z3433⟩,⟨(R u71 Z736 71),(R (R Z1605 u91 91) u127 127),Z2469,Z3670⟩⟩,⟨⟨⟨Z181,Z3908,Z181,Z181⟩,(R Z915 u90 90),(R u101 Z1892 101),Z2772⟩,⟨⟨(R u26 Z443 26),Z4002,(R u26 Z443 26),(R u26 Z443 26)⟩,Z1124,Z2156,Z3200⟩,⟨⟨Z605,Z4134,Z605,Z605⟩,(R u124 Z1440 124),Z2349,Z3512⟩,⟨Z769,Z1654,Z2557,Z3752⟩⟩,⟨⟨⟨Z290,Z3928,Z290,Z290⟩,Z976,(R u101 Z1933 101),(R u51 Z2817 51)⟩,⟨⟨Z473,Z4055,Z473,Z473⟩,(R u71 Z1161 71),(R (R u43 Z2195 43) u59 59),Z3306⟩,⟨Z665,Z1534,Z2372,Z3569⟩,⟨Z791,Z1727,(R u51 Z2604 51),Z3783⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2478545 ok2478545)
