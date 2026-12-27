import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1
import Mathlib
namespace Q7.Orbit123444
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

def mult (z : Nat) := (adjacent 0 z).toNat + (adjacent 5 z).toNat + (adjacent 6 z).toNat
def bad (w : List Nat) (z : Nat) : Bool :=
  if w.contains z then decide (2 ≤ mult z) else decide (mult z = 0)
def costly (w : List Nat) (z : Nat) : Bool := w.contains z && decide (3 ≤ mult z)
def allowance : Nat := 1

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem charge (w l : List Nat) :
    l.countP (fun z => decide (0 < mult z)) + l.countP (bad w) + l.countP (costly w) ≤
      missing w l + (l.filter w.contains).countP (adjacent 0) +
      (l.filter w.contains).countP (adjacent 5) +
      (l.filter w.contains).countP (adjacent 6) := by
  unfold missing
  induction l with
  | nil => simp
  | cons z l ih =>
    cases hz : w.contains z <;>
      simp only [List.filter_cons,hz,Bool.not_true,Bool.not_false,if_true,
        Bool.false_eq_true,if_false,List.length_cons,List.countP_cons,bad,costly,mult,
        Bool.true_and,Bool.false_and] at * <;>
      rcases Bool.eq_false_or_eq_true (adjacent 0 z) with a|a <;>
      rcases Bool.eq_false_or_eq_true (adjacent 5 z) with b|b <;>
      rcases Bool.eq_false_or_eq_true (adjacent 6 z) with c|c <;>
      simp only [a,b,c,decide_eq_true_eq,Bool.toNat_true,Bool.toNat_false,ite_true,
        Bool.false_eq_true,ite_false] <;> (repeat' split) <;> omega

def PoolCut (w : List Nat) (_ : Bool) :=
  (columns true).countP (bad w) + (columns true).countP (costly w) ≤ allowance

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem geometry (w : List Nat) (bounds : ∀ x ∈ w, x < 64) (nd : w.Nodup)
    (size : w.length = 48) (pairs : paired w)
    (degree : ∀ p ∈ [0, 5, 6, 56], w.countP (adjacent p) ≤ 2) (b : Bool) : PoolCut w b := by
  have eight := balanceBoth w bounds nd size pairs true
  have paid := charge w (columns true)
  have total : (columns true).countP (fun z => decide (0 < mult z)) + allowance = 14 := by decide +kernel
  have bound (p : Nat) (hp : p ∈ [0, 5, 6, 56]) :
      ((columns true).filter w.contains).countP (adjacent p) ≤ 2 :=
    Nat.le_trans (subsetCount _ _ _ (by decide)) (degree p hp)
  have h0 := bound 0 (by decide)
  have h1 := bound 5 (by decide)
  have h2 := bound 6 (by decide)
  unfold PoolCut
  omega
end Q7.Orbit123444
namespace Q7.Orbit123444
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
    (ports : Ports p a b c d e len = [0, 5, 6, 56]) :
    let w := walk (cutsOf a b c d e len hb hc hd) p
    (∀ x, x ∈ w ↔ ∃ i, col p i = x) ∧ ∀ color : Bool, PoolCut w color := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h.mem,geometry _ ?_ h.nd List.length_ofFn h.pairs ?_⟩
  · intro x hx
    obtain ⟨i,rfl⟩ := (h.mem x).mp hx
    exact pack_lt (p i).2
  · intro x hx
    exact h.degree x (port_double h x (ports.symm ▸ hx))

end Q7.Orbit123444
namespace Cert123444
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
end Cert123444
namespace Cert123444
open Q7.Orbit123444
abbrev Assignment := Nat → Bool
def slot (x s : Nat) := 1+x+64*s
def endpoint (x : Nat) := 129+x
def digit (x i : Nat) := 193+12*(odd6 x).toNat + 2*i + (x.testBit i).toNat
def ports : List Nat := [0, 5, 6, 56]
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
end Cert123444
namespace Q7.Orbit123444
open Cert123444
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
end Q7.Orbit123444
namespace Q7.Orbit123444
open Cert123444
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
end Q7.Orbit123444
namespace Q7.Orbit123444
open Cert123444

variable {p : Path} {t : Cuts}

-- Three nonzero words supply bits 1, 2 and 4 of each column mask.
def encode (v x y : Nat) : List Nat :=
  (List.range 6).map fun i => (v.testBit i).toNat + 2*(x.testBit i).toNat + 4*(y.testBit i).toNat

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem tuple_digits : encode 5 6 56 = [1, 2, 3, 4, 4, 4] := by decide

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
end Q7.Orbit123444

namespace Q7.Orbit123444
open Cert123444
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
    (ports : ∀ x, x ∈ Ports p a b c d e len ↔ x ∈ [0, 5, 6, 56]) :
    let w := walk (cutsOf a b c d e len hb hc hd) p
    (∀ x, x ∈ w ↔ ∃ i, col p i = x) ∧ ∀ color : Bool, PoolCut w color := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h.mem,geometry _ ?_ h.nd List.length_ofFn h.pairs ?_⟩
  · intro x hx
    obtain ⟨i,rfl⟩ := (h.mem x).mp hx
    exact pack_lt (p i).2
  · intro x hx
    exact h.degree x (port_double h x ((ports x).mpr hx))


end Q7.Orbit123444


open Q7.Orbit123444 Cert123444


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
private def s2307197 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 141304224653501) (lf 286739) (lf 286739)) (lf 58827831894059) (lf 292766964886405152) (lf 122610245066955)) (node (node (lf 1237015) (lf 3326223) (lf 1237015) (lf 1237015)) (lf 62126769446959) (lf 5302198343) (lf 59930162520133)) (node (node (lf 6241361947) (lf 92369177608216) (lf 6241361947) (lf 6241361947)) (lf 7010591510958326464662) (lf 7315529805) (lf 1941613)) (node (node (lf 12013887651) (lf 1785946) (lf 12013887651) (lf 12013887651)) (lf 68723570860061) (lf 1744981) (lf 140203773485263))) (node (node (node (lf 368669) (lf 69826371108926) (lf 368669) (lf 368669)) (lf 1053944579064430763) (lf 9445602264933327044768) (lf 68725718556701)) (node (node (lf 100066162573463) (lf 3211559) (lf 100066162573463) (lf 100066162573463)) (lf 132504104607913) (lf 110514274869385) (lf 130307766132933)) (node (node (lf 8117414157133615939732) (lf 1376296) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 4362543145) (lf 5436465227) (lf 68726792429613)) (node (node (lf 94569275629730) (lf 138554572243056) (lf 94569275629730) (lf 94569275629730)) (lf 864795044787617948) (lf 134704738771093) (lf 132507192074449))) (node (node (node (lf 1543675923) (lf 141304359002353) (lf 1543675923) (lf 1543675923)) (lf 15906218155) (lf 15235342531) (lf 1826911)) (node (node (lf 119307280490633) (lf 3309887) (lf 119307280490633) (lf 119307280490633)) (lf 12550856883) (lf 8560262142083443769540) (lf 6577242150)) (node (node (lf 10671579287) (lf 105565599039546) (lf 10671579287) (lf 10671579287)) (lf 1531963) (lf 16040714443) (lf 139104396091597)) (node (lf 95668787273890) (lf 34638576148511) (lf 51682952757318) (lf 9445818463007429755056))) (node (node (node (lf 14161240211) (lf 3350935) (lf 14161240211) (lf 14161240211)) (lf 4228243495) (lf 125907571876035) (lf 827491)) (node (node (lf 87421711769747) (lf 3211615) (lf 87421711769747) (lf 87421711769747)) (lf 32989107224596) (lf 129206509478091) (lf 495455339820105770)) (node (node (lf 105563922088088) (lf 138551351017536) (lf 105563922088088) (lf 105563922088088)) (lf 105015911276715) (lf 131955422757064) (lf 7584210991)) (node (lf 128104447402121) (lf 140200686117039) (lf 14564360344) (lf 16980549861)))) (node (node (node (node (lf 1597587) (lf 139104664395965) (lf 1597587) (lf 1597587)) (lf 96218878664867) (lf 141300197744825) (lf 999920078253867210)) (node (node (lf 2080579607) (lf 3277079) (lf 2080579607) (lf 2080579607)) (lf 11215908654132681343016) (lf 113812943986883) (lf 59380406698052)) (node (node (lf 6241361941) (lf 116558433779736) (lf 6241361941) (lf 6241361941)) (lf 9076653869361651826838) (lf 14027432139) (lf 62129722712109)) (node (node (lf 2751766563) (lf 1867876) (lf 2751766563) (lf 2751766563)) (lf 68723839311917) (lf 51132995510293) (lf 1080995317913600174))) (node (node (node (lf 1679517) (lf 141304358887647) (lf 1679517) (lf 1679517)) (lf 3020251173) (lf 5033730115) (lf 121510733455565)) (node (node (lf 3246879172297385738248) (lf 3195179) (lf 3246879172297385738248) (lf 3246879172297385738248)) (lf 1080969475564880040) (lf 128107668906183) (lf 128108474179749)) (node (node (lf 4228128799) (lf 138549740404776) (lf 4228128799) (lf 4228128799)) (lf 466969) (lf 5302214727) (lf 132507057873125)) (node (lf 1368103) (lf 1135012671898615964) (lf 9003002018649834406084) (lf 141303419347177))) (node (node (node (lf 1812127763) (lf 141304291885296) (lf 1812127763) (lf 1812127763)) (lf 12684992677) (lf 1613893) (lf 69825364451407)) (node (node (lf 7969714099905612644488) (lf 3227973) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 12550824083) (lf 8560262142083443769480) (lf 132506789388457)) (node (node (lf 14966579351) (lf 125356808634426) (lf 14966579351) (lf 14966579351)) (lf 2287666513556575436826) (lf 8781650092566125297862) (lf 9298240007368016167116)) (node (lf 1384489) (lf 69823216672815) (lf 51682550005782) (lf 6577340466))) (node (node (node (lf 46730922074131) (lf 3260681) (lf 46730922074131) (lf 46730922074131)) (lf 11879702695) (lf 117111747322053) (lf 876643)) (node (node (lf 120407060603027) (lf 3195245) (lf 120407060603027) (lf 120407060603027)) (lf 34638307581975) (lf 120410416439491) (lf 131407546245323)) (node (node (lf 2885984291) (lf 125357748158536) (lf 2885984291) (lf 2885984291)) (lf 855787295844221098) (lf 5704933443) (lf 7449960527)) (node (lf 128104447385737) (lf 140200551866551) (lf 52233044189211) (lf 17114783927)))) (node (node (node (node (lf 40134926082057) (lf 1153060608667254972) (lf 40134926082057) (lf 40134926082057)) (lf 129204227498147) (lf 141300197728441) (lf 999919527894007962)) (node (node (lf 3691241495) (lf 3277083) (lf 3691241495) (lf 3691241495)) (lf 106114751783085) (lf 1646665) (lf 59380406452260)) (node (node (lf 12684861595) (lf 131951596797976) (lf 12684861595) (lf 12684861595)) (lf 3825655849) (lf 14027432133) (lf 68726792478797)) (node (node (lf 55528357437477) (lf 2080894) (lf 55528357437477) (lf 55528357437477)) (lf 95509714830349899919622172) (lf 414379549934518292) (lf 62129856946225))) (node (node (node (lf 647199) (lf 140204310388927) (lf 647199) (lf 647199)) (lf 4094042157) (lf 6644359235) (lf 139103053766813)) (node (node (lf 88520954929289) (lf 3326251) (lf 88520954929289) (lf 88520954929289)) (lf 483379) (lf 128107132035269) (lf 9003056068993060733092)) (node (node (lf 6375596059) (lf 109963377180726) (lf 6375596059) (lf 6375596059)) (lf 106115288719529) (lf 7449731143) (lf 139104127639781)) (node (lf 3691323431) (lf 35738356244511) (lf 9003002017000365523092) (lf 141303419314385))) (node (node (node (lf 3025491222364862709779) (lf 3162371) (lf 3025491222364862709779) (lf 3025491222364862709779)) (lf 1433647) (lf 46734412161093) (lf 12913288357382577569822)) (node (node (lf 7969822190145161560200) (lf 3293515) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 3422855189) (lf 58829979623499) (lf 131957033566376)) (node (node (lf 35736342732825) (lf 139650460008506) (lf 35736342732825) (lf 35736342732825)) (lf 270248416591036442) (lf 1513271052884099148) (lf 9298226494919463764140)) (node (lf 252227970163572744) (lf 96114251522628260181950494) (lf 5973385241) (lf 2007219))) (node (node (node (lf 5704491029) (lf 3260685) (lf 5704491029) (lf 5704491029)) (lf 12819226795) (lf 954875284611965122) (lf 7181459491)) (node (node (lf 120409073901723) (lf 3162479) (lf 120409073901723) (lf 120409073901723)) (lf 279253416822489110) (lf 981897982156300482) (lf 131407411962059)) (node (node (lf 6644129827) (lf 139651399532616) (lf 6644129827) (lf 6644129827)) (lf 855786745484361882) (lf 679955) (lf 8523735119)) (node (lf 128105521160329) (lf 140200551833759) (lf 414381199000682522) (lf 8389492828)))) (node (node (node (node (lf 110512261243017) (lf 8523726942) (lf 110512261243017) (lf 110512261243017)) (lf 129205167055019) (lf 7121298999747529801888) (lf 51133398294557)) (node (node (lf 100615985504407) (lf 3178789) (lf 100615985504407) (lf 100615985504407)) (lf 132504104607919) (lf 396356904081195016) (lf 130307497681093)) (node (node (lf 14832378013) (lf 102265856147496) (lf 14832378013) (lf 14832378013)) (lf 35737953558553) (lf 15906480325) (lf 62129722662957)) (node (node (lf 95119098552483) (lf 139653278580836) (lf 95119098552483) (lf 95119098552483)) (lf 139100906021037) (lf 121510599237829) (lf 132507192107241))) (node (node (node (lf 1695903) (lf 1153061708850118846) (lf 1695903) (lf 1695903)) (lf 7315365933) (lf 14161584323) (lf 995415378645057692)) (node (node (lf 119307280507017) (lf 3326257) (lf 119307280507017) (lf 119307280507017)) (lf 3691405347) (lf 128106595131529) (lf 7449894951)) (node (node (lf 10805829787) (lf 128655075131446) (lf 10805829787) (lf 10805829787)) (lf 105565532897448) (lf 14966989007) (lf 139104127639725)) (node (lf 96218610196643) (lf 69823350956087) (lf 6376022087) (lf 9445818464107210014896))) (node (node (node (lf 14161191059) (lf 3227907) (lf 14161191059) (lf 14161191059)) (lf 7449485359) (lf 11953868503918762827842) (lf 122610177917086)) (node (node (lf 50031738740763) (lf 3342673) (lf 50031738740763) (lf 50031738740763)) (lf 32989107339300) (lf 12175328513094859710530) (lf 61030211084331)) (node (node (lf 106113677910169) (lf 1572928) (lf 106113677910169) (lf 106113677910169)) (lf 105016045559963) (lf 132505178579145) (lf 69826572574827)) (node (lf 101716705222823) (lf 140200686117051) (lf 5973385241) (lf 1859795))) (node (node (node (lf 117108525670547) (lf 3211535) (lf 117108525670547) (lf 117108525670547)) (lf 16040583343) (lf 1026937276964864197) (lf 15772442819)) (node (node (lf 981886983818403986) (lf 3309935) (lf 981886983818403986) (lf 981886983818403986)) (lf 100617327796375) (lf 6241755211) (lf 1071986469458690218)) (node (node (lf 15235063971) (lf 128657088397396) (lf 15235063971) (lf 15235063971)) (lf 4094124077) (lf 14295916739) (lf 132507192090831)) (node (lf 8560118005452542083208) (lf 9371806279240076607646) (lf 122610379350171) (lf 141304224719085))))) (node (node (node (node (node (lf 548883) (lf 141304224522429) (lf 548883) (lf 548883)) (lf 58827831861283) (lf 106115691421873) (lf 122610245066907)) (node (node (lf 30238247673875) (lf 3178773) (lf 30238247673875) (lf 30238247673875)) (lf 62125695672361) (lf 598087) (lf 59930162520101)) (node (node (lf 2214830101) (lf 100065759117336) (lf 2214830101) (lf 2214830101)) (lf 9076653869361651925158) (lf 6241755205) (lf 62129722712165)) (node (node (lf 15235113123) (lf 125358956118106) (lf 15235113123) (lf 15235113123)) (lf 4362575917) (lf 51132995625029) (lf 140203773485231))) (node (node (node (lf 630813) (lf 141304358953199) (lf 630813) (lf 630813)) (lf 1053944578930204834) (lf 9445602263833815416992) (lf 12839352759550854397980)) (node (node (lf 100066162565266) (lf 3227943) (lf 100066162565266) (lf 100066162565266)) (lf 864788446912544936) (lf 119311039013063) (lf 130307766132901)) (node (node (lf 1302559) (lf 125355600674856) (lf 1302559) (lf 1302559)) (lf 4362543129) (lf 5436465223) (lf 110016382146554406048989228)) (node (node (lf 125355601207458) (lf 139654083887216) (lf 125355601207458) (lf 125355601207458)) (lf 1135012671898730668) (lf 134705007206597) (lf 132507192074417))) (node (node (node (lf 1812111379) (lf 141304359002305) (lf 1812111379) (lf 1812111379)) (lf 11879686309) (lf 14161633475) (lf 6376087631)) (node (node (lf 119309428007061) (lf 3350935) (lf 119309428007061) (lf 119309428007061)) (lf 12282388643) (lf 7969930299079227113608) (lf 7382548518)) (node (node (lf 12819095707) (lf 109963645616186) (lf 12819095707) (lf 12819095707)) (lf 34638710399019) (lf 14966972615) (lf 139104396091565)) (node (lf 100066833784994) (lf 69823216705591) (lf 51682952757270) (lf 811091))) (node (node (node (lf 7748434236364146507923) (lf 3178761) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 7449468967) (lf 117111747289283) (lf 7181475939)) (node (node (lf 102815008792731) (lf 3318163) (lf 102815008792731) (lf 102815008792731)) (lf 1499191) (lf 120410282221763) (lf 495455339819909162)) (node (node (lf 105563922071704) (lf 139650862661696) (lf 105563922071704) (lf 105563922071704)) (lf 105015911276699) (lf 1728595) (lf 69826572574799)) (node (lf 101716705222821) (lf 140200686117023) (lf 14564262040) (lf 16980549845)))) (node (node (node (node (lf 1597603) (lf 1153060609204256988) (lf 1597603) (lf 1597603)) (lf 102816082665643) (lf 106115691323553) (lf 999920078253867162)) (node (node (lf 3691192343) (lf 3162395) (lf 3691192343) (lf 3691192343)) (lf 11216124826914795126824) (lf 13423403202) (lf 59380406698020)) (node (node (lf 6241624093) (lf 1245208) (lf 6241624093) (lf 6241624093)) (lf 9076653868811560468630) (lf 13758980293) (lf 68726792478821)) (node (node (lf 55528088969251) (lf 1917034) (lf 55528088969251) (lf 55528088969251)) (lf 68723839311901) (lf 414379549934633028) (lf 1144046262788145326))) (node (node (node (lf 1679533) (lf 141304358887615) (lf 1679533) (lf 1679533)) (lf 4094009387) (lf 5570601027) (lf 139103053766869)) (node (node (lf 3246879176145877778440) (lf 3244331) (lf 3246879176145877778440) (lf 3246879176145877778440)) (lf 1080969475564863656) (lf 119310502125705) (lf 9003074085041039229124)) (node (node (lf 6375612447) (lf 139649252048936) (lf 6375612447) (lf 6375612447)) (lf 4362543145) (lf 6375989323) (lf 139104396091627)) (node (lf 30239321546787) (lf 1564735) (lf 8117540287063797563540) (lf 132507057856689))) (node (node (node (lf 3422740499) (lf 141304291885248) (lf 3422740499) (lf 3422740499)) (lf 15906218149) (lf 46734143692867) (lf 69825364451359)) (node (node (lf 7969822190145161576596) (lf 3342661) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 837769598262853778) (lf 8560262142083443753096) (lf 128108474212521)) (node (node (lf 14966841503) (lf 128655343566906) (lf 14966841503) (lf 14966841503)) (lf 279256166205636650) (lf 1712209) (lf 9298240007368016167084)) (node (lf 252227970163589156) (lf 69823216672799) (lf 1777753) (lf 2023669))) (node (node (node (lf 5704425491) (lf 3178765) (lf 5704425491) (lf 5704425491)) (lf 12819243183) (lf 125907840344261) (lf 811075)) (node (node (lf 120409073885339) (lf 3244397) (lf 120409073885339) (lf 120409073885339)) (lf 279253966913945638) (lf 129206509461699) (lf 131407546245291)) (node (node (lf 6644080675) (lf 128656283091016) (lf 6644080675) (lf 6644080675)) (lf 855787295844221082) (lf 5704933395) (lf 7449960495)) (node (lf 101716705222793) (lf 140200551866543) (lf 51133398278171) (lf 17047675062)))) (node (node (node (node (lf 145138219417609) (lf 1139544861982818492) (lf 145138219417609) (lf 145138219417609)) (lf 129205167038635) (lf 141300197728433) (lf 1810525)) (node (node (lf 10256632915856673923090) (lf 3178785) (lf 10256632915856673923090) (lf 10256632915856673923090)) (lf 132503030849709) (lf 44535120453701) (lf 130307766132963)) (node (node (lf 14832345243) (lf 138548666662936) (lf 14832345243) (lf 14832345243)) (lf 3825655833) (lf 14832771277) (lf 68726792478765)) (node (node (lf 6778331173) (lf 128658162139236) (lf 6778331173) (lf 6778331173)) (lf 106115557187757) (lf 121510330785989) (lf 62129789829200))) (node (node (node (lf 647215) (lf 140204310257855) (lf 647215) (lf 647215)) (lf 7315267629) (lf 3615931174303144902723) (lf 139103053717709)) (node (node (lf 101715631349911) (lf 3211569) (lf 101715631349911) (lf 101715631349911)) (lf 417827) (lf 114912455598217) (lf 9003074083391570215076)) (node (node (lf 4228112407) (lf 116560447045686) (lf 4228112407) (lf 4228112407)) (lf 106115288719513) (lf 7449862223) (lf 130307900350669)) (node (lf 3691307043) (lf 69823350956091) (lf 9003002018649834291348) (lf 141303419314353))) (node (node (node (lf 10134659219) (lf 3187075) (lf 10134659219) (lf 10134659219)) (lf 3288719403) (lf 55530505183301) (lf 140202699612367)) (node (node (lf 1269787) (lf 3342667) (lf 1269787) (lf 1269787)) (lf 4094107685) (lf 58829979639883) (lf 128108407095464)) (node (node (lf 1297054836638056472) (lf 109964048269376) (lf 1297054836638056472) (lf 1297054836638056472)) (lf 279255615845777434) (lf 114912858317001) (lf 9298240007367613317292)) (node (lf 101716168335525) (lf 106115691405495) (lf 729161) (lf 2023651))) (node (node (node (lf 10182981046451145187346) (lf 3293453) (lf 10182981046451145187346) (lf 10182981046451145187346)) (lf 16040452267) (lf 1026932878649893058) (lf 15772459235)) (node (node (lf 120409073868947) (lf 3211631) (lf 120409073868947) (lf 120409073868947)) (lf 101717107957927) (lf 1053955576194228418) (lf 131407411765419)) (node (node (lf 11208532131) (lf 119860995244116) (lf 11208532131) (lf 11208532131)) (lf 1548349) (lf 6107586627) (lf 8523735087)) (node (lf 6789194545579406164104) (lf 7084410014100092207262) (lf 423388398255423514) (lf 8389492796)))) (node (node (node (node (lf 11275534473) (lf 8523726910) (lf 11275534473) (lf 11275534473)) (lf 129205167022243) (lf 9445602264933595545776) (lf 68725718605901)) (node (node (lf 100615985488019) (lf 3227941) (lf 100615985488019) (lf 100615985488019)) (lf 106114751766697) (lf 396360752573235208) (lf 130307497681061)) (node (node (lf 12684861589) (lf 105564391079976) (lf 12684861589) (lf 12684861589)) (lf 4362543159) (lf 15906611405) (lf 68727060930637)) (node (node (lf 125905424130211) (lf 131957099724906) (lf 125905424130211) (lf 125905424130211)) (lf 139100906021021) (lf 121510599237781) (lf 141303419363565))) (node (node (node (lf 1695919) (lf 1153061708849987774) (lf 1695919) (lf 1695919)) (lf 11879686315) (lf 15235326147) (lf 1135028616763703452)) (node (node (lf 119309428007063) (lf 3309885) (lf 119309428007063) (lf 119309428007063)) (lf 3691405331) (lf 128107668971721) (lf 6644359207)) (node (node (lf 10805829783) (lf 131953610063926) (lf 10805829783) (lf 10805829783)) (lf 105565532897432) (lf 16040730831) (lf 139104396091621)) (node (lf 100616656707747) (lf 69823350956079) (lf 6376022039) (lf 8892402629997261095088))) (node (node (node (lf 10403111059) (lf 3260675) (lf 10403111059) (lf 10403111059)) (lf 3154468903) (lf 11953940561512800755778) (lf 139652943790238)) (node (node (lf 50031738707987) (lf 3195229) (lf 50031738707987) (lf 50031738707987)) (lf 32989107339284) (lf 12175328519692063703115) (lf 59930565173291)) (node (node (lf 106113677893785) (lf 125357211287616) (lf 106113677893785) (lf 106113677893785)) (lf 103916399648939) (lf 114912791199944) (lf 62129856929839)) (node (lf 97318121824393) (lf 106115691372719) (lf 5973286937) (lf 1859763))) (node (node (node (lf 117108525703317) (lf 3244303) (lf 117108525703317) (lf 117108525703317)) (lf 8781505959783715651750) (lf 1630279) (lf 15772442787)) (node (node (lf 981886983952621714) (lf 3252619) (lf 981886983952621714) (lf 981886983952621714)) (lf 105015642742935) (lf 7315497035) (lf 1071986469458493610)) (node (node (lf 11476983971) (lf 131955623329876) (lf 11476983971) (lf 11476983971)) (lf 4094124061) (lf 14295916691) (lf 132507192090799)) (node (lf 8560118009301034123400) (lf 1581121) (lf 121510733439179) (lf 141304224719069))))) (node (node (node (node (node (lf 141841429446674) (lf 139104664527069) (lf 141841429446674) (lf 141841429446674)) (lf 10994520702001000833058) (lf 141300197744829) (lf 122610245001371)) (node (node (lf 1677910035) (lf 3227925) (lf 1677910035) (lf 1677910035)) (lf 62126769446957) (lf 581699) (lf 55531981545509)) (node (node (lf 6241394717) (lf 102264782405656) (lf 6241394717) (lf 6241394717)) (lf 9076653869361651925142) (lf 7315497029) (lf 68727060930667)) (node (node (lf 8338730055520019054755) (lf 128657491050586) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 4362575901) (lf 51132995624981) (lf 1144046262788374734))) (node (node (node (lf 147339658756124) (lf 141304358953183) (lf 147339658756124) (lf 147339658756124)) (lf 1053944579064422562) (lf 1597507) (lf 12839492372788972978204)) (node (node (lf 1253401) (lf 3309863) (lf 1253401) (lf 1253401)) (lf 1080961229026328744) (lf 128107132035271) (lf 134705812644037)) (node (node (lf 2214846491) (lf 128654135607336) (lf 2214846491) (lf 2214846491)) (lf 532537) (lf 6376005711) (lf 110016824881924623630434348)) (node (node (lf 125355869642914) (lf 139654889193596) (lf 125355869642914) (lf 125355869642914)) (lf 1135012671898730652) (lf 121510330671253) (lf 141303419363537))) (node (node (node (lf 3422724115) (lf 141304358904001) (lf 3422724115) (lf 3422724115)) (lf 12685025453) (lf 15235375299) (lf 8523604059)) (node (node (lf 119309428072601) (lf 3178821) (lf 119309428072601) (lf 119309428072601)) (lf 12282388627) (lf 8560226109437932765320) (lf 60479716769830)) (node (node (lf 14966579355) (lf 116560715481146) (lf 14966579355) (lf 14966579355)) (lf 33539064487979) (lf 16040714439) (lf 139104127590605)) (node (lf 100067236446375) (lf 69823216705583) (lf 48384015122454) (lf 811059))) (node (node (node (lf 1220629) (lf 3211529) (lf 1220629) (lf 1220629)) (lf 7449600047) (lf 125907840311491) (lf 6778806339)) (node (node (lf 120407194837147) (lf 3342687) (lf 120407194837147) (lf 120407194837147)) (lf 34638307680279) (lf 129206375243971) (lf 486447590205374506)) (node (node (lf 1335331) (lf 116561655005256) (lf 1335331) (lf 1335331)) (lf 105015911211163) (lf 696403) (lf 69826572574767)) (node (lf 128104984289445) (lf 105015911309487) (lf 1794139) (lf 16443547861)))) (node (node (node (node (lf 13020446866) (lf 1153060609204256956) (lf 13020446866) (lf 13020446866)) (lf 129204361732267) (lf 141300197744817) (lf 999920078253801626)) (node (node (lf 2080563219) (lf 3195163) (lf 2080563219) (lf 2080563219)) (lf 11216124835161333678124) (lf 13826064583) (lf 55531914428452)) (node (node (lf 10805813403) (lf 125354526933016) (lf 10805813403) (lf 10805813403)) (lf 1515577) (lf 14832738507) (lf 59930565189709)) (node (node (lf 6778298403) (lf 1966192) (lf 6778298403) (lf 6778298403)) (lf 8389107757) (lf 414379549934632980) (lf 1144045712696787118))) (node (node (node (lf 13691617436) (lf 141304358756543) (lf 13691617436) (lf 13691617436)) (lf 7315234859) (lf 6644342851) (lf 121510733455517)) (node (node (lf 101715094462613) (lf 3260715) (lf 101715094462613) (lf 101715094462613)) (lf 1466419) (lf 128106595147913) (lf 9003074085041039229092)) (node (node (lf 2080595991) (lf 102266795671606) (lf 2080595991) (lf 2080595991)) (lf 4362543129) (lf 7449731147) (lf 132507057873101)) (node (lf 2751782947) (lf 35738356244535) (lf 9003002018649834406036) (lf 141303419347153))) (node (node (node (lf 5570224147) (lf 141304291786944) (lf 5570224147) (lf 5570224147)) (lf 15906349229) (lf 46734412128323) (lf 8523604047)) (node (node (lf 7969822186296669536392) (lf 3162443) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 4094058533) (lf 1663051) (lf 132506789159081)) (node (node (lf 8191210140627843104918) (lf 131953878499386) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 279256166205636634) (lf 62127843418185) (lf 8855504637150434525356)) (node (lf 252224121671548936) (lf 96111964126363120197550110) (lf 5973385289) (lf 2007267))) (node (node (node (lf 1946361877) (lf 3195149) (lf 1946361877) (lf 1946361877)) (lf 16040468655) (lf 125908377215173) (lf 811043)) (node (node (lf 102815008776339) (lf 3309933) (lf 102815008776339) (lf 102815008776339)) (lf 279253966913945622) (lf 129207314800843) (lf 130307900334283)) (node (node (lf 2886000675) (lf 131954818023496) (lf 2886000675) (lf 2886000675)) (lf 855787295844155546) (lf 745555) (lf 69826438324303)) (node (lf 128105521225897) (lf 140200551866527) (lf 423388948615282762) (lf 2072701)))) (node (node (node (node (lf 145140366901257) (lf 2089087) (lf 145140366901257) (lf 145140366901257)) (lf 102816082649251) (lf 141300197728417) (lf 51133398294605)) (node (node (lf 87421443301523) (lf 3211553) (lf 87421443301523) (lf 87421443301523)) (lf 106114751783081) (lf 44535120453641) (lf 128108474425541)) (node (node (lf 10805813397) (lf 139648178307096) (lf 10805813397) (lf 10805813397)) (lf 466999) (lf 15906513101) (lf 68727060930661)) (node (node (lf 6778363941) (lf 131956697071716) (lf 6778363941) (lf 6778363941)) (lf 106115557187741) (lf 121510330785941) (lf 62129789829168))) (node (node (node (lf 148439304618014) (lf 140203773386943) (lf 148439304618014) (lf 148439304618014)) (lf 4094009381) (lf 13356277955) (lf 139103053717661)) (node (node (lf 119307817394327) (lf 3260721) (lf 119307817394327) (lf 119307817394327)) (lf 417811) (lf 128107668906181) (lf 9003074085041038983332)) (node (node (lf 6375596055) (lf 1490998) (lf 6375596055) (lf 6375596055)) (lf 101717107875993) (lf 14027448523) (lf 130307900350637)) (node (lf 3691372583) (lf 35738356211759) (lf 6376071239) (lf 132506789224625))) (node (node (node (lf 10403094675) (lf 3195139) (lf 10403094675) (lf 10403094675)) (lf 3288719399) (lf 55531042054213) (lf 140202699612319)) (node (node (lf 50031738724379) (lf 3178833) (lf 50031738724379) (lf 50031738724379)) (lf 3825508373) (lf 58829979607107) (lf 131957033337000)) (node (node (lf 1297071879269629980) (lf 116561118134336) (lf 1297071879269629980) (lf 1297071879269629980)) (lf 105016045559987) (lf 132505178595533) (lf 1957999)) (node (lf 92919941079177) (lf 106115691405487) (lf 729113) (lf 2023635))) (node (node (node (lf 86321931657363) (lf 3326221) (lf 86321931657363) (lf 86321931657363)) (lf 12819226791) (lf 1026937276696404162) (lf 15369789635)) (node (node (lf 837756402579759250) (lf 3244399) (lf 837756402579759250) (lf 837756402579759250)) (lf 105015777091735) (lf 1679437) (lf 129207851638955)) (node (node (lf 11476967587) (lf 1736788) (lf 11476967587) (lf 11476967587)) (lf 4362575931) (lf 6107586579) (lf 110621361578709332567638062)) (node (lf 8560118009301034123428) (lf 9371810785588751483038) (lf 122610379350227) (lf 8389361724)))) (node (node (node (node (lf 13423018121) (lf 8523595838) (lf 13423018121) (lf 13423018121)) (lf 837765199746654370) (lf 9445602264933595545760) (lf 68725718605853)) (node (node (lf 86871620378770) (lf 3309861) (lf 86871620378770) (lf 86871620378770)) (lf 132503030833321) (lf 396360752573218824) (lf 125909316706469)) (node (node (lf 14832345237) (lf 109962437656616) (lf 14832345237) (lf 14832345237)) (lf 3825655849) (lf 8707854109071898132676) (lf 68727060930605)) (node (node (lf 125905692565667) (lf 138554169589866) (lf 125905692565667) (lf 125905692565667)) (lf 139101174472877) (lf 134704738771141) (lf 132507192107185))) (node (node (node (lf 13825851550) (lf 1153061708313116862) (lf 13825851550) (lf 13825851550)) (lf 11611234469) (lf 13624729795) (lf 1135028616763637916)) (node (node (lf 101715631349909) (lf 3162431) (lf 101715631349909) (lf 101715631349909)) (lf 3959840803) (lf 119311039013001) (lf 7382777926)) (node (node (lf 12819112095) (lf 138550679928886) (lf 12819112095) (lf 12819112095)) (lf 101717040758936) (lf 13893198023) (lf 132507057823949)) (node (lf 100617059377319) (lf 69823350956063) (lf 5570617367) (lf 9445818464107209818288))) (node (node (node (lf 12013723795) (lf 3293443) (lf 12013723795) (lf 12013723795)) (lf 4228243499) (lf 112713432342723) (lf 139652943691934)) (node (node (lf 10404224882845128286226) (lf 3277149) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 30789681315860) (lf 113813212455107) (lf 61030076801099)) (node (node (lf 88521290514584) (lf 128655746220096) (lf 88521290514584) (lf 88521290514584)) (lf 103916399648923) (lf 131955422773452) (lf 8523751535)) (node (lf 128104984289447) (lf 106115691372703) (lf 119311307448473) (lf 1728691))) (node (node (node (lf 85772108734610) (lf 3260687) (lf 85772108734610) (lf 85772108734610)) (lf 1450033) (lf 4899528771) (lf 1053967672365564066)) (node (node (lf 1286173) (lf 3187075) (lf 1286173) (lf 1286173)) (lf 135802505322663) (lf 5436448837) (lf 1062978719843958954)) (node (node (lf 12013854883) (lf 138552693194836) (lf 12013854883) (lf 12013854883)) (lf 8389107771) (lf 14698569923) (lf 140203907735759)) (node (lf 8560118009301034107016) (lf 292768064666533936) (lf 121510733439131) (lf 141304224719037))))) (node (node (node (node (node (lf 1335443) (lf 139104664527037) (lf 1335443) (lf 1335443)) (lf 10994736874783114616866) (lf 106115691389105) (lf 120410684874907)) (node (node (lf 30238650343447) (lf 3277077) (lf 30238650343447) (lf 30238650343447)) (lf 62126769446953) (lf 647239) (lf 59930162274341)) (node (node (lf 4093878293) (lf 105563317338136) (lf 4093878293) (lf 4093878293)) (lf 9076626847213796245654) (lf 7315628109) (lf 62129722712141)) (node (node (lf 1351717) (lf 131956025983066) (lf 1351717) (lf 1351717)) (lf 8389140541) (lf 46734814781461) (lf 1144046262788374702))) (node (node (node (lf 1417373) (lf 141304358953151) (lf 1417373) (lf 1417373)) (lf 1417261) (lf 4765294659) (lf 105181121517887267174711324)) (node (node (lf 13745439023113) (lf 3162411) (lf 13745439023113) (lf 13745439023113)) (lf 1080969475564880044) (lf 114912455614601) (lf 134705812644005)) (node (node (lf 2214846487) (lf 131952670539816) (lf 2214846487) (lf 2214846487)) (lf 466985) (lf 7449747535) (lf 110016824868412175078228012)) (node (lf 125355869667493) (lf 1135011022429847708) (lf 134704470204565) (lf 141303419363505))) (node (node (node (lf 5570207763) (lf 141304224686273) (lf 5570207763) (lf 5570207763)) (lf 15906250925) (lf 8338874188302428700867) (lf 6376087583)) (node (node (lf 6789122479188201341064) (lf 3195205) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 12550824099) (lf 8560262138234951729288) (lf 132506789388489)) (node (node (lf 12819095703) (lf 1523770) (lf 12819095703) (lf 12819095703)) (lf 34638576115755) (lf 16040845519) (lf 139104127590573)) (node (lf 100067236438178) (lf 69823216705567) (lf 51682952658966) (lf 679987))) (node (node (node (lf 1677893651) (lf 3227913) (lf 1677893651) (lf 1677893651)) (lf 11879702699) (lf 125908377182403) (lf 6778806307)) (node (node (lf 102814874558611) (lf 3178861) (lf 102814874558611) (lf 102814874558611)) (lf 30239992635415) (lf 129207314784459) (lf 495454789460115498)) (node (node (lf 2617548835) (lf 1638472) (lf 2617548835) (lf 2617548835)) (lf 102816351084699) (lf 6107603027) (lf 8523735147)) (node (lf 128105521160357) (lf 105015911309471) (lf 52233044189259) (lf 138554908639444)))) (node (node (node (node (lf 1122313) (lf 1153060609204125884) (lf 1122313) (lf 1122313)) (lf 102815948431523) (lf 141300197744801) (lf 990912328639266970)) (node (node (lf 3691175955) (lf 3244315) (lf 3691175955) (lf 3691175955)) (lf 97318524526761) (lf 13826056386) (lf 486444291670442020)) (node (node (lf 10537361557) (lf 128653061865496) (lf 10537361557) (lf 10537361557)) (lf 4362543159) (lf 15906480331) (lf 59930565189677)) (node (node (lf 3020234789) (lf 2064508) (lf 3020234789) (lf 3020234789)) (lf 8389107741) (lf 396363501956268052) (lf 1974385))) (node (node (node (lf 385055) (lf 140204310388959) (lf 385055) (lf 385055)) (lf 3288703013) (lf 5033746499) (lf 139103053766861)) (node (node (lf 119307280507029) (lf 3309867) (lf 119307280507029) (lf 119307280507029)) (lf 450611) (lf 119311039013061) (lf 8707908163813707907236)) (node (node (lf 4228112411) (lf 105565330604086) (lf 4228112411) (lf 4228112411)) (lf 3825541145) (lf 6375989319) (lf 132507057873069)) (node (lf 3154452519) (lf 35738356244527) (lf 9002984002601856041108) (lf 141303419347121))) (node (node (node (lf 5570256915) (lf 141304157569216) (lf 5570256915) (lf 5570256915)) (lf 8707709976289488486564) (lf 55531042021443) (lf 8523603999)) (node (node (lf 7969822190145161576584) (lf 3195211) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 4094058517) (lf 50033081294923) (lf 131957033566408)) (node (node (lf 1318945) (lf 138550948364346) (lf 1318945) (lf 1318945)) (lf 279256166205571098) (lf 1513254010252525640) (lf 9298240007368015970476)) (node (lf 252227970163589128) (lf 96114251527134608856825886) (lf 729173) (lf 2007251))) (node (node (node (lf 5704458261) (lf 3244301) (lf 5704458261) (lf 5704458261)) (lf 11745452199) (lf 125908377247941) (lf 7181459523)) (node (node (lf 120407194820755) (lf 3342701) (lf 120407194820755) (lf 120407194820755)) (lf 252231819058266134) (lf 129207314768067) (lf 130307900137643)) (node (node (lf 3422871587) (lf 138551887888456) (lf 3422871587) (lf 3422871587)) (lf 846779546229620890) (lf 680003) (lf 69826438324271)) (node (lf 128104984289417) (lf 140200551833775) (lf 423388948615282714) (lf 68726792364093)))) (node (node (node (node (lf 145140367032329) (lf 69826438225983) (lf 145140367032329) (lf 145140367032329)) (lf 129204361715875) (lf 141300197695665) (lf 68725718605909)) (node (node (lf 100615582834835) (lf 3244321) (lf 100615582834835) (lf 100615582834835)) (lf 132503030849705) (lf 396360752573235268) (lf 128108474425509)) (node (node (lf 12684894365) (lf 100066832859176) (lf 12684894365) (lf 12684894365)) (lf 35737953558569) (lf 14832738501) (lf 62129722662989)) (node (node (lf 10773348923201055662114) (lf 138553766936676) (lf 10773348923201055662114) (lf 10773348923201055662114)) (lf 139101174472891) (lf 117112149942421) (lf 62129789599792))) (node (node (node (lf 1433759) (lf 1153061708850118878) (lf 1433759) (lf 1433759)) (lf 7315234853) (lf 13624713411) (lf 1135028616763703500)) (node (node (lf 101715094462601) (lf 3309873) (lf 101715094462601) (lf 101715094462601)) (lf 3959873587) (lf 119310502109321) (lf 7449894983)) (node (node (lf 6375858207) (lf 125356540198966) (lf 6375858207) (lf 6375858207)) (lf 106115288604825) (lf 14027448519) (lf 139104127639757)) (node (lf 10846928735012546469922) (lf 35738356211743) (lf 5973270551) (lf 9445818464107210014928))) (node (node (node (lf 12013707411) (lf 3219847) (lf 12013707411) (lf 12013707411)) (lf 4228259887) (lf 55531042086981) (lf 139652943790286)) (node (node (lf 50029859659795) (lf 3293521) (lf 50029859659795) (lf 50029859659795)) (lf 4093943829) (lf 12175256455500821782594) (lf 1925227)) (node (node (lf 106113677910173) (lf 119859653066816) (lf 106113677910173) (lf 106113677910173)) (lf 105016045559979) (lf 132505178595529) (lf 7584211051)) (node (lf 128104447402149) (lf 106115691405471) (lf 5973385289) (lf 2023603))) (node (node (node (lf 117108257235091) (lf 3162383) (lf 117108257235091) (lf 117108257235091)) (lf 16040452263) (lf 1026937276964839618) (lf 15369789603)) (node (node (lf 981871590655615122) (lf 3285391) (lf 981871590655615122) (lf 981871590655615122)) (lf 135802102669479) (lf 5167996997) (lf 1071986469458690250)) (node (node (lf 12013838499) (lf 125358553464916) (lf 12013838499) (lf 12013838499)) (lf 68723839311931) (lf 14698586323) (lf 140203907735787)) (node (lf 8560081976655523119240) (lf 9371810785588483047582) (lf 122610379350219) (lf 68726725247036)))) (node (node (node (node (lf 13423149193) (lf 69826371108926) (lf 13423149193) (lf 13423149193)) (lf 1053937981860438178) (lf 9445602264933595480224) (lf 68725718556749)) (node (node (lf 100065759912082) (lf 3162407) (lf 100065759912082) (lf 100065759912082)) (lf 132504104607917) (lf 128106595147973) (lf 134706081112293)) (node (node (lf 14832607389) (lf 116559507521576) (lf 14832607389) (lf 14832607389)) (lf 3825655833) (lf 1695823) (lf 68726792429645)) (node (node (lf 125905692598437) (lf 139653681234026) (lf 125905692598437) (lf 125905692598437)) (lf 139101174472861) (lf 119311307415701) (lf 141303419363561))) (node (node (node (lf 1204243) (lf 1148553160883421374) (lf 1204243) (lf 1204243)) (lf 12684992683) (lf 14161600707) (lf 1135028616360984732)) (node (node (lf 119307817394325) (lf 3277119) (lf 119307817394325) (lf 119307817394325)) (lf 3959840787) (lf 128107668906121) (lf 7382777894)) (node (node (lf 14966595743) (lf 139650191573046) (lf 14966595743) (lf 14966595743)) (lf 105565532782744) (lf 14966972619) (lf 132507057823917)) (node (lf 100617059360931) (lf 34638576148527) (lf 6375923735) (lf 9445818464106941382832))) (node (node (node (lf 12013756563) (lf 3326211) (lf 12013756563) (lf 12013756563)) (lf 7449468971) (lf 117111478853827) (lf 1859683)) (node (node (lf 10404368998033204142098) (lf 3342685) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 32988704571412) (lf 120410416455883) (lf 495455339820105802)) (node (node (lf 105563922088092) (lf 131954281152576) (lf 105563922088092) (lf 105563922088092)) (lf 103916399583387) (lf 131955422773448) (lf 7584211023)) (node (lf 128105521160359) (lf 140200686117047) (lf 14564360392) (lf 1108019663920054450))) (node (node (node (lf 116558702747794) (lf 3293455) (lf 116558702747794) (lf 116558702747794)) (lf 62125695688745) (lf 4899528771) (lf 1876069)) (node (node (lf 1946378261) (lf 3219847) (lf 1946378261) (lf 1946378261)) (lf 135801968320663) (lf 6241787981) (lf 1071985919098699946)) (node (node (lf 15235080355) (lf 139652204838996) (lf 15235080355) (lf 15235080355)) (lf 68723570860077) (lf 14698569875) (lf 140203907735727)) (node (lf 1400875) (lf 292768064666533920) (lf 121510733373595) (lf 141304224653533))))))
set_option maxRecDepth 524288 in
private def p2307197 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x2efe12283a0977b0ac4157892c8887182c306844309e521de47e8876977710dc2794bb9823629f2478c83f106e22261ec884e90fb23f44784093806a024c43e88f711112ede15882d8976b0abc5034bb383521b025d8c5fb0fbd2ebe37a8610975b19845ad4bab8cd21d9c5a94ba9855e0c541764b298012016c5944ba78dea0dc25d2c05f01e92e8e3aa86f897430eac40d4b9f83260b725cec2cb0fbd2e6e00881cc9733004424c4b9787560c0a5cac6970fbd2e4e0bb86b2972311242c54b8f8766206a5c6c18715f12e2e17486c297130bb450982ea90f721ec01a4b87890617125c2c6710f912e0e39d8b26970315b42e14b7f878620725bec84315712dee00480f316512de63808b778c261fc25bac7dd09de27641b3861096e71c543444b718c261fd25b7c7010d592db641786f696d706c41774b698e2a1fc25b3c7570cd21af251ac67b14692d9615782d896c70b041b44b3988f62ce25b0c065089216ba5afcb490fbd2d760c98a3896b7064c3464b598e021a225abc75d10312d5603782dc96a706c435f4b5183260b62570c5d915c12d3e1ba834c969b030c05d806296970abc3e44b49800e002433e4b478aca2b9a5a2c5cf168715942e14af58cc62bd2571c5d115c52d0603080f6967f022c2e14b3d850e1e5259dc5650b152ce63aa86bc966f1d6440c4b358cc61c0c3454b338cc61c2c3454b31856e2bc2597c6130b192cb63b388189657198c3454b2989e61842593c84110192c962b2858c964721044054b218ece1af258fc7670d7d2c762b78852963719043044b1981162c4258bc701138d2c5638587f2962706c43604b11875a0bb2587c6630e1a115c34449e18cc6285242ac8ff10a922c64f0803490c322c426b886111a52c3611a822f08012c2e0458b09855e0bba054c08b05dd01a603480a8960f1b9c37084fb09ad2c1638589c096071d9c5584b0180da0b6a530c06f14c12bfe24186c095fb1d5457dc1a90d7d2be619282b106ea0b6257bc79910212bd63818ad490d721ac0124af385622bc62b287c895df002c2794aed86e61fd2575c37d0fe92ba615a885293b70eac1b4485390a6276a573c4830b812b9638587f095c71594570c06f0b192b7e38087f095bb0e1c3fa4adb8eaa272a56cc06f05b52b5e38287f095ab115434448cd91fa23321d2c4370a1611da1d1c3a5004e0e8a52cc5770c151d063f1884715a6294c3a08a5895a71f8c407880d15a318d453e4a53873e294a567c5150a221aaa566c33106052b2e51184f09593145c2384ac78a2e11da561cabf0e8a1d1c5614ac5957e1d0c3a08ac393de00b4560c39f101d2afe405880d073a27be31889ee957b150429a87be95771df42ab87be95730f7c41d4ab78fb216ba55ac2a108352ace124802c95630ee440d4aaf87722072556c035079a22fe43e88f7117d2aae3228aa987662072553c37305c12a9633489ca954719cc3ef4aa1852a1062440c03510c2220254fc37d06992a763ed86f895371f1c2c74a9981e60dc254bc397101d2a5639e802c95271dc440c4a918e821f0253ec74114f92a3e3ae8a8d8cc21af2545c483151319843604a8787a62992542c2c107d20daa541c77310352a0613a803c94ff11ec35e4a7d8e8600b2362c7670d8929ee23485a894f30adc175488b91fa222a53bc641103929d60a583f694e72074299881a90f300d406f8879111b23fc4464a6f858229ba538c2c10fd20c14208836a94df0e5c1b54a6d87562072535c5c10a622062534c7631031299e322881c94cb0b041824a638cd21afa530c5650b1d297e1bb87f494bb1d1c0164a5b8c82206252cc6331015295e15782dc94ab13bc3084a53873a00b2528c75d1035293e24086bc914723ec4514a4d9086202a525c7311019292624385c10a661af2523c6690f912916241849894871d9c40d46438ada190c24385c09483184c2f648ad912223dc4564a3f85620df416c4a3d8cd615bc3e44311855e0c4416e4a3b88aa1a3251cc6610d15288e2868a22946f1ac435685190e7e00b251ac21b0dfd28ce33187030dc128c6331870b0dbd28be10d800c945b198c3734a2b8a1e09040164a29842a0dc2513c50f0c1d28962e1890b011624d2511c50f101528863ee835d0c15287e105836c943b1f8450dc6770fbd28663be8a17908220da50ac7030d11284e048808f13712846037890a941f061c3594a0d80ca0b72505c11f06d52826079860a940f022c1764a0583620baa501c51b0ded280640688230fbd27fe3e588368dd71bac41a882906d61f4440649fd86d61f5c41c49fb8caa27e6329803c93ef1f4c37b49f580d616324e8c005032a27424f9c57f13e315f400649ef8c5e00b24f6c39b0e6d27ae37c86ff049a27a6287802c93cf061c0c249e58f06278e3c0803c93c321e4436c02510af215c43649df8eae1afa4eec85300d6276e428800493b319e427786fc93af19ec00649d580e2274e00289d1804a214447e886a939f233447e88d4939b259c4e5c4830d791cde39c87370059272627686530c11271e3f18812938b0f0c40d49c38e2a27061c387f2937f1f3c3e689bd891213a422349bb86ca182a4dcc1b3036a26de002803510aa23fc43c49b590f200d24d9c06500c526c615b87c8935f10ec21b86f6935b0cd406749ab8ba6259a4d4c315064a24ba4d3c5cf12e9) (q (ReplayFast.packedGroup 6 0xf0c17640db99fa263c06d89909a3b177426040db99de036c68e46dd8cde081a338c57908ce111a06dc7e5103a0ecc06d89571a2219a44c240db903a0ecc1e283c710321f0c4ac8d11131619bc33886dd0eda17cc43d80db10b1347615887e50f9215b440e88190766255c6888767130933f667e898884ff09fc3cb4cfd868233f468e898e9a470f1c1e288b09a4315b43e44d1f86e60b6268ec2b10fc624844c08b510ada2564688898b1a37198c3e44d1980e6216c4434d1781b6274a68acb37124d344e442886e9a23340c31a86331a1f1cdc686ca53101933f667e89469a170ac467d4d0988b600144654d0785621f2267bccf701b9341642c888e9a07202c4078d01873e1cda67eccfd12ee25cc67fc56d19fd33f61588cfd0ace33e44c44cff856233e267ec98319f7159467cc6610f9133de44689b499eb199c4db4cf3864a0c9c48d4cf1864e0c5448b4b5186ea2d42677c9910c8a2602676c20d0df5150e29c8543099133ae10d8a9499d3252c4ae8ce7875a0d32672c4af096a1eea671c9390e1624da670c13f02b9337e3a5802d08de1aca66ec27304ee061266dc21b18a21be266ccc510ded335e01d853f0dfe23ec10e4cd58a8614fc2234cd382920282668c5390abd333e2a1848e963f19a458f4cbb97d232ea666c3b3078624ba5f4c81d16fe2fa2660ccc11997267c385899899932dfc49d8b371271331e4cf89a3198b1d5c36f4cc3828a03d2660c99f1972266265fc661197b1c2c3444cbb92822abc4964cb98cc61a22653cca713361c2c4ca4cb78a8e1e2c32dc0370cb9195e32d80390cad32d63cf87a90ded32ce2bc86790fbd32c60a4809c995f259c2ed890a995b11a42614cab8292028a654c7571315329e382871513253296137803c9947321c49b4ca18baa242a64fcc9b128d32762d7811d0b5132163148c8499370df43f94c99854a091c11d86f8992f10dc2318c8c992b00a407a4c938cc232460d88c8f8f921b042de82ee991b1bdc47d875299171be4644c6b311ef05d447b4c87832628fa642c5f70c5a23ec0164c838aee13bc27385f708e616a25a8c2b106422d4218bc3ad062e0ff263fc2c314df0b1400648ff8ce615dc23388fd89de111a47dc6f704821bfa47bc23d034123a615b83ad062e2812471c1911471236e2e68b4691af0f4c53748c384ce31fa012c8c30049001646180049173230c45c403591c600d242ec8e310b9234647188d6919f238c468485f91ee217a42dc8f710b522d647b88b490d323dc434485991f6216244dc8fb1135221647d888490cf23ec43348bd91fe23a2454c8ff11b5229e47f88ce913f23fc454487f91fa22f243ac8fd114d21c647e889e806b21fc01a402590ea0092437c86f0049217e4388024800b217c002485d90ba001242dc85b0009216642c8004879f1d741e74be18ba62f82030c05f00c12ca62bf8b2896f715fc5bd4ac5908e2b1262ac67318a932063ab8aa494e30fa453846c58cd21b125e7c333179d306e11e8c1a96fb1fa45be4bbb8a162eea428c6610cd619b4002819710a223f444c4b3f8baa2cfa63fc23b054d31f608f863f18f700ac1d44c798032033a63bc759103531d6276860898e713b437e4c71890630e2637c72b101931b627686f698d7056c2114c698a8e14e43df4c678f7214ec3e04c6589da1522525c7e11495318e1e4881a98c300640684c5f8c8a206262ec6ef0c1d316e0ff86e098b3043420e4c5788c2111a62ac7330dee142c3554c53828a0daa628c72d0e5e00b2118c231045e0b62627c21306d1313608487f490ef21dc01a4c4b8f9620ea624c241043d311e2418bf2988b1d54320883c988708dc16c4c41871e1fd261fc26504c60baa61ec06d071e0b6a61dc38f0fea28f608482da90e7009447188728b7f174c3ae88190c9a0abc18a8483147a16fc5098bf2987319142b685c0986f1f0c3444c358fba0daa619c7010d6530c638287f2985f1ee428a87be985b04fc2104c2b855e022c18982ee98531f84561485590aa001242bc289004a215c4594a9d953a0da2464c8fb1191309e12b825505d5309610c836898470dcc1b44c2186e6307e03282da918f23fc4634c1d872e203260dc1750349306600c80c6982f0154087807e982b05f40bd836898271f6c3398677043e0da2608c1a917dd22fe3aa8a5a8d6b06cc33686be8d5f1abc3e686b4879f1d7c3b08035117e0f3a607c50f0e9d303610d836898171c144bc4c0988921a32603c75d14b5301613e81a903e5300e09c810d02b93006003809c97e72fcc35e4bff859a1fca5fec795030e09f40f94bfb86e61fca5fcc7150fe52fde334897897eb15b44b94bf38f8617125f8c46b0d552d7e0d4808106012a561b88369022227aa2dfc6bf0d861f142df82ee8e971cfc54a47498e9200ac3a5406180c22d7a5f7c6610eba1afa5f6c2b707860d325f5c9c510362fa61d9892e97cf00a4013874c97cb18241268be382220c26511802c86030c243eb830097c3120c2e34bdf8116171a5eec3cb17b7193c40e4bd9924226344c88947050e0ecc1fe4b4185821f7c1b4836f07ce2d025ebc6350c6600b25eac5230b812f4e208840506052f46014802b07412f3e1ee809906092f364a5837712b92f2e28a855a9793198456a4bc7875a0baa5e2c19b0d592f0e3bf83eb10712f0614b877f0f7d) (ReplayFast.packedGroup 6 0x5c46cc4dc78aee33ba6ddc56f0b810a0e141871d0f2936c62b285c09b3f0b0c0064d838dee1ffc3044b5f86ea349258bc5370ab91b76661860e8db3371c30443798e521aaa06dc0db12420c9c1bc85e50dba25d436c83c7078a360a36ec581064e17946cf444d8d6623dc37e41ab8afe0b143ef418990ea081a06dc0db0312263c490844d162e33bc2bb8641131e18ac30580d312420c9c158864f0c9a36ec6a78b5f126a0f0c4e28c3f05da0bac1a989b5011e16ec0d5889f10aa1b743e44b5f92160d041588641131e0c9c6d885dd12ce15dc315860b01a6120c5af834d14a20dd44c6884712b12d7e1d583b3102e25645f986c306662d7a6ddc3270b9636ea2a6c54d0e0e1e4a58bc641162e33ba6e7c2c31b9b19ec3ef4dcb83fe0d2a58bc0a50fc615dc315860b1b8a16b42d88449162e262423685e2962f0c9c6b08d5d06e62c5a226c44d01b5372626c85f29b8f05143074dc5821e015403e4dc38fca265a6e0c1b114f136ee32082b1068233bc6d8c7e30aee18ac2d485ad14b21824032810f00aa03d421b850b05b600e41b984f3147b1cdc4e34879856228f20c4c0db131e0624226c81d10320ecc4ac88471aa1062606d8cef12420c9c4ba82b10bca173c6d88d4f0312184c226881b14e604c41b9837512b2211c4c68759131636f44c4819305ba01ac2c285890f921a4433386650a0e274a098c2b105b60d341a5806b026221e2226c3b312b2211c4c6864d1b5a36ec27f886c831317944908975056236c46a789f503122564423898d1b82206c53987650c9e11344da888d01be0d4c2b281710f91370632683c5078e11342b28dbf8cda1f220c4c9f51a9e36c415883b306ea2be440d8a7306960d340c4825f026211326dec7e10e62204a51ec37b147936ee40b8dad0f2636e6283886c9b6f062416e4db58e621aca580c2b106f62c026d9c1ff0df136c61938d669b5f0dfc3f9822d069509fe3b2827e9b5b0f1c1e289b49b571c844714cfd856e33f26d4c0790241368e2ee8d929b0b14242ad40db9322248419389211b0a036c1bcc37913020df41588aeb069a17a440e437986fa2edc0c482b105b60de46b08981078a0f1c1a08c9f15d6141c30e886d10e626d445788ed0c92368c6c88d3d14d21c8a6d3c133025202aa6d2c6610d19368e021804706a21f2412e8d989b0b36142f280db12420c9c6cf4da18c46237642f88dc9b3f0df41588aeb0fe628f4283862311be0de40124d9d9a2601ca6cdc0410ae2170a6ccc6db040d365e273855a9b2b11b43574d938fca11b42d44d91976e0de46c7c18913a536362b880490b85362e23385a89b13224406f4d859322036c6c286d992420ac41be83271ac226243f9834b10361c0436c81ff0eaa35c437c898a9b0b361406d4a6b8c9a29aa6c3c64d1525361649083c5078e17946c1c32705620df457587f31a9e2edc6b382db0a0e0624035858510d621bc42c87c9111621d433780df040e0d42226c877089a26d26aac7e30c56202c40785771aaa2f926bac80f101a1d1c4f7444d90d6113442a4d118a6217025ecc6670cca215206dc0db1322263c4908bd912ea15dc31587e317ca19041938d109ae319cc67ac76713152f66490899119ea25641d9832106ea35844c48af9031216041a0881b103a269c6b8873b17b135c6320853306ea35c409583fe99eb30a44c48193056217941938d6106e60dec16e806b00de242c67a881d103614cc2b2864f0f92199c3328d749b0326343ac898a99eb16041d583c707860f1449a8333083609f40e581a9060202044d385650b8617143e4864d086233d26bfc5690ad621526bec6730d5935ee0bd821c9af32164096888f01bd2e463098b909aef034c3054d7384b2098c0e54d719ace0ac42f28d730f9e35c430989f51aea15a42c5842d885a1f226bac85b10b2224443d80df04be0d4a6b8c8110c160dcc6b84d739ace0ac4406880b06e6184c1a6834b10f227d62b589f4889b15a4226858a9ae3034c1a64d6f8b16197c22486b2915b037c45682069adb198c6b5c1930d1535a633d82110df1359e158837b1acb01c416d4d63827e107a6afc011039d13ee37084fb0dcd345633987350d65344668a87e30c56203c1b98341103a0ecc6af8d6118521f8c6888ac513262cdc4ca4d6183262eda6afc7e30c56203c405824d0e0215dc1d08be50222046c30785b10a7e11245dd873112b635760c986909aab0e7c5298a230a32183c6aa85b09a2b1f8c315857717ca190440e83b3123634445628d151249356e3ae89a090f3097c43c4be5901e202c5f2860a9a1f340c31786311a1d356639b880c9aaf14fc5dd4d5580aa330a6a9c66d136d35463ae898c9a9f0c9c1bcc2b106f1353616e8d4b8f86161c3464d4988f62a3a6a3c5690ad6214a6a2c57510b1350e554895a9a831f8c6884d3f8e4a00944774b6183261a345b082dc9a7b19bc2b987c89a7706bc0d689b69a730dd416d4d378e8e203269ac6b10d56092c0d04acf959e156a699c28707f90de61bc8d31831e0b624b9c7e50e6225cc5eb880a92e71d1c3f28673101a092411f86b30df21bf423385411595036e06d899119de269c4b94d2f948e262a696c565148d25ce15889730ada34b24b9c9730aca34b63e485c10d6e2062695c56d148d34a64ba85cd12cd349e1e18a049a4b0a1c19083fc99fb))) (q (ReplayFast.packedGroup 6 0x252a7c0c3071e020c127bfc21b0df93df61638f7b859200327bcc3eb04321e0c41f87d30df1380e12b8e029eef1fc43fa871b070221aa7bac7d706d60dc408f823f0059351628d811f005915ce2b98d449ee70af43e44f718732203267bc5f30bda04bc0808cf69edf203c405839b14f921fe1be838d079a21fc4354f6d87c220e27b5c6751ed319dc0064f67908e0a843e04259903629cc095825913693d9601288ef0e453d8e3418e489cd315dc7348a589ec30abc18782ea9ebf1f743ea8303060e051c04e443f899610fc2634f5d896a2b227adc285116136ee2138dba9caf159472b4f598aca2d2a736c11f02260db2592ce6d16493d5e08d807c8a3314642394f558e023d2a7a9c5b10b523d4603d85e29e9f1d7462f4f4d8a1e13ca7a5c6610d113d262d485b11e8f177403e4f458bba03227a1c50b09e13a4e11f8e929e83044407a4f3f844a093a79ec71514713cee11e821c9e73045420f4ec982320572719c31516c930862928e3293a3193c1de881e8fef0e1c3fb44db88ae113c4e84433938e30842d841cb84c23b220c8ca49090a136c219418b8cc206440c58d7303953cde2e2852f0b85062e51c88e30315072e69d89b5039608cc4364d73835e35cc35f41918322062e0c589d29e6b063415982dc9e670cc41804f31908220e21c4c72107121fca797c645166d3cb63f187de9e570e0c0ca82e09e5302041854f27871e01b41704f25902a036a76ac1c104ee3b52791c41d08321ecc4244f1f8ada3c7a790c47b15113c7e32285c29e3b0fa441c4f1b8cc21afa78cc3bd11613c5e420883a95731fa455c4f158ef21bda789c5650b893c463358f0f8cda2162786c6091e17151c37b4f098f02194c41f412b825204ac40e4f07907e1e7c41d4f0587d220fa781c33301393c0613a81c09dff09dc0e04efd8282027277dc1a906153be615a87c89def21141ef88389deb1d5c3ca4ef184c23bc2779c16f02ce0b62778c25507f936d63398db49ddf0aec776c56b0f913bae29185509dd3185c3fa4ee78ace185c2c64d31870634c2772c3b51dc706d41754ee187d60da276fc22f07f93b7603982da9db71ddc4274b11861e2c4276cc21906e13b5e44d81969dab09bc37c4ed384320fac1b84ed18c2e2b72767c38707f93b36157830f076e02441764d8f831e363a6b2c3851ac93b2e1578cfa9d93215471a4ec786b2182a762c3b914a11db63b688769d870f2c176813510393b0638f8d5d1d7f140c3f84ebd84de087a6f6c38d1bd93aee1e5808705d93ae62bb85b0956b211c55a452d8a5a3ade21484d697f30df45fc4eb58faa20da758c0f11d621842759c6550c113ac637983709d5f197c3e44ead86e62042755c3d91d530e5c1b44ea784da0a92752c32915b13a8e2e78b249d430ab416d4e9f89fa13fc59d4e9d8216041c5924e9b870a0ffa74cc0710b192b862b38ae09d2f06346bf4e95866e3382749c35b043929a63268a689d230a5413d4e8f837a0f6c1804e8d8c82170a028c08f00a13a2e0ca838305b13a2610c86f88d031a043f84e878b061f22342c6850b1d1a063e486810b153a163318d2097472e8c40d4e838bbe0332740c2ad15e139fe0a5814506d939f6045831f05d939ee332866710a539e614381ca9cef06c40e54e758eba1e5218bc287062d39ce06880cd0276057a738c72b0ded2c5e2638b17099539be0a186109cdb27d40ca818d00e239ae22b844f13a539a629f860e9ccf050c1f94e65827e057a731c1951655398639a87330059397e0d8866b05de023c42c4e5d8052009c3a8443f887e14dc2474e5b890a121c4db4ab3901a202c356811f156539661cc839b17ae00b428c880a9caf19042e04e55886a123a729c7d706d639461b8823f0751393e1b5823f06e1096e12d816d0409393614387969c53197c3ec8e290d11392e3458e498f8a0b62723c3e906d1391627b84589c871f4460e4e418f9e182c308811f0a1a00b24e8c18d13a138fe1c68e3d8e421fca71cc66705661f22249c6610eba1af43ae88190a5e124c40d8e39026e198438a879310ee2354344852f09fa153a71dc86d1c69124e3ae86610e2a1e4c24986889c7309845f74e3786fa0b6a71ac52f1c6704dc4da4e3180ce0ad416d4e2f8032131a716c99f13bf19a44ef46498c922a4a715c6db06a135861938d609c5311242d44e278e7638963f0880a9c47192440c4e218ace17ba70fc05300f9387614f87bc9b871f8c6e14e1b8d1a265a70cc1690452081a70bc16b032d2dbe0c38b6e9c2b01ac42c4e138c262baa708c5d315cd383e14083fc9c1b09341d04e0b893e10d42394e0983262cd2703c3b314a138161e28e038eca206a52ec74514b92c863348b20851b218c00a41cd802a07440e68255051938062a7802511b127764ee886a9bff0dcc20e4dfd8d6e1f226fdc4510c2a162a6fccb571552257a699c3751a6537de037858e9beb1d744af4df3890637c635e87c30b8137be1bf8ded8e3a1fca6f5c2370fe537a623687e50d55379e38987f2835b19b40d686be9bcb10dc6f1c50b08e5378624184969bbf219c43740db81b626426eec56512fd35be6b787c89bb707fc0698350983f307c6e8447d88fa36ea6ecc0650b61375e2b68cf8839f098412b81ce9bab15cc33587c89ba715b42f74dd18fc615dc31585ac9b3315dc3158d9282e3) (q (ReplayFast.packedGroup 6 0xa92887c84f106d3a0e00f8e82a21b031c086815ea12f0a5c3dd476f8fca425a3b6c76f0ed9442e1998a86a2132f0c87f8838a20f1ecc3d4824e9b7336e43054ecf8aee29646dcc60901d60966273802c84670e1c76783ff13822b741198259020a36e2627c399189d0c7e18f89070636240a18fc32d063e24ba7afcf5f03760032882c23f0441440e0cd86b0a2030d143704e238ec6388a87fc77d007943f600d84c2a1730eb485c50fb86ee30c210bc217007943e60dd86d4a1ef0e541c9802ca1eb1f3c3ec86b308de164c879c81321e30e6c877c399005943b6407880b07362972875c39917ad43a64208f6ea1cf0f4c1814fad84723eb276fc2351dbd439607b802d02860e64871c20f06d1438641c883b04e6437e2a3803ca1bb0d9484c50db8ef21dec01e50d98ef200f286bc0771ffd43562b4856b1371434e3e890d186d20dac10990cf81d600b2866c2d905ba1a34083850510dd432e0ca8a3904720b62864c72b0df5431e316862900592e1e2e98b86a18b0c0c059830aa18709240d24323864638c2190c85510da0acc19050c190723e2418550bf93460ee44af50bd96261f1417750bb836224d285cc31b031131563f08c54a16f19d400650b5875a0622859c7370df142c62be802d13de138c30450af87360e641ac802d13de139c30650ad8226415a855c3eb06d209cc41f4c538296314a854c009000e11dc01581a4a14f18a430750a58dfa1bdc139821ca1371bdc84d86faa1471f4c41886f6a1430eb484fc31b171142763bb8cd90df620e484dc67b213309c410e509788da364c35586b1193a146c125802ca12b14f421e84f0a127002c275821ea1230394305508f8336337282bc14120ad42360c3824ea10f052c8434a77875629da845c7d101d60dba844c2130df140be366902ea10f050c305418986ee0adc52f8fc11bde29e41a6834b0a0e0404382886b1de205b40c4508580f2018a841c77d106d42060ff824ea0ff0a4c3de507d83523c6a83dc14700c507ae0f5801aa0f314d46c24eb18fa21f3c75850778de6184283ac095001941ce3e887cb0292052c182507184760a8a837c1bd15993a460b98e91034d41b61248368a0d721ac43a8204a0d3193c40e81330b913fa63b38fe8a0cf120c54650658a1a13ca7c2c94d12923e1448c50639292064c48c4ca39946245a830c7cf20bf1844304811301e94176260843d091d416e013863ea0b3253438a8948a0af016c07a505595ba256a829cadd12bd41464ba86171301129e25084a70a39413e2b4818d13a9413610a8368a097412430886090226144c31f50498a6a14242ae5047874a184430481130a2e18fa822c4491759410e0de8302a083084c81fc11b075140f60ff86fea0770fbc81cc783107140de13c8788a06b131c264851108ed40ce13581faa06300640fe502f803207ea7c4c277007921fe1c3887e9f0b1c545ae4e6383923c9226ec67909b92ed61898bb48f0f1c3c7314785821e00b231dc78500761e1a31bc637005218ea43fc38f10fd2a6e0e480da8bb3176454d44dd89ba3e2264bc43b192d34c63318f8486430c846984cd78a8e335a7bfc67b1efd3a3e1988e8e9c8b10a47224e478582391a0b8c22d02e119c633a86709af709bc6bd45198d321462749c1811d253cee0ba8f3aa05b131c29b84ca9dfb016c77e41d180ee018a00ac01503a140ae0d086b2a0531fa43ef4fc7870e0c8c7e350278cd6121435e50258fca11b42d8502397420c0a810c2b7148d2d961878b64a03f22f44da501d83623d8280dc2c70fbd019e03382dca0332eec304501791ee1be280ac7e905820fa41815013800e01f2808c00901e93bd61438ef4a01f0ac4523500d8b6211b42f185aca0170ee47b050099cbe21ba803c2c1154540163308b250d15400e53f84c2a0030c5417782db008201ca7ffc5dd0b593ff610d86f89ff706ec1814ff9855e3762145c3ff0802095c1454ff78eee21141ec8838986f30dc2c54fe38cce3f8a7fac7030f253fce1ef8acc9fe31dcc40d82611e3538f63808d6a86ff0dfc71e4f81813a3e027f7c233047210027f6c3bd10393fae38c886a9fd319845a94fe790961ef27f2c72b10153f8e0b3868a9fc304141ff4fdf870e3f7615782da9fb71c144e04fd981e629626eccdd905b5325e2338c969faf20747eac1330b853f4e1c586210fe93d6e1408f5a9fa31c74142879494cb0fa45324fcf8b9e2cea340c6ab0d66079c36a445b8d02116a7e6c17b06e13f2e2be87de98c71d946314fc984b20ffa472c88111ca19427e3c06f05c134462998d10941315fc5044fc587762a0a7e1c16f0f913f061bb87f29f7f149429987929f7b13bc3044fbb855e0baa7dcc28708013ede004807c9f6b07fc7d9c6690dc13ec62418a8e95b30cfc1824a9b86522b640378a9a9f5f016c30544418882123a7d6c23307f93eae51c84db0d113ea618581df06093e9e079836e9f4b0ac471b4fa38c361fc2626c38f189a0b827d0c7db0fa60cc41824f9f80ee178a7cec6170fe13e6e21d84769f3303cc3074f97887611ca28cc43b0a313e561c382da9e27173c7894db7856636da7c9c337019d3e4606880cf00a6028a5cfc327173d3e3e2648e5509953e3601a8f8b914a06da7c4c73308ca1bdc2a284469f0f0a843dc4f858e061b7a6f1c9af1bc53e0e49689511756) (ReplayFast.packedGroup 6 0x277c4ae892516be252a8eac00723860fcc05181c523b647543ee82ad0fae182c41b8c17081203348ee87c323be15944bc891f12661d5c5a951df8aca25ea8eec9a70f922fdc508858ea3ab0fcc003818503fe088401380f50c163ad4204840f1f2247528edc9a1133a24a449e91d98eae475e3348b52a3ab269c8e9898b0cd21c1437250bba17624828e9c97b14c224428e1c7e907be443a8ded1c3075646f48e651d194a6204a8e7c5651289471e161800b08e243e48e351cda39226428e5ca5113414726528898ca38f06140158220a37b00e417e91c3237e002c00383ab0d8e11c401480f5237947164d28b1f1339470e8df86a90cee0bf401d80390016001c1d586532382182406980f50fba00a4013811122ce11c424f84b10d9615243aa8781044206140d481c507be263c35f87c50cd22f341a6894aa37f0bf401c83a5000e002c23b802901ea470401583ab237e18342a3909b23254706329860ca37f0e941d591a5237b18348b9c641232d45ae3208889903a330217ec03b058e22248b58e690aee0d948b986770d4a1aa436481850fbe0bf40e251bba2b646d28dcc99312d246de2418b20a36b1a3465f91ad832624928b9d16b1cd20d644e391ad0a7e3dfc224888922e629de53b8cc0a367102420387bca35b22248b58e6906b245cc07583650aee002c30484df09da11cc36691aca35f1c2c6b551ad805a271c1d58449198246bc14f91ad049d46be66083ab235d46c666091af99e646bc521899ca35f206c8cf8cbf04662572660ccc1134946b60c391a8a357467c40d51a9a2b6206c346919f8ece264a8b9ce6901d615dc01d803900160fa48d289c909be11cc25a84b90d9a456c0e283e907b20d9416383ab0892057c8b987cd030a061c3468923126e33c48ba51738b5a0ce47c88dc4a2d722248b5919f22e6469e32083ab232f20744c85173911245ac8cf800b0d8e11c42858f7f0d5219dc163860d22e60d943aa81850352465c4c8519f8d8e194c3be9172a2d722240058449074a11d47bf86cd234a45ac320915b075620748d0516b801622241d291a5089211d4366919f0fb23dfc8ad83ab0c1a45ac1b287552352061c40d91a6a353456c1638afb0309332e66589a4a34b194c3be916aa33f3dfc8ad82c70756183c304836506b21904329919f0f9a46940c28187103a469e3468998a34b456c1d581a92342469458f8992a34b207c8d1c76716b624928d0c92b16b626628cfc3ab1026456c8cc881d199546761518fe6a3371f7c0c282fd0fd5332e4958999199635aa8ccc997175a24a28cbcb1f232b1b0c241896aa31b268c58f899aa30b120c4b6515b8cc219a44c9488991120b1c01c91850cee1aa48c68e6908da11bc1b2835901d6061401690f922b6093c14d86d4a31b22241d5918d0a7e3dfc8c9518d91120eac8c6849f096246442769193931a2644654881aa3233dfc31d8548a31b2224005847122e6142c7bf863aa30b4614734836506b2463400584df08e603ac01684b509da271c16384490da2066412781dd030a45a465387cd1c5226228c7c99b124e35b44ca518da30a39a41ac89c70aee22242248f7f0c1245a432083ab103a33028c2c449074a46128c5c81310160e5c4265189837606128c3c9a1133a2cd44cb51859efe45f28c1c7eb0fbd4606331868ca2ff25dc4bc89e112f545f64c6898913c2262a8b8c90f13c22432444c00b0ca645c444445d192ea174448551719f76137c87891669f77182430687cf06b2204a444c2c722e219dc35488891cd211b4237836506b203ac36a8185005a07741274889a2e21aa433b865307d20b1c01d803911123eec36581c5030a0d94306860b0a823ad27ddc6a90cee0f641f482c70016001c1d584710daa00a4285860d06ca028c0c281a903be078403f8fbaa2f726848bcc96f190226728bbc95f12a632044ae4fbb8bbe033418f8fbb126940764b0893d203a24a28bac2af140945ce00584710a1614442458548a2e3194c8b883590c1a39a41d2517187b2222436886cf22e2194c1638e690aee11a41b280eb0c1200b42a08199106e093c3e981dd030945c622483a51efe45be8b48ca722db27044ac516b8c1215dc23b84750a22127c2a45169934226744f08996a2cf204c4e386a508ed45961cd802ca2c713fc6d04a5b94b618228b0c0eb02360dba8afc02d09ce33628aec14702820dc28adc27507ed45660a0805b0145455e014802b074d45563638de89f7b15f47de5153877e0f044da515186fa25428a7c1af229b1dac35f514b852a0f6c210504f88aa2c3c51d89f50b22413c2c551498aee39a45dd860ea28f18ac2bb87e51aea38943988a5d0222046c734860f177616c268bc7bd0f6e099c11d86c905450f4646083d081ab035468b5145908a20e28a1c097067d450604c833ea27f0514160837118a608fc10f513d949a203c1cf8a5c9e631dfc798513b803a07ca89cc1bd061544de0c68852a26b0fbc899c3f1007944c62d78c9d00f944be0de8300815f16c405785a8a25b0fc404d830aa2570fc4894c0990601449e3828c9aa24b0f4c1b5512394a62042890c26b0f79447e2a3814b04f200f288ec29b0441446e44d886ea23313bc8524c5b98b60da288bc84f10753bae24c8eeb09390a9e0fd81f904860a9a88ac781107d444e82887f497370cbc5cd51118486)))) (q (q (ReplayFast.packedGroup 6 0x40662bb803b203149161b9921ca487016c04e52418e1635b291fc7671339484e20191490286484c3298835105a48ac01e826b0f7a48f6224923ba47245a4653cca7193548e64a5894913c22532915c4b10a22156a909c4032292050c8f6857705fa11243048bbb0a16150421b803b08e6003411284b501d216b401687cb106e482c8e183f3081a1014127818722b6484c50a520b8f661b3442281a31f770e8c127440388060e949158fbb241620b48d352378346093a91ac81d246726644cf8663234148c690f860f245f03cc006520b901620443e7920aa45748ac20182fd245e0eac224916b074a28244f8c9f10c1148ae20183a523360bf401d83eb13e61974304516f889245aa201c3a5233645e417e844922de48ac91783f5007a27cc30486410a8e4824423922108062042917c3a5233648a2915c3a523360eac224922b13e645ac304522d93e6183a915c3a5245300f4913c653244b27cc3045221908e1ef28b7c037074a0bf44f9860f22de1824910922380761972910c03707c220b44088bd10222404423b516f874a0bf44f98609244245bc320844924130eac90451ed80aa47b28b7c3e1089245ba910c26b04f245e422487bd075620b48b5521f8afe003250ac997133a28544d0521d994e1fca90cd1c91981483e4b585d712f147ae4a7896116a224a264ac47508f2002464a51798962144423c481f830e1a3236ec49f086a11d217ec2fd0dba485401e881f241e47ac8bc520f8cee1aa490751ff870e256a8bcc81f0dba45241ac89c70aee0bf45dd86090c82485401e83eb11130eac2248888903f0bf436e9215007a09c413c8577103e19dc354846d08de1be45dd91490c1245e40698111138e2a0401e82710cee061413c82c3055a1be41d592190c8247fc364921b2397472c4d2521b903a2a7c4a8521984d609e41d5882d0ab61ef490bd17b23cb479454f894ca42b052c0a18a58903f47ac40f51f5850e256a40fc6dd006e09d41389215096a48640c3800705fa2eec90b881f0756112432091f4a43315dc003914923da16b43e687d10309485e2bb860d20c247b42d65215806e1b74005800708e600a407a9148a3ef329c8fb8996a427329c34892118fe60df44a4481f903e47ae33d91fa903f0bf489a826b04e209d413c80370dba15dc0058007075611245dd91490c12034c07a91ed105a00a423984b5096216b43de87cd0fa2456c0c28bbd030e1a348f58dc28dbb0bf400586dd103e19dc35491f3241e00f4078814b0c1a2eec273821b08e21be4363878aa41f0b1c13a920d842a06128f9c3eb07da00f240fc6dd05fa002c2248477074a11d4015881f23e547de4ce87031341207e0a5803d07d6085454086411efe0b1c1d591f7241a06140c381a70d9a47e48ad868d233e207a906c7cd0fb2204c905c3590c1d482640e91f99332267c4f089a2a3ef0eac7bf916aa3eb20744cc9181133d47ce7bf82c70756183430480f106ca1f6401e8a8107d606148e6c18723ed1b760058007239a1f6434a8477074a00a436e8608a39b0bf48f984b9096a11248fa86a50d521b2c23586c723f22eec8fd803d029647ec01e81430756182c8e687dd23f600f409e8147075644d41f181c5030a0844379802d1d6a213c40983730236481e0649205977a33cc16d920300de24cc502891ea40724045028902a40325147528904a3f709e413886f8a3f30eac8bc91f90c82052c88f803d15021bdc13881850fba0ab4161860f01a60444086881323f647fe40e91fd92560c9c4958a05127d47ee0a583ab07c20ce47c891db23ba2a7c8e751f98c1a039401e8a8104e206143ee8608a3eb0bf48f984b10016112423b83a5233600a48bc803d04f21bdc8fa8187075647de8ad868d235226628fac00701ea183401e826b04f20f84416860f0f7a1f3c405916ea3e7002c23a84710cee1aa4014850b22f345e48cdc14b028618328bcc007007a2a0407a82710c1e1f740c2510587de00f217ec44905fa44142bb9179233612d423691f30cf613b437b911f0c1147ce01c803b07f20fd42bb80071cd203d48f6810d0b5a37443e5915b0586001c66091af03760cc4630809d060d46be792894f123225248d7894aa3e347bc06d89511292124c4a651ed821e03d28cdc03905fa00ec8bc83f9058644142bb800723da19dc35286a923e214fc2a386f7233547c62bb8c750aee00e401d83f90cee0b0c003919b9cd203d401382212335447616186d521f20cc40c2911d03e547be06d894ea3db00e417e91050016001c239802901ea39a28f4caff12e145e6882857705fa00ec01c80070756112432989c90c1239a426f854101a603d4013810f0222043411089c722f211b48ad91e923862ef48b491eb994e2a7c3448948a3d3456c1d586cd23aa479e4cb8b5b96b624a28ead1bb129246fe1588a9ea2f315dc005844908e619dc35286a90b5a172c8df83ab0daa475415687d702fa0b0c41b83f3081a10240f9800f23c245e48f2ca9f128632044a551e1948a25b28eac7df030a1fa441381df03ba108c1f951bf8cee1b248de87d7058620dc42283f2a37b1f7c0c287e90389441617e803b0072002c1d58449237e19dc35286a9237a133426f84ed0a8214fc23884b509721b2c3639193075647544098a4d07e60b0c8828185035247828f1c0cd019e045403f51e1931a) (q (ReplayFast.packedGroup 6 0x281448c4dc1929e24f46e08928a2d7252452f895aa23f11241d5911f03124824315916b2431448613c9120a4330624904911f0c560eac224921924124adc88f81890c561b3495852b78312145c90485771bca4a6c23952b181b6252c4a4894f20c62cca92ed0570c21447e0c492090c56184c224925d0ca648ac88f525da41215dc0c4925d001210dc94c525da41215dc9548189218e18ac2d18517089211cc258925d25624aaa95ac06101e94ac630992b12566100e8ad8402a56721143be8e1ca563184c1f987e925464ac48e1854116924a62958c77d0cfa20dc0c181790f66093c957c373255b1fd44c752ab807a4aa601c8143254f2eec30852a38fd24a7e63f87dea4bb062490484b10c5618b42d18577089200ec01b827904d62eec30880f500c2209c3de923aa413062428b8449074a45e45638f9b001215f417e925d0c224a7c0a5864113de4a8c01e83f50a8e4824952c29f24414a8e0a59222a53f052c4f7857d0016002430988330ca600f489a827104d6456c950824f030e269c346929ea54320245ce529f967625da92ec189158e45e41d283ab089249748b58189253b2b1c2be83a52537002494cc2fd0c214a5e7e7897ca4bb002417e857d0c26184488fc14b105a20d4329803d04d6456c3de8403a3ee1fc450a42fd8226050c07a418985fa100c0c4911f0d2a47ec92e8467242a4a4e949928ba35e003292ec403223e1a548fd818905fa4a2c0a591af24ba4a56230800ca4bb4a2c0a581890806447c34a91fb24fa4a5a88fd11f242a06249459295235e100c17e925d242a379494bd0df25214a56945911f242a062401d83eb0cb94a4e504800ca5170bf420181891bc728246f1511f8312100c1d2928b223e4a4637b86fb0fb20d94307528b8c1218343ec83650df9062620181890d2a47ec17e928b251f052c93c528d829600f2945c40303121a548fd82fd1f7a4996932800d245315fc91452658286469e006857f0c15466e93e91a708e1378e7de800c8313062417e8403233648546f187cd24ca49e666b803ca4cb15dc914c609242f13b401e4de383120bf4201919b242a15dc9129229001200f4734854723da485c6f1522985fa100c8cd92150aee48a492ec45f001948a66f2860f01ea00a40138f972149472e4e4803c9bc7378c8e58472a44b15dc304860b1bca47b490bc4b50b59062617e8403233648542bb8449007609e48fd89f1135e378c32f87cd09ce003425a84b10b5a47b452c865d0aee435c135827104f20eac1f783e1105a202c3de9279030e0c7c3468949132e256c49b81891329466e1d2919b13e200f44f9860919ae151c7cd91cb8056426a8d3c02b214927c613c8ced2135100e17e89f10805406650492130c1127c680c91a713e146be01e853f1f3315fc7cc49f19412484c4f85019a4ca0fac4fc83eb24ca282490992288807100c3529225203238942028812a033100c8d79217203211b41d5921b2396449c521875d1335486e4cf89711902268a80cc403235e485c1d586c924ba4064320921aa033499480c83f8a4bb485c20186c907564a2c320881d24b94a2e17e922507b6089420191af08de15dc354860922922eec2a08535242603a40168e1d053e10141275289933a46dc4b74b9992e224ac5cc8914a50f290c942c96b124a2e644875283933a24f45d58928a5032ef4792894b239e291a90dc81d243549c605c81f29f073e0c48c521b92a224fc15b91fca35f485c20183ab235e1f54938921b24fa183c0698641103a25448df89a4a4e3182493e921b8d8e49fa8d7d217075646bc320921b22a349bc938881d22a1486e20186a5242e46bc17e86950d8e1b244f9927d0c820eac3ef82ad0c1e034c06d921b129d46be17e89f308061a5435282fd235d49fe1d59192a4eb49d44bf527d8a1610dc23852538eba2532893c81b12a2267c89389a2a42f489420182fd07560f7c929857708da11bc8a480d324fa20c441988270c122eec29a921301d200b470e8bbd242d49f691283df08061a5435282fd0fbe017c165525387c20f7c34a86a513e6494c41986090a1610dc23886cb0d8e49ee4c6898b126a47644905253a4ca27e48d75225a4ca494c1fa803b0cba489293cc079074649de127802c8b9346142e452758b9a25c2939cb4712e149c63f9881d24d549be4ce89a5166e26825ccc48317314896932925307ea00ec5dd82fd244949b64a58705129949ae4cf8705134549a64bc8965190225ea929d2531066100c34a92650ca62eec35282fd13e61f7c307805f220a0b2a933d1cf167e2412932c0391776466a5a7c2b1169d498e4bf8951133e49861588d2ca4bf032417a80d0a4bb036c4a8525b86ea3a9292cca4312b9494e17e925313e6182c30481431776495e01d83f2a4a7100c34a86a505fa1fa44f991af8fbe182c304805f2425100e2018577235e0bf48a480f3242618241ac89c7242a0eac224925322d52bfe0d88afea4ab212c3de86cea4a70fac914488987d22222909c437001946be20192150aee46bc3f189c72292202c8f684051ba212d46f28609105a488c1fa51afa42646bc1d584492431494606d9238a49f0c5416d524d927a2ed4489524b862a24fa8d7d21308060eac224916b089233048ad91aea49347b48a451af8aee18248d786cd1bc9491e4a5894920c64602444c6411111) (ReplayFast.packedGroup 6 0x47f2954c14b255147f67ae86d0a36311b436a4f5d83120bec5af90c705ea0eac8d886a91eba0f4c1c9829f049e084c8fe8cf1254f290c90bc92522ea24e28fec93f055e47f27aec18905f618ac17a85a30b4a46c4354846d0d2a2d7c863862d0aee3d74224884b25b6485c1fb87eb007203c40a592cf254d485e4d5801f07560f9c0af925f17324a1c1099216a50f26ac94352db807648ac89051b183120bec3158b5f218e0bd41d5844923620f541eb8393053e466496d821318e648da96dd15b199646ec8d551b18312145c23984b116be0bec863862b0b4a168c2bb82f50892212c89091b10fd60fdc0a380f102964aa496b87df259e4b6616381a2a5af1f6c33d92b6a59f084c3ef86f90f460d528d8c3ab07ce46c410992ab807a436c27686faa42f485c37e4b5f83120bec31582f50a2e184c1f583d907da2d7c23692ab0d92158424592cf25ab45ec969c98b20a72b5c82952ab85f62d7c23686d503120bec2d18b5f0c56431c2bb82f507d20fac0e286a90d2a062430992ad06e63df43ef92ab106648ac3da8535251e093a968c2c700194aae1ec87df104e20c468b818525552d7e0c482fb05ea431c31585170c261124705847309620fa41f683d907d60eac5af8403259f00f4632c6530f023192955d22f06dd2d7e366919916be084c3bb92170df54a6e3bb86f896bf33cc8dd893722ea248a17dc18905ea2b1c56486a50d2a1aa436586c705f62d7a93fd1fb04261be437e84ed0f15480e167806f24052d7e563851716be15fc2fd927f215f3dfc0064b5fa4fe47ec94d8b5f215e13b437e928f86ca1842857d1fb0f161be41b087eb15452d7e1f383d3055242bc5af526992721c1449d51f193de0e646ba42fb83122b1c56486c70d961aa434a86a505ea145c17d83eb07b20aa493490af23e217ec7bf89f2a15f27bc8578213049d47c61f683eb16bf18fc0758b5e9817083c006435586c20d5412742fb87d22b1c17d89a70c2611248f842fb87d60f6415483e90756112417d89ef0732093c6ba83611587209c3ef42fb8c2633cc8ed89a718161f1c8ef8ad7124a281449c42f583120bd434a82fb23f62b0c005928f07e94a6e2fb86f70a8e1e2a7aec5991eb92b0e56182f50312184c1d5929b0c564afc36492ab23922542955caeb131d4a6e309844915921b2c94e4ac385f60bd434a8189158649a62fb88350ded2b0e0c482fb07ea2b0c315926883e303240f880caa4d34aec0c443f58afa0fd2561c2fb05ea1a548fd86a50312184c56486cb0d8e49a42fd86f70f022b0c94cc3e3007949a68fd85170c262b0c1f191dd0c7e45460898b5fa42e1842561c3ab0892269c59d8945123e25ec5af89548b9b0c7450243f5801213bc94c42fba4d20bd48a8846708c2002c17d814b03121aa43528517089217344f7865d00760fd41128ac314a6103412745cd8c261732934c2f522a2119c23082fb029606243098449105a194c01e922b2242481e4d38b3b24d1454694d8189240e18ac17a82fb0c820eac95586c922a14a6e0c492070c560bd423682fb0c26194c915882d25364b2e8bd926d95d649b43f8529b8296448401e520785f6062417a86950d4a184c2248ac91eba12e43659207253949e62b2897ca40f052c2fa86130756112441688330ca61f7c903863123ba35d4732837324f20b1402e80570672031c9025279875644d4051833923c64812903c9a724f22bac94b45cd8b9a2bac90342fb85f615f421b929b031117364a289430b9a49e2903c97d12de173459d42fb85ea0bec90392cb08da4b361d591c924354b2e90382f507561b24955c0db1296290c4a8520785f60bd42bb86950d4a4a8c9558189218e18ac17a846d0aee1aa430983ab08921b544d5920707c24b2c007917b23c22bac56b894aa5970a6c8bd87f5126a0dcc127822502f607cc1868337177a2bac963c2ed01162412955c18905ea1a9434a82fb0aee4a8c954862b218e18b4354861307561b24955922b0f6a00ec29a861101ea001c112824f06e633c49634de19bc2259a963c7f51b814aae863862b0aee4b1c1f092b325554b1e2bb9207a552335c1f942fb85ea1aa434a86a503120eac5648f5d09721b2c36382fb240d4a764d380db24f325148e7858aa40f4724931511f830a003266bc27104d63eea17dc61308920bec4f78631134e335c8ee911f23e24aa41f991ed00764a9a88fc9a70892447c8f8c5630b1625e44bd891f23b224ca8eec8431585447e95483ab02be0fcc01d827104d62eec127861106e6415c9034cd7934e184c22487e9253e158c605c58b12e90bee3098449134e0bec8ed87f516760df44a243f9800e061405182ad019247748ef856518150bee4d383df0fd231fc3ef85630b164ab44a2897d06ee255217ac189223e4a740a585f713e20bd486f89ae85eb447c0c4929d0bee27c40a59279218e31cc31585a50bf217d428b844908e612e42588cd7258e19741fc800d0a8e31fc37d80631e7608ec17a82fb03e647c2963c14b13f1335e0a58c730d9a4b1c32e8cd70cbe036c4a492c9a0c61a32963c14b105a20d43298e1d226a0fca93cc517158e3e6c0059278a58b184c4c792c38fe22bac82c4c73842200f433d8c72a5830f7401e52bf81b6251a94ec189253a4af631592bb8c264ae64c7894706fa4ab295bc063001948664228e1ca413))) (q (ReplayFast.packedGroup 6 0x431c8fe93091b824bf4206851703121ddc56390c71ad247f42d284491e0e20f43e987d7196a17fc006930700c54c263bb87e91e0e4bf632a85f719da00f2838c40d0eee06244e492fd096241c4422883d0f7a1954862c299007941c68628189081a4bf425a86cd09721ddc2248dc120e21f343e587d10dee3c1c1d286550c0a169c1d1833926123e440908cd322be018c923530986720584066930781022ef467891cd260b25248318da4a39b328c17683ad12b6321c48d5071a5fa1b3425884b5081a1ddc8e687d30dee1be427383a50b5a4b2441287bd04ce41c2964c60b0f0a0154923cd690019473697e84b5031210343bb8839239a1f6c65a86f9074a06042d6920b80ae00328e6c189081a3c1c32a877710724bf436690c5096a37043ef865f0cf64c149058449074a1bec30781ff01a62ef48e6924725914c1601484770b5a4c0603c800ca18b062420689c90eee1fa477b8f071072195463f93010f9a32d437c83a50c0a169c1d190c522be083401e50c5804e04846bd90c502c14c060c4840d0fd23c1c32a877710723bdc97e84b50d9a27243ef867b26024c0c905c4690b5a00b48f6860f0dea482a981c3a5007a1bec307826f20ae0c2a980c02908ee16b403d8079067e4b8a97ec189081a1ddc6f284730dee1bec307802900561f4c3ed81ff1af6034c82b909d0616211497e52ff95ce25ba97ecbbd128e491e1a8835306fa25841d6893c881b103492387cf0aee2b1c23b84750d9a4ac456292fb97a2204a971c303001a06fc01e5247a5c61034366844901b6491a97cd1491ba24bde0a291eca5c74b8c8b7847308ea271c3a08bd099cf0adc673525f8c120e943f1925ea5c74b8c20692f38c8211249798cc0a5eb1d9c8f352f39032467c91f92f1997e262a977c94f078624f2976c9cb12dd4bae4a7899d127a1d9c4e24beda5d624da1c0c2b707862fb44e28ec31b5e29cc1c08c3f11614bae49c8ce319714ba60e1822304f54b9e4a483b312b54b96077803ca5c74b84366840d25614b866f284730a2e182296fca4313154b7682b8fa8a56b253c1d98960a50f1d9c5c751e792960ecc4ae440d889210343e78577158e11d459186cd22d7456c8b591e6881b0624206916f16461f2c7838f3113f545be3158ac6881b1034258916f0d9a06249438845256a27ec3bf92db85321ef296cc65500794ad642286cd0972411c783883d0f961dfc3be87a324be2eec2d2861122b200f409c84211e8a0cf2943cdc1089245aa6e0c94f125224f44b0831d075a370292fc609244a00e45dd516f83121fa478386550ca6497c8b78f310079497e33e8183007a05fc3bf88390f6609ea8b7c40d0d9a456c22491e703121fa478386530caa00f40c487e9081a1b348b7844918fe1f7c2d1914901a611a43bf88390f66497c006805b01d20c2c016826f2415497e0df827b03fe48d68dd91cd929246a6158919786fa0d428b9c949169e256a8b7cac708ee0e943f38eb30c1e00a495a516b931632f665f8988881b06248ad84491bca11cc23a86d3005200ac2888517214e469475980d301ea001c01e82230efe0a5c13d87bd035206f4420884521be32f45de916b06fa10346748938a2d725245458942a1bf265c545896e997b46fc4a48cbd12951ed649c8bcd19d110361be8c9b162a338c1aac3ad12b50bee8b587f515ca2f3217ad2d906a9062617a81890a2e0eac17d857d086e10d486f92a90f6a1a94354846122de27bc1cc8d7522fe00f48cb856123522134206824f06ca45cc30851a9911220ac2a4519785f60bd42be90df25521ed4354818922de27bc1cc917f0d4a18c423384610012184c1d584490d922b14593801f07ee057c2ef807f24be4a1c967516f85f61ed423382f50afa437c95484370312145c8b7517f84e209ac127516f8afa0eac31f80eb0c2219044449196a11b1844089863e8f6b0bd417d90df0312184c22487b5211a18ac20150df887610dc2be86fd23f626bc1b286110296437a846c1890f6a184c22489f894ef27844bc49f99f9e45fa444c3eb13f11ed617d843b086e0bd40c48a77218e436417d8a770312431c31585a3087610d421b857d05ea184c1d5844925521ed444483d322de1fac30883630fbd2d7e18a89369113062453b90c705f6117c369829d0892184c17a8437086a18ac2be92a90f6a0eac5af8889198218448d4836506b242325afc84b25b60fda3dac57d07d60f645af803d0f6a14e4308915b06ca0d647c0c24f030e386c346905494ef0bec21d843705ea062453b89ef1f02436610986fc9f0329dc17a818913de0e64318851708f21b3425c84b522f20bec21a84370afa002c22492a91f020f54952803d0a8e068c308836521b13e061cc8b5f239a0fdc005800907ce0b040af803d246a1f2c03f925f067e3e0291ac3ab101a1e7c2a48641246947361d5827104d647341274a7785f615f453b9046a59f3f3c4bf50d9a20e093c89087a31ebb152401e4a7785ea0bec21b843522f22d7c21d8449029629dc8fd90d9135d2d7e1f583ed007a194c3be854885f70bd40c485170c260eac17d862b218e2d7c7ae91fd259e1a5493f91b1a39246c2967c18905f62d7c28b8f5d23fa0bd4224862b218e184c201927f0cbe0eac8e48b739332268c5b989a4a3fb1b243668472a363267c4d18ad713493d767ae82fb2362) (q (ReplayFast.packedGroup 6 0x396a933c7df1f5219ec91150a9a4ce24b2664ccc905d245bc20681890d9e1b4425a84b921521f8c4e384691ba2202c912837323a201948f6811b109a0e847348825105208fc98c90b30fb6488c7d48bbd001a435c18f82daa447014c00650a9a2de11dc1d28029005618243079219174a03d482b86412446034c0038653007a42943c187cd0fa61bec9818813149a07fc1b9815f019224d48549266a3f30eb44aa50a986a20adc49a4df7977a2bc2664c2e922de497c320840d0312112436786d1096a12e497c8477074a00a430792192636415c07a8ba525f21124329803d19921f2c99590a9177a1f2c4d3915b23f2210c14a883904ee07cc19b8df6a3f32ef44d3915b02be3e4e0648df7a3a62bc453bca7712ed33264058ca7904a0182563ccc923f10ba620681890892329c17487d90aee15fc563847708ea0e94014802b096a12e437b86fd1c524294961803903fe15fc2bb87dd0faa158c4d3878b0caa1834069813902824c2c03f80c9177a3e4c4be8df712253e4e7c992d78cc22622961c0f5042e151c30650599c52139c98c86f9041a4bf2714c6f704e61bf25b9c3150652240a174cca7081a0624224932d0d9e0ba43208e29244611a49618039006e052409f81450f16416400692d716e61f4c3ed8fa926952dce4c788490c821be411f823b083e2dca98fc5ad0fa2018a96bc037005a087403c92d70df1416632084490cf635a437c8d7b030241643e5830b269541664c787df0fd63ccc5b9cb73103a4c7c554905913814b0e2068ca70d9e12d41748e29244632dc32e84ed0dee1f3496185a524314b0e4c785ad0c264b0a9a5d34b16e64d3e3ae893b16fe25329a6c19903e54d2e40c8b73933219845b9524f841a493c0065223958e11dc1d280290056183c36c8cc3000e32dc91153498df600ec10e4e2985d21034653932d0d9e12c424f84b90312319432a8e290f9a1f2c3e893490b4e00f499986550f064c6437b86f9107200340d286051af6099c427806303e62b3419b8cd2a6930e9437b93278f0600f2714c40d194e4cb4367818909720ba424f84b118ca4c9c32a8e29268f431c9a1c5f7007a4d063c18cec9c531034653932d0d9e12d424f84b118ca0ba432a818909724c9c23485ad00ca4d04714802ca49f06e40c24e29831200f43c1828f041a4ccc13d81d7037a093c5de837326864d14714924f12794d1692789369c531c547145343a49e24ea9a0c079267f00f43c1933ba632003299cc7151e954c9e32a8449158e11dc1d289a7005200ac30780d319862e9401e80070f06429437d865f0fa607fc6bd90e104ce4cac42790a9177a07cc19b8f93258b25f453089129f274b0c4c4868920b21fbc1a842e9881a329c99686cf097212d40c48449208e11a47c992c50f9a1f2c3e893270b4e182430584ed265e4cec016905705d245cc65052c5881a329c7c986cf208e11a425a92c526714cf60cc818485d30ba44c751739e8a033419b815e85d303d40038189081a329c01e828f01a6212436784b908920ba40c390c303ce106c8b942e9807a083437c8277051e0ba412781f3066e0e8a997c0370f164c3a174c22701a6072436b932b007a03d45de8251051e083401f86f9049e1d541b9932f0fe641641a8834d02da081c45788ab10ba228c0db82e9090a2fca99dc0d31092039408880e9021a00f40068217263206e40c2826d030e107c8b9cda513324b9c8b953398c1213b42d6922525924cde01b878a9f2710349628f92a66b2bac4a653338f06083437c533181de003270dce1b0cc2265a7c9cca7265a1034367849f096231948238469097207240c486090c163e4c3e687cb0fa2169c41f883b0eaa1e0c379884f007a04e40a080e501de3d14016800d044e0a6c0cc824f030a0dcc0d481bb265f3c6c49b890d1c661afc18a8e3110a13e4e653860b0c124cb420686cf096a411c23484b9031216b491292c90f0a015409c87550de61bc400681991f261f5c3f48823030a06a40ef81dd0842093c1b9932f1e36265a997c7f320b23c6c49b89952172256a7c9c141027220ec6e28f93109d4cb620686d0a657490c01e53299936252a921c1bd06060c2c19a9242a64f168c5635325a3ee1fcc8b45323907e41c43045321a3ee11244c48cb913154c7e97389610926257a98ec641263747e4989cd81103141c62a08bba9993332491c4ca7881a48f250ad239194e2852206c189081a41c48b79309262a4c4c8fe86cd005200ac28592e10c1e1b6498d53158fb21f3c2bb8fe5074a32d2989c40d031241c48b792bf26131ddc4208b23260f1f2c41c5071881a112483887d90aee11d41d286cd0dee1ddc9845071889241c498a9071081a112498393130db14c1e206930721b61f34838840d08921bdc989c4e726254c1e838840d260e47f436680290056142c970860f2637330c00390db2447488c37d531792a2465c4d25307881a436c20686d3096a41c49839316a63319ec10b86f8a62f11dc1d2802b0c121bdc37d867b2447488c10e53158a2e4c4e8fe9308a62319ec10886fca61f0394077930da48e00b2985c14101de0c2c0bd800ca2870c2c181914300194c2606d9304a60f16b490c84ed0cba489297ed3010059486630492f70c1d41c6206877720e2145c56390c708e612c490c840d20e2145c7058473096231940c48777158e) (ReplayFast.packedGroup 6 0x367c0f88577144a2724174846d08de1aa434a86a5031211242f287df055a4d4c4279251105226ac98c86f70df218140ff86d514de0b2c01f8057007a32942d6933304ce178c016833701fa056c0f98121001e0dcc8f0929f148a25ba94fc935128e36266f787f30fea0d441a585070782217c6c452518aee27249ab4d9f83e215dc51289c924560ba435486950d4a1ddc98c86f91b3e494452c88250f7a345c14f8299043949463bb931926aa4d6466f4d9f944a0ba434a87770df207fc0f8857713924c6423686c90d521a940c487df1e0e20e415686411356211494f800d007e00f49998dc119be03f449a894719e60df43f987f50696141c1d6891b12a611f46c84a2585d207c4236846f0aee16043528189229247b42d685cb144a367c3eb87e90daa178c0528bbd22f624d418a92c9066e4944304882518b200b407a8227053600fc20d83730fe61fd416d850726cd31660888c58a4a345ec22486d50d5206245dd803b24a200b407a82270536001c01f81c7044a07cc127800f06e647843f987f505b61c6c9b3c1091b394946354869502220434928936383ba10626cfd1ed0d2a1a943ef8ba500be044408685e326c6367c8ac86d503df0cdc06381ef08314d96414841ea6c7367c964d0b522f5339e086841e944b0ba40f8846d0d92007c3528577229247b42d686a90d2a062451286530bc648ac67387e9104a20bc8ac87bd26c64314964536399be4d86149803ca5930434715c339018d339e364801f23da1f7c5d2805f022204346cf9159018e0ce4422841f0f4620e2512c46d0d921a942bb914901a61aa434a860926462eec66487d70fd200ec28f8845038a494466f80f5000e00fc112910706e628944a7896119ce24f2512c7f3144a1f0c3e3856f1c5633a4750894315fe2462750c34d06a20efc1e08203136d38ae4988917125a24bc1a684830d820ec469d4a25928e24d415b8ce91c561f220f8c2e9031207c43ea8a251e1200f43c1931913e528964d3857f0fba1f542b186a90d2a112475086410ca62894006803d19ba20e442792c90d96158c2e1808124f64d463ee87d5037e0c2a964c9a704a2059436a89750372163c7f985c30b82366c49a8ea78122396a512c4490d8e1b242388029003e177c3298641134e003401e877f107221140af8ea7014625d42c7806501922892753c03d037e0c2c04089a70b853a862bf87dd0faa1aa434a8449107620fc783884f20e2183407a8029004e044408684710d963a9c20c83f90f1208849138185035207141998ea0a153298c4ce4ea1934e474c5b5c9df13150fe63ee8cdd13e507c61748695031207c44e483f91d4212d425c86cb08d642a43eb87e916da4b24412882f0c0a4c6437c800d007a4ccc133802d26a22ef479c806319a6056c7c8830d134e2daa79cc11b1e712dae3208081168624cc5b5891ea5931a544e48ea108d6182c964882326bf4c649aed355005a4d66999803ca6ab03a400650a985d21a540f889c91d4211ac25c84b507f2269c35284490bca1f7c1569355109e31fc9ac864110524c6437b86f9001a18140ff803f00ae00f402e9333005a4d6c96289a721514d6e0ad80c8a15303f49ae812102b642a41be935aa6bb03f41b98117019242a49adc35106961fcc3fa812f01be141c44891d31bde217a9acc9c903124d5e993883ea6ab27240c49353a64e20e29a8cdc1216b26a44c6894712b242d449a52c993920624993883c96db2db43044ea1a4fa2a7e714803c87f31a5436387772632466a0f8c2e90d521a540c48449153e07c43eb93230c82194c5dd860f24322e9402f8029021a11c425a84b90d9600340be8181058645648ed80c907f2326c85441f183120ba454f81f10d2a1a943ef87e91d421b2c93d5251977600ec01380e9044206149094ea1a4fa11c436a86090c1e194c412803d22ae0a54563c41b083e0cdc60141f188921aa434a884f1992182430792190ca607c43eb8ba500be20e4014810d1f121e24238800d04e612d425c86cb0586476c1fc916c83e31a5435287df0fd207c425a84b90d96476c563898a99932eec838865310792b1e304860f2432190406991590672033420641f1a4fa11c42ef917b0daa182430792190052262c3208e6501a6415c0f8840c953f0ba434a86a50d8e1b2493e84710bbe007c304860f243200a428886410ca6034c01e8ba520ae1dfc3ef87e9104a1ef414c815f019237044c5840d977a42a45238a9f0aca45ba174c40d19921f642bb83a5158e00e401b82e90dee3a843c551f992be0eb449d516fa3f224ca7afc58f0212162a174c2e922de33242bf857708ee00a423a84b5158e12e43ea840d08924b243e7880b1026158c4268411082a01fc06892511ebe4d2e8ad932d977a1f22964c0370072062432a91f58f1220fa8b3d1f512452b1e664857708ee00ac01483a50afe1f64174916f158e1bdc37e92c321492b1e1748cc90aee0e948b7857f08ee00a407a860d0c8211d425a87cf1016204c20684491d422134208841524a201fc6308f5f158d3a861748cc90aee45bc23b87cf102629345e84cc985d245bc2068cc900721b645dd84e7074a459c52987e310162134174916f19921b641d28de5096a374403287e3101600e45dd84e722ce0dcc25c86550c164b2409c81411b8a1bc441180cf1e5a0c347505303811e))))) (q (q (q (ReplayFast.packedGroup 6 0x15dc36c4fa59b0228944e28f0da402252a734c1491e1937ce6f98e690d963c8e4c89193144a0f0c4a34f0d82821832734d27b1be700e45dd80370d521a5495f86cb238e00342bf86d89b131b2495f4c999a2e1be262cc959171e251a152c2e9054a1b2402e92be92071b643ea930b1f4a0c2a152c05d1be6362417486950d4a062415286d5233615dc2378d27120631644248c990fd61f7c734865d14b139a60868ba499333c8c0f6841e98b315dc6938037265e1e2c42487eb14b21be43ef813f0302087414d841e854b362402e82e90d521a540c486cb08d64c5c4248c99054a3164693c4ed1e1931660c482e90d2a1aa402e8d891be61b2c98b884908d63264152865d18b1339e148824e98e70adc18e8d2698b30ba436584b9096a017434a86a50312182c8ac91ed0fd61f7c5d28c5926b60cf2152c7dd0afe487c734803b09da3c2c63986f70dfa4b0c30682a519cd326601c8037265e1e2c64c841f02ae04fc016860b1ad2487a98bc05d120539a610b8f029be7362402e82e90d2a06248f086d5233637cc198846f10923c8c20d8295053600b462c81571cd200f2925c21703093e960a4860c9be747846c4805d05d21aa434a86a503121b548cd857708de37cc2cf8fa524961974785c4ed1e15492e01c803718fe04fc0a481450f16018c090930c9f4b466c2bb8a590c1213b499785e3066a00f40de830100b600341618cdd263137ce2bb85ad00ca4864276924b14b219046f9894f12c22aa44d24df39be63e9440c83251be93e9619289629be726ac6f98fa5239237d41d992529f4b3e944a8524ba65e47b28c1c3250465416612283a69b13416402e82e90d2a1a948f0919b08de460c32083730bca32dc37c81ff047e00b407e9317269e492c5de8d88a62f4d4c5de88191b130b6c4a889a3134a24fc98b80431b114d4e40c924aa30715dc304860b09da4cbc97191829be720646f98970a33749f4238919b0dee1bf47148029000e4b0c01c878aa3c301748f082e8a5c704445d250598746017417486a90d2a06248f086d50662455c238857725c631fc82c84ed22771bdc65b8608a0b344ec82c52e3807200dc997878b14b21be40a4823f1af60c028f0c6cb257d44ee198803d037a3a3c14a809722754166781821700193c0e37c8f89223d3a863ee87d525c63c0c9a849039322472418bc95903df0ecc4a3405d85d21a54352818903de477440588131646478402e905912063b740888ba50fbe20943048bbb0a3e2ef47a0803f01a60dcc18b9367144a33a47509201928632044a64ea18ade3a8218bc4b5097211b436583169dbb182c307865317750c5e1b98bbd022247b48ac815f062d240e3f487df05860b149098f410c1d01768f082e90d4a07bc409837310162c8c8ee86a90d2a17944e489030caa209441487df26321bdc37c82ad0a1607fc461823f005a35ec00680fd0236045c01f82c500ba480423886d50b0247e405289a91dba220c445894706a249461a59205825e037a900c4b5097211b43658316920747844e486d705d21a940f7881306e6202c59191dd0d2a19fc305860901a604442859057005a089c999823f007a42cc09c80ef104600343ef8165055a31fc48186d5039249428fcc01d067607ca481c4b5097211b43658c17062f0324900920522de47e4752890312020c5c48351e1a3c24d4c2b19366a6a300f49a8800ca6cf251c807898aa6af20fc838860ca6a71f5417486a90d2a062478493530dee180441f535387f200f28f0c2e90d4a07bc2bb857f0faa204c59191dd0312195482c800d107e47845e88470a3c300dc2bb87dd0d4a204c1b986a90d2a062422486cb08d64cfc37e81850c0e07146799197013205340a78fb9924226347dc8958a32f269c759c97514c2242a0f7c18903de19546cf90591d661f543ee85770afe20ec41f91970019081e1a8834d04ba081a8cbc03705d21aa434a8449134e213c8cb86cb08d64cfc0c291e103894cfe37982110c1a4a7e072802ca3c32f3c962894712ea242c1be85d8a32f0ba434a818924fa1bf430681ff2616034c4c78bbd232e251a759c18903de19541748d9f20b200dc35486950d4a3acc305850b01ca04e4077930f005a003437991e10fae208c0c291bd03be07742108fbaa4e3120c36151e183de195430580ef001a05940728eb30a1600b40c482e91b3e416498786f3028204e406986d70d521a54352867f0fbe20ec1568c7f23c211b436a81c9055a0594113884f0536093c1b99251928e24d41a8834d04ba081c455889b032e38ca8f0c50b005a089c30580d3089249f403f84b50972032465092c523c247d61be8946a3c348041a8834d0fe61fd412e82070a0e22bc439862112e9416632a803700722eec30487d523e9367e32a803903123c1c3ea8eb30c16142c5dd8777261d2d3601e80e914df4ccc0164a4586fa0e1c4a04a25926224ec640893883e31ddc41e41ef85d207c4236846f0aee1aa434a86a5031228944e48d9f148a1f5c5b686d5169a07bc01e87832666416414a86f9005a16b465280e914dd07be0c482e90d4a1a5435481f108da28946cf8a450fae1fa42bb8b6d0daa2d344e480a303de2964417933a83df47b407a85ad022204340f785e2969b15dc4e4884f267e00f43c1933320b21be441e8d7b0b5a230c3028a6f8bc62d349388062948b) (q (ReplayFast.packedGroup 6 0x17422486a50d2a1aa47f48007058e1f7c1da86c90d8e007c44c8d9f10260e641cd8cdf1c5a49f430786d906be06140d4865d007607144d585df05ee0bfc8f1937a9b3f1a9434a86a91fd20ed436488990d8e017430181891b3e464e320918da29626428bec2af1d49367e1638e2d041e28a41b481a90726464c6cf8b1f12d6120c2e98ae70f861b026cfccf323262c7c4ce896b12ba120c11988170d85226602e8603058e1f7c6cf88990ca62094915937891330b1c3048e2d1776083c01d91bc876b017435286031fd206241da918b0d2a1aa444c86cb125638b4867c6412296486a716c6090c16142c867492b858e083c5148369035243e41c9892b231a2d5c716492b935224ac6c0881b14c643ce49c83b912b924ae4cf89a521e6298a44cc695058e1aa436a846b113219046ab860f01d600b4107836907264c4c4954899858e182c075802d041e28a41b481a9072624ac6c08a6313150ed602e86a50c061a547f482c70fbe1aa40c484491dba1fa407880eb076a1824329920d007a30540dc86d5096a12e4236846b182e269c016839302be0ce49ab43b59dba03ac3528695058e1f7c3f481650d5219fc2858bbb005a00ec28f8227041e28a48de8369035207243658373072628944d48b09055e38cc17581970266226443b83b504ca298c4ae4fe980ba180c80c8d57246132e68c08cb90e164e2a746c993124a24e40c98e329cb31f8c72c4a61841e0da41b98399264928a61078184920724ec70489168dbb34a494246038afe15dc3ee85630f9e01740c48449145211dc23a9179074a1b74014802b09ea12d425c938d1016204c1b9839722fa2c8c98a86cd0f3e456c0d389a7234200340b2860301e218341b8864102f6240c8d58fe90d1a1a247af858f0b82170c11b8041090a274a301c5770afe01fc0af915b0aee269c8d0857722b61f743ea8563235a1524301837102f63a34040830b019246ac7f4939114c2064c48051ada2b61f743ec920d26ee06a48d59391163e46b29c9c1d704f54e463468e33126d4e3e8ad86bea71b15dc51483a50afe01748578a2922fa15dc23a86cd089245aa9c5c193125145f62bb8a29074a15fc02e8449215e45f2879d0f313463f6c4b150f38eb2205c119895ea17f42fc49d4a298afe00342bb90f324fa01747bf938314524e264c8898b0ece4d6a514c57721e611c4288927d0d521f743ea87d900ba06246cf8a291e0e21143299378a707262c4c68c8112cd4dfe00687dd0fb24dfa9bdcb99163e4a129abc0d11d6543ce3e7805d08d643cc354869500ba062424f84b10d9611ac363857f001a1f749ab899127063dfc93d937b0c1a46440789376a70726443ee84cd0c0e4e0c1b88ceb03fe36044c593878cd21b9a9abc7dd0faa4e1c30086031efe0dac9ab8370a70f1f743ea883b11e2213c9c1860d01d6438e016839321c54e16107802ca7071f7483886072703086c1b851ab926e256c1dc91aaa5134a244d2537f807a06e4906537da33e20629bdc64122954de601e920d19ba09a43de5377807a06fc90653758d1a26229b9cff111613fa648f89791fd224ca9abc35f042a4d5c8e092d8925726944d1892b12c6267c9358ef4a41b483401e4a299b3e1b1c23885110d521a54352805d1f32062451487df0c1220bc3298825001a1ef468b803d04d20612514c7d513e63c1c3298603145200f29b8c77722bd4dbe37b8e290f1539a6734809c8cb700ec32d53498c12183c36c8cb719861974003934900c149ce939897ea5bb15dc90c914917764a8e01c91ec9593257449c88e912490ba62fb883f20e21e0c37982a9049d0176174805d25ba18ac56486cb254618ac9b6c613253b112494e52a385d2017496e862b15921b2c34a86a50892269c8ee89ef0c56184c9b58cf326da4a8c5de8fcf123e24cc8b78a04a6db184c2b1857f0bf6162c0069311201e25e29b5cfcf12894da67e78954a6b7259c9a9caa513154d464b78aa513394d3e0ac833ca617211470e883d0a7248aa97ac77f21fd4b7695d805ca33747d43fa4a45948a1fd205cc7f50fe22f34382894d14be257a02ec05d23360ba405c86a51016204c0c492dd08de294c6c4884ca36f252c8db8942a5bb4bd4352927d08e200a496e8ac513224a1e943898aa5bb486c6c086d51f4a206432086090c1a1f543ee92dca3370ba402e80b90d4a202c40992f50d2a4afc364919b08de4b0e40592c310253e2e4a1894d007a174c3ae848304a237c4326864f13962fcc36180350cd619b45098f8a974707fc5d152f588d61b1c961ca53109931ce4a5892518e624e2943c947250e256205cc05d05d2362405c40ad860602b41855281890649264a183b312a547860828400a29733d440c4df38c820a9640c92f5103902e6152805d05d202e46f94f23986224ea6f9cdf31e4544764e089409be71b2c236928114b7268c4cf892b23b224fa05cc05d1be60a9417486a90d2a1a940c491e12586296c2bb930b06624d3c92485ad1092178c05a80970172452c88e800ca69f062402e82a523c24b0c9858f33262f06a45b5898ca617486c6c08c5894b749f423885110052486c6c0848b0c762064320860d0a92415c52d857f26a14b0e8f086d4a4033c944a651e99e4a252a8e3c05b001937ce02e82e91b1237ca8c9c99f0cd247a26f9c2a500722eec02e82e91be6) (ReplayFast.packedGroup 6 0x1954915803d14c2112494b8add26d143ee7c98f7b05e6184c22484670c56100c7c982f30c5643ec7bd861322e2194c4fd922b14c2464a8d0c2fb131d464e522898ea2e3119c97950fb85e618ac7bd84671f26184c224840303120bcc2fc90c70c563dec233845f0c2643ec4fd877f0526082c13d836d21bf06a41b987f521bd43ee7bd82f30c56117c23391711f273dec21d82f30bee26bc7858e290eaa00f432a8f930c82184c2248819259d3e4e7bd82f30bee10ec7148f0b007a195409f89af0eaa276432086130312431c3158213047e08ec87d88491f2543ee7bd82f30bee10ec7148f0b007a195431589d9218e08ec11f8213027e26bc3aa86410c26062465a8f93883e291440c89a49ef70bcc0c4805d0a2e17e47ba85f51ef6325423b4f7b8bf2431c6cfcce71ef6393a673c2c7041e0dc264acf7d05fd17268ef85c897370da4133841a8dbb43dc673802c85ef0a6420f42f385ee10dc2be82f30c1111961989363159910369738cbf25690d564b589251736243a179c2f7087610dc2be80090312112423282f30c1e1b6454f921919863d0408688111026271c3e886a5192a12d425c8355081a194c4d3915b0da229dc8ac8bbd1f25103622486d90c1e32541aa844926390d56320884123410a961528d9e85e7119417b843b086e062454f919305e60d544c689591316251c87d898e86ab15f421b86d90ca600f400580090c1e330c0138223021a3d041aa932108c21b521aad001052a4d92054c93301522422179d1930ca648ac17b857d086e1b6401e800b08762a7c23280090c1e330c0138223021a19040c4844914c20bcc4c492f1131d0be61aa894885e71dfc005844908c2119c36489ab0bbe007c20682ff10721ecc13d81c305f20bcc0678eb2881b007c2ef80d30fd245646e08339019e103436e5001852a10640ef827a88cb0bdc21b857d0c1e03ac80084650db2062498d8653007a3aac36786d108ba00b41cc828f102220a48f14eab9d5643a29abc193123d4c6e17b84370afa183c075900108ca10ec54f864108924d5c98d50ef938e118c877535785ee10dc21d8a9f26ae11742318641241e2cb46cf535785ee10dc2be860f01d64004232843b153e1904224802d0732271c98ac47923431b348d044658d4a11948778812a0030bdc21b843b153e15f430780eb0db2464c329803d24564c5499082f70afa10dc30780eb08762a7c8c986d90ca600f491581892001337e65c8cdea0034c54320843b0892456c80089a726ea061c9ab845d26f24dee4be856525fd4de64c48cbf241d4d5e3bf802d04160a4c3de824f104a0d743f387dea0034c54530877f0892160422f84630da600b414782270416478c13d8373035206f44d490df17da0abc16d8b09055e1fcc3fa8507021221bc442808b20014c562308465005a4c549c1532584d2093a98ac20b0d521dfc14987bd049e20941ae82fea5b72124563501f903a407c59b90be99cf082c673519385ee10dc21d8a9f232549d64ad8aaf126d49ce0de827aa46725a446dc8db12ed483e4b58979241e2d1a8f1c20b2726093a8b8c44922e1474e0c6868ca35b14e42a387bca34720643b3901f92ba2abc49c4a9f8afa1b646938a9e9fd30a548d24d9fa4ea49ca301c70323090bfe35286950fbd0bde17b860300ba062417f91a31fd2407c6cf51a39efe18144eb501fa4622e9e3ed8605174d3fa617b805d03123fa4606c2c718193fa617f805d03123fa223acb5b0c0a275c7bd837104260864016811b001a11d48d74f039e064dba7f4d2311e0718147bd836a9b3f2d6c285860513ae2d6c3028f7b06e2367c1098149001a00b408d80629b3f2d6c302837104324a2a5adc60f06be1bf24ebc2c7270111d60a48062876b195416480f31da646ba17fc2f70c0601740c48a090c12182c6dc84ed04260bfc10980f11412288412489d71e050bfe968836885ef0bfc3c783b51fd20bdc301805d031211246cf86411aae183c36c8b5b0fda468c36691fd08ea13d44e387411cb20d7c3cf87b3234a00f428f899122b620748dc868d0d1208dc40c82650ece257439283bd203d46960dc827aa347367c32083b505ee11248d0d23322b620648d1937c96b70bfc1da82f708922d6c366917199824a2497891b89fcf46e4665c70b13152d6e1da82f71b3e456c665864108922d6a6cfc2ff076a01747f482c705ee180c0c492e10c1238b42589071041e0da41cc824507263f9a5add15b26fa46d45ad42ff85ee0ed402e8fe90c060624224931d05fd22660dd830303ce06121dacfe905ee180c02e81891dba03c41da88990d9a37948d2803d0efe08540dc829704f522661da805d0c063b740788fe905ee062436984b5097212c444c86531b3e00f45918eab8f963cc26cfcedd01d603c4163844913f61dfc10a836906e629840af83a900560a4c23b827b0f7a06a40bf81bf104a1f7c8ac91991d1a169c0648cbf19e6337e49b8b0b121929863bf884525b5226602e82c70c0606249918e2d0fa61f2c107906d11310ed602e86031dba03ac0788fe9058e001c17b818908921b4436784b509720bfc329803d042a0da41b983b507323aac016815f08d201fc4d38a6114ef1fa49954a61a2b203248e98a770bb245c21dac2c71dba03c417f8653007a08541b4837308924c9217fc2c70892298471642f78c06))) (q (ReplayFast.packedGroup 6 0x379a705c3e50079330672790c6981729641b68249218d287e36393888d2b13a4006447989d200f223bc0f306d510d6015905a874b33cc1d244039c3a00b21aac925127206c41aa43a5a4b2290c119899c85e709241d4418984920db2068c57d00ff00f4078861080bb100c02e83a505e6145c23b857d01a210d430889ef0c62002423c84b9096a3e6c309818908921a5450f905701ea04e44d3807f01923aca50fc39921b21a944fc46a990761f2c40646a59e0e1f2c5934695880601741d282f30a2e11dc2be80d1086a184431880091f36184c224869501ea00e4352936f13f11a96201805d05e6145c34a861308f21b3494e4695880601741d282f30a2e11dc2be80d1086a18444f791791f36382c0c4839921b203c434a86d10c76152401e828f23c51a56201805d074a0bcc28b84351f3627bc86c84790c261124366915b13121a347e79356886b100c02e82f30a2e11dc2be80d1208d0ba650f81c080bb0ba402e84370afa0024352840301a20bcc3098189089210d4318861101a603d401c80370d5247746058695107e0bfc3c482ad13b207fc9b5936906ea0d4234ac6a905e610d44f782e900ba15f434a86a50fae33044d789d9047e2802660c6a905d20174230818905e6184c0688403086a302c2249206981711842248cdf10823d7441e46a985d2017400482f3086a18c421b857d01a2184407a8037007227bc230800b0d521a5435284030a2e302c660936f250e498a660c40305e60ba4364936c98172b1452986d526de0a6c79f449f803e38aa21ac2e900ba10dc60542e9a11a3e0435486950d4a0bcc0c4907713de47741cc84350d96127c62790d90fae0ba224fc18905e641dc4f784b101a245c42ff849e89631f742fe8e4e893f423421a846120ee034430880f325a212c424f86a505e627bc1cc869501a2145c0c48a0106d2152410590de886b41dc35282f313de0e64113908d0fda3e0435486950cfe100c06885170c26062422485e524fa11c436a8561084a15f421a861101e233043eb8367107e093c3aa827d051e00f428f8341134e43ec4bd91df0b1533061cc8a0119820da287dc7950f2e14044ba858b0b221f0c35f807110e6009445788ed11a6096c39384d70dcd41de8468f810806034417985170312112487d863f01d6047c7368f7506d620fc3ee9076a1f7184c979508d9f021aa434a86a5080603441798517031242344f78631073235d442686dd2456127c25884611b3e18ec87d90df88c22dec86f522ba4fa11c42b090d90afa10d431d86110a924656078803ca11b034417985170312423401680eb023e0dac3ee82c70592484c308516b89de003287dc5490bf617fc8b850df807a03c4673800ca11b100c179851720b53b164d289a112c23b1449e4f818d521a9420180d105e6145c363927d08e215f421a8611022603c40168f81073235d43d8879f1982441a7f3c91f036224ca7c0c4030d8e49f41798517181611c27aec7551eba2a947e789649ebb3f3c4bc4c9594c64652605c40305e6145c068857d2119166631d847389163d72201c2f30c56034428b86130312112460590fb08e61b3c22f805d0806431c7f38c9488e7302c17990fb0c56431c316857701a2184c0c484730012002c21b845f0c22166407a80370272337c112915b0da60a7422490df07463e0286fc6d3053a2114985841f0eaa0dcc8ad87f525d9337e3bb89ae8b3306240688c0b05e6145c87d8e0b08e610dc2cc90c708be1b4c14e85770c2218ac30980f1007a1dfc10591e321be09ea2ccc77d107a1ec42a44473981606240688f070fd21f5c3e982f30b32145c87d862b218e1694316844900ba11cc8fe8f75097212c407985ff01e2456486c916b02be0324679800d041e0da41b982491d1a06140d48cdea2d72984959803ca1f70bcc31590c70aee0344309818908ce01744c7917101e60034163820f2455325631590c7042643642ff8f751f26445a605c2f30c56184c0c4844918163254367845f00ba43ec2014d9f9b3e4362660c20b1eb9302e179862b192a431c3098449181645ac22f928519824a243f891b90e164c5656e895ca50b10ec21b89af21b21d545228c59134945ae179862b192a145c0c4844900ba47f487d916aa2e318446738e4f0592484a87dd0c7042645c47f3c7db0cf648bc7274c0b85e618ac64a90c70aee034430981890892302c21b843b08be184436990fb19824a247f387f0a1f70a7c4ec8cb5047e2b1a605c2f3218e145c0c4805d21ee3df41b5836901e6302a83fd0f7042630340d190fa992b0bcc31585770c26062434a846d08ce017483f9171251232543eb922b95da0da28b8d0c70dfa367e2ff8d9ea1f70a7c87b824ea0ff119c86385770a2e083c64a922f1ee93e4e87b836c9ef7250c5a38944923b250c48e893111d2254a74ad31313212e6620f8e950835034617990fb01a23e4c309844913f2034417990fb1f263dec309844908c2481a50fc26f26490a961cc8a1e81a30a9417991710c6227bc87d8f931ef617e428b818901a10a96179917113de194c32a8841245600f43bf907e81a319042249315134e002432084490d4a11843648ac50bbe3994152801f1c9e0b0403f833901a22e645969284a2e343ec7c982f30c2611248b892f3a52e4b3e4c68ad7131545c617990fb1f261904309918d0ca6) (q (ReplayFast.packedGroup 6 0x31f41b783690bfa2b0a6cfc6c911ee09240ce84351b3e22fc2bb8827105a0fac1f6800d0fbe00f41b184e90c213c0e3be883c9d7b017435986c906ba23dc75e81a1218e0b1c2aa811f18fa00b41ec851306e229842fc80f121fe20f22aac2c706de0da407583eb07b247cc01682a30efa15543de4ebd8d9223dc1ae82430492067421a88bf1b3e0fac1f6800d007a1df427487bd0a6e19c26cfc8f7031217e423ac3690fae3c1a1aec05d06ba1f8423a86730d66180475e8b711b3e27bc6de839b005a139c7cc90ae9b3f19cc124927f1b3e36f275ec6730d921e7c80b46018fc247c47124477873227ba23ac47508ee3af4300867708ee19d400680f308ea0d743f0918b0fc227bc1cc8d75109a235c52d4ebd8d96486a23bc60108ea0d743f0918b13de0e646c08ba10fb611dc7b5460186ba01743f086b308ea18040cf8ebc8c030d7402e87e10d6611d436a8601033a3af64f7918a8c031f8435988f70c7606841248d75117e213400688f70342092445f857d137a1804736c3d718170f5401e4475932211d434b86770cea1f6c3e9835d0fc22b14364805d1cda19046058f031c4a204c3d8839b073200b428e86051e16382c1b88ebd22853c2e6798b2d21e6485a781c9ef0bf20e647278c531d8b45fc01e4c0b807200ec00691af01e6302a736c6770cea1f6c00680f31412302e4f78c0b1c9d11d623a89909c170f9c70544758d9201741ae87e10d6623dc23a819d02e627bc71288130f621e7c3d9839b005a147426f85f518170eac96f45f5858e0dc413d919488eb1b241ae805d0fc21acc5628cf311ee06841248813117e11d400686411cfe17d42fc8cd5007a06241f283ab165a485a45fc2c91f4d11d602e835d0fc21acc56286c70d92068412488131aea1ec43cf800d0afa068412488f708ea18041d588bf0bfe0dbc1608cf3254d22fe24684468c030684124824311ee0da40c482c101e241da23ac4e918150d7602e88bf06ba19cc3008b71001a15fc23a8e6c96e315f466346018ce60b1c7bf821b16e2139c27686f9033a00b43c580eb23f6275a23acf0b08ea47ec94644759e164dbc27786050c0217dc27389d708ea3c0a736c2c901e645e4504861124fe47ec27384ed005a3e0401e4cc789de111c37b854526dd2dc67bf821b030a13b437c82770f150d7645f835d134a0d045adc99f13461d5c334926b15ae30c46f68cc70dc2042c27c8873115e096c4ef435d917e0d7487d87db0fb236047b58ba122f10d7645f8d8121f62e845ad86cb117e01745b887d10d021acc0cf81e505821f741ae860b0c221434424802d1cda047c0ff841b23223b121aec2c105920b1c3ee80eb06ba00b400684e30c12184c51291b125b60ee44ac505b8afa182c30480eb09c600b25b8cb5b0d9622fc02e91e320b6066c353922b06e20da407980eb06e600b4006857d16e245ea915c9f30fbe45e4915860b0c2214347ba522b93e648aa82dd1e316b622fc6c0863b00ba1acc3e7905b01d603c40169259250a06140d481b9007a137c30485130a9211ec361528581d600b4078863b042a00f426f86090a26302e6058548a4b303ac016917924560da41b99259133a268400684e3088e498e23d8b66a4b300345b8c4e316e148ae075802d043e0d7c006826709c61824223861308f64b6c9699207933a2d9c4d051e396b61b2c45f805d033e24ac72786b301e603c43e587cf0fca478c1b98393245600348bd8d81240e06f401e84e916e32dc4304522b9b0245ec9038fa906060cd404e5207903642fc61890f2a3c71f3c72780f101e60da4105803d001a13a421a8608a33b184c26686089ddf25b44cd800d127619a458f8b21084a3bbc24089b8a323360440d90bf21e619a438286e096b722fc8468b5b0fb21f6c7b590fb22f303cc5048e4f06d61844863811f0a1a18fa5adc8bf16b643ee320931298b70dcc62d50df83fe0da25adc8bf211a01745ad80f120b61acc47b8189058e0dc282dc7d11c9e416a846cd8117412d6e5ad805d117e1b5484681a1058e23dc1b4837321bd3d262bb90c71e91437e4c7898d1862262a846c8f71b0218ec1218249033a411a83bc1c320db09ec01e504797420da43ee82c90582070c13d803d137b26f40064b5b917e01745ad86b294530e4c60a8a2896b71f4436a8d8100ba2e845ad905b01d600b4823816520da00f49069377103209440d48cf1103604dc3268b1f0d7e249449c87c51cbe21ea836c55309be302c8c850479b022e8482d87cf208d416e3e88e4106d5411e07980eb001a00b42718447181711ec590898a96b736045d087d10daa18ec02e8b5b04160da4122931704f52d6e3e88d811742393c0798b5b041e4c5c0c24b5b807a26fe4df800c917f22fc4c8418991ee06240d048bf9816287c36386c900ba190433988bf042623dc35987cf0fa21f948238c5313564dec1b98e891c561fd440c86130eaa2d6c8af84e7072a156c8ce50479c563e6e744803c917f22fc37c4f81828e04740314f5d8aca2e1a605ca1f0ce63a2471586c900ba19cc60586b30f9e00f4078860b0c22139c4c786130fea0dcc86983d715ba2562605c8f70df21bf43aa881b075600f460580f11e2b1f741b84c0b89ce23dc01e80f10c16302c736863e9d131dec7444c25a3f63092759d06d034138ae2768f1485ef0f5417b4de7871a) (ReplayFast.packedGroup 6 0xcc4158837d19362bac50787010c260ca45b886b3030e066c0eb82df001a0c040328097010216c46578b431211311e3398641198e326c57587010c261acc304860b0336067c2738c4700193e0e0898610941f326c51f8701141d39d60e48943129a1d74171881b103204dc24189cb0c9a1b0c33682611f19331e7de8b79198d16fe50f86d5039218ec33983cb177a16fc5c583c3127624c46adcb570eba19346394c4781d200b25c5c81b1ab621fe1be8c9b0e022e8a2dfc3cb143e250c4a685bf12591a562e984831716311a31dc3cb143e21fc3658e751e1a3e0c31d87cb0f9e1f441868d8110360eac8bd93131f520c0c5758641037a43e430986090d2a182a31dc3cb143e18ec43f86cb1cea3c343658d810d42206c1d583b322f64c4c8bb82b106fa2bac64d86410c261c047d787d90afa1acc0cd921e9f5f1a84304860b01a60d440ff8faf0d663dac02d8fa09f5f066c0eb81e51e6609ec34ac14100b61a5401e4f838d96360440c864110362e3c1d58f830f961f3c3e88fa922f645dc57586130c16415c02d81411e82119608684649f07360440d83ab171e206432086cb0d4245ec8bb8aeb193628fc3098701030e1acc3ec8f6b1e473ebc7d04e759e1a3604975837d138a3c8c49c4881862a24ca43fd1ef12560b8c79291e924021c146c089190cd21e4c40c9127026e30c456b914f09fe21fa24dc88111b2126a5d1cba3069531ce241881b13961b0c1e283c7181719b47c64ac386fa0ac41a54a2f8cda397a2a8ca0f05b9126e24c849b09fa1542350c6a100b9287e1e58d8892573e0c63987670aab271454d891687970d743808693143e0f2c3998e6101d624ac16090d50aaa1b2c7778a2f06e62b0c3f9892912c226841438e748aab03ac86a82c10e023bbc3808c0b0aa9435687b9124981743544b789a10eba174c2418df10c82302a86ac0eb0e022fec5174c0b81d6302c3064a2f86de1bbc517492b86ba0f2c73087350e66287c349892aa17f43dc51786ef09de41de1b788bf25a1302e37486ef20ed24ae0758701125643dc777908d145e1bbc2768f931cfe302a517cf990c1e1f742be8a2f06dd42366dc860d0fba411e377836e92571c042aa87011dde03ac82386e90dde24ac3208db90fba41de54a83ab2391411e30686411257207440c875d217d16663f8898e87970d7435083cb23221a4c50f86cb0b320b041e98b5b0e9e146c2878701068224ac7cc83d3058218243ea89f31cd206a460a83730fe64712734c30b06060ccc7344b5b8726296e12083688b3318ec3808a5b211a36042cc874f09ea143c28d8b5b21f618225add1db0fba360467890770fe60dcc085836903fe0e347d98925127221bc35a8b53055e397a2ccc02b0726091c1208369208e3e4a1e5d191143e0d7434986d507960f4c8d8921b0e9e143c28d851521f60b042cc86090faa15f444c921e925743ec8e043cb943e0f2c320926f068243ec5ad43cb943e1b5431d835d0d460f2c3a7850f0a3614547cc860d0c1203c42be848b0a924dfa1e5d19107260d7412088bf048e009c50f86d50d3e1a8438083cb0aee24ac777cb77131d24ae2d885a900fa0cdc05f884908450f2e50f835d0e0225d41e589a5133a24f44d08d81055e1e4c40c8a51148e149409b90d513bd0f2e1ae82412322287c35186930e020d045ad86d512ea0e4c45f822703920fec6c08a2510360eac4958d8110360f2c1e487f30fe23bbc085861f10ae1e522ccc2c10c1a182407887d50afa0d949218598a363090412691b0a32346441ae51c196b626928d8c2c1259a0da28d7cd8110354646380916d131d411e07882c7208d287e1ae8729143d44961609124a0ef1fc494150178836107c0ad833c95871fcc4d249bba18e29622aac9a51382258a1aac6770cea1b241aa83ab07d20f648f98653001a2824309901686ab1f4c78386530caa171c33a87db1ed603cc727836b075200a408f84f31f31070e36386c906ba2b0c0e187cb0f9e1f443f286a70aaa0fac1f483ed038a11d401e83550ca626ec0c2455580ba3c1c329865520ee155401e920d1786085460a884506e245d607583a88aab194c246865522ea15542e3c8451f4d155632083a901d60dc410f826f23220c2c04089ab0aaa171a8c8c6411d073a0c4d58fe70aaa36c28bac36b01e6458630290af888e003283bc653091a190472780f30c0a111c006820f030a06a4741d20f0cd21b042aac48312cd11d68d78a0886ab420c01e41c380ba1acc0c38ac30d8e1b241ae88f70386068400382c708ea155442282f301d645841b88827105a0fa41f687df14b20ce42b180a31d060d54836ca471e070abc49a4555834223dc2aa83eb07b20d648f982a323821df429a87bc8aab05cc163837101d603c41798555007a194c78145558efe0a6413d4475858e01742aa836906de1ec441380eb0fbe00b4303851c83871b2447b835d048609240ce88bf1c8e070c84191f3031211d483b8145105241b2841c695244d41de47b818906d211d40a287d7235a3e9e5e1803c95871b241ae861315861f2c3e887e51f4e211463e8ebd07560fa480bd01d13522b7448d9175125d3e9e5e18f811f4e31f41ec92d91e0d3e9e7c091f31d793e0632990829d7b0dac2fc8f0695870d7402e86b315863af26cfc48312dd2b0e42286c911ee367c0d090c7058e)))) (q (q (ReplayFast.packedGroup 6 0x1fb436b878f16212d7627385590a392a9e1608389a1a2313c8b242e5825a26245398b5d1252247c33082e5123e20643b8877307122a9c40e4b5d9b6e25d2574d38b16ba432c6d2844f15d136de6db866114e60b9640c87710ee60b926dbca7306ba36dc4ba440398a2100a172c2e5103936de33086d70f1e36dc6d58b109b6f1e3c77c86610dae2a4c40e8b11154f37d46664a7386ba36dc5398921154e25d2785c3ab07660ee44a289330582313c6a74aa78cc21904395878f1e16256456287cd0f9e036c4a38aa71a9e1d548444f0b8cc21fb436b8b1094e724846db898f14e625d247ec67911f93be60d787731e353afe4be8457252e3a6e283868894e737d47f88dab160629ca73ac213005939161c58fe10fe937d638f8ebf1e952c0e33088a51fe2205c35e852f160536de09689889b131cac6a782130732276445f800d0cf60b1c6068e2b1d120dbc6b9c1430079353e4f78db896b3139c28e48c18a0a1fc21e6c44916b20172172cb450b9e2bc42b281330096170417280351cb6230415e83cc999b3f4c78c4a7394e62c0e32785cf136a21b43108b02998f18842e78b039d3a1fd2452c4570e3e1a22232c7671e362c845218b030a5e0eec09b8035114a06dc2dc8fc2881b2ccc65f8ae5162a2c847f88a43046a140c0858e3a86bb04b48ad878f06ba1fb42068993124a35ac0c983270e02017434684650a0a25e42278b1112ba211c57482271a9e27bc4a58c5b872e2042574c3270e4a239c476887300e236dc57482dc9623064c193868d089e35ac2828d73154e1dc462d83bd1621316e193887711ce1c9401090cb056a062a588cfad0e4a239c476887710e604ac74d4aa783260c9c346844f1ae606b435e86bf1032206c29781371c6a34ec6bf8ef888cb18ac3f18eb9138e0194553440d825a0d748ad846507f62b143a087cb0fa22c442f2840d123e1d9c58f81a918b630a6614881898b70c348118cf098532c842978b1f0f0e2c3c521813704c238ec01a89b51ace01c44608f35079a35fc5a5440d8ece206478d8b21081a290a588c76712462064590914f17562c42232c76706ba04b436988190c8211942bb862b0fc62f9430587a900ba24ae2d488619d7217746e24465963e290c3b38819164233cc8ad85e508ca098409b852f0f0e103448d891f10ee00d41dc8b0f10d622940388f35036d10363c382610a5e2a6c6b58193081911968ad886086bb04b41ae83fb08ca265c4ce8929247e206478d81af03622c44590446586ba0fec09686d3125611944c54b7191961162463c8190d7a206c71a8427118e1162232c46505c616048ad84910ece2dc48da8b3315ca2c545188503046a042c722802511952f4e3c391b515ca2c542818ba1821636825b8c76712462064590914f1623290c297813715362ab2495d15b1256264c4928979064e35ac0c987210e3e46d42278af105660ad462689d29257456c43091b516662b9458a93570b060b343e448618ece248c4bb8af10aca173c40c82b514d6193c58f8b21090a34ea232c92b22b61d9c40c8ba10c820e9458a870b07960dcc37087dd21bd0e964918b53126d0d76096915b0bca0e941ae8997133a4ad44b08929165a48fc58f8b2127160d041dd87871ad614bc206ce350d1a1c3444f88a7084e096c26b8a2c86bb04b41d28cf306ba264c4ae8925262a3fc41de8e3f1d820e1c0c982e1021221b46c389b486bb0d740968767103219042bb898907972b948ce8a3086bb04b467983cb0ece0d745c7837d12b6358448d435d825a33cc1e585e506ba0e9423282ad0582291c17d840d0b062512232c12d19e60f2c3b383a50756456c9588989162a1c2c62d43cba2b6264c4ae892512f24c548da838703261624170435d874a456c8d58f0b199a43cc94191b51fe22ccc40b870b163e2c845728b15084e140c11a816714621b842978861040904b64c886a10796119439887e10ce61acc0c38cc716e20d7409681c90d96066c0cf90a513de139c6de91d1005a044485284ed16221d546fa86f9043a00dc57c8f8a9623206432091a68aab2e3c4aa44658aaa331c1ae83cb025a2c446148d81235e4c4c1d5864117a61c0452e87ff100211942668c35931619a436f44658c1218343ea87dd08c92f4e61486cb0fc21a8461a8813073e0e748588bd303ae43e4359800d0fb23c8a5e9cf3320ae182c3ea87dd17a530d661487e10c5e27bc401819f05361acc12786771f423dac112803b16512c46096835d198e46bc8f386690d9649246c089ca825b0d7495f4049856e2d3c588812d009226e22aaccc706ba15543658fa48aab36042aa85be86bb0f2c1ae8a5d073618c40758cc70e62360440c91af0c820eac61a860a998f0f2c39d835d1b11311e6bb91be87970f2c4c84b8b8c42187c4354a1f8c22044c730463b812e00322e4d269063a249c38289248b7f24644a591d712590f2e1e585bf0d963c944a345bf8c7619cc50f83cb0d421b542df8e75188e1f9434f8b710fa21f3c3e586d517160eac7d48081198e205c3ae85c8998f07241718cc717160eac40c864115d6184c3048d270c16139c997932a988f0f2c50f863b0daa16fc73a82e3039219cc3508b8b198e311c2be857f001a066c3598d5b8e02326a663c96f1ab626825c5c2b11715311e35083cb143e18ec36a85bf1cea19cc1d58c471bf2) (q (ReplayFast.packedGroup 6 0xf0c39286d704b20b9440e83ab06fe11d495a437f95260dfa23ad2ef09062f84544808103523cca1bfc37f128d0f0e1e1825905ca19841e6887f0aee206440e875507562a9c00680f305922834727836b0cb6431c23a849d029242141d4487f8aee13bc2c880eb0c5a183a24ec5770d9a0a8443f849d0bc60cdc87b841921a602fc75c48e782662f8243fc72d09ce429c28e86fb06be1ec4563472585ca1b344b3449d8aee16a42d587cd0fa2434c54a90f720810f0e12c812d07860b921bfc2b106fa37d4575837f103a36b4691889f0212040416f818d040d0f0e36692330dae1b340e4878f0cc20f0c4b7897d1792175c22a8a3b032a063424e85070e4a239c4768d471f5d0f0e3668d2912ce25d46fa866108aa28ec56a8237198e06344358d470f920e06168858e84b304b417286cd0392179412c915b0702467c4b48993132e2c7c5908a4304c214bc71a847f026e21ec44f88a711462c1c0b681b70786096c389822b0fe50e0612c812d22b60b9436681c90bca0e044ce896f247e103658f8b21148609842978e3508fe04dc43d889f114e228c583816d036e0f0c12d870f04521a2a1c0c259081a262a12cc12d199a096438083810ad748444cb438184b231443978701199a190409682e50d9a0e042bb90c7137618247de80e501d2043c6f284ed0dde1bb475c87d1001a00f451c81b913cd0e0664f8bc884b3333432083811f4a3f0c666812d04b225244cb82e50d9a25a40e48977056219342b287c90cbe21fc40b83c318e509661c08ccd0dae190417286cd03921e3c7ec825912de25f44a7866114762f2411b856a9fb33e947e1c577218e26ec30484e7005a03940748b039672003212ccccd07023e94320919b0c26251c12c800d0cf625d41588e3f160621fa12cc57f0c1618240748258967319ec7158b389f5f3d7c4394fa5801619e488c4ecf94be4da4767845512a930de0068b39807a1dec98c4381825a26241c0898e8b2319e42778447167233621c0c641199a0e0402e82e5186e29647d280ef00aa436c9148eb9041a16427d2ca591f7a0a74013802b00ba03d4006930f028604e433d8199042215a43cf83a30842077c19b81851eae1f4475c4c37999a23ae309919a8b231f3437c4381999a19044c7812d05ca1b3421a8fbd053a009c0158591001a15fc305860901a6415c07784ed21b648a42ad820d24aa1be4747865f177a1f248e78565110224cc6fa83808b2319ec1088d690eaa251c4e2893518fe06ec99e456b893a141c158818d0e4a1f246a388e68ad30664108824e893b25bc4be86610bae115451d858b031a15ac2b488591a8e30dc47588630b221c94037849c9f1719e427788fa9edf11547e74ecf9286297c4a94ccd8c8204b417286cd199a1c043978c5105ea03ac7678f239792265a767c7010fe21fcc309837321192f264b78bc912f933360968ccd131133ae2738f7e999b0b943668ceb0c820bd41098ccd0c820bd414e8213005615dc6d2800d01e60b248bc88bf0c220e4c12484ed1096156c3de912121b63be41f38077038e47e2675c2e50c8233ac6d28ecf1b723c8c10d921e9e471f743ec86f90dfa1d54303881b07560dc2767c6411b4a3b3c10d8219243e3c8c31f84e7245e1842791c11d01d61844276800d1df30b248bc907b00793b3e3208da51d9e18fc27386fb0dfa1de43bd87d900fd3b3e075811f20ed369633c84ef1c563a240684ceb886a3ef45048213001a333633d8199058e35a40c2875520f931663ec85fb21b11276009850109392eb656e895496eb3dbc07587cf0c152a9e33d82c719d528361649178918f08cc3b8c3bb19990d763b884870d790b9609682e513110bd68638ece85cb04b4369835d05ca29cc17a862b0e561f8c02e89c71d72046c0168399257d0bd609686d306ba0b9453988c705ea1cbc62880db218e1c043308b11141a2a9a588cd6b1231283607590be85eb04b4369835d05ca231c55382f501b6246440c881d0eaa0eac50642f5825a1b4c1ae82e5118e017406d8a73154e206440e875507560bd2506ca7321ee434460687db059245ac37b42f5928e064c19390f721a20bd486982ad141a3ae2553c92119e620643b8877312b220741de89b5131e37d46d5886d07161fd40c9810905c1231e09686d306ba0b944638a738e5a139c2ac84690c521472463c12d06ba0b9432088c70e021cbc8638ecf1472036c83148c7924204b41ae82e5118e4afc32090f714e61d5440d83ab21a22dd47be4a73a1ee190417a8ecf053e084c6b4923685eb43dc8638a7320fe0a7c17a48c792b2231c553881718b12a9e195823323dd231e77c8661025a1b4c172858109222a9c40b898f1bea231c5d64aa786ba0b94320881b0eaa2a9c7de8fd9248e3b3a553c613218e084c37c87db255e29ce86382131e461bea172ca73025a0d7436982e50e56017478c8b11154d3626878872b1022204c3cf87cd0f9e1f448698e2b196a30946c49087263213bc9454aa7903a0eac5538ac514a6434c06d8948954f0eac93a8aa725cd2c46490872b00ba3c643958b111b4a2554562884714a61f343e8881101b627bc4a2821321b23c8e2ff836e9b4b2aa44a2881d155e0eac553893296233c645888da49e331cac27385590c5e14726d2c81d075636926dbc847224536964ac8ac514a6434c95f4b118cc2) (ReplayFast.packedGroup 6 0x213440588110fc60dcc11790f10eba381c4a382b10aa916e62dc8d0695c702347e186130c5625d4571890a8aab3a942aa4b1b865224120f3c26f02f6071a0ebcd31166e133458d408d83ce1e2c09682590da21b3c046833700322fbc0d481d717f9079e3c5812d04b21b443678fc3011a0cdc00c81e70976177425a8bef03522ff43808ba914a618bc5ac4ba992ea2fbc0d48661175230425fec75d17fa28e2608cb5910261f443308389a39215941d58d070712251a5d4c33713de1ce414d856903e6306c4ec8975001a22fc2b28ba39a0e251a0f3c12d04b21b3c7e1808d03ce0e5c529839d073e340431784e700ba14742a9936f0f9a1f4c3ec934883cf1e2c09682590da21b3c00c81e70e022e8a0f3c1e70f1604b412c86d10d9e3f0c00c805d10261f343e7913b2092352426141e78f1604b412c86d10d9e3f0c0468337003218bc4f7873905362fbc0f381a9209215740f9853b18361bea3c5c2591319023609682590da202348ad81c912b23f844c541d78e06262a046cfc3011a1e2c0eb870113da2ea2602c5771ffd2ea609682590d9e1b4462e875d00321e545f78ba91809075e12c884d0f1602340eb812d0d9e1b4400c8fc310161f343e78d272276139c8788ba9182235fc1d081170222046c7208c19029219726bfc249048a07ca5d4c75d2045201e5098ba88f1702340eb8fc304b219841e6884d045e201c39b89ed02363ae43c5422f90161f343e787e322761e2c27390f0811b075c7e18259109a203c40887e30e021cdc07e8beb0f1604b412c86d1039219843ae868b1e961e543c98bef151e08bc12a84fd1fc6148c213886b10da21c44298877116606dc046828907722ea262ec18714711e2e4af878b06ea25325f5c7cf01d631748454ba38eba1e4c2a581e78cc21d741e6900283af3f0c09682590d9e1b4431589ef03ae079c1b98399048a35fc19a8ba317d535fe00c81f318221e2a5d1c75d0f17257c4bd894d0cc20c941d982b1081a1f240c68d7f1f92279a0f3c1d704b23f0c42689ef0e7218c409686cf0da200646ac87cd1746079c3ae878b20fa07cc811c33517d51e2e39c88c3051e42cc37e85410f15079e4af81e712992e8e3e887cd13de1ce4317927f0711079e1d9837505622e8a0ebc2591f8621344f787390c6204b43688c1b03ae079c1248d590f9a1f2c3e890b30dfa1d542a085ff0f160dbc8fd830317d72fac4a34ffb89be138c24744659b02257c4cd846510313f862328b2c9f873f0c4c84fd991f60bd27e1c12d131209644c68493131d0b46168868c9f5f124c4c64f6f804a3c2e46f86249c0f24144838e0712213a5e482890714be244a563c39707aa2b1c1b54db785620df451f82db031a38640238207240a2b0a6c4c7bd1b0a1bea2c1c7691425064633087c9057a0afc452862110d623342c18853197e06426b1c76b20d5160e22785830f920afc15e88529a9b4c44006425984b226426a1cc511671348e163836e99db052c6b14bb98fa2422c0758a9384e20daa46dc23f0fa627aa43fc20b06d11e8631587e315a63f944058a7d177204448a48eb88e4b1d0c1ce88108cb7061c170449d98a21dec676440d9a9a1f221adcb4905921f7a172c87504b5096609682e50d9a09641ad428b8aee0a2a1adc1c90bca456c4c4914b12ce262c3b3840c84b321fc12c82e50d9a04b424e835b12d2196c4a488db0e82350a32dc72b00ba16446c480290056139c5ac8f991efe1e84006867922bd16464f785f70bf2196a1adc6cd0e4a1cac02e866106b615dc3a087e3138e202c75c87b10f3e046c2c88b59005a0e6411f86f90fa61f6c40e8cbb0756499a1adc6cd06b61c94395805d10321d5454980290056348a549c72b152625145548db712a90d6e392872b00ba206440e875507560d6c1c48c4f0052348e273915f0a3a1f343d8880a86b71f6c3e886f906b6204a666d0f110211c9639589ef0c5617dc2fc87250cb70e6410990d90fb60dba24ec87f04b20b94366812d0f0a48cc36687851a52127440c881d0eaa0eac691865b0f9e2b144ba8b472491196e40c8755103a0eac691860909ce2a4c4a28f0b16fe196a549c81d152619844a38dad12ce2f2422a8ccc9a473ef45048c59954e003224ec49d0e4b34a43098819103a2a4c3aa8c592492251c5548dad0e4a255262cc9ef0c5e1cac62c4ccd8f923a5c346487f825a0964172887f131131ce0698b4e98b32b1495287cd1c56156a4f3c375064a0ff243fc64110fe1e16395805d0aee18ac3f18a590c12271c7de880b1d72139c3cf8785261e0e648f6487f8cc21cac36689e710fe1f643e785631016204c3e4879f196a1be4273823f005a0e6c5e4c2b1128d21fe43f8a95a0ce259a4f3c6cd0c26259c7b78974893b27bc3958c59093921fe320860909ce13b42ad872b0c16034c7de849d0eaa205c9878947007a2d3c14b922112b1196e4aa865b12651c96330845514763a5c2c5465b94a60cc455a449d8e5636946a78399053a084c2b4837f917e0032145c7e30b510966096878f05ca1b3412c837f25120a2c8dc44758ae21f22145d15b0392127454985d309062f840408df508ea3fc45908a89103a11f450981a9075604cc49c83011e6600d44da830d12ba22dc4369315070e0414145449d965a25aa23ac7210d1608d43f943c385863fea1bfc12d1312))) (q (q (ReplayFast.packedGroup 6 0xdf43f98721032225d24f8cb4712f9235633c84ef153d1f9e3bb8f070fa61f543eb8e2b0dee139c27787e70c164c3c5a68b028fcf13bc27386130bfe18fc08e81190fce0204031814d16051f9e5228f5d12f91e2e29886cd0046164442083a30f6201743bb8827105a1e2c5ac8fbd0fce2ce433d8d69261e04f41f893710c1604844d48bbd0ac6019446a897d1c6e25123f3c023105a14c4366859110821ecc413878b1f7a1ec402e8b5912ce0e8c614800d13e647ec13883ef0c16197c4d480e9005a093c0c38947147e265c51d897c8f170eac3f387770c2610d45d883f5001a426c84c857f09ce17fc37c802d0fb604740318081028e4aac1f789a9177a0bb449b893d1d9e24b22c8c5310d9a008c3bb8591108a0a841ec8ff70f7a20f43e986531b2e1bda2c8c0230eee1e2c42089f1107a164498449f190820fac5f587d5183220cc6a7478b80461ddc3f3878b13e220e441e87d30ca619547cd49f187d60fb45f587d31c5600f23c5c777180e27c4574878b01d6352410c89fb1e0e1f546dc4ae98eee31f454e821913f61ddc5538da51e0e00343ea8a0c93e30fac1f68827105a2ce46d2929318fa00342bf82c90fbe1bd63ec80f3175e22fa298c0230da614c42aa8777108a2b8c37a89f11f0223ca4f8c8450c4a3e943bb8ae316721f4c3ea87d70fd21be484c821d26aa20f414c800d0c823ce40318081177a33c449a8b451fce0bba37ac777108a2b8c70e85570dea23ce41c88cf87c200f237ac7d326b11556011877707b23fdc60887d30fae1bdc9b884e7072a4342298c0230eee27c42aa853113de4c2459187cd0f9e1be48438b39213114c62aa8cf300461ddc2f28ccd0a623e0441b88390caa0eac01e83ef128e24d453c88cf1fcd14c601186d30aaa31744f8805d16ba00b46668fa50eee1e3c3d98531001a2ce433d86550df23c1c0ff83ab07e237045de894706fa0d2a298c0fd0fce33cc40a803f0afe03a44e4860f0c161954416803d0a621bd43ef82ad058a32d2298ccf304a21b5c2f286f904f6197c0d489470d7e1b042988775090a23cc446889f10aa0af4675899712fa24a475f8ae899d7251c4c4837d0fe61f243908db6999b33cc3f48bbd196b262449a866115e2324c48f4c5d8fce15544f880230eee184c5b68bb118ba32d4089811d199a20e25d8c67b0df21bdc0c08bb0996b008c2aa861313e22db47d28cf30eee00342bf8c5d022604746668f091e0e190432a85f7007a32d437d826f0fb6018c8a180811b822ef45a291cd128933363098fa5001a15fc3bb90990df21f6c031814725560fbc45c4c5d8c2627c42aa8fa500462db43bb9371005a1f6c273909b0df635ec8a188b896db1fa445c455593e21b4c02e80230aaa210478c89ef199915564f880230eee15543c580eb16da349c62e865319d6008c6938c5d0caa194c3bb882d1a02352637c87db06e1349e59c83ed13ad340610c803c96db1f4c3ea8e2b1d124b64305455580461ddc63e8b6d0aaa3e04675d1f3107115560118b6d0eee340401484e719d64dc437d87d90fb6155475e4d0180462db401680eb1a023c1c62e83ed1671340641685f721a21f6c65a4c5d80463c1c8f984ed13e618425b6c7770fa61f5c71586f723e6143486849f180461ddc0138c1116da210460c8f81106e20e432a89f10bee2c8c40887cd047e27aa4f8c9f10079306601387770fa61f2c859823f164d2db60118c110eee35a40d183a3086a306447e8f81106e20e432a8ec491fb1ddc01587d30faa2db471586f9266613bc29188fd00793066011843518220e8c3bb8d69034600ac883820d183227ec614cfbd24ca3c1a60cc7770fa61f544128e2b1f7a182c987803c9823008c603c77704261be437d84ed23e62e9e3e98ba71e0d2ff610b909897d70fb47c0803c97531fc46e04625a6e218940164ae387c623f632a883c91bf15f447e48d59a52163c4b384551311233e6e089a71172251c49a8191056e36ba45cca451b81148e3ea88330fd2148c30541918aca26240c889468f1701743bb9371005a1f4c2738b5925221ec441c46258fa6139c84e4555905a43743084523a61e0d941f940238046264227ec07b18090e26330838888cb1d8478d82550f290ede03584da8713075c15a8eec84b3009446f86251f9d04b690c8eb8804704b40118988845f3adc46788b683af19847d541cb8e6e18c44f68beb101d02363458689032a075a011c12d04b21b443678491011a1c04117898d1b0207240e58021004628e47a587950f262a3c5f7818d04aa148c2a7842711aa2364438885310ee22e40db82b505120c6c1db8b88845f04b412c86cf09223f0c04687010e6e03f43c581cb8eba28e47a58793151e065427e81ca83af115c26d80251e1627d20e5c5231c0102360468fc3025a096436881c900ba08bc8ad8ae3131a072c3f18eb91b8a301c52c41cb839636044c5870303ae34c43c987cf099a152c28e91d0839721347568465151e2fbc1c483291de638c42aa85d9089e2d5c0e591ae88cb3604232897b07f624444cd8329185115564aa8fe112f10e264838fe1121d08be02e8fc3025a09643678ae3045e00a401584e716b2154c9b787cd0fa61f648c59348845f04b412c86cf1f86023402e8ae3045e19848e887d10fc60e244ba422f845e139c5ac855326de21343e6880a845f) (ReplayFast.packedGroup 6 0x1f2c7fc893684bf2b9465f850304bd1c3e38788e28a5b2b9465f8b150e162ccc2818373021608d41b4886b03fe2334370852d0dc930a62fc8cc09833008c4208c11816a262c5d8c98f176226225d7c98b19e62ebc5e9d15b17a5301e4dc86c084bf2b943098b15166608d4085870b06820f2c30484cd0dca05a412f906a97631c2c8b6476b92ca2db4679834122b615dc2298923126e0abc648445388a633cc5d786130c1213348ad876a88a733cc2298ae5175f24f449482af19252db64ce8ad592ba0e1c74649f18d820b9c3e4476b8f0e32fc58a870b14622ccc281838f0dca1dac0c6906a92cb1fa478248dd89060abc76687690d821f24313c56f0ae226e2229d055132d077e57290548093114c0ef80b500921b343d0915b128e0ac45788977123e2d444aa45bd94321fa45d840498046114c0ef87a1134e02d48ad85e50da62db432086530caa483c5d489f11ef623744b2847d17c2189c3f48bbd0f922bc42de895522de2fac49986c10ed20122313c627107125965a389768c4f3dec46e8627175d237657989648c4f1fb423e8be1180e1c0453e868915aa03f428186270f0e2372603c3ab10220dcc158834b069a1f24101804f020235e25d7cf7b175e25944a98fcf164a2be25d7cf7b175e1c0456a8974975f0eac4088bd10f0e413c2ad89550f7a09f44f349f193de1d0c4f84ba98efe00f25b6c02308a61b4c0ef87a1134e02d48ad8b6d0c2627bc1138743053a2ea45d787e9177a2ec44f88755180e272c4b44c0795e22fae8338964976300e401d877d07e620f25d7cb6d13de1d0c3d08f81106e3c1c3bf8baf0ac6341a5d7c62f13de00f40a183f10c2226a45de84f30f9200240058445044a4a84127818715f20b744aa8d4b12b52ea64a4894b1286413c4a24b6d96da1f2c3ea8be496db3e0441b8f070f321dfc59188110f9e2f44304908708f213ca5a1c7e91f022d0a5aecf81106e3c1c3bf8d7296871fa441b8f070efe44ca588c57110a92c0e3f48f068f571554298cccb1311114e011884103bf02d44c789471312332c64d41918c26468205ac0230eee02d43d487ab0e5631440c8802315c603f438084530c82194c298803d07c220e447e87d50fd2269c0ef83730fe6265c4be893d1686023c0eb41df8836107c80b810d03be183c377827a91fb15dc01188391e721f2c75c85ad096a178c369815b0f670cdc21045318232047c467841e88a72b8c75a883d07c245448e54191804602d43d4819118a203ac31287770e5e1cac22989fb0a61189676987d7178514c675a88371b7218443eb8c7d208d114e05a8c51032203ac01187770e5e15dc31682f51392183c32a83b509de00f4201c3eb18b106460c880b518a203f401187770f521cac38084031f0220dc320865508a61b343128c9b0a623702201c7e9128e326c6e086cd1e4506460c880b518a203f401187770f521cac38085771392100c320865508a61b343128c9b1b821ec601e87858fd240ea312c9490cc22c42229c9ab0aaa265c4b0894f12de4bfc330868b1e960c9415890cb0ade15c40c6845313a5155664d911c880715dc41b860b0f96039491285228323008c3bb80b50f52314439587010c2618b42018f81106e19540c886cd175214c681d803c880706443668ccc8323291479140b5816a15540118777016a211457181910aee017454f8403139214c401e8591908a29841f084bb10721f2c2d44531804621143bb86d30f160a843de45238aee20dc30587cb23da16c2201c023108a2a7c3bb8ae30c5a431c201878b0aae4d0c57188cf107902d60c880b50f4214c40118191016a148c5ae86550ca62a7c3bb805d0b221b3401e8b3903460e8c46a8577001a1e145d786248f0b0e8c3bb88fd22fe20e22c8c6d30ab61ef414b803c8a47008c05a8a9f0eee06443c28837107a1f4c3f491fb21461be427785230c26431c11d87bd0f161b3445c40b583220174011877710821ec429883a30b221b4c58186530caa20b459c8b5d11aa2d6401e8577001a1ecc01680e900f23ae42d581210fa2178c05a80628f671ecc5b6820d27252c0e29887b1032215dc02e80230eee2ec47de89c90c162d645814bb1804621044c785310c2629122c8c023108214c41d1819100ba1b342c886530caa2ce40d18b5d11aa00f45398577001a2db40168baf81d201e42d581210bba05825b6c20d220d2d7632a8653268d16460c88a730a6215dc02e80230eee16447de89c90c162c0e98791ed16723ae43e6935c95d34d5407a45918d9a14c401188410c2616445b68f068b2306448638023108214c41d186cd0eee35a40d19107041a184c3d883f5001a164401e83f1117116462bb805d18ca13b471584a90c221f3402a85ae8a6306442bb80231822431c6dc83b511aa272432a8c368323008c3bb85310d9a16440c8884505421ef454f878b8f16194c2ad4a9f805200ac312478b8eee20dc41e87d3214638ac6cb41918b2214c436680230eee06443c587e71f0220dc41c8655167227c459188110f9a1be411f909893e327bc317829d0ab61ef23f3c7cb183227bc591478b80461ddc0c885910a621b343c586530caa00f414b87bd1b12156c10680290c491e2e3bb8837107a1f4c85186f923f6139c27792bb0a4506462c885310d9a008c2f288411a52259c3c587e70c8227c452289471312)) (q (ReplayFast.packedGroup 6 0x3ae23ccc0230fa63e9a1aac02306aa180639d860088a701240548023174e114c3d48a9f03861e648f9883c953f1ea401187d30cea19dc5e18a9e88a7008c02486c90152114c5d3877d0f523e0441e8eb50fa60eac1ec81c30e021d2c075860b0c261fc480e47a980460d563d48354974f19cc3bb87291ef2369437c878b04362a7e01e8a0d87da003448ec57f14191806420860086ab0d540e148cf8e7e1d2c07589ba8f1719cc71540a980921b1c01180a90ca6195446787e10e7621045918b270f1627bc31782450ab62f4c3de48cf804602a402486c70c821b243508ba7119e2d1a3c5c6730eee1ca454f878b0df24c6464c8e1d14c20872467c98f0fca1954329891d0aee233c8cd86131d7216a42f180c3017e01ec210841d053e0e9a5e9c75526b524763f286530caa15dc5e987e9220a2472608c2b11bb11e8e33987770e521e8c37c4ba7815201243638641131e2e9c5a3c96713562d1c4ba4ba780921f942bb80230d421b244228ba717a733cc5228555177a184c3f78dd8974f008c05480490d8e1f9435086c9108a20b4412891d8aee33cc52285550c261fbc75c85a90bc602bc0618305055a37623d1c7e5191102a602486c70d42008c05487e10e76210447191dd16462c9c2de89ef0c5e0914124855b0d661ef43e987d90cea1dfc783803d09e639ba054c0490d8e1b24350802301523c1c3e987cb174e20f43cc87a30d6620f43be87770efe1d543f4891c975f04e401e491d830e24745de8cf105b20dcc5d7491da6a62472387c94f133a1c3c4944aed95da2ebe01e841f269e106a5d3c023108a012436480a91e0e1fa46e087cb0fa61a845a1ccf1141e251a054c0490d921a840118ba7175e02a44a7899d12522d0c387c6690e1e24f25d8c6690e1d04d609a88e4975f1ddc4ff8bd281532ec40118ba700921b1c2ef80a896bb143430840a98d8e1b2435080a90f961f3c7c088370efe1ddc5ae860b0c22184c28684f3148a0f8c23c40a9875602a46088ab919e22eba608ccf3175d02a61d5801f0c2610d43f887f5148a1c0455c83e307c22ef4678803d0efa3e0475a87d30d66068400382fd0c2214d43de91b308163e4405492031d4502a67f380a897a71ddc3948b029763008c5d380490d8e1b2435087e516ea18b43a58bb111d62674494896f090619a45a18b1312792ec63bb8b02974f263c1d58bb10f9e2e9c3098c47128d2ec61d580490046211436486a119e62e9c3098baf928e283c8df87d91aed2e9e0118b99908a29125baca591d72050c8f64b6d94b247b475c4b318cee0892581c67323f62bde37c8f3b0d65189657b87a918a203ac3124af784321dfc1f58e89174e1bea562c4ed0ed63e0c4e448fd89da3f623f3c72b0fcd23ce138872b219247ec2fb87cd1fc9238e42087770e561f9c41b476b98a238aa2c8c3771f820d2c3808db2809301244c440b592f2252c59889388093008c02488450ed60f6405a8ac5072e1f2c3e88ebd15ee20e205ac04900461dac1ec8591134e02d48ad85e51316238c4c7852d166632fc57282ad1d0e4d5a471c3d9108a1b344ba8967168e3114552476b804601243b58ac50f9621147c088e30caa2ea447948e3908a3c1c41b83e317511dae2c880b522b6262c3b5894f15e625f23b5d1f5162916462c889888e1f0c740d882b7191d1c361d5883c8da71fa477b45918092008c38683d916061b4c3b588450f4215dc05a915b079a1c3c49488c90ca6195401e877f17861f5c6148e3d0b21232655c883d127a1d545a9470f80460f642bb884515ca2c54309837311fa0f2c3aa883c8e1b02d40118049108a1e8458186d309221dac2c0915b11c6253c494870f125232e49c583271ad60ac4866870d0f9223242b7845891c7008c0248845016a456c1e6876b15ca2c54471861306e623f63298655007a008c422877f07c20a6441c88fd0836107c3e58ce1017a3ae2581c76b0046012442287a10aee02d48ad85e50d9a0a844d583cd16060f645b6896f154a120c3aa87690d8220e441e87e90c8224f45f0847d14252db65728b150a5a184c1b987d1083616a419b85e2960702d40118049108a1e84366876b22b62c0c4a7896f154a120c15887550ed21b043e48ae30ade201c320865317c200f40408a131d1e24f2403cab9107a24f41d588069607008c0248845016a456c1e682a10ed62b9458a861306e6238c3298655007a2ea41f088fd1731238e57286130aee0f2c3aa8ae30a451dae05a898a8d4b181428e43a58b9e25f215dc2b905763a9a12fc3e90fd24422024c0231832012405a825f074a26244d3864113162ec432a86530d4a184c87487cb1f4d1a964ba8b0f0aca3a8c7e78d9b089e38e43c389d488a70fa458143a5809230646088023074a27bc3a18399164e1a943e583ed1f022ea441b43a596ea43a453e87cb0f9e20447638f0684bf008c1d286550ca6097c3668c190f42160402480b50bca114c4cb803d175e1fa45e14453816a097c3668581131617945e98988874b097c366802318321e842bb8049068202d48ad876b0eaa1df48f98f070fd22db422983a484bf008c60c87a1009202d48ad825f1316263c4c486550ca6179401e83eb17861f5c296425f98321e8405a898b131e008c60c8577009202d48ad825f12d2256c4e58add070e270419287550c261c0441b896500ba) (ReplayFast.packedGroup 6 0x30de5a1916f186e33ec17c4c3799f624da5e1c837107e200c1d58af69687252467d89449653008c05c8aed0fd220dc41f83ef07e2472c1d589ef0ffe200c581c94715ef2bdc4ad8d0b12a92bde1588af906ea279c0c3834b04fa4202576c5770fc618ac30586251f7a182407284e70e6e4c3a50fca030fbe1acc1618ba5004e0682501c7db0cea19dc8a148c98cd21c141aa46a7967a2502340c5450a8242ba229c039006e1e220e2c78118d9055e37480e50c1902e6501804902ae02e43e787e508a6232205cc1570172012401181c50d4e40dc3c48681119200dc22987d50afa15fc41d884f1d4249ea229d26d0c2626344c586090e0a114a502c05b16521844286860a8d0302e402481570d4e1e2401b868114051a9e02481c502ae02e450180390d021a9c464c94f12fa49844ce46a78a8200e43aa86a10d4e23242b1898d11d7251c4c58c310cd2291c3829100919318443048113086a00b407a851b000e40aa353c7d917861822340c6a116da18065e1898e83cb184c96541c594061b2c0ab80492705055e05c8a030d42012401186730f02055c36581e50d021f2c3e787d10d4e412c300848f0e66263c4d387830f021d5401e88c9038a23ac30986090c161bcc077911e91d733c45de93350fea1fc411c871b15d624644a2892d035a2bc474e900891930fc45e791168e67178487e46819406055c36580b900461e0c3c087550e66253c01e8929024606b434087e9104620c449e8dc111920adc18e81b1140a397c36183bf090e21ea340c0b90eaa1ccc50181570d9624a40f281ad00461e043c1803d0246253c35080490d0224f415b831d0362281417786c3077e4c0a399ca0302ae1b2c01186730d421ccc3f48b428e67079450181570d9602e401187830f0219cc3508049007a2d0c340c67307e220ec42786810fba15f42bf8bcf091e00342f0801b098641242ae87330a261acc0b98e688d0319cc3ef8c7f0c033ef421a860083cb263c0118a030d4219cc05c87810f06055c3f286cb009200f434087e9104620c40f286b322221f942bb88eb0c2630da475caed14891a063c08783007a1a043f285770ce61f7c0f286b302ee003407788eb14b11a7e48c8e7712591a063f285770c021cd468a823d13b1055e4c78a030d4202e401187810f06012436a81570f9e123446f869f0fa2157c3398755007a466c30989670c12182c5ac84830de6039407786c3005a00340d4933c82af280c05c898f0d42008c3c0878300921b5424688df0ce600f40f286b3033600342bf80ef0c16184c0ab8a4483cb1c0473086e90fe20394309860c82af008c1f186a100921b542e486730fea1fc41b987010d021acc0cd81e5214a10642738157005918062778fbd143e3e922e4c19f1a29114e2668c188173263c0118049179a280c05c86cb08a649ea2dfc5bf129a1d5c4a544539406008c0248bcd1606114c3e58601106d114e0118a0300922f3405c86cb160619cc35085c908a620fc3ea8c450c26251c304860b1f7a139c57b80371ab64d7a57bcd5b15ed311633987f10e02322a2e4c0490b92008a581c673007200ec27686ff0dee07fc3808e6116060eac41f87d522a22722581c7f10c26251c49a860d056e034c1a940b9809202e49c1456192ce32044c540b99406012401186730ac202e43e5869f106e20fc8fd9299109d02e65018023009215842e484530046280c35080490ac202e42e48b030faa311401b8af70e022ddc8488e6095ef19cc57b4c458d42012436a80230ac2123446f8b030faa19cc01e8c450c12182c273935f1cc21bbc08681112001311636a82950ce61a844dc863f0232044c08f90010832184437786809607114c41f45c9979a42d22b0c673007613b45fc86ff0dee0874399800b097715842458c648173008c0248a030d421f9425d884f107a20dc5ba87d30c262f4c05c44bb8b92280c3f2802300921a845818453107e1f4c25d8b6d17a62f0a25dc7e50aee1a8425d8bc3186f364c4308a58983319a46624bb1933624ec5d889269787184c93644bb8aee2f4c6c98a59097612a45e14bd38fca18b48638e611a2a08f437c4b03804617241fd8a030fca01245e686a10daa157c2468b03107e1f4c5e98613218e067c56f86b297a71f9452c8b6d177a034c0918bc3144a479418a8a0f129a250c1e786949787039473088ff16b24c3a581ca030fca1a84024802316ea0f843098bc3218d172650187e5004601245e686a1007200ec5b686130c5a431c5e9883d07560fcc5818bc30d9617225e9c02314061a843f2803916da431c3168613007601245e6884f17861b2c5e9883f0fa649b45fcc4ed11f52f4e1d58b030b931fc42e4926915d62ef49044b039cc22c0a5e6c7e9238620fa5e1c6d5033e0a6c3fa87f106e61c04598cd150d662cc41274ba7856e428254fc9951292256c85c89369407263c0248947131a2fe44c449b1a3be26c449d49b989ce280a495c92b14b11806300883e83bb06640c281dd0ad11e8e14d84188f333c6c4c44625a44a2db2300c84f08a70f8494c43558fe62f3436f8757129a3f044af41c3878226e2054c77f07c220f2024c0490d921b1c01180a90c02114c32086530caa070c312835504be3a0a312c6250079070e01186550ca6180436386c90d4215dc3f287a306aa1e640e1873f0e96431c3d4cc9d1ea2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1c342ae822f05fa1844279800b0cea2e72117c023107e002450284f3091e18443998c17028644340af84bf019508964f787470c621f848ee87e913b22bb441b803d0552200c2748b3118fe2e520abc9ef0e8e1f848ee86a10d96067c35987d3106e20fc40183ab22fe2cc413e8f0d13ce45da05ac62b16d901460a780510ac6251c8ad8d0680a30124368814f0172008c0288157108635544d380b50c122f942a087cb206e20ea05ac8431aaa2df41fd81c90c2627bc4fc839d0536089c229875522b617943fe822f0e022034354903704f215048308007044a093c0c380b51a0e0b5459a856512ed08be8ad82d705aa1b7c37087950f2613dc2908201045e0a2216bc993200a25e20abc049029e014422980b905ae161c30484cd02ae1f8c312458785ae01240a780b90c2618ac4d389f910121ff216bc049029e014422986d10172008c3f482d70c1618242a090370f12490c3e892e30bf62e9216bc049029e02e4309862b134e27e44a3915b0562341c303832506ea0b6c2c3897485ab477c6834051804602e402887cb106e1fec30484cd0fc601240a7915b128e262c68382d723bd055e4a3915b016a26c416a8af1056e055c49b42d78aca0b560ab897683af27fc46d40518092053c8ad86cf0172008c16a925f17ca182c42180d310c222045de89a9157e0dcc409870100a20dd4578895480a32ef48ad8949125a473c0eb868b05ae014255fc947177a2ba2404cbbd186e20220ebc949129a25144a589410e06075a440c7e913b201847a080f50bf72f9c40942d5829e456c02480b90046184c31585fb0e021ffc4d3883d106e27e41d587e9177a1ff44048ae307c200f428f8abf16be220434582d51d452afe8ad8d0708562bc446dcb89126520264fc89a90c0e279c4048281184e24ea404c37510111c3601c92568bf702e401185fb10862afa2fdc0b913de18ac3098049029e008c2fd825115da26a44d389f90c0e2ef4309894711b60dd4401870d10130ffc8ad8af905b6040c4048d0713620d2c1a680470406049472d8b6695db1fa4500c3ef107d17ee05c862b0c2601240a780230bf600f44ec89a9134e27e430386130c56251c317803d024627bc2f288db06e6200c41e81430c2213cc21283ab07fe2ef48ad82db020602d4683834b069a011c1018d0501bd02d68ad80b493ff121c5b341d79aca075a4ecc7e907e220fa2fdc0b913de18ac3098049029e008c01c85fb07e620f440189a711b627e2303c95f12b62554303895c91b71ff45de89fe9013264c1db89788ffb25244a689451296181e5928b3489d300e400484e901ea18422fdc0b90c56251c01187e9178627ba0abc7571a61053e05c8049029e1b44398867300461a843f086b311ee1bf427386f90f0627648ee8cf3030e071436a904902ae15dc30385fb091e36f4405873306e60924415802d007a045c0a68099177a0b620abc0b90092053c36887310ce61a843f086b311ee1bf427381570d3f36f43058249022200b20abc0b90092053c36880230fc2477433987310d421acc0c388f70df2276467989ef0492280463f815704532be44ac4157929a24644a082870d3d053e05c8023029e1a843f087310ce617248ee86b313de3e940cd8dbd074204448d3414f8172008c0a787810f06055c0eec8431a1e1f2c94c883a82af008c05c814f0f021e0c0ee85770de615fc2be87dd0faa158c3e787d9128e1ff44d4803d001a08a440981570e6d08a60b28bbd0eaa1b5c2f2837317a24cfc3e48c37069639241a6822915da0b6c0c381010086061445681a91e36256a3fec7810ffa1cdc374860d01ca0444995882b101d1ff63c187811016204c4158bd1007a003499f88988de715fc2be89ef0bf61ce46a641dd8046053c3c187810172236c3e687cb0fa220243058fbd0c12139c37486f3007a421c0ee87fd1075077607280ef005a0774006480981721f8c3e5802313de1fec402880910760eac58148db8046053c02486cf0172236c5f2860b1f7a182441180d30de21ba43ef805d10260ab41b98c7f10c22d0c574cc3706992186430828a91b702e44f782270c6218ac3098023029e1e0c3c086d70bca236c6ac837315d22ef44d48b43186e0d341a58aed85b20b6c0b4804301fe22b44ad895509b64da2456c3fd07fe094c09288ac95d31fa4899883a91b702e44f787390c56053c40188db177a251c4ffcc3715ed236e05c88030046208c41589ef0e7218c431588db14020ab45a189ff15d219844ad4ae9855a0dd463f84ef13b2376c30849ff8172200c0118823105627bc39c805d0c621d5446d8a0118fe1af423d88de91b71f6c378925d1f51053e05c8023029e0e2642189ff1a1d053e05c8023029e1f343e587cf106e20fc3fd87f91b06182c7de89c9210e139c5a6931915d1053e01180b915da236c3ea8eb5107e2ca41d587d907122ef44d48b4318b21c0439b880101fa053c6224c5990261be41b98dca988f140c74d438996520eac3ec83ef07e2311c3808737100203f41c48c45064a053e158814e871325241c48944829f1f641ba83ff05b6053c032812101a6181c81e8348988f204c37c81c5042e08fc10e4b298fb227bc2fd88fa91b7008c05c8aed16522ef45a18c3711b6182c069834d06e6204c380873701fa2d3c622c95b0712255246dc9ef0c621ce45e188db15ed) (q (ReplayFast.packedGroup 6 0x35ce359805d0d59356e2ff836c861f1594157830f1d9a1f2416d887b0cd619b470a4d4f9c9e087a6a6c7010e0a262c3398403038a2c66696803c845f2c6411790f096932d240d54d4b8f261d5c4924d4985021e5223bc80b08ee2032696c3ed1a5935168f98d2d1a6700f4201c403059203cc7694d2d81e2275c01b8655141a034627780d088071e0c10c84030cf213bc37f4d2786ca1bea680c4ed0ef2340451a800c9a33207440c83ab0eaa2a9a685c3b9061e08ca680c6791f9533ee048930299d727bc3054cdb83fa07e413481c686f319cc1bc44d79a622c3c26b4ccd866a44ba479c8f31e61332e00d8f8e998b1cc455f8f3b0df12f2e3df8bcb0f7133061f0903899730c3c5b282db031a346265ac6730e5247ea64cc5150ab9324e58486bb0b89324614d819f15e50ec61d88b4e952315645484c8f8e32065451c4c6d9bde3dda62ec01918d92d360778b4c81f3001c07c4c4598ba0692430c7e310c130de3158c44973b052c61b43f98f1e0fe24b9c2c5173914ce8a38972826314cc09849b18cea26c2645c815203d32260798ef898db17748b94ac7852a2b1a5a6c1c5169903e687280f898cb19fc8dd4c5d98363a425cdc7e921812186315886087ab0f545cd4a29858e28a262cc0372485311697c828a986f00dc89f4c27836242f2559c7e115652f4e3398bd2958b194c56245bd908216f24dec9f31379305e2d292dc981f15ec98f4bc385864dda5d8c669229d13f631684fc893b009c24e44038f06100a1dac3b514112e961f58eaa87eb0fd47de4889829622225cec7e922592e562bd90d696871fa47f94b318cee423a0e8c57b03a12ca633d8cda8e4b211c39240a9908a02a2112c67704490a2e315828a964b1f848ee4b1d8076424a27bc4f71d6d2c663f08d74960710dc7a14af7849a3512579c33720612afe3988abe95df1d8477886be95d31d7c4da4abf8fc235f23c5c7290f15287e0218206913319cc39886ab11321ab2501c37516c927fe4ff881302220e824ffc50f0e9927e629e84c893b31f04633855a93631aac6078446923f143c35548db8ae22c72459c4850d89226693e88819c52202679d86fc8ffb03a403146a78992132c72a85450e1a20fa0bbc7df02ee1ab218cc2b706322c62351c98f13123ebc4c846978ffa25322dfc0090afe161c308428990aa22cc144452180724cda25fc51b0ea50fe66c08757133d0ede050806285fb05cc00642d792d61d9c4b842a9856e33e213cc5770c561f8c5f2422f8e8a18bc71241d78c1242b43084157833e093a0a7c8431896343a05ccfbd2662182a038c071076d014605c80230092053c02886a103ae1f640ab89f3044a27bc3aa85770afa1f743ea87e123ba1ccc01485870c1a034c0888d75102620ac38086a307f208840c281a9045e16fc34982a9167a277c4ae422f80921b2c44c82fc844b1f843a3819d0d65055e01181d70faa20fc1d58eb50aee012405c814f0ac61f6402887e123ba1a840ab8cf3044a08bc38082790552403c2904279929a252c3ab85be845f33cc3f088130d660dcc0c38bb7097d08962bf857d0fb21f844f787ff0d660674006415783ae008c02480b9029e1f5441f83ab0fba1f6402887e123ba1a843658157045e3c348bb873301a62be401480270886061c01d89f30e1a088487c818483af01240a7822508a6008c13c86090a823e2426680b900a21f845f288231056182c16b86a1016a1d548ee81d7143e1c042df82a90d262cf460c895c8d27477c807899a8b7f2534353891884f3012416b80230172053c02886a10fc2089422980b523ba09e40ebc5bf19e62ef45648bb10cd2341c578856f22de075a13cc0230fd202e4024814f00a21a843f0822508a602d48ee82d70c6227bc3a3875519e609e43ef86b3055a2e940c38611099a251c15486930d2e0b641a193868d2f2be44ae46938a422be469689548a43266c699895c85532494334869284f30b5c01180b90092053c02886a10fc208948ee862f13de1d1c3f486750d2e161c30880d3128e0aa413c827714050aa633b82a903822cc4501837307561482349caf3123d0b5e01180b90092053c02887e1044a114c3aa91dd0d960b5c5f2860b0c1220ac41180d3099a150417e932b25c6204c3808c3485af008c02480b9029e014436586a10fc208948ee89ef0c5e18c43a3819f0d661f4c3ed86750b0e184406982d705f9161e2a084f285af034c82b822f07563ea2112c0b9004601240a78051044a0b5c34985868ffb257c49d88e9124d161e3f086090c162f948ee86a10b0e1f4c3eb88270e6600a4013811101ca03a415588130d461ff4279803b210608848de47fd80164ba423c47338fc2297440986b304920e822c3c60b01a618243f091dd107e0eac843870d0b0e1f7c02f8ba5059600a4577469385ae02e4112860b01a6008c02480510fc218248ee87e913b22bb441f8479075631fc2c387de8c0f00a427945878fc21a4c4098373097e1486158834c897f253448c8d2512810b5e01182250172182c0698049029e01443f091dd0d960b5c17ed1771e1a28941d6822e85af034c3f091dd0fd20b5641f83ab045f3c345a79176844b008c02480b9029e01443508157044a27bc3a3862b0c6218bc3f091dd0b7e08bc3e986b3030e2be44af891b125e47644ae422f86721b543508023107e) (ReplayFast.packedGroup 6 0x3dac3d4844709c627a4427802d0daa20e40cf828f1f1207ca3d4c7e51d7215dc2d485e300ee00347b587a88bf7040c3f28cd10aee451c4128e5f0bf6355c23392308bf71f942bb8eb90b52178c03d80771b6e0032081d041020619544448449229225a43f186a50bf6209453bc80b101e2f9c7064969a2b625a22fdc7e300c23d042fd8cc29113040c4448a4da3ee3c3464d917a9113040c2bb87e30d4a1b76786843b22ed1a964218d5488770ac41ba83251bb1040e820888922b6040c3e588250fd241342bb8eb90b5201942f180bf018610ec512917b055e0c547ca8dd91bfe45da21dca97101e0dcc1b3ca2513523f72081c88906ce1f6c4fd86a5087619f410a836906e6040c90e898e820722241b387db13f61a9421d867d042a0da41b9817f1f2e13d4015851922921f344d586550ca619042bb85811cb2293441485f504fa0aac53b89a9144a45dc1578e3308020b6c0328d9b020616b42f180a500e6221c42f819513111a961b389fb0fb61f344448cd10caa194c2bb8eb90b5201942f180af018601ec060830519021d24512917b055e0c5416e8f951bb2061c8bb83730dba1a941b54c818f9a16a42f180af0fb60c143678c8110722a5c40587551b2e1c047f04c8190861f6c3e686cf144a26a415782db05ba0dcc0c3881306d21c040c18cdb1ffd0d9e444915b06ce20a4640904d889225a43f18e59101d320644483670ca61e24139848d0aee41ec8fb917b13821fcc8bb83730f520da43e8907c86cf456c41c904d08920d9c4b4d1f70d1226544b48c8113250d9e41c904d229203ac6ab8f99089215dc79692d121de0d9c4fd84630e021d34123827b210b06a4840d15b0d1226544ef8992a09b1954329803d20f6213c3a491f70aee1b3c8ad8cd10ca612343d4907d0fa24134549837106e6104c208826f183607d483fc7f320ed413630280f30a3a003487b904ca0fb1f7c1ad92d08f5315dc223860509c63e4c87b820b06d600b43e887a8a0f7194c24685770fc63cb4801828b06b6178c968807b13f6111c30284e3054a00b283bc9971ad624a2835c0ef1c0d419614d841903a6093a7f0cfe1231d41864b083191279415e2bb8609007600dc5dd8b6ca0ab1fbc8df8949162a252a827c83707c2213a698c9a1133a34c44cb504ba3ee262c36f86631311411e17d91eb132d410e02e91491cba03d23d0c8410f414106309862b0b3140f6936898e8b3347dc2cc503b8aaa40e64a78b4f12c1400641c9001109d40ce00482caa063408c4c7902b95aa47fa811c7f5127a265c9c58e329fe70fac7f9800ca03f1f8c874501b87260a4420c4db794ba204c6db8dca9f3f3e7c2d44ad595ca2b5280bc55b0f754016802895b12ba35b448d500593524014804c99723fe4d12802cf9527160b7278ad0c70c5217e410582930ab63c541b650038aee18ac3f185b09fff26244c586631ad624827fbcff71291328e651892c9fef418c3474ff3859230a2506c57700120b240798a0d014228247f3c59b00c5027e1f680f1013d3eae7d58f909fc715dc14585a9226230a448e4fe193161e548b38e099c12248272ace551c553f662bb85a90b5e321403b867900193f2e77e830a9f930b046144a1b8586286a7e1c6530caa20b401e81bd06020c0c1628cb09f5f15dc7d74903920624da7d7c6530f0213b447e86110cf248ba7d5c15f022a04642d64fa7977a3e9a6cbc03d1f12365a7d3d2c712593e6e38683f3150240ca7bcc5771ef13e0e106828f04f53dee03b85ae9ef348642d64dbb9b76274a7bbc5770bf232142cd87db0cf24ada7aec7f7193625027a8cde50df6379428c86fe8c0f15dc2d8921900fa11143034f439eae0db276ec5771dba3ae2798cf3900f93c8e2be84ef20bd13a63088609022613a278cc5130ab93c5657b87ba9e1700dc00682c91a9d3c1611d821e9df325841dc893c9a9f353c1b84ef7926e2ed44864915927e2ed448a4c7d84261cbc37c4b5d81e62d74504444398fa110c63dc02918f53bb64ac8f6112692dee107836e96bb2d745bd4c899526322204fc09f02c60532769c2af126d3b3e6c089909ab718bc87889ef0c621cdc1098d5a923f247c0758a5d0d56204c23590f0923f1834221850b123d1a062a08e5f0c2203cc7b586809d8f14f42604ec5858e17d41b48371048a45d275fcd8906d13ade5e28eb69d7b1d3c6c44eb7a52a26f254cc2c91531248e4b4893715fe248a756cefd06e13aae43f802c9d4f3a4478a860a9d431f547ba860a9d3709046c4836e9d23282410a820b20b60032744c6730426398437e49e99d0e27a4355412b82560ffa743c6b104961aaa741c0d101e224744eb800c81a300dc01c80d09aef47dc6bb899496ab0f6441d431386262d5273bc297037a07ea474c94712b224d447489209cdf2574572895a9cbf19dc80d4a9395260dba720c63114f937361638dcc9c7b069466d4e2b8992131c288855c9c2b251c4ba895924b6242a703c61120ca182a6edc2c107ca410a481c9031271372e409851d21e136e649b89390e0624ea6dbc4e321e136ce31889ef14ba067c3564da58492069a6cbc26d03f5362612683a88397072c23b4d7d900643c42738f989ab7356c86c4d7989da48b231fc61101d618fa6bbc95b12463bd44c94a2787d20f0a25fc753097e289a6bac73d17e11d3e01480270e9d))) (q (ReplayFast.packedGroup 6 0x282407580f108f24b440818903104e0d641f48f2d1026197c28c870114ba400c14586cf0cfa3714512817f018603041538fe1231e1d5c2fd490386d243c426f803c82070d7c5158812817f02bc081836707c202a42bb860900762eec01b84cd017e2db43e587e5107e1eae3aa904a817f15dc057860900762eec08183e10152182c5ae80eb1d221eac3f28f6b1d7216a44f48dc50daa030c05f82952036106482d8a21001a2cc48d247ab815e040c1b380a90aee182426691f70f561f2c478875518691eae0578103015215dc304803b17760d9c8bd860b16ba0f8401b8eb90b52371406180bf2036416c006924504d90d9e42182788207040c3bf80490f4215dc0578609007636145dd80370c16034c1b38b6d0f9620fc1d5826b0c071eec380903a86cf1dfc01d83eb01d63a4441f87d706d236241d48c7b0526405a081c103109e15dc057860900762eec01b917706ce1f945b683eb10761fa42afc96914490d9e8fb89c122f5040e01d855f0aee02bc3048bbb006e182c3f1900305162db4032810f00aa3a4403e80c30182040c6db8a5d1ed6003435986ab03361b52081c3eb006e00ec8ad86cf02061d547c48d970d7a40544818fe11246180c2fd4103907e25943eb8c2306cd02be08180490ca619540bb81030092194c05786290ab6431c31686130f4227ec3bf82930f561eec3a591a08f57194c3bf83eb1e29118e3f48a1a815f040c02486550ca602bc0bbc463007902be0818049015e1e842bb87ab0fca28a48a4846708de1954329803d0ca6156c0bb8a5b8e0215544c741778efe1edc3dd8825052600b40748f6b02ee0032514c7e50aee3ae42d492190bc601ec03b8a1d9ed627a23d5c0af02061e843d5898e8b8f456c2c08bbd0aaa1f2452285070fde160c0328109008e16ac2f180a500e6221c42f87210e26264a2c1c9a905b5118e3bf884505322f2a12fc7e9061502be08180490caa194c12f8825105e2f2c23190c5015d118e41788250fae1f2c3e981030ca62b3c3db874b01d606065828edc815f040c329804904be20944178bcb10661fa43eb87a1135619042f280af0892118c14b89fa815f097c3f487cb020601243d089ab0caa194c32085770bca3ae42d480650bc6030c057807b018228740c0425f8206195432985c70aee28a46ab91491f32097c3f284671cbe0032231d15b1246160c29685fb17d9097e075810300921e8432a865317520b0412f803d1052118c2ad8a5b00592ea6224810300921e844d586550ca619045d4858308c6156c01689fb05261eec3808f4b1382256a231c46318f62e4e136800c9453040c024857714521f9472f8eb90b52178c03d80770e9642dc3554a29972628a252dc29314b52e4e3e8810300921e84329848d0caa2ea45c9855b186e009c9b08a5a986f00b43a880eb0f761edc416837104ce27ea5c9c6550ca615dc63d803d14cb194c32a826d0fa20fac54980f314c92c16075811b152627ea52dcbcb0f7620b46c48a5a94cb1f443e6916106d5160e8ad896f133a265c49e848317c2272c23e8583151128a62bb810300921e844d586550ca619042f28eb90b5201942f180af00f6030c060818114ca287650e892f12722c1449b4a1d945200b4514855b22b62ea450e8aff853a07f412587ba9453456c0158c7b04da38f450ed1f3124617ec296870b055a40122fdc96b15fe2492136c2c7007a0854134d1f306d106064b7899d132e00f42418be107d637c45448769035211f41808a131279040e0c086130c5640f40c085f9218e194c08191f319cd040e329848d020606042fb86710caa3fcc01e418184d206042fd914901a609b43f488899e1a28944c682b7145232a461b426d82061f942bb82690bf64524069846f08ce1a840c089ab0caa194c3208a1d00be03a402d803d0fbe00b432f869d0d3209b41f082911e1a2e4c1278373111220e45cd8755177a289461b91851be130de4c78c31069a1a544b5488987c220a44444b939e1a07fc137830b177a0d44514c37d131d09b62bb81030fca09a40c085fb0d42119c8a48a1d08de1954329884f04d92876661800d0e9e19dc0bb426d80be03a401e87df005a1a7434c8cd7007a20e4870826d1f7517ee0c0826902061f942bb8eb90b52178c05f80c300f617ec41287e9106628944b489e7883a416421045fb84d215dc08187e51d72486432985fb001619dc27987df0a1e2e4a2fdc1030fca3ae42bb85a90bc601dc03d80af04d2486400689fb0cea1f7c4f490330daa0fbc6664181820609a45928c370bc617ec2339147104a20a441687e50caa194c2bb8a29001a00f450e8a1b02fa06048bb827b04fa3c3451283ad13cd28a60818269164a30dc2f185fb229211bc8a38825105220b43f286550ca615dc02f80e9007a3cb452e802d0cbe204c11f8245111309ec0d488890f52262a444d1850d811ea60d489de8bf71f9475c807b00ee3dac399426982061f9432a86530bf609a43508d5708ce11bc8a48f9901d600b400682c7033a00f410a91f30cee28a475f86ac84d317ec2bb88890fd2289441988250fae1f4c08187e51d7216a42f180c3017e194c2468969083a10841b989fb144a1ea41338269030a061c7194969935245ec8bb82af070e3762444c1030bf627ec2bb87e51cbe3ae42d485e300ee030403d80c30ca6123432a83eb001a) (q (ReplayFast.packedGroup 6 0x2bc32981e50eee012423e87a11356123432a86410b02077c24b898f007a259c2f285550e022ce4006852709062f84573804d01021f0c49786c10fd20fbc1628efa8a4f15544a3919b1bc22be419284ff10f208dc6d0449791aa23fc38085551e96265a1a9c0af0ca607943bb804908fa1e8432a8d3306a511f631690c70c5217dc628855b0df6101e11d87ba86a7012424688df131e15543808b39007a003411087cd1c521be46c282670f7508862bb8f9f1d71079611080af03be07941a983598c26464a0f2c221135602bc3298655109e077c1ac864108921ec40f24353844202bc3298655109e077c2bb8353264e178c2d487cd0f9611f441c435992da25bc4a98943007a42e43c2893086a702bc329848d11be1954110884f03be15dc1a984e7264e101c41c87cb06b1101e20387cd08fb263c21bc555007a1c048fd4407891a237c2bb83599d72157c03b807b0aaa00b4380924686a702bc329884f0caa15dc90c85b10f9a1f2c99388fb0dfe2ff441c4221815e15dc31587e30442451c405880f0e6e044408d860f1bca400a110c0af03be2094414882d0fc618ac32986410442139c1a985e30516374464186731b7a1a8408d85fa86a702bc32086530caa20b4414882503be088427384ef0fc618ac4d5857706a611246f286731b7a1cc435086ad1e5a0dcc98c8187001a0b140f28e3312610d4e801807700f61cdc98642218fc618ac4d58f790bc6259c31585772432400c224848d03ca15dc3f18dcf05c6029431592192006112430780d309062f8457384971be202043e187c70ae2149c36081a904c60c2c18080930fb6017c006833502661bdc37f88ff0e0207fc1a98ff683cb24d4026c48317c211f457384971be2013404887c30a4e301a0efc40313f5040e01e83e3086d02fe1f48406815f02fc3158103015e014431490c70c26077c8c98845053e2ae45de81e515be27620f2c84512de2674241866915b62f2c3e4851f0ade201c36041df817e18ac0f28103815e02fc863862902060884315861303bd08861ec8049108a0a7c41e883b0efa1f5c2ad8b5b0f81077e967917a820702fc11085a30c5618a48638613015e15dc081804906b20fa40ef88cf08ce0b54313c00d0a3303cc5ae85bf0c2214d43dd823b048a22fa1acc049015e247420381df119e119c16a800c844302fc31590c70c5a184c081822107d2012405781df0fca233c74386af0cea0bcc11e88bf1ed1077e0ef835915ba39ba110c049015e15dc2f2891d0442101e16089651c9e1dfc3be9194844308843e587e5107e1d540ef422184421f4c3eb8e8722b6077c1ac8add12ba14b44ad4359a2b625bc4ce896111ba24f2110c83f0eaa077c7438e5f216d077e9a881df12d6419c4c94103817e18ac30992d4817f040c02480bf0aee02bc305860904420d644228ab922b2146460b8de5177633243f28abd0b5a101c150840b0bc6007c0634519908a15dc057860b086e050c87f8522886f21143d085770c1620f441d877d0f962ebc01e8eb90b5203946e280c313cd0d6611083590aee02bc3048de50fca2eec29a851f0a1610dc83881030f42012430580d30c4e4c8c1d5870d18fe118c3ef90830a3203a43dd802d04fa0a746799039148a1b3e81d91bf0fde0ff44a046278fa61fa42e389a9177a189c64d8b6f147d189e4a1894b128224b476684830cd2291c31386c08b8f258449e894f075a40e21acc1030f4208840248577015e182c0698a2906b20eac81c903b20aa0bea1acc10300920884514915b0f4202fc2bb80af0c160d643e587d1107e1d543be803d0282171c57d830a8b8f15dc2e3896f20ce370a1acc1030f4215dc0248221145202bc3058b6d1d7216a40328dc50186157c3678bbd06b20bea367d15b0fd244ac57e883e8abf258421d894e86c72ef46e0904706b315543f785828443040c0248577015e182c30480eb01e20d64110884507b24bd441e43598aee379480c8e2d0fca1d2c16ac677033a1ab2110c577015e182430580eb1412040c02482210fca2872110c1030f4215dc0578609017e182c07880eb14120d0402484cd25ea259411083ab06c60d9401e84df0a6a420c0168165044e0b5414e81990f7e209c1ac87cd030a127e0d48eec86b315dc75c85a90fbe37140bf80c103ed0b564d4915b124640748188c47242e2c543858a310dca042c6b142218aee02bc304860b01e203ac5048049107e1f4c3e587d71d7216a46e280c3018200f426f8535210600b41078aff06d236948de4103817e15dc057860b01a61824081836704420b548388bcd11110b5605785770c12182c05f810306ce08840288a4d0fca2db422980e513d21f4c5ba883e84430f6450480eb01e211e400682c7007a137c8714103817e15dc05786090206213c11082d520e233249548bcd07e50b56057822100a2040c2bb8609099a28a496487ab179908860819177109e02fc2bb80af0c12182c50480eb01e211e400682c7007a150426f88f1179a20f401687d30f960eac1b2855f1bca06740c281a91ec22892081c0bf0aee02bc30580d30c121f8c081805106b228a460b90711ba20b542f1850b0fa61f5c3f491590bf6009c074810d0442484c8bb89a9177a127c0cd8185035228945e38f0c8bf72974016881304921ab21accde50db9040e3f180af04f202fc2bb860b0c12) (ReplayFast.packedGroup 6 0x256a294c181009a20a42038755092216042f2874d09ef456c2cc8a150a061af42138459118a23343d5852909ed1eae8fb86df265234c23a6c18104e601344148407106a15dc3a687488f17003453f84468e9b09cc41a87d106d20dcc1b880eb0c0a1f348ad91f70caa194c7c4882f0eaa1af423d8447001a33740c382f31c661a2c73489368e9315dc2d48eb90bba37147a144078c561f8c405880f080e09343a64181a0820602386c7f1240d060632a8653030200f2352c43d199d19f61868cf319e20f84182454b8fa21f2c026857706162d0c77e83f52092183a1aac99d0cc6265a0c0c18106aa1f8c8fb84bb993e263a252cccf0982130c00c86d086ab0604026857706aa2e54252844908d2305c8a485ad00be03a425a84b7005a48ec77e86a509761fa41f7830518b20cfa25dc31f067648e417c8f4b0e0236e4409880b06e60914124823f105a358413d81fd03522c2c48042f9926e0be477b44a5809a00fc00480070ca612442bb8eb92432015c27984f50a1e11dc8ad867d205216045de91f7142a1f242158459118a327c8c39137132d11de35292fa86ab060432a8355089245246618f4117ce204c91d43558ca601341ad855d030215dc2d48eb90a4e177490c811b17ce181c65884cd09e610f4409800b23ee456c1fa84770fbe20944198355052a3cc21aac3550abd11de3eb82cb07de3a3c20ac84f10710fd6368801b09890d6e01484690a4d060632a8653007a11dc1f5818106b61f2c41287e907ea43dc20a80f313f90fd60268029005611a47a48eb901e62e5403289fd06e612921adc18107d615dc1fa90f7094e0d6c20a44a78fa22ee47554415809a194c32a90f704da003422f915b08ee47dc1f585770a4e03ac3078f93099a07fc372898a87eb0fac41c818108ee1954026857708d20fd430784e31ff610543e88a6506e20dcc208821504de003421b8303014226cc252cb7305b60abc90e893c886f01dc2ee85aa882b11a401580290aee10da1fac3eb030200ac622804d08d200a441c915b08ee47dc1fa86550ca615dc30280f31e921f343e88415088e2994006837306be2f0c7f4918f20ee30c4746441588d214742a5802922b647dc23d84a5094e128c2d5807d131235ac25d8369082210546ed8d4b231d12ee8fb826f04ce07dc8c78b671249105620884151f21060623b91f707d6013442788390f961f5c25d870d0302394a386c0f301d600b41058369048a09ec0d4852708924202293c5770b523d1c75c44bb8f9600a401584691ca603cc7a4447787ea01342bb87e308ee204c41290f107320e6c234843786b63d221fac74917ce0fac32a8653009a0fd420384f321e23e645c944078aee11a428788610c1d0fd63f1800908be3d2443082a482ef398499940b58f9605dc1f0883e815f155483b404d815e02d43bb8049097610dc026857707ea00e4293883f0fa61b7431690c70c5231442ad84070df11b767de86090c16139c0728c51261d149e05780b50eee012425d843707ea01344718577028613a695d860a886f1f9433987290f162b3c35686f90f763cec14b88f687eb13a405780b5097615dc1fa89c9158a184c3e98b991f010fd6057804d016a13a425d877707ea1f343e5883f106e211421b43f589760124057804d0a4e18b48638c51007a02bc3bb804d07ea20fc3e993328a4f15dc7de92e116d90fd62bb83f504d64b845ba862d0c52314480b44e9815e013405a88e3131d12ee057804d05eb1ddc17a81e518fa1f4c8f9883e891b0f8c427435981de18420f2c78109da28d47d740b5891a02d402681e5131e259c3aa80510b0217941ac87e507e7419c4c44359993e26345e4919b139a419c38087ef0e361c7432f89890d5a36840c3810905bd079624683f306b202d402681e5015e00f41f1883f0fa6263c2bb8947092f326c57587010c261bdc7de860b09ce4c3a1f9c04d015e15dc4e484ed09d218a425d435992ce013424680b5109e02bc1ac83f30eaa01442bb8497128e326c52287010c263ef4304860b09ce050c07280ef107600b400687cb0fd20b548338a9e892f123405a898e87e7079405789e306b3123405a884f03ca01342bb8bcd107a0fcc0a183590c1502d60268051015e15dc31582790fc6182c1b38fbd0c1202d427380e5017200b439b867b10264c3c16a8373104637943ef8dcf055a26a46ec448d83ca013405782f5052212341ec83931d0630347d7803c891b02bc02682f505220794246878116311236057804d05ea0a4442788f1107a1f4c47e91f2852318ac3f187390732204a0f2c967009a07941b3898f009a02bc3c183e1107e1f4c201848d0c26431c1489333041a1cd413d8aeb03522a2c4a4448d815e1e0c2018037007601342bb8fbd0c12182c273935f08fb1c0464f41e5815e01343c18037080601440bb80b5109e20dc3e9883d14b647ea05ac5770c5602d47de92e108de1a7c55f41778f961f8c887404d83ca1954329804d009205da110c8431a81013632a8653007a259c32089ab03ca02bc0ef86a5131e0f843c18947009a384c110404d8892325c2418be115ce013404087c3126a1b043f481a918fe0c2a110c0af0ca6123446f864103ca077c352898f128e1e0c66886550aee2f840408c9b0e024c645ac800d04421f343e8933326be4bf4031435383522a220f2c3530892)))) (q (q (ReplayFast.packedGroup 6 0x1f7c10686ed051e12fe1f79138851f0a3c2d485cb177a070c1f0827b20ca0dcc5b98dd8876f15dc2d485dd1d72371429383b7001910ee5de89a9128e38dc4c743b7804e12fc98c42a78caa194c699818083c719543298181009a15dc315828b2006172c2ee81df243213bc11081e30ce61ccc08d8dbc83c71a94824806504421f8c32083f503861fa411087e31b9e482c3ef86f10dda204c405811b074220b401e81bd1f05070e4d48989128e10ec79a892f120e2f7c2438bb5167e121458891528303078c0c0804d038611b491e4181809a070c23681e3182e11240c085770c561f8c30583671ba2182482b8c05096e12d45dd89ff0072009c07a800700c21fa419d81c724720be4153869713c22b220e1c181009a14a43f284770c52431c0f180511d0e19dc2bb8675001a1f6c3e9862b0c26070c5e685870b7e075c069859b06160edc77f459b87560f7c9369038876f1f4c41d8fa1109d070e0c0804d0a521f9423b90c703c6014474386770aee19d400687db0c56070c30885991c0e412426080390bba166c1db41c3807e1f9474386770fa6197c30980550b5e1774338819f0d5e1c04123867d0eaa2ef43e4926d129e24f4489870d0d7e2ed42b78487038519f641b883f109e10241f081c703e919c6936870e8c03067c0fa45998a7a10f4703452983c614a431586008a5301340c084770f9615dc30588610c1213340f1915b0aa247b42d585dd0f561d548ad91f7179a263c64d921d129614a44a6455188a6050c41f44ad866e31e2254c9bf095200b4072803c8953138c00644778aee24aa231c3eb10fd0dfe7488ee084d31f4c41d41e3830201340f187e508da11dc31582690fca15dc23142698302078c02687e508da11dc863857704d216bc1bf859901e601dc30890490a7a130426186cb00350dfe02681e308da1f942bb82690b5e01940c0847706fe2d74256870124d20c541578f6b0aa109a60c081e3009a1f9423684770c56431c31685dd0c0e166425684a90e021f4c3eb8de90d661b2c47b824904d1181e02685dd000e28322ccc03b009a11b43f285771ed626f4743819d041e0b1c36591bc895b01340c081e30fca11b423b8b7706fd12a647884530f1240dc7b5815d10763a1c42786cb067a406a1bfc62b218e013423687e50aee26744d086690eae0dfc4948b53127a118e3f482c107d2118c3ef891d216d0dfe0cf86cb1d0e1abc33b867515ee09041bf44778aee182c50480eb0a4d0b2e1f680f11c9d078e82081810aee182450481e30f9a1f2c3e887e311e247dc2a08789206e42ac41d8373109e43dc271800d19ba061c3f9918683db38cc49e41e38aee060430580eb0c1228240268527089240647168bbb20e2083c163803b03c623c48fb87d303da421499e41eda3ee0b1c8ad91bd030e3694347836907b235da0f1c5770c120134504860b01d6149c838901917760b1c8ad89650a3e38b4107844906b60d9c878836910260eac380868913262654769893712b6427c3ab90268303078c3158613207a078c2fc8629218e01340c0846d0fca07b41ec8f93185208f412087db0d6507b60f190c7009a060423687e50caa194c2bb81ed007a0fac1058a99226217dc863804d08da1f941f58f6b0e9a3a1c254867083db078c0f683e91f9107b60f181810caa194c01e804d08da1f942bb85dd0b5e01dc2fb865507d63dac3a6876f0ce21b2c25683391f55078e0c087e5009a11b475c80650aee364c2ee86531b8a183c26681e313f607b4165847700ae014c2cc899d1296243c158837d065237622ccc3e10b321fa4747830b0cfa06a44ef894d0c0e30422ccc5990c0e19a4294460793420df44a64529977a1d5c60c86e70e0a244c49e894f16e60d0e1a18a0688ef15dc3f2846d1d72364c2ee8dc50c1e149c1ad8607004e1d3c2798de90d66002c36581a08597157c16588c908ed07b60c087e50aee01342368eb91b2617746e2860f13f6078c35280650caa194c1f581ed0a520b240298a9306e61d142ccc5990dc624e23a2ca71173516662cc893b0dc72dcc7fc459998622dcc7ee893c8a531f94236840704ce08541058eb90aee364c2ee8dc50a4e0d6c7ab800d022a435420c89b10d960cf20f6c84f0fca01342368eb90aee364c2ee8dc507d6101c139883913fa046c72941e38aee06043f2804d08da3ae46c985dd1b8a183c3298b25228e20b441488250a5207b427986750fbe0b2c23b89fb0f52078a23bc94b08762572165c95f087625320f6c7e50e8a11da0f1c5770fca11b475c8d930bba371430787db00ae1ccc1ad8cb1004e13cc00582cb04460c0413d833f03da078c3584529931a262c0268181228e20b43f2846d080e07fc2bb8eb91b2617746e2860f104a133429482c90fbe197c3ab86e68a5315dc0c087e5009a364c2ee846d1d72371430784cd228e20b420381ff1eae204c38087570dc513de4d486cb03ea061c16e440795321d220c0c6550ca600f40c08273009a20a420388350eaa12442c085e50a52166422f84f70e9b17e48638ce71fe516668ad8407092216042f284f70bee17e48638577153230a467387db0f1514a60c08273009a20a420388350eaa12442c085e50a522a6427b45298302456c0268829080e1d5432a8653092216042f285290892117c234800d09ee09b487b91f70d1245a44c989951fb6) (q (ReplayFast.packedGroup 6 0x16040e484bf26563f0c0de80810c1e0c347c186ed005a204c07e8373128e26247a5868d031a05f478d81b71142409c42a417d846e0ac416d817d131a049611b87170ebe21ac437887510ee219c70c80170156369c092834882fb244403987171a2505de19d89a90dc61c0440983732186336c2c1407d809a015c234845f08da11240c0857703be05f403e87cd0f961f443f185a30b3a169c03686090c1600f4696800d067a485409c814100a2084441f883b0eaa1ba44278e5503ca006c0bb933c83cb032c256830d0822105c12781871c3628fc7c2417d8aee07941fa407d809a015c0ef846908be06042bb817d04f234b40068587067a009c153807d05210a9e2bb8181009a015c22f8279001a161c0be8d2d03be0a9a148c469067a014423684490aee0a443aa879903524ae485d8613092e152e25b85ac892f06640fb81f905360cea19ed29f13750a9e028846d0892177472a8019054e019460286130a961984346906315d64e2a153cbbd054e33c45de86610d1a0b6c831837d27150a4633d8d690e023d2c4a48497132d09e613c817d009a015c23681df08d2117c22481810aee3514006867b007a161c10b878303d216fc37c89eb0fae00b40ae8701048e092c0c286e3249e2a0419e841884f3013402b846909fa00b4236817d08be11240c08d450e8905f6026805708da077c234845f089206042bb862b04f2182c1b3829101e203940068051005a1cdc33d858710264c3c5de8373048a092441187df02fa15ac19d81f519e6160e9828319976e0be40c9891712020c6448d456b8c5630140328582852315dc0ef862b06ce182c02b804d08d2117c236844903020a4407584fd0222204c380870f0dc50a46016829101e9077e0c0805708920134236845f03be1f8c34b87cd0caa194c006803d042e1e0c37c87011e9648446e141df8302015c224804d08da117c0ef86970caa194c4fd8783001a15ac98c4745801a19ec01e93330ad71c047a5856a8e1b3d2c4c446978ca635120efc04d0302015c22f86550ca615dc11081df0d2e1c3c993870c8e673d54409470d88be11b4224870c8e1f1fa46e7800c8e1b003498c87010dc73d2c17c46978c5601340c0845f0caa194c27e8737101620a499d468fa0c2253a33eca8d132d06ae3f481aa8ce306040f1803d17f21f4c41f83ab177a19c45758905176a24b2338c9131cfa24f205ac5dd1ef5015e05a80572579161e3f48dce8a97252457589968a5307845758905125a2c6c58541e1922630ac49e40578302015c05a81e10c56078a1fac03909da417a153c949132e0df49a241e383ca2c620f0c1810c5618a4863804d0aee00ec01b84030f0601b42ae8051179a2f4c0f081e3001207a43e987d711f6028424785ff1fce13020f4d04f107d078e0c0803b006e100c0f08051041a1e0c0268f23001a4c64247824b048e0fd48d281b907c20cec0fa41e180a201342bb85dd0b5e130403b8f23091d02d62bb80570c160604026847700da02d40779228816b01342bb80570c1602d40c0847700da1f943e887cb0f9a182482484e71f7a272424783f5001a00f40728143005a20fc0cc82110eaa06140bbc1a90fca1e6205ac04d0aee182c4308609209206047de89c90bba3514028848f098101b63c180b480af060415380570bee01b4863862d0fca19cc5e98e611a2a1e0c404406d80ae06040bb806d0f9a32143c189fa82ef078c32980570c5215742fb90c70c260a9c32a8181009a3b244fd8783041a4d04642870115ee1f4c3ed844107ea0dec6698177098240041f08f5d131d05de3c18f770cf63212036c181009a17744fd8783190a19ec7ec40578caa194c01e804d03020a9c02b87e502ee1f443e587cd03c6195432985770f0607840f480070012333c03683ef0f0a0dec42783f50a96326476a406d8aee334c3fe806c86f706f43c28b43109d01b6670803f03021e0c65086550c8215dc66980630c0a23ec7148c8d0dfe0e9c38084f504e2099c870884f08320c345de852906f601b464f89a1132e323c7a58a39031a36ea1bdc2db0a52161c16e823506f6326c1c7894910d62cfc79a88da86f7265c4a78f4b1e6a0dec6dd41e98f9a16fc66181e90c1e1b4400d90490d4a13122dfc029004e32343a984ef267507a6661860f09de139c006802d033206e414741e183021e0c02682a700ae1f940bb87d10f961f340f186550ca615dc2d0921909de139c82486a5098613041fa81e903c20a3c911800d097e01e401693331f061c041d583e10b37263c252c9a919363e9a147c7d10f9a492a0bbc5770bba16ac90c84ef2092129202bc6550ca600f415385771d7248640c084e709de078c32a8653009a1e0c02b87d3104a1fa4419828f0b3601e40bb802c8b373ae403285770b5217742938f57001a045498c8701076e0cf420e8bbd19e2157c64d8f9512810ede3659102851f015c41987e9104a1f4c0c08783054e15dc75c92190d4a412427384ef00ca01342d485dd0b96078c32a86530c820fd41db81c300f20a54670802d083e0934999405783021e0c15385771d72486427781e30caa194c14786730fbe015c006931909771c0425d4587927a326c49645299226326c482428f83021e0c15385771d724864352904909ce13bc032804d0b5217740f186550ca619041fa83b700f2015c0298ce1005a) (ReplayFast.packedGroup 6 0x466465e8e8c80bb01f48a480d3009a117c00680571aae11b422487a10caa177402e8c172086330c7bc8027021a1f343e880bd04f206fc0d3818503fe48d48cc40bd8bba32ac0658f4500320ce202ec04d0bba015c3bf86550ca61e841f5826d01d608546c483a91cca3b1402e8293037e06e43dd833909663e4203ec6550ca600f43298057009a15dc03e87e50d8e3dac3b78de90d6235d474385dd0e021d2c8638eb91b8a3d5c30784f30016068414b80bd108a0f8479840bda18e15dc3f28eb900ae1e8405e8c9f0abd02f602b82971b8a019402683eb150a2c141b6833b055a09bc27b407d80ae1dfc2bb807d0c5a431c1498049021e21141f087b910722bdc3e5841b083e338406280bd0b5d043e02b807d0f42043c0c84279866a006473b41e998ba0ce4065410f80ae01f486382930bee17e4309877f0f4215dc1f5820b18521d341b6827b0fb6111c1b981a908f62a243fa899680fb015c3bf807d0f96043c4228f6c821f015c03e80490fa21f2c087818100ae1e841d1877f009a0fbc41c81e9196207b625f8ad883d315dc2ee85ab243201ec05686a5037e00340de84c10346138c3d682e90059060602b80490f4201342bb85810bca2ef44d4818106760be421d80650b5607a40d481ed1b82411c63285550d0e1fbc16c41ed8efe0a5c0fd81e3097a20b45e041e9a2b62ef421d82f91352078417d8c47219604246d041e383ea306c13d41c3852e009c72e87bb097a38f40dc81fa830315dc2ee85ab00ca486435284c700320d8a087c0570aee013403e810f0b5601242ee8cb107d61f443e5877f0f4206045498e4f06e20dcc63d8215183609bc61b830b097a0cec66d8e8d13122c540e14181809a15dc08785ab0bba32c41f5807d0fa21f2c32a865303024cac56c418181d615dc02680570ca6195403e810f0b56456c2ee83eb0fa21dfc12887a10bca0604006826d042a0dcc1d48ec5044e06a40dc81e103be408c74686bf021241fc3b4852d0e22338c4588ecd12b5060602685dd067618148ad805700921f343bf85770016111c23d84a30956060457f8e3c821f01f43e8810f1b8a3d5c549410f87d601f43e880570f4201ec0878e511525043e03d807d0b4201941f587d10f9a195432980570f4201342f28049021e0034667826d098e0dcc17980191786077e8ad8e8d02ee14b40e1d38b03d9043e30287cd0aee111c23d915b07d61f443e5810f176602b2087c47b22b6043c0c0d0bb0d8105de7699008821f456c02b804900f616841f587a10ca6013414b80191f1e156425382f3176607da03ec0570ca619043d0804d0aee16a4293835b1d72177401380651eae043c30784f30016111403e822302ee211414c83e11e7105de3bf855f012a1fa41f787df055a049467990470aaa1fbc16d4125852e49ca04ac5a90b96070a03ec5770c1e133475c8065009a015c3bf87a107d62a4c2038a8513fa0ab40ff884522b640244c7898b0e161b92036c7cb1981015e02b81810aee01f409280950b4601b44e492e50c1502560bb812500fa06042bb81e3012a2f340d587810de20d6401e409583c604940bb818100fa077c2bb80950f0207a401e409583c605dc02b812500fa060404a82792452184c33890c684f304940c0807d03be15dc0f4c0ef09d102560c081df009a11a42bb85dd09fa2e5403b802d012a1f4c41f8837109e0f8c204840f007a032c27681d6812b0134234846d03022fe4646803d0bfe02540e887d7107e123441b41e380ae1124026846d02ee04940c0807d08d21e0c0f487d303c60796380870c83c72d3499989ba83bf100c0f14177824a01f4003804d00ae11a42368449030215dc315860b06ce02e41da8b950c4a015407492291ba21cdc3c184b7169a05dc3e98a00824b01f4026805708d211b40c085770ca619542ae803d0f0604943e687d10fc616742d38c8d0c0a018c0ef809706f61b4466541df88da1f8c2ce84690aba334c4c484490cc20f340ef80191f1d05f65de82ef194624f2092c1810ca601f432a803d009a015c2368449024a05f416281ab06f6197c4c481df9e961a340c9827882fb015c224804d08da0604329807d0caa00f4201812502fa1e0c00381df07c226247a581e50e02431c2fb934083cb112423681df0aee179433083cd16e611242368f4b0cc21a3411b818703ca16040c98279052a0a440d485290a0e21e46d0429188d2117c7c181f725fa152a13cc9290e2a249a0f2c94d129e4ce44a441df931a1b8c17c8715131d05f6026805708da04940c0865300fa195401e8783080611a422484fd172a00b42fc85f7190a08349a0865f0fa61f6c380824703a2020404b8bbd02fa0f8413d81a903be1a245af41df8d120bbc49b417d909e26a441c83ab0d120bb449b41258302194c03e8655007a100c0038057009a18ac1108b95024a2ef4236862b089226a43718701102601741b98177096e307a092c07d0356197c3298655007a0fbc16287e90302015c026846d0c562e54650822108060944003845f08921b5c248857702fa33cc19f9143060a06a40408efd0c1e1bb440983730d7e251c4c4868d024a064c5808900824b33cc7a5868d03260ac44808125124d05f6026805708da060403e86530caa00f43c1862b172a32840d5865f0f0a0fbc16287e905c6100c128803f08d2112436b84910aee))) (q (q (ReplayFast.packedGroup 6 0x19400c919918ca05da02ec05b00ae01243d0805d013e017c4228ab9017e1d543be80ef0c26431c01e83e310761f4c3e58e870246040e8ad8bbd2336265c49e8f1b036a06cc3e485711cb619f2077c0570efa040a05fc057108a01345718523218e0a7c55d803c80bf017402d804d00ae01242bb805f0c5a431c05f87e50e960b5474386af0cea090c00680cb0efa155c3dd40cba0d600f205fc05f0c26027c0968056816b015c3d080b480bf027c02b87a10746017402d804d009215dc304860b08ee1f2c3e8805f1dfa02fc065877d007a03bc0a1883b06160c143cd87a7067e06ec0e98f3f0951032e05f857700b6182c02680570092027c30484770f96017c77e87e50fa2034c3d0805d107e0eac1f88479019600f42ab84df0a7a00b4262801b80360a7430140cb8052009c72e84f30aae14f43dd84c503d60a8c0ed8306817f01342bb805b0c16015c024809f0c1211dc3e5805f0fca034c02e87a11cce20fc3aa8bbd0b8e0be41e587b480bf17742d5805f23da050c41d883f0f4a417204fc05d00b6013402b80bf013e21141ec883d10761df43e587d708ee431c165803c817f015c02680490aee1f9446784770d5e37a48638629033a19d4313409f80ba016c02b80490196077c31690c7017e070c0c0877d013e00f20c0c04d00ae012402d81df218e02fc0e180cb0c5201743d081bf0301070e02b87a1009a15dc30381c283030cec8638613009200f42ab81e9053a1eec380824b03ea06a40c041e980361314244800d058e083c0f0d02306e640ac1b483ab2039077e02e805b0aee182430580f103be150401e41df809a015c024805b00ba11dc3e887cb0f9a15dc30580eb01e2282430480cb12ca20fc01e83ab06ca155c26f90830a7a00b4262801b093e4cf20c0c1e10fee39ba065c05d00b6013402b80490aee17740c086290386032c07883ed037e18447ba883b0b321e9426041c396ba03cc02f86108197016c02b804d009201742ee8181218e02fc31686130f42032a0dfc0f107da3dd441f40cb8bba057c01e8557099600640df833900ca028c06541bf82ee2b549c58929062224f20c0c5770c12182c078803d00bf155c763405d80ae1e8402d804d009215dc01d80370efe02a402e86130c5a431c02f8aed030200245028e0723da068405a874b0d5e067c45c41a182be17740f4418180be0174314862d006e00ec02d8057009215dc82f84f3088a06043f289e88303013402b80490efe017401b805b0aee017c82f862d01ea1664576861301521e84823807d016b3a5c17d868e80fb1774717405f80ae017486382930c5a184c02d80a90efe013402487a10aee17941f58965041620fc13d87d30f961f5c0d48e8708c60dcc57b82f30f76017c19d8fe3097a07f4811405f8bba16bc03281df0032131c790817680bb016c02b80a90efe00dc01d804d00921e842bb86090c1611dc3e587e5107e0eac13583ef07d647b42d585dd131e0cec02e81c31f3603d425e80091e9a1eea02ec9a9208e456c05792170fde1c2c18c894880b701f402b86530caa017401e877f009215dc02d862d218e17e42d2829300be21141f087b910722bdc3eb841f0836018c0598ce080bf013402b805d0ca6195401e807d00b6001c0048ff30c2611b4096405b80fa355c026846900ae194c32a805d007a1dfc0249149037e03a4016829300b621141f087bf107212bc3e58f7880b7015c329865500ba00f4026807d229203a43d081bf00b6017c0698d570aee486423684490efe399405a87cb030207b4087418188d200b4149846d1e8a317425c84b30f76456c38080ae816b015c329865500ba00f4026807d08d24524074802d052606fc2368d570efe3de425784b5194e1efa03ec04d00ba01f402b86c70ca6195401e877f0012001c3d080b50c2618b48638ff30e960a4c3dc8845232502d602b804d0d8e1f943bf8009000e15dc0df8eb900f248643a584f30d5e00ac2ac9097034101f602b86530caa017401e877f009a15dc03e862d218e0a4c0c0884507c201243dc883915ee1f2c20f80b519c1060602b86530caa017401e807d000e00247f98613025b1e848d0407d80ae194c32a805d007a1dfc0048577037e01f4422829907c2012441c8c2f0f9613cc096407d8ca6017432a803d037e15dc026843700ae1dfc004800700fa1f2c3e8818107de07b477e860f09e600ac2ac8049199e088c2628125003507b61f781ec8303194c02e8655007a06fc0c0407d8aee013402e843700ae1e8475c9219099a01f43f48b48837f002402b87a1009a03cc7cc82c907d60dac27985590a1e298463d40bd8e96455203ec2f9063e262c4c789470e16198c58a8fc10dca24bc48383450685017632a8653007a013403e845f08da015c3d0877f001a0174309862d218e17e42d28293041203140df80bd108a0f847f4804922b61ee438087f120ed02f673280bd0676411c136c2930d9a06e40cc81f4837f0fac67340c587de06fc13d405d80ae1dfc03e8d57009a11a423687a100ba211414c83e100921efc41c87b9095e1f2c3eb875116b63de202ec07d2292034c026845f001a015c23684490f42017465880c5021e06163f483ef037e0b0c185410f977a171c17d82f91e9632fc5f687ef19d1031602b877f009a11b422486550ca61e841f5826d042a0dcc76281bf0372) (ReplayFast.packedGroup 6 0x23c0488e5b1be217043af856f174d01863c1884111e5013600d89a7009a094432080610efe1b4c4ba80971315027620d842121ee093408b83a6812f15945a28db1126a0aec523404d8036013402e406380c625d204acd07128101fe2968988809b006c3208061134e01344ba8db10aca262c4ac898f090a27045238cc70e261c4415a80798566274a031c5650cd22e8a026c3eb009a2e92030c98d00c2006c02e40619316006c4d3864100be0fac2b28db1168a02045b58669090e12143e481a914260ab412f893480bf006c4ba405d92ea016e2b2936680af15944f0844f161e32a452484d71fea273c2a74053931638244c4404d93de17e4152401b809a015c00d861300a61e8495c82f500ad01362bb801b1392013402980570eee1b7401e404d80a6013402b801b14e61ddc3d08577006e100c0548aed00b6184c31690c718a2057c04e8f8b093a08341498b390fa61f6c33985ff001a20fc1d583a3049e068c02e85dd00ee07446308081061a2ef4176893d15d624b202ec0a100c6019421d405b809a0174236844900ae15dc029860b00363ef43bb8aed009202a42018037007629cc02d87cd0f96167404e935f106e20fc01380e90e021eb413a800d0d4e0a3c0d380190dc5016e2368449006e47b45398577012a16b402d80e9001a0be47aa8b3880bb006c20180370aee014c30591ed1f7a015c3bb8aed015200ec0268a730f42017c2d887cd0f964d7c41f87010756166a029c0570092006c329865500a600f402b8845009a29cc3bb857705320f8466080610f7e1f2c3168f391d7212bc2d6405b98a200b41498ce480a7006c02b89fb00a6431c2fb849c80a7015c026805d08da1124024801b14e61ddc029806100b613f43e687cb107207948fd405b80ae006c3bb804d14e6012402980610f0a1e8402d83a300ba117c236865502c20cec03c800d16721c0417c8661015e2f0414b81b9096607ea030cc51005a0a4c3dc405380ae1e8402d83a3009a017422f86550ca6006c539877700a61f342d3809d00c2058403c8121001a181410b86fe80c3015c00d804d14e6014c3e6809d004e1ddc030805d0fa21e8402d845f08da1954329804900fe2ce43dd935f0df200340d284b303a23294040809703ee26a485d817c80ff015c00d804d14e6014c3e6809d004e1ddc030805d0b4e167441687a100b60e8c23680490aee1c0403f800701d201e460781a50c1e020405880b3012e1bbc0fe89a904f606a40be407f809a117c02b87a10caa194c3bb800d042e4694062807e813b314453740618f5e099c37c40538caa013402b801b00ba117c04a81610f42016c1d18061104a20b423680490eee15dc0298079001a19ec2c3809e80a7013402b801b0caa017422f80950f42016c1d1846d089229cc3bb857718a200b459c8ce5041a4ccc00685ad049e197c3ed8053030e07b434682f8812b2e5427e8d430019018653987af05262ce4016800d09fa058403c405d8caa194c02b801b00ba431c2fb849d0079017632a8653007a017402b87a100b61904024801b0eee15dc02f878500c20eac135898f0f721c0425240618eee20e43e58379012a16c202ec6550ca600f441680570f42016c1d186550c82013400d8a730eee15dc02e805f00c231440168b39041a4ccc12787cd0ce6068c2d88125012b019404a40618caa006c02f816100ae1ddc0268a7300ba209441687a100b60e8c02480610f9a1f443f28079013a07b404fc33b074610ec03281210c0a1bfc714826f0e02078c03fc5551b8101e60748da880c3006c02f805b0c82015c024857706f216c4032921900f213bc00685870129017e02b804d0aee17742d485ab0f9a01ec628933326e101762bb87af0526099c59c88d5005a1be400687cd00f216c202dc6550ca634cc00dc05b009a015c02487a10aee01742368469003602a44228ab900be01843048613218e0a7c55d803d02462b8c3aa810280c321148388bbb0aae2aec3db829f0ea1017e02b8845015215dc1ec883d199201fa00dc04d00ba117c236805b00ae1e842bb805f182e006c838877f0efa182430881d7175e184c01e904701964aa40068061016a1fa463f81bb0615018600c8f448037017c026805d08da015c3d0819100ba017c02b87a1009a117c236805b009215dc304860b177614f406980390076155c04f8efd017e1fa463f9323075640e48d0801b004e397407487bb001a09f415181bb060e0c34367401b8756034c234846d005a03d4030859d0036132205fc04d00b615dc02e860b01a6017c236844900ae1e84087409f809a016c2bb805d0c122eec02b85570c16034c29e805f182e1e8423684490092177460284c90f96006499183ab23aa40e202fc05d00b6015c2bb805f20e21dfc03fc77d00fd017e026805d08d211b422480570f42016c024896500be18b486385a5037e027c0d080bf12ca0cec0268469037e431c309845f08da015c02487a10aee24748b8883f0bfe1f5c077803d0aae00342a4820f09422bfc0f040ef86760034136820903c1027e4b280570f4215dc8ac80a305923a6c28c405f80b62594026805d08da112402b87a1009215dc304860b177614f407880eb0aae456402f8dc5013e02fe1d58ef725e2493204fc5771c5a406410782c700ae013499183690f9609341228ce50b59017e2ee81a10992)) (q (ReplayFast.packedGroup 6 0x13b494786fe80b7016c02b804d018a1e0427688f1146a27cc56286110f9a1f6c0798d00818b02fc1f680c4817f015c05f87d30faa1f5c0658781038a272457b89b921a1032e02d804d00ae3a0c062c049007902fe02d804d00ae3a0c0248f090079016e02d8056817719845a5405b8092013402d878123e600f406880f11d62275c0e5800d141235f437a8d5a80b7012402680bf00b600f43e987cb0faa13b46c181ca80b7013402480bf107e20dc01e84ed146a27cc91386110ffe349a02bc05b0176032c02b801b009a2ae4422894712ea15941ef87e9107e1d544c7898b018a1a4a057caf302e6071a02bc05b00ae0f64024804d131a211441d883d0faa1df40bb803c80af006c4d380bb00b625d41ec878f0aca1794057805682ef03c47508e0709c6184209ac0df06a104b6114894680b7017c02d80cb0fd2006c05d8049009a25941f482c11076213c3be803d01e2110c07883ed06d5043e4c78947126a42e44ac40bb8036013405d8b7d025a043c4c5412d90860f641cb883b0d521f2c3eb8b5b13de2a5a05dc0bb01961fa4026812d14322632096c04d00921fa409691331e2d02ee02680bb01960b8c00d80490bca04d428f8975128e262c65489590aca19a43e482bf057a277c8138855000a22844698b0704020d141a38d25036d04d63c7812d8fd21e24077d133107d02ee00d80cb134e006c3c78049009a25943c4853b0a8a1d5416083e90fd217944ba898b00ae2dac33481a9139a405418580ef067e02dc05d84c90d42130a092c23d043d03be36580ee8197262c065805e821f25d43348df681eb0a14384879481df03d43f0883f0a8203bc30989ef167612c4224868081df1f84504860d1ed603ba081c7950f263a7c7ad40f58faa1f4c3f086cb1b66282430580ef9d6e03ac52e40cb926a19a47ac40bf81e20fb441f87d51d4218bc30540a9836a3c6a04bc87710a6023c79b4061928e24d41d689588093006c030804d009225d404b877f01522bb44c780b58aca251c49a8959056e0eb45788a470cbe16444c540978bca006c02689a700c201244ba80b50f062bb44c7898d04a220542b28947126a37bc85c82b7012e1f24335866d01960c5405f40cb8ebe14942438f370f2e1b0c04781b1051102fe15b8b890782239205ac01b009a01840248975016a1d544c780bf0aca23aa062c6690e0a291c6189101128d02d65768565128e262c8108934813f159403fc94713120aa449a40498036018401d804d08060fac04f877f009220fc3e987cb0faa01fc05a80c50d562eec28b863e818b1d2c39e80eb1d4102d601d8ea70c1203ac5dd89e880ff100c4c5840322b60fac026877f107e1f5c2f2807f131d027e2f2801b00c2100c1f5805f013e1594057c98f131a35344c58ca9015e3ecc523837303fe0ab41b440af931e26346a687f2813f269c02bc0571319025651b819f005901b62e282e70d810186026805f0aca018404f80af00a201b459280b512ba19a404a406d80be02bc0268061013e03140368958818b456c0268565012a2df499640af809a018404f895907d6210c1cb883b0fae02ba02bd15b1312262c57a805680c31dfc0248060817f253400d8692816b00dc01d87830ce61cc462a931926663e949af89f319d5027e02f8565013e02d40268051128e4d9c5c68abe816b017c00d809f134e094402688150bca02d43c18aed014315944a38989014219842e08f13149204d205ac05f0aca4d9c04fc0b5009a0fec05f82730eaa017c00d89a7131a0fac54c8f6b080601344c58565007619a45248aa50cd2409c4e687c9013e0acc15a8921000a2cf472688d90e0e153a05fc22f0fc20fac201803b107e1f4c3ea87d716ba02bc401839b10020e647488e2d21621acc00681730bea066c15540b580be100c00d89a70bca456c05a87551396262c8ad898d00ae262205ac5650806456c1f58251009a2bb441f87d7015e0dcc524830f1269018642080611d6a20dc13587cb0f7239045f240b1a04e2e9a057c37f08c627ba04fc7e10d9636cc48f40618efe210441e4015850e0052026c6550ca600f4030804d013e017c00d89a70c821e0c369806d0806263c4a3898d1b622d1423d84850102061474780b5193e466c490871b0fde18841938d90813f017c02684030036269c1288641126a251c15b80978aca1f243368db119f62d12036c84300da343a030c959003619040268403134e018404b85e5013e017c4a3878f1b6211ec2438485168a02040c280b5030a0fbc3f484030dae094440a898f148a3f04309870111aa003416284bf061606a476a865f0d7e2bc43ba82bd10b223d204fc6d7013e25544be894512660ddc8b7831b056e39146d7834b069a29e40b68d8d1159025e4d38251109e1e1404b809f9b62121c2428959128e2e9c49a409792f6025c4a24061809a027c3f38060813f017c00d89a7015e2564026809f0c8236c41f7801b080602c205ac565007e366c006858f0892237a058cb4501020b8c1288bc9090e0c941ba8e1505b63a946668d9b1f72049c04940af809a100c4a3409f80361904026840304a2027c72b80af125e15945a282b7011e02446df8e5a815f395c00d864104a20134201809f014324d42438485174d027e8e7892d0b82170c04780911cb619b415c8af0812f2554499916f06360adc53c82ed0366) (ReplayFast.packedGroup 6 0x36073800c81c3038400640ed81da003203ac075001901de03b800c80b3016400640f78af6003202ac055001900fe01f800c8013002407b4007800e03da07dc00701f5028e00380a28677159c6fd433993ea0abc6ea8d08812f00ec01b80bf012d0c7e00c89ac8637191c0488b4486333df45514313903237e49294311822e0434111430f9df22692181c9570ace2552114c0e313ad03ce39884bb023a03cc73087010fe603ac1b9822300361c04114814b16ee35e432e422986e61c041b6836b0dde1f745bb860e823b1cc44c740f39cc203ac398870101e6088c1b987f3131d03ce73080eb04523df439a87311bc603cc0068af7023a15fc64440f39bc627cc2768611022603cc01684dd00190bf62b285cf14d50bee40986af05f30dcc32d42478a36107420d8119048e00b217acb2f1b790bce18e81d1184e2c4c04887c30f8a28bc68882f1987e21ea175c315055e0e3462187f285d315e43198bd70e724c44108828909e10b9e40786351ab10b5667a8990859b37945dd8535003227e2165c36f1526087a164d0ed17ae1d1c7b842c59312262c381898c85873ecc4bc42bd807200dc3c6405f925a017c4a242bb8562254204dc09b00190ae63638d74856f1eec20987b6849f146c57b824e85570a6441c42a98cda1f240b786c0854f43640d3854116050a960a580be8547114c14cc547017d0a4e511851703ad0a4619a9128851f19cc6e68aa31a6a0b24233800c851b1f846da42898fb20a1637c85410df909ee37c86ff0a1e13c213ac331150d09b61f28ed884bf0dbc1b4814307ed096678c8f8e84a31bac73f424f86d62d6c089802c845f0abc18942298afa2952111c21b1a45085e2bd8579001a1f3c3ec820988da0eda100c5e303d907d628486f681cb039430741f18f9645120f6c5ab0f9e16ca0f5c6c70edd07a60c680011e6a0b640838d9c83cb2064132881c83c71b2c6f441e18ce61cc471286ab0a2e2aca0efc7910801077630f87110fe1076e3e282b3056a216469d887b0ee61afa0ebc7e10e6219cc22641d381aa081a0e8c1b1063a1afc3e282ef05d604cc33586c3035a1a54045808f1cb6214c14681ce839706342b987c8838b159c52341c3811e324a0dfc56d0c8a33dc2e0842f09b106e639b881281d3190c2b68ae709062e1c32380e883571cec59141a7804e084c85941a3908e31ba074c08f14261b0c36087611aa503463f28d8a808b159c77487f10b1608e4083850510d6009446588ef0346011416780d101d21f22022c003008a116a0d1c5670b16112c068c58b0a0a27d406888528343009c31e419d8aca25d20c8cddd003606020c2c96f08aa265a0c0c56517e905f6727903f06d505de1638b7a829f1c5c7f5412d88fe12044db410f931a2d5c4c840efa0a2263a074ce7b0cde1c8a068ce3905662e1439140cb829202fa062c7e1005a29745f840b588ba00f424480b4815f0cdc00c80af03f502fe32c801b0cb902e60ad8c608047006c01140b58aa61312033c329056a019a054cb33031a1e1c3318ae5162a311c166838f0f9221bc2b98da08143198c5a5409f8fc629da04bc78315d9017e8be890480b711247e740578fd20fa441d40519f7e2f543c9404d82b21eca024c0f11c0d006e02d80570092013402880970f02027c784883700be0f7c427801b0fb2296c0e2401b89da1e0400d83f51392184421a80e918a2426a02fc05700b6014404b898f00be19cc23e81c4813f13b43e987d517f21bfc1fa80070439025e00d805100b6015c024804d012e1fa404f8975131e00f48cd8c9f1792184c3f78fbd1d4a31fc5e7890a813f01340248057013e025e02480a12532006c4d3805700b60144050898f009a01244ba80690aca251c49a803d131a0adc09187c90cd619b405880a90ec2025a058cdef171631b2054c2b70d6a409c46d809710a606d41df808f05e1028602b801b00a2016c4ba898f021e02d43bb898c813f1fa40289133107e3b6c41d405f80b6027c02f408d8ec202a2034c84503e1014602b805100d219cc39881c480d3015c02d80510036269c4ba804d0f020e244a38959009a1e041c488e30fda17944c68989025a19840ca83251ace023438b868704b101860c38a0280a3015c026805b003601240308051014201a43f086730e622264355846b156620ac00d8b7d0fc219cc0288abf030e02e439888990d5611ac55981ab08c20bf422487e91f9e184c6de85fb0d3e00f407281170fba02c40a683030336450205cc94515f22552034c061009244cc03440b1801a15fc05840698036269c02b804d0092018402d80a10eaa017c813856500a21fa440a85e5131200f454a86611e36048c35e8a49035211ec4b980bf001a31fc0b2830b0606020404c830d168a17844858651206a2384007806910a902c60d587fb0171028602680490fd203ba030c057009a016c00d89a700a2018459287e10ce61cc455f86ab177a26a40c3844912ea2cec3098d1f1b79018602b804d0092077402b804d0142012400d89a700b602c440a85e500c224d205fcfbd1722237a058c01b0eaa2514499803d12ee198435e8487016225541f1814e8143016c02b8049009a017c02880a10ce63312050c9350036269c02b804d00b60e2440a85e500c3251c4ac806101420adc18d8ee280b7015c02680bf00b61f4c3ea8831018a))))) (q (q (q (ReplayFast.packedGroup 6 0x1ca425e4109808e326c11b837d0fea141c101840e808f0ac41be82df176e02c464d87f50a0e042409a867f008e05c442f8f651122221c19487c90db60d2c1a8812f008612a406f417185620df416f87f50212326c1168351008636bc09781710c2e037c44680111322361c6d6417185620df416f8c9b045a0d4402180d31b5e04bc02381350fea0424380834d00ca2edc18687ed064e0c5419487c9124201cc32f88831116037c2f2893501de1b243f281710d5a1aac0cd846718fe4adc31d890a808f0ac41be82df0fea042464d8bb70b0a011c20b822d1b5e0d4409785eb01be223c44284ae882f011c2c281090a0e217c44384ae826b0ac41be82df0fea04245db81350b0a011c20b84af865201ca20bc37d0fea326c28380110562220c443888b10be38fc1168daf13320d441e385eb01bd04d61be8bb706520ac43e48c9b0a621b5c1be82df0fea042428380b10022105c4cc8f65045a36bc1a880430cda19ac42d885d1122221c457813509533ba4039441786fa1fd40848c9b0a0e0ac471f8e3910be21cc4488887115e105c103861709610d36058898c82e31f643ea87dd01ce066c259918881630df41588c9b0fea30c46f68507016216040b8861d069a2edc16f885f10e6221c45784ae869b05c41be8011186237b43fa8c9b0a0e187443988af069a17ac44e82b10f922a6c254417180222a6c0b88c9b0e2a0df43fa8ded186212fa25ec6730fca35ca058c4bd0022326c38a8ded06fa30c43fa8171016225fc73184bf897e04048d4834d02d23b5c45544bf99361c541be87f50a0e37b461882b110be21cc25a8891113a22bc3e48197069a013c25f40b182e2326c38a837d0fea141c6f68c310562331c0588873111621d444e834d09620b6c1938197000212fe0b492508963331c1be87f519360ac42c2806b0f92037c09784b082e30df43fa8c9b0a0e37b461882b1176e0b7c194810910be21cc4378887115e105c2c2806b1e221f2209ac3c5078e05c409a44b1958646fc2588170897b0df400887f51936141c6f68c3105623ba430e897f10be21cc4378887115e398c1018bb705be12be194841684070df43fa861d1936141c1588203095d12ee70c8ac2896f261c774897a869b0df4158834d2352097470c44af896a1f22221c673253510c63648f8683a714fc58186b283971b2415086af18ce1f04237846d0ab5035636482a1066207f2008c01b1302074c00d837d0fea072c4c487ed01de326c38082b100220c9c18a8325124224d44ac856d0f92197c0f18967095e2ae2008c37d0fea18743f285811936141c1588a3f05b608dc439886f115e221410187c90cbe12d40b58a0f089211b44b38443082e081c2ed801108620352221cd3d0db612da101c5eb0ae605a48d441d386fa1fd40e58c9b0a0e0ac425c861d03a628fc11b886f097626347b2884512b2291c22182030ae512ee1be84b90fea326c283861d03a628fc11b886f110a21cc45782b105b61fb400d80ef039626243f285810e0230c44c584170ce602947188a0f089211bc233846d08aa259c65781ff06a217ac3e484b51b220044218c4310931074e1be84b90fea187464d850705620c944ac8845131a3754618871d0ada21cc3e488af0cda074a25cc01b1301072e00d81cb130112de06a8350839712dc33f837d0562326c3fa8e3f0a62141c30e877710de072c25c895883970df4158832503962be225cc6d3126a0c5471981cb9ec6072a25bcc9b0e2a263225ac237223612a2259c1ff02f62e5c1a544b1805e037a257c6411c2112a63418e16885b12a456e442b885610b2256cf7d06dd12ae36c80bf0c1112a630981ec894f199c7b944a58322341a250c4a121d60b9a251c7e3101d128640589ed101d0e463f090ec802b21cc43788bb10ce00541c840e593e6047c08d80e509de4ada24fc0770b5d125e005867b08a9123631589c687c31c441f044878492046c0164481a6aa26ea106c77b0df208348af447f930a185c4bc447d9e7600ec58140558c6a2f5c1cc82c1042632cc0448b4106de0a2433d80550b5d11e67be87de88c71124146445b8286001a22ac6f90dfa150427840899c160da2042c089010a26da226c9a10eae2672222c93513223b3c4e2444386ee297c2f58350887721344074437871a37ac72444358fa21f742d4417d9b8a05f220bc0730002287a165c6b10d5e19dc33a874b0e7e0e5400682ca881f187443744078ec22ba2004c0091ef9100e1608ead17350fde2b686470112170a1fac61700890fc631d80cc84c71b0413186bc82570ef409543ef91ce20721f2c07701990f863898b2d148638ec59043cd8c3a31021e5c7b918ce1e321e0c64f1fad0efe1ed92c087770eec0a080068777471c0a08008876f19841dac2af1a410eb63258fec874f19843e48bff1e790a9629f82a4871339244e540e1831a038471c437f8c561f8c96140519a2201421bdc3df0662106a1b3c61f11823f3a0eecfd303ba21ac3b8876d10350d966fa937286c71c641c181951c950d6e1de8bda86b31d941dd881a808b01147734349864e357434691811a7e08e47b14345856a01ac16e40e18f861f1c206409b8136038495b41319ace04c2074c5d301d10d0e3e28a2e867b05142a8433b8bae0cea174c0ed1e1509b637982e881ef0b0413640d18af20342073c57901ed) (q (ReplayFast.packedGroup 6 0x6840c0898a83431f8c013802b03721cdc1b9823f21e2125c5e480e71bb216b422f8076830326042b689a70fc6009c01585cb0cc606044c689e108921f242d482af17921f643ea80e7126a43c41078b408303269c3f1802b0e862c8c4e3899119de43c455489468273260408c89a70fc6009c392839d131a06e44c5813910863cbc4c841398946269a08cc9a71942046419b8335126a04e431589810ada26ac15b80bb1311057e4c88cef155d04e64ac8613052904663098ca1135600644d385cb023204e45eb802d131e11a428984cb0d961b344c4813d96d2263209cc1390b9626ac4d38ca102320a6c09e815f0d96008c4c48981034215b40c080bb126906061ce8981131a0a6c0c08f4f13210606421837a82bf006412c803b07ca02ba09ec139135632843668c91131200642168187045a06a44d3866118122624790807c8273172c4d589a71942046400c8959064a39cc03285a50672092c067815f027a04e40c0842d047a09241b68bc91a72251a0c0c0390056263458b855d0d96008c26189891302068423d86610ada2a243e481a9151a2a3c1568bc91afe32a40c08990849732844d580190b96269c08c8e730b4a0ce4015806512b2184c040824b085a263458b86cb004626244c083bb034219842b687c9091a0ab45e4824511860dba246c32503e606a45f78b090cc2341c4c88935128e43c4542442d8d9a0a740fe424b864a269c0c3823d0496092456e898f091a0eec16e82ad06de2f2219cc9590c26269c5eb829595ba263a08cc07b0232318209cc1390282033a135c7e50671090e1c382e11c9201943468449085900561958ca1014a26ac24880651386064c5a8836305ba0b843e28385002a1c5c6b5419b866a0334739819b0c7506f600c833507ca00f40de81fb04860a54135802d1ce611a4265851302e216a43e580ac863f026418f43e580320cd425d802d205a117c12181bb0c760f92121c1f9048607ea25dc4690aa6132a259c33518c112c63b189b4895f23dc75944418cea19dc3ec874b0d324c0400685b115ee0daa190c32113690a9641c82a50ded10fe29f80be882f00ec01b80be8013006c1788f9306d20cf4004406d8f8e01b209dc13b06090c06320860d19dd0ba623684c7099614dc220843f0edd0af643988ed0e4d0ade365863514ba105a0d0c02b0341097e1f48fcb150908960f685af17ae089407342558ce62204359422b8d8e36520c1c1830eba3efc40c4183966e060c5288137136a1d7460c8fb30fe61fc4085822b09f221b20c1c75d0f2a095458f414980760cc41df8aa081cb085c8124049831e0e34719402981e2006c7be8029009229644dd86130c56393c10983d7255e097a024c0291efa15dc0a581491852039436c40298aee3df401c8049029630a436c8c53005200e427987e318f6006c284850f0c82008c15e82b71d2900a62bb8f7d007201240a58c290db213cc01480f106e20ba40c1817b0fbe006c2bb80f1229216a42d881490296404c06183010fd50396078836b1c9e139c4eb80e500590d0e72f831905d10c76389871110d50bc642183d9040509f63e2831d03a20d0c17841798c662f5c5298d36828709f487b841a821305e40ba8109092d03ee0a180fa85e7174c24182f2895324d44e2894688bb159c67c4435930e185c4bd44179b2a067c5eb41e18fc2078219cc6770cea127a0c0c3ed06d2084c1b580e3005a13d460680ed0cf210941a8814118a6006c39b86f70d521d543bb88230302184c5eb87fb12ea30343ef8563134e162c20b834d126a26344c080e90d6a3b2c19c4417934e28442c6418187da3034076867901c61cdc37b87551b7a204c4e387cf0302111c23d840fa5ae1af20c0c4f5084a006c224845d134e06044c48beb0b1e3d7c7a58f1b0cc21a3411b816713b90d4610d821301da038c272802c84bf00dc01c808904bd0d361858305066a3b521a5c6cd1f0d005e6ef801685bf0e5c0d1424f842e364a116c2a1066e40ba101c3970fae1f2c54b81f7849e20320e5c00d0059066e14d81bb269905c663f845f086904d616090e6825f117c2d441098a1a1bf2080c00112a103ce33980f3004637a206fc0df0c3a186c43940df8fea1fc41c5871f10e5013e29a8b02801f11240f6400180222644792837d001e1fd40e4800110f2011e19289588003326c1be87f50a0e011c11b82b110be12d44488000801f04d4023818701620df41588c9b0fea1c0411b8507069a013c30e810110f2398c8d4830d124205a41508981004607f4579800f12ce26ac0b88989032e1abc44e844911a23baa027cc9b06fa1fd42838047046e0ac442f88911e4a072425a80018f920424027800102d20d2c1a883c701bd013e0238c9b046e0df43fa850710e622bc437889b10be22441588197162a081c02780df005e04bc25d4171846e2c5434182070f9222bc2b8856f10b904d602380b106fa0ac409a89111cc6326c3fa810906523a9461e82370a0e368209acf25039204d40848980826b3c94150837d0fea184c64d8701008e061c01181710d5e112410189750fca04d40e58d9508ce11bc356801d0cee07dc0fe80d5229210440e3935504de49da0b8c5e506fa326c023819b13121a1c0b882038bb2242a0b8c1711211066e2c085e5121605c664d837d0fea141c023823705620ca461e8da0826b) (ReplayFast.packedGroup 6 0x263a039c0a90c2600a465089a71356172c03982ad0f8a2f240568989032602f43f18635015e039c604849e817b00a44c481930f1e0c9c65080a5135612444c787f50fe20e3c1c683870e3e02e6439886d116e21940e640af8c662f5c31590f101f205da056c46d22aa1f641354073815200a44d589a70b9602bc039898b015a263c920898908da1f9455b9154815b1f8c31589810ada02e42d787d922aa02b205cc46d015b346c4c44073815232844d385cb00e61f8c3198bd70c561d04056898112b2039c2b6849f1d5e26041538455128e08fc5558b27132101ce05480291942173c4d389ab0b96263c05c80e700e62624236826b03d501ce01f878f014a12440c9832705ba0b64083838d070e01cc44388b510d2073205cc3270cf645544c4819305b2321c1b98947044630347bf81130bfe116a057c0291942269c4d5806500f601dc0578b9f131102b63198bd70c56084424b40a99942269c05480ad00ed02be33b80bc815b32844d3807b00ca00a44d585cb015a24d415780af173e02f44c440af864e197c3e687d90cee2d844c440ad8052269c4d585cb017202b43e687d90cee02ba05cc7cb0faa364c057c5a9208a2622056c029064e26ac65085cb134e05c403d8065015e006c4c0856d015a2f244a387c9148e0b6c1be866113160dcc4c78dc3037102b64d585cb134e05c40578029064e328403283e9203e02b44c78c1506e60b843f981930e0245544c440af805226ac65081c9134e01ec4c880db128e02bc1d580ad03522c7c4c58c51165234648aa87550b6a103a057ca431036262c3aa8b288153269c4d585cb03da11b44c486610052269c4d585cb03da11b44c48193181100a665089a71356172c4908119049e00a405780a908d200b403d80b312b202e43f1898f0a62270205cc0c90b96269c4908119135602a4057824f1312262c22480b90cc61a2438085311646263a064c5cb1356269c6508921023202bc0548469005200b412789891316112403d80b312b202e4366818108be198c064815f12690326366824f1312006419a80cd0c7606ec40f81f8817327844c640a98b9626ac4d389210232093c4c480af1316198c0148ca1003207b403d802d0192263405489591fb6263c3f1828b0b5226042b187d501ce3cbc3e48991055e2f2449a8335144d02a62e589ab134e248408c824f131202bc4c585cf017202a44c740c98d9a156426540b9805232844d389210232172c0f6807b005a02bc4c589ab00321f8c2d485630e82263405c851524c632b205cc9a70b9626ac4908119049e2624057898b0cc6271c1cb8ba2815f00a42e589ab134e248408c824f1312328400c80af131e1f8c33080b903da16a403d8563005a1cdc0648ba2821b33bc08740c98af2039c10d8f7f051214242478cac8173172c4d589a71242046412789890cc202bc4c787e3005232842248469005a01ec2d685631a0e251c878873281670cdc05c40af8052172c4d589a71242046465080b303da01ec01680af049e262400c80c90aa6138428e8cad0e02151451a8c9e8193002c00c848f00fa32b43669049193226347bf8715193d02be0f6807b005a093c4c480e7034a01dc33c84e5088e11ec24484ab130215b41a980651312032400c80af03f103261868337066a25647ef8934816700a42e589ab134e248408c8ca10b9e11a422f802d00f6066406480e701661f442d640c9803204340a380c8821b1fb40868147862204e2086c4b318c2456405183370242051c11483a2816701ec07e824f1312006405280e7034a00fc2d687cb0cc2066c49a82af021a471c0598c6102420cdc1b989590f9215bc65c40b38032056c059895903f2270c366898c821b032408692b683370cd431d8306833332844d38029135611a4016807b08be172c4908119049e262400c819901ce16b43e6819b066a0fc20cdc1c703ce00ec20b8277090209ea0ccc1a9037624d4157831505de16dc54441398002251a014c9210272263c2e589ab134e04642e78029049e2624027c0a9131500a601489810ada04e44c785cb1356269c08c824f1312013c057c6cd131a1c541d3404f805200ac65089ab0032269c2e580af212a01f402784c8815f04e42e589ab134e04641278ca1003202bc07381a1033502be01489810ada00ac2e589ab134e0464127898919420064057845f0cf22c5c39790d90cc22e8a057c5cb1356328400c89a7023204e40cc819b00ee02ba0cdc02700564c446288e55162d02be2e589ab134e328408c8139033200a40138019033607b42d687cd11f624d465080190b96395414e849d0eee02bc0af89588333093c00c902d08be068403b85ad0f9a23ec3bc81988343009c33d931111f631440ccc7810d4500a60158119194226ac00c89a70b9615dc01181810052150c63a40298b9626ac4d38ca1023200ac01181810272006c4c88577131e093c25584ef0d460a7439781a100ee06642b48b3915e600a41d141a18e5e0a740118577004e00640cd85ad126a1f3410680af1a1625620c0c577049e060425584f3177610f403e4181803240b42a182cd0c1104e62e589ab134e04641278ca1003204e42bb80230516374422f807703020b3425585430c11060600d87e3004e00ac39b867b1ad2202c1bf876b0f4a3e3a09cc13912b20c942e589ab134e046412789891942))) (q (ReplayFast.packedGroup 6 0xeee33a87cf08721aca10acd4f043e009c1dd40b787d20b0400d8435042a02da21ad15d059902de0ff80b68587006c161847f26290b0e00d898120a6185c21a8705058502de16083e90036103c80a898f088e259402b80b705d31d54040801b13022e044c582e90bce4e1a174c7f515ae0dcc4c68a850efa050401e40b78b9632844d389ab066602dc174879f109d111e04084338c82006c4c0800f170110b620b8964859b0da4166837088571fa416083e9061606a44ce875514c50d3604c834c81db3df407641ed8eaa1fa40f644298fd23c72154c5dd05d1081615481ea824b05d409240b981720812050c56d0141109e37b89af09ca32740164419823e0ea2207c17b01663052055c64901550fce26a84d113a504be5eb812e87e3061c14643eb8fc612821f2c3251d150f8e3f1843287a31d6c6a443a38e5219cc37c91550dee41e468b438f8cf63ff21c6ce5b056a11d2084c661064a432c0848195056a205c3468855084e2a321c5c7c30d090dfe20b8aec86fb0fa43f488411e2e068441c41a5908206921a9c7e309421ffc54e821317ad0cbe41c8a2313ed066e3bb88410e560cbc0cd883921e20e6c3e987cb1446336219cc2371aca21ac15e8661031a0ce21a8cc930f910ce66a387c8865f1ddc4208b2703364c1a0dec777108220e441e87bd0fa646b40de855a82cf12d40b3431f856a2162178c847072e0f641788f1710720a646298ced0f3a390a128c39710860f641788b5510720a640a2825080131d043f183970442210c1ec8a97101a2f5c31986350482002212ac8430fc21cc45258a53144611ac12a41798fc2210c0bc83118fc2210c89e42fb84c22ab217cc6f720f21eea176c5dd025d0b4e1e48a8285a3184c2d480ee815f18d405742cd8222001a155c0ef15b908e60998238854f351c14ec7c9056a39ac168858e85171d7453484831396302c36141ed9df63c6a097c0e7025e07b2083c6cb020d0a267798f8c81130b0404480b381660dc213dce7508a907d65d8866906ba2eac5218b2d026e2ab20e5c21904260d4401e84e1163a072a0c1c705030506f628a81f4822b19841ae836480531774014827b022a00640de83e50af2123c71541158bba1b3408a427b82b20c7a135c68b05a61fca12cc0b306d1093e3f48f170b7a44d20d0c3e90fd20b043be8299019605140d0424b9306006c4cc424381220bb411cc137168908a6535887706ce21aa112c33700ea031a106cbad12f908263208cef218e11da0fcc7e50cee08220f6c0e70b5216b423492fc806b00d41e841a5834a2b4a0f5c6611512098c7c640ad8bba02b20e6c7e905562ae20e3d1ad0b790696875901e83370fb41f5803d0efa1cac0e38a19033614fc3e681a50df5071e39587d30f961be40d2c357101906865ce8fcd0615066e3958777054a20da0ccc7f10fea3f4c11c85051ec906063c8840702530ff4094840082cf3f4435f886f02ce3b5a0bbc3e300d105c61c591e082bf054c2004147865e357a08cc7e50b62019417d411587ca09e401e4113866e31aa087c7c317ee162c2c6842b08a219b4054410d88321ebc20e41099f5a3b7c51c40ff82fa16b407f85ae820f067c6ca40ff8a2e18f40898a0a81f3312c83982aa8087010c07f80dc81e704540b140ed81da0daa068c4570c2a2cea055c3ad03ca26d200bc017015503360b981c081930fa455340b9913e26d2059c111077502a603589d4814b41e437d404d87c60132039c3f312cd008e194890a802b08843a0898d132201cc5ab82210e8233bc4c48023002901ce7d8896680ab1d74254402980f602ca00ac2210fc619cc3988abf0d5611bc2338a5306fe11546de823d17ad003e2e589ab134e328401481c9064e01cc4c6800f131211b400a80550fca089202acd9913021f94236806500f629747a7899100aa1f642ca86b305f2271a02ac7e508da364c1358bd70d6609240c388f705ba0abc5e48e47126900564d389ab001e26242368073131a00a40e483271942172c4c78001128e005405282af126a02a430980550fea2b5c47b83731316391c079810c815301ec03287e508da03446c980770fb21f542bb80a90e021acc0c388f705c20dcc5a040a993821fcc4ac837306660f4c60a8134814b11b400a807b00ca1f9416e818700aa364c3ec85630d66398469740558fca184c2ca87f104d630ca00ac7e503da16bc30987d90aee039c3f88ad70e02262c08486b2801f01cc4c68029134e172c0c9801500aa263c38a8b69173e1a443098065001d01560148015134e172c5cf80651ba2375c4c0401580e6263401489a7032626ac24885cf0b961f143e38bc90d161a3438087150e2e11244c780c905161f8c2148981002a33bc520918a802b269c039898d0052072433f805303261f143458715131e1f8c5e485cb0d1a11241458701055e24d411087e912b2015400a81ec80e7173c4d58491005201cc21285cb134e328405480ad131215e422f80a50fc616bc03280b881931f1415982b50d1a00145b840b983262e7c3e282b3056a35ac34688530a0a231422c40a58052172c4d589a7194202a4056898903261e3c19380a50922263c1218e3f1d82313405c40a9934e01cc2bc89ab08be32842e58701015201ec64e81ed0fc63bba054c70100521d2c62889891ada262a039c9a7015201cc56880bd96f2) (q (ReplayFast.packedGroup 6 0x72402d803712160cb402c85f31b1a45b4390807880b3006c4c0890b07ee072432186410bd20164781405b8036260432186610ada05144b38647090601b410240378d9a01f2008c01b1302007c01d80450eee1e3c007805b0c86263c00d89810ada205436b861d0c3626240088e3f0cc238e41c7886f10d600fc42c887d006d016e01d82950071016600d89810ada0b8c3f48965107e251c1d58377094e0afc1a783fd03d6094c72d4037890a00dc813402f90b2062c0d6802f0ee900460088946808b1c0401c83fb22da263c01dc7770336210439580451fca2c9c02c839d0076294a02cc841008a3f94395819b0eee006c08f83a1048a08fc0e390b30cf22b2c86440458e5621043bb87cd0f960a9450b403b865e143484d4039803e1ddc00d89811312256436983b7126900de1318774803f1e3c00f819b007600dc3f2801b01de003c4c0820d008a263a01bc01f0076066c04482190eee1ca41c7800f0ce61bdc00d89810f1e00dc1f6803d09d614d468b882708f2039c077898f008a25d201bc01f01121ddc394838f0ce61bdc0e5803706f21acc3648188806f007c01d8039033602243bb8729071e19cc37b81cb0036337c581850b1efa09ec29f911506d601d43ea8373256e0204956801f007600e40cd801b130203bc01b856d170e259a01dc0890eee1ca41c786730dee072c00d83d9108a10c403481f10312074a01cc01f0336003c33f801b102a1b5c3c78039032203bc4c7897512b206642c5403980721f5c3ea87cb0eee1ca400f86730336006c8aa83a30bc6209c07f40398eee1ca400f838f0ce631f40cd80390076455407385e3084e0c6201dc7770ce61ca437b801f033600e4044838f0396086400d8637007620fc1f6835706c200f40b08aa309d6138402c812104f500ee00f819b003603bc40a81910ce61ddc39486f7099a00ec4c040398fca00e201dc6410bd900e600d80ef130208344c78ed112b1007e00d801f0fca1f8407792b8803f007c0598777007201a436983ab12162ed449a40398ce61ddc39486f70036022401d8f3b0d662c0c01c805b0d8e49f42858cdf0d92007c05981ff130216f40b088e90fd231fc41f82ff0756039c2cb8593131e084407d802d0296048452283730bd20d3c4a3403b8ce61ddc39486f70036022402d86c720f2007c2f180b3007609c41338a61160620fc0de87d5131e0b44522405b8e5219cc051401f8ce61ddc39486f70112006c00f86c700b6028e356847d06f1016e00f80370d8e02cc04487290eee006c3e587e1107e20dc0778cb5108a3cec106805b0d5d007e33987770e521bdc0449079003e1eec1338f3b0d5e1ab43f2927c803f19cc3bb87290dee41e405980890d92007c05b8069108a1b4c53081771c3a46cc41b87bd1e7608743e5840b0d66028c067927d0b3e031a05bc7770ce61ca437b90790112345c42080b70297003c0a2c01b130215b45738966816f07fc00d8981131e29142f491a9128d02ce33987770e521bdc26680890036190429f8417017e2c0c79d814b051a1acc0f887e50036260407789470bda159c1818a5f12f902263948442806f1ca4056402b816600ac1f482c10fd2006c01b91f701120684207843503fe02dc4ce835520ee2b3420a87550dc102de160801b07d202cc04481a1081e00ac01b91f7028a2d0c05b918e828b00ac00d82c107d202cc04481a1086a07fc207803723ee1fa420a8145202a0cd43f482c117f6097a0a2c75503b102de5a180528113006c04480b2806f02cc01583e90582006c4c78037034210d40ff80b70efa00f404c8ca105d102de05980810866259201bc037108a0512059c7e905820fa418581a90056006c05981ed00561fa416083e9061606a40e08275016e10543aa842b243a3c6c8ff41ed8fd20b041f4842d0615022601d83e90872022201bc03700760fa4160801b08522e6c139808883b3456c37089251ad6264a0d0cd4f042a096205bc2c107d200ac3f4830504ea0c2c0dd81ed03b23ea405b8b9d03420ea405f41ed9cba312475f40b78fd209d416083e90056259405b81458a6245b205bc1ed132d02ce0bd82cd06e205144b28755271d00ae1f482c10fd202cc18580b7182a391c13781c101660b041f487e9061602dc60a8e4704de312410f802b004e08ec19e8343024a07fc0d4898f1f5209d435784150eaa0b0c2368c9486870b041f487e9061607047d480950fb219d41a1803d0efa25941d4c5390f750cf605b8e4705820fa43f480b3061609bc0928c1518920c143f281c11f520cd43578449232d02de16083e90fd202cc18580b702f609bc1af8d4e816f0ea405b82c107d20dc43f480b3060a0c2c19e8ebd04ea1044885844708050ea605b82c107d20dc408883730fd202cc18581a9131e114413a83a9082a1d5422a81071929115600d87f5096e30c423f4451816e0b041f483710fd202cc1858447067a3e2405f8964888f0fa4160801b007200ec16681c0816f0b041f4837102220dcc059898f0e96111c3f482c107d20c2c05b81c1085b09dc21640b78fd20b041f483710616006c33b8173059a051478386ad0fca02da223c1110e961fa41b982c107d20c14185801b066a09d40dd83a9016e039c3f281070bc603fa05bc01b222502ce1f482c1003602dc0598368816f006c16083e9016e085421cc2730859) (ReplayFast.packedGroup 6 0x2f441bb83a1177e08fc12483470b6216a403282630bc6058406080c300ee19ec4f5879f03fa036c831804705c100de079818b04be178c03c87e3047616c46f28df3006d08ee023818b04be167c03d8a7d0316251c15883e2829b062c5eb839918be299c3aa83ab06a503ce4c880f303162f5c1cc861318be299c40b83ab029a0b041b580d31ba505365338c5f102e2564557893481e701e43f183550e56204c878839b03a607644c881d314ce317c1d58755154e05347be80f30b5a16c42f18de50a223d4410c835f09164adc2a4823a81e72a9c03b80f2829b19e427286f681e7178c0798dc51f6e387c2d4814d1bca14447a8821908e5074e0a281d304830c6407890da8237178c6e283610b51027e07583611ea501e64c8824100f20e4c0c54079848221343f1809f00f2202c39b811b022216c46f2830106262642120c84d13220cb41f5824d03162f5c57b834314ce090416089da849b21341f58991069e21341f590cf04990e4e322831286ff299c9408c3886ef046c08885b11bca074a1b8c9c7073643c43f18dc50b3e387c07b8dcb09c200f41f3814c868f37947cb86fc81471f8c05185ad01ce191468c40a39b8a0d1c08d83992026028a1a3ca3d0446009c051424d8fc6048412640a19332267c050893e817302e451941ef83de264215fc2bf068e28b426a84d3136d097e3f1812104be16b21b1c98b12b2248477a898c86c3074c6ab81cc86af1f8c1ab843a862f0c5c533435794fa271a12fc7e30242098c12f85a886ab0b540394351928e3b3c5c7434f9b02317a1a1c64519150aee15d8d20867b04dc7ea415186e643c41fe83ff09ea05447ad432f8cb61aca196c7e3101643ac406424d9016203c126803717c60732195c177006d0c960a286fc863303ac18a8b2903950c560b086790ded0c0e17f828505d10bfe3ed867903960dba174c21321b239b40cd8f92836b08643c186f8825b1ad435f86bd036a04b2173cc631032308440d415785360e4c109815685a31d9425842cd862a24d20adc15b0ded0b2637b8c7d02b705140164113854229f44238112821b1d2c0ad83950219044e1cf8112858f36f401b814514a50b0e0a2803684bb0e7c062418381d6074a05ec0b10fca02f406d898b04ba26444c781831319097638089911b02251c8c58c5f031502f605883fb08da1f944c5825d01790a96193892084bb1d9c15240bd81b626443348b2d235e3ecc36f82c3026e097429582270d7e2ab40d980b881630b2405882b701ca02f43f2846d0d961ac40c38e8700ca085c16e82ad055e24d416382cb8fd23cb2164c2a9004502f605882b701ca0aa40fc87e50fa61f6c33a9301244629747128813017a0c345b98047080a0c1205ec7e501620adc0fc80e50cea4c0452e881306e61b2c23686af030e019417040b18552085c05880bd01ca37144c88d812626190462f81cc817b02c423687e5017a041c163c9910587082498940b1897215b416482a905860b2c49a802b01620b1c52340b1933602c44a542cb855e291c487808b0baa0d42164c2a905860ca45b9890f122200ac3828c9b16350aa6365801905510b1e158894d0e0a327a161c4b9133a15b452382ab855e0ac449e802b129d0a961fc89a2852f39b41b542958d920a5c3dc427d82820c2a13dc36b0fba0732112c461018a056c1124279872220340c490f084ef19d462b42738cee2f1205cc25d017109c63f2867508ce1aaa0ffc4f503fe13ea0bac273039901160d08270800f1fa425c87e507d209dc79680e721ea01140b9817510260c2c1b8839b0132001a13bc7e90cea19dc31d830506160cd40e0827706fd07fe0ff90f106d109ce09087e51b8a403209ac3d306d204d41ea841b182a3c12138c189005909be4238e4305422b1c1e5426d908e316a133c80d101606245294263806e4bdc0e9425f9aae2eec95181cc84b3177453d42559a9e105c0e642538ae621ba128c7c90ada12e2127c6691de24532123c6690ed2293a122c6ab0d661b2c47b423ba0ea00f210ac25104a907de1568bbd072e07da048c09104f908463ca85010f2d083632783ee83d30acc0f440f98fca03e2077c7e901dd08160138e8883e3179431c40078bca001a0f6c5e509e107662f2865683a7183c4c041cd8c1626020e5d22f1301071e9aa8980837b18a44c041ab8c5a26020d0c6311301066e2ff898081d703ac4c040f181e226020ccc5fd1301062e3158980831318bc4c0417789da26020b0c4ef130105162738980825f27cc4c041218aee260207fc379059503ee1ef81cc81f31f6c22040ef8582097a06fc32506c5031e3f085fa816f1f2c07c40958d92025204dcc7f013502ce3f08898815f0f6c83740a38fc604ba044c845157101f657b824680f31f8c17340758fc20b22036c6cb192101a6366827880b71fa4513401f96fa007a02cc7e11705015e10d81ca808b0b1c057403b8fc206aa01cc26d01cd00de3048980805f18444c0401f9082015c127401b815a11b42ee87e5042e32743a54011807600e4008801b0556263a008c03b0072007c00d8981102a1b5c3c78011084a003c14a856d131e187430d89890cc21f24321803712420cac6d580df10de23e415a802e806f1ddc00f803b00720114008800f07f6109433c8cdf0dee133414a801b087a263c4c489810ada19843e4861b0c3a)))) (q (q (ReplayFast.packedGroup 6 0x12b208cc959132203340ad816f036a01e4084816f019a056c0da8947103a2e3c0238118836b1cac12081b5038706240a281d31efe04ba0dac0f7058243c4111836b06de04bc1f38213007a00b40bb81a1030506960a881cd02ff0684016416f800e25d44c48ecb126905ae0d081891ce9010e2b3804282c70b5462f415b931619a44c8810912b22cb45218fc5026e2bc4159838d1641010e2c680431c4105460c482c2829f1cc43f0880b1496047c33986f90dee08fc18440cd92b21fb40038991029e1b5c0238975131a3544066414f92b226446c08b8f000e262c4ba898d16d60d4455880f510362cdc1ac8b670cd224d41d583bd0a5e38d402382c110f6227c0ff825b1c761b9c6b2842f014505363f0839104f2068452e4109800e25d2001c87b136a38e41f2810903d6000c051414b8326159c3318d1b05660ad43c3868d026239aa0a0c7670c8a1f242538821078a0f1c15f41318ace186474c41278e0229f4345868901fa136a05dc567017504661ba813080c325440308abe81e70abc2e78f591baa19b40e1885881df140c7b740c18422030206cc56510360f047ac82fa81a714142838b3a819b173c81389d10aca0bf41ac89b510f6028c3e48d650cda040c42a834513ea141c19c40c782de06da061c7c9070228ea060ce010f2d02e639b815a815b03ac111408d97b21f22042c647024e2d1203ad0270145016e52e880101d609ea028c9b500d62152005cb3718ee1d647df81370171001e4ac800b000e0144236805b051a061c57c894680a3016c0288011000e12e40238bc9128e259c4c6837505b6012c01b8dd5001e15b469080e9170e190c3368041010a024a02dc00700a212e401ccbc91a56262a003c051008e002c01c8007034a1cc433981e308da1f8c1468187048a01d402d882313ca20ac0da80cd011a263449090bb1cf10236160915d0615001e0058051034a00e4058898d1952262c490866916a624d4160836313be1c040d49015000e0cfa02dc6730e620e3c0d380e717ae02b201cc051008e002c3f1896700b61cc404680e7007243d41c78813030e1d541b98388811b19cc03a81a50fc602b45eb808d034e1b54411828e815b19cc39887e310260dcc878846f0b620194197408d8ce61cc425c87e317ae18cc10982050b920a1423381ec80b701440d2938280a3256402d8051062e2642028c05b0016014439d818b138e2f44090804713222f244a3807907c63c9440d846723fa2aa46b880c70c8204440e6405b8016014439d804700ea016c046846d22aa1b1c056822b0fa61f643ed86750cee04645eb82b7100608f419f84af06de0eac78091c714ce0c1c48a40a385660c7a046c05b132201ee4b38073801e31c202dc00b00a21cec02387e303160484079881306e643c423785b100ca0b8419781870cea19dc1158077023501460058991109a14cc03a8350809703641d84037875e383a005c00b131100160b58851000a215414388ef080e1e5410887268017002c01b84b9018600dc25c800b008e012c17180510dae00445e48947131a0f941ba8b5115f219846ea8aef1a0e06342ba857310aa22ac4508207036e03642038f1a80a70ac41284051a2b612e45e48d208097002c5de80371bae12e2005c051009601cc07387dd0faa00dc00580531311002e10d800b034a0fa40648e4713ae27943c090f113da050424784691efe0c2c182904903760cfc3688d1c80a701cc2b1800f00a6171449a866113e1014e03980e7006e06944c6895902ca24d47668661011a0e32028c073006e06942b180e7001e011c1a084b9102a25644c4898d13160b14029805b1a3601441e8890b055e0fdc49a803503760544077405b9316014c68d82af126a0cd402d4073806e01cc025800f034a12e43f18989131a15b45c085c11c7202043308643090a348415682af126a1fa41f482cb061606a40bf8b6b1e3601ec627876105da02144854073808e00dc0d28959131a190425c89890c8e15b471c86611a420abc15a893512ca1d548138a8d10a60e345778465070a053a025c0370296190401b84b91312259c2b680730eaa120c5c3866112ca27c449a4037932200dc05181211b8e039c3ee87d5001e012c06d881d19762e041d581bb1e51028e01b80c10145030e67f8940814700dc0c580a300f22072051c64112b2251c0e683b318e500de4c880371b8e0d04025c12101ce05942b1800f14d6079440e8819078230e45c089b5000621540258dfc806f00dc4c8407b87d6184c5eb88030bde084c069836e806f030c01b87e3001e07645338c5f03de07f41f5814d109a01ec051872b102643c41cd84690ab2058c1b885b083fb09942b68c39067a1adc8cf8e390719000e001842f19ed07be0078a6718be099440b92750ada30e419e8e390cc20e32061c03701e6030c8d182c114da07ba03dc7e30bba09642d690f100f60d5a0f7c0f303161f8c0f790f1073611a412c85b11b8a404c12a41ef83160d5c075836a81e7062c3f183eb109a1cac40981d321e1030e0c587e30c8207340758357073243c42348208806f00dc0618991024226ac1bf40c3806e26ac6e3856301862b9c4b840c3806e039c6e381211356346462f856315ce0b5a01bc03713210306533807983de256201bc0f3062e01e401b899080f3062c07980790fc63f9439589c706e6) (q (ReplayFast.packedGroup 6 0x2c00a805f000e031405e805c818b002c2b040ad80be002c00a80ad000502f6365800306620e5c1e988d70582023c60181490f46304c10f80c50376038c6008f32815b360417183fb131625d459b8c770ace19a43248a630c96341c17d400b802a017c0038f4f00164afc005867300060cc405686cb157e067c02280cc815b1cc400187e104ce19cc00e80ad1b7a01140d081890b92067c93e847107761bdc9b785210a8e404401740ad8006294c1ce8413064a05146bd888103e501ae4858ae112e9017e4c6805f002a1fb4069405f802a02b406d800700061cc4035805f008a06244a3806f8ce60ba40bb820480bf1f846de808506e6017a035c0070e62005405680db0fc217444858975128e01bc2b38b2f231500560038003002a02f400a80070fc2178c03581210316046c2d64015800e1f8400187310ce6005423682450df21d5465b8c5f0242062c16340ad8fda02b406880d280b71ffc02d40d3801e24d44858ecf232e25d462f806f22fa08bc7518e9d046a03ba068c0ad000e02c60588d8126b5033612e8dbc818f19cc398800303c6005205cc00307f61c0452e879501fa095c11888568167102430040ad926a0abc00387310fc2000c6318bdd00aa35440ab802723161ad47118dd50c262f5c43d85d112ea27d442c4007800e2632047c00307a63aa2003c08f000e26244c58ecf058a02b44a38bc9166a346c0c6856f0ae221545348dad103502b600183d305823ed4754408f9312001c02189470cc22a3c2dc8b5680873d3c005c003072e0f4c46b82c1181a313c754821900ae03c407581cb025e00f439b802d0cf21bdc2a38150800f0b34021898d1312001c1a0898b1d9e0b143c38a33165605a4005408d8eba0742003c989000e24d2013c003072e009a003cc63055e2f740078a69136a001c0468ecb12e902363f1818b010900ee02a898c804f023401d80850f9a1f3c3e88c2500c2314c14c8027034e02e2030c32b039a03c401e4027810a1f443e78003072e009c0758183034a05dc030403b811a02143e887cf00061fe439b8ac70076060c0bb803c810b000c1cb8085037202b4097408d80060e5c0d081890e6e00b4109829b0ad20c0a042c003072e204c0dc818302c205dc3778f7d1cda3aa2021cbbd131a262449a8043128d01c66a88c5e80d73b3c62f4059888a251a021cec316fe271467e82d1011e16ec046403b80060e5c1eb881106d6038c39b40078ada1f245ec808f1e3d000e0018007134d001602189f51a09000e00184b9000e0014008803b00b224bc4aa895d055e071202cc00500d600ee038800300b200ec08f80110972001c0f8837d17a101ae0018005002212e403585671e0602145238938810b0014781806b000612e42b380710076184c02c83730e761f845b281871add01ae00180050022001c4bc8933055e2054068400592b2000c02380710972001c0668975131a159c09880d313161cc4339806b010a1f246ea80a9000a048c02589e5128e259421f86f6800b225c336885310aa000c25c8567008e01c433f87ed080e02cc752800505b102ce1c180b310d626d41408210810b001c001804712ea12e409880d313160b8c40a87c501ba2bbc01a8239010a0ffa01ac2b305621f14321838d10f600d436088a31a4a031a06ec0030972159c0388373059e0bd2069c0030972001c4ba85670cd2291c807875701ea277c1568bc9056a0acc1f481ff07e621ac17286e681a3064452340cd8006011c25c800712ea263449a8567055e1f24523898b02623b94035831b019901ae00184b90ace01c41a2806b030e118c2c740cd800612e41578dd50ace011c52380710cfe1fb4054889710f602cc7528e33000b054c58680048167223c038800309720dcc1ba83831b7a03744378613099e17c2055c0d3057a0e0c6214071800e269c4ac89890212011c0b78003097201c400184b90ace0044330837d174501c62b3898d01be04c40388e39053902a66ea8f0f0f9101c63e280d107ca38e433280a907160b72030cc53017d000e00389a71322056c3f68007019a1cac0308119000619cc3f0895912ea0eb42b3813100e227d42c584490d561b1c3648967124219247e2833b08960c82038c15b0ce61f84066872b000e184c6de80b3103220743aa80791ce21be4878850b048a2d1a001c95912ea26241d685671c72000c4fa858d0b1601c42278af910b2223c32280428007256400183b3169e17a4554400392ea011c06881310ace25641d682e30f1e19140f2881d0c9202ac4368003032a3cac2c48348823326444ac8061000e25d42b3893507720abc805881b0d721f2205dc975131202ec49a40b38c8a01860ad80cd000e046403080b301b605fa059c1b50ce61f8439586c904e602cc55f86ab025e0ae4440819f08c202540bb81a1038e204c0d28487013602fa0bfc0cd02b601840da894680c3001c066815b023205fc33987e10e56251c06d86c904e602cc55f86ab025e0ae40cf8461012a071c0d2864100c2258c5bf892e80c3001c066815b0e5604640bf894701b61b2455f87e104e604bc0cf80b30ce61aac23082b9012a071c0d2864117d2018449f417f819a056c39581c302b60334395824121e2088c09781d902fe29d410c82ff23f505fe878836b06da1f44109817f10250766395824121e20694017821302c2) (ReplayFast.packedGroup 6 0x4e01c89910026001a00fc1bd0e5a074a009c5810cc2003c009801f0f8e30ea013c641005d00963308e3f0e2a2da41d38f3d0fe6311c0c6810b04a62e82009c4931bea198471f811510d621bc00980270f9241a424280a2802719840098025003d010e001804280a7014c4a7802b076a24f202fc2e70f2d017638d8fa280b301643db405b92b224d41dc823280b341e437b405781da00f2003c975000e2622022c5670151001e00380450071015600186a2808b000c02284b90d45011630b813c8067098493840098066380c060400792ea262400389890006002402382cd061a0a9419486cd0542269c0228011108a0f7c3f4837b07860dcc8618af312262c54487404580722644330819d003d00264ba80091311010e15587c88013269c00480398006263a009cff106ba38fc241801f0ade15c454487c7041a0d9443b849b1a7630ec43183290025009e2ea81e911b500962b78571004a21ac465885308b2474a00fcff106ba38fc3e48e3907820abc15a8e5b06ca17140f5809303260c9c793401581d63144120400b8aca1f2415a82b31eb20e340498f12800f34a40058661000e159471c400b800649e44b781850cc2030a004c0e10cc2001e71f8cc7114a0a9c4354005878208a2001c00700061d0400380050086000c42387e10e76007c0058bbd001225d40e2898a800b001c0018741000e005400284b9004e4afc39580090fa2000c1cb824104da05ac1b74027801600541668989124224d44ba898b03260abc331840c800b003c0018007108e002c16680151312248449a89750326052c157840d131603843328e4900221cac18d83731322009c40886450682184c002400b800e002c0218003108e1f8439d801f00720022021c7e10006211c00a8a4b1fca0a4c529401f983a000a005c003000e211c021801f072e0f4c46b82c1011e080c00583331dfa300c18582f7083e05ec14f821e803f007c021898913162f24742401f8086001c00a84b9003e4afa021c003000e211c00a80110e56009c1cb83d311ae0b0404782df181a080c02b87cd1ce2436c76a827c804f005495f401f80121f443e58003108e0e5c1e988d7001603ac078833314fa0574136841f053e011200ac003000e005439d86c91ece1f8442382a100aa2a446864015800e005400f8027008615b4001805905e24d2a02cc01f000e005401380430141009e00a84b91321007e00a800700060a84198801f004e010c8ad800700b60aea00fc003108e007c1ef8c2d01f5010e0088990804f001c02d8015000612e412589510e821984252401580b2009c0218815000e000c3a08975002a1b341aa4059804e456c02188150006001c3a0805900be1b3402e405f80060e5c00487d10f9e0a84423826f14fa20140c180eb157a0a5a02ec81506a901665de819d0f91009e00180070e82010c05d8003000e1d040ce802700fe010e021881505aa010c003805d0086001c02d805880bb205402e915b1399017600487d100061f2c05787cf06620a8442386cd15220f2c5298113156a108c1df8c0318d22af401740098006211c0044043800e016c00183310542211c395805d21b6010c1ee826708421f2c3e8813a80bb1cac02d80030542211c3de834b20f239c486487cd0fa61f6c33d81a3015e0e7410e405b80060cc41cb83d31569010e02d804312e9016e0018741000d01668ad856d13160164683894880b315b40a0894680ab000c423873b13b2144c713404393122f2422e40158ace456c00187c91da62ef413782b5024d002e001839702690026133874314fa011456040078006001c4218815001205e43f083110016064402a8043002a249c49d8a4703a2266c3aa814e80ab000c42183df0fd203ec41c845303c2085436a4015800e000c004800b054a05e440a81910029002e4c680070012000c0058179102a064416680159086005425c40438006210c5de83d903ed005649a82af1baa34bc0748a4b010a259a004c0150006001c42180090fd20f7c41c845305322df200ac003000e00245be87e910860f7c41c85470eaa088406589890cc23c6c0d4830b1d0225d2005c00316fa1fa442183df10720a8c001884306620f7c05b8b7d0fd220e42a3878513ca340c065813f00fa0c147d0841d1d261bf42868a528013002400380bb097100260038003044200245de915b04a1001e4c8898d00aa017c03880070016262c021801500c5010e0058ecf26b5002e02a82e300e2002c00387310ce601bc0218947039201747028d5112ce206c1e3828a80ab263402c805524f5016602a80710016001c3f0800313160234036804500b2462c0a68b3718ee19041d5805a811b24d4157805f12ea0154767898b03920b3403880070fc234a44b3854d00b231dc76180b92316184c02289f5044e043c0964055931a001c038806f00aa036c48c808d12590216001837314a60b6423583f080df1cc43f08003010a01140c4806e80ab009c02a405f8016001c03881210316368c02f809f257e001c038805f0161027e0c581210fc2462c04f8a5c80bf062c00180c71b7a294c237814503ad010e06d8043128d01763f0800300da1b2c00c82730d560894230863a8017263402f80070016036c05680c5128e00563f0800311ae0b0404780eb01e229748c5804503360664105820f007a072c24482768017))) (q (q (ReplayFast.packedGroup 6 0x12e400382cd0026002c4c6893500ba0abc61d8dd51bda21bc007801912ea0aa407489668033185c4fa8044802b00e41fd8007002a002c0428991059a0cdc0e48d51131a24d452882af07920eac61d8ded003213d40a18210803321b442b805e802b002c01d8990802329440314007866e002c00884b90fd20f7c1e1801d00060b046ed910b179e18ec4f2803d0cf220fc27586f70e02005400389751f3a047200ac67901ce023a008c0390016264417181c907f6004409c83411aa226345ab800d0c9e193424882a91bda47244ba8aad198e0022008c00b00a900368e48819026e26344b3803305150016005800f198e35444c6819d1bda0024002400b8016011c00c800b001a0a9400582cd061a21141ef80b70022000c150837b0842027c08b809d012a005467082688033002c023800d00160b341ef88450022000c1868329054a0a841bd8373013e027400a8071121e2c54486401585422114044804d235a02fa006c00b0652242c00a938900160c341668047054a00a400a800d0bbe007439486730d920a8416083d305f2436c04c8159179e0a4406787cb03aa1ab200ac03900160a941668069008e08b40dd802900da005410f8019001a1b24007878f02720b041e9897507ea0da46a790f701e202d40e5401580720a9400682a50d92003c3c7813912ea0fd41e982c10e5219cc013801f06f2436c3e58bce801b034c00d80150042003401c40158036034c3f286c9054219cc394837904e21ab400a846f0c7601dc0cf80e7012a3a3c10e809b21b60294029402980160a941948047059a001c0158029121500ae4c88039005646e4298915b04d500ae000894700f600aa014c6cd0051014e39490db0f7500fe02984b88017002c25c8011131600fc2b6906c807f002c00884b9007e014e046856d0cd2010a01fc00b0022000c09c402788d6118487b90d5019a03ac9c281ca8043040402940158d9209ca006c001236d002e4c88021002a0034009867f0f1e25d401c895912420e1c3fa861f0c4245b47e2812b07c23d940c784371f8e0d7400540218042264200ac99103920034010802712ea00e44ac8387134e2b743f9861f0c42016c8c18d0b1f8a04ac1d5801505aa262c8a586691bce0c740ee8e3b10e214ac36286e702da06da00ac03912ea256456e86170c42187c30983870fe6004c33f878f0dae00547b289d701ee10dc11b812f00c2067457883450c8217041598e5a804f00e403c823312b1008600680130f1e0fec00e834112ea269c01c819d198e0d9c17e83f5004e24d401082d5131619a46f38a4701b221bc45980a2804319cc3948020804f0f0466382d31eb210dc114402187a6007c00a875521aa275c40c8145025e009a00fc01513ae1be437b82c9062a08640bb839500ad007609c8038801b264400e800d0b02004c33f878f007225644908fc506b600843348767164206b41c6401d9322003406d83fb128e00fc4b38921003a01cc1798121003e24d201fc013001a036c1fd87e508da1b1c1bc801d931607d4490400d932200e401f800d002600044a3805b00fe0724171801d05821b243f286730e520de406886ad00b209cc138846f0faa067c86d802d2602026a01fc00d0026256401c8d0b126a256400089c1128e1c04160801b08da01fc3f29155020e082440c881d0eaa0eac14a80c51826031c072401d85aa452c4c5896712b2206c5318137048e0e1c1278288801b00e400987e5001a04e400e87eb00ca11bc2338f7d01a2264401f81630e96048405940d18d921f943948aa304e6039a032c00d003a004c09c86c90fca0de44c8816325be034409083ab0bc6019407c85a90cea06f401f40d1866e1f9436483790fd604e40b192df02420eac72f810d04e200fc03b81bd0b6102ce07580d0807f3df487b82a10d9209cc4ec803f01aa072c1b78a9306d6079c059821e81ab0b548a5898b12ce24d43258669025903460d5836080cb004c3f286ab0d621c040c387f10c2608040328a57126900764c88013001a04e43f587e50d9211b41bc81f90542058c00e87db0cea03fc0e5819f0d36082440e881907561d541b587bb0ab243da00ec21708da1b243f28de90d621f7c3a58187055a06ac16e806501c9003600986c90fca04e416080d1001a11b407f819f04124632006c0d301a20f4c19882a10d921f9400e85e303f639dc06a8173024a039c06e869d08de119c87b8095001a0db206ec6c90fca16bc64e874b1c3e3e8435540d385820f4c19886c90fca0434139827101ce18ec03b8fa1256e1aac006846f0129034636487e50ce61ca41bc827304e211bc04a800d21a903361e98b62811f023c66a402b8242007a001c0030055032e0018414818f000c20c40c5800605f2061c0031b3d02f6001844c8177000c18740b98006481a058c00321510276001809c815f000c63d40ad80060e92050c0032589027e0019156811f000c64b408d80062672042c003109101fe001884a80fb000c49e40718006244a037c00312f9018e00189a080a7000c4d2404f800625ba017c00312510096001894e80432b744e085070002460c6c3835b1f8a26d443b88a7115222f4449872300423fbc11b862302a6019c2ea81be8027004c4c4401f803e005486a40138006263c00980070b0200944c640138006001c2c0801309720044027866100a5) (ReplayFast.packedGroup 5 0x2c05e80b901621aec02140098006001c00580050972004440a8191070e0004023805d0fea18746f689c11fb621b4435886f001e2254466902701461f2416c80a9096a0c8c004828702bd0046768897a8007001c0008005008e004c17184b900161f94001801100c600941ba82b10ada0b6c01f87c90ce60474724804b006e061c359844908da013c06185d3170e12643218041014e024a008c0050002011c00980030271001e000895880070b04000800307d21fa425c87e51966001c07380c9181a275c3c080af022207b400a400f83be0604082886c800b2644002800f0002002c05d8010801f2644000804700b600164c88039001e002c4c88001008e00e40028013131a25647a78b5715ba0484320861302e900161718991000a00e400d800f801e0004023916d1bda29a438d8959118e25d200dc5810002011c0058991003a003c00d89671bda25646a88073050e393456e817122c500760008047001612444c689591aa224846c38283050e2b740b880c0800b0b8c0008047002626440e4801b09220aa401c800512e9006e4c8800f12ce0004106895906b20a2a00cc1b103a21f243af809105dd005e28282bc801b375407440098ada00c432380d71b9100060008038800f1fa480380028003001c00583fb00122dcc006898d126a248485d890b055e000402485cd18760bbc0438083079e2d4c35a866b10b221bc38d87f109fe1e4a006c00700122dcc009867f0016072400684b9131a24d4485805d055e375461d8ded10e621bc436889d002e065c0338858802f06cc35a82ef010e101a006c00b1322001c0048b73194235444c6893512161ad4157808b18c63aec1778bf30d760e32004c0070016002425c87e907be00341528013131a242c02e8001128e000c16083cd1bda21b443580170fca2a8c65080e707ee0594606840706e6409c7188852802f25d430b806a801b001c01181c900121fa425c800707f6003c485805d000237b41e6894710da09d444a8081194215b41fb8b8702aa005a004c00b13220b8c00383fb001a0a9406d800f1bda47246a889211216206432690270c9e076c5568c3b1c0609840a38008801b001c01181c90016264417183fb001e00046f691c91aa22064006864d0c9e1244556826100121afc3e28c3a801f002c4c640078072001c00583fb001e33c44c68935124242ec15785cd00020bbc09983cf03a10056102802c801f001c007813907be1fa419980030582405404b8bcf03822794553400f800e0a940058991000e036c17183fb1aa22634490881914a2193c3268aad04fe06bc0e78ded204e1b0c24a81db18760022003c039002a)) (q (ReplayFast.packedGroup 3 0x12e402e87f50c3a37b44e0886d10de003c44a80751baa0b640b382871b1e1004094832302a50026002800b000624ec1578007070e00044d480130cfe12e43fa8c3b0c3627041758d2b1ec9000e00287e90972002c0008047002619fc00380030012018c037856700221b5c339811d015a190c098801506e60dd41c1802507d20b040658c0d0eaa27941a681230142005c0814015801600240318007000a12e4001806f015a04c432185670022000402380130dae19fc3f482e3102a005401283e901961d544f28123020602ac3e28aef0069005600284b90ace000402382b11a0e012c01b8dd505b619b40284011800a) (ReplayFast.packedGroup 2 0x600044d480050972001c005800900de01f42b382af1dca02b4321824301e621ea005c001000626a400980050972002c004806300fa0abc01f856d001a04743398019009e078c01740098012001400383870002000c4d480130cfe)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2307197 : (runProg 6 (evenMask 217) (s2307197,get4 s2307197 0) p2307197).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z261 := (m.upC 5 0 [13, 21] (by decide))
  have Z262 := (m.upC 5 0 [13, 37] (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z277 := (m.upC 5 1 [13, 21] (by decide))
  have Z278 := (m.upC 5 1 [13, 37] (by decide))
  have Z279 := (m.upC 5 1 [21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [4, 7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.pinC 6 0 (by decide))
  have Z282 := (m.pinC 6 1 (by decide))
  have Z295 := (m.upC 6 0 [14, 22] (by decide))
  have Z296 := (m.upC 6 0 [14, 38] (by decide))
  have Z297 := (m.upC 6 0 [22, 38] (by decide))
  have Z298 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z311 := (m.upC 6 1 [14, 22] (by decide))
  have Z312 := (m.upC 6 1 [14, 38] (by decide))
  have Z313 := (m.upC 6 1 [22, 38] (by decide))
  have Z314 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z368 := (m.sepC 8 (by decide))
  have Z370 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z376 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z377 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z382 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z383 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z386 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z402 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z403 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z408 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z411 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z412 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z425 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z448 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z451 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z454 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z460 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z487 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z512 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z529 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z558 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z559 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z561 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z562 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z568 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z572 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z593 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z607 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z609 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z610 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z612 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z613 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z616 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z618 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z619 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z622 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z625 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z631 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z632 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z642 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z648 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z650 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z651 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z653 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z661 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z664 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z667 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z668 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z670 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z673 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z674 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z676 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z677 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z679 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z682 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z686 := (m.sepC 14 (by decide))
  have Z688 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z691 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z695 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z697 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z700 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z701 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z703 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z704 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z706 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z714 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z717 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z720 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z721 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z723 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z726 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z727 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z729 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z730 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z732 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z735 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z739 := (m.sepC 15 (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z763 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z768 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z826 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z828 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z832 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z834 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z835 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z837 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z847 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z849 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z868 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z872 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z875 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z878 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z884 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z892 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z895 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z925 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z926 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z929 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z935 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z983 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z987 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z993 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z994 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z995 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z996 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1031 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1032 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1034 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1035 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1037 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1039 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1041 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1043 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1045 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1048 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1051 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1053 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1054 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1055 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1056 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1065 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1071 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1073 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1074 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1076 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1077 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1086 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1089 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1091 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1093 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1095 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1097 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1099 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1100 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1102 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1105 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1110 := (m.sepC 22 (by decide))
  have Z1113 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1116 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1118 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1120 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1122 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1124 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1126 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1127 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1129 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1130 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1139 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1142 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1144 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1146 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1148 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1150 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1152 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1153 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1155 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1158 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1163 := (m.sepC 23 (by decide))
  have Z1170 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1190 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1191 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1193 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1194 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1198 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1204 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1207 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1214 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1215 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1216 := (m.sepC 24 (by decide))
  have Z1220 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1229 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1231 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1232 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1234 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1235 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1255 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1257 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1258 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1260 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1261 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1263 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1280 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1283 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1334 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1336 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1350 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1357 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1362 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1366 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1368 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1369 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1373 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1374 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
  have Z1376 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1377 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1378 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1379 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1380 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1381 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1382 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1384 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1385 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1386 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1387 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1388 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1390 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1391 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1393 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1394 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1395 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1406 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1407 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1409 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1418 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1424 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1425 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1433 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1439 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1449 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1455 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1456 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1459 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1460 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1462 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1465 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1466 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1468 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1471 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1476 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1477 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1478 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1479 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1480 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1481 := (m.sepC 29 (by decide))
  have Z1482 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1485 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1486 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1487 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1488 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1490 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1491 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1492 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1493 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1494 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1496 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1497 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1499 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1500 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1505 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1509 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1510 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1511 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1516 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1517 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1522 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1523 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1528 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1529 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1530 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1532 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1533 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1535 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1536 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1537 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1539 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1540 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1541 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1543 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1544 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1545 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1546 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1552 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1555 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1558 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1560 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1561 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1562 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1563 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1564 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1565 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1566 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1567 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1569 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1570 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1571 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1572 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1573 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1575 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1576 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1578 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1579 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1581 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1615 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1631 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1649 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1650 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1675 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1676 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1681 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1682 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1684 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1685 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1695 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1720 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1721 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1722 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1724 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1725 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1727 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1730 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1731 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1733 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1736 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1741 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1743 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1745 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1748 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1749 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1773 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1806 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1834 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1835 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1842 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1843 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1845 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1876 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1879 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1883 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1884 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1889 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1890 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1895 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1920 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1921 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1925 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1946 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1947 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1952 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1976 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1977 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1978 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1993 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z1994 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2002 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2003 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2072 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2078 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2081 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2098 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2107 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2159 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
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
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2496 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2502 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2505 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2506 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2522 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2531 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2578 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2581 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2582 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3621 := (m.bitC 32 0 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3924 := (m.pairC 1 1 47 0 (by decide))
  have Z3963 := (m.pairC 2 0 47 0 (by decide))
  have Z3964 := (m.pairC 2 1 47 0 (by decide))
  have Z3999 := (m.pairC 7 0 47 0 (by decide))
  have Z4000 := (m.pairC 7 1 47 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4019 := (m.pairC 11 0 31 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4024 := (m.pairC 11 0 47 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4035 := (m.pairC 19 0 31 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4040 := (m.pairC 19 0 47 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4064 := (m.pairC 26 0 31 0 (by decide))
  have Z4065 := (m.pairC 26 0 35 0 (by decide))
  have Z4066 := (m.pairC 26 0 41 0 (by decide))
  have Z4069 := (m.pairC 26 0 47 0 (by decide))
  have Z4070 := (m.pairC 26 0 49 0 (by decide))
  have Z4072 := (m.pairC 26 0 52 0 (by decide))
  have Z4073 := (m.pairC 26 0 55 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
  have Z4077 := (m.pairC 28 0 31 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4090 := (m.pairC 31 0 35 0 (by decide))
  have Z4091 := (m.pairC 31 0 41 0 (by decide))
  have Z4093 := (m.pairC 31 0 44 0 (by decide))
  have Z4094 := (m.pairC 31 0 47 0 (by decide))
  have Z4095 := (m.pairC 31 0 49 0 (by decide))
  have Z4097 := (m.pairC 31 0 52 0 (by decide))
  have Z4098 := (m.pairC 31 0 55 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4101 := (m.pairC 31 0 62 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4140 := (m.pairC 47 0 49 0 (by decide))
  have Z4142 := (m.pairC 47 0 52 0 (by decide))
  have Z4143 := (m.pairC 47 0 55 0 (by decide))
  have Z4145 := (m.pairC 47 0 61 0 (by decide))
  have Z4146 := (m.pairC 47 0 62 0 (by decide))
  have Z4148 := (m.pairC 49 0 52 0 (by decide))
  have Z4149 := (m.pairC 49 0 55 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 0 62 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4160 := (m.pairC 52 0 61 0 (by decide))
  have Z4161 := (m.pairC 52 0 62 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h2 h26 h43 h48 h51 h52 h58 h59 h60 h61 h64 h90 h107 h112 h125 h188
  have u2 := negOk (f:=f) (i:=2) (fun eq => h2 ((cell (p:=z) (x:=1) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u43 := posOk (f:=f) (i:=43) ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mpr h43)
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := posOk (f:=f) (i:=51) ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mpr h51)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u115 := (R u51 Z2594 51)
  have u57 := Z2912
  have u121 := Z2913
  have u124 := (R u60 Z3052 60)
  have u206 := (R u188 Z3858 188)
  have u208 := (R u188 Z3859 188)
  have u209 := (R u188 Z3860 188)
  have u210 := (R u209 Z3861 209)
  have u212 := (R u188 Z3862 188)
  have u214 := (R u188 Z3863 188)
  have u207 := (R u208 Z3875 208)
  have u190 := (R Z3876 u210 210)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3883 u210 210)
  have u5 := Z3893
  have u69 := Z3894
  have u66 := (R (R Z3924 u48 48) u112 112)
  have u3 := (R (R Z3963 u48 48) u112 112)
  have u67 := (R (R Z3964 u48 48) u112 112)
  have u8 := (R (R Z3999 u48 48) u112 112)
  have u72 := (R (R Z4000 u48 48) u112 112)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u148 := (R Z3512 u211 211)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u161 := (R Z3621 u205 205)
  have u164 := (R Z3656 u211 211)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2307197 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),Z3199,(R u1 Z15 1),(R u1 Z15 1)⟩,Z1019,(R (R Z1613 u64 64) u160 160),Z2313⟩,⟨⟨Z474,Z3390,Z474,Z474⟩,Z1172,(R u51 Z1752 51),Z2547⟩,⟨⟨(R u6 Z642 6),Z4015,(R u6 Z642 6),(R u6 Z642 6)⟩,Z1369,(R u6 Z1921 6),Z2753⟩,⟨⟨(R u65 Z835 65),(R (R Z4132 u48 48) u112 112),(R u65 Z835 65),(R u65 Z835 65)⟩,Z1491,Z2117,Z2846⟩⟩,⟨⟨⟨(R u6 Z261 6),(R (R (R Z3237 u59 59) u61 61) u191 191),(R u6 Z261 6),(R u6 Z261 6)⟩,(R Z1054 u69 69),Z1638,Z2348⟩,⟨⟨(R (R Z525 u67 67) u107 107),Z3500,(R (R Z525 u67 67) u107 107),(R (R Z525 u67 67) u107 107)⟩,Z1207,Z1829,Z2579⟩,⟨⟨Z682,(R (R Z4040 u48 48) u112 112),Z682,Z682⟩,(R u26 Z1386 26),(R u7 Z1962 7),Z2771⟩,⟨⟨(R (R Z892 u66 66) u90 90),Z4163,(R (R Z892 u66 66) u90 90),(R (R Z892 u66 66) u90 90)⟩,(R Z1528 u90 90),Z2159,Z2891⟩⟩,⟨⟨⟨(R u1 Z370 1),Z3292,(R u1 Z370 1),(R u1 Z370 1)⟩,(R u70 Z1093 70),(R u65 Z1682 65),Z2382⟩,⟨⟨Z568,Z3611,Z568,Z568⟩,(R u121 Z1255 121),Z1846,(R (R (R (R u51 Z2618 51) u52 52) u59 59) u179 179)⟩,⟨⟨(R u71 Z723 71),Z4077,(R u71 Z723 71),(R u71 Z723 71)⟩,Z1428,(R u71 Z2000 71),Z2793⟩,⟨(R (R Z947 u67 67) u115 115),Z1546,(R (R (R u43 Z2191 43) u59 59) u171 171),Z2911⟩⟩,⟨⟨⟨(R u65 Z412 65),Z3328,(R u65 Z412 65),(R u65 Z412 65)⟩,(R u7 Z1127 7),Z1722,(R u57 (R u51 Z2490 51) 57)⟩,⟨⟨Z607,Z3752,Z607,Z607⟩,(R (R (R u26 Z1295 26) u58 58) u154 154),Z1881,(R (R Z2722 u61 61) u181 181)⟩,⟨⟨(R (R Z790 u72 72) u112 112),Z4100,(R (R Z790 u72 72) u112 112),(R (R Z790 u72 72) u112 112)⟩,Z1465,(R (R Z2063 u72 72) u112 112),(R u51 Z2813 51)⟩,⟨Z987,Z1569,(R (R (R Z2272 u107 107) u112 112) u124 124),(R u121 Z2977 121)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3203,(R u65 Z32 65),(R u65 Z32 65)⟩,Z1031,Z1620,(R Z2323 u125 125)⟩,⟨⟨(R u43 Z481 43),Z3427,(R u43 Z481 43),(R u43 Z481 43)⟩,(R Z1184 u8 8),Z1773,(R (R (R Z2562 u52 52) u58 58) u178 178)⟩,⟨⟨(R u6 Z651 6),Z4021,(R u6 Z651 6),(R u6 Z651 6)⟩,Z1373,(R u70 Z1935 70),Z2757⟩,⟨⟨(R u26 Z847 26),(R (R Z4140 u48 48) u112 112),(R u26 Z847 26),(R u26 Z847 26)⟩,Z1496,Z2135,(R Z2855 u115 115)⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3245,(R u70 Z278 70),(R u70 Z278 70)⟩,(R u6 Z1063 6),(R u1 Z1647 1),Z2360⟩,⟨⟨(R Z551 u140 140),Z3519,(R Z551 u140 140),(R Z551 u140 140)⟩,(R Z1214 u72 72),Z1833,Z2583⟩,⟨⟨(R u7 Z694 7),Z4046,(R u7 Z694 7),(R u7 Z694 7)⟩,(R u60 (R u26 Z1391 26) 60),(R u7 Z1971 7),Z2780⟩,⟨Z898,(R Z1533 u90 90),Z2164,Z2896⟩⟩,⟨⟨⟨(R u1 Z379 1),(R (R Z3311 u112 112) u124 124),(R u1 Z379 1),(R u1 Z379 1)⟩,(R u70 Z1100 70),Z1693,Z2396⟩,⟨⟨Z575,Z3635,Z575,Z575⟩,(R u121 Z1261 121),Z1850,Z2686⟩,⟨⟨(R u71 Z730 71),Z4083,(R u71 Z730 71),(R u71 Z730 71)⟩,(R Z1449 u157 157),Z2005,Z2800⟩,⟨Z951,Z1552,(R (R (R u43 Z2196 43) u59 59) u171 171),(R (R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61) u185 185)⟩⟩,⟨⟨⟨Z425,Z3355,Z425,Z425⟩,(R u71 Z1142 71),Z1730,(R u57 (R u51 Z2499 51) 57)⟩,⟨⟨Z613,Z3811,Z613,Z613⟩,Z1339,Z1889,Z2729⟩,⟨⟨(R u1 Z798 1),Z4106,(R u1 Z798 1),(R u1 Z798 1)⟩,(R Z1476 u125 125),(R u57 Z2072 57),(R u51 Z2818 51)⟩,⟨Z993,Z1573,Z2280,(R u121 Z3038 121)⟩⟩⟩,⟨⟨⟨⟨Z161,(R Z3208 u125 125),Z161,Z161⟩,Z1037,Z1626,(R Z2328 u125 125)⟩,⟨⟨(R u43 Z493 43),Z3446,(R u43 Z493 43),(R u43 Z493 43)⟩,Z1191,Z1799,(R (R (R Z2567 u52 52) u58 58) u178 178)⟩,⟨⟨(R u70 Z667 70),Z4028,(R u70 Z667 70),(R u70 Z667 70)⟩,(R u26 Z1377 26),(R u70 Z1944 70),Z2761⟩,⟨⟨Z858,(R (R Z4146 u48 48) u112 112),Z858,Z858⟩,Z1505,(R (R Z2143 u58 58) u170 170),Z2863⟩⟩,⟨⟨⟨(R u7 Z296 7),Z3255,(R u7 Z296 7),(R u7 Z296 7)⟩,(R u6 Z1071 6),(R u1 Z1656 1),Z2365⟩,⟨⟨Z558,Z3525,Z558,Z558⟩,(R u57 (R u26 Z1223 26) 57),Z1837,Z2591⟩,⟨⟨(R u7 Z701 7),Z4065,(R u7 Z701 7),(R u7 Z701 7)⟩,Z1406,(R u7 Z1977 7),Z2784⟩,⟨(R u51 Z907 51),Z1537,Z2168,Z2902⟩⟩,⟨⟨⟨(R Z391 u137 137),Z3317,(R Z391 u137 137),(R Z391 u137 137)⟩,Z1110,Z1704,(R Z2406 u48 48)⟩,⟨⟨Z579,Z3668,Z579,Z579⟩,(R u26 Z1277 26),Z1860,(R (R Z2695 u115 115) u124 124)⟩,⟨⟨Z751,Z4089,Z751,Z751⟩,(R (R Z1453 u61 61) u157 157),(R (R Z2035 u8 8) u48 48),Z2804⟩,⟨(R (R Z977 u52 52) u148 148),Z1560,(R u43 Z2227 43),(R u121 Z2934 121)⟩⟩,⟨⟨⟨(R u26 Z440 26),Z3376,(R u26 Z440 26),(R u26 Z440 26)⟩,(R u71 Z1150 71),(R Z1741 u66 66),(R u57 Z2506 57)⟩,⟨⟨Z622,Z3818,Z622,Z622⟩,(R (R Z1348 u59 59) u155 155),(R Z1900 u69 69),Z2738⟩,⟨⟨(R u1 Z811 1),Z4112,(R u1 Z811 1),(R u1 Z811 1)⟩,(R Z1480 u125 125),(R u57 (R u43 Z2080 43) 57),(R u51 Z2823 51)⟩,⟨Z997,Z1579,(R (R Z2301 u61 61) u173 173),(R (R (R (R Z3179 u58 58) u61 61) u64 64) u190 190)⟩⟩⟩,⟨⟨⟨⟨Z187,(R (R (R (R Z3232 u59 59) u61 61) u64 64) u191 191),Z187,Z187⟩,Z1045,Z1634,Z2336⟩,⟨⟨Z506,Z3488,Z506,Z506⟩,Z1198,(R (R Z1823 u52 52) u164 164),Z2573⟩,⟨⟨(R u70 Z674 70),Z4034,(R u70 Z674 70),(R u70 Z674 70)⟩,Z1381,(R u70 Z1950 70),Z2766⟩,⟨⟨Z872,Z4152,Z872,Z872⟩,Z1516,Z2154,Z2886⟩⟩,⟨⟨⟨(R u71 Z312 71),(R Z3259 u125 125),(R u71 Z312 71),(R u71 Z312 71)⟩,(R u6 Z1077 6),(R u65 Z1675 65),(R Z2377 u112 112)⟩,⟨⟨Z562,Z3551,Z562,Z562⟩,(R u57 Z1231 57),Z1841,(R u51 Z2607 51)⟩,⟨⟨(R u71 Z714 71),Z4072,(R u71 Z714 71),(R u71 Z714 71)⟩,(R (R Z1423 u90 90) u124 124),(R u71 Z1993 71),Z2788⟩,⟨Z925,Z1541,(R u43 Z2181 43),Z2907⟩⟩,⟨⟨⟨(R u65 Z403 65),Z3321,(R u65 Z403 65),(R u65 Z403 65)⟩,(R u7 Z1120 7),(R Z1715 u2 2),(R (R Z2430 u107 107) u112 112)⟩,⟨⟨Z596,Z3696,Z596,Z596⟩,(R (R (R u26 Z1291 26) u58 58) u154 154),(R Z1875 u5 5),Z2704⟩,⟨⟨Z771,(R (R Z4094 u48 48) u112 112),Z771,Z771⟩,Z1457,Z2049,Z2808⟩,⟨Z982,Z1564,(R u60 Z2239 60),(R u121 Z2942 121)⟩⟩,⟨⟨⟨Z454,Z3384,Z454,Z454⟩,(R u71 Z1156 71),(R Z1745 u66 66),(R u121 Z2531 121)⟩,⟨⟨(R Z631 u69 69),Z3824,(R Z631 u69 69),(R Z631 u69 69)⟩,Z1362,(R u6 Z1914 6),(R Z2748 u125 125)⟩,⟨⟨(R u65 Z828 65),Z4118,(R u65 Z828 65),(R u65 Z828 65)⟩,(R u26 Z1486 26),(R u121 Z2098 121),Z2835⟩,⟨Z1001,Z1586,Z2306,Z3195⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z3200,(R u1 Z16 1),(R u1 Z16 1)⟩,Z1022,Z1615,Z2315⟩,⟨⟨Z477,Z3412,Z477,Z477⟩,Z1176,(R u51 (R u43 Z1754 43) 51),Z2548⟩,⟨⟨(R u6 Z644 6),Z4017,(R u6 Z644 6),(R u6 Z644 6)⟩,Z1370,(R u6 Z1923 6),Z2754⟩,⟨⟨(R u65 Z837 65),Z4133,(R u65 Z837 65),(R u65 Z837 65)⟩,(R u26 Z1492 26),Z2122,Z2847⟩⟩,⟨⟨⟨(R u6 Z262 6),Z3242,(R u6 Z262 6),(R u6 Z262 6)⟩,(R Z1055 u69 69),Z1639,(R Z2351 u48 48)⟩,⟨⟨(R (R Z526 u67 67) u107 107),Z3501,(R (R Z526 u67 67) u107 107),(R (R Z526 u67 67) u107 107)⟩,(R Z1210 u72 72),Z1830,Z2580⟩,⟨⟨Z686,Z4041,Z686,Z686⟩,(R u26 Z1387 26),(R u7 Z1965 7),Z2776⟩,⟨⟨(R (R Z895 u66 66) u90 90),Z4164,(R (R Z895 u66 66) u90 90),(R (R Z895 u66 66) u90 90)⟩,(R Z1529 u90 90),Z2160,Z2892⟩⟩,⟨⟨⟨(R u1 Z373 1),Z3294,(R u1 Z373 1),(R u1 Z373 1)⟩,(R u70 Z1095 70),(R u65 Z1684 65),(R u43 Z2393 43)⟩,⟨⟨Z569,Z3613,Z569,Z569⟩,(R u121 Z1257 121),Z1847,(R (R (R (R u51 Z2619 51) u52 52) u59 59) u179 179)⟩,⟨⟨(R u71 Z726 71),Z4078,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1430,(R u71 Z2002 71),Z2794⟩,⟨(R (R Z948 u67 67) u115 115),Z1547,(R (R (R u43 Z2193 43) u59 59) u171 171),(R u57 Z2926 57)⟩⟩,⟨⟨⟨Z417,Z3351,Z417,Z417⟩,(R u7 Z1129 7),Z1724,(R u57 Z2493 57)⟩,⟨⟨Z609,Z3756,Z609,Z609⟩,Z1322,Z1883,(R (R Z2724 u61 61) u181 181)⟩,⟨⟨(R (R Z791 u72 72) u112 112),Z4101,(R (R Z791 u72 72) u112 112),(R (R Z791 u72 72) u112 112)⟩,Z1466,Z2064,Z2814⟩,⟨Z988,Z1570,(R (R (R Z2274 u107 107) u112 112) u124 124),(R u121 Z2978 121)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R Z3205 u125 125),(R u65 Z33 65),(R u65 Z33 65)⟩,Z1032,Z1621,(R Z2325 u125 125)⟩,⟨⟨(R u43 Z484 43),Z3441,(R u43 Z484 43),(R u43 Z484 43)⟩,(R Z1186 u8 8),(R (R (R Z1796 u67 67) u107 107) u115 115),(R (R (R Z2563 u52 52) u58 58) u178 178)⟩,⟨⟨(R u6 Z653 6),(R (R Z4024 u48 48) u112 112),(R u6 Z653 6),(R u6 Z653 6)⟩,Z1374,(R u70 Z1938 70),Z2758⟩,⟨⟨Z849,(R (R Z4142 u48 48) u112 112),Z849,Z849⟩,Z1497,(R (R Z2138 u58 58) u170 170),(R Z2857 u115 115)⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3246,(R u70 Z279 70),(R u70 Z279 70)⟩,(R u6 Z1065 6),(R u1 Z1649 1),Z2361⟩,⟨⟨(R Z552 u140 140),Z3521,(R Z552 u140 140),(R Z552 u140 140)⟩,(R Z1215 u72 72),Z1834,Z2588⟩,⟨⟨(R u7 Z695 7),Z4047,(R u7 Z695 7),(R u7 Z695 7)⟩,(R u60 Z1393 60),(R u7 Z1973 7),Z2781⟩,⟨Z900,Z1534,Z2165,Z2898⟩⟩,⟨⟨⟨(R u1 Z382 1),(R (R Z3313 u112 112) u124 124),(R u1 Z382 1),(R u1 Z382 1)⟩,(R u70 Z1102 70),Z1695,Z2398⟩,⟨⟨Z576,Z3641,Z576,Z576⟩,(R Z1263 u90 90),Z1851,Z2689⟩,⟨⟨(R u71 Z732 71),Z4085,(R u71 Z732 71),(R u71 Z732 71)⟩,(R (R Z1450 u61 61) u157 157),Z2011,Z2801⟩,⟨(R (R Z973 u52 52) u148 148),Z1553,Z2223,(R u121 Z2930 121)⟩⟩,⟨⟨⟨(R u26 Z431 26),Z3372,(R u26 Z431 26),(R u26 Z431 26)⟩,(R u71 Z1144 71),Z1731,(R u57 (R u51 Z2502 51) 57)⟩,⟨⟨Z616,Z3813,Z616,Z616⟩,(R (R Z1344 u59 59) u155 155),Z1890,Z2730⟩,⟨⟨(R u1 Z802 1),Z4108,(R u1 Z802 1),(R u1 Z802 1)⟩,(R Z1477 u125 125),(R u57 Z2074 57),(R u51 Z2819 51)⟩,⟨Z994,Z1575,Z2283,(R (R (R Z3050 u107 107) u115 115) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z162 u2 2) u3 3) u8 8),(R Z3209 u125 125),(R (R (R Z162 u2 2) u3 3) u8 8),(R (R (R Z162 u2 2) u3 3) u8 8)⟩,Z1039,Z1628,Z2329⟩,⟨⟨(R Z495 u3 3),Z3469,(R Z495 u3 3),(R Z495 u3 3)⟩,Z1193,Z1800,Z2568⟩,⟨⟨(R u70 Z668 70),Z4030,(R u70 Z668 70),(R u70 Z668 70)⟩,(R u26 Z1378 26),(R u70 Z1946 70),Z2762⟩,⟨⟨(R u26 Z860 26),Z4148,(R u26 Z860 26),(R u26 Z860 26)⟩,Z1509,Z2148,(R (R (R Z2880 u52 52) u64 64) u184 184)⟩⟩,⟨⟨⟨(R u7 Z297 7),Z3256,(R u7 Z297 7),(R u7 Z297 7)⟩,(R u6 Z1073 6),(R Z1661 u161 161),Z2372⟩,⟨⟨Z559,Z3546,Z559,Z559⟩,(R u57 (R u26 Z1225 26) 57),Z1838,Z2592⟩,⟨⟨(R u7 Z703 7),Z4066,(R u7 Z703 7),(R u7 Z703 7)⟩,Z1407,(R u7 Z1978 7),Z2785⟩,⟨(R u51 Z913 51),Z1538,Z2169,Z2903⟩⟩,⟨⟨⟨(R u65 Z396 65),Z3318,(R u65 Z396 65),(R u65 Z396 65)⟩,(R u7 Z1113 7),Z1705,Z2422⟩,⟨⟨Z580,Z3670,Z580,Z580⟩,(R u26 Z1280 26),Z1866,(R (R Z2697 u115 115) u124 124)⟩,⟨⟨(R (R Z761 u8 8) u48 48),Z4090,(R (R Z761 u8 8) u48 48),(R (R Z761 u8 8) u48 48)⟩,(R (R Z1454 u61 61) u157 157),Z2038,Z2805⟩,⟨Z979,Z1561,(R u60 (R u43 Z2231 43) 60),(R u121 Z2936 121)⟩⟩,⟨⟨⟨(R Z443 u2 2),Z3378,(R Z443 u2 2),(R Z443 u2 2)⟩,(R u71 Z1152 71),(R Z1742 u66 66),(R u121 Z2519 121)⟩,⟨⟨Z625,Z3820,Z625,Z625⟩,Z1350,(R Z1901 u69 69),Z2742⟩,⟨⟨(R u65 Z821 65),Z4114,(R u65 Z821 65),(R u65 Z821 65)⟩,Z1481,(R u57 Z2081 57),(R u51 Z2824 51)⟩,⟨Z998,Z1581,(R (R Z2302 u61 61) u173 173),(R (R (R (R Z3180 u58 58) u61 61) u64 64) u190 190)⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z188 u66 66) u67 67) u72 72),(R (R (R (R Z3233 u59 59) u61 61) u64 64) u191 191),(R (R (R Z188 u66 66) u67 67) u72 72),(R (R (R Z188 u66 66) u67 67) u72 72)⟩,Z1048,Z1635,Z2337⟩,⟨⟨Z512,Z3491,Z512,Z512⟩,Z1200,(R (R Z1824 u52 52) u164 164),Z2574⟩,⟨⟨(R u70 Z676 70),Z4035,(R u70 Z676 70),(R u70 Z676 70)⟩,(R u60 Z1382 60),(R u70 Z1951 70),Z2767⟩,⟨⟨Z875,Z4158,Z875,Z875⟩,Z1517,Z2156,Z2887⟩⟩,⟨⟨⟨(R u71 Z313 71),(R Z3260 u125 125),(R u71 Z313 71),(R u71 Z313 71)⟩,(R u70 Z1086 70),(R u65 Z1676 65),(R Z2378 u112 112)⟩,⟨⟨Z563,Z3603,Z563,Z563⟩,(R u57 Z1232 57),Z1842,(R u51 Z2610 51)⟩,⟨⟨(R u71 Z717 71),Z4073,(R u71 Z717 71),(R u71 Z717 71)⟩,(R (R Z1424 u90 90) u124 124),(R u71 Z1994 71),Z2790⟩,⟨Z926,Z1543,(R u43 Z2183 43),Z2908⟩⟩,⟨⟨⟨(R u65 Z405 65),Z3323,(R u65 Z405 65),(R u65 Z405 65)⟩,(R u7 Z1122 7),(R Z1716 u2 2),(R (R Z2431 u107 107) u112 112)⟩,⟨⟨Z599,Z3743,Z599,Z599⟩,(R (R (R u26 Z1292 26) u58 58) u154 154),(R Z1876 u5 5),Z2707⟩,⟨⟨Z777,Z4095,Z777,Z777⟩,Z1459,(R (R Z2059 u72 72) u112 112),Z2810⟩,⟨Z983,Z1565,(R u60 Z2243 60),(R u121 Z2943 121)⟩⟩,⟨⟨⟨Z460,Z3385,Z460,Z460⟩,Z1158,Z1746,(R u121 Z2532 121)⟩,⟨⟨(R Z632 u69 69),Z3854,(R Z632 u69 69),(R Z632 u69 69)⟩,Z1365,(R u6 Z1915 6),(R Z2750 u125 125)⟩,⟨⟨(R u65 Z830 65),Z4119,(R u65 Z830 65),(R u65 Z830 65)⟩,(R u26 Z1487 26),(R u121 Z2100 121),Z2836⟩,⟨Z1002,Z1587,Z2307,Z3196⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),Z3201,(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5)⟩,(R Z1025 u5 5),Z1617,Z2317⟩,⟨⟨(R u43 Z478 43),Z3415,(R u43 Z478 43),(R u43 Z478 43)⟩,Z1178,(R u51 (R u43 Z1760 43) 51),Z2551⟩,⟨⟨(R u6 Z648 6),Z4018,(R u6 Z648 6),(R u6 Z648 6)⟩,Z1371,(R u6 Z1924 6),Z2755⟩,⟨⟨Z840,Z4135,Z840,Z840⟩,(R u26 Z1493 26),Z2124,(R Z2853 u115 115)⟩⟩,⟨⟨⟨(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),Z3243,(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8)⟩,(R Z1056 u69 69),Z1640,(R Z2353 u48 48)⟩,⟨⟨Z527,Z3505,Z527,Z527⟩,(R Z1212 u72 72),Z1831,Z2581⟩,⟨⟨(R u7 Z688 7),Z4043,(R u7 Z688 7),(R u7 Z688 7)⟩,(R u60 (R u26 Z1388 26) 60),(R u7 Z1967 7),Z2777⟩,⟨⟨(R (R Z896 u66 66) u90 90),Z4167,(R (R Z896 u66 66) u90 90),(R (R Z896 u66 66) u90 90)⟩,(R Z1530 u90 90),Z2161,Z2893⟩⟩,⟨⟨⟨(R u1 Z376 1),Z3299,(R u1 Z376 1),(R u1 Z376 1)⟩,(R u70 Z1097 70),(R u65 Z1685 65),(R u43 Z2394 43)⟩,⟨⟨Z572,Z3632,Z572,Z572⟩,(R u121 Z1258 121),Z1848,(R (R (R u51 Z2620 51) u59 59) u179 179)⟩,⟨⟨(R u71 Z727 71),Z4079,(R u71 Z727 71),(R u71 Z727 71)⟩,Z1433,(R u71 Z2003 71),Z2796⟩,⟨(R (R Z949 u67 67) u115 115),Z1549,(R (R (R u43 Z2194 43) u59 59) u171 171),(R u57 Z2927 57)⟩⟩,⟨⟨⟨Z421,Z3352,Z421,Z421⟩,(R u7 Z1130 7),Z1725,(R u57 Z2496 57)⟩,⟨⟨Z610,Z3757,Z610,Z610⟩,Z1334,Z1884,(R (R Z2725 u61 61) u181 181)⟩,⟨⟨Z792,Z4102,Z792,Z792⟩,Z1468,(R u57 (R u43 Z2067 43) 57),Z2815⟩,⟨Z990,Z1571,Z2276,(R u121 Z2980 121)⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),(R Z3206 u125 125),(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69)⟩,Z1034,Z1622,(R Z2326 u125 125)⟩,⟨⟨(R u43 Z487 43),Z3443,(R u43 Z487 43),(R u43 Z487 43)⟩,(R Z1187 u8 8),(R (R (R Z1797 u67 67) u107 107) u115 115),(R (R (R Z2565 u52 52) u58 58) u178 178)⟩,⟨⟨(R u70 Z661 70),Z4025,(R u70 Z661 70),(R u70 Z661 70)⟩,Z1375,(R u70 Z1940 70),Z2759⟩,⟨⟨(R u26 Z854 26),(R (R Z4143 u48 48) u112 112),(R u26 Z854 26),(R u26 Z854 26)⟩,(R u26 Z1499 26),(R (R Z2140 u58 58) u170 170),(R Z2858 u115 115)⟩⟩,⟨⟨⟨(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),Z3247,(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72)⟩,(R u6 Z1067 6),(R u1 Z1650 1),Z2362⟩,⟨⟨Z556,Z3522,Z556,Z556⟩,Z1216,Z1835,Z2589⟩,⟨⟨(R u7 Z697 7),Z4063,(R u7 Z697 7),(R u7 Z697 7)⟩,(R u60 Z1394 60),(R u7 Z1974 7),Z2782⟩,⟨(R u51 Z902 51),Z1535,Z2166,Z2899⟩⟩,⟨⟨⟨(R u1 Z383 1),(R (R Z3315 u112 112) u124 124),(R u1 Z383 1),(R u1 Z383 1)⟩,(R u70 Z1103 70),Z1698,(R u43 Z2399 43)⟩,⟨⟨Z577,Z3661,Z577,Z577⟩,(R u26 Z1274 26),Z1852,Z2692⟩,⟨⟨Z735,Z4086,Z735,Z735⟩,(R (R Z1451 u61 61) u157 157),Z2023,Z2802⟩,⟨(R (R Z975 u52 52) u148 148),Z1555,(R u43 Z2225 43),(R u121 Z2932 121)⟩⟩,⟨⟨⟨(R u26 Z433 26),Z3373,(R u26 Z433 26),(R u26 Z433 26)⟩,(R u71 Z1146 71),Z1733,(R u57 (R u51 Z2503 51) 57)⟩,⟨⟨Z618,Z3816,Z618,Z618⟩,(R (R Z1345 u59 59) u155 155),Z1892,Z2732⟩,⟨⟨(R u1 Z804 1),Z4109,(R u1 Z804 1),(R u1 Z804 1)⟩,(R Z1478 u125 125),(R u57 (R u43 Z2076 43) 57),Z2820⟩,⟨Z995,Z1576,(R (R Z2297 u61 61) u173 173),Z3158⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z163 u2 2) u3 3) u8 8),Z3211,(R (R (R Z163 u2 2) u3 3) u8 8),(R (R (R Z163 u2 2) u3 3) u8 8)⟩,Z1041,Z1629,Z2334⟩,⟨⟨Z501,Z3470,Z501,Z501⟩,Z1194,Z1806,Z2570⟩,⟨⟨(R u70 Z670 70),Z4031,(R u70 Z670 70),(R u70 Z670 70)⟩,(R u60 (R u26 Z1379 26) 60),(R u70 Z1947 70),Z2764⟩,⟨⟨(R u26 Z863 26),Z4149,(R u26 Z863 26),(R u26 Z863 26)⟩,Z1510,Z2150,(R (R (R Z2881 u52 52) u64 64) u184 184)⟩⟩,⟨⟨⟨(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),Z3257,(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8)⟩,(R u6 Z1074 6),(R u65 Z1670 65),Z2374⟩,⟨⟨Z560,Z3548,Z560,Z560⟩,(R u57 (R u26 Z1226 26) 57),Z1839,Z2593⟩,⟨⟨(R u7 Z704 7),(R (R Z4069 u48 48) u112 112),(R u7 Z704 7),(R u7 Z704 7)⟩,Z1409,(R u71 Z1988 71),Z2786⟩,⟨(R u51 Z916 51),Z1539,(R u43 Z2175 43),Z2904⟩⟩,⟨⟨⟨(R u65 Z399 65),Z3319,(R u65 Z399 65),(R u65 Z399 65)⟩,(R u7 Z1116 7),Z1707,Z2424⟩,⟨⟨Z590,Z3689,Z590,Z590⟩,(R u26 Z1283 26),Z1869,(R (R Z2698 u115 115) u124 124)⟩,⟨⟨(R (R Z763 u8 8) u48 48),Z4091,(R (R Z763 u8 8) u48 48),(R (R Z763 u8 8) u48 48)⟩,Z1455,Z2040,Z2806⟩,⟨Z980,Z1562,(R u60 (R u43 Z2233 43) 60),(R u121 Z2937 121)⟩⟩,⟨⟨⟨Z448,Z3380,Z448,Z448⟩,(R u71 Z1153 71),(R Z1743 u66 66),(R u121 Z2522 121)⟩,⟨⟨(R Z627 u69 69),Z3821,(R Z627 u69 69),(R Z627 u69 69)⟩,Z1354,Z1905,Z2745⟩,⟨⟨(R u65 Z824 65),(R (R Z4115 u48 48) u112 112),(R u65 Z824 65),(R u65 Z824 65)⟩,(R u26 Z1482 26),(R u57 Z2083 57),Z2830⟩,⟨Z999,Z1584,Z2303,(R (R (R (R Z3181 u58 58) u61 61) u64 64) u190 190)⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z189 u66 66) u67 67) u72 72),(R (R (R (R Z3234 u59 59) u61 61) u64 64) u191 191),(R (R (R Z189 u66 66) u67 67) u72 72),(R (R (R Z189 u66 66) u67 67) u72 72)⟩,(R Z1051 u69 69),Z1636,Z2339⟩,⟨⟨(R (R Z522 u67 67) u107 107),Z3495,(R (R Z522 u67 67) u107 107),(R (R Z522 u67 67) u107 107)⟩,Z1202,(R (R Z1825 u52 52) u164 164),Z2577⟩,⟨⟨(R u70 Z677 70),Z4036,(R u70 Z677 70),(R u70 Z677 70)⟩,(R u60 Z1384 60),Z1952,Z2768⟩,⟨⟨Z878,Z4160,Z878,Z878⟩,Z1522,Z2157,Z2889⟩⟩,⟨⟨⟨(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),(R Z3261 u125 125),(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72)⟩,(R u70 Z1089 70),(R u65 Z1679 65),(R Z2379 u112 112)⟩,⟨⟨Z565,Z3606,Z565,Z565⟩,(R u57 Z1234 57),Z1843,(R (R (R (R u51 Z2615 51) u52 52) u59 59) u179 179)⟩,⟨⟨(R u71 Z720 71),Z4075,(R u71 Z720 71),(R u71 Z720 71)⟩,(R (R Z1425 u90 90) u124 124),(R u71 Z1997 71),Z2791⟩,⟨Z929,Z1544,(R u43 Z2185 43),Z2909⟩⟩,⟨⟨⟨(R u65 Z408 65),Z3325,(R u65 Z408 65),(R u65 Z408 65)⟩,(R u7 Z1124 7),Z1720,(R (R Z2433 u107 107) u112 112)⟩,⟨⟨(R Z601 u5 5),Z3746,(R Z601 u5 5),(R Z601 u5 5)⟩,(R (R (R u26 Z1293 26) u58 58) u154 154),Z1879,Z2712⟩,⟨⟨(R (R Z787 u72 72) u112 112),Z4097,(R (R Z787 u72 72) u112 112),(R (R Z787 u72 72) u112 112)⟩,Z1460,(R (R Z2061 u72 72) u112 112),(R u51 Z2811 51)⟩,⟨Z984,Z1566,Z2264,(R u121 Z2944 121)⟩⟩,⟨⟨⟨(R (R Z468 u66 66) u90 90),Z3386,(R (R Z468 u66 66) u90 90),(R (R Z468 u66 66) u90 90)⟩,Z1163,(R u43 Z1748 43),(R Z2537 u115 115)⟩,⟨⟨Z633,Z3866,Z633,Z633⟩,Z1366,(R u6 Z1918 6),(R Z2751 u125 125)⟩,⟨⟨(R u65 Z832 65),Z4121,(R u65 Z832 65),(R u65 Z832 65)⟩,(R u26 Z1488 26),(R u121 Z2107 121),Z2840⟩,⟨Z1003,(R (R Z1609 u64 64) u160 160),Z2309,Z3197⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z31 65),Z3202,(R u65 Z31 65),(R u65 Z31 65)⟩,(R Z1027 u5 5),Z1618,Z2320⟩,⟨⟨Z480,Z3417,Z480,Z480⟩,Z1181,(R u51 (R u43 Z1763 43) 51),Z2560⟩,⟨⟨(R u6 Z650 6),Z4019,(R u6 Z650 6),(R u6 Z650 6)⟩,Z1372,(R u6 Z1925 6),Z2756⟩,⟨⟨Z845,Z4136,Z845,Z845⟩,(R u26 Z1494 26),Z2126,(R Z2854 u115 115)⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3244,(R u70 Z277 70),(R u70 Z277 70)⟩,Z1057,(R u1 Z1644 1),Z2354⟩,⟨⟨Z529,Z3517,Z529,Z529⟩,(R Z1213 u72 72),Z1832,Z2582⟩,⟨⟨(R u7 Z691 7),Z4044,(R u7 Z691 7),(R u7 Z691 7)⟩,(R u60 (R u26 Z1390 26) 60),(R u7 Z1968 7),Z2778⟩,⟨(R (R Z897 u66 66) u90 90),(R Z1532 u90 90),Z2163,Z2894⟩⟩,⟨⟨⟨(R u1 Z377 1),Z3305,(R u1 Z377 1),(R u1 Z377 1)⟩,(R u70 Z1099 70),Z1687,(R u43 Z2395 43)⟩,⟨⟨Z574,Z3633,Z574,Z574⟩,(R u121 Z1260 121),Z1849,Z2685⟩,⟨⟨(R u71 Z729 71),(R (R Z4082 u48 48) u112 112),(R u71 Z729 71),(R u71 Z729 71)⟩,Z1439,(R u71 Z2004 71),Z2797⟩,⟨(R (R Z950 u67 67) u115 115),Z1550,(R (R (R u43 Z2195 43) u59 59) u171 171),(R u57 Z2928 57)⟩⟩,⟨⟨⟨(R u26 Z424 26),Z3353,(R u26 Z424 26),(R u26 Z424 26)⟩,(R u71 Z1139 71),Z1727,(R u57 Z2497 57)⟩,⟨⟨Z612,Z3810,Z612,Z612⟩,Z1336,Z1886,(R (R Z2726 u61 61) u181 181)⟩,⟨⟨(R u1 Z795 1),(R (R Z4105 u48 48) u112 112),(R u1 Z795 1),(R u1 Z795 1)⟩,Z1471,(R u57 Z2070 57),(R u51 Z2817 51)⟩,⟨Z992,Z1572,Z2278,(R (R Z2998 u90 90) u124 124)⟩⟩⟩,⟨⟨⟨⟨Z141,(R Z3207 u125 125),Z141,Z141⟩,Z1035,Z1623,(R Z2327 u125 125)⟩,⟨⟨(R u43 Z490 43),Z3445,(R u43 Z490 43),(R u43 Z490 43)⟩,Z1190,(R (R (R Z1798 u67 67) u107 107) u115 115),(R (R Z2566 u58 58) u178 178)⟩,⟨⟨(R u70 Z664 70),Z4027,(R u70 Z664 70),(R u70 Z664 70)⟩,(R u26 Z1376 26),(R u70 Z1941 70),Z2760⟩,⟨⟨(R u26 Z856 26),(R (R Z4145 u48 48) u112 112),(R u26 Z856 26),(R u26 Z856 26)⟩,(R u26 Z1500 26),(R (R Z2141 u58 58) u170 170),Z2859⟩⟩,⟨⟨⟨(R u7 Z295 7),Z3254,(R u7 Z295 7),(R u7 Z295 7)⟩,(R u6 Z1069 6),(R u1 Z1653 1),Z2363⟩,⟨⟨Z557,Z3524,Z557,Z557⟩,(R u57 (R u26 Z1220 26) 57),Z1836,Z2590⟩,⟨⟨(R u7 Z700 7),Z4064,(R u7 Z700 7),(R u7 Z700 7)⟩,(R u60 Z1395 60),(R u7 Z1976 7),Z2783⟩,⟨(R u51 Z905 51),Z1536,Z2167,Z2900⟩⟩,⟨⟨⟨(R u1 Z386 1),(R (R Z3316 u112 112) u124 124),(R u1 Z386 1),(R u1 Z386 1)⟩,Z1105,Z1701,(R u43 Z2401 43)⟩,⟨⟨Z578,Z3663,Z578,Z578⟩,(R u26 Z1275 26),Z1854,(R (R Z2694 u115 115) u124 124)⟩,⟨⟨Z739,Z4088,Z739,Z739⟩,(R (R Z1452 u61 61) u157 157),(R (R Z2033 u8 8) u48 48),Z2803⟩,⟨(R (R Z976 u52 52) u148 148),Z1558,(R u60 (R u43 Z2226 43) 60),(R u121 Z2933 121)⟩⟩,⟨⟨⟨(R u26 Z437 26),Z3375,(R u26 Z437 26),(R u26 Z437 26)⟩,(R u71 Z1148 71),Z1736,(R u57 Z2505 57)⟩,⟨⟨Z619,Z3817,Z619,Z619⟩,(R (R Z1346 u59 59) u155 155),Z1895,Z2736⟩,⟨⟨(R u1 Z806 1),Z4111,(R u1 Z806 1),(R u1 Z806 1)⟩,(R Z1479 u125 125),(R u57 (R u43 Z2078 43) 57),Z2821⟩,⟨Z996,Z1578,(R (R Z2299 u61 61) u173 173),Z3178⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z164 u2 2) u3 3) u8 8),Z3231,(R (R (R Z164 u2 2) u3 3) u8 8),(R (R (R Z164 u2 2) u3 3) u8 8)⟩,Z1043,Z1631,Z2335⟩,⟨⟨Z503,Z3471,Z503,Z503⟩,Z1196,(R (R Z1820 u52 52) u164 164),Z2571⟩,⟨⟨(R u70 Z673 70),Z4033,(R u70 Z673 70),(R u70 Z673 70)⟩,Z1380,(R u70 Z1949 70),Z2765⟩,⟨⟨(R Z868 u2 2),Z4151,(R Z868 u2 2),(R Z868 u2 2)⟩,Z1511,Z2152,(R (R (R Z2884 u52 52) u64 64) u184 184)⟩⟩,⟨⟨⟨(R u71 Z311 71),(R Z3258 u125 125),(R u71 Z311 71),(R u71 Z311 71)⟩,(R u6 Z1076 6),(R u65 Z1673 65),(R Z2376 u112 112)⟩,⟨⟨Z561,Z3550,Z561,Z561⟩,(R u57 Z1229 57),Z1840,(R u51 Z2606 51)⟩,⟨⟨(R u7 Z706 7),Z4070,(R u7 Z706 7),(R u7 Z706 7)⟩,Z1418,(R u71 Z1991 71),Z2787⟩,⟨(R Z919 u3 3),Z1540,(R u43 Z2179 43),Z2906⟩⟩,⟨⟨⟨(R u65 Z402 65),Z3320,(R u65 Z402 65),(R u65 Z402 65)⟩,(R u7 Z1118 7),Z1710,(R (R Z2429 u107 107) u112 112)⟩,⟨⟨Z593,Z3694,Z593,Z593⟩,(R u26 Z1286 26),(R Z1874 u5 5),Z2700⟩,⟨⟨Z768,Z4093,Z768,Z768⟩,Z1456,Z2043,(R u51 Z2807 51)⟩,⟨Z981,Z1563,(R u60 Z2237 60),(R u121 Z2938 121)⟩⟩,⟨⟨⟨Z451,Z3382,Z451,Z451⟩,(R u71 Z1155 71),(R Z1744 u66 66),(R u121 Z2523 121)⟩,⟨⟨(R Z628 u69 69),Z3823,(R Z628 u69 69),(R Z628 u69 69)⟩,Z1357,(R u6 Z1912 6),(R Z2747 u125 125)⟩,⟨⟨(R u65 Z826 65),Z4116,(R u65 Z826 65),(R u65 Z826 65)⟩,Z1485,(R u121 Z2096 121),Z2834⟩,⟨Z1000,Z1585,Z2304,(R (R (R Z3184 u58 58) u64 64) u190 190)⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z190 u66 66) u67 67) u72 72),(R (R (R Z3236 u59 59) u64 64) u191 191),(R (R (R Z190 u66 66) u67 67) u72 72),(R (R (R Z190 u66 66) u67 67) u72 72)⟩,(R Z1053 u69 69),Z1637,Z2346⟩,⟨⟨(R (R Z524 u67 67) u107 107),Z3498,(R (R Z524 u67 67) u107 107),(R (R Z524 u67 67) u107 107)⟩,Z1204,Z1828,Z2578⟩,⟨⟨(R u70 Z679 70),Z4037,(R u70 Z679 70),(R u70 Z679 70)⟩,(R u60 Z1385 60),Z1958,Z2770⟩,⟨⟨Z884,Z4161,Z884,Z884⟩,Z1523,Z2158,Z2890⟩⟩,⟨⟨⟨Z368,(R Z3263 u125 125),Z368,Z368⟩,(R u70 Z1091 70),(R u65 Z1681 65),(R Z2381 u112 112)⟩,⟨⟨Z566,Z3610,Z566,Z566⟩,(R u57 Z1235 57),Z1845,(R (R (R (R u51 Z2616 51) u52 52) u59 59) u179 179)⟩,⟨⟨(R u71 Z721 71),Z4076,(R u71 Z721 71),(R u71 Z721 71)⟩,(R (R Z1427 u90 90) u124 124),(R u71 Z1999 71),Z2792⟩,⟨Z935,Z1545,(R u43 Z2188 43),Z2910⟩⟩,⟨⟨⟨(R u65 Z411 65),Z3327,(R u65 Z411 65),(R u65 Z411 65)⟩,(R u7 Z1126 7),Z1721,Z2488⟩,⟨⟨(R Z602 u5 5),Z3749,(R Z602 u5 5),(R Z602 u5 5)⟩,(R (R (R u26 Z1294 26) u58 58) u154 154),Z1880,(R (R Z2721 u61 61) u181 181)⟩,⟨⟨(R (R Z789 u72 72) u112 112),Z4098,(R (R Z789 u72 72) u112 112),(R (R Z789 u72 72) u112 112)⟩,Z1462,(R (R Z2062 u72 72) u112 112),(R u51 Z2812 51)⟩,⟨Z986,Z1567,(R (R (R Z2270 u107 107) u112 112) u124 124),(R (R u121 Z2945 121) u125 125)⟩⟩,⟨⟨⟨(R (R Z472 u66 66) u90 90),Z3388,(R (R Z472 u66 66) u90 90),(R (R Z472 u66 66) u90 90)⟩,Z1170,(R u51 Z1749 51),Z2541⟩,⟨⟨(R u6 Z638 6),Z3868,(R u6 Z638 6),(R u6 Z638 6)⟩,Z1368,(R u6 Z1920 6),(R Z2752 u125 125)⟩,⟨⟨(R u65 Z834 65),Z4122,(R u65 Z834 65),(R u65 Z834 65)⟩,Z1490,(R u121 Z2109 121),Z2841⟩,⟨Z1004,(R (R Z1610 u64 64) u160 160),Z2311,Z3198⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2307197 ok2307197)
