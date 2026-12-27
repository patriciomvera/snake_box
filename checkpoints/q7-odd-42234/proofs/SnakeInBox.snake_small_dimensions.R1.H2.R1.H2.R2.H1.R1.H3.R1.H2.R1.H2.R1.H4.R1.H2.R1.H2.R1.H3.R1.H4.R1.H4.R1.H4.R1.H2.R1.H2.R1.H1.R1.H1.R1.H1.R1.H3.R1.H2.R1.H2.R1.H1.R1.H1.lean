import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1_H1_R1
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
private def s2388763 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 131953610063926) (lf 286739) (lf 286739)) (lf 11611234469) (lf 14027432139) (lf 68726792478797)) (node (lf 117108525703317) (lf 101716973740181) (lf 118761551593620) (lf 140203773485263)) (node (lf 2214846487) (lf 138551150149804) (lf 139103053766861) (lf 1153061708313116862)) (node (lf 1368103) (lf 56629748359235) (lf 130307766132901) (lf 3293509))) (node (node (node (lf 13423149193) (lf 131954818023496) (lf 13423149193) (lf 13423149193)) (lf 4228243495) (lf 6375989319) (lf 130307900350669)) (node (lf 10671546515) (lf 252231819058266134) (lf 48933972287513) (lf 141303419363561)) (node (lf 14966841503) (lf 139650796011678) (lf 14967070927) (lf 3211529)) (node (lf 127005875364007) (lf 396360752573235268) (lf 131407143526599) (lf 3195245))) (node (node (node (lf 1543675923) (lf 128658296356966) (lf 1543675923) (lf 1543675923)) (lf 7583703087) (lf 7583965263) (lf 9298240007367613317292)) (node (lf 7969822190145161576596) (lf 3825655849) (lf 423388948615217178) (lf 679987)) (node (lf 11208532131) (lf 15235326147) (lf 1859683) (lf 3195157)) (node (lf 128105521160359) (lf 128106595131529) (lf 128108474212521) (lf 126454038577176))) (node (node (lf 46731190509587) (lf 3691405331) (lf 1744981) (lf 69826438291535)) (node (lf 6241394717) (lf 101717040857256) (lf 6241869853) (lf 140754468700348)) (node (lf 55528894341157) (lf 11953940565911115702338) (lf 15504007331) (lf 3309863)) (node (lf 129204227498147) (lf 129207314784459) (lf 131407411962059) (lf 100067638165556)))) (node (node (node (node (lf 1335443) (lf 1736788) (lf 1335443) (lf 1335443)) (lf 12685025453) (lf 14027432133) (lf 62129722662957)) (node (lf 954848893111279762) (lf 103916265447589) (lf 14564253847) (lf 8855513644349823500462)) (node (lf 6375596059) (lf 4228309039) (lf 995415378645057692) (lf 17249059056)) (node (lf 56628003266595) (lf 127007083520195) (lf 1062977070778040484) (lf 3227975))) (node (node (node (lf 147339658756124) (lf 125358553464916) (lf 147339658756124) (lf 147339658756124)) (lf 11879702695) (lf 14027448519) (lf 139104396091621)) (node (lf 1253401) (lf 105015642841239) (lf 729113) (lf 141303419347121)) (node (lf 2214830105) (lf 4094042145) (lf 140202699612319) (lf 3195149)) (node (lf 1035927981531660455) (lf 114912455614661) (lf 1071984270166999206) (lf 3309935))) (node (node (node (lf 3422740499) (lf 131957099724906) (lf 3422740499) (lf 3422740499)) (lf 11216124826914795126824) (lf 7583965257) (lf 62129856929871)) (node (lf 1270031589472165906) (lf 3825639449) (lf 121510733373595) (lf 2072701)) (node (lf 11476983971) (lf 1017924579749298371) (lf 6778806307) (lf 3211543)) (node (lf 128104447385737) (lf 7969930299079227113608) (lf 1049465172316979368) (lf 139648178307096))) (node (node (lf 46732801155093) (lf 12148170899) (lf 414379549934633028) (lf 132507192090855)) (node (lf 10805813403) (lf 1548349) (lf 68725718605901) (lf 69826438225983)) (node (lf 125905424130211) (lf 125907840311491) (lf 1876069) (lf 3309867)) (node (lf 128654538793122) (lf 981897982156300482) (lf 1071986469458690218) (lf 125356405981236)))) (node (node (node (node (lf 1122313) (lf 1917034) (lf 1122313) (lf 1122313)) (lf 15906349229) (lf 15906480325) (lf 68726792429613)) (node (lf 1252017190694215698) (lf 846777897163571364) (lf 14899937430) (lf 1974385)) (node (lf 10805829783) (lf 8523341855) (lf 6376087631) (lf 3195139)) (node (lf 96218610196643) (lf 13893165251) (lf 1892455) (lf 3342667))) (node (node (node (lf 13691617436) (lf 138552693194836) (lf 13691617436) (lf 13691617436)) (lf 12819226795) (lf 14966972619) (lf 139104396091565)) (node (lf 3246879176145877778440) (lf 855785096552530070) (lf 14564270233) (lf 9445818464107210014928)) (node (lf 10805821596) (lf 32989107322912) (lf 6376104017) (lf 3326221)) (node (lf 252227970163589156) (lf 119311039013063) (lf 132506789404901) (lf 3219847))) (node (node (node (lf 12013707411) (lf 139654083887216) (lf 12013707411) (lf 12013707411)) (lf 132503030833321) (lf 132505178579145) (lf 62129856897071)) (node (lf 120407194820755) (lf 3825541145) (lf 122060556427418) (lf 8389361724)) (node (lf 15235113123) (lf 55530505150531) (lf 7181459523) (lf 3195163)) (node (lf 8560118009301034123428) (lf 8560262142083443753096) (lf 61030211084363) (lf 109962437656616))) (node (node (lf 10182981059645553156114) (lf 1482805) (lf 414379549934518292) (lf 140203907735783)) (node (lf 10805813397) (lf 8389107757) (lf 6241820701) (lf 69826371108926)) (node (lf 99517413531813) (lf 125908377215173) (lf 59380406698052) (lf 3309873)) (node (lf 4094009387) (lf 6241755211) (lf 1941613) (lf 138550545711156)))) (node (node (node (node (lf 145140367032329) (lf 116561655005256) (lf 145140367032329) (lf 145140367032329)) (lf 3288719399) (lf 6376005711) (lf 139104396091627)) (node (lf 100615985504407) (lf 846777897163456660) (lf 5973385289) (lf 508967238280806448)) (node (lf 12819095707) (lf 140200551833775) (lf 8523603999) (lf 3293443)) (node (lf 127005338443943) (lf 1035941177416278210) (lf 60480052314150) (lf 3342673))) (node (node (node (lf 1695903) (lf 128658162139236) (lf 1695903) (lf 1695903)) (lf 16040583343) (lf 16040845519) (lf 9298240007368016167084)) (node (lf 119307280507017) (lf 1515577) (lf 52233044189267) (lf 9445818464106941382832)) (node (lf 2617548835) (lf 5570617411) (lf 51683221241888) (lf 3260687)) (node (lf 97318121824421) (lf 128106595147913) (lf 132506789404841) (lf 1245208))) (node (node (lf 801725406134829203) (lf 3691421747) (lf 5704933443) (lf 61030076833871)) (node (lf 119857371898002) (lf 101717107974313) (lf 1810525) (lf 141304224653501)) (node (lf 55528894275619) (lf 55531042054213) (lf 15369789635) (lf 3227941)) (node (lf 8560118009301034107016) (lf 12175256455500821782594) (lf 486447590205374506) (lf 128654135607336))) (node (node (lf 99516339626131) (lf 270246767524986916) (lf 121510330671253) (lf 140203907735727)) (node (lf 14832607389) (lf 11658900734476825231388) (lf 68725718556701) (lf 140203773386943)) (node (lf 810742502202319010) (lf 1026937276696404162) (lf 128108474425509) (lf 3309887)) (node (lf 4094009381) (lf 7315529805) (lf 62129722712109) (lf 116560447045686))))) (node (node (node (node (node (lf 548883) (lf 138550679928886) (lf 548883) (lf 548883)) (lf 12684992683) (lf 13758980293) (lf 68726792478765)) (node (lf 117110136316053) (lf 103915996995749) (lf 120960574849172) (lf 140203773485231)) (node (lf 4228128799) (lf 138551150149788) (lf 139103053766813) (lf 140203706269886)) (node (lf 56627600613411) (lf 56630151028807) (lf 128108474179749) (lf 3342661))) (node (node (node (lf 368669) (lf 138551887888456) (lf 368669) (lf 368669)) (lf 7449468967) (lf 7449731143) (lf 130307900350637)) (node (lf 12282159251) (lf 279253966913847318) (lf 5973385241) (lf 132507192074417)) (node (lf 8191210140627843104918) (lf 139650795946142) (lf 17114587355) (lf 3227913)) (node (lf 819750800968704162) (lf 396356904081195016) (lf 131407143526567) (lf 3309933))) (node (node (node (lf 1812111379) (lf 131956831289446) (lf 1812111379) (lf 1812111379)) (lf 3288703017) (lf 5436448841) (lf 1957999)) (node (lf 7969822186296669536392) (lf 466999) (lf 414381199000682522) (lf 6577340466)) (node (lf 11476967587) (lf 13624729795) (lf 6913040483) (lf 3227925)) (node (lf 101716705222821) (lf 128107668971721) (lf 132506789159081) (lf 128653061865496))) (node (node (lf 46732801122323) (lf 11289650596080848748562) (lf 51132995625029) (lf 69826438291503)) (node (lf 4093878293) (lf 101717040857240) (lf 51133398294605) (lf 139104060407996)) (node (lf 10773132750418941878306) (lf 117111478853827) (lf 15772442819) (lf 3162411)) (node (lf 129204361715875) (lf 120410416439491) (lf 131407411765419) (lf 1474612)))) (node (node (node (node (lf 1597587) (lf 1785946) (lf 1597587) (lf 1597587)) (lf 15906250925) (lf 14832771277) (lf 68727060930637)) (node (lf 954862087519248530) (lf 103916265447573) (lf 14966907031) (lf 9372026984762365821102)) (node (lf 6375596055) (lf 4228309023) (lf 1135028616763637916) (lf 17249042672)) (node (lf 56628540137507) (lf 13893181639) (lf 1044961022799544484) (lf 3342663))) (node (node (node (lf 1417373) (lf 126458065109076) (lf 1417373) (lf 1417373)) (lf 12819243183) (lf 14966989007) (lf 132507057823949)) (node (lf 18143619751945) (lf 100617327796375) (lf 5973286937) (lf 141303419314385)) (node (lf 2214830105) (lf 34088887451696) (lf 17114587343) (lf 3244301)) (node (lf 1035927981531652258) (lf 119310502125765) (lf 1044962122311188646) (lf 3342703))) (node (node (node (lf 5570224147) (lf 138554169589866) (lf 5570224147) (lf 5570224147)) (lf 97318524526761) (lf 12396716465226540220488) (lf 62129856929839)) (node (lf 87421711769747) (lf 466997) (lf 122610245001371) (lf 68726792364093)) (node (lf 12013854883) (lf 1613893) (lf 7181492323) (lf 3227927)) (node (lf 128105521225897) (lf 8560226109437932765320) (lf 1080992019110232232) (lf 98967321215016))) (node (node (lf 46732801187861) (lf 12282388643) (lf 414379549934632980) (lf 140203907735787)) (node (lf 10537361557) (lf 4094074925) (lf 68725718605853) (lf 8523726942)) (node (lf 99517413499043) (lf 125908377182403) (lf 59930162520133) (lf 3326251)) (node (lf 1417261) (lf 1053955576194228418) (lf 1071986469458493610) (lf 126455917625396)))) (node (node (node (node (lf 40134926082057) (lf 1966192) (lf 40134926082057) (lf 40134926082057)) (lf 8707709976289488486564) (lf 15906611405) (lf 110016382146554406048989228)) (node (lf 1252030385236402194) (lf 846777897163571348) (lf 14497136790) (lf 62129856946257)) (node (lf 12819112095) (lf 69823216672815) (lf 8523604059) (lf 3219847)) (node (lf 100616656707747) (lf 127007486173379) (lf 60480052543558) (lf 3178833))) (node (node (node (lf 647215) (lf 139652204838996) (lf 647215) (lf 647215)) (lf 16040452267) (lf 16040714443) (lf 139104127590605)) (node (lf 3246879176145877762056) (lf 828762948696850582) (lf 119311307448473) (lf 9445818464107210014896)) (node (lf 10805821592) (lf 4765294659) (lf 6376103969) (lf 3162383)) (node (lf 252224121671548936) (lf 114912455614601) (lf 128108608659657) (lf 92369177608216))) (node (node (node (lf 10403111059) (lf 139654889193596) (lf 10403111059) (lf 10403111059)) (lf 97318457409704) (lf 114912791199944) (lf 69826572574799)) (node (lf 86871888846994) (lf 466985) (lf 999920078253801626) (lf 68726725247036)) (node (lf 8338730055520019054755) (lf 55531042021443) (lf 7181459491) (lf 3244315)) (node (lf 8560081976655523119240) (lf 1663051) (lf 59930565173323) (lf 116559507521576))) (node (node (lf 86321931657363) (lf 33538661834789) (lf 121510599237829) (lf 132507192058063)) (node (lf 14832378013) (lf 8389107741) (lf 8389369933) (lf 141304358887647)) (node (lf 125905692598437) (lf 125908377247941) (lf 59380406698020) (lf 3195187)) (node (lf 3288703013) (lf 7315497035) (lf 62129722712165) (lf 139650057355316)))) (node (node (node (node (lf 110512261243017) (lf 125357748158536) (lf 110512261243017) (lf 110512261243017)) (lf 4228259887) (lf 7449747535) (lf 132507057873101)) (node (lf 10671562903) (lf 1499191) (lf 729173) (lf 62129789599792)) (node (lf 14966579355) (lf 140200551833759) (lf 69825364451407) (lf 3326211)) (node (lf 127005875314855) (lf 1646665) (lf 128108608643239) (lf 3162463))) (node (node (node (lf 1695919) (lf 131956697071716) (lf 1695919) (lf 1695919)) (lf 8781505959783715651750) (lf 8781650092566125297862) (lf 8855504637150434525356)) (node (lf 119309428007063) (lf 3825655861) (lf 52233044189259) (lf 9445818463007429755056)) (node (lf 3422855203) (lf 3615931174303144902723) (lf 51683221176352) (lf 3293455)) (node (lf 128104447402149) (lf 119311039013061) (lf 128108608430249) (lf 109961363914776))) (node (node (lf 1220629) (lf 3557187619) (lf 5704933395) (lf 61030076833839)) (node (lf 1286173) (lf 101717107974297) (lf 6241869909) (lf 141304224522429)) (node (lf 29140078370853) (lf 55531042086981) (lf 15369789603) (lf 3309861)) (node (lf 1342097980676988962) (lf 12175328513094859710530) (lf 495454789460115498) (lf 131952670539816))) (node (node (lf 117108525670547) (lf 270246767524986900) (lf 120960776315076) (lf 140203773485287)) (node (lf 8117414157133615939732) (lf 139100905971885) (lf 121510733455565) (lf 140754603065566)) (node (lf 1026915284316102818) (lf 1026937276964839618) (lf 130307497681093) (lf 3350935)) (node (lf 7315234853) (lf 6241755205) (lf 68726792478821) (lf 125356540198966))))) (node (node (node (node (node (lf 548899) (lf 139650191573046) (lf 548899) (lf 548899)) (lf 15906218155) (lf 14832738507) (lf 68727060930661)) (node (lf 117110136348821) (lf 103915996995733) (lf 14967054535) (lf 140203773452495)) (node (lf 6375612447) (lf 138551150084252) (lf 139103053717709) (lf 141304359002353)) (node (lf 56628003282983) (lf 1468216364308684866) (lf 130307497435301) (lf 3162439))) (node (node (node (lf 630813) (lf 139651399532616) (lf 630813) (lf 630813)) (lf 7449600047) (lf 7449862223) (lf 139104127639757)) (node (lf 12282224791) (lf 101717107957911) (lf 729161) (lf 141303419363537)) (node (lf 2214846489) (lf 1144019320927797406) (lf 14967070879) (lf 3326217)) (node (lf 1035923583082487970) (lf 396360752573235208) (lf 131407143297191) (lf 3342701))) (node (node (node (lf 3422724115) (lf 138553901154406) (lf 3422724115) (lf 3422724115)) (lf 7583703085) (lf 62127843418185) (lf 62129856929895)) (node (lf 7969822190145161576584) (lf 3825655849) (lf 423388398255423514) (lf 1859763)) (node (lf 12013838499) (lf 15235342531) (lf 7181475939) (lf 3277077)) (node (lf 97318121808009) (lf 128107668906121) (lf 1080992019110461640) (lf 131951596797976))) (node (node (lf 29139004497941) (lf 12282405043) (lf 46734814781461) (lf 110620845065368920025317422)) (node (lf 6241361941) (lf 101717040758936) (lf 68725718605909) (lf 1153060608667254972)) (node (lf 95119098552483) (lf 125907571876035) (lf 15772442787) (lf 3195179)) (node (lf 95669055742114) (lf 129207314800843) (lf 129207851638955) (lf 109963242962996)))) (node (node (node (node (lf 1597603) (lf 1867876) (lf 1597603) (lf 1597603)) (lf 12684992677) (lf 15906513101) (lf 68727060930605)) (node (lf 1237015) (lf 101716973625493) (lf 14899937478) (lf 9372026984762097385646)) (node (lf 6375858207) (lf 8523341879) (lf 1135028616360984732) (lf 3162371)) (node (lf 56628540203047) (lf 127007486189767) (lf 1062975421309026468) (lf 3195211))) (node (node (node (lf 1679517) (lf 128657088397396) (lf 1679517) (lf 1679517)) (lf 16040468655) (lf 16040730831) (lf 132507057823917)) (node (lf 3246879176145877778452) (lf 105015642742935) (lf 14564368585) (lf 141303419314353)) (node (lf 270365) (lf 34088887451680) (lf 17114587295) (lf 3260685)) (node (lf 1384489) (lf 128106595147973) (lf 1071984270166769830) (lf 3252619))) (node (node (node (lf 10134659219) (lf 139653681234026) (lf 10134659219) (lf 10134659219)) (lf 132503030849709) (lf 114912858317001) (lf 69826572574823)) (node (lf 120407194837147) (lf 3825639465) (lf 122060556427466) (lf 8389492828)) (node (lf 15235080355) (lf 46734143692867) (lf 6913024067) (lf 3277079)) (node (lf 128105521160329) (lf 8560262138234951729288) (lf 1080992018976014504) (lf 100066832859176))) (node (node (lf 10182836931263069331474) (lf 12282388627) (lf 396363501956268052) (lf 132507192090831)) (node (lf 12684861595) (lf 4094074909) (lf 6241820749) (lf 8523726910)) (node (lf 125905692565667) (lf 117111747322053) (lf 59930162520101) (lf 3178801)) (node (lf 3288703019) (lf 1053962173398221003) (lf 1062978719843958954) (lf 128654940913716)))) (node (node (node (node (lf 145138219417609) (lf 2064508) (lf 145138219417609) (lf 145138219417609)) (lf 1433647) (lf 8707854109071898132676) (lf 110016824881924623630434348)) (node (lf 100615582834835) (lf 828761849185206420) (lf 14899789974) (lf 62129789829200)) (node (lf 14966595743) (lf 69823216672799) (lf 6376087583) (lf 3227907)) (node (lf 127004935774371) (lf 15503777987) (lf 60480052543526) (lf 3211601))) (node (node (node (lf 148439304618014) (lf 138553095848026) (lf 148439304618014) (lf 148439304618014)) (lf 12819226791) (lf 14966972615) (lf 139104127590573)) (node (lf 84122774184073) (lf 855785096552431766) (lf 119311240331416) (lf 8892402629997261095088)) (node (lf 10805805208) (lf 5033730115) (lf 6376005665) (lf 3211535)) (node (lf 252227970163589128) (lf 128107668906183) (lf 128108608659625) (lf 98966247473176))) (node (node (lf 12013723795) (lf 131953275027628) (lf 131955422773452) (lf 69826572574767)) (node (lf 119857371906203) (lf 466969) (lf 120960977551514) (lf 68726725247036)) (node (lf 1351717) (lf 46734412161093) (lf 15504023779) (lf 3277083)) (node (lf 8560118005452542083208) (lf 58829979623499) (lf 495455339820105802) (lf 125355600674856))) (node (node (lf 99516071190675) (lf 33538661834773) (lf 121510599237781) (lf 132507192058031)) (node (lf 12684861589) (lf 68723570810925) (lf 8389369885) (lf 141304358887615)) (node (lf 125906229469349) (lf 954875284611965122) (lf 55531914428452) (lf 3227955)) (node (lf 4094042157) (lf 5436448837) (lf 68727060930667) (lf 1490998)))) (node (node (node (node (lf 11275534473) (lf 126457259802696) (lf 11275534473) (lf 11275534473)) (lf 7449485359) (lf 6375989323) (lf 132507057873069)) (node (lf 12282175639) (lf 279253966913945638) (lf 5973385241) (lf 62129655382064)) (node (lf 12819095703) (lf 105015575691422) (lf 69825364451359) (lf 3350935)) (node (lf 127005338427555) (lf 44535120453701) (lf 131407277777095) (lf 3318163))) (node (node (node (lf 13825851550) (lf 138553766936676) (lf 13825851550) (lf 13825851550)) (lf 1450033) (lf 1712209) (lf 9298240007368015970476)) (node (lf 6789122479188201341064) (lf 31339772813353) (lf 423388948615282762) (lf 811091)) (node (lf 2886000675) (lf 13356277955) (lf 51682952740896) (lf 3326223)) (node (lf 101716705222823) (lf 128107132035269) (lf 132506789388489) (lf 116558433779736))) (node (node (lf 29138736029715) (lf 3557187603) (lf 6107586627) (lf 69826438324303)) (node (lf 1946378261) (lf 101717107875993) (lf 6241869901) (lf 140754468831452)) (node (lf 55528357437477) (lf 11953868503918762827842) (lf 15772475619) (lf 3211559)) (node (lf 96218878664867) (lf 120410416455883) (lf 131407546245323) (lf 138549740404776))) (node (node (lf 117110136283283) (lf 252230719546621972) (lf 990910679573102740) (lf 131407411994831)) (node (lf 1302559) (lf 139100905971869) (lf 139103053766869) (lf 140754603065534)) (node (lf 1026919682362613922) (lf 1026937276964864197) (lf 130307497681061) (lf 3178821)) (node (lf 7315365933) (lf 7315497029) (lf 59930565189709) (lf 126456051843126))))) (node (node (node (node (node (lf 141841429446674) (lf 1638472) (lf 141841429446674) (lf 141841429446674)) (lf 11879686309) (lf 15906480331) (lf 62129722662989)) (node (lf 810733705035423890) (lf 99517816152213) (lf 14967054487) (lf 140203773452463)) (node (lf 4228112411) (lf 1564735) (lf 139103053717661) (lf 17249059068)) (node (lf 56628540153895) (lf 13490512067) (lf 1062977070778040516) (lf 3211591))) (node (node (node (lf 630829) (lf 119860995244116) (lf 630829) (lf 630829)) (lf 11879702699) (lf 14027448523) (lf 139104127639725)) (node (lf 819742003801809042) (lf 105015777091735) (lf 5973286937) (lf 141303419347177)) (node (lf 270367) (lf 4228259873) (lf 140202699612367) (lf 3178765)) (node (lf 1035927981128999074) (lf 396360752573218824) (lf 1071984270166999238) (lf 3285391))) (node (node (node (lf 5570207763) (lf 139653412798566) (lf 5570207763) (lf 5570207763)) (lf 7583703081) (lf 7583965261) (lf 69826572574827)) (node (lf 7969822190145161560200) (lf 3825639465) (lf 122610379350219) (lf 1851570)) (node (lf 15235063971) (lf 15235375299) (lf 6778806339) (lf 3162391)) (node (lf 128105521160357) (lf 8560262142083443769540) (lf 1080992019110461608) (lf 138548666662936))) (node (node (lf 46731190542357) (lf 12148170915) (lf 51132995510293) (lf 110621361574202983892762670)) (node (lf 6241624093) (lf 101716906541208) (lf 51133398294557) (lf 2089087)) (node (lf 99517145063587) (lf 117111747289283) (lf 8634112179769926238370) (lf 3244331)) (node (lf 128654404575394) (lf 129207314768067) (lf 1071986469458690250) (lf 116560312827956)))) (node (node (node (node (lf 13020446866) (lf 1884262) (lf 13020446866) (lf 13020446866)) (lf 15906218149) (lf 14832738501) (lf 68726792429645)) (node (lf 30238650343447) (lf 103915996881045) (lf 122060287819926) (lf 9372022478413690945710)) (node (lf 10805829787) (lf 8523341871) (lf 1826911) (lf 3187075)) (node (lf 10846928735012546469922) (lf 15503794375) (lf 1062977070777794724) (lf 3244363))) (node (node (node (lf 1679533) (lf 131955623329876) (lf 1679533) (lf 1679533)) (lf 11745452199) (lf 13893198023) (lf 139104396091597)) (node (lf 3246879172297385738248) (lf 855785096552530086) (lf 14564368537) (lf 141303419117745)) (node (lf 270361) (lf 34088618950688) (lf 1144036915530023070) (lf 3293453)) (node (lf 26940786663461) (lf 110514274869385) (lf 1071983720075411622) (lf 3187075))) (node (node (node (lf 10403094675) (lf 138554572243056) (lf 10403094675) (lf 10403094675)) (lf 132503030849705) (lf 132505178595529) (lf 62129856897103)) (node (lf 120407060603027) (lf 3825639449) (lf 999920078253801626) (lf 8389492796)) (node (lf 12013887651) (lf 46734412128323) (lf 6913024035) (lf 3162395)) (node (lf 6789194545579406164104) (lf 8560262142083443769480) (lf 1925227) (lf 1376296))) (node (node (lf 10182981046451145187346) (lf 819754100241744018) (lf 414377900465750036) (lf 132507192090799)) (node (lf 14832345243) (lf 8389107765) (lf 8389369941) (lf 8523595838)) (node (lf 125906229436579) (lf 125907840344261) (lf 55531981545509) (lf 3244337)) (node (lf 3020251173) (lf 5167996997) (lf 1071985919098699946) (lf 131953475846196)))) (node (node (node (node (lf 145140366901257) (lf 2080894) (lf 145140366901257) (lf 145140366901257)) (lf 3288719403) (lf 1695823) (lf 132507057873125)) (node (lf 10268893331) (lf 846776247694688404) (lf 1777753) (lf 62129789829168)) (node (lf 10671579287) (lf 11732696719070564040734) (lf 8523604047) (lf 3260675)) (node (lf 100617059377319) (lf 15503843527) (lf 56631426072614) (lf 3244369))) (node (node (node (lf 1433759) (lf 126459138850916) (lf 1433759) (lf 1433759)) (lf 16040452263) (lf 16040714439) (lf 9298240007368016167116)) (node (lf 101715094462613) (lf 855784546461073558) (lf 1794139) (lf 9445818464107209818288)) (node (lf 1335331) (lf 5033746499) (lf 51683221241936) (lf 3244303)) (node (lf 252227970163572744) (lf 119310502125705) (lf 132506789404873) (lf 100065759117336))) (node (node (lf 12013756563) (lf 1466419) (lf 6107603027) (lf 69826438324327)) (node (lf 119857237680274) (lf 3825541145) (lf 122060489179290) (lf 141304224653533)) (node (lf 55528088969251) (lf 55530505183301) (lf 15772459235) (lf 3178789)) (node (lf 8560118009301034123400) (lf 58829979607107) (lf 495455339820105770) (lf 126455112319016))) (node (node (lf 117108257235091) (lf 29140480991253) (lf 119311307415701) (lf 140203907735759)) (node (lf 14832345237) (lf 68723570810909) (lf 68725718556749) (lf 141304358756543)) (node (lf 125906229502117) (lf 1026932878649893058) (lf 128108474425541) (lf 3277117)) (node (lf 7315267629) (lf 6241787981) (lf 62129722712141) (lf 109963377180726)))) (node (node (node (node (lf 13423018121) (lf 128656283091016) (lf 13423018121) (lf 13423018121)) (lf 3154468903) (lf 7449731147) (lf 139104127639781)) (node (lf 100615985488019) (lf 279253966913945622) (lf 5973385289) (lf 141303419363565)) (node (lf 14966579351) (lf 139650796011694) (lf 12913288357382577569822) (lf 3178761)) (node (lf 127005875298467) (lf 44535120453641) (lf 131407277777063) (lf 3178861))) (node (node (node (lf 1204243) (lf 139653278580836) (lf 1204243) (lf 1204243)) (lf 3288719401) (lf 5436465225) (lf 9298226494919463764140)) (node (lf 7969714099905612644488) (lf 3825655861) (lf 423388948615282714) (lf 811059)) (node (lf 3422871587) (lf 13624713411) (lf 50583441113120) (lf 3178773)) (node (lf 128104984289447) (lf 128107668906181) (lf 132506789388457) (lf 125354526933016))) (node (node (lf 46730922074131) (lf 3691405347) (lf 6107586579) (lf 69826438324271)) (node (lf 4093911069) (lf 101716973658265) (lf 8389369947) (lf 140754468831420)) (node (lf 55528894308389) (lf 11953940561512800755778) (lf 15504007363) (lf 3227943)) (node (lf 129204361732267) (lf 120410282221763) (lf 130307900334283) (lf 139649252048936))) (node (node (lf 99516339658901) (lf 270246767524872212) (lf 120960776315028) (lf 131407411994799)) (node (lf 2214846491) (lf 103915929829532) (lf 121510733455517) (lf 140754602934462)) (node (lf 1026919682631049378) (lf 1630279) (lf 130307766132933) (lf 3195205)) (node (lf 11879686315) (lf 7315628109) (lf 59930565189677) (lf 128655075131446))))))
set_option maxRecDepth 524288 in
private def p2388763 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xd21b0c3a5074e0ccc1b04a5589ea0bdc3684a538d9e1b3417b82f509e600a2528c22504460a7218ac3150a321bba527c2f70da2039413d472f80521e743974a4d8d7a15c2525c5f50d9d292625a8490904f137c41347118e22001a3c0c79d0f01291e174805b04f51dfe3d8877e948b17cc4164a43809e03ac0454a418cf61c0a51fc64311b128f60c5854f0b2921de2258877006928ee1c3848c9473148c3814a3789be271251ac2e90d9d28ce486882c9207137c36646398c5a240a31bc637005e18e23c2c7af0f0928c62a1864d0b2928be0cd82ae945b067c15b4a2b805a00ac31d4a2989a213341088a2781da0c8644e8030863f0c8401b831e944b13d436880df0a71288e09780ac9443141c2828030943f00b401782fe943b04841914a1b889219142fa869494330a5414880f5011110362068452942f150c3d44a1584ae1b1a509c49908ae2652508c20905fd283e12c87f4941b0c6c29686fe9417047424a4a098a86151442047338f5e1cca503c33f07d5281607a863094070b0c14f4a018e161bea4ffc2470d3921a6256886893fb152c32b89a293f7096415f829e85570aac36349f98016014c4c349cd89b227324fbc05701a527d606984d693e7155446949f186b211c24f7c64d122d27b618386ec93d7057c13e49e98e0a19c437d49e784de1b1a4f2c5131229278e0ca85a893c311241d049df84d21b1a4eec5bd11f9276e28986ea93b315540ba85b50b15275e2da85868e6f1cdc01a49d58b62161a4e9c5530d8527463148982939f195c37549cd825e14fa4e5c5f109b21b324e4c6050ae1271e38386b6938b181436649c384d61b1a4e0c6450a96164a4dfc449094a14da4dec25904f1264e1bf89929377016c4d749b980fa0a5a4dbc1750b9526d604e8922936712a44cc49b185c2020c17249af869612024d6c99d0d8d26ae0af88ae935317ac2f3815103c9269e2f88570934b01a413e49a3830e16524a5c4a3129526862ae85e6933f0274062499d8012002c2b3499b868a0d041e54999825e14e24a9c54512a5265e1238696932b0d6423449938c86164a4c8c6470dd5263e2a285f30ae526360cf85ae9317136c2354989825e24224c3c3eb09ad2616026849493071c1436f4981825e0cb24bfc7050db925f62a2857292f7159c36349798cae164a4bbc4490d2925d6224869c92e7195c2ca435786ae15c24b8c50f099925be2fd86ce92db13bc369496b88b2116c43d49698a8a17f41ad857092cf151444b4965800e1d74388c7b10e21258e097833092c3019409580ac910b04b43b5c88500691c763b583d90e3a1e424afc1f903e60cc24aec5db0bae0fcc1ec495b8bf621aa4acc657122d255e093830b065d255609780b092a717cc3d449518b76169a393c7270051253e17486d08e1f13bc366470d8e1e1c324a6c5fb0d99252e034846a929317c4366494785de1b424a2c06904f5250e2fa86cc8f530d642b84665806a199439d879d0f510c0e19f840306f50c06181802b0601250637086df127f141c318493d80aa029a49dc19b03ad24e620684090b0d24de33a819d0b5124d644e83e892370e5c48d4933881e0dd2498c00d072a24be2d385ab0cea068a496c40f06f524ae2aa858a9253004c059492789ae133424a80530a06034a1d8c49107621252444c503111124961c685a6924712bc2494921871e124a48fc1930565247632186ec923719cc2d34919841a00c248bc30d0dd9245618686ee9227091c0db491182ea16fc2c4490f85d209fa486c5570d8d242e0ba85bf0aae185c2c4441b8832106a3cdc7af0f351cf601a871d0e792426224853c920f1b042364905867a0e62481c62b0061240633086ea91ff145c37848fd86e2161a318c62f0c6123ee32688f98a86164a47bc5430b2d23d629586850df523ce1c785a691e3198c37648ef846a00f2476c37f0b2523ae28b853d0837106c37546318c6200c23a7c7af0e9d23a628786ee91cf1bbc21286ec91cb148c26847518f621d42471c28f0b1923862a5859491bf0dcc01848dd86ce11ea46dc6350061236628786ea91af19c437e48d5872a1252469c2650d8d234628986ee919f149424a48cd8a461bfa465c37f0929232632686ec918f148c24a48c589be1b42461c3830b251d7e3d6875e9183095c36148bf871e22d245ec61f0dbd22ee1c785aa8f131eb43c448b98a961b0a45bc6570dd922d625684929167103c01848b186b215d2457c5430ae52276202889c842f085c0ed48ad8b161624208862d006122ae2c5858908220dd2450c437114122a62a285f30bad229e33485ee914b055414b48a38a8a17ec2ea48a1847200f244fc5450bb5227620386dc9137156c36348998cee1c1437d48978be615c244ac05b08d5224e0aa858c9123061c14e488f892e1232446c55d0d8d222e031846a90f3001c0b08878911314040184887880e00c2442c7350e2700a438987289107066411d48818c8a1652386c70d000d21fe2b183e70bd921f6035887b800e21e6014870d0f5e1c9a43bc7330f5e1e4a43ac6270c4a00c2439c3e510e3149c266486f8d8a2172436c60510d70bbc3674869871e1232433c18b031a219600380350e221ec439a48638e6a00d2430c341067e179a42fc09d092521760cd85aa90b7020c240485985a61f3242bc2c305961f8242ac0eb0061) (q (ReplayFast.packedGroup 6 0x3e448c4bd1843e04f40ed4bcf82ea16225e6c2470d352f2e179812906612f262b98bc78d7e09e25e2c3ef06b92f0e0ba86230c420a4414a80f5006121e60ac887895e715745794bc185ea18443674bbb8a92096c3614bb98a8619342c9864d0dd610845dd86ed177204342a186050e7a1e2c2b88421177f0ccc1c24bbd8e262eca5ddc64d0a86181434a839d0ae12ee61108a30976f14ac3428702976b045c0534bb3884204344314bb1853e08841504baf80ba097413d48df88fe120407c88de9103152c4404a9f8d8a2a7a5d6c36d16e5146e28d8900975719a42d44ba986e627525d3c51b0dd52e9622b84be974701340434ba180d202b25cfc2c912892e761d6833d06ed2e6e37589910c9a21025ccc34b00b611b25cbc6550dd9236e31988da92f3152c4bc48f38aaa23ca5cac4e308d12e4e279860b0d992e465128ad50e4d2e3e30686ce971b0b44097832e9717153c0c1859485570e3c2aa85b30b560aac24a4b8988f62e1e19f8b8588060dda5c1c4d117032d0c2414b7f8e461caa5bec12f00dd2dee29b81050a7d2de622383fd0d292dde22b846896eb09ec02d848296e712b423d4b71808202425b7c543108d2db6257847e836b086c0da4b6b89fa11fa5b4c4ad08fd2d9e2568b2c96cb0dc42404b63830228c25b0c5e716bf1b5c2664b5d8a8223b25adc42908a92d6654a84d4968f2d1c2664b578c2e161a3a1c74300dd2d56223853696a709b43634b5186fe26d25a7c5b10aaa18a42c44445888a17dc34a4b4d84d62d2e2b286c6969309ac44d4b47823613521fbc53d07ee14e25a2c1a10b5d2d0e075804f010d23ce2d988f29683187c3714b3f87fe1c4a59ec61f0b192cee308877496731004229482789de209a59bc0f3018d2cd6415864d105d2cce2a1857495ab13cc56a4b31887e14f2597c3710b1d2cb61b8847a8837145c20d4b2b8fde19343f54b298dc21b7c31a8888964f126c399886315e22c7c235846906b60d4c39380610e210e8e1ac83a2964b16dc4794b238a92151c3884b2195e2252c58fc45908b61c4258ec5570b112c6e0a481e4963309ac136800e962f02744904b1596221254589c52100792486258892096230e5c01e4b0f86b211b2586c21d044606c21a7c49b069d2c2e39988630e4e2bc41ad8470869f1ccc39b88630e4e2bc41a787151117116c445434f88b20d3c2344ab7853e294455b80908837106c29b4b09830225ca583c56503c217a2582c06b04f52bf62aa861715f92c0e2ab86230b192c0600983a695ff155457ec5b10b112bee1ca85ae95f3181c223869495ef15142fe85d6958b151432f8ac494531b8451486dc95eb10c45034af38cd2169a578c4f109da1c4a232c27d0d7a11942ba4aef89b6115c4a54aed88b2116c3864aeb89da2b52574c45f0e292b9e22486470d292b960af89bb8aea26ec13e4ae3895e2b8604e849095bf154456ec45d0d8521960c2818310c92b6e257847a95b31c9c56bc4dd15ab110c29b4ad39272114a568c24706552b3e04e82b0959b056c13c4acb8c3e2b2c51086dc959718d42ab86df041a080c2c685e90bda0dac21989348dcb0ba43724ac9848e25d2563c42908a52b162b988630bfa1c4a561c6c505612b062a286c2957f01bc38b8744957b150c2a2880f0cf6204255dc35f000e1e0a55cc6ef102d2ade3a58736956b13b4559c35b08d11f3616982cb0f950b163e682c5059a1f823e6c7cb057e1f32558c1df0bd52abe2958aad8a5a00f2555c44708821daa554c3bb077e1ad2553c63900620dcc2c64aa5846608dc0a9419d833a16ba551ca590bcd2a8601d8431153f17bc3ce81e4953b16dc2d34a9b8f8a27fc3d949738a9625ca549ca93153321342fd883e952f19142ea4a958236034a549c84d151620fa548ca09151f17ec2b84a8d922a1fd2545c5450ae129de53b88490bf620ea544c565150f099c3634a858d421a9c2f34a838ac61b1a540c4a509521eea53fc363079129f62af85a694f7099c3638147052129e6149829904ce05ea53bc5f50c0a20e253ac0d309a929ce25487be94e300340a783e90bdd29be52d850b08f5296e24080f708f524c605182b08f6307fc2f447a7801209a43d347af805a034a3d6c5e90b1a1dee0a1877a8f4f01f43d0c295052608340bd479d8bce08142f7478d825e0b44198477b840205e2160c2c111211dd60ae88ae8ee7157c49840298ef600a2003c77b000d1c963bd8724806b1e7401a47198f3a1c62396c7a70e591c6e3d3871a8e2f1e9c38b47318f5a1cc238ac7ad0e291d663d687588e971eb43a547438f5a1d0a391c7ad0e45098e3d882628ecb1ec43d047638f621e323a3c7b10ec91d063d887408e771ebc3b147398f5e1d1a131c77304c51cc63ba8262806b1cec01a472d8e7200d2014c73100511cae39580288e371cb401440078e36001a38cc719000d1c5e38b80068e2b1c5400349ad80ae26b2516c55714b525861648960926f09ac51648a78ac224da10bc55d114d07b60f68216940f100c5034a6d825e0b241964a6b87ca1332534c3e50bd9299e1cb85ae94cb0f942f34a638d6610b435d4a6187ca157433e85e694bf0f9421d4a53871e125239ac11709291ca652a865d006a1cd43d8872914a6180c300802894bb0dbc2c74a5b8c42179c201858694b3186c30e803094af21d436f47338e66) (ReplayFast.packedGroup 6 0x2ce26a0c67f0d0619bc3f587f317721fba69fc1ff04a534f60938aaa9a77028406880589a7306842d44d378dde1bac25e8225083e1992547c545151d34d620283ea9a6720340af87ce9a63047418e4d2f89ae133407780d29a5b00ac2864d2b902618144064d2980a6034a4f0c6ff17aa1bea24cc35909322782693c45902b221f2692c42708021152691c40f0a1933960cb82ae818704c409980f10036030a64dc319193532be29586810df5326e34186fc990308e43444bd5823a22825d4c23700792a462e78a90926317fc5ea490784da24c2251c4a3120d29c63628a70959b151465742c7858e2b32315c62b17512bae24c8aea954310e45504bc58cea326a0cec56103390cd619a8bc4963708bc58d457b885e339216bc57b05ad31e60a78c808287050c63c4bb580a62ed2492c92500793486278846a97332e642c64d1f801205bc50c4d1d8e121b72442c1271109346e29184cc81bf041406f405d80ba09f268cca070999345e132809d05b60aca68ac5171201344e04182df0529323e1868c8e9a230d0c54f4777828605ea17cc77705f123b647683c89a1f020c14b4d0d811a231a685c4b308fd34260c982ae9a0f2bc42344d0589be26ca10dc32d0662086c1244d038f0a0e12680c26511192936526846899c3095c44647ab8a923382333c7ab0ccd33fe2248cfd8be61a524b2c965031d33ee33186ed044233aa67cc5430ae133de005808699eb07dc0fe833099e70ffc1fc853e99e307d41244b318a2e2cc2677c51919db0c443774ceb8a8616525d0c12f05aa2e82674c14102f5339e304872699cb0d0c1cc4ce38c321b72670c1390ae5337e070832c946b17c451a4cdd85e613e627c86d099b70b0c1514c89848232225f7cbef06bd336630686cf03ea1a5a66bc16f052d335618788f09227004c1688912827f04fc36144198832109434a4cd387ce133242ec5b510b933461238330999f0f4c2664ccd8dde1bac393830f0622304a4a2c295009a2862483c2cf128a01a44834ccb868a0e62664c1f70655070615b81c10561331e05182b6998b016c6184cc38c1e1b32274c4e90d9933060518494997f17ec2b94cbd8f2a112a65dc4e50d9932e62778942996f0d041bd4cb586820dda16bc341190d02be16b8013015d27ae16689ea9967020c23f4cb184ca1fd2657c5f30ba932b624f8994970b21845c24cab8fea205c4fe881099530acc62482b0994f002c0444ca3852a0a4407a8ca2994b099c2ad8295052216242c580f50822328e10880308f571cf43d54b9784362e5a650c55b0b19327e29280d109a12ba620980f9006121de22e8ae8820f144c24d89db08d20d6c1ac8ba50dde106c29b8107044a21da64ec87505fa1b8264dc5b9193306642d44ad58c1e0d5a06fcad50a6e14e421f80df0ed5325e36885330659325637688e7020a08744314c9384d21574133800f04ca2a7c203833f0686169c2d781a313b216e43204c9181060a4a5e3c0290f4a184a2b6c56d178d323e12c82bb0539323609684f10a71322e1df8932991309143b54b2180d204bc6388c6901662c843908018990f10441bb4c85896602fa641c40307d1320610181e498ff082412a4c7d859609ea4c0c2d5130131ee07680d298f308040f249bd893611aa15fc2bf137931de2ae867b0b5d31d62ae85ae90f30d6c1a98878948f1b8c523848298e708844f8487b8a8631cc43d8b0d18e921ee457877510f531d64328863036207dc3894b0d830a2c342ca4c7382ba21ee0ab887a98e3056412d827c98cb06046324c6f8cf61bf2636c61118d70bc43674bf18aba2fc2094c727003204a40594c6985d6058413f4c678a4a0e6424a4c65848605740d84c63813a2b8424a84b1073113ae17984eb0da1318605282b698bf1394234423d887a08f435a4c5d84822aaa62dc3110ed531661778a6c98af1c1437f4c558cda179a629c4cd0872179a628c6810a4e1c0a082c103020a1bba627c2ad09293136115825498971c0c35086fe989308d40d24c4784ba1b0a622c2af056e02741734c4184423102621c13f027209e2620c21906552cf62ab8b3c987f098422d86c2987b04bc4d98c3b8a7e10642254c3986a611a261bca35052d30d627286d0986715043634c3188ae13942354c2f848e30b6224869a959b0bac5664c2b85d609e4614c1f30655309e1768c25825a0cb2611c66b0e1530862578480983f16e42d44c1d96fe005260dc4210b2530662778946982f0bbc1954b0585da2c124f8c71117651b5630286d4894312844f84c15963e218a609c65d0e6530461fd86cc981f010c0644b8f85ea2e3a606c4ad08f91dde38d8776981713dc3664c09866a0f62603c4ef138923fe32988fe980b0cbc06f832a980712c42484c0180d611aa5ffc69b064e14fa5fec6530a2e1baa5fdc24114a21a5a5eccbd909a12fe60b082eb04f12fde2878a8c97eb0c3414e4bef97de1b325f9c56f08d92fc63348b2497df1b0c2b5846897db04ac29f4beb8cee14ac37d4be982be15ca3abcaed0eae058a5f3c5470a921c325f2c24717c7061c0d84be18c9a1a5a5efc0c7018604440984b5b8c32179a1e6c3cd16b60f425eec11909ad2f6e1ad835310f52f6621884d497af184417886d497ab05844be46218c4618840184bd385f60bf401848b38dbe1b7417d82fd1165246636f86dd0b12))) (q (ReplayFast.packedGroup 6 0x38d63d78e0f9c16046453b84cd08060cfc71a489785861fe23d7c3031c361ebc19183031c3621c401e47af806e0c0c26a88970f5e0efc53a84931a5203b4371489786060c9426a84cd1c76225a53bc04f07b9225e11a82390696383c504889714ee15c438788289c1f00dc3d78a75069616bc2dd86c50abe32dc007802f1c72013c0bd82971c1d38ee11582391c760d2c35b83070dee388a44bc83d1096225c42747af86f20df400587ae9c770ef4204837c9c7300b4017830494eb0eb419e8378864b0c946ad803d046208e453a855b0bd2281c26683070a46143c55c4e2b94ee38ac41e4a7594ea159471b4a75806e29d400680091c16034c1ee802d1c6b38c41bb4e2b909617cc4274b59907e21344b3885094eb00340048a750aee0dec181802d16b2133253ac3251c560eb41df8a750b0616cc2e08e35140e38dc01e81211c6e00f408e848e973f20245cf87b89c6f08e411885e89c6b0c1c266850f024200f4477823102a6095c133826b0a461bbc3ef87f3059a1f7c4238891100929d6006837b060600b453a4e33893620ca715c00d06ea00b42018a7594ea386e090811909a529d60048a74864b386c19283bf007200245ec847f07bb03ac069432587ba38ac01c803b16920c92715c039001a00241bb802d01a62f621eece1b0072002429384cd17b20f7421780d301d638ac718c3bf08fd38ae00683770ab638ac23f4e2f8b5e052c3634e2b918e1b1c257826b1279386e0068e2b07ba10bc2188e1b06e938b6322854b134538ae2908039099f003400484cf01a600b41ba8e29877e389e1d6848c9c4b13bc4144e238a1e1bbc5494e218aea2a443f6815f0fb12a4e54988529c3f1bb470ec8390cae20da504ca091072152c41b4e1b877e123270cc5610d8d385e2a2857494371fdc40087ff14361ff270ac7f10fde1fb465c87e69c2709644484e0f9c1e384453b886a9c23213c42589671079383e3f787ed12ce1fa2092c03107c22a8a085c1250a72042c0584e0d830a196c2ca4d279162222c2388d2708d1382e5ec8a0709a9382627e8b290dba187c46d80ed01ea381e5ec84d5140e120a702c6b70d62089c0ff85bf04a5380e2df8d869c0336bc3634dff84d2003a6fec6c5052937562aa81951ba937ee2aa85a70b5e16d40d14df9814212526fbc4af196537d62578def010611fc2078a2117a630760b882988ef304b40978c1c862f1de418b4d3d9a7a0cba6f9c097092937c62aa85b50b512b461698ad09bdf020c6104db7871e36da6f6c0ed01a937ae18183ca9bb336e42d74d9f8e0a367a6ebc4df128d366e2aa8d9a9a9702541734aad8db203ea2d2c5a514cf14ac53386f70de62ab4296852b1a9606846ec86c504d6375a6ecc1a1056e3764245819c9a9709b401e81a1198d299e6a585a50a561a1c55645a58b4a299c6f545a59982169418c831b16211696660826d0e0616946634a6794ce1c0c6da89371bba1252533c31906361bd45338b11001e157c6f082ad0b5d37ae47a8d4d0dfd37a6135800e9aab12b46aa4de7832e0ada6f2c31b0079021e2408a5b010d378e0cb82b490df16ec1c4886e9bb733042968dda9bc300f41c88db29bbf17d4435409f8636027c15b4c1f8ce2307a6eec395001d36d60528db49bb73304295803c9bb331846638db51b72375e57d800e98c30c6c630485d8aaa21726eac5b50b55374e45f80a31b71374643484ad085629fa6e7c22b0d6d37362f989969b9719fc33e803c9b9319cc33a803c8eb31d643954dc78a5a02942d284949b8b0f9c6b64dc384ca0b645174a67833e158401e868514cd370613282d91b5536fe0d08b11092936f602080929b77075c0ea820704a9339613282d919c936e62b0855f001d36de2dd85ac9b6b1a14343803c9b672abc24a498b8936262a6d8c14b028a074a6d7c2691b5b099c0074c138cbe304a6d5c19b0565325627284c2982f1ab43538212967f0bbc60b832d10d6251c0fb8c9501c22cfa651c2d904ca328a3dbc2d505861eda6d4c2d50f85367e4a08d9f1b4f1b7c36e850517a536960b4858a971b091c5c64da382ce0a426d0c6e10dba367e3178bd29b3b194c5d341e383c600f26cdc5b31249366614889b1052d199637688e70cc933260fe8cc8985307e46144d978cda3656337803c90cf01dc685445988b2116c4334d9382c222bc0fe82789b2316dc339838d0b59267e16e899e9b1f18642f54d8d89fe13ec0184cbf8a8a32fa6c5c2dd159d362610782968823104420984829b0f05d45e7858b0822328a6c2c20d01f20c126c1c211041e0a626a5c6fd0df623d40908d4a9b0321d42f44d7f891a125425880a697ab0acc2d58bd50b5135f62198d7b89ae231c2668d7981de34a26bbc4911aeb01340534d73846e068a6b8c4fb09a935be18686f09adb17b42f3823303c935a62f38d690bd535ae3358aa30bd61bf46b4c5651acf08c40f24d658a02140c6b1cbd314ad327664e86dc965b0dc459685870b16296c209820f00613586217834307d122ee2dd88ba9abf05a45524d5d8d0e1c0a083c9db09b6115c32681069a53045c6944d5b8242353a6acc5b10b51355e2d985a89aab0e2c2464d538cae1fb26a8c077012e03026a7c11909a1353618d8d4b863200f2607c2450655042626184bd0212303a6a4c6770df5351e12686b69a8b02840074d43884e) (q (ReplayFast.packedGroup 6 0xde62198a068377080c14b41a7818e069c73c897f1a36386c2e1802d08060de473f84d51d422d1c3718a9500a627dc5b582e9143e06ec25788170f721fd43db812f061a0cb268dce8b1d3e0eb41df81a71cf2338c37186a11d1a0db45b58bd301ea0bfc58383bc938f0c343fa43bd89260136026800e83cb15940f185e8834f346c745834b034e103c49684791b1a0ddc70d83bd0b6e07944e386431d2617846ff8e9a9d273a4c00780d109ae143c7544e938aca07842f649c78e0e1adc0ff8207041217a436282971d3507963838d970d6e07fc12685eb07ca00f20d3cd1b1d16069c70d85c3005a00bc2018e7f09aa2d1c54a80091b2e17ac0f2803b049e271a6a5c0cd01a23a5a2f2c2b7055e352c00741a79d163a7c1d683bf034e2d1c181847f0a4a13440758d29091d069e7458d971d163a7c2db8d1b1d5a0efc0638eaf06da11fc75083e51d4e15942f28e93007a069c018824d04753abe18184cd0a1e166a756ce8b1d3e0eb41df8eab96323a8a754c6eb102d3a9e2f481e31d4a077c01e4ea59d2200c274bce9700613a8e24986c7014615940074ea1899a3a3c26a4e9f970e172433489a09d3b2c6c15b4e9b901a34cc599880e9d33134442a804f1d2f2c1c0074e9594ee0a5a749c02d06f611fc748c07b001d283e50787e29d173a0c73c8e751d160efc1d68e791d1a382c5b58e8f823629da746ce791d0d3a2e7418e791cea143c68d80c7170e0ddc26a802d0dc62a546948a1f009e015c0dd859b951a205a0ddc59b0b920b6471a81bb0569166e363859b056d3a26287834b15220d2c5494e8786f60c0c26a802d1a52124a741c34b1d052a463758811101a195c54888449d0b12944034e83902a203454788109ceb133473a83029d03136473e4e7f970e0ddc20784cc9cfb39bc40a4e7b82be1fc273cc4fd125939de2938529007939d62668e5f1ce700e45034d1b9a3639c61df83ad1541346e5c38377081e346a737c80d129a2042736ce6d0c9a191c4204e6d9086195c4244e65846208ac1094e45907e21444e488529c3716fc2e183769c2721043ec8e130ffd322e36285651c452c4e01e8d9707ca17aa52fc5270d02297a55cc66b0bd12a86291848c94d3047401e46f98e122ca2192c5231915031e19280c70aee2ae471b86f9001a2a845c246f99572031c2bb8e370df2048458946f98df22ae40638577064a322c23c84731b1a0c7c71b8e6514d2391237ccab9018e15dc1928e1b098e1be42f34dff8d8e2a246ff4e1b9572031c2bb8e37064a1b1c5c28c8b08e63634248811d00aa29a40074b8580160f9c5c24ab99cda2ae470d4e6d8a46386a735ce510d99389e32185ae9c37389c19f8e1b0649398607b80f9052d38d616c8e349c4f0c9406385771c4e39642c18d8d09fa13fc730831d007608c41158a070426135c18089df01a5389e1928c8b9266322c7134e69846208ac4a782129ccf0b6c71a4e65969a398a534c1e1007a15945344e63823a0464007826d00b1316640a87b918b21f8a711c059001d031e06383251cc6048426385211c23395c01e4a759c561b3470840c786960c1c063832514ea13f47118e629b9f08e46e74e63864a29d42078b9d08e6123265bc48f02a334a426b40c78a460c94063800b067e2e12063ca751cc20c946c684fd08e611e427f840f06ee0f0465b8e6309b20c1c18e81311cb2031c0a88a010d0a10cc4ce8b8482a316dc33b85670df605440a386ad04260ba436889810f8d398e01e8e618072046450384d69cb32c643634cb7864a29d427e84ff007600dc11c8a0709ae034c37d89ad0b6e1c2a53ac325081e0c0c53a892d196e0df400583bf0f5e135c2918e59063d397615486c69cb31b1c15484929c37002c5c2c4d70f5f03bc08c80d2864b1ebc5c285771c6e0c9470d8aa19542048401e4e1b8f5e2e142bb8e37196b353c535ca6b00792f667268e5906e92e1672e83250f5e386c6ad8e5f196a002c01e8bd9087229dc7188b84996b0c943d78e1b1ab632d41b1800e996b2e1c26a80d3005a00ac65a8d6c9cb721cc01e4b85970a396c1bb4e5f899a13445c38a771c61397619287af1c3608e472b8861170a003c1df83ad08fe013445a4e1b8606386c72b803d099a2a8421c8cb71cb700bc6b44e59805e35b272bc239156235a24dcc2691371395645b880e9c9f212c401884513fa1f7265cc853109a20cc65c88509957203c65587ce9c9b100c19f83749c871244721848c9c2b203c32688128f5f39343d785771c9e0c7c191803b140e385437184d501da2d4c0694e159c9e0c9418f87af0aee38541b58b53001d392610980309c2b39547278e490a1e3934191822b047200ec20487070d6e385442588531322213a70ac3071c2a0b2c40b8b3f1c29395672787af0aee234c18f4ab98a1e2ae2729c265128a0aca55cc3071571394640885f51025393e2918e489c9b00e45038e1a818f02fc15380c69c9700ec18e4e498f5e15dc1928e0f8d8e13442668057067e003a3d7c7af1ab60c1c7078e0b0dba29dc5b583bf170e133428786f71571391e6ee84929c6b099414a4d339a661f8a6a9cd530fd5383e71a87af060e0d2c7118e0e9c8b1244246803d1c87028c1c8800e9c83028c0074e3f9096195c42249c78812271a71ac5231c6938f6408880d12ce204a71dc2df052510261de840908a5) (ReplayFast.packedGroup 6 0xdee291807b067e0d041bd834b1d52272403d833f168e0d041bd84d500162a54754802b067a3a242dc870718a600ec33a84091cb13aa628784d30352205a269c50f0b62134a751c7ed105a2e843e14e7b8dd61bbc32b8de890b30b0c42c4c53807a094c6294e598d6e08a42d74c53885610e435b437b968e314c1bd4e498e6629543934e1f832208ea70cc7d70cae1f62707c30d0ffd382e73d87dc9bd30c343fe414b829620ba668c84919a21f626cac7fb061a387a6a0ce1d0dd5346667d876a824b19ac0924cb98bce0ef43464c97809a32a22bbcea11c16281c192c03914ed052e277884e818f13bc422407b80f615dc0638c9709fa24cc2d985c10b7a0c9427e84d90696205c40988090f9e203c24d864d08d21af472c814a864b031c64b84fd0649325e03d80c70aee13647008b00962b253c40a4b018b0620522cdc2691a81160e36883bf85de1f8a0a5c9a30fe9031e03d83bf02961b7406385b10e11031e1df80c702961b8c70580ed1a52205c408880f0cae1bac4bc850f1195031e063807b0b620efc68e814a899f204c3e787f5061a2b42063c07b077e052c06385bf1a39031e36e86e3099e0ba42c18577018e172c3508a850bd2100c726820317a62a9c58d80ed01ea13445b588170fc612bc24382e70f720ad44e38a6c899f16f4384414b877e01ec0a5859b0b6216fc2678caa8bc7273c40844cf877e01ec2cd85b10b7e16f42f1814b018e0d2c2678b151022201c3e78815101e205c3f184a50cae1bac2878ae30f722c042988946962b01ec2bb88d2899f133c552c50f09a7286c40b44cf86ea00b472684cf09a634a44fb8495056e0e6401d81a49487143c50dc6eb0fbf204432b880e8b37178c0a583bf00f6290c3ef8b150b0615dc2cd85b51436205a2cdc8170b3637dc1728a8d0a1e2a9414a84771aed2c563ef8cb9109a39342664a1b9cda2054376830d14352a961338e0e909b143c0d4c1a910211f7e2d985c10fbe39b446c8e288fbf214442688470fbe38b44024a438bc6052c1df807b0aee031c5218aa50b962c5458c81c0954b15dc0638aa5162b028c6f44aa5954a2c525eccb19056d290e2d98a431c512a9649b81a1001e09b415b4a438a1e386c40b4759902225cc40746a3902a19b627788088bc7052c01c8a07168d06a64c88812829706a403d857718a60efc5ec814a83533a8c03d85770cda314c1b983bf0296160c20485bf0b6200dc0d48b470e0e1d6435185e314860344552800f0602099c0a94bd988123654383875894c3033c26847599c0a17a2336c07b029616f42bb8e4d17b2179c2f6866d168e078a0a5c07b0aee160c1df8e191d46052c2da8a610b661d6468c859b902a1f343f188170fea166c177830d192d34666d78d98954b352c06685e31c91132e4e386ec82970efc7518e1900f6160c2bb8ea90b962a941b98c53029503a607489f6829734641cc8eb10d8e36bc0a5805100aa00f426589230265052e137803d029e052c0f2822d04260f0401884af1d67020423f4eb1873234642688a7708fe12bc5da849498a70f946294ead9c2a1baa754c3bf1c52143c40b8e151d513a8e03d85771cb137a66f486c69d3f0b2c59f44cb877a132c07d803103be092c1094e9984ca0b641484e9790123a3640a8e8b98321f8a3acce4d168e1d62552ce4d06ea2f642f385ed077a00b40048aa500721a3270cc30100f615dc7004d1980723a7c521c52509a10efe03d85771c321b8c1df8d19148603b44fb86c6973f210c45c88489487134426a8527140d0efe291887300f6386437182e90aee031c2688a41099a03b42018d2900622f4c74d803d021e1b1c12b83bf1ce10f0600f82e3039d0efe1df83c106e2290c3f180bf173d3a1e34d81f70d2939e606680309ce30e644634d198a5200e468c4e45807a033c74d80309c33386406388cd8e16233270cce190cd6031c51c4e19818e3a326e5c2e1017935066d682e096df033c00747599c9a0dee1de803c834f1d640b140e588da0394234419d848e1f52062c03d033a003a03dc07b1cf2069c36e870900f639e41bd8b4706062e1c1df8b6b00b600e450383e10dc60ba41e08bd30a52134474c810f022e2d0c2f087e3018a1b1c15c825704f524b636381c10aca01321bdc07b1cf2069c1bd85c5077e0eb449686dd1cbe148c384437b9d16069c1bd8dcb0b992ac617287a0954b034c0f1843909a50ef62f382330bd901ee7568525034e386474b837b0b8a3ab4738837b0a4200f41df83ad125a0db4287834b00f611fc6c684c703be2ac42f686430a821bac722407b8a4200f403d83bd0a1e077c2f486430dd620fc5b78e4480f70ef40188081010a01ec55243bd8aca0ef2552c05b007a003c552826b1aea124a552cea3141e003c0f28aa502aa1edc13e87f11a821fa2496c92d1d0d3abe3418ab09d5b069c70c8e9706f638a42e24ea78262321274fc0370d1a352a738c1a71c323a5c1bd8e710b893a6e34181df0bd135c6068800e86f716ec530855d06f62e1c1bb8e7f0bce35c433f811b00793a5e70c81a70b9a171c6e5c3bf075a1574530848d0a4a00f46e585e90b5e077c58d437b8aba2984496837b060600bc2f68b4703c635b2746c5231d193a4e715857110193a3638183790999386e73686ea9c33069c1a589c9902a203440888130a8a272268dc2671c31)))) (q (q (ReplayFast.packedGroup 6 0x282434884630d9209fc41c88410fda1f645f4815f059a17c403d871d105a176e0af82cd0aea0d4c5f483fd161a176c330879f062221923cfc2cd0e661e7c30a80231b26097443d4865999218543cf87a30e661cbc08282ed0659176e0af82cd0aea0d4c5868b8b0b26165437586ed084204345d98865163e311a13fc0af08c628242ed87d70fd620dc5f4815f059a17c42ff85fd00f61c7441587eb0fae0b3441b815f04fd1c7627e84830dc6016c487427f929a197438e86ef06222b1403582ed04fd1c7632e865f0a321c724a6c6eb0dda043418785170e3b1dac593825b1609176e32b8463015e1724375850f0bb613f451484d10d4e01ec23d848309662d0a2edc973116e088432b86eb12f210843e68a09096e203438e87cb0fce2ecc4fe8b8b12d21d1c3b18b1f0d86098e131800307b217542ed85ff17a11c76110810d084224c438e87d30e6600d418689690e4e1d840358c71031d1c76498822108422fa40af871c91472f442ed44678dd6119c2c9446388c6205238ecbb30aea17f43a3876306662f441ec889e88c702bc3e68a090b92118c38e88390fda1f645498e2105de057c26c834b04fe016c606471d88c602bc2e488a30cae25e4269c6eb08cf0dfc28784ad0919118e05787cd08ce228c2698257117239bc4e484631011134e05787cd08ce228c4b98181096e1c7426983071889119e50488390fda1f644168a931c420bbc0af846704fd228e3f5895b106d1c762698a091b2a34b47078de91c9e388467d8cbf0dd217ec4b98979129a25bc19983fb03f204e445185d708421c740ed4759811a02c237ccca31c723a62267c2d305aa1eca1b0c07d090502be057881683670d8437c40af8afe02bc0d9861f0aae16343ac8e7b0afe02bc0d9861f0aae16343ac84ce8df305dc4448b40899f155c37c82e9041a0d840bc89c3099d0d86106861f0aae05bc5e983e11ad906ce3ac8a1b06c22c24736880f0a1e06ca1b0c7591cda02bc50d83610a1e203c40885f111b6152c2ea8503199d0d8659487591d760c1c58480af0afe1c2436e888902e60d842c64b298eb202bc73687cd0df2204c37582e90f9e091c5e688938a6a0cc23acc0af0afe18a444987590aae16340bb816f111235b45a083e117a51d6605788930b7a16fc6558a1b0a1e099464b88d30eb2226c16d857b1996133472184fd0969224e05786290b7a16fc2bf88931956203c3f187cf100e20443e686570a961bac28785190a2e25e45c58e0d10c60dfc1c08cc106f61c442c6825d02aa1b0c023827c912718a42ab858d1d621b74594820d111102be057881690b712cc42d47ad82ea155c5e1858c812b025400741b391a62d746a340af8f5a06cc05788931ca9377e03f829899731c3c4044b81892a0ed424841b3815e06cc44987ac93df03bc26b48938aae15fc40a8813101e1934375850f0d8e09ac136800f19a6272c65c47ad8fea203c05789ef102506ce05781b286c31b141bd80a3038106d675c8d8d170106ce40a88111026377c3f140af902e15fc0da80af0c2e155c2c6817702de16f42df88d302aa35b41f383e1036600c2150c0851d2906ce403880f0f9e003c3fa885904d2033c03c818700b2025c0d980130f7106d605786170b7a16fc2bf8815101e0a842ab85690f5a1f8c3e788070dd61bb42878e85036a1ee457182c58d46160a0dac517021a0b3400981b510c61dfc4358947183204bc679853106c106d60c281b48543203c50782c50aae1f3c3f187f5030e2244150831311261eb632187ac91271bac2ca8b8b0b322ecc2a687110082224c13e40af902e02bc2df8e551955325e13288d30ab2156c2bc8c971bf9395640788110cae25e4375837f0a1e1d666a388d28aff15fc03d40af8b7e16f440b87e31956201c40787cf10221d6432b8e5512f21bac1bf84210702143c086848d10ca125c12e84951172023404e8047015e1ee275ec82312ee213a75dce6d0dd93ae66c684d09d6f21ac3f948719a4621c275ac523189535262938d489d63155c2df86a11d531dec2f44e7b82e6222468e4d2d8f9a39ec6964cb987ce0d242f3843719713a566c684829d1301342404e83909627044274e5980f61632709c3870691372e2bd849498ab0f9462a40df8dde1bac11284d91b1a1b4429c81eb01bd351e660837a9a5b1ffc3f6830d1c250e761ce853e9a470f8c0074c5387c600f25a3c02f1a5919d624d867489a71f343768d5309a622dc59f884489a72cfc425437d8d8e0dee2ac855b001d01ee1bd807b067e134c281837d09ae34a419e84949613204440b880f154b25643fa40218042372a269c07b067e0df426b837b01de134c6914a93928e1fb2548c66b10c1134e1bd847306fa103c2698b9d0919250e252881e89a70dac03d4409840617b21becb090a460dec03d837d0a1e13641a584090a1e06a45ac440986ca204c4df880686fb2c24204837b168e103c269837d0b6e2a92204c37b1286222429385290e0a102401e86791a8d250e584837b09b22a44409881512862042548c37b081e2d1c584850f0696148c269837d152616dc54844d39612148c2694b4786f613f403d836b1d062c2603d834106f6131c1de85210a4a00f21bdc07b067e0dec2664a9596120aba547cc7b1d2927264068a8f10290dee03d833f00160dec26a8b4718f61b8a33ac4a51031) (q (ReplayFast.packedGroup 6 0x2c320c1c819102a07dc48085430dd61bbc3268663109e07e40c1492d947636ba40cc82f177220c23abc4fd16e5011e023806e8bc7116c0364465896632ca221c07d084312b424041ef8e4e1c4c3998795024e2d72024c049102d04e611386b681bf13f44a08ce30dba18c450280ed1c0d02ae23286c28113002404440498156290c057880d101e02ac0578a09188a012425b865703de273a024cc45015602bc02485c301be04e421084d11cea1334241857b01d629dc69488ce8843282441688b10f5207ec50d84b7084104e650484d90a02222427e81eb101a19d425b81390842178a09cc1ad103a2104415896906b222c44b5847108d205543f5875700b61b045e982991c6a04e415c8bf50ff9108621088110cae07ba210c675103e206445b897912e6145c28c896904421cf439987270f160e1419c835301c902ae05580df009202bc406880f0b86110c30c807b0a86108437186dd09061aac35080f5132613e401882030bd21b143778a8d060e24b2210c5c30841110e27e8443101d108640486ef0dd6198c48085430cea201c3d488b103f61082221c675111207ac37586ef1202198c403842190122bac6468c5a815702bc06f8049101a186403d85c30a1e186405584fd09a2133423d848307c212bc43d8b428157203c2a18ac5100e02ac376859319d60434110880908420d6445887a9027207ec4318b1f1a0d02ae40385430b9e1b2434884250cc6146440488b10f5207ec396873d10c62bc43a287a50a860d6445887a908d211c430a845b163e00942218cf302b20e9c055806c958b125c33a84fd08f50386070821a81bf037c56280490b8602bc6a080af182228245c8881d108212945128ad503f233325c8c0af1822282437586ef1202195c331881f12862e440fcc6110ae607e43674c119c7e1baa38ec26b1a11037e057880d158a31146088049094a1bbc183880f102a2a342a189011392256c06f8ca30fc62f04188871c994709942418a831259037e06f881497232e44188873290cb219441e4c4784ee11b2608c815015e20344078ac5188a240467d88090dde150c60887a8988b01242e18806982318440c1496b86b2349a3a3c47108d201ac4b541ef92e625e445b822108422ecc1c087470ec625745e885ff03de15ca606cb8709052b161668ac510292a8e2b28c55154600f20e3c0f71cc2071c1494bc3801a158c6e24ac583ee203a551c66f03c9264e2b183e70692264c551471d8fc61c7440749a79a52372a4accceb101d243e00a83a68f3b158c1f3879c8eff09a43bf48658fd2215671289468e3b295468c45db9bd21bb2131c79504c514ee03380ac84c7218c22581270a75017e2b183e71c250126057880d015e1724131804900be13f430c871c80bf0124348805f101e02bc2e4854312b6176a30dcd8d0542021471845db8736176c3ee84670f66216c3e686eb0f9619843318b3f13920c446368e488bb70e6c37586610cc61bbc18888630e661e4c40a89c916762562233c9b309521bac27a84f30cc2198c63689a680bf02bc2e4826300920f7402f880e87bb186c1f0845106da13ec20a405f84c60124287805f0c3a363475c88550a86256c241405f80be07dc3ee436183d600c20fbc9c918da33ec586405f80f6150c05785c904c60124348846705a61bb4432864300be205459f87e280bf143c23085cf0736216c0ab84d900bd055e2688cd306c2120c6a583dc80bf0b4c56281570f8e057402f415793922c32024c80f009202bc13185c903ee20343e7861900f6202437586630dde24042a186190d92173c1cd86910622176c0ab890f164f0f842288414921f1f8c43dcbd30dc5055e24d87330e3e0b4c26c88890a7226cc0f58327002e2c9c0ab81b683ef012405785c907361a440fb8829107a389424d8a250e1e1b4437589010a6e07f433183f9134d07de02480af0b920e6c34881f70fa61f7424d8a2513921c3c67d89010c22269a3bfc04f052d07de02480af0b920e6c3488ac503ee20c463689c912021bbc18888630e661e4c4ac41f783ee2cec40a41f7958a24043778815030727244874049815e1724166880f0f9e0b4c024880882bb04bc2548cf30a7e0fd467c405f8a322b142a1851710c61d943bf86150e2633e4457812d06ba0ccc2c985970dd206bc1974049958a150c1cd81830046009c3ba815d03ee2ccc0db83530a2e146424d887b0e66116c38f801700be11ac29986c3009202b25aec44b0a7d2ca604680ac83070e6c56285430a2e146413f81830e6d2c3628b851910c61c4c57bc4f505e61b42562c1850cc633aa549c3ff0ae127f61798cdf0da127263078c1119f11e2618786ec89f30f8420a42f785ee13e20c1c7890305270e2798cc2934f00a4389879910c6112c082853c92b70d2c4d3807a92b31c4c22584f5025a14ea4a6c2010eed243e66e8c5a84c7098c408486599921dd2233c6e908cd060e0028183070a165a3cfc35b0c1e15c2131c263101d1c7603d8b7284ff1464593426384fe02bc50485c90736195c166826308c71bac09fc65719d625e445b895908420c3c08680350e6e1d843c4818f067204fa131ca090736195c13884b719d61bac4bc88b7021a10840c18187030a195c5d987370e8e1e2419c86c304c6009c0ed8af68673108419c838484c71d8c3a38262859b02bc406427f815e) (ReplayFast.packedGroup 6 0xb942408269013e0c641da8a5f007902f600c866b017a04fe35381258a461bea05ec125005600643358bc3005a02f409f8aa30a52352c268413f801e033c4724125817a01ec00c812500620f8427c86ab1ad5049600c8125017a072409f88730b86332c25a8aa0839319ac583827e827f00643358b07017a1b142b18873039204fc007803d06320b943d0804f11c9072651c8018827f14a46a74125817a00640e3813f0392049401883050d8a0f847508e3a839319ac5838171054a31542f485e71d36080c0e442a585be158c10f8dfc827f0064335807b017a17245938031160e04fc13fcc550bd2179c74d8203040207261f3800f0efe00f429484d0827f006409f85c8817b006405e81c78e0a134a05ecb47003209fc2e480bd096a2f0c0e481c718aa0e6455041c781f21b140e341c9968e0b3205ecb4705be2f0c15280f701f203cc14c8167039202f41dcc097001d0a965a38bc3024a0c143628565043e38ea13fcb47003219ac2e1827f077203dc07c82a518aa17a42f38777098e0a641728d4d18950ee65a38019059b19ac092850d0aca0f842f58d67147109fe2e18019168e2f0c335827f01ee03e453c82db054a17a43bb859b052d0a96362856502f6398213fcb471786049418286c50aca05ec14b821f80ea003a09fc5630a46003c04b8b808103020468541298ca233ac10c8696818f19443498b7b10c5006600c8816815f3a84241401980320b32032c6c11609012625684a28033203c05780490b8e17141cd80c70a3e09fc09f81290be206b425b82a51cda119c231821f08c20ee42ed80250f8633e447d82cf02560194254833301660d7400c87250f05087e736854307721a5410f84f10a62273c41644638a86118a251cb4308fd0a9605780490b8e17141cd80c70a3e04fc2f881ad10ea036c152896b077319344578cf90d2a2de447d81610882256a152c5430fde2cac2b9869715f228c40f987ab034d04a62f881ad096e136427e88890c4e282410f81290fd5087e0d687b51cda1fbc3f683b90fce29344b48acd0d2e23ec70d88b717fa30245cb8763176504fe13f851f018e02bc02485c7035a171403d82a5141239b410f813f1086176c420413f9cda0e6c2338463027e120c5a184d10a1e2e6a09fc7090dca04fa231c39b08c504fe23188fb14621c841678c43175e04fc2518353173631cc75d44678fde176c3f6421f80920a94057827f0a3e031c2e2839b09b213f410f88430fd61f04420882b08ce0b3c4a5898f1116259c3608b0510f1087e73688130fc6202447d8a310f361f0c24d85f312ce22a44e788b711161eac1a9821f13e11ed623188fb0e421e6c09fc13f10591e6e1678069129631c458f8b9b0f0e0ce2390c13f0f850a9605780490b8e06b42e2839b018e09fc152851f0fd63474094c7c1059e136427e8889105607ac2338069129631c42388b1f15da0d6c3908128854b012406382a51a391b7e2688b8100a631ea1e2c49b0f790ee625487b4854b09fc28f80af00921714409864d07720f141da8a310302236406380490e1202bc2e2807b00be22242e386df140a0b8c6608b81054a0f0e5a5800e87730124409864d11b2012405785c507860ee424643c3815e01242e280c71026140c28083c28bb72b344c883d312e10f0e47d879b06fe349422a842b196d09fe024827f1cda02bc504851f0b8a0e6c2e381ad08c6176c17483c30fd6210416585f30d2a1bac287853509622b846f4832c8787012405785c70b8a09fc50481ad00360e6c23183c311ff17cc40848ed896611ea2edc04904fe39b405785c511da1bac28784b115c2176a476c049015e171c2e280c704fe282438486df0be206b41cd8463096223fa1e1c4b111d909fe4b5827f0be2203c05780490b8a171c00d88ed0786264a13fc0490e1209fc36e80c6940b083410481ce9327006c258879a92d70124409495b8666340c39348ff815e01242e285c7003623b63268695087a1e6e2a1864d12b623b2387c64d09951b5643a86e284ff031c05780490b8a171c27e888903d61b54387820910261e6c16e8e1504fd1e6e00d81cf10262d8c407470f8092031c384850314ad09fe40788090fea33ac1868a3d1ade063413f46d58092031c38488890a06083452b427f91fe09fa28fc0c700921c2405785c709a639b428f88d91451147e269850111122f4c0b88e991611118e736884308c62122269cd65193904fe09f89ce818f031c0248851015e20fc42986051d6e031c0248851015e20fc42988470a8617142e381ad09a61f244ad812f0c0a0b5463584a90a860e6c25b851f106612b42408b7300b6136405986d502ba00641798b7e8a3f0b54254860509de33743cf89b30e4e1cac20c879b0e46147c00c810a89a7031c057883f10a601244288605108e150c4ad8def0e1e20ca233c4a90f81060e13b8574818f012405785c5018e060c41d88370c9a1bac326883d19b21bb41878b931619060e0c18843108a119c3028c6d0d9a1bac5fe86ef09e613d432a8c5a88cf21143028c6d0d9a14c427986950caa2c320c1c183109e193426988fa83072ee40c187ef03ef0b2c0fb89c9167e24046368a5519f6316a0c1cbb90a860e6c0fb846712b6216c3e240c7809202bc0c18843106e211441580c71389060e0c1883b107a389432686cd19b21bb4375860b061e))) (q (q (ReplayFast.packedGroup 6 0x1b6c36b8501111228e42bf85c102e6163442d8e650d8a156c3728d4703d2390c0e581bf09120aca27cc4fd015d084e04f815109f21ddc2e282130a5213442668433129514a6109809f02a213e43bb85c508c60064280850304671ab446c4213813e054427c86430b8e171400c8213099a10cc640868919ca13341e984d11cea2dcc5c0809d011a34a401683eb070e2a8424b8ea312ca2b3430d421389f2027c2e385c502a2118c00c85030a02222427e852917021ab404e86d70db61e9c0468d290d1213c426b8233045a125c1e9821302aa3a8c4b2898f0c37186c3f48ba10f7d259641787ef17421f124a5cb811a52014c0168d7f070e0faa27cc09f02a21714231801909f2252a4adc2c30ffd13e627c809f0b8e118c44482fb02e23a6442d80188c3720a430d882a90b7222437d8a39027e1b5c42d44f9813e05442e28463003213e44a5c4d1170204fc69486df14561b8a472c0391c9513e623185030a02027c0a885c5003213e401d803710f223665c084f1096227e4053487986321c0a27cc01909f200f409fc13f147113e600c803909f21dd618e8a3887c700e400583e313e913e604f81510b8e06b426c846309fa0a6c27c461b8c8a2b3227cc80d101e204c40488110fc6191424d85f3131e04a4526815919d6222c1a9896482a3118c04f81510b8e187c2ab857f0b1a06cc3bd85ed07c213e42edcb4109a20834076803089f3118c04f81510b8e00642ab861f0eea15fc2c681b30ef617a434185cb111205b443c43c3901e204c3e782470c35054623181510afe187c2ab85db0b1a22240ba8b4105fe03b426841518786027c2e2846302a2134426685e10bba1b1c371805709f231ea0a8c01907861a0c340809f0b8a118c444862700f605445448879970223643a3c0a10079054600c83c30a52118c44481eb09fa136400c83c3013e054442b8a0f0c862034407881310122af43f187f50156126c57c888b160a28f443c874682a3118c00c86f51112189c03d8503013e17140a886c704d609b446cc05f001d054636285e102a207023dac3fb1525134e3f485430fd50f0e00c8463013e17141e187b509a61e9c38188731a990f0e00c809f0b8a0f0c5c08a39011a0c1c3f189fb0fe90f0e00c809f0b8a0f0c381485b9cca0c723dac4d31c52017c5c08a39151234c4007826900a61b1c26884d70bbe222436d81711cc91e9e44486db0f3705c474c43c39c52017c5c080a305520f0a1bec72506f91dfe21b84330692003a3bbc039006e1a223bac68114c91c9602989f909ae101426847218e161bfa372c55919960fac6bd46ad886e35f230dc7cf17c61fd22edc1731605166e0f28e45001d14c62a58a9683d32c0c2c681e9042514a629486fe88c7118c00c86ff0df614a611c813f114235f401e451f9a561b3227cc4d1022e2e02278cb81154234a41c3898688cf397c0574463813e1c2a0e4c55718a9027e00c8523013e16f42bf8019039218a438282a512fe260c44c88890a02082410684530b1a1adc2ac8679189600f41f58bdc839300640e48c4a858b043c01e41c980320b140e443018cd6185c16642c5902a027c18085bd060e0b14233846300761a8c36882e9099a13c405e86c7011a095c5018cb088c70c0404f85bf0b7a118c16244678602027c2de82c509b21b44233803b05d20c1c27886c704ae09a465887af05860a7c26b808d017913c636285590ab615e4665800f130a0a5a233c09f0b7a0c042df8463803204fc18e803d11a6325c2ad82db096a390a180c815013e15fc1e08d8d09b21a9c180858302ee39a2180c09f0afe0f0435386a1059a0c021e0c4d10906046453b43018d4e13646c685830da205dc174858d182e07a62ad81e8859b155c71b85e902861632150c3e5054227bc43942a58e0a19ac37d42a194b2315213fc5ff0ee9027e00c809f0393148c0928d49189619e409f803c838f0c6437e413f8a46047408c80bd09ad027e00c852300321c14353807b013e3a0409f817f902a055e3518e6e827f13442418a770232312a05ecb811b95027e04f80190cd604fa057c0bd09a1027e00c866b024a006429186ab013e01ec00c866b015e334c26884f91a9602f653b8482815f00643828156813f0064335812500323ad404f80bd0b86006438286ad0dee05fc66980af154600e408e8e70815f006437b809f017a170c38286ad02fe334c057800f00760e6426880cf1a52231a0bfc66b168e071c5c2800f02fe35a46b383e107ca13242f480310d8a03dc02c811d162623bc18c8097078102f604f8019017a0724444897e8393027c74b41c78aca17a40a786c682fb1364580415789b2027c58040bd803219ac05e87051a921bec37e85291c22131c4bf40bd803219ac583817d060202f46a486fb0dfa14a4732803c817b00645a383010cd62c1c0be8c1703be39dc057ccb51895027e00c866b027e02f403d809f015e00ac15040af8b8601ec00c815707c213ec05741578cd600c40e3852302ad071e128866b038e136458a8171160e3a6410981df0356072414b8269153e0f9c00741c9810601f400f800f039e0a04541409f817a17241ee809f0c3600c204fc019017a172403d866b16e6027c37d8d490391027e35580190cd62c1c03d809f18a2312c0e4c529098e3abc01e409f8b92216c00c86f718922e1400787a700fa) (ReplayFast.packedGroup 6 0x15543638523099a134469a83c10232015c01e857f1a3906d60da839310b71364233c0df1cf90e4e0da86711472148c2668b87078106d629183930d0a1a1c0da84fb007a216c23348cd81a21d6242dc119023a216c3ac88cf001a3772233c1b509fa23320dac3930a4613342688b87015e327c08b8db9119e12441ca800f095e1b9401786c704ce06d21c9c4670a46334469483931cfe13e45004d298a46334401e8d2109fa34d268fc70b0249119e23384fd0a4638ac26c8d291401119e29184cd09a22e1c68f859d0e6a119a68fc5231a3d35463428a009a9f29041e08d498cf61bec645c4fd0e1518f62aa8c8b140e161c31e888699a300e46684d41801a051437284070b1934d6266803b1a5b00dc50380ae9a53190c693c6cd1d7934863438a00959b213c4258acd1079347e1e0870281bf1c1406f43938abe0e4a68ecc8b0ac221c2684c4530d6906660cc8df09a0f2b243ec4ce382a20fac3ac802d1a51337e0cc85ac99b304bc3df4cd18e0604643ac84d7068629f2667c6851295238e09787b889473ae46c684a284df155c06680d10c42238c1374c99801600341378a82981300f45d48c088cff19fc64c4ccd87ce34ba663c67f0bdd0f8e26b84cd01de0f8a1c9c6850726169a453c8a70079330e21a84390b4d325e64b882c997f08b411485a8996f10cc217898c9143325447788a10b5132d611c868a9963191c5664cab826a048a64bc849192e20e2652c7e904b21fea651c5ab0b4e08dc3454c978932207a64ac5ab1752169a645c433085e169a641c5a9086e16aa640cc810f8d175e2a585d697732034407881710262ee440a488798e6221c2c34c818f821f145dc87be98f704141964c738b16083c2c34c6f805a00ac3204233846620aa635c24f032e075a277c4ef13321ee262dc6c5056d315635d86b1045a094a629c5030c613146052803c982f12342488c1707163142617c807185e1f3a628cbb50eb3135c69a84d0893b1d6424a42c9893a0b22589c849103e2c4c3e14c4b908637343eb4c458a06222446d8c4382e6162260bc48d09220d0c5da84d6982312342bd84cc981308b40eb491f813a247a5f1c1e919a12f761308714975f04bc3e44819903220aa31ec02d005618f25d0c02b02ee22b20dbc30904820cba0adc44919121a6a00bc71f0e4e005c0ad81b6825704ac29c4327864e14f25cdc1270a790c9e37883270d3526764ce8b529723090434b42bb861a0aec59f4819903220ca5c2c17512e22dea4f3c61f036639644f34b7f911213425bdc1d903aa08a40d54b578aae2d5a4a7c12f025a01b244ac6c3129e22525b1c2dd1bc52d7606780fa881b1ae420686b2957f0aec15f827b02b22afa5a5c5570c2e38da593c00b001a09ba590c06b1a412c763048161115d1ca632f8728962b006c7534b13894e2622584c56319152bae16f8df495d3115c64a426d84da331a565ce0915952b5633d81250aba31bc47a86fb0a5a00f411885ef1c6e101c4778d610b5d0b261648b2095a311943f145278ac238ba0c4c54f03110a8629382a08aef11e42bb4ac58716374255ec54b1c192a5e2918d7a810313fc0404a93970a334a4c6c561131929e62aa8d5694cb156c6af4a5f895e3542075c55b01d50fbe1f78c088c57155431540e9821e03a252ec33f190528ee1088ae894631c4c393886303121c32501c535065d257e0f981fb12be14d434e49f98c3e2c724fac1270a71062632881890b2927c63288c410b2927be32788628cb7196c0c688e08393185c0e449658aae187c2c389650b11279e2ab861f036616224d6ca090d85264e36c8a5d17a5261e35d8a6308a5261624885570c2e1b1c2c48055028a003a4c1c1751d3125c60b78ca492d705bc45549659c9a0ef61de81430bd9252e472870291c705142c441bf89a2135c20283eb10b606fa40cc8191051225612b86c1112a0a4a46cc41308161aea44dc9ad10b7002c37284d68fa7156c54347b384ce347a36fc04d0f41186e0a0800e89e31244246857b02a1118e6a987f2876b387441f4233905a195c41942138df61bfc3568c8082a313346bc84d6827f334c6b884d081d718d40b6858c817b05dc2c6401988c6027c0a88213027e1ddc05e85cb046613342198019099a134436f894b04ca03aa00cc09f02a204fc3bb80190466118c10980bd0b9615fc27c84cd086613443bb864317021b7c4a5808d1a520274371802d0be21b941c38aa1092e25944cb861a8467027c05e85cb0032118c0a882130afe04fc3bb84f90a02140c3bb86ad170213c4119808d013a125c1da8d4711a6160230dc7d30f962e843d9458190121f8c5d087b8817b118c04f8151042615fc09f877709f2186c26684330d122ea411685c1003213342bd84d1017a2a8469484b5017602e407681cf0b021b8a30dc01908c6054410985c10afe04fc44485010c6a05cc30d858c8dcb10cc1f5461b8d5a1b9209fc463013e054409f821281d71b8c46d858101d514a647186e28913204c56887ce81d703ac14b41e9825e1f0a0e5c1751c6906fe006855913cd04fe00c8a39027e06fc26884cd14ee02f40e58d2900a623945da802d01da0dec4a583eb0dc61b1c2bd800d0b022a8413780bb053106fe00c813f1472140428181bf0b962e0469484d70396239446c41cb947221e405182a918a6226c00741bf8df6)) (q (ReplayFast.packedGroup 6 0xa5c23c84d08887049427e887b17a6119443a800f010a099c5a682970526059c17240818422083c4dc404f80fa049427e887b17a6219c0998b5d10e90126291804900f604940278d55095a12440508080884304941b6837100f63524520855d0cf621cc6ad8420809f148c024812509fa134402787ae884323bc4508b9d0b5d067641d87bf0faa06743c6408792c61ee2024c12500be0dc42918087009212b42468a0107830dfc069c6430afd031673c8eb881030f4c01e4049824a017c291836300f613f42688081019a003c43a8b4d0dc6283c174804909fa342c568805b18f9020629184fd09a20494069802b010212b42514087824a0db41b1837100f63524520855d0cf621cc6ad88a1173a031202fc125010e110c043807b024a017c544800e810f148c54f8421024a021c6aa84ad0e8e1242043c1250782021a2bfc80f0aef164c2a1880c8783148c54f807b1a9213ec27c8455078113e601c83e51a5d108603d84fd07a71a0c5004087895a021a1e0c019024a12cc24083d1016a12420dac5c11b4902be18c8de680f7049405783710a4601ec1e0836d036a0d2c27c8a091c5613341e98571107220ec2988836878304941b8836d036a0f0413284210d8d0f06092837106da06d469083630782333c50343c189ae15dc0688db9078115de667803c836b15dc27e84d1099a39cc43f40af80f6148c3ab80af036910865008d210d0a157c2d1875919c60adc08c803c815f049421080190fa602bc6c6817718e6163c2ac8a3b0afd02be2688b57015d108631e85550fa60f8c4ef800e836b06d454f84fb09b21d5c2918a010c861ddc44d86371a5d06d63ab807b024a148c69081b509b228043218685007a108431bc3d31599108626b80d11b720f8c1e0cdad0d8d06d63ab852307821c8203dc12508420dc41a588ed09f223b4092842106e20d2c0da8523099a1084503842f024a23b41bc83710c6e01ec1a585a70a823a4a476c125084215dc3d7c4ad16d5108629181250f5e23b46c68c11003231cc2ad8559001e10846aa87588843013c2104c118b6615546394a2b885e0d0c3ac47af8f5e2e0c27e84d9024a0e6c2308e6b14551ebe29187af09ae0f4c5c184fd09b228043218acd9c561b3456647af970613f42918d210f5e03446a8803c8f5f2e0c29184fd0f5e1c825c1c1250a4623b25abc77702321c0a476c8ed17052c0e0b78ca0953f2dcc09247578eae049253ac15504f928ae715884b109e20f442286450d2a259c22084471d060ccc1ae8d030ef926166aa8a06920b1554363463d8b6618f243fc87b145618ec4fb83fa89f3136453a43fb90f62f4c6c443f587f60fd429b44f19096151441e43e387120d220e4ca1f0dc506d65048e9282fb171c00e83ca824b148c0be81b5024a19ac04f84f109f20f8c2ab861703922d5c5d08a2d1522166c75c44f98072273427f8d8d09f6296458384530d6a07fc104820710fe15fa1f1c4f1024a05f4335852309f213fc6c68a59120a06ee583803b07ca0f8c00785eb153e01f40a181ba920b241409244f1824a06d404f817d0cd6148c4c28a3915262c0c1cc84f1023a231a581c66b10e60f9427f8d8d152e29642148734939b334c26684d107c2033452c8d4a930b155c30b81c915a616242f486b50286093c3bd4905836a027c278c03d02fa19ac29184f10e0513e66698e7f015d13c6549822b1cfe0f0427f84fb14b23422239c17716050496291817d036a04944c2801909e22a2427c89cd191600e460884d91b1a11cc500864318ce241441089c51035241601c8904939b05f429181b500322a2427c84f1095e125c3e38823109e11246458039139a3042645c17d0a4606d400c8a8909f200f43858cae89f313f409f84f88bc3003c2f080d109ad319e2ab8c729823334c2688399022e231a482c81308921a542f88d2b0aae161c2c486c7120a0dac0a28df9001d297e66589050b0d26164c2852302fa06d43858a5f0d02304437f8a93023a319a608c12502fa297c340803c94bf347c4c2c1b50a4600640be84fd09a2133427c83e1019a04fc01888750aca1b8c0b682e9170e1b1c5a6825710ae2dd43f14125836a148c0be80190d0600dc092870b09f313f427c8cd31cfe0dcc2ed89f88e6b17ac0ff86b485430b6c158417d836a148c150801902fa13f439a859d8b3a205224ec37f073e127239ac70b042505f615084fd02f916766c684d91cde1b445d081770ab61564174857f9372003a150c523036a1334268857b0542304424a84af00a6045c01e8bb510e202bc5a48b8682db156c0b685888727236c01886e3041a1622150c03b0a4634b426641bf85be361a0dac523036a290454981bf05420e4c2d8830108e62612150c1b5037e15741508523054a290454983070cf639fc2bf84ff1b1a13ec52c84530bd22c1c71b81ff001e00f435a89df0636044c2dc82e114be31622bfc3c1148106fe0da8523037e35241c9ca410aba21cc26883c1023215fc45041bf836a148c5208a931cfe353a0dac523036a15540df86710b6228e448d8cd1114106fe0da85550a460e4c39a8d8d09fa06fc31e8c7302a211cc24841bf836a0e4c34285230e6a13f46c684d90c8615542bf859d152e12542648db5037e05dc2c685f11a4d1cd62aa86c7099a13441bc8d4100ae02bc6ee8734872706d40928c8b1472) (ReplayFast.packedGroup 6 0x1a7c00880a5118e12440458a5f070e0eac3ac8b190b1e034430d82b68117148c029803d00220294463837f018a28e408b8643027d00462918053007a031451c86ff022e1a24352801900920f740458a97119e12341bc808d013612d43db80110795022e024852300a600f4062808b0dfe28e408b868910121a7c00c864306fe04fc0bf83870eb2034400787d31d1905fe1bf8a5f027f203c5048592822f148c029803d018a022c1e940cd9026203440a86a31389031608e8119018a231a045c52300a600f451c8c570d12022c6da8dc7118e24dc1368ddc8117014c51c852318ae1a24321803d0092045c6718759118e124416280d1019a0e3c2d08ddd096a2a1c045802102fe2044409880d19fe201a08bc42100a628e42918c570d12190c1ee803d01fa01241ca8a97119e12341bc808d0136045c26884b50f6e222460881eb1022204c3dc880d025e14ec09f44f987ca1a0402484f910e6135c5a380cf14b235a2251c70318461bfa24cca0f10ae0a743fa44678292068a222cde51481110e29a869a878734cc1e143d38e061bfc338870a80eb01d40e5437d8ac21e82194c1750b1d0b8616c87a710e2059c0c98e9918fe0742150cc051a790936194853e8133099404c41c9833637c204cc099054105fe2aa85b5188a134406688db03920e4a09fc5f319fa317434b4131825e1eea074c5ff185215ca05dc00b05c1014e0248053014f126c404405380a6029c05d85230d0628e437d81310092006440a86a3129208ac01b803b1546395c35a80e9167210f41d8853f012e238a098c55d02621a9c71b40bb8a46029c34180531401029e02980490a46029c33c887914720c1c05d803b07ba202440780190456085440a86a310221fd466e86cd0a960b0c61f85f10c02180c35a871b0e5e1c9c21e874d0ed214fc29b8127025e1ccc0488659083a228c1514125809205fa05dc04900a6029c33c8a39046a05fc04fc5551ab1014e291803b013e029c3418879017600641268a39046a08ac54984210df6012440787f5101a126c161854306fa03a409286c5027e395c69283e106060f4c463848d011a014c026809709a212d40be85810db622240b8829687a71fd4407801906fe0e642cb81870f9e0f4c24883d1011a025c008c01112aa1ee21e9c4b1076e075c0e982e302e2222443d437d901a00dc01d856503ca17c42b987a90d8e2a240aa8d33100e36c40e8801b05c504fe2ef8b5e824b1a0c38186fb046204fc71b40e9806e333400740bb8a46027c0538683009235742ae8235046216bc2f4837f0c3e0e3c05cc8131012203424c8806813f27a404f40a7902200ec01b8523014e0c6443c8ba904da34bc5038d250c860f7407480190092203c2a5859306fe231c246808d013a12d41e5801d19ca1602053c813102203a4291803b07a6029c40787f513820b0c1bf8125118e095c1be40a7860e1c0c3218019006e00ec40787f50a9627044d1837f0f9e231c2468725014e02e405d8c0887a7148c21080370076203c1e989c106fe231c3928d7e8843012440443dd8092125c33a8aa109220e1c671412593820a7c1bf8d0c81d300dc01d8523009235743438319046a04946718759118e124453b837f071e12d4074881310120f4c64b40e98aaa37c43638e0101d200821e9c80712a62032170c3871afd054e45681730061027e33c809f02a5093601b803b0d06155c30f8a2d1d362f0c2cd8b7e837711140ad41538e0a054c11586b318a628a20b6cd251bd5054e33c87050e010496005855f024a16ba09fcd810dae2982092c3431a5d0206416882912de20c202fc8071a661514458405984ae096415b87fc809f16ec66f404982a63634024804f0cd613fc52c8b070f3a148c09283dd00be02040078d4b04d201f402c80df823a1c0a02fc1531b1a0124027866b09fe2964583879d027e148c09280df0102003c381830702260c6c6988c59096601dc02f4081809e04940248081027e054c3358d8d09fe296401e844f07ca1cd20a9c04f0a46012433589cd1cb604fe291812500920204027866b006e04fc27f8d8d14b21e741268aa30d6a12b4246849107523a2209fc0370a46134453b8b69024904c601b803b1482157445040c18d52089c2f4404f809e0304092804901be02042ce40c1824a148c2668985153d013e02780c109b204941b881308183148c092804f130a1332027c04f0a4604940248081170613fc6c680c10c7205b4639858f0ab2081c007813f0cee113c35a413f919a00f2098c4670091031651584d6809f01242918125007600dc33c8b8309fe21e4062800b0e4a1d6453b804f024a12b460b404f826212cc02740c5970613ec27f80370076148c0928049010234bc1f58347110e0306024885b170502062db809e80f719c42db85ac80bf0304642801b05c1013e58a82e10181012603d812500be0dc41b680490a460314134807d009e020409f8d3b007a29ac34081bb1b1904fe092805f06da0124062807b0a46013c1e9408181021902027c00909fa04fc02740c5824a017c1b88523084201241b6836300f6110c32184a3001e03142b2826703c205ac0a9818112b22032251c05f0092148c251807b09f200f2221c05f0092148c03d812506c60db42218a00894701ec092836306da110c27c8371006e1a0c00781e504ce1904108820f151e))))) (q (q (q (ReplayFast.packedGroup 6 0x2d34007467f8cfe221a444c9070e3a003a443c03d0cfa249243fc6c1137921e66ea8dfa90e71b14159814d195121c60418e66857b09642a182bd15c9219e370850714ad025e04b8db890b70484450483586962cca39dc77d0e7607b2413c08317bd1fce096853c8f630c343f942378d8a099c11b47af872a29f23d3c0f5041a0a3c17f47a599021f223d0c60d17c109a63408683007906560ca88ba846f09941348ddd07b908a637e81210df505fe11b82290d6505f60bf817d0b111dfe007803d1b360d943bf43dd87ba169a3cec2df1bbd1e366578c9b141a00f203fc07f166d1dd6006855b12d51d661b4858c8eaf0bf446d417d82fa081c12947478aaa275239ac2530d691c9603f82db05251c860088508822f187c64e88bd116603e408b407980f2003a380c6350141186e49c8c5480e302c4059804100e1167e00680090c36167c2c443518e220d4438946ff8bd210cc2f646bb807200ec19141a7963a18240d346ad9042284c41d46a9889214d2352c54d15b906d61b881b48223044407d43c786c60f1a181c4970aaa24144ef83028d1715542d986368c83083c0bd4637998632522f0c5b50bc10c0e18186368c7b16a4641868a8c6f099c723462d892a12441c784b48c27048450545e18aaa361a1dbc3b70b590d261ca83488bbf066c2dc85dd8aba2eaa2edc52b0a5a0e3c027803c8ba735a438145a185b62b3a2cec141034506fe4408645027a22a208ac2df003617040ba81bf12e22e14495826906ca003a061c01b15c202744cf81150185166e37582250ddd15fe2e088fc8aef155c30f86dd0b0e103c48c4551826603ea29dc7c11086262440e4535825e129c29f4523903617cc40f450d948a20a227cc6010d9913be1058254893318a44bf444584ca361a212c09b012e229c00744218b4e37cc6dc441d8916047c64a44099986325408f849286070994133893d1bba0c0a1eecd730b550d364908b2501363722136c85d072a066c2da855519060724136800f04d624dc5328c50854b28ec07c85630b1a103c19f8409006109be1b5848314761632001c457186a1b3423481fd01c60ff4393871b00521d143c187a5069a000c036827504de0a943614003800601145f7434d88ae11a41fe8359069a184c137806d008a010c36185d315d109be23483fd111609bc38643d38006010c5748ba5083a0f6a1e5cd9100790f162af833d125d0f0e4e3881687832a6442943bb90460d6441e43918076094a181c11f09190b8e282837685c3181c67341f3833622ea095c4e10255069e45786970f5607cc0d781a6858b209c41a84db10610a965f385510c2509be5dd825b13a6184a109ca3b1b4d07be0b3819303a90176167825d00b9070e2aa85b30b0d05f60bf8587007608b40be86b082ff161c53186bb02fb0eec56941518022202a09fc6f30dea048a092c48d092614ac2968055001e00f43418a70822f155c310858d02ee05bc6b684050061040e27e8513101504060818101053d033e30e87b10d6502860bb8588811716d45e740538c16302a024c679038d00666e38c608023148c008808b0d5a28e40508a01022e00644638d471cb9008631686b48033148c3568021003200e40298049071610bc1c884291a5e133426b815116322d1c49980cf0c721ad42c78253038606e415941178a4600443568a390116280427c812481a720c441789c5105102e62aa85b10b4d022e008852301161ab437d80b907ca155c5b040b98a46004404580a1169200e402980b9124e376c69140b98a460044010889906fe203c40889c11025022e00885231132012404583e5152e0dfc1c580b8811701240088523113200e4029808b0142006410980d3085e109c18188c7091a376c046809d092e12d40be82e10b01034e4ce8d2e81430044291803900a61ab43ba408b802200860298bb7072e1a1446380211bb60ab46ec40218a46333c008c0110142155c010852300a600f404584a3060e2a4c08e88c7073238040688c58818b12a41e240a1804200442918053007a022c251811d118e0dfc40780a10c8615da050c0490116148c029803d0022128c08c84d109ae0f8428680db1526008408e88c70732034424884970842203c1cd84d906fe2804348857f0f72203440a84ef02ba23dc5eb8425044607ba010c0110a46014c01e808b0092290433d855d088a0c1c549811d022604645008b250922135c26884b507c2143407b8dff093200840c08c1e811700442918053007a022c00c80a1152604746ad88c7092222241cc83ab18ce014c01e80a101160474463837f01a6014c01e80a1023a022c463837f0afe148c029803d01420c6c04580111ab622243138b0703561084549811d118e0e6406887b70922125c26c811901fa0a9400c8307076e03146ff8b0900b611ac36088130fea203c3278459053903163db82e31b760f0a050c52300a600440458019007a012451c86ff018a045c2ab89f913ce25942c386c701a20d941b781451632176c007826f0a06028465541178022148c0248a3900a600f409f8a97119e12341f3808d0136125c08b8580827f022c1e08a38822f37fc54485e081a3026c60140c58bba2d7a045c52300a60044152803d0092290433d8ad5152604746ad88c70a021b5c1bf838f06ea0b3405c40118a46014c01e80c514721bfc08b80190d12) (q (ReplayFast.packedGroup 6 0x81e32285310bae1a5c39d833483af075410381d69613194c431467385e61c4a07bc0f705fa0a4a20ec7370ebe063a168cb2510d222fc2db8673083902ce09782d1016236f40594b079632390465442a199920a824e9c9d31ad106ee0968127037529862e08b671492236c5304ae9895a0d141e381cd14fd14ae2958d5495cb00ec33b873495bb059c71a495384ca254a56cc2df18392b56007847e930f1b5c759887487c7157c1f1426f81060b7c0ba826e872331544c3839108a52b460158021040e22b246fc08305b612bc46f49098b7e0b644844a058326281205ec08510ce02f40184acd82ea17045974ab98aae0ef42c64ab3848e1f2a551c7a70b1929ce48d8dc91a7200f24ccc5bd165d168e116841912e9047e08f893c88fb1efc53989988833049c64443f1896611f210cc8d315861c0c15b82d90b4606920f8c1f10c9a106437541f193220864464810d10c6193429885d70d9e1b3407381f107e21c4a10cc64d0d2e08644b94aa18ab2156c10f4a9f8c8607247364a19943220fa54cc5fb0d9d2a5e30186010e4d131626284c110ee13843954a93851e0a2c0ec4a918e2e1d523b9c1ab1b7519fe2dd855d0cfd0d36258834d071e1dcc2498561077103fe40580ff10112a3e0068d6c9317115c4c54a2b9b5e12cc5154a878be2240a515c083145529c61c783dc94d715542d987b2812f16ec1c784b1012d29a637e86fb1c6e2aba135c2dd04d529962ac88d294c712b45b248b382ea22cc2c74a61965e05cc5104a5f8ab615644e64a5784be2f72455c2650336370c16c8dc117aa1f4c149458b8b160cf445544f789ee2aca345c38f0d152926256837114b512fe075848306e60dac5e984be948b219c2414a4185b217044844a3b9a222c6251cc5c10889267e3598b188e03144c70d46b386c611ea1b7c55d0c2e267a0d9c9f903661c0430f8587077a0dbc2018e4d144221ea067c5e90d66033c113825294570d8c24040a18aae0282514cc3b0a71286667c8846941b155c55c485b9986216a505c55d133d2806548837688df042423749f584ca345c6248ace93df0d8c67b848093cf09d443f49e18882144429b49df895a37bc5b9848114b600740078031070e277a0e1c5f103851f8628a87e0926711043248cfc854b187c45e8577167a1b7415285c11265273603b8480929300342b289cc875f18044a440bf875e02fa065cd4501950dbe2ab89f90c3e0ef42c38a5d06de0d9401d81431399277e20583c893ab020c46f40b1825e0b4405849d3840617aa4e6c5e90bda10cc1f449c7805e104c62a49c5903e1aa43e149bd8d521efa4dcc55f0ac2003a121c513094e090c4c4812b15b11ab626d86ac934720dc41c86451075268640e8645103d267e33485e8933b0d4c2ba493b8b7624ea4c4c51d0e66304c5d348df84de05dc46f848105260dac6d7426f852a0a64362826f1b5d14a629480eb94420bec07545298a52236c04282fd090616141b584be8a5326744c4852910cf156c433499d890626261b9887a81d7141c51088db02ee03ac14b86c51b5e24861b5858c81d728840bb850711b611e42c680eb10cd1a2e49084b101361a2c246498591d212524bfc65113dd25be11c8a6892d713940014965955e3554068803c904f0b7c41343c7870e0f1a4b1c5970446164a4acc31118f525564f0848c92a70b6c648489588ae22524a4c603139e22dc5de89789273115c1ac8c5e8bf720442fd880c926f263472082ad0abe16ba497c4df1cdd0ece0d08c5b1689013e0cd8d9100fa16dc5178dab023a00f46e4822b18d6013c1d986b492571acc531868e8b3b097c4e940978926123404d80970c6d10961ca8397084905fe04f817f0b39249e0b58296924b14dc29c83f911090ffe480866118350e9e5ea82ae80d30d6424f86bd0aea1ea40af816102b22bb438f872707fe0fe423883a700d2005228ec51d19d9221e2ae8886923f2a240074179828205e248cc5191735244e44886bf1345242622281cb12e2219e2ac800e8427219c1098c9c81ff03fc40a490782b2229c5dd48fd8f6a2aca3a7c5170a22054440b44bf9b5e0a5a07fc45709b611ac36880e308d21b341fe81fd0e4e1d3c25f8043019203fc29c48ed93923462467c60905d605845e447898caa1e22466c50f0916389c37548c78a32041429c48bb81c611c2001c0031861030e16e84b1018522a612e806304f9229e35e86c1015521be59185730ae205641a847d38abe158402647b3895a2cb2065c0cb1c45069e01381a6824b004409241578d92055a2f2cb190bc90f1600683c48e4b046c5ab46df9b5e1b7a116c4a51211030611680c084d709ac48f45a184ca1c9206cc2650b41035e33d89a080fb21bc58c400f80fa003a065c0cb001d01ce039800e80ef01dc007405780ae003a028c051001d015602a800e807f00fc007400b80160362004c00901ad1dfe00480d886f71f5c3e0881d1226210a051c0a30a5a14ac477837a8147028c3bf837b920e0dea3bfc31b11dd028e03a87b304ca00e401d80a30716351c660877f143205d40d240a38fa6028c1bdc37b11a51f4e524807584ca168404e8d1706360c646f08aaf1b7e1f4c0d28075001d07461c584b1091d05a60b481cf03a2170400f48a38e161e323f0c4db13e91ec63d887e091432abc246489b93be2a0c007488796a6) (ReplayFast.packedGroup 6 0x297400186fd1029000e07f86910022202c406890309be2314308860f05e61c4c3ca8071014e202422b8995187a000a038c0ff0dfa129c0ff8691058a0044405880d101e240c30788c505e6184438d87450e261e543fa82c309be150c138846104a61ee44d9812f095201c43a78515145214fc1cf896310c5094e0ff825301fe37dc03f8def081e2802162c011101629741318815101a0b641624401818a030c33a42c5858a203c2a180a7112a2022131ca8900220b641328a831c82247c71182b1052604646f641ff88021a44008880b0cd603fc37e84a703fe1c0c287826308462c0406c873593661ee2211c01110161bf426f881484c7085440a84df0d9a098c406880f0f9e1fd4308818711ee33ac211892484c71b34742880d101e1f3c3fa86d10c22183c1cd818705e61c4c47b8ceb0846098a200c1ff0076094c335803703ca129c37e80ff00220c1c71b83190456395c362856307d238e42008dcf0d6a1bdc2e48b8107720134172829318b107fe25380ff0cd62abc3818a6f15e600f408e81ff170217220ffc66b155e1c0c5378af3007a0474129801103fe358401784010e6907fe3358703094e094c2f385eb1ad2332c0ff83b10d692bce253825301fe19ac1c5842f085217242f586b503fe2b92537c66b155e1c0c537866b0e06129c24a82a705521b1c2b28b9a94df184c18e44a784a6035c335855d0bd200442538b1b045e05240178d6115e616e450681a294bb20541e7c011079e202a506caaf189e1c0a253c25301ae157437e8c770686004440588151c020f3e1df88c4860311fc24184ad190d094e37e88150be208c600889031015089e5378df681ff155c33586170bce28340088a690e0a094c1138301007608c452e87030a1e03fc25784a681ff004433a80fe860319ac30b85570bce00445578703079e297418043cf8cd61c0c30b8a0d0aae179c113842f11ca26d4726830084a719ac12987031696185c2ab85e7141a050c2c4858d15fa16f45a28e4c84a7185c335855714d21c14008880b0a1e1ee46828814844f16f400882270802109c19f83e8844f12c435a822703fe094c00d83cf07a20e2c52e4b4787721252506c617141901ce0398e2286830b543e4414789020a4c14b8341028e05c41dc8e4105c929be5a38d1315d636123eac19b00fa15541d3452381d61b820e3c6fb038e2aba262c5231041047e6d7892d070e047c45a413f827e09a220cc12d0831130626284dd09810df6362837c81631f543df80b1103504c629b8539089204c2253c47b14de104c20285e68163129c0584b9b8ac62c1a5c8c51b16492dfe43384be96d705640af87cf16fe2dac5c2c3c311a2205a5bfcb7f0d862e0e2a1880e96ff117422f8711102e144c375880f0cc22c925b5c19b0b72205c28988d10dd60c1c32185a90d8a15845b2c55f167f390415b46b394421aca55bc2cb17f12a863258b90952b057c5f489eb04f2038c17044bf890612fc1b9858510f528963898cbc8e530bbc16589470d9e13d42798603167e1c4c677830f0e5123e630b85570bd2277439cc5e71a863812025c04b156d0fde2a182cb1b262cdc0b0825d0dd215d4388833311f100160c7813d000a2572151c1ad05ce2a52111ca2507ee1c9a084c2230e7e042403680e318490426022810884471ce43998b7104460a8a22dc49b08d621fc22d8ab69197232c47b449d825e26cc29f850f09392a5e2598b6492470ee44914a4581d60dcc52247598ab61554550809505b62a5a141c6c51b5e0a0c3ac4b618d7a2fca5a3c0831c750d761fa835c90b727a442d8b4692431564490496d84ba1c52394c7290a2e218a394c7290dd516662ca85990a9a0e12306c0bb07710bd617a860d12d9031e32780c691e30adc5418e4086270c4c478424d894a11241268974968f1c1446b4019803200f256acaed11db1b0c0c1c25d17b6060c23646b38d662d1a03bc04d00ee32a20b9c5c102e501de03b800f05cd23763598ad4824308e409084390079226646e8ad48f570a3c23f44658a860ffc476407f896601fc23241158b8205d43a1844502290a76185886284bf1eac12f829c80931c140248aaf18ae22646a64b5f8a9e1c525aec3530ade2d5e52b86c296a70ab45ea41b58ab606d25a3c47b08fe0db47524317806a0c5a4a4c64b10c5042e0858948968b1b1c38185e90bce0b340a7857b06d6015424a489b9b5e226a20ec54311ee258c20e49358e261d2405946fd8cd61c1465789350df91cee259873a90b716c442d4a6d8ea2010a49ac0110c3219ac1148a69007a158c49a8e5680f70e3c03d417f8b622bfc338817e831b0634184829c82030c2c080832c8e872a846fe40418586096413d8c2b13f629b439580410e852ce63418aae89c709645d843d587aa138c25e4b37999230a4457417382e62cba27cc4f309f12cb628e851b0e650df62b0855f043e0df23d0c2450f410426020829e81bb17a469f86b681930f6c08440438086037406440f181e204d2592c51d0b36218a58ecca712f52c5616b86c6952f072c6544467845e119a0a0c141034902c600980b0867f156419f858684cf099c66b487d80c621f24a4c733152d1f464cb89770fa1209e16188008e770dc452f89dc8b87141451084fd03c22522228c5c308a20f422ebc64311f101fe00d82df00fe209a298c72f0ee1))) (q (ReplayFast.packedGroup 6 0x5e656886b5037205e200cc2af003102e604585550b622bfc31186710b0e05bc0d180b9085232fc35a83a915a50dee2aa85b1078a161a1bcc19b0c790cde2df84d10986140c280833f07d61b94018842704a20082192c55906d6161a158c5550b6a310a0a4c50302910866256837116e62c0c52d80eb13be00bc25b41d195c21244068860c838f17e42fb8726834b112c29b419d9242003a0bdc9f314ca2c1a0b6c6ed0cbe04d20a4c501006104d667788e710c504a643187630a8a227c4ae833712f103de1f383e1007902562af80951c8218b206dc11b01a902c61e58e8f09a9026657a8a07064a1342038caf508062e1c1bc84d110f62aa40768a1080cf1c8c34285f10fc6019c0388089102623fc40640898632339401b803b04ca054434181e50d8e158c7208b07056e08bc2f583e9005a101406a86e30516388a033c6850e461f8c0338071914638aa033caaf0be209940a88009141201c43218689082e10dc21684330112019c3638d55091a125404680b1144221ec371841505d20d2c1b384770ace2b74267876f033a17cc6258e1701321f6c2ca81af066102c62628a81141217c4132802f05f621ec07b84d908ea0a5c0aa837b0b2602c404c839d0ae9019e2868a09018a04d41cd81490132036c67a812910921f142fe84db0a7e262c0338a248253115c2f988410252164a0a4c0c50a1a115c504883b107220dc3df85f90bee270445c84db0fc221fc2348067008a0ccc51841358a1a131433586ad09b626f2044c437013a1252038c5f100122abc0a887031a9a01c404e8d1715c607440c0850d098a19ac3568839110220da038caaf0e0635340e385f10012099403882d901ee2f4c36d82fd18fe02243638d550b8a007c5498dbb03de120c506833d0acd022655787031a9a099409a808915b904d655786c70ace0d141a388a10876113425a40f785b209943718e99052603dc0b3817114422c7206dcda905aa17cc3e2409983d217cc09787c480e31c0c6a68307141217c413281510b8e007404c84cf1aaa0e2c28680c502da115c21d86c3087a1134664887b09b21c84038846908d6036c0158e61008a05ec09b8bda81331314409809913460e9441b40998be61f0c5c687d880132abc13281510f1a00245418b4d123e39047118219092a04646a686f5085e035401585d280131e3413281510ef21a0413486f518c2026405282b105b206940068565029217b41f4802d026a002409f4779955e1c0c6a68265169a1b1c2b18e41092a12441c5842f096a274c2e98879043e2b62342c003009217ec40a44298d0a02e42148784855f35343428a67055d1436286882e8e471f8c1328723003223d46a647238ef21c8a3c2c08b0b622e8457247798dea1bdc6a682af872e24dc24a40958ac2157c13282db012a36ac15747238fc6099400cca67176e1c0c6ae80188c93129422487f30b4619244bb46df89ba1b7a0ddc5f90bee04b40dd871312911a564ba89770482199a1bec449094a08b41be87f3024e1a52094c98b0936136c23483530fc20e1434d878b0f0a018439e82e102511a6e1c287870f161c440c4873c8d2b1ccc170897489731294224822d097214fa32cc54b0cb2230a20cc5870b1a17043bd43a5889212945e686950d3609041d2838306fa145439b87230ef210640978b79121d1de629f8cf30dbf138464443a588921a6c1208e87179a12941d283a116f21de4116853f0a2a1444270876a86fb112429e8ad708310abe2aa837c809f16dc13288cf05660abc15485550abe1f4c36f8293009e1f543178e38919f15840cf83a687f31a5c1fc869a8fab0b642ef87d5009e360c018863f05fa22aa405c151000624ba11acd17046a03620d3c023034d1dbe6d48be2823f12b408f434d962e0d321fdc02f07f50aa615382a883e317d40f8475983321dba285c5590eb112de25b850a8a5f12dc2974509896e1422004c4b700111dfe25b877e801712dc00543ed896e0fb21f4c4b707d1035625b80d489ab135440544d189a2202a292cd71101514865b7880a898f131c40544fb89f6202a27fc4ff1015140e281880a8993132440544fd89fa202a1efc3df10151406280880a87cf149440543e587ca202a1f0c52110150f761f3880a872b0f8440542438abe00341ca83dc847f08fc121453b950214ea1e9c4e507a516060628580823f28ac08f434d812e0d3244ac2cb119d054e2df8152897f03ac25f43d588ae0f52154c2a916a521e616d89f48f2b102c4e3476f839221e22cfc5610b3d1d666d787588367155c0d946fd85b228e2347c55f15f50f1e25683c683df0b640f7444585b21112335c4db14250b762ae8cc682430b74090411585be0452311c671013d156e2828bac8143188c05041958ac2065226bc003102d022e2aa808a8243027409044cd94361bac3218b5a8797133440542b585961f8a0ebc5bb03ae31ac1e54121833636ac15a86c516320e5457d81210929130e26b880a83af066c03e893b03ae313451744a7886e2ea43478239056d0ec624a842907620e62211c6c50ac206845b243db8ab2156c720439f813a2d8a11ec12f05aa14f411e8330860302141804073877201ca162c80f11ee2032129c55d199507fe677859b0e6503fe1ed84c280e3336429f401188be115c12c82bf02b221dc3b7821b025a04bc55f40038dfa) (q (ReplayFast.packedGroup 6 0x1f6c097892881bf09946cf81d900322c4c02d80df092a0dfc0a640b780b617c44a98a8104ca006461986c70a1e02dc0b3814d06fe125406f8a7b0c820a420b3c81f1a0e21220a6c8130fa227044d08ac90fad037e540808d054e1c0c32187d114461f1205bc05b12a60b6474c842d02aa0d142b984950f7e3364594403b85021b8c6cf852903b202dc2f88df702a2120c3fa8167141217140d5850f0a2a144401d82e5100e204c53d87d10892190432189a30d3a3664381821d04ae0c1c361873704be21da01dc01f00761b1c6d7828701bd00ee00f814d007600dc6658d75092906ae5408b1303a606ac1fa8a8a83a7206c41d8cd9045906ae4098649100d059e0a88d1b001e0d2420383ed11ca2eda0a6c14d051a059c3b9414d89de074c0a681aa8633144c50d41a98a2606a2140c31904ca1b843718b1505010c6e1e188d0863307bc37086e30e1217c4140862f0d4e1a7c1a58b8706ee1ebc50c83c31436234420741ef8a4607bc38442818502120a184c08307050c06132888d001102262f78cb707d100260448008856709942568a83123e390471180db092108ee37186d5190e0214241420b92a61e6c00e8265095a14ac00c84550b8e0f344cd8479124e159a102cbd30c660dcc5228aa3090500ae132855b0a561b1c256863b1a9a11fc46e8205041600ac0a686f304762aba156c39501610a3e6f784af170e0ddc19e8eaf114109ce1808263823e2a0a088cbb5022224f212ac9550921051e2568147117d092e4dc86c6816b1b8425688dd016a0b9453d40b59b3e12b446e8d1b0169051e4dc814683df18a4075887b097e2dfc371802d005e0a3c55341d98612141415c824b070e133c13982650d8e2dfc2a08d9f005e09c4033855b003207bc672825503b205542b982d50f7d07be1c384cf04960c242ad801f04e6367c28282b904ca1b1c5bf80190b8a07bc0a8831b0632098c1598dbb096e0ab46f0422b84ca059c11542bd91a21f22159c02d04ca0f1a139c3870612156c00f824b0572133c282802d04ca0af43638b7f05660f043178da104e60f1e56e848306ce39044448e231cc603521a3cd971b1d09ce132828f045609cc0078347082a1aac3578a9287830c2428282b904960e1c26782650d8e2dfc15e855b0e121b74208828f13720752154c265145e36ac4dc85bb05510e1e18485051bed0e0e1b683f083ab007c2e281d903aa065c63f43098496099415c8bd312a60a4c1488085006205c426741d9803e17140ec42cb913a02c2159c4fd0496099415c8aeb003e0af45e982cb09062b745c383671c820f2c159819701ed0b2e13287a7016208ac1ef800e857b092c13282b905260a7637086e30503021431887088457064c115871c84e7099423b8367113222240c9822b8566073c08e822b0645092e3db8aeb10b1092617d8ad883bb0f044358852839b150c32788c2835f24940c5c51510c50596184829c80830b2c6138040811f28240a88a8103220594424883b10861f145458e170bfa19642ff81cd0cb6062c393872f0e661dc41858957011e336c0d782488317196c32c84e10256127428a85970b261cdc0c585d110ee0cec5ab41cd82a2212441d85ff025e19642fe880100ce057c0ac81cd09c204ac24e851508390736395872f10ee1dc436182730435064640e881b098a33e20b2c1651082259c41b4165950211241d08a09074a0e0c32289a30ca20df40f489c50aea33e428a8cf309c2257c3b540df801a0a045bd40b5895a156c08f80b517a605c414b801b803600aa05ac63b0899006e295855b08aa006c2e389b1078e02d43f184ad101a1f3c40782bd0fe902d60078bd314f5006e2ad84ad003607745e98171023e0f1c1c38a7f039a0a42015c55b0a561c1422a84ad10d212442468387009a00ac00d816500fe2f4c74c8d770eee037a015c8690e0a171c2568491091a0e1c026837f1412156c2958455005609c4496808317a605ac53d801d1b320a9c1e880670e060d2c32185710b2620da015c8690b8e12b4248802b174602d41e880b7869638f200dc02b0a1a07742488ba3009a006c4b280b702ca064412581ce8a1b0e1c4f7801b14fd07763798aaf0496176c28681dd096d143655786f70de6387c2ed84b780a225ea226c031144211fc07a86e2887b14b4557852b095a3abc59c81e50d650f8e1b183e2887713f4373870911d2084636e86e104220f2c51384d0865316fc19444378aaa16cc538440988121232216cdaf1b46003a215c4d50796046c4fb442987ba158c2f344138ac2278a1cbc3970825078e1f283951ada13541e5811b03c5109e2aa89d6882f19545844413885610821f2c55d0cfa0f92207c50f07950b762f383950061078e01e81e305b9066634381988817155448d43e587ca179a1e4c4ad16e637bc1c78869003a0f24205842b08a906d613887cc815f29ac25681b514c617043d98559009a12442878e1b14c212b40da8a630b821ecc2ac804d09220dc452f88670d8a2dcc02d8a490b82205c0a887e3155e12dc05784130f6e163c5078a7487d705d416c8e52878b166c4c443498abe0d221d4c5550b6229ca1cec34b0e8d01de58c807685cf0dc40a884ad04322d2452d82af05ce27bc58342af895a26d41c389cc83471b8c3d3848280e737bc1b58daf095e37bc659840f096e3984077816f00e5) (ReplayFast.packedGroup 6 0x235c338894111ea08a418e82e9143e23bc03d868f06ee114c5ba893f1b9d01de50782b50fc60544230808f092e01dc35e845f08ba129425488131376057c0ac88770e1a1d9c3be80b112861f0c04b87d8816326ec0ac816108c2259c2f983351542076c2ec4077941e01da047ca0f00ee204c408845d08be263c49989670be6056455088770e1a1cdc3be851506fa0d7203bcac1102101762578923091a2ce4430403b910a14fc29e84e1007500de01b853d00771c4c0c5403789c22fb2015c60706ad007640b800b005600dc28987e3056a1bac546891519de2034321801d0632203c28d8b4d007613644d987b901860abc699883480772d342568b7308fe0d8c02d80771d5631c40d6837f0839007645f8869071e2c5c6e980a5131a25442978e41003a2b1201bc05d005603dc28784fd16e60d8c256847f00761bbc54683071d56267c01b8b4d0916379c03b405d805613f4256847f0016134453b80d1168500de4468b1907ba0f8a015c817100e002c01580b1056a144c25287e30dd62b5c4068643017e204402e87b9095e217c570843504a614bc01b8b4d14761b1a02ec4a515ae04bc047822d04ba01745b58812817f166c37583c512621974393888509c214e2058c513151900ae403800b056a13f401580bf01d6143c1f380b101f61ee2058c4fd16da2b6c5c380b081f712945a684fd025e08b44098d970c3210a43718b191c820ba4446832d047a0c1c0e085c881d703dc28784fd0076121c2428a1b0dde1bac1838643076502fe00584fd17ee00aa05ac41f0981023e095812f166207fc59287271646058467a8572805700ac26883cb095e2d0c60640718c86132a015cb890795006e07a80ed02ce120a005c00b17a614146fb800b17a6141410281d904e200ac132801b02a2367c2ad8067016a00643638a81011e0d2c241805b0f4e0a2c0ea8873011a288c099401b80162f4c2ad800b0056006c05a81d905d201c405f881681bf10fc288853c817f0c1c18c88071022370c3dc8087047e1f3a05ac26505fa2d34541891f02e21b1a038c32d11a22eba00dc00b17a60bec0158265017e03ac0ec8505040a0ba405a83070036205c5408311061e203440887b9010e04bc47580350ed21f7c4078973025204f40f6401b97a60bec13280eb0d8e037c3178505040a006c211848301ee01c41e540eb8d8e18bc28283950aca2a0c1e58e4107ce03dc1a38e571d39037e282803b055a11fa05fc00b17a6205c38482130352141416584111b4d00ae0058bd30ab6002c0158d9f03b20ba405a88130f72054409783310fea0c2c40386a9045a144436f40b591c60cb2015c00b07860ba4015831b016900ae015800b17a60f0c28282e9072a0f2c28786ef016900ae00583c305d200ac4c082bc8057002c5e98505040a0f0c015862f063e0bf417d82e9007602fc68d81e70036120c038816706ce10ac1e58525156203dc6e4824f110502fe1e18099016b26043e440998fbe1bb201dc09908fd00ae40b80df0875006e142824a8017006c0058a2b01060a5c259802b09fa2884283816b09020d8c1dc8e2301b60354247810f017d006e015801b0076084c36b85c30a0e13f4159800a807700ac0758a21001600ec00d802b04261b5c2e1800b04c6003a044c11f0d8d00ae00d86e30daa2d042f88625010a00ac05a8265052e0a4c541815505b225343208089101e22bc40640898aca054433d8088816f0fa42f740b580361b543718b4104e6002a015c0b70037002c07d8d9f0a52006c04184b31456343c0158a2102d612041b186c7028e159a015ca2b01060c2437183fb0c75006e07d85291b3e002c00d826500562884282820b0d8d006e00d80fb0a52367c00580b5144200ee08f803a822304440a840b58dc6120c1b683630c7636bc01d401b81f614a46cf815100160e6c138846100561364510850508f211d40f5811b016a2824295801b08aa047c36382551b4e143c2f8820f1b320a440d68ae9001e04dc23e85730ae2058c3ad8781066a12f422f845d0e31046e6cf82650f361b1c00e89b9029902d60a88d1b001e04441f1402b81f614a46cf800b0dc21b8c01580b482230fb42188433129503ee088895301f60642088c00b022207bc0c884fd144212b424083631b5e0a5c01d816b1c8222d42488e230716046c297419182222da4005416789aa2bd4268414d8b8e0f32088c00b053a13f423c8111102e0c644dc82d08223002c40b8701095a0e3c1e489b90b76102204cc0b1013211ea005c00b1442141407581670c4e0444147814c82e3390471180db01aa125401c825282cf002c0758505144213640888d9f029a020c4a982490b9a37bc257834b06ee0cf4121848d0a1e06444df8812829b002c0888d9f09b2201c3dc85350892204a099ca9b0f7611243e24111801613f40888953170904460058a2103d613f426c8a81102e144c20d88070b362b5c442853880770a5c0b5803a81f72e1427e40df8352205a01dc29702e22ac2005c03b1682037c6fb823b0016158c469400b82a21b540428b410476120c2b1833d0d8e04446d980370266002c07d40df807602de37182130c321c2201dc1d90502367c29486e10dc617c401d826512a600643638c3305ae120c23d805b016e2c4c0e9857302aa3a6414880df0dee121c15b8181150214ec44087c51042)))) (q (q (ReplayFast.packedGroup 6 0x9e00887090016157401381170aee16cc2da80b50c8630bc40940b58c3e17a42f3877b1c9a2cf2013c80d004e040c40980110e12205c4ed810f016901463788327191a0c44187844100a102d615a811a804f040c40980110e12205c329812502560ad440686550ca6126c01386090c0e1a4c48c8113082d009e32a86530c86126c2ae8133191a1bbc188873301f603f401385a30fca07cc05a8c650f9504ce24d85190dd2105c07d8133048a280c34e413395e229341ac835b0fca1c4c0f98ab3180904ae64e810f09b233bc289898b024f2e945368b24824b204c40b86550ca6190c081849b0022157438481250ff60c344f282c3021e1fa46528c8f1856309c0c080b50b5e206c1bf8449074224641aa876a824b205c00887090fea279408782c30237126c07d87e282272214578853e821f327428185011ac5040e0058808820310a444340fd991a1c9c2768b54802303f440b80111cda002c4098ead09962044407850f13820dfc6a3849511a6023404e85808023204c07e8817001633bc3c48bfd0e66202440886470996004448287cf13e6095c16989970fc62c140e340fd9026205c5fe881119de1e2443187631322144c4068e3d07de32c207dc8950f1233bc5fe890710c60d3c58f8b2081db027415140eb92621c9a06fc45709ce300202fc05f10210346161880481830ccc34d40bf8b82072c0ba898301ea264c46d88b2816b0e3c63a40b1865e33c4196407d8aba16ec0cd807d074d02be43a801b005e21ea047c8630e661c4c170835b19f1021e187824113e230141fc82f880f70d142b340778d86311c458405d8c8610a202acdaf12090146399803b99120b8434b401d88ae0d6c5ca401b90ea0b72008c5550b6a0724136823906f1002e005801b0dce0ad4008801d06e229ac01d80510c3e155c59e857f083205542f4864304d203f440788130f9e091c4cb8bcd036211040c28187062e0a82028c0110036007401d8a6b015e204c5b38a210c6a0b9c40788110f9e38b43fa403b893227443148a21041a266200ec00b00361f8c15a8011003a155c01d8051142a155c363861f02a2203c40383a50c8617a42f38b45029e15ec28789bf045a13640978a4700ba1ee2028c00b0036007401d8ce10022187c2ab867b0bd2035c0a8888d0b4a0154593814f144214140ef83e9085e37ea01dc01d0036000c409401d8036054400e803b101e201c4088645074900ee00d801d002200ec4098705093227445f58a210a0a0834104845312421adc1cc8679155e00f43098c56803b014400e88070022155436382570036112425281510022204402a84d9144227844df853f056214540dd89ff0f9d0156008855500161f8c15a86e305d209e413d815500b616245b685b5010e091c3e7401d8022006c02885a510261c1400e817e80a300442aa800b00361b1c01d85a5164e201c2f889771592190c3e786351442236c0cc85b50eb22abc2098b110df61c0c748805702262ab201dc0110c52204a019c4271d5100ae58c890c80370044015862900360dc439d89990346136440b81030e69006e019802b003600ec40b800b0022144c31482b506322a342ab84cd0af626d448687b904ae2c644d9836b09b2291a01dc8170016006c27e8011005618a43718a1f0dba0ad4407803b0a1e0f9c07b83e11436365c5a5845303ca155c2f48429018208bc35a85bf0bca1f3c3fa8a0f0786224201dc4d1079603b44d3403784b625b200dc00b002229ac01586290c562d3c00d85b10aaa205c28986eb0c8616a42d38ac702f100ce00587e2803716c43148b4f0c56155427e86e30726083400d80ed089a282c33484d1090a2c6c2d6402b8022205c3848acb1022204c32389db0dd613f42878210803b1c144f486710b7223d455785db049e1032008c80d001600740a887e3056a00dc008829b00aa000c4078813112a00ec44a880f0a8600cc0ac81891376125c256802b100d00ce40785430d86117c3528895000e1c44386878b0eba2a54028818f0066258c4f8808f0709014640782c519d6193c4bf8385024e12e201dc5430006204c0a8825715061e3401d8051100e0e94328802a80ab1184408880f0092204c0df8811102638f42f9864512ee081a008c00b141e00dc15a801d0fc600440018c99156e2e0c40981510fea203c0c6803b100e3a14015403b82a2156c256852b00760fa43598627087a3abc2488d45007901460a8849709523a143dc855b0a5600ec4b2898707d23abc359403b8a5605442ad83e9095a1594363814f024a17bc1bf85d68057112401581cd007500460058a0f006e0ad400e87e3135a2adc23088110fea203c00889670be619144bb8a3d040d00460a8845d10261c144a082e9057e057c0084037901a00742d280770016007464c80b1111a01ec02a805102a21af45078003056a1f8c4098ab7117e02d45408036816301dc005801d1932157400185cf0b220ad43f181510dce1b1c03d803f00aa22fc50780b1102500de3fa88070f7200ac01b40b598420b8c5b64037889204bc0db80df006d02c65dd86c30a8e2f9c38b8755156e1fd4403808f020209ec2b68695008625dc28880b4811f0bb439382e109ba093203dc88d0aba19ec0a8814f0a4e36042f7802d085e0fa203bc00b003a169403d8077101901ee005801d0b4a283c15a87e30e0a) (q (ReplayFast.packedGroup 6 0x5640b8011000a0054005803f101a0c3c18880a7101200b415a87e30132203c02bc0650a860ffc48380950e6e015c1a7402d9012029c680880f06220c3c183807b191a150c13282710c320ffc37586430852024c43d802d005e0e5405789a91b1e15941178b3e81271364281850106c2024a03dc265060e1ba46758181151223c201fc103014a00fc15a880d0fc62cdc613890711ce33bc66a834e807f02940818011000a005401f82d5101a01ec3dc403f8c3200fa049c7330e7e126c2a18b0b0e4e23f40ae85e2807f203424d8b3705361bb44738cef19aa190c39988630e6e10a403d8af10e962a243dc803f025e0574049832d015a038c39340a58022001400a880f013318643348100809b140c01840158016029c40b800b002a013204ac5431a2a241c60a86c2811f145c28c872d006a1d343b880b1025e14cc5b8846a80af05844ce8036802b005400880050b9e1a442c883c3141e0ad42658cef0cca29443fa401580160054026c8090786203c3fa880d0586150c18986ef0a2e146409a8b370e6e2bc400d86c308b22fd200dc6c11872295a00ac011000a1864334855d07ca2d6c21485e9072a36bc5e9887b0a06131c264801b03c208040ef831f052e00f410f804d01e2048a002c0150016001404780c50cea38cc345849b00ad023e40b800500220054314800b1012136c22b8469073a0c62046c457097a009c1eb80370ea5021e26d8513172214743a8802788ae009a02bc23313b500164088015002200142a58057010e203a002c81700ae040c00a8011010e023450d850f011e1f3c3ef880f0e9e146437683071716335443187370ec61d7c58f88c10009023e00880150c5216fc04786c51632161c1b4833f02a6140c1e5408f8022005431483370b7e021c5a486c70ab20f6c6a383b10a42149425386b504a2284401885010dc502360088015010e002c52188d307b6142c5a48629092a124425a85bd017e0eac0bd858f051205dc0a486e2810f24141d48b1907ce029446a4057902e015c0438aa50ff9021e186809880af004400a86290b621d1c482840b140e2fdc5a781450aaa18a41e584c30a06140402b815306f5017e04789310a8a241c02f407b816a08d407b405f95da1b0c12e8bdb08da09dc70b4015802a205a013c46b00862e9200ac027002a1bac005851d00be20a441c84db0936115c32e812708d5017e013851d002a0044348800b00be20b422b84db020e34da02fc59b0dd6004434889890cba1e4c08183d509b6126c33581a4804f005450d880d002a040c546801500161bbc37583070c86009c02f80f70342108c34788cd17b1009e13280270d8e108c07b40158a260052028c19b1b6d005600a880c800b0a6c2c988e106fe00140768494802b002c0088691002a01ec15a85170a3220240438a0900a202343f6811b1081023614d86ed061e00d439e87610ed21e4404a880e80a30ad450485190a2e1ba4231808d0cbe304c028816c810f365450480870dda37a408d87b0810f118c043808d81fa210203dc80d0a2e146400a800b10121b24008869100f6023414d8a090dda0c3c01a873d101e20443b087690f2202566758005025209fc5e8408d87861bb203dc2711412146428b850f076a1ba404682650d8e01ec420866310c602d46d48095166e2bc205acd17013a0604465409589362cdc39e87990f8607a40ae832d14521dac07184a080f7282432b865f1826218c02882d505a61f0470c809d04d601ec24a405189360142046c6e90a32145c043895b0ffe21043318863166e2bc404680a90212116a046c49b166e145c28c873d0f3200d43d187c303d205745148615142d021e374849b0a32145c32b865f18261ff443182c300a1005640685190a2e143c0058015010e040c02f808d1c1e1bb2046c6ed061e1ccc04a405f80be18b40468580812b0ad424d87b100ca023e4b480ea810f002c01384ca802b146428b850f0022002c3748015056a202440886e90a32145c32f8c13010e05b202fc121162e017a043c5450936021a00ac8110016004401388090936190c609871f011e0b5416182d310b21edc00a85b9069a10843fb837f0745023e32f88631826002c404854509360044043c69100a31e4c4b480e915e21c9c089888508960cb41ac88ba804f346c13280950d8d0046384801100a2021c321800b022e0ad430f86dd09b222f407c82e90aae009c40b89591012204c05387e305fe01940f58203041a1bfc152868d091208545558bfe810f187c36e88bd01f2155c2f485e704060c82028c027102e002c05a82b5021e04940958051106e1fa437585190a2e126c03286ed19aa023c043406580ca2c82047c4ed088e2ffa043c76b19123a1c175889280a31b240058817004e02d415a810f024a04ac24d8af900a2126c07d85190a2e2be424d87eb09a633ac47d81a7010e023c431873d02261e2c2248bbf06720392095c2b5105220ac3f3891715f2225447d87f906fe1bac28785170a321254447808d013a1ef4097896119121dac187832e824b20bc41d88430fde1bac08dc5430936164c48386ed19aa2ecc58f83f716422ad45de410f8016205c01380b5056a2cd4595849b1026193407d883681fb198c33085190dd2241c6138b37069d02d601380110e12205c005810f016a2cd44ed40b5993a136424d841b0255) (ReplayFast.packedGroup 6 0x20a43f38027000620cc5e089c314aa1c4c15d8cef1d3e1fe41878033161a218c480882a802b00143f18015002f215441e4015893600143f1801502a2000c22b892f09e2012436140158fc6005460c800510a6211466a8cef00ad00563f1801510d62fc42fd4015800a1f8c1cd8015002e06b404b82c90f8d00565f880148093001440a898b0bf609d436740438d7a15242a384f70085005e00287dd1c16241c4f582790156269445388a900d6151c55a8be7002e07d443e4015800a1b0435f8049002a212a024c9070d862f0417b8182808b241c5e082f70f3e2b5439340338cd2157454e8389110d009e002883105de020200acb2100bd002e2ae800b0b760e3c1f38636802308d40a08d1680170654529867f176a35141ee84c28013203440487a9100d001e417849f1041001600a8007002200144e8849901f200240a8800b143e1422003c00b001200143f182b50022054402c810308ae2bbc26d84690696009c003861f0aae2cf40aa827905d222f45a08ab90f720274202850901de03cc09f82cd0bd21dec1cf8142800f001400487e3056a0544081845709b611a44c580630fc2019402c8033002215a45cf89e1000e002400287e3056a054408184db0066016422b8b9f13c2262c031806510822b7c36185530e2a1c340e3804c804f002400287e3056a0544081845709b611a41a5898b00c61f840328059006600442b486e7004e173c59e815504f20bac40989e1000e136c4f0845708d2262c0318aef0ffa01240228b790e25009e22b84db08d2262c03187e100ca01ec4f08027000f001c36140279082009c3fe407b9002009c4244059801200143f182b5006600440a886e704ae1afc360825904b6040c032898b15de136c3f0827508d20d2c043808d1026278403d8215048231041958307044a165442087c1167a02746c5814100b102363f084db10021ff44f089f100f5021e00280090fc6054415a8103131609d43f084db00ca096c12c86e7011a1444409807b0482192c221833080670044002855510b600142d28032808b1d24431809109c500ce002815100121f8c15a810301be115c00885690dce262c26d87e100c611a41a58033008a20043ff89e1010e2b7c36185530e221c3443181c70482192c4ba8699088e2aea043c009141d01ee1a78317181d01164c5806301be09640138044806700442aa8009000a187c33d80331679011622b84db08d21f842c8884913c201241a58b791912056c34b81c3103d009e12c87e109b62bbc22b8adf0b3a1c4438a87490ea602445d88019004d004600580a700222032003c54d0a9e1c44003897f0f062de40ad835e8023040c00482b5000a1f8c0a8845713161f840338011156e0112008c45709b611a41a9801d01be00dc00887530f1e1444064406781be017a022c0df008a2eec47640618d4a2d7c361404994a2199a022c6bf003a2adc5dd8547008721f45b0827c803708dc36340198a22062a00ac00b014d002600580a7000a002400d80150c3e0c0200ac0050012006c024801904ca0544081845709b611ac234805b06960054469855907b6388c39280d505fa03bc14b857d0dc500ee16c81750146345c72940198036099400c8004805b099416c85e08037001400481510036000c30f802d0206115c26d846906962cf40aa8175102621643fa880f17ca1f3a016c5570cf6035c04585e908ce31dc1a180548037006c00281510206115c022800908d211ac1a5805b002a00b438289d1093218a45f5832905fa2f4c14187950d8e16f42bc855907320a5417283b91c46036c24a402d9022115c23487e10fea203c45c8261102619144f089c1074a030200dc103008a0024002815108ae11a41a589051b5e0d240888633080a0a0c371401584ce1d5c5814009901a006c1328005002a0544016810308ae11ac02d878d111a002436c86d70c4e21d414982970b420b64674864118c21dfc2a8402d800a054426d801509b2327400d8265000a09c400586c71a022a2403380090ac620ac45786d910ea01e4452401b901a0054005804510121fd4002815100061f842e7802d102627844078543003500b6161800502a21f8422b846b08d2007400185cf0dce164440989e100361afc2b5856f17f600b4399866700c200ea00dc45708d20d4c235801d0d86006c3a9878f008603fa022c00502a2002c26d8808805b15cc35f8b2300f50056002800b002a012440688111012054422b85450d8609c4033829b102625f4499898b009a04ec0228730802b20340168811000a1c146d084d904e2040c00281510d22115c65685450fea0054235402d805a203203dcbfb10c500b6408800b000a0544138802d0206115c4c785f312ce1fd44998b5d009b2a843f08736805b20bc424880108ae136c2a2898b195a00562ce8c3f0d860074234801b06a61e5c38b8a290e8a253a008c88b0021001600580a7000a205a008c45708d20d4c5dd8a91004d001600a8011000a173c348800b0a3a202422b851309b6021c69b40158022001400a802d121a155c30c8b1908520f7433785ed077a31e44fc86a1117900b60058011000a005401682b5141e0f0c00280110d22002c40b87f5014e20245fa829f030200fc40782c1031a245428b851908b2023a01fc669013d00b62ab8619022e06cc2de8a85072a393443d84730099))) (q (q (ReplayFast.packedGroup 6 0x54416f8035007605d413787430cea32e42f880438146163201dc4df0a3d00d6000801900fe045403440198032005a010c00104ca05d452084450396260c16c894500c203d456180311a9a094433b844f0041006602180350022000c0a8880f00322a04024803b150220443dc88070f9e2314179804480770004484803a809300440a8880f0fea204440389030cb613e430184df118a196433981ae8033000c34881510b7a027c0628cb90be201240528cb910221f3c031880919ba26cc27c8603157a1c4c00c40a58002054419480a38696018c5bb880880eb380c000407380ea0002021c0350d2200040088151015200140538042809325ac3de40458cb22af4039404392d62022020ccbb101100d60088003002200ce2fd82308023005c40b880f002200d440988c900861e8418780448023205c40780330092203c01980010146004448480350fbe20443e780410c06180455e80448147028c019c03500662022051c011006a146c28e8cd500021cb43a686170aae2774485829b0f9e201c46f87b90956004c0594035902e203c01a80a3078602aa051c80f006a028c05240ab9192204a052c81103e2204a051c095002100d640b8011006a016440780a5078632e426588b70be2190c05188110aae1ce42f440a3802200d402c880f014a132c3218cb90be20f0c45b85bd014620442ab80ce8147000440780111216028a052c011012a203c01a80a3997220444048cd519ba0eba01ac817101e00d4024c3c300b20044376864311f21f7a01ac011012a00440248a1b1022195c2a5897912e622dc1ff8807021a088427c83810e7a00d43c8876912ba0f6409e85d50c06076a04ac5570129027e00087b310ce298a04cce4d151e0dd204ac8d300010126000837116ce298c04a89cb0179004600b8011101e203440b85431972183c3088cfb07fe008e65c8063014e2c3449240118022005c024880f0fea205c3e7880d16760c54011409589f62eb2008c017009200444078817101a1ee467d89c918da3454677812f09522c343998222802300040088870809306b4040880f102e20343488048812309c4000c7e3002e375c15a815105de000440988170f122564048409391e628fc1554091971e29545fe886317261c4a047cd9d00861daa000c2b5000102360c981688003005c1e7800080e7004c03940418a961b342ea84bb139d00ce27284570da21b3417882f319aa146c28e804510c60ff41f9875108dd00ae31c85bf02a6155c4954001802e023400b8817000201042d887e3005600ca046c66d0b05010602088091d16005a020c817008200042b486910fc6005c1df880f0f9e1b4427a84f30d9e33541d78811178e155c50a82c6810f13fc018407389be042c48140418fc6005c000805900e611842b48691010e02344238825100a096417782bf149e251c36781fb09e61c4c0208bc70cb20592046c033010f205c00085bf00570efc36787290be22044192802a80e716fc1b884ad16ce292431c8173165e00c422881c511b100160028072810300145dc407b800a31ba03bc0051b0901be00287a480d700142514069800a0332033c0050df10196002814a80c700143514061800a38e202fc00519250166002870680af00144014053800a1c2a026c0050f8d012e0028830808f00144224037800a208a013c00506090096002863e802b001441e4001901a005c00a800102a228dc40940158002000c0a8892f002d000600280271772009c4078015102e00142a180010fe207e4677802395ee1192000c69103ee000467d854307fe33bc399876d10c61d9439b8023004a0bb4096821b02be26ac59982790c2a00dc1998978800333ec2a183ff19de218c3a0846100020bac0b08d9318d22f2412e8b7d19e9000667d854307fe33bc431874108c21c4c3da815d008e00040378c70808f00143e38cfb0a860ffc43187410e6e118402686c1008e27ac029830d0dda012c4fd4053800a200c5a8841c809b001438986c304b2097401b880310de0d444da83f306fe0cea024ccfb1392150c0fc8049020a0c444fe8531016101262a183ff19f6119401a82f30ee203843684045965a13ac3934027804e001452e4027901a1f8c013886d002d010e30584e8804f00143f1802710a2135c0ee40279026009c00b87e3077e2a642ef803387863a7a013c813000a1f8c383801710d617c42fd855d0cd217a42f380cf0b6e350c09c80dc803b2fc416884ad117e39bc3e984d908fd005e0028814802b001400a8017003a20c440c815109be034a00ec005002a005c00e883d1c4a1fa441d883709360bd417b888b0da2014c4f3872b00660544013403388ae0182013c005107620f43668713018e1e1c41f88c711922ff43b58221172e30b42cc401d802a007415a8026803b005401982b5000a126c00e884e802f001400b883110521f9c00a886d105d005e02187e9000a005a021c2b500860054013c0330936009a021c005002a00cc0218857036a0b3c09087c68087001400a849b109e00cc00ec01d02a203ec40b401d920e126c22b84db1316037c033801d13c2222c23483530e2a1d4c3c780c8806700143f88c070fdd005640482b5000a219400a86750fc630640028823077601944838069161e2ad403b86bf0a8e2adc43e40279782011435f8042802b0ad400280151062) (ReplayFast.packedGroup 6 0x10402280388037000c009801b01a10096001801301a2002c41382c30e1e1ff2009c1210002004c01281750396142c033805b0b1a0d2c200880900c611c2012c00b0101004e00082650025002e001802901a20f0c0058059000200c400188590b721edc15c80250bc227644b88daf067a00bc4c24025923a00042dc87af082636bc10f802500c238ea012c5b900661ae43588251007a0092019c39708a500c60018859012e1eda017c09b084a0ee46e48a7c80530004132800b00060ae401484cf00572b3c11a86bb143a027446a8032805300040148dc31b82007600286bb12dd002e005801c80470b0c02b401d80060b0c3fa401b8002000c3db8859002612bc6f78daf067a2fdc2464019800209942858074802b0b543e0400b801600360008003099e21e411a80d9001a1aec50e8c628017000400c800305aa013402382650572030c11a8d1701b209ac0c086bb143a0c8c005861306fe0d1447b807500290066000801900b2099400182b90036007403a89830396142c1f5806101ea065c0138251005500764078041102e2034308860f0a3633ec01140198006006400080c3046a036404e80f70646125408c857b0985006e00082650006004c00cc2d50f71004e113800080170e645a340038006005a002c00105b2066c6e081210d1e007c1158e40800700640008013000a002c00185f1011600747284013800a000c0058013003308c40054013812200042f887230171002e40b8001000a002c0018013003600bc40484e50d9a17c404588130c1639ac2e78c3503fa00c400c402f802632e400d8e510002000c00285f1102e025426586430852015200dc01319720004001800b000a16c402185550be2022c02c861b0721004e00d89030025006e0098b85005e006a018c7cf0f12091c5e5851d011d006e000800b0036004c40b88c505d21b2c4a988130a2604c2017c0010006001400984970606275416d8b848037004c4818001000a000c2d885f10035004e018802f0026002c0244031805e004c728402f8002000c01785f10c42021427f848306d616146d78c36805f00040028003005e00fc1b580548027000400280030b62010c009862b0062021427f848306d600d40b78267146a2bfa00ec67b003900fe0008473017a021c241401b864a0152009c5b100860dbc58d803e8007000c00d81508007000c2fd800b0026012640b881110262b9c40340138006002c00980098bf6204440685450011004e00080030bf6013c36684d91bee000c2fd800b0d9a1b3c07388111502205c403880d0f9e1ee40248c6d19de13e4009829b1269013e00080050b72000c2fd86cd0d9e0ba440888ab0093205c40684cb151a31b4279865f1619006e4978003800600ec00d40038036002c0018675100e202449c880c8007006c002800b000619a448185f10039000e00080030cd215742dc891b0bba104c3d78059081a36bc00781bd03720a5201ec0010c3a2964334855d0b722f1448d84130f5e017c01e807901950076000855d1a3634042f4889b08ce1a3a00dc005003a147c00d804580f61364000855d1a361b1c44d83dd0855006e00e800b000a157402280010b9a006a022c00500730f9401c800102a2157468d8817113601742654039800215746e18dc11c6e3142019c00101b2345c0cf88ef043e398a00ec005000219a42ae804f1512226c34787af07ba16e423382168017001400e803314d6002c0a880391cd613944044039800205442d985550cf602845168a790b4e2c6c1c68389016d002e000800b000a00cc2d98555003a0e3c4798ca3007210e415580bb00a9002e0058005006616cc2aa838f11e616ac0228065009210da032c0010aaa27641b28dfe808b00140198093102d002e0028033000216cc04a8905001608da019c065006601940ab800100ca0014022801d095a047c034824b135e2d62034c065003a0014426886880cb01a4032400b812e002a034c001000a15740448045808a019600e851f101a32e43028064808b011400240538002099416c85bb055228bc71a8dc1033601f445586bb196a04740eb8077076e1eaa027cd0100010126543859e808b00041328dd30d8d00be2ae802f09f6078a021c0010aaa2e8201ac52102cd00a6000819b05b2013a00ec001000a00740a880030052240c2f880b90bf500a604880050e46007600e8029000a2fc40ab88f30c86132c40b40298052016400285b7071e2fc40ab8cb90aaa21742f8817d081100a60148004803b0014535801c8053374c1684019812230d427286cd03fa115c33a8cdd08d61c6c01487450f220f4c0364007800e01a2008c4e50da5001600b8001000a00640088151008a137c01a80c5197239ac2f88557009205d40214049808a0064008815109be00d47358557197217c440780530f9e1e3453487f50c862ce4489830700d500d60008045003200440a884df006a1b342f88e6b0aae1b1c6d78325136e248201ac045000200440a889030be22b3410c4005802e000400c8011006a011403f85cb000a19d43ba8cb90be201cc0248557014235b42c3840301310016000800502a101fe00c8053008a00440a8807f197217c426f8e6b0002155c2588a69167209a40e8809b02de2c0c24983ad0b1101fe0008083152d01a64b5882e808b0064008803b02a100d600080190022)) (q (ReplayFast.packedGroup 4 0x329c030817500ce16fc194802106e9002e0ce8000800f00140018007001201cc42c400780020024002815100060ae40ba826f022a1d0c0038023009600dc0e5806708ae127c5cc40078002002408a826f02ea001c005800d000200140a884e500060ae436882e9198a0a62006c00b0006127c16187f6800f00040068009022a09bc054800502a209944c182e90d9e1b4400385f509ca28ca006c001001209bc00182b902ea1d0c0028151003216fc4888023115a17c43ce82e90022002e44b8002801300140a880090076005a004c0171016001600182b9000a133c42c8009000209940154009800600140068858800b000400182b900121edc1a08265001e00140ba81cb130600b403080f5002a009c65382090016007c1ba81cf0f5a06044b98da88017000400180090f6e001400782b902ea09944a2834100161bf42ab8ac3153e27b2002c001000600243db800b0026370c6e086bb12de0014000800300121edc00580131b86370435d896f00a1003e000800300121edc15c801b02ea072c520898300ce2484042801f001e2814013401b8002000c00487b70016004c6e18dc100a60072009c2d500dd0026000800300260344012801b001205d408a85550b6a162c03887588013000c00980230016209c0128097101a181400d80090a3e) (ReplayFast.packedGroup 1 0x100060ae40028007099e1edc1328017001205d40e5898300ce03d41748027041202344868da9001600345258812801b00040e5898301ea))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2388763 : (runProg 6 (evenMask 217) (s2388763,get4 s2388763 0) p2388763).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1_H1_R1.H1 := by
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
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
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
  have Z263 := (m.upC 5 0 [21, 37] (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z277 := (m.upC 5 1 [13, 21] (by decide))
  have Z278 := (m.upC 5 1 [13, 37] (by decide))
  have Z279 := (m.upC 5 1 [21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [4, 7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.pinC 6 0 (by decide))
  have Z282 := (m.pinC 6 1 (by decide))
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
  have Z382 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z383 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z402 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z408 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z411 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z425 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z428 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z442 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z446 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z448 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z450 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z451 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z453 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z454 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z457 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z460 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z463 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z466 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z500 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z510 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z512 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z513 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z538 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z562 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z607 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z610 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z613 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z619 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z630 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z631 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z632 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z647 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z648 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z650 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z651 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z653 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z661 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z664 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z667 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z668 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z670 := (m.upC 13 1 [15, 9, 5] (by decide))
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
  have Z700 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z701 := (m.upC 14 0 [12, 6, 46] (by decide))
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
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z800 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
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
  have Z849 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z866 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z872 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z873 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z875 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z876 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z878 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z880 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z884 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z886 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z889 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z892 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z895 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z911 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z925 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z926 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z928 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z929 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z931 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z933 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z937 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z939 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z942 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z989 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z993 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z995 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1031 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1034 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1037 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1043 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1051 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1055 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1056 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1065 := (m.upC 21 0 [20, 29, 5] (by decide))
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
  have Z1168 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1190 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1193 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1216 := (m.sepC 24 (by decide))
  have Z1220 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1231 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1232 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1237 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1246 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1251 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1252 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1257 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1258 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1263 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1298 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1300 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1301 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1303 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1306 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1309 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1351 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1360 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1362 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1373 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1374 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
  have Z1376 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1377 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1379 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1380 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1382 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1384 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1386 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1387 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1388 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1390 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1391 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1392 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1393 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1394 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1395 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1403 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1404 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1409 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1415 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1424 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1481 := (m.sepC 29 (by decide))
  have Z1492 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1493 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1494 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1496 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1497 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1499 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1500 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1506 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1525 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1526 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1528 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1529 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1530 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1531 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1539 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1540 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1541 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1543 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1544 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1552 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1560 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1578 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1579 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1581 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1582 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1583 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1601 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1655 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1676 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1682 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1685 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1695 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1699 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1718 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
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
  have Z1749 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1774 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1775 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1783 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1806 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1834 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1835 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1842 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1845 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1883 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1889 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1895 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1902 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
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
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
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
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2072 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2081 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2277 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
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
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2522 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2528 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2531 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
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
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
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
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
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
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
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
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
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
  have Z3359 := (m.bitC 3 5 (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3621 := (m.bitC 32 0 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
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
  have Z3911 := (m.pairC 1 0 28 0 (by decide))
  have Z3912 := (m.pairC 1 1 28 0 (by decide))
  have Z3951 := (m.pairC 2 0 28 0 (by decide))
  have Z3952 := (m.pairC 2 1 28 0 (by decide))
  have Z3987 := (m.pairC 7 0 28 0 (by decide))
  have Z3988 := (m.pairC 7 1 28 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4048 := (m.pairC 25 0 26 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4065 := (m.pairC 26 0 35 0 (by decide))
  have Z4066 := (m.pairC 26 0 41 0 (by decide))
  have Z4070 := (m.pairC 26 0 49 0 (by decide))
  have Z4071 := (m.pairC 26 0 50 0 (by decide))
  have Z4072 := (m.pairC 26 0 52 0 (by decide))
  have Z4073 := (m.pairC 26 0 55 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 50 0 (by decide))
  have Z4148 := (m.pairC 49 0 52 0 (by decide))
  have Z4149 := (m.pairC 49 0 55 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 0 62 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4156 := (m.pairC 50 0 61 0 (by decide))
  have Z4157 := (m.pairC 50 0 62 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4160 := (m.pairC 52 0 61 0 (by decide))
  have Z4161 := (m.pairC 52 0 62 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h29 h32 h48 h52 h58 h59 h60 h61 h64 h93 h96 h105 h107 h122 h123 h125 h188
  have u29 := negOk (f:=f) (i:=29) (fun eq => h29 ((cell (p:=z) (x:=28) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u105 := negOk (f:=f) (i:=105) (fun eq => h105 ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u43 := (R u107 Z2170 107)
  have u112 := (R u48 Z2435 48)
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
  have u2 := (R (R Z3911 u29 29) u93 93)
  have u66 := (R (R Z3912 u29 29) u93 93)
  have u3 := (R (R Z3951 u29 29) u93 93)
  have u67 := (R (R Z3952 u29 29) u93 93)
  have u8 := (R (R Z3987 u29 29) u93 93)
  have u72 := (R (R Z3988 u29 29) u93 93)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u140 := (R Z3437 u213 213)
  have u148 := (R Z3512 u211 211)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u160 := (R Z3616 u210 210)
  have u161 := (R Z3621 u205 205)
  have u164 := (R Z3656 u211 211)
  have u170 := (R Z3708 u207 207)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2388763 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),Z4073,(R u1 Z15 1),(R u1 Z15 1)⟩,(R u70 Z1089 70),(R u70 Z1935 70),Z2761⟩,⟨Z460,Z1298,(R (R Z2167 u105 105) u122 122),Z2846⟩,⟨(R u7 Z691 7),(R (R Z1529 u93 93) u96 96),Z2363,(R Z3261 u125 125)⟩,⟨Z898,Z1749,Z2580,Z3639⟩⟩,⟨⟨⟨(R (R (R Z190 u66 66) u67 67) u72 72),Z4109,(R (R (R Z190 u66 66) u67 67) u72 72),(R (R (R Z190 u66 66) u67 67) u72 72)⟩,(R u7 Z1127 7),(R u7 Z1976 7),Z2785⟩,⟨(R u107 Z513 107),(R (R Z1346 u59 59) u155 155),Z2238,Z2890⟩,⟨(R u71 Z732 71),(R (R Z1583 u93 93) u96 96),(R u107 Z2419 107),Z3352⟩,⟨Z942,(R (R Z1820 u52 52) u164 164),Z2632,Z3811⟩⟩,⟨⟨⟨(R u1 Z370 1),Z4153,(R u1 Z370 1),(R u1 Z370 1)⟩,(R u32 Z1172 32),(R u48 Z2019 48),Z2805⟩,⟨Z576,(R u32 Z1380 32),(R (R Z2300 u61 61) u173 173),(R u57 Z2928 57)⟩,⟨(R u65 Z821 65),(R u65 Z1676 65),Z2488,Z3413⟩,⟨Z986,Z1841,Z2689,Z4026⟩⟩,⟨⟨Z428,(R u57 Z1232 57),Z2117,Z2823⟩,⟨(R u6 Z648 6),(R (R Z1423 u96 96) u124 124),(R u48 Z2333 48),(R (R Z3207 u122 122) u125 125)⟩,⟨Z863,(R Z1718 u2 2),(R u121 Z2529 121),Z3505⟩,⟨Z1037,Z1886,Z2738,Z4048⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R Z4079 u29 29) u93 93),(R u65 Z31 65),(R u65 Z31 65)⟩,(R u70 Z1097 70),(R u70 Z1944 70),Z2766⟩,⟨(R Z469 u66 66),Z1306,(R u107 Z2205 107),Z2855⟩,⟨(R u7 Z701 7),(R u32 Z1539 32),(R Z2377 u112 112),(R (R (R Z3315 u96 96) u112 112) u124 124)⟩,⟨Z911,Z1775,(R Z2589 u122 122),Z3645⟩⟩,⟨⟨⟨(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),Z4116,(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8)⟩,(R u71 Z1142 71),(R u71 Z1991 71),Z2790⟩,⟨Z527,Z1360,(R u60 (R u48 Z2242 48) 60),Z2900⟩,⟨(R u32 Z751 32),(R u32 Z1601 32),Z2424,Z3373⟩,⟨(R Z949 u67 67),Z1826,(R Z2642 u123 123),Z3824⟩⟩,⟨⟨⟨(R u1 Z382 1),Z4158,(R u1 Z382 1),(R u1 Z382 1)⟩,(R Z1186 u8 8),(R u48 Z2028 48),Z2809⟩,⟨(R (R Z601 u5 5) u29 29),(R u32 Z1387 32),Z2311,Z3158⟩,⟨(R u65 Z830 65),(R Z1687 u105 105),(R u57 Z2497 57),Z3424⟩,⟨Z993,Z1847,(R Z2697 u124 124),Z4031⟩⟩,⟨⟨Z437,(R u121 Z1252 121),(R (R Z2138 u58 58) u170 170),Z2833⟩,⟨(R u70 Z661 70),Z1481,Z2337,Z3231⟩,⟨Z875,Z1725,Z2541,Z3524⟩,⟨(R (R Z1056 u69 69) u93 93),(R Z1900 u69 69),(R Z2748 u125 125),Z4056⟩⟩⟩,⟨⟨⟨⟨Z141,(R (R Z4085 u29 29) u93 93),Z141,Z141⟩,(R u70 Z1103 70),(R u70 Z1950 70),Z2771⟩,⟨(R (R Z496 u3 3) u43 43),(R Z1317 u122 122),(R (R u107 (R Z2219 u105 105) 107) u123 123),Z2859⟩,⟨(R u71 Z717 71),(R u32 Z1544 32),(R u48 Z2384 48),Z3319⟩,⟨Z925,(R u107 Z1783 107),Z2594,Z3670⟩⟩,⟨⟨⟨(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),Z4121,(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72)⟩,(R u71 Z1150 71),(R u71 Z1999 71),Z2794⟩,⟨(R Z552 u140 140),(R Z1371 u123 123),(R u107 Z2258 107),Z2906⟩,⟨(R (R (R Z789 u72 72) u96 96) u112 112),(R (R (R u32 Z1613 32) u64 64) u160 160),(R u48 Z2437 48),Z3380⟩,⟨(R (R Z973 u52 52) u148 148),Z1830,Z2674,Z3868⟩⟩,⟨⟨⟨(R u65 Z402 65),Z4164,(R u65 Z402 65),(R u65 Z402 65)⟩,Z1202,Z2049,Z2813⟩,⟨Z619,(R u32 Z1392 32),(R (R Z2325 u105 105) u125 125),(R (R (R (R Z3181 u58 58) u61 61) u64 64) u190 190)⟩,⟨(R u65 Z837 65),Z1699,(R u57 Z2505 57),Z3443⟩,⟨Z999,Z1851,Z2703,Z4036⟩⟩,⟨⟨(R Z446 u2 2),Z1269,(R (R Z2143 u58 58) u170 170),Z2837⟩,⟨(R u70 Z670 70),(R u32 Z1496 32),(R u48 Z2342 48),(R (R (R Z3236 u59 59) u64 64) u191 191)⟩,⟨Z882,Z1733,(R (R (R Z2562 u52 52) u58 58) u178 178),Z3550⟩,⟨(R u6 Z1065 6),(R u6 Z1914 6),Z2753,Z4061⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z164 u2 2) u3 3) u8 8),Z4102,(R (R (R Z164 u2 2) u3 3) u8 8),(R (R (R Z164 u2 2) u3 3) u8 8)⟩,(R u7 Z1116 7),(R u7 Z1967 7),Z2781⟩,⟨Z506,(R Z1321 u122 122),(R u48 Z2234 48),(R (R Z2883 u64 64) u184 184)⟩,⟨(R u71 Z726 71),Z1578,(R u48 Z2392 48),Z3325⟩,⟨Z931,(R Z1795 u67 67),(R (R (R Z2619 u52 52) u59 59) u179 179),Z3696⟩⟩,⟨⟨⟨(R u71 Z312 71),Z4148,(R u71 Z312 71),(R u71 Z312 71)⟩,(R u71 Z1156 71),(R u71 Z2004 71),Z2801⟩,⟨Z562,Z1375,Z2277,Z2910⟩,⟨(R u1 Z795 1),(R u1 Z1655 1),(R (R (R u48 Z2458 48) u64 64) u176 176),Z3386⟩,⟨Z978,Z1835,Z2680,(R (R Z4018 u29 29) u93 93)⟩⟩,⟨⟨(R Z417 u105 105),(R u57 Z1220 57),(R u57 Z2072 57),Z2818⟩,⟨(R (R Z632 u69 69) u93 93),Z1403,Z2329,Z3199⟩,⟨Z854,Z1707,(R u121 Z2522 121),Z3491⟩,⟨Z1003,(R Z1874 u5 5),(R (R Z2725 u61 61) u181 181),Z4043⟩⟩,⟨⟨Z453,(R (R Z1291 u58 58) u154 154),Z2161,Z2841⟩,⟨(R u70 Z679 70),(R Z1506 u29 29),Z2348,Z3257⟩,⟨(R Z892 u66 66),(R Z1743 u66 66),Z2571,Z3611⟩,⟨(R u6 Z1074 6),(R u6 Z1921 6),Z2757,Z4066⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z4075,(R u1 Z16 1),(R u1 Z16 1)⟩,(R u70 Z1091 70),(R u70 Z1938 70),Z2762⟩,⟨Z463,Z1300,(R (R Z2168 u105 105) u122 122),Z2847⟩,⟨(R u7 Z694 7),(R (R Z1530 u93 93) u96 96),Z2365,(R (R Z3263 u123 123) u125 125)⟩,⟨Z902,Z1752,Z2583,Z3641⟩⟩,⟨⟨⟨(R u6 Z261 6),Z4111,(R u6 Z261 6),(R u6 Z261 6)⟩,(R u7 Z1129 7),(R u7 Z1977 7),Z2786⟩,⟨(R u107 Z516 107),(R (R Z1347 u59 59) u155 155),(R u60 Z2239 60),Z2892⟩,⟨Z735,(R (R Z1584 u93 93) u96 96),(R u107 Z2420 107),Z3353⟩,⟨(R Z945 u67 67),(R (R Z1823 u52 52) u164 164),Z2633,Z3816⟩⟩,⟨⟨⟨(R u1 Z373 1),Z4154,(R u1 Z373 1),(R u1 Z373 1)⟩,(R u32 Z1174 32),(R u48 Z2022 48),Z2806⟩,⟨Z577,(R u60 (R u32 Z1382 32) 60),(R (R Z2301 u61 61) u173 173),(R (R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61) u185 185)⟩,⟨(R u65 Z824 65),(R u65 Z1679 65),(R u57 Z2490 57),Z3415⟩,⟨Z988,Z1842,Z2692,Z4027⟩⟩,⟨⟨Z431,(R Z1237 u29 29),Z2122,Z2824⟩,⟨(R u6 Z650 6),(R (R Z1424 u96 96) u124 124),Z2334,(R (R Z3209 u122 122) u125 125)⟩,⟨(R Z866 u2 2),Z1721,(R u121 Z2531 121),Z3517⟩,⟨Z1043,Z1889,Z2742,(R (R Z4049 u29 29) u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R (R Z4081 u29 29) u93 93),(R u65 Z32 65),(R u65 Z32 65)⟩,(R u70 Z1099 70),(R u70 Z1946 70),Z2767⟩,⟨(R Z472 u66 66),Z1307,(R u107 Z2214 107),Z2856⟩,⟨(R u7 Z704 7),(R u32 Z1540 32),(R Z2379 u112 112),(R (R (R Z3316 u96 96) u112 112) u124 124)⟩,⟨Z913,(R u107 Z1777 107),(R Z2591 u122 122),Z3651⟩⟩,⟨⟨⟨(R u70 Z277 70),Z4117,(R u70 Z277 70),(R u70 Z277 70)⟩,(R u71 Z1144 71),(R u71 Z1993 71),Z2791⟩,⟨Z538,Z1362,(R u60 Z2243 60),Z2902⟩,⟨(R u48 Z752 48),(R (R (R u32 Z1609 32) u64 64) u160 160),(R u107 Z2425 107),Z3375⟩,⟨(R Z950 u67 67),Z1827,(R Z2644 u123 123),Z3825⟩⟩,⟨⟨⟨(R u1 Z383 1),Z4160,(R u1 Z383 1),(R u1 Z383 1)⟩,Z1190,(R Z2034 u8 8),Z2810⟩,⟨Z607,(R u60 (R u32 Z1388 32) 60),Z2317,Z3178⟩,⟨(R u65 Z832 65),Z1693,(R u57 Z2499 57),Z3425⟩,⟨Z995,Z1848,(R Z2698 u124 124),Z4032⟩⟩,⟨⟨Z440,(R u121 Z1257 121),(R (R Z2140 u58 58) u170 170),Z2834⟩,⟨(R u70 Z664 70),(R u32 Z1492 32),Z2339,(R (R (R (R Z3232 u59 59) u61 61) u64 64) u191 191)⟩,⟨Z876,Z1727,Z2547,Z3525⟩,⟨Z1057,(R Z1901 u69 69),(R Z2750 u125 125),Z4057⟩⟩⟩,⟨⟨⟨⟨Z161,(R (R Z4086 u29 29) u93 93),Z161,Z161⟩,Z1105,(R u70 Z1951 70),Z2776⟩,⟨(R (R Z500 u3 3) u43 43),(R Z1318 u122 122),(R (R u107 (R Z2220 u105 105) 107) u123 123),Z2862⟩,⟨(R u71 Z720 71),Z1552,(R u48 Z2385 48),Z3320⟩,⟨Z926,Z1784,(R (R (R Z2615 u52 52) u59 59) u179 179),Z3689⟩⟩,⟨⟨⟨(R u7 Z297 7),Z4122,(R u7 Z297 7),(R u7 Z297 7)⟩,(R u71 Z1152 71),(R u71 Z2000 71),Z2796⟩,⟨(R Z553 u140 140),(R Z1372 u123 123),Z2264,Z2907⟩,⟨(R (R (R Z790 u72 72) u96 96) u112 112),(R u1 Z1644 1),(R u48 Z2439 48),Z3382⟩,⟨(R (R Z975 u52 52) u148 148),Z1832,Z2676,Z4015⟩⟩,⟨⟨⟨(R u65 Z405 65),Z4167,(R u65 Z405 65),(R u65 Z405 65)⟩,(R (R Z1210 u72 72) u96 96),(R (R Z2059 u72 72) u112 112),Z2814⟩,⟨(R (R Z627 u69 69) u93 93),(R u60 (R u32 Z1393 32) 60),(R Z2326 u125 125),(R (R (R Z3183 u58 58) u61 61) u190 190)⟩,⟨Z840,Z1701,(R u57 Z2506 57),Z3445⟩,⟨Z1000,Z1852,Z2706,Z4037⟩⟩,⟨⟨Z448,Z1274,Z2154,Z2838⟩,⟨(R u70 Z674 70),(R u32 Z1497 32),(R u48 Z2343 48),Z3245⟩,⟨Z884,Z1736,(R (R (R Z2563 u52 52) u58 58) u178 178),Z3555⟩,⟨(R u6 Z1069 6),(R u6 Z1915 6),Z2754,Z4062⟩⟩⟩,⟨⟨⟨⟨Z187,Z4106,Z187,Z187⟩,(R u7 Z1118 7),(R u7 Z1968 7),Z2782⟩,⟨(R u107 Z507 107),Z1322,(R u60 (R u48 Z2235 48) 60),(R (R (R Z2884 u52 52) u64 64) u184 184)⟩,⟨(R u71 Z727 71),Z1579,Z2396,Z3327⟩,⟨Z933,Z1799,Z2624,Z3750⟩⟩,⟨⟨⟨(R u71 Z313 71),Z4149,(R u71 Z313 71),(R u71 Z313 71)⟩,Z1158,Z2005,Z2802⟩,⟨Z563,(R u32 Z1376 32),Z2278,Z2911⟩,⟨(R u1 Z800 1),(R Z1661 u161 161),(R (R (R u48 Z2459 48) u64 64) u176 176),Z3388⟩,⟨Z981,Z1836,Z2683,Z4020⟩⟩,⟨⟨Z421,(R u57 Z1225 57),(R u57 Z2074 57),Z2819⟩,⟨Z633,Z1404,(R u48 Z2330 48),Z3200⟩,⟨Z856,Z1710,(R u121 Z2523 121),Z3495⟩,⟨(R (R Z1025 u5 5) u29 29),(R Z1875 u5 5),(R (R Z2726 u61 61) u181 181),Z4044⟩⟩,⟨⟨Z454,(R (R Z1292 u58 58) u154 154),(R (R Z2164 u105 105) u122 122),Z2843⟩,⟨Z682,Z1525,Z2360,(R (R Z3258 u123 123) u125 125)⟩,⟨(R Z894 u66 66),(R Z1744 u66 66),Z2573,Z3613⟩,⟨(R u6 Z1076 6),(R u6 Z1923 6),Z2758,Z4070⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),Z4076,(R u1 Z17 1),(R u1 Z17 1)⟩,(R u70 Z1093 70),(R u70 Z1940 70),Z2764⟩,⟨Z466,Z1301,(R u107 Z2201 107),Z2849⟩,⟨(R u7 Z695 7),(R (R Z1531 u93 93) u96 96),Z2372,Z3292⟩,⟨Z905,(R (R Z1768 u3 3) u43 43),Z2586,Z3642⟩⟩,⟨⟨⟨(R u6 Z262 6),Z4112,(R u6 Z262 6),(R u6 Z262 6)⟩,(R u7 Z1130 7),(R u7 Z1978 7),Z2787⟩,⟨(R u107 Z519 107),Z1351,(R u60 (R u48 Z2240 48) 60),Z2893⟩,⟨(R u48 Z746 48),(R Z1586 u93 93),(R u107 Z2421 107),Z3359⟩,⟨(R Z947 u67 67),(R (R Z1824 u52 52) u164 164),Z2639,Z3817⟩⟩,⟨⟨⟨(R u1 Z376 1),Z4156,(R u1 Z376 1),(R u1 Z376 1)⟩,(R u32 Z1178 32),Z2023,Z2807⟩,⟨Z578,(R u60 Z1384 60),(R (R Z2302 u61 61) u173 173),(R u121 Z2943 121)⟩,⟨(R u65 Z826 65),(R u65 Z1682 65),(R u57 Z2493 57),Z3417⟩,⟨Z989,Z1845,(R Z2694 u124 124),Z4028⟩⟩,⟨⟨Z433,(R u121 Z1246 121),Z2126,Z2829⟩,⟨(R u6 Z651 6),(R (R Z1426 u96 96) u124 124),Z2335,(R Z3210 u122 122)⟩,⟨Z872,Z1722,(R u121 Z2532 121),Z3519⟩,⟨(R (R Z1051 u69 69) u93 93),Z1892,Z2745,Z4051⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R (R Z4083 u29 29) u93 93),(R u65 Z33 65),(R u65 Z33 65)⟩,(R u70 Z1100 70),(R u70 Z1947 70),Z2768⟩,⟨Z474,Z1309,(R (R u107 (R Z2217 u105 105) 107) u123 123),Z2857⟩,⟨(R u7 Z706 7),(R u32 Z1541 32),(R Z2381 u112 112),Z3317⟩,⟨Z916,Z1778,(R Z2592 u122 122),Z3663⟩⟩,⟨⟨⟨(R u70 Z278 70),Z4118,(R u70 Z278 70),(R u70 Z278 70)⟩,(R u71 Z1146 71),(R u71 Z1994 71),Z2792⟩,⟨(R Z550 u140 140),Z1365,(R u107 Z2251 107),Z2903⟩,⟨(R u48 (R u32 Z755 32) 48),(R (R (R u32 Z1610 32) u64 64) u160 160),(R u107 Z2427 107),Z3376⟩,⟨Z951,Z1828,(R Z2645 u123 123),Z3854⟩⟩,⟨⟨⟨(R u65 Z396 65),Z4161,(R u65 Z396 65),(R u65 Z396 65)⟩,Z1193,Z2038,Z2811⟩,⟨Z610,(R u60 Z1390 60),(R (R Z2323 u105 105) u125 125),(R (R (R (R Z3179 u58 58) u61 61) u64 64) u190 190)⟩,⟨(R u65 Z834 65),Z1695,(R u57 Z2502 57),Z3427⟩,⟨Z997,Z1849,(R Z2699 u124 124),Z4033⟩⟩,⟨⟨(R Z442 u2 2),(R u121 Z1258 121),(R (R Z2141 u58 58) u170 170),Z2835⟩,⟨(R u70 Z667 70),(R u32 Z1493 32),(R u48 Z2340 48),(R (R (R (R Z3233 u59 59) u61 61) u64 64) u191 191)⟩,⟨Z878,Z1730,Z2548,Z3545⟩,⟨(R u6 Z1060 6),(R Z1902 u69 69),(R Z2751 u125 125),Z4058⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z162 u2 2) u3 3) u8 8),(R (R Z4088 u29 29) u93 93),(R (R (R Z162 u2 2) u3 3) u8 8),(R (R (R Z162 u2 2) u3 3) u8 8)⟩,Z1110,Z1952,Z2777⟩,⟨Z503,(R Z1319 u122 122),(R (R u107 (R Z2222 u105 105) 107) u123 123),(R (R (R Z2880 u52 52) u64 64) u184 184)⟩,⟨(R u71 Z721 71),Z1553,(R u48 Z2386 48),Z3321⟩,⟨Z928,(R u107 Z1786 107),(R (R (R Z2616 u52 52) u59 59) u179 179),Z3690⟩⟩,⟨⟨⟨(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),Z4138,(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8)⟩,(R u71 Z1153 71),(R u71 Z2002 71),Z2797⟩,⟨Z555,(R Z1373 u123 123),(R (R Z2275 u112 112) u124 124),Z2908⟩,⟨(R (R (R Z791 u72 72) u96 96) u112 112),(R u1 Z1647 1),(R u48 Z2444 48),Z3384⟩,⟨(R (R Z976 u52 52) u148 148),Z1833,Z2677,Z4016⟩⟩,⟨⟨(R u65 Z408 65),(R (R Z1213 u72 72) u96 96),(R (R Z2061 u72 72) u112 112),Z2815⟩,⟨(R (R Z630 u69 69) u93 93),(R u60 (R u32 Z1394 32) 60),(R (R Z2327 u105 105) u125 125),(R (R (R Z3184 u58 58) u64 64) u190 190)⟩,⟨Z845,Z1704,(R u121 Z2516 121),Z3446⟩,⟨Z1001,Z1860,(R (R Z2721 u61 61) u181 181),Z4041⟩⟩,⟨⟨Z450,Z1275,Z2156,Z2839⟩,⟨(R u70 Z676 70),Z1499,(R u48 Z2345 48),Z3246⟩,⟨Z886,(R Z1741 u66 66),(R (R (R Z2565 u52 52) u58 58) u178 178),Z3557⟩,⟨(R u6 Z1071 6),(R u6 Z1918 6),Z2755,(R (R Z4063 u29 29) u93 93)⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z188 u66 66) u67 67) u72 72),Z4107,(R (R (R Z188 u66 66) u67 67) u72 72),(R (R (R Z188 u66 66) u67 67) u72 72)⟩,(R u7 Z1120 7),(R u7 Z1973 7),Z2783⟩,⟨(R u107 Z510 107),(R (R Z1344 u59 59) u155 155),(R u48 Z2236 48),(R (R (R Z2885 u52 52) u64 64) u184 184)⟩,⟨(R u71 Z729 71),(R (R Z1581 u93 93) u96 96),Z2398,Z3328⟩,⟨Z937,Z1800,Z2626,Z3756⟩⟩,⟨⟨⟨(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),Z4151,(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72)⟩,Z1163,Z2011,Z2803⟩,⟨Z574,Z1377,(R (R Z2297 u61 61) u173 173),(R u57 Z2926 57)⟩,⟨(R u1 Z804 1),(R u65 Z1670 65),(R (R (R u48 Z2460 48) u64 64) u176 176),Z3390⟩,⟨Z982,Z1837,Z2685,Z4021⟩⟩,⟨⟨Z424,(R u57 Z1226 57),(R u57 Z2081 57),Z2820⟩,⟨(R u6 Z638 6),Z1409,(R u48 Z2331 48),(R (R Z3205 u122 122) u125 125)⟩,⟨Z858,(R Z1715 u2 2),(R u121 Z2525 121),Z3500⟩,⟨Z1031,Z1880,Z2729,Z4046⟩⟩,⟨⟨Z457,(R (R Z1293 u58 58) u154 154),(R Z2165 u105 105),Z2844⟩,⟨Z686,Z1526,Z2361,(R (R Z3259 u123 123) u125 125)⟩,⟨(R Z895 u66 66),(R Z1745 u66 66),Z2574,Z3632⟩,⟨(R u6 Z1077 6),(R u6 Z1924 6),Z2759,Z4071⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),(R (R Z4078 u29 29) u93 93),(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5)⟩,(R u70 Z1095 70),(R u70 Z1941 70),Z2765⟩,⟨(R Z468 u66 66),Z1303,(R u107 Z2203 107),Z2850⟩,⟨(R u7 Z700 7),Z1534,Z2374,(R (R (R Z3313 u96 96) u112 112) u124 124)⟩,⟨Z907,(R u107 Z1774 107),(R Z2588 u122 122),Z3644⟩⟩,⟨⟨⟨(R u6 Z263 6),Z4114,(R u6 Z263 6),(R u6 Z263 6)⟩,(R u71 Z1139 71),(R u71 Z1988 71),Z2788⟩,⟨(R Z521 u67 67),Z1354,(R u48 Z2241 48),Z2896⟩,⟨(R u48 (R u32 Z749 32) 48),(R u32 Z1595 32),Z2422,Z3372⟩,⟨(R Z948 u67 67),(R (R Z1825 u52 52) u164 164),(R Z2641 u123 123),Z3823⟩⟩,⟨⟨⟨(R u1 Z377 1),Z4157,(R u1 Z377 1),(R u1 Z377 1)⟩,(R u32 Z1181 32),(R u48 Z2025 48),Z2808⟩,⟨Z579,(R u32 Z1386 32),Z2304,(R (R (R (R u121 (R Z2945 u105 105) 121) u122 122) u123 123) u125 125)⟩,⟨(R u65 Z828 65),(R u65 Z1685 65),(R u57 Z2496 57),Z3422⟩,⟨Z992,Z1846,(R Z2695 u124 124),Z4030⟩⟩,⟨⟨Z434,(R u121 Z1251 121),Z2135,Z2832⟩,⟨(R u6 Z653 6),(R (R Z1427 u96 96) u124 124),Z2336,Z3211⟩,⟨Z873,Z1724,Z2537,Z3521⟩,⟨(R (R Z1055 u69 69) u93 93),Z1895,(R Z2747 u125 125),Z4052⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),(R (R Z4084 u29 29) u93 93),(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69)⟩,(R u70 Z1102 70),(R u70 Z1949 70),Z2770⟩,⟨Z480,Z1312,(R u107 (R Z2218 u105 105) 107),Z2858⟩,⟨(R u71 Z714 71),(R u32 Z1543 32),Z2382,Z3318⟩,⟨(R Z919 u3 3),(R u107 Z1780 107),(R Z2593 u122 122),Z3665⟩⟩,⟨⟨⟨(R u70 Z279 70),Z4119,(R u70 Z279 70),(R u70 Z279 70)⟩,(R u71 Z1148 71),(R u71 Z1997 71),Z2793⟩,⟨(R Z551 u140 140),(R Z1370 u123 123),(R u107 Z2253 107),Z2905⟩,⟨(R u48 (R u32 Z758 32) 48),(R (R (R u32 Z1612 32) u64 64) u160 160),(R Z2432 u112 112),Z3378⟩,⟨Z952,Z1829,(R Z2646 u123 123),Z3866⟩⟩,⟨⟨⟨(R u65 Z399 65),Z4163,(R u65 Z399 65),(R u65 Z399 65)⟩,Z1196,Z2043,Z2812⟩,⟨Z613,(R u60 Z1391 60),(R Z2324 u105 105),(R (R (R (R Z3180 u58 58) u61 61) u64 64) u190 190)⟩,⟨(R u65 Z835 65),Z1698,(R u57 Z2503 57),Z3441⟩,⟨Z998,Z1850,Z2700,(R (R Z4034 u29 29) u93 93)⟩⟩,⟨⟨(R Z443 u2 2),(R Z1263 u93 93),(R (R Z2142 u58 58) u170 170),Z2836⟩,⟨(R u70 Z668 70),(R u32 Z1494 32),(R u48 Z2341 48),(R (R (R (R Z3234 u59 59) u61 61) u64 64) u191 191)⟩,⟨Z880,Z1731,Z2551,Z3547⟩,⟨(R u6 Z1063 6),(R u6 Z1912 6),(R Z2752 u125 125),Z4059⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z163 u2 2) u3 3) u8 8),(R (R Z4089 u29 29) u93 93),(R (R (R Z163 u2 2) u3 3) u8 8),(R (R (R Z163 u2 2) u3 3) u8 8)⟩,(R u7 Z1113 7),Z1958,Z2780⟩,⟨(R u107 Z504 107),(R Z1320 u122 122),Z2223,(R (R (R Z2881 u52 52) u64 64) u184 184)⟩,⟨(R u71 Z723 71),(R Z1560 u29 29),(R u48 Z2390 48),Z3323⟩,⟨Z929,(R u107 Z1789 107),(R (R (R Z2618 u52 52) u59 59) u179 179),Z3691⟩⟩,⟨⟨⟨(R u71 Z311 71),Z4147,(R u71 Z311 71),(R u71 Z311 71)⟩,(R u71 Z1155 71),(R u71 Z2003 71),Z2800⟩,⟨Z556,(R Z1374 u123 123),Z2276,Z2909⟩,⟨Z792,(R u1 Z1653 1),(R (R (R u48 Z2456 48) u64 64) u176 176),Z3385⟩,⟨(R (R Z977 u52 52) u148 148),Z1834,Z2679,Z4017⟩⟩,⟨⟨(R u65 Z411 65),Z1216,(R u57 Z2070 57),Z2817⟩,⟨(R (R Z631 u69 69) u93 93),(R u60 Z1395 60),(R (R Z2328 u105 105) u125 125),Z3198⟩,⟨Z849,Z1705,(R u121 Z2519 121),Z3488⟩,⟨Z1002,Z1869,(R (R Z2722 u61 61) u181 181),Z4042⟩⟩,⟨⟨Z451,Z1277,Z2158,Z2840⟩,⟨(R u70 Z677 70),Z1500,Z2346,Z3247⟩,⟨Z889,(R Z1742 u66 66),Z2570,Z3602⟩,⟨(R u6 Z1073 6),(R u6 Z1920 6),Z2756,Z4065⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z189 u66 66) u67 67) u72 72),Z4108,(R (R (R Z189 u66 66) u67 67) u72 72),(R (R (R Z189 u66 66) u67 67) u72 72)⟩,(R u7 Z1122 7),(R u7 Z1974 7),Z2784⟩,⟨Z512,(R (R Z1345 u59 59) u155 155),(R u60 Z2237 60),Z2887⟩,⟨(R u71 Z730 71),(R (R Z1582 u93 93) u96 96),(R Z2408 u43 43),Z3351⟩,⟨Z939,Z1806,Z2627,Z3810⟩⟩,⟨⟨⟨Z368,Z4152,Z368,Z368⟩,(R u32 Z1168 32),(R u48 Z2016 48),Z2804⟩,⟨Z575,(R u60 Z1379 60),(R (R Z2299 u61 61) u173 173),(R u57 Z2927 57)⟩,⟨(R u1 Z806 1),(R u65 Z1673 65),(R (R (R u48 Z2461 48) u64 64) u176 176),Z3412⟩,⟨Z984,Z1839,Z2686,Z4025⟩⟩,⟨⟨Z425,(R u57 Z1231 57),(R u57 Z2083 57),Z2821⟩,⟨(R u6 Z647 6),Z1415,(R u48 Z2332 48),(R (R Z3206 u122 122) u125 125)⟩,⟨Z860,(R Z1716 u2 2),(R u121 Z2528 121),Z3501⟩,⟨Z1034,Z1883,Z2732,Z4047⟩⟩,⟨⟨Z459,(R (R Z1295 u58 58) u154 154),(R (R Z2166 u105 105) u122 122),Z2845⟩,⟨(R u7 Z688 7),(R (R Z1528 u93 93) u96 96),Z2362,(R (R Z3260 u123 123) u125 125)⟩,⟨(R Z896 u66 66),Z1746,Z2579,Z3633⟩,⟨(R u70 Z1086 70),(R u6 Z1925 6),Z2760,Z4072⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2388763 ok2388763)
