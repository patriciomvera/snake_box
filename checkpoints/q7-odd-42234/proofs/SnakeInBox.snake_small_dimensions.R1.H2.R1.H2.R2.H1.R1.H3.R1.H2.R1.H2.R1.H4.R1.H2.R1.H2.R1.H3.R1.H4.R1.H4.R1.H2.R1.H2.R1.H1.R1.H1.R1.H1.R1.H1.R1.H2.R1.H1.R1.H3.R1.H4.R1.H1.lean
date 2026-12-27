import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H4_R1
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
private def s2471401 : Store4 := (node (node (node (node (node (node (lf 286727) (lf 1080995317645164718) (lf 286727) (lf 286727)) (node (lf 55528894275619) (lf 3506545) (lf 55528894275619) (lf 55528894275619)) (lf 139101174472885) (lf 12617996332616565440534)) (node (node (lf 9961593105864873607174) (lf 141304224653533) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 32438747504683) (lf 10201653272) (lf 32438747504683) (lf 32438747504683)) (lf 6644359235) (lf 121510733455517)) (node (node (lf 2080579607) (lf 3473689) (lf 2080579607) (lf 2080579607)) (node (lf 62126769446953) (lf 116558433779736) (lf 62126769446953) (lf 62126769446953)) (lf 12101424440460528091144) (lf 59930162274341)) (node (node (lf 12684894365) (lf 3178821) (lf 12684894365) (lf 12684894365)) (node (lf 136901614280873) (lf 117661971955796) (lf 136901614280873) (lf 136901614280873)) (lf 14966989007) (lf 9150666052579047833768))) (node (node (node (lf 172037) (lf 132507192074449) (lf 172037) (lf 172037)) (node (lf 125906229502117) (lf 3506557) (lf 125906229502117) (lf 125906229502117)) (lf 4362592303) (lf 1745049)) (node (node (lf 1187977) (lf 141304224751809) (lf 1187977) (lf 1187977)) (node (lf 3020251173) (lf 14630838362) (lf 3020251173) (lf 3020251173)) (lf 55531042021443) (lf 6376054863)) (node (node (lf 18143619751945) (lf 3162407) (lf 18143619751945) (lf 18143619751945)) (node (lf 8855301943827363070096) (lf 125355600674856) (lf 8855301943827363070096) (lf 8855301943827363070096)) (lf 1486230763086635074) (lf 1062975421309026468)) (node (node (lf 6375858207) (lf 3211601) (lf 6375858207) (lf 6375858207)) (node (lf 11584834534455804051482) (lf 126458467762266) (lf 11584834534455804051482) (lf 11584834534455804051482)) (lf 14027432137) (lf 62129722662957))) (node (node (node (lf 1122313) (lf 811091) (lf 1122313) (lf 1122313)) (node (lf 96218610196643) (lf 11274616837) (lf 96218610196643) (lf 96218610196643)) (lf 105015844126878) (lf 12765570287405265141786)) (node (node (lf 10403111059) (lf 3293443) (lf 10403111059) (lf 10403111059)) (node (lf 15906218149) (lf 11275477032) (lf 15906218149) (lf 15906218149)) (lf 125908377247941) (lf 1826977)) (node (node (lf 10404224882845128286226) (lf 3211569) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 837768498751226002) (lf 16644472884) (lf 837768498751226002) (lf 837768498751226002)) (lf 5167996997) (lf 135805726941383)) (node (node (lf 10625612834976808796176) (lf 3391835) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 846779546229620890) (lf 16913350780) (lf 846779546229620890) (lf 846779546229620890)) (lf 14698586323) (lf 139104396091621))) (node (node (node (lf 1417361) (lf 17249018103) (lf 1417361) (lf 1417361)) (node (lf 97318121824421) (lf 15301640197) (lf 97318121824421) (lf 97318121824421)) (lf 141300197744801) (lf 1810525)) (node (node (lf 83418980732527781374738436) (lf 3326221) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 12819243183) (lf 15302008932) (lf 12819243183) (lf 12819243183)) (lf 98531217821735768159698950) (lf 6913024067)) (node (node (lf 1286173) (lf 3440955) (lf 1286173) (lf 1286173)) (node (lf 846777897163571364) (lf 119859653066816) (lf 846777897163571364) (lf 846777897163571364)) (lf 14832738501) (lf 136904835915945)) (node (node (lf 3422871587) (lf 3359079) (lf 3422871587) (lf 3422871587)) (lf 68723570810925) (lf 1531270608053633044) (lf 62129856897071)))) (node (node (node (node (lf 1204357) (lf 62129856946225) (lf 1204357) (lf 1204357)) (node (lf 55528894341157) (lf 3473779) (lf 55528894341157) (lf 55528894341157)) (lf 139100905971869) (lf 9076798001593970114710)) (node (node (lf 1302663) (lf 140754468700348) (lf 1302663) (lf 1302663)) (node (lf 129204361732267) (lf 12080701492) (lf 129204361732267) (lf 129204361732267)) (lf 13624713411) (lf 16980353237)) (node (node (lf 5838659603) (lf 3195163) (lf 5838659603) (lf 5838659603)) (node (lf 106114751783085) (lf 126454038577176) (lf 106114751783085) (lf 106114751783085)) (lf 1477224663142137864) (lf 13134568224772871192612)) (node (node (lf 14832607389) (lf 3211591) (lf 14832607389) (lf 14832607389)) (node (lf 136902151184537) (lf 15705210964) (lf 136902151184537) (lf 136902151184537)) (lf 16040714443) (lf 131407546245291))) (node (node (node (lf 1220741) (lf 132507057856721) (lf 1220741) (lf 1220741)) (node (lf 8412526040113556504708) (lf 3408255) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 4362592287) (lf 1646745)) (node (node (lf 1204243) (lf 17249018097) (lf 1204243) (lf 1204243)) (node (lf 7315267629) (lf 15436144742) (lf 7315267629) (lf 7315267629)) (lf 55531042086981) (lf 14967070927)) (node (node (lf 1261025489527668744) (lf 3375401) (lf 1261025489527668744) (lf 1261025489527668744)) (node (lf 3557187619) (lf 16644374568) (lf 3557187619) (lf 3557187619)) (lf 129206509478091) (lf 56631493189671)) (node (node (lf 12819112095) (lf 3391829) (lf 12819112095) (lf 12819112095)) (node (lf 105016045559979) (lf 138553095848026) (lf 105016045559979) (lf 105016045559979)) (lf 8855378520966094717072) (lf 68726792429613))) (node (node (node (lf 110512261243017) (lf 2023651) (lf 110512261243017) (lf 110512261243017)) (node (lf 783718705347707014) (lf 12482723845) (lf 783718705347707014) (lf 783718705347707014)) (lf 35738356162593) (lf 121510733439179)) (node (node (lf 7748434236364146507923) (lf 3449251) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 3288719403) (lf 12483436602) (lf 3288719403) (lf 3288719403)) (lf 8412670172895966150788) (lf 1810641)) (node (node (lf 120407194837147) (lf 3424565) (lf 120407194837147) (lf 120407194837147)) (node (lf 1387141674136125476) (lf 116560715481146) (lf 1387141674136125476) (lf 1387141674136125476)) (lf 6241787981) (lf 8781695141208057757862)) (node (node (lf 10805829785) (lf 3277149) (lf 10805829785) (lf 10805829785)) (lf 35738222026797) (lf 14430134467) (lf 139104396091565))) (node (node (node (lf 1679493) (lf 16712130745) (lf 1679493) (lf 1679493)) (node (lf 128105521160359) (lf 1916933) (lf 128105521160359) (lf 128105521160359)) (lf 106115288670369) (lf 68725718605901)) (node (node (lf 117108525670547) (lf 3260687) (lf 117108525670547) (lf 117108525670547)) (node (lf 16040452267) (lf 1917073) (lf 16040452267) (lf 16040452267)) (lf 127007486173379) (lf 15772459235)) (node (node (lf 6241361947) (lf 3195197) (lf 6241361947) (lf 6241361947)) (node (lf 846777897163456660) (lf 131954281152576) (lf 846777897163456660) (lf 846777897163456660)) (lf 1695823) (lf 132506789388457)) (node (node (lf 87650737709102135901454371) (lf 3506535) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (lf 95509714816837451367415836) (lf 14832804037) (lf 7449927727)))) (node (node (node (node (lf 1335431) (lf 13577312605488510795824) (lf 1335431) (lf 1335431)) (node (lf 99517145063587) (lf 3449251) (lf 99517145063587) (lf 99517145063587)) (lf 9298023808194401632412) (lf 1761481)) (node (node (lf 1695903) (lf 25636487262) (lf 1695903) (lf 1695903)) (node (lf 102816082649251) (lf 12886007872) (lf 102816082649251) (lf 102816082649251)) (lf 15235342531) (lf 139103053717709)) (node (node (lf 118208171532435) (lf 3178785) (lf 118208171532435) (lf 118208171532435)) (node (lf 132504104607919) (lf 138548666662936) (lf 132504104607919) (lf 132504104607919)) (lf 110514274869385) (lf 125909316706469)) (node (node (lf 2214846487) (lf 3424585) (lf 2214846487) (lf 2214846487)) (node (lf 1116998273120764056) (lf 119861129461846) (lf 1116998273120764056) (lf 1116998273120764056)) (lf 8781650092566125297862) (lf 1071986469458690250))) (node (node (node (lf 73735) (lf 141303419314353) (lf 73735) (lf 73735)) (node (lf 56627600613411) (lf 3539327) (lf 56627600613411) (lf 56627600613411)) (lf 4228341791) (lf 1794139)) (node (node (lf 1812127763) (lf 1157563659344281792) (lf 1812127763) (lf 1812127763)) (node (lf 11879686315) (lf 16107233392) (lf 11879686315) (lf 11879686315)) (lf 117111478853827) (lf 122610245099727)) (node (node (lf 12416393365) (lf 3506473) (lf 12416393365) (lf 12416393365)) (node (lf 417811) (lf 109963242962996) (lf 417811) (lf 417811)) (lf 120410416439491) (lf 1612345298024710182)) (node (node (lf 12819095703) (lf 3539285) (lf 12819095703) (lf 12819095703)) (node (lf 103916399583387) (lf 16644866148) (lf 103916399583387) (lf 103916399583387)) (lf 5704933443) (lf 139104396091627))) (node (node (node (lf 368657) (lf 1859763) (lf 368657) (lf 368657)) (node (lf 1384489) (lf 13422362629) (lf 1384489) (lf 1384489)) (lf 11806208975238779502624) (lf 122610245066907)) (node (node (lf 29139004465171) (lf 3383707) (lf 29139004465171) (lf 29139004465171)) (node (lf 3154468903) (lf 13422960712) (lf 3154468903) (lf 3154468903)) (lf 56629748359235) (lf 14832771233)) (node (node (lf 102815008776339) (lf 3359031) (lf 102815008776339) (lf 102815008776339)) (node (lf 1387141674136010772) (lf 126456320278586) (lf 1387141674136010772) (lf 1387141674136010772)) (lf 7315628109) (lf 132506789404901)) (node (node (lf 12953329821) (lf 3514795) (lf 12953329821) (lf 12953329821)) (lf 68723570860085) (lf 8043744303020015894674) (lf 9298240007368016167084))) (node (node (node (lf 918828892453732484) (lf 16712016057) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 128105521225897) (lf 2031621) (lf 128105521225897) (lf 128105521225897)) (lf 9445602264933595480224) (lf 12839352759550854397980)) (node (node (lf 117110136348821) (lf 3227925) (lf 117110136348821) (lf 117110136348821)) (node (lf 8781505959783715651750) (lf 2031761) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 8486430125394151096454) (lf 15504007363)) (node (node (lf 4093878293) (lf 3375425) (lf 4093878293) (lf 4093878293)) (node (lf 170428463464470) (lf 117661166649416) (lf 170428463464470) (lf 170428463464470)) (lf 5302214727) (lf 136905372803273)) (node (node (lf 15235063971) (lf 3285391) (lf 15235063971) (lf 15235063971)) (lf 139101174472891) (lf 1761367) (lf 132507192090799)))) (node (node (node (node (lf 1597603) (lf 132507192107241) (lf 1597603) (lf 1597603)) (node (lf 125906229436579) (lf 3391869) (lf 125906229436579) (lf 125906229436579)) (lf 4362592315) (lf 14430052505)) (node (node (lf 139273) (lf 210014103650366) (lf 139273) (lf 139273)) (node (lf 837765199746654370) (lf 14228185172) (lf 837765199746654370) (lf 837765199746654370)) (lf 42336097181763) (lf 6376087639)) (node (node (lf 963857191810515078) (lf 3178789) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 132504104607913) (lf 109962437656616) (lf 132504104607913) (lf 132504104607913)) (lf 13490495625) (lf 130307497435301)) (node (node (lf 4228112411) (lf 3162443) (lf 4228112411) (lf 4228112411)) (node (lf 34638710399003) (lf 131955757547606) (lf 34638710399003) (lf 34638710399003)) (lf 12396576851988690042896) (lf 1071985919098699946))) (node (node (node (lf 1122439) (lf 8892402629997261095088) (lf 1122439) (lf 1122439)) (node (lf 56628003266595) (lf 1089553) (lf 56628003266595) (lf 56628003266595)) (lf 106115691405471) (lf 12765570287955625001034)) (node (node (lf 10134659219) (lf 3219847) (lf 10134659219) (lf 10134659219)) (node (lf 11879686309) (lf 16912539772) (lf 11879686309) (lf 11879686309)) (lf 125908377182403) (lf 17248805085)) (node (node (lf 50031738724379) (lf 3244331) (lf 50031738724379) (lf 50031738724379)) (node (lf 12148170915) (lf 125356405981236) (lf 12148170915) (lf 12148170915)) (lf 981897982156300482) (lf 131407277777063)) (node (node (lf 1318945) (lf 3473751) (lf 1318945) (lf 1318945)) (node (lf 102816351084699) (lf 16644882534) (lf 102816351084699) (lf 102816351084699)) (lf 5839151123) (lf 130307900350669))) (node (node (node (lf 368669) (lf 16712130775) (lf 368669) (lf 368669)) (node (lf 10920688686960707141640) (lf 14362001413) (lf 10920688686960707141640) (lf 10920688686960707141640)) (lf 106115691389105) (lf 999920078253867162)) (node (node (lf 46731190542357) (lf 3195149) (lf 46731190542357) (lf 46731190542357)) (node (lf 7449468967) (lf 14362484822) (lf 7449468967) (lf 7449468967)) (lf 56630687883331) (lf 1859683)) (node (node (lf 837756402579759250) (lf 3506487) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 103916265447589) (lf 138550948364346) (lf 103916265447589) (lf 103916265447589)) (lf 15906480331) (lf 136905372803303)) (node (node (lf 2617548835) (lf 3424613) (lf 2617548835) (lf 2617548835)) (lf 35738221977629) (lf 46734814781461) (lf 9298240007367613317292))) (node (node (node (lf 385031) (lf 208915598770268) (lf 385031) (lf 385031)) (node (lf 8560118005452542083208) (lf 1187847) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 4765294659) (lf 16980353243)) (node (node (lf 7822230220957885309060) (lf 3277079) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 62126769446959) (lf 98966247473176) (lf 62126769446959) (lf 62126769446959)) (lf 1646665) (lf 1876069)) (node (node (lf 10537361557) (lf 3522881) (lf 10537361557) (lf 10537361557)) (node (lf 106115288703145) (lf 15705112648) (lf 106115288703145) (lf 106115288703145)) (lf 7449731143) (lf 9150666052579048063176)) (node (node (lf 8338730055520019054755) (lf 3408241) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 139100906021037) (lf 1540282755446358086) (lf 131407411994799))))) (node (node (node (node (node (lf 286739) (lf 1076488969238724782) (lf 286739) (lf 286739)) (node (lf 29140078370853) (lf 3359091) (lf 29140078370853) (lf 29140078370853)) (lf 139101174472877) (lf 14430134471)) (node (node (lf 1302673) (lf 141304224653501) (lf 1302673) (lf 1302673)) (node (lf 1342097980676988962) (lf 11274616839) (lf 1342097980676988962) (lf 1342097980676988962)) (lf 6644392003) (lf 139103053766861)) (node (node (lf 47830836387863) (lf 3490073) (lf 47830836387863) (lf 47830836387863)) (node (lf 91880723694654925561987088) (lf 117657945423896) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (lf 12101424440460528091144) (lf 1603340847750594628)) (node (node (lf 14832378013) (lf 3195205) (lf 14832378013) (lf 14832378013)) (node (lf 136901614280857) (lf 119860995244116) (lf 136901614280857) (lf 136901614280857)) (lf 16040730831) (lf 9150666052578913616040))) (node (node (node (lf 303109) (lf 132507192074417) (lf 303109) (lf 303109)) (node (lf 6641602578041397330052) (lf 3539325) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 4362592287) (lf 16711852233)) (node (node (lf 1319057) (lf 17249050865) (lf 1319057) (lf 1319057)) (node (lf 7315234859) (lf 15301640199) (lf 7315234859) (lf 7315234859)) (lf 46734412161093) (lf 6376054815)) (node (node (lf 1261025489527685140) (lf 3211559) (lf 1261025489527685140) (lf 1261025489527685140)) (node (lf 1466419) (lf 126455112319016) (lf 1466419) (lf 1466419)) (lf 1486237360290627659) (lf 1062977070777794724)) (node (node (lf 86441664369572614550798358) (lf 3244369) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 11584834534455803985946) (lf 15705260122) (lf 11584834534455803985946) (lf 11584834534455803985946)) (lf 132505178579145) (lf 68727060930637))) (node (node (node (lf 40134926082057) (lf 811059) (lf 40134926082057) (lf 40134926082057)) (node (lf 127004935774371) (lf 11275378728) (lf 127004935774371) (lf 127004935774371)) (lf 1581121) (lf 122610379350227)) (node (node (lf 12013723795) (lf 3326211) (lf 12013723795) (lf 12013723795)) (node (lf 15906349229) (lf 12080021521) (lf 15906349229) (lf 15906349229)) (lf 7822338331541218279556) (lf 17248805073)) (node (node (lf 10404368998033204142098) (lf 3309873) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 1482805) (lf 138550545711156) (lf 1482805) (lf 1482805)) (lf 6241755211) (lf 131407143297191)) (node (node (lf 106113677910173) (lf 3440987) (lf 106113677910173) (lf 106113677910173)) (node (lf 855786745484361882) (lf 16644964464) (lf 855786745484361882) (lf 855786745484361882)) (lf 14295916739) (lf 132507057823949))) (node (node (node (lf 1679505) (lf 141303956299961) (lf 1679505) (lf 1679505)) (node (lf 101716168335525) (lf 15301910628) (lf 101716168335525) (lf 101716168335525)) (lf 106115557171377) (lf 51133398294605)) (node (node (lf 86321931657363) (lf 3162383) (lf 86321931657363) (lf 86321931657363)) (node (lf 16040468655) (lf 15435874321) (lf 16040468655) (lf 16040468655)) (lf 127007083520195) (lf 6913024035)) (node (node (lf 2214830107) (lf 3506491) (lf 2214830107) (lf 2214830107)) (node (lf 846777897163571348) (lf 125357211287616) (lf 846777897163571348) (lf 846777897163571348)) (lf 15906480325) (lf 128108608430249)) (node (node (lf 6644097059) (lf 3408231) (lf 6644097059) (lf 6644097059)) (lf 68723570810909) (lf 12544200348022960848916) (lf 7584211023)))) (node (node (node (node (lf 1335429) (lf 62129856716849) (lf 1335429) (lf 1335429)) (node (lf 88253503491431971867082756) (lf 3506547) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 7084401006900703232156) (lf 1761493)) (node (node (lf 1433735) (lf 139104060407996) (lf 1433735) (lf 1433735)) (node (lf 102815948431523) (lf 12482723847) (lf 102815948431523) (lf 102815948431523)) (lf 15235326147) (lf 14832803997)) (node (node (lf 5838725143) (lf 3244315) (lf 5838725143) (lf 5838725143)) (node (lf 132503030849709) (lf 15704719384) (lf 132503030849709) (lf 132503030849709)) (lf 114912455614661) (lf 1603340847750348836)) (node (node (lf 8117414157133615939732) (lf 3227975) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 136901614182553) (lf 131955623329876) (lf 136901614182553) (lf 136901614182553)) (lf 14966972615) (lf 130307900137643))) (node (node (node (lf 1351813) (lf 132507057856689) (lf 1351813) (lf 1351813)) (node (lf 8412526040113757855876) (lf 3441023) (lf 8412526040113757855876) (lf 8412526040113757855876)) (lf 4228341807) (lf 2039961)) (node (node (lf 1543675923) (lf 141303956250817) (lf 1543675923) (lf 1543675923)) (node (lf 4094009381) (lf 1916935) (lf 4094009381) (lf 4094009381)) (lf 97926090784102505085681668) (lf 14967070879)) (node (node (lf 88520954912905) (lf 3408169) (lf 88520954912905) (lf 88520954912905)) (node (lf 3557187603) (lf 138549740404776) (lf 3557187603) (lf 3557187603)) (lf 120410282221763) (lf 61029808136231)) (node (node (lf 10671579287) (lf 3424597) (lf 10671579287) (lf 10671579287)) (node (lf 105016045559963) (lf 126459138850916) (lf 105016045559963) (lf 105016045559963)) (lf 1728595) (lf 13429734148748914294828))) (node (node (node (lf 7379382255801213173892) (lf 2023635) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 1035920284480454790) (lf 12483338298) (lf 1035920284480454790) (lf 1035920284480454790)) (lf 11806208975238779502624) (lf 121510733439131)) (node (node (lf 1220629) (lf 3482023) (lf 1220629) (lf 1220629)) (node (lf 3288719399) (lf 12885426193) (lf 3288719399) (lf 3288719399)) (lf 8412670172896167501956) (lf 2105565)) (node (node (lf 102814874558611) (lf 3473717) (lf 102814874558611) (lf 102814874558611)) (node (lf 1387141674136125460) (lf 117660227125306) (lf 1387141674136125460) (lf 1387141674136125460)) (lf 7315529805) (lf 9076843046387410583718)) (node (node (lf 12953329823) (lf 3342685) (lf 12953329823) (lf 12953329823)) (lf 68723839311931) (lf 14430134419) (lf 139104127590605))) (node (node (node (lf 1417373) (lf 17249018089) (lf 1417373) (lf 1417373)) (node (lf 101716705222821) (lf 1917061) (lf 101716705222821) (lf 101716705222821)) (lf 7121298999747529801888) (lf 68725718605853)) (node (node (lf 117110136283283) (lf 3293455) (lf 117110136283283) (lf 117110136283283)) (node (lf 12819226791) (lf 16107044881) (lf 12819226791) (lf 12819226791)) (lf 127008023044291) (lf 15369789635)) (node (node (lf 2214830101) (lf 3277117) (lf 2214830101) (lf 2214830101)) (node (lf 4228276263) (lf 16644571200) (lf 4228276263) (lf 4228276263)) (lf 5436465223) (lf 136904835899593)) (node (node (lf 11208532131) (lf 3539303) (lf 11208532131) (lf 11208532131)) (lf 106115557187765) (lf 14295802005) (lf 13503521126143398363182)))) (node (node (node (node (lf 1597575) (lf 13577312605488510795824) (lf 1597575) (lf 1597575)) (node (lf 125905424130211) (lf 3187075) (lf 125905424130211) (lf 125905424130211)) (lf 9298010295745849426076) (lf 2040023)) (node (node (lf 1695919) (lf 25636487230) (lf 1695919) (lf 1695919)) (node (lf 129204361715875) (lf 13422362631) (lf 129204361715875) (lf 129204361715875)) (lf 14161633475) (lf 139103053717661)) (node (node (lf 711652314142883974) (lf 3211553) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 106114751766697) (lf 98967321215016) (lf 106114751766697) (lf 106114751766697)) (lf 14027399365) (lf 130307766132933)) (node (node (lf 4228128799) (lf 3457353) (lf 4228128799) (lf 4228128799)) (node (lf 1116994424494424216) (lf 125358687682646) (lf 1116994424494424216) (lf 1116994424494424216)) (lf 1712209) (lf 1071986469458690218))) (node (node (node (lf 188423) (lf 132506789224625) (lf 188423) (lf 188423)) (node (lf 3154452519) (lf 1105925) (lf 3154452519) (lf 3154452519)) (lf 516143) (lf 52233044189211)) (node (node (lf 3422773267) (lf 3162371) (lf 3422773267) (lf 3422773267)) (node (lf 11611234469) (lf 2031623) (lf 11611234469) (lf 11611234469)) (lf 125907571876035) (lf 122610245099679)) (node (node (lf 6789122479188201341064) (lf 3522857) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 3959840803) (lf 116560312827956) (lf 3959840803) (lf 3959840803)) (lf 129206509461699) (lf 1612349146650951718)) (node (node (lf 14966579351) (lf 3359063) (lf 14966579351) (lf 14966579351)) (node (lf 105015911276715) (lf 138553766936676) (lf 105015911276715) (lf 105015911276715)) (lf 5704933395) (lf 132507057873101))) (node (node (node (lf 630801) (lf 1728691) (lf 630801) (lf 630801)) (node (lf 26940786663461) (lf 13422862408) (lf 26940786663461) (lf 26940786663461)) (lf 1441187619047604256) (lf 122610245001371)) (node (node (lf 46731190509587) (lf 3178761) (lf 46731190509587) (lf 46731190509587)) (node (lf 4228243499) (lf 14227767313) (lf 4228243499) (lf 4228243499)) (lf 47834058006599) (lf 1712289)) (node (node (lf 120407194820755) (lf 3408183) (lf 120407194820755) (lf 120407194820755)) (node (lf 101716973740197) (lf 15704997946) (lf 101716973740197) (lf 101716973740197)) (lf 14027432139) (lf 136904835916005)) (node (node (lf 12953329817) (lf 3309923) (lf 12953329817) (lf 12953329817)) (lf 68723570860077) (lf 1744981) (lf 8855504637150434525356))) (node (node (node (lf 253969) (lf 1153058410315186360) (lf 253969) (lf 253969)) (node (lf 6789194545579406164104) (lf 2031749) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 9445602264933327044768) (lf 12839492372788972978204)) (node (node (lf 6641530511650192507012) (lf 3277077) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 1450033) (lf 16912449553) (lf 1450033) (lf 1450033)) (lf 8486466154191170060422) (lf 15504007331)) (node (node (lf 6241361941) (lf 3408193) (lf 6241361941) (lf 6241361941)) (node (lf 170427658059798) (lf 119860189937736) (lf 170427658059798) (lf 170427658059798)) (lf 6375989323) (lf 136905372803241)) (node (node (lf 11476983971) (lf 3309935) (lf 11476983971) (lf 11476983971)) (lf 103916399665325) (lf 52232641470535) (lf 132507192058063)))) (node (node (node (node (lf 873787397950718084) (lf 141303419363565) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 99517413531813) (lf 3416479) (lf 99517413531813) (lf 99517413531813)) (lf 35738356244527) (lf 16711868569)) (node (node (lf 270353) (lf 210014103650366) (lf 270353) (lf 270353)) (node (lf 1053937981860438178) (lf 14362001415) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 46734143692867) (lf 52232909938719)) (node (node (lf 1253401) (lf 3195173) (lf 1253401) (lf 1253401)) (node (lf 7084346957107568115856) (lf 116559507521576) (lf 7084346957107568115856) (lf 7084346957107568115856)) (lf 15638077641) (lf 1062977070778040516)) (node (node (lf 6375596059) (lf 3195211) (lf 6375596059) (lf 6375596059)) (node (lf 33539064487963) (lf 16644751446) (lf 33539064487963) (lf 33539064487963)) (lf 12396716465226540220432) (lf 1941613))) (node (node (node (lf 1237127) (lf 9445818464107209818288) (lf 1237127) (lf 1237127)) (node (lf 6912532515) (lf 1187973) (lf 6912532515) (lf 6912532515)) (lf 105565935583406) (lf 12765570287955625000986)) (node (node (lf 10403094675) (lf 3227907) (lf 10403094675) (lf 10403094675)) (node (lf 12685025453) (lf 10200743953) (lf 12685025453) (lf 12685025453)) (lf 117111747322053) (lf 14967087265)) (node (node (lf 32437673615379) (lf 3260715) (lf 32437673615379) (lf 32437673615379)) (node (lf 12148170899) (lf 126455917625396) (lf 12148170899) (lf 12148170899)) (lf 1053955576194228418) (lf 135805324288199)) (node (node (lf 35736342749209) (lf 3490135) (lf 35736342749209) (lf 35736342749209)) (node (lf 855787295844221098) (lf 138553901154406) (lf 855787295844221098) (lf 855787295844221098)) (lf 6107586627) (lf 130307900350637))) (node (node (node (lf 630829) (lf 16577781975) (lf 630829) (lf 630829)) (node (lf 1333088032240467976) (lf 14362386518) (lf 1333088032240467976) (lf 1333088032240467976)) (lf 106115691389089) (lf 999920078253801626)) (node (node (lf 46732801155093) (lf 3244301) (lf 46732801155093) (lf 46732801155093)) (node (lf 7449600047) (lf 14630469649) (lf 7449600047) (lf 7449600047)) (lf 56630687948871) (lf 6913040483)) (node (node (lf 981871590655615122) (lf 3522871) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 103916265447573) (lf 109964048269376) (lf 103916265447573) (lf 103916265447573)) (lf 14027432133) (lf 132506789404873)) (node (node (lf 2885984291) (lf 3457381) (lf 2885984291) (lf 2885984291)) (lf 68723839311925) (lf 51132995510293) (lf 1957999))) (node (node (node (lf 385055) (lf 208915598770236) (lf 385055) (lf 385055)) (node (lf 8560118009301034123400) (lf 1105937) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 5033730115) (lf 14832853149)) (node (node (lf 1237015) (lf 3375385) (lf 1237015) (lf 1237015)) (node (lf 35737416605737) (lf 102264782405656) (lf 35737416605737) (lf 35737416605737)) (lf 44535120453701) (lf 59930162520133)) (node (node (lf 12684861595) (lf 3547567) (lf 12684861595) (lf 12684861595)) (node (lf 106115288703129) (lf 131954818023496) (lf 106115288703129) (lf 106115288703129)) (lf 7449862223) (lf 9150666052579048063144)) (node (node (lf 1351717) (lf 3441009) (lf 1351717) (lf 1351717)) (lf 139100906021021) (lf 1540282755446358038) (lf 1080995317913796814))))) (node (node (node (node (node (lf 548883) (lf 1974385) (lf 548883) (lf 548883)) (node (lf 55528357437477) (lf 3391859) (lf 55528357437477) (lf 55528357437477)) (lf 139101174472861) (lf 14967038151)) (node (node (lf 1433745) (lf 140754468831452) (lf 1433745) (lf 1433745)) (node (lf 1342104577880981547) (lf 11275395112) (lf 1342104577880981547) (lf 1342104577880981547)) (lf 97322144410151951708749891) (lf 139103053766813)) (node (node (lf 5838675991) (lf 3522841) (lf 5838675991) (lf 5838675991)) (node (lf 91882494649641645491191824) (lf 119856968712216) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (lf 1477220814650114056) (lf 1603340847750594596)) (node (node (lf 12684861589) (lf 3342661) (lf 12684861589) (lf 12684861589)) (node (lf 106115288604825) (lf 125358553464916) (lf 106115288604825) (lf 106115288604825)) (lf 13893198023) (lf 131407546245347))) (node (node (node (lf 565253) (lf 132507191877809) (lf 565253) (lf 565253)) (node (lf 8412490009117514285188) (lf 3359103) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 532543) (lf 16711852185)) (node (node (lf 1450129) (lf 141304224686273) (lf 1450129) (lf 1450129)) (node (lf 3288703013) (lf 15301927012) (lf 3288703013) (lf 3288703013)) (lf 55530505183301) (lf 12913148743045081579550)) (node (node (lf 1261021641035644936) (lf 3227943) (lf 1261021641035644936) (lf 1261021641035644936)) (node (lf 434227) (lf 15704850472) (lf 434227) (lf 434227)) (lf 113813212455107) (lf 1892455)) (node (node (lf 10805829787) (lf 3342673) (lf 10805829787) (lf 10805829787)) (node (lf 11584825526706189451290) (lf 131956025983066) (lf 11584825526706189451290) (lf 11584825526706189451290)) (lf 16174948557) (lf 68727060930605))) (node (node (node (lf 79790579942186610048679940) (lf 679987) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 127005338443943) (lf 12080021509) (lf 127005338443943) (lf 127005338443943)) (lf 35738356260913) (lf 122610379350219)) (node (node (lf 12013756563) (lf 3350935) (lf 12013756563) (lf 12013756563)) (node (lf 8707709976289488486564) (lf 12080783412) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 8412634141899923931268) (lf 14966988961)) (node (node (lf 10404369013426501156891) (lf 3375413) (lf 10404369013426501156891) (lf 10404369013426501156891)) (node (lf 33538661834773) (lf 105565599039546) (lf 33538661834773) (lf 33538661834773)) (lf 7315497035) (lf 9076870068535266394310)) (node (node (lf 10805829789) (lf 3490139) (lf 10805829789) (lf 10805829789)) (node (lf 1548349) (lf 138554572243056) (lf 1548349) (lf 1548349)) (lf 14295916691) (lf 132507057823917))) (node (node (node (lf 1286277) (lf 16712130793) (lf 1286277) (lf 1286277)) (node (lf 128104447402149) (lf 15435874309) (lf 128104447402149) (lf 128104447402149)) (lf 141300197728441) (lf 68725718605909)) (node (node (lf 99516071190675) (lf 3211535) (lf 99516071190675) (lf 99516071190675)) (node (lf 11745452199) (lf 15436226662) (lf 11745452199) (lf 11745452199)) (lf 127007486189767) (lf 13060754226330580041762)) (node (node (lf 1946378261) (lf 3522875) (lf 1946378261) (lf 1946378261)) (node (lf 828761849185206420) (lf 126456722931776) (lf 828761849185206420) (lf 828761849185206420)) (lf 15906611405) (lf 136905372803301)) (node (node (lf 3422904355) (lf 3424615) (lf 3422904355) (lf 3422904355)) (lf 95507501207548606221221916) (lf 1531274456545656852) (lf 7584210991)))) (node (node (node (node (lf 1597573) (lf 1657386792662171728) (lf 1597573) (lf 1597573)) (node (lf 88255274378863047984037892) (lf 3539315) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 9298023808194401697964) (lf 16711868629)) (node (node (lf 1695879) (lf 1153060608667254972) (lf 1695879) (lf 1695879)) (node (lf 129204227498147) (lf 12483354682) (lf 129204227498147) (lf 129204227498147)) (lf 13624729795) (lf 16980353229)) (node (node (lf 84023517438318590189256710) (lf 3277083) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 106114751783081) (lf 131951596797976) (lf 106114751783081) (lf 106114751783081)) (lf 13490512069) (lf 128108474425541)) (node (node (lf 1302559) (lf 3375433) (lf 1302559) (lf 1302559)) (node (lf 864792845361676440) (lf 16644735060) (lf 864792845361676440) (lf 864792845361676440)) (lf 16040714439) (lf 131407411765419))) (node (node (node (lf 1613957) (lf 141303419347121) (lf 1613957) (lf 1613957)) (node (lf 1368103) (lf 3473791) (lf 1368103) (lf 1368103)) (lf 516155) (lf 16711753881)) (node (node (lf 1812111379) (lf 17249018049) (lf 1812111379) (lf 1812111379)) (node (lf 7315234853) (lf 1917063) (lf 7315234853) (lf 7315234853)) (lf 97926681079912863791333380) (lf 14967038159)) (node (node (lf 10805780629) (lf 3424553) (lf 10805780629) (lf 10805780629)) (node (lf 483379) (lf 102266661453876) (lf 483379) (lf 483379)) (lf 129206375243971) (lf 1612349146651181126)) (node (node (lf 12819095707) (lf 3473749) (lf 12819095707) (lf 12819095707)) (node (lf 103916399648939) (lf 15705342052) (lf 103916399648939) (lf 103916399648939)) (lf 5839167571) (lf 13429788193594314162220))) (node (node (node (lf 7379454313395251101828) (lf 2023603) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 1035923583082487942) (lf 12885426181) (lf 1035923583082487942) (lf 1035923583082487942)) (lf 1441187619047702576) (lf 121510733373595)) (node (node (lf 29138736029715) (lf 3514795) (lf 29138736029715) (lf 29138736029715)) (node (lf 4228259887) (lf 12886089792) (lf 4228259887) (lf 4228259887)) (lf 1630279) (lf 1810593)) (node (node (lf 120407060603027) (lf 3506485) (lf 120407060603027) (lf 120407060603027)) (node (lf 1387137825643986964) (lf 119859250413626) (lf 1387137825643986964) (lf 1387137825643986964)) (lf 6241755205) (lf 9076870068535266164902)) (node (node (lf 106113677893785) (lf 3318163) (lf 106113677893785) (lf 106113677893785)) (lf 33539064504365) (lf 14698569923) (lf 139104127590573))) (node (node (node (lf 1679517) (lf 141303956185273) (lf 1679517) (lf 1679517)) (node (lf 97318121808009) (lf 16107044869) (lf 97318121808009) (lf 97318121808009)) (lf 9445602264933595545776) (lf 68725718556749)) (node (node (lf 99516339658901) (lf 3326223) (lf 99516339658901) (lf 99516339658901)) (node (lf 16040452263) (lf 16107315312) (lf 16040452263) (lf 16040452263)) (lf 127008023109831) (lf 15369789603)) (node (node (lf 4093911069) (lf 3309885) (lf 4093911069) (lf 4093911069)) (node (lf 4228177943) (lf 138551351017536) (lf 4228177943) (lf 4228177943)) (lf 6376005711) (lf 136904835899561)) (node (node (lf 11476967587) (lf 3309933) (lf 11476967587) (lf 11476967587)) (lf 106115557187757) (lf 121510330671253) (lf 132507192090855)))) (node (node (node (node (lf 1335443) (lf 1657386792661942320) (lf 1335443) (lf 1335443)) (node (lf 99517413499043) (lf 3219847) (lf 99517413499043) (lf 99517413499043)) (lf 9298023808193998979228) (lf 1761433)) (node (node (lf 927837191354318982) (lf 25636356158) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 129205167055019) (lf 13422878792) (lf 129205167055019) (lf 129205167055019)) (lf 8338874188302428700867) (lf 9298154428528259072156)) (node (node (lf 963853893275631750) (lf 3277089) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 132503030833321) (lf 102265856147496) (lf 132503030833321) (lf 132503030833321)) (lf 128107132035269) (lf 130307766132901)) (node (node (lf 6375612447) (lf 3490121) (lf 6375612447) (lf 6375612447)) (node (lf 1116998273120665752) (lf 126458199326806) (lf 1116998273120665752) (lf 1116998273120665752)) (lf 62127843434569) (lf 1071986469458493610))) (node (node (node (lf 319495) (lf 9445818464107210014928) (lf 319495) (lf 319495)) (node (lf 56628003282983) (lf 1089543) (lf 56628003282983) (lf 56628003282983)) (lf 516127) (lf 51133398278171)) (node (node (lf 5570256915) (lf 3187075) (lf 5570256915) (lf 5570256915)) (node (lf 12684992683) (lf 2031751) (lf 12684992683) (lf 12684992683)) (lf 117111747289283) (lf 1004422578034032798)) (node (node (lf 1269787) (lf 3162411) (lf 1269787) (lf 1269787)) (node (lf 3959840787) (lf 117659824472116) (lf 3959840787) (lf 3959840787)) (lf 129207314800843) (lf 135805726957799)) (node (node (lf 14966841503) (lf 3408215) (lf 14966841503) (lf 14966841503)) (node (lf 105015911276699) (lf 15705358438) (lf 105015911276699) (lf 105015911276699)) (lf 6107619411) (lf 132507057873069))) (node (node (node (lf 368645) (lf 135255098540210) (lf 368645) (lf 368645)) (node (lf 26940786663433) (lf 14227767301) (lf 26940786663433) (lf 26940786663433)) (lf 1441187618913386528) (lf 120410684874907)) (node (node (lf 46732801122323) (lf 3211529) (lf 46732801122323) (lf 46732801122323)) (node (lf 7449468971) (lf 14228267092) (lf 7449468971) (lf 7449468971)) (lf 56630151028807) (lf 2105505)) (node (node (lf 120409073901723) (lf 3424567) (lf 120409073901723) (lf 120409073901723)) (node (lf 103915996995749) (lf 131953878499386) (lf 103915996995749) (lf 103915996995749)) (lf 13758980293) (lf 128108608659657)) (node (node (lf 7084274890716363292816) (lf 3375461) (lf 7084274890716363292816) (lf 7084274890716363292816)) (lf 68723570860061) (lf 51132995625029) (lf 9298240007368015970476))) (node (node (node (lf 385041) (lf 2072701) (lf 385041) (lf 385041)) (node (lf 8560118009301034123428) (lf 16912449541) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 9445602263833815416992) (lf 14832853205)) (node (node (lf 7822122132367603810436) (lf 3211543) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 35737416622121) (lf 16912621692) (lf 35737416622121) (lf 35737416622121)) (lf 8486466157489772093574) (lf 15772442819)) (node (node (lf 6241624093) (lf 3440961) (lf 6241624093) (lf 6241624093)) (node (lf 170428463366166) (lf 125357748158536) (lf 170428463366166) (lf 170428463366166)) (lf 7449731147) (lf 132506789159081)) (node (node (lf 12013854883) (lf 3342703) (lf 12013854883) (lf 12013854883)) (lf 103916399665309) (lf 52232641470487) (lf 132507192058031)))) (node (node (node (node (lf 1089541) (lf 132507192107217) (lf 1089541) (lf 1089541)) (node (lf 125905692598437) (lf 3441021) (lf 125905692598437) (lf 125905692598437)) (lf 35738356244511) (lf 1745097)) (node (node (lf 401425) (lf 141304224751857) (lf 401425) (lf 401425)) (node (lf 1053944578930204834) (lf 14362402902) (lf 1053944578930204834) (lf 1053944578930204834)) (lf 55530236715075) (lf 6376087631)) (node (node (lf 18143619768341) (lf 3227941) (lf 18143619768341) (lf 18143619768341)) (node (lf 8855234388183685070992) (lf 117659019165736) (lf 8855234388183685070992) (lf 8855234388183685070992)) (lf 8560226109437932765320) (lf 1062977070778040484)) (node (node (lf 4228112407) (lf 3342667) (lf 4228112407) (lf 4228112407)) (node (lf 94902964506261946789871642) (lf 138552827412566) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (lf 14027448525) (lf 68727060930661))) (node (node (node (lf 1368199) (lf 9445818464106941382832) (lf 1368199) (lf 1368199)) (node (lf 6912598055) (lf 10200743941) (lf 6912598055) (lf 6912598055)) (lf 105565935583390) (lf 12765570287955624935450)) (node (node (lf 12013707411) (lf 3260675) (lf 12013707411) (lf 12013707411)) (node (lf 15906250925) (lf 10201735192) (lf 15906250925) (lf 15906250925)) (lf 125907840344261) (lf 1827025)) (node (node (lf 50031738740763) (lf 3309867) (lf 50031738740763) (lf 50031738740763)) (node (lf 12550824099) (lf 15704948788) (lf 12550824099) (lf 12550824099)) (lf 1053962173398221003) (lf 135805324288167)) (node (node (lf 35736342732825) (lf 3539287) (lf 35736342732825) (lf 35736342732825)) (node (lf 855787295844221082) (lf 16108044400) (lf 855787295844221082) (lf 855787295844221082)) (lf 6107586579) (lf 139104127639757))) (node (node (node (lf 9887797121271134814212) (lf 136356019618006) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 1333091880732508168) (lf 14630469637) (lf 1333091880732508168) (lf 1333091880732508168)) (lf 106115691323553) (lf 990912328639266970)) (node (node (lf 46732801187861) (lf 3260685) (lf 46732801187861) (lf 46732801187861)) (node (lf 11879702699) (lf 14630920282) (lf 11879702699) (lf 11879702699)) (lf 98530627489893313900199942) (lf 6778806339)) (node (node (lf 981886983818403986) (lf 3359035) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 101716973625493) (lf 116561118134336) (lf 101716973625493) (lf 101716973625493)) (lf 14832771277) (lf 132506789404841)) (node (node (lf 6644080675) (lf 3506533) (lf 6644080675) (lf 6644080675)) (lf 68723839311917) (lf 1531274456545771588) (lf 7584211047))) (node (node (node (lf 647199) (lf 208915598639164) (lf 647199) (lf 647199)) (node (lf 8560118009301034107016) (lf 1187975) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 6644342851) (lf 121510733455565)) (node (node (lf 1677910035) (lf 3408153) (lf 1677910035) (lf 1677910035)) (node (lf 62125695672361) (lf 105563317338136) (lf 62125695672361) (lf 62125695672361)) (lf 40136939708425) (lf 59930162520101)) (node (node (lf 14832345243) (lf 3359043) (lf 14832345243) (lf 14832345243)) (node (lf 136902151184565) (lf 16644636744) (lf 136902151184565) (lf 136902151184565)) (lf 14027448523) (lf 8855486620552901755048)) (node (node (lf 29139809902627) (lf 3457393) (lf 29139809902627) (lf 29139809902627)) (lf 106115557138605) (lf 1540278906820018198) (lf 1080995317913796782))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 62129856946257) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 55528894308389) (lf 3424627) (lf 55528894308389) (lf 55528894308389)) (lf 139100905971885) (lf 14430036119)) (node (node (lf 1695889) (lf 140754468831420) (lf 1695889) (lf 1695889)) (node (lf 102816082665643) (lf 12080021511) (lf 102816082665643) (lf 102816082665643)) (lf 13356277955) (lf 14832804045)) (node (node (lf 47830836371475) (lf 3162395) (lf 47830836371475) (lf 47830836371475)) (node (lf 97318524526761) (lf 125354526933016) (lf 97318524526761) (lf 97318524526761)) (lf 1477224663142154248) (lf 1603336999258325028)) (node (node (lf 14832345237) (lf 3162439) (lf 14832345237) (lf 14832345237)) (node (lf 136902151184553) (lf 126458065109076) (lf 136902151184553) (lf 136902151184553)) (lf 14966972619) (lf 131407546245323))) (node (node (node (lf 1122437) (lf 141303419347177) (lf 1122437) (lf 1122437)) (node (lf 8412526037914533249156) (lf 3383707) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 4362592303) (lf 2040009)) (node (node (lf 1712273) (lf 17249050817) (lf 1712273) (lf 1712273)) (node (lf 4094042157) (lf 15435874311) (lf 4094042157) (lf 4094042157)) (lf 55531042054213) (lf 14967070935)) (node (node (lf 1261025489527685128) (lf 3309863) (lf 1261025489527685128) (lf 1261025489527685128)) (node (lf 3959857203) (lf 131952670539816) (lf 3959857203) (lf 3959857203)) (lf 120410416455883) (lf 61029808365607)) (node (node (lf 10805829783) (lf 3375445) (lf 10805829783) (lf 10805829783)) (node (lf 11584834533905444192282) (lf 16644784218) (lf 11584834533905444192282) (lf 11584834533905444192282)) (lf 16174948553) (lf 68726792429645))) (node (node (node (lf 79791760533807327459983364) (lf 203416228479026) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 127005338427555) (lf 12080685108) (lf 127005338427555) (lf 127005338427555)) (lf 35738356260897) (lf 122610379350171)) (node (node (lf 14161240211) (lf 3416479) (lf 14161240211) (lf 14161240211)) (node (lf 1433647) (lf 12482723857) (lf 1433647) (lf 1433647)) (lf 8412670170696942895236) (lf 17248805025)) (node (node (lf 102815008792731) (lf 3391797) (lf 102815008792731) (lf 102815008792731)) (node (lf 29140480991253) (lf 109963645616186) (lf 29140480991253) (lf 29140480991253)) (lf 5436448837) (lf 9076870068535266394278)) (node (node (lf 106113677910169) (lf 3195229) (lf 106113677910169) (lf 106113677910169)) (node (lf 35738222026805) (lf 16913465468) (lf 35738222026805) (lf 35738222026805)) (lf 14698602707) (lf 139104396091597))) (node (node (node (lf 1417349) (lf 136905775456441) (lf 1417349) (lf 1417349)) (node (lf 101716705222823) (lf 15436128358) (lf 101716705222823) (lf 101716705222823)) (lf 141300197728433) (lf 51133398294557)) (node (node (lf 99516339626131) (lf 3244303) (lf 99516339626131) (lf 99516339626131)) (node (lf 12819226795) (lf 1916945) (lf 12819226795) (lf 12819226795)) (lf 127008023060679) (lf 15504023779)) (node (node (lf 4093878299) (lf 3178813) (lf 4093878299) (lf 4093878299)) (node (lf 846776247694688404) (lf 15705047104) (lf 846776247694688404) (lf 846776247694688404)) (lf 8707854109071898132676) (lf 132506789388489)) (node (node (lf 6644129827) (lf 3457383) (lf 6644129827) (lf 6644129827)) (lf 95509714830349899919622172) (lf 121510330785941) (lf 7449927759)))) (node (node (node (node (lf 1204359) (lf 1657386792662171696) (lf 1204359) (lf 1204359)) (node (lf 95119098552483) (lf 3252619) (lf 95119098552483) (lf 95119098552483)) (lf 9298023808194401697948) (lf 14430150809)) (node (node (lf 1433759) (lf 7449862207) (lf 1433759) (lf 1433759)) (node (lf 129205167038635) (lf 12885426183) (lf 129205167038635) (lf 129205167038635)) (lf 14161600707) (lf 16980353181)) (node (node (lf 118207768879251) (lf 3522847) (lf 118207768879251) (lf 118207768879251)) (node (lf 132503030849705) (lf 16644243480) (lf 132503030849705) (lf 132503030849705)) (lf 128106595147973) (lf 130307497681093)) (node (node (lf 2214846491) (lf 3408201) (lf 2214846491) (lf 2214846491)) (node (lf 1116998273120764072) (lf 138552693194836) (lf 1116998273120764072) (lf 1116998273120764072)) (lf 16040845519) (lf 129207851638955))) (node (node (node (lf 1105927) (lf 132507057660081) (lf 1105927) (lf 1105927)) (node (lf 2751782947) (lf 3506559) (lf 2751782947) (lf 2751782947)) (lf 4228341807) (lf 1117010369560772760)) (node (node (lf 3422724115) (lf 17248952513) (lf 3422724115) (lf 3422724115)) (node (lf 7315365933) (lf 16107044871) (lf 7315365933) (lf 7315365933)) (lf 112713432342723) (lf 14967038111)) (node (node (lf 10268876937) (lf 3457321) (lf 10268876937) (lf 10268876937)) (node (lf 417827) (lf 105565196386356) (lf 417827) (lf 417827)) (lf 129207314784459) (lf 1612349146651181094)) (node (node (lf 14966579355) (lf 3490133) (lf 14966579355) (lf 14966579355)) (node (lf 103916399648923) (lf 131956697071716) (lf 103916399648923) (lf 103916399648923)) (lf 6107603027) (lf 132507057873125))) (node (node (node (lf 237585) (lf 1859795) (lf 237585) (lf 237585)) (node (lf 1035923583015338118) (lf 12885991488) (lf 1035923583015338118) (lf 1035923583015338118)) (lf 1441187619047702560) (lf 122610245066955)) (node (node (lf 46730922074131) (lf 3547567) (lf 46730922074131) (lf 46730922074131)) (node (lf 7449485359) (lf 13422362641) (lf 7449485359) (lf 7449485359)) (lf 47833655337027) (lf 17248788689)) (node (node (lf 120409073885339) (lf 3522869) (lf 120409073885339) (lf 120409073885339)) (node (lf 11363464594523139899412) (lf 125356808634426) (lf 11363464594523139899412) (lf 11363464594523139899412)) (lf 7315497029) (lf 9076870067985174806694)) (node (node (lf 10805813401) (lf 3342687) (lf 10805813401) (lf 10805813401)) (lf 33539064504349) (lf 14698569875) (lf 9298240007368016167116))) (node (node (node (lf 1679533) (lf 17249018041) (lf 1679533) (lf 1679533)) (node (lf 128104984289445) (lf 16107217008) (lf 128104984289445) (lf 128104984289445)) (lf 9445602264933595545760) (lf 68725718556701)) (node (node (lf 117110136316053) (lf 3522835) (lf 117110136316053) (lf 117110136316053)) (node (lf 16040583343) (lf 2031633) (lf 16040583343) (lf 16040583343)) (lf 7896134315035445444742) (lf 15772475619)) (node (node (lf 6241394717) (lf 3350935) (lf 6241394717) (lf 6241394717)) (node (lf 170428463464486) (lf 116561655005256) (lf 170428463464486) (lf 170428463464486)) (lf 7449747535) (lf 128108474212521)) (node (node (lf 12013838499) (lf 3342701) (lf 12013838499) (lf 12013838499)) (lf 106115557187741) (lf 990909030104334484) (lf 132507192090831)))) (node (node (node (node (lf 1597587) (lf 1657386792527724592) (lf 1597587) (lf 1597587)) (node (lf 125905692565667) (lf 3375485) (lf 125905692565667) (lf 125905692565667)) (lf 1564735) (lf 16711868617)) (node (node (lf 1187857) (lf 210014103650366) (lf 1187857) (lf 1187857)) (node (lf 129205167022243) (lf 14227767303) (lf 129205167022243) (lf 129205167022243)) (lf 1613893) (lf 1826911)) (node (node (lf 963857191877664902) (lf 3391779) (lf 963857191877664902) (lf 963857191877664902)) (node (lf 132504104607917) (lf 105564391079976) (lf 132504104607917) (lf 132504104607917)) (lf 15638012101) (lf 128108474179749)) (node (node (lf 2080595991) (lf 3539273) (lf 2080595991) (lf 2080595991)) (node (lf 1531963) (lf 15705227350) (lf 1531963) (lf 1531963)) (lf 62127843418185) (lf 1062978719843958954))) (node (node (node (lf 581639) (lf 9445818464107210014896) (lf 581639) (lf 581639)) (node (lf 6912548903) (lf 1187845) (lf 6912548903) (lf 6912548903)) (lf 106115691405487) (lf 52232909905947)) (node (node (lf 82814444134824463330082835) (lf 3195139) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 15906218155) (lf 16912449543) (lf 15906218155) (lf 15906218155)) (lf 125907840311491) (lf 1827037)) (node (node (lf 32437673631771) (lf 3195179) (lf 32437673631771) (lf 32437673631771)) (node (lf 12550840499) (lf 119858847760436) (lf 12550840499) (lf 12550840499)) (lf 129207314768067) (lf 131407277777095)) (node (node (lf 8191210140627843104918) (lf 3424599) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 105015911211163) (lf 131956831289446) (lf 105015911211163) (lf 105015911211163)) (lf 5839151171) (lf 139104127639781))) (node (node (node (lf 630789) (lf 16712130791) (lf 630789) (lf 630789)) (node (lf 1333091880732508196) (lf 14228168788) (lf 1333091880732508196) (lf 1333091880732508196)) (lf 106115691421881) (lf 999920078253867210)) (node (node (lf 29139004497941) (lf 3178765) (lf 29139004497941) (lf 29139004497941)) (node (lf 4228243495) (lf 14362001425) (lf 4228243495) (lf 4228243495)) (lf 56630687899719) (lf 1153043565163184288)) (node (node (lf 120409073868947) (lf 3473719) (lf 120409073868947) (lf 120409073868947)) (node (lf 99517816152213) (lf 16644522042) (lf 99517816152213) (lf 99517816152213)) (lf 14832738507) (lf 128108608659625)) (node (node (lf 1335331) (lf 3391845) (lf 1335331) (lf 1335331)) (lf 35738221977645) (lf 51132995624981) (lf 9298226494919463764140))) (node (node (node (lf 647185) (lf 68726792364093) (lf 647185) (lf 647185)) (node (lf 8560081976655523119240) (lf 16912523388) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 1597507) (lf 14832853197)) (node (node (lf 7822230218758660702340) (lf 3227927) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 62125695688745) (lf 92369177608216) (lf 62125695688745) (lf 62125695688745)) (lf 8486466157489704943750) (lf 15772442787)) (node (node (lf 10805813403) (lf 3473729) (lf 10805813403) (lf 10805813403)) (node (lf 1396149972701069334) (lf 126457259802696) (lf 1396149972701069334) (lf 1396149972701069334)) (lf 6375989319) (lf 136904835670185)) (node (node (lf 12013887651) (lf 3375473) (lf 12013887651) (lf 12013887651)) (lf 139100906021045) (lf 52232641372183) (lf 131407411994831)))) (node (node (node (node (lf 73733) (lf 141303419363561) (lf 73733) (lf 73733)) (node (lf 125906229469349) (lf 3473789) (lf 125906229469349) (lf 125906229469349)) (lf 4362592315) (lf 2040021)) (node (node (lf 663569) (lf 17249050873) (lf 663569) (lf 663569)) (node (lf 1417261) (lf 14630469639) (lf 1417261) (lf 1417261)) (lf 55530505150531) (lf 6376087583)) (node (node (lf 13745439023113) (lf 3309861) (lf 13745439023113) (lf 13745439023113)) (node (lf 8855301943827497320592) (lf 119858042454056) (lf 8855301943827497320592) (lf 8855301943827497320592)) (lf 1663051) (lf 1044961022799544484)) (node (node (lf 6375596055) (lf 3178833) (lf 6375596055) (lf 6375596055)) (node (lf 11584834534455804051498) (lf 125358956118106) (lf 11584834534455804051498) (lf 11584834534455804051498)) (lf 16174948559) (lf 62129722662989))) (node (node (node (lf 1630343) (lf 9445818463007429755056) (lf 1630343) (lf 1630343)) (node (lf 88859811084653856798556166) (lf 10201636888) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 105565935485086) (lf 12765561280206010400794)) (node (node (lf 14161191059) (lf 3285391) (lf 14161191059) (lf 14161191059)) (node (lf 12684992677) (lf 11274616849) (lf 12684992677) (lf 12684992677)) (lf 125908377215173) (lf 2105567)) (node (node (lf 50031738707987) (lf 3178801) (lf 50031738707987) (lf 50031738707987)) (node (lf 12550824083) (lf 131953475846196) (lf 12550824083) (lf 12550824083)) (lf 1679437) (lf 128108608413863)) (node (node (lf 10625473221738958618640) (lf 3359067) (lf 10625473221738958618640) (lf 10625473221738958618640)) (node (lf 855787295844155546) (lf 2031850) (lf 855787295844155546) (lf 855787295844155546)) (lf 14430150867) (lf 139104127639725))) (node (node (node (lf 1286289) (lf 141303956300009) (lf 1286289) (lf 1286289)) (node (lf 1333091880732491784) (lf 14630821978) (lf 1333091880732491784) (lf 1333091880732491784)) (lf 141300197744817) (lf 999919527894007962)) (node (node (lf 83417800140907063963435012) (lf 3293453) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 11879702695) (lf 15301640209) (lf 11879702695) (lf 11879702695)) (lf 98531217785703672605851654) (lf 6778806307)) (node (node (lf 981886983952621714) (lf 3391803) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 103915996881045) (lf 117660629778496) (lf 103915996881045) (lf 103915996881045)) (lf 15906513101) (lf 136904835915977)) (node (node (lf 2886000675) (lf 3539301) (lf 2886000675) (lf 2886000675)) (lf 68723839311901) (lf 1531274456545771540) (lf 62129856897103))) (node (node (node (lf 647215) (lf 1711436585126035516) (lf 647215) (lf 647215)) (node (lf 1400875) (lf 10200743943) (lf 1400875) (lf 1400875)) (lf 5570617411) (lf 139103053766869)) (node (node (lf 47830433718291) (lf 3424537) (lf 47830433718291) (lf 47830433718291)) (node (lf 62126769446957) (lf 109961363914776) (lf 62126769446957) (lf 62126769446957)) (lf 1477224663142154308) (lf 55531981545509)) (node (node (lf 10805813397) (lf 3391811) (lf 10805813397) (lf 10805813397)) (node (lf 101716973658265) (lf 138551887888456) (lf 101716973658265) (lf 101716973658265)) (lf 14027448519) (lf 9150634525732254580904)) (node (node (lf 55528088969251) (lf 3482023) (lf 55528088969251) (lf 55528088969251)) (lf 106115557138589) (lf 1540282755446259734) (lf 1080995317913600174))))))
set_option maxRecDepth 524288 in
private def p2471401 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1c0a6d4c49d099e14126d3c5b7116936960828da388320dc26d0c8a31109367e11b87309b3b049c4a8c951144e23ea6cdca79146e025c06780d917d136661e2836098d331a447f4d978c2e183456884a715a936562fe84fd0249364e0de80d7024522de50a88b697ef2fdc0404d91899a17f26c7c1050bf9363608283729b170c941b84d898b5a2b626c3c0d7069532d606d8cb491af235c02e4d858d2e1b5a6c1c5ad1b03036c2ef4d7f894e1c0a5f7cc7d0e0522d645a8bee9afb135c2fc4d7b944231fc2ef4d7987b621f26bbc0db069535d6253870318f61772657c5c7195d27ce04087eb11d627344f94897883e225a6b9c0db040e0d324ccca131331103e244855509911036207806b081935c62e08658994722946b78c810f8e328a6b7c889110e1a4c6674d6d8db62ee43f68bbe9ad721f46b4ca1711a228945ee4ce58b4a3392061c0c3022532062028c809acf157c2ad871a9acb171c2df86949ac71fd412387469abf357c6b0c68d0f9622126afccad1abb2214443868f190134de2768d369ab71594038868f0fad35662b084c29aaf184c5c94d558c4e184c5b84d538ac213226a8c7f51079353e3098ad89a9335143e587cd1a913536373871e9a9735143e487c71a932ffc0388d47880a22226a2c885110e100c5ff4d43808604a20d3c1a7036211c25ffc68517fd350620083629a4713943a249479a46251a69fc4b30e3d34f641f8d3b85c620d269cc31304f9264e4ff89929a6f1fcc3a24d358f361c6a699c2bf00e134c621288929a5f0e0c4394d2d90f234ae6358a169a531f746414d2791a227843984d019a0229c2692c8c7128e3132691ca1b1255348621288949a3f31642fc4d1d942226da68dcc110bf1346651389b29a0334043158a3c9a2f0c0412f4d1598922752681c7590eca340a465c9db1126232c5164d138b3a159a4b4ca1512d1344626b872c9a1f1ba442a4d0d843e1da437487af0e3915be2b6856e991f0de46474d0b866e0fac1b04d0986f20c642354d019a0229c2476c9cf118b020446288ec9a0304146804d0787a20e82682c8510f25340e5328ce914c134063098a5899ff147c31f4cfd87ee222a67dc157078533e63e1807099ef10044444933919e24ca67ac7e7112124b6508892c99e731ac4ea4cf1928a0d32677ca2511a227543834ced98fa3112675c79b10f533a6012802318c9339e25f871a99cb1f0c41f4ccf8f8e333a671cbcd129133865e689aa99bf1f7466ec6db0e59336e36d873099b31b6c3ee872e99af139c3a24cd599a223f2669c2eb012930166028a2492cf33444b9456f8ade22421f3c96707cd334650d894693af286c4eb4ccf8f9201c2481c9d1120533363ee8892999725445138970920f284c4834cc9836a10fa663c8950af6224a662c3c51111330e19b83bc921328544844cc18bf215e44484cbf8fc6224265ec31908e532ee1fb83bc997300940108cb4996f087c3b7871c996b16b42f04cb3879621f2497c8cb125d32c64238945144e280a657c6b10a6a197a656c7cd00e132ae3b08ca9870e21ca653c947118e24ac12d4ca58d2e2242651c6911109328650d8a18993f31ac4a24c9d985a2892649c95111a2324a64dc37d10e532665f28944992f1f744eb872f192b231c4f14c939252096a648c6b30c11323e18c8474991b1f6c3a34c898b823222645c5370cbd322633a8658929f233c4a74c87870e321618c827a9907234451288929903100c0384c7f919a26ba63ec5e118f7276c4ff89ac98f326bc63bc9d1129931d64c78c73943626a2638c89318df0f6c08e4c6d9836252a635ca27144931a650889fa917f22fc0a14c6789aa1cb2632c6db0e0d2496507892498c70e7c4aec8d112b93186011802106992656466899498bf1edc4434c5d89b617e42bd872c98b7226c62cc9b718af28445154c5586fa22ac4394c5389ce1d2a4c5ca0f131522e604088e5117224dc1414c518b5e178249dc40108e922fe48688bf12760a0a627c9f11275313619383d10691312e37085b7108d312651389e0988f15840384c45894e1c1a621c6db0e0931063d187a500b930ae26085eb06ce0ffc1fe80709193155c615411d864a289451588d1119225144b889550696113c08e8370987f1c7c38e85630f8a01c261ec71f0e3a158c2614c338b1a30ca61dc2970f3130e612187610e9530de3f68798986b215c42a4c3385de0252618c559056e01c2617c5590cb930b65138928985715644424c2990a60ebc32c4c27850e0efa612c10b02122f52611c957184327fc4f34c1f8196177a60ec1570cb1306e46589da983304141b84c17894e177260ac23706dd304e08280db0bf6177c608cc051365303e2b28790981b231c4a3834a98171bbc42a4c09918e26a42ef4c0781aa177a602c8d1134d300e390871b0eda088a5f3c00704122f9a600c5cf0b9a006a5ffc68300e12ff61fd8be097f71e4c3cc82c30ab201c25fcc2eb03f12fde4728bf580ba2fce45c88d897e322d406a8bef9166001a5f6c6f50a6e1e5a5f5c0dd17d3001c5f3c05d1166284c46b4be5944e25425f1c8e31426267a5f0c7bf0f7a01c25efc33707d60ef25eec42d11252f6e3ce8bd987b621ea5ebc53109292f5611d823d17a7001c04088b7142a23925e8c8e501012f3e43c8bcd919228725e5c48b09121e425e4c21f0e3d) (q (ReplayFast.packedGroup 6 0xb2c1b74f018c4e2e3277fc8451b89260e50a89829dfb1e6c3ce8b8f07e2221a77dc77710e53be60fa81f307753bde703880e9deb04145804ef3915a2e32778cc591b893bbe695887a9ddb0acc1dd4eeb864a0dca774c23b0dc61cba773c52f0cad2f8e5f180809dcb0a5c1dd4ee389661c6a770c21f1a15279e4fe89e7101e1cbc179822d04f53b7e3ee879d101e21ec1798edd878a11b276dc34903f609d276cc5c710a93b5e0e58155036d3b26764872c9dab1dcc4394ed38eda21ca768c3c510f53b3e3ce887a9d9b1e747614e059c0a2782765c5b517053b2642085fc9d8f22bc2d3883c9d8b28ac4484ec3901e21ec760cca113f13afe25e871a99f30f0c1dd817b17f51f463e28cf88f9f1f3c03787d0930f284c4c34ebd8e0a1c2c36e84aa9d7728444f2872e9d730cb421683a09d6f01b403587d29d6b170433f88891ae23ace32b82c302f62324038443d9976363a21dc43d011e10ea758c4351d5f1a8c44a4ead9c122f72755c8431cd2224a754c7331cd739ac4f24ea789de15fc2c688389d4b1a4c34880709d471a3434780709d4301b4037840a9d3f0d941b0818501e93a765a98e9b87962d9a61ecc3d005a1c7a6bac6db1ae93a66196841906dd3a5e3b98db4940b28144234e9584261c72749cc750a09334e01e8cd29d2300f417582489d1f1d943914e8d8b8e1962745c2071cfe37da744c1b10c113a1e32c865b092614ea742c6db17693a0e0bd865c992b135c4238c950e593a0650988e29cff31b41a44e7b891214ea68ac72d1a2a1c0a73bc029030a333a6e9c8471ba617e2739c029005a17ba707c3270691366e2ee8c7b0e0d304e72885f88d6f304c33c86b693b70c0440b49a9846e1cca35bcc130cea2bd471f86b715ca198456a85ad0d9618ac3138abd15a2135c4ed8aed1c1e1f7439686e10dc626a450d89b51b1d26a64d48a190bba177c43c84a30f4a366a707c5ad13ce27fc600c9b91b1d276e57285ad09ae276c57080a7014a1d9441f87af15d1276e05380a50db6129c2ee89a7135226b45138a1b13fe27844c789db0e5a14146bf87db00862bb456087731079289632488549367041451389b30bf91ade35b89ab8c4e2b4235bce3f0d6e2ba4609867915ea19d456a85ad1cee1bbc42b85f1010a018453e80870cc213e473d87db0fda2bb45e78ae10d9602940518a3b14fa18ac55e88731ce6269c4d58a271422289450e889310f221f420b879b078a1c742388c011c1d39ce51d8a7d0bbe177406d84971ce62b125e7c79d179d39f650889aa9cf71bbc42b874509de00642e685370f32197c14c8e798772215273bcc131c7e19843a987590ebe2b845768ad11cae2bd43ce867515aa16b45e7c4a70bba2f3c4d548c7901a231c4fc45f78bee141a73aca1113b139ce38f8c0186a60864600885491ff284447f4e699cd228b2738c4251ce11e3e3c7865e9ce30c947368d7891a31e744688cde9cdf28744c8ca11132139b650e8de106e1256e4bd895a9cd7284451588929cd330843964e67882e11c2732c78f0785398e3ee8e6195ca397e3778ae89cbb03140ac4e198f6e38626bfc6db0f3a35fa72dc7db0f25396625385e49caf19e46094e5589ae394e2fc872d1ca330844dc4c578db61f74423889118ae281a727ccdf1bbe22526ecc7db1bb1393612187469c971f6c4494e49866e343a723c7530e8d391651688151c8727fc4fe4e4186762152673c76719cd304e6098e3f9a9e2bc263bc6e7043e1d5c38f49af935e31dc1a54e3d883e224a71dc9a7144e26cc34c8dc49c73135c66e4e378f6e2ba271ac7dd09ae38ce68f88909c6304146e28425197737541b84c1395e2018c02f861f0d2a18ac55e8ad515ba16d436580850106198434c8c13158a24ec566843f020a371421289b51376286c4e889c112b218ec1b8813506460cb465d493b814a028c1be893a9c5f005400c85d09c5b2f944d34e2b864e0d2a714c767107d389e3ab871a9c4b210c1b74c4b9896388e1b88c2506dd239e47380809c43135c6c74e1f8ea21c6a70ec7db107525e600b815712f1386e07d83709c33214c29b8bed0772197a70bc71b0e6e125270ac5b51b89384e2d588549c230f4443e4e0f959a35e456248d193c2234450b8878918f231c50c8878985b211c12d8c2d140538366ef87329c17288c4a783489c132034703ca251c0b289c4fb4e0390021e42700cd2b10f937fe43c8d2b112130ee37b8c3a9bfb0c941a44dfb81d60d9a6fcc38f01de0e526fbc207188537d621288989be7094c4074df18ea620026f7c79b0e0537b606d834c9bd708dc3974de9846e211c3978c95992a28126f3c4251a4237961b78de39456378650889549bbf28ac6eeca1113c9376e103834918da31126ecc7dd15ca2ba46ebc6ef0f2132ee65d8ac89bab26ec4e889589ba726d450d8a04982316b426b84a70bf230442ee4dd1814e02840438a7d00c628ec27b84c90a39373e1e2887c919b0d344a688cd135e36ca68dcd1b1b6537361038c649b970c0412e4dc9919a26ec2fd4dc78b5a371608285fa9b870c941a54dc1934e36fe08288d1136617ea6dccdb9069536f6180880e9b7716b42ee4db99a3225126dbc5cf02b133ce67987049b6b0e044394db38b5a177a6d8c679111125e629d865e919f233c4bc4daf820a36b61968370979b2f344ec4dab894a) (ReplayFast.packedGroup 6 0x283653b8a0c941729cc5054a0994d62822503ca53140d28165238a04940728fc50149f194ce27c24e9ca6313a5274652189d0939b292c4e649c794be271a4e2c8571871270651d89c492df28e44e04039804e00e2017ca35005d025600e896e809b009c026404b804e012a023c099008d011604c8044808f00c4023404580620112009c013012900460088094801f003c04a401b9562006a509ca9d0035284654c801a941f2a4400d4a0d9572006a505cab500352826556801a940f2a5400d4a059512006a501ca81003527c6554801a93a72a9400d49d1950a006a4e6ca8d0035271e550801a938b29f400d49c194f6006a045c08b00350226044801a807f00fc00d403d807a006a01cc039003500be017801a92df28cc00d408d811a006a01dc03b003501764b7805c800f25bc0034081939a0202460c9cd118123764f888dc918727c446148bd93e222f245dca0f11752476507891c91ef283c47b48f1941e23c24dfca15138d266e50a899a926f285449b491b942a246a49aca1312692486509892091df284447749bb94362812242ca1b090907a650d81e892ff286c4e0495f9436257a475ca2711d5238651388e092f7289c4df41a392f6068a05bc97b016d25964bd8964920b25ec482497d93a2271248bc9d11375211e5068846921f282c42348ef940e211a475ca03108d23a650488468dcb274c372448592fe1212470c97d090907a648b81e88347243c0d140b791de02da040c8eb01012376474808080bb238402e48db91b60172461c8dd00b9001e46180069183230400348bd917a001a45dc8bb000d30ae0168c2a9a2b1b6c68a4e178de2385a612c03318492f5601a8bd49d4f00fc75349798b9e25e26a5c8a51a9522ce01188b29dc31ba478b4ca98eda32a26b1c6f31ac50436019810c860b02741824c378dde30da0e0c09b038106fe04d81be81c300840704303813a0c0a105c02304150836011820c847f00d411f44dd806e1372270c03709c1137e01b84de895b009425644ab804a12aa2ccc09f0b3130e63798c38808f007c0234045803e01122cdc09f0b35037e01080de9cf70df46854d9186f23b8249dc8a1127535660168d589aa700b46a940c38076030a27bc03f09ed13be01f84ee89e700fc27944f5807e13d2278c03f09e1131e01684c6809b00e402645a9814e16a2079c02901e503de01480f681eb00a407a431d814a0c7218dc0a506350c86052832083ab028c0ea404b8072012a619c03f1865044e01d8112822f00ec08b411580760452126c03d0499092601e8248823300ec08c44c3805a130a07cc02901f10c7e052831e845700ac115424b807a092a127c03d049d132601684c8898b00b426244cb805a132a114c02b045108960158224844f00ac11342238056088a625c5551cf5103e016840e93cb0dd41b8822d108a36443a648b38db61b843718007041a22cc509891893b31ba43dc871c91b323645c649558a6a195a46cc9e511b22a6456a843714ae0e1c42b895506321dcc3158627009609ec13e81eb049d255645689e510ae2e1c46c8b8b0fba21645c08a9915aa10dc21c80950ad2105c5698a55152e224c5158a1113b225545038efd16660c946254efd93ca215c5c383871dc2342c5c281fb0db63bf438249e593ca2e32779c4ed0e9d32ae36b81d30c5d27964f28ef319553cc6703889293ff1ec45c449e593ca3bcc5c683871da916062c78581107927f641b8583107d27965c38b8b171a3bcc1c389e51df62dba4f2cef3070e3b4c5c28efd0db623643ee8417112628ac5168a1113fe27644f289fd0e06337c797c4fb10193cb629a86ef0fee1e42795c4870e953ca621988929e4f08b4266874a9e4b1e2438e4d3790b634da66bc85b19ad3c8e3c5865c9e430d244a4ca1112913c7e42d88549e3b1a645c14f1b82ee11ba78cc85719553c5e3dc87910aaa1c6a78ac1af07793c4e3d987b500e13c465f088869e1f0a3c1dd4e819d020202785c5290f213c0615b829a9d93135c7644ee78ac21c8276fc3e310f93b6e16d82d906dd236646c8b8c9883035c1f1834a943305cc1a549e783da0eea46fc05d139a237a4f0c8410e0526de42983bc91b33c0456a8a57070e184c4568f0b171e3c3c46c8b8b063211b423983c507d60fbc1f68b3300e20c6447187db064a2e041c38b6f1952212c42b89e1170e26dc51584d714221ccc4a4822d1db5278647187db11221a5c34c8b830d9a1b4c32b8559107d26de4f18a1b143221ec3cd88e58da620fa471c8370abe20f246ccad30c262e0452b8ad5070e22b47858b8f1e22215c5c387dd1e1e3c045b784d7109218ac5808105136e284451588910d422a5c44984331d6202044718a13127e239450a88d90d322e0c34b8a1d13f62a64025884b0886094452a89e1170a3b8459989e70f36310438e8b8902c20f8c10e887d00e2198477349e7901e21ec1f08302936f26dc4f28ec893c31f743ce86db19be279c4f089ff144e287c76f4f11870e22b44398f0f94ae2b541c388ad1e162e3c3098b811e022dbc3b687610ee62e145c38b8b09ae337c4f189e11436289c50c8edf93ee3b7a786c325020a0dcc6ea85fe9e170fc4443888908da11bc15e8565030601c2784c36d02453c1e0e884709e0b0c643ba8ec6916f22dc0034bf3860601745f989409a0b34141dd4f03859a))) (q (q (ReplayFast.packedGroup 6 0x107c1e38895145628c44a48de1119e3eca26fc5ad0bf1120624084dea0fb361c7d28bf4a0f7107c7c9c3c71f2541e620f8894a0d341a432b50778f5e1c6a83aca7b0f2d41ce53d871ca0e306441b8506f8dee21522a1c63b0a861902836c5210c8141ae0218504a0d306bc32e506791ba2452832c179017603ca831c95f12e528661938a1899af1d5466b50618f6e222a50cc3cf1431417e2a88bf4a0bb1edc3904d87864e0f3c6c3505ba0ae0e7a82ccc210e65415e13f8792a0ab0004141505387a621ec151839ea0a310c42178bd09b5f10b46d7504f8ade15e4283504d8f52286a825c32d1f1d4126562800f002600445024a95952a2152823cd2b112931060cb80b1028527261698282928f0c9c1e88e1110f61544631867102d205cc1d0834b12922582101c32707a2384443d8551040619c40b781731882335409446718ce2230c4e4420384063e94154894704bd411600889d0a08700445054c63864e318a820c1db05420a0a81fcbcd10f540f605585b90bf540ee7ec8bd0a07314245675037929a240c092503583fa2fa2819c3271f4a0d2c46180ad206324340a1502f864e287450b894911de25741d0839f03ce0a0c02c8203028603541a75029864e0f448168cc7145628a44a48ca112be3f7c7d28e11074219b4814890711ad40b619383d111ba3a04486902d1c2221ec336866f11ae318e7d282a318c62512816c327143a285c4a4895d20520e82815c0dd069d40a61938fdf0696409e06a8142980f16cc6035025984223a2811c6db1bb533063508cc0a0431a8468f8cf4a03f0a0c1d24fc98cfe221444485c11f923aca80ec8570e9d406e59f87dd1675406606c8128a02f222444387cd17fd40563ad8cd6a0271b6c622501181560dc2807c6df0dba22da4e7c3c7083e0c9c4a2894d19a225746358c7f12e60e841cf8893112a113c226819b05aa15ec0b182fb1d022f44462891111ae24244e781bf02861a9406d85b91b6615342f0500d8b6216cc45b500b8dd21c72804c1f30531401e4d78db2a00b23ac4ea8704a007351c6a28be1177d400625385e09fff026404e825e9ffb0e8409a86589ff7129c2ee884118893fe616782d904ad3fde2f28fb90952235a47bc3711db623dc0864ff581aa17827f9ca2b1e753fc6253870a9fdf1f745b24fed8dd229aa6a3c6851a8d3fae53187b714d53fa637b8fe7851a1e4a7f2c85710e53f8e2d685fa9fc316b44774fdf864e0f3c7eec0dd06953f6e009800f00793ea638f871b03d63ea27ecc909126e0a0c1d280ad02853f4637387af1fa13f5e37487bb0e413f5602185089fa71b9c7e8c7510e393ed610386db1bee1fa47da4fcf840e1c2a7e4c405190223242b1865d1f9217ba75acbc50fba2eea759c889110a3acc32c4d5d9ede1a0c3428d5c9d0719fc4448885058617047398eb51d061edc3e5807102f6061432e85ef1f9b161c6254fcb9f820e82741c67f1112221416185c11ce63ad4741818500e2232432e8fc981763cfa741c2c30b8219fc73985ef0c46158c262807109123a0a7e3c6e10dc62f4a7e2c6631ec93f0e3f687449f8325945184fa5864e3e922ecc34d108217643834fbf8fba2f727dec9931201326664c8a889f7731b41a64fb98b6216cc45a4fb781b62bda2dec5bd11753ed63838bd10a9e2fd23d6c7ad00ba27ba7d9c44d1c1e094c7af4fb195c62a9c5fb4faf8b7626ea7d6c23504622f4a7d5c71f0e363ea616082229f4f2ca47c98bc29f4b0f3410183489f470c0440a4fa1892e07ec6a64f9f922e28bc79d4f9d84923e6e00c81eb18793e6662c88909f2f233c5184f958eca1c727c9c30108993e463a9876b16ed3e3e21683709f1b28a44484f8b8b1a13ba7c4c6e70ea6215c3a24f878b8612e424a4f858dce1c6a7c1c431085e2fda7c0ca7315e23de45df4f7f8eb221ca7beca2b065a23ba7bdc13f17d13de67b786930d2235765f08d5c9eef2b74009800f0022271a53bc30114ed2606240856b0bbe177406a84fb0a8e26027bac95b06dd3dce19689ba9ee30c9c4dd4f6f910a22242028be0930312b44c08987116a1b8c26f4f6d98d63cea47bc8f711cd3dae116825c9ed326ec5144f6794523cea7b2c4a90bb9233606d88cc9ec7266c2904f618b6a17ea544c3c715113d7e196836e9ebb0a243ca4f5b88320f2c2264f59852e33e27abc0f107fe0d8a7aac1050bfd3d4e3e880711ea313043904f4f85d20bb40fc4f4d848e1d3a7a5cf3b16ad3d2614b8f130f253d1e78987909e8b024c2c38f438f3229f414c4f418366045a79ecf3b1e793cfe0d781589e7b34845a24ccb99962ef279dc42d11293ce637b8f378672215279ac81f104e1e42799c5c30dea215278bc6f10e893bf619c885503e20d826afc36306d20ce4112404d81420132665c79d175930e60828b0495730cec2e28854956b0c7415e8ab185621e4a25ac489096a2a62556c79d16712aa6671887a954b01b40ac4aa1805600a41b44a9d807e00f43a74a998f2229f43ec4a7b83da29ea54ac6e90f261c740fb8a7a9523081c6264a8d86ca0d8c15f822495130c9c1038348950b10642264a818a6e125253ec791056e1e6253dc2b3044529de1968419046e0dbc519cccb0899289e5e586e9098214e43c84a1b840a310a50ac8a71abd006e537801a9427296c5094a1194ae2842507ca4f141d) (ReplayFast.packedGroup 6 0x257c708887b21660e7c1d087a302d20c9c1e89083189a0d2c0fe8aef17ea235c46189a1126a23cc141807b00fe0bdc72282d12066166412e8665008603827dece11216619bc3368f829f03285c4bd8638998b259451140e1827e04e407048ed872e3e044768b2b1582290c44f8cc50d2e184c3138b1d0d322c7c33c8fbd1ede2c92800c5e11f4f31fc4874f9785f21132662c327198a2c5c20f83c7112a28ac4a4862b0c3e2bdc6bb8b1a998b227c5218ac1203e2c924e7c5ad163523b67c08327198a23b44e78ab715e62f145b6841f078e3e9a4e7c697064e0e5c44f89cf0c56187c30986271f7a3e5c5af8b8116060f1c83d89671aed3ef633c888511123a84161840b02f6060432d86d70afa16a27cbc3270d461a8434c8b61153e2b6c20f83c71f2625d44b989711292257c6358e0f06963e941d090dd03fa059481d49cf864e2abc5368aeb16d20f1c315861f0c262c345c58b991aee1a644e74add8586102a476c44311da2b745e24d738a1e121c2624add94ea2bcc55b862b0c3e184c3138b11171e2e745bf847d01b61a8c3508a2b21ba2f4446e891514be253463f89031b06350c0b781c094bf036c7ef907d0382165c2518d431f7a3f52476c8ad0c2623b46a78a5b203e2e5a476c8ed0c4e187c31588ad0d2e1a6456e8d7314be253463f8f97161628fc80f4f97a002407c52b8f9714a540065c48b791f2f16b46c3c0db200123b685f8613172e22b486246a591da1a9252fcd7314be081c1e28e0e94bf297c6d88ba294bf407c444867914bd35ce531901f175933167c08cc51ae62f147cb8b6c9ae735cc7cb8a4d15962a3c315861f0c26189c57e8b5d16be2d6c06d85ad08fa28ac44a8891218e1f8c5b19051094e4304872447d808616b406d83271cfa23fc4a488ef0bc204941a68d871f4a128c23e80ff2069431e44887db0fba2d9c5b286e90f6e3e243c890b9891a16142774fb38d1e222270acddd1a3a42e26b9cfb316d133167c08cc51e7628ac68e862b0c3e184c5888b8f1b8e2e72662c3271c2a331479d8a2b129218ac30f8bad161635cc5c44cc5915a0c9c79d8a2b1292431c662901ea18f25241938a63040e18ac30f8a3f1bda295a860cc790bc1385645683271e7628ac4a48e15198b1adc315861f157a2b546628d769c2b28ac85f8613172e22b43158d1d217e29ac70a8b0aa17f22b486387b70d6e2212853c8910fba2ed27c0cf811651407e7b7868f21ad400e24b80cb0bc13e067c08327214d3e9e8608f929f033e9c85f8bc3178e3e048018b9b0c162e348678bb10f062efc5be84a7064e400c5cd8aef15662bc45398a711aba2e9c34f85af21ce1a74874894b128a306c4ae8c6b11d643247e790dd11261b7c3d08bd11f0624dc1e78139203d43a61038327069a036c30a8b0ea1cf081c5778ab314e21f6c2bd87dd0fca2ee4377885b0e8e08b45e890e51296306c4978fcf1012095a872c207064e3e947ef834d17ea0354864900f21c7306c47450e1840e096a86fc09f013a205286ec42f0fca224a656c7cb1959436e7ff820715bd431634b869914d62b7605180a715ba19e436b4a6ba18e2e8c5358d489f032df48678bb1040e2bbc5598a711f022e3479d8a2b1cea252486490c5188943664ca894ca197128c27f50c7a18e1ba43db802b005a1c82862c6dd0dbe432a7d3d0c51f4e2f1a862d0bf218a2f1c80186111735433e5788a73219d400e5788a730d32400c5d350d79ede3c442018ea2a1ab00dc01985fca1a7097c12d82cb0609431685f8bc7218a43463148b0ea19f431c5df50cd80ba2692815c327079e40aa865c3271f4a3f7c1a68bf197e2235a864c4a90f3e3f3a863cc5f080a2852862c327085a225451589491f022e3406d8d77069a0f141038bb118be2efa66bc6e719ad430e0e58470a17f0c9c85f90a7a1862f0c5b58f97883e3e4c7cb88948bef361c0218fa50d461a8485388930fca23745e8891520fa07042cb85f7024d429e4478f830b2e20342a78fd49f4f10b48538cd112e63e9a853c42d214e224c51888cf1f4d429e5e187db0fba2dac5df8bb91512429c5d850c3885a2acc5778b6b1f4e0f1c860c97512e625c44a4895f18d63e9470788b9874222e41cf50bf914e2f1a85ec0db0bc142ee40a83c505e611aa7d3cb6b078e3e9a85cc4d7216f1cb442085f89c8b1f9417b8e44a16b0f5443e50ab885a42aa859c3d321631e9443d4df399b21e746f98c42a15f125c6dd42d9859e0b6412e49f587a621ea3f5c9f50fd539167228892a15b1f74855c893145637744d450a9846e3d7a118c6e304621cba853c6ef0f6e1d548398792a14b1224851c55509893f9e4248fe6a143196484fd0650bdd4276141839ea137133c2fc5099a0fe13fa773c6e91dce1ba4390871d103e1d9c5e584c2a12f16bc2ee5087899e421a833d067037d4256486893d0dd22fb43cb852f211a07ec1a780d50bae050c477807b2127079c141509192920d2a7ecc42f08623f6245cccc7112607f40cd82d51171423e2aa865ca05f32844a9500d864e285c4ae839f05aa0e8450e89492106020446e8bd1127a243481785b3201a050c0fe902aa11b1c74390876b0985422e6718e10a113338c1a54fd99fb24142734c7e709aa39a467a50878b6e17e2842c2fd0f4a203a841c02100460d3a840c9ed0f5541fe68c898c9f67)) (q (ReplayFast.packedGroup 6 0x43162d680db217f26bc2f0509b943a425673a8702a10726ec4a950818fb620da83dc17d078141ce1b88c0d981a254a82ac84d077a0f0c15a8414a0770ef415a83c2992f1b6c6fb8237192d40e61e58a76a06f330c1e082e71e0140ce10f871ca05b0f6c1038df29cdb10941928e6d17b13f0e1ef81bd08a938161b88fa508463a026f9ce7512921c145f3c8430691260e25385af12db438c38148d1843e1eec3dc836106ca061403844dd8dbe0ca447744ab84022f9a23cc6ef1f850dae1f087a910f50b3636f8329137506863ce86db0fba37cc44982cd03421cb468a88d113c63774012854d13ae32844fd8c4310f6437c40781750556237c222894312da0c0c6fb842d07c906863ee8df31126224436d879d006e38142bb81a113f627e473a8ddd1942310c3818ce919b221e423c84ab131213742f9836a895715340ec8983116e12ac2d9836b86d623ba797c037206506863ee8df3112215dc702803711260b340d086db0f3a437c4068e81133e3cbc3818c1b143e21e42a485989e5f15dc2a385989be71f7436d879d145628a45168e751bba32847218c430e0633a466c8df310f221ec86f880f055607642a682cb02ea2fd446f8941123e0c0c5ec820a9c0b1f7436d879d1c0a22445158a2d1cea390c79787029c0b135c3ee902d09ae40dc7028a590c2629c281bc0370fba1b6c3ce89fb13f227dc73a8ca118d6310c3818ce910f221ec44982ab094a05d4166903397ea3f2a816d0df15ae27ec73a8d7f0c162b4a702c0370fba1b6c3ce880d101e165c27d870313aa306c6358a1f112621e443d82cd1f9605d41538bf4859b1f743ce82d7059a3364702880ea0532f94475837106de1b8407e810117a9409e1e88665201b0d2c63c85de9fe70dec6854fdf8356044a7ecc6f10de628227e5c5771f7b06845e84fa586e20b5c1b94f438b6e133c2fe4e6f819a0cac1a54e338e2a1c5c2b34e1f90a23d0a671c69d19e933563f6874698c7130470f4a95813e026481c4a418f8222124f6c7b1177d23b634c8b92917316bc31d45f7862e20ea101c8ed00f22c9c2168a83157e0f441938203165217dc44a90dd1126331c3ed87dd164a2c8c45c86ef07a221ec3cd879d16421e4c3a990728bef174c5208abf07a20c9c5158a29129232844af8e1110f642cc1cf83a10cca19b4337879b0f3a09fc58f88c311be2c8484a8b2484072a0c5208abf07a20c9c58d8b29040627b451490dd1126331c3ed87dd164a2c8c2fb88b9943a285c4a4895d073e0e840cd8081127a410462645f790ae1bbc5418a41157e0f4443d90290f361e7458f8b210b821d4c54a420394822afc1e88327112a28ac51489491942257c708887b21660e7c1d087a30f3a05a446f8671123e18d447781e7041a0d220fec7e309a638ca0eec34f204e0e92070c1dd041901e6476832701c201e40fe842d0c56187c3098627003e080a23ecc83142d080e19383d119aa080c23e85f7143a285c4a4895d18d635dc1d0889314fe2c0c0cd8699201917de1e883271c2222e4332866d0cde25146bb8a7f16061a8c7e54203864e0f4466a8a97040617dc4f6c3d1064e32844af8e1110f642cc81483a10f46251e0b486709173384433790b30cda237c49e83d10cca0c9c4ae8c6b205a0e7c86e90548bef25cc83d447d8d4215dc2b68d551606010c6bb90d90a0d080e19383d119aa2c0454b8b8116de1a640218203143a287c50b88ff129226447218c6b0bed07f603c842d15d629b455781fd07a20c9c23e83d1064e384443d866d0cde318c46f8bf513da1eac548894512ba31ac1cf83a11126331c0cd82d517a107f65758aaf07a20c9c0fe847d943a285c4a4895d18d631347d288b883fb2e2c5758a6d128e1a643068b9880f30f44193862b0c3e184c313847d19aa10b444a8a2b1452252468e8ca112be384443d90b3073e0e843d1832707a2420c0b488df127a236c626834b03fa02b4141807b00f240cc45d86650c6a2e0484d8b6e99ab026c55d8ad319aa2b3a00fc021003e340463090371479297e0938499920a26f223ecaaf14da2bac5868b8b17322dec23e8ff2885f1e7440b40e191da03845e18499085e2bbc5598a7107a20c9c34c90291736287430a860b12922c3c6bb8b8c893310bc5778ab314e20f441938a5f143a285c4a4895d18d640b4626834b074243746638b8d03fa066c24c8bd094bf10bc5778ab314e20f441938e11128e19bc336902d128a35dc7e58b0f0d4618545cd442f9cde107c217843115de2acc538869d0d3241447408b9b1222184430a860b16fa2c3c5c68a5f19c63ef2737caef15660f44193903b143a285c4a4895d189a0d2c7d281fd1cde2e346bb8fdf161e18545cd86a11fb139be3058e6f0d422e6a81dc41f08622bbc5598a7107a20c9c708887b21661e8c81d8fbd0cde1a844618b9b122a184430a81c116fa2c3c66ac0db1aee33546a1503b95de29c45c6861d0c422df45878043040540a634f869d07a20c9c70890b30c6619a433583a117ea25945e88a3121b93f2e1e88327205240cc7e590dca05b0f44193895d18d60e8486e8cc7033640b281ac79d101939be217843115de2acc828849991ce2bbc5598a7107a218743108b7d161e033483e88bb0f46165c24c887b1cde3f52722c8df2101038647683d1064e2f0c2168895145628a449689491942) (ReplayFast.packedGroup 6 0x36c5218a6710ae009c4e890c1140e1d7c784879b0f3a29bc50487ed0dde45bc3c94f09864a036c103834d128a2f948b18949143a25344818c6b147228d400e917506d62a8443c823307c619b44618bf5122a2f440e08f09198d009e06d8325147228d4013800d00160074004802b070e1d8413c9123045a006c3ce8aa107c60f848ba834d0402431c43c8a1d1cfa3fdc2ef50c7947228d400e866d11ae3ee4309862714b6294c08284a7218d45d6006800b001225145f2837322e304148b04a43834229bc8b88a43070e45ce3b99122a2e31b6c06d8325040e31141a6894511d616b46aa516f852a1fb41248746a2db09243a7419f886a0dc40cf8894a2d71e9c7e7854d10f145a60568140a2cf3e945e8516587c242c28b1c43502020dc28a6c5c10bdd25ae461896a947728ec8a6514f8d32256448b8dc4a29b0024005800d141528ee004800b001a453451d8a0c94971b6c6e94a3b80160024006914f140a2284525842d065a457c309862b1476296c50189c7020a036c6d88371078a303251dca4b085a0cb4006800b0012184c3158a5b14061a6451d51618c26284a8afc00d001600248adc61f14214536525915b148e4534539515d8cda21e28adc00d0016002450583d1085a0cb4006800b0012184c30f862b14b6295c5019159820a036c839515785a23a028aac36508ae0d9a8a9c95b06e532ee0828cbb1b89409e2d79026a2a3230c4b583e4a04f036c813514d80ca00a4015914ca29f0194014802b08020d9a8a6c37d06c9452e1f583baa2930b8c18e5147801a002c00486610cf2271c8a2c5af0bbd450e3f186a1113145064538db0a27f114c0b6844ca27b151c2a48dbaa27705d4227816f02d636ca0bac17502e236ca0fec6a103f944e64538888a26f03541a55135866e3cf2899c2950f2544c6212836ea25b32848968878a25f176c1a650158fda4052896cc7313761bec2ee512b84662f42894c1d308e9448e013802b22450196006800b001201945055127836a06bc1df5125836204ca891c31904f944867dc89190415447e3a2911d8e961fd41244e1d8db608dc7af895312ae275c497899318421c0c12e85090e5e1e6c17985931c39446e36e86df1169446613c827d05be0c7a860c207094e31141a688412181445e4d785e4a21f068400d4e7f9cfe3f3a739c7dd1d853706739801a80cf1b7436f8be880cb184c4268323001a002c0048a5b1b82283430f8a570b5a0194502862b1406036c88b8a6300ce29bc454911910e6189c52984a7218a17841ed89b1141e253c1c3910f0699446606d800d001600243ac87710ee627c452989d1040e3f2c1a65117801600240068065140a187c52b862b1406036c52d85ad10a200b4015871f0ed61d4c3b68a5313e2274402184d7020a363c24cc49902493f2e26b804301b616b44a58945129a264c68c8c7f1206141c6be85df1a86164c34b866103722aa643586d680cf002c004800d00ca281430f8a570c56280c06d8dc1141a0c8c3ce806715432aa41a54069943a21ea033c009001600346e08a0d0f3a0194502861f14ae18ac50180db06460f6c0338a0f14ce22b478c89d10c4e081c529834d094e252c60d8fce80cf0024006800b1b8206845064065a226296c19b8a4b0c3e295c004800b001a3704506832300ce01940828069115a22a45278411003610b41e58aa106e20e046f089d112ea3e3e1808a8480d30c8c52d8105066e292c034837d149e10641b88959122e0e042d685fd099a0034005800913a2296c426885110e2189c529844914ce28243a2874b0ff20922034c009001600346e08a0d14b62134191885100d200ac5508873078a187c3138a5714a63e3c4d38a171f96298c675908c9f9716b451c8a35001a002c00e8009094e445c53387610eb2274400d879d12da1b7436f8fcb0e1608142f08dbb01b2033c3368be89f1f041419b8a4b06462f947c74fcb8b5a041451c8a35003a27544ee8be51a3231fc1b88fa51b8a363c2f08fcb019e22da88bc6db222b135c879c90f122e363a739c1a113e1370652d800d0016002444f8dc10c56280c44483c50646214c006800b001204148798a4f1ce6291c19b8a4b083228ec1b886990d2e254c4e3895f0cb204d475c4e73878a214c7398a57064600340058009068636e41a0869718521a644e351138c5628fa6dcc5ad01b636e46e251118d3234827f5c627140d370652d868914ae0024006800b0cf2271c330885100d200ac31586271406294c6e08feb14c5370634c85ad094e37042ee510f840e2742886c9bb136a37127f5c6f91fd64232885c4a7040e366a884c7470e9e441e3af84eea20b1cc40818faca2071e7400d510198f2177287fc4a921fb12845f450fb8602274287cc8eb142d43de3fb8e1ea1eb161c32e50f38016002420083f1068128ee51d800d00160024082837112b2245c6e28fe30b6a284474189c6a1e31eec3dc8070a1df03bc1b150ed80da01ac3eb50eb8bfa43a67288730889308dc08284d70086363c4dc89bd125e24144ad825d024e11241ba50e789b2136c5e950e5880e10240384c47910e22142038409188d34ce44388850e3a062469950e3934e26c45f2890506e2111c09150d787f20fec86b50d98832420c1b850d79d4a01c42b18884a19f3a0c33f8889110a0fe41fd856300e1431e1b98e2d0bc1)))) (q (q (q (ReplayFast.packedGroup 6 0x1c25fcc6f70f0e0b045fc8cf8a3ef0a541dd82ef0f2547d643c887d0f460f5446b5105909a0ef41e18189056a01c285bcc491a3242dc2fc85ff0fce21042db85b9220942de6248d19216d47ce37687208b7b15940c480708b7716ec2de51f192fe18e445c88950aea0664056816505b623744738bd1121a22ec8078141066626ea8f7d1ed0d1e3a8c66783f9110d47b6444888507f6333a8f5cbe1081222228f4c5ef0e320d9a8f3ce7512922f9e5f38706a3cb1d748f1c2450e8d36ae3d38daaa3c3224c6638195059e2f428efc33b0dde213419c8a9d066e387c2ac8489091a1d143a7824918ee47763ae87d8a3b70094011870aa1eb170487a8d70a3b32af40088013001e280a525c3251495475e192836e817f02fc07b40f3830a03ca8ead1d306de0dc411b81051611474e5ca90a91695474628b8d58a39f129c5f751cd86ca02fc74f51cb814a028413b887104e5311e17f8bf68013002462350cf8012433a86bc00921ad439600490e4995b002465650f1801243c2788c0091e213de60048f7891a300244684d33801234ca759c0091d65405e00490169abb00246ae4d45801235127edc0091fb53f260048fc89ea700247a94f6f80123dba7a4c0091e913d660048f58811700240454f4780123d1a044c009011100ee004803a811b0024046403d801200f201fc009007d2a760048a9c9d4b002475247d180121f42751c0091d4533e60048cf89e2700247894e9f80123a7a6b7c0091add356e0048d5a999f00246674ca38012328a6a4c0091a9128560048a14990300246404d4b8012352a5ffc00917fd30c60048c30987f002461f4c038012300a038c00900e12fee0048bfa97c300245f04bfd80122ff28e4c61f1415471e2b184c4a38b1a6444851c38aaa14e28e0c2bb063d46fe0bd8158a37b0acc14c51b5801246d28dbc8a7236d46ee2008183111146e60bf8470a36f10048db88869f7b05f40ad456d8ada3ef28dbca09235f46bc50551b58fb61f7454e89f0a3670d8c1b38381044946c62d68e30a35f00243df89c117c2227c00484091d4622228d6c85b0e9d407e004901ea357077c11f51a98d4610a444c44ab8952128425551a783aa1b5a8d2c6ef0fda1d227d6c6db2346286c6c28faca34317f42bb85fa9437310c50d91a09f5b3eb45e8825705522fd26c2c2351ff21cba091c5fb1b0a048a80fc8a7203d468e10291a183fe2fa28cfc20106520d328cec1050245466e06d9194a117422c62651998dde1fe4899400d808600347ea5197903a1b5a8cac4a718fa430234dc3d704120d4220ec1030d35068e09e841d03451a6e34d8fe284ab049c12a8452a3271c0c2a28522a323135c253906aa0bb010c82e518f864e3a2a8c6c69f1129462e3508cf4a30f16d48c350c1840e43044218c44a313127436e8706a30f1a642fd51858b3e20d28b0c56f0b35234e4698044a0bb13442824a6788522fda531c6991129296e450887294af16b42fe4a538cae293e2c78790832b064c0ca8894948f036c8bb4a3f86020f6c7614a39889a21ec51acca112e5019616b80648ad707840ec834880cb0b2c226402d8dd24172015cdd50bf9007619885b313750036282856b0b35002e3108394801300340058009003a282a014c0ab17d1009e24d8be8803b0034004800b22c2296c0138a4f084a0034004800b147e291c032802900560d941c18a0307022744438886f147228d4016801d020a1a84351861f0c4e295c52985ad008611245338d4d14c6129c8c0837506e208bc119833111ce22ec6d4907f1e85296e0138a4f001a00240058a3f148e0194014802b06ca0e0c5018d2114563474309861f14b6371c52b51838b5a11228c0c04312a6255c4ac8c731326240c48b8dbb1faa049c7f186610b2636160dc8d8493cb378468e89e4a2ff0fdc1b3517d820a0dd28bdc4a10bb945e6332887ca2ef16bc33285dea15b135c856517587ae0d248b9c2a5089902de06a80b6a2e30a845f4516f923a08328afc5770e593dd642382371ee9456e492823ea28f0bbc21f512387b610941928a2b14623c264a48de1119e0d241b7825321c5290e3328699208e35e251fcf09148628fa889c6991bcd438e1ed844ca18f0c94211810b06e13f761ec8fdc9fef1a8426985f89fdb128445d4feb912a331c3524f09801a002c0048a0b064a003400580090c26296c082915f1e1236547f54f098c26296c7f6915f01b604141928027149e3c2487191469fdb184c52d8105064a009c527800d0016002450683db0c3e189c52b8a531b2b036c2d690c5069625144a68d19120636524d7c0db135e360a784c00d001600241e283db141a29ce44f888894770f6c19280db0696252450e8d78804f00340058009005628ec5398e7b140a009c50683f111422224330915f1b6218ac4e38a0322c238ee2d78e3b1b05009e0058009001a29cc013915a9b831d7c6e0402780160024006802b147629cc73d8a05064a009c5318a431406036c3138a531e121db43a989d113e2010c11b91711e1b04944a883729e13189c2e9800d00563fb461e4a6f846e135c7864a438c5629ca013c00b001200340158a3b14e639ec50283251486277c4a7802713a2081c1a680db2225009e006800b00120e1c8b9801b0342299c0139112948729cc889800b001200340158a3b14e639ec50283250886) (ReplayFast.packedGroup 6 0x3a626d6c4191b59325e3ce8c96a46f005491b52398f3a21e291bc1eb1d3d48d600c8248a2570f7443d50b18dbe07643824f6d867a0eea16bc7e911260b5c7054f319eda285a649cc9306e5399e1928c1893c327842ee4e3f9c02224a705c6db0e5d311e11581f895eb07ac1124af18f42235a576c4250db608dc735872e95cb04145158d1d1fc52b867988dbc95ab0c941ed8e0b17b12b4636d8acd846e3aea278c48d09e12b262e58854957b1ec4442405f80be2af456a4ac58fba2b0679d8e1514552af630f8af094f30cdc42a4a378b6a1a646be44b5897212d24e0c8010f2524ee00a815880bf017c3158af08d6f22540ce85fa895b0f7c251c66f10f9029e33684a30bb902968918d2081470f74858409785f2311a042c63910f2147c3cd879081071d4c4394063a25a12b202fc063014e0294051805f15da020c36b8697010a22443ed883d15e238fc55e8a79012e28dc31387650ee61d645688ae115822b948c8808789ae42dc4c640859c7e029c051806301061b5c34b85ad1de22af2041c6b715e1017e578893b15ea38fc03185ad157a029c05280a30d6e189c36b8ad10d2e38d4572885700be2b34041837d10e611d42398753078a105c57088950f3a3bba041c5ad014a028c0428083010e41240828dc5064a26f46ca895b078a399c60c405f957a16b456886971c6a2b9404380830ba6021402f8255981a412202fc4430d2e17c455e805f1592018620f8ef11129017e42b808701061ad4030808500be0cdc61a85cf0b9a194407a89c109de09541b288710e96218e21f81f30785095619b8085010607b421f83c280c738fc2d68abd12762bd42e98061010a020c02f808700c619bc332866d1eee2bc445688a9159a2bb421f8c0d158a09541e283cb15920cdc1de83bb02ae03d41b3836303da218c4e08f298b9a215212ac425020a018453c8097146e0954650887b0f361e743d28ae117ea21ac8198ac1060211344ba89711bc234746608375020644aa12ac425020a23f44a98973136a28a41ba844d1b8a17f48d0889300ca0bfc3ee8254981b036c1ed8325181a38da12ac09714f228dc46b8e05065e237c4938bf51e5e2f441ba81bb04aa08fa6ecc7e51e51345e06d83508207040c35185fa998334646358cc0983b173c60e4ca584320d9a031c06315da22a4578406380c62b443138af080c7020c0428087246a3ddc71f85ad157a24ec57a85d300c213e45e78af115c21adc4568acd10d6483c0318879143a39f449685dd1b06125c562871f043e07ec5608ae98086345a031c06100c61e6c574871b0986173429b86571bb2329291ad235115a2bc291ace3f12762bd42d6923515c22bc431388a915a22f3c57652359c7e2b3434c8af11c7e16b449d8af500c221ac919cd21241f28ac5148e7d1942483c2ee4d35892e34d2918cce122ed48be1e5887aa457214c2e5922381ea0d9a72bc3dd089924ee49d889f15e138de2128c189b7f14dc32b493b92762bc256cc2990f3124ee30f8ad50c262b643158abd0c4e2b44911879b014e028c72b86d70d2e020c04386b51b620f1471b8ae1094e16b46df870310864314562893b1c622b326dfc5ad1b7e2752911ce571109487e3a7874504d21e0a90ec911037d01860308af08923124427851cb8c2213c2731c2a9089939863cd88091116397e1e2844c9ba31ec46d04d978d7e22126c4c157078104c609880f89a9f093c13947858d7e20ea28ec79d24450186030921c8143199443c40618c3e397c0308aed0df2029c050806315aa48a43c28ad10c2e1dc428e478580c22bb43c28773158221ac2538e5f15ca1b6405380a51a9e20ec3cd870313ba2654309862b15b2464455e4d4f8f0a21ac72f8ae50db21f6c35b80a70146184c36b8ad90d2e26ae2d68e548f0b018457680a7014a2ba44d58785115220fa4d5c0a7014a22a441e40619cbe018457a81a115c914766e884910a3901860308ac50d6e398444483f7159222143cd893b159a184c56c8e5f15ca02940508e631c7a28ac5168ddd1c86337c66c8dbd09ae08b45608ad10eee0e0413d40618df21adc36c80a5014201841a189ab15d21bbc37b8d4f15ca08a430b860d1b2e2b4456a87030e0e35fc3cd820715ea2b04442886f10d609f26a7cae513561bd46a78ad11b12472c57a8d7f0c3e2b528e5c6b7245622126c4cae50dee01841a186f9045202143cd8df723962b026a7cae50df21adc3118dd10eee21ac5608df70f361e744428af4935726ac6a7862b1579353e03186b70df2362490f8ad5094e277463f80db0bc216b46a751cb849e472a90fc84f0c46487c2f74d8993ba31fc30f805f068648bc56880cb15aa03e4253861b1b121782917c62d0c4603e2916ca35089d3986730922b913e068457a522989161322913c1570cb9489625392238e06488660d8a1f10f1487e24584c4a43b2ba43748ae0a437275c4da52198916471a90bc9bb12a630627b4c5b51ed2298a90acef90491484e6358cbea423125c38d520f892e34d443c474d90921d32906c7b9096e1e442c68494a4170c6441b51dd8eae4772904c40517c1428e5e590a2a40f233c2265205830e3564901c01701e9418e20c832d150a418c1cf5201852e1e5a8fcc36506c206148fc51ff866e0d848fec3f307ea01c28fdc3390dda0d941b0871d0e3e06142b191f98586)) (q (ReplayFast.packedGroup 6 0x47840b7905e9c47378447786e11c454c9e427879914fa4022992c5cd0b9e27c2991cd2f0c5a1df24b3c44d12ce0d22787c3f91e1d1f1e6b787c72643221c442869121c900a61ed8325112628ac5148a311292378465088cf06de0dc46bc8bd922ea0d2c2b581730aa200a25f4c3a707460ccc19a83d507a62fa298fc401109a0d84443931d99ee0b042b287d2a637084c38f4f7991423de298cc21106c14c5e44488850f8f1f1c872531595121b6c6584f8b8e8e3e2c3a5531385260042988c8a719ed4c3e4298215080e0d9a7a8c74f0e8e1d5427745e78bce101c2048f508bcf214c1b3930f0bce32b4445530f90a603c41b3530d87de0fb4038530b91164c261fd83f900e13d464278071195a3d42983c84f18761e4c5fe82c30ab21f626fcc3611bf20d9a8f7c8a323dd4c1626b869916e5395634c8e549cc70abc7315173855645ca981c32f045e44c2980ca2912be3ae297fc28b07754bf61db92d8a4131fbc3f8800e80bf017c9044bf980be2fe22dec05f0b79441602f9104a3f3017c8fc51ff80be47fa8f7c05f23dd47b602f91eca3f7017c8fd501f80be407a004c05f0011433e02f90cea1af017c86b50e580be4392656c05f195929ae02f8a6aa1e3017c8784f1180be3c427bcc05f1ef1234602f88d09a67017c6994eb380be3aca80bc05f202d3a0e02f8e829a8b017c6a24fc980be3f227a9c05f1ea53dbe02f8f6e9e93017c7a44f5980be3d627a3c05f1e8d004602f8010801f017c007401380be004a752c05f1d491f4602f87d09d47017c7514cf980be33e2789c05f1e2539de02f8e769adf017c6b74d5b80be356a667c05f199d328e02f8ca29a93017c6a44a1580be2852640c05f1901352e02f8d4a97ff017c5ff4c2b80be30aa618c05f186130fe02f8c3e8097017c0254c3380be30ca038c05f00e12fee02f8bfa97c3017c5f04bfd80be2ff297dc2af22a13ef61e083bb035a3ef2272c75b0fe613943a452f994c62ea297bc05f1fb6003c0098011007e1d2297ac05f0d0219f4038413791b604dc47352f3857e08a2978c05f21ca221c1608366a087017c0099042a5df158c2b285eea5db017c10f90330e3e158c8fc51fd884a2da28cbc05f23f9411616182c106d13c5602f8be10f25361640d91968227017c0099044817302e40894445836a3c521f3c2370db6081c38389d513be31245f28933129e382c398836f06e6361412b8349069a15e40ce82a7088a05c474083e6a5d72134428874b1e2e4ba61768248a13342642fe52e78bde1874262468780be1a1c3458070a5cb377c70552e38cfa1972970c05f001e004c8d752df8f2e1e441748298a5bb017c008800f0026273296dc7910f2a1bdc96cc2e705314b5e02f86830d0a439478851eb80be47ac4424d5d80be22846ae52d58b0a123429c52d3803214cc14d52d180be14bc038867b02921962967c8570ec21d1a629c76318a54b3619f833d140949ee0d5927aa5971d443a352c9829e0f02963c28f0f252486457920a9233248448c52c587ba0bfc22652c3926a235a8b4c63f0c72066c8b452c18eea20fa95fc1b50dad04460888088a57b39f46dd52bb8362032295cc79b0b2620d295bca2917b94ad6216832d06ed4ace43c8d2b1a414ac60d08b3ea55f20dc956c2b106354aae02f86c503a23c4c41d52a981660502749c0431d254a9e71e8d2b245d4a9612182789a2b129c68a52a3885a4a864dd8a2911354a7e05488b4a53b0afc1dd41e583ca0a0a94dc6a3112a067430052998eb21d1a94bc05f0a6e14bc0a7815700e22fe40455295a45e4a4e695907893e731ac4bd8895112218e416d857513e54a468838746a51f14d429b84eea51b129c945c4d71a294a262d68d74a50f0cb459652858aae14ea941d0f910f1325e5aa8b4f162a325c5a85281969e081c58a527f8cbe195c0be8158955b2ab459f527d96aa1e745a7527b818205626bfcb3f16662cec6bf8b30a4f31b6c381522b8b6208045f54123864a16b408280db1832254c4ac8c731206245c2ef86610245489602f80110026003c506521985da3f6e02f8fda930321044c0407984a201e2292c6f50a4936e62df922a8ffb0c946dc474d80be05e403847498e9a1d223fdc7fb01261ff2906c6db2449468e01191a28957008c25550e7806e439a101c34304053b9e3d78ee68a4b14949065027864e409a25ac48b09693ec65328fb098c71f0c6314f458b1e3d128f2c7f523c915b604f856c9e9b1bcc7a652018dee4802849c2a321253e1e3758f86a0130b9480444f18b0a13c2387c70f243146f60f691bc9fbf03047ef4fd98dde3f6293bc05f0022003c00989f0a4eb017c008800f0026283a691cd2324e7017c007801300222a72669c05f19a53f6e0088fdaa4e324144d843f187e22222937c3c520c149b60fd84970e4549ae42085dca4d310b47af5267802a086474f526587b637f2931c33d10a949862df8854a4bf31cc6dd525d83d61d2a92dca7b0775329e0218ca71bd949663b28c54a4af0f44550525587963e3a929c0ef24a30dfc1b2524f87a221ea926c37906c1492e21291d6a49309240fa8854a48f07ac1244c8d845a323291ad23509dd49168a989eaa48716b45e74a35879648bc51a8f8ea48307d4127496b83da08921f4c96b07d148fe0658368a47b0a5c3c949e198e6275c4f0523b845a) (ReplayFast.packedGroup 6 0x22c445850ea73b37846c5450f891614542878497273a4ea45df875f27ad4ea63b88bbea73b1a5c9f58bbf203a1df49d98895275228ac0fd939ca7d720ec5df885f90be21529f1d3e3081e4f0c22053e98b9a173c0464aa58026003c55284c8a7cf004c9f2c00f14114f8e20784bb27824f8c32e53d58ebe4f529f1c08f0a2e311a9dfc0bb277d4f864b28846a7b71c0c4b68c1b270e287c91753c18b9a173c0455395999621ea87ac1a11785311e26384cb002e2a9228ac5150ab6132a208c06d00de1042287c50f090e131a25dd0f5188e4f64008939527b64f0425d53db8dda1c5c9e744bba72a43d462393d900224dbc1d5888b0b82312c32b8697029e0cf421b82e105ce0bbc20b8497177e4e6c25d93b3a7464ecc3b98bc1199622545158a291cea3284381887b27572d8c1ed8b3889774e6c00c93db27ba4eac3be84bb00e24f7e10a82c4a7bb1dc441d855b09894f6e436885f1df94e5687a8c4727b200449ca861f27b529be5db8b2716f62c345378b98a7b7004417386ed05de1e4c5df46058c0a13ba9ecc1b5035a35c29e8c30116c54e569ca93c18dee4f229cac08f188e006400a936f02b201b49ca4c47a1ea00649e08c470dda1c5c9e7801102aa06d432d8c4b0a5e0a5c26187930eaa1d9c40053cf867a0bac9e6c29103f1311e9e0833d21ea006420b84970992103c263806f2402143c9e681b50022334c14893cf27261ddc3b893d719fa4f4462353d78d2e4f569d18bad112a28ac73a870327a7332c5e053d1909e222c1d5865ca79f1d7c5df53cda4024e2432d865702aa212c00882ef1e9a2efc3b88bad17822ed49e5c1a117794f0687a851727814f2617782e70f254f1e5948b5700f22d029e2c8af10754f0600c84c709861bb438b806d0aaa4f049e1c1b5035a196a9e0c0150022334c0ac82e70cba214c0fc53bf82f2056287ac09121ea4ef604984409a0f0c9c68353bb971616b45cc53b58bc24e662d68b96a72f32044455387969616b45a450f581260cf49c3939721ea0edc9cc86ed0e2e1da43a8939ea7334e5c2e093870032105c24b93990ee21d64262806f0aaa156c90086570d2e4ed40fd93b7273b4e8c73a939ca76b170432b87590b1e1a5c900877321ea0eac19e8417276a4ee673d93b2a76f28ac44a53b58eb21dcc0498417063620ec43683612767225451593b19cea2eb49d7d3a30e0e2cf41038b24a74b0dec877539d8e0e2eb29cbd38700324e5c3b88765098d4e5e3549387272e00643b384c30aaa1d443b487170dda0cf404993a50cb54e5e2079392a70f0cf4049939d270e43d42e083b727364e5c3768717275b1db49cf5397867a4e749c385c1273643d41d5888b092e4e5c34b858724024e869d08bc0a7570e0498c53a1a746332c5de93a1214d4ea61c08360a72f4e1c2e08019272e195a1f3cbb3156e2bcc5dd8b2b16860c941f3539b8de630d29c3d39d27361dac3549386a74f2edc26b8b7aa74b0edc9cf539ba73a0064264840f098e156c287875f0d524e6a9d1ce8517594e8651593859cea4e129cfc24d03f14e7619e809127321bb438b939d21ea170425f84c1076e0eac0a7885503f201c439e8119058a0c4c3c0539d8d524e6428b9386a73748043fd8590a70f4e6c38b86ed067a006426193870aaa480432d87fb076e1ce40fc539b8e2e1bb419e80930032171c42a86570cb2216c29383b7098607e43b7824ca73300649c993978a4e4e5628b84c4a72748045df539198d6429a9c7c517098d4e363548656a717217442a53898cb60eac44553878e2e1bb419e8019098615542ad865b0b220edc279873f03f14e163818baca7070fec03845138a264e062ad84c2a36b46d43ee8fd913e140a60a7818507813f1e81488eb08663f1a9bfcbd506dd443e88789d2a6fb01c42978f46a6f70cdc3c987b31e264b268cb92c8a6f306c40d583c282330bac21f40c18356030408c5377977619945d0537589ae16b427f8995121d4dce19f83c29b7f17346df4fb3843e0de41b44a15914e3ecc50a522b988a301c2f2922b0bb94dc620387c9110d45fe19b917ea6df170487a8c4b0cb94db633f85c1202e22143db8cad02f6061487a865d189617ba9b5c83b106a0b74158876906354da66dd85dd0b5e2e42952c07126564cba6b2c211254905762e385cb02fa35940ae85650aae48029b3c85506720cec01f536590a20d929b1c21318794d867218993101a34d427f535f84360da29aec6e70eae1d1a7bdc1391ef54d6e1e8924f198b33141d053598a6e1e429abc0db15414d56275803ea6a7004c504535187b6113a9a7d2190e954d36275874ea6970b8441d53498b1e06d41778010a03306f480c5347907a20d415e831a923b247446d53458a6e4b7a903d20714454d0e1808ec289db13ac276800f007d4d06009800f0022284a99fc18701e90c7e13d827905720c7a99ece9f01ea01ac112533b85720c7299cc57f09dd4cde10c83648dab013436a8132a5a31aac96853358fe2246618788388543076416882a112314cce2d68dd2a6630e1c236846f0626060c03850cba27a432a997c0ed06c54cb6332863ea6570ffc1fe8070a3c3478432c53298b8235c48f0c657029e14bc038505f87b60194226834922ea094c48cc23f12320832014c4250e4e1b8401442a987b625d450e8a2b21c6113c5ec8d790552))) (q (q (ReplayFast.packedGroup 6 0x515675c8b52a8a32d4c20f8b66a85b081c5a151558cfe354a823c31110753d160078158897710645b143b7882e12ec2b08f4528aa50b42e68489090e4554a0894510e2e1d943a987fb287a411c009843f07da1aa432f8591076e164c16282f327da224c5168e43102a2ef2823c661082e514c1e283ab07f2197c34b8bc1208e21f2a2ec37d06c5516e3548590a8b3158433a84c89be34e8c6f85447866e511aa2bc7650ee21312a2ad42d1e8a45545df545385ce0b841625451897619d4a285155891612242e6879727922f2c1db865f036a4552a28c4bb289f1584a26c5170995512e1478796a8931da43ba84c4a82306d4a085447867a089aa22c8510dee5092a21cb9d1686399c588540b866e502aa20c28b14114e2e9e4828f0f261e5c29a8800a11f2cf46bc8b669e8b12ec847870d27164f24a1680190a1e3d140da8012a3a319143c8858f100117a62f491d0a87f2d5c7088b40a8670d841b4833b01e9143e2e6850ea827215479c833b0111143e00b85370a1d4e2e8478717097615843308497282606d49c584b9177e1d943b686a70d5219ec33c801300e20b9c17082c528664cac21d4d4991423522a1ec67b00e14e2e25d8675282612ec84787170e1a15846ac908d0eaa1dbc3b393c70c861a9c9c5833906762822a1dcb8f0b5a2e72a09c4bb285a005c2e69412a8674fe4a1493f71b7639f450e9432a87311f4a1bc87d178d50d60c3818906cd50b625d867528594ef604893bca8672cf47088b52a8632d2c0828afaa85f4cac7d9542da3a212eaa15c1f9011550a65a4820316654f665c783cb16b945562c78012a11f423c25d93d90c8a45540da8440a7b312ec33a93d8a84f0f441e58b2ea84b03240445423969e32cc5b154219bc22d5c59490a91771423e25d8675211d507e9958362a6970bbc9a5541d915617daa0dc01327cb00449f254138912143a552d3d31549504604881ad1896197a847c4bb0cf212ec2b084cb0cc2125c5df87710ebe423a74ece9d10f94f666a985cd081e005c287c50f0cbd423e5e093d3274621e46f8d38514392a9665088791781143e0be81ad02b112ee25d850f154a423c3868717279237c425c85c127b2504c9fa808d28221d943a988010f260ecca0ac8651a1d504e2e093c9183a4ca46b8808d051e0eac1da8793058a343c411873510010ea683083f907f60ea403885550f2d37c6287908f0e1a4f2455284bb282606d49fa8df10ed612cc5054df1a82606d4552850f211e1c349e484bb280250542c780131be25042a09c50f211e1c349e48717154a12ec6df8c1d281a5024046852f211a410aa05d19706cd423e55294130b82502c44583f907f60eac8478070a817504c9ec8aa52816506c9fa850f0976507425889d3011a2834a0f87710ebe006c0d09276a83f0234821541da7b24fd434b85c1082e4294a0a865d0fb6163c1db80130f2e281ca0886d90dde49dc44d8a2b1bba34443069340a8372a9428782ef24525052a0ccb2716d2448c59f540ba816504e552850f0976103c9e1905f281a504ca0a858f0026131c0468a0b282f1dc43af8800a82b1e443ca884f076e1972a09c2ef1796022aa06c6570cb6213c1db8796954b2a94a0693d90a1e1c349e48440a823003c5054df18eca37c2a07c5a90dad50362878aa50e1a4f2425d940d036a3d1400990a30ed606d40078013141550362878aa50e1a12ec6df8517214525562e78955001d50260d680890b9e1962851d4012812130a552d0a30976143c55293d90881502e2e092db8cae48a628b90a4a147143c17791550a2e428a87acbb1178e43d45dc4aa5881e4f0c8aa8aa527d2195c7a2858f245201bc96d4aa5881e2a94009865d0992213ca04c06f25bd45561778f5d25b5143e25d850f22aa502425c936f02ae2822a04c4bb0a1e45543868bbf0ed6500482f8a090b9a19741da886510a9501660e93d50cad4fd6007858720bd489e504905f8b9e489a2b5c56b20bd45569dc9154a7db2ed49f1c7dd177937ee995833b1bf54ed65bc8b25176a2e5c9fa8b0aa2ab10ec9f6850f0e2e1c3425d844101264f046258bbf0eca1db48aa884d281219728aad3e327ce1a5c9f684410126312c9e08417092e0df4a02932b096e022c19d915501961a9c5c48895145639f49da53e3a7da11049e093e2a8134efc8aa93e6a80f182430d8fdea80b0da49df865ca8071ffc93954018aaa122426153ff864a2cf28e9d1d316394ff69958366a7f72d5c5a0832707414fe65ac820316854fde5a5820316694fd626b906aa7e74e1c5a28b4b168e2d4458a844915f54fc62e78a08a7df4e1c5a58dc515f54fb60488c4b27854fae19383c707414f9e59e820316a54f8e42a86590cae03149eacc4b09120232287c50f2773187c5df5281a5022cb23c2c6bd0f094ece24384eea7132f045d68ccb27461c0c60d8a1f1d3a4e526e0c37f06c5143e9f1840f1b82143c25d938927861aa49f34dc18a1e4f8c20793c30976105c5df93b31b824ee43548012a2db1d8442b916ca7731a5c24b93d5098d37062078c1d0cae17342638a0d1b82274a9d9c4bb27c6143c5df840f2786145420b84970ee21dcc3ac84c709961734009848b00de197432b858f044a0ed434b885f10764ee418d53a98b9a2822287d3e3081e12ec20b82ef05d610dc17093c10cba195c0ab83ab076a) (ReplayFast.packedGroup 6 0x4e3e5e08bbd272a4e4450b536da71e04b6062812d29ae227c9b654d7825a03143b58d5929ab227c44254cda50e2d645dd8bc51656518411b87dd2999534e1018b3f16762c4c11b94d18fba533e21694cd9bca2f72a36c4251d5104b6096861f0189380ea4a8a531c0504b6062876b0ea61d9438b870d076e42346ac946d02593f2e7e583d11aed532e9cc8b88825b01bc036876b280235643b687650e2e532c9f3876b280253143b687650e2e1c341be836528d6173c07a886b025a11cc18e82dd05be07e49e054cb80da1db43b2841127ce5314a6383670b9e51aa64bcc97165953265d58b2316ca2a2459d4a6f94de2cfaa63c36706c20e0c07a54c590a619748348e5ca987233c7c954c199662874a5fcde11d314a4e9498cb2a97b32cc6958e3c818b17a406254bb8fba38f274cc2371d3152e643e94b7a84e529c596549b9d3a2f02264c33b141503165df84c9018a1c34a4d87510eae2ca45e1901f16ae222c1e28b6b06023e3c831897104fe31ac3c994b18fb62f72a4dc4c9018a22144458517078a1c34a4d876928da170426090e519022d5c5dc8bc316d61f7420f8e3d1452257c9fd81350d7e1962a4ed07912c62242a4dc8850a2e228c3c054919bbe2f72a44c5c70d4e195aa34cc6b28a2224a9b5cb5504062cfa500c9951401428e355865a9923171c6484f53909641a27a2cb51083e2d92062c0c5177d3cd60d981ab0cb50e96a488890818b132438b870d076e03141d285c114a6428c79a936b0f2651cc7a28d71115e3d4a9b5c7f1241200445054f35a146132438683a5018a1c5c79a50a389920e942608df901893d4e7a985f7056a0c5c36284709ea70a6418887849e6b17045298f350f2651cc7a28d711bf71afc35e8dfa9e8b52747a982891e893cd63f89209208537ee9b587929bf31aac6b89469034a2b0640f88210dad0e9626480c50ece1c34a0084c321461e443cb8f350ab61fbc2329312818b132438b870d076e0e9406287550eae3cb456084c12912526c3ab8f2d1bf217049e3884d1bf652daa4dcf2d1bf2170442a873528e64f1c6fd8a0aa913132438683a5018a1d5c79683b70eaa2b0426085c10d5635c4a34873528264f1a6fcc5c1278e52c46fc4ac1a802130c851949b0f2251c42ad9149158241a42e381cb0c5e11ac1bd93c6958322c4232c6ab0cb6069436b40c5874a132438b870d0a2e1e04a3684c101890c1e0bb8e5c818b17045298465291203146b886a710ba215418385c10d4e217442a869714a652dc1a094730fb62d5c5be8bb915822e6aa5bcf39141503162e08a53277e182ca17885d0c422154062834128e61f6c5ab8b4117362c3c2168bdd020a52be9ce8a2a88cb52242e0938d0b521194353885d10aa52c4a578307817a003c3608306a95f0d0482181f528e60b8c310839088cb188423254898b825222529c53514a552061448fef86120b12562d3132855293e29a8a4e92c73fbc5b44307a92a194c0c5807105120c1c16246d5a4ea41e496e4465916235c436b817729010e96264870d295e2b143aa87571e5a0e94260932b278d0e961e284972802130ca4d879700da156c3559069039609fc32d85ab0b8e1b5c317813524f6119436a80cb16ae2e3419683a50bc231fc4b14ac589921c3428b946d09821704a44860b10ba2154a598d710d2e2d5c5be8bb917362b145e154b5943219c2a36d4010986428c3c88797292a01b400a946d01222002a59c17b1cb952be26487170e1a104420694af0eaa1d5c79684c30b8252cca58c84d06720ceca0994b0a967170442a87350f260ad403880f100160d92a57c41109921c3428b84c30b821034208938d291252bc19c833b2963022c82154af8b822154305885ca9134e3435594890cb14e3629a938ca8571e4c90c942b100152b61cf819902850e46025839104e552ae5ca8dc516110e76196839c93930e944e483a0a9531e34146865b029201c2a53c3db16893c6e0bd8f1aa94b30846cf438f871e04caa51c4d71b3d52865a58b5f0832474aa4fc8531e9e4f028dcc18523715276035814d01160a6281ccb5716522ee45e1903916d5526ea0090a3292a0042264d4650991526648e820aa7a34f4459052dba4e63d3454e515596ae2e6c5c68b6b161e16b40304d9788322d72264c4c922aa365c96d44c9a8ca1322a4bc37906c951b60ac93130b1e196a264d46d099243d2a4ac79105d21e5a264cbbf28da1324a3e549397ba2d3aa48d48f0fba3cec5aa548f9e762d42887c00f244a49dc008910ea91b0a24045824103f1522e5ce8b8f168632d45885489811e2004a345487811e2002a42c15301114b8e3ce924e89931d8c79686ef09924294262945f0f224b8c03687f9035e3d12264c6ef1e5a354c264840f00de1e5c834931325bd520e10d8360a90322c436b81a503a951fe2d6896ca8fb145c3c1547b8d520042a3cc425168951b6a32946ca8ef5084515547587a20e92a39c6f726261e4aa36d45928d951c637b828d0f2d51b65df946d28921dd4036806f0aaa517c32e90691e7e0054904879505320c3c3c2546fa0d214bca3486ab1ae151a60a4815328d201c2a36cbbf0a2e375aa35c65728c619726ebd0a50efe1fb46eb54699fd20222a33d3bf06cd4a1e1929286a8cb17049c75463835e4efaa30c42d16b112ee25d8b4ea8bf429426285610cad)) (q (ReplayFast.packedGroup 6 0x12241db848b292a1b049ee5417909a0eea9eec4890b9a19743ac86ab0ee61d9434b848b092e219442a8337075e4f749d88a2b1aa550568df9466a7eb53f4433ca2b1a3a219a6c6cd8d16014f7645786a908e20c4400953ad84960bc29cfcb33040e2c6a433c86716f14e4e1d78854a5ff465c1dd522990f6489ea6b8a169fdf0fb473cc2871fdd37c62128b6a989734845b14ac596be2d74529cdc715f9219e5c48bb5172e1d362d68d7c881f0294244848b177e03162e6906914a6525400940a5881e4e4c06283970e9a125c0528ac5078a219c32b8659280a53ec614855518960ec49cd83f9057e515c0498e7928be4f4c3bb83e71be24e5273cc70d2759219e20794d510cd375e73c8b3c90cf03149c9840f158a02947e6865d075e0edc3a683c5244e4e6c1d886971bae4e3c34b83c50e1a1c5c3a9876d0ed6217c42a81f9273e2164433822d05be2cf4a6d930d08e613040e98e79971237ee5cb87fd1615375e20787650ee2187c2634ac5814a4e4c06283b7158a5014a7d833d25fd2b167e69069244e0cf4a3d40a5881e4e4c0628dd7014a307432b865923c253d4614815507620afc2aa94570a6a03146fd86f729ca2b126fdc55528ae14d40458e790f261c349ee40a5881e53541db80c51cca02946eb83b7018a39949c98dfb2452417ca2393dd8dde5332914d2291bf70edc0628e65081e4e4c386875314a6541ca0a40a59bae103c9c980c50eca1dc485284c70cba0ec43ca881f219e02926ebc40f272603141db8ee51bae222c6fd8c1d0cae4784045808d051e341473cc801282e1d4c8524dfb9bae0edc0628ee5081e4e4c6fd93dd20be1974a6688570dde39e43cb53dd8ca642941de875f067e53326fdcdd7081e4e4c38687530ed6380c30f94009baf0edc0628ee5111602962078765018a1dc4852905f13a61dcc4e8875913e2125c3a68a05040e31944ef893313aa31ac046808b2726517c34b906911221f6c05282371156095c17993dc881f37ec1db80c5177e50ac7328dd72726103a732d2010ca63bb2207c40f29e221443298e64881f511c20794470ca653cc1e182950f1a282ca3793f49bf72efc06283b71bf63b9619e8ee49bf750ac06283b72891375ea158bbf1bae4e4c06283b70e1a1c5c5298dfb0ed25404a2385550367511c3298eed14a6541c1e1828f052a01c40c28a0b03664fd2a83c33f075a270604589c0aa035404a12d425288137ee38b870d28562efc06283b71bf65124a80c33d052e3be40fc5449a9e2509632994f3077937ee386942b177e4e4c06283b7284a511c2aa86531dda53cca23865307860a3c3c6807107de37eaa23c65d07621e5aa12cdd728493bb619e8eec836706cc064542b977e375c9c980c5076e307432b865923c253d42aa8535051e5404a23944928560eeca82c33d141550ae1478155183a30a415f942b0dee5332a23d501177e03149c991e1051e19640aa86570a6a375c1db877b2a0a0eec682944710460b12a82cc1d18520afc50586f71eb23d3c0085501818a2efc9c991e1051e1c343c987170cae14d46eb9501058a208ca81c2e3100154065df80c52726195c29a865902aa4784147870d0f26486438b8c1d1852519450554ff84820bc2a3dc3bb052251eaa7ed3ed112153ee32b86590aaa053c03854f998d64fb4a3ed4e11125509628b8780a44f3f349134dd7818a0edc5df8f2d233250946eb947d067a0a5c00894f782aa0f0a6ebc75b0eba375aa7ad393018a47841fc888aa8fb5094062947d0ec64294a78547da84a51f2a77c33f10a950965df86ef272603141db9425067a3d6439a8d0ea84b4e4c5df80c5284a418444283f90d7e4782a12d393177e03148cc87571e5a1d341db94ef29e2155432994f5109a0ef41e182b500e20fbc0c280a503665092052c69727ea41249128113014a49d2a7acd0f29e70cfc50554f1a0be282aa77c0c5183a282aa76c043020a324aa75c58b0b1e1d3aa74c33d29cb1bcc9e682470021519614581f8a7e3213419e94dea72751942e0939329ce173c42780c50eca1daca0094d92726535442793930b821c5c846855b00de01b42e394e70ed613cca008765018a1d341db849727e21fec2e385c110a6213c851945b00224f341488ef907860f1420a8651115a1b5c0e98b3d17122e5ca728b0aa9cf1d4c3af84c6a9cb0c94862542da85a2caaa6fc08b011a0224a0153938b9e282c06285170b8250049c94cab915e32aa9dac42516c93bb614b83c28e9b03141db83370e9a537c2b085ed25ea465c776940a810f2e5c5738aab16f22ed45348b0b164a021c9da54df8e9a187ca6f53a5866e0fac9d254df8e9a031428b85eb29ca4294a6f54e58e2e1304a0554e1884a2d9aa6bcc6b1aa734845b3474d818a0edca6b85611aa635648cb8cc302ae1d32a6bc517098e1c5c06283b729ae417c19b94e129c721c43158e9ea9c30edc06294d729bf2efc82f92011415537632883c2a147055485154dba7da51b65b38b79176a2e5c26b946ca79b4f340085223866e0fac7f99222a9b3480404694418f225254400474d8e2e0cdc25e919728160eec661874d051e5102a6bc3370aaa103c8cb87170776330ca0581570e9a0a3c14593d4a99b022c0468089221d4e465dd8bb3178a2cac5b687dd15d94db60d08b4e818b031430f936c992f4a1ca6694d3192d) (ReplayFast.packedGroup 6 0x60436b5525912a22448fe87dd2769548e9f68892aa430fb4a8fc2b7077554765148ca11782546e59e8bd916cd54660d987af177d35c697a8d70aa2f12540455515864a2cc4a518b12aa272dfc26b8b9caa1b19e44454d89867e362214eccfd04422ffa0d9c0a5053a2efc374950d036540a62e6950a836740a4527950f036554468cb83bcaa1f4f240da94faaa1b1ba419e9201052e542429785350f26085c0388801029e4f247765029a0521734a12c5cf141540a6a859029141506ce52794410a6e194c32786450a5e3bb40d99424a0530cfc0ab937d183a197c9c593c90a5e14d40389029001d542e29b84950f221634a205509a4020a5c0fc85350f260bb440055079a5a224aa80d2f50bdd53e63758a08a9eb50f432c54658b9a196432b814f0a5601c2a26d43d0cad4df60ab8c1d207650f29bcd43d071d190e1f68ef928c90e3e28d86d6853b2efc374913328f61da4052838f29f605540da86b31dda0a7419b8cc32076190a14ec1b50e4229ec14e82228c870fd48cb937d0a5e20842b3885d0c862152952c37b25490e3e5df86e9226651ec3b38769014a53ec0aa838f066e1c84110821929f2171c968865ea05306c4a7a438f8dd251ec89994fb0e42055437481fb14f62fb43cb95010a5e088c0389507067a3bb4814932926f210e40d4838f2899541e53d9501044601c419e81890781540615f821729e60f02a7dc00f208553e6a7c85cd0b9e0222a7cc85d1a1d53d60c380c8935330844d454f190a60f0a899c7f1226553968f0943d8cee50f294ed29d044551ee29a87ef0f2124fe21b9446860b3a0449f8304a8d314c4009544f99860f04173829aa89b2ee45c68b2916fa2d045878325046e329a93dc5f700e13c6e15f84149dcf055c5ef4e9d943a423a14ec2bf077d0296096829d014a158433a938899231d843af87530ffe3c6a207c5cd0026055432f429d881e0a72386d08f17810a7614e944f01490a760528675025a1d54386829d014a158433084972802130c00b85cd090e197c0be947b24f605646488bbf17961f6c5c68b9b16ae36ec6028bdc9923216c6484dcd97722ca45d88dcd168104b60528561081e04b4a2645e996d60f6c5a0412d814a19e409643b790b21822096c0a50ac20a7420785e9025a17342448ee7270a005c3868661076e197c0be815900e202440d294411d3a22b4438846f057611ca74ecbc11d3a4fb4a348a169dcf029433c8ee6871f01341c74ee78bd204b424485cd053a197c00b80a502fa0564048870d1dce51045df54d7885a2d5a773c5e9025a12242e6829d0cbe005c052817d02b20694207856100e21c5c33083b7177e3b9c5e58bed0fb6208c15a847129372f1c5ab94bd16d55126429864b207517a6a4d87170e1a103c14e80a50ac217a43b5908d2802005c2e684870cbe05f40aa80712896536c33c817d0ff6535ca2480130d921642a6dd197066e531aa6bc66128b32f0484793d5a9f2285a2f4c29d014a15841db945900e2053c0c483bd10a60cf419f865f27aa14dc2f454598a2e103ca00870d28b1526e3b2840f014a15843b39401053a130c2e6865f02fa1c34a3dc07128b3512c5df53dd846e2c6a9d6c59f28b549964a49264a723502c19b82b325fd4e3e986828f1dca089c18b930d05894e263a9875f09954e163b28771099546fe15a8796853b1a9c14e4aa5a61a0efa14ec0a50cf20a7235cc8a11a8912de238886d08d50a7625b91bf053a029432286970ac21984a2c8675091651bc26594950ebe53f45528a28896f0a743b5876d0ea61c348df80a50c8a1a5c2b08661076e19d433d86a90d561ae435d84c300e2510400980190ff653f45148ca1096e526c184847104960ad417844b78eda12dc9c751bf853a02942b087650ee219d42654f3f968e2c645bb8e9916b512be095846a853b0a745df440f8cea029214ec29d09160294322949528dd0a762f480a5814a005c2e684890916103c257829d0cad3c6e8b6877c90bf22a423244af9116221432e906910be0ebc8df429d895e4f7405284890916031420783b70539311e07a8a8c853b3c6ca3784890b9a005c24b829d188e1ddc3af865d27124e42623c08f188d0c869d19384853b51bc24485cd0032005c3b6875328f61fec32e8f3f00d60a7419093aca8f74e2432e542b86fa0d829c4c8ad10e250aa78dc4890b9a005c25c84970cba41a4a358f3f237e21ac438806b1e3651ec3b09388a8f7357c9f3546f8d521aac009546d97162e643fe8b0ca7430cdc1f5837d244512be05285cd091241a43548013091603141db840f0cba053c9ee8697092e12bca36876d0ec24e82a36c5cd0d4e122c24b938f0d2e4e4442b8855066e354ca33d3d3145639d45d693d7a8ce2cf29c8cbb527ae2eb49c881a123f94e3e259875327da2ed4592823728d93b7617182df203912be34b88ad096e12bc3b08387061a3b749c744af8c3e12baa33cfcf1649488e1dd82dd08d912be25b8019002e12bc19b83eb24460eec1598224895f122c25b88ad0d2e006411384af10ae21541d788710d8211baa2bcbad16f22c945cb8b3d17122c2c73cc5ad233512be25b877d271e12bc1e28e78896f1c5c25b9449a61a39e673c8070a88f0c44238542b9e363cfa9eec0a5081e4f7424485cd0d561dc43b2861f188f311c32e53dd814a1aac3548013081e))))) (q (q (q (ReplayFast.packedGroup 6 0x323a418c14f287a549ca9445f78a5e4802138c697014a1dfc1388831115e17da8c7c33f26fa4aec00750fd9cae14bc3cb504d8dea14dca3d9133081d411e0a7865e9caf0cdc964807093db213c324944a84e302943bf85a3232e01c413881d1191d1dfe2d28e5684e317dc137827123fd168e1f983150b4517de19b9551232e168c038943d029e36fc1e0829705ce502421f45a3851e086c16243518b4627b45df8351178e06cc2d188191056209c3cd8bb117721dfc78987b30bee2d5c94a8b6b16522ee40e8904716820f448c7504796ae0ffc238841728ee3cea2fbc161165218745e38b8d0d2e2d5c2fb8b6b245e503450b866d18d6557a1a8cbbf178e168c413879b165206cc5d88bb90efe1ed478987b306a24bd428b8b412a0a37dc8238b6a86a306cc3bf8bb917622ca487e814f287a413435391e72a0a2d041038bc716d653042f48350a3cf0cdc8cb9518a1fb1a5c826c14f287a54ba2d1cbbf1ba2168c5df5047979a2f622d1c1b30efe18742d14f59864a23ba732cbeb14161bd49ac4dcd82ae0cfc9be8caf07861acc14a800e97d71bdc19e8f588b47168c0d9877f1772411c5f58b8d178e2ec436d8b290c222e6c2d68e65145639d4826950d1b99399644a8e6529ad37365a08bb117721b6c5778ab314e228ac5148e7509ba23bc6508dcd0656128c87e4e658b4e55349868891112a1f6c20b93c50bee3994aa7831128de53ca5f5c1b31652543c5d84351971a2f1c36d8aef156629c45cd85ad286e1b6c1a88a2b19ea558a1a8c94923ce1374477835109420cac5f5538fa4023b94297930ca6f30cfc9be50478d2e2d045e38b291762169caa6950f115e17dc9bc87db0fde1fc482394fb16ae072c1e8842d071e1984a1c5047a08e4e3aa87cb41040e2f1c2f4950ea86f19b4a868bcd286d558e50e82a92ac3109c533550f96d62bbc5598a711be237f4a5fc9490551168e0d9877f0c3a168a821c7e709b61cb22d1c1b317622ee436d8b290efe410c2d15491959a28aa823c437087253ea821c5a7208622bc5ab94910d561aa4a7d87f1208d52462d3954d0bee1f6ca488dea8b472ca45b585a320862d5ca5f9078a087169caa691972aa2410c35586a929f6543c14a86f70dea362450545a3aac2168caa65561978e2e3434b904316ae5034337866d2abe52fea5f8a2aaabf0f2c20f8aef156629c466388930fd207944a98e98a98341345e6912a83cb275c4af904d11be2fd449e8bd103360e8c0f283a0a81b53045ab5043a32e554419b955f183a36fca068a0b0a6a1bdc14b913307820554821555fa87a0a3c5f68d890782282c3269200a6534bd499453df851a4f7aa82c14f2a09145e28b9500aabb54040385383813602742294113801e044a787d54f1e1e4e0aaadd0e51115556667a8f83112942d633790b4aaaf0b743ca55559e2649eaaa9c7f1062210dc9558470aaa3465c19b954f877a0eec0a79546aa9b1ecc0528e56a2571ea48954a818dea2a02aa5c2350fd2382aaa4c09d013208dc12e45f78b4e22bc9bc87b50bed4de603881d126f1551e14780709caf1ecc29786770acd374633c8dd085f714bc2b3414585f6395a05bc907116a051405b44a387c6128a4b5c2b312d5299e2568a6682eb19bc0ba887caa1b12a43d38702aa170694a61c17703a93ed63f38fb4a72f1694038447daa8e55220d9c47d025a542c0d98bbf0dd21edc814872117722f0c5ab87dd29861dbc109821d16fa282c96f8bff0b9e14bc830939700e22dac0c2817b1c7a453432c8a2b171a1a5c3538d1d0e9a2e6aa61cb29203e2d5c5e187b716d6543471e841f2a8e28c4a618b40aa9308845ff9060aa8f0afc3db86e90432439429792deaa8b02443558e86836711f40d987b7177d542e23e8da18f8219e46d054218cde19b446b53438dd214dca858dbf2153197c0be90f09a9f0f2c9a1447d977250845e187dd08fa2d5c5e38aef14e204b42168bdd145628a45168ddd1942257c7218ee9215209443b78b7d2a8a087c5df86e90e421e6c8788ead101e05842cb82f3216648bc43d88df16d60f144a183791f660c0c46880ed058e0ce40258d4eaa8b2d5c5e38bc315de29c45df8b41287e42cc374924f1a0e54dc2a8879b02d209fc3c9879711be14d449e8801058e0a0a854cbb928422f0c3ee847d16ae2f745158de1085a42a459448d1843e1ba44688720aa8703b41b455418dc21cb2a9fc79b2a7550865df87af0dd21d9c3b4847d025a508439081fb0442086496f852f0a6e01c45948b7d16ae282c2e7833b029a039c42a80c901f62ee442e832d046e043c587804319254c969928e4113e154062e080f12a0154f60a68658a84311f45df87af0ed250845e34547918a26942a3542196822d5c19383d10dd210b4a10953b92c228ac1cf88932a7309fc72d553787a20c9c1cf45478a0a141c2a3859aaa6b1a8c44d5533837a2fda096c713025954c61e88d6aaa572d4c1e88b3c88fb06cc38a8bbf0f7243c423e814f066e465ca1a951987821e2ca95447d83662efc87887bb0f72546423e5505a61a54ac3c5853707823624a82552faa5206049bc552d884a2db223ec14f0f362ee45e18bc716821f74a1e847d261a54a4a95878b0a6a2a94893843729f511f65b58df108fa2f62a95d05f0cba214c2e683c1052e282aa94d1e10cb6214c3c583c0aa4f) (q (ReplayFast.packedGroup 6 0x31ac28b85cd0b9e46da28bc40111161efc5f087bd1e462f745ab4269977e2dac9708bb902a62f0c3ee86db210e06cc3bc877b0cf248ac036806b2556556c28b8b570f3638f45158e750e0a18440fd8268a5c306cc0a986290ef14b5e1bc840117fe086c18981d706c20ce412782eb05ca11b444082c4a5930d84429840106c20da419c840111161ef45f087bf1e46039ca358537236d3c8e0a78f231cad45561bc84010cfe2ffc342821b286509a6036955b22aa1a5c6df826906760ce48d742699b7e01b4aad840906c20d9c13480e702f246bc32d86f70f1607e2955c67900da556c204806b066e053c7878e572a520b9c14b86a90d564b82915c67917c20294445867923d6439444182fb8b420bea904c88b1b8203b45f05121a5ae47aa84dc3470e0d421e0a981b321e9272e02e89cb0ce540c614b81f89feb2f145b694bb16b13fa60bf818106c53dd65c581a1171d3d565cc81a117392236452888d08ea07346674f4b8f6617da0f8c22503e207b487e4ee7867a0f02746c8292a4e333a732c2e7077937e619388ea8b23149c2c885669ba30c443f892aa9b6f195c6db865a8b2320642c84db3819636ca6e6c95b06e933be1968f7497d319fc6b78abd110a333c73b817b26de4532560d46f27c91766986843708e1168e4eb8cd10bb226ea1a8c01501e9075e1bc821b04e5054e0a98bbe808b235402241539ba22efc1a8877516fa075c5dc81b317621b6c7348aef14e2054c3058b9b09ae168c5ab8ac11e75168e1a8877516fa2ee40d981530c162e6c26b827103ae2ec436d8e6915de29c42d18ac1945634746ee8cdb210e299e61285fe8b47224444a87db082e168c6f84a0b813e026456b84d70a0d207e26b8f548c1f4c34aa745a3863222bc98684710da60744aaa415383ae06cc1a887750c6229c45598aef17722ec45be8bc7171a1b6c73481531682148c4da8a29112222543ed8f4b082e2e345be874d173637343538e8d1cc9148e25386db13ae3284622950d06d6128c10088d711b626647dc852313760cac45d84d10909054e5e38b8d0b462d5c7b38b8d0db62d5c3ba8b7d094e275c65087030f36183c5158d1d0e9a2e6c3538153103d183e44a9079082e183c5b545a3978e1dd45be85a3136a28a444888950fb6105caa887b31cca1d346e68b9a8b47168c3ba8b7d0db639a425389d719423114a868703055a1e6c5058a2b1a3a1d345cd86a71581282e5778ab314e2224444a87db0fd2105c5338e651dce2daa4aacdab1082029a470c3470bc1183e138839186320de4457932b08d909c63d980a50efd075e5df8bc703662ec45dc86db0d2e0d440eb85c104e22d041c88b57064e183c97a8d711b7e195c09a852f0a6a01c40a4814d29f6282c3f8830f052653fc9be84170f364d6a307c1b30d2e23821c8cb41178e2bbc5598a710d2e1dd499487b5062a413490483ed057e0c945b58df105524e746f088ef0bea475c5cd822d0c1e0e42138c1d70b821a5c1a88775036609c497a8dbf0cae517c297955c84e30d4434b81d704e206cc470c7b51bf109c62d1932883af2f1c0d98bb117721b6c1a8877516fa2e34253827103ae2d04470836b0f52426a470ca7115662bbc5ab83270db6238450e8e751cfa23bc6d58c450b6616c410088bb11b619bc06e8e5891c32d5c19383d1094e1b6c43e866d11c21c1c4ea89df11d6253c2eb834e91c32bbc2518a7111ae24d4483832707a2129c36d8ab30c62238410089a71f7223bc4b089c903363fd40a141d786a21dd434b8e8d06a209c434b81d7103f4d14052943d2819075e1388bc7053e0d0c5ab83510eea2df40d98bb1171a129c5dc86db15de2acc538869704a218c40a98a1d142e39d473e8ddd12ba36ac62281d70bba23bc33783332931075e89085b103b2076c705888f0af62fa40cd903082a7086c18a806b053e0d0c5ab877516fa2e342538aef14e209449648dbf12aa2dac0a9922f095a282c3d388df03ae3fa448f87db041633bc71e4271971a2f1c1a887750d2e09c440f8e8d904e20a43da8e8d1e25207e40f8ac1a09a02943bf943d00e2478460e814f109e282c776829726fa06a45608792903f41345a083510eea2df40d98bb1094e2ee436d8aef156629c414f831524120fb45b5881f1af2287473a8e7d1b5648aa40fd04d0cc230746148a0b1fd24df440f882102aa1b5c0d4903a84e30d4434b85a304e2209c41488311e2509c613883508b471ed42d15209851e36249048a0aa81b1dfc038940d286e282a470c4a70db6128c10088d71f722664475832b116a134447085730a454b263308dcf19664b245b554d787e6086c19b836093eb1ea44fa54779a222e5aa1cc08d0a753a36a1e86d7039e05dc746862ea81b1dd4108833926fa052432c85c7281940c642285b3224207640ed8e0b111e1fa41d3839f11ba059c818537d8dee51ec9be8010a47f07ec91f534580321bd49a254378b9e54f2a06c62f01da49429bec7f128e54d664578c8ea5930de44578c8f22520da496480f49bf317040378675191236fc6fc93bf25cd4826107828d0589255610d831500d601bc1bc88af2656479c894948106d2255407a415384360c542e78659271a02ec0a9800f24120a243c9936504d210ec1784045808a1422964c1cb0da248249e25129870a44a295dcb5119662d928f3c8af0396) (ReplayFast.packedGroup 6 0x38e494589e30f421e7cac34be397c653fc5c2556989ae2c1c082843ca9ff2e4c2d68b4f15be07945d78aa314c2054c3ee94910eee2dd40fe9493085a0cb47118a2aa2af1f745a78adf154629845b184bb07964a9c71e94bd1d561e943d18a2b145219bc6ee895f11ae1ccc8ab839ea5372d545cc93bb274e2c346c794ff13692f8e0a994910eee1b6c0f292bb03422e645578aeb17164eec5bd93a7094e4084a7f832d136a278c514896d26ea38e494d87a70b361fa45f154ed80da01bc29786772a4e36daa5fcb1b1a9e2d72a48c15303ca4f6e313877ca7975244448536d9bc255a2994c00f26514aee9b68b54a3ab4f2c5d641e582a6187c0f250f38c562c227e5cb3b15c62a9c5328b5116ca3d14a5f94c883cb054c3b281e517561dc45bb8b87094e1dcc5918b511152184c216862b1ee533866dd8ce125753dce5a8832d172a2c24082918123a907960a9861f03ca2e3c0a9876517661b6c3b88b7f16b2563c3b982710c262e742d68f7313d650da7b9cb43285a0c9cacc41e582a6187c0f24dcd864e3f2a0f2c1530c261d940f28b4f0eca2e145c985ad0ee22dd426b8773164210b411b85230c562c1a291cd8f020a37344de41e5ab1e054c0f287710c261dcc2918b4b162a4e1c5a38b45089218ac57d452382a61dccac787710c26079436d852316de2dc479f85ad1ee6254a291c6db0a462c7456b8a9b17022d7c253832d18463a649ed84d112a61e9c4eb8ca1003a311425691a28a471b6c45484d72b125654315852315ee0cb487952ab922e243a291c4a709ae1b6c70e8c2315f9079636d81530ee2184c13887730c6207945248ac716962c545a4938715162d1c26b902125562cb429189e31b3d4aae1be932b247d079636d81530ee2184c138877313d6079458c8b6f1bf22cc44ea8a17128a0c9c1e882071c224aac1a741e591521dcc943862b2b1a1b6c3b984d72322129c2d690212b3623ac0f289a7196a2c4a8c8cb1b27ba4e7ca768b0083cb16b425386db2322263c4c689d718e63dc46248d191a0636ac3818dbb150e2b0c71c954b1afa19bc43b888f03c9566e57c8af7064e081caccc8eb13aa31124f5c6db11520df4995862b13d62bfc58c8b6f16e204142d6832d046e420c95a49eb93d6563658e8b811606560e2538e1c93d71b6c26b9583139e16b4ac88d9f13d630844ad8a2d2b1a3ceaac1c6db247e560c58d523f894e33b419188eb13aa269c622923f0bc133b6253836306c2032c0fd8cecab2f07ac01e55958b5a56224e7c9cf16393876021842d1c39564e1e38ddaab0f31ccac38dbaab17562c5cb53af894e4ebaac7c1530ee61d943b886130c3e563aac8c42d1691561eac385e0ab1f2e5c5da958ba746562aac6cb4927ba0cb41bb85f511d1562e5c48b7916a616b426b9583164950de5ac8b7f165650dc5b6558996ba2dbca1b8b1aa4570ae415f84708f971f2c915558782e6272aac2c5a52655560e1969581a04a367aabfc21d058955f66ee8732a0e7042406a9072aaf725841d05579909e19246078a98998b0cb41e5922f083233127f0cfe1173555de3e682170e4155d61108720aae72d5458a8dbd168955c65ae8b2f1bda2bf2ab7c5890a7555b65db956b96d23a645935569976a2d9c74c8b24aacf2f94ab2cb9718322c2aaafd0610cb2557615f88bf82f601c2164c44d089e0b240c788beaaab1334087554d96721b6c59d553d883249d2a97c58d0b1212540465345a1e21e1c33d9344aa4f50f49688656a68b052432d50a98a6e36fc8549344aa3308747eb53e58dd24f92468c37911a1543e29a8a7caa0b14d454c5423a84621e443e927d0f3a0f2c5b45103801e004488189d2aa030de41088368a83f0de4a0f54ffa7763dca607c52f181d53ce189846aa97701b42b28db6a8f72e3c5ce8d831685517e74c8bb8a86f135c611ce991846367aa19cb6516a20f2c964540d8aae197a9f2c793237a1c829cecf1328f5415e1e58ca112be48bc1cf879b20ad4dbe5718a0b159d4d6e08590e6a653004400989d2a5c32dd45d58b850e9a2e4a6fccb6f16e22cc42d68df8a5930cb41d052ab8bb61c1a843c1d10dad3f26a13887a9b8319e455e40c58dea14dc062478f909e055c3c78d88944b1bdc3c9879103ee28925f7c79310a20f0a540c06b2a011de642683628d3721340768dc0821f1734540403b821e00ea0c8c191037d1a161f88fc8895719fc2e08889110a0fdc87285630ab206cea35914c82a7054c0d98bb082a7054c5df42698db609a217dcbe10d0a2ff44444269988612ac38141539772054c5e1826916824b8484381b30ef20bec308861d17362f840b0879b161e2bbc5598a7110ea18c45c6869b203e2daa34dc0db0db616b45f784a90fba1a6c4da89e313f2040c66c880f05960bfc46b90431d011a6e06d8c7319a2360c34d89ca85f7421c33c8bb902a62f0c13481b30ef2029417d888b203e0f1498482d116d53e361478d888d071a0c984888699bf0b940f9824e88ff3dc47c642d18fba1b6c5a08ab314e22d5c20f83271c7a28ac51489491bba23bc4af8cd919be11fc9fd839f016a077c16888c1127a41046fe522b8d062212791c2bf057609ca3bdcbe11115145e20f83c7064e54ea134d0870366054c3bd8bb917861b6c3ee92e104d245545df837908024b24200888b0f3607ec108870513aa))) (q (q (ReplayFast.packedGroup 6 0x2c0c2d682c9a04a4ae200fc62b0c26189c3188dab003e2eac5b18d57160e2dd420c85ad020a0cb426b843c803f18c406186270c2618ac6d5801f16ca2c245ca8b770796106419685ad1832129c4a98de119c231cc650895f137625d433785e12866414c1cf86df019e0b2200fc8a90c56184c31386db003e21cc425884d0822196433086c9065a3d6c5af8b5b0b5a4a227adccb3297a288c3ed88cf107a0bcc7ad401f8db622a431586130c4e4a1c00f8b2f15f22cd46fcc5ad2649007ea1386db003e53fc06d834b129625144a48c211bf24ae456b8a9b16be10b415454ff95fa29fc55d8aff160610b41548ddd257136ae5c38a5515a62e145ae8b011b2e2dbc5c086db07960cb460c895313ae32844af8dab1966251e82989470741524e0fd8c44a8e30cb48418e989eeb3dd45c2540791de0aa26d1c2a91bc2368a9fcc0db2123424415453dba7c23ae2992c32d1376254c71b53238b5a41e498fcf711451104696b836306ca1044aae52b98b5a1b6c4748c1b094e38e49ba87030fb64ae296bc0bb02f203d260fc323108a307c1b1529b8db64a262538fa6a2c32d245c28b810db656228aac5650aba20fa866c3d11bb53c8e1ff81870ef10e3e59d8b3316722cd49448b308187054c061838f113e19e46d887cb110a1edc656857d82f60604743865b0afa1b5a746d0170f9643921c7c15301863c8c44f86791b62221474682c31a8e3a8420587d302f6060432d86d70a6a0e3c2d44d479b6219e46a38c811192157c2328db69f4f3e9c2ee4f91894e366a791c0c302a6394644f86791b62221487285590abe1194a5d4e4187021ae44508cf722aa4b5c5ff812f208907965f186b911420df46a3840119ee4c7c5ff9323058241140f2836097c722749b88bff262d030eac780c2841f0c044b341e5817a03d2061c20f170e030c59d81e5041e2d440a98be3175637363b6820297c7083c5dd8b5103ca2edc5718aa714ca054c3ce924f143a39d473e82030eee2ddc30984a71fe22e5438182090b5a490c05385e10cde035403340c3841e2ed40f2820f17762e1c5a88bb702a60cb42168be3025a3e440618b951c8216b40b0862b03fa2c2460c895312b237846398ca1122e28ac05390b3020643747d84be3841e054c5f1861317292f8e1078b871756054c0f28b5117764f6c3bb8b77094e2edc3ce832d0b5a490c4b686610db236fc0a9820f10ca0e04992862b002a0ce41088e9e946728cc8eb420fa9fe054c30f8153041e1db45f181e527f22f8c0a9820f0eda1dac0f2862b1b9a3c8c1018b470fba3942791d28729a62cb26e6cb3f16aa2e645c58b2716f637345864ccd84020b22107d58f041d325e0828d94841f054c64b8777041e333268acf5503423dd45bd93a71a2933365f181e502a618c47919599250e388c8668ccc9c474aec0d08b8516ea2e4ca4385ad085a2b7c5518a61292628ac0fe8e22a2af129c4b650cd97322e2c5d78b7b0db6129c94d937503a6164c5544f2390b2171c32c865709e2501a666cccd03422e145ba8b930b5a135c71a81fd0d46455a666d2bb173229b45758b8b27762ebc5bd8b69167e1b6c253841f064e3dc44b68ccd26ea28a43d4854b0cde43348b0420f97c607940a986310cc2083c9e992871e461ddc3099599274621e49418a17277631ac9f681a129253c8e5f181e527cd192653a8af3178a2ecc5bf8b9d29724a2a107c66117c607940a98631192e1ddc3099471070e325ca1e863103ca2f8c33081530eee184ca388313115a083c32486f70c561b34025847508e63c8ca81c2eb049d51c6a3894870db652e40d091fd199952e63ee8bc4a91b1b6c0d0929aa90f1f745d75471ab3a4aec6b494b8944b0244a43464982a61ddc0f28865287a0c4c45688550c561b34025847508e60b0c79193c9144a093a107d43d0cc218c442785ab10a6173c2e695790c9253343ed820f28e252343cd82bd058620049de95032b36567653a8af3178a2ecc5c78b7f25162e72acdd28729724a0c50b86db18d6524aa81c8ad08d928960fb81ef144a07d43cb85892a0609caaccca7515e62f145d98b8f16fe2e743ee928a999b4aeca5c8a1d142e39d46358d7f064e23bc66693ba9aff35fc59c547ba8f62c42acac5650fb14f9618482f0992f07945f18c969e6f1bb479b4e41825a43c49f28e4097c72f8cac7c61f02a5561e26b85ad297f08dc2914be3a9fe2f8a9a1d32b1fd211ba5f1d34302a62f8c3b6876b16f22d4c5928b89172e10b411b85ad09ae18ac2918b0aa687054c5f1876d0ed604b40f280c3297e2e3c5ce8b7f165616b426b823728c2148c1dbc62b1621030e37488590b8e4d0ca0988550c364d9c06183b6a97f07945f181530ed61db49f2812d1c8243c431595870fba1eeca1e879b297e2d1c9538ead16b6164c0e88aa8a97f1f74315876d297e39465a59387162a2bec26b82371b1e394439954bf8fba1db4953842d065a3ab45ee809f0b2616545158aa903a22d7ca5f8a4d151e16b4711558d86fa499e19c9266ab0f2d545cc93bb164e4e9c5868237085a148a9f2c86502a540a608b80c89c831ba439090290442086496f853527ca4f04720808aa7cb20049f254ff8c26054a5f1c1530c262f8aa48c2b905760d9a5f1cbe3171e2e745d981e5178a2bcc53a81530c621f749458b7f0eee5242945c5ad094e) (ReplayFast.packedGroup 6 0x2684336859910293ff6061801f14ee42049b686e9215210b47fe8bb716460cb492a897312e2415c6358e4a9ffb10b4374832d1ffa173c2e693f3085a0f2c71e92a7145628c43cd8de1119e1c74ab5844d043243ea7fec42d1ffa4fce3ed87dd20ae254cab54ffd87963ff2854c3810c4e42a29b6cb8927324a7e9f68e3d254e28ac3cd832d11de4db436c9032a103030c45486272b1618ac0258c9727e60bce0258c97085a0bcc670cb6516ba2d7c57e8b5b2b0e2c5a179c04b05e6325e10f838123f609f413c830f049d0bce9b6841f079625d450e8a2b089a48bc44982f30f36420253bcc97003e4a1c6708a7714922b1c5a88a8b270e2d145968425296929de318942714ee2d945b48b5d149a2b2c5af8b2f12c616b42168bdd1ad628ac514866f0cda32844af8d35a2ca55a49274a77a84e1ba40618d3514ee29645cc8ad715362cd43ee8419254e0aa43cd89490e3a365e0fd8dfc9a6b29945538ae3170e2cec95c90f294ef509c3749287018618c46cb85ad1a6a2cfc5228a8715861f7453b8e3d254e52f45898a2b0f361e8c3d286610cde23bc38e8dbf11ae1b843718213253e281269ac6311b2e16b4a1386e9250e030c69a95989ffb38f4a5e8a290cc2257c7fe5599883e18ac51e8a7f157652d61548de111de00a48eb4d97a84e29545698a971666365c5c587dd1ad60aa4953855112921e94a5a4ce196ce2e5c3158ce0a9871b5ca61865a992f325c00f50758dd21ebc38d871d280241d264bc0c30c4e325c9438b811696296456b8a9b16be2cd4a13841927f218ac5814c97a50e5664acd862b192d567642588490cb2197ca1e94010f8a1c6a95cc41f2571566e42588490f5e5624a76871b0e3a130c53d8becab334a1c45488730c560e34ac48c9799c22d145ae8afd16b62cbca138c9699c34a1c6708b492b1f2cb46068afa99c3509c6708b0b1b4a254c6688d771679338652a8ad3152e2ccc6cb8b01020a3382854c6e92151562e37487af0e361c74a00822104324b7aac4c6e90f5e1c6c38e9401043a084c96f548da8021c6a69ac0db218a34d492b5487843230f2854c21f25da40cc61e88530f7642a295dd4011ee752548de87969c470e2c4394da39aee2c2a00fc613003e2ecc5c78bbb16b2030c3188b9d1c4622b43138b7f1b461922711c01f171e2e742d68bbb17661b6c5ac80c31c463df47fa4e23973a2ecc5dd88a90c4e2dfc6d1c32d059316b436d82c8803f184c00f4ce1865a368a00fc01f19c22eac3138baf169e0cb47114ce1803e4aeca468b87003e33843138b77094e2edc5ca85ad0c562ed47b98661179d3dce2168b95170e22b40618b091ee62c8c8b88b3b1936212c42694ed0cb24b5ca0f5171865a0f448624ce199c245c45c985ad17562d3c5b183cb003e2ebc56f8a610c62521c25d8893254e52f45158a290f461e94337895f2ad3230c46f890d127a54fe6f0832d1d7223bc1cf8c41212608f495a5171803e45c495dd2bb16a145c6670801f0c4e52345328aa715c62edc5b28b9516ee1e742d684a7248648bc337866d143a39d473e8ff10e06178442186dd0dbe48bc50b895d07961064662839f015a45c2a46c627003e18aca4654ff879621ec50e8de11b494ae61e5832727f136961968da4a0fb06849dd4ce1803e1cae7ba8b86803f030c454801f0e563384313837d070e0e24309928720fa2d3c5c98b39160e2dd408283d11b2941f69438e8520fa4e1c5968b1515f643368cd8b46a0fb1b6c83e8b71166a433458e507d8db616b447589bb087a27544a2898d136a278ca49950d19d24dbc86a8c5d2572414458c907d16613a165ca8b3b16462c2473c8b7699c3184c00f872b19c22d3c9c3862b168a2d2c5a88afb1d0a3f2e3138b469d0b129c26b84491b1e2c544da838118e632d45964ce1803e1cac6708bab16ca2e5420c832d0b5a3a1460c8b0907060e2c7e54e858796254c6f08ca113761b64742953f10f5338600f872b19c22d8c20c832d29fd55766f082a8a9ff2e4c2d694bf8c4e18acab48b74a04b20fc41e87b51005338600f872b1152030c313862b19c252fc52c8ad715362d7c1e5832d083240949fc8381166952fe45486270c563384216832d292716b436d92168e572e1c5c2872b0c4e0df41c38389250e2dbc8c88dab8c262e02395cb490c4e184c31586311b55007e45480c30c4e184c315804b003e2d445a48b4f15f62d2c9c38b470db6135c3958b4516a23d6c58a8105046e43aa395c627168e184c5a5862b15f6012c26b86db020a363c22490eb136a2c5411689d7292609e200fc72b003d50ce6ed8b1ca513036c1e883270b5a23ac4d38a17128a32d49278701069d321618c827b04fa07ac979822908ea0b04472472b818622a4309862b0c4e012c7ad872b16462e1c5d58b77085a129c7b9472b818622a4315862700963d6c3958b851aae2c1c5ba8b210b5a10b44f5c4d7297d1cae06188a90c56189c0258f5b0c26562c6428ce1204a1cac9438c5513d6212ca7650259aaa560c58e4f5b863209ec13e81eb049e0bb4175883d0da611ca395c6db0b5a211c48789bb12b6245c514842d020a2f741bb872b0bf93386196843c990b012c52a8ad316022dbc5c09591065a135c0828ce106ee08b464293dc99c31b6c4a989571bc226ec6108a2b0b6e16e48218cdb1d622f5221ec6db15fe)) (q (ReplayFast.packedGroup 6 0x7c09d8bb1142a007c09d8bb116ae0c9c5cd8b8d0b5a2ee45e383d111d6211c4778a17128a25945df86e910f61e6c0ee42a381b632d4936834e83bb28ac5ab83d1064e2acc5778a71068618c443d943f0946462ca9d866d1f06414421882ad054624240ee413b85a2007c5ab80c30276229c134cd471a8904ee1938b9b171a16b45dc8ab315de29c45e383d111d6211c47489bb13aa285c4ad8965184226d428b8bc30f3a5434a22887f0cde2fd41348c5d20a204241bb823d1a0e04ec5e84517971a2e6c2d688eb128a22bc1648d2916f90b4600f8bb901860d0c28b867905a21b6c5d88bbf1b421f848308dbf1d424f1caaf821328490b4628b801f16d62d5c5cd8b8d0b5a2ee41688bb11b422f0c7b887dd145238f2168c517003e2d5c5b58b9b171a2ee40618d7b17862d5c1e3834305a135ee1e383270b5a228c16488eb16fa2514694cd7721a1145e00f8517178e2dac00f8bb9177e1b6c5ab8b9b171a16b45598aef14e218c4a3a8bc31a5203743378d7b095934a637186e11a521e943ee92a69a530f1c193949f0cda44dc4a2841f1a51527e1e383270b5a35e450e8a171cfa34744ae8c071176242c49c89c91882050c0cd85faa8eb007c5d8801f16ae030c5c68aef14e22acc95c8b0f0686513e3148ffca26f235c89b88b48a2f007c5b5801f171a2d5c5e38327173616b44758a1711de0f1c43d879b289e2f6c5df8bb10dd2145aa27c01f16ae0f1c5c68b9b0b5a0c9c4758a1710f632cc2a884ad11de28ac5dc944f078e16b419388eb142e21ec6598551095a25145778a711c8a0ab46fe544f95662bbc53887a917ea38f483c87e90d46136c5e8447f8fba11faa22c7a10412310a9fcc42d2a7d47c62d791f0a7e30f6c9fc51f5a16647d21d4c7b7075145661929158a7c70cfc9f84bf9867a2fe29e6c6f527994cb62d7932ca6e320149f14d6191464dc47519316942b229c50a8d6119014dfe1b8810b02124dfa8f8c02123e1286e8ed8a1a990b22bc642518f82ae463a014c0350051260601b89809d7b476c75e521390865452418c06b10614086350921289b7136c8104305813a0c129f8c85127e1488e21b9222a60f0cdca274643867a190a887c013221d4bc614b9306a52f1e2c94b510380de4bc25fcc29717f140de19b903680f30d0c03c42398dc608e26e8c01322051b1e3638dd0a68b1aac9a253a1886e4e829c8c06f272150260da9408a79b213ca225337867a4f32975c01925d5495e193925683af0c4c0eb51bb864e51d2287c50f1b7d314e42d8c5288c311848dd4a6b914e29aa7a4c6f71e914b4e3769576a59b213ca4f46058b161812902c339266d470e04992d298c717b490243af8dce318a183c3af296506960d28306a0170cdc9664dc18912470a2dec2c30b79352e04d809d08a91f863db900a84731f8411c872e80cb1f84032872e803f007c6a594a51b8152d664f8d76a94b357444f86791ca236c44428ea117c205ec0c0865b0dae189ca13c5350b514aee37487b70e364aec38e4dc1803e227c6e04fc1883e38f47e093eaa7e7213c2e68c3ca6db2e045ae8da5160142a62ac87d29b83007c2bec6791ca236c444282c31a8e3a842be840a9a97007c6a5889d1b81352e00f8d4b17c6227433c8db1110a3a84667818102f61b5c2cf8e869deb227480b87c11dea22143758bff057e0aec7478513107d3bd63e587c11a6529de77a8b80803f184c00f446788ce09f21e6ca3d043e09f413c830d049d007e00f80c314ee0f341be88ad0c56326c424884b109a189c854932b0cee195ca0091fb8ab21c6a854c36106c6088496b94f49c432d245c38b81160256445b78b1b27ba041426b92b50a46255c42094a49b4f16e46d34a3d843247ea1e7c5610e350f3653b801f0c624a1c3158a3d16b229d45798b8f173a2d0c588810528c2412c8ac8953079a0f3c6398d831a6b522c2a689ca947b18ac9438d35147a2e545c08b4b17322cd458183d101b60d2c4a28c6b1f7d28f669a862b250e18c48e98a3d14922b1c5a88a8b165a2d5457d8fcb016f04143ee85ad1c6a135c6ca8c950d46363c1f083e30dc21b8c4da89bd016e31cc05388d6947b18ac8e985ad147a2cec57c901b17ba189c5158b311a3a388251ec62b23a64a1c31883d121520f442d6842d22b22c2455d8a3d156d474e5c38b331716564458087dd1cce378c44950a9a1522c3269ac0c30c5622b494390fb1a6a2e045a58b35160610b41e880db069625145f2895d23a6341c65481350c4e567287dc6271ff934d669a8b52a15310b48ac4d3597124a1c59e83d10c5610b48ac8b0a956f1f7421688931452257c6508a2b07a235ac337866d1a6929de00f80c314ee2d645dd8b8f173a2db42d68ab7215252e471e8a2b1bc20ede6d283b6a1532db45ce8bbb0c4e18ac5bf804b1622325c840c44916552ade53b8b9d21022db45ac8b43078e0c9c5c785ad17762adc20c90731fea01e45158a31129223bc4678e0f22ea22ca840ca77003e030c3138bc11ffb562483a4a77803e29dc84080c31ffa2d445a28b550fba10944498a2b1bc237745a990a9162a389611b8e251bd53ff6061801f14ee42047fe8b6516d22d745268acb151e2d7c4b185ad065a2f745158a2d1bc237744778e430db21b843718b6721522c5c11b92b50e66042c08484d709b6439c45b920f05ee) (ReplayFast.packedGroup 6 0x28ac6f08d4521f62d7c5ce92951d321e6c5cb8b1d0dd2393e3b690329a8b18ac9b64d3d91521d9431586272b160bcc0258c971a89251e28b801f0d2e251c5c38b9516ca16b469e8bbb0cf2227c8f593a31c4534f65c38bab003e2e542d686ab0d5249dc5718a65154e1a5c94992950cc219b4337879b0f3a1ea446b8bb7176a4df4062808b0152446c7a249478a2e007c34b89471a7a2f8c33c889f23d64e8c9f68b970b5a10b47be889a9a7b007c35486ab0d2e34f45af8b9d17264d0494a90791eaa1e6c51588a9172e37843f881dd1d322c7269ec01f128e1a5c31885ad1a7a210c36d8b6317662b7c53083cb25264a5420f90790cda19bc5158a291942257c82988d7120e24d49fc4d3d928e007c34b90fa928f007c34b8b5d17022e1420f894717c6227c5c59121214e393c51584d71bc23b4c5b74947803e1aac354896516ba1a5c5c78b891eea4a5445487f10f36077469e91608a2f007c35486ab0d2e29145618b3b16662cbc82482c7083e443442186db0dc6553459e89470a2e2d0c59f901b07964a4c94a88970f4a19b43378a2911ae257c49a909ca21b007c59a8697166643ee2d68e228993087c3b7871f147a4bb425984c8a1a3087c51e907784fa09e416f824e9ffb1ba483b4f4596a23df4a474e418eca22ac1be8c55106a21343e193430fa107966a48d5d1c82079277dc3811df5373e0308b06983f31cc65089bb1b9e307a711cf7d1e75351e196910c9a8b50dc5ce434f83be4ad21a0c8af06221ebc3f888368187030c34b8343069e0d045a58b5116921b6c5a78b53190a34a65aa87dd112228ac68e874d1f9532163b290fa928f19e444f87b71109145e694913686831aa435586970682351428b8bbb07a22e545c386971c45145e6a288430db20d0c36d85170c4e251c64f8d47173a52e45bf874d1a3a28ac6424d4787a2080c3b6862b28da351c3ee88911452328443d879b291a510264fc6db108243445c94947868618ac4a387651ffa351a4a3cbb317262dd458383d10e9a26d46688d768683210c34b89470cf2227c6d88885078a0d0464f8b87293a28ac4a48d7721e5327e42086db1e8a189c3158c9f25121edc8c58bbca5131b6c42090d1975e38d45ba434186822af49d14f4597121edc5c2494790861aa435586970c62251c8688a6515c649dc5b28bbb058e3d149499295112a19b43378a291942257c829953723a7237c49e9092a1a318c434b894710821b6435483430db6189c89b949d04064344515876d1a3a474c5ce926d8e9a2dfa8e9d49d145232841a18fc90f361c6ca009441177a2e5c8c5ce3516f144de86887651ffa51445cb907d16f1434625d8b9316ea41f644a8ef598b21d326fdc029226134a63d78d3c869f030c34b834f170e2e545a885ad1ee228a46fd8ef51a522eea77acb87172a2d441e88e238c561ff45844dfba0f22d921a7c0c30d2e0d3c5a48b4b0686189c5a384d7250e4cca23fcf5914550d3e0618697064e0d3c23f8d5d1bf511fe44f867911120f147118ef520fa18ac23f8c9f864e2d7c5cc8b030fba35dc64f8896a0fb3bd4193907d0b5a4eec5af87dd112e28ac31689491aee2c0a83ec327137628a4316842d28da1f7444d4ef596ba2e045c5841f0fba226c5158de11bba3b4c6888b6e9da718b49b64e23913e19e444283270f6237ee5c48627172e16b4487891718bb1d345bc434f864e030c35486ab0d2e0d0c1a7851718ba2e742d6890f122e36863a6862716fd3216a30889a98bb0d0c35586a90d2e0d3c28b8c5d1b423214101876d0eee11fc5c94da1915a1a5c3158203070e1b04313804b08fe4d04186847319a609ea23fc3270b5a374c23f93a6990b0c9c83e88eb1376285c5148e110946493c1b5866d0f3a2abc5368aeb2ab131761e88343069e145c193862b18ba36842d6890f122e1d3464287650ee22dd2642c627190936861938b03296a3cea642c5ad121e374c48b84d725c243ec5bc4c5d87a20c9c62e87730ee2321458e8ddb16e1321619385ad1ba64a2426b8afe98bb1be41e88327068631743138b7100961b54a194c5d915a0c9c2d682c911d626ec50b8a291c22128c1b5866d0c4e2b3c5288a932ab1145e4b28b810a2e18ac8e945178a2e2e143b290fb1711145e28b862b0df2012c71087730dab0e1c642451786221dc476387f117110d3e1938631128e145c56b8a5915362d7c5ce9293083e0f1c336866f20f228ac514894911de32844af85b30b62175c829839f069e236c0ed88ba8a2f16b419383430a2e243c47589bb122e285c514874d1f921b543cd8da118ba34f645487710b4e34f26d0d07916b535ee6bb8b0683bb0c3c0ee4947864e2d745698a55171e0f1c949841f252a41e42a88a291942257c4a34d4797820f446fd4d459a9235749d14d299aba2ed24b2c00f0026259262ed31f29392ade00780130022281a535c38b1da525960088a108a2f2db49918b9c86831d9477a42d1913a1dcc71142a3802e00641a041dd8ee620da09dc5b709b2374a061c01f01862ee4168813b03ba2f0c5ab86310db62ec45358bc717362e342d68aef14e22ada0eec6d90db62ec45df87af16ae18c45358bc707a20c9c0ee8949085a54ea0eec6d90db62ec45df87af16ae18c45358bc707a20c9c5cd8b8d06860774151944f161d07764d38e7d12ba28740ee413b85a2)))) (q (q (q (ReplayFast.packedGroup 6 0x4f4c9ea8878ab174e2c14785bd078155e638f82c10e35338634181550c62338439586492af2332c9d193ed27aa4e5443c83c50cc2307485186592a8a14ac2d5885300da02241de83c103da105ca638893145639d447783251afd55e66708091011e20043418f452b3218acac595790cee19eca1e906f051e53346c4918f232e03e2ac5cf4502aa30749e186592812321442992f10781546643e8a1d1cea35fca08c325211119263248bba99c31a0c0aa80910c565464acd84170352504467093ed112628a46508bc12b164f0caa291fb0aa62aa2a08c15501221db48fd8677287a08749f99410ab3705549bc8115036e1b3485186592a8a500429588530ab202241e181ed23e55466341862b0122023c400815522c23d142619519049a566420b90810112173c19f8d0ea1033384374833d052e41bc8868793078207e42d5879b078a07ec840887b143a285c4a48c6b112637f480d5081973a2eec5bf9081162156667a2815526f23bb404455199e8a1ba43b68c3d2a32084ca1e8c1d01113d1604780911e89562e33086770cf650f46bc887d12f203d459e83c5066e08841b354118cbe504429d86eb0e3d47ee0aa90a30cb25514a00884f23f51a0e44f86791b621a0c1f883fb2612157c46486d72146562631581d4ab0f259496e8ab70226476493b958326514ac659d8b4325622ce2abbc06d00d61f62ab6c2ed0f3155ae5bc84a7171104c619f8157001e03247328185026155a65348aab15ce2fdaaafca6115462b7c5fb5559a5e60eeaaa0cb43064a2d0c6f68b109dab0e1c4558ed4aa7f10dc14a83be999b383c8ba93eb199a0e7aa9dcb5916da3a6459550139776404c5d95515866e531c0a78e6486b70d6c73252638dda498a732ce65078153d641f883505c60c6a1f3cb8f17662dfc25383e6a0df0cf483754b3845241daa52c0db0251527e5808b8f18de2ccaa4ec32527e1523eab68b54a8eb0dc48259478a8db1db41c090d0863f3f6c18f5451864a3792942c65f250a1962a27c21d0e4550fe02180db1e1950de0c280f89133538444c5433857e08aaa12ce012a49501e1618414985f0b0c61753f98ac6132a17dc2fb0d05380e3748e0326fa19729ddc84b10e537966f28892a113422443e53a792d60eea9cec6db19d94dee29a93e90cb945869bd9160a6fb053c87851618dd21ee4297916127d251029bdc7b90bed3fb673e88ef0bba0cc41978fec91334fb444c4f4b866e1bdc14b934326f61fbc008815507823d2c8cb531f82ae213c3c7931f0cbd346e2d68d1aa6871fc414a937aa64725ac11282bf1b114c7e2979196985f1f64aca8c2e9d7f1f0c75f529f80da4a7a970c71d0e3e158ca6d929f80d61f52944c6e9066e0864818521b80d6088461f51d3866e465c8ff83630442474696b9306a2430e0c89051618dd21ee429794952882380c8e885250cbe055ca6c51378eda0e049765121866e465c8ff8363044203b4038510d8dd20cdc10c82972a121eec87dc7b91cad0a7637487b7053a429e39080a50e390a6e81d829aa13b108417c8452a08f210c8984fcb89b255027cfc7651ff937ee1928dfb1da53df63e593089eeb486c6224f59864a10949bf4f55806e00cc01a90ea8d071a0c4424f458a6e103a794c6db1da70c9421294069c831bd47944d3d9af23d6450e4d298a6a411c9ce4c858a6e0a5c0444947803e1aac354837d115a1d94313958b0d821af44a3831108e60bbc41e4947900611047204517803e1aac35481e506fa22b434b8517221e251c5c38b9517562eec5db85ad0f3a523c5158a291a3a32846e2887b16120f140e9847505c211ba4a3c1e5128e2f8e7aa8b92928f3dd42d68627193e388a28bc01f0d561aa41be88ad0a2e49dc3638bb48a2f007c28b801f0d520df445686ab128e4d045cb86c786221fc43638475265609c44714947803e189c34b894694cf4cac23a4947a1f61b6c5ba8f9f0e99145e3138b8516de2e0434b84d70db629545698f3b1c4639a451585b71a3a37745338cda876f007c34b8b3b166a2ccc1db8517203622445158d1d0e9a189c5984517990a2cf21dbc01f0d2e55345998b350b5a18ac6a38af8818b007c0628b51165a2d245a283b70d2e34a45a543b7876e1d94313958b16a50ede00f8b4916a22d2c34b8b4f076e2f8c33c889f110a2d543cd87dd251a3f2a1dbcb51169e1b6c5638a4916962a2c5ac8627168e1d3460889b51a3a19b47348ca1145644ac179d5611129031600f86a90d2e145c4a38d3d076e2d945dd841f25264a5444a86610f3628c446782f3176e2ed437480c5288214bc846821f1a8b495459142f385e634f644f8e8c876f34f4179801f0d2e5274514895f194228ac6f088430d521aac2168d45076e2b5c52c8b5f173a4d04659922f079612b482982c70cda474c1cf43b78d2e52745158d1d1bc22104354874d1da642747a283b716d93d162168697293a28a44af8ca1145634746f0884320a63df47a2509d8ed61db479f4f458dc61b845268a8f15962da47a28109116a22ec8fa866d0cde236a7a2c8411e893df64af8ca11086210436c8697196648bc1e590570cc21e6c1d08801018a510438e81350c9e14bc110821900e2022c073833b019203ec7a2c6010e524ad2769cb7916ce2f043b5929e85e722a43b2862b0c4e562c1798bc09a7b34f400f8697293a) (ReplayFast.packedGroup 6 0x327c5b28bab17b62eda0ecca2b1a3a076217dc89f05f500a609686970052219ca9241d9971231745da416f97825494a2c845b145628c42a88b3d10ee25246f088cf064a2d9c212912323ae37f40ec844f27063184731820d02de2472014c029109a212c4248321025a1aac34b91611c065004329959f087e4f24732879b078a54945158a291a3a328443d8b9d171e49b45dd4029864204b435586970c5600a45c494fd145634745de8b970b5a462ca55445ba9fa28a4650951a805345840148337221a554468793c1087d0c8644f8f7d111100a61908d0f20de380c19f853700510c862e685cf0ca2193c0148c3b228e3bb2096c6310d0604b4456832108b61cac9e993a30c924fb45f185ad0efa198433b930d10f24a0c50b832318d6548c20b9331077625ac5d6862b1cf63454742477d8c621a0c22d872b0c920c8409683970efa212c32c862b25ae1f541f5837d0ef11df6318868308b61cac3248321025a22b41cb862b1eaa1df464d87d49eab04b422d862b0c621a0c395864906420e5c1c387d5066e39ec1f5821b06c608448e847d597c616b49d193d30faa2eac59d8b77064a455a3eacbe3138216b49f693a327a6345459e8f5516ea298456f8baf064a02da22dc321025a1a0c318845b23a619dc31587d5072e420294bc3870eda0c4c10e862b23ab012c13e51d39096212432c8657029e500443287fbaaf21c6c2ac807088b70c840968683072e18c422d86770c5642043eac37d24ce474a22dc12d06421a0c1cb8631183a116c21c84370c561f549d4958d21011f5660e92630cae51a4504445b983a04b44568ca906421fec34187d524c653e422d47d5983a18ac08a8ed7072e18c442993a90faa4b5c840837d240942065e08c03976a14c659e8b89177a0c945cb8a6915562b9c5bc80b71615116e60e926310aa196432b940504960cdc0aa814f0772116c038943927ca51a222dc06f0ab2300a190c12d0d060c8422d86310e5619243308677287a4c347c69081087210dc88791d5109e1bdc29851d5882e4e2ca82879b0fb6541a840d43d1f1a3b94a24853088b718c434183210e56192409688ad183a36fca66833d0dee420420b8439086e443c29a94d90cb630ec3cd83ab0fb6160c36b81d308b64b5c4e0836317c6048c5988b39251a2cea5f1cbe31729420660e8dbf299a18c43958649271e3b943cd83c507d618ac4e080691cea25246bf8ce1864a35da4e0cb09161a06845834321825a22b43749161042e36fc26183210a6a16a436b89c103a22194abc80709383085c190853522c222b4654862b138216ac429860f082e10e421b9341156e49dc08989eb23b10c866df8c1d0dd253649be865a842f4584374867b287a43c4147938b28961934552412d8d0618c4670812d042e1cac324832123aa2ed2190c84d109621241908677287a0a3c8409147087e4e2cac592971531420642688492a9e44142de864d0f2d0c8660e8657271a4784298801117f247dc15f9508842f04b4426884b1092338434182170642005c0ab9379183a197c21f8677012614ea190c68319c204b4424884b109a085c50286570642420400c88490432219461e5081a8022f04a2c94e127aa548c3cd887714561c844a481fb1bfa2cf2190c683025a3384424884b109a085c50283211411281633086770cf650f4a2c878f8442536a190c84b10925014a3288652af1085e10b843f27921eeca724217a2c24de4aa79551042e00a4776814f21e23c6c8464029940a28445068a070036025401789f11426283c4b787dd09ae16b42128ed300523aa210bc5371b7e50f42de944a825b33843418631025a1cac324878f27a6085ca918a2b16f22eb425383208f1f18c439586490f1e213c42985cd0b9e533414b9081228e10fc3cc92f10caa3992840c5cf0b9a213c7768beb1dca19543ed83c529b21e6c43d8a1718d6224c10bd3b523fa109410b478f8c621cac324906f0a620cfc0ab9379183a215420b86610f1e4c7c1e295190196032407d887d143a39d46f08d8b1afd14c6a6686f50a6e36fc33b84cb1532043ca9784f4842f06845b1412d99c204b4a1e945b087e14c442793c1042e4f3a298c12d0cee4204670945b087e024c4bc86610d0614c2a2dc12d287a1984840868326f25124298d26314121bac42a833728b104b6341908119c23074298884f0b5604b420b93a9087e4f3c10c93ed1782224c5158de1176a29a45558ae716ce37ec59e53d5a7da5474449459d97b22cf2096c5310b9a13cc4298c1d21021fec670868314121f540a78655025a0eec145829100e200442ce945a825b173442783c5025a105478d940700de4232096c21927e604b48f9879b17824f5443d47d58cb640ec1e19401052207b400891f30a4e1f52298d08124c6501432c814f0cae30746708a090dd614c429594650b5255e4ac48aa8a1031ba4840867b287a43c44f6944b051e4e2c93185350c9a14dc5f7937901162002840c6e9183a36fc4e09081029e195487894d8a103270442991611b7e130c3748ce10d06196cacf84170232451c21f8295278207e4109862b210156860ca844eab3f1ba4776955120760f0cacdc78b180527066df8c1d0dd24e3432c91e124c6343c1dc87bb13813386341863102aa3384424884b109a196432f86610cee50f4882940110ca55e439586492b16)) (q (ReplayFast.packedGroup 6 0x23c18781dd070209ec13e81190482086c9bc808b087b50f4a3241dd8052085c187808f11521dcc315804b03ca47bc21e8417228e04640ee883d11c609dc2c982c1287a01c43eb814f23c254a42d586ba887b00a410b830f011e024c45487730c56012c0f291ef0c92053ca85843d1e26501c3ea92191b0a09dc160943c8fab20f4364864707760bc4191822d17124e8c5cb85ad1376254c8988373020a2bf221ec30f011e024c45487730c56012c0ee87f12432095413b832303f64e8c5cb8b890b5a23ac4a295412ae2109421e46498c921e3ca1e85bd184d1e3e32394f10cb1192618787731152077441f82e904aa1b2461483be8a63212c882865884ab023c04982e924320f0c1dd8277029e3c6a10bc02911521dcc31581e5042e0cdc74b83811096095421f93791d3e086c108943d28ca274c5098a11140e27c429886db0b5a33b212ac09102aa1964a1e86c9062a409210bc02911521dcc315804b23de085c21f82550b3e075433d943d062a27f415b82c1280e09dc92083ba842f00a43b988a90122055410b81a90c92200c3be86d7106a20f415e943c8efb169436495448c9300a410b841702aa22a43b9862b03ca47bc32487b51e2650f4a9388312a5216ac2c986ba8c9300a410b841702aa024445487730c56012c0f291ef0f1e212c42686592a4e198418a828f204a20dc1e085930fb60f1415f8277045a0c243248b5d166629dc73846498efa16b4a2886488f1f3d1401488a90ee618ac0f291ef10e61e3c18a826b04ce50f4a938c1d214650244278853190a07e23c7cf45098e1dfc20b8155115220dc41f85930d921964a0494a90b56214c1e086bb878a0c2435d8b8714aa2b4c54b8b5d170a3ca459946bb8d761df652c8ad715362d7c59a949d16051aee21e83250c932be45988b3b1672041426b8645894e426221ec43d14ca2a9c5718b6516764fc4584443d915252fca49843c86132e745c78b4322b22c4210bc155012222a43b9862b26f2566408a8803036e1b34369885f2a8a156441a41e5805222a43b281e50d521aac10b862b09160c24322914705c20b9c67288370f8a395a322c645029e4b5c3e8939100e2169469d8ce48c8b0cdc66183c3232e0b7467243098d561d94454838d10e61af41849147076f0b8441e432180323eaa184c84d109247bc184814f187e3c6c92d4309909a212c4249055078619ec148865d28023eaa10bc1e50d561aa4014876523de22a4315804b28da09541878ce5061219ec0a78217078a399419f80f70d82062a10bc02923de079434b862b009651b435586a904aa085c190879b27fe2f041db8b5d084a527c69043b7876e2cd49ab8b02876f0edc57e87fd165d0ede8d88b0a86430c3c45487650d7a20fa10bc7af0dd244ca0f2c0290eca22a40f282170126167c21f9379064218ac0ea86770cf650f43e8878f13fa0e3415882bb282e21ca190c59f0eca22a431581d50cf650f43e8831513f9075636b950b03aa19640c089b6842f00a40f2821723de0c8431583b70916191433b867b287a25e43c74645915230742989515043208843224647983a0a441438645a8ca022a298d19707ea16948d3448ba4ea4d0455b896524ee47648c18112876f18ac3b291ef11520e3412a88731092212c426959d029e1f4461f871b1e3629eca0083bb0cae1b249a54321842e1d94454862b009651b412a830f19ca0c2433d814f1d0d0c2618787650fa201c40ee821d243209da12ad275244a4d044b2825523b1085e4548f9f0f5e50048268d590986169431594c283cb1d944548091011e07948fd88030cf61b243e8883483cb3e7c7a29599280235649e1412d8916130a014c0290186031405b812d0a2e07945a78b5116aa06845ac412d8186031405b837d115a007c35586a90d2e18ac025926728da4fd4374812d042e0c2417093c908ea074487843098dd211bc23681d105c60b748788792842f11044008ab508d904b6374932b07fa14bc3dc92de816f0edc59640298c620e5c09686a90d5600a445680b70d7619dc33c867b287a0c24887800f244a49dc10b862b0f1e14c2184c3090bb102de09686a90d5600a445684f50d2e18c41f880b7221e1cac21b93a10c922f8c2d6862b138237144da89d718e633446bf8cb5064a036c3fe849713760d341e286ff175a0a540878ee51b12274a05bc029115a0fc40968631016e19149d083211781191635586a915810c861cb862b180502de01488ad22c24c3405b83371cf60df46c893a104424cec1b1807102df05fc23a40b7805204b405b9161261a1ba435586a910962134701860f2802194c21b83c100220a3cacd40b7805222b41f886e9025a1a5c1cb8631195218ac537816f0c9e14dc42a926306460cfc8058a03140e27c45098095005e25bc50680b7142105be8b0930d0dd21aa482f8e03288203dc32890f103a2062a014c12d0d561aa434b863100521984323867902de443c3958649284a0c841e283371cc905be0148679287a04b433d86770c8a191c35586a90d2e1be422d816f140a0cdc8cb8e65001d116e374828f21e21e5a014c12d0d2e00a422d877d17c6076444c477d825a1a5c22d889f11120f141fb862b1bad116e096869700520bec318872b0c922f8c2d69525145634746e2862b13810c86395952517c628ac51485ad1cea32846bf832511de) (ReplayFast.packedGroup 6 0x14c617383370756362473294c7058250f436b862b2a150eae8cb83ab0b7a156432d4515a6863d2c13886f5232e362404543e791c620dc8cb8e571b1201ac4334087812613d417991970b4a14c434b8087091607665cb81d91aa5021e17991970b4a18ac04342f3866e330c1dd814f02ae25aca634087812613d445482f3107a20d434b82dd0a2a2de45c48bad094e021a178c1dd023200a40f282f10fb61fc45bc8b89103228aca3e42f183ba046401491ef03ca0e5c17886970b3a105c17082eb05ce0f9c1148895145628a473a8ca10f0a024c27a879b10f60f149d58d890f1a2de49d78b888f1b09c4265878c845322a4114478f878a1c3677788948b3b0bc435e859c8c8f2134424829519f11676178869703ba024c27a8119005247bc0f288a90b3a122c5bc8b891aa62064515448b852a09c428a938517de055c245459d907a20d416e830b0a2a43b43eb94070ab2158c1dd8d8910a2214c19e95168a2b1ecc78984cb029e4dcc24542f183ba046401491ef03ca0e5c454870d05e2105c1f3859d0a2a20a43238b7917122eb440c878f16ce25d451587a90f4e4e0c6638a691556558c59e4647812613d40479473021e022c3648c1c8b3b4d2c3cd864916f22e2440c859c85e31c340ee809309ea046401491ef03ca0e5c9bc85311066169428a848b07ce2de45c48bad10324ebc50e89d5172e0bc4330908e85e331249d180930c8e0bc412580190a76195c2d588eb24262ed240cce75275e2eb2298c08f11520754a1e8287061620ec17885bd0a611c360ee809309ea046401491ef03ca0e5c45483e705e61694265870d05c20bac41b879b10322de43c78b8890333c4c3da878d0cf6173c8f0478fa746217c25393b10b3b2d9c50e859c8f1b023c049810f0f6a022c11586f7266d1c3617985a523de22a436486470f1e053c038830b106e0bc4a0385319df2092a245cbeb021e022a179c08f115220f4170830b287a07520eec11903ca00a48f788a905e6077424583370a622084386843f26f2075433b867b232e4e9ca6d470d903202944108091042e13d440181a91e9609c40878aa9232e02247c6943c8a6300a40f28119091647bc17981dd0a6216942cf88290e1a10fc007801300225544504470da32e0cdc0aa878d078219eca1e896b051e25e4a634531866e22a4298870d087e4de435d81d5107619dc33d943d10cf0b04a6d470d866e22a4048870d03522aa433b867b287a18ac438897929b60854623470d82aa0cdc35d8cc320760f0c41d83f5287a30c485145319e9609c432491972aa220ec826843f06363e34044448b805247bc0f2811905e6077424585311042206421f80910352200c5548f450cf650f4315886501f227b4837918f011114c6245802923de079408c82f303ba0e5c1f3843f02aa06a43868aa90a6250f431582bd05760ac41e088510f26515a386c11903ca00a48f782f303ba122c21f81b102aa1694414878d0cc250f44338b7917122eb425393b1143a1c32433c39707ce0a3c3c986d910a24f341e080cb078a219ca088b3290cf219c42f84a710fa504450e92bd1669217e5c98b6314c22a8c56f885f1671219e5b88a93159e29445ad8b3110bf16b4769478d82aa307485195450cb2321442787928a6322a4554883b0cc218ac3cd864916f22e245d6920d1d09122e01491ef03ca046417981dd1152122c3ed8821042e075433085310fde2de45c48bad094e4ebc4ee8c7f1b762e5a245c02923de079408c82f303ba0e5c45483e709161e3418d82bd10660aec1588d0516f22e240ea8661175a129c9d88e9c891704640aa848b06360aec15883be8f1b1e342c9859f26524d0455b896524ee412436d84a7064a4dd23c6c2f326f222a441d879b0c922de45c490ed280e1e341dd83bf06460cf442f81d58c56075242fd3a30c9a4d4c9d684cd175a4ebc25389d512da31244e785ad1b3e2e523c6cf0118620064008877f89e64eb2324c8311e25122e08c81e5005247bc179937911520554acc862b022a06dc36986cd10be20ec2ac954485e71a5c35486ab28de003c912811324ea00449949341156e259493b94c1012a00bc4b786db18221d34734866d136a34746508a2b05e5077608c81e5005247bc45481dd091610fc04881550c92200c7a28f4b098e5024044877f287a465c7c64649866e4d1c2d2919707824abc15b943d2a521f5a245c029115207743158337023207948f793790d76192410b848b0b3e27f43f781d521da50f407a93908c930cdc4718837232e55443eb90ed0582531a0eec11903ca00a4454862b071a21cc425884d03ba10fc04881550cb2197ca1e86c9268e4094401878d05760f020eec84d26f21aec0ee87db042e14c42cf89fd0c920752400cb9d171e2ecc5bf8b43165639e458847d5a3b2044c9949341156e259473c90488d770c6c15882bb07751926a1e85bd2a3d14c6089927526522bb493b42178122566440141dda68e238c41b859f0a6205540a7801300223c4c5044119805222a43b9862b0096046434b86a90d5607741878217070209ec35e82ed1079085e01488a90ee618ac08c86970d521aac0ee830f0096079410b914704531af441e4217861e1aac354877323de22a435e883d107e486412a8277067a0b0411441dda4ea4d0455b896524ee109483e411980521dcc315804b042e))) (q (q (ReplayFast.packedGroup 6 0xb7c1228fab27a61f3c11382c5078a17de5e0887d0a63287473a8bad2ad64f5a1d5d3d317122f0461991fd172e3b0c9e8820fa4862de20f8c51710ae14c400a8019041e1d7c4db85c709de07c400887f925b507c628b8531041e26dc2e3875f0ea61d8434189d1052e0cf400c801502aa10e41e083c525e21f6c39c880103f20eac1f981f0841f145c341853113a20a5c19e88571052171c529843902aa0f041e28a0f0fb6284c10783ab0bee465a107c517082e006400a863110022ab41078c339866311c59c4c339866311e4498a29283232847674c3396c630cc590420f978a2cac5a18bb316da50b4192820e955b090c31681f9061207ec4498a2b14522524650887b1bfa2ab2400c4170a2e0ed43158801112628a4a0c8ca110f61e745c28b93167245645834a138a2e215c2e38019002a1676313859c941f215c2e380190e8a281e31384ee93a3566442f4829986214c634183970a2e215c41487610ea61d7c29885cd0b9e171c54e801b141a02544b78a1113a6284c4e88a070fb61e7425392430cde19b43078417112628ac5148a2d1cea32847218fcf10f636f484291508c1f17342e7808913a2274c9e085c710a6311c507860f0c5601bc3ea82251cf5311e3ce8a3f0602412476683c505e514c628b88290ebe1d4c3b0868310ae14c4a728583188e321462e87f90c26327e31587d4990b30747c6800f0b7a466262eca9d0a6e2a62623d4e500d6145c2c1808f1e8a02248c7862b01f120a6341851710ae2ad429894e5188e294c9bc882914061eec29b80130ff22a62623c51710ae2ad47a294ef011125e60ab8979183930ce8918892984f14d46134c31867a4e6c28b4c278fee30ea601c09317df024421f4bd785160f025dbc58522d925e6a068978958317342e794de956b17342e78a0294a71dfc6698c330e8d28ce732918e94130bbc3ff4a058b9e53ba501c03d007e1d2a4f8c6570cb205543bf848d007d27b62748bd68b070cdc61a457f8b1a3be498685670b0615fc3a249dd91420fc24dbc33d2735259659e8b67177a538459283011465251e7f88b7891cb0c9459c4829a6f256648cc8013002200fc414489990821472433c74b0e8a0bb43ff485f97d61fe40084829a69e4b6a410c4e325d520662128de48f1b1d1c12381f329ee4bda3c2c857203a4b6c0f994f68eff1d2c90c8744876b1d8442b84ef138a0ed236ac7530dce215c970821929bd167637384ef0b3a30f2363c5890b0a1d122c6c7470b1a1d2a324d3e310a91676acb874a876b13bc01e874a8187197c0ab83b5018621522c8c4d7149514c6037867723c1145e309801f8c4e007a28ad2d7078113ce4e08b10876f451c1db843e89172eec5a18b2b29720c9411b8de487cf39946c4833d01150c265ce8a7515e62db45a18b11042e399c1ec83d712a631cc69a947a84e338b471b421796da109418441e591261e6c6964119a86e3992062c0c517b22cd46e38af8818b294c5af40c38dd61bb404640b9a53e501a05bc33f19f5021e2128325005308dc3ee8de4803f00a445480870186007c06280b70d521aac1be89470a2e4b743638b52810f00a404380b9066e39ec1f5837d06c60794315804b25ae0f044b58773023107961f58e7b24b218ac10c822110964b5ca1e93070cba50047cf40b9810e00a445480b9082e10e421b8217026218ac3ea81d504e2167c24587ef0c9207941f3448b967a2e5c0918b0a842f22a43b2862b0096046410b859f0d520f9c2c481d913fa1f143e8943d03a2361210bc21712c90f9e2cf86a9107a0c5c22e943d0dad085e8ec9341156e49dc8248113020a036c0218325046e3c3205cc029010e02e431583e7026209c424587db0fe24e8c5bc82171d0a4ebc4ea8c4928ed122e014808701720f9c09880930c5613d4279848b28ad085e5c985ad17262eac10b8b3889e70c4445488e3107a1b4c2ec43e7862222a43b28ce50bb207443e888e484e32ccc1928270842f0c9464a40b9805202e404383e7026218ac0ea82170faa1fbca2b446997262dd45d594a316410f9e45487650c56012c08c90751006167c354858903b233944fe930d03bb3c1c3e841d991520c5ca1e86d70cae11a49dd40b98052021c05c813103b20774178c62b28ad09c65c08b8716de46445c241e58b3e22a4a0e80a5287a519436b84f303a2164403841dd826209c4307862b10a2214c0ea8d292b321f520ecc0b9026247bc454862b03aa4de40ec81151dae1f542cf883d106a0c5ca1e87d728ca149c3bf41d983aa56643ea859f0c9220d20eac6a90d561f52098c7730daa04b6315804a817322a43b2862b0096046483a80b90b4a4c340988837025a0c5c53d8f6d044504c62d2930d0f8a1f44417943d03a2053c8dc818a825b1d94747812d0e3902e641e8835062e1f0c3e8943d261a07440a7818b0dae11bcaa280f7017202fc3548130823322a41c38f5a810f00a445481dd011e0bc419b80870fe20ba417783bb232e169433b81d903a9021e01488a903ca046417881dd058e47bc043841705c20b9c1f385150a62169441491971cae0a7ca2981fb17824e8c5d68b79171231144ea89dd183631ac68c8c7f132a287c44a8b9716ce331c2d686a3095a435465c936f014e2fda298c02923de077417881e5023222a404382e705c20f9c28a934b21da14c40ecc69703b1) (ReplayFast.packedGroup 6 0x1e348838784818b145c42b80c5140a0b142e682fb29bd0b1606280b90d560bec28b8857140a215416294de860f158c9c442c5913e19e46d89309060e14ac32e40c5818602e428b8857018a214c2e685c70ca20b14148808f036a0f0c77681f30ffe4422148c85700220a441e18a5305de1d7c179c4ef1e990b1606285cf0b9a030c28b885727822ad4a6f8a9d141a022400d87610ea61d7c3ed843f0c1d031628b89b70a2e03143a987610b06030c05c8857058a0bcc184d1990ff20a543cc86530a6e30bc1f342f38d5651bc0079275209249cc912811300361f6c6e88a3e858b02e428b80c50ebe1d4c3b085830d2e2cf45e09227272a4eac9e98bd916ba0ec46a9429ba4522f02145c87910fa1e749d540f985360f0a062c5170b06030c05c88570c621a9c355877f14a6095414381d901f202dc01f8855090e0c8c38f871b03f61e6c062862b0611031634b862b01890a1e3fc82950f3202dc29b803e84ab1aaca37800f140503e628b8857018602e43558a530efe160ca0181d9016e00fc243848d03e203e411387cf27a602e434b9227178221e49ca8661078a1974162814f00e21af42b341f185c60b7c3a341d985ca0ba43a340f981721a9c9e985170d56215c061940314a61dfc2c186970c62091496782e305d202dc01f84e301f20c8c315804b061209dc0fd80c59aa628ac51489491a3a3284ab880c517b22cca07cc2e92ab20952061c0b90a2e215c04994eb0b16163c3a287612492024c048885327d2194443140b98a2e02e437786e70de61bc4428884f018622b478c81d90122184c0468157183a4c8c33d8e7b0c5603e481440c38a2e02e4377884f018607664bc8fd88187145c05c86f30de20244049808d087e4de205cc51710ae07c405c875911521fcc2cf86c7107a20d415e943d0dae196c31581d92a1502e628b81f1050e1a0c0618019076a171c05c88ad1e320a2c3a9875f29ce1f3c31582f30772515c73d81ed042a395a21ecb39081f2e4c7338b0685e70cf433b943d0c964c345eb428b915a0cf400c851710ae163443981eb03e6189c9f984c70f9e0a2c22b8459058a0f04a1e814f077201c2145c58d03d61b1c321943d0afd02e61da80c30032145c0f882870126024434180b90ec21d4ca7387cf081e0a2c1dc9197087e0bca1dcc5271a250ec69e98a2928ce32842538bd916b50a2e28b81f10122024c06183b5081e1a0c14380b90ea61f3c00c94e70ec20cf421f83b9051650cc0fc83b10cb616142c4901c85170cf41dd83bd0516053c32a8d1300e10ee611683b91df1103ea1e843f289102e61da80c3067a006400a851703e20a1c04980910d06215c2c686c7045a090c0f581f3087e0f0c77c864b081e1b5405c871c881f1f3c31384c70772344c8cb43b9878a25921dacc3101850eae2538b711b062bfa061c51703e20a1c049868310ae4fa41d580c30ea61f3c05289ed29be055c32f8589176d030e9f480930a2e215c2c686c70cae197c33b943d02ae4c3404684e9092a189c26580c3252e48521d5c51703e24fa4143868310ae0eac3a987cf014a27b432443ab8d06145c0f893e90b06024c42b86310b1a1b1c32b865f0cee50f40ab808d0c2613a424a824910ae1d143ed84970cc208b442a862b06460c2431384cb043a1c743cd8879143a39f46f083ab1b7620645af43ab9b1a2e02143cc270a6a1fdca8793e9289907c628b885703e21d6445482870756005400c833d1ac600440aa92850b8e21cc313862b0efa0ed4277874b03e60f041e1845703520e3436b8677232d0eae28b885703e21d641438ab512f2280c21e89f10772103c24683aa877322a43ac830b0d9235421d5c51710ae07c43ac8ab5050e25e44f886130e8a1dfc3a587db02aa08b442a83230c561b3408a81b7082e3792143c75910ae1fb423c821729ca10f42e38a06842f0a3c3da879283e3145c0f8821700320eac2e38287115a3c641dc87530ebe13bc298801129d24e84a1985f68a630cf400c8015011e10e43ff87848773215c1dc42878756171c10b833d003207c428b85310ebe13bc14385f729d2023c0aa87ff078207cc80e45f7867a07ac0f685f720390a1e1d585c7042e006428b85310ebe13bc0f88761067a00541e2828729d2023c3ff901d045a538c4b24287878a145c298875f0d0607c43a993d303f62f04143887a8bef28241dd45318756145c42b85c7042e00640f883b9940e219a1d5cc31042d0a1e50e8e751712251c5d6421783e2145c42b8ac10d06145c42b81f112f2537c10b87610ea6160c11387cf27a61d7c1d585f717820a1c0aa83b928062004330853110f12006a328657058a123476e428790ae25e4a6f87610ea6160c11386830f9e197c32c848d287a32441439453077d0eae34185170b0607c43a993d30ebe1d841e285f7075630a22fbcc350a2d0eae33085f6842f07c4341851710ae2ad4433858312f24d5401f89f1090e123427186610cee50f4207865f011e294c40095790f9e085c4568fef261a4cc411342178d061f3c9e9851710ae1d1c17187db287a0a1c33d8661156a160c31883ab07760b1419181fb0c56085c1848879143a2524ab883db16790c265b684250611085e10b887d1c7e28744a484252ae10eae28b88570e8e1f6c0478583078a0c1c78d83ab04ab0b8c12a82750716012a400c2870b06)) (q (ReplayFast.packedGroup 6 0x45dc2f0907d96fe129c5d950758cca541a838c36728160fcc833c5a529e9417e2128b6087cf1d6437383e700320864313861f187941563f993469faf409450e4ecb9d0a3b2a1f3c8a907ce1b9c3ac88571b6a21cc7eb8487091e3534826c353186940a65b6866516b9148e57d8b4b270e148a812cde11a3a49a457d8b4b270e363a1f3c6e70eb2215c501833b226e0f9c4548fd70c4e4ce42778fef049216327f7c1f11aa13f5e373911d188d3e3642b8c470fe6294a1f3c7590dce215c50185cb07cd1f7e938812889ab08dc26a87df0e652a8692b94a715413df643c887d0a8a059c97d4f6d9a421094a574f5b97ba51e44494f55a90601c2578c79f15e13d4644487bf1d4520066ee8d1d1bc220027a6c22100e1310e103879d1be5277e26884d517a5047e19289d513be2f94499894f1dd6096c08f834c84a7310c40790b1054a094ca4c4f4b913e3d16443888507f23a8a794d11b0f553c7e1ed90909e3716f49904f099b7a381c5ee4f078a1a130c30584ee9e03123429dc6c70a753be6226844f05ea54ca777d0092ad93b7645784749daf214442984949d3f03948db4e9d83422e92743c1d700e13a162d785ad172139e6122830d04f539c6130874a9cd34cac9af80709cc71b9c3aa871a9caf07ec7b986d90e0d38b620088a1110d380e44f8887110a380634690e49baf0cdc1b191ff01e20b040384dd390ae1b9c3a9858d1581369e1ed84251af20aa47848a229b1b1094aae8e3683eb07d4426885310a216343a387f90f0e41a40084d8996ae495c5a04d7f8dd243c4390822104324b7c2ab80709a9f1b9c78f4193832641c2342c8a70cf21a1269dcbd5171934d66a78b2495631ed455888369a5b088438e4d298eae40ca0b1c18f02c6419a68acafb19c22cb2689c7a322b933ee373936699db1d846da4c91a86a531a642c48d09dd0566007928524fe003c0ac853a80572e045a48a7700564db262ec9170bf91f163e28838988f1b9c3a8874493e314d4424884b2a1e1e644f88015053130a6859942123e910ae1968ee91f96369c61488b5047a10ac084837683e707cc1244c3391b6235c45d8c2902123e92618c219156930be86f8cb9101e203489e809694af00dc0198a57153530a674088b502124682613c0cb22fd2f5e37982430b192f565be84a717612ede37392ca95bb30fc10e807087934e0c04b8bf507921132560c6e71ea12ab6277874e94a71d4c373877e947f490c5ad4a138dde1d841dc441388da11cc986932b058606042094a0f80c22bda504c32d1ba51c4e4448713110920b64168a0785ba1e4a502cac321b62afa207c40f167127c6048853524fd27b63b7931a82b301b4295808902b1274610c91f2936f041409244bb89c61252207c4bb081d25e637886f30115259638084fe90cf08847eb48638b82428242fcda7137504ee370813a905321141d0480189ae04146c78f431d92210442285b90fbe1cc460c842317a9086e18a821b04f91e56656807111160afc38e478d81de0da23c2cbb5172e2de4a518b248efb0dfc97647139d6e2b72387c6f10de6022236acbc5165636f45b640a58e260292362c6f113da004a341c24526b9194e19b940b07e60acc1e04651891a3c5a325c4ef0e89192637888548c870f6ca08460faa7a4b722fbd0a50f2a15fe852870f0f3115f622b8845089114c65b28afd16be2d6c22b8b16895753245a840f38b8219fc2558889219e03cc2f744c788ae135c4208d8e88af135c11b8105248a367a1f3c33b18690ee63fc91e2876f13bc3bf43b5987a3eac111806f0985083e1078b968763227c2be43078d8e12343bf429b8a2e0c1c0524291a67a2a32114c8570d7e21ca08cc7f90f31030e01f803d0116280c3a486ef0ffd02de28b80b901861bc437986ef016e05540da8228816f145c08c875901861b9c05c88570d4e22a4313862b016e3b5462a829103a902de28b80b902321d6435e88a90d520edc14d800f016e0b746a8429b8a2e3f6406141198536145c06186e70de6214442780b90d4e1aa44568f190c56045c7ec81572646003c0648e7b02310a6e05c86a90a2e030c4288fd902ae003c73280b90a2e030c37386ef0d2e0f141d893d305350ec644f867926120c26464905e84ab10fc07c40c381721aac0614229811e022419f80f88187145c42b80b904521d6406188ab04a90bc66b1801084ab0314148801104a90a463fa83111aa2238c36285d8850f3804448422981721aac06180b904520bc432885c70b9a214c28b88570d5222b414382911e321d4c3af93c10c561f5473d83eb12d60f02178c0c3045202e428b85831aba215c35386a9050e1d843a9875f0612327a143c6a914a61dfc42f86a9050e0952114c0b90a2e215c11488530b9a173c2e3865129be1aa414842298a2e02e4353858304521d4c3af876105e108a605c851710ae0314a018a5303b208a442994dc8453145c4db851710ae02e40628a532806076405b81f10efe030c01f848d115a08a436084708453145c42b80c3261a19dc9c9865c818702e428b885701861d6406282291ac61aac00842c58f363f4a114c517018602e435588570eb2031452982291406003c0ec80b68453215c3ac80c500261fd40f88228818b162c2c78744818702e428b8857018628140628019067a4e6c76c86510522023c0da8eed0ffe) (ReplayFast.packedGroup 6 0x16bc0088013001e00fc7ed88570e963a5c36c904910e60c941c588eb23b2269c85e41598022004c0078a11115649d401f8fdb0a2e02dc42b874908f21d2c4e6860f1d2e1f6c427832d209221cc0ac83c707161a5c8ec94b51135289e0098011001e156c4e98a11115649d401f8113144e271c28b80b70056215c88f89cd20924a1c36c9592944f0044009800f142216bc0898a27141a2f9c6b0904897cf004c008800f0ab6274c508919b148318ac8ec4a278022004c0078a110b5e156c4e98113115649d425386650bba26b44d88c1b129e289c824820707b62f9a513c9ad1326269c62480130022003c2ad89d30226284425388ab005618ac93b91d9046e382c7ea87db0b264d1a2adc4f90ab63e7ca0d455b8022004c007803f1f1a22ac51390490eca00e464b84c30ab6158c03788a929e9289e0088013001e00fc7c685171eee284451386610cca283444e8a40944f0044009800f144e283444e87c1110a506c6ac8f9e944f0044009800f142200fc7c685171eee16bc3b288ab24ea0f6c51386d9187a506c0fd8f9f1bfa125c8804a27915634f493a48ab9fb6004c008800f0072321c08988ab193e41241be802b144e1dc43b28ab713a631549a0861b0c1a561c805829098ab49dc36d82370026004400784d719b627a448b8a37138e145c31291d908ae21146c74a279fb6004c008800f0072321c64f9049005649dc0898c55109221649a0862721222adc26b82371eee28dc4dc8c2119b61ccc994941b0fb61ebc7cf8791144e5002848c61f0a2d321e3b98c86993f0d0c00880130c3e189c3098c9f26521d94a0d86e90769327e1a186f9193d41fe11b8325020a131c6ea8eeaa0e310941928f1ea0470f1c811504d8e92217278ac06b051e3c52812c7bb258d3f5e8f789cc9e531a5c7b64eff83121a525f8c55b0ac21b5a1ebc301040e109469083251bce28ac4b3822f1cea252447783d707b243241a686dd17e13a6e2508e05a3e2224244cc899179d33ae42b86e71f12316e974874a979b2134424837925d927be426884b01e247a2479cac512c6316a3ebc84d2a21108646b8e0508420c941978375046652623d5c5bd03121bd43908561091246fc038470f8b8612e42f785bd0e410d161bc94d680c7328463985af22f221e42ee82af02e2153c46b88c300ba23cc4c289ef0e1e018c06f83451e5226ea031c005015e018a387cc730b5e17742a784a70f5515ce00280ad265a22e42b985208c9721e45e68fce80d337cc0344645a4be26d22e8c6510a461b1c32545238de61c3c4bc808d25ed0d7642785cd0b9e280c1218f8a86a73bfc71b42df98b2137a015cd6110ae1d644548db505be0064378911f091a00ac3f68747049207643cc402b8c3e184ca65875910ae22a430f8c551b6a0b7c00c86f1223e13341a980b70c56184c01583e70c4e320c21d864509d2123400b811506ba1f6c3fa8013213204d40a490a1078a3a6ca638b4f15f62d1c5a59431168a2c541918e37094e46021aed0cf223e13343a3822d0492409429181f1143a3a6c675883686a7215c3ac861311520f9c30f86451b6a0b7c00c86f1223e133400b86270c5631547658c830ba20d743ed8747045a09240f88fef11c620dc2c9879b21da536c01583531fae21ea2e8c3e711521d6431588570c2636d4313861f05be0064378911f099a3b2c322801718aa17443ed8747045a09240f888e3106e1f5c87682c329b6531c8678323210642422e8cecb190617448268d5716c641c4212910ea09b2de482689b5172e41c66c784df0d322c12826c4a718e64da46a8c6651745320e5bf8b1116562e3c5ce907d0086363c83f85048c8b0b7c42b8759115236d400c86f1223e123c82688728ba32d74212911c86bb210ca70889314560d666f0956486a73a6c5a78b4716964e1ca18864485bf1d6442b88a90c4e36d43098c551906174416f86f324b90b7e42b875907ce22a46da8c550c26189c64185d105be1f6c439835d06a60d644b581fb08f2187c3158225223e01bca4882c10db2213cab7883f1ac21af436486571d962bd482a8d51223a428c5a78b4716b2129c6cd8665169941561e083bb035a451a57ac4170776433a16fc7450e921bcc1248af505be0b0441b4c8389de4ce404990548ba31d6442b88a90c3e189c6da86130c560f9c62a84790ba2447c42788511ac2442405b8ecb221a1f6c3f987f520e203e412a84170362022406480cb223a2e8c8408c83134d44765c08a771706461c887cc59112541c696b950b06ce41c42de8d85035e1ad2886c74904920b7c17582e511c64bfa884cd6110ae1d644548db50ba2447c36c84790c3e184c3158c551aa22d4c9ec90a396ce0f2c5ce85ad221135463ac885708f22d4c42b87590c2622a46da861f08f2315431590a3026a447c42786d9221244343a4824901260b7c6a886bd250a3b2e7658e85170144363f987f5171216b474293410d564a12884d0cf065a211c477895b145642441168749220f1f6c7ad50a3a19e428c11687490fb64286850910594523d6a850c95f28a917463ac88570c3e184c3158c550de61d143a587db0fe6486411685d10d5602e485090cf885a51e2851d09112a6257c9648b52a14342446f08a2b1eb54266355865b0d9a06da848cf5f28620dd22e8c61f002a0ce430985d12735423e61c8b90a103)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x213419d833910a2280c4298379265639a403880ef0436012c27184bb0e8a0c1c40d8f26811b017c0e1884d06760ce44288a0310a60de4651808d18ee3adc29e87d31cd20b0407784c48a7b159498844c58fa60c4c13e82750096091427184bb0e8a1b1c3ff408d86f212e42b18eb70fa639a416080ef08c1017e1bc875d0ec61d5c0468563098a017c75b8e6901de318c988405f938e017a262c7630eae158c262875d0f9e477425a805f0e7203bc02581d6811b1d5c3b1875d06760ce4426885310a214f403785590aca17bc077835700964c443e786851dae504c045c08d011600fa342c7570eba1f3c1bc873f0e6e09cc18691de8a7b1d5c3b1875d06760cdc19c837926563bc43e78eb70fa64724734831301de012c0eb873f1dae3cc4342853c9e634ef4453846c9de31d843b1833b0672017c07880ef00e2012c0eb873f007a043c3058ef09e4f11d40d484129de30cdc6ebcb0f174e2d5c5cd8d738d3216d469ccef11e752ab643c86991e61070e02f83570672213442980f117c203bc07586ef06f2280c23081c300e20c4c13e804b09c612ec2bfc7870e8911862b184b100e2012c69c41c3909a1bbc1dc885300de15648ef849509761d0c025827880bf1bbc230857f153a21341dc805f25de070a54ec37906c6507c2de85630bdd15fe42588530b8a170ca4b82111405070e1bc9045285e507c3ec87ed23bd017e2308379208a1bbc3db8be100be1ef47528d4106d21de4a808dd710a60cec8e491bd0bde12c4243857f0e961fdc13092190386062c0d6846a88c30de48228aad08c22a745f0805f0f7a3a941b4818b1bae09bc23581ad08812a7655687570eba0de482286ef2b2a1f6454e85630fee1cd42f7803f1572214c2e1949704220222556c7570ec61d741bc90450dde024c3fc82451ae656543ec85630bde212c2e185bf155935ce82286ef00be1ef47528d410ef2214c3a78d730bdd11860e58379007e1fdc54e8be100be11846a081772a02330c19d91c90a66387a54ec7570eba0de482286ef2b2a1f648ef8563292e17bc108884b0b8a170c54e469b80da439434d45538aa61e4272ad269205e48ba6fec1490cb937be3d985a51069374607885ee9b9f4c3421c847098db036c10383251bda31b48604d59971a19945d347f38fea1fcc01f4d3d8dae169c3174d33a0a254d45e84cd58dde335268fcb03163a2dc45c0919b172532f61438bc685630ac418e4c9f865a2d2a64bc0f100e132465318c59230d315634c8d1f14c51df64bd8a1680930dfc024876f043e1df451e90d11a9a213419d84b3140506ce97a81b285b7224416d889498271d643b0820297fb0e1465e4be78b5e3952347cf45195a1a3c1fd888895db24bc4c98dcb1e4e1412570c6e90f6e2b36442871b0ac234ca55bc80908a92536313901f113e29041e2801319c2253463f894517ca252c60d80db156e2d1c5668b5a956f227c55b4acd9b4a355255bc4a71cb219842f08885108237ba520c8890d1e3c42513cb9316c6373c5a74a119c123d6a248c617092128362538afe8a2b0d8c4b58514856f227c15b49cd97062e2c53b87dd0af9271e0788be0856f0fdc44489c7056e19fe33f80b6938f0fdc44388890aca25bc19b8015138e3c4403890370176440a4e3c06b030e46ca15bc3f7110e22242b2896f066e3ef415b8ea500e232440c381ed236525be19b83f7110e222462f8cad0f9a05f4a1a8219260d0bee7c5848f0e9505665a38b7100c22bfa089cd1317e9030e07f88b6812b010c2a3403f801e53ea01cccf50fce15dc399401380263d12017c75d2349006e1928dec80272ff47a8400f8022003c009802f2092006c506941b235e380a00dc0c324ea1094008800f0026056400d803f10ea00e4089809505f633ac93b87dd0c1f08dc4498de5063f28ac4218acc85f70254061927510ea00e408984250c264d04008800f0026056400d87530ed649dc8568ab6812b21d401c8113018649d42128011001e004c0ac801b299a374442b91b515c100e60179049018605640098011001e00e41c0831f0eda1d84a66402f805e215c307402f8022003c0098159003646d45208325018649d421286132682004c008800f12de025401781051cce36344ac8de1141a245c515918717ba271ca0d82fb1399274e3b687b71e964aea455c32726291f5660987328afb461c34c8f98852316d42be40c3915a184c9a080110026003c01f861f0c56189c50891d9156e030c43288710c1e294c3b089d302261f542538291066e04144e691812095030e0ac80130022003c30788570185183e30993410022004c007861f142216b43138ab702b2006c93b85171eee15f634c8e3482b305643138ab6889315f4420844882b3187c0ac455b864a36320acc0110026003c50881590eb2145c7bb85af0ab6274c93b86db0ee6044c45592750c1e283444e8a270cc247b4a3889cc944f16bc0098011001e4a6c1968fd68c1f16bc93a86db094e004c008800f12de0254017866515da35d42ee929b0fce1e9c4d389ad1cfa0cc46358c49183624bc50e8d211b3e12b434f84d11f59056645480130022003c2ad89d31422129c51381591eee183c93b86db00722f9c8248e970702216483b934103f63dd451b4be7944e05647bb80130022003c2ad89d31422129c3079277064a0b2430993408c1f) (q (ReplayFast.packedGroup 6 0x4b14256811288431e745158a291cea378468e8ca11832468408184ad1a2644ac421832f06622fd487f8bd108421c226a0cb0d1732345e0828c909917215c7bf4c55966e2cbc59a8b330d3219949594c39987239b45b0449f916e127c5fa4c1d866e0f02605c62b07192fbe19690831ebd17262de8d8489231e4c2c4879688831fdc77940bb983a0cdc22080bb0dde30d42e582971539110642c833701260a541dd82ef09220d9c262906f10aa089422086f50c1a01bc7ae80b70a71131642785c90b8e1e4c3cc85590a71124619b8c0b1cc902ee60e8859066e2a744b5829706ce172c42a86f5011202ec1de8bef007e12442624c1d866e39ec1f5837d12d60d8c1e08c0b8c1a4b5a23fc47f1a41172e2e585c901112f9e1ed8d168d234c2444e869123d923ce0f086db0cc6199c12990ff11e61c1a129d4450f42094a479c1e1064a5262435c7610ee61db4435838111e62b868f58e01148123ce5d693a30c3e145c31582b715c22e249d185f11d9621d491f840111e6297456d8ba517424dc494548f3a19e4e8c2f88ecb27da302c4798be716a64c945844ae18be23b2c5708b7298171a649f68a5d15b62e0c5d28b7317424a2c5cf4ae195fe0adc5a386991a8d2b2619f8ac895b32dec5bf8b7503422dda54ec3c1077606b421f4a038fba47124e3c55725a9229e5708ba2914b0cf4717939a911b0ef4a90817d00e1206e07480888f9f145c5c38ba11c7619844ee93768e8736fc60e80888e6f48c405040278b5e45dc2ee80a701b2033c01346c58b9a322a34dc2971dcd1a1645790868c0f1b847d7457f8de6091c7a78746895f1c7438d8221098201c2220c2c104490c36062877e81171d5c045426d90a647320e3c6ef01261fdc56c41ab8dde156496a857e8307215c097c8ad193500f61bc81ab01ca00f40448339263100f601e81ab00be18a40af818321e24fe437784eb091e123409782c106ae56540e38c0b10ae1e64220906928d60a5436241c78dde1d0442a412f807a06ac1bc81c70e6e1d0c0978278838f0de4137803d03561bbc0e3874706c2123427480190dde057c1bc83370f3229f470f873f0d0a0c3425741c7807a123400c8245249a0cdc70f403d8356039402f862902be060c87893f90dde0de40e387f704da09bc3a78243007a14cc76b8360838f06ac072805f0c52057c0c190f127f21bbc1bc81c704da09bc3a2874f0ec2090c01e810f0c2a11065c68ecb0f9e2f1a137c84d06c109b6160821104ca1f64044884b0ab212520e3c1ab01ca017c314815f030643c49fc86ef06f21e6c3ed87870ff200fc0e3884b109a12541b082110111071e3778379038e0d844298ed72825071e0e380e50dde0de4108835701123904136846b082e1102136c26f1ce1098621c83ba839b1fdc3fc803e8357074c1bc815f030639a42ac836921e24114aca877900be18a4377879b0d360c34137826104da1d1c3a5858d02661f6c3c4803f1e6a181c0d881ab077e18ac7658bc7039a1f3cac842658e8a09943a747cf97862ec46ac8bcf16f91a6e1bc846b2a021a6c1b1473fa5b20b9c39dc439007d1a6e20b86ef066e531496c87990fb61106315844088c32ea434c8b9c88832f1c0e6cd592a0d060e036806b07fe03b47d987d882bf0de4200873f0f9e060c39d87bd17c21efc0e6869b01da4a941b49501066e0cec044881b1102062c230846b25fa06b4220815f0a6e0462230c30d04de09b423081ab0265206e23a846f061a09bc136912508c1060e2008379063222946678c8f0306223239dc8a70e7e10041bc873b0eae3adc40d833719ee15947348071062611d4236812b038e4ef466981d690371cec3ab837908024c741b047cf90a21bc43798e9f1a811cee39f87cf0582087c39d87d28f9f10041bc836901da33dc2b28071062609f409584748e7f10041bc88a70e7e229c1bc87cf208a3a8c67b47cf914e017c99f8cf68e7f0cec6a0836101ce0b04038873b8aca33da271c5cf0b9a0222262c1b51d111186377803f060e43da045c6e725d9017e1bc805f011a158c2ac855f0aca118404587bd08020d84877821101121bc42e184bb092a012c2749355098a39e4271803e8a7b228464d44e3914e072c95f846e898b13341bc840106c209bc8a088a708da105c5cb8ba3038716d462a408b80be02342b1856508c231dc2ac837901160fac0e1824304221bcc1b2925303f2119c3e78789259e13142e085bf1bad1316967946b10aa216c6eb44678eba0c6413a446181d617142f741c381160fac02f808d0ac615942ac80890de2170c25d8495153a4d54077835f0096070ca358dd683870de442b876108ce326a045c05f011a158c2ac837906c60d84075821101121bc42e1849503861cec42a40898112022a0e1c05f0de2170c61a805f0b8602342b18c7706f243bc2ac86f1097615941b180eb06c2084424a9355009639e4274803f23ce1f3c0c684770a7e21543a08f530f3246f421c8cc3026a2bbc5598bc316fa2c3c5d38b9b020a1a642da91870afa07f44da87e5118a25fc4ce906c811b0de47ab932b1ea9017e1bc8851109a0ce419d805f1406070c04684c50972158c8768e6901de0d5c23044c5811a017c0e1884d06760ce44288a0310a60de463b87cf063213142ac8565097617bc077835723a91316046805f038631dc3e7831921da) (ReplayFast.packedGroup 6 0x2c1a348c6ed26c514c61218c5289570cec9aa8c5a8577081c59e426b864e243a0b7c4d721d235f206bc4ab01ad056634c8b1e81af035c298816f02b20aec3b8877304d62e145b78b1b16ba1b6c348861b17011a4626b8c2323de2d2206bc53102de056406b82bb0ee21d643b9826b0c36328c5c28b6f16362e0436d84d71b3e278c8f7901f1ac24a1c632453182b20aec3ac8b87095718940b7c4ab05761d6444e816f02b21f1c5c344ab82de22743e3816f056e056406b82bb0ee609ac5c28b4927ba1b6cac88bee82df056406b82bb0ee21d643b9816f09561a445b78b1b170e2c04599939f27ba1b6c0218325185912ae0ac80d709560aec3ac853116762e1c306855d0f0914c6943816f02b2035c15d87710ee61b6c2988b6f16362c049cf93dd141d14c615d87710c1a05bc36d928701ae1dcc2988b19163a445457b453185761dc4306816f0db64a1c06b82370a622dc457f810521060dca298c60d02de1b6c943853115f2115c59a453185761d643b8860d02de1b6c94380d70ee6081c5f48afb1156328c2984be9846e283e0218c2c82df056415d87710eb21dcc1358b3916422dd45d58b85160e183483f8b9282b3035c15d87710eb21dcc135815902de47bc80f928727463194487895318fe2d4c31584fd175a10b460a8b19162627fe6c38af692df1a64168416f857605643b9826b113a05ba27ecbab09fa2dda3d6c41917dd056615d877102b21d6406b877304d647bc6b08a0e82b335840ac44fd96762c8c8cd8b0882b3035c25582bb0eb21dcc135815909fa184c8f7869917d113f65cf8b1f17422d8459b8325046e13f206bc4ab1d1e3b2c30d80d689fb13f489840d781ae16bc15d877109563a3c3ac877304d6227466782b71ced035e15d875909563a3c7ed87711fae09ac7d68773113a1eb45ae80d7273e05be1be840102de221a3d6cf3f108a210479a895709fa3084605896f1bd5035e74782bb0ee61d642558fdb27ba29543b88fd71e7e3b2c30d8e990086096c49580d713fe38b460540d789563a3c56982bb0ee63cfc1358fad040e1d647ed87711fae2114420880510ea275c6688df70e0e0d241a684a5055e035c3d64fdb974216bc5c34fd796e616bc5b74fad973e16bc5c24f3f963e16bc58d4e99960216bc5824e8f8c4a227415d87710eb209ac3b98691194612ac6b7860d16be2e4c5b88b1d172a2d2c74c84fd0f8e2cd26b7c845108216d45b98b1f160a115c5d0478585761d6419281590ee21dcc135901f0f0931969d189ba8f0b4e8c4dd89e30f090566309815889fb255c610892f12a6275c36d82371b3e081c87084fd18c916462da859082b312ac315815897d32e4c5a58b3516be2c744558b94941f2dd45988b4716322d6c4558b7689570aec3ac889d17d2145a0acc2bb0ee21d643b9826b0c3e3b2c8f784ab02b22d6a255ca27250e2b342558af916022bec57b8afd20462c22255d287144e37144da8cd109561b6c22b8531141e2c52348c89d0d2235ba202c841080939de5cf8b73163e2c145a68b832b062e82667cb9f16e62c7c59b8b0518da2e0a605cb370b5e2cca566cd1f16691f3e5968b490f932d3c8668b14880b2e5c168cb531a722c2a164c091011e200a15dc89d059221cc16882bb199e1f3c4448405262e302a234cb61083e2d32164c2d10576333c44e87cf1112101498b91ed0f621e6c135861f250e215c9d18859003e2e5c7658847137623a44a7895b13c6306c25586271e7e11a438282c9273d0b4631582bb0f6222743e791ed05a24c5c943826b0f92222473b8e8f10ae4e8c42c801f1d96211c4a783c515993a3e42b884b0c4617bc43486250096471c00c94b29ab7032404442d18576333c44e87cf111210148f690cf0f620b4498b83c50c26187c5668d5b12892b369438acc9ab74a1cab34acd967a2c2c6bb8b8891db34545a447cf85761f243d8826b1ab51f063e78b088d1b0e041b1455d972a1a645d0446391da2e7a15dc89d110a221c0c4868d00e20aec364883e84d722743b287c11f5a2b344248873110a221c0c482bb08c601c42b0855d1d1e09aca7a4acd8f821d9444e8acc9f7b2be45978b37165a2cd47d7c69900c13eb63e08765113a20fc36488849dbb0f1490391789d7f074c76e488d8ece3afa2b2c5650b7a22327ccc6e3137607843984a0d941a2c0262dcc5b0e893e561bf95429f1b1f6c5fd4f8b9c0616f48f54f81a3d629042de8e029eff215c676804b115a3dd63738381043e34a413e82bd1ee93dde5f585ca9eeb087c88c4cfb89d633ea7aec0190dda521a64ecc9d15d120ae3b68db482df100466787c9105605bc6af4f57863620e26bfc339067602224b7c7dd1ac22e2a004c96f0f6e47ac62f8009031235fa3e6c88711121f347514f5581ce02227a8c7cd1a59142e2859380876b1b9c7d5885710e60e343168ceb076a13a49d94f45845a0c8279ad3dd22613cc6424884d226d3c9e2438cea9de721642e58a789de30e0c9974ee78dd21ebc7ca4e9f8eda434438f851900953a260bf8e7988de11d4170831c9ce31ba43db8c5f110a062403882bf0f56423219fc33f0111317662e890e9cdb00643798f8a9c8337042c487928e9705ec77643218b1a1d2c7c593b3064138063f787f1007d375e96890689b0b172c6a74d599f0221e2384c6db0dbe08fa089c975143a))) (q (q (ReplayFast.packedGroup 6 0x37f4073c51b002102963dd943d0b824e3487886210c3a032400c86e925a21e2c3c38011048e029454088630c1618145608749109a1c540fc40a58dd2029438c81f503f103263dd943d017243c437480e70b821874310938d021e02240a680e90cba32248a6860b25a202941db8f41109a0322087c5c10a6e12e40d940e783121eeca1e80b90dd2039c0448dbf0a6e51bc34b86a71dde1fe40e7810f014a1d220e7c0b9099a2d5c5c68b9b05be3cea073c7bb287a173c9c690f1029a062432e87870f6e1ebc05c87b90f361ba40a6943d0b9e196435586a70d2e0cec426852501ce032408b81cf254a062c86783c50e1a2f1a292cbc716822d5c21683d10e190cee01f85cf10aa1a0c19d93c683131eeca1e90f10dd2062400b85cf029a19649c6861f0d4e1aac28b88570ea6189c1db41898f7650f43748189011236fc29b946f0c3e145c42b875303b204620c4c1890f7650f405c90f10dd2052430f851710ae1d4c0fa88550caa14943fb93270b1906263dd943d0dd2062442585c10b8e145c3a987430cb61e1c31385d08e871aac354864f0a4b003c28dd313023106263dd943d0cba19649c692d10f0e1a9c01f90910032091c6e940b98172187c05b40b981721aac35490f1029e1eeca1e803f0a361edc34b8189178d146e28d93c10cb9146e7769349187506263cd85370f160cfc1e183c1082e1e3a05cd0f1029e149434d81890cb614d43db87af0f7635c405c87b9261a22c436287cb0f361ba441885a90a26146c38f8bc703f62d0456a8b6a8a4b43c40a786c5067e1eec3a18525011216f40c385cf14651f2e878814f0f761ee48cb87d30d361e2c3e5865f0d8a173c04447cb8f761f4c3c490f1029e1ee48cb869b066e3994222803f27d232bc3e5937b0b16343c6c88f23286a491c1be871520991f4e37490fb21f91f2e3748a4f0f72300caa845258e864fa429a865f02fa055c038852501110cfe19e833e8f2b00fc3fb8d228e2719042a185208bab210443c85d50e051ae6170933a896b1a6477a8a6284af429425a91c70f2100e611b892b12a6278c5148257033e552c01c83048ca308dc8704649aaba475a2e6c08f153916ae36d8a631ed228ac19783311bc237741ba935b19b5148e19285228b3b22243498f108aff10945214523840e1192288cc7b1f9d12ae192820720090ed642b8a6b0ea61b9c31686251a5e0ed47cd83208107215c041446585520f6c790443d8c3e0aea208d03f0e1510163f9874885e7109459742bb8c56145c42b82f31daa0aea1d8cc6b1eb50aee30982bb016e03d459e928717820ec45ae8a5515a62a5c5c08d8d16010ec65b38b0b181a2e5a133c74704ce20f2179c2bb016e03d417993d316162f045c49287167a036c5504307915a3c62179c8ad1e32145a15dc2bb0702145c42b87611b6a00ac35f86270d96184c025835d1aca022432b852b060d0aee1c0851710ae1d846da80b701ea173c19d86bf0d9622b4208865884d321440eac339095503d633c862b113e075407a80170cfe145c42b888504d21d4c3738e8d0f9632b4439853b080a0e32134c0d70cfe03d40ea80b70b9e221444482c32152197409a8eb30d2e0f145a993011aa5075607a85cf01ae19fc28b8857016e352435c88a10f363adc4448cf7078a3204464865d298a04d442a9489250e2d4c36c8f1927b6273c2168eb912c239d46f0843d05761c1207ac0d70cfe145c42b80b70a463f6407a8d490d72228478c8eb7111233dca62943310aa173404483b10ebe21542e68ed904d207543548f4f05e50ec606b867f0a2e215c7ec8523016e03d46a486b91d6e531442a85cd011222844448c810abe3c6467b94330afe0ec4232803e8763024406294ba81eb19fc28b8fd90a46215c05b80f50ea60ec465694c50f2a222c38e885518623a821d8c67f0a2e03d43a98fd910ae02dc28880c50761144633f85170a4603d428880190a2e1d4c42b94890b3914463a98fd910ae1442202c0d70cfe145c3a98857080a144655a865d02f6227c80b44058ea6215c00c869104262f5c12189c513da4b3c28887ff03e209da07ac0d70cfe02dc07a889f0e2503d606b80f500da3adcaad40f58a4619fc28b8857016e531407a80890b9a192207ac5230cfe02dca6280f5080a22244378362880b19fc07a85170a4602dca62939b261e01c442b86f31db216ac00c86510ebe380c728879b0d2e1aa435584ef007e4b6c86792cd0fb6289c0fd889b080a33ca328c67f0a2e02dca6288570de63b6400c94d50abe220c42b86271ca2119435483b68a47535406b867f0a2e215c2ac83070ea61f4c1618a72860f0c1c32885230a7525e62758f16860f16243ff956f011e25e4183467f8cfe227c741440b830a0afc1af840a8cff227c0794309820a3db2079c67f016e22243129309061203ca6fbc6131721361e44f868e99470bac1264c6592a644c240cc7dd1031183e3928b2f1626406c212860e98a70c943928425091637941ed93dd046e38fc3328b1e988708b49344c2d980641542624967864a10944b34c2397b60f6c6218a1c981322847b78ba297d3172c30189c4941f1db434847c996921f2457d477d8efa18ea47ec5cb10a6213ca918893052e1f6c2628c0319f122ae7fa8bba913b40643338c0911f91f1e3d283dd1ce51e1657c820315f51dc65828aff1306) (ReplayFast.packedGroup 6 0x2db45748b7e85bf2c0458291791621048e58f86651635043e8148b608187004487887b90f6e1ebc3cd86e90186043c30f861302462eec5d48b8f173a52e434c91c5145634746d041238c56189c76585a9024622b40fb8c5505be122c5af87dd1606109463845a9970e27345c041238eda048c2d48b9116061cdc06d8b348b53105c765848b070e074423783c5261a21ec50e8949085a23b2091c0e90b52048c5818aff161212d4582412381b61cdc5d08b9116e61f7409183251832135c2c9936112ad16f6aa08b8e8917122c34c8c39166d122ea928a2b1a3a146a0bbc18102ee1a6a1dcc62b161900a658f802917410cee7658ba928862c448a78b9c821f0ee408787b70022030c3dd90f10f721ebc3cd848b0c3e074445685a904060cec5d08b8716a202849868a1d1cf239f41c48a47161116a659b901b20ea2cca19dc33b0fba18ac30980e88677187c4498a2b14523784650833b064a30521dcc5a90c56189c30f8417021e030c00890f10f6e1ebc456861303a20ee43dd87b90f5e1ba49868ee508e23eac18e914905ba50043cc45a98c4e187c08780110f7643c43dc87b70f5e105c45685a903a221c473c45a9915a3bfc0c085a910e211ca2d4c31d0126023c2d48aa90c261ad21dcd59128c24a1ca69878527ee2cb45a681ed8cca38ea087c7b70f361ebc00880c3021e187c0f643b1a38a135c70641f58c1e2cea0f6c1f703da122c0fa83b120361f741928aa715c6299459182931b4d0ec60fa95070526314c30741f592c62d84814950683db07d4a9693b520be1f742128b5d162e2d6c81480a1046e231c50e84fb2af9043e3d787b7018600443cd862303da125c0fb810f03eb54b417993b50fba417c2128b5d151e293458b85bd205202842198325046e37fc94188c7143a1b8c370856d1cfa378445b85e301563baa087c7af0f6e030c31181f700221e6c1dc87af0f6e030c24586230f36004408781ed09660cfc38c86e910b22b2442a80890ba20a5c1e281f483ef29b45578aeb178a18ac59f8b0d23fa18120f6c79b0f5e1edc00880c321e2188c087876b0dd23eac38f81ef03da0ec424581f714da2abc575862b167e2c34302cb69293a2e2a0fbc7af0f6e030c878879b0022188c08786e90ed63eac38f81ef03da0ec424581f710b221542e883c5185a3b922e8c87b142e31ac47e43b1882e1d2c57a41f78f361ebc3db80110771043e9b5810f296e433ca14887b03ee4ddc50b87dd0761173e5918b651f1e2d422decb610b5e2d7228dd4ab0bf635f40828afe8a1b08640fc42c796ca2d7c57e8b1713d62d6a0bfcab91e660222061c17f0dd2030c19b91370f7244848cb80110f6e1ebc3cd82c71de6187c286905f0a36149634c842516bd146e28691fd05be1f74a928a2b145228b468e8ca11c862b146de833a8a1b03a41dcc2df0fba224c5148a2d1942390c19d8dbd0daa2d840508b5c86772cac58d80a1163d0b7e5dd8b65170e4ddc2ae92b2858f0cdc3748297043207d677293cf153905fe37480c3066e44dc3dc919721e21ebc1be8e7b1fd207d2061c61f0f6e00443d7879b0dd2030c0bf86130c4e043c31582c682ff0e0410f862b1d3d030e3dc932b06fa030c3dd90f10f5e04bc3b6871506d205fc4568e78858f433c71081f70cca4ddc5d28b1f169a2d843ee8f0885274ddc5c341f790f2541c50e8a2312c63784467948f0fba35145a840c3a1e2213406185bd030e21a41b140c3909a212c00890f10f721edc3d7879b10d247e438c8dd1109a3fa479880c3265607d64568188839f2d645ce8d391621062623a86b908dd030e42c90cf021e062434b81cf0b26030c42c862b01d1073e43086d68313216442683a50e1a28ac51483c51a3a328477893ef245e2b12087cbbb2a76378c45540c381862d442ae929516c903a66a08ba481871f7450840b98a6a071a052c3b90f2900463db80b90f761ebc3cd943d0312004405280e90b821874310938d1786043c0e2803f058e2d045e38ab314e22bbc5ab8bb917362df4587924f0fba135c50e8a171a3a377463590211f961ccc6888ec91a66078c06141c5a87a375a087c7bb017203a408785c1014a062400886e9038a022442e8f36838b217455c41b3a1ba0bdc77b40e9814a06245c68b9b0f361ebc3db90f102c202e40c4801101d200d45e185ad178e29c45778b5717721f7411e81b3112228ac5148a2d1a3a3284721874d1a2642cc5fa89a1101a136c2cc41b395de29c435186a11d0235a461440e983121ebc0748bc2814b1eeca1e90f10b8e522435380a50cb214dc0a6c14d011103a60088189177202e40c480e882a728f47aa836281d32d5c19694d0814b0624008815301721ebc3058611014903268e58608814b00647ae8691278d00463d7818901721ba406480e90a6a1e2c3c380a5002206cc2e3885b1e6e1a0c9e341b38022091c00c8ac1109a07e410c8213278d029607487870a6a0294064801903121eeca1e80b921e21ee43db87af0dd2071435592d11096214c2e38ac1048607ac0d98c3d1a9a14343a241b38eaa16a436b88b10c5e4a949e340e9819200543d781890f7650f405c86e9291203a40d98799237a40240fb81cf01221aa432d89f1282a4d749e341cf803200447a98ac0836703243fb9345002103a61498118814b03243dd943d21e21ba42e0938d014a)) (q (ReplayFast.packedGroup 6 0x4b0247ec66b1dbd23b644e8bb49163466c59248ab864a32c4670489d977e22740338ccb0c3e00ac5c480b7167a2e8c19285af11562c2c06d9177134e26c4475894f1bda1bf45d648ab8c562efa44ecbbf085a2274450c62b161522765df8ccb00562cf41e8861f17124564412c613172d1abe0e588af104a16946e746ad8d5a1abc01f48998fe6334c3a44803906e27f4401486f915e1fcc8c287f3007e0c4441b46b78d461ada416c8af265611bc23681d10fbf0c5c03847cf91ae2bc4104870a8a9333d43f3915e808b016c2a88549093e3f3c0224195832a07023b5c7e718cd1bfe3ae89208d731a7c21488948823074c4578bfc858b1bfc8974215913e2b82033c2c516aa1ae410a8761162a10445a283010c3e2d243af8b470ea62d3c25390cf16a61dac5ac889f14820f1422689751cea019c383870325021e6c70140678822433c5a286b9042a1d8458a82c516aa0c0430f8b490ebe2d1c3a98b4f094e2d4c3b58b59113e29041e2844d12ea39f4033926a8ed70b145aa86b9042a187c5a4875f168e1d4c5a784a700ce2262208c2150822187c5a486b90ebe2d1c3a98b4f094e0b145aa8067108216bc28e8b4d01ee2d62208c61f16921ae410a875f168e1d4c5a782c516aa019c5a98bcf0821085635c8857042a1dac3e78c9a8ed7187c3b58b488f9f22b410ac6130c3e2d243158afb169650c49c382c50f9e2d645a28b5500ce1ae45248ac71516433c10a8421169e1b9c90747cf8c562bec30f8b49113e189c5a992bb14822d3c4a68f8b16591f2644f8872858b189c31580d716b2187c5a480670d722bec0158613165a2d2c9c38d831362253c16287c9026252dc47642c58d7200ac596806715f6187c5a486131696360c73e8a1d1362253c06b8b590f9e2d14a5b8be710fe07ec16247cf8c262d2c45486b900561d6430f87cf1691108e21181bb08a5176e79c808880cf019c30f8b488823407c5ac40678c4e019a10acb450d72215c5248ac715161c541428f5b22862f443ed89e50225019e03382150fbe2d6210acb4700ce22b435c882d06fa020c5a784a710ae33b458a862b15f6010c01585d30c264e1c5a58b5514922b1c545866524fa2d340fe8b53042a04148c080ff08221bbc1918c34882325b4807916322cd08565a78afb0ba609b427181fb042a04142088863078a032c6af40678c261ae4416802b0cc2215c03383810ec233b431586bf113e012c7bf8b591aca19945a6843d09c61bbc6df8d7f1869019e5a38b4b0ba62d1435c882d00562d5442b8b150602019c3a986e70c563d7457d80430bb621bc574825d03f608b461e8f2b0e3d21be35c8b150ea618ac57d80431262265428284cd19d5176e35c8857105a00ac5aa8b45162a1d4c3158afb020e240402185db136d21a60898bd0820f010c373892f15da3e845744067962a2d2c2e99387168a1ae4416802b16aa29245638a8b169e129c033889f16b219bc336927d03fa1d0c60d8e430f1e1c0cab98bf511ae1f945e8911b0d461c540838dc9145d1d0e50f8a2d22561d0a033cb4f162a2d2c3158afb020a20b44378b4b0ba64e1c25386b90c562bec02180ff00562d545248ac71516218c0b9886913722274574892b13ae1e3c0338706913b2d2c5638a8b1e86468a437c6610cda198c5ac8b4d23d603d2434c043125e264c5748da91faa165c8d140ff81fe033c431c5e124e20492416c5d30ed71ae4596876b0ea61d843af8613270e18ac3e4476b905a189c315876b168a22b43e7cb2d15f6036c2d685f10ba64a1c0828b470d72215c78c8b150f9e010c3738f451e191dae3158afb0c4e2d1c596958f16b2227c94381051b2a0f143b548618d4232fa3c2cd83180a280a35cc6270c56184c3c28b4515f62d1c30f8b4900962d4428b8b4d0b5e1ae45a5943109ae11242fe8b15136a26f4a368cd1120a256c5968d151cce036c223919c8f0b2d1c30f8b490a2e2d342d786b916a221845aa80d716b21994309862b169650c426b85fd136a31cc6dd84970f0921863158b51168e184c5a584d70c3e2d2428b8b4d0b5e1ae457d804b1b1e21844da876d0ba20e1ca368cd120ee2cb40fd801a90c32d1c57d8b151696135c11b88319b1e26e43ee9058905b184c5a5480d8dd602223ffc59d1e3647aa35cc61f16a2145c5a68b4f0d722d223efd01f16a51ae63098b4b0c4e2d1c34c86db182226ac33287dd0d722d623e9cf73214d1ca6421872906e5168e10085a3059915ee2bd82cf1d011f2e2cb85088f2b35fc1b3478f8f4208147f847859f3e2d4a03ec5af0c7618e42b9814100fa14823b5ca4116a51d2e10e8ea28bcf179c10c80ea8e870a145fb871588523aba142c7e5084e224a0f4c28503d1018e639806322ed1b5619580d50699168e42088450b451ae606b8b548d6b249c11f449fa01e1c143818201093d1a4687884ae82df1b6c0b746838fbe177a129c05b04a5188ea1d8c828c1f036444e451b8be2146a302c32520e5174600c8a0e8b8b0064348435d8b8e0d72171c2e31059170e70c833e8a1b0ce4286415d82ba172a07bcd5d01e903ae2e180f6811303ac044414b829602220a8c1510111038e071808881cb0394044415782ae022205ec0bd0111031e063808881ef171404440a98152022200bc01701ed056e00b815a822b005c08a4015802a056a245cbc51656) (ReplayFast.packedGroup 6 0x341c0b48bd90aa254dc193905318ea33441e8834b004202b446f88d7123e24f4483885f0c662f6c70781db02860832319cb8b077335dc1dc41439af205a420f8343072e09449b58f93208225c403d87e518d6050c319889690bf32845ec8d790aa2257c20f8d0702d20c9c8298c7507a23344a9b834b0042237c48f88d70c1a31340ed8079041a03843ce8aaf10be2e6263acc7515a62bbc04c809b0c1a189456b8abb020a36746d74c838c6a26ea640c75d241531d66508c751c21038637e80e098eb3284332924f00ea01cc027895f19a20f44193842d069654dc68380d50bae050c4dd890d189e424a638c06f00d61a52633cd9d1dd5314e91587229873466401f457790a632942e545718ae215dc31c4c358dbe0ccc4754ac59186236c48688bb08f645a20b8c16d02e204a24f2cc9d1c7921a654f905f211e279452e8adb10d128ee5af8a3b158914964488525112530c62318b071b8e2e4a616cb6d162254b45ce8893020a28ac2be8de117522ad66d28ab4980b552c3f484271cd52ff63d392212a192fde0de83df13552f9e231855d0d323a745d4451d90f2356450b897b0c761e7443c8a1718d6287473e8891112a0b6c3f1819917a2266c28e85410942148228ec51d0bc602b48074bd787722e2c5d281ed17312d5669580a096a71a645cb45258a4a417a074d1fd01d12d4678e8b80969f1ba43f087b714f61c6c72087969697172c42a4a5f8dd21f843db8f730e36370425e84b3012646f452f4b498a2e138c61a4b47867e2152410c8211afd2d1663a8fd4962b019c1e8908895f7072c25b4ab78396373a534c1ad0029297e3c987970b1214e251dc69916c1273e3328699050d26ce4e7881491430eec82a8a9d05d61d1a406ce65007d20264568ca88c8b024c9d9453d820e255a284c64509bd0c265b88b9d17022f3c5c942d181120d8a107c9a71a32461a051cbbd0c560b445e093ed0a12187c5c4830901462c9431386131efe2eb421e8d51041d044e38a8c590205028e28493ed10ae0c240978b671616187c5c482d117822b9c5348aab0fc61f94a7081131bc214f44b98971194231ac2568d131aa62024051956890131a7c0808ba320962ad229ec50927da215c184812f16ce1f943f18aab14d22b9c1688bc11616187c5c494e1022637849818e7d0602108c92a8fc3258a019cab480b70f4619b45d192b3004e1a645bc8617172d044e18089750226108c5e843098c3e2e2458582d117821f8c3f293ed10ae2cf406d853d0cca2e8c05b80672a560c245b3880927a6495a404c8ad19524f9a184c32701b635dc92b8cd112e60c2229ecb0b167a14f4128861f17124fb43ed86270c262e5ca2b93991b063e244d384cd136514f630f8b891616036c1688bc127da14f451d8b67115a189c0418bad0c26083a29ecb2505a22f045738a6915560e1c8388b66861320243d187a5156e3f0c0dd956885a3187c315889f161603d45d18b890b5e14f45b393ed10ae184c5cb86990c4e0b44676830916790b465cb880d056e0b42406d3e70d1e515a29ec0f517464fb442b850914b614f41c48b3d1616187c5c488250b5e1a6471d82d10cc22772403ca5f230d1426403861f0a11201e45080f5174616d44124509971214243158b0b27da1d4c5d6875f16f21d8459288a123362cf415b832d00cd14265c493ed0ea62eb43af8761114203d43158bbd155629a45738ba3164a2de458584a70a12275c63989bb0f1e178436e86df019e22ec2ee80d90cc6236a284d3ed0ec22c943af8b790c562c2c0218753175a129c45080f517462ef442b892b131e14242828807099a260c36c880c91434fb43a98b15175a4f4c57d8761177a2f043f287e30c3e2e2445080b700ce2de45928ae714d22aac4128b2d894e490c2d6866d0cde2cb450e8e7513da1e3c46b4b2d8b5a30a48598e8113da3e0c35193b6962b4fb43a98afb17822eb45de8ba30c26187c5c48665041d2bee3af93ec95eb227c0094aed87a23382571c7531f090a6e42c86ef1db235fc0ea853709d60a6c76b4ae18fda1e4a387c3650e1e0da2406c7db10163dac3a7470f90a21c3c6bf45ed9d4a101c2f646938dda20322f6c6931d4a32b411085ed06ce2b564288d7f09721c822f6cea504421a4c65685ed0e424b4c4064ac98de6215255ccaa116812ad605b806695432ad45898ab915412b063328bce95732be455c861f16652ae659786271662041402188570ba616b41798c91166e02dc0338dad264a255c4ac8de10db224bc48b8a2b0bfa224c26687db0e9e1d1411687591b962cfa55acb1316762be4597862716621124550c61316692a2e6bf8854950353849f69523145637846ee8bb51c4a2c92539c6650a3929966f08c1494a719ac46d4a35963a28d45cc4a4f8f3a48ba030c69700c129260e5803e948f19946594a33864228bc049808f048e0edc52984871f5528be7ce8320944f072c237847307fa0c72013c665004d28466768f5d18b5283e58280db170527c63098b4093db39d473e87030bc2033c88d49eb9b7a273e70391c480c7199403149cd90ee17724e2c4292b4126ae916887c91db3e9c2ee832f066226b445a899320b922765df861f177e2e2444e8517174619944d588ed175a184c3138b9718222de24dbc627026126ae5df889d2772145c5d186991049268645783190b4e)))) (q (q (q (ReplayFast.packedGroup 6 0x2bcc377822b045a1064495897f18ea2b1c1e08c37026a147c3c98f1308aa053c42d8adb15ae16d434c864088ab3c4c0a781aa8833081c04e809904b108ae094822798c233520f7cac30dde094403b807500e6014c027805114f61064aaf8227045650cc0f781eb058211545708aea88ab0ea457981290dde027404f879d15de215c3a3858d0fb61fe4408800f13f627e4816814315960984563441983f60ea45798ac3013a026c20c8acb07b61154932897488fb1ebc42f441984a229ec5618129083211f47fe8aea88fb2b0c1288a7b08320ea457981290dde027404f8aef10ae3eac5718fa903de1e6c3a3858d0fb61fe4007881313f232840a1887b158e0f1413044198e32217c57788570dde094423e8bed0f2e10642e08627280110665a3841888fb1bbc3c987970fee370220cc203158d0ea620c8adf0dde04a43db83a91ea20a747518cfc853b1f8414e8f510f6e1c6c7b98a5f0aaa5004752955a853b0a7423e43a984a204a420c8adf0dde1edc38d87e115862d3c53d8f2d0f261e5c3f687f90aaa01e401f8ac70cf21aac2e183a91e1d10665778215083110be09486ef013a02644ba8977125a390c12e8c8d21bd10660948aef10ae407c565841915d61be43778251013a027c5618a05125624bc4968cd112ee27ec5448d4b102e437c56383c50f361f6c78a888b0e8a1e445ff89c68833035c577436d99122b3a15ac2b51d4504a6577875f159e1d64575805100a601cc03a8077009e3134aaf825102522b0c502892b126224b4668899513f62a542538ad3193a2bcc7bc8acb15122bd4563412995de1d7c567875915d60144029807300ea01dc0278c4d2abe027404c809f025208b412e8931125a26544fd8a95094e2b4c1b6842f15e50db644f87fe82532bbc3af8acf0eb22bac3778099013e04a4498892d132a27ec28384cd203a1f6c86f412995de1d7c3ac8aeb18c20144029807300ea01dc0278c4d2abe027404c825d1ffe0db420c81fb02520d9a20cc75f0eb22bac20c899113f632745798cad913e290264ec09d013e10ba20cc337158e2b3c3778099013e2a542838701099a40743ed8eac86db1d7c567875915d60f141b68337158e1064644ca95094e31a630f8ad288330f144c789971942233c20c8acb08023b3c5794419813a026c20c844a86db1d7c0fd875915d6027404c809b02520d941be838310da2b2c55d8c69132e2414467812706da112a634cacf0dde027404c809f152a141c25384cd15a640743ff87db1d9a2bca094cacf0dde027404c809b013e032c6448a950a0e129c38084cd15a6407431287db1576204463481289913032c04c809b131e265c639890502522aec0778ad3094e384c2f04c6190ae2bba626c75315dd071e42a85cb091e13bc2c28a7d038d294e350869d1721247e2f784971cad1b463748d2c8c6b35fc04645c98dde40522d4c1cb0da238049e242d386f63afa05ac3791a1500066688ca107a221f405a8a19064e31d4692802319420f4443e924f0aa20ee44dd82ad11be24f44af8cd10696175c33882d30c6a00044e440b59a4a328492782ad07a221f42a88023016a31d46688a9114323912169cd251942493c15683d110fa15440118c750b52294a106c1330c5201320edc1d31d7e167c4fe883d0b021722070ce010f2502d666883d11c1e02d44af8ca107a220148b2887d249e154463a866b0046237c49e82d30c6a247c19389bb00f2038205acca1100a493c3ce916507a221f44af8d2500f202d40b491bb05a6076c8b78938816b008c650924f0f3a0f4443e855122ca31d44af83271186237c1dc890d123e24f44dd820d05a602d40ed94ac8b5332841e8887d0cd6493c2a88c7512be0c9c2d48c4c85a70f4419383a123760b4c8204c4d877226ea5e9cb850cca2e7a576c6db172526de5598a7117a5247641a88370e8e1d142cf85a703e248d244bca91173d18ce3b4920a8b5318d42dd81db23750ee6156891d01c1050e30f81430b52145c42b8343115a0ee43198b850c4e3c643a986e70c2628ca319c3b90286334465083430df24b8c5c5862b136e32221dcc1430b52145c650889725c6334431988ad064e0f447f287590771225e0a185a90a2e334431988ad010618ac5768b068c670f441938387071231341a58c8903f6036c64e8b068287050c66883d1064e2d741a580db0c562bf22d4c143194221d42d4810f1c2116a62d48cd107a218cc3158897070e31340fd8c8918c232763a986e71a9a189c61e80191e4d32261e88327069631341a18a911f6e4e7a44bcca10b5218cc45683d1010631849718c8b19420f445c582df14da2abc332889710fd31866509179170918ce66886328b5333442d48633970618ac5768b048b5318cc0a18cd106860e5c6308b5d170a16a46268b89190707ec77345a9a852202442c862b0b51318665083d122f118ce65083d10c662e1c8bc8ba0912f1e9c3d48c7512be33441e883271ee20b3436e86fd1ef6272481592c28c670c9c36d89bb05bf184c765414392be32841938bd9083e35e43cd95371a0e09fc0a186330df2227416f885f0c3e2e1c28b86db19062e0a16fccd107a20c9c2e98d7705be145c42fc6ef15c10b7e65083d110ea18ac16f4633828620146508d7912be107c683816917b21544193905318ea33446308e44828732846bc895f083e) (ReplayFast.packedGroup 6 0xc450d4a01809e439a4e3c04f1e5d26ce0188fb8932f00c4807497d809e00c47da4671809e19c247bc031009e23da460c0311181001e0188006917b00c445e48b7806222da45dc031117522d601888b4926700c40278bd091cf00c402788e691f7013c0188e80918b00c402788c491bb00c402788dc810300c402780809187013c46148df809e237a02ec04f00b9236e02788da91af013c5fa48b3809e235a434c0311165217e0278c24803f216442b861f003d204e6ef8e389023013c01884db0d32199444a82db0d7223144ce88111a36137c2848e9b1369204602780310db61a6433284d917fa14846ac86390f5225f4510956084c30fac13047958b6a3eba33fc687192e4b9a320c32d16ad170e5ab8bb917621b6c711458d9eee29e2052c7630dde0292225c379089514961f5922285630b74158451d809e21f468991508a0b006496f447b873e0e9c0b38c4082a7013c01886650b5e1e7428e403788ea0af473c40359afe054a018c031156500ce6cc9178806300c43138a928063187c018862b14fd00c63098a9b152e16b4018803708f62a3c0198aa3094e1414292898c80672a5c3098a9b006a2a9c42b8753006604bc543447b89f2046c025861315362a5c2d68035154e215c221847b15461d4c0198a8707ce3dd45578a83020e26e486a40338b5a00c401980db024a23ec292cd1921a911ee3098a9b152e00c401b84a70a0a263468c847a8a0f036c86045038e3e1c8c42886ed0dd61f447aa83668257087c1bc83190ed228f413e82750a063ecc2259503009604ac684450386f21da410f831904fa28f499583ff0f8630fc39186eb26ca12f4072804a806b2acc01a86131535123645486e901863e7c41a859f1b821e4201ac507153e16d42468725006a00c4019803715661a6430089b91326308466d87310e662a8c36c87db1556030c38d84970fba2abc45488350b26169c2818a928a0f2acc3929090891b00d401b8ab30a0e2a8c2468cda8a0f2acc3b28aaf006a00dc3ee8733091b27a448b847b0c3e2a5a23dc5f114ad106623d8f62871718ec1cc889486db0a5c1478151028e14b4038420f980e0424107428b974a035c5d341299d96043c3328b91160a044c434409f884a54b451f8b6281374b5454c40998dde1d14a828c85153101de13d827d04864bca03ac28b021e2f6c5e940738a4a02dc7ad40538e3e121c61e40518cda3d92027caef0132013c8488ada809f0db408d809f15e601cc03a805100ee013c02980991f62026c56b8aef02522afc34c861f0c4e2b4c567804b0cca135c6088d1b15be036ca368ac286db0e2c577409f95de027c56d867f06d9027e04f8aee86db2bbc04c851715b6027e06b8aeb01362b5c039807500a201dc0278053013210647d8409d884a12d204ccaef02522afc2468ac300562bac3b0809915e6027403b807500e6014c027809f00a218ac3138f7f2abe1e741b68a01102d1236577861f01362b5c04c8af315de2b4c2468adb016e2b1c1e8842d22b20e2a246c09b15ae02645798aef0cca38ec1c5c62b1575026e3098aee813304a455f8aef0ec2215c3e48129157e2bbc04e809901360e041c5838715862aec5658425064a114c4ba88ff1bc238dc56b860d294a2b4a17dc84f05f511562f685ef098212e4872879488971dbc10f836110a234fc6bf442f829601c21d4c76919c908ae929821101d504a6577822b15e6035c57583a9159604a4039807500a201dc02780531f621f7421790df15be27dc6358e3d1b0e2b1a1d4c07300ea014403b804f00a608ac1d48af2885f01cc03a805100ee013c02981291f6208ac57980d715d61f7486f8ad113f510663ee809d013e26ca1d4d01f2ad108ae1158aeb00e601d40288077009e014c0948fb1013a027c20c89fb0fba205212cc0db1a8508ae094809b04562b0c12c8acf07524dbc30d860d15762b4c28b80db15b6350c93891768753265c49983a884b301cc03a805100ee013c02981291f62026404d862d0c2e2aec56b8105046e319a115c07300ea014403b804f00a604a47d8822b1596189c5678237085e01cc03a805100ee013c02981291f62027404c925910b2282c4cb8ae712663b9c0fd8258885f01cc03a805100ee013c02981291f62557c36d8237159e184c56b8a0b09ae349c4c6422b845625d420cc92d075301cc03a805100ee013c02981292a923ec2094c07700ea01cc029804f00a204a4ab441efa456088a0c1c401285504a609481ef0752060c57743a995de07bc0158aeb10ae2b2c217822b884a4e0a113c857193507be1d48af3013a01dc03a807300a6013c04f8051044e2bac0f7955f0f3a205c56181ef13f624b486d41ef98c208ac577822715d607bc1d48af302521bbc04e809f08321c743ed879b00222b6c40989f919420284634441983de04a4377871d002206ac3cc422b82521bbc12881d9045607cc3a3422b83de04a43778f24844f089c63081290dde094466a81d903e5089e3f68ac307522bcc09486ef00ee01d40398053009e014423e955f08aa08ac2258419045a089a225c3c5013a026c495892f18ea25dc5638cf917f6105c1f7844b15951156028805300e601d403b804f025211f4aaf83a915e6213423c8cd5186e1234116833f08322b1c000892a84570144029807300ea01dc027812908fa557c3f68ac30752)) (q (ReplayFast.packedGroup 6 0x97477482a5004d0bf630f809d0c4e07ac31587fd0686007c22188591d96215c56d83a50aba118411b883114b22e445b88b99160619943ee80430a3a39f44968de11bba45dc053825d1c4a1ccc06c82fd05ee271a28ec9fb143a28ac842887d17ba14740b6c16d01b21a0a1d2c85710b2007c0f586270c562b6c1d2868d972a2e64292c7dd0e510e9642b8859003e07ac30f809d0c4e18ac4568ecb0a363474515837d112a0e9420b8e7b07d64e8499d846c89e7270c50e8a2b0c7618e479d8aba83d71ff430f862710b2007c7658857109a212489b81eb172a15745bb82931756129c6dd89a71a3218ac28d41eb9092213489b87fd0c3e0274313837d003e2164765885710ca18ac02581eb17c62b644db84f30a3604144da89bd1a3a275c639895b1456149413c81fb20261a341f58067085a351c95a872711351a36424884d226e007c346939d019645dc5cf4525813a0df4456861f10ae21341169237256a093c292806683d70df44568319190e09f40f59503049e0e4417688e28ffb187c04e8627003e21647658857109a21245c38b8116a22dbc26b87cd226e23645c280670db628223e6c8570c3e2e1c42c801f02df3b2c315816e82eb0aa46f08a8e813b189c04e410f916a22ca04ec859003e215c315809d172a2e849da8d17161102763158859003e187c7658857021e05d411b809d16e22d6c5b98aff084a1a648be8dd50a3505d642c801f162e10945f9409d90b2187c00f8ecb0c56043c0b7809d14b22e445818b5f00861094307831f1732035c5ce866502ea2e4c36d84a7298223b45fe88b282eb216400f8b9101ae2e743328b5f084a187c765885710921d9490788930fb612345cb409d95e62bf404e8b0482df2c6c5808b8115e62dba087c62b10b2007c30f825115d6043c0b7842502ea2e0c383ca77192105d6212801f184a109442c801f0c3e3b2c0ba8343064a30348ac833b1c620f1434c82ad995a2e8a0bac10504a2216400f8ecb109a2bc452e8b9f16e62cdc36d84d707024e749928d8f21d6019c4da823b056e465c4eb8c7319422ea429f8175094e3114156870282df3b2c51d8a4d16c22d6c5ae8b63136a26e434c84d7094e1b6c0b789d718e6264c6088a4b0e061c1c11d90cb0cce0ab61568ab2821f2bac315801f0c3e213442491370f9a2d8457e8b5d165e1a6471d87fd0cc2043c9378b668f9b2124426913715d618ac30f801f10b210943e6833b13a630bc57c8a43160930be2128105181a324459b49d394aa2c042ad8b328f9b2124426913715d618ac42c801f0c3e3b2c44f8d870f9a274c1e28b89185310947de9159184b2c1425a8afe95d709443158859003e187c426884917022c0c5af8b71184a2e4c89b8b3501b62bac4e98b96984b2e445af8b8114b23b2c25386db184a035c5ce8665152648342ee8bfd2536366c3d48e7d065e28742568ab2984b1b6c5af842517222e0452c8ecb17321f744498a2b145228b473a8e7d1bba23bc00e8e4326d223cc66c4a8394ba2a0c5cf4bff8cda2fd647d88b297db109418fc7dd17da2c7411b8819063e224a5f6cbed0fba08dc75493051bea28ac6f08ddd1c492fce58e8bed963e2c6425a8b1a97cf2eec5ce952d17522dfc25a8b8e97a32b7c5954b4f972e2cb6592907f1615126624c9186964708dc00f88571ade2bcc5828b070d3205ba579c4d7046e04146c790eb137a210c8a94af1884a345a4f4c6db046e35bc26b8d9f13c627a44eb891719d2363c57e8b05084a30142d5481f864a207c57f8b0715ee135c36d9580903f0c940828af10db6211c4dd895b136a0dcc40f823716312bc6590907f16e92bbe50090ea95d729645ce8ac716692b9e8fb8a9c95c328ac4218eba95bf2e745bf8b1120fe2d0a56dcb1d163e2c8c59382911631033610389d7194233448b5834d11b6033445d48319ade1a649828ba510622c12394c237112228ac6f08d1d1bba1cbc77487331082210c28d8a5916e22c0c6f291630e5210cc07e89de936f2f9c5f1404f809e26da1dcc04f07712b160278e44806300c40278ac493db00c44f640458062013c02240638062013c03147cf809e1f3a56bc031009e3faa569c04f00622cb2476c03111d91d0e018804f0e85127e0278031093d15ee02780310af500e601880388a47013c01885228c9300c4027864888cb013c01884648b57013c2d54253809e094a210c04f00621082479c031009e23ca568c04f15e1277e018804f13bd009e018804f004d2b3e018804f1c092b2e018804f21fd2b1e018804f20e12b0e018804f1e3d2afe018804f1df12aee0278f7c812b00c402780948ab7013c018855a87af013c01883d69003013c40041638062013c0b14ab3809e5262215c031009e10aa557c031009e30ca1e4c03107912aae0188c2e954f013c6144aa3809e4dfa54fc04f17e52a6e0278f58952f00c402793f0952b00c47f64a93809e00c47694a8f8062013c6fd40978062013c04b4a878062013c95c4a83809e4a2a4e5c04f139529fe0279150860b00c41824a5f8062013cab146a5809e00c43524a578062013cab04547809e00c42a34a3f8062013c7bd42a9809e00c41544a3d8062446a510c031009e3f1a09bc04f006204da4f9c031009e27ca1f4c04f07d116ee01885ba9437013c01890b6941700c402791a28adb00c42b64a05809e) (ReplayFast.packedGroup 6 0xa60438029115a2d82096c5d1025a0ed2014c62b010e110c11388a9174a07d45d087dd163e417c11b802907132b8444941f5844e2c7c04388a9174a0c0458281f51752110c0038a5d0ea6187c5c1862716e6010c083890112ee287c51690191a26417c2118145198e0a145fa431f94f64a72113c4430c4e089c2e8831f166e087c315804b07120ed610f876d07023dd483b43899dce2e8a18fc62b044e07d45d48a5d141e2b1a113c6270c4a012c0fa8ba9044e100c59b4227960a29742ad838883eb227c043c007044e2d8421281f5063e2e841da828b010e1f74309882b1126423ca578b36876b0c7c5d081f5160a089c5b0800717520ed45d2876510e6183459b8381163e11263098b910892186e3138b728c1b2c1452e855b158e2e443068a0e876b089c5b08ba9063e2e840fa8b05084a001c3ee8893145637846ee8e25163e20ac6378b36863f07d4582822716c2001c37387530106184c5c886270c3e2dcc5c18ecb063e2ea4617802b070228445d28b1f099a041c600431f8ea6229a0fac22703ea0ed45d041f5800e18b45358b1f044e2d842128a5d046e021c5d48649166e34bc30d86250eca0c7c5d240878e4a2d8458f828b01ae207c0438067056e07d21dac61b07690e263068b90844f189c30f8389044e2e821c4cb73174e001c65487250c560e241be925924ce2e943fe85cb1062207c0334831974e001c19b8d0f1745207e196842d00511ff65828b1f1d962bcc5c84389966e2dcc5d3800719522c7c582838920fe2e421c4c613174d089e5d3800719521d4c041822707122cdc1928b050ea61b9c58f80070c4e187c3098b73141e423c1908043045a3c323eac33722951f4e46884c101191f360828de11a3a38dc8c38b608917122c58845bd8b7a14823b8c0110fa51a4637486908e530ce456446838dde1fdc3cc44bb8de212ea115c853045516f64cd89328abb03bc1bf821f0e1d1496425838f01d5100e1b9946c87571ba43c8438f848639b215cc06b0f8a0ae461f4373843e0e0463b85eb0e1d0c1607886932aea01c217ecd7f18550b060518bbe854b1bac37680e4816b084405a4293a32e3992107c89d10f107ae32088ea83072494473415984323fca09dc28d00e1027645e890c80fb2cd42da8b36803f2bb45ca40078c4e215c04e8007142a407c9d180d7115a216400f861f1d96213403e86611d46100c443879b05820af40c1838f064a243c63f89171712048c61887710756036c2f14123915a0e240e99129006d01f642b809d000e285480f93a301ae028c4568859003e187c765913929aa277467b83c50f36019c943842d108e4a844a78b51167a18ac6708770800f216400f861f1d96048c0f5800704a201f4313862b17a20564192820f027619941828b90841f2dc45b981ed15fd056659a8b3115e62be209dc85710b2007c09181eb000e189c128862b0c3e01f45e880fd027608dc765815916062bfc40f84d7165a1d943ea87db0919056611b825110b2007c765815916e2347c65381fb1dce2d3a0acce3b15e62dca07ec23704a23b2c529815914b22e445b88b351606199434f832501b6010c78685df01fa28844d3413b84a21494537407d800e094431387cc800f048c04e8859003e187c0038b51171e2ccc58d88d900ce050c7b3400783d6048c04e8859003e187c7658857000e2e445d48b1f166e0e1c3138b7309ae01f42e8876d0c56012c58290771b1e07ec4da8cd1003501f63138b37173e04c40d08bd6800f189c0f5812310b2215c4248007166a2d0c59886990cca135c608850910ca2ce424b871b01862cf2003c123013a187c42c8857000e2e7458e838700fa17443b6862b00962c0c83b80db03f645dc63c801a80fb04c45f14007800e2dfc3328e3b0c562bfa003c699064a07ac091801f10b2187c76588571092135c3a68a4b266604ec4da86e319a2001c5d98bc11656030c3b6871d0c5607ec2de400798e632e44bf86990cca00048bb80a7041e037400388bd133a243403e41eb8246007c30f885910ae2e545d08b87052607ac59d425d97422e1c5ca829303d738ec8794123813a216400f861f1d96215c42686270ffa18ac12e82a50a3626d4639812317422eec58491771a72032c03383eb28b9048e30f862703d618ac3fe82a510b2007c765825d10ae146c4da8c7305fa0dcc58c8b2b02462c9460885dd0aba2c821b9c61f0c4e07ac31587fd054a216400f8ecb04ba215c28d89b518e632e44de895b05fa0dcc5828aff16222c2c3328b230bba157624b8f9e86e708dc082917d06e610d42198843065e0cc457742a585fa187c31381eb0c561ff400f88591d96215c5c88b9516e22c0c5ce8b1d0cca010c11b8b97054a07ec12d892b13ae31cc2ee8ffb092e1ca212ec2fd0c3e189c0f5862b0ffa007c42c8ecb10ae1574230825d02b31a640ac8b73060b2bcc582425d90b2007c52988570aba18ac5c88b1d0d3e0972152c09d10b2007c30f8ecb1dce39ec5c98c9f2535097611b885916e22c0c021801f17222964402809d06fa110c30f86830fb61fa45cb8831143a24b412d825d054a0c12418c859003e2e443328b711d962134424887910fa1e6c1e28791273a5004394cf9f17251a0e332809d0c3e21341d28a1d145621f44498bdd078a105c033945d25ae2f7a1d2c237008639f44968ddd04b6))) (q (q (ReplayFast.packedGroup 6 0x2eec06c802b024e00a42309187039e26d44dc8c73125e36ec3318a0b076a122a093c61f171e2c441838b2b0c2650ec190907d16fe010c5ce810510c603645798bbb01fe2ecc6368b4314ea02dc14d806728c2073c221832d2096485c3518959132e240c48981c1024d0c1e1e787610c560c8430f8b8f20fa001c309840117520aec05b835d0dde019c42a8403060e2db2201c32d16222e74082943b171e41f46d691b112a6256434b8c73122e53b4a458d8f099655546bf440196222e7408287610c3e001c8c389b518e6522c097952d19210f3e31583210c3e2e3c5d980071776145c36d80290b5e184c5ce951308c210047298ed5297106fe1e781be880300a45b68af11621068e2d780430c1e0cb42008421088e100c34f86b9037604040d18a30888f1a743f185951c46279437e8eac88431f941198de4880716bc49988fb11ce2b444c589830dba265c27080cf0805100634c91b085372c445bf8b2b00860c8430f802b17822f145b68b8f20fa2ecc53a80b70536019c5ce943b185a4c940fe811301fe1f944cb8932879f237448a433b8b3201744d243218c3e18ac58883cf016e019c19d8bc50c4e2dfc3098b9d08421d4c1908b6d000e10046d2853d16550f3e1e783210c262e745c7842108c24be45158d1d09be13347c487db0c5630b21e7c3212a590cee190952d084218ac588802b16862e3c1908b6d0c262e741e784210c5600ac309833a88430c8430986270c3e145c5f343218642187c5c74321864210843b28eb50c4e2dfc5dd800710122cac3099513088e11845ce874d135226e2210c00710122cac1908bbb0c26189c097862b15bd0c863098b9d0c4e2dfc00387530dce1124595861f025e18ac5c78b4306422c4419284208893001c40444478c3e184c5ce862716fe001c5c78517016e1d4c3738809025e18ac5958b4306422c449438421845a0414a1f44039d261782200cb11171e2e745b6952d04e22d0c19d83cfa2b202dc1e3806683e70b940f94339867232921b9c7c3079d0ab62538c7d1fe106966bf850f0d8a0694237428b9d8221f2138c21f0ec23dd46a683730a3204b2127c0d501ba043a113c8c10d6908560368c0f0a5e36dc993906883eb0dec3c6415f8802057c44540e5849e337c3f88792805303940338087163e00a45cf8a5d03ea0a2c5d4821516c211a41138b37040e0c9c232422783ea2e94201821583ea2e9410a8029173e187c5c18271166e184c1be802b0c4e3b2c5d08b730db648fa0fac2270c3e07d2113c21500522e7c3ce822683eb07d407280870c4e019c58f81b30c262e447658029173e2e0c5b9821501ca019c0438b1f14ba07f45698227855a2ea210ac0e500ce021c58f8029173e29741138ba90c56187c3098b051706189c5c88ecb16e608545d2879d03fa2b4c0d9c7e50365085601482150842187c31388ad0c560394043802b1ced10860438b1f00522e7c59b84211296306c3158b050c3e2e0c283861a8843089c5d480e500ce021c58f8029112d089e1138215878a03940338087163e00a45cf8b6108420a2c7c789751746252410a8a89166d10860438b1f16c2039423483c500522e7c5d4840d06be2e94201c62b08050d26103832506923a2c66887a9007109c6043862716e62c7c0148b9f0c56187c5828b830c263a148cd40e581ca021c014861f0c4e18ac6674179a78a167c2d28ab7007d03965d18029173e09c45d48087163e29741da8b6101ca0e0c582905f0c3e2e0c22380bb17223b2c8478179174a189c089835f08422dcc1ee83df198e0a145ff9242888f03940148087076a417c1c1827117522d845cf8b1f078a0d7c5d284038c2605e21afc79d060228e20bccb91010e2c7c0148b9f0056189c5d089e916e5039630f80e482b70f141fa8f8d1d850396014808717460cdc00380e5151a3ce43098e2e81cb00a40438ba3076a00541fa8b61163e001c1af862b160a480c1368b470dde11245d04015866e0d8c1b0896b183a173496b8179002a056c07243b5866e0df41f58e7b0c56187c28a427195ea2e8a066c8430dbe0332094c7e31265021e1da8761010e2d84094861f170600a45cf8007113e18ac31386131b6a2c145b98b91166e129c65a832504e10ed6094828b10ea187c5c180291742189c3098b7317221f7454140878252021c3308c0882530ed45d08307175200a45cf8403174a1e7430f8087076a2e843b08b830cde19b40038a5d16c218ac58286130c4e2e447658b73022607f404b87431c86203c3ed87e50251100e1da8ba10c3e2ea45c18029005618ac59b8b050c26189c5c88131181a2d821dacdf70c36187c5c185ad010e2ea40148b9f03422e943158b05000e22a43b98db5166e036c36d866d14ba13e425391cf026232d426d87a916c239f452f4087810e187c5c14087810e07d63158b04810f001c0438b37070207d45d4889f0f923bec4358df683eb186c0438b37000e07d45d288a91d2d0e1e972889283eb00a45cf861324862e42043c0db00522e7c0fa8b731cb226c44a7808717522e8c57a8cad00ce0f147154227a03e2e8a0fac0070eee07d45d48227070e296a113cb61044e269c4d88be5120a253c3098b9101b64674733844719c1089e6c18df683eb021c6c186171721021e00389b11cfa253c50e80871daa2d841ed8ce0810f00a45cf92391749) (ReplayFast.packedGroup 6 0x2c4c622816d840a009a0b1c0fd0172110c31381310286058c1cb80290cca16bc40288ad041e02848bc879b055e071c0e281f7148a2ce45988af916261e9c021816d14fd07de25181f7064a23bc47588e9108e28ac4ea89a71842256c0cf8263056d071637781c484c713f4674897d1bd507de53088e5158a153c7d341c7828600a40509179055e1e6c07e8665041e16bc05c86270262201445686d9038a553427e84a30db61b8c5308b75160e2c8456280270a9e152c5a241c5800e1d643f686131239058e01486650b5e189c4028067250e058c708887d0142291459c8b3115f22c4c1ea83d30f4e129c02188df1f4e44b44a186fd1256434a0b1d28700ce189c0038a1d1ad2378447787db24d21b641168727253213f20a1c62701fa174c05c8131115a001c28b80b70eb2184ca2b86ef0fda335423c8ab120124a3c61b40b98c4e174c0038263017222a4315861308c200a428b86ef0eb2322c3f68479071a2ac4133943d0d7a36fc99c40b98172098c31585d302c6145c05b86ef00ce4a1c867814312a628a41b78bdd038a080a0b1c0290c26118205cc26301fa189c43a85d316722cc459780b903ee4ac43ce86ef02c62a840e38067016e00a46058ac0838f4a9c72a81c58fb608b4967416381fa2ce443a85d3017207dc3ce82f3165e189c5988a450236184c59a8c550b5a490c0fe80b70cde19b403394b71f924a9c94a8cc514461f943518163119e025c22840b98c560aec3ed88a904c6189c2e9800715421dcc30984610052145c05b835d08f21bbc1c78ab1038e071405c82a3076d0aee1798b2f0ba6224c5158de10c562be43098461166a2ad401442638c5603f42e980070c2611840148517016e0aec0338ab9071a080c60988a910e503f630980fc84bb19942d789c3143a28ac12e40fd84c600a433285af0c4e174c28384690c5603f434c851b136a3474650897f145645e412ec3ab10f103f607e862b0ba6189c13180290a0e11a459a8b71163a2e545818325046e329c6418b9681fb174c31382630052141c234825d01f9141e00388090c56118212ec2630c4e174c234825c81fb189c58e862b172a174c07e868c84bb00a4313869904ba18ac537425d8c4e00a4332850f04ba1e14315850684bb174c43a825c8a1f2cc41488b3a8a0f2c0c57f82911611122e5ad8b5f05222d92131c6270ba6145c131861308d31b9c3a9800714650c8637386130641098e00388090ba602dc03385170c4e122c454862b0c26322c13187db08d1098e3738753000e4d747c4826300a5122e2e980b7000e202403386270022028c8828143167911a60398a2b145237840a18b2f166a369457c44618c6211845978b35185e2be2230c461160615fc57e44618cca036c3218e3b16bd11261938a87004a431452c4447805219942e98bd7088e287443c879d172638ec58344478cca16bc73e89491a3a100c61881530d322c0c58e82070035093634c81528497092c1268ca305da2faa207c6e91de60a5c944879305da0932201c0250042178a1f8d2d70d350f0653483c087cf25ec45c427187ce09c21e7d2110bb9004628b86e700210596056816502810eae157863b02ce1e6c31c85450a3e225444882db03321f6c2ba83ab2ad10e0e1c1801480730c9410389bb007108c65728f3a83032f7c1f5833725ae5172008c0b700221dc4a008ae281ef16bc6398ca1014e21e443e82af158903d65158a2d1cfa377472180f3846242140134087a40601ac7444061824e189c07b80f3010e187c221862b079e2ccc3098b350b5a3ef43158af900ce110c44f80d70cf2424407a8db129aa3a845f0817b0302018407386d7284e196a073c4e30dde1aa4355864f01cd01860308eb2879f227c7c080f501ae028c03384430c56184c0398a2b065a2c2c3e68b96810f03cc07b81270c4e021c03383c7064e110c31580d70c3e184c6e692bb014638f451589491bc2368c9b6408781ee03cc09386270c3e019c1e383270686110c3158087170a35ec4a28be50c26103a043c067010e03d40148327083e110c315882514c628ac3e68b0a810f019c30983cf00ce0f1c1a184430c56253458185ad010e42446148b08810f035c101889f14820c9c1a184430c56012c0038c1314260e3c8e092f304ee08b46f391130d2e021c33c835d1d650f3e30983c7064e107c221862b16022e049b6895312b237840828cd112be240c4ba8c911b2639bc66642b793fe2c62079c0f7024e189c315889f01ae0adc57a80f31b0e187c0518029167a10944498a2b1cfa2eb45bc8b0b1712129c06d8c5085bf184c58140f7824e189c07b8af5056e4ffc44f80f30c3e0b7c57a82b7167a361c30f8af5079e227c07980291e961e6c1f88b790c56227c20143f1913e03cc0148d870c560fc46ab440393064e8c5b38b0b1e3222c21e7c3cf16b90fc65b18b0707e2198471d440186e225440924321800e20243a9861f146503de093832101ee00a480f861f0c263b2c5cb862b12dd0f3e80f8b888643227c1908f8116cd0c863158b67165e2bf444f8a411d42187c7388b5d129a2d8a183c9b51a3a31cc5158dbb0bbe128456741278c4e049a14dc1510779073e514897f145639f433385df02ca18ea093c62b06422ecc5bf83071656187c5c7907d1622010c6368b430c262e74a1d8623020a2bcc07f84cf10c6)) (q (ReplayFast.packedGroup 6 0x306008801f0036174c04380a3013d021e45685171e3202dc003862b06fa0304043818903a21b040d2945d06a22d22060c3fd26560ffca1e852f298a21540738db7011e4f0c513409f8ba602dc033801b115a145c78c862b06fa007c313889d013e39d44a381fb010e0f146b4887a810f0da41b080871afd027e2e980b7013e019a008c6130021027e5158bdc80e721d460b8ad880672d5453140118c5600cc008862710ea174c03980291d9619941848699013e22546488a2b020a39f45838a0d26d101ce008801f0ba602dc0338073113a028c9538b6680e7174c05b80670c4e00cc00880c116c62bf45ad8a4d16be1e7411884a70b5a07f434b80cf00e628ac51489ed19422a9a067c01116c6189c5ad879d16be29342e980b700ce145c00f88750fb61f9404c8ad3162d03062e980b700ce0cb486785170066004400f862710ea03043ed905712a625cc5149255112a1a5c04c8af718322c7204cc0070ec24b3c10a809881830cb42e98073254e28ac3ce8de1160e38dc5c94033803e174c3158b0d16d247f40748b99016e0414033904b065a254c6f08bbd20ae28ac3ed80728023007c00d86270ba604b4060862b0066033c07480111779033e00d86270ea6174c7ae8007019d00ce00d862701821d4c2e9801f025a3d740038033019f07545a540338c4e03043a9801b0ba6007c0968f5d19d6014c0fd862b000e00cc5af8b7114b22c0c58e842515d2041c1808043126226b44ab8977145a26549818423028a01cc6908285209e009c35240338c4e18ac2e9801f006600a405b801100ce433c0518bdd14560cb41ac40338b5a189c00d80c10ea6174c00f812d1eba33ac33280330d32483c89a40c18c56174c28b80290cca16bc00d8627003e04b41a180c1162e2bf45ad8b65149a258c5b48043074a1472060c627003e006c2e9812d0a2e00a405c86650b5e1be40678b27161a2dec53680430c1e03dc4a9948f01822ef2067c5d30a2e00a4332801b0c4e007c0968a810182019c52383cb297a288c3ee88cf0b9d0306061840e817316bc2e980e9091602e45f68b9481731a6428d8c592a4900ce2e9801b0c4e3d7400f812d000e16bc332920f00e61f6c0518e4704920bac172809319f24ecc03390cf15c6298c3cd8a3516bd007e00d85d3000e00ac28b80290b5e199400f92590eca184c019920f00e61f6c2468b531aa500ce00d88a9003e1d9400388730ba6189c7ae92590c563a5c01586d9109e214437486eb006602e406080cf01f20d6c6ad40f9a5ae052c3e881f71e9a502a067c03f087e095435d814b0fa227f2060c08f05924d1c2d28513232e2a740a8850305664c1a05cc01b0056001c00f8613115249642e98517005219942d7862b1d2e189c03390cf058e32cc9498a1d0d32327c4774033803e1ba4428801b0056001c30987650ba6189c7ae92590a2e00a431580fb0182045c04781b101f2433c6488b96803f184c313801b005622a40038e970c56174c28b802901fa1e6c00f85af0cca00cc05c86f5038e05b404987f103ee20dc29c95568067007c2e9801b0056145c0148007115218ac74b86270c2600cc37b889d01f900ce00f86d90036001c2e9802b0a2e00a4332837d0b5e184c60f8a291152326c428862b1d2e2a3406587370f36033c0e28a1d044a00ca00fc5d3003600ac28b80290cca16bc00388a90c563a5c313887502c6326c1be861301fa1e6c44e80cf138628745159179078a07146af80cb030e420411289a706c239ec191806711d60e2c34c801e838b01bc18b882d038a105c72593c4830f4b5c1e288a90d360d4403381d1030e0e2c23a869710662aa20b1c163038f006c01586130ba6145c01486650b5e001c454862b1d2e189c43a80b901fa1e6c0b681f7038e019c86782c719664a4c50e86991bc252820fbc06f20cd071e19b85af000e3a5c2e99197153a25ac147940b0636032c41b90810fb6269c635807282c7006c01585d30a2e00a4332808f02c61f6c700820f142e31ac8e2882482c7174c00d802b0a2e00a400388a90c563a5c313816306fa184c18881c510761e6c07e41c58da6169453341638c26058c3138007003622a431585d30056145c0148e9701fa05b600d802b0c4e174c28b80290c5621c40678a1d145645e41e2816d08c6312a0b6c5af02da48fc36d801f276a298a0b6c5af14a22ddc5ad881116e1033e01486650b5e189c2e98e751cfa347468185df0bba30c450686fb0f52033c06c88ef065e2b2a0b1c5d3003600ac28b80290cca16bc00388a90c563a5c31380b901fa1e6c503883681fb19942d785d301421cdc50e8e751cfa34742ee8c31141a128425484a7019e036458c8a0516ed02e644e8b79175a35d45da401b8c5602e445680fd0c4e174c43a801b02c63c6428b89c115b24ac4309802917ae036c1928be30cca2c5414887c082c7006c07e85d302c6080c03380b70c26111a0b1c1630b5a27c459a416395f2189c5988b3f16721e745898a450ba62f3c3328029016e019c4f881b3159a050e0fe8ad28037050c01486650b5e189c07e80b90262058c50e8a171cea39f44a48de1038a05b400d8d81160d006e4218c6b0b5e201436d82b7033e081c4f9801b0d320b7a0b6c6650b5e100c59c8b3115f22c4c36f816d1ff5071633285af1cfa100c73a88ef11ca0c941978b3115f2) (ReplayFast.packedGroup 6 0x23645ae8425016e00a400380f717d2005631587071701003e03080110c3e2e1405b800716360c8c5c3831b1716003c4568b5d084a308c1af8b33078a03dc3138015017621b4164830904920bea007c0610022187c5c28b1b016e0c8c5c3831b17161e74377809b0fee1fe400780c7019a0cdc1da8b5d0b9a0c040ad40cd801e0184008861f163602dc18d8b8b0f3a2bd4599939f184601a45ae83c50352072c8938471063a189c0378c71281d031e30f806100220c8c5c3809b0ff21fdc0078b85163602dc18d8b8b0f3a1bbc15880c70b062ccc9cf8c2300d22d741e281a92185031e30f80b700c200441918b8706360ac40f9829701361fe43fb800f0fb62e1458d8b8b0f3a00a400385cb0c4e2e0417d89eb238a2d7451481a90396328476884b68137187c05b806100220c8c5c3831b0dde2c6c5c28af50052001c0638297051e0a540f982eb0e8e026c3af81c116de03343c89595023e172c2478b8109de162c36b81b90c562c0453b8043100d047e30f80b706360ac414a806100222c6c5c5879d0dde001c2c18b33273e308c0348b5d078a2d1c42a84e907662bec00740cd8a5214b430982fe818f0184008861f170a2c6c05b8323170e0c6c5c5879d0dde295457a80070f261e64abb855903564b545fd87d90ebe407414f82bd16de08b40638c23040e2d74034812307c62c04021811f04b6462438280cd1255031e03080110c3e02dc0038b33066e03dc60e82b70926031a18dc6ef000e1fb445487591bde1d1418d874686470184008861f16362e1452a80b700524f741918b5d084a30142d58daa86470184008861f170a068458d93dd14aa110c1da8627166618ac9cf8b6f064a0d2458083e307c2010c08f8651192624a40808c4912fa382a18dc1f325aa1e62184c6ef052a46640d581188177187c05b838301750abe1928d211eda11fc6f38a2b145234040f1894912fe18ec31c80b1032e120c45d890b02ca0abc0a042ff800e4a4427b42f383e63a441df42eb800e45b43a242e58b6a4aac2fd41438dee050a16fc993012901ce0398b32859302dc45242c79e1601c215dc327027a23bcabd42b787820eea159c06716ad0abe1ec834a854b17bc22a84c10e32556a151c6f7247907de500832b03ed02be057901084f30cac45d426790b61d12131c0011ecd09768d5847a844b0fac19b836706c60de4112402980522e9a12ac28f1d4509368de8fd2846323ec469854680170d9c1b1821f0015085646287ea841f20dc361883884070f6c32483250ad507de2dc89ba83bb000495b41d586320ea20e3c5a70ece20d20e2c295051e0db401f8529238610ba0e0c55f0aa506a621b873a834b1e9c46b4193832607020c4d0dd11f62a9a067c3191d7d012610f80cf0091061e0848a008303456c473416da1620cbc1b74163a16208fa0afc6e31175050e19e9030825b14c427385cb0c11045e3f98bb681cf0de407341078fda20e207ec5e708aa17ac349872081f335fc0bf40f78dde29e2042cca112fe021207acc9928bd03ce484816481d3167c2d288af07224cac64781a903a2334c74340e79b22087c5e6903325da1c7c3cd856310a60c8c6bf942f096612e4244848701964b5c0258c63079a09e432e815f1e2e08b43ed80e901ce56446f240e9a99e2d62073c737299e2d32067c2a526c90306039806081730c5c6e740a7864a3e92051d30920c21d2c3f0409f863244a2041c8af0ed20c640ee920a80e7187c00fc011003e2d72018c4250c91007e1a180110c56184c4e98b8080371b1c64240118c560044041801b0dde2eb430986270022006c01880290ba602dc03386ef010610f400f80a3113a1b6404f80731cea1c0c2538b7b1a6a2d6a039ca1d145648bc5ad8a4d16d22d7c57e8b1721ba16b40a14031803e004400d86ef0146020c44e80a1142e31ac8e28d570b5e1994041801100361bbc44e80a1143a39f42ee801f0146285c63591c5094e355200dc5d30a2e00a43328083003e006c313803122f2083c06083c506fa0e04a1180bb017100c600f808310ea174c28b80290cca16bc3138ad91382004436c8a1d142e39f4477897b0806420403980a70bba0cb4198832f01b22ebc0678bab00622d8c17f87c68183007c041862710ea174c28b80290b5e006c33280110db2307c514885122f20f141b180cb25ae42044d388eb065a019c661841714c6184c5f140838106004437488248107174c00886e70a2e00a42d7801f0dd2028c3138699238a039c5154011803e006c31385d3000e00441be862b115a184c0608ca90106145c56d80291d9619940748a1d143e39f468e8ddd1c86100c07986990a3503ce5cc8b9516e22c0c3ee80f281d3174c00d801106fa22b406080830a2e00a40038ca90c56184c00f862715b645e40748b99172a2dc452c8b030fba03d44498417085a060403340e98ba6006c008861306fa22b406080830a2e3b2c01486270c561a6412e80e79a3a146a060c01b0022007c2e980c1019e021c5d640cf8036184c5c985ad0c56298422183430ba600a42318bd3019e270c50e8a2b117218e48bc8a6307322aea067cd1d1861030600d80110c4e184c315837d003e174c06080291d9619940678a1d1cfa100c9b484a716f609345b840cf8cca45e405083c50f3a2c345bd8b99094e48fc34c85dd0db60c1c4d3841d13e5))))) (q (q (q (ReplayFast.packedGroup 6 0x55c24442e185c20bbc107453182e6272a297c6990e9901ae037806b091914ae00c86f109d6172c24a4527885e11040384525915e167c2c4868524f5075645781d48a3b50043fd451b915e055422881cb09120f5419145198b3e112436b451782aa11441de8853091114560d5846e8a271d44202450f887a33f2286c93f007d142e013811e8a0f169c71445038ed222bc18c81cb19ca373a27ece1b0c1113de34b848885db04d42444277915e027c3b483190c66012c40182ed04ed132601d84890aae14ea0ecc33f007e0bc40ec84c888cf0f641ac40bb863202ec23343bf8eae1b9c3fa8245061e1d2441c835b0e350ba63b4883f100620dc17782e9077e0eec0a788511ace0a9222fc3150f890c7e30e83af0ea213a49868fd3063e10e421b87f3248e101499c8ea708be20d218fc75109d20cfc7e989e709d20cfc373831f077a052c25744ef8dda3a52274c6eb09721c6a1edc3c507b6222c00f44e38cc21772264c1570785131e1ea8d4e87cf0f9c4d344b781b63f746f6919f11661c044d985e08833114c20c803e894f0d64a318028893f370c091449389b21284284448f8eaa1b9c273925d1b09021633285af0109094e2d790f922f1045e669811680af203c2a58814808b015c02240598d32094a02ac05900a902de42280b6858b210c162406185460182127c5e7049d09a642682688727216c1c9438b90b60e2a22dc06b08b512363188694891718c429c40298cba00a2244c659005111eea42802882af055c014414d829a00a223cc67d005111a6340802888c719340144149829200a20a7c14f005105560aa802888c3195401444558a5600a2229c6b300511146355802888931aa401444478d4e00a2220c67b005110f633c8028885f19dc01444238cea00a2210c535005110663588028881f149c01444038a6e00a21fec52f00510f66271802887ab171c01443cd8b8200a2183c6f110b600642758c5a808b153402242538b6a0c1a02ac05504a505d6212817487830f1c22443b9886610821dbd1db093d0ed63328572839f16bc0e741878216061a0edc8af03b503fe2d980fe8767121c783402b8b9600aa1d5c85b19f50a963b48adc849f17b415240218042093a1d4c54f083100960128aca8047008c55943a580de194a1cac5bf0a490a76374829c87271bc49a6438d80460ee2130c33704c10e2e377844087070de473441198dde0462024c37f00910e063dd86d086fb1bb4286436d8de614c21b0c85b12f10d763738d2886b7121c28543598cae00a2133c65b005100ee32f8028805700ec01540f58dde099a003c00701e9002e003800a83d7001c0f54351800e1902027c007009d0d2600385c2867b001ca4d4323800e34f2190c00719790c760038d888637001c69d4309800e2f5217fc00709910bee003945e85d7001c7f042c9800e37c215ec0070bd10ade0038caa8563001c87a429f800e4fea14dc00720710a0600393c684e3001c90f4229800e35b20f3c007072907160038b288383001c53841b9800e2daa0d5c007072505be0038bc282b7001c5be4131800e2e6a097c0070c5d049e0038b8c8247001c5a0411f800e2c3a06bc00710b903360038780818f001c5dc40c3800e2ec2060c0070f0502ee13b8385009502de31c863f03364aa200dc01b0e89026e0038b9b16ae351c5874087800e2e6c5be8b410b222ec203ec03b0c11019e19f829a80c31e4c0e287908057038c6ad401f800e2f1a00ac007177d004619690d8801f001c6e28b9a800f187c00f80150136003c03380610c2618ac0088b811602001c58d9591065a29dc1b88959122e131c8c38b87005200ac5c486ef010d001e030801110ea001c00f8015025e1d844048ed50e55005600780610c3e004403e801f115a005478c942880fb005404d84f9003e0c8430f80d7024e004400a87590c562c0404d807d1636010c599800f00ce00044958007170a4e7c12d822d19aa2e2203ec09b09f2007c00388090261005684886130052003c0338015166a01f431586991a722be200ac061002a00a404d84f9001e019c00089b5016e16d434c80bb170e189428d40bb8052005405b800f00ce018400089b5146e026a05bc61f1701026e30f8627002a2dba04cc32d1d720e7c0f388bb147e0a0447340758f4e1ea45158a290ce234744af8169105235f2039c975145644fc2298cc70d7206fa00fc061002221d400780670c3e2d7420f83cb003e0304599838100e600ac3b0827104522e2c5c286130c4e1e74953870d0fb60b045a886ef013101ce03080110a2e2e1c01486130c4e2e040398b6e803f184c03080110c3e2c6c30f80610022003c033862b065a2e045ae83cb083e29549b68b0112a63784650895f12ea28ac9178cb320a6331c38a801e80e7135c0e1401f8aa22afa007c61f001e00560088060801f2e24003861f016e0184008800f0dd2007c3a98309002a236445686271936184c51740158c3e018400880b700522d7421280610022184c00a401f803e187c0308011170e02dc03080110c26189c0b7401f801e030c37480610022187c46c8e4f00e5003e030801115ea187c003800f11b201d4395801f11523a5c599407580c2004430f800f11b22d742128a55016e2bd400386ef0ec2026c5998649045a4b3c3ed8cd511262e2c5148ca100e9026e03080110c3e) (q (ReplayFast.packedGroup 6 0x8ce21e80fd02b605bc0938309018604c430f82b30dde06e48f58233078a220c8728409080e14f41fe860d0b06525413f87db007e38f42288a2904ce257c09a83a2846710f407e815b02de049c18480c30262187c43a862f0ef61e6c0b0863f056607140d981b9060216b40fe83511e1225b436f86dd046615ac351904b0252254c4ab89bf13c2390c32986728c7f09442d681fd056606e41a8896d0dbe195c4ea89711fe245cc31f46578dba1b7c1598c6b17ca1c5414288e70ad6249438492b48c7f09440b0834303f6008c1058f950b2e246c08f8ead022604a230fc5ad0382187c09183fb14c61a640e18a2b039e133c73a8e7d1a3a13742f0863d207a163645a87ce87f71bbc21e863f0b1a11442248f150b0600fc1fd814f052a39943cc8403067d187e2d6833707ee195c5318a2b1cea39f46dd85e10cc2032c445861f06cd195e1fb8337087a18fc3bd84510892053c40646559b2e00b2329c5970aa2205a328c43d0c5a0ff4aad464f888e18fa29bc53719f91936751844707aa18b424483fd029e01c22c6c7f90fee0d542c6464995a22aaa1aac451007d088e6c285c306aa088a321c14d0911190655580970f420cee19d88148c7f10f4377858d1e2a119a2c6c7f90fee00fc0aa826707fa1e1c98544c594f216342e58c03052e13122cccad10b3118f62d78fc48b33166404b88168b072f842c14467887a119c1fe8403261201c429a814f0d3518de14b806688cf30ec23346318dd21edc2a6843d0c5e16ac1fe93088c5f10f4445462d888e10f4311c3d506b1187e3cd81fb1fe1174630a92d68207040c08f45379d4614dc1108c268a6b0f6429a44f792a61f6c4af905a865304d427b4279865209e220dc41b1f2d167646086e48b0b1b7411344d38b0a122a258c4030961102e37a852d0f210b0e1fe8029049f17440aa8e00830b1d74121874881fb188407e412198d6441a07ec61d0d1203f409088a323de182c0dc811f024604c431581051e520f3416141218592182c07e8123064a047c0ad81b90d1204c4733810512a6255c4ac8de1192233444af8993122e25d451584d3002a048483086e90f6e0f1430f82b3073e54e471e412181fa048c192816f02b606e40e080c3030a0f14227834b037a048425287ca830b03f409181b90d121dec2ce8185049e0acc06583c7093d06161e6814f0c4505ee1e6818502f6102c2f7461f879a1a24984861f1192435c84f80288c57047c1598795026106f6226844f037606f22f6c85b0e51102e0148fcd091103f6310861d023e00543ff82c90d1203f412780f10ef60fdc872860b0262041464883cd07fa129a127c6890c1604c40828c91079a17bc35f90a506b103f62f6801520c21edc12783f7081603f2313c41f1921134e35084d28c4b396c7d141bd837a025a30fc3cd0c3e4194311c6bf0911187e1e685ef0d7e15541ac44bb85660d4495144b1896212ea161c88511120b0c1ac8489119222fa2c3c42106b105de2cf8019067e3d2461d829702ee0fbc2c3907b0dad08ce2168f3b1c4628ac36e8de11ebe412c119856a8c3700647a48c3b00da122a2d4d2a5025d09d6217852726560c5c3da85a908e909ce13982750eea012a30bcd7f26320222168c8510dee1bd416846139ee6129c1b4460f90a64c64075460d87fa1e5a2ffc21f15aa1f4a0d7c02906b206bc72e45e980c22f7a2f3c3eb0a7a46640d4803f02aa330a2e8c14f08663d240ab45cf8d32098a219c4030dea1e421c3c4330fd208f41c345cd8de639322b9c53d07fa4b7c0148359035e15ca2e3c28f289606a42318aa48b8b10840d445c38dce389a2bacee90ada1b8445d456d9dd21cbc396823d13bd0b2e37787570f220b2c310940085971bbc38d428b8dce15d42ab948d06b1084e6ec88910ada224a0a1c2130486050a11cc003028101eea9882b303a6070408d82510886231c00a879d018616f42e0807b047228a45168ca11c8642ec43e42399bb2224434f869d051501ee46380150f3a030c374953105661e943d183250382110c20b81a9112638fc2b48a2b145228b41f18de11bba25fc72188d71186236c02e881511ea24344ce8a9f059601ec1bb8491052e170c3c887f7018e08e430385bb11761484058863e8b87147c8e180a90282043431f85f50c79170618983ed051e55fa2dec6e903a615340d485bd07da53ca2dec1d30a4e16ac1fe930d01c601c22d5d495240200fc1ec845106b11536210845b24021532145c8c70f4a1e8c04089331286235c18183e3051620522cad30d00cd04a63f281288a7b1bbc3fb853c8b231a5c1ac45838b061e422c4c791042e160e1fe80708aff066c4998ad7027e18dc4cb88ee8aeb0f3427484ef0a690bb61768eb885571c0c38586df0556008a269c4d30bfd15ce01f9313023115ae0858109009d158e2ca87e31c122182068c1c111f6013c06888b28abf1a642da801f02de21e46ff92831ab2285c3ed87e50fc61b7428f8c6b15323ac429f85bc81c7053c34d818b07b2038c2018028854f0a9c43d4559829212222abc5c507b111ae20b842d08d64c3415945538dce34da2a7c071029e12221c7c01b071e29f41ec852706b1153629383d90a97108422483588a8f0ff41ac453d88421e4229dc14f005114e645d89a287cf199c09c83e70bb9119e21e84668a6f19848a2843c8a6b) (ReplayFast.packedGroup 6 0x33741a181c110ea01940d1841d038718a408f4065884e0be4032913f00ae0fa20d1ca01126602cc4cd8712802704c4016869900260fdc19b816f03721bbc04c879b110236f40fc81c4824303f409880c302de0e5c00a80090fba031c1fd8121038604c451581231bc206e48638a2d1c8628a44bf8a2b1cfa04c434c816f024e16b40dc81c109f2073c0d141c38012005409887db02de1f7406383fb0dde3c547518121145a390c514897f145634746f08e7d1cea03f409380c3037213e41fb80990ef61e6c0e141f9a4120d4c08f41c382c21a642d681c1072e068c214841d023e03b48bf810b03f60dc4421870483471f943f1812911f6242401184a90cc6150c0b285e282430b2453140ab87fa159a039d0431f962a6a016c3f7087a143c016877b0f12053c60e402d87ee0cdc21e850f0ef61efc0a784671cca1114224803e8047267c2cc400981fa00540dc816f00461edc3748009018e1f7405582b3083e38f45158a291292257c0168123064e0f1c1cf827f0f2e500432a402d801205bc06387dd037202ac1598e3d1452257c5158e7d083e008c07e80152576033403981310f6e049c328821f0b5e00b424b94010242138c83041218f6e1ba43cb827f05660f141a8839e815703f400a81b900460024039813102de031c3ee86e90f6e02640918121015628ac164889282431b2c34740ab929239f409386310b5e1edc1ed8655092e185485e811e81330cdc1fb8cfd04aa2b9a039c16f018e1f740ad8127038216b414884d70c620acc0fe841f1c7a3aac5158c951a3a377437085fd10be1cca004c015004603f40b781b900e6026495d8757038a0c0414086e90f6e0024055940102421b2c83041218f2e09fc15983c520c502ae3db802d13a2219c1118ea320c1026607e80990242500405541218dd21edc3cb845b24023a8c6c283ad20c102ae34786cb0f6e00b42e181230372071418081fb07b6259a039c015004606e407e82c9024e056c09886e90f6e05bc03992bb0eae0a040e28301012e298c0e18a2b145a28c473e8e43119e02ac6dd86611cbe4182055c1c50602125c27d886713b620547518e60812f0acc21e862f2ab60f14306827f20c501ce2d687b70c62298c34c81c3145628b40e784cf1cfa390c29b80731b76198c0918a631462233c5158d1d1bc22524648869903820c9423f91d7021645d40f18aae80e71ba43db849709f600b42e18a7b0c4a0712011c2c90046030c07e8127061205bc0ad81b90382005403980c70fba02ac09181a3087a0f542238489026a3f0415980970241068e36d87dd0b5e224c5158a2d1cea39f46ee88ef1c863114705832b068e081c47985e2824310f41ea862d0c9a111c244858708060fe41478155007e055c19f83bb05de51ca055c0c300e6031c36d816f0fba008c07e8127061200540558893145639d493c879b0ca216bc1a888ee8157004c04b86cb19f9025e3ee879b119649e2039c023018603f4093830902de056c0dc872501560acc0398123012e0f1c193843d07aa111c244813527d625844a48d770c2a047a039c0ab0046030c07e8127061205bc0ad801500e608cc159885b0dde03f409381b903820d440d1888b078a101c13281c506022a140fc812112e109962d7885b04a21c940fc87db1bca3d6c5158a311cfa378447788cf0bc21b7c36e841b015e089a0fcc6ef0f2609fc804839f0e9e25844af84cd132225cc51484ff089a202c44941a38b5e198475185dd1f4e269c36f86dd18d625ec4498cc7050a1ae43ed804f14fa04fc67f4073802a008c11980ab01fa049c5f087bd27f210243cd85af0566216c377872501860c240b7815b037207041a881f9018207141808f090772068c03987db1bc248ec3a341f990b61bbc0fc8d7f09d614ac3c382650e9e09c41168369019617846398c6483f3216c37788550b96090c10881f923f21e243018270846710f41ea862d088e19442f68489080605345f040ab802a1c9401180c301fa049c184816f02b606e43278099012f048c2d781c1064a02ac4b6847f108e243c4778fa70f421e7c34f869d129e31fc5158667096e025c142807281570c942d786df0dba0e8c6358be50466331c14286b91b164654055804e87471b7436f85af134e25c44a285e10c7a45d4010423398d62f9466382850d720604925409990b61bbc19b83f714f213142e5829720a9008e1648022808b275c63989bb11c23112011c0fd024e056c09885ad01860c240b781c110ea008c06387dd096a38e494689e30f421e7c6398dbb0a621782011c0fd024e056c09885ad01860c240b781b90382005430f82b303fa011453186270d32070c51583e7099e39d473e85e10c7a02ac011812309ba1632011c2b30262049c31385ad14c628ac73e85e1015636ec33080c30c7a28c44678e750386133c011888b078a298c514895f056607041a88f6902160262011c3430f361c0c7f886df141645cc011404581fa00540ad816f024e0c2406181310c3e0acc119812300f20e8c3cf87a101fa056c09381310c3e0acc0dc8123078e0c9c2d681c110ea42fc02280dd13963e9a1d1c0fd02b6049c098861f0566048c19385ad12da011607e815b024e04c430f82b30372048c1e383270b5a42fc06e86dd0dbe0acc09183c70b5a07f40e091590cae18144ea89a7131a22d46dd80450f9d))) (q (q (ReplayFast.packedGroup 6 0x33446398233058a02aa022c5af00e501062e480148043030c0208127024608f40ad831b064a001c06386db003e070440280450b6616c4010810d040222ec0ce820904ca19b446d419d87c619bc88b410d9f763112010c007100a070400f80450b5a16c42d985d7241a036c06e87a90f4e235c01088f50b4608ec4a98eeb06de067408640458db6011494d823f11d625b4800898f13c619b44ea87a901aa1dac622820103f108f602081270246030c308823c84cb16cc4d980251166179463d950c84bb19b45fe425587c619bc06e9088849f0f841048068847f0f8c33780dd201908f600381310b5a031c36d801f0382136c11989b513c628a435b82d711f60c9417588eb143a27541b584a32a1a22ca119c9d718e632842d189bb06d6128c1958025213617820fcc05d1166269445a859b093a134427f41db829e3c4c127404183f218540204077800e007c0e0823c8083001c09381310b5a048c061801f038207e400a823302b60c6c192823f038a010416481b915860aa454984651cfa137436e820900a20082020c0070eba048c19287ed003e22bc0e98319070a104404f8def03b611ac41e81a900ee164c15980410002254c4c7836f0a0208b4266802e847f001c18d815b024e16b4061801f232a08fc36f86dd04aa00843d3851100a1095610387a907c239fa11fc00702b6030c09385ad003e442c6ed887703c108f61648523037108ce31481f9800e07e442d81c1003e030c0918127023e036c00a86ef0fda17240ad8ac718da06e40e288af0eba173464083610b961e6c5a3831c844f0d6420185348447100c29541f9800e007c0618123024e047c0988c0d037222bc00a87ed03f2071418c875d19023c1441e8f130636167c0e881a322e20aca0d1c3ef034507e60038325003e081c63688cd02b619940fbc8af0fda1bbc3ad85a71d8e37bc558831100e2149c0e886850a320d520f4c1550a3640ec2934007800e407c00a41e3835200fc0e5846e83c3030c093831b28fd073e34c82e4834706a4238419189720532052c6ef014a1d8c273885b08a60c320b2c6e90b8e108422d412d9f7e49a4825832d085a0972052c3d506da1bbc42d812d014a3f7c088815f880600ea09fc5870912055401f412191ce42c48ad410f9fbe00ea081c3cd096103f64cb8702815702ac2f040e180f2015c93440ab8f9e035451e40a78212461a051d0b906b102766398009180e027204bc8b711ea24cc08680a680ff08ec0f440738c0e057c4dd40118fda0042004c5af18e60022011c22d0023216c5db400992fe177c0b288b8800f002445182c9002a1ec4003888500e610f2003cd6102460c943d880fd024e06e445180c3012e031c36d91ef05660f1c00381c5004616bc13588ef108e1eb400888ab0576245c4b08a2b129e08f414f839f00fe383c09f810d2082313c47c409988a2038203fc6990a5e226c0ad87db0b4e1dd441a40739ac21ec445191ef0dd2317c442807f1d4201cc75140978f621fb4377879300ff228c55e82b5148101ce15f84910f2e1eac2454023914610f455e401382aa114424440098012184400986f9001203f40dc812702620b2401182b306a200540398a630d32444c7b48a2b145228c48d889491bc2257c467811f1b5a042403f8123078e01e48ba8e0f073e21a4150407f85660a74024875505f60712039c0130f6e03f40938009087a18bc1e2804721ca048c8ac81c2808f168425e80aa804703f409385ad059206e40e08013072e00543db86e90c62008c04c8a630d32031c0918a2b14623db4157847f0dc61b841928949119e0424333866322ea043a011c0130dd21edc04c80090eaa398c3f084bd09664c24051833f14f62b9a009c0090c2205bc0098023026203f409385ad0186002427c81b9056638f451888cf145a390c5158de1125a107c0e083511bca23bca3a8e3703c61b6c36e8109132e2354489804700e6089c1808dbd0dfa097a039c2f9213a44fc0c84023826205bc00987e30fca008c515813101fa049c2d680c3005b37841a888ef28ea1b7c03f4023818600540b787e50fc606e438a88fb0566107c531843d02521f7406386ef0fb603f409385ad0382002427c807304a20c04140802d012e05843cd8103134e27dc011913d13b5040e1a882b317ca30d4475947500ff1b742b540738566107c2d681c100e627544d38971123616b489d8ad10792016c25487030bc21c2c36f899701aa082a039c3510cae23aa02bc1e3047d00b65f0858300de556a009c1c10372030c09881210026048c0168a2b1bc2377402b80c70db601ca032c127026216b4081405782620484009802d024603f4061801500120fec09381310b5a28a416686990e4a28ac6f0816f00ae01fc2d681b903820b246c591d707ae11fc084858480af28ac6f081310372431c27c81c1037205bc0988699024e28b47218a2b1cfa18f40e78640805b048c07e8127018605bc0dc8015038247141fd802d018d015602b833a805b1b6c8d491c50b5a0a1443088fb11ce00b44f189f91f9609e447589a7128a3f74324402d9266266c47386db0b5a275c16689bb03ee09e425091930909004e09080fd024e030c0b781b9072e0054004802d1a6228ac5148a2d146239d46f08d1d1bba25fc72188cf0026031c66c805519b204c434c85ad18ae078436d90431f96) (ReplayFast.packedGroup 6 0x169c3d780bb0a0e072c22883170a4e1b5a04cc02101a202640b180148133007c15e81b9004218740ad80c702460acc184841f000225cc4c78a2921c6271471e82cf15ae005431084d7023202620b1c60b08460f3400986e90f5e380406b8433168d04663b48423079a1ba43d78ffd023213a426082a5103605340c041198ed213ba068c0210c3a182c08c82b3003e048c063815b0262000426b898f01a2005431080998f5e1ba40e2861d02b6108c1e6811f20d6125c2f7872120ca29ec04c848881a3034400a411988460b0c08c88af0c16108c1e68013026e00fc188820903521f4406b92630c4206ac239846d261a1b4c36084c10ace115429a413788460f342cf84490d0a0d643e8840f0a49046618c81d5115e4c3417487d103a214640d140d18ed2075421183cd0dd202ec11e82a481771ebc0ce407f802a11f453d8fd080ef076c77687930f221624219829508420fbc135403981ae00e2039c46900e100e63b487af007213a419f40398ed21ebc68784ef01d500c6234847900e1008609180c3003e00e40dc82bd004205bc3ce8bdb049e287450f8a17144639d44a48de11c8631ac46780730592127c057935102d60eda010c0390372048c061802100fe01dc0e2875d002a070400f8031045a335442d86210262021e2ad811e80ff00e40dc81230186007c0e080c70db60ad409882c9064a05d415485b71bc237748218aa280d7085c163406981261fbc0bc4039802a0ad409881230186007c0e080210ba600e40b782b10f3a1bbc127806b00f216d404381c5040e01a41f18325077212ac19686df0dba19a446b88b300ba01fc51e89851456042473a89491bc23af41a683710ac610d40684087803e030c0b7879d049e1bbc0d0844303820944192832d0cd219ac46b892300fe28ac5168e751bc2390c0b1407fa38a3ac409440798dde0f3421180130a96073401f81a90c8e0462035c01f0186048c15a803902de1e740d082b3064e4b8c0008079143a254c5148e7521ba067c0b640398262110c09180c3003e008440280390e4a01fc34c808700d60acc05d81c50c3a056c09b8669094a192a09bc5b50956007c103806907c6093c0e088d71166250451e8109026e24a4869804303bf188408f41378b6a1a646358d19238a0b6c758823b0c0102ee3f688af06321d74640883d04663c4a043c7ed0dde1c9440281310186007c0e0879b03f218740e2820705e60acc10b82a30f221a1c07590a5064a17bc065827119e101fe09180c3003e00840fb81df056600041e8895300fe01a40fd8207038a1d7462180ba80ff1fb437780c3003e1e6c0fc8793038a09fc548842d128a2574a9b40398262048c061801f0042031c36d8039026e0acc0ef86990b6a01fc33488791ab228742a0909480ff04c401080c30246031c01c81370566077c2da86db00fe12ac0e2407f826200840618123018e00e409b82b303be1a6400f824f03821884043811f1e26058403f41df88460b0a09bc01f049e1b6c0e0832700020f4492789e3145201a450e8a1720860b5c1008e7511de257430e87030b6e16e40ad84a5117624e409b89c88073030c06386db100a04c42218123003e1e6c3d481df0d3216d404380390389021e4d0808683bf007c06187a70f521b6c09180210ba6108c16182b3064e00044f18a2920860b5c14f81c5040e2a44216908b128a22540ef88eb0be61cc214fc0c3003e048c010842305860acc00089e314520b5c36d9043131e1e9c3d4879b0ba60c644d0815b1c72135c3ed8731278a164c0ef89652115077e00f812305660f4419381c10ce228640b4894512ba23ac8dd829f0b6e16e40ef8431009d0bce1038001211610b44958a290cd622544498cc7034a1a7c7fc893280ff22cc1c383250db60c0c03f895313c60bca181c84711d226ec4ad8c2105e728a48b1854911f5058e4a08163101e3c0c18141638fca04a40b1843506dd01ae035812282330a5408c8403168d01ae131801e80cf1bbc42d82f30e9e0e2c1c984ed0352019a003c00700d50cb6003855e8657001c2464257800e095a190c00706790c3e0038320861b001c20942b1800e0ac20aec00702b9007e003801e8613001c20642f9800e1052172c0070fb106963d481a485c70f342118358858b22bc16242c3879a076c16185c500510b0e16181db261a2a941de828f067e01c42018469005101fe19286db11b6237c2dd893d040201fa161c4790f660b0a166c1db077a39940d48419084200ea162d3c502f2169414a930d1a090afe34f843511290aee216918c833b22bc7008835106e167c0ce42b58c160082109c21310290abe29e8c3885430c3c1074203884a080a14ec6ef0fda1e4c3ad85a7021a20e417192ac8303062c360848882db10b49348cc702da060213cc4030f3109c668c8c6b0b6a1a648e28cc10d6e0b6c10a41f98eba07e2135c067007d099645795530d5908f62288558847715e410a42338b3e08260e881a283f31e6c44e87ed12410676188803e821b169c3ad883480e70a144e280aa8043030c093802102de01cc4a989f91452001c00f879d02460704192819f1bb20954055810d143a39d473e819d11ae0edc2d98050833b0f841048df2821b0dac68988d6815724cc094856f206901ce00380c3003e00840b78127024607046508d130f3a21e425189d70baa)) (q (ReplayFast.packedGroup 6 0x27608f82b31ae604c204ac0230036007c09182b30107173c09840398042001c30e87f3115e0ebc3a886e7072a0c641528c81107a1a2c3cd859f007e08241228405076617bc065831d003d008e011860b0c2a0704164801f024606e408f8127064a2a5a011c021000e006c30580230c2a049c08f801f0246409c159850300fd008e30588af0ea2154c42d86e7007e1dfc1788fef23ca0d6c7d540078036048c06380070372008c0e081b9003e048c09885b502e9008e06381c1003e182c0118126800f031c09181c1003e020c1cb801b0042001c09886990b6a00e40938665012a056c26b874d0a1226d44dc849b12fe308431c851f1f32005404e86e90f5e06347008790812b007c093866502621a6445781230ece18a408f8d83002a269c3d780bb12f626840e588b9026a10e43b387af1dda07bc39184bd09661652047cb55112100e600d8007026216d40638083004218740ad8621023e00e4281808e807318740ad80c70262188408f85b50072023e57981c4800f22bc0638123003e020c00d8021100a18440ad860b024e199430a811f01b645dc4d389ad136231244bd892f1326241400a86e90f5e44cc04786ad031a072c281843901ba1b5c0e280070086049407d81b7026a051c0ae88b9265a01c434e851f17e2025490084cd092a0542047c97b0b5e22bc0e0801f0dd21ebc05d808f1c021da42b481770f22071428f853304b24cb4054818f064a288204ac095008608d416c8732807322bc0ea803906324c3408a868b03a21764051411583aa1f44038821d04ed028e18c876903aa22bc01f80a30b3e160434240dd8872072c45785a501734c3428a408f9c0222bc01f81a9062208243e882c481070acc00f8123000226d4063801b0172056c041860b0c2a023a05cc2b3003e048c1e883270c3a184409381310cca0452051c7d10ed20a9437488028127182c098408f824e007c813811e810728dc0984077835611d2011c5af02e9006e0108077003e07040918023022e020c00d80878262021c0dc40238246007c01080770ea20acc193800107a225cc5148023031a023c33084230882049c3e88093026226bc80380dd014606e4190841f21c602e483c40a381320052049c423024e149c00f81c10c2a047c36586c9150e20fc18b81b8811f01dc00f8123056600044a9808f023e008c0498daf0261024e228801f02460acc000895307a20c9c0e080210ea21b9c42d83d50c16049c06d8a87069606e44a288af0132072c4ae86d71d721694216813509fa3c04133408f80ee048c0118093031a007c1598001145225cc193811b0c2a188409881270b5a08fc04781b9083e438c83c80b91c79023e01087510c2a023c0e4862108a2007c09182b30002254c45782b70b4a49a411680a3103a12241ac8149035a5004629807081471d4405187488127007c15983d1064e184430e8131024e024c3308115935e070a049c61d024e1844228801f0c52047c1e081b9115e072c1914023803e048c1598001145225cc1e883270382008403b87510126008c33084230882049c3e8886f03720c8412a841f138a438c83c8a8701734d442bd921c804701dc3f9801f024600044a980210172047c6d79269004604c205cc077003e048c00089b512a600843a886150c4204c404781270b5a49a41168405099a42e42c885f881271fcc00f82b30002254c66b81311b5e070a047c75110960f641e68d630125006e08b87510dce188400d808f08a205543148093002600ec220851c8127155c08c401b8c421d443f986290172024c01f81150036110429387d1061620dc3678838822b212c17883d880371fcc3738751007e02e40418117022a04dc0a7853b003642e44268749113207cc1e141378ea21b9c3e8820f05c207c418582dd109a0be41dd4093822e1d4437380930b3e112408c81150572149a08cc6e7109628ba08ac6e709120d640a7851c81731fcc08b87510aae02e401f8245077e10143e890b9088214ea05cc7510b3e112405c845f0a4d02e63a8828b0912053c3e84083822e020c05c81190396114421c815503d206dc08a833e823322bc3a887f30232074409b40b9915e045c3a886e703a618a408c8165085e02e4293416582aa114400982b704ce212c357801a823322bc3a887f3023204de3e88835106e16943ef4119915e11041f785190a19027e45781d5261a027a041c8af075e0f342118621026e4c3400981a90fe600fc0418311035611b208bc7510dce216c22383d51a6e0464183811702aa004c26484410fda1ebc2c441178ea21b9c08b81d882331d4430586e71a6e0f54223861110b6479401f8155002600ec220852728021f44a2740998ea211f43d78341049901de04c801f0382048c063812700ee06e408c81310b5a05d208cc077023200840b2801480ef04640108077002905963d781db0dd2111c1ea848900761984220852708061624147833f0fb62b9c1e183c5082e38fc00f40778dd21ebc0ed854d035201dc7768e0107b2004c217816382ca149a08cc0990246031c09382b302c6005401087af0dd2048c08c88af003e0004514842d11261f6c31987930f2229eca00872082d700045148953064e10b40ee819f1db62b5a0b1c01f000228a44b983d1064e07040dc8255150e107c71e89c5089e331c3f481be82330054068c8af0ece) (ReplayFast.packedGroup 6 0x41bc82d10632215479c8d7f01ca100c7b981f504e500161a1800080070f640094001800e05bc00081b90246070400f80030e4a0b240108325158e0aa437c89491bc2080c4b98971194231ac5ec8d7922ca0a14663819f0f4605cc5fa4003800e000400f81c1024606e415e816f018e1f741648175158e224c71f85d7023a077c0934001800e05bc09181c1003e008c39280210df21b9c00b8001072e001409886990036049c00a83250006095402b401b802e001400d8131238a01fe5158d1d0d3216d403dc00f03bd006e00d861d02b6005c00281310d3216d40e2800702de048c00f84430fca1f8c1928621023e010c082800f1976201c4da89bd086a32844ad88fb11fa24440c940058036000400b80210046001c0b78123000a182c0938015003e18440ad81c50cca01e41cb86e70df2070419283b904aa015c34e869f1266021c46b8a1f1c86421203cc7a30b2e231a02bc6650b5e1c9404788910f461e945158a2911be230c477897f010a243445c8639039a120c0c682390dc9001600380230042005c000861102b617c400d81c5072e1b9c37c872502de048c0e0801f08860b043f287e30c16049c2d7832504aa000c447869f025223ec04080871222287450b88ff1bc223bc635836f045e1b940ca800504b223da001c32504aa19942d787e30fca1f6c04289531452067c09480811212021c50e8a1711de25ec45c86390282120c00186e48037000400b80210df2008c003816f024601e409885b50d3201fc00d91c514563474007811f00ae18840934057870a16d419291c5145623bc68e8e7d0d32070400f8665011e137c3cd898100f5006e09886990b6a09441cb8725000e05bc091801f0fb60b043f287e300ae0b2c3cd8621024e006c0198737033203cc094405782621a642da8325023e04140078c91039e26f421a895b01023bac493805680ff007c30e8629024e07b408f40798246005c003816f064a094400f86150c16047c09385af04aa036c8bb8737134e26c43d188eb129e0e341a64001802e008401180070246007c14082b30106007c00089530eae1b9c42d81dd191a49a200bc0150042008c03f807901724c3400b854d055e06a40b18516802f02e498687bb21e2149c0e8814f0316038c00b407f80fe04c40118725000e05bc091801f05020acc12883270002254c514807721ba218404088dd124e2434131904b01c204b42fa93e080ff0084091801f0be201140b582b280ab01e400a4023800e05bc09181c1003e0ac406387dd01ba049c01181310b5a015450186990cca28a400a808f061e25fc374879b0f461e941f186391166147c4cc9441064a15a4303852080ab048c003816f01ba049c01180950566031c1588055002a04c40ad816f024e16b471a86a303fa135c3ee81c1003e01fc0e28325046e0ee4399893313c6328404340b9885e02e203fc07f025d02e637487b907fa15342d54055802a13e4091800702de03740938023012a0acc09885ad018e1f7415881c1003e02e40e28325046e0ee412a8de91bca1b8c21a80bd13f628745159085010e218402a40bd9bc2377477581870e65011e2178046817301fc0628527008e4c3403881d1029e062c00bc69b017e005c05e8e650025011e3dc8046812b04c406381c1003e0c9c00083d1145201dc86e8861031228744a482eb06961b8437180d5009d008e06e8127000e05bc06382b1024602e401181c50c22056c04a801f0b5e1f740e08325046e0ee412a8de91bca1b843718435022e1a74499804f010e03549184117803e19943ee81c111220c3c0478a2b07c21e8c6ee88b309aa23ea04ac015008b111c374809700de116c3dd8403084206a404a402381720374003816f018e0ac40918045002a049c08f80db04a21f740e0801f0886031404b85af0cca177c39b89a7135a39f43d18c6b1c8628742518022812f0f5422385270072153a022c251017217c406e8127000e05bc06382b10246046c30c832502b6011403f8014808b007c12a87dd038216bc33280450d3a1a7c08b8a2b145225246f08ddd11de32843038ee91a26028404b838d0da9045e3ee8dd911ce24cc0438a1d1cfa37746038574808b007c33285af04aa1f740e08891061e023c5158a2907c21e8c4a488ef11b60e3436a8044822b100c1ac40dd8c1604c406e81c50c42047c06381230c3a41fc0ad40dd826202e400382b102de031c3ee861d02b6188414883cd0846037434b8489029e41942f780150982031403840dd9c2a3b12062c7bb0b8102e6003816f018e1f7409180b9003d019ea9f806681730774159409f91ae04a2011cdd900461e94153880e813b100c7c3405592660bdc02a409587da171c7728534810f459468984a311ad004e009854b007d01fe1c281d30b7a1eec878852707de038a03bc6a30862225201cc3d50a8d008e46b8a9f0425006e332877d10f1001e00380390046006c00f81230372049c09882c91485001e01c80230036001c00f8123023e049c0f68130800f02540038021013e01fa01cc039004618840e0801f010e048a01cc00700420ebc45780390396188403b8503087202e203bc01b0046188404e4039915e008400383af00461d44373801b0c4200e404a930d063e1f4434581d1127e01dc01f882f0d0a162c0628513109a07cc1dd84170177047c051cd170261)))) (q (q (q (ReplayFast.packedGroup 6 0x149c11341958dde069c0ca8243206102d637781a7033a064c05a808d00be08cc152817f052217ac296840b0e821252115c05f0531019e09f802919920ff411540618dde067403082a300cd09de10b8293054606a411280f100d5076e13b896b035d06060ed81810a4e068c147823884c3067413084390c6d01a60e7831903c607447898068854f10dc14a8276846708cc11240df876a037a002c005055500062d48000854b183c000429f93a2000214cc5e7000109d613a8000852717a400042918c2e000207cc0f9000105fe0bf8000851b343400040e981d20002112c2250001002e005800081ef03dc000428b97920002144ce4900010a1600284f2816b02d400042818aba00020acc159000109ee433800084ef1f54000427386720002138c44b000100d601a8000825704ac000426f85a60002136c635000109ae2bb800084c30984000426987020002131c69300010966410800084ab09a4000424f8d220002044c089000109361be8000848b35fc000423f84da000211ec4af000108ee7ae800084733074000405f80be000211ac35d00010236046800084670d14000422b8fae0002111c9ef000108861d280008437086c000421f9e46000210ecc1f0001086617f800084274a240004211800a29fa107c7790001075e0eb8000841750d40004209a4a20002103d3a50001080ea1780008403502c00041ffa40a00020fad32b000107c6952800083df499c00041eda32e00020f4d1ff0001077e79c800083bb364400041d9998600020eacc770001073e647800083930ffc00040f181e20002076c0ed000106fe5ef8000836f0d5c00041b5800a0f920d8c005041506be1b38000835b0da400041ab86c600020d3c3370001037e00280de83470fcc00041a187ea00020cec3eb0001066610f8000832b0844000419386f200020c8c37f000101261bd8000805700043b38049066e1ba41c0824b031e223407392891c0201c40a3802a831f00043d786e922660e047ab418180020cdc0c041878f360a7444e418183b606041ec802900260ff41494185888e188a0c0c00103b60a5c34d86f7232e1ecc306417d80020f541f58337059901de03b818882771fdc2108a7c8123111c314813b085e00e203ec001043e111c1ea806d265650bc1378efd00fa0242077c00101de08ac0bac00100be1bbc037808d070611a405f41738002017c081806f0c6904ee2658223027505b634b870c82d7000445783190eba18a43108411019e4cac2d288e322aa1fcc0da82b682cb3804789883a807f00043108311062e058c293803f2b0a0ada0b1c44906a90576000932b07224d649de82ef1491054600088af04ea152a03ec3d5080613c403e414d80760d640be8f46822b00046bf840310a20c6470f82790f2229f477782e70f660c34413827a81cf1d9c771408b80020de404540378002074422083ff06f64a9401b88531afe1afc08a403d800243c41ff86e70eae00f4073410f8002216c1ea8447098e0eac30a8d7f0c12100c0874133800217bc38b84b905f9021e00086e7095e0f3403784a700e601c42018087051a176c39e837c80e700041e68867060a01cc2f740e38f36038a06ac001075e4cac3a8811d00e203c419c80d480231d4408e87ed08fa3f447fe9009237a00443228748807f0004457837b05a6074c18883170a3211bc01f81b108a204cc15b80ed272d052642d86ef24c102fe0008d7f080602fc1ff81ae827700041ea86ef10b62a2a09bc433029251cc0a6402f8fda1d74377838f109614f43c88793086642e40c2802f048a402401f8315156211ec08386cf091104463ae87ed0dde216c1ea80f506c247942e684ed0832044423d81b70d9a1222092c0010fda0f3409281370f663c4c3da932b01e211a42a585ef115e4b9c0e885f700320a6439f9446826f0004377806f0f2610cc4b58d7f27fa03c409d8088824b00043f6805f0dfd029630c80a4824700041bc812309120d6496b814907fa0e0a091c00107b20844136406f879a1bbc03784790ae5047600086e7243504662938107062a1fb4377853d0f261e4408b900907fa3354038884b0ab1045e3f98919007d03ce45781cb08a20c8a072ccb7000102f696f871b0aaa02f2071c5af079d038600087af0dd210cc3c88d7f10aa0f6410c89d10e3a1d9ca0040dd888e0f542f88f5b1e7a331c3ed87e908661e4c3c886a507fa10840c6803f26260a24293864300e1024622383d50ba200ea036c42f00da024205fc0010806184a048c6e9017e0ff404890f12881024604884491276099a06ac001079a108c06d80d50fa2021c2f7869301b9021e00084c109721c5c04340dd8002108c1e687210bde0c1404485a508aa38ca06dc00108460f340e883ff01e2062c2f783390321035600087d1095e214434985ef0e2230aa04ec00108460f343748f390a9603e427a809c818b000430887af115e4cac0388221062e219ca4093df1b72500426184870d5a480c9fe884d1c3e18240d38e00817f01bc37490f107fa4b7a05ed4010a0a130a04ac00106f2087c38780f121e217fa043cd7f01124ff2041c001079a108c171840307fa19fc97387b50bb63f9c04440238aa22b12010c001079a11e41fe84a7123e0d9200dc1ff20ba14e4006401788823c4a003c00106f20b44003884d04de02341fe8f72800f) (ReplayFast.packedGroup 6 0x1be440286e90f5e339c0ad8d11108632cc9179053074205a4011405d803e07041e682b3003a06e420f83cb001204c400380c70fb6005437487af051a1e4c3c88ce7038a09fc1fe815b00e6135c24b86210846047c835898f131a257c50d83290739007600a801d0fb6001c09581c50566002409880c701a2056c26b90aa803b0074012c0070012035c070401d800e1ebc3748009079a035c0ef80f90972100c13d92de801300a400a801f001206e4159841f0796001c06386e90f5e0a340e2835105f608dc27b8de4801300240be8014801300541598007025607140638351046e10b46f280070f5e1ba430583d50fb61e4421083fd088e18540628441026e1222003c01f0382031c06186db000e06e400e813100ea16d434c80d9024e199400481c52982301412e8083004a28ac5148d1d194225fc05084ad117218e40d2805d126626740cb852109b21802012d1110261002600f81c1000e06e406c80c3003a04c403a8699024e199400a80c71822056c2d38069072e1b6c3ba8009139e471404783c507ba0f7c5158a290f361e9c46182eb12fe4cd448688b9026a02cc0ec8141031a10fa004c01f0186001c00e813100ea1a6406c81270cca16d403483970372031c36d87e70fd2037408f811309262374462890d133a002412e8a290a42298c6ac87a90049037600f801d026201d434c80c7018603640938665182218a40ad40d9803a01d400380c7018604c40dc862101b247145158ddd1c72048a06cc01f01ba44ac09885b50fce1fa404d887910fa0f7c06c409b803e0704335866911ae026a06ec131143a347430e8a3702b5026e08f81310b6a026a06cc01f0382047c09881a50137044c499408399c61f9c5158a291bba25fc2b8872c804b070400f84290cca16bc52b8933143a285c0d28e7d12f603642f183a90c71007603a8615000e031c305801f0382047c0dc80c30db6049c2d786650592007434f869d004a020c3f4950711261ea43d38a2b152a236a041c01f0382199401285af11ce24cc0d28083014100965fb801e803b007c33285af1a424acc5158a290f5239f44778ca1003a0cbc2568025212d020e54a8a1c80eb00a4034c2b3000e06e406380c30db601a40938083023e01d46fc813080eb007c003808303720acc06380c300d2047c04d841f079617c422383d500ea18441c380dd0cc20c844d587e703761a9206ec01f07aa111c0dc82b3002a107c1e580c7030a122427881351fbe331475c86090f36257c4248a2901b9026e00f812703720acc1e586db04a619942d79179066a0ccc1909293143a1f9c3f4869f1cfa45ec0274083803e07040348127000e06e4159841f0796031c06186db0c2a04c42d6835103d60d241758a170d461a844b08a2b245e12b41cf8f5b034a0b544994075803e06e415983cb1e7a4a4c514866112be0bb2034c09b000e06e41598015018e187430581310ba6030c0ad80690d2e020c3ed88131c7901a600f81c1083e0f2c83c929500ea4a4a02cca2b0037378417d4007818e001c09e801b003e04c434c81270cca030c608815b0c52047c02c8dc68037001c09e811500d2184400f81c10636056c09385af0cca031c06181c50db6201430a811f023604e47c890970f4e0cc400d89ac827b031c003811500d20714310811f0c1604c42da8af3024718740ad406980d2005208dc11b024d045609181c5000e045409385af0566031c06186db085a33ba00dc9930035048e0038115024e031c09e81310d32048a09ec01f024e16bc33280c306a2184409cc1272536056a091c01f038216bc06186db06a223bc4e18665056612ec45c87db0fce1fa409c813d1e0a24cc0ad81a51305046e6ba815a822b001c04dc60b02621a642da8621018e030c36d809a8193059400a40078052001c09380c701861b6c159842d0192071411b8115026216b45f74115818e030c4578615023e18440ad831b1c39032600a819306a2001c09388af018e030c36d880504ea032409882eb0b5a28ac0f589bb131a26d44f18115023e03cc0828e0118ba3c1426b815a822b16b4128811b0c52056c26b8ff705ae3ac411840c9915e064c13a861507aa111c0c28151091200e409184031fbe4efc0fa820f0191001e003802983020052003c0150c16035c1a881310c42047c21183cd018e030c36d81df0c3a056c0258457038a064c0038851022a02fc3d9815c8043007c0e080c3216a27d4459400783260f3415980c3011a11e41fe87b30052001c0108135078a27544ae8eb881c71994071887885330cbc35a4263834e39940ec8cc9091108f606b8288806b07b403881e70069088e37580e6841703c413187d1047905fe37481a7033a3b940bf90f10aca088a0a1c1a7033208d40a187b921e20f640f6814f04160a2473280668117069c04586e708fa1d443d787ed03e63ff414c87910e923b845e584d283471ba40d38045012e068c1479055204909060d383d904260a5c1258241054a07740f68a9c854b1ba43dc860c852307b40d38290854711e422a8358852307641dd814f2a8d09de37781a710b6184404b80c103460a3c450424383460a3c53e8463047104ee37782a7034e090c14c80130aca149c09d81a880d322bc153819d032601a2112c21704ee08940788f1282ef05dc30d4243833a0f6414b869b1dca118434181a88467)) (q (ReplayFast.packedGroup 6 0xb2400b813122223244514810500c5005e00f8007024e0034332802510f228743088e7d002d009600f81c10002003c16481b9000e049c006866501861c94402879b002a1ea43d386ef0fda172400d831b0d3a1a7c84b89a71cfa31ac5f2897b143a224c65984ad042a22cc48387910a3e02dc76d401b803e049c69080851451003e00f80290262006c0038127001a19942d780c30d3200ac0ad831b212e14244d38e7d099e34644bd8a1d001e3f8c053863b10fe047c07d83c502ce01240e980251d7e08340e28317019603b415680710a7e282a015c015003e00043ad800d005204c434c88af000e049c33285af0fda3c1476383110056047c6e38d73136a0acc4bf81770c76092409a84e5035206fa015c8af00021fb408687b50eb63c1412c8def03e100a600f80c3000e049c00686650002184418d9097135a306c00d815b1cfa287443f83c5004a071438186dd04521b643858205136224144c989a712f62f942f884430b5e1c9430a811f008641ac0b884cd0ae246b4270822d131249a44b481b4804b22bc000875d03260c6406781cf0096072c07487f31079006e0e0801f000e000400a87ed0f36110c457810d0636049c00686650b5e006c0988699212e39f4142401b8382007c0618001002a1fb43cd8443115e04340ad81f9038a001c18d87a7024e003433285af00c20acc1a88615023e010c84b8fa7225a39f437e892b12a628a450e828504be458c5ee857b0041005e18d9096801b030c0038025037200b408f80170592006c18d801502b604c40c0802b001a071200dc017026200b408f80250372006c0178029056500bea7f801e8037007c2d380010eb600943cd8015030e14f408b81070302114418a8118802f00b4017801500020f5442d86ef002e13ac00d402f804a0054000818108760442016c01f004a06e40618007024e000439288050c2a04c42d686290592005437787ed030200ac15981c5005a09fc3c9879b198a4a54953819b0d420b5410a402d803e06e415983cb06a2418c1cf82f512c2257c0168a29198d00ae00f813100021c94402818105660d441e5802b0f3633149179295254e066c50b86a1042a257416a839e8057060400087ed0eba00bc1508162804b030c00380230262009408f802b02b60c6c0258035038a00a4006c1c1003e001c093804301fe16b440282b306a210b46d7921712a6255c51e89d718e6264c4cf8955001900d6457800700021d740c9831901d2086c41e852701e61fca015c00103ee0052012c023115e001c000804902d618a4026803f04de07240fa85a5085e0adc22880c8802f00043f686ef07aa111c42d86090e9e3f7c0f98489002e1e4a011c01500020f54223885b0dde1fb40a684030037091442a400980820002003c60b0262001c2da800903721a648888a2b1a3a01ea003c00700021d4408e868700120ebc038820b079a006c2f784b9048a05ec005401b8002001c30e801183020042004c001000e0ebc3a8811d00e2082c06a81f504e603ac310860b0d0e074408f81310bde062c6b984b902960aca003c621023e006c00482c9000e028a004c0290011007616483cd003a055c131401d803e0f341e281ed0e1a1a5c15185348037002400088af0036005437787ed02ee089200dc00100aa0022003c0070013007c0e08621023e030c2e982b3001206e41e5841f0c1604c46d289531bc232844af8a2b245e44ac6598eb914c61e9c0b4867080130acc310811f0002187430581311ae6049400a40078002216c2df80f70029000606380070012006c00e81270002008c0988015003e07040dc85af100a0a340e2802502b614bc26b84b509b626d44dc8429084e0b7c0314025803e070414686e90d3206e433285af0df220143b385a7111a09a40c780710fb605844e791c5011e0f745148ac512fe151431c4023802a007c0e080010012007409386650b5e001c06386e90f5e0a340e282c9046e008c0ad80250f221f6c7008de5112606344218331145637742b64025803e031c0e2815b046e1ba40dc812728021c840fd8615023e079c021825b125624a410e8be5208d008e003801b0f5e0a3437480010ece169c446822304d200ac01a4001802a006c0ce801d000e1ba43d782a7115e008c0008e010fde09840f180e7009204ba000c8af0f5e1ba40d38791042e0a4c0e381a90a520002011c0070012006c00e88af0f5e1ba40ce812b0496084c2e5828904ca008c700843903961abc0df84710dae051c41183730655008e45782a7052605e40d4845d08b2167c035821f0dad006e00f8009000e0acc00e81270cca008c0dc801519660a3450e801b0389008e00a801f0012008c0988699000e007409386650b5e031c37487af004a056c29784d7136a14244bf84970c7209ec14f851f25bd00960038009003a008c3d786e902621a6409385af05661d9c446822304d20d44122842d03e232ec08f4023800e04ac0e28009003a049c15980c70c220d440ad81c1003e08dc21685af0c2a047c60a8bef12a61b8c6398ca112be414c013401d802a001c00480c70c1604c42da86e90f5e339c0ad828d038a1884579811e801300a400382b3003a06e400a828d038a00243ed80591c790026004802500290026159801d0372107c0048131000e031c02e8e3d145628a46ee8ca112be005400f81c10796) (ReplayFast.packedGroup 6 0x1400c81a7029204c431080b5023e0b2468b4019800e070400f80050186003c1598019024e16bc33280a1143a285c635895d06a210b45568dd917ba3cec61a82bf198e04a42bf89371d720e9c1e9828280330acc0028017885a188430580ba800b002400f80c3001e094400b815b00320074093831b02760b2400295070052224a002c009032a0f6437787db000a04c422380970486089a002c009000e007c0ca80c3027606e41ec800f04a2490c01286610cda19bc73a8227000a05b200ec009003e00640ca83d9001e03dc11582c9003a1f6c0e687f92a0e05543308066803b002400c822b032a0f6400786ef08460074009829504f10066003801f002e003c15983510032049c18d802b0fca1f8c011802703724a54662819b0d4900ae00f842d0186003c128950717ba00a6336866f145628a473a8ca1000a21ea013c009000e007c0c9815b0186049c18d800f0fca1f8c0118131088e024408f80271cea39f47f8870303f621045e785e10cc2032c01c81f50359009e003801f038210b4061800f04a2258450e8a2b1a26008485a89f510f6062479d8935000a04040cd89d5074e2f941a782828047001c00587e30fca049c061800f04a216b40f080110dba1b7c73a8de11a3a15ac2fd92b50d46048200cc01f0566003c1e6801903724a546628697026a108c244401980120f340c980ef00be05d4025806f01e202341368071036e10cc18981d70e7209f200bc01f0012003c0528131002e0b2400c819507b2008c09380272a0e224c3308a2b044e347434b8dc70385009e00480070016003c00b82c90032065401181270372029409880c304a21f943f180251bc234743148065023e02040828e3705320dd2012c01f0382001c50e8a2b095a44ac6898eb1013d008e00481030112055c00e822100610066003801f0012005c0dc80a50262030c1598351149e28746f08e370385005e004813b0012002c00f80a5026218a408f810509f2030c12882b302e60d4409385ad002e2f745158a291cfa34744778ca1234217f4240898700a2008200bc0070262049c2d6811f020a030c3f287e30022378468e88ef256a01940c187088023001c00f81c1143a28ac03b400f800e007c004879b0f3a08d4061400b8e4a002600a8007003e005c0058127001e00240dc80c7059200443ee9507254e006433282b303460f6411e40178046001c0e0801f001e1e6c00a86e903321c8424b87a30f4a031c00b815b0016049c00481b905921f744498a2b145239f46ee8ca112fe3ba425688b311b626644d988f1004a199401380df0bc5009600080070382007c0058127018e1f7400b80090592224c5158ddd1dd21e943d181b91452328425688b3136628c44678e7d001e1e6c00a86e903321c84a0084970f22510451285690b1e009408f89cd0379009600b800b2802003c0cc8191004a0d64133885304824efc1044025800e031c3ee80090cc215840f48320802f005400b8023800e031c0e28237001206e416487dd0712206200bc00f0dd21dbc072828b0f3612cc008c007003e003c374800b024e00240dc80c705921f74a8392a70cca0acc12081a301ae2d1a005c015003e0004007800900220a6c0d3861d019a093c07881a10015004600381c1001e0a0408f86e9002e00440ad40178ede12fc1454011801206e406382c90fba224c51588010125003e00082b0801b007c00380c3024e0c6c5394009802a0004003800f018e00340ad87dd056200440e2823700120ec409840098002001c00f82b1001a031c0ad800f002203340e282370dd21f743058127001216bc33281a7033a005c0df8417241e224a00bc6e9002e17440d54017803e049c0ad8049023e4b5c02181af03f6096c4958c731942038a008c007003e07043ee81dd012a0acc0938fbf085a199451584b51ad639f46ee813107a63ba430a850a801f005400080c7001a0ac400781c5019a09a411b80170262035c293809d024e08ec00883d9054e004a00bc001001e071415880450013001c06382370fba0022007c001003e001c0e080c7001a056c3ee82b103ba0254159812706a23efc5158a291a3a37746508ee91a262a9c85a90b31366236c4dd86e11176003c09881091d91003e00f81c1000e000415881dd001a02540938351018e0acc7df8a290fba28ac6ee8ee919422a9c4d9806d040642cc68990b511b626ec37088bb03260f5403e844703de4b5c0af80a8801b0054000801f000e003c06387dd0562110c374861d024e199400b81c50c2204c434c91c5011e4f2c1438a290f4a1e8c371897f0019005e0c98218801f005400080c70562003c098861d024e011c0fa8271038a035c11b801104820a22008c007003e07043ee82b306a23efc2168a2b1452378468e8ddd19420ddc553810b0855003e00a80070346011c159835103ea3efc2168271145629940e2400d800e07043ee85af1172059c1088399147e0e6c37092a080130acc1a894ce800f05bc000c01f001e06e400680010ea21b9c0038127001204c42d680110cca1a649194011802a005c00080110019005e00a800f001a00043d7828d0539002600f800f000200343a886e7000e049c42d80090592008c2d78665241e224c3ed8bb7188e014c0cc81f308fa0052007c015001a00040458098801b007c0e0800f037200340038127100a))) (q (q (ReplayFast.packedGroup 5 0x30c3ce8005038a052409886990ac600640dc82c913d64acc38687e507ba188404d4019801200340d381490262000c007815b000a07140ce8207023e010c08284991922032c20b81da8027049c2d78ac0800700040048007003e003c0ad800d034e030c00281c5027606e413b80030262105c0098127248619841af83c500322a740b1813f052e0f62009c009000e007c09d81b90006105c0618005038a0f34211801306be0f1400c400f800e070400f861d024e003c06181530d32008a007c007003e00340d380c3000a071430e800f0372000c20b835f078a00640b18a9d0c5225ac147829703ce08fc119401980121fe40048001034e1bbc8cc82951cca09e43cc815707fa2fe417240038012001c00f8005038a0c040618291085e000c3ed81cd1d9a0f1428b400380120a4421781a70dde33e45f582950005003e004813b001b070400f800701861e7400281c50566003c093801d02b60c6c00c85af0cca02840068a1d142e210c36e86df02a606cc73a8e7d12ba1a7434f878f1fe2178c47d8081009e02b406988b3127a01e4820888f074d0066007801d004204c400f800705660014061879d038a06cc0ad8563024e0d44216801103c2378436e86df003100860008009000a0304377885b07aa095442a401d803e0704003800f024e0acc0618611026216b41a8842d003a28ac5148de111de328436e86df1a26008445a810906e1007600f81c1000e10b400280c30f3a07140d985ad1d6221840c48011142e37844778c350dba00662b58370801f001c00f8019000a18740ad82b301861e740e2800f02621a642da856303663cec7118a2b0dba1b7c68e856b1ec1003e00080050c3a030400740198c3a0acc1a8800900020014060800f026210b41e6815b038a1bbc2118621023e010c08284011b5e032c6f085ef145652c412b400f8012001412a8148800b0004004801f001e00143ab82350332276401e90f10032050c10080cb01e21cdc09340198002007c0048005046a00f416481b903321d5c00786ef0566006400e8127254e00cc3ed813101ea1844029401d8002002400c8005046a00f40dc81d50eae187414084b9072a09146a7862a80330004004801f000e001411a803d03720acc1e5800f04a221ec9538cc5252a287450b87e50fc6066c6f08c6b12ba2374040890d124e04b2002c0070382007c00782510186001400c81270b5e19940508a1d143e285c73a8e7d1c8631ac4bd8dd9057e00740ad831b1fe2003405585e30dbe246c4cd80fd0362016c1da401d800a006400e812680471844098401d803e003c0508a1d1a3a18a408f861102621a646e340198012) (ReplayFast.packedGroup 4 0x24006800b0262000400186ef040e047c0828c910afa105c3ed817f05250036004813b0001002e0048001033a069c0018d851a9e0524135815907e10006003801f03820acc0018005038a0d44216800103720f2c18092550772418c4ba897312e209fc6f08ca112be31ac9818dad22623ae4663819f01f608b409a80b103120934027812701d611dc12280891ab500061598001002e049c216800d02b616bc1a8800f11de007c00581c1085a003c6f08e7d0cca16bc00186f9000a07148bb85dd24d202bc24d822f0b39003e003801f038228745158cc705760622006c01f0012049c33285af00061bbc3aa800d0262483c531400d8012007c00280030eaa0964377885b19ae123c3ed81e50e390006004800700020acc0018005021e04c4006815b001e049c2d681fd002239f46f08daf023e004c3dc90f10f7600da009c049024e16b4001801307b20a7c80181fe802700240098049024e000c3778019048a02fc20184330cc242bc70b40198012000c37788550e6a1e441fe940104f607c2009c009000608ec13486ef0179003e0048003079a108c06d90f1049e021c099400d8012000c00287550c3a011c1348259024e07c42d6811f1a7236bc3508de10021000e00f80070186003c0ad800300260024003801f0006003c0ad800d034e)) (q (ReplayFast.packedGroup 3 0x240e0800700020e5c00186f9000a0714377800b03720c040068131001e1a641649111145228c4650897f119e44fc0a28011024e006c3328d130fb6073445c88c300ae063448692a88023002c0dc800d0262003c03f9110801f002c00081a70006003c3dc90f103da0a440a78e650d3608e466483d90f1600ea007c0090006000400581a7055e46640aa80b902c607b454e869b051e0f64119400d800e002400f8005038a002c0dc83010002069c00184c71b0a05241098297024e091c54e82c91db9002e0e0801f0002069c221819d001604c400686990b6a003c0938665050a39f468e8dc7023e01246d981aa801f) (ReplayFast.packedGroup 0 0x15003e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2471401 : (runProg 6 (evenMask 217) (s2471401,get4 s2471401 0) p2471401).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H4_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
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
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z255 := (m.upC 5 0 [7, 13] (by decide))
  have Z256 := (m.upC 5 0 [7, 21] (by decide))
  have Z257 := (m.upC 5 0 [7, 37] (by decide))
  have Z259 := (m.upC 5 0 [1, 21] (by decide))
  have Z260 := (m.upC 5 0 [1, 37] (by decide))
  have Z261 := (m.upC 5 0 [13, 21] (by decide))
  have Z263 := (m.upC 5 0 [21, 37] (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z271 := (m.upC 5 1 [7, 13] (by decide))
  have Z272 := (m.upC 5 1 [7, 21] (by decide))
  have Z273 := (m.upC 5 1 [7, 37] (by decide))
  have Z274 := (m.upC 5 1 [1, 13] (by decide))
  have Z275 := (m.upC 5 1 [1, 21] (by decide))
  have Z276 := (m.upC 5 1 [1, 37] (by decide))
  have Z277 := (m.upC 5 1 [13, 21] (by decide))
  have Z278 := (m.upC 5 1 [13, 37] (by decide))
  have Z279 := (m.upC 5 1 [21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [4, 7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.pinC 6 0 (by decide))
  have Z282 := (m.pinC 6 1 (by decide))
  have Z285 := (m.upC 6 0 [7, 14] (by decide))
  have Z286 := (m.upC 6 0 [7, 22] (by decide))
  have Z287 := (m.upC 6 0 [7, 38] (by decide))
  have Z293 := (m.upC 6 0 [2, 22] (by decide))
  have Z295 := (m.upC 6 0 [14, 22] (by decide))
  have Z296 := (m.upC 6 0 [14, 38] (by decide))
  have Z297 := (m.upC 6 0 [22, 38] (by decide))
  have Z298 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z301 := (m.upC 6 1 [7, 14] (by decide))
  have Z302 := (m.upC 6 1 [7, 22] (by decide))
  have Z303 := (m.upC 6 1 [7, 38] (by decide))
  have Z308 := (m.upC 6 1 [2, 14] (by decide))
  have Z309 := (m.upC 6 1 [2, 22] (by decide))
  have Z310 := (m.upC 6 1 [2, 38] (by decide))
  have Z311 := (m.upC 6 1 [14, 22] (by decide))
  have Z312 := (m.upC 6 1 [14, 38] (by decide))
  have Z313 := (m.upC 6 1 [22, 38] (by decide))
  have Z314 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z315 := (m.sepC 7 (by decide))
  have Z316 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z317 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z318 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z319 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z342 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z343 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z344 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z345 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z368 := (m.sepC 8 (by decide))
  have Z370 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z376 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z385 := (m.upC 8 0 [12, 0, 24] (by decide))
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
  have Z427 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z428 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z442 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z448 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z450 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z453 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z454 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z457 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z463 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z466 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z471 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z473 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z487 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z513 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z529 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z538 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z568 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z583 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z592 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z604 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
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
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z641 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z642 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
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
  have Z709 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z714 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z717 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z720 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z723 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z726 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z727 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z729 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z730 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z732 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z735 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z739 := (m.sepC 15 (by decide))
  have Z745 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z763 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z768 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z769 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z775 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z778 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z781 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z784 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z808 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z809 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z826 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z828 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z832 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z835 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z847 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z849 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z866 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z868 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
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
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z911 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z925 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z928 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z931 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z937 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z957 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z989 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z995 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1006 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1028 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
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
  have Z1055 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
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
  have Z1168 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1170 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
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
  have Z1249 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1251 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1252 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1260 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1261 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1263 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1297 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1300 := (m.upC 25 1 [24, 29, 17] (by decide))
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
  have Z1333 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1413 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1414 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1415 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1416 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1417 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1418 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1419 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1420 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1422 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1424 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1425 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1449 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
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
  have Z1483 := (m.upC 29 0 [28, 31, 21] (by decide))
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
  have Z1502 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1505 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1506 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1508 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1509 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1510 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1511 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1512 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1513 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1514 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1516 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1517 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1518 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1519 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1520 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1522 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1523 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1525 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1526 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1528 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1529 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1530 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1531 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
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
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1552 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1562 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1563 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1582 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1583 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1590 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1608 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1619 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1624 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1630 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1650 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1655 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1676 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1681 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1682 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1684 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1694 := (m.upC 33 0 [32, 35, 37] (by decide))
  have Z1695 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1699 := (m.upC 33 0 [32, 37, 49] (by decide))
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
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1772 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1775 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1821 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1822 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1842 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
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
  have Z1902 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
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
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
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
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2098 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2104 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2107 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2289 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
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
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2496 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2502 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2522 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2528 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2531 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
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
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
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
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2625 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2628 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2629 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2637 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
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
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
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
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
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
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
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
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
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
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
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
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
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
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3621 := (m.bitC 32 0 (by decide))
  have Z3623 := (m.bitC 32 1 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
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
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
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
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3896 := (m.pairC 1 0 2 1 (by decide))
  have Z3897 := (m.pairC 1 1 2 0 (by decide))
  have Z3900 := (m.pairC 1 0 7 1 (by decide))
  have Z3901 := (m.pairC 1 1 7 0 (by decide))
  have Z3902 := (m.pairC 1 1 7 1 (by decide))
  have Z3903 := (m.pairC 1 0 11 0 (by decide))
  have Z3904 := (m.pairC 1 1 11 0 (by decide))
  have Z3905 := (m.pairC 1 0 19 0 (by decide))
  have Z3906 := (m.pairC 1 1 19 0 (by decide))
  have Z3907 := (m.pairC 1 0 25 0 (by decide))
  have Z3908 := (m.pairC 1 1 25 0 (by decide))
  have Z3911 := (m.pairC 1 0 28 0 (by decide))
  have Z3912 := (m.pairC 1 1 28 0 (by decide))
  have Z3913 := (m.pairC 1 0 31 0 (by decide))
  have Z3914 := (m.pairC 1 1 31 0 (by decide))
  have Z3915 := (m.pairC 1 0 35 0 (by decide))
  have Z3916 := (m.pairC 1 1 35 0 (by decide))
  have Z3917 := (m.pairC 1 0 41 0 (by decide))
  have Z3918 := (m.pairC 1 1 41 0 (by decide))
  have Z3919 := (m.pairC 1 0 42 0 (by decide))
  have Z3920 := (m.pairC 1 1 42 0 (by decide))
  have Z3921 := (m.pairC 1 0 44 0 (by decide))
  have Z3922 := (m.pairC 1 1 44 0 (by decide))
  have Z3925 := (m.pairC 1 0 49 0 (by decide))
  have Z3926 := (m.pairC 1 1 49 0 (by decide))
  have Z3927 := (m.pairC 1 0 50 0 (by decide))
  have Z3928 := (m.pairC 1 1 50 0 (by decide))
  have Z3929 := (m.pairC 1 0 52 0 (by decide))
  have Z3930 := (m.pairC 1 1 52 0 (by decide))
  have Z3931 := (m.pairC 1 0 55 0 (by decide))
  have Z3932 := (m.pairC 1 1 55 0 (by decide))
  have Z3933 := (m.pairC 1 0 59 0 (by decide))
  have Z3934 := (m.pairC 1 1 59 0 (by decide))
  have Z3935 := (m.pairC 1 0 61 0 (by decide))
  have Z3936 := (m.pairC 1 1 61 0 (by decide))
  have Z3940 := (m.pairC 2 0 7 1 (by decide))
  have Z3941 := (m.pairC 2 1 7 0 (by decide))
  have Z3942 := (m.pairC 2 1 7 1 (by decide))
  have Z3943 := (m.pairC 2 0 11 0 (by decide))
  have Z3944 := (m.pairC 2 1 11 0 (by decide))
  have Z3945 := (m.pairC 2 0 19 0 (by decide))
  have Z3946 := (m.pairC 2 1 19 0 (by decide))
  have Z3947 := (m.pairC 2 0 25 0 (by decide))
  have Z3948 := (m.pairC 2 1 25 0 (by decide))
  have Z3951 := (m.pairC 2 0 28 0 (by decide))
  have Z3952 := (m.pairC 2 1 28 0 (by decide))
  have Z3953 := (m.pairC 2 0 31 0 (by decide))
  have Z3954 := (m.pairC 2 1 31 0 (by decide))
  have Z3955 := (m.pairC 2 0 35 0 (by decide))
  have Z3956 := (m.pairC 2 1 35 0 (by decide))
  have Z3957 := (m.pairC 2 0 41 0 (by decide))
  have Z3958 := (m.pairC 2 1 41 0 (by decide))
  have Z3959 := (m.pairC 2 0 42 0 (by decide))
  have Z3960 := (m.pairC 2 1 42 0 (by decide))
  have Z3961 := (m.pairC 2 0 44 0 (by decide))
  have Z3962 := (m.pairC 2 1 44 0 (by decide))
  have Z3965 := (m.pairC 2 0 49 0 (by decide))
  have Z3966 := (m.pairC 2 1 49 0 (by decide))
  have Z3967 := (m.pairC 2 0 50 0 (by decide))
  have Z3968 := (m.pairC 2 1 50 0 (by decide))
  have Z3969 := (m.pairC 2 0 52 0 (by decide))
  have Z3970 := (m.pairC 2 1 52 0 (by decide))
  have Z3971 := (m.pairC 2 0 55 0 (by decide))
  have Z3972 := (m.pairC 2 1 55 0 (by decide))
  have Z3973 := (m.pairC 2 0 59 0 (by decide))
  have Z3974 := (m.pairC 2 1 59 0 (by decide))
  have Z3975 := (m.pairC 2 0 61 0 (by decide))
  have Z3976 := (m.pairC 2 1 61 0 (by decide))
  have Z3979 := (m.pairC 7 0 11 0 (by decide))
  have Z3980 := (m.pairC 7 1 11 0 (by decide))
  have Z3981 := (m.pairC 7 0 19 0 (by decide))
  have Z3982 := (m.pairC 7 1 19 0 (by decide))
  have Z3983 := (m.pairC 7 0 25 0 (by decide))
  have Z3984 := (m.pairC 7 1 25 0 (by decide))
  have Z3987 := (m.pairC 7 0 28 0 (by decide))
  have Z3988 := (m.pairC 7 1 28 0 (by decide))
  have Z3989 := (m.pairC 7 0 31 0 (by decide))
  have Z3990 := (m.pairC 7 1 31 0 (by decide))
  have Z3991 := (m.pairC 7 0 35 0 (by decide))
  have Z3992 := (m.pairC 7 1 35 0 (by decide))
  have Z3993 := (m.pairC 7 0 41 0 (by decide))
  have Z3994 := (m.pairC 7 1 41 0 (by decide))
  have Z3995 := (m.pairC 7 0 42 0 (by decide))
  have Z3996 := (m.pairC 7 1 42 0 (by decide))
  have Z3997 := (m.pairC 7 0 44 0 (by decide))
  have Z3998 := (m.pairC 7 1 44 0 (by decide))
  have Z4001 := (m.pairC 7 0 49 0 (by decide))
  have Z4002 := (m.pairC 7 1 49 0 (by decide))
  have Z4003 := (m.pairC 7 0 50 0 (by decide))
  have Z4004 := (m.pairC 7 1 50 0 (by decide))
  have Z4005 := (m.pairC 7 0 52 0 (by decide))
  have Z4006 := (m.pairC 7 1 52 0 (by decide))
  have Z4007 := (m.pairC 7 0 55 0 (by decide))
  have Z4008 := (m.pairC 7 1 55 0 (by decide))
  have Z4009 := (m.pairC 7 0 59 0 (by decide))
  have Z4010 := (m.pairC 7 1 59 0 (by decide))
  have Z4011 := (m.pairC 7 0 61 0 (by decide))
  have Z4012 := (m.pairC 7 1 61 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4019 := (m.pairC 11 0 31 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4035 := (m.pairC 19 0 31 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4038 := (m.pairC 19 0 42 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4050 := (m.pairC 25 0 31 0 (by decide))
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4053 := (m.pairC 25 0 42 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4077 := (m.pairC 28 0 31 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4090 := (m.pairC 31 0 35 0 (by decide))
  have Z4091 := (m.pairC 31 0 41 0 (by decide))
  have Z4092 := (m.pairC 31 0 42 0 (by decide))
  have Z4093 := (m.pairC 31 0 44 0 (by decide))
  have Z4095 := (m.pairC 31 0 49 0 (by decide))
  have Z4096 := (m.pairC 31 0 50 0 (by decide))
  have Z4097 := (m.pairC 31 0 52 0 (by decide))
  have Z4098 := (m.pairC 31 0 55 0 (by decide))
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 50 0 (by decide))
  have Z4148 := (m.pairC 49 0 52 0 (by decide))
  have Z4149 := (m.pairC 49 0 55 0 (by decide))
  have Z4150 := (m.pairC 49 0 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 59 0 (by decide))
  have Z4156 := (m.pairC 50 0 61 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4159 := (m.pairC 52 0 59 0 (by decide))
  have Z4160 := (m.pairC 52 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  intro h27 h28 h44 h52 h53 h58 h59 h61 h63 h64 h91 h108 h112 h122 h125 h188
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u53 := negOk (f:=f) (i:=53) (fun eq => h53 ((cell (p:=z) (x:=52) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := negOk (f:=f) (i:=188) (fun eq => h188 ((endpointIff z 59 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u48 := (R u112 Z2435 112)
  have u57 := Z2912
  have u121 := Z2913
  have u60 := (R (R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64) u188 188)
  have u127 := (R u63 Z3211 63)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2471401 := ⟨⟨⟨⟨⟨⟨(R u1 Z10 1),(R Z2857 u127 127),(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z854,Z3831,Z854,Z854⟩,Z1520,(R Z2196 u59 59)⟩,⟨⟨(R u7 (R Z298 u5 5) 7),Z3198,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨Z1006,Z3944,Z1006,Z1006⟩,(R u1 Z1656 1),Z2362⟩,⟨⟨(R u27 Z480 27),Z3436,(R u27 Z480 27),(R u27 Z480 27)⟩,⟨Z1181,Z4021,Z1181,Z1181⟩,(R Z1821 u44 44),Z2560⟩,⟨⟨(R u70 Z673 70),Z3632,(R u70 Z673 70),(R u70 Z673 70)⟩,⟨Z1416,Z4113,Z1416,Z1416⟩,(R u71 Z1993 71),Z2698⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z2891,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z889,Z3878,Z889,Z889⟩,(R u27 Z1539 27),(R u112 (R u108 Z2262 108) 112)⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3303,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨(R u6 Z1063 6),Z3962,(R u6 Z1063 6),(R u6 Z1063 6)⟩,Z1701,(R u63 Z2399 63)⟩,⟨⟨Z538,Z3498,Z538,Z538⟩,⟨Z1215,Z4041,Z1215,Z1215⟩,(R (R Z1875 u5 5) u53 53),(R Z2592 u122 122)⟩,⟨⟨(R u7 Z706 7),Z3690,(R u7 Z706 7),(R u7 Z706 7)⟩,⟨(R Z1451 u61 61),Z4134,(R Z1451 u61 61),(R Z1451 u61 61)⟩,(R u112 Z2048 112),Z2766⟩⟩,⟨⟨⟨Z141,(R u57 Z2926 57),Z141,Z141⟩,⟨Z925,Z3905,Z925,Z925⟩,(R (R Z1586 u91 91) u127 127),(R Z2302 u61 61)⟩,⟨⟨(R u65 Z405 65),Z3325,(R u65 Z405 65),(R u65 Z405 65)⟩,⟨(R u70 Z1102 70),Z3982,(R u70 Z1102 70),(R u70 Z1102 70)⟩,Z1736,(R u112 (R u108 Z2468 108) 112)⟩,⟨⟨(R Z601 u5 5),Z3546,(R Z601 u5 5),(R Z601 u5 5)⟩,⟨(R Z1263 u91 91),(R Z4060 u60 60),(R Z1263 u91 91),(R Z1263 u91 91)⟩,(R u6 Z1912 6),Z2637⟩,⟨⟨(R Z763 u48 48),Z3735,(R Z763 u48 48),(R Z763 u48 48)⟩,⟨(R Z1479 u125 125),(R Z4160 u53 53),(R Z1479 u125 125),(R Z1479 u125 125)⟩,(R u121 Z2096 121),Z2790⟩⟩,⟨⟨⟨(R u70 Z272 70),(R u108 Z3084 108),(R u70 Z272 70),(R u70 Z272 70)⟩,⟨Z978,Z3925,Z978,Z978⟩,Z1623,Z2329⟩,⟨⟨Z443,Z3380,Z443,Z443⟩,⟨(R u71 Z1144 71),Z4002,(R u71 Z1144 71),(R u71 Z1144 71)⟩,Z1772,(R u57 Z2502 57)⟩,⟨⟨Z633,Z3593,Z633,Z633⟩,⟨(R Z1317 u122 122),Z4093,(R Z1317 u122 122),(R Z1317 u122 122)⟩,(R u70 Z1949 70),Z2682⟩,⟨⟨(R u1 Z806 1),Z3784,(R u1 Z806 1),(R u1 Z806 1)⟩,Z1499,(R (R Z2141 u44 44) u58 58),Z2813⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z2863,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z863,Z3839,Z863,Z863⟩,Z1526,Z2222⟩,⟨⟨(R u71 Z308 71),(R (R Z3207 u122 122) u125 125),(R u71 Z308 71),(R u71 Z308 71)⟩,⟨Z1034,Z3948,Z1034,Z1034⟩,(R u65 Z1673 65),(R u112 Z2367 112)⟩,⟨⟨(R u27 Z490 27),Z3443,(R u27 Z490 27),(R u27 Z490 27)⟩,⟨Z1191,Z4026,Z1191,Z1191⟩,(R (R Z1825 u44 44) u52 52),(R Z2566 u58 58)⟩,⟨⟨(R u70 Z679 70),Z3644,(R u70 Z679 70),(R u70 Z679 70)⟩,⟨Z1420,(R Z4118 u53 53),Z1420,Z1420⟩,(R u71 Z2000 71),Z2730⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z2897,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z896,Z3882,Z896,Z896⟩,(R u63 Z1544 63),(R u112 (R u108 Z2267 108) 112)⟩,⟨⟨Z368,(R u112 Z3307 112),Z368,Z368⟩,⟨(R u6 Z1073 6),Z3968,(R u6 Z1073 6),(R u6 Z1073 6)⟩,Z1710,(R u112 Z2410 112)⟩,⟨⟨(R (R Z553 u28 28) u44 44),Z3508,(R (R Z553 u28 28) u44 44),(R (R Z553 u28 28) u44 44)⟩,⟨(R u57 Z1225 57),(R Z4045 u60 60),(R u57 Z1225 57),(R u57 Z1225 57)⟩,Z1881,Z2610⟩,⟨⟨(R u71 Z720 71),Z3708,(R u71 Z720 71),(R u71 Z720 71)⟩,⟨Z1456,Z4138,Z1456,Z1456⟩,Z2060,Z2771⟩⟩,⟨⟨⟨Z187,(R u121 Z2936 121),Z187,Z187⟩,⟨(R Z945 u91 91),Z3911,(R Z945 u91 91),(R Z945 u91 91)⟩,Z1595,Z2307⟩,⟨⟨Z417,Z3333,Z417,Z417⟩,⟨(R u7 Z1113 7),Z3988,(R u7 Z1113 7),(R u7 Z1113 7)⟩,Z1744,(R u112 (R u108 Z2472 108) 112)⟩,⟨⟨Z610,Z3566,Z610,Z610⟩,⟨(R (R Z1291 u28 28) u58 58),Z4079,(R (R Z1291 u28 28) u58 58),(R (R Z1291 u28 28) u58 58)⟩,(R u6 Z1920 6),Z2643⟩,⟨⟨(R u112 Z772 112),Z3746,(R u112 Z772 112),(R u112 Z772 112)⟩,Z1483,(R u121 Z2104 121),Z2794⟩⟩,⟨⟨⟨(R u70 Z276 70),(R u108 Z3088 108),(R u70 Z276 70),(R u70 Z276 70)⟩,⟨Z986,(R Z3929 u53 53),Z986,Z986⟩,Z1630,Z2337⟩,⟨⟨Z454,Z3386,Z454,Z454⟩,⟨(R u71 Z1152 71),(R Z4006 u53 53),(R u71 Z1152 71),(R u71 Z1152 71)⟩,Z1784,(R u121 Z2519 121)⟩,⟨⟨(R u6 Z642 6),Z3599,(R u6 Z642 6),(R u6 Z642 6)⟩,⟨(R Z1321 u122 122),Z4098,(R Z1321 u122 122),(R Z1321 u122 122)⟩,Z1958,Z2686⟩,⟨⟨Z814,Z3791,Z814,Z814⟩,Z1506,(R u108 Z2154 108),(R u63 Z2824 63)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z2882 u52 52),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z873,Z3861,Z873,Z873⟩,Z1531,(R u112 (R u108 Z2254 108) 112)⟩,⟨⟨(R u71 Z312 71),(R (R u63 (R (R Z3232 u59 59) u61 61) 63) u64 64),(R u71 Z312 71),(R u71 Z312 71)⟩,⟨Z1041,Z3954,Z1041,Z1041⟩,(R u65 Z1682 65),Z2372⟩,⟨⟨Z513,Z3469,Z513,Z513⟩,⟨Z1198,Z4030,Z1198,Z1198⟩,Z1829,Z2577⟩,⟨⟨(R u7 Z691 7),Z3654,(R u7 Z691 7),(R u7 Z691 7)⟩,⟨(R Z1424 u91 91),Z4123,(R Z1424 u91 91),(R Z1424 u91 91)⟩,Z2005,(R Z2747 u125 125)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z2903,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z902,Z3886,Z902,Z902⟩,(R u63 Z1550 63),Z2276⟩,⟨⟨(R u1 Z379 1),(R Z3312 u127 127),(R u1 Z379 1),(R u1 Z379 1)⟩,⟨(R u70 Z1086 70),Z3972,(R u70 Z1086 70),(R u70 Z1086 70)⟩,Z1721,Z2419⟩,⟨⟨(R u108 Z569 108),Z3514,(R u108 Z569 108),(R u108 Z569 108)⟩,⟨(R u57 (R u27 Z1232 27) 57),Z4051,(R u57 (R u27 Z1232 27) 57),(R u57 (R u27 Z1232 27) 57)⟩,Z1889,(R (R Z2618 u52 52) u59 59)⟩,⟨⟨(R u71 Z729 71),Z3715,(R u71 Z729 71),(R u71 Z729 71)⟩,⟨Z1462,(R Z4150 u60 60),Z1462,Z1462⟩,(R u57 Z2072 57),Z2781⟩⟩,⟨⟨⟨(R u6 Z256 6),(R u121 Z2943 121),(R u6 Z256 6),(R u6 Z256 6)⟩,⟨Z951,Z3915,Z951,Z951⟩,(R Z1611 u64 64),Z2315⟩,⟨⟨Z427,Z3341,Z427,Z427⟩,⟨(R u7 Z1122 7),Z3992,(R u7 Z1122 7),(R u7 Z1122 7)⟩,Z1749,(R u112 Z2476 112)⟩,⟨⟨Z618,Z3572,Z618,Z618⟩,⟨(R (R Z1295 u28 28) u58 58),Z4084,(R (R Z1295 u28 28) u58 58),(R (R Z1295 u28 28) u58 58)⟩,(R u6 Z1925 6),Z2674⟩,⟨⟨(R u112 Z781 112),Z3763,(R u112 Z781 112),(R u112 Z781 112)⟩,Z1488,Z2112,Z2801⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),(R u108 Z3098 108),(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨Z995,(R Z3933 u60 60),Z995,Z995⟩,Z1637,(R Z2351 u48 48)⟩,⟨⟨Z466,Z3415,Z466,Z466⟩,⟨Z1158,(R Z4010 u60 60),Z1158,Z1158⟩,Z1795,(R u121 Z2528 121)⟩,⟨⟨(R u6 Z650 6),Z3614,(R u6 Z650 6),(R u6 Z650 6)⟩,⟨(R (R (R u27 Z1345 27) u28 28) u59 59),Z4103,(R (R (R u27 Z1345 27) u28 28) u59 59),(R (R (R u27 Z1345 27) u28 28) u59 59)⟩,(R u7 Z1971 7),Z2690⟩,⟨⟨(R u65 Z828 65),Z3823,(R u65 Z828 65),(R u65 Z828 65)⟩,Z1511,Z2170,Z2836⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z2886,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z880,Z3874,Z880,Z880⟩,(R u27 Z1535 27),(R u108 Z2258 108)⟩,⟨⟨(R u7 (R u6 Z316 6) 7),(R (R u63 (R Z3236 u59 59) 63) u64 64),(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨(R Z1051 u69 69),Z3958,(R Z1051 u69 69),(R Z1051 u69 69)⟩,Z1694,(R u63 Z2394 63)⟩,⟨⟨(R Z526 u91 91),Z3488,(R Z526 u91 91),(R Z526 u91 91)⟩,⟨Z1207,Z4036,Z1207,Z1207⟩,(R u108 Z1840 108),Z2586⟩,⟨⟨(R u7 Z700 7),Z3661,(R u7 Z700 7),(R u7 Z700 7)⟩,⟨Z1431,Z4128,Z1431,Z1431⟩,(R Z2033 u48 48),(R Z2752 u125 125)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z2908,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z911,Z3901,Z911,Z911⟩,Z1563,(R Z2297 u61 61)⟩,⟨⟨(R u65 Z396 65),Z3320,(R u65 Z396 65),(R u65 Z396 65)⟩,⟨(R u70 Z1095 70),Z3976,(R u70 Z1095 70),(R u70 Z1095 70)⟩,Z1727,(R u112 Z2464 112)⟩,⟨⟨Z590,Z3521,Z590,Z590⟩,⟨(R u121 Z1251 121),Z4056,(R u121 Z1251 121),(R u121 Z1251 121)⟩,(R Z1900 u69 69),Z2627⟩,⟨⟨Z739,Z3721,Z739,Z739⟩,⟨Z1471,(R Z4155 u60 60),Z1471,Z1471⟩,(R u57 Z2080 57),Z2785⟩⟩,⟨⟨⟨(R u6 Z261 6),(R u121 Z3028 121),(R u6 Z261 6),(R u6 Z261 6)⟩,⟨(R Z974 u52 52),Z3919,(R Z974 u52 52),(R Z974 u52 52)⟩,Z1618,(R Z2325 u125 125)⟩,⟨⟨Z434,Z3373,Z434,Z434⟩,⟨(R u7 Z1129 7),Z3996,(R u7 Z1129 7),(R u7 Z1129 7)⟩,Z1760,Z2488⟩,⟨⟨(R Z627 u69 69),Z3578,(R Z627 u69 69),(R Z627 u69 69)⟩,⟨Z1306,Z4088,Z1306,Z1306⟩,(R u70 Z1941 70),Z2678⟩,⟨⟨(R u1 Z795 1),Z3778,(R u1 Z795 1),(R u1 Z795 1)⟩,Z1493,Z2126,Z2805⟩⟩,⟨⟨⟨(R u7 Z293 7),(R (R (R Z3179 u58 58) u61 61) u64 64),(R u7 Z293 7),(R u7 Z293 7)⟩,⟨Z1001,Z3940,Z1001,Z1001⟩,(R u1 Z1644 1),(R u112 Z2358 112)⟩,⟨⟨Z473,Z3427,Z473,Z473⟩,⟨Z1172,Z4016,Z1172,Z1172⟩,Z1799,Z2541⟩,⟨⟨(R u70 Z664 70),Z3619,(R u70 Z664 70),(R u70 Z664 70)⟩,⟨Z1412,(R Z4108 u53 53),Z1412,Z1412⟩,(R u7 Z1977 7),Z2694⟩,⟨⟨Z840,Z3827,Z840,Z840⟩,Z1516,(R (R Z2191 u44 44) u59 59),Z2845⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),(R Z2858 u127 127),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z856,Z3833,Z856,Z856⟩,Z1522,(R u108 Z2198 108)⟩,⟨⟨(R u71 Z301 71),Z3199,(R u71 Z301 71),(R u71 Z301 71)⟩,⟨(R (R Z1027 u5 5) u53 53),Z3945,(R (R Z1027 u5 5) u53 53),(R (R Z1027 u5 5) u53 53)⟩,(R u1 Z1659 1),Z2363⟩,⟨⟨Z481,Z3437,Z481,Z481⟩,⟨Z1184,Z4022,Z1184,Z1184⟩,(R Z1822 u52 52),(R (R Z2562 u52 52) u58 58)⟩,⟨⟨(R u70 Z674 70),Z3633,(R u70 Z674 70),(R u70 Z674 70)⟩,⟨Z1417,Z4114,Z1417,Z1417⟩,(R u71 Z1994 71),Z2699⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z2892,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z892,Z3879,Z892,Z892⟩,(R u27 Z1540 27),(R u108 Z2263 108)⟩,⟨⟨(R u71 (R u70 Z343 70) 71),(R u112 Z3304 112),(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨(R u6 Z1067 6),Z3965,(R u6 Z1067 6),(R u6 Z1067 6)⟩,Z1704,(R u63 Z2401 63)⟩,⟨⟨(R (R Z550 u28 28) u44 44),Z3500,(R (R Z550 u28 28) u44 44),(R (R Z550 u28 28) u44 44)⟩,⟨Z1216,Z4042,Z1216,Z1216⟩,(R (R Z1876 u5 5) u53 53),(R Z2593 u122 122)⟩,⟨⟨Z709,Z3691,Z709,Z709⟩,⟨(R Z1452 u61 61),(R Z4135 u53 53),(R Z1452 u61 61),(R Z1452 u61 61)⟩,Z2049,Z2767⟩⟩,⟨⟨⟨Z161,(R u57 Z2927 57),Z161,Z161⟩,⟨Z928,Z3906,Z928,Z928⟩,Z1587,Z2303⟩,⟨⟨(R u65 Z408 65),Z3327,(R u65 Z408 65),(R u65 Z408 65)⟩,⟨(R u70 Z1103 70),Z3983,(R u70 Z1103 70),(R u70 Z1103 70)⟩,Z1741,(R u112 Z2469 112)⟩,⟨⟨(R Z602 u5 5),Z3550,(R Z602 u5 5),(R Z602 u5 5)⟩,⟨Z1269,Z4061,Z1269,Z1269⟩,(R u6 Z1914 6),Z2639⟩,⟨⟨Z768,Z3737,Z768,Z768⟩,⟨(R Z1480 u125 125),(R Z4162 u60 60),(R Z1480 u125 125),(R Z1480 u125 125)⟩,(R u121 Z2098 121),Z2791⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3085,(R u70 Z273 70),(R u70 Z273 70)⟩,⟨Z979,Z3926,Z979,Z979⟩,Z1624,Z2334⟩,⟨⟨Z448,Z3382,Z448,Z448⟩,⟨(R u71 Z1146 71),Z4003,(R u71 Z1146 71),(R u71 Z1146 71)⟩,Z1775,(R u57 Z2503 57)⟩,⟨⟨(R u6 Z635 6),Z3595,(R u6 Z635 6),(R u6 Z635 6)⟩,⟨(R Z1318 u122 122),Z4095,(R Z1318 u122 122),(R Z1318 u122 122)⟩,(R u70 Z1950 70),Z2683⟩,⟨⟨(R u1 Z808 1),Z3786,(R u1 Z808 1),(R u1 Z808 1)⟩,Z1500,(R Z2142 u58 58),(R u63 Z2814 63)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z2869,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z866,Z3840,Z866,Z866⟩,Z1528,(R u112 (R u108 Z2250 108) 112)⟩,⟨⟨(R u71 Z309 71),(R (R Z3209 u122 122) u125 125),(R u71 Z309 71),(R u71 Z309 71)⟩,⟨Z1035,Z3951,Z1035,Z1035⟩,(R u65 Z1676 65),(R u112 Z2368 112)⟩,⟨⟨(R u27 Z493 27),Z3445,(R u27 Z493 27),(R u27 Z493 27)⟩,⟨Z1193,(R Z4027 u53 53),Z1193,Z1193⟩,Z1826,(R (R Z2567 u52 52) u58 58)⟩,⟨⟨Z682,Z3645,Z682,Z682⟩,⟨Z1421,Z4119,Z1421,Z1421⟩,(R u71 Z2002 71),Z2736⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z2898,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z897,Z3883,Z897,Z897⟩,(R u27 Z1545 27),(R u112 (R u108 Z2268 108) 112)⟩,⟨⟨(R u1 Z370 1),Z3308,(R u1 Z370 1),(R u1 Z370 1)⟩,⟨(R u6 Z1074 6),(R Z3969 u53 53),(R u6 Z1074 6),(R u6 Z1074 6)⟩,Z1715,(R u112 Z2412 112)⟩,⟨⟨Z564,Z3509,Z564,Z564⟩,⟨(R u57 Z1226 57),Z4046,(R u57 Z1226 57),(R u57 Z1226 57)⟩,Z1883,Z2613⟩,⟨⟨(R u71 Z723 71),Z3710,(R u71 Z723 71),(R u71 Z723 71)⟩,⟨Z1457,Z4147,Z1457,Z1457⟩,Z2064,(R Z2776 u53 53)⟩⟩,⟨⟨⟨Z189,(R u121 Z2937 121),Z189,Z189⟩,⟨(R Z948 u91 91),Z3912,(R Z948 u91 91),(R Z948 u91 91)⟩,(R Z1608 u28 28),Z2309⟩,⟨⟨Z421,Z3335,Z421,Z421⟩,⟨(R u7 Z1116 7),Z3989,(R u7 Z1116 7),(R u7 Z1116 7)⟩,Z1745,(R u112 (R u108 Z2473 108) 112)⟩,⟨⟨Z612,Z3568,Z612,Z612⟩,⟨(R (R Z1292 u28 28) u58 58),Z4080,(R (R Z1292 u28 28) u58 58),(R (R Z1292 u28 28) u58 58)⟩,(R u6 Z1921 6),Z2644⟩,⟨⟨(R u112 Z775 112),Z3749,(R u112 Z775 112),(R u112 Z775 112)⟩,Z1485,(R u121 Z2106 121),Z2796⟩⟩,⟨⟨⟨(R u70 Z277 70),(R u108 Z3095 108),(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z988,(R Z3930 u53 53),Z988,Z988⟩,Z1634,Z2339⟩,⟨⟨Z457,Z3388,Z457,Z457⟩,⟨(R u71 Z1153 71),Z4007,(R u71 Z1153 71),(R u71 Z1153 71)⟩,Z1786,(R u121 Z2522 121)⟩,⟨⟨(R u6 Z644 6),Z3602,(R u6 Z644 6),(R u6 Z644 6)⟩,⟨(R u27 Z1333 27),(R Z4099 u60 60),(R u27 Z1333 27),(R u27 Z1333 27)⟩,(R u7 Z1965 7),Z2687⟩,⟨⟨(R u65 Z821 65),Z3792,(R u65 Z821 65),(R u65 Z821 65)⟩,Z1508,(R u108 Z2158 108),(R Z2829 u53 53)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z2883 u64 64),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z875,Z3866,Z875,Z875⟩,Z1532,(R u112 (R u108 Z2255 108) 112)⟩,⟨⟨(R u71 Z313 71),(R (R u63 (R (R Z3233 u59 59) u61 61) 63) u64 64),(R u71 Z313 71),(R u71 Z313 71)⟩,⟨Z1043,Z3955,Z1043,Z1043⟩,(R u65 Z1684 65),Z2374⟩,⟨⟨(R Z521 u91 91),Z3470,(R Z521 u91 91),(R Z521 u91 91)⟩,⟨Z1200,Z4032,Z1200,Z1200⟩,(R u108 Z1836 108),Z2579⟩,⟨⟨(R u7 Z694 7),Z3656,(R u7 Z694 7),(R u7 Z694 7)⟩,⟨(R Z1425 u91 91),Z4125,(R Z1425 u91 91),(R Z1425 u91 91)⟩,Z2011,(R Z2748 u125 125)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z2904,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u27 Z903 27),Z3896,(R u27 Z903 27),(R u27 Z903 27)⟩,(R u63 (R u27 Z1552 27) 63),Z2280⟩,⟨⟨(R u1 Z385 1),Z3317,(R u1 Z385 1),(R u1 Z385 1)⟩,⟨(R u70 Z1089 70),(R Z3973 u60 60),(R u70 Z1089 70),(R u70 Z1089 70)⟩,Z1722,Z2421⟩,⟨⟨Z574,Z3515,Z574,Z574⟩,⟨(R u57 Z1234 57),Z4052,(R u57 Z1234 57),(R u57 Z1234 57)⟩,Z1890,(R (R Z2619 u52 52) u59 59)⟩,⟨⟨(R u71 Z730 71),Z3716,(R u71 Z730 71),(R u71 Z730 71)⟩,⟨Z1465,Z4151,Z1465,Z1465⟩,(R u57 Z2074 57),Z2782⟩⟩,⟨⟨⟨(R u6 Z257 6),(R u121 Z2944 121),(R u6 Z257 6),(R u6 Z257 6)⟩,⟨Z952,Z3916,Z952,Z952⟩,(R (R Z1612 u28 28) u64 64),Z2317⟩,⟨⟨Z428,Z3351,Z428,Z428⟩,⟨(R u7 Z1124 7),Z3993,(R u7 Z1124 7),(R u7 Z1124 7)⟩,Z1751,(R u112 (R u108 Z2479 108) 112)⟩,⟨⟨Z619,Z3574,Z619,Z619⟩,⟨Z1297,(R Z4085 u53 53),Z1297,Z1297⟩,(R u70 Z1935 70),Z2675⟩,⟨⟨(R u112 Z784 112),Z3773,(R u112 Z784 112),(R u112 Z784 112)⟩,Z1490,Z2117,Z2802⟩⟩,⟨⟨⟨(R u7 Z285 7),(R Z3100 u122 122),(R u7 Z285 7),(R u7 Z285 7)⟩,⟨Z998,(R Z3934 u60 60),Z998,Z998⟩,Z1638,(R Z2353 u48 48)⟩,⟨⟨Z468,Z3417,Z468,Z468⟩,⟨Z1163,Z4011,Z1163,Z1163⟩,Z1796,(R u121 Z2529 121)⟩,⟨⟨(R u6 Z651 6),Z3615,(R u6 Z651 6),(R u6 Z651 6)⟩,⟨(R (R (R u27 Z1346 27) u28 28) u59 59),Z4104,(R (R (R u27 Z1346 27) u28 28) u59 59),(R (R (R u27 Z1346 27) u28 28) u59 59)⟩,(R u7 Z1973 7),Z2691⟩,⟨⟨(R u65 Z830 65),Z3824,(R u65 Z830 65),(R u65 Z830 65)⟩,Z1512,Z2181,Z2838⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z2887,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z882,Z3875,Z882,Z882⟩,Z1536,(R u108 Z2259 108)⟩,⟨⟨(R u7 (R u6 Z317 6) 7),(R u63 (R (R Z3237 u59 59) u61 61) 63),(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨(R Z1053 u69 69),Z3959,(R Z1053 u69 69),(R Z1053 u69 69)⟩,Z1695,Z2395⟩,⟨⟨Z527,Z3489,Z527,Z527⟩,⟨Z1210,Z4037,Z1210,Z1210⟩,(R u108 Z1842 108),(R Z2588 u122 122)⟩,⟨⟨(R u7 Z701 7),Z3663,(R u7 Z701 7),(R u7 Z701 7)⟩,⟨Z1434,(R Z4129 u60 60),Z1434,Z1434⟩,(R Z2035 u48 48),Z2753⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z2909,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u27 Z913 27),Z3902,(R u27 Z913 27),(R u27 Z913 27)⟩,(R (R Z1582 u91 91) u127 127),(R Z2299 u61 61)⟩,⟨⟨(R u65 Z399 65),Z3321,(R u65 Z399 65),(R u65 Z399 65)⟩,⟨(R u70 Z1097 70),Z3979,(R u70 Z1097 70),(R u70 Z1097 70)⟩,Z1730,(R u112 Z2465 112)⟩,⟨⟨Z592,Z3522,Z592,Z592⟩,⟨(R u121 Z1252 121),Z4057,(R u121 Z1252 121),(R u121 Z1252 121)⟩,(R Z1901 u69 69),Z2628⟩,⟨⟨Z745,Z3722,Z745,Z745⟩,⟨(R Z1476 u125 125),Z4156,(R Z1476 u125 125),(R Z1476 u125 125)⟩,(R u57 Z2081 57),Z2786⟩⟩,⟨⟨⟨(R u6 Z263 6),(R u121 Z3039 121),(R u6 Z263 6),(R u6 Z263 6)⟩,⟨(R (R Z975 u28 28) u52 52),Z3920,(R (R Z975 u28 28) u52 52),(R (R Z975 u28 28) u52 52)⟩,Z1619,(R Z2326 u125 125)⟩,⟨⟨Z437,Z3375,Z437,Z437⟩,⟨(R u7 Z1130 7),Z3997,(R u7 Z1130 7),(R u7 Z1130 7)⟩,Z1763,(R u57 Z2490 57)⟩,⟨⟨(R Z628 u69 69),Z3579,(R Z628 u69 69),(R Z628 u69 69)⟩,⟨Z1307,Z4090,Z1307,Z1307⟩,(R u70 Z1944 70),Z2679⟩,⟨⟨(R u1 Z798 1),Z3780,(R u1 Z798 1),(R u1 Z798 1)⟩,Z1494,Z2135,Z2806⟩⟩,⟨⟨⟨(R u7 Z295 7),(R (R (R Z3180 u58 58) u61 61) u64 64),(R u7 Z295 7),(R u7 Z295 7)⟩,⟨Z1002,Z3941,Z1002,Z1002⟩,(R u1 Z1647 1),(R u112 Z2359 112)⟩,⟨⟨Z474,Z3432,Z474,Z474⟩,⟨Z1174,Z4018,Z1174,Z1174⟩,Z1800,Z2547⟩,⟨⟨(R u70 Z667 70),Z3620,(R u70 Z667 70),(R u70 Z667 70)⟩,⟨Z1413,Z4109,Z1413,Z1413⟩,(R u7 Z1978 7),Z2695⟩,⟨⟨Z845,Z3828,Z845,Z845⟩,Z1517,(R (R Z2193 u44 44) u59 59),(R Z2853 u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z2859,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z858,Z3835,Z858,Z858⟩,Z1523,(R u108 Z2201 108)⟩,⟨⟨(R u71 Z302 71),(R (R Z3205 u122 122) u125 125),(R u71 Z302 71),(R u71 Z302 71)⟩,⟨(R (R Z1028 u5 5) u53 53),Z3946,(R (R Z1028 u5 5) u53 53),(R (R Z1028 u5 5) u53 53)⟩,Z1661,Z2365⟩,⟨⟨(R u27 Z484 27),Z3439,(R u27 Z484 27),(R u27 Z484 27)⟩,⟨Z1187,Z4023,Z1187,Z1187⟩,(R (R Z1823 u44 44) u52 52),(R (R Z2563 u52 52) u58 58)⟩,⟨⟨(R u70 Z676 70),Z3641,(R u70 Z676 70),(R u70 Z676 70)⟩,⟨Z1418,Z4116,Z1418,Z1418⟩,(R u71 Z1997 71),Z2727⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z2895,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z894,Z3880,Z894,Z894⟩,(R u63 (R u27 Z1541 27) 63),(R u108 Z2265 108)⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3305,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨(R u6 Z1069 6),Z3966,(R u6 Z1069 6),(R u6 Z1069 6)⟩,Z1705,(R Z2404 u48 48)⟩,⟨⟨(R (R Z551 u28 28) u44 44),Z3501,(R (R Z551 u28 28) u44 44),(R (R Z551 u28 28) u44 44)⟩,⟨(R u57 (R u27 Z1220 27) 57),(R Z4043 u53 53),(R u57 (R u27 Z1220 27) 57),(R u57 (R u27 Z1220 27) 57)⟩,Z1879,Z2594⟩,⟨⟨(R u71 Z714 71),Z3696,(R u71 Z714 71),(R u71 Z714 71)⟩,⟨(R Z1453 u61 61),Z4136,(R Z1453 u61 61),(R Z1453 u61 61)⟩,(R u112 Z2051 112),Z2768⟩⟩,⟨⟨⟨Z162,(R u57 Z2928 57),Z162,Z162⟩,⟨Z931,Z3907,Z931,Z931⟩,Z1589,Z2304⟩,⟨⟨(R u65 Z411 65),Z3328,(R u65 Z411 65),(R u65 Z411 65)⟩,⟨Z1105,Z3984,Z1105,Z1105⟩,Z1742,(R u112 Z2470 112)⟩,⟨⟨(R Z604 u5 5),Z3563,(R Z604 u5 5),(R Z604 u5 5)⟩,⟨Z1275,Z4077,Z1275,Z1275⟩,(R u6 Z1915 6),Z2641⟩,⟨⟨(R u112 Z769 112),Z3739,(R u112 Z769 112),(R u112 Z769 112)⟩,⟨Z1481,Z4163,Z1481,Z1481⟩,(R u121 Z2100 121),Z2792⟩⟩,⟨⟨⟨(R u70 Z274 70),(R u108 Z3086 108),(R u70 Z274 70),(R u70 Z274 70)⟩,⟨Z981,Z3927,Z981,Z981⟩,Z1626,Z2335⟩,⟨⟨Z450,Z3384,Z450,Z450⟩,⟨(R u71 Z1148 71),Z4004,(R u71 Z1148 71),(R u71 Z1148 71)⟩,Z1778,(R Z2511 u53 53)⟩,⟨⟨(R u6 Z638 6),Z3596,(R u6 Z638 6),(R u6 Z638 6)⟩,⟨(R Z1319 u122 122),Z4096,(R Z1319 u122 122),(R Z1319 u122 122)⟩,(R u70 Z1951 70),Z2684⟩,⟨⟨(R u1 Z809 1),Z3787,(R u1 Z809 1),(R u1 Z809 1)⟩,Z1502,(R (R Z2143 u44 44) u58 58),(R u63 Z2815 63)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z2880 u52 52) u64 64),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z868,Z3841,Z868,Z868⟩,Z1529,(R u108 Z2252 108)⟩,⟨⟨(R u71 Z310 71),(R Z3210 u122 122),(R u71 Z310 71),(R u71 Z310 71)⟩,⟨Z1037,Z3952,Z1037,Z1037⟩,(R u65 Z1679 65),(R u112 Z2369 112)⟩,⟨⟨Z496,Z3446,Z496,Z496⟩,⟨Z1194,Z4028,Z1194,Z1194⟩,(R u108 Z1827 108),Z2570⟩,⟨⟨Z686,Z3652,Z686,Z686⟩,⟨(R Z1422 u91 91),(R Z4120 u60 60),(R Z1422 u91 91),(R Z1422 u91 91)⟩,(R u71 Z2003 71),Z2742⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z2900,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z898,Z3884,Z898,Z898⟩,(R u63 (R u27 Z1547 27) 63),(R u108 Z2269 108)⟩,⟨⟨(R u1 Z373 1),(R u112 Z3309 112),(R u1 Z373 1),(R u1 Z373 1)⟩,⟨(R u6 Z1076 6),(R Z3970 u53 53),(R u6 Z1076 6),(R u6 Z1076 6)⟩,Z1716,(R u112 Z2413 112)⟩,⟨⟨(R u108 Z566 108),Z3510,(R u108 Z566 108),(R u108 Z566 108)⟩,⟨(R u57 (R u27 Z1229 27) 57),Z4049,(R u57 (R u27 Z1229 27) 57),(R u57 (R u27 Z1229 27) 57)⟩,Z1884,(R (R Z2615 u52 52) u59 59)⟩,⟨⟨(R u71 Z726 71),Z3712,(R u71 Z726 71),(R u71 Z726 71)⟩,⟨Z1459,(R Z4148 u53 53),Z1459,Z1459⟩,(R u57 Z2067 57),(R Z2777 u53 53)⟩⟩,⟨⟨⟨Z190,(R u121 Z2938 121),Z190,Z190⟩,⟨(R Z949 u91 91),Z3913,(R Z949 u91 91),(R Z949 u91 91)⟩,(R (R Z1609 u28 28) u64 64),Z2311⟩,⟨⟨Z424,Z3337,Z424,Z424⟩,⟨(R u7 Z1118 7),Z3990,(R u7 Z1118 7),(R u7 Z1118 7)⟩,Z1746,(R u112 (R u108 Z2474 108) 112)⟩,⟨⟨Z613,Z3569,Z613,Z613⟩,⟨(R (R Z1293 u28 28) u58 58),Z4081,(R (R Z1293 u28 28) u58 58),(R (R Z1293 u28 28) u58 58)⟩,(R u6 Z1923 6),Z2645⟩,⟨⟨Z777,Z3756,Z777,Z777⟩,Z1486,(R u121 Z2107 121),Z2797⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3096,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨Z989,Z3931,Z989,Z989⟩,Z1635,Z2346⟩,⟨⟨Z459,Z3390,Z459,Z459⟩,⟨(R u71 Z1155 71),Z4008,(R u71 Z1155 71),(R u71 Z1155 71)⟩,Z1789,(R u121 Z2523 121)⟩,⟨⟨(R u6 Z647 6),Z3603,(R u6 Z647 6),(R u6 Z647 6)⟩,⟨(R u27 Z1339 27),Z4100,(R u27 Z1339 27),(R u27 Z1339 27)⟩,(R u7 Z1967 7),Z2688⟩,⟨⟨(R u65 Z824 65),Z3816,(R u65 Z824 65),(R u65 Z824 65)⟩,Z1509,Z2161,Z2833⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R Z2884 u52 52) u64 64),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z876,Z3868,Z876,Z876⟩,Z1533,(R u112 (R u108 Z2256 108) 112)⟩,⟨⟨(R u71 (R Z314 u69 69) 71),(R (R u63 (R (R Z3234 u59 59) u61 61) 63) u64 64),(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨Z1045,Z3956,Z1045,Z1045⟩,Z1687,Z2380⟩,⟨⟨(R Z524 u91 91),Z3472,(R Z524 u91 91),(R Z524 u91 91)⟩,⟨Z1202,Z4034,Z1202,Z1202⟩,Z1837,Z2580⟩,⟨⟨(R u7 Z695 7),Z3658,(R u7 Z695 7),(R u7 Z695 7)⟩,⟨(R Z1426 u91 91),Z4126,(R Z1426 u91 91),(R Z1426 u91 91)⟩,Z2017,(R Z2750 u125 125)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z2906,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z905,Z3897,Z905,Z905⟩,(R u63 (R u27 Z1553 27) 63),Z2283⟩,⟨⟨(R u1 Z386 1),Z3318,(R u1 Z386 1),(R u1 Z386 1)⟩,⟨(R u70 Z1091 70),(R Z3974 u60 60),(R u70 Z1091 70),(R u70 Z1091 70)⟩,Z1724,(R Z2434 u127 127)⟩,⟨⟨Z580,Z3517,Z580,Z580⟩,⟨(R u57 Z1235 57),Z4053,(R u57 Z1235 57),(R u57 Z1235 57)⟩,Z1892,Z2625⟩,⟨⟨(R u71 Z732 71),Z3718,(R u71 Z732 71),(R u71 Z732 71)⟩,⟨Z1466,(R Z4153 u53 53),Z1466,Z1466⟩,(R u57 Z2076 57),Z2783⟩⟩,⟨⟨⟨(R u6 Z259 6),(R (R (R u121 Z2945 121) u122 122) u125 125),(R u6 Z259 6),(R u6 Z259 6)⟩,⟨Z957,Z3917,Z957,Z957⟩,(R (R Z1613 u28 28) u64 64),Z2320⟩,⟨⟨Z431,Z3352,Z431,Z431⟩,⟨(R u7 Z1126 7),Z3994,(R u7 Z1126 7),(R u7 Z1126 7)⟩,Z1752,(R u112 (R u108 Z2480 108) 112)⟩,⟨⟨Z622,Z3575,Z622,Z622⟩,⟨Z1300,Z4086,Z1300,Z1300⟩,(R u70 Z1938 70),Z2676⟩,⟨⟨Z786,Z3775,Z786,Z786⟩,Z1491,Z2122,Z2803⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3158,(R u7 Z286 7),(R u7 Z286 7)⟩,⟨Z999,Z3935,Z999,Z999⟩,Z1639,(R u112 Z2356 112)⟩,⟨⟨Z469,Z3424,Z469,Z469⟩,⟨Z1168,Z4012,Z1168,Z1168⟩,Z1797,(R u121 Z2531 121)⟩,⟨⟨(R u6 Z653 6),Z3616,(R u6 Z653 6),(R u6 Z653 6)⟩,⟨(R (R (R u27 Z1347 27) u28 28) u59 59),Z4106,(R (R (R u27 Z1347 27) u28 28) u59 59),(R (R (R u27 Z1347 27) u28 28) u59 59)⟩,(R u7 Z1974 7),Z2692⟩,⟨⟨(R u65 Z832 65),Z3825,(R u65 Z832 65),(R u65 Z832 65)⟩,Z1513,Z2183,Z2839⟩⟩⟩,⟨⟨⟨⟨Z35,Z2888,Z35,Z35⟩,⟨Z884,Z3876,Z884,Z884⟩,Z1537,(R u112 (R u108 Z2260 108) 112)⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3301,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨(R Z1055 u69 69),Z3960,(R Z1055 u69 69),(R Z1055 u69 69)⟩,Z1696,(R u63 Z2396 63)⟩,⟨⟨Z528,Z3491,Z528,Z528⟩,⟨Z1212,Z4038,Z1212,Z1212⟩,Z1848,(R Z2589 u122 122)⟩,⟨⟨(R u7 Z703 7),Z3670,(R u7 Z703 7),(R u7 Z703 7)⟩,⟨Z1449,Z4130,Z1449,Z1449⟩,(R u112 Z2039 112),Z2764⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z2910,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u27 Z916 27),Z3903,(R u27 Z916 27),(R u27 Z916 27)⟩,(R (R Z1583 u91 91) u127 127),(R Z2300 u61 61)⟩,⟨⟨(R u65 Z402 65),Z3323,(R u65 Z402 65),(R u65 Z402 65)⟩,⟨(R u70 Z1099 70),Z3980,(R u70 Z1099 70),(R u70 Z1099 70)⟩,Z1731,(R u112 (R u108 Z2466 108) 112)⟩,⟨⟨Z596,Z3524,Z596,Z596⟩,⟨(R u121 Z1260 121),(R Z4058 u53 53),(R u121 Z1260 121),(R u121 Z1260 121)⟩,(R Z1902 u69 69),Z2629⟩,⟨⟨Z751,Z3724,Z751,Z751⟩,⟨(R Z1477 u125 125),(R Z4158 u53 53),(R Z1477 u125 125),(R Z1477 u125 125)⟩,(R u57 Z2083 57),Z2787⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),(R (R Z3050 u91 91) u127 127),(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨(R (R Z976 u28 28) u52 52),Z3921,(R (R Z976 u28 28) u52 52),(R (R Z976 u28 28) u52 52)⟩,Z1621,(R Z2327 u125 125)⟩,⟨⟨Z440,Z3376,Z440,Z440⟩,⟨(R u71 Z1139 71),Z3998,(R u71 Z1139 71),(R u71 Z1139 71)⟩,Z1768,(R u57 Z2496 57)⟩,⟨⟨(R Z631 u69 69),Z3589,(R Z631 u69 69),(R Z631 u69 69)⟩,⟨Z1309,Z4091,Z1309,Z1309⟩,(R u70 Z1946 70),Z2680⟩,⟨⟨(R u1 Z802 1),Z3782,(R u1 Z802 1),(R u1 Z802 1)⟩,Z1496,(R (R Z2138 u44 44) u58 58),(R u63 Z2811 63)⟩⟩,⟨⟨⟨(R u7 Z296 7),(R (R (R Z3181 u58 58) u61 61) u64 64),(R u7 Z296 7),(R u7 Z296 7)⟩,⟨Z1003,Z3942,Z1003,Z1003⟩,(R u1 Z1650 1),Z2360⟩,⟨⟨(R u27 Z477 27),Z3433,(R u27 Z477 27),(R u27 Z477 27)⟩,⟨Z1176,Z4019,Z1176,Z1176⟩,Z1803,Z2548⟩,⟨⟨(R u70 Z668 70),Z3621,(R u70 Z668 70),(R u70 Z668 70)⟩,⟨Z1414,(R Z4110 u60 60),Z1414,Z1414⟩,(R u71 Z1988 71),Z2696⟩,⟨⟨Z847,Z3829,Z847,Z847⟩,Z1518,(R (R Z2194 u44 44) u59 59),(R Z2854 u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z2862,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z860,Z3837,Z860,Z860⟩,Z1525,(R u108 Z2205 108)⟩,⟨⟨(R u71 Z303 71),(R (R Z3206 u122 122) u125 125),(R u71 Z303 71),(R u71 Z303 71)⟩,⟨Z1032,Z3947,Z1032,Z1032⟩,(R u65 Z1670 65),(R u112 Z2366 112)⟩,⟨⟨Z487,Z3441,Z487,Z487⟩,⟨Z1190,Z4025,Z1190,Z1190⟩,(R (R Z1824 u44 44) u52 52),(R (R Z2565 u52 52) u58 58)⟩,⟨⟨(R u70 Z677 70),Z3642,(R u70 Z677 70),(R u70 Z677 70)⟩,⟨Z1419,Z4117,Z1419,Z1419⟩,(R u71 Z1999 71),Z2729⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z2896,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z895,Z3881,Z895,Z895⟩,(R u63 Z1543 63),(R u112 (R u108 Z2266 108) 112)⟩,⟨⟨(R u71 (R u70 Z345 70) 71),(R u112 Z3306 112),(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨(R u6 Z1071 6),Z3967,(R u6 Z1071 6),(R u6 Z1071 6)⟩,Z1707,(R u112 Z2409 112)⟩,⟨⟨(R (R Z552 u28 28) u44 44),Z3505,(R (R Z552 u28 28) u44 44),(R (R Z552 u28 28) u44 44)⟩,⟨(R u57 Z1223 57),Z4044,(R u57 Z1223 57),(R u57 Z1223 57)⟩,Z1880,Z2607⟩,⟨⟨(R u71 Z717 71),Z3707,(R u71 Z717 71),(R u71 Z717 71)⟩,⟨(R Z1454 u61 61),(R Z4137 u60 60),(R Z1454 u61 61),(R Z1454 u61 61)⟩,(R u112 Z2054 112),Z2770⟩⟩,⟨⟨⟨Z163,(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61),Z163,Z163⟩,⟨Z937,Z3908,Z937,Z937⟩,Z1590,Z2306⟩,⟨⟨(R u65 Z412 65),Z3331,(R u65 Z412 65),(R u65 Z412 65)⟩,⟨Z1110,Z3987,Z1110,Z1110⟩,Z1743,(R u112 Z2471 112)⟩,⟨⟨Z609,Z3564,Z609,Z609⟩,⟨Z1277,Z4078,Z1277,Z1277⟩,(R u6 Z1918 6),Z2642⟩,⟨⟨Z771,Z3743,Z771,Z771⟩,⟨Z1482,(R Z4165 u60 60),Z1482,Z1482⟩,(R u121 Z2102 121),Z2793⟩⟩,⟨⟨⟨(R u70 Z275 70),Z3087,(R u70 Z275 70),(R u70 Z275 70)⟩,⟨Z982,Z3928,Z982,Z982⟩,Z1628,Z2336⟩,⟨⟨Z453,Z3385,Z453,Z453⟩,⟨(R u71 Z1150 71),(R Z4005 u53 53),(R u71 Z1150 71),(R u71 Z1150 71)⟩,Z1780,(R u121 Z2516 121)⟩,⟨⟨(R u6 Z641 6),Z3598,(R u6 Z641 6),(R u6 Z641 6)⟩,⟨(R Z1320 u122 122),(R Z4097 u53 53),(R Z1320 u122 122),(R Z1320 u122 122)⟩,Z1952,Z2685⟩,⟨⟨(R u1 Z811 1),Z3789,(R u1 Z811 1),(R u1 Z811 1)⟩,Z1505,Z2150,(R u63 Z2823 63)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z2881 u52 52) u64 64),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z872,Z3854,Z872,Z872⟩,Z1530,(R u108 Z2253 108)⟩,⟨⟨(R u71 Z311 71),(R u63 Z3231 63),(R u71 Z311 71),(R u71 Z311 71)⟩,⟨Z1039,Z3953,Z1039,Z1039⟩,(R u65 Z1681 65),(R u112 Z2371 112)⟩,⟨⟨Z504,Z3467,Z504,Z504⟩,⟨Z1196,(R Z4029 u60 60),Z1196,Z1196⟩,Z1828,Z2573⟩,⟨⟨(R u7 Z688 7),Z3653,(R u7 Z688 7),(R u7 Z688 7)⟩,⟨(R Z1423 u91 91),Z4121,(R Z1423 u91 91),(R Z1423 u91 91)⟩,(R u71 Z2004 71),Z2745⟩⟩,⟨⟨⟨Z88,Z2901,Z88,Z88⟩,⟨(R u27 Z900 27),Z3885,(R u27 Z900 27),(R u27 Z900 27)⟩,(R u63 Z1549 63),(R u108 Z2273 108)⟩,⟨⟨(R u1 Z376 1),(R u112 Z3310 112),(R u1 Z376 1),(R u1 Z376 1)⟩,⟨(R u6 Z1077 6),Z3971,(R u6 Z1077 6),(R u6 Z1077 6)⟩,Z1720,(R u112 Z2415 112)⟩,⟨⟨(R u108 Z568 108),Z3512,(R u108 Z568 108),(R u108 Z568 108)⟩,⟨(R u57 (R u27 Z1231 27) 57),Z4050,(R u57 (R u27 Z1231 27) 57),(R u57 (R u27 Z1231 27) 57)⟩,Z1886,(R (R Z2616 u52 52) u59 59)⟩,⟨⟨(R u71 Z727 71),Z3713,(R u71 Z727 71),(R u71 Z727 71)⟩,⟨Z1460,Z4149,Z1460,Z1460⟩,(R u57 Z2070 57),Z2780⟩⟩,⟨⟨⟨(R u6 Z255 6),(R u121 Z2942 121),(R u6 Z255 6),(R u6 Z255 6)⟩,⟨(R Z950 u91 91),Z3914,(R Z950 u91 91),(R Z950 u91 91)⟩,(R (R Z1610 u28 28) u64 64),Z2313⟩,⟨⟨Z425,Z3339,Z425,Z425⟩,⟨(R u7 Z1120 7),Z3991,(R u7 Z1120 7),(R u7 Z1120 7)⟩,Z1748,(R u112 Z2475 112)⟩,⟨⟨Z616,Z3570,Z616,Z616⟩,⟨(R Z1294 u58 58),Z4083,(R Z1294 u58 58),(R Z1294 u58 58)⟩,(R u6 Z1924 6),Z2646⟩,⟨⟨(R u112 Z778 112),Z3757,(R u112 Z778 112),(R u112 Z778 112)⟩,Z1487,(R u121 Z2109 121),Z2800⟩⟩,⟨⟨⟨(R u70 Z279 70),(R u108 Z3097 108),(R u70 Z279 70),(R u70 Z279 70)⟩,⟨Z990,Z3932,Z990,Z990⟩,Z1636,Z2348⟩,⟨⟨Z463,Z3410,Z463,Z463⟩,⟨(R u71 Z1156 71),(R Z4009 u60 60),(R u71 Z1156 71),(R u71 Z1156 71)⟩,Z1794,(R u121 Z2525 121)⟩,⟨⟨(R u6 Z648 6),Z3613,(R u6 Z648 6),(R u6 Z648 6)⟩,⟨(R (R (R u27 Z1344 27) u28 28) u59 59),Z4102,(R (R (R u27 Z1344 27) u28 28) u59 59),(R (R (R u27 Z1344 27) u28 28) u59 59)⟩,(R u7 Z1968 7),Z2689⟩,⟨⟨(R u65 Z826 65),Z3817,(R u65 Z826 65),(R u65 Z826 65)⟩,Z1510,(R Z2168 u122 122),Z2835⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R (R Z2885 u52 52) u64 64),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z878,Z3873,Z878,Z878⟩,Z1534,(R u108 Z2257 108)⟩,⟨⟨Z315,(R (R u63 (R Z3235 u61 61) 63) u64 64),Z315,Z315⟩,⟨Z1048,Z3957,Z1048,Z1048⟩,Z1693,Z2382⟩,⟨⟨(R Z525 u91 91),Z3479,(R Z525 u91 91),(R Z525 u91 91)⟩,⟨Z1204,Z4035,Z1204,Z1204⟩,(R u108 Z1839 108),Z2583⟩,⟨⟨(R u7 Z697 7),Z3660,(R u7 Z697 7),(R u7 Z697 7)⟩,⟨Z1428,(R Z4127 u53 53),Z1428,Z1428⟩,Z2023,(R Z2751 u125 125)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z2907,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u27 Z907 27),Z3900,(R u27 Z907 27),(R u27 Z907 27)⟩,Z1562,Z2289⟩,⟨⟨Z391,Z3319,Z391,Z391⟩,⟨(R u70 Z1093 70),Z3975,(R u70 Z1093 70),(R u70 Z1093 70)⟩,Z1725,(R u112 (R u108 Z2462 108) 112)⟩,⟨⟨Z583,Z3519,Z583,Z583⟩,⟨(R u121 Z1249 121),Z4054,(R u121 Z1249 121),(R u121 Z1249 121)⟩,Z1895,Z2626⟩,⟨⟨Z735,Z3719,Z735,Z735⟩,⟨Z1468,Z4154,Z1468,Z1468⟩,(R u57 Z2078 57),Z2784⟩⟩,⟨⟨⟨(R u6 Z260 6),(R u121 Z3027 121),(R u6 Z260 6),(R u6 Z260 6)⟩,⟨(R (R Z973 u28 28) u52 52),Z3918,(R (R Z973 u28 28) u52 52),(R (R Z973 u28 28) u52 52)⟩,Z1614,(R Z2323 u125 125)⟩,⟨⟨Z433,Z3372,Z433,Z433⟩,⟨(R u7 Z1127 7),Z3995,(R u7 Z1127 7),(R u7 Z1127 7)⟩,Z1754,(R u112 Z2485 112)⟩,⟨⟨Z625,Z3577,Z625,Z625⟩,⟨Z1303,(R Z4087 u60 60),Z1303,Z1303⟩,(R u70 Z1940 70),Z2677⟩,⟨⟨Z792,Z3776,Z792,Z792⟩,Z1492,Z2124,Z2804⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3178,(R u7 Z287 7),(R u7 Z287 7)⟩,⟨Z1000,Z3936,Z1000,Z1000⟩,Z1640,(R u112 Z2357 112)⟩,⟨⟨Z471,Z3425,Z471,Z471⟩,⟨Z1170,Z4015,Z1170,Z1170⟩,Z1798,(R u121 Z2532 121)⟩,⟨⟨(R u70 Z661 70),Z3617,(R u70 Z661 70),(R u70 Z661 70)⟩,⟨(R (R u27 Z1348 27) u59 59),Z4107,(R (R u27 Z1348 27) u59 59),(R (R u27 Z1348 27) u59 59)⟩,(R u7 Z1976 7),Z2693⟩,⟨⟨(R u65 Z835 65),Z3826,(R u65 Z835 65),(R u65 Z835 65)⟩,Z1514,Z2188,Z2844⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z2890,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z886,Z3877,Z886,Z886⟩,(R u63 Z1538 63),(R u112 (R u108 Z2261 108) 112)⟩,⟨⟨(R u7 (R u6 Z319 6) 7),(R u112 Z3302 112),(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨Z1057,Z3961,Z1057,Z1057⟩,Z1699,(R u63 Z2398 63)⟩,⟨⟨Z529,Z3495,Z529,Z529⟩,⟨Z1213,Z4039,Z1213,Z1213⟩,Z1852,(R Z2591 u122 122)⟩,⟨⟨(R u7 Z704 7),Z3689,(R u7 Z704 7),(R u7 Z704 7)⟩,⟨(R Z1450 u61 61),Z4133,(R Z1450 u61 61),(R Z1450 u61 61)⟩,(R u112 Z2045 112),Z2765⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z2911,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z921,Z3904,Z921,Z921⟩,(R (R Z1585 u91 91) u127 127),(R Z2301 u61 61)⟩,⟨⟨(R u65 Z403 65),Z3324,(R u65 Z403 65),(R u65 Z403 65)⟩,⟨(R u70 Z1100 70),Z3981,(R u70 Z1100 70),(R u70 Z1100 70)⟩,Z1733,(R u112 (R u108 Z2467 108) 112)⟩,⟨⟨Z599,Z3545,Z599,Z599⟩,⟨(R u121 Z1261 121),Z4059,(R u121 Z1261 121),(R u121 Z1261 121)⟩,Z1905,Z2630⟩,⟨⟨(R Z761 u48 48),Z3733,(R Z761 u48 48),(R Z761 u48 48)⟩,⟨(R Z1478 u125 125),(R (R Z4159 u53 53) u60 60),(R Z1478 u125 125),(R Z1478 u125 125)⟩,(R u121 Z2093 121),Z2788⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3083,(R u70 Z271 70),(R u70 Z271 70)⟩,⟨(R (R Z977 u28 28) u52 52),Z3922,(R (R Z977 u28 28) u52 52),(R (R Z977 u28 28) u52 52)⟩,Z1622,(R Z2328 u125 125)⟩,⟨⟨Z442,Z3378,Z442,Z442⟩,⟨(R u71 Z1142 71),Z4001,(R u71 Z1142 71),(R u71 Z1142 71)⟩,Z1769,(R u57 Z2497 57)⟩,⟨⟨(R Z632 u69 69),Z3591,(R Z632 u69 69),(R Z632 u69 69)⟩,⟨Z1312,Z4092,Z1312,Z1312⟩,(R u70 Z1947 70),Z2681⟩,⟨⟨(R u1 Z804 1),Z3783,(R u1 Z804 1),(R u1 Z804 1)⟩,Z1497,(R (R Z2140 u44 44) u58 58),Z2812⟩⟩,⟨⟨⟨(R u7 Z297 7),(R (R Z3183 u58 58) u61 61),(R u7 Z297 7),(R u7 Z297 7)⟩,⟨Z1004,Z3943,Z1004,Z1004⟩,(R u1 Z1655 1),Z2361⟩,⟨⟨Z478,Z3434,Z478,Z478⟩,⟨Z1178,Z4020,Z1178,Z1178⟩,(R (R Z1820 u44 44) u52 52),Z2551⟩,⟨⟨(R u70 Z670 70),Z3623,(R u70 Z670 70),(R u70 Z670 70)⟩,⟨Z1415,Z4111,Z1415,Z1415⟩,(R u71 Z1991 71),Z2697⟩,⟨⟨Z849,Z3830,Z849,Z849⟩,Z1519,(R (R Z2195 u44 44) u59 59),(R Z2856 u127 127)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2471401 ok2471401)
