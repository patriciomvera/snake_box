import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H4_R1_H2_R1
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
private def s2108816 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3326223) (lf 155653) (lf 155653)) (node (lf 127005338427555) (lf 14227767313) (lf 127005338427555) (lf 127005338427555)) (lf 56629748359235) (lf 193520221159456)) (node (node (lf 385055) (lf 3277117) (lf 385055) (lf 385055)) (node (lf 3288719403) (lf 136352864600136) (lf 3288719403) (lf 3288719403)) (lf 120410282221763) (lf 7584161833)) (node (node (lf 10256524826167014998022) (lf 3391845) (lf 10256524826167014998022) (lf 10256524826167014998022)) (lf 12752191638) (lf 1728595) (lf 140203907735787)) (node (node (lf 10551816850933027127318) (lf 11274616837) (lf 10551816850933027127318) (lf 10551816850933027127318)) (lf 1564735) (lf 136903762043081) (lf 8523833435))) (node (node (node (lf 1089541) (lf 3473689) (lf 1089541) (lf 1089541)) (node (lf 101716705222821) (lf 11274616856) (lf 101716705222821) (lf 101716705222821)) (lf 127008023060679) (lf 15772442819)) (node (node (lf 401425) (lf 3162439) (lf 401425) (lf 401425)) (node (lf 12819226791) (lf 128657491050586) (lf 12819226791) (lf 12819226791)) (lf 5436448837) (lf 132506789159081)) (node (node (lf 10330428900450345582600) (lf 3285391) (lf 10330428900450345582600) (lf 10330428900450345582600)) (lf 16711622837) (lf 14430134419) (lf 9372026984762366017710)) (node (node (lf 10805821584) (lf 15704342533) (lf 10805821584) (lf 10805821584)) (lf 1144019321196232862) (lf 122610379350227) (lf 210015244730430))) (node (node (node (lf 1368199) (lf 3227941) (lf 1368199) (lf 1368199)) (node (lf 10994736874783114616866) (lf 117659019165736) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 12101532530700077023300) (lf 13208364209916567371814)) (node (node (lf 82814444134824463330082835) (lf 3178833) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 1080961229026295952) (lf 7449747535) (lf 130857656139978)) (node (node (lf 120409073901723) (lf 3252619) (lf 120409073901723) (lf 120409073901723)) (lf 94902964506261946789871642) (lf 119311307530389) (lf 141303419117745)) (node (node (lf 1017906985415508131) (lf 12080021511) (lf 1017906985415508131) (lf 1017906985415508131)) (lf 5570617411) (lf 6241869909) (lf 17249018097))) (node (node (node (lf 630813) (lf 3309867) (lf 630813) (lf 630813)) (node (lf 3288703019) (lf 139650057355316) (lf 3288703019) (lf 3288703019)) (lf 119311039013001) (lf 1044962122311188646)) (node (node (lf 46732801187861) (lf 3391835) (lf 46732801187861) (lf 46732801187861)) (lf 11363464594523139899412) (lf 1712209) (lf 62129856929839)) (node (node (lf 85837127663781805736280084) (lf 3383707) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 4094124085) (lf 188022327492630) (lf 2039929)) (node (node (lf 810740302977712260) (lf 16107044871) (lf 810740302977712260) (lf 810740302977712260)) (lf 5704818755) (lf 122610245099727) (lf 3547567)))) (node (node (node (node (lf 548899) (lf 3195157) (lf 548899) (lf 548899)) (node (lf 1384489) (lf 14630469649) (lf 1384489) (lf 1384489)) (lf 47834057990211) (lf 843875)) (node (node (lf 1433745) (lf 3375425) (lf 1433745) (lf 1433745)) (node (lf 3154468903) (lf 126458065109076) (lf 3154468903) (lf 3154468903)) (lf 129206509461699) (lf 66528037642313)) (node (node (lf 118208171532435) (lf 3539301) (lf 118208171532435) (lf 118208171532435)) (lf 1515577) (lf 5704933395) (lf 132507192058063)) (node (node (lf 12819095703) (lf 12482723845) (lf 12819095703) (lf 12819095703)) (lf 8523341871) (lf 136354006221000) (lf 8255135803))) (node (node (node (lf 565253) (lf 3195163) (lf 565253) (lf 565253)) (node (lf 8560081976655523119240) (lf 14227767320) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 127008023109831) (lf 811077)) (node (node (lf 1450129) (lf 3375433) (lf 1450129) (lf 1450129)) (node (lf 1450033) (lf 128658296356966) (lf 1450033) (lf 1450033)) (lf 630853) (lf 1080992019110232232)) (node (node (lf 50031738740763) (lf 3408241) (lf 50031738740763) (lf 50031738740763)) (lf 1531963) (lf 1744981) (lf 9372022478413690945710)) (node (node (lf 2885984291) (lf 16643981317) (lf 2885984291) (lf 2885984291)) (lf 4228259873) (lf 121510733439131) (lf 141304358887647))) (node (node (node (lf 79790579942186610048679940) (lf 3227943) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 102815948431523) (lf 131952670539816) (lf 102815948431523) (lf 102815948431523)) (lf 119310502125765) (lf 131407277777123)) (node (node (lf 10403111059) (lf 3391829) (lf 10403111059) (lf 10403111059)) (lf 3557187603) (lf 12322920481182758551622) (lf 1071985919098699946)) (node (node (lf 981886983952629915) (lf 3449251) (lf 981886983952629915) (lf 981886983952629915)) (lf 94905178115550791936065562) (lf 121510599237829) (lf 1153054011731607728)) (node (node (lf 2751766563) (lf 13422362631) (lf 2751766563) (lf 2751766563)) (lf 13624713411) (lf 51133398294557) (lf 3195139))) (node (node (node (lf 1417361) (lf 3309873) (lf 1417361) (lf 1417361)) (node (lf 401453) (lf 119859250413626) (lf 401453) (lf 401453)) (lf 8560262138234951729288) (lf 7584161895)) (node (node (lf 99516339626131) (lf 3178845) (lf 99516339626131) (lf 99516339626131)) (lf 103915996881045) (lf 5436448841) (lf 69826572574799)) (node (node (lf 10805813397) (lf 3506559) (lf 10805813397) (lf 10805813397)) (lf 33539064504349) (lf 122610110881991) (lf 206716307046456)) (node (node (lf 56627600613411) (lf 17046683655) (lf 56627600613411) (lf 56627600613411)) (lf 97926090784102505085681668) (lf 140202699612319) (lf 3227913)))) (node (node (node (node (lf 1597573) (lf 3162391) (lf 1597573) (lf 1597573)) (node (lf 89462576903014139050622984) (lf 15704342545) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (lf 98530627489893313900199942) (lf 7181492323)) (node (node (lf 1695879) (lf 3506497) (lf 1695879) (lf 1695879)) (node (lf 7449600047) (lf 139652204838996) (lf 7449600047) (lf 7449600047)) (lf 1053955576194228418) (lf 136905372803303)) (node (node (lf 18143619768341) (lf 3457383) (lf 18143619768341) (lf 18143619768341)) (lf 31339638497305) (lf 6107586627) (lf 140203773485287)) (node (node (lf 2214846493) (lf 14227767301) (lf 2214846493) (lf 2214846493)) (lf 11732696719070832476190) (lf 51133398278171) (lf 2097340))) (node (node (node (lf 1613957) (lf 3490077) (lf 1613957) (lf 1613957)) (node (lf 1400875) (lf 15704342552) (lf 1400875) (lf 1400875)) (lf 8486466157489704943750) (lf 7046996005)) (node (node (lf 1812111379) (lf 3490121) (lf 1812111379) (lf 1812111379)) (node (lf 7583703085) (lf 131957099724906) (lf 7583703085) (lf 7583703085)) (lf 14832738507) (lf 7449960523)) (node (node (lf 10404369013426501156891) (lf 3506545) (lf 10404369013426501156891) (lf 10404369013426501156891)) (lf 33539064487979) (lf 51132995510293) (lf 62129856913489)) (node (node (lf 6644129827) (lf 139271) (lf 6644129827) (lf 6644129827)) (lf 1441185969646010400) (lf 122610245001371) (lf 140754603065566))) (node (node (node (lf 900799099506311300) (lf 3424553) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 129204361715875) (lf 109963242962996) (lf 129204361715875) (lf 129204361715875)) (lf 114912455614601) (lf 131407277777063)) (node (node (lf 1220629) (lf 3539285) (lf 1220629) (lf 1220629)) (lf 1482805) (lf 16040730831) (lf 876621)) (node (node (lf 1946378261) (lf 3162491) (lf 1946378261) (lf 1946378261)) (lf 103916399583387) (lf 990910679573217476) (lf 1007699)) (node (node (lf 3557105701) (lf 14362001415) (lf 3557105701) (lf 3557105701)) (lf 14161600707) (lf 121510733455565) (lf 3260675))) (node (node (node (lf 1679493) (lf 3424565) (lf 1679493) (lf 1679493)) (node (lf 11879686315) (lf 136351925076026) (lf 11879686315) (lf 11879686315)) (lf 58829979623499) (lf 66528037642343)) (node (node (lf 810733704834072708) (lf 3375457) (lf 810733704834072708) (lf 810733704834072708)) (lf 101167217803412) (lf 101553901283135817486237712) (lf 61030076833839)) (node (node (lf 8117414157133615939732) (lf 1089543) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 103916399665325) (lf 122609976533143) (lf 141303956054201)) (node (node (lf 10847144907794593103878) (lf 11274616849) (lf 10847144907794593103878) (lf 10847144907794593103878)) (lf 117111747322053) (lf 1004422578034032798) (lf 3260685)))) (node (node (node (node (lf 1335443) (lf 3326231) (lf 1335443) (lf 1335443)) (node (lf 89464347826477860678565896) (lf 16643981329) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (lf 118210990497987) (lf 7181459491)) (node (node (lf 927837191354318982) (lf 3424579) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 16040468655) (lf 131955757547606) (lf 16040468655) (lf 16040468655)) (lf 5436448843) (lf 136904835915945)) (node (node (lf 10330320810210796666888) (lf 3178861) (lf 10330320810210796666888) (lf 10330320810210796666888)) (lf 8120639529) (lf 14295916739) (lf 140203773485231)) (node (node (lf 2214830105) (lf 14630469637) (lf 2214830105) (lf 2214830105)) (lf 140200551866543) (lf 12765561280206010400794) (lf 2089087))) (node (node (node (lf 319495) (lf 3359011) (lf 319495) (lf 319495)) (node (lf 58827026554915) (lf 98967321215016) (lf 58827026554915) (lf 58827026554915)) (lf 57729796874311) (lf 57731273252903)) (node (node (lf 3422740499) (lf 3244363) (lf 3422740499) (lf 3422740499)) (node (lf 132503030849705) (lf 139654083887216) (lf 132503030849705) (lf 132503030849705)) (lf 990906280989769924) (lf 131407411962059)) (node (node (lf 120407060603027) (lf 3424627) (lf 120407060603027) (lf 120407060603027)) (lf 34638576115755) (lf 12544200348022960848916) (lf 141303419363561)) (node (node (lf 15235063971) (lf 196615) (lf 15235063971) (lf 15235063971)) (lf 1597507) (lf 999920078253801626) (lf 140203706269886))) (node (node (node (lf 237573) (lf 3162411) (lf 237573) (lf 237573)) (node (lf 1053937981860438178) (lf 126455917625396) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 128107132035269) (lf 127008828350631)) (node (node (lf 46732801122323) (lf 3473751) (lf 46732801122323) (lf 46732801122323)) (lf 33538661720085) (lf 14966972615) (lf 1639371844128178220)) (node (node (lf 6241394717) (lf 3309947) (lf 6241394717) (lf 6241394717)) (lf 855787295844155546) (lf 990910679573102740) (lf 679987)) (node (node (lf 99517145063587) (lf 15435874311) (lf 99517145063587) (lf 99517145063587)) (lf 8338874188302428700867) (lf 14832853149) (lf 3416479))) (node (node (node (lf 918828892453732484) (lf 3359035) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 12685025453) (lf 119860189937736) (lf 12685025453) (lf 12685025453)) (lf 12175328513094859710530) (lf 66527500754985)) (node (node (lf 1237015) (lf 3490145) (lf 1237015) (lf 1237015)) (lf 12819308695) (lf 941365585509941392) (lf 69826438291503)) (node (node (lf 4228128799) (lf 1089553) (lf 4228128799) (lf 4228128799)) (lf 12685107357) (lf 999917878962077846) (lf 140754200232120)) (node (node (lf 11745435815) (lf 12482723857) (lf 11745435815) (lf 11745435815)) (lf 954875284611965060) (lf 6241787937) (lf 3211535))))) (node (node (node (node (node (lf 286725) (lf 3490067) (lf 286725) (lf 286725)) (node (lf 15503515811) (lf 14228267092) (lf 15503515811) (lf 15503515811)) (lf 47834058006599) (lf 23622975520)) (node (node (lf 647199) (lf 3309885) (lf 647199) (lf 647199)) (node (lf 3288719399) (lf 139651399532616) (lf 3288719399) (lf 3288719399)) (lf 129206375243971) (lf 8121032777)) (node (node (lf 10256777031044749778950) (lf 3424613) (lf 10256777031044749778950) (lf 10256777031044749778950)) (lf 12349390998) (lf 5839167571) (lf 132507192090831)) (node (node (lf 10671579287) (lf 11275378728) (lf 10671579287) (lf 10671579287)) (lf 4228341807) (lf 136903762026697) (lf 8523833403))) (node (node (node (lf 73733) (lf 3490073) (lf 73733) (lf 73733)) (node (lf 128105521160357) (lf 12080021528) (lf 128105521160357) (lf 128105521160357)) (lf 118211393151171) (lf 15772442787)) (node (node (lf 663569) (lf 3211591) (lf 663569) (lf 663569)) (node (lf 16040452263) (lf 131956025983066) (lf 16040452263) (lf 16040452263)) (lf 6241787981) (lf 136904835670185)) (node (node (lf 1269787) (lf 3309935) (lf 1269787) (lf 1269787)) (lf 16711622825) (lf 14698569923) (lf 8855513644349823500462)) (node (node (lf 10805805200) (lf 15704563818) (lf 10805805200) (lf 10805805200)) (lf 4228358193) (lf 122610379350219) (lf 1720444884832075838))) (node (node (node (lf 1630343) (lf 3309861) (lf 1630343) (lf 1630343)) (node (lf 10994736881380318609451) (lf 119858042454056) (lf 10994736881380318609451) (lf 10994736881380318609451)) (lf 12101532526851584983048) (lf 108202919607636519910162470)) (node (node (lf 10134659219) (lf 3211601) (lf 10134659219) (lf 10134659219)) (lf 1080961228892078224) (lf 5302214727) (lf 130857656139946)) (node (node (lf 120409073868947) (lf 3375481) (lf 120409073868947) (lf 120409073868947)) (lf 94905178124558541550665770) (lf 121510330785989) (lf 1153054011731804368)) (node (node (lf 1351717) (lf 12080701492) (lf 1351717) (lf 1351717)) (lf 6644359235) (lf 6241869901) (lf 141304291852528))) (node (node (node (lf 630829) (lf 3178801) (lf 630829) (lf 630829)) (node (lf 3020251173) (lf 109963645616186) (lf 3020251173) (lf 3020251173)) (lf 8560262142083443769540) (lf 1071984270166769830)) (node (node (lf 83417800140907063963435012) (lf 3440987) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 11363464596172608667668) (lf 5436465229) (lf 69826572574823)) (node (node (lf 10537361557) (lf 3408255) (lf 10537361557) (lf 10537361557)) (lf 4094124077) (lf 1540278906820018198) (lf 25233924200)) (node (node (lf 810742502000967812) (lf 16107233392) (lf 810742502000967812) (lf 810742502000967812)) (lf 5167980613) (lf 140202699612375) (lf 3383707)))) (node (node (node (node (lf 9518817198302440767492) (lf 3227925) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 26940786663461) (lf 14630920282) (lf 26940786663461) (lf 26940786663461)) (lf 56630151012419) (lf 876643)) (node (node (lf 1695889) (lf 3408193) (lf 1695889) (lf 1695889)) (node (lf 4228243499) (lf 128657088397396) (lf 4228243499) (lf 4228243499)) (lf 129207314800843) (lf 66528037642281)) (node (node (lf 14429642899) (lf 3359079) (lf 14429642899) (lf 14429642899)) (lf 3825639465) (lf 6107619411) (lf 132507192058031)) (node (node (lf 14966579351) (lf 12483338298) (lf 14966579351) (lf 14966579351)) (lf 8523341855) (lf 136354006204616) (lf 13946306040904549089338))) (node (node (node (lf 1122437) (lf 3244315) (lf 1122437) (lf 1122437)) (node (lf 8560118005452542083208) (lf 14362001432) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 7896134315035445444742) (lf 811045)) (node (node (lf 1712273) (lf 3408201) (lf 1712273) (lf 1712273)) (node (lf 3288719401) (lf 131956831289446) (lf 3288719401) (lf 3288719401)) (lf 761933) (lf 1117020816129196200)) (node (node (lf 50031738707987) (lf 3441009) (lf 50031738707987) (lf 50031738707987)) (lf 34638710399027) (lf 51132995625029) (lf 1974385)) (node (node (lf 3422855203) (lf 16644087928) (lf 3422855203) (lf 3422855203)) (lf 4094042145) (lf 121510733373595) (lf 141304358887615))) (node (node (node (lf 79791760533807327459983364) (lf 3309863) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 129204227498147) (lf 136350717116456) (lf 129204227498147) (lf 129204227498147)) (lf 128106595147973) (lf 128108608643271)) (node (node (lf 14161207443) (lf 3424597) (lf 14161207443) (lf 14161207443)) (lf 3959840803) (lf 14027448523) (lf 925803)) (node (node (lf 981886983818403986) (lf 3473785) (lf 981886983818403986) (lf 981886983818403986)) (lf 94905178124557991190806554) (lf 121510599237781) (lf 9445818464106941382832)) (node (node (lf 3557072931) (lf 13422878792) (lf 3557072931) (lf 3557072931)) (lf 14161584323) (lf 6241820749) (lf 3219847))) (node (node (node (lf 1679505) (lf 3277107) (lf 1679505) (lf 1679505)) (node (lf 4094009381) (lf 126456320278586) (lf 4094009381) (lf 4094009381)) (lf 8560262142083443769480) (lf 8121032807)) (node (node (lf 117108525670547) (lf 3277149) (lf 117108525670547) (lf 117108525670547)) (lf 846777897163456660) (lf 62127843418185) (lf 69826572574767)) (node (node (lf 12684861589) (lf 3539327) (lf 12684861589) (lf 12684861589)) (lf 4094074925) (lf 122610110881943) (lf 206716307046456)) (node (node (lf 56628003282983) (lf 17046757502) (lf 56628003282983) (lf 56628003282983)) (lf 112713432342723) (lf 140202699579599) (lf 3178765)))) (node (node (node (node (lf 1204359) (lf 3211543) (lf 1204359) (lf 1204359)) (node (lf 89464347826477860678582308) (lf 15704662122) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (lf 98531217785703672605851654) (lf 6913024067)) (node (node (lf 1433759) (lf 3522881) (lf 1433759) (lf 1433759)) (node (lf 11879702699) (lf 119861129461846) (lf 11879702699) (lf 11879702699)) (lf 1053962173398221003) (lf 132506789404873)) (node (node (lf 13745439023113) (lf 3506535) (lf 13745439023113) (lf 13745439023113)) (lf 66524279119913) (lf 6107586579) (lf 131407411994831)) (node (node (lf 2214846489) (lf 14228168788) (lf 2214846489) (lf 2214846489)) (lf 12819325103) (lf 51133398212635) (lf 17181671612))) (node (node (node (lf 1105927) (lf 3522845) (lf 1105927) (lf 1105927)) (node (lf 32438747504683) (lf 16107044888) (lf 32438747504683) (lf 32438747504683)) (lf 1646665) (lf 565285)) (node (node (lf 3422724115) (lf 3539273) (lf 3422724115) (lf 3422724115)) (node (lf 7583703081) (lf 136355146301546) (lf 7583703081) (lf 7583703081)) (lf 14027432133) (lf 7449960491)) (node (node (lf 102815008792731) (lf 3539313) (lf 102815008792731) (lf 102815008792731)) (lf 33539064487963) (lf 1531274456545771588) (lf 62129856716849)) (node (node (lf 87650737709102135901454371) (lf 1187847) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (lf 1441185969645944864) (lf 120410684874907) (lf 140754603065534))) (node (node (node (lf 237585) (lf 3457321) (lf 237585) (lf 237585)) (node (lf 129205167055019) (lf 116560312827956) (lf 129205167055019) (lf 129205167055019)) (lf 128107668906183) (lf 128108608413863)) (node (node (lf 29138736029715) (lf 3359063) (lf 29138736029715) (lf 29138736029715)) (lf 33538661834789) (lf 13893198023) (lf 876589)) (node (node (lf 6241361947) (lf 3187075) (lf 6241361947) (lf 6241361947)) (lf 105015911211163) (lf 990910679573217428) (lf 1007667)) (node (node (lf 3557138469) (lf 14362402902) (lf 3557138469) (lf 3557138469)) (lf 15235342531) (lf 14832853205) (lf 3293443))) (node (node (node (lf 1417373) (lf 3473717) (lf 1417373) (lf 1417373)) (node (lf 11611234469) (lf 139650460008506) (lf 11611234469) (lf 11611234469)) (lf 58829979639883) (lf 62129454243913)) (node (node (lf 954848892909928580) (lf 3408225) (lf 954848892909928580) (lf 954848892909928580)) (lf 103366241058964) (lf 114912858317001) (lf 69826438324303)) (node (node (lf 1302559) (lf 1106053) (lf 1302559) (lf 1302559)) (lf 103916399665309) (lf 999917878962176198) (lf 136904835801273)) (node (node (lf 96218610196643) (lf 11275477032) (lf 96218610196643) (lf 96218610196643)) (lf 918844288368394372) (lf 1144036915530088606) (lf 3293453)))) (node (node (node (node (lf 1597587) (lf 3375385) (lf 1597587) (lf 1597587)) (node (lf 128104447402149) (lf 16644186232) (lf 128104447402149) (lf 128104447402149)) (lf 127007083520195) (lf 15772475619)) (node (node (lf 1187857) (lf 3490115) (lf 1187857) (lf 1187857)) (node (lf 11745452199) (lf 136353804124246) (lf 11745452199) (lf 11745452199)) (lf 5167996997) (lf 128108608430249)) (node (node (lf 10330428900450345598996) (lf 3195245) (lf 10330428900450345598996) (lf 10330428900450345598996)) (lf 8120639513) (lf 14295916691) (lf 140203773452495)) (node (node (lf 2214830105) (lf 14630821978) (lf 2214830105) (lf 2214830105)) (lf 140200551866527) (lf 12765696388745191374874) (lf 69827243663423))) (node (node (node (lf 581639) (lf 3391779) (lf 581639) (lf 581639)) (node (lf 58827831894059) (lf 102265856147496) (lf 58827831894059) (lf 58827831894059)) (lf 44535120453641) (lf 61029808365639)) (node (node (lf 5570224147) (lf 3260747) (lf 5570224147) (lf 5570224147)) (node (lf 132503030833321) (lf 139654620758136) (lf 132503030833321) (lf 132503030833321)) (lf 1695823) (lf 131407411962027)) (node (node (lf 120409073885339) (lf 3473779) (lf 120409073885339) (lf 120409073885339)) (lf 34638576115739) (lf 1531274456545656852) (lf 132507192074449)) (node (node (lf 11476983971) (lf 1105944) (lf 11476983971) (lf 11476983971)) (lf 4765294659) (lf 990912328639266970) (lf 17249067257))) (node (node (node (lf 368645) (lf 3195179) (lf 368645) (lf 368645)) (node (lf 1053944579064430763) (lf 128654940913716) (lf 1053944579064430763) (lf 1053944579064430763)) (lf 128107668906181) (lf 131407143297191)) (node (node (lf 29139004497941) (lf 3490135) (lf 29139004497941) (lf 29139004497941)) (lf 11363464596172608782372) (lf 16040714439) (lf 1957999)) (node (node (lf 4093878293) (lf 3342715) (lf 4093878293) (lf 4093878293)) (lf 103366643761306) (lf 1761367) (lf 1666398938913718322)) (node (node (lf 99517413499043) (lf 15436144742) (lf 99517413499043) (lf 99517413499043)) (lf 1613893) (lf 14832804045) (lf 3449251))) (node (node (node (lf 253969) (lf 3391803) (lf 253969) (lf 253969)) (node (lf 12684992677) (lf 126457259802696) (lf 12684992677) (lf 12684992677)) (lf 12175328519692063703115) (lf 57731273269289)) (node (node (lf 47830433718291) (lf 3514795) (lf 47830433718291) (lf 47830433718291)) (lf 12416508055) (lf 1080978823360118928) (lf 110620845065368920025317422)) (node (node (lf 2080595991) (lf 1187973) (lf 2080595991) (lf 2080595991)) (lf 12685058221) (lf 999917328870719638) (lf 136904768684216)) (node (node (lf 127005338443943) (lf 12483436602) (lf 127005338443943) (lf 127005338443943)) (lf 1630279) (lf 23623073872) (lf 3244303))))) (node (node (node (node (node (lf 286739) (lf 3522835) (lf 286739) (lf 286739)) (node (lf 15503581351) (lf 14362001425) (lf 15503581351) (lf 15503581351)) (lf 56630151028807) (lf 193520221159456)) (node (node (lf 9961593105864873607174) (lf 3309887) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 4228259887) (lf 117661971955796) (lf 4228259887) (lf 4228259887)) (lf 129207314784459) (lf 8121032745)) (node (node (lf 10256777031044682629126) (lf 3457381) (lf 10256777031044682629126) (lf 10256777031044682629126)) (lf 104465954029718) (lf 6107603027) (lf 132507192090799)) (node (node (lf 12819095707) (lf 12080021509) (lf 12819095707) (lf 12819095707)) (lf 4228341791) (lf 119311374647496) (lf 8255266907))) (node (node (node (lf 172037) (lf 3522841) (lf 172037) (lf 172037)) (node (lf 6789194545579406164104) (lf 12482723864) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 127007486173379) (lf 1053968771877191842)) (node (node (lf 1187977) (lf 3227975) (lf 1187977) (lf 1187977)) (node (lf 16040583343) (lf 136354072559706) (lf 16040583343) (lf 16040583343)) (lf 663629) (lf 1117024664621465800)) (node (node (lf 32437539397651) (lf 3342703) (lf 32437539397651) (lf 32437539397651)) (lf 136901614280873) (lf 14698569875) (lf 9372026984762365821102)) (node (node (lf 1335331) (lf 16107044869) (lf 1335331) (lf 1335331)) (lf 4228358177) (lf 122610379350171) (lf 210015244632126))) (node (node (node (lf 1122313) (lf 3162407) (lf 1122313) (lf 1122313)) (node (lf 102816082665643) (lf 126455112319016) (lf 102816082665643) (lf 102816082665643)) (lf 12101532530700077023240) (lf 13208337187768711561254)) (node (node (lf 10403094675) (lf 3342673) (lf 10403094675) (lf 10403094675)) (lf 3959857203) (lf 7449731147) (lf 130857655943338)) (node (node (lf 837756402579759250) (lf 3408249) (lf 837756402579759250) (lf 837756402579759250)) (lf 94905178124558541550665754) (lf 121510330785941) (lf 1153054011731804336)) (node (node (lf 24741763391523) (lf 12482723847) (lf 24741763391523) (lf 24741763391523)) (lf 97322144410151951708749891) (lf 6241869853) (lf 3162371))) (node (node (node (lf 9887797121271134814212) (lf 3211569) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 3288703013) (lf 116560715481146) (lf 3288703013) (lf 3288703013)) (lf 7969930299079227113608) (lf 1071983720075411622)) (node (node (lf 83418980732527781374738436) (lf 3490139) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 103916265447589) (lf 5436465225) (lf 62129856897103)) (node (node (lf 12684861595) (lf 3441023) (lf 12684861595) (lf 12684861595)) (lf 4094124061) (lf 188022327394326) (lf 206716307046456)) (node (node (lf 810742502202318980) (lf 16643981319) (lf 810742502202318980) (lf 810742502202318980)) (lf 5704851525) (lf 122610245099679) (lf 3178761)))) (node (node (node (node (lf 1204357) (lf 3277077) (lf 1204357) (lf 1204357)) (node (lf 26940786663433) (lf 15435874321) (lf 26940786663433) (lf 26940786663433)) (lf 56630687883331) (lf 811075)) (node (node (lf 1302663) (lf 3440961) (lf 1302663) (lf 1302663)) (node (lf 4228243495) (lf 131955623329876) (lf 4228243495) (lf 4228243495)) (lf 129207314768067) (lf 62129453998121)) (node (node (lf 14429708439) (lf 3408231) (lf 14429708439) (lf 14429708439)) (lf 3825639449) (lf 5839151171) (lf 140203907735759)) (node (node (lf 14966841503) (lf 13422362629) (lf 14966841503) (lf 14966841503)) (lf 69823216705583) (lf 1794139) (lf 17248788669))) (node (node (node (lf 1220741) (lf 3277083) (lf 1220741) (lf 1220741)) (node (lf 8560118009301034123400) (lf 14630469656) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 8486430125394151096454) (lf 6644342821)) (node (node (lf 1204243) (lf 3424585) (lf 1204243) (lf 1204243)) (node (lf 7583703087) (lf 136354877866086) (lf 7583703087) (lf 7583703087)) (lf 14027432139) (lf 1117024664621220008)) (node (node (lf 10404224882845128286226) (lf 3457393) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 34638710399019) (lf 51132995624981) (lf 7584211025)) (node (node (lf 2886000675) (lf 17046683653) (lf 2886000675) (lf 2886000675)) (lf 11806195463340117327904) (lf 122610245066955) (lf 141304358756543))) (node (node (node (lf 79791760605864921497911300) (lf 3375401) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 129205167038635) (lf 139649252048936) (lf 129205167038635) (lf 129205167038635)) (lf 110514274869385) (lf 128108608643239)) (node (node (lf 14161240211) (lf 3473749) (lf 14161240211) (lf 14161240211)) (lf 3959840787) (lf 14027448519) (lf 7584178253)) (node (node (lf 1286173) (lf 3506553) (lf 1286173) (lf 1286173)) (lf 105016045559979) (lf 119311307415701) (lf 1153054011328954544)) (node (node (lf 29140078370853) (lf 14227767303) (lf 29140078370853) (lf 29140078370853)) (lf 15235326147) (lf 6241820701) (lf 3227907))) (node (node (node (lf 1286277) (lf 3375413) (lf 1286277) (lf 1286277)) (node (lf 368677) (lf 128655343566906) (lf 368677) (lf 368677)) (lf 8560262142083443753096) (lf 7047274569)) (node (node (lf 117110136283283) (lf 3342685) (lf 117110136283283) (lf 117110136283283)) (lf 103366442524836) (lf 7583965261) (lf 69826438324327)) (node (node (lf 14832345237) (lf 57349) (lf 14832345237) (lf 14832345237)) (lf 4094074909) (lf 119311441649815) (lf 141303956185305)) (node (node (lf 56628003266595) (lf 196625) (lf 56628003266595) (lf 56628003266595)) (lf 117111478853827) (lf 140202699579551) (lf 3195149)))) (node (node (node (node (lf 1335431) (lf 3227927) (lf 1335431) (lf 1335431)) (node (lf 89464347826474012186542088) (lf 16107044881) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (lf 98531217821735768159698950) (lf 6913024035)) (node (node (lf 1695903) (lf 3547567) (lf 1695903) (lf 1695903)) (node (lf 11879702695) (lf 126458199326806) (lf 11879702695) (lf 11879702695)) (lf 1053962173398212802) (lf 132506789404841)) (node (node (lf 31337759301653) (lf 3539303) (lf 31337759301653) (lf 31337759301653)) (lf 66524279119897) (lf 14430150867) (lf 131407411994799)) (node (node (lf 2214846489) (lf 14362001413) (lf 2214846489) (lf 2214846489)) (lf 12819325087) (lf 50033349713947) (lf 1802428))) (node (node (node (lf 73735) (lf 3408159) (lf 73735) (lf 73735)) (node (lf 58826892337187) (lf 16643981336) (lf 58826892337187) (lf 58826892337187)) (lf 44535120453701) (lf 1603338648525766692)) (node (node (lf 5570207763) (lf 3162443) (lf 5570207763) (lf 5570207763)) (node (lf 91882494582086001678942224) (lf 139653681234026) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (lf 14832771277) (lf 7181262891)) (node (node (lf 120407194837147) (lf 3359091) (lf 120407194837147) (lf 120407194837147)) (lf 33539064422427) (lf 1531274456545771540) (lf 7583965233)) (node (node (lf 11208532131) (lf 1105937) (lf 11208532131) (lf 11208532131)) (lf 1441185969377509408) (lf 999920078253867210) (lf 140754602934462))) (node (node (node (lf 368657) (lf 3506473) (lf 368657) (lf 368657)) (node (lf 129205167022243) (lf 117659824472116) (lf 129205167022243) (lf 129205167022243)) (lf 119310502125705) (lf 131407143526599)) (node (node (lf 46730922074131) (lf 3408215) (lf 46730922074131) (lf 46730922074131)) (lf 33538661834773) (lf 14966972619) (lf 925773)) (node (node (lf 2214830101) (lf 3219847) (lf 2214830101) (lf 2214830101)) (lf 104466222637226) (lf 972894631594852500) (lf 811091)) (node (node (lf 88253503491431971867082756) (lf 14630469639) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 14161633475) (lf 121510733455517) (lf 3326211))) (node (node (node (lf 1679517) (lf 3506485) (lf 1679517) (lf 1679517)) (node (lf 12684992683) (lf 116561655005256) (lf 12684992683) (lf 12684992683)) (lf 58829979607107) (lf 62129454243881)) (node (node (lf 954862087049461892) (lf 3440993) (lf 954862087049461892) (lf 954862087049461892)) (lf 846777897163456660) (lf 132505178595529) (lf 69826438324271)) (node (node (lf 2214846491) (lf 139269) (lf 2214846491) (lf 2214846491)) (lf 12685107381) (lf 999917878962176150) (lf 140754200363224)) (node (node (lf 11342766243) (lf 12080021521) (lf 11342766243) (lf 11342766243)) (lf 954873085387358340) (lf 1144036915530023070) (lf 3326221)))) (node (node (node (node (lf 1597603) (lf 3408153) (lf 1597603) (lf 1597603)) (node (lf 101716705222823) (lf 17046683665) (lf 101716705222823) (lf 101716705222823)) (lf 118211393167559) (lf 15504007363)) (node (node (lf 139273) (lf 3178821) (lf 139273) (lf 139273)) (node (lf 12819226795) (lf 139652339056726) (lf 12819226795) (lf 12819226795)) (lf 6241755211) (lf 136905372803273)) (node (node (lf 10330428896601853558792) (lf 3309933) (lf 10330428896601853558792) (lf 10330428896601853558792)) (lf 66524279021593) (lf 14698602707) (lf 140203773452463)) (node (node (lf 270365) (lf 15435874309) (lf 270365) (lf 270365)) (lf 17114325167) (lf 12765696388745191309338) (lf 210015244730478))) (node (node (node (lf 1122439) (lf 3522851) (lf 1122439) (lf 1122439)) (node (lf 58827831861283) (lf 109962437656616) (lf 58827831861283) (lf 58827831861283)) (lf 57729796874309) (lf 61029808136231)) (node (node (lf 3422773267) (lf 3342667) (lf 3422773267) (lf 3422773267)) (lf 797232803100295312) (lf 5436465227) (lf 131407411765419)) (node (node (lf 102815008776339) (lf 3506547) (lf 102815008776339) (lf 102815008776339)) (lf 67624193450027) (lf 121510599237843) (lf 141303419314385)) (node (node (lf 15235080355) (lf 11274616839) (lf 15235080355) (lf 15235080355)) (lf 5033730115) (lf 999919527894007962) (lf 17249067249))) (node (node (node (lf 630789) (lf 3244331) (lf 630789) (lf 630789)) (node (lf 1053944578930204834) (lf 131953475846196) (lf 1053944578930204834) (lf 1053944578930204834)) (lf 119310502109321) (lf 1071984270166999238)) (node (node (lf 46731190542357) (lf 3539287) (lf 46731190542357) (lf 46731190542357)) (lf 11363464596172608782356) (lf 16040845519) (lf 62129856929895)) (node (node (lf 6241361941) (lf 3416479) (lf 6241361941) (lf 6241361941)) (lf 104466155389082) (lf 188022327492678) (lf 1859795)) (node (node (lf 99517413531813) (lf 15704342535) (lf 99517413531813) (lf 99517413531813)) (lf 4899512387) (lf 14832803997) (lf 3482023))) (node (node (node (lf 385041) (lf 3440955) (lf 385041) (lf 385041)) (node (lf 846773498580123812) (lf 128656283091016) (lf 846773498580123812) (lf 846773498580123812)) (lf 120410416455883) (lf 8121098345)) (node (node (lf 47830836387863) (lf 3539297) (lf 47830836387863) (lf 47830836387863)) (lf 12819161239) (lf 1080978823360086160) (lf 110621361574202983892762670)) (node (node (lf 4228112411) (lf 196613) (lf 4228112411) (lf 4228112411)) (lf 12685058205) (lf 119311441764553) (lf 1153058409375531192)) (node (node (lf 15503532199) (lf 13422362641) (lf 15503532199) (lf 15503532199)) (lf 43435608825923) (lf 193520221159456) (lf 3260687))))) (node (node (node (node (node (lf 548883) (lf 3178773) (lf 548883) (lf 548883)) (node (lf 8486285992611741450374) (lf 14362484822) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 56630687899719) (lf 1859683)) (node (node (lf 1302673) (lf 3350935) (lf 1302673) (lf 1302673)) (node (lf 7449485359) (lf 119860995244116) (lf 7449485359) (lf 7449485359)) (lf 120410416439491) (lf 7047028777)) (node (node (lf 10671546515) (lf 3506533) (lf 10671546515) (lf 10671546515)) (lf 12752044182) (lf 5704933443) (lf 140203907735783)) (node (node (lf 14966579355) (lf 12080685108) (lf 14966579355) (lf 14966579355)) (lf 8523341883) (lf 136354006221012) (lf 8255266875))) (node (node (node (lf 303109) (lf 3162395) (lf 303109) (lf 303109)) (node (lf 8560118009301034123428) (lf 13422362648) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 127008023044291) (lf 7047241765)) (node (node (lf 1319057) (lf 3342663) (lf 1319057) (lf 1319057)) (node (lf 8781505959783715651750) (lf 139652607492186) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 6241755205) (lf 1117024664621465768)) (node (node (lf 50031738724379) (lf 3375473) (lf 50031738724379) (lf 50031738724379)) (lf 136351858458792) (lf 8043744303020015894674) (lf 9372026984762097385646)) (node (node (lf 2617548835) (lf 16107217008) (lf 2617548835) (lf 2617548835)) (lf 4228325409) (lf 121510733439179) (lf 1720444884832075838))) (node (node (node (lf 40134926082057) (lf 3211559) (lf 40134926082057) (lf 40134926082057)) (node (lf 129204361732267) (lf 128654135607336) (lf 129204361732267) (lf 129204361732267)) (lf 12101532530700077006856) (lf 13208364209366475784230)) (node (node (lf 14161191059) (lf 3375445) (lf 14161191059) (lf 14161191059)) (lf 3557187619) (lf 7449731143) (lf 129207784521898)) (node (node (lf 981871590655615122) (lf 3424633) (lf 981871590655615122) (lf 981871590655615122)) (lf 94905178124558541550600218) (lf 117112149942421) (lf 1085498367650955440)) (node (node (lf 29139809902627) (lf 12483354682) (lf 29139809902627) (lf 29139809902627)) (lf 13356277955) (lf 51133398294605) (lf 3187075))) (node (node (node (lf 1286289) (lf 3244337) (lf 1286289) (lf 1286289)) (node (lf 4094042157) (lf 117660227125306) (lf 4094042157) (lf 4094042157)) (lf 8560226109437932765320) (lf 1908841)) (node (node (lf 83418980840616371454885892) (lf 3539291) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (lf 103916265447573) (lf 7583965263) (lf 62129856897071)) (node (node (lf 14832345243) (lf 3473791) (lf 14832345243) (lf 14832345243)) (lf 33539064504365) (lf 119311441748119) (lf 25233924152)) (node (node (lf 1368103) (lf 16644104312) (lf 1368103) (lf 1368103)) (lf 5704884293) (lf 140202699612367) (lf 3211529)))) (node (node (node (node (lf 1335429) (lf 3326229) (lf 1335429) (lf 1335429)) (node (lf 26940786647049) (lf 15436226662) (lf 26940786647049) (lf 26940786647049)) (lf 56630687948871) (lf 811043)) (node (node (lf 1433735) (lf 3473729) (lf 1433735) (lf 1433735)) (node (lf 7449468967) (lf 136353669906516) (lf 7449468967) (lf 7449468967)) (lf 981897982156300482) (lf 66527500509225)) (node (node (lf 963857191810515078) (lf 3424615) (lf 963857191810515078) (lf 963857191810515078)) (lf 8120639541) (lf 5839151123) (lf 140203907735727)) (node (node (lf 8191210140627843104918) (lf 13422862408) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 69823216705567) (lf 51133398278219) (lf 2097372))) (node (node (node (lf 1351813) (lf 3391773) (lf 1351813) (lf 1351813)) (node (lf 8560118009301034107016) (lf 15435874328) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 8486466154191170060422) (lf 860229)) (node (node (lf 1543675923) (lf 3457353) (lf 1543675923) (lf 1543675923)) (node (lf 3288703017) (lf 139653412798566) (lf 3288703017) (lf 3288703017)) (lf 13758980293) (lf 1925227)) (node (node (lf 10404368998033204142098) (lf 3482023) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 34638710399003) (lf 46734814781461) (lf 7584210993)) (node (node (lf 3422871587) (lf 17046741118) (lf 3422871587) (lf 3422871587)) (lf 1441185969646010416) (lf 122610245066907) (lf 140203773386943))) (node (node (node (lf 756683911430455428) (lf 3408169) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 102816082649251) (lf 102266661453876) (lf 102816082649251) (lf 102816082649251)) (lf 119311039013063) (lf 131407277777095)) (node (node (lf 945840594210685075) (lf 3490133) (lf 945840594210685075) (lf 945840594210685075)) (lf 11289668610479358230546) (lf 14966989007) (lf 7584178221)) (node (node (lf 2214830107) (lf 3539321) (lf 2214830107) (lf 2214830107)) (lf 105016045559963) (lf 121510330671253) (lf 1007715)) (node (node (lf 3020234789) (lf 14228185172) (lf 3020234789) (lf 3020234789)) (lf 13624729795) (lf 12839352759550854397980) (lf 3252619))) (node (node (node (lf 1417349) (lf 3391797) (lf 1417349) (lf 1417349)) (node (lf 499757) (lf 131953878499386) (lf 499757) (lf 499757)) (lf 1663051) (lf 7047274537)) (node (node (lf 117110136348821) (lf 3318163) (lf 117110136348821) (lf 117110136348821)) (lf 103366442524820) (lf 7583965257) (lf 61030076833871)) (node (node (lf 14832607389) (lf 1105925) (lf 14832607389) (lf 14832607389)) (lf 11658617006051033448476) (lf 122609976631447) (lf 141303956185273)) (node (node (lf 10846892702916925472774) (lf 1187864) (lf 10846892702916925472774) (lf 10846892702916925472774)) (lf 117111747289283) (lf 1144036915530088654) (lf 3244301)))) (node (node (node (node (lf 1597575) (lf 3277079) (lf 1597575) (lf 1597575)) (node (lf 89464347826477860678582280) (lf 16107315312) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (lf 113812943986883) (lf 7181459523)) (node (node (lf 1695919) (lf 3391811) (lf 1695919) (lf 1695919)) (node (lf 12819243183) (lf 128657222615126) (lf 12819243183) (lf 12819243183)) (lf 1679437) (lf 136904835915977)) (node (node (lf 31338296188951) (lf 3391851) (lf 31338296188951) (lf 31338296188951)) (lf 3825541145) (lf 14698586323) (lf 140203773485263)) (node (node (lf 270367) (lf 14362386518) (lf 270367) (lf 270367)) (lf 17114325179) (lf 12765696388745191374922) (lf 17181671612))) (node (node (node (lf 188423) (lf 3522847) (lf 188423) (lf 188423)) (node (lf 58827831877675) (lf 17046683672) (lf 58827831877675) (lf 58827831877675)) (lf 40136939708425) (lf 1892455)) (node (node (lf 1812127763) (lf 3195211) (lf 1812127763) (lf 1812127763)) (node (lf 97318524526761) (lf 136355548954736) (lf 97318524526761) (lf 97318524526761)) (lf 14832738501) (lf 109412288176132714901618730)) (node (node (lf 102814874558611) (lf 3391859) (lf 102814874558611) (lf 102814874558611)) (lf 67624059232283) (lf 1531270608053633044) (lf 13577312605488242360368)) (node (node (lf 11476967587) (lf 1187975) (lf 11476967587) (lf 11476967587)) (lf 1441184869865881632) (lf 999920078253867162) (lf 1153061708313116862))) (node (node (node (lf 630801) (lf 3522857) (lf 630801) (lf 630801)) (node (lf 837765199746654370) (lf 119858847760436) (lf 837765199746654370) (lf 837765199746654370)) (lf 119311039013061) (lf 131407143526567)) (node (node (lf 46731190509587) (lf 3424599) (lf 46731190509587) (lf 46731190509587)) (lf 29140480991253) (lf 16040714443) (lf 925741)) (node (node (lf 4093911069) (lf 3277179) (lf 4093911069) (lf 4093911069)) (lf 104466222637210) (lf 990909030104334484) (lf 811059)) (node (node (lf 95119098552483) (lf 14630838362) (lf 95119098552483) (lf 95119098552483)) (lf 15235375299) (lf 14832853197) (lf 3350935))) (node (node (node (lf 1679533) (lf 3522869) (lf 1679533) (lf 1679533)) (node (lf 11879686309) (lf 117661166649416) (lf 11879686309) (lf 11879686309)) (lf 12175256455500821782594) (lf 66527500755017)) (node (node (lf 954862087519248516) (lf 3473761) (lf 954862087519248516) (lf 954862087519248516)) (lf 12819308711) (lf 132505178579145) (lf 69826438291535)) (node (node (lf 2214846487) (lf 1187845) (lf 2214846487) (lf 2214846487)) (lf 12685107373) (lf 972895731106496662) (lf 140754200363192)) (node (node (lf 127004935774371) (lf 12080783412) (lf 127004935774371) (lf 127004935774371)) (lf 954875284410613892) (lf 1144036915261587614) (lf 3162383)))) (node (node (node (node (lf 873787397950718084) (lf 3424537) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 128105521160359) (lf 17046839422) (lf 128105521160359) (lf 128105521160359)) (lf 127007486189767) (lf 15504007331)) (node (node (lf 270353) (lf 3342661) (lf 270353) (lf 270353)) (node (lf 16040452267) (lf 126458467762266) (lf 16040452267) (lf 16040452267)) (lf 630859) (lf 136905372803241)) (node (node (lf 10330428900450345598984) (lf 3342701) (lf 10330428900450345598984) (lf 10330428900450345598984)) (lf 12416622761) (lf 14430134467) (lf 9372026984762366017742)) (node (node (lf 270361) (lf 15436128358) (lf 270361) (lf 270361)) (lf 17114325151) (lf 12765696388194831515674) (lf 1720444884832075838))) (node (node (node (lf 1237127) (lf 3178789) (lf 1237127) (lf 1237127)) (node (lf 10994520702001000833058) (lf 116559507521576) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 44535120437257) (lf 13208364209916567371846)) (node (node (lf 5570256915) (lf 3408207) (lf 5570256915) (lf 5570256915)) (lf 1080961229026328720) (lf 5436465223) (lf 129207851638955)) (node (node (lf 120407194820755) (lf 3539315) (lf 120407194820755) (lf 120407194820755)) (lf 32439015923739) (lf 119311307530437) (lf 141303419314353)) (node (node (lf 15235113123) (lf 11275395112) (lf 15235113123) (lf 15235113123)) (lf 5033746499) (lf 1810525) (lf 141304358969585))) (node (node (node (lf 368669) (lf 3260715) (lf 368669) (lf 368669)) (node (lf 1417261) (lf 136351522422836) (lf 1417261) (lf 1417261)) (lf 128106595131529) (lf 1071984270166999206)) (node (node (lf 46732801155093) (lf 3359067) (lf 46732801155093) (lf 46732801155093)) (lf 11363446580124630417428) (lf 8781650092566125297862) (lf 69826572574827)) (node (node (lf 6241624093) (lf 3359103) (lf 6241624093) (lf 6241624093)) (lf 1548349) (lf 1540278906820018198) (lf 1851602)) (node (node (lf 774711505958748292) (lf 15704580202) (lf 774711505958748292) (lf 774711505958748292)) (lf 46734412128323) (lf 995415378645057692) (lf 3514795))) (node (node (node (lf 647185) (lf 3178813) (lf 647185) (lf 647185)) (node (lf 1433647) (lf 131954818023496) (lf 1433647) (lf 1433647)) (lf 129206509478091) (lf 7584161865)) (node (node (lf 47830836371475) (lf 3375461) (lf 47830836371475) (lf 47830836371475)) (lf 12752191654) (lf 1080978823225868432) (lf 132507192090855)) (node (node (lf 4228112407) (lf 1089560) (lf 4228112407) (lf 4228112407)) (lf 851282596235411612) (lf 136903762043093) (lf 8523833451)) (node (node (lf 11745419427) (lf 13422960712) (lf 11745419427) (lf 11745419427)) (lf 47833655337027) (lf 23623073824) (lf 3293455))))))
set_option maxRecDepth 524288 in
private def p2108816 : Prog := (q (q (q (q (q (q (ReplayFast.packedGroup 6 0x67c5af8c4b177a2e6a62ac6e318a7182431f4c518cce079c0fe86a3133a26342038c4f8c1219125cdc3090052008c1868317130a26045aa81fd0eee267433386a30d3e26344d284070dc62e6c2214bbd98960c3418b898513022d543d081fd133a079c4b287db121e2ef2626cbe913212ef63e089a50ff3182437186690c8101764b287db121e235c4af87e311e2222402e805912ea00044b68989025a2dcc413882909761f1c3e5887f11821fe40428c4d07660ab430184f1080e15743aa8bbc989b016c02c836e989700940118121103620843f187dd12be214c4578c4917ca26146198c4b189a26b25f5c1fd0cbd2f96014802700462d5419081e70eee199c5f5821517ca2632626c55b02460d7c590898906c226145aa832118521e4c0f3877705de152c5f585849897008c012812117e2206a624c7a11859311e014802700461de43ba83230cce1a7434b8981134a26741598609043218d460c884e96bf067c5af8c3d863630f2622c41d16b9310e2f58c418e361ec261fc4210cb930f60128023182d30ee0fe8bac96bf01640bd800112da041440987cb105204b40cf80f913522d7c1c0832f17c226141868c3298731e7461bcb9311e130ce0138025004604841718c13983a20725dbc7b3176e1ed25afc9a900b205ec000896d020a204c3e58829025e04b44ca819f01f22d7c6098c32986b0a8404c4c33861200a4012830d062e26144c08c290eee15fc2c0869f132226344d285c10a7613bc618c8cb0c0a30be3ed88f498272d7c1868317130a26046098c2d8f7626b2609c029004a304c4c885c10f4214ec581cb0312bd2d7e01480250046048440e881f0fb21f6c43788c911ea2dc44c28b5517c20a846168c290afe2d7c4c84c2d86521eec1d0818d168617fc2e0899098571a443ba4c2986421de2613cc1d111530960f38b54983f208c3ef8c1e9847180c610c4c10f392fae01380230cce1a8c5f54c1f929a1d9a60ec95d10dd306e4558c1992ba240260bc7670242253460ac8fb1045304e01480230afe14545cc85770cce1a8c1fd87a1131a2dac4b44bbd92ea25b45de86469823300c3b24c0f8d3a1dd2606c3c70aa1302e3768646981325844444c078fb6251a602c953104d300e4a38c01929222325ffc6a317312ff64aa882897f70ed439a860296eb01640008b7497f32fc44364bf7972a1e825fac55d098e1e725f9c6e90f392fc63f1895f0f412fbe191821113012fb61ba835697d708544c04be9805200945f14be786be1e425f2c4431302101c0fe899c97c7140c29b4be186420c025efc7dd10a52f762f0848b0b792f6e1f7855097b31c1c3d94bd78bb61e3a5eacb9310d92f4e396844697a30c8c5e64bcf8afe1de25e6c1fd06052ef637b8bbc979700a40128b5e979315fc28a8576978f2d6c10a4b819702214a5e2c5e50af52f0e1ba879097831b6c32f4bbf976a0b6a5dec6f9010921de3f0887697770de43ca4bb98bc61ed25dbc5ed0e1e02625d9cbb311912ed64378bb38fb22ec64a28766975f1da44a2895d10de0b7a5d6c31f06052eae3ef88ce975314dc5d3c905125e23325d2c2df1747233c5d0c8fb10e92e7e4ae88c8973b1b8c2238b9b8f3e2e4c4544b99864a1dea5cbcb1910e52e564a18b9392c2257a5c6c60917192e4631f8b8f969e250a5c6c029004e18d459487689717251c4a4892a9713178c2bd4b87880a18fa5c2c6090c692e0e4578b81925e252a5bfc95f0fc62df64a1876696f725d4001896d16f302140f887fb16ef25044244b75825a1e2409748798fc621e25b9c97712de0e541c9809896e30b145b7c027004a0b7a5b6c42116b92d6e5ad885296d7110c458c7df11612da646b894912c92d9e2108660914b25044524b658c221d6a5b1c50b16c3103c2ae4b5f8a0a14da5aec5150afa15da5adc7dd12961da25acc769164f2c9c4374b578a0a26425aac32106052d4e22184bf088d2d4621086970b0219843ae857690bf20b4490885e969f25844854b4d896e01e25a5c3e50c692d263c682ee968f1e14282875a968b12c43c74b438a2a15fc2ba4b41850208fa59dc4db16752cfe12a86c8967b07dc34c866096770a9404c4b398f7e1ec259bc61f003d2cd630586b69667093c1ae4b31821e0c1a597c24506b12cb61cd839901312cae38687bd0f612ca64808b2792ba2512592c92f12212c8e068853496430e5c1ab4b1f873617b43dc4b1d8a361d7a587c7eb161d2c6e0a185b696331f744824b178ea22c561f285329627158429a8b119606234a587c6d700c92c361cb87b89617186c3af4b098f7a2c1e38087b2960b036429a4b038fc6231a580c7e311a6157257fc64115fb079c1834ae38016074c5714afb80f2175c2dd8af98a4a148c00f4af78bae01e257ac7bb0f692bce3fc87ed80ca1f2c3f64af18dba1902577c7c701b22bb63e2800a95d7188424686c695d31884311801e95cf0384572c00b15c701943e28ae192a61faa56ecadd0fed2b7e45a8add92a6230256dc3770f292b6624585e70b692b5e210857295ab002c04287c912aa1fe2569c7f901092b4649a896112852b3e1e683c90d812b3628f8521003d2b2e3388764959310840fe8660958f19f43b24ac583b20bc2561c6710ec52b06544867115192afe55f8aad0cd22ada55fc66b0cfa2aaa55ec02d018a058c0a2808700f1) (ReplayFast.packedGroup 6 0x157265bc76301be32d6658894c996719f450b4cb1975614d2657c0df05b932b623389fe97bb14745ee4923810a1bec3ff88ef124532ae3af83d51936169c3c74ca9846e08f42cd8597024e04ac23a847115c91e8e1c387a2916b254c45a4ca7879212bc1fb4ca58a2e16da651c6090c162ab437f8ab2994307f41164c9f8402198264ec70b0402197a64dcb45091d326625b83f69917322c33f86811479325e01f80430af6274a64ac0ab0e99324e343898e99230c44647c0470241323654e857f1521322e53f8687149132266438a7b0d0e2912643c66d0cde28f2642c51d0b7a16d42bd80c90bb2051257bc5d915ed320e20f865c99031c1c3a14c7f8d26197a63ec7810f4131ee187876698f32ca43b14c778fb223cc2ff4c7583ea0c0a639c96518e3301c3b148af925e22ba637cb9f128931b6000897c98d71f7c4834c69919a1f74482863498cf186c32e4c6586121dda631c6670d2e2dea630c7011671316e4368c51870e2fc2626c1e7060531263d08c1b96d215725f7c94911ad2f964b088d2973b13bc46487d911e617ea581cb030f412e6e159821896f7305c4ce4b7386f61e425b5c6110ce22bee203863e90a7145c3af48018ba61e52000c00113520c6c01280230ece25343ef882310fd1f5e01480230d122e6a02cc0850fae2002000c0f9000201644298985061a214c4c28753004e00940118b6a90a72bec62880250046316c42988af17c92bee3a98027004a008c57d8985061a2dae16f8c1b10dd2bee4bb896f00422f845aa83210f821eec4d289ad0f061e043bf8989133226841ba8b7309160bbc17681b515f22dac3af831715d226040a180e903ba2bea5b5cbe107020094011819f0242206c40f87e30fb6257c44688f50f4a08461da87330c05016600080f900b208446284acd87021e82108cacd04222f845aa8317130207f44ce83810f821eec4d289ad0f422d7c4af898d0fc6160c4638c4c84230844566c30d13090846184877b16aa084418b89808423199c014802317fe1a644c68b6b1339016607c800100b203f4108819f0052009401181211036207441087e30fb21f7446f88c910a622bc5f2898518660d7c3c985bf0a7626442e989990747142c2cd421184221dc40cf8023004a048440d87e312be0c041c08c488423067c0118025024220843ee8853103e1f6c47a888d10361f8c4af80270422261461987c10f7626944d687a10c061e741c083890746139c371830116f62fba108c02700462f845aa83210702079c3bd83b10cce0d7c10a82ed04362602000c0f9132a00041088b9d042225bc010830d062e26144c087bb17c22d544d681f50f061e043bf8acd131226644d0875f16e62ba42f0848b028616f260dc7d9103a21fa108c7530ea225bc0148027004a008c010819f0242207440f87d90fb621bc464890111ea0b7c29b8985132214542bf8b430aee13642ff85bf0aa2154c1e380ed003e1d7c30f899d085a305c5ff866f130100064ca80f9000208445cecb9d0b022634184802900460c5c4c08bd10eee2674333869f134a13bc60b8c1b088d2e76184877884230c34108898507022f82108c2110b0226343dd89ad062e26045e88b9d133930c6618853a98b323244ae88f2973b2d7c3e089a496bf00a401184ef0ce62e724bacc2f115908464bb896f00420c3418b898513022f845aa81f903ea2b342bb857509b2063404c4001932a03e45af80010afe26444ba8210977316fc3c74975870200a401380250046067c090881d17c21f644c2886f11920b7c4b6c7590a6d08462bf8c6080032d7c4ca80f9005200940118c591322318c1c08001135a067c090881d0fb2232429d85c117722662000c0f9132a2d7c631817f070225d4000896d071204141808c2906460c1c40a89851302079c3e782110ff61f8c042895f18ca312c4ce4c65860e25bc0108203159a15dc329877498c73164630c99100520094011819f0242207440f87d90fb62324446853b18bf0ec462ec5bf06be1e4a62cc0250046316462dc7dd104221fa62cc7750cce14542bb83fb0052008c4578443188e2632616c3c708592d7e07c8b5f185a1dc462bc381060130b66168b5f02fe0e044ca80f912de25d4010800112da0e240828be106022054183898506461f3c0f389810ff6084404287e312be312c4ce8203159a15dc32c875e98971bdc3ce4c0189de180a5afcb5f18592e6e277844696eb0c843bd4b5f804a008c3d0895f0fc6206c43fc19f0241215e1ba879490a3050c1ae48298cce1d32413c7e110ad1f2e4a488508423009c0128023109a21b410883a305c50cde15083a080bb3004428405b92be1f8c47f863480b303e4012802302f6067c5af87cb00b22e6c4d4405996ea209c3e3887f00b20c3418b8c51130a26045aa8be103fa079c4ce8c2d07021e0c02e87c1134a1b8c3d240598ea6016c02c8027004a008c090881d103e1f643ed886f111a0b7c4c28be107020ec419b836e8f9705ec5af8b7510521f2c409800112da041261ecba916952d7e0cf8b5f187a26a260bc029004e2e125cdc31b182d2d7e0cf80f916be0e045f089850702048c1868c3306be0cbc1ab898896bf2d7c0cf80f918962e6c4d687bb18a30c240148023061a0c5c4c2898116aa07f43bb899d0cce1a8c4c68b6b98a2101c5b58912977b1d542ae4b9b81f2)) (q (ReplayFast.packedGroup 6 0x101c31f890b0fc622a422183db1b07174c2ab4d8194263344669ccd31a37284c05580a9011602246bb876d19b31a4466c4cd39a36284c05580a90f7e1ddc3488a0f080e1d2436d8cd312221f7446c855c992b1efc4858c949aff199c33f8d789afb0c8c1814d7b8c1635ea437c86f13dd35ee28183e50a6e23343ee890516961b2c3338d79942e35de3e08d0c98f31a0c63c8b4a9aeb19ac4f98ca1141d35ce1af87949ae30c943bb4d6f8a0614d26b6c1950c053256509860b015602a464a87490d221b6c57d8a0e9ad702a4052830919412b463ad8ad10ed135a610186649acf080c3304d57833e3002437c86f14261b2c50b8d570f82286c18d819f0ece251c3ed88f50f2a35962df85fe9ac712442de4d61870e1e826abc86f0f2135563de879090df0344509860b015602a4033897b06be355450d86cb142e21bc17482e706ea355c4fd8d59128625144a387e30fb21f6c48588c9111a357c50f87bd1a421d242df854b0db61c1c50180f3141e14d406380c30c7e140c28283fb140e2e245054d5f863635761c38d5b833e0ec2690c7bd0f1d21be6aa8a1b06be0344318806900ce25ec4fb80f1062a006417181e310de1f644a28d210ed1356618d87689aaf02a405286670d0a08bc4f94d55942602ac054806712f61b2c50b87c10e9a3454348854b01e6006400d80c71aa318943af4d4f92d60ec43f0c7e11125352e376863e9a7f0d7c068830905ce0b8c4fb4631942618c43ec881d1116243469f8a1b1a9e182c0e18d4b13e607444fb89ef13e6354406881c3062e353407c82ed06be0c041c0819f062e048410783ac9aa716044ff89ef033e011c18b81209aa3070c1784d4f9a7e346c50d4d4d833e046a6a5c0a9014a089411781e70cce1a7c34c8a1715e2283a6a4c32105d91f1605480a50f8934fe31887d9128a34fa6a3c66b0ec5351620386449a4302a405286670d0a34844f94d438cce1d8a6a0c6ed0c8134fe0e180a9014a1f3c4f987630cce34861178d1986121d9a3e7c6850ec518c6509863113e6346450d8d210f9e27bc0e889f706be1a141848769128e1f6c44689430fc6242c305837513f6067c1d883b707020e1c159820b143e285c3de87b30db61c1c69cc641141d1f3e31889f303a227dc0e187cf05e534a61ee83ff08851f3e69487ce9a3f143457647cf9a321f3c2ad858699b717340cdc19b0bfd208e2df87948f9f284c68c8a1b0c6227cc34281c303a2073c69087cf14061b444f7830913ee26cc4bb809b19b6251c4a687db0fbe22344118d390f2a0d7c68f837501aa03744fd819f00ca0ec41db87eb070a083c3e3811f1022041269cc63113e6346450d86851a4234e466d47cf93de281c4f98a1b0d0a14a42be89ff19b6251c4a687db0fbe223447a88230f9d34f62df8d3b87b6155a3e7c047061227dc4d989770136067c090811f01a202bc179835f07620edc0bf82ab020a204440a87c70f9e201c3fd80e7010a057427286049a7316fc69bc9ef1a6b251c699c7db1a6323d4697c19f0bfd348669089ee9a5b1734695c5070a122b92690c63113e634646908a1a9a53152c3ca4d1f86be347a690c1d113ee070c176835f1a3a1a1468fc31d033e1dac4a3894d0fb61f7c4468823076e083c0904d198c6227cc0e889f70392073c46481c3142618cc68d8d1f140e15fc4f78a030da21b2c50b8d150b7e14ec29985071a31347e68f8d211405349e3488d258f821dda691c9611035348650986cb142e34542a582f09a3f140c29b8d1d81a20bc268dca130ee21dcc6864d19936625dc04d80d501ba2b9268bc691199534563e0878e9a270d7c1764d118f761e3a687c5d30f1d343666a8cd099cb16042bf89ff07ca280a318c631141e070c50980a9014a33940fe82289a171b6c3a34d098332036c08d4d0787020c1a682c00b108e1f264aa87c89a07067c1db4cfd833a2bce579808495c30194570884484d709ac13283b68c63284c3188cd08f8b0c8c11746319192070c50986310f8a33f43b88a1b0ec6250c3f1895f0f7a287c680c6ed0efe1e72424c0850ff61f3c42481ee99ff1adc24f847699fb182c05480a5044a08bc0f3876d14361d8c4a187e3121619043768cfb8f7a287a3e2c6371192070c509860b015602a4052808b011218c436986d10e921d3436d87290d3e1a8450d87910f1e1f1411281e70c8233e64858cf78fc6250c3b147c586be286c4ff88c90c62082449b886f0c160c2410f876912861f8c48586410c7e069c2038401140e162c2e98a0b13de1e143e2875b19ee0c7c4fb4cf7858a27ec1cb83070ad61ed23e2c9b312ee026c3ac851300161f143e387eb107e01940ea8cf581b60b72318c1c301520294333866b0cda18c41178a1b13fe0c942c1858113ee280c5038cf393de2f8e06f8be299e3067c3014cef86c20ec2676c6db03ce1902675c30f19d30b141b082da99cf33445094ce58d2a3342671c69b0cb933860fe830699bf1c1c3a44cdd8fd6019266dc3090ed13366394874899af07445a54cd5815602a43a64cd38c1602ac05486cb142e1d3438386670c7e283a668c6cb142d333e11489f2999b1d1c50b4ccb815602a438387469993160450389ef198f140c662c0df0a69330e34d831d13e5330618a8766997f0b245764cbd87020d5265dc55d0a6e0fec1ed846695db1f1c5764cb9880e) (ReplayFast.packedGroup 6 0x382e00d81431ac5382623289fe9c0f123c3604e058ea21582701c0ab0152350c3a34e01872e1eca6ffcbe511e11f763838701141e184450945a18fba168404580870ba617c26fec6db0e9137ee4af8961124d367605580a50cce1a0c6ce4df98dc619c46bacc730f391f763ee8d749bef2ba46fac6cb142537ce6c486e31bcb284c5858a0e9aeb168404580870ba617d269fcb370ebd1f762d085bf1a7e1f746ba4ce98dba184431f47e38e5a17ea3eec7bb0afe1de46e8857f0bc6282c28a8de5141e08243dd87750ef20c2450b86a90fba36fc4fb81d10fc61ecc1cb8ce913f51f8e50b808b01121ebc39187bb056627bc4fb8309033e2f9c16d83b70ea61d6416288890ebe27ec3f186bb06ba237c091859a9b7f1eec61447dd8cce36fc43987dd120a21b43f1890b0c121eec05580a503a218d436583db1426119468d83fb1b1537962bf8a171bb237926f6c0d11bd937964ff84ef0f761dd433382b31bca24b43ee88f71bd618026f8cbe705b537963dd87370d961b6c68d8a129b631b6c3d94d3f8bc616842df80ab01521ef46698d550e9a1d2436d87af0e0e283c50986110cce1454044808700d2019c6d88a1b0afe1a7434f877913e637944fb837f03a234fc3f1890b0c7e0fec2bb810b0ebe051c1ae81bf04b134fe43688ff0c6a34fc6f6c3db0aa93796035897b05ce1d7c2aa83cd07e5377e6e2875e8b4301ac03385a11bbe178c2ef4ddf8b42280c0358067143e177c28e85a51bbe285c3e38de51bd937be0e886349bdb02a405587490db616fc6ea87e312be1e941c0838713f61d7c35d835c9bab23c46ea4deb833e27ba6f2c5bf0f8235d66d88a1a99b302ac0548de30db61bfc3a68a0f0f1a1f0450d87eb1203257c3f189431a8d1fae3ce87a50f060e046f447c78f8e284a3edc7c10fb31a443a647c7943e1dfc2df89b312ee026c66c879d0f421b6c14886f30dda283c6bb8a1b1aea25144a387d90fb6232448088f50bfe05e404287f70f8e1fac6f186670d2627fc30586d107ca2d2c29d826d02aa01926f1c0ab01521d1a6bbc0ab01521f04348874a99b3257c3f189431aea286c3e086af015602a4045808919b235da6bac0a9014a35d26efca1f0b4201ac03385df0a3a168c2df8a031bbe27fc6f18a1b0cfa1d8c4a187e31216257c6c48de5142537a61ab89fa9bcb2c2c6f24de78db61e726f2ca1f01560294035897b141e1b8c30486411bc21e9431f81e707ee0e041fd84650ad60c1a6f1ca1f0156029404489b700d625ec2c08dd9141e1b8c3658a130cd218246f083f708ca0fec2b8863f121e1f6c4b287a507021d7c18083070c460c8c1034de18c421d7a6efcd7b11e223cc3f187d912be23246ef8a131b131dfc6c44ddf962e1e7436d86e30d82186c5074ddd8842283a6edc6891af630bc3b14dd98156029421086970b0211aa6ebc5810ef5375669789ee9ba7037c16f4dd1864627ca6e7c9651b9b25244874dcb83a20b6c5cb8b4a9b9325a45d5853297672ecc29a4dc78c361b026dcc31b0ecd3696033897b021603ca2d0c08b010e17dc2d08da50b7e36e26e2c019003618926e1c8d512ba24da6dcc75f140e280c6dc8a1b0f761f7c5858cbb192a1ddc4f780df1b7f0c844fb4c958cce325263bcc7711911f7e5078a03140e2c444ff8dbf13de1dcc351869d033e27cc50b8317056617fc47988f90fb21f7c46488911ade0edc6e0c35f1b2d2c46281840707ca157458885329b7f02ac0528dbd07a60f342334dbd8156029404589b700d625ec21883f708cd36ee3dd86670cd219bc3bb8a1713e6334c1928cbb13de037c4fb4db98ec2161a6bac7670ec60c2418c86671ae936de3f586d300c92cde4db897b0c3a2cda6dac31b13dd36966d28db3943616fc6d8c9ef1b5f0c6c0cf87670bfe30be61789469b5b07441714dab808e07445cd4b858cce0fec05580a5080e27fc23283db03a22e126d4c2b3042d369650385bf0116021c2fb87bb1b4a30a44fb4da791a61f8c47885fe9b4b280c4f78da381be35bc6d0c8c90fb223cc6974d9f928631ea6cec46d13fd2c4e06885031625168603580670b42177a6cdcbe51285366634787689b2f034406f82ef13ed365604380671b2703340a34d9188d627fa6c2c087136e032c0874d7998520e5c1bf4d1b8116022403487b30f621e443c78d1b069a095c0df8cab99561b0268dc08b00d61b1436185a307ae123a669c0ab01521c043a44cc9942632543658d78992b284c68d876d0c62284c3058c950d961e3c50b869d13fe2d2c5018cd30a7a36142858a0a992b23fc3f18cc90d3a32544ff4d8f87ca3636281853299931db43c785bf142e24043ec88f31992280c2c189ff1af713bc2fd4cc98b7e24143ee88cd0ee61db4437808b011201ac034806712f614a428185330bbe0f944ff86970d46332439189f70f620bc42d081df1a1b06e43af4cbb942635ec65d869d19a132ee65d87bb1a1a284a6c5c6db0c7d361e05480a50646328265dcd7b0b06280c5098a1f0efe32ec6c38a171b131b7c3ce4d879aee284a6c0c525028932ee28180ab014a257c4b287e30fb6231c46b8cba9aff0fec2334d7b942627fc6bf8a131af6346e3658d1b142d35ee4ff8d810a16282c2808a130c6235ec5018cd11b0b27bc4ff886f14261efc30580ab01521d343a4869f0d221b6c4f98a0f008e))) (q (q (ReplayFast.packedGroup 6 0x15d444987bb0f6a0be43bc48938a7a281c28e85a10e66286c2b983fb0aea03e42e98a0312f626dc50f810b13de1d7c3038ae914262cdc4498a0f0ef21dd461486ed0612199c4fb863f01be242c0cf8d230235224e4bd89b7140e16843998a1b0a7a14742ba810b0ae61d7c5748a130ba6280c4f78da5143e03e43c687c1142e067c449838105f20bbc6cb89f7061a392408d8e4f92ca207e4a4881e9127021c033897b136e022c03588931c9e0d540a247dd8fba259a727ce4f0ebd394e35f85bc9ca31d6429a4e4f95d20f4c6b14e4d8c1219bc6f748ad929222b2706c57d1c1935e61fd8d7891270224034897b136e224a665c7390d812446303875e8f8f14f428e8cca8e6714f45038733142e14742d087c70af615d44888ccb8ebe192c32a8de292231ccc50b8a0f07f614f42e987610a3a27bc2c58db908a6252c6f1892f0ebe1b6c48886070cd618fa3eecb250c7d1f1e29e8a070fba174c5018733142e1f1c29e851d021625ec4db8cca8fbb1ccc50b853d0a3a1684043808b00d61ef46698d331c8a1ed43d88a0f0db61f743b1894b125e244431f83fb072e32143af83d70921392e00d80c91ac51cce29e85d30e65392669f8e478efe1e7a6fbc6bf06b934fe37186df141e186c5094893837e2ba412c47338b7e168429e851d112634fc5078ac3129624bc48889471292223447a87330ebd377628e875e8e67283c338897b136e1ccc2bd810b1bed1cce3038a0f07f615b4322863f03ce0c0c18389ef06120e040cf86050e660ed25c1cb83088134fe29e88930ec214742d0858b084215ec0858d3e9b171c443d84d799b161b0269bc3e50a75243e0648356912716fc2d0853d0a3a224c3b18947129223d44a5892f122215cc2ba851d13de0fec4bd89b70216067c30284ef13fe1084507875f0c0e2ba431f86dd1425224e3448ddd13fd14f6033806b0bbe16fc4498a1b0a7a285c33e890e99972ba43af453d9126286c29e85a112f601ac6bc8ccb140e384c213842107e6367469b4ccb9126286c66586671a6d39163de87070f61390e3c08d749997224c50d8a0b0a1635e429e80ab014a378c66586db143e1e043ce89651292235c4a3855d0ec60fec3418d909c83101c71ec55d0c7e38ee59288d89c5f02ac05289b7011611ac23683ed08612e565ca879c9c5738bc3d04d79941e224c50d866b1a6f16fc487cd370ec5224e29e85a1121e224c50f87b500d2019c6bc87909bab1c446fa489394161e04487853d0b7e224c50b8dfd0f3a37544af4dfd815602a46fe48938f220d7c4494df3861237ac1d848938ef20c2419189ef13e6067c15983b71126225447e85fe9bd327cc351846a921f14f450585a100ce25ec035878d0f761f0450f8a170f0237a45038515168638ac487857307f637cc5078dd9084e0fcc2aa80c3064203c26f9c66918aa373c3d04de99c76282c3dd8a1f0f021f0450b878d0a7a16fc2858e3d1be625944b1895f129225744b088d711c222242cd81231bd235ec4ff8e290156029423586a313e60acc6f583b49be7282c3c087a10f3a37a46ca8df29c7b142c3c08e409c77282c3dd8a1f0f021f0450b878d0a7a16842df8309121e281c2858e3d1c7627fc27785fb1c8323cc47c895d11f623844b4859b0f42048c6f44e3b8156029423586a31c7538f61fd8e3d141e19a43718c551c7f373c3ce4e3d86121dec34c8e3b93e60c5c4f7490f8a2a38ac2b9877b0cce0fec5058781011601ac3d089651292243c62a8a0f084e193c325848f1c731b046fa4e378db61b0271ac3fb183538ce3718a169bd30e041c38de89c63142c65c4e2f972a1d92716c3db1c45377605580a50cce19c46ee846a9c570e040438067070e27ec1ab81471b2a03242ba4e2987f61572713c46f0d8124b6497892c9c4b13bc2204e238ec6388663785329c3f142c70ec4071af637fc2ae4e138a2a15ca5d0c8cf17420b72708c9450ed136ee3d886db19de283c2038dbb18a5379e4ae823110f60d0a6f2c6e3080e374660d879c8a4f006400e85269a6b0d8416282dc9a631d8c4a2895d11922c52677c7070e22339a3fdc7fb01092e465c8876290532f9c1d8453d9416019c035853d0bbd1f663448e131af517f604287fd1242205c080453d8a7a168405580a90b7e27bc6988a1b0b0615fc4ff8a070a1617f450f878110521f043ec87c1015602a450784070aba236c47d89690e92379c50f4829943e142c50b84ef0bf623d447c894911f6235c4b4855d1b12101c6f245fd8afe281c2c189ff0f761ec43da86db1052285c69a85fd19de283c203855d11b224bc4888c5299df1eec3bb8711192917f6184858313fe13bc1c0819f0bfa23e447d8397064222444fd8cef13ed34d62c189ff0cce1a346e8877690531b6c05580a90e0e1f7450784070aba23644978911105218fa699c0ab015220a2698cd31143e27bc2a485bf1a6a38442be8d33140d386e277819f0c0938464ff8e111c0736d43b54d3193de15242df8e1b0afa27fc69788f911f625a43c08d311292251c2df879d0db6380c6ed8a169a6316fc6984e1b8ec227bc50385891a67142c69980ab014a235c4a3855d07f6350c2334e1991a625844788d2e9c2f30dc2ff4e15833e17fc709cc2f0ed535ae18e8d6b13e5384633386770d12283c6658a169bab25846ea4e0f91f623e2706c51515ad) (ReplayFast.packedGroup 6 0x39963518dd69cc71a8c3bd4e6189120f62702c50b150d251e270846a91a7250c4b088d3128e25244b28e050f39397e14d86c29cbb03346ef48a192a6228272dc1fd05fd39661018306981330244694e578cee101c3b18d9b0ac9359e30f8d669c971d4c3ab87dd0f3d364e3af835506b60e546c94e498856133426d874699ef0e5459d4bbf8ea62efa656c5dd0bb601e2655c5c11b5d325e30184bf0ab9321e03a807706fd31a60c683a0976f19ac3b28b8f0c89233e17882ed02d603ca399c8cf0e6600fc0208b5513852cb634f8d708e67392c39987bf176e2cb414b870f0f7e1ccc7258c0f19ee1d2261ac9370eb52f2621a85fa965b1ccc7258b2c919f392c3df87330ab6233c2f1851d0f6a1ec464b870f165b0e7c04c48cf97922cb44674bc99c961ccc3df87071c8a30ac34887b30bda15a43318b47808230d2596ce4b0e661efc3808d550f6632ac1a68b2d0d8a005c64d48cf9c961efc60787331602233c2bf87750f223924333869f06be39546568bc918d1233e5808e4b0f7e303c399878f1aaa16fc6438e55195a31a44e589d713be273c1f285050a66233c5a388fb1279395638783990f65392e2f58b2a9c931efc6078c871aa9382601680310aa937ce5328a6314d236fe2828b14981f16046074c8799561c3c38687010e661efc2ad8d21190e178c28e85d70f6a325c04c8185031216f42bd83cf0921321e690816f1b7e1efc3998cab0e1a1c3c65687010e0e0d7c6f980771c12276c4ef8611190e2f22704c0990bda1ed40c48b430bbd2f2601f804313962f244df4df39a4205bc168837e9b8707446e0c3e50fbd36fe3df873319561c34168869f0eea160467b8dbe995b0b146564dbf8f1e1d340b78db384f20dfa655c35f0e661efc3d887b30bd617b46d987770eea15fc2c08323195536ee14b874499570c241ce8cab01320b144e589bf139e26ec023819f01be048460982dc9b671efc39987b30f6217ac2f6835f0cce1a4434e869f073a32ac04c82c5007e010c4ed89cb137e18245e4c30b1b962f244e74da5852e1d226cbc5150afe154a67bc4f919ab12d43c747338ab61ccc6904cad995631a401f80410b4131a604c8b2d18d132ae4e3809918d70e7c634c5ed0f692e164f38098960318243058aa88fef254c3fb4ae9879212424afcaa50b0629e2497c75b1b861572485c02d0062155a47cc53d1b6523265808942912733dc46947eb858a0b6a3efcc690a6516861cb83068a7b335450b8893141e19a430487df0e6614f42e98a030a061684044897b011601ac2df87eb13ee36fc50f87270dc638f46cb8af91b120fdc5678a128fd719a43048a030a0625ec03587eb143e1eec49788f915f218fc486895d119214d406f89ee91f30fdc46bc3cd1197148c3af47eb8cd2182428180ab014a1b8c58889ff1c7a0fec57c846b07b61a8c29989f3119e31ac5c247df8fbe1eec29e85a10f6a0e042df87330ba6280c28188cb121a242c4ae89611192222429983e50fd5232e29e87df0f7616843da83810e66174c50188cb119225744458dbb0fd727fc3f589ee9197335450b853d0fbe1eec2d087b50702224c507892f0b7e1ccc2e98a030a06232c4a488d70aba101c4ff89ef033e17fc47c88fb11221fae5f387ea91971eec28180ab014a223430486690c7e14cc29a83fb080e0f6c4ff846713de1dcc6e087eb833e37cc1d88777062e1a8c4f947df8b7e168439988930a7a174c5018cd51b4a285c28180890116287c39387df0f1a1db43f5896512be32b44a4896107b6232c46b88f11c1214ea3f5c893141e335450b86e30a7a25ec4db879d0fd61e0c2d589fb0d82050c57447df8e66224c29e85d3140616fc2d08cd51b4a022c04487270ab61f7c6554d978a06365a704c5610bfe04444f74da5942e140c50780890116284c39186dd1a46287c3bf879d1b2f25944af894912c2232c46b88f10ac217fc4f781111add348e3dd87b099ab14f42e98a030f821ccc4498a0f0b7e335434e8b1113fd33663df877496631a747174af9815602941fd84071c1124be36d86e30f62287a482c5a70ebd224e44985a1125e224c29e861b1a4625ec4db8af90b4e16a46c889fb0ba601ac29183f70a4a1ccc5018503120a156c04385bf143e336450b8783195a1e841c08203166132b605580a512ca257c4a4896111ae23c42ae8d7b07f632b26c8c2550d8d348e5858892992b25244654c85891a1b02482c69713fe1a44399853d0b7e174c501850307ca14cc464895d11e62412497c7bb1b1524166bd8a169127284c449869119a1224e4498a130e6614f405580a50b7e174c50187750a061eec3e08a1f142e1b7c3bf879d12ca257c4a4896111ae23c42ae8d7b07f63642481c9491205224e3998c9519ce1f1e3e08cd48e6714f4503851d0ebe281c2d08733143614f428e87c70af6224c2c089ff13de174c501808700ce25ec045806b0b7e181c6918a0f190a392c49780f307ae2412642c5a10a7a281c28e87c70af625ec4db810b15d124be28e857b1a46283c303858113fe27bc501808700ce25ec045806b1c9612440798905990a339433686310c6a241449788cd0a76037c4fb832106ea0bba691c08b00d62cdc30d8e4a8f8f281c3998a1b112616044db808b1a460f4c21687c70c36339a691c53d1bba281a449c733143614f4503851d0b42)) (q (ReplayFast.packedGroup 6 0x14d416d859b0c1e02c40a88ed586ce2b925fcc38717f22582769c17b025a12f41488ed197fa2b4a767c31314a6295c34285c10a0a1d8c7218945128625345cf88bf17ca2e4c707859b0f4204a41c68a53138227d452b8a550b8214142ae85350bfe166c2b084c702aa02c40888ad31012038a766c8b708f13b2e28585609d9317fc61185cb15e531466288ec786320c3c51c4c518ece31444a1496186c22582762c7830f0229a2761c2470d893b062f585ed002d3afe26784d908d53af675583d30aed3aee27684e715e5115e22b845b0e8d3ae604580870be93ade3428a4c9d6b0a7c15181c09d6708043324eb184aa1b0a757c4d50d813ab63428e149d57010c01f85769d03133c27e4d8789b210c26a0c6111a8131560c38144986b13bc0238444971b137439389eb812617da4f3c02f005a0bc22f9c6230ebd17be2f980950bdd278e0c5857693bf024404685f693b714646f049d78316043a4e9c3ed08c9273e30e865c9397145c2a9855101de2ba40a285ba938f34bc51249c38aaa05b42a849bf82160c024ddc075028926de02180410cc926d63348a4493370bc4177897b84f6077a4b9c517091a12142d183f30aa125be2c186970ef52586162830b03a20b6a4aec48d07b1256e0cf8317076d25663348c5492af14f468a49558cd62e3200fc9a7003d25464cb89509293264c4a449419356250249fc9af127d24f64d1893c9277263c49d4939930e24e249ac97f126924864cf89209237260c48d48fb931623ea477c99b11dd02664bd809891cb25ec47248e192f2238201ec02b007900ce4b88032910f00844434953805e361a027c02b009d01460158050809702740254049813a0122026c09d0099012e01a804a809300d4024404d806a013204cc9730131005e00b8098802b005404c40138026026200fc9e3003d25464e9801e9293273c00f494193ce007a49fc9eb003d24f64ef801e9277272c00f49399386007a49ac9bb003d24864ed801e923726fc00f48fb938e007a477c9d7003d23964db801e91c326d400f408f811e007a046c08d003d010e021801e8083010400f403d807a007a019c033003d221e4b7801e8123024400f403f807e007a032c88700c9002e443800a9033221c40c480f910e203a042c8ef01091f4e47787d28fe324843f847d592421f523e8c9210fa122ee49088ba8f9b25043e648419282210240ac9411029202e4a0880a8fd325043f448df92aa246a45bc955116d216e4aa885a90132554404489792a6225a42cc95310b121164a988449023254c4084839929220e2419c9491065236e4ae8c34878b25741e241b392ba06ca0b0c95d02c122fe4ae88e090f7257443d483792c220da402c961100922564b088de905f22544174181912a06023ffc8950ffd030644a80c0904b2254412483191f620c23fec8fb0ff91fd647d87f4913723ec472489991f6236a3c5c9570f15225e4a8878a90d7256c3c5483d92b21e2a3adc93f0eb520ee49e875a907324e43ad4837926a1d6a41ac93b0eb5132645f84c8878b225c1e2483391320f12418c89b07890b3e43582ce836720ec0d9482f907a06ca402c8390365060641b8180900720d40c04161905e05823ffc83302c11ff641881608183201406047f590060302042c7ff01091fc63fe808480cb1fd403247ef8fde01923eac7f100c9002e3ea800a8fa71f4c00547d18fa2002a3e6c7cd00152cfe3118b3e99531e1c6544dcb8d0e372a724c0431c91382e2928e0a976f18245db4b318b062cc2684c30d1a111e8e3c187a29a371eec68d4b6b8dba2daa605c611181533de0218cf69a671ef46994c9d8c3e327264fc61f193d0ad605082b481cb009407240e7804a039a0eac02703a9041601b8104820300dc0804103806e040a0f7c03903dd07c601c81f0882300ec208441580761052209c03b08250fa601483e8967b187c59e404b8046012a024c023009113c605184f0809b008c02640e3804a038a6c3c2731d0130b60218c2c99a71ef46694c998d32361a27fc031193113f605584fc8863010c218442b808610aa217c043085d10b6021842c87eb00c41fa44fb815613fa27cc0ab09f10b0e05584fa81e300b407840f5805a03d2079c02d01e50af605482bc858302a416041a181520b0a053c0a70341013e01e804e8347029c0d14051807a01425a0c26116812cee0218b3a821f00fc08740f7805a03da15fc0a9057d079601781e4840f010410343f780620fda1f9c03107e50fe601883f883c700bc0f141df805e077a0f0c02f03c12ba62578ae8994f00c46534ea9833e0c341d84ea7891616d2752c48b0d8d2d962148664926f257449b8b649d47122c3604ea18e8a13443a64c718d0631c274fc48b0c361c4c3604e9d8916137a74dcc370c053a6660387669d2f079c1fd866090e32524438491792ba245a74ac18706ad3a4e12683548fef1fdc0424e9188fe1b02747c4e10c053a3641186049d17134c36047f380ca23bc3f94e898a1615723e4c7c900153a1e2df85b4928f251c3014e8584a60d52741c6a30eed3a060db81e29cff06ec1aa4e7d8db639ee1fd865c9cf309cc1aa4e778db61ee273ac8d30ec539ce14d835c8efb1a8c2c0877c95bb13c456e80849ce309541aa4e6f87b618d2736c5e30f7139a61fd8e689cd71b2c5454e6989c21192733c23106b9) (ReplayFast.packedGroup 6 0xd0c1d7812b05560abc3e6885d0481127e2858ee7093e298451c8985138227d41c387a112ca25a44b58bef1c1e1f842b080f906020c2451180fd033e180c64b83b1076a0d8c15587f70bfe128c0af8cdc9e2327d44e089f7130a261c285860d0c1e0e1c3d0896312d222fc707878f0b7e359465685970bf6166c0ce825f09323c3e0958ae4893f3b9c24f8f0d949a3c061c38ef586c23b7e3d0896b0fc23aa4510449f9dce3c045dc82c50a163bd428586070c161e3c29e849f0f4226bc55a8cad12c221b43c8889504ea165c23786c6893f182c307860d0a1625944b18bef117e15742b0859b0b2e00ec636812b1dbe127a785c7c910260402780c2c50a163b9c7808ef49e13202c3f74f019de23c02783c4ef08893c06307860d0a163b9c46a88f30aba158401d8c6d02fe37cc5dc85fb097e25841c1886d15a622543e480b70b353ba62c18e198d2e1dd26f9c0a3013e180a632cc65070237cc70c8ee9149d3bfe45f859b1dd6165a774ca6514d214142e08ee9173e14d406f8a249dd329a453285c111e6271a76ac6090c1629ac3888a6c9c3338643c487871486295c55081d11daa2a941898361177d3b566918ed3854a1c5c1cf8a0b9416005c009801511dd386670c8ed3147e2a1c5428a53151e142c16283130ece251446d8ecf0f613b4e7698a9b1482265450289d11526295418981d10a0a3b52769c5031da628e452f8a570d0a1d8c4a28943129a2e7c5f28e0f0aba3c1c2b04ed38a063b4c4cc89d51412290c55281d106263b563b3836712893b4e16285031daa292c76988371b3d3b4e76a8ed30f613b5e40881009c33386451f8a87150a294c28582c51a463bd4767c6090c162a243888a8a9c3338645498a551a46141416285c11d9e231c41b86090c163b62767c53501be28aa70cc5031c32290c52b82c51a463bd4304860b153e1c445504e198a0617047678985138227d46918ee91dae2e7c45f88db0a6a14cc2cd859705960b341f283e707c2049c5768f01100e157470c80e29daf27d44e089850b82140c46a88f30aba15842fd85ff097e3b5c4638bab112a166c2cb812702560efc24c8eff10753ba6304860b14b21c4452d4ed78a6a04445114ecf8b82140c1628ed51a463b4c41d8bab1d9d3b4e304860b148a1c445234ecf8a0614d406f8a209be737cc7738ed31dae1e844b2896312d232545f78c071c1e3ba4784850b0aba15847838a3f1d9e2a3a783c8bf1796170429a85970a6617ec2ff8155015e0efc24d83e501463c1a784ca9b1d9e2902783c03b1e013bee16288da9dd3290c5528ecf9d9e1d9a6f9ca6514e626244e28a4f14d2299c2e08ec50f423bec2828965173e22fc5f78df31b1a35bc2cd859708660f8407080d91dd53b4e7738ed3152226444e68a87150a294c3d0850b058a25944b18bef107222fc306860f0c161e3c2df859b0b2e04ac3e688b9093e1572769cee71da62a745208a9314aa1e840e885050b823ba44b14ed39dce140c7698aa7133227545048a4314ae1e840e8896306ce0c445164ed38a063b4c5308985138227d43d085c112ca258c4b48c9517de22fc70785331ade15742b085970bfe0f941f383e102aa02bc7804ed39da61e8476a8a4c9da70b14281896512c632545f78839117e2f2c2ae85c10b2e130c7764c659da61ed46328a6514e626244e289f9149e29a453385c11d8a141477d8b9f117e37cc2998d6f0b36165c21983e101c20364775889917ca25a447887a10f3a17fc0bc84c505223b46768812c9dd715742b08eeb02f6236c09682c71e0b1f344154efb94ca29a42828ec50b8227e44e288d511e6258c2ae85610bf617fc3d0879d097e05dc14880590fe2229c462882d1e06166c4718c951be614cc77d843307ce1b8c2784f0382ee02dc0a7812c9df7299453485050b8237cc299843307c2104a632cee718ca29845298985138227d452b8a550b82141477d8b9f117e14cc2cd859707ca0f9c1f08129024e04ac780855d113225a43d0879d071a0cec2628ad311b6183c3e44f0189863bac46d8eff85961f3445c8efd8fde1b4c23c4eeb8c12183c7774ee78f061e245534c6598ca2a445fc8a3e893f130c24f847898cb0b1477385051dd629344f88981137a170477d8b9f11b614cc30483e50c5a291451e83670d2e319277dc9631ac13be646d89629dd73bac76ac5050b823bc446a88f30aba15842fd8c6d0616028c25f803b03a2141477c860d0c1e3bb446388d1112a21dc2cd85970fd6049c09584991da93bb6307860d0c1200ec2998d6f07ca03647764ef98a0a3bde1628ef58eb63bce43b89609de330744b04eef8076130c776c4130016229a775cbf915393ba64e88a05132a0b145cf88db06ce14cc304830907ca2a5453b86970eed3b9e5538bf914850d9e1628b9f183a236c16f87eb0c1a183c07080d906ce2bb466e8ee58b963b8e1f385329dc311e476fc7cd11713b7646d8edb8c122a52769c7b51da53b6654b871115293b4e76b8ec51da6292c5388bf914bd3b4e76b8ec51db229944e289f91476293c5348a670d0a170428287631c8625144a1894d173e22fc5f28b931c1e35bc2cd85970ac21e842fd80e101b23b4a76cced71d8a314276bcabb135a27a450e8a4d14e62a7475b8a91154e29840e8850b0ec61e242e08313058a25147118b9f183a22fc46d83e707c2)))) (q (q (q (ReplayFast.packedGroup 6 0x3fc600b80131fdf005448d4fed802a25027f5c87b06893fa678480e49fcf15942ae80bb02013f96057850f0ac13f8e3768aac9fc31394301411d804a008c000811c9fbf21d460a811c9fbb186c32f4fdb838e2b927ecc50f016e15827ebc3131f112c162848b049fab131c2ae4c5f9836312a1b3c36714c228e41c38c5f062e288a62fc7830f4225a44b58e0f0fc2288c0cf8c5f0bfd3f4e1668aec9fa3182c52d4fcf94ba1b8c52c4fcd94b61b7c52e4fcb81ba04827e4c6851f8f2fdc3b14fc58fee2b4c7c28fbb176614cc1f383e119ba035c3e44fc387ca110a7e0c693187d3efe307860d0f913ef67c28cc51f77141c28487c89f7321d460a8bab10e622bc58c80df008e0f947d48c910bf2111a7dbc7f715a61fec3e68cdd1f0a0f7a7a9c1bb04ad127e0e88cea86cf127c16283670ea21e0c5268a370622037c7a9887517562ee46624e2d81c2036466e87ef15da1fa40f4804b0429316e2df8e2c86cf316c526830b058a0d9c51b8fb586c23e7a7d8c50315390d9e5268367157628744f489ad058a3ec454e8503146e037c1b08383070a067c16e886d10ea30745f28bab1c1e222c6b78c9712b617342e587f7055e33727d9cba11add3ec61628361146e037c0cf82dd10ea307460a888b1922256c54182b3181e2ae21b3c3130ece251450e89e9135a0d9a7d7c51d1f5a080c2bd85e11f1d3eb610184291f1d3eae04e80a104313ea61f286870a661d545a54287850e0a3c1094fa58ece25145cf8fa49f4f1fdc5698cdd1f0a0f9c29d4fa58fee1fec5698cdd1f0a0f7c7d187cc86cf307460c82c503a21a147c183669f47142406c8bb287bf141c1ef85329e0330842fd4c5b9e020c2c78081d118b53e862c08e1898b71e441af8c5b0fd5217e097885f04813e7e06f8ea9184e0b727cec62304961b0a7cdc5030ac13e661b08f97832e0ec27cac5cd1ea13e4e28188389f230b141b48f1f81c20b7224fc49f1e3e1e0c7b34f8f802e004c0204f8d808e111a788c6f51e213e2e3658ab69f1307443428b590fd53c7e78f849e9f0f019447685ce9e3f3c7c7b3cd0f15213c7e6878a3f058a16341c3836106163c7c3d04ee189aa2ba224fcee7093e3d9c5308a5314ae27d44e089851dc2358416682cb0b8214144b2896312d2325445f8e0f0a66166c2cb85fb07c20f9c1f28127097a2bb44608cdd0dae13c2770c9c1130a35842e0850512ca258c4b48c95107222fc70785330c1a183c305859b0b2e17ec1f3812b097a3b82771c5c71dc53dee37f865c9ecf127c7b38aa7152217042828a4d058a07447bd8a369ecf3b9c7b38f009f0b17342e587ec9f070b7c7c0c7550a5e18d27bfc1c7039a34aa7bec8af10413dee1888ba581be2e946624f798a0e14245764f718b963d1a789cd7b14652c5628285c1162920a66bd8a74893f127c7738f131ee228e41c387a112d61f844148a5f0d0a3dd2414cf730afe1de418488289eef144c3e64f75870e0c647154f73833e288a7b8cf131ece3dc2778c7651de2251248fc6d900ca247a7b8cf131dce3c027b7c6cb14913db61c787a09ed71b2c5514f698afe1dd27b3cee717f13d9650689d915e53d860e88dec9e27127c7738f13154d3d660cf811e9e2729841628a4d13d226b41948f13157615fc7ac896106c221cc4368875183a2c645928e0f11163d8c1598ab91856303c5578f6115053d8e4ad8a369ec315fc3ba866703a218dc30486a9106e18d4254872b0f22144c288878f02de0dfc2df825f17921b64322891903d22bb27acc57f0eea3d645418f5f8d3a3d727acc5150afe1dd47ac8aaf0d223d763658ab89eb31dd43338779061228744f489ad1eb23d6e77989089eb30744162860b1bda2434479863507b615542a880d10b7e0b7c4368895106e2f2431f86450de21ac40f4859d0dde3ce26f6cc19183a18d46f682de8c2f185c7abc51111b53d560f581e915a93d4e5f382dc9ea306742ff4f4f89c21d227a6c7f711392e565ca87649e9733747a4c5c31e8f13a42fd4f4585660eba7a1c1cd05b53d0610c8217034e07c279fc8a111393cf6159895a9e7732b43c74f398a2614440948ad49e6f2ac42778a7c9e6b31642994f3390fa238c65483429e631b8c61c8d7a9e5f05bc2ef4f2d96d21e72795c0df0b8214d2794c7a11d523c9e3f0896a9e4b0aac5794f238c223902790c2b306160eba78fc96512c625ac438887b0fc20b741a28ea90762053c0588175025e0394405882a9e3b18443768f1b91b63c664b1879c9dfb136c2154c658a921e3a628c17b0b3d127e2f7832918ca127c7738c511df93c4656986d10fd931467738c5114c228e44c289c113ea297c52b86850a163c443b18e43128a250c45f88db17ca2e4c16582cd0aba15843d084c702fe0e3419d87fb0b3e0efc3e64f17871e0e345794c519dce314478acabb1e272934786c961164e31ea628cbf918a2292a24fcee7093e3bf654e8a4117f22952088c1110bfd127e773849f154e290c5fc8a56893f3b9c24f83810a163c345308985138227d43d08f1112ca258c4b48bef107222fc707855d05960b3478987cd11722ee42cb85fb0b36130c24c81271df93c4e20683ff14b23ba45284f0d8702142c1628f0d106e236c43689630f4225845264f0d9e1a182c307860d058a0e045fc89ad13d22584185836110da307443c888b068a) (ReplayFast.packedGroup 6 0x24d48d28951121714548818e09121615f42df898f0d0638528d4c7bd0f69469e881876b1a8e1a144cf8e5b1305469607c800f001a0044881876712862f9476591a3a28a23ba881c3090022003c00689e7220624e28d0c40721bd467e015802f21731a6485c519d8606199407c83fb0852265c8cdc5030ac546660fe8e5b231a08928cbc2f1130d46562da84dd0d81464e38b85e70f7146460bc87a0a31f0bf42bd518d852e0afa8c5c7b90e721ed287cc39d21f1462615082069eb30044007800d1eb2011c49d85831326461e0cf80df023546161518206a3070d7c1c08d5aa303062c8bfc207060d45f619382fea2f30a348bc517b835e069c16d4ae195c207ba8bcc283075d45de4c3802d005e43828bac735076d45ce016802f22e30dd41794c2b8f8230aa8b7c2b322db13bc39b4f4386d63d0a8b5c39906a909961b582db04ca0eba8b4c0d90181459e1af8356a2cb0db40ce915aa2c71eec3c8516184a60d728afd06700914576129839906b93f6e0e68fda9e3f0db478f515b8ece456660183b0a2af100c2ae51558c4e1d928a9c6990ef5454647a914f9aca1e3a5d0c0df1742331a7dcc0df1f71441e0e88687220d453637987f6a29722743f2804b01be0fa28a4c767228f366c2b15145806200b48a1c5d32283145c2ab513f8f021e842cd8381227b048c1ab48818faa220289dc949227315fc89bc5151c1111de1de8476a26b229420951338af615f42165131906e250a7ccc3851f313db63c18f6ca25f1ba43d2512d876a055c1d7512b8942128c6c65129a24e0ec40ac81551add449e0af815b1add44966b983aea24735cc1d8512183963eea88fc1d306d60b6a88ec2530d85446e37f8fc0a2332e7c46d86290a65445e3b38940a22b10844cf511392862f947cd5111833e0ec44468c071b71443e387870d013144367bc883f03a9442e306860f15d93ee60e88fb905bd0a56037802b005e08ac1178295057d44267078602a20f0f945a582df0eaa421a882c2b30425440e1868934a20318343078ae499d3101c6744e1d8a06387287fc6cb003d43f6018802b00e240ee234903b08d943ee34b842aa1f30e7c04c50f78c8a43d607e8f54a1e71c3c878c39d0f6543be58281d303960384876c3e721d70f8457250e98ee21e3a873c6111c79439626a85baa1c70aac1488287075a070c870c35f05e5437e2b18e3b9c76191286ec69d08d9436e1e890d9899a10c286bc40d081e2b5286ac37b06fa01e25a6c7910f1e0dec1be8b4c9e770ddc79d50d38a0a3caa868c35704ea0d72867c289035a08fa866c2b30d161cda865c75705b543261908b5505fe030c1ca810ea18f0e5c1aa50c58c1e0b1c41c4ae383962b8a7bdc61b1ef5430e30790c1858e236a85fc32105fd2e8e16e8ba30a6942f62f5871b0f7142ee30e861f127942e60fe8323045542de06982c905b92bc63088af0a16b0fc482d50b3802a005c01f438f87fe100c1c750b18dfe197a857c02d00621562856c57709b230b2855c3db0aa142a65cb8ff4a14f028c04e844713f94296282859aa147030c07850a181be3304593cb2705b9098e0d482630481374637484031ba1427e3448762a13b140c84dc5611b361d9a84cc0d90f993f7e012802318da2dbc7ef897ca12f047c84ac82511b9424e095812701c942465d5883aa11f0ab41d74caf861a32ba846c6cb152d422e1e784d3085542266e68bef1e29421e5d18536a10b028c0508736871b1e0c1c686eb0f3d420e0e88faaa10300ec01b8562a0ff01944624aef95de3372835c3611e893c562038bbd977a18fa1b3cf1514c20d9c83587c114ba28e415983870f061e844b587e1144641f618b907b833e0ed283cc76720ef250c83acb93203541ce30a81e90c8141c61e4906f895e0fca835cf1514be28e4342906aa0db1b5c3f6506b9e2a29843c18f75147141a62db90090aad3d8e2df8d729e2b3bd41b38f15149a1f0455c82b306c2258460e888b1ec5419e3f487eea0cb067c07250638fc223f2827d04f08813c5677a8f14a0c30ffc829505f833a05742ff505d8d962ad282dc5150afa154282cc5170ba6154a82bc72d0c05415625785ba8fbb1bdc20287dd1895414e286855ca0a335ec53c4ebb81463aea827cbe511513ed61868fb49deb2fe41c387831de9413607c8f9aa097140c2ae50498d2e30fa823cbf1111141164518410a0870d7c1a250418b022b5a81fc89511e13c861b08f20a07b40a480d503b899a0b0a81cc7830f4140de1e3844b07e540d680885b4871f1f241c750338d0a1d92818c5cd01c235ba817c5250ebd2fe63c18bf8a03b171480e502d8c162aca815c6cb156540a64b590278fc240961c3902386c23aa2810c4d90be9407e2778d7b02b2180a80ec1270b3512762cd849d0b3d406e3c18d60a033011c2215017830e033a80ac6f31e21404e80485baa023061c2dd500f8c06128c2ff500d840a1992803d0070aad402e0ff82fea013058c06280f09e0f00ec01a8f071391401e0688d7305b93ffe36d8ffea00b0fec222500386c20d120e3c1c705bd33d6162836919e93ed61628fb4a00301242224fff84621b0a1c7c38f071a2b4a7fec4e5080611127fdc9f70026005c00a89389ff32a243718a8c936311e445e80651362002a05bc17b016e04ba7fbc17f02f2047a7fac6090cde18d27f9cbb505b9)) (q (ReplayFast.packedGroup 6 0x253c3f0894317ca315c4c989e7135e44544cb8503234e0fec2b191b501f2267c180841f21f1469e008800f001a007c018802b00e2119c27090cd0d961b6c49e82c300de003c04b84cf09961ee4362839704ad4456008800f001a007c1598031005601c488a846709c2433416189350db641f4267915187021ee288ac011001e00341fd841d084243e449082ff03ce2eda4f3c011001e003462e894107be0bac00f82951236440c33e876b129624b4592915107f6279c4ac911512a14546018802b0022003c006846709c2433436586db0dc624f4633899e93cf315c4c985030022003c0068c5d12820bac00f91030cfa1dac4a58b2512862f941fd89590ac6267c07c841f060246ec8a842eb85d6262c007800d0022279c49c8361058a31744a08c571326440c8a891a7128a30748dc82dca2a3262c007800d0022279c49c836107be31744a09103005600bc1c087671fae253c4c187e1045e0aa41d742eb87be00c4016802b0022003c006802f22a20bac49c91b712a22bbc49d91bd237613d420e8466a37b0044007800d18ba250462b89932206469c180894d182a38b28ddc39507260262577c3df0022003c0068c5d1282315c4c99103005600bc34183e50ed6251460c8b9f183a2bbc4c1822b03fa24843048b4b0396074c8cc91b981be25fa8dbd151001e0034008802f005a0bac49c83df18ba250462b8993220600ac2818767128a250c60c8b9f183a2f948db898f0d062bbc4c1822b03fa248420391b4a36f315c4c98011001e003462e894122061d9c4a18be50a060f7c8db83fb0ac646d407c899f06020c0c102841f072a02628dbc55b006200ac2c38468a36b440c2b18bb7236703e4626515186be45428c3c3fb176d4546007800d002245cc49c8c571326440c008800f001a31744a08767129e1f844a68c151c5a0c041c08ea912fd38b6008800f001a03e48c3893487bf00b4017919722060044007800d18ba2504333876b129622bc5ef8945183a2e7c60c8c57132625c40109151134e38b44c186a10d2a263c49083e50c122d2c13681cb2332036406f80e12366129425583df088e2bb43f28048a36725e44b880210fda33743f391a395da01248cec4010885466660e8b9f12f225c401085370a761d647bc84ab1e3e3372716c66712f225c4008800f004200340e88aef12761a4c4908ff507ce0f848cc82c9058e2bb43e68e2d05c60dac1b687ee9c5b0f841f381d112f225c401080df229638b41348218a33307444bc897100420b7c7a180df1c592bbe0e8897912e200841f28b4b1f521d543ab860f0c1a12ac29b8f1f1e862bba8a8d1030022003c0068c5d1282199c3b5894317ca252c5ef8945183a315c4c9872b22a2246c35381d105661b2c4b08213127a23ec0f3861b05fe0e541c980990e2646728a8c72b22060044007800d18ba2504333876b12962c9462b899322a224848cc830105fe182400681e703f219043fc86db135e1ee40c580990bd6275a8ccc011001a003c39591511242252c592806f005600bc8c6822503ce1fe44d7839713160b141b090a112fd4546037802b005e466262ec97f18ba26bc007800d0022279c49c8c571326454418087bb23461de43da856b0b09468e3bc858113ae1ed28a8c381072e3ed44c54c5d801e003400889e71272315c4c991510ef21ddc49a91a306020c0c1c081e718ba24ec3518697231131760068011001e067c06f83e518ba32444c1919f0d3e248400f84ef0ff230c448a85bf0fc21e4c8d8c35f1d51317606f881d103e2e7c4468d3718ba3aa28d1c19f01be440c008800f001a03e408d881d10362e7c5f28f9b12a216044c78bb91a6d45464bf9151132e315c4c985030022003c00687c1003e279c49c910301be067c6d185cd2346180c8d8811b212b42547cd51b18022003400784ef127613844f38939220600c401580f901fa0c04181838103ce46ac4468bef1b9a15743fc83fb133e1a5c23351ab833e25c40108ea9076a0dac1568ebaa347315c4c99151132e003c006801113ce24e46d185cd033e037c3e0801f220625e44b8802111ea23c447e8c95103e2e4c3f0811b01f203f418083811d520ed4897836b055a3e9a8a8c011001e00343e0801f13ce24e462b8993220624d406f819f22a223d447e881f1b9a1f8408d80f906020c0c1c081e7076a1fe4159899f233e260a8a8c011001a003c49a819f18ae264c4f3893901be1f0400f9103006200ac30184e109de24ec2c0846d08ca1a8c34b83fb123624840e889590dc624345928c1d12ce0b7c87ac7530f39315e8d590f50f820044007800d003e46ac8a889af126a44e44cb819f228a23bc62b85ff0c0616fc27790af0b0624ea62bc50b11ea23c45f78b930ac231f407c8c56a1eb0044006800f126a44e44cb89e71272440c3bc87770b06263c0cf90f5003e13bc30188f52362142c8d150f5a272265c0cf8667220625e44b88011001e0084006869f0d22246c49081d1008e2ee42ff88f5103e1f2c45691b1023e08546948ffd017643d28a8c011001a003c8d589352272265c4f389392206067c3dd91450ef21ddc47785830a16263c8a891b18cce0044007800d0f962fbc65c899f233e1a4448d8dab003d46be1c491ad87162bca8d5c011001a003c4a089352206067c8d58daf0b7e0c041c08d7322b546ae008800d001e) (ReplayFast.packedGroup 6 0x1d9a175c0df12f200845cf8c1d05d60b7c78f81cb2032466204cc29522060044007800d01320824191831f128224d449c8d47128a25345cf8c1d182a242c4c980df1c120bac16f800d0022003c14a8099063e24e41918941126a242c4c991030412351c4a28b9f129a305460e80df1c120bac78f81cb233225e4010901987ce0f943f687e710ff013443f42eb81be25e401087590a6e0f9c1f283e105d61f94739ccdd009a06640904e0986d6074c171490b8022003c006829501320c8c4a08d4712862f948a288ef1c12263c4858e31132d242e008800f001a0a5404c83231282242c49a4e098022003c0068e09226e2542704c00d0022003c8a288ef052a026449a819f064625046a3894f0fc22534707894317ca0c7c49c9103006200ac8d28ecb0a1603f46d7855d0c0617141fd84e108ce087c350801f1a0e46aa3ffc42d0af502660068011001e1ffc73989490a2e23bc48d82951c120c8449c81d1126a140404c89970cde440c4bc8971006200ac010819f20322d8c765855d197203ec07e83fb081a24ec7aa8e2d0b0623d423487cb0d3a084c159801ea0330034008800f1ce6252414a8e09126a067c5f788f50bfe16fc87490ae9ce70044006800f052a382449a832112721ffc2808099132e246c8818e729cef079c734c0f9060d38263ff85010022003c0068099132e25046a3894b164a250c5f28b61129e1f845ef8295220615742b0840d1c12252428b88ef12fe0044007800d1282246c337860912f225c40168021033e36bc07e80fb064e17142e18f550c822bfc8718af29c130044006800f1282351c4a18be50132265c3ff8501197224ec2ae83fb129a383c018802b0a5224d42c3819f1d1e11923ffc099132e0044007800d123600c40158e090a52140c73b89411a8e252c4a1894d115e2f9470789350b0e067c3ff893b0aba39a43014e778132265c70485030022003c006891b052a440c1908939126a39ce06f819f1cee207446a88f3192224ec716c295006200ac2ae860307f61384232877308cd382604c89970022003c0068031005a252471689350aae38240cf85bf0b06263c203914511de142c6d3855c9c5b0034008800f12920044007800d128200c401691bf12690606094838503012bfe15781cf04251ffe337840707ca406204cc099135e39cc008800f001a246c881803100561ffc37189a722e624e457f89ab227224d44c9819f01be39dc40e88f3192224ec2c08e8f21b92bfe7399173052a1d8419347ff9ce645cc73987ff1c5a17848dd829522062bfa716c099135e39cc3ff851d0022003c006891b0cde182414a91031c5a0e048dd82f90af60fec20e863f1c96263c592894b0ed626ac1909139127224d47dc89929c5b39cc14a910322e62bfe007800d002224e448d866f0c1224d419391391326037c73b881d121a38b457f4e7783a2306460e8ff505c60b7c137836d237902663ff8e730022003c006891b0cde18dc881806f072e178c8bf87b50f7224d48878e7706be431c14f809923260962887d103111a301c3b587bb135539ce3ff8011001e003448d82952206262c73989870642250449a8d47129e1f8489d910f135d44ee7c48d5ca21f440c4c58f890022003c006829512361ffc73989870642250449a8d47129e1f8431b85e31cef0044007800d1236067c4ad83b105660e044d3917f221e1ee2739c98b220619bc4b08c1d128a1dac4d58011001a003c16286091f1244e44c98dcb1276160414a8935111621cc5928e731aba26ba739c51d0c12178c2b9857507f60be473b863e8fff39cc4c587ff1f130d848bb47ff8022003c006891b11de39cc4c58609052a440c7c4898706421ffc4a0893504d2351c4a787e112b51ffe008800f001a246c4778e730ffe19bc14a8321128224d448589930a0a17047114c57808e46723ffc98b0f12182414a91030022003c00686331f12261c19087ff12820b2c0f48d47128a252c46d8bdf0a0a315c8d34f898f120044007800d12c20b147c4886d106e26ac282913a8fff262c3048295006200b4008800f001a0c844a089351a8e250c4a787ff129214548dfc557236f16fc6d747ff8f1225e44b880210a0a0f9c1f08837059a1f343f785c9024e066406e87fe9ce70034008800f11de39cc1c08397135e4704007800d002224e43c0891b220646fc89c89351326037c8db91c392c61e828dbc50503a218244bc802118322e7c60e88db1fea14d417184a907c217241b591b6a37f003c00680110f0246fa8e0c781052a0044007800d064246fe4a0916797ee351a739c00d00da18dc8bf81470022003c477891b0cde440c8b989391ce621d460e8bab128a1dac4d59139126a434c4c94e738022003c006891b22060b440e88e73227224d44c980df22ce0b8a8dec979004246e625483e1236f0bac66e4e738c6e003c8be8e73040d45fe0078093021a45fa8dac10d060d469e4a491371275465e07d90d6a22b445410351378afa44da88ac2a31cbd43e60e891070eae2d2a62ec6ed1c8d315e3418bb7086e0852577c1d10022003c00686351fea181c305899f127a1bfc7bd865f07f6079c220821313cf1384154874687bf0f74306863485d725c401082c9058e2bb214ac02d005e0a544c78aef232d0a56008800f001a31744a083df05d6007c14a891b220619f43b5894b125a))) (q (q (ReplayFast.packedGroup 6 0x280c281855d15f20f6c1fb8ca70a660f2c2e085b5141546e62a991979a8e250c5f28b930cd626cc04d8089010e25dc04585010a36145c28c8f890ac2239450580fd01f6069463e8e430522435a6c2c9ef1b0a465c8db8552a32f26cc04d8089010e25dc04585010a36145c28c8a0b11ca31f476581a50aba0e2c1c491969b0b156c04480870116283c47c85530a36145c28c8d851416239463e83811cb146ae31a875705bd469e34f91a586461dda8cfc37506a9467620988a3114e1f2402c81c9050a084a837cacf20dd462618191890601466600d80f2a3070bb41b9c37106e601e28bfc059124945de3ce855d098e104a8b9c699173143de5a78be5177a15742b286f70eaa143428790f6977b2d3c5f28bbca29f0c940275145913625a289cc515227144ee29285e5027e16da89cc57f0aa13dde2888f76a26f22fc3c08597214a1e84262817d0162054414887f10ff62b4c41687cd1f7e04b416588daa22f1e043b18945128625347218e23117e2e4c70783e707ca42943d08f010bf605f41488adc9da30ddc3c841538b3e165c0be81531da14446416812ca21f240c43890cb0c69441e34a910383f6197a87ec65f0cba106c10180428c5718ac86550f981da03bc0a350e58a2e439465250ef81c23e54871cc591add22ee23c88bb1059437606589d6a1b727bc00a8017002624d286ac4ed0b9617ea859c2ff060642be0c4810ea0a711b486d846881eb031c07a501982d603c2803ca5114ba295433984071c7a3f7636e8a5a9f7b1e2446d4faf85e2031c4674d33815202941148773044932ce6998cb29f5b0ac45794f8f8776414a7c4c5010ab92d36397879506be0eda006c00d16993cee0068f3a9eb3003486a4ebd801a42ca755c00d1f5938b60068f8e9b5700347d7408f801a023a4efc00d13bd0236006808c807f003401f4091801a0242020c00d008132f60068eaa8087003402149b7801a26da656c00d1d79324e0068cac919f00344674af7801a2bda03cc00d00f131be4d9809b12ee2bbe06f819f006238240908fbd0fce0132571d0ef1add26be3c0879c93571b2c49e49a784f20afa4d1c31b2221267e0b28144932f1ebc2bd498f84e6095a4c3c00d130d262e0b38146930f1b6c37189b71241260e17782f3064a077a4bfc61b0cc925e61c587a492e30f9c1f08ae29063174c28b900685d72d84206847b10610a56304807105063d54569821304d21fb2141c1eb050e190204cc0fd0ac101c60e781c915c901be281853703a200c41f082df05c60b2489387cd04de1fba036c00d008200fc16285a111f500c60e582c705bd00be6378536805b037c4c9400d801a25fa010c61b0e2a4472008c7bd17b100360cf800c801f1c443d9400d852a00844c3917313163e248818011001e00341908941063e246c342876b129e1f841d883b7070e0acc4d789a70042261c016802f05e6440c008800f001a0a541908941063e246c342876b129e1f8404c899f0e0e460c015c7bd0f650086010802b00da1b4c4d1402b980e2fbc43887cb0042074c0068011001e00c44a48099133e440c1b58e0905b645143ac88ef0ece26ac8cf91391236265c157819f1d96256c08988910432383c7168c9280430034008800f006202644cf91030056240c40f87cb115a301c88b800d0022003c4a4919f1236008400f86811b5624ec2c1869721f900860cf8011001e00348cf891b03a244e44cb897912e200843488c2b0b063d644c78c9301fa011c6488aef1ffa085410c80db07c60a0c579402b91ea01b44d186cb134e00ac3e0819f229d00ae0368011001e0034175835f06c200ac47d406d911a01b4038806f060e242e1c08ea880df0b4404c899f052a01bc0fe8205064e0af448589a70dfe1a443e0874480e30034008800f0062252404c899f0c361d7c28a8997228a01c40878095091e46944d5890b134e1bfc360406d801a00440078031129202644cf861b0ebe14544b288f5228a23bc168829506be0d8447d806d064e07f44c1830706ae2ea60c1810e93070e041cb8c7d135d01b60068011001e252414a819f0bfe16fc85787710f2500ae006800f002200c44a4888d228a0b4404c899f052a01b419381fd033e00ac3c887c3072e2c841838183028d00ae04c899f03fa440c037802b001e00bc34a822905520ae41da82591979242e008800f001a467c79e891a85d722341688099133e0a54881802b005e0c9c0fe869504520aa4681403181be440c008800f001a00c41b58e09183a222c4a2890b12360abc4ad403181be0b4414a910312f20084175820903a20c9c01888cd11a22c6443b82df05c61d5c1af836d237218d434089a70f821e42018d1030132267c06f82eb052a0b441048327130600c429b49938d0e0f945d490f893070744008800f001a1d6428182df12a221cc4c98b19220e263a018c2eb052a0b4410483270132267c008800f001a0f9449d8993132e331c2df90e901be440c17581d10132267c14a82d104120c9c008800d001e0f9449d8697130624a44278031005611b42708fdd1856269a7eec1d10132267c8818011001e003415986810d961cdc109893d0db6079c7ee49938d2e00c401584210b0211a24c1c97900422e7c60e82df05c61d641b691b90a6d0bae8818983121625144a68c1505d5242e008800f001a0a5419189412206) (ReplayFast.packedGroup 6 0x1f844a28c1d018a16ec35f88310f2a0b141af89fb12160d725b5ccf916d534fe0a1835a99cb188430d875d226533263ae86071366026c4bb863f0c820fec2bd8a07080e142c5b1840d13fe02643508f5513e5331e0aa8abda0fe13c24abc8c309e11f1e6f48a0e80cf019c4ab876d1df1019e03387c7142d019e4ab80ab0152029403580670cce19a433f8681141e27fc4f9861b1bb2160c50389ef1406471c2338cbb0cb2037c116832513ed14f635c85b480cf14f43c78067140e2af450789570a7a02ac052806b0eda1eec50f8d3f22ae25945f78dcd12b23c541fd89ff0b06471c2334abd80ce281c664895680cf019c4fb8abd11fe2e4c29e878f0f2a1eec1ba8a1f13f634fc3d14abd92ae339403389f70a7a181c05480a50c6a070c3c787950ee21db43dd837505e208bc50f89fb01a227cc69f87a31c9e354a033c9570a7a181c05480a500d20b4455e8df50c36188c03381e319ca18d40e889f30f1e1dc43b6822e80cf281c50782d10c42331c4ff84070a7a01a4033878f0f2a1eec50f837f1a7e25646e79112998f255c29e85831b7a1db43c74abd92ae14f44d9809b12ee01ac4838909175621dc8e591cd14062af44ff8581140e27bc2818cc701be173429b8cbb0c36188c31088e51b7a02b4351876d12e227cc3c983111a670d7c1714abd957a27ba664c61b19912af6035853d12ae472c8e68a0307ca242443b890711622eac47f8b4f05a20224043808b01be14dc3ac85030a0a281c50584ef08823e341fd89f31a66186c55e863105c134ce6fa8a0f12ae1d7403486230c4223940f18d3303ce1fe40858b89143d47363ae8583181a155a8e5c907116223fc5a782d112ae181c034806710de186c3118a0f03c62be44ff91cb0afe281c4f7840709de191422281e7008e34cc4f951cb80ce0b4407b4af98b0603da4abc957142e2be46f4c61b1be92be6035875d0a7a2be45018551079a0fcc4ab8a170aa603441ed8ef90156029404480870116283c33491cb0c46239407689ef1ff61eec50f915712ca240c4388dcd061a46ac4ac81d11bd1472e4ab8ce69bd30fec6f44af99df22be43e08a16a393067c70b51c7879a0fda8abcd3f1b121e74509878322ad2be62948ef90a7a01ac3658a130f76186c3118621143e283c47283f71a7e2be44ac8b2512ce1e8c8abc9fb2227188c31088e50eba0224043808b0f3a1e943c083811416050c6fb85ba95f31d741fd8af9140e042c2bb50ab828616ea77cc53d0f1d36166e7879e99e72f9465c4cdf81a20482606c3cd07e52cde05580a919bd2af647c8d7291a7142c77c8c7c838f0b1c0e3438f97ca2e4c8ab86e903571d443ce4115957a283c60686670ec6250c5c988f911a6251460c81ab13fe444c5cf894b17be22bc5f281151406471c3d08381129a305407c83070602079c0fe830913e627bc6c28047042e03441d48120822b03e428183e522ae14cc29b8cf301a205744fb89ef022a03f4089844709460e3c3a78783169627ec0e19170871f26cc04d89770f421e741c08291060e2b4c0f381fd0fda2bfc4f941ab981a199c46989ff157a283c4d9809b12ee01ac303875d0c36187459b8a1311f20fcc056877f0aa21d8c50189451286140c1f28c19173e2e4c5f2855d11b633cc31a87a107fe06ac1c782cf8fa20b3a606cabd141e02ac05490ab0ece250c5c98c0d0c36284c8cec77f0f3a362436d8ccc981b234c4ff8abd141e444c855876712862e4c5f2894b115e2f7c4a28b9f0ab6022c47c8683233a280c8e3879d0db6197421585191819471e0448087011601ac3c087830efe282c4fd8a130a2e15441f983c90b761b1c8e2c3510f2946764d9809b12ee140c1f2855d0a6614dc1fd83ff02ba3f944f78113088e128c33081e703fa27cc03882149cf739ec2ae5113a33a280c46989ff222647028cec8d3238a1584280919ca38b234c4ff8899129a47063418762a377224c2b0519d91f21544035919787e60f343af48d3957a283c4d980ab014a25dc21991970cce1a6c349876313e6285c4a2894318322f948ce85650ac2234c1fd87550a1e1434374846508260f6c451863503921f228cecabd141e465c333876312862f945c9894b17be25145cf8c190d3627cc8ce91b9863a27ba8cec9ef01f2283c3498a170d3627cc3338433136602ac052809b12ee01ac07e80fb238211941ed91bb2372280c1fb85330aba14dc1dc815d233a1d3c31a86d500e146765078d891426186c4d9809b12ee1e743d086db0dd219940f3919ca3830fec329855d0ea22b365668306a3771a4c50b8d891426186c1f6844b23821e941c08e592375470630d86db0cca080c8ddcb1d11c946e64d9809b12ee1d443aa850d0f3a18d437586e903922b528cbcabd141e26cc05580a9014a026c4bb846b08da0fec1ed90ab0ece25144a18c1917262f942ae85650ea21d54287850d01f21e743d086db07020a440bf830703fa27cc342863503921d1c3e48a170dd22b4a855cd6b13dd2af647c89ef1a8e250c5f28945173e1e642ad8087011617dc8dd9197237242ac6a38945183219ac3048089010e022c31a91bd157a282a8dfc4f10c052af6034806b0f2a329455e8375201146f66a3894317ca2e4c4a2866b0c1226cc04d89770f02142c63e8ecb1c86236c2ae829101fa03ec0d590d6a3770224043808b00d6)) (q (ReplayFast.packedGroup 6 0x1f6c0348c9913e61a1c34089ff142e1f14501858318551f163ed86671592281c0348c9913e61a0450b808b0112021c3e28ffb13de037c6bb8c2b0dfe32ea3e2c3211a4901a63ed866700d2283c337866913e6285c19187c520fe078c3e08b2c9593199c0348d391592286c6ca8a0f0cde27cc19187c520fe078a6cacac9143632646ec89f30d0e27fa564c66700ce1a14335868313e6283c56489fe9a73199c05480a51a72286c342866b13e6283c18f8ca09a73199c190877b0b0227fc3368687141e32644f947db8fb60e046ca8a1b0ec6252c5928943172634e477c4d9d8c12190269ccf230112021c0458e750f3a390c07c874f14160c1c88981e71cb234e26cac7db070e27ec1c080671366026c044808712ee022c6ca8a030ebe36744b28969192a21c45f78e0f1c5e3e6c07c8be106023fec184832313de27cc6d180df0b9601ba6cec0671b3a1d7a791ca07239e1e726cec0670112021c045879d0f021dfc5058d9d142538be50389ef033e474a6cacf2300ce1d7c04385170a3614646ca88e506ba06ec637c10f060d1f6e3ed8a0f0c12473450d91d1140e1e944b2896912d6325440f87cb10e22fbc6e68e0f0fc23c5431f8641081e10340f389ff140e283c6378a031662160c50b8e2f0d4646e44f94c6f9366026c044808712ee022c2818f9b01f23e545aa8ffb13de368c186809901f6172c14a8c6ea3a327bc0cf91d112d2383c8eacef923a70224043808b0a3a14545058a030b8217fa8e7c0670112021c04591cea3a3019c044808701161e7c8e7c7811bba282a3edc7db13e6326450d91cd8ec6250c8e5cb930f4946f60da81de8fb71e944b28c070f9e286c3d2896b0fc21f6c50b91b9856641f44f7519d92ca2fbc7cd47db815602a43ed4dfd8dc6285c3e08dfca2eb444c3af51578d3e1d1a889c5250a46239283fc0a9014a08bc0da822ca0db08bc11681b503c53eb61e7842c9ad723c43014cc3998635aa791c5151df3019c3af4ec98f423ae60bf85609c9f140c7114e278cd61d92701c2ad1f5937a671385969b6b06ec1ae4bf597ca2e4c5fa4b1b8a4a2c6a6cec5250a46239412a835d0b661b1a6afc68d1737011c18b8b9a9aa725943ce4ce5891a16d2669c2b3076d333e3398f228f8f2fac4f9453da0da2b4a033c53d1406019c50d806b238e334c6ce8ccf141e186c50988f91366026c4bb87c7142e33943b58943129a2e4c70786d10da6348450f877f1f2a1e843ce8cdd19f30e241c5914c99cb019c6da8a1a8f8f333c3e34cd3999e283c30d806b0a7a471c03380ab014a161c2c5842108ce1a4c6734ccf91f2019c50d866b0ec625344a78e0f0fc2333c50f87951a420d7c50b89ef033e0c6c668d1750c05333e0338a1b11f219ac29e8a030ec6250c5c9894d1c1e3e544f7831b033e253c3f089b301360224043897701161e541af8d5f07620edc4fd8389071609a41ba8ec91ff61d4c8504cc985e2030c4674cb3862a428406f896c832b06542ff4b4d87a610b2594c31b1ab5272e06485b690630f4c218474b84d20eba318c72f224914f60338a1b11f21d7430380ab014a0224043808b00d620c41ed83cd181a14f42a980d10c62186c3118a0f11ca19ac06180ed13de3fec18a8765128a306460e863503a21e544f9835f05ba0b144fd874b08d62d745038115143e0e5c485c307043e0c023a5c08b0112021c3ae88f90a7a154c41883cd0c62188c47280ed1ff6181c0338a1b0c36283c33583db13de0c543b28945183218d40e889f300d2078c0358c0d015202941fd844b176e079c1144631942618c4503890b19a2019c50d806b1062303429e80ab014a11ac2108a0f0cd60fec3a58b251296380a3a5c067143619ac30380ab0152352c31f8a1f0db61ef43a5490b8c62281c509875d11f214f42a9806b106230340338a1b0cce112c5ae85730186334435089f312162c644a591b90ec9242e29e883107b623e43038087011618d40e887951a4227dc2fa8375139518c6509853d00ce286c47c8115143e3484668453d80d620c460683db00ce286c303845b13de14f4509863110fe19ac5078d6b0ece250c5c9890b1966287a485c0ab0152467243fc763165218d229ec067143601ac4188c0d0afa281c4f7845b07b623e43ae8607015602a404480870116186c5078d470cd625144a18c19172618d443f8a1f0bee455c8de8a17141614f43a3487f91f2019c50d861b141e19ac41883db0c0e351c4a28c190f2a0d7c31a81c3129e1f844a58b2500d630344f7845b015202946698a170636067c5a683b70c820acc0f38cce906323e43ae80ab014a022c2ab855110de186c310887f1062119c82d8430906320c447c875d0aae154443786230c4223944f780671436022c30d8a0f1a8e253470780c313fe16246728eb919a6355c50b487f810e02240458831141623e43ae85570aa221bc311862111ca03b47fd89ef00ce286c18a80d10c36283c6a38945183a00c44a18be512962c9406180ad0cd626cc04d89771216339450385890a160264219855d21ae103457687e510fe334c66486f9143d21fe0338a1b141e351c4a68c150d4e082443f490b906223e43ae85570aa221bc30d8067010e022c75c85f119a6416c352483191f21d742ab855110de188c31088e513de019c50d808b0112021c0768ffb062a186c5078d47129e) (q (ReplayFast.packedGroup 6 0x476452e51e195da2c3a8efc39f073a3fea8eec5050ec644644a244eb89d60f8c22051db8e1a1ec28ecc6cb14b5475e118827ca3ab079c6ce51d38c162b42084c109011947461b38a4ea39f063418051cd832e3aea8dcc5811a2d45fe102865ea2eb236c4b187a692472e4c44a87a10f3a165c14884c51245455e2588490a247074451d51138b7a16d40b38144a21303240a251078cfe38961f28e24a1af19b43348a7ea177019c0098ebca14318248504fdd94ba3f7452c50a18c7e19bc3348a4895cf141c0e58ae6a103132c25682c2998b067c63b8cc4a0ff07e417f4d4d81be0c346a6505786460d740dd8206a03b0a743614f8b873a3e2a7dcc5eb0e2e1ec27c5c7190f653e262818669080e0f94277904f19713dfe15287229ecb11a423584b307ed3d560c48b3a9ea707445d24f438546330a791c10d0ae9330e0338cc29e3b019c2f68ec1002a004c77fc041007e0c1a77cc12306b93bae8408eea9ddb140c7764e75862239d2777c31521413ab618c8eac8e43019c0b180788e3f1c7c04b87209dd73f647754eb38a163bfa73ac6871f7101c6013807092e3009c4b84e398076435a719c0271efd38be3bf8f1c9c5b00e47aa4e158cee3902667c6dd199d2dae33b8b6a9c0f26747b24dfd863638526fac30b1e8537ae3c4901c9bc70efc77746178f0a185a6ecc4dd1d5d352e3088d4a995b1d746564dd58ce633a26dec70b220d36563c08c4a9b23187c7594d778c46364269cc71112fd346e14d8f529a2f134c7d6498f836e263a682c61b217533f603380150026005c4904c83990633ba5d4c0c9175133ee7c58ab299df019c0098017002a26da673c18b060d333652581fd15592d1e0338b46998700547164c9985663074445895a98ff20944684bc1983a1faa5c4c2ef05fe0d7c1c083ae966f207c3e5811f23660852598c0d119212b2619082ee91bf237c5694a1f880e11045de88a89437065c67e4a17986e17ea509cb9f1b19283e06982de93ff011c18b821893f70e5c17f49f7803203c24f9c8cf199200648c449ef83ce2f02033c06713dd23e607c8eca91cb06dc0ef488191020dba437c40b0c7d1f1e28e8b88815707d417f406987620edc14282b480cf23e40338a1700d2348450f40a98fc241f2033c069143e23e40338d111435029600c89fa80cf0c6c0338a0f1a8e253c3f0894d1c1e23e4045c79506be01ae0cf8cd080cf27dc4ff808b015201ac349886f014a285c4f98066814b27dc4ff806b0ca61f1a033c0670156029433284650b0e23946fa49fb836a233a472c2031616148428f88e493e7285c0338ca71c7121be328864f10dd01ae054808b13ee27fc0348a1f19de01aa054c069143e345c4f9406b80ce02ac052806b0cba30fc20d858707ee11b2045c9f713fe022c5098069143e02ac05486cb142e1c1c34987468117276c0348a1f0e22019c045806b1616145c70349f793f6285c4fb8a1b00d2287c3658a130e22346a4fbc9fb142e13bc4fb819f06361dac503d1091299280e1c0912293f727ec0348cfa93f701a459b8a1e93ef01a450f86830cfe286c68b8a168dfb45fc37e49f393e6339c0348d1b143d27ce0348cef143d26ce68281ee8f8f26cc50d8cc300ce01a450f87c7142e26cc50d8ac71286253c5f287e110de280c07c830707020e5c4fd9023033e0ed44fb82b3175a27ca437c06700d2287c3e3886f142d280e1fd84210aca281a4d9c06700d2287c3e38a170d2e375432f486f9baa19923e3c70718fd026e00d80f0810f373c3d24069815602a403486db013621bc0438a0700ce27cc3e389778a2a1d7a3e3ca03013601a43e3809b010e27bc5038ac900d21b6c033904913fe011c1f289771f1a110c27783fb142e1a4432e4977810e22bc47b8e2f1df1021e043809b00d21b6c05580a910df326450786e322ae285a043c09b010e27fc4f780690db627cc0448a171aee1f1e6fe8a0e822b1dc418040898d0e011c18b819f056613bc30188f50f9622b410c86331f19021e2ad809b00d21b6c043811500ce1a5c58e90fc810f27bc034809b0db6019c04480870116280c43787c706423fec6d185c1141637f4507875f0d2e149487e486f8db602ac0548c990d46283c3718ccc8f8f280c4f7819f0ab601a404d86db0f8e021c50786e3142e1a746de801b003a043c8c447c78a06019c044808701161a5c32e865f07f6080c2ae8bef11ea17fc2e0917514151f1642381f0822b283c5988e328137286c3e28a0f0cd61d8c4a68e0f12862f945c9894b17be01a436d86e3142e378c37c86f71366026c4378a07022a34e44bb860313de162421984f111821fdc1c587c7013125de33589b3013625dc0ce819f032e1fec3fb881519ba3f9c31e840713fe1a844f9831915fd34e63358763129a383c6f5900e9a4b172c1f38e2290df286c3e28a0f0cd61d8c4a68e0f10de27ba65dc26904de0eda615c4a906da247a3e2c7c513dd1f1e3a887a08f8b286c3e38a0700d21b6c3e28763129a383c437c19f23a91f1e50d80690db61f143b1894d1c1e1f1c50b89ef033e415a3edc7e700951f1e50d81150ab601a436d8de30d2616223e2c0670cce1a143e3406980ce1f6c3338ac9140e01a450d86850cd61a0c33e811513e6283c47c89ff142e2fac0fe89ef0b0e1bfc330831b10de0fec22487670aae250c5f28f8880d3) (ReplayFast.packedGroup 6 0x16d409d848500f14a3e3ae86c0a51b148c2928920a5170ebc61382daa5130c8c02752878afe384a749c3771d254a16351858325070c8c3bd5281863628c293fc7870f0a29a293ed0b303ea010293dc5830d3a336293cc35f06c22c8453552778f221e3c2ed8f589e6b17041f28f350bf549d60e082ed24e709d412d526f873a47c271fc6ed1c7e3502934ce170f414936159907ca49707641764efd8cbe3bf43305247809e11928aac18b031a396276ec25100292d6628a924b14ce2d6454e924d153219f49238ed9a0ee1d925acd2470a2a146428d924b14ce145c5498789249a2a645ac8ed914aa19f44a88765129e1f848aa926906be07d476e5269a49614549268a9916b2146428d8a670a2e2a4c3c48ed924d229528aad15506be49a28aac5150a3645541d782b314820c7c859515587020bfc18f8edd94823cf45154ed98cfa2544280875d058a0c3c1b08edd038208c47eb91550eca290443e89450686236c1c086090c162a5454b8ed9249234e432f8b898d3610aa5acc515249a2a6433e924b14ce070c5c48a55061e2d646754b898a2a146c28c895103b229040ed8c93036a493454c8319158e253c3f0879505660b941748b88a49b145428b8a932496299c3c4851b0a322544280875d24de324c2a2927114aa0c3c1b09273153a355413a827b0382493476ec2c51fae1d94520894503ee3b72939c789070e1e848aa8964a4e3076c1bd82f2a4df145428b8a932496299c3c48d21153a0e1c3d08965180e1d9c18d8a2aa2ab301c43882c5061e33ac8aa8838a4db1c743d9526b8c2248b2934c2f30a8a1e52933c35b030a051a932c3930029498e26c879d0cca1bb454a52618f2a49761bc925586ee01e2927c47115e5492e92a924f2496250c5c9925ca4bf1d74361525d8a2a2a7428b8a930f02146c28c89510eba1e843ce83810db60d541ae8eb106f22a5c0a386ed0306396454a5255a4aa496e3de8d2124b31e4492bc3771925495628a924f2496252c592851b0a32254428b875d153219f43658a970d8635dc36d87190e2e3b6464d80151b3a1eac0f3835d24a7060c183524f8a2a493c54e851b0a32254412a8a970492324c69092518d962a62927c5150a3614644a88255152e182c28b8a930f0a092492589431726251445f8329140a27442808837249e1bcc37a8c9310ae1e8452a82c90d62054a927c5150a3614644a88255152e145c54987850f39493628a866b152a146c28c895103ee1a14520524ba48e1d9a924c75d0e361ee426c8664a48f0c2428a851b0a32254485981f506322902922c407125d1d2e137874aa487051c03c818524830ddc1248354a47f1c0c3828012a47b48f43108623123548f636086c7053e1c0c7f7514f8cd61a14522406780ce453a8c1c06723050036033800c9e77019c79d4f5980ce3d6275ec0671d793aae0338eaa9b57019c6d5401580ce0052009c0670025005e03380169d83019c7604c9380ce324a67bc06719ed2bde0338af6809f019c027405180ce014259dc067167501e60338078a4770d6c1aa898b830a262a91cc50322621d9a91bc2db05be18d40ad84a90fdd48d634987092467107c331523180ce330c0098017002a010c33145d580ce17542e88078a45f0c3c565522d858a0c3c8988acaa4570c3485b4fed80ce005c7f64b8580ce179c2f48b84a44f019c91385ed0bd6004a914c7c90fda0b1c6fa522780ce17b42f580151d822502912c7b31e860c1a1b9c06706e52af62fd905f1579488e0338697009e119a7f8c0670f661ec4621818d073a3fc2910c0670a4601e457b84810b69487e033837906ee0d3c03c8af7090a16e27f7c067002e3fba7aac067060619847aa865ea43b2afc3b1521b89ae486628e85bd0f8e16d490bc16722113a560c68e94a42b10142728444a09f413c2b1521380322d5419080c3133548363d28dcf1b39021e37180870ff1482e2e885ba9da7019c769878f23f61e441bd8f5906ea12c47628a732416483490786210f6a1ecc47d84dd0e32004c80b818b24230b9c180520f8d8e1b0414f8256a41b019c9058ed30f220dd43c791fb1d8a29cc7ac84b106f6324c31186c70d820a7c38b92030f6a17cc2f68526a417019c769879106ea1e3c8fd8ec514e60dec7ac84b124020a94904c717240f0e7c90152058dae1fba901c067002a004c00b88fa9da7019c3c791fb0b7e0b441948ee70f121e441bd8f59192612c45439203154a481476992018d82480436252059dce1ecc3c48ee7001e2a7c19487510e021c6438b91fd14162b0c4a28943129a2e7c5f28e0f0a6a1ed40b986710ea217b46fe905f152615847f2810101c62024409520380ce1e3c8fd8ee70f121e441bd8f590962480c3da87b309ba1c64505818b17c1480e033832924061b1c360829f23fe1c5c1cf8014a407019c19486230c4223bc8ff86c5054a1c5c1cf8012a403188c8ffc29d04ad47f65378789154547ee03385d71eb21e420d5cb2512ce244c44c86e3035632e280bc75d0316405a8fcc4d3079e123a244c01d09120962092c6990cbd03063f687c901ae04940604b678d362d9a8fbc10b060d47d60498097085647ce00d810ea3e31c743dc51178cd6390c2e085050dc6445a884c183221147be0c681850b6d47b609d835aa3d7093436151e9883a15ca8f3c3330b3547963768a5aa3c7)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x4dba9c7c5e70b6a4e362918525012126ee00b801313760fda9c5ce5d270f267c3ca43f98126329c22f93810b7616d49b683f908b6025c9b89386a7134e243c1877f14d94e26539878715694e1e2fb8577270b44249c1c1650f294dae062936aa703148c292808ea6fb15dc2fb43f987ea0fe400d89ba88b3116425983f8a6e3112c1e383f488bf4df422f937126fe49929bec45f26e24dfc9be8014a6ff06340c28ca4966f2cdc4b2537da6fa188c9b9537d81264dc428b801d00324c4c0a2936b00ea4d9c1f9537b849e07029bcc399073600529b8d37108be329c9bc818d24c94de62dc814124c94dde9a08aaaa6eb1f3c5265373854a40729b8c45f003a0fdc653936900ea00640a285b926e216ec28e85f6a6e300640a2936f8b724db63d6878ea6d306340c285b8a6a70e7c1ce801488bf117c9a9936908b6025428b801921ca154c9b5c16302894da604a845f26a6007400c83f300ea05148724d45953a2abc6a28a82a6cf116c2a94dd594b2295452d8dd514a100be0178762a6cb1844320536394d629648118a2ea6c329bc52e8fb514654d7e546850315314d76545861115114d6e28e8572a6b3299c2818a64a6af116c2258572a6ab32e454b535388be025c04a801d00320fdc6538075028a0e8499fc5e70b71117e99f845ea6a3296c0e88a46a64b1dfc3d0405b9602016c43f8fe39fc62aca22fc45f003a4c9434e83f4a69f3b1c3b5534d8ec62ab2992c45f003a0f6c33383f7194e0fd403b8d770d261a8499b875d264a4d3442b81e4a69b1e54580838106be0d340e081e710ae4d249a5876315664d14556534b9286253c5c987e10f421dfc52d8ea914614d269a48a6080b7016c3cf53258bce1c349925347955a4d1c5225349957629349a3c1d110fd117e99f845ea4970c949255343864a0bb2667cccf15394cee793924ca1cf2ae45558ab11ebe1bb4873520d95722aac71f8ab09ebf2aac2038a7e999f2a0c55c8ab5199e2aba22fd33b072e00741c0866707ee329c1fa80771aee116c22f844b0d2e1a8c38f93370eba215c3ca81e5069a07040f38f5f268648329a2c77f1c7d4d0e04393418d962aa2906caab15621bb49064f5f9ebe0fd299fd32721c94cf630f875ea6770e5c99cc7c30f1d4cde99385baa66b03cc17953338c1621fa998ca8b265f1b2c546532da11a2a62995c6cb14614ca62dc9327869e1e52992c5b50a2e0fdc1fa84b30896137a991c37900f1261e4c386e30dbe3414490532180f24c7e24286c0a3db0dcc8f6531d8312060c1ae531b83a20c2c10a530d8cd64c346ce4ce58a46339298cc1eb262f1bc432052d5802a4b5298ac3e518322e7c3688ae796962c1429d8ae70a653d7e65383f70d8212cc55a8f5f08d54c4e28b90e515d216ea7f9c55701a23fca988cd8d0a661414549530f84961b1a986cb8f0ed14c2e1668836a6131c443dc53078c361c4461f5305833a067c8af48858fce01221c8c885072147368e683b49e1f049c787530386323d12977cca708cd4b5e7068b6d0bda17ac85d506b8cca4ab43e34ff18f7a49da5c5c68b14ee13bc3b58b8b21993af60c3835d1d2a09d412c4b659d7a17ac5b287ad0f523c74778c205060e4b5c2b88d9096cb3af42f585ed16ca042c009839d24492d9675e85eb0bda2d943d98ff1072e0e748ef8313240648c43338ef096cb3af42f6871d0e0e1c447608b6525cd3af69778ebd0f621c1c83552ef80324b4c977839d073e4b02977d2d30f72196c8fb4ebd9d7a1ee48f892a11cb24ba494f8041060d3af61ce839f0f562d949608ebd0122187497782fd0cc93af675e92bca0d7310c3da92f31d8e0e041cb839d073e477c9018b650026246c00f906b0d163042980c14119f94bfe1b683b6a5fb0a6c18352fb8e1e00aa97cc3cd0aa14bde06882dd1826046a8f4c57d23d14bd60fc8306a5e70e741cf8016938715544e180f0a5e307e418252e5a5a617b497252ef802e108c94f52ed873e041c18352338e3648ca4cbc69b03fa10845b38d670cc61d7496b92a1132d4bae7b58aa0a5d3109c02152a1821a4a82973d0ff12794b9696985eb00254b5e8da830723ee4a8495692e1007d46d61cf91b49f973f2c96b52e39bda2512970c4270cc93d3e1548f4f08894b7e5b692dd82164ab24e9ce0d0afa133c4e952db98ee14d296cd05d15713e1e5268667143a26b451b87611506011c3b5894d0da6305470785f50b16067c6fe858d0a520484807815d1f0d4b5e0c684dd054a4b560098017127d3f2e26e818d054a00520ccc1991f954b4e08585210af54b4606a8070a59f1c5438990baa59b1c2438590baa59721043f752c98bda04341cf80931cb2196c94f857b0a420232963c9e7076d4b16246920ea5870c7c72d52c1884e10a4009804296cb080c30f80150e362d9295fc017002600544a852bda46233bc325875d0af54aee1028eab0af54ae60578104a56f0d9475d52b58d16304492652b3845a08ac13b82bea5631c5c3dc52af863e41fa956c61f0c3a00fa955c8cf255303cc953c07303bd2f1e18e8047178d4a96266842aa5470e7417f52a18e361c7485d529f9d82147c2bd529d9872180294dc503125d4a6636286c1037e095a8a6c6f52299385637686111c29451e28191470ec54a5e72a87b30e1a42ea94ac5050b822eca948d2910b6d4a4e28b8ca52523) (ReplayFast.packedGroup 6 0x50dc2fb425da7ee4ffc0e7825d0d4a116ca0783f7194e01d49dd85ba93771e1c518425d84ba4fdc0e7933884bb4fdc9ff81cf07f2179c2f18ae90b76508c12e905908b6162212ed39f07ee0fd44dd80770d361c740d08d9104b951262f494290b71511e0a28edd09ba16e2a22c6c1053e1b1a62ac4ff07ee329c03a80770b7640d48848c55003215dc5c685f70d8a025c12b54438e323b0aa20c2b7048e07e4153543f83ae0702a0dc5b50916154c837941b287b024c393543b8e32091c3615439827e0232905c69b1d3e186ca19907107e64ff4360920b00ea1c540c393f4a86f4c2430d8e9f001e17a43d48d390d860a6c67754358c363a7c2b98b6d0bca42ec96786c30cca091c68d54338c363a7c27f83f7194e01dc36390351dba483aa18d3ef265307e49948306a85b1c740fd8664a8431ee48c085b4a80f077417653f3a7e64c4c78b8552a303135c57441cf87f2073c9fb937d23024f7c3508075095e4ff42dd94230f2a31540649407190d4df63ae85170f1e329c6655181839e5084349844b08b60fe49fb8d210f1e1e5439c937d07e241647ac9423283605ac1bf848b1f3a50b42fb809323014df69fb83f7194e01d403b85b50b7640d494c8c550192025c9be542f86120c12a16c577018632f2a15c6231dba1b0a987c623261d506609a813f283201e2a14c183027e0c1c0dd808ca84f15dca12c75f0216188c01f54238b6a3c5c2dd5421a0e21aaca0fc6ff1b8d507668d8306a83716dc8378721018a50667ce808ca82b4dac179540d994e4ee436285bb05364424183540194c6299c9f8ccb914d5073e1fc83db0cce4fc49c481cf0a02145c28e852509fe0fdc1fa8ca700ea125c34986a116021e541af940d0b725054a0081e7282f43741835415943a27a45398abb155e29345488a9d26ea21fc71189451286236c2e68be5059a502c038540d828a44240b9808d034a4e24183830103ce0c24a069401a8021d8c4a58943164a2e4ca098d41148a3dd45355413a7f21e82a06ca1d135a2aec5578a91153a28dc9868bb7005e268c06a82911c71502618082ff007e07fc85d41cfa7ee4ffca04845b0d264fc4350844b07f2199c9fb940f194e16ec1fb807518aa00640c39109281a15dc2fb8097040e0c14184879506be073c5388a352823406c7938d5ca81f4c4c82c8f17830e4daa0e7d3f727120f6c1fb8ca700ea125c2dd8187221215dc2fb84bb0ec6250c4a68b931c1e1e843ce93f90dda4ccc50689d9133a2a245228a6b039e3e5478b540d94e60d9c3ca8f5906fa12bc2dd8e5d18a9502e206855ca8134fdc9ff83f920e20fcc2dd80750f2a31548848c87018a501ea0386ab063e4f2410d8304a80f1d7c3268306a80b043c1805403840a0c1a805c5e10bca15dc4df90bb201632f2a00cab31c7e2ab29ffc5b527e6329a9fed07107e612dc2da53fb8dda1e8a9fcc38714d94fde2e984fea7eb004c0a253f38b6a41bc04a8ae8a7e30fe48c585e90bce4bec9f7ccc321760c1a12ec25d054e19343af53ed83a24cca9f5d3eb0dc61b7c55453eb95561bb455853e9853a0a5c13e4e4fa6624cb47278cfaa7cf0e642f38016a7cb093436343f991ae0fe29f1c76312862e4c9e687a10ea2388a9efc6a107e50fe61fc85d327bd4f0631193c09d3b179c38b8e9ca7c3178c9ad53df89fe0fe29eed373049a4f6e36186c709161c9a1a9c3530b794f660c490ba9da33b4457b53d79c9e25229eac03d04494dfe291801b091a4dfa9e9ca751af62a329e8ca9114c2331451b53cd95164f3454853cf852e08929e6cc5d15114f2e0b6816f05e54f2618f82f09bab375452e53c794ca4d6471153c594ca2a4477a8a52a56b0c6c95a4ea5849600543118ea4a78706240c293c1819e02326d2c2a51b494efe88485bca77b181c3328b00a77739740a253a1812e0e829bfc5bd20ab059c0c2814488bf0dcc17943f988be0fe428b879506ee0de41a7905500f14d9e36086c50eba0d4c2dd4f878a3a4e82753c5251d4e004a567c185011a14942db445f9f0e117c9dd937f159e1e3c83787ad074141be28b85b50b6e41c49b59366959f117c7c393bb26fe145c04b82a5276e2b3c837808f08b6112c2a9936b018632945ae839d0bed4eee6539369276e4ee49c685b51bb213748e3807724014ee665389bb002e16ec1fb875d00ee483a9dbc2a51d8648029dacdcf18b94e8e58d93a30b694ece00984d52157149485553b18e4a33ba7e6cfcd14c14ebe53586e314dd4eb65388a5f058a0d129d5ccc906054ea655d8ab315022a6c5568c5d080e373c6a5411d823a25f2801c2c520054e9e1b38a72a74b2dc44c44f8787f23e1c9939312a7472ba41e480909f0f0fe49bf85170702199c3ca93130f1e0d7c9b5816520b20514884845b0eda006c83883f30b6a321c3d693890742025c1508bad06060c247c387a112ca25ac60387e10ed6356c51a4f87956a3e1c55d5123a246293a8f2d1e514b14e862f08017002632f29cfc44b266d4e661918778a66f0f1c21553298192043a1fcc3f9194e4ca43c787ad08be4e642919336a73b2e4c5f287a126ab1d443bf8a7d26aa2aa29cdcab50c164d229cccca707ea116c9cb851d0a4a277a9cbc5bb02864e5665e89dea6df004c00f43f9994e4da422f83f926de0e829c9c367272329b43658a6ea6df329c9b4938f1376)) (q (ReplayFast.packedGroup 6 0x29f454b8ab127d606ac57d53558f7e3952920c1bd05fd402e9b88795017611640e783f91dfe0de41bb878f00f21eec3b684af272d37be3d4878e90931ce43c740bb8f2a0fe40e780bb10923bfc22c8dee9dff35dc2d894969bdf37bc6fb90ab1dfd37de2d88df69bdf37bc257925c9bdf16ec6a9c3510d8d21269b880ba889730647fa40bba80a1cac805844b26fa06945808459039e524c1fc83db0cce490477085bb206a354c10486a127be0fd424b87951e760d7c1a887390e7e37bc00a84bb0bc202ec9aa89e514322acc55693a90efe0e241c588491c7d4d5658087631296250c4a788af17262f949ce87e1214e21fc13688df26aa1e7246fd1e50522395c37689dd0db20e2c46f4e5793b20c3c1c587f71c0e218c0ce806881772aeca2980ba9bdf07cc15340bb8eca253c3f0894317ca252c5928a83155e27a44d68a9d1a8a395c8308cb922f202ec4d94d53a016112ca4986670f2a0f6c1af939b1aa62c049a789451832512c3bf8a5b1bde291aa25d34f128a3064580941b23ca18d40e89437948a1bb45235241839e4df422c83f9248150162259338a7c307d417f822303814e8e9f5879c889734840e78459289e05049be900b07f21a9c352845b08964f8492085e728614906920942ea6fb402c22c81cf07f2199c9d18ee121562504490893d26fa50140e784591a424e8c77090ab25cd50be2da85b7095e04ec03c541b9d8e2e52a02c93f0dda4fb63bf8b94a6fb00fc020942ea6f705041ae537188b2073c56d9290a67f0c4c5ca500b88b22c2c22c81cf20161a4c838866729261a54855933d07b64cfa931cf3b0f2d402e22c81cf20164c4c0a1933d25cd492626c84dd0cc9402e22c81cf29260fdc1fa8ca726e201dc34d90ab206a16d40f293390bce4b9c30f937b0ca2482a22cc51708b2329c292851d07f21e3c3b7940528ae0c0222cc5250a2e073ca4983f907b6199c1fb83f508b2329c9b8807724921e3c3ca835f201634849be86a10e72079499f926302820d740dd9454a4c7498c58093491aa7292c52f8aad1566074418586ed0efe443c6a952638a3a1d8c4a185010eba4fb426f85af06ba06ec7349262a7db1d74a0d533f928224e448d93ed1279402e0e787950f1e492428b8ca70a4a1d7499f86c10d8e402c3d4944aa67f4ce42929249039e4b9c35387950a2e329c3ae83f9267e50dc0e0822313f550de0fa86a6a493145c1fa86932672145c1fb807729260fd434d81e50d264dc46538525039e0fe4a1b924925cd4ec60478091011a4ec2a25c3510b7149263ae944b293639fc924937aa9371d7499f835d038216bc32887b8a92b525400f526397262f942b08a97153a1dfc9314cd39562334c523549784aa0d72a49c1cf07f2525ca4984b70a9e175473cc3731cf2117aa4cd0ff1a09525e27f9492a92b2dac49e549390ae073aa25c1410bd2512aa40cab30f9e291a99fc351049e512c99f9480a6f74dec00a54818bd20052a0dc015049e07fc0e0500b9aee024436094450e4d073e1fc81cf29024fdc3c787950eda1dbc3e09493190e40dc1fb83f30a2e41649f986a30d2e508c0b5941b09aa01e48058b8d0bee3e740c59188a927073c9fb878f0eda1e547ac84af291a4fdc0e7879506f61e3c3b783f907ea1a8c34b90bf237a27caa31d4630d965192a48d457021d27ae04b89eaa91f095c362548d8a2e508c2a9548ba73e4622a44cf5f1531521e3ce8965192a14daa42c51728464c4c5749483812a4daaa40c1cf0f76343c27f878ea8ff29144b08a58a8fb292452e90a983a242a44b0547b86420bc43af81b9133551e628187dea8ef1b8c3d154758ec6250c5f28a9d1f6232e2a39c38714c551c63d0946da8da4fe2a37ccc321760c12a36c6ed28b551ae2ba946989b210b2a33c525289951965378ef514b9518e5368ef514b55186064803ea8bf22c4498545d94e20e1c9d44bc58a3a2f12a2dc38714d5515e0c59456a8b3060c2bd5457830616e27d8cfb115215156a149455060d46562459194a8ab062c2dc5453861e2982a28c31f05d9513e2db85bb0bce2ba2a26c30719865034020526b8f0e49aaa25c7b9230216e2a24c34110f222a2a23c2690e6d50d65148f3d147d0a2e6698a4484830d241a2828b048150ce5208cd3153104d635e824b0b7204d403c4b8389de101c5c14b6f96de2612a06c1ff060d4ee65448a85197229d2907ceb52701097606f802e839f073c9fb878f0f86483c12e875d0a2e329c9dc86c727ee0fe4a2452cba59607529ddc02f02ba388a9dcd3f704ba149428b920f011a073c9dc9338a26344c43b153b98126025465383f90bd216e43dc81831cb21c8a907c25d0a2e0fdc03b8075194e14943ae93f727721b043639447241d4ee69fb878f039e1f0c12e8517194e4fdc29283f700ea05142dc878f26e21474280875d039e0fe42f387a9241633ec35386670ec6250c5f2932d0ac203e4485520b99de36444db425da7ee073c3c787c327ee097481a8ca720e2116c82c809515d212143ca8f590bd240242db4b27964e1d9262ac75f1216188c9cf425d84ba4fdc0e783f924161a94353845b0896315482c878f20de4dac3e190e50f5250ac485939f818600fa62ad3f707ee329c03a85b50b76051462a80190bce4ee438c940ca41709749fb81cf07f23a7ca19920b0d5a41bc22d844b286a) (ReplayFast.packedGroup 6 0x1d74a5c8feca9833ac44a0862119090d4e1ca83931fda122c38183530d894d1e2f2825300253ac63118eb09adb01943f688c51ad94cfe37b840f0c7d35b656984f11ad94a4e27885fa9f2f2b4c27881970c0117562ea92929aeb188424694c0852b1aac6ba82951f2e145c2e980bb0f2a53d482d914120120c9c80c85b721ca006406185f713d647bc1038304a647256c0724f97890a13dc1f885d1097130ae04f80a107690a566ba86af0d561cac3338295141a27644ce8a45151202eca7e8763128a250c5cf8c1d172630ac3d0874f0ea21e0c7728a6b1f2e29640e88313268e2efc1f0826f123130ae1c0923706ce3a1453542959aea1aac05d94fd08661cac3338295147e1d8c4a28943129a2e7c5c98e0f18561d443a987831dca28ec7cb932314713fbe0098feea6471d8c4a68e0f128a30744f889810d5e1cac7ca830f1eeb447c48f4c2b93e226f44c0879d18961be4a7d85bf0b961734a7a933f06ce097c51d8bbb00f10a5605d94fd0d5e10cc39586671eea1d4c3c18295140226445328f9714a64e5c18c87cf128a306460e82db1bea30ac7fa4f979eb253d47698af70e720934a7f86c4852b1cac3b1894d1c1e37cc14a4cc78b7e2bdc29a85ff0bf6097c66342958ec6252c59294ed0c12506c3a88945173e3b9460c8c17129a383c5ef87830d5e0c6414a8f951f2e0e043cd838b264618fc2df94e929f312fc2fd4f75a9fa53e47ba54ff8b560d6a7bac7cf1eea250c5328b930f420e0474254f98c120c643e78b95128a252c4a1894d0df230645cf8bdf164a2e4c7078c17283637cca7c54fd890a13dc2eb84b8a9f717fc2fd91910fee230425284f0a9f31e841c08c4b0c121abc219872b1eea0e2c14a94e926461214a7bc4f709714c8ea7a8a4f1d0b3a147499322a9eb3d643ca54e98fee1f9418c85bf15ee17fc756825f0752012c7e281c904314c0646084f09f2f250c5c9901b129e1f843d294eb0dee3e5a742c35706aa04eca744921a52209341bb8aeb1a7e248431194b91d0a4c041ad54f1870253c4a2d54f387020e1c53294f19d264a42a77c94d1c1e067c807495d8c422572a76c1eb0df23672a75c94f0fc21d2aa74c24d00f1506e01d80390c894fb63118e71297244741ad818500294a4657b9290a7c71be47e4c3890f3d3c4624284b89aeb199c7888d751f924f8c4a18b930ba6406c42b8a6ca7c7291c3338765063a28c299fc0650fda231456984f12322180a7e4ca47155226844ee8a1105a22a2c3b18943129a253c5c98e0f0fc20c6480d8f9514da3f243d286f70df24cfc3a58f96a67f0f9c2e593e29f2f1fb44408f9715a53f261ba8381233e2fb409d8143266a239613988e49aeb1dfc7888d75148a3f2491bc38128b60dd48cf8bed0286215c57b85d304e652ba6bac77f0cce1bb46ba4f1196021cac3338f11142227744d08aa914b6291c0e883130eca02ec4a28c1d1a660a54545491986261b6448c891d0fe603840e39099997e0b7a14ac1d106261d944a28c190c6a0f84254894b164a2f7c141894f0fc2250c5c98c1d21321bdc14a838b0e9648dc36c8753123a3c7c3f9429586261fdc48c86d900be447c1648294a46f1d2c36c8919123a1fdc3f9919106da0ec284cc1d106261d944a28c190c6a0f844a58b25183a41cc99f87531bea48dc84c82de9e23199ca0d8a4514b2074418986d30eca02ec4a28c1d1a662a2452c8a45062607447884d338ba645043ca80d11a653c463b289431726251460e899d13b228343bf93ed0de61e841c58f1129cf03841b682e2a8371bb43bf8667283553968049140a9c7227c1f454e18216106402154df9556350455854dd86320c6c51054db81da4502a6cc7a3149d535e3e18790a9ab1e542428f58a9a703ec71c54d18c2618fa9edd11529a207fc9ed44538af6114c2ba50018fd24002a61c51701de530a7ffc87d12ca0d0c7ff879ea9a306ec88a54cf86260c7451154cda7662c6aa59d4b3271d532e2f391daa9933b443c75265872a4992a63c35d054e050400a54c59aee09540e0848b0d860a8c39354c38baa155aa60c41907b152fe29185b70b6a04ec2408078a97b145c2ea80f10aad3fb60098feca23b1c1488e4e85a6e63a12a5dcd170af51ffe00b90bb0ffd52e624587030d8152de1c98012a96b16242a854b3890e0242a58c487002d52be9e59334a95b0d5c1ad829d04b152ae28e85bd0286092412280430846471aa54caad1a962acaa2fd45f1f19471e2918017028216f246bca8322da2ae205dc8d7017612dc1fb8523238e1d7a726caad1496393452f54a784ea1e42a52c7230f71528e884857aa94316a4868549f811e1c8aa4ec4ef14e90dce1b99334a7af3fb400a93d7257d526e3048afaa9271844322547184ea1b1aa2acc591b194d469a887dea89f09d4153544b832e2b4a597c377165d50be1268af691af174c05dc8d7017550b60a2936b133e01cc4c154158bc2179400b540589ba1c929efc99f28294ea6639939da8e21e729cbca5303a228fa92ac79507de49529cacb7703dd402e8058a7ca6fb3534517524194b62a2c6a68a30a32b50b4356500b95162aa454b84598a0632e21fcc4cf09ba1d220e7c523206a4654a228016817711640e7879501760ddca1740bba01602ec22c81cf07f23b84855878f0f761db43b7875f24824e529b8caa9156a))) (q (q (ReplayFast.packedGroup 6 0x296c1878ff31c121d4c3d0879d1896237a390cb010e421d8c395894512862e4c77f8849141a27644ce8aa915121dfc62a484992862e4c77f894d1c1e252c59289451832340460b941b14222a2c4248c789dff29ec6808a7c8e4316fc2eb8af704be1c82696c2c503962b9c69688da98ab1b443ce87a10da61bd4379923714b22b9c2e6838b1c0d097612e8048909309b442b8a5b1ee21b64573891d0b9a1fca390c76316021c8239dd0cf19fd1c864a68e0f12862e4c4a58b25128a2e7c60c873b182e506c6f98d0114fa2a2c7b883e518f22b9c29d81c30e42296a39dcb9f141a27644ce8a7b15522a2436883e518f22b9c29d81c314b21c86068845e89d313a43f391ec86a707ac350835315021c8439d8a71109231544b587e11af2297c8128a349af302eca7994f498ab1ceca8848498ba63154547473b81762f5442484851e2242ac39d94c090932f54930472183d61a841a98a81155a1c84547884914e21e0c62a951112ca258c5f7887b08b22a6c28e85b70b6a048c24294f514be0e1c8014c5587ca28644d486af0e5616fc57b825f203625944b48c951c1e14ec7b885ff02aa247a424cd332a0e2bdc9488b1b0eba53c44a0435383d621241a94bd595ee169449048498d42199c5ea884914f631546398a6a98ab267450680bb0d5e1cac333885714b21d8c4a28943129a30645cf8b931c1e54843a98c5515121e548a0835f061e03445934c558e9e3dc4a8d48498cce1a845ea80bb0c12212428b87950f1e45041af873d02d61d8c4a58943164a2e4c6bc8f1129ea01e41bb951518aa1d4c1878ff298ab1e841c08c549093182435786a10e56199c4248eff0ea21e0c4c489f914c629941f28c79277654747114eff8d422124333876312862e4c8d69508909318243338bd501761d8c4a2894b1286253460c8b9f164a2e4c5f28e0f1be654843a88849277214742f294b926423bfc382923f282a2522990c4851af242ac4a44eff9d0a4d9c24689492766094c92e8d3e909354843a88667182e1824357872b1dca546ca9387a507023bfc4248e851d2601d4242952b2641549e36d952700ea01dc2429321167e54ae85586211275549e7429367031a1234a5c9526aa372c5c5a585cd2a35549e0c6893b07264ecaa90c0bb0f420e0474294f3890a12e439e878e97ab16fc57b85d30b4616943b189451296250c4a68c19173e2c945c98e0f124254ac3ce87a10db61b04a2d8607182e506ca93492186ee09341ad435383d61c84350866717aa0d4c3b189431726545c490875d251a53c63c782550e721b0a1a9c6670d421c845ea86af0e5618243b189451286253460c8be51c1e305c6f994f10ea21e0c1a98a6314ca0f9463c8f712a410d4e35087210f1e1ce41a954f18ec6250c5f28b93128a18245ea879d0f421b6c1a994f10eba140428e86c10f2a4ee446d848528e63d6422c83e518f2295416b802ea9e31d8c4a18be517261e7436d87a106a653cc8d6c76312862e4c3d0879d0df2312c4a68e0f0c12252c592941b128a306460b901b14c631e413691ac86a71824672835316363ac4280851d12a232e449d4bd58b7e1d8c4a28943173e2e4c5ea8a7b15120f9458b8e230f421404a784bd58ec6253470789431726252c5928945173e30642df8609182e506c5ea95272a571e0ca94ca63162e2992a93caf704be1e743d08c4b0df251cc80d91ad9be629947b88f95235954960cf80e2a243306446d91210c69541e15d8d3306ee541aa91c361061e0ebaa7dcaf70bae53ea390c0bb0a2e174c65285b50f2a33943c79141090a1ce4390941906ee4daaa90d3bb2a35547e53382c514a92f5657b8bd506a55476255951b84da247aa7dcf592a010d4e699929106ee0aec12694fb06a634fc4a4551981761542a8bd01b14d5545680d8a4eaa27028c04e8a05080e1112a88d01b14e1543e0fc8cc2aa1b10041e2550b92c6406aa84d01b14c931ce639901a95cf0f9460c8b9f15cd34ae29d853301c234aaa83c24d1a7e53ec4a055058a2e1542a81c371280d54060ee9450a9ff077499a54b98c4652e4a7f8014a58b007431092c4a9ff1c14a154d798c4212346bc83d8a9f7075c125827ca3db0124223511d890a35da84cc1cb1f892fe65fc84850d8d34ce310848d297244748e34bf9a3da01e25eac75d0b4e4f921a9c27d1a7e070c0eb8c7912750a5601f8041175907ae14a8a4b155a1aac333835315661dfc3768bd514e21e744b587e103d6174c3ca835f146a0c5c6ae41eb95661dfc55686ed0f3a25946e694a9149638fc0f481eb14e210cc3688a8f0efe1bb43ce89691c1e259464a8a1913ca26a43958bf90da63e5466e87d50fde3de44068e2f059a1f341f0840b0a6e35b40714bd5852a2ab41a98ab30dda1dfc05d8a4b2132174c42b8a5f03a20c2c3ce8bd51a65426614a8aad06a62acc376877f14961aac3338e3f0f3a07ac0f4896512d2240c4388dcd1c1e52a454786d1149628644f289a908661caca7d8a5f1c9a074418586d307c23e54a748cdd0a624262a7dca8f143227944d488570b7e2bdc12f94e99f2a50be2fd87ed097e3e5e4618f9686a70a5435580bb29fa292c1a98a7117f2406c52f896929ea383c2df8d2f14690d4e3558295017653f41a98e85031a0e4c7f6848b0e061b14a17936686a70a5435580bb29fa3a141a98393072a) (ReplayFast.packedGroup 6 0x2aec4f489ad143a199c54883e518f21d8c4a5894d115e383c7ca8f7104da33743f787e9108229840e58f79005e036406f91a29083016c5578609078a1a845418abb1522199c3b189450e5625347078f7118f209b44d68a1d1f2a1fcc48e86d90d5e1fbc4208cdd180a21ec104858d05a21ff40ea8a731c224e241a4cd7306910f1602d8abb0d5610cc5268aaf0c1227a450e866706321d944a2894b128625344a78c19164a2f9460a8e0f0fc202ec1e285290a2e174c2ab879520b603441af8a9d146e067c4d1895b201e180c090811b02fe0a14107820d0c6a19047c784c11e9a0fa21e2c05b155e2aec52683190cce1aac3b289450176307448c8a73274e25847088d790f2a2ad49c4835f1eb21b441e284f708de12e2708c05b155e18247ce8e3e9233016c55d86ab149a0c643338765129a383c5488f95155e18244a280bb183a27a44d68a1d0e561ff4530934903a212a41f08e110d5e443448c838129d5384655d8a4d0c12199c9a484a906321d944a28c1d135a287455a8e110da63e0c3f7510da9fa3a123fec4e906ea215c57b85a512421ff27e9c0b501c9395e28480e29a6733745fccf7926162bb256ec1df037206dc5fc44e980b62abc3048d331cae3e74539835f1576199c56e8a6128a60b147eb8765164e29344a280d1183a02ec88f914114e6298433394530eca251460e8ceb0d422a0c5cf8c1913d226b450e872b15223f4c35784e90b96546c6964fd394e60b144f489ad143a4e2455a88db0a5a4c5256ec05b155e18246998e571f3a0df405d8add0a2e32948a0910926d60b9c8f7830095bb34cc7ac805b155e182472b8f9d01761e3c39e84b908de0df424b8d79156a4e241688a7306be2aec33383c51506345ca3a851d294616da1e2c66715221d8c4a787e112962c944a28b9f0c1227a44d68a1d0d42293418c86d326322b742e68f8519ba1fbc4058fd310fe07247bc853711b60b3403880e3078a067c20583b1070a2b4a7e9c3e10a56236c16682cb15d93e7655d85bf0ba6175c57b8f5904be13a272bcd3300b62abc72b8d3306f20ddc57b8b1b01760dd4a5e4e57a4ba0de41bb922115ee2c6c49f911d15760dd4a298f9c9a6734cc3ca8e3f80b629cc5578609157616fc2e98af71522097c2748fd30da2443456ec6670ec6253c3f0894d1c1e252c59289e9135a287439584330d42293418c93191cae3b0c0ce83650c0a2b741d844e98cce2a443b1894b115e251460e8b9f14e627a44d68a1d14c2514c9d38361058a2c144b08ceb1f221a8471f8eef12e2072c541912109d234aa7e9cabb04be3f4a886d5010d553f4e3338a910ec6253470789ad143a1cac7e994ef146d3f4e7ca891e95bb0e1456e4d3380b634cc3fe87949f3b29843338ab515761d944a286d3183a18244f489ad143a2a443688e110b9a33743f78f830d422a0c1f28c7928ea072c7bc802f0a3a03642da8aed08de54327c1ca6113d226b4526939b03a20f8429881c705be0b243e64e1195762ad43338765128a1b4453086d3129a383c4a58b25183a18244f489ad143a1cac70847fd80b62ad45578609157627a44d68a1d0e56199c2df85d30bae2bdc2ec8a9104be1d8c4a2894b129a30745928e0f0da21ff453094531c234c5454186a1149a074498c8e5729ce3b0a3fec66700b62a4455d87630da2253c3f0894d1c1e097c19482d11c221ff41ab835b070209cc8c1830907623bfe0cf8a368ffb016c55783291522097c55d86670ec6253470786d105a23844304812302861ff4a7f86aa8ffb199c3b1894f0fc22534707894b164a097c4f489ad143a1cac21986a1149a0c6498c8e571d8606743fe83b101a20e0473c4ec38fda3e5a72bc6ef29d218fa708c9ad143a3e544404d339c222bdc69987390f2138fe3a9866714c2514c3b28945173e307458b82db150607443508a4c8693001416581a906860d241c2812e9c232c6c672893f04aa4fb2699c24d1a663e7469f893e9b0334b431a4c55853a0d5a573c2c5106d237e2da8d810b71212612283548e77074418983531c211c863828ec286a7306460e8f8311b507ae00c80f280b7199c0f586a106a62c043908aad15022acc376877f00b6174c39d8d011c7e25944b58dcd0fc22bec54d883f14e202ec0f385170aa215ac51a9025175a297a41fc5d30a2e02ec3ca885722820de46ef80f08e77016c2e9851706a61c840f586a10cce32942da90711a2e45040b1873b2946517239dc5d3194a450442b900880b70d4c3908ab30efe2ab437681eb0d422a0450c89e513522c0410486670b1a2a3c1f2805b1a0238fc3ee896512c6240c64a8dcd122e1b445a594a9034e1b4c200873b107e29c239dca1913ca26a4194885714be34ac2e68cdd10b222d439d483f9a5a0754886883f1fa6236a02dca8f15662a045568a1913ca26a410485bf15ee097c02d838111be0e1c53888490b4a17842f28b2f1fd9237e5888a9a80b70f943bf8b0118ba016c4b28963192a373436885331a822b9c0d3910c9093175c92e8af70702147486883550b1616aca5585728e430d4c0f586670e424e249d447218d42082439586670e42145c2e980bb10ae1e548a0835f24ba034424b8763128625344a78b931c1e1f846f98849155229643bf86d30f421e741c486f31cad21263b1894d1c1e37cc4a787e112862e4c4a28c1d1a02)) (q (ReplayFast.packedGroup 6 0x16dc56c812323be400c9014d33870221ec60e8b9f0b7e2bdc3c6825f21d634cca6ac30f278f0c6c5114d3384be30ac8eb8a591382294c4c28a550c12140c6c6912924723b941f08d32a3af0b1467583612a46070c1a182a923ad43ae5cf8989138a27e45328a4f278e4d647728b0521860c3c8b290ea920b016c652849f0d4a199c3d887b9073a0e7ca7f890529fa53542da54fd95ee4fd63c69500920b1ee41cf839d0702253c3f0894317ca251460e87510d5e1e642c694fd120a16dc6728ad91d4e477c67e93f5002a4afc00f88e10066221c4a48ceb061e548c0a68b610396074c7cc9509855a3e92482c7b9073e0e741c08945183a2e7c2df8af7120a4dfc12f950923be004ca86d2bf19d64f5c4708033110e2b8e5718948aa13251443d87530ea2122c04885bd0d8a02b40918231068225145cf836106ca27d452989851dca14d43f7880b1b5e038aa83c36114b953fe9ab8d7508a6042c85d80910c463772a7ecc1d173e1d4c3a8898913f22994527878b061e3b9488f8f1f0fa9329628b85d3194953ce55890cd148d4f7e9ef920f0b72135c39154f1812a024c39154eb94d629bc5318a6716d629b2a74c5bd261e50e2a6bc61115cd486e26d921aa09b413418154c38b0e491a9d9d3b30f6953061b08b26a8331c5c75153b3854a14749d984531676486c85d4ca58b6a12146528ce5283241be837939aa9734a5c3d954758f7a343aa2ec4b10b79462e6529141030a4daa24fc49f00b651748c592fb1709517624f805b0f7a4a5a9a4c29d0d8a168c3c753218f7a4d2294bc39f073a532c7f6523f873a3fb2573c78715cd34ce1658d32962f2834a8989fc893f016c91f849f162e179c2f4927d872e4a5c912523d8b7e3482761cd2115ee0ddc6aa4b1780b64c8424f473b8036124224fc05b247e48f458b84330d4249f42f385e90bc6199c6908763128a30746878b010e5616fc57b825f16e63b0ca2e8ec7093e1e1c39d545d9ff64d9e1ce92fa8e770b1439d923926cd1cee1628a850e76290224fca5b093e291a761c763129a383c6f9894317ca252c5928b01131227145358a6d14ce4f1c532935914763e541f38b6126323b0a9b3c961147d49f602d923f16562c5c93e923d1a422bdc5b9825f0d42343c3338763128a307458087b123161b6c387838126ce51d43c393ed94b6258452353679d8e1d8c4a787e112862f944a58b25128a2e7c4c489c514d627e45368a67240629949ac8a3b149e44a40b98b61263241cc7d2527d8a3a49f422994cb23161c3c9ec4b1780b648fc333876312962c9435593ed162e179c2f4945d26cd52ae53a8a7714a2140c57354a995c633aaa00c7510f0e5002a2ec6db0e1e33f400a8013002e4afca4d893a962f016c91f8d0f0cce1d8c4a28b9f247a2c0469085bf15ee2c5c12f8b7328ea5172a51ca89150a526c53a54759a422bdc5b9894329961ec48c5870f28ea140441b82c523bd51d62ec85d7073e358e9fa80171ac551764c489c5149e27e45368a63262a299258bd5290f0e2a2c58b8a7ca7db14742f1927d2996462c38787ff2767178c0c481850b7a114ca5d53a99d62023a9cdc5170b6e4dac2ab523da47a1a8402d8701247e532c9b3cd2115ee175c15d84f90e914d2638087b0a47f1ef402d41cf8c4212340e74e538eba050c7298d3ea47b48fc02d8667269e251460e923d15ee3482482c623120a1b02990c397231548f602d870126421ef4a6587b10f6617a491e85a31a4148f69db8ffb0026480c4b0923ca643016c380824d0d861b141cb8df723154c2e03994c2a4fb178c3d8495d8a46257291fc05b1ecf1ef442040bf8daa02fc66e42eb85d62bb205fc03105be3de4319853680b702fc02d8abb0d4a1a9c3e1884128a63d9a91bc0d912e13d9e55c8aaf10822984917894d182a251460e8b9f13d226b450e8433041228dc5778f66a3db1b5469551ada846450271fcd4f18b931ce3ac8f1e817f016c6398ab7155a38fc3538209017d3c662818f18a347147408584530b4a033a739c5532a0a40249894c738cce016c35382090d4a10cc6398e3f14b228bc18a8765128a2e7c60e894d182a4ce45178315133a276450685bf0ba62bdc544825f01be32dc018853b1f763de41f387e71ce531ce02d8c7326713b461268d3e98e7174c2df8e3f00b6199c3e18ed118e61b8c3b18943172607cc80d879d2a2a29943a88cc49e331e0c77d8f18a3071b2c55551218a2e174ca8c4efb8f063bea7cec6cb14d926ce54585fb12f23e543d2828987123aea05fcf9d06be1f0c89086e30c12297c4f289a914e21e0c1c382c50f4625944b18dcd107221ec3fc895907824eb41a180bf035a0a244d95121a4ba175c3c7510d84f609e41124fff861e2962639cc7314dd3e7602d94d69f071e0c1c38361058a3ffa7a6c51d0e7d38fe02d86a70f8653ec3c74e1180ea53d26bcc7c3108124661618464908347ec3c7483f9bba0c7c9ad8dc507a618940dc88ce8ffb0b5c31a473f8a46149493e44e984aa07021e2c623038107ce51294771465016e02d8abb1082145c2e9879506be343c39e80bb03e62984a298ff3058a29cc92e8f11107d07ce42085d30f2a343c05d91410e7e145c1e286a109d2016c3fe82e929b653d4a5a82e7284617842f28051044a120496a81f30081210602d83c50d422a0c1048aaf0c12) (ReplayFast.packedGroup 6 0x372c3038f8316014dc6873813526e21a74aa25371826a439c33386a90f821e3c2df9370a9bf424429953718c120d9c8e88a651476298c8918a2507ca39d43ac87de9def182477b536994c22a0c5268fb11b85439e09a954b0cce439c5358aab15122abc3c1838726d21a8ca968a7b152a1e841f284ef0a06259464a88ad17de14dc2238f9b022628ba9b4d0e7026a552c55593db2681439e09a94df0d46552c333952d21ce4da458086cb26e14da687394df2a5a04d4351884129fa33941fa8135108253f419286a30cce4da4aa88a6714ca3e2453153698c122a745418fb115220f9420384ef209e30f407c8f5906fa2f842429368aaa3182442094fd2a961b8c3d189651b9a19040f38b55217e06241d0809709fa3c4678894f4a1cf537ca968135064a1a8c873552d826a1a8ca95876d1081439e30481352a962a3453f866726be2a647af8c3d2a5a3d641be85d726d212148735369a6d2237aaa6c49100ea175c88485b6a9bf553409a95532aa2537aaa9c1350642552c354851d1bba54e42298ae303720f5ca9b5551aa9655047ce905d1602199c3d1896517de373432081e716aa03e4365954f95163e6c54b54df826a5534aa586a90cce29bc55c8a8d15624fac3d1896517de3734a6f8d4b03ce0fec5aa954f0a3a16042b9554f81f23e6c54c554d826a4f6e9ed954b8f822102880c0d9220148263da87b11f164822aa4c40703562562aa3cce50a3a16d43af8d170c4615ec969803eaa8b519455c543d812a50f2aa1ca99151a2e8451949198086024448c5541a7d61b7455a553f802a4dbaa9ecb5517c2079c1c093b515e1439e54c935f21cd54ee01f8b54aa730c844f95537a73e266aa9ac3e5150554ce13b827905e554b65f080f92a594f6ea97875d27b62d5485f818926e60e8268ec1c31a3930f61f282ef05da03440e18c3caa6306d40204c49880e3122a95c51d2a5615d2a97c3210be651ec3af91890c424e7aa96d0df03ce0bfaa95c5731a2e2b8aa94ca9d0dda2a5a8f2d1e514c1544e53e86ed150553ee54586ed152132963d88ca50f69485e5958fec994b486c7bf4ae38b6a485c2de4905858a3c843f0875a84af07d4a1f92730f2104d612b849f19f6095c652849f0d4e016c482875d0a4614944a094d715c604d2a6bcaf70b4e4c3aa1ccce5287216da482c257194a016c38c87171fda127c35394d704ae329402d849f120a1a9aa6bc5b723de060c485523f969e2222482c5d90e321c5c7f6839f1209329612b849f156e32948154d4381c248da652c25700b632946a1848b251d350ea89923e994b095c02d8ca5151e127c35387b9070229c46a18a5f1f6a28d291fd23f0f7152a67c98a9aa93f2aac9af8ab129ae29729ffcceb14b54c7e159931ea7bf29945278d4d144949d626b84909f8b067c51842958ba64e6a12bc49f0d4e095c02d866727fe149428e85170a4614043ae94a9052a53c47e2909903b24f7a84cc5250a464e34a4f4fc58ec6250c58093912a5a1d8c4a787e112862f944a28c1d173e2aa450889dd1342296c5458a97127a0b1484c830f1f322d840d28383223e3f1214ac5010a2e147429285230f720e04a7d951b052a0c7c3ae81d903ea49d2a7dd39123c61d8c4a18b0115ce4262a54c5bf15ee1764a5481dd06f64cd2a54d4a91c9d4ffe24f825729f653c435386a52a5616dc2da84d71efe1c8c957932927fe199c82d952908a554aea7d849f0d4e1a9412b805b0cce16fc2e98af72a56393ca9094a98ec6251460e8b9f12862c049c894a92a5b1b2c9af8ae714b952a60148a1113ba296c54594a9152d54ae2e986672766114ca7e952981f2549e3b1894d182a4904a8ec6cb2a1b2a3452e8d4d146542661628763129e1f844a18be5128a30745cf8ab1155228444ee89a115162a5ca868503061e33ac1328b61055a3e6484c54fb84ae016ca7d951caa232a5436e8a98a9f7544424f94fb0d4d54861bd9500aa23095c02d95112a3b16dca89938aaa23016ca88951b873a1ee2a88c5d90bae095c02d95111ac6544e1cf87b8aa231764a888487812a006c24381450b795446333849f04ae4e4402d87b907021ec43c68af70ebe18940df81b904fa0aa43b1894f0fc25434a88830f0d962972a88c7b907024c7aa86d52314b54c7ea918f730769095e24f86a7263e2b8c12b53e18f2a53d41be93d7890a237a571c51d063e1cfa12bc66700b6095c38b8719263e2b8c29285230eba04d638c87170f1e1e543d58c87121642ec01f813527c12b8e28b8763128a3074292851d0a461d742df8af70bb2169c363930f131e09d447d808d110e4cd47fd8ae319d54c7e12b931f0b6a1ae43af531fa9f64c7a9dfc4e70bf54c7e57b85d30b7e016c12b87190e2e127c3528667263e4ecc3c8827515d64efa42fc3af07620a040ba885ea77f1d8c4a28c1d173e1ed41cf91df26a6004ca869202a63f095c02d87ab0bb22416482875e95c71d8c4a28b9f002e4f5c95f88e100662b8a482c6b9277e242a12bc05b120a095c3dc50eba63e53d212bd0eb0eba0e741cf8256a9ff182452c42578f2a1b0ca0c8edd04ea095a875c75d0b4e1b02482c05b120a350e42094fd0f722b641ce839f168e42ec5d64d3394d6299453386092471241602d849f0d4a350c4a787e1128a21ec4828943194a199c3d887b907020e741cf94ff1a66)))) (q (q (q (ReplayFast.packedGroup 6 0x27145339359144a293c0cf80df061a331471e85bf0b9a0fec20785b52102329c233804502422074410881b173e30745928b931c121fe44bc87a5051a3e9a826c6e30c121e0ca5d825714aa53641c38965010e2fbc0f3904c84af1e0c12b5557aa8a29baaaacf89150548262438f93241221049edcf7f064242cc9ed94fd0b6a42046538f10a413121c7bf9208aaa32c0446d53858b6e16d49c291b98aea46e42bd4fada3a216da7c9cf931f5a554428e85b70b6a4744190947b05e237740ec955387ae1892aa8cfad1f260c8485985b70b6a1d7c8e883d70c4a06e4178553180ee53d27d6cf932a6214742db85b51cba53840399109028a15d42bd80950b023eb2a98c4871f263dfc9c983230e7e16dc72e94e100e644240a28185060153863ca816506fd42664b28c95235d3e4e7c995310f1a121c09a90990f1a176419090b30ebe0bbc6e280f2a62b16042ba94e10ae54826548954314e53e4e7bf84872726121c57b825f0b7e3dfc09a83230ef63e4c2c0952d27224facaa28b011b0247641628361070e1e8c4b2896312d621c43f08caf26c627b44be89b91462289c33493149f2748249c494bb2a864fac7c98a23239253627c9cb0104af0b141c387a31f26095aaa2c38726c1550e54e89ad13d2287451b8a611f662ae2a98c4871efe04d49fb877706464e4aa96d04f1571415652e8a3314fe39d45244f7f890e04d43e0954b0f1e16fc7bf8c0f234e4152904ca6526b2293c6628a249eff175c57b879104f21ffe3a68ea109f1121e09a87bb0eee0c843dd92090f761ed4691839f167604d43bb92890eea54b43ff8f7f0b0a13442338d110bb2121a12bc25714a954b669187bb0f6a0a9409a87332642552ca6587770612477c979839f26a64afc86d8013240633f403689490a06037c49e83610c220b74573886c8fff1ec465287b51f721c643ff552baa5619ec3398a48aa5729fc33a8a3c9a3f143c68f4fb386c20b14281819f01be0c347da8caf1f660e141c1886d10ea30745f28e0f1116325c1db8ad305623e12a8cd445131e1b1aa5dca9114a628a41c39047a08e4092904d2090f614fde1908776a7ab2a5452c8a45145e29ec281802d862200b29d9cb4b1a3a34da9b8c581251211b23ffc51d0b021ffc0c28189297616f28fdc39f257d3e4e7c989649df7406c77d8962a167149429190b32a62233a8e8c0c502c603ca84cc3210ef6160484c51af8eb22c8e59182eea1330bbc0b680f300364b4c08589bf085a2d541508095074141561b391d114ce29946d18a24937718241f294de826b04d40f985171a1e174c3b6951884af299c5428fb5145507ce0f9825713753a963f0902284af04d43dd878f026a0c8c3dd87b5073e1a7c69182a50bae2bdc7528f7f23f6135c82a85bd0eba095c84c4ea595ee0a9438b937f0f223a946618013134e09ec9ea510d83a24a2a4ddc1f3026a348c3dd91af0d5244343da839f1676013c9048f7f09ae134468885d723f641542de852327ee26ec3b98464a4f329245378a5d2a0e0c2c1629542937707cc09a87bb0f6a46bc691910d0d5248247bf84d71a22175c8fd905516024ecc1c086db0cce4d847ce89bb26e249e452c5371826a07cc69186db0f7644348d786a924121ed41c093611cd63dfc26b8d110bae47ec58093b30cce26ec5228a59145e0c2c1628f9e937739ac82a85bd2166079c28085bf0c8224345cf89bb23b147ee72e91fa93770b1429a88db01be26ea9b0d361151948263da839f054a0e04904871723be4bcc9a9801321b63ed44a4448789fe148c24351afa21a04d40f98d230f761ed4152869d26422cac6aa835f235d47ee00d852524ea16f28d7cb0123be0e7c97993532176480c009894923120b1449d891b0612372a886c13503e6439e3dd91fb1a213e0e3f09434977b042c8c44a1fa35e4e9c371836714ce28ec531840709de0acc5de89270e6d114e5308a83149a39d451b41f3826a114c19186a31f06439c50f952b0eda1e3c2df8af7209e07cc5358c4d989a2a22827ca6115062a4451b83e5205313bc06f819f186107ce3718d8100a207cc78cca631c4b2944a398fb5144d07ce371872b07ca1e4488681e70ff224345928b9f12ce14eca6c80df03e536065328a53145240a43d14a1f826a114c35183231f06439c50f8a6b15122abc626ca5928b63ed45174a1f8cce182450f8a9d15063ec4548840707ca13bc712904f115203e45a78c4d1a89287e30486e325364dc478c86d70daa0f942778a1f14ce265450289d10f061e8c4b28963120636029b8ca551f12294278cca631e3229da94dca75150a06aca5144539f061cac87381350cce1aa421991e10a3a114c2c0810b15c615cc1e784d300863774311954ca3c3409c8d7c36714d5409e30493c523a20d9c9d3898913f2299c9ac89c51476448c37182b31c7a103420790271ae60acc18591e10b9a172c8d751e185660c2c304947921de0f9c8d7d1e125161b5c8d751e185920b1c8f05027861616fc57b94791b4643bc12f83e70fde1fa440a804b0432213c4268b9f17262f94582897902023e6a7c1d0e7026a3e0c351869f151a2974555860914de2ae43c182c514fe04d494d952b14661db406f878f0b7e34dc81388d0a5372a647af929a9f07439c09a937114d62aac5448aaf148a2964162869d14f651fc1b0830b10e2) (ReplayFast.packedGroup 6 0x436c510954718ae09fc33a82b30f0e1b745738905124e21b41c287371bea3aeaaa3d0db1f1628c2a82c2d1177249e2a5dc2d1151a541454887832975550600a8948aa0b1eec1b08a29033e5394a1a940b112153b636e8a8aa9cb0c8ca1485850ef153661b08a3f286a309c4b054298d46469266cccd928522892a4dcbb9162150a65328a670f82533a66cccd92851519e1b3940f8f82469a66cc331281e17a42f387bf058a0d84a6c94670b0a33643bc869f06123f7ca42949b10da2f9422c54d9a57e28ac97d83811f3d519e16287bf0d3a1ddc1848fdf0866519ca4d54cf9772368aa4dc5030e565214436887517ca2eac707855d1be6103c3c78cc79dca331aa42c361058a32bc4b08a20a8cf1efc8d354298f820b448d38366a81f1f04514819f234e28fc4b0887528171e3c6b2ce0f1ac94fee286840d125d4fce67289410a4a50e29f3c38520054f6e07085cd0a694f3677286d70fda3e149d4c0e10a690cc62438a7105a20cc289bc505226d2af60128abca6ff145c9d452438032490a469c78111a542ce28e90b2977b00645de52bd8ba64dfa7c3c5e51f0d3bc604f92bc978f0e74778468f8d1e2f1a75ec18d1d794f06336949aa52f188494b5169859245a28f4c72b23d14dce388861b001e310c3d885ed26e633ba05fc6d7017d2bbe1868aeea26f009489b406f97d201ba6b6cdf31ad92af66f98abc92471e0449140c19f760302799c7851e654c7ea67931ea7534fcc2a84b8b86322e2a79ac5031e693e7e1868f9e923300f448c5243a486052a62fc40f18bd4e162e994e4a653024c994537fa81e3f2a982c18528514af601193049de31c7477850efa1764af275ec0931d793c762f58f1c98af1734877467b8cf6315a0f6c61503d94dc633794ec9cf301dc73c53198a9e5212567c18d159d4a5e3ae93c0a46f148ca3349d3883a274a90cc611263113ae33f84eaa41f17042fd52098bc648628b2c30f22c945a628491689b5708146d552078e324ea28f4c6372a8135d62918d74a2b74dfc67250dd831a4f9a6b4c61f1ad1413e28a91e8838f0c4c0e34eab840a3aaa7e5c5d32a09126e3ae920e8913025c2444477893611da3d7c7af1f9515be2b790dca09b1fb466e8ad303da2bb27c9ccdd28162bb27bfc385032e456a7bacac3128a3074675830f129e1f847cc894b164a0b143388361164e038406c89d1140a265439f886f8ce2447c0e586d51f4a3374372886f15d9389604f80a1076d0cc619884871352279450c8a8f1536297c55b8fb3146934b605581f5073a4aca5b8c1970bfd07b637381ed0c8111ee55b8361058a2a3c54d8503155a28644f289a9157e11ec06c82dd10e621b443a8c1d164a2f945d5888b16c23e6436b873f1f4d11ee1b0850308f621cc4368875183a2c945f28bab11162d847728f990dae33743fb873f8dce45e4320447b86c20b1428182dd0fd6074c0e592370daa0d8466e87ed116a2bb4206847b111a3e6439f89130c8a18fc8bc88658dca2b4a39fc8990ab911ee2068bef10662d8423d42eb81b2140c772911f039648dc0328cdd117a0baa198c4870e560cc49908865131227e45358a7114ca299c9ac8a4f14e631ec1878945128625345cf8c1d17262f94707855d1f2a287c39f8753058e0b243d0838b1c711cfe4fc89890d5e1cfa50fc3890df21e92432c48706624c84395858d0a5e219450f8a5914c2240480d4a1f8d5e0b141878767128a250c5cf8c1d17262dc47c8901b143a3ec439f486594a62a4483b8c7a8a5f26a44f28aad151e2a6c52f8abb0a060b141b08783070e406c4b2896312d22fbc41c887b1c1e3e6c3098615275a3e5405b8fd91e090cc6243833114d629c45368a4f18f6250c5c98d0114e61ef459587b123521c3c9034331943e1cac2c68d2d0a5e29644c289c114b629543c386110a063604530836723ca0e1c10487a31c5e25944b1896b05960b345f78c07122e1f847cd855d1b72103c20687c90016204c43288bd020233fc0408197046e0cc415a83b29b032cac8ef91a88a5f34b41628361061e1d9c4a28c1d19d60b7478f8767128a30745b88b9f058a360454a8a0513a22a5c3c3861111b614b4297911f03961b446954d818ece251460e8b71173e0b1439585031b021e1c508873e9b032c0491c4d2d890e2ab454d8a5f1566140c16287870c22236c4b18d2d27f62aea696c48716bf1ef494b91a8943f121c5478a5318f6250c5c98a1f15220e1c9e64a1f86c228a44d1838123511cfe7728f74890f04d47bf8f930e7e121c50f8b5e989b30dc3d14b5f90821474a9794fd2a8d287e28e85810aea1dec57180672102329c2364487826a3dfc39f851d143e121caab8b5f14ca28945278a6309de067c06f83e5186216fc9c24b5f890e31347bf81350e7e287c24395570dc6360471283870dc613bc3c1879f16be25a45118e0f19e12d7e37186090daa1b5c1f286690f061e7c5af896512c6240c4568b4b214e3c1c696502794a240945134487890e04d47bf8f930e7e287c55c904f0b7e551a50fc51d0b0215d43bd8ae32102329c9b8473f9efe121c904873f026a409caab85850ef60c8c6458a1e8e7f1cfc813cf931082121c9ed473fa412121c7bf81352aae1cfc535899d13b228345448a95104329647d98a2e8e7f555c21986090cd21b8c81383230e7e41344c489f914ca)) (q (ReplayFast.packedGroup 6 0x21c4772806f01be28ca7b8caeb200e227c62b8aab0c1228544d28ab90a06082482b888d11ea25946808ab122a23d7c86b8a7f0aba0f947b888d511b230645cf88af16962f8c221826d22bd4546575900715562ae450f89e1134a1d84054843322a21e9437b8a33033e3aa4807836b1ad945461c083231d263a1418082ff15ee1214a2b810f03f2533282bc209142a27844d2850317de32e47828a32913f2bac803876101522a145448991140227345488a8d0cd21b8c94d843320ae28fc9cb830b05661b5c44e888d1256259439b8979143e3aec0ce92fe913b1b8c36b86d505660c2c334860912061f2c6e686350506256499f907307760fa444e889f0fee2bb4032838b05920db49455057951a1b8c35186cb1516415c4b2881f1b9a1fe40f3832305fe0c0c1c980f914524acc18690d9833e011408f50578f4a0e041918e931d0a07cc18080ab15ee1214855803ea00f1d840548f0b8f7653226e2cdc5205d3c1664a881f10e22bba74eca470616334a743c03b006e00e486f4d459a8a050c8ae4e29891a471a6a2c71904a6481c310848d0d912bc630485030cd238f420788f512ca435450f89790a792bae3b080a9099b1f04a64446d8602415c183433186020c1c191820684671e7436d8eb083e7188446540b79a860b6a054c33114e22ab4054860915362aec5568a8f0a061e0c1c3901b12c625945f7855d1f3625a47078f9512d61f8464a858d081a21ec547850313ca28644d48ee511b60b341658aed0f9a33744158363016e0d1c13082330766065c71c40a986622ab430480a883630b943ca40a9866202a40d88a5f14e21e1c5598ed3151e3d9c55b8aad15363e245408af1066206c452f8f67157e2adc2668587009e11b42df8ce503e5133618f8d4487ef168ca218af683e707cc1fb446d809e0cc42c381f30362297c5568a9b151e38745408aeb19ca0fde7b28431012a134c26688df08da01d41fb4aeb9082013c2ec878d15d60bcc99a91d10a4a40bc2de848b128d2bae0e188e528f22bac1ed8f6521b211b26a2c84129fa3a72054c3310362297c5478f67156e2ab454d8f89150233ec42080a915e31eb42f385e9170a4abc3538587009e251c817875f13ae48da4a3c62110623d92054c1b106622ab45388a5f151e3d9c54d89a913ca2adc67d8f891502140c0f98af1063e28d42c3804f1496067c1598947059a0b2c6a285bf19ca3d941fd84310aba136c46e9151015135162818d450bfe363447a83db17de38a42344947907624bc70783fb128d2bc64208a8f15e23a1c2df93e127e642cc2f94e9d99ca3a74782936b0b6e16e4292848b12824d4ca044f05a7e60e7c0554e9d85e20bbc0ec837d1eb24fcc9eb4e8794e20b2c166884113ca26a45478d45235e3d643c68485216616d26a2c503118e2e7c5f288f31f3615745b885ff081a067c7854af18a0620ec49788991c1e0fec7cd80f906060c04150839f0f56330c74e84cb09c24a3c74385fa8a5f3e54a9285fe8663121c0d8852f0c12121c0d883310a5f2a2454a8a6b14b214bc4f58aaf18d23c12297d0e714b10cc624381b10662299c5278a652a9629bc29789eb14e631a485f8be103ce03e47cd88d9164a1fe2297c4870bce17a4901839d217e0a8c23dc7bb0f650cc624381b108f614bc57889eb18d2351452a8a9d06622a626a2c48715e227ac6348d4506ce42fc5f082070032275a6a2c52f15e2121c4f58c69200e0c8c05592fb217e2f840f3818b21764e3407c85030ac223645f78b2512ca406c9a48a830ce635129a4c18b13d642ec26a8e8329fa2ea42dd52fb93d631a41918a61070e54544b28bef1f3603e418281e7010d401e52e8ab91e0b2f843c183870f423bee07c919c95e314bc2438af10f763c12578c7bb1082140c2f385e90f7626144fa8a5d1ff63e2c7ee8a5b200e3bec51c8a230cea0acc71e840f081a1e441af895b111a2fbc6e68f9b15e203f407d8e2c9e0b210452a4e83864a3a0a77dd429064633663d6907f28dd14be297954b28cd14be24385e90bce14bc8f090bb19862d52297cffb23be336223dc4870362294c873954b13d631a45468a9106630e1c04381e7217d06c60d88aad0c1206c45478a9b14e20cc42c682d10a5e3bec55b8c57170a09fc782878708f60c241858a4b073a41fa782ca7106c20b1454d8503155a279450c89a905a252a441d892f10fa2eac44c840f1f364f34569838502f64eb277dcb850e1e1ef4a5c43c3a6924bea12bccaf146d06c6198858d04ae1d3c3aa87570c122764544899d152a29ac1b08efb155e516c80d8c5712ca258c5f7887b1f3615741a2834307863f6405b81b11e093bee2f385e90f7633f47c58b0084af0cc412b8a951512140c53594bb1df62abaa5dc5e90bce33f48f08aab0f7633f43658f8b155147861ce8cd8933f39744cf4f4d8026005caa04cd98f7e1c3c3d942578662336412b8a6514ce29bc9ac82d1144a33142df94bb14e61b8c7a68a3b0cea39048f04f4d93d60c8c7a6950524060e8426a85bb17520c02a82c18d03160c02a5dca6526b2289466289058b7e344212bccd92976241416895432a8a1b8c12b54e58026005c00a893a920b0cc42f485e719b252ec16287bb0f220d7c4828a2b033e0c346578c1d29ca222ca1949058f760b14a729505120a0c345dc8ba0920b140c16289b912fa) (ReplayFast.packedGroup 6 0x3a761c98b010ef60bfc33381e70536467c1aa835f1d3a4d148c14e9da7d62aa452d8fc50c8248fc74e42fb85423e1c1c985e10a3a1d7c3548b4d0eea1dec2bb92ff05f61e541bb81a1054e06fc8b65349956229f45188089148d37ee6fd916ea46f14743af935b07a632f40de81bf246e107493294c706aa09e40d052378a3a15d435492370eea1dec3c682f906a920fe150851d0ebe394c191877b0cce1a8c83f8f8726b60fec1e98cbd01560e0441f8a8915224d24545483f907e4b627c3c5e10bca00547c3507f872641fa41fc51d26b648dc41f83fb07a616fc65e80ab07024d1c9bb9349a76a352a9a3ca5b14fa3f145188f3707ca037c61852ff95ee16943c692fb848a0d6a94dc79509724972928c603186e3402609cc131a99492e13d81e4a46f14742b98d170b693d4e14c822c9ca70a846ee94c90a3a48a40a18f5317ba0d6c9a38e52a453188c3108cbd008200fc3b88302a40f16048aec6a30ee925b61f284ef186217345d38c9510e225b405f4f538f1a497424290aa962700fc020830286b30d649f24add949a3d4c51b42a18ec202a41508b1315ba457454b82a12a9649428aec2a10ec202a4903915d0c423b42903d54b0c4648a256ec2a12a962b728d7cfc519a545b612c8351270216ecaa9875e96270dd48b14add95ba1d8405482a106ea215c00c85d915ee076c99a4add95ba45b43b080a9054246bc99888570b7e1d74190918928f603e4589516d8ec202a48b682a0a35f0a848d783210ebe46242919536a35f1d84054916d86ea46bc9a14add8542552c56e50e7872a041c5f04add8542439c3b080a905422b7431086231da1454647281df04f634fa768c37522da3b448a84add8ec202a490394c50ec202a4150920703b2076c56e522984aa00641ba919f24960d6c09d933527ba2b72903d15d054146be0ee916d95ee215a8aed02f03e64546020953a86b316ac1ac51258ce645b288ed38d0ebd43562df9124a0bb330c85d85a0a00f0dac75d5001915e40043fd4f89a1a209627b8c8f5111a16fc2fc8cd78f2a0d7c6684c3589de380c39b4be3881a5342578c40718692bae6978a2292fb17a444fc39b0f690a261c5828885432bac80382a113ea27044c28a5914aa294ca7f8a5d14c219a42818fcf1c7a227c47a8f9515e1227e2818669130a27d45f78dcd1f361fe407c81e71afa28e4511937120e60264a6947db8cd218242818e3d081a103c64a8bef1b9a1b5c36a93cd27b63e6c9b890730fde2b4c07f87cc8543227c57590070542265450289d1152a2a7454c86090cd21b8c3ed84ef0daa1b5c5d3890319ae25f25d3c965125623d45d3860292fb0f9427786690c12240c64a8871115a2d2c88384470396100469585bf0b9a3e143ca8cdd0fce0d7c576922b00911f6e57582a115322a548038a9d0dc6227c3b080a90fb6259484681f312fa0e043d2497d9d263a1457b8485223a42ac4a847db95322a5454e86e30cd22744502899512061f2c4388dcd0dae1f6c520830b03a20acc36a90731fea08641f094e70fda33743f38aed00960b246e947db8412274450289951e0a28aa150c89f200e3dc43ed899d13b22abc62b82a1148a0c2c340897d17c63a1e1f281d1120632548878f631f5125f65228aaf18ae28344ec899d12fa2f8e47a90d517c61bac37486d70e5a381c60bc1970c052f8e4b2892b0d020acc4bc87a50e6e0e2436b8eba92fb1a0415981d10616140c4818c950f9621c45f786d500de08642ae80d901be012c3f287e7221648a41dd863485432abc62b89d9133a082415084ef0cfe25f447a892b12ca43543018197174e1bac37486d71c0d2e9e3d283a90e6d25f61f28503120632544568bef17c614dc223906101b201243f2910b15da072c5a542a1955e1d84054897d12ca36245548a2f0542368a4bec209141a27644ce8f05145d1f6e7b886690c12227c28190070ec202a4743897d174e305c3718c571f121f6c65fc8f51be62bc260bd555086632fa5d3cbe9174e305a3edc66912061f2c60b87db13e20c2c84147db8cd218242818e870fb63c1451047db86160acc3ed4cbf865216344d68a1d149a0c2c15987db20ba1abc18582b30fb623d430485030cd23a1c62b8cbf0dce1b9436a86d70e5a1fb4a258602997f315c18582b30fb624ac0e886090a0619a474386d50e6e38f436b84e7081a1fb466e87e7112e32fc42788d5121a0a0c10c8f9b15a603f40254cbf91b6430c65f47db83a2182428186691d0e32543e588710daa01bc9e6821901be1f6a4bec609113e140c7b886691d0e401c4be915111ea55543718c571f1237cc4c68af0a2a322b45f78dcd20ae2a0c7cd87f901f2454282bc407220d25f6304889f0a063dc43348e87200e1d84054905711ea41748ae86e318ae37cc5788c6d212a25f28afcb9f2799457651b850327a20a862df909501f20c8c6be81f306020a840fa8041072a533284ad0951a9941764b2892b0c12140c3348e8723d2421482e8d8918ae268457850578866082430485030cd23a1c4818bef182e415c7cd86e301f219a46e68d9d22a3079c6be5057943a3c1451b4f71913e401c575876101523dc4524830b18ae28544d28ab91556415c44688f512ca340455891510e96247c25284ab0bf545461c08e931d0a07cc57b8485223a42ac00f5057861628544f08503192a))) (q (q (ReplayFast.packedGroup 6 0xd7446582a50d2e10ac6c84f899f120d72969c29b053e197a88ec1e5054249243af82032719391e52e8a8d26be382e5198a49005a29fa24dc49b1519321653f86df14f926de64289b683cb13340f24d3f8286382c58d45b388122bb20f2c5b3223a1d74150861f0c3a02440a185bd09a6135c8408b1b09fe12c42df861b0c0e07941c08af724ba097c69f827325a64d4434c86970c9a484c4d9d52d1c8e4cc44d98fcd01be3c2e9958a3293673c2c4d993470a660f949b4c6cb14fd4d461c0866305fa0bdc0fe80cf05da488c99880d119164da4723d3311c8e3c2e9af85032119391e64593310a6a231c4668b9316323c2c4d98fcd16960f940e88f6f26a126ce5cf88f3118e2e4c72389a113ba26cc558511d83ca4474150875f0b66512ca22834f0b521e52a22d4450b71512e26b84d31ad151162eb8af724ba0926124835aa23b44742d94e0ba8ba382a59dc5230a4a4dea465d3b5168e2cec32f45b3854216cc0f282a124ca232aa16c2a50e49232e81788cb0ebe148c01f804129921dbc18148cb91964dea0f2c4cd03c94dee02080430cc14aa62da85b702824ed41e780429e1729fc6c48a7c921f005c00a8c8883cb0a840f28f0b0a3a175c92e937b085215ec487841f25514dee2eb851d1bba186c705841e9e17147458d875f083f187430f8c8883cb0a840f2841f0c3a187c04881431636434457b441fa5520794150937b083e2c6c9d88f0aa6f74aa40f2937b2763025c04a8523296216d29bdc1e507ea4dec95284d325354dee0f28b1b05423c2e0488d691cb2135ca4841e5854207942d9c61b0b66175c70593f28b670a8458d93f283cb4aa40f2449b8dbe2a2a0f2d42d05422c6c6a985b30d2e1d7c29193b104021c94122849b06aa0ddc8cf81e48403197c10081bb26f648c22d9c2a11aa62c6c27e875f0a4610ac1fa93b124161c9478585b32535482e332920b03764dea1acc5d724ba2bdc1268358a85b502415054158ef611541164d539d0a12143ca8d530b7150261918e5aa7e7187c9f0c61d29314ed63308f430cb92cf634c842b167a4ed29eec4d709a619729ebc65f09b61982954d2a915ed4ed621580410cc138a683f8e28a757544c53d4e29a17638a283fc32320fd4e9e8e8835aa6b70dd43c952ff890212e2954d4a10ebd48fe4d3822ea46f0af4138827906a93c2e1ae82459636093c12294bf011d38a61918d7d168e0c02243c093012a38a2150c2a105f6178c7858486a45353947a68fef21b639d47fd51b9a9f62a22743c9a113ba28445794c89808600fc2bd4721891a51122d1c2b903f208b217dc2fb2a96168c8dc82fb05421f04a078c0f274e32249c4939d06ce25945328a4f144a298c51d83171d0d168e15091b9090e17942f082fb0f821e3c57b85a30e420e849f74c5598aa0d6a14cc74d0e860a6415e51b9899a0bea729c7590059114e235846909660b0a17dc2fb054214742298e5327260c844f98ddd177a51ec0dc92a8a3470e2c75d50a1a1422d528abca6322de28ea729c2a11ca63a762c0896c9ca7114c15082fb090e17942f08e9d0ad6394c5d690a1968e2f827c3ccc325653a7619182fb08a64e2415084870bca14747c3877b0ef207e458092d90cce4fac9bb93a312ca373431f83fb0aee042c72994fd27561d7c0ec8625285a0f5c2dd4e53a5b24e249d189691c1e555c6bac6cb0b55114e15082fb0a3a114c2c0896d2a5e4e9c8ab82a10a3a114c2c0896d05f6121ca978e530ede02ec3c78d750bb22bdc2d180f7261e468c65e4e5385f60a84229858112da1474a9795571ca6294ca6c8a649ca70a8422985810eea0bec4b6851d2a5e555c8ab8309009e394c371866906ce28940cf8e9d00363d941fd90a1122637347078ba71ee217fa74ec51d1d39455e150851d08a616044b68bbd0ef23a769148ddc92db0c8c731445385f60a8428e896d2a5e3a745398a9114c20b142294e9daaae0d9c5318a3b011228924b6c2a105f6121c2f285e1064625b42b5950f060525b619182a105f6121c28e8f870ef607e44b685f3175a07cc0858b1292db25b45398a91157228dc5418a61058a0d840cf84ef195e180c656ce0f10e925b6aab896d151229943c18cac92db199c729896d1959394ea2d8a2f14b23ed45354cad8cce147437186090f3a25946e680bb0c7e0fec4ae942692db1e0c4c489c513f229ac5318a4f144a1b8c186819f01be25b241fd52b155629143468a7a8adb05b407b43738b7a455c2db42fb9ca60a8428e8ddf05f6160496c93770e3e1d7c2b68c8b26620dcc2f0856b26924d140f3830724ca0e4ca0a862486e7322c150851d0ebe4fac9bb8ddf160220fc07c857b23720fec5a683d30b7a16d431f8091027616fc2eb8b25037206f41b98967060e4d1c1c08c5c907f4fac41f86cb14fe28cc524819f062e011c08f881d18322d2c0e181d12a72297241fcab114fa28c45238f3707ca517c8b745ab9f8a3cdc301456d8a3a1d7c191907f0ada16ac2f085e50ad6330c6be456d8b0215b45a683d31afa07d404845ab864641fc28e875f0b0201442bd810d217620fc23e83d724ba02440fa81bf25660d6c3b685ab0f1d20fe2da84df0bae13ea17dce530e3e0a8428e875f107e48dc7c38393195a15c496c82a11f0e013c28e875f05f63a748b6876f299132b665681bd060d45b623483cd1ec9) (ReplayFast.packedGroup 6 0x3a8e72f8ea3238a4c4c2f18ba9299a0e741809329064d471600d85e70a2e4504a11918b0921465633e8a5ca317321c3ca4ea39cbe17a4751938726253a8e8a08ea3227705ac3ca50ef8d4e013c23350dd80ea0fc47514e5f8bd2179c72f906fa97e004c834c01525cd3cee30e861f011d3a8e07891409cbf0e6412788570f2a49741bb837907e252f472f9143003221449cf92fc9cbf006c1f694bd270a2cba4b9c97314c537be0c287b8827f04fc2de4d3f8a2e41a24b9d3c114cd093e6f78973049e145c2e98d3f0be650e26f7c24f12e617562ea8adb8ba62b6a69fc5170ba60a5467293fc9a2f184c9fd4b1f8eb20d124b9c5d30f1e093c4db85e3299a2c7c2c48972963f174c2c4948c936f1ea43d685d30a2e1d7c6fb86c5238a16ea327c6710cee29fa2e8c3970f69107e2708d0a853b050482e424f8ba6107c14e8517049e16d468b85b70ba215ec0c190bb09ae2c3483882948ba3533428b824f2a1d107e04b8517049e16d457480930b6e450c9cd8163018a0e64122919f01e1093ea3a85d3049e17a414e864f27164c4a127c5d3299a0a7420f88530ba2193c1e68625049e0d540de8c0d00ee4c4c2f185e90bce3cec3d494c728620682327d4cd0bc6145ca5a45d18bd2179ca5f80150c49107e2f485e70bc643741cc9379170a33f495f8013292a539214ec29d083e17442f185d32612186c28b8ad90b6e462c0c280bb11951746388861b0bc6482c7518b1f21dd109609f8372883f174c14e85e30a2e10942da9071273644ec20f8ddc884b0a7421285e30a2e174438d8d3f083e174c2db92a9028208022e8c5e32416145c58f92310ba6551a212c5d3053a178c28b85b50b6e41c421285d10c9e516483745d18bc64c9a212c5170bc6174214ecdef084a145c14e930922b64ff44db4ccb873e2d1a4dbd3090ba6462a14ecdef0e22186c2f38649136e0a748e39478853b1c4430d829d091a10ac72f8d38853b186c9f08ccb053a003a4dbc5e70bd236446f7861b0e221924a6691950856006c4db5195a32a4ed26f7c5d3299a37bc28b950f8b6a41c4a5a537f8c3a187c0465327a3161ee28a8c42b22a1471e30e917e9bdf174c6f751ad8e3a07ec32f950f0cc537be6f791ad0bd2179c8e39230a35b179c8d6861d085637bc38e9150a35b37bc2f485e7084a145ca3c93b527e60f1c8d64def8ba637ba8e3c7a91a1d37be21294cd0b124dfa212c4250c361c446a286491d464c241cd8cee8c93179c2f48cee8ba316dc3af8649264e1ee2212c4250176550a212c5172a86174490593fd20e210948e345d1aa86179c2f48ee104024cdc9da861d0ba242ac0478def2461551e2da8b1b2a8d0aee15d8746884b18742125547a7ba187ca5955458d061a1451e55439f9653342c455418b061a5ca9dc7bb0ee954e64b08a40aa5b553457154798bce17a4a3c45d18ba2303405d93b4aa5707ec3315525833a0ec222fc45f06e209cc1ad5513879e273aa87c61d0855541630e875ea9cf0e74a0154d9873a49b2a68c1fd256553363dd8d0ea99707441b082c5251553161858a2099b3179c2f48cd8a97f179c2f480169a3f347c66e54bb8026005c01e4f878b7a39748894f539f0e3d0c7a954b9848e0adc15354b78b062ffaa58cdff0c05528683886c4a93351fc535515d8b064572a48c5e718812bc633a8af0a68f1a449a351038e2a440aa3cc42b276951be0fe83231eaa396aa16ca6314de1a3451d53f3a7ba0f3c9da52aba556266a9f0c7150d914d560218041011e4dec331861b0e4913360f284cd0f7625f2266c1e50542133434887bf26aa532c9a3c707246113360f282a1099a178c2f393470d2e36449f993e09b23007400a842b0e3a36429f0c1e5099a0a842f393e12859519e51f8a75011228a2a16c0171986007ca0ac0431a7226aa9a3c1e5099a179c1508201268e4fce00993e187321eec9365351864a5052100c61f002a4de438e8200a68f079426685e705421eec9a3839924d94d1e00b801f26f645b63658d04a2ab1c74047841b139d13360f282a124164d1c266916d22aa00528b6c2a103ca45b43248d22a2db4d1c15081e5241645b400b8cef003e1c444d553478542079490591550025482e1cc91f0899b133400a916d854207948aac71b1a45277ea1a8a8c899b079415093e10999195625a82c2899b4dec21288cb23e2005a212c71b084a19720f2c2a103ca277c30f861b099a05040c690fa899b133432a5151840a198a4d9c4210b02013c8b646558542277c0f286550c9a4fcc4d985e1296e47da4d9c2a113be19549f981e513d653344ef82a10c361a5c9f981430c3e07944f58f89070216fc34c864d2426181c57b825f1365195615089df0c3e18743ae81e522a2195426c8043246217dc0a185710ad23154067877b05ce05ac07b51518542277c30d861f0c3a1d7430381e522aa025c2f084cf09ba02443318143299a3e242df84ff03fa0bdc8a887770f1a2bdc12f9350a2ab45545a3942d0cc545568aa92310cc6023c14d8850a2ab501414f8851011d43ee0498f88993b327400a49df83ca0a8487d8691223a277c64e91550029447626c84dd0cb943ee0f282a1223a40bc4ef801d267a37742d7934701260634a4b8725040243ec90549dfa05e07943af85230a3a277aa2fcab90cfe2a0aa2eca9926be15729a3c015049e)) (q (ReplayFast.packedGroup 6 0x35b451940ffa3b20ca43b1894d1c1e37cc4a18be5128a2e7c3cc86cb151626844ee8a97155240c4281904b1f361b5c2078ee5081a3374743889701fe430c576420199f6080402085e30a5a465433e935f156229bc63d860b165f2b9c4a1452d8ec6250c296935f1562297453785b38c162b9a296c763129a383c6f9894317ca39ac2968a550b5f3e6c07c94e68a5b1d8c4a787e112862f944a28c1d173e09fc36589a113ba2a5c53693ff0a0640c4825830f06c20b140e581d31dca33743f68f99164e2b4c06c85b2840333ec1cc871d03f601042f185e90bce14b4333919504024554428829b0cc60fec33e945d1b3631ea296c0410e3a07ec21985e304fe1d8c4a28943129a2e7c60e8be51c1e37cc2968a8d13c226949af8a9915622974a2e8ee527b60c3c36983fb285e16bc2d88a488b5f07440378531266514b602085e30ec625347078df312862f944a58bdf128a30745cf871d03f614b473585cb0d96277454b8a5b0a0615741fd85af148e16c634d952a8b5f0c3c0e882b300de084c29881e7277a21fa296c0410bc61d8c4a18be507321c7459781fb0bd2179c2d7820122aa2144855823125a60a6c23786070cc60fec29686cb20962a5a296c94d1c1e250c5f28945122e2a1454585fb0aba1d4429645af83f60e642d7869b0ebe19348be452d8e5a1ada0fdc0410bc616c40fd80a9166653ac3b1894b12862c945f2949f1baa402ca00830f06c20b146748d63164e3bbc6ed852d24d628ba6b1ca7b0c2252aa0fdc0410bc6179c0fd85bf19f6358c33391ad1915358e3b18e4f128625345f28e0f0bf63cdc3658a7f1792517215bd49d151907ee15b936d03f50ade2f185e70bd236449c0871d0ebe18748a841fb8bce178c2f48d9127021c742d886ad03f61d7c79d861d0f2a321c24885bb02720dfc15b944e8b630e642d887a9165e1e3a2d8c3990b5e2cbc6b18ddf0b612cce3278a7b0d122aaa2d8c399165e16bc2d8875e965f2bdc2d28b2e8b5f16bc59993808b630e6474080410f2a4974726929b25fe16c4599808e9c9b0f341fa4d87a0164ddc67486cb08b229fa6b1cd630732179c2f18d8700362144215829b0cc5361e2f385e30bd236446b18e81011e3cec4e793f3266e4a6a6b1c3990cce3a0402080bb24c212e42d8835d0536358a674ca85151a29d46748a889ac733ec3b1894d182a383c18380f92a3a16aa68fc66b045208bc0f383090c822e3c713442580361092681d14f0ec9336627a8742884b10946b149418afa3c8a49cc1fd2465116e95485bc854f1c3ca8d4041a8ea010214ec39d03fe0a9a14ac39d2819093e4a2934e80d727d484189f080830104127845b05390106035804100320a5428b85d328723a9c49ac7192a3505163428a4880d753342f18295053a01042f385e9002605141278abf0ba635141f883db0a2e40bc03589a913ca286455b8a5f14e22a6c51a830d06c2067c49a8a4b1eb6393249ac39d0e32327ca1881f901f216eca5c86bf00f20a9c0a682a9076e22344488bef221e383c36b85610396403c68f406b808240bc30385e70bd2004c1ce94cd052a0a740a2824f157e174c6a2827f07b61abc2198763128a252c4a78c19183a2c943f089351d8e0c9c8be830103ce03e43ca835f2932506c32089410c6a24e403581d119ea288249cc763129a3054763811d1c1e37cc4a2887b183218d403581d1058a288449c8a48928329bc3978448926b093c14e94cd052a01042f385e900261c640a28abf0bc6174c3b1894f0fc240bc3038f8b073a351405683f107b6145c294943119b207e42dd830929721afc03c82a70f2a0534154835f08921d8c4a68c151c1e37cc4a787e1128a307460c8635126a01ae4a787e1129a383c52e806b144524d6136811d058a0b746818934927309b436a86e519ba1fbc42c87f70fd2098c026811f1fee05d41a049359466039436a8f088893340c51241458a2e2c2a020c24f053a0fb414a85172032145c02085d30b6e0a7412783f1270601e456d8144808353342f1824f052a0a741f685170892275c2f988fb0082250449a8939060e0d841c089a2853b174c14e49b7812a122c889429d936e0a5428b8ad919ca16dc6c3930b29b6397414e939b203317cc0464e5d812635140a24d87936e34fa64fc39d25e926de2f485e70bc60a5412794cd0a2e174c8a184492846121458594f51b0e4204877875f0d721e543c7816b20320dfc3d69441002511264db94c8852b093c14a844908b70fc42e994f4852b11248378c9f0a2e174c2db82951bde145c2e994db052a4dfc3af4449a99a33ec8e3906f193e145c2e985b70b6a2ba4a70809500e6051472e91c70a2e327c2e985b52302093c837931920b2116c22485b70246198ca10838103fa3b1c3b39391128a253c43d87e120861e1c558931f148d410e8f18795058a410a8e3c5d3238d4aa626983cf06e5471e64f8d3e9bdf53c46f7516b87322122122c24522d541be83785d310ad43761cd814121a141be2e98c9f049e2c6c86e92609d4729745198cc1062a067c4a68c151cd2046a72fd0190f29327e2e985e90bce41bc1278ea3193e536c1f894f4993f397c2f4824f257a471c1f6931308b611240478c9f2715471e28b8d0f0f5a397c2f189d72282508c183875f03fe0f5c0204d87879e361a8e2c4a7094217ea1ecc41b07b1) (q (ReplayFast.packedGroup 6 0x9145c28a9b0a3a01045478093012e546c1ce87190e3a3d0c09a91f722261edc8408ae9079e1f1c2b980f9146a162c233804f255e297c1628361182632ba153c20101fe091455b8d452055080607f893501fe0a9c10047b7812e54b414a808e8bcf329c840858708c5178e8838a50893f29948838a62848b391424f42018402024c04b80ff048a14742f1951b073a3d0c8fb911321022ba43db8ab1243a2aac308894d182a252c5928aab2a361b6c1ce851d00822afc31f83fb0f8e15cc07c85e72a191ede04b809301fe0804122851d073a546c7a191f722262ba484085e3243a252c4a686cb164a305455486711552546c36d839d0a3a0104580863f07f61f1c2b980f92482179e2c592af21dd09165c2932c84030e6407f920b1a8a2e1413f8093012e01044a3849f0402179c58686db1e860a7c122835d13f60c1c428835f06f20ddc18480f92442023c0d28767128a252c4a6894f173e24b45928c150fc21edc6ee8607023a54341938abf28361904842820903de211c7dd93cd23b11ede13f8093012e26544e88a97153250c4a198a41033a065c3db45e7840203fc4a3920b07322e140498097152a29647ff8e6d0ece3d0c4a68c15060e03e49be4201808203fc4a3920b093e0e646a28b8504fe024c04b899114022a145448a8b26ba294c5468ac11cda0c3c91786dd1e860a7c4a2894b129a253c60e8b25182a1f8431f936507f61f1c07c89fb218e28a4193835f24ba067c684820922f6125c10083b6893f1c3c24f85e6970b03fc49a8b84907b20f46994b858bc6156c049809701fe546c6e28f43073a31ba4a3c37504891ede86686cf1d751c863668c348bcf1ef46dd85e68bd342049774245848a45ac57b45e78e1e1ef43db45e381fe49ba1e1c7870c1624ba07fc5e90bce03fc00a94bf0026010c1e18041054214b66618d39127a4d1c87f43c381fe179c2f483c319fa2e1400a94bf0026238444380330bc64afc0208f4d20ba480c390801f1ece3fec1628c5718f60c3c1b08945128625344a78f7f1dde2e7c60e8be51c1e1f8416e8f9b2096036420785fd02020e0c40982650a591c8607f8b850786179c2f48cfd0082179c2f48f4d20ba480c00a94bf0026238401990bb1986178c95f86090e423fec42087ad060d1c86561894317ca412c207894f0fc2252c5928671058a0c3c1b0873f1b0d19267fd8bad1fdd0f0e07f8b85297e17a42f38013002a330c0218d39127a417490187870bc64afc0208f4d0786007c7b387071ff6192418782c50c0e48e21e1d4bf0bd2179c00980151986505207fc0ff07860104150861b0e32179c2f18205201a197c34b8721085521be01b85fc87ef186c34c9102878703fc1e180ff0082178c6b68d631b222afc3118621011e0fdc1ce8d4501521d8c4a68e0f1be6253c3f08c1512862f944a58b25128a3074056827f0bce366c01d8bfb152a26545338a991f2a21bc52a92af14821a9c2c38a2b009e02244a38a7690df0b141878ceb1f3221ba5fdc0ff0082178c6b68d631b222afc3118621011e3514054876312962c944a18be5129a30541ce83f71b36383c6f98bdf128a2e7c05685e71f3603e41808c9f060e0c2435381e71f2a37545fd8587009e251c7408e4d1e213756281803b14de29ac51d840d1dca0acc03882129b371d7430385e30082412c54a864503ce0c1c07c80c9145616ec6a68ca721023c4452a4d9181fe351438c85e90bce50aca1d92c5205e023a5fdc3fb00760e743b1894d1c1e37cc4a787e112862f944a28b9f04fe2fa47cd80f9052a36442078d9b1baa2fec52e9507058a3e6477785fc9bab0c249788ec697f73e5413f8bfb15a617f46d7819f0b963e147018363076d2fee0cb838517f5366e281876312862f940568fe5011e00bc1ed895c9b0f1d8c4a18be51f3625145cf8be9129e1f841b08fb31f32361c5934d918ec625145cf8be900762084555486f8c1221ba6c3cfe50bf9358e07f8d450bc601046b680a904fe179c5428a89158229941ce8d630c0e18844188763128a252c4a1894f183a2c945f287e11b22101c6c38a75255e1a9c2c3804f1ec936462b28e770c89358e020827f0bc62a146a28a65073a36443b189451286253c6b18c1d17ca1f846c34d9187ee1c648754d8794022644529830f06c20b1467582dd1f323f940e58e389ac7250c5f2894b164a2a142ae87550c8a079c6b143c38e321ef41e14d6d81fe186c38c901d01fe186c2f182051ac7505c3af4ce9928a296453582c50f0e5542599c22908a311443a340ffa6ce03fa570ca632246182c63c45af951e29945298f0d147d03fe07f81fb80820a843dd94d881ff33ec2f1932d008207ec55f85e30ec6250c5f280ff0bce16bc998904b07f60e7495786a70b0e013c22945af8ec6250c5f2894b164a361a100c2b115c107ee67d80ff03f619f43428a49073a4b0a0fdc0410bc61d8c4a18be503f62a2c2d78a9683f701042f1876312862f943658a8d0b5e2a6207fccfb0bc608040fd84330082163407f452d9f0a1fb489585fa81ff2afc3b1894301fe14b4a4f8a6e8a5b47643b1894d1c1e37cc4a18be5128a30745cf8b010d962a2c4d089dd152e2aa453693ff20620c3c1b082c505d70bac59340ff8ec62534707894317ca25145cf827f01fe2a344f089a526be2a645588a5d155640c47728b610da6) (ReplayFast.packedGroup 6 0x10c619c80ff264207ec2f38abf0ec625145cf8cef17d21f5c4a68c1512962c9460e8d5318b61b6c09a8821090e10c46c086db264201049e08d9d03ce4bb418382ff011a03e431185871b362b8c84084850d7a329c0e08463038633ac6c88a5095c72b8ca6b94569b3725cc9ef8f65063e013a6c0c1fb27dd121e3b1894b164a140c24383fb18a5208607f81fb0bce33f40f988210eba188c35c943929d22bda410d3211556360424288211b231d7c2d394f4904329ac50688209b0336042de85b929ae4a326c0d3050d8d33be020833901fe4c840fd85e7157e1d8c4a68c1512962c946a98c5b0db604d47a68a89073e367476794a303ce18fc1fd81f3060e0bfc07c83090b0e28a486c8f6498b703fc0fd85e7026a4c8402087b922b635b49a9839f0862004c67e8ac3129622bc62d8f4d297617a482b94e498b74a3c88945e7a6121c4430d839f19dd121e6728c5b12b90d664288fed090e0e6c1ac85e69aa70ce40fd80ff1aa5214638b8d8086b30504a4b8359011a1aec4284d53872e464c7498e8520ba2bdc24281410b710d661ac8d529b03122c59f938d252209343624cd38c1619f48984c6f8a02236a5afc39f25e62cbe0098b129397187c4cd4339867224ee07f8b5f19f50ce60fd80ff1276272c19c8a9923522cac8fd49cb956246a4595839f26a64bcc009893c86730ce449d89cb008203fc0fd8611165e2cac6c08a6f1b2231bc55f8381008233a45958a6f026a26944f08a15097602546e28cd314920c7c11387b109ae42cc8894cd38ec6251436885030f0e184446d82cb059a253c3f0894b164a2e7c18c86d3225201944628cd324323eda669c94317ca334c22c84f0844f0c7ca7e94b303b207d4a2889a7044d31be07f8b2b06722afc6374d9194ba527c6cf4c6f81fe025419c876312962c946e28c6e9b0324ec07f8339165e2cac04a89cb008207ec58683970db6366c52e8c7b129625345928c15157e0e5c020936503ce0c1c07c950c965f272c308804101fe07ec67485031b2236ec7b38d8123520e7c9018b2f18f536ee6b694a49b232c341cb91a90e4533a654691a916560e7c7a649cb81fe01045448aa91556272c2818f671b0233a463d493b92764232676d12d23992dae2e58cdc9277010407f83391b2204d49a081fb127612ec5b586cb1586252c59286710fae02545808dc518de0e049408ac30a0625145cf8ee514222fa44a787e1225236ec7018fc5076931be3dc8ced18dd36ee4a68e0f180e2dc47b88cd296d70104735493b8e561c8c3dc839f26a64bcc00994bb008624f45b5893b0b0e114a6c8c72b067207ec07f8041161a0e5c36d94f11b36364452a8a85152e2a549178671129625345928c1526ca079c18380f91a9a28aa6c8c041067207ec1cb872b01fe2c34a788d9b26821b6c3388ac312962c945f1892d210a1c8c25d84d706521e642c686cb1516296c1878d91158625145cf90310a0627744d0894b164a19c458086d71dca413466e82c9112e48e26cdc375233e2fb409d814318de4cd40dd825984e609626c8c767129e1f844a68e0f12862f941cb819716e23e6c2df80f902fe4e3c18383b106be39fa4bec97d242d35161b583ae93973b0c55549ab881e412a2f3c39b0f710ce607f8e45008207ec2c685e713562a3450a89e1134a2a6455b8a6f15624d7c3c38d4505a2272c524860b06321f3c3429239128a253c36882cd05962e7c36987e106721c6c3dc8381225233743ea8aed101a0f84711802f0b7e038c6c3c79508ef0d7c4d143398f9e253c3f0894d1c1e250c5f286d3128a245c5cf86850da22a643c383190c1648e44d289e1142a35b43dc86db1b0e05cc519819f192e0ce48948f2520f90ce63c3838306722b4c59a88b70fda11dc9dd4d878026330c6374d6d873e4d4c979936e9a8b1e1c52e830f058a182c91c49ab935640aa4e5d2c3073e272a669c94d1c1e250c5f28f9b02ee180a4d5c1fb01fe26ac18d830f0632334c1cf86cb14b6291c4e5cc3b139642ea669ca23258628824d5c0410bce03fc72281fb0ece250c5f28d4513560e7c7ce8e6b1ada334c3658a971b0e296c9618d3299a71d9c4a18be51ada0e7c3dc86db02e6253c3f0894b125a25145cf83830d96268454b8d8714b64b0ca7986d71d7606748938cd29b0f28444d08fb3146135b601d8037233627426a2c0410bce03fc722871b0f720e049c88e6b1a8a272c6b1c6cb1a67291c95a8a30939752440208c3b29fa34cc9d881d901224e344e54d458ece253c3f08c2b0976251460e8b9f0d9626844ee8a9714b64ffc89481cb058a3e6413295092a4534ce61d831f199126ae0098017002a26aa3ebc03b006e451c4e845e781fe391402081fb161a0e5c36d871b20ba05cc0a090dd17da2c841ae8f8915ee49740dd8e59288a16dc24b89fb01f2140418483270bce2a3455b8a5d1466037c75145e784121f5c219869b0bce0fec8158767128a250c4a68b9f183a2f9460a8563023a28144e88a8514aa2bbc51547d7a0560914735876b128a252c5cf892d115e3c1c3eb93db23c52fee0cf8a268403004c1004b858c3e07dc9eb4ac187ca00ba0a2cac1028a2ada560c6810cfa292a3ebc7d7128f1b2c53e47d7a10a1f5c8838c3508064cb23dbc245156e0a9e3418a7e848b19f433f8a808403005c83441fb83f608041538a7101fe))))))) (q (q (q (q (q (ReplayFast.packedGroup 6 0x365c0778cef1eb2501c03c4cef87de02ec42b8b130bea02ac04b8c68985b40dc1e38c2d0086176c04b80ab10ae0e82078c5150afe1a8c34c8ca701e2154c2ed919681e3042c0788075232d33a682c85d32025329e2bf8515194d32be2bf9398994f42b45a14c718a2a15544e180c300362d0ca34857696d72dac6388aba994b442c587c6d5161d2dae21985af1522325465281cb03a632bc5488a1d13d226b47bc8a3701be34dc2e68b6a994b325454884330b5e3294653887112062d2c3368aaf195e1d6451b8dd30612349a657c53701be28da653c7550a6616fc68a4ca5886616bc55c945f12062a444568c95143a27a44d684ef194a111c5578ca716961b5436b875527b6440429b4ca7808a070c0e890b9149932965488c95120628744f489ad0c6e182436b82a116961b5455381cb0b8234aa644c8a917ca38c25b3c1fd16cd316e4388c95152232bc1628a7303ca434c5534c418802101456a419b8b8a066a609c5c119892f7660e88db21860b8c1648bc595da0db466e4b8f8d321dda5c5c0d113352b8e30d8ad98d3251ba561c0f91799283e3d08cf90f3926de2e0931092fb347429b4975a7ba124249dc18b0be117f602c88a70a063e6c2ae85fd000e104a20bcd0b1b390fae1f58017082e24ea4a8c66b1a8e2e3c627493f8832105c2f8c5f1008217da49ec5050a062a4a49dc4f308cd243e5518ecb153124060ec81f5045521ae155838320f9214618a82c9141d21060e195190c0e18d241ec5190a3624fa410c505154d0bd63c887c115722a0c2778a910f2a16fc2d7945f0daa1b5c17a8a4d146e067c7c689750c090bd62df8209064a200429d853301a2141417a8aa703ba2bda400c8cd173e22bc47984471de218123ebd28505422a449078aa68f8f1f1c07c8a6114e60d841628a3705422a4412b8c1d1116349c186819f15723e7c1db838105660c140fe8a4c8f8f29845398361146e0c340cf82c525ee298453982c506c21f1c54885170fae41648a18c870b06465a3ebca6114e60b141b087c710022a423e3ca371826095a324c81f0235179e3d487ab031d10b638b87110859178e4808d008b5f54d45484563802e54fa265d0bb198619221e7d309073a179a1acc0170026005449e420186be08f41a141fb83761b0a07fc6991ae102a61e7842a808303fc05487bb0f6a0e7c02080a9054203fc69187110f76310472281fb040104fe3658a32826b22642b140a9826a0d645388041151e02a40fd80ff09964c8455b813f23261c5c2458bdd10820e04904812314be0fec20e86c506c20b1454082312892441a265c135127510c643d900286b304d40fd80ff06b210c467d4487a59246d2218c7bd12f9089e53d916f148904d609f80a901fe2cac28e81fb008204d438b848b17ba2b648c988512412048c2df8af7070221041fd841d0852097c3628abf04621d8c4a2894b129a21ec4578e0f090e089c21885e314b910c616283610681089e67482b714ea16bc302844509d608247784135808204fc05480ff1656025428e81fb08622afc3eb921b026a329473683811f0e134c2658ca70f8e15cc97280f90b1643bc3b18227129a4d8460a86cb24811f5e07f8431027e02a45958abf008214740fd8397161a135c26d85b50f8e4b9457b85d901f203cc73c95268d733dbc5234431827e02a40fd90bd08521c6c3e392e505fa41aa09fc0ff015214740fd8339073e02a473680ff086207ec28e8339021a1f1c35c8419027d1ae607f81fb01521f5c28e8339021a1f1c5a6875e827f14743af85f30d7204fc64447d781fe07ec2f38430890f127c537443181fe02a40fd851d067210c428e8189030a116c3e3443181fe07ec054851d067239b48d4872325424b243e38e5923ee4ba219cc013121d0bae0868bc48153010419c8d5305d602a474f83391aa603fc02082eb015207ec2f340b7973e307405b853285d703fc0fd83391aa610c442087170f724c840208951157e20841758a671532295454a86091ee90bae02087d701fe07ec42093210d5e1e642c6883d0ec625145cf8be9129e1f844a18be5183a253407f81fb10821c5c3dc838109764c84357858d090e21ac50a8a5d2a0e182418782c520620bac675486ba64212ec38b87b9070221043b18945173e253c3f0848717d221ec60e858d10d627d4a7f93c70a0625145cf8ee517d2253c3f0894d1c1e252c59287170f720e0425d91290dae50643ae89b715b202b42df8d8d16e20f84826486b861e0b14818836119d63e64a91826518562c9c15680d91f4a2b4c0d48bfd025e0d02243cbe90a0628345558fff14b23b94243483d8ec625145cf8be90a06250c5f287d713f229ac5378a4f1dca0c3c36b903100ca1fcc435883d21860b247c9495186723a7c21848418e2e122c3d8809528321d7456c85bd0d8a1e349b5898f05e520865328abf0ec6253c3f0838114a6408c5144431808210c4542833901fe4c8454c81fb0bce2a54561894d182a252c5928671257e0e7c3dc86db1aa604d43048d9d0c7e079c1fd92ed03e6254418382ff01f22b8c2c38a2b2102329c6a6846314aa2e2c18f8a4088630ce46a98c5b0db603fc0fd85e726422afc3b189451296250c4a78b9f125a2f943f08cef0a061f5c5f48431070235b43d5839f210a21049018cfd23be26ac772830f090f3e648188e032a45) (ReplayFast.packedGroup 6 0x1d5c16382c90f9a38b43fd86f90c81016e00f8fef00663fb43e7894f0fc2007c85d90db19860c1c1c080331fda3fbc18c805b003e3fbc0198fed2176330c1838381256a436a036c785126d016e0cf856307621ef45f3401f80663fb400a8013002e1efc00f84310ec6253c3f0805b06be436c0198fed0baa2ca202dc795002a004c00b806d1292324c02d95211ff5016e00a8017002601b44a48c9300663fb43df801f00b64b542188763129e1f844a2887b183a17540208a0b09961fd447d878923ad1fd6265805b25aa005c00a8013008201b44a485dd028e2c82265c017002a004c0198fed0f7e007c2188763129e1f842ea835f09951efe00a8017002601b44a4805b25aa00cc7f685d50f7a49dc3c88ffb06be0c3c3b3894f0fc2132e75490da80db016c96a80331fda082400b80150026417447d84cb00da0d8477790da8bab0e049f745798a16054c2ae83bf08f1016e0198fed1e3217543bf83590026005400b878111de15e43cd80330f32253c3f0894d1c1e1b6c0218cc312fe33f402d86e30ac62c4c18490db033e0ed44f386028bab250c5c985d484e309c411445d5a176330c56645798a86259460380331fda42ec2bc8bcd1a8e33f22bcc0331a323fb22a1d0bb1986341c3d2452d8b8214145d24431806619f47f641938f1204a40c9838501fa10c440140d3858a142c09580fb01a642dc3fa887483573cb4765403d8a161e046f24033806600f42968cfc807b06aca7287bf002a005c0098043007a150c2bc84528a87150c2bcc0330082282c00a8017002606aca7285831292170486d8579257e142c85d8cc30ba9150e00b8015002606aca7286090d463fbc3338637006601042bc85f10f7e007c3dd8d230f6a1de439183810612214c3c784ff0a86262c649879112422dcc1af82b3075e23ec7fd888b058a3d82429c043007a246466a84648bab331442940338356539400a8013002e1efc00f92d50baa33f43718013002a005c3df81ab29ca175467e801f0cd200ca2eac69726a900ce2bc92d5035653942f886370baa1e744b2891b1b9a00ca48dc579257e1efc00a80170026010c01e85030a16252447785832242114a2eac017002a004c3c0877f0f0623bc1ac88fb0baa0a82019c579257e2f8c00a8013002e1efc00f88e1110e00cc85d8cc30f3a25944b18bef0ac218245aa8ffb0daa430c36b88db017235f41818aed1fde0c2466e81d117ba036c86d485396aa3fea0d5c579257e005400980170f7e007c4298cfd0ce6246c96a86e303562bec3a78dc49237005400980170f7e007c4298cfd09de15e495f8041141638c45f788f5120a17ea429c0150026005c3df801f086615e4429891b22da2cf2429c52d10a64b52296c017002a004c021852c90a7005400b801318c225243df801f130e32446c4879d1a0a1e0442988ee9923005400980170f7e007c33f8dfa98c3005400980170f7e007c33f84ef0af24afc2948f3511de01040f292d511f6261c607c7831bf61e72597c8f5192a434a2bcc015002e004c589857921b6005400b8013181e252485d8cc316aa3fec06f87bf003e1604a7284ef06463fbc0cf8c91103e23d43014579802a005c0098c0f1292010c85d8cc30af22cbc78e905d16aa0e0447d8ffb1f6a436a597c0170026005465e851d008642ec2fa85788f7f004c00a8017165e303c95f90bb19862d547fd85f11aca318402093470f7e49f4036927b06b2282c67e927f29ca1844791c50b2489359686d819f165e42ec66192d50f82343c1838a0b07021e043d0878f1aca25a2607c57f1e452cbe3e08015002e004c4a48b2f064642ec6618b551ff6436c06f830d1e4a4afc7a682a1181e005400b80131292282c2828fef2176330c5aa8ffb132653927a6cfef1ff6436c00a80170026252406f90bb19862d44a7289930eb248a2792d0db2176330c5aa8ffb002a005c00994cf12912cbe00b8015165d3c8e28a8cbc9e331d9c18c830f09953c3623c85989e1322b45f78ffd20c22b52767c3251a4d3b1e25b8d969d87186c37f91ea9d4f114c268846a9d4715c40c593b493c744744f193b49d0b2a0c5288529144e3c640f28a791cef14146094e6d8b8214145ce8fa10b82289c5418e6d1a5d39763c08e5c9cdb1e044e489fd0b82141447a88f311e232545c985330a6a0f8472ed1370f3939362e08e058a0a2e761f28b9d0a6514f634c8c3b25ba51ba1c6c387225e3db41c6853c9bbf0bdc43d8c1d070233ac1b082c503860d0c16e823101a24f0c30f81c0879305bc31084b7079251c403c4dd59412010450e4c8981664462578cc8915e118f6159867309de011c0cf860511ea23dc3e588ad125a36a4222863d224937163aa8de49b770c846934a139426235268ecd1d0241367e30f937f1e7602449184d9b9336030c95549d7864227ac63490bf17c2080ca9b801b13ad36465e685b70b7615ac26a893a9b031d74291852526f607dc77e4d6d8f822f0a6a9c7a116d2412a695cfb10082345668a893d1509345649e8e049a1734bc5154c7f98fe048229fc53f0a9a4f0a078c57f01e24a0a67dd25d06ad33e6537895914d533be3bf8781154130b64b28dcd0c7e4dda078c699195e1a8c2bf80f1227231c49fa8c9281e332bc3b780f1185a324c3c69406985b15fc28a8caf0f761a8c3b78699194e042c0868c2d0ae6)) (q (ReplayFast.packedGroup 6 0x1b8c6f248299d3a20a200fc4cd002e1e343dd87c101d216fc68a93d11d2e235c543801f1451235e68388d70f020ca475f896512c625a464a8bef117e383c5f493db1b1a157485285971f1e2f247754ebf935e31f41c08cc514660c8c72d86e3145d3a5e68a8a2314ae007e0cf801f0bfd36a653b8c371b5138ae61b8d889bf71b8c4d74de595c62a226e2c4b123f122ee25e88ba802f503c00b4cc794aa235e6628a2a802f133400b8cc7240e03a42df88d714f229445138505198931de74288d791ae29747268a5691af0f944098a331c0a28b2409c0df033e31dc29d4017a852005c34c85850ee9005e66384cd002e2a7c5558a950ac629ea00bc4cd1a2a331c07485bf002e27f44e4898d14fe29e45288a7706461ddc333881311ea23cc4788c9517de2e4c6b785331d960f8407c8e5d06020e5c541481398ae33145b8920f09da139c7018813118e23345c98be5125a3b2c36b80f91d760c043738a1f072e235a409d20f09ce2dc42768609160a14cc1f086d70fda4134409891302022264765401796222a4c00b8da99af62a626b2cbe7016d3466293933c9a0f295c6628a2c98872a9c28293d08f6b310c3da8cfd87360e6400947b598861ed2663ccc706462e3a3dac7b524da33562f68012998f50a415b8a750b7e2a2499884cd150e0c8c3bc85fb11ea23c45f78b931c622a146638381072e191c5484cc781560c044df85671bc20232661ca5d197b288c70d8a509923386c55c40eb81d60232640cce516360232630c3d50d81306e19091890126062410390be8c2709541ad42718c263d5a0ebc1d704e250fa5f8c41b07da118a5eac5771d4615ca5d2ca370dbe28c259eca37145a06ac515409181221d8a594c5250a46023249cc57b0aea10842c542a79d8a1e72122c67d1545023e2858938811b02340474091848a0a9a047c091011e004a591c5590aae14542c444ad895a1b0205fc15f017d2c4e0fe869515b52bee385870900252b6e30d90b0959b28ac5208a77005a2a12564c6811485282e3bd92891d7d279e33e8a8c930f48043dc49838d2632024a4cc7d16d23b2a49ccc1b18f924de0e5800500620b6c0ad8fe891f70c7ca818c9310ad0e7e1ce839f1272004a477c79d05221e82221c68d17be22bc6d48e97088523861918a4690570e7c00947f585a20d8416d9485272d1f5e4b08a428a8753b4546421b9926151493840e986ea1fd4477837517861eec3e087f5123620ac47d83811306034406380c3003247444a480e910ae16fc1ad898700f212c425a86370ebe181c35d85430ab60c845aa952f05da086c5cc8e6503861f5c5538c8d28be16bc28287de8faf191c4b28969192a383c2fd85ff056e067c29d873187ca289a323c7a511c21e822a1c6370bde345449b832121ce2d54a9790a105da079c10d8b9909be16141fd87d70aba235446c8bef173e22fc59289650c8e19143988543227e2ae24a4c375295a01cc4c3482b90561fd4290875f123600641ba8949130603448e880e9130e52b430d8857145e2a2454f85bf033e141496d498b98b214d24c3c0770bbe215a4c1c91b0fea00641ba898300ee01cc2ef94f492931fd429080ed01e251ea415c91b0fea2f0c3e087bb10562a6454a88fb070224dc58e861b211924de54e8a930f022a142e08d0b12432fc4478482b97861eec48d87f50f820dd447d838110562a9c51b850b033e23bc54885c10bfe23d41908c951645246e3fa801b00322f0c3dd81e510062c6c85594db1da23b8247dc7f500320dd45f680c51cf2260a415c0ad11de0c84177882b219123be0768ac890573454194882b153e0c8417e8c3b05da0bbc47293a690571e0463e896512c625a44b58bef117e383c3f0855d0ac203e44158a29151a2a249268c3b147d20ae7ca85c1241e2dc42cd85970bfe12fc09683bf033e20ac51988a51af6104a3fac7f510ad1f5e47788fb15222a9c3eb85c121c5246664a8d6e91f7021c5518a8d18fa25a4707920e91df2a640438a9c91c31e043718aa2910f28bc5558d5714f5214e86b86408feb2f0c3dd8375100648ec3fa8c9304e635223fad4af036e09cc3fa80f31305200e2e981e48feb01cc0b689828f7f454c472456389de3cd2265c3750995150e5438d6f1525132e933919e86b315fc21086971c1a016e75f845280872e4c44a913e803f23cc47888bf172644fa00bcc591b7d005677e83d10cc1004e009805b25a9004e0198fed003e3fbc18c84cb12862e4c00986db0a85004e1ac833919fa004c6618015002e010c4bf4359998642ec68380331fda007c7f783190996250c5c9932506b1132e01987671fd90ce685d8cc31a0e005c009801500663fb400f8fef063219e402d92d50ed6250c5c98637217631741ac84cb0f021e0c47788fb0ac64afc28e918906722f5442b83268ac700cc7f6801f1fde0c6433c876b12862f9400b80150026156c2b1894908b2005400b80130ab6158c4a4801f1fde00cc7f6867900b64b54265874f06321dac4a58b25267e1e0c47d878111de1d444a18b9318ba0d644a68e0f128a2e7c47088872176330c2f887a50dc60c1c90f8cc70f2917568e285328ac7005c009801500b64b54265878311f61e0447780331fda007c7f783190cf21dac4a18b9318ba0d6428b8adb0be24a42265c0331fda007c7f783190cf2016c71592d48863) (ReplayFast.packedGroup 6 0xf8c0f482af01b62cb2286c50b0a1a143c53c8a431332295c5168a0914d22a7c1858961008e067c439887517be22bc60a8dde9c9336f408f4ddf823e4c6c90a8dbd81fa38b26c1ca9d0a162a9a6bcca3d148232e45224c6f950e1e246074c6b94c229cc5268aaf1dce3bda621ca6714aa290477b8a94985f29445318a3d1dee29ea607ca65147e2a2477b8a5297af0a6434887c11a1e0a8259cc7c117ae1e42596cf770fdd2be62e094de95bb295c2828a52959b2b3452a48218b82368a3ffc38714d1033e067808c8e9b1ecc0c687b08e8b004c2f8870f16711c2e6628a2e820f29cc1628a60807f041c01f444f95ba2982212d27f14da1e2455042fb90422a4214cc4250f821e3c3c8816f0eea0a6403c82790e9a1ffc2c1844f04b6010417d875f1ace2cea212c7c10f1e1e440b7875d0eea0a6403c8f5924ba09e43a687451d421ffc2c18af9089e096c02082fb1ef62bec385937f202e109214cc7c102de01dc2ed84b50532005c596837e97ab160434b8421208213745ea416386ea45c41ad80c502c6132a5e2c88d0feb21c43fa4b33a13e30bc60046158c2a236c0d7864495af00c47048bc505c51cc63988a28942f42fc8578b54938729bc5318089147520f61c1838506c64ada3d7c38720363c9c83e4661808235e227cca17203513267dc8f8b18d6004a23bd19d1b11116e8a2859a88ab1a34607444d988628da15cd1c92035096e3c78f2f0f2108de88a8306845301042ef42218d1a45ba0ebc0f9035504d626e85f081871a5458981fd156a182c6c180c314c20aec184832303ae0c1c07c82210eba4ab4085810701922a74966866307f608a45399389058a04d42858aa708b613642fb422983fa1a546c181d7060e2c4c06182bb06120c8c11092ad020e4b34331810b0192187c7c490d1057247d40f18b3284430c1c07c8abb0cc2197c1fd8afb021a060c0c58a9d22921404285883c826b04d441d41d79b06030c15d832315760c245308b13156a182c0fe869507020be411086610cbe4f5c6de88cb0db633dc3d7818514e64e241628361045211dc27c823719d60b7412b81c301a22a449e180cf0382096c0eb805108aa11344e1423787f62ad450e89e9135a21b443c8345068608f411b823b099220f622d8aa689933ce428885950992129478744f986c20b141c08839106e21f4436834319d60b7411881c301a207049e1447786c20b142808839106e21f4436834319d6095c11881c31522070441e4229858a0c246378dde84430e046c180c305760c8c55d8a37061229845898ab50c1607f43ae861f044248d41148013072629cc1b089a284532ad49e18395030a06340688a7306e60b141b08aa705ba21b4573850b0a0a2a74548857d15ad08863ae8d8301860aec1918abb061229845898a830d061da44a28221072a29cc9c48dde8443030c6c182bb146e0c8c55d8a8306121a0c3b4894f0fc2014430f838103fa1a5457d8663044208a4154907a84431a540f1822100ee39243a3842909f10aee0fe86951cb62f340c48f55259a4ab430f8663021611dc95280510576078c115447783fa1a54331923500260ae422885a2818707f434a831f18764b0c69383811eaa2aec95680c3146e11dc1774d8383fa1a5430e8d83063e3d549614d838d2a07f430e8661084e106c541865f15f60f1c1e88dbd003a2c4c530940f15761a0c54e8ab50c160c3c3b48945128630747968a73058a2b9c1b08d2b0a160b7455380d11b053cb667b830703063e2277ec01d0c3e3bf2073c11f024202bc07347038e061c140094cb39c120b7c01882e305920db48764bdd8616074433786091832307431a8e0905be12a41f087530eb22f72428c0191ace43f426d8724817f33044a28c1d173e037c18a867d0dae21440178cb30eb202fa428c0df062a00c4319885105c6057c8764f258eba3c7636184d70d8d3c6628a952e9ddf148428f808c9da30e4c8b04ebf85661a041094bd7a4ba1f045eb4ea78b822a9c2948a610b7e14f474b869917321f1c2c24e97864242cc074947b13ae3eb26f2c0952741310e159819f154e3b9c2ff88f311fa22fc3f090a512b60cbc92642f58a521cac17a8a830f8e1a5c2c08421009e26cc753865c85eb13bc2198a610a521cac0288a371c3623d44818c95115a16bca2f86cb1a6e3e342998ab51f0229341fb82f503861a64192923e9053170455347c798860c8c2948e651a561f1ca14882918874a145484829864a399454e85030a521f0455c8de505422abc55385c1146e067c2ff88f50cd2325441485328f8f14a43e382a1154e17042948c428f8f14a46f293d10b822a9c0f287c69bcb03a4664cd270d4630ec96181fd199206240ee83a1231a0a949a8866290530f945f787c10f7620a453f8323157216347328a991f3603e45198301033e0e042ff8c370c8d20a630487bb003e325428285290a6a0f84014858d105237947738a7301d2310a6f2c9e9107202cc3e690c5059629840748a72905332542828535143a0f9c0148a3701ba481200fc60907c20f9c0148dcd0a0a1e043fc86e312b220e4a0d879d035e258c45f90a50b2e02f426187cd11721b2c23c4017899a16fc07480170f82007c41487bb1d3a31da5e4caab1c0a29ea46bcdbf14fd20a62668a87002e1eec54887810f822a3400f85bf105223c45c9879d0936))) (q (q (ReplayFast.packedGroup 6 0x450c9899071028216d44f585f1280a13644ff8aab27d63d7c9d190d718592c6e2e98c428bef174c00c85f693ff4cf44e7808c90071d444ff8041271206e426688030afe160c58d8c6b0efe333a635cab1156a2a5c5548a7d1e6e4fac3398c59a1122e9a401c9ff00824e2440180e9099a310e28b8e72985f296c3bf8a60963727fc0209389099a145c40180e91ce627fc0209389099a145c99e88030afe17dca82808c8bef145c0208143163643944f585f723de3e225ebcd0f099927fe0dc89ff181e2ce43dd8bd70f0a30bc10488e1171d30be21280e90f0a296c59c8a31061a1eec5eb81b90ea6291c0e893490a5a38642c18a8a981f1b2c5504bd7967210940dc87bb17552ef692c878e97570e5c2e887b309ba53c43919225053e431c1ae83790192051a59cccef156a1e145534b2f84aa3c923a4c8bf1bd114860dc85210a2a14743a48a571672294a3a4c1b90a42145428e8eef0a021d245978bab177a28a415b819f0c0623c45c98b2d06461d1405583810c8d2ef659c83e5145a037c29b88d1104a353407c81f51af92cbe5488aa7146e1ed45978c9097571d245d58a29147e02245464bab967228b40168a429673170463b4b37a4961e42596c75d15b12c5e57a94c514452bd618683171471148628e85150a421eec1cb8b5e95bb408c7908a2093ff2a8c3c28ab0919f17ac8ed48299dde3b7492f45218a42147c57a85ed0bd615bca2648138e2e1c6400947c583ee04923e0d353085235a23dac82915211d267428a748e8b28bc54f8aab15123cbc53d869f0b821cce62c8e1a8d3f28bc54f8f2b14b1159e3dd87b48a1b29a45328a2521a6293a218c473249d0f8e30d800f1b1606346ec85f087bf343c54f8a2f032606e4517830d06c22aac33f89d9141a267421984ef110e23d447b88fd10e222b449687e10fd633d481183810f661b6c36a8633186a0a662018440837306e45eb82990d3a1a4434f86670f82159c2ad873307be03a41908c29177a15fc64688cf14ea2a1c51f8a6514521e040e18387008e0c5c0cf8b370f410f7e2b38733037214345eb82990d3a1a4434f83df14f229d45418b390f0230ba1efc3df0f82159c0dc850d17ae0a6434e86910d3e0f8c2bf8515165a31c21f1cc6f14c90f7e3e085670e6606e42868bd705321a4434f86670f1e2ce42df8991140227345438a3f15122a445148a530c124e5c3c083e3008e0c5c0cf87dd0bfe23d44798903103e373445f83df023e166c0bd84308acf06e42868bd705321a74348869f0cce1f042b3878f167229d45448a850c12101c71e86db04b601dc5a284b50e920af414991e10d8a53ea2b3c50d17ae0a64348869f0cce1f0456e856713f2262451d8a6914d6299c3048a25008e0c5c3e28a4f2246204c6358d0d0f221d141af84bb033e38c45cb88d511ba306460e882507be48ac7244813808e101c4c489c513f2390487b86db109a22a47a789fe8f8b1f040dc927714c9159e0dc850d17ae0a6434e86910d3e1f042b38a870f12204c607456795ba14345eb82990d221a7c2b387c5153e295c54987d719e621b23e2c78915ba159c28682990d221a7c3338c43162e26744ec8a45145e51fc52c804703a20c44439887706c20b145ef875b01a64c6c4ff860f1f7e0aac3e24b1785321a7c348850d0f122b742b38c430f821a743338bab1a1a1d1425d8cb911aa236446e8899183a22bc5928825162e35b42038609189e37d451c8985008e0c5c0cf8d290242047c0578dbc9beb0b1441d4d6d944225845114d0d880e1d3436d8701160238f25d5c2990d3e159c1b34b97880e38ec65c4add837214345eb82990d3a1a4434f87c114f229d4531878924ee30ba2b3c7c124ed06e60dc87c10ace1ccc294850d05321a74348869f0b0a30a456e8acc96bf1e44643825a8cf74d4c5af456785321a743488a7b0c1206e43998bd714f227f434f8a3d131a2724294850d0cce1f0451383170ace35b43c78a510b7e074486980df0fbe234443b8cb28acf0a64348869d17ae29e4286869f0f82298c3c48813185d06e65eb82990d3a06e453c8a83144e17040cf8e850bfe03a4478907514c506e6294867b05321a4434f87c1172e0c8461489f3177a4aac0dc81b516aa159c3af4b978cf614a414c869d0f82204e2c28c288cf714345eb82990d221a7c409867b1486295c0168a2c90272964522802d145d19ee14c869f0f820f9433d8a3914421e3c2df88128cf71f045cb8a230b8236846df4199862e011c1f28bab182a22c429b81990cf64b425cbc3e503a23fd4483878f175616fc6df4adda9364f52286c2990d222f5c286869f1a2a14045cb8add064227cc5de8d0d25552e5e5eb850d1bbe0a6434e8f2d0d3e3a843ac87550cce0c440e88df516962e5c6e94df585321a7c5eb850d1d421f0468a8ddf0d223cbc34e8f2d0e660bec3ac87550cce0f8e500899103a20c44023872b033e1e3c2df85ff11ea23c4481881f10e22e4c31a81211bea34041f180db123d3cbe54f850515113cb653c850514e93a865218505147d377e514850514591436286857f0a021f0414c86910d3a30a46388b39165b1e443af8c87181914363e0927716721d545eb82990d3a1a4434f86670a1a26545498a0513a229dc5208a9514ce28ac52a830b008e07444b0819f10e621d458c8bdf182a18d498d89ff0242) (ReplayFast.packedGroup 6 0x1734587425d94c619fc1f293bb0daa1b5c12e41cf8b7e29a47ce85290e56073c1fa8442882b293c5318f9d0cfe0f944c489c50f2a073c1af84150c6a1d543ab910b01b2421c17044158a520a8430d91230d3233cc59d425d94c627e44c484ef14d2010453987ed0fce33742df8f9d0cfe0f94294872b138a06643b18f791296250c01788af17262f9420a84471696073c1fa8443149e074412e4443a9ea3c4403a848509f91056304860d0e9e3374450910b220e2fcc0578f9b08290666531867f0c1e2d2c0e48a3b0396293c1f28e731f3a06643a885051c9229a453580411bf229ca0ccc72b14c62894048894b129a1d847ce867f07ca26244fc89c51c464eec01780d11cbe2d2c25581c30dae1fcc421831b088629ac0cc93c91475110e168861b088607540d28e3a88871cac10480470d5a110a72fca2514c619fc1f2802f01aa4eec72f4e73944a19fc2949359005e035406893bb1cbe2d2c0e193c89cbf26244fc89c51949392630d85010ebd38ee777875e9c43160434b8b749c3354bc0644e1194de1b8c51d8681056626244e2858d054e25944b3896912d637344968e0f0fc24dc439b819b249a1b5c8d14def87161e826f4c6eb1f9137660cf8c229b8f46442ff426f80824e220e3c313038e0b8c13790ec8c570c4c34286352666247c137862a9b7b0b2406c82de86a71d443aa875906a536ae0dc8a6e9b3f1fdc5874d918c3a187c9cf4d81886a14ca326c64d040635b6076875e9a3f18245cb4c7f98fe14d2687d41b20991f1601287c49a1b182468f4bab80822eaa664d285199134165f48eec973720fc5cd40918ec20242429c60910a52e160c38dee8a3f147c5c24ce98a2e33a2679c51d1b01333e09e90fa91bf051c46f4c779dde4c5228dc5172165052e3888dc6828f535c59440ed8a32051a046c0ed011904de09b808c827b04f4046410b821602320a1c14301190336066808c818f031c04641478a360232062c0c50119032e065808c815b02b4046401b8036051a00cc019029531be00c8146821f00640874b9b948a28bc53d8b9b155531ae18b91048c7b0c5c31e4c699bca0e841528828988728cc5108f21144930b62e08b70926b025c04985f112692f5e3398f1497ab1e7480d93ae97333c4c513469f8d3e2a225c2cec10ae52c7658e89db01192d465558a6b148a28bc3d7c2b30f5d2cee81785f301192c6e3898452937f26fc055808c9193140c464876695f3140c5fa4ac58a0638843b344cb82da324c2e980ed04e6132a50bc68523a5282e450841293af0c0c0de918892eb16fc99c415782ae057c2ff48df8a32176c649930f04963c9424747c58b36165c0a883bd15c91c9680d8a6e8cb30df417745f7956203243058af9154516f60c688ca8a4b1a5c291c4211366359c77781e486e7067430141398e76160c028857f0d3204e208ac699064604520f2cbd5187d078e34c83231cca4cf40288115a17204546504139864607f485c8ca11dfa045613b81e28193032457b813906f604540ee9342822b17dc0648af702720dec08a82a106e60792248c76d16e50dce190933d25561d7c326921283cb013c2fb80c915ee04e41bd811503720a8402081e506e61d7c392947b16ea275c90991d10b0a19642f485bc86e712442fb80c915ee04e41bd8115054201040f2832128f64cf495589bf23a2006c6f28372892317dc0648af702720dec08a82a10bca17840098321040a484c99e92aa827303242df85f7027212440dc804103ca0cdc5488a370f8e2a0c53085af2051124602081b90bee079419b8f9d008206e42fb81e5066e0e1c3658a3115163ed452d4337aaae2ae209cc041037217dc0f29392822b148c29294af03b60232079c4ef09f103262fb82a101e60454292801b003201040f283210272366c06486991b222e6209cc04117c22d545678336822b1e3c0798525037217dc150804103ca12442dd90350b6a032409c81150f8a36ac6be93928f8b16149c9873b8646454a08ac0410d2e1cec50b85f118d20454505473b9b562d42248c0410bee0794079801b03720a848c592750922134c9c98699024b07f433140f3837217dc15087250e7601040f280f3024a1e540b285b90b76147429189eb011a50143e29392824b01042fb81e5037203cc15087250e7604949c947258c3a187c0464125837217dc1508699008207946ee875f142e2cec5c281f70e4a0492079c5f7054238440798975158a237a4bac5f7054225d446fc08d0a46541227ec4fd1d02025446f4a178082024c4f588de92eb17dc15080410c3e285a39dc1b90bee0a8402081e50f2a25d439d80750902321c079808d16362b161928ac4963706e402085f7054225d439d8481011a187c3ca81e5190e285e6ee8e9692eb01040dc85f70542079434c93930f1e1dbc2fb82a129ea120404690b326791cee39d95131b3e25d248dc427139d1cee26b872524ea024c79d93f28bef174c3ca891b0ba6145c2fb9143284644e439d94db29ea12043af808d037a285a39dc5d30a2e508c8048e5f190e439439d49ff82d609ec174837e9237174c28b85f7263241642c190710b6a343c6cb90350be201046f29313175204522fbc9ff0082246c28b81b9163615fc2c185f718d634143af49ff97ae246c2e985170372010440186cb1572182c58d857f0eda160c2fb8a991cbe)) (q (ReplayFast.packedGroup 6 0x4c7472c49c38c3a042a4bdc50b01311916322828f0c7d1f962f58cd48bfb142c56845b197ca3a222d1cd6902160bf430e8664824b1a54092445183fa48d43498e5b179a06240098afb052e168c22885b08a8b0d9c0a3453b9ace3bba286c69319b1127e24f818318dd127ea30818300350a262fd85ff094a286a05ac0b520c907a625b83f283333d5417f404987ca1a0c3aa887f03a2074c0e58f790fca337425584a50a76111c06f8048828f07a42a2828914ca066453480c9139e051c585419983d2151434b81b914de066424f87770bfa1eec30d8a73138e38ac536449f8512299451285050b1a127c0dc8a6f033226244fc89c506120c841918a4f2246143451d80df11a21a0443b8cb30fbd17f61448a650a0a28940f485450d2e0a245328199033e33142ff8a4f11ea0c847108dab192a51bc5c585348a8b07a42a285fd0c532cb40f1c53d03c517f60dc89c31449151653181b914de0a24532819914ce35ec47a8c951b1d0f8e9b983e2893f06e4537828914ca06640f4854514e60104534860b1daa29b42fe8a631b7e2334457849f07f6052c69c847b1a46135466545fd8a8a29cc0f4860b14da3b5430390490f760f8a2a2c60703d2151456c8a3a8a8b0a2453281990eaa07a40dc86070c1629b4104854514c6151c4e289f90c6e299c31487550e9e14cc4638b9f17262f944798f011f361e840bf88ef0bfe067c2fe45478d2e16042109049009e2c6a2a2c1b914de0a24532819917390a2614492850646014414481b914de07a42a28b8f22a61eec2a38a7311e22e4c6c48115165a17cc53642898a8a07a44bd8a690a2e0a2447e81b9019229bc59d8547091a33a2144c54522460a2451d4b3b8c362cea4bdc545224628ec4bd81e9040603b40dc8a6f0d962c2c536497b83d20a2447e896b037229bc3658a6d0c3606e45378a25033207a470d8a630d2e3ba432f87bb0db626bc5394547944a06642c18cf885131f844138a250a8a293c18681e9037229bc1598d5f14c63ba43dd844914e60db4144454583d215144bd8547169125ee0f4832112de01442a28d2705de0bc413d8e170afe36ac4bd8699258646346504e1786420bc4177827b12de45cc0ef801d1b563b1c1f9454583d215142bf8e171b5603b45a485569b570c841018daa9c2f0c842a582ef05e209ec649454583d20c846148e170a8a15545a4d33d0ebe187404645458a8a2d2270bcb75064244e42a880ed0c9a36ae17f8b551b3f06240874d6b9d560c1a1c7c5f3011906666d5890514e60664255838e8333066453281e90b8a29a4499c517120f2c2c064438f833229941c78a6305124a1451d4289944a067c395858303d21a5c4b78989138a0824159804f06b2299c1908a4f051224cc27090810c06241c67488f50db61b7c5348bef14da142c30d8e7a926707a44b7832106b2299c2c1869708d60feca31861b0ebe140428b80ed0aba080c5f7865f12ca1b6c15342898566067c49889331c1e1f84301895b249a0dac14449078d021cda1c7c907033229941c784ef08661cac0f48a2500a2067c6b586990c0623c41918b9329a236241fb8a6c9ad713bc4c489f9138a28ec6b588fd182e30226b5c317008e0acc0cf8825104e1f840908d5f12b632ec16c8880920f13bc4988e0f19e228921c7c4330e561ba41c7942d22ae24c47078d9e871f13bc0788a2514ce067c1c78d6a833316fc4c489f9138a17042e585cd14d206e40208a6f14e6273c53184ef0332241c60c8e0f1252305c6048d9f9fc233960cf8a24981319fc61a86eb1b3d273e02081e90192186c7088a670d2e06e45378529144a2b8c51d8e97149e425407c89cf1652359c72c83fb0702412c604924c939f186c59d841b19ca12344e790110269384634b851d03c9369e3dd93f6882b385c20a4ca78216329a4b9cd0112ca2fbc6e685652366302a399cdff1c6107a653581e90e6625cc3dd928514c619b4191804114d218243bc8a250afe299c2858e311c82237436d87e10f660e043c8927706be3aa45274cf99c36298a4b9c1b912e533ce6d38e3092e728ec399804114d207a45358a6f12e6298c35487bb1ed2299c5788a2492e7289439987bb14760c5c0f4858314de0acc535866f0e6601045348f9d18521324527912314ce142c3c8835f089222343e5887117de086417181130ac11cce0dc8a7303d229ac3048a6f0cd21ccc53485170192174c4b98a6701e215fc89c8e19291a0f6c891848d0c6a509c47f83fb169e33e24b9ca6b03d2145c2e98529131227e44e2954914c64a1451d8e190566293c8918795113a28941af888d12b51cce539878114d629bc371879d12ca37340f48a251c2203c4942897283d329941508a6903d229cc7628a250b82067c2ff88f1172606e45ea44258b8214143348dfb12ca325400f853283d307a4150842483d329941508a6914d6141439985c1037229bc33487bb131227e44e28e83147628940cf8cf3192a1f2c77285350a66037406a83e100e231ac36b81e921d933ce47a85fe8e670a845348a63037229bc3dd8bb9144a299427ec3e50a0a1ccc29944438b823872212c7bb16bd10567628bd486a7072c1a990c284df09bc21243f58ea2349212ecec50ba61e643b09338839f174c99c419994d2073c0cc8a710b7e26244fc85cd082a2c3a0ccc98913f227140cc825d1ef2) (ReplayFast.packedGroup 6 0x1e6406485f7005a4fac1e181c51f9a40f4537819f0db6200c11a85ff11ea23cc5f788bf039908d648d857f0a2a4cf40858ccf1ad615da0e6ca99121e142c07c859b1cb2048ca018f88822708ac5198799019217dc9f583c3038a3f34186819f15621bcc37a8a15134a278431b88030b7e17142e18235141e37bc3d088c119ba02141c0836b1096502452482af039a256c44688910f9621c45f78e0f05c603446cb8a991d123b2c301811309e210e47a0423584564fac11a873b1492013c4b28bef103e1e641e180c90bee170c2e285bf038a3f34519819f09362a641ac8d971662321224dc22b019217dc55886f30dea28cc50a89a513c2142c04c87f71b6d08d64b48e0f12ca2fbc3cc81c51f9a08ac06485f7078628cc0cf8ab10dea28544d289e1100615fc2c186031532243c642850b1d12026407d84390876431478441c5845603242fb93eb005a0f0c55886f30dea28cc50a89a513c2200c0748b75028e15fc2c1838720360ae454c8c8512ca25ac2e285c30a1625245f7831101f203ec83087f715a630ec5aa87c919ba29240f38619046a0b2c0e2882e878708ac06485f71466126c1e180e9028e170415c43c38f323f3411580c90bee126c2828c1314650c466f78b69013108b630e861f011908ae9f5802d0db60c441e18323250a273c0fe80510c3e08ac11682ff022a07748c643c3805a1b7c064831127d61e645d28fc50bee28444d089dd0dd21bac31b8803148e013c159831707860d642c18a9716ea3f34340864b111a23d44b2895b0c06066c6f790068c97074428587cb17de4314109897b16f10f0e36f9348862303242fb849b0a0a1b7c3cc8803174a3f142e085ff198a23c47e68b9301d2504a016c3c317a61b7c519819f27d61a5c64280c90bee1a645248317008e28544d289e10de61bd4188802d0a52200c3258a991bee03f43fb8807184a21545ef87cb182a383c4478c3d03363d244ad80e706d63372612c3c317a61bd436f89e10de6285451980c90bee4fac34c8a490d2e32140238317033e37dc07e8085109603ec07c8799134a0c4431b866710063d0461e8f090392431410a8c251f9930f647a8965187937de84b8eca8c970f0c9f58311005a15fc28a875f267a1874325810b0aed37b628a8d3e97a70f0c9f586990d2e4d22188c3c327d61a5c34c9349078603242fb85050936142c3ac87550a024fac34b8c850f321a6433388030dbe27844d28a151466292454c80470afe2f4c7e681d1062237b442788f312c6086461ec2af141e066c7a54bd3878603242fb93eb0a0a126c2858a9914661a645248a1513c2144428987550cce03a40a382b9203616fc2e285c312ca44e4038897d920639ba2fbcaa30dbe2a82016c3c3093617dc4be802d146125f61e1849b0bee1e646fb8fcd01d2051c3ab93eb0d2e32141f286990cce1b7c5198a49064230f41af83171156222c6ae48ab98322e7c4be8634805b0f0c3cc93eb0d2e29f41f28699148e2ac43ab8667005a011c7e680e9064230f41af93f9062e0acc1d7888d115a2f4a2fbc3c309364fac34b80c9100617dc55889dd134228445508a7d14620f944558b9f11b61b5c29b860d0c1e03543e6853301ba171c3f748ab87864fac34c8a470d2e29f4518804707ca2ac433388ab17a517de1e1849b27d61a5c40186df14fe0f942fb4df787864fac34c86970936382c36f8a4714fa00b451845438a862a2246bc5c111ad357e44386dd0b5533ce6af8a7e928f1b2c9a44491928e29fa1e1d2d90db61eec878847b072e348c3f2849128521a646fb927707852e5e07e818087bf29fc5558aa3172e2a621e1c6db08f60e5c69187bb21e21f946fb814701921e3c7ee85bf058a0f7c5588aa315323d7c28583c287bf1b6c23d8397028e348c3dd90f10fca03246af8cf307be2a52679c6dd15422a5c7e28cf2971f38c475288dc89231b6c23d8397028e348c3dd90f10fca0e043a680c91006385c34b8b8f064230a42c1849113e6077c8de810f16a92e3e7ee8b17058a2e3c5588a4703a20acc1b0928a971f54443658aa30a162e3a70bcd230f761d34878801309b211ec1cb81470fca0e0406486a91ad237dc0768d3f0f1e16fc9a493692692385c36591e313c2269450a8aa31532541c4b082c50a1621c47994e179492288451c8e1b20c62b726fbc7bb019216146148b5e9b1f47a45574d6782aa381a6afca7b0dba29f25cbc50b172d34fe5a4947a959f2b3c640c5d303e52b3e0208ab9146629bc56785bf05712b3e4ed85171676010455c8acf13d64a14a979464959f145c2f98041157244e42ab9423011a4e7c24594651a7e17c419191ce93d7145c59d85f3008241c41f993fd194e01dc5c689eb291d07ce0f985170ebe17cc64081431da216ec8728013159e37da4aecc91150502ee05d8b3b084e2572693c61b1bb933e637f86c299d30f8431a48939d6e19ac5898aae8c9f193c4498cb899b337ec6e787f899ab1a6c5f54ccb8cca0c1c38d882a976b2ed4171411182223b2a271c5c309c617ea1ccc7b10f660e643f24ba1954628cc8698a5c973b3ad4792872690cb1b9c43242a5854a4f625c7ca4917173bdc5554b1b8ebe266c7d780c7254e466256cca2714a20b141b0830d17412b4635493f6943728b406f8a86939f1a645f549c78c361d7c01080ed1aee0954a2592650026)))) (q (q (q (ReplayFast.packedGroup 6 0x144a68491b889a0bd451b89eb14c2503c96c8529191a160c5418aaf033e309429781f314e618241b08ab90ce60c340cf8407135a287448d88f511fa21c44568bef1b9a42243f086d719ea42dc27590610dca3e6468749eb85ea28dc0cf8aaf0b062a0c2948c8d037227ac612caa71c6237fc48d49eb85ea06e496c858301d214bc28b85f313b602344f5914085eb11343e38c5b184a23d464a8585152211342d782f50f6a3a9c15042f583722ae454882f50a660a8417d4c5b9506161462d8b6b11e930965418a370b0a2984226853d1849316e51b8a83089a0b4429081e3184b0a843da81b919212f9e6208c4e97a751842bd4ba5861a03922ded11d0b792e764a68b8f9c1e37ca598c763128a2e7c5828e2327b643b24e5c3ed01361552484c1dd05e219864ed808c8a5f03242e98041089a2b8c15042d585aa39421f4c19b01f6343a1b4c3690481073e1f88ff2816f073c3e180b724ee2a421e4c4131e7e0fa205bcabb157219f405b8a7307923b9c55381cf05a226b44f487630b8214144a28943129a388c5cf8e0f07c214d41f986610eae0b345fc88070a5d198655c8abb016e29cc1e48ee7154e170433e91dc87e7183c1658836879319840e7c0b714e61f0c55d8ab914c2514c083890915220f240e78abb0ece250c4a2894d1c1e30741b082dd13963b9c553867d01a228744d689e920be0fcc54e857d0aa616fc572cdfd146d0fce5f2850b07e5272e5f28a1d135a27a4280851716b23b9c82f83f39fca329441b43c9816e29cc55d8a611572514c3e1810712122a443b38945183a33ac0e581d306c20b744a68e0f12862f9450e89ad13d22a0c1e4851716b22a9c80f8fe520c23d2457243c995061f0c05b8a611576514c0838909152229cc55c8767128a307496c8791190e0d8416e80d1079231942ab85bf1bb50f262a9855507920fca484ca7306c22aec3b38945183a0b7406c8a7315761d9c4a28c1d1f2233ac55c8a1d135a27a436b81cb12e22ee43efcb9f23d902de55d8ab90cfa3d7455a87c3177228744f494c9177a2a4417d8763128a2e7c4848535016e1d4c7698d6514c102de3e194c9177a0bec5488bb915762ae433e8763128a2e7c29a87df1212322405b47df977a2a4407087de92132f0ca2940b7a9922ef45f382fb15222ecc33e8765128a28744d689e90fbe2e7c36b80b710eb1d6416390ed0a651f7e5e18a608df30074311882e8a8f4dc437c83891b0914ee0528c69217d07960f284210a7511a6594875e889b06e4226444f87f611a2226c9cb089e160c2a38aaf149a113453081d125b21f7c43a89091fea0f6c598814716f32b5c3ca855124961d740768255173a1b0a56bc5dd19260ddc56b4b31889a0d9a56bc24d13b61b746c9835b1e4a188c062855490eb29342268a61089e272c96c8ab90616074443b87e112c2051c43a8c931d260e049268a3690eb160c3ca835f24ba0b8c1f880d10ab11f7e0e885d31f960f6c7fa81f312123bcc0a3444f949a1134530830b149a272c2268a610a8e06e455c82a105f61ed45488aaf089e0b241638ad7109e2a44304866f03a210cc50e89ad13d20acc10c87df07ce0f845988aed10ea452c6584b3187c232cc576914a95af074450e89ad13d2306460e8ff50daa1b5c1f090ed01c22b5a227c44d0a8e2a4415082fb0f6a113a2a3c1b90a8e4b6455c844d14c2293451b89c7028e2b561b08c9912c1151e96c861b1396151c2268a4d1572298451b8ad5099a051c1b08c5b111a3cf256acd2b0f6a4f42226c9cb089a38844e5844d064236ec4b78ad525b1113659881b925b254bc52681b915720acc0748147153a2abc50e89ad13d2113428b80ed146e2a9c0d2819f062e2da40cd8603201e139c5bc888d249a20f44ad4b798c1219bc3e58bef1b9a3a24765840d01f61a34038828296d323d447e8bef0fc23a244bd8ecb10d6534a226c0e9028e06e455c8a4d15220a843da844c96630c840dc80e925b254bc28a8eef014a2d5485f810d18d12c6e15087b495ab186c4254a1399f22aba4e7ce531ce9272e52681b9146e2a0c0448ab89237300455c490f833e0c5c08f484b864236ac58d482f8d861b1c26b848e8dbb0d541ca839300251a3607e80fb15a9198e24d89308c970e7ca044619812e024c2f8920a8bef0e7c96145439426412a0e2cd230b7a11ea089ca771aae28aa016c6db005a07140898d2308f61eec1ce818d0eee004c17b84d90cc5126e18b80470d1a067c2778c151162383c0908f8d1c36034469e4277a17207f41918ca105fe09dc8c6443989b2348a11ac61f0c3a02344e5411382264b620e2c1c502261b6c6c787bb1a4608d41e1d0f10fc908d60e282350dba2a5c0e282350dba28c40898d8f00822a8401687bb0eea1ddc1e185830a8617046d183211fb90f0e0e281131b1e08d436e8041154228c401687bb0eee33cc57888e0846b044c0e28d8f005a1eec3bb8321022607146c787bb17563f7408981c51b1e1b6c01687bb145e1dd423d8381028e4d8c7da88911512383c2c18d5e838b044c55c86db005a1eec9fb87bb0eea11ec1c08d230eee1d340208aa3146629740e28a990be213641cb82f70646051c3318aab0456160c5c78a7e84572a342e09278838b11ec1c087bb07323da49b04113845628cc401819f022607140e6c38124d10716089822b1466) (ReplayFast.packedGroup 6 0xbbc183831f222902863b18945173e14d44a68e0f0b0e0284a61890b08c502866618cb7143628cc5158443144d027e1cd835706aa0274738813d0c4204cc3608e950f221eec380824d03064c240208aa50f2a2ab455b80790c42324c25a84b7151e1d7c77783d11536110c54083070602161ca61821f08c5027612a824d027a04cc241807880ff025436e407d954606e4552407b8e264f74360406b8cba10e40e2405780ee346a011c0530046419c026405580a6008c01a8af280a7085c50c80a3013e37540dc8a1500f601f402a807f00a6015c04e8e0700d627c46f988f701424a1433989fc8147027c3488a0500f601f402a807f00a6015c04e8e07042e286403589f1014628743dd915d13fa1ccc6f940a3813e085c50c81b9142a1a44502807b00fa015403f805300ae0274703806b13e200f494289fc813f28043488a05042e286405189f501d202741508a090372285403d807d00aa01fc02980571c0e01ac4f8809f0b82110c20a89fd143a1b7e3dd94288147280405180df13d9028e10b8a19013a0a8450486911a2a280405185c11316483a348c217143201ac4f88323042e286403589f101e2027410b8a1914020a8450486df0d2227f236fc217143201ac73289f08d230f9403d807d00aa01fc0298057013a381c336806b014617044008dbe813b1a4410b8a19013a27d407489f9070e1e0c04f80a31d361e8204ec217143206e436f87b51402027418689ec8f6b01ac4f8821714321a644b7879f80a209da04ec06b13e21b7c04f80a3013a281430188f517de2b0c7cd409d80d627c410b8a190372285404e809f1cca27f44f683e50cfe037c8538f7d02411b7e03589f1042e0c8c50c469180d627c410b8a190d3228743dd91a485b30b6409040158eba005209bc13700f119e65a2925c8b5f2ea41834217973a085c3b3449b983e047a10bc31b13d9028649688af210a1b6c03589f1013a028c36f86e3142228340fe861b0cca2fac1fd869b088a27f2035c0a114320c6403d807d00aa01fc0298057042e381c0508a190cf22d6c0508a1900d627d403d807d00aa01fc0298057042e381c33c85af00f601f402a807f00a6015c10b8e07013a028450c86791f56070c04f82f301a21ed2035c07b00fa015403f805300ae085c70380a1143219e410482d10936252c5ef806a893702848198a18814301ec03e805500fe014c02b82171c0e06e450a80a113fa126c50082a11412170431e89ec8937126c3488dd4893702844fe807b00fa015403f805300ae085c70381b9142a27b45788317140a145431e849b0b7e22443e3879481431a4450e87bb008206e43cf86db005a11ec050879104b601dc5a286c5069a4802050c691143a1e7c36d847b07021eec0508583177a49dc3c8877913f227d41af8309058a44323cfc691143a1eec6ea807b00fa015403f805300ae085c70381b9142a19d41049085125624c43e58e0f13da1e7c500858318522bd4035479f813e028c2e086048d2301ec03e805500fe014c02b82171c0e06e450a86e30cea42144938b93125637343e582090ff2079c34889f5061601aa348c0e9217e27e41c087830f3d0eb61f68550842f085c50c869103861a1418c83ac90ab1d8c2e0850519691a8e74c88f48d231a444fa821714320c4c0e886850759085e02a807f00ae01f4029807b042e3a1c0dc86a28d231a4450c821710aa36ec50a485580aa01fc02b807d00a601ec3658e868d471b2c50a469186321a44068809d013e1a8c3e747c786be3892348c3190ece253c3f090e11c4916be1af8c111c490eb63b28b811f55085e2d787c714321a4450a868110aa085c712835f1125085e1d6861b01420274446888f0f9624b410b489381d227e404f80a30f2a1e442df87bb05ea0e1c3009063185521561d68691142a1a0430d820913ea01ac4278bdf0f963074447892b12c2389484289f906be1b6c8f587950cba1b0457b8dc48f8f1a4450a8681075a186c050809d06322b1c4a5892d17be085e84289ef042d1a460dc8a190d0a0c641d680a1013a1d944a58bdf042e079c56d43ad875a16be18b89ec875b199c10483ad0b5e01aa1d6c667014202741d681e7042e16be5c78854875b1f1c50c869713fa1a4450a86670c36027405183ad10aa1f2c458892b088a0fec33286db21090eb63e38a190cce3eac333869713fa070c050809d013e028c6a490bf06422d541af8381031216bc1fd844511661f841d647c78cce0824050809d2066252c5ef88af00d6085c7d581e70386246c50a88930f8e0bca449c35f1125246e333861b013a028c37f86930cca40144fe4893958e300c71247c781a2199c04e809f0f6b1da4351c94d182a04844f645af8c36199496783028a5f1d7c77783d11d1610aa226caa31d122a621fbc8930cfa2ae217dc61b22350bd622682f50e760fdc55782fb03724b6455c82f5089a082430486690f8e2a0c2d7852f0a2e3f2c83885b50b7652345c6813b167e49540a145af953a101c55c84ef13d228745538d83184a38c471e8197033e236437386e520010fde17d80f108990bee51b844d07ee1a6458d82fa87ef0bd4941844c85f70bec0dc844d0d462a0c5b588f512b90bee54881b905ea1134530917317fe0a842d782fb0f6a14cc5cf88f312b90bd6226940f089a0c8c48d844d25b20fdc17a85830d32)) (q (ReplayFast.packedGroup 6 0x316c53c8d37173e23cc70d807c98b70b442948e9d1a2a341a5ebcdcd17de2f5a2decd8b0b7a003a3ebc361148632643eb4c43a96232e2597cb2f1ddd310604b80930be1196629385f282db05b432c4c3da72a1f5261acdeb207e066a615cfc11c1a2db434987091d4530960cf8317121e4ae40904c1f914a1f52330c5f30cc12ffe5ff87171055306e08591889823023460d91f2981306e407894b729112da65b4847898071b6c371847b05e92ffea1e83a097f30e0c2184721833a065c390421b843603b25f3c5eb209d2f760ec93c8979f02342a94b9d9a7e36ac0764b8f94ba2e365118a39011229425c0c0150ebd21269f4884896d7051c1c3902518850f6630e83d8936b176c1f894f68d032dac34089b496d729243378aaa96d322dc3f6401581da1454101801496b703b459fc1f71df920ae1ce882a966353743b58d990d12292251dca4d203628ea58dd51514c1099e1da826711012c3e41e83b695ef065c4de4af5833e0c6c8ac876a8caf1d7c18087b9060e0c7c32b820695e7295c8cf8a6895e32bc400946ed935a267437689a095e30e547c44aef95764c34557405386060c040f38052878b09541e24aed8b3e167449385c50ac92b6e3e687d495a7120c3604a1d92ca3254682422f85d20b9c1174a19937a435250ac9bd1a8928463e8882c941f0db4a924a0d94aa142c52b4a09837218245554a058c122a22029c38100a528063f7846293b32d2c13689d893fb1f1c23140539b0a367201ac03500a62f9a4fcc03500a62cc21f4c05307d11f7e02980350fbd21d6029803510e9012601a8053009127d60298b688d1b00d4029868c851300d4029828893e700d40298a0e93e3014c01a8c3c90cb00d402988648863014c01a843093df00d40298c088c57014c31541c780a600d40e347c5806a014c3e2483d806a20f205fc03500a602fa4f6c053161d24de029893693d7014c01a8fda93d300d40298bdc93cb00d40298c4093c300d40298e5c8dfb014c01a86fc871b014c01a838c8af3014c01a857893bb00d402990ec93b3014c96549d580a6457a4e8c03519d91c8601a80530e4121be029886e939b00d40298c349393014c687491f80a6247a4e2c035197d270601a80531e092276029803511391f6e01a80530fb526f601a80531c0526e601a8bf89367014c01a8d42931700d40298aee92e300d40298f9692bb00d40298f0e92a300d4029914c818300d402980c0924700d402989229103014c440493180a600d488b4153806a014c0a94927806a3dda48dc053006a43da037c03500a601ba038c03500a601c248ac03500a625c2489c0531c7122ce01a8fba916300d47bc489380a63e12413c03500a63e92400c053006a3e9a3fdc03500a638ca3fbc0351d751fce029803520291f4e01a87d2801700d400547d1806a1f423e4c0350f911fc602980351e651f3601a87cc8fdf00d457647ed806a014c56947d5806a014c3fd47c780a600d43fb4059806a014c02c47b5806a014c3f84085806a014c042477d80a61f52348c0530fe5019602980648acb014c3f7449b80a61fb2231c05319b9110e01a8eb28873014c7164415806a014c65442cf9b9e4f0210bc035059d07ce6bb84b10df107961818d9f05fd078e3bb87790b021aa201dc6a108c500e65388a671192299201bced319dd00d601a89e513720c6c24d4035806a2f940f1841513a100d640d803913b200ec4e48697006a00dc0f289c1064226e448789bd0c9603a466441e583ca273440d80371a9a26e20f2c81b0076272401a8037250a26f448789b8807700ec0f189d1006e159446c88af088610cc33f8f0683c706e44f0803913b207944ea80c90c3638444e4867f0a3a00d401b89b91e0e22cc412890f03c626f20f2c1b9007227640f9821713921a5c6eb873b03ca4a241ac89b2842f26e40dc89e1011239344de80f1139907ce0dc89e10afe16044e68e4d139100e621c869103e6274401c866d0cde272490389bc8073182401c80352836245441387b5042e506c48988b108721a440f989d106461df44e481f313a210e4348803500761f1a3dad41b122622c40f989d108721a4401a803b13821ed4903832513921f1e5e78fc313991ed621c89c12836243460c869103e6274431b832118521ed45e78581038627345a589c88f6b0c845e789f28e6743cc3f2449b806a00dc0cf849a8d2310e40f989d1007200d401d87bb13d21a440dc89e10cd21fe448989151162209c98d89bd01e20c8c4e68e65220e2722348c9c108861eec4f480390dc61fe459280e912ce1e8c4e241f38d2207cc33484428d2307cc33589e4888706e44f041f383e627542858039006e00ec30490de83e707cc21cc9e5007200ec4a841f38c6e0a8402089e9007200ec20a88d917de2c9447a8965181627744dc901b033e051c2ff85bf03e5105601b803b0ac9085e98d89bc838b0c843ae884b1b364622099c5c11509028e6838a86814307f4961831f18763d546c882ee813f0e6c1aa824d06ae04cc03c84971ce204f431083b9013a060c0918e952612010435786c10f221c043dd809f0f2a16fc64984b5096e1d7c55f85011dde0f443b189451286253445f8be51c1e02845558a9f152a35ec9df8e890826166476688a281432afc0508dfd1451028655f8e710ebe3bbc3b18945173e140429a80d10142) (ReplayFast.packedGroup 6 0xa44557828b05c61ba41c58d66911f2aac15982090d02074418585bf111a223c44487cb10e2301c4968b931d7e08645638737051e2ab425586d70f1e1e543dd835f155e0b6c17186e90ea605746f78054990b1c643f245c788e2171c2cb4c69929a383c4a18b931b8d319e62586f315512da6164812c969f11e448dc7cd117102663048b4f17ca225448d9371267e02642cb840d16d102a69ee80a898cb18843614c61972622545fa88a90b36316e5fe812c986300a40128538978f17ec68584e11afe412a3e0cbc70fc9168e38e85a30f711c7638d871d090f121c00945a3905610a63e084291dde168c2bd4c218e222c2c98487c11ddd07160e2952e977334bc519421792ba085a5d7c6f711511a1e3438dc296f327847cd4b2d80ba2e845cc90d319792b2605881510259286e52e8a2314a2294c27ec5c109f926ee5138a291bbe17044dd416982d2068a4f0c8d517de2e7c4b28d8d0a6a0f844f049e98db6319c01649d992c622fc4b28c950b9214d40a8859a915337bc47787ec909b07d41e2481b86464f246a4816b1f5e07ac10ad1991aa101c60cf866d062e011c48d88f1109a206c454900f121e048469480fb01fa417c21c80710429273e4a88462938b30844e0c7c7260125f63f789ec92df1f24822495f836a081a494c8f107e627d2487c047121d0e6e049839b1f1123fe0b2849e90970e041a147ff937a0eda3edc0d901c228023ebc04710d6100461246f986be072c16d46df9dce3b14539442388463982323c757058e0b2431a800b29c509262ed8c930ba6497492182488627176c64985d304961be206ac31301a9151e3ae85528a4b0e1c46944778cd62c9a200c8150fa9069e971876481ab1a140e88bae814716fc562407da25a27b202ec1b91546303c0dc8aa301aa01743dd807d24ee2ef452b81470fae28b203ec0d500ba1eec12d8b45029601f452b952f0992149c0e2407d80ba1eec3c785bf05a2132468a80a280bb0bd406a8a430ec2017454381a70e9e200c762807d037203a45648a5703a2100454f8a2d011229e44af8b7907b60fc431a925d11fe1e545c98c930c8e0e0474944019d8a271c40141a78ec2069c03e438d8dd21fb20d3c0d500ba2a1c5218761071a069c516808912be303c4e38a9f0c12035452180e914ae0744564872b05ea2a7c37186cb0f3a2a844b2897d16f10e3606a8a43062e28b20d3c2f50ffe051c06a8a4305662b244cc81a7153e1b8c2a387a312ce25ac49687e10e6e1b5c4e841a785ea1ffc0a380d514860acc0d394cb14ad069e02e8a8701aa290c1908a2d12de022453c406f8f8e27b202ec05d05ea01bc07481470ec201f451680d514860e1c92688891726022453c8e2128ee2a7a037c2f50ec201f406a8ac900ba14a4521899914ae01bc53c8a2d1436069c2928a9e834f0acc37189e9103a222c48689290dae353479e924d26e21cdc0bf836d0fed01be06a81a71485017629482f501aa290c3b0805d14f201f43658aa100de295c0d3c9cf145901be549876100fa552454f861b01aa290c07483210ebe34640a3899b08aa031c36d8c6080bb2a4c17a805d153e1d8403e86e303720354521866f133201bc52b80e906423b145ea8efb00a501be3718c570fb6271202ec2f5152614a468a80d514861d8434b8a2d00ba0c241908a5701460e3450d81d10b9603e403e81a707020c1c0f38ebf109e2e7c60e806e834f0354521924d0d962224550861b034d017651682f501aa290c3b0838d01f201f418b840101d2295c181830103a2079c1c08ebf00ba4932200c0d51486051c3ff933b20350e3617a8a2d152614a406a876100fa11dc55090950c36212c52b4115965a4cf408a40d58ec201f43658aa115c603520d3cb9317ca1e9473e904a81ab2a7c0d38a790dbe1d8403e82f50dc60e345438a79145a03542e686690c1206e410489990802295c19280e91cca051c3ff8ec51a2a1e8c8ba896305960b3445586d713b9100637185cb0b9a19a44e086d712ca2e9c23184e70c8e287c1c587c6834f1d8403e838d150e03542e585cd153e19a430485bf041226642778bb90f760bd437189ed145a1e545d3835f120621c44568dcd1696441c3fc81a70802276491587ee871b0e345dccbb901a90e366188a57064a52dc028838d1d9e1a649618ca1052e53421c6c38d153d30c6168838d02722a7a1c6c0f1152606e4551838d0f760bd21c6d549250a29e206ac0d5150e30c4516915d14f2319434c8a9f18b62a8c1c68a57195e2a4caa482f51546386c47e87e111ea37349e086db08f61e441c091b098cb30c48d24c5ba34e30c60dc80d5150e2a8c07887bb15260bd451680d5150e067c2ff832311e230c45c995491b122a7c5718aa098631d8453c895f1cc50e360dc8aa3071a035454394b714f213bc07487bb028e13e417a438d81aa49dc54340d5945a316c52b80e9028e1d8403e83251332035407f87bb05ea0e346648a78871b067c1f284ef1c3630c447880dd17261b541c640d5953e316c52b80e9028e1d8403e80d512ca31945498e1d14f23a0c3dd901b05e9319654f80d511ea1d8403e8c5b14ae0c94732905081ab1d8403e86690c12316c52b83251206325406a8a931cca4ecc53c40d59b9a2fbc64a86690c1226642818d8d1ade3e6c7728b6107c2035406e80fd0dae272262dc0df0ec2))) (q (q (ReplayFast.packedGroup 6 0x6c497542498bba092226ec4dd0f7a1e4433c8ca889bb017455283391fe231ec52b433980ba217c55241b1836217ca128ccbd0ecd06c646f805d154a06c41c08d87145906c60d8805d154a303c28741b184a206c4553805d154a303c54f866b0c46252c4a18b2517261b0c80d86db14d236743c38afc84a306c402e8aa5181e2a7c335825514d22a9c02e8aa519ba017476c8aa4836313740d8824b1926303c54f805d154a188c4bb8d47129e1f844a18be512962c94549825106721ef455186090cd606942f992b10f72140476e86db16c205cc6ce879506be1cfc5168f3d1879137602e8aa506120c640558a428363137452b8c0f153e017455286231a8e252c59282510cd617cc3dc88df0db636740f381c103620bfa26ecc0f153e0ce43de8aa30f32182402e8aa50cd6188c35781a5133204bc187922f14d2252c4a1894f1d6239c459287e112ee1b6c409835f18a62a4c0b9875f0e7e103c48985010f6a0b243c5883686732ef493b8bda84a309447389497030e0594637425184a2303c5348cb309ba1ea419c44dd89ba50f42fa4cb38e0217bc646c5150be50ce693b8cb284a3188c75786230d8606ec1288c0f153e339c19c4c0f8f5a303c1c0805d154a2a9c3118c8d0ece250c5c98be50ebe14045ac855d0f4a0fec36d8d68991b0174552830904061d7c1818f550a022d6407c86672375303e3118e59040603e417f830900ba2a943af850121362d62587c18707351eb658787ad196e1f046528aa3282e2c2c6074b0f80ba2a9465e899903fa290c516819f197e32945518c8d05664ad44a6894f1c1e1f845878602997f32fc516819f05a207f452181e70f5a01745528cbd133200445518c8d0d160acc4a5894d129e2f7c70787e118d6403c1db826b02ae220265fc1fd1486079c3d6805d154a32f452b8c7b12962f7c0088aa30d160acc0e882128f5b32dc3d68ca507c64baa65ec05d19ba2a9265bc05d154a32fc0fe8a43063232fc0fe8a4303ce32dc534805d154a3914551812f0d160acc52b8c8d1296253c65e8bdf0fc21ee4109838105ee070c6899302997f32fc7228aa2997f01745528cbf19bb0c6c5164cbf996e29a46468cbd0f7220ac6078d3909a6052a65ec94f0fc2252c496805d154a04bc52b89990db61c6c41592c3148628b486692b5107a3cf265bcb0d0e0e2a8c1cb9309181d32d60bf8f9a996704bc52b47fd8ffa00ba253cd6f1c1214dc25383e108c61f341648f1e971304342bd43ad8da61b4423140eb81da0eb40754665811a0c9a0fbc75d01da14640fb865f0cca49245c44caf97da47448b8434186821b725edca57025e29a2287cd47153d122628788da826f5184183409d84a6093404e801308fe122409b48ff81da2f6c495489f848a29e42288a9e90bf09143b1478786aa0d061ae8379093d099614f82a31da20d5447f830682eb26640aa412f825e32c44a28383070a01745528c1d19d60c3c162836105ba253c3f0894d1c1e32bc4cc8c9904d6055682f889e825f01745528cb1128a3074675830f058a0d8416e894f0fc221ec65783b1075e0994156878702aa0d84162899910be098c1a08175016204bc60289ec90bf266442c89ec84cb0d8402e8aa5061e32c44a787e107620b144a28c1d05ba0554657826519d621ec1a19003035202c4365885e995f2a8c1948cae9963017463d8aa4995f0174552830f0ece32a653489431726406c5538ca58f7a0174552878f194346dc5164b2ba3522cac415402b872e00ac1cb91a909b30e5c38681351276061c26c4c99833e28b2648c2ad0721323602e87671549322629b8a8697f32abc0208a9e979f3c343c54b778a6e4eec0714b5785fa3d52583c6c70d8650f426b8f4281d703b42a8855307e203ac03c492b81da2f3a1c8c08507211b8637087ec919f1824627864518791a3e0f3868e913f1fdc30145bd8c3616f2197d24d065e3cf2447c6d512b921ce60b89ee8fe349dc33c8a7100822a941af85bf1926097c13c887317b22ab45838ab30c220fe487991a90026489c0b98a9b0a16297c1628789135237d441c889b0fe237ac5fc859690e7324c13c882b07f30fe45954679a4ae3482315c6790d81136675e8db5060d128e5fe8ac8850f233c72a80130fca227a127ce450e0e2f6409284d9105507c65ab8926838f1cbc4328179875e05e41db415982b207c4556415984120b448a78159183a093a0acc209229e12ac0ac872b03a20c2c2df899d206625144a18c1917262f941438a891b7a07442e6862b0a62071a143c99d1a421e54557835f05b6432c17187530eb20b1c164863501a237bc1ed91430aae2a7c5ac8e430ac23f544778f8f0d1a21ba0f8c1b902b30824555868102b20a1c5568209061607442518765128a30744a787e10dae252c5ef8ebf1ec607c2143caab0412074418585bf0bf22414557872d0f2a0d7c145888d111221c45c990f505b5056655582b304121a040e8830b0b7e223c4958873183a24b45ef89450e6e2b1c14384ab0dae2ab43c787950c621eec1af8aaf05161ba41c581591c0d24ae4478aab04121a040e8830b041216fc25586d716ee24ac3e58ebf0f2a0d7c0f8d17903e12dde15981d1061608242df873709561b5c6448aad0eca252c5ef8ebf050e35cc0f8c99d05160b8c8bd815503e22ddc2b24c898f1e1e5431887bb06be) (ReplayFast.packedGroup 6 0xfc42578ff114f2052c5518339048a2e0c54f42438936255a032c5fb0aba12fc144403580ba2a9426c8a57061e0ac45348065196225144a18c1d172637bc2538a9f18964f8c3f6885b0c12137435785eb261a1b6c7588035058e072c402911f048500d6032805d154a136452b8cb1128617ac4cc8945172637bc2538a9f27c618241878bb709122a4c1fd84dd0cd6312c3f6894b164a2e7c60c83c1106e0b243e4803507720eec53c810b0c6a2d7416b8c88878326641e088b30f922a1c4ed80ac8913244c16484888bd71374357805d154a129c54f806509b2295c6588943172625347078945183a26643d08df90bd619ac304830f058e00c40e5911f20be21fc254891e8bd7079c26c8a571962250c5c9805d00ca129c54f93e3189637bc1c08c3d05fe082419344dd894e2a7c03284d914ae32c44a18b931a022a82253c0650d162a4c2f5838900ba2a9426c8a571962250c5c98def128a30745cf830f1332137484e893d15f2430c3e387d5094e205406c80df02011376032805d154a136452b8cb112862e4c345879d152617ac1c48def129a383c5f28945183a266454382510ebe2c2c30f861d154213740568d890de6230447487ed1016208c03180610fe5208e27885fb06e6173a405c30f20c21f24369803120be1fca345ca2d0ab601942f5838900ba2a9426c8a571962250c5c98def129a383c60a8945183a0c3c4cc819f18461fb43ea88150d1635343388fa302091a2e26c8a5700ba2a946588945183a253460a806512862e4c6f785eb0ab60e24707819f18461f5440a868b0f8e23a46d7900f0b9d1a2e1b68d0924560412338cd4d112604141b5922a8c5b1d7c585861f0c3a333c08592bb060d17ae03284d914ae2fdc65844d980ba2a94516831b16fa2e4c26c8381056229a45f6862d17520e041588a6917da0b4457983750bd60c1c18f8e7f0536081c33891d1045a09443af462d89b20e041588a6917da0b4457983750bd60c7c316867191ca45c2316c37523a243e412880951d2a04343af862d0af608b45a6462da3a243e412889408bd70bbc18091d1030643e226cc7a100c9028602e80a115490ac6032805d154a0ac41848319148641dc02e8aa50ec601745528d472382227a050c7631a8e199c0508a9e85630174552907900c9073e255846282eb0174552831b0d161dac4a787e1129a383c0cf805d154a26640e7406580ba2a945168db9129e1f844a68e0f182a067c18d806514ae2a9c26c835f06ea0edc1d88a69050a0e041c28ca515463cf41588a43063e0c0407c817502351366553805d154a13646aa824489b301745528a2d0f2a111e2df8dfc805f1d54316802e875715944ee880b16ed08660cb8cb50761012e7d485ff00960eac10c43999bc20232128c25101d90b560cf81cfa56a3cf41af883d1d19071e3d68ff106ea431c59088fb11ca45c487c809f170901965538447154e01943578f6b025e29a43de8287072e174426c87b283631e5405fc355049a324a032caa1025e29a4553806514f222140978a69072e0b5402e8aa5061e2b2c4a787e112962c943388aa11332208c0e386db102605cc05f8757058e0b2439f86410c7e079c48991b5152502fe02e8aa5025e29a492e849706ee251460e8aa1061e266416d80bf150e06c464981ce817f09b44a28c1d12863c7c2318609039602fa0e3c12f14d22a8416a88231d62071c3dc82d500ba2a941878acb128a307416d826d0ce22c9c0978a6924ba125c4a68e0f12862f94550899907322a4c68b8fe520be15940e587cc87330174552812f14d2497418789990fca0e64129878d0d8a1b0c85a83d70c0e2a1c05688371f2a141c4f683530fdd071e02e8aa5025e29a492e830f1596253c3f0894d1c1e250c5f2894b164a24b44a28b9f0ce226643ab8759058e0b2439f8b0d0f661e3447687e50bd642d41298a8706824f6c64f89d50dae334452181c710ea17e486648ed93322a4c2ae8cd1032e244a411c05d154a0c3c565894f0fc22534707894b164a19c40978a6913321e542df882306aa09346498a871f4623b43ab82c70e7e19e454988c916e2244a476c05d154a04bc534835504a60c3c4764823825e2c2453442d5954204bc534835f10460b54584c09f10250b561af805d154a04bc53487950b7e0c3c5658945173e0d54129824d19262a1c16a88ed91da1b0430392390f721f9454948ed825e29a4738809d1641208e097839714d102fe458883680cb0174552830f154e1d9c4a68e0f00ca0d7c6aa88231af62a8a032c05d154a0c3c3b3894d1c1e2a8455380bf00ca12ac7a340bf80ba2a941878767129e1f844a68e0f141e06741c08b0918022a8a032c05d154a2a840978a69154e266403280bf110b2a8c33bc7010f7a3802032c05d154a0c3c3b3894f0fc2252c4968677025e29a45538999150e2ef43de8aa309de01943a582b1288e05e437386e50721019603288ed0b9e376a3efc2c90f99111e3d68a9e817f0f94304866b213e13bc63c8945129607440e981cb115e1f7c22380bf112622120d8c1b101d91afe31186210d7e13542698bd306b5217e31086c08f530274360478b8ce22a8a33cd0c7161a094c3f244dd954233bc4a8879c84a301745528b590a0206c455084dd154e19e44a182508cf32e4c5f28d01264a158454f83810a1f03e472c44dd89ba)) (q (ReplayFast.packedGroup 6 0x27ec1c080f905ea25242ac8a848d173654454467b83724cc417a8035037200b4074878109ba1e744b28c951742180621282f48ab306e401680e9006a141429487810ab21a5c291860106462f3407c81ab167a198652a8133198918060dc802d009e4cb42f5c5c1135e25944b48c9517de383c6c683db178d148e34b86290a45156629481b901d200d42ac8629143606e401a8505128e382a2acc1b9005a03a419480350a0a1e0499681ab135e31b44b2896313b232545f788bf0b8236346df859b0b2e0f847758a5089bb2aa40dc9182867b065c1c583b080e32ef406482ad0372200c3b082b127460ffc07484d9067a1e5492e835f12d61f842f7803503760d3417f83090ee20c8c1e091af0d02156436583f100e1136600e85191ada0f3404d855687ff032415681b910061d841588bbd2746258c45f85ef0e3e03a42df878d0bba176c12480ed1ada18941e983d707fe315457884df09f6160c4e543ff806a048c2cd850b26590ab60dc87bb175503962df879506be12ac3b0890505621e040dc80e9138e137403880e50dc61ba43758fcf14f62a542e286d70a16136470383ff1bde17ac4b240e589561e043ce89651b9a1714072898d14a229dc53d89ed0c12142c5f18839218a0b243f740e58f021e744b28967125a2fbc29484ef0e6e039452c8a95055a142c6e890610bd503963ce8967125a13bc39b944712d61f844b28dcd10e22f5c52a89951db6088415684630efa214c3ee88450f8e20340f7838b000a0b1c0e58ea901ca0b822f5c99d17de43142b0868d145d136637186e9133a29ec2e285c309de3a2446c8bef125a23d443940718ec20ac43c081b90b1a269452e8a7f1466282455587dd09b22a6422683df0a16390403888d5051e430c1888c3c89bb276c28a91390be6329a26cc3fb1ebe4a1c54c44a78cce1ddc3ba83230b06322a1e0c9f701360cf63128d6c8667051c53842b185ea2aea075c2cd0da61e241b2833301d5091623a8471140103ae4a288bf018f03ac063412f8c161b4c4a787e1128a22fc4a1819f07620d940638927106e0ccc16680eb8f9a11d42cf40c78da2159202ec76712862e4c013872b03a6072c0e88a3b00ba250c5c980c7106e1824557945b18f9031e4a787e112862e4c4a28c1d0a0a249c288851310ce1f243e8880d018e29cc1b0806905ba067c0ce80e4818f31f43ce8baf28b501764a18b93128a2c4c0fe8695018631f4477879d07024fe436d860b0de6197c46d861f0c3a142c49383070faa042c7b68a66806f324c075403580ba2a9401a803714ae32c44a28c1d039e04bc53487530ea2266419c80c70f860914158833d177a2a1a19ec1cb12ea27e2158c05d154a073c3e180350ea600dc52b8cb1128a30741878df0818f017455280350ea600dc52b8cb1128a307419c812f14d20ac424b925d0f2a16fc02e80c715490ce6187911e85631cac02e8aa5006a00dc52b830f1962251460e894d1c1e073c55382830efe266448f42838ea60db482f82dc84a3247c36c8a0f033a24741c583891fc202120e7c03714ae04bc53481cf15461ef414386770055073e365805d154a1e6401b8a571962253c3f0894d1c1e251460e830f025e00d43a98999112e27b41b6819d05ba0edc0ae87350c0105d680785ff08c605741b682dc82c7074406a82db02b627b2060c5fb06e6073a050c35f24ba0edc24b819d08c500de0508037154502866528162806f28b402e8aa5006e290c18c8767129e1f840b180a102ea3cf4534835f22e22394863403782c6028402e8aa5006e2a1c01a87530e9e26643d693c9063e2a7c0e182ef0cd60dd46a3887f07ce29a413789451296253c1f08ed3164a1ef455186d704a20e0419e838506020bfc07c81e71b3a06cc060886484a301745528cdd00ba2a940b187ad153e02846a3894f0fc20c7c177835f19320ec20b1c03500ba2a9436f8ca110ad031e6d78a2c814301745528037150e00d43a880d1018e1b7c1ba88570b7e2ecc29a8319173e290c4a280a0818f03440b185bf00ba2a9401b80350f5a28b48e8831b033e36e44a68c15023603e4141875f018e290c12881c7860602948c440c7863e2eb40e381f507aa031a141c0d100ba2a94516831b033e36e44a68c15023603e44a787e102c616fc141831f14060c02141c0d100ba2a94516831b033e00dc6dc894d182a046c07c91d10f5a058c2df8a4313ae0946173879316421ef453481751545071e64f8301072e19ec1378717251d058e02e8aa5006e2a1c01a87510a6a2e7c4a287ad194a1d8c3c58a9e806f00d4128803702c6071c19c4163806e0ac464980350dbe2ce4265824d02c500de1588c9304be176c7ac85dd0b7e094401a87510e9e0174552899907822a9c36f8b39006e45c473c845f049a1f0c17781c303ba061400d882f0612290c381861b20661a143628a9f1296250c4a6848f17be2c945f28e0f0d7e0a0c0328a9287830f040e38a6887833fc455182b10bb63d646498a2d02ea540452142b184a200d402e8aa505622a4c516831b033e1d9c4a2894f18321f841e085570aa60f6c2be8a7920e2014442b87950d061b7c137835f10823fc40a583b715462a7c35282a90e5e0acc6868a4287830944330803510ae09ba158c251006a0ac442b83398cc209ba158c05d154a094401a855707b6215ca7a86df04de) (q (ReplayFast.packedGroup 6 0x3c01984cd00f607cc3dd83970f6605c4587813483e7156417a41718f76174203dc4cd1a31005e2668d1501d206e401a8a8d1466304c52e400f899a00cc68a80e90372005c01a800f00f605c4113823708f60bd40f98a8d146629744108a9883e7013c219826513222a240f989651bf509962e082651f9e1b8c38542658f021e7461b825a846f005c0748b17009e10cc2668d15037200d41c0839705ea1e043d0896512d2325440f8e0f0d3e047411b846d03e6096e2f585c11a1508de371846c844f03a40dc84cd006a08dc1c08397044e0bd4053808f04b63d7a11bc1b9002e03a4266847b05ea08dc723825b8dc61d1211bc035014e1e040d580f9060e079c7238cd90e8905c626680330cb201ec00781b9002e1b6c12d820702e2089c18387870d7616143af953b019650f48f942278372005c64584cd1a2a00d41c0839705ea1e94053896512ce023c5f7892d1ebe4ee4212822682e3005c26680330cb201ec12d8207001e013c11b81710ebe0e5467b801309a211ac23383cb019613fc874918884b70e4c13242378c42005c007804f00661b6c266865900f606e401a820702e20e041ca839719ee004c17a84d10f4a119c4b2896b07b613fc64a87e10f2a0d7c4db89de82e30c1c2668265002e003c027807b006606e45d48787292e0d5c35d846124ba1d7c065856f07960fac829943d0ee2174203dc00f099a00cc68a80e9006a2c2c30d852700f601ac17a85ef0f0205c411b86db04b603e40d58b3d0cc22a1212dc00f1616186c26680330a4e01ec03585ef05ea05c411b8713002e013c0dc8301060e196c22987710f1e1e4492e84b5096e488a11bd17f0cba320c20d813d01960d5c0c78379034501ae30d871100d505c62668d1501d206e400b8035014e03d40b88e470b82519a0b8d3d30bf62ee42778a51198a2e6207ac781037223d44788bef17263a243ce80cd87f627a2053ca99150a04cc7028a7680f7186c007839500f6232a007c033046e2c2c05386970c36133468a80e9002e00d42c28acd0ef2033400782f50f021e4431586db0ca239a40d540cd899a345401a8381072a0e4c1cb82f700260bd43898c7d1c6a25fa053c0170d2e1334293861b1a2a03a40dc80350f761dbc17a85ef0f02096c18183010ca2194c1c08395168e47ac07a80a718fa258c45f80cd1d2201e2066c07506f213ec26f846f07aa165c06685bf02e1096e30d80cb07aa03e43c08acd1c6e06aa11bc4cd006634540748017006a08dc311825b0f761dbc17a89d708c203e41c08949150a04cc663425b846e1884311875d002e03a4266878f0b7e15b412d946106a20d5c1bc82be86a303e401984cd1a2a03a401a8381072e0bd44a48cc715090afe3c784cd0bbe12d43c8835f002e08dc3ae86230c4203a40dc856d04b603e427f85bf009e00cc30386a90cce345401a878708c21aec3b987b308ca0bd41fd82bf111a23d44ef8b791a150afe0dc8c95103e373434f950d180618fa12dc78f019e059c3c885df069e0d445a283070d8a099410342378372005c3548433099a00cc68a80e9006a1d7c29382bf23120c243b9876f188e08dc1c0839705ea1e043d08965192a1a7c12d846d97422a3215fc4cd0066149c0dc80170d52032c1e883cb057e11843b992890ede47cc232878f012a1952230c017099a1e1c17f8253040d0afe26680330a4e032c1ca91f284b710940f9ca3f14a62a140e8889c81ef14147988a51198a289a019c55b0372005c266803501ee10cc2918033100600b458082ad05ea07cc0d293310b821374282879d12ca258c64a8dcd107222fc61890a50b2e02f43408c5309860efc4b741f381ee148c01982ad0b02005c2668eef18ee1d7c75e8625127e17d41e684cf248d00ce07b85810a4613340f9875f0be6188463b810b284e10740198093072a04f42364033806617d43dd8f8a83e706e45978eef04aa3ac493281f304ca344439340f781ee03a40dc84cd006a200c12d82ad05ea4e8c4b28969192a383c15f83df8b824cc215fcb2d27a5096e0dc84cd07bd03de07485210ebe005c2668b0b0e3e17cc31082bf0ee2042c3c8825b06f22d1407b80cf069e0d4418391850d890f7e2b382f50ab24cc215fc5f30c42306a00bc32320fe06e407480170f1e0f7c3b682bf1cca01443ca845d86ee269c83642bf8e5e1e2c5d480f9002e1b642668d110cf61e3c1ef876d0dbe03a40dc907f064600d43c9838101563a4c1ab82bf20da497422e84610eea4a6c0198483007d1e4e17a89491532180454a478b8e5e005c36c8d11099a19ec3c783df0eda03a40dc907f06460c041ca8e290eeb1e541bb925d134e41b4279847f08ba4a6a397c58507bf005c36c8d110dbe133433d82f501d206e4191877b12da199c38f872f01f206e401a85c117921dd41c082ff03ce1e2c50483de8f1717043c08f310dc606ac53b47758b821e043d089491b511cbe01a8781064635f418081e707021e844b28c950b822e840438bc88e3f03a4290875f0be61884085946b284d1b7e36c80e914a6133417a81b9151a2a2437180350f021e744b48e0f06461b7c73282b719e228a236fc1b9151a2a2437180350f021e744b587e112d2383c4b28bef13220c8c5428b63035628a407c80fd033e0c340cd8301201e17fc1c08a188db30c8c266803515c618a40fe9409179a) (ReplayFast.packedGroup 6 0x2f544b48e0f110e019c07f81b924ee1eec007814705ea1e0c19289db17aa25945f781fb12d2383c02886e3036a51cc04390d700a603a40f385bf03ca42fc49580ed12122c74046803f1bca47fc3b68f5300e107ee0dc8c09159e11320dac6e317aa25944b48bd71c1e044a07fc06703720c84354952f05821dec2a081e5036a0bc2066c5e71025029e0ce8af680cf029c07f81fb0d3206e401680cd00ce096c3dd80a701fe07ec36d81b9005a186c82480cd0d32019c12d876d0ede0cbc01a800f028e0bd43c194670b82141407488f511e6325445f85350b2e034423782f10f7e1b220fdc6db037200b430d904913d2197c0fd852e84ef0bd401a800f028e0a9c4b48e0f04ee170415c8b9884ef09dc54642bf95da170c2ce40ff814e033407f80a70a7a019e0dc80a71c4229fc54683e500ce322c524832f006a170415f88d6865f349c06442bf9466003c0a388cd11a22e7c45788250fc223cc7c6819509ca1f5a13bca7508aa28fa07fc0a71c4203fc13b81b9128d09de29e80a681ff029c29e80a71c4203fc00781471a4e00d412d87bb05ea519c2e08c4d01d1096e0538d27006a38849b98e6d28cd03fe05380cd81e237b2053c1b90ec2029c15887bb07c6019c99640a780ce029c52081b91532003c0a38387064228ac6d58331249a00d444488911726383c3d1802d0c3635b40998d2e814f003c19280ff0f76332403380cd0d3206e459f932d0c36029c2348034819b06e4a5b80510d3209da033c55b057e06e41a08035001e019c54685c117720c846d588f5192a35bc46b80d10d2e096c4cd4067857e003c0a3832f0d2e019c514832127ee1eec17a8cc90f5e28fa033c32f0d2e003c0668067009e096e3bb87bb199103361a080350d2e156c15f8d150ec203346d382b0819b170434b81b90ab6278407a825b019a1572197c55b057e003c0a38341006a1e242c2917328ce170407488f511e623f464a88bf0fc24c44852873107ca0cbc51e434f8c0617fc2e0949c86830c84198c51b120d0afe49982bf0c36156c6d58b1c857f156c15f80f918762e7215fc0350ec23b2c5f7896506623b3c01689af057e0ac2198c55b17390bde3e085a28583266c6089188857f1a64325879e855b003c2a2422184fa1eec110427d808209663dd8237801e2d7a110c1b90d523da20f1c3210f76078a0f9c35f22c507860dc8aab03e6088452c81e111ea221a110ca45001e051c1b08f3d145d07ce007888d10e252640f0c7cb103e29ec52281b9064228bc5cd8317033e011c68e41d7880e023a0dbc1b704b103a62fd85ff09de2fea038c5470aae160ca50401794a2088451c400f801e005c64080c9002f005c00787bb1779005e00780e9002e04e40eb879501d2003c00b813903ae01c411b8d6d0c3a00d40dc89c7005a0bd43c081e1265a06ac07c81f301a22c5c4d7896b0fc22594438835f06ee46bc01b8b8f1b5a3dba11bc00f002e03a409c81d7006a06e44e3802d05ea1e040f0932d035603e47858583171e43a417a878106020e043ca835f1e5107ce0078d6d01da151c06792630ee21e541a7830083af06e4074800f002e271c01681e1265a324c12f85bf05ea00d41948b1703ad078600780711ada005c30e89c701da15fc0858b430aee3af481041d78a161e044d789691136165c2cd8e0f12ca207c0d5811d0bfe17ec0a78f03093203966028462802f01c401a82f50f02003c072857f03ae2ef400b85bf0f1a324c1268e9306b60e0409187a112c625a445f8e0f0b36142c68540178f2a003c072857f00e207cc0eb89db085e2ef43b6877100a217bc07681b905ea49740f0918901f22ea401f939f002e3b4400985570db611fc25984de83c303a40dc907f08b9075e0078d6d01d218941ff8bbb09b1039600780711ada03b40eb80f101ca18941ff92f881cb003c0eb83230ef6199c07885ef00e207cc6b6803505ea1e0407281e10bb6303456b41e1801e276c191877b0cce41fc0f98d6d0c0e03b407481b90aa615449cf8795066235f41af8381069a079c3d094a112ca25a436d8dcd1c1e19046618f29145d075e03881f3001e03b407481b9006a0bd43c081e1107e2c5c11b89db03ae1c7c64985ef0aa603940689009273e3b443ca833106be0e043d0896512d221c47078cc31b5a3b7a11bc00f1ada03b40748625079a31c41ff855083e7003c6b680ed01d206e4942858303c200dc03981d7139618920ebc377049a09f442482c080e307cc0078249037200d417a878100e2271c30f933d005a145411b8b8103ae28cc3ce81e5033e25a43b7940a83af075c3c74237801e01c430f89c703e606e434b885127ae0e4c96983412819075e84682f50f022e043b781d7060501c60f9800f00e203c419181e480e307cc07481b9046e492c1e282ad00e21ae2156c379069e127c183426584664e8a038c1f301d201c43118613249613a2038c0e9037200d417a8781274625ac3f0823706be0de4038835d0702478c754830b1e8a28ca038c00f037e25dc0384237801e089e124879483e706e401a81e7040606f40dd81f5160e05c40dc82f50f02483466c937682e306e434040898a2a276ca12407b89be004a019c96512d22fbc7078ecb1a15005e01a8781167a06ac5208a7701122a62007c00f03724cc4019800f002e133401a807b055a0bd421284dc80f7)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x33140748a2080d700cc1508035001e06e41158b17150a28a40438a3e808b005c07a81b9151a01143dd86cb07c62a2a022c01701ea2a140358a75132206e454682b701a600cc007814705ea3bd480d896512ce25a4456892d1c1e045480f8c17008a19fc36a8ffd13dd03d603580170b0a1cec0dc8033001e051c01f8041039e1eec1f185c104564cb42b18ad880d701ac01a804101922b8c01f406b801e051c06980170ec201ac2df85c114520d840898d11056101ae00b869701a606e400781470ec201ac5468a2906c2067c08985ff056223f43258f8280d7005c2c68d15001e051c3c4869701a60b140dc803300d61eec17a8337198e0e1c07a87a1011e234c9df8a1c80d7005c2c68d15001e051c34b80d3006650a458b806b02730b1451580df021f0d845d1406b801e00cc0dc822b0b1a34540078147058a1d840198b171fbe06e46628c57021e223447a8b6b15ba3e6490782b1070601ac3fb86cf1461043e16287f481a7005c019827d0066295400b8a53001e051c17a901b06ce25944b48bef1c1e3e6c07c8bd1054200d42e08aea802f06e40198017250a019c08780d314aa2974528867309de04e417a8fcf18b104e601981b914ba13bc52a8041141a3dcc62140d3821e005c0339285064608240dc8033001e051c3b080d31466541c53f8a991ebe067c08982b10082073c8fe81930a1638c43dd8c4311aa23643bb84e5164a199c30a88ce82271e0c1c38f2881a7003c0a382c5021e005c03392850646014409c8041039e1eec3bb866701a628ac4ca811314ee3b6c1868361033e23d447e88711b9a1f8491582db20463e641db81c303960e041c182a9044a300c4f281e70c85034e3c482c50a1605c4513898d061a064c61a83611a2e182436a86d713da034c46d892f09361fbc486840f03da1fb20b8c50b0f1238c444c86091be904e6087801700ce4a14007814705ea1e0c0dc81b5207a289a087c01700ce06e40198aab14b2003c0a382c5002e4a140dc80330ec2019c4ce8a9514f628bc44380ff06c213bc186819f11ea23dc47e82b117f22e5c43888ad125a1f843dd850b186a4d8c25383811b620b6c36a86330532273207fc00f028e1e0c517945b208d00b64ae82be802f00fc016803301fe288c0cf81b914ba28e400b8a590cea261458b800f028e01040e78a0d186a53fc087888d11221f2c5f78dcd1c1e2d8c4bd8e890ac2403c20680fb139210e457f410f856607cc4ad40ff805a00cc58b80170372003c0a382c506c2043c02081cf01fe1e242858981148a2884524819f032618246fa8839125e30d4707888d081e403c3ff410f8372003c0a382f520363c9c5b540ff805a00cc58b80170372003c0a38041039e1e2428580e9010e2e2a074cef7145d021e285800f028e0d84019819f1e7a064c6198c35111a22443e5887117de383ca4c8b631d1205c4807840d0ac203ec4f5843918d500b60dc8033001e051c52a8a2b14822b5454c4017807e55040168033002e1d74076864d03ca1dbc3c78b371926529c0e04017802e1eec1f140178f76005a016c7bb002a16f400bc78f0b7e06e40168033002e003c0a381b9128e28cc524819f12c232b42ff4017947229445118a5d0cc6005a033c033027100fe1568033810e03a407880330372032401a83df006606e49988087006606e4064803500ce00fc074807116021eec6b886671036070c2828dc1092101c6078807081d306e4019806701d2003c40182f5273a25a4707896517de00fc064803509224cb4718888681d3021c01f83250f761de493b8584814b01040e740878372019c00780a50f760bd45a88033019200d405287bb010e00fc03381b9107e03a2052c03f00ce06e45684087806606e401680c9007e019c0438c290b0a078c13b408783721eec13b403f807e019c01984dc807f019c0198b011006003c0a38087006a00fc29485c10a0a06e4016832101fe071c0b88d9b034a029485f81e5070206240f18dd707420bd413f8bd522ea25944b182cd1c96240c45f8c63214a165c09483bf09862b6a07fc1b9006a1704019880300ce003ca1487bb05ea2f544b48e0f0c022ee2043c033019100fe01f80870b0630a45ba86670d3a1eec074c033005a0c842c680671602200c00782f517aa25946e686410c7e079c1fd8b55217e37940c485f5250e043c160408780662a2c0dc932e807f0c84019880300ce003c0a394b72852399454587bb150a06e417a91b9035625cc5468387010e03e431c953c806706e4019832100ce00fc03887bb0ef213242c24071854200d4007814705ea01c43c485c114522a341c3819f12420d3a038c2a1006a0bd400781470f1201c45ea896512d2325470780e911ad01c6546949d09f100ce190800f028e019c01f82a1006a1e240dc80711a2a03fca1487bb05ea2f544b28c951b9a00cc07c8bad17c2079c0fc83a1030a07143af929701a207ec29a8a8919b22a320fdc0350b822a243fc8a8c838b1d747d781dd1a362c1a019c96517de3b2c099803281ff0a8432c81c480e300fc03383210372003c73281e3038e54bc086853b1b3500fe033800f007e52dc2c180ff064230a45ba807105821a743ae81e5037607fc3618bff17c2043c3dd943c81ff1454038c03f296e019ca97403f80ce00fc0788f18807f003c0a392770f760bd43c181b900ce) (ReplayFast.packedGroup 6 0xd9406387590a260d2c11e8245057d031e527836506c622fc0528a5b0f0a29644c2806d07e60b340634191870a04a43c28347068a0ebc1d88261047a1d641668191018d16163089179262d160e30886ef170d127e285849e8aff13bc39b857f080a15e22c0c5c5137915fe2779447219a111422084a91de230022bcc4ef0c063d24053456d8ece078a228c6930ada0c0c17f85450c3a1144a9b456d8c3e080c0cc45678d062b022b1c78513e1000e16380028ab30f148d7454784de504a07aceb101e9093e3de824e88cf1e14233454585f22d5a2a0c58d0be914f62c685de8033163400c453b8b1a31ba00dc58d0035124e2c68492891f163424744958b1a12520a4c58d029114be2c685ee806b16ec01a45278b6e00d20a1c1430069148e2ec80348a43169401a413b827600d20a0c141006914762d680348a3716a401a45198b4e00d228bc5d30069120624080348a1b175c01a44ff8bca00d2245c48b006913ee2f0803488fb11f401a448d891a00d2242c485006913a6594803489bb147401a44d98a2e00d2266c7810af1007e334801e8007000c49b44b78f0222a2253c77f13e5127e219864e890709bc9ce419383260cca23dc7810d1511b628289d887f31ef41fc44698a32272a233c5050b8d0c7618e8c8e88c31f0461043c9804a1f6a1ddc3bb07910006000868c88bf1e046f7445d8052277222ac07708bd114e9ba82b083ef14540fb44238c42108a226c51516b5109e34d85f6884b1874970441b8e1214321ffc31f12010e7e34d839e813b095404e43f78bb642d21f5c3f705610f9646f80ec87c7279c0f443dfa32a078a1e5d45305610f16940823687873adc15843c192aa09da1b8c5b500690d662dc803485771a540928beb07a60aea1a8c61f040a18741a0434f833e0c6c96386028683042c183400f801e3f8a19bc00f0cc90cc600787f0828b003c0a2432f801e2bba193c00f16450c9600789388073003c01c4323801e40b2190c00f0f6d0bd600790ee85d7003ca5442c1801e52d215cc00f1c9d0ade00793ac855b003ca4042a7801e4d32150c00f26710a660078ccc8517003c651427d801e0c9a13cc00f149509de00789a884b7003c3e14259801e161a11bc00f156508ae0078ab68443003c5404217801e16220fdc00f153507ce007858a83d3003c54741e3801e297a0f0c00f1469073e0078aac838f003c35241c5801e1ab20dcc00f0d4d06d600786aa8357003c55f4193976e29aa0b8c61b169905be6f788ef0f8d051e765850b01723f6441d889b0b3504f63a5891e827303b4046892b03d21552072c0e5025902a6054865c822b1f94777918f0f71044e080840d0fa2205a087c41d10560c1a020cd550f7a1e3c08786770e0201040b7837f04f209d41fc86c30c42326c362410f8f7a19dc3808b730f221e3c7ac87b30962480207fc6831a6103de164824481eb1ea436140f180b22492074c7810b3d034e299853501ba2772064c0bd08ea11c410b40bb801e26a45388ab30256049c12240b7a29e01dc51b844729e9021e1b892fa80e314543af8067019e050c09e801307260c1c10285f5226615d2033c1bd24ca0c1a022c767056100fe00780b6806719b468f40179bba00d2007c033001e051c00b80450b0225b41b3803f0a52019c150803304b1011601f852900ce0a8401a85c1001e051c3c4801700661d8403881e1008a03dc11082b0808b00fc294807100ce00cc58b82a1006a170428281b9001e01140a34071807e005c2948067054206e4019825900e101ae1e187b080cf005c01f85290a4618a40dc8033001e051c0338b8d001e051c01981b9007e005c31485290a46019c58b82c51fbe01ac5108a2706c2372c3aa860d0c1e1b5436b87db132501ae0078147058a005c019803f0a52148c2908629162e037c0358087006a14142e0810e810f02ec064406b802e00cc01f85290a46148403580350192186c59d8e9f084e0bac9da406b9cee00fa033ca5d058a4152022ca3314ba541c06f82c5174500fe00b8033001e051c01f804500ce294c54482c506c218a458b8bc52869019e00b806705ee011401f8033001e051c52c8361145e067c186806b0516309ca4c4067808a00fc00b800f05ea019ca2d8033001e4d8c446887101e25262033c0170372019c0278359128e14545854045807e06e4019800f15562a34033804528ca0bd2022c0170f821c74691403f807e0114035c0f1002d011602287bb006601140208236808b00fc00b8033001e051c17a80f114a640f4514403f8066003c0a38367007e10cc31b80170066088201fc045002e03c401f801701e218dc28a857f00661eec26487790f1e17741e0855507b601ac0dc8033001e51f40a3406b837200cc007814700d61b2c470406ba152478a022c017037200cc0078a8d14ea16044b693c50f7613247354017802e003c0a38045054200d43c48d1501a60b1403582f5203603fc4b28609107101ae00b80450542345401a80d3001e051c0358a2b150a04cc186813880d7003c0a380d306c2005c02282a1006a1e2468a82c5037201ac5468991151228a4502819f061a064c3ad8835107219a443b87e1164a23d416e873f0dae0552035c01701a60114035800f028e0a8401a87891a2a0b142e08cc50f7628bca1489ba80d7003c0a382a1006a1e2468a806b0b82)) (q (ReplayFast.packedGroup 6 0xdcc86689ed1faa282a0abce891d96139c276841311461f2424d80af1fb206742e2815702c10f7e3c28cd2865701540878a5106de0cac0f1436f83c653545d88055021e294403681e3014a0dbc52d8fd10f0a236c2858a55132e2d921b7c055021e29440f194d5014a186c38893070ada197452a894307f616c2080c4bf0a16104c45188a7116e20640808fd90b3616643c2849908f1043e0f194d50d460dbc52e923d0bf6138402a836f14ba1c1c052810f14b61e1403681e329aa39143de8bd90e863f446d286670bfa1f9452a436f821e4762155c5c30b01098636786cd033a1c8424d86e0821f01040f194d514ba015430d86af0c6e261405287d90b82294c03e897714a901f6344876b129a383c60081970fb216fc2778373014a3d244a787e112862f944a5892d0f323a2420189cd0dfa0a44318406d80da1d640f194d500aa18dc052856d128a250c4a68b9f021e2f94707807d14a2098452992950b8214cc1f080b305564c1c195c69b16c90aae2e081e3252a295446481111f2a104c071880f114d098602a81e329aa15b408787110c36250c5f280a50ebe2d640768e8901af0fec6b4407d81ae0f7c02a81e329aa15b44a2810f0c36253c3f0894d1c1e250c5f2894b125a2e7c52e806d130a029458a84ef14a61d7c5ac80ed1d9606942bc90610b1602e43f7807d05221cda087d1e301af1d643a981e329aa2614052804114b615b44a28943129a22fc70780d714a64a542e080b3185a36bc2cb859b1f2a038c23a8807180a1fbc1f9812c81af01540f194d50ada253c3f0894317ca01b405287bd24b62f643c88a4f06c6093c1c0835f059a295451c83af13463dfc76580a7855621ba036c055097601b452e87bd10562f62036c0a503c65354563894512862f9445f872b01061d643a98055130a478c36a86d70c36052c23785970b3e17142e080bd13da294c602875f025a2d64165802d08123a2202ac1e3130a029452c866b00da010452e8589158e25144a588bf164a01543a980d714a2029c37286d50dae4c3462981af021e130c205802d149d029e053805500da010452e81e30b122b1c4a787e112962c944968945117e296433594ff130a029436a86d704c2067424d86911106065c0ce87590ea61fb4432873f0e6e0dbc2fc91e684c301b40208a5d0dae1b5402a81e30b122b1c4a787e1128a2e7c4c280a5076a0edc1c0832b06be293c4408e930b8a056c3ca8e511926294a053c06d008229744c286d50e6a029c036804114ba078c2c48a07158d035e036804114ba078c2c48ac7129a383c4a588af125a29643358985014a15fc37280c78dce162a02ac06d008229740f18589158e250c5f28945173e296405280c7162a38c45298a55011201b40208a5d03c61624563894317ca029452c80c71c6229544a28b9f162a294c4c2866b129622bc496894d1c1e15fc37386e509de09841fd84eb088a13bc6008373032e1b5c02a40c7818e035c07c8587014a1e2452781e30b12296498681e70b41161e036804114ba078c2c48ac7129e1f844a68e0f14b226140c0817702fe08420c0c6e70dca1f1c36b872d0181035e52880a5018e1e24527875100da010452e81e30b122b1c4a68e0f12862f944a58b25128a22fc3578a590cd653fc3cc8ecb14aa035c62986450dca10e452992950b82388c1f083e7185a21943da8bfd116e2b245e740d7814a1e245278a51021e1d442c4806d0082297452c81e3130a295402c843914a50166563894d1c1e252c592866b252a170471183e1185a104402c88a101ae27b2087c06d008229740f18589158e25347078a59014a12ec2078cfd14aa043c52985c1277d043e1fb858c818f01b40208a5d03c61624563894d1c1e251452c94ff014a236c13885050a16294c52a810f03020fec0638a5117ce15f470985ed190a50ac12340598822228c45387c903da016221ccbe707ee168a0c0c0a50a1629542828a530a2601b40208a5d03c61624563894d1c1e252c592894f14b219aca7f898518a61914372858b14a22f9c1fb85870872060452785a399fa163692e81b0887301b40208a5d14b2078c3358589158e252c5928c530dca1b6c62789850872233c0d282468b0f314c37285868b1730042c3c197033a01ba123c0a517ce0fdc2be882b006e1ee43f29443048e3194247410f814a53fc0f1806d008229742c48ac7128a236c2858a550a0a294c2898a59129a383c4a58b250cd603e413083fb18a6313c32286e503ce161c0878c0114a1161e0cb8287833e21ba130cb5d14a2031e6ab8a2280db02948f1806d0a16161a036c0c703c6296433585890eca25347078945117e478c52d806d0dde1bc43f680a50f0a261436886d30d62126c1308a4f024e167a130c9850936496c52988931ea101b60f18a590cd616243b2894514b60294036894d1c1e252c59291e30f7a1cac1308985261a314c0d786d10da6162c527828724b629545298f95241e103c121458b92962c944a288bf03c629643358985014a0b341b18a551bd62f8c50040c783c6296433585890eca253470780a523c6031c92d8c2d14a51626a6a81e284c3078c9e381e314b219ac8f1876512862f94130858794aa0d8e3de87331655098652c8e310149031e5278385014a04a452d878503c6296433589850eca25144a1894f10f622fc3f0819106c6) (ReplayFast.packedGroup 6 0x3d605285c10f7a3914008870718820634009841b099e08843a186870d2a09e2073c0a50a161ef436986d10d96182c13b82d11fe21e3c3c881e90b7e0dd419980dd11aa23cc4a285fb1f2a039c05382a681cf2c445b1824281bb1e1445f803b08ea165a006cb01014a1e640068995152a2a5c33587850da21b4c7f88d551a562a1409983751a8e388c533894507c200ea051c40d07c2150a01dc8bf11b64294165895c801b0034335862f145e3fc4690831b01462a22006c76312862f940738309014a3b2c74480dd01f20fec51783011c623fc43de8d5529ba20ac5138259001a3d64279803a81cf1d8c4a68e0f12862f9439580a501ba28bc5188e3116c63fc469086d10da628a42df8abd252903762238d2080b7029c580805900aa02940d5815700b6423428580e71296250c4a680dd164a2f9460a8e0f06120c7c7658e89023a1b2c36b86d51ac604bc5548a3102fe325c20683e881cf055c09f876a81bb2c04052894512862f9476580f918da0c044158397097609bc5f28e891d9622fc28586cb0dae1b5446d8aa914da02e420683f31bd626c4016405b80b2029c0d580a51466055c18d8d591bfa250c4a685c117ca305470780e680b3029c1b181ab00aa029402c827f073a4abc0358b0102ae016c36d82a3053e4a8c183919f061203e413780dd156226945198aab14de29240cf8e27261a1b4c4a2894d129e245c60a87e1023e08341da83b7070a0cb41b284310d6d03760ab812f0d96358c56389a1148e29b44a5894f056624b43f083b7107a1cda02dc06b02ae0e74957804f037209fc0d580a50f721ecca6e80dd060e15ac2b7857100b61d7c248876b128a252c4a68b9f164a3054707811d0b5603d44438583022a0f34606862500ee06fc0d0829c822b15442df8c9304be0a2206ec1ff1dde1d7c31283d7079a055ca6e81ab0ed6253470780dd0f2a16fc09785fe81bb3d643c684b9025e3a3a035c39d255e024c04b80a50e3250ac414875f0c42042c60d83070536467c362848f00ea12c40a4879505ce033a02cc363014e01543f281ab0ab602940758b0102ae01ac36d87230976136c26884d700b225dc8278e130922037464994f50f2a12e41af83db07de15343128bdd29ba2cc44a5894f164a1f842ac86cb23064ccc0978a490c82082c1db40dd8922055c58081ab00ee0deca7a814d0b7e152c59882f3128a252c4a681c318322f7c5928e0f173618fc0978635086a181202cd33102ae2c040d58763128a25344a78c19173e383c3f08b7b01ea10cc097813f197601645588a330da21704302929501ba090a02cc5050d962aa402c8b9081eb4cc458a849080d71f943dc882b00d603ac07a831f029a3d643c6837d134e05844bb904f038e014411792b307fe0c9c08a83c70c4905863f287b9105605840f58bdc82c31f94777875f0c4a0f4c1eb851f09be13cc0f9414d863e1e54a2882ef02da07640ee8eef1926085209fc3c5063604fa097cfc50d96043e0cf8a3281eb1ee441584bb161a09bc1c08157160206ac2ad80a50372013c07a94dd209e107499887630bd214144a784df22621f84279874b29ea16fc1148e231766053403993cb0166077c0d2845c81eb12440d58d631662253c3f0894d1c1e30545378a4914661f5c57a8f63032903ae3f280a5099203ac28a89db0be60e3c08580cf0cae15ec0c2882b072e1eac269814900e6261a075c4c9014a03ac38b88130f5646d40868301063e257c1038caf003a188c0dd86c7091e01d40d18019019903ae3f287b9161a20ac075875d1e4a3bbc360898f049611fc03c93cb29e903ae3dc882b0be61d7c310810b0af615d420e81f2814f03d402a80a5021e0e04415839d072e12ec137816102f2072415c8ab1134a2a64537850b0c161b4c36882bd14fe0e7c0a28a490ec644c418c8943129e0b3416580eb17ca1f840978f7f1d96029c1d742bd8c16142c8e08683128a250c89888bf17ca0fcc1668deb20c2091401642b9821e015407a86cb02f207241c080a50cfa42343b1894317ca3b2c07c8c3b1a650726415871b0f8210a20bcc82b073a055c0b0c24f0f7a0fe45b982bc821f03d4008810f02af08dc365822a821f015408780f502ae058430f8203267a0bfca0b821b23e21e5442b82e524e607020b0c05501ea055c294810f258600440a280a501da1d7c11a83090ed6250c4a68be5182a383c07381450ed6253460a811d129e1f8470786cb1f8a291c5188559201e32ec16a819b1101039e08e8ab1153228cc2858e890da61b440cf819b0efa180c64b880d048610ec07341578022043c961863726621e6469580a50b824cc40a28763129a383c4a18be5128a22fc5cf82b90a6a055c84681111d963a246bd85ff241e3e3c0cb810082af2a640888a32819707940658302821f1f0485e87b923e2121a07ac05500db1c4430d8057072e03d45f640578c361c44361814b014a1d7c23083d500da20ac1e7848f00ae505a036c61b0e221b0c0a584d5256211fca2591ff29ea2c74039822880ab015431b81e3130a0294a6a806d021e29441b786670d261a6c3b28a5d147225144a58943129a253c159892d17be2f9470787e1065629542858ecb1d120fec1ef8a5b0c361c4469c81e715fe3afc0e48157000e183446d8789149e03d41cb835706be02840bc895b1dad055e744850b02ae))) (q (q (ReplayFast.packedGroup 6 0x354c7ca840d140103d6158860b2036258c4b4896b1c1e1f841588387058a078c1658329059a1d6413b81e11f2a34bc0cf869108ba16fc30188690f2a13841af8d5d07660c2418b82a9115609e407a866718763794152874681bb1874085832481771d6480d85c101ba258a029c187029100b60f4806502ae00b426c85170f2a02ec0c580530aae154c0e48371006a061c4cf405385620ccc1c38237039e31744b587e112c621ec007835f09b21dfc0ff81f30aa2063429384d5041615f42b581e104423574336830900a5082e1588387046e073c62e896b0fc207ec62081790e5208840f0819f1aba0ecc92883170552138413c86a10e8d06360b5835f0efe048c9b59109056e0614908418b85620ccc1c385170f2a136411b877f03b205ac0ff81f30aa2062c293936b22120614105418b89aa062c57d85f1002615ac2b48205201a0494181822d04f9062e1588333070e062c0c6820b8f4225ac3f0835f03c23574184830083ff0dc478b803483e73b8457494830a4d076615885170f2a0d7c26c82370aae154c0e4803502ca44240ec41eb862e09e20ecc51709b200d40918333070e1dfc992896312d61d7c43d87e1056e30ec11a81e1061235720e4cee1095e41c48c0852729ea115c0b28db28177145c3ca835f10ae497405d81e082f308dc0e7800f059e340207bc161076102ee15880bb07020e2c1c4817901ee25920bcc51709b208dc0bc80e71a02073a0bcc2371a0206840e740f783c60c3428b84d910e2373491580f703f605e40d0c75f0c3e18740a181959f1231042934179846e1dfc30581cf001e34049e089630442245c4da83f108de155c35b90091ccd03de26c827707ee088407381cf001e19b46ce8c5322f62792073c75f0c5a187c1a8861d09f6050c57840bb83c608dc158877f1e5100b60f4823700ca0ac436986d1005a02ec07383890f4a25a470780f7027d05b64b48e0f027f34bc0f040f785620e243d28963122e22fc4b28333046e1dfc13b85bf0b8a215c3be856503c620b42e2860b027e163c86280f7107104fe04086b70472249c15f8b691071039e05d81e9005a0ccc03282b1046e1dfc36986d10c1609dc07384730f3a25944b18871122e1adc09f85bf0b8a1e5442b877d0d220d7c0f1880d10c208fc00282c703520b6c5d282e0827f08dc3bf879d12c622fc2398083066609dc2cb859d027e144c0ce80e4827f08dc239877f0f3a4a744b184e5117e245c11085970b3a1adc2858123046207ec1fb925d06b5039e05d81e9005a0ccc03282b1046e1b4c36886cb04ee039c0e78d0112d225ac70787e1027e0a220b0c19d032e27f209fc2770b7e17143ca88570d22126c1af81e310d21fb41c58197067a0ecc18582b481cf00b41998065056208dc3bf81570da61b4413b80e718720a2207ac27900d20c2472d40e784ee16fc2e2879510ae126c1af87ed02e60e2c0cb8afb0f4a039c6a740bb83d200b41998065056208dc3bf81570da61b4413b86db0de6003c37a86b1017603d409f859d0b7e17143d0879510ae126c4b5835f01ce1fb43f0833c827f22fc8e140f58d620ac437a86f30efe09dc1c5895108c617142ce88bf11e60a2205dc2370d62019415886f5001e1bcc36d81e9005a0ccc3bf81570da61b443658277024602ec1c0838b17da25443ea81e301ce218c23185c5033a0db40a880f50b2e238c47388710fc204ce6d6806881eb09dc280850b124e1d7c0fd81a506a23e2205dc2b104ee1e844b2896312d225ac40f8871117e383c3f080bb10ae16fc14440bb84ee078c0738a0f01761a4424d819f1d5221a43f683b506be05ec15a8795121e16fc4b840e783c60c2418582bb04f102ee0018a0f093615943f68927067a3d8c2cb402d80ca0ac4a85806505620e1c19482370efe1b4c368860b04ee21ec45f80e9005a1ad40b080bb0b7e164c3ca835f068d00b603282b1070e09dc11b86d10da603a43d28965122e22fc43d83290efe055c30586b7027e08ec11e85bf0b8a00b415f879509360ee4094833f066a1fb407380f509763d641108495136903a645f887b0efe1bcc37a86b30d6204cc2e2849b0fda04a40748759069502ee2cd80bb22e905863ac8595069504fe35b8597047a144401641338efe1bcc37a86b10b3a04a409389fc825f22fc43d8deb024e2c7a07ac6d10da6159424d860b06860d1435a823b047a04a44ae89270fda0f741fe883281cf0ac419983870efe1b4c368860b04ee078c16280e701ea21ec1a190030d6616448ba40f58562542c19940e7870e1dfc07388f312c61e9437986f50511039e162887b117e0d0c8018415047a14444ae406582ae1ef403281e90f220cc46904065846e055c032812f01cd019603280e786c607ea032c0a50b8214143de86d30da2182c13b855b0f661ec43a68c410026133c3a1866701ce078c07a81cf16220884350827900ca03741cb8332825f02942e0823702ae1b4c368860b0e1e1c34009812f014a142c11b878504ee2e7c45f88db01ba35bc29990a5066602cc3e28123034a0e6a097c1570e1e1c3400980a50b82142c11b87850da6182c13b88d511e6051c097862f1b1a537c46388950b2e429409180bb073606947ca824481770ccc16580ba825f029428585c101ce078c08accc503c1019605285c1121a1b4c90c88f311aa0294285827700c9) (ReplayFast.packedGroup 6 0x142c0c481e723420a620c4c30903ca5484649830305fe06248f9821712550bf628a80ed03cb07d40f241d983b207ec11282e305e309e4172c31703c10b8e28b8515061201443ca83751eb20b8c2ab8bdd20e20fbc0858371060607e410642e393fe07fc05584810119089611081e100a20c5c13c9521192623ec3ca827b03c20c5c13c851505620c247ac89ff052e02ac046822518760c0c0e781e70cda4d144ed8236844b09e4158810d044a0bfc95781e70532004c3369345084608da112c2fd279e0e82055c1f5044a02aa14bc54d07de23fc4df81f5044b0c0c1128189052e0e8213dc51506120bc4177827b06ea3d641be8c930aa6155c0f083ef062e09e45ee89bf021614fc0a480ce83b30ac4184813502f325241c3833306ea0bbc17684cb0f2904d62ad813509b2145c160907110ae07fa09ac4d90a2e156c158822106120bbca98855706ea41c401a83710f1e061c12d813518824a640ec817885c3096c93b422785a20f2c30582b109b21e142808765128a236c16482d1020e3064369894d1c1e250c5f28c1d01da06945ac89ad0492089c52681d10da218d43ca835f05c63e3c82f8a00844f0b44083860b05622d6426c8529135a089c0e186350d961b4455c80c3155e3e3c7188646844f03b40fa84d905622d643ae81c1044e0d3447c8306844f089c07642cf85a20ac459382e31b5a041c0e1884d14990af630486e5170d094653e87991342096c3958250827b2684395813c818f2c040d580a50922031c5588a33266602943b5894315621b4c0cf86d10f0a253c3f0894d1c1e269402d81d10396066c2b28691124e21a441b82d300d1031e9a081ab0ed6252c45784ef0882253460a811d1c1e24b42bf8405018d0aee03c8c932276154a15cc5ed0fca2f9c2be9443190a50ac01b42b78b5e0d5a159c6cb046d0a8e63e82a2854f0fb41ec42a58b9e1df447542a38a2e1e64150429f93c615ca145c60705161b0a0a1c29d1d62050a0c2c18506b10a76246885e84b31bac1c6424b8d82121403c423f8a2e1e5211ec79d083e17ea11cc609039d08d630486e31e3508a62428370842b04ec01a420b8a161e044d788ef1d9245dc7ea8c1e83d715f482d84211c1a013c23284b5099e0b0a0efc1fb062a28aa0dbc12306b505f619b948a82cf042c64f87e50af505361108f2303f503d62cb903f0bfd02ee3c787910a1a4972049cda10a65019625284ab095251542fd402d8eb21d4c22d879c801f003c3ac80bb005a08dc03282b10da603d404982c705924c944b28c95029a037c0f0414d8a6a173422e8536812708dc36886d300ca00b405d800f01ea1d6419982b10efe078c42b85bf029a024c8b880d1160614d2049c3090b7e0ccc0f183750a5208dc1588277012605f40b381b7063e077c0f080e900ee067c17c853d0a42146c0a1875f0c3a0f4c0e7857b18ba38fc0fd89651102056c48c41b782ce14ec0ed850d00f1053605d833310ae08dc3698065005a003c07a814d056105f61ad8c55036d05361ba85bf0efe42643d04093812606dc03f40f5856208dc1c58389070214a43ac83330efe09dc0f080e903c6037c16382c9198a224c2e687ed08ba1bcca4340e986ea467c5f691d105de0bcc18f88e4801f02ec199802d0a5208dc03282b10efe1b4c368827701ea073c10585090a0607ec007838107120e2c0f080e903c60dd48cf814d11ca32ba074c19f03d60c3406f881d12c6046c62584010209003e016820b0a0e142411b860b00ca0ac405d80f5039e003c0be877f0da609dc62e896512c632544388dcd122e03a413c866f20e6367462987cd10ba22e48678b35098633fa074c02d0416140c0fd80f501760ccc11b86d30da209dc0f080e903c60dd40a6420b80ca03d415882371c5e073a100c7ed116e1dfc3058b3519fe00241df8d4b181619bc61e417d8a0a38ba07ac0bb005a08dc03280f50a0a0ac43bf860b2122170428282b10efe1b4c368860b04ee14d441c88e3214a05443be882d0a0a1dfc41c88e312ca165c85286b1016204b40be87a681eb00b411b806505621dfc36986d10c1609dc07a81fb0a0620e447a89651bde3e544e7879c81eb02ec199802d0a52021c07a838109ba039a043c4dd10ae4cf43af85230a1a187403c814308aa021c6c8820d064903d60168065056208dc0f180f512ca4c920f5cb9f183a03a207ac6d30da209dc64a887103c203a606f830d1e3e374c01884630c6622c429b40bb846e1b2c36886d302ae019401680bb0652182c07a81eb03c6082c07492c318761a540fe8de5021a0a9464e8425021503a629482b1070e1dfc13b827903c20c5c07484dd0ebe4cf430e810b064a08341028303040216fc3ca835f05ce3574067888b02463faa100cd2f040223c2074c5c11a5e23cc47880e92395083627f84fb0025082e15881fb0a060e1c3bf883912ca40e2100cb93207103d611b86d300ca00b436586d102ae02ec07a81ce83d70ac40c6c38703173ed40f040f585621dfc13b8e2f1a021424283896312d221ec707838703c234bc66d85bf08c61e5410087ee817708dc07a82b1001e0b140f182cb059a1d6411b860b04ee1e8c05d896512d225ac64a8e0f0fc20ac41c381cf046e1dfc13b818b09ba1d7c0f08d2f19b616fc231845d0f2a1fbc29b835f077203446ae862517ba07aa0c5c27703f6)) (q (ReplayFast.packedGroup 6 0x2542a9401b803601fc3ca8c930bb6086ca808b0b009e03bc7f8806b0ebe06e408c827303b6052417a854908d5052641884d30291076e161908102931c5c36241399bfa28ca077c05b01321e5400d821b1616324ca808d03129a383c4a18b93128a22fc18985dd0a2e16fc03f81e51a1605c428587810f3a165c36d846f0d8a09cc08c40c9955629ac52282d5145d006e075807f00361e5428b8c93043603242be855507da0bcc0ed810b16ba15d4067841d030e1502064c7951926145c2df807f0036026402d95012a6605c43b3894317262dcc12d814909061a4c3c08943129a2e4c707823c816f00d477085268037016c04c807f01de03241fb80792a021e542a7804f027207ac6818943172614543af801b090602da09cc57d027206e481d41eb845a30aa09cc57d0a2a10840f5822d0d360a7a064c07f0132016c3ca85bf0a2e324c2ed821b0a9e152ca80804f027205c40648767128625345c98be51c1e120c6858693089e3a22064c09900fe1e542df8517192654040b885db0436153c2a5804f0272016c124808d02921dac33380c9229d05264a28943129a22fc5c98e0f0292342a0b8ca371d5a29320a4c50b227d051e89e859a827340ec5a481b881932fc415384f50925025626c81ff03e6154203fc07f01921e54189806b13b6085c09c407f819249dc3ca825b19260c4c10d85dd0a2e051c13d82f3163a276c139810b019e01fc029c053029215ec04a817080ff01fc36e86bf045d09ee649821b0bb6085c2aa8c0d20e24f94a8c82f2828f03243ca831304360e62064c0c901d73fc409a40c980b61e5404c8c932a0255143b5894d182a04744a18b9304be145c2df80c901d65514572826f129a383c4a18b9318fa3c04a3988ef02433d240b085fe81d739e41c08c7d15c9032604c805b0f2a324ca8095450ed6250c5c9825f0436145c2df80d10192051c116801b01d6120c090401b8a96086c2ee85170492132c04682ed07a6384c2bb8ebd05f2006c1ab41478f2a086c3af412195062ad40908a3681d703ac01f40c980b60264aa2876b129a305408e8e0f12862f944a288bf05a22d245808d0b0bfe142c7658fc51af205dc3c28a17028e165c2cd84710192053c3be83f3222104863b5894d182a250c5c9819f063a046c0908a3b01f251440618bad03862abc0f39333086e2eda075c09900b60c843b58943172603ac15141c798fa03ae80d93f91b1229ba04cc05b001e49dc04c835f06ea3d643c6833301d60fdc1f881fb04f602947f889db00ae0a3c07681a5038e073c0f0819f0456142c13b82791e7a27d4446860317de13842ae83fb05e90a3e1c7855684f707841ba833306be504415840eb84ee088407580a51fe208ac19084ef00d607ec2858057039e01be3048e1f080e00cc62185c51c7a0a3c0cb86e500dd01ae230806a81d703ac19941d99aba0782075c2b12822078204cc1e1001e09dc0cf8099014a1e542df8c9307ca5404585811904f223940e790c706661e2403581fb0a1624a42ff406b80d603aa04cc1e1033e076400786af04ee0ac43ca83130b7e145c64985dd07ca1e04a808b0b04f2073c304866f03ca07ec28583110bfe23d44788bef172602640a3901b00c231820f2c57d13b60e3ca13810b083a01c406780530ae90766007805b03b208ac11081e10f2a16fc64983e52a022c2c13c863d039d076611081e11fe20ac43ca819f0b7e145c64987812a0217fc13c88f511e2011c40f8b930242406c3d080d106660e0473c41c7863e0bf20a5c48503fd02a60a58711015104664ed838f05e5045e5f3916b19fa1f9496b94a480b70b4418481170232176ca6e82fd03b23fc413d81c703ca02344ed805a84f7076411bc2d100b1089617e807504f5076608c822503b20fdc0288309022e537417e85db00ea1e543af82e3046e1e3c055827b97ba155c1f7810b137e033c9e18148845f1c0c36240ab85d202ac14b808d07ae12e439e8741045d08de08c85db0541089608b88fb29b90766184811729ba04642ed82fd038e075c11b822507020c0403a80f9221207640ff847d1276149a11bce5b179a08b434d8544844b0c6c5128a37145e07763c1916683b30c6c5128a2b146e0e1c4a441d78bb6085c0f288fe838f071c0c4c2170aa504d6168805a8233045c1848f5905de0bb4077807903ba537208bc30903c20c5c13c9521022e3d6403c80ef05dd045e18481e1062e09e417e95211926045c17781c70aa60dd41998135014a09ec10b411783c20c5c13c95211926046407c8309022e153463a88fe822f078418b82792a42324c18482fd023203e461d81cf022e0624180830303f207d404689db07a60f5c11b84b909c24944158882b253e13cc16041898612078418b827902f30bf43af4135862e09e41588387026a07ec11282e2826b0ac4110811901f20c5c13c8c3b039e075c09a411985e20c240c481190562548464982fd038e03bc03c83f703f607940468179090226d40ff825b26b50466a908c9305fa071c077807907ee548464982fd038e03447f8822b014a0784104843303f60794765819f11ba2fbc41288f50336403c046811913b6008c3678236838f0bbc2ab83f11eb106260ec82e504f23fc4052830900a2062417b827b038e34b404689db001d062618482e504f20bf43af86071fe20c84052822103f6) (q (ReplayFast.packedGroup 6 0x250c4a68c1d1726383c9d2879d18fa151c47786f328e61b4c00085bf024100060c4807b00a2006401e94d50ece250c5c98c7d28e61a0c068800080a302a428b807b00321e54643809906fe09d402882c0815301ec28b821700fd01ee029801900f6145c64980a901de29841588a83153a31ec4a18be51c623b0c55740ef9926145c3c080eb044207ec2858b0b1d26073c1c08c4881d7145c6498377003253545bf8c7d070202fa054c07b1926097c28b85bf003202a453082b1135a0f2c55a8a83153a31ec30587850d06142c2fe8945129a0b1c16488bf1c1e0e8c2cb85ff029e0912054c07b0bb6145c2df80190f0203ac3af8c0d0152085c2aa40a983c202a40cf81cc81d701ec28b8c9306ee16fc00c94d516fe31f41c087810ece25347078945117e342c28581468153402467d407b80a60064054879506be49741bc80cf00f6088415881e303f61e0428580eb01a2155c1ed9071283e073c7188c490c12317c019814d11aa0e2c1c481af187a0b5c22540eb83f6142c3c0801903c6088458581cf1c6231243048c5f0066053446a838b071206bc61e8c1d061636b203dc0cf0a5e53543b3894317ca01ec5418a9d1c622c2c557407ba9aa1d9c4a18b93019e1e0463e879d07021b6c03d818881371884569407b842e05a4804809b214615440c7907109665284a0f8253085e01ea067c485006a03360a181410e0502a600780a900322984a6a8767128a2a0c54e894317ca3074029879506be03340688188819b0b746d68759149a030c65c8aae81530624068801929aa1d9c4a18b93015231f41c087810f3a0a4436d894f0fc225347078945117e307460c80530f1e0ca410b90090aa20f6c1ab835d06be49741bc849707de12cc4fb90a31f1202b414987472806199c58080ab18ce18d40e9825105ba1ac43ac815281971bcc23185c5051102a60c48019042e402405b855080a7006401f825b01960a842df85171926014c3c8827501521e04a6a8b7f0f3a1b6c361861b17a9014e0ab94d500a5032e12d8bbc8153088411580f3066500063c08001015103265288a4f0d060e1c7e340ab94b6294452a8a590a16385201ec2b103c607ec1998323058a1492000d4d50ece250c5f28b93128a307428580ef18fa3b2c5fa947320c223bc58d803100010076076801d03f613641158221007a073c00a8203038a032c111884d001d0236190808c8153547c52a81df2982299a04cc16b02ca155c8388034812b1e541bc925d201215348518ed1253611fc0098395031d023626c80ed16b2016c0428c7d0f023b2c1c0850f04c902161138ab480b7298452d8d8914b9014e5bf81c680a341c460686c6808f1e040238553046603b2023c79502d60ddc4fb80368037402405b401985a2011c02c801b008e0df40d18ff1014a3d642ed83750132016c02883f100be1dac4a18be5010a49dc4ed828f00ae1d740768b5900a600647448ecb07f603e417a80cd09590216075804680bf051421381aa80a70c7c0bc40518036011c7f880a51eb2176c1ba835f0132016c19082170ed623fc4a1894d129e2f9460a8e0f0fc2047402881c5026a17cc31180a916b203247188a2714fe3cf451e4051863e075a023c05100363d6402383f70866125c1ba835f0132016c3b38945128625344a78149117e2e4c5f28e0f0fc203bc02986af24ee025412d8a73153a1cac1c18f7f0a16067c64b89c10c05014e5c983f704de014c5398a9d156a00fc305850b136a20dc237833b0b3d014e137879d0906071c36d8693069d014600d8f59008e0fdc1f885db06ea0d7c04c805b09b2155c06882e703fe1214240808d034a4cf43b3894b128625340288b25172630541c0811d090628dc5398a9d156a2fe41c18f7f033e19ac08d80f901f60c1448981e7292501464a1894f17261f841d884831dfd011e00d814b00be014c02d80990ece253460a811d129e1f844a18b9312962c944578945117e21ec60382e100a20dd41af80850702033c51b8a7315062ad40c8809900363d642ed868306ea29cc28a855b24ee1d7c0238aaf0b061f5c51d831f01560892023d2c3169228ec2ab80470fae0f6c5a940cf8702120ca3993f9070e4b0c51284490ac628ea029c51506fa0dd42f989db071e1d7c0858053019d02164a1894f17261f841d88c7d1dfd017e00d83751eb20dec170814b03b609bc02d80990ece253c3f0894d1c1e30544a18b9312962c944a289170ab61cac24b835f0a5206e41c08119010a28dc5398a83156a2fe4341819f070a0e0c2c183b70f8e1f5c43188e9056a017c2e78dfc810b09bc1c58389070e51cc9fc8a2508921a0c0cf8c23010a2184a36945b1a8208040d68b4082330dd47ac837b03b614543af81190bb62d241a88557041a07241b841db8a2a1d7c2ed84850c46276c1b8810b09fe083411793b7283906e64a1894f17261f841d88eff033e3584512414b80363d642ed849706ea0d7c04c805b042e23fc0d281190ece052c357894317ca2e4c4a288bf029203bc0dc80958f021e741c38095098e3a24533414b92862f945c981a5029203bc0a581b994e62a0c54e83831d123b2c83084030001052e1c08483070e396447c8a668293250c4a78b930fc2356c07741198bb6136403f814b0aa503be512901b146d02561c58389070e1fb453388b71d9603ec266407f89b2) (ReplayFast.packedGroup 6 0x1824244401b88ea054a00ac0010032145c00e80150afa416c00d8552802b000400e801929aa14a43b389451286253460e8b93182a383c00a811d007a0e043d0932526960a0c7e2805386d6019a01ec01d0a2e006411f925d06f20fc42ab900913ee0652019c13b06ad005600e8019185e005200ec517177a096c00e8794802b145c3d0879d070200548f28fcf03620076067925c802b2c2c0d040018032000426c8015003a298415883cb020e29cc01e803e803b145426c85010f02007413b822103c607ec199838706ce0d8480d808f1892258c4b389690806073c43d812f125a383c22690031e921a5409489ef0455007626c878101da53545ac876712862e4c5f2879d18fa3a2436d947307f6101c6b4945a802b000428a80ed0a021d7400c801514c20ac401f8a83153a31ec3418943010a2f9412a8cb91425005601980010a2a07ec11080ed04921364280801d0f1e014c4b28bef1d1232e41fd81cf002a1ce46b4405389b21e040768233001d00ce000851501da13643c0801929aa1d9c4a18b93046631f41c08b5917ca3b2c07c8e8907f61e7436d894d1c1e1404046940d060e35a40f381f501564eac0da9437246e00cc0ac823c80030064029800114c20ac41e5810714e600fc5418361008a1a0c4a2894d164e30747078ceb067202dc02ec78900b902de4d68a610a5228dc0cf80db00cd00060298001016d032618681e0816f006404bc33303c601c681e81e08003006402994d5000241e453140018032014c00094d50ece250c5c9901b144a1d9c4a18b93203626244a68e0f1e92253c3f0809680a31e04477879d094e1b4c065400180a60064294800103c209dc0f18333061a067c1b09025111a22444388e0f19ea1fac0e980668003014c00c94d50ece253c3f08001204e298a000c01929aa00040298767129e1f844a68e0f12862e4c28b805100e213fc80d8a250be6145c0cf8b3314de1c0c14e879502160d7c58583b1069e0e0448581b480e30064a6a820d0a2e09bc03f856b0ece250c5c984830f420e04a01405380020064194807114c20ac41e58a37007e2a0c660819f129a253c70787e11fc2014c55a80891b5e16fc3ca835f1d520edc1c0828506020c1c1c8827d043e05cc381834e80a701c41588001146e014c541819f00322984660894d1c1e3f844a787e1182a252c592803f0e561a0c1e589ad0da61d7c6d7819b1e9216fc348849b10d202dc557879506be3aa42c280690fda05fc48740b785622984061861d0c3e09f4526810b0606074434740a9851a0cba04cc75f0c3e0262038c053000201c4054801903c608845de825b0f02156c0f0830d033e1d7c58580890c0e188431181cf015a19b43ee80b712ca25a44b58dcd1c1e1f842ff86030b7e13846b98ea9076e0e0415483070602079c13e821f082d02de0cf8bbd0f02006447787a10f3a117c3ea83810db620540d883070602041492e878d04fa087c10e874709c212cc301855711ea034432440a9803253540388bbd04b6014c3c0832900021d9c4a28943129a307445f8b93182a383c08e88ef0f421e7411983810db606c41af925d0f1a125c04d80ad01120c1c180827d043e087411e87470b8a138425986030aae46440688f7300622ed40e9877d08c620b43e3812d098a0afa04bc19b0f02067c7f0816f019101c6007801929aa014c3c080010ece250c4a68b931c1e1e841c0875f00e2025c80481870a8212ec0548a7d144e129c6c48daf033e23042e191be81530064a6a8767129a305408e878112862e4c477894f0fc2383c3418f4901de02dc3af8781003253543b3894317261e841c0894d182a04742a980a90ad603ce180830703fa09f204bc35d037e3af47c480970a8103be7a4811d14b6288c253819b033e032665d846280e3000400c80530f0253543b3894317261e743d083810ebe253460a811d11de383c31691e518ce4eac3418f4900e202a405bc5bf192617fc12f816081531e0400c94d50ece250c5c9879d0c0e1e841c0894f0fc225347078945117e1e3c2ab83db079a21fc31281cb03a6094435881bf1df20afa038d00900e20d740df8f8881331d7c316861d07260e5408592c10af501ee23a87c880e3402404b839318aa0d445a68379214615ea029c32900020064294851700a213fc106827f00e2014c55a8a61056226b41e58a37150633040cf894d129e305470787e10da6180c03384e51a12283c0bf839080a7000400c851700a213fc106807100a6003a038c517177a094c12d822f090a4982029c01929aa14a40298753185e1dfc4d08a7d238225144a68c1d1c1e0ce41418fc500cf17fc80782a480a70064000851700a213ec02985530aae15ac838821524aa01c2029c0010032145c02894d50ece250c5c987a10702083427d9009016e00d42a8856b0ebe039c97a806707ae05f2028c52706e24024838832680030064029807b00a2000453082b10796041c539803d98f60d843c4894500ba2f02000c05100f6014c00c8781000200f40f181fb06660b141b083872036234c4b18de7051500f6029800100a21e0403d801929aa03243b389451286253460e8b9317ca383c9d2879d18fa51cc1488f49007a017416d82df06be056c3ca85bf19263c04634825f13f900f63ac951f058a2c2c9f8400180a21e0403d8019007a53540648767128a))))) (q (q (q (ReplayFast.packedGroup 6 0x15400a894d1c1e251460e843324b6269400d804f0ea61e1419c8ab116162aac5b180471465013e92d89a5014a3b2c07c850b0aba306421983290a52430c02781ab1556182420691310592110c3f785c308c6074c323404fa4b6430c45f84330c322c2c0278145072e3382027c637134a0294558860b22620b243af8de30c3e0e5c2cf81231f11011639f836d13d90056000925b014a0c8400a8277044207ec1158045003a073a022c50b09de01ba00ed25b04562c2c159401580325354000925b06421d944a28c1d003a1d4c5b780a50f0a2534707894b115e24b402a8339002a29dc54c8a971e92376c60085c5032e126c5858a9510ca15fa00ac765128a307419c894d1c1e250c5f2894b164a496c0528ecb003603e4022801514fa2c2c53d8397060e079c429818112f6289a022ca7f1e92247a00ec0190002496ca6a83210eca25144a68e0f12962c94457892d18320154052801d16f61d7c303804514ee2a6454a8f4918021b5c15e857f0dce0582022c765129a383c4a18be5128a02942858e890036430c46d8f5f0592005453d803d881a25f200ac0a50eca2534707894317ca3b2c744894b125a127c00a401d8032000492d94d506421d944a2894317ca2534707894b125a22fc02a80a50c6e1864585875f072e187c30e80ad1f12048c062932d0a163a24765801b0746430c24e859f18da16fc1df8de30aae1fbc00a83db08c62ac40e99332803706742e285fe802b300403e840302ee0982000c0150002006408383cb14c229cc0228945183a0ac419c8ceb129a383c01f805d135a14a451b819f19ea019a000c015000210cc00c801d012e13643c080ed29aa2d6400d876706ce250c5c98be50f423b2c1c081f51cd1007600c801d03c600540388332803b006400a803d00a61e04a6a8529003a25944b1896b10e2301c43d87e1274a36e451282c5070e0d8467590032a460b741a181a902560a04849880710b21fbc30b8262803b00640008015003a00f4029878129aa1e7480d8def0db6013c2418a6b1b2a19ac3b289451296307459280730b7e36bc51240738be615f482d855307da03440be9427006208241fd88ce809f2db4706842125be04346b48ce30a82042c02789d280a753545bf8b1a807b000400e857d0032535400a851700fe154c068803d0ea609743c182fb149e1e54535835f08ed00f601e8001003a15f428b8553002a014c4b28871180e0064a6a80d1002a36e42b68d351449014e106851720b60fb42be855300fe1e841c09427161617cc2b892f502f900f6000801d0a2e15f42a980192012149a00ec01929aa005400084330ece25144a18c1d17262f9400e8781163631f43ce93a505221e0445f901b08be299c744850b1faa430c04680850415007600c94d50ece253470789431726251460e80150a522c6c9d2801d0ea61e0c141833919ca019a00ec01929aa1d9c00a8943172600044a68e0f007a252c59287a11616516c33586090f3a1b8c21985292036299c99f801c807b10cc294826f0a8e1e746c486f3003b406c0b78a25118223a40cf900f10450056000843300320ca400a84d90a2a03b40d28249007a298415889ad079600fc54e8c7b128a250c4a6894f183a2f9470787e11d12007455a83eb0f2a3ac41af86db0dfe1c0c167832f155e05cc7f29179122500f600a80ed09b214043ae8781007a08cc12a8963117e35dc78e846f24ca167c0919496807b0064000843306520054007801b89b21e0407681a50a0253545ac8767128a250c45f8b9317ca2fd447787a10f3a3b247448ecb0fda1f540468c6d0f92229405c84130c76236a00ac015056228dc8db801b00020fdc930401b803200541e58045129e1f844a68e0f12862f944a28c1d007e1cac4d682b114c20ca40008433153a006c2858e89003a2ad45858aaf16c6103401e8753067228dc023c94d1c1e067ca77819b0486180a01ec60900320f2c022894d1c1e25144a1803f0e5626b45308433218620dc16487c9146e230c0cf94ef237d00767658e890a1622fc39589ad0c161e1486188db059200745578b63081a1b4c3e487ef1186030436884f0803b1e144d686371bc6165c2cf86d30b8617140bd80e480370ac44d6801914c214a451b819f007a0e048b280531d510056000801507ee15f492e801b0576093436e80891889005600a801903c609dc00081fb003600743c0852f0a16011c4b2896312d62fbc86288bf0fc22c2c0e7860900e635cc0f0897b1d523a241c4848880e72ef42df8c930f1a166c12681b6808f2ef412d801d0f0200643d08233070206c4749925d06f21e3403d80368037003c00ac01929aa2dfc00a800100360fdc92e857d003231f41c08073017e011a039c3f724ba15f400c875f06aa06fc01b8073011e11a4312408f93862db200dc0150f020064a6a8001086614bc3b38943172631f43ce801b177a03ac12d80470f2a49741bc807b87e213dc0d180950aad006e1488767129a383c4a18be51726251445f8c1d0f020ca400d808f132a2a5ca94845f094e1bcc54a87ed0faa1d7c30e861f015a01ec3ac89270672072c0ba83a505b501ee45f90c300f6054a047c29117ca2e4c45f87810a163a2475c8bf50faa229404691770c6e18ec37690c30911023600383bf02a5006e1488a5514b6340437987810a16082c003801a810b) (ReplayFast.packedGroup 6 0xd841628789183a21ec13888db19d60b7480183430a26049c2c881a91b5e1f444068fd2800f0b14493895d10ba0da42b24005803a0064a6a80150002015405280690d5e01040d58765128a306460e887b16f600143c482c506c200c419c860f0c122aac037922b145d001600c8001014a015400a94d5003a01a4357804103561d944a28c1916f6253c3f0894d1c1e30544a18be512962c94457892d117e30743cc852914d629bc30486d700fa01143a8807114c600dc533800700362d8c0398005001207b436a90730046011c00189c91fee1cd44e840378a2a17cc2be8037048e106438c851e800f1d44533803d00362d8c0038fd91fca27b459386d5116a0d7c3ca877d0b7e2f3a022c765128a306436b8a6b0c122dec4a68e0f12962c9446d85010a16299c02281cb03da069c2be807a808b29ac3048765128a236c2898271183230745bd894f0fc22534707894b164a002c3e487ef114e211c0b1807f008a07ba03fc50b14d6064c98686e510ca10440cb8c0080fb010453780a5058e0b244ed803d006e298c038c57f0dce01c201eca671d12006c01e406980aa09bc5808767128a30749d2807d006301541b08fd7058a02942948c1d11b60ce467582dd0a2614440e589270fa22034018876710ce0d844a6894f1c1e1f847cc806907620e0c0aa407d960209bc0528a6b0cd61d944a2807d11b6142c5338363272101f6536866b0eca2514369894f0fc22534707894317ca252c59288bf04de02943ac82c705924e443de83630f22299c1af8e891d96006c2c2824518a2122203dc07114c500de28a80a507ee15f45f38c8d091e00dc15c94430aea0424009407189de1b5415e80468063067405a401d800200c400c94d5002a392417b86af00aa02943b389451286307443d8be5274a01c436b801d0f120b141b083f311b60b7403780af1d962d64585406f8c1a1e243e9886100dd0076533801d01da2c2a038c041014a29bc54c89611d1229241fd81fd1a7101be44782408063000417b801929aa00043b3894317ca00c430f875f16b2007630f80a51d123b2c1fd80f9052a0072018c0ed003253543b38945183a00540008055014a00c43de8b2b049e2f6441584cf13061d7c488861d015a01bca9c8a6680df53543b38945183a4e944a68e0f12862f94137850b2186236c1628a6314da006c8308f490da62802018c01929aa1d9c4a1801500020154052932d0a1601bc33e803080df0064a6a8015000201543b38943014a142c018826f0d9629b41628911226100c653785b315610056018801501da000400c83971d62525c4098183060e0c040fa827c8063003c00a8515003253543b3894317ca2d6400080a524b603b476580f90eba00c40528397060e06ec73f835d06f22e1429d4031a9aa1d9c4a18be5014a3a241fd8ecb01f2186400ec20319950056000801500620072023c1610c0500760008015003a0064023401d801e000400a801d006310e41fb925d0afa496c08b82ba803b000492d8019002a011c248800124b60064a6a8015008e00c400e4047872e17cc04489db06020c1c13e81f902ce1f942168b0c80630c843b2894d1c1e35d200ec001072e005400e801929aa496c55580310be602244ed8301060e09f40f3918702cd00c600e800124b628cc087801929aa0c843b2894d1c1e305406383db1b5e180c2df843f19be155a00ec00105ee00560008019002a00740648054803b0054000925b045607ec13b8329014a1e6400e81cf03561824018888b11aa23cc4868ecb16c603e41cb830703ce19040f086e7033e25ec02385fe80630064000805524b600540fd801d001e073c30481ab045609dc0528c19183a0e5c2f989db1d2602b464981e100de00c40e580d11a7618d2037c19f00de103474488dd17de1f8447a8cd680df1fbc3e4806f11ea2fbc6e68ecb12f603e443291d5060d01be0cd89ec802b000492d801929aa1d9c4a6894f1c1e1f8400a8a99265a0e5c7498c93011628aa02ec67d0ece253c3f0894d1c1e21fc1698cd0809f17fc2fd93bf09da0582023c2ab07220ed200ac00124b601740d5801929aa1d9c4a28c1d009e1d4c5b7874f008e015400a80a512862f9476580f90a161574219852900de0e5c18389350be6079c103820900e24c34039c76712862f944a787e1129a383c0c08eb9032e0842038c50b0ece253c3f0894d1c1e30544a18be5145e006c36b819f12f61b5464b89bd0776008c1db82d910fd01be000805d003253543b38945183a013c3a98b6f014a1e14023894317ca3b2c07c894d1c1e2aa41cb830703ce4c340c0897b1461017600080a5003253543b3894317ca3b2c07c839701e5013e000925b009e06ac00c94d50ece251460c8b7b008e015400a80a512862f9476580f90a1615744a68e0f117e10cc19490c300ba0e5c18385f313b6079c056806f081a4c343f787e30b8a27b2037c50b0aba378c517801b0dae167c4bd86d501c9017600080a50a16006402a94d50ece2514861925b035630645bd894317ca3b2c07c894d1c1e2c0446d82c9072e1d7c18381bd0c4a0ee43f78053803627b2027c01929aa1d9c4a18be500020294285855d00aa005476580f9128a22fc2198619161631b402789112181013e31b80a50ebe0e5c72c861d1f1202b40918de30b3d011e00c94d50ece250c5f28001014a)) (q (ReplayFast.packedGroup 6 0xada014ca5312a2218c37986db132218dc39586d3018200a47f383fb024a4e5c3f9933300c210d41dd4029833e37f4033815f02ba04ca012c1fd08a1007e99e80dd0ebd005e00b8025039e00a400081e9045609dc02d86af007e011c3c085c10a0a1e7411a896512c600b405e8c951b9a007c45f87f912b214e42cb86d50dae06bc03f8151077e26c2019c50d045100960128965192a005c01981e3000207a40348047802e00cc00081e904b602ec0f1803f031a0cca012c01700b6186c014825b007e1e943d1838106661e743c080250e2a1c4c0098141292e0d5c1ae84e924ba1af42868034806700a400b825b0f1e16fc0b6803f04b626bc0554029802e00040f4822b00b600fc36d86e3039e186c01481e300ca259464a804707020e1c19980690065011e64a801703c600040f4804700d3434c0f04047802e011c0f14065807e096c02d80170db608ac37181cf0c36009403281e2804b1e043c180250665019602d8017045600fc37181cf0c361b6c00081e900ca0e041c38333006617042828114806747ac1258379006501963d0803e808f000400b81e904b602ec0c583328053016c00b822b007e1b8c0e7861b0db600040f4825b0f1e3b4c05585bf0a0a00a43a489628053406c5e18332804f31cc9ed4017800200fc02d86af002e009ca6a825b0356011c03480650eca251460c8b7b129a383c4a18b93180e00a2032d4d50eca250c5c9806480d306ac3b2894518322dec4a68e0f183a2a3452e8b951f2a1d4c1fa911f123d011e000803f002e009ca6a81ab0eca251460c8b7b12862e4c12d8ff91f9e011c37180950f021e0c05d8a6a808f009c01f801700023fe4a6a81ab0eca250c5c9825b155624c480d80bb14dd009e00b81ab00b6096c01f80010156009c7fc8e42804f1e3c2df8ed30ec6250c4a68b931c1e3c040574025a3d602d200bc05b002e259460380910ec61d9c0a2830900d1005e0138047002e096c01f867d0ec6390c4a2894d180e02ac60c8c1d1c1e535401280298f4a2e9c7ca838b07121b5c3fb4027808e005c02d861b04b600fc36d86e9012e02bca6a8763129a383c4a28c1d18321bac37486d70daa1cb460b8259015200960148025004e46ac4c240b58496148c1bc8796815f1d8c4a288bf0f1e3b4c05585bf1bde406c42a90a5094612da054c1611126181203ecbe91329011e00b805b04b600fc00083e3008e01964c8876312f225144a68c070f3a1e9460e8e0f174e3b4c1c486d509ce535452987ed0dae0a0c24d404780020f8c00b803f0dd61ba44c88763129a383c36b86d50e5a011a00bc01712ca301c054401780022a3402d861b007e019405780a9128a2e7c03e88d7002d01f630d842116ce01f40a287150e26390c106801309ba2e22057c03f151a2694357825b15324d7c3ce87531da6535452e876718ae25145cf8c1d1dca02b619c891e80cb0004546805b0db601940548945173e01f446b84dd161501f630d807d187e108410282031dde28cc655820d0af64d5c086810b0846004a032c6db00022a344d2805b0c361abc12d803f1532406c53780970ec6252c4a1894d00ca2f7c5f28e0f1786412c7ca94d507f6247c4bf826d04d2079c0fe82131491025e3338beb0289016e007805b012d02ae3c8878f0a1a3d62054cdb91465025e04b8965180e1d8c6dc867d1465025e01f85471b121c9204ac67d0dae2e7c6f48def17e60d4c3f6882711664f6a02dc32904b600fc04a80970f0214143c78bc30b7e53543b38bb3128a250c4a688bf1726383c02d8c7d1f4603841c58f01096e316c852409784b602ea04ac25b007e00045458a8d1b122594603876717865352047ceb907220a44054408d8faa22fc60e8781218619ac19c88cf011a0012045c5050b924ea2044cae114d9021624b891e80ff1e04261859680fb10844bf407b897e2322034c61b0d3607f40cc4045aa62092a01bca3f272e3afa018c001003b0e0407440198a0a3b8a00ac0f10df50046008882b09ea260a002c2c70fbd00060008005007a001400c800100aa0324002822b003a06ac00c800100aa00541998361014a00c40228069111623cc7cc803703c2067c13b82211fc2067c70d82ab076d01a600080310032029402a8005002a0ccc00e86af00d2073a037c78902524f9a034cc1d06c20b1416d81cb04561b5c43d8609058a1e2413b827111b61b540034045839e18241b082c50f1209dc0fd850b11b620ec445890d11363e640228deb0dae1b544f6849b0f8e21942078c5280630014007401d8032000402a8005002a0ccc1b080a50c6e00c4184830b05ee09e414c81fb0a16003c00e8d3910fa0fec5f78ac30abd00c60008005006200f6020800e8063001400c800100aa00541998031111623cc427836104560bdc01e886d10f2003c30d8069003a09e47908ebf0702079c984924912760c1a00ec61b0e220bdc02a82c503fa2fac00e8d390d36254c84586c880d318dc19982c50386074413c8299003900f619983610456011417b8f990c6e0b1413b896105b609e414c81d3007a003c388861b1a722fac3af869b07a210ac06084bb0f8d01161c1908e807b08ac13b87f719ea0782018c6370032000402a8005002a0ccc1b082c5183a21ec4b082db04f2070c14c800f003b02943c487110c361d7c07681f703824c24118884a8013) (ReplayFast.packedGroup 6 0x33c6bb84e880a33b4492e861306ae0d6c2748395049a004c03c848b0a460852025c3f5123d01260ce83650761011e304866b0ece250c5c9894518960d4c89888b30fd900fe7078c2c8063172c2ea402d8b821e0463e847b08be2ff401288f3128a17fc1d38766804b14145cf8030803f141463e85c11b9100760078017003a007c2298d470059007e000801d15222ad430589ad002e25144a68b9f183a22fc707801f0f0a14142e08b150032236c29a802529aa29840138029078619ac016c0c3155d009605985c10a0a1e1439582d11f2a34bc2cb80510bf5007e4a68e0f128a000400e8a91156a26b47ca801f29aa29840128aaf0cd61b4c0148751008e28dc4a68c15128a30745cf80df0ace262a014c3ad0da62e7c305835300c9009600e801f14c253540008a91129a383c7ca8c15128a30745cf8ab5135a005c016802500521a0c342803e80532a444a289ad183a00a2016c94d1c1e3e5460a894b115e251460e8b9f135a1d640248a37033e374c4c5900f0ff500965488025156900a63a98339008e030c52640258c16430c46d82c901860f0c0148a4c803f000400e8ab500c2007c016826e803f000400e8a91156a26b400f8aaf004a00b4539804b146e251433586d1129a383c7ca887b1a5e1b4c2df852b08c64ccc60283491161012e2ad8943128a182c4d688db07e60b3451b866b0da20b444a68e0f1f2a253c3f08c15033e34bc36985bf08c61a4422e881110861e5499981d506be0edc1d8820f070a3092016ceff15221b444a68e0f1f2a253c3f089ad005900964a2800115222abc33586d105a225347078f95173e250c30589ad1a562a7446d909d01720094539805b07e603f436983aa804b0004548909d065228dc07e804a803f005c000801d003e030c1e1401f946e00944a68e0f1a5e16fc043801f070235cc0dc4025928a2a4455a86d105a225347078f95129e1f845cf89430c1626b46958a9d11b6427446480b9004a29cc16580c3149a1b4c23183ab137203f443584090f8d019645888db0592117429b82d7266500b6168832901d20e04016404b80022a444a18be5155e26ac168804b00c30c6c51b405b8c1619ac4a18be51356251446d894b164a245c5cf82cd0596016c8a3864510de1fb4369889301a5016e20689130f9a08ec37888b919fd012e4a28aaf0cd61b444a787e112862f944a58b25173e26b4047874b2252220423185850f8d011e4a28b9f0ea23b943a9894d1c1e252c5ef8c1d1832009c06a81d10aca037c9998bbf0fd2011a012ca91128a2e7c77289ad004a28da023c531009500fe4c58a3680531b4c0e8845d26650096168894f0fc225145cf832901d20e04894819f04ce268a00ec029003a005c000803f008e0ab4498876723822aa418494d5004a29f2023c0290002005c00e8781007e36e4282872b0c1617043b391c1061e011c4b2896312d211b464a8839117e383c29a80190b2e17ec059805188e613c4071880f1189011e2e085050f021e743d0845f20361bcc1d384b70bfe2ff447a88f3192a00c645f853515924292014c9431726007422f80170e5600040148a8b0a0a1704498892280531e044a18b930f3a251445f80170e56129c37988c10052119c4a68e0f128a2e7c2e08b15252500a600089910052067c514402992862e4c4a68e0f201e014200ec029003a36e43b1866b145d0076000802900b625347078f95128a307400b872b008e2684554866b003a1d4c1fa8065000200a402d89431726120c0238aa90cd600741fa89a1129a383c7ca901b129e1f841688031078a3f14016c74b11020ec200ec01d0ab6250c5c9802900022c0402d8483008e2aa450f866b134225347078f952036253c4a287a11bde312c01887b50faa1fb4a6a8a5b105a205c01683530262040c413916903a61f341f0887e803b250c5c980290002005c3958b0100b6011c5548a1f134225347078f9517ca251460e8b9f152e553c28189ab08b23b940308753003a01960568a5a803b000400b872b00522c044a2894317262534707805b0906011c5548a1f17ca553c54b8503135611645cf8ee500c23e5480d894f0fc2019400e87a480cb0b44554879b078a26ac4d0874b1d0e220410c40619bde236c4e280b9050e180a023c94d1c1e3e544a18b930efe34043ce8def133a011a02dca8b0bc62a22014c017005236e48e0876706125354a6e8025144d00a6014801712862e4c80d805b09ba0184536809909fe083457d820507260c1c1a885712019018600093250702007e26e801f0ebe0d44106405b929a383c7ca8943128a30745cf8637002e1cac03e805b152e140c772806114b60194033c753015901965c9879d11de37bc57c801480c325145cf805b152e140c772894317ca0004aa780f91726151c4a68e0f1f2a253c3f08017187603a45238381063204f202dc945173e01f44a68e0f1f2a250c5c9877f0f3a37bc023c951075900b64a68e0f182a251460e86711a5d00a60008a8b005200b44b28c07007f36e4514402d89ba0004545877f20361e84532838101cd00a60008017005247043e7876714ea28fc184802529a900a60008a850efe005c3958945128625344a78c1d17262f9470787e120361e744778def0f42299437989510f6a0e0446088e9102e03a401694d5005100b63418685104628fc24b81fd24ba))) (q (q (ReplayFast.packedGroup 6 0x13b41df8b4e802f000c05285c1002d00760368002802f000c16887990002005c02c8d2a802f000c05285c505a2016400a800114ca000c006804107c61d8c4a180a50f120fcc5f28945151a26445428e8900ae2a24502840d11b60b344be400d800604d41b182d1014e003200ac00300020e5c074400b8122017c3b140038002005c00e800b003e000c0f4850505621e040f182770d5e1cac00a802106660d9c80d82c51626258c11c88da804317043c083290042258c4b4803f0025008619485c10a0a1e0422f88ef0f42004c44588f31e0217fc2fd816f075227140318019118e010c1d380a080272e7c5828012802b17042828781162a231c4668b9f17262c64479845f11de3c042ff8f4912460584304866d03a62d2a001c01f0016005c00e8001000653543b38945173e2a4453085050b8214cc94a80d9011625347078c2d135a3074357872b003226cc675806700272e7c282853307c2430c50880248007000400f800b002e0074a6a876712862e4c3c0879d11de31f44a68e0f128a22fc60e86af0e56117c80d802714a6000c7808daf0bfe12dc00a819d074a2ff4404866b0c12004c3ac8fd305b9004e2cd8b692261000e39586af0ece250c5c9901b004e294c4c88781129a383c4a288bf183a17142e180130eb216442c78339057e126c0018dd9096d004e2e185c50ece250c5c9901b0e561abc0138a6514a6264422f87810f3a23bc63e894f0fc2252c5928945183a004c5448a050cd6365423d91311012126c1648e0906d60234157932280270e043b3894d1c1e250c5c9894b17be1abc39586371626008400a8a3f272e12ec5fa8c230d0a004c54283a9021a2bf4109401f8016000400f81e90a0a0ac43c085c105a20074357802d0666406c27c896512c625a42368c95117e383c29a85331dca42942cb8d2f07c202c425e847901c6203c45e402d8016000400f81e90a0a17041588375008623c409f401f803e01840058001003e2a442e085050ece25145cf8533129a383c45f8943252a26b400e86af1dca0f840168a730f120fcc2cb90a50bf612f423c80b1123500b6000801f00162a4494a80d10b820dd4177831f02e1007e01983190016007435780170e56000401a85050f0217040168387203613e47e3801f12c6128421e88bf0b2e0ef425e847915be13c2016c5c10a0a1e04016896512c625a464a88bf1c1e00c429a85330b2e429461685fb077a22ec564402d8b8214143c0845f18fa23bc3ce802d074e005426280f4804f17042828781128631a45c98026806b00d451f8b131a8e2a22019c00b002e0074357872b00021d9c4a18b9308be00d42828032806b250c5c9901b14ca215c2df8daf145100ce2e08923203600b2013c02d1245002e00e80170002009c15881e900a20ccc1c3800b0316078a005c027002e0074028833305621cac000807d039e18240238309007201d424b850d090a002c26e8033006a083488493b70601002e1c3903912d2383c4b281cf0f0607a413b81fb05d6140c6a98c4918be0b34165840d001623142788c170c06067c0224047804e005c00e82b100a20ccc1c3903912d61f8401c850d0f2a0d7c0ec4045a07225945f781cf0f0607a413b81fb05d6140c6a98561059a0b2c0894039804e0ac400b801d00a20ccc1c3903912d2383ca7a85bf027d009e00b801d00a200040138a9114e60fac3b18945183a00e40838a6106c2095a01cc02700022a4400e83eb0ec62534707894b164a005c0288a7300b62abc1688049008e0e041c283831f2a00e42df808700f217ec2608c52807353d401c8485008a1b6c3828703065e08340c381e7011d0116a7a848500ee0144022929905361b1201cc06900721b6c0f3832e8093009c030404787d61d8c4a787e1129a383c0288a7300921d2c02385bf1a5e28da023c9ad0d5e1cac04294f4807353d403f8069090a06143814027802e007402886af0e560004025838707120e2c4c48a6500ca53545278767007225145358b9f183a19ac01380470ea60fd405640478c1219ac3b389431726251460c8c4b06a6011c3ea8827000a074c674406580a20e1c532806506362892032c38700a201f45358d47129a383c4a18b9312962c9433582d107160e241c08f9500ca1e6c9868c5303ce021ca7a807f090a01143828703041a061c047d41700690116a7a848500ee01d414e80452532188c1a08c40810f351c4a68e0f1f2a16fca7c807880ff53d403484850e06494c1ac40658cd60b440288c4b172a1b6c14e807929ea01a403a8077090a011494c86c50c46310414d83408097005c00e80510d5e1cac032807f010e53546a38943172640e46a3894f0fc2250c5c98a4f131219ac3a58a0f00961e82043c07f00ca005c00e8087063607740288a24810f01443b389431726406c04340798a46143403c825f0f8e201c3b38945173e0f04335880108c63494a778e56810f253c3f0894d1c1e250c5c982d1131219ac3a58bf707ea287c3d28f950dee220407b407f802e0074028800100fe53543b389431726545c01cc0510dfe016c58584dd09d2035c01c407f802e0074028807d14d641e418d8a2e80fb1bfc30d8b0b0d82147428c8069a9ea01d4019875d0089019600b801d00a20004532805b03ba2a2202dc6ff0c362c4c3608367090a2c2c28c94f480a30334028850d090a) (ReplayFast.packedGroup 5 0x40018363151a264400586d509360072008c00d0002281400594d50ece250c0018055002201041b18a8b00562b9c5324011801653543b3894d1c1e000c052801b0002000c005805529aa00343b38945129624b4592894317ca25347078a8d014a22bc4c88a890cd61b5c0388011150a4cc460a80170ea6005436a849b003a05cc4098b0d1d6219e43f2835f24ba2efc04d93970216327a00ec3970fce21946ce81e713f60c1c07c8a2904fa067c08f82090099005e4a2894b164a250c5f2894d1c1e2a340528991151219ac36b8011150a4cc4502894f0fc222fc861801711b648b4164801d02e60204041819710260174807867908c60d7c3f783b1077a054a00ec94521861b544a58b25128a22fc231849b180a1fbc432812d18a60efc2cf40118dae2a243358991014a3b2c744801b00e603e42068d9d0daa079c2b280050b420052006c0210002000c01286370016535402a80a5001a1ef402083630e0e093c700801d002255143b48945173e2f2c04595450ed2251460e808900524fb2006c02529aa015401387110c36025c3578055014a53543b38945173e022c00c8bcb129a383c4a18be5117e1e6400686d708c61df460288b5003e1e242e09295185a14cc9df8ac907c22f3a00fc767128a2e7c0458c19003e430c89882c908ba1ff2006c637014a235c6168cd5001a2d9454c4027804a02943b38945173e25347078943117e009c869932a804f2f9431b80a5185a0bdc0068a98804300040018021004b1e6417b8d2a8043000400594d50ece250c001805500422a343de80410e0e380454585b314c900863b3894317ca252c5ef80a51cd6008469c83fb1d121184542402183ce07f401b401f8eae1d9c4a28c1d173e006419c90c30c1a0f2416f8627005d00763c285c113422a5c07f8bb3158a3e8c3b380e107ce0f8448a894d11922efc707836b241e159403d9134802f28145448a8d245a299200aca051f7a2992005c003046e000c0528001001607a40fd8277002a0ccc00e81cf002e010411581e10c12170405187890a0a024c69783e711e61b5c01d401d8016007400740178016003a006c5c10a6614d47448ecb241e04447c78d810201002e001800d00d6007c00180a5002e0034020800b128a25347078943002a00740d58139004a14143c483f3173e14cc1f0853517962f9445f80ff185a008430489b900a500962828945173e14d44a68e0f12862f9453381111449008654a8e891d96483c0888100803f005c00a8003001a010435782d1014a1e640008a8d07c629943b189451286253445f8e0f00b24efc5f28789132234ac54283f31d120e8c2fd85970256)) (q (ReplayFast.packedGroup 4 0x1704282819f01be14b427e8c7f04d60744011400fa77e09dc3cc82c50666003c58687e50bf609fc2768391142a013a007c6db1b3a079c8da8813001d003600680a4800b000c00080a50016015400380110456073c30481e90b82141413b8b9f183a1b5c0458019160a14cc2b2891507c21174002800f05b606941af836106660e5c59090c7013e027411888130d8206cc31081e7026d004600180070002002c02a80a503d20bdc006c5c103f6368c0f0400981c20db45d14007800e002ca6a800d0ece250c5f289450006015405280090006002c02a8b9f014a022c5e5850500820d8c580802b04de236c16282c92a3e29ac2e08b150146110a004c767128a2e7c00c808b179614144a68e0f12962c9460e81ab0b82434c6168fa30a6624541f08ceb0012004419c801f0e9e247c9df89c9145d00465cf85c117961d4c0094009973e022c5e587850051001e000800b29aa00343b3894d1c1e30544a58b25115e24b44a2887b183a000c02a80a50f3226445028a890cd600443ac8d2b0a26144419c8363151a1b2c0388a8b0012006c0034009932202940b9819700de204c0ba8a650cf21be43f740078002000c0528991001601543cc8d2b06c62a343658c1d0eb20ce428887510cd621ec00a8a6519d600241c181cb03e2001c27187d4802b) (q (ReplayFast.packedGroup 1 0x1c008822b035607a42e085050f32001444588f3121a30b49df800d001e0674507836d00120edc1628c90801f08ac05285c1185a073c36a800f03c2) (ReplayFast.packedGroup 0 0xe000c01e80070006002c02a80c90002000c052800b00aa))))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2108816 : (runProg 6 (evenMask 217) (s2108816,get4 s2108816 0) p2108816).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H4_R1_H2_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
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
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z255 := (m.upC 5 0 [7, 13] (by decide))
  have Z256 := (m.upC 5 0 [7, 21] (by decide))
  have Z257 := (m.upC 5 0 [7, 37] (by decide))
  have Z258 := (m.upC 5 0 [1, 13] (by decide))
  have Z259 := (m.upC 5 0 [1, 21] (by decide))
  have Z260 := (m.upC 5 0 [1, 37] (by decide))
  have Z261 := (m.upC 5 0 [13, 21] (by decide))
  have Z262 := (m.upC 5 0 [13, 37] (by decide))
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
  have Z295 := (m.upC 6 0 [14, 22] (by decide))
  have Z296 := (m.upC 6 0 [14, 38] (by decide))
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
  have Z377 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z382 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z383 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z385 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z386 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z403 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z409 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z412 := (m.upC 8 1 [12, 0, 40] (by decide))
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
  have Z453 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z454 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z457 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z466 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z471 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z473 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z487 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z499 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z500 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z512 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z513 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z529 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z530 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z533 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z549 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z586 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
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
  have Z630 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z631 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z642 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z647 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z648 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z650 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z651 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z653 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z656 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z664 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z667 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z668 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z670 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z676 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z677 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z679 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z682 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z686 := (m.sepC 14 (by decide))
  have Z688 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z691 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z697 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z700 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z703 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z709 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z723 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z726 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z727 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z729 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z730 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z732 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z735 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z742 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z745 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z800 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z828 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z834 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z837 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z846 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z847 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z849 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z866 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z872 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z873 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z876 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z882 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z895 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z911 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z924 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z925 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z926 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z928 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z929 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z931 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z933 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z937 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z939 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z942 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z957 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z963 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1006 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1011 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1017 := (m.upC 20 0 [22, 16, 52] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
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
  have Z1054 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1055 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1071 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1073 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1074 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1076 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1077 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1086 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1089 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1091 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1095 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1097 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1100 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1105 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1110 := (m.sepC 22 (by decide))
  have Z1113 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1116 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1118 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1120 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1122 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1124 := (m.upC 22 0 [20, 30, 6] (by decide))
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
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1214 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1215 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1234 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1235 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1237 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1306 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1316 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1356 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1373 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1374 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
  have Z1386 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1387 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1388 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1389 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1390 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1391 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1392 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1393 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1394 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1395 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1403 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1405 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1410 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1416 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1429 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1433 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1436 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1438 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1439 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1440 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1443 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1445 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1449 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1456 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1462 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1468 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1476 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1477 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1478 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1479 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1480 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1481 := (m.sepC 29 (by decide))
  have Z1482 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1483 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1484 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1486 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1487 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1492 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1493 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1506 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1512 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1513 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1514 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1516 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1517 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1525 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1526 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1528 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1536 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1537 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1543 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1544 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1560 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1571 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1572 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1573 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1575 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1576 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1578 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1579 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1590 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1593 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1601 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1608 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1655 := (m.upC 32 0 [34, 40, 0] (by decide))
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
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1720 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1721 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1724 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1730 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1743 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1745 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1747 := (m.upC 34 0 [35, 32, 38] (by decide))
  have Z1748 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1749 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1757 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1758 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1772 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1773 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1774 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1775 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1783 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1805 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1806 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1834 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1843 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1876 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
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
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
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
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1946 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1952 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1977 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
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
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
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
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2298 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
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
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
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
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2528 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2531 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2617 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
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
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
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
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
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
  have Z3353 := (m.bitC 3 2 (by decide))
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
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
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
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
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
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3623 := (m.bitC 32 1 (by decide))
  have Z3625 := (m.bitC 32 2 (by decide))
  have Z3629 := (m.bitC 32 4 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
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
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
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
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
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
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3865 := (m.bitC 60 0 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 1 0 2 0 (by decide))
  have Z3896 := (m.pairC 1 0 2 1 (by decide))
  have Z3897 := (m.pairC 1 1 2 0 (by decide))
  have Z3898 := (m.pairC 1 1 2 1 (by decide))
  have Z3899 := (m.pairC 1 0 7 0 (by decide))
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
  have Z3915 := (m.pairC 1 0 35 0 (by decide))
  have Z3916 := (m.pairC 1 1 35 0 (by decide))
  have Z3917 := (m.pairC 1 0 41 0 (by decide))
  have Z3918 := (m.pairC 1 1 41 0 (by decide))
  have Z3919 := (m.pairC 1 0 42 0 (by decide))
  have Z3920 := (m.pairC 1 1 42 0 (by decide))
  have Z3921 := (m.pairC 1 0 44 0 (by decide))
  have Z3922 := (m.pairC 1 1 44 0 (by decide))
  have Z3927 := (m.pairC 1 0 50 0 (by decide))
  have Z3928 := (m.pairC 1 1 50 0 (by decide))
  have Z3929 := (m.pairC 1 0 52 0 (by decide))
  have Z3930 := (m.pairC 1 1 52 0 (by decide))
  have Z3931 := (m.pairC 1 0 55 0 (by decide))
  have Z3932 := (m.pairC 1 1 55 0 (by decide))
  have Z3933 := (m.pairC 1 0 59 0 (by decide))
  have Z3934 := (m.pairC 1 1 59 0 (by decide))
  have Z3937 := (m.pairC 1 0 62 0 (by decide))
  have Z3938 := (m.pairC 1 1 62 0 (by decide))
  have Z3939 := (m.pairC 2 0 7 0 (by decide))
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
  have Z3955 := (m.pairC 2 0 35 0 (by decide))
  have Z3956 := (m.pairC 2 1 35 0 (by decide))
  have Z3957 := (m.pairC 2 0 41 0 (by decide))
  have Z3958 := (m.pairC 2 1 41 0 (by decide))
  have Z3959 := (m.pairC 2 0 42 0 (by decide))
  have Z3960 := (m.pairC 2 1 42 0 (by decide))
  have Z3961 := (m.pairC 2 0 44 0 (by decide))
  have Z3962 := (m.pairC 2 1 44 0 (by decide))
  have Z3967 := (m.pairC 2 0 50 0 (by decide))
  have Z3968 := (m.pairC 2 1 50 0 (by decide))
  have Z3969 := (m.pairC 2 0 52 0 (by decide))
  have Z3970 := (m.pairC 2 1 52 0 (by decide))
  have Z3971 := (m.pairC 2 0 55 0 (by decide))
  have Z3972 := (m.pairC 2 1 55 0 (by decide))
  have Z3973 := (m.pairC 2 0 59 0 (by decide))
  have Z3974 := (m.pairC 2 1 59 0 (by decide))
  have Z3977 := (m.pairC 2 0 62 0 (by decide))
  have Z3978 := (m.pairC 2 1 62 0 (by decide))
  have Z3979 := (m.pairC 7 0 11 0 (by decide))
  have Z3980 := (m.pairC 7 1 11 0 (by decide))
  have Z3981 := (m.pairC 7 0 19 0 (by decide))
  have Z3982 := (m.pairC 7 1 19 0 (by decide))
  have Z3983 := (m.pairC 7 0 25 0 (by decide))
  have Z3984 := (m.pairC 7 1 25 0 (by decide))
  have Z3987 := (m.pairC 7 0 28 0 (by decide))
  have Z3988 := (m.pairC 7 1 28 0 (by decide))
  have Z3991 := (m.pairC 7 0 35 0 (by decide))
  have Z3992 := (m.pairC 7 1 35 0 (by decide))
  have Z3993 := (m.pairC 7 0 41 0 (by decide))
  have Z3994 := (m.pairC 7 1 41 0 (by decide))
  have Z3995 := (m.pairC 7 0 42 0 (by decide))
  have Z3996 := (m.pairC 7 1 42 0 (by decide))
  have Z3997 := (m.pairC 7 0 44 0 (by decide))
  have Z3998 := (m.pairC 7 1 44 0 (by decide))
  have Z4003 := (m.pairC 7 0 50 0 (by decide))
  have Z4004 := (m.pairC 7 1 50 0 (by decide))
  have Z4005 := (m.pairC 7 0 52 0 (by decide))
  have Z4006 := (m.pairC 7 1 52 0 (by decide))
  have Z4007 := (m.pairC 7 0 55 0 (by decide))
  have Z4008 := (m.pairC 7 1 55 0 (by decide))
  have Z4009 := (m.pairC 7 0 59 0 (by decide))
  have Z4010 := (m.pairC 7 1 59 0 (by decide))
  have Z4013 := (m.pairC 7 0 62 0 (by decide))
  have Z4014 := (m.pairC 7 1 62 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4038 := (m.pairC 19 0 42 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4053 := (m.pairC 25 0 42 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 59 0 (by decide))
  have Z4157 := (m.pairC 50 0 62 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4159 := (m.pairC 52 0 59 0 (by decide))
  have Z4161 := (m.pairC 52 0 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  intro h32 h44 h47 h48 h50 h54 h58 h59 h64 h76 h89 h91 h114 h122 h123 h125 h126
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := negOk (f:=f) (i:=47) (fun eq => h47 ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u27 := (R u91 Z1322 91)
  have u96 := (R u32 Z1587 32)
  have u112 := (R u48 Z2435 48)
  have u118 := (R u54 Z2753 54)
  have u57 := Z2912
  have u121 := Z2913
  have u62 := (R u126 Z3158 126)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2108816 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3390,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z937,Z3993,Z937,Z937⟩,Z1749,(R (R u48 (R Z2459 u47 47) 48) u64 64)⟩,⟨⟨(R u7 Z295 7),Z3602,(R u7 Z295 7),(R u7 Z295 7)⟩,⟨(R u7 Z1113 7),Z4110,(R u7 Z1113 7),(R u7 Z1113 7)⟩,Z1883,(R u50 Z2660 50)⟩,⟨⟨(R Z495 u27 27),Z3776,(R Z495 u27 27),(R Z495 u27 27)⟩,(R (R u91 (R Z1371 u89 89) 91) u123 123),Z2064,Z2834⟩,⟨⟨(R Z709 u47 47),Z3905,(R Z709 u47 47),(R Z709 u47 47)⟩,Z1534,Z2257,(R u57 Z3117 57)⟩⟩,⟨⟨⟨Z35,Z3436,Z35,Z35⟩,⟨Z988,(R Z4015 u76 76),Z988,Z988⟩,Z1780,(R u121 Z2531 121)⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3642,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨(R u71 Z1153 71),Z4135,(R u71 Z1153 71),(R u71 Z1153 71)⟩,(R u6 Z1918 6),Z2692⟩,⟨⟨(R Z553 u44 44),Z3823,(R Z553 u44 44),(R Z553 u44 44)⟩,(R u91 Z1405 91),(R u121 Z2106 121),Z2854⟩,⟨⟨(R (R (R Z790 u76 76) u96 96) u112 112),Z3929,(R (R (R Z790 u76 76) u96 96) u112 112),(R (R (R Z790 u76 76) u96 96) u112 112)⟩,(R Z1584 u96 96),Z2303,(R (R (R Z3234 u47 47) u59 59) u64 64)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3491,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R Z1027 u5 5),Z4038,(R Z1027 u5 5),(R Z1027 u5 5)⟩,(R Z1820 u44 44),(R Z2616 u59 59)⟩,⟨⟨Z391,Z3689,Z391,Z391⟩,(R Z1214 u96 96),(R u7 Z1968 7),(R (R Z2747 u118 118) u125 125)⟩,⟨⟨Z622,Z3854,Z622,Z622⟩,Z1449,Z2147,Z2905⟩,⟨⟨(R Z840 u89 89),Z3947,(R Z840 u89 89),(R Z840 u89 89)⟩,(R u1 Z1655 1),(R u48 Z2330 48),(R u126 Z3301 126)⟩⟩,⟨⟨⟨(R u6 Z262 6),Z3524,(R u6 Z262 6),(R u6 Z262 6)⟩,⟨(R u6 Z1060 6),Z4062,(R u6 Z1060 6),(R u6 Z1060 6)⟩,Z1843,(R Z2644 u123 123)⟩,⟨⟨Z440,Z3735,Z440,Z440⟩,(R Z1294 u58 58),Z2011,Z2810⟩,⟨⟨Z656,Z3881,Z656,Z656⟩,(R u32 Z1482 32),(R (R (R Z2193 u44 44) u47 47) u59 59),Z3052⟩,⟨⟨(R Z895 u114 114),Z3971,(R Z895 u114 114),(R Z895 u114 114)⟩,(R u50 Z1701 50),Z2419,Z3339⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3413,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z951,Z3997,Z951,Z951⟩,Z1757,(R u57 (R u50 Z2490 50) 57)⟩,⟨⟨(R u71 Z302 71),Z3614,(R u71 Z302 71),(R u71 Z302 71)⟩,⟨(R u7 Z1122 7),Z4117,(R u7 Z1122 7),(R u7 Z1122 7)⟩,Z1890,Z2664⟩,⟨⟨Z513,Z3783,Z513,Z513⟩,Z1375,(R u57 Z2074 57),Z2838⟩,⟨⟨(R u71 Z729 71),Z3911,(R u71 Z729 71),(R u71 Z729 71)⟩,(R u32 Z1543 32),(R (R Z2274 u76 76) u112 112),(R u57 Z3124 57)⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3443,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z1000,(R Z4021 u76 76),Z1000,Z1000⟩,Z1789,(R u54 (R u50 Z2547 50) 54)⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3652,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨Z1163,Z4153,Z1163,Z1163⟩,(R u54 (R u6 Z1924 6) 54),(R Z2696 u114 114)⟩,⟨⟨Z596,Z3827,Z596,Z596⟩,Z1428,Z2117,Z2858⟩,⟨⟨(R u1 Z798 1),Z3933,(R u1 Z798 1),(R u1 Z798 1)⟩,(R u32 Z1595 32),Z2309,Z3245⟩⟩,⟨⟨⟨Z162,Z3501,Z162,Z162⟩,⟨Z1035,Z4044,Z1035,Z1035⟩,Z1827,Z2621⟩,⟨⟨(R u65 Z405 65),Z3708,(R u65 Z405 65),(R u65 Z405 65)⟩,(R u57 Z1226 57),(R Z1979 u47 47),(R Z2752 u125 125)⟩,⟨⟨(R Z630 u69 69),Z3861,(R Z630 u69 69),(R Z630 u69 69)⟩,Z1453,Z2154,(R Z2909 u118 118)⟩,⟨⟨(R u50 Z849 50),Z3955,(R u50 Z849 50),(R u50 Z849 50)⟩,(R u65 Z1673 65),Z2336,Z3319⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3550,(R u70 Z272 70),(R u70 Z272 70)⟩,⟨(R u54 (R u6 Z1073 6) 54),Z4081,(R u54 (R u6 Z1073 6) 54),(R u54 (R u6 Z1073 6) 54)⟩,Z1849,(R u50 Z2648 50)⟩,⟨⟨Z453,Z3742,Z453,Z453⟩,Z1312,(R u48 Z2022 48),Z2814⟩,⟨⟨(R u70 Z670 70),Z3885,(R u70 Z670 70),(R u70 Z670 70)⟩,Z1487,Z2201,(R (R (R Z3076 u44 44) u58 58) u59 59)⟩,⟨⟨Z902,Z3977,Z902,Z902⟩,Z1715,Z2424,Z3353⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3422,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z972,Z4005,Z972,Z972⟩,Z1768,(R u57 Z2499 57)⟩,⟨⟨(R u71 Z310 71),Z3618,(R u71 Z310 71),(R u71 Z310 71)⟩,⟨(R u7 Z1130 7),Z4122,(R u7 Z1130 7),(R u7 Z1130 7)⟩,(R Z1901 u69 69),Z2678⟩,⟨⟨Z528,Z3789,Z528,Z528⟩,Z1389,(R u57 Z2081 57),Z2843⟩,⟨⟨(R u32 Z742 32),Z3917,(R u32 Z742 32),(R u32 Z742 32)⟩,(R Z1560 u27 27),Z2283,(R u126 (R (R (R Z3206 u118 118) u122 122) u125 125) 126)⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3456,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z1004,(R Z4027 u76 76),Z1004,Z1004⟩,Z1798,(R u50 Z2557 50)⟩,⟨⟨(R u1 Z373 1),Z3658,(R u1 Z373 1),(R u1 Z373 1)⟩,⟨(R u32 Z1178 32),Z4158,(R u32 Z1178 32),(R u32 Z1178 32)⟩,(R u70 Z1940 70),(R u54 Z2703 54)⟩,⟨⟨(R Z604 u5 5),Z3831,(R Z604 u5 5),(R Z604 u5 5)⟩,Z1433,Z2135,Z2865⟩,⟨⟨(R u1 Z811 1),Z3939,(R u1 Z811 1),(R u1 Z811 1)⟩,(R (R u32 Z1610 32) u64 64),Z2317,(R (R Z3258 u123 123) u125 125)⟩⟩,⟨⟨⟨(R Z189 u76 76),Z3510,(R Z189 u76 76),(R Z189 u76 76)⟩,⟨Z1043,Z4051,Z1043,Z1043⟩,Z1832,Z2627⟩,⟨⟨Z421,Z3715,Z421,Z421⟩,Z1269,(R u71 Z1994 71),(R u54 (R u50 Z2759 50) 54)⟩,⟨⟨(R u6 Z638 6),Z3865,(R u6 Z638 6),(R u6 Z638 6)⟩,Z1462,(R Z2164 u122 122),(R u57 Z2924 57)⟩,⟨⟨(R u50 Z860 50),Z3959,(R u50 Z860 50),(R u50 Z860 50)⟩,(R u65 Z1681 65),Z2360,Z3323⟩⟩,⟨⟨⟨(R u70 Z276 70),Z3566,(R u70 Z276 70),(R u70 Z276 70)⟩,⟨(R u70 Z1086 70),Z4087,(R u70 Z1086 70),(R u70 Z1086 70)⟩,Z1860,Z2652⟩,⟨⟨(R Z468 u76 76),Z3758,(R Z468 u76 76),(R Z468 u76 76)⟩,(R (R Z1319 u89 89) u122 122),Z2034,Z2819⟩,⟨⟨Z682,Z3897,Z682,Z682⟩,Z1512,Z2214,Z3097⟩,⟨⟨(R Z924 u27 27),Z3981,(R Z924 u27 27),(R Z924 u27 27)⟩,Z1730,(R Z2430 u112 112),Z3376⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3430,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z977,Z4009,Z977,Z977⟩,Z1774,(R u57 Z2506 57)⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3625,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨(R u71 Z1146 71),Z4128,(R u71 Z1146 71),(R u71 Z1146 71)⟩,(R u6 Z1909 6),Z2682⟩,⟨⟨(R Z549 u44 44),Z3810,(R Z549 u44 44),(R Z549 u44 44)⟩,(R u32 Z1393 32),(R u121 Z2098 121),Z2847⟩,⟨⟨(R u32 Z751 32),Z3921,(R u32 Z751 32),(R u32 Z751 32)⟩,Z1575,(R Z2298 u47 47),Z3211⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3477,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1017,Z4032,Z1017,Z1017⟩,Z1805,Z2604⟩,⟨⟨(R u1 Z382 1),Z3665,(R u1 Z382 1),(R u1 Z382 1)⟩,⟨Z1196,Z4164,Z1196,Z1196⟩,(R Z1952 u118 118),Z2738⟩,⟨⟨Z613,Z3837,Z613,Z613⟩,Z1439,(R Z2142 u58 58),Z2890⟩,⟨⟨(R u65 Z828 65),(R Z3943 u76 76),(R u65 Z828 65),(R u65 Z828 65)⟩,Z1640,(R Z2326 u125 125),(R (R Z3263 u123 123) u125 125)⟩⟩,⟨⟨⟨(R u6 Z258 6),Z3517,(R u6 Z258 6),(R u6 Z258 6)⟩,⟨(R Z1053 u69 69),Z4057,(R Z1053 u69 69),(R Z1053 u69 69)⟩,Z1837,Z2636⟩,⟨⟨Z431,Z3721,Z431,Z431⟩,Z1286,(R u71 Z2002 71),(R (R u54 Z2777 54) u62 62)⟩,⟨⟨(R u6 Z648 6),Z3871,(R u6 Z648 6),(R u6 Z648 6)⟩,(R Z1478 u125 125),(R Z2169 u122 122),(R u57 Z2928 57)⟩,⟨⟨Z873,Z3967,Z873,Z873⟩,Z1687,(R u126 Z2365 126),Z3331⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3589,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨(R u70 Z1097 70),Z4104,(R u70 Z1097 70),(R u70 Z1097 70)⟩,(R Z1875 u5 5),Z2656⟩,⟨⟨Z474,Z3762,Z474,Z474⟩,(R u91 Z1354 91),(R Z2059 u112 112),Z2824⟩,⟨⟨(R u7 Z694 7),Z3901,(R u7 Z694 7),(R u7 Z694 7)⟩,(R u126 Z1517 126),(R Z2221 u123 123),(R (R Z3101 u122 122) u123 123)⟩,⟨⟨(R u91 Z929 91),Z3987,(R u91 Z929 91),(R u91 Z929 91)⟩,(R Z1745 u114 114),(R u48 Z2450 48),Z3384⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3408,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u91 Z939 91),Z3994,(R u91 Z939 91),(R u91 Z939 91)⟩,Z1751,(R (R u48 (R (R Z2460 u44 44) u47 47) 48) u64 64)⟩,⟨⟨(R u7 Z296 7),Z3603,(R u7 Z296 7),(R u7 Z296 7)⟩,⟨(R u7 Z1116 7),Z4112,(R u7 Z1116 7),(R u7 Z1116 7)⟩,Z1884,(R u50 Z2661 50)⟩,⟨⟨(R Z499 u27 27),Z3778,(R Z499 u27 27),(R Z499 u27 27)⟩,(R (R u91 (R Z1372 u89 89) 91) u123 123),(R u57 Z2067 57),Z2835⟩,⟨⟨(R u71 Z723 71),Z3906,(R u71 Z723 71),(R u71 Z723 71)⟩,(R u32 Z1536 32),Z2263,(R u57 Z3118 57)⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3437,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z992,(R Z4016 u76 76),Z992,Z992⟩,Z1783,(R u121 Z2532 121)⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3644,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨(R u71 Z1155 71),Z4136,(R u71 Z1155 71),(R u71 Z1155 71)⟩,(R u6 Z1920 6),Z2693⟩,⟨⟨Z580,Z3824,Z580,Z580⟩,(R u91 Z1410 91),(R u121 Z2107 121),Z2855⟩,⟨⟨(R (R (R Z791 u76 76) u96 96) u112 112),Z3930,(R (R (R Z791 u76 76) u96 96) u112 112),(R (R (R Z791 u76 76) u96 96) u112 112)⟩,(R u32 Z1589 32),Z2304,(R (R Z3235 u47 47) u64 64)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3495,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R Z1028 u5 5),Z4039,(R Z1028 u5 5),(R Z1028 u5 5)⟩,(R Z1823 u44 44),Z2617⟩,⟨⟨(R u65 Z396 65),Z3690,(R u65 Z396 65),(R u65 Z396 65)⟩,(R Z1215 u96 96),(R u7 Z1971 7),(R (R Z2748 u118 118) u125 125)⟩,⟨⟨Z625,Z3858,Z625,Z625⟩,Z1450,Z2148,(R Z2906 u118 118)⟩,⟨⟨Z845,Z3948,Z845,Z845⟩,(R u1 Z1656 1),(R u48 Z2331 48),(R (R Z3315 u96 96) u112 112)⟩⟩,⟨⟨⟨(R u6 Z263 6),Z3545,(R u6 Z263 6),(R u6 Z263 6)⟩,⟨(R u6 Z1063 6),Z4078,(R u6 Z1063 6),(R u6 Z1063 6)⟩,Z1846,(R Z2645 u123 123)⟩,⟨⟨Z442,Z3737,Z442,Z442⟩,(R Z1295 u58 58),(R u48 Z2013 48),Z2811⟩,⟨⟨(R u70 Z664 70),Z3882,(R u70 Z664 70),(R u70 Z664 70)⟩,(R u32 Z1483 32),(R (R Z2194 u44 44) u59 59),(R (R (R (R Z3073 u44 44) u58 58) u59 59) u64 64)⟩,⟨⟨(R Z896 u114 114),Z3972,(R Z896 u114 114),(R Z896 u114 114)⟩,(R u50 Z1705 50),Z2420,Z3341⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3415,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z952,Z3998,Z952,Z952⟩,Z1758,(R u57 (R u50 Z2493 50) 57)⟩,⟨⟨(R u71 Z303 71),Z3615,(R u71 Z303 71),(R u71 Z303 71)⟩,⟨(R u7 Z1124 7),Z4118,(R u7 Z1124 7),(R u7 Z1124 7)⟩,Z1892,Z2665⟩,⟨⟨(R u91 Z516 91),Z3784,(R u91 Z516 91),(R u91 Z516 91)⟩,(R u32 Z1386 32),(R u57 Z2076 57),Z2839⟩,⟨⟨(R u71 Z730 71),Z3912,(R u71 Z730 71),(R u71 Z730 71)⟩,(R u32 Z1544 32),(R (R Z2275 u76 76) u112 112),(R Z3129 u62 62)⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3445,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z1001,(R Z4022 u76 76),Z1001,Z1001⟩,Z1794,(R u54 (R u50 Z2548 50) 54)⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3653,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨(R u32 Z1168 32),Z4154,(R u32 Z1168 32),(R u32 Z1168 32)⟩,(R u54 (R u6 Z1925 6) 54),(R Z2697 u114 114)⟩,⟨⟨Z599,Z3828,Z599,Z599⟩,Z1429,Z2122,Z2859⟩,⟨⟨(R u1 Z800 1),Z3934,(R u1 Z800 1),(R u1 Z800 1)⟩,(R u32 Z1601 32),Z2311,Z3246⟩⟩,⟨⟨⟨Z163,Z3505,Z163,Z163⟩,⟨Z1037,Z4045,Z1037,Z1037⟩,Z1828,Z2623⟩,⟨⟨(R u65 Z409 65),Z3710,(R u65 Z409 65),(R u65 Z409 65)⟩,(R u57 Z1234 57),(R u71 Z1988 71),(R u54 (R u50 Z2754 50) 54)⟩,⟨⟨(R Z631 u69 69),Z3862,(R Z631 u69 69),(R Z631 u69 69)⟩,Z1454,Z2156,Z2910⟩,⟨⟨(R u50 Z854 50),Z3956,(R u50 Z854 50),(R u50 Z854 50)⟩,(R u65 Z1675 65),(R u48 Z2340 48),Z3320⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3559,(R u70 Z273 70),(R u70 Z273 70)⟩,⟨(R u6 Z1074 6),Z4084,(R u6 Z1074 6),(R u6 Z1074 6)⟩,Z1850,(R u50 Z2649 50)⟩,⟨⟨Z454,Z3746,Z454,Z454⟩,(R Z1316 u89 89),Z2023,Z2815⟩,⟨⟨(R u70 Z676 70),Z3886,(R u70 Z676 70),(R u70 Z676 70)⟩,(R u32 Z1492 32),Z2203,(R (R (R Z3077 u44 44) u59 59) u64 64)⟩,⟨⟨Z905,Z3978,Z905,Z905⟩,Z1720,Z2425,Z3372⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3424,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z973,Z4006,Z973,Z973⟩,Z1769,(R u57 Z2502 57)⟩,⟨⟨(R u71 Z311 71),Z3619,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨(R u71 Z1139 71),Z4123,(R u71 Z1139 71),(R u71 Z1139 71)⟩,(R Z1902 u69 69),Z2679⟩,⟨⟨Z529,Z3791,Z529,Z529⟩,Z1390,(R u57 Z2083 57),Z2844⟩,⟨⟨(R u32 Z745 32),Z3918,(R u32 Z745 32),(R u32 Z745 32)⟩,(R u91 Z1571 91),Z2285,(R u126 (R (R Z3207 u122 122) u125 125) 126)⟩⟩,⟨⟨⟨Z88,Z3458,Z88,Z88⟩,⟨Z1006,(R Z4028 u76 76),Z1006,Z1006⟩,Z1799,(R u54 (R u50 Z2560 50) 54)⟩,⟨⟨(R u1 Z376 1),Z3660,(R u1 Z376 1),(R u1 Z376 1)⟩,⟨(R u32 Z1181 32),Z4159,(R u32 Z1181 32),(R u32 Z1181 32)⟩,(R u70 Z1944 70),(R u54 Z2704 54)⟩,⟨⟨Z609,Z3832,Z609,Z609⟩,Z1434,(R (R Z2138 u44 44) u58 58),Z2869⟩,⟨⟨Z814,Z3940,Z814,Z814⟩,(R (R u32 Z1611 32) u64 64),Z2320,(R (R Z3259 u123 123) u125 125)⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3512,(R u6 Z255 6),(R u6 Z255 6)⟩,⟨Z1045,Z4052,Z1045,Z1045⟩,Z1833,Z2630⟩,⟨⟨Z424,Z3716,Z424,Z424⟩,Z1274,(R u71 Z1997 71),(R u54 (R u50 Z2760 50) 54)⟩,⟨⟨(R u6 Z642 6),Z3866,(R u6 Z642 6),(R u6 Z642 6)⟩,Z1468,(R Z2166 u122 122),(R u57 Z2925 57)⟩,⟨⟨(R u50 Z863 50),Z3960,(R u50 Z863 50),(R u50 Z863 50)⟩,(R u65 Z1682 65),(R u126 Z2361 126),Z3325⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3568,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨(R u70 Z1089 70),Z4089,(R u70 Z1089 70),(R u70 Z1089 70)⟩,Z1866,Z2653⟩,⟨⟨(R Z469 u76 76),Z3759,(R Z469 u76 76),(R Z469 u76 76)⟩,(R (R Z1320 u89 89) u122 122),Z2038,Z2820⟩,⟨⟨Z686,Z3898,Z686,Z686⟩,Z1513,(R Z2217 u123 123),Z3098⟩,⟨⟨Z925,Z3982,Z925,Z925⟩,(R Z1742 u114 114),(R Z2431 u112 112),Z3378⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3432,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z981,Z4010,Z981,Z981⟩,Z1775,(R u121 Z2525 121)⟩,⟨⟨Z315,Z3629,Z315,Z315⟩,⟨(R u71 Z1148 71),Z4129,(R u71 Z1148 71),(R u71 Z1148 71)⟩,(R u6 Z1912 6),Z2683⟩,⟨⟨(R Z550 u44 44),Z3811,(R Z550 u44 44),(R Z550 u44 44)⟩,(R u32 Z1394 32),(R u121 Z2100 121),Z2849⟩,⟨⟨(R u48 Z752 48),Z3922,(R u48 Z752 48),(R u48 Z752 48)⟩,Z1576,(R Z2299 u47 47),Z3226⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3479,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1019,Z4034,Z1019,Z1019⟩,Z1806,Z2606⟩,⟨⟨(R u1 Z383 1),Z3666,(R u1 Z383 1),(R u1 Z383 1)⟩,⟨Z1202,Z4166,Z1202,Z1202⟩,Z1958,Z2739⟩,⟨⟨Z616,Z3839,Z616,Z616⟩,Z1440,(R (R Z2143 u44 44) u58 58),Z2891⟩,⟨⟨(R u65 Z830 65),(R Z3944 u76 76),(R u65 Z830 65),(R u65 Z830 65)⟩,(R u1 Z1644 1),(R Z2327 u125 125),(R u126 Z3291 126)⟩⟩,⟨⟨⟨(R u6 Z259 6),Z3519,(R u6 Z259 6),(R u6 Z259 6)⟩,⟨(R Z1054 u69 69),Z4058,(R Z1054 u69 69),(R Z1054 u69 69)⟩,Z1839,Z2639⟩,⟨⟨Z433,Z3722,Z433,Z433⟩,(R Z1291 u58 58),(R u71 Z2003 71),Z2806⟩,⟨⟨(R u6 Z650 6),Z3872,(R u6 Z650 6),(R u6 Z650 6)⟩,(R (R Z1479 u89 89) u125 125),Z2170,(R (R (R u57 Z2929 57) u58 58) u59 59)⟩,⟨⟨Z876,Z3968,Z876,Z876⟩,Z1693,(R u126 Z2372 126),Z3333⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3591,(R u7 Z285 7),(R u7 Z285 7)⟩,⟨(R u70 Z1100 70),Z4107,(R u70 Z1100 70),(R u70 Z1100 70)⟩,(R Z1876 u5 5),Z2657⟩,⟨⟨Z478,Z3763,Z478,Z478⟩,(R u91 Z1356 91),(R Z2061 u112 112),Z2829⟩,⟨⟨(R u7 Z697 7),Z3902,(R u7 Z697 7),(R u7 Z697 7)⟩,(R u126 Z1525 126),(R Z2222 u123 123),(R (R Z3102 u122 122) u123 123)⟩,⟨⟨Z931,Z3988,Z931,Z931⟩,Z1746,(R (R u48 (R (R Z2456 u44 44) u47 47) 48) u64 64),Z3385⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3410,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u91 Z942 91),Z3995,(R u91 Z942 91),(R u91 Z942 91)⟩,Z1752,(R (R u48 (R Z2461 u44 44) 48) u64 64)⟩,⟨⟨(R u7 (R Z298 u5 5) 7),Z3611,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨(R u7 Z1118 7),Z4113,(R u7 Z1118 7),(R u7 Z1118 7)⟩,Z1886,(R u50 Z2662 50)⟩,⟨⟨(R Z500 u27 27),Z3780,(R Z500 u27 27),(R Z500 u27 27)⟩,(R (R u91 Z1373 91) u123 123),(R u57 Z2070 57),Z2836⟩,⟨⟨(R u71 Z726 71),Z3907,(R u71 Z726 71),(R u71 Z726 71)⟩,(R u32 Z1537 32),(R (R Z2271 u76 76) u112 112),(R u57 Z3122 57)⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3439,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z998,(R Z4018 u76 76),Z998,Z998⟩,Z1784,(R Z2537 u114 114)⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3645,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨(R u71 Z1156 71),Z4137,(R u71 Z1156 71),(R u71 Z1156 71)⟩,(R u54 (R u6 Z1921 6) 54),(R Z2694 u114 114)⟩,⟨⟨Z586,Z3825,Z586,Z586⟩,Z1416,(R u121 Z2109 121),Z2856⟩,⟨⟨Z792,Z3931,Z792,Z792⟩,(R u32 Z1590 32),Z2306,(R (R (R Z3236 u47 47) u59 59) u64 64)⟩⟩,⟨⟨⟨Z141,Z3498,Z141,Z141⟩,⟨Z1032,Z4042,Z1032,Z1032⟩,(R Z1824 u44 44),(R Z2618 u59 59)⟩,⟨⟨(R u65 Z399 65),Z3696,(R u65 Z399 65),(R u65 Z399 65)⟩,(R u57 Z1223 57),(R u7 Z1974 7),(R (R Z2750 u118 118) u125 125)⟩,⟨⟨(R Z627 u69 69),Z3859,(R Z627 u69 69),(R Z627 u69 69)⟩,Z1451,Z2150,(R Z2907 u118 118)⟩,⟨⟨Z846,Z3951,Z846,Z846⟩,Z1661,(R u48 Z2333 48),Z3317⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3546,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨(R u6 Z1069 6),Z4079,(R u6 Z1069 6),(R u6 Z1069 6)⟩,Z1847,(R Z2646 u123 123)⟩,⟨⟨Z443,Z3739,Z443,Z443⟩,Z1306,(R u48 Z2016 48),Z2812⟩,⟨⟨(R u70 Z667 70),Z3883,(R u70 Z667 70),(R u70 Z667 70)⟩,(R u32 Z1484 32),(R (R (R Z2195 u44 44) u47 47) u59 59),(R (R (R Z3074 u58 58) u59 59) u64 64)⟩,⟨⟨(R Z897 u114 114),Z3973,(R Z897 u114 114),(R Z897 u114 114)⟩,(R u50 Z1707 50),Z2421,Z3351⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3417,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z957,Z4003,Z957,Z957⟩,Z1760,(R u57 (R u50 Z2496 50) 57)⟩,⟨⟨(R u71 Z308 71),Z3616,(R u71 Z308 71),(R u71 Z308 71)⟩,⟨(R u7 Z1127 7),Z4119,(R u7 Z1127 7),(R u7 Z1127 7)⟩,Z1895,Z2666⟩,⟨⟨(R u91 Z519 91),Z3786,(R u91 Z519 91),(R u91 Z519 91)⟩,(R u32 Z1387 32),(R u57 Z2078 57),Z2840⟩,⟨⟨(R u71 Z732 71),Z3915,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1549,Z2276,(R u126 Z3200 126)⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3446,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z1002,(R Z4023 u76 76),Z1002,Z1002⟩,Z1795,(R u50 Z2551 50)⟩,⟨⟨Z368,Z3654,Z368,Z368⟩,⟨(R u32 Z1172 32),Z4155,(R u32 Z1172 32),(R u32 Z1172 32)⟩,(R u70 Z1935 70),(R Z2699 u114 114)⟩,⟨⟨(R Z601 u5 5),Z3829,(R Z601 u5 5),(R Z601 u5 5)⟩,Z1430,Z2124,(R u54 Z2862 54)⟩,⟨⟨(R u1 Z804 1),Z3937,(R u1 Z804 1),(R u1 Z804 1)⟩,(R u32 Z1608 32),Z2313,Z3247⟩⟩,⟨⟨⟨Z164,Z3508,Z164,Z164⟩,⟨Z1039,Z4047,Z1039,Z1039⟩,Z1829,Z2624⟩,⟨⟨(R u65 Z412 65),Z3712,(R u65 Z412 65),(R u65 Z412 65)⟩,(R u57 Z1235 57),(R u71 Z1991 71),(R u54 Z2756 54)⟩,⟨⟨Z633,Z3863,Z633,Z633⟩,Z1456,Z2158,(R Z2911 u118 118)⟩,⟨⟨Z856,Z3957,Z856,Z856⟩,(R u65 Z1676 65),(R u48 Z2342 48),Z3321⟩⟩,⟨⟨⟨(R u70 Z274 70),Z3563,(R u70 Z274 70),(R u70 Z274 70)⟩,⟨(R u54 (R u6 Z1076 6) 54),Z4085,(R u54 (R u6 Z1076 6) 54),(R u54 (R u6 Z1076 6) 54)⟩,Z1851,(R u50 Z2650 50)⟩,⟨⟨Z457,Z3749,Z457,Z457⟩,(R (R Z1317 u89 89) u122 122),(R u48 Z2025 48),Z2817⟩,⟨⟨(R u70 Z677 70),Z3895,(R u70 Z677 70),(R u70 Z677 70)⟩,(R u32 Z1493 32),Z2205,Z3095⟩,⟨⟨Z911,(R Z3979 u76 76),Z911,Z911⟩,Z1721,Z2427,Z3373⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3425,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z975,Z4007,Z975,Z975⟩,Z1772,(R u57 Z2503 57)⟩,⟨⟨(R u71 Z312 71),Z3620,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨(R u71 Z1142 71),Z4126,(R u71 Z1142 71),(R u71 Z1142 71)⟩,(R Z1904 u69 69),Z2680⟩,⟨⟨Z530,Z3792,Z530,Z530⟩,Z1391,(R u121 Z2093 121),Z2845⟩,⟨⟨(R u48 Z746 48),Z3919,(R u48 Z746 48),(R u48 Z746 48)⟩,(R u91 Z1572 91),Z2294,(R u126 (R (R (R Z3209 u118 118) u122 122) u125 125) 126)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3462,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1011,(R Z4029 u76 76),Z1011,Z1011⟩,Z1800,(R (R u50 Z2565 50) u58 58)⟩,⟨⟨(R u1 Z377 1),Z3661,(R u1 Z377 1),(R u1 Z377 1)⟩,⟨Z1186,Z4161,Z1186,Z1186⟩,(R u70 Z1946 70),(R u54 Z2710 54)⟩,⟨⟨Z610,Z3833,Z610,Z610⟩,Z1436,(R (R Z2140 u44 44) u58 58),(R u54 Z2875 54)⟩,⟨⟨(R u65 Z821 65),Z3941,(R u65 Z821 65),(R u65 Z821 65)⟩,(R (R u32 Z1612 32) u64 64),(R Z2323 u125 125),(R (R Z3260 u123 123) u125 125)⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3514,(R u6 Z256 6),(R u6 Z256 6)⟩,⟨Z1048,Z4053,Z1048,Z1048⟩,Z1834,Z2632⟩,⟨⟨Z425,Z3718,Z425,Z425⟩,Z1275,(R u71 Z1999 71),(R u54 (R u50 Z2765 50) 54)⟩,⟨⟨(R u6 Z644 6),Z3868,(R u6 Z644 6),(R u6 Z644 6)⟩,(R (R Z1476 u89 89) u125 125),(R Z2167 u122 122),(R u57 Z2926 57)⟩,⟨⟨Z866,Z3961,Z866,Z866⟩,(R u65 Z1684 65),Z2362,Z3327⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3569,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨(R u70 Z1091 70),Z4102,(R u70 Z1091 70),(R u70 Z1091 70)⟩,Z1869,Z2654⟩,⟨⟨(R Z471 u76 76),Z3760,(R Z471 u76 76),(R Z471 u76 76)⟩,(R Z1321 u122 122),Z2043,Z2821⟩,⟨⟨(R u7 Z688 7),Z3899,(R u7 Z688 7),(R u7 Z688 7)⟩,(R u126 Z1514 126),(R Z2219 u123 123),(R (R Z3099 u122 122) u123 123)⟩,⟨⟨(R u91 Z926 91),Z3983,(R u91 Z926 91),(R u91 Z926 91)⟩,(R Z1743 u114 114),(R Z2432 u112 112),Z3380⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3433,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z982,Z4013,Z982,Z982⟩,Z1777,(R u121 Z2528 121)⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3632,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨(R u71 Z1150 71),Z4131,(R u71 Z1150 71),(R u71 Z1150 71)⟩,(R u6 Z1914 6),Z2690⟩,⟨⟨(R Z551 u44 44),Z3816,(R Z551 u44 44),(R Z551 u44 44)⟩,Z1395,(R u121 Z2102 121),Z2850⟩,⟨⟨(R u48 (R u32 Z755 32) 48),Z3927,(R u48 (R u32 Z755 32) 48),(R u48 (R u32 Z755 32) 48)⟩,(R u91 Z1578 91),(R Z2300 u47 47),(R (R (R Z3232 u47 47) u59 59) u64 64)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3486,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1022,Z4036,Z1022,Z1022⟩,Z1811,Z2613⟩,⟨⟨(R u1 Z385 1),Z3670,(R u1 Z385 1),(R u1 Z385 1)⟩,(R Z1210 u96 96),(R u7 Z1962 7),Z2742⟩,⟨⟨Z618,Z3840,Z618,Z618⟩,Z1443,Z2144,Z2902⟩,⟨⟨(R u65 Z834 65),Z3945,(R u65 Z834 65),(R u65 Z834 65)⟩,(R u1 Z1647 1),(R Z2328 u125 125),(R u126 Z3292 126)⟩⟩,⟨⟨⟨(R u6 Z260 6),Z3521,(R u6 Z260 6),(R u6 Z260 6)⟩,⟨(R Z1055 u69 69),Z4059,(R Z1055 u69 69),(R Z1055 u69 69)⟩,Z1840,(R Z2641 u123 123)⟩,⟨⟨Z434,Z3724,Z434,Z434⟩,(R Z1292 u58 58),(R u71 Z2004 71),Z2807⟩,⟨⟨(R u6 Z651 6),Z3875,(R u6 Z651 6),(R u6 Z651 6)⟩,(R (R Z1480 u89 89) u125 125),(R (R (R Z2191 u44 44) u47 47) u59 59),(R u121 Z2942 121)⟩,⟨⟨Z882,Z3969,Z882,Z882⟩,(R u50 Z1696 50),(R u126 Z2374 126),Z3335⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3593,(R u7 Z286 7),(R u7 Z286 7)⟩,⟨(R Z1105 u118 118),Z4108,(R Z1105 u118 118),(R Z1105 u118 118)⟩,Z1880,(R u50 Z2658 50)⟩,⟨⟨Z481,Z3764,Z481,Z481⟩,(R u91 Z1365 91),(R Z2062 u112 112),Z2832⟩,⟨⟨(R u7 Z700 7),(R Z3903 u76 76),(R u7 Z700 7),(R u7 Z700 7)⟩,(R u126 Z1526 126),Z2251,(R Z3103 u123 123)⟩,⟨⟨(R u91 Z933 91),Z3991,(R u91 Z933 91),(R u91 Z933 91)⟩,Z1747,(R u48 (R (R Z2457 u44 44) u47 47) 48),Z3386⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z3412,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z947,Z3996,Z947,Z947⟩,Z1754,Z2488⟩,⟨⟨(R u71 Z301 71),Z3613,(R u71 Z301 71),(R u71 Z301 71)⟩,⟨(R u7 Z1120 7),Z4114,(R u7 Z1120 7),(R u7 Z1120 7)⟩,Z1889,(R u50 Z2663 50)⟩,⟨⟨(R u91 Z512 91),Z3782,(R u91 Z512 91),(R u91 Z512 91)⟩,(R (R u91 (R Z1374 u89 89) 91) u123 123),(R u57 Z2072 57),Z2837⟩,⟨⟨(R u71 Z727 71),Z3908,(R u71 Z727 71),(R u71 Z727 71)⟩,(R u32 Z1538 32),(R (R Z2272 u76 76) u112 112),(R u57 Z3123 57)⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3441,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z999,(R Z4020 u76 76),Z999,Z999⟩,Z1786,(R u50 Z2545 50)⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3651,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨Z1158,Z4139,Z1158,Z1158⟩,(R u6 Z1923 6),(R Z2695 u114 114)⟩,⟨⟨Z590,Z3826,Z590,Z590⟩,(R (R Z1427 u76 76) u96 96),Z2112,Z2857⟩,⟨⟨(R u1 Z795 1),Z3932,(R u1 Z795 1),(R u1 Z795 1)⟩,(R u32 Z1593 32),Z2307,(R (R Z3237 u47 47) u59 59)⟩⟩,⟨⟨⟨Z161,Z3500,Z161,Z161⟩,⟨Z1034,Z4043,Z1034,Z1034⟩,(R Z1825 u44 44),(R Z2620 u59 59)⟩,⟨⟨(R u65 Z403 65),Z3707,(R u65 Z403 65),(R u65 Z403 65)⟩,(R u57 Z1225 57),(R u7 Z1977 7),(R (R Z2751 u118 118) u125 125)⟩,⟨⟨(R Z628 u69 69),Z3860,(R Z628 u69 69),(R Z628 u69 69)⟩,Z1452,Z2152,(R Z2908 u118 118)⟩,⟨⟨Z847,Z3952,Z847,Z847⟩,(R u65 Z1670 65),Z2334,Z3318⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3547,(R u70 Z271 70),(R u70 Z271 70)⟩,⟨(R u6 Z1071 6),Z4080,(R u6 Z1071 6),(R u6 Z1071 6)⟩,Z1848,Z2647⟩,⟨⟨Z446,Z3741,Z446,Z446⟩,Z1307,(R u48 Z2019 48),Z2813⟩,⟨⟨(R u70 Z668 70),Z3884,(R u70 Z668 70),(R u70 Z668 70)⟩,Z1486,Z2200,(R (R (R (R Z3075 u44 44) u58 58) u59 59) u64 64)⟩,⟨⟨Z898,Z3974,Z898,Z898⟩,(R u50 Z1710 50),Z2422,Z3352⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3420,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z963,Z4004,Z963,Z963⟩,Z1763,(R u57 (R u50 Z2497 50) 57)⟩,⟨⟨(R u71 Z309 71),Z3617,(R u71 Z309 71),(R u71 Z309 71)⟩,⟨(R u7 Z1129 7),Z4120,(R u7 Z1129 7),(R u7 Z1129 7)⟩,(R Z1900 u69 69),Z2667⟩,⟨⟨(R Z522 u76 76),Z3787,(R Z522 u76 76),(R Z522 u76 76)⟩,(R u32 Z1388 32),(R u57 Z2080 57),Z2841⟩,⟨⟨Z735,Z3916,Z735,Z735⟩,Z1550,Z2281,(R u126 (R (R (R Z3205 u118 118) u122 122) u125 125) 126)⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3452,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z1003,(R Z4026 u76 76),Z1003,Z1003⟩,Z1796,(R u54 (R u50 Z2553 50) 54)⟩,⟨⟨(R u1 Z370 1),Z3656,(R u1 Z370 1),(R u1 Z370 1)⟩,⟨(R u32 Z1174 32),Z4157,(R u32 Z1174 32),(R u32 Z1174 32)⟩,(R u70 Z1938 70),Z2700⟩,⟨⟨(R Z602 u5 5),Z3830,(R Z602 u5 5),(R Z602 u5 5)⟩,Z1431,Z2126,(R u54 Z2863 54)⟩,⟨⟨(R u1 Z806 1),Z3938,(R u1 Z806 1),(R u1 Z806 1)⟩,(R (R u32 Z1609 32) u64 64),Z2315,Z3257⟩⟩,⟨⟨⟨(R Z188 u76 76),Z3509,(R Z188 u76 76),(R Z188 u76 76)⟩,⟨Z1041,Z4049,Z1041,Z1041⟩,Z1830,Z2626⟩,⟨⟨(R Z417 u89 89),Z3713,(R Z417 u89 89),(R Z417 u89 89)⟩,(R Z1237 u27 27),(R u71 Z1993 71),(R u54 Z2757 54)⟩,⟨⟨(R u6 Z635 6),Z3864,(R u6 Z635 6),(R u6 Z635 6)⟩,Z1457,Z2161,(R u57 Z2923 57)⟩,⟨⟨(R u50 Z858 50),Z3958,(R u50 Z858 50),(R u50 Z858 50)⟩,(R u65 Z1679 65),(R Z2354 u62 62),Z3322⟩⟩,⟨⟨⟨(R u70 Z275 70),Z3564,(R u70 Z275 70),(R u70 Z275 70)⟩,⟨(R u54 (R u6 Z1077 6) 54),Z4086,(R u54 (R u6 Z1077 6) 54),(R u54 (R u6 Z1077 6) 54)⟩,Z1852,(R u50 Z2651 50)⟩,⟨⟨Z466,Z3756,Z466,Z466⟩,(R (R Z1318 u89 89) u122 122),(R u48 Z2028 48),Z2818⟩,⟨⟨(R u70 Z679 70),Z3896,(R u70 Z679 70),(R u70 Z679 70)⟩,(R Z1506 u62 62),Z2209,Z3096⟩,⟨⟨(R Z919 u27 27),(R Z3980 u76 76),(R Z919 u27 27),(R Z919 u27 27)⟩,Z1724,(R Z2429 u112 112),Z3375⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3427,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z976,Z4008,Z976,Z976⟩,Z1773,(R u57 Z2505 57)⟩,⟨⟨(R u71 Z313 71),Z3623,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨(R u71 Z1144 71),Z4127,(R u71 Z1144 71),(R u71 Z1144 71)⟩,Z1905,Z2681⟩,⟨⟨Z533,Z3803,Z533,Z533⟩,(R u32 Z1392 32),(R u121 Z2096 121),Z2846⟩,⟨⟨(R u48 (R u32 Z749 32) 48),Z3920,(R u48 (R u32 Z749 32) 48),(R u48 (R u32 Z749 32) 48)⟩,(R u91 Z1573 91),(R Z2297 u47 47),(R u126 (R (R Z3210 u118 118) u122 122) 126)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3467,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1013,(R Z4031 u76 76),Z1013,Z1013⟩,Z1803,Z2594⟩,⟨⟨(R u1 Z379 1),Z3663,(R u1 Z379 1),(R u1 Z379 1)⟩,⟨Z1190,Z4162,Z1190,Z1190⟩,(R u70 Z1949 70),Z2726⟩,⟨⟨Z612,Z3835,Z612,Z612⟩,Z1438,(R (R Z2141 u44 44) u58 58),(R Z2884 u64 64)⟩,⟨⟨(R u65 Z824 65),Z3942,(R u65 Z824 65),(R u65 Z824 65)⟩,(R (R u32 Z1613 32) u64 64),(R Z2325 u125 125),(R Z3262 u123 123)⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3515,(R u6 Z257 6),(R u6 Z257 6)⟩,⟨(R Z1051 u69 69),Z4054,(R Z1051 u69 69),(R Z1051 u69 69)⟩,Z1836,Z2633⟩,⟨⟨Z428,Z3719,Z428,Z428⟩,Z1277,(R u71 Z2000 71),(R u54 (R u50 Z2766 50) 54)⟩,⟨⟨(R u6 Z647 6),Z3870,(R u6 Z647 6),(R u6 Z647 6)⟩,(R (R Z1477 u89 89) u125 125),(R Z2168 u122 122),(R u57 Z2927 57)⟩,⟨⟨Z872,Z3962,Z872,Z872⟩,(R u65 Z1685 65),(R u126 Z2363 126),Z3328⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3570,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨(R u70 Z1095 70),Z4103,(R u70 Z1095 70),(R u70 Z1095 70)⟩,(R Z1874 u5 5),Z2655⟩,⟨⟨(R Z473 u76 76),Z3761,(R Z473 u76 76),(R Z473 u76 76)⟩,(R u91 Z1353 91),Z2049,Z2823⟩,⟨⟨(R u7 Z691 7),Z3900,(R u7 Z691 7),(R u7 Z691 7)⟩,(R u126 Z1516 126),(R Z2220 u123 123),(R (R Z3100 u122 122) u123 123)⟩,⟨⟨Z928,Z3984,Z928,Z928⟩,(R Z1744 u114 114),(R Z2433 u112 112),Z3382⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3434,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z986,Z4014,Z986,Z986⟩,Z1778,(R u121 Z2529 121)⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3641,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨(R u71 Z1152 71),Z4134,(R u71 Z1152 71),(R u71 Z1152 71)⟩,(R u54 (R u6 Z1915 6) 54),Z2691⟩,⟨⟨(R Z552 u44 44),Z3817,(R Z552 u44 44),(R Z552 u44 44)⟩,(R u91 Z1403 91),(R u121 Z2104 121),Z2853⟩,⟨⟨(R u48 (R u32 Z758 32) 48),Z3928,(R u48 (R u32 Z758 32) 48),(R u48 (R u32 Z758 32) 48)⟩,(R u91 Z1579 91),(R Z2302 u47 47),(R (R Z3233 u59 59) u64 64)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3488,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R Z1025 u5 5),Z4037,(R Z1025 u5 5),(R Z1025 u5 5)⟩,Z1812,(R Z2615 u59 59)⟩,⟨⟨(R u1 Z386 1),Z3682,(R u1 Z386 1),(R u1 Z386 1)⟩,(R Z1213 u96 96),(R u7 Z1965 7),Z2745⟩,⟨⟨Z619,Z3841,Z619,Z619⟩,Z1445,Z2145,Z2903⟩,⟨⟨(R u65 Z837 65),Z3946,(R u65 Z837 65),(R u65 Z837 65)⟩,(R u1 Z1653 1),Z2329,Z3295⟩⟩,⟨⟨⟨(R u6 Z261 6),Z3522,(R u6 Z261 6),(R u6 Z261 6)⟩,⟨Z1057,Z4060,Z1057,Z1057⟩,Z1841,(R Z2642 u123 123)⟩,⟨⟨Z437,Z3733,Z437,Z437⟩,(R Z1293 u58 58),Z2005,Z2808⟩,⟨⟨(R u6 Z653 6),Z3880,(R u6 Z653 6),(R u6 Z653 6)⟩,Z1481,(R (R Z2192 u44 44) u47 47),(R (R (R (R u121 (R Z2945 u89 89) 121) u122 122) u123 123) u125 125)⟩,⟨⟨(R Z894 u114 114),Z3970,(R Z894 u114 114),(R Z894 u114 114)⟩,Z1698,(R Z2377 u112 112),Z3337⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3598,(R u7 Z287 7),(R u7 Z287 7)⟩,⟨Z1110,Z4109,Z1110,Z1110⟩,Z1881,(R u50 Z2659 50)⟩,⟨⟨Z487,Z3775,Z487,Z487⟩,(R (R u91 (R Z1370 u89 89) 91) u123 123),(R Z2063 u112 112),Z2833⟩,⟨⟨(R u7 Z703 7),(R Z3904 u76 76),(R u7 Z703 7),(R u7 Z703 7)⟩,(R Z1528 u96 96),Z2252,(R u57 Z3116 57)⟩,⟨⟨(R u91 Z935 91),Z3992,(R u91 Z935 91),(R u91 Z935 91)⟩,Z1748,(R (R u48 (R (R Z2458 u44 44) u47 47) 48) u64 64),Z3388⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2108816 ok2108816)
