import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1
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
private def s2466245 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 141304291885280) (lf 155653) (lf 155653)) (node (lf 6644129827) (lf 17046683653) (lf 6644129827) (lf 6644129827)) (lf 139650796044446) (lf 12839492372788570325020)) (node (node (lf 918828892453732484) (lf 3227941) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 8560118009301034123428) (lf 17046683665) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 927851487757353094) (lf 9445746397716005191888)) (node (node (lf 7822230220957683957892) (lf 3178833) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 16040452267) (lf 15034122324) (lf 16040452267) (lf 16040452267)) (lf 13758980293) (lf 130307900137643)) (node (node (lf 2214830107) (lf 3424627) (lf 2214830107) (lf 2214830107)) (lf 11584834534455804051498) (lf 14295802005) (lf 62129722499121))) (node (node (node (lf 1597603) (lf 3547567) (lf 1597603) (lf 1597603)) (node (lf 88253503491431971867082756) (lf 14227767303) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 6644342851) (lf 8265136760400524181660)) (node (node (lf 1695919) (lf 3211569) (lf 1695919) (lf 1695919)) (node (lf 129205167038635) (lf 98967321215016) (lf 129205167038635) (lf 129205167038635)) (lf 128107668906183) (lf 59930162520133)) (node (node (lf 963857191877664902) (lf 3539287) (lf 963857191877664902) (lf 963857191877664902)) (node (lf 434227) (lf 125358956118106) (lf 434227) (lf 434227)) (lf 6375989323) (lf 68727060930661)) (node (node (lf 14832378013) (lf 3416479) (lf 14832378013) (lf 14832378013)) (lf 4094124061) (lf 123709622509769) (lf 141303956185273))) (node (node (node (lf 1122439) (lf 3260687) (lf 1122439) (lf 1122439)) (node (lf 8412526040113556504708) (lf 16912449543) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 55531042021443) (lf 123710025195735)) (node (node (lf 3422740499) (lf 3440955) (lf 3422740499) (lf 3422740499)) (node (lf 4094009381) (lf 117659824472116) (lf 4094009381) (lf 4094009381)) (lf 50033081294923) (lf 1062977070777794724)) (node (node (lf 119307280490633) (lf 3391845) (lf 119307280490633) (lf 119307280490633)) (node (lf 11363464594523139899412) (lf 139653278580836) (lf 11363464594523139899412) (lf 11363464594523139899412)) (lf 1712209) (lf 139104127590573)) (node (node (lf 86441664369572614550798358) (lf 139269) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 103916399665309) (lf 9150593986187843240136) (lf 1711436585126035516))) (node (node (node (lf 237573) (lf 3522841) (lf 237573) (lf 237573)) (node (lf 1384489) (lf 14362001425) (lf 1384489) (lf 1384489)) (lf 7822338331541218279556) (lf 9371954918370892693662)) (node (node (lf 46731190542357) (lf 3211591) (lf 46731190542357) (lf 46731190542357)) (node (lf 3288719403) (lf 12483166266) (lf 3288719403) (lf 3288719403)) (lf 981897982156300482) (lf 128108407095464)) (node (node (lf 50031738707987) (lf 3195245) (lf 50031738707987) (lf 50031738707987)) (lf 170427658059798) (lf 1794263) (lf 8523735147)) (node (node (lf 10625473221738958618640) (lf 14362001413) (lf 10625473221738958618640) (lf 10625473221738958618640)) (lf 516143) (lf 14832853147) (lf 1720444884026638398)))) (node (node (node (node (lf 286739) (lf 3187075) (lf 286739) (lf 286739)) (node (lf 11476983971) (lf 1105937) (lf 11476983971) (lf 11476983971)) (lf 4228358177) (lf 123709890977949)) (node (node (lf 385055) (lf 3408169) (lf 385055) (lf 385055)) (node (lf 8560118009301034107016) (lf 102264782405656) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 44535120453701) (lf 9445746397715736690848)) (node (node (lf 2080579607) (lf 3342673) (lf 2080579607) (lf 2080579607)) (node (lf 8781505959783715651750) (lf 136353669906516) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 14832771277) (lf 129758144315562)) (node (node (lf 4093911069) (lf 3252619) (lf 4093911069) (lf 4093911069)) (lf 11584834533905444192282) (lf 1761367) (lf 13577312605488510795824))) (node (node (node (lf 172037) (lf 3227913) (lf 172037) (lf 172037)) (node (lf 95119098552483) (lf 14630469639) (lf 95119098552483) (lf 95119098552483)) (lf 11880144576919061954627) (lf 9298167940976408625308)) (node (node (lf 270353) (lf 3424565) (lf 270353) (lf 270353)) (node (lf 129205167022243) (lf 117659019165736) (lf 129205167022243) (lf 129205167022243)) (lf 128107668906181) (lf 1603340847750594628)) (node (node (lf 13745439023113) (lf 3490139) (lf 13745439023113) (lf 13745439023113)) (node (lf 483379) (lf 138553095848026) (lf 483379) (lf 483379)) (lf 7449862223) (lf 68727060930605)) (node (node (lf 8117414157133615939732) (lf 3539325) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 68723570860085) (lf 119311441666201) (lf 140754200363192))) (node (node (node (lf 1122313) (lf 3490067) (lf 1122313) (lf 1122313)) (node (lf 2751782947) (lf 10200743953) (lf 2751782947) (lf 2751782947)) (lf 55531042086981) (lf 123710025162959)) (node (node (lf 10403094675) (lf 3350935) (lf 10403094675) (lf 10403094675)) (node (lf 11879686315) (lf 128654940913716) (lf 11879686315) (lf 11879686315)) (lf 12175256455500821782594) (lf 7449665575)) (node (node (lf 7969714099905612644488) (lf 3539301) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 101716973625493) (lf 139653681234026) (lf 101716973625493) (lf 101716973625493)) (lf 12396576851988690042896) (lf 1135037413930401964)) (node (node (lf 14966595743) (lf 10200743941) (lf 14966595743) (lf 14966595743)) (lf 139100905971885) (lf 1794139) (lf 139104127525053))) (node (node (node (lf 630813) (lf 3277083) (lf 630813) (lf 630813)) (node (lf 1333091880732508168) (lf 1835025) (lf 1333091880732508168) (lf 1333091880732508168)) (lf 8412670172896167501956) (lf 141302345490653)) (node (node (lf 83418980732527781374738436) (lf 3375433) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 3154468903) (lf 116561655005256) (lf 3154468903) (lf 3154468903)) (lf 5436448843) (lf 61030211084331)) (node (node (lf 102815008792731) (lf 3211631) (lf 102815008792731) (lf 102815008792731)) (lf 136901614280873) (lf 1794195) (lf 69826438324271)) (node (node (lf 725166411895472272) (lf 1835013) (lf 725166411895472272) (lf 725166411895472272)) (lf 8523341855) (lf 14698504347) (lf 141304358756543)))) (node (node (node (node (lf 1204357) (lf 3260675) (lf 1204357) (lf 1204357)) (node (lf 55528088969251) (lf 11274616839) (lf 55528088969251) (lf 55528088969251)) (lf 175926021685296) (lf 123709890928845)) (node (node (lf 1302673) (lf 3522857) (lf 1302673) (lf 1302673)) (node (lf 58827831861283) (lf 119856968712216) (lf 58827831861283) (lf 58827831861283)) (lf 12101424440460528091144) (lf 6778806339)) (node (node (lf 47830836371475) (lf 3473749) (lf 47830836371475) (lf 47830836371475)) (node (lf 3288703017) (lf 15034138710) (lf 3288703017) (lf 3288703017)) (lf 15906611405) (lf 68727060930667)) (node (node (lf 6241624093) (lf 3449251) (lf 6241624093) (lf 6241624093)) (lf 105015911211163) (lf 188022327394326) (lf 24831082546))) (node (node (node (lf 1220741) (lf 3195149) (lf 1220741) (lf 1220741)) (node (lf 125905692565667) (lf 15301640199) (lf 125905692565667) (lf 125905692565667)) (lf 13624729795) (lf 52232909938719)) (node (node (lf 1319057) (lf 3359031) (lf 1319057) (lf 1319057)) (node (lf 1417261) (lf 128654135607336) (lf 1417261) (lf 1417261)) (lf 128107132035209) (lf 130307766132933)) (node (node (lf 1261021641035644936) (lf 3342685) (lf 1261021641035644936) (lf 1261021641035644936)) (node (lf 3959840787) (lf 1835120) (lf 3959840787) (lf 3959840787)) (lf 14966989007) (lf 110016824881924623630434348)) (node (node (lf 4228128799) (lf 3441023) (lf 4228128799) (lf 4228128799)) (lf 4094074909) (lf 123709622493337) (lf 1153058409375531192))) (node (node (node (lf 79791760605864921497911300) (lf 3227925) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 3154436131) (lf 12080021521) (lf 3154436131) (lf 3154436131)) (lf 117111478853827) (lf 140202833862815)) (node (node (lf 1269907) (lf 3522881) (lf 1269907) (lf 1269907)) (node (lf 11879686309) (lf 139650057355316) (lf 11879686309) (lf 11879686309)) (lf 129206509478091) (lf 196819963920422)) (node (node (lf 7969822190145161560200) (lf 3457383) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 101167217803412) (lf 138555109113976) (lf 101167217803412) (lf 101167217803412)) (lf 123709085556937) (lf 69826572574827)) (node (node (lf 12819095703) (lf 12080021509) (lf 12819095703) (lf 12819095703)) (lf 1135011022429913244) (lf 1558297154291458122) (lf 139104060407996))) (node (node (node (lf 1417361) (lf 3178785) (lf 1417361) (lf 1417361)) (node (lf 128105521160359) (lf 15704342545) (lf 128105521160359) (lf 128105521160359)) (lf 47834058006599) (lf 141302345490641)) (node (node (lf 117110136283283) (lf 3490121) (lf 117110136283283) (lf 117110136283283)) (node (lf 7449468967) (lf 125357748158536) (lf 7449468967) (lf 7449468967)) (lf 5436448837) (lf 61030076801067)) (node (node (lf 120409073885339) (lf 3342703) (lf 120409073885339) (lf 120409073885339)) (lf 136351858458792) (lf 186923151433748) (lf 140203773485263)) (node (node (lf 1335331) (lf 15704342533) (lf 1335331) (lf 1335331)) (lf 69823216705583) (lf 68725718605909) (lf 140754602934462)))) (node (node (node (node (lf 1335431) (lf 3416479) (lf 1335431) (lf 1335431)) (node (lf 29140078370853) (lf 12482723847) (lf 29140078370853) (lf 29140078370853)) (lf 175925887369248) (lf 139103322218653)) (node (node (lf 1433735) (lf 3260715) (lf 1433735) (lf 1433735)) (node (lf 96218878664867) (lf 10201464856) (lf 96218878664867) (lf 96218878664867)) (lf 119310502125765) (lf 811043)) (node (node (lf 118207768879251) (lf 3408215) (lf 118207768879251) (lf 118207768879251)) (node (lf 91882494582086001678942224) (lf 136353804124246) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (lf 5436465223) (lf 59930565189709)) (node (node (lf 12684861595) (lf 3187075) (lf 12684861595) (lf 12684861595)) (lf 104466155389082) (lf 14967038103) (lf 3080313))) (node (node (node (lf 73735) (lf 3326221) (lf 73735) (lf 73735)) (node (lf 125906229469349) (lf 917511) (lf 125906229469349) (lf 125906229469349)) (lf 46734143692867) (lf 69825364418591)) (node (node (lf 1543675923) (lf 3506487) (lf 1543675923) (lf 1543675923)) (node (lf 7315234859) (lf 139649252048936) (lf 7315234859) (lf 7315234859)) (lf 8560262138234951729288) (lf 129757943210180)) (node (node (lf 101715631349911) (lf 3318163) (lf 101715631349911) (lf 101715631349911)) (node (lf 29140480991253) (lf 128658162139236) (lf 29140480991253) (lf 29140480991253)) (lf 14966972615) (lf 130307900350637)) (node (node (lf 6375596059) (lf 57349) (lf 6375596059) (lf 6375596059)) (lf 68723570810925) (lf 136904298930377) (lf 208915598770236))) (node (node (node (lf 7379454313395251101828) (lf 3375385) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 96218610196643) (lf 13422362641) (lf 96218610196643) (lf 96218610196643)) (lf 117111747322053) (lf 140202699579599)) (node (node (lf 29139004465171) (lf 3195205) (lf 29139004465171) (lf 29139004465171)) (node (lf 15906218149) (lf 119859250413626) (lf 15906218149) (lf 15906218149)) (lf 120410416439491) (lf 128108474212521)) (node (node (lf 32437539397651) (lf 3391851) (lf 32437539397651) (lf 32437539397651)) (lf 3422871575) (lf 1761493) (lf 7584211023)) (node (node (lf 1318945) (lf 13422362629) (lf 1318945) (lf 1318945)) (lf 516155) (lf 14967087323) (lf 210015244632158))) (node (node (node (lf 1679493) (lf 3293473) (lf 1679493) (lf 1679493)) (node (lf 128105521160357) (lf 16643981329) (lf 128105521160357) (lf 128105521160357)) (lf 5839118407) (lf 141302345474257)) (node (node (lf 117110136348821) (lf 3293515) (lf 117110136348821) (lf 117110136348821)) (node (lf 12819243183) (lf 138551887888456) (lf 12819243183) (lf 12819243183)) (lf 7315497029) (lf 13355929156955920744490)) (node (node (lf 837756402579759250) (lf 3457393) (lf 837756402579759250) (lf 837756402579759250)) (lf 33539064487979) (lf 14564368581) (lf 131407344681134)) (node (node (lf 6644080675) (lf 16643981317) (lf 6644080675) (lf 6644080675)) (lf 140200551866543) (lf 68725718556749) (lf 141304359002337))))) (node (node (node (node (node (lf 286725) (lf 141304291852512) (lf 286725) (lf 286725)) (node (lf 87650737709102135901454371) (lf 17046741118) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (lf 1144019321196232862) (lf 123709890978005)) (node (node (lf 253969) (lf 3309861) (lf 253969) (lf 253969)) (node (lf 8560081976655523119240) (lf 17046839422) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 963880284776317062) (lf 8302034753247350751392)) (node (node (lf 1237015) (lf 3211601) (lf 1237015) (lf 1237015)) (node (lf 12819226791) (lf 125358553464916) (lf 12819226791) (lf 12819226791)) (lf 14832738507) (lf 131407411765419)) (node (node (lf 1946378261) (lf 3473779) (lf 1946378261) (lf 1946378261)) (lf 11584834534455804051482) (lf 121510599237829) (lf 1657386792662171728))) (node (node (node (lf 873787397950718084) (lf 3383707) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 88255274378863047984037892) (lf 14228185172) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 5033746499) (lf 9298167940976811344028)) (node (node (lf 927837191354318982) (lf 3309873) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 102816082649251) (lf 102265856147496) (lf 102816082649251) (lf 102816082649251)) (lf 119311039013061) (lf 59930162520101)) (node (node (lf 963857191810515078) (lf 3359067) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 3959857203) (lf 128657491050586) (lf 3959857203) (lf 3959857203)) (lf 7449731147) (lf 62129722662989)) (node (node (lf 12684861589) (lf 3441021) (lf 12684861589) (lf 12684861589)) (lf 8389107771) (lf 136904298930391) (lf 141303956054201))) (node (node (node (lf 1237127) (lf 3293455) (lf 1237127) (lf 1237127)) (node (lf 8412526040113757855876) (lf 16912539772) (lf 8412526040113757855876) (lf 8412526040113757855876)) (lf 46734412161093) (lf 123710025195727)) (node (node (lf 3422773267) (lf 3522875) (lf 3422773267) (lf 3422773267)) (node (lf 7315234853) (lf 119858847760436) (lf 7315234853) (lf 7315234853)) (lf 58829979623499) (lf 7449894983)) (node (node (lf 119309428007061) (lf 3424613) (lf 119309428007061) (lf 119309428007061)) (node (lf 1387141674136010772) (lf 15704391786) (lf 1387141674136010772) (lf 1387141674136010772)) (lf 62127843434573) (lf 1135037413930598604)) (node (node (lf 10805829787) (lf 1187845) (lf 10805829787) (lf 10805829787)) (lf 139100906021045) (lf 8265118743802991411352) (lf 141304224653533))) (node (node (node (lf 368645) (lf 3162395) (lf 368645) (lf 368645)) (node (lf 26940786663461) (lf 14362484822) (lf 26940786663461) (lf 26940786663461)) (lf 8412634141899923931268) (lf 9371950412022486253726)) (node (node (lf 46732801155093) (lf 3227975) (lf 46732801155093) (lf 46732801155093)) (node (lf 3288719399) (lf 136351925076026) (lf 3288719399) (lf 3288719399)) (lf 1053955576194228418) (lf 136355079848104)) (node (node (lf 10404224882845128286226) (lf 3309933) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 170428463366166) (lf 1761475) (lf 7449960527)) (node (node (lf 123705863954589) (lf 14362386518) (lf 123705863954589) (lf 123705863954589)) (lf 516127) (lf 121510733373595) (lf 1720444884026638398)))) (node (node (node (node (lf 548883) (lf 3195139) (lf 548883) (lf 548883)) (node (lf 93469629776035) (lf 1187975) (lf 93469629776035) (lf 93469629776035)) (lf 4228259873) (lf 139103053766869)) (node (node (lf 647199) (lf 3424553) (lf 647199) (lf 647199)) (node (lf 1400875) (lf 109961363914776) (lf 1400875) (lf 1400875)) (lf 40136939708425) (lf 9445746396616225063072)) (node (node (lf 47830836387863) (lf 3375445) (lf 47830836387863) (lf 47830836387863)) (node (lf 1450033) (lf 138552693194836) (lf 1450033) (lf 1450033)) (lf 15906513101) (lf 130857655943338)) (node (node (lf 6241394717) (lf 3375481) (lf 6241394717) (lf 6241394717)) (lf 105016045559979) (lf 52232641372183) (lf 1657386792661942320))) (node (node (node (lf 303109) (lf 3293449) (lf 303109) (lf 303109)) (node (lf 99517145063587) (lf 14630838362) (lf 99517145063587) (lf 99517145063587)) (lf 13356277955) (lf 1826911)) (node (node (lf 401425) (lf 3473717) (lf 401425) (lf 401425)) (node (lf 837765199746654370) (lf 119858042454056) (lf 837765199746654370) (lf 837765199746654370)) (lf 119310502109321) (lf 1603340847750594596)) (node (node (lf 18143619768329) (lf 3539291) (lf 18143619768329) (lf 18143619768329)) (node (lf 417827) (lf 139652607492186) (lf 417827) (lf 417827)) (lf 100949364644900102929465414) (lf 68726792429645)) (node (node (lf 1302559) (lf 3359103) (lf 1302559) (lf 1302559)) (lf 68723570860077) (lf 136903762043033) (lf 140754200232120))) (node (node (node (lf 40134926082057) (lf 3522835) (lf 40134926082057) (lf 40134926082057)) (node (lf 3154452519) (lf 10201735192) (lf 3154452519) (lf 3154452519)) (lf 97926090784102505085681668) (lf 140202833862871)) (node (node (lf 1220755) (lf 3375425) (lf 1220755) (lf 1220755)) (node (lf 11611234469) (lf 12080513076) (lf 11611234469) (lf 11611234469)) (lf 12175328513094859710530) (lf 196819964149830)) (node (node (lf 7969822190145161576596) (lf 3359079) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 103915996881045) (lf 16643981424) (lf 103915996881045) (lf 103915996881045)) (lf 12396716465226540220432) (lf 1135037413527748780)) (node (node (lf 10671579287) (lf 10201636888) (lf 10671579287) (lf 10671579287)) (lf 139100905971869) (lf 52233044189259) (lf 140754468831452))) (node (node (node (lf 630829) (lf 3522845) (lf 630829) (lf 630829)) (node (lf 1333091880732491784) (lf 1835153) (lf 1333091880732491784) (lf 1333091880732491784)) (lf 1630279) (lf 123710025212065)) (node (node (lf 83418980840616371454885892) (lf 3408201) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 4228243499) (lf 117661166649416) (lf 4228243499) (lf 4228243499)) (lf 5167996997) (lf 59930565173323)) (node (node (lf 120407194837147) (lf 3244399) (lf 120407194837147) (lf 120407194837147)) (lf 136901614280857) (lf 981902380739608722) (lf 8523735119)) (node (node (lf 1008894837821505680) (lf 1835141) (lf 1008894837821505680) (lf 1008894837821505680)) (lf 4228341807) (lf 999920078253801626) (lf 140203773386943)))) (node (node (node (node (lf 1335429) (lf 3293443) (lf 1335429) (lf 1335429)) (node (lf 29140078338083) (lf 11275395112) (lf 29140078338083) (lf 29140078338083)) (lf 175926021685280) (lf 139103322218709)) (node (node (lf 1433745) (lf 3162411) (lf 1433745) (lf 1433745)) (node (lf 10994520702001000833058) (lf 15033630744) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 1477220814650114056) (lf 6778806307)) (node (node (lf 5838659603) (lf 3490133) (lf 5838659603) (lf 5838659603)) (node (lf 62125695672361) (lf 125358687682646) (lf 62125695672361) (lf 62125695672361)) (lf 8707854109071898132676) (lf 62129722712141)) (node (node (lf 85837127663781805736280084) (lf 3473785) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 104466222637226) (lf 1540282755446259734) (lf 2039929))) (node (node (node (lf 1351813) (lf 3244301) (lf 1351813) (lf 1351813)) (node (lf 125906229436579) (lf 15301927012) (lf 125906229436579) (lf 125906229436579)) (lf 1630403) (lf 69825364451407)) (node (node (lf 1450129) (lf 3408183) (lf 1450129) (lf 1450129)) (node (lf 3288703019) (lf 11275206696) (lf 3288703019) (lf 3288703019)) (lf 8560262142083443769540) (lf 130307766132901)) (node (node (lf 1261025489527685128) (lf 3162463) (lf 1261025489527685128) (lf 1261025489527685128)) (node (lf 1482805) (lf 16644833400) (lf 1482805) (lf 1482805)) (lf 16040730831) (lf 110016824868412175078228012)) (node (node (lf 6375612447) (lf 3473791) (lf 6375612447) (lf 6375612447)) (lf 8389107765) (lf 136903762026697) (lf 2072701))) (node (node (node (lf 110512261243017) (lf 3277077) (lf 110512261243017) (lf 110512261243017)) (node (lf 3154436131) (lf 12080783412) (lf 3154436131) (lf 3154436131)) (lf 125907571876035) (lf 140202699612375)) (node (node (lf 1220629) (lf 3547567) (lf 1220629) (lf 1220629)) (node (lf 12685025453) (lf 109963645616186) (lf 12685025453) (lf 12685025453)) (lf 120410282221763) (lf 1612349146315407398)) (node (node (lf 1269787) (lf 3506535) (lf 1269787) (lf 1269787)) (node (lf 103366241058964) (lf 139654620758136) (lf 103366241058964) (lf 103366241058964)) (lf 941365585509941392) (lf 62129856929871)) (node (node (lf 14966579351) (lf 12080685108) (lf 14966579351) (lf 14966579351)) (lf 1135011022429847708) (lf 1558297154291458074) (lf 1153060608667254972))) (node (node (node (lf 1679505) (lf 3211553) (lf 1679505) (lf 1679505)) (node (lf 128104447402121) (lf 15704662122) (lf 128104447402121) (lf 128104447402121)) (lf 5302198343) (lf 141302345490593)) (node (node (lf 99516339658901) (lf 3162443) (lf 99516339658901) (lf 99516339658901)) (node (lf 7449600047) (lf 128656283091016) (lf 7449600047) (lf 7449600047)) (lf 6241787981) (lf 13355938164705535475786)) (node (node (lf 102815008776339) (lf 3375473) (lf 102815008776339) (lf 102815008776339)) (lf 136351858360472) (lf 186922681532436) (lf 140203773485231)) (node (node (lf 2617548835) (lf 15704563818) (lf 2617548835) (lf 2617548835)) (lf 69823216705567) (lf 51133398294557) (lf 1153061708313116862)))) (node (node (node (node (lf 1597575) (lf 3449251) (lf 1597575) (lf 1597575)) (node (lf 55528357437477) (lf 12483354682) (lf 55528357437477) (lf 55528357437477)) (lf 1597507) (lf 139103053717709)) (node (node (lf 1695879) (lf 3309867) (lf 1695879) (lf 1695879)) (node (lf 102816082665643) (lf 136349643374616) (lf 102816082665643) (lf 102816082665643)) (lf 128106595147973) (lf 7181459523)) (node (node (lf 118208171548823) (lf 3424599) (lf 118208171548823) (lf 118208171548823)) (node (lf 97318457409680) (lf 138552827412566) (lf 97318457409680) (lf 97318457409680)) (lf 6376005711) (lf 59930565189677)) (node (node (lf 14832345243) (lf 3219847) (lf 14832345243) (lf 14832345243)) (lf 1548349) (lf 999917878962077846) (lf 3080313))) (node (node (node (lf 188423) (lf 3162383) (lf 188423) (lf 188423)) (node (lf 125906229502117) (lf 1106032) (lf 125906229502117) (lf 125906229502117)) (lf 55530236715075) (lf 12913148743045081579550)) (node (node (lf 1812111379) (lf 3522871) (lf 1812111379) (lf 1812111379)) (node (lf 3288703013) (lf 102266661453876) (lf 3288703013) (lf 3288703013)) (lf 8560262142083443769480) (lf 129757943210148)) (node (node (lf 88520954912905) (lf 3342687) (lf 88520954912905) (lf 88520954912905)) (node (lf 1387141674136125476) (lf 15301738596) (lf 1387141674136125476) (lf 1387141674136125476)) (lf 16040714439) (lf 139104127639757)) (node (node (lf 4228112407) (lf 1105925) (lf 4228112407) (lf 4228112407)) (lf 68723570810909) (lf 123709622395033) (lf 208915598639164))) (node (node (node (lf 237585) (lf 3408153) (lf 237585) (lf 237585)) (node (lf 92370185240710) (lf 13422960712) (lf 92370185240710) (lf 92370185240710)) (lf 125907840344261) (lf 140202699579551)) (node (node (lf 46731190509587) (lf 3227973) (lf 46731190509587) (lf 46731190509587)) (node (lf 15906349229) (lf 15033909306) (lf 15906349229) (lf 15906349229)) (lf 129206509461699) (lf 136904835670185)) (node (node (lf 50031738724379) (lf 3441003) (lf 50031738724379) (lf 50031738724379)) (lf 4228177943) (lf 1794261) (lf 7584210991)) (node (node (lf 2214846493) (lf 13422862408) (lf 2214846493) (lf 2214846493)) (lf 4228341807) (lf 122610379350219) (lf 210015244632126))) (node (node (node (lf 1417373) (lf 3522851) (lf 1417373) (lf 1417373)) (node (lf 128104447385737) (lf 16644186232) (lf 128104447385737) (lf 128104447385737)) (lf 98530627489893313900199942) (lf 141302345474209)) (node (node (lf 6641530511650192507012) (lf 3342667) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 16040468655) (lf 139651399532616) (lf 16040468655) (lf 16040468655)) (lf 7315628109) (lf 13355938164155175485482)) (node (node (lf 981871590655615122) (lf 3482023) (lf 981871590655615122) (lf 981871590655615122)) (lf 33539064487963) (lf 14564368533) (lf 139654017433774)) (node (node (lf 2886000675) (lf 16644087928) (lf 2886000675) (lf 2886000675)) (lf 140200551866527) (lf 68725718556701) (lf 141304358969569))))) (node (node (node (node (node (lf 548869) (lf 141304157634784) (lf 548869) (lf 548869)) (node (lf 11208532131) (lf 139271) (lf 11208532131) (lf 11208532131)) (lf 139650795946142) (lf 123709890977997)) (node (node (lf 385041) (lf 3326245) (lf 385041) (lf 385041)) (node (lf 8560118005452542083208) (lf 92369177608216) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 963883583311200390) (lf 9445746397716005191840)) (node (node (lf 1677910035) (lf 3244369) (lf 1677910035) (lf 1677910035)) (node (lf 16040452263) (lf 128657088397396) (lf 16040452263) (lf 16040452263)) (lf 15906480331) (lf 130857723322570)) (node (node (lf 6241361947) (lf 3506547) (lf 6241361947) (lf 6241361947)) (lf 11584834534455803985946) (lf 121510330671253) (lf 1657386792662171696))) (node (node (node (lf 1089541) (lf 3178761) (lf 1089541) (lf 1089541)) (node (lf 88255274414894044026257412) (lf 14362001415) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (lf 6644359235) (lf 9298167940976811278492)) (node (node (lf 1187857) (lf 3375413) (lf 1187857) (lf 1187857)) (node (lf 129204361715875) (lf 109962437656616) (lf 129204361715875) (lf 129204361715875)) (lf 128107132035269) (lf 55531981545509)) (node (node (lf 1253401) (lf 3391835) (lf 1253401) (lf 1253401)) (node (lf 3557187619) (lf 14630649946) (lf 3557187619) (lf 3557187619)) (lf 6375989319) (lf 62129722662957)) (node (node (lf 14832345237) (lf 3473789) (lf 14832345237) (lf 14832345237)) (lf 33539064504365) (lf 123709622509721) (lf 136904835801273))) (node (node (node (lf 1368199) (lf 3326223) (lf 1368199) (lf 1368199)) (node (lf 1368103) (lf 17046683655) (lf 1368103) (lf 1368103)) (lf 55530505183301) (lf 140202833862875)) (node (node (lf 10109040946669330530323) (lf 3195197) (lf 10109040946669330530323) (lf 10109040946669330530323)) (node (lf 7315365933) (lf 15033860148) (lf 7315365933) (lf 7315365933)) (lf 58829979639883) (lf 7449894951)) (node (node (lf 101715631349897) (lf 3457381) (lf 101715631349897) (lf 101715631349897)) (node (lf 103916265447589) (lf 136355146301546) (lf 103916265447589) (lf 103916265447589)) (lf 62127843434569) (lf 1135037413930598572)) (node (node (lf 10805829783) (lf 1089553) (lf 10805829783) (lf 10805829783)) (lf 139100906021037) (lf 9150593986187843240088) (lf 141304224653501))) (node (node (node (lf 630789) (lf 3195163) (lf 630789) (lf 630789)) (node (lf 1333091880732508196) (lf 14630469649) (lf 1333091880732508196) (lf 1333091880732508196)) (lf 8412670170696942895236) (lf 123710025212121)) (node (node (lf 46732801187861) (lf 3293511) (lf 46732801187861) (lf 46732801187861)) (node (lf 4228259887) (lf 138550948364346) (lf 4228259887) (lf 4228259887)) (lf 1053962173263995074) (lf 1925227)) (node (node (lf 10404368998033204142098) (lf 3342701) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 1396149972701069334) (lf 1761427) (lf 7449960495)) (node (node (lf 123705863954585) (lf 14630469637) (lf 123705863954585) (lf 123705863954585)) (lf 1040447) (lf 14967070923) (lf 141304358887647)))) (node (node (node (node (lf 548899) (lf 3219847) (lf 548899) (lf 548899)) (node (lf 1351717) (lf 10200743943) (lf 1351717) (lf 1351717)) (lf 4094042145) (lf 139103053766861)) (node (node (lf 647215) (lf 3457321) (lf 647215) (lf 647215)) (node (lf 58827831877675) (lf 116558433779736) (lf 58827831877675) (lf 58827831877675)) (lf 44535120437257) (lf 827491)) (node (node (lf 5838675991) (lf 3391829) (lf 5838675991) (lf 5838675991)) (node (lf 3288719401) (lf 139652204838996) (lf 3288719401) (lf 3288719401)) (lf 14832738501) (lf 1941613)) (node (node (lf 4093878293) (lf 3408249) (lf 4093878293) (lf 4093878293)) (lf 105016045559963) (lf 188022797295686) (lf 1657386792527724592))) (node (node (node (lf 565253) (lf 3326217) (lf 565253) (lf 565253)) (node (lf 125905424130211) (lf 1835015) (lf 125905424130211) (lf 125905424130211)) (lf 13624713411) (lf 52232909938767)) (node (node (lf 663569) (lf 3506485) (lf 663569) (lf 663569)) (node (lf 1053937981860438178) (lf 15033761832) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 128106595131529) (lf 1603336999258325028)) (node (node (lf 18143619751945) (lf 3195229) (lf 18143619751945) (lf 18143619751945)) (node (lf 417811) (lf 15302656100) (lf 417811) (lf 417811)) (lf 14027448523) (lf 68726792429613)) (node (node (lf 2214846491) (lf 3383707) (lf 2214846491) (lf 2214846491)) (lf 68723570860061) (lf 123709622493385) (lf 136904768684216))) (node (node (node (lf 79790579942186610048679940) (lf 3178773) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 3154452519) (lf 11274616849) (lf 3154452519) (lf 3154452519)) (lf 97926681079912863791333380) (lf 123710025162911)) (node (node (lf 10403111059) (lf 3408193) (lf 10403111059) (lf 10403111059)) (node (lf 12684992683) (lf 136351522422836) (lf 12684992683) (lf 12684992683)) (lf 12175328519692063703115) (lf 196819964149798)) (node (node (lf 7969822186296669536392) (lf 3408231) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 103366442524836) (lf 16912449648) (lf 103366442524836) (lf 103366442524836)) (lf 123709085573325) (lf 1957999)) (node (node (lf 12819095707) (lf 11274616837) (lf 12819095707) (lf 12819095707)) (lf 851282596235411612) (lf 52233044189211) (lf 140754468831420))) (node (node (node (lf 9887797121271134814212) (lf 3490079) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 128104447402149) (lf 15301640209) (lf 128104447402149) (lf 128104447402149)) (lf 47833655337027) (lf 141302345490649)) (node (node (lf 99516071190675) (lf 3424585) (lf 99516071190675) (lf 99516071190675)) (node (lf 7449468971) (lf 119860189937736) (lf 7449468971) (lf 7449468971)) (lf 6241755211) (lf 59930565173291)) (node (node (lf 102814874558611) (lf 3285391) (lf 102814874558611) (lf 102814874558611)) (lf 136901614182553) (lf 1744981) (lf 8523735087)) (node (node (lf 1008894837821472912) (lf 15301640197) (lf 1008894837821472912) (lf 1008894837821472912)) (lf 4228341791) (lf 1810525) (lf 140754603065566)))) (node (node (node (node (lf 1597573) (lf 3326211) (lf 1597573) (lf 1597573)) (node (lf 55528357404707) (lf 12080021511) (lf 55528357404707) (lf 55528357404707)) (lf 1441185969645944864) (lf 123709890928797)) (node (node (lf 1695889) (lf 3195179) (lf 1695889) (lf 1695889)) (node (lf 10994736874783114616866) (lf 125354526933016) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 1477224663142154248) (lf 876643)) (node (node (lf 5838725143) (lf 3539285) (lf 5838725143) (lf 5838725143)) (node (lf 7583703085) (lf 128657222615126) (lf 7583703085) (lf 7583703085)) (lf 1695823) (lf 62129722712109)) (node (node (lf 10805813403) (lf 3506553) (lf 10805813403) (lf 10805813403)) (lf 104466222637210) (lf 1540282755446259734) (lf 3080313))) (node (node (node (lf 1613957) (lf 3260685) (lf 1613957) (lf 1613957)) (node (lf 99517413531813) (lf 15704342535) (lf 99517413531813) (lf 99517413531813)) (lf 1663171) (lf 69825364451359)) (node (node (lf 1712273) (lf 3424567) (lf 1712273) (lf 1712273)) (node (lf 3020251173) (lf 136350717116456) (lf 3020251173) (lf 3020251173)) (lf 7969930299079227113608) (lf 128108474179749)) (node (node (lf 1261025489527668744) (lf 3211615) (lf 1261025489527668744) (lf 1261025489527668744)) (node (lf 33538661834789) (lf 16913268860) (lf 33538661834789) (lf 33538661834789)) (lf 13893198023) (lf 139104127639781)) (node (node (lf 2080595991) (lf 3506559) (lf 2080595991) (lf 2080595991)) (lf 8389107757) (lf 119311307448473) (lf 68726792364093))) (node (node (node (lf 6198790635083801870468) (lf 3227927) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 319523) (lf 12482723857) (lf 319523) (lf 319523)) (lf 125907840311491) (lf 140202699612367)) (node (node (lf 29138736029715) (lf 3391811) (lf 29138736029715) (lf 29138736029715)) (node (lf 15906250925) (lf 116560715481146) (lf 15906250925) (lf 15906250925)) (lf 129206375243971) (lf 136904835899593)) (node (node (lf 32437673631771) (lf 3539303) (lf 32437673631771) (lf 32437673631771)) (node (lf 846777897163456660) (lf 139654889193596) (lf 846777897163456660) (lf 846777897163456660)) (lf 1008921229322190992) (lf 62129856929839)) (node (node (lf 14966841503) (lf 12482723845) (lf 14966841503) (lf 14966841503)) (lf 1135011022027194524) (lf 1558296054712582170) (lf 2089087))) (node (node (node (lf 1286277) (lf 3244321) (lf 1286277) (lf 1286277)) (node (lf 128104984289445) (lf 917521) (lf 128104984289445) (lf 128104984289445)) (lf 5839069255) (lf 141302345474265)) (node (node (lf 117108525703317) (lf 3195211) (lf 117108525703317) (lf 117108525703317)) (node (lf 11879702699) (lf 13422690376) (lf 11879702699) (lf 11879702699)) (lf 7315529805) (lf 13355938164705535475754)) (node (node (lf 120409073901723) (lf 3408241) (lf 120409073901723) (lf 120409073901723)) (lf 1531963) (lf 1531274456545656852) (lf 139654017663182)) (node (node (lf 2885984291) (lf 917509) (lf 2885984291) (lf 2885984291)) (lf 8523341871) (lf 68725718605901) (lf 140203706269886)))) (node (node (node (node (lf 1335443) (lf 3482023) (lf 1335443) (lf 1335443)) (node (lf 55528894308389) (lf 13422362631) (lf 55528894308389) (lf 55528894308389)) (lf 4765294659) (lf 139103053717661)) (node (node (lf 1433759) (lf 3457325) (lf 1433759) (lf 1433759)) (node (lf 102815948431523) (lf 138548666662936) (lf 102815948431523) (lf 102815948431523)) (lf 110514274869385) (lf 7181459491)) (node (node (lf 711652314142883974) (lf 3473751) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 97318457376912) (lf 139652339056726) (lf 97318457376912) (lf 97318457376912)) (lf 7449747535) (lf 68726792478797)) (node (node (lf 10805813397) (lf 3375485) (lf 10805813397) (lf 10805813397)) (lf 4094124085) (lf 123709622509781) (lf 3080313))) (node (node (node (lf 319495) (lf 3211535) (lf 319495) (lf 319495)) (node (lf 6641602578041397330052) (lf 16643981319) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 46734412128323) (lf 12913288357382577569822)) (node (node (lf 3422724115) (lf 3359035) (lf 3422724115) (lf 3422724115)) (node (lf 4094042157) (lf 109963242962996) (lf 4094042157) (lf 4094042157)) (lf 8560262142083443753096) (lf 127558718357668)) (node (node (lf 101715631349909) (lf 3514795) (lf 101715631349909) (lf 101715631349909)) (node (lf 1387141674136125460) (lf 136354743648356) (lf 1387141674136125460) (lf 1387141674136125460)) (lf 16040845519) (lf 139104127639725)) (node (node (lf 6375596055) (lf 1089543) (lf 6375596055) (lf 6375596055)) (lf 95509714816837451367415836) (lf 136904298930329) (lf 1711436585126035516))) (node (node (node (lf 368657) (lf 3424537) (lf 368657) (lf 368657)) (node (lf 95668787273862) (lf 14227767313) (lf 95668787273862) (lf 95668787273862)) (lf 125908377215173) (lf 8265145767599913156766)) (node (node (lf 46732801122323) (lf 3342661) (lf 46732801122323) (lf 46732801122323)) (node (lf 8707709976289488486564) (lf 125356808634426) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 129207314800843) (lf 136355080077512)) (node (node (lf 50029859659795) (lf 3457387) (lf 50029859659795) (lf 50029859659795)) (lf 170428463464486) (lf 1745091) (lf 69826572574799)) (node (node (lf 2214846489) (lf 14227767301) (lf 2214846489) (lf 2214846489)) (lf 4228341791) (lf 122610379350171) (lf 210015244501054))) (node (node (node (lf 1679517) (lf 3178789) (lf 1679517) (lf 1679517)) (node (lf 128105521225897) (lf 16912449553) (lf 128105521225897) (lf 128105521225897)) (lf 113812943986883) (lf 141302345441441)) (node (node (lf 7822122132367603810436) (lf 3375437) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 11745452199) (lf 117661971955796) (lf 11745452199) (lf 11745452199)) (lf 100344827939109294114947140) (lf 131407546245323)) (node (node (lf 981886983952621714) (lf 3359091) (lf 981886983952621714) (lf 981886983952621714)) (lf 33539064422427) (lf 14832804037) (lf 62129856946257)) (node (node (lf 3422871587) (lf 16912449541) (lf 3422871587) (lf 3422871587)) (lf 105015844126878) (lf 12839352759550854397980) (lf 141304224751841))))) (node (node (node (node (node (lf 286727) (lf 3162371) (lf 286727) (lf 286727)) (node (lf 11476967587) (lf 1187847) (lf 11476967587) (lf 11476967587)) (lf 4228358193) (lf 139103322218715)) (node (node (lf 647185) (lf 3375401) (lf 647185) (lf 647185)) (node (lf 8560118009301034123400) (lf 98966247473176) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 1646665) (lf 9445746397716005126304)) (node (node (lf 47830433718291) (lf 3293521) (lf 47830433718291) (lf 47830433718291)) (node (lf 16040583343) (lf 14227996756) (lf 16040583343) (lf 16040583343)) (lf 14027432133) (lf 130857723322538)) (node (node (lf 2214830101) (lf 3539315) (lf 2214830101) (lf 2214830101)) (lf 11584825526706189451290) (lf 990910679573102740) (lf 13577312605488510795824))) (node (node (node (lf 73733) (lf 3211529) (lf 73733) (lf 73733)) (node (lf 88255274414894044227608580) (lf 14362402902) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (lf 6644392003) (lf 9298154428528259072156)) (node (node (lf 139273) (lf 3391797) (lf 139273) (lf 139273)) (node (lf 129205167055019) (lf 116559507521576) (lf 129205167055019) (lf 129205167055019)) (lf 114912455598217) (lf 59930162274341)) (node (node (lf 18143619768341) (lf 3440987) (lf 18143619768341) (lf 18143619768341)) (node (lf 3557187603) (lf 136354072559706) (lf 3557187603) (lf 3557187603)) (lf 7449731143) (lf 68727060930637)) (node (node (lf 14832607389) (lf 3506557) (lf 14832607389) (lf 14832607389)) (lf 33539064504349) (lf 136903762043081) (lf 140754200363224))) (node (node (node (lf 1630343) (lf 3391763) (lf 1630343) (lf 1630343)) (node (lf 2751782947) (lf 17046757502) (lf 2751782947) (lf 2751782947)) (lf 55531042054213) (lf 123710025195679)) (node (node (lf 10134659219) (lf 3277117) (lf 10134659219) (lf 10134659219)) (node (lf 90673421238059478307651620) (lf 125356405981236) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (lf 58829979607107) (lf 6644359207)) (node (node (lf 6789122479188201341064) (lf 3506533) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 103916265447573) (lf 138554169589866) (lf 103916265447573) (lf 103916265447573)) (lf 62127843418185) (lf 1067481769849749676)) (node (node (lf 12819112095) (lf 1187973) (lf 12819112095) (lf 12819112095)) (lf 139100906021021) (lf 9150562459341049888920) (lf 141304224522429))) (node (node (node (lf 368669) (lf 3244315) (lf 368669) (lf 368669)) (node (lf 1333088032240467976) (lf 14630920282) (lf 1333088032240467976) (lf 1333088032240467976)) (lf 8412670172895966150788) (lf 123710025212113)) (node (node (lf 83417800140907063963435012) (lf 3342663) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 7449485359) (lf 139650460008506) (lf 7449485359) (lf 7449485359)) (lf 1679437) (lf 61030211084387)) (node (node (lf 10404369013426501156891) (lf 3162479) (lf 10404369013426501156891) (lf 10404369013426501156891)) (lf 101716973658265) (lf 1794243) (lf 69826438324303)) (node (node (lf 123705863938201) (lf 14630821978) (lf 123705863938201) (lf 123705863938201)) (lf 8523341871) (lf 14967070875) (lf 141304358887615)))) (node (node (node (node (lf 9518817198302440767492) (lf 3227907) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 29139809902627) (lf 10201653272) (lf 29139809902627) (lf 29139809902627)) (lf 1441185969645944864) (lf 139103053766813)) (node (node (lf 9961593105864873607174) (lf 3506473) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 58827831894059) (lf 117657945423896) (lf 58827831894059) (lf 58827831894059)) (lf 1477224663142154308) (lf 7181475939)) (node (node (lf 2080563219) (lf 3424597) (lf 2080563219) (lf 2080563219)) (node (lf 7583703087) (lf 119861129461846) (lf 7583703087) (lf 7583703087)) (lf 15906480325) (lf 62129722712165)) (node (node (lf 6241361941) (lf 3424633) (lf 6241361941) (lf 6241361941)) (lf 103916399583387) (lf 188022797295638) (lf 811059))) (node (node (node (lf 1122437) (lf 3178765) (lf 1122437) (lf 1122437)) (node (lf 99517413499043) (lf 1835143) (lf 99517413499043) (lf 99517413499043)) (lf 1614019) (lf 69825364451415)) (node (node (lf 1187977) (lf 3522869) (lf 1187977) (lf 1187977)) (node (lf 1053944579064430763) (lf 125355600674856) (lf 1053944579064430763) (lf 1053944579064430763)) (lf 128107668971721) (lf 1603340847750348836)) (node (node (lf 1261025489527685140) (lf 3277149) (lf 1261025489527685140) (lf 1261025489527685140)) (node (lf 3959840803) (lf 15705309290) (lf 3959840803) (lf 3959840803)) (lf 14027448519) (lf 110016382146554406048989228)) (node (node (lf 2214846487) (lf 3408255) (lf 2214846487) (lf 2214846487)) (lf 4094074925) (lf 136904298930389) (lf 1153058409375531192))) (node (node (node (lf 79791760533807327459983364) (lf 3195157) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 335911) (lf 11275477032) (lf 335911) (lf 335911)) (lf 97926681115943859833552900) (lf 140202833862863)) (node (node (lf 1237139) (lf 3440961) (lf 1237139) (lf 1237139)) (node (lf 15906218155) (lf 138550545711156) (lf 15906218155) (lf 15906218155)) (lf 120410416455883) (lf 196819158614054)) (node (node (lf 7969822190145161576584) (lf 3424615) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 103366442524820) (lf 17046683760) (lf 103366442524820) (lf 103366442524820)) (lf 123709085573321) (lf 7584211051)) (node (node (lf 14966579355) (lf 11275378728) (lf 14966579355) (lf 14966579355)) (lf 1135011022429913260) (lf 51133398212635) (lf 140754468700348))) (node (node (node (lf 1286289) (lf 3522847) (lf 1286289) (lf 1286289)) (node (lf 101716168335497) (lf 15302008932) (lf 101716168335497) (lf 101716168335497)) (lf 4899528771) (lf 123710025179297)) (node (node (lf 99516339626131) (lf 3457353) (lf 99516339626131) (lf 99516339626131)) (node (lf 4228243495) (lf 15034024008) (lf 4228243495) (lf 4228243495)) (lf 7315497035) (lf 59930564976683)) (node (node (lf 120407060603027) (lf 3309935) (lf 120407060603027) (lf 120407060603027)) (lf 101716906541208) (lf 186923151433796) (lf 110621361578709332567638062)) (node (node (lf 1008894837687255184) (lf 15301910628) (lf 1008894837687255184) (lf 1008894837687255184)) (lf 8523341883) (lf 51133398294605) (lf 140754603065534)))) (node (node (node (node (lf 1204359) (lf 3350935) (lf 1204359) (lf 1204359)) (node (lf 55528894275619) (lf 12080701492) (lf 55528894275619) (lf 55528894275619)) (lf 175926021586976) (lf 139103322218701)) (node (node (lf 1302663) (lf 3244331) (lf 1302663) (lf 1302663)) (node (lf 10994736881380318609451) (lf 128653061865496) (lf 10994736881380318609451) (lf 10994736881380318609451)) (lf 1477224663142137864) (lf 811075)) (node (node (lf 84023517438318590189256710) (lf 3359063) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 7583703081) (lf 14362214486) (lf 7583703081) (lf 7583703081)) (lf 5436465227) (lf 68726792478821)) (node (node (lf 10537361557) (lf 3539321) (lf 10537361557) (lf 10537361557)) (lf 103366643761306) (lf 14967054551) (lf 3080313))) (node (node (node (lf 1105927) (lf 3293453) (lf 1105927) (lf 1105927)) (node (lf 125905692598437) (lf 15704580202) (lf 125905692598437) (lf 125905692598437)) (lf 1613893) (lf 69825364418639)) (node (node (lf 1204243) (lf 3473719) (lf 1204243) (lf 1204243)) (node (lf 4094009387) (lf 138549740404776) (lf 4094009387) (lf 4094009387)) (lf 8560226109437932765320) (lf 130307497435301)) (node (node (lf 119307280507029) (lf 3277151) (lf 119307280507029) (lf 119307280507029)) (node (lf 33538661834773) (lf 17047486590) (lf 33538661834773) (lf 33538661834773)) (lf 16040714443) (lf 130307900350669)) (node (node (lf 4228112411) (lf 3539327) (lf 4228112411) (lf 4228112411)) (lf 8389107741) (lf 136903762026649) (lf 208915598770268))) (node (node (node (lf 7379382255801213173892) (lf 3277079) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 385063) (lf 12483436602) (lf 385063) (lf 385063)) (lf 125908377182403) (lf 140202699612319)) (node (node (lf 46730922074131) (lf 3457347) (lf 46730922074131) (lf 46730922074131)) (node (lf 12684992677) (lf 117660227125306) (lf 12684992677) (lf 12684992677)) (lf 129207314784459) (lf 136904835899561)) (node (node (lf 50029859676187) (lf 3359083) (lf 50029859676187) (lf 50029859676187)) (lf 4228276263) (lf 1008921229187940496) (lf 8523751535)) (node (node (lf 8191210140627843104918) (lf 12483338298) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 1564735) (lf 1558297154224209946) (lf 69826438225983))) (node (node (node (lf 1417349) (lf 3277089) (lf 1417349) (lf 1417349)) (node (lf 101716168319113) (lf 1187952) (lf 101716168319113) (lf 101716168319113)) (lf 5839052867) (lf 123709890961569)) (node (node (lf 117110136316053) (lf 3244363) (lf 117110136316053) (lf 117110136316053)) (node (lf 11879702695) (lf 136352864600136) (lf 11879702695) (lf 11879702695)) (lf 6241755205) (lf 13355938164705535279146)) (node (node (lf 120409073868947) (lf 3441009) (lf 120409073868947) (lf 120409073868947)) (lf 34638710399019) (lf 1531274456545656852) (lf 139654017663150)) (node (node (lf 3422855203) (lf 1089648) (lf 3422855203) (lf 3422855203)) (lf 8523341855) (lf 68725718605853) (lf 141304359002361)))) (node (node (node (node (lf 1597587) (lf 3514795) (lf 1597587) (lf 1597587)) (node (lf 55528894341157) (lf 13422878792) (lf 55528894341157) (lf 55528894341157)) (lf 5033730115) (lf 9298167940976811344076)) (node (node (lf 1695903) (lf 3178801) (lf 1695903) (lf 1695903)) (node (lf 129204227498147) (lf 139648178307096) (lf 129204227498147) (lf 129204227498147)) (lf 128107132035271) (lf 1876069)) (node (node (lf 963853893275631750) (lf 3490135) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 97318323159184) (lf 15034171482) (lf 97318323159184) (lf 97318323159184)) (lf 5302214727) (lf 68726792478765)) (node (node (lf 12684894365) (lf 3391869) (lf 12684894365) (lf 12684894365)) (lf 4094124077) (lf 136903762043093) (lf 141303956185305))) (node (node (node (lf 581639) (lf 3244303) (lf 581639) (lf 581639)) (node (lf 8412490009117514285188) (lf 16644104312) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 55530505150531) (lf 12913288357382309134366)) (node (node (lf 1812127763) (lf 3391803) (lf 1812127763) (lf 1812127763)) (node (lf 7315267629) (lf 116560312827956) (lf 7315267629) (lf 7315267629)) (lf 1663051) (lf 129757741613220)) (node (node (lf 101715094446217) (lf 3375461) (lf 101715094446217) (lf 101715094446217)) (node (lf 1387137825643986964) (lf 138553766936676) (lf 1387137825643986964) (lf 1387137825643986964)) (lf 8781650092566125297862) (lf 139104127590605)) (node (node (lf 6375858207) (lf 1106053) (lf 6375858207) (lf 6375858207)) (lf 103916399665325) (lf 136903761928345) (lf 1711436585126035516))) (node (node (node (lf 630801) (lf 3490073) (lf 630801) (lf 630801)) (node (lf 95668720124038) (lf 14228267092) (lf 95668720124038) (lf 95668720124038)) (lf 125908377247941) (lf 9371954918371161129118)) (node (node (lf 29139004497941) (lf 3162439) (lf 29139004497941) (lf 29139004497941)) (node (lf 1433647) (lf 128655343566906) (lf 1433647) (lf 1433647)) (lf 129207314768067) (lf 136355080077480)) (node (node (lf 50031738740763) (lf 3178861) (lf 50031738740763) (lf 50031738740763)) (lf 170428463464470) (lf 1745043) (lf 69826572574767)) (node (node (lf 2214830105) (lf 14228168788) (lf 2214830105) (lf 2214830105)) (lf 8523341883) (lf 14832853195) (lf 1720444884026638398))) (node (node (node (lf 1679533) (lf 3195173) (lf 1679533) (lf 1679533)) (node (lf 6789194545579406164104) (lf 16912621692) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 118211393167559) (lf 141302345375905)) (node (node (lf 7822230218758660702340) (lf 3457359) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 12819226795) (lf 119860995244116) (lf 12819226795) (lf 12819226795)) (lf 14027432139) (lf 131407546245291)) (node (node (lf 1286173) (lf 3391859) (lf 1286173) (lf 1286173)) (lf 94902964506261946789871642) (lf 14832803989) (lf 62129856946225)) (node (node (lf 6644097059) (lf 16912523388) (lf 6644097059) (lf 6644097059)) (lf 139650796044462) (lf 12839492372788972978204) (lf 141304291885304))))))
set_option maxRecDepth 524288 in
private def p2466245 : Prog := (q (q (q (q (q (q (ReplayFast.packedGroup 6 0x32de34686ce996b319c4ee4cb38d1a1d5c3664cb199422222657c303014532b65d489aa9957329c4664ca98a3a1f62653c9a1114d32963158ca398961f62650c9a11281327e5c1888690bf24f442f4c9d98161f6a000c00113c1326e3d58c5d0056009c4d589b11046206c44388b504ce0d744e6832106d2274264cc8b1135a232a64bc81b131d218e4cc8862992b263c4c888ce99271d5c3ed4c91919e323e40d898f0f2d316e36d88bc80030004014802718b604d2646c1d50809322e1cd87ce98b7216c40c890d005a00a462d4c898ff627a2643c5a313d132160478165107a21964cd886499071c845f84c818eae1f6263fc79918fb30e43ee4c7b8b1a149c3ec4c798eba1f62000c10d000131de1e1839498eb26ac41189730f0931ce015802907660d0c45288a71152208c40c881b135623344d187db08221dfc3dc4c7184721b6435d4c6f87461eea446c81d111931b63c888a5135a25f2001c7410101000600189e1036a040c0004b698f361eec4c689b99342267a44fc819133e1eea000c1d913d2054c03089c1000226e41f283d907c228044ea8163113e219428a8b68988b30dc452400393c2317c4fc800302063112635c8a7103222241334bd597aa26aa634c5a30ff6192c344859b0ac614bc3d3849f0901319e01680290ae531763ed875713e9311662289cd005a00ac014802704ce31744444c6397062292622c9e903b226ec016802b0b46318c5008c450f1e0c844e888bd0dae27b44fa86ad0eae25043668c6590322532622c02b00520d744588823114a0cfc4e88c451179318e2d187fb0c961a242cd852f0ac61e9c36d848098bf317c4f04c618056009c60c826698bf1e640168029131a317640c890d18b715cc2ac89dc98b32df44584003821a000a62bcbff067531564118c5393561f6a457c821115d31464868c4f903231364c68798989730e43cc437d8f3626344d088a7067d000e4f0824f139a06d4081835906b6000c4fc837d188b1b5c4f6868d188931262b98c47903e244a622c02d00561ab4621c93f1843208c6104c418ae630be4a2897b1221308e4898bfd927a22b25fdc9a1121922f61b487ac901b2ee4455437d93d2168c3d687a706d21ff43fd89d113fa27d450083b300cb1d5c5f687da80072734621824504ae000c4ec802d004e3102001c9e1185e27a40a9806500c2270400089b9090e1e6c4c5898f1046206c45e89ab12ee000c1be808f107620f4404880d1202257c432854902c60e0420683a313ea0194031878b0f1a1d3c399437d83b214541be89d5113e28045e8c76b0fb5227e4e189bb0c962f441cc81d70fea0c04051437d87020e6c20683a313fa27d43ac8c3f0f0a280438687f90f99000e4f0879b1316208c4be80631382000c4dc837d011e20f44068895180e0a521becbfb06fa30bc4f6802b00521e6c4c68819114e0cfc4e889cd0472263c40d88cf1316208c03189c11846202444f8bfd063210425fecc2f13da1e6c4c7881b119e262c41189ab0eb210441858bfd0506127435e4c43805a009c61789ed0db22764620c79d1316264c411881d12fa23bc24986c70f2130fe3ab8c3d8f3a30ee3ed8c39931630de4d689aa985f1a346174c358e4227b2619c79d0d9630c65fb898a985f00b40158c2d8d5a30ae5e7879a9853263c4c88976984f1a343564c2380c6000c4498c2305293096477897b1325308e34a8c2192fa1e4260fc381183b208c45e4c1b805600a419f4c19911a207460a4c1788ba12f260ac9930f3523c640f88f098271cd43e64c118b661e9a607c4790b1a14a43654c0d9236302e4c889b0981320fc471c98911c5301e34a8790980b11d42494c038c5a11e42c64c0188d61b2a5ffc79b179b2f344534bfd93d22dcc2d08a010c96166a5fdc06300c2000c000816305262266434896d11312fe619183a906752fde4d6894a97eb14340404bf3888e1ab25f8c68d0d552fbe3fd85bd0f552f4e2818bd297db0c844d589b11046206c45288cb116a0cf4209812706bd2fae170829297d31af435d850f08c12f7e29d8bde97cf0aa43854be58d1e1c3c37a4be38d1e1c5c3794be1933a255e4d6895697bf0c1c0514bdd8a0a0b3c0404bdb848a082a5ecc2a307312f5e132894b17ab26b44434bd38a0a1f2a5e8c3fb07f2028a5e7c941179b26844c64bcb822a044c5b64bc99526038c5624bc786ba1b345e2c8b7178725ec4a84bc181a615c25dfc20d0d7d2ef61fd865b0fe92eee3548bb9903a25125dbc10d06bd2ed6127835c9767038c5d8c58f0ae22ebe5d48916975b2064453833c9757206448685709753208c4854ba78d7e1ae436b823c9713003c10f8b88974b15a42b38022974718340404ba1878e2dd25cfc7070e160b6c2828080973b08341054b9b933621ca5ccc83d172f01b44068830972b1d3c3664b93900e003a5c8c4df0e112e3e06e8b8d81ca2e2e0078b8980da201c4cc882e970f1e6c1ae8b8593162e0e4d688b096ef2ddc41d4b8196ee224a5bfc91716fb208c5bdc98b0f292de64798b77933224025bac73d0e7602025b9c3ef0fb52dc63908b6f87661ee25b6c25504ae2dae007808f1016266c41e4b69901a2d9e41e808e96cb1edc5b1c81b13452d863c8879712fa26b44c54b5f885a1c125aec5630aca008a5adc55d0abe03dc0118b5984560d425abc2390d79) (ReplayFast.packedGroup 6 0x378648c89a112fd377e23a8447175f16345d7856e8243297c531862b0bda02d40578665024229ec3cc898b131a208c40c8917121a16342b7846b086e34be25a8bb188ea296a090c095012201cc03781210cd219843fb8628824304843d5481d87361eea090c12114c6297c31585ed016202bc5358669103a294c5d88a4b02920db40698a4f06421e9c52f8a631bbe29bc10e833f1a5e22b26efc6d514b6336e23a8cdb0ae12ec640e8dcb14a520761b583691496293c086858f122e2474411881d110e242c4a887a71762296c0258ddd94ee35ce1278bb3862e09a25d8c0b5015e1b54537868d049e15bc367843708d612d2090c10314c618ac0908dcd14f5048652f85ed0c560484529810314c62ec45d98a4a9763294c0818a63016202bc0488a0b02460c84063815106da293c6b988b9103f207c48f858e824302c4057809114162ec46ee8a7b02420dac0a84ddd820637345314bb18206298c0698bb09bb733544c54dd99b92262a6ebcc510ae1375606980e3069e294a6e9c09100de3746068817a9b9f0c8419e4dcd96fe163a6e5c0e30ae2242c6e4c10d1046245c2c74dc19b820cf26e3c3170f093716223856e9b8719143434dc199aa22926dfc7510fb136f6086858e9b7718ac6dcc74d0fd936de6158bf29b6b0da43d44db38e9a326a6d8c79d179e1aaa6d7c6070f9d36b63a387d09b571a3c3554da997fe0d0a4a2c81d128a1aaa6d3cd3f088e3102468c9b70826208641088d09b4b24fc3554da3849e1b326d0c7610d95367e4d1881b12861aaa6cec3d91b370ca45da4d9996c635da5d4c0e312fb1e442b98ba912f9365e0868d9586520d7a6c9c2630f092d8e5b189429b2311d43674d8f8ec21b326c6c35d04c610426c5c0f706a5362622286a89b0f04346c2c3d906bd360e38687d09b03093c3674b858f362e141af4c5390461d841f28c529aff1a3c38c8d7d88921aa26bdc5ed0add35e623a85909aef1c5c3dc4d75940e270c05280d701c22e2a6b9c24f06c135c619487909adf1fdc3e54d6d8d1e35ae38786a89ad31644245813081bf077c06f812e9017266c4054b999732023a6b3c10d0b21359616082bb0831358e08683609ac316bc5354d5f87c604546aec32106bd356e37d86f509de13226acc76119e1355e06f833c9aab038c2b94d538d9a2df65be894a9aa30e742094d4f86460e7419d4d4d841a352e3868bf0905f20bc0364d498c561a1a6a3c3b316d135163cc871116cb2d944c74d438f2a29ea6a0c0e30ae134fe22386a89a7b0c9c4044b9398821aa2404c809172534ee3ca898b1a73208c48b8d3788ea163269ac7170f6d34ce5b2890e9a631e540718d2f1329269e4d38d2f988e15c2696c3b30f7534ae071833c9a531a3c38b84471a4f1aa4692cb651285348e3db8c4f989e267a690c4470d52347e617856e9a3b10d468785df0f95346e14682910ba617440ad8161098e130c5c54d1987be1f7a479c99911e50f46216850108cd0f3e1e8807b079d345e3dd8d15933a344e41189ab16e5344628585070d71343e5e984e09a1b14342304d0b965a168c5894d098b4e16e45884d078a1a119a682c0b1016a298c53585a30d11340e02581349747183c5d14cff8f7e317e610899c96b7229c5ad8c5e99fb17b43e74b5b96b633f44e84b5b914e00b40148b5b1a0227725adccff000227244dd802516b533fe453800113920d9c67f4cf799ee2772680cc510ae523be4bd88ee99ff0df44e84cfd86fa229a67dc70d0d7133e622e858699ef1e646338cf597f62632679c2d7010133c61f287da99df0dac3d54ced86d61ea2675c823122e1632674c7b719cf30dc4ce4cd98b561eb2639c75718a92e6e36a8c68914f27e46398b9b13a200044e4802b0052339c190833f114e22ac4568819103a207c4448945122633a43d88cc313da1b5c66c89cc99d316dc65a4ce7805600a41b689cd06420cfc453881911123362639c9f9173627444f487fd0ff627f44fa8a0107ca31ca672c9a30f6d338e4d0888899c30f943ee4cd98056009c66c4cdf981a163266ec9911235336e5d7858c99ab26b448b4b9b800227241b58cd5173600044e4836b0f5a16f44f44cd9849e099a66aca0117de27a2669c31704d533265fb893e98bb25143ed881d13652e6e1f2802b004e2e6c4e689f5062e09ac66a888697371b5c4f68cc3199e3172462c99b118924b65cd892c800304340004ca98d2a326e23a86ca86fb00ac014832106f9318628d8ca898bf317c4e64933933224ca62fc24f18c100060008c5e99130f9464948459276205e04788171089317e62f89f8800304340004c8787520e0a634ccc313d900064f08c87191227840818c69020600044f08c8907ca326c634ca0113d2270c4dd864b0b361fc43f68bdf038e31a264dc55913ba326c4ec89e918ce00b401480271216243441188191246216c47581350926125c0ec846b0a82166c345862b0c8217b46644c9b8f4e1b6c4e6824f1935322664483e519a5335e190833e99a7334c644cc891401334e66989dd18ce242c66ac82313563172669c55913c133460bb839891232084448488b9322222a667cc37127d33363b587d8999732fc3dd4cc98ba62792663cc4117e5331638687b8998700b40158c269983117435c4001821a000265fcb63115132f65b1890e99771d5c65cc68d0d95)) (q (ReplayFast.packedGroup 6 0x189273cc3d70fb539de312860714d539d61eb84169ce71b2c3a78a729ce32f0c48e4e6f98721f62736c68d0eae302e3c887d918162602313c7dd0c4e26c2735c55914c534163db89a30c4f26444a78cba8c4b341403780730c4e15643124e0b933a32264d689ab191120f61ef8c6f103331cc4ce4625824202d441e80b100de01cc68286250d1229fc2f68e0b15061fec40c8a7b14ae39a66278c6e982f1b5460b4e0b94c6299c31787d51a0a29fc2f68ce1135e268449285d302a6382a682cd0514ed399e5bf858c9a0b20f409080b5016234145ae8a6a9a0b341453d8e659506398e3ca898f132239864d88c88982f02d40578c169ca70c5c3c54d1d93661e2c4bcc97b12f1341641e8121016a02c4682868914d534163fe8a6a99eb33d42b74b5d8ff21a22458c79d132625ec4a88da2907b299c090806f00e617b453586751162298c682859d0b42169453d8a5f0c4e296c6f68a6f107a17b42ce8a5f0b42296c6f68a6f0126025472985a51496167452f8b5d1a62294a5fec91317fa0cf25aec59d14be1e744c689a1121a15bc21b8b5c907b04843f68a4b14f617b43cd898d134224342b880e114b615bc2218437131e26444d8899312f625e46988a531506281c05289c3012a34745398b5d0e1a29dc3a88dbf0f0a1f6c31981bf05ca20c6047883d13360c54418806c96bb271c50586bf04662d7268ec7351a3a1c126f6c44718a331442b748b194d619d453381210bda22c453d85af0b72297c52d8ded14de111c2b7890b135a252c72f8a830c5e377a72fc7ed0e9a397623a8cb89cb71c3c6d54e598eae395e23a8e5599be1f62723c10d1b7a0f94717cde706bd37b64588a7b00e601bc53585af0c4e16e452d85bd1496297c5338093012217b47178a830c5e391c5298405021a36f41f28919123e268449e89251172174c1af8153065237b2723c0e319b538be535867500e601bc4588a7b0b5e189c09087f107ae1fb42de8a4b14be024c04a85ed1c5e295c7238a5307861f34729c7350ef1393e00e80210ad5391e08680e3064215c41af8b83121538be09087f1012602441ba83fc97630c8c19e48b194d619d409085ed1762391c52f8a670c5e2a0c318862d0f3226344c9898b134225ec4d6890d12a222c448b85710ade393c1eb87f30e9a38bc2c58e5186b61b42717ca07014a270c2c8847508ee296c2dd8a4b01ae2db47174e4f940e02944e18e4f0b220d8c1af8477065a2db2727ca07014a270c2c5810d149616ec52d8439179639363678e4b8f1e0d72724c35f17960d7241fc83f011d391e53585ad0b62292c52d8e458f2a262c4d689171c7b11d46b34bb194d61e644c589ad122e163471e85bb176138f64c589ad122e377248dc991123634da71bc4751c6b163448e8ba592f62544365482397aa0d7a40cc8230fce17b404a807300de29fc5d286250c4e1fec53d8a770f2e263440c899f1a8a1edc539870d1c892e9641187e714d61fec53d8ba514ed351638887b6974b29fc2f68a0b138e177c5d28be71a8a29ca6e9cbe10de935861a7835304720dca411c823072a17846e948238f8e0e6c6b087fb104629fa719c7210d5135863e3807300de18a4671c55b0c49208e53d85ed16d10486090866914d5048671a8a7b024238f42f6862b024238cc5318e3714fe38d453d8a7719c6294c4118d610f6e1c8453748239c6a29ec7198a63024218ac4ce8823122e29ac2d78cef1bbb36f45254ce387663774527831719c5377636b86db14de296c39084750f8233ac4ce4ce399c6296c23a858d122e208c4ce87ba99c71b54537824f0e4208743e0826519c6267a6b0cd610f4e33bc36a86d71496296c5278dbd009624844488ddc9c870ea43dd4e35989e38dc53f8a771c6a04842f6809500e631bc52b87b70f761c34388839b14e6156c7218e458e0a15742704e438fd6374c1ca4e419032267c6964e3f903a0d3a71ecd610f4d38ee34a8a729c7320644cf87b69c6f38cc09080950122182c309865c9c6b38cc09080950122198430186629c6715640904b658f2e1c845b24e3197ee2672717c3610f1e1b32716c7bb043a38ae4d488af067538a63c18e27935638964d689729c4729dc04a80930e1a1c447048a729c172a0c0498091080a33844d58823133a1eec1cd83a31c15388607b81509c3f339c3dd4e1d8eae328a4a0c94117e1386e3a786950d953866190833a9c2f04941b74e1587361c343e64e1387ae1d343f74e1186e203dc1b947df843a2fc2090c07300de04843ef864b0ca618823efc7df14d5383e1f287e09c1b16ac6774e0b872a295a40dc94f103626c43ec4e098ef61c12703c70d0d5138162b78bf71215302623d8c09011d380e2d387ac9c03038c19f4dfb8d1a368a3efca8314be18ac2f686650cd237c453d87ab0f4e1f7c5298dfb14de3804527836d0db6292c52d80e3088e15dc6568ce09c0329dc537868d0eae0c846ffc24f0f2237f63668c6598ca25fa6fdc6d7149e0c841278df987ca33846fbc35d17ab26c445ac99111691f7e67783691496293c1f287df14de1b5452d8a7700961d5c6ee8bd50fc51f7e12783e50d1a29dc3ab87df0d9a37d64d88df39322253a6f8ca831bdf18ac6f54ded98ee295a6f5c7991316208c4d58ce0824304845354de9873a0e0a6f3c91f127a22e26f2cd711bc70d744bf89a11165) (ReplayFast.packedGroup 6 0x234e4cd88f4912b266c44a487f933621fa427c99b109d224e4cc88929097264442548479342211a062c9a10189230e4d08924917f268445f489d935a248a101c8d30405070646981c08327234c0c9484191a6210243dc8d3118521864698860908724f44214839927a20e2437c93d125121b649e891e8a5725ec295442992f610a2163c97b058d1e464c3879090d726143c8484b93021e42424c9830f2114ae47f852a89fb23f427e442991ae10a2423c8d508510b1e44e82c6840721ec10141c190de0702421c86d0381064e4358192818b211c06248419096031241cc8490189023e421808e906b2104047406d907201b2419c83300d9205641a806c801f205400748139026003a408c811001d203e407800e9e971a3c7574ea38d1a3a8a5e5c03b17952db601e8b6c900f00ac4034f498e9e32a2782c36d1e093bf61b68efc822f00ec08b431981560c620f0c0a903c103a601480e881d700a4075422580560892110c02b0441089e0158226844700ac111447b807e11ea226c02d0899112e016844a889f00b42274549815a1522027c027009d0136013804c8a9702b42a54051804e0142073c02901cd3c0e36a8e0285930b2c78140b381660b22686c0351a19341e01a8d06890b011c2424483808e120a240c0470901119601a846480b3010402c4557816a155a2aac0b50aa9154e05a855281f700c407d40ff806203fa07ec03101f904060188100863b02cc18e431f81660c7a0f4c0b103d107b605881ec80ab010402a41ef816207ba02bc04100ad2fae1598bea97bf011c5ef411d8086047208fc043023d0976022825c8247010c0914461806a118218dc0b30635090e019824283d702c40f5425b808a096a12fc04504bd119e01a846688c700d42314469806a11a2120c033048108fe019823e847b00cc11e4ea58a023a921e8c03507a13d1e36b87ac900f1a3434b8699001e088c403899910f93d163c7832b04421aaa164c2c906353d0e03f83d4980f389c3ed497f934225fc6034f4189ba1c1279fc4890f053cf626e853e92bb25ec4ae4f339e661e6279dc62b0d053ce602981509e6f0cec454c99111513cd63178afe92b326844ac4f33933e2632798c19b07293cbe0e783949e5b2dd43e64f2b85420e4a41dc83b011d3ca616782ac9e4f192c3f84f258a021afa791c3bb0f753c8617982f106b93c7e0c7833c906f01b449c88369e3b18bc2c64f1b8e221ee278cc321021a0d846f385929e2f0e6c76f4edd9dba1e0a78ac757160d3c4e3468b029017202c00748db9312236a788c2e505c60d72787c2a707253c361cd83929e17240c46cc99b11b13c2636d87a89e0f1c3c5824f058db61ebe2df87ae9e07081c1204f0184120e4a77fc2ad07253bf602985bf029d3bee0868a8c9df330346de4ef799ce1ee24cfc9a1133e1ee277ac74d0fe93bce12a86990d992dde5bb808e9de30aa41c94eef8c561f62776c6ab0f0a1b34106830b048a09fa775c28b17c93ba636b87a89dcf0e6c3dc4ee58e421ee2712c7211dbd252e712894a9dc71b6c7014ee18d2a2c1276fc7851dbb1ee476dc9b912e93b6622d86b89daf0e641c98199173d1d1639a87068e871d0c03f874491bf266446f494f9322253c3664ed586520fbc1c14ed380fa01ec3a344019c5e359a1ffc401013a0ffa768c3f71d9f18e43ee4ecd9c522dca5d2c78f174a1f6a765c6d1193b32744a74ec9862e0f7c2084ec78c3a186c0404ec58c2e1864040427784f209dc25e4ec38a321632760c07d00fe0f3275fc351069a068c07e4ebd87462b7a5f4cbe9006a1af2690c68d1a413aee1948eb987b20d7275bc8b31d6b26844bf87909bfb08b435d4bc7849e2f1a6b8c24f1bfa35c2759c3291d5d3a1e1278e870d9532be0228cae9d63111c489c56f12261e4449e89849bc71a546f187909d5f111c5ddcbbb0f213ab6190880c99933324366480d843a20343ef4eab947e028a754c5eb086a138a6f0cd711bc236f2753ccb104cd319623a879118ca1b2a41dc99910752eee5dd8982901b203419d4ea5885a138a751c6cb199333243544ea18f2237842c649679332259a4a0c9a112813a7e191833a9d3b39c42c64e87978a0d7273bc20d17e138ce3fb87ec921b39dc4864e238e1a1eda697c3170f19341605a80af08d634ba4a8c68d1c65245e1a486bc921b18947438a7f1cf6048405a80b100de01cc2f68a5f0c52245c34485bd0b72292c52d847514ee250c4a886cb0d2e1a6448689a11232359a4d5cc6f01c6269a486c90d133e15bc2b887b708861ca46ba49518e9a1d5c3f68a82928725444bd891d1acd245e73d8589016a02bc50580950bda19d43fd8a8314ee245c52d89ab14de1a343908d050f6e11ac4d184b5132210dc4a186a893571b5425e84bb08a6121248bca8314ee1d5c73d86250bda11d448b89ad133a1edc2ef8e22922f245c4a589ab0b221b441ad87da982f16cc60b4e9b8e42111c74cc7b71d2f32f42b7490f9322243a74ac991128521764c8885c974b2e944d94e9387ca3a3a748c41319320d7a747c3211d1634b2682c7211a0923b64c888ec9d1b1a543b08da298b331641b14e8b934622d41af4e7b9cf6298a45dc8d311753a264d887da9d0f180c5354e8587660cf2741c68d0e4234fa740c7210f6d39fe3a68706931f1e544c789911cfb26c46784e7b8ac2))) (q (q (ReplayFast.packedGroup 6 0x6d405f8164a0d311d424a506785de0b941345065837606c4099506386460ea472187b909f6307c8308185031e0e0c19e88a9118141862fe8815125d417e0c7905d97fe0cf282dc019120d416600c8960983f0c8c60f50578172163a82ac7611689414e3768294800300a401380010261414624b8a58a09f3a7c1d2904d841e2e2a825c0bf0b1d412606e8340a08b0c8c1d48835107621a48228e430f7217e42fd882f183f0e9415c8c1f1149411619189a3133a22a460e90450705411e3788294a08b0c8c804833d01ba0592821c0dd0ae141065e1884898f718dc63d503f8a4e163266fc63719be333281ac83b206a2d9a81ecac90ea22b2a411c103104540ee0708134a0731d5c56550378f9e1f343a08ba2a06b20bc21e880aa0671a4c348880aa063156c580502f873a0f7c19188a5115a329c60e8c37188e23341c183810fb61f74209841103720bb42948181062220ec438882f03c2038c2b884f70ae540b65988751165d40ae21b86bca05316fc806502797fa15c26d2cc211b49409605380ab04d5408e17382f104c940862108eb4a03f03746eb443d887a15ba80ecc97118121561af8f2110aa045a80dd00b052940662c78a62a02f0c8c1ce880ca02b111c357489982ca226414a501393de1cd44f9875113ed40463478b14a01f111c2bb500d8daa1e9a805c69b1095402619183a7200f039419e50058036005c0225003809609a2800c7390d7d3ffe02584969ffb08743574ffb8c563d127fcc757169932161768c849f3b3e745624ff78d2e3fd634c8b6a9f3b3e745564ff38d2a2cba7f8c69518413fbe3a88b729f3b3e745984fed90f626da7f5c75716613fa621b8572874b0c8c1d24fe78eae2dca7f2cc63137d3f8e487856e9fc3081c35f4fdf8ec21f6a398c73100da25927eec74f1b8d3f6e7e98b2e9fb3262c61b8fd78ec22dca7e9c7971fa626327eac69b1d693f4e191897e9fa309341248b6a9f9f08346a74fcd841a1aea7e5c6bd0d720b6411e4fc9956a3ecc5a543a5874a3f1e10c833a9f8b1cd47e28ec70f953f163a087cd05ae0b3435f87070e12115c29b8d0e9f8723044938d1b07013f0639a87cb0f9a1ae42868fbf834e18827decc0d0fb13eee72c8aee9f7320844db4fb78ea23ed634a8e369f670c5c2084fb187de0d7a605c6950ec2302a7d7c9af0fb136361918f45136226dc45488b510420f7c1ce8d8d1d3d3eb634a8b389f571d8459c4fa987e60fc45cc4fa781d220444294f8d84360e7c188828d1f193e964d88fa38652212a7d0c16117153e7e1908eb494cf299c00d8017003223f27cec39d1f370c5c4c84f99889a003c46e4f978d1a30827c2c3230d1a3e127cac3231d693e4e7c489b09f233ddc0b14f8f901e219a7c6c71b058d215642a883e9f173ad44d74f898d1a212a7c3c3231f0b1e4445789be9f07246469b4f81889215ba6fdc79913262f0c6fd4f7f86463dea7bec80f11ed3dee3ca8a1713193de63468b2c9eef21945b34f75909e039a7b9c79913163dc661b8f44937f0e744df4f6f966e2c7c3178b109edb0ca41ae4f6b8a6214e425d4f6987b20e8c2084f6785523b5a7b2cadf07b20e0a7b1cb15162e1d3c37a4f61839e05ea7afc04b04d53d7622f86be9eb70c04182820a9eb314e42424d8f8d2a363a7a9cf5316921c5c5a04f5796922d3c7aac74f0de53d4e5a48f4d16813d4634687170d513d3e49c891f1e9b1a3c3544a3394662d0c38b8b3a9e8b0fbc3ee4c99813a1dea523c53d0ef6290e04e8660947f116425a445188a212d251dc1d3024528de3a78b2e80b302bc02c4a338e221c8459c4a2f93f629ec0404a2b821a2a42504c01d1411289e72187b70e422b1a511c3a90e42282c50fccbf0f71286e03e8178942f1a3475a4a138e0a266c3a54a0f8d7e26661038998941708745fc4a0981e227fe1a8834f05ae08fa4f3c82f035e20ea4dfc323043a0cea4ddc3d9082126b62d989a18daa1eb24cdc705059e1c2a4ccc2cb0479264619483d9049e0d744c4cc990821261e10d8bf0930b0c847a2402393ee008a4c1c9e3130926064ef898292f727fc4c0496d93d625ea4b0c9fb12d924f65018960927327cc49e492993b624e2492c9d31251248e4e58924923f27bc4914907939e247a47fc9d7120d23f64f388fe8147271c05148f9938e23f2464c9c511f101060178040806f26f401b42f5804a2322164c033059102ce17a80b280b300bc02c4055805e015202bc02f00ad013e053804e809b029c0264051814e0142027c039009d013601c804c80a300e402840a3937e028a00dc01b0145006600c80a2802f005c05140239476008a4c2ca270045260e51180229303290c011497b945e008a4b6ca3f004525865238022927b28dc0114939943e008a494ca17004524965078022924728cc011491f9426008a483ca1b004523fe515802291fb282c01148f99412008a04cc0990045025e04b8022808f011c0114045808a008a020c041004500de01b8022919326ec011409b8136008a021c043004501b6464806c801f2324007488591922212416c8c91059023e49c808e902724e440948f59272241a472c93911f1235e49c88e490f324e443c482b927220aa41ac96d106920564b68814902325b4408480f9312203a440c989110121564c4885490a326244284829931220a246ac99b12c1) (ReplayFast.packedGroup 6 0x1c34390871105162aac40a8837155e2e445585103a03631fc6278a11139a29341d483231c8643542fc85fb172e323c46089b1070643fc5e881b916cd418e071905c979b2f3419e501b94222734526901b20c5422e0fa82b50529418e4e68a4d07520c8c3ee89b1135e22a44dc88bf1c861ee486a8381070606143938721106e220c425820104462fe272ac75d08e23952824d10313491ba60fc8222800f045c84586e907be001a62acc55133941168248b66a037406c817c9af1925406e1d48323137222fc72187b921aa41141c1872718e706148304007a222418c80d8c73000e232c85840079c8617ec86a85f9106e226c1d487b90e2217c41918c1d186e40bc1c090ff000e0a5280dcc732222406a639c32318e6306a888c757180e42d280dd01b20c726a441090b0a037418c3179045144215645124c1f81ba203a374d08b07be29d44fa8a3922220ea419186e9134626744548c1d186e2fe419e83a507020e0c3ed8bd1041e037480d46e987520c8c72187b90bf217ec60f8837172e258c374872f1416229460e8c3707020e0c3ed8bd10372444e1768b668dd30c8c37488a920160cf406e904e8dd323044d886e8a22329d44fa8a3907520c8c88889a3133a22a460e8c3717f20cf41d2838107061f6c5e8820f0176406e0dc82ed107e023c407889b203544465838a7513ea418c317910d8ab22c5a845d0dd2115430628c86d0a1170ea41918a3913ea29d41ef87dd136226bc4dc88bf1c861ee48408383030a13ec41b8963106622a41d4832314162fe419e872f041e02ec805880ea08b18d431983a90646390c86a85cd0bea17dc1c18b9710f62d9c4db90fea05f0ea41918c1d186e0e0c87f8bd1037241127e4c7210f051ba61c086e90fb5215e14a82df0ef51bc643d89a8822f3e741ba8fc90de22adc55987fd218218ac08b85a30b722aa4317902f1555045e31587fd142229341918375221a0f7c1ce8aab0c6618d43178aa90ab22a9c08b88a5194e307461b8c21119a0e0487f87db040210445b38751062a422a08bc39d07be28445268323067a402407180dd222222d442a835f0fb6045c4db8857104220d41878410a2230f7c46789b1082643fc86350c1873a0f7c19187dd135e22fc1c18381136222a4508833d1d3e02ec15a8807109536363fe86130b0e1a2c34285310a0e1e9c25285528de33f241918f9d1b1a1bc45208a7d169a0f7c1ce90c0a05f181c3e587cf1d820b6c1e68199033e17ac343852d0aa51bc64c886f098e7329c46690b093230f7c8578c7311951bc61918a3913ea29d41ce86f10b7a16bc54c8b07205e34aa378c39d07be29d451c87fd0c560c8c1ba910d164a18cc31a862f162e26444528ca7183a30dc46683810fb61044176831118422d9c3788201211526461ce8a7513ea28e41918e9f067a083c2ac8b0701ba2644127830d1eda2d9c459880b221f1a5c75a510d8c0e1a143e587cf033e442e16d83cc908b22ac5dc8e5a8c77211431d4e5b843a396a611cc230ae53f267e48ab521c62aca884c9010a91441e6b68ccf1b7d3f261918fc8a1834304857437786ee1f6a882c5410d11440e4bc8782a16b02b485a5101816202d473d8686a1ff0fc487ec75f0fb5000e39f8002a1f7111c6b65025a04a087453650f78886123a87ad0f721e943e6018803513be184c2c350f7816202d4090868aa1eb02c405a8688a1e7184c3e750f1807e00ec2c850ef8ea21f6a876c825009d43ae2a490e980da242286fc5d70ba205840ad85ef1715436e3618eb49f93436c7e490dea1cf20d45b389370c762e5c22190e58bde15ba871c7971316438661b8fe6a1bf0c8c5a58a3913ea29d41ef839d0f2e26344c58ca7117e30dc1d28d4f067a0e0c1c08bd10fb6083c0dc80bb05da023c5b3880b11363f5414a50dba1b643761ef90af1f721f7286dcf7316953f261ef90db0f2e28f453c8fc9073a430646788cd119622a445f8c37074a3a7c1c190c10701436e639898aa1b326fc5904fc9873a3f2286bc7270f6d43561d590d38e521ee26c9ccb30e42364c5f850d1886e15ba124c69904921b32867c42d0a02118a866c2950701432e36a845d0d7942ce859848e9fe30c8c7f850c99e922bea863d09503c12e46434889b17221c2426b90bd041a0d0406e816510960224829c20120a54316454833ca09308748249032a18716fc4d050c197a21f6c10781b905da2d9c3a8908aa17f26e445950bd8d761afc36a8460997f32fc72150bb997e0cf285cc5590ab63dba85bc3130e521e1285ac0ab0f1542ce66a88e8a1630f7c857c39d1f6542b62978554a1570b3438350a98d7e429e4cc8708a14b224c14a50a3968a1a3c59e50a18a8e1c4c3c1509f85160e0284ec39b1b05426e2e984ed0bad426646185d6a12f012c2495095906a21da849c197019203ea848c8bf1199423e1278268874f0c8c1d34c8586460cf41c1838101ba06e46424f1f8e6a1f421d3c3a71e3d423627d8b96a117225414a5089886214d424050878f2e262c5c18d9aa10b1cd435f4d5786460e9c6ab508385161c1a840c3ab0f720ae41c04fb186523ec283fc381070a0cc40b2507d86520fbc5c3c24f170d41ee2218496a0f3294c00b801b0032249283bc21b0e5a2fc283acc37199941ce4dc8c6ea0e326e47214f719ee22672837cfeb0fb541b667387dca0d7)) (q (ReplayFast.packedGroup 6 0xc8400a8013002225ec1d992330b5e16e44ef89db1ad3038c8b5833d114a22b466a885f1ad148ce0088013002a25ec1d9807700ea0ccc1ea8e1513c6043419092330bda2ff44c0855b1d1e0f5c1ec83e511fe280c1ca87fb1ec21fc25fec0e317fa3502919c3b31c2a278c0868321006a00c42c389df01c6370419e862b114a22b45c1885f06be04bc1f281d914061fec34252318f561e9c36b836ea45f0054009801107360ecc4bd87fd0f9d38562d1855913be38542f680e3024a0c841998015002600442b088fd0be225ec3fe87ab0f4e1f3c1b7839b0dae1b6c19e89ef13b622b42238c489c2b004400980151c2a25ec916c3b30642038c915c33d1152268c69652298e421f0270ac5a3024a0c8419987fd241e1eac3d380e306de1b5c36d89ef13b6111c3468577122224545dc88af0d52385419e4ce380ea01e4671911a9e33093c23a8f18a44f08645cb47678ece20ea912c3f706be06f43ee522389ee1eda910c0bb02c5434e1dc90d2a43f0fdc90ec10906bd376e3cc8ddb0b21231e40a88c6a4372fec2b986a51d6948660088015002626042d890f8a42f18bc45c886d1b79485661f8022a4271a3475052119a72242a907c015002600444c085af21f148362fc87b685d30ba441d520b883e1322717ce2f1b79482608a858ea40f1c343e052058d961b4434b8bcaa25b038c8965203903a0d4a900cc21131547fe1cd8f32a3fb2f147b651fb8e9e1a546ff51f987ae18ac3fa51f78eae008a8fac5ed0ae147ce3ae86370fc147c620b8189082135f68198d7ca3df1fe43f651ed89e213cc2b751eba3d2104c0c581870ae147a60c8818d0ae1427684e8410a3cf27bc80986bea3cb1d5c3f051e3861e3c843c24e558c6e39528f0c30b0a821e328efc6450fe147761d187b8a32f00d40199196a3b7087c1d7833aa3b309541ae51d785862e628eac3f523a73c843ed51d187ca0d728e7cc3719e11a864dc87b717f63ad4350856ea39b092c5b351cb8f2a2582629c79718a6262a748c031005e05440a681d902063a428e4c6910d2620228e3c88d2371308e10e8c22a38b0c5c127912f0d99470e4bc87849847111c611833ea38316ac8dfc36d0f5546f618b8264a3770c5c8dcc24f04c946de3ab8edea36b168c4f551b38d0e1e7c3414a1f943e0cf28d8c317137546be435886d1acd37060718dc11b7946b610e83172282233c20851ab82a205340e281eaa3531cd485e51a7849e241a8d2c2f31731468e3908022a3430d5c011519fa086087c10b919d81ca466e22484411715466618b8906a32f1c3439091958d7e27ba8c9c6951c6946461af88b910da38f28c7c1ef03d219bc0e387f09b57087c6d5518d8e721cdc040518b849e1a5c1b08113101d46261b5918781ee0d3a8c2c39b06a5460e2c88e710d9d102e127810d08ea012c6b3891d1242223443088bb04d204cc2058362a30310cc2978484a2ff11dc23c8b6aa2fb0f241e5808097eb1f343e583c907962fd2679c7cd0f961aec0d38cf2a2f725343675179921624545c1886106be10240975175878a0f1c8ba517787b23adc1af51759d8e020428787caa2e716448b8ceb5123145be1cc839322cf0b5c8b3516d93461ee28b5c0e317fa15ca8b4c42b0909459e0cc83d49887310c3ef516586be2eb65d688b2a2c70f645735161872a0b341cc515f93462dc28aec321076620328adc3a31f3545663c1915798521e5a8aac2e903f60a4a8a9c395072e0bfc794515184721aea745c3e506423a2c5b7514f9b8e45366508974a2971a3c6218e5aa2930edc0ef8418a28f0d7c892914587c620ea8a1c7b90f6e0edc1da84f321d5450674a88a9227f1aac89ec78f067544ee68c8e271b8d363630987cb0f9e0b6c6c680810a1644e6340868b039207a26c6c19f0346363289bc2390e721cdc1a683510346020289aca6b0032005c4b64b89842e2e22899c3b91e7f1cb43dc4d938d260c9475a43578e421a343ab8d930fb60d5c365894d1be626e44bb87b9080e1e121abc7571b261f6c3468f3f12ee37cc6598357109544c601f91369e7f1d5c6c987d90a4a3cfc01f87db226206fc3468721216a1e0c41d890122661aa45dc89a50f6e13cc2a451338a4a13c42a44d938eae1a3439089b1135e26cc74a8df3137225e45f886a9198632cc6c987b70f7242d416081f309ee064441b888316de088279fc7570d1a1c8489987d9136226cc74a89791e7e1aa2899c4750eae44d43ab872122721e148998cc3127e2ee461b89a50fb6101c3dc5139807e1d5c346872112ee25d44b98e95137230dc5f886a919861edc3dc87db058211140c89131226f2e5c8945135a16a29844bb8e951d06156452e5133807e1d5c34687210f061e142a384890d5224fc5dc8c37134a1f6c3db87b9226244a40c882bd172d44c63ab872105de0b94659912f92961e12896c3a90be2409a895c1cb023944a62929127837e2d9a892c35f05de0d82891c46d0b21035606a83270679448636c805309712e5634a8b94a23f006400d8042a23b18cc666511b806200d42c351198c5e34da88bc6371999445634689eea0a302b40539050a22318cc3ec51038c5e2c4a5c8c97f1899045e08b800715660f7c5c8501ba1160e025c8d01b22062ad4649856d139a29341d48323136226bc45489b9117e390c3dc90d507020e0c2f885f90bf6) (q (ReplayFast.packedGroup 6 0x27cc4e582130b1216f491d836d120e34e419080790066401c47e862f049e0d7445988b51d6a26c434687e313de404c85e500784260f9400a8013002227cc4e585890b7a48ec1b6890706422ed43fe86070f961c3491780150026004445988b7194e25e419d821d2026371c01140a3802a004c00889f31396084c2c485bd24760db4483832107c20c34125835d116a233c0518a031afa25ec80388fd0c0e48bc20850078022004c00a83e113e6272c2c4923b06da241c190824b06ba22d44d8862f1c2b1db43f14d7d87661042051c3e106420054009801113e6272c10985890b7a48ec1b6890704960d7445a88cf061a0b7c018802f0ff6028c0a48123147607443f840a38ff601dc03a8015002600440ec81e5081e028c1cd83b3073a193c4bd88ff0fda36bc3b8817b055a0e5a109c321002a004c00889610f36262c5c18d5f042619f61f0867584ae0d72109c3211a72277c00a8013002225844f989cb1afa16ec3cd898d194e33f44c58cd5132623bc4ed8333138a26f4018802f0426209c5b384710b1a164428d81030226123c24a8443087201341308371028e19f433b867506760e6c1d987cf12f519d64e289bd004a11b610c904c84270c8469c89df002a004c008896113e6272c6be85bb0cea280c3cd898d194e33f44c58cd5132623bc4ed89c5137a00942368825105220ec238858d0b22146c089848f088610e4419880b075e084c19d4cfd8762401a236c79b131a2fec4e2801500260094008846d07360ecc1d7897b172e1fe467e446d8f3626344c98ca711de0cf419d80dd138a26f4012846d1016083c109804d1c2911b64e28025087211b42b7848f092613cc913804c992b1e6464a84128ceb27cc4e58d7d0b76276c69c89df002a004c0088961064227144de83e50f3226344c5899717f62e0c66a882106be47ac08a867523ae41ec209841103c23c4484a507b8f32262c66a91d70022004c00a898d1372329c61b8b8317f60f944cb882123d60c841af811520f625ec4e289bd004a0e6c1d791d316ce2e5c67ec44319fa15ba8ebc63708e216328e9c799131630dc5c1909d87ca0c848e946758022004c00a8d3913be25843cc898d1372329c4c58c3717062fec1f28997104247ac190835f022a41ec33a897aa0f70f9419089c5137a00941d987db16de34b419d8bd11e4217e48eb467586660c841f28d3913be0054009801112c21e644c58b8306be040c01889f3139600bc6be867d028e0dc41308675022a265c4108c37132623bc4bc898d17f616ec4ed802323e641ec187909d23c541ee8f589c5137a00945b3883b104a21c402681e108260ebc70acb9723da41ea6becd3913be0054009801112c216244f989cb064227144de8031005e00942b58e1514060f943cc898d1316265c6508bfb186e2e0c410835f23d6040c089811502920764209841707360ecc1d78f1112f6181c3e880230e1a47cc5b38b9723da45646be90129c2b0ccc03b8075002a004c00886451c2a0f5c1ec87f10fea23fc3fc83d5072a0e4c0ba92189c2b27cc4e5833300ee01d4018802f002a004c008923d0ff21e644bd83d51316265c1d98b831042104c70a81d9029148f64f989cb064200c40178015002600443cc898b132e2e0c410835f020605240ec841307360ecc6d7897a9aa30f646a852198602028c3b882ac9c2b1624190801500260044081812303960d7c0e883d9072a23fa69cc9f31396005400980110ada16c490c897b13e6272c2c4923b223617b41d98321006a005400980110066351c4fd8e1506760db4483821d13de432c35f86bd13b61c343d080230f7e0c5c4ce91b71dbe34e46dd8a02a47700c40178011243705340a89115838a048a70ac035006622944548c2113461efc38686bf222927ce4f589f30bda004400a8013064238544b0921b12f643e44c0855913c604341d989c5137a00943cc898d1316329c5c18cd501aa0cec1af912506c207cc88d85911b7a16b489489db2246202a91bc441101d486e0088015002638544b089eb13e617b4190923707361f3c3e887f914060f943cb898d1316329c61b8b8306be04344c1855913be038c90d833ea4731f745e8863aa437486c80987daa46f0c844e289bd002a004c012801120c6260488d85590b5a278c3cc89db021a26344c58ca71706335406a833b06be44941b08591224636f40f99235901644a24f9c0110026005470a896113e634c44ef50f98766418a4f9c015002600444f98e2f8ab623f24f9c9eb002a004c0088e1512c204941998e2f07ca280c4f9862b21f127ce71783e51406004400a801307b223fc1eb89eb1c2a2584092833313e643e687c8d4712f527ce2e489eb00220c8403a864f0c9619447b080a313c60e641538dbd13e621b4919c69510d538be4f58321246648dc50192350c96278c0868e2ea46f005400980111c2a37ac4b05233802a004c008862b246a280c3179232a46b27ac00a80130022049419990f912f63a3c08692338ab2260a87cc56d00ee01d430990f90ff21f3c3f683cd231e1fc434383f907f6483e29980a29c2b38544f551799ec2028c18083989c2b0c8400a8013002238544f1810d24661ff490780e322f237045fe833d1ad218ac2f688ad1252217c2dc812f03b21a128bcce1513c648cc90780e3021a0c84917917923e948ce70a89e3021a) (ReplayFast.packedGroup 6 0x7f40f9833a80670b8c2084011802227da018cde70b2100961968eb4802b1a343544013824a0782008c015002600444fd8961004a25ec03a89d3006200cc1a9919723fd00be05c8b8a804b00bc00a8013002227ec4b0879d131a2fec4f5807513a6338c4eb83291406262c5c1835f006200cc1a883530736265c4108411062e273c1b38923021a260c2ce89df0826049c2d089db020a077c18a8f6d04aa0054009801113f625844e289bd004a375c2b984f71a9310e45c54a0380ea274c0188033230a280a5e3c70d1e65280e4fb8015002600444fd896100ea274c1ec88ff19c625ec8cb8f3293f700540088013005e27ec8da898293f70054008801300ea274c018803306a20dac4918369120e00bc4f585b90816276a01ac1d91a9100be0088013002a01d44e9802f065223fc671897b006200cc1a883530736008c01a91970f7100d601a8a0307ca01d44e989a31352325c4108797082227ec18b8369139d278e4d8810d116a0d8a01ac02f0022004c00a807513a60ca447f8ce312f6278c2f6911b13be2f1c748839b0022004c00a807513a60ca447f8ce312f61ee43868035006639048ca4e9180ea274c018803306a539060088013002a01d44e9832911fe338c4bd87b90e4227da671c031006627ce1e1835293c701d44e98031002a004c00880330f663a444c08ce30ab20d441a989e307361eec4d188b5192e1e5c4fd8e4106d627cc4918ee7821a0d8a748c07513a600c40199203178f27ac03a89d30062005400980110066268c4d4890f116a325c410879713f61fec720835319de27cc1cd892306c6104c0868127178d3a26220856e805f27ac01783e51406004400a80131d121fe44bd8023232e005400980111c8225843cb898d137201d44e9803100663b9c1a94e89805e0f948228a029c830f9450187fb208900be03a89d3006200540098011006600bc45a88bb119e265c3cb89fb06a20d4c1b4839b120e104418b89f69a7313ec2b7402f802a004c008802f119e325c8e589f306b923f62f887ba805f0d7401789f313f500be1af835d020601d44e989c5137a00c4017801500260094008803306a60e6c209841103b205243ce8923131a04340938bfb117e230c4c1855913be2f1c4bd83c313ae15842b8857311fa3ad41c1838103fe10842e685cf0566437a5e3c011002a004c4c18b850ac223f25c2c5f10ae127ce03a89d300620054009801100660d441b491a693970ebc7e349c787f20e4a335c3af06760a5e15d84108407080c1d7829681473e6c011407580ea27aa03cc881044501de29286ca80eb01dc03a833300f20f543358a030022005400980a31306192c4f989cb170a271c03b8015002600441eb83d911fe0e4c90c87f4970b1694018802f03ca046c0a449c786420044009801500f225ec1d989f31396028c4c185a51d2219ac501864b138e040c09c835f1d1e22ec2f689970d0a1fec8e549c787661694018802f002a004c00881490ab215840ec89df11fa104c2f888239c822332335c0110026005403c897b076627cc4e580a31306169419089c5137a00c401783e50cd60d7c081814903b2104c46788cb115230dc19e87db17a2489405c88548cd70ecc4e289bd004a22cc45a89b9194e233c4d88b6f1a5a0cec6be84130fba1f6c5e882c309f6062c17381b3173101e64f989cb0022005400980a3130616941908031005e01e450183e5138e18ac335867319c2208c0a4466b80f2280c00880150026028c4c189c70c560f944f989cb0b4a0c84018802f19c226c44db88b510420d7c081814903b219ac4f7cc8b0825271e190807914060f944e3810306be22d44d888b31d6a1f6c34680350066479a4e3c079140627cc4e58011002a004c05189830b4a00c4017814d0b3611ac1f289f3139600540098011138e241c1278ecb0eae27da4e3c015002600441b68961187e27da373c8b51d11084e183840480f327cc4e58011002a004c05189830b4a1564190864b0ff21fb43f89045060e01e44b082130dce04e408d920f0d111b9e2d289c7006200bc0a4859b03ca2f7a109c9f31396004400a80130146260c2d28321006200bc0a68103170901e600a801300f200440198bef06da27bc48340a393e6272c1908015002601e400880330b1234e410985bd24760db448380a314061fec373904520f627be5e3868d0d2a27bc8d48938a0f7005400885890146280c69c86450ad5411603a8015002600441eb83d90fe21fbc47f864f0ca219148bc5007854e0fe41cc4bc78ff61fb43a68bc68dcf084c0518a030ff60ccc03b8075002a004c008897b07aa1b9c03a8015002600441eb83d911fe1fc41ca86451ec11b9e1d982130146280c3fd8015002600444f989cb0b1216f491d836d120e34e41908031005e1b9c20981d90292040c51d8e8f11ab17b434246e78766005403c8033119e233445489b906762dbc10e870d217a27ba051c0a3002a004c00889f31396084c2c485bd24760db44838d3913be0c841f2900712f641b43ed8bd11da21b9c83d835c8dcf27144de8b6711aa0ecc01288b3116a26e46538eb5119e2dbc3dd833b0dce41146be877f058617e4397507b802a004c00889f31396162491d836d234d41b61d983e5064226c44db904d915222d4410833b06ba098c6be50138be218bc8368d2ca00f0f9400a80130022))))) (q (q (q (ReplayFast.packedGroup 6 0x2c49768def0d0d01c697680710f9d376618b841880e34bc4880809101260254976918d14ce38ec53d870d016a02c4343862b21ea281c05289c31bb229bc39a8a7714e61a543a78e351c6e296c2d685bb14be292c0388a530f360f0c4c689931316295c4ac8eb512f2335437a8331065e1e148e982e122fd376671d8a7b22024bb405a80b10d0e18ac87a8dd90b5a34ec52d4dd98d1a440497692f10e1a02d405886870c5643d452f8dd90b764b026ecce3b14f6440497680b501621a1c3158a4b1bb21e6a71dd2f10e1a02d405892ed0d0e18ac87a85a30b72298c52d8fb71c7634dc48e8bc31ce64b0c5374e7388ea1cd47398a769c771a3453787351c753ede87a85af14be168c53185bd149616e452d92f10e1a02d405892ed0d0e18ac7db8a6f088e00546e4cdc9127d3ede5418a5b14c61cd453b8fb714e54bc697687ca9ccb399453b52ef8d2a1bd2975c0b501624bac34152ed8c0e1892975c6412562298a6c1c3c31b054ba63a78a76a5cf07cc11052e5857e1042971c7f90f9d4b86386877f0fa20e6c20852df83ba104a96ec177072d4b6e38b86aaa5b3024c04880950be229ac3228a66a5af17c46a24d278e42349a96ac7111d314b4e4dc92d18be21eda967c62b1c6d4b364e98412a5971ff43fd8a7f06ae2a0a964cdf31b454b1e4ba89b91a894b1653b835714dd4b0e2d785b92202297c960ca5b08ea111c2c686a9257f328448c52bd8b4643d295dc32920814406531864b22014ae675a88b3176d4ade7c58e40a56b05440a780c702454ace05a80b10c561a0c53552b1a5621e544c58c37190229da958c79513162fdc61b8a6b0122024c04a862f14ce02c431580b50d06180c52f860714fe17b431b8639140e02944e1879518a2263421b8bfb137234142b887b70f76063427c82c5172e2d9c3b686d105de1f6a957c4bb22d212f2956c3c307254aae38786f2a5532b9c7468adea54f007c07e509187b20ca44dd909107014a961548708a53b0d441a681a325394a8e1a692a1877e0f04040529f86a20d3435d86bd0346143c94ec2db01014a6e1538393060e1c1a94cc2e521f94a5e3db87bb0e4e0eb4417529586d20dac02a52938b86015425b5291862e2712947c511034e0202946c19502f54a2e46185d10ba61f7429181b70176060c1798835107e2d9c434880f2066058c1978eb4a5130f143e64f918bae17440db81851f214a1e5ba83cb0f9d36263958d88a50b1f6c5e889f705ce2d9a941ceb915c94a06016802b0d5d49fe012832b101d49f603689650e5d49ee351913ca4f303c407c817aa4ef292c00c801b002e248a909c321242549d6190835ca30312f48c084b881ff032c07f5273957a2b2c56084751c6a49c63a78ac8a4df2a845658f9b157549b66cd8ad6a4d712a4686518d8ff204825fac41d0b1900460088bf4a2eb00448ba517d802245f288fc011223d000e0088002a26f00448c64f2d80223cb281bc011226d33ce0088cf29b1b00446c65005802240da7e2c01120093e5e0088fc49ecf00447b340998022026204bc011012d010e00880428137004404d404580220112023c011008d3b1e0088ec69d8b00447624ed780223b5a75fc0111d7d2e8e0088ba297bb00445ee4ba780222e9a040c01101012e7e0088b9e96eb00445ba4ba180222e82645c799131628be1908f96824302d40588dc280e315b4039807100de28bc04a80910126299c090862b0b12171c5258b7f0b1a163c08380e3090e1e6c698898d0bde17cc5fd8ca70ae610746458a07014a270c19e8343064a490c7cc519fa33e15c2934cb7d1e91499e2878462a4cb30ac6b64fb58e9e3ed2931c97f1319498631787d8a4bf1a3c5b0525d931a328400a525b8b6a052292cc50109c10b4e169831aa4af06640bc51cb9362325c8e5525598962dca929c2cb055549461eb8c929cdf18bc737524f833605ea62bc32118ad449e28d9126a4971d4461e5249802223e439e924924964942924d24912c21e740088735123e23e45ba83cb0e761cf40238041013626345fd924f0bda187476281a51302119c2aa834f06a608fc13c856f096e111c494524f802223e49278b74a4a349244b0893d131e004447c8b7524a2493e1e5924f0f9d494601187571279493e3fc896ca49b0d3c1a98369047d4926008873d11f22dd41e592490f9e492e762896ca4931ff44b647e18c720fa43f052478ff21f2a922c3b30f81490e2248441171148d61779234a4831644292858ea4772fc44c3923aa047093481186cca47f042c2c781b3025d00d62c78035025d48f610d923b84222e2a917c62f1901489e10b8325067d4866086812e9847038c6114cbf997e2fe2907c1cb02f531063178dbe9847111c6208c22a40716e43d351e7875e087c1a151d7825a105a8e9c10b23a507060af83dd0381474e318858ea36b11d42239096a35325e46e35095809642520c9c1df01c2064a8d3c6350fb9308e10e8c230f1e2fca8cbc43b0d221ab28cac3d70fe945e6317858ea23731842a5509588de124a83dcdf3196541162d787fb0f553f1e34686cc9d230fa45cc4e418c5e1f72671c5b90971280e34b8699101d27ee3b886550fe927de0d881b30fb927ae21c857293bf1d3c4edc31707663b7a4ebc4110f72274e4dc88cc939f0c9c75a49c5a2ae1e124dec5ed0f6d00ce177803280eb) (ReplayFast.packedGroup 6 0x1a0c315852300e229fc0498091012a19042028a670be223f463785d30736295c0a983949ac3148c54181210126024404a86390c6a298c73d8a670b4a4baa418c30f1061341639483150f09148e291807114fe04846ea87fb14f629dc0588d050bda02d496c86830b76296c3ca898b19aa264c5e188ef131a2fec2f887d5140e270c23a8d370b2206f46b086cb20ae1a6434b8573091e02e428d800f25ed415e23a879513262f0c4c58cd50b2217e42fd8a07014a270c21c81131de6202497a882e9ac3281c052903f0eb64be2682cd610a461fec53d8795131a26e46824ddd81ce07840d990569bab298c2d28d749ac3148c3fd8c5114f5341629187fb14f6048421b8d611aea34143ca4d75816a02c45318e7b0c961a0a682c98b19aa26345fd80b1015e34142b8859101a6040c0a44d618a461fec53d8a77024201c453f80a5138616942dd879514c6296c4c68993131611d4221843917f62f0c66a858d0b2215c40de80b91ac2303c5b686ce9ac31e544c68bfb140e02944e186990f764bd440491e9105d148e090807114fe02c405790f5220216f42dd8a7b14b6148c6288795086e111c4c6898b14de2fec4dc8cd50ae2034c23a85910206051c7118a538d721afc13c86e28a4701c453f80b5016217b496c8686824335d46a18d611506294c87a8523149601c453f80b50162024c0488095121a16e4343812114b618ac96c8a671f062fec4dc85710ade23f43db8437088e0e6c3868a6f0d721e946ea4d7594a602d40588ddd0c561a1c486807114fe294c4c689b91bba18ac05a80b10d0e17b42918bfb149615bc4c58cd5021a164420e857101c243d42c4856d014a270c2e384870f761edc27c82c500da35d446e832b205f1a842264ddd931633546ee85229ac329dc0388a7f0a46294c52580b5016202944e18d6114f61e544c6898b137230dc66a92f125ea320431586870bda1edc3dd8727076e2e5c9594d618a46294c87a80b5016224342dc868714b618ac72c4a538a46292c0388a7f0ada024c048806f012a35842fd85f10bf2299c97d8a7b0ff62a0c53b84052602294c817839b0746295c1ca839302ee03f41a982070ace23e2817c3e5021a281c05289c3205e26e43dc870d0e421ca45378b97257a454452783170822233c46588b519ba31ec1b192f123994af695e86d514b540be1f2902ea603038c1d98321175a38ea97dc07114fe35842fc85f10bf6148c5258a07014a270c3cc898d13162e0c66a810d0b22490497d83b5105e20cc8a3878f08ee49fa97fc5490f194bf63af83f50fb54bee3cc898b19aa04349208dbd00e229fc7998799132e20844c58c37014a270c97d82bf00da2e5c49d92fd0c7a07741f18c94a5fb281c05283e5250a104a97dca07014a10441f083e507c64be640b92f7927618f297ac3b50e523cca979c0e306854bc608586390b1d4bb639487b9057a1e1281fc529207d31ee66a8c3718f54b2e11983529ac3358453b52b3940e029488b8b67234b0f9c3b687da9ac346946b08a830ff6350a6b0d1a51ac2296c959879514f61b549658a6ea567148c05a80af0f2a29ec48685b9256612f425d843708d62eba6b0d1a50122024c04a8d6114ce148c525807114fe15b424387951d3629ec53792bd25da1edc4d1890f111615bc6a0843714a61af411c820d149e334e0258cd2a5db01cc38686b925a7159c23052bd921a1e7c9598e58a34b148c525807114fe02944e1898d1326262c5fd89b9111a33542b8856f1a821eec3db80e1086e13e452982c50e1a1c840368a6f11ba1afc1068239149e0c5c7af826b089a04a420e85909ac3148c525807114fe02944e18d6115061fec53b8a7b16ca1e6c537898d1316375c5fd89b91186335406b80e10ade23f43db8c6f23a613e4162870d00da20548d288dd10d211340b1841f0ba9358603885230162172431280b50b12025404887d50cc61a0c31787ff0a4616e452d8e5914ed148e525807114fe02d40588093012202545318e7b0a4629ec2d192bd0d061fec3158641150629dc5338d6114de17c496986d50dae296c52787570fb226c44d9890f1be625e45c2856f049242dc22184391ae94b4e670928b936226bc48789b90ade1edc67dc43719f546366968cbd1709358695e92cb14ed148e2918a6f14c601c453f8a07014a024c04889c3012a3584315864b0c822a0c53385f10f32375c4c6898b17f630dc2b787d908824a2a6b0ce7b14c601c453f80b50162024c04880950d06168452d84470f3a26345fd92ed14ce17c42b74523949639ec531807114fe281c05a80b1014a024c04889c3012a35842d086830c56192c3208a8314ce17c43cc8dd7131a262c0708bfb1372230c61b856f11fa1edc2e985d10fb21f7427585229ac3296c5258091012602546b08a6325a64632976c56114c54b4e0388a7f234b17c43cc8dd7131a264c4c580e317f626e44468a530ade23f43db8437088610e416286bf1aea083411c8a4f0096099c0ff81fd1841148e16281b70a4646926b0cd6107361c340388f3314fd4b0e62788fc9ac315b4386879300e229fc049809100de025479987990766263452989b90f6e17c4533856901fa3582960d2d3131946362b08a669f6f0ed42084e7384720d4a732c51b0a521e0a71dc3e5176d01c603887fd14f61fe473240719c7629ec0388a83016a)) (q (ReplayFast.packedGroup 6 0x14c95a536f958e0d5c567536d874623f29b5cc4f23b94b9e12792e6a6d304546ed5367876a0c542085365932e20844c689b9076e02443e05363905e20cc41d8881130a478a9b0c88104494d7e8aa935d912620ba852c9971042262c5c1898d117e26e41d1832918de477486a8f6d07060e0427d81850e2220bc01981fb214948862ea85d103724882900c32924014d6e1b68f38a6b326bc5b9535787de0ca41b253558aa61a029a9c7b726a3339c670534f86ae2b2a9a6c0c302c54d2e5b98ce723b94d2675a89af0fc54d1e05b8808a68b18e43ee81bb0b293a8e3b08ea2a6873dc48ee53419372477299fc76101254cf6223933b88ea3a8a99cc32915754cde62f87b6a66b2b8456e8c1715454cce55d83a324dd4cc60e883fca65f2b843908adca65b1c846968ac6a65734b4565532995962afc7418abca64f01bc00b911ea64b1a346935271a4e22b2a991cb010be22c7a990c52d09fe155298fd0411c35484e0f581ed033a014c0a6420386421a34909879110923ad498f847908ee22bc5e1891907b20f841f1858f107e023c0898bcb101e226c7e382170e9e080c19d531f9d421e4423c84771176392298ec28b0e154c6e32c93198ee21fb298bc3070ef14c562dc86db096500d6190810d01c62edc45988b917f6217c43685710bda00d25d6cbad176d4c4e03780190036005c4bd5311897212ec2838466a61f0be4143530d8ff61fb2955c43709713f161828dc180de3f12003c261000d36ae1908dc08eef1c6c6d5477580de065c04046238eea02843bb461f8c3e01f4311527f8f1e49fa91ec02b2479490e0159242a2ff00fc8bf41178666045a7e8c03d1fa144b6191912ca2531a3c9554da18d2a3682893c0ad224d414e01f912885730ae48295253840e494a895c0cd225532be0378cae9f8b00647e2530b847a1afa984c47710154c1e6658e18a60b083421b86c0a6071e741cd898d25f7329c74f52f78d2e2e2a975c32912fd4ba61f78f6ca5b300741198ebea58b0ecc70c52bd885e156423052b38fa24ac61cd8c56a4bb10d427051cd8f1e474207dc01d01f531ae0258c6b1c0145761d48a1ea2030e8c8d84e858f3226346538e84a1eb03dc80cc36706a13dce1d487b89e7f0f9493a4e7b85820af41324e6b93722dba72bc5bf0dc13916103823e9c730f0c3e84d4b9a961f42463c8c70779300660084b49be30aa43834d9597f615ba6bac01d020135861228eba9a870f646ca4c178e424572172c41308320b9418c4c078db612f25dfc43309092a0e190836094ff230c2e84a7b876a1ee253bc69303e61aaa539c68f0e1e36c2537c76d0fb60bbc7e34a6b87563cfa531c20d1b6125063ca89411319297e92e879488c7161c2ae846294b70c845db4a579c3e1f6a525c44918a1270e24681348cc70af418c462587d21f72228c827009d02d6121820a81631c5c3478d770d560e6c106834c815f1c94417409387ca024a052c751180e371a049c7db13621a34964407393462dba037c06f14d501c63af878a80df01c453f809314be350c0378a5b00e629ec3fd8c17258a2a0a039c09314be01bc52d85ad0c4a02c405a86831be202c431280b50126297c0378a5b0b5a1a0c3158d6100e611ac73340958e1a2efa039cd4314ee02c431280b50126297c0378a5b0b5a1a0c32287e500e202bc04a8073096a114421b845d09c229bc509926514e502460c5841280df024453d807114fe01bc52b80a519223da2052c06f14ae0ca41ec809114f601c453f83a3014a270c3318a631e661e6415f898d131626e445f8b8318de0e0c5db84fb030a205443b8c95035a0782331c06f14ae024453d86250126297c05a80b10b1216746ba868314962a0a048c09314be39ac6a187fb0162189405a809314be16bc3418095012216242ad8662949718ac7b948f98b961bca037c09314be01bc2d88a4b1a8638e454187fb14f639146b0406f9c722a0c6b08d430ff629ec312809314be02d4058868300de1f9447c8a729c7302c431280b50126297c73d8a7b0b5e1a0c3158e392032395c5315057923626c280cc0930ab2297a6e7c3b31b9d39ee71c898e80df02c431280b50d0601c453f8d430126297c048806f25622a0c3f4864514ee1c443ca898d13721ee41cd855f1cf538e671c92e914e539ee0bd83949c73024c52f874d11f135860498a5f14c616746ba48f9812a01cc2ad855f0aba13845f388f89a87024c52f90f50b3a298c05a80b10c4a1a1c2d78a7b0b5a296c3158d3a8c4b024c52f86030c4904863ee81bb0b1d031e71c8918812701c453f81211ac216ec52d8093131a26e45038bfb1baa031a503c3b70a4717ec3dd40c7812604846b085a514c6148c54180c7140e39ea049c0931a85281e50380a5131630dc63d91a5107539ee090809314f6031c0388a7f024a02944e18871105e07841da87991e66265c15f8821083137562fc84430add35862918a83012629ec05a80b1256239ec341862b19c2024c6258a7a949f034c6eb490d886e15d2049c52315060f9404940c78a462a0c1f4809314f6358463f4093816204842de80af00e229fc2b685231506243405a86830c56024c1b5814f02061f744d889af19ba406446189b91ba9024e0498091012a41e4063836d149e41b467040c7816202bc0378151029e031c0804dd58162243405a81210b7a) (ReplayFast.packedGroup 6 0x4c0c1cd8f6306a615fc3e887cf059e2dd43fc82af014202747ad82ff0cba1fd2981c5590abe15744c1820b05160f641948380845f15647b08ad7041a08bc5608d4b97fe353a117c5590abe15744c1822b155208bc7638f5d16262c5c7b08ad70f2e08344c68997194220846a5839b23613f4e11783c906a53d762ac8f6115ae157c2ae89831eba08cc560820d04623b1c7e993030fa13f4e1198fd315813d762ac8f6115ae4ed456083231eba4f3439a8b9116294f363e8857d0d7d3d762ac8f6115ae4ed45608f5d1fa71cd47e98b149ebb15647b08ad7276a2b047ae81a707360c8c2af855d13064f34105828b27a22c749238b10a7a30f7c3cb901d07013d762ac93b515823d8456b855f0aba260c7ae82cd04164f36122879d13162e0c1ec9274a78b1e5c4c58b8324e94ed69da83c907963d729dac3531ec615fc00187d0a4a30e5c0e6817a9ec703e41a94f618ab23d8c5898799132e20844c58b83132622344c68ca71372157c2ae89830ab62c5c92893c516364f349da870d0f721edc588839b0bda4f4c9ea807d0e6e142c9e882a327ae0e540bd8f6127b7027c9ecc7790fe94f5e2ac855f0aba260c2ad93d105460fec00c864f16de2b041a980f70af607a434153d581021d24154820b07260e5c12283d7032e0d4c93a8ac0a7a701ec14e93d187260e5c1fd817aa76b156c2af85590aba260c3cc898d1372329c4c9888d132e20847b18b13162e49449e28b1b279a1afc22f858127a22c543888f1b16de0e6c9da53d185521c1c952877109c14f3e190897ea79b2c3c53089e1041a08b41198aa91582434c5b78317076634b4393826b082210641a185f7102a06c4096887703c14f1692885591ec62c4c2ac93c516214f2e35f845f0afa4f263e893c7878e0f1404053c58ff2184c9e1c7cf0f960f1c00152518ab22c5c3cc898b186e2c749288b15277b1d4467853b989862e627aec08100063d72928c559163a156c58b8799131630dc2af855d24a2260c154839307324f1476b4f638f32262c61b899312f226344ac83750ab2157c2ae898303e2156c5878a61144a1a7c7b193b9163a2c5c9de93c3162a4f043a687db07ae0e649e2c19902f6326604f8c98a7871a3c3878dbf0ea21bd431a86330f0a0b845b3889517d54f065f3870717420b6c282874aa77b156458b8b1d24a20e4a9dcc55927722c6c7b1879913262f0c2af855d1306156c58b93bd0e1a1c3c58a8707254a1d343b88d0f1f8e1f9c1228393255a082c1cd8ac1277f083462b53bd8ab23d8c9dc8b1b0ab6157c9df839307320f1c7b093bd0fe14efe2ac8b171ec64ee458d8799132e20844c58b83132625e44c68ca71942157c2ae898314c228944f083d707f60fe400c8515277e0e6c1e383c3078a104c208808115820c5c18a84e706420cf41af8187035e4d8a9dfc5590abe156c92793bea7733d8c3cc898d137232843c985590abe15744c1855b162e1c843dc87b7073617b45888397072607340bd819716e22b041a9834f041a08ac1b986af0b6210dc2c34f638f3215642af855d13060a2c15493b916362c5438b868f131a25647b153b98ab2157c2ae898305522c543478799131630841908ac10ab2157c2ae8983053a3b1c9dc8b1d07864efe3e793bd8ff22c42708c34d1c220d4a9ddc74f162d4ee62ac855f0aba260c1548b150f3226344ac87610ab2157c2ae898305522c541458be5162d4ede3478d770e2e374a9dac35315814ece23a862f15d94b9616292e4852f0b0414b53b18656091c8e8528f98722dca037c06f251d4a560379294a53b01bc94e52a380de4a8a949c06f25254a1e0379286a53f01bc94f401180de00428bac06f22e945f6037917ca23f01bc88f400380de000a89bc06f226d3cb60378f2ca06f01bc81b4cf380de33ca6c6c06f1b19401603790049f2f01bc7cb4f6780de3d9a00cc06f0031005e0378016803701bc00d4ec780de3b1a762c06f1d893b5e0378ed6974701bc5d14bdd80de2f7202ac06f00a9015e037805697bf01bc5ef408180de02025cfc06f173d2dd60378b74974301bc5d0524f872e0e4c0e6924ea75f087c5f882c506754eb62ae855f06a208ac02153ab833e461a9d4c32316c14b6e34792da84830b5c12053a7833205ea9d2c06f22fa1f349d1c2d906a54166037801b20b13aae03786550cae3aaa9d0c06f0472454435e850f25394e7e1f28b4ea73b2fdc5c18d8127371e3c1b053998d0a1a242848552893f192c79387ed060e0ff499881c70b36127c344539780de192c79387ed07f62f7c2cd856502394e566258e40a54301bc950539393a64772427c84f10e54e463cc90a587b242929c7c06f16ea1c1a9c6c06f078e0f141c680811746135c2f5505b80de006c82d4dc38be22aac6e18aaca71708e41a853898ab2159407e538787f20e4c18087f49e5f07547974ea79d4e309a4a4c24f0d1a0874356893f12922e0c44888af06ba0994203833aa16742cc2c8461180de184430a8080a70b37d47e3538380de005c00d924885571c24382830105554e060378019002e006c47f537f87b239229bec2ff05552106037860d0c1e45f4796459380de4a1c3e5443188ea3d24738859282b314d421884e081b72e5c40580db02b221029bdc19d03d14de63888ac8a6ef111c247537582e20e5a9b9c2a10e0d4dbe9b78acaa6e3))) (q (q (ReplayFast.packedGroup 6 0x51226e1c20d04563eb46e18ae5167e2d345a3949d8e1e52726e1cfad14662cc46e1949d15b5370e59c8b030e9e370aa4ec3291775526e010846508c21ad42809497a92e52660ea81cd0bd5525e00c8caf05fe082aa47d48f1f3a52565738add06ae2b82a49c19702f152467ce8adaa91f3e74572548d986e3f7a6c8cb1d1b222bea643c323190d522e5608ac91e922af21c5c38b2913028404f83fca90f2ad45a28b51062e1d3c3888edea90b05340a7819d0201520e34a86cca9032d445a68b47156e51fe3a7947d8d2a22c2a3dc24f155951e65838acb1aaa2a62a3bc6a9165951d632a85eaa8e72ce45898af128e311d46d04ccf968a2cf45a88fdf199e3d42a37cfad28de3eac6169054a8df1f6c4d88e95192e1ab49f153d786d24f5aa36c36906993a8e5198b4f16862cec58b94651d4551ae59f8ab7159e25261908948a8d32ae45a08c1715a1518ea318b1ca3272c5c5a78b4328ca1d848c95467969e206c5a1546588ea2bd2a31cafb169e3ed45a44fad8d1a3eb2a30c25d0415517e6408b36a8bb2cc45998795131630dc59b8a370fb5515695286230a7d0e2e1c5944d8142027c202544b90061f2aa1fc34d06a60d9c07e51a98d1e30b28a6cb13162e35b458a438b8142008432a944b0716453436a86b50dae09742ad820b08c20e4428085eaa29b156c010865528960e2c050809f086e119c1e8846500fa141c95285eb289a12a436d83910fce50fc12e81eb0416083459a8a330e9a2cc45808dc39b8615bc96a891123522ac26e1cdc3165a371c8a68c26a8974f1426793c8a78b17ac1c687d08717156ca2586b50caa028404f838b278a1b6412e820b072217ac29b87eca78b1ad4010801d07ae1184371807d0a02141c95285eb0ac20e441c68123041609141388273069a04049e2868703b2513ca2a8b4d16a22c6c57c9269168d5156a2a8af7168a2d2c58c94598642514623a931ea89f2b045668acb159249a455e53c58b8205345629453278a4f3c5a2438b8d6a195405083d70fce20142b0944f0952126c25286d908b61a0c29f825d03b21374105838b053a02040ce835328a251645a88ab728b70c845c35459a8aa2d1455a8b4b28af0c848fd54558f2e265c4109404a8a32b345658aa1062e324420b544f804211842808507090614faa25c655289e0e34a2585eaa89f195404f83d7289e1b7c36e84ad094a156c254868128a2008400e843708ce0f4403e92a50ac207ac080812302925126a23945328aa51245a85455946639aaa29c8b3131a1e5454d8a5b1631511ea238acca8a308ac1e885eb07220d34138820aa89f195401087e7289651362ad846708ca141c24d853ea897156c1e85449969a2d1c9328b3ea88f2b2c5649265158d51162ad84670daa4f243ff5443878e0202a20c647038e1a0aa1fc30727fe1a0c34081c70fce006431184dd254950f6251850708c150ee2799060a87305c40d18396a86f2db41ae51a1a342247aa1ac5110e094dd69509374a86707440e58398a8630c0c20240cd83960334091542f8e1e1a3c5dd48f188ea123c478886aa85b05447a3805896fb087413343ed96fa3f1a1f5c3eb07da2d9aa15c6f5285325644a65427849a1d9436654258c9a1924a00c01928014c7e34a931ea84724646de54218b622a7aa0fcc4f16e1507604e809f0ef1506e1988c20a83308b45f4541792f223bc3c18cfb091d505611a83549f43056c7d054138e22276aa08ce5b0e1e453aa07c3a91ee650363788382a8170ea478d54098c9e47baa03c43921bd50161d98412a8071a2c3248552a803005c00d893ca7ff14f40ea8307003140ee0ef903aa7fb220441953fb89be0aaa9fcc3171dbd4fde0cf81e8a7eb006c00b80191305470e4c9871123854fce40287f085a30a1c14282d106354fc63b887f4a7df01f40ce85530d054fb61198350a7d708ec94e86bea7d311fc2cd47678ed21d9a87bd1ed21ed4f9e079834ea7cb17c42ea53e38f322cf2017c3e50d8a1a5c017508d8766233c4d189b11afa104c5b78d2d057e4a140c5908c91ab0ecc46789a3082634b40ec88d4a7c322d442586971c914f7e1e287cd059e493c06883969caf33b472b8cee99571044655833a9e570f1479552e38c264b8a9eec7f91e4d4f5600186b10346161a9e9c7cd0f96186c8be402f87660c843ed89b1135e26dc45488b5137220841ae835f1a5a2dbc335833d00ea063c27d802ea0e708b435e4c9387be324a40dc7611036363a649c55920e6324c58b53d1a1060e0297bc757162d41ce2ac855b27a22c6c4d790730746157c2ae898303e20ca458785f70bea26bc45f89b91362298451289e10706212c840816125ed4f462ac822f16324f549e88559045e2c649e987aaa7af08ac1a653d18ab208bc58c93d115824f5c58887fd06d636329ebc559045e4f5458c53d18ab208bc58c93d327a24f562d78b10a7a71ff458853d18ab22c5c1178b19073a1f542ad93d106da2a3c6c68bed1ede1d5c68c53d1962e0e747cd8aa8a4db49b45544f6184661afa117c559045e2c6c7b08ad714c227849e6d391162d4c0e02a84b4a1c715645884f5d86522e42152c2a5003135863099246855f0a2c105422f8ab23d8456b822f163a438c58b422f8ab23d8456b8f5d162608bc7bf8ac10f2e26344c588bf170635842ac8ad70abe15744c1855b0416) (ReplayFast.packedGroup 6 0x2b22aa2cc511615550e0d281a706a554ae2ad952aaa832b5c0868a88aa7f522c565553d968e2be458d8f49169954ee18387ecaa572d7c35a80b51a1a1b64a95553998a22b52a9bd0af159954d61058098aa672b545868117157d54ae28690bd0bda10dca9595318f2a31444c98b05160e2a9c5e194c8aa5f3144580552d96162c6c5678035153954ae5718b45156a53045a5552995ca2b3ca93c39d29b954963788380aa47156c233552195ca2d448438ab6a9c722d464b879715c6366c55a4b5f8ab62d7aa6ecae5169a3e6c55b4b5f96be02d290acb0318a22cf28e5c9471772311c4c987950ade2c225afc5671a0d100e5858c5116a102d62ad8b5f016a0f5ca9092150ad2100c36a84532395100e90a8403294e5484a7e87050a7a1dea90ad52108062d7ca5386b529ba02d41eb85670ad2538ca5a809b127a135c85e921520b1548620195210fd617943825521a9ba0fec2018b5f294e1ad405a83d7086e159c2b494e31302026c26b94fd217a1b6482c8907170e340419080d320f2547e950835296bf156c5af551d956641b45655469a8d22d3a5afd4dd080602d41e894990ad2538c5af87050fd614f400d951581361dea5afc30716be0262a71c5eb07221c22a5ac569012d4f16a7e93c508c12f365738ad10f2e0c8c5e653cf967a2d4ca5a8b50a78b01fc1554403816a538ca6e94bb08061f2c3e883c5078e020428093c50fd21012201c55b0805472e49e862b2395100e05a84032976538c9e786d72a29546e49e89390046241ca8cd4c92a2f37d47ef55158ad2532c00d931320b624e40119513a99244be18b874f0e2244ba9e7c0b508065374a5d93ceaa23258463f893ca397472c3ee53cf8d6a4f3ca718404a79f538c1fc93cf0caa531aa87c01b22694f3e1fc94e3086e15a4a6c94cb0bd6006c82c838d130224e43ca898d1a02034c1a993cf20f1502e5718b4516a22d2ca058accaa1b2d2457d8b4f24d22c72a85c9b12a1337cca7c5507968e3a3455b5505960a3c6c5835503aa060c8408b8adf154647ec570550395962aec56494c1154154069548aa2a94b2b8c5a994a5156953cea798ae4a9ff40f456854fd8a0210b42304c31968e2d445a6879518622e52a7dc98d131626e461b87db15ce2d245a7940b15a153e65988b2f29922ab2a7bcae3159a0c8c1c154f595ca2d54a79c117159d53c656b8117158153be5a98b4515ee2c647ef84751bea3682000c001139153b656f871115c153ae5a48711169d370e5828afd15d22a346e18b06a9d32b5c6de8a88a9cf159ca72c56912d9538e04f8ea5293137a61918de8a9c31a547c58fdea9bf3e7457354dd816a159ca6dc5692976025c1fe44038ab6100aa6ccea5085a026aa6bce951be61aa4a3954d595e22ce45898dc3152946b61d991aca98b2b7c56e8ae324ca2b827a7c367069d100e20183d11e9e4f143e587e9298a52642024f4fa98a02d47a754d3802e008aa68c569299f159ca66c97b234224f27a7c3d1293210dca65801b002e4c4c2328939123e1c5c7a7893f17722fdc4c9879520b21b6c011905b2993093c5ca4f5396922d3c7a98b1d15f624fc50dcbf71e91100e05a94c507a2526420183d12996286ca6454cb8ace15a404d54c9a8ea17aca63c01b0c8a44d250dc01b002e286c23354c5816a52ea6b5d49f0fba26c474a8c970f2a2cf45a28d6b1695530e5a08b491ada2d3aa49c0c92925530619491faa97f26948ee54bd9f5a51de5998795131a3284a3b54bb8ace15a404c5477a97628cca3b54bb967e2d1c6b58b4ca97328cc3dc54b796c64772a5ac35716953d4e7a98b5488d312942838468893701f403f83d28857126c2158464a9670ecc56340b58ab602d2a58caf9168e2c6c5a68dc3153952be5588ebd1f353c665598af515323c6458b54ad96962bdc5a28b191536370e0868430871728cca568b3e816b0e2c6e180b50d6a2e74a29801902ea07542f58ea505521dec38354538606333e151820a973b0fe41fd8018816b370c1c5802107ae10dc23383d108ca01fc9528ccf03aa006465782a307f22e7436d94531c7202d2a29c62b1f5a514ca5587dd13623a543548a33295b2d1c3878b4c973b075400c83f9054632bc5ce549f96a6525e5a08b4924ca2d3a5cec3d7254a2e74a4f4ccfa54a0f5c9e285eb02ea0e4400c8caf07f2082c1068ccf0db6514ca46cfad29561ab4a4b893f291a2d1aa55caaf16723f7ca4dcdf51d19525e356893f186e0d5c7ef8b42a8a72ae45aa8b49169e3d4c127893f17ee2e52a20cb0516062c1c55387510125370e1c5949b094a126c25684a9086e370c35a86d908b61b54a4b8ea5294e0064a2081d5294e00640e8859b07fe529c00c81c703a20f5c12e820b053e1c0c04087ed100a1f448be839b034649bc0a4945317f6329ca558b091aaa2a6aa55c321067a52ac0718b87154d52ae5c38a84a9532b8c56a90631511529e18382ff0e0d52960038acca9472ae45c38b529b870e2ca4d84a5095a12a4010843708ce0f44a4c807d292e01fc00c83070e0a370c1ff54a187463c6aa24cab916aa2d045738b49169e0c5c3a783a31c49333e7d68ccf185a5122667cccf16a5527e7d6862b28921ab449f8bb9186e264c3ee946f8f362d4aa24d46f1681370e00e81790bd60f5c3f486450ca628ec0f587cb1b86040412181490db6)) (q (ReplayFast.packedGroup 6 0x116c8be8fdb15c62ad47cd8b4a9fb72b6c7ed8ac4a7c71fd4ab785ea8147156c1cd83470d6a02d44fd93e30db2028c38285e50fe9028e2b4959f00324e04051905aa7b70d1c8a692470ab615a43e8839b016a195c9ed80970fea56dca7e87090bd60a2c0a99597166556fe54c94651acd56de04e86b52b6d56f634b904eab772ab46ec8b30857f1e2c15f8782aabf2c045628d55152545361a386b5016a453404e865727b6156c2b085690fea025c3a6955f2b6f1b6422d870328c156d61c3838305d60a52aafc3470d6a10dc23086e329fa01f424d82610e1217aca1f828b02a64ce4ada89f9147a29e45718af716322d2caaf847507b2230447693e10a8a123aadad3390f2a263445f95b52abe2b92adac98b19aa264c5e18979131a22fc65393392b523404ada90f12b6e557c5698abb2b73326c06e83b31a0a201c89e55b7a6722b841ec83a306fd56d656b956b15811c0e381829f0bd605ac04053db8cae02749ed514d8ab64532ad9d05900324e04989802305ea23249c855b198362742755c7f10fde18ac3298773002e3aac00c93f51a7624a2ad7c4751b0156ae56b83d924d945361a386b5016a453432285690fea567cad585eb29fa14dc36c905b00324e0498995ad8746028aad5c17900fa065423084a9094a1a0aad4ca5d13ba2b548528b06a29b0d1c05a85690d6a4fcc32a914d00323d6c40287eeab4f04548bf55a595fa34dc57455a3a9062d1aad0cb95165d567e7ad94baab3b038c680559b95c62ad48ad8b4aa98f2cc456d8a6913d24e429f1d4fd278a560c00c514d8caa531a1a3c55b07a20d1c04f809d229a1c149f1877aab3352a455d53e3868e02749f1855b07a2453438492530ad2025c104828b2a9e11a4233807d08ca12a4ac584ad0fa20e6c2b086570bd61b7c76082d302a609fc1b3959715c62c6454d832907b20dfc5db88b51181565e80e8adaab2b30b435487252b274ff4110549d9a02063c628514da7c6553c2b4855b08d20f44233807d08ca12a41a3958b2896027404f80b50cae4f626b5c317155d0d1e2ad846700fe01f41e8856927c6553c1a387050e12561c1554347a7c6156c1e8954f0ad2119c03e81790bd618ac21b83470c8a3eb46b54347a7c6156c1e8954f0ad2119c03e81790bd618ac23284ad09521f442b0843703d63b047d6949d229a03f41a392b4a93b2b8c59e8b45293a2d2a8a6c795131a262c6508cd5229a163c081814929d23eb4ac8c3291d69563e12b958d822645faac4d58915c62d4c58c8a9b0652391aac4cb7b186e3354a748f45163a36f454f4d6ba93e35ac1f78add15be441c57053e3816a4f8c2ad85691a0e119c232846907a201f403f84a90e0a1c24ac182ab2b0e5624ac5c6472af1562604f877b0cae4fcaac3c179054a14f42f55585960655ceab98b0aab071c141808708ab032dcc56e557f8eae3d1457051a1802e4c4c00c91a1280130ae61580172626006448f8951004555f65858acf1aaa2a72abdcae516e62d52a3bcbc3297d4f8e21b838b0ab615a4683846708ca11a41e8807d09523eb4a3b95790c5619149f155798bd61a0c0e18178aaef08d41a655758ffe1a1c0e181e8a7c7527ca9587d913623a5464b86a927c555ce1ab8b06aae30d5c598556f8a6e3a9280ec79506524072ab6c8bf06fd55ae1d48386aad30a943835567853e1c22ab2d49306a5558e1ec8b86aac32c6c69b8af8aabf0f641c4533986424ce2aaec7dd0fb21d84aaa511582a2282488a814caab712a425286809faf2b947eb8b46aab30f7c56e555787be2b92aaac3df15bd554e10e8aceaa9f182c6835547802e05e2a90cae507b2548280ed01d070d02d62b380b4aa571d5c3b08b429c6354fc7189546aa47553c568431d8c8614fa05ac0b50a1a0c74a9186b52a55553e57d8b4f163a2d2455c869508ea1d3c1908e86aa4702d42869522863b159c18e54a38fce14fa8e5d1cb29462c0c5838d6d1609528e8e5921518a22d146b68b4aa8bb0a84384431d8ab60c72808d01116253cf6568832129452d7ea9e8d2d2a7d176658d8acf14b62a722c1c6550ee23cf218ec0b50b062d7c2868d071a1a1ad425286d9063a517430480810bb25456a5382a10e0e1c2426e877a8bb3181c2f685d92a9d53c6a978b508bb3181c95092a30bb20d4c3ff94f106e551762b485df28ba529c95295150e0951761eb945caaa30744993554faa9e5202a8ccb53168a2ad4a8c8b4aaa9f54bc3cb898d24d726e46969546863b02d46838d0d0db21ad45af850d063a49ac30480812a6f0a842ef8708a4d7177c95294e6863b0fe418e850d0bda10dc93586090c0e02042b495372a635204a98952eaa6f4a8416e829d2a6d55366288980aa5f2d1455a8b4b159a277e38889dea9e304f4344526b886e17b4a978b3299eb53c458e45838b0649aa5afc3ff16be1ad405a850d0ace33d4a95c55b21794cce9998ace99eb54ac05a850d0bda10dc2b38cf50c12180c04085690bbe1c2414f9537930231444b054e395c6390c5664cf58ace156ca958b5f0d6a02d42868d0d0db255342f683d7086e538c4678cf515aa2a9c58390af157d33d6a7188cf166233d43cb8ae32a6e2ad2aa6c5df2a861c14384862901021f9c1668c12aa97182404055498e225192a76d54929da1edaa63c099298d54ae2b3952aaa93390caa3cacb1a8a) (q (ReplayFast.packedGroup 6 0x4844af0952b0fb226c44d78df3137254f4ac58f1b2a9d578638295830ef5570605180b5144615a471c94d90dc61ad4230807d287e0e6c283807f0ac2120cae095e12bef2ccc3ca898d13722cbcaf58b34abc3160cac192a5012e44d2ae0c0b5144615a437186b5287e0e6c71c84370c8a17ac3418175071e07a43fa870906ce4064acf80d302760c6c13f82452a9e562cabcd57916a23404585558b9696340458355799e36268c6f98b94aa9f2d146808b04a9b31ad436c845b2542547c1c983950eea0a8414e8961120e24e4a3f8022944714041e892a10d6a0e4c1ca951f02ee1dd4150829d29b1028e2ad8a23278a553c05187d107361f2c3fe84650db655e2ac3d559295555e6598950395b63e6c55654119f3a5784af18add15462aec3a8941094870284521548f967e2d3455b948d8eae024a7ebd5f116a9288e2ad93c51446028c23286db291a523ca4680a3278a119436d84a908ce01fc03e83d108d2341c5119503289257dc7eb55038e0a0aac38485692b16561aa46c0a3278a119436d84671446540c21b83d100fe01f424d95d9041a08fc103870928925704a46550381464f1423286db095211a451180b51a0e0f44233807f00fa126c18f95d9047e081c102801d0e12562cabc86230c860c248d053c58ab6540c05186d50dae288c68693c50f961f443fe839b2bfa57fe56d952b2a162dcaafecae7169e3e6c55c55fb87ca3b2aafccda3154157deaf895f7022e0e8c5658f9b154157de5518ae715c22aec56f8757282557d66ce8aa0aa07156ca8155f39f362ac2af8cae7169e456c55c550381461b5435a8a23217a34349e286b500fa126caec86d50dae1584a818d90abb315a43014a239446028c3fb855b0f961f342868d071746572616b90bca66b4cd455d4a238ab6288aadbd15b155d56b6ad689069e333c64565554595e653245524f7197063672511c0b501465514233846507a21b6c1a38adb1ee22cc459a8b2d155a288c5624f71868e2b6c03f85691ee208fc103870916622cd45968aad146e0e8cad4c3171c49558e583915b154d551605180b5068e2b6c05a80a3068e1b5c5989539966a477e8ad8aac9ee301f424d860386a60d341b580fc868f1fec8ef40a3868e028c301860b1a1a1b642f686b5086e3dc45718ab5161236746ca88b29ee32e8c30585ed2a721e547b8933918a2558c5534f7187920d4c069898d13162fec5c185771b3a2a9a79dc821215d18a67b88c6e8c0718a4051860316a62d2c3ab8b5115c617b468a4eab95c6345668a8c6e8c07028c2f683470d6a3cec68685850c063aaa7ffc4810b353aae3ca898d13723aac59a4f3b8bda10dc22e8f3a8c533ffc3148b329d5720741a9950c8c5302d405183471ffe18a422e85610a1a155c755507d91de3052755c805090617b43ca898d132626e45e1907d0b061fc432b8eaaaa1b1eeca80c3a307662aea83ecebd2a7918a628685ed0d6a10dc314907d16a22c242b7890f1346550ca71507d8bda54e43ca9545131a26e4721954315893ffe05184371ffe180c5848b5115c617b474b8c6e9fff180c2f684371e7755143cb8c512b513af63dd87b71d7a1c446378ae0925b3ee45b940a381463cec1a38fff0f961f44496907d16a61584aec507d81463cec1a38fff0f961f4449685612b6e5432764d5e30f2e265c4108ec920fa2a8a764c1171d922a8283ec3e51f653cee1a380a31ffe1f2c3e895c9125b0e6c3d984370b9212a4252845d0db2116c8be88030ac25294a998f3b2bc61d5caf18797132e20844c58c37132625e44c68bfb16e62a8c56b8abb18a23554a4e83170fc2394c20c91ed03c224b42ff4f3b8f2e265c410898b19aa26346539533150228045738b4f15722c7456890af1a023a7c18b83dd07b60374107841922fe076479d858c9faf541c6fa8fd69fb31e5c4c98bc32a023f6483e55ef821a3ec27eccfd90f2941f656f907d156136465738b4915720ca412786951b222122af6cb2f2b871d84ae65487831610620bcc5eb0ad205e2908cb0d15f62c7490885729fff570c0519487068d30966128ffeabbf577c5a954878ac2521aaf5cf1b166157a63888784abcf1ffc32085eb0d021694aba55e5873657760698352a90f521caee55df950228045738b4f27222d52ae2cae307de5462aadcb4f16a62d24a3f8ab8a90f1b643ff95c52ab618acaef952b1946521c5a555e395c2045c56555e195be045c5645379a6f22b2aa43d48715c60e8c5a855df95ce2d4c5aa94eb26d536465e18d90abbb575caec95b7aa561e544c9898b178630dc5b98adf15a656dc57055d583a65752aedcae716aa53ac8ee55d995c60fbca7755d7aa1a2d4aaeac1cb0bd5574eabf87d8aba32cccae7c79513262f0ca7c55cd96e62b6aae5c6470bd6070c34355c38146570cae4c55b2789570e05183470db25724a9095c32b35572605187ff2ab6191c32185690bca560cad955c7874e41829e2d4fd08c24f1438287092b0601f400e9587013e1deaae2cb332b872cdc3ce898b186e41bcae0c3df15b556de7a48ad6ab2f0f646f453db99362bba8a6cf9b1569028e1a3914d248e1f4435a80b5086e156c2b0856927b6028c92b93e30c56565c23086e31d8256dc5a28af716323ed45a555b78f2a26344c58cd52b4a3404069901929d20ca44bf8b151b7a2a5aacbc39b0db2) (ReplayFast.packedGroup 6 0x1b5435a8561068e4f8c13a879f0f420f540f58393072a50b414585e70fea1d3459a8b2f158a2c4436a86d70d2a0ecc1648af51566102c54c42c98e22374c78d42758fe21fbc32a8f5b0ef109ce2b48561124a24a44c1802328b224e2136c0a30b061f443e5855b04e60f442b4826d0e0a1c24af387e506b509b613986df0146160c2ad842b07a211a42b48a23016a10dc6158c312896188cb0a831d2b160064164827504da0c22618c437144615a413980a30b0630ac36f87d10736156c233807d0202119425483d1016a491cb0193e303d60e642f387f50e9a30c4105820d04f23ce4a238c57192930c636f824504e23ce4a238c31192b2c2454d832122d530c67d68d529857258448f802324ca24e2491d553156d160e2ad827308560f4423485691446028c05a84370dbe160ca6695e70c4652f4b0a831d2342562c151825904ea0c222c1c55b07a215a421b8923254a560c2c18c2b12c1248e21b8fad12462d4459e8acd168a0ecc6cc49238f2e511c2e0cf9f13190e3e2b48961124a0c845c8893884e7156c13984a929fa15842b48a23086e0e3c4b0892512520bd4464898308ea1e6c4c6899313160c844778bc319aa25fc2478d371af224e428d87050e9a48121c7c0a30d6a09cc254855b287a53f42b085c1071e58542ad94fd01464a9451185610906118403f807d28550e3e2b084832c2a15a492394d486b70e3c2f542738d6a15a42b0855b144610dc618846129fa01f4080827329b254bc4b0804113022494494804312f6260c23a879b064226344c9898b17f625fc5e18cd51aaa24e46bc89230e0a05243a681d90da20ecc1ad8c94aa5f156ca7e80a3254a585451184610a0e01fc03e8561090650ae05a84370dc60984ac5831d0e9a0f54a278393051654bc5a88af716322d2c5a286951e921c44a15554f92b21bd2a97c795131a264c653895912f22f0ca9e952f160a2d0c51a8af32a9e56e458a552f8d2a54bc37a8711162d55261d98f1aaa5f1a5436595490de953662b4896d0ac2156c61894fd01464a945998b2f16222cc49348aee84e7156c61884610a0e158424194fd0d6a15a40518273248e5854a6ac6e32bce188c18e958b2c3d09ce2ad8a230ad230c4230807d020210dc1398961008226044928043012e340407181eb0292248a139cc310d6a156ca7e80a3254a1f44511856908c201f408080b5086e1b8ca2593e32c0607ac105827104e605445998795131a51165fd955e9863156c051845b2792028c05a86d9186215a44b6944529aa4a94ae854d5966e12fc2f494d507323d9c1458b332a561e544c68b2f12b21a5437d5445a7e617942f392a5072a580c1cc4c318db212b42b48a23086e30c44b08981124a010c68080e312460dc4a424c3188b61b6425286b51446028c05a8c31288a190c32395f6a88b129405194450d0130c632286830fea07643a694d5254a17ac0b88081053a0e4c105839b048a30c4a9787971326265c5e18821290637665a18dd915615356ab785e929570aa41cc4a238ab6288a908c3e529553326a6a8b3a9447028c05a8a230a1a341c68692a10daa0e540bb94d89447028c05a8a23199212a423285610ad2118403e86b51c7248442e086d70c06583c1cd94e72c22582a908ccc90952119435a856924221e942de8ebea42302d40518a23199212a4232846100fa1ad403f943d086e15842e38e39090615a4371943f06ce40640698141242255e4b0fc9612c3b24a4011898324d224e2abcd6152af2188c18e958b803209646675579873619142f5838f2a9e562c10582452af148469529583008a0c6c13f4cc9814602d451185691c7210dc908846708ca11a4215807d00fe332436d961d12da4a94b0f839b1f5a0e2c59686a9177232844d2897529722adc5a68fdd168d587e1c982070c054f8e0ba865727c558762b48e39068e5854a6692a51f5a188c18e91a105460e4c1cd9609063e54ac18482450d9a523c4a6961b937252e2b0cc20d0d5d36666cc8f509993332490880a31c7202d45118569086e586495294bcac33258404c809b1857025c615561794de2e6288fcaa7267e2c12664c0a3016a288cb0a921108ca12b4233807f00fa38e421584690ad210dc36f8cc9299a4a941158623063a447ab0ac1750c8e17aa88fcccf04b24682664c5691c7219142f5868302ea1fd40f48367223e33241159613a976532c3bc4cc99f5a0e2c1b3874d2b3e406418d80d304fe09146648b3d1a022c0a88fc5832b064a9488f905913020534a8dc0d31a01484605180b5144615a471c86b524221b5c36a90bd00fa01fc28386030736546cb0995e72c171584a3d960aac27583ca739611ac0658441055603871e0a8c9f194752c05584612e82091eb60e642f387f4ac1f15a4952896caa3715a471c83472bce158424183470c460c741cd951b0c8e179c1cc960b048a333cb06d4bb0559546e1cd83472c1215842b485eb071e582c122820b07ca546ab05d6092a56582c67889b11be6363ab05caf3162a57ee23a95faac132d545a7960795722d24a7596058e9e4fe2667cccf0031580e32b8018ac031e544c58c371ab22cbaafbc0190546179c1cc55c187ca53ba908c0a31c721ad405a8a230ad210dca6c86e308c201f4283943f0736570490895f72bcf4a9404d95e0a4231ffcaf38681227218ac321901901a6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x37bcaa9c5612b8137beb0786231bde554ab07c5612bad554e2b485eb02ea159c2b084830a7e562cb0e53eb80fe01ec9f583bf059e547c1b392dd0ab603f2a78d52b0fb551be4d889af1be626e4a9e944f96de54fa9afc30926be1b64386946f2aa615845b7944ea8df268c4ce8c97186e51bca9587db0f3258f29afc70d06ea1b8c9af952b2c1e1d2403e85050a22142ca788ca30c5617acaba8797131a26e459a963f96de2b12abac7ff0d0216ecaba560f859e0b6cb07535f96a64d7c5aa560fac1e556ab1ec3e516a558ee1278362ac6b58d4b1cc58d162158d6588962b88ea2bba959c321172145be8b783989cf3268c45a9274989b26641c943098146313418486bf0ace178c5d18f1f078e020426b85692bcd178e16b95150bc63c7a184c30916a6313405186bf041a56e45688e79046e4aca73cd55b0613028c35f83092c560c245a28c4d01461afc55a95b92c690c2662680a30d7e56e41068309045a08dc5d187d10736159c18fc56918ae2492184cc4d01461afcadc952b0c461b8c4cc9639046208145d1944b0fa20f1c18f80810f2e15444c58513186e133c73c8308ac731afcadc823d05ae58de3e890050c0e200a959cba3256558d65669633849e3a34b18c321178a4742184c399061205d400c55b99c7208ec5d14c4d989a58c4b1395b90ace15a449e5631a54a0aa481e84d709ba1c1c11880810ef605c4a5394aaac5f15a44b055b9989a028cadc86bf046658baa88c3d72a2158be2b385692bce008c3ca84d70bd21d5c4c592a1186e39e41ca562d8bca5782adcc795189a028c4c58c370d7e159c2b495e709ba17a4adc82a929561c1ca53877aab73159c2b495e70bd2083449280230eae1f6c1eb92b1072940f695282a90416137438383050ef5313681e8b5506ea2d4c6268ad101461afc11c935f95721e545a48b4f0e9e1a54a758a01150226344c989b912b225e45e18d451e363d5c37a90b70d9a0644276935e989b2d245a78c4d13725522674cce90fb540f681e80a30d7e58b42b495b8ac5b08cc11c952b0ace15a4483947d127158863888b2ea07b40f436c952b2c420f5c3ed89b1192e1e54a77c56129dd58ae11696278ad2159c4b05621a07a589cb05822d2c1a5882b14cb471c362d32b13d03d2c4b028c11b86beac4754ac4c7562187320e4c8b7c1712af140f68b7903d29e145beb05899922dd587e8b38398ac23552cb01560fa9e240f41c9560b81461afab01c687095e1a1281ec3d72079416600b9058abff159ca5a554b8c0a552aafbc7611c69136626c801aa07b1e5c4c58c97186e40f2af5c395072e0bfc15655d1901e225a635c321049e31aaadcc6bf0ace08cc4b0503d8fb640f47ef8a71146a27c48468b46a8b72adc5a8945b159d55e616b83d488cf08ec35f40b59b422d12051c0a30a1a156c05a856708cd55be1d98acca9bf57fca6f53c5813e07149cc40b5816a159c9e2555f87be458a755cadf1ab22b9a511caa9162a093ca4146b59d562d4a05ac6b50ab6028c286955f016a028c5118ba32acb17848b0555f8ace42f2a98caad23f62cba969d2a10c05288e051850d016a288c0408171034e0e52511c0b501464b4c22985e314461b642ad85ed086e54c2aa6d05900325532969c55b01461434969555396a254be5aa95079cc62d32a6ad5071bea5352a85c24f154d54266968ac8a9cb520c368847515e5536631184830a7e44d2a6bc3d915c9178ea2e85e322c153566ac8b46a97b2b148b58a92a8f30b34384546795722d24a608ae6a8ab2f146ce54479566093ca335411a822537aa22cad31b3a2a927b8c7951ee2262a051c567014550ae6e38ab6a7c757ac59752059f5a535a6e9c69518bd35be5838b171b562a626a9d2572ac932566b18a8c98eb0f6456e4c2b957e0874553494986422eea2c1cda3155d11a658a8dab152d10aea9587d887a32d145a88d99167909d6a958cf084e736fc3a88c7484db0a7410540a38146288c21b855b0ad209b4139846507a21b6c13a92a508d109d6139855b08ce288c13684650db612b4254807d07a215a421b827508561f2c3d087fd12925754a428582929304040f581510b07160ca958fad28f61b34a22894c8b072d0455c894915a111a6492891f1292241a215c55b04da09d4139846700fe288c23286db048601f421583d108d215a405180b5299a0f541ca8175185509d6136855b04e6119436d84ad0952119c03f807d0146288c05a843727c635bc1a38fad0486156c2b48101071625b413a87a107aa2cb40f58393072a1aa40a8828b0bce24fc4a387f512ae311c3a68b2f17ca51e2139c55b04da15a405180b50daa53f413992a52bce0d1c4b6427384da156c35a90bd0a0e01f42b086d5090653f436b85690146288c13987cb0fee1e7c3d087fd29ca2cbc562810100b2160c0ba95d50bd65214315835b2326542c6df458383d650b41ad952b0d2a54244d88fdf0fb24e7c3159455199e09145ca8bc3064221221adcab915f62c742058a9e84e709b42ad86b5217a141c03f807d0ac21b5424194fd0dae028c51180b504e60d6c2c14c31969e515c55c45838c4615842c18b37166a54ac5978695186205d41ca85eb07320e6c315828b0592464a618cc2b07362cd4a8489a32bd530ae1ca8f010bce51546674583ac2a0c7466783d51e010d6e2ad85690202) (ReplayFast.packedGroup 6 0xd8a14dc29b07255a5600e80fcad27224c8aa4d5ba2aa356ab3ec8272cf95a46191884aad1f181c599568d95ae0c8c560568b95b60c8c56242e583160b92b44c72d1b620b043dc5069815a029c8348a60ad0f0d9c54d56858a4e14749bb56838ac22c4ab40c2571f8d0efe1df9576866b0cd475a53fb80424feab3fc323184108a6114829f05b959f60268496acf731bc47f567982e2552c9af819f0d0d59de26b92a4aceb4dd426b8708a6eb4dd40405673a96a1012b38d17d0f9d59be23580b4971b0c9c5c6566d93464234b35c3e71d2159a63b584790d95599e4598d9c96c741dc5b18a7aaccb02a40558416acc731bc56d505b802e416ab29c5190d95510eb298f2b288559868be87d0acbf4a84b29c395072605c4b29565d9372488c748565b89e200523ebc797131630dc4c98bc314de265c410898d244626e45038a7b0fae20dc5cb8bd111462d9c18c96598366105a53dc72d14f5595e126876d1f8d100e58584490806595627d86a8aca70a840404091932e20844c689b9076e02443dd52239372328439592230029593601f803d0d9d1f5e346898d1942583c4c58c3713262f0c5378cc313722fec3eb81bf1f8e1b2c01e85252c9a18ea7dbc4d70a250c461888fb6a42b26e45fd8b03146229b44f6964d0bf24854b28c4f90f6d148e1dd85229c0f10dc70380a29c8b0b2c7224e91940e3a42b27c1030b35593631c8b67172e58de2fd91e90f75583e224872b0d5153be290920a816332844dc80b09d93143c0514d4b838627160ca81e887ef455437d431f9b1e2d0a184c31f16a60fdc65289c50e6a0c2435f8ae7041a30ec6a58ad0938b0c7c4e286d92c1d271618f8b4f16921d3c5a98ab9062e3b244e2831f169e1d3c55c831729de2b9c37184870d2a2d4c5228a8107ee58dc1cd917d09ce1e544c9899712f22f0c4108e53284e386c7d985190a920f745bb54ef863e2d3c5a98309138b1c344e24ec9863e2d3c55c831716a62d2434a874f15a21e644c989790f0a1c3418493a915cd30eeb26964e863f0fdc6528c3b29de1cd42b386bf063e2d2c3ab8ec91e7708b4b174ec9956a2b8c5a587352c6e2dcc1ef964d136e3cec566431f994a0fdca7787350d7e08342b38ec9047208b411b8ba31e3e0e6c18f4ec9994a0fdca7787350d7e30ec764564f84762e8c78f4ec98e6a58dc1cd8ec92c9b0b5c39a823322fa135c155564797461f42ae2cb73157553be61d964715c657141f786d929dd592e1948de91b0a06d405f8b6cac8f30ecb23564996e62b82755cb731d55591e3ca898b186e53c41ef8eaaaaa7371c55853eb813e191c7544c3b87ee0c2400183c702e21cd49f586d91876554a9f5c3f70612000c1e381710e6a30ec9f555df92ba26ca61dc797131630dca7883d707290fde1fb8c3b2bbd5916647895aa9c717ec2fc882e9813041c8bf485787464fe21fbc3f716961d5c61d8ae316a232941f78b73136226bc6f989b9117e3bccb2288570472302435f485795c62d445a58a7913f2502c56694e321aa1b947b98c872b8213ec386818505161c1c384883709ba226c42b564587ee30ecb21d59b16a1590611c90370d7d58765308a250c754a3e5a687572aae1f6a604c70d23b90fde61d83f7090e1b64604928f0f2955fe359873725390d560798354a51f262c61b928f2afe1f5c1948757170e2acaa7dc6970d9530265708aa30eae22c43cb878f1326262c5e18c37170630227ecce650a4a25dc6f98da087ef3f6461d8ca50b921b8c11c86bf0e1a0fdca7d8b4d2aae30faa7dc23926831afc3ca870d268226321fbca1914aa2b4c57087570f2a264c4c58979178630dc66a87830fb61f6497e854507ee394431d4c099432295455187571162093c97e92250fb21a5c1b086d10b1614946044ff9994e26e47b9809517f13f667ec8c3b29f64ce43ca83df131630dc3ed90391ff226344dc8c9707523dcc3868e7e9ca311d47288d78a9f730ec7318ae09fb330ec7ec86d90b9253ec3ca952b251d53eea958a1914aa2b945698ae115be49a4388879722b2328ca7d854507ee0fd431d4e7f918226c41c087db051639faa8cc1bd2a3157061d48323070155d641f918b8d32462aa8cc1b302653cf60ef8b98994b1ac40514c3b86121acc6528737226e3cf461d55118f722d5279ec1712542550c9af862b2a2130ee1848ca5226e1ce439b870d18761b64aba817f0e1a1e5c4c68993131626e46538979186e5704a8c961d150228045228b5515723cf45688b4f062e0ecc70c8d2f07c60f843c282190a3a13cc5cc561d82e21ffcaad862b0bd64d7c37e8701033e3b5cb0883d720dd57063cb898d137217b4a8cd5190f6e0f94a2d4c3b8e1a30ecabacb4b16a62d44566875716a658f462a8b6eaa2315a42b38397072a0aa4a88535f8bd61c041cb4c3b8e1a1e5c4c689b918762d545b78ad098771c349af8797131630dc3ff81712aea1bf438084dd0aa6556c315879702e23b5c1cb83d7033e30ec3438feaaaeb17ac315955b8fba1f643ab939ea6bf17b4aa5935eaa332d549228ad0a6bf1e5c4c689b90f6e2cd26f7d5750bd532969af83091bde1b6465293ebac7a5462652d3eb0e9201f428285110a16556ca958ca50bd655d4ae753eb877e0b3c1c983d72ab630e63cb8c3929e137be9af83090d661ac437193eb0e921414288850b2c1e)) (q (ReplayFast.packedGroup 6 0x3eba600cc01166630045a58e07168a1c3ca9583090dba1b7c02985bb242a58f47ef4c019802381cb004c0186121b742dd8e7f0dbe381c420952b00a60cd4af6870f0f3226344c9898b19422f0c61b8c0116e615449e38ade9cff381cb008e7f0e1a381caf688409c0f02d419a83090dba381c5a58acd1ff63b34401966f17425ab2b37c7570d1a59bc56656ada78e5aae30687ca9d9b1d5c30385bb2d561c343e28b751742079c571868b0a823b32b55c6070eae1a34051965d278e59be57195cd86463e2c5b94ffb9c0e0cd47fd88032b122dd430787ceab131f3419a4ffb96961d5c18486dd0dbe014c19a86070b7639fc3868b751ff62b8c5b99215936226cc74a8df312f256227fdc17126be190c3239059054e0e5a73fc3350c0e1f42703c335242a381c7fd8e7f1742573273fcffb100639fc3e58334ab9b1d5c3cb898b186e57327fdce072cde0c2436e8e07242a39fc05a8335014659749e387950eae1a344c68993131632844bc8bc3186e2e0c66190b5196632ec2b08b7315762b5cb34847707ca2f2c6ae4e07a42a39fc05a833506121b74565868d0f2e26344c58c97194230dc7038ffb10061f2c5d08eec9ff716ecb4787c516ea2e840f38ae11ff61a12b47d65d278e298c57052159cfe0cd490a88030f9d5a261f28d5ca42b39fc05a8335242a1f44b37c70d2bdb0c2436e85bb0dbe014c3ca8757131a264c6508979178656263c1854118031a343ab8e07180148563d985c914ea28e4565868d0f2e26344c58ca117f6329c45f8c371efe05fc3e8870d0d56005410f921515c20f7c1ce8b731e8a2f44642855b160d48560f3817f13ea29d42e481710352034c07a8b07089224c42b84f7f96ea1f4273fc0b5066a2e8c3038e7f078a1e5c4c58c371efe573283dd07b13613dfe3ab8eed95963dfc5704e7f866a181c401860f1e59298e1ef839d064639fa05aca6316960ccc18486df04c217247768b450e1e1d5c346963d1fbe26c44d789b3136e3a546f9895912f2208435486ab016a3bcc379878309e20a5c28c8221241623944414eed94c63bb45a587570d1a0cd418486dd0dbe190440186072d1201f4764966115c61c345b989b11d2a1aac79cc561041a5622776c3090dba1b7c029836714c62d2c3ab868d066a3aac5a2870f1e7248541e18ae316e626c44d98e951be625e4776521596962d14387805306ce1f3c3e888031da616ec1a6868d041a08d43558081127e15442878bf72cde12d279cd68f06693aae32088031e725a22531c33514c6200c3208795131630dc90a87cf078657b2531c55b066a181c18486df0f2a262c61b8a632a565aac1e18eaaad5754ac7d68795131630dc3e8870d1da636c41068eab1cef50fc00e817722a5298e18485610dbe1b7419a8a630f2a263465086072d1201f4b30870d1d9239dcac4d5890c56510e2b3807d2cc20f2c1a6835304e203bc0cb92490bd61c041054ec98c0e01f4b3083cb00f605c4a21937526be0bfc15486430c8e4e0a531c3671e725a247d68a6322fa3b248be855100a616ec30384b52d52144c3e296a70ace3d62b54c4cf09a61212531c6070fa21c34531834cad13181c5ba80a32d121f4279cc5bb06ce03cc0f38f38ad13181c2c9917d0f8a59762a88fb6aa0f541c3e855dd878638e4a83cf4f01e62dd2995c0d327494856320952b0c1a2e8c8be87cd059e1e644c58c3729e23aac1eb92ac9083314c5a146419082164a19ac309279e1e543208b4f06122d045aa87210d1a26346508c83066a0ccc3208b5506122d045a7898d1942320c346872114022a0436f82610ab62c34b078e90a0a720bc5cb8933104e18f402895189d2326e43dc8a071d6a0ed441981f71102088219acad113720cd43dc4b8d86721ab2498c06d0bff24c42ff47d78552082a320c309279e190459695712a0d19062ad8309279e1f5c3158641171a2cec59f8b130eae48525c6c68d2ae65a943ca898d1326262c5e18c372c9a59a46508cc313721a343ec87dd0eae1db453a8b4d2d1259723ebc7d706124f3c5c689ed14da28c459f8ac70f2a325c6f7c3e521192e363eb87ff06124f3c36e9573171a580c0ec85612d4a1a343ca8993178659a4b26898d1942330c4cb8821131630dc75a8def169a29f456787571976364c19387db0fb211dc40583e720a537be346964d1942330c4dc8357244629bcb448a7515963a44a024b8d8d1a4f3c2f6954b05621e54628898d132600b4224844117f62f0c2b8964d13721a346f78eb514fa2b3c1928b8c9bdf0d5c99547d786124f3caee95731bde0c249e786df0b921f5c3ca557b833a067c1a74ebf8ad23afa3ebc98b186e098467087d7169a1d5cabd47d78d1a264c5e1964d131a3284661835714ea1f5ab41ca8918de2a726f7c309279e37bcaeecb3b167e1d5cb4192158f2a26344c9898b12f230dc63d8d050fb21f6c1f392149bdf1a3418493cf0dbe1b743ca898d12b226e45fd95732bba5aa41cd92a1078215446f784bf09ae0e2ca9594b90de62d1ab54c5690f2a262c61b96a9071653c46d883d7041a0e540b8943ead5315a42b394cd04560aa4a1cd43f28720d4aaeec5ed0c0a552c2b892a1046a5772b53c6050aa21a02b52cb1706ae2c6ab51c82f2837506c40456a1847e081cb3a569f9b3a2ae2b4ecc8f16a55a6e17f8394ad3312fc2f556979176) (ReplayFast.packedGroup 6 0x54d29e4c567194a027c05085150ee21374b0085690ac21c2c2f581790fea1c3435984830516054c0bf83d71aa614fc2a093c915ca1e545678323131a0e74ab653c98f2a26344c9898b132e2fec4dc897919aa20848ee89d514322b8452a8ad315aa2b5c9e4878d1af237540de9367061e2e62981c5c526055b768dc8aa2adb71c3489b86fd0f6e05ac2f685eaada708e4b6956d9846e4002b6bd4c7166953b63db870d0d7e08e4a7656d58466025a7aac6951ea95ac6b588b42ada7388c35f56d189ba266ab67d1372cb95b360ca8178ad8711e423b937eab2b0e2c69153af88f211dc5e544038f2a5b0c59f868d0ab62c2c5728a7d148227f45a686df04c217244c689931316265c6508bfb194e2f0c5c18cd51042158458d8403181e0ca41ec93af26ff0ca49bf53afa3d600342208c512b2a4ebc49856cb973e0b341e956c38dbe0984b618794ad93071c0e8814ead872634b6196c793da29b459d939115b95b0e65085c90d1a330cac889b92d822b845b896c2ad8b1c848ee56c38d1a26e46508ae114aa4cbc64187b91d220052b60c7b70f760e8c99751a3802e00648d1891ea86b135ca1a44a18a9e027c29f947502f212840ca8682ad7f52243fa56bd80fa14440bc56bb96163504567517b849e1a544bf917aad7311d4b5bcd9d178a3602aa3c1c3032a551ab5ac3d915b55ace5728f5d168d5ac634a9200ad5f06f497c56ad849e2a8ab47c1c707f93256a858c94acbb529cb00c70724a61afa841c3a3137222fc8ee83810e1a420a7a8c9b9194235dc38b92db1ea24a047485069a0d22962748c4f7058206447489060abdb006400d891ea93f527c57855c59af256263678359184152a62e08796a93f34dc589544bacfe2af29e4cad71a6e2b4a91acafd1cba2ba290ad3391d693d5e6ce8aae9e730fe47b380989ddf26344dc91dd131a26e45b78aba9d93005c00d967b12f53aae5f88b2c98a72bbc2238b2c98033dc4553411987f62e7400d80171301010e08c8042979b0e6c3dd93128bff2f0c4bc875b1f8e0b8c3c24309816a0c2459b433581ba490a184c309016a2d045a78b53148a2a0419a86dd090e1b7c2ff8b490e1e1d3c5e68c5315a21e6493291591326262c278897917862e0c3c28e1b061e10746004c538ab62d043468b530b92314c5738561161a2d045a78b490e1e1a345a98a4514022c74a4f8795089211044c68993131629cc4ac8eb5178633547ab81f70662303c73bcf7d0991314e7698b41169e2d2438783c31b62083473b4bcd96921d3c3878a451502121c051855b161a2f34568879924ca45644c9898b089211044bc8bc317061e1470d830f180314642a4890111be20ec6af847a979b2d243a786072cc2154428984bf2c8a44a22ffc0b506122d043468b53148a2a0419a86dd0bfe1c345ba817f179a2b443cc898d1942156c58689cf1a252f3619a83090dba02d45a985ff16ea1c343038b410d1a1b7c7558ec91e7236c22ffc6070146156cb2e8b0d2cc22b446008a9f0bfe038c573839d179930065a7860701465974b308ad10f32265c410898b170626346538ca10ab62c345a08a4514022a0409285ff15ce0c8c1ce9009275e2f3406e8d130e462e5c4398d511b0a2f6e0d781e0972726c4420c8b51c7502d619a83090dba02d459e8b2d1082314c59c48419676181c3ab8799131630dc5b98add0bfe2dd45d081711dde4d7a2ffc607014659749e440b58ab630042ff8a9b016a2b34584833510822d2c5a2870f14f228f44fc87b30b92158458c8b930762077cb1e88d11fbd21062ff80b5066a210490a8bda9a271a3468952159696200cb378ffb96ea183c7d7cba10f9d344e5f892430d512f6e42085ff169602d419a88032b125ab4b3748418bfe2d2c05a8acd18020cd442085610ab62c645ba817f0e1a2a6c53c8a3d13f21ecc2e48b091727038c3468b9308921d5c5ed8919129a25d49788cb30f0a0b8c18a882f2cd220ea5edc0e317f6329c6a091e71261210619a86070bfe2d2c05a83090dba028cb2e87d1278e59ba2ffc3090dba02d42438d130bfe54ac5ed870d10821e54346898d1326262c7d78ca112f22f0c5c1805b00c201a45f880150f0a1e0cb268cbb1966085c17185190a92107448088df101220ec23d83271c930f8c7244bdb8d1a2f6a2ffc3090dba0cd405a8d130e1a2dd40bf8ffb090e17fc3ca8faf8eae26344c98ca112f22f0c6618bf1002a42d43c18cbb043e13c47d745ff8f66172453a89f514721e5c4c68ca117f62fc400a855b043e2c1c224924300da17fc8214ffb959640e44e88a51090e3fec2ad8abe9ff71a343ca8db1131a264c6508979178600543c287831976112415d8faf8a3243aa689cc01016a0cd41848faf1f5a344ca95855b17b61f441cd8799108254ac4c68993131632845fd8ca712f22f0c61b8cc3216a593465d8cb31ff601d406a92151aaa1104640923529e12f6e5658ac90e1e36c43ca820d131a264c4ac8bc30ace15a45f28cb3124a0a2c5ed521598a62c127fdcc53152d3ebe18486dd066a02d460080a31a263ebcb2e944a9f5f512c2ad87951316325c61b87d107364f1c7d787572b8a2dcc19094a89f5f5a3c5654eed85424b72689c0b5066a182c30388031d9a3bb43ab8c010f9a1e6499c839b1316344cacc4ecd8c1a4f1c3e64e7f85fa082412f4e079f2a))) (q (q (ReplayFast.packedGroup 6 0xd9c4608a9b116a2eda381c96103e22c643b9877120b206ac3a6868d15c629e451e89f9159a0c8c1ce83d9279245948bf86cb129a25546508ca7117638648049275041a344c122870d04161f447608702a81b2e8c2ef873d2acd4f26187825708223f1c5fb88caa6070c8c3c8884910f625746f48f5502a65a6219ac0e506690f464ab897285932cf45a2870f0e9e1a3453c8a3d13f22d448ee83a31c4a268c4d283d105920ad418a8e9512f225741488c830f063d54278841f0a2e482c47d888500da205c007822107ba0554193940ea2cb044c06e9164a4af23041c14ff19f4604dc18491ef16653e8e09b8b3d0d1a2d2c5a8872115c62d446a9d1dd1f46268a509c5df286a284a201c329074647741ec940c856b0c3c3ad8e24826f0c2409b82b523864f246528403283a584c2338ba31fe2354c119959f0ef13fc609b8309056a470c9e48ca50806584c2338ba30e9a15842b387951326262c4bc95f500fa59542f5815303321f4438696d10db2551a233c74104621afa201c5610ab604dc18482b523864f2465287ed0fea100c2338ff10dc6495c00186b30e7e1f14ab683530bd63aa407993210a6a4c0a92bc5670d7e08cca6d4ff18fda119c3fa823929121afc39f87c52ada3aa2233cba30f86119a201c3090fea0f5c3f68137056a470c9e48ca50f2a26344c9898b132e329c4bc882124ae100ca76870d2b663fc4b2e8fdd2d6156ce5708adf0e9e5b3aa76c7d1073656cc7f88fb32cb9100e2b4856717461f0c35f820d0462532ca5d80970805495e1848137056a470c2b087f507ae4f2465286d924ae53b4afa815300fa522475456d1ad9e59746e38ff196863fc456556cf95c2371c55156b1968642bc564565d95621a54b3f8aa0acab14dc271556d8fa2000c359956cac4b367455956119b3a2ac2afac0030fa21afc16b83ccab672b847d98aa2aadb065c1a9554d962a2edc54b554789420f64a76c795191e264c25088c1178637a4a9f525797461d04b1251c38ff2181c8f7941d0ad236bc3f8925723864c5a9e4c2b5233d470e29b85eaa33f1e544c68fad213f564456d501d88f2386a15ac137056a1b7c39a8ca50d7e083461d8797132622344cd898b170626346538d4f2be9266e5708aa3062e5b72201d0791a9e4e0215ac137056a329439a96d90d7e4fec1068239045a1e544c68ca70ad223fc6a78924856b04dc18486dd056a1fe4303960323de1dc43b995470bd60e3e37e9246856b0c2420187730ee204dc2b3855b0ac215a43ca898d13262f0c1c782b51336427c04b822b28862dd4a1f96610736135c2f5870902a60a2c80e509f80324e0c3e896610796135c0bc499b8e9a2b744ea8a550d1a4e0456b88ff1f8e1b2c0d581f104ae00948bf42b5861204dc20187710ee60e3c3ca898d0ace427c89a82b50fa25b7c5ba42b5a6721e544cb8821131a22fc65386e50b920e6c75a919f07024c7489e8383056a266a84fcadd0d1a3e7c55d438f8ab61e544c68ca70ad2159c2f68ba30c1e177c39e87092ace494c16688ff012e0bd4a1f9079071e353a4cdc33b20ba07d405d81831133104420982e1035a22621c7c795131a2fec00d954d123e232401b838e88070c2409b85670ad21fb43fa899b0806427c5ba92490456510a84fd66109ae1c12201c99b0f2a263445f83d72672100c84f8b750f8a470a84fc7d10e0e0e6c84f534189ee59528e1c795132e20844c6968b117e3ad48e1931d8d1a2b1a8e1c39d082641740ec80d30352054c2f4931d06fd266e5d185df1335467e1ec84039ef62b721c7d19f130104de09b838f0dc6121c2018b4d13fa290453e8ae5156e2d1c3a78695062e1e5c4c9899712f22f0c4108e530f0a386ca1384f50e2a14642a48901120620ec5cb83dd23e1100e1c781372386100a6a9c5690a6e532c2f582331aa5470e3ca898d2d6226e4a5094ae88072b845518adf0e9e1e5418b91c2871f100c09b86d92ada04dc9e4941d08061b646528569071e08e4a768d532b3e17ac29b8778871f1584250856726820e3a9e4c4030db204dc9e4956d969a2d1c57c92690ac22c6aa76c5ed189e53b29e4c4030db204dc65283090fea4f242b385610ad2128404b9341845a4d02a30c9a323b94f262019489195e0ff417f94bb045a082a250cae115a62b5c9348ade82d721cc0f04137861205ac3b996d708064f2437184a10ab63294a3085670ad2025ca9a86bf046604daa9ad1370dfa1824ab641378ace15a404b87730e9a1afc106925304621c24aa584d70bd202040f196110fce1e5c1e781d7131a264c0d48ca712f2034c07f81370d064ce42a0833f1596394c5505461802e006cad9416badae100c9e4816b2a6a54820b5cca5013a580435991370c1205ac2b385eb0ad21c04a3080969ddf3bbc3cb553586125b5c20193c90dc6128465287f507ae5974b678caf0e1a1acc30485672a6a15a46a985eb0f2e1c044c6820b1372477447f55358f2e26344cb89b9104247745708aa315760ecc7d944a18ee21374b68954b09413d063b88f40a7930c24b6b8403194a5b6436c954b0ace156c9e485692a6a1dccad98097045a1afc89b96df8dfa55b60b585eaaa6b15a418496d708063294b6c86d92a96159c2ad93c90fea0f5cb2e86b30f2a262c5c195352932025c380820b048a09c4abf933906b954d665783fd05fe) (ReplayFast.packedGroup 6 0x320c366832304c62a827c3c68d15c22acc7c38acaa0831a345708b1715ea2b2c72e83232081446e39091dd13461a34b45884aa1d32cb45808b3115b623c6390868d23ba268c4ce8e951d06512a174c1372ac61b6c1bb85c90ac25874a4a88f12cba2c0c5788b4105d22c4a478d495162e2d3c4fa8a75160e2cec57a8acb0d1a111c1918f95177656cc47889af0e5a13d42fd90e922355b46af18b4ead772c1c59d8d2115e93d4e7a98b40abdb27f453e8b4d2bda2cfab4bcb352d2e2cb2b5ccb4d0eae2d52b55c68d292a59749a2569196761d5c5a0561d93fa29f45a68b3f161657b657c8b5516361d5c16455b3a92a54344d18e952d224ca69948ac6ab035aec54e55718a221d2aab1c377289153ce5868bfd153d51267eb95e329e60d5cadb43778ab60dda381cdf30e06288a95dd4490fe13646ac08b408a9754ac3a78b4886ef04dc2a586d50dae0ddc5728b4d257615846c852bb8dae2adc36a8af9194a0c5c1278d9d116e22341328269041a012c35f8a9d2d7244da1bbc377026e152cab195ed026e1b5c95d556386ee04dc2a58ca52ac60d1c3fd87ed0ee6159c1fe95350d7e15a4b6a545595c22c5c5599465049e515436855638a9604dca69c6d7295f2cc48ef8adaa937558c56a540f8032534a95dcb31165e1c44ad98ada86ef15841bb52a9a8ce2d3a7d1cb431566526cb244377a81e04dc2a586d70daa0ddc6c8cb1b168e1a547d14377a81e04dc2a586d70daa17246c8837715e61a5495d4377aa5655c41bb8adf15464aa43888df312ee5b3a1bbd52b2ae25aac1bb8b15144637d4b0e437786ee52bab55c711295d55c65708b430d2a55c2b0ec7d90fb643fc7ec83f32c390dde34a8f49129a2f0c4dc895913663c6c1bb86f4a81f04dc2a586d70daa32942b096ab2c022c6c57c8ab716aa44dc23a824f2aae503c54e96b9ad622cd2b55c1370a961b5c36a8ca52c0244dcb5596b106b604dc36a86d7194a580489b96b12d721d5c38696d126962b4ab68c7570daa5ac436b96991ce32b5c5518a8908ea093c6b38e710da15ae65708b171566519454c824f07de503ab58c36b0b7a03cc0f3942cad57152c09b86d72be22cc4652960115b61c34b4cc7572695580635f823b04660aac26e94bb0ef65802b4bcb3106ae2cdaaa3c44715f5152e2b081370b92551c2a58ae513fa29f45a68b3f16162c6c34696970ff61fb43a682c915f21b6c6b88ab6ad2f2cfc5a68a7d13fa04dc2e48b550eae0b2457c86db1d450b262238e5d26762534392872305913a8ea478b548a97551c2a5838b2d2e52547518b411f564d2ab4bc1372bdb0d1c3fd94498fda522498b4ea38a9604dca2486db1ea60d5cab98af5088e3a8a7a9cb0d15f6111c7a95449a92a152c7d695ed2891152eaa381370a962cec5818add16265a5c1a383d707460ca47cd8aaf0db60da45788bef080311d454a810d08015a5e5898b3b026e2d04b2186db15e20ba623a8e591caa18e43ab8add14da28c44f6955907464d2c5b98d15174a1ca439389b1135e17ec6f988bf105e1b441748380ac872cecadbd5b715b9152eaa381370d1a590c36d83690a960d1c3fd8bef0fda1d343b983fd03564d14390923528ee599e56b933d15a551de390947713b2287452c8aeb01b60e8ca5bc3151c4951de39094b6a46b1c8456a947724694d165708b1728ca46bc54c4b77ab2224622a5c1372c861b6c34694952cba2c5c5a78a3914ea2c1c57a9465088e337cac88329123225344d78bbb11e239749a2872b0a961db45bb565d8e420d5c58694b715f5590e3469547026e1b842dc9643068e1fec3f6874d0ee60ff40e396030d1217b42a0965d15c24cbc8e28aa2acbb1a34ab88721209341243db5643a92a58be34696139fae57b61ab94daaa8f551c59a55b3955a28dc42b55719ae22acaaa3cadb2a8e2cb2ab6c0172bd9551e3468b3129db1c846a954b7a96e3a0aa6dcab3297f5644b335443aae22cb2a1ac8b51769445607b836b0b6e4452a07cd67021a5a5c49051af865246ba663c5bd19dd0816223834f069a034c1068cc6808b081402242c997f60b242b753fb87de2b52164c2c90ae54aee5528af315a64aec74653c9993a326a8a6caf30ec22bea7d5cfab16813fc6582876116191c0e45a8df30e053e8e5728af92d722ada4b0c8490f222f0c45d87039936511206dc3290d1a21243c88bbb1786112422086cb0d9a3bcc23c82571796036c5b343798e7e5aaa164c18f126109fe8208d80826f04dc13f82c916962b8c5a2870312c21b6457b856116a21c443a78695163232a423a894d1372256437a8b511e360de498f4703826e0b24381830892c304dc55a8b4b05922b8ca608b44859309fc652813715c62d2c16487350d7e30ec566839d229a1cd435f96d9045a4fecb1746df8dfe082a164c2c904fe329409b85670ad2258411686bf226e05fc38686d915ee158458c855b16122b8c18487d50b9211d45a88b4b14f228f44fc94bf23ba25e44d1890f19ba375469b8591037a399431e893512762e5c40b875b1a090b2609b964284ff1b7c130813715c62d2c18485c904fe0b24381d1c3166509fe09b8ff1167a1b7436f8ae316960c243b98fa30ace156c2b0856916122c644b0940d0e0608aca218b75287e028cb30839b05a60ca41ec84d71f6e1c242f584b1051608240a9827f06fe)) (q (ReplayFast.packedGroup 6 0x46be99c93e3134622a44258695158a34ac54b4fe3918222d45888ebf9b0e2a4a46ac36d21851b7e20082e90f521fc43f6902925760c1c58083fd038e073446a836904ba15a42b3809704661b7c35d48d5879e0dbc2b4856701fe025c11686bb0d7a44dcb6d84370352268c2f68fe2880315842008b1b167e1a3457288d516aa3e9494748d588022cfc5728ebf05d21fec3d385bd2dba2a72200c5611d7e48d48d78b1311aa2b741948c750801235656e83a3167629b44f68ebf0b9223543fd8b412d2255643ed934b1a2a26c44d787270e5217ec45f8815106e21a444d9357916a0ca476a884b070241ac15c825726ad235659d8ebf05d21ec456e95b7065231d41b68369152a2b1c5db88b511a946be91a8ebf05d246bc997949515ae1fec3f6874d267a2b4c2dc96df292946bea258ebf05d246bc3fd96ab2c5e4d162de94d2a35f512c91a8ebf05d246bc2de9448a35f1a349a28357235e0d1c3f6874d060e51dc0d583fca897584c75f85b905d2512c3fd94d32c5d512eb098ebf0b720ba4a24c7b106da0dac99a94490fda1d34a2556e187460c8cb214d878652361ab09cebf0b720ba4b0996a5163a5b7e3fd87a6ac271a3475f85b9246a0ba4b7087fb2dbe22f4b0956e185d21e9ab6fd3391096268c8ee8721169e2a649808acaa46b3afc1748ad516062c1cab9868d0e422c341d187fb0fda1ee43a689a3134a48d474a8df312f216e435486cb0f0610dc2358541096510062dc85bd08022bc2b6ec34707ae0ca4b6ac68d25715a9e3468eb6a35f2bec58e8a9f08ea46ba8c8ca9515e20f640868329232152be1ef964298e7420463983829d7f2cd4b538ebf06d252bab5ed1df16613afe59696a705d21eb45808adb16621c848ee89a31d2a3a0c6418aef041a16fc75f56a7965a2cc4b458ac52cbb1a3462f8b70acab368c551564b90964232b21c0e3218b4314846561d9e8a3e544d756019f4a3d12ad9c0c9032e03f2a69c36d0f594cfe7d88ab89f472f041a74eb18d1a3ac2702cb2d166e2ab499f8b2e85d3156c09bc2e9026e3e8c70294d30fee0de480287f11c661f2c2b387350006595498b819928e9534e09b8e051f460ba43fb9005194a2e8c16b90012575381609b82e91f461fdcad98e050c0e36bc92382db079a470c0cc95fa9c0b0ba409b8fa31c661fdc3f883070e9a1ecc2e496010db6158495d83fd039a57ec2f68e04892f23bc24b4e059c0a534c5964e05962e2bd45838b3b088e381472e5603957e2b1c6908abcac0356cc17481371f4638cc3fb87f1060e4aec1fe81cd266a57ec3078f2d0736540aafdc7f71c661f2c37e85eaab972b1c3878ac8ab87371c55055b385d204dc7d187f72ac7190495d55298c1a2e8c8be82d90f993e8e09b82e91f4654a43fe86071b5e0de43e58735000614b60cc819f1d5217ac2968686aa530ba409b8fa30ac2524636b94910daa1b5c65295291662519c381d52b165e1a5438189b12b8554a639a9600a19340141bc917c9f4704dc1748fa321921ff43038daf0f960b6c76083cd0e8e06640cf85eb0d0e1374b018552a1931584174813721921b6c5988b2d0f66172459b95278eae534e580945593d229a457782c916214cd65708b3b15964c367c28ab2a19352447d1c2e9026e47f48d6813705d22b8459d8fa30d1a1b6c2b090c915e947f63fe86071b5e1f2c8be85050a16572cb5e51ad965a2cdc56d87570d1a45067d28b72a1930ca45a78b1718ca54ac59887fd0c813e8e09b82e90dc243247d190e90ffa16e46d796a722f9446e16c834c9f472d3ca958fa2814b1c3c05250c9826e0ba432087fd219243a65968b37291a2ab2864cae116763f9634694da99eb0c5c6554cbf8dae045a1bbcfa90fb50ba609b82e90daa33d42b086d71fca0d1c3fd83d70fda1d341bb8ae515f22adc58d8475049e47f43684377826e0ba467a83771fca1fec65f92ba9ce3288c5e2926c997f04dc36a8561068e1fec3f683070e9a1b5c652877128aa32fc56993811ce2071c2de9398997f1b5c1a387fb0fda1dc486483070daa0ff4a9a81c70d7e08344cc870909ae154c34385ed197d432655d915b15413f961bb813705d21b5ca94813729a60ba24c4c98924e933d62b0855b026e0ba436b837729ea0ddc09b82e90dae1b54a4d8fd72da233d43ab8fe5022e2a8c569824f2bf5410634a8c649fcb2aec568903915422af44e88a1514a20e8c7f383df2696345423a89b1135e2e9439487270bf633746f9884b117e20cc2c882490d2e0e0c05f880e85d3156c1744f87978a2ed26dccbc514b535a61ec964a9713432458e42e98ac20ba2478d52715c90ba61bb933905d204dc47886db17122b9459f8ab7159e093c7f29282971304dc36d9643026e1b6c99a8f8717121fc43f683d70e9a46b25c4c7fb223523c617481370b9223c44fe8a7d169a2cfc5858af916362cd43fd8db9059123c61bb933905d204dc4788b3b16062b745788ac7162611d41d4931f167243a41a387fb29121fb43b983fd038e4e642de8a95021a35a2478c2e9026e0ddc820872111e22b5c56a8ad3088e2b6c986933a91e31a3447883a30e424ce44ee8a5d14422afc5748b710806268c5dd914122ba02ec0c1843b088a2e22820d04116624c363a6930ca35b3e1c390944b154646b455d544b87461c8434691dd1dbe268c74a8df31096) (q (ReplayFast.packedGroup 6 0x450a24fc5a1093d00be01e802ea50b02ac942553580f659e26c6c5af1b19337e23c8cde930b4a044c251a1803646829e0c2a927814fbe0d293eea85b430ca1653a580fe4e929cec24f2739001e199800684a71a6412951a38036468a9eac6472a691f263e493d4a84f1a54a13538380324e0aafdc3211b093f067cb8fc09e731dcc79c556b864655aaaafc589045d549e1ba955ea9e719148f754ef89d653baa12c64b2849482e275920aa51b070c9465259885a4962037c2db00dd537e5cb882f16ce094c40454bd815202ac20c53e38e6a1aea129c75b04a61b328fec75b00661b327f6c75916cd38561f38e148ecb1d9412b94828dbf02ecada4179a672212a07fc2e901fe05e47f685610dbd3fb63fe860723fa36bc3e58ec116ea06640cf87a70bd61a1c2dc84dd0aa51b7e07f81791fda1b7c2e482e90f664aec598952716594aee39a86b927c61aea36fc2e925761b7c7f68b3115b633b6588875719d94aee7f680ff02f20ba495d944b96622b6c3ab87350d7608345b989b11152353c56252bb9fda4aec596933915b6557c7c9906e9fdb4aec59b47038e6a30ec35d41798ac205e2306c3df16e63fb46f441798c1a512ca5e81ef297a0ba407f92bb02f21ff4a258b3729b608e438154db8ace2fa2a5ec0ff257605e43fe8b372a5646b45708b432c921a547d2544b81fe05e43fe8adb02f203fc3fe92bb166e54ac5b989b12672512a306c56101fe05e43fe8adb01fe05e43fe8b11257603fc0bc87fd2abe52f4306906ea97b2c7454f8b490d2a3adaa08cafd1b0e2a32995cb1d15ce2a7c75bc3291d6e361a949c23b0d7533b65b9860d936222d475f452d846e1aea0bcc0ff02f2181c8fe8daf0f960b6c760852d079905e695d80ff05d218343e587cf07361ea40bc83792192000c0cc8ea9299633b41b694de99db4ce41b7822d16021af421b94bc8dfb53cc568417981fe0ba43d387a90f961f3c16d85670ac23b4c3a38bd30a1e142c0bc809f090a3b041b583692525183607f82e90c1a183c37e800319e51bf695d82e9265633b437e9410a65703fc5d1860d0bda4aecafd952922fa51b456d94411f5a536c2a5946716e626c4487932b0ae15106a208b0cabf717b47d692bb26722b6c580955f1d6a30844d7890b20de15c454f80e315a1558e7c587daaa07038c54752bb81fe1fdcab180ff05d21fdc2b087a91c661fc418383d725760ff40e695fb0c1a183c3038f2d16ea0e6c67996ab06da540c99a56aba6722c445808ac5175a2a4a95dc0ff0fee4aeab17c33d2cfe229277dcefb15f903fe2b080feac272f14746535b9b3a2ada94fcd9d155945966958a929f47141435c481d903a3e8a89ac233253d345eabe84f712611b9e3738a5a975b038c5d644018b7e4d6a07fc40105d203fc68b8ae51636459489a8b552d722dcc4d888b52be3361c6ce8a9d156e16f445e519988162ada8b2cd17163603fc5728acf073a0c8c5858a41080244d41ec916516aa4a3c00389b1136e22a442588211d3e19ac403515d8b7a457268bc40101fe345c89a82e923322b9c570875707ca1f6c4d888b51be657c45518e4b849e392c6d1519985d2100407f8d17226a576caf88fd707be0ca42b485672c260f7c1d18b73269626c44db870d116a208435d9625082208cc8cc56138e9a1d5c84188b32c49576eaed952b16e64d2c4d8870d06524544a2455db9692576c6e9c3291ba557c611c8369253d56de2de836b0f6156b6071890f115235547f183429a2f56b407f84012672345c4ea8a5514322b9c55d83e52be14d1e35d9345841a386268bc3a326720ba42e48d17268a2b2c4e88a1514a22b443ab8f9b16e64d2c68a8aa113621c3439387290bf6212c35d8567105e1a5c34c822d268e24929a2c5c91a2e0e8c99c82e9195732acadb83df022e4d144e4c9c9141a2924af8d08d116a212c0179274ab6f57c49a28a9e9a2f0e8c4ee8a5d14422c3455f83d9160e1d5c68b908d269613ec45487292b8d56b607f91350801271634389c50bd544d617487fb0f4e16e41a387ed060e4aec1fe95350d721aeca7e9134a95f4ce457e8ad713c229845128ac1163a0e8c1ec9643211a2a3c45a85bd24da45761b687b0a0570f7cb7040ff81fe2cd267dc97f135d32ae071916b19f6457207fcadb1956100417480ff06d64e84b5e40ff995603fc17485c3117a5af2655cadb01fe100417483a3267227a45168a6916222b145778b3107b211d42b38be9205608342a28cab27c21e04a30547784aa2262a25cff31095512645a884b0d2a5842a0bc23317d14f8ea7e91afab0644d69298708a0570c8c1d18be9041a2fe465588ab1152505c4d1877f16dd1bf61b687a881ff03fc56d46df8b7e0dac3d640ff85d203fc36f88010f520da4b5e46df95b603fc1748f9d0dbe16fca6946df96022a4cb4585df874627a45168a69158a52bc59b41ef86d6430a07fcadb08020ba436f8b0103de268437e85df252a03fc1b696bc9fc7083481546fd9a22155429996be8bbf12ec25e91690a765afa0f7c40116021b7c17485bf0f4603fc2b4856725b24e84ad640ff87b20e8c8d780ff0ace15a47f19339079e0e041c1828b02a6177c3fa89fb0ee644d499c8fe307460e0c0a98b31023e0ba40eb809703de06842f586fd0d7608b48ef45df8fce1c2c38385df226e48d60d481c703d9) (ReplayFast.packedGroup 6 0x5bc34686950d2e1a6456e8adf201a2b945738ad514aa275450c8ae10eae1f644d889af115226e4655500d8c0e1ff439a87ca99570ecc5b78a071a5a434c27d9596944f1a348708b128d8716e4806416f8c8a190c315833302de181c3fe8daf0f960e6c16d8ec1079a067c3fe878f0d1a1a544e48a271956154c34585bd23ca459439a86c31685459634690e1967639645784cab93921ff46558735022e3c142344cabad2234644d8811711523c146394a279dc21cd458149c996821cd45a445df906e226c15c416f8b9218ac32286430d1a1a540b785df1e8a045c4e489b10dae3374ab08f45135e26e48ee870d0d7253f4af08b43162a1b0e72c8af28bbf177c58e8a45169e28045408b5515f634dc36189191372281a4e4d55916262bc482b87dc82df1a342e4862b0c8a177c19983cf0f1e190c32385b919563d1408b89b1135e1b6c45489b9117e272433986690ce2289c0b7839d1a562a741b6937082df0ea48ee870d0d721aec22d916908a6083411b822d09760d04040804101a605bc0d44a278d321a5c346878f06662cfcaac8a6d146227b459d8a270752148c84085f92b2d272645486db06663c14a939165139252bc58d49c9a1c20ea4ad689c8a2cb2cfc1d48c7299572d545a0839d0daa32aa703c6732569100601791d082f304dc10186450c561004573833315c21d5c3ec81791361100609b82030c8a190c31591650ffa181c3e587cf05b60e6c1998ec1079a067c0d193470802154c34585bd1c0e47961918b1d162e2a3c3ab8d2b188a3462200d347064630843c88eb5114a22ec4d784012d3e549c8f2962488030c8c20093052a4e47946b7534795fa2c3458383df0eae1f8c4d889b7116a37cc41090b1154e4d1c64d8ae8a68f1004a084fbb90d63ad443689af1a6e3eea8b2c1370406191431591649c0f0c8c750847528ca381c57d51658646459458e8f8b1e894c166958a9ea2cb0c8c8b283a910d6308475a886d133a22944d78d3723ba1c347dd961d169e1c845a086d5268d3eee7a28afa98e734ac54a45df864629744ee8b0d16160e7431483df26863d1427d89af137222fc6394203826e080c56d85df162126ae39a93e324a61c1a2efc9ab0d2a1a347dd85dea1874aec5974fbb86663e7459b8b2d0dae512c59745df86663e74580862b0bbe074c5988fbb166d177e3c78333166a177c54949ab8cae19544d5868d0d2a1fdca878b2d165e1cd43b994a70fdd26ae58086570caa18ac56d8b110b9226aca878b350d2a1a343c78b2d165e1dcc7c1d6bd06da0f6486190831f062bba4d5cb35162228b459889e914d22a4c36185fb135543869ac8a9c9c6b350454f4c09802e006c982420395b6080c60441d38b7e014c36d8f6b0cc2074c0e48efc98132cdc8708b30840704dc5808c090c56195cb138b110b92080c1ce8b350fee40a477496792dba11d471a874d0e9e1fbcaf98735294e0ff2b6ecf9b154959e655994652d6d59be00b801b003224a2101cb350fee2cc4b37839d1f3629344e68a1104062abab37cf05165a2bbca2a83d9088e34dc6ef8919124217b4650882125c21aa2b13c137160218ac5888a9326b30e746d54ee986da3ba2982c01913013e9e70c833d042e3e9a8efc74f16094596b0e8b5498132b6c3158b011812459458883231d6a2cc448c8d3715de430c1b691dea2cb0c8c6108b31165a26745b84f3b8a161552604c3a3064630844529164926b2a0c36385908da7038c6aa9305068104deb3c80ff026e0ccc3698607126a1a3434a8b3d168a1cd49f18567248e3ceca524935acf21b4c30380ff15c60c8c49a8b3d169630245a28735248e2d4c870cf950eae4d62604cb4b15c61b943a791c310962d4c4d88b72926b59e436986070f6603fc571839d06462c645848a7913f217245a58935168a43845a994f30ff21d343b987710592416457b81ab2c4e07c49818a9b01c634ac45588ad194e409c5dc8bc310be23349a096ab0d9647f44988c0901bd4c0e2dd81e50d0943865a583332cdd24d65a5860715c61b9438791c326060f7c5a946d381fe1b4c49a8b50934f116c040493581fe2b8c58c8b09147a29e44fc85c916961b0c07285fb134e281a361c6990d2e1a548708729062a43544d189a5133a33744bc8c1d0d8616442c6906b2d3224d2835c5290a361e2249ac1bd0c7a24d449d8865102e41ac1ed8de88d871b0c68250e1873a0c8cb7285f92b2e5b7487088a4adcb0e741918d2d134626744878cdd183a410c4078867112e56d483581650372163ab6ec39d0646565c40a882f114a22a443488931012307466a89a32b6a41ac82592412db95b862fd8570ab2f20bc40480dd06791b4e07f8b0915c62d441918b191d6a24644248bc30f2221ec610899d10960e7451e8a7913f20ccc2e487b918de281c38684fb2dc25524869940b102a20bc434889314c6565cb6e84790a524904369906b2ad607ecada56dd873a1ee463784fb06465b740dc96e387ba37a2acbc3231d6a24643c8887b0b1e41acacb56e181fe2d2ab6ec63d126a24ec5cb881707b64202703c7571c0d5b6e0728570ad571c9410f8bf0acf303fc599564996a24aec59e535787de4d5ab21c3b32c854a5e86a92969b1b1ff46c64bad86422eb27cbc55b1f2d50de1af8115022650da9b1d28126c532162948c84a4774a0491d5143815a))))) (q (q (q (ReplayFast.packedGroup 6 0x56e4aec55b7878638e4001873f0e8205c49ba8c7722a60a8c20281d5013e3aa2ad6c7352b7253b635f80a30d7501ce0398b10983f473c4ce45e397ea0c947cc4073960201cc3c9817929da178c5628feb166e2cc459a83b314d228b44f48f410eb61d645b789a3133a22a445a83211abe308419e883f0d2e1a6460f45e38e9a39dcad68b4f2a561cd42f155ad9cee1d3434f874f0eae152c4e485e38bc61c1438394fd05420aa45d345e38e6a39dc36a93e30d72116c2f193c72c8d53b6a7689b1134601cc562879302f233c459b8e77166a2dbc7a08b30ab1f4584156558d87c20c3c20b54ed958a53b46f994fb166e29a44f488b519be2162a7dc47729f553b6562879302f201cc73b8b3516621e4c0bc807316023d04a76953193b62ab27a0c70d0e222cbc26f8f412a4f401ca8754ed876637cc47686d72a4e0db446a8aef08ea3d243688b2f048a137c168804929da10dc2495527876656b454954ed9152386410686bca9a70f848bf44018642100498254af8cae0fec3f8549b864234aaa2ac6952359453eae88292a00b542c79f4e778fee40141bcc379278d01ce5628b2d00e62cdc72d89b107ca41ba72dc68d235930be6338c2f19851f7e8a787de90b30c841f2943680e701cc59647879be6160a039cac500e61e4c0bc87f71d9a3fec38685c916023eb43fb87d50f662c444f48a2d14d22cc451b8b2f0592515442c8aad062e396c8a5893f19420c941938bf712ae25d470d8f550f0e11e423b84e91ced21665888a6913d209847828a93064204346108eb517764c7c49f88a510b2246422484792d5633f4829858ea9231d3ca25c30f0f09512601f803b007a460a766cecd0f9501ce56280731669401e1fd935680e701cc59644df89be05dc803535782ea52acaff4073a6ae2cc439080730e423a5434686a91906243c5168a6910960cd419396e12485510e2df93a18db6534a9abcb0326ae2c1a26fc773054e3ce426f870aa6e313743b8935997ce532a08cc3f902314d5e3469347a3ca2dc29a1c8b519ba357c93a835f2b1e1632995c7dd0fb20f5c98ac74d1ecd4c1619083e52c9547964d191ad8642212a89dc321266d3eee26f82a9012d291eb528b128c4f0454ac6420381fe1914323820315762b9c313862b15ae2b843ab87d91362337469b8ad30daa16e445a8dbd15120dacadb8673256a291c029878f1546093c8e84a479be64e84b2a462781fe19145738ad515ae18ac56e868d0bbe181c3fe87cb15c21f3c386875722fa0f948e2933d0a1e142c3138aa315a611ac98a45dfa92a2b92101ca470406177c75fc7fd2191177e89d80ff0c563afc3228f45135e22fc4dc89b1116a1e3c32186472a4e3eec8d68a6113c22c6c9fa8c6f23ba0e8c503908105be17e42ef8380a35b18ac3228f451362337445a86950c8634dc8d693052be218ac7a291e5135d4c1636a86d7288947964dc91dd0e1a58b28d6caf3168e1b54aed513b81fe18acb008ebea19b1b5c8a84fbb96165044a4d85bd1f071b5c45e4ebf81fe191475f49a18b72268275fcfd71a330da436b93a08407291c07f86450c56080c30387fd0b263eb468c952b2a4e3e943f14d199f5a1ff45a7946328ce3c14995420381fe191468c862b0b92080c3c7868d167e2d0453689ed074618a49a183df1e8a17e42fd89b1135e26e445f9081105e218c4499356840703fc322862b040658045aa94ed1681346607f86450c562bf45868b0307be346430387fd0f962c1c38687571902189c89d89b108ea2a9c45a8ae91e0a504268cc0ff0c8a33b6ac28b0c948f03fc32286430c8e18ac4e88a51157e41e456882df07be291c3c786950d324c74564900d159e2b2c81c83a30c524d0c68c87290bf217ec4d7882f117e224c8664a4781fe1914568862b2c01290e45983608cdb08e489a82f68c831cd461d960b0e050bde144828505ee097a0bcc1791665074e6f98a2282f32b6c0bc86950d1a1e3c07f862b016a074c5628641165a52443818b492aba26c452194488c8303fc523862b0d2a1e3ca938b37165e2cd47a29083135d074e56281d30fee19048648fac83a703fc32b86550c562c447bc86950f1e2cbca878b3507b21dcc8418f8311663afa0bccadb016a2c0433680ff0c5605e40e98ac1163a2c5caad89b1116a36745548a432359074e05a8b010cda03fc31581d3166e51ec1948df883a702d407f8b010cda18ac1018b3719da0ca40e98fba94870da407f8a43292208e489a825f05020b4c1a64203969e3e94aad41798cda03fc3158801158a05e4101836b03a616fc7eb87b10daa510ca47466d8cda1fdc58887b30b9227a45348ac5166219048648329146e2cb4164953115de3c261b48f08a2cb378454a50e197962e526f0cdbd14c7379c6c3466d81fe18ac336481d97f626e440e466d966a19b458883292c563a82336c66d2d791b4e8ad8aa88cdb2c445628c5b0b7e3784549420396220ca47dd4179952637845884137a25235fc26440b582de04dc0bc864516a602d45718323161218ac1ce82030d1a1a5434b8699167a2d1487087b30c0e1cd4b2485670f963d643368671022e298c25d890f1152014c3698a9aa1c32d4c1ef839d064628f453c89f916a24d0c3148f4509f617ec4d889af115226e445f90812b2d080eb0e8b5282f32ccc0b7c1370c56080c32281790f1e) (ReplayFast.packedGroup 6 0x284c31184d300e63b34a9b84cf02e217a41ea8393053a0a8c04080190a9a0c721eac5670736536c1ea95792bb601fc85e54db9a3208cca6d8ca50d7e1c34b0494d52dea1ee2267c5eb22c20e64a7e82a3040e006435f84cf0e9154de49c8929130624f4a18c4752c91284e0398a130c12552c89b9536942715a42b38a1302e217a489b95e6942701cc73b856708c2134c76685eb09ba154c50983d72862084c20282a7294e52ecb4d820b226e08b40cf86830b7a5c02b7cc9f70825284ea55965f22c20e643808ba68cef1af416c86b889a701cc76681750b9219dc67695ed142628cc7d68f532a565bd4a5c87b7073617b42b4961527d6134c03e8097072a0e5c10383d70c061f6c4d88e9510960c8499456f5933a30dc13a53ef82ea5be4b0a4a138cee027c04e877b00e63b349ab8a1326e7159c0ba8569293252d47dd93c1072d3c96190922a8cef01cc766817527de3c949b9867707ae071cb7d835b2a561f6c4d889af1be626e4a9e96fd29324facb7a84ff236519de0ba8569023e075c33b961527d653f42698505012e3f841cc537380e63b349f7809f013a1dec0ba856726e609749ab83d7296a5c061ad82a9207a1c1c1cb820b0e1a0e6c10691990f725bfe4d1899d115230dc3ed8e192071466658d8af923322a729b9c5670dae2fa411694b49e4b01cc76693ef02ea4dccb7d835b2a563c941eb81c70fb626c44d78df3137254f4b7e96f929315bf62f686092a9634b43dd856901fa54fc1cd823b06a53c960ba8569023e075c0f185670732458404b954b0102081cb0a85051e495bee36b96f52a9608dca6d56f582ea58549f594fd1f454dce04f809d0ef639dcb7a81e3226e4dcc04053ef813e01cc2de81e52dea5bdc02c96fb2d9207441b5814927de15a408056fb80e616f4aeac1e502ea075c8b0954b2baa5be634184ff27d55bde1b68f46adeb027c04e877b1cee154c34186092a9644dc9b94ecd8ffa181c6d78ecd078e4f1c2858bd30d0e1a04b0a85bd03d13d461c58f5116753a3e5858e8f157d5bce5a7872116814dbe9b78ad0ade34d3c56356ef80fa01ec3a556ed93e228d45388b98add727b45188a6d17315ba612780232dcf1d5c6fb4e01959e0c845678e0115395b9645a929fa53e2b6a9add35b15c95a6eb4d8396a29b2bc48a68093154934a65458a971a522a52b67c3b317d9590e19096428a0f12ec25c85070aa954e6a9c96ceadc3589457056dd9546024c56e56bd86d63362b52cadb16022a4c562839d1a555a8636d969f86da3362b3cc6d706d219b2b39cdc105a101ce2b08072acab2d1c5679633156d592e5968b2f16022cc487d8aeeac930f94a8b5647aa5610ac4d88df31971545ea8b8da0ac5b1c3c6e3562ba9a254ac7d6842b135e58ac01289b710420f94b3289b312f226c44548e95288e1c3cae18dc70d563d341908cfd1422490ab15c093156158161f28d5d1589572eae58aca97470c84562460fac662d0a296c60f1746000c29655f39c3e556aaeec2fb050d576e16d83d4aba3169ca6cc6db0f4d51267fd8ecca7f30f946fbcdf70fb548de7228392840b1a341024e779cee48da9dbc171226d48de39b84d72996578273bc7372ced01ce0398b109b3308e4a364c2f87ae0a2c956496d921e212c2b7832d065648da039cc2f1cee25b43c9817900e64fe4a6c8b3107163eb46cc4f51955e2cfcb028b389b3328dc8e28aac985f01cc5808d99185e4f5a6ccc07306d239dc4b6879302f23eb4617946d069e08d4aed95eb00fa05d406695b303d63bf4596820515dd30be73b896d0f2605e403993f929b20e2c7d683750b920e6c95084e7165a30bc4f48a2d166228dc5978b35266e349c9db8edf065a0cac22095d117d530be130833316622cbc3a78c2f289229a459a87b91dbe3d442fd8d9913460c544a68441109620cc7799529865a203aa6cc3c30fee1f343e78ed3174654a416792dd0c054fe64b693f92d2d50aea158b4ca7f325b49fc80730f2605e41e193d729b14fe64b6969700e639dc4b693f929b343a459854d1a4222d029fcc79302f20f0c1b4946d069e08d45d195db2bd638e428295b30a161e4c0bc81750ace52ec2f3944329b139de3c981791cee137c9b895269e57137c00c8b9d26ad39de3c9817900e625b473b9697055200741e192ad27ae0e5c0b88b750c065454b504e778f2605e403994d107863cac4f9834d06d639da795d3f9047e0b64a8a8f2aa7f30f0c1b48235069e2e8caee8e77ab6631dc2b394bb2ce5278e3a795b892db1e4c0bc807313c625b473b8d190ad257fc11996270daa329435f870d27f20dac5988a37152651ec08695f2ac3b01f4b0e53f984660d341cd8b31146e2cd49fc8aacac4f1aec35e850f25a6587603d8748abff15a42b38023127225eca898906abe753944a98df310da25dc2c8946508ea371c552496d89be159c68c856904ba25b4af8c2330fad576e950808102e257aaa73c475174a53824f1d4e70f2605e40398e771a32278caeccb55169e2d2455c94eb0a9656e6a6493c99296371a4f1d3c91a320f944f153c990020dac3d78b372a562cbc577869507ca4f22a73c0730f2605e481e94e693c72cdca3d8a9313c641baadbc36b21934a84951834f047603cc04047af8daa1eba81ec233055240f439c873726e939de86483c31cee56b4adb87c30c1e)) (q (ReplayFast.packedGroup 6 0x11242fd88ab115a2ee44bc885f2d5639948294c4d80e600bc2328203063a0a9c0bb8f0d124b291c676847d13060f945d696f088cb0c7404e80a102ee00bc039846509b23a8ca3483e50bba334233fc9ed146229b42008ac68bbb0a9c1c985690ace02648b78f5b1ecd13662dc86db00a645741b692af0cfe4ad2232c17700e600bc3fe86071d9a1f3c3e594491e0a18ac1cd870d08ca2d045688ead15711196b159440863b05dc0178073124a080c676831d0db60974751946913060f945238c4d29e20e2ca9589b32a3a25e498095c2863b01cc0178925040605dc2dc8e310c4611948d086430a9e15a418e94cd09b20e541c98d4b053a552c34144d987163eb41cd93f70d0617b426c8b5522762b4226cd52b08fa0f9452b447d87ca177218ec54f08fa136418e44658b72027c32381750ad2047c0eb87a70cf619fc2f593eb1d4a1192718c073005e2494101817726ae468426e85690ace533477894ab1c624a92492c177005e01cc12f892504ba3a8ca3483e5189a33467d6838b2a5653c44d889b32a3a212c4bc83212b8531362b494cf1de20aa48b7820a924b01cc2dc93a084bf1ff476694491e0a190c32390792802006400b8924840716e43fe86070f9e0f1c9e38551227105de039802f0daa0de48b081770ad23d4a0bbd16102ee01cc1bc802f0daa097c12e8cd1040615a4626425f82ee01cc1bc825ea2c34584667c569013a02842b3809904b208b46675161805e01cc0bb83790daa097c668820329964584116961d229a1af4780845b04da02028b0cdfd29954536b0e95da99a31b542dc864702ea15a408f81d70f4e19ec33f93eb2c2a116c232d6a90965097e9ab82030c8611920bbc07306f200bc36a85b904be48149db8cd11ea605dc8b0914d07313d4ea1482a307260e648b781712bb61aea668c0a1054e3d4c18293c119a250a29e0d3c11de150a67e5845301314f068b78ccea76f4edc81443798c0e0de29dbc25d0daa16e43fe9205276e190c2b48c4d08cb1374494860908ca552a626d42928623134229845b0d6e4f0404d4c4d989a1af2a18cc4d0d7550a6a1486bd0d725874abc542988a6116c04d916f0d764f061368748a2df26648b753b78036006483c9401002e416c011932987ca0c8495fc24f2dcd481632393572ba9097e36a80730b72014c1b6825f013a15a4091948484bf0b4412f822d1e020b4c144514d8546583281ec32118c940365898af12b5e2aba7dbc395072605c40bb8e450c053bde77b87dc9ea70a9c76b4e3182e2576a664c2d925a530c60ba85692c2a4fac7dd8706924b416c00d8924983f2c6c5858b3f267a2be2492d633127117a677d8e8a8bcf2c3458e8e3115a1177658d8b0b159e2eb454e45db8c0a1824aa585690bd1133e2b482a30ace02621ead3f52cde49dc205905a84074c4c9fa8c09280249dc9809078805f01cc3c9802f02df05bc101402f80e60f5432386430c56172401785ed0bba181c26791a119da57b461895f307365a6a267c073005e181caa583d50c1218142ed85dd0c8e190c315869f08ca518c267892525425a6c00b4465854244dc384402f80e60f5432186470c5600bc2329463199246841c58c1f0736179cb4d4cc987aa18ac2329463005e01cc3fe87cf07360f0c5138cc91ea626c42154f539b863a546f9953f08d235bc87d8aeb1b562a2a513c5bd237e19ce37087a688cb0f54315802f00e6134c2e48ced2bda30c45138a472ab626c466e8dbd13060dac2de86470ace119467786710ce61eb495a86e104f651b4951839b1f6e1c3460f4c31963a2bec5a78b411a6e4afc7414a27aab626c474a93290642289c42544d38ffa5122267c4cf2ab6134c61889b1136e13ec9bc87b5115222d4410832107ca41b493a8e1903e6104cb328c1b25ca088c0c593fc9c632eb454f4e07914a386260fd55b136226bc66e89b90f725582017c07306f20f54323862b183e015c01794632a5610ac4d88df31c0e59e4a238a231cb25512703d463085626bc4dc94b11b86134c61893790f6a35bc78d8468986310ac4d889af1be626e4a27402f9cee00bc81e965f2976101260fc07306f20f54323862b0b7a307cb7b805928c6133c2159447186233bc1b58e06986326bc4dc89b11be654fcaa4906d15610de63fe83790f9d307e03983d50c8e403473b95b7005f159c2b485e70bca00bc5f3821329552d7ea1486f294272d246188ad093072a641ab8a949253159c2b495e7276e17aa492c4cf00e617b430286092a9617a42698e31163a2bec5a79459169117a611d92d289a72d7c13a44cf96362d5457c9431168d00be492897b1252008c17a80371306232449e875708ea0f94982802f1d950f5626980731d9a17241ea8ced2bda17a41c58f532dea52e41cd856907ca51bca7889b1099e4f5c8a694d1088e48122f4c5c919da57b42b38569299a0aa45098213080a1c2c9e085e92d35284e2b4856729563d9c77885e90e9a0e6caf3870d1426307c3dc4a13963a2bec99e8b4087ab134c03983d52a96284c20294bb0462514a5afc9b1135e37cc4dc8b5e942701cc1ea95652a950f560398ecd1426134c2b483d507ae133c2029453046608b4a91952b2caa51bc3ed951d13621c4445a89f1146a29c42008ac8a8df54aca3787da899f159c49c89290046260c49e854b29cd0f562b384830ad2) (q (ReplayFast.packedGroup 6 0x400611d9000a2df1c348a8516b962239745965169a1aa274c9b34b5f8d2a1d3c3888b5f1e91458658b8d871531442e6ce8d872d0e2ad285dc059028d41b600180810fa20b5c35d5053873652e2816ced322154036b0d898c9f8b45d43e74fbb8e1e4562422c845137d3ede8b485069f470ecc7924f538766491419090ba9ea316dcb7b4f4387c645fc8c14f0d87b24e02776d6731f8a577276ed48907fa32bc9874ecd9372508a4cfc99f11653ab685f8d869d5316cc62d4ea58e423b72747cb2d0e422cc273bd1dd248a2aea71ac5b7237d0efe1b483be9c635b944d14e1f8b665362608c6d5182111865f48fcb047a01fc2304d9f8ffa1e9a694cae115462b7c57294131575334656a8ad315ba3d2c56f45e78bce2b1a0f5d57b03d5332645a8d5c989b387c3ec4c31ab1e0e6260fc5bd2ded19a633286690f4d2eb65638a1f9626296c54a49c5963a2b4452d8a9e823304645834925888e3504545467f969e371c55c46059c6a2c322f3cb03068e31ca2f0c07d1e85177683687da8bb71a3c3a8837889b30a741cb44d39f662ae21eac7510e1e1a3c1bcc6f32bbe1f6a1a3c321158d04663a88b0481ff40b459b407380e605c400186b90fa2028e22d93c680e717ac75485011f4500be01780730c8a03fc1a383fb0ff61fb45ef874d1d9a04642dc87a70f561b5436d82310a9e1dc434086890e86182405181e9028a12d2118c3fb07f22e7400d956d002e4c4c82d802302df1a3439091c4823301cc017864501fe3b340b787fb0fda1d341a383fb0ac2289c11881190ee214dc2998fad0716271460f85ed0c0a1824aa596bb0ad24b4c106823506f23a546f986ab20190de64bb89a31b8e3514558425f87163eb43e08d9f1ea104661fd83f92cde2e7408c801b2ada005c98993f500461c8499e42318c8a1fb43a683fb07ae05dc3b885370a660e2c4e28c1f0bda580c92289a3121e08c42b880e31a5108c677d8e8e82df05bc01780730c8a03fc1a383fb07f21fec3f685610406015cb3c83d50a6e14cc2ed89c484070dac5f7416f80e600bc32280ff1d9a0d1c1fd87fb0fda15840b785bd02ee1dc429b8533138a552c2b394cb0bc23434118829d0d7e45341cb417787f60fe41eb907902324c4c9fa8bad24ed05be3228ecd068e0fe43fd87ed0f4e1b5c12e816f0a661a04aa594cb046209b20b7c3fb07f20f5c83c8b9d0036005c989905b0bba008a017c56100e61e4c017816e82eb260c54e402f80e605d40bb820306f200bc12f82432bb25344a95846586ae024c559425f8ffa181c1e187ce805f00bc0ba81770406097c1bcc07309a611941bc84d925421d2c03d8eed1991136630284d72c2a084c20282ff0e15119673b83790e72552c9ba82a70e0258542024379a94e5454b3a84052a9615a47dd9614840705dc0ba82031f6e0e6c1e192a11d460de4a5c899d186e09d4aec43799d4615a41bc870d08ca2d3c5a08ab90d1a47143a68f670ace24f2232c3e50f7226742b38c37299a4c543ed43798ad259dca67420382ee05d4017820304bd0c769778b4284bf1b542b4807306f257fc1199626848753545aa42039cee597a0bbc17500e600bc2dc8c5a82eb00bc039817707ae05d410184d908ca090c68b831d28d1090e3fe86070f9e097c1e2824328a652ea232c073005e05dc10184d902ea0f5c2698ced1a2e51a42f3892508ca40e45b78321134622d4425868d0cfd249638694a68bcf51a41eb8405013e1dec9b985ed2a960a8423e84650f6e40e44d189a906423a4c1d9890f115222d44108a1f067600ec2b7867f2cca0cd223ec70d0e0d080e0ba817707ae00bc03985c9040611f4626892529660ecc9a7417582ee0f5c039802f0b721b541bc85e71a2e24a40ba8c3129e217b44d889af2a3a334445a89b9080a028417f8e310f720e6c96e94290042514c242969b046205c4040855108b612ca718d3790e2227c451a8a71080124a65a78ad1157217761d98317049e26220bac3d702ea529c386913702e25a6c1cd87b9134626744548c3729761f6ca299345207105d673b83d7080a097404f864702ea159c3bd85dd0e1a1ce4aa5892926be52d4380839b04161ee410696fe9a2f2d545678ab72d720c841278df68bcf01cc1bc802f02ee0f5c2dc85c909b211f42f38c4d186217b46688ccf0809334632381c727dd31365868b1d15a22a7c5d6c3b3175930c6a78926b135d179e6678e770b9201cc0bb83d706f200bc26c847d080a027c32381750ace1dec2ee870d0e72552cb0a94b526be1c04116839b041609142f387b91346267445a8c370fb649d481c45ddaa2a552c618447d963627f45aa8a7d159e2a7423e8a5b07620ebc4598bfb1a2e560226cc5b900a60db4b6484050142136218ec38b2a560c74232c7db135e26cc4dc89790f720eccae18aca863b2cfc5a68acf0fbe2ada0bbc02f00e605dc18e846504063134751946913060f9452385dd071654aca7889b11366547445a897914b6570a626c17700e600bc232820319da0c7416f84870b9209846688a47189a3eb4718898307ca0434a7889b1135e243c45a8cdd109600946338a5b25e249042c890f1065629449848b669c632b3c13a8d4b86423e2a626c17708ca01cc01782030b92121c6768261189a334658e8a0115022d3c5a08b5515a22a7c39083b3064245ac5fe949b1b56) (ReplayFast.packedGroup 6 0x1cc5a587f916a21a542b4926f2062268c6f9884b29920c8455a8acd0ace0264115959e99d7268caa444cf8ab601cc3fc84cf199f4f3480e96b30f2a26345fd8c67199e29c45a1939115bd333e3ca898b19aa264c5e18979131a26e434a94471e921c443a78783181e450a267c0730ff2133c58b8b1516361e644c689b92061133e2ad80730ff2407493786450e9a414c870879913163354a9b898d17f6319c5c18993178625e465382df199e133c5388b4315920c846af8e8519fa53ec7798d0501ba203c84f917f107e1c9c7328cea899f1e644c6897f099e0c849bc50e1a97608ccacf4ccf80e61fe4322855b24de1d3480e9053199e5202829d4e70f2a26344dc90e120a64e1a870c795131a2fec633898b19aa2e0c4c98bc319423eb453e8b47169a2cfc978935721f653ec6078d7f21c21524480890524fe451a937c3f900e619143fa4e4996c21a5c34c909f01163922267c4cf1e6540c678d84cf8736133a80ec9dd16162c1458387110f2e49a43a7898d132645644dc8bc3203a450a039c55b005e01ca4d5cb0b15aa2c1c55383a322021ef64e987bc86ff550c301403195fa2b5477d803128210a06191839d06fd05e61b3828080e715842ad935900e605e2381d0d529c64a5a039c07326b25b5a33ac75b2d01194e1948f7a80e7194c381935900e619063b896be80e72c44381865326b2156c03982e90cea1cd432093e325761ae499c820d086e114c3cc950f131a2fec6538b010ade17b478f839b0ad20cec04b822d24dd19d64d5935920621f542e48674a063156c3ca899317861d344ee8a5d14422b54581868d0d9611e429649aba6b21c0c039865320620ba44d585c90faa4d6433ac79513162e0c56d96b526fe0ca433a439f86520d7c0898811213e21a40b2839eaa3b4ce4b5253598e064d643b880732a4d4d6632993a30e06547426e9358aa3b01cca87509f906620bc407951d02264492381c70316653d0635e823329951c0e598855b0e061e547a0898d15b62fec580909f2d66319c53893909e832c442ad870316022cbc3ca898d17f6319c4c98bc312f226e43a78e1b24d211e459a8f412b87450c3c155af85960ab2381c7031665563e11c957986ce0d32aa5c32916c11c0e3818b30a89f513c2c84703965e1c0c84fc795131a1a5484f47038e062c4246bc8d7110548fe18a87150f091c0eaa587030ab633dc3ce898d13262f0c4c58cd5132a217c1e18a69146e53e4ad0869529f6303c012823916da27cc1a680d306ce48fc5495565a16a319c3c2878323da20c2aa5d2b315891c0e2ad85c90e062c02a9bc03f0076164451255238e2a0c4c3c2551d907620240899240aa2b0f6456f54e7807e00ec6ed8a24a9b7083406989f2a9b3111c68054d595ee111c59e4c5398a62c02039c55b005e01ca9e6c9e114c22c6c9e68ad6a8df2b4c87d8adc80e701cc2b08b1080e72ccc2ad807328de2c0459a8b310f2a26345fd8c6714d24e4456d54cf95b64bac597546f80e6194c1fc93f28e071c0c59854699bb6513e1ac86ce96f321fc11047038f2a262c66a8993178626344ac8ca11f5a2cb459790fb16f101ce039944f0b12156c0bc865305d22b6c3ca898d1326262c6538bc3170651a438193e31f9e2b12a34cb3115b629a44f48b2f28de386aa27d0310b12156c039817905be1f542e4937f8f2a262c66a90f1131a2fec6338b8313262f0c5348adb165a51bc346858d1bb6303cb57407396664dfc329944f06021d348188b3107f24ab426f8653165e1e544c989791786262c66a90f1131a2fec63380a10d2a303c654869529f62b149ed8eb500e60c941938aad001e371c72989090e261522a27c3f90fe94dfe81884df0b924dfc3a68b2f1f5a1e544c98bc319361e544c58cd513262f0c4c6895919423eb45988b7916594dfe1fc86530fe914b63ce899313162f0c5c194fb26fd01ce36c852d00e550c623b847928610e7e1cf841105660dfa32bd66510622e5c1cf84108cab0e7c5cb46538cae1954329950ea8931d6c7e34627931a262c75a8cd50d321634313858e92d7203c4b553af8e6a582c9f14653a89e51243298b110ab618ac32982df275e137c0bc8795131633545349469170626345fd8c6728df00fcb6154498ab618ac32993af09be05e4a248794a8d3275456b858d0b1e044c08a917f0d320cac5b0544fa75e137c329855b02f20b7c3158afd15aa29744ee83d906521e744c58b831eda0d7c12a8113022a45fc675544993163354b1c53af8ab600bc599865316222cbc9d78b30a88f564457050e1981e11dc87054419d762b6a9d7d0310f2a26345fd898b19aa18ac2c7858d18ce29a44c98bc3275d50c65e5858ea75f4ebc5ca4b799ada11046bf8a37181e04dc7dd8b790a9150a657a8d3f167540b63e7902d0f95508e57e8b071e922ba2a09c32120b94fbe2b88b00a7831c3400a53b7854a1c2a885d10b15c5496e029925aa7470fec3fa502594a240945265381956e1c845595375943e2b1a9b9c72114bd4d7e03793a2a6af32e459f50738db241ca9a7cb471eaa2d324e3c79d131a328400a8b2c85370fe414d44cf899e271a5f0c6f317c252e298ad66122fa4e8a987c70f1661287e63a8a1ea6131d3c59d52f1969a2cfc3a78fbaa5a72b245658f1b159d49ae8039058a40b262c5c18d86a3432b4c56e8e5d15ad)))) (q (q (ReplayFast.packedGroup 6 0x27ec1cf817900e6191409b85611632156c58487ed0fe21dcc82c83fb071e2b8c17480b516a22b3417c959a82f31584039839f0ff2133c5a8959b0c8a0ba40bc905915c60ca41ec855b161204dc58c80b5159a0be484185671166361c8858a9b296a08ac1a6901903465b2a17cc1ab07462d2c3a684df167a52dc17c44dfa7aa454217ccb4b14f228f44fc8b3d0e42036a0bcc39f00e61fe42678ae306520f645a8855b169604dc322809d0ee61fd48418caf05f222cc46688eb22022ad4174856115c62c2458c80b51b0e2b3454d910b02f23b7411c804900a653546028af6899f0e7c09b84df24d50e7e09b80730c8a1e2498c81370f120e7c3e984cf0ac2156c5838a75147227d458b8ae107b20ca472447d3826e1e243e98b4d073f04dc3c485610fa6133c2ad85c9073d133e26787d380e61914303901d0fe21f4c1fe838f80e6181ca79838f29311f4e7fd938d0fa51e2609b878913f74dc4050809f07fa27ea667c01b281d302618a82c30f0914b68f6852d22b11e262ad80730ff204dc267878915c22d345838a75147227d41ec83290ac2392458b47898b92156c03987f9099e15841cfc6e50faa0e7c7428c0906521e22604c797132e20844c58b83131a22fc60483a307b245a475c8d8501220e041c181fb017e2262604ce850f13275450c8a55071a2b5a1cfcb1b161629f44fe8a4115ca1e541ec8329131a264c4c5899717f622fc4bc8bc31706335441091eb25060d7c12b8255022a044c8bf858d25f240fc73294fb073e14b627c84fb18a1133e2ad84df1e56401c9898c090036005c46482f5006e008c2b093f5071b4bd466741378a5a2d2c2b0852d099e04dc5a2838d16a21c4434a80730c8a1e245718329266e17b474887ec8f1314b44fc8a790ab62c245a284cf026e0e345a88b190f120cac1968375147a453c2ad84cf026e0e342968b4516122d441ba8b1914f228f44fc926e871b01cc322838d238504de2b0852d00e62d2c5a2874f0ff22d4438881372b722ad209bc52d13f229e42ad8b09168a133c0398b4b0ff22d4458c878906422b341948ae306560cb43a787110a2a28f42e492f11346269474a8df312ba3d247aa92ef15ee0a2c09b8f7d167a08e496e92a108b63d0296ec55b25ba50e28a7c7110e9e26944ae92ef12f2268c6f994fb0eca34148a7520b91360a4a7bec01529f63df490541379e922bdc3a78a3d13f21b64a7d8b3d1efa04da978c52d13f229e42ad8b09168a133c0398b4b0ff22d4458c878906520cac1968a3d24df3c6c6d78a07076a20bc449880908ee1d3c3888e1b129a37cc4ac897725de2facaf447898e9e1a54388851512fe212c99b894d12ea256c4d185fb0bf23d249778f1b23ba450c1da94cb0f1220bc0f8889317d548360d68181218d374e2a08d2e899f14b426790591ba652bc571832925e22d1434a884b134649bc5a84dd38a5a2d1403987f916a22d2c388920d15c6374c8ee520d899e14b482c83fb00e619149ec4e918a6614dc04f80730c8a51d4b6686869c931e64048898d131626e445f8b8319aa31bc84085f91c91356e544949b1575333e3cc898b19aa2e0c4c98bc3131a26e46ad471d8e3a1c7c419452d8ac214b249cc01b002e006449c4ca58a921e0a296c52d199e14b4652855b160a2c545a18795131633545c18993178626344dc8a71146a27c497a8d5b9ab636be393920c9ab726e450388331c9249fc3c7847728d132962968daf0a2a156c3d985c91ab627845308afd27762c5c3ca8711131a264c4dc89791786552478d85670ad2532c9bf878307362c4c8a184871949356e6ad8daf0d2a156c2968515279a2d841908acb0f32263401289b9140e27d451c8a750faa1724a6593a30bf23a4411993691e661c34a7653698f32262c66a898d17f60e6c1da8353106620bc069927f126615cc23b8bf526d218f2748c5f9137232844fa8a3914ea1ecc1c58b3b297200545f8844124763a429d1c7b3274656526adcdaf0a5a156c3cc898d0a2a4f344c58cd52a6e264c5e192f506ea17246ad543f8e9e45629f5c11506c53296a45823317d20d3465286e314a65874a1f4d5b97f6319c3a78d5b1c354f364ee8b070e221d3c9348795131a264c4dc89792b854e8e3cc898d1372351c6eb87bb1596034c1cd92caa6ff26e4aa48d451e361c44650868f14e643ec7a68e9126b3450c697529783c2105a6d7c0730a5a133c32285c90ef24e8c1ba93f5002e006c00c802305ea00dc49c87950d2a1d3c4c6899318664bd45e18d5a8a5b158494b852d099e01cc32291c300e653cc3bc838d80e619143f8860729e614dca3a838d1b5d4bc603986450fe2181c0e6949917a64faa94bc0730ff21584296cb4d168e1d3c34a8a4113fa29f458d8c3308f24a5c2968ae4a52f2d345a3874f0d2a1e544c98bc312f248fc4c68b1b186629044fe85c906ea356e34a86cd08ee11e44ac8eb524fe225c47b8d5aa0a70e748049596a0630c5c12590c7082d4076039864529e60c1c3f844cf80e6191426790e1206240748298b4515c61a541948c21133a49bea508b4aa1c354ec7935053a0624074667c55b0f66333a818d01d20625acc5a8503180e619148e1501d899e01cc32283f90fe13a164ee8a5d27222b526a9c3a31575133e2b080730ff2133c5a28b5116961a543888e851aa62b8a742c4cf168a) (ReplayFast.packedGroup 6 0x5c02083692ce61b5ca6646e78cbe4fd42b594012a1e006c00c80171192010417a8037264e1b9c3fe93131c5e0c84862888501a649dc1b685bd029935f63ed8fb91af91b9e3738e2f864215aca0083e520b6006400b801b2dd11b9e199856b2802197c9fa8019002e006c0118041264e4c443ab86e724ee3c141b6966f290a396471746e78ad650041f2865f0dce4fd22b5d50f0cbe006c00b80731e8616bc2b551058dae1cd49d192ba9e87543c3fd801b0032005c7a18907220a41e4a69c3690f55441600d8019002e01049938333220a49dc1b68e352909441632f93f50036006400b87a70dae1b6c48f966f021a1a3423a8591123a24845e188bb1936384c6ae4f438032005c00d80230cbe4fd418b950f0ff6232417a824f1e860434089811524ee33bc83c910524ea0f5c1f087ef0fe21d343158e9d22fe1a641078bd69d3b3a7436851058cbe4fd408a824f0032005c00d802300e6299c3fd88c905ea00dc45b88b9111a2f0c436826518060874ab686c32cde11d46c086971fe93d0e1278019002e006c011865f27ea0c5c0398a672a1e1fec46482f51e8621b42c8858f0c5618c4a5b88b7116a25e446787f10fda0f5c3a684170f16076488254b786c20d8c196832b29a53d0e127888f117209941b0836303ee1e3c19683e11e853ef68bc862f1f79374e32f93f50032005c00d8dd2a623197c9fa80190036005ca8785af0b7259bc6e9c023005e396453346719ba612d232fc65f0b46543a32fc0190036005c02393270b36197c325950e8cbf006400b801b004650043ab8047264e166c31585591302383c1f289b1121e37cc338966f0cbe4c442f694b71b8a247aa5bc6d720b6093c6d1878f1bed197e00d8017003215845338047264e166c32f85591302367c98994cd0be24a2a988c6712cde500400b80190036008c3ab8047264e166c3158e0f136e20844d88df31152243c74a83e50ac2197c988956d0dae416c1278da30f1e37e2988c01b002e00642b08a670ab2260401188c905ea00dc22390fb0ade15cc49c85f10be617bc4bd87fd0b261f2c83c870d064219ac06e94b68ce3006400b801b004650043ab8047264e166c2b0865f0ab20104338891f2622024c36d89068ce3268436a86710f4d59de1908884a2e3359c1909170aceb3ad419090789bcf093c0868e3d1bce2a0a862c3e506424312b2fc8b3116e26e44bc9358acab18bc6fc564987ae49d2338c7a10ce212eab1cc0f503ce0522b15d2e30c260b6c9234a3f8aa228fab13d4c912714e3e03d82a1271d586e40087aa9feb044c5e586d10d9e1d6c7fa5393aa6e15ba941d28306522b9265eccbd1a593da69c98f68ac2b08e435b80550979161628683532a861614310560d8d021a24a3cc1a103d14dfe06980f70ae22c323b1c4c50ec61bca9b8c06f034e1afc286842d28f20202817ca6500e62a0219bc9b917f623f43db856f058a063427c882f102a01b442988dd12ca583481780e7066e4dc49bf8eb4a05f002c05e902eac1b2fec2b784f91186111c21c872f26e2039c05e80bb1d6a1bac9f2537197f615bc27c904326e22022b05c00b01764f942e996098a42132a72cc62f1cb157fe10484051e020e641e0817aabdb0a3c1c0465587421952af3ca931b0e2b6aaefc30d082d57765808c530add57561cb8393039a084aae1c3d70726458aadccafd161a3bec57f9179181a1f6a8b1c3e522c5567e7b6954106c556565158b0eaa8f2e142b9953795f2111c59f55279df60d8a88ac5f119d112b6a2181ef01ee0dac2ac85870f5a12b488a54f3849e11cc3ac86d09f8b184c7e254e399c20f94664ccc9136152de41791c90d5152d69e38394a95f4e7c6ae8aca971f2e3cb4e40af8e4602baa50c02f16552e3e2438179161a2d044878e95150229145008b4f166e52845aa8dd50e421aa435786930d22087c5c78572a9433a545868b41090e05e448787fd293315bc2f693c10f95522e3e7873d1d8951d666e8e3ca8d316bc6cf545f841a0d0aa1cc8a929362c32a07c46f08e62daa9f4c41d08f54f665f8878514ee0aec1319592a7ab517c59853d38ac601141a653cda6462cd29d5c64927d14e8e3fe938d8f9a1f2c1e28ec4a6ff472434d872ea6e3364c192872f26d31a7475a50c587664312978c06f27a54aae23592aaa5bb462407b87c722fa11642c34e279b8e389c5b9526f9f56364279ec41108260c3479e526b8ae62c328e1c08100063b628a7c3571649197632e80730cc1442e2888620a1072d2c5ca8b44861301cc184504da79e376c803501d8f2a2d42803ca4716393fee00f81229efb1f2c285868a9e8314cc29e86889e5702f40c68b8a9dbb3b748658233127b15742af893c9dbb3a442ac8d1906b53ae62d78b369d233d4402c815181f20dac2db93ab02a12f5e1278bd71b4539263fe87cd0f96361630b917c8dfb00bc1b48ad1161a0c841b68b2b166e367c5aa83b30be21bf2657c34f254603e416c8080980b15b4017482387660c5c411841097fb0ecc1f28d2d211a41344d449fb876617c45fe488587ca38ec3e9c8b521191e263b884808c8b44dc35f823b04660aac281808089bf014c36c866c899f06c40d7835e873f145c379438f862e47c494b42f98a920884174c885121105e65869547168104dea6a8b0880e7156c0178072816b3a5487d4073826e)) (q (ReplayFast.packedGroup 6 0x228434682d50f6a108419591d888431a344b38881118608846168eb5065a202420e841f0d9e1b2c2e882570a521dba16ac411063200cc17386cc85a7263465389b906420ecc5b782aba4f63ad20a3c0190036005c1288981120e50040a3842084830b5418d41478036006400b8147064215ac82c833300461e544cb8821131633544c68ca704a2260434f89351192010417a8dc107360904169833d0822104c19d828301a60c3c10b82ab24ee035409381dd0ab23afc9fa42ab83b2006c00c80170ad609444c0932724b61b720a3c2ab0ad6416400c80170036008c3ca8997104226344618251130201049939079087a0e6c8be84e70c0249dc1b380f7029a051c2d881ea8c031ecc00c801b002e09444c08935120e50040398a6711920bd401b841108260c540ef81dd2a1e205441887f90ab224bc2c993f50c0224e431684c50ba110f600c80170036241ca00825113021086971950e8557006400b801b04a22604309950e84a3241ca0080190036005c0398a6704a217c44bd950f0ff217b42b59059055641e42c992470f9e24e41e1917d11fe1cfc194925f123d0aae2b590590f32265c410898b170626346538bfb120e50040398a6704a2543c2f985ef126a098400d8019002e232417a8037064249d46ae866b10662204155833f0ae607cc1119243088e044cb37888527e90aae483940100e6299c12885f30036006400b82f5119217bc49a856b20b21e644c68ca7132e2084190866b172e21cc4c58b831aba17c44bd950f0ff217b40718bdb13dd094600d8017003210f447f8329120e50040398a670ad64164128893511920bd401b8799131a262c5fd89b911863ad45c1856f1d92174c2e884211eda12fc27581ff0d1a1a547d0956d12720ac439a82aa887b15ac82c8251120e50040398a6704c2006c00c801705ea00dc1ba843d06420cb41958dd70f32034c4c6899517f626e4461885f0ade1bac2e985d1123e060c20f844724fe2044404886710a620940b180e700a207740da8132887b006c21e90790ad641641288019002e375c3cc80d3131a262c5fd89b919aa15bc375891f088e59bc350897b07863d3c93b8dbd24911bae83c823913e62f341a9443d8ad6416421e8d47262510f63d9890728020dd42b5905904a201cc53389350036006400b88c905ea00dc5ff8cfd0f3226344cb8c5111863ad441085d108421a6433584eb1dfe565a128c0190036005c375897b120e50040398a670ad6416449a88c905ea375c3cc898d13162fec5c1856f04a223fc1fe8d4306523db40de80b91d6a10845b6862d18624fd2128c56b20b21e644cb882113162e0c4c68dd7126a0dd421e84130822061c0d98251062a333a128c907280201cc5338bfb0ade230c49a801b0032005c46482f5006e4c44128882f1066218c41d92211e22107c93f5311920e50040398a670036006400b88c905ea18b429093f52442543c4348885102a110cb37443d86ea006400d80170dd625ec21e8907280201cc533856b20b2375c0c68799131a2fec2b7898b17061bac49a801b0032005c46482f5006e3bfc22182512cde18b4924d3f5110a543a21ec39b120e5004158950f0ff23b143e7425197f615bc461843d09d6175491080bb0372219c432880f16ce49fc128835c9dff375c0c68799131a2fec2b7898b1706232417a8037118e20bc1909275203e3ad40ff842110111bae483940100e6299c2b590590036006400b88c905ea00dc3ca898d17f626e44618b850ade281c63787b70f760b1427c882f1066218c4799221083e148493f84cb0dd63ad249ac907280201cc533856b20b2006c00c801711920bd401b83d71dfe4c4c3ca898d17f626e44618935130217c447e8a072cf61edc2b7839b076a13e41ca882f07c20f8c0a9883b0ba614849f24935926a3c362ac93f49dff241ca00893527ea0f5c618d3dd2a1d24d61eb8907280201cc00d8019002e3bfc4bd89351e1a41e400d8019002e30c463b924902f6066c71c493587c20f8c49a465f8cbe4e3249ac9072802006c00c8017064215ac82c807314ce232417a80370f3226344c58eb51706335434b869918062d9c405811312692ffe2b58bff20b13bfe78683d707c20f8c9884c318032005c83c8c3102f601ec1e08efea62315ac82c890728021e544c58cd5131a230c4dc807314ce006400d801711920bd401b8c0310764c441cd83b5076e0e5441781530bea50962ea84ef0f6d4c4600b8019003615ac82c8907280201cc5338795131a26e446482f50f7617dc2fa882f25ea333a964c8c905ea34b419083b316de17dc2fa833b058620ba483c3e5120d47de3178f910b1a108c26549078032006c00b91f7120d3ee666a8b83176e0434196832b1d7f45fc2c84dd38d8a1b24ac449078ad630f482c48858ad6416400c801b002e011c99385a10b3618aca128e1d00451ebe6018d3708ea35e43188ff48dcf3fd434b95888cbf2e84a45456b8036006400b865f123e543c442897b0ffa1b9c83c856b2802008c98887570126534c483465faa1e006400d8017110a25ec3fe856b28024c9c373907907ca197c9fa80411d7e299c3178e41136233746de92770b7a0dac0a687af01ee374cb3748858ad650041f28019002e006c01187b3110a416c3ab8f43849e1f6c6fb8e2f93621e3c96448858dce41e42b5801b0032) (q (ReplayFast.packedGroup 6 0xf0c926807f00f6188498a42cb8abe03f2143c55b005d03f645087f70ffa22141e182cb1c720a1c18e837f069e03f4ad98ed3072e0aa438b802f0ac610865888f6f15263be49ea437f91420c74143802f059638e43fb87fd110a0f0c1b492950f421e8c1bf83530c0656cc769839705521c5c2b1842f23020d6c7b7955b13620f4666e963486ff0f0c16c8e45047e4ab41cb95d50c0200840e6807d1da6101438580a109c10c7645083c3063a0d3c3d1837e863b0b2c71c873507863664143870d11421fdc44295b3072e0e5414583d7063a2d3c5a48ab90a964bbc1e88fdc863b54ac3ed89af136625644bc92ef2aa60c721bfc8850786366402a82cb1c721cd4143802f11421fdc3fe834f13e61e8411986b70e2e158c2198f6f0972518ca95842b232626c466e8df32a8a34dc5114287859638e445083c3050e000c39f80f9195e27cc3d182fd8d6e161a143c37f059638e41e1860b050e0bf421080810e8e03e4154924c88432284442850f0a16156c21080550d421e8425e42fd914238e43fb87fd05fa156c2108e0485fb2dd439d80f908c50a1e45080b3110a0f0c3d1879f0b660d346578057040e391439d82ad05fa0a1a305c8a1059638e43fb87fd07864ab41cb81cd0c160d3c2ad92788c170e5c0e692950f421e8c20280a11e7615742ac855b255e49e4933858686ff0b2c71c807b059e156c30042cb91421fdc3fe888507861f0c305924f06fe3b1c1df82a105960d342c287a10d8238121bfc37f040e0b2c38b88ff034a23241a787a1085e1ae247fc0fd01020d3c926850d0f421ae2450c3c30f9e23fc450860b8c1600ba47fc3c30f9a1f3c288841d003a2324796808122a603249d248c980f6069492648a187861f343e78511083a493c1678ec701020dfc0d28207249922161e1836b230e0d341a7802f01e603b430082cb010222143e685110f9d22161e1836b069e03cc8c3802f01da18041a6820705961fdc408809d055a2dd438b8081013e1354704481182f65a6c20283948e2f026c04c80970ad518061e186008dd75b2420246dd80a6301a350c3c3069a0d3c5048e4501f2180692892ac88430f0c1b493d72aee0d3c65780f101f21cec8a9817b013a073415692ac883b0f0c3e687cf1826000c3a0819b2a8608ccaf542f5952a2a347598a88850b2b4c5758de11515011e32590e080830f243e6403795e21c3c579401b9e0e2c0a00ccdaf172d005e2b590590082416c0a394010f3a262c5c18c3713262f0c00c801b002e011c46482f5006e4c9c12783e527620d8c8e8878f065a338414287db0d9e18ac2c581bd0eda4fd45b3859b101611bcb3785a12a1d0a16666876b0a4a1b420a3c56b20b21e6c4c6856b20b2305400d8019002e051c48f868d050a4c4c75a8ca10faa010482d82f5006e22345e1842125b6309c641868d049e368c196832b204632dc293841d12d61dba210c01b0032005c2b58147123e1a340398a67050a4c4c75a832120f23284020905b20ee26e45fd88c905ea00dc106821108422604708839b23461ee2210c5f1170a583c2b784410d4e3cac3df42858036006400b8147123e1a34b3a856b20b2010482d879b132625e4142870d270624e47ee8cce850b15ac82c879b13162e0c1428420887b1fe49238d850f9910862b590590082416c00b801b0032367447f83c313e638e470880d30bda375c4c042858032051c020823f07920a143e64147828e543a185c7352151051e18580190036005c0a3897b0ad64164020905b0f2a264c5e187f90cbe589c011430b8036005c00c88ff0ad641640208f7120b5051e2b590590032006c00b814713021e544c689b900e6299c2f8967b0032006c00b8147130201cc533856b20b2010482d8795131a26e447e8bfb170a06342f887b7058a0bd44648c5109f220dc4b1882f11e6218c41988db13262f0c461869f006e0dd4910841f24fe11344bf872f29e6132a0a3c147262601042b5830b073610841d9820d1c2241e2210c04120b6093c2b590590f2a264c4468265062e333a185c04120b615ac82c8795132e20844c58cd5131a26e40398a670036006400b88c905ea00dc5b487b90bea17dc2ac93f50046300c16a87291f661d6c8a2882e85ab262c5c1824f13262f0c366878f06c20d740dd86970da2092466a888d1ca20434089917f101243b483342518c6248220a3c04120b615ac82c879d13262f0c1428f971272532466740418ad641643cc80410032006c00b82511e1a2602020c98b1706010449a927504ae357466a898d194e26e448394010036006400b8321028e55b4128898100e6299c46482f5006e357c601883b17964b247ea950f12f624e43fc8f9685a72dfc6bc42858ff2543a020c0190036005c0a3956d20f208e412889810ad641643ca898b19aa010436c966f21ea49dc71e8f0c8083265c410898b1706051cab690790472006400d801704a2260449a88c900820bd46e0828505060d9c1859277082e07742ac93f5021a3ee412b8362828f1a34483940100e6299c00c801b002e051c989856b20b21e544c689b905a60bd479983b5126a024446487b70bea20cc4408ca104c2261475a42d3926a15ac82c814726261e54483940100e6299c04880170032006c16989971042262c5c189931786263413088c905ea00dc39592e50e2e1c84419882f172e) (ReplayFast.packedGroup 6 0x483c909c2a90d72459492c92a4a41f0ecc3869137169e2dbc4d4882109a60f5c778899f833252aa099cb411ea22a7c2ac893d163a0aa4116810d27c61aec1058b550e1a09141d9899f150503ae0998135017203aa904d1e7067e489c1a183270762466a8efc7fd0f9547663ac96530f05473633f8ab90a3a34ba00cc8cf13464d9c5038018a3672a6458b810d12d53b963ed8a57135e17c44dc8b251dca2c828d1cac315a22b0455f862f0be24d4a745ca2b1d15464e405843f172d37961948de49cd739ac4d751658e0e14dc38445358a6a02841538393060e45162b185610a0b1c1c385850509c114d629a834d069e39148a283968a6b14d415490ec8a6b0e4c1cb8405039a44ac00b86590ee24c6c3d1859b0a6a1c2a8a2c1972711446e6a58ce0a1db1594870c563012d32c66418cb1237943661d992f2a15316dc1b580f7029941e636d905b166d141e2df80530db6521477e801f2426027c2428506a0b71ff490148f78f461bf2139c68d088211240168df319661d5c65d884b2c9a1f640fe89af1366230c4ac89790ba6174485a80c30a3e203c44b88f709961c3c1398be51a362faa811c1fd0d1a17bc2f990592336408c3565059ad561c949ec502383fa0c84ac94f11965a1a344258df3121e3a5451689e904c215b46298aef002a1ab439287231e2257726e4c3291d61010636b879f06d2010417ac5931b0a180a020c5bd0f3e250c17a8ec50792446c020494396762bc454a8b39120f11d44a18f4885eb3eb42c485af005e16f43cf807b1d6e241c92387cf0e1a3b4c8be82f5231e142c8d9862b1b86111c6e486a8920f1ecc4838589161a408c6e149078f66241c4f28a65164a152c16449079f5a4164a958906a0b32b9c5a783290a963192811c62f2a5627945328aff164a2bb41648b209d6f2a2c03d8eb715a53c460fb85f314d22cdcac9883319760c9c237880e9a7b111c130869f0ff61ff45aa89fd14fa290454e87570d1a33c44d88e951be6212c35486ad26ae07dc392872308de3c442f980af1a7a564a788c4470d3e3c449b78e95121e1ab42ba820d01a64062102c4470ade243c4d18911177208147418b24840b0da447e839b04093c3657a8af906ae2bc26e5c02f0c3e01ec6e58ac49cfb3b8c02b4dcb960217b4017861f1b961fdc6ef8e7d1526038c59b8f0d16613e3e644890a9cfb2cdc598836d2d4216ac5778f47165a314c3ab868d1cfa3c4674a890f10962fcc19c85749e1b322448585709bbf00bc30f807b1bbe2b12202c397072607342024ddf96020dd401785ed1b96187c3fb8f6f145a27a458f8b3116222cdca7183212caa32241f292b719c2045408981ff114a26bc67e88c30ba617440b184271f1d372e5808f11005e187c03d85ed1b963c148e08ac516622c44577832108ea377c98f8b2d20462cba6e5cb01005e187c03d85ed1b9657445628aef06423ac47868b2d12161b5c61088851fe5408e36b8fc09b972c04788802f0c3e01ec2f68dca9f733b4c3e64dcb958a2c446e58a929ee30fec1fc80169e771dcc4b34f11960218ac017861f00f617b478887ed0fe20c1c1eb83fb002e1dc479d8ac516622cbc58883210d2a1e4442488bb1786296c7a48a931e0a2bba79dd5d11e76311c5628f71165d3ede7b88a969f272d0c7b8c32124653cee7868ac49e232cdc017861f1ede574403d85ed158a3c344858c8916613c362b8856f01c6314c7748a929e0f34846854eff805e2cac54f83b311fa50e44d14ef980fa178490783949d932ae46ce8ae69d7f3afc59b8feb04c237cc45a947b239a368a75fc31704c237cc45a888b049e4a7ca7c8265041a3ace2b18e098aca3ce404b825d0fad35265c2856f1baa038406b8d489c0b0aa41cb43f18eda0fc43ed4dfb8e223d542e787be9b83082c1c982452c910b46168809d1dd936662af855d012e117483946b58d6a2d42683c6bb0d7208ec22f808099e73b1434085930f96142c3a346679a0e199c25a4ccf8f6e2d52657d28113d930c62f88b0e8ad315a42b380968133446c3a34097812e026204dc98d1316328461b955d2985026604d8099002d30b61eb89c4981b2c342f88b2a980f18bc5944bff89e634ba5e6c3211f263382533cdfb1565290e1948ad6945f2f547204a0986521e0c3c285451e220fac90e8b6693df0cac196880f098e3e424c0d4790d0125ee0818a4292d73904606917887a703cc1e941fb93262f0c4c68959172a1d3c0fd8be489bf0d9c26f49678cb6196400b4963807600f45414939912a202c0b095b4926b2d9c3ac8dc6923f1b646604917802e193c98c49078c5e38da47fc8c927ba192c87094892d1e4e62464d38d000618641e387ce914318bcafb46798daa26b422e8c11252a12f433c89170b0d221639a87cb0d721434679471795ea2a647828ab28d431dfc20c46218b46367a305c7fd0c060e6c1908d2b145e2292301c7cf0c323cb21bfd0d915550c768ef8b0685972c4c8b28adc83db52243f7853d0fe105f6763857f1fa503f60be81ed035101ee07e855f00f603f4065831c81a3111c545407b850e03f400e88a10fee1ff444283c31b320b2c02a837f01a25a6c1ca807b1e3e1cd400f80cb069e1e843d184050d72027c7db8d0c81a3034407e437f8aca03f203dc3c3072e57ac03d807f059e188471c431d850e03f400e88a10ffa))))))) (q (q (q (q (q (ReplayFast.packedGroup 6 0x3cc43414ef98bc23bfa08ec11d22560744a19839529563be44cc8effa29a42f2168c8f70b4615942b186d70cb21ff4168859b278a047232cc2410ab233b49b786591dfe2d5232cc17526de156467685610cb123de12085a30ab215842b190ed0c421e9c3d6836f283223dc676936f02ea196632c83e520763c9687694f10fb60aa43a69145289a3b5a32ccced02ea4dbc071916320764a3c1d986591e4940ee07189b117da243c1d9954716511e7e3cf89819e8214cc4c04fff8f3e3fce0e393989ef317c44114d539596354c55095a9158d05d60ba8a9e975740ec2f98bab10b53bb62b085650ac643b415492a50e0e459484484e10ef60c1c77c859a9d5f1ca41da91b697d353d4a998be90cb254344d1899d121e30dc6a08ad1157640e45b94be9950e2a7c08b8a888f3f4e649aa81e88cb317c44f28a2914ca2b0c595902b15b10b46240852f013e5832120c5590ac2158c120865905a2168c023864b272e4cc4a448ffe8b2f1a3475742d18ab2158487682410cb2165c5ce931b1fe60b442ac856121da090432c8597173a4c6c3cf84a728011e7e5628321184224fcb2545978ab20b4412094890b2e3de49ea45978ac215641208659061648c498b85970fd90b4612085590ac20f5c168879e8cb31fdc3fd879f0ff61fdc1eb82d1958a22d4454890f279a0c846ae8963176a0b441d98e19067a34b405c884b1352201c410829685a32a746a08b0a848315642b082410cb21fc49f887f70ff60b443cfd3cd13462b146968b3485a32cbc34a91ad158909062ac85610aca158c876848128ae1fc43fa87f70ff64f34120859b02060474895941d29562cd4a8689a3116a2b14afd8ada84831fec3fb80570f461e7c776877917d20b4402282090512090418d870900fe13825f4c25d279a2cd45629307041a082c5f482a923854c1e1d993069ddb1e7c3d187fb00ae02743b98eed2801515e87685970cb6005ca2b87ef0f4e1eac7ad827906dd515e32585590ac21fdc9e68b35158a2c049168a92a82f2ab459794571661500e87682a522894c3e3b88773002d470ea8689a3121e5772853d30f165d31ae5488aff15da2b0c6358aaa9cfb43ec57648e5959623945634011a14e1cfc3a0800323860c2c8768559002239f2a00cb31165e2b14a2b8aaca3871ff476287cf033e500c34250a7a1da15640088563214e1ff48ef87cd0c2e57247624011a5b208cc3d08010a1872c1c55391fb1609223e623888ea14f0c2c73ec4a718c72cbc5628b372c662ab2185c4a70e6a15640178c630e8a1fdc87685630aca0c2ca7e90851332459438384e10ef601f4281809d060e05eca5595f48617158c876873506164a9495e8d0d1d823c7a631c55918c610743d092d921d9318e25385590e6a1ae49f192bb29fa01ec85344a78ac61b5c3108559094e0914b4f8623158a0c846318dcb278615943fb8045166e4f8ca9593f898c72b1419096a518c65102253c5590dae5a7c31084a70c464ce459896a5114a322461084e50d2a430a311c6d72d3e59e41b48e7c89cb57443fb9078894f156401786d70c42159404b822d041609b49f186bd17d21aec14580b30546574477185a72386116c38687c505061fdc47b84e5093a129c311952b2802005c29f862b085626bc4ac92ef165d50060b48f2f072a07442cd53b9898a4ee29fdc32310d53efe3e68ec11f7d309e1ec8de496fb4fec586448b916e2f0c44688b319421a341278d81043a2df42458c269f0b2b445a08ae71f0a2ae29fac3df15b14f9e5588aa528e22aa29ead33927a94f666ad8ad4a7ab1e4445796a4a7631fbc0ea87eca75f2b4c6908ad4a74b2b9c1918ad0a7130da41a750bba176170a881d10316414e0e3178de08c030f0c4f983970192065c30048e5957a43ec55f45218a420a4c44d88e5011e18d4a775355a73201f40d09354a6a71a6475a81fd0d9d03460688a8c8b0b1cd484293af0b090d561b38354a64f4c5c3f650eb8a2e43aa98cd45d271e14dc92c510b8f9e442c3e64fb987963ee2989c5930c0601bc724515d85223e8247fc7f70c42168c36a88fe926b1ff48ae47458e8a24d2988c7f720514bce2d196dea5931eb43d485a310014a4e7b390eca4ef0084a0b4011a4ee0f2c00180110d7d49ee3fe8e4924a20f2c0014db58dae36d27dfc7cb1f7e1f3293cc3d718ed49de3e687cf00061accaa1525ba4b60f241e5800317ad496e3fc925097af3b149234645862e2f5a2c2c5850fa103be0778352883b107439a8593182600440d38644a4a31f343e787411d89493e0778096a49b1d0494944d38c9e134a924c7f70fe21fbca0e92358a7a1972919c7271f412e4e5c987daa44f3e6c5834ead8cda03bc0b69235072919b61b593e689571b5c3368f470d7a12ac02b49358e6a304c3e581a701020b5c9b890bc8e8b1cec3e58bd30a1a0c2a269c651002d0f6e5738559127a2c741ed8f51045a2a7c9f186bb16aa1c341d48ead2a210f6e573855b06460ccc3a28b550752487438683db0d7a0834715951087b744dc0bf8b4f0e1a0ea455c832315022914500845d15f62dbc4d189a513520c5c454897910421e344e5841909a6151c0d883db172e24d290ec6b90d7646bc4cc89c9a4b214dc38347458e6a4f8c35c91af1332496429b874482671b945a081330ab624f4909921d13922d5290ec55b127a) (ReplayFast.packedGroup 6 0x122e4088acb1566093c12f85b715ea2cec37087a7091649d4256939e92db0db44088acb064216dc53a8a3913ea15642ad87ab1e8e2c5c5928b3b0d1a25b45a684ad260a2d3a4b6c7f7169e4e7c95b481184be03dc0e2855f0aba2d6401141c580b242a41b585b71c4207142af855902451c5e06990c484bf510c12f44ad8ff62cc212fc7170b7e2acc4088073164a291c59d868d04be17b42f88b07095a2b2c1d98e0684bf2acc5238b3b0e2e25b41f083e307ae20440398b252112093c1ba8e2d15960dac12f8b0712e223f41cd9237069925c634683d700e62c943ea8a75147227d44d1899d1be6212c44e8fc7196e1d3429387f5102e20fc315897113de1dba523c8110b7e291a4b6c71710222acc12785bf12da2b2c1d992751166329c70c821d1676291e36a89ffadbe2cc24b6c81104062cc212fc5bf06d607bc3d9918701ee12b41cd92a113fe0d442888503041a4a9412f48119566093c38b8a75147227d45a7939f10221f4c0f78aca8fa71f4c93a4811a73e1c5c3d98b4f1566093c8448a75147227d459d868d01261dac3b68f8f15960dac1438b25218e291c2ac957312da0e6c1a7834d0cda03b4722881122570274202496d8be257cc3dd8635134625b441f50c78d1a390495b89b106560cb445a8df306c6569c65b4f8f86423e3a5c5c5d30ba2060c20f8b8a9a9b35341055089a1122d3c2df8b3104065b7c36a9334a1131c5c57083a3024a2b841ef8ab314ea28e4b708329049e37dc45988b50ed61db445f88cf070648342095005969e4e7caad8bd517691c5e5a68487024a431c56590891dda3c1438b824f22562d3c9888b3b266a4014598512b95960c848e888b31d6a25fc3468b430e8a2cea863ceed0b7e33ba844d08906663bb478293350b063cb630e83c517423b1c3e5461d8f9e187479650898b7e1b546cf8b30a07703d42c35005a746197c3868b430d1e310a7c7c21d1e85381e190821d1842381a621c321188538b61d983211c59332e665833a9e8742341d98f369e4f03dc8d54f1187ca2b42715cb6f076638aa780cb4f168205e4a174eff80fa3b4cb304b5986d22d6277cc1a305ae0d2c1e64eed8ffa2cc26f1c3fb002d377e2d18b0e98d7510c5134741a7863b1c3a0928890f7129c4648ddf2785160e5658ab316860c844bf824f2c661a54459894d169e2ed436687f71c2505ae0178de31cc2160c51a8ab1164627c418b824f282e1ff46cf87ab0dc20dbc464812517d22b7ca8a88c1119e0e746f4840f1bca05840ad815f0d321a5c405816a8b07378c73090c30e9e1a548fd931f0f2221244e68a4d154a11bc23988bb10f62ee45e190fb0d9a160c6b48aa318d63a0e3fe88c89cc32a848fd8ac89bc71e3c190933924e22b24afc894d18d632843fe88c911c92fa645a884b0d2a584456f4303860609723c4c2a90c1f082c359916485a300442d585590ac643b4168860f237e0a8c5988acb13ea28e453a87fb16761ff45a7868d260a2d32307c2d1002216ac2ac878916622b2c55987fd17d2308c3078b4e8f130b4400885ab0ab215842b18b3115962c944fa8a3914ea2c1c5a68ab3064217c4297824f169e192c3fd8bef1e4e1fb41eb87891bc62d0a168c0110b5615642b0856321da0b4474191bf05461ff43fb8b01163e2cdc7888e609d070b442ac80110b5631ac3fe8be9144e308c464933928ce318c655cb8f022e5ab2635cac528f60c84a0b8c230fee2e3c59b4c238f4e1d143704b8f8eae4fe2168c011024a156487681f10ac2158c16889e9145a2c045778ac5279a2cd41908d2d0766268c4d4922b1d2a22d4425882101ca0374741869710162cb443982a32b76133c0f042d1802216ac2ac856321da2e3c61187ab05a2192c3f887ed0f124c5c7a0853b18d51e26325931b0f124e64635c1390b350b462ac856105a2318a611d0ed0ac6156400885ab171e1fec6118c6395422b4481c83e51e85308e2b087fb21da158c2ac80110b562e3c168c2d10eae2ff619083e51a2e37dc1d9950b049e295c2f88aaa85a343b455c8b552bb23f5c60b82a91682483c77691650c9a0b425c7c1f1237e0a8c3fd936f19da2ff45aa8afb171e457c5a04bfd86421d5c1f287db1bee26c44d789b3007a22a442589b912f256c43468697216a32ac59f4be98c4223fc37048f787ca26744d48c37104233845e887db082e47c431a875f218d196632587ec8a5f0c845fe42a38dae5062008c011158a00442ac856115262c0458f8aef01c60a6459a82a3155a308c596830b0022090463142a3802215842ac824116022c7c59b8a9301c60a6459a8b31094e314c7c7857285334c8c8c6411d964a2a64565912d15c100462d180110c421eb41b785590ac643b4a0c865880230474324864d002e168c87680110dae096432c87fd0f5609e4105958b054a0a64762902c80230474324864d0b46090437080110482005c31585590ac2158c87686e117d20a8c168c5610aca43b4a0193ff29564e9c77842a397d20a8c168820b1df2514c78042d197d20834aec824319c231ac4d889af116a26e446182d107360e5c0a985d30be20ecc55f42d18486576447e900525a504762d182410ab215842b2856321da23dc168836f0f561ff43708be9023a166c84484810a5e027c050853b289a09745f38eff0416587c2024eff93323be41ca928d02f6)) (q (ReplayFast.packedGroup 6 0x2b5c3cb8757131a264c4c58ca3137225e461b8e651b5e43541bb452d8e1a1cd489b817f00e60f4c1438561057a00f432185c90a5a2d445a9969915c514b63cc898d1326262c5fd89b912f23354633852d15ce2d548178daf21aa1c0c5cb893312061984732863d037a16446bc86468cc3163469b84790c8f1b24652452d8f32262c63d898d17f633544c98bc312f200f43ab8c3f1c3a42d42968783037e0bbc41d89011ca21522321c9f50c850af62b0828700e61cd41e9913702fe1c3415e89f51472190e53a8b4d169e2c1c5a58ae1189e1ee43db83ab0bf220bc3cb898b186e0fc458b8c7b1f523b3c41d42bd8e6a01cc14383d30b9244dc0bf870d057a160e5848ad516162c344ee8a5d0f2e1d5c4c6915913721edc86a943a857b0a1c039873507a644dc0bf870d0b06275452a8ae315ca2b9c3cb8757131a264c4c58ca3137225e45e18c370f7236bc3c286d10fb60af494c91308b071c3439a85c900e60a1c2c1864326d62d4a321c70d0e6a172403982872d32160a2f2d135249e0d3a2c1cb55148229f45a896b90f2e45644c689931316328c5fd8979178630dc73286d10fb643fc1f9863b107647b423a91088acf2b545838b0d16fa0ca4b7343db87b62b421e9c28707a644dc0b885830c8e190c00b85e50ace52ea2c1cb33095e01cc1e9862b226e1c342c186611dee2cda330c17107363814039871703aa532c2b086608e3b17b46914583a26e05c41eb85830e2f0e6c1ca4583978e12ba2b3d4ab27fe2f9a257c73516690f4e89b81710e6a1c342ad802f0ad238141cd8583226e05c42b494ab1c0a069c2f584dd00e61cd42ad802f0e6e1ffc0cf839b07ae159c1e9870d2a6a1a142a9943d095e41cc35e945b041a3ccc5668599864238aa2c1cb351e662cca1e9d13702e21cdc9508e050ad10cde1cd945e84bf16849d542098bae426c2654205867e15cc5fa846c83d7114c04b40958f3601164c9898b05aa2f0c5c18cd5273a360408a878f231640fc790883e8047008c2de8b308047011477680450046097c8df8cef1846160a022c045004600bc592825f15ea07ac48c8095162e44644ff8b4e812b0114b5e8acb2d3e0254190833683d72fec011802f164a2c1c5a685f1024a29d451c89f504110116011802f164a2c1c5a685f104be2bd40928a75147227d40f58b17008a0a7c3c7847512322534a27404580462c1c12f8af503d62c5c23a8045005e2c945a685f114ea28e44fa8eb116761b5c5598b3104061fec56583b3204e039410288b3129a2acc12792751c261b42102c3b317f6329c75a910f1baa272c34c959683d7008c583825f15ea00bc5928b4d0be207ac36b8b3b1d620c841028aca83d701141e98023160e097c57a802f164a2d342f88a75147227d45598059049e1204565836b066e1e3c194881d15c222cc4a68da30e9a2ef40f5814f020616648ca8362866f27d451c8a7504be2bd40118b07005e2c945a683d315661204565836b049e016419b8b851216243c5c18c2113465b845da869511fa0f5c5a1839b0c1f3bc48764337804600bc5928b070be2049453a8a3913ea034c19b897b029912062f883b3064234b414c8ccb1346039406e890f1096375434b846c87a7097c10182d0853f2fec104c3370ae101165a78023005e2c945838b4d0be2097c57a809515960dac9cf86b1162e0a7c022955b2be618a44d7839b15c2230c2e9834f02a603b470290e0808b097c57a8023160e00bc5928b4d0be24e7c14f8b4f0d622c5c04a8acb0c56158c87680450902166c08d801728063d6c11582330dc10116876836b008a082214fcb4f14ea28e44fa8b432a5653c4a8b94e114ae33a44d7846f076e49fc38e420984120a7c10382a906a20f4c1a642098c1e082c11586e0808b028404f856521da158c017825d008a0824aff93d30546126c1cd8ee5253a4594a9546b18c5e415c7204095969e008c0178b25160e2d342f88a75147227d469689a3116a1002011c0230ab62c92011c81115960c842db8a75147227d40118b312dbe2d3c2ac8b170c5e556c80289b1156622d449a84011699008e38b8b4f00460db45f78b3080471c5c5a7809504be1b843588b310ff6025422b845f0afa008a4b6c47522f5008e71a8ab30b6e172404a881115960c8412f8af51142079c2ac8081162e157c23a802322f62d0c14f916524b2559a450c6850d16193c2a9471790220f943ea8acb0642156458b862f1c8240144d78ab30dae285c59d467388ea1a544504095812a2d344b68811159616dc12f86731166329c38b46739566093cb709275273e1fdc3a086728e2f16dc04a8b4d0ab62044565896d0abe0c842ae85830046122c2c380d301ea0cf41cd8f7e8917157430d8ec70e7a559c14f916509c1025612f896d0abe204456585b715ea122c38b80d30ab2161c58b855d0bda11d401183b312e2267445287bf012a38624b8cab3049e0c845fb8b8318421b44b7092750d2a1d341eb8f6716851c5e38b8811159625b4559824f04be0c844b883b3067a22ac4528bc3170649d41eb87ef0e9a1b44a32910c92e328e44088acb13ea29d48628b4e8e2f25b44088acb04be01642af85b714ea28e44fa89710f4212b45a787170ab2486a4b8c5b713fe25b45598811159629d451c89f5169e25c42f6852e92e3204456585b714ea28e44fa87170b0d) (ReplayFast.packedGroup 6 0x5dc0d085ab048106860bb80cd034a03bc15e87350e1a0a9458581a115f90a9659a81a1161e2b0455489e114c228942408aea8343170c01193cd158a2ab4577811f10460f443a691f882ef03342d385bf0daa1cd415e81a5279a03bc89b870d06de2c4459887a90342393c7e5843709461264229809702da05dc1cc86ff0fea18ac25b41778e1a0f5c3f387e902ee14fc380839707362c042b7890b121e2e0c4d187c10bb106869e693390549065601193cd163e2b145568b010f6e0ecc14c83171352034c410942d03b210620accac5248a268c4878b011a822a4a091c1692955047e5989531158903360d280ef057a44dc39b80cd0daa26b42d9845d06de3f2c35e85590aba03d4103858700de066c702855509660564242853b0e1503362ac8735226e03bc0d2811f01ea016438681950aae033409183cf2dca06a44d193330bda39dc4784123819a157c2ae809702460744a5541958e6a44dc07781a5023e16dc07a870d0342067c0ca858708ae157c04b8e0526660bf4478411f8c3e2c42067c0cf023d187e5778ac5155a379c549455781ea16dc0a445398bda161a298c58f1a6e043454542fdaa02190a0d2c0ef226e1cdc3fd81a5208a18542d78c1106de078e0f388a0834b051c32d87fb057a44dc39b81ed03c6079c2de902900b24d54450864b09a619443f581a505fe1c2c0a48ffb09c1078e07781472672196c3fd913702fe1cdc39a870d2462168c17e866f03c61fb43b983fc8843067458b42fd8ff607b42dc855305fa268c4d2890f116a33744bc95ab2dc251148788c9508ea34dc2c8862b1cca06f43f6874d2ac90bf68cc82fd0c5626f434342fda3320a148ee8a891546102c56b42a59356191c9e68aad166a0c5c3db8f6913462a2444588b5049e2ecc1b081290ae107ae18b8f68833b2c6c3698ad681df0bf415e91370e6e1cd43868d190842015407792a1028e067415286d5069243b425581eb0c3e4f343f68ead012e10bc8c087a3069e034c59a8d3327dd12de59a8a9308673b343db4349846657c47b3945304b907ae39b92a11e5e1b5415e91370e6a43b4255865d0c3e14e42988ead03d612da152c0ef05fa1cdc950819d028e0af439a870d06923bc43fa90ed095618ac9e682a516690f460638d3686930d2439b82fd01de051c2ab92a1033a346415e91370e6a0c0c1fd83f90fd257c400b84ab0c3e3ab404b8433086a14fa1a4c2fd01de051c39a8737254206742108d19057a1c343f787ed060618acaf890ed09564f348cc82a587a233920cec7730ee21bfc2b583fb0725051e3fd865b07f60fe448b40ef9a320bf489b873701de1b54359957f0f4a1e84aa181471142067c0ce8352828f1cdc15e81ed24ba1cd438683490c821fbc3f6870b03aa0a92077cd19057a44dc39a870d01de051c320823324ee3d8c1cd94dd0c875b948b6464189564f3459a8e310f6d0d2615e87350e1a1d343b986ff04ba0d2425593cd16622cd43db864313490d26119820a828f03bc320842105fa346415e8739226e1cdc39a870d0ff64bccb6f81ed0b5e154c93b925d0cb64df41a4870b0bda1dcc3f5871703c6051a32dc7fb0fe21fbc3b984d286934df48cc870b0e9a0d2432d8aa315ae102c569465b87461efc4d188b51b0e56aa1a4ca891532215c54240ef85fa03bc2dc96de81df3464210805505fa0af489b87370e6a1c342aa83492912196c2d385b31c9e2c049e680ef0d6e2efc25b465b80aa1c3495784bd0ab210dc9e686470ade2c02323d3cd1216243c5c189a30f6e4d6a1a4c73705fa19042aa8d190842015415e91370e6a1c3432383490f463dac32d43498f4e30443f785a71602187c9e692351c9e073c0e480ef068a0d240d440ef8d7a10dc229856f012e243c07789a307361ee4a6e465b8f461f94957865b2805191e68c842100aa0bf43f893f10fea1e8c3b986ff255e585412e820b21d9190668c842100aa0bf439b929d0f5a44d43d486b721da1fec25585c30aaa12dc21984851eb219022aac5550a621902255c55f0aba025a210c2fd1a320af489b87370e6a1c3410195b701e6008c1b581ef0cda55fcabd87ad19b23a4485d839b279a033ca6e812314761edc0e889a50fea25e43a6953885fb12ac68c87372b6e015495082bd0e7244dc39a870d0ace43b421082fd0c8e0f5cae18395054e1dd40b480172a3e1adc359866107ca0d6a38bc6830f461a1a330c5b90a9e12f2323c52d0c8e2d545868b2b15722a7c58e810d049e17c41b190bf0f6d191e3ab87db135e26cc4dc89791b8e2adc55392d1155514b62968b4e85fb03e430a85af05fa547a210c4ab0e6e4a842b390ed2b6e0af42104567855208cc7789453080912ae2b382bd226e1cd476e870d22c612ac4008db520de2cc44d987570c8725e4a9c44aba2c63b7407c870d0c2a16bc25585870ab2160c35b8f6307361ee44d1899d116a30dc3218e412b55159e39a82bd0e1a191c4008db50acd191e2b384ab86d208e425585bd1e8d18f65a68b5516362ca472c8af88acf458c7eb85830c7a159c2f886428acf542c2b34643964a2aac56c87571c4d18f63db8ce9134622d43ab96e08b074d6c5ea928e8a5b46cc59243d396aa5ae461e42bd8ab60af21bbd15721690af62b0828700e61cd41e985c9226e05fc38682bd007a190c2c1852d1636278458e8a611632))) (q (q (ReplayFast.packedGroup 6 0x1cd45a68a7d148227f489b817f0d3e1c345a882bd16520c5441985630f2a264c4bc87830a8201b448488fb131630dc24c89971042265442f86e5166a152432585570fea0f5c2bc85ed0d0607640f38555153915e63ca898d118631442e885658872132a2b1c795132625e43c188db131a230c2a28e650a2e146461986990d2e175c226880f0176340224ccb4d165229f452089fd16aa5ae41e9911d09321e1229fc73516162d445a682bd165229f452089fd226e05fc38687951326262c4bc8c370a7e2d54b5c83d3223a1e0c3c283e9034220c229fc7350a7e168459a453f8e6a2d345a88b0b0f2a264c4bc82bd165229f452089fd226e05fc3868af9096e155c29f855f8c962cd22abc74d0ee61dc43c18785002e15140d588308a7f1cd45a882bd16522d3457c84b70f2a265c410899510be264c4bc8a7d148227f489b817f0e1a1fb43fa880507ae169454e853f22b21e142a28315106207742aac4130aaa2b3c07189c32b3915564fe8a7d172e262c5c1899312f2290438683331412231a29fc735153a0f5c4cb8821169a15540ee841708260c5c29f45558e6a2d343ac875b153a0f5c4cb88211326223453e8a4113fa44dc0bf8b6710622e5c208829719a614fe2578ab6896f17bc2218c50895f0e6c4c58b830e6a1ce439b83db0aca158c04b822d1c0a0aa43ba8dc106a62b3a1edc98b1706264c5e18ae52506374c6a143cf8e6a2a743fa83d70b1229f452089fd226e05fc87381b3037a104c097839b01a6038c7398ace85fb1564024423da03e0c848878f98834317bc2788c50809312bc39a8b1b02462d440248a9d057a2ca45a691370e1a40744c6899313162fec4bc8b8319aa300c6de810d05a618c42c88af908d62a740868a7d148227f40bf81a1296e2c2c3649564834311746cc85ad156e015433840498e6a2cd439a82bd1652048c5a88049226d05de07a861519f101260f38b1b02fe1c340bb80f50c2a16c42c3845d15f211d4024810305a5012607a85b10c2a161c21b9639009241f42494177969a2c6c3ca898b19aa300c5c18993178625e44c68bfb161629f452089fd04a255943ad883f105205dc0d08ddb0d9252da0d0ccd51806162c37341778f2a262c66a8993111a2c2c0928b1b14fa27f42c78d372ac21634081804f0b7611aca188bb3156e014c890814902b310dca8d4123857a44dc39a870d01de033407e812302b204740bb8acf16522c6c5aa96b90c5e49844d88cdd1a6e2be40d494e305fa040c0f38efc82ef1b5c0bb80232346166410686bd086e08f45958b0d0be2068218dcb2b161a17c49834177832a468c0bb823d16562a7c120c32113f505de2f48b0c823b1c3439a913702fe0af407780cd01fa1b9409181590dae1cdcb6f87fb0cb6051c2dc85bd07ae522499c85532a5a54043dc89a3133a26a4487885d115222d44258c1d104200049ec941107060e04b3284130822047410081ad061e0c5414a889b10f220dc0f08dd51a562af20accb01279a1b5c59a87b71346243c454856f086e1af410692c51589048e39a8123166a033436b969f0e1a1cd415e80ef01fa0564091c0cd0dae5a7c07e826101de0af489b87350e1a1a7c97985a325921bf487681f1045a0904091831b055205dc7358f248637048c99c91632a021ee471589a3133a26a445488b5186e2084335896308261044111887f2509090656796b9153a06a419093f90fb609145f6820b073a0aa457241239e22090207ec0cd1b321b5c07782bd0e7244dc39a870d0ab2157c2ae8f51012e08b435e85790b0215f41ed96df166a2b1402b8123079e540407e87b9013a268c18d88b505060914541954107b2567a091c12305521dc476b820b07ae091473c8b6e87b7033436b8f510ab2366407782bd0e6a1c3434f863d096e2b44099c13307b512de25b8ac1162e08f61f2823c896f12dc3178e8b158512deaad89b109473374298449987d220c2240c023153111860698b8487a34afc55542fd9652176454e9217163509065619039222a2afa066c735057a0334077870d034a09048b18f1103520bf4907893c85fb1cd4066870d01de0f94120cd17125209044fa8a3914ea2b2c559824f0fa509064948c63047b20645b741a5832a069468b823d15a22cac55c8f79161908f63ab8bfd18c506960d281a987ca2d520d2c3e5148a28045408ad116562ae458685f106423e8c1f189db07c24cdc06e87591fed06564fa8a3914ea2d345a7802315962a649cf9643160d05de1eb899f2b85047e0e381a8819b05dc39a82bd034a0334077913702fe1c3499c93cd266623c408f819482ef08f43598eb302ed047e0118a2d158a27a45348aad1602047c3db83b31ea6208c3ac875b1346332c06e83e3121e083c10c9034832b2cd40acd3cd02b105de11e8177019a069407782bd0e6a1c3436a93cd04821e840ca8159233106560ca8b3484834f349188023166a27a41e8423d82ee03340d280ef057a1cd438687ad06de008c120823d0d7a114c70482fd279a2cd401583d1945a2b145348aad162234b4190882313b6268c99b83e307c21d6445a957485fb4f34562930716690a962b7888f04c908f615e8739226e1adc11e8e4f02461dc423f8be7264212ca091c01d00423ce42b58b9d0245090607782bd019a09041688e4e848311842178fca83433a5c922417781de) (ReplayFast.packedGroup 6 0x7542d7867915a60714544840b0f611c5e3d28aa315c22aec38b932915cd1c5e38b87a515464ce4570824f03aa3044569855915ae11d43f28adf0d2a1d3c7438d2907ae026492447e595c20c5c55d8f9715ca54044c483d70cb62b6a3d2c7a50f63156456b406595ce458c03247a58f4a0da499c836d1512075436b8ae115b616bcb6f8ae722c61d5c5c947a583aa1b5c3d88ad70f4a26b45698ae115b61fec0fd8ae715121d5c678947513611ec62cf87ac8f4b075436b87b10b5e2b6a0eac7e70e2e1e942ac87a50fce1f9470f8ad309422a2456b954108ea164448e8921178622ec8d0874d0fda1fbc0f681d507ae19745db904506d24ce23f2caa3049e2b743d287e715b61f946c68ae50b5e5b7c3fd89d515c21b849978811090e127c245865b0eb20f5cb2f959e8fcb1f9c56d8add15461a341018abb10322b943f286c290335404703461d8c3a4bc42c947e795ce52545728adb15c21d5c3d28d8d03f65b723d2c02f15b21e943f38a8915ce2b5456e868d13aa295450c8ae10eae33c4a4689b1135e26cc74a890f1be6212c012897919663bcc81185710ade03842b2919a8fcf1e945738add15b607ec551948d15c11e960178ad915aa1f9c57285f10f4a2b743468a5514322b6c2dc87fb0f4e1b6c570932f2d822a8c6938811062e268c4d484490882196c74a88b510420f5c5f891f1176a0cb491e481195be1d3c56e870f09162a8a3f3cadd0f4a2b6c3f2c7f70d1a16e404c87a70c061b6c1cd8aa31c0e2aec6c285928f4b00bc56c8ad515ba2b4c3f28ae50fee1e9454487e70bda1f2c56d8099250e182c55d47e78fee2b542238d210ade1c3448a87cd115e0e6c56d8e4927b11f9656a8add265e17c49d747a595b61b0e3fd8a268cd31b5c35d44a195b607ee57084a115ce1d5c0fd8ae50ffa24d467891c11e0a1b5c4d88df3234107ee2de836d03f512861b68bee83f73d1ca4a416b8f1e1b1c1b0409981322b8c56f816b00e62b6424381fb24b614420fdcadf15c21d3c56e870f15c653143cb9159131a264c0fd84f112b225e40b98be50f0a15245c08bea82d702645718ad3094205ac92d8add0ab253142238ad48a234ce45c844a181321284571416b95764acc56f40998ff22b7c570809915ba23fc56b86c315a605ac92387cf0006067c7da862b1c661fc43438533262d05ae3fc809915ba496c55d86c315a623fc56b8ae115be17b43098ad502d62a246a08a1b121505ae5708ee90b7a05aa04ccae115be1a3c04c8e330c56192c28885ed0c2619a456a87a50db62a8c3a791fb1b464ce44a9820310da53a23d2c69f15a651bc2238d1e8a230264719864b0c561fe49d8869f15c22b7c81687cf22fa080c9fb8d8d29d23df456a89190b723284a37409995c22b7c387869f0ff21d343f38ed3013240b43e7917d0406142c6c6913915aa16e42d1966681331f9c3a68adf0d1e1a7c3fc85110c2601bc3f28abb040602640f6836915461de498b87a51b46011c3f88a4312a65504315881e8fcb184c3fc87e48fcf392455d87f90f96184c3f2c32103da1e965708adf0e1e1a7c98b91fb0fe22a8c66886db0cd11dd630190ab17ad1d8e9a08a4a8e7314a4173883a8e2f1fec56d47018ba61744b0581630116132a11bc2371d891bc69da823309551b9e2fd86d381c2375a35bc799131a26e4359c5f92ca23142338d2232c2d19be39283af043e44fa336c32701ba0cfa330c4d30fe1191e81986ab0d52085c8c94643a26e341a320cf730de2570230fc74f25dd0fae194880f101620fc1f595ec8c2b3d542e587b68bd312242b745c38fee1fba2d5d64d29bd16660148b8a8b1704547fa457d8646414a2bcd0091909159603590588ac71b945f0455f8faa57ca2abc0e1175514fe3c7918a89671a348ec44af80523caa245c68d23890a8e01082a282e71a543b140f1891650342b4409781e2025a0b6c16d012d04060b9809681db03b404b40cb8196025a064c0c9012d02de05b8096803f007c080417b803e05ea00ec01d02f512665a68ab719a62be223fcaab0be22a9a1e7d13722c90bf60718f52857b15040ec868283432d54b5c81a90fb5012639a812316a2012417e853f057a2ca45858589169a29f4520870d0f2a264c4bc83cf0bde068425b8c511a5e1e343c18af9086e2adc187874d2d721d643ab86d90abe1fb4402849908fe500c0d58817127618fa23fc54f08fe12ca24cc7950bde31442758a7f13190f6eb5c874d095d0f3e39a8b4d02462d4417e8b0b0f2a262c61b899312f2012429f82bd226e05fc3868499079e1e143a683db07ae12be77a87ef0c9620121edc735169a264c4bc870d0f0a1d643ad89971042262c5c1913714fa29044fe817f082e10441ed8acf075e279c6ae43db8e9a012439a83db21da12bc1a443cf8e1a1cd489b817f057a2d443ca899312f2262c61b8499079e1cd43ca898b17062cd43258ef507ae155c23586c90b36040c1b145578e6a3bd41eb83db13162e0c4c98bc3131a393412286c51d6a0c845678555abe243b21e7c735169a29f452089fd226e05fc34f870d16a20af459483151066158c4188795132625e43c1854100da242447d898b186e12644cb8821132a217c4c688c317f61b942aa862b03722cd42a48557079e079c34185ed18a215942ea43cf8c561cd45a68317156e0c5418783ce8aab)) (q (ReplayFast.packedGroup 6 0x16bc2dc85bd05fa250c4fd807b27461c34769918f0d0e17b4b018035207a2ba201ad33d006a2a2a4fdcb0b15f20e2ca9b933a903f031c3fd80db07f2134c3f683fb002e14cc1eb85a30b5e16e42de8e832a5a36d48cc42fd8b4616e42d78aeb15fa2c5458d807b27463a0c560870d1a160c847a540c781b60fe43fd84d30fda1d340a383d70b4616bc2dc85bd00e6031c17e894d12a626e44368661103e2c3c57e92d71629207e4dc866112b228ec3888f55103e2ba496b8aec903f198423a85912b2a172c6a24661ab7e2c5a17ec0db07f60fe400b87fb09a61fb43a68533028e0f5c2dc85bd0b5e168c17e8b17160e2a6457a840b006a3974559953f1b6a2cea17ec5b90b46036c1fc87fb09a61fb40a3874d0b5e16f403989e7103e2bac5478b1513fe1c4433082fd2a7d279ea118b04903f16e42d180db07f21fec26987ed028e16f41eb874d103e3d2451d8921193622ec3c7954c903f16e406d83fb07f2005c3fd84d30fda051c29983d70b7a01cc57989d914b228745768a8b0e2217c434a803529921edc96a9337157a2a944d189a9065a0cac6da890f1042250c8f593672335031e6e1881f15e62bac57a8aed0e2214c42f880c6903f27ec6e189e707660ed4a9f8a47162e51945a18b25153228e44fa8a750d2a207a523cdc313fe3a6c3308531128624644908db5137222ec6a289ab9c962ac2330c661135527ee6e1894d12a626e44368531161e2c5496b8b1693cf370c4f3894d12a626e4461895910da14c45878b15162e37ec2f885d293cf370c4fd89ff13ce1eeca9f89a3121e33742b885312a0527fe2f88b0f19522c8a4fdcb17153235bc72e894308162b2c6da8ab293cf3a6c3dd89a319ba14c4a4f86619b6a288a06dc7fb00e6196c06d87ef0fe25074269830107320e4c0cc8dd088631fc43158531123a2f0c4368dc3086254fca9e8fb70f9e0e6c6d544318a6224645fd886d1b8601cc4f78f931f6e35042f89595164610c457640db8cc2196c2d785b90b7a279c4fd80db00ca01cc99c83ab13fe514451d43ab95da2af4574912d1515036e4fd89e700ca198432d85af0b7216f43fd807313fe43c4298862b0fe61d3451d86950e224bac4a68f4913b229645748aed151617c48e994c906522a9467f8db50756036c4a14a3b95e638f454b4a1b8be235224ffc91925d624745e1891913722fec51a8a7113e22c8c5798b05152e17c423a93531a920eac39487be93f7019432d85a30b7227eca9e8b4725d625324fdc6610cb6168c2d785b90b7a1fec2e187f10e9a18ac33287cf0f960e6c38685311b8624644fd927b05964cf414249fba67227bc75a869508d127be564869524e5279e03285b915ea01cc59285af160e196c5a186610ff61a544f389ef169a0e2c2f896ba93df170c3f8874d259d279e32d8b430d2a19842dc8af514ea27d451c85bd153201cc59285af160e1fec4f7897f13ce0c8c5a6927b159527be57a8919129a34dc3158db30fe5279e2f88bfb137225fc1978d4907561c7c3df49c39522038c57f49bd950a38f4552499f8d2a52fa330c5a3162e168c2d7865b15fa26f458a85bd151e1fec3a789c31582267c33049c3962a01cc58780e3170a243c67549bd8cb6168c58a86950b7a2a3c2d78afd0ff62c6c3f893bb09a619944cf87cf15820e6c47b499f8b46267c58b49ab94663c1a4cfc65b0b462c542d78afd0b722bac34a899f163601ec93d8d0b21f624fc5218c20933f168c2dc8aeb0cb62c542d78afd00e62c3c3fd87110be234846858db51552267c3f7830107260c5c78b499f8b461fec2dc8aeb0b5e2bf432d8b150e2201cc58785f11a42342c6da8aa910ae01920f5c1eb159526262dc86db2dbd05be34f8abb0f664dbcb6f81470db649c40b78aa092f700bc55f92d1158525c63da856e927b1e5423a899313162f0c66a95c492771b3c17886ca926b0fa4b7c4933a59a1eea48bc3e51c8123fe2fb8f2291ef0c84478cc6d2935223e737879c90f33eb4425481f8be204346b3917312320cac5fd8d48853f17c414f481986564da2090c639024101de666876b00ed204603584fb09e6191c7fe967c8fcf16c42c346258c6a18923f2c3b311f91c5e2b8856f2086467214cc0e30531128610690ca83f70f8c0ee841683ab18dc63c406595b62b840ea81fb0daa16e4b6f8ae70eae01948b18cf1136222d46f98e4b117a2a8a032c1fb0b7201940fd81d509421c5c0f78aba8e2f2a8c0fd81d515c21b5438b802f06660c848fd8adf019a48720fdcadb15a61c5c0178ad90fca1f9c56b81fb04062b9c8b186b083f71f9c56b87e503f62a8c2de8ad3267225b456f8ae115762a8c1278717062e32ac57387fb0cb6308c1eb8ae52a0226223f3c2d10fca07ec5518ae1062e093c56981250e2e00bc56c8ad513aa295450c8e0d04061ff4573916315ca1d5c5c788f71d5e3b2c196832b140e36bc417846f10111f96569871715aa00bc56c81d513aa295450c8a8900ae1f942d18ae100ca59e4551804b049e2ecc444888717f626e45fb94c915be0c2c57285f111fa0ed46a4869906563ad2032c1d515c22a2455d92310ffa1fec032950115c91f965448ad30e2e2b5402b81d515ae550423a840b0b222a8c48c89212cf2329c43088bb1576356c52d80e3081248623d8c6d519811e9689e8c9a8e2f2b6c3d28aa30e2e) (q (ReplayFast.packedGroup 6 0xd60f5801f09a61dcc7d691ac803f07ac2108307027200c43fd96df0f5626240a2803504620ff41b781c726061a2430c86130962052400f8d75019508c621081eb028a00c43fd8073028e4c5c2a7868127be3b120a2c03113121fec3d5842103d61d340098563028e08c41fd8fad0a9e3d0429d86812c1a05142f68cc7004612d421b8d2728d5158e3fd8031131207ac210830704be1d34009806507fa071c3448541093e0bfc66380232a023a9224fcab70d1a35c2210c7fb0fe104e60f587fb02721fc41839550827307ac01887fb013e153c7a0960d02721eaa12fc1eb00621fec32587ab0842127c04f854f04be3d0409c960c893f108432592f30ff643b43f88b9d093d10863fd803125e61eac370836905a107ae3fd865903d61fec01887ab06d2080c1b2801300ca0ca434683d908e6108223ec20b0955108654292b915510bfe03283d90f66108417f96c51fc911ce34694be85ff0e8c4d189a9116a2084b708411062e365c54241eb85fe07aa1bfd4bf154107ae0f587fb06ca01940188a27150e0d1c315864b1bc22b0217fc01303d61fec018856306ca0bfc63583470c56192c1bf43aba8ea268a1bfc065018e1a341ec837f15d64ae4545437f8d1a0dfc239847508de29844f0884b1d6a309c46088b31ad10dfe1ec839d0d1a3a845478a6113c23ad498f88f7075622cca088d8d16350d1e3f994891ffd0bfe0f580310dc25b7a0f5c7fb00625b7c2b1836500ca01cc4c481eb0b861fb41eb862b05fe3eb481685ed18421e44425893f110e229445d8597173640941bf961112c60e747e142ff8ff600c43d5898903d6170c9d89409002e0dbc3f6864b05fe5b7c03986030eea2dd403781e703461a2c25881491ff6343c38541eb931200c43fd87ab0ac60d940328013068e0dbc01181eb08fa4e04346857c88fb1fec1b28065202e196c3fd87ed09a60bfc23e41eb959e2a8439081ea868f1fec2b18365131201941a380128b2f3984565434787163eb42cb8347159d165e986857d984224fc4ce86ab16e2248a2b1c7fb26720d963f787ed07f2134a1a3d2711aa5036e30987fb21e6363401887ab1f8a011e9e38587027a3df2009cb3b008e0d1c01887fb0026051c59c91fb12fe2abc48c8c6b13122a549cb8af11c7a2c4a009c0731642158c06d8b3f008e0d1c56389ed146229b43fd806518ea07b41ce8013167240b42f68fc30c564c9c3f8401380ca01cc59085631182011c5638c751bd205840af815b073a233c3fd80310f562cec4f68a3106ca1a5c34c880b10e615f46b5836f0026103a2bec65b0ff607b40188c6b13123ffc315864b05950d960238ac7073a036c59f83470ff63084a5f88a5155e31ac1b24563808e0d1c2b1814710f1158e45a88a901b62cfc0238ac700621fec032839d06ca46fc7ab4365808e36342f340db808e52cc06d8c751676036c0328047158e45a40398b21068e27b45188a6d1f360d9437283ab0d2e1a642b188a9116a0cf419d95fb0172201a2b1c8c1134637a49198b6e875745a46f28eb51096308412b8255119a23044d188a51aa20e045b7833d030e0a54393935c86cb2cec8b489ed146229b459c8a331f5a1d3c2b186410806131c261915c81b7011c1a381471f5a317ca5c404780621fec3d58369155e011c59f8b3b01b6051c59c8a3313c5036e0238b3f00622cec3fd87ab06d22abc8ad8064808f1fec101807b008e4f7406d87f0808f080c03d87fb006a0c1c0238e3301b718ac165403580f61fec01881ed1c92134c3f68cf30e7a1de2018c03500ca036c1eb85a30b5e16e42de87fb00e600c45758b0f15fa2a3c2be8ac1225a038c58d858b1a160d9433287cb0756012458a458b8d1a111c62493fa8afb168c0188035148616f454785af15fa01cc58785b915d6036c1eb87fb0afa2c6c92d8e491a161c342cb457d9486019451289e114c217c47588d0b1b6a2aa4025824f24da379445988b70d322fec4468a1b04ce0aec13443ab944a27845308ac12d1a038c1ce8d2b114a22b460e889d188e37a41c085710ae617342e7828d0522501a17ecae91dc22afc1918c64806300d403280db07ae168c2d785b90b7a1fec03982fd0062216c45989190a6218ac1b283290afa36d42ec94111b0e00041d58a49152218b42f894370d2e10e4489457d937a366c0324365806a036c2dc85af0ff61fb40f69317220a1072018c2fd006a01942d785b90b7a1fec039836500622a2c6c388b5119e2bd42be8db5220a0eac57c457d954a440457c841d883a1d121b2c3291d6a1a5451d8a63152d00c623a803500ca0ca45fd85a301b60f5c2d785b90b7a01cc0188c6706ca198487885911ace5654524910f1806162c4aa88bb286d0d9606d82fd17f6168c2d78475006a16f40188c6700ca0ca465383d70b721fec48e892111de2f0c45d8d8714922834240910f1b3a43dc9a98a851b6a44142ec8a8722d215f217ec03500ca16e42de9191006a019434683291d6a00d403280730ff6168c2d785bd0b720bf419485310c561a3406d83d7116623ac4a69069181e397c4ec8ae915da2a2c318810d14b621ac8b98365157a311c23b8eb716da035caa342fd8d1a0bf240fc44708ea3974247877d0d510bf648c80352b220192063c6610d1a2dda01ac147103e3eb406380db07f60fe400b87fb09a61fb43a6853307ae) (ReplayFast.packedGroup 6 0x1e6c4c9898b05aa2f0c5c18ac11b461e3c1ae83d727ba2b12063caa100262b345438799018e2b0c0398c62818f262c66a8b83159a093c52889d1018e2b040868ddb23a652da063c98b186e0bec31580c719c22b4217dc9931786262c5c182fb021204140818997104226345fd87b3049e29444e88a15060202441ae878f06561b3c6d1846b0a4e166c1a28abf0b3a2b121a2c3110be22e1481a81272bbd0c0652889d1142a0f5c78883e10fea1d343688ef308d6503c2cd8abd0b424fca17dc24f06c60d841eb8f110f1e031c77a8da2818f192c562401386de004c0638abd13422b12063ca871542102c5608ac5018e2b4481c82fa80272b140098c6285ff1b843d642fd8faa3c4461e42fb86de2a840498ac71e060042142c7d518c509e61279657218d097e12f89df08fe09e212fc3b306662c145918ab114e228d412f88fd10460c5c4d2899d13522da44bc8c3710422d146ec81b1050a152cb038dc70f164bf4626862f223a1c9c58a883b1202152424382d0850b2c1412f83b316d22d140188b2e84f31c4434a913a84bf097c23f42319a5a11fc118825f8be22c944ef8b2284632c1c4ef8b0484072b440f5cb5516822d3c60b8ab88273156416885a319de1ff4011803102725bdcb58802f03d601948b18fd70eae160c67889b710420e8c52b910108fd07ae2d196f719de1ff40118031005e07a40e9824283d343b411982a906923d6c1e7877a83a75764a95814708fe0c5c0e985f11dc2542c58283e510361c442e5837883a72c8caf4894b1d19071e9638fdc828f0f94a9594f119d226c438888b51be626aa09cc02f05a25af42d18cef0ffa008c09280310dc233b40a28f0d07ca04e40a396911dca0e6c0b7d3d721d9051e1ab8022828b2d545a0817916561a342f88d2682731ff459f8d3d165100d60d48d1680631fec01880132dbe1b540638cc705a2004c3fd80c70062008c66396df0daa1b5c0a2803502724ce43a7869512c104e60098e83006a051401880c700461fec66396df0dae1b540a38abd154204e45674147802600d40a280c70062008cb6f86d70daa051ca2c8aa4828f00d401880131d06051406380232dbe1b544ef8af9064225b201ac14500261fec0638031006a008c66396df0dae1b540398a3514e227c45918af315622b2423a8321049e051c1b28e830e9a2d1c4ed86d10e4e1ca44a6895518ca26e445d853f1a5a17dc4194147849e0c84579847513e229c451a80652a2a0e746ce96b7116622dc34b8699194e22fc5e189cb1eca0e04a7294f31272057c8894145806a051458a403580261fec01896df0daa051c32d811d03da529c01a414580261fec0638cc7158200c4b6f86d71552008c4ef94c91636255474188bb2b55036e58a93bb1ce1031e00980312dbe1b543fd80c7028e196c08e9489294e134c7ff40c7802600c4b6f86d50ff6031c32580db068e50743cf40db80621fec9cb40c7802600c4b6f86d70daa031c5598aa9154a2ac44838a84818f004c01896df0dae031c58a8b1727760c5c06d95e903a625da06dca8f002600c4b6f86d515d61fec58d8e8324b63634032968d15822bf41ce8d2b01c622b4623885f0ae2340c2f681d91efa2282063c0db002600c4b6f86d5018e05145458af50e9e544c57c8e8324b636340328abd05fa0c8c1ce88f0828b036c063801300625b7c36b86d50ff6051403283651d061d348cc8c9b0272254c4368660828b11d406d96b6827344bc7a440c7802600c4b6f86d5018e2bca06dc03100265b7c36b86d50d2a2bcc5588b15018f102c54b401f8eb63fb2009c0130ff600c43d583692dbe007c370403589a6005c04f8ff280271fec00987f10ff600c400f81eb0d863ffc04f89808027007c12f81eb0c56134c3f58773060a0c0406389ef0ff6007c3618fad04be004c06d8dc3006a01940a2813912910516223843115d5036e3fd80310f565b7c00f86e104f211f2063c01f03d6134c361825f0ff600c43d596df0dc209e43b98fad06020bec3f5862b002617b4063838b0e8652c406d861105ba0e6c3df89a31be646b4a9f40db9f5a370cb5d960316e2349c4d1890f1249031e0f587730602007c12f80131b1a3b1401a8065078a0e4a01acdc31f5a0dd499c80c710922ee45e1953f073a0a1487d8468803f07ac00f84d30ee63eb44c4803501b601941bf80db00ca1fec01887ab131207ac00f84d30ee6193c328825f0e9a004c101929505fe127c6c68e491f7207a40a287cf1d8a05bc953935e828b45f40378f7c81b71fec01887ab03d6007c26983010fd6193c328825f00e6036c0a28203252a0e4c1cc92a107824fdc0bd85510d1605be2428666828b07ac00f84d3006a26243b9874d00262b2c55095cb0915036e1ba803503d6007c2698301060a1fac009803101b60514565816f159d05163fd80310f560e4c1a2847c806b00d44c481eb003e134c3b98fad00260514032930d06463ad48a588b32c21051601a87fb03d6007c26987731f5a004c62181398e1a4e341c54035806a256c493813900260ccc4c481eb003e134c3b98fad05be18ac12f874d0ff601cc55489cd149a28445558ab1156655248948be50e1e2adc26284c7098605141ba80db06422124435894506420ccc10b821f052630ac44d88371026023c0728157022620e20a2c065205a17b468d41399346))))) (q (q (q (ReplayFast.packedGroup 6 0x2a045008a45049e082c54f81c515a20c842ad8b2b04fe1a5c34c8fd7062e24a41eb83e307c20f34a7986d116ce1d3440587050e0e3d9c05b82a1085a2e9a1e6c3b3129a25544dc88bb104234b429f84190bee0a5643a81e083d306045a082810b5e02c41018155027207a2140c18116820a042d180b1034a080c0f4c0b124623f5c87681e90782159a140c155034a0d6a105cb1d021a11d41278d67230624843c788bb0a9d069605881811682080c0aa8139161a2d540178b2b0be22bec58e847515722a045008a45034a0dac105828111662fec4dc937f1c7d0a063c7824f0a7e2ed41f183e1107e0d1c3ac8e9c8417360440e894c834b2ae45868b55005e2cac2f88b1d150228045228ad1034a3e8c69687270e5203944d18833116a14fc8d642038ffa3e5c20e418181621b940aa8afb157201645008a4504062d543fe84210c064c4c032839b15a20c5c10e89bf115622946538bb9111a2e0c60e88cd232e334c1328a9f0b7a04e48b18b1d2bf6091c125840f0206044c0ec81491012204c0d1887111360f345ed82b103020a5414042038d3e1ecc0aa820b0ab2080c0aa81c506b5082e586802f028907ae15484aa82ab082c5a786c316821ff45aa87211572121c5008155177232844d28975239a4d620aac6c304161ff40f58ad1148a28045408ab9090e2d045aa8b4f01621b940aa87210d1a16e464190770d52083421b85cf0f720e6c1a687a106d64a5429a91808b9f2ae45a7831716aa1c845408a01148a26944d489791042173c3c691cd0eb613c42a48901120620ec5cb81db076e10620aac3170e421a3403283a323ba215c15a89a3134a26743ac8e9512f2307464190770d521e3410884f10a922404481889310762e5c14a83dd02aa0e12105c6c30bb22b44058931316aa2ae41278b41169e32c4106872109161d347eb80b11cae2a7c105802f161a0c5c5aa87210d1a2a045228b2b0be2333c6939337134626a42248441065a3a5441091492475082e25582a91ece0c0c1054743839a007236fc4ab05522e7c70245d981621b0c19981eb0842176403246c38daa480c36a8ab90ffa2d545a780b1062e033435c87b10d7610dc0178b0d041a2cac2f8824f05491a2e6ca88888d131084058467f8e0e1c2429b84e08bb317647c246679eb61dea332c357155d19061d985f10c5e313230cc0650bb3045c14245bf8b7e15b42ec85dd004616fc2b688d50bcf00bc0e945dd805e2ca22dfc5bf0bce17745858679135a0db401a45dd8bce02c41cc85bf0c3219e44d6836d0c820f9456485dd156119064d6836d0b7e008c05883990c82196e1f28c552a91190633c8285016118660118399160a1c441f287db135e26e45b781ef12f5179e2cb8b008bb302c42ec85f1004616fc9d081468bb307bc05885d907322b3c19081a919f61f6a2ecc399168e17c41f28a57076607bc564457da65202c62be8ad1169202c4a2a89a28b9f371c5a7457d8afa2ae405889a31be62d24a648b4e8afb2d2405889a31be615f47c18b37169e16e42d18b888b8720046da457d86d202c44d18e9516922d3c5a0857d1dc62bec87d8559161915f65a480b1169e268c6f98b1d1e922bec62d85b9166d02c62ec85c30b9e2d545a48b410d1e15f458683990bce3aa41b48afb0ab202c458e894d1935179e2e78b55169e170c5a48f1b076a2d0438787b703221a3c2be8a81140229141cc8ab90cfe25dc4ba8e9512b24b6c9a08be3042220bc83084c710120cb442545d98b9e2d545a485d9169d173e5a48b4f0b862d042be8b0d166e16bc3fe85cf15a2011c6c68065237e211455c45cf8afa2c3459b85af0ffa01ec5a787ab06d2519a2e1c57d161a2cdc2d785c30ffa173c3d345c396922d3c5aa85c30bb3552456845c38afa2c3459b85af1f0657622cbc801182115f659b857d050e2d5459585970b86173e74186d72551170e2b68b49169e0e645a085c315a2173c1908f008b9f0e645a785c30db6284a2e1cb4900f6170c57d86db28cd170e03d80650d1e2a045008a4521f6111c49f894712ae311c5f291290ade0a3414884ed098e17ccb51459796920e6482d8afb0c422c742cb8e8324f64e948204597963a2d245a08b4f0e1e0e6499e8afa8afb2d245a787110ada1edc2f894a08ac72bac58d8afd1d362c4a2a7cd63163912d6aa48b2e896326e447e449f862e233c00c81fb16cd121664f8bb2808f16bc3fe87ab0c263f1487980471b19070608581c088fb4c2459c415186d616dc0a88f26873354ac23e8399169d11f6a95874f169200c451b4469969a1d3c5a344318a962d3a210c7fd0cbd0ff63a89128861b0c341f387691af90f16107821906ea29d44fa8a39078a17d42fb846d105e131c4498293079e26bc4db895910421bec3b383e925bd0f3e312883b0ece44421e2ca7513ea28e410c83750dca34b44d1899d135237cc61b889d104218941e2914904c60c7a1e2d3b90baa17440b186331eed0dfe1bf839980622cc21bfc06514ea27d451c8481169e0f7c815908d160e22d4af7910c869303a400486de868f18b4318883e860341ec91742fd8eba18cc65142fb88ae1afa063c07f0e7e4c2a009c013159a031c568903905f9031e0638acf1542004c566830105f50d163f687ef07f2259a180c79b13162e0c6ce8abb158a1fe432f927085f7093c52889d1142a) (ReplayFast.packedGroup 6 0x13ec02d83a906463ad434e871f055512b658185f116410e1e3468b1286ff28f44fc8b6a855722fc7ea86ed1f420e1a043cca707520c8c1554085810e02144dc8f7300623a3a1a0c2c327fa15f2043c08500ba26e45a08f730e422d3a042c05d010a021c0398eb9005d0c260188b1e810f017404280870062329c3d9832320e24f342cf85b30b6e2c445498aef1d6a2fe410686951bce2cbc55681230cd1021e5fd8b2b166e16bc2de8b0d0be21812042cca7137202147b98bf90e1a3f32042c05d117e329c4dc83a906461b5c0aa85371ee600c43868085095a3c6c19e87bb165e1ecc9e685ed0aba0dd4069858708be19fc14596b50701021602e85370f661b5c0aa803113720ea43dd93cd0ada3dcc27d805b117e329c191833306ea48c41bf812518360cf41d38f1b21a620dc40a889b10a60d22041c08902c9017e5838d2b090101764dc8b6f1a5a13ec45f83df190e0614191908100b60ea4653833d005220dc4418bf9000e15f475a405b80b629e402e8a81006229a202ec30914ba02ac05483a907be10544658c370ab22984720858080b7017c02d8085010e017404183412dd60c8c50b45818ab629921a0c30914ba3fe421b845d0f2e264c4779050861326e4721856d0be22994184802f14f10c2619183a90be226e47b9870d0f2629946538bfb1d6a160406e8341041a1a8c53683091fd21b022c0c3231d6a26e47b980850106016c45f858110ce225c0b282b92ad516061918eb5140a2704501457d8d461ba22b3c45d0b5a161c2f692070d7d14e61d48323067a034c69580d51416355c8278a2114621e6c516803f132623bc2498a1d08ba16b429c8d2c8abf17dc5b4454fa44215d229bc0730612055436b83088a5b4b2c87644bb8f2a30a43c644b18d2611fe1978c20885b1cd46098885210a1f2c9b886d91a190f167d787ca861b20544198869101e107c91041898312063409a4281804219fa12fd3512d8108c654e8b1b021a3ef42ee409383a6121c0aa802f19da08c404987570fb226c44d789b31be626e4461897904be27f45208a7d156e2cfc5949357062e371c140878b0e461c9428c85491202240c41d8b970be6055c2e9425f940e36bc1ab8a6d164227b46b585f11d5e1e2c87585d0812733b40aa802f00462c945a685f10c520194049952b048614d41cd855e848700bc011840e812705545598093167508c60e98ced02aa00bc1188a3913ea29d45598b3b09022c945a68b630d1a18d431985f104be0a0441d882f273e090a140d6570eda0f9c64e425f8e563494b07424383be0edc49942318462074c0aa875706ae2abc1f2824f0fb62e3c4d8878f0f0d08c60e9948f02a9086680391030c5e082e1ab8b28840b453c59441e9a20e09cc4d841d383a608140f4824303a609fc2d380550daa121c0aa952b005e0a0411889fd148229f455b8b29169a2c2c54e8b47062e038c10582191be6097cb1494270be617bc235882f09760f3c2a08d1c84332d3455b831714fa29044bb89b1043250aa12fc90f1be615d495596288463097c5598a992bc62c1c5928b43061a038c2f883b304621a5491589a3064e22a41e290d885032b3c5508acb157e2b0c9bc8ac925a23b6c7ee424384fe074c02a81e90daa0554121952b005e10b41408acb157e2b0456193791592310467392d0885b2ca45a68b1b168e31044d8890f19ba5604abe8f1d279a10dc2358ce285030a0412f8b070c822c92140c25f162d090e01781d304071b54091820283a700bc0aa82812a561b540f481d3085a090c2f38b2483a7090c0e98b06885b090c2f88147273e4a2c3ed440fa73e14b21e6cb230be22c121adcf3515f90a0606686d50d761ae411d823306b6116c0408453289a0a04950816d82da0e52140c27f03d2033436a86b906b600bc02a815500ca0a042c187070e9a14ec2998d15097616e4991435b805e4964af0428180ca00bc0aa828b0b060e8c14096e1160e2c9425888b285030e8c140847f10790a0618b909084ff07a436a85bf04fe033401786bb0d72116c22995b70cfe46bc92980a124b109fe0f485bf040b1b54066802f04071aec35c899908b6114c33f41e982aa07a4101820504fe0a145569329004509fe1b78f0284331e2c88e92fd079e13d4884420baa460ebc10c897711520d0a102c1550daa07a4017827f2a56080c34f84871ede0a041058a6913d228b458f8aad16022a4c5888ac5179249847de85ef0be626c4083890f1152337410285e31aa90a0610186d503d200bc13f8023155a15f4562427fa7c61cd44cc86b913921c22105cb1f16022a4c5888ac524c232b46a042038daa416a0f4c2870daa01ec0aa81a52a56019467889b106522fa20d2d3e30e6a46bc35c925908b6114c05092530cfd060621b908482ab2cdc5a780b103022d04066820b02aa069401080b103022d0410181e9005e0aa495287070cfe14dc2f0929b0ef5082e05881811682080c0aa81a5019a082c4cc8fd7254a1c1c29b877b060e4a6c8b394aa8417069401080b103022d04a7686bf08be07a4154867e83d306045a080b104063f5a0aac1a503d202c40c08b410406055410582330d761afc3d093ed069a160435f8021217a53f4952849a834b12ac0aa81a521da0d6a105c0b1030203345a041e982aa2bec0c08b41050207a458e8475016203341018b551572)) (q (ReplayFast.packedGroup 6 0x4e6cb26403986ee284401e8039007e28e43ab86d112aa22445d9437786ee28941d4862314290ea61bb8a25094e29041d48a450ab228840178a290be2129c520803b1d250ea61bb8a250dae4bcc5164377877e28a401e803b007e0ddc51e83a90b2a24745e186d1084a29143ab8a38889f021c212c03114590efe143837714790ea6516862f0062021a1bbcb7f21e10c6e1959528847f1d84a8b842306f108f65898d67152904061fd839305420e540b4808109ce3bc4080841b063601cc5ba87050f9a1d343fb87f906ee0ea42f68ec70a1214345808ef121da1e544c9888d131a2fec1c982a10ade15c4069823d13e60d3c11f85c506e608e413b95dc847f034c1a781251e9e08fc34f8a53090e113446e882d009e0eae5988aad28f62eca11ec0a70f2a26345fd856f005a539c4c58cd513262f0c5888b31163e2b143d78ef3191608f21d4c1691efd0dde1fd839502d22dd43e687f90fee2cca18dc2a9054204040b484d50101083e6038b1a836f04cc5b884ac82674cb43db40ad8bf23e02055c08726de3aa478640a9814e009c01c8b98814f029c1078a78814f29d43ce89971042264c4bc80a714c229a405580a9216a0c6c3a68a810c9639d43fa40a78266029c52680ab015a29d4534837714fa1e5c4c9899712f220843c681b70e1a1c841d48a5086ef02ac05683770f2e0f641f2899314aa2a044bc87f90f161d341b243a998e229b21d3d3c725c50e963fc938c86ef3244b32413394b211d4099434984421ab218dc75706ed0aae87a822b09550a267ac8a3e814f02ac053908f041e306453c415180b20542107ca7514d200c45408757216a473c4b941b7876652f20d2d3e3036e493439a86b9235e069428094fd1d8e59820dbd5ad187505563fe86028267029c056907d092903be5948f1d163502c605885f70bea20da058c7bb0f6e0edc3958836810f021c0aa80ef166e41e45aa80b1076616e4586802f165623f44d19439153e014c4d289791d2a2d3c36d86fd13422d043908015190610dc10686dd23c20a22077c0b102aa021c83c8b55169e36645a087210db61a340db40b182aa021c59b85b918b62b42043c155026602c40438ad101de4332043c1330162021c0aa86d7041e2d54017831b02463f32107c1550dae2cdc3fe8885016105163fe87a882672bec0438b0d005e2cac5a08b37169e02c4099814516aa10849898a2715ce2b4454f818581c6162a0a2c5f11d3504ce043802f161a2cdc3fe8144810b021435d4087966e083c3fe8b5501622d3c2d78155030a22f4568808716e204cc5a0408782aa2cdc2d78185117a2b4410787fd16aa021c4d188a9258a083435d8b3702aa16bc0c288bd15a2268c72d8b40830b2cdc10787fd16aa2d3c0aa86d716821c840c28ad10692268c1558e95153e320c07b820d20310d265a7872102aa1ee41cd93d70aba025c9c442ab8ab22c741d58afa841f2cdc2d78afb02aa1eac3d383690dae2b445a085590d1a2c7423a820e810f2bec2ac8b1d0556021c56842b9927e267435587b9041a0e6ca364087810e1a3423a869f0e1a2cdc2d7815505720ca45738689077e2d54ab8874b0a1e161c25580f727ae2a7c1cd947522d90ae6610886b127e21b43558d67041a43d454f42ab810e1a3423a870d166e16bc10787ab030b1a3459b87fd0309083e0aa836d22e22a7a0dbcb3728d206165aa91e516dd021e5a081230161021611684aa810730943cd405b810e01740428ca707520c8c19e82b91572083c1d28a0b148a00ac041805b13723dcc3dd84fb031e205493e892f05563e542fe869b2b2d02161308085194e26e41d483a70f7502263268016810b0c8c02d82b9005626e41d487bb1ee613ec2c14083994e0ea474f8089117e26e41d48085010e3c6c86987bb1ee613ec02d85f7005620dc44d853902c2220c40a8853041a020c2b68721194e0c8c19983751d6a15f41308007294a3e745228b41209e0cf43cb84252042034c1a489930ace23bc84b8afa8113020c2b689b907521eec7b984fb21a6016c65382b90056571a041c44f1372021c7b9872121a60ea478d87bb117e0ae40418b0d000e02240c2956b0a7207d403c8896811300ac4dc8f73075202243dd4083857200ac4dc83a91e36016c45f8ca706461c0c43188930a720cf44dc85231ee622fc19180dd1d6a05940db808285730ea497d4083ab82321c04182b8889f26e41d48087194e23f458689dd000e3a7c4dc83a90f7617dc7b9808989f6016c1918582810f016c45f8ca713720ea419180731ee61eec27d8c1b17f20cf41d382c3102a20dc43488831136021c2278f1b0a7202ec044816511fa288475a95bd0af9022604483dd21165702227cb2511fa2c1a043cca7064626e460d83a90f760e9c02d8f7309f62fe4161806d12ca15b4830844f14720aac043872e889f26e41d487bb194e0e9c02d832318363dcc27d8bf9058620dc44d88bf1e36113c29cc3a906460e0cab582eb2115113e4dc8f73194e16045fc82c307521eec1d388bf0646306c27d805b102a214c41b889b067a15b478d83490e424184441806d11ba3ad42be81f90d2e3e8422780390a7116061ec85808b070d0475a458193721ecc04280731ee62d2c3908b3d06660dd4a05870d117e570414587070e121dc492c8ff88a6f2c1c3908b02855726e41d48f730f76) (ReplayFast.packedGroup 6 0x12844e149a186d2268458f47d38fa61ff458f47d38612021c1f287d313962c944e08757094e36d43ed959519922b0a4e5cb250612021c59487d315220f943ab87db136222d46f98e4b155636d4b678ac28fa740a47748aab0612021c1f289e5049e270459487d31586383442c8b2493832aac59289c12652019403d828493933d2458749c186520fbc1e8441d9f2e10724dec99710424d943bf91f093571d5441b491397ee335448949898e7214224c0c28f051a20da4bdd435119d126624c8a9c92c711748c0494f86d6258a46fc94f0995210e7c394c88f933aa42d992dd1cad04fe22e89ad0daa46042c38d99027d197630985af0ffa51a492887c923bd13a601892490fee197498b93b08217108c28f89790eae1e142ff8783062a13a42a489011206237c2c1852308f6055c0ee83e90216210a4b9c4d30d0d05f60be84aa92db0d9ca0a496381ee4fb425549618cae167a4aac70d2c3112165988aef1d762a4c556804b0909254e5498b11021a581232ec65d002e54ec3f844678b0e3b1c23384aa829b03dc1b385b500a64eb40a6494f91a6167a4a5c0f706ce4e2a09fc13f00a90526021814892933d842554945a35e1afa494c5832211044608885be899316d42c34005800a0b8e34a87571fb21f644d889af1be62564365851f1ea900166258dbf2c8a0b8c61f81bf0b0223ec2cf87571eaa4bbc62787b90f6e064415b84ed0b96148c00284c885c71a543ab82e3136643bc94c82eb125257a2171c75712f22f0c3c282e31b1d250e1cc905486e306442f1426f94661eda0a5c14b029209bc1b8493996a60fb45a049338eb6512a498d1ef27ba1dcc3b88de2925f0ddc6104929aa9e25d2492cef30c0a32e2491c78f13162e0c16a853f1e42162a490c98b19aa264c5e18913ab121642483c5c50b15141e0438f6f19c226c466e8b110b1e040c42596350046021c28381d30d1a215a283c36d0a0d23c6af38b1091d72ed4280441d9f821b5c20e48dd97ee2e0c7254267849e012c487888b1be6099c1348ef30576206a463c72f116a100245ec5bf0a1122ee77d896a9157111c5f986a90586201a44bc3e5021a4c044b58ac2912320cc65942c993ca0b2459048898b06142243cc02310b70f9442cc75710b22aa41278b8f1c5e1f6a42cc8590eae093c76593b31c1e26c445a8df31c95216655586b11549215e5579329158d1e463c88ac10d622b0a3c8c3210d1a308449f8cc30f21215658d81a916521ac457c4853a536101218dc68d256d08664d8878f129d02c6803862f04322c9201cc0390635029e05380b086ff029c1bf4341814e0d02422c0a724f90c3601c80a70619127e01c80a7093d20fe01c80a71bdd0d1e01c80a7068d204601c80a710210a7e01c80a7053d20ee01c80a7247109e60538278879f00e405383ce8e2f029c01c8716803f00e4053801e87d700e405383ea906f029c01c93b88c8f029c01c86468e73029c01c87388ce3029c01c86708b3300e405385988fa700e405387d2906b029c01c8f428a5f00e4053852e808b00e405380448a4300e405385208acb029c2b24655814e1952419c039014e408a057c0a7015d0066053801888db029c01c846c906300e4053940e905f029c01c9208905b029c01c8a08903700e40538a1a85ab00e405382d48f5f029c01c87ae895f00e405384ae902f029c01c91f6902b00e4053919a902700e405390c4901f00e40538f3c9017029c01c9676901300e4053920c8c4f029c3134807814e564a3fdc0a728611fce01c80a7213d195e01c86568fdf00e405392f88fdb029c01c90308fd700e4ab2438d814e00e41c647bf814e50da3d8c0a726851e9e01c8fa68b57029c2d547a180723e62398c0a70e611e7e05388588f23029c01c9304880300e405384008f0f00e405388308593029c16447798072506a19ac0a700720cd23bac0a712611da605380391a251d9e0538d688ec300e4053966c8c77029c01c863a8e9700e4053966a8e8b00e40538fa08e5f029c01c908c8e3f00e48e447038072029c9f046fd814e4e42376c0a721491ba6053803926c51b7605388c68d8700e40538f908d5b00e493f46a380724a12344c039014e48f2334c039014e490a326c039224d19260538039247514fe01c853e8c83029c01c91468c5300e405390de8c0b029c8bf45fd807240ca2bcc0a7007215e22f3c0a700723ea22f1c0a720c1177601c80a710a9176601c8812801f00e400745cf8072202a2e2c039101d16fe01c88088b3f00e40538b668b1700e4053883e8b07029c01c883a8b0300e405388168afb00e40538834811f00e4053808e8acf029c40a4539814e20da036c0a700d914a605388328a47029c5cb4509814e20ba281c0a71fa1140601c880689ab029c5e544ad814e2db224acdf51cb9113e053803913c22b04554852f163510960538039157a2be44ec852f15490efe952850305010256053803908ea02521d4c48127062c921bbc32915c502265338b3a807f029c01c88bf06522dcc7a283ef1f624754912852910aa023c05f889b1d6a3b541c482b7208d00f6324808880770f0c9714039807228f401e803b0f2e264c4c58bc306ed00e61d48425007228c4522803d007e58c465b43a9942a28e42128a45007228c401e83570eae32cc5208bc300f626cc5b98a18807300e422743779706))) (q (q (ReplayFast.packedGroup 6 0x160a0f5c287162207ac5778205166203344d182b5155a435c316863113d2233c3db87bb0e520edc2b3850910ee160cac6840b03c107ae1438205166203344d1821b056a2ab46968ac51622435c316863113d207bc0f587b70f762a4c4858729076e2e0c2848583049e0f84773421b9d022cb20f5c0cd13461b543db870d19821ae48688b00838f400c57740cd850e3dbc59882b5155a081431588b504362c4431889e9058e007c3a687f507ae03344118ac5038e0e8c1da83b700ca148c12784e71dce56dc54941c7850e3dbc59882b5155a081431582c70e9a1fd41eb80cd10462b1410d8b110c5a18c400f89e9121e0c5c0e381eb00d2227c466880f082a2a4c0c3894f27dd07ae0e383170a46104439387bc838f0c5c39487bd082103361438f6f038e086c15a862b019a0b1c3a6870705161fd41eb8205162218c4598801f13d22ab418b93230b9a17d42fb8523076a104446688bf070a07ac03242c7850e2c446f988b5056a2ab4725820513d218b43188aad1b460f8429f858a84372c441438f6f0c560ad45568b31165a1c8430a87b7134a25e46e3874d0fea0f5c18b89a910420b1c8f8821a8b9722542cf42c7856a2ab45988b2d0e4218543db89a512f234bc74a965a84370a1c102863116622cb439082b5155a18543db89a512f234bc18b906b1b8e3a5494085cb16023a6c2a489011206160c29182ed076a086c16345cb850e3dbc31582b5155a2cc459687210c2a1edc4d289791b8e1d343fa83d7182e2b1474a9281116a172a30ac2b5155a0a1c1028f6f16622cb460b8ac50e423a5494088b50c564c8c58885f50bee18543a687f507ae172e0cb8287040a18b4318839b076a14242c1918905e2172a30ac287040a2c4431686310bee17d499182b5155a2cc460b8ac5062e38941cd83b50a12160c8c4824b07c2172e7738a92838f0a1c59882b5155a08141cc8b2f0e22071c5968dc70d1e25d44dc895911f21eda0e3cb2f050e0e6445a82b5155a081438881c726462c442e585f50bee18544ed8ac48c2b27a44a78a93056a2ab414382050c5a18c45978711062e0e646e38edf12ea0ed44ac85090de6160c086878f2249071e59782b5155a1c440e3443f92f23f7215ac287040a3dbc15a8b2d0dae2c44598843f158a0da411c82bb165e12d44878df31e922bbc1a889ad01a64c8c9f744b58e22256c4d18614887f0a1c1028b31056a2cb421f89a3096a1f940428b00887f0ecc14382b5165a1b5c7b788a906423864425820d0d2a2cbc15dc11d0d750ad634682b516624d1c56242b5857608341308287040a2c44318862d13d22cc43908c83056a24fc5dc83b5076e2fdc4d286750f6e160c2fa850885770da41308287040a2c44318862d13d22cc415a839b06990ad6390868d0f720ad44d189a50b16160c74a884b12f2220401c8901002a320c4c2843b087e0aec97f48358d9a3414973480b81ba039445e4749936222d44a9467796be51d42e589a31a8918865988aad279253e22bfc98d1316443c5c187be897b4ddc3be8d3e85b7397423a874d196e1c1c1228d4c851345ac57741c9a6325b6209dc7c50c26068c16d80811efa142c34081c90aba4fdc34081a3010204ec14444a188ce034c2bf86bf0fa208341cd8da886131e5c5e786ae839714e4451414f8386072c0a742f78eae392a16cc2050f2a2c9a164cb1f13ca1f3c3e686031d8a1c3459182d9059e371c69790fb1afe1d4c300854915b2240c32a91b084171f34769910a840b0c240aa41978e420c5c4eb41558082202c0434145869e0d347228397225656cc0cb801d02f603b205ac75d0b3d01060208b250f66055457f84a1016a2c7c0188d9f0b72168c043814515d902d658f82050db62bb40208b2502aa2bfc2508b2100621ff463580870f562a443ab836907ca2b0c3ed860b136202d459142058db62bb40208b250f66055457f84a1163e00c42d18087028b2c3c3ab82c8808305540208145279905562508b2102aa2a441058e3482ab12845908b1f0062021c0aa87fd0409055601880870b5e128459087ab06d22b0c2ac8321161e5a9c71d404189422c840208aff02aa2b0c17b8e1f1c6a2bb45488b25163e00c42ac8087161e1d5c72e83e51b7112e6291801e82ab055417bc4a11642082e5928b1f00621ff4105808682ab010457f83690f5616bc58f4041963e010454885bd028a1ff48df4145964a00c404384a104162c82020c15515860da417b8b29163e1ff40a28f090f5601046ef42f782aa2b0c17b8aed18b616e458f42f785ee2c92204d3850fb50bde2508e9b1641055607184a116420bdc576900f122224545dc88af197a2ca459290fb16462c7c210815500ca0e6c5d842f7a45a2ca46a0890b122a2e0c43088af05ee2c3c071921914b61024a4d42f78db6188458f41418cee1ae425e81411a221d220a0c6b9097a12e439b90ac81fb0a8c11c8f8305ee015c0a09018810b1b5c07e808489430f44184808687a32c9425083d090172c941e8c75715560f9412783d1043308643ed44a18942202c15188351586268402b82f784721b5c1b482f6934320d456189a11f0520d641a96f7134316f458f483590161f4c59489e51386204a405c4a11ea2015c3e98b29101659e4561480b95222794199880b00222c3a250c7d316522794a2189a115860f941908813106a) (ReplayFast.packedGroup 6 0x26cc4bc89af118622fc1ef83291bee0da4143815501de212c0ff80e3152e2a345428fd51c4e548c85081ea81c700c404380650ffa4c4c1cc8b73136222d41b496110062021c03287fd26260e645b989b1116a350c0828793114e0a1c0aa89af06523f541b4884b0d3a173c4d98979118622fc416923f214207ac861405f808200c41078065006a1ff456593131686017c2d187ab06d2267c559405f89020a1c0aa808727062c5a020c20f00ca00d406d8031010e010414387d302162bd432e848113ea0e7419183df160e017c15a80e3114a22b48138c37183a311c6f483810ae6057c0b085cd040210e43f185cf05da1dac2cf410b8062021c032839d06460f7c077818505fe042c95d839916e618344d889af136e22a445a88bf10425044695838108262a2c54b8a8f051e395440442ff8062021c03284a7022d06160188087197e51a2020c20f006a036c07782ff1b1a00c40438065073a0c8c1ef80ef030a2a545818c7301c622946538c37183a23346f490b1155e0c0414380408603409c2e68ce0830b019418083d1064600c404383df01de0a1c0aa831b15d6061454743d186022ba457e8031010e0dbe1438e5902a90c06199801181de004217fc20f00ca0e741918031010e0f7c01a80db01de2cec24082ff1b1a182c58342ff80622cec0438399050e2d0c0aa868f056a156458b862f26910ad6636805e841f00d406d80ef0062021c03d842127460a1c741804707321c340aa83e5041e0c8415a8b3b1686120457a8b07088e1a3c5d442b586420f943ed89b1121e22a4ad882b516722bcc54b8b05088e355215ac3e5136222d46ae8321136e2084454866b136625e474a8c37135e0ad45818a8d014a176c5f6921f098a130c1d886e8856b0c847ea8cfd1d6a1a3c34e8a9515e204140e388bc841f2b2462e88e483d700c404380650e8a07ac377828f0c52175431a86330be622220f5c03100ca458c1c441c78bde110c2a384c309f905064ab8c210de61bd419784c7098605020d0c4c709860a440a0c28d1179042e65f808681df03bc3fe85bd006246fc663808711921862077c7fd144d036e0188087006a1ff42dc8d9f0daa1b6c06d8cc70046215c0188087050a03bc0188087022e019421093a307321c343ef40ef8062021c55783e506421a343ab956281b700d401887fd0b721eac6cf86db0daa0a1c0aa8487010e0dbc03d931300ca458c1cc80ef01b6042c315814116865894b098ab28283458c5b989b12b0e22d46f98cbb2c2211ac052859b02064cfa085c7e3136226bc4d989b51d2a22d44ac96e12c22561cb2383fd0e1e0294657810b150903be7d6862f2c0100d615a80ef0b4e071c62d8acf028200d459f83210d1a3e2c0d040ef83d600bc58d80ef028205545aa96b924c103be58d814116aa26c466e80ef08f200d459f81eb16162c6c0a081551362243c24b8b55041e0f444d989791d2a0bfc5a68b5513fa5ae42b28300892f112487243d1935e230c4d8890f0be615c40c185d285ff2c6c0a0815516aa26c466e9179136e20841078b4d006a2cfc4fe85090352044c08a871f0f0e580488d86dd08210b1e3128e150b3d0ad615a82c70b7a2cd2151c2a303c10b1e1e881eb161600d415a953704c251ac01a836b05fd0ad601a81eb161654dc57c8b3f02822a740d4802f0d1a055415a832d07a2012c1278ea7058e155c34485ef0ade348448884f5092d0b1e84a846f11d22fdc6c042b5806a07ac585953715f20b1c0a0802f02aa2cfc3468b5513fa0ad475a8eb11842038445985ef127e47445da825511550b1e0f582c716150f460f58b0b028200bc0aa8035167e1a345aa89fd169a5ae40d089b1135e26cc74a890f1be6212c012897911224e4a163c0e306420ad60f58b0b006a2cfc346897c854715f443b41eb82822d5401a81eb291d08c62a4806d121107ae0a08035167e1a340f584870156352c0d041eb8ab605042ac863c838f00d40a08ea2838b5134282403582822d540e28035038e00bc42a41c78ab600d40a0863d038b2cd401a8559038a0a8c87641c58ab22c2c0a0802f02aa00d457c96b902722a7434f8ab700960714199855703422adc5a6831713fa26c44d9888b1be625e424c824928561e2c16184f526c214a20e2c0350272004201ac0350ab2050401a86d51c061a7c5aa89fd1616074c13088d506d206a45678321005e0f440e385f30bde071446588a50cd638042948881044607c487641c78daa00d4701814103a60da45678b0b11aa2a7407181c5121622942ba8fe31c01071661b81a0806b05040e2944303de00d20e2cb1b153a04340a08b55166a16e4b5c82310cf2156c567820f29c505060188b34827f16cc09f40cd8c560a1c7b78205056a2ab45988317019a25dc4d181eb26462c442fa85f70c6218b44f48141165a305c3908dc726b22b143dc874d090e0ed428481c50fea160c1258a9307ae3b9c64f81c682830504143820503d627a4588862d0c6217dc2fa80cd1346233c15a8aad16620c5c56283b321a60b1a0a0c287040a07ac4f487b3162218b431893230bee17d406689a3056a2ab45988317129e015454986150f720ed4284858304960f8477388b7111a071c36a845d0b66050230ac2b5155a0a1c0f58b11040a27a431686310bee17d406688cf16620c5c39487b5058f1424208821b87c2)) (q (ReplayFast.packedGroup 6 0x1e0a0cac085002105be386816f21261e5c4c689b909561ee407d839b1c0a58720b7c5ad08ba1c742c34147a78e3c7c11b93e28273130c2f785d082174b9414b894081fb2f0c6f989b3096a10aa058c2a91de21784140408581b602142ac80310ab6021c1f287b30f2602c4a7188a7118d038e0188275010d021606d80e3010a00c406d80e31ea20ecc043810b15324e7c07e410b8062021c1d980db01c63d44085952b0cb5042e1f28a9701fb2fb4a7840e38062021c1d9832107ca034401589f519ea273206dc031010e01044ee80d187ca231a049c625223a160a020c56d0216024c02080d10272036c3d98031010e038c4d189a5133a243c4bc8c3701fa2bc459d8a952a8e37540709691223a189497e8d052dd503f604980410062021c2f887b31b8a3c32071c5f101c6024c02080d10272036c47e826f2d820e6c0b7853481a3036c2b680d1005e010401887b301fa401a0a2c0b906bd03f610285f1008216f4071836b0f5a00c4043862f04be03f44d7891681fb17c42b689b9118623f42e9839b02a605141a6969b072a09ec37540d181fa010401880db01261ecc2b68087180a08142f885630c5e0f943ee896b136204344878a9501a215ba07ec041006215b412140db81c6024c2b680fd008200c4043802f01b604e443c40db808200c4043809301c615b407e802f040a06542f8869f028e2acc54c8af513ea093c025855701b622cc4a696e1036e0c7a0a3c041006215b401782050be2038c04980fd010e051c0db883d00c906de09182ba832b216c20740e383d6074c04987b30ada01040188087032a038c09c802f036e267461b80b12ab507ae0208031010e3c440498abd03a62b1c2b6802f05a21e42071c56d008200c404381eb01c6042a120c8e5159107ae04982d083a7024c1688c05040a09040e981ea848301040188087183e038a0e9cc0503a507ae10285f10f660104018844f010d074e1028093008200c4043862f03a6008c78c41d3812608142f887b3008200c40438e59084904ce3178c37113a31ec16385d310ca058a049c56d02161ecc02085b9006204cc2b6809303a6065404394430daa17242f880e3048254343db8d450e1a07aca844241808200c404387b30ada16e40498e0b0329038e2e480e31582225c54340e38482038c54741338f6615b402080310b72024c01782050be20bb417f81331346243c18193a106020812181c04100621ecc9b743018be2010401880871a82260a17fcacb004648b454c42ed808200c404387b30ada16e4049802f040a17c424382ec84b7096c12e8303060a3d9a176d36f1a5a268c45482ed00462a6459d8ab3043a4362176cd2d133a30dc4d289790cca0c5c1ab88232d220fa41f38dc7223a160c3c587272211024e62d8092857743b415495f10e0e0c1412e429981a62432133c02d005215d2107c00d09964882101c4bf2549055605d818302c501062b689e90082099c1078ac502aa021c0e988d51792204a0aac20f158a099c020856d00e6081410188d502a9080e1078ac50082099c5988aad0406277c597420380e6080a107c20f155a010413386d5053215b40399323166251ec15a812305761ae410684370d1646f215acb31165e0e643888620841f0a64039856d2646010413386d503de2cc47c182390b4e342415d9621041d0a6613380410ada1ecc2e1809284cf2cb42b6802f26462cc434687210082121c4f487b71a4e4cdc4d189a508821124195832d00723a546f989790b7e2414259887d0a9234bc3c683151309083e54980cd086507ae90990ec830b43fc41d410b805e081202fcc530ae50106020805e81c70f9480940db87ca2fec4dc88c31baa2e142b787b70f7631bc06b82c5061a211419594e0808315b4017820500822cc202fcac50ada00bc10287e51346337416880cd2c6901062f8856d00822cb46299324808301041b585f115de15b407e8aad00be2c4406685f11a6e207448c405f86d63afc4d187bb07360d3411990ec8083010459b8aef13d22a4c071805f155a012c1d5947b01b6222c242874d146e1d643ad8065093e0f5c94940418b9215b40208ac50216055614c8a928217010456287b30faa17c4b4b87b30faa20044f48ee90a5e2ab2020c7b30faa20040208e0d01dd01062f88aef13d215b45498e9b165a03f45568feb008233c2077caef1cb22c42071caef1526017c556840b1621017e0398b1f0ada4c8c5778e9b165a038c59980fd00bd038e2b693231d362cb43ca8c51131a10dc69889b92da62b1206dcaef0ada2a4c0398b1f264627a406d8b330f2a26344c98d2317f62f0c39482491035036e577856d152601cc58f932301b62c44066891b08ea336c71b892712ee268c5d780d70d3242dc6d7859881b709840398b1f0ada4c8c5778e9b165a2a4c4f480db04ce268c47e87b71a8a0e6c3868b2f2cc643b494d825d2be1036e5498073163e15b402fc299158901064d889b3121e37cc4bc8249216e206a008c03501b603bc107804100be3634018808700ca0f7c3fe8011157a4c4c57986951f4a3f7a008c031010e038c008836f1581038e01887fd26260a1c1cc808700ca03bc07187ab0b4633c44d88e950652212c0aa810b108240420aac06507be36d442c410b952e2a3487d8a9481c71e4c018808700ca1ff4989839916e626c445a8d43114e) (q (ReplayFast.packedGroup 6 0xdc45948b25040a2c9c0288799131a26e462884371a5a2b0c4c9888d0d7e083411c91bb15550dc61d387f906e1113ea4e80e50d4e20ba1d3c3d70b861fc41b8c3e516550dae5c68d0086af15c48f3857309ee110428485c5064e33f2028c205164e27940288ac306ae2ca41d98c570642351c79985e320b90d5e0288ac315fe186459585c30c26358497187f901762b641d383c70a161a0434385b1231d014657f86191656014457685c3164a0b644c98bc306ae0dc456c844f16523584b1587f906d633cc591859d13910dc61ab8b2115fe2c9416c898d137232841028b270c322cac4f2803b16521c845b287b9076a1a341b8435795fe2c9416c898d12b226e41028b270c322cac92d8b29089e2b641178b2906ae182a231d2a108be252207ac07d0b6203d4231462793162e0c6ae8321132e20844c68ca71942104c19e826f024e02e40f0864710e518661028b271cc62c9230ad2cb09550596150885280a32bfc5928205164e1e5c4c58b830b9a2cac0288559161e059456c80bb1b0e36745618a9105562aaa0b2c205164e1e5c3a6874f16461564587875b0eb2265c41085c30fea0f5c0b28115021a160c43891ef1652009c4de8b2103c236642219405158518360138b2082cb2c3c4c58b8306be0d8c3c786c9124101461028b270f2e2794028816515560b543064051840a2c9c3cb899317863bcc4ca885f131633544c6848713ca30cc6d186cd1556095c30694fb1d6a0c841968ac30c0a173c155882715220144a8c8dbc8c1b08141178b268b9b08147318b268b8717342e145e3831e13ec16185e28b9b081459384d305be1734587862b13ca1e647338dcd022a189c19582148c172ca41028b2713ca2c8c388943f24d23d5428b91428bb70e3458745cd8c96170e59583e50c5631f416c45b9a4b6232456180bb15b116661eb90ee8ac73ec490f81050959155e39585228a6b159c43b42ff8d1a01dc338421582261812013c205164e27943908557004e1e5c5dc897917861a340068255065626344c5801517e23bcc65b89b9170608541ae83e3003e23642b1922905fe4d0429a856d0912112a2b1c3b7080e148c278878c8a6b1c841028b270aae25e46978aab0f1a2ee45f881f714ee1a3429a8ac3041a0b644c58b8306c20d7420382ff21ea1564aca4557840a305459345358e42085c6d8452f87c6167a013c205164e1e644c68ca116ca009c3469340804f27941028b270f3226344dc872116de2b0c3dc83b507362d940c88ca1004e2fc228cca7706560d72013c807041a0984708802686e34d041b842e98d1a3f2441a84f105d215220b2c68d1b322c8205dc3d9073a081459382d9132e20842098323131a329c19e8187164a42bc208866b1a9e22fc4f283811bd207d40d680bb05c222640b2886710d222042b3857d0446150c3a98fba89fb1a642e244b9840a2c9c62782050d662c9a24fc4410d4a00e461044998a721ba44418985084912164c58cd5132625e481f8e651d864562227c073040a2c9c4f286fc84f70e8c1028b2713ca0c5c5b48797004e26344c989970ada26e44bc882121aa09ec15d85e286af01cc1028b2713ca0e343cc8aff13163354221823905562a4471e8357123e2bb2221c25b2be212aa219cb2100e62d02212c11506be06fc6e6440f8ae6527407343d18f32262c63d86b711110f3608b8aa082833ad4198814086df40fc3aa859e86d71fe4309928686af1c3489b8f3301f24612181c5f506050c160f684e880ab015436a85b30ab2258a181c92713465092180c3010bea17c44ee85228603279457f85f90a450bfe11382051e662c9a137c9971042262c5c183e3099e104a113c205164e009c5558aff13ca1c343da87110e42089c1e68b2118ae2b0c11c91510d7e1b64a7e838d0dfa09bc56c92a521d9089e57f85fb13ca17e4394852911021c841028b27004e089c1a08223064a2d82178c77f003e06c620881b1083101e668286cd0a5207cc03c42ed80f214a2137cc3115f9097e1278c58804f097c18b8797132e208415d899312f209ec4468027131633543d993cd0bda09bc85b8e531b8e142429185410f6a21cc481841903b206c40f082ff19460bb460685f105e214642a2858d15da2c3c32585a10d050bc6178858285ff240c326851b05e30bbc801854885db0c5c3cb89971042264c4bc82bb04de371c3da8419036209ec4468027216e148c43981e103b21424729898b19aa1ecc6518c0d05da2bf42c6858f0a3204ac2c182ef17650bb62a093cd0bda192c34185a115d2151402590670b050aee1db948684df1e5c4c9897904f60c5c446802707c609ba13dc72717fd009e013802b04d509be1798797132625e44c689b9049234bc39484b884bf1e5c4cb882113162e0c4c98979131a26e418b841126ce47c420b87b51b8e34bc279851d04de27749ac852310e6097c0d7963a84df1e5c4c98979132e208418b84110f6a371c697851d09e60ecc20b91f126ce262c5c1898d13722fec2f889e526b2148c294887310a2097c0ee84cf065a1ab407389ea84bf1e5c4c9888d131a26e418b81e104920bc480142498efa14743dc8583076a1422121c1e1083107ae3948e7b0f71074e2fb85f5245e1d5c4d889af136637cc4dc88bf118625e4a7d824921aa14243a2889311e616fc2eb8331181656d426587b50a2e) (ReplayFast.packedGroup 6 0x1e5c4c68ca70b8601c405d8ad913162e0c0c2826b1522169413d8b291b9e03749628321132e20841eb936711d62d8213dc93127ba47bca0e83d717be593c6ae426b804e2b0c1908205164e2c9405d8ad9030a01c40288797131a329c65085c3024a34ac87c839b165224c43fc8b2324a24e5c59085a11cf908d63cb8997104226346538067076233f40728da9064a0c9c6808dd7088e10e40c585bf083221f418b8222825f1e5c4c988ef131a329c650866f025d061630c8b2a825f111cace8d0118a203744088774804f08145938b25025e2aac3cb899313162f0c5c1802716560f9417b4027830a04bc1028b2715562c943cb899317865324591825b00e209ac59480270aaa2c820c2c205164e01440978aab164a1e5c4cb8821132625e44c68ca115b2061413d91b116520e6c11a426b840a2c9c028812f15562c943cb89971042264c4bc898d19420f0c11ac7f924b60b24590418595b208145938b250f2e265c410898b186e0c5c038858916564fd40c289f7082d04be592812f046a496c2e68b2a846b2c8411a8ad90d1a0814aa58b26846b1a340978261066608145938b2500a215b41e182d9131a264c4c58995132e32844bc8bc31706217c410822713e618041a680d306ce19d454895b3011a31dc1eb810b046a2fc4259851916f2167a11acb250e1a1c3c71c8b2305423b12113c20d046a1aac7628d82825f2c94594860d040a2c9c0288b290f2e26344dc8239025e2bb436c916f23ba2b645ab843708b6546ca8f412f847208145938b2500a22ca43cb898d17f615b4097870d044e1afc21b85772bca2da2097c205164e2c945948797132625e44c689b923ba059c180826b025d0c060288205164e2c945948797131a26e4180899312f2059c25c8239132a217c4f287850f0e1ee41cd834d06a60d9c069808d15210c062fd83b70f8109ae56c8071164a1d343a78b230e6e09266f890ec825f08145938b2500a22ca43cb898d1372477456c899312f224cc25c8239132a217c4f2951f2546034c1b38a91140e02343c3812e82cf15143ac8782825f08145938b2500a22ca43cb898d137212e44c9897913ca12ec1248784811b0774084812e80e301c45618301165209ac590925b1656059c273917d011a08145938051164a1e544c58c3721de0dc4591426b80e22b0c1808b2902ce139c8be806b040a2c9c0288b0f164a1c8c224879518a226344c9898b0bda13cc65089791706335469787831afe1aa43578aab207e2c8c3c78693041a08847bf887d06aa28ac320416784d61c341028b2700a22c3c59283a70f2a265c410898b1706264c4bc898d17f63284590808d13ca47ac24285b902ce1aac14b849882cf08145938051161e2c941d387950b722aac1e4826b0e1a12144cb8821011a26345fd91eb131630dc4ca8b2100e22b0c1808b2913ca1e3c34786930d222c8c94387f916564bf4768857d0b16167c3c3886910ee171432b8167082d16e61028b2700a22c3c59283a70f2a09ac3868485132e2084046898d17f647ac4c58c37132625e4650899516420c0459489e5062e3ecc6e38d2f082e0e6c226878f0d1e1a4c3488b230c061fe4595875f1da215f42c5859f10d221dc2e2865702cf078406b810702ce20e2226c6ab1a7e0a5c118426b840a2c9c0288b0f164a0e9c3ca89971042262c66a8993111a26345fd8b2100e20c04594808d13ca47ac22685ed1d8a31442b882b10882148c294887310a20f245558317082e377406b812d0d1209aa1e4c98d17f6014458785ed0ae2034c1808b2900e22b0c762861713162e0c1e482352a3e28ac6a18ad8889b08145938051161e2c943ca8997104202344c68bfb23d6262c61b8301165201c456189e5248e38e45958ad923e643fc7688960879317b476285710792034c4b643a780e22b0c1808b2924b62cac0468205164e01445878b2513ca1e644c6898b132e2fec61b882123e643bc8f58b231da21e1c208839b06e33c7c2f68ec518a210dc80041c988920052038c205164e01440468b25161e1e644c68bfb132e20848f5898b170630dc4c98979194e32841808b2901762b646ae8d5f14b60c84089866b06e2139c8f693c703922f6c4388873089a49443fc8b2b23e6160c1878070839308145938b2501762b641808b2906e2139c9e38051161e1e644c68ca7132e208404683210cd6262c5c18d5d0226357c5fd91eb186e328420b958d062e2aac1d38b2b23e643bc2cf8b23089a3c7c39a81c91d8911364f28b210e46191a1d3c051040a2c9c5928b0f0f3226345fd837113162e0c0468d5d0226265c41091eb19420c0459487f90b722c84391876886e301441028b27164a2c3c3cc898d194e265c410808d064219ac4c58b831aba044c52d8d5f17f647ac66a8c3713262f0c1808b2913ca148c43981e1082e56343c391f3207e2cac3fc85b9124a2c82180c205164e014459289e50bb5023659283711652183434f8205164e01445878b250f32262c66a81bb06e22ca44c98bc312f226345fd856d0602023418782f305de1e2c3c291ed044e3144a7d86d10bd211347858548837706ec0df858e8603178c1b88b29164a0e9c10287ff0faa01445938b0f0f32265c410898b19aa15b44f282270bf212142cf85830fde21c46de85fb0f0e0c041da82428bc708141b88b29164e1e644c689b91c46)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x59e41cc81cd1446033425141c380a228cc02083e50faa02c401789dd06b6100455f95a500a23fc401780b103de56e209fc3e5036e26bc4dc89b11be601040588051038604fc0178aff13ba2c1457e8ee10f6e1ee495b8ef306f217dc1da832d05b104fe02883e5036e26bc4dc8b6f136237cc058813f24222b1c7549472827f0f940db89af00a226e45b781c3136237cc05881c5039a54fc67485ed027d07362d78df3116a0f9405880511f0619e472593e6838b0f940db8051038626c46f987b30faa02c42cb83c8838701443c98942836f0144a78416d80a20ad2058c559036e02c4028816d0062004404394d10082447a0b6c051073206dc05881c3008205b401a41c3960e2a9c581801b091506de2ac80b1036e070c01880110f6633b20e1cb01036f01440208011165e010401a80111b9601ec02880b11f5a066c3fb91c10f9e0e6c56288f71525066e0288fad010e066c1908eb5135e35620cdc041006a004407ec07b158902c62ac802f004e014406d80b1006200440438041160a3b845538b071fe203f46d140b181b6156402880b102db01eca0040db8ab2129c311803500822afc06d8b0082d34c4413f415d8e1e2ac2091c3210f4d047e066811d9b7a2c42065c7f7010e01441cc874919e1027e2d1811c80a3032c04f8031010e00440208051005e047c5538123036e0d6c1f28ce1136222d46f982f7160d048e028809f002201041d8411f8196048c04f80110082014486683b0823b16f445d8afc8197027c008804100a200c404384212b0902c601a80411601027e04f803500820144580409f8162027c87640b180f6014401780cb016217b41e287f7010e33844d888b5158a254c19085068163032c028807b0162372c1e287f7010e00bc01383750f262b1405fc32119c2538c88d8df9136226bc45381ff1152230c2e985d1017e06d421385c510ce055416481628163032c028802f016201ec5628321023a1fdc3e6839b023d032e028802f0c563dbc71987f701961fc208fc321023a1fdc08f411d810e047488789af19c1047e20e8b2d155a1a3470340b180a202c41e28dcb0e6a01ec04f8ba116ea17b40cd802f074e43b41cb86ff023e103c28a8e330c562cc40bf870d004e1b940b6841b165a05a4346832d109621245dd89270bfe174c2e8815d09d6237a0b6c05100f602c41e285ed013e2e845ba90ed0e6a372c0cd802f074e0e5c37f811f1c6618ac0bf870d004e02dc0b4cb2d0d1a05a474a884b195e00545f88321065630ac5508987102905a649385d117461a346108bbb127e107c2758bf10c9230ac3348aa0823f00bc1eb80871ede1f744d782850642443c08e40cb8ee2103a058c7f7174202c437f95d48163027c5d08b7521da1fdc03d8051005e02c4a2681c302d902c63e18b751742027c02880b1054e15ac0b481c5072a032c08f41c58fee01ec01790ed0387106c5d1811d9ede021c2838ce11362217445a8cdd00022c448e8858f19be1352058c051005e141421a870a813f014401780210552027c5d08b751de238140cd8169078a1fdc10981c4813f01440178e4f055201ec14083bf254a37c48b287cb24b213fc3a687f7010e2b14168832107ca169c6fb866728f609dc7714051823a07343a6855b004e12ac77894ab0332054c0e1805107822dd404390b9254a33c425f9099135d014608e84ab0ab602c40e18559006a03342ad8027023a12aca558ef102a60e6c02881cd0e9a027c3f880870fb226bc4dc88c3081a080c2eb409f823a12ac77892a10386156401a855b295612640cc839b039a1d3404f870d226e143c1a8858706961f5c12d8c5b060e1ee21a8c0350af61e8c1a887b9041a268c74a8eaa813f047425581c30ab200d4066855b004e52ac0a992a5097e175c4938cdd013e16cc2db85311621027e08e84ab2956054c2ad80270386156406692a5097e175c4938df31de2066400e809f24b21264231809d039a1d342c3834b0fae097462d82888387047425594ab0ab63bc40cc801d0386126402885af008e1a0c05892a10a1613fc95240b1a9563bc40cc80b0872314f42998682860f268c6f98288839b04747b384aa823b12ac18383910ab615743a1807d0cfe07341098505289a0f0408e430789560aa41838df1294e45945ce877a860f12ac7028ba10e1a0e6c2ac830707ae576c25c8555023b0474b774555806a033477b8086897312ac2ad82a9004200c4a2685051932084a24cc2a900de0efa207c3fb07f215aa1e0c7f71e590c1e2558e0507821b7c1838213013e0fec3bd440d998a00d2109d30f042502c6aed80b087932cbc588869527b50ec60428abe874f3cc488543718646057c425925686ab01945714301810e2d4a16cc4c7098622f2164c3b1067905164e78604817b02f40a2403f87be1a8c20688650a460acc83f400997a20ca401f80090bb909ee3528d0084d714a440a8851081d081607b8f4e839f05ac2c84185864e17120a5c57d126d046e87682a922c902ee4c58b8313262f0c1278d8108de16fc196810f06c101c65ba87c51ec5009e0138b1e80a33bc4a5581cf03320072013c205164e2c940138ac301762b640c280710f2e262c5c1898d194e26e42e1826b1522169413d8b292a92373c9628b2301a6083402887f5261e046c0f2814b0fae43b2028c051004e2b0c1028b27164a) (ReplayFast.packedGroup 6 0xbc0118aad006201044d6840b15dd0106008804700ca008c5568473165900be0088b01008200d403d801100462ab45808041006a2cc43fb87ab0f52011c0328031024a169c370830b29822cba011c01104c2021404f802300aa021c2ac8ee316022cc40238065165a27a40178feb0d1a009c5b989b113663a544878df3109625e4aee8cb3066220ca02ac09f010a00c4008805f002202142c4803500820154580405f808e019403980270faa2cb409289e90ab21fdc2728b3116022bbc629868d00be369c69080151792035c07085ed127e164c4ab8b2f07321bd40d08f5480bf1f542728aef0ab22c043fb804700ca1c343e585ed1b91008e04f808500620494008804706d2008c01a8559160254745e488ad188e02c43ea84e500bd02c6018812506d2011c00880850ab254744528b311912021a011c0110046021204fc0db0109008e0208022810b00445888031024a011cb5a95e7116a26c4042906f010d02160188125008e004458895e7117221b408f803500f7011c0328073002200c419496b516221fdc03d841d2daa2cb2018c01101622c4404f8a930062510c577804700ca021423a808707be3fac837951713622cbc6f982890dae3d4495d40b18062027c0088a93008e01948e084a70fee02ae59680870d1a3fac8a04031813e00440238065155a02ac058968b158a0e7407780730fee00c43869401101a107459640ef802202c45628aad0902011c0328991010d038e46789b123e2105c5e88625054502c604f8011152602c43fb8e0d010902c600880ab1526027c0588169005e009c5568481008e0194043875716e603bc75f89b08163004404f84811526395c3fb90e88157027c0088a93015605444a787c881570044556809f0902011c0328793158a264418085590109027e04f8011152600d40208b010b6e0db4b0d8481055600440208b0128862bbc7a88b2d0e42011c03296c513463a5400a843b0d1a3624641899d183a01cc01389e9158a5aac10b87452d6a37a204fc011006a011c04f88b3253d027e0088a9300822c0402380651372016c562894f165a5b14240408580222a4c02387f7010a22cc48c894d253e3ba4a2196351b760a22042c7f7002232845fd8ca7010a38d477494431602314ca4c8b2c810b1fdc0088073008e0194556807b083a395c59689bf158901763468c5f2d8900fe2c48054806300440238fbe804715645804011802201040188087008e019401183df007e065455f8011008200c4043802f004e027c00880410f6600c47c18cec807f008c0088041154e008c0088041008e01941d19226804700fc2ad804700ca004401880870b5e008c02e8f831d52009c1ef8e41136233743d991191e19017604280230062021c008804700ca3d448b193390ab6009c72089b1135e22d402e8bb7150d008e0188087008e019401f81170046578c1e6855b13a200c4043804700ca0044013862f207202c2011c03f0046038c0558031010e011c032855b0751038e4a78031010e011c03283df150a0336086896b0197156c01340b183a63452055c04700ca00441d18031010e0f7c194897b236100fe02380650062324c04340238046011c0328011006202ac04340238ab2008c01f40ab87460f7c3328197062e1044b48892c807f011c0328011074627d4018808722c62c5c8b088b3116a26e445f88cf13624774b6089bb08263b4472084fb031600fa042c0110f6600c4042936e80f7011c3fb830480af2cbcb5a884280ab00c48714051840e56ba023c0b100a2015434f8047005e015c0558041006a004403d8dcb019a1c34ae587cb06421fdc28380ca819b033402880ab0082004459740cd80a202ac02080350732011c0178011166201ec05880550d1a1a7c1ba819b09d21fdc28a820b278e139c5d18f4b10963ad44ad8977129a2f943c1923f172a455444d88f50a9102ae02380ab0f66004458040ab808e015434f80fd19d9011e02a869f016201441cc8057019a00c40088047010a038c8038495015503360588b1100aa014402b8b31027e0e6434680b102da00d406681b71d520ae466a82ab0a6106deb1f89a3134a3a546f9891b109625e45f88015064212cc174416d80aa0144598813f07321a341ba807b165e2b14190884b1d6a212498f895b12ee22cc4a685ff08f24bbc91f8d5f1de605762e58292827f015434f80510e1a0e2c9d18b3100aa1a7c028838b00f6572c190870d2746015c1cc868d01621e4c3878b1518ca04fc57983010fee387a02bc05107320154346869f02da015c1c5807b2b960c846ff815d156505b6018801108ca021a02bc0510732188202ac79300aa0c0401880b116221e4c02a8301006206dc596805102da3d446cc80572cf22cc45778475158a0c8498f8b2e82db1e4c02a8301006206dc0e1816d0069070e01887f70e822cb20dbc79300aa0c0401881b7165a010401a807b006201443fb887b280106de3c98055060203f60188b0080ab014402a803500220f9483789af01fa0c844bf8b2e827f01ec562828701620f9483789b1116a1f547b78793064249d46ae8255114e1ec202ac3e5036e26c445488b5027e01540e18321183610020e1c05126f101561f281b7136222d466e813f03860144519894f038a3aa402a41c587ca06dc4d888b519ba04fc0e180511466253c6f980b100ae)) (q (ReplayFast.packedGroup 6 0x32c25585590fa207c40b6839b278e04343178413082200cc143878110120154238852a866f161c06986f10d7e1f4419b813e894f184c2ce85b102da04b46c38a5b06aa38e409f44a38d2a11d48b94499887e06dc38681a10d2a1d3c22e81a1123e1afc0e6820d0c890bae1a783530472074a0aec2eb02b9115e22b86b8892b0e6c1d987d10335120638a87130a110bee17d809680a30e5cb4d805087130e041c4865502be167a236c0d706f9112e58b8b150e222c6a21fc1b703421c3c08b4385962a1c3c58942b380362c1a0b7c1b70e220682088c87d1102160c1a3858f17ea0442006c00d158902ee23d88e111ce173c1298580801b05bc09f8797131a4c7490a800d0ff2197c159400d82de2b1c5658acf0e4204fc98e89d1005e1e5c5b28db1131a264c2f885f50bee32844dc8979178617fc35487b909660ed429185090b3e00341c280bb06f10e160b7813f158e2b2c5678721263a36c40fb8b60801b14a446d9359089600341bc42b382de00bc564813f158e4c744e88acb24e2572c3cb83ed1b6226344c9898b03e632844ac89790bfe2e0c031912917ca05cc6e38221098e21f444985830b7e0a4c0af83dd065a02f408780c483b70f740af83850706104420982b305220cc40ed81b305b2175a15dc5f11cd105be09f89d1159605bc15d8acf08da120456493790d2a10fc3cb943f1a460edc1da898d132613cc4ac8979178614e437a94911de6482a240c46d15760aec567816f027e2b2c4e8802f0f2e26344dc8481157e0e342f888fd1582348c1cd870d023743b408d8f711de1120609f802f045e262c66a899317862744a7d82d50f5e2a846cc8abc88db2b2c15d8acf13a21bf409f443f959e04fc6278f1a85770aec5654141931a05044c542bb958a0aec56487f91192144409f42bb8ff249441cd88c915761cd47cb8bd705ae3e6c2168aa082df2b143a6927102de1fe439a8bd72156304a0b7c13f0f2e26344dc8acf02de2b2c3ad8759027e27440178997104210fc56086310b3e0aec69187b90bea17dc1da852285771dfc39487270a460edc15d8b68887f05bc565875b0eb21d3431587f507ae265c4108c97159e27440178559157e17c400c87b70b3e1dfcb2c416f887e49c43a68ac5027e00bc236870d0e6a012489b8465157e05dc0b78eee88db04fc383846d157e1e544c68bfb005e11cc21b856f0bda17c49238ace88e71ae435f86d9133111b622e8d99141d10fe938874d027e2af4236843f0e0a1c1c2ac94fd1fc243b2236cabd24e204fc017870d009234ec5608559157e11969608794887f34ec560443b93161a5c66a8bf70f5d10d608a8922884f317c47e4421864658ba207c78509ea1e2a0f3c1e7081e1a0a031c06700c504ee09d8d60883b1e3c489404588ea01120e0c1dd0381106e03f9314800b1c44002401d8b9200720bdc5c902f505c62e484e0804f05c4013440f8c12009a206c607004d102e26e80268803135c01343db8ad2009a1e9c561004d01e6015807880f71e3c03d430d80520c321e6c5f10e01018e031856487930f4c0cd43c597ee5622043c087033504ee09d92e287831e3c4754089811206821dfd2810c8d08d62f8960a842b045410a406180c208d20e0c63103810ec630b8f7c87571e640a843a9ad8e045a1d3d497060103f607e81c4838f1c4c0e343998052202a1bfc02b08d90df6016881486f300ac4034377805a1e821b9c79503350d06015834082ef16d40bb436d8b6258e21b4c37d038903c607884aa86b733dc0e243598bd6009a008c01112710d46008892e869700441bb430b80220dfa183c01121450c1600883da85ef004435a42e98022420a168c011209904de008813685970044a6a42c980224fca15cc0112c790ad6008956e854700448e5428980224f3a143c01129ed0a16008952085030044a56427f8022566213bc0112b35082e0088e1084070044a5241ff8022575a0f7c0112901074e0088372839b004455a41c5802227e20e1c011100506de0088b44834300445a5419b80222d420cbc011100906560088af682db004458c41698022171a0a8c011161104fe0088acc825b004454d411f80221b8a08bc011167903f60168c5113b903be2e885d503724d3206dc4770163181425683e106c502ae2c780c1209621ac43785d2810b11dc04294fa813f259c3f48f0e810f194c59f408592761dba03dc6910d261fca039c01100e62cf44f682cb15ba2c4c3cd862d065215fa039c0110d1a01cc4c5879906ee2c6495c8a9a80e72e0c66a8c212b3e290c19483591af22b4a032c0111be6325c3cb908280bf19d449240578ade15c4070881480ab00444fc8ae3168a05840ad82d8808f1c3455c8b490f36264c21f8b4e808316d44b1403f80222cca01bc32922ed00d60088dbd163100c601b8af4805f01cc01340238dea26043794011805e011c032832900225ad40118aad16620c5c0188793007e0c0494f80571f3622cc45b88b507360e8c5fd888d119e00d41d584170fee04b430e87cf23ea2c0201fc04700ca0ca40088023166251ec5c7402f805e008c70b8030805f00440178087008e01941ef906f0022011c01f8b11006204944d888b52bcd00fe0088023155a00c401f8f0315de012c0178087008e01947f58b731362222c1d5403f808e019400880ab005f00bc01f80111622) (ReplayFast.packedGroup 6 0xd402f917d0c361bc4102809b09920334aaf8b1100be0e6c01a917d0c361bc410284c9013603341e1802f09ce1e744cb88210822262c66a8b83131a22fc4f48b2d15b62cc418a832904de2d841c1815b00f50336066843c8137017c01a955f01360f0c8b181310195026e02f917d0c3600d410284c901ee1bc41e1839b0b620aac06580cd0b0e08bc21b90cf22c6026c382874d2bc257f41c88cf103b2234204dd4970c5e026c3cb447d969e0f7c570447188220e9c20943cb951e390454f43a783ba14421c4c79d1316335417e8afb163a11c4316858c86a72d3c7208b16840b017c1e18035040a11f21a7c3d915c10816102802f00be45f430d86f109ce0f2c1e1839b006a1fe421e861d0e1a142c04c91390b3a1e744c6898b194222fc4ac8b83195e15dc1ec828f86520e041c1954d05220a34147815f02b61d1441b85090d36160c3a986f2840b017c1e180350ab2458c3ce898b170615dc61f807180e22a7a0bec28b071101c65738d871639017e0be805f01ee1bc4038820506a608342da80350fa2161c38684370f3a0c244c98b3b155e35ac8e3405f80be0d3c3098ec7006a0e9c20d847d8ab2165a20dc101261e4e3a1d3c05f0a1e0d3e282805f80e21bc402f817d01ee13243e8841b0e8d017e02f834f0955017e0be855900be1f4207fcb3b155e11f46e3405f81fe4b8c01a86f101a62dec5fb870d1f5a1e744c689951942217c6578b2d16222a4c5988eb5011a28dc196805e81ff01c401a83a701ee15ac07f45978f32262c5c188f08ad7184c2d686f10956161c7e984591b590e9e2ac80350f320e9c4c58c37165e356459b43a78de20e9c8b18613019612ac0f8803506661f44117870d0f3226344c9898b132a265c6508c371706335442f882124de53c42bb8c030002250400a85ff08620b5414b8564874f00d43098e390de21c3425581f10666032c11787991326262c4ca8979186e335442f8c030ad600045a48b41074e2d3c21882d52922250491f856582220882038c17d00e104c63ce898b186e04c2287c6130386187216dc3fb02f504c62b28b3681ff2cdc07f898e80e3143c97181311e3e1f4430e80350f3a26344c98ca1178612ac1178071040e2bbc16d8b2c8a1f04c478f87d10c3a070c06685058a1e12aa098c1310fa21bc497180350e1a1e744c98bc30a0a2cbc5778b311c361226244943e8ad32b6c07f8b728ac3158458a8b171fde2b5a2b0c62f1c823d14aaa8c4115c111163ce898b186e077e2b58568826315842ac80350fa21c3437880cd0af61e745a08a9f14022bec5a783a716922c744c58995021a11145398b8310be350c1068ae713e6034c90c8131011a077c246915909761d4c3c340cd81ee16c406685868af71e744c58c370ad215ac0654577a2c22b822b5c62f085515a658a93bd162d15967208b108ac3070c3e7455b94be2d02264c0f7099110be4ba83d712b23bac95640cd885e499a01ac6f1022e00d430e81a1007e184c3fc83010572033407b85b1055615642c380cb039a05b421b8e41062e26c44db8e95104210441cd87d112aa362a2aac0cb145e38ea287cf7f01f20d3e1a9834f0456074a066c12d006a187401f87f905721fe41808559007703340b640358de20c1c01a8301007e184c6b092e300761fe404c8eff22fa0d2c287850b0aaa03dc3f3455587b204b489c859d257205b201ac1b70de2045c1f281a121de02944d881cd19ba0aac096855902da00d431780ca899311642644533a74a497a297cb410d1e52a4180452b8b5a184c180812b16821e5c4c68ca10a424f043e8452186660e6c29080d30b0e11649e393a5142d1486a09830082572d24180873502562bec2d6845d094104ae5a480f11e3e0e6c39a83010f2e265c410898b19aa264c47784ab045e11d424784930b1a16442a0862b0256104c20c8317157208b49e591628257076409594210d0514460ef878681d302f4074450787c214ba282cb2d1f5a1e744c68ca1214e1aa227fc4010e1110262f8933687eb0fd43b68257081113d67a4816c854f0a9c3b9870689e73bcc27586970b8913ae77986cd0d96095c41844e9a54a0f6a272c757034102d63af80b489c330dc63d8ed10b3d137608a81130615135e2a2875d1c52075206cc1c50b060c2c06c850889730c8475a8c2110922eec4ba89af127e25743c28dbf16e61aac3bb86f507fa4a6410b8520894f16fc05740418db2014c0204499823e1ae223fc18f0ee910fe23f8778879f38541e743a582f60322143c89305be0a4a131c40d1c7100ce143803302a200fc0db81c50e1a05bc0cd843f03420e9418082b921de26c44878263027e38e4176c5ed1d8a185c11d8bc12a3d098e87789b7104226bc40c89b1116a22a4389871506423cfc6ae8eb51faa33f41cc84810a460cfc2df88730682098c0878105252d0a1e01981b7050e10fc0d087150e261a7c1aa813f073a0f640a881c50d2a52fcb3f84211bca2294072825505da3862143c43f06aa0f641a5803f036e05bc0d0819b24b60c0402accfb21dd00ce21f803f036e1c340b781a1033635843098301057243bc4d888a9116a129c19b845f2cc210fc386816f033600fc30981b71ac20c040d082b921de26c445488b5094e0cdc22f89b7104226bc45f89b3128612640ca813f1e7e35740db870d007e358418086130e2a))) (q (q (ReplayFast.packedGroup 6 0x2b7ca3f8aa2829703d40788035001a00bc00989e92d162b6c5778b31073a1e5c82e898d1326262c4cb8ca7117e2f0c5c18821067603a488796b5288219ac3b380bd0eb20f04275413181e200d40098fda81e3004c03d80f102621cd448f845d210a08343cb8993111a04ee5988aad28f646f2098c07b01e2366400995ce81e303d401a800d002601ec5778797131a264c6538bc302621cd4255822f01e24f2c6f887d1041a1d341cd87a48263004c5778b310f2e264c5e18a37165e32a4117412b8e1a000c37a817f22aa048e449850881f70c940c240f5802601ec59b81c31f2e1d0462585688047071401981b70e9e008a074c15f2dc5037e0fc8501001e173c18b8965003e1e14207873280fb5ad45888c03221e1efa03dc013007e004c596822f0f32262c66a807b00fa164203dc0350956004c03d822f0f3226346508c69001a2cc43cc898b1706264c5e1898d03e2357c34686750289033633a8bc50cf903060a5863e80fb1a341e2407b80262cdc03e80350026032c2ac807b217237aa03ec013166e004c85c8375006a01f409f8bcd022d01f606584ab03e208bc3cc898d1316230c61b8cd518f638543ee87d902423c742c7859f00162d6c2e780c121b5002e00584230d8501ee09f816d022e0d5419183df063501ce0138002808330fc1a940138ab2004c3fc8613248e58ac971802f008216b4255813b0b0e008422e845922ea07b4040874702e2067c3428651261e4eda020c0130ff2184c92392e3005e010403d8b750e6a2e8439d819f06aa22841ec85b100e501ee97187f90c26491c01a807d0b6201ec001873f033e228203ec16d032a04b408681b7001a0c8425140418c26004c92387f9006a0034971804116ea1cd45d0873b033e4ce43cb88a1131a262c2d88b83142e287a020c0130ff2184c92380410b6201ec001873f03c501ee25585b10ff2184c923962b005e00d43a3902d1da6142c1d8868103ca193c269801d1ee22f62020c0350026003430992470e1a4b8c1cd87f9005e1e641b4898d1316329c45f8959170601049e19339013215dc19e83d92a9a0d7405e8383051e3f5403a815f07d61d4c2a191588083004c971839b0ff200d40068613248e58ac3a3902d1da6142c89c8c57041a12ac1b2918f1eb625ca009c55900fa004c01a807b0602068409f80cd00824ca40e640cd806a01ec09f832102da0684074830080f701f400985b1006a184c0668ad1169e037c5a0807b0f2e1b944c685210a563dfc21b903a81bf16c422e817700061282066c57b019a458c07d40cd819612ac117862f18964caa03ec01300fa0ae418080cd01be0d54649803500fa04fc00982b90602033406f8355073a0c840d080f5019612ac72096550c5e26bc12290dd117e07341c0822d055d03d609f8321034203a608b80cb0c5e39b206fc0710b6200d430980df1e3e1cd49e380cb08be3904622833681bf184c09f8321038a04942b6811701ea3dfc1cd80cb1c8218bc95b89b1136e538c34888a91042044c091833d030e104a066c559034206dc87789b11be613d40ca407d8ab2004c2d880350c2601f437280df1e3e0e6c0749339019a2b445a7905d01a6119c21b812a81f7032c9ca822e81d31cd478f93c709564f2c22f822d0931037e03e8013024a00d42b687971316265c5c18821019a2b4419080df22c62b9c6ae839d1aa241740c38bdb109e03a206fc5b10c2603d47bf8b750736417406985870956433c95240cd8f2e262c5c18c37131a01f40098125019a458c67087db0196390431a800915ad033606680ca80fb15ec0ff407b95a214bc5a4403b8c5610aa009c03500260ae4180803b00e315640b6403b827e0c842aa812c8027156401d85ad006a01ec038845d1b321cd4250801280e301ec372803b0b5a00d4309879913162e0c06f8ad1169e01c403e8587086e14aa06fc0350f32262c065899710422e0c61b898d194e328403d8613019a4ce48b1857726ea33c4ad883cb1c822b0456b866f25c20e746ab8626819b08bc255862f265501f6849807d034603ec255407d9c0a12aa03dc03b0b5a00d430980cb019a1174255822f0b0e03ec849807d0f2e262c61b8b8300f6077c61694b48077037c15c83010ab200ec09640df8ab204c406580350c261e644c6898b132a329c5c18cd510be000406f8f1f073608145688a9f15f62d3c58e89c501aa0434190838906c2448c28380750b9d08161cd8735006a1e644c58c37131a22fc102933922c633c4720874d27a22b5a102c799132a217c00089971042262c61b84c881bf00d43cc899510be00044c58cd5170626346538ca1019608141c88ad116822a7c5a78b1d00e2271433791d3071204341f093c70b06037c273850887230e6c3cc899510be00044cb882113162e0c61b84c922c64dd42bb8e4107222b0403580690e46189a264c39b278e139c1f2839187960d4c5e88470840b00d43cc898b170630dc4c68ca7194204c406586131efe1f4438682050f32262c66a8a9f15f638f458e420582fe0f945d683cb1c820d4c63f87db158218d405a866f1aba04141df4131819615643cc898b186e077c0ff40cd888a2b445a08b490d1e52a203dd163186e2e0c038857721de01ea04dc15d17c901ee5648a9716920434b44405f8a46141a01ac05f22fa186c37882050992026c06683c32d6a) (ReplayFast.packedGroup 6 0x18421b94fd24d63144a4e848f09261c1405c81290bda15143a68f1f0f0e326ca7d839b0d3210542e2829480c300c458e8013161a2d3c57d8795131a2fec4c988ef0006017c23a90f7131633546bc8d37037a1cd44cb8821194e280484286b9041a047c11c96d915a23b140308d4f1e3e2b9c1cd813708220e243c3405f8062017c573801302f22d045868b4f15f61e544c98bc3131628042ad868d03c6077c65c41e38f2a2634650899311de1a344c58a01097a077e237949d087e02ba0e3c68d103d017e009803102f22c345a7805f16822d3c57d879513262f0c2ad868d19723f1c39287231b6e11bc10681f329b2034c1cc89f315a1017e009817916822c3457d8795132623bc5009685038e156c3928723293a017a0e3cafb002605e40098b0d16821e544c988ef06ea265c410898b170626346508a010f66156c346810b0e461dfc25e841123e21b2493a86dc8387098408f403187ca00c20dfc0af0fd500c60188c3c83471fac3c38725030f08c43c540318eae00c20c2c0af0a921e1c3c6414b8c7204546e64135829610049e3808107b6009c70240318006004c09a8ae100621cd495d8795131a262c6538c3716e61d3438294fd210a08346a78acb02d308e408f4031826a11f40098031000504d69cf81350005052e5f383da826b004c3cc898b186e00c43ed874d026904de39a80f109d210049e341358e6a4e3c3828ec529fa3c7c71c908507364efc56540318dca1ecc01841318c4a0f4a018caf5160e2cec2238799132e20844c68bfb194247ac628868d16762bd44fa8db728524d0414b87308007000c01881b71692555461c4031800600c4180812f9eba2b9a078c40d0fa100c600180310ea204dc1aa8b73135e0d2c4bf409b8be61b4a018c47d169e30e40d040038062000c01981b7060206844a1809b07a603c40db81a1027e0c0415c80f5a1de0c8467d40f18786004c0a88301032a071415c90ef136226cc61b890f10ba25e40e387830f0a371c2a281cd2b1e04b417583a701a604d424685728137000c1808943002605440d081b700660dd41658117060e3d346508975247e03c409f8f4d194225d449f8957186e2eec192809a81e3000c0db81a1022e0c044a18033002605441658f4d127e255c5f2828b186e166495640038062004c07880f513e22d245798b050f2a26344c9898b132e2fec4bc8c37104204bc59c83d3096e189497e80031592018417e857d0b161e1cb768877075e10640f0959d20c610e407d400387a618941768e390e1a000ca958c8102fe1e143198786825f004c07a8b0501e22bcc3ca898b186e26346538ca1169227c43d9813115920184337812f096e189417e852325fa167a098c01301ea2c145798795131a32846f694d90bda034c71c89f30e1a083480a40f581e200c400980f502962b445008b0d15f601843ca898d132625e45e183d3096e152c91f85291c3625fc23780fa8037006c5818abf02571a3c3cb8db1131a264c4c5821f042e25644bc8c37013503d60788375002604c407a8137161a2bec3ca84b7131a264c5fd895912f22f0c1768e391402152c91f86950256520a07ac01301ea052e07881378ea2263a098c3d3006103c60188b4f07a603c45a78acb15ea1e644c58c370c4a264c5e1898d168627d418f897f1b4246940fe8327106103c60098b07168603c43ca898d13162fec4ac8c3705da38e4386952b29e230bc97740f195ea2cec22394d929b646a2018c0f1060206840ca816d036e39540198031027e0c043a882b90fb60c844d889af13663f5445a881912f235748f184dc81e3588c0ff4073931630dc76889f515962e0c4c694af0642427440c81131faa241a018c03100e60c040b68195036e19cc23a803b24f2545a039c07303fd028601c858a80e700c43ca898b186e0f0ca7883d7072a077c01dc07304c500c61ba80130f6603c43ca898d132632845fd8bc301423eb44f381ff28e600c410689f301a647d401d40318d5636dc01840a181e21e544c68ca1048203d44c58c37194e2fec0a581370142319c098878f2022125c3178c7b058e476c67e852282631e544c58c37132625e44c68959194204c45b080311b6e0ce4a6c41378f2a26346508241194e04dc3c7868f2b622bcc5a18b0500c204ba0a5c0f10f2a2634650824101ea262c61b899312f227b459c8af116262cec5818fab21423b4463d92fd00c248fc44441378f2a262c61b899312f226344ac8ca7194204c401882b31b6e111c01582c3054613ec227877482631aac10f82170262026c5798d3f1609026e6df90ef0ea239940df809a826350a458340f582f2525a078c117006606dc0ca8301060e05b40d08151026e43ec4a184d7220e0a8c4a38ca11b4e18e40c78c4712ea1faa050cb05160e310457e407bad2a56cc8a9403b87861f4438680130f2a265c410898b186e264c4bc898d17f60ccc01a803b0f1e40443478b4915e60f945a18b0529b22e0c1af91e323d613845db81131ee900ee0098795131630dc01a83c30fa21c344c68ca10d521aac0bc820d03be0d344f9807b00763bfc1e187d1002603c409e86830a16154c3a380a107b60a7420240f1ad2a0f6a03dc14302d100d659c8b41277a2cea009c013007e00d407a800d00f603c40a5845d02621cd4842891f041a1e5c4c68993194e22346a7899a82ef)) (q (ReplayFast.packedGroup 6 0x3a544ac89791afe011c3554075ac462d245868b4f16822b9c387868f00ea4e94568839d292e36c419a905c80eb0ccc2c4848700e9011e5f28783247e145c0fa82f8807b006c0018013008e00f41808b490a662d0201ec03d12860c1c09f95cd06a900f601e8fab24aa2b7201ec03d160a2c545648adf2aaa1e541ce8c7f131a262c3178ca7117e30dc2bc8b72807b00f45a18acb15c21a3c9d440478036000c24380130666011c1808a0116922c345a78b4115ce1c3c347879514e6497c4c6899313160cbc650895912f2530c6bf84410ef221f448081290a921d4c1cf4129897634bc18a8220808f006c0018fad2a56011c8a08354808f54ac094812b008e2ce2095d52b0256495456f412baa5604a401ec4870e1e00f2094d25515c104662208906808f5564925403d8ea21e5c651926522b226344c5851b09e215244ac8c3712020ff42b088f329dd006e00184870026006c2c4803d06022d245868b4f16821c3c3478797292e264c22489791786152c3c186cb0966011a03acb4f0a962d245a0868f0e1e0c043cb8db1292e00444c6899303e632844bc8bc300c658b436584b30442235c9f4403daa5600f44c78032807b000c00d952b1f5a00f42c48375090e263c0db82e3057243bca8b823f136226bc4d9847b1be625644bc88e105d21bd491f889522a9011e9f4854911c6241201ed6230341006e0018013008e006c03a803d16922d3c3878b4080eb0e1458b403d808e1ecc0098003003600ccae582b3090e1e644c6899313162fec6538979178630dc633803d00ea1c8c2278fad2a5659a43f081a280eb00cc3cc898b186e264c4bc898d194e2fec59c8fab0e2a1c4c3f08c7b25fa5bac2cf858323d233f4072887f12020d0c19285491ca6088a01ec0330f3226345fd8c67131630dc6538b4316761c6c38c8d930e2e113c28487750c5e0f3a00dc375090e3eb400d8301022e04fc0db81a1128612e200dcfad003628045a48b0d169e2d0458e854b15a21e54a4b83ed1b6212144c689931316265c0f9821f17f617fc66a8821007a497a00dc01b162a2c5c589812b1581006ea958fad06b604643ca898d1326262c6538979178630dc3c2801b16722b1ca4887e121de30cc3668145080e01d208cd52b1f5a2d0c59d8acb19be323c5b089411946256c4d88325043e18e4977815d1fbd00f6220832701f60df42c581bb23d5006e08c801b0f2a26344c9898b17f625e461b87850f061f8418791ed0079006e00d8b0482330d6c08c94ff0f2a26346508ca70cde262c61b8bfb0ebe1d746c98ed1016a162c2c1835701ca03741df40478026011c01981b7060206840a88943022e05b40b281cd025238e413185ed0c5e07a49304165814a10bc7ee41299da6010c106822b17e224fc61b926107b5010e1e18042808f3eb41998013008e38e413185ed1d8a03f4158962316922c345a78b41163a152c3ca8c510e1e4a445398c3324be264c4c581f708f217fc66a856480bf223c58b40478786004c769962316922d3c5a0804714e60834021c9f3069a0d9c03d403d890a24a2018c9010309000e009800300620c040d0805f0e6a1d5c01e835507be2dcc4d889af115222fc094813f06460e741c0828b0e1253f40214129806206841808757007a0d545b989af117e26c448783df00be004c00192bb023e054411c9085086e53f40948d7b1e3d04a639a870905160d541cd834b070100f6018801300060c0402f812902da06843ab8735017204fc0b2803d136205e615c87da82cb232439a8ec50f8e059201ec8a9121e054439a8f1f092a4f1c0218437007a355409640b9878602e2094c1a10eae06540e28e5908ea04dc1aa8e5507be2dcc5d289b118ca33746f986970b22018626a86d080bf00c415c805f0062045c0098151059606841808195038a018409f83d30d1a1d5c3ed89b113663a544878df3109625e45f98fc7064e0ce410e88330ae9018601881170d1a0684180875700260544165800300c21f6c4d8834b109501861e18061017338e40b28ec480c31d5c3868c5d0029017e01882b9002600c40a8819502da045c16581a1060207143d987570d62397499e894d0e4a1c8c5fd856f08fe15ca018c003002600c45868795131a329c02f806102f202e4094916307361cd458683c3278e2b44ace8a9f007a010e9a29084807b1694a7e84550e0a560caf092a5008600f429d859a82f30184001805f0d3e004c0188b0d169e2bec3ca89971042262c5c1899312f2263445f8ca714021b943d980b902520e6c7d98ab902f22b9c1e98d0103be2b449d28d4f01d24ea406e910f0cd6037a0efc0d3073608e46a190190826049c54f417980262c343ca8997104204a41cd898b1706280409b949d078612dc568959d0822104c18a856710ee2f6c6ae41299e3e17b462840b98006017c39a8031086e421435c820d023e08e4b6c8ad11d8a4ac478f406180be004c0188b0d169e2bec3ca89971042262c66a899311de26345fd8a0100062c7469b8d7908ea06f487b8061017249ac628949d091e124c09485ed0a8a3c7c3c3839b043621c412140b980c2004c0188b0d163a2bec5a7879513163354001805f13262f0c500843922c61ebc09b406180622c740098b0d169e2bec3ca898d17f6264c477800300be11d487b898b19aa35e469b81bd0e6a265c4108bc31402) (q (ReplayFast.packedGroup 6 0x2aea9580a316864e7c56586951a961f6a051c003000e168400880472c462d2455c843128f9011e1e180130db2137c11c82eb2b6631dc1cb969b289a32340598e7f002e0a0c0e8859b093a41cc8a986c0807b058428040278e6a1b6476c8146803747b411840078022000c0138301034205b415c801b06aa0d2c01e81b7008e390431792b7136226dc72388a9116a20840968d430226028c09f839d000e19ac2808e9e81470d5426f8d9d0399011e008873500061034078804722fa080c36c8dfd07b5011e2a8845b008d00f60e290ef01ea26c44d789b7027e22d480588191042350c6c38115022604b42df84df10e20e3c0e6401b8026054415c8301038a00441ba801b0e6a04dc05c8e410c5e04fc4d889b729c602fc88d86990d2e0c844548821022617cc2f7866b1179006e1ba82b9002605440d08301038a004400187b3006606dc4a190ef136226bc4db88b519ba230c4ac882101ea04fc00d862f027236f409684df039a0c5c8f88411082e1b7415b86f50dee1e3c2629655099e1fb2013c0110006009c01e80a30f3226344c58ca7170602ac36c8ec881572b9c0d293e31f9e2b42051cc4b007a0ffc8b18011004e000c6788ce10e9a18ac02087350e0e1c14078840108160b348be808107b611cc0cf81992ad2081c0eb93e3019e129425481e6807b004401387350dca1a7c001848700261ecc09b80b9007a2c345a78b1d15a21e5c190898d1326262c5fd8ca712f22e0c66a8cfd084a19f460185831202257c039874d0fd6017c3998549057d01ce39a938f0e0e3b1423980a31e3d018e19094a9221e1a642e28113039d00f60138011026e398c9cf8c4b06a5009e013803bac4604bc5a440278022009c5008b49169e2c743cc898d1326262c5e18b8319aa152c34a8e1b0d9a303c3b28ef30ff600ec12880250c0900ee00d87ef1abe2b42013c011004e111400d40279cc62d0c58b879919be01ca00dc40d078600ec13183952d36454c39f8c8d289a008427183588023004415c8117002605440d08301038a000c00d8589090e0f4c01e87db136226bc4d98e951be6230c4bc868d291a0fd465d8cb31de6212c012883300c60c8401380ab0c6a17442e982730846055c25386a881571a342c180bb10fa11041a4403d8eae0c02013c6330a3e1742008c797002200f45a0868d24022b9a008c03d16821a3400d83d300262c343cb89931786009c05580111b463bcc55c899312f2263465080630d1a28045fd8eb5004a0c84419805715a22a7c1e182272af102ae01e8b410006006c0098027161a0f4c2c484870f2e264c5e186750d1a28044cb8821131a3ad4012832106562b4405583e301862ae418b825f035e105a061c3c3132a217c4c68ca1044e27cc1a680d306ce023454f40ab8eb2264c4bc898d11862fec650801f018201ac2e785f30882174c0c18574807b398c013cb3b169e009c3cb898d0d1a511a013c01b07a61e5c013898b0c6641d2013c0270f2e262c61b939f0fb5009e9cf8b3b0006006c2d087b30f2e264c4c58bc3186e04c401e80271565029620b8663082500f612f824f020632dc670846b0c56166a013c797132e20844c6939f06ea09843b6868d0216167c04788c511460c6420891f11f3e0ef200dc03d06022d0458e8795131633544c98bc300361a34607401b807a2d0400d80270602004c5a78b1d161a1e544cb882113162e0c4c98979131a2fec001848715ce0c04500916323d60ca4212807583461c8c3f540278602004c5a78b1d161a1e544cb8821131633545c1898d17f6328481f802680d7160c095806b0061009e57383011402458c8f58329084a3c84085812a8037006c01e8b4f16820c0458e87951316264c5e1898d0d1a19d466a830114022d84a54802506561074568860504a2009a01ec03d00ea0d540528b731362045c1a58f88814b139403ac98f2d2200f400d92f70f2a262c61b80131e2a1e544c6898b06b61b9476895d30c5e18dc3ab8ae109621db4346859f1d6a234c19886050b9e110442380ab14bd00f601e81c5022e05b403a80a5027e030c4d888b51be61a34a7d96690f3d030e09f801302a2045c0d0801b038a1b940614135881e061a095c59f0b06148c05781c881871a343f0926125fa07542c1858b018625344ba94fb01f6308448588a519fa06fa061c59f11a6162c3468ca11b263ad40a280fb0882211c35480ab89de1332052c075007a045c0d083750036000c1e1802719e2197c4d889af136626dc74a8cdd1be6230c4bc88211966018c659816d0c5e39b40fe868d2cd253ec65c8333038a1b943d980ab014a06ac1f491d3025a16ec0b681c504f20734a83836700a619ec95a40ab87ce0c3c8fe91f1081e1b72052c6050b3e030c469820880eb00f4272405f89f234e2023c4010a2500f64c78757007a2b2c6458b3a807b006c01e805f004f0f0c2068263008e3dfc37f8027072d00f60098b3b160e00f400d404784c61cf409a403d962e1e544c58cd5207e30dc4c688c317f632843728ed10eda1a342cf858b11a6011c386803c808f2c5c1ba8e3904c617b43178353092e02ac40b403d93ea36c424f86a88037000c009801b007a01d41808943060e0d5402395cd027d011e0098003003600f403a830106aa0c1c08b894302a206840db8033090e0ccc1ef8b7307aa02944d889af1366) (ReplayFast.packedGroup 6 0x6841aa80cd0d1a308442583d9073a24fc45288c1067a3a7c1c08cfd01ba422c3b48893015d00de001802f004e06dc1838033002e0034190801302a2045c0e2897f184221ac42488b312162294437895d0cfa004424b8173006e142429186410b06141c0da810f037a0d742eb825505b100de10f83af1c31009e00b8003001a00bc013879b131a262c4cb8ca7117e2e0c4108031267200dc9ee83d71d6a1a3456e8bb50cd6353c01e8de8806f1e6c4c68ca118d2262c66a898d1d6a0e1c3468c75180615fa018c7f90cbd009e00b8003001a3eb4a5440178006005c013925b007d009e00b803f000601ec018801702da00fc00b8003005e004c0a881c50ff210f492d807b1f721c3408b81b7060e031c1aa834b07b23ad4610886b109222cc485886f092e01f40e68f6d006e091c1258f8d1776044c013407d802e000c03d81b70342496c08b8307005e1fe47dc80c70696308449f83551d6a212c4ad894d123210f438681c50666098460187650e9e3bcc00a92ef0d560444146822080f71fe417a4043954e3b8418e88b08063000c3fc93dd0cb23ee406381ed262d005e0098003005e010c018925b00f61cd400b809f034a1e544c68bfb18ce262c5c1899311de22fc56d96b5253e2cc475d832904721b6412b8eb5210a2bbc363843729fa12dc24787090a8a05f200bc003005e010c018925b002e1e544c6898b17f62e0c66a8c6715b60ca403e4017800600bc021803100f61cd492d833306ea0f0c71c82a7083604042c285ed261e005c3cc82331bae1c1426d84d1131a02dc06984bf0102230c175817f024a039c42688632441027e1e1811a80f71e5403d80030062496ca67898c80f7000c021807b0062496c3cc8dd71326034c5e189f3047253e203dc0030062496c01780430be617bc4f48b31165e1e644c6899312b220644bc8bc3146e568491f869517221424012832911260b641fb40438062000c92d80b2806300c45968043006202fa021c031165a01ec01880030086033c1e18101261e030c1a2809f0fea0f5c3ca8c51131a264c4cb8bfb111a20842b880d313e60834069813b0d1a042c7a78b6115260cac070846c818701ec0188003005e033c4f48b3116221e544c6899313162fec5e18cd504a21a3433a8c0f16c2030c2c540cf80f6010c00183c302024c3c018802f0bda17cc2f785931c7227a4598870d0f2a26344c5899719422e0c41080cf1622027c3fa89c707ae1a340858519004a0df2067c9971042262c66a8b8313262f0c4778979131a2fec6508251090a1fac3c3878d019e071c03540cf87c23c843c7844c8167004c580404380622cb40188b2f0062467c0188013000600bc598807b0f2a26346508d6d088229cc106868f17f6125c4f980d30ae217b42f980251dfe38e43448043155901ee0098b010063000c3fc82f500061fe47dc80c7013200c47ae8b388063000c017807b0ff23ee40638099087a1c3407880cf1bda1e646eb898d1326262c0148bfb118602cc4bc84b10ade125c2e98441030605840af87450b7e0c5401884bb0a3a1e12067c003005e01ec3fc8fb9018e026421e870d0bda17cc2f780cf0f9e192c1cd8799131a264c4c58997194202cc4bc8b8319aa208407a9515162a46c42088251090a0c5437440f58f3226345fd8c67132e20844c584b119aa230c45f8ca10d1e497c0ed8d6d02820cc452184410b9e0dba078c003005e01ec3fc8fb9018e026421e870d066618ac0678ded0f32375c4c68993131600a45fd8979170612c42b78497088202cc73280f12a2a0ca46a180bd23c606f448340f189621a3c539843f10fa24042a48128816702cc5a140cf800600bc03d87f91f72031c04c843d066617b42f985ef2ce21f3c285839b0d0e07643cc898b132e12c4410841308320d3ca8a8317062a0de453940c7887a1fe401783c30f9e3b14167935f255a0e5c1fd801d074901ee00187f91f72004c5828b0716061a3c5398795041a26344c9897900f6564404c407b80061fe41e1807b0f9e134c14d8ec480f7004c0018b07087a1c341e1804313e60d34553807b028604f4697854116b9030e7448038817f194c56d40b9a44a20ea051cbfb014502ce34795908147230c2b881550ba5000e00180a3007d02ae39a87cb1826069c3838705059a2f4c04040a3800601ce59b80559fd6263a023c36913a100ee191839d2036353a013c44106fa17143a285f3068e174a008c5f32db5001e384817105ae4dc2001c02703420c04008800305721d5c003813f06424ca40e686d900761cd43ed93e3016626c4106839b1e6d00ee02a81b6800f009c0d083010eae0ae40088003000e1cd43ed80b913620d540d288b51b3a1b640e64007804e0ae40d083010006001c2d08011036e43bc4d889af1be625fca64834b008e0732013c02722c601cc99c803b2da230fc5c38ab8807701cc013933900060044003803b0e6a168400986d91bfa02cc9f188850d720e6c76087c71df20834229906d033e028c13f80ab0f2e262c62b8c371fce2b42055cb071596418c54c40a380a60522039c0030022009c01d9163034a1b643cb898b17063b2461f96e0807700ec013c0070022000c0518735017201cc64c8213004e04dc30793c7078e116c063801d2955028e05180ab16924acc56840bb8642498a055ce63015502ce3e882370d75))))) (q (q (q (ReplayFast.packedGroup 6 0xbc3cc8b69013e26342fa89b916de02945c8884482ff1d3c38892ef0eca3bcc14940d193262f0c05a800d034a06040bf86c70b8102d6068807d0d3e02d40878ad1169e28043cc83b3064226344c9898b132e09bc5b48c57013e26e44bc8bc3170620848698b6f0cfa1c9c0c585290a463bcc440859f0446093c8608e52816b398c0c7818913ea323c05a418b8d420bc40c58522831f066c0df41899e2230fc56540b5a73e1cba008d2f5062e00448a4813481072cbc3888b3080973bcc10a86d0808f0fcc8d340118f3a265442f8993111a26344dc81e3009600440c487bb0316063c6814011931630dc0ea804b0106011c291898b186e264c44680b50b3e1f6c94c8010808f1e644ca885f0c72011a0f2cb17004e2a620f1c72906261ee41608f5e81071c9c2a38d2309ee020a0efd6090799076e3db81d98be22c020ebc2fd017e22220e8c24f131a262c16a8eb517061d6421a836080572d8421d879a805300a40158cd6839718e41f987dc8393095477983610212007a0dfcc3f022102ee05d812e837b27c458a8af3012a2ac20ddc13b1c8203ea0dcc4f9076a2112049c0930b3e13e427788650a9d05860b08906827f26e461b882123ba4b947ef884481a304fc1808129038a03420dac1b90ba1058e98d83451ee23cec0b140038006112a0d7c0030bbd06a600194d6810f000c04341a780065bba0d2c00308d105d60018174833b000c0ce41a380060c120cfc0030791066e00181a88333000c17b41978006551a0c3c0032a6d061600182d08307000c8034181800658a20bfc0032b4505f6001934e82cb000c9ab416380060b220aec0030bc1055e001942a82ab000c676414980065a5a0a3c0032d05051600183728287000c144414180060e2a09ec003050904ee00195568273000c24d4137800607ba098c00313f904be0018b468253000c0cd41278006065a08ec003153904560018b0a8223000c5a6410f80062d52080c00315f103ee0018b1a81eb000c59f40f180062ada061c00315c9023e396855680fb000c04789ed167e2b1c59d8797131a264c4cb89b9194e2f0c41090d300fa00bc05f88ff0a52159c291887729662dbc17880c3162653ec07d8b61067600dc1a080d5062e033e0d8824281871564018407d8006023c59f8ac700fa2d02052c3b90f720b0c62b408f811e322c006408f8006030c13080cf26de1e5c4c68ca118d2507c5a780778f2e262c61b8993178629bc4c692230d1a32844dc80e9132e208403b89f707d202440e580a480ef1a3403b8a6f05fe023c1db88a305ca2da2074c72d0f720b0435540e58f2e262c61b89931786263407283ad0abd03964dc8a6b0d1a01dc91186710bce469a067c00319162b3a061cc8b018600c44e88ad115421e5c4c68993131632849118bc3186e41dc53780cd8196024e3cb898b186e024c28480c7876e157a062c331024218142c0859f1e3a23ec2e784cd0851030e001868d156e5ae445840bf8e4e17d46914031800600c408b82890342000c0cd8151005e17c43468721027e349c3db89a31d2a243c64183350006066c0178b8502a101ee2cf80b518c23f22018c00300622afc5818b0b283e2c1a018c003006227b459f8ac729662da43cb85f1192e20fc219403180f600bc0068797131a26e43f280030f2e2634650802f169a5aac018407b80064dbc3cb898d1326262c64b8ca1178630dc63480bd283e26e4899807b169d02f6001952e8167000c59a40ab9b42363c7ef82ef0c09027e1dd905f16d102662f880fd007901f64f68795192e20fa03dc68d244601dc3b0403d807a1e52023d06518fd00fe3cc898b19aa30dc09083d0807b0a7c4c64027821a45e2011c11d1525005e2fe86a880270ca40b0810501ae0312008c2ef2005001e37a89ab0df1000e0088027002e000c017803f0ff223249288ec1000e0044001803f0ff2009c464835507b249441cd802f002e003419081a1002605440db8695109210841b8895d01ca008a01dc3d91aa210440f083150a69004600b8003001a009c0178013007627a45808b310f320c844c689931316265c5b08b9117f6329c45f8979170633544108b2f002219f439a8047007a06ac12880e9261e2c441248ada808f000c0138017001a19b406e820d030215ca01ec003002e0034190910f11862e44013869f0f6600dc43a858b007a418c62b81e11aca037a01ec867004e000c00b800d005e0e6c1ce83af1e3e058c29485ed0982175201dc03b0079001e39a80ab248e2f5c3b882cd000d00ee001802f004e1fe4928839b1192005c99c800d0f32418c4c68bfb194e3ad4008833b067a07e410680dd0d2a00ec39a9085248e10dc6bd403b802e000c0068799131a011c01387f924a20e6c01788c926720264a8a803a807b009c00187f924a20e6c01788c9002e4ce4006801313ba2c1c56a87991f36315c82e83d9131a262c4cb8aa7041a22fc5c18821085a0e041c195fb017a3544582829102b6049c01dc8bf0706057c1c08ca70f32265c4108413082207841708871112616fc7ea803a804f009c01e803e80631e644c68bfb002232840188d9316c20c9c1be836a807b005c0138003001a322c5964037a21e13f475a40318f1e1e644c68ca717f6125c8ed8d930d220e6413d833e804f000c009802702a2045c0e28017001a0c8401b86e50062) (ReplayFast.packedGroup 6 0x1340478059014a168402d86d91d0a17c4627800d22de1eda02dc00d014a00243258059009a00bc02d8797131a264c4cb89b912f2208406685f111fa0e6c527852c819b0334004802f017e013405289dd15aa47741d183171cd243540c584190bda0af472940cd809a0024017808f960e17c404740c597f632d414f8b068173003402c84df024a121c0268009005e1e5c4c689b901724db460040b981721e5c4c9888d131a26e402689d515aa2a8c5038daf1ae6093c0f580bb8a46114205ccae1069e421c55940b5970633540e74059809a00240178797131a26e4b6085f115aa2c0cb628b06809b02e43cb898b132a2e0c66a885f009a02ec2ac80010dda0162015c329005501665448ad31c7a2b5a026c00d01721e5c4c58cd5170602d4052894b023e0164a2296e1018a15640ce804d1af25844081836d0c85031605c879713162e0cb70944513aa2a8c2ac8045033902e600680b5014a366422e85ad018a1e5c4c689b9019a161c4a480f9226e02e40bb40cd801a17b430890011d7902e6006898d1372117405c40c5801a02d422e8ae10f2e26344dc80b9a3ba1c344a440b5814a1e5c4c6898b13722e0c66a96c10bda02d41d480b90ca62a245698e3d045d02e600685b101ee161c155843726e65b8205ac009005e1e5c4c689b92d8217dc2fa8ca113162e0c4c98bc312f2029424385ad095607c41d480b901765b1405a40bb95c215648b040b9801a0ea4b6085ed01ee05342c396e1086e254205ac02918d22b74997868d0966320c074935906f102ae8068796814b531c059409f98e20032047ce6915c101be006845d01ee16d42c384ab129201bc965407d93ea00f45834079965a2bbc346893d1621018e1948f6d06be0424256405b954e0aec551404d8d2a1e6c4c58b832b5624f4a2240478556003201dc79b131a26e40ed40098012043c09d81be801300245008ae70dfa2d3a004d16300121a7c61f8ae113ea011a00dc485003500c6006845f0e6e2522004c009007604c4061810f01ea03ec3468797131a264c4c58ca1186e33540dd80cb022a00c45b0403b801200ec5008b1d15ce2d0434683a30f2e39a44c68993131632844dc8bc319aa4d04b6291dd1aee03a40268b0d096217ec607808f0a1225a40428778809b00ec5a08797131a328434689b901d22b9c1d18d772d8a39a49a0898b19aa264c5e18009163a280406580a7180617dc4b78eb50962021428483310b7d00ee01d8add13da5564023cc3f0f2e39a44c6898b132e01344dc8c37104247747ef92e509f6211201dc0090d1a1e5c4c689931316265c65089b9178630dc4108c6901d229bc01d804715ae2b545038ed107a1011e072804703960bfc026c3df0121011e1d183df126a20ea01dc797131630dc3468993178629bc4c68ca1137203a46349223019900c6258868d178659a419881210ec60fc40558119018900262ac803122c600245a08add13da011a004c03122c615640048b0d15ce1a341d18329084e1e5c4c6898b132e024465089b9117e00945c1882101d235dc1c0838328ee3db2004c031035e458c2ac85890f2e26344c9898b19422f0c61b8b8318d229bc004803b16fa0ca405c4047960630fc3cb8e69131a262c4cb80910bf204fa01dc3a30f2e39a44c6898b132e02442fc89b9186e20845358f4516e624d44c48410806303d4346954b0185002602380e5223a364419483ef25d20024887856280530ccc006c0b5005e00340148129038a0ad40d08321007600c40a8869f0fca17c421389a3134a26a47d18ccb0d2e1a6445a8979104203742df85cf10fa013434c806304460f0402d89da80c74d9c682805b8eb2141a026c7270e520e6201dc0b5001a00a419081a1038a04a42ac816d2cba045c01d89a3134a22a445a88ed1be6212c4bc92c51b9e19f46af86970d32083402d819508ea51d402681670b161374440853f1506088c3628d04809b06541068117034204a438687270e521afc03180d9086e220ca79854510560134248405b9abe0c8433e81c50252117435e86bf0db21c340e689db0a7e1d642c5403b805202d4006812903420c84017855902da597408b82b5038a434c5b78d2d11fe1c3439385290a12220401d819508ea016c34b86990b8a044c0318e19114a2e0c66a86410c5a1652031c20d0446070c35d405b90963194467818a807700a405a802f025200340d083212cba045c5b7816f0e1a00ec22e8d99198211cc2ae84ab04b61e243848f7102e205741c9403b805202d4006812903420c840b6827706aa098402d83d9116645a45db8d5d1abe044c01d89a31152212c28092c4807702d400680290252016c46681a1056a07140178b6f11fe1c9c01d4029816a0034017802902621e64190898d13162e0c66a867d00f203ec601842500c6162a03cc0b500fa00a40888079022a00343cc80d100921a7c1908b91131a443c75a809f073a030c1cd811a813f1a643cc899312f20c840988c5704de417406e85cf01be007c604407980fa02d4006802f005204c408887990642156407d80bb005601240e88101123e03c2014c09f016a00341d9807d0d3e00bc3cc80bf16d226344c989970bee26e46538979178620848698b6f0052148c0c588730642443c19d8079062e0dfc20c81b101aa078203cc34100f1027e05a800d064227d41d9807d0d3e)) (q (ReplayFast.packedGroup 6 0xe3202dc02b00b501e60fb813a80ab00ac01e8b4f13ea2c5c3ca8f33131a264c4c5839b076a0edc5e18c37031e3b4417f8b3a805701540158799131a2fec4618cb5012201bc06787110e4e1ca45b4808700f1026650380ba80f301540158091019e2da401e8799131a2fec65a806f00f2264c446812515fa025406c4091807a00ac02a807d8f3226345fd8cb5005e01f47318b0d071a2c7203ec03d0f3226345fd8cb5132e20844c58c3713722d3c5838ab3273e2c5c5038ed1234a0c441e8406f824a01f2015c055005600f4004806f01221c4405a81bc812300f455989f5162e025457a405580561c3401e800901720574066817702b6046c35f80d3086e1154a7e879501da26344c992a517f62f0c2b989e6805702643ea809100aa00f40928797131a264c4cb8ca1111a2f0c410802b01121c843948d6b16262abc04a8d73049e074402782650656209c43f80de8113328401589b902821b9459d8ab3162e0224396872b014e285c346824f12de1b3c29384770ede00e417382f323e214a204cc091007a060cb79862f1bd5024601e802f0196060c0aa96f306b61e544c68993131626e45e18c3718f6281c76880730e524bf41e8407396761cb43384055807a011c29b8055005e17c407e80730e420e345894073824a026202ac0470a6e00f409281832de60d6c3ca83e51316265c0488c7f186e208435b814b0fb64b9428485670e7221dc94b403d8012015401e855900e6348c1e985f10086029612d813921d901ce01e805500b747fc0c7403d80e601542ac803d023e04f4876403d801200ec02a85590e1a0f4c03980cf16d20e6c243803d0c964e1c876825d028e0344006826d01ca269a01ec3d3024a156403980cf16d21e5c4c9888d01b226345fd8267132e208446182c5007a1c9c1db85290ace20a443b804f014a563402d8d731571016e3cb898b186e016a06cc2c513ba2c1c55383b70e4e02ee05d8d72819f04942f885f50bee1ed44ee8b07154e1e643948317132e159c4108877019d01ce00480550e1a0f4c2ac8125017203340c7817702b6046c1cd807d0d7e1c4422a94fd01da4a949618b0480ab0f4c2ac805501b2348c3cb85f100e626344c989dd160e2c0c7898317194226e44bc888d178634bc354950b096609a4246914281b301541e9855904c2031669180738be217d42fb89dd160e2c0c1d58f13131a264c4c58db1194226e44bc8bc3170603a425985230276141c28c40558ab20f4c29b85f102821b94092807d0e421c9c39489ed0f322da44c688c3010d014e05c805321da37c43b8930f1ee2053ca55403b824a015403981d90f3200ec4c68bfb1372230c0628cb50f761c9c38887291602021e0928dd7031a01b429488fb10a2020e11a80d880f32a9c1c68aa880e700bc039405580aa011c03c806f035901e602a80470f32264c5e18979131a26e465080790056121c5968aad16623a3c259935880ab049c0048559010e015459b8163010600ea043c087005e2cdc3cb899313162f0c5c18aad1fd60f9472540878ab2021c00480b9031e03340bb815b0736046c799870d16621afc38894fd08aa2cbc95280ec810f049c0048559036205240b18086836300bc0a441af88ee00e20d6c9e9155a2c4404a8aee801b3d8400641a9929200320cec2eb0019064e6c5800c831f563c0064029805209aa0c4c463001905de26f800c82e31854006416996ae00320aec94b0019056e864800c829b179400641478a5a003209fc6430019025e04b800c81db03b400640eb805203aa09ed277001904ee0148378827357c40064121ac82003208dd01900190466105800c82274b64006410980521b72081d2a1001903e6951800c81ef40dc00640f3a2a20032077c0f90019039e07b800c81cb03cc00640e1869a003206fc02904490376014822081b300a407340d584760032068c2330019033611c800c818708ac00640b986ce003205ac443001900f609285f1007902960f081b3035a174a049c797131a26e4503898b186e189496888fd058a17c45fd8267118600241ba83e7223a024a015c02b13e9023e17d800c807b3144016803c810f28cc01d4063801a03dc30a405b8c4a075a02cc5f10f6a5412026c1e5169d00ae61a8cae80130134015811d001203ec06192050f3900de23b86050a065122009c79b131a262c05a8eb480130134015811d0222030c0988009005e016c080879d131a264c4c5899712f22e0c4108559022a12dc02c81a90652004c887803700c614a4972816680b7003402680c30f362634043813d06521b644bf812f0092454202cc15b0be60e840c9402b809a04440618131001200bc02d80fb00b200ac080405b801a013406180590f2e2634043813d06520d9c4bf812f2c82563c09c92bc80b3003402680c306521e5c09e898d09be3ad434680f4809b0034004802f00b2016c3cb898d17f626e4052804d001200bc742808e814b17c42b787b7086e1c3435f81690d71016e02c804d001200bc05c808f0f3226345fd89b9118632d402d85f11bae15bc47e8daf1d7a051c3db80e101ae10dc38682c50ace14a44a28869006e12fc9f2837b01dd016e026805b01721e644c68bfb196a265c410898b19aa264c4bc89b9001200bc047848715aa2bf454683a303824bd48ee8c6f017e300c0c585f70f0e04d202dc009005e) (q (ReplayFast.packedGroup 6 0x265c410898b19aa264c5e1888d000a00bc2ac800b152a2abc59d8b131ad64bd405f91d318064524b75852904a6093444080df2379002e01380050ab21e544c689971042264c5e1802f0faa1c840444005804e002c5198fad000a02ac6918797032226344c9898b194226e44ac8979178630dc63480e90d524d04291850911e60044a95842b29e200aca7783e907ce2f8c03d8b4280232ae45a78fdd1691002e3728011001600b40aa400b802200a40ba86e5004e1e5c4c689931316265c65088c312f233544108c690ab2060c8e9800b15722d04b798b4f062e41dc6e380bf003e4524291400b99aa474c61b800906ea01048bc862f1e3a31ec1f38107058e002c36188d3099601a42fa8132802300a40ba802707a6060c3ca898d132632845fd89b912f223bc63480cb02aa58dc0088ab916825bcc5a79077236a006c6974011805205d40138795131a32846348795131a2fec4dc9637131630dc8d2801114f600fa008c795131630dc88b89971042264c4bc8aaf16765a44008402b8c4a0bfa013c00906ea009c015802f006a28cc05587991a4606444c689930be217d44ac8bc313ba2c1c58283b50a72226c0bf4035805600bc3728035005b17c400483750f2a2da4628898d076e0ed40168bfb1372230c5c287b709f201b42b388fb10d2488420f81de806b009c015802f04c200a44ee8a8d160e14dc5818f130f3602fc5b28db1131a264c4c585f7194226e45e18b8301d2148c09d81f7039100ae0138261007628cc7d6802b00aa00143cb80ab1a4636c41db83b5131617e401b402b80763eb4519802704c21e64691898d131632845fd89b9186e31a43dc80350056064405680e91b6201e45b0403b804e00a401d8795131a264c4c5899719422fec4dc8bc3186e2e0c66a882118d205d40c181552c6e01142fc810d030a49040238f33076a14a428481af0c81011e01481752de61ed476883e508e201ca022c1550f2a26344dc8bfb2c6e3284634898b186e264c5e187b716d25bcc02f82c51da231ec3a5803f21fa01ca01dc6e5004e00a4004837502ea05543cb898d131632845fd89b9118630dc63483d30be22e1447e87b70ade1b9c06b83b52de613e4036856701260c3447d886917a2083a015cb0d00ee2c0a013c027005e1564015826100521e644c9898b1a4625e466a85f50bee00ec54a8b3b1626474c97a893318065baa01dc799131a32844c589b90d1a00bc69185f70bea03a43558037827607dc61040278ab200ac130802902ea060c69187971e6606444c6898b1942335463480cb0bea0ed42948881004e011c5a0400596762d040028b38805700a401587270e521c8454a89ed0ab22c4c3ca89931316265c5e18c37170633544108037005e474c601823d021a05ac23b801306560cb42d58605061e452201bd6f3245e032a015ca330dca00a401587d5005e2a644fa8b3b0e5a1a342ac8b170f2a26344c9898b1d6a26e45e18b8319aa300c8e980a712de0214086832b065a02c420e402b819609840148797131a262c6508c3717063354634855900562c7454f8dbd021a18b431880131bb60cac19680da805701dc01d4029812a02444c58cd5132622344bc802b01f6016c03e811102620494499802901e2055c0228086805300a40ae8036812b002401485590056018c01bc02b0f2e264c5e1811500fa00a408880b9019a05dc01b811b020203dc069812f03021224680407d80fa0246015814480fb00ac03e80fb0e1a00dc078805b022204c409289931316011416a888d19aa1d6c043c7591ae6013c41282510b0501f6015870d006e00a40048063814a04da01bc029005603340ae86bf0236056408a402980561e5c64b898d1942262c61b8997104200a4078807d0222264c4bc8d2f02ae1d3428e808701f62f0c07a8131049e2fc40318a17196e08441f1832d006d021e0158111062e03d409280090b12021c0488345024e192c3fa83d700c7261c00a84f100c50246087819b25fa038a043c02f021e066c97e8ce1082e27dc31d407d805600a40788797132e20844c98bc3131a03d408881310e461c9403183d707c20f8c346824f00fa368c65b80fb0eb211dc0508a1680fb1a340d18da280c700ac0888317026200241ba8fb323e20422014c063005209840158797132e20844c98bc312f2262c4c680f5022204c4aaf811500df328434684b317e20054610802508820cac2ec85cf1106141c14b80dc805300a4031c05b005603ec3cb898b19aa264c5e180f5022204c4346867518420cac196825100a7181420e4029805603d4346870d028200ac3cb805b00c60024aaf8115022203d43928723131a2fec4c58131024a0094610832b005252740c385a900a5018e4c58c37192e00ac0888125021e066c97e87db0efe038a02dc02b022200bc087819b187d011e3cc898d13721ee41da8ca1130a3dea01ec0e7031205c201dc917162500ae01e802b008e00ec02d806f00c6277457e8aa70f2e26344c989b912f20b5404a875926b1018e02d802b08c9016e01d8047007a01f202acb0d000a2c1201dc02b0076002407385b100aa348c2f680630b0e117c0814055807616c407380470056348c2f687970b0e26344c98437137222343dc839b032608341848b3b1ad646e4557404780560984023805b018a016c023803d005e01540c1815506b6) (ReplayFast.packedGroup 6 0x25e44ae85ff113a226c47d84b306160074265874f247e05fa00ec0030be206d49f2401b8cee0a02008c003001a000408b8721002206dc3a7848b039a12ac0f880c30036268c4d2806512ba091415792ee803700340008003000a050c017855902da045c3908011036e1d3c245868d1a6a52e42fb85f5076a14a409d86ab1b4a24fc01c8bf729f50046001800d0002005c08b8721028600440e6848b0e9a006a008c001002e045c34681430956030c3eb824500361d343b886cd1ee225344dc8010803712ac0178f671be20fec0d3801d0dbd005e0008003001a045c1aa834b00b9005629181350c9a145c2e8401388ba1c340d440118002003400181170e421ee41cd8ef10955003600081a08017000c1d183dd02be0e0a004c0010006001434a815106ea0c0415c817919d253844d785f90bf60cac4dc89590f721bd41cd83b5051614241438404800f000400183010066250c9a5400580020712001c129000300440178005005200241ba800102620474001811502221e6c04d898d132626544cb895912f22f0c42f8821000e04bc0d28695172a005491f8257106e05f437d96930901001e0008111005204743cd898b19aa2e0c4c98bc3131a00440178131000e03ec8e98c03021a376c0b5801308ee009419584ad0b9e007c3664007800a000402480030052002403190ed01e6044c138813880070004001800100560694014811d026200143cd810d05aa0b4c0788d990201000e2ac80fa80030024008802f0006002c0148799131a26e4006839b000a0674ad983970516034c4cb8821132a217c4ac8bfb00022e145468b07160a3b8406383b5002a1c44003400d8f7601643dc400b80060024008802f000a00a43cc898d131626544cb8bfb1706217c410800b033a034cad98e05072a0f5c7b8851521da32d45c28a8d160e549c0638015017e4d9c12b8888801700440148799132e20844ca885f13262f0c4c689b9000a000c01780090736040c47e87bb0f72139c39b89dd151a2c1c2fb87290a52062c00d80cd013e1afc57494fd08aa005427992a5016d000e00b8009002200ac0148799131a26e42ac802f000a00b40ce800b01de03346cc800307f60fe47b8937b09a600d4010801d090613641cb86110102117c2a6800d0d0e2f74a51403581de023c04b817b22a5000e01580090022156400280290f3226344dc802d0016366401a802f1326031c4ca885f000203340ce80ef131633544bc8959192e0e4c1ca828b1cfe054c001853123a61984181862d25ea148c2cf82df006e09b4040845f001a1c3449940379e52023a001cb17162a000c30f403580522a5c54c8a8f24d22a2a016c39b0f721c340c44017802200ac3cc898b19aa325c2ac802f1662005c25a8b2e8017002400280110052074c005802f033a046407780d1005a014416d80c8805b00bc1c98395055a032404e817a805700140148009004606740778031027e44dc04080d50542002c16e827d0231008e0188102802f00a40114011802e1e5c4c58c37002209d4008879713262f0c4bc898d12b226e40048375140253ac5a48b4f0862348c3dc8b9525de3d54976819122aa13b409140118f2e262c66a89931786001401480090056280454f8b4f00222c7408680270026164492091d30f1e0cac19684770c0a12b43ad86cc802300ac3cb898d13722fec002802907a615640088b0c80571e5c4c58cd5000a00a4004802b004e398c026402787b604e4154825b04b2009c081840480571b943cb898d000a1a7c1e985591cc626e45fd89f5160e281c2f888fd25a206e42b740278e6e13fa00dcaa700522a343cb898b1706264c5e1950b11623bcc36886970b8a04140b54015805207741f1808d08260e6c069819c802323f41cd84610339002e03f80d501f100160028011022a1e544cb882113262f0c4bc898b131a044407a8131001604bc0a08fdd00dd002e002801100360444014811d022a1e544c6802f01ea1a345b0809b132e20844c58cd513262f0c477897917f63284098800b002a009c07d8c03038e01d43ad806a802b001407a8011022a006c0888795131a262c66a8997104200bc3468b610016009c4c98bc312f2230c6508131002a1d640b283ed0a4a147c12780251066174200ac0050036044400881150f2a264c0168589131a25e4650802f0faa03d4098800906ea160c2cf802b002a019c243806a805b2f0c33a80f4805732842be80c1025621a42f980a2804f1a340178029023a2fec24b800902620dd40d5808b23a64c3c07d864b0fea0f5c0858471004a0cac084819100ad006e00280178336067a00ac00500220454014811d0f2a26345fd8ca101ea04c40c38197293a035c05780168023001407a80bd005e1a340888029023a1e5c4c58cd513262f0c098855901f6474c5b0867506560cb4029400b81660016002802f004e002c5198fad01561e5c691839b131a264c2f88ca112f2010c08c820d0d5603fa005c005005e009c01486e500161e5c4c68993132a32844dc89791786217c63480111a461ee42fa85f70be22c1c5468b03154e0ed425980151a5e17fc291852926b212342cf885103ba03aa008c02d0a6d002e004802700521e544c6898b194226e45c1800b0f720e6c2ac8119041a39141c98bf107ae2a545578b13049e3b9a005c02700521e544c68ca118d2)))) (q (q (ReplayFast.packedGroup 5 0x40068005000600440a883010eae002415c87db13621c9c4db8821121e003c386816f019a1afca7e84370e0a578464c85150a7a004c096897108e1004e004801129fa003c06680b900260d6401394930235004e006800106021d5c2f6850d01f20662004c00100060034002801102a2003c34f8487002a05bc0db80130d2a07340bb812d000e00bc2f884090f6e0cb419589a3134a26a4487895d104205cc7aa84c70986173c1bb85070aea4d9c2578470800f00340018001036e1d3c0b78011000e00241aa4015800200340018005090e00440a8800f0036073413b825b049e04e4010802f21da17c40b680150f6e268c4d288b51be625e46978dc71266147400c858b0a7e10240d786ce80330f8c9f5401580020014001800d001e09dc12d8139004243b40b68011005e073418b81510e1a1ca43938019003e142400e801511ba242c44388cb170a475c6b9401d8002003400881510e9a1d643ad8705097e160c00e81fb104224aa00fc00d0002000c0e683170022054450389d3229100660008003001a00140e682770042003c12d813921da1c9c394816d002200bc0a88019002a23744ce8887013100560068005049e0c5c1f08015116a37cc6d186d1009605aa00ac0010006001400683e1002205442f8892712ee268c3c58a07002900660018001001a0014386800f04ee096c09c90ed02da0734127874d0eb21d6c38284bf0046006445a8df30e060d8c3c7832b042a1b3a00cc001000600140068021005e00440a889270032007400f402380020014001800d0eb61d643938729039a00440a883e30a0e160c2918825140e013c4d1888b1ae50086000800d039a093c18082b90eae08645c7401b80060004007801102a21b6404f81690e1a10dc00b802f0be23a6200bc00d00060004007801102a20c0415c875719d24d2c2f8802706a90046000800d0006003c00881b7002607346cc815d032a04b400b802f0ab2006c0b64017800200440db800f002607346cc819506020ae4a8b847500e1004e0018001001a06dc0b789e28023000c000801104ee02d400740118002004400780cd02ba04b46cc81950ab205b400983550046067407080ef027e00c489b808104fa08a40474013800651d4a3040118002000c007870d002209dc009803d0046047c0e9813f08ae0532008c001001a000c39387290e1a003c066815d013e1afc0968195086e15640b6810d08ea51d46b390b3119e24743c0877d0a8a23bc5e181fb2292124c36882570151003e00280010006003408b81430e421a34017801706ea00440a885f10812349c3db832d0656110422489a3134a26742ec800f1be6) (ReplayFast.packedGroup 3 0x4c00881510be21edc4d289791266059c4ce8c1d06aa0d2c00a83510806002c100869702c1005e00b8013801a000c000800900220544007870d00260734010811f062e093c01786bb0d7217c410684370549004e0018001000a003c0b7870d001206540088151019a1afc21b94fd002600bc2f887090e0a0a2c3a68015254a43b40b684750ade2ebc485862d17ee33542c894fb00c10056000800306aa0d2c1d183d92a4a31ba009c001001a0014001800f0e1a033435f84370e4e1ca43888009032a00440a8830105721d5c3ed89b1135e243c6f989b911863bcc50385090a5223cc42880130be2206c04185748027)) (q (ReplayFast.packedGroup 2 0x1c3a7802f0be21edc82489a3121e37cc2f48e1a800b0004001800f019a004c0088151002e00bc2f887b71346243c00280b902360a6409040058006000400b802f000a004c00881510be21edc4d1890f001e03340048195025a51d42b7816d086e43b4090816904e21f5a002c00d0002000c0028009032a) (q (ReplayFast.packedGroup 1 0x340088151001206540098007002e001401781cd0be21edc4d189a5121e222c4bc8d731a5e12342b740078002000c0068013001206540088151036e) (ReplayFast.packedGroup 0 0x30002))))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2466245 : (runProg 6 (evenMask 217) (s2466245,get4 s2466245 0) p2466245).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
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
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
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
  have Z382 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z385 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z403 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z409 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z412 := (m.upC 8 1 [12, 0, 40] (by decide))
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
  have Z446 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z450 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z453 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z457 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z460 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z463 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z466 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z471 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z486 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z487 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z529 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z532 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z538 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z559 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z568 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z570 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z583 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z584 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z586 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z593 := (m.upC 12 0 [14, 8, 44] (by decide))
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
  have Z622 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z625 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z632 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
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
  have Z721 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z723 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z726 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z727 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z729 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z730 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z732 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z735 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z739 := (m.sepC 15 (by decide))
  have Z742 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z745 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z769 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z778 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z800 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z808 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z847 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z849 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z850 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z852 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z866 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z868 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z870 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z871 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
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
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z909 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z911 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z925 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z985 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z987 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z991 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z993 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z995 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1028 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1031 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1032 := (m.upC 20 1 [21, 22, 28] (by decide))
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
  have Z1057 := (m.sepC 21 (by decide))
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1065 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1071 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1073 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1074 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1076 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1077 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1079 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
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
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1214 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1215 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1220 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1229 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1231 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1232 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1234 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1235 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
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
  have Z1336 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1415 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1416 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1417 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1422 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1433 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1436 := (m.upC 28 0 [29, 20, 12] (by decide))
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
  have Z1479 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1480 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1481 := (m.sepC 29 (by decide))
  have Z1482 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1483 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1484 := (m.upC 29 0 [28, 31, 13] (by decide))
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
  have Z1506 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1512 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1513 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1514 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1516 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1517 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1525 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1526 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1528 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1529 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1530 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1531 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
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
  have Z1575 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1576 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1581 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1582 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1583 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1590 := (m.upC 31 0 [30, 29, 15] (by decide))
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
  have Z1650 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1675 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1681 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1684 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1695 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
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
  have Z1773 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1822 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1842 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1844 := (m.upC 35 1 [39, 51, 3] (by decide))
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
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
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
  have Z1926 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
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
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1993 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z1994 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2002 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2003 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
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
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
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
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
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
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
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
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2496 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2502 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2505 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2506 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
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
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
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
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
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
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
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
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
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
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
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
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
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
  have Z3531 := (m.bitC 21 3 (by decide))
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
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3623 := (m.bitC 32 1 (by decide))
  have Z3627 := (m.bitC 32 3 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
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
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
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
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3923 := (m.pairC 1 0 47 0 (by decide))
  have Z3924 := (m.pairC 1 1 47 0 (by decide))
  have Z3925 := (m.pairC 1 0 49 0 (by decide))
  have Z3926 := (m.pairC 1 1 49 0 (by decide))
  have Z3929 := (m.pairC 1 0 52 0 (by decide))
  have Z3930 := (m.pairC 1 1 52 0 (by decide))
  have Z3931 := (m.pairC 1 0 55 0 (by decide))
  have Z3932 := (m.pairC 1 1 55 0 (by decide))
  have Z3933 := (m.pairC 1 0 59 0 (by decide))
  have Z3934 := (m.pairC 1 1 59 0 (by decide))
  have Z3935 := (m.pairC 1 0 61 0 (by decide))
  have Z3936 := (m.pairC 1 1 61 0 (by decide))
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
  have Z3963 := (m.pairC 2 0 47 0 (by decide))
  have Z3964 := (m.pairC 2 1 47 0 (by decide))
  have Z3965 := (m.pairC 2 0 49 0 (by decide))
  have Z3966 := (m.pairC 2 1 49 0 (by decide))
  have Z3969 := (m.pairC 2 0 52 0 (by decide))
  have Z3970 := (m.pairC 2 1 52 0 (by decide))
  have Z3971 := (m.pairC 2 0 55 0 (by decide))
  have Z3972 := (m.pairC 2 1 55 0 (by decide))
  have Z3973 := (m.pairC 2 0 59 0 (by decide))
  have Z3974 := (m.pairC 2 1 59 0 (by decide))
  have Z3975 := (m.pairC 2 0 61 0 (by decide))
  have Z3976 := (m.pairC 2 1 61 0 (by decide))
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
  have Z3999 := (m.pairC 7 0 47 0 (by decide))
  have Z4000 := (m.pairC 7 1 47 0 (by decide))
  have Z4001 := (m.pairC 7 0 49 0 (by decide))
  have Z4002 := (m.pairC 7 1 49 0 (by decide))
  have Z4005 := (m.pairC 7 0 52 0 (by decide))
  have Z4006 := (m.pairC 7 1 52 0 (by decide))
  have Z4007 := (m.pairC 7 0 55 0 (by decide))
  have Z4008 := (m.pairC 7 1 55 0 (by decide))
  have Z4009 := (m.pairC 7 0 59 0 (by decide))
  have Z4010 := (m.pairC 7 1 59 0 (by decide))
  have Z4011 := (m.pairC 7 0 61 0 (by decide))
  have Z4012 := (m.pairC 7 1 61 0 (by decide))
  have Z4013 := (m.pairC 7 0 62 0 (by decide))
  have Z4014 := (m.pairC 7 1 62 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4024 := (m.pairC 11 0 47 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4038 := (m.pairC 19 0 42 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4040 := (m.pairC 19 0 47 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4053 := (m.pairC 25 0 42 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4055 := (m.pairC 25 0 47 0 (by decide))
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4140 := (m.pairC 47 0 49 0 (by decide))
  have Z4142 := (m.pairC 47 0 52 0 (by decide))
  have Z4143 := (m.pairC 47 0 55 0 (by decide))
  have Z4144 := (m.pairC 47 0 59 0 (by decide))
  have Z4145 := (m.pairC 47 0 61 0 (by decide))
  have Z4146 := (m.pairC 47 0 62 0 (by decide))
  have Z4148 := (m.pairC 49 0 52 0 (by decide))
  have Z4149 := (m.pairC 49 0 55 0 (by decide))
  have Z4150 := (m.pairC 49 0 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 0 62 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4159 := (m.pairC 52 0 59 0 (by decide))
  have Z4160 := (m.pairC 52 0 61 0 (by decide))
  have Z4161 := (m.pairC 52 0 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h27 h28 h32 h44 h48 h51 h52 h58 h59 h61 h64 h91 h105 h115 h120 h122 h125
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := posOk (f:=f) (i:=51) ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mpr h51)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u105 := posOk (f:=f) (i:=105) ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mpr h105)
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u96 := (R u32 Z1587 32)
  have u41 := (R u105 Z2064 105)
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u121 (R u105 Z2937 105) 121)
  have u113 := (R u121 (R u105 Z2942 105) 121)
  have u89 := (R u121 (R u105 Z2944 105) 121)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2466245 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z3314 u96 96) u120 120),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u1 Z811 1),Z3937,(R u1 Z811 1),(R u1 Z811 1)⟩,(R (R Z1583 u91 91) u96 96),(R Z2355 u48 48)⟩,⟨⟨(R u70 (R Z280 u69 69) 70),Z3491,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨Z999,Z4013,Z999,Z999⟩,(R Z1795 u115 115),Z2482⟩,⟨⟨Z472,Z3689,Z472,Z472⟩,⟨(R u71 Z1152 71),(R Z4115 u48 48),(R u71 Z1152 71),(R u71 Z1152 71)⟩,(R u70 Z1938 70),Z2736⟩,⟨⟨(R u6 Z635 6),Z3837,(R u6 Z635 6),(R u6 Z635 6)⟩,(R Z1450 u61 61),(R u105 Z2152 105),Z2875⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3339,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z866,Z3957,Z866,Z866⟩,(R u1 Z1650 1),Z2377⟩,⟨⟨(R u71 Z313 71),Z3546,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨Z1039,Z4032,Z1039,Z1039⟩,Z1833,Z2547⟩,⟨⟨(R Z525 u91 91),Z3724,(R Z525 u91 91),(R Z525 u91 91)⟩,⟨(R u57 (R u27 Z1220 27) 57),Z4133,(R u57 (R u27 Z1220 27) 57),(R u57 (R u27 Z1220 27) 57)⟩,(R u7 Z1973 7),Z2764⟩,⟨⟨(R u70 Z674 70),Z3875,(R u70 Z674 70),(R u70 Z674 70)⟩,(R u32 Z1484 32),Z2254,Z3096⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3386,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z896,Z3975,Z896,Z896⟩,Z1701,Z2409⟩,⟨⟨(R u1 Z382 1),Z3593,(R u1 Z382 1),(R u1 Z382 1)⟩,⟨(R u6 Z1074 6),Z4053,(R u6 Z1074 6),(R u6 Z1074 6)⟩,Z1854,(R Z2593 u122 122)⟩,⟨⟨Z568,Z3776,Z568,Z568⟩,⟨(R Z1294 u58 58),Z4152,(R Z1294 u58 58),(R Z1294 u58 58)⟩,Z2011,Z2797⟩,⟨⟨Z709,Z3899,Z709,Z709⟩,Z1513,Z2270,(R (R Z3184 u58 58) u64 64)⟩⟩,⟨⟨⟨(R u6 Z258 6),Z3439,(R u6 Z258 6),(R u6 Z258 6)⟩,⟨Z951,Z3995,Z951,Z951⟩,Z1741,Z2433⟩,⟨⟨Z434,Z3644,Z434,Z434⟩,⟨(R u7 Z1113 7),(R Z4086 u120 120),(R u7 Z1113 7),(R u7 Z1113 7)⟩,(R Z1900 u69 69),(R (R Z2696 u115 115) u120 120)⟩,⟨⟨Z599,Z3811,Z599,Z599⟩,(R (R (R u27 Z1346 27) u28 28) u59 59),(R u121 (R u105 Z2102 105) 121),(R u51 Z2817 51)⟩,⟨⟨(R Z761 u48 48),Z3919,(R Z761 u48 48),(R Z761 u48 48)⟩,(R u32 (R u27 Z1539 27) 32),(R u105 Z2309 105),(R (R Z3236 u59 59) u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3318,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u65 Z830 65),Z3941,(R u65 Z830 65),(R u65 Z830 65)⟩,(R u32 Z1590 32),Z2359⟩,⟨⟨(R u7 Z295 7),Z3509,(R u7 Z295 7),(R u7 Z295 7)⟩,⟨Z1003,Z4018,Z1003,Z1003⟩,Z1800,Z2486⟩,⟨⟨(R u27 Z480 27),Z3696,(R u27 Z480 27),(R u27 Z480 27)⟩,⟨Z1158,Z4120,Z1158,Z1158⟩,(R u70 Z1946 70),(R (R Z2751 u113 113) u125 125)⟩,⟨⟨(R u6 Z647 6),Z3854,(R u6 Z647 6),(R u6 Z647 6)⟩,(R Z1454 u61 61),Z2170,(R Z2883 u64 64)⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3353,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z872,Z3961,Z872,Z872⟩,(R Z1661 u41 41),Z2381⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3566,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨Z1048,Z4038,Z1048,Z1048⟩,Z1839,(R (R Z2562 u52 52) u58 58)⟩,⟨⟨Z529,Z3739,Z529,Z529⟩,⟨(R u57 (R u27 Z1229 27) 57),Z4138,(R u57 (R u27 Z1229 27) 57),(R u57 (R u27 Z1229 27) 57)⟩,(R u7 Z1978 7),Z2768⟩,⟨⟨Z682,Z3879,Z682,Z682⟩,Z1488,Z2258,(R (R Z3100 u122 122) u123 123)⟩⟩,⟨⟨⟨Z141,Z3408,Z141,Z141⟩,⟨(R u51 Z902 51),Z3979,(R u51 Z902 51),(R u51 Z902 51)⟩,Z1710,Z2413⟩,⟨⟨(R u65 Z399 65),Z3613,(R u65 Z399 65),(R u65 Z399 65)⟩,⟨(R u70 Z1086 70),Z4058,(R u70 Z1086 70),(R u70 Z1086 70)⟩,(R Z1874 u5 5),(R u51 Z2613 51)⟩,⟨⟨Z575,Z3783,Z575,Z575⟩,⟨Z1309,Z4161,Z1309,Z1309⟩,(R Z2033 u48 48),(R Z2803 u120 120)⟩,⟨⟨(R u71 Z721 71),Z3903,(R u71 Z721 71),(R u71 Z721 71)⟩,Z1525,Z2276,Z3204⟩⟩,⟨⟨⟨(R u6 Z262 6),Z3446,(R u6 Z262 6),(R u6 Z262 6)⟩,⟨(R (R Z976 u28 28) u52 52),(R Z3999 u48 48),(R (R Z976 u28 28) u52 52),(R (R Z976 u28 28) u52 52)⟩,Z1745,Z2464⟩,⟨⟨Z443,Z3652,Z443,Z443⟩,⟨(R u7 Z1122 7),Z4102,(R u7 Z1122 7),(R u7 Z1122 7)⟩,(R u6 Z1909 6),Z2704⟩,⟨⟨Z609,Z3820,Z609,Z609⟩,Z1416,(R u121 (R u105 Z2109 105) 121),Z2821⟩,⟨⟨(R Z786 u96 96),(R Z3923 u48 48),(R Z786 u96 96),(R Z786 u96 96)⟩,(R u32 Z1544 32),(R u105 Z2320 105),Z3247⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3323,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z849,Z3945,Z849,Z849⟩,(R (R u32 (R Z1609 u28 28) 32) u64 64),Z2366⟩,⟨⟨(R u71 Z301 71),Z3515,(R u71 Z301 71),(R u71 Z301 71)⟩,⟨Z1022,Z4023,Z1022,Z1022⟩,(R Z1822 u52 52),(R u57 Z2496 57)⟩,⟨⟨Z487,Z3712,Z487,Z487⟩,⟨(R u32 Z1174 32),(R Z4124 u48 48),(R u32 Z1174 32),(R u32 Z1174 32)⟩,(R u70 Z1951 70),Z2755⟩,⟨⟨(R u6 Z653 6),Z3861,(R u6 Z653 6),(R u6 Z653 6)⟩,Z1468,(R (R (R Z2194 u41 41) u44 44) u59 59),(R (R (R (R u57 (R Z2929 u41 41) 57) u58 58) u59 59) u61 61)⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3373,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z878,Z3965,Z878,Z878⟩,(R u65 Z1679 65),Z2395⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3572,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨Z1057,Z4043,Z1057,Z1057⟩,Z1844,Z2579⟩,⟨⟨(R (R Z551 u28 28) u44 44),Z3749,(R (R Z551 u28 28) u44 44),(R (R Z551 u28 28) u44 44)⟩,⟨(R u57 Z1235 57),(R (R Z4143 u48 48) u120 120),(R u57 Z1235 57),(R u57 Z1235 57)⟩,(R u71 Z1993 71),Z2777⟩,⟨⟨(R u7 Z694 7),Z3883,(R u7 Z694 7),(R u7 Z694 7)⟩,(R u32 Z1493 32),Z2262,(R Z3104 u122 122)⟩⟩,⟨⟨⟨Z164,Z3415,Z164,Z164⟩,⟨(R u27 Z909 27),Z3983,(R u27 Z909 27),(R u27 Z909 27)⟩,Z1721,Z2418⟩,⟨⟨(R u105 (R u65 Z412 65) 105),Z3619,(R u105 (R u65 Z412 65) 105),(R u105 (R u65 Z412 65) 105)⟩,⟨(R u70 Z1095 70),Z4062,(R u70 Z1095 70),(R u70 Z1095 70)⟩,Z1881,(R (R (R u51 Z2619 51) u52 52) u59 59)⟩,⟨⟨Z579,Z3789,Z579,Z579⟩,⟨(R (R Z1319 u89 89) u122 122),Z4165,(R (R Z1319 u89 89) u122 122),(R (R Z1319 u89 89) u122 122)⟩,Z2048,Z2808⟩,⟨⟨(R u71 Z729 71),Z3907,(R u71 Z729 71),(R u71 Z729 71)⟩,(R Z1530 u96 96),(R (R Z2297 u41 41) u61 61),(R (R Z3209 u122 122) u125 125)⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3469,(R u70 Z272 70),(R u70 Z272 70)⟩,⟨Z986,Z4005,Z986,Z986⟩,Z1751,Z2469⟩,⟨⟨Z457,Z3658,Z457,Z457⟩,⟨(R u7 Z1129 7),Z4106,(R u7 Z1129 7),(R u7 Z1129 7)⟩,(R u6 Z1918 6),Z2713⟩,⟨⟨Z616,Z3825,Z616,Z616⟩,(R (R Z1423 u91 91) u96 96),(R (R (R Z2140 u41 41) u44 44) u58 58),Z2846⟩,⟨⟨Z792,Z3929,Z792,Z792⟩,Z1549,Z2335,(R (R Z3260 u123 123) u125 125)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3331,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z856,Z3951,Z856,Z856⟩,(R (R u32 (R Z1613 u28 28) 32) u64 64),Z2371⟩,⟨⟨(R u71 Z309 71),Z3522,(R u71 Z309 71),(R u71 Z309 71)⟩,⟨Z1031,(R Z4028 u120 120),Z1031,Z1031⟩,Z1827,(R u57 (R u51 Z2503 51) 57)⟩,⟨⟨Z504,Z3718,Z504,Z504⟩,⟨Z1186,Z4129,Z1186,Z1186⟩,(R u7 Z1965 7),Z2759⟩,⟨⟨(R u70 Z667 70),Z3866,(R u70 Z667 70),(R u70 Z667 70)⟩,(R (R Z1480 u89 89) u125 125),(R u105 Z2209 105),(R (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) u64 64)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3380,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z886,(R Z3971 u120 120),Z886,Z886⟩,Z1695,Z2401⟩,⟨⟨(R u1 Z370 1),Z3578,(R u1 Z370 1),(R u1 Z370 1)⟩,⟨(R u6 Z1067 6),Z4047,(R u6 Z1067 6),(R u6 Z1067 6)⟩,Z1849,(R (R Z2588 u113 113) u122 122)⟩,⟨⟨Z559,Z3756,Z559,Z559⟩,⟨Z1277,Z4148,Z1277,Z1277⟩,(R u71 Z2002 71),Z2786⟩,⟨⟨(R u7 Z701 7),Z3895,(R u7 Z701 7),(R u7 Z701 7)⟩,Z1499,Z2266,(R (R (R Z3180 u58 58) u61 61) u64 64)⟩⟩,⟨⟨⟨Z190,Z3432,Z190,Z190⟩,⟨Z925,Z3991,Z925,Z925⟩,Z1730,Z2425⟩,⟨⟨Z427,Z3633,Z427,Z427⟩,⟨(R u70 Z1102 70),Z4081,(R u70 Z1102 70),(R u70 Z1102 70)⟩,Z1889,Z2689⟩,⟨⟨Z586,Z3803,Z586,Z586⟩,(R u27 Z1336 27),(R u121 (R u105 Z2093 105) 121),(R u51 Z2812 51)⟩,⟨⟨Z739,Z3915,Z739,Z739⟩,(R u32 (R u27 Z1535 27) 32),(R u105 Z2303 105),(R (R (R Z3232 u59 59) u61 61) u64 64)⟩⟩,⟨⟨⟨(R u70 Z276 70),Z3473,(R u70 Z276 70),(R u70 Z276 70)⟩,⟨Z992,Z4009,Z992,Z992⟩,(R u51 Z1763 51),Z2475⟩,⟨⟨Z466,Z3668,Z466,Z466⟩,⟨(R u71 Z1144 71),Z4111,(R u71 Z1144 71),(R u71 Z1144 71)⟩,(R u6 Z1924 6),(R Z2725 u61 61)⟩,⟨⟨(R Z627 u69 69),Z3829,(R Z627 u69 69),(R Z627 u69 69)⟩,Z1433,(R u105 Z2145 105),(R (R Z2855 u115 115) u120 120)⟩,⟨⟨(R u1 Z802 1),Z3933,(R u1 Z802 1),(R u1 Z802 1)⟩,Z1575,Z2346,Z3293⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z3315 u96 96) u120 120),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z814,Z3938,Z814,Z814⟩,(R Z1584 u96 96),Z2356⟩,⟨⟨(R u7 Z285 7),Z3495,(R u7 Z285 7),(R u7 Z285 7)⟩,⟨Z1000,Z4014,Z1000,Z1000⟩,(R Z1796 u115 115),Z2483⟩,⟨⟨Z474,Z3690,Z474,Z474⟩,⟨(R u71 Z1153 71),Z4116,(R u71 Z1153 71),(R u71 Z1153 71)⟩,(R u70 Z1940 70),Z2742⟩,⟨⟨(R u6 Z638 6),Z3839,(R u6 Z638 6),(R u6 Z638 6)⟩,(R Z1451 u61 61),Z2154,(R (R Z2880 u52 52) u64 64)⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3341,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z868,Z3958,Z868,Z868⟩,(R u1 Z1653 1),Z2378⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3550,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨Z1041,Z4034,Z1041,Z1041⟩,Z1836,Z2548⟩,⟨⟨(R Z526 u91 91),Z3733,(R Z526 u91 91),(R Z526 u91 91)⟩,⟨(R u57 Z1223 57),Z4135,(R u57 Z1223 57),(R u57 Z1223 57)⟩,(R u7 Z1974 7),Z2765⟩,⟨⟨(R u70 Z676 70),Z3876,(R u70 Z676 70),(R u70 Z676 70)⟩,(R u32 Z1485 32),Z2255,Z3097⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3388,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z897,Z3976,Z897,Z897⟩,Z1704,Z2410⟩,⟨⟨(R u1 Z385 1),Z3596,(R u1 Z385 1),(R u1 Z385 1)⟩,⟨(R u6 Z1076 6),Z4054,(R u6 Z1076 6),(R u6 Z1076 6)⟩,Z1860,(R u51 Z2606 51)⟩,⟨⟨Z569,Z3778,Z569,Z569⟩,⟨(R (R Z1295 u28 28) u58 58),(R Z4158 u120 120),(R (R Z1295 u28 28) u58 58),(R (R Z1295 u28 28) u58 58)⟩,Z2014,(R Z2800 u120 120)⟩,⟨⟨(R u71 Z714 71),Z3900,(R u71 Z714 71),(R u71 Z714 71)⟩,Z1514,Z2271,Z3198⟩⟩,⟨⟨⟨(R u6 Z259 6),Z3441,(R u6 Z259 6),(R u6 Z259 6)⟩,⟨Z952,Z3996,Z952,Z952⟩,Z1742,Z2434⟩,⟨⟨Z437,Z3645,Z437,Z437⟩,⟨(R u7 Z1116 7),Z4087,(R u7 Z1116 7),(R u7 Z1116 7)⟩,(R Z1901 u69 69),(R (R Z2698 u115 115) u120 120)⟩,⟨⟨(R Z601 u5 5),Z3816,(R Z601 u5 5),(R Z601 u5 5)⟩,(R (R (R u27 Z1347 27) u28 28) u59 59),(R u121 (R u105 Z2104 105) 121),(R u51 Z2818 51)⟩,⟨⟨Z769,Z3920,Z769,Z769⟩,(R u32 (R u27 Z1540 27) 32),Z2311,(R (R Z3237 u59 59) u61 61)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3319,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R (R Z840 u89 89) u113 113),Z3942,(R (R Z840 u89 89) u113 113),(R (R Z840 u89 89) u113 113)⟩,(R u32 Z1595 32),Z2361⟩,⟨⟨(R u7 Z296 7),Z3510,(R u7 Z296 7),(R u7 Z296 7)⟩,⟨Z1004,Z4020,Z1004,Z1004⟩,Z1803,Z2487⟩,⟨⟨Z481,Z3707,Z481,Z481⟩,⟨Z1163,Z4121,Z1163,Z1163⟩,(R u70 Z1947 70),(R (R Z2752 u113 113) u125 125)⟩,⟨⟨(R u6 Z648 6),Z3858,(R u6 Z648 6),(R u6 Z648 6)⟩,Z1456,Z2188,(R (R Z2884 u52 52) u64 64)⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3357,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z873,Z3962,Z873,Z873⟩,(R u65 Z1670 65),Z2382⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3568,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨(R Z1051 u69 69),Z4039,(R Z1051 u69 69),(R Z1051 u69 69)⟩,Z1840,(R (R Z2563 u52 52) u58 58)⟩,⟨⟨Z532,Z3741,Z532,Z532⟩,⟨(R u57 (R u27 Z1231 27) 57),Z4139,(R u57 (R u27 Z1231 27) 57),(R u57 (R u27 Z1231 27) 57)⟩,Z1979,Z2770⟩,⟨⟨Z686,Z3880,Z686,Z686⟩,Z1490,Z2259,(R (R Z3101 u122 122) u123 123)⟩⟩,⟨⟨⟨Z161,Z3410,Z161,Z161⟩,⟨(R u27 Z903 27),Z3980,(R u27 Z903 27),(R u27 Z903 27)⟩,Z1715,Z2414⟩,⟨⟨(R u105 (R u65 Z403 65) 105),Z3614,(R u105 (R u65 Z403 65) 105),(R u105 (R u65 Z403 65) 105)⟩,⟨(R u70 Z1089 70),(R Z4059 u120 120),(R u70 Z1089 70),(R u70 Z1089 70)⟩,(R Z1875 u5 5),(R (R (R u51 Z2615 51) u52 52) u59 59)⟩,⟨⟨Z576,Z3784,Z576,Z576⟩,⟨Z1312,(R Z4162 u120 120),Z1312,Z1312⟩,(R Z2035 u48 48),(R Z2805 u120 120)⟩,⟨⟨(R u71 Z723 71),Z3904,(R u71 Z723 71),(R u71 Z723 71)⟩,Z1526,Z2278,(R (R Z3205 u122 122) u125 125)⟩⟩,⟨⟨⟨(R u6 Z263 6),Z3458,(R u6 Z263 6),(R u6 Z263 6)⟩,⟨(R (R Z977 u28 28) u52 52),(R Z4000 u48 48),(R (R Z977 u28 28) u52 52),(R (R Z977 u28 28) u52 52)⟩,Z1746,Z2465⟩,⟨⟨Z446,Z3653,Z446,Z446⟩,⟨(R u7 Z1124 7),Z4103,(R u7 Z1124 7),(R u7 Z1124 7)⟩,(R u6 Z1912 6),Z2706⟩,⟨⟨Z610,Z3821,Z610,Z610⟩,Z1417,(R u105 Z2112 105),(R u51 Z2823 51)⟩,⟨⟨(R Z789 u96 96),(R Z3924 u48 48),(R Z789 u96 96),(R Z789 u96 96)⟩,(R u27 Z1545 27),(R Z2326 u125 125),Z3257⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3325,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z850,Z3946,Z850,Z850⟩,(R (R u32 (R Z1610 u28 28) 32) u64 64),Z2367⟩,⟨⟨(R u71 Z302 71),Z3517,(R u71 Z302 71),(R u71 Z302 71)⟩,⟨(R Z1025 u5 5),(R Z4024 u48 48),(R Z1025 u5 5),(R Z1025 u5 5)⟩,(R (R Z1823 u44 44) u52 52),(R u57 Z2497 57)⟩,⟨⟨(R u27 Z490 27),Z3713,(R u27 Z490 27),(R u27 Z490 27)⟩,⟨Z1176,Z4125,Z1176,Z1176⟩,Z1952,Z2756⟩,⟨⟨Z656,Z3862,Z656,Z656⟩,(R (R Z1476 u89 89) u125 125),(R (R Z2195 u44 44) u59 59),Z3052⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3375,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z880,Z3966,Z880,Z880⟩,(R u105 (R u65 Z1681 65) 105),Z2396⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3574,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨(R u6 Z1060 6),(R Z4044 u120 120),(R u6 Z1060 6),(R u6 Z1060 6)⟩,Z1846,Z2580⟩,⟨⟨(R (R Z552 u28 28) u44 44),Z3750,(R (R Z552 u28 28) u44 44),(R (R Z552 u28 28) u44 44)⟩,⟨Z1269,(R Z4144 u48 48),Z1269,Z1269⟩,(R u71 Z1994 71),Z2778⟩,⟨⟨(R u7 Z695 7),Z3884,(R u7 Z695 7),(R u7 Z695 7)⟩,(R u32 Z1494 32),Z2263,Z3158⟩⟩,⟨⟨⟨Z187,Z3417,Z187,Z187⟩,⟨(R u51 Z911 51),Z3984,(R u51 Z911 51),(R u51 Z911 51)⟩,Z1722,Z2420⟩,⟨⟨Z421,Z3620,Z421,Z421⟩,⟨(R u70 Z1097 70),Z4078,(R u70 Z1097 70),(R u70 Z1097 70)⟩,Z1883,(R (R u51 Z2620 51) u59 59)⟩,⟨⟨Z580,Z3791,Z580,Z580⟩,⟨(R (R Z1320 u89 89) u122 122),Z4166,(R (R Z1320 u89 89) u122 122),(R (R Z1320 u89 89) u122 122)⟩,(R Z2060 u120 120),Z2809⟩,⟨⟨(R u71 Z730 71),Z3908,(R u71 Z730 71),(R u71 Z730 71)⟩,(R Z1531 u96 96),(R (R Z2299 u41 41) u61 61),(R Z3210 u122 122)⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3470,(R u70 Z273 70),(R u70 Z273 70)⟩,⟨Z987,Z4006,Z987,Z987⟩,(R u51 Z1752 51),Z2471⟩,⟨⟨Z459,Z3661,Z459,Z459⟩,⟨(R u7 Z1130 7),Z4108,(R u7 Z1130 7),(R u7 Z1130 7)⟩,(R u6 Z1920 6),(R Z2721 u61 61)⟩,⟨⟨Z618,Z3826,Z618,Z618⟩,(R (R Z1426 u91 91) u96 96),(R (R (R Z2141 u41 41) u44 44) u58 58),Z2847⟩,⟨⟨(R u1 Z795 1),Z3930,(R u1 Z795 1),(R u1 Z795 1)⟩,Z1550,Z2336,(R Z3261 u125 125)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3333,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z858,Z3952,Z858,Z858⟩,Z1640,Z2372⟩,⟨⟨(R u71 Z310 71),Z3524,(R u71 Z310 71),(R u71 Z310 71)⟩,⟨Z1032,Z4029,Z1032,Z1032⟩,Z1828,(R u57 Z2505 57)⟩,⟨⟨Z507,Z3719,Z507,Z507⟩,⟨(R (R Z1213 u96 96) u120 120),Z4130,(R (R Z1213 u96 96) u120 120),(R (R Z1213 u96 96) u120 120)⟩,(R u7 Z1967 7),Z2760⟩,⟨⟨(R u70 Z668 70),Z3868,(R u70 Z668 70),(R u70 Z668 70)⟩,Z1481,(R Z2221 u123 123),(R (R (R (R (R Z3076 u28 28) u44 44) u52 52) u58 58) u59 59)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3382,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z889,(R Z3972 u120 120),Z889,Z889⟩,Z1696,(R Z2404 u48 48)⟩,⟨⟨(R u1 Z373 1),Z3579,(R u1 Z373 1),(R u1 Z373 1)⟩,⟨(R u6 Z1069 6),Z4049,(R u6 Z1069 6),(R u6 Z1069 6)⟩,Z1850,(R (R Z2589 u113 113) u122 122)⟩,⟨⟨Z564,Z3757,Z564,Z564⟩,⟨(R (R Z1291 u28 28) u58 58),(R Z4149 u120 120),(R (R Z1291 u28 28) u58 58),(R (R Z1291 u28 28) u58 58)⟩,(R u71 Z2003 71),Z2787⟩,⟨⟨(R u7 Z703 7),Z3896,(R u7 Z703 7),(R u7 Z703 7)⟩,Z1500,Z2267,(R (R (R Z3181 u58 58) u61 61) u64 64)⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3433,(R u6 Z255 6),(R u6 Z255 6)⟩,⟨(R (R Z948 u91 91) u115 115),Z3992,(R (R Z948 u91 91) u115 115),(R (R Z948 u91 91) u115 115)⟩,Z1731,Z2427⟩,⟨⟨Z428,Z3635,Z428,Z428⟩,⟨(R u70 Z1103 70),(R Z4082 u48 48),(R u70 Z1103 70),(R u70 Z1103 70)⟩,Z1890,Z2693⟩,⟨⟨Z590,Z3805,Z590,Z590⟩,(R u27 Z1339 27),(R u121 (R u105 Z2096 105) 121),(R u51 Z2813 51)⟩,⟨⟨(R u32 Z742 32),Z3916,(R u32 Z742 32),(R u32 Z742 32)⟩,(R u32 Z1536 32),Z2304,(R (R (R Z3233 u59 59) u61 61) u64 64)⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3486,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z993,Z4010,Z993,Z993⟩,Z1768,Z2477⟩,⟨⟨Z468,Z3670,Z468,Z468⟩,⟨(R u71 Z1146 71),Z4112,(R u71 Z1146 71),(R u71 Z1146 71)⟩,(R u6 Z1925 6),(R Z2726 u61 61)⟩,⟨⟨(R Z628 u69 69),Z3830,(R Z628 u69 69),(R Z628 u69 69)⟩,Z1434,(R u105 Z2147 105),(R (R Z2857 u115 115) u120 120)⟩,⟨⟨(R u1 Z804 1),Z3934,(R u1 Z804 1),(R u1 Z804 1)⟩,Z1576,Z2348,Z3296⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R Z3316 u96 96) u120 120),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u65 Z821 65),Z3939,(R u65 Z821 65),(R u65 Z821 65)⟩,(R (R Z1585 u91 91) u96 96),Z2357⟩,⟨⟨(R u7 Z286 7),Z3496,(R u7 Z286 7),(R u7 Z286 7)⟩,⟨Z1001,Z4015,Z1001,Z1001⟩,(R Z1798 u115 115),Z2484⟩,⟨⟨(R u27 Z477 27),Z3691,(R u27 Z477 27),(R u27 Z477 27)⟩,⟨(R u71 Z1155 71),Z4118,(R u71 Z1155 71),(R u71 Z1155 71)⟩,(R u70 Z1941 70),(R (R Z2747 u113 113) u125 125)⟩,⟨⟨(R u6 Z642 6),Z3840,(R u6 Z642 6),(R u6 Z642 6)⟩,(R Z1452 u61 61),Z2161,(R (R Z2881 u52 52) u64 64)⟩⟩,⟨⟨⟨Z35,Z3351,Z35,Z35⟩,⟨Z870,Z3959,Z870,Z870⟩,(R u1 Z1656 1),Z2379⟩,⟨⟨Z315,Z3563,Z315,Z315⟩,⟨Z1043,Z4036,Z1043,Z1043⟩,Z1837,Z2551⟩,⟨⟨Z527,Z3735,Z527,Z527⟩,⟨(R u57 Z1225 57),(R Z4136 u120 120),(R u57 Z1225 57),(R u57 Z1225 57)⟩,(R u7 Z1976 7),Z2766⟩,⟨⟨(R u70 Z677 70),Z3877,(R u70 Z677 70),(R u70 Z677 70)⟩,Z1486,Z2256,Z3098⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3390,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z898,Z3977,Z898,Z898⟩,Z1705,Z2411⟩,⟨⟨(R Z391 u41 41),Z3599,(R Z391 u41 41),(R Z391 u41 41)⟩,⟨(R u6 Z1077 6),(R Z4055 u48 48),(R u6 Z1077 6),(R u6 Z1077 6)⟩,Z1866,(R u51 Z2607 51)⟩,⟨⟨Z570,Z3780,Z570,Z570⟩,⟨Z1306,Z4159,Z1306,Z1306⟩,Z2017,(R Z2801 u120 120)⟩,⟨⟨(R u71 Z717 71),Z3901,(R u71 Z717 71),(R u71 Z717 71)⟩,Z1516,Z2272,Z3199⟩⟩,⟨⟨⟨(R u6 Z260 6),Z3443,(R u6 Z260 6),(R u6 Z260 6)⟩,⟨(R (R Z973 u28 28) u52 52),Z3997,(R (R Z973 u28 28) u52 52),(R (R Z973 u28 28) u52 52)⟩,Z1743,Z2462⟩,⟨⟨Z440,Z3649,Z440,Z440⟩,⟨(R u7 Z1118 7),Z4088,(R u7 Z1118 7),(R u7 Z1118 7)⟩,(R Z1903 u69 69),Z2700⟩,⟨⟨(R Z602 u5 5),Z3817,(R Z602 u5 5),(R Z602 u5 5)⟩,(R (R u27 Z1348 27) u59 59),(R u121 (R u105 Z2106 105) 121),(R u51 Z2819 51)⟩,⟨⟨Z772,Z3921,Z772,Z772⟩,(R u32 (R u27 Z1541 27) 32),(R u105 Z2313 105),Z3245⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3320,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z845,Z3943,Z845,Z845⟩,(R u32 Z1601 32),Z2363⟩,⟨⟨(R u7 Z297 7),Z3512,(R u7 Z297 7),(R u7 Z297 7)⟩,⟨Z1013,Z4021,Z1013,Z1013⟩,Z1812,(R u57 (R u51 Z2490 51) 57)⟩,⟨⟨(R u27 Z484 27),Z3708,(R u27 Z484 27),(R u27 Z484 27)⟩,⟨(R u32 Z1168 32),Z4122,(R u32 Z1168 32),(R u32 Z1168 32)⟩,(R u70 Z1949 70),Z2753⟩,⟨⟨(R u6 Z650 6),Z3859,(R u6 Z650 6),(R u6 Z650 6)⟩,Z1457,(R (R (R Z2191 u41 41) u44 44) u59 59),(R (R Z2885 u52 52) u64 64)⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3359,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z875,(R Z3963 u48 48),Z875,Z875⟩,(R u65 Z1673 65),Z2393⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3569,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨(R Z1053 u69 69),(R Z4040 u48 48),(R Z1053 u69 69),(R Z1053 u69 69)⟩,Z1841,(R (R Z2565 u52 52) u58 58)⟩,⟨⟨Z538,Z3743,Z538,Z538⟩,⟨(R u57 (R u27 Z1232 27) 57),(R Z4140 u48 48),(R u57 (R u27 Z1232 27) 57),(R u57 (R u27 Z1232 27) 57)⟩,(R u71 Z1988 71),Z2771⟩,⟨⟨(R u7 Z688 7),Z3881,(R u7 Z688 7),(R u7 Z688 7)⟩,Z1491,Z2260,(R (R Z3102 u122 122) u123 123)⟩⟩,⟨⟨⟨Z162,Z3412,Z162,Z162⟩,⟨(R u51 Z905 51),Z3981,(R u51 Z905 51),(R u51 Z905 51)⟩,Z1716,Z2415⟩,⟨⟨(R u65 Z405 65),Z3615,(R u65 Z405 65),(R u65 Z405 65)⟩,⟨(R u70 Z1091 70),Z4060,(R u70 Z1091 70),(R u70 Z1091 70)⟩,(R Z1876 u5 5),(R (R (R u51 Z2616 51) u52 52) u59 59)⟩,⟨⟨Z577,Z3786,Z577,Z577⟩,⟨(R (R Z1317 u89 89) u122 122),(R Z4163 u120 120),(R (R Z1317 u89 89) u122 122),(R (R Z1317 u89 89) u122 122)⟩,Z2039,Z2806⟩,⟨⟨(R u71 Z726 71),Z3905,(R u71 Z726 71),(R u71 Z726 71)⟩,(R Z1528 u96 96),Z2280,(R (R Z3206 u122 122) u125 125)⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3465,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨Z981,Z4001,Z981,Z981⟩,Z1748,Z2467⟩,⟨⟨Z450,Z3654,Z450,Z450⟩,⟨(R u7 Z1126 7),Z4104,(R u7 Z1126 7),(R u7 Z1126 7)⟩,(R u6 Z1914 6),Z2707⟩,⟨⟨Z612,Z3823,Z612,Z612⟩,Z1421,Z2117,(R u51 Z2824 51)⟩,⟨⟨(R Z790 u96 96),Z3925,(R Z790 u96 96),(R Z790 u96 96)⟩,(R u27 Z1546 27),Z2329,(R (R Z3258 u123 123) u125 125)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3327,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z852,Z3947,Z852,Z852⟩,(R (R u32 Z1611 32) u64 64),Z2368⟩,⟨⟨(R u71 Z303 71),Z3519,(R u71 Z303 71),(R u71 Z303 71)⟩,⟨(R Z1027 u5 5),Z4025,(R Z1027 u5 5),(R Z1027 u5 5)⟩,(R (R Z1824 u44 44) u52 52),(R u57 (R u51 Z2499 51) 57)⟩,⟨⟨(R u27 Z493 27),Z3715,(R u27 Z493 27),(R u27 Z493 27)⟩,⟨(R u32 Z1178 32),Z4127,(R u32 Z1178 32),(R u32 Z1178 32)⟩,Z1958,Z2757⟩,⟨⟨(R u70 Z661 70),Z3863,(R u70 Z661 70),(R u70 Z661 70)⟩,(R (R Z1477 u89 89) u125 125),(R (R Z2196 u41 41) u59 59),(R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64)⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3376,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z882,Z3969,Z882,Z882⟩,(R u105 (R u65 Z1684 65) 105),Z2398⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3575,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨(R u6 Z1063 6),Z4045,(R u6 Z1063 6),(R u6 Z1063 6)⟩,Z1847,Z2583⟩,⟨⟨(R (R Z553 u28 28) u44 44),Z3752,(R (R Z553 u28 28) u44 44),(R (R Z553 u28 28) u44 44)⟩,⟨Z1274,(R Z4145 u48 48),Z1274,Z1274⟩,(R u71 Z1997 71),Z2784⟩,⟨⟨(R u7 Z697 7),Z3885,(R u7 Z697 7),(R u7 Z697 7)⟩,(R u32 Z1496 32),Z2264,Z3178⟩⟩,⟨⟨⟨Z188,Z3425,Z188,Z188⟩,⟨(R u51 (R u27 Z913 27) 51),Z3987,(R u51 (R u27 Z913 27) 51),(R u51 (R u27 Z913 27) 51)⟩,Z1725,Z2422⟩,⟨⟨Z424,Z3623,Z424,Z424⟩,⟨(R u70 Z1099 70),Z4079,(R u70 Z1099 70),(R u70 Z1099 70)⟩,Z1884,Z2687⟩,⟨⟨Z583,Z3792,Z583,Z583⟩,⟨(R Z1321 u122 122),Z4167,(R Z1321 u122 122),(R Z1321 u122 122)⟩,(R Z2061 u120 120),Z2810⟩,⟨⟨(R u71 Z732 71),Z3911,(R u71 Z732 71),(R u71 Z732 71)⟩,(R Z1533 u96 96),(R (R Z2301 u41 41) u61 61),Z3211⟩⟩,⟨⟨⟨(R u70 Z274 70),Z3471,(R u70 Z274 70),(R u70 Z274 70)⟩,⟨Z990,(R Z4007 u120 120),Z990,Z990⟩,(R u51 Z1754 51),Z2473⟩,⟨⟨Z460,Z3663,Z460,Z460⟩,⟨(R u71 Z1139 71),(R Z4109 u120 120),(R u71 Z1139 71),(R u71 Z1139 71)⟩,(R u6 Z1921 6),(R Z2722 u61 61)⟩,⟨⟨Z622,Z3827,Z622,Z622⟩,Z1428,(R (R Z2142 u41 41) u58 58),(R (R Z2853 u115 115) u120 120)⟩,⟨⟨(R u1 Z798 1),(R Z3931 u120 120),(R u1 Z798 1),(R u1 Z798 1)⟩,(R u27 Z1552 27),Z2337,(R (R Z3263 u123 123) u125 125)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3335,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z860,Z3955,Z860,Z860⟩,(R u1 Z1644 1),Z2374⟩,⟨⟨(R u71 Z311 71),Z3531,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨Z1035,Z4030,Z1035,Z1035⟩,Z1829,(R u57 Z2506 57)⟩,⟨⟨(R Z521 u91 91),Z3721,(R Z521 u91 91),(R Z521 u91 91)⟩,⟨(R (R Z1214 u96 96) u120 120),Z4131,(R (R Z1214 u96 96) u120 120),(R (R Z1214 u96 96) u120 120)⟩,(R u7 Z1968 7),Z2761⟩,⟨⟨(R u70 Z670 70),Z3873,(R u70 Z670 70),(R u70 Z670 70)⟩,(R u32 Z1482 32),Z2250,(R (R (R (R (R Z3078 u28 28) u44 44) u52 52) u58 58) u64 64)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3384,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z892,Z3973,Z892,Z892⟩,Z1698,(R Z2406 u48 48)⟩,⟨⟨(R u1 Z376 1),Z3589,(R u1 Z376 1),(R u1 Z376 1)⟩,⟨(R u6 Z1071 6),Z4051,(R u6 Z1071 6),(R u6 Z1071 6)⟩,Z1851,(R (R Z2591 u113 113) u122 122)⟩,⟨⟨Z565,Z3763,Z565,Z565⟩,⟨(R (R Z1292 u28 28) u58 58),Z4150,(R (R Z1292 u28 28) u58 58),(R (R Z1292 u28 28) u58 58)⟩,(R u71 Z2004 71),Z2788⟩,⟨⟨(R u7 Z704 7),Z3897,(R u7 Z704 7),(R u7 Z704 7)⟩,Z1506,Z2268,(R (R Z3182 u61 61) u64 64)⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3434,(R u6 Z256 6),(R u6 Z256 6)⟩,⟨(R (R Z949 u91 91) u115 115),Z3993,(R (R Z949 u91 91) u115 115),(R (R Z949 u91 91) u115 115)⟩,Z1733,Z2430⟩,⟨⟨Z431,Z3641,Z431,Z431⟩,⟨Z1105,Z4083,Z1105,Z1105⟩,Z1892,(R (R Z2694 u115 115) u120 120)⟩,⟨⟨Z593,Z3806,Z593,Z593⟩,(R (R (R u27 Z1344 27) u28 28) u59 59),(R u121 (R u105 Z2098 105) 121),Z2814⟩,⟨⟨(R u32 Z745 32),Z3917,(R u32 Z745 32),(R u32 Z745 32)⟩,(R u32 Z1537 32),Z2306,(R (R (R Z3234 u59 59) u61 61) u64 64)⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3488,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨Z995,Z4011,Z995,Z995⟩,Z1773,Z2480⟩,⟨⟨Z469,Z3671,Z469,Z469⟩,⟨(R u71 Z1148 71),Z4113,(R u71 Z1148 71),(R u71 Z1148 71)⟩,Z1926,Z2729⟩,⟨⟨(R Z632 u69 69),Z3833,(R Z632 u69 69),(R Z632 u69 69)⟩,Z1436,(R u105 Z2148 105),Z2862⟩,⟨⟨(R u1 Z806 1),Z3935,(R u1 Z806 1),(R u1 Z806 1)⟩,(R (R Z1581 u91 91) u96 96),(R Z2351 u48 48),Z3302⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3317,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u65 Z824 65),Z3940,(R u65 Z824 65),(R u65 Z824 65)⟩,(R u32 Z1589 32),Z2358⟩,⟨⟨(R u7 Z287 7),Z3508,(R u7 Z287 7),(R u7 Z287 7)⟩,⟨Z1002,Z4016,Z1002,Z1002⟩,Z1799,Z2485⟩,⟨⟨Z478,Z3694,Z478,Z478⟩,⟨(R u71 Z1156 71),(R Z4119 u120 120),(R u71 Z1156 71),(R u71 Z1156 71)⟩,(R u70 Z1944 70),(R (R Z2748 u113 113) u125 125)⟩,⟨⟨(R u6 Z644 6),Z3841,(R u6 Z644 6),(R u6 Z644 6)⟩,(R Z1453 u61 61),(R Z2169 u122 122),(R Z2882 u52 52)⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3352,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z871,Z3960,Z871,Z871⟩,(R u1 Z1659 1),Z2380⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3564,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨Z1045,Z4037,Z1045,Z1045⟩,Z1838,Z2560⟩,⟨⟨Z528,Z3737,Z528,Z528⟩,⟨(R u57 Z1226 57),Z4137,(R u57 Z1226 57),(R u57 Z1226 57)⟩,(R u7 Z1977 7),Z2767⟩,⟨⟨(R u70 Z679 70),Z3878,(R u70 Z679 70),(R u70 Z679 70)⟩,Z1487,Z2257,(R (R Z3099 u122 122) u123 123)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3403,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u27 Z900 27),Z3978,(R u27 Z900 27),(R u27 Z900 27)⟩,Z1707,Z2412⟩,⟨⟨(R u65 Z396 65),Z3602,(R u65 Z396 65),(R u65 Z396 65)⟩,⟨Z1079,Z4056,Z1079,Z1079⟩,Z1869,(R u51 Z2610 51)⟩,⟨⟨Z574,Z3782,Z574,Z574⟩,⟨Z1307,Z4160,Z1307,Z1307⟩,Z2023,(R Z2802 u120 120)⟩,⟨⟨(R u71 Z720 71),Z3902,(R u71 Z720 71),(R u71 Z720 71)⟩,Z1517,Z2273,Z3200⟩⟩,⟨⟨⟨(R u6 Z261 6),Z3445,(R u6 Z261 6),(R u6 Z261 6)⟩,⟨(R (R Z975 u28 28) u52 52),Z3998,(R (R Z975 u28 28) u52 52),(R (R Z975 u28 28) u52 52)⟩,Z1744,Z2463⟩,⟨⟨Z442,Z3651,Z442,Z442⟩,⟨(R u7 Z1120 7),Z4089,(R u7 Z1120 7),(R u7 Z1120 7)⟩,Z1905,Z2701⟩,⟨⟨(R Z604 u5 5),Z3818,(R Z604 u5 5),(R Z604 u5 5)⟩,Z1415,(R u121 (R u105 Z2107 105) 121),Z2820⟩,⟨⟨Z778,Z3922,Z778,Z778⟩,(R u32 Z1543 32),(R u105 Z2315 105),Z3246⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3321,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z847,Z3944,Z847,Z847⟩,(R u32 (R Z1608 u28 28) 32),Z2365⟩,⟨⟨(R u7 (R Z298 u5 5) 7),Z3514,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨Z1019,Z4022,Z1019,Z1019⟩,(R (R Z1820 u44 44) u52 52),(R u57 Z2493 57)⟩,⟨⟨(R u27 Z486 27),Z3710,(R u27 Z486 27),(R u27 Z486 27)⟩,⟨(R u32 Z1172 32),Z4123,(R u32 Z1172 32),(R u32 Z1172 32)⟩,(R u70 Z1950 70),Z2754⟩,⟨⟨(R u6 Z651 6),Z3860,(R u6 Z651 6),(R u6 Z651 6)⟩,Z1462,(R (R (R Z2193 u41 41) u44 44) u59 59),(R u57 Z2927 57)⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3372,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z876,(R Z3964 u48 48),Z876,Z876⟩,(R u105 (R u65 Z1675 65) 105),Z2394⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3570,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨(R Z1054 u69 69),Z4041,(R Z1054 u69 69),(R Z1054 u69 69)⟩,Z1842,(R (R Z2567 u52 52) u58 58)⟩,⟨⟨(R (R Z550 u28 28) u44 44),Z3746,(R (R Z550 u28 28) u44 44),(R (R Z550 u28 28) u44 44)⟩,⟨(R u57 Z1234 57),(R Z4142 u48 48),(R u57 Z1234 57),(R u57 Z1234 57)⟩,(R u71 Z1991 71),Z2776⟩,⟨⟨(R u7 Z691 7),Z3882,(R u7 Z691 7),(R u7 Z691 7)⟩,(R u32 Z1492 32),Z2261,(R Z3103 u123 123)⟩⟩,⟨⟨⟨Z163,Z3413,Z163,Z163⟩,⟨(R u51 (R u27 Z907 27) 51),Z3982,(R u51 (R u27 Z907 27) 51),(R u51 (R u27 Z907 27) 51)⟩,Z1718,Z2416⟩,⟨⟨(R u105 (R u65 Z409 65) 105),Z3616,(R u105 (R u65 Z409 65) 105),(R u105 (R u65 Z409 65) 105)⟩,⟨(R u70 Z1093 70),Z4061,(R u70 Z1093 70),(R u70 Z1093 70)⟩,Z1880,(R (R (R u51 Z2618 51) u52 52) u59 59)⟩,⟨⟨Z578,Z3787,Z578,Z578⟩,⟨(R (R Z1318 u89 89) u122 122),(R Z4164 u120 120),(R (R Z1318 u89 89) u122 122),(R (R Z1318 u89 89) u122 122)⟩,Z2042,(R u51 Z2807 51)⟩,⟨⟨(R u71 Z727 71),Z3906,(R u71 Z727 71),(R u71 Z727 71)⟩,(R Z1529 u96 96),Z2285,(R (R Z3207 u122 122) u125 125)⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3467,(R u70 Z271 70),(R u70 Z271 70)⟩,⟨Z985,Z4002,Z985,Z985⟩,(R u51 Z1749 51),Z2468⟩,⟨⟨Z453,Z3656,Z453,Z453⟩,⟨(R u7 Z1127 7),(R Z4105 u48 48),(R u7 Z1127 7),(R u7 Z1127 7)⟩,(R u6 Z1915 6),Z2710⟩,⟨⟨Z613,Z3824,Z613,Z613⟩,(R (R Z1422 u91 91) u96 96),(R (R (R Z2138 u41 41) u44 44) u58 58),Z2830⟩,⟨⟨(R Z791 u96 96),Z3926,(R Z791 u96 96),(R Z791 u96 96)⟩,(R u27 Z1547 27),Z2334,(R (R Z3259 u123 123) u125 125)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3328,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z854,Z3948,Z854,Z854⟩,(R (R u32 (R Z1612 u28 28) 32) u64 64),Z2369⟩,⟨⟨(R u71 Z308 71),Z3521,(R u71 Z308 71),(R u71 Z308 71)⟩,⟨(R Z1028 u5 5),Z4027,(R Z1028 u5 5),(R Z1028 u5 5)⟩,(R (R Z1825 u44 44) u52 52),(R u57 (R u51 Z2502 51) 57)⟩,⟨⟨Z496,Z3716,Z496,Z496⟩,⟨(R u32 Z1181 32),(R Z4128 u120 120),(R u32 Z1181 32),(R u32 Z1181 32)⟩,(R u7 Z1962 7),Z2758⟩,⟨⟨(R u70 Z664 70),Z3864,(R u70 Z664 70),(R u70 Z664 70)⟩,(R (R Z1479 u89 89) u125 125),(R u105 Z2197 105),(R (R (R (R (R Z3074 u28 28) u52 52) u58 58) u59 59) u64 64)⟩⟩,⟨⟨⟨Z88,Z3378,Z88,Z88⟩,⟨Z884,Z3970,Z884,Z884⟩,Z1693,Z2399⟩,⟨⟨Z368,Z3577,Z368,Z368⟩,⟨(R u6 Z1065 6),Z4046,(R u6 Z1065 6),(R u6 Z1065 6)⟩,Z1848,Z2586⟩,⟨⟨Z557,Z3754,Z557,Z557⟩,⟨Z1275,(R Z4146 u48 48),Z1275,Z1275⟩,(R u71 Z2000 71),Z2785⟩,⟨⟨(R u7 Z700 7),Z3886,(R u7 Z700 7),(R u7 Z700 7)⟩,(R u32 Z1497 32),Z2265,(R (R (R Z3179 u58 58) u61 61) u64 64)⟩⟩,⟨⟨⟨Z189,Z3427,Z189,Z189⟩,⟨(R u51 (R u27 Z916 27) 51),Z3988,(R u51 (R u27 Z916 27) 51),(R u51 (R u27 Z916 27) 51)⟩,Z1727,Z2424⟩,⟨⟨Z425,Z3627,Z425,Z425⟩,⟨(R u70 Z1100 70),Z4080,(R u70 Z1100 70),(R u70 Z1100 70)⟩,Z1886,Z2688⟩,⟨⟨Z584,Z3801,Z584,Z584⟩,(R u27 Z1333 27),(R Z2063 u120 120),(R u51 Z2811 51)⟩,⟨⟨Z735,Z3912,Z735,Z735⟩,Z1534,(R (R Z2302 u41 41) u61 61),Z3231⟩⟩,⟨⟨⟨(R u70 Z275 70),Z3472,(R u70 Z275 70),(R u70 Z275 70)⟩,⟨Z991,(R Z4008 u120 120),Z991,Z991⟩,(R u51 Z1760 51),Z2474⟩,⟨⟨Z463,Z3665,Z463,Z463⟩,⟨(R u71 Z1142 71),Z4110,(R u71 Z1142 71),(R u71 Z1142 71)⟩,(R u6 Z1923 6),(R Z2724 u61 61)⟩,⟨⟨Z625,Z3828,Z625,Z625⟩,Z1430,(R (R Z2143 u44 44) u58 58),(R (R Z2854 u115 115) u120 120)⟩,⟨⟨(R u1 Z800 1),(R Z3932 u120 120),(R u1 Z800 1),(R u1 Z800 1)⟩,(R u27 Z1553 27),Z2339,Z3291⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3337,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z863,Z3956,Z863,Z863⟩,(R u1 Z1647 1),Z2376⟩,⟨⟨(R u71 Z312 71),Z3545,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨Z1037,Z4031,Z1037,Z1037⟩,Z1831,Z2541⟩,⟨⟨(R Z524 u91 91),Z3722,(R Z524 u91 91),(R Z524 u91 91)⟩,⟨(R (R Z1215 u96 96) u120 120),(R Z4132 u48 48),(R (R Z1215 u96 96) u120 120),(R (R Z1215 u96 96) u120 120)⟩,(R u7 Z1971 7),Z2762⟩,⟨⟨(R u70 Z673 70),Z3874,(R u70 Z673 70),(R u70 Z673 70)⟩,(R u32 Z1483 32),Z2252,Z3095⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3385,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z894,Z3974,Z894,Z894⟩,Z1699,(R Z2407 u48 48)⟩,⟨⟨(R u1 Z379 1),Z3591,(R u1 Z379 1),(R u1 Z379 1)⟩,⟨(R u6 Z1073 6),Z4052,(R u6 Z1073 6),(R u6 Z1073 6)⟩,Z1852,(R (R Z2592 u113 113) u122 122)⟩,⟨⟨Z567,Z3775,Z567,Z567⟩,⟨(R (R Z1293 u28 28) u58 58),Z4151,(R (R Z1293 u28 28) u58 58),(R (R Z1293 u28 28) u58 58)⟩,Z2005,Z2796⟩,⟨⟨(R u7 Z706 7),Z3898,(R u7 Z706 7),(R u7 Z706 7)⟩,Z1512,Z2269,(R (R Z3183 u58 58) u61 61)⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3437,(R u6 Z257 6),(R u6 Z257 6)⟩,⟨(R (R Z950 u91 91) u115 115),Z3994,(R (R Z950 u91 91) u115 115),(R (R Z950 u91 91) u115 115)⟩,Z1736,Z2432⟩,⟨⟨Z433,Z3642,Z433,Z433⟩,⟨Z1110,Z4085,Z1110,Z1110⟩,Z1895,(R (R Z2695 u115 115) u120 120)⟩,⟨⟨Z596,Z3810,Z596,Z596⟩,(R (R (R u27 Z1345 27) u28 28) u59 59),(R u121 (R u105 Z2100 105) 121),Z2815⟩,⟨⟨(R u32 Z751 32),Z3918,(R u32 Z751 32),(R u32 Z751 32)⟩,(R u32 Z1538 32),(R u105 Z2307 105),(R (R Z3235 u61 61) u64 64)⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3489,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨Z998,Z4012,Z998,Z998⟩,Z1777,Z2481⟩,⟨⟨Z471,Z3684,Z471,Z471⟩,⟨(R u71 Z1150 71),Z4114,(R u71 Z1150 71),(R u71 Z1150 71)⟩,(R u70 Z1935 70),Z2730⟩,⟨⟨Z633,Z3835,Z633,Z633⟩,Z1449,(R u105 Z2150 105),Z2863⟩,⟨⟨(R u1 Z808 1),Z3936,(R u1 Z808 1),(R u1 Z808 1)⟩,(R (R Z1582 u91 91) u96 96),(R Z2353 u48 48),(R (R Z3312 u96 96) u120 120)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2466245 ok2466245)
