import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1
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
private def s2441063 : Store4 := (node (node (node (node (node (node (lf 548883) (lf 3162395) (lf 548883) (lf 548883)) (lf 96218878664867) (lf 125908377215173) (lf 1062975421309026468)) (node (node (lf 954848893111279762) (lf 3211601) (lf 954848893111279762) (lf 954848893111279762)) (lf 7583703081) (lf 120410416439491) (lf 110016382146554406048989228)) (node (node (lf 1946378261) (lf 3187075) (lf 1946378261) (lf 1946378261)) (lf 3825639465) (lf 6107586579) (lf 132507192074417)) (node (node (lf 55528357437477) (lf 138550948364346) (lf 55528357437477) (lf 55528357437477)) (lf 1135011022429913244) (lf 16980336797) (lf 210015244632126))) (node (node (node (lf 147339658756124) (lf 3424553) (lf 147339658756124) (lf 147339658756124)) (lf 3020251173) (lf 113812943986883) (lf 128108474212521)) (node (node (lf 117658348617879) (lf 3359067) (lf 117658348617879) (lf 117658348617879)) (lf 417827) (lf 1679563) (lf 139104396091565)) (node (node (lf 2214846491) (lf 92369177608216) (lf 2214846491) (lf 2214846491)) (lf 136351858458776) (lf 47834326425623) (lf 9445818463007429755056)) (node (node (lf 810742502202319010) (lf 128657088397396) (lf 810742502202319010) (lf 810742502202319010)) (lf 8523341871) (lf 12913148743045081579550) (lf 1153061708849987774))) (node (node (node (lf 1812127763) (lf 3359031) (lf 1812127763) (lf 1812127763)) (lf 15906250925) (lf 128106595147973) (lf 131407546245347)) (node (node (lf 101715094446217) (lf 3424615) (lf 101715094446217) (lf 101715094446217)) (lf 101716973740197) (lf 7449731143) (lf 8523735147)) (node (node (lf 14966579351) (lf 109962437656616) (lf 14966579351) (lf 14966579351)) (lf 102816351084699) (lf 1108007568621101206) (lf 25233924152)) (node (node (lf 1384489) (lf 131956025983066) (lf 1384489) (lf 1384489)) (lf 1597507) (lf 7181475939) (lf 3293443))) (node (node (node (lf 46731190542357) (lf 3547567) (lf 46731190542357) (lf 46731190542357)) (lf 11879702695) (lf 7969930299079227113608) (lf 62129722712165)) (node (node (lf 87421711769747) (lf 3457393) (lf 87421711769747) (lf 87421711769747)) (lf 1396149973103820838) (lf 1513254010252525640) (lf 1144046262788374702)) (node (node (lf 87650737709102135901454371) (lf 1474612) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (lf 4094074925) (lf 1117012018828214424) (lf 1121531562716496056)) (node (node (lf 101716705222793) (lf 136355146301546) (lf 101716705222793) (lf 101716705222793)) (lf 46734412128323) (lf 1603340847750594628) (lf 3293453)))) (node (node (node (node (lf 1597603) (lf 3178785) (lf 1597603) (lf 1597603)) (lf 129204227498147) (lf 1026937276964839618) (lf 6644359207)) (node (node (lf 1677910035) (lf 3342675) (lf 1677910035) (lf 1677910035)) (lf 132503030849705) (lf 981897982156300482) (lf 139104396091627)) (node (node (lf 4093878293) (lf 3416479) (lf 4093878293) (lf 4093878293)) (lf 66524279119913) (lf 186922681647172) (lf 132507057856721)) (node (node (lf 10773348923201055662114) (lf 119860189937736) (lf 10773348923201055662114) (lf 10773348923201055662114)) (lf 516155) (lf 119860996178076) (lf 141304358953199))) (node (node (node (lf 13691617436) (lf 3195179) (lf 13691617436) (lf 13691617436)) (lf 4094042157) (lf 113263121064130) (lf 136904835670185)) (node (node (lf 18143619751945) (lf 3162463) (lf 18143619751945) (lf 18143619751945)) (lf 12148170899) (lf 15906513101) (lf 9298240007368016167084)) (node (node (lf 6375596059) (lf 116558433779736) (lf 6375596059) (lf 6375596059)) (lf 11584834534455804051482) (lf 1540278906820018198) (lf 203416228479026)) (node (node (lf 1368103) (lf 139652204838996) (lf 1368103) (lf 1368103)) (lf 105015844126878) (lf 122610245099679) (lf 141304359002353))) (node (node (node (lf 10134659219) (lf 3506487) (lf 10134659219) (lf 10134659219)) (lf 8707709976289488486564) (lf 128107668906183) (lf 130307900334251)) (node (node (lf 6789122479188201341064) (lf 3359083) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 103916265447589) (lf 14966989007) (lf 69826438324271)) (node (node (lf 2214830105) (lf 1376296) (lf 2214830105) (lf 2214830105)) (lf 846779546229620890) (lf 136903762043093) (lf 141303956299993)) (node (node (lf 10920724715757726105608) (lf 1867876) (lf 10920724715757726105608) (lf 10920724715757726105608)) (lf 5570617411) (lf 811075) (lf 3449251))) (node (node (node (lf 10182981046451145187346) (lf 3211591) (lf 10182981046451145187346) (lf 10182981046451145187346)) (lf 12819226795) (lf 8560262142083443753096) (lf 68726792478821)) (node (node (lf 120407060603027) (lf 3424627) (lf 120407060603027) (lf 120407060603027)) (lf 1396149972701069334) (lf 132505178579145) (lf 1974385)) (node (node (lf 15235063971) (lf 136351522422836) (lf 15235063971) (lf 15235063971)) (lf 8389107741) (lf 1558297154224275482) (lf 25502392428)) (node (node (lf 6789194545579406164104) (lf 138554572243056) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 55530505183301) (lf 130307766132963) (lf 3244303)))) (node (node (node (node (lf 145140366901257) (lf 3457315) (lf 145140366901257) (lf 145140366901257)) (lf 129205167055019) (lf 4899528771) (lf 196819158614054)) (node (node (lf 5838659603) (lf 3473749) (lf 5838659603) (lf 5838659603)) (lf 131953275027624) (lf 5436448843) (lf 130307900350669)) (node (node (lf 1286299) (lf 3539325) (lf 1286299) (lf 1286299)) (lf 8120639513) (lf 186922681532436) (lf 141303419314353)) (node (node (lf 125905424130211) (lf 131954818023496) (lf 125905424130211) (lf 125905424130211)) (lf 516127) (lf 1826911) (lf 141304358887615))) (node (node (node (lf 1695903) (lf 3457325) (lf 1695903) (lf 1695903)) (lf 7315365933) (lf 1646665) (lf 1117020815994978472)) (node (node (lf 10330428900450345582600) (lf 3375461) (lf 10330428900450345582600) (lf 10330428900450345582600)) (lf 1482805) (lf 1695823) (lf 1957999)) (node (node (lf 10805829787) (lf 125354526933016) (lf 10805829787) (lf 10805829787)) (lf 105016045559979) (lf 122610110881943) (lf 16510632114)) (node (node (lf 335911) (lf 128657222615126) (lf 335911) (lf 335911)) (lf 1144019321196232862) (lf 140202699579551) (lf 141304291885296))) (node (node (node (lf 12013723795) (lf 3440955) (lf 12013723795) (lf 12013723795)) (lf 4228259887) (lf 128107132035269) (lf 131407411765419)) (node (node (lf 7969822190145161576584) (lf 3178861) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 846777897163571364) (lf 16040714443) (lf 140203907735787)) (node (node (lf 10805805208) (lf 136350717116456) (lf 10805805208) (lf 10805805208)) (lf 4094124077) (lf 136903762043033) (lf 136905775325369)) (node (node (lf 101716168335497) (lf 2064508) (lf 101716168335497) (lf 101716168335497)) (lf 15235326147) (lf 15772459235) (lf 3383707))) (node (node (node (lf 99516339626131) (lf 3424585) (lf 99516339626131) (lf 99516339626131)) (lf 16040583343) (lf 58829979639883) (lf 68726792478765)) (node (node (lf 120409073901723) (lf 3252619) (lf 120409073901723) (lf 120409073901723)) (lf 3825639449) (lf 5839167571) (lf 13577312605488510795824)) (node (node (lf 12013887651) (lf 116560715481146) (lf 12013887651) (lf 12013887651)) (lf 103916399665309) (lf 14967070875) (lf 208915598770236)) (node (node (lf 8560118009301034123400) (lf 139654889193596) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 11953940561512800755778) (lf 125909316706469) (lf 3178773)))) (node (node (node (node (lf 13423018121) (lf 3309861) (lf 13423018121) (lf 13423018121)) (lf 1053944579064430763) (lf 5302181955) (lf 132506789388489)) (node (node (lf 118208171548823) (lf 3424599) (lf 118208171548823) (lf 118208171548823)) (lf 3959857203) (lf 7315529805) (lf 139104396091621)) (node (node (lf 12684861589) (lf 3441023) (lf 12684861589) (lf 12684861589)) (lf 136901614280857) (lf 14295802005) (lf 9445818464107210014896)) (node (node (lf 99517413531813) (lf 117661971955796) (lf 99517413531813) (lf 99517413531813)) (lf 4228341807) (lf 69825364451407) (lf 140204310257855))) (node (node (node (lf 1543675923) (lf 3424565) (lf 1543675923) (lf 1543675923)) (lf 12684992683) (lf 1477220814650114056) (lf 59930565173323)) (node (node (lf 101715094462601) (lf 3506533) (lf 101715094462601) (lf 101715094462601)) (lf 11363464596172608782356) (lf 5302214727) (lf 7584211023)) (node (node (lf 10671579287) (lf 138548666662936) (lf 10671579287) (lf 10671579287)) (lf 103916399583387) (lf 135804653068439) (lf 139654621749462)) (node (node (lf 96218610196643) (lf 139652339056726) (lf 96218610196643) (lf 96218610196643)) (lf 1441185969646010400) (lf 1144036915530023070) (lf 3187075))) (node (node (node (lf 29138736029715) (lf 3375425) (lf 29138736029715) (lf 29138736029715)) (lf 4228243495) (lf 128106595131529) (lf 1071986469458493610)) (node (node (lf 50031738740763) (lf 3309935) (lf 50031738740763) (lf 50031738740763)) (lf 846777897163456660) (lf 8781650092566125297862) (lf 140203907735727)) (node (node (lf 3422855203) (lf 109963242962996) (lf 3422855203) (lf 3422855203)) (lf 33539064504349) (lf 136903761928345) (lf 136904835801273)) (node (node (lf 128104984289445) (lf 136354743648356) (lf 128104984289445) (lf 128104984289445)) (lf 1017924579749298371) (lf 15772442787) (lf 3178765))) (node (node (node (lf 117108525703317) (lf 3195211) (lf 117108525703317) (lf 117108525703317)) (lf 7583703087) (lf 113813212455107) (lf 68727060930637)) (node (node (lf 981886983952629915) (lf 3449251) (lf 981886983952629915) (lf 981886983952629915)) (lf 991289) (lf 6107619411) (lf 132507192107241)) (node (node (lf 29139809902627) (lf 125356808634426) (lf 29139809902627) (lf 29139809902627)) (lf 139100905971885) (lf 14698586317) (lf 140754468831420)) (node (lf 58827831861283) (lf 125907840311491) (lf 130307497435301) (lf 3408153))))) (node (node (node (node (node (lf 141841429446674) (lf 3195163) (lf 141841429446674) (lf 141841429446674)) (lf 102816082665643) (lf 125908377247941) (lf 1062977070777794724)) (node (node (lf 954862087519248530) (lf 3244369) (lf 954862087519248530) (lf 954862087519248530)) (lf 11216124826914795126824) (lf 129206509461699) (lf 110016824881924623630434348)) (node (node (lf 4093878299) (lf 3219847) (lf 4093878299) (lf 4093878299)) (lf 3825639449) (lf 102157552558725185994768402) (lf 141303419363537)) (node (node (lf 55528894308389) (lf 139650460008506) (lf 55528894308389) (lf 55528894308389)) (lf 1135011022429847708) (lf 16980287693) (lf 210015244501054))) (node (node (node (lf 1417373) (lf 3457321) (lf 1417373) (lf 1417373)) (lf 4094009387) (lf 118210990497987) (lf 136905372803273)) (node (node (lf 117658348609682) (lf 3391835) (lf 117658348609682) (lf 117658348609682)) (lf 417811) (lf 15906480331) (lf 139104127590605)) (node (node (lf 4228128799) (lf 98966247473176) (lf 4228128799) (lf 4228128799)) (lf 136351858360472) (lf 52232641372183) (lf 811091)) (node (node (lf 1026915284316102818) (lf 131955623329876) (lf 1026915284316102818) (lf 1026915284316102818)) (lf 8523341855) (lf 12913288357382577569822) (lf 1153061708313116862))) (node (node (node (lf 5570224147) (lf 3408183) (lf 5570224147) (lf 5570224147)) (lf 12684992677) (lf 110514274869385) (lf 131407546245323)) (node (node (lf 119307280490633) (lf 3457383) (lf 119307280490633) (lf 119307280490633)) (lf 101716973740181) (lf 7449862223) (lf 7449960527)) (node (node (lf 14966841503) (lf 116559507521576) (lf 14966841503) (lf 14966841503)) (lf 855787295844221098) (lf 1108004270018969750) (lf 25233924152)) (node (node (lf 26940786663461) (lf 136354072559706) (lf 26940786663461) (lf 26940786663461)) (lf 4765294659) (lf 6778806339) (lf 3326211))) (node (node (node (lf 46732801155093) (lf 3195205) (lf 46732801155093) (lf 46732801155093)) (lf 12819243183) (lf 8560226109437932765320) (lf 68727060930667)) (node (node (lf 102815008792731) (lf 3482023) (lf 102815008792731) (lf 102815008792731)) (lf 1396149973103820822) (lf 1513271052884099148) (lf 1080995317913600174)) (node (node (lf 11208532131) (lf 125356405981236) (lf 11208532131) (lf 11208532131)) (lf 4094074909) (lf 1794139) (lf 9445854497302006923448)) (node (node (lf 128105521225897) (lf 138554169589866) (lf 128105521225897) (lf 128105521225897)) (lf 55530505150531) (lf 1603340847750594596) (lf 3326221)))) (node (node (node (node (lf 13020446866) (lf 3244321) (lf 13020446866) (lf 13020446866)) (lf 129205167038635) (lf 1026937276964864197) (lf 7449665575)) (node (node (lf 2080579607) (lf 3375445) (lf 2080579607) (lf 2080579607)) (lf 132503030833321) (lf 1053955576194228418) (lf 132507057873101)) (node (node (lf 10805813403) (lf 3441021) (lf 10805813403) (lf 10805813403)) (lf 66524279119897) (lf 186922681647124) (lf 141303419347153)) (node (node (lf 10773348927599370608674) (lf 1638472) (lf 10773348927599370608674) (lf 10773348927599370608674)) (lf 4228341791) (lf 138553096568988) (lf 141304358953183))) (node (node (node (lf 647199) (lf 3244331) (lf 647199) (lf 647199)) (lf 7315267629) (lf 117661167575234) (lf 1117024664621449416)) (node (node (lf 10330428900450345598996) (lf 3318163) (lf 10330428900450345598996) (lf 10330428900450345598996)) (lf 12550824099) (lf 1679557) (lf 8855504637150434525356)) (node (node (lf 4228112407) (lf 117657945423896) (lf 4228112407) (lf 4228112407)) (lf 11584825526706189451290) (lf 1540282755446259734) (lf 2023651)) (node (node (lf 2751782947) (lf 119861129461846) (lf 2751782947) (lf 2751782947)) (lf 139650796044462) (lf 140202699612367) (lf 141304358969585))) (node (node (node (lf 10403094675) (lf 3522871) (lf 10403094675) (lf 10403094675)) (lf 1433647) (lf 119310502125705) (lf 130307900137643)) (node (node (lf 7969714099905612644488) (lf 3391851) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 103916265447573) (lf 16040730831) (lf 8523735119)) (node (node (lf 1297054836638056472) (lf 125355600674856) (lf 1297054836638056472) (lf 1297054836638056472)) (lf 855786745484361882) (lf 119311441764505) (lf 141303956299961)) (node (node (lf 10920724719606218145800) (lf 1917034) (lf 10920724719606218145800) (lf 10920724719606218145800)) (lf 6644392003) (lf 811043) (lf 3482023))) (node (node (node (lf 86321931657363) (lf 3227975) (lf 86321931657363) (lf 86321931657363)) (lf 16040452267) (lf 1663051) (lf 59930565189709)) (node (node (lf 120409073885339) (lf 3473779) (lf 120409073885339) (lf 120409073885339)) (lf 1515577) (lf 114912791199944) (lf 62129856946225)) (node (node (lf 11476983971) (lf 138550545711156) (lf 11476983971) (lf 11476983971)) (lf 68723570810909) (lf 1558297154224209946) (lf 208915598770236)) (node (node (lf 8560118009301034123428) (lf 139654083887216) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 55531042054213) (lf 128108474425541) (lf 3260687)))) (node (node (node (node (lf 145140367032329) (lf 3522851) (lf 145140367032329) (lf 145140367032329)) (lf 129205167022243) (lf 47834058006599) (lf 196819963920422)) (node (node (lf 5838725143) (lf 3490133) (lf 5838725143) (lf 5838725143)) (lf 131953275011240) (lf 5167996997) (lf 130307900350637)) (node (node (lf 10805813397) (lf 3359103) (lf 10805813397) (lf 10805813397)) (lf 66524279021593) (lf 14564368581) (lf 132506789224625)) (node (node (lf 99517413499043) (lf 136352864600136) (lf 99517413499043) (lf 99517413499043)) (lf 1040447) (lf 52232909938767) (lf 141304358756543))) (node (node (node (lf 1695919) (lf 3309873) (lf 1695919) (lf 1695919)) (lf 90673421238059478307651620) (lf 44535120453701) (lf 1117024664621220008)) (node (node (lf 84122774184073) (lf 3391845) (lf 84122774184073) (lf 84122774184073)) (lf 33538661834773) (lf 5436465223) (lf 7584211051)) (node (node (lf 10805829783) (lf 128653061865496) (lf 10805829783) (lf 10805829783)) (lf 105016045559963) (lf 135804250415303) (lf 17114800375)) (node (node (lf 3154436131) (lf 131955757547606) (lf 3154436131) (lf 3154436131)) (lf 4228358193) (lf 1144036915530088654) (lf 141304291852528))) (node (node (node (lf 12013756563) (lf 3522875) (lf 12013756563) (lf 12013756563)) (lf 7449485359) (lf 114912455598217) (lf 129207851638955)) (node (node (lf 7969822190145161560200) (lf 3309933) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 846777897163571348) (lf 14966972615) (lf 132507192090831)) (node (node (lf 1335331) (lf 138549740404776) (lf 1335331) (lf 1335331)) (lf 4094124061) (lf 136903762026697) (lf 141303956185305)) (node (node (lf 128104447402121) (lf 2080894) (lf 128104447402121) (lf 128104447402121)) (lf 13624729795) (lf 15369789635) (lf 3178761))) (node (node (node (lf 117108525670547) (lf 3457353) (lf 117108525670547) (lf 117108525670547)) (lf 8781505959783715651750) (lf 58829979607107) (lf 68727060930661)) (node (node (lf 120409073868947) (lf 3375481) (lf 120409073868947) (lf 120409073868947)) (lf 8120639541) (lf 6107603027) (lf 13577312605488510795824)) (node (node (lf 15235113123) (lf 117660227125306) (lf 15235113123) (lf 15235113123)) (lf 139100906021045) (lf 14698504347) (lf 17249050861)) (node (lf 8560118009301034107016) (lf 117111478853827) (lf 130307766132933) (lf 3227925)))) (node (node (node (node (lf 13423149193) (lf 3326245) (lf 13423149193) (lf 13423149193)) (lf 1053944579064422562) (lf 5839052867) (lf 132506789388457)) (node (node (lf 118208171532435) (lf 3473751) (lf 118208171532435) (lf 118208171532435)) (lf 3557187619) (lf 7315497029) (lf 132507057823949)) (node (node (lf 1286293) (lf 3473791) (lf 1286293) (lf 1286293)) (lf 136901614182553) (lf 118761551593620) (lf 8892402629997261095088)) (node (node (lf 125905692598437) (lf 119860995244116) (lf 125905692598437) (lf 125905692598437)) (lf 4228341791) (lf 69825364451359) (lf 140203773386943))) (node (node (node (lf 1812111379) (lf 3473717) (lf 1812111379) (lf 1812111379)) (lf 15906218155) (lf 1477224663142154248) (lf 13355938164705535475786)) (node (node (lf 119307280507017) (lf 3539301) (lf 119307280507017) (lf 119307280507017)) (lf 11363446580124630417428) (lf 6375989323) (lf 7584210991)) (node (node (lf 12819095707) (lf 139648178307096) (lf 12819095707) (lf 12819095707)) (lf 105015911276715) (lf 135804116066455) (lf 2039929)) (node (node (lf 11275657378) (lf 1785946) (lf 11275657378) (lf 11275657378)) (lf 1441185969645944864) (lf 1144036915261587614) (lf 3195139))) (node (node (node (lf 46730922074131) (lf 3408193) (lf 46730922074131) (lf 46730922074131)) (lf 7449468967) (lf 119311039013001) (lf 1062978719843958954)) (node (node (lf 50031738707987) (lf 3375473) (lf 50031738707987) (lf 50031738707987)) (lf 4228325415) (lf 1712209) (lf 140203773485263)) (node (node (lf 6644080675) (lf 116560312827956) (lf 6644080675) (lf 6644080675)) (lf 68723570860085) (lf 1117012018962530504) (lf 1153058410315186392)) (node (node (lf 101716168319113) (lf 138553766936676) (lf 101716168319113) (lf 101716168319113)) (lf 1613893) (lf 1053967672365564066) (lf 3195149))) (node (node (node (lf 117110136316053) (lf 3244363) (lf 117110136316053) (lf 117110136316053)) (lf 3288703017) (lf 129206509478091) (lf 68727060930605)) (node (node (lf 981886983818403986) (lf 3473785) (lf 981886983818403986) (lf 981886983818403986)) (lf 3825541145) (lf 5839151171) (lf 141303419363565)) (node (node (lf 55528088969251) (lf 128655343566906) (lf 55528088969251) (lf 55528088969251)) (lf 139100905971869) (lf 16980336853) (lf 2089087)) (node (lf 10994520702001000833058) (lf 125908377182403) (lf 1062977070778040516) (lf 3424537))))) (node (node (node (node (node (lf 1335443) (lf 3244315) (lf 1335443) (lf 1335443)) (lf 129204361732267) (lf 954875284611965122) (lf 7449894983)) (node (node (lf 954862087519273109) (lf 3342673) (lf 954862087519273109) (lf 954862087519273109)) (lf 97318524526761) (lf 129207314800843) (lf 110016824868412175078228012)) (node (node (lf 2214830101) (lf 3375485) (lf 2214830101) (lf 2214830101)) (lf 8120639541) (lf 1744981) (lf 141303419363505)) (node (node (lf 55528894341157) (lf 116561655005256) (lf 55528894341157) (lf 55528894341157)) (lf 1135011022027194524) (lf 16980287645) (lf 1720444884026638398))) (node (node (node (lf 1679517) (lf 3522857) (lf 1679517) (lf 1679517)) (lf 7315234859) (lf 118211393167559) (lf 136905372803241)) (node (node (lf 1253401) (lf 3440987) (lf 1253401) (lf 1253401)) (lf 12550840499) (lf 14027432133) (lf 139104127590573)) (node (node (lf 6375612447) (lf 102264782405656) (lf 6375612447) (lf 6375612447)) (lf 1531963) (lf 1540282755446358086) (lf 811059)) (node (node (lf 1026919682362613922) (lf 136353669906516) (lf 1026919682362613922) (lf 1026919682362613922)) (lf 140200551866543) (lf 122610245099727) (lf 1148553160883421374))) (node (node (node (lf 3422773267) (lf 3424567) (lf 3422773267) (lf 3422773267)) (lf 15906218149) (lf 119311039013063) (lf 131407546245291)) (node (node (lf 119309428007061) (lf 3506535) (lf 119309428007061) (lf 119309428007061)) (lf 103915996995749) (lf 14027448523) (lf 7449960495)) (node (node (lf 8191210140627843104918) (lf 117659019165736) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 855787295844221082) (lf 1108007568553853078) (lf 25233924152)) (node (node (lf 26940786647049) (lf 138553095848026) (lf 26940786647049) (lf 26940786647049)) (lf 5033730115) (lf 6778806307) (lf 3350935))) (node (node (node (lf 46732801187861) (lf 3293509) (lf 46732801187861) (lf 46732801187861)) (lf 16040468655) (lf 8560262138234951729288) (lf 62129722712141)) (node (node (lf 120407194837147) (lf 3359091) (lf 120407194837147) (lf 120407194837147)) (lf 1396146674166186006) (lf 132505178595533) (lf 1144046262788145326)) (node (node (lf 11476967587) (lf 128654940913716) (lf 11476967587) (lf 11476967587)) (lf 8389107765) (lf 52232909905947) (lf 1153058409375531192)) (node (node (lf 128104984289417) (lf 139653681234026) (lf 128104984289417) (lf 128104984289417)) (lf 55531042021443) (lf 1603336999258325028) (lf 3162383)))) (node (node (node (node (lf 1122313) (lf 3277089) (lf 1122313) (lf 1122313)) (lf 102816082649251) (lf 1630279) (lf 196819964149830)) (node (node (lf 47830836387863) (lf 3391829) (lf 47830836387863) (lf 47830836387863)) (lf 97318457409704) (lf 1053962173398221003) (lf 132507057873069)) (node (node (lf 10537361557) (lf 3473789) (lf 10537361557) (lf 10537361557)) (lf 3825541145) (lf 1531270608053633044) (lf 132507057660081)) (node (node (lf 95119098552483) (lf 125357748158536) (lf 95119098552483) (lf 95119098552483)) (lf 8523341883) (lf 138553096503452) (lf 141304358953151))) (node (node (node (lf 148439304618014) (lf 3260715) (lf 148439304618014) (lf 148439304618014)) (lf 4094009381) (lf 117661570236615) (lf 1117024664621449384)) (node (node (lf 10330428896601853558792) (lf 3342687) (lf 10330428896601853558792) (lf 10330428896601853558792)) (lf 12550824083) (lf 15906480325) (lf 9298240007368015970476)) (node (node (lf 6375596055) (lf 119856968712216) (lf 6375596055) (lf 6375596055)) (lf 11584834533905444192282) (lf 12617996332616565440534) (lf 2023603)) (node (node (lf 2751782947) (lf 1753174) (lf 2751782947) (lf 2751782947)) (lf 139650796044446) (lf 140202699612319) (lf 141304224751857))) (node (node (node (lf 12013707411) (lf 3359035) (lf 12013707411) (lf 12013707411)) (lf 3288719403) (lf 128106595147913) (lf 131407411962059)) (node (node (lf 7969822190145161576596) (lf 3441003) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 101716973625493) (lf 13893198023) (lf 8523735087)) (node (node (lf 10805821596) (lf 128654135607336) (lf 10805821596) (lf 10805821596)) (lf 1548349) (lf 136903762043081) (lf 136905775456473)) (node (node (lf 10920724719606218129416) (lf 1966192) (lf 10920724719606218129416) (lf 10920724719606218129416)) (lf 13356277955) (lf 7181459523) (lf 3514795))) (node (node (node (lf 99516071190675) (lf 3375433) (lf 99516071190675) (lf 99516071190675)) (lf 12819226791) (lf 50033081294923) (lf 59930565189677)) (node (node (lf 102815008776339) (lf 3506547) (lf 102815008776339) (lf 102815008776339)) (lf 466997) (lf 131955422773452) (lf 1657386792662171728)) (node (node (lf 12013854883) (lf 139650057355316) (lf 12013854883) (lf 12013854883)) (lf 95509714816837451367415836) (lf 1558295504352788506) (lf 25502392380)) (node (node (lf 8560081976655523119240) (lf 138555109113976) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 55531042086981) (lf 128108474425509) (lf 3293455)))) (node (node (node (node (lf 110512261243017) (lf 3178789) (lf 110512261243017) (lf 110512261243017)) (lf 837765199746654370) (lf 5302198343) (lf 1612349146315407398)) (node (node (lf 87421443301523) (lf 3359063) (lf 87421443301523) (lf 87421443301523)) (lf 1466419) (lf 7315497035) (lf 139104127639757)) (node (node (lf 12684894365) (lf 3383707) (lf 12684894365) (lf 12684894365)) (lf 101716973658265) (lf 14564368533) (lf 141303419117745)) (node (node (lf 125905692565667) (lf 138551887888456) (lf 125905692565667) (lf 125905692565667)) (lf 8523341871) (lf 69825364451415) (lf 140204310388959))) (node (node (node (lf 13825851550) (lf 3375413) (lf 13825851550) (lf 13825851550)) (lf 11879686315) (lf 40136939708425) (lf 1925227)) (node (node (lf 101715094462613) (lf 3424613) (lf 101715094462613) (lf 101715094462613)) (lf 29140480991253) (lf 6376005711) (lf 69826572574827)) (node (node (lf 12819112095) (lf 131951596797976) (lf 12819112095) (lf 12819112095)) (lf 103916399648939) (lf 119311441649815) (lf 16712130775)) (node (node (lf 319523) (lf 136353804124246) (lf 319523) (lf 319523)) (lf 4228259873) (lf 1004422578034032798) (lf 141304157634800))) (node (node (node (lf 801725406134829203) (lf 3277117) (lf 801725406134829203) (lf 801725406134829203)) (lf 3154468903) (lf 128107668906181) (lf 1071986469458690250)) (node (node (lf 1269787) (lf 3342701) (lf 1269787) (lf 1269787)) (lf 828761849185206420) (lf 16040714439) (lf 132507192090799)) (node (node (lf 2617548835) (lf 139649252048936) (lf 2617548835) (lf 2617548835)) (lf 8389107771) (lf 119311307448473) (lf 141303956185273)) (node (node (lf 101716705222821) (lf 128658162139236) (lf 101716705222821) (lf 101716705222821)) (lf 15235342531) (lf 15369789603) (lf 3211529))) (node (node (node (lf 117110136283283) (lf 3490121) (lf 117110136283283) (lf 117110136283283)) (lf 1450033) (lf 12175256455500821782594) (lf 62129722662989)) (node (node (lf 837756402579759250) (lf 3408249) (lf 837756402579759250) (lf 837756402579759250)) (lf 466985) (lf 5704933443) (lf 1657386792661942320)) (node (node (lf 8338730055520019054755) (lf 119859250413626) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 139100906021037) (lf 122610245001371) (lf 17249050813)) (node (lf 1400875) (lf 125907571876035) (lf 130307766132901) (lf 3277077)))) (node (node (node (node (lf 368669) (lf 3375401) (lf 368669) (lf 368669)) (lf 1417261) (lf 5839118407) (lf 136904835899593)) (node (node (lf 86871620378770) (lf 3490135) (lf 86871620378770) (lf 86871620378770)) (lf 3557187603) (lf 14027432139) (lf 132507057823917)) (node (node (lf 1548445) (lf 3506559) (lf 1548445) (lf 1548445)) (lf 101716906541208) (lf 1761367) (lf 9445818464107209818288)) (node (node (lf 125906229469349) (lf 1736788) (lf 125906229469349) (lf 125906229469349)) (lf 8523341883) (lf 69825364418639) (lf 1153061708850118878))) (node (node (node (lf 3422724115) (lf 3506485) (lf 3422724115) (lf 3422724115)) (lf 11879686309) (lf 1477224663142137864) (lf 13355938164705535475754)) (node (node (lf 119309428007063) (lf 3359079) (lf 119309428007063) (lf 119309428007063)) (lf 11363464596172608667668) (lf 7449731147) (lf 69826572574799)) (node (node (lf 14966579355) (lf 98967321215016) (lf 14966579355) (lf 14966579355)) (lf 105015911276699) (lf 1108007568621101254) (lf 3080313)) (node (node (lf 11678318759) (lf 125358956118106) (lf 11678318759) (lf 11678318759)) (lf 1441185969377509408) (lf 1859683) (lf 3219847))) (node (node (node (lf 46732801122323) (lf 3440961) (lf 46732801122323) (lf 46732801122323)) (lf 7449600047) (lf 128107668906121) (lf 1071985919098699946)) (node (node (lf 10404224882845128286226) (lf 3408241) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 3422871575) (lf 62127843434569) (lf 140203773485231)) (node (node (lf 2886000675) (lf 117659824472116) (lf 2886000675) (lf 2886000675)) (lf 68723570860077) (lf 977398781112287384) (lf 1153058410315186360)) (node (node (lf 128105521160357) (lf 139653278580836) (lf 128105521160357) (lf 128105521160357)) (lf 46734143692867) (lf 1876069) (lf 3244301))) (node (node (node (lf 117110136348821) (lf 3342667) (lf 117110136348821) (lf 117110136348821)) (lf 62125695672361) (lf 129206375243971) (lf 68726792429645)) (node (node (lf 1286173) (lf 3506553) (lf 1286173) (lf 1286173)) (lf 8120639529) (lf 5839151123) (lf 132507192107185)) (node (node (lf 55528894275619) (lf 131953878499386) (lf 55528894275619) (lf 55528894275619)) (lf 851282596235411612) (lf 14698586269) (lf 69826438225983)) (node (lf 10994736874783114616866) (lf 117111747322053) (lf 1062977070778040484) (lf 3490073))))) (node (node (node (node (node (lf 1597587) (lf 3277083) (lf 1597587) (lf 1597587)) (lf 102815948431523) (lf 1026932878649893058) (lf 7449894951)) (node (node (lf 1237015) (lf 3227987) (lf 1237015) (lf 1237015)) (lf 132503030849709) (lf 129207314768067) (lf 132507057873125)) (node (node (lf 4093911069) (lf 3391869) (lf 4093911069) (lf 4093911069)) (lf 31339638497305) (lf 46734814781461) (lf 141303419347177)) (node (node (lf 10773132750418941878306) (lf 117661166649416) (lf 10773132750418941878306) (lf 10773132750418941878306)) (lf 1564735) (lf 138553096569036) (lf 1720444884026638398))) (node (node (node (lf 1679533) (lf 3162411) (lf 1679533) (lf 1679533)) (lf 3288703013) (lf 118211393151171) (lf 132506789159081)) (node (node (lf 18143619768341) (lf 3490139) (lf 18143619768341) (lf 18143619768341)) (lf 12148170915) (lf 1712333) (lf 9298240007368016167116)) (node (node (lf 2080595991) (lf 109961363914776) (lf 2080595991) (lf 2080595991)) (lf 11584834534455804051498) (lf 1540282755446358038) (lf 679987)) (node (node (lf 1026919682631049378) (lf 138552693194836) (lf 1026919682631049378) (lf 1026919682631049378)) (lf 140200551866527) (lf 140202699612375) (lf 141304359002361))) (node (node (node (lf 5570256915) (lf 3473719) (lf 5570256915) (lf 5570256915)) (lf 15906349229) (lf 114912455614601) (lf 130307900334283)) (node (node (lf 119307817394313) (lf 3539303) (lf 119307817394313) (lf 119307817394313)) (lf 99517816152213) (lf 14027448519) (lf 69826438324303)) (node (node (lf 2214846489) (lf 119858042454056) (lf 2214846489) (lf 2214846489)) (lf 855787295844155546) (lf 119311441764553) (lf 141303956300009)) (node (node (lf 10920724719606218145828) (lf 139652607492186) (lf 10920724719606218145828) (lf 10920724719606218145828)) (lf 5570601027) (lf 876643) (lf 3416479))) (node (node (node (lf 10182836931263069331474) (lf 3342661) (lf 10182836931263069331474) (lf 10182836931263069331474)) (lf 11745452199) (lf 8560262142083443769480) (lf 62129722712109)) (node (node (lf 102814874558611) (lf 3391859) (lf 102814874558611) (lf 102814874558611)) (lf 1396149973103722518) (lf 132505178595529) (lf 1144045712696787118)) (node (node (lf 12013838499) (lf 131953475846196) (lf 12013838499) (lf 12013838499)) (lf 8389107757) (lf 1558297154224275530) (lf 2072701)) (node (node (lf 128105521160329) (lf 136355548954736) (lf 128105521160329) (lf 128105521160329)) (lf 46734412161093) (lf 1603340847750348836) (lf 3211535)))) (node (node (node (node (lf 40134926082057) (lf 3359011) (lf 40134926082057) (lf 40134926082057)) (lf 129204361715875) (lf 47833655337027) (lf 196819964149798)) (node (node (lf 5838675991) (lf 3424597) (lf 5838675991) (lf 5838675991)) (lf 131953275027628) (lf 1679437) (lf 139104127639781)) (node (node (lf 12684861595) (lf 3506557) (lf 12684861595) (lf 12684861595)) (lf 8120639529) (lf 1531270608053633044) (lf 141303419314385)) (node (node (lf 99517145063587) (lf 128656283091016) (lf 99517145063587) (lf 99517145063587)) (lf 516143) (lf 138552693850268) (lf 141304358887647))) (node (node (node (lf 1433759) (lf 3309867) (lf 1433759) (lf 1433759)) (lf 7315234853) (lf 117661570228418) (lf 1080992018976014504)) (node (node (lf 10330428900450345598984) (lf 3514795) (lf 10330428900450345598984) (lf 10330428900450345598984)) (lf 837768498751226002) (lf 1941709) (lf 9298240007367613317292)) (node (node (lf 6375858207) (lf 1245208) (lf 6375858207) (lf 6375858207)) (lf 105016045559987) (lf 122610110881991) (lf 1859763)) (node (node (lf 3154452519) (lf 125358687682646) (lf 3154452519) (lf 3154452519)) (lf 139650795946142) (lf 140202699579599) (lf 141304291885304))) (node (node (node (lf 10403111059) (lf 3391803) (lf 10403111059) (lf 10403111059)) (lf 3288719399) (lf 119311039013061) (lf 131407411962027)) (node (node (lf 7969822186296669536392) (lf 3457387) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 103915996881045) (lf 14966972619) (lf 110621361578709332567638062)) (node (node (lf 10805821592) (lf 131952670539816) (lf 10805821592) (lf 10805821592)) (lf 4094124085) (lf 119311441666201) (lf 136905775456441)) (node (node (lf 128104447402149) (lf 2031736) (lf 128104447402149) (lf 128104447402149)) (lf 13624713411) (lf 7181459491) (lf 3547567))) (node (node (node (lf 117108257235091) (lf 3408201) (lf 117108257235091) (lf 117108257235091)) (lf 16040452263) (lf 58829979623499) (lf 68726792478797)) (node (node (lf 120407194820755) (lf 3539315) (lf 120407194820755) (lf 120407194820755)) (lf 3825639465) (lf 131955422757064) (lf 1657386792662171696)) (node (node (lf 15235080355) (lf 109963645616186) (lf 15235080355) (lf 15235080355)) (lf 103916399665325) (lf 14967070923) (lf 208915598770236)) (node (node (lf 8560118005452542083208) (lf 139654620758136) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 11953868503918762827842) (lf 130307497681093) (lf 3326223)))) (node (node (node (node (lf 11275534473) (lf 3227941) (lf 11275534473) (lf 11275534473)) (lf 1053937981860438178) (lf 5839069255) (lf 136905372803301)) (node (node (lf 118207768879251) (lf 3408215) (lf 118207768879251) (lf 118207768879251)) (lf 434227) (lf 5436448837) (lf 139104127639725)) (node (node (lf 1319069) (lf 3408255) (lf 1319069) (lf 1319069)) (lf 136901614280873) (lf 119311307415701) (lf 9445818464107210014928)) (node (node (lf 125906229436579) (lf 139651399532616) (lf 125906229436579) (lf 125906229436579)) (lf 8523341855) (lf 52232909938719) (lf 140204310388927))) (node (node (node (lf 1204243) (lf 3391797) (lf 1204243) (lf 1204243)) (lf 11611234469) (lf 1477224663142154308) (lf 61030211084331)) (node (node (lf 119307280507029) (lf 3457381) (lf 119307280507029) (lf 119307280507029)) (lf 11363464596172608782372) (lf 7449747535) (lf 8523751535)) (node (node (lf 14966595743) (lf 136349643374616) (lf 14966595743) (lf 14966595743)) (lf 103916399648923) (lf 122609976533143) (lf 17114783959)) (node (node (lf 385063) (lf 138552827412566) (lf 385063) (lf 385063)) (lf 1441185969646010416) (lf 1144036915530088606) (lf 3162371))) (node (node (node (lf 1220629) (lf 3350935) (lf 1220629) (lf 1220629)) (lf 7449468971) (lf 119310502109321) (lf 1071986469458690218)) (node (node (lf 50031738724379) (lf 3285391) (lf 50031738724379) (lf 50031738724379)) (lf 846776247694688404) (lf 16040845519) (lf 140203907735759)) (node (node (lf 2885984291) (lf 102266661453876) (lf 2885984291) (lf 2885984291)) (lf 33539064504365) (lf 136903762026649) (lf 141303956054201)) (node (node (lf 97318121808009) (lf 131956697071716) (lf 97318121808009) (lf 97318121808009)) (lf 15235375299) (lf 15772442819) (lf 3227913))) (node (node (node (lf 99516339658901) (lf 3162443) (lf 99516339658901) (lf 99516339658901)) (lf 3288719401) (lf 12175328513094859710530) (lf 62129722662957)) (node (node (lf 981871590655615122) (lf 3424633) (lf 981871590655615122) (lf 981871590655615122)) (lf 466969) (lf 5704933395) (lf 1657386792527724592)) (node (node (lf 1351717) (lf 1523770) (lf 1351717) (lf 1351717)) (lf 139100906021021) (lf 122060489179290) (lf 16980484285)) (node (lf 58827831877675) (lf 117111747289283) (lf 128108474179749) (lf 3375385)))) (node (node (node (node (lf 630813) (lf 3408169) (lf 630813) (lf 630813)) (lf 3288703019) (lf 12027664488512367419458) (lf 136904835899561)) (node (node (lf 117657945956498) (lf 3539287) (lf 117657945956498) (lf 117657945956498)) (lf 483379) (lf 13758980293) (lf 139104396091597)) (node (node (lf 1302559) (lf 3539327) (lf 1302559) (lf 1302559)) (lf 136351858458792) (lf 52232641470535) (lf 9445818464106941382832)) (node (node (lf 125906229502117) (lf 125358553464916) (lf 125906229502117) (lf 125906229502117)) (lf 69823216705583) (lf 69825364418591) (lf 1153061708850118846))) (node (node (node (lf 5570207763) (lf 3522869) (lf 5570207763) (lf 5570207763)) (lf 12685025453) (lf 114912455614661) (lf 13355938164155175485482)) (node (node (lf 119307817394325) (lf 3408231) (lf 119307817394325) (lf 119307817394325)) (lf 103916265447603) (lf 6375989319) (lf 69826572574767)) (node (node (lf 12819095703) (lf 102265856147496) (lf 12819095703) (lf 12819095703)) (lf 105015911211163) (lf 999917878962077846) (lf 25233924152)) (node (node (lf 11678310562) (lf 128657491050586) (lf 11678310562) (lf 11678310562)) (lf 1441184869865881632) (lf 827491) (lf 3227907))) (node (node (node (lf 29139004497941) (lf 3522881) (lf 29139004497941) (lf 29139004497941)) (lf 11879702699) (lf 8560262142083443769540) (lf 1941613)) (node (node (lf 10404368998033204142098) (lf 3441009) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 4228177943) (lf 62127843418185) (lf 1144046262788374734)) (node (node (lf 6644097059) (lf 119858847760436) (lf 6644097059) (lf 6644097059)) (lf 68723570860061) (lf 1117012018962530456) (lf 1153058410315055288)) (node (node (lf 128104447385737) (lf 131957099724906) (lf 128104447385737) (lf 128104447385737)) (lf 55530236715075) (lf 59930162520133) (lf 3260685))) (node (node (node (lf 810733705035423890) (lf 3178833) (lf 810733705035423890) (lf 810733705035423890)) (lf 7583703085) (lf 129207314784459) (lf 68726792429613)) (node (node (lf 2214830107) (lf 3539321) (lf 2214830107) (lf 2214830107)) (lf 8120639513) (lf 6107586627) (lf 141303419363561)) (node (node (lf 29140078370853) (lf 136351925076026) (lf 29140078370853) (lf 29140078370853)) (lf 1135011022429913260) (lf 16980336845) (lf 210015244632158)) (node (lf 10994736881380318609451) (lf 125907840344261) (lf 1044961022799544484) (lf 3522841))))))
set_option maxRecDepth 524288 in
private def p2441063 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x14a2606c6690ed5302e399873098130a7c3944c078b82301633085e08f77240c3dd4a2f945e00b2601c08f0a5130061168227077d2ffe14b82e2892b18fc31e849508e92ff63608baa9647018c5914a19943222f25fdc34f07712fe628a82d697ef0c1414c834f056d1f663ec802097eb0d941828b1897e72edc3b64b15962a1d02500ca0111ed2fc62788bef80c6142a5f6c3eb0bc128ae18587408f731ee45154beb882e14925f4c6690ed12f9e39e806317cb23f45f1caed0a152f861b2876c97bf018c15c4bdd8bc22f6e50088b497b3198c5ebc769176f2edc4834bd587d61784573850888e707dc0fc85690ace035c06d847308de289243bc90110ed0e061e7849f08110dfe1c0802306fd2f4e3bc858516952f464828bcf8fa2244c5094bcd80a202725e5c4a9094a17ea5e4c4a109112f1e2558404978b262c5e1c54d13592f062558408977f15dc2a2804f0b0203d25dec541088a151251dc58114752eee182874097732edc459488d8a1a22345dbc7c7176b23d439e4bb3967e1cf2439c8e310e52ec632f85fa975f2b8447a4bad848600a25d5c3930f012ea618c875e974f0c643ae48c5918a18325d2c2eb0ebd2e8e3b48ba1959e24125cfc5510ec12e7635b8afa97371b4453d4b99922a22c25cbc3930f052e565578524972723e444c4b91947e14925c7c91511292e3612182d497172a744584b89833a186c2fe4b7b86f60de45bd4b878b8e2e1620b860c970717443984b8180ea03cc02a4b7f833a186c2e886870bf92df628c82d696f71a7c01448a9920222a25bcc39316791fbe45687c5805a1f143f74b778e5e195a5bac0f30aed2dce1e6842896e303cc1a54b6f8d3600a2412c7cf1049208647c882096db2b3c4584b6b8d961dfa5b4cab70ed92d9e5748a98903b21043e8881d03912d9620085fa96971a7c5a54ab793fe20e2462cab711892d8e4ff888e96c31adc5afc5bf0c192d762df861096b716fc35b860e96b32d3440f4b578f022d5650c891295ef1e7c57b87a096a709b401a4b5191261db43e6890e906f242441b4b4f95e21dfa5a6c90911652d2e35080289693287440e47fd915e1ff25a3c73515212d1655687809687188c3ad4b419082245442c4b3f8f9223da400c90110012cf635b878096771f2447b873e967318a456f4b3782860eba59ac2a506892cce01680df0fce200e4818802966319cc54b4b2f965220d2596c6b70efd2cae3a08ad10f052ca63e889130f052c9e1b98344964b100c0144b2389e21432411c3550ed91f2e3e5882296431ca441a891511c92c7e2d28b1d890a15da58dc6a500512c663a18b178eda2c5647a8b139212241a588c7c7120e1db2587c5490ec12c362a4875e961720dc3e3881f03912c262a6875a960f287441a4b058f8e22fa581c5910a812aee55d81c8960316a42a24aff957a210257ecaa3056d2bee3e88af992261e0241fc7cf107d2bde2d88af58db200d2579c8f50e812bc6568874095df1d0c47a8909106e0aea576c7cd11252bae206854295d31434573c8b711c62242572c89315c722bc41e4ae19212223256fc3170ec12b762f28adb94aa20ea56cc4af0b192b5e365878095ab1adc569c7450f022b464798acf922a244a566c74515971834564ca9d11e52b1e47b88f911bd2b1639782d09587169c2a24ac1882a183255fc5bf0bc921363e8884c957b1f4447987429577208c3e588fb0e852ae647e8ab7887221d63e68874956b1a3c3bc4ab38aa61d6a558c41d0a4a130c3064aaf91322ab647c891890d71fa4478886a9557171c3944aa989f2164c20e8524954f10343064aa58a8e150a551c74314d729ac41b482d900e235c4164aa185320d6c15b4a9f852e0bbc0d882bb0c2220d454ec91511792a6e255802895330fac2f24a978b7e178a54ac11d0b1a1284257865a952713cc3944a918a921502547c297122624643e887c9106a216442282b90772029c1714a8d849a07ea545c5ff0bfa12b434e8028951317fc2fe84ad08092a1e26a8a7c950b084c32e4a838b82198431e4a818b8219a431d4a7f920a232648a88c894fb09c401a4a7b8e661eac3ce4a79922a207253bc203068d29d61d38a73874a00d2538c5d50e6129be36b87a90f3929b64598a6b921223d2534c0930122281a533c92f00c62582532c84714c7238c4614a6180ae142a52fc2b714bb05dc3004a5b8e6e0e9c2d887a494b304741a24a578bc229563e588b694a7023c1714a5183620b82527c92f0ab2262a51fca3f112929363bc87890e61292e1a2872d0f3d29262d68a478b5600d2522c7c7106e0ae2521c72b0ca929063e3888d0a1528fe3e8888a947b18042fd861f0341288e0018185144528ee2bf802894730ddc34a4a3786ee0dd40144a358cae19741238a33894600a2518c7330f4e1e82517c7e70f7b00843de87da945b1acc3074a2b8f6e000a514c5d7090e196a513c065144b000c511c0210f6e24043ec4a218e860b8450fc8f3143b24544204a1b912a28663e88a1791e61cf250ac877120221fa34ac6970d2a00a2509c39d0f0128463398a0f86ca1daa506c73f139d282e2108a0989020f62503c1b5036e2816001802d0f76240c3f34a038fce00b2500c76913ff1f2448549fd8e521cfc472891511e527ee1e883cf0ca927e61fd851a93ef01ec28d49f585f21d024f9c19d0bfd) (q (ReplayFast.packedGroup 6 0x35bc3d58af71abe22dc39a8d6f14ea31446b485490aa230c434c89bd13aa25e44cf893109e6171c14c80631126142a6afc7351ade1eac34486d118621e7c53a8d5e9ae313cc284889391262a4c45788ec916f1cd46b787ab116e35b66ac8c6b8db20e943cf48b78e6a35bc3d58b431ad222dc6188625095e13ac6358d6c9adf16bc5374d6d856200d42d887a11ab704fc6324c6b85121b6438f48b798a215243d58b431ad230c432f8297116d31463d58b431ad230c434c86890cbe1cd43ad86250df21f9c3cf85a717a60e1c14b8c6b116f16fc52b8d5b0306178c45b88e311220d3c4b8896f12ea13cc6284c6b92f20d3c14c8c6a96871cd42a68b429ad3357c36c86d70da21eac39a8d690b4e15fc3d08035027604fc2bb85451ad70f4c2454d69823a1eac6af86d70db235a40138735006a16c43d0813f152216226b4c11d05620df26b3c18307d62b9a6b2c6170c05358e08780289abf1eac39a87e70f3e16bc2d88d5f0eb615341d482631ac31c6438f869f09d5357e3d587350f3e1f9c2d785b10c4635741d482630eee1c72635cd5b13aa267c4de894b0362171c54982ed18d5356e6ad8a578b7e25044a3894307d6295c5494d5d894e13aa6adc2ed1aa5356601a8a750b621e826a9c1831aa632526abc13f0a8933fe39987371369319667f8544981330246328c4696b32d640e44d55882e1ca4582860c8fcb24043f24a5794ae23aa6a9cadb056d35461e7848a9a9f270c2a98988971718345c585e09a9b1ca463285249a972dec4b14d498f6a1e72459c9091165351e14c82b695cf142457385e49a8b34142924d4394ca0b8269cc7a71a71350639987ab0eb534fe32f87689a7b06a43084d3b85021bda3e8c7d10c191f3641180630f9a243a69cc7330f3934de3a387309a6b19cc1f58d338ed234c65b18508911f23e444748b591f222d23fdc8f90ff53346668891a9a5f060c54f4d2d8712349a695c3931a4d34a632985769a4f0a5c5f082ed1a3d34960b485da90e323e44384d238d622eaa690c5c70d8230aa57fcaff05cd347e4858d1d908a0b8a425c86110952b2e565873c9a3724643c04acb8b7e2b2a68cc007009e30ca68bc6530695345602980f49a270d9415c4d118b7e19cc5f64d0f8ce61da2686c6b10cad342e39e88f791ee23e4684c9191755341e02783449a0b298c44d4abd957a22f2681cad10efd34061c98b2b85f22caa67fc429000e00241ea8cfd855e1cc267dc919172d2ab6394877f155a23a25bcc78316f2246267cc67317ad2de647c88c116c1244e48a891316f133de5ce890499eb2edc4114cf38e7a23dc47c891916f133c614086f491c3238c4704baf8e7a2ebc2844cef8e6e14f2676c2a90e6133ae244865a99d318645b24ce7861e1d1447d88e3118630aa571c89315c60ae23f3c7370f391f6e01687e7120609fc3ed802099cb105c5af4c358cc230d2671c6b7082e33865ca877e99bf0b8c50e888a99bb0d343bc42df85be184a66dc72505c133661718a6905c11fa63f4802c99af2b2c39e489991f222645f54cd5882e334e292889b19a3238c461860c999f1a646184ccd8d621c72647c6c1191d332e2e88cc9854a1cc2663c6630ed1331600380f3186529fe53f863c99872c545f04cc187e618aa65fc48714520d042bb4cbd8ce6178265dc7370a8132e627c8c46996f0d6c3b647c78f8e241c5f047d1917a1f44482876894f31f1c483876891cb1ca40e48a7911c92c3639a8b0c996b16fc60a4cb3972e32c61b28ca8995f2a744824cad9226236e48a88da995701ec0694ca997421db2653c769194b2e843bf4ca394021cfa459c8b3152d328635985c70c192a162ec8a8495d7021c5754c9f852e0ada64ec0a50639325e02b8c969083210445e82e10c1e0e1c358879e993701d416b4c99863e01ec1914c9787b6146a64ac183152d2e665cc88409927193c1a54c918aa22ea2647cb550efd1f2646087c912321dfa646c6e50ca9322e32f85e090d7107c435802c991315343b04c8780c60aea642c5bf1855320e0d887290c1e2c1658288e6990306c463fc393172e31f61708c7b9232211647c884498f3246463bc8f911812f965f2874298eb1644639c74111e61f444898b9698e30d3c1944c6f913a22bc4244c6d981231ae17088e71212210a634c7d111ca1ca2633c005000e176a632c8971212239a51fc4f1082e0fac2928a3f0a11318e1a6876c8f9b1f344498c3e97232e4461f4c6189e2225262fc183157d31760d88c5b8502072a62cc31901a5315e5c788f298ab13c4623489580c630fc445808f0fa222542934c4b98960ae2629c2810ddd31461f58508989f0d3415b4c4d89e21422625cb8f1069312635a877e988f023c2934c458d621e72621cbb91531310618b875c987f13c42854c3d9772178a61dc74514da178a61cc4f113f930de3a088f30fa2244c360877e986b17042f14c33891615da618c7a90ef12b0e39b8ac2985f00140038c2d8bb61cc242fc3b90f9f1f3c42f4c2b8362183a614c6c10c19309e3e888e51811309614f8a50984727fc6064c21853e0b8a4ffc9ff1169307e20b8610983b1b043074c1b85c2070c1db43e987d2178260cc08f182f0e241714c1583621842609c4f509ee289250fca1f05c52be63e886c107262be2335c5c10cd60fb42f04c11908224543fb4c0f882e) (ReplayFast.packedGroup 6 0x385e70b8e1b93ca19a44ee4e198d6618ea70bc9e51c26277270ac5bf0cd21782709c5c10bc137d66fa89df0cd2275a708c39d0f0532d64ee8cb512a9383e26b85b91c1b00bc3724e0b89ae1b94704c02f0b75381e2ec85b7854e1cc22d9c5b7006216ca702c6ff0e0e1952701c5d70e6138061f984609bff05040514dfd8d66272a6fdc2a70e6205a41684df985a60b6415381a29bef0bd417b89209beb198c33989d49be700240b884890cb937c62eb85d9001537ae6f589769bdf16346f6c11b0a35240e2bc89029bd71dac1ad89609bd308d432b4de780f603325a0c3cf07ee2d02480c005055224026f2ccb70ed219cc4b14de386b619cc4848de1956e1daa6edc5bf0362376644e86110a4314841724b418caa235c3574a578cae245630088af82ca22ba484c1831541240e2b7857d11ae00a2480c07511f30b541698243034523c614c830103060ada477c38905ea0eda476c5d107f623ae24383d891d3154c471c61d0ec1235e32a823b0cb922be11b81a091570a7c1c482f503620b84453cb41076d228e0c08a9691430a5c6ed485784be3762010c8570041000e42b80029037215c40d402d915600b23e0c8ab0f811f7e46b87de8f87235c3e147ed91e21fb23dfc8f10f7d205e47888168fe723c43f947d791e21f5a43cc90310f120a64818828904f2404413481191f2204244ec90914ad222648488a2909f242442747e3922a1f8a430c91511411fae43087ea90a7218442947ff90c21ffa443c8af114d20c6457889c8467238c119416191c60582394c8ef0e51204e4768728902323a4394480f91d61ca2281c8890a051fb64438502846720c41194161902205823f5c81302c11f8e4078160805b1fb401647df8fd600b2010c7e300411f763ee80208f871f7c01040038f86000a3e0c7c100051efe3df8002951f0bc45474b8b8b7e2e2a617c053185d2c162df8b049bbf1acc5c34da9863636a23b1c31b0ec5367618d8d9c964f0a945934da18c3a360a546c2371b410eb639a83ac843f087c5464d51893e35426eec61f0ec11ede2df85c90b96000c0c487b7120220526edc7250542061c2f14dd9846a0a3a6ebc11d0b1e37560138384995b121432d4aab995a1e02473c90911ce2aaa6e9c4850ca9374626b84c90e3d373e38c84cb0e41373624284d89b970bc452948cf91c6233a6e1cdc30e81372600a80d2907323e441c4dc78b2a266a465c90911953716399879e9b87241c47a4dc1827a0d126dfc4f9133136f6345868d005136ee34a87789b73082c1a147e58fca00b26dbc23b042d36d620b8d6e86d70dac3b64db384ba096c17047e1804222ac3f04db18e4617826d7c6630ed51eee3dd800290cb22ac4324b7796ee0d0a6d6c251049e0b826d5c2110685218e48188629b5318a46d3c5590ec93696314875c8ec718a42ac87629b47012c08680829b4305940d34d9f82da05ac1a14d9d802a15640684d9b811e24a2461c1a90e7a23ec47188c316b536665578c469b2f2e843b549079212241c3b54d958ab21d826c9c237068536461a382ab042d363e0da85cb0c1d363625186ac9b17082c1a34d8984260d0a6c3c4230a85361615283429b071cd46444d818e6a1d82683c2ad1a0d35fe211853c9afb169c3d24d798e6a35e26b7cd6f0c1935ee30f875c91b719cc6b548bd91b622f26bcc629191135de31487609aeb120c1ec4d7389f2266a6b7c7230a5135ae377876b1ac32c4c46e4d5f87fe17ea5b7c34b0686043c51a46a98d3a2dba353c6a7004e1aa22f3c5e30bce170c1f74a91853e0e7419446ab804a008c35543ad827e050c54843ab875a00bc1d54d5d8e4a33443c04b458c2623065a288c09ab725244e689d312ee0a041c683b69a9709ac10b4c658b0a160c01441db83ba076c2344bd5804a009c1be4b058e7e2b243084af785aa0b4408c808095270d544bd48b7895213aa449c5bf17a9210617a8777853e11ce1c482e0858b189462042bf8e6a35bc3d58af70e6a35bc3d58b43057e1b641318d610c4a1eac5a187351ade224c45b838714ea0afc12586d904c61f9c2c88d6108e6357438e884112ae24fc5a5877706f60a543938bd3058a25c2420c7ab16861cd46b78893116e0e1c53a82bf04961b6413187e70b2235842398d5d0e3a0a7c3bb884094af239c39448418cbe295c5a5811d17a51dde17a81b1057e098c36c87ab0e6a35bc5a18d5d0e3a16fc32f8387116e0b844208843122a242445888e70eee2d2c08e8bd313391dde54985e107d62622239c6171aba26f44bc894b0e3a2d2c14f82f503621a246a580fd05c227545e98843108e171c4cf890911c613cc42788a3118615a423985670c1e036419384bd08de0d4451742bf8e6a35bc15f8034858b16fc32f87770d3e162408d82d702ee2b9c2f183eb1162309c4b742bf8f561cd42d8879d0d6204fc5488b9b1ade29d41c388b7168631942a085450aa210345b9842907aa1cc414a8d5f18620b1415f8d650eba1894582893112960c346ad4b058b7e35a44a389430c1a2c1454948c5801e23126b4c2f518a1357e358865f0d321be43ae82eb062e356c2df8c5114ad356e4ea894b0b8e31460d88d430c1922de39a8d6f0f56169c3d0879d17361b6401a813b027e15dc2a2857f1ad5224e39a8d6f0f562d0c15888930b4e1e843ce8a750db2356c01a48938e6a))) (q (ReplayFast.packedGroup 6 0x1f943e28809115a052c5f885a0873f252418089cf15e225244e989cf071a0c041a78b2f13920c943c08783141a0e7c47f86990f9e356a1cfc4c3069e1d041cf88ff024a217a776c9cd0d6a272a775c4f509ee1eea774c3db0bfd3b9e2e885fc9dcb05ac10a4b039086245c1718783010e2c0a3ebc7d7035a00440e44ee3848628ea76ac5591da93b8627889b89dbf13c472a4edd84a6096c0e3439f8ac61d0447a883706b2213c14c8779069a0ca4193839f09ee01745f243e189ea0f842844edb8a1216f41ed86009db30a641a78d52905b037c41681fc9daf17044d84ed58c3a1d6a584c73516113b462a684689d9b0c0c4904e9b8bb2082432b4e8189e2149a729c4f110210d6614c835917c7019415c4b3b8ba21a4c3004b2f83062a8c6a346058d6e27a21cfc257166505864b08b2f13a2252430289cf06122a8c4ce894913762f8c4e4830913a60a6474085990b360e7c15c834d156a05821cfc9bb0b3616644ce894917c6272418484f30532017459d89190e7e23d444e8e5313963a6c3588781073e3b162e48e938b962812729c59b0b323acc2e787bb1ca6280a740c99d137625245f189c9061213cc4e982991d2626744dd89491d8a0c244e9806509e61d0447a88f315c2222456785090ad2159c3c1877f01b2124c25e8e809ca70e7c728c6c90f012f8e18484f31ca11816597899d137613cc4a489d10c0a3b3472989c91cd224bc0318ed117c620f2769c5c713953b46279829905720d3455a89cb0a16222c767c5c718d139a639a85510eb6185c73489cc9d9b1cd417583070ebe15444974ecb8c2e3b2635b89cc9d270ae41a68ab51d253b16184835785320d5a73ec2bb0e46141c2f24b07960e23c260dc4f509ee1ee2597c605183627444a489bb139225845978e7d139d2cbe14c894913a60c942a487350ebe0bac76289cb071a23c41a78b2f106a20dc4268acf10b60ca419387811ab615940fa86b10d1231a42de86569d8b0bac2a482991292060c2e08ea9122e3b12763c591010e2d1a762ceb513a53b0e36087809d8314043df4ebf8d06008446a4ebd8a921cd43ad4ebb83063aa275cc6b318a53aa65a688370bca325c15d4c1b98363aa44e989d1129226ec4e7896113860c242cc859b02c305844e54eb791e62b3c75ac6c11425058639f88f502c223ea759c5cd1d6313fc44e416194c60a642e3889d0a0213fc757860f0d8a1fa43df81f902f20582757c1af035a2812754cea913a53ab61a782b89d5705dc5fb4ea9983627444a489cf12c2270c1848c3713953a9e2ff85fb048a0682752cbcb09d53a8e14083b686af0d5c73fc17f056d306e30289d10a921cd43ad86171836164429e840d13a627344e186b71396171c738c60d1c8f298c48d8a129387270c6324c1b92c2274c2a487350eb6185c3af8e11123e1f3c1758325069e356a4e1c6a50ba21de412182390c02195c32d83fb09a22f22302ce711cfe27444e98c1b1c7e18144da89451c8e2572302ce3f1836258414c89c309f218144e749c39336270c27886058e7a23d4479889d171e2b3c29286050efd3a6e2e8868f0caa1de42508e9e9837274c4d68e3f1d3625847508e3f18360a644cd89bf09e22ab260dc2991d4238fc27c8aad18362532750c5d10d1e1de42fd84ab1d3f04742c44e9b8c3a185c74d899b131227042788ce29d3b2abc3bf4e9b8c3a185c27c89cd1d2f338c4c54e7f9ce238fc73f8e9712d6254c60d89f09d331f3c48f4e9793a6258471f8325053225244dd89ad09f20e341a783010f06246448f883910221f3c6a385bd1ab605dc74ac6990c2e17f2749caad13953a461408301076d3a3e06f80690fe62012744c39d05c52ab62e386c1155939fe7388e3f1cfe27144b589ed136e254c4f884f905320c243a088f511e622745678e889cff258471f82991cfe27bc4aa89b9138e0c2427c874111ea23cc41b889d171e16f42928bf702ee171c4f2868f082e180420089969d1b1b044d84e7f9c7e39fc4a88b551c2139fe71f8e1112322cfc73f89ce9d170fec1ec4e8986121dfc391874111e62e3c30285249d0f22745da4e719c7e39c44a5896313ba306e14c8e111232247c41c88450f9e0e34180834f1836351a742c5c713a93a0e36089d49c8f391c73f4e81873e28ba73fc3090e7d39f64788a6b177539c671f8e709cf7197c2f14e798f7e20ac0fe4e77923239d614f88109ce7036c5124e7193a6252459789609cdf0a5c44e4e6d8ab21d7a729c2991ca62522735cc6911e62eea734c34f1ccf0a044554e6592c2398e14c8e538b7e394a730c2991139397e72a89189cbb1ccc3d04e5b8f7e201272cc89d122d395e25084ab07b139562df88109ca71ca441f88f0990b1d0447d8a631909394614c8e4a90f71efc43d4e4b9c961d02727c73d1c97392c47a4e4d8b7e2722725c5bf11392cbe1c68b2f11e1200e4018a029c931d04723c8f31c8b2b3c7084e438e7e390617e82f3127923c61a788f09c7f274c4dd8595135938f614f82e09c77081432c4e398a360f342a14e378b5e16c401a4e358992134c2334e3380160f542a14e3187120d541db4b6f84262dba717c08f0a5538b617f82fd124138ae09e80f69c531aa401484030c01389e135826f02e938961098dbd0cad388e6de86549c43197446b82149c3f05040504e1d89a610ba60ec5c71839) (q (ReplayFast.packedGroup 6 0x1f2c4398a630bc2072c21e860f0cbe09d426d8ccc9fcf034c067809902993f962e185c50f712b960c18ae49fc710cc3064fe1850206c47c0860e95cb0fac54c82bb0e462b927efcae30a213f762a88fdb86361d7a7ecc281038d3f5e0d881c69fab2f347e9c031085137866f082b891df0a044774fd1882e204c4188c02989713c40318c4b188d3ea6181834f1f513f3e06980cf026605327e6c03307513f2e308808d1d5d3f2609d85769f8f3bdc0c2817d00ca3f161f683e514493f0e63489049f8304ec1d44fbf826e05327dec6930d2200a27ddc1b10b920b9404887be9f730c643ffc07b05a50ed60d8808f082e003c601889b113e1f2c3ff884b039602bc1da82e69f6f188c2344fb5883610745024fb386f20dec0144a9b8ef20de41bd8a9a9f631de42fe811d17593ebe45f86109f5b227444b406b80d6002a7d5c90b0ed53ea6278806315c614327d3c3cd085d3e9648588b50bc13e8e44e88429f431ac438c4a45948a210a7cfc38913053e761a2823906953e6e14b83651aa53e661aa8e66958f1bb4563873e9f2f09540ae81fa9b6f2cd41a482691b6d3e560ce85fc9f27314c5a688dc9ebb17047ae8c348bcf13842f388809f230da40a483be9f1f22d441c8f8d8bc6124e39282b687df124c1f74f8b9eba17827c4c19d1f0f1a4c34882d105aa04640144a2382fa288a7c2c5c5053622727c1c6730b7e1adc7c487811f06183445f8c771626237c3b583b30ddd3e0e3398f870d6e3e243bf84bf1f0a1e047c1812f0b7e19cc37687e510fe2f7425f849709c13e263398ba29f0b3e143398f8794f223727c2c6b70b7e19cc376843317b93e0e35b867304b209445ad8f81917a1bba7bfca1d18d20b8c17085c90112022c5034f7d827202727bdc4bf025e280a207c4fb081e14a202cc059053a0ae27bcc51b023a2c927bbc01508c928b62e38a2c9c431cbc7104f758b322daa7b9c54309a62dca7b8c4d516e53dbe2cc877e9edb239c5794ce189e615a2535c04900fd1af60318a2b14d60ae20fec157044207f2209c6bd082633827adcf5b12192bee57d8904967b245c59e4f6b80ba1efa31bc851123218da7b4c6730dd918de19386370f01214e42989109ea32bb44094bdf86062f7a5cec301071a3d445ce88589ecf11041e684069ecb1fbc2d04f639cb21e027b0cc7717263d3261ac18318692b96572850c9ebf21fc2704f5d94aa203a7adc8e10dd92c6e35f87808d471a8c58d4f5987d6301a7abc3e7086d3d563e980109ea7138401088849ea30d3c7514f4f91e226f2599cb3312c13d3620b8f478c1a1c8c2924f218cf21da278cc3db18993bf62e581ad0c1d218e1e7849f080d179e43187bd0302179a6adc6170f612cce07f89d286b3021c60b435789e22faa0e2c4f30a1103fe14c80ff1e3225241ab89d106b60e3418081c5133a3bec3c18ad70f021b346ad8cb7121624144888839109a1f3c1ac8329077204a43efc7df02950716180838d06b60a6477e85911666158c71f87350a9214f42068cb71216244441c88710f9e23c415c8aa1076e272402b81c50a360f6c200843913153bf61c68efc9ab70d6c14c8e691e8d351e2ac88e286af252414c83250f5a27341c6834f0602356c42e885b10b220e44278acf06ae351c19483270f062b5c3c081790252095c50186b51e413d2e58988429e9317f4300861d08093d1e1838bde956f2adc15c4f458d9610546688b6a9e87100428d4f4196262c0a13ec27d0cf61bba79fc0cf01a2044c0a64f3d89f2227279dc5511b013ce627885249e6f105c4db4e91869e3a4279ac6870bf53cce11c86569e631804797c8af0cb53c664a48f19139d3cb626f86650dd93cae2ec87309e531b044f14f27801e10e2792c13d00a91f7e3ef880c9e470434025807e9e4320a40fe4f1f87a613342144f1986123c6278ec73f11e628746124f1b8d1e18021aec1f50cad03fe07f8960844b0d743b58225064d3a2614f8e889e330a7c78bc39d144306c45104f1585ea24f2789c49d09d53c260c0867f152d3916589882281ff274c07f89489213391448240ff8602252478480ff121239a641f8911196d24261c68f131cd2267448489c9196e241456787810f063b2c75e8e3e9cd30a641ad8cb71216241441c8acf057224243c18063139239a471f4f13939e2c5465b4f11822e034a787cba10f0512f625e83cb14093c2678489d29e1b1f0c40382e3024e010406f4f0b84b209440e54f098ac603fc4a4838d06022cce14c835b196e242c4828839109a2b3c15c83290f021e0c56b810100761b340948b3295472a8c15c4f078ba21802782c5c710213c0e23f84ea9e0310043014eff89fa01042934efd9df61e0a734ce69125d3bee48b8ef9962632da77bc4f700ba142a77aca63101d3bce3af861d0ab93bc62608524972b16745ca8b6a873f1f941cf8a0281ff03fc4b040b180c202c2777c6b712cd3a563bc83e18d4a28ea1cfc7d907c21eea0b0c5c50b861eea07fc16113a203fc2bd899c81ff274c4a482990ac60c941c6834f06020e7c07f88f10572351c4e4806302ee24bc73489ad09e23bbc3c08919123e20443e785bd1d2a356a777cecb141a17f43478699165f37f44e64a0d8ba2217e36089ca81ff0c041a7838d053220d441e8837109a2b3c576885b06520c9c3c08783077204a412b84c301fe) (ReplayFast.packedGroup 6 0x3fe3bd80fe88f311e48694fef86123fba625c2f118952d061e88b409be71cbc6f950d18b82434276cc3011db139fe1808e7e9853171c61450cb8bb2432a1f7c3c507dd438639989d29d17174c7454ee584ce3b922f7c5ef21c1421e0b290869efb013c7be4de38602378a8b2c06f00a9458e14f88e6a2c300140cb8af6a2bf0d9464fc2ed193d45761558730a2b72b846264bb397661bb28accba70ab92c2e0078b0b190d455e1ad8de091df0d54477515580f6454e18a82d4a2a30d6c3b5514f8726428a290c521188d401680288c6a29b0d946f0514b89e234d28a4c4f11125451e2ac862e90ab05940d1436d90aa0db28a2c2130cad450e03d82d6a283021c5614db195c22d346d8513f862a155403d8dc8a27b19cc84a4db19b62142289dc29705c944e614b890b108a0b9289bc3670ed544d62e281550bc544ce2e08661187944c6366878104b2419a897c3db0bc122ce39e88b311e9207640e82e49a7b31dc69e4dcb852e372a896c00700fd1e1663c8784a25732a43c0422984520a0a894c3970f05449e33b87d8a24b0e4c8924aab8d6a2aac62951258f0224642df90e4a2471cd439851219216283a88fc54b0a8144767b0891896830fec5a0511b94f2225a88cc3690ed9445e1f38508a22b40bc5cb511385f20b9a3edc2790fb5444633d827f0ddd443e2788bae9f9717ec30081dd0c65177e187874287e3177c1f8486d882e3f2c436510d8e961cc2885c4e10ded1afe35f910987421e02883d0ab077122b63e288ad0b4544161b3867b1b850af603182bc9de3130c7785103872a1b343c04b6397c22d8c7fd510186ce0eda87fc39314a543f62df8beca1f7171c31e50f987aa10a287bc3d5085d43d60aa8186845708ac1db50f38cc22e2a878c73d14da1792877c0f3069143b61ad82b89cdf13e47374bdd8ce62f72699c6631a6533562788cd4a1d71d5c0f850e98b721502873c3d10811439663b8c2aa1c70f4420350e187a2424a86fc89d1086294a86ec4f91cb2419286dc0510e61436606980d10092028a86bc4671f4e11a286ac42f07aa0f4c32a50d38d220fe432a84d507b136161b98d84a1a3198431d45218e4e1482867c9831a4225ea866c11b178e001c04050cb8426196a861c2d505a2046486150c9854a0b44863c36f06e200a2862c2a70baa0b5416885fd0bfe046425690c3848e00a2860c3a504221b7485fc7a50e56195a58dc211068609c432b425184a22c6a85ec72d068a0d2c08e823900513f2e54e8b8f1e8e149429586cb0e4613ec27e8fca9e8f2a745c78f46a1770c5c18c8016a173157485bc01708c52476443891ca16b12bc08e80289d8313fc76050b3854a1ffa858c3750ef1124e45a883909261792857c67d07d142b60a0809ca1571e0456b812304a6280a854c4731301429e01088d50d01429639f8a6d180d401e14b9006a1470a5c17682e0a1431acc4b2509f927a259c7338956a13b30944b9509b88aa2f1a84cc1ed0eb207a284bc11d02220d1a84ac2ef1f353f1e7e38c3e943328646ef5093895a101a5dccbb9180d42462ca877ea11f1554065508d893e1222845c23f051d422618282b8a10f08dc10a50858d421de2841c11101ed4206179829715f92b4e1c98ad2a0ff0be456a507d85a60b5c18b81a294470fb41f28a22a0ef16fc83c90771dba41f283bca97114641da83eceaf1406071c11587bc9dbb06bc76e860ea0f702342938125015541e60c0907782f6289283ac17d05360aea574c06315d139a67348aa0a0e71ea43cf50718b2a3122574c3eb15d22b92834c00f20d141be368879ea0d713e48354ae583062b943928a988b870f7c2e185e4a0db1034582506b8b2a149a834c4110871419e2df860ea0cb16543c150638f521e82830c4f11139417e2e587bea0bb135c32a505b8db616ac3d24123824604943c1505984c60a3a82bc7a50dfe1e8282ac6b320a70a041b28d6aa0a30edc827c76b1626216a826c29d11392ece5d988dea097096412783b69e37174478d5049854613dc44e50478b7e178221ec43d087212cc271504587ba2892821c919011e2114173504186e60b5a81fc7370e6139fe1b08e7ea07b0d8415b87eb844e0eda0ffc7eb06c207fa81dc6d10f6940e62a5851aa06f12fc30650358422197268dc8451a3540ce13883aea06308441d2834aa05f0d941c9829705da246448f902d907221143e782b705c2070c8154f0f8b2a3c3c5f0502b86ca0eda814c38f204f06dc1705025852e0bb41c8809305c52f8e1b18be297f70bb41c48bfaa04704cc051502187ca1efa80fc78315ae3d9280ec39315a9406e2e38812a033189418e4ae380c62b8c5f85017857220e480ac90b17c130460568c1105c9404e395875a8d8f1b1c3f2501187460b8c0968782a01f00ec06e500d8746022c171500b8e82315e62b852890ab1f0c42a5009909220c462344bd811212f2803c5bf1a99401642582e4a007197c3b85001943a0b927ffcc6911e53ff635985c719051af618586bc9ff713cc2854107877a041c1db4ff9892e31327fbc109187d16762a78540882716742094ff586aa1daa7f9c2110cad3fc61c982e08bbf2c4c3b48ae1113a177c2844c3b8612060c2e08c3a95f31cfc57c88f29fdf060c61d4fed828604f41a34feb870e0b8a7f4cc1b102a061a666c5bf036238f44218847169a)))) (q (q (ReplayFast.packedGroup 6 0x1cc296ac2d105ae0c5404052d38b8243c2968c9af1366301c4d852cf92ba25a44b3896514322562966c78d0e614b2e18292c9852e2882963c2971ff94b1696089eca587210c47a873d126e372c4da4bb9977225a2960c9e913c6276c18290a49773259c4b28bb912c53dfe22784a508093b167bf8c6907423b1295fc5a900694af62578654a57700a423f8e22a5730a9432b868b1b7a4ade86391daa56b04e402780a2a56717047c54875882e13c421b887510254ac60698ddd00352af60c1830103910e6e55e906687330e641cd8a02a55f232c45f52ad8a86150426990f8a55706bc954c6c50c1d45e62e39178944f0fac5a68ae10cd62a6477b8511144e1422842c3792109410615290408a43225c4218520a54f499416b52a58e3a1c5c12f82350c360a32951cc4d0a1213cc4d54b15860a2c52950c02f00621b8a94fc61b24394a769328730a5371cbc16a52998136151294bc19115114a56948807b095631947d9929383320b62948c07b207139ce06b8e729d470c3c751528f8f522dea946c09700a94a2e3319052a51330d43308f92a50f0d6c8a8928590a60ca2839c6d920e54a0e1ad8daea3b3151c8ec52818a3637b403f526b806a109c935527f80c6378293ec2630e3949ee26b814314f902c60a480b0a4f31c7c38b8241051949de40b87dca4eb121c10a5273850235aa938c7b50f4149be0f881ef047a0a3a55dc313001e2aea936c19f21861802935ce370a8949a600d855b019d042e064810b0299499e36a82890e3549961549263854e002a7fcc4f11a991b1e36486c69eaf3fe47ab4c5789e2315c39e526180ee0b4a658c7110e0e0922303c3930c0e32c292fc8451022172466c5147974e451c5d44db98e6a152429e4bd386ea36e25bdcbd316f6496a92ec5530c46350292dc77924b3160c7d94cb199621e0292bc239043149560c885fe8f931b043e48c1c9cab39544d75253831e0b4284ed09d12894946303889ca49f005c230420f841e00d2926c5b50f49492e1bc82d6a4930d2409d80f6a48f00cc1d74ecf92ba0a5c76752458dc61e92237c46f145d38360188e0ca4871ea4920cbd3247f0dd4632523d85a2303664c82d694ff1704606866914fd08ae118822a8fd708b43f541ab85ea0a840d58ff0a477284c48b884f152148e607b802902760dd4103834295a32b44509523789ae00d291ac33f23d548ce36986d5006948c63698034a1070d241a1813b210548be27a84f7140d48b615b82bb0bca042424d87dca457061454b8231056d48a63448658a44f15f42bc80289cd70a64735521180f64842912c243034d488e2ea800aa4433ecc3bc824505ad487e2d68034a43b06747ca85ff095a430a90dc39313d514de29b8e1ea4332a7450e8c150e4a0b9290bc39305c548563958d04a427328453282e2a4231ffc16a920f8486483608e8382a417091c12282d894e31cbc3958a712413174c00552078d2a195a902c53d0a8a153c04e520386ea28ea900c4d123ff15dc56191fd8222462a8fdc54123f3012404e4dc1874a0d0c13587a496b3050c6e048bb96b22afa412c2ef036216fc0c185e5116222ec50e8825107e0b840e383b3056d47de2df90f0a3eb31e483347858d6e1e145ad42158cb619541358214a3db19548f68658a3e71cac3cb8654a3e30e2417c8cd8a3df1b4471186590f3e47b62ec91eb84d208528f4c57f0b023ecc6dd51e782360b4a682c4010bf617fc6f684af048a00a2295c4171bbe34142954f258e5e050479251e5899a0f4c24451e38012120c10b51e1855a477e155800aa31704e48c551dd8cc625928edc0eb06914766212853ca3af475c4b351678c4e459a8ebc9631f0625aa87ac1b121e947561b3827f076d474e0c387c11031209e7cb88270fb1403e2b685670252403a8e8c6d70f39473e0fa8248a39b0a1c38e4fff89e20a7c7ff51cb827e01528e4c65f09b61c5a0f0c1e1002d471e2628f12a38b19442bb51c3873a0a7c17451c19666255a8dfc769237b2e845cb4045808a03728ddc4f109e625742d3895ea373153478f51b794262e847fa4b8b87d62e2a8dac89d122e1e1a652cca517d146ce8d6896ca363105c8d7c6c1171546b63608964a35724247fa51a996263fd28d3c6c12249469620b8b8aa3470a7c4ab51a18942122a8cfc2ed182d46767e18768a33725f44bc913d127d46664bc8183127d465e4ab8355213d465609f83a8a32715dc08880f4a323008c2c7518f92fa19cc4bc518d80c6455a8c5c04f01e945ae3d0916b0f394626339918797c2258a8c2c5bf17b942868508966944f13d40be8a26a30746042bb8111094e163a8c0c4c5093a13b28bfc3810aee04448bec4ab0b1d45ee04c8540a2f33bd4650414f829a053c0898015019d45de08c838483ff0bb414b84f10b7e401c394880f113a45d420e841b107e298c44b8389071e0e4474087e9005a024453487bf105e419c0be86b303fe0ada8bac4f11a9a1ca420e841b109633628b9c3a7069e26028b8c5af0db61e728b7c2710dc51d8e4a989950ec624e2522ca4514a545b62328467094a10228b5c13f150d45a61ed8464a2cf00540f850ff84de00d2869c1c121a503fe15880fe88f3175c23c4e3385ee43fa625c29718951b863958e328dbf0434014458b8dbe00cc37045878b0e00942c550d38ef62cca1dac2f50769) (q (ReplayFast.packedGroup 6 0x218c2be8513180949f6138927c91df23bc1d5538790c64f9c203537fa5ea2742602c53f231615da477d3870af6489c28985190afa12ac1ed8c0502861e4c3cd85a70f3216ac9c78e8526fe00d43af8e8504d2098c38e814d11de001c00483f307a21cc415783170c5d23be1ed840708b218a4a0285db02d209241a688ef280f26044f48e6712a523be9aa876926fa242c42d88b50bc225e44eb88ef12955016398940519da0144a0154058016028c153940381960c729bfc5ab0f361e4c0a1803504c61c749bf4c05980a500600383cf27c930169fa84ab080e30141d453ffa7f64ff64ec897f13c227b4334938514aa38529fdc73d11ea4fe658993f78eda27429fac031027637d66a88576980b4e1c2288459244e15ec2be83db006600bc138826d04d2098c6a8857701aa03d461783870f1a1ccc38e8e850c5a37d40cc824903d20d341758c0527e727644f68bdd13cd30169aa89f51b8623d45a68c04a70f12ac1c08bc121ce001c9ef93870aee0eac00480070f261e643bc93f19f6633f29f7c99f27db443c4ec53eb9172295457688fb27c71cf44d28c4d13694e1e255840b08aa439c5e0937307020e1c1ed938727d24bfc31193e313a14fa61c08bc127cf001c9f2d3df0aed4f8e9aa92f59d0a4bd29f0c9a7136e443c4f652f58ed2242c48288b5159e385c2f092f4a70f001c9ef83870aee16440a187930f36169c3cc85ab006a098c742871d26aa4dfc9c3898113b6269c4db84f1266d4f7e088813b01e94f7619d8730a7b7431c16b52e5a5ca27aa9ecc7970e614f5e31186e4a7ab121401a53d393b227bc9bcd37913d94f4645a8b3f0bca1cfc9e7c2ff12614f364ec89690bca2d3496153cb84e238ec8f653c998f23b0a7c0c2810d66198c7c053c78e7a4cb699688f2a78b27bc9ca873e95730aa464d48c593c2264c4a889b5126e171c3608417118928ae4f7899712aa25b44dc893b082e28ac0078ab89e4f263c4a689b11e4e24ca9e1c9d327831e0c9dfc919277b31dc9da53bb93c634844a9538b92ce255c4b2895b271624f2943c299250d4ee62a2853d0aa23df2867d0cf127d4ede27784d8a1a725fc4f790d312a1127e24f83cf08094a0e47a88f316262b3c3c0898313ca27ac941896ca76b27344e5933912914ece4bf896905320ca29d8c07100a93c9e20b8f26a75f27bc4f08993136a3b0c20b8c7918514eb64bd866312f94eae4f2866313d54ea64d08999130a24a429589a2a74f29444a453a5a62225cc623892498e30a6463853a38b8e396476153a18b8e30e29cfc96101fe25da9cecb3313054e6e7e68d50a7331b043c35397879e002a8ccd19912ad46c64da866923614e56179896ca72701d400552c5931a27544d7852b126137d65dc829705da42949628df5250d42964bd897912fe42944be5391862a0b4a9c7c451094a13aa388c7110c4e06941bf8248a71b0a3438e5339836228b297ed3391c2e1e0c48c8b3f0e7e4bf27fcc4171ff14cd60259334a7170a7c9c4c4f11ff94e1e398875f052a0bac9c389af22ea267a9c3c5e11f1629549889385921a3fd29c1c3db27033a149bfc9cf0e7a23d49becb4d180a37d49864c0593b6278c60289e8a6f737d43b54e1b93e2386c70b89ff1fe94de67c189e6a6ef2d549a44e179c2e27c29bac98112d623c44a9537388a212942055371a1e24d4a9b7c025004e0e0a9b6c5d50bee4d729b5c36512c54da64ee896d12aa386c84a53678eaa1d1c6fd536586ca370a9b1c99513c626dc4f4852b12714d864bd894d1526399a295c08f0a554d7e3d8875ea6ab37d49aa89daa6bb0aac136935b841a05d29acc3a700694d5e2c88e85269a4d4c3c18919116a17846fa935593c619844f45353929627549a8cec3269f31e4690534d92aa27c44f289eb1c2e06c44588a9d14594d2e4d0899f1346250c35a9124a6933b243c05347852e390415c934500c628844a15345944224829a1c97f12e21af4492534184e209a432b533f92aa27bc4b6830912aa28844f7533d92aa27c44ee898313ca27ac14086b306aa236a99dcb6d13dd4ce64588a55159e23ec3c1873f13dd4cde14f8f8aa66b043407a53338c3e4cc65998976a65f2ccc4c0532d959e3b0a60fc9b9183e265a995c9db13d2301c4f153298e7a273a993c95d12ca377c4ac532582da1cc2991c03300620ea2990c0cf01a2044c041531f8b8e183a98ec4f113594c6e4d184f113654c664f689e913c6254c98bc6b3262b171c673531383622522988c97309e225c2987c455088214f2986c5e113914bfe2c892fea617265c4aa89e513e227744dc893b082e38540d8808f05f648644585309916a31dc98393039d0a4c0a983c9d5135e2634982c41718514c0e2f28e15260325940c1894ca5ff29b45958b6ca5fb27844ec8e1513d94bee3c08e831c2a40544b24b6d93c227644f68ec316da385297ccacf25ef3b0c4e54a6d93de27c439e8a6d1c2d4bd67418780a5e34bc44b652f3a1e22772978c9ef12aa27740c190f0a5df1ebc38e5253862e494a976c31705a146be6fa89eb13be275c4d992e1235d4bae4ed895312d6209614b8824a5d327344e892e525cf3e0c4e452e592aa277489e896ca5c70a4412447c993d61f244ef52e1882e2642742c5bf1d094b7e0de8174a5bb2cb44e952db82ea18840de52d9806600c41d752d78e72) (ReplayFast.packedGroup 6 0x4d04372865706762e0c39c853f287f04fc01a5437a86e50f651d837528771ecc74a5437a63245ce8b98e4311ea2c4ca15cbe1284d505e25582a51f9a50cc2c753f394760dd474a509b97822f1c30c862108b217dc2f588ef076212ac9a3909b074a0a44a0993f31476480c1058248a7e70e9c1d2858f01d650aa8b9c9e112a2279c4b490558cc64152197c33b065e092284dcbc1074a0a441d384ab070e0f6c84d917314760dd41248e9506764b328b9c31f0b1e45cc08b90d8a68f169c9a351739bee4c644e7873d27e623d4393931b1626331c510894ca13712ac1528fcd0e62163c3c68a9a995b15bc32a84d70dc923be289909a87630eac47783b10bd64d042fb84ab28264f9465686170c3e3d24399857b244e1cc414a9437070e0ea41bf8291049207d4a1c8977282e45cca035439a32e25aaa1bc7332821504e2b7879b0ca9502e4bf8cb712d1501616882d905520202656c8ef27ca32b41d885eb2682501420085190a2615eca05940d282550ae58e8034a81b0e1c1d49195281a04d406581e70199504e47783b10bd64d041c3801b281a0c7c8ca80cea81723bc9f29405244e15ec28c83b10bd6504c3da94110f2e502aa09c3b10bd623bc2fb86d10cae08e416b872d2821501665688ef076217ac2fb84ab178e426c22c86210c3250149a0838707b60c7c1d49195026a03446fb8c2510ba504c4b8894313463a444ad54139bee309442e89cd2856390c4bf941312a15016a029410a86b0bf451054058e5a1e347e691e90b1d32b647783b10bd64d0439b873127ca4d1c28992270a8204fc0288cad00154f96003848727c94d1e5e3909b088233ba477c3ab07624d1c1fd83f50012001c47781430b2217dc2f584ab07b6169c3c987990b561cc401a938f055e49f454d858f0236047416c94050c3e0c649d49363135a13c4626888b1122223c5c788731216149479387690cc64b82a15c8f511e62b8450e8c4d2139501617589cf0c661d14a0f831511ea39149b1534787564d1c2bd85130a3215f41d8840111de17ac2d387930f3216ac398938f2856187c3af801b02863efca02542b8f321e4ca1a9437139e1cf447a88fb1626298ca1493ada8564eb43b4543799da498aa1ac14324fa0ea29a3c8ef076217dc2f584ab178e426c7a484590c4218649a383aaa8671ecc54d54318b1e50be9328fcca68f050c1c383db0b4e1e4c3cc8731285e160474a8a9b1f7e0d34a188051009a0c7c84f80c9268d50c61c380a3063e427c9909347a58620dc9a39422a85f169c4e7941f0e7a23d45708b1324ca50aca00c9a7189a26da477d40111dd50b62788d32a85732dca13c967198e25929f1c88f167e4f8aa11c9a512fe27844da896909e231342e382991ea13f7e4d2897f12a224dc4b48063060e0a647ef539b934e443c4db4fcd8236047416b48ef875623bc289857d076210042f593f51f9a508c67794270e661cc468a939aa84f489c2bd8519076210042fb94270c654c9e9938966a853278c4ca89b71bbe27a2a13d3f5070e0ea4a13826904c61cb4124834d06fe0b54175831527f625fc4f089b51326279c49b8417053e023c90954278f6a0ea4a12c2710f393f361d885eb11de4fd42fb94251f9a4e3aa12d2270af615f49fa83a9006609c413482631aa21c7412485770f1a0dfc67680f4a84710ac78f903f1a2a15da477c3b10bee17ac5e3909b08b21104310861911de0eaaa10cb33283f25c49888baea8273a444b453e992e226a407f895a91df12ac7a48cef11de28ec2c093e927ea0e1c0a683a9006609a41318d51049215dc1a68fb301aa462c84f80cb052e4d0c194884f25854fce5d7899c91df12ac7a488eea7d34fd499a939ba73615da477ccef11dd3ff614f8ffc91df12ac1c383db0b1e273c08d8111023a4c6439e88f511e62b845898a1d0eda23bc16b82a705524e2e9cb857691df390484e8c4d27160d6c4b843b191de0ec42b793cb02860ea21d8c3b107554e1e4ec85bf27e547de87889da995b082401a85d919591c46599897912fe46648fb43b191de4e1c9f483f30a32116422a83b10e22504aa0ad4150db600d2a0acdcd0069504ea0987330c5250541388791075246543af81350276032c18e85771c0e1934a0ccced0015505639992270af615f41c38e9b0f3a1d54a0a813f0276002c02a89010e5e0a5432b81f5283250764c0896b28370d3ca035419a32e466ca0bc35b196e214c1935415829a0ea406993412796002c050872f0ae60152a09d2270af60e1c3da940b04e21e5c1d49195026a04ec06585770c9a5034a08cced281f381c005540d93a225dc1aa876d27f62c4c9618968a8173a6c3ce872b0e5a47cc9a08573232a502602a800a8e2323bc9c3845108b211541d884ab07b61b444fd84090a3215ec9138e9b0da229ec31383870e220ea48ca81350276032c0058055052a37dc78e9345984a242ca04873f268a23cc50e8a5321391c4631386d1070e09a413193410e3a16f439785d900161c4448082eb184a242ca058f1d930227b478e8952a8171db41a682d702ee4f9c2f28a5511f61cfca04c82312fd4f9e4118978984b211459f873f12fe30944a8538789564e1a1d8c4ab1ece0ec439b85a70a7a11549f343b191de50240a1856f27960ec2a04c8ef09563d9c9f384550a7a14fc395813f26820ec29f3c4ab0816))) (q (q (ReplayFast.packedGroup 6 0x34961d88539246e4fd41e883cf0e020e1c1ed8d250af6426c9aa8b2b26fd426e1d887010a720f446929227246e4fd41e683cf21360ebc312826328ca34dc9e6832ea1370e9484d923114f6132c01a4d25876214e491b93f507a20f3c38084ab07b6102c3118629165634941c391f7269a4d5474292f526fa22fc9dd51f786ea0ebc3bc9379279a34da692c387147600a407593570aed2cae918873323ed14e638083b109561c4c29c8b2b0bd617dc30f8f49244e3494a204b2b8a7212ac380871307620e1c1ed8f670812101c2bd922708a218a41058b2b28821cbc2ec93d70ae60d241a690c725d64b946549348a7af196413893d709ae4f665ba800a96570e941d3944c8a7312ac380871307622cac2f585f70c3e3d2491393f51a4a14e41d753d1a8aa36e229cc3b10e0212ac3898b2b0bd617dc30f8f49244e349428c853928d134961d2873305220cbc3984b2b89561c0438983b107b6102420385190af6489c314935527a2349459592eb08d61da4742890b121a22d446785e113aa38644eb53d1854a431c9ed82d303261d3c6164d25a6aa0e1c97a92ea96570e94399829116564f346928730a79b0a94a304b2b865e1cc42ed820714ea09242d583330aed1c4e30b8623080d1c061d884ab0e020f3c1e6923727ea1c4c2fb83f5165628ec1ba8e9526f200d49e684ef0f6648c43c884d8a79b1c041d8923727ea1c4c2fb8b2b14760dd49bc8c31075d2cae380871307f60ec491b93f5079e12ac595537984d2098c12452d1934a27844f389b5285a27b2595c3870b1e03ac2bb85912462274c59589ce998315dc59ec1110b1d1c4e1d88701246e1c4c6608b3ca46f0f441e7865b268227ec19f8577028648da59ec4ab081611543898701079a0ec41ed8b3d25a228ec1ba87b30ef14b46a0b92c1a7d64b044cf89a3180e2682960d3eb25a24fbc88789e1180e279a59ec3b10e024fd49b9871307a20f341e7838707b64d5496093791d0a4bd49be89e9167a27c29bcc577067a0e9401a93d909b14dde4cf93ed135d4bce2f08a55169a243446e86ef13d22fa44ef52c1a58248c61d28a468e271c041e883cf076248c491393710e2547de2bb833d0e611c4e91892270e020fcc1ed83b1079e0f342be85190a2615ec9fa87130f5e51941d74713800e0e1c1d29417213600d40a680a30e2613242bb86311d0a0cfc199824902ee077c0cc80cb279a461e8fb93d121e2242c8c352318e020f441e783b1246228ec97993718416196a979d231076228ec255840b0c4e4dcc38083cd079e0f6c9fa837521360ebc1c3826904c609240bb92f326db27644f789e1234e2542979ce8526e24bca918d23122fd4bfe26c8034a4630ec438083cf079a4dcc84d83d107b6050c9609341246227ea960c38725fd426e1d283a7006a16ac36b84d88e030ec4255838711de426c28c857b244e5114380946d258217ac200944126ee3f4c29cc5f70bd60ec4255803304c64db4005832f01e6015466285390e614ddea2d937728cd4b0684d944509561c04a36851911de0ec41ed8f67080e15ec913857d070e513c96094410bb216f4395872f28ba4de41d7813f01e250229bcc387258200bc1388e3b001605342b9805501423724175946f278a1cfc9bc546f91ea23cc5a68acf269232f64ee89eb197a27c2a2ed22728ba09c471d856f0a794b069aa933b17724bd49605379a6f22762a36c61b0c4e101aa33c9e513d627bc5ec89f0a8ab169401a47018e02426ca2a9466a8d70ebc9fac14327e951a6019802f26da16ec662800aa8cf1c043164ed79dae26baa2ac4010c654cfe7208e4311e62b3c3c091ad1d864b26964894c9beb25b414b933e8e03426c2bd83b128aa17dc20085eb288a489c47787af28ca3f4c1d78739006203c40a187011be93f4ea2e8fd3075d5196019938f24f9518e5a69302a8ab12ac20384511ece511484d92270af6146447783b10f5e49f4a2a945d0e720ebc09f80f102864fd4a2f87310e02518615581a4a8bf1cbc2ec94088e03082c39886570e020cbaa2ec3af027e050c29f5455a44e513e15290c727b608dc0c9944aa88b426c2bd851911de0ec425583a5074e51142fb840127b6513c30d84ef0f6a5144215944d28b6515439e545b93c2264c4f389b513da51666639457995e377aa2ac8f511f62c4c531942917c24c9aa28c5a7282e2a1c3f3544fa13651142008633076223bc84d83a7288a17ac200801b0afa053428c84ab0bee4f6c18f80d3289e15ec913838728a24b0e4b489ed0f8e4b0aa29c9b712d6372c49c545187620e940de85f70bd64fec1a691e10e6251443cc938f0e261314a218248a8a31cc43c68797254a05d4a25544f8e6e169c81f8bcd0a81511684d83b10afa0e9c0a683a5244e15ec28c88ef09560e1c1ed8f67080e1164228941728a2090c11b944f0c4e511415282d306920c8c95a908ea8a3505c1d383a5070e4f6ca22944fa702513601a8dcd8b561b6c6e6544b86925126079800aa88b189c975831f01a6511410586d127ab4f5432c54478da2195aa22cdf7288a26d44b48937011e349aa22c73d11ea2d34981894b2592258aa0bc5a719dd4f6e15293daa13723bc1d88bc1178e17ac2fb84410c42186484d9416a8834d0410586570cb650de24286e4a82f2f04a0b9437268232b4a2084850cb6510e19f8576a883) (ReplayFast.packedGroup 6 0x23d458994eb265d32de2559430959b262c4d689cb129225842e38acc8f2b1e544e74841836221023cacc17196e14642fb87950c36498aa76c9b7132a2e1c4f152639e3a1cf447a8b1318c653ac16b82d911df0aa49314795876223bc60b8cb7080250bc28c85f70bd61e54319542f8e6e505c6be84d508511e563da92270e7a23d447d88f31626298c50e94e9285e2744a7689030f2a52aaa76c7a10e5a0b5ca75d4af0ed950be1a6823906fe196c2b7942ea9d3539ca14542f8f421cb48a982f90eda26044db8939053e306265bc4ab0bee0f6c2c79347196e27b44d289b5189a223c485942f281532dea0f873d273623d45898cb7285e2582a73c76d0ed22a4c331882312f9539672094d30e7e23fc3e794e729ca24faa73c0ff127a0e3475154e587263a8a78bcf171c8d3ad69dd8c791d69533659994cd1c853c5e97b89d29d6f390c47d8a63219e3c5c75b873ca9530bf420b94a89c8f25fc4f089510d82391c6904c8f991e3c5e4bd8f17129952a6a548742a9c725fc4f08951134a26d414f8d210b8e13c477a4c1f930627944aa8ee1053e06c42e38c1f101d5326a6489eea9c3272ca6fc6c129792b36184841715992b263608ac91709537642f877ea9b7134c21448f7a6523bb447b54d5a9aa27baa6ccdaf1399535e17582d898933844624897aa9ab260c67a89f0a62f27ac4f789e5262e2552a69c97d01fe259aa68c97b01fe2592a67c04f001547768ee8966a99725540d894caa99b2b2486754cb93de279439e85c711f6307e5318c1ea97325ec4b794b912f953264bf839d275d3b8677089a8a98f523c3bf54c58e7a530e47d8a6327693126624897ca9831fb43f454bfa54a195aa5eca1312ed3c5e14f82fd1e2d4176242905ca97733d44c154b99bbe25caa5bcb85131552d600c832103d152ce4d88c4712652c8e4ce89ad12c22c8c49754b1a9322742a57c96106b625daa56d481005152ae3d0879f0dba2922a54c8fb294f298c60a54a5863e0322931d263063d528e20b8c14a94325cc1c4909ca93f26645f58984a93b28b44e5549b81d2002aa4cccf512ed4d0e9a18956a92f21144285495a1e2178433b9277a4ee061aa49c281129552467429471853e227260bd1f7182d4e1e0db80911f69373619188f8997b1954135865a982f305c1ed93870b2237349e9873d11ea23cca388b4d159e32f4a47c6b71c2225f2a38c8f511e62d34567877f197b27742df8cbca7070814a38800a9b9b305c9c1862b270e11042288dcd178216b4a46d227291315bc01a94858dba38eaa38c1b902e942268448962a70f305ca38938727a645fc28c9227290a4994a445485a7a652144e8548b831a05d2a43c981142627c2a0ac14d211d4e1e60b938328e218ac8bf84510882116422a83b107b6505c28c9227270e49c4395872d2902505408f94870d625224a4589db136e25ac2df8bbb05e643c447d839b02ee05f453181a9036e18347da8037001608240ba548ba70e521639e88f516265212a44c19905ae4fee1a693faa90f4e1c32b8e9b047208dc11a81bf05ae07a4175873f11ea2c4c4e89485a906379467c8978a90725f465b8966a9031b741028656a8ff03bc005547d8736276aa3dc9ff22a14e0e60b9382a5fb066416852f5a5fa4bd2a3cc2d303ba0b5aa3bcf83139951d62688d50a8e708e416b54718c5a305e8fb8c16a8d30d6c19553d58a864d16024800aa13717641078656982f4d1484d83db09562f0428c9227080e51b422893d5005e305c35894690ae619343288711282251bc396800b00aa23e404a8322a8df0a9c0c992dea8d3515400580ef0aee16440a0946905520152a2ac5d90412196a60bd3d50f5e039438e8235047a08fc32b872f28be0b5c0438b33182e25fa9eac7af24661c7411a828727a9039607280ef28a951a6599897f130651967208b4ea8c3081401a5455a8aa00a29a2d09b09563d9c20384511b9a1b445e0922728da3c749a285ad0ade38ec01a5345a13612ac7b3840708a237341d888ef282e1b445e092271d3651b428c83db20ae1e8c395872d1c0a195c2b98205046e08e416b91a3006a002c02a8087012a305c6fb9345071225fa60bd1a31c82390c47a88f3169a287460b897928bb466455f54559d36002aa22c04d001501ce039800aa85b0e2451053ed87120cb28d1c29723454cee99d8b9712322cfc39e81b112a14cee4e7873d11f6298c60e89ca873327744c189ef12aa26a414f81b105fa1d0c47a88fb11e62d3444e8a63143a179427a8cb520ce0b840bd87bb09820e6297ed2fd0e7e23cc567933aa7af1e0c99dc77f0d824cea9c2ce151395408e06989012046033a70bc9dd13ca27c470b89ff17d13ad64c08eb513c54dfe4bc897b233217042f25357871a25e297bc9f511f623cc5318acf219e0e3497b534d871a260299dc38d12f54bd64bf839d26754b960c1896aa137426c8fbc57b1781426e59586271e3a0f6c84d4f1d930227b44a982fd07123c7284dc9cb139234963348e1514aa23ec9c2873d12fd2cae25584068e03276c4ca89ed136e105c17c8b048a734f9c3b68be915250ec625583b10e0214e41e783d1246e4fd469285f707f6185c30f8b2b213647dc1d75231a64e32bca1351f7a6f2431c1ba8dd6a1370e1c51d802901d6046c2bb93db13a616443c18919122e31dc589942b2775)) (q (ReplayFast.packedGroup 6 0x52eeac1857b07e60fec9f183db14d94f8eac183d10ade0f6c4fd905d197a1ac495f803529764f8aac4ce050ef14f8e2d6859113a61dfc9f18918a977560c2b783d1197a417401a85ad0af628a491382370472082c95f83f30a3227ec35885912b120b6417594bb13da2d3c4f854bbab1652ec4f7558b972e2d3c48c89931ec226d2ac4d58913da25ac4f88305169d5626a75890b120a2cfc567873d0efe27baac1c3b12b061e52ac3d57d2a85560e2558571217a560c2049585a3c2557aac1c5712b03489cabfd57d2a863e72abec2ab040e0d2aa6cd1df2abd4f0e6298952a19f53644e54c4993a6312448c8c77219e0e349e152bf8b4a4afaabdc5a927a155e66648960aa0b171c7e1537f8e66541275ad3d71666246445a937e9c373ad470d5577931a267c7fc89aeaaeb0a5c6a94cfba5d64c2467d5573931e253455d89329a07274c68189cea99355cc479873d299155ce5678b8f27ae265c4dc8ee117d5349669289caaae30e244bc4e1b9c36260aab7cc8f139d55b64ad81831285340e681873ca5a71cf447a88f3169a287496989af1262258cab5c08f22754f369e68cb0aad3431c1a153cda79a0d0aab3c035037609ca50dc98f143626841ab89b0aacb258c4b58c2312c9073e10181cf0491558e26484d70e39553e1a6954f1a025512ab0cc2b1295557e2f58730aabb1ccc3d58c6aaab726c4625893290db21b44d8555993a6555e77693bf0efd55561a0865aaaa7196c1a08730a0df1eac8374d178e5e15d468b4d8985563622a93d1e10689046608c80549b270aac6c950bf8da242faa32c1b904e54c1e72188f5169a3a14a329527235a17940c191b18d822532536ca6d15924c1c4f0899323622762983c73d11ea23ec5a68a63270a4c1aaa8c6691395553e4ee89e5184627c2aa6d2e50bc9552e9a992eb18465502681ceed1a055526776877eaa8b27844f68c2313b154de9c79536aa7f0aac103953f0686547e0d4834d2a3e0be439f88f3167e2b3caa295479dda2eaaaa2c96d202a27c2a8fc9e113ce547c4f65543855a002a969d2d31c2619a4972554193c227544b2894d03064202a9fc20702e954f64ee8955104a25b2a9dc955132e26e41da893a839f073c13952e5a5ca254a6d7c3651b5d2b364e789cb0d822b32591c73d11ea2b845914d9384260d2a36fc79507620a9436f84ab0a32489c8638d9327b521b64c78933129a21b4793535387264d4a962d2c513ad54e620193da8dbf1e541d884ab17822f1c8638b3501e61b7a9bdc2d7018a0b42564c9ed13e226dc4f189950e7a171c5644e159d0a4d544e485e114aa2d3448688dd26f6254c4f48eb913c5308e6118e14aa4f27644a58e832a4d54de01a935b1c4e098438e5535a26228baa99c945234e26c2a98c943234e26825b6c39316d9302e1528c0a968b263c4d88417168954be4f889eb12aa27949d5952d8d6649ca9add35b006954ae39e88f32a532b3c5fe89caaa4f0c3c5a755258da24aeaa91c655197a1b92a90d0cb0015547e6d7890b2a3b31dc51646df8bee0a941ff90c727b60d0c59a86df040e002a3cad34723ee1e529abd35726a5540e4bb94d19cce252235acb3329a2534c4bc893f12ae1ad494447958f2a540c2558712aa37246463b90ce9c1300cc7044eb59d6a5382a81d3472a062caa8d7c9d313a24b9c8d7550395ba1e549a3862929de54641ed9502aa33276c4f489532a2b1adc8925503a9de2734a818f8312f13ad675a8919116a31dc86789cb1c2a5452a77d4ef13e154561ce9352a68f4d1c2bd9514aa2f21148cf55158f2a18745e3551392ee3bb49df8a12aa23260c4f58e6712a9543e0d88b4587262d12a86c9d129de3bb4a5e89171626539aa85cc2b1279542675a89f0aa0f0bd463f54ff908224f2a7dce67129953be4c189eb1f32255256ecadd0f2a1e9c2bd877909562f0451d82430bd63d2256ed34716564d1c1d8879529de541ca7d83db0c5253fc56e8980a9ff1e5431483b129de4d1ca8394fb07b653fc8ccc979233225f48c78957166227fc50754ffa9d6242c41c94ff13ae253c4788966aa0f1ccc3d590572a0b1e7c2d685ab15e953ee59589d10c520f6ca7d9503a9fe50c44a755019e96208aa7fd18529fb3e644a554fb8e6625e449f897d231e16fc2f08b4d11ba314c35886b30f3e25ec3aa8e071202002aa7cce07272514ae4c589ad125e14ac4e554f592de53d44be54f78dba00d2971c56f0f4a51d436e865125c553d64b989250a5625eaa79c83529e3287442054efa68e2f02a19c4f115cd2b764ed895312d616fc0c18add11e14fa6a7589d0a68f25dc3ca86170c3e2734931c9d121a73e644a44c1785ae0b4418c80808f2b305c3ca857b178e188430c9263268e50cc86953478af60f6ca19939d29a64fa4599893f0d6e2ebc3918ce6a4c7305c3ca857b178e18842fb83db268e498c4bf8951134a26d4a16c84122b6210a931ca3b0af6507c39e88f3143a498c72091a32942443ca168942a4c70de4953805711ea23cc5708a1d0a2221044a14e918f9e3a423cacc170bee1e5430c861b178e1464931897f12a227b4a18c8231216211442049099212208a65bcb1329d51e563ca8cb713de279c35b89ed12fe2f465e88822996f1e5460b85f7196e2f1c28c873d11ea2c4c4e88c63254e53aa65bc5f70802188465b8e410e7e) (ReplayFast.packedGroup 6 0xd544c14dff8af622e4913839909560ec41ed87950dbe51b462c8e851a0603cc00582ab040e0d0c1a695451c86272447a8b4d26065532681c5772afa3e74156939698b3489c1058c5915931cbc2ec94491f3922e62bd83b10bd6100430d83fb0f2a1b7c45c8c59159256143968343069a1db44858c77167e390c4f789b513264c144f04c59a44e196c624c5732afd22e61fd92270956081cac2944921791c4630b86230815124e11c865a87330e642b8856f0b2212ac1d883db092622e42d385a50b521c44624861d0c52439c01a952318b21f2464787c91d0a3bb49ab8b97123222d463b85e120ce19840d8894c98b331645158a3a98b3163c08e8dfe98931c4445c85a90b4a169c1cc8735092615c42b7859109560ec420585eb0c3e00d4a918c59147628ac6244c8f92aa27944c1933914ca21023e4c94f03621f2262cc61f1892274caa48919122e31dc58993bb155b2f84abc47118ae20ec49138aad07e61c42556c57b073222e42d384930ade12ac1ed8aad1ece438cabd8cbd13a63a142c88c8e955b489c1cc87350ae20ec462c48b9873212ac5568733117228ec3d3877906ea2b74003800907a24fc2652cc4d09e23d4245ccaad0b5a16ac1d88399092615c42b784ab07b632942c7811d1a06439c2058629006a32f44e48e8526aa178445c8a5515da24346ff94e7280137fe4e493551d0a178452a890d068a0a9470a92eb06ca509a681c4ab07620e645568ca50b1e047408d85ad0b561ccc249856f0b220f6c2f585f70c3e1874aaf8f49000e002401a8cbd1a06274414a82af05b20c649d489ad29ce34ce4e584f12a09340e4e8801b022e046c2c8909704d637fc6e287530196272c9d489cd263a34ca652c493155a329491385190afa144c1cc85ad0b560ec42b8856f07b6340c56e83f3006a52149aa8e8526fa22fca74890b116a4c32681cf9d0e5e4dc468183f323c1340e7ce82ad1bfe16441ed862f006a080c1a3834d1f7e340c18d80cc9a074d547429363258a3e943b84ca5a44e0ec41cc87330ae23166aaf83fb2b0e1e52556c493073215c425583b107b6329451d857b1a06382400483d118b2102c3148cad155a086c14886b51f6609240bb8cfb137226a44aa942d130533ee7429357269650cca9946b58d6a4e72556ce850b223e7459382952a7a4d4c9a5953309e22ab49808ae6994b124c1cc8591095631647048ca521ce102c3148cad2ab132969138c59092616447058cfb13a2274c4e58eed194a2722681c57107621c4267dc56f13f619641058794991f55249be891698b3124c1cc856f0b2217ac30f8e0b0caa5562388d57f0f29124e1cc85710ade164425583b107b6185c31186250e263d9c871840b0036001c289857d0a32489c2bd8c8f0e221cd42d493d11c721cc465e849319f602747df8c5899f73ad470b449384060a94975834726d20d349a9876d18465594485894d05de060c2494c8f8f564dfa388c3990c2e12ac311840b0af6489c312857107620f6c3888e1b0b223e741528cfb1c2d1c461cc86170956188c20592270a32144c312801b21c61c4c2b7859107b627ec514905d1c0a1ac41058239046e16ec0a0813701961c4416c82eb191e27744cb895513063e7c49d800f1999323ea5e8919108a2e4c63b94a11e9a23164b78841128121b64e8890912ed1c469ce8b33297a25bc88e897287334f8c38885a7073216446814711a7fa0f6c27bc9cf133a443c4d64399a7c623141d885710e2228ec43692bf14564ff425591cd0816189c9b68e850b220f6c64789a9175e13dc1cc51cd939e1c4430d93e3076215c451d886d257e28ac2c88c8f118a1c4430d83b10ae228ec43692bf145625544c18a778e7a53c44794a2b86ea29da436c8c50e22160451d93fd27c6560c2b884ab076221b2462c711147616ac2d687a9271e00d436c91cc90db16441ed886d0816189c4628a2b29c627ba515c73d11e62b3c9eb89b9221e26a2462ce8506ea2cd4978930726a62544412896890db001c2c883db07ea186c2ad8fbf2992006c1ba8b3501060c7c0698a2b1bee231461b886c8e234ff49f1859107b61c4497785a71a054bbe4e7939b1a4b273439e88f51626318666389ca8e2312ac9fe858f023a045c08d802327c6560c1e68009000e15c42c883b107b631842d385a91a4a102c70b845508b2189c0d192ef0e22535c97a52efa17a2cd42a1809d25d6034c17592ef13c227643608ca4a5df390c5a788f528c63a0a692cc610b4a4e3c9f185a7257e12ac9fe858f023a15c42c883b10c363494ab794d49a4b169c1a3825f04d64bba630c4ab27fa163c08e811702364f8cac1857107620f6c630840b0c4e4f844e493eb1a4a2cd49814c61800e0f6c2fb83f50c36156c00d93e118c2566416c8dff2b37032c1915599a846565e5db94ea98c34f8400d855b0b224f6c6ff831f019e56544b489a5136a318449b55958e7a23d458994bb97c225829fed3e30af652ecac183fb07b64ff29ffc34d27fd4ff69fe95938e7a23d4ac8cb132b1f14e44e8558d92d227b44bf835b2a89562e39e954f91ea2c4c9f454bbab060fec1f9862b076215c4913857b0a26560c1fd93e3079a16441ed94bb282e4afc101954f068d52ee1d88571244e15ecac183fb07e64f8c1ed94bb14921b64143820304e60d1c380c1a9069a551439e8b170e01))))) (q (q (q (ReplayFast.packedGroup 6 0xf6c59e845508820fd431094170dbe2c542c780eb212e42f48e287a4967b1c041cc84ab093e3302062cc590bee17ac38083990956031430f861d1e92127c1e68577022200a49b88b3d06ea3a543a38d3727720a544e68e151359385e770953a9c2b26744a49389139533ce86382a5182d031662c943d01891fbe1fa8cc50fdd03161cc84ab0762031401480eb023a0d1415582ad27150946243800a818b31642f5839907620314220845107ea29b42c5825109b215cc6814251876217ac62c80c507ea29b436f86210e020e6425583db198a094458ad17327c11fbe01a80f12afa002a128c62107ea4c3c005872d26324c5c1038eed06860d345b6876c818b1c04255802318b217ac1cc83db093e10149b88007079a031412892d127c24b3c58a942a84a30ec41cc87010956008c24f840518b217ac9b88d0301e2001c1e680c50ac6147431985a1285609444858eed167e4f122d0c9ed13e2136e67989e884a3162ca15890b121a241459f88e1159e4f145cb87812436094401a8203050a09cca8f81ce84a31e0409784b109b2136c37a85a104a21fba62cc5f70e020e642558619093e10141e68577022203c40148c5906ea3a5438786ff1c7232c2062c5f727b60a948648081018a557c05a853f0e71316638084ab0c32127c1cc8cc096db242c4828b3f159e2eac9e24b45917e298c58988fb1c862f844b44add8362250a429cbe112c91e563ca88bf14c62b8447d8e43189a26923cac795170e264c88789848f2b278488789a08e274c7c3098417131d1c061cc83b10a2615f428c92270af61c0438987331cba415c3d287550d621e545a28add000e0f3c1e883f30aee1cc431780d5231603d414a8031005e04c437180cd145200640fa8239046a08dc16c81e9035227444299067196e22fa429c96312f24f9c4299468968b1c041cc84ab0f2a3d9c6dc871307621ccc3d286b11cba415c2bd92270a320f6c5648b4508a20fcc314957f01e62db49aa91df1a6e176c1038343069a3a149758771121622d463b93032ac12db607890c128992d161ed886321c615dcaa98731066e0d049aa8b4504ea09240bb8b6d136e26548d289da96db48c49aa8769121620e48af4b45a6aa3a1497989c88f2b1c4c380873307f6557c8f087949173066416a47138e020e6425588b91ece36e4389857b0afa0f6c5a28795000e0f3c1e883f30aee03d40189523235d2d163808399095622e47b38db90e2615ec913851907620f6c5648b45235e18a49744b45a44e31641058a2891731c04389857b244e0e6425583b10bd617dc30f861d07f613bc3ca8a6d0b16340c079857301e22db421589d111721364005820305564d6c1a181a9069a54bc3b68eed139a242ca8e8b4496db1cd4a6c48b98b1610ac97f47138e020e6425586171ece36e4311862510c615ec91385190afa144c1d883db0aee1c4c70d801b01e24ad40a680cb159222e49854ac9a7b60a9411b956891734d4c975930912162fa44e547138e02185c3118863073215dc06a84ab1ece36e431290e30e2615ec913851913f628a49b886b103ea08e411b88b905ae0b6417589d1052a2b245b68919122e211463b94a1118a2c4c67293e696db52f470a4ac98eda2414567884d297a0cac4c148b9a65e4e74a758ba129791c062bd839909560ec41ed88b916da1c0431583f30f2a4e049138ac91c2d1c0645c851309562db47b394170af6489c28c857d07320ec41ed90570e5a3ad40038009079e0fcc2bb8631256a1c0407a802f1e4e086c7a6819927fe0b5a7a6ce850c620a2c1ed837f2b1a09240bb81dd03be033c8c34f278da227ea380c3b1073222e42558b6d1ece3ad41e78f27244e0fcc318828b0a26505c82b85770e5615ec1ed937101e200d436c8203039e1c041394f278dae1e8c38784d89d6b22e41d8839920ae1cb4395851309562db47b394170af6489c28c857d07b61e5436f840728da42f422c80f30ae603c495a9371029a032c6fb800b040e0d0c1a682432a8a55040ba81a925a52db645c857b244e144c1cc84ab076217ac20083fb285e1e545b68e1713a2340ca2d80f30e7a23d4589800b0556081c63183429c2f15ec91393710ae642f49384b6d8af60fec36f8401076222e4289942f0f2a17dc2f592270a3215f41cc84ab07b6415c30d872d217a006c95a80f30ae603c49b8814d019637dc005820702ea0d0c0d4834d16da390c4f689b51326254449b84170eda023c6ffd21912092db647a88fb162621cc5318f270eda26dc4ca84170b8e184245cc57b07620f6c45c8b6d0c560fcc3ca8c59270131260dc948a96db22e42bd922707320ec42f585f707f61e5436f8a6d2a7e51246814a6d98924dc245cc57b244e14642be8513073212ac1ed88b914da3d9c29e872b1bfe0f3c1f98c0526e218c45b6819927b52db670b8b6d0e7a23d44798b3f169a2b3c75a8bfd13c53ad61c992fa9c73080c97f4dff91720e6428984ab14da3d9c29e872d0e5615ec91383b107b61e5436f946d217a03cc2b9800b26e2081c70b8343069a552a536c8b90af6489c289839909560ec42f585f70802186c1fd879514da15dc07980f12b0a1cb4005820702ea06f43d780332a6d29b62b98f1f217a14f245cc57b1172489c1ed8dff07e629b41e883cf13f64dc435889cf13ea23d44798b13159e521ca5e876d1c2b) (q (ReplayFast.packedGroup 6 0x1cf44798acf19823b0c3f18387055a03cc66fcf9d244d33067208b7592ca0e4c96447e391e62b3c47d8a6318523b0c206838714e218044578cc10fc6152c5ba853c99830d1c658c243244d1f8e7be8b750a8906b60bc829b035a1f8a652c4810069317e013919097eb252469089ca96eb1cac39686011c8622bc47a88fb1626298c9dd876d069a0d0c5a2c387267d0e6630c861b0732532c4e7861b0c320e645184b3d9a964a92299ca710c010e6630c861b018a0e6429982a50e62174c2ea85ed1f9a163c013944918b114ce27789ef13e22fd44b644ef89de25444f689e1168a3482277ce4311ea23ec4798b1314c62b3c9dd8bfd10a50e6600d872b0e5a0e64300817709de065c62c80f301e214cc04e85610a7e10345ba8b3d13dd2dd65ba895113c21b04a874c598aee12848638c05966a0d2429dc269042d14ce39580f3022215cc078814d0a7614cc1ec800a8a771cac00583d90a76032c16680d096eb0c8c4fa88f511f62c4c53193bb0eda0d34169811b005202042508b7489df1cac300872d1bae13bc45791da96db1efc4154b3d92aa265c49d81b115752c8e4a681b12ae528c61c993c7131e26c44a68417061e1d0c51088fb0e4a529a388c781235a3b0c80a89e289df1cac3968601115e11541a1838709de1c064a989ed259625aa277cdf509de25444f08969205e3b0a277d33f1be9115612183848763090c1a343998e561cb43008195033e22bc1218349068603cc2b98da3070e0e644f189ed13e24cb47214399870e006c1cc93af176e390c42988f3159e3b0c5f0896c87330e1c395831f1bea2d1400583d9081a14cc29d80cf1bee0e648d683b10d824b221d8cc2913c10e665a28df516da30a4429432b806a03c42bb40c587320ec4277832b146213bc19583990e0212ac062840b081217ac3148711070215dc2c08a3b0012001c87383db08aa03d4018802f2a460a4410d86b515363ecc69b8249052a05dc2fb8e850bca22c46348cfb1dc117de9ab89dc88ab0e6438084ab018a102c19585eb0e2213bc31483811476439c1ed837526e21de47428d37052a0a94a9e934b26a63294a99432b8e0203141c084ab08120e64277857701aa28ec2c08009000e102c22c845521ce3d9c1d883db0bee505c602918b01ea00bc0988c590c5a4b044fd8a2903ea08e411a8237149a0a540e08b23056206fc0f482eb062a0cac4d289b5126e25fc1c48c4d011e337a195d377167a4fac358941f13ea23d42df90470736213c2f2867502aa52541a9832a9647020c0658b23134a25a44da89371f5225fa62cc40b08120f6c79387a90c4e1e8c54d86b118b130161ba937118624b022fbc701018a0e042558409073213bc2bb8581000e102c22a90e71ece0f6c2fb8c0501ea00c462f95232581317e38080c5070212ac204839909de15dc00385810bee03d40178f67081611546028a3b21ce317c51482392b11317e2058627081200241ed8e8504364fac62f8a9b1f6632c40bb85e526ed317ea1094228bef1c04062838109560e64277857714764dcc8738f6707620dd49b880f10bee18b42c584d9006a0a140e745f78e0203141c084ab073213bc2bb80f114760dd420593731ece0ec431385f70ef1316674293eb18b21cf447d8a6308824fbc887956d0bc931664a889d918be25a22fbc6ff1c724f322f5c735261d13be38080c5073245fa1dfc36512d103161cc83b109de0efc51883bf0e0203149a3839909de16041e7857709561c4430f800701ea00bc1488009006228ec2fb85eb2a46086c1248fb3162b544c9ce47958e6a151227bc1110aed13be0629347079a0f3c003870107320ec41ed83bf0b0215dc06a918b01ea00c4017813109de47fc27b87950f4a557c3718295145207d44e7941f0e7a23d442793ec8f2b13bc1df8a3b018a4d1c2f5872d0f2a27ec514823914991e56277872d018a4d1c1fa83b107321c041df8581079e15dc8c5800701ea04c41e691ff09ee18cc017803101aa17dc1ed86e30f461dd496a89cf0e7a2674a0f838911ea443c4278c7112b913de1fa855b000e0f6c30d8f270f5230c400d87a315360d34358808301963f7c72188fb14c61e5422044ef8e020f6c27b84ab0bd617dc0629347079e0fd41df80070b020e642bb80f5006204c48c580d5079a1c042a28c050e5a15842288083234613bc30d95230f661de41a68b1513de279c4bf86b724752c5639e88f511e6213c56786df06521fbe1c68f9e8dbf25ec5fe898289df006ca5244519f664dea220c945136206c498f43bf818a4d1c1e783990aee0444380917c818b1c041cc84ab076203141df861d1cba127c3d38cc0877f031462c85f70bd60ec436f8a3b06ea0efc310844117a64dc439692e288830ec436f8a3b0732340c2b980c5077e0fd436f83990aee03cc8ef8451088228ec1ba85eb073212ac1d88a4d0686136410187ee877f1b7c51d8375043a03143b38c590bee17ac2ee8701073212ac1d883db0ac6127c202863309de0f041e6857701e22c5439683410f4a09243588275050a00d425883be967b279c4d1931b175d2c561ba8a4d1c720d0a1dfc325139a273c39e82f911ea23ec47f8ae11196238453187cf0dde1bd424c899d175e1444391860f162a042408283be962b1f84010882f11a621f47cb868508ea18fa36fc0c518b21c041cc84ab0762) (ReplayFast.packedGroup 6 0x17243dd803914ba0aea057c125015d10ee21c843b092e138a53bc4ef0c363c5c53b8982829305245174a7792aa29dc4f74f1789de186c78b4df585fa24fa6a1c5f3018931664b28d21127916868d189e112a225a44bf82ef1a4206c41ce8d4289df010c2fa85a11f7a316402184ef0cbe47444f389ef13da25a435b89ef1bea2bec50751db8c960d228e8c65f0bd30be42f451738f061dfc35b921a8bd31cfc47a8b130ed227422d0c5a109de010c2f985e922e6473625786aca2e70a94013926d06de08ec1758343070e273c3a288f511e62b3c388917313e11c4677687808b43010c277865f239a16843b583bf05f21cfc47a88f3167e45cc56783930e2147364858905167e2b3c9e28eed0f0227d46fa51c5941e2582277c0430bea1a1c30d84ef0d513cde03b83229beb0e4c4f744ef89de31661528fcc89df197c27789ef13e24e549b2896c94371cac82b86190baa174c39785bd0c36169c2c8800b01e63e741a2834d244e286c4f68951132626d43b68417121631dc60a4a1b94361cf447a8df516261db479b4b3d8baa174c2de86190c3647141c38a750b56002c07985770e023c7c8e68c5912a22cf44b44c599c821d0c66188fb127a25745318c59144147365618087012e37dc8e68d2712d147363a18cc311e624f450e81b105cd47163978a7101e63e741a291af823a0e128d2c73d234a23cc5c78add232346448d6cf391359469639e8a1b11f6298c2e38611232326b4877c417131533fe14b93a098b30a5c4ac94a312792dd66358034967b2f840d8890b108a428a591c5ab23a126961a2857120ad06b630c861b008603143008177167a1bfc0d682a5033e065c9138b75069a0b3c1648c59259a0a941a585710f4a1cdc95a9269164625444c989a519fe24dc27883b496471cf447a8b1316461db46fa8f379e6e26526fac8fb14c623d4589876d12a6171c60a4c59854a0ce4398878b18b12dd61528c0501e615cc39887370f1a0d0c10b8033001610b41ec41ad8c3622bc0d681a1244e0aac6eb92cd068506b630d88af048606540d68b450f1a1e4c1d283a700161cc401a833d090215da59ec0c50c02186c0218b75033e065c6fa90c7094e2cf48c883a5074e0a34877871ca3230a941a5857101e21e8c36c90ef8dae00d26fac2a5180a03ac2b880290e62129c6fa83a50f2e4e326fac3430f461b6410b4b758c36010c4578b750342489c6eb82ab06920d0c07583a514ea00a414686d709ca1c725bac61b115e010c11e8243032a317c5a281ad074a0e9c00580350dae120438e84c71d1506b645783b10ae20d0c39690568087031402181ad0ba2180451893f3122a45f4536ca3b0ba2510453649158ba2186c37f88af0cad06b60d6943d008523de0cd8a3a835b010c30d861911ee16f4395872f0ba617542f68b7513de2554005830f035a41042bd8057268a01b44d48be50ac24ab477041ad92aa27bc18789970e8a23ec53188f3001603cc48a896d12aa2794955800b006e0d2c0fa81ad1bea06c460a8391263e13042088a0496eb23dc2f685d50ba61cac02186190c362dd453880f321de4104593857b268a01b41c38561255a4eba5bac8f70bda1cbc021861b16ea0dcc82082d10baa174c61bc00b00da0c8a5bac8f70086186c8c885911c8230dc5ba51918baa174c39791910afe33145385191806200cc00580f314760ebc7ce48f793a6010c06286011462186c47b90ef93c225444b48d4b860206c4690829714ca3fc247bc0c50086180447b8195147523de30d8043018a18045188e41115e06841218b4511ee16442b883b1070e30dc6a54b45855a43ba518c19f147523de06280430c02186430d81a104863a5438786ff001623dc5a28a309a974b244b24a31834208f445783b101e2559a47bc48109b2109c518404391ee17440218d4b20ba15bca914f078cae4d043724d4b818a010c47b8f070ba245f46a59521232211fc2428213032a195c01486e52682425a6a5c2ad01e638e42bb9441268211fc24280291a9600d28c8c0c5230f002c8bec48707b2195426a952291ef010c47b9466a2e727944f58b13198d44765d18780a1cf29c47f9c2a501e63162630cc6113993f7e33189ca9f53108c1ec4fa5a68a146a47bc04311ed3d364f18ca113d13ad67768d0a9c7303cc7ce83450aee489c08e84a10b1d282e505800a9c3703143004915870e37d21d8c8af07620682021ce1b0086174430d80c5122a0a9471c85a925ad38e62e887e3073200d248ac5d10fc60e6448a8a290cb615d401a81431b26550c1a54e1b808617443f183990c36031401a80f11c360a94300819f032e15dc5c1922708fe121c85e858f0016352e09f8d4a9c3717441cc87e3006a180407885d1115e28a432d847f115e386c0d08029055604741a44e1b84860654aa183489a97046c02a4acd89e2303a3f1c6d51fe514ce78f85448733121436986548087274c30d80430b224cea021c6190c3603141cc8533299625544f285c713de1cf447d8a63255623cc50e88f5132e14142b1851d0362305420a841100864a4467d893b14e2297455d404392aa06c44f782fd12da37d414b913b11ce04ac02194c08a670e6430c861b018a1f8c2998acc8fc70e6406287e30a6714cc67dc2a5000a03cc03a8c590af233060cf93da8a67489c0cf85328fc7273c1cc861b018a))) (q (q (ReplayFast.packedGroup 6 0x38e44e450cb88fe432a71cc1250c4e49a4913820b24621644913921b0516082c01392b7001603cc1568e39168a15dc12184850f5e13ac93e91cb00de06fca5a52698b224adc934821304224b342c7847f27b14b3608d80eb0aee121400591cb855a38e48e58034a4d3164495b92cd24d2163a966c0eb023a0d24965cb4523bd4b2691d847f0cb54ade2eb848707321f8c19552838052431c08d82d8a4db479c014526988fe196436986d5065548ee15292b7005148c62ec818d05563a6c0ba86b1035248ae17c839aa4370dbc145820b033209228d4c0f3055a38e458f834b0b52084401a4b6f8bb20aac5b75151855a38e2092c125139d3ea686594489e13210c42049ff9e1227fc7fb4b558bae121c7d44125824a15ec09285792a5604945aa8e918d1a489a5aacb550e7a3a4447a89d1226f2c4c880c82312ed3a4647a8b13072654ac09287810d6241fc913820b0cae1cbc748834d0eda1c0283fd0c7054a3a46913820b1d221962092c1251a0141de5998978a09b12cc3064e918ae60d22341d0c7054a04be1a2834301d63e1a092d52b1dc604944a4830f0e7e04bc4ce4523892e411a097c6e90b7e1d9c31a868312c2148c4798acf15ae04ba291c387071a25dc1528bd3147504be47d8a631f7616fc4798a1d0ac6148a092cee31d22254c4a182f90dd2158c39f88f3159e23ec531913111fe1f3c47a859f162644647fb812f0fc21ef456b883314060a0c09283bc9fef19fc89b4e918e7a3b8c1878e9091d7175c4754e9193a223d45a68f0911f6298c7dd85bf11e628745678563133a04bc7484fbb835e1b348334f87841600a278bc8f5162644622cfcb130cfa1da2097c5bf11ea2d3446988f3159e23ec531913116262b843be812f0c1a12fc2cf8f649dc7010c4e44edd908225e275bc27b2201322e1ed8c8b01893ad611b88548a470c3c291459f8b3e280c3de8ff70ed93a4656b852291a70fb433e85e08a4706c430882e70a4604b47b248d1984a23d220fc4bf0a3e0f2420f468383060c2439f88f5169a17941f28fef093623ec53187cb1dba23fc3e788f3159e20dc74886cb0d060e5c469468386121f944688683003a48ac14e907691a708ac34188d111a61f943f0812306c60ee2748c18306121cfc47a8b4d0bca0f9447d8a630f963b74184873f11f6298c77e860d0c1e23cc56788f5169e1e0425f812f1ef63abc775904c984b2c4c5f448f78eda2fa49b544ef983a277a1d1c02724d9010e4e983a31a8613bc0218c250ba21a3c3008eb713ce1adc47b895112fe279ca1d8a13071a3ad448f8e9112d13ade6a183a3184a1a3c2e8860111ee350c1d18c250d1e174430084ef008650ec1a694e51d6b090c34785d1032e3ecc23f821497772cfc63b8bbb264d309661289ce9c8f0a7c638919f024e01045034c2589de010c6124df5942625f236fca130dbd309639e88f3159e1686388838d0dbd010e1d180430d460ddca1d84ef8746350c34c84ef0b42174451886008b4316841d186990086186c72345a187461a64021861b25ed13be1d186990086186c6a184ef0d32174430089151dc63a52277d4cd0b410e8e1d184ef29a92bf62e8848722fa2b462bb81111f790e8e1d189ce8f8b15544fb44e38cbe3fd21d1c4ef09c60e8c21886210f8a2b4439e4ad38bea3e1a568c8f3159e2b44a47877d053e1adca1a894e90d7172430647c592fa24fc6fa86b719ce1cfc39288fb11e6298c5678a1d0f89181649f931512f50e8e30284ef09c6350c2b18633033a3ad42e886010cbe0e8c43589e9269a41fa435c19d0ba2180439e865f235223d21d1c96f12fa1adc39e88fb11e623845318acf171e1bb43c0877f0d7e13741d182df1ec9140e0018502903b151422485408f8b24fc35b8ce703621afc808877f0b920b943098523097e21aa302c4e30f8a13bc40e91a30ba21cf41c688f3159e1e04777860511ea2c4c59f835b22a229de32f8d0c85bf105c16f8db4903b13bc271897d0d6e255c1798ad28f8b13bc2718eb70c42158c3e2873d1dda2b423e2ceed130225bc4be897b12ae286433182f30e7e2b1c5a7928309ba0e8c1d08f6489c713bc6a1861b0c3229dc2e8868709c6260c4aa89970f8a18040bb819f032e085423f84870052499400580e900e21cc402a808713de1ce414f81b105fa025c40e800f12751f164f889830c361a1c2e88d4312da0a641ad860113de25544b6830902ee2bf2271ca770d0e174430c861b09de350c271860102ee067c0cb821508fe121c01487c512a2264c4bf800b055203a4038873100aa021c39c829f0362025c49b800f05f620723e2cd4309c629dc34385d10c02067c27781970c32186c10a84870f8a1ce4a0c47c582ee0854243847f00521f14005829f073a0aa407480710e7a01544798087012e287471682e28f8b25bc49f800b1bea0aa4074807103621cfc398805511f61ce43e580970392003c49244e389de29dc343861b09c630944f6443b8f8a221421d4c2592d225fc14c835b0ba20e34686895105de3092686c85112320c9c3c081f51a19138e2778a770d0e186c6a184e2815f04b40574a5d86b60a641934a578b963eea271ce4311e62b3c27185d114ae284a271d1a31c82390c47a883711e6287447d8a630ba224fc4ab81b114420b941d084e314af1ac452b44e3969e183c77e86131ef6) (ReplayFast.packedGroup 6 0x208c20f89708e1f31ac3cf8b2326b1076662f80430dbe18c40ec841f18361c3c08e8b2d054e0772596c11d00160aa40ee4af9823a1cbc0ee470f98be306c39e88f3171e23d45898ae10da254942c7872b0e5e176423f91ed20ae35f42c8857100164e9470f805500ae30fc41189b6883f0a9420f811d03b9107e62f86d12a4a163c39585d908fe1964108841f074e0f245918034883f5494395841e83b3317c18a81d918361c3c08d811d022e0b640c781df01a603242ad882f812e002a387cc5f183654941c1872f0bb221a49c841d9854a076408d811d27210766152831518be1b44a92858f0e5617642eb847f094e19640ec886922a507660ec81df0e3a0f2482b8d7d0b5a3efc2ad90d88dbf317c02186d10c4e1b7c417870f0236047457c865710aa0c8c16c470f98be010ca92858f0e1e23be395847f23dd20be3138c5f00864b4c417870f004a0c8c941470f8e1e189c00b8c5f018a010c36895250b1e1cac2ec85d708fe19641e490571afa387443dc55f08c11b7e31380430dbe317c60d86d110f6046c08e8df915f2195c42a88ef05ad2be639785d903463f3243dcc5f183654941c1872f0bb2068c16b886980da002a36fc0430c4e317c96986df105f0a947e68c5f0da254942c7872b09d231ac9c646df8c4e317c96982a500861b447e695250b1e1cac2ec847f0cb208441e4841fa0b6487c82b43c98f2648d42bb424f94c6238435d9067049e1bba021c04313a5095602e8a22822b21ec23a40438086272408a89ce824b16fc54b8a230bc1045609280430c56045436f825508622f3c2bd8a3b0d2e2584417873d11ea20dc47d88f314c62b3c5b083c90616107c57c89a0883f0c2c0318be720ea3bac5968869083d0f261e48932a5f7460427684cb0ca9480e4ab830b124939f61058b44979f049436f81150af61ecc4618e7d0d6e09543bc89f523460d344798bcf2685230e2bf8a370ef105ae133816b037d09564e786df04aa25841828af9139520be4b389df07930c1457c42558dbe045409286351186279c97d834d24061adc2df896912fe0e3414c8a131232245c41c8c771022213c5ad8b6107924ecc193804702ba09543e0882f03fa327a979c5810d29441e121823f03d139f64b38e7d069e25f2461c6df022a010c092862b0c5a15ec51d92f325f60d341ba823f11860bac39f88f3159e441ca5e48c3802a07a44618e7ca20f1adc73ec967134625f42df83050e7a0e3414c88f511e623fc73e889d159e1f3c0be8eeb220e310a97dc125022a1ecc2c08dbaa5ef1a5c42b8285240e196c97ac4d10dc94bce09281150f6628ec2c082431b751b7e36f89ce91530664a0246df822a04943d986de8fab015c91046dfa3d23bb42bf8a3b1f661de411d89f511e62b3c38886df070e3612336c8d7244d168e07982ad0cd9045608a89d2815f482c91340138fb21ef445487d50b46004c05752f185e62ffa26dc21302e90456021812527a62724a3b84da8227044c08a82d29aff1cb46bf9264a5df24944118938a5d326cc7c189b6a5c700fc0344f138e3a3c4c32c52d78d16432a969c1a302d205949644125824a274a8efd1df06914b3e1558348a51b179456d8c9e9a430a5c2df818305de348473e88bea43709a41a250fd853231a27d4c2390e5628d27cbc84b05cd3dee10183428613060c1848e7d15e53b8e6de86d51c7539f65a688371cfa2272111cc67055a1cc2092c125139d08860aa8fe8824b088c02181250c4e158c39e8e85139223cc56794dd1316272c36082208447088c4e74e83947615bc2b882db86ea082c9b8872f0691088e68089cf0086088c09282db1391310e1a78305076d0b6e2bd862705b6262c4ce83eb221d0b6e39e898b0b220b6c4798acf175628ec14585bf0d12158c3be84c30d9a1cf447a884f12ee26747b283eb188604a45d781770e4e0ca4196834d239d0b6e34492b714760dd414582da9c732d140054223939e088c6804c1d882e38ba468c315126d21e68578723222d0ad615a850c8cdb01bc9464511836e419a24ac5110a12019460942238446273a1afc68d24350b6e1058b45259d09667d485768447010c09286270ac60d7c742866d1d0626344ea89db0e7a23d447d88f31196298c5678c1d18523b0c12c84bf1ef610444148879092a0e7416d8f970ce2088c6e1466d86be010c74281250c4e158c46889e3132a3ca439e822191ea23ec4798b4d1196298c5678c1d18523b0c12c84bf1ef610444148879092a0e747cb866d0442178a468c35f11a21cf2565c36f03320a9416848d191a2272a1afc04313920d7c346865f024a189c913873d11ea2d344c590fd13390d7e7718acb244e274439e8e3911ea2c4c1af94eaa4eb17641cc92d300690d7e0928e39159623d45898c1b0b220d7c3b682a9069a49d423f802903bb046c0ee8fcca4eb0aa42bb804b28f107760ee82d2983700242eb927486bf38e447a8b130eda0494313876912ee0d7c33e82311316267400583eb0fb2054c60d8baea5a71b5484d4acb808627244e88e3918be04945659596a5a30bcc4b04acb83321cf447a8b1318c62ae41458023018a4b442eb848707b2388c20686b115954b4663192cf80164b360c68209049149a62eb848711ad38e602181250c4e38e432f868d244e1cf447a8b4d162634fc918c9db132a43f44d34e398086)) (q (ReplayFast.packedGroup 6 0x288639e88fb14c611044798a1d118a2e1c4e5491580864cec82b873703b2186c48a8dd9267e1cf44d68977053e0be4510533f871225da6ecc1d900864cec82b861b1e3a07646a1872b0e0e1804acb8acd833e489a48ac1d91a86010c99d90570e561c1c30086ff0e6e1cb430c861b0cae195448a823702ca121ca92800b2936489c03880550e7a021c17c88f3143a2e3c4c589ad159a25c41c49346915b171c6ec412d825a22b2510c8f3143a23d4510933f268d4d5e2508576a68f25c456e8e3c94433ffc4a6872514414d0e0d8893ca67f13c4473533b83b2186c39e88f3143a0e1c4bb82f9053e4e9a10dc5d504354cb632b90870c01308651d86a12161094612887071b7a03ac610425184221b641d287e304a2196298bc2ad19bd13de24284f7261519b6242866c92031a24480531584d215bc914530d8f521b4434489010f394c2e6de839883b307644e753098e6e35f21aec3551626213c7fa83270cbe0d727ffc9a113621cf47ff897a9bb323cc50e88fb14c623d417e81b1053e3762983c3870f450c268428a3a83b3010c18481d9260b28ec35083751861076639e81d926014c0e39e930191ea1c3e589870ea46348c44c64cdf8ae2337a97fcc5f1fe54a0e21282232409289e1b2954085bb184416e8c688e1f272c4e8855b97d22722299c89d09f613f4503430980861c3c29981d90ab6189c51385a70e7a23cc50e88f5106e15ec7428a3b210a39041844a278ab6189c021870f0a6615ec39e88f3143a23d441b81d91d0a28ec8428e41144e0c268d194a1061230e44cf895b11e2250a184d1a312f225c449f830912ad289e39b9235103a2c8c82b86d9287d156e021870f0a6618c451385ab0b5a2bd42ad5231933e0d5c4d751f3930a261c4ac91ef89e243f28edc97312de4c445f5455b94761a842ad4a2780861c3c79b86310a6615ec39e88fb14c607647428a3b043a1a8484282f9234642fc2ad86b1144e26345c289ae944f1cf447a88fb14c6432c61c89b112ba289c4c350cb933233944c250bf806200cc36b83a90f4541fe003800907ae33f276ecedd12953cde2d38737246a2c8c82b86d9006a0f262d3813f02760f242bb4f03aaa22722613c4f1184d2c5e3348ff4934b21044a5470f80861ea4299c1d92b250f2639b881d0a65076602183c90e0e1c3c6de80eb18421b4434481d9134a292458b4c21a0621cb46354b178f3a15dc3968dd723b5269674883c890ab0e945b7800a8e1f0f246de86890cbe07642be873d11ea2d34589870f0c4e390479b470fa9d648c21e4c85500860f2458b80430e1e23bc36883c903b215ec3ce872b0cae0be439f922711ea08d4589871d0dbe189c4d2470f80861ea44e881d90e1e565a58bc5ad0b565232387c04307921b4458b8793244e15c4105870e962f1b4491390c10416196485f848526b121561e48855244d1b7e36f85ab09d523be012802711dd1b7e368879d0f461cac8f983991e050f2658b862700861b4461083c912022c8c2adca3b0afe0a2c275871c8793010c3688c2107922c5c31381d90ab616ac2d6803505121c7478984eb040a0094477455b8da248d4313855b0f3a1e8c39593410dbe046ca064c2187922c5c31381d900861ea439e88f511e62c4c5c7898b184241fc2c885a7135a53ac1ab89a6a0ff1b4482b872b0e5a1cdc32a89ad090e11fc2b9858f0236045c83f808700aa051493a800aa0ff53ac56689a69843076402183c90f521e343c98c209e672a844b04c21870e1cf44798a1d0da2317c61093e5001647b48f5847f0ae6195c014872f0236015404382f923460b8a480c901147534a68a8800a963b03cc6948b44962f2c5c51d8b1c9a2f553c7214c218bb2195c0b88730963b076472188f516260f244d2d4eb1e390f2658b8a3b03b22c5c1e4470f8cae1cbc1a543c980861b446eb8c210e1e010c61086d1163a009423f90cb2a4a196439783c913492c760218c21005203ac58e87930ade04bc3978e04963b010c82b8b1d14e93086368872b0e5a0e6432a8a75094204ba58bc0430da2215462f87a912022c8c3ce879f0b5a15bc9e580349203008c368872b240e08e4618485580861b4410586570cb2121453a82518e56345c82b41d983b23a440ec88550e7a094420fc023244d094631380430af200a4145835f0da23a6c4798a1d083e09441a68239145228d432c800b0e5e15bc2b9807500aa42fc043838705f22c5c610898084a3066474d8249040a06fc4808f3305ae0aa41288e209e6701ec03a8019001607a457cc2c31c052406395872d0caa0b5c243939290ab0764913804303b215e4368907f10aa24043ce8b2315f121563958f3310a9240602186d11d360314480905b20ae2be62d69488920318c43e280430f264f94005832312012156395872d0cae08dc91e41dd8e5a0b4a0ecc04303b236f442a91ef03b9083e2eb800a83bb1a346de87070da22be40ee879f0f3a2c8c2d6856f0cba083c8f541dd823a1cb40ee51ef854a0dc40ee4855808607643468dbd0cbe215420f811b023a47bc6fc52358b4e1f9a8f7c2eb1e6f1cfc47a8b130ed23c7242ac68b0d1a36f41528371247621548618f3705ad23bea9288ef00512f3e4c583eb13912cb6514800a83b3010c20f81d88dbf317ca9288ef0b1d107e3d491e883b3010c0ec89a70dbe18c439e88f51626) (ReplayFast.packedGroup 6 0x7e46218dad069e048206fd4b10b0215fc51d857b035a0d64315804301be00cc017824b05f230cc9608e8523461cfc47a8b4d15c220dc9e381f910f60d3c3ba9307024107e64ad8c3912b9048639f88ff0f9e0ee447d8a6311ea213c41b88f31d0a2fdc5518105271643f47e483270652141c01f81f9024226647da8ca098671cdc40e8c330a9e346404e40dfa96215ec0d6835900864f1401a82f9279a4b042bd91a30e7e23d45a68ae1106e4f1c465857f006a047c51d856310f60d343ba87a3027615dc235848b0782037c4b18965214243444b340df8e7e23fc3e783870772468c47a884f11e63a1455181051ffe43f41938329007e07e472d80de9fff3a147ff53d3883a32829e6c737079235f29e3c97912fa25c44bd89570cc23bdc5f18124a78b52c451d857b035a0d64021803105f20ea43d193090eea4b0443dc73f11ea2b849be88ff0f9e213c41b91a310f54e2e4ea825513414df64bc897d12e225ec4ab89731f8e44ca9b6c031000e120407a8576a39f1acc8684d638486358a1acd4b1035a0d6431685d10d1e350c30081771462390c47d87cb1c82191c86ac8f3143a23d441b8bf729fd191e4be893f05024e2a1acd4b106b2350c9c48a3a86b3010c32386dd0db606b431594b10af628ec34b80c506b247a43c48e0712ee3fac39e88f5109e0be414f93b321aa121c514857703ea4df286ac035282219349d34feb903a3fac416c09b00690d66a588a3b043a16042bd80430c8e18d42b18359263636ec39e834d11ea23fc41b884f0f9e468c17c91cf27660ca419390d5056e2a8c0ab803b020209361db83b9049a04844164359a96228ec34b857b0086191c0d6862b0f121dd48d182f90e7e23d447f8837109e1f3c4bb835910f74ecc43d43598e7e23cc50e835910393fae5aa800a9f5316fc4b14647808652c42bd81ad0c56191c02194b1035a18ac39e88ff0f9e23cc50e88f5109e20dc2bd91a305f23fac8e793b31f5143564b1895b21aa25727d4ca3b0b021a5c9b68fa910f54ece1c491cea6db1e743d28775070e21ea8e7c97912e225cc86ac5bf18713fae8d18fea90f7258414c8bf7069e310c0bb832704ea473a323c64723d2010c51d857f0ee61dd40cc80c51d364db401884ed21aa23ac00582a905ae0b4403681e710f54db60cc930f0f4a1caca40936d00694c3e9bc83a88c8f47a439b930f16aa20746be8e07232a002c154804f0e6215dc3238a3b0eea06649bc4feb8e6e20746be80871fd54ebe9b7848aa753091c16b4a1992fa25bc4b98a1912f54e9e2bb945528fd374e36d8dd2a403135490053a1884648129cdc04f26ae346264dc73719354e5639b9270a71f174c87c848b23fd4dee531937aa49f1cf447a88fb1626298ca74455f8abe493a9c6cc5f15a14e2e7eb893e80ff1cdc5aa8547103a40fc28d8ded24ca00d404c805100fd34fe0ce8d3e95a3121c5688c1aa713066c59d538194ae1f729bfc425282d1816302897d0d6625ea2f6c72f0bda0b429bec0d506594dee4e6898b135a377c4e5532d8ba24cb29bbc7b50fcd38662e38e18915b26cc4ef88ad129d4dce2be92271f7a2cec11b86569a7f34fc300536d890a235a10dcb3b0c02086c1244c278e7a309c479531b8e6e4c6c3d05369883a106c8f85365869e2a8a99dc41d083629a298dc27107922a1c9008034a3e30a7c8f852bd946a08e41c152b799ea25e28d2c6731fe9463e3b4876d06aa463a860c3c30c19418614f90609f934c6ca384faf88fe4af264dc5790afa151c619c81d282e462c2118c3295272c4c465876b152618ec3598ff512f9309e4c089a7184e26da5bac73723b12cf699187a494e7269c4db8bf112d5286e2e3825091df06c42e388e71f5d06b60d689ce8e0f105c128c84114ca30520ecc737075235f20d6c1d90c36186402188ef267629cc2c885ab0b5a169c0d691a504a200d20d6c0430b5a16ac99d8fc90e0e286c9ad81ac9437010c3958b748e0f010c99d87070f26286c0d64a7383b223bc02190c1167a29cc64d81ad0df229d43d14c9b94e6010c39585d30baa31ac9b24a7380861c1c0d685d30baa286c6948a72967b010c0ec861b11de430436b8b3d16461e8c395872d070e06b439e865f0bea1aa447a8b131f9a1da43804b3d9936010c38381ad0ba6175459e92ff001543062e886d10d0e430495b8657122a084c9b2c0351a530e9c6944c9b8086326c99dc7a927e5326e021935b19364cec0d6535b8d3a489a99dc0431936174c2ea8b3d19f6002a64dc5d10da21a1c32b8af58416489a48ac5d1073123be0ec8619008624542d585ad11de1a643d48c31147615fc11f84eb14432bd438e48ef808624540ec86190b4e164430d8d431442326c8d286df8ba21b4434388ef0dbe52fa64dc5a71f924cec2d3873d11ea2c4c2d5842d2b2e107c566856f0d5218043b68e8b0e5e17541a68c9b00153f262e886d112052886021891503b218642d385910c361c1c37f8a2126763f248d2533b93c6254c4ca89b70b8e52a27e4c1d91a86186c383873d11ea2c4c7e48acd0c021db4397834d24793f2665b88f4944317442b78654922b076430c8d430086245434c87a9261a30c485f8a3b0afe08fc12184eb0c021c7439585d30db2415c01a848b1f9124560ec86190c36010c99d9057122a1e8c36886b10e6e28826ecc1310069)))) (q (q (ReplayFast.packedGroup 6 0x26e497d91fca30f037c18b86290706461c99ecb2b018a0fdc35785192415461e06f86291d1a0c5c1c1841f1ad222e400585d9054e063c9298579244e430c9c19455286e4af245cc2a900ea22e49134d6991d64db42164c51a6fa037c1c1862f0aa6461c3998a7d18a21a9c062841f0f8a146c00b857900ea35a41a6933d00164d9c983d3071cb94cf69b684ed08c243dc1e987310aee4f7c68a92a10f4935a69aa94070ede4ef44854c518e66381c62880c507fa0fcc3578247048a32be55c800a98a31ccc70385530f8a146c03a800b1c064f9447582950f4a10343588d69195e26044ed8953127216fc17d838918a132be9428b5f195e463a6b4c97d129e275c1c485bf1ad1461e9be8383230e4cf42fb8eed2a323e0c6fa52fb9dda1acc4f25187870618bc06f9187018a0ff41f986af048e091455c800b054e381c3a790c2a30f0e0c14980df0c5e154c3e2851b002e15e4913807526be1cac396874f230e0b44861823925f645f432d8461090a10ba8c3c2450326461a9afc51b00ea381c0058e0305864d7a9bec9d107064df406f934f8c3e4cb64e690d312ed4586a898c8f13d537d64ef894f269e37d257ec5d10e6a2bf494e4ad3854e4582074c0df0ba2187c30e801b1a861cb43a7874d15fa0e8c5698601032e0854242847f265a00a4017800b022601c407490d9271f028402a538b8ba218048be819728314cb6372932ca6fb27442af8a7d26fa272253ec0df0e6a0e0c9c5862907933bd43a98e5d11b61f9c1e4917114f94e2e06f8735070618bc2a6881d19de35fc4568425084645ac3988755271617649d79366a7174d1447c537d87064cde4e68f8313a53fae1f58996852718bc06f87350a9a14f421184251afe20742f58e070e6222b47f581bb268a193432983ab04e60a4c993c23d047e0b5a987c3eb19ca456c45f53078f3a4c8c8b752c193ae4a16a7e8978a4970fac99b455f93a20e0c4bb89c90b7e26b44ce84f1139a19cc2af4f09929e3f247844d19a8ee272267ecd19136d0e0e06f86230c2e0e0c74689c90c4a188c4bb89ad131633f44a4502380f60c642ab902298f731ec17351cf9d5222fa7cbcc03011e0bec7cb889e99fb105c2df8250999b0fac6664b6787d60b4c168805702ee2d9a1c1c0df0c46473c1c189770b7e18944c58c33929226b44ce841709e230ca1c1c0df0c2e33f45cd86250c461cd477a875926621cd4703924b1e3e15dc0888c5f1b7a0e0c0d18ac504293bd677a8540a4971cd4703917f0f2a23ac456934508fe317c2c7811d1bf1473e06f8617139133f64e88cfd239e274a8fecb8523df309445f4e8d968e3a346dc51cf9396037c30b862519fa17dc33486c1236e25da666c00f073a0bec66650d5800e02727ffc39d12e13bd629e8e8d9e3e22b273ace8d137136b64c786c1132d35f64d086c1135133f606f86250c2e188c3d587331cba3cdc591879d0d621b6401a813b0aee11ac6be8973136e33f42204d7d9d0a346461b890b0a7130de4228c77186d34664c089950e0e254a67ec8bf118e232c42582211502269261bcb851189236e39b87e711b61e82619c29f17773bd460a48dba40245ba456d1fd0aed095603282548c0b1cdc9918d7c81bf037c4e7455f9fea141e73a890a86b30a7c1aa8ff507124a120fcc2790d76236a0f1c6a5032a1802085c97d18a624fa06fc1ad03c618cc02194b106b2037c6a1810b254215ec3588a3b0afe1604352855f03f2067c1bc86010e5e2eea0fcc6051c82390c8d188fb11e6298c50e8441044207e445685c7143a43f461c84fb0712141a5ddc5d305ae21ec99a857683f3171c0fc4a19929a171c4a1894523de24f22afd2a11a31078e02181ad29620d6406f86211a86042c9508a3b0afe1a940cd86010e5e174c2af887b0aee035499a924b03c521ee268848a8abf48049c7445d9082253a110c8411299078e50c83890e7a2eec47d8a1910a2298c6389326821706b4a5883590086037c1108d4314761a940f1810b06f2067c300872f0ba617542f68c3705ad042e02181ad29620d6406f8d430442078c51d86a50af616042bf8e430c0a042c395860102ee4352085c31f0c66350c02187a5264613b408593df0aee122c10dc0090ba633f2085c0430f4a001c9cd848b085e15dc2af8da30276042c0a6845d0199078e51d86a51a8618840cd86010e561e743d28775070e4de410d827503c617b439e8bbb11f6286442e8a6318864c9a110c043279a1cdc6be857f0b0208843199323186508863f387751476066c43d41218e7a23d4742947112ed037e0d6835901be4a8431681c10c5652c4021857b147615fc2c0821d1a324b0409082f90441048639e88f515c24b04090937c9a33480461940df81be06b431694b114760de40cc821d0af607041ac8e85008621ec960873d11ea2b84465822105d60b4416c82950e5a0aa402b87a527be15dc2358d191ffe3f2444e8dad09e2473c4d74dada39e267a68cc9712622142a110c73d11ea0ac474289771ffe3f2414f873d11e6287447d8a6311ea4ecc44e83c70a0e13c44d782e1044244ca283c99927a6141a43dca3b0e6e1f9c6be93cd0ee64c3a090d1a305f24ecc09040df86b206b4a5880430af6037c3b992350f461cf4960838711ea468c570812126f9141e66c899882431cf447f87cf11e628749608e8505f2) (q (ReplayFast.packedGroup 6 0x1d8c2b18971133e256c4d183550ce616fc5088299173e242c49488b5107220441818059166217841e3850295031d8c43ac9c9133a27348d189ad12c216fc2788fc314211d8e43687ab1cba1ccc5918a7b0db2011c6a08ae30eba0bac1c38b9b1d0a2a044c089a713b626dc278829f101e1ca4531884b10ea294c4208762950321b43d58e5d0e662c8c53d86d9008e3504571875d05d60e1c3588b9b15020c5c7428539121624144228c7729424d1c2788c69053e30ac49f4a8190da1eac72e8733164629ec36c80471a822b8c3588b9b1d0a2a0429c4ae38a9a00d409d813f15c615da540d1a307522a0409d846b0aed2a06485890d1022233c9d784f1135e2a044d853af933e2a044d04e539ca624625cfc735008e2e7a9c1c81120294df61818063202d4d9e14f889d108638ca8e4c4f11c22398448b4d63821a0b4c16a936f1ac52f4673b8e1090eb13c42df880f14aa0fac67288750bc21ac48e4410d80960434040486d8ac627444e4899d12ee274c43691010b7e0d541c68bd10986242c48286cd109a0a7c1948811025213c47b2536186361d8299bc2950e4e298416951a7947e265245cc9c9133a252449785bf117137fe2df9336986727244e98949234e272a1e4c9c9133a274c4b089491a42272a09ac4af02690a4e6de858f026b129c39040df92ee262c2df8c32808f011c2bd80df026a185c14980470f4e3a546a18a3b04862cec8fe4135808e037c1498d390d6204d43148625079237fc4e4533787d6359a8a4c95b12c625748a48958826b4cdc02380df05261e9c09a91fd160e16046dd834d2a052c1e4a7897d13ae259c583845ca6bf26bc4ae8945251226c29a7c9630cc22592617cc2f10f54cf6629893c826b4cdc02380df052634e43d38e5d04e21ccc31182bf261a006c2bf85810752465409a813b10f6020c99e875928054cf63af80c90ab921ee003887b0aed4cde02380df05261e9c2f59307a3d247f284fc57f14763ecc12287788527011c06f82930c3e187430b8d430e8e1cd477a87531d2a326c1a68a3b04862ceca88909f16664b0649f8d4b12f51d1e30f93310c3a185c30f8d4319361d1c88389cd191e466677689cb0b8e29f448c94dea20f1a3c9c54c9b9d2a15fc7d942938526037c8838735193618a43128ef50aa227344e986b712ee2584497839d23314abe4b8895b071224a48ccca13232f0d3c5475187966624fca8a9186a20f037c64d86290c4a27344e490cb93a6427635b8dff933a37d64c5930f1359359e7a8850899370a4c99848a992da265c4aa8ee11acd0a4e06f8c9b052618a4454822f83820ac41174c9b81be326c023422f9392274c4bb86b70b7e284c48c8c772196183c4c588b507d62a642f0822f02aa0a7c7f488109153037c18b8629008e1cd477a857f0b0228ec2a88fb31151326e2f589cc8527037c02385eb05262974555c9eb1dda37d2453c66115550a4e06f80470bd60a4c4538a5d9392274ca8a8948914f25f44eb85bf1e1117ae3d6830881d31104532909c808f03a41c180df008e187ca0e838301be4d3c023455f914e428a03fc1b11bfd011e074838301be157c02387350a922d1c6dc91070792468c31485eb23b2108c28d8c9b268a50e491380570bb2482c03f91992902197c1769156808f037c0748383008e18a4a0e838301be011c31492c1070603a406f80470c52157c2a985bf14ba19cc8d19199232e3fd41aa890b116a322c28d805705da378273cca6514a129764be894f12ce060c1808e68808f27444e492af01be157c883850501d2158c2df8673234629744b9895d06b61dac48588b510220d6459885e1078e011c281c17d0a0529764bb91a30ce616fc7fa890b121a24144228c771022093c42684fb09fa2974672860d0c1e256420e8e478712391a52ec90b116a2cc4482884d0e661ac435987a5070e258452e817d030a39e2957c3831399157e074838301be441c399855f079218a440e80872872482c8e9d1d32581482ea0d8980a3a750e48d19199139a19cc7fa951712150f2606f87330791461ea6989eaa20f0e0c6b4c9d1266e2722628c26d037d30de4f486b713e1014e2bb88d700a6383407a4ae39e3e1e52539ca731271286e25786ae9173060c0318a9e82af26a44dc8ae3127503a607481571a864df406f8383244e067c59d88b90eaa47f245cd37d244e055c6a180df033e2cec30e80e91d1a1ccc2db841f0c3e0e0c45c80750016174c9b68601085a197c745846b143630dc9b089e2986f171c70c86b3119a29f663b8c370881286e4be89b313be253c9708a1a81d3037c9be8157083e187c30e83831d1a03a4a8645b78baa16da45cc19f2536482c30040e99a863ef4074938a82af0e0c9be8c51230e037c3148317267a35a49aa88b9083e29f439981c10562489c10e91fd0ea627dc00c92e900160f049b6842d220e1cbc14a83d908d6474c0ab89e913c650a49578e18a3a7275c4c689af12622754ab88417011e2a4e17b921282af3a143b4919d1526242c48288bf116a2134a5c8a9706aa0e241ac8327008e055c8e95107a5d21cc497e83d7220e15dc0df802f01e94ba61538dfb0e6205bc88351fd8e664c1a6b4c0df0e66381c18b8a7d0c52107c45c8d690015461e06f8c510c524df41c191871d1a3a144e489cb13a24d7c776898b23fa4ba29afc9eb132e) (ReplayFast.packedGroup 6 0x160451d93e51b761a541a693a70c9a3ec4522831b2a062c1a522d1a3135a26744b08a45125d2bf602c87a723fa05b602c85eb0e661e9c69c8e5d04e20ea409d816c878f15fc34c8fb08437366c4cc416d96464c342bb821b0afe1604617848b169600241eb93f1186101666b183c70e6a0164023816d21762bf43ab85410a7a31ec8c18ef5115a3b446bf84251706354263dc04700b20f1c39a8d6315fa1d5c69987ab0a82021c0b690bb062e0bac63d4d33a71a4d9a63dd337130625ec49f8393036231ec76144a3894622b257ec16d078e011c39a875b0a9a34cc5718afd1ac60c5c8b04afd878e2bf402c4ae38e6a1f9c46d8e5d22e21b745714d33878e016402387350eb615346b1816d062e34cc82c9509008e01640b68d6321760f1c39a875b0a9a34cc82c91e705d6274c93f88451f4105b66b183c70e6a05b44e88ee90eae3bd2774c3c7008e1cd43ad85511dd2267282cc7350fce397459186d915c505b66b182eb078e1cd402c80470a9a1d6c2a0853d010e109421191d50f6222b425185d10e620a54028800b02ce05b42ff85fd0886197c34986430f4a0e1c82c81ed2872482ca1c936fa6de25f449f93af86ca06c4140855ea6df347c7fa44a3a73635442458a71094547561e387350a9a011c3ad87ab23aa27429b3c5410ba21a1c39885fd00a2059c00551d59ac60f1c39a8541010e475418d9330a3ab3ba44b88d2d12b536362fd8d8d07b12bf69c68bc715f9358e0238059078e36848ea8d630e6a1d743d88d331b02154400c8977266f274c4e594df1232211493fd18d241b21044a451e792f6260c8c683932a363b0a6b1d1d5078e01640238d810aa21cd43ae87ab1ac547564e883c7008e26746c085511dd33ba44bb51c397be24ba251c4a30bf53e5e4b88999135224a47ff898512862b74047841723863e5c4238723294d474e6319336a18b065c86242e98c120ba2522c06305e22912698cd31219d336e0d882f519b630aa8c6c19d062e43140f981ef051206fa7d0c38d06aa21744858919076e3fd43c082750cbe3e828acc177193d433e2e886870bf617f424f8f2e9abb35746aa4a8986361d92209c2ed05ee248a1e3c9d112ee011c2098a89078e1ec402c899d135a21b4278829f062e433c3ae85d10e5a48721e3c977008e01641e38413151234cc4ce89ad09e20a7c8674d338ba21a1c2fd85fd093e067c0cb821488272a2469983c712ee468c4ce89ad12c2274c4c589cd09e20e34176841324be4052699c3c7151201640238d32a19f274ca7089cb1e0b239c48b4d3392ee2ccc4ce86371a63174434385fb0bfa127c0cd819104292a26544897695d31ccc6a087ab22b12a26698899d078e01640238ae9135a262c4e6886d09e20a7c20b819d22f2272c2e88a889a6325dc4ce8059008e3c1469985d1135a258427882ed1a6134ce1aa91a3135a34cc8674f058e662e6c53d87ab0db21b5c72e83a90276086a568c8451022171c1104a899f2a2a243498ad09dcb127c548ccbd14ef421c32d485186361d721e3c977008e01644288ee514ee156418c87610e561cb490e83c701aa274c4a483551522525c4204a7790a226744978f050e5626b44e984f106aa0e3414f887526ce210c42285c71626272c53b8ff49e0b011c02c88511dca267478287b10eba0c5c4364f05925e26b44e984f106aa0e249b38875053e16f42e3884513961a1c6864ee590a225dc5998ee50f6236a47e14ee590a201640238b331f86156418d80151b521d84395899d0c6e1a1c9c689150bfa10bc0cd84670e061c5432b8ee522cd18de8d183551e0a1dac4d689cb09e2274c1c485c7102218da782c90b120a2b3ca708ee11e0a27927e1c99d1dd324bc8d18b9f86aa4df44b04b3d8632351a428c97715d21ccc02c8047133a2e7c4719183167a42ec428831b10d934c67348d3102ee3ba2698cd3129d52cf623384691f4e135459e4b9f80b21ccc574899d173e15643ab88511ac716dc6b185d1271a50626b1c5b7008e3ccc7e18d63022234527e1c57718be12842c7920d0d5a046c169872f05524e5c2fd4f3380624a843d2813b27ea15dc62f84a10d5a122c60cc5d30bf521461c4885123460d544e6832901aa3062428c851108a26b4644c875125d30668d183550ac615dc250858f29d603f448589051222223c42687cf064e0ca44b089ad1dee13c440885c70b960bb48ea824c978b0c6c6a34b9f95d21ccc02c80470eba39743ce91fd04e20ea409d8b9f0ba24e34a084b9f85d617442bb864329d617f4485817710723cca574c7ab1cba1ccc02c8a7b0dae1b645cd83a90276086c54fc7ab1cba1ccc023875d14f61b5c5cd813b27ea15dc250848b0ba61cc416085fe843715dc250848b10f6086a540c95325ca2a7a43ac29f05ee30623b1c7210e3e1a343734503860e2ba202cc9d100b2140c18b8763265921b686989cc8a07272402c886d0e66011c3b08763133a25dc4e685bf0ce63fd448588b51a222cc44c58bc502ee15642788811052a0b4416a8af726de01c42c743c78aee317c250920d23ce163a02cc76300b221d41e389c9133a0bac4bb89cd23462584497867323190f1e3b1805910da1ccc2a8831b0a82021c8e94059950221b439980470ec60f1c77a855100b227244bb89cd2346258449783550ce60c0c93f43c78e66322202cca810a3a))) (q (q (ReplayFast.packedGroup 6 0x47cc20b8ce516ba1b0c72344b5898612d4379438b871631c28eac0650a15472e33b8185152d46e602989cea33f0d949be5199802a505284ec00521390b6e34b82daa30f175ca2f5183862a4a528b8c4f30ad9458637492faa2af1cdc8b849c38af6270a6c6c5d31b19433651b93f0a19703cc8e550bf8e5651ba85aca29274d157e176855ea13b48e407d4b0b860e2c2a5cac41d172930161528c04a11b351c9584fc9804e48827d0c1b1243136de1528db68367172c0d94f7f8ba24dca27bc5ab09ed3c263d490be9593009c5644ee98e6a4ee2773c5c725553b962d391fe9dc70a648ab4edf852e467a750c9c31d4138960118ee290ab1b7442a4d9b854e494a699c73724d5306e39592ac96b7176471247ef864a1fba0f1c5d503c5245601991e28d8b14648664451879e42321c0c247216907863de87d9140606cc3dc41dd8d1e3b9a0d9c6bb0366183a0b6c6b91405055e36281b7263d02e6343891480b30be461c4053808e01640b6815708a2077439a80b923d2347470381e11dea1d5c51d87750ee6014c1c08a5d0016066415482d08703055c4e641e18e6a15342a08761115a42ec8c0838108d102e605c897680a7175c2438c1b0e62160402940b982ae0164228804702da077439a80b91dea154469989cd165a27245998a3b038208748d186b70b7e284c48c88b5111e31dc4088b5b255e262c1f58a990bc2055433a84951fd102e639a854d0a8214f43b0875b115a108c8c0847f1b360e0476880b9063a07840ed8a3b0eea1dcc96682490016194c86d4d9b8e6a17443478f490e6201440b382ae83bb055c02c84511a6607740238b2d139a42744e44b2d8ba21a3c2fd8ee50bf907762288059008e366c8f48edf063215643b08a3b0eea1dcc39681dd05a201b411b819316593b7e6998157139a25dc555c9ad0d6e2aaa6cdcd3300b211440ab80471b36394e4e689770d6e1a3c2e885fd02ee284c48c883912c20d3c64f4db1a30e41da6cdcd3302da055c4e491a312ee1fbc4ce9349135a3b7c48c4d3382da274a68ec5d10d1e28c42fe4d0d9f92245a58ac7350a8246e43ca4ac5933221d449444a39372260c49d8ee1053e3e8c43a445180b211440ab816d008e28ec3ba877309462c5418c8f3b1a1a067c56285fc9a1b25dc18c89d3139a3bb45098919133a223c68685590ec21cb40ee82d100ae06644e48c3f2a6534361179198962b128c22880590ee61dd451d857f02ae011c58a819f0bfa180c39785d325da0b4416b8405002e1d5c0868577230235442668466962b128c22880591476055c0b68047162a25dc4e98eed139a2674509891918ee211445a89c913963d6439a8b5b16c206a4206853d0eae153400c88c5033207ba58ac9d312ee3bb44e6899d0fde284c48c8917108a31dc4658aab136224ac4d7906716c21984868829f05ee06d4171808b011206dc6d884b9078a2812555ca131232211464447d58532284c35ace531359128e02c8a3b08a21dcc2bf815702da011c25186b50faa2c52522c95b05da4d1a3eac31b033617f4301872b0ba6351c20246b58d6a0c6c79d89d312ee3bb474291a31426246440885f7a63a2672251c16d08a201643b98a3b02ae011c68685f70946066c9ce8b332582255a251c7350bfa180c2e98bc70a9a150429e8425094517de4bb8b33033617f42de8a4488a305b40ab8059008e15fc2c08a3b08a23a5464d86a304863ec430185bd0e56174c3ad8bc70a9a1564522445180b215fc0ab816d008e17dc3ea8319174e427c3b2872d08a11f568d18e850d6a0c6c6d4875d0e6a27344ce89d31dda1f545098919102213c486589ae8fab273486589788bef016451d857f02ae05b40238d0d213e3ecc68e8fb30ef2197c69987d50e6a1d6c2a685f71556323c77694bd1232245c4228db11ac70fac46247d592ee37dc6998e850fde3c2497d80e909e2323c5098919111e204428582950fa934ce9a589a89a3b0c5c976872d0eb93436742816d02ae272452289d312ee055c7768735139a284c48c891718ee232c5b0840d277215dc23590d1139529168d18977133a1fbc4d684f1113a31a448b888b2692142c49d806312d9055e0b68059008e1eb452280850ba20f1a042c6890f5a1de451d823914522bf45a1823f1b9e10bc38c86d5048647dc0428da90ab206f43ad876508ca1cac39680b90182196c0ba8573281102163d686890ef228ec11c8a2923ee17ac8d18afd168608fc6e7842f0e321b543908243069a160404289770fde34cc395865b0ae62ccc396872b0e4228a46b182eb0ea211940e8817500160154043896102ae34746864d638eca116c0f94d338eba1d6c18e845b03da06fc2ec932498f71eb474a8699078e174c51d8243047e35947bf8720948b01642f587ad02da011c5228afd0ab21d6c39583c71b520f2257ec57f0b0228ec5a58779047e2b8a522c0590bd61eb40238a450e6a2d0c3ae831d0afe160451d828b16962b8e3908dcf09d5291602c85eb234605b43d6804712ee1fbc5228e950d320f1c3958a3b0eb608fc121855d0e42113c6b24a458bd61eb4599899d1d0a160451d8b4b05161de438c8dcf069a090c35886e704de07ac175896102ae1e0448c883910220ae42788063125505b602c87a702da4c1c02c80470e661e9c3ad816d15c61d7469c8e5d04e20e1c57e83a90afe) (ReplayFast.packedGroup 6 0x14926cac9ad133a272427885bf1a330a5c9c14d0d8c46365212ac255056d322614b881098f71ccc568d55d0f562c8c90f8ad098970a5c8ce4c09805e03c42bb84a11bae317c2c783490236432c574848b0012085a574c4870426002a568c7ab2aba4d6472e4aab893e548a3a3c61f1f291ad60ce90c503dd130e3478a311c3634720f7c1f303de09840df43098f520c22042c085139d08be2e88f3481bf1564498408592ee037c2e385bf0e4a1c8c0298591010a08bc26189610d6a27243a38d1d13ca4f5c48c8d0d15a11ad60298e0b0b22171c39285bd0fde274c4e589d11c220d7448b44c3845e258426187a723d2326c74244c380a616b42d58591135a39344ce87330b8e1c942de89cb006a27441c486dd06ba31ec4218c88845f014c2c8822f12c217ac2df89c90c2e171c2de84c31f2a2ba2261c65f0d0e278c8d589e4845f171c02985910b5616b462584c30f561ccc16285c70b7a2aac35a822f13611ad63d587330c2e2e9c39185bd006a1ad46238932955716fc39285bd1d0a276c4a595710da22104383c35d1085130e2de8fa912ca08be35a803481bf037c4bb41ff8cc23f8206fc085133a037c60480530b221c1c0ff895d137226cc8b98919108a21044a28d0d1556130c11741ff810a267460480530b2207fc574c9d312924c4c14f950683ff0214029899d01be30242c88ae913a62aac14f84c303fd343618b80531c121d1c0ce90c5037e07ac845828f05a209043978f9495d327ac68691728e0f037c60480530b221ec44b0870715d20c64261855929de1d9430e8d192a31302606f873318121e9c4d68961139a47a464d829f1bfa27249878e1513160c5c6d24e979262311e6238c6f10e93026029873301be16446044e5395c22c4c8e9889c9813274460489ad09e20a7c8778d4c981330244364d479f322512604c9ad12c22ce42ac84f1181224ba06fc05301be16444d684f117a2274a574c9ad053e07fa383c92f135a13c460440df80a6164439985ab0b5a037c2f5895d237600d42518387234630248ba892305ea214449e40df8f56014c2d687330b22258416280df1a8e1eac39982c515d2185c4d7894b0e0e26326a3c0530f561ccc16285910de6188c3ae82eb1a8e26dc4a9893909e240244204d478b5616b43d58733058a351c25180349a8f49ec1d482631ca6197c38c40df81be1eac39986230eba0bac6a386d10f3e0e1c1d482630e32197c72989b7053e45d2729cff51216141c42284f12941351e6a389b7053e3fe26a3c5dd0a72242c42294a109e20a7c5684475a1a219ac23a4085810a273a698ca1d171e40948518525036a3ed25cfd31520e52a264ee868f13c9181e3038ff08fab189454441ff89e2204c44e8831122e0d5c7088996810b46e40ff8977010a26b23e6c68f03ba421c32b40858f9a02142e385bf173e1f52669cb2d13952e7e1588b3313a6272430f8e5313951f561588b330e4626742c887d50986273474b89d28fab1c9415889d1173e24ba042c7cd0b8e16fc15887d514323a1483b862501091f561588b330c4a1f5426189c91a62272a3eac2b11f8627423e6c5ad0b561f342de85bf0b8e1ccc3d380351392272c34786dd26821e7a3e6c7d5133a16b42d5859112ee26b43e6803513a21ccc2e385bf0e4a16f44e489cb0dba31ee436831b0712351c1ae898b112e0d5a3e6c9d1135a1f3449747d5933a16b42d58591189625dc3d587330b8e16fc2de87d5006a1b6425182631392185c76a88b78e3e22dc38c4c4b8f561ccc2de8a191d0a1b4434494130f3d1f5601a8c4b0faa26da625c3552ab61ad44e447d5989624e235ac7330d6a128e3d586d90f3d07fe0ff897684a353cc47841ff894626740ff82508987156400a86291c6a16ec0a081371b3909464e989cd0d6e1f520ffd1b90946267426185910b5a31ec4d681ff069e13c439989d10f4e3b5451082512026105c66986b10d661e7ca7d868f075217449a050139cce2502128c94f25c209420ffc9d10f4e2734809834f1cce07fc4a550139b52272451f898a98f746e44ce859118f53fe61c4917498f726b44978c4b869e312a510c31b1af5128e25189768dbf174435ac6872681128e8dc899d0986164415886df1666189425186b50f5a36a457e46b5936e47244f844a38532128c35a8b968dbf46e44ce86df0de616442618299133a16ac2d68c7b0f5615fc2c08a3b09d62d2c618823f144131ee4db8ff913291b7e4d684f10dbd2b161a7829917be23c449046df869e1b7a527c23f0e3928663d6861718f6404c1e348518f5a189442846f38c4615646a044c3898625da092cef70249130e26187670b220ac456287b1135a2ccc4ce8a19149e1bcc18d861f0ec92b1626185910e66267450c8a4f135a0a64278889d139a225c1ab898b1a8e0c6c8694a4fa63a0a6463489cd139224145084637895213b2261c9770b220a64261899d135a13c440889191c22274a261c4c30b5616b44ce87ab0e661b443cf8a190c6e4c7414c8c69120a20d401a89c9141e23c4131865f1292189438c4a19a63a0d5436fc29918d220d48e146379daa1b7a261c2b1098618dc4ce44c38b22130c30b8d41133a26b4379c355053213c46348d4d106a105c5ef8a4e89870a6429c890b120a20e44228c7710224c7442687ab056226644d0899f11e213ec50c8ac51b52)) (q (ReplayFast.packedGroup 6 0x2141528317033232b40058a1b2592365482e85bb2a462d646d3c47f218d365607982a522a215dc198847f24d932b650d848722fa32f4656917e9abb0a941b991e91aba44341684d5d854a2a2c0d1824528822f4a545c1991475099e39d808500262b44545873304ce55743d58b231992174c2ea8035181716b469444a98d36357a133ca8b0e7602140098ad11aba302c2ea84a904ce187430f8a711f8e29c42ea82a525360b44036834d06de369c7f9859126c632244e644a98e7602140098a8b1aba2b440ce8f93134626846ca89430d66410a133c5d50e7602140098ad10e6629c413384a91f8f0c6486744a98baa174c39d8085054a4a6c16890c90ec201b41b7855d1fe60ffc70e8603095242e2133c0f30e660a9497683171af60dbc7f985ab0b5a1e4c01a834b04be099c0f54f939816175439d808500262a2c6ae8a71033e1ccc39d8085054a03cc7f98c050b2216b41678055010e02847408b3d26f6226a605c73b010a004c6058a8a9b4f27346fe89d124e625226aec7331995136e2e882a5032e136a545c73b010a004c5688f931b4e185c6ae8fc71516175453890cf98be0a947f980f31c3e3014165805495170a9486781971f9a2a2a867d1c9219e43128e4c023033e2a2a862d0c7005203ac6024fc79aba004c7c98da70c2e1cec04290c52392009c867872b0ba61d842ae8fc707fe13a40ce90b91c3a3fcc00551c9854a431c86482d3033e043460250cf8d36433a6aec99d13a613c46d3873b010a004c23c869b0c2e3e4c867872b167a272c5068d5ca19f12ac2fd4fc7a1923bce34d83ff1ac9369e7c9873b010a004c56882a50f62369c7798fc720a727c44f589e512aa4eac8b09043a67222f645e8c529f8f0a943d88da71de60e4c6fb8fc69de70c5c7b5872b1de61d726d3c7b10632369c4e9899d1dda13c44e58d5d9316171c1c984171ab93e4e39d808500262b4415285d11f26185c05c8df50d0e1f8c2fe8197033e12ac34190c7005248dc1d78b59001601c48654f9380261cec04282a50ba23dac12c8683070e11e47c982eb1f8f274c989892f20864d227c9d0c7054a4324169819f023600a223cc3191d9509662e8869108fe32f4a918cad08f209627b5c61f062e4872765c2a5218e4324169819f00ee00a26d3c61d1b4d3026348923a95a30a9464d83730de2130c3b9857f0b0228ec5188c17219203cc5a28755164e080ca358602898717442614a6d8c0203142fe4013802626b208aca3b04164dc4a208573068d004e4ce80130e76021408a86b114da258408c89d30e662b444e6955d0f5629ec574cb23243d2b464e8836519121aec35c8a0f1216241441c8845151313c414b82ed204a31a415c87e90b92172c7b541198d621adc76586c1141a27344e58687017217f43f186550cae00d411b80f115d24aec1568c0916b2050408c4a6d8d6228643788a8913d63bb42e8868f14d92a263788a190d62177435986b722c22a242e88a6d94da195432b849f0416084c51e4a6d8d1e1744378861d0bf60fd45364115822a2464485801312c21cec0428bab13a61ccc37889d1141e32245684f359f3a085a435c31d0eb910e61c78279077904564b0899d087231dc38989d3108a13c45ca81148e27106c435443992c21cec04280130de22744389873b010a004c4ce86f1191210e468cd0531291322632f86631912272a21cc3650e661ba463b8b9310e213c430f8f3506362f144c584171b6a377c30989cb03522154937800d012234641ed84389e6b223c5f8892e9a3331dc5c988451072409464f81770bfe16f4306860f1562106c5034ad195a22732389c9610e2634626fac617045d1c4e39d80850e663e4c0098df518ee3cd44e686170de6433c98987129e6b1cec04280130de21ccc41c899d139a24bc4e8955d0f560d945918bdf006a0a5479a4df592c237d468cc013108a267427889d3139a28644e88607852e0bb43038d189beb2674009873b010a1ccc3788df51f272b444b34f8b806a3d762d683a70f4137d63998df514421eac4e64df5907227441b2892f052e2f7a0b1c163037d36564d3865f0cc62684644c5d110aa374c464ca751ff200d2378c7a727e5004e4b089c9135a26746ca801313a61bc448c839326911bc62df84f1191112467c98c94822b0a5c1c982ed19b1004e4e489611f8e1cec04287a711864bcc32f8d950ac6267474287a70e661dec4d689cd1bfa272c278930f1bea004c4a48281186a3d744588b4d05360a7454e88c911ba328470c86f1083a106c2488114802726b427881c10c5236a43ae892f05d60a5c0478c69113a3e2c8bc88b1106a1fdc44b83ed083a472c5f180131d01470e13c86ee9f8f25847e389d0a3770e9c7fc4fc79f8e2722890c03510ab215415680f320613fe60788d9323713f1e6ca8ff9139a19cc7e39120a37300bc2d690ef1a513f1e33988b50b7e1784598888f1f8e26b28d5c55922eb18a49b050ef890e0caa7fcc99f1ff2268a42ac6dd042221542eb9013890e1972804c5ab20b6121436d857718be286c19f86589ff30d942df8999142207e448588b516623f0e0be8e149e6b16b46044e1598ee211414b9025102213ec27e8fb50f7e183435c87e89b2b1cec0428d9518431eb46104e0b890a1b4c7018a85001536564b08d9513a1369617688451726409485182e3270e) (ReplayFast.packedGroup 6 0x5345158285065e077c06941cf8556002c29e854107a6109c04c80350afe28ec86687730aee0a1419e81ce87c30f84202899c87c30f842ea85d300261534005857f0b0228ec5e38a370d463a545a28753046e180a471c19b0c0510161f085d50ba62b4408a80130e6a002c07984050b223c94741831d11c6306c043955712da25544cb893b05da0a5c0d8800f00c63042741c7350ba6175400580f3080a16942d48035012e306c7418ed49e4b004c39a811507c2174c2ea800b01e610142d285a9006a187c3ad8e8394761dd41018b449b470a5c4b04b0b908a485a202c53d0a824e6c266857687c3267400987350e620ab4155829515a204547418da30aa2153420292bf07c216449f98753147615c42fe8a2b02ee0e1c58544058a9a1cd42bf90cd1d2a1d4c7539397080a15dc1e68ee89b473a0c00987350e620ab4155829515a204546d18591257e160451d85710d4628ac792838704c60cbc18e817711c62c2e9e0896d12aa265c49d81b116153c9674180130e6a1cc415682ab15a2368c95f8295022a15fc2c08a3b219a15c40418fbf04060d1c846838705d627344e98dfd26262fba6d1c735001614f42a08d5d079a0f4c04c8ea70aee15fc2c090cd1b46053474a875521193a0e30f8e098b0228ec351819b0bf9357629e854107a62c767be8576822b004c39a8115054a381c5c187311c06357400591a901e6139458f85a9006a40cc1088b45218e0dbc23f8a1b0cb112b613281f0870b091c1c2440b8e6a3f7208cc4ad0815045608a81191ad12a3e2a688c38c521d6a08cc11904b34bcc46141198026046439785d70bb2002c0798775168a2c741a282110b520eba08cc7350e620aac156800b0ee63a0c65f411580261cd45c18295022a1ec408c895b1346269c4d486b706ca0e4c1768bef0f022b745478a211251046608a87b100261cd45c1829504b225844e981190726467c1768bef125e28849894d9b8d6e06c463ec39317dd09664e8811584b217443478a3702292fbe63e878095d33d445f746c18aee03ac2c74013802626b2355c19d25d9087e28482a305424082009c21f0e76021463d801284cf27c479491f2815b1ccc3d582c48027004c10f85eb015a099c4e489d3139627441c986c10cd2447210fc21f015a099c39d808500262ba435589cd26aa2db67428b6c94ff29fc4f14d6b9296276ca9689d496db37f45b3cfe1129129fe3598fe112a5087e009899d14fe087c6cd4a7f89e2004c18b80ad04ce1cec0428e85054a087c97682d303324314602802501e24ad4086814d1b3a27245b3898a843f13c405682670e7602140098ae90d564d547428325069a27244e68dfd139627448ce8bdd14fe35ac15182a107ca2db410f4da785461efa355c2a506e61e9c3bc86ab1476427c11d8b45182d36569e189e895d3099c5748d68859f0b3c1a44ae98026099c5748cf394ba2732656d35313b92d461528c050692009c0118eb519e52ba639d808507330dcc1528a8b25d902b639d8085002632b414980ad0e6621543d58ae917350a4e15285d90426433c95c86d3006a03c41a492d7218d02b6009873b010a0a94149872b208613947048cad0e76021400982a504ce17ac149872b015a410c6ca923309ca164407983af006a3e741a284c907020a341a6871d0e3626743118755073223e402b8b51187d365627282a516b2478c79247f7882e2e42272c0f3163a369c2bb40ad85261cac0098cad0e760214152835f208603cc0568e09042215dc23f923a815b1cec0428013054a099c65685eb05261cac82180f3062e18942eb80ad24660ebc01a868322a20d145e0838109ca164470e834d0e3626743fb929b00ae474a594c0931d011fde2de82cf03ae0154231808709e23a0444b8e530733469c4ed40ad8e76021400982a5195a17ac149872b208603cc18b862506be00c404a8d9522fa4bb40f790c900ae0d34006847f0aee16448e989a9043624a41c982f716521fdc0564293802632b42f582670e76021415290cf23ce42e407983991f261cc4018809522fa01c48fb874b1f8e1d3c73e828d052547de15290cf073200c4079809522fa01c402b90c905a2009c1a692bb0d62474c4cf89a9224a250a5c8c4f1172147ce4ed89f1224a254a8f3c73b010a004c65690cf054a17ac18b835f217203cc1cc8031012a36548be92ed23c7015c1a6899d23a730fc447890b27ed0e6607983af006a0d141c083989b2b03cc1528031012a45f41678b4516b236528bec0f300aa387c865409580da025402a50b98e7602140098cad219e002c85c84f11339433e36a8211257142e62438013195a17ac39d8085054a42e4018832b0b222d641a690c7095623ac206852527f2225a85cc035075e4c2c0128682a087380c0054cad84ce1cec0428013195a1ccc42a904320122322821c7a723d132b6133873b010a004c65685d70bb235746b44fc781e60a9486382cb08fe015470f85769f273ad40d18243168935761b98a3b1cfa002a656c73b010a004c1338cad1ad2084c00282a506e636146cd834901d61a5460b944125a532b639d808500260a946ae8f931f8e0b4416b8319021a0d2459a820b04220ebc656803100161b940388faf00513f1e863836f08fe32b400580f3143615dc82e95229f271cec04282a51f26068c75a8245048651041a14f938e76)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x20c31282210a9a2b7c29d8b430f5a0452167c00b013a361a110c9d301061894297822100261cd442982a515be0c5c29d8731059e088c57b8199031e43142ed802507ae0f5404082d3069a2744298859117a346f4555cf030ed514c67748576859f00641528e071c0607bc52285a50b5214c4005803501e6015410882ce95072e5c48c88b513922a644c54a45854a380c703873114471394005485390a6020a453c29706ca0e4c1768b111605130e58984c290a7189429780130a7604523c2c2ab1e5514be3d68afc89871da45f088530cd2258a110c0130106189429d8a190e6a08842a68b390229129629e85411aba109451143998e6a37d45c183f523c1088600980830c4a14ec50c8019231a04520fbc53d0a823c7c58e41c78e6a17446fa8687093e1f8caa992bf0aed04564ce89d1125e258414b919e8107045467981150106071ca77939d13d6130c64741c7822a071c00b80130106014c2d285910e6a531c48c884526620e640fb854d0c3a1d6c3d88d1d12ee0e341108467081a073a233c46708ca129427641f78106014c2c894c712320454009891b11c24cc463b87350d6e14bc0fb8d43114e042c32f938b276914be041811500a61644a6387850d6e2464009891b11c24cc463b85a50e6a14bc3ab8c9b0216197c9da8e070ba22aac522410ba4c6042a0fbc73503ee1d6a3c2c1c70026020c08a80530b22531c48c933115a631dc39a87851a86229c3d8875f0a5e4ed4522c5d111d65062453cd430e6a3a0a3c2c7350eba07de3d88d1d2769071e08a808300261cd42a88a4503ee260c9ce89eb12aa54446478319167a210417a828103620d34703876113ba210c42385bf169a1f2c5318c8b0c22071c5aa840d02ee4f5495341f78026154408a808300a6164439a94c7123221146c88db106321d840fb839988ba25f20fbc2b1298e245c465891918ee211445a86b71e2a3c941c689a50f0a16fc1cc82210cc22a0c4538a97226a07dc7f48bd08733381c1cc4f259ffe267c56e878487331adc78a89a516c216fc1cc4f15927e44944bc4a458026154408a80830e6a2914a77939d13d6323c18c8761098618ba522c1150106014c2c880131b2218bc5228e9586323cea522d4c71232211446288b5148a41dc1f58b3328b93646041811500a61644a63891918ee004c2a887351b222ea418c87b11b02350c741d107276936460418115266129167ff8a44822b020c00981150a9a1cd459c8d1b13a6014c2c88d909c27021c90b4d91a346531c48c883917bf25dc4ce892f12c20d3c5ef4d1b8c5214ee18d8f3a822b020c0298591022a346c4bb899d139227344e9892f131638441c685bf05ee0a7c7a289190f0a14ec5e84d1b8032346c6a5c61f062e1ad268dc97713a624bc4b08e11071a465a29dd22f108a403208ac08300a6164400987350aa20c6c6ee81c1022a0ac44e98977133a27244e6898b1c220e342df878507d624645e881b5116a17942f086771fd10e662068543012e002c64588ea822b274c4bb89c9139a262c4b08e11071a16fc3c28b791232245c7a28411108a213c723408380261cd408a8083073215444e98d690a76346c15285b70e6229c497f8591277e45ca68dceed262625846fb8393052e2fba656c9e312d6352c4a9453b822a020c0098d6913a61ec439a8d7b062e14ec2c89173122e30a65898c11939a27444e58daf12c114ee04187b100261cd408a83991ad235ec18b855118be375c608800522a214ec5a24c118c3e1cd46088b150aee03ac01484af0956180c2fd8191241130467be8a71013a1cc4017813f1b212d4610b83468733020c1cc8d6894473df41f0d1a10aed0e6608a80830f62004c39a875b0c3e274c1cc85912aad0e6600987350eb6350c30e853d0a823c7c62f857701d603cc7be802914e22ea42578731055628f2041c11500261cd41f082230106274c67980130a9a0e642c89549123222d44e489cb133a27347ac898a8733004c2a88735044615fc2c08a3b0f9228dc040840d07311f264e586e18726073a1ccc5510a9a006439a8ee90a8a0274017813f068e55f45648a8d10ae06fc84c4083822a0f84009873501060e642c885a9013a150c20683d08b1731dc5af43d193a6552448c8c771dda3a1430643998a8235747be809d0aee00c48d041ff88ca0f448b641cfa79230a2041c99d022a0f847428013010632b41cc81cf0b1627ac4aa89e522c207fa2c5c5910e6a1b842c58373182215c45a8458b97fe162a370c2eb0632162e6568eed1d0a552448b858b2092246c4708919107222d43e48661267a178c709829717c6288a2c5d1251299073e39a853d0846002c3708c11039e162a608c3731bf5073e0e78bff85da3c52370c73505d60c640e7858b92da27ac4aa89e522c24a221ccce850e6a18bc4e987611dda0bac18c8393039e1644aa48919108a31dca85860d15d6077a0e7c3930a82021c0e781df26860b9a0e7ceed1a35020e1cc811507c2004c18d8f3b0c52274c39a8fdb0b16020c0e7800907aa1b8429e80870b222b46aa48919108a10161c98404839f1cbc2ed816902e6073c2d285a9006a28ec2b887750ee64de47ce440583be2582197d34f12cd077e1768bfe839f14f42a0842901321dd401983af0685020e009831b1e761cd47ed8731039e16a495f87730636160451d85710106) (q (ReplayFast.packedGroup 6 0x4db25a8c0f1074e00bc77982a51bae317c5a841138226053279dc4a709d93cd61c0871a9e6721140ef4f2b9476375a794c3af1de53c96017800b055a3bca654cca90efd3c5675a83489de73cd41a54ee992c626bc6e589309da34d7c4d94e8384161a3432b4cc581e633126eac0251ba937d6330894e9b83081c1a44cc5a6ae33126d8c09f02a205126cfc29712c522a62e088a89b2f0edc13a9159049136462bb80f3067a29c43984d87882e401a6b5c4cd08bd29fe53f893898f327c44f4895313c6551c63c93389abb27ac4b689550abf0d9414081b10abd34ce4f8896b12a630dc5ff829703622fba697d2cb10f112464ed89e912d612444a94cf3852e39622c5c58b12152dc61568b7087330e4c14b81b10731064693781bf0322367c84581f2993707d41394c21935e2634a51894a97a3365c3c141a7848a069a5c5c23b070a0d2258ac5d104163ef432d4afd906a327a519ca19146617ea53fc9351f0624c2370c4170dc1291609183b8943317fc12285fa91770a5c45cc2ed202d21c60b780f122a2364c005416f805e00c4877405386363772009c0130e6a020c2d3805302de1534a0b8541081a1094211916b0f4e1eac3788035074a215498491510d62002c1558af71b824d54742834d013a346c1e48b5f117e14c42f5cc25139514c653f89e887934d546b589d682df004c39a80830b4e05bc3d58f3720b21d6a0b7c0130106169c0298735079217ac37885312012088c45d816f054a3a54398809d148a2b0c58a800b09aa15dc0b493090666043416b416f8026020c2d380530bd61bc42988c5f00660a3c39a83c92012088c45d816f13924d5443889610aa20274561840d117122ee1e480130106169c02985eb0e6a14c480489c904464d5437888bb282e07dc50c88711e3e109c18c8dfb0aee0ccca1748bb8aa21d4c04e923509aa2b0a438c5a7282e15042068427010e50bc1c38871134e349c4ad487192c221c45978b8a90e30a5c4c8898f05da484a0b7c0330b4e1cd429d81f7003202745618b151a6613542bb800b0fce4c2419e87570e6205bc0f845318026020c2d380530bd61bc41e48735006a0e9442a93091d0a1ac413590970b1e1284298840d21f2183439888bf054a30a2378c03114b60e9c7fc92a08bd7169c39a87a71a7209643d08f5d22de2a1c26885308793004c04185a700a61cd43788af718be17ac45d83c9150646e401a43c98026020c2d380530de2317c45d91cd042e0f2453888711bae2d12541cb8320b60cf458f4a198b4e505c0fb8541084e20ba45dc6f10b4e0e9442a9151239a29c41e445eb8026020c2d380530e6a2bdc378861f0a7607dc00c85eb117600cc0df926f0eae48d426884d50a6122ee2d38035074a4c2472e90ff04ca43aa2f5caf7006246e4799453793d619cc4ee44e5a3ae25b21e4c73515ee1cc415281a10bfa350c51e43998d6e2fba0e3c96b052e25ac49c82f1190d020e0e380530b22020c4e98b9705932464133c845022b48344bb4083810604542f58013038e014c2c887350c4a2b7c11083170a9a006435a89d3172e099cac8891684cf267400c86b51c0e07bc0bb89c90b7e2a0a08ac013038e014c2d285910106045450c87ad168615fc2c08a3b15fa13ac5a586250ef208fc38e86b1273a2ccc78a4115822a0884997939d1666470488a893e8443189429d41c78106071c31180130a9a088439a8c210ec20e6415290bb06321cc416481ff084a108c1e484a50446099c2ed85910b5200d40b484e5069a431c2748ed107b62f444f28c2313b913961528c1701d621e21e4c2a50e621e1400580f309ca16a429b803500aa0b2c43c42c986320a942a687350ba216dc2e984a5001616942d480f3006a21e486382c91de50e660e380830026153439a86230ec2088418e839911760f22647d531133d22ee61086230a9a1cd429785a50b5222ec57b800b0ba60fd47534af78baa457245dc2ad01e600d46eb8879a4360d22297c5410a7a025c2118a7122ba002a1ccc013038e153439a80830c461d84110831d18420bac37483990f0a21e42c888bb00160ab407980970e62150c02a85bd081a015c297895512da34bc4ee452f8c6a326c29748bb8bae121c95f86d5206921e68bf854116aa20ba297c9a712d6254c97589db052e06c41f68ff110862d3441b8c9517c639fc75f41c793a6020c61081c7191e004c110852f0e6a0a9439888bb10f2004c39a8223054a1cc461081f718be29142ed816902e62bdc91d87570eb212bc2538cad8e421c5c132828c948b0f5c1ea8530917721c443cc591172e246463b8bf490e3175497f8a708ff70e4c9e441c7991e004c110852f0e6a0a940418c21038e1e147018a450b2216942d48cad13a626744c58df7125e4c4c4a489c900162e5c00783eb006e246445d88b5111e1fec4388879016241a483c4cada3e6002c01a86b104222d14863868b08fe1962647c013044214bc39a80830aa20c643b0861718660a943c28e0310d223e2297c9d30106308408a8221010630842978013195a1544453c735114e2582429c581169514be04188530a5e0452429c0830a5e004c0e387350f0a08844298c8f0b22326e4a4911512c1323e00985510e6a14f42a08c5f1e3e025c04c9233001615dc2eb80eb2575214e4d389db132a0fac975452f8f5a0962110c0130e6a) (ReplayFast.packedGroup 6 0x434c176831b00a61d844e485bf0ce62844771890b00ae22d4645851a818b01bc28d40af80f60c640578557063227dc062876085970a443d389d10e660a443d387ab0b4e1e3c16589070ba21cc414a89ad12ee24bc43a83890e0d291e897851a920f27442bacb7d0ae914864858b1317261484717486d9f863e3a2bac9ad12ee24bc43a853186aa241c421452b8aa61004682857921ee13b422f42cb8e660a443d387ab0b22169c2d582cb135a25dc4978c1109473d2c43a42cb8596128c19980191a95128e00b886d0aa6187486b857909d90b2e16583330a562732199c55316710b2e99693551d0a14c2148c2cb0e66291c14842cb8e660ccc148857b09460b2c72e879d008e0e1c36e875b0eba0ea4175813b0aee489c4e886430ca219342be851314660dfc2ba8275049205dc47693e7290619cc6f548eda346242c41c905912c115d62ba8cb710b515d6815896085971ccc14885ab0b5a2a843998575153e0a443cd82cb0ba2240a165c7330aea230c148879b0b5a0ea44768e1f0e6609a456584a316460b2a5bec9c90ce627325a9cff512ed2c8e2b889030a2a1cbc2eb9408859715ec3af856f05d6196432f82cb0a36015c4e88b079bd6468c48588391a262582565c5d91205128e2ba82910e660c5c620875f008e16ac2d684a3154353dc3cf45758e660a442ba8a4790aa3d74523905b0069291e42a8f5d0d4e291c3ce46a78db629d22bac2910e6652ac39985751542011c199857b2872482c8d182910a0a158c1c3879b0d4e154c559875f23362c1c175831d014a4a1433992871dc64dbc080803b024e3a3a550c75b0eba155c18e46a79542155c353875a95430c743ae86a78c5e350c7bf457591da0a4439994ab0d4e15d485d8e6d002d23b675e85a726361f9a353c2910e660ccc99185750aa61d6c02385ad0f360ea413492270af215bc48184ed0cb21cbc87b84610bdf0e041228b7c8aeb4c8c14887331c0e10b42ba85d111da50622bac33305221ccc317875b09461e749f286dd07524654a08813b0a2a461a251c5ad0f360ea413484a28997218c16586588947489c2b789030a2a19643978383848a4ea2199cc7b0522497439986d10f3e2c8c251826904c63a4478942cb90c617bc32e42918e660b2c01880330b562c8c72e879d0af60e1c54386b1099613449e88577244e0e0c6c8833d06660cfc9aa86a70e620a442208575153f155c7ed457593a225841b28413141e242c48888390f9e365a220c31715950a462bd86a7052209240b481a50bb6451c00b84410aa63802220d3551d0a14c474284410aea2e1445f85eb1391110622089af23de26c22bac9911fc225021c1c2cb0b561ccc59191fc85971ccc16583830dc6487c3ce438385961ccc7c58a9f0aea155c6a0857b0596487c1c14a9f9e6e3af22bac2cb0e663e2c2ba4a7d9f261c9c1da457585961ccc2518575015a29f43acc3a90f3604ec2bb907f07c115d616584a30e6615d430b875d063a1d6453ed21f0f411d661d4879b153d15d616584a30d6215ec92e8e8519fa15d429c44a38e6629ec3cf85ad07510b2e165925d0e6631ac36c92350946098c45b857b0c4a185c7428cfd092214e22baca7d12151246133890a859700bc39984910f3a1e7c91a83a516a615ec16585571fb61d7c5d4875905d6468ca1c805724160d9480b42cb84c60e9439982cb0e6215d42a9875b0ebe1d6431482c3063915d62c8857b15410b2e2c883a504c615d42bd873314e21a9c6bd85530eb61d7c3ac8629063a0b2c1669379244d35ee2c88aa1a04221b22bac57b0e66401c6338ab326c653d443680190c3e35ec6a581ed05d625840bb8aa11072242c60844918e661ac4138826b0f42169c2ba857b0aae1d64037875f0182015c1758ba90eb63f6c6c687311e763b549aa86a7092203142bc857109da11842068e1d00120abc1a3834d07923e0e2c587709e7710b43178d430ade3a2c00582ab02ce50e43008f832416197c7714d8da1ee29c4353862f018a489c230802709d91d663ad857b0a363fe47f4457584d6099401790ff04e21ccc802857b1e761cc42ba855315661d6c3af86a7018a4a04161851a8aeb1ccc79d802f0d6209c487f826504d640143d085a7085a006439987310af61e842d38fc7206a0a94155800b1b1a1a9c83480c525020f643ac857503d248941a35069803207b49128571068d41661b282b69b1b187c1fd8a191b1940d62bd90209f8f164443682a505563f1c005856f1d153cee017827121fe099413590050af61ccc3d085a71e76230c017827121fe099413590050af61ccc3d085a70e5e3cec66f90218032408418b81e90332489a810c5910b4e408279dd0f7002e29c435390350aa6119c0628f3b08c140d6397859119be21b2802c7330f42169c2c88b710af64014803cced200e4084461c55311854086a7a936306aa2584a7589110f9e2fec45d83891a4e029c49750078af60c743af855310d940163998c6715660064802861f03da066c91350058e66319c559857b0f42169c2c8886c9ff31d6c6a1851a90db53d44369362956718745594fe98d4e03127eecf93082e1c8c6014fc79d0a4b149aa89491856258445f8b4d19293e4e20b81b105f6023c8028c149f0725f449f897b13024a2c4ab4f51890e464a7a2c971262225bc4bc897b07d64aca6ebc5770222))) (q (q (ReplayFast.packedGroup 6 0xa5c37881770576170c61e922d113a00fc3f646f192d601fc0d687370de20e1c38090a325e20a2c0d48087223e52d2378c5c70e6e01fc98487a10d621c14306931f185610340d489530a8a14f4a5a80bd03d514ce39b807f0f6a352437887a122de2a1ca2884d10a8a152c58e43a38a66264c1d180470af6493c2ad8c29976e2752566c28b033207ca4ead2270a721db48e4819f0baa174c1a68cae8ab715ec4e845338af6562c1d1c579244e15f403f83a30a26146429982a5218e2b2455b93db05a60e9c95a8199029a006cacd4533874601fc2bd8579244e264c2ad81ad0a664d6c1fd8b8111ef002c43dc0f3198a21ec2bb84c50e3608d411f8b448ab715ec61443a380fe15ec2bc92270afa0e8c0d688f7218e156c9ad8acd0c05156e15289f51d0a23d447d8b1314c636342ad8e851362263c4ea82f9082e378c69e8b049b1b26dc4ca89db082e0be460a8b0512a634f60d4828b25fa06640f68315003123de03f81ad0a664d6c50c86030ba6115411b8b45244514ce17c874111ee14cc261c2f90e82130c47a45339d0a23cc50e88f505f226dc4ca89e312d6276c3619025082e0a5c2998b0491ef23ec53188f5162653b447b89b1131e33944ea43a380fe489c2bd899318520a946c682f9074633ec3958e2e87470e8c7e5865f1a7a1d12717c73114e236369aa873d1a7b23d447d8b1314c61da4a144c2985f21d0461488f4970317540ca85fc932716ac2bc84eb244e36342bd807f0b4e16b40d68e2f006a264c4da89e113da1b641438b81082e171c45b871b12fe0d543c9865f04761dbc1398d3d121538be6c6807f035a16ac2bc84eb244e15f42bd8a490db20a1c5c0871b0d52564a5c0c5ab0db20e945c04e1d90f229226f8c28b03e6091438d4de39362263ca51894c841b0aac01a820d1b2f29d41a14d8d80fe169c2bd8d8d249e273a6c6c571244e16ac6c68a752af936362d385ab085a322c2b78e8b0b5a304401a4c8b80fe15ec6454d7b93b625ac7f789529adf03bc1f04b6d9c822a8a165cb6d0596390c4f089d912a24a244b442cb91ea23ec5a688e1059534a6a7392ef1a3f21d44db4d1393d2278c86889da99fb20dc589853926ea276a65bcff512f224fc84a8956992f27644f6895112fe378c4b44c8ba6aa31ee2f489ce976719845d94c6b80ea2ada5f4d36b144f289c5f4896498771db44ed8c3592d64b948404c11874a4c5c0054a2797d2289a605c4eb0e3519a64f089d90cd227b25d4c9db26d642225c0d2270af215c4101828709d63cd41a34b6d93ce275c4ef89671876253a5b3c8ad09160f84012918a8a5f14bc4b04ab7854a4f6c1b78237069122e600382ad01e634a4050886d8a2a01522d1c3a701e236c2297c297229914ae5d490d8879315ec9408cdf22a10b2e4e586ef267a524c61a894885233e9c233420f8a36240c037820e84470c04490407f85221e9c4e882cb05221eac3d387330446169c2a48db90de21034436807f094a2dd42978423015e45d42d1803526aa002c1e483a5041a0aac98483430d620d347c1407f8596088c2d38b4705221e9c3d586f110da36e420680870a921ccc0fb80af0b4614ac57b805314e2002c39883fb052a40e402b807f06ca22e203fc93d284e2ffc03f452b9b7214ac81c8057156d21b639988550f0a21b255bd3550e0d22ee1b288ba8e0f25842bac365141e0a5c1768ab68a570f34595422385960a443d582230aea154c30e84011a0a14ac2d58a7101e615dc8c08d6a8aeb1ccc165822315ee0a443d38b6705221eac11185750f4e1c1c4e64acb8aae014a2bac73305962bdc14887a7054a02bc39885d3181629c40508b80844715d416582910f561e9c3998c6b0aa64d5411180af22ea0f247428acb16d90f269b583c895972b2c4a6913d12c92db65ff89d712ce3e6c4a742238446154c5b6935525020f6c4e4904714aa24346084b6da6aa0ccc5b68df71d0a24d44d989d713be253c04781b1184a210c45f82e505ce3b9c30882a307220a847da486d806a16ac36d84850cda15dc2eb94488aeb0a443d382cb0e6615d43d5886d18d71e145b3cb6710aa00d4611c5ab0db61214336857701e637c25d4c11702992d9e01891b8944716fc14b8c150306473a436c55726aa02bc4b0870706ca275c4ef82ed052e308c64b8de08aeb0b2c14887ab0aea288c4e689ad1392258450884130b7e19cc1b2890b03f221b2511c441244d1c1e4d6898b1396515c608457585221eac2ba87071392258489e89488e0f0b2c14887a70e660a94398870710aa1e147018c0b006a16ac511470785221eac3d393550b7a15d43838acb8d662d9a383c9331362263c53e894c8aeb24d44d9899113ae253c2df8a7c859715d416580470e66155c3b0831b05221eac3d380af28721c1c90545758596011c14887ab0f4e1ccc2ba85491d1a12945918acb13a12c8e2e88d0495971ccc2a4876105d62d1c0438977053e0e2468f918e8aeb0a443d389d115962c8c14887ab0ae92c8e2a982cb008e0a443d58733080214ac68285790a3600c499185d114e24cd443d87a495970a443d589cd135a25dc497898b082e0bdc43a808f1086211c42488451626298c418885d1fea35bc3758e309543001c00482af1c0512b601a90ff0959241e1278e1485970a443d587a70e660b2c4e88707815e155c4e6897712c2) (ReplayFast.packedGroup 6 0x312120c2f3041e489c645804711a20bcc4819281007e151c645807f0af60904358858b081a23ac00581532b16279c4b489d913da26d4a0585bf0ce6242c483890c8b17325c39e89d913da162ca054c9791ea23ec5898a630c1a16fc4eb89791bca276a120c07f0af6083c64582f3185e15e42768047244e00fc934842f0016302c74d818d048229dc0d48c9712d227b44da893728160bc40479138995f211489d4c978e7a23d44798b13143a325ca418de512ae25cc49292032ad5325e4db893912d60c2cab54c8b85e6083c4368b3b8af62322481c20f10da0bcc2bd8579244e00fc03f85550a362c1c0238b23185e13b459d89030e6e45ea617c031090a464a59dc04700ae13b486b845f002a103421790f7090e235c3588b3b192e279a59dd1a30e7a23d447d883714c618345af8fa912f2276c1ad9088960f0bcc464cc23119121b6179857b0af2489c01f807f006600bc42a86dd09da011c7bf8903160e001c6a4872b0e5a1cdc46b80a1085e15cc436845e960f0bcc019802f10aa240c02386dd007e01fc7a892810016151c84d842f048a090460581b914ef0c840f54903808e00fc2aa851b08be11a403780b31ea232ec2174449885e117a107c5ab0b5a11242bc84ed041e00d401f87c505e615bc53b92270b56169c36e948512060e0412285d721ee2ae46174a77a44e15f42e88f7f1f7a2cec36e8a76841f083c03f857b0ade15c491384490b4e0bcc52486dd290a240c32f872f0bae17640058e1f00aa015c4e88b0718930bb417c8968841f0bcc01f855514921b7448185d9041d30be179803f00fe302c5248bb5801608142ec82a7189128063109254889b20dc8d182f912c225dc87689d0889316b42d5912105e701fc4e7803f05e610042bd8cf885e7113417984491402011c5da872b1432489a5dac0470b6e489c0cf8a190c06174c1c08cae94030bcc2bd803f089a1f149aa8a010e6e1cf447a88f3162628743b48d29130128062bc857b05e6112464586b1254230bc8c9846b14022ed2645c07f1a91113603f844d139d282e26683d307c111362bd82f3089928069aa8b1311961da468942f388920bcc3b88cfb054a489c1b78db508c2282c01a477180fe273c2bd930288c30e947bd42f3889200fc03f8c8b0802489c2bd82f313c2279c4f68663198e171c359890b121a31dc46793390c76254423586210aee28640798a7085e71124645803f0802489c6cb851b05e6282c079806f0aee4604266845f08c2188400b42f3807e322c2008d970a36015c2248ce7198a1dc432f91dd05e60a5c538860102ee2bba3b8cd97191600fc673922714021cb490a8db50c42390c53a88f516261dc41a68343040600d2500c449198a322c01f840119ce489c57b800b0ba628643108a011c85365e2248c8b007e10042bd922700fe22e45058de31bae197c395872d16ca180431088af0486365a45cc03f0a8e155400288b8941700cc01f840114e2282c50c8195040e0aac96d4de399162f5c6734dd79a9245bc9384ce78af6489c01f840113c627a42e386b31bae339c4a94dd78336188450c86030baa174c1c0823b1c7136d61d380f11f3934f63da87a2889301fc4e7857b089234f439e88f51626539c4e84d3d8ae2489c152836f1c3911262bd8449089b1cf447a8b13275a2742224d227007e322c20085ad0b56113401a83a504062dc4940856f244e00fc20083a514e234f450c84491d15113664585ad0b5600d401f84010aaa146c037856f0b5a169c03f83a514e234f46828e8b0c42113464c852a8c7f428431f4cf987b633e45da4d8da18e083269ec571244e55f46084cf9a6aa2d345898769265532de33089cc98532c4c65b4c0b8c5a42da58ec5fd0e36097c843455b8ce60d6201fc07f007e273a27ece83244d00fe01f807f0ab61b440d68c2909fa00c42be92270af236f474d84eb0e3608d411f823d145232ba27ecc290ab62c7401f86d109fa15f49138dbd181630f674d8033090a375c00586591c4201d48439472985330a42ad8b1d2b2d302e2ad807f035a00fc2be92271b7a00d401f86d109fa302c3d2872b2901302e131857d0af236f46054c29807e13f42ad930d13a12c7601f84fd150f1b449138c231d061cac53a87a48cdb067c59d455b8cda52642ad499381de15da46dc9cd19f22722468c5d114311fb687c8b730bf51c164d68ce5139119b601f857b0e0a19b436d88c88cdb01fc01f84fd0af61ed46a487a30e5619b453a470580fe00fc36e84fd10aa15ec3da879d0f461cac9a0865f0ab61cf447a8b1316a51bc632c82350e3513f603f89cf0af613f4a5845338e7a23cc50e811489fb16b42d59121007d103e20b808f1806103c6da87230e4e13f435c861114a60ece1c88a068747210443a88d112a100fe01f807f139d00fe1d189930766011c01f857b00fe130c61489d089871ed446d43b3874600fc152903f0af2431c39b857b244e264c03f8533035a0ecc871929103ee14549ed82d303320c8a01fc57b2b1601fc2bd83a30e6e15e491389930a6606b401f84c307674d6c57b887b0016174c1fd8a18807f264c913857b074614cc03f89e312d60c143a188f511f623cc41b87cb14c62874378803f02ee276c64f819b0e02254c1d98fd6807f25ac18289950e8623cc50e88fb14c623d441b8b4d0b8e147410e85050ac6)) (q (ReplayFast.packedGroup 6 0x28c1568b8b10f50c7e8a89309014503d64fa88f511e62d3450e8ee9270a514a066c0f5083e01fc01f8095035a15f491380cd0d522e0450c86030ba608f4005831f0dae139c38d431f9ade00d2066c0cd04e715ec03f858a8407282c2bb40cd883e033403f8095007e06b49ad860316ca489c2bc81950ba623da066c0f5083e01fc04a81ad019a15f4120820304e61b5c2d1803484e701fc01f8095035a107c10180cd0af203d42bd81d104e5080e04a857b007e22e410142738642489c2be81ad006a139c18f827325010c7e00b84630842002c155820705e70bcc6fb896913b227b433483bf2aea2542179c9f511ea2c4c3c5834d17d20d0c1c3870084e7139c1458df10e36112c1c2823b09b215cc65291de819b107c03f803f012a06b42aa85790406033407883a703a215dc85e87a114161c0c22f4203998a03cc1018576819b107c04a803f00fe06b407a857d0af603320e8c0f1074e42f43d240cd8aaa053401a84e708d2117c00a840d03a22dd418f8057014603320e8ce850d5e0be43a088f5162620dc0e88a27150225aa101c4e71ad503d603f80950af6107c01f81ad006600bc2be9227040603d4003939b07c2035499a820f048209cc354860302ee066c6fb8f1d11da53aa139c2f306b1090601f87370a8e1292107c14d0aaa090207ac2030af215f40178033083e01fc04a81ad2326122c1eb8a3300fe00fc04a81ad005e107c10191930afa03d4505857b041e09cc04e8ac309450bce4fa88f511e62c4c50e92ef0a72241a139c5551eed083e17984588407025491382870afa107c36c807f007e06b42bd83a504061e94139872b0e5a06a450c8461069a0e0422a871b041e0c841e4845b03e6273c3c5c9f511ea2c4c61d420f8aaa146c02b820f0d5f25a44f686690ae9083e17c8741041e23d400a883708ca41b40e844598cd2232220fc41f08b201d4154807f012a00fc35784010b5616b401a86d9035a489c14383830e321e2c6338cec88b301fc01f841f0b5616b401a86af000a001c60884010b4e15ec251857d1f7e02542bd841f000a16ac2d68035000e304491382870d5e1464289803f08021b642d3807f035a176c22c808700a21cc43c587990e3e1c64229823b21b209cc17581a9105a25a44bf8d2d13d920b68d1882c8ee300540f6445987fa00a41438401211e03348cc845908a60bac38d8e850cbe23246bd87710e7d23264b4897f13b23b644a84771985223d2357c41f012a00fc35786190ee20aa403a9227070617ba3b8c07f007e107c35780950c3216ac2d68035000e00142bd857d244e304435486030336345c4e746af8b5616b420f8035000a001c60885a70af600fc03f8903094517be0cf8602883f107c04a803f0ee229c43548ce88947564c4bf89ed136a24dc25185388b1727244e789f511ea2c4c4e589d1162e25da2adc2870c4e06e40c681ea8a2f0e94abe435992fe27b4334835885e7390c67e88f48483466418f80cc841f390c47a88372a8207446128c3483a3367c5d4409585e600fc03f820f08020ff41208a4903a20aa403a857b1192011c28b855b0b1600c40779227012a0154289809b0522294c00b458b806a1b6c61e92268ab700fc107840107fa09040e882f3149215ec28b807f0dba2d54583451797f21aba0e8c07f007e083c2008a4904820fcc179858b0af617bc0e886b10a2e46ec00592270bb2381c15380230412064c39b879702ea4b7c0d491551b62273406a8a3512fe27642ad89ec946b48ac95b89da8a2f083c1208a490bde0bcc2c5803483a3083c1208a490bde0bcc01f83f30af6162c03f80352376002c9139377008e176415380230412064c51a82d105ae05d496f851703a20a422f7c2f3007e0fcc1fe857b0b16100401786dd0016426c15385ef0d5d292612082f30b5616b452482a900ea00d436e8bb497f3091c1228ab8976b489c2b783831c75292652482f3007e083c1f983fd04822fe42d685ab080201fc36e800b21360a9c3578247048a430c5da8c0c97f347a4005878b1c0d090603f820f07b600fc200857b05e623241204b558e563522583d481244d232642a88c8905b1cfc80088f28b17308c6174241ab16279c4ec89ed0ce625a44bf89d913da51ec823420f85e600fc03f820f244e15e42bd82410f8a162c00382a900ea146c2a3882d008e23441c18a53160e1b6c61e4b0789da10bc6054a5383322ae41a6932911ea23cc5898a1d0eda4bbc483cd1f130120b642a8c232195162e12082f3007e162c39b8b55281d162e01f82410f8a0bcc107857b0af2489c03f858b008e30bc46884ed105a1ac4483845f0a2a294a483c40d120e279c4ec89ed0fa319cc2df87d0920f1cf447d8a63120d294e46888eb08c6302c00581990bb20a9c10482d503a205d2483ce4d0c1921b65af89da905b489c2be9269001610bc2ec82a70326082422f8a3517f1162e2bd82f310aa2c1a120c20f10da0bcc2bd9227007e0904464804711a2162c39b8b750a8e20b42a0458b920e01fc179820f007e0904481857b10da232401b86b10db6162c01a811f2b1625a44f689b5126e502c20d841d12160bc40478a07195d241e03f82f3041e00fc12089030af621b446489cf120e0e1c69e4907a3461cf447a88f31626287448394831bca255c4b98dcb1249241e4db893912d60c2c52949038aaa) (ReplayFast.packedGroup 6 0x23d447d88f3113a41245318a1d09ea5274306840d15864814043898b05c610541d9424b939e092c13594b086a325dc8b189ca8657278c2e38c2684d700fc1258033019a21541d2826b0db206b43d2872b06560d442fd8d5109561b021a8c6a90d3603ac85e432b90aa4c0a135c24b10aa083c39e88f51626158c06683a503a21ed43d087a30e5a09ac1a1834d13a22734644876a83a307444e6424b819a089412541d18e7a23cc5c788fb14c623d44658b4d1d0a27244e58f5903a1089636c81ad04490c7e2e8868f290228ea125c31f0496147401f8085019a011c4bb873d11ea23ec479883714c628741958d1d03ba3aac4b0432b8a3a00fc04289cd12ee272c9b48ca08497083c28e803f063e0214125877b0ac604b6278873d11e62e3c50e88fb14c625dc4e493690b7e149462b8ab102590c7e18f89ce850f0a941b98286863f0c7c066832b04d61ac410789cd074a2dc45388d8510aa272c39e88fb11c2298c27888f3171e23d42e38ab1170e171c3898961296e2274126829b053a25240018c5319e2221433284e086574fcc1d287a50e5a1dd4143431f841e21542b1831f0d62272c742873d11f6298c5c2873d11e62e3c47d8a6311ea232c5a68e85139a07444e4431f89e21cf44798b8f11ea23ec531883710aa3a141d2824b019a1e943968287069a0dcc5588a1d15122582112c7a9044a098c429871885e70be43a288fb11e6298c50e871323e10a1e2308a3a849b188470442258db21ea43d1420586a21ef20aec3d3232503362d685ab019a00d2072c6bb20cd033601f85910b4e033442a808501ca158c31a82051332269c4b8835507120be44fa829f1e2e23d447988ff1626213c50e8b8f0f9e089419383291c7a057477f824c840b1cf44798287143a26b420e841b23e225da072c0cd040a240407242738d1e386c0ee4205840a0bcc2d389ad007e16442d3824b019a2154042873d11e62e3c1398a1d26d10bce01f85910b4e033442a8085050e1cf2139d31112e6149429382f90122024c7da85cb054230e2102c0cd10aa169c01f8085049616444cc89a312e20e2417c829f0e8a23cc50e8b8f1c7a0b8c0da809101263ed47a385250d7213ec8f840e58dba2e7a066c03f0026169c4d685a7007e033404294b10b4e00fc0668085040a092c2c88309133a13c417c874111e603945c7897b12ca3a041c480911a61039601f8205019a0c244ce84f111e6171c4b090fd12ed03364e785a7135a081407280cd035a0bcc98182730b5a16ac53884a92392363486242f393ea00fc2c880e5133a23d44798b8f1e722c4c27889cb12c2274420d8a0f11ce0dac338866f053a0a6c51240e5874a0392143c8f3171e46b2139c6d9074a03cc5b88b3504be431c2748f34840b00fc00982048493311c4904205939e169c4d689cb040a2732120c77712ed0816107873d11e62e3c2c88e811e7223ec5318204841f00fc4ce420784ea326a102d33b145907462788c0707ca19ac6fe8ab108ea2ecc50a84e0834b26445f689d681cb28ec2b88a2a819b169c01f8591139e0be43a088f3171e01fa04ac9991346377c4c2407fa322267202ac99d187e26b201fd227012a0334368857d1b7a3a6c93481a5040e15e42bd81d1041e00fc00580e5055201d402a813f0f4a1cac95e8657210e2ae201fc03f012a0334368807f035a489c2be8dbd040a069401a420f819a069459d41d1819a081c03f857b03a2562c4e7420589ce121437841d1950e02520d2c20700fe00fc04a81ad019a15e4368857b005e21542be92271b7a05340e892691c4a081414392750b7a1cac39785d10ae61c6c00587a5070e09040d2807500aa02843e2913f24220f6c78e82eb041e25fc4da95010745083e39f88f5169a2c4c9f385e502ee318c55c41a586fe09240bb820f034909062a38cef0a8210fc7d2420f841e155403791651b92021c17582410e7e25a44bf8e6913d909068d18a1e841f273c05089f500aa23d402b844c840f16b42d58035019a0254913856f1c4907466de94ac81eb0ae449e40cd883e03349138579007e03d41f98519289e01fc2bd840103a2107c06692270af200fc07a83f30a32513c03f80950af6144c0d6820728ea1b6436b8577115a37646f3908f227e0bac2218f1d1dca27544858845167e528439f83a312fd081e20f80cd244e15e401f80f507e61464a27807f012a06b410384e726461e943968383264e1c6a103c41f019a489c2bc803f01ea0fcc28c944f00fe02540d683e1040e00bc9fa80ef0262002c3d2913f054e064c85f925705ad081e1f98b6707c21464913857d029a345401a908f07060a1c229871a81eb489c2be80cd00fe02540d680f50d5217ba07ac07f0af603d401f80cd0f8a107c0e8c241094503d601f80cd0f8a15e4913807f012a06b42bd82a5218e36d423080350dae0a948638461006a139c07a93db070608f438d40f58a2a11a400b828b0e36197c63d40cd81ea00fc066840104e503d6066841f012a03d4a3a86d90dae0caa07ac03f019a0ff420083db00fe02542bd841f035a15f4913851903a20c7c1078241040e0e1c07a92c2840f01fc190803f07fa074491383f3080202540d6857b22a2340c3d285730e5a0d6401a84e70016136410384431be20bca1acc3210016156c10082f2863f02542bd803f063e0e9401a8b75256a)))) (q (q (ReplayFast.packedGroup 6 0xfc02c930902ba0c7c39b803501de108c09781c703a30dfc4fa41c7a822381c3268993001504be04c859c81df021439e803f00b203344798a1d0e6e1e840ae831f008e00d477a90f91e3e10a42b08007001228ec3b981bf216a1cc48438235055e045418a81ea810b0164066815d0e6e00d419093090f421b8c38186fb025e011c042803f0ac607440778ee5160214f4a3a809916ce15844fa83d708c623d400b8b13106e563c3018f9502ee53ac0e340ef807e033402c815d0e6e00d419087a126121b8c09786fb008e1ac4206835d06d6108c5b383e10a8203bc2a7800b13ea16dc1bfc8f5234620dc5ef436b881a1fb41aece8519ad0c8609f813b04062b0a184d33f05c504be0ae80cd007e4d64042803501e22d4400483e0810b016439b815d019a0c249844059807e04bc02c808484ab2b8441b82550a11016602c812f29610bce35d8510849b0a7c727412d93a227d414f835d11e901664d68059019a04bc01f8047025a174434785fb05f20f6c3a088f515c231344ce412d849a04bc179877b0ac604b2179c03f0e7a23ec53186b112e2267c2df860d083a0bca126c12f00b20574066820f008e09342e887cc849b158c3bd812f025b1cf44798a1d12ee4cfc096829f05f2409a0d6d1a317bd04be02c80cd025e09343958797035a1214a21865c849b093402c80cd035a1b6c2428d4909ee15dc39780f31c1506b609783a7035904be02c83210e561cb41b586db1ba60e047d7812e86d70934066805910e206b2190c24d019a016412cc7a520761e8204ac2590db602543ce424d80b2093436d815d063f4d64066825902ba1e8401a816f01e2364c0058a3b0eea39f2126c059049a0966396825914761e345e9424d819a0c8402c879d035a02562428094835b057401a409594761dcc105865880b3273c01f80950ac606b44e589ad00b207464b88389063d06b64d6809503a227340d6820f26060be44e8874111ea2c4c57089cb049a0a94066803f00aa31343b6876900ae0f6c1a6865f05ae17ec0cb819f21cd0cae980874083a300fc04a81d112ee33d419541d1935a00fc04a856303a21cf447a8b1313a232243b44309a0c61b8a143c237042d02564e789cb012a0574066803f050e26644d98309035a0be42e3895d0e820a5c47a88f311fe2d3441b8a1d0f9e2f8c982897306d60e2423990fd135e40f40da866b18250dae78483090f520f1c39590630eb21e7202cc9770b8e0a7c02c4287812a083c4e6830905f2093204ac9cb007e02544ce873d11ea171c1434095812a26b21acc27f0cce1bba04ac09506b20be401f874511ea23ec53188f3171e23f43fe899d09e20dcc15286e91bfa4ed4a4e85c70e262ac4824819d140e41041688057062a41ec497409585f21d0447d8a6311e628741ac8095049b33fc4b040958dd200fc4ad86b319421c4c99c8a2d204a025420e8943140e00dc538824c86b300fc2b181d18dd20742190c0f1074e1e942bf90bc83a307444ce4287935a41844bb426b92b22ee41f5896284972f3c4ce415d807e004c0ae422594c62d720f8c007274105764e7815d03e21b7412589ad26121b7c39e88f516260334135822502ba07c412589ad12ee208c4798a1d11ea2d3436e9309008e4f94131826d070e1cdc01989db1e3a0a7c2df82f905c6021c56185410852112c22281ed24ce05dc73d41f1819a057436e822504d6092c6a48737136e33d44b9415d8e7a0a1c13580cd0db2092c11289ad2612098c1c3897711ea2c4c136835911e6287441180470e6e00bc0198f1d053e0be41718087158615040ae84290896153c0f881ed033a0c821acc73d007e033401983591d0a158c18f8737005e23d447d88f31626298c50e853913c60a7c17c889d21520b8c0438ac30a8210340ae84290a9e183449c86c3011648ba1acc981176e14e218fc9a712e226841aa89f5053e0be447a88f31e2e370c4278a1d0cde19c47868328850f0334135824b044a130c4d64225819a08944e683a3019a00cc135822506b21b7418f828726120e1c136826327ca0e1439b83b306d616f439780cd008e0be439e88f3143a23ec53188f5106e2b8439b829f108238f417180871586150420684290c1a0dfc2a786b912962b141918921127a23e40458057245e142a1d9c0cd0dba1f9c01780330ee6426a1d1c26b12ed0e1639b803f008e25c414f82f913ea50d44798943143a0b8c0438ac30a8210a41bfc54f089607c40f68a8b06410dae36e87a50f3a1dcc9a04359939a272c39e826b050e23ec53188f51196033401980470e6e00bc1ac8ca1081a2efc561846b1aa20daa0aec00702b90dae9cd8a71176238621acc8f3143a23ec53188f511960334019836b008e1cdc017835906fe4c2413682630d6632842068bbf158614f4235939b013a434405d80bd03e226921bfc0cd00660dac1ac88f3143a23ec53188f51196011c39b802f0d6232842068bbf158614f4235939b013a434405d80bd095a26921acc8fb14c623d45a68737005e00cc1ac8ca1081a2b0c9cd920486d700fc4b88389053e0be43a288fb11e6298c50e8ca105c610348a0435992de3d644bc4287849626b2135c24b074a09ac36c9309135909ae13583a5049603349ca89ac84d7083c0668287044a092c17c80cd10aa00bc01989ad139a272c6fe89610e6e1cfc14b85c7198a) (q (ReplayFast.packedGroup 6 0x458487944fb87a21cd455284250f4e2d1c2bd85b9005e1b9409e83ad07fa47941f984fb00ae144451b95268a232d1c2c883d10e6a2a9420684c289f7461c3b986548987274ca63891918ee13ec3f784c312c62de44b344fb92fa2d844bc44c38a72531c48c88392346130a27ad1a3242d13c643c83ae894715ec04b853b0e6a152456f876105d612b424a858507a20ff42518db923ca103439a91d91efa0fcc3d3802909ea026c028803509e21dd443c83aa89eb3df43d3800b0eea1dcca2a855b1d0a14444e944f19b72103439a91d90f4e001404d8051006a1dcc7ce873113a616f42ed8e3b0d6213ea251c0870f4e16440a0809d0b7200cc3ba83af1a0e468c4e994c7161624621e8c5490946122a04bc4ad092a187c31483d1230631943d385490e6a13d42a1853d010e025c04c859109e22b444e944f18af6008c34a8e2b0b72133c16d84f089eb009c3d3840d1e3e3d9c062877309ea15cc2b089d28ae751549b883d5001515867428eed19a22eaa2adc2ab1b8113d63b98f1f081a1e9c39a89d309e23bb474284fa89e32a84a2a800a87a312b43aa86290c3e1e9c24a85490e6a13c4245857b18ca1dd43b992fd0e5e13d45a385430b22383c2068f1f0caa0f4227bceed09ed14e649d8931126a24943f78b7889eb13c463285490c52122c25687550eea4bf414a872f03321cd400c92e9088237b430f87a7092a021c5e6802f028206fc6dc81e9081a4bdc74284f51276249449987ef039d13d627a85119dda13ee738897689ef33445cb44f593d627947cf8a9289e318a430f84a3894612a2274c8b5208d130e1818eac8953152439a84a8895b152439a88c31d7a1d7c54f861f062e122c25184a99ee62d1a251c4a3094b00c40a08b731b71128e04e80070b06101a24ac6250f5a3af2245c7350a364a040248007168e536c2a140c58aae0312240c675224d11d63d88ebc881f31dc5c98845081d10562088415140911ce96e89cc88c73f942e6868085373e1414d868108b7173c44e44598ffe11561c0925a889b10348b444458eea3ee20a4c3b7077209dc0a4443f82820f22210c0290d46357a20fc72f07b10f262da803f0b75010e01f8042878f13cc27889aa877f001c05143b38c3a154c90a43a380fa0c642ab8f10870b0a3412f826306850dae1bf85fb006609941b5871686ff17ec6e7872106d7113c752435d89e6271a190c5d10d1e0c8426a86e51e3e32f2190c5d11e3e195218fcb97174253aa165c36507262f8480a902d12210abe719826b908a4052107c78f0f2205120fbc72d007e19740b88e2123d600cc017924c83b333bc2a185af0b62014400580350dba37ca0e8c6db0851071e2e88fbd0c02067c0cb8215094200a20d2c0150c421ad20c8c03f13a5057640d8884825b26a47f589dc81e70bdc49b40ef8d1a37a438c40cd833e17f205cc6b3158d016630c84ea807f00fc0098058816f3f3460b405980b2273a04ac0f107c102165318f4c80b3033402c808501de025404280590e6e033407980b70db602e46a440b780b2033439b80f3012a021405b93090f421b5c3da40b78e6e03346c88af7090202da079c095010a016439b803f025a1b6c2428b1f20b6402454280eb01e60cfc0058dbd145104b604a9302816f0574066803f0016317c10b8ff31e562d1204ac095010a016439b80cd01de2a0c05b40efa402181205bc095010a016439b80cd14de00c40ae93f315ee02dc561853d010e03bc0f8854f240a4d147be8bcd0aee1cc47798a3b0afe1dd423585bd070e2adc5a289f503ea23d447988cb143a272c978863e81df01640668737010a025405b853d1586057457b8a6f01de02ec05e809714e2002c2408a0905f236446a187410322530a05bc73709aa13346c89308812b021402c8737019a057405b8b1f20b602547e040b7810a0164066803102ba02dc90081d8816f021401880590e6e033405b928301df1cdc01f856103ed02de0428059016e153c9bf40b7819a021402c873714de00fc39e88f511f623cc5a68ae114c628744ce80ef070e04b4561853d010e02f405b92f104d60dcc15282d2825b00fc39b80cd14de3a1420684d5099a109c4e587e70aee18446508a3b0b021dd4079833d036a06c44c889d7129e069410e800b07d619ac0c692d5092a0cba077c08500b21cdc0668a6f0e7a23ec531862b1d0a057498486b109aa183c561853d185606a451d80bb017a02dc564926f059625346fa894a810b021409685d1019a057402c8737006a03bc8dd825927ca4a74ac5412d810a03340ae80590e6e00d407791bb04b204fc561840d13ea23ec531812d0d62183443685bf256d04b6077815d006a02148dd897700b21cdc066815d006a02140778259027e00fc09d857708fe163c08d9187070e04b2077c0cd00b21cdc0ae8035010a0c7c07793e5027e2b0c214812f007e27d447a883703a2071c0d641d180b21cdc066815d006a03bc09f8085063e4f945618429025e00fc4fa88fb14c610340e894110b7a1834066815d00b21cdc01a80ef010a28ec34b8e9b041e0c7c9f2813f158610a409782f9027600fc08f930d081a0744a08918700ae2f9427a85bd001600dc4fa88fb14c618444e686b9140d03be04280cd00b24c2439b815d063e00d40778ee51602121c04381c705f227d48d188f3143a0c22077c085019a) (ReplayFast.packedGroup 6 0x1e841388387074e00d453786db11f20f1c4b089cd139626b414b85c70e52203c4258a631b96377c4978da9131523e647188f9120313cc4dd48f991f22bb44b089cb052e406a47cc8ed12c123de4e980130b0e38fc4718735009226ec279859b0b3225841c982ed052e23b44458a1d1226077c4e68851125e022476248ed8a161424031824b144224ba471c735151d23264ac835712b922e62be8012915b2e5c442c9551082260a43dca97133d21d639a86e9038231dc422811519964ed2436c4f31ff6142488b806100b64112433c213259d21662e48eb090ab1004500485387e6117a416c5fd0bf6067c592481b827e1e923fac72d05a114c60a18d56898714c426147ef80c6060c1778297190e2b6c57247ed878e1dec71f8081052e397c5cb4503925625144c389990a0626ba3b8c77114ed1f36642894e8f8b0a7c4b947a3a0ca2abc8354799895604742c647978f763bac1e1850c834b0c540d2478b8c422d9238ac4f91aa91aae2e8868f08e717ec2558fb085233d3c4a340b7908a20442df8edc810326bc74b897880db4c8c3cf84d70f41013e01880f9271d01261b982a50e2a1e9c3d68081000a001c027878b009201d43cc82d320fa42ec3aa8757004e146c635840701da491c1484049809e1e2c38a879101021eb43d3806d054a0dcc3e2810d009221e405b873108e60ebc0188b59253215042a690f8816f1cd4239404f8f22020400380050e2a1eb43d3806d054a0dcc3558797002e013c05b8879166a1e8c34785d1170634dc3a483af0bf600c41488bc6816f1e443cb804f0e2a01b43d38e3f06e60a94355801701021eb4073804b05a61d543ab874b0b12129c25584691706385c05b9548809f01b41b982a50d56005c3cb87910102001438a87350e622e0c3d180e7009e012c16990410eaa1d5c2f88589094e11a460d47a386e61e8c60247c58f22020400282a506e641f43d1c027004616223ccc78b01021cd43c887150f4e0a941b98ab90a9201341d68eb5075e0d24019804f21d11e5e04083731572067c632478b810200141528373164e012c564907c88e726b471f83c7125e366423940b792322e4c03f40818e2a1e9c03682a506e61dcc3c8908301023194220820b046e0b4424987550c0630ca040c0b702ca08dc005808102361d6416985d322190206005808100520b4c83e84ab0eaa306238ac78b0e2a1e462bd80128f170dcc3bc84af0dbe0a9400287591b7600a46db804b1f911d66011811b20f91c561b98779095e1b7c15290830476319401480b70236059483e406d854a0dcc18c90b305a20b4c009807700da1bc411b80290e2a12bc3bc4715854a0dcc18c82d300ee42cc009806d0de20b440b282370f4e1c5401782170d2a002c2eb802900621eb423e8c8c8e2b0a9407b8879075e2cd2378c2a506e649246c246e39c6a119a36fc2a506e61de455a86a30d4a04447e681971809184e4b78987188e249a21dc00f087512fe5b586cb097e184a360c7270e4630ac3be943485bf1a3c2e88f30825723cc50e81b105fa23ec531860f0e4a0b94170812b0b92184c77e8b8f0f960b7c04780911f6a1ee47aa8f0a8d672b8476d889c8b9f2aa427c8beb082e303c2cb85ce8d5f06c43c08bef12321c9487246818f023a64815466b9a8a184a334d06b0b2a3a72333ca7d0e460ed2157c297055d199614b8fac8c7f06c41778297011e3f74637913a8c730ecc47446158b2a31fa302c0230416481a2f7c75f0ec218943d845db8956146a295c62902c7155c00a8da9063614ac018802f21ae1c548b3816303e5173e0488a690c26184435d8e928b4722dc2d192788b9b1cd464845bb8a920c641d1807b1fcd16de48c884518ee0b9c5758614892712ac16b8fcd0a321622231c29f08c632044a24463853e320412443f1937224ec623898285670e0408e85d70c0212ac1e7849300510a6e1fd83810c0100065898ae109e61db43b485090462042424d87d90f8600843fa886711aa16dc000806705660a6c231889c8003000401e83f08b6f2b842798509093622241f583dd0d020a6c033803d0076227431c917085372b84284849b1dee0a6c3dc45b5800200ec8b88ce1097712ec23b45ad8a36100c2c645ab99da16dc664800b07f6071a2d3c59509f2338a2d1c4eb004e0a321a9c0230b1908161a982048b3b24bc43a8976887b221421e458b933a092c2844573854a1eb41b9877916963f340888f148ac326bc4c38ed7249514e6770803f078d14461a48343027640ca27ac387068613ea10dc9991352086c4cd906b155e1e021e3c4f5078e266227dc3931f3d13de4ca83eb13b513d61e38d7289871fbc71e40e1855203849d844ad8c4a2b7a251cf9d22ee0d1224acb9707260c7e799891881370c7c2c88b47010e53ac261890a812f2164567885d108a2e5c7639216809b152439a80970ec20bac56f853b095a1e9c24a804d094610041fd84a91efa021c63287750ee6066c5c085fd03ba002c397809b09ea21e479444f593a63bb45d589190987211427a44a3812e12b4632877311c501362a48735012e2b7c29d84ad0f4e1254251851b0af64a042c18c6500ae3c8c0028007009201349ea8b470e6210348f285910bb60b6c26144a3812e14ec39a854915be0f4425687a7092a128c5528b47081a164427d8e8509ee0f6c4f589dd13ca))) (q (q (ReplayFast.packedGroup 6 0x1a7c32f872d0e661cd471f83c7016e03243ac86b505a602fc0c78009002e1d442048fb681931eb405b871f0d62013c3508c6514761cd40ea86890e661cb45a5811b02220e0432f8119078e38fc0ea8e850f5a095406491a31022204c4e9891910621e1c1ce91da816f013c3508c6514761cd41e381d50d121ccc71f8e850e5a2d2c08d811107021a7c32f87ad016e04d42758033031e075c12a89d32346086440884f51232020a0ebc735078e3a1439992d9217a468c60f84fb1cb2020a0c7c0490d6a02fc7cb80811126184a09ac04f0d42319451d8735078e075434487331c7e3a143968b4b023604441c0865f0f5a139c06481190eb21ad41698009002e1d44217846482331cd41e387331c7e1cb4089834506920e1c0fa81190df225b208cce850e66020c48c89171022232c14b8965236618f2041c7330e6a38fc04141139d0a468c07ac8110e52246442588ac819309546d489d3017e468c4088813123220c49d2839d273252ca05fc31705a502de39a83c70e6638fc396811b022e04441c081191782113c229800700121d943ac90e1016e09543ea87ed12ad02de18e80cb014604fc85e84fb016e2464041c85f0f0d013e3d68779023a11cc1bf87330e6a013c54d84ab005228dc11c8243047e468c27d87210e32373c35880830af6144c28c8e3f08a203d43b28ae30cb60bac87084530dce1e1c0f6802f12320c740a688451c26423a041c4ab00261622027c37f0e661cb423987ad0ef204740418027094204d42c184a70e2e09941308049195a0c5c3b289d3009e044c0a88031017e1b9c54882d4809f1ccc39a872d00921eb42bf8e3f09f61ac43c389190b060f1c0ea804f0f8a3952027cb93111e0c5c02485830afe0f1c71f84a10ef204742938525010e103472b804f00ae30fc4ce404f84ca0b54548818f03ae1b9c00580c9009d09863d6811d195a09541be408386fe1eb43bc811d069a00a47d98a37047e020a05bd1a3016d03d613081bf0dce002467540838f5a1c6435891a30e6613ec39a8ae30106162471f85530eca146c17590e100ae1e1c48c8839108a03d429582b9124638cc4ae40f5a346294407a40838e6615ec041437f8f5a1de408e837e88e71eb43bc811d0e560dfe3ad837f005208fc57185530026289a1bfc7ad023a009c2c184a7195a0954162837c83ab1eb430b869906fe11cc395875d0ef2047411f80290956129c6b281d5195911ce34c86170f5a11ca1bfc6990c2e1eb4390849306fd255e4b6892312be255c4ae8595188d124e34c86170f5a1c84395875b0ef204d408e8ae30052113c1218d6486ff2f2c7d8426184de098438c436b86fe0dac2fe42738ba23c6c1398492854f0a9c4d242b393220aca371c7330f4e3b5203bc0771e211086371853c86f7187459e872b0e5a2824210837b0d69118e6fb84629457187c6204a279d3e1de250fc5d503410dae1b5823d05192856532931e94170a3438d46df8dbe1a3c55a8a9b023a071a038c0710015282635280cc940b1e9c72e879f2542280626b83c893d71cac3968f6a93ab1cd466449a5854a0aa49cb82148d6b0c6493044578c3e1ad46ee85ff08ae0062159c5d10d1e2ad408e802904860acc7a449938ba2196c5488255115d264625084ab05bd108630e8420930334bc43c81712a8525f62a98b22920f17442fd85fd152222bc22884d10cad0ab62e8878517063a9c15683fb00151f5e3b0875f0c461ec23b8c7dd0fae3f1237dc6b9209a1bb237cc9dd12aa189e177897e8bbf189c3b8444b8d0e1a2432f83870d621b5432286d30df21bec37e86430da200d409d8381120e276c4be896b0756219c1a482ed037e069c39682ad12fe002c4a981eb0bbe112c3ad497f852e32545cc8a5092fb0eac495c2a50691241e48386d113a5241e358865f070e4472225c31b03da00642258457083d240e14f8c6c8bbf16fc4f889ed0f02246445a8c77167e2a5c30785df0e7e05dc0d4895305d607aa47bc65709a2196a233ccf3172d0af61b282bc819f155c18c807b019d053e2ac80150c524c846ce8007029e00c4217846691db2674355c977053e37fa12ac0130b0e012412a8960856b35e400c4255933a004c2c382550f5a1e9c25e89bb09e60ad4497806313a61aac4e642b593a6273439a831b1a3615444c58ddd1392092c35b85bf1a1222d44478811056a2a62355c9131116142a25ec0130b0e012425e89608c2b0d241a1813b075d12f64ce8325002609542c387ad0f4e0f1c71f89bb139a26b44e98495052e0bb430a8913072643745cb80930122057c41a891717c62224670856701ba0f2c72d42558026161c02488f704aa189425e83c7133a25844d68297112a36a44c5807f147e225c4e488e70d56272a25ec99d0c4a1cd43ae82eb057e102c47189bb12c224bc4e984f3052e0e4c476888b159e28744308c690f0e10147f8900d0ace057c6d984bc84ab267447b80130b0e01244818da908160f1c483412595c2049412a8c3e920f25844e689ad13160a5c20b8a3f22f2272448389ca9207267400985870092240c39a88e3137625844c584f3052e37fc47689c91116187c63486ab1da5241e30f8ea09207267447b80130b0e01241e3889484ab197c66e8254824b2d345708124912b25844d68895125d23e636e8e3691ef26742c880130b0e012447b87330f3a) (ReplayFast.packedGroup 6 0x24a44ad956d15ba16fc183800f052e2392112d1a301ea032405b804f0c4618942df8249130a250c494895b2ada2b7418382248493013c31181d507a203d42df91a3016e18941248941128a3f444904249809e188c0ea83d101ea16fc8d180b7036209244c38959124e023c1778fa305c90926027862303aa0f4407a85bf234609244918f9312b9092607a85bf234602dc0c182ef0492398c49242498362089600788e481eb032402786230c4a07544b1894b131a267c49883d10c7e26ba064c0c9057e1ccc027862503aa03d42b980650b22415c53783a703ad04b63bc8bd5144d03d607a812c826b0e24481412d809e188c4c540c9809e188c4c580c9009203d628280f5016e23b207ac1d5139103260ea89c912c2013c31283eb03aa252414b8bff036203d47f8953c817f26f44a389c712be0a5c0d880c8816f1e4402786230c4a07543d68727025a0f1c15f81350432089412481b1017e173405b80c985ea03d47f840bf84a213cc02786230f2204b41e382bf0c4a07543d680bf00920322128c12d133909264c484f3130908964de84f3133d08664a384f3128504b606f8791009e188c312801b03aa1eb40968557031e049481184f900ca26f44a3895f0a3e0bbc511418f8aae013c0ea87ad0e6a17343af80650b222d1c29e80b50a36160c7b3412d8f5a013c31181d50c4a037c3c88113024a2dec1e84125935e261c4a28973108203d45bd895c82271c9c39184f91312251c7c9892c81033ffc4d4406583aa272404089610b7e013c31282ed00ca0afc31181d50226221406f812d2a79044e14b82bf072629443c8804f0c4a251c5998467127e13cc06f8942810325843d681d5009e18943118065057e02040278625129203d64238a630f96210c5a685bf036230540c18abd086a2afa040c98d12b225044cb829703060bbc0d883931fe225fc421865f106e313c3bc40658f22013c311862503aa019406f91a3010226344c38989118a13e42df8fa2810307544e4806501be013c312808112e6257412889448103075402786250f22019406f8081082e16fc60a8947127a13e46c34081917e20dc04084f912be0a444ba408194c616fc8d1880e80cb013c3c886230c4a07541e380651332267c4c28943293e06c420b8225113501963d6804f0c461e441e38081014a18940ea8065131a25644c38941052e0bbc41285bf16420fb40c18e7f17c60aec092805d103e1dc2032c04f0c4618940ea80f512c6367c4a589af24620bbc20b88971136227c5c88ae1106e21cc531884b00ca3d5c73f9381184103d602786230f220f1c31283eb2546222c5c78beb119220944a240e992da27744c18e6312a9020e4c6895912de398c4a04081809e189418e862303aa1eb4040875f0e66020c06f933081070f1c0418895130a24a44a1863f12b5020602786230aba013c3a6862503aa1eb439d80df266201b40eb81690d621b440408d4f1356251c333892c810302044bb8df7071203a427c8e650491037e3d69240810326bc04084f9137903264e389bd1312251c4968975199a266a05fc9bd1312251c4af892d0fde266a05bc95f09e6256a041c50312b9013e02786a10f5a319405b86fd01061ccc15f879f0f3a05a413183c9051a09540364083809e2d2c08d86a118ca28ec0ea8689070203d406f82550106032442882608107095427d83c703aa1cb405f8e852346204448c808313a5037e0ea804f0d121a8451d80f51c7e31941e380b70e1a2d2c08d83810cbe1eb406f8df9217603243a8828d0e5a00cc86b818e81bf38fc1e3821901be1d6c132811281bf0d5c7428e3f078e0d7406f896c86bb3a141e3889d117e316406fc89d112e0d744cf923115d2037a1aec80f14aa0d74ab6887a86bb204c576880f14aa2fc46b383eb192a24842ac894086af26e44ae8999128a26bc69089b084cb1cb41c24219852a0e148d140f58f5a1cd40648b43009e1a846328a3b0d1203d43d687350eb61544064886a81eb09548d18264816f013c3508c651476075434487ad016e1d6c06480f510a209548d1821904c21534132c1d5139226ec4e5899d049617046b84261878e38fc4ab87ed07e1086602786890d4231940ea80f504aa02dc06491a310a21dec15f85391d0a1ca441f8bde82d31e7c0a1879c81eb02dc06487ad0eba03d40b486f30639075e01a83c90db229ea0b4c7ad016e03d413080c9009e1a8434483811696197c45b86d9006a0afc0ea8c6522921eb414b81d702d2267c313894282d31dec29c8e8502d239741d3889d1ace27244218d6282d316440a18169043109866e88a6e84333a1444e8f451086225c2b083571189075e632838720e60e247a281698222425c1a28171042d03d6027868903aa02dc06487ad0eb61a846328a3b0cbe05a44358551078e38fc07a9149191e0a5c1c98e85236a55dc6b383eb1b5905a63d6875b0eba156418e411982861e7a07ac9dd135222a44f240c98f5a1d6c02786a118ca28ec0ea868907022d2c32f8049058a03d43bd82bf0a72032474282950e52212c08a40f59d0a03d42a6816902320a547e6817703ae0a7c4c141d79d0a323c4e485e315ce22c41f58a1d118905a609a8901191d04d61ae89a882333a144098aed0b1503d671f83c701920a5407a40c99f9a1d640b48730816f013c5a5811b0d42319451d81d50702)) (q (ReplayFast.packedGroup 6 0xf9e1868fd887b330dc39b86b10f6a1e7a1e8c60b22250e7e27983e7175d0d6e2cb8b2882e3174432f868f097a02dc028826702e226741e3861f13a21da4485888f107214241ed85ff02ee457c4b041718d1e2744028861f0a76197c05b8267133a104c0b84321a3c22e0a133c0510c3e02dc25e86910d0e174413082670e6a14ec2a4848b07f612a41e8903f1faa0762133c0510c3e1a3c34382671596155c18d87330641099e0288261016e1a3c343865f139a104c4b089d1131624bc4d68a0f081e242a130c61f12f9074602b8ffa80a301444e9868f00a2197c34380b7072634cc4e68d5d17fe098467b8a0e80f30e4c4f840518d1e014439980b71f7a03f4343865f0ba21cc414a807882f313cc4ce407993a227344b08949133a01e43b482ef06ca15d49d786b90d76242c1f5805d0722223c0bc817f073d05c64b0892f00c614ba09bce370a7902ee3998d5880f3273468c896080a3014430e897c80a31ccc25e8fbd0d22174403c903f0a9237b425483fb00a2002c0ec817123ca074432e40798d0e1a3c7de80b70e6602ec09b855700f2006c32f835b01a61d541568267121650e46f5920a86b7045c7de4137826e26b20fbd0db013d04de4c58961129218fc4974113818e225c070cb13238902ee39980b7097a3ef4347865f1566149400d80bb1cba1e7c2c886b10db619143218a01085a10fc09e81371d16038408789ad022647841a5411386b6044c0fb435b92b2249c4b7894106b60bbc0d885210ed507de20b93130cd5043e03c8557019503864e28953136e265420b81b109f219aa063c52717d6023c49340bb816e1a3c32f89d1017652bc24840bb8e66174453a86db0f3a133c9ee865c816f140c15280e10e661a4c7de85d107b20c5c6a5819d08ae37745e28a2b0c3e02dc06380bb01860b6456585ff021e127c0fb820f8dba1b6c107803487b3140c347865f054a0f62295c977125e311c4d6451f936e351c4b9450381c21ccc5c1449184ce3eaa1ecc9d109221da2085cced20850386348810b218e3ef407081111669038608582a517061a4423c868f0ba2431c28189d513a21a1c7b58017097a3ef432f838725b218dc29582110c960ebc09f80e100160f649ed90c900fa1d443a783c70a3e435ca9d43d98d1e12f42e885f90bea0f64216897d0b0d14ae348810b218e0a947de81110691140e15285d10426065c6c4935d0c29042e281868f0d0e274c32f84fb0f6228ac9a489cd12361adc470810a8a4b152475e85f31bd9147e5d193488a0727ac3478687059353bc27d82c9269112f67de88b90a0612f44e74503807e1a3c34382a913e227b49a684f593e230dc5ab44e7873a4a1a249c03f0e710aa6154849300250aa64e782fd05524b4432f8ca2897b197c5eb44938d26489a17ec68f13a10aa67de80eb0d260bf432585771f7a03ac34890c7054a21e45ac82a900690bf62e88c0925910aa62e8803f20ba1a4496c868280eb046c632857b00ea08dc37841338e86024e17e88fb11e604ac5318a1d171e3e8460a80930e461c9452b8ef11b661fa2067c5bd199103164228606814701ec18c855700360e8c65580cf026603142dd80a320460aa420187ff175a0b52062c0cf0632155c6558133018a4a44051447590c62d04849865488e70a5c2df82ef1d7511c60d88abc88df09ac851444f805e185221ac5690ace04041e28a24885f48fc204c5851b750fc614b818318d22bf21f5cb69056d0f46026847487331d843c8803f1ab61d7a1c2c07b1f9d0dfe2a987d686bb217c4e940af862e02bc03d872d272232c416a4357807e1e446b443218f621d92183c5490bdd0b7e2a08fbf01950b3e1a48879042d0b2e63286a521610b0604184bc857f0bb41cc426d84da06f215ac6171a810a4635b8c7c84c324f44b68eef04c1099649e896d1dde2ffc130c3930d5d094614b824986020b2a05fc61f017d089653f893a816302c452087f8844708941118922844b0c0c186893c83ab1d6c80c875e838f16bc36b87e6831f1b6ca7b412581c60d2a07ac9c901d332dc4e540df939a272c4b092c7129102760418735009e174434780df013a004c07482b30f4e1d4c07a868f0ba23c7c16f8f710ca903d629e85430282383c2dc84cf0ca903a606f8735009e1b7c3d3875306422e0c29e8543055242b204ec68f0e6a013c2a489c317061e9c04e848b1bda01240e3409d8ba20fec2548051001605c404e865b0cae00bc97a40df8d1e020c39a81dd01be03a42a4876117060b048f0857b120d03a62e8868f0bf60774596849f00923cba06fc5d10d1e17ec0ee83fb079e2cb402489928193002400387350a9a108c29e854302820b3a05fc5d5252d020e026804f0026187c29d8083016e468c4e68bdf133a26ec41a84f3122631a404085c719a502de30f853b1a960c5c15a4083809a0952040c8e30f4e274a032c47108dd013e05b804f0c46189400d81d50102032406f80f52046020c0ea89c90192013c31281d50c46006c04080f5204601942c880df016e1e443d68125031e33943588d3901d2165405f418f918e212c064804f0c4a037c08a40c98192267207ac18f010303d43d68b7b01ea012406480b7009e188c31281d5133e26144a1892912e22b742df82fb053e3e4c4818999057e020207ac0c9016e013c311862501ea089406f89851286) (ReplayFast.packedGroup 6 0x1cb4395865b0cba36f42258125246520b630b86a9105923964ae894504a226da124c9631b3e252c12489da91c71c7493e828c8267105c17c813291a73c0c65147cd8f9a275a464d49111e91a4e349854290c349942aa807b10c1231e780819b18c923162ea85d3044523061508da6916326bc601893081c70e9c1a1834501c6362407685d7115a1a545268654915f27344a4931318b522b6109820b01da038c23e8028834f2a340d386568f47023c1c987a29153151c2008dec913717e42ff487b8c424852435c00b005111c60ee8a3114121a3c2fd8a9108e2319424f486187e6146a066c5d10199214e3b6876906d219f43f047ff916224142f1876b02ee0d3497640af863601ec3ff80af10a31e6428d48138ba229b2378c9a30ce6267a2cac5d1288d143e15886f11d991346793840688c7489c66f8f9d1efa2d1a226c3f3225a146a210c625015e0064566437b9c064e4a164d1e106910af6397829514bd0a763e187dd100e1efc1e2900e844701bc28d42198012176426840ff8ba229b401f857b244e25dc0cd819f13a603fca1c41c39f761b341ca88c080cb19f45ed88d280c70b24428837b08420b242ac854d002e187421889d31dda004c2ca8065138a269c49c89e309e6018c0e189e912a60a0446f891908c636520e1c88f18ee143c2268f4c80cb088c10c894f126a534c4d189c113be070c03184f306ca2f8480b890b053a20e403282bc8b2b25ac49e896723ba25943b48d611d7110862ac82c906f6274c2108eed0026204c2ca896712ba257c8ee8965174641c2409c9c513d226dc4f190711232223c5394595902608642ca89c0902708644d9442180260b241ffc61d02e2174440942c98026274c164837b0f6227442108e3f2a92245c5898c6087eb371c4cc42c98ba2014430e85fd0bf6067c0cb885307fe00a41fa92d90592431c0058b3485930dec164485380261144a91455986f618742ac85d110a6014400985fd0bf60ffc1fa847909a22a4442fd08700661142221c4430195214e1bd855910a3174430e80510026204e2fe85fb115e0ffc1fa84d088c71bd47ba86bf02fe12647af437b86f627344a4881312c1108630e8b0886f71e44024837b0c3a11c442885bd0e56274c7768977002e2eac48c8c7708c61534553842088c70f1c71f846290a3214c30e804906f6005c42887350a9a108c210485386f64994024912310a30f1c71f852a88e317440ee868f152217ec22883ff07ea00cc84384d083070d944ee85bf12aa060c8af928d10760f6c3e58a6308e232d4006840d08c920fe8f08730904b0c64009922700f62e343ff47c587b63c6a3b8c07b0f891d662a487351b72150c0a0877089a3195c32d84d109111cee71386e48b2b0d942ca8ca88ab31cec2828559107e274c4e6873b0a0a15645978759178a27ac009895f104a26fa41fc013138920961c98afb1b5d1cee3fc899c8ab313cc4e989cd104a20fc4288cc7120a2b3c83885590e6a3b3a2acc9cd0ab245d439d4851907e274c41284f3165e25ac14b80791e0a1e0241fc9d3139a2cf44f5873b18f120964e68b2f13c60e4c895836512ca2cf44f5873a90270afc4e94803862e37723fcc7b10c25030630e84010c16030481c47ef9e72456c44b43a3935a26ec4b083a3125d1fb69c982d28d5f1524357851a8d931e9c3ad46819692316a1d1c4f905e20a5c86f43858632155c1d1838489df133c32e407180e250220e1c30104ee0e54364868082ff1a0c3f286c71edd01960bf8301064a18d45f0890b120a244463b8acf10c21f3c34180651f22070c277406580ca15b42b380dd0b32200a3f3cf2309451f1614d819f1ef2146c16983fb24c90a6e16a829b05b1189e200861d0aa611a423284c70c4d0a6e397829b24c9078e632837903c517e62ea85f883c7161463286a3033e078c16b872f24ca1eb61fd860083c731940cf85850d46146430081e30bf11e1e39b87e70f3e0e9471b42658ef6099210cc9cb0cc6171c82a821918951dc68fc90d5080e146a3acd0530e770e4c7768711223a2464331884518ee336c4a6471f852e0e4c7a08a0e8e2f08ec1a3470d927a2ffc6cd46fd9f02377a0b6c6bb02d91bee27c90de8df316fc09a42b38dbe0aca378c2ef05f6248a09ac1b10269023627c8597011a149a373c7371c6e2dd409780348db30c541c246b58846214a357c4ab21c51a96308825b0c191a861cb8a4481771eacaae81c701751a7ea24940888b70a8422d46938d2604e40024693a99e04e407b469196d61b2c81b46838b3644a2335c06316c518de52887251855189e200863709da2d943018027143d184e1d98ab28c1715246c045f98ba64e4a2fac4a90a35115622a84088137152439a8221095a104c04d45f385ce3b1c5cb45bb8aae1d822c4c7250c120b92015c4f30ad2159c2da80dd005611da2bac057281115ce2cf9534830b19dc1b081851f19000657080011ff5158614e805d057514be2a38d048a4b1e9c6e24149861a0522290c03f1fa502c603080b083b300fc0ec45038ef645ca248c72514ad115e2df86fa881f013c502430385622db205fc009017d0af618182bc81f703b479240e7997e4782005c0e7001503b6076800a80df01bc005404b8096002a01bc0370015001e00380fa81ef001c07b409f800e027a002c00501ed0fae4a98abb1329))))) (q (q (q (ReplayFast.packedGroup 6 0x27c2ab80bd0bde30ca0b9d2bf040636e207dc0fb02df010c0b784870bae489c1059371048e3fb207dc2a9139e312419540bd817a02d428d40959e061da2021c0f101f615ec1549227007e47847ce80950416113c11f824307020d3409f83870af200bc01881730f5e116439586570d62060c0ba81a900861ce439d826d0ec62b8c2a3853f088e07cc175839b225651f44f6439b93de0e6c4ee4183812a03c4913820b007e47847ce844f0702116439586570d6205cc2bd82a906de08fc121834d027e0e1c01794090a2a124c2908043037e38342ef89610e0244ac0c1445981e203ec2bd91e1244e00fc0b987af012a082c227823f070215dc15487310c9a010c38c8d6882e703c42bd9227007e47847ce80950416113c1b7813f024a1e14a04805713a222ec4b040fba3c2050c66f4095a3c203c4018809502860d2c07d817308b204943984459a3c200c404a814301e20d2c07d81730e6200fc2d48738855303c422c82a908be560225ecaf51451117e1fd85d308b2489c0218a1888b3489c09280f108b20fec8f0832127ea3e7222cc12515ee03c422c8f9d0e5e0a9450c861f07621804123871688b300fc4e9812500620e1c0a184590af6185c30f8e0d1efe025463c92f90ba6241455642a98286489c25e845f01e2489c09f8d4327ea0fec15491e11702502225ec143244e146422fc04308b300c450c88d10ba60252225c6bb23850a4e14990c70416512449544498ce219bc3ec44419fee44643ec43b39b1e3ed45af42b391e62e3c47d8a63018b0b74294406980d2274415981250e66274c4dd84f908820ecc0628960888304940348586876711042ab8069024a1cb41d943e187c224ba220c92f05661ccc09289d307c31e8c4dd43b39f7201ec42842b38e6a26b211ec473108501a6034829f12ee01246d14069809e1ccc39a81251c7e274c2818919172601a41e38811056626b4293814f011e248c1c985cb1b49053e4e98e3f0a0624645c983c7135a149c043881100fe27344e9814f00c616fc11e414f8636053a159c04f00921ccc4e981250e6a38fc2818919108a1cb439585bf13923dac08a4069809e1ccc39a81251c7e274c2818919108a01a402482b305d316744d642b38e5a0c647dc877508b101a60278735135a1ccc4e983930e661cd40928e3f13a6140c48c82b31022141448f87cf108a20e44e68961080a0ba46e582ed057e02443f8903d0f6e327c15d836300d10ba65c988450b9617243dc809105d214b2177ca510f6d0ace4d684f913750abe750861f056507260d8800f05f6223c4108c770392072c6c7822710d903160629014851722fc5318b13123644643418a2e847b252c15f896284770a5c287823b124e24c449084170b7e2eea11dc297011e08ec2df8729113a212c44b82e5183a06c44a0423b929618fc4c641eb963618520cac5bf21b9058e04782fb05cd049639a89ad024a1cb4412892f011e1ccc4e98013032a0ecc3968125104a07ac2bd8d6902c637dc4e8839313922524989912505ce1ac442184fd226d058e39a8013032a154c0f581250af61ccc396872b0c520c5c3b287b11172489c9858dbd08824bf40cc92bd04720b543818a290a321122092c0130af6004c0ca83b30e6635a439a8013032a04944b0862902c6274439989d30e6a26b4157892e824b004c0ca83b30e66274c2bd8249024a51dca8c41258026489c0f587330af62ccc4bb820b13a61cb43958e83024a1ac491985110ade0d344388387051507ae0ca872d03d6004c1d9823b1e06489c39989d318660c5c97e834d0ede2414567835d175507ae39a8013032a0ecc0f586230e6608f40b18c32847b004c0ca83b304763c0c0f586231d0a154c39989d30ed2242c48288b5159e2e5c2c889c9148e489c011844d1e4615dc1f082030a32131422f423b8f2227420f5c7330f22004c0ca83b31ad10656009872d0e5607ac11e879111ae065432f869d048e08ec12289d105de0b4416b874f0a322862177cb2f0e66274c396896105de0d244bb8efb14250bbe399896113a6035417784e712ed0bbe399896113a61cb41a1838725f22414507419591ae08f43c881eb00261ccc4e9872d0e5629b40bb819b033e08dc12181950bf6185c3a68b2f266625844e8851b06860a5c02b8387139a4be488e88350cc60aec177894c832b235c0f5872b14da066c1218237033e1ccc4e9872d032a0d249cf4195802607ac1fd88d70e5629b40cd8195033e1ccca249330847b004c91381eb097a204c399872d0336067c11b8195048628a4a25933083d71cd400987330e5a1cac22588ed0e3a1b4c21688d7004e1a34275823d26e2196ca2a8977152205ac11c823503d6006c599902305ae1b14475939283d71894390874b03d508f622588ed0e3a48cc35887910e66274c3968651047a03c41a58349070e0d34145d12b13a108f6476871d0ca2218c243844b0da6235c01384eb0d1a1b54358879100261ccc4e989771426245c589823d0a364fa4009872d0e564e4c0c98175037a0c5c210423d8e661cb43a4874d0ea21c84145823d047e0b4459948d7a44e004a38ec8ed0896004c913872d0e561a3446b8657238e08d438e8d370e3513f6009872b09f923b639989d311da262c37089ca91db1e4439a873313a626c44d789b71cea309448b8baa88971e443998d68824b) (q (ReplayFast.packedGroup 6 0x164403481df1292011c3d589cd139219cc3b4890d11c2314c35887a5070e0a0448887cf044e060417a8106846720a4501422783be252402380e71c7e1eac4e689c90ce61da448688e11a7622d4291418181ce26ec2cb80471c7e1eac4e689c90ce6077c4a48769121a238469d8281096a314c113899d2296138443f88810fca1ef412b8367030208ca113c0e71c7e164403481df1292011c3d589cd139219cc3b4890d11c2314c35887a5070e34ec14084b5227a258445a88450a0a089c2f382d908620c3400d8385125d089e07389bb0b26165c0ef8949069a0d541b389770fb20a943f28fb904b6058c49741df81ce26ec0238e3f0f5601a40ef89c90c3e26b427c89cd044e258418b819d03f2272c2e3869b111e31dc4088ddf052a262c16a88e900ae0152113d01506ca26b407389bb09f2077c4e4861f10720a5c64f881102ee171c4e581f98ba205c42fe41df81ce011c71f87ab0b7e077c4e6896114220d9448581f9116a2cc40be8e151359077e0ef817701ce011c71f87ab139a19cc5ed8b3083bf0c5c0e080e71376011c71f87ab135a13e42cb8593139a077c1a6835505a20a944bb41df8ce616fc3b581f9121624343f487e5116a20444708817118221fc8238b3111420f7c1f18227221503fe307911121e9039e0238767007e1ec4073862513a6004c12380ff12c21f1c421832a81ff039c0238767007e1ec40098069062e0ccc210922681cf039c4bb94311291039e01f89d3072601a402387670f62004c07389cb00863b0c48b8c251392185c57b80ff09fa0a9466480a10ba617e434f40ff80d22584154902f0b760c6c4a440e78086164491392330f0a009c346926901ce0a4ca2489611f3a2f841c3890b108a077c45d80870ae9011e0348591008e03fc13589cb173638fc13a897700261d6c2a9866e84eb09ac4e580ff0b222e6c4e9832504ea1ac4a5e8e45122d09d607f859104d6272c5cd89d31c7e01a413a8949058a25843e3884300262a7c195427581fe0d5402388ab108209d442187191626138a135c0ff0b2209ac2288e3f0d5a1a044bb829f06aa26ec4a482f50b8e2104421884f0652159409a468180d21a02356c3871cb911461358949007e274c1c9935084d709ac01f89d301fe01a41628013153e0e4c76182a992322114195426b81fe01a42c88e3f04d61a044bb426b81fe01a41628047064a1d7418d89ad12c209ac2ce40ff855225dc1aa80ff008e01a42c889ad139a11444e9803f0f4226ec1c384f90b26399c14f8949188225846f582ed24be242a228c2a912ee03fc76491b6855303fc0238069055200fc00989d3139a1d6c22889cb244e144c46892e688a30aa401f801300d21d6c2a9898b135a1b844e942a980d2164471f89bb0f421e741d382a90db6272c4d689cd09f2114234dc90b198d11462e38069198e4674485829718ee258499c8c41129103fe02380690b22197c4e686630ce6272c4e485d10bfa17ec34d85d100d203fc2c88e3f0f3a2a4436d845081ff03fc009469b8d3638fc3d0879d074e1b6c154469b80d2039c5c146719eb63fd2326c0691889011e0348591008e193431186250c2e19c4340c7a10f3a0e9c36b82a88ce301a42c88e3f002630cc337c043244e1e14919868d041649a407386592896471c527464d935a01a43b38591139a193471f8d6900261fe430f898b12921bf44e58b8304ce039a326c9ad139a01a42c887a10f3a0e9c35882a90db6272c33185070c5251644c54507939a252445e93b4808f1644023897706aa141c2c885c70b7e272c4e48b9b0c3e53444e64507935a00fc4dd84f90a0e208a31fc115063616722ffc1571f69156e382898a884f479421484d50ca90fe62138d748433160c632857b146e42742ad42098b0631942bd8209043101de00a831500ee1b6209cc7e110650346098813901a10b66339828120a1091e034831b0b75030e2a48dee817f47d43c040b780d2187c05f8317033a200c31f80190186454c94d82d924ca1d1c2ff824707f202dc356463f833a187c18b81ee8c4f098c45b45df8f721122157c9c3055d172620f91e0818b1c9c54e8b8f01890bee17d8a508b47135421644a98802119423484c721ee3412252c4a50951011e0238e3e8a6b1eac53d85a3099249e2290c1b100d229447f8838720de274a287c4fd00de174c51e44fd8aae0c643b844eb9cf24ce2222c0690666013c8a388610889139e7f685b88183013402786270182005a0b4c069081e1e9c02782a922de05a222fc6210b0a117a249c6211152117e35188c687ab151c1ea86b503ce380222cc5af16e90f5e01986d714150d4e013835287930c54949439b863a2c3a1b7cdf7139a262c3bb892f1292003c340432b925e26b40478404855301a41e48035284a3972060c0c10c4d080e03d8315033a0a6a0edc535281102f620180bc8307100425784a703b63c020b7c19d0c423c020a1c6191e0104960a08bcc81f7174c2ea8868817b1a6c3014043805e03c41548043001205bc05e82a51de6050c91385770af60dbc1eb892b0e6208dc03487f505d6274446989ce817b15ec0b782a9017a16440c1870f122d02f601780f102de03ec0b9803f13a604941548043006215dc2be8d51017a274404a89050406155c0a88145070e4be2101cf030a36015c3834183807e05d65cb89d2817b) (ReplayFast.packedGroup 6 0xee01d810101b90146282806900a2014c032805512c203340318bc514ce22ea066c05512c201940288069007e26ec0668bc50625033602a896100a2019402989cd1292033482a89ca819b00fc1ff405580aa014c02880650c3a01a405881710ba203342fd82a70e6102c64e689cb165e198c283405580a2019430e8069167a014c4e68803033a15345e181f91fbe0152032c9c90a0a004c4dd84f300a627342df867300a210c43b48bdd233a242c48683e507da0a8415188c1116a31dc47087b91106115c40a84e11a761bdc13f88a080ab24bc00e911b18a9014e028862300a6360c175854d1a82274c2828069072601544b090bb062e004c4a49313137602c439280cf00ca272450685b70f01019628285dd038644944ff81ff00ca1b2c206828b16b9033e058829f12ee014c02a89d512c102c628280510c46014c2a68d4100aa258400989bb09e6360c18b89491d2a24bc4e9839300d20bec4218b13113a033c880405580a2188c029854d1a82274c1c98069056222ec2378a6723564c4a029c05313a61eac00e80510c4601a4379875d05d624bc4d68505002626ec2fb8895011e315462380ad112e227c4a4931315c22224425816300aa31342b3856905ca0e4402d8061078a0a8472d80dc80a7014403480531a1a46ac18c894904a22582029c9ad0a0a004c1f040518a0a02c44b0805114ce004c02940b784961432029cb63137501460588051139a25844c5850500d202dc01f87ab137613cc0ac89ad00a6288417682bd1292105c44f829711de212c29089ca80a702c44b08051139a02dc0ac898b00a627220acc7ab0aa21f5405d8977022a04d677c8842816f274c05b85510162229a05bc0b112c214144d6801313760e4c78740b182b214140348013137613cc05b89cd0c2e02c43d580ad056a2e9c4a48df70aba02ec4bb8115026a0d5442185bd1626400c1b540b182b2141400989bb016e274c4e6861703920064282892f002626ec27985dd1316352c98982f71292003c058825b103e210c43788bf122e072c7f881ab097e1a0c13b82a3082a10ea12dc39309e62b845898889222e3fec28487690eda208c02d8231053a429c15093a28393141400989bb014a3a5415e8001112d05661588505002626ec05b81c913a627244c585bf00ca13cc282824b0b16224c5738dff1116223c33f8159159e242c7ba86832232110493b81c30fc907264c589c900a62734279850504961eac05689490b9a24bc2c5800f061a224c44880b10cfa19fc43980210879014e4d6801d147d01464b080511392284448588b504d501464b083650dd214140348013137613cc12d81c917c2274c4858839108a2e4c15e855100a6037c176805112920a5c13a8a50857b007403f42758ba2258403485510e624cfc8f082bd093e0f3465e813684d7262c68889c8816f141405b89c90496461205bc1c906321ba43b3898b0a0a02dc4a4826b135a00742798beb0fee225c5898e530eda172c1b382c484d70c6474a887512161db4880834d0bda27520e4c6e904b6274c279898b00d224bc13a826b1a6a25244e4931303920dbc6fe8ccb12ed096e12d896105aa0c4e335892e85ab096c4b087670ef61ba46b487670ef61ba43d88069144209444a4425b8ece1dec37487b104b61734149425b8ece1ba4279898b0a0a24bc69a89c9016e2524764825b17550b162798ae11626222488b85090eda331c1ee81090fba1f643df88770b690a4e4c585a7135909f633389ac84d700fc4dd84f30a0a262c69a89c90ece1ba413e89cf016e09aa13ec9bb09e634d44e4873d175e2f6447a83db13962f9c58985d11a7e25820e4c98b125e00fc4dd81c9139e1cf418988f511f6328c5708a630cf63bf443641c9931624bc01f89bb09e607244d6801d1ec2105c3fb8cd5114a237c48587ef00b6172c13e8f210869072601f89bb09e6262c69a89c9125e09d40e4890b198e272c2e889d5220109d6497803f137609ae335896084b7246448d888f18ee238477e827d10d9095e0768344847b01a42a98d76844f0a5c11e8a5083bf122432c4181807e0e9410890970cb212842c640c381861abc2eb85d900dd030e0618475094a063a061c03f0186009c2508a1b0caa32f436d8e37006a02645a3410580d22bda073c02f074e3bca00fc7371991007607389ad003e262c4dd80471c7e1eac4e6801d1216077c4a48f210b26165c27c885d0ed21db433d83690f861f6440687e505ea10e41da814a803f039c4dd80471c7e1eac4e6801d121604140ef894917c225844d68f210b26165c0348b3d003e1da43b6892f111619ec1b48a1d0fb21f940d8838f02c5041668789c8803f007448580e7008e38fc3d589cd0c3a1da4663865f139617445b285fb1e32267200ec04701ce38fc3d589cd03be25244dd80690b2221140c089ad0b2e089c0b686b10f4a0e1c2af8961003a0d541b3836912ee1ef40d8848f02c611e4497401d808e039c71f87ab139a077c4a489bb0b2201a411386b10f4a0e1c2af8961030226b42c985970d761f94404816d111e0a0400e8257003e2c4442d8149077624bc08284fd00a9095e00e82810f7a095c33c904e803b0a0400e867b209e095e1db83bb061a052a113c1df12920bd407389ad18ee21140ef89490c6e26ec2c98597129230ac1c784910fd106064d680e71c7e))) (q (q (ReplayFast.packedGroup 6 0x18c2a4810f0cbe12bc0148ded07e60fec1e681370eb2274c63283db13a211d411091c5121613a4124410f8caa27ec23e8ded0051018e07081df06820cd48f082a50e5e01a40218b6f15ea0844105810f0caa27ec51e847d0906069c01480351bda154c2ab81f704ce274400e80630b66045c0a240639376274400c8a4b0f561d5c3a9828f139a07cc031896109f208ea087c0e103be0cd4021826b03be478408783cd01c20b543978af5058a154c216410f81c2084416a80350c96197c0ef834123c20a94397806900862bd41058e8b083e0fcc1fb802905b6274423a8513022e007408781f703aa05143d585b2821f01a40e4801b021e05043d291bf13a50b6e0ef80e1066a010c13542d58cbe0384105804300d20b5426987a518ca274c4e8801d237d0b56070864b03be0d0419a91e1054a1cbc0218af51d16107c1f983f705aa1d9c23a82db0f56292a16dc9d30cbe01a42d984d9238a1c2c384890b0eb621142ab832a85ab274402785250b664eda162cdef095e128432a41df8086077c1a2834d00d22dbc70180e115ea26ec105811d18ca00a44e882d505b6502417d8087087e1e944e982c50ed90b6e07080690086082c63281df1c060b6a16ac06900862dbc070820b18ca077c1a2811d0052380c01882d505b753e425142d5861e50220efc0e100d2010c5b7873102d6194c2de8b831c062bd44dd82110416002c025833901da00a483e803505f62a3463284ab094e274400e851b0aa6155c00c842b09b216cc6e287ab0eae0a3c4e681e900c6258427c8665018d03860218b6f00d2038409d872f2026478209dce0328920d2a070c0e1020312bc250865881c3010c84b80e1240e1632070c04300521cbc5e9858c808701a4021833d067e04ec70180a12892002c17280e106d61a542c192d903bd0386021833f014201a419e8e0302760b94005944901c2163423d84af0cb10386021833f00d20cf470180a12892002c09d82e501c22e0c53a8d6881c336f432c8bc925b2133c53d40a180d21e12021c0690f0a010c03480a11c06175c19d80e1075a0b9432e83d3090636e453a85b881c301a40508e030676175c070804f085e0dac96c87731e0d038603480a11c060cec2eb82d513a2040432e865b0d620b9432f83a713a62eac07089168203028416a8043070e11f41e7848314ea37bc4e989d10aae0074154878281430b54021838700d24784190883f05b6194c1a48313020237541d38489099e2e6c05043138eea10ba16dc069107e0c848f082d500860e1c16d83a7074a00d41b583130f561e4c050c5bd01424d140378b47074502864e885bd2812021c19889cd0142155c11183db06ed0cc622c86ae8627010c16d836b13a20e9c1d2803506c601a441f85bd0642478416a83870f0e1e7426483310692082c32483132812021c050855704463f6c1ed88e3139a0dde5ee8d2712c50cc61b18331070219621b5c7a7085d0b6e08082db18c9040696c8069107e16f48f082d500860e1c1b583a30a920eb4080436ba3c201bca048353027e46bc278436380d220fc2de82d500860e1c17283ad027e461c189c06f07450c3e17d80a10aae176a17dc5490bb50b5603482a51c061e146648ccb29f2502409f82d505ca0bec105833120f90bee4958659095e431a172c18f20650b56329892b019312848634043807e010c1d780c904d224ac2bc90c68193010c01f8387075e40cc01f89d300d21e142bd89d1244e49a44c0834d07021db471d89050ade2b3c3c1801d0a922d1c29e882f1e3e032418e837e859b272c4d685c7296d0b164858b9320d626b215ec36512c10a9e2eb864900160d2214ec9cd139225844e5928912910a2e1b182b885131a1c2e8865719d219548e392a484ff17648a2403d89363afa01cc03d007109de2fc85f12a7109d62a38f4284df01ec9c8426d8ba61eb20c4c7b9102a1f640c48363210109ae217877304cf2ddc1058c6484c31e7c2508a42837b1b443d48689186206f43cf8a3706ee1cac2508e2284b7162429441f183e220ba10cc7870f2638dc1088181212e2b62103c5850431039e09e80e68157051c04580aa8233188408c41a991fe1f3c4798a1d11ea213c1c4829f06aa1ddc71883270352081a128ce89201a022450342478422082c456803508f62454435422b85661d0a0ffc5bf0d2215ca03bc55500ed05761c88a0281ff16fc7b480ff092e057427041f9a44e38fa0ecc5d510a9075e0348b0f0a92122c28d82cd1135005e00b80690c3a23a42a984010952119418e8423253a17e47a141cb87be17820e4c625048d071eab18f08837b0e9c1d280350dae1a240e38a6f099e06f432c41c78d121cac32b81bd86621de20ddc737038e35b20d0c30f03622bfa07dc0fb2535058e0d08f0082b308ac3f588b2819f1f9c067851a819b274c03480cd0b2200742a080871a5504660cd8f00820300d42dc854123f23df428d879910f1032606491e100d218a43ad87b104c21e140808c5125b20eb401a92330512084408c862900d248941c081ed0e36111c22993d50a350466a25887909ce533c2a041018fce146c23180cf895616340888a58819b32cc4e9406d88060fec200803f00d2099c2e88731084e0762032c9f9064100e601c82e280c725744d7913d128901560dd81bd04da09bc5b740538f5601a4036811903ad) (ReplayFast.packedGroup 6 0x2c603780a1804a02c2037c02500de2cbc050800904aa01344e88f030a923a1403489cd1392258453c8b39117e23744c586ed1fc62f72037c00904aa009402689d11e06152403481c9095a02ec209806e8143095402689d10a92028405d80cc814300240128357165e095402689d1052e0ac478185491d0a01a48e282ed06ca24340378de1119e015c17d851b0b1a045c050803b080e14ec54f831b079a034c4e5853d026e074c0f2863d0f1e1e4c64d40a184aa01342a4806908b246ac1f98a7523c2033a048c04912c100260488009013f027c018c04f0061027e00989bb004a00c4024807281230024041803080cb013c032407382f2037a032c6e30ab10026034854900ca00242e983fb1bda146c02b809109fa2b2c753861d0c2e006c04f80730f220b2c35187310f4e1d54300829513a6028406883ad0761028601289cd0e1a002407b8f3f0762021c1c3831f0e21027e28d8027095e143a039c069159613f44e8858d007e01cc4e940918a9201941fd851b1bda174c0348cc9225901960348af700c901ce45d826480df274c2a480690e3e2582032c06523c200940378023023a0b3a037c06f268a0bec0148cc100de4d1417d802900e6152428d882f23c201a4048955f00d20e6a048c549009a16b2039c06f105e4d1413a80190a92146c17d806523c200940348d430732118c0b98731156e314413185f103da0c72037c06523c215240348b470a865024269939300e601bc21486390c3a0304048803f244e1fe400b869d023102461a9858d030612bc0b140658a92041402594cf04ea17d2031c6611299010e00e8041997226b201dc54905f6146c20383cd0eb100c64e880511339009601889d100a200944ce4031804a00c402189d3009e010412a85031232004c0278049108a274c1928265137600ec8a784f315b9010e3d387870d4e23e472e404180d21644020806513a50106024804f004a27344b08255057e2522018c02504aa00c201dc29705da2e5c24a846718fe246448b815f107222242b485670082049c1e587bf100a00ec14580dc806302440128013006201244b0804f052e018c3d38779069a010a048c025002601a42c88e3f00cb34e43d386a70f41010e027829700c61e9c02140639376274c0318859122e140a021c3c7055e27244a485bf07e100c60508a390d2a027c0708695022228e402780650c8a0d1c13886a701221b9401884d709aa010a048c02500ca1a540888a390c8a0d1c35391e107820a540098049009e018a032d1e107820a5434a8065022200940508a39013e012402780130122018c5258d39067613bc53a409180ca1e1c02780250d1e004c048406581da0a5401280130f4e1a3c027806481db028451c8695013e03860348730813f1cbc1534091852a01964dd89d31d9226744e484f3072616fc7b140639c7e0f1c4e9814f0a06104c48c8845172626b47f88527172a29a2021c0690a7a1e542a88bcc804b009403186b1008601a43c280650122478441f800b289203b4327818f06860d344e98e3f013e160c65489d0813f28dc2c6409180ca010c0348e030682425c03280691c060d042eb80910cb611f423584bd01aa26ec01280630d6216341b589d31c7e15ac48e877e812301940348e030682009403186b10086197c84b84af0d2a274400e858d194e0642032c063008601943228381068d0196034804300c6077c70180650122040c28d809f01c1040e1fb8141005103862a98069097a009470180630a26163423e85a30b91024603487850086018c0ef84bd1376019470182a5052a175c1e080250d62015c04f89d1003a038409d820b0ca200a424783f70b9228f420680910da2273445d87d112c5024620686b113a613e44e8877f1232245c6538ca917262044444823126d614b42b485c50122040c512413b8bae2a541a340e1804a26b204fc42f0eea362c63240658236010c03180650ca2425a032c0690086018c0ef8e03004a01942a9809f0db610b4289841e813f01a4012804300c6077c2eb80650aae196c57a8e03054a1ac44e98e3f05521dfa032c0690086018c0ef85d70cb62bd40118e03054a00946f6806507e6319408b809f01c216cc0a292331ad103864e886b10275027e0348e03054a27444dd85d7004a018c3588087077e027c01880e102771b444e681a70276242a0d3d189238904ee63b855a81c31ac403480e10ebe1d8437f952281c3274c18d866911c90096031804300d21e14070813b004a002c0ef40258a9237b401280690bae0fcc1fd83cf079a1d6465e85430a7a15f409b809909ae16e209dc0e100d21e140318043027600a417d81a703aa077e8f08c93107d0756034878501c204ec01482fb00c61ac470185d707ee11f415285c907f228f465e8579225a3194206803501322d1c2c888f913a6383c3bf8221123231dc5af8248834f012c70185d708fa55520a0c72f23c20f3c9b8413b80d2010c2a480e1021e0dd4105802702763e748f08a290b1904ee03480430a92038408783750416009c3c2833702761632087c20b06860d1c39791e126e228a41e9869281c301a42a480630086190425786450c860e043988cc9107e0d1c84b80290d2a36f47de89d101c2172428d842300ae3c8c06188bb09c903862a48069079a14f42b8835280c701a4070820b0422077c39782a523c2)) (q (ReplayFast.packedGroup 6 0x26b402980a500124cfc2ce88451232010c9a489d28087014c0528009135a16744248831007e26ec02189d100cb00244bb803f1376014c17b829f267e26b43d3806f055e27242df86fa80a701944d6807300d224bc02991ab1316013c004897700da105c4e9838d1d924d240e78919139631dc2ad861f15962cb2032c05300e6013c497800912ee01342058083002626743d389c91376274c2df84f31d9239dc509405380e6013c0048977129201fc4ce8065234625841a78301013e00fc4dd87a700a613cc32f80df1aa60abc4e4409f80ca25844a48073009e27340048977173a274a048c85d1232041c1de8ad70d061f7a032c073125e01943d385cd00d9019603f892f00e6024403280131376252402789cd001225dc4e986b714260a4c43a8918812301cc02789cd125e01a48a387a714b901fe039892f00fe028c27e844480ff24bc2ab894900e6013c4e6800912ee25841808b9d13a61e9c036851d267e089c0188613139101ce039892f13a201444ce8557001225dc034831b159607242f789c9139a4694339890b116a411c1ed89f700a2267403491ab13162b2c4e48673001225dc8d2890b116a411c1ef85bf215e2cc4482884d007e26ec4b091cb02fa39cc99f8c7080e72744004807310860452039c92f00a226742ab800912ee01a45898ef912c20c641c284fd0ec2006c4e48623234a2732036c92f00121e9c0368843112e22fc08a8069153e28848d5807f0ab61644326406d8f4e26b40348ae1106e01b454f8a21235626741258c4c80db1e9c027803f001225dc034894900de0abc8a389c911e22582031c51d0061014e004812c8077013c4e88051133a1474018800912ee00ec0298df6807700ec4e9405381462cca01dc00912ee0a7c2a4839d00d22c0c589804f13a200248804031806226b401f800900d215240298063009a01cc1a9806d0076286c08d85190b1a122c2508e0729f2175c10a406d8a92187c03681d680e701340348acb018500c601889ad131601cc026894880e701cc597803f137600244bb89d113962734331835507120a7c3388ff509be242c486890518ee23844268d8f19420d6419484111ce501ce2a48d410c4a2522037c00900d201ba018c1c1001225dc018805300c626cc733851f069a1e9c2044063801201a42a480630ba205c4036903f1bda146c30081670b562a84a2240638a92014c034862f0d922c3c061803b063a2be4a7c4053801201a45cd87ab0da2014c8ab82890f3e152471b826904c6132c7898ded1b7900c6004806900622744031806f881e4c8c0b440638382013c59781b1001225dc031845d142a277a031c7a700d215245d2800912ee0a7c024c9cb267e13aa018c1c1001225dc4d68031125e028c08a8047826a2582018c549036207040048977014a21041aa836f10860ad45898aaa804b059414340098012095404f8009801226b401280310bba011c02789d11e0616fc0248063082e01bc3e489d280df002402789d1003a00fc4dd80ad09f2471448280c51a99018e02380490392002402789d1003a009401885dd1e06018c4e9803f1376497405684f90225018e0238009009e274400e80250062177478180690726262c5e88333057901260238025006217740248c3324ba262a024c047009e27440128031082e17ac45f931316b9011e00489ad00621774012804706ae273403189bb165e16fc004806909f201244e8801d00de0a9419987ff171e031c2ab80ae80df13e48e2890b121a22d463b8f611022238454b9047052e115c07f4049806217740128357137613e44e68063165e16fc19280491396258414b8811113a203c8bc88cd11be210c45f824f083a43ec1ac90251b1e08cc0fd4063939a00c42ee802526aa01241978297008e0d5c4dd8b2f0b7e0024034866113621c5405d898f13a61e9c4614047804a2cbc01885bf0bba002402393550f2201244dd8ed1065e13e414b8c8300c6253a023c025165e141a018c9c900e6013c4e880090122274c3d580470062497401f89bb004a0ad42ab8019014213e4063889700de352c4e58da311cd01be15a85570f5601a430b875d2aba0024340925d004a14d418e8a010f360a9403780e716b22b242ea819706e238a2050c009135901ce00489ad0122274c01f89bb006201cc4e4802500d2028456580b10032352c4e684f91316105c4b0829722f2272a058c61f0aa618e420081831bdd028604889d3006201cc05089d080e71e9c16589c8806302444e98031133a272402889d1009200fc01289bb058201ca048c009135a009405889d10f2226ec1c9804f2692245c27c8091052e239c4e540bb809225843c889bb09f200241c9804f26922464422877b1c7e0a5c85181b51b4902c60588917162652ec0588919108a2e4c05d80c1004a3c0c03484fd019a0ccc00b40cd804a02ec78180b1123221145c980c109fa00646a580b1123231dc0128bf481830094781805107261dec0048013078e0fd4303895b293e00946be8013001201a459e821a81772e8c058c009003a2e5a037c07d0bf220b2004c06f004a02c405d89d3019a46c40608009009e274478181b1072629e417a8843122e17ca066c0b1009e274401280091e0602ec4e983932239030601280090162013c4e880510176274c0378c8e816300240128b2f00de02c44e880490539) (ReplayFast.packedGroup 6 0x2e39f88ff0f9e23cc50e88fb14c623d45898b4d006e0a94374802927b603f400581772812021c88981b5036e27242f2809d02b200f4459409d8eda1da41b3867d10a61f7446c87bf0d9e430204dcb2b0a35025e52d8459030200d2041c0090da201bc0dd801d00660704034804f0dd231244e88af30012312458991c50eda2c4c5a68737007e26ec3bd8635069a0d949b5836906ce3ea433e88530fba236404082950542230403592770f4a17942e18a7507ca256422c895a81031cfc4798a1d11f6298c44e90291d8206d46c78b0509821b3a037c6e9009e00cc00e81c113921cf447a88f311fe2c4c50e87cf00de2d4c33f8977267e214c1aa829f05f220cc1db9029050501fe019806d009e01dc94884ab09a101ce212854f19dd00ce004873700da01a402786d1007e26ec0398033005e426c03f87a50b2202041088b770cae19641a6872f0bae11ac2449031004e375406a804b03464a6c175856b114a221c59f890f0e7e1db44f640818da201fc039806900123c744e782f90e7e06a44bb407f80e600cc036803f074a4d049e585d7179101ce0048737009e1b4471b87a500e601fc01a813f0102207431840818e6e1b4471b87a500e601fc01a813f00da00fc04091e5004e127450540818e6e1b443d28a7500da195432c91ed21f208d45de871a80ff0024036804f0da2109426684c70c62196438d823507ad01ce00487370da238dc3d2838700da01a4027807300fe09fc53a8545010e020439785d7268a20bc6e689611a4e1c02040c06d0da21954741808080ff1cdc368807e810313141eb407380d2013c039407f9c6e1e9429883a880e700243188e37007e33bc2a3858680df01a44e8406d803a197c03485e880d738dc3c98daa80d31a2461887a900d21a240de86d1007e04741be823f0472071c90385d7179248a2034c6890f5206f436890850ef23ecc13084a123d9019635286ce80c7105c115405380120be4079404f80a6013c10886d10d0e174432a8063074e00d424184c5254a1e3441f406380a6013c368868704fe174432a824700c608bc300861b0762032459a406380a606f402786d10d0e09fc2e88655048e007479391e127f60d12029c5d10da21a1c32a804f007e014c30c85fd10be08ba029c5d10da21a1c32a804f238e2c7430d85330039014639b8a5b04fe084401a8e37090613344178544809f1a1c2ca404da3c2095a024c2f30765011e32b82470ca9010e035940880774a44255826f22aa460c863920e80631554254401d8012273a00bc03f1375004e9328d7f08460494552400f858e0dea004c00f001225dc14f933f0026252400b89cd0502014c186801d13a600fc4dd81150092399c4218847108a0d5457087cb10ba274445783bd0f4e02a422a8ffb133900760048977053e004c4a48017139a014c18693130521005e029801312920c34052800912ee013c4e8805106aa267400e803113a60e3401d801726260a7c455809713922fbc13d83b909861b2c0a3867d029100c692e803a803b013c4e88053014a00244d6801d006224640ba803f137613e4295400f801e004c64e80528063014c00480a5009a26b2007c00912ee01a4018804313a6003c4d68063008e2732031c04313a600244bb838d0dd24d24004800f135a014c0528919009b21142ce4047809e2744028801d133a38441bf89191132262a007c0131292014c0268da11316003c02189d3061a00244bb80471d92284c48c8821115d013600489770086274c1c680530026252418689c90386011c4e68ec90502284c48c891b123e31dc47087cf16c2314c37a83bd020e120425981470fc9011e034804f007615343eb404380a6004c4a4830d001225dc0218047161a1eac3d389cd13a20d5402689c9267e0b62026c043008e36840314047935a010c009894900a6011c31c86671315011e00489770062014c0098949061a1be44e44043933a01444e88065002625244ce805113a2013c4e687a700d21d7c3ae800912ee00c402980a50a9a18bc04e8ffd139500c6391805300262524186800912ee00c44e682810086274c1c68ec91426246448d891f18ee23843e7860d0c1e314c37a83b7077a06bc2598499040a051c50140438026252401889cd001225dc01f89bb09f213cc4d6899d161a1e9c7cc89d08063013c4e88051133a00c401f89bb0f5613e458689ac8063013c4e88051133a004c4a4805300d20dfc4c5803b04f9004e021806d008e00c44e9804d1af2267402889d1009e00244bb80131d9226ec50984f31232223c2c5404d80d201341834031807e26ec0368043006201340bc806e8063011c021851d13a201444ce823d006101be4e4877b0102262c026899d00121aaa023c06d0086014c0528009062e011c4e8804d133a06b4533883d15da01bc3bd803f1376020427980b680df014c05283170012010c02389d1009a06b441a804f139a244c4e9404780860024028899d0a92011c3128d410136274a023c00912ee0c5c4b08ef910b6210c175806d1392014c4e6867317f6011c771406d8086014c004897700d2020c30f89d100a20d544ce85490c162b7c17591a312c23be4421885b17f62f8448588390572011e0538ede808701b4021804f13a226b40048977062e011c31f406d8086013c4e8801d001225dc31280690eba1eac48489d28087)))) (q (q (ReplayFast.packedGroup 6 0x30c14a92650372001c1d589d312ee39243a2859111e6051450e8087061106ee0d6816998ca1a5c10493930782115405081e3003a02d40b4874111e62b3c50e84fb13a624bc4bb824115ae0a7c12841b98bae48cc7119207090651820d6c191251e078c00e80b5007f1d1447d8a6301ea00fa066c01d016a1d144798a1d00320ba403ad28f03c616146328129054a03342308075272602c402781bf03da08d44958d8503530e9c07b41a782de274a061c2d70326030a0ccc1e30b0631940668184832300740c6c9d306ba342a061c0c305ad061615293db01870664061418186ba156a01fc181007d060e1ed803e8303272c4c589cd194202e621980b882df41944d640cfa522152c4318407079a5214067416b809e05ac0f641698d12082422a877518ca0a941af80b100ea030a0aeccbb22d633ba09bc45908c229d471b924481d348cc91440b786f20f2205ac2f9003902ce2df86b9158102b61c7815c807f2724742874511ea2d3407485e0800b001422c858309da1cdc059803f015a034c05a81370eea00244b080570b6211642a3820d003a390c0b788f512f211cc49f40b5a7263ecc6fd40b38b06151c39b80b502d23ecc0cc801301a6108c70081e705a100162c184590f5213b42a387370a82001405a807723f64a8440d4005803a1ea42a387370a8214f421193450b06116427680051afe3ecc0c980b0800b00fc2a387370a8214f421193450046015c00b8961001229ac0b7809901661b9c00284690a2e0f6c05b40b580461cdc0c081690a8229ac9a280150dce02d40c681b9050a07a20c0c423089a0054700416f85324d920b4ce370e6e0a140b48201026d05a639b8e370f261e3ca328137a88a30b208cc72f0bb2175c3f640c78226196a05fc0eb017e2d6c09b40bf822e175c32a409f87421b340db80be813b1cbc2eb81370691025e10886dd0cad02166c7860f0c1a06dc20a406f8caa3a0c08980288063117c0378031010a007404b81190e7a274c4798acf03f2552204bd1d1003901be310840102de27cc39785f907064732018c017010a00c44b0809700de027404f84f902d2328a04fc09d00de02144b08031052e3db44d889330e7e023c47989fd201628742c4409d810a25840188097002e027c04e80810b8e13e414b88110d3501be042896100624b44178806e8063188400a8030812f005c04b89b713c624e427c830b052e3db2042c54710f6076413a86210a5e174c9a285410b22124c2fc80851dda1dfc48b8b132856025c0638b4e810b124c2a3887b03b209d4310852f0ba64f54206804b080223142fc872f00ae22a40c0862113a6005c4b08149004e12bc6ea8053059e180c8d1817705764534042883a8303124c0ec82750c4214bc2e985f900961cbc02b84010cbe007408c8603235e05dc0048961059e468c5774043a5220fec9329291095605247e68111032e010a0bcc2d305ae067405441758c3606745c482770c0505ce03d903f04ee40e2097c541025e07c2092c26d2725009649588790049046e092811b006904f609e80f882e30c9c196820501b2280a02dc05b1f8905a64d989b10cc626da07fc0ff1271059e22c858314ea28dc13541658b8e412c95441638b8e1b0c56040a385f20bd4051415f8dde126437a40c58e4a0312049c4170125004e2a38012808f09fc023414f80462c520a4c5630b19001e2b18006800b158c00240f78ac603da0a0c563091904ee2b1848881f3158c07c4137a89226ea09ac579137504b62c089ba81d703ac4dd40f181e226ea094c57b1375049e2bf89ba824b16a44dd411d890a26ea08dc5a51375045e24389ba822711fc4dd410b89ea025a082ca9d05b9040e39282ee82031f3404e401390c2004a07fc3eb012d03ce182818481570bdc05540ed804e2ada073c73d012d01ce2d7807281c3175c1fc40df8ba211c2069c5470d69033e39b8136819b0aac10340c98aee26ea063c96b060a025a021c82f008500260048c48818700246e640c180120f6205dc00904b102de00490a48163002491e40af80124c62056c009193102a60048322814700244a840a180121eca04fc00913c1027600489e6813700243d74097801227b2041c0090f69020600489b480ff00244b4406f801224da036c0090e7101a60048632809f002431540458012276201fc0090c5900ce00486308017002431a804f00d2002c01989cf0ef614e401f89bb13a226744e489ad0e7a16fc5f9910f1d0e23d447d88f306aa0da41b383e507da22245318b8f0fb22ac4400887708ee159c2b68129008900ce034804f0dd200cc1e0801d13a2272401f89bb0ef618d42df873d17e623d41b4836716261da4429867d11b21f7417c88c1010100ce00489cf006601a4aca89d08067013c034806d0da24994019801d00de4fec137406f807e26ec027800b003a26b427c89c9125e16fc39e83111d0e23ec4798a63143a2e3c558808d011e0a8c15982a1083601967da8a07071e0b9a019c0090066273a01ec41b00ca1c4a019c9d10012499401f8bf3069a00cca4c827f27263732019d26522863ad432b85d906a6068a005c00b007e01a42c3400b80de013c368806d04fe020c15287371c0653e403480970136007403f8053021616f4019835f14b600fc3bd8635043206043d28035070e12c400584a1094e040426c833f03b5) (q (ReplayFast.packedGroup 6 0x5c00491a312ee262c4e6834f0e7e2a8c47a88fb11e623fc41b884f14c628743e782b70036216499f8241207a391c01c86b902060212022c02d000a00344b080170012468c4bb898b13960d3c39f85c711ea23ec47988ff113a20dc427885914c628743e7850117ee006c0b1816514061eec0aa8240805b00140068009002600b402292430d1e17443c584011e3605dc39f88fb0f9601364e6894926263f62022c013001a490c0168031298900b60068005002600b42e882cb24863194022860500d21e2415640458ba21a3c00b8c650b06082c0a7938911ee0fec09d402d800a004c004800d12c2262c92189cd0e7e23ec53188e111ea232c1928dfd1396527416683591e5a171c6508411005a4ed439b8af70bba0704632819b04da00dc0da8188805b197c351863d01fa209a006c129008a013437480050012274c39f88f511e623fc59f8837159e28743e78f750d06440c0168833001a0a5c1c99435012240f4141404d800a002400989d30142270c1658af10b4101160028960803703641c54013803a004c4e4400382b61edc00187bb050223540b686ef02be1a12009c013000a468c004801b12c2005c02286350e7e23d44798837109e28744bb933f04820d3c5fb90290b7e0c9c73581b503fa3b044154045802600148d180090036258400b85051d0a25dc4e5933f069e2a8c840873f02fa23d447988ff109e22747598a1d0f9e31c428087b906122fec06b87f1014e4b8a01fd33f135a2aa442c8cd88027007400d80730e6e004c2c1854708b228dc53a803f085e059c3c2878f031e33bc211804c807f160c51b84590e6e490c00b8c65028204dc8f083f308461722009c9c9000a0024039801b2486011401f854b0e6e10bc3c2877318ca16142c187750416043c0098a7501c2088a022c01b24860014004896113161cfc47a88f3143a23ec5318017139a20dc5a680f3125e0a5c17985bf01662164022889d00be0e4404592f080bf14042df87e903c23b0402f907480e70074002800900361d0447a8961002e27244d685bf1cdd011633a83e88037274c00e800500122bc4002801b025201cc5cb401b93a60074002800918ea011400d8583146e04a40c6842f01423194105807f24661bfc381844f01a6478203fc20b0b061814914872b0bae476409d401b8252001400d404593a6007400280450252002463980738012468c4e4897712c213ec1a7873f11ea23cc47f884f159e1f3c1948c430772036c2b290ab02c23982022c9d3003a06440948045000a0024039807f085e1cfc5a788f30d622b3c3c183870eea09aa03fc54b0b32166c4e489610e7e0a5c2df809f11ea23cc7548c690fd205f47604073800a01cc00280090e8223cc50e88f5025216642cd892f001b25842028089052e00348a74073801231ca022c9d3025201cc002809900fe0204022897705320e340ca4099825201cc00280090e8223cc56784fb02dd01ce03989d3003a04a46328375000a0024578800f02de1ac41c3826a80e7007400280090e8223ec5318180809f02fc0789232809305bc007877d18e5006e0048741003323cc567816f001e1df45cb401390c6438c32d4005a4b20012006c859140d001e0fa8170800b007405a8007000a1154009807b0aaa21840f182d704de05dc75a8019002e4a3c63285850b061dcc28d83db07e6003403986e702765212006c74511e6287408a874511f61f2c071892b00ea053495a85bd019643c400689d71296524c0e640198026001c430826f000a01ec0f182d71d6a155422a801d016a013c0948c650b0a160c05081930a3603a41f98019105e502409e80f90a7e04c422140198e8a23cc5678a1d02de2212009c00508aa1dcc10481e30b063194003801d016a004c0c2801a8027001422a877304123194003801d2726175c024807500321cdc009903e8033006450b4075854a038c0c78604809305a4002c007003a02d40c8928f03c6001403d85550306146a002c00503c6001c00e80b518ca066400dc0c30e5a004c00d40058322078c9478017000e10c400e80b50562141463285830a2a08740248e8508b21cdc00284ed00261cc40ae925b0b22197c12280b105a21cfc0e083d511ea4e4c5a6888902a627242f185e1030e206443283ef0ace140427f87c08093064400e81e3251e02d402b8a17153a005c742874511ea23f43fe89c9135a24bc4e68f3d015637f41518048809f0e1c6c284fa80371d044798019943a0ba2007d0911359001e00e80b518ca001c03d80b70e8a23cc50e800f054a0452007c01d016a3194003874511e6287403d80b7022a31940039143046e006c0d6801d016a078c34b8583019e1d1447a888900f604a407180ed031e035432c846b135a13e42b64007801e02d400e81e300364a3c3a288f3143a16140a88019035a319422a81290332030c397829524ca001c1848087041e481c42b823702d60452007c01d016a078c00d928f0e8a23cc50e8019035a319434b82092726175c03a80cd0e6e40fc00782c3009e07bc08a401b98ca06b434b845503c6160c2c28129003a02d4050814500f602dc00d80e9034e4a442a590e310c6101c54881b92286026439682de834f13ec3a288f3159e069a074c2a517a6082c076844f25b203dc09d80e8828b06b40dd858502a2115405081e318ca04a400e80b50332) (ReplayFast.packedGroup 6 0x44443381a280df01bc0c640198052274c063801901c31ba406fc0a50035006600480cd054a00ec00c873c818f00a44e980d900df03340378009003e031a037c0090e7a23cc56780cd003e0a9406e892b10f22cd41c38b37075e1e04064813f0d62194c08b864b00e201ba063c21310ce1764863868b018d03761a68bf281b7049400440d99e062f5a06bc73d11e62e3c4e488f513162d3447d8a6316fa16fc4e689ad0396173a057c2ff015d01c6038800880b30bfc03540358caa195c01a8113023a0164952403b8076002206ac41b1f6a3abc07240cf8e8623d447980cf1139034e00089a2819f28745c7825a819b526401440cb801201ec2aa8f4281874a7c004401b80362672060c2b1001102fe03a8042817701e401f402b897600aa01fcad500bd0026004803e816f11243b4409d8d620a2201fc03f0039010e39b91570f0e29d447c809c8007000c02140b5800603fa059c003029102be0018224814f000c06040a38006042a03cc00300f1028600184f6813f000c7a6409d800602ea04dc0031b2902660018d68812f000c073408980064eea042c003015d020e00189e280ff000c04d40758006020a035c0031271018600189a680bf000c4f4405d800627c2028c0031329013e00189b6809b000c2c740458006276a020c00312a500fe4b0800319862742018c73f11e62b3c47d8a63226223d42cf85bf169a2c4c01f88ff0f9e010409183971e2e04e40184041807207fa01fc67f0ed608b42f1403986d22c6201bc679194500d632b80ef0e32097c146402d8d061b1c884817e8053000c4e8401f81d636f4027401b8e7a000447a4007808224ba002c4f31b7d000e00e800712c20c145798003000a026403f801709e6007c667834d0d32001c4b08837193e05dc3594005800e368a001c00700fe2584182801f002e00144ce89cd0e8213cc14b88f511f623cc47f8e871eda2b8441b884f11c228745c787cf0b7a272c02290290d1e00a4001811f07220d6c00d818f05c626b44bb86550cae022c028892e805301fc00b84f3003e001c4b0856100ba05dc3e2850c800701fc00b800712c20a5c42c888909e60c147b6801f0bba1d9c014880b0fd200b435e908102963004001402d900a01fc0038961002e0d3c1b080dd0fba11b42b6401f803a001c03f80050012258400b801f139100a642c905f1139007e01c899c800f0074002807f002e0264026805f00161a3c2e88029003e037c39e88f511e6287447d8873109e13cc4bb933f022a2734016829f033a18840db889d1e36262c30483db093e0e7c21b865b09ba001a014c07f002e00a439e88f511e628745c7897705f20a7c01f402980fe005c04c84f3009a017c34785d105620c941b982a5012e01d407182f904e6063c01a8741032e2f9432a848308f623d401b805708d600a4444817901fa029403387f11002403a02fc73d00be01fc00b809909e60d4447a405f80fe005c04c84f3009a0dcc66782f90e822f9447d805714c641040ce93b480b7171c042404d9392013403f8017000a2674279824d12ed01364e4809900fe017c005801709e60dcc15280e3031e022439b878700d61e941c3873d175e23d447d88ff15c21f2c3e7850b00ae41040bb805705a60bac279804d0b7e05649c88e87125e0a84030805a8113026403f805f0016005c27989cd135a1cf447a88fb11e62b845318b8f06b616fc1798ab11d0e029c3f4405f80fe005c002809d0f52017c0448979013e267a044c07f013a1ea402f8017000a02244d0897b013f1cf427988c88113026403f89770e7a23d400b84f30111017e1b982a500be2d2c7e68111004902764e489cb00fe005c04c84f3024201fc00b89cd013213cc39e88f5226605dc5708a6120810266002899c80ff00744e9807f01320014004874111ea23cc4ce84f3143a2b3c4b08393052e453c928878080ff00744e98005013201fc0c8809d16fe028c3a088f515c223cc567899d09e61a0c50e839315ae25240d881ab05c2444c88185090e4a0a8c0828a0307861eea04ec01d13a634044e98099000a16642cd899d139213cc17c85bf0e7e027c47a87e915c2029c44e4099800a01fc0c88099013a02844bb8b330c3607740cd80b28143174436f80df0c323814089849f0cda028204ec127032201fc344804f146e219c05a80b7166e084404e9340816f28dc1a3820b014102d6344804f146e02cc064820b022e0b2204cc099003902ce09380a1825a00a204cc9d3000a02840c8807f013200243a088f3159e0e4c34487810d6209fc0968127005201bc51b820b01390266002807f03220264050c99d09f60282053c727043d02864e4897705f20a7c39e85bf013e23cc61c8acf143a404480f40998d12013c1b9892b025a049c7c340898b8251c2042c8f5113a23ec53188f3018a412422d85fe8103023c889407f80d20072039d01d139901a64e98ec91a15017e1b98778808b13cc8ea403989e60a5c7254031877a08a41dc401382be004a016c2f90eed004e7a986f4801b23043f44005803a001400689610012004c016803908020114018868f0ba23c6c3c581770e7e23d447d88370f962fdc323403180260014006801712c200b401c8045006200248d1897713960d3c1818f6d00ae13e413a89ac808b333c34c8c650486050a01cc045001a002c016800512c2))) (q (q (ReplayFast.packedGroup 6 0x1e0478b8eb703421ac4043808b008e1fa450188c10f7a0f04247807100990056001873f11e62b3c4e9807f1a460a22008c3951ca1003e03c80a28007000c014400d805a1f62001c00300020084011801b002e000c0008635001a38b465180110de10036066801b00060004063873d11ea23cc5a68b13143a003c3b5834d001a00540bb8eb506862a5c1c38931129626bc0d88080802b031c058400f80060004716873d11fe1f3c4798b8f11f6298c3e580230036005c00780151262252c4eb89af2926441401b808d15523e4451787dd036606bc40b80e107cd0056001801b001e0004716873d11ea23fc3e788f3143a23ec53180230ef619cc00a4023806a006e00d80d8804338b4469401b8132008431a8003000238b439f88f511f623cc5318acf00de328c58c8231002226a400d899e8043000c00080a91c5a03340638ca31632197c1a681111636185475a80b0802313cc06683250e7a2fcc5d788f506d20d9c5708b1311123fec3b4849b00421f0c43e8807201e0f14015400397ae000400186790cf619cc4988011135e1cf447d88f311fe298c50e8b8f0f9e008c00b84f9011a2aa49e788b1011e162420d80cf05420a8c0f08fb504f23e42011c6e90131004600186e91e06000400780af203a14da001cf030c6a0004001877b002e002c49a89d70cfe16fc00789b30e7a13e447a88fb11e622745898a63143a2e3c554808d0622214c46c803d011e0a8415180650189003e066800d801602fa001c00100a6000a002c00100a5000e0e089d300622722000c003008623cc5c788fb0f962384002804f004a008c00682f90002017c052844b001e010404d809318ba1ae40088050801f003407f800e80070334006802500060014000800f007e1cdc01d400f8002001417c873f11f6298c012806109e6008c006805f019a031c04a809d0206003c078805101ca015c041809f01722232011c0230087001404b4023800a008c027865f001e0104012800d05f2000402f80a511f623cc049812b0f962e3c02886bb0d723174008c0cb002201843e9835b0fc9008e002865f001e0094000800d05f2033439f80230e6e00fe0638b83010900ee002807900ba0be4000803e801f00340668095013a03f407d84ab0c010036002800105f21cfc59f88f5169a23cc56788ff0f9e003c020800d00be23ec4708d3b01361ac425b8043009e2874531804503622a5c01d8ddb16ba05ec1c882a301a9010e002800100be0a0417c80a5019a1474021804900ea1e1a01dc8a3208e125c01d404980ba01e435f80908087005c02e80790d7e2e5c1de81231ec90036002800f0082000417c873f11fe1f3c4798a1d11f6298c47a804500be19d433b803b070e0e3c1c885bf0362010c6158b5d009e1ae420d800d1bb5010e2df80a7185500ee002800100be0a0406683251d46041c060400f8086003c01281c10002001417c873f11fe1f3c47d8a6311c223cc47a804500be0334063803b00c213cc5a685bf08ae2a5c8238c6920920f9415087c10f76206405687eb01bd003e0078043804a001402784f900020be439f88f3171e23ec531804500be16fc179806318d2014415082a300ee01841ad8fb50189003e00280450b7e197c00080f5000a0be439f802500460334063803b00c213cc02f80450cee19d447a888915c223cc8248c6905422ebc28580a1086a153c2c8800e804723cc5678b3f000a0be4000805f014a017403c86bf0f021bac0484015962603d431a89d7129e26cc080867f0cfa214c6ed85bf0362236430884c108361b3c460825304ba041c3ee400f8e6e025400a812f04fe1b6c0c78a7501a2364a002c001014a008c0078025000a0be44fa8ca311ea2c4c44480d30eda19e4331867b133a02945f2810900421f7443e87f30b6a019a012c001002e01a2007c0230086003c0658024808701ec0118001019a031c07f80ef00ee03a406b81348047000403a80cd0046274c02180011a49008e17c800100e5003e46d80018052003c17c80170dd202943a088f5004600044ce40238092032c06680c7004601b4012c949135a04cc4c54009804a0022089c1750011044608c8008821f05e4004400380060022085cb7f001103ee07d80088207069400440ff8406002207ececb001101de03b800881f30a6c00440f389b60022078d153001103be9c8800881db4f6c00440b181620022075cad300110306060836c81d3431c00440e7a1920022072cf890011038e59a800880fb01f4004407b80f60022070c0c10315037e0608186818f0a9400440678182019a061c19f001102ce0cb8008813b06740044095862a0022036c009001e005c0668049054a05cc07040498052003c01ac00b01b100ce0368048801f00a400789d28033002403f82a50ba2007c3f1803503d6046c32880c8801f002401980190dd201fc17c873f11e62b3c06f80032a520274007404999960022019c009019a0a9400c802305f21cfc4798acf00fe0e4c3c086b106ba1a1c2e880348047002418a819d01f6030a00cc0190051006e341804880331ba4052806f0036002400c802300660be403f80cd054a2c641a691431d6a0d0c30a851125b2189a037c06f13a5008e4e980190dd201bc01180de80930da40ff402385f2033439f88f511e62c4c5678049001201ec94883fd012a431c05993db0046) (ReplayFast.packedGroup 4 0x230404381050f2e0f042ba400d800a0174000806b062202ec002805d00060004066801b01520034066801b008206c400085d105fa015467480f3016a05dc06d80f8801b020c3fd8088800b00144e980730e7e23fc3e788fd0ffa000c00080150a0a003400c8011127627944dc8539004a016a008c73f11e62b3c00f873f11e62874567801113620e4c719808f0f020f4406240118e7e23cc567801111ea2c4c88c88fb14c6171c7618691072e009a00cc00d000600cc066400d802a1cfc47f87cf11fa1ff447d8a6311ea232c589800300020064006893b13ca171c88c81572092009401386c319ae363c25c84190bbe18ea013c7e50892328a012c001019a031c0a38391015600941dc400d8a3a1ba439f88ff0f9e23f43fe88f3159e000c0068001003e033406383932206407c35080ab004b0d3402b810e803f00045fe8932801b1cfc4798acf11ea2c4c57080030bba1db43b482312232071424d800d214d006647a8b1315c2000406680c700321db41a681d1021d006634385d10fc6042c00f80190236032425080e8804700044974015802a0632010c0270186039a00dc09d0c36044c05e86a900fa03b200ac0030ba21a1c085873f11fe1f3c4798a1d159e23ec5318001019a031c00a89a91252250c88180a915ba0e4c0758ff1097e)) (q (ReplayFast.packedGroup 3 0x3fec0718929134229d40ab8039004a12c43f280b68013001c69280cd0006006c06e80cd0006001400080a90042005c063810f016201f4059800b001206a4025400b802e031c1a18345042e012c01780f6800f001400580cd018e000c2e8903f002e000439e88fb11e623845c78053139a441401b80390f7a008c4d684f9011a001c2c9808f0fb6303c0b68012800f001400b8001000d0016002800f00020014035800d00c201643a188ff0f9e23f43fe88f3143a2b3c47d8a6311ea2b8402e8003019a031c03c910317fa2e5c012878115ae1fa450180830d62174417e810b008e09fc02081ab286a068436087250546) (ReplayFast.packedGroup 1 0x3a00a400080cd000a001c0298009002e000c063874311ea23ec47e88ff15c22c4c53187fd0f9e03740878057021a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2441063 : (runProg 6 (evenMask 217) (s2441063,get4 s2441063 0) p2441063).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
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
  have Z296 := (m.upC 6 0 [14, 38] (by decide))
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
  have Z383 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z385 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z386 := (m.upC 8 0 [12, 0, 40] (by decide))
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
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z442 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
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
  have Z473 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z513 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z538 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z561 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z562 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z568 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z571 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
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
  have Z630 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z631 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z641 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z647 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z650 := (m.upC 13 0 [9, 5, 29] (by decide))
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
  have Z686 := (m.sepC 14 (by decide))
  have Z688 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z695 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z697 := (m.upC 14 0 [12, 10, 6] (by decide))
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
  have Z745 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z800 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z808 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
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
  have Z866 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z868 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z870 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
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
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z911 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z925 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z963 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z985 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z987 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z989 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z991 := (m.upC 19 1 [17, 27, 3] (by decide))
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
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1028 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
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
  have Z1056 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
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
  have Z1190 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1193 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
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
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1296 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1297 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1298 := (m.upC 25 1 [24, 27, 9] (by decide))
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
  have Z1327 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1336 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
  have Z1376 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1377 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1378 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1379 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1380 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1381 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1382 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1383 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1384 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1385 := (m.upC 27 0 [26, 11, 59] (by decide))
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
  have Z1415 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1416 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1417 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1422 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1424 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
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
  have Z1552 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1575 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1576 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1581 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1582 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1583 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1649 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1655 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1676 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1682 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1685 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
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
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1745 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1748 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1749 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1758 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1773 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1774 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1783 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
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
  have Z1879 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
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
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1921 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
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
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2072 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2078 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2081 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2204 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2215 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2289 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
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
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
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
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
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
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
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
  have Z2700 := (m.sepC 52 (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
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
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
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
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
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
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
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
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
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
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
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
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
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
  have Z3750 := (m.bitC 46 0 (by decide))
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
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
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
  have Z3923 := (m.pairC 1 0 47 0 (by decide))
  have Z3924 := (m.pairC 1 1 47 0 (by decide))
  have Z3963 := (m.pairC 2 0 47 0 (by decide))
  have Z3964 := (m.pairC 2 1 47 0 (by decide))
  have Z3999 := (m.pairC 7 0 47 0 (by decide))
  have Z4000 := (m.pairC 7 1 47 0 (by decide))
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
  intro h27 h32 h44 h48 h51 h52 h58 h59 h61 h64 h91 h105 h110 h112 h115 h122 h125
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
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
  have u105 := negOk (f:=f) (i:=105) (fun eq => h105 ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u96 := (R u32 Z1587 32)
  have u46 := (R u110 Z2329 110)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have u2 := (R (R Z3923 u48 48) u112 112)
  have u66 := (R (R Z3924 u48 48) u112 112)
  have u3 := (R (R Z3963 u48 48) u112 112)
  have u67 := (R (R Z3964 u48 48) u112 112)
  have u8 := (R (R Z3999 u48 48) u112 112)
  have u72 := (R (R Z4000 u48 48) u112 112)
  have good : Claims4 f s2441063 := ⟨⟨⟨⟨⟨⟨(R u1 Z16 1),Z3441,(R u1 Z16 1),(R u1 Z16 1)⟩,Z1031,Z1733,(R Z2592 u122 122)⟩,⟨⟨(R Z469 u66 66),Z3690,(R Z469 u66 66),(R Z469 u66 66)⟩,(R u32 Z1181 32),Z1889,Z2776⟩,⟨⟨(R u6 Z638 6),Z3866,(R u6 Z638 6),(R u6 Z638 6)⟩,(R u32 Z1386 32),(R u57 Z2083 57),Z2892⟩,⟨⟨Z858,Z4088,Z858,Z858⟩,(R Z1530 u96 96),(R u110 Z2365 110),(R (R (R Z3233 u59 59) u61 61) u64 64)⟩⟩,⟨⟨⟨(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),Z3510,(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8)⟩,(R u6 Z1063 6),Z1773,Z2689⟩,⟨⟨(R (R Z525 u67 67) u91 91),Z3733,(R (R Z525 u67 67) u91 91),(R (R Z525 u67 67) u91 91)⟩,(R u57 (R u27 Z1231 27) 57),(R u110 (R u70 Z1940 70) 110),Z2794⟩,⟨⟨(R u7 Z688 7),Z4015,(R u7 Z688 7),(R u7 Z688 7)⟩,(R (R Z1424 u91 91) u96 96),Z2185,Z2911⟩,⟨⟨(R Z892 u66 66),Z4118,(R Z892 u66 66),(R Z892 u66 66)⟩,(R u27 Z1552 27),(R Z2404 u48 48),(R Z3260 u125 125)⟩⟩,⟨⟨⟨(R u1 Z379 1),Z3572,(R u1 Z379 1),(R u1 Z379 1)⟩,(R u70 Z1099 70),Z1828,Z2727⟩,⟨⟨Z567,Z3787,Z567,Z567⟩,Z1297,(R u7 Z1977 7),(R u51 Z2817 51)⟩,⟨⟨(R u71 Z730 71),Z4036,(R u71 Z730 71),(R u71 Z730 71)⟩,Z1471,(R Z2219 u105 105),(R (R (R (R Z3075 u44 44) u58 58) u59 59) u64 64)⟩,⟨⟨Z951,Z4136,Z951,Z951⟩,Z1640,(R u57 Z2493 57),Z3325⟩⟩,⟨⟨⟨Z434,Z3620,Z434,Z434⟩,(R u71 Z1142 71),Z1847,Z2754⟩,⟨⟨Z607,Z3829,Z607,Z607⟩,(R (R u27 Z1344 27) u59 59),(R (R Z2033 u8 8) u48 48),(R Z2854 u115 115)⟩,⟨⟨Z814,(R (R Z4055 u48 48) u112 112),Z814,Z814⟩,(R u32 Z1492 32),(R Z2275 u112 112),(R Z3102 u122 122)⟩,⟨⟨Z994,Z4159,Z994,Z994⟩,Z1698,(R (R Z2562 u52 52) u58 58),Z3378⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3469,(R u65 Z33 65),(R u65 Z33 65)⟩,Z1037,(R Z1744 u66 66),(R u51 Z2610 51)⟩,⟨⟨(R u27 Z477 27),Z3706,(R u27 Z477 27),(R u27 Z477 27)⟩,Z1196,(R Z1900 u69 69),Z2781⟩,⟨⟨(R u6 Z650 6),Z3875,(R u6 Z650 6),(R u6 Z650 6)⟩,Z1390,(R (R (R Z2138 u44 44) u46 46) u58 58),Z2897⟩,⟨⟨(R Z868 u2 2),Z4104,(R Z868 u2 2),(R Z868 u2 2)⟩,(R u32 (R u27 Z1535 27) 32),(R (R u110 Z2377 110) u112 112),Z3242⟩⟩,⟨⟨⟨(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),Z3519,(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72)⟩,(R u6 Z1071 6),(R (R Z1795 u67 67) u115 115),Z2693⟩,⟨⟨Z538,Z3750,Z538,Z538⟩,(R u121 Z1252 121),(R u70 Z1947 70),Z2801⟩,⟨⟨(R u7 Z701 7),Z4021,(R u7 Z701 7),(R u7 Z701 7)⟩,(R Z1451 u61 61),(R (R Z2194 u44 44) u59 59),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61)⟩,⟨⟨Z898,Z4122,Z898,Z898⟩,(R (R Z1581 u91 91) u96 96),Z2421,Z3292⟩⟩,⟨⟨⟨(R u65 Z396 65),Z3578,(R u65 Z396 65),(R u65 Z396 65)⟩,Z1105,Z1833,Z2733⟩,⟨⟨Z574,Z3801,Z574,Z574⟩,Z1306,(R u71 Z1993 71),Z2821⟩,⟨⟨(R u32 Z751 32),(R (R Z4040 u48 48) u112 112),(R u32 Z751 32),(R u32 Z751 32)⟩,(R Z1479 u125 125),Z2252,Z3084⟩,⟨⟨(R Z975 u52 52),(R (R Z4140 u48 48) u112 112),(R Z975 u52 52),(R Z975 u52 52)⟩,(R u1 Z1655 1),(R u57 (R u51 Z2502 51) 57),Z3333⟩⟩,⟨⟨⟨(R Z443 u2 2),Z3644,(R Z443 u2 2),(R Z443 u2 2)⟩,(R u71 Z1150 71),Z1851,Z2758⟩,⟨⟨Z613,Z3837,Z613,Z613⟩,(R (R u27 Z1348 27) u59 59),Z2049,Z2859⟩,⟨⟨(R u65 Z828 65),Z4060,(R u65 Z828 65),(R u65 Z828 65)⟩,(R u32 Z1497 32),(R (R Z2299 u46 46) u61 61),(R (R (R (R Z3179 u46 46) u58 58) u61 61) u64 64)⟩,⟨⟨Z998,Z4163,Z998,Z998⟩,Z1705,Z2568,Z3385⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z163 u2 2) u3 3) u8 8),Z3483,(R (R (R Z163 u2 2) u3 3) u8 8),(R (R (R Z163 u2 2) u3 3) u8 8)⟩,Z1045,(R u51 Z1749 51),(R (R (R u51 Z2618 51) u52 52) u59 59)⟩,⟨⟨(R u27 Z490 27),Z3712,(R u27 Z490 27),(R u27 Z490 27)⟩,(R (R Z1214 u72 72) u96 96),(R u6 Z1909 6),Z2785⟩,⟨⟨(R u110 (R u70 Z668 70) 110),Z3879,(R u110 (R u70 Z668 70) 110),(R u110 (R u70 Z668 70) 110)⟩,(R u32 Z1394 32),(R (R (R Z2143 u44 44) u46 46) u58 58),Z2903⟩,⟨⟨Z875,Z4109,Z875,Z875⟩,(R u32 (R u27 Z1540 27) 32),Z2382,Z3246⟩⟩,⟨⟨⟨(R u71 Z312 71),Z3531,(R u71 Z312 71),(R u71 Z312 71)⟩,(R u6 Z1077 6),Z1799,(R Z2697 u115 115)⟩,⟨⟨(R Z553 u44 44),Z3775,(R Z553 u44 44),(R Z553 u44 44)⟩,Z1269,Z1958,Z2806⟩,⟨⟨(R u71 Z714 71),Z4025,(R u71 Z714 71),(R u71 Z714 71)⟩,Z1456,Z2203,(R (R (R u121 (R Z2945 u105 105) 121) u122 122) u125 125)⟩,⟨⟨(R u51 (R u27 Z907 27) 51),Z4127,(R u51 (R u27 Z907 27) 51),(R u51 (R u27 Z907 27) 51)⟩,(R Z1586 u91 91),Z2427,(R (R Z3314 u96 96) u112 112)⟩⟩,⟨⟨⟨(R u65 Z408 65),Z3593,(R u65 Z408 65),(R u65 Z408 65)⟩,(R u7 Z1118 7),Z1837,Z2742⟩,⟨⟨Z578,Z3810,Z578,Z578⟩,(R Z1317 u122 122),(R u71 Z2000 71),Z2834⟩,⟨⟨(R (R (R Z791 u72 72) u96 96) u112 112),Z4045,(R (R (R Z791 u72 72) u96 96) u112 112),(R (R (R Z791 u72 72) u96 96) u112 112)⟩,(R u32 Z1483 32),Z2259,Z3088⟩,⟨⟨Z985,(R (R Z4145 u48 48) u112 112),Z985,Z985⟩,(R u65 Z1676 65),(R u121 Z2519 121),Z3341⟩⟩,⟨⟨⟨Z453,Z3654,Z453,Z453⟩,(R u71 Z1156 71),Z1866,Z2762⟩,⟨⟨Z622,Z3854,Z622,Z622⟩,(R u27 Z1378 27),(R u57 Z2067 57),(R Z2882 u52 52)⟩,⟨⟨(R u65 Z835 65),Z4079,(R u65 Z835 65),(R u65 Z835 65)⟩,Z1513,(R u110 Z2306 110),(R (R (R Z3184 u46 46) u58 58) u64 64)⟩,⟨⟨Z1002,Z4167,Z1002,Z1002⟩,(R Z1716 u2 2),Z2577,Z3412⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z189 u66 66) u67 67) u72 72),Z3495,(R (R (R Z189 u66 66) u67 67) u72 72),(R (R (R Z189 u66 66) u67 67) u72 72)⟩,(R Z1054 u69 69),(R u51 Z1758 51),Z2685⟩,⟨⟨Z507,Z3719,Z507,Z507⟩,(R u57 Z1223 57),(R u6 Z1921 6),Z2790⟩,⟨⟨(R u70 Z676 70),Z3883,(R u70 Z676 70),(R u70 Z676 70)⟩,Z1417,(R u110 Z2161 110),Z2907⟩,⟨⟨Z882,Z4113,Z882,Z882⟩,(R u27 Z1545 27),Z2396,Z3256⟩⟩,⟨⟨⟨(R u1 Z370 1),Z3566,(R u1 Z370 1),(R u1 Z370 1)⟩,(R u70 Z1091 70),(R (R Z1823 u44 44) u52 52),Z2706⟩,⟨⟨Z561,Z3782,Z561,Z561⟩,(R Z1292 u58 58),(R u7 Z1971 7),(R u51 Z2812 51)⟩,⟨⟨(R u71 Z723 71),Z4030,(R u71 Z723 71),(R u71 Z723 71)⟩,Z1462,Z2215,(R (R Z3050 u91 91) u115 115)⟩,⟨⟨Z925,Z4131,Z925,Z925⟩,(R (R u32 Z1610 32) u64 64),(R Z2432 u112 112),Z3318⟩⟩,⟨⟨⟨Z424,Z3614,Z424,Z424⟩,(R u7 Z1127 7),Z1841,(R Z2750 u125 125)⟩,⟨⟨Z596,Z3824,Z596,Z596⟩,(R Z1321 u122 122),Z2005,Z2841⟩,⟨⟨(R u1 Z800 1),Z4051,(R u1 Z800 1),(R u1 Z800 1)⟩,Z1487,Z2269,Z3098⟩,⟨⟨Z990,Z4150,Z990,Z990⟩,(R Z1687 u105 105),(R u121 Z2532 121),Z3372⟩⟩,⟨⟨⟨Z460,Z3663,Z460,Z460⟩,(R u32 Z1172 32),Z1879,Z2767⟩,⟨⟨(R Z630 u69 69),Z3861,(R Z630 u69 69),(R Z630 u69 69)⟩,(R u32 (R u27 Z1382 27) 32),(R u57 Z2076 57),Z2886⟩,⟨⟨Z847,Z4083,Z847,Z847⟩,Z1525,(R u110 Z2360 110),(R (R Z3206 u122 122) u125 125)⟩,⟨Z1022,Z1725,Z2586,Z3433⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),Z3443,(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5)⟩,Z1032,Z1736,(R Z2593 u122 122)⟩,⟨⟨(R Z472 u66 66),Z3691,(R Z472 u66 66),(R Z472 u66 66)⟩,(R Z1186 u8 8),Z1890,Z2777⟩,⟨⟨(R u6 Z641 6),Z3868,(R u6 Z641 6),(R u6 Z641 6)⟩,(R u32 Z1387 32),Z2086,Z2893⟩,⟨⟨Z860,Z4089,Z860,Z860⟩,(R Z1531 u96 96),(R u110 Z2372 110),(R (R (R Z3234 u59 59) u61 61) u64 64)⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3512,(R u70 Z277 70),(R u70 Z277 70)⟩,(R u6 Z1065 6),Z1774,Z2690⟩,⟨⟨(R (R Z526 u67 67) u91 91),Z3735,(R (R Z526 u67 67) u91 91),(R (R Z526 u67 67) u91 91)⟩,(R u57 (R u27 Z1232 27) 57),(R u70 Z1941 70),Z2796⟩,⟨⟨(R u7 Z694 7),Z4016,(R u7 Z694 7),(R u7 Z694 7)⟩,(R (R Z1426 u91 91) u96 96),Z2188,(R u57 Z2926 57)⟩,⟨⟨(R Z894 u66 66),Z4119,(R Z894 u66 66),(R Z894 u66 66)⟩,(R u27 Z1553 27),(R Z2406 u48 48),(R Z3261 u125 125)⟩⟩,⟨⟨⟨(R u1 Z383 1),Z3574,(R u1 Z383 1),(R u1 Z383 1)⟩,(R u70 Z1100 70),Z1829,Z2729⟩,⟨⟨Z568,Z3789,Z568,Z568⟩,Z1298,(R u7 Z1978 7),(R u51 Z2818 51)⟩,⟨⟨(R u71 Z732 71),Z4037,(R u71 Z732 71),(R u71 Z732 71)⟩,(R Z1476 u125 125),(R Z2220 u105 105),(R (R (R (R Z3076 u44 44) u52 52) u58 58) u59 59)⟩,⟨⟨Z952,Z4137,Z952,Z952⟩,(R u1 Z1644 1),(R u57 Z2496 57),Z3327⟩⟩,⟨⟨⟨Z437,Z3633,Z437,Z437⟩,(R u71 Z1144 71),Z1848,Z2755⟩,⟨⟨Z609,Z3830,Z609,Z609⟩,(R (R u27 Z1345 27) u59 59),(R (R Z2035 u8 8) u48 48),(R Z2855 u115 115)⟩,⟨⟨(R u65 Z821 65),Z4056,(R u65 Z821 65),(R u65 Z821 65)⟩,(R u32 Z1493 32),Z2276,Z3103⟩,⟨⟨Z995,Z4160,Z995,Z995⟩,Z1699,(R (R Z2563 u52 52) u58 58),Z3380⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),Z3471,(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69)⟩,Z1039,(R Z1745 u66 66),(R u51 Z2613 51)⟩,⟨⟨(R u27 Z480 27),Z3707,(R u27 Z480 27),(R u27 Z480 27)⟩,Z1202,(R Z1901 u69 69),Z2782⟩,⟨⟨(R u70 Z661 70),Z3876,(R u70 Z661 70),(R u70 Z661 70)⟩,Z1391,(R (R (R Z2140 u44 44) u46 46) u58 58),Z2899⟩,⟨⟨(R Z870 u2 2),(R (R Z4105 u48 48) u112 112),(R Z870 u2 2),(R Z870 u2 2)⟩,(R u32 Z1537 32),(R (R u110 Z2378 110) u112 112),Z3243⟩⟩,⟨⟨⟨(R u7 Z296 7),Z3521,(R u7 Z296 7),(R u7 Z296 7)⟩,(R u6 Z1073 6),(R (R Z1796 u67 67) u115 115),(R Z2694 u115 115)⟩,⟨⟨(R Z550 u44 44),Z3756,(R Z550 u44 44),(R Z550 u44 44)⟩,(R u121 Z1260 121),(R u110 (R u70 Z1949 70) 110),Z2802⟩,⟨⟨(R u7 Z703 7),Z4022,(R u7 Z703 7),(R u7 Z703 7)⟩,(R Z1453 u61 61),(R (R Z2195 u44 44) u59 59),(R u121 Z2936 121)⟩,⟨⟨(R u27 Z900 27),Z4123,(R u27 Z900 27),(R u27 Z900 27)⟩,(R (R Z1582 u91 91) u96 96),Z2422,Z3295⟩⟩,⟨⟨⟨(R u65 Z399 65),Z3579,(R u65 Z399 65),(R u65 Z399 65)⟩,Z1110,Z1834,Z2736⟩,⟨⟨Z575,Z3803,Z575,Z575⟩,Z1307,(R u71 Z1994 71),(R u51 Z2823 51)⟩,⟨⟨(R (R Z761 u8 8) u48 48),Z4041,(R (R Z761 u8 8) u48 48),(R (R Z761 u8 8) u48 48)⟩,(R Z1480 u125 125),Z2253,Z3085⟩,⟨⟨(R Z976 u52 52),(R (R Z4142 u48 48) u112 112),(R Z976 u52 52),(R Z976 u52 52)⟩,(R u1 Z1659 1),(R u57 (R u51 Z2503 51) 57),Z3335⟩⟩,⟨⟨⟨Z448,Z3645,Z448,Z448⟩,(R u71 Z1152 71),Z1852,Z2759⟩,⟨⟨Z616,Z3839,Z616,Z616⟩,Z1375,(R (R Z2059 u72 72) u112 112),Z2863⟩,⟨⟨(R u65 Z830 65),Z4061,(R u65 Z830 65),(R u65 Z830 65)⟩,Z1500,(R (R Z2300 u46 46) u61 61),(R (R (R Z3180 u58 58) u61 61) u64 64)⟩,⟨⟨Z999,Z4164,Z999,Z999⟩,Z1707,Z2570,Z3386⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z164 u2 2) u3 3) u8 8),Z3486,(R (R (R Z164 u2 2) u3 3) u8 8),(R (R (R Z164 u2 2) u3 3) u8 8)⟩,Z1048,Z1751,(R (R (R u51 Z2619 51) u52 52) u59 59)⟩,⟨⟨(R u27 Z493 27),Z3713,(R u27 Z493 27),(R u27 Z493 27)⟩,(R (R Z1215 u72 72) u96 96),(R u6 Z1912 6),Z2786⟩,⟨⟨(R u70 Z670 70),Z3880,(R u70 Z670 70),(R u70 Z670 70)⟩,Z1395,(R u110 Z2154 110),Z2904⟩,⟨⟨Z876,Z4110,Z876,Z876⟩,(R u32 (R u27 Z1541 27) 32),Z2393,Z3247⟩⟩,⟨⟨⟨(R u71 Z313 71),Z3550,(R u71 Z313 71),(R u71 Z313 71)⟩,Z1079,Z1800,(R Z2698 u115 115)⟩,⟨⟨Z555,Z3776,Z555,Z555⟩,Z1275,(R u7 Z1965 7),(R u51 Z2807 51)⟩,⟨⟨(R u71 Z717 71),Z4027,(R u71 Z717 71),(R u71 Z717 71)⟩,Z1457,Z2204,(R u121 Z3026 121)⟩,⟨⟨(R u51 Z911 51),Z4128,(R u51 Z911 51),(R u51 Z911 51)⟩,(R u32 Z1589 32),(R Z2429 u112 112),(R (R Z3315 u96 96) u112 112)⟩⟩,⟨⟨⟨(R u65 Z411 65),Z3596,(R u65 Z411 65),(R u65 Z411 65)⟩,(R u7 Z1120 7),Z1838,Z2745⟩,⟨⟨Z579,Z3816,Z579,Z579⟩,(R Z1318 u122 122),(R u71 Z2002 71),Z2835⟩,⟨⟨Z792,Z4046,Z792,Z792⟩,(R u32 Z1484 32),Z2263,Z3095⟩,⟨⟨Z987,(R (R Z4146 u48 48) u112 112),Z987,Z987⟩,(R u65 Z1679 65),(R u121 Z2522 121),Z3351⟩⟩,⟨⟨⟨Z454,Z3656,Z454,Z454⟩,Z1158,Z1869,Z2764⟩,⟨⟨Z625,Z3858,Z625,Z625⟩,(R u27 Z1379 27),(R u57 Z2070 57),(R Z2883 u64 64)⟩,⟨⟨(R u65 Z837 65),Z4080,(R u65 Z837 65),(R u65 Z837 65)⟩,Z1514,(R u110 Z2311 110),(R u110 Z3198 110)⟩,⟨Z1003,Z1721,Z2579,Z3415⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z190 u66 66) u67 67) u72 72),Z3496,(R (R (R Z190 u66 66) u67 67) u72 72),(R (R (R Z190 u66 66) u67 67) u72 72)⟩,(R Z1056 u69 69),(R u51 Z1760 51),Z2686⟩,⟨⟨Z513,Z3721,Z513,Z513⟩,(R u57 Z1225 57),(R u6 Z1924 6),Z2791⟩,⟨⟨(R u110 (R u70 Z677 70) 110),Z3884,(R u110 (R u70 Z677 70) 110),(R u110 (R u70 Z677 70) 110)⟩,Z1421,(R (R Z2167 u105 105) u122 122),Z2908⟩,⟨⟨Z884,Z4114,Z884,Z884⟩,(R u27 Z1546 27),Z2398,Z3257⟩⟩,⟨⟨⟨(R u1 Z373 1),Z3568,(R u1 Z373 1),(R u1 Z373 1)⟩,(R u70 Z1093 70),(R (R Z1824 u44 44) u52 52),(R Z2721 u61 61)⟩,⟨⟨Z562,Z3783,Z562,Z562⟩,(R Z1293 u58 58),(R u7 Z1973 7),(R u51 Z2813 51)⟩,⟨⟨(R u71 Z726 71),Z4031,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1465,Z2216,Z3052⟩,⟨⟨(R (R (R Z948 u67 67) u91 91) u115 115),(R (R Z4132 u48 48) u112 112),(R (R (R Z948 u67 67) u91 91) u115 115),(R (R (R Z948 u67 67) u91 91) u115 115)⟩,(R (R u32 Z1611 32) u64 64),(R Z2433 u112 112),Z3319⟩⟩,⟨⟨⟨Z425,Z3615,Z425,Z425⟩,(R u7 Z1129 7),Z1843,(R Z2751 u125 125)⟩,⟨⟨Z599,Z3826,Z599,Z599⟩,(R u27 Z1327 27),Z2011,Z2846⟩,⟨⟨(R u1 Z802 1),Z4052,(R u1 Z802 1),(R u1 Z802 1)⟩,Z1488,(R Z2270 u112 112),(R Z3099 u122 122)⟩,⟨⟨Z991,Z4151,Z991,Z991⟩,Z1693,(R Z2537 u115 115),Z3373⟩⟩,⟨⟨⟨Z463,Z3665,Z463,Z463⟩,(R u32 Z1174 32),Z1881,Z2768⟩,⟨⟨(R Z631 u69 69),Z3862,(R Z631 u69 69),(R Z631 u69 69)⟩,(R u27 Z1383 27),(R u57 Z2078 57),Z2887⟩,⟨⟨Z849,Z4085,Z849,Z849⟩,Z1526,(R u110 Z2361 110),Z3211⟩,⟨(R Z1025 u5 5),Z1727,(R Z2588 u122 122),Z3434⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z31 65),Z3445,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1034,(R Z1741 u66 66),(R u51 Z2606 51)⟩,⟨⟨(R Z473 u66 66),Z3696,(R Z473 u66 66),(R Z473 u66 66)⟩,Z1190,Z1892,Z2778⟩,⟨⟨(R u6 Z644 6),Z3873,(R u6 Z644 6),(R u6 Z644 6)⟩,(R u32 Z1388 32),Z2117,Z2894⟩,⟨⟨Z863,Z4102,Z863,Z863⟩,(R Z1533 u96 96),(R u110 Z2374 110),(R (R Z3236 u59 59) u64 64)⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3515,(R u70 Z278 70),(R u70 Z278 70)⟩,(R u6 Z1067 6),Z1777,Z2691⟩,⟨⟨Z527,Z3737,Z527,Z527⟩,(R u121 Z1249 121),(R u70 Z1944 70),Z2797⟩,⟨⟨(R u7 Z695 7),Z4018,(R u7 Z695 7),(R u7 Z695 7)⟩,Z1428,(R (R Z2191 u44 44) u59 59),(R u57 Z2927 57)⟩,⟨⟨(R Z895 u66 66),Z4120,(R Z895 u66 66),(R Z895 u66 66)⟩,Z1575,Z2419,(R Z3263 u125 125)⟩⟩,⟨⟨⟨(R u1 Z385 1),Z3575,(R u1 Z385 1),(R u1 Z385 1)⟩,(R u70 Z1102 70),Z1830,Z2730⟩,⟨⟨Z569,Z3791,Z569,Z569⟩,Z1300,(R u71 Z1988 71),(R u51 Z2819 51)⟩,⟨⟨Z735,Z4038,Z735,Z735⟩,(R Z1477 u125 125),(R Z2222 u105 105),(R (R (R (R Z3078 u44 44) u52 52) u58 58) u64 64)⟩,⟨⟨Z963,Z4138,Z963,Z963⟩,(R u1 Z1647 1),(R u57 Z2497 57),Z3328⟩⟩,⟨⟨⟨Z440,Z3639,Z440,Z440⟩,(R u71 Z1146 71),Z1849,Z2756⟩,⟨⟨Z610,Z3833,Z610,Z610⟩,(R (R u27 Z1346 27) u59 59),Z2040,(R Z2857 u115 115)⟩,⟨⟨(R u65 Z824 65),Z4058,(R u65 Z824 65),(R u65 Z824 65)⟩,(R u32 Z1494 32),Z2289,(R Z3104 u122 122)⟩,⟨⟨Z996,Z4161,Z996,Z996⟩,Z1701,(R (R Z2565 u52 52) u58 58),Z3382⟩⟩⟩,⟨⟨⟨⟨Z141,Z3472,Z141,Z141⟩,Z1041,Z1746,(R (R (R u51 Z2615 51) u52 52) u59 59)⟩,⟨⟨Z481,Z3708,Z481,Z481⟩,(R (R Z1210 u72 72) u96 96),(R Z1902 u69 69),Z2783⟩,⟨⟨(R u70 Z664 70),Z3877,(R u70 Z664 70),(R u70 Z664 70)⟩,(R u32 Z1392 32),(R (R Z2141 u44 44) u58 58),Z2901⟩,⟨⟨Z872,Z4106,Z872,Z872⟩,(R u32 Z1538 32),(R (R u110 Z2379 110) u112 112),Z3244⟩⟩,⟨⟨⟨(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),Z3522,(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8)⟩,(R u6 Z1074 6),(R (R Z1797 u67 67) u115 115),(R Z2695 u115 115)⟩,⟨⟨(R Z551 u44 44),Z3757,(R Z551 u44 44),(R Z551 u44 44)⟩,(R u121 Z1261 121),(R u70 Z1950 70),Z2803⟩,⟨⟨(R u7 Z704 7),Z4023,(R u7 Z704 7),(R u7 Z704 7)⟩,(R Z1454 u61 61),(R Z2196 u59 59),(R u121 Z2938 121)⟩,⟨⟨(R u51 Z902 51),(R (R Z4124 u48 48) u112 112),(R u51 Z902 51),(R u51 Z902 51)⟩,(R (R Z1583 u91 91) u96 96),Z2424,Z3301⟩⟩,⟨⟨⟨(R u65 Z402 65),Z3589,(R u65 Z402 65),(R u65 Z402 65)⟩,(R u7 Z1113 7),Z1835,Z2738⟩,⟨⟨Z576,Z3805,Z576,Z576⟩,Z1309,(R u71 Z1997 71),(R u51 Z2824 51)⟩,⟨⟨(R (R (R Z789 u72 72) u96 96) u112 112),Z4043,(R (R (R Z789 u72 72) u96 96) u112 112),(R (R (R Z789 u72 72) u96 96) u112 112)⟩,Z1481,Z2257,Z3086⟩,⟨⟨(R Z977 u52 52),(R (R Z4143 u48 48) u112 112),(R Z977 u52 52),(R Z977 u52 52)⟩,(R u65 Z1670 65),(R u57 Z2505 57),Z3337⟩⟩,⟨⟨⟨Z450,Z3652,Z450,Z450⟩,(R u71 Z1153 71),Z1854,Z2760⟩,⟨⟨Z618,Z3840,Z618,Z618⟩,(R u32 (R u27 Z1376 27) 32),(R (R Z2061 u72 72) u112 112),(R (R Z2880 u52 52) u64 64)⟩,⟨⟨(R u65 Z832 65),Z4062,(R u65 Z832 65),(R u65 Z832 65)⟩,Z1506,(R (R Z2301 u46 46) u61 61),(R (R (R (R Z3181 u46 46) u58 58) u61 61) u64 64)⟩,⟨⟨Z1000,Z4165,Z1000,Z1000⟩,Z1710,Z2571,Z3388⟩⟩⟩,⟨⟨⟨⟨Z187,Z3488,Z187,Z187⟩,(R Z1051 u69 69),(R u51 Z1752 51),(R (R u51 Z2620 51) u59 59)⟩,⟨⟨Z501,Z3716,Z501,Z501⟩,Z1216,(R u6 Z1915 6),Z2787⟩,⟨⟨(R u70 Z673 70),Z3881,(R u70 Z673 70),(R u70 Z673 70)⟩,Z1415,(R u110 Z2156 110),Z2905⟩,⟨⟨Z878,Z4111,Z878,Z878⟩,(R u32 Z1543 32),Z2394,Z3254⟩⟩,⟨⟨⟨(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),Z3563,(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72)⟩,(R u70 Z1086 70),Z1803,Z2700⟩,⟨⟨Z556,Z3778,Z556,Z556⟩,Z1277,(R u7 Z1967 7),Z2808⟩,⟨⟨(R u71 Z720 71),Z4028,(R u71 Z720 71),(R u71 Z720 71)⟩,Z1459,Z2205,(R u121 Z3028 121)⟩,⟨⟨(R u51 (R u27 Z913 27) 51),Z4129,(R u51 (R u27 Z913 27) 51),(R u51 (R u27 Z913 27) 51)⟩,(R u32 Z1595 32),(R Z2430 u112 112),(R (R Z3316 u96 96) u112 112)⟩⟩,⟨⟨⟨(R Z417 u105 105),Z3602,(R Z417 u105 105),(R Z417 u105 105)⟩,(R u7 Z1122 7),Z1839,(R Z2747 u125 125)⟩,⟨⟨Z580,Z3817,Z580,Z580⟩,(R Z1319 u122 122),(R u71 Z2003 71),Z2836⟩,⟨⟨(R u1 Z795 1),Z4047,(R u1 Z795 1),(R u1 Z795 1)⟩,(R u32 Z1485 32),Z2264,Z3096⟩,⟨⟨Z988,Z4148,Z988,Z988⟩,(R u65 Z1682 65),(R u121 Z2523 121),Z3352⟩⟩,⟨⟨⟨Z457,Z3658,Z457,Z457⟩,Z1163,(R Z1874 u5 5),Z2765⟩,⟨⟨(R Z627 u69 69),Z3859,(R Z627 u69 69),(R Z627 u69 69)⟩,(R u32 (R u27 Z1380 27) 32),(R u57 Z2072 57),(R (R Z2884 u52 52) u64 64)⟩,⟨⟨Z840,Z4081,Z840,Z840⟩,Z1516,Z2317,(R u110 Z3200 110)⟩,⟨Z1004,Z1722,Z2580,Z3417⟩⟩⟩,⟨⟨⟨⟨(R u6 Z261 6),Z3508,(R u6 Z261 6),(R u6 Z261 6)⟩,Z1057,(R u51 Z1763 51),Z2687⟩,⟨⟨(R (R Z521 u67 67) u91 91),Z3722,(R (R Z521 u67 67) u91 91),(R (R Z521 u67 67) u91 91)⟩,(R u57 Z1226 57),(R u70 Z1935 70),Z2792⟩,⟨⟨(R u110 (R u70 Z679 70) 110),Z3885,(R u110 (R u70 Z679 70) 110),(R u110 (R u70 Z679 70) 110)⟩,(R (R Z1422 u91 91) u96 96),Z2170,Z2909⟩,⟨⟨Z886,(R (R Z4115 u48 48) u112 112),Z886,Z886⟩,(R u27 Z1547 27),Z2399,(R Z3258 u125 125)⟩⟩,⟨⟨⟨(R u1 Z376 1),Z3569,(R u1 Z376 1),(R u1 Z376 1)⟩,(R u70 Z1095 70),(R (R Z1825 u44 44) u52 52),(R Z2722 u61 61)⟩,⟨⟨Z563,Z3784,Z563,Z563⟩,(R Z1295 u58 58),(R u7 Z1974 7),Z2814⟩,⟨⟨(R u71 Z727 71),Z4032,(R u71 Z727 71),(R u71 Z727 71)⟩,Z1466,(R Z2217 u105 105),(R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64)⟩,⟨⟨(R (R (R Z949 u67 67) u91 91) u115 115),Z4133,(R (R (R Z949 u67 67) u91 91) u115 115),(R (R (R Z949 u67 67) u91 91) u115 115)⟩,(R (R u32 Z1612 32) u64 64),Z2488,Z3320⟩⟩,⟨⟨⟨Z431,Z3616,Z431,Z431⟩,(R u7 Z1130 7),Z1845,(R Z2752 u125 125)⟩,⟨⟨(R Z601 u5 5),Z3827,(R Z601 u5 5),(R Z601 u5 5)⟩,(R u27 Z1336 27),Z2017,Z2847⟩,⟨⟨(R u1 Z804 1),Z4053,(R u1 Z804 1),(R u1 Z804 1)⟩,Z1490,(R Z2271 u112 112),(R Z3100 u122 122)⟩,⟨⟨Z992,Z4152,Z992,Z992⟩,Z1695,Z2541,Z3375⟩⟩,⟨⟨⟨Z466,Z3670,Z466,Z466⟩,Z1176,Z1884,Z2770⟩,⟨⟨Z633,Z3863,Z633,Z633⟩,(R u27 Z1384 27),(R u57 Z2080 57),Z2889⟩,⟨⟨Z854,Z4086,Z854,Z854⟩,(R Z1528 u96 96),(R u110 Z2362 110),Z3231⟩,⟨(R Z1027 u5 5),Z1730,(R Z2589 u122 122),Z3437⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z32 65),Z3446,(R u65 Z32 65),(R u65 Z32 65)⟩,Z1035,(R Z1742 u66 66),(R u51 Z2607 51)⟩,⟨⟨Z474,Z3701,Z474,Z474⟩,Z1193,Z1895,Z2780⟩,⟨⟨(R u6 Z647 6),Z3874,(R u6 Z647 6),(R u6 Z647 6)⟩,Z1389,Z2126,Z2896⟩,⟨⟨(R Z866 u2 2),Z4103,(R Z866 u2 2),(R Z866 u2 2)⟩,Z1534,(R (R u110 Z2376 110) u112 112),(R (R Z3237 u59 59) u61 61)⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3517,(R u70 Z279 70),(R u70 Z279 70)⟩,(R u6 Z1069 6),Z1783,Z2692⟩,⟨⟨Z528,Z3739,Z528,Z528⟩,(R u121 Z1251 121),(R u110 (R u70 Z1946 70) 110),Z2800⟩,⟨⟨(R u7 Z697 7),Z4020,(R u7 Z697 7),(R u7 Z697 7)⟩,(R Z1450 u61 61),(R (R Z2193 u44 44) u59 59),(R u57 Z2928 57)⟩,⟨⟨(R Z896 u66 66),Z4121,(R Z896 u66 66),(R Z896 u66 66)⟩,Z1576,Z2420,Z3291⟩⟩,⟨⟨⟨(R u1 Z386 1),Z3577,(R u1 Z386 1),(R u1 Z386 1)⟩,(R u70 Z1103 70),Z1832,Z2732⟩,⟨⟨Z571,Z3792,Z571,Z571⟩,Z1303,(R u71 Z1991 71),Z2820⟩,⟨⟨(R u32 Z745 32),Z4039,(R u32 Z745 32),(R u32 Z745 32)⟩,(R Z1478 u125 125),Z2251,Z3083⟩,⟨⟨(R Z973 u52 52),Z4139,(R Z973 u52 52),(R Z973 u52 52)⟩,(R u1 Z1649 1),(R u57 (R u51 Z2499 51) 57),Z3331⟩⟩,⟨⟨⟨(R Z442 u2 2),Z3641,(R Z442 u2 2),(R Z442 u2 2)⟩,(R u71 Z1148 71),Z1850,Z2757⟩,⟨⟨Z612,Z3835,Z612,Z612⟩,(R (R u27 Z1347 27) u59 59),Z2043,(R Z2858 u115 115)⟩,⟨⟨(R u65 Z826 65),Z4059,(R u65 Z826 65),(R u65 Z826 65)⟩,(R u32 Z1496 32),(R (R Z2297 u46 46) u61 61),Z3158⟩,⟨⟨Z997,Z4162,Z997,Z997⟩,Z1704,(R (R Z2567 u52 52) u58 58),Z3384⟩⟩⟩,⟨⟨⟨⟨Z161,Z3477,Z161,Z161⟩,Z1043,Z1748,(R (R (R u51 Z2616 51) u52 52) u59 59)⟩,⟨⟨(R u27 Z484 27),Z3710,(R u27 Z484 27),(R u27 Z484 27)⟩,(R (R Z1213 u72 72) u96 96),Z1905,Z2784⟩,⟨⟨(R u70 Z667 70),Z3878,(R u70 Z667 70),(R u70 Z667 70)⟩,(R u32 Z1393 32),(R (R Z2142 u46 46) u58 58),Z2902⟩,⟨⟨Z873,Z4108,Z873,Z873⟩,(R u32 (R u27 Z1539 27) 32),(R (R u110 Z2381 110) u112 112),Z3245⟩⟩,⟨⟨⟨(R u71 Z311 71),Z3524,(R u71 Z311 71),(R u71 Z311 71)⟩,(R u6 Z1076 6),(R (R Z1798 u67 67) u115 115),(R Z2696 u115 115)⟩,⟨⟨(R Z552 u44 44),Z3763,(R Z552 u44 44),(R Z552 u44 44)⟩,(R Z1263 u91 91),(R u110 (R u70 Z1951 70) 110),Z2805⟩,⟨⟨(R u7 Z706 7),(R (R Z4024 u48 48) u112 112),(R u7 Z706 7),(R u7 Z706 7)⟩,Z1455,Z2201,(R u121 Z2943 121)⟩,⟨⟨(R u51 Z905 51),Z4125,(R u51 Z905 51),(R u51 Z905 51)⟩,(R (R Z1585 u91 91) u96 96),Z2425,(R (R Z3313 u96 96) u112 112)⟩⟩,⟨⟨⟨(R u65 Z405 65),Z3591,(R u65 Z405 65),(R u65 Z405 65)⟩,(R u7 Z1116 7),Z1836,Z2739⟩,⟨⟨Z577,Z3806,Z577,Z577⟩,Z1312,(R u71 Z1999 71),Z2830⟩,⟨⟨(R (R (R Z790 u72 72) u96 96) u112 112),Z4044,(R (R (R Z790 u72 72) u96 96) u112 112),(R (R (R Z790 u72 72) u96 96) u112 112)⟩,(R u32 Z1482 32),Z2258,Z3087⟩,⟨⟨Z981,(R (R Z4144 u48 48) u112 112),Z981,Z981⟩,(R u65 Z1673 65),(R u57 Z2506 57),Z3339⟩⟩,⟨⟨⟨Z451,Z3653,Z451,Z451⟩,(R u71 Z1155 71),Z1860,Z2761⟩,⟨⟨Z619,Z3841,Z619,Z619⟩,(R u27 Z1377 27),(R (R Z2063 u72 72) u112 112),(R (R Z2881 u52 52) u64 64)⟩,⟨⟨(R u65 Z834 65),Z4078,(R u65 Z834 65),(R u65 Z834 65)⟩,Z1512,(R u110 Z2304 110),(R (R (R Z3182 u46 46) u61 61) u64 64)⟩,⟨⟨Z1001,Z4166,Z1001,Z1001⟩,(R Z1715 u2 2),Z2573,Z3390⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z188 u66 66) u67 67) u72 72),Z3491,(R (R (R Z188 u66 66) u67 67) u72 72),(R (R (R Z188 u66 66) u67 67) u72 72)⟩,(R Z1053 u69 69),(R u51 Z1754 51),Z2684⟩,⟨⟨Z504,Z3718,Z504,Z504⟩,(R u57 (R u27 Z1220 27) 57),(R u6 Z1918 6),Z2788⟩,⟨⟨(R u110 (R u70 Z674 70) 110),Z3882,(R u110 (R u70 Z674 70) 110),(R u110 (R u70 Z674 70) 110)⟩,Z1416,Z2158,Z2906⟩,⟨⟨Z880,Z4112,Z880,Z880⟩,(R u32 Z1544 32),Z2395,Z3255⟩⟩,⟨⟨⟨Z368,Z3564,Z368,Z368⟩,(R u70 Z1089 70),(R (R Z1820 u44 44) u52 52),Z2704⟩,⟨⟨Z557,Z3780,Z557,Z557⟩,(R Z1291 u58 58),(R u7 Z1968 7),(R u51 Z2811 51)⟩,⟨⟨(R u71 Z721 71),Z4029,(R u71 Z721 71),(R u71 Z721 71)⟩,Z1460,Z2214,(R u121 Z3037 121)⟩,⟨⟨(R u51 (R u27 Z916 27) 51),Z4130,(R u51 (R u27 Z916 27) 51),(R u51 (R u27 Z916 27) 51)⟩,(R (R u32 Z1609 32) u64 64),(R Z2431 u112 112),Z3317⟩⟩,⟨⟨⟨Z421,Z3613,Z421,Z421⟩,(R u7 Z1126 7),Z1840,(R Z2748 u125 125)⟩,⟨⟨Z590,Z3823,Z590,Z590⟩,(R Z1320 u122 122),(R u71 Z2004 71),Z2840⟩,⟨⟨(R u1 Z798 1),Z4049,(R u1 Z798 1),(R u1 Z798 1)⟩,Z1486,Z2265,Z3097⟩,⟨⟨Z989,Z4149,Z989,Z989⟩,(R u65 Z1685 65),(R u121 Z2531 121),Z3353⟩⟩,⟨⟨⟨Z459,Z3661,Z459,Z459⟩,(R u32 Z1168 32),(R Z1875 u5 5),Z2766⟩,⟨⟨(R Z628 u69 69),Z3860,(R Z628 u69 69),(R Z628 u69 69)⟩,(R u32 (R u27 Z1381 27) 32),(R u57 Z2074 57),(R (R Z2885 u52 52) u64 64)⟩,⟨⟨Z845,(R (R Z4082 u48 48) u112 112),Z845,Z845⟩,Z1517,(R (R Z2328 u105 105) u125 125),(R u110 Z3204 110)⟩,⟨Z1013,Z1724,Z2583,Z3432⟩⟩⟩,⟨⟨⟨⟨(R u6 Z262 6),Z3509,(R u6 Z262 6),(R u6 Z262 6)⟩,(R u6 Z1060 6),(R Z1768 u3 3),Z2688⟩,⟨⟨(R (R Z524 u67 67) u91 91),Z3724,(R (R Z524 u67 67) u91 91),(R (R Z524 u67 67) u91 91)⟩,(R u57 (R u27 Z1229 27) 57),(R u70 Z1938 70),Z2793⟩,⟨⟨Z686,Z3886,Z686,Z686⟩,(R (R Z1423 u91 91) u96 96),Z2181,Z2910⟩,⟨⟨Z889,Z4116,Z889,Z889⟩,Z1549,Z2401,(R Z3259 u125 125)⟩⟩,⟨⟨⟨(R u1 Z377 1),Z3570,(R u1 Z377 1),(R u1 Z377 1)⟩,(R u70 Z1097 70),Z1826,(R Z2726 u61 61)⟩,⟨⟨Z566,Z3786,Z566,Z566⟩,Z1296,(R u7 Z1976 7),Z2815⟩,⟨⟨(R u71 Z729 71),Z4034,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1468,(R Z2218 u105 105),(R (R (R (R Z3074 u52 52) u58 58) u59 59) u64 64)⟩,⟨⟨(R (R (R Z950 u67 67) u91 91) u115 115),Z4135,(R (R (R Z950 u67 67) u91 91) u115 115),(R (R (R Z950 u67 67) u91 91) u115 115)⟩,(R (R u32 Z1613 32) u64 64),(R u57 (R u51 Z2490 51) 57),Z3321⟩⟩,⟨⟨⟨Z433,Z3619,Z433,Z433⟩,(R u71 Z1139 71),Z1846,Z2753⟩,⟨⟨(R Z602 u5 5),Z3828,(R Z602 u5 5),(R Z602 u5 5)⟩,(R u27 Z1339 27),Z2023,(R Z2853 u115 115)⟩,⟨⟨(R u1 Z808 1),Z4054,(R u1 Z808 1),(R u1 Z808 1)⟩,Z1491,(R Z2272 u112 112),(R Z3101 u122 122)⟩,⟨⟨Z993,Z4158,Z993,Z993⟩,Z1696,Z2547,Z3376⟩⟩,⟨⟨⟨(R Z468 u66 66),Z3689,(R Z468 u66 66),(R Z468 u66 66)⟩,(R u32 Z1178 32),Z1886,Z2771⟩,⟨⟨(R u6 Z635 6),Z3864,(R u6 Z635 6),(R u6 Z635 6)⟩,(R u27 Z1385 27),(R u57 Z2081 57),Z2890⟩,⟨⟨Z856,Z4087,Z856,Z856⟩,(R Z1529 u96 96),(R u110 Z2363 110),(R (R (R Z3232 u59 59) u61 61) u64 64)⟩,⟨(R Z1028 u5 5),Z1731,(R Z2591 u122 122),Z3439⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2441063 ok2441063)
