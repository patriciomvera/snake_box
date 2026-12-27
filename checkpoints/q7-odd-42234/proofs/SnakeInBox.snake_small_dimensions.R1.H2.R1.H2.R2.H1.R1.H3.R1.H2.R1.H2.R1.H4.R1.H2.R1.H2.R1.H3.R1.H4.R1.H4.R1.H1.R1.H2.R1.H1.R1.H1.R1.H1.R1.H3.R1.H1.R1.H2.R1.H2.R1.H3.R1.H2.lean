import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1_H3_R1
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
private def s2458782 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 136905775456473) (lf 155653) (lf 155653)) (node (lf 29140078370853) (lf 15435874309) (lf 29140078370853) (lf 29140078370853)) (lf 1144019321196232862) (lf 69825364418639)) (node (node (lf 385055) (lf 3244303) (lf 385055) (lf 385055)) (node (lf 8560081976655523119240) (lf 92369177608216) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 127007083520195) (lf 13134550210374361710628)) (node (node (lf 5838659603) (lf 3457347) (lf 5838659603) (lf 5838659603)) (node (lf 16040452263) (lf 126458467762266) (lf 16040452263) (lf 16040452263)) (lf 893005) (lf 16712016101)) (node (node (lf 499741) (lf 3309933) (lf 499741) (lf 499741)) (lf 11584834534455804051498) (lf 47834326425623) (lf 16040943823))) (node (node (node (lf 873787397950718084) (lf 69826438225983) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 6641602578041397330052) (lf 12080021511) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 5570617411) (lf 140202699612367)) (node (node (lf 401425) (lf 3522847) (lf 401425) (lf 401425)) (node (lf 129204361715875) (lf 117659019165736) (lf 129204361715875) (lf 129204361715875)) (lf 99135754491495030974873608) (lf 61029942616103)) (node (node (lf 1261025489527685140) (lf 3293515) (lf 1261025489527685140) (lf 1261025489527685140)) (lf 483379) (lf 7449731143) (lf 13355938164705535475786)) (node (node (lf 4228112407) (lf 3375481) (lf 4228112407) (lf 4228112407)) (lf 855787295844221082) (lf 136903762043093) (lf 17248936173))) (node (node (node (lf 1237127) (lf 1153061708313116862) (lf 1237127) (lf 1237127)) (node (lf 127005338443943) (lf 15704342535) (lf 127005338443943) (lf 127005338443943)) (lf 55531042086981) (lf 1153043564894748832)) (node (node (lf 12013756563) (lf 3195179) (lf 12013756563) (lf 12013756563)) (node (lf 7315234853) (lf 139650057355316) (lf 7315234853) (lf 7315234853)) (lf 7969930299079227113608) (lf 131407143526599)) (node (node (lf 7969822190145161576596) (lf 3490135) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 1387137825643986964) (lf 14027448521) (lf 1071986469458493610)) (node (node (lf 2214846489) (lf 3383707) (lf 2214846489) (lf 2214846489)) (lf 499765) (lf 16711884953) (lf 17248886961))) (node (node (node (lf 368669) (lf 3449251) (lf 368669) (lf 368669)) (node (lf 10920940888539839889416) (lf 14227767313) (lf 10920940888539839889416) (lf 10920940888539839889416)) (lf 8412670170696942895236) (lf 15772475619)) (node (node (lf 117108525670547) (lf 3473719) (lf 117108525670547) (lf 117108525670547)) (node (lf 4228259887) (lf 136352864600136) (lf 4228259887) (lf 4228259887)) (lf 129206375243971) (lf 57731273269289)) (node (node (lf 120409073885339) (lf 3424613) (lf 120409073885339) (lf 120409073885339)) (lf 4228177943) (lf 102157552558725185994768402) (lf 130307900350637)) (node (node (lf 3422904355) (lf 11274616837) (lf 3422904355) (lf 3422904355)) (lf 516127) (lf 122060489179290) (lf 16510632114)))) (node (node (node (node (lf 548883) (lf 141303956185273) (lf 548883) (lf 548883)) (node (lf 88253503491431971867082756) (lf 16643981317) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 4094042145) (lf 14967070935)) (node (node (lf 1433745) (lf 3178773) (lf 1433745) (lf 1433745)) (node (lf 1400875) (lf 116558433779736) (lf 1400875) (lf 1400875)) (lf 127007486173379) (lf 130307497681093)) (node (node (lf 118207768879251) (lf 3227973) (lf 118207768879251) (lf 118207768879251)) (node (lf 3288719401) (lf 126459138850916) (lf 3288719401) (lf 3288719401)) (lf 14027432133) (lf 136904835899561)) (node (node (lf 10805813397) (lf 3244399) (lf 10805813397) (lf 10805813397)) (lf 11584834533905444192282) (lf 1540278906820018198) (lf 16040911023))) (node (node (node (lf 303109) (lf 1720444884026638398) (lf 303109) (lf 303109)) (node (lf 8412526040113757855876) (lf 13422362631) (lf 8412526040113757855876) (lf 8412526040113757855876)) (lf 15235326147) (lf 9371950412022486253726)) (node (node (lf 1450129) (lf 3277089) (lf 1450129) (lf 1450129)) (node (lf 1053937981860438178) (lf 128654135607336) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 114912455614661) (lf 61029808136231)) (node (node (lf 88520954929301) (lf 3342673) (lf 88520954929301) (lf 88520954929301)) (lf 3959840787) (lf 14966989007) (lf 13355938164155175485482)) (node (node (lf 10805829787) (lf 3473785) (lf 10805829787) (lf 10805829787)) (lf 1548349) (lf 14564384921) (lf 16040927441))) (node (node (node (lf 40134926082057) (lf 2105599) (lf 40134926082057) (lf 40134926082057)) (node (lf 1035923583082487942) (lf 17046683655) (lf 1035923583082487942) (lf 1035923583082487942)) (lf 112713432342723) (lf 7181475939)) (node (node (lf 46730922074131) (lf 3211569) (lf 46730922074131) (lf 46730922074131)) (node (lf 12684992683) (lf 119859250413626) (lf 12684992683) (lf 12684992683)) (lf 8560262142083443753096) (lf 9076870068535266394310)) (node (node (lf 1269787) (lf 3195229) (lf 1269787) (lf 1269787)) (lf 103916265447589) (lf 14027432137) (lf 7315742821)) (node (node (lf 10805829789) (lf 3506559) (lf 10805829789) (lf 10805829789)) (lf 4094074909) (lf 6376087635) (lf 1153052362330144944))) (node (node (node (lf 1417361) (lf 3383707) (lf 1417361) (lf 1417361)) (node (lf 101716168335525) (lf 14630469649) (lf 101716168335525) (lf 101716168335525)) (lf 47833655337027) (lf 15772442787)) (node (node (lf 117110136316053) (lf 3391803) (lf 117110136316053) (lf 117110136316053)) (node (lf 7449468971) (lf 125358553464916) (lf 7449468971) (lf 7449468971)) (lf 129207314800843) (lf 66527500509225)) (node (node (lf 120409073868947) (lf 3359079) (lf 120409073868947) (lf 120409073868947)) (lf 170428463366166) (lf 46734814781461) (lf 1957999)) (node (node (lf 12013838499) (lf 12482723845) (lf 12013838499) (lf 12013838499)) (lf 4228341807) (lf 745557) (lf 17114783975)))) (node (node (node (node (lf 1335429) (lf 1153058410315186360) (lf 1335429) (lf 1335429)) (node (lf 125905424130211) (lf 139271) (lf 125905424130211) (lf 125905424130211)) (lf 1441185969645944864) (lf 14967038159)) (node (node (lf 1695879) (lf 3375385) (lf 1695879) (lf 1695879)) (node (lf 10994520702001000833058) (lf 126454038577176) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 8486430125394151096454) (lf 128108474179749)) (node (node (lf 963857191877664902) (lf 3227975) (lf 963857191877664902) (lf 963857191877664902)) (node (lf 11879702697) (lf 128658296356966) (lf 11879702697) (lf 11879702697)) (lf 1695823) (lf 15638012073)) (node (node (lf 1302559) (lf 3482023) (lf 1302559) (lf 1302559)) (lf 103916399648923) (lf 122609976533143) (lf 131407411994831))) (node (node (node (lf 1351813) (lf 141304358887647) (lf 1351813) (lf 1351813)) (node (lf 3154452519) (lf 14362001415) (lf 3154452519) (lf 3154452519)) (lf 1017924579749298371) (lf 17248805073)) (node (node (lf 3422724115) (lf 3162407) (lf 3422724115) (lf 3422724115)) (node (lf 3288703019) (lf 109963242962996) (lf 3288703019) (lf 3288703019)) (lf 128107668906183) (lf 13208337187768711561254)) (node (node (lf 88520954912905) (lf 3424597) (lf 88520954912905) (lf 88520954912905)) (lf 12550824099) (lf 16040714443) (lf 130307900334251)) (node (node (lf 10671579287) (lf 3219847) (lf 10671579287) (lf 10671579287)) (lf 499771) (lf 14564368585) (lf 16040730801))) (node (node (node (lf 110512261243017) (lf 3195139) (lf 110512261243017) (lf 110512261243017)) (node (lf 22542605918217) (lf 11274616849) (lf 22542605918217) (lf 22542605918217)) (lf 125907840311491) (lf 6913024067)) (node (node (lf 46732801155093) (lf 3391797) (lf 46732801155093) (lf 46732801155093)) (node (lf 15906250925) (lf 136351925076026) (lf 15906250925) (lf 15906250925)) (lf 58829979639883) (lf 9076870068535266164902)) (node (node (lf 50031738707987) (lf 3211615) (lf 50031738707987) (lf 50031738707987)) (lf 846777897163571364) (lf 6107603027) (lf 7315742765)) (node (node (lf 1335331) (lf 1089543) (lf 1335331) (lf 1335331)) (lf 103916332548252) (lf 6107586587) (lf 1153051262549885104))) (node (node (node (lf 1679493) (lf 3178765) (lf 1679493) (lf 1679493)) (node (lf 101716168335497) (lf 15435874321) (lf 101716168335497) (lf 101716168335497)) (lf 56630687899719) (lf 57731139264549)) (node (node (lf 7822230218758660702340) (lf 3375425) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 11879702699) (lf 139652204838996) (lf 11879702699) (lf 11879702699)) (lf 1053962173398212802) (lf 128108608659657)) (node (node (lf 2214830107) (lf 3506535) (lf 2214830107) (lf 2214830107)) (lf 136901614280857) (lf 14497259716) (lf 69826438324303)) (node (node (lf 15235080355) (lf 14227767301) (lf 15235080355) (lf 15235080355)) (lf 69823216705567) (lf 696349) (lf 2039929)))) (node (node (node (node (lf 1597575) (lf 1153058409375531192) (lf 1597575) (lf 1597575)) (node (lf 99517413531813) (lf 10200743943) (lf 99517413531813) (lf 99517413531813)) (lf 4765294659) (lf 17114587295)) (node (node (lf 927837191354318982) (lf 3522841) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 102815948431523) (lf 98967321215016) (lf 102815948431523) (lf 102815948431523)) (lf 1646665) (lf 1044961022799544484)) (node (node (lf 18143619768329) (lf 3490121) (lf 18143619768329) (lf 18143619768329)) (node (lf 434227) (lf 139653681234026) (lf 434227) (lf 434227)) (lf 5302214727) (lf 61030211084387)) (node (node (lf 6375612447) (lf 3473779) (lf 6375612447) (lf 6375612447)) (lf 105015911211163) (lf 1108004270018969750) (lf 140203773452495))) (node (node (node (lf 188423) (lf 140203773386943) (lf 188423) (lf 188423)) (node (lf 6912598055) (lf 15301640199) (lf 6912598055) (lf 6912598055)) (lf 55531042021443) (lf 140752388292816)) (node (node (lf 10134659219) (lf 3424553) (lf 10134659219) (lf 10134659219)) (node (lf 3288703013) (lf 125356405981236) (lf 3288703013) (lf 3288703013)) (lf 119310502109321) (lf 128108608643239)) (node (node (lf 119309428007061) (lf 3359063) (lf 119309428007061) (lf 119309428007061)) (lf 33538661834789) (lf 8781650092566125297862) (lf 131407411765419)) (node (node (lf 14966579351) (lf 3441021) (lf 14966579351) (lf 14966579351)) (lf 4094124077) (lf 119311307448473) (lf 17248919761))) (node (node (node (lf 237585) (lf 3293443) (lf 237585) (lf 237585)) (node (lf 26940786647049) (lf 12482723857) (lf 26940786647049) (lf 26940786647049)) (lf 125908377215173) (lf 15504023779)) (node (node (lf 83418980840616371454885892) (lf 3522869) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 8707709976289488486564) (lf 119860189937736) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 12175328519692063703115) (lf 57731273498697)) (node (node (lf 102815008792731) (lf 3342687) (lf 102815008792731) (lf 102815008792731)) (lf 846777897163456660) (lf 5839151171) (lf 15906726117)) (node (node (lf 6644080675) (lf 1089553) (lf 6644080675) (lf 6644080675)) (lf 516155) (lf 12765570287405265141786) (lf 203416228479026))) (node (node (node (lf 918828892453732484) (lf 3293453) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 101716705222793) (lf 16643981329) (lf 101716705222793) (lf 101716705222793)) (lf 98531217785703672605851654) (lf 57731139018789)) (node (node (lf 47830433718291) (lf 3522881) (lf 47830433718291) (lf 47830433718291)) (node (lf 11745452199) (lf 128657222615126) (lf 11745452199) (lf 11745452199)) (lf 7315497035) (lf 15638257833)) (node (node (lf 4093911069) (lf 3391851) (lf 4093911069) (lf 4093911069)) (lf 136351858458776) (lf 14295793812) (lf 13503516619794991923246)) (node (node (lf 29139809902627) (lf 14630469637) (lf 29139809902627) (lf 29139809902627)) (lf 140200551866527) (lf 69825364451415) (lf 25233924200))))) (node (node (node (node (node (lf 548869) (lf 136905775456441) (lf 548869) (lf 548869)) (node (lf 55528357437477) (lf 15436128358) (lf 55528357437477) (lf 55528357437477)) (lf 139650795946142) (lf 69825364418591)) (node (node (lf 647199) (lf 3260687) (lf 647199) (lf 647199)) (node (lf 8560118005452542083208) (lf 98966247473176) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 118211393167559) (lf 13134568224772871192612)) (node (node (lf 5838725143) (lf 3490115) (lf 5838725143) (lf 5838725143)) (node (lf 16040583343) (lf 128657491050586) (lf 16040583343) (lf 16040583343)) (lf 14027432139) (lf 15638241481)) (node (node (lf 10805813403) (lf 3342701) (lf 10805813403) (lf 10805813403)) (lf 11584834534455804051482) (lf 52232641372183) (lf 16040943791))) (node (node (node (lf 1089541) (lf 210015244632158) (lf 1089541) (lf 1089541)) (node (lf 8412490009117514285188) (lf 12080701492) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 97322144410151951708749891) (lf 140202699612319)) (node (node (lf 663569) (lf 3178785) (lf 663569) (lf 663569)) (node (lf 129205167055019) (lf 119858042454056) (lf 129205167055019) (lf 129205167055019)) (lf 12101532526851584983048) (lf 57731273252903)) (node (node (lf 1261021641035644936) (lf 3342667) (lf 1261021641035644936) (lf 1261021641035644936)) (lf 417827) (lf 7449862223) (lf 13355938164705535475754)) (node (node (lf 6375596055) (lf 3408249) (lf 6375596055) (lf 6375596055)) (lf 855787295844155546) (lf 119311441764505) (lf 16040960209))) (node (node (node (lf 1368199) (lf 1148553160883421374) (lf 1368199) (lf 1368199)) (node (lf 127005338427555) (lf 15704580202) (lf 127005338427555) (lf 127005338427555)) (lf 97926090784102505085681668) (lf 140751985574048)) (node (node (lf 801725406134829203) (lf 3260715) (lf 801725406134829203) (lf 801725406134829203)) (node (lf 7315365933) (lf 109963645616186) (lf 7315365933) (lf 7315365933)) (lf 8560226109437932765320) (lf 131407143526567)) (node (node (lf 7969822186296669536392) (lf 3539287) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 11363464594523139899412) (lf 14027448521) (lf 1062978719843958954)) (node (node (lf 2214830105) (lf 3408255) (lf 2214830105) (lf 2214830105)) (lf 499757) (lf 136903761928345) (lf 15638077617))) (node (node (node (lf 630829) (lf 3482023) (lf 630829) (lf 630829)) (node (lf 10920940892388331929608) (lf 14228267092) (lf 10920940892388331929608) (lf 10920940892388331929608)) (lf 8412670172895966150788) (lf 15504007363)) (node (node (lf 117110136283283) (lf 3506487) (lf 117110136283283) (lf 117110136283283)) (node (lf 7449485359) (lf 139651399532616) (lf 7449485359) (lf 7449485359)) (lf 129207314784459) (lf 66527500738633)) (node (node (lf 102815008776339) (lf 3457381) (lf 102815008776339) (lf 102815008776339)) (lf 170428463464486) (lf 1744981) (lf 15906676941)) (node (node (lf 6644129827) (lf 11275378728) (lf 6644129827) (lf 6644129827)) (lf 1040447) (lf 14698496154) (lf 17114800375)))) (node (node (node (node (lf 548899) (lf 141303956054201) (lf 548899) (lf 548899)) (node (lf 88255274378863047984037892) (lf 16644087928) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 1441185969645944864) (lf 14967070927)) (node (node (lf 1695889) (lf 3227925) (lf 1695889) (lf 1695889)) (node (lf 58827831877675) (lf 117657945423896) (lf 58827831877675) (lf 58827831877675)) (lf 127008023044291) (lf 125909316706469)) (node (node (lf 118208171548823) (lf 3342661) (lf 118208171548823) (lf 118208171548823)) (node (lf 3288703017) (lf 128658162139236) (lf 3288703017) (lf 3288703017)) (lf 15906513101) (lf 128108474212521)) (node (node (lf 12684894365) (lf 3285391) (lf 12684894365) (lf 12684894365)) (lf 105016045559979) (lf 1540282755446259734) (lf 17114718415))) (node (node (node (lf 565253) (lf 1720444884026638398) (lf 565253) (lf 565253)) (node (lf 1368103) (lf 13422878792) (lf 1368103) (lf 1368103)) (lf 13624729795) (lf 14967054545)) (node (node (lf 1712273) (lf 3178789) (lf 1712273) (lf 1712273)) (node (lf 1053944578930204834) (lf 136350717116456) (lf 1053944578930204834) (lf 1053944578930204834)) (lf 119310502125765) (lf 13208364209916567371846)) (node (node (lf 101715094462613) (lf 3277139) (lf 101715094462613) (lf 101715094462613)) (lf 12550840499) (lf 16040730831) (lf 131407546245347)) (node (node (lf 10805829783) (lf 3506553) (lf 10805829783) (lf 10805829783)) (lf 4094124085) (lf 136903762043081) (lf 16040927409))) (node (node (node (lf 79790579942186610048679940) (lf 2105593) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 1035923583015338118) (lf 17046757502) (lf 1035923583015338118) (lf 1035923583015338118)) (lf 117111478853827) (lf 6778806339)) (node (node (lf 46732801122323) (lf 3244337) (lf 46732801122323) (lf 46732801122323)) (node (lf 15906218155) (lf 125356808634426) (lf 15906218155) (lf 15906218155)) (lf 1663051) (lf 9076870068535266394278)) (node (node (lf 32437673631771) (lf 3277149) (lf 32437673631771) (lf 32437673631771)) (lf 103916265447573) (lf 1712333) (lf 59930565189709)) (node (node (lf 10805829785) (lf 3539327) (lf 10805829785) (lf 10805829785)) (lf 103916399665325) (lf 6376087627) (lf 1071986469257216176))) (node (node (node (lf 1679505) (lf 3178761) (lf 1679505) (lf 1679505)) (node (lf 128104447402149) (lf 14630920282) (lf 128104447402149) (lf 128104447402149)) (lf 56629748359235) (lf 8634112179769926238370)) (node (node (lf 117110136348821) (lf 3440955) (lf 117110136348821) (lf 117110136348821)) (node (lf 4228243495) (lf 126458065109076) (lf 4228243495) (lf 4228243495)) (lf 129207314768067) (lf 13282128667113555558440)) (node (node (lf 837756402579759250) (lf 3408231) (lf 837756402579759250) (lf 837756402579759250)) (lf 1396149972701069334) (lf 5704818709) (lf 69826438324327)) (node (node (lf 15235063971) (lf 12483338298) (lf 15235063971) (lf 15235063971)) (lf 4228341791) (lf 745549) (lf 17114783959)))) (node (node (node (node (lf 1597573) (lf 1153058410315055288) (lf 1597573) (lf 1597573)) (node (lf 99517413499043) (lf 1187847) (lf 99517413499043) (lf 99517413499043)) (lf 175926021586976) (lf 17114587351)) (node (node (lf 1433759) (lf 3408153) (lf 1433759) (lf 1433759)) (node (lf 10994736874783114616866) (lf 128653061865496) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 8486466154191170060422) (lf 130307497435301)) (node (node (lf 963857191810515078) (lf 3375433) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 11879686313) (lf 136354877866086) (lf 11879686313) (lf 11879686313)) (lf 5436465223) (lf 136904835670185)) (node (node (lf 2214846491) (lf 3359091) (lf 2214846491) (lf 2214846491)) (lf 103916399583387) (lf 1108007568621101254) (lf 131407411994799))) (node (node (node (lf 1613957) (lf 141304358756543) (lf 1613957) (lf 1613957)) (node (lf 56628003282983) (lf 14362402902) (lf 56628003282983) (lf 56628003282983)) (lf 1613893) (lf 14966988961)) (node (node (lf 1812127763) (lf 3309863) (lf 1812127763) (lf 1812127763)) (node (lf 3020251173) (lf 116560312827956) (lf 3020251173) (lf 3020251173)) (lf 119310502125705) (lf 13208364209916567142438)) (node (node (lf 101715631349909) (lf 3473749) (lf 101715631349909) (lf 101715631349909)) (lf 12550824083) (lf 14966972615) (lf 130307900137643)) (node (node (lf 12819095707) (lf 3375485) (lf 12819095707) (lf 12819095707)) (lf 33539064504365) (lf 16711885013) (lf 17248919785))) (node (node (node (lf 6198790635083801870468) (lf 3219847) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 57727112241189) (lf 11275477032) (lf 57727112241189) (lf 57727112241189)) (lf 125908377182403) (lf 6913024035)) (node (node (lf 46732801187861) (lf 3424565) (lf 46732801187861) (lf 46732801187861)) (node (lf 12684992677) (lf 139650460008506) (lf 12684992677) (lf 12684992677)) (lf 58829979607107) (lf 9076870067985174806694)) (node (node (lf 10404224882845128286226) (lf 3244383) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 846777897163571348) (lf 5704933443) (lf 7315693645)) (node (node (lf 2617548835) (lf 1106053) (lf 2617548835) (lf 2617548835)) (lf 103916332482716) (lf 6107521051) (lf 811091))) (node (node (node (lf 1417373) (lf 3195149) (lf 1417373) (lf 1417373)) (node (lf 128105521160359) (lf 15436226662) (lf 128105521160359) (lf 128105521160359)) (lf 56630151012419) (lf 59930162520101)) (node (node (lf 7822230220957683957892) (lf 3408193) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 11879702695) (lf 119861129461846) (lf 11879702695) (lf 11879702695)) (lf 1679437) (lf 128108608659625)) (node (node (lf 4093878299) (lf 3539303) (lf 4093878299) (lf 4093878299)) (lf 136901614182553) (lf 118761551593620) (lf 69826438324271)) (node (node (lf 15235113123) (lf 14228168788) (lf 15235113123) (lf 15235113123)) (lf 8523341871) (lf 1567302153985949724) (lf 25233924200)))) (node (node (node (node (lf 1335443) (lf 892989) (lf 1335443) (lf 1335443)) (node (lf 125905692598437) (lf 10201653272) (lf 125905692598437) (lf 125905692598437)) (lf 5033730115) (lf 122610245099727)) (node (node (lf 1187857) (lf 3162395) (lf 1187857) (lf 1187857)) (node (lf 129204227498147) (lf 102265856147496) (lf 129204227498147) (lf 129204227498147)) (lf 40136939708425) (lf 1062975421309026468)) (node (node (lf 18143619751945) (lf 3539273) (lf 18143619751945) (lf 18143619751945)) (node (lf 3959857203) (lf 139654620758136) (lf 3959857203) (lf 3959857203)) (lf 6375989323) (lf 61030211084331)) (node (node (lf 2080595991) (lf 3506547) (lf 2080595991) (lf 2080595991)) (lf 102816351084699) (lf 1108007568553853078) (lf 140203773452463))) (node (node (node (lf 319495) (lf 1153061708850118878) (lf 319495) (lf 319495)) (node (lf 88859811084653856798556166) (lf 15301927012) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 46734412161093) (lf 122060287901856)) (node (node (lf 10403094675) (lf 3457321) (lf 10403094675) (lf 10403094675)) (node (lf 4094042157) (lf 126455917625396) (lf 4094042157) (lf 4094042157)) (lf 128106595131529) (lf 135805726957799)) (node (node (lf 101715631349897) (lf 3408215) (lf 101715631349897) (lf 101715631349897)) (lf 29140480991253) (lf 1712209) (lf 129207851638955)) (node (node (lf 14966841503) (lf 3473789) (lf 14966841503) (lf 14966841503)) (lf 4094124061) (lf 136903762026649) (lf 17248919729))) (node (node (node (lf 368657) (lf 3326211) (lf 368657) (lf 368657)) (node (lf 57727649128485) (lf 12483436602) (lf 57727649128485) (lf 57727649128485)) (lf 125908377247941) (lf 15772459235)) (node (node (lf 99516071190675) (lf 3359031) (lf 99516071190675) (lf 99516071190675)) (node (lf 1433647) (lf 125357748158536) (lf 1433647) (lf 1433647)) (lf 120410416455883) (lf 57731273498665)) (node (node (lf 120407194837147) (lf 3514795) (lf 120407194837147) (lf 120407194837147)) (lf 4228276263) (lf 5839151123) (lf 15906726093)) (node (node (lf 2886000675) (lf 1187973) (lf 2886000675) (lf 2886000675)) (lf 4228341791) (lf 122610245001371) (lf 2023651))) (node (node (node (lf 253969) (lf 3326221) (lf 253969) (lf 253969)) (node (lf 128105521225897) (lf 16644186232) (lf 128105521225897) (lf 128105521225897)) (lf 98531217821735768159698950) (lf 59930162274341)) (node (node (lf 2080579607) (lf 3547567) (lf 2080579607) (lf 2080579607)) (node (lf 12819226795) (lf 136353804124246) (lf 12819226795) (lf 12819226795)) (lf 5436448837) (lf 136904835915977)) (node (node (lf 270365) (lf 3441003) (lf 270365) (lf 270365)) (lf 136351858360472) (lf 118761551593620) (lf 13503584176538449985582)) (node (node (lf 55528088969251) (lf 14630821978) (lf 55528088969251) (lf 55528088969251)) (lf 105015844126878) (lf 52232909938719) (lf 25233924200))))) (node (node (node (node (node (lf 286727) (lf 136905775325369) (lf 286727) (lf 286727)) (node (lf 55528894308389) (lf 15704342533) (lf 55528894308389) (lf 55528894308389)) (lf 4228358177) (lf 12913148743045081579550)) (node (node (lf 9961593105864873607174) (lf 3293455) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 8560118009301034123400) (lf 102264782405656) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 127007486189767) (lf 13134568226422339960868)) (node (node (lf 84023517438318590189256710) (lf 3178821) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 8781505959783715651750) (lf 136354072559706) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 13758980293) (lf 15638241449)) (node (node (lf 10537361557) (lf 3162479) (lf 10537361557) (lf 10537361557)) (lf 11584834534455803985946) (lf 1540282755446358086) (lf 17114718439))) (node (node (node (lf 73733) (lf 210015244632126) (lf 73733) (lf 73733)) (node (lf 8412526037914533249156) (lf 12482723847) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 13356277955) (lf 140202699579599)) (node (node (lf 1187977) (lf 3211553) (lf 1187977) (lf 1187977)) (node (lf 129205167022243) (lf 125355600674856) (lf 129205167022243) (lf 129205167022243)) (lf 12101532530700077023240) (lf 61029808365607)) (node (node (lf 1261025489527685128) (lf 3178833) (lf 1261025489527685128) (lf 1261025489527685128)) (lf 417811) (lf 14027448523) (lf 13355938164705535279146)) (node (node (lf 6375858207) (lf 3424633) (lf 6375858207) (lf 6375858207)) (lf 846779546229620890) (lf 14564384969) (lf 16040960177))) (node (node (node (lf 1630343) (lf 17249067257) (lf 1630343) (lf 1630343)) (node (lf 783718705347707014) (lf 16643981319) (lf 783718705347707014) (lf 783718705347707014)) (lf 97926681079912863791333380) (lf 1859683)) (node (node (lf 1220629) (lf 3309867) (lf 1220629) (lf 1220629)) (node (lf 11879686315) (lf 116560715481146) (lf 11879686315) (lf 11879686315)) (lf 8560262138234951729288) (lf 135805726941383)) (node (node (lf 7969822190145161576584) (lf 3359067) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 1387141674136010772) (lf 1712335) (lf 1071985919098699946)) (node (node (lf 10625473221738958618640) (lf 3441023) (lf 10625473221738958618640) (lf 10625473221738958618640)) (lf 499741) (lf 9150562459341049888920) (lf 17248690353))) (node (node (node (lf 9887797121271134814212) (lf 3514795) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 10920940892388331913224) (lf 14362001425) (lf 10920940892388331913224) (lf 10920940892388331913224)) (lf 8412670172896167501956) (lf 15504007331)) (node (node (lf 99516339658901) (lf 3522871) (lf 99516339658901) (lf 99516339658901)) (node (lf 3154468903) (lf 117661971955796) (lf 3154468903) (lf 3154468903)) (lf 120410416439491) (lf 66527500738601)) (node (node (lf 120407194820755) (lf 3506533) (lf 120407194820755) (lf 120407194820755)) (lf 170428463464470) (lf 5704933445) (lf 15906676909)) (node (node (lf 11208532131) (lf 12080021509) (lf 11208532131) (lf 11208532131)) (lf 8523341871) (lf 122060489179290) (lf 16712130791)))) (node (node (node (node (lf 9518817198302440767492) (lf 136904835801273) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 95119098552483) (lf 17046683653) (lf 95119098552483) (lf 95119098552483)) (lf 175926021685296) (lf 17114587355)) (node (node (lf 1302663) (lf 3277077) (lf 1302663) (lf 1302663)) (node (lf 58827831894059) (lf 119856968712216) (lf 58827831894059) (lf 58827831894059)) (lf 127008023109831) (lf 130307766132933)) (node (node (lf 118208171532435) (lf 3162439) (lf 118208171532435) (lf 118208171532435)) (node (lf 11215841098488869093392) (lf 136354743648356) (lf 11215841098488869093392) (lf 11215841098488869093392)) (lf 15906480325) (lf 16712016073)) (node (node (lf 12684861589) (lf 3309935) (lf 12684861589) (lf 12684861589)) (lf 105016045559963) (lf 12617996332616565440534) (lf 17114718383))) (node (node (node (lf 1122437) (lf 141304358953183) (lf 1122437) (lf 1122437)) (node (lf 2751782947) (lf 14227767303) (lf 2751782947) (lf 2751782947)) (lf 15235342531) (lf 17248805081)) (node (node (lf 1204243) (lf 3227941) (lf 1204243) (lf 1204243)) (node (lf 1053944579064422562) (lf 139649252048936) (lf 1053944579064422562) (lf 1053944579064422562)) (lf 128106595147973) (lf 13208364209916567371814)) (node (node (lf 101715631349911) (lf 3375445) (lf 101715631349911) (lf 101715631349911)) (lf 12148170915) (lf 13893198023) (lf 131407546245323)) (node (node (lf 12819112095) (lf 3539321) (lf 12819112095) (lf 12819112095)) (lf 4094124077) (lf 119311441666201) (lf 17248936145))) (node (node (node (lf 79791760533807327459983364) (lf 3162371) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 1384489) (lf 10200743953) (lf 1384489) (lf 1384489)) (lf 125907571876035) (lf 6778806307)) (node (node (lf 29139004497941) (lf 3309873) (lf 29139004497941) (lf 29139004497941)) (node (lf 11879686309) (lf 126456320278586) (lf 11879686309) (lf 11879686309)) (lf 58829979623499) (lf 8781695141208057757862)) (node (node (lf 50031738724379) (lf 3342685) (lf 50031738724379) (lf 50031738724379)) (lf 101716973625493) (lf 1712329) (lf 59930565189677)) (node (node (lf 10805813401) (lf 57349) (lf 10805813401) (lf 10805813401)) (lf 103916399665309) (lf 6376087579) (lf 1153052362329948336))) (node (node (node (lf 1286277) (lf 3211529) (lf 1286277) (lf 1286277)) (node (lf 101716705222823) (lf 15301640209) (lf 101716705222823) (lf 101716705222823)) (lf 47834058006599) (lf 1876069)) (node (node (lf 6641530511650192507012) (lf 3522875) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 7449468967) (lf 128657088397396) (lf 7449468967) (lf 7449468967)) (lf 981897982156300482) (lf 15638257893)) (node (node (lf 981871590655615122) (lf 3424615) (lf 981871590655615122) (lf 981871590655615122)) (lf 101716973658265) (lf 1531270608053633044) (lf 61030076833871)) (node (node (lf 11476983971) (lf 13422362629) (lf 11476983971) (lf 11476983971)) (lf 8523341883) (lf 745501) (lf 16577781975)))) (node (node (node (node (lf 1204359) (lf 1121531562716496056) (lf 1204359) (lf 1204359)) (node (lf 125905692565667) (lf 1105937) (lf 125905692565667) (lf 125905692565667)) (lf 175925887369248) (lf 14967038111)) (node (node (lf 1695903) (lf 3473689) (lf 1695903) (lf 1695903)) (node (lf 102816082665643) (lf 136349643374616) (lf 102816082665643) (lf 102816082665643)) (lf 8486466157489772093574) (lf 1062977070778040516)) (node (node (lf 1253401) (lf 3408201) (lf 1253401) (lf 1253401)) (node (lf 797232803100295312) (lf 139653412798566) (lf 797232803100295312) (lf 797232803100295312)) (lf 6376005711) (lf 9150634525732254580904)) (node (node (lf 2214846487) (lf 3391859) (lf 2214846487) (lf 2214846487)) (lf 105015911276715) (lf 999917878962077846) (lf 140203773485263))) (node (node (node (lf 1105927) (lf 140204310388927) (lf 1105927) (lf 1105927)) (node (lf 6912548903) (lf 14630469639) (lf 6912548903) (lf 6912548903)) (lf 46734143692867) (lf 17248755921)) (node (node (lf 3422740499) (lf 3375401) (lf 3422740499) (lf 3422740499)) (node (lf 4094009387) (lf 117659824472116) (lf 4094009387) (lf 4094009387)) (lf 128107132035269) (lf 13208364209366475784230)) (node (node (lf 119307817394325) (lf 3490133) (lf 119307817394325) (lf 119307817394325)) (lf 837768498751226002) (lf 16040714439) (lf 131407411962059)) (node (node (lf 14966579355) (lf 3391869) (lf 14966579355) (lf 14966579355)) (lf 33539064504349) (lf 14564368537) (lf 15906709713))) (node (node (node (lf 7379382255801213173892) (lf 3227907) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 26940786663433) (lf 12080021521) (lf 26940786663433) (lf 26940786663433)) (lf 117111747322053) (lf 7181459523)) (node (node (lf 83417800140907063963435012) (lf 3473717) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 15906218149) (lf 116561655005256) (lf 15906218149) (lf 15906218149)) (lf 12175256455500821782594) (lf 1908841)) (node (node (lf 10404368998033204142098) (lf 3277151) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 828761849185206420) (lf 5704933395) (lf 7315693613)) (node (node (lf 2885984291) (lf 139269) (lf 2885984291) (lf 2885984291)) (lf 103915929829532) (lf 52232909905995) (lf 811059))) (node (node (node (lf 1679517) (lf 3244301) (lf 1679517) (lf 1679517)) (node (lf 101716705222821) (lf 15704342545) (lf 101716705222821) (lf 101716705222821)) (lf 56630687883331) (lf 55531981545509)) (node (node (lf 1237015) (lf 3440961) (lf 1237015) (lf 1237015)) (node (lf 12819243183) (lf 125358687682646) (lf 12819243183) (lf 12819243183)) (lf 5167996997) (lf 16712016103)) (node (node (lf 237595) (lf 3342697) (lf 237595) (lf 237595)) (lf 101716906541208) (lf 14497259668) (lf 69826438291535)) (node (node (lf 8338730055520019054755) (lf 14362001413) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 8523341855) (lf 1826911) (lf 25233924200)))) (node (node (node (node (lf 1597587) (lf 25502253116) (lf 1597587) (lf 1597587)) (node (lf 125906229469349) (lf 11274616839) (lf 125906229469349) (lf 125906229469349)) (lf 5570601027) (lf 140202699612375)) (node (node (lf 139273) (lf 3195163) (lf 139273) (lf 139273)) (node (lf 129205167038635) (lf 109962437656616) (lf 129205167038635) (lf 129205167038635)) (lf 12101532530700077023300) (lf 1062977070777794724)) (node (node (lf 10330320810210796666888) (lf 3162443) (lf 10330320810210796666888) (lf 10330320810210796666888)) (lf 3557187619) (lf 7449731147) (lf 59930565173291)) (node (node (lf 4228112411) (lf 3539315) (lf 4228112411) (lf 4228112411)) (lf 7010609527555859234970) (lf 14564384981) (lf 9372022478413690945710))) (node (node (node (lf 581639) (lf 1153061708850118846) (lf 581639) (lf 581639)) (node (lf 96218610196643) (lf 15435874311) (lf 96218610196643) (lf 96218610196643)) (lf 55530505183301) (lf 140752388292768)) (node (node (lf 12013707411) (lf 3522857) (lf 12013707411) (lf 12013707411)) (node (lf 7315267629) (lf 128654940913716) (lf 7315267629) (lf 7315267629)) (lf 128107668971721) (lf 135805324288167)) (node (node (lf 6789122479188201341064) (lf 3424599) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 1387141674136125476) (lf 1513254010252525584) (lf 1071986469458690250)) (node (node (lf 1318945) (lf 3539325) (lf 1318945) (lf 1318945)) (lf 4094074925) (lf 16711885001) (lf 15906513073))) (node (node (node (lf 630801) (lf 3350935) (lf 630801) (lf 630801)) (node (lf 10920688686960707141640) (lf 13422362641) (lf 10920688686960707141640) (lf 10920688686960707141640)) (lf 7822338331541218279556) (lf 15369789635)) (node (node (lf 117108257235091) (lf 3408183) (lf 117108257235091) (lf 117108257235091)) (node (lf 3288719403) (lf 126457259802696) (lf 3288719403) (lf 3288719403)) (lf 129206509478091) (lf 66527500755017)) (node (node (lf 102814874558611) (lf 3375461) (lf 102814874558611) (lf 102814874558611)) (lf 4228276247) (lf 6107586627) (lf 15906726061)) (node (node (lf 3422871587) (lf 10200743941) (lf 3422871587) (lf 3422871587)) (lf 8523341883) (lf 14899962058) (lf 2023603))) (node (node (node (lf 385041) (lf 3162383) (lf 385041) (lf 385041)) (node (lf 6789194545579406164104) (lf 17046683665) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 113812943986883) (lf 13134568226422340206660)) (node (node (lf 47830836387863) (lf 3359043) (lf 47830836387863) (lf 47830836387863)) (node (lf 16040452267) (lf 139652339056726) (lf 16040452267) (lf 16040452267)) (lf 663629) (lf 136904835915945)) (node (node (lf 4093878293) (lf 3457387) (lf 4093878293) (lf 4093878293)) (lf 1531963) (lf 1761367) (lf 16040943847)) (node (node (lf 29140078338083) (lf 15301640197) (lf 29140078338083) (lf 29140078338083)) (lf 139650796044462) (lf 69825364451407) (lf 141303956300009))))) (node (node (node (node (node (lf 286739) (lf 141303956185305) (lf 286739) (lf 286739)) (node (lf 55528894341157) (lf 15704563818) (lf 55528894341157) (lf 55528894341157)) (lf 4228259873) (lf 12913288357382577569822)) (node (node (lf 1302673) (lf 3326223) (lf 1302673) (lf 1302673)) (node (lf 8560118009301034107016) (lf 109961363914776) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 127008023060679) (lf 128108474425541)) (node (node (lf 87421443301523) (lf 3195205) (lf 87421443301523) (lf 87421443301523)) (node (lf 1450033) (lf 139652607492186) (lf 1450033) (lf 1450033)) (lf 15906480331) (lf 136904835899593)) (node (node (lf 12684861595) (lf 3211631) (lf 12684861595) (lf 12684861595)) (lf 11584825526706189451290) (lf 1540282755446358038) (lf 16040911055))) (node (node (node (lf 172037) (lf 210015244501054) (lf 172037) (lf 172037)) (node (lf 8412526040113556504708) (lf 12483354682) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 13624713411) (lf 140202699579551)) (node (node (lf 1319057) (lf 3244321) (lf 1319057) (lf 1319057)) (node (lf 837765199746654370) (lf 126455112319016) (lf 837765199746654370) (lf 837765199746654370)) (lf 12101532530700077006856) (lf 56631493189671)) (node (node (lf 1261025489527668744) (lf 3211601) (lf 1261025489527668744) (lf 1261025489527668744)) (lf 3959840803) (lf 14027448519) (lf 13355929156955920744490)) (node (node (lf 86441664369572614550798358) (lf 3449251) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 855786745484361882) (lf 16711885015) (lf 17248936169))) (node (node (node (lf 1122313) (lf 17249067257) (lf 1122313) (lf 1122313)) (node (lf 1035920284480454790) (lf 16644104312) (lf 1035920284480454790) (lf 1035920284480454790)) (lf 97926681115943859833552900) (lf 6913040483)) (node (node (lf 29138736029715) (lf 3178801) (lf 29138736029715) (lf 29138736029715)) (node (lf 11611234469) (lf 117660227125306) (lf 11611234469) (lf 11611234469)) (lf 8560262142083443769480) (lf 131407143297191)) (node (node (lf 7969822190145161560200) (lf 3391835) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 101716973740197) (lf 14027432137) (lf 1941613)) (node (node (lf 88521357631641) (lf 3473791) (lf 88521357631641) (lf 88521357631641)) (lf 4094074925) (lf 1794139) (lf 1153052362330144976))) (node (node (node (lf 1286289) (lf 3547567) (lf 1286289) (lf 1286289)) (node (lf 97318121824421) (lf 14362484822) (lf 97318121824421) (lf 97318121824421)) (lf 1630279) (lf 15772442819)) (node (node (lf 117108525703317) (lf 3359035) (lf 117108525703317) (lf 117108525703317)) (node (lf 4228243499) (lf 119860995244116) (lf 4228243499) (lf 4228243499)) (lf 129206509461699) (lf 57731139051561)) (node (node (lf 120409073901723) (lf 3539301) (lf 120409073901723) (lf 120409073901723)) (lf 170427658059798) (lf 5704933397) (lf 1067481769849749676)) (node (node (lf 11476967587) (lf 12080685108) (lf 11476967587) (lf 11476967587)) (lf 8523341855) (lf 6107603021) (lf 16712130775)))) (node (node (node (node (lf 1204357) (lf 1153058410315186392) (lf 1204357) (lf 1204357)) (node (lf 99517145063587) (lf 17046741118) (lf 99517145063587) (lf 99517145063587)) (lf 175926021685280) (lf 14967070879)) (node (node (lf 1433735) (lf 3227927) (lf 1433735) (lf 1433735)) (node (lf 58827831861283) (lf 125354526933016) (lf 58827831861283) (lf 58827831861283)) (lf 7896134315035445444742) (lf 130307766132901)) (node (node (lf 711652314142883974) (lf 3211591) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 11879702701) (lf 139653278580836) (lf 11879702701) (lf 11879702701)) (lf 1062963875027697860) (lf 16712016041)) (node (node (lf 846764701413228692) (lf 3342703) (lf 846764701413228692) (lf 846764701413228692)) (lf 103916399648939) (lf 122610110881991) (lf 140203773485287))) (node (node (node (lf 1220741) (lf 141304358953151) (lf 1220741) (lf 1220741)) (node (lf 56627600613411) (lf 14228185172) (lf 56627600613411) (lf 56627600613411)) (lf 15235375299) (lf 14967054497)) (node (node (lf 1543675923) (lf 3309861) (lf 1543675923) (lf 1543675923)) (node (lf 1417261) (lf 102266661453876) (lf 1417261) (lf 1417261)) (lf 110514274869385) (lf 108202919607636519910162470)) (node (node (lf 119307817394327) (lf 3391829) (lf 119307817394327) (lf 119307817394327)) (lf 12148170899) (lf 14966972619) (lf 131407546245291)) (node (node (lf 14966595743) (lf 3187075) (lf 14966595743) (lf 14966595743)) (lf 4094124061) (lf 136903762043033) (lf 17248936113))) (node (node (node (lf 79791760605864921497911300) (lf 3187075) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 26940786663461) (lf 10201735192) (lf 26940786663461) (lf 26940786663461)) (lf 117111747289283) (lf 7181492323)) (node (node (lf 46731190542357) (lf 3375413) (lf 46731190542357) (lf 46731190542357)) (node (lf 12685025453) (lf 128655343566906) (lf 12685025453) (lf 12685025453)) (lf 50033081278531) (lf 9076843046387410583718)) (node (node (lf 50031738740763) (lf 3162463) (lf 50031738740763) (lf 50031738740763)) (lf 103915996881045) (lf 5839167571) (lf 7315742797)) (node (node (lf 725166411895472272) (lf 1105925) (lf 725166411895472272) (lf 725166411895472272)) (lf 103916332548268) (lf 6107586635) (lf 1153052362061512880))) (node (node (node (lf 1417349) (lf 3227913) (lf 1417349) (lf 1417349)) (node (lf 97318121824393) (lf 15302008932) (lf 97318121824393) (lf 97318121824393)) (lf 56630151028807) (lf 59930430972003)) (node (node (lf 7822122132367603810436) (lf 3350935) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 7449600047) (lf 136353669906516) (lf 7449600047) (lf 7449600047)) (lf 1053955576194228418) (lf 136904835916005)) (node (node (lf 1286173) (lf 3457383) (lf 1286173) (lf 1286173)) (lf 136901614280873) (lf 119311307415701) (lf 61030076833839)) (node (node (lf 12013854883) (lf 13422862408) (lf 12013854883) (lf 12013854883)) (lf 69823216705583) (lf 696397) (lf 1144050661371723990)))) (node (node (node (node (lf 1335431) (lf 9445854497302006923448) (lf 1335431) (lf 1335431)) (node (lf 125906229436579) (lf 1187975) (lf 125906229436579) (lf 125906229436579)) (lf 1597507) (lf 17114587343)) (node (node (lf 1695919) (lf 3490073) (lf 1695919) (lf 1695919)) (node (lf 129204361732267) (lf 139648178307096) (lf 129204361732267) (lf 129204361732267)) (lf 8486466157489704943750) (lf 1062977070778040484)) (node (node (lf 18143619768341) (lf 3457353) (lf 18143619768341) (lf 18143619768341)) (node (lf 1466419) (lf 136355146301546) (lf 1466419) (lf 1466419)) (lf 7449747535) (lf 1925227)) (node (node (lf 4228128799) (lf 3424627) (lf 4228128799) (lf 4228128799)) (lf 105015911276699) (lf 1108007568621101206) (lf 140203773485231))) (node (node (node (lf 73735) (lf 140204310257855) (lf 73735) (lf 73735)) (node (lf 6912532515) (lf 14630838362) (lf 6912532515) (lf 6912532515)) (lf 55530236715075) (lf 17248755873)) (node (node (lf 5570224147) (lf 3408169) (lf 5570224147) (lf 5570224147)) (node (lf 7315234859) (lf 119858847760436) (lf 7315234859) (lf 7315234859)) (lf 128107668906181) (lf 128108608643271)) (node (node (lf 101715094446217) (lf 3539285) (lf 101715094446217) (lf 101715094446217)) (lf 1482805) (lf 16040845519) (lf 131407411962027)) (node (node (lf 12819095703) (lf 3416479) (lf 12819095703) (lf 12819095703)) (lf 4094124085) (lf 136903762026697) (lf 15906709681))) (node (node (node (lf 7379454313395251101828) (lf 3285391) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 57727649128487) (lf 12080783412) (lf 57727649128487) (lf 57727649128487)) (lf 125907840344261) (lf 7181459491)) (node (node (lf 83418980732527781374738436) (lf 3506485) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 15906349229) (lf 117661166649416) (lf 15906349229) (lf 15906349229)) (lf 12175328513094859710530) (lf 66527500755045)) (node (node (lf 87421711769747) (lf 3318163) (lf 87421711769747) (lf 87421711769747)) (lf 846776247694688404) (lf 6107619411) (lf 13429720636300764741676)) (node (node (lf 3422855203) (lf 1187845) (lf 3422855203) (lf 3422855203)) (lf 1564735) (lf 52232909905947) (lf 679987))) (node (node (node (lf 1679533) (lf 3260685) (lf 1679533) (lf 1679533)) (node (lf 128104984289445) (lf 15704662122) (lf 128104984289445) (lf 128104984289445)) (lf 56630687948871) (lf 59930430971941)) (node (node (lf 1677910035) (lf 3473729) (lf 1677910035) (lf 1677910035)) (node (lf 16040468655) (lf 126458199326806) (lf 16040468655) (lf 16040468655)) (lf 630859) (lf 15638257865)) (node (node (lf 2214830101) (lf 3359083) (lf 2214830101) (lf 2214830101)) (lf 136351858458792) (lf 118761551593620) (lf 69826438291503)) (node (node (lf 1351717) (lf 14362386518) (lf 1351717) (lf 1351717)) (lf 140200551866543) (lf 52232909938767) (lf 3080313)))) (node (node (node (node (lf 1597603) (lf 2089087) (lf 1597603) (lf 1597603)) (node (lf 125906229502117) (lf 11275395112) (lf 125906229502117) (lf 125906229502117)) (lf 5033746499) (lf 122610245099679)) (node (node (lf 270353) (lf 3277083) (lf 270353) (lf 270353)) (node (lf 102816082649251) (lf 116559507521576) (lf 102816082649251) (lf 102816082649251)) (lf 12101424440460528091144) (lf 1892455)) (node (node (lf 10330320810210796666888) (lf 3195211) (lf 10330320810210796666888) (lf 10330320810210796666888)) (lf 3557187603) (lf 6375989319) (lf 61030076801067)) (node (node (lf 6375596059) (lf 3252619) (lf 6375596059) (lf 6375596059)) (lf 855787295844221098) (lf 119311441764553) (lf 16040960233))) (node (node (node (lf 1122439) (lf 1153061708849987774) (lf 1122439) (lf 1122439)) (node (lf 127004935774371) (lf 15436144742) (lf 127004935774371) (lf 127004935774371)) (lf 55531042054213) (lf 140752388227232)) (node (node (lf 10403111059) (lf 3162411) (lf 10403111059) (lf 10403111059)) (node (lf 4094009381) (lf 136351522422836) (lf 4094009381) (lf 4094009381)) (lf 8560262142083443769540) (lf 128108608413863)) (node (node (lf 7969714099905612644488) (lf 3473751) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 1387141674136125460) (lf 14027448525) (lf 1071986469458690218)) (node (node (lf 2214846493) (lf 3359103) (lf 2214846493) (lf 2214846493)) (lf 4094074909) (lf 14564270233) (lf 17248886993))) (node (node (node (lf 630789) (lf 3416479) (lf 630789) (lf 630789)) (node (lf 10920940892388331929636) (lf 13422960712) (lf 10920940892388331929636) (lf 10920940892388331929636)) (lf 8412634141899923931268) (lf 15369789603)) (node (node (lf 99516339626131) (lf 3424567) (lf 99516339626131) (lf 99516339626131)) (node (lf 3288719399) (lf 128656283091016) (lf 3288719399) (lf 3288719399)) (lf 120410282221763) (lf 66527500754985)) (node (node (lf 120407060603027) (lf 3391845) (lf 120407060603027) (lf 120407060603027)) (lf 3422871575) (lf 6107586579) (lf 130307900350669)) (node (node (lf 6644097059) (lf 10201636888) (lf 6644097059) (lf 6644097059)) (lf 516143) (lf 14899962010) (lf 1859763))) (node (node (node (lf 647185) (lf 3211535) (lf 647185) (lf 647185)) (node (lf 8560118009301034123428) (lf 17046839422) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 118210990497987) (lf 13134568226422340206628)) (node (node (lf 5838675991) (lf 3391811) (lf 5838675991) (lf 5838675991)) (node (lf 12819226791) (lf 125358956118106) (lf 12819226791) (lf 12819226791)) (lf 630853) (lf 128108608430249)) (node (node (lf 237589) (lf 3195245) (lf 237589) (lf 237589)) (lf 34638710399019) (lf 52232641470487) (lf 17114718443)) (node (node (lf 55528894275619) (lf 15301910628) (lf 55528894275619) (lf 55528894275619)) (lf 139650796044446) (lf 69825364451359) (lf 141303956299961))))))
set_option maxRecDepth 524288 in
private def p2458782 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xdc42d78c0b1029315e5c6895c987f1b5437a8701180f301c5004c0b8e1e278436a8029004a30fc37a870104c2280464289fc980f2f144fe4c018fb62fde10e87050d2d017e07f805e97e711c43554be98cb61f825d1c029004e0c645fb49c9843a1c1432d87590d2d215e28a8c5c80bf03d44e48a0901f62fa44fa8c010fda1fac5008a0d07c627d402f89d50056009c01287f717e626844d189a9135621f4441886910be218c432884f10ae26fc4978917112e24944aa8825104e049c3ba85f5037a181429e8ba313e216742ca864108ce1534635494f935e253a600c9f50056009c01287f7134626a44d5885f10c621944978917112e049c0de8c01141a184c60385a513da166c31f84670a76127a600c7f71346217c49789a110d226fc46d89f507c6300460587d713e22e8c62b4be9939203ec07a8a0913ea00ac01387f71342268c434885f11b626fc4978be90b3a27c42b68ba30fae315c4248a0c98af27544e683e3104a209c1b185230c0a0bb4443c95910bb021442e888697d300940138a090fee26ac4328897024e06f44d48863122e268c42f892f134221a44df89f500be27540158c07141a0f8c5f48827192617d429187ed0b2a28042338bf310fa213c492853d093e27b42a6863a980f1fac6038c5713e1324e62b8c0b13e1272607f89c899230edc1c14c8f92d227044894c8d8fbe1cfa4e4c9f50b4e2722645c7d70ad9272607a89f5109627244f88c8b13da1f9c40786d518ae00ac0138025125e217c4498915024e129c0de853b0c85322e3f38c4c93931f9c5c185990bea301c50683e308ce2722644c4250921272640786d50056009462689c8990f1dd44114c8598da2f12641c169074d32063b18078917b219c45e4c7f8eb21f2a45cc9a7117131f65e9895c98f72f945c54bc5805600a45e24c7988b21a5263bc7630fa131d659288d298e72c944984c718c8e1ac2637cc2d13e131b662988b68f331e6441d4c6b893e27b2634c4870d91319e44b886518cb26ac3fb4c6385fe0262630c5fd0ee220aa62fcc5b11e5317628b882298b726dc4684c598dba1fe262bcba313f23156304859698a726dc4af48b5966e22d2628c9ab175f256c44b49c9904e27b45d789c8989f1f9c5c14c4198821fd2626c70d101d312e22c869898931dac35a4c4788aa15c2622c8db138223c2621c8611349226e4d7889a988326944d388f4987f1bd43878a01046a278261ec71317b930ee0dd84029873209c2918824986f0cac1d0489d9362227261ac2350dea2802619c7f717aa209a618c5850a42208a617c869137e209a616c02b004e30ae2a7856c9177218c45d4c298fb2233c4e08992984f186c27485e4984b113c2b84c238fd6301a610c7851079307e4d18c1d936e26d260dcbd3119d30662d08812974700ac0138ba2982f212c4094c158dea203a609c5ab101d3046014802706320d041b18c0f966e233a606c70f17b9302e413859d181317d42cb4c078b3a3016309859698072e7c1304bc1978222ea5f9c9d5139a1fdc4d08869137e209c412852317e5300601580271342268c434885f137e24bc2b689f10b3a165c2fa8613104e28325ffcbbb11b52ff62ce859697f72fd419e4bf9937e20925fbc34117eb2fb44684bf38eee021246cc86711b12fc62d38b9697df1e1441d4bed90be2fae4d187f697d321243fb8bd714192f9e432893497cb15b44b1899112652f8e49a8be192b6235a5efc9b7125d2f761b7881497b72d4446a4bd98b4e1f9c5cb4bd7904a2f564d08bd3938226fa5e8c6ab179f2e344d04bcd8d022f2e5b287f8979318742cd4bc788de1aaa5e2c6470d012f0e48b8bc1932226a25dfc825177b26fc5ddc869177326843fb4bb785da2092473c86911cd2ed618d8bb38052009c1a04ba1890e2e825cfcb9f11752ec6377880e975f128c48cc86512312eb623b85850a461aaa5d5c93d134e27125d4c4870d9d24464cf8910974f193c3ec4ba58aae17dc23b8584974715442b64ba18b3e16625cfc86313521fe25cec86913421fe25cdc7850f9d2e663fc8b6396c623425cbc84b101d2e5644f88c39316230a5c9c31b076e0cf25c8c319046a0d045c7c6b1119e2e364e08968971710fc3404b898c8e19fa5c3c7e3108e17044094b858aa21f625c1c5a10b2d2e0618c89bf138a21a443088cf11e2237c19f840f022e0d925bfc6990d2e14343b2807896fb1a6434b850d08b92dbe29a8b6e96f70a943a24b798efa1d125bbc7e50fc12dd632487490e412dce3248749165a1c845b8c9b312ef27044bb4b6f860602625b6c7e3108a20ea5b5c507059601e25b4c3910bbd2d9e3c5883a96cb257c5b1c9b713452d86081810116b12d7e1b186ad16bb23845adc99112dd2d6611b823916532ca40064b5783ee1a6a5aac7eb07f2189c4214b5382d2177a5a8c86312c52d3e07f8364969b08d41b14b4b90be234419f4b3f801a081c59f4b498e7e1d1416b850700f121fe3bf873e90e721fc429c06510a621ca5a3c84d00192d1633384eb0e852d0e0698b41801a2cfe0328b3d909a26bc4384b3b86c62ce64d08b379382236a59ac87d135e2492599c4e9166318842ee4b2f87da2092596c3c110392cae24385929653021442889b110fd2c9e43f8084964b21844dc4b23932627044d04b218852109c39e4b1f847e1b3a58ec0e90aed) (q (ReplayFast.packedGroup 6 0x24b443489931a2934be5298a5b1a5a03142d38a671a3b03fc68e4d2d83ee029c0528355062e0f641b280f5027a293c6968d298b4e299a68ec1230092347266fcb3d19be29ea68cc32106c9340605480a50e1e0a1a592cb2512c12cf65f686ae925f1b5c3f948db88e21ac244bc76b0d59213e3b486ac8d5f29dc4da8d29125e29ec68c86af14a61b94427820514ae07ec10189b5132a257c0fb8a770c92284c4eb809b112e293c07485b906ae297c688855b1679225e4978a7b1a321abc52986e50ff226ac4328897134221a446d884f0ac6081452b81fb132a07dc53b86491426275c69a8357062e34442ac855b01fe0d9c0068d2f04a23404426443d887a19f2698c43708d2128a59ec6490e9219f46928437167a34c269ac6af14a634644978a7b109e1b943fc89ab10ca225c06280ff1a5d34ce2ac8b469a6319243a483c50cfa13fc0324d2f824601242d88a5e9a5b0c5c695c0ff10e30f641b2484f94ee26544da86af14a6080c0fd820514ae24bc68c895f14f61b9453186490a9e34440fb8a630e96192450989d70136019c4ed87490cfa33b421c8a5f0b7e17c40328871109e213400680ad01de0d5c694c3a91a49346668c8a669a4b1d2440e4d1f846a1ac268cc92f14f6257c53b86490e9216745318ced0b4a297a5fcc3e317f11d2e324874b088219f2497c6af14a6081452b899512be24bc0fb8a770c92346466f8d1f14ce16ac52f86e71a41347e53b8d1f14c616dc52f86e71a49349e46d89c11121349653b8d238c9234863a4867c9a3f19242a78d110ada03141aa4cdf901620343368cde9a33346468ec5bd14bd346e50989d7013603240678b409a3310fc2d98a629a2f0ea440e4d1586421f62688c3170fb11abe0fb80a9014a1abc5398d1114f61bf414082870456202c1b78a57063219b405580a91a0e1f3c53f876907c6344e1b188df10c321844e288249a231abc539866d0df2341c53f80ab015201ac03487f7134221a44df83e3104a1da46824d0f8b12126c0914d0d83860334090485193622142439c8730109342e23385889a1303fc2c44d07815602a403580690f0a34163b387ca9a070afc15c84149a03049442781c31112036267bc0ff06cd218e18c83648d5f24bc0fb8cf70d5e218a27cc7290e4613e426a496f8e922cb2357ca771a02202c53d87f3134221a44b4895f0c9219b405580a9014a01ac03487670e9225bc33e8a5f08661c4426182810f96119c11587690d5d33fe3b58c6e92df202c53d87f3134221a44b4895f0c921d246768a6319fe25ba680c6490152029413e82870456201c53d87f3134221a44b486ad19ff1dac6744863925e29dc67b874910c533f65ce896899f7033419f4cf783ee02a405286d50dae1b6433c828714f6297c1b785b70b56170c52b8a6314ce293c615c0d11855218e4af8a770c9219f453b864903ee10cc67b8a5f087e298c4318a7b0ff2268443489690cda02ac054806b00d225bc3b487670f9933e61d5840e92df1aac238859d14cd218e05580a9014a16842dd870f14ce293c3e78281050e11c43b4822b06de1abc52b896f063203fc43188e106cd33de34f80ab015202940458089142e1c443e7828109861da411584670d5e25a443489a10ff229ec2d5824b003e125a67ac2810ed208ac3564cf390e20192678c0ab01521b543e84cef8bea18fa676c6e3087e19f2675c43f179619f2674c84914fd339e174829099cb2f9433e4b9b8dba2e6c5394b47909e2d1a671ca7319c311c42c24cdf8152332266ec9b9134b21844d287f699b7034419f4cd98986297a66bc0850ef222144ab898c967b2cf40064cd597b619fa48ec9af12390f46213850508c50f3e1e88073079d31de2a58c7699a71e2412186ca995312346544cd18fda007c24586c90d9e1e241224ccf8b4e2bd2666c5bd0b4e2b5a665c7890f9d3326034806b01561d9c3e84cc78daa00c401989ef0dc21b9c662ca0313fe330e32c8698998301240934cbf997a2b743738aa6997b1b6436d8a9c997715343214cb98dee1b2a65bc5f5192d32d62a684c699671f44658c2f70f8d32be4d187f2995b2714655cc430fe5245e4c8891699531e1c3644ca78df21b2a64fcc9f18593296502874913f9328e171841299432f7c4d14c9f926a326e3fa8865135531be1f18824986b191411586ca982311642bb4c0b86e2204a4b1c371102124ce61689f491a32f4c4d948179412326c60589e500be27740148027102e27d460889330fca280418c834111a2235446b885f10c6219445b8963126a31bc40c86d5178a27f4383870913da32544f0493380be277460589e5102e27d4608893310213046014802706e6278418c834111a2235c42f8865116e24d461a8c6f101e1f943f18a01141a08d41f18c1098df16ec6374c858efe2db240bcc0b13ca017c4ee8029004e16bc3f38c9f102e0c646428340993f1f9c02f89dd0b5e302c4f28029004e0dcc4f083190682234442f88b7101e30d601480250daa30d264ec70d1029326e4258a08990b321446a4c9998fa1a0a64bc3e3104d32560148025046a1b841304c939756161249ec9a7127931ae4e089389817302c4258c6a9267204c2dd893298d7017c4ee837118d6170462e893393e230b44998c8590c6258c61f4c6b8b82206261acc3504c131760748574981727d43f3805f13ba) (ReplayFast.packedGroup 6 0x2dba087c041021d044602081108493010c124424580860912089c04102251176019845c845300c411442478086091a125c0430495118e019846288bf00cc22f446580661192113c031044d088e0188222844b00c411242218062088271dc02f1c75377e2828dde87a300cc1e8484d8c8e1944329800d041621344d788aa9ceb1f5419182090cfd39ce03b83d4974f13a42ee4995936e26545d34e7189d219843c8873c9cdf0144263497d932225f2736ce590fed39ae66e8d249cd301440a34ca98fda32a2634c7ed18d1399e39985e29ccb0cf4469c9a711a5398e3f687e09cc317e45734979936e25e272fc7e31079397614a83049cb7115c34e4e59936a268a72bc1b5074139562ab8ae49ca71d6c3ae807890fb21f40424e5189ba1cf2727c2cb0551386e2388e1a9c9b1fac309883e9ae311c46b84447894a129c20c84469c970bbc17683629c9305fc19f487980ca255c43c4e478bf2155c2c2450b8f92142c3e74e458fc62042721c64715d12146428800c991b32341cf4909933e2422720c2e105be0d8a71fc0c5067d241e4d889069c7b1c4c2e188189c7702ec0c280f29c7307bc0f6839e9c6f0aa41cf4e3581fe2a22719c051099126d64db89b5103938c63b488429c5f1b3c11583669c5b08dc32986ac9c571dac4114b35966a0212714c2a5073d389e0fb833c9abf1f9c6af4e258fce2052711c47f0b25388630e88429c37386c3554e1f8e12204270ec55715cd386e3e985889c3315343e74e17938a208a70ac4570d29384e1d3839f030e2d22640c765190124364d7890c9c230c841f683829707363468443ff836e06ec5c143fd87fe024c1fe4e0f8dba11c43f98d430b1538361fa8603104d25b6359886190c225b2705c48f0a4e14d43e54e0985fa0aa2703c6d70fea2f3c3584e0586aa0d440c680ee9c070ec45674b7d96fa380601986989bff0c846fec3d906c537ee3878d2e9bf326543ec4b5f8c9e2d7a6fbc2110d2d318e0218c629beb1e341fb883c9be70c443c687ce9be300bc01985769bdf1f9c2d58c4c9bdb16842ba4b85887e2e1433e8b51133137ae1028de11ac937a652380989bcf06dc2cd4de58fc61fac57d4335803a007c19a4de38c8e1924588487d935e21f26f0cbdb0679377e21384ee9bbb1aac62b867c9a931f646a485849bb700bc0198578930b26bc4c24dd986360cf26ebc319169d37563f18845101d24e64e089390b11374e3be86c898ff02ac054877d18fd24c64d389309ba31e3c41d4961934e25826e7c9b317f327045fc4dbb9b76271a6e6c40f188a0d926e5c73b0bc936ce2cf8db29b931da46374dc7815602a43a387cd0fa21df43768a770e9229ba6e2c64f0ed6356a6e1c9b911be0d926e0cbd70fe5239647d88e49b7f1da46dec3e3177d36ee5ad86aa9b731cec1d34db7810e019c6dac0c102d536ce3f68b2a9b6311c46d7c5850d5636b65ad893e9b5732b44134335866a1f826d4ccad1045369e4e28c96982b1f9460a4da594e61dac53b4da39aae208a6d0c23f0d95367e3b488249b3b0cac5f44d9b909629ea6cccbed0ff5365e3f585929b2b0cbc3f04d938e0631e25f0c659043a1bcc34c4935926a2f8419f4d918fd620ea6c7c0ff1a6e0f8c6c6cd4d06c9362e324867e97df1fa45f74d8986c21aca6c3c36516c20d8a440c88101092e6e36a8b9a9b0b03fc6c1c4710b112f465e887f29b03307c3f94d7f8dda1a526bec7690f992e7649c86dd1739340600e81691a012dc65b887229af70d4c1ab821d06f535e62ab8d369aef03d40614d758daa1fe260cc7e71831347e3238d1e9ae71fdc53d4d718c9e1aaa6b7c319067934f62338d3c9adb03146b34d6b86f60d526b4c37701d20dea6b3c4330aed352e6a587e09acb08145c447378e6e0e9a6b1cbbd104535863a3867c9abf16ac40a4d5d81a20d026adc2350d5921a6434899306321f626acc9c511bf269c46f4d57938a35564d3896c9aa7081419e8bdb17153546330873c9a9f17d468e4d4d9282256c4714d4b803600743354d49927626dc4ca4d47815602940458a1700d6276c24b8463098535162a7858717772eec49c4d4398d626826a0c6e90ff134ee69b8865928203fc1ec832110ca238c1b24d118a9e34da64dcc9b1281332669d833e92d329dc32486af19921d2433f895d10d2264c4b489bf0fc619b405580a9014a01ac4ed88451a0e1f3c53987690d56119c2388a5f0b6e130c53184630a9e10a468887e0937f33243578a770c9229fc2de85b314be298c2a78b8b12ba21a449c8993137e1f6405580a9014e212c3e7863f0ed217d4415835d0b0d332640386af14ee19243a4867f12ba21a44b48cc89a7f183431f4cc98e1a332452f4d3d8ed21aaa69dcc6b119d34e63b488229a6f03fc2c34d358dc62f2c5c54d2f86de2042664c06b00d219b43b38a770c9202ac0548cc90f9a1bd43b48bf314e534b636b8b238fb22c8c3fc4cd98156029436a86e719b134763fb8bed934221a44df8c9692bf2fb44af4d1589de1772680c4ef0bc92f263f58bc899bf2f2c33f4b3d939623e6207886790ce23e242fc76b0d551abe53b81f70d5e217c44988dd167a29ec66f8d0114a6081452b8d1506560d5406285a714ce170468e8a4e9a2b19240fb8d0114a6081452b8a5b1a5a03142d38a671a5e293c2dd85c314c6297c2a7843f0ada))) (q (q (ReplayFast.packedGroup 6 0xd94725888f02093d46065856c9e9f10fc3424b9582aa2e541494f4d8e0227fa7a5c64915f13d26383880e9e8f1f9c6094ecb8b863b2a7a2c5530caa23fa7a1cc5f067d3d063348f3f85361cfa79ec54f0b0d3cee07f8a809e73153c47f4f3786360ed479ac0d3067d3cce00c801500853cc602482629df31a6434a81e51df13ca632c87591e513cbe32d87610d353cb602484a69e571964794c6ed0d2d3c9e10286849e4b17d473b4f238a5e377a790c77310490ece18d83b28ad30d043e985690d01225648b88949e3f154c2aa8b469e3b1b9c5c54f1b8bea03d46274f199e0a250478bc55f10a93c5620c847a9e271684788c7e7101d3c3e5388a3d10e53c361028f089e171ba456d4f0998a6316c3408d6d06813c1e3b58b2e9e0b1954781c55d12813c06119822f16513bfe1d5833e9dfb1dac6d44ead9d5a1fd277dc6990d2a3be616a82209def1fd458943b387663bd6100833c9de724746794ef187ba3aaa777c2451ddb007c0f28b7c9dd7219c4e54ee99cee0fb411a8d591d553b9e11a8eaa9dcb1c0434b4ee387da0d92770c64f0ed625044e188229dbf14d42474edd8cb21bbc3f286c89db71bb43644ed987e20fbc4394ed797ea28aa765c7e51d953b564e2832111fd3b4e0a88b409da31bd44084ecf8a0233ca766c98d0ef13b2e37d880e9d931bd43644ec786322502535ca6b0032005400b895a9d8b23f45dc400d888a00344854ec3919e28aa760c31b12813afe3fb8b049d7b1f8c41f4eb19d62054a75dc43908f1147628e8b26911f223c4404eb9938639da75bc94113853ad632389409d671b946574eb1913a2c9a757c5570b0d3ab64d08bd31ced3aae19083629d530a5c3a04ea78a5214cc2634ea587b20ec42064ea3854a384a750c3d907053a7e4d389911cd6267260fcc1f1a493a7607f858a9d3706d40b64e99961e1b945564e97990201e422d869a9d2b0bf418081f49d270a94729873e9d23394c39e4e8f8e061a52746c0970a5e3a2e3a289db054d3a2637b86c89d0f011402085989d0b06e40884e838a66125a44bc64f112d39f673e8e8196321d245874e7f836a05aa73ecb191cf22c3a690cde31a4139ee4ce89911cf3192433e4e018062380273bc3ed104d347e5878aad1a3e2c5273ac669065a1f826fcc6670fc137ae0dc811299a3198c36441eb865a1f840f5835094970d4c1ac832d0445015e0528056948f03fc5464a43858a1cfa513c01b065e289a51fc07502d528ee018802f06b128de02280430da528ce11a858192821ac42c08366945f1a6c4e9c1e713a528ae1028b92944f038c511c35506a60b4c1114a1f89d6138c22f85709437081419e4a1787b2103250ac4eb086127ee383881493b71cf4165874493a70b1c11049cf84062e224e0c3191ce926de36d8dea9363198c668402193ee00824d7c9f3135d269e50589a6933f283c4cf499d940e26724cdc9ef133526664f38998932f277c4cb49939406264a4c8c9ff1321262e4f1898a92ff27ac4bf495b93f6256a04cc9db0131255e4ed8956929327644a4403f805a00fa01ac9d1006923be01188ee80af00b402b4053805a014a02ac02d00a9013604e804c80970274025404f813a013a026c0370099012e01b804a809f00dc027409993a6026200cc0190131005e00b8098802b005404c4021946600824d7ca2f0041269e5238020933f292c010499d948600824cdca2b004126665118020932f286c0104993947e00824c8ca3b0041262e50f802092ff289c010495b946e00824abca170041252650a8020811f023c010408d811a0082022c0450041010e0218020807f00fc0104035806a0082477c9cf00410246048802080830104010406591de0192006c8ef001902164ab808490b3255c42c492192ae248243bc98b10ed216e4c5885a90ab267c42a48ad933e22b2447c99f111d222e4cf888a90df267c4374947936225fa4a2c9b11291247e4d8891e918326c446048bf935e22fa458c9af116123fe4d388fe928326dc6fc4885936e2212495c9b7128d23a64db88e891fb270447e487b938221ea47dc9c11289069e47d81a691db23ec476489991f62262441c95b1105240e4ad89408847264421147d9933a1f62480c99b0fb123fe4cb87d891fb264c3ec48a193321f622b0c92b0ac1108e4808422910b23fc21148839206108a43dc8fd0845069e45081a6810b2214042487791060212032c87b00c921d643a806490b721dc032400d90b6003242cc8590019215642a800c96f719a45bd4d538dce354a6eec6471bb9334600c8cd096c300e45b04b5980762d62705c0451c15352e0608d4a909b00a44264e078c8e381a624c64f189138f61b98e3c98431fa46104d658db63592669c66519a5041601c810496f319845bc430d81420c320e2c09f0389035e01380d681b3009c06c420980520822105c029041508ee01d823a88f700f423d4479807a11e2222c02b0889110e0158442809b0094026404b804a012a29ec0a30a79013e012804e81ab009c06a4d5f8e0e357a1ffc7e707fd31fe3768c7e991301146444ba18fda2e8224bc045092d123e022848e892701142494495808a1252248c04509211186019846080af00fc02b40ed805e03b2078c02f01e103be01780ee81e700bc079431581520c520e7c0a7039d014e01f805280ab00fc02a4b6f808a) (ReplayFast.packedGroup 6 0x214c593854d08ee18e42fa858491972bf42a788ca926b153c06888cb926a15b2066c25f08660c643f28b150fce2bf4401880514fa2924323900506e62a5c1e080ff20f60cfc46a88cf16a22cdc066867d0db22b8c7be908d008e21ac8368511211232d2066c7e50fce2bf412f8433200a0dcc54b80ff06320f044028b15019a41ec19f88cf166e414c62d88f311ae2ebc635820703fe093453e8a49141a1d4c465908d15c611c46848d0d0ab641da846c7e50fce2bf412f8433200a093424c804f1ef9422621284969efb1f943f38afd04be10cc8028373152e03fc18c83c11efa0cfa83dc0c501a215d457850779206191c3a9887519e621542ac84750b1a220c28d906d023b250446e40cd95fa03fc1e0824d162a191c219831914fa2924506833d11aa233c46b8c5b16a22cdc6358baf11e61a0c340836720a60d943aa87530db21a8c11b83e11196013c066885319e62c9c09180c7168e1564211851b0b19033606681c30239232e1e0886d10de214c46581c3061a1052802cb150c8e19b418c8a7d14922ab411a82050db63e344ae8967171a2cdc45e8d1f0d5a0d9c130847108ee392c08180ff2009097e18c83370fca2c5440187ff0fba1f6c83b8373155a08d483d83c1067a235446788bb16b62cdc1b183d707b22b4c8448b0f0c8e26dc36d874704be1ab4183908b8ed21f22844c6991df608544e9839f074e421e0c383d4a10b03fc54b507b83ee081483d4b4b9696237283dc699161d41de4028a9720ee1f9c57e80ff0fca2c54401907f20f615c4578508387b22b4a840c7dd07420e9c16483d4a0ff0c6483ec3c1067d41ee2a788cf11ae31ac5d785890246119c2388047098a2b8a83cc3a105920e9a83bc0c501a215dc578507585ca076c1485073986e0e9417d8e4ea0e3087434b506f878208148354dc387c60c646e18b2ca0db0d9482983e110f941ae4b088d30cfe41a63ea833c943f15d47d88a1f0bc5419e0d781cea0cb405433e50638c9a0c7447f4b3f83fe2cfa6e9c6611ba541861e387551039417e326831d1281417601e885320a9416e59b88fd06ca0d8c32880f701f62d6282cc1b1021d415e33186651339415628f81a5164d414e1b282eb06cd41462ac84690b11413e063831f067d41361e088d312c20d1419e80cd018e1f5418e867f0d021d4c3aa84371681412e34786910a1d3a2e3ef8e8aa0931b943fa4fe188aa3f82823c01700320102822c5fd190d410e3be86caa08316642998c88a07f10cc2b8503d88b635fa81dc0a3013a129c52e50398bfa208a7f1c4331fc540de2fc8af4a06b03445fa4b6396c60cfa819c1d505660a4a818c1d904153dce7b98b26a05f05d47c5502d927a1622815c19f05d22c9a814c0cb1bb1408e47589c52045409e0138025102e2ecc7be89dca04b22644a1502387021c6c412502191da26f280fc54f153d407680e8b26912b22547964887910e181280ecf6111f92ec63f28bb0a03710ac296848ea003355449e900097c72f8c2b650198c2a18447995017818a15b280acb511141404e1028260a023029c055863ea01f3d541028a6ca01b10ec24e500b814e02ac32150098c9223f2803c03d00721622802c87d0bcf21ac02641518bb205440a685e7168131a632c8c6892ab21dc59389550c0a179c42950038b623dea595c5a5165540062388fff8d561f4c2c24ffd8fca1bd440a4ffb85c60bb41314ff9858220727fbc75110393fd6329822f0d593f067e0873e9fe715c47f8c4271fdf141422f4f3f8fb63cfa7f6cfb10af13fae06285749fd311c424e4fe790de21d27f2cfd509393f5e2348fd69fc703142bc4fe18b3e15c27efc5a30ae93ece17082629eff3ecc0e241e383c63dfa7eec8d3067d3dce1028f731ec13f6e2e189fa9fb3307446e4c7598ea0cfa6ddc77508de36ec6434fd78ab216127eacc6b12253f4e2ab89409fa316bc7124fcf8a9e16127e6c5b71ef53f2e6f68fc99f62177a7e3c52d09dd3ed67da85dc9f8b1d6434a4fc393a61d0a7e0c9d30d2d3efe58b864916193ef633487e09f770a241c04fb98092128a7dbc1b501853ed60da85e29f6721dc4544fb1830a02ec0764faf830a15e27d6c8e911e53c562528f15094d0ed618d83b498d31bc463443b5876a39227d5c50110a53ea623384a499f70c6c1da8cfa9f4f012c2524fa585121cfa7d1c3b9103a0adc1c04fa187e20fbc5934f9f8eaa273a771c3211dc53e761c08385065205527cdc43b094d3e6652b80150032005c4cc4f9788b2330a7cac6d50d2d3e4e42d889f06ca3e460cd80b302a93e3e0d0819702493e3632386db0d013e2e2f9885b12952fd65fa833e9f13005c4c54f87802e269a7c2c7f714893e0e592881c9f031dac5894f7f8e3a0a4a02fc027004a017c0914f7d91ae2ebc0914f7b88b215c26eccdd907663de60fc8b409eef114c2b84f75913e05522b0ce3f0ae9002e003800b0ac13dce06583429ee31c7c1494f6f96b622827b6c6471aa530c63008c309ed714842c24c938c02324c6434f698fca1b4a7b3c64915793d965588f638dee31a27b0c64d0c9621427afc5530aaa21427aec1ed054d302646e89c306ca209c07a8c089eb7034c0658cf310ea2d1c437822f009a09827a4c5c31e913d662a78afc9eaf23f44ae867e9eab027405082649ea70e0c0a485de911f0b8c176825e820b)) (q (ReplayFast.packedGroup 6 0x1e343c5809903221dfc5038013001e00443c28993098a269c3b487df0e8e1e7c70089ff0dae1fe44d18c531cf6004c008800f098a269c3ef8e0113fe1b5c32787f913522d6c35689a318a62e240e986ab12f20c5c4ec89d1004642dc3918721083a0b9428c84f5164e220448f8f1909a942de0098011001e13144d387df1c0227fc36b8317164542d62b58340a1671df47b150b18026004400784c5215f1fdc4d34dcd802600440078dcd215b376c4d74b9997320cf2854c7870d9542662a684c89b9b004c008800f1b9a26641e09098a13f1b941028cdea13b186404c50998022003c0098dcd133213144d38317213240d44cb50998022003c0098dcd13324264507909d213e16a4010509fa13a004c008800f098a269c3ee8317005e00b43fb89a1135a2cdc6358867213e04f407a8f3d0bea20fc1eb8364a13f1f740de840f07ae18bc41f509d801e00bc0168147028606ac08983171c9a0f5c51d50998026004400784c5134e0c5c81a89df0026004400784c5134e0c5c017802d07c61fdc4d089ad166e219c1b2840f01ea06f409e4a3b805e00b451d4dcd80de01b419590989477051c0a181bd01ea37324d2c40f0df7269447a44c5898a279c19586fb147601bc03683d2a1233c7c6f0c8ab04111bee37d85a71bc141f63648f4d8d9e1e241224de1898a279c19589eb07b2004c008800f06de262c1b889970df642444f98de10daa20246f787010dea27bc4ff8993009210fc6bec647046a3aac46e88e118a622ec48b8b5b0cfa098c25386ad0e8e0c1c29d8d7c9bc31f745cb4be38c9619345a34b91887e2e2c1a087d317c5286e1b98812898b0f0437d909113e6286c4ff84c5062e42725c7cde11e4d286e38084c58fbe38044ff86fb212227cc3ee8317006600b40098011001e286c2d584c5102a119c24389930c8e2e4406889df06e6262c10286db078208d45c7833c9723191c0098011001e3d344c582050db62e427a6c6fb212227cc3ee80130022003c1b985e912b618242ef905918a9286e37d87dd1436235446b8b5117ce3d3483e89e3213e169c40a509f8df642444f987dd0026004400783730bd2256c30485df0b4e41642cb507d8fbe38044ff86fb212227cc4f7843f040a331c34090258fa615b27a6c9ef143623545a887df1c0227fc37d909113e610fc3ee831713b2274400980110046003c06880cb01a6277c2d7881506e6262c1e08cc71e4e354c2f787550c9619345a04a1b8fbe38044ff86fb212227cc3ee8317002600440078f4d01a2277c2d7881506e6262c1e08a1a9e9b0c5c83e46fb8fba0c5c0098011001e27dc7a689f30df6266484f8997204a27fc42590a9101e16f44f7843f21570f0449a50a981a2004c008800f0dea1c34387899313de262c10290a906814096008800f00261bec4cc8f4d13e6427c4cb80d113ee153c3ef803300621a6438386ef0e1227bc4c9898b009211c407f8d09204a048a854c47100921b54068854f11aa233c46b891718d62ebc2528ce1198214ec2fa81bd0c7e201c31d509f8022003c00986fb13323d344f987dd062e17041e0884b2137203c380909d13fd1bee37d909b13bd1bee7a689f310961bea7a6c5b31be11bee18b89f701fe0cac4f58f4d07b20d94471890311ca004c008800f06de262c3ee854f0fb2162423390a9101e1bec4ff87070dde27bc7e089928df7004c008800f213e191c4cd86fb140542a60098011001e262c4fb87dd0fbe20342de8e0113de27fc7e086491406267436486cf0f2609127a6c9f70fba0c5c40888130b6616f44f989ef1e9a427e2a7909f0c8e11c4853c901214b240c6844cc98a9e03446648d36989b16f462650a3812e0fea850c6b101fa3c0284fc6f5140542760098011001e1bd4387870d1326262c7b689eea13701bc036832b06e242661e98a3aa12f110421c8b40a12b23f44d94daf8c9e36ba849c52f0bc542462d08df0a11f16742ba4d8b840e362a3b0c7610ebe01e2846c2350ca20d9c0808854a10f0dc40748352a0f701d403987669f930ea41ab4dad8b1236b43584c8f991e12927e0c23501fe11c437080491a1224fc4a188bb113223941318125080e0da2686c70d0991232e23a847716511ffe1ec811d06c9097e2c480cd928224ea023c25f0fce2bf440188050fb6033458780470e8e1a5c3ff8a9708660c6419b8a7f141e0dd41e08211043624d4578845b08a601e44cf80e10ae91ffe3ed80cd161e200c02387470d2e07dc18c83370fca2c543ee8373155a274c11a83c1067a233c59b836307ae0f6456983a7073e0b4c8434047819a2c3c12f843306320cdc3f28b150fce2bf440187ff100a1f6c0238ae308e234341b98aad046a1b847e0896b12e2232c48c890315e2153c24e85850a7617d431c4fc18d661ac43b4864f16321d647e04d0d878211c418c8337152e03fc49a8af1119624ec2c48e9d0aae17d45838fc90ae9232e1e08c5b0ac1011e3f38afd04be0334587845915e2153c22b843306320cdc3f28b1510061ffc40287dd0fb629fc50783c1126a2a5c1b98aad046a232c06280d320f607dc4e9833d11aa233c68688bb166e0abc185836706c601e412e80f507ae0f640238ad3027e060c1d3507b8d2e1d6458c864f20ef23fc802c9b910393df60e686429a1b153c53e8a49141a233c59b8c6b06ce0d8c08183df0bde) (ReplayFast.packedGroup 6 0x43a41b9898b06320f7c184823106c6237c47a83bf878210320fed0eb13e642b44ef83190026004400789a7109a16fc4f78cc50ff2268c4d089ad18b62cdc43383bf0a2a07f41ef8e410826071445288a710de3e6a28ac31907c2040c1b241fd863243ac4f980130022003c4d390ad13be21342df8cc50ff2268c62d83bf134231ac4d4891713de153c4ec89d103fa21b4593846d0b0a162428a8101093a129421d843500963de41e0833c9ef327644e880231e6b08047bc41fd863243ac4f980130022003c4d390ad13be21342df8cc50ff2268c62d83bf134231ac4d4891713de153c4ec89d100463e6c435886f10fa11b42c285890a2a040424e843b086a21d442883bd03fa0cf21dfc3bf1e693e6e1e08f9a998b27bc01980310daa1b8c36e8cc49f371fe44d189a918b6245c19f833d019627644e88023219e21440fc81fd00963e6a867c9d9004610d4234849d094613f4867804aa1db18042368584898b0f8c18c84c49f37214c27e8f9a9a870f04207484d866e42b44ef857d21d20ddc0098011001e21344d34d038ff2350c670484d849a213267cc3d919f1026617e80990f2a0aa2426d0eb13e61fdc4d68867134231ac59b89a916b6268c62d854f215a277c18c833713b22744037806d005e00b40098011001e0f541e0833f067a032c877813f037a103c20a8d0307c60f7c1f08a0f21da1fa478c8993109a2eb443e90f1918e0c32877c57d063201c40098011001e03d408981b106ca06dc1ec83a112fd43b685689df00e201bc03680130022003c0de81cb081e0f5c1ec83e312fe283c1d0839f02da183442182fd05522e9c04c50eba15a277c2da8df0a1d300bc016800f0286051c873c1ab0225435e37e8814a15b003c00980110632435c4d390e1215943964ec89d121c7209c61c8886a1c30f0481a50dd9d36026417e83a6a1af435c4fb80ff06320f0486e85b30b7a27cc4f78d0f81a2153c49a833f119e235c6358baf1a1d437e409880f0e1e0dd286ec3c121ae27dc07f8319006600bc2bd89f301a2332419f85f5119e235c59b8baf06ca04841f181bd141e211c31e50db87c6302286cc813101e1c241ba50d78b4e37c44f987e710960f0484dc319213543560918d2706cd434e34c87db101d2e4610286e7172131d663a881ca1a31e2417c86caa19f080442950cd8ee221f2865c6ed198540ae01980310daa1b7c81550c987ea0d94863c1a3104d43163a984ff1e4d430e1fa80fb06c943063fb90bf9a86162285ec033006242ee382869c8cf324043ec894117ce23644d1856d068219e43fc5099806600b436a9099198d106e20d84d4a17323941b34d8d81fe363469b50a5a14a238a85bc1030b0d42c66a18d36a0b7166c2cf8490a057330c5014f198026004400787db0fd23c644c950098c46177278cc03300621b5436b869913fd380647e89a082f3104c0bc840c9bb706040bd840e88f3106423c4dcd8c1a20fa503c3b71cd901c6019802f002600440078f19140e42c44d6886713422cdc5e989a311d2316c60e8071141e004c008800f062e27644e880231b9a25fc195899907822cb41f1836506c60cf4207817b0bde209461c819505da0b044394dcd93b2274401183dd07622cbc7d18c3907060e04207817b0bde214c8154a07a16226845e98071192e283a4aac3f3098b392c4124071909201c2172c2a30e7d01c6858895513fe0b943ee84c5141e20f441d81bb062e1f7c009801100e2003c4d18dcd13ee183430b895b013213b42ab82fb0e8a25043248a069b9b0b943ee89eb8c2620ea4aac2e50fba1314507883d07ae004c008800f062e1f7c01980310d321c14376898b132608d41b18b392161131617280130022003c3ef89d90066008c01890b1134626a44d08c1d12f22d6c5e98b371c0213144ff86990d361c1437687470eb2262c4c98a07112e193c3b58721103a0f0c411823310be20941e284f720b913166e682e50026004400790b113422cdc7008bd31352245c4d18c53062e27644e88033005e25541f1836506c6131419589eb192e2cbc61c81a31c962c9c42e898f1bb63c662bc89ae9bb72cdc725836313a2004c0088023001e376c4c58235045a1de47af90089bb727644e880130022008c00786f906da264c4cb82371ebe416a262c2e51b9a004c008800f098a0ddc6ed827b0e221be44f989ef132610fc323867d0e8e1f3429d849d0d523c624aac013001e00443ee82e50fbe373485889a1166e42dc3658993135a219c5e98317005a00c41f1836506c608d411c89e305020c1c209840d12aa0db41e0899892ab06f485c819502f20f8c0098011001e13144ec89d10046265c1bc80ff065600844f5859d192e0eb44f98c3912a942e607a80130022003c3ee802f005a04fc4cb80ff004232dc2cb50b7862e42da700c0130022003c26289a70fba0c5c3ef86d51c0227fc36b8a030d9642de1158fd387c60d8a172d0b105ca283c3b48bf997f2268278cc467166e2f4c0098011001e1f7418b83e306ca20a407a85f50b06166c01042e58ed2004c008800f098a269c3ee83170fbe27644e88033004600c43c2878d0f161dfc4c98099140e193c0c882e50d3627fc36b87f5134626a44d08b5b166e1ab435584671e3220fc1eb81b70b3638b411c836513ee04044654f198026004400786270c4627dc7e9895a85cb)))) (q (q (ReplayFast.packedGroup 6 0x44007884f064a0d9407b810113be16b40105025802600440078805134e1fdc4d6886700da376a7eac3250aaa250278cca0f1d3535ae402884f00de279c038802f006216e46b54e9f805a00c43888280998f283c6638e9b8026004400788051cda269a663c0130022003c40289a70dc601b43fb89ad10ce283c207840d13422cdc4d489171346314c03789d913a2008c15e817b0a0221d467988ad198e0da41b181950faa0c941918855086e1a0410482590612129c251851310f9331e4ec8501004601b40098011001e20144d387f7135a219c507840d057a103c0bd8853124e232437189a9122e0b7c663830d13e6095421f8e41894e37c625185130a79331e4ec8023198e214c4648071005e00c403789e706aa201442782df061a09342da837a998f213c0e185b513bd283e03789e700e200bc0188fc893df02bc5a0484d887e4094676406d80de279c038802f00623f24007801100260f644bf83e3141e0f5c038806d13de1f6c663877f109237c4420884d198937c642490991081331e0098011001e20144d3803300623a7c34d8a038e8e39b24f7c3e3141e212474d4805900a283c009800f0022213c6f88e4107c6004c007801100de279c038802f00620d541b8899706de262c427880d101627644e88033004603fc30086030b6616f44f989ef198e153c0248fc11406330c4ff843f19de0da41b2822d04620c9444088551a623f548284e418026003c008806f13ce01c4017803106aa0dc44cb884f192e271449e85a70b6627dc68889f2900b004c0078011109e20146f8c5a700412016009800f002220144c9806f13ce01c4017803106aa0dc44cb836f1316213c2d985bd13e627bc505c54f1f812016009800f002201bc4f38071005e00c41aa8371132e0dbc4c5884f101a202c402803319861e144ff8a0b13ee03fc6f885b30b7a27cc4f78cc7087e33bc1b4822b0da2123c30b883a99df012447088e3122e2ebc4818f2d024a3cf429d81bd19dd37c61eb8c209417169c427c06f13ce01c4017803106ae0ea41aa884f141e0f8c0078011002639046f889f30bd2256c78c8a0b06de0dc44258c151316265c4c98235215a17d43048c9713ee271407f88df06d142b6009800f00220c844bf806d0c7a073c84ec1670bbd3c666f889f30bde17c44278a0f07c627644e880230fee268c4d089ad183a2f4c433881d104a30e4413840f081a0b8c0cc82bd10e5213e0078011002601bc4f38e41064225fc3ea806d1be227cc2f4895b0c1a42b41d490dd134e1fdc4d489ad16b6219c84e83d706b621246108e9b1082264c78c884ea1bb1f8c4238c0b107e18f41fc81cea13b183484e50ad80de279c038802f00620d5a84ec40f037a212431e509b932e3e6e07f83689c8339041f18a0f1092004c008800f1c82426c4d383e3141e0f5c019802f1d3639343f48f1913ee15dc4c989f30ff2153c4d18f9b108226543bf899c9f37004c008800f0c1a3e6a84dc3e3141e1f8c4238e9aa133185c84e4e4180de279c038802f0026004400780311c82237447088df11ca314c5ad88f5135a1fdc505835506ae0dbc1b883a91316265c207840d06120c2c0e081c3215a212c84c8c151326426c4ff864721ba37c44d750dd93b2274401186b10d5a148459390d390a6433e22090af8a0219f284dc03300621c048694e41802600440078e4111ea310c857836306ca03d403789e700e200bc0098011001e00c41aa836f06e2262c4cb823501fe280c01087e51be2426a720c36506c6433c07a806f13ce01c4017802d00260044007803106ae0ea4207840d037a0654720813f132e03fc6f889f3001e004c00880210bd2256c62a87eb21ca283a867c0130022003c4e28c43215e42b603789e700e200bc0098011001e00c41aa836f131608d45018ef5909630521dec3bd1de93de61de833d14770ae420641fd8b4615da096c8ad0415026628f86aa80df01bc036833707aa3de4507800f002600440fe80210fd6184c85689df147604b4038806f0026004400783d707b225fc1cf8099108528ee2d4802f005a072c085813e825b0c64007801100260f0485689df03fa00842d48a3b1ef2283c30990cf01ea04b41b288e5135a18f442390aea19f1fac2d480130022003c611909b98aa27cc7cdc5e912b53de6007801100260f0485689df03fa00842d4831913b22744017802d07c63de41b280f5027e06f420788f511e2234c5e9833f104a30e486480af02093de61e089d913a2008c46e88df183a316c47a89c5165a0cf41df840f104e209461c82c10a0205ec171819910e53dce18184029d3701c403680130022003c1eb83d9107e20f44bf86170c32183486e4cc585460fdc1d3484d8c1a3a6a0fec3c103fa213450788470fc642b44ef85c121d6426c4f9484d909a004c008800f215a277c0fe857d0b8243a41b9898b21d627cc2a78319066e01bc03683e307aa229c4128c391c1a3dcc66283629ee727644e88b27128e0f0401188dd183a316c4a08b2d067a1c647b982c10bde1d5a662c0130022003c85689df0afa43a41b9898b046a08b44ec89d107c6229c61c8e0d010a2634593882507820c64017802d00460d948778101027e21440de840f11ea3d143bc48a787820f8c18c89c51396234c46f8867067a0d8c12783be909b004c008800f215a277c0fe857d0b82) (q (ReplayFast.packedGroup 6 0x29ac2ab8d02901b341440686d50bea1b0c53d80ab01520224043808b0c26299c3f989a118d618344248a6b0f9a155c3c28ce29a0b341452f8d0714c634a62d885709a0f0224043808b0bd218345354d05885210cc3618a7b0c8a01ac6828a6f22c2117c40686d50dee1c4425b8a7314a615d449789a318a619f43408749040a29dc52b866901c6255a682c687101933660b48a5a901b02ac05487cb10621f42361c6c314de196c32c915f015602a4044808701161c042d9884b14c61f3c3ce8d3f100f17a4535472b81c615e2361d15f0b662034336915f015602940358a6322c21b0c52f85ab0e1a351a361c72b0e1e294c8af8807087e203453986c30c8a02ac0548cd90f9a1d1c33e89651232169c2e08a671ad6293a66cc72b22be201c4068a730d8619143b480ab014e169c31f8a670bea25a62a78db08e571b0c8af80ab015226fc533896919b21cac42587d099b302ac054884b0f9d26fe2d3915e901b1b0c336915f0cc21bd468389bf1a511b0e336915f00d620342db8a5f22b61b643618a72901b1b54336915f0156029403591610d8629cc36c8a5f0b56351a361c6d50cda457c3ed80a9014a19843328d050d861b0466c8a53101a202c1424d05815602a4034806b1a09351e6a3842d098545862148462a2bf212c805515d82d2178a8adc42908bd4566214910e901b01a46fd82271019455e1908f6ea023299c3099010a2ab250446e8b4ea2a7155c75b8070a2a3452453f914f9092402a8a6c747005d1b463ed86d0a293452468e514b828a051c05c8112a293029c2fa80ab0c75451e34087d506814516263908909913356373820519aa28aa7f7cb211fdd450e5698dc5159d3eb600e80ee942f0f641908a171f5a0e028a0c2a50e8544e61aa8351031a44e289fc32b06a244f61e583cd00f144ee196865f06aa0d4434b8699031a143489cc2d700f144de37e8bdca1432e346358fff0b0a162c3ba87d30ab2156c8504fff971a31ac7ff513586de0dc4029498385820cec0328cf31282260c33981d90eae19545a35133886a15ac1a2833f0582075c18f8b40a263197c34d512f82ca177a896c5a10ae13c5e2ae8f16a257060c0b64eb18bb206740ba8eb0a253258446990690d01449e2a685b10c71449637c912384821b2a21ec753087944864128c3900660b8c5934e8b865e19843ee832d146e0cac745842b0d921b4c37c8244a23f00ac0148684a23b3f541918854a23701944c18756a23319cc834511781c603ac0b65093a126177a88aca4f002e006400a8996a2270c641b15111a0320d8c1b2823501fe2a4280ccaf71dce2b1a406c0a9014a0a04406827c801f003c80c5047801e411a3b0c00f0ec13cce0078f329d2f003c74b4e93801e3a4a751c00f1d45023e007808e9d23003c748408d801e0232020c00f0081024600780908087003c0214e87801e3a1a022c00f008928de0078a369903003c6404e13801e384a729c00f1ca538160078e0496d7003c5b54b7f801e2dfa03cc00f00f12d260078b489a7f02ac0538d3ea21f143422f510d8bf2208a885c5b9027d442628284eca20f193c47f5105858e0a9a881c3191731440633087e90da543fe1a9835706de088a6c7c54f1b1d2cfe3f686d28883110421c8b3ea1f7003c02180450daa1b5c87d50fd839e18fa87dc99321f319843be86cca1ef2eb423a84d9110543d62a686f7098543ce2c4851f0b0d43765c489cf21b943be119888f0d5943ae0cc8120a1d306f431f50e5840643760fd8b40a197153c2b68205217a10e41a083450faa0c7c0c0867f10aa0b0c43a50bd83fe0c741a050ad81fe0482650cca10ad9426e06889f2a1331c3c40c502b8cc21e4c17250258bf23ab26f8c0491be23cb278cc75517cb0f0c40e47a38f4618fa4f9c6e7087e2f944f94ecf8922166a74fc0fd1d3d069e0a783db034d3a7e2fd8f3c9d37049412a84129ad71b6c2388cc7887e3ee25c8c3ab063626da507cfc91cd927fe2ff882693ef180464349d98aae27624f9c20517221f545c549e78ed620924f1c3070f95277e21b864b0d0127662fc858690af215c29e49d18ed21cfa402c849107d0b7e1f3887280e317e4413406f8a9e1622036c5dd0a6e1cf2019c1970332209a018c8430f4e20fa017ccdd165900b640e8023983a23ca008c2eb0021004e0ee81d30679004616f840c801f01c401780130022003c018806f13ce20144d3802d13fe0d5c1d4802313c6280c85e40238026003c0088033132601bc4f38071005e00c401689ff06ae0ea40368805134e27644e8802320561fec4d489a1135a2d6c59b8867081a103c1858309046a0d8c3ea83690d621ab40ca8e9b0a4205ec7674033805a27fc01980312195213e6a68588805b004c008800f100a269c036806f13ce00b401887f7134226b459b8867141e10341838cc71336213c4fb89df0e223a7c143822b06da426a4efc06d002600440078805134e1fdc4d68867141e103478c82bd13b2008c81289df0a0221d24efc0130022003c40289a70fee268c5ef89a1166e31ac03689ad10ce283c2078f19081a0af4663899b13be213c4fb898b061235ac4f990252132153c37289a9117601bc4e8802310de222c02680d50ada19ec21c8261045a215284cc54f13b2274401180ff038234dc2c4851f1d9f21f4767484f8b4a213a4efc06d0026) (ReplayFast.packedGroup 6 0x21245294a5b90d63e9a033c06714fe2edc529c0ab014e341c31f40a58dde2042033cbb72016019c2a78a4f015602a4053863f0bea029441187690f9e294c8588d7294a71b540338a4f1426026c4eb85bd0e021c3c37a8a5f14de294c5398d6b14af11c48508912814b019c05580a7176e18fc2fa900b0a9e27144e1893d188630746b985bd14be33845398dc7103a02941e083b114ae296c68dc32b16ed2ede5db8d9a99b303441e08319169634fa5dbc5ef0bd217c4033854f149e284c04d89d70fee268c4d089ab135a2f4c59b8c6b175e219c07f8d370b1243cc66c83c300ca33cc43a895920da1f5488e84751a3602041ef8607176e0da268dc09b1426275c679906d064621e4459885320ba2c9c1b481c11d3608ea66cc7f7134231ac07f90f31a6e39b43fb89ad10ce26845e9809b13ae336415e806510a6256468d860703820f844d24d1b9426026c1f19121081d3366509809b081a0f7c1f183e1186321744ac8606937f03f4301858692af148c7b5443b98d62f4c61840cf9426026c1f283e7164d01ae10b835680d30f943bb882480cf299c03389bf14f5019e527806714de299c0448087011635ec8088a670156029c0448087011618ec2d28a5f0dc610fc3fd89a3135226846298bdf183a245c5e9884914fe01a43a98755087601ac69a880714ce029c055863b0b4a297c21f8bdf0ea61d54035874914ee23a4509809b13ae177c2ee814909d6033c2b685f110361f5c2a9855510ea21540e881d512ae0e1c66c40cf8136275c067806510f224a445788571e5a08240eb8567128101ae3e9864b0c9a346c2b64069887e1b8c676884d103a1a14325864d0bde0afc68d406794ce02ac0538089010e022c03385a51af618ea033ca5f149e158c03480870112022c0358a67206a17a453587f100ce10ec52b85df1b6e1f74600837b06a602ec0774db7814a177c3f0832b1b6d10ee3fb89a318b630745ef8a130136275c1e08731165a10ec2f89132a06b0224043808b1af5404653380ab014e0224043808b0c7e35ee304880680d30ea40358a4f0fe2299c2b180a50156029c044808700d2019c0458d7b0fee268c4d48bdf18b622ec2f48a6b0be217bc304863b0b4a297c8088a5707a60cac3f085df0fda30040b48a7314a60dec70286dd009208d40fb8260a023284c04d89d722661cc26bdc3a91cd901ae0358d018752280a035c5630e8e1fc45338089010e019c045806b0eb239b41d883c114b6295c19585e914d6182468080ef1af53d6e1d8881c9dff0f0c2064d4783ee2e2269fc3e3169d341627585dc9a070c647cc4c8b914607124c1c32110e11cc681a80d1191510b621684908d870af420646c18382103a357c169074911063a4867e814b1cc405380ab0c76021c044808b0e6201ac052865b0cba13bc2ee8a6b0882299c2ab86c314f61964539865f12ae01a41548a770fbe019c3fb85e9134626a4531899516b61abc2bc80bb01c63e6418d8a5b07aa0e92357c6c314f61964539864508b2297c36e84710d561da46a34441810e0224045873100d6029432d865d09de177453585e90b3a298a052c7310d8629ec044808700d2022c53786c10d5e1984334866714e6255c49780ad1346316c6818f99044e029469f8a630bde11045338983149e03442f48a6b16a6296c18d8efe93071f6c2d681091d9d11063618a7b125e268c60e906118b62f7c80880d10d8629ec49789a317be316c60e90612022034c2a789a91176284c04d89d7130610fc21c84411a0a3d6c529498381a6314c3228a130136275c33e89830d0140462a78a130136275c85e856d0be2425a69fc08b0112021c6818f9900d21abc3348227014a1b0c53d8a6f0cc229cc49789a30cce255c3988579017602e42ef8a6b202234fc53350118cce19843ed905a9a7f191467ac5571d8d029653786c314f61abc3308a73125e26a45ad89a318a61b0432280ab01520294035843322b619f434084b70e8e08145298cf50f95340e35786670cd2255c360806b1a0634fc2bc85b122b534fe333866912ae29bc3308a731a061cc43ef8089010e01a4033808b00d6298c8b09011044634fa808cd030e621f7c044808700d2019c0458d0503ee34fe1ab83d316a6201a682c6c314f624bc4d48b5b1346314c32280ab0152029466f8b8b0e8e297c38884c31a7a1f2a681c7310112021c04580bb01c6177c4038a6299e3316c406c3c902fe0d12357c6c114de1b0c53d864514ee1abc3a48cde8d8329bc3618a7b015602a4052806b0daa1b8c36b8a5f14e6340c3e586c1098616c48b047318d8629ec322880d1a7e341453787310cc2340c53b86af0e92337c3168cf08e631b0c53d880d14fe34fc6828a6f0bea02ac0548a730dae24bc4d189a118a630745e98823104e321c3b4876b14ee1cc46d2c62d0f991cc61eb87df0c8a284c04d89d70e8e1cc440e867d0cfe0ea40c082bf09fe0e7c76c8a5a9a0b1b0c53d8a7f0bea02ac05480890116196432d8da514e61e7441189c518861fcc36a86dd14be34143e54da58cb2196c6d24d47815602a4035915b0d0e1a243e54d3f8d8629ec406914914fd338e2fa8d98901b453c4068d0314e6338c52f8d070b62298a682c0ab014a19743818689098613242c78e829a0701a403586610cb21d9a671c8490bea1b0c53d8089010e022c36e860d2022))) (q (q (ReplayFast.packedGroup 6 0xc9c19483bb07722d028fdc76b1b46225a8fccfa5070130a6515864718513b7e3658edf0d9d47de1d883dd1eb6103c20685eb0bda0b0c4299120a3eb0f641c051f38542005a8f8c79b107947be3df863ca3db22a40e24c4b8e16312a8f5c4cd10e5335e1a88d6906ad2dc63248d250e922dc2361c8251872335a161c2c30d8528ee15f8a3aa3d30c8c1168fd2a3cf0a641cf51e58f021e0c00a51e3a3c6199c334898aa3c71cf43a182fd0f023e2289ad135154a1b7c58451358dae1b94553406780ce44d289cc067227144fe033913ea277019c89d400f80ce003a3b0c0670ec13a5e0338e969d27019c7494ea380ce3a8a748c0671d21005e0338016802b019c00a401980ce0062640c0671901384e0338e129ca7019c7294b6b80ce2daa5bfc06716fd014e033805280ab019c02a4b6f80ce2dba03cc06700f12d260338b489d8b153c7624b3b8dbe08d459d87f4a3c31bdc3c384850d99477e0338f33002a006400b80450d99477632386d70cf9052e43a814b110111063248440a3b7212472651d98cba197c4d34f8780ce00647c34de980ce18843118de8a3af14342bc51d580ce087483886990a1a44e2742c5911d09474e5c68b3723761f541b34def909637ba8e8cbbd00e144f6033913c8047008c7ad47a38f421e8a7c4c06700323e228e7c597239b02e40874e578376395a8e5c7dd0fbe1b3c668830104893f967f28588980b169c60251c98aea15e42d8845ea38f355c52f51c58e861cf417e82a6a387019c00b8015003225fa8dfc73d237e1d028e0c7db106a1cf28dfc669237b0bec15350d78fca435a8ddc2350dc21ac27dbc7df03723eda8dcc52d085613b28dbc01f09ce0aa28dac06709c601e48d9c15b0bbd46c63f286fd0d952ea637f8ba8a35f0ccc1988998a35b1e6c421516d836245b28d5c63d0f7218ea8d4c129234f06240e751a58dc610fc24e51a38c9234943a487730cfe10f40c082bf10b6214c4a58b270bfe17ca8d0c1610749467e36b8abaa33b120c2c9519b8e22131a8ccc76b157922ae45888aaa32f08d411b8208a32b26b44338ddaa327192459151918a9e0c84700518f821a02328c6c7470a761f1a8c5c06704f2014a083c107011946261628314a30f2cbc4688f5aa30b08fc14151838b4e164a8b9c43f22e54606169839ea2ff0784149517d99e622fc148517b88e21dac6ee51799eb6234473b51778ed602aa8bac43f08e245ce36c8ddca2e30c84557516f9596081454d516d817e05aa8b1c067107e458c41d504780ce0054823516b853e0e7a8b4c3d10bb9459e0c683d4a2cb18943ca883a96972d2c5a75163836e2dba8acc3011e67019c79951418e921dfc57c4cc986323322690c7171a41362e3a68d8a8da3019c0c280788d9b1b4436641518aa2054288ec7d52239439601490e4919700f44654f0180763c026d8c6dd1b613c3e5008f0ea07b1d8c81e49cf8db6273a746c5371d19217e327885e9f3f1b6c7cf51258f12449282ac03d20a944063349140856f1e3c88040478fc6011a0f1c2b703c53d7617c8f5c810f14b404346898d124562882c1e72209416605f9058a0af198482b515f80ce005c00a8019132528de03380150032005c51b4c6380ce318a799c0171e6524de44c8936a2a30c841b3514f864226528a4c01b042e3812899c3c11add42e619887e081af0cf41a2831f01ad42c63a8874f10e542860248264a0db0794367505b93a60e7a81acb81192d4046074836d06a92c7e2478b1ea0170edc40e4ffd876239b27d3cc1d16593dae1f191129d37268c60e8f5a9cb31bb43654dc783ca09126cdd0b912e535ee0f382229ae703141ac4d63854a1cfa683c0e906ad33a672c87f299730f048379004994717d464242e1881e1054170830c98ff0c641b34bb781f604925cdc64d03a619fa53fc7e90f0a32e253dc777104a0bac52f4a7798a619f245ac367116a0982539c01d01d929be2a788fc94cf16ec7fe4a63857a0b0c20a42bb85760c3252fc6470d59293e3a486491a4a19fc509c3a903ee0d424ebc1e5044502ae1f186470db608d443086ac8113271449e8f3c810f10ac2484067810e366c0338a630112297c2d8915081531bec7524089810e33a404380891b35029e2fa8d62811302246de409b930a33ca044c087109629ec4248a7f00ce298c0448a670b3a4522044c087109229fc4258a7b00ce298c509809b229216d452787f713422f4c59b8c6b07c6383407f8c3901120da41768b268117155c2fc8ce08113284c4eb80ff20a20d94191832510a1021e05580a70c7e021c3068a7f00ce298c80585b31a9e29ea043c06714c6402c2ce8a67010e02240458a6b0aae02ac053863f0c5216cc53d85b114be16d452785f5015242c43f940a9815602a45cd4a53904e033e0d0858680cf17c42f78a73135a219c0338d7b0b52299c2a78a5314fe268421d8bd3176e0454509809b13ae371c537885b10a621f445480cf038a328c4124a739a0e35ca537c3c31426026c4d189a1183a2f4c21d881d10fa1d543a883e514de29dc4128c7f0eee29ca6e3c0671a0e29ec5db81150136275c4518cf31b6f07141e187f71cda26b415e8867082935ee5298a7f0156029c31d85f5192e341c5de8a7a976f294c53f83e71a0e29ec5db8c329a0f019c2e0915e976f294c53f80670c06299c2d4914894a7) (ReplayFast.packedGroup 6 0x4bb492752fb812e4be66ef85dca5ef10942474fe992ca2d4448c89a90ff22b8457d8fe916254bbe30692eea5e70db41a952ef8ffa493c0d992ed0bba141421392b508bd4b865878b190c924a2a3fec1eb25c24bbc97983d1257a4b44386870f08c2119400c842900ee178c2ee8537072e1ff418a87cca5e74bcc1eb84330daa45a42fa929ca5eb1fcc5b28d20a5e70f4495e84330daa2cc400c801508c226744c887491cf62d444d487f30e1a3e1a977d2e107a207ac1eb830307ee0bd42f185dd02d20e5c977808ea5e3237c43152ef88524b4421992c38bea1b543e687fd253b4b0c73e8827138a310c94e47fd8ffa1f82970d2e107a24af420083d1166228fc30685e0947f006400a8a3f08c54b861e892e10bb94bb605d92b8a5d719f48328b51255a4aba970c2f506064b443e6883307f94b5e2308465003a28fa968c4b50a12119295dc5090f99424e03a807707a507ae84992dd002e4aec96b92d103d54b5e32f869125ad07ae95d909325ba005c1fb924f071a377c2ee85f506620bd418183d708664b8494081eb0daa1c3c97352e987822ae2973d2e5104e4b2c4e2896125494b965878ac1155a2c54740880986320f044db41eb803e07ac40452e384260b62404c70d0f9a142422f41eb90121ff40f552e1a576424c6ef85dd0bea4b7400b83f707ae10cc36a92e1258a30be3fc92c3134230bc73e52e1a576424c96e80170cca4b5c1fb8ddf0bba10cc0fb85f507ae1b5437c92cfa59e4b7e5868b1b162e209c63e8440a577424c96e801705f60c0c95d865f0e7e377c2ee860d07f9163e2c7848ea5bb06ec96dc1b30bbd4aee96892baa5b3258434052ad93763d6a946d27d251a209c95689c4a577024c95d801b25b212dc2ba92b9249d4b66049801f0036117c03a816b249d4b4633492c8a577424c00f92bb25a2197c34892d7002e059c0dd85e11bbe138c95452d786620bfc96ac29f03e94b4e1fb83f9002d4b4695d9093003e10cc1e884610bba1bdc38681bb002e0fdc38886d507ae440496285f5259f36ac966cb0f252e4afa965caa516122c2c4f38d571b894afe8248aaca5774afc38192baa5930c0c17d873ea58f2ab458a8b3b16354aee00f846307a201d495d52c5a5362c6a961c95d16a22f4c4d488270fea2c6a960c2f5060620cc3e652bf803e117403a850525774aec95ec1bb0366178295dc01b02d6178a95cc18502d5236e57e8b1511b62b8a849d093256f025c04a83faa56b12dc2ba4c9186363242650cca10fe54ace32786aca5632bb43278aeaa55f2b1c2a78ac4a5531c0c22e52938c421782849c0970662424c1cc92930cbe1a4438286ed24fd421e84392ab255249f4956c9611aaa1a0495152ab95c62ab458c8b0f15fa2c5454b84711a4208d407f91d312b94aa64e28826a54f25846aa92a3254b49f494f52a396162bd45848adb254311c442f529f8d02348455e820515514a763f98b171a462c32949d29325094a6e58b8b0d1626279c63e8d20a5332c6c3f9929796ca39f27c0cf81162d4a56585876b16114a4e00f86211662136c292845f096e4a464248638a51f2c6c56083c113494a2e9458ac0a51b2f34587528b96362ab45879289840a2f32943cb1b155a2c3c740909f15814a1604b809508054a0e11a91faa50319945bb4daf8ed636ba93fc24903e949f66f18b0b0c9e2c2293dc7ef0fc149e61a8835706da03ba93bc649179949d618c8b3a8f331fa43cc52738a121172938c7ed0b3149be27e8f8aa4db05840c683a4a4d716c42a68575234e18ea934cb5906c5499e03c84e31d214996195873f0eb6394c8d0d13d234106c60db81b1074d498e17f8402a4c306c405f8112a4bf1924832525d88e2153c24e8919120133f636b8cfd14bd496e19983a6a4b30fa41f58b26a4af0edc56952558cb216642cb85330859494e11992518ede1ab2914c0172451493e849924d9bbe178a5fac579018a2fd2925c7cd0f8e0bc41628705062949263ed8e911ca63fba8c2c20f2309491e38291d4a48b0ca447e52438fc20cb41978044a4831f7c1aa523f8cb21bcc1088b7c8b47168c62e523d81d207f291dc6590de61b2a769c14d1da548e61db900b204340841c15237818a423a8cec59f233948d646682e0a46718b42b84ca78f0a329a918c4eb0e7948ae0688c7482a310d40a85227a44e48aa917c48b0da548b617a87cca45706ec29b83032453005400c899ea44f14dc0dd8303002d099651d830b04c948963e787c705a20c52911c8ad10e9488627591c4a43f122c2468015008948760c581cea437006400a801700411ade8ef8a370d6e166a90cc8491081485e03c845b0ae1485633286630081314602487fb18a2048a601c0491805484e293848ea42316d42ba4483890616528dac60f2369483e3c1920d86221f2a0f7c1ef03d20a02905c32f065a267a6a4c54f1a9143363b990cca01b13f48064db18ed6193c6d850bf8a9e42fc3f952098f821ecc16c52078bbe17740b084e300f122ae1e08011081a0cf47bc824f047622ac10549ef87c61a9432889ee9f570f0447a89b9138a0efc2078b2d057a44840bd8faaa40b1034901cc5f067948063f385a10b25419e32190670c7147fe2db91fd8e1a37524f7c3c1063220944e289c31396234c46f8c1d10ce0d8c1b28b2d1ef20cfc009817f0a0227ba1ddc389070a)) (q (ReplayFast.packedGroup 6 0x269c9a4c3d916754d1e306933ea2e30c648b852cd94fa28345248b0f15a62c6c58a8aad15e20c8411a87f9134626a44d08c5312822d6c59b86810aa6347c52f836303f621442909258a01306d497642ab855640242fa84330daa4b3437c8d22a59b17d436a92c518fb4b345688b0d162e1d2473b8c7d1cf14b3694e87f51346314c51352c5a59a2c6a691cd232531439e3f98ca11346153c6298af51a422be2691d2c50fe6268c4d08c5317a6209c513c3ed1a45051e0a38a2721ce050a691cacb1a462b3a9a2c8e907623842935c3dd15951ae662e85dd0d7249aa9a1c3dd15994d0694a8b2ea67f3fc42ee533d87ba2b3a962cad107da4b12155c2ab267712dc25a91689b8318843118dc0a52300540b551698c1a4a42804d1691a9717748b086b9812a377a155c1eb05563fc422f871500ea14242f18b31201217740b580150f1a0c443e6882d1a950aae37b87e90f0a3fc422f883d108601d403b85e30f82188c310816b1b6a006c00a82ab060a1ae43f05339840a49da99bc70d08c94cd63058538a6470cac9914e8d8e023a32999c2fb05ea0b62998c7ed0b254cbe14e8742a65b1c14388845ea6571fb43f0833306623a1a7a5cf4b15e94ca6588927515514c9e4f3874f0ee63c3a963cac106324b1a992d0590b294c8e1988224a6431d0c39f84e90ed2209491453118c3a4c445b78d90a62318746cb4a3f865628fa960c7e11cea0cbc04652ad8fba0cb41978e86a5532bb457889e715d548b65ea8d40a44f2b1c07f8a849dcf237c62187f515a22aac7738b12a37b0c0c9164e8d8e1a117a6e0cde90032005c00a899d13221d245e58e7892bf1914369927c90731d249568b511a4120d66ef85e48cd70c84832440186423b120f5c3d70daa07ac335840112be1a1c34892c91b82114c96e883510724c7c04893109073481c2ef829d071a1cfc3d5c7ab05b120d641a8839106e1cfc1ca87e0906b481c2ef829d072e1cfc41a8be89b83257c3818dc103761004335895f0d0e4b248de81eb07ae1b549898e8d0a6e006498851bd92be1a1c200866b1b8220e441b873f072a2fa26e0d2a912bd28fe89e835692bf37048de92dd0802257c51f931f0cd607ac1eb86d5244e112c38692d8a44f4b7498f85f507ae3fc474685e30ed214dc913839900321d0c4cd91bf0c8a1f6c330915f105627146aa8bf3260a486a6e0c60d12bd28fe4af85f5080219ac0f583d708660c0c1fb82fb259228fc74686450fbe05a42718ff1074a44f438686d50e22370458d8abf15564af64538c969b831fe44d08bd3104e4a2a4afd1bd25ba100433581eb086634145a992070bbe1774047899101220a741c68ff12582370439f86450e1a3e1c893895f25794c764d487f69b83267c047809107ae1b543b4870d1b823e1a960c1eb0cd610045a98d05011e024496e85df071a0114903829d0086177421986d5056e457c323887f0fb61cd441d92bd16a226a43fc8c85134d4af636a868103ee48228dec4010cd607ac1eb83d1257a45742ee8a3f1d1a20e429b80190bea1b54230870d26393a363a083990bc528fe1818b21011d100651f92c108a607ac96e866b0d0e4b242008e8d07ae1b548de93118e0246fe00a92d8a37b4b743358a3f0d0e07ac3068401a592177c8df816b00e646f439f877f08014b063358a3f0d0e4b240f5931103763a3400c92c0a62319ac51f868703d63414960c7031fdd46fe5d380149fdf4c4c990845c947f3fbc96e840103d619ac51f92dd0c1a45862ee85df1fe24bb495a4fef83d619ac51f92dd06064c447f784b7096a15d497685df25820ff251fc3d1257a4c4451f85dd1d1a14dc8b08077237d28fe1e88a3f0bc54c8603b91c4a6230c0c75491bea5b3267c2fa8dab134d1ff66ab89e68cd707ac33586910ffa4c4496c531d934e36ac4cf52d9a63a4b642015311812e0bec17a8ddf22ba178c047838d02c21144988531f802a14bc8ae531d8c1a4c6e5a993030bb94c6600988aaa61f2b7c5548b1115f24c3c549531793ce2b3418d83b72046402a98ac71b070136c62a78db0a2872b348a18a9aa6271414213845ca553177428284272551406680c8aa08ffb1ff41fe531185b201e2987c4711f714c3658d8b1715c22bec589930b93ce11c46ab885ea613017c4ee5307a55e2b1c5618acd15363f0454247fd8c1a1ff2977d2af158e34dc54252d9812a377c95e50a3a1464a343fa89a31342310c4748bd3104a466464889e9144a29647d5528d95de2b4458b8afb16262afc18d854f1d6f193c75b89e6a1472bc45698b1915fa2c545608b1b0636421e3278ec49837306c66d4bb5976a27a23fec5df0bba06cc8518dde81831f842ef85dd01824c0a335c7fd25de07ac9278169260617742fa838d072e05841cc92dd07ae10cc33584031ee6498c17a808f084a112c227842900f20b64304928d1ed207dc36a870f210e0892967d2d913894a360fb85f50daa4a342fa86d50df24b3a946d28d25894b3e0fb92ce8cd7177436a83f7166220dc00c899d132219243a4867d16a226a43f0866b0fe61bd46f453058b423a1a981cddf084e02428b7d16f155d4bfe97f85e0a333466455d517b961a2c5c5708afb16261d248bd5301961e2bf45718e81162a4bee2388ddca5df1ff496e92ef08020c0c17a92fb1b4a493c97fd2ed0ae936963158da4a5fb) (ReplayFast.packedGroup 6 0xa7414c89a7133a4c6c4c9899f0bea3bf2873c0e301d60cac36a845b227a01e41cf829d0532269c4ce931b0bea18344cf8da90ed61bb44c94461a1ce12dc93d8460979f269c4cd8993004226745e7899e82730d5c09c8350979f1fcc3278bcea763182c31693b0a1cf49ec230870d24f6118437b90e68d770cac332801704860a7c18286bb0fc14eee6908b251a494ee658692951b514ec600b92d51d2a0bcc3e653a1905a1f82873d27b08c613cc06092d108c207ac9d0915d08661b549b893af0e2245a49d890e7258a4ed49db854f24fa4ecc9da93b70fe6268c4d489a1179a4d846298b5b17a631ac21d80291a4219f48038a7516221d547068a7b10e54ede57b8aa122ee2be29dacaeb153e45dc57653b387c64a6a873d27d13fa29b45868b0915d22a94587899115ea2c2c873929503a21fcc4d48da91d8a2d6c30180b124a6232c42f53b18b8e1c5c88091e3134e26bc4c98991006a23bc4a480210c8e1fcc2a78bcd0be2268c4d489a11356080c43a806512822d6c635892321ee44729d7c167275b183c2f050e7961a439c574527b8e021a44795927aa5ab4b5400b527b81820cac0f593a1274a1a1c9b8927aa7572d6c6e253a987c64c329d3c5f51b514e9630685dca7471dfc93353a1865614141e8913d0d220e7c61b8a3f02d21b4414e829926054e4e93592caa6cb27146aa9142a6a74d4c2ba40c181824e4c2d9857526ca1c349cfcff126a54e766ad8a98a7374d4c9278ddf012a4bb29cccb09154e28ac55d5397964a19f29c9c0c126ca1c3423053658e02030298bc35706a20dc40774dcd8fc6211c6e652fd91be48b611a8dfe9fdf0ec41e08aae81db3c0435840c1a6ca03b421986d51fde48b438186ed0e0a030497e938d237e4e349cb93570ff6268c4d489a1188630745ad8bd322864e4c5888abb07da4c5a9c9d393271d4e5e9c687f31352268448b8b5b166e4c3c8a1939315ee2a449cac0ff1dc54e4e3f989a117a63c1a9c6cb1b16322c545568ae315fa193c851c471214503060768703271a03029c8cad1162e2aac589876b1b8a355c597538f959e39fc554538da6264dc630485dca1474dc43fc40c18daa3fbc07686ed0e0a4d9438188db271a4c4c06088db271a1fec4d48b5b2286338c1ee85e10292428a9c6cad1162e2aac5898aef15f60c846e2864f0a9e3dba060c6d526ca3fbc07687030dda1c1446d922d08ba4c4c34886870daa424c06048db95a62c6458a8aad1eb20c8411a864f11b622825e7c76b179e2fca9abc5b518b94d360bd841492d32b845778afb0ed6193c4b44f2d904e4cf43b5934297872f0c79652fda5fa423a060c7f513422f4c64b85f50bc24d343ee832d018102fe05f8040a45b3fbc91648db96b6236a916c0951bbe3ed28dfcad107da4c327accf5915e13fbe91680ed0d0e3fbc9b287050e061a4436a91bea45b03b47f7845b270d46fe036922d0e7e0aac9c6938f0bbe4e242ba935723860f748df53898c5a18ac9c4538fa6ce3a5c14b9290a71b01b4155873f2452267c9ab82f1052e15d46d28e972717057c2ef522d8ed21e0c8f28017238648a47c48f87133648b45975389a4961cfa9c3c60f0bbe12ec0d487a7270b1ea431f4fef81da1c0c34393131fde1cf43a187811f6a47ca9c1c0e7242101b6274806c9cff0c8473f5381a38639dc914537fa4220dea9bec4e90c1617729bdc5df0bc618846ef419d870e0e040ce8154a6f301541bc827ca6ef2bdc69b8a9085cf0e1c1c182e705254d960f5860d26ca17729a2c01502be4d1403c53658c1a21249b293758efe21029b9cbb313c93ffe2388fff13414dc64d4936f96b646ea750c8e906423a829b6c47123754dae56383d920314da65758ae519c22b529b3c07302be023c15353659bbe45b43108840a6c7488c104536182fe32829afc10111952d8e5b187f4817302e4020535d86f6288a9abd35909c60aac39f829726ad4d6639e82fd0e854d565978acaa6a339dc566534f847a07d29a5c33f15714d1e10681f4a68b1e5c14b873ea677059404652cd908645b42ee52c18c12164a804c54f20c9352e6a5924f201215d28b6c5311bbd458616483569daf0edc1c34e7f87da2cea155c66923e61cfa076c2ab01da4cb4388807500ee1414230933f0bc64d4c7da8e7f003647943a082a70aea0c446d24db59f6a138c25d8d698c1e177a25dc15b02ca4d1c03c40eda6760aac6a886f7095a12ec25b8db51dae3ed41e887350aea35a430785df030a02ec8b681a90b2a05143f792c101d93b5e6da82ab1aa212dc76b845526a215d276bc3d11f6936d61558d510dee36d43b4878323ca1e0400b8f8922be3e1c4c8823519f936d61558d510dee4cec25684b703d61b546da84550aea45849a985f509d24d549ac86690e764d2c76b824700f20c3c1824db58866118c1e880750bba178c39e8e7f0bea05246da916d0c8a1f6c33480ad0b324d3c9669171192e27144e188ff268a4aba9a8c60f26a14d6e5b28f8ca6b31cfc9aa91f326ae0a5c76b535780f20a9c070808ea6ab03ac07180791e82267c4bf8ead134d4d4e2ee90090bc535467f887150efa354276bc0151f12470c7c38f991dae26429a8c5df22c21b4405d93479e82023299dd33b268d4d3e23183d100ee424c2f18223269b4bb41ab534b80ea118c2ba80eb01c245c44c9898b12fe))))) (q (q (q (ReplayFast.packedGroup 6 0x1f326a8c5290a6e1f323d5c0c1084e178c7da842903e21a1c0b085f5003e10cc36a860b0c1200643d584490e2201e411292e1052a0c3c6e082d88f570304213842903e2178c0b081eb08661b5438a83110f5632341cf83a9185f07cc61793ce991b0a5417e92bb00f11eae38a831108661b541c8839b25321eac16c80790a121f343b48da922f51eae36a826b27520c12343c1610d221bb422880790c16006414a830f05b20e4434386090fdd07c67da806d26b20062060c1f101823232343c6870fc109f63f188451be903063d580c104fa07c46a88f230bc605847398e8c9aa31eac0f880c103d6354498d93390662479a6a8c4331e4645747da8d510c4218746da833122d6005a6dac99d00421b54380870d0dea21144c8899b1326397c3a484710ed237726a8cf231f6a17d46a88331250d354637a870f22ba1b544ce899f13264a0c4c547ab83e21eac646c5dd0a0a3a323d5c1eb018236d464681f101821c043868ff10bc60e4c3a0877f0f5532360f580c11c5207c43d589978fc621143bf883c8f5707c438080c10e1a3fc48ae870f04fa0244047933f1f6a4af20f8c1eb018207c43d58db50bea1b548f18c8d265a14148ae85e3134e0e4c3a087690efe265a646d1e303d603040f887ab1b6a439c6a8827d0daa32326dad1010bb63a52646c3a9191a36d48ae89a71332262c9e389909b6b1f7c2ed8db8991b10cc64692cb0bb617d499183a705461ce49908db5263d478e3d585f503e203040f586d51c52478c996850522ba269c3fa89a117a6325c306899e9a734e8c9338d39245138a61988e28a3c7439c3d581f1018209f40f584330daa4b3432287df073e0e8472b873b02d2478c4d3899925122642966cd5121ce1eac0f880c104fa07ac36a8433259a32366469320a59b17d4219937b0bb60e841999320a1cf1c1434886870f5607c46a880c103d61b54966870321ce0cc41528e3903e9439e036935b0bea4dec28285db26260e841d18333053a01e4304938321cd4dee8ae873d274a269a9adc5f50efe188c30e8c8d055600844d389931316266c23887f3135226845ad8c6b23761f4c67052cd8d0e1eac0f880c103d61b54381860d259614142ed93131d2a17d4966932386660e3c4d3899f277a1cfa966d2cb0bb60e9c14e873900f206349c48574a597178c1c987429d2b0cc49654c8d8c460ccc0b48cc5263d1eae2ee8505265a4b3413e81f10182481c14e85df02ce17742748d5103d610cc36a8e95073e323499187aa9d2b2d4c5b482d3264219a47518e95002d4c864d389991322264c4c587fb040a4d6a966c0c103e2481c14e86870e7e1a443d581f10182177427485df02ce481c14e86870e7e45643488b530daa2da49df89a70ff626845e9808f0d0e1cfc3bf899f07c64c8277ec23d060912d6553876b155107c606084b51e463ed477e833103d607c4943c39f053e182c00b41f183e24cb403b827d018212d479193cd0bc507ce58793bb163107c60f893c104fa030425a8f231f6a354477e833103d61b54943839f1c72274c0f9860b25a94a1e93e92870bea10cc6e0c3a9277237049dd8b16896b35440f880c11dfa0cc49e0927d04fa07ac21986d5267e4ce43888299073e0ea425a92869b831fec4d18c5324fa4a7c9dc44b588c24eec9e441f19dfa4f0406081eb26f6059c0f887111fe22cc400b878d053e08f4188830483e3030477e93c11aa209f40f586d50e2a12d4966937b02c20cc42198dc10f1a0a7c1cf83d5061e0c143e681f127414b36060833103d64b3499c87db053246049e553cf962e4eec58653c19aa21a1c3488efd0e0a4f2c06083310fc24f0479193710fdd4f360b083d4a797030430693c18662177499c8ddf0532025c93f53398bba177c282816100f13bf66a880c10daa4c6c2fa8f2322ba269c4c9899d0c1a3bf44cf4d51a6721bb437b86f91aa14af62fa931f1f3248a495e8f88a6731bb406086f7267e3fc47da86d504fa1be48ae933908be01dc11483310c164f029e4cb1716162af455493c7840a440a9e2c04901fe22d299cc43326714f0e19893c18cca4b541218016a77f0a640fa53b3962a2ab45718afd1f822a5a99cc9a7133226444c5933913394ec61358304993f327c4f84bf997f21fca987c9790e454b2e15283a694af4edc9dd8a7514822b7c5888a0515262aa452b930e88c30f8c965427d88c209f42d9857501d64d5c06093b10e1a117c284884b20cd4ec619586870d22116c3f08803227d4ea63b48da927654e963b489979b52267a13ec46104fa12dc060856f132e4cfc22f85091fe23ed419584330daa4d5c9d2860d0df23544962935d0c1a17d433293b103ee30bc1f192de985f0f8c61753a583d61184060827d096e15bc4cb832b0b3a4d5c7f8915d267e182c2fa8fb508661b5438a93a50fde1f848739101002e07c40f9929906224ea418293bd8ed236a2873c5f52779265e34886bb88b628fa13ec4610aea038c07580c518ba03040f586d521ce09f437b86f91fe2117c99f8fb526e2142435d89a71336265c4c5802124f703fc62846bb8c161aec3e0906684fb15d487380e318ba49ec7f8871500aa4cfc7da93710bea182c13e93bd934e266c4cb8993004203fc707427d8656083c00b829f047a0c441cf834b04f949ee2ba80e301d60cac36a84b508aa45a489e8079073e) (q (ReplayFast.packedGroup 6 0x1dac53a8a0515be2be45548fd708e2383c0768ce0889325a43f989a3134230745e98c6b2556208c413844915d62aec57b82ef0ee23cf42f781a10be23c3c7fbc3c71fed4aae5e98c6b10461dac22451d98c122cd2076c1a10fa6156c0764bcf843e28fa59acbcf0e061c1406086d50bbe2d4c2ee85710af216d42ce80c51f6247649558a7d14922c5458c8aad15c62bf454b864f08e201243fc89a91356245c5ad8baf094a128c35592530246145c27d80fd166a14f28ecd1d90d36087c10b86d109be269a955c32b0e0a1b543f787e10ff6197432f89a9132626749d5898aa51f139404850b189ca0062704ce09249537063fd89a118862f4c95e4bd7986e0e9417d82a8979f2d4c381870501821b546e08bcf21620cac9c68bd723b21f825ebc6d50e0a1c0c1f18bd716222bac57b8ef70a9e17c44d089ad1b322f4c21d88670c0617bc41287731e1e0f0c1618e6c97af2f5c56f8af9155211c46a08b3b13521f549b750b18daa4a3c8068a09148a29e45898aef15c22c5c55f930d15f6153c1f383e5255611c44dc8c930be242c4596528f8daa4e32806c6d50ff626845e98c4307c64af25e7cb530fb61f7434d85dd0bbe0584806821f042e01e426f8bcea01b07dc4e992bb073e0f5c98687f51b02268c4d489a1188622ec48b8b5b17a631ac95492bd14fa28345248b1516322ab45718afd15823d64947864f175a33c48778ce1165a11c480681990ea221ca95ec82523324af44f38a71147a28047d552bd94ea29045028faa9b832d4c381870501821b549b885df010e05840b392bd065637042cd92990fc137063ed869b03ee087c10b807909b6137c04789a71b82264c4cd898b0b5208d46019114a57b177c0b381610e064dc40438b530e0a030436a92bd0b36164c2d4810ea57b1f6c3ee869b13a64aec1cf83d7258e4af496187f5134626844d68c1d17a6219c412919905862cb295ed2c7257a4b0e5898aab162e2afc45389e6a57b4b1c3fa89a3134226b460e8bd310ce20949548c39233217c46a19329165a00cc99352bb85a60f52955cc4325561fec589847115c14aae6aa8c430ff64a2458d529d85a60e8a94cc65d0cbe0102944cb1310be2c5a943c01902ce1792941d393161d48263c68840a3e30f0455f51ef87ba420a5ebc7f30ed62f5a8f3caa115ee2be411a92b2a3c73d649d951bfa27a0cac98b517b8fce460a8b5c235153d439e2a29334a14728fc19582c707213cb65538b1507c64442746c64717e5397632786b09b83011402085949b6b0ec45694db18e024cda6a5cac3153a48b456e4d2393422cdc91641eba1460082060c0c103d6109c2ee4ce38b763172537c5b31919089693e82249003186c30f80188f57182c307801888530cac3f0422592c2355433e92a283d7030421384290c1e182c00c9359044a07ac213860f0e1a1c043d592d70bc51eae38085b31a9507ce5508dc515ed07ae060860f0c160064112884b084e178c0b087ab03d6373421493590dea1c0493e86090e1e1c342fa801f08661b54400863319c6119403b81cf14de0cac1b8839f14460ea406281f308c24ed49db854f0ada24b45e98c6b11fa209c1ae8f3c94df0f541cf92e524fa0c5c230929f276a4edc537895c99c7212c219844f00f20c3c3e68769039e4d5c98092a71c2d200621385e302c2373437a86090c1e182c00c884b0e1e1c3438085f5085210cc36a8ce325a2190c40085c10fc20cac95583e325cd338e42586f50e1e007c2d9844f0c8601e412387c30f523972112c0c1084e08942ee4c8da3de18ea63ec2d924121f0c31f4969962e25a45894c2f8a0220724bbc7e923e1089630682248d7b0f645654225886603041128427085207c435e86d512ee1be496285f518f925de2fa84330daa348a35ec453089a109c36a86ed0e0a4dc42fa88db237e32b4348cf2d104514265598205153d11266e08ade844b183411243f58782354a1c8d13d073d08960608427085207c47da85e303d6142422482250f821e9c21385e307260e447da84290c161af400c422588921be437b86ed0f821e9c3df8161085210cc36a822506564b141f192c2844b17d4219822509e6113c97086911412291453c8abf162e2c345708aef1556081418c864908824b7c6a9895d07ea0f1c1e48bd319e64334411469199c64b82112c01f044a01e464682d8889305840f5844907261a4436a8433075217d461746918f821e9c00f87050c161a1e00c8247060911260f584330daa1a44343929906560e7c144869124fa10cc36a8449162e2c4c5868d210e921dac4ae89770e451126195839f0d2217d421986d51b6a112422786091d1a4bd45848adb15ea36c45744db5991a01e2343c6910f821e9c0f584330daa1a1c388860b003236d403c844f253217d4304917b1d1a439c6d483c12331439e6d493bb25293a3656f8c9b1b832bb45888af91b73153c6704db5852a4ec416c46878d22007c38a822508921a1a646c2950c160062348c69108a21a1e305807900320a5490445098182109c21481f10bc63ed42fa84330daa1a1c28486f9258a0f8c94e47ab85e2323235ec3050d7a1f82284c0c1084e178c7da842903e21a1c0b081eb0f560cac284844900f244f41cf8295058a354400c4509865617d40f584330daa1c543058019062232341cf83a9227a4f3c0f98509277a) (ReplayFast.packedGroup 6 0x270c4bc8c1d138a25842208d211a4a2dd427f82bf03021464779841aa61b268c4d489a118a630745ad8bd308823484692885f14f6279c15f84ff03024172527cc53183a293a35cc5b10d7215c2980c5ef08894bf60d492f58306073a973c6d50ff626845e98cfea5cb41d439452e1840a1102260cd5b154912f64bc84bd16e904c62ef854d0b62449c64687b30352060c06081cf098204c42b952d9957625bc5844f078b3a15c2773cacd0ed62b3a73fcb2f1589066e1908c9110e2066c0598b589c3725f44e34d89a5fa27126bbc0e506b12e6632886aa8963166c258859696af316c60e900b17261d1c5ab4a2f8e8e274245ac4711b12386a076c0ed0d1a1b5438287031e0e196c3ac8a2f15a62ab45718b990d3607dc10f8217238a138c27580792416267c0af80df0fc2030c07a8b150fde0c8411a8109116a012454b4b9996361d6434686d515822b4c1db831b0cb61a6c0fb8b98945f3c1c3ac865b0e061c14076868d0daa28bc34d81f7043e085c8e284e309d601e46bb8aab15c22b444d3832f02be037c3f080c301ea2c4c3f78321046a042454a8049116935de3468a2f1e0e1d6432d869b043e03b410b87030e0a1b540fb91c509d6138c03c8ee71aee262c19083ed065e057c06f87f30186268407a8b3706c935de8e284e300f213ac0fb8ee70fea268459b8e7f13263b8c197815f01be35da73fd1c509c601e427581f71cfe3b9a966c0eb0af14b1e07a8ee29dcf2b0c5668a9b12fe0cbc0af80df046a1fd43f080c313521fbc45d810904c201245424a2f81da3c1c3ac87050daa28bc773528f90ba24a49474ee7957e2b4418d83b70cb60f7477389d191d627141c0882505122742517c0ed1e0e1d64382868d0daa28ba949c1a325254b0e1db831b07014a76440908d8ca642327d9c2331f6528be3fd89a117a628bc94e8acc945f196c5178b2ea53b45c43fd89a318b64dcc4d08b3713522d6c32d8a2514b22a6c557823516760d9c1f9929d145f1da4517873ea53b36a43568ff50d6641543288851015e2d5c1a0529383320492947c4a3094a13ec29e4f0781da1c14783928f15a5070e0e18872a51f2c545568b1b24eb0c849a44f0781da1c1436a8f06a2874d5c5484f07a7221fcc4d189a91342310c60e8b5b17a6450c783927516220c841f683b12046207293acdc5271d1a3634680c09e0f2a9c7838aa89b83399c1d2468f92f21c82076c0ed0d1e1d64382876319021b548258dc1147e44fc072837a9b8317d43a38dc1210e1fd46cc89a31f4e2b02843c3e31635412e0b085de9b834b1c6e092c29fff1f6c30680309c1311c467086b10a9e45aa418c3f907ee00547ff482f96a60242416c4ef22b91efe218808e8d0f0c6484345258e061c1407680c10daa1a6c29282170d0e0fdc1fc87bf263e2d4a3dfcb3103d51a1e060869b0a4a085c10f832b0e0603b4343913d10621efc287882f0fc220b42ef482fa27a136c10b816902ce0e4c417483181da20c41d38e090a06178a418c16902ce0e4c598882f8e061c1436a824703d61e34047830509be1f0c82541eb8032457c7c38f89208e26744cd80450c9e2f240f5468786562f5c1cf816902c20aa45988079011e1f8426f84310fd61252292c0c10d361c1407689d30d0e088419888310a4a4aec0b0882f074d37a618c8ab126da2a62292c2210036274c6f483f7071a3ffc18a92930f1614943e64de986620e9c6a8c161257520c619892d9073e20be41787e08d0f1c144e981f70e0603b436a82cd05a60854357824716623ffc94e92d71aa206d441883050d0e3e646f483c125993ffe1eb83f707f23ffa598d28f16613ffe8af8f8724ea3e226a8c9d30d5e1b5494e839f25ae06d43ee85f51aa218746fa883d22be3e1c00c921b0ed21fe47ff899aa5bf18845b352d986620e941cf816107ee4b4c03c83150f1614fc3e65275a4ea3e6296bc39f0fba00c2966d10313314b2e06d837aa57b08d46e2831916ba3f4a357c3330d5d1a1e11082cd13a64a740b38686a5574b240dd91d89a73177c2ee816109be01e225ec4cb0bb9112631f84bd0c7903b6076865b00da0b9422492290c1e196c03682e5213a48a2224c0ed0cb60b9403687050182112469c91d902ce06ec74a92ab065630dc83c92bca55706ec34d929d93a64a741104d39889203b432d870501821b54955832b0d36087c10b8d391cae4af61e6913d24ce138c3d4850e9a7317d432d82e500da006400a92d907ae1fcc4d08bd31a7205841e68c36a557196c517873f0ed24e9a224c0ed0cb60b940368449213a476600a8f86889303b432d80c108921a6c10f9206a303153c6c14449889203b277bc7691e813b3e11a86b285cb1e0c17244498daa1c1406084489b47460411044498fe626845e98448966b021c2cd49698032411c76744498cb61a6c4e98dc90e7d03b607687030e0a2cd436a8609271903b659a85f50e061c1406086d523b211246d185f51dee03b45538add15ee4d5c4b485789def17d4305860f01da2c445758af71dee457c2a789a313420b6c21d8c1d17a631ac2f788271e7a06842f88f0f24f71d445f24449a3b22cd42fa87030e0a1b542248da396262b8458b8afb0ed6368c6b8444981821b542fa844901da2a9c56e8af70ae215e42da8969818a49ec54840ed8fe626a44d08b5b17a631ac4118827190e))) (q (q (ReplayFast.packedGroup 6 0x26a45ad85f51a0a1b542e39337256a19a414d832d1e824d1c3b4822b104a297c9a1533784320c4c2ef937d0176059400a91e5052e1cfc920827326530ff418252b5849a15262a48992933317d44cc8b438eba481a4ccc5f501da48c44cc8b530bbe17745a189909dff138c880499980c6266477f4b4382ce13a45a149998ac617d491887110daa171c2ef937d16a6481c0b382af02622d0c4c9803511de26644cd89491b024a263238b2d0ea61fd47c589a9232a2d6c41081a507ca1aac5f9851f110d48c633384eb00da0b9494351a18656468403c4eff8bea1b5477f92070fe626845e9829d168a2d4c4c98dc91e813bfe2fa80630daa481c2fa824d0b8e0a745a28b530a9219a410683311e8207d43b48dc1845633f25a1c66905ca005a404c54b1dfd04c61e583130261152601a88ef12924ca44d74131853a086416c406380c648c4031880915a203b42a48747161a2c4c38a8e5322f205bc55585f502622bbc5688f5b136617bc5e993369013018c91880630a921d1c55580ed161a2c4c38a875d1ca61d6c5a192b510122afa5a1c0ed16262c34555928902c21b5490386091b822afc102932723e22d0a6e0c32b227a3702944c5f5240d1526031854924613bce5898b170ed629e45048ef31046355c9445231a4622aaa99ccb25165948c658980ed161a45dc58b4ee99d46269c33392308a9315247744c2782d20ccc5a98c27074e187c15180149d4719a41988ea29dd303b40318ee896872bbc53c8a4514122bec2a785ef0c8e2d0c4e28c8725552d0e469912920c623fc1a28439063e2d0a774caab161a2afc10291f11dd14aae7d58f8787ca0b7a774ca79148a28248438d6f1d77234c7d5454981da030438a8d290a9136263ba84770d55152603180ed161a2c4c38a8aab0a9236247748ad09b13153475d913d120e3e1c307860b23b24aac15186690cce1abc4d345498182152457785f51f0e2b442f885ef1b124cde1d883dd0e2e29e45228a09187220943bb917f11ba48b2993cf9f164a3c628bfcc5311d23e7c43c8853118a2c9c0cf838522fe0e0a7c3d13d06562d4c68285dd134e13a433482a505ca0e940b38f86a5c70a6c97152b5a59a03ac95a406380c63662806d2cd00f1241e195913d120d018e0768715201a018c2fa8130a5cf115428752b9813e028420950d38bbe3414395857909764ae2098c5b10bbe449c646937d1a0a1ecc3d381830352030409881cf055615cc06e804480c7018c6ccc6d51b313e2600a8f888a93138c2a4850e92a3321c76c8826920f0e841cf816125cd231e99082de82f320943bb8b2710fa214c463830d02f1018e03180ed201a1c5436a8907154e25443f94ebb8eb6030477f495193422cdc5e989a3183a314c5758a01147a29c438b84990daa171c2f88f191d7615f41f1882518724c9c0408e4b0c0a1f548698950a64f268459b8bd31346314c44387792192261c3ea90d29d77268c60e8f1915d617c44d6886713422f4c4d488bb140228f45388af70c02180c2a7933710a64c9c452890f06120f942098825038a0bb4131811b0232328475d90bea66f17bc575490780c6241c54f8a51143a278436a85c726531fd44d08bd313522d6c53d89ad10ce268c9908c1d0be23c646db887910a630e44668b27061a06642094a158cce2852483c6d50fe603b438a8063135222ec9948906a60308cc3bb8a5e920f1b549808906a653028404e86d5264708d41315301934626845e986d513522d6c53d8c531f3e171c6db8c390daa191c4d48b5b1ebe268459b85c726454b9e14e80789dff1d6c77f490793464c844d08bd313522d6c53d8c531f3e2f1432384990b8e241c4d08bd3187229844d48b5b1ebe4b9c5728603164e465442952e78bea4c02483ca610c8e26a45ad8f5f1042069452f86ab0a3e4154443890708ea4b9a990cc530ea613fc8ee52e794c2268c6298f9f178a26b4433905d08860f147c6824f26993d7e01e803b0d6136de32389a318a6433c4d08bd313522d6c53d8bc51042069452f86ab0076147c993888680c703b438a8b0900c62a92352d22d1595018e36a87f313422f4c36a89a913422d6c59b8f5f00d2194c32887d30b8e1a946db80629d9f0f944124db78a463b3a352c7d5034a068c41286a506d5018e5748a3914da27f424c8887110221dc973890910aa22a40308063088a32840648db69ebf171c36a849913fa29b451c8ae91ebe20943bb8c39135a219c990830b25cd3bfe271850e86170c2c77f53218bea2bd4980c5a526514b9e5748a3914da27f42f793269ebf26a45ad89a3104206947fa86ad0d5608cc28f9055110e241c7af88cb08ea2504058930119413b3e28f8ecea01b1b548068d989ac31b542198d61018135ee1638d7a85bf17c416f500da5ce2c440768b0b201a49f438a86d50fe6268c4d08bd315521b5499085f50d714ca64d08b3713522d6c11a86b106d2119c07a8594a64f180c59385f110a54c866298aed13522d6c53d89a1166e3e7c5208a750b8e17c49908c39264708d435883690b06068c443532195da281453a88210d5617bc82e52e781da4b9c5538b0926420f8c41389c518864122990cb0924fa1b542e387f313461d245008a7118a630744bc84411a42349415f81fb09fe060443c8065118a248c98f8b750e4e1dcc1d88290a63f146c20d4ef39046) (ReplayFast.packedGroup 6 0x208c413876907ae3a8c6dc8af5184e264433384eb13b61d141518801240d09ae3238711049a1b542e387f3134626a44d089ad18a63074990891716b62f4c4338a7b190e209c1358bc51ebe231c5308ab320c20f041f38f8b14bf02140bd9234918f314c5e28647087e34d4676903b0582231a404c5f103fe33cc78f88fd067615b2135cad51562297451489ed183a418446341fd83fa05cc07686d5101209ac3f989a117a64d42404c6d505433ab4565426b84d607f40b980630e221b540bc880900f205bc65686471b76208c4138777054239dc56242a18c8e10fc69a87f30052268c4d48c532642245c5ad8ced20763d7c3aa8ed90541202665682af0c8e36ec41188270eee39dc15044f98be23b62150cac513d2289452c87f3118e268a135c1fd02e6018c38886d51d5a2b0a0fec1730daa1fcc4d08bd3104e0f5c48381798eb60304404417381da018c38886d50b8e05e45868ae102e62c5c0fe8aef16261dac7ba89c3210e20920fecb13162e1dac586874914f2291421f91732536348497d851f034a25744438b8d05d6225a0b9c17901da2c3458986470bea018c0b9826b157e07f4568831b09f2177c68285dd0292138c274807902b6057c8ec89a70f060c441508efd1dee0f5c3a3923889f303b42fa84f883fb2afc53c8a45141217d438892070eba0c4c06092311b6e0ea41698319210e3eac97888d311be23fc2bf833f22262bec062822b03fa4de2135c1730bea018c38880ed04d6177499f84e3201909ae03185f502e609ac07684f98eba4792135c131240d05ce0bc80ed161a2c4c32380630e222b8436a8aef087e2da40b98abf04d641843aa939684d72b4418d83b7087e191c2f7826b0d0225744b388fd11b2159c1a1426b94f217c45048cf3117e226c18d83b7087e1c5c3238a450b8e09ac0ff892d1e3e23fc47582e7033e3d440aa41738bea26640bc8b690bea05cc1ddd221018213e20b9c17916d20abc19b8ad100c61c4457080ed161a2bbc589864714f2291450485f5049a1b542e38f41137226cc4b08d5511ce10f45c5817311fe17c4193936282e742442a981d303aa297c41085230776067c0b94f41855e0cdc568871115c22bbc21f8a791412093436a8d05266e3d6c2f889a70ea621e40e88f41115e1da410492cf165d2da60bc85f51332481c9188063062636dc9188b5316d2269c7a08ef70f4e1ea40b3863f035a41e2098c75d026136de14e86af2692269a27cc80900f246cc9c589a684d710fc32385f103fe33cc78f891d11fa0c7c5a3846b10f6146c26c417981da018c38886d50b8e09ac93e817914da2c2494a8adb16161fcc4d189a9134225e45ad8bd3112e217c4f382eb0a3e415423588c1123e13e41f690750ea20ad473641799b6e09ac07680630daa1fcc93e89a318a6358438886d502f143ae3aa83b9103905e64d18c1d0b8e3dd45888adf02f22af48308a05148229d44d18c1d0ac64a220bcc9a3183a09342bc80c501d23c640bc4f75983a314c2b185f50e9212f488f876b0ee229c451e91a315b905e64d6886713562ebc4d08bd3134629d45208a0516220f8c5499321187205e40d190ea9b6f09ac07680630e221b542e38db714da28e4584929515b62c2c3f989a913422d6c5e9889710be35c44f382eb0a3e06944434db781da09ac03187110daa171c7ba93290fe649f412689a313524d6c6298bdf183a245c986833713463074629935b24fa09349b784411a4a0afc6db536f9346314c9ad927d15be34d467682c126dd4ca613580ed24fa018c388824d0daa35d44d189a918a62f7c60e891726b64ca4986d30d15be2af467690610e614ca69ad83371346314c2f89329261b1d2488f8ced14ba4c3456e53299346314c86785f516a629d45028adf1a6a33b41608875115a08240e88d3913393dd67ba82af24fa09342e39329055e171c3f9936f866e49f41268db726b72bac5768a6113e24c326dbc9a318a636dc88f8ced14ba2b749868ade9b6f17c44d18c53219e26845e989a916b623a43a4881b14ea28145888adf159e33cc43a8db714f62e2c45f88ad2066082419383809eeb0abc93e824d0b8e3dd4994c7f3134626a46298bdf183a245c9948731103a19fc88f867d03020ce427f89410aca39065308f8a8e631d243a9881b14ea281456f8aed087e17c4398885310da249c0258e40a65326845e98abb157a2acc52a8db713cd3dd603985f506560f2c10c8b5324f126663d985498f6a1524729426b84d6394c3da87b30bea152631f81830bbd09ae4cc85f501da09ac91085490bbe1774271807902b6057c77b89908a9309ac06085f5256a15220b9c7d70aaa42440e981d514be20843bb8389070221dc0b98f74a56b177c2ee84e30da215e22a4c99904d6018c1269221018217d44048079271617d42e38549236746cc77b45498daa152277bc66900da3bdc00b4d7383ee35ca910c01f0cce488277bc783055509ae4cc85f501da018c1358acb14da27f415787170daa479457487f31346268460e8bd31dee2ae480585f10bde446a77bcacb1a0a4cdc5978ef7132109ae07685f5133209ac8f2c0770bbe34149c392ed239109ae4cc8063256a0c4c03985f526b6177c9be81652522479414b83cf05b209ac994535b8bea341418986d50b8e09341e785492693083414d82d8a56b1b543f989a117a6)) (q (ReplayFast.packedGroup 6 0x23f2750cad515ae2ac42a78d9892d3025404b878b07f621024a8cefd00c625a4224c60d0892177c0c1895092d3018c30685df0a921a9436a87f31346052493e8c5312d20ec47504e6986420e0a4b4cacb159e2b0c562874919d912c63068e4d0fd639a4258931125be1e342d289688d4b018c3068efd0bbe449c2ee8ff10af24bb40d981a9270a210230ec6a5154912c630e81b7036612c42f24b35a45a2a92258c7eb09622cd27bac3f71d46023a7a8c9a3183a3d6c4d18c1d165a2aba7a0c5df25da15e20f8c66709d607c26e5c1691b961aba77fc73f0fbe0e9a77ec84900c53bce4d08b3706d13ba63ee83529d731f7407292f29cd318746c84e678c46177a714c3f925a6006400a89ae9c470424020454980c6183442481790a9221243bf860d10761f6c42091c125921cfc27585df09760e641fd4dc1832a071259ecb3d13cd34a62dc85709a47039c2ba4ceb87ba0eac18d89d093b7058473391a0918f16fc1b680e5039a39a22edc9db240d13f660e881d0be225041e1887503ae22b4104426b854a07d20cec7dd1c464ab2076d27924da0d5a031c26b00c606743888ae3162a182457e8b1b0bea03b458786470daa383c3f989a31342314c6358d6119c21f5c7ac84fd15820f045fa44fd95fa4d5c842426b80c6176c56980ed0e2a06745878b150c8e2c6c36a826b257e0ec44dc89a3135226844d5881d18a62d6c63587551ac218246948afd15a62c545248a0d14fa171c5788f5909f9176e076871500c606745878b150c8e2c6c95f89a318a6358458d8b0f257e268463589a31a52182c30792290c122bf455685f5161e191c36a8af11eb23cf42c28475118e05e4675913d0bb533ae5878c53219e316c5ef8aad1492283453e8ac1251615ac86548c7961e191c62990cf1492283453e8e810be2250405a90dc8bb70cac0bc82a3074a46842ed8161118d20262dc8c5c89fb191c4a083270652314c86785f119e6247427e8b471a4243da39acf1f248a2d1a395c75b1dfd13f621c856512820ca41938b46877748b4556419d80c603b45878b1b162a09ac4dc84fd0752349458c83bb212606741e7881d0e8e34142ee80c12416434c2bc872b0ed21ce439a834f133e37040fa43bb8752349458c92070eba48c45a985df0776267a3d9c331277d13f613589b900c603b427e8ad31eb61d1c740819d0182479495a419d81da018c587826b13722b4c7ad87550ea60ec44758b150c8e2c6c5248a0d14fa1b542e38af10be233cc43a889b115a1ecc38a8ae3049a10fc69a87f3134626845ef819d101208220cec007064e07540ce47b38e222ab469192be89fb03b40318b1504d626e44bd85c706fa38a47408b2d15820cac27e87b30f6a41ec6758af10bbe17740b3850700f20b541ab80e921f933ae740881d03020f0c58786471636283453e86d50bde33cc45f891d19d63ae227ec0ed00c609ac4dc8e81103a06041e18b2d158225ec58a80c109fa3ba235cc1d522f913f62b180ed00c62c3c58a8647141a29f436a85c70d723e2c5718f0709fe13f47f4843c9dd30df45878647141a29f436a85c715e217bc67988bf123a3ba475ccb19161e191c58d8aad257e3ae44d48b5b24a53ba65788e81161e2c6c36a8ceb8e2233ac5714eb98bde2c647408b0f0c8e2c6c95f92c5134610e42b2899519be075c14887230e4e1db426a4e2996a634144cf82a5066238a41d281b302c2394c77b426b80c609ac58d4ead86620e925edc68117b635ba6dbc2fb0741366618d88fc995b0b5489c4c2791ca0da25b4c295073d266646e836292a315342248639035216fc0e748c79ca61e0c754456998a6316c2b489409183006c0774801917e41d227cc54b0f990b7e19d8ca082e72b1c18d8ab480c703b436a85c702e6018c16f8ef3161907f615f881c80c7018c38882df15c22c4c07681fd09f22bec23886d502e62c343238dbb14f2282440089c5127a35546388fd716c2162a400d087104d13e69b88ff11e0d0eee0b38ef685bf05cc6cc42a1814602745328471094909ae36a8caa83fb1c5c0b980ed00c61c4436a85c703fa28245228a7916262c345708aef0c8e36ec1358abf054224ec4e18823104e1da416f8e7715a10b7e1eb8aef15c236e457d8c270c12266477442a1887e191c6298c1d1716433c83085f103fe33cc43a891d1e3e13644a0831f10aa11ac442426b95de09ac5688eb915de191c56886d50e222b8421f8c53183a19f43a38e77138a24f46dc8afb0c123d041dd426b8e222b84135893b1386208c413876907ae241c3ad8ee91b72309c57d426b82621b543888ae10c8e36ec21f8c531716433c33e82c104d6271449e8db915f61824903426b94f229145048823104e1ddc16f41fd8e2e05cc07680630e221b540fe880104d60a8438b88010c8e1c5c4638dbb09f228b453089f1158a2acc3f9831b076e268c4d08c1d18b623a49908bd321d6209c7d08ed9118205fc0ba834303fe0b9a27cc6471b7610fc69a87f30052268c4d489a118a62f7c990891716b62f4c676903b1ebe209c3aa880909f22aba463c9ed145229745618ad50fe6268c4d08c1d26422f4c87585f112a120065388a0115ba2c245758abb0fe6268c4d489a1183a245c5e990610be2208c41382ef0bde33cc4c287790a42145c8d2426b8e221b541358adb15d21fcc4d08bd318d6) (ReplayFast.packedGroup 6 0x31ea80fc54f1fd1377680f8aa0907300c442588389afb10cc8964b25964a39e246dc04907da35f241cc031107216cc31c85710f6a030241cc0310e021c3436a88db159a2c245888aeb15ba10fc41c4c578756354a598cac515da2ba457890d32345236e0188701166249f4387870d0daa236c3f3918308ce315c9418ddd15be2b8c56190f723471d248c34ddda50649f48d1843f1bb9468e5678525155137763a48d211bba25743b58b8d1a3d315e5628ad50a4a2a7a46dc8db18ad455e21f92a497232b145768ae9153e2acc3a48b9098af2b5c57c8ae515ea467421f91e718ae3482537c1b7144f007408745db8bbe16cc53785db0ae9236e93e91e511b6468c8ab8bf312d62d6c6298a27246a153c21f91b3114148d61f68ac4a4631f9c2d3920b8b26021c2ee51e58afa49f446d91a32382455e54e8adf15aa2b0c2a791571b8947064308bf2a3670c84565436b958a45ac190836b0afe22828d1d0d321ee3b9c3b5854f08e242bc554519d95fa1dac57c5191a4fa2fcc4b58b5b18a6271c41292a9087e39f28bed199158143de56f876b15c5437694a8b0ea1a72bb43b58af0966300c442287e310763af44228b30a01349f4566900916213fa656a8fe9153d432e238874922e509ce1398840a0132c245758af715ba1d2421f8321201142be1908f6f2375408619083b11eb60f648104f399e722bea848c53109dd4156588922d1551403657c8b4f15252e56169818700f10b76206840f05ba064c5ca4efd89fe42ba224cab90c8e2aea1e9c8a503890b268da85dc83d70aac9a2808e80c72d2416483d28063018c3068063006207ac22444b18c9e3fa2224c44915a200c43818ae10e0a2aac58980631dfa12c457d847106422c4c2928fff07b2191432788dd162e1dfc4a84fffa45a2c4a7f4c4710a4b48b45ae91ba8893018c30680310a4a11227f1cb530119149603181eba01a3f8c38187050daa149432f8fff1fd22d4c1fb83f903d540368258c809fd3197432f882e9fc7196c3bf8fa58eb21cfc14e920680db196c036444980c6183403184491dfa21043d488410f161e34720c5df0c7e38260d481832521176e0d492ec8893018c0188efd08921a3427e84b107ae1c0c382881f0daa171c3f989a313522684474891716b62cdc6358d4b203225bc2ef814903660fec16d85db18fb2b341d88e688bb7176c32786a51ae23d7c70491810eda068c6184b318f521e3431f81ad07f51ae626d80788d4b2b148b58eaa8bb71ae455487d5167513f63bf875901351126018868d04e7177c2bc81b325d9026e32d92c90e7e441434d403180c6183404d806316262c3413980311bca212427e42738136018c3528b13161a191c1fb83f923b21e2c77e84b125be2bec3ed87dd04e62bbc2a78b330bb60c6455f8b530bbe17745988161071a136c22480790e2a084c93c45db962e1d2436a9065087e1124570427380c60fdc1fc91d90bb631f418c8abf16a6177c2ee8b3102c20e3426d807904260d4466b8273277d31f603183f707f2476436a8b530bbe17745988161071a0e6426d807918fa084c93f93bf04e60d4263ecb0d162e1d2455f91f1279e3f8c63a45db89d2176a27ec64709f91a9604d8ad116262c3432380630c1a21242588afb0d4a2bbc2a78e2109fb210463e877f12d613f458b4e2187620f5c19088ff11d63d4a63ec6d510821da45f986ad15c208d43888aaa94670ec41ec83211ea525461d88c1d11d23d6c1c087471f491ae65768af90fe646445674581864225022a4c9a1166e26a45ad89a3046a0c842c044fd897a1da4420409b8a9249f403186d51dfa12c44a8809b0fe626a44d08b5b08923fa204dc0631dfa026c22487148137026c0318efd0d720cdc258854924fa1b542e3824d0e221fcc4d189a9122e25bc60e8c531a4a1d242208d21223e13f24b7ca710542297227ec4ff057e06047c5856509f9026e0318efd12a212c42a4927d103e1b545858b1114ea28145768af90fe6153c4d189a91342314c5ad8c6b219e2eb404d844915bd026e2a784711d1a10fc67686b105da1dec9b087550135254635c8efd12a2018c30685df224e4d5c2ee816702c21c540e7863f0f6a1ea42818841227a01e41cc821918f920c608188ca8e63005c00c89908d73018c77e84490d72018c77e84b10a9249f436a85c70e2a093439887f3106226a44d08b5b1fd120c63f989a3183a20c44b78ab090631fcc4d18c1d18a610f496c8d211a4a11045e2843f03020afc7204731a4fa2c2c55e8aed15be1fcc69a89a31352081c6298bdf122e1cc467646b980c6183436a8a330e221fec4d48b5b00c625441be854924fa20c43b48e210d7213045844a3380c6152430685dd1fe240345198d74a01b2af41e0900c9467268c60e89510a9249f496c8a3315720f0459687470182403618c8bf4946726b443389a318a6018c36a8d21178a13fc60e8d2518a61b5422082bf03020ea43a4897906fa12f42ee84cb0e4e0a240ea82e905224b5c46283d7257221e2418ce210ff6268459b89a916b6268c1be927d10621ae45848aa515ea2ae418c8a328d73177426587fb134625e460e8c5324fa4a7c96c8d250e92110425e896f005613fc0c08727057e1dbc52a86b89c432af41e093c890631fac710919d10613fa66358b0915b62ba457a84710a9e46047d0c6b106be)))) (q (q (q (ReplayFast.packedGroup 6 0x165c8c1884722c52e4621f93ba926b0c848e0492d86420edc49a48db87620c6c8d948d5864234aa0cdc84b06d6066c3f383f58b4e203a0cdc8d5125a066c5668acb255e191c46d85c106e20dcc5ae8aaf22e22a6c1fa8ac291b72b1c5668a8511b62b0c517c5bd16b9236e21f84711f82342454d893b06de2f7c6158aae83372354496884b03362c2457b83b107b20c842a788db145e2d3c548837106e62d7475d8cbf162a32148044a2f8762237446f8c1d128219146f18c85162a28bc40e48db95ee16f42e08add152210fc49a8abb06de32fc6ac8aa683372354496819b13fa28e45368af507b20c842a7842111b60dc41b98b5d15722a9456d922d08e2237c2928fab24fa321458748db95ea153c2108a8f01fe2d3c47189030b1211c45ae8ada884316f42e08adb151e11c48528b4e83372354496864708422e441d8819b06e20dcc5ae8ddd15ad066e19083d9076228c453289f510962a2c5ae8ad7087e1b640cd8afd2366236c55a836f15412e46323892d10960dac2a78b9106e20dcc8b8894111ba25ac5ae91291a952e46323884b06d637545ae92451ad52d764258b908843191c46a892d10960dac2de85c11ad649b44fa8a65146233341d886d906420f640cd8c7d1c8a46cc1b78ab483370f6419086d9087e29944fa8647190a2db457c8769228234845ae917320ca25741b7842108de2e3459b88e7156a066c356526d909616f42e08d6b0c8e49b4922cc7d07ba4912936cdcd07ae49161908f118a9e191c8aa492d958a212c1b5926d1e222bac562926d109624b49228b918a9a18e2496cae9158a0dc41b9892d17223214578526d8b7a169c2e092458b8e49b246ac84b06d620642d388d5159a2b1456592af109620642de8ac30b4e2b1c2e08a8500aa1b64238864701fe34247e08dad12762a6c7b7c22b18a649141414e45999a35cc5504d6b86422e5263ecf5915c62bf454b84711ad52e563238a871516153c5c1cf6f225123561b5884b103217042d385bd0b8e49b446a8b09199e2a3c56d83d90a9e03fc1908471170523562e3836b109620642de85a70b8249b446a8a9115ee2b741d883d90642153c5a7843f11ba237c5ef8c1d11d2250447a85f10ada349463e8fa30702193406482dc91ab212c40c85c111aa20443ee8b950bbd2356323884b103217042d385bd0fe245c472288d515822a0c813cab51d43153c8c648d58762191c813927901a20cfc46a88cf11a62d6c47e8ea122523d645328a3107ba3eaa93cca97143229345438a8b07ba3eac6aa91289c8b212c722526d95d627c45308ae915120f6456a8ae50c8e0ec419086d9169e23746298c1d11d210f4817cfa3205e0e0a922c1f7171548e6190811d245948c67718aaea3cb23fc7d551c19f56237c43851b381a23f767ee8faaa31b0c844a088dd1a7d3b062a78e771d82270a5cac0ef06a60d548498b94a2ff153c8a4ced51ced44a62a7864711422d4421f86d91d1a497433e8769231903be05d818501dd42be36d84409fd32b145748ae50c8e3fa2853c6e115492d768f38b5d203140a67b78bf283370f640cd501f802a264280bd355161d3cde2d98570991f323c3554f09865a4522761c43f15c520e616682cf06ad1cc627185dc8bb70054398436b8062176c1b580311072321476180310e022c543878ebb957629c451e8a01159a4d0c75d93989d8700c4380836b16121c3456e8aeb087e20e46428b150e1e2a9c56680570daa212c91883ed1ab20dc42e085df0c7a49840e592ed02853566566832115ee2a4407f8cef22210dae0188701107232141b58ad30e1a2b8c387923115fa11c458786470a4a2ab21b5c0310bb60daa0a3c0e906e216ec0a3496d9ab20da24a8cf0912d50dae018870d107248c4380870f06d627f451c8a6d15d22b2c5528af50a9e254455c831b076e49ac7d588d311fe17bc19f8f370ca240a24a8c70115d22bd42a7870d15b611c43878aa510961b541f68321046a309c54785c118161f6c916896d11ba1da44a84c279a1203fc489cc2712850dae018870d107248c4380870f0daa0dac48989e914b22b1c54d8ac5255e28945618aaf22de11c421f93270782324c89485ef2555244e323870f0e1a244c54e8ea11d862ac2489c70f125a0ec4323884b0e2e1b5421f8ddd22e2244c92e85c10a7618e26eecaa1156a0c6c6a9492d93e229845168a9f156628ac1ee8eba86d700c4323870d24621c3c02b86d506d62b1c54d8ac5255e2b0c11a8fc108e210fc6d686b1150a03d44b583710b82050c5ef901686d700c438788390e1a48c432386d506d62b5456b8d4b0a9e160446e436b8c8e0dac5508a6514622b9421f83210a4a48b4975846b11ba1d4c6298fd5171617c4872436b87ba191c4258471203e47043b4836b125a2a046b5c321214d24b623886470a490dae1b885c106d6302c3ed8063039a18f2489c6470e1e1b542388d6b087e153c6498ddd11fa244c4968c2b153135ae54f916b0a124f1454449138a9e10fc32386d51ad624544898c531d822e346358c3f087a19f45108a551d1a4c0467085f1103620848bf4ddd95062a0418d820511fa25745c54d73887e236a1b5c64708e235cc6ee854f246a46ec4b98b5b11ca271c1b58e769ae7191c6b990af153d35ce21f8c7b062e23f44ae892d171635cc2b64c7b887e0d4c1a880c503ee) (ReplayFast.packedGroup 6 0x23741dd4b318336183c305928d0c1a2bc42fa8b3122f2212c3c1874713a232cc7f44ccd83361834305860f0bea2aec5598f99205e191c3278449199a2af2817c19b0c1a2b0455a85f522fe2aca7e2c21d22813b5632d8fc49d772b3476a93509a9325ac8dd43439a762a3a036c06d0bea183c305860d06863aec56691c30c8e193c5658acf158a0cdc666cd4919993aee3ea860d0c16183c2fa85c7205e3aec5008a7122be2c5416d934322f2209c2f785f1138630744748fa3258621e446281e29d77171c2fa860d205e0cdc323864f1d76333684592c50e02333499e8af925822b7a962d26b15ea2b6c960c82724db2eac6dc508b961e2c643808ccc9d7717d4306860b0c1e193c3238645066e212c3868ebb211609d43a3917884eb16f4425870d1032153465987d10d2e005c16682750441422e32387d514da27f484588df1d8327bc7e94ebba4522c3c58c8d498eb232ca1a1c06d0c1a17d41a18aeb15ee2b347608b14910b1c3c75d434380da1834305860f0bea0d0c56392af23862b4c56285c705b629644f48a2524da2b0c2388db91a9211dc49d893d063a0c7c4e285ef104e38ac1f3885d164e248c42884d9086a2212936c33719661d1c9368b2ca57f4afc4074cbb86ea2062480c5bd19750d0e036860d0c16183c2fa831b0b8e40bc4808a6515fa27d451883dd075617bc2f88e77138a270c46988ff183a23a42aa85530ace3e8c1c0834310ea075442a52bf808e206295accdb152d24062a7831b120223f44a089031366270c6dc8f5b27021d1c95a8cb390961c342a68cb2a56b39dc57149d186222742817c31b14c227c457883ab07ba45e473b850113863074474902ea55b441439f52a588e24a4294fcd37152d4a3600a801925194a6e422878d10794a4600a8019002e266a70fc3731c3d4a3600b89aea443196c3ac92c899d71c342e18dd493a31c3c3e4406d83362c4c4e8864f162e191c58686530ca2191456883ab06362bbc5228a7914120dac3ac809b00da2c6c67588d30bde17c47c8406d8eb2066c568836b01362c6c67588d315de29e45048a4511b62a54036831b066e0abc1de92211556125c6668e6f8b7e15347374f9199e62d1c065833e81371d64424877f10821f1c39e809b0a9a4c4a710c89f1f2127460cd8ad107562bbc57d854f063623f44d9881d0a021d1c2f888ff138a2c4c19b8e21161a4a4458d83dd251a196c4e852918756153c18d88fd1366207428085f1119e336c54a8941127623c453c8a0923662b842388db90b12068c94882c11add4a4642988a5038a33e28d9c54d0b7e45a2710ca4514f228243a48755162e214c7108b1b165e39dc3bb860308ee2c9a710c77f109238844205165878246ca45ac6dd11692d2e18c8b4a98071ba460146b78fda1ada746c6d91d193da63f591648f1f1e3c3f18847107618343308617107a06ec6318f69146e0bec3a292c90a0e46e2934c3650206040493445498dbe15224edc9db00f127be01d89eea2431b9465c4de981424482649c7d51bd111de23b8c929383447c4e04bd786562f5a628c6e918a11ade82386b6a3a708d48e9528b8dae29ea839c32b20e54a2636d9300a14701dc851528386624b5291fc01f247d494e3279252a397007c8e54871863221c27bac7971ee949fe0b093669daf0c6c76b52558b3a4b02653c7e9194d2cae3f68b2aa3df1f6c92a51ad8fd246b2602c7e718092ea63f68ba89d2719a474951b786fa47ba63ec60918f913d627a931e8b1f14cc2c751af812e46da20dc4f5083540f632c903ca2570cac8d741a9835244aa884c427221149e604f80a1082934b63238d2c8edf1dbc11c92b280db1d64036526d937245c447f5245a4fa25028e2cae511aa2a228e0cafd15a62a5c7ac91838642047446a513b867e3664467489b9136055271ace3515c9066e1b58bd903353cb65678ad3159a45cc54d83e30dc24d944f34d338ab634ca6f1c21722752d2e0688b4a999b378c49a47318b823aea0cdc19b0e6233341b5884b145e3914852805522e64c1c258c05522e6478c84588df26d612c41908f2ca2e708741b79141a2760a1c1418311049512c6258908b11be2352845c3dd076223d44dc89c5081a3d6c41283070e8e422a258ca93150e12c454050a58b820dc440c501993ba28645268fab11be23fc4f791129f8718fc97a85e08e631cc40cd49358cb61d6434a869726263f0a398c36b199a28bc425917120321cc45668a01147a29c45758abb162a0ec41ec91b30a9e3eac49a8a9111fe234c07a8645067e03148a05019a2e22b9456389f514ca28c455a8afd07620f648d98fab1516237c2e090191d770dcc40c4731a14a1f6c39885df1c76498475d91419096170440c837300ae04fc0e6912999021a5498985dca20f1d9434a48db87ba236a398c7db0eb2378c39886950d2e11744e98b44a14b212c408880f0b820dd46f18ebba2e23aec804cac515a62abc66c8a849d770ec475d83d90a9e3f6c46a88dd18b6265466d8abc9fb72a0c54b89dd1432293454991071f553aee4f88a61145a2bc455983d9151203fc49a4ccd999a3732722c65b0eb21a5434b9313043e085c8e24de38cb61d6434a86972626086c10891c49bbb4c4c34a4d6b842e2df26acd359220a1d0a695c3711fb533365b6878d25b60fea5c1c54f0c8e2e0a63ec7e70b4e)) (q (ReplayFast.packedGroup 6 0x10841b78285050e08f410c8b532749108601083110126212c387873100aa02242108f7324c62744285828105aa481c3b3442180420c44425870f0e6201540448c7b101e177c0b092fd0842394c99b87a30f9e14ec14a839f060a0c5c11585dd099634e45758aed21a62dca69cd27d1a722c5457e8ae3161e10fc36c925c9a7349f46a88af7233a34e26a8c54f128223747e944218622212c387873100aa27443b4878313260c5c2ee84cb08422bc4740938c884334e42108aed16e72ba45b98ab29a732be455a8b7315e910862a783e3084131ee188870f0fba264c4e8850b0bbe266e0b08079266e2da24c9c093012e0bf48ac83a7073e3544140402190961c3c39880891d0a0cac1b7909d16a6381410c820f1a72264401089af1336264c87e86470a9e31ea742c84b0e1e1cc40789393196315148254047808e2b025cac9f514ca28c455a935b151524d618c8a8315622aec55c80ff08e210fc36c8fe4884310845008a3d14e22aec8b28a908843212c2108f11172903c60b38d688113212c3808e850c16183c0448935141603c46588f7305ea0bec63b87c90eca4682658cfdb02c203bc64090a300f2152c6588c769fb70cac61b83a7227a0bc463b40f18c1e1c0442583751976204431580f11ee636be17a87ce926b0224742860f0c1617d4380884b0b82429440789350fb636bc0788f7305ea31dc3e48c8102c2178c98984ef053f007c77d40f18fba1f6c078816116fe4aec82d40f18fba1f6c1d3829f0bc64c4c77d40899d0a183c305870110961cc402a917327260c4463b939702c202241d48db70fba0ccc40780f10c5e063a044ce850c1e182c42587010e6201548b99393225217d46648fdb1ee602244e84fdb9d0a17d442587010e6201548b9860f0c164e4c8948cc9062231dc9cb816121b202263a38fdb0faa1f5c04489f114c228b47968ab281130c645418abb156a022455e4cc995e22bf45608cc9152d3f6e9af8fdb156a48ac5454fdb8a9e0f8c6c78fdb15214366188884b0e021cc43e889d10c560bf486c87dd074d44a63ac865b05c93a164258e850a8a4e84825c63f25fa177a742d09d20964e848948a0b10962d4c87e8e85042e087c9d2429596a60a7c14a93a59a72023a87ed13d079a152c87e4a0ba4364a44946915f222a282c7c45129a7421c044258375225220429d0c7011096170440791298fb6177c0b09128a0971c04425873100aa45cc9c9831118ee412c9cbc3110e02320403c89d1043645641405393a4364a34914911519b23e626d7d28d2452006400a801724364a448af8f89133a153c23886e11b5d4e4649e8aed162236e456f538f919e35ba883d1070d2a141c03c538d962a2bf45719175161d4e2e1e08ac0a71300cc207508ba116059c5a98e950119422e049809521154e1e8698aeaa70b28145208a7510e54e064fe8a3914da21ca9bdc0450082166a7e8c70f1fa13a16195931702c236da6e5c32b0fc23ef402281691b96187c742801501860d2c6db5379a76a2ba285cc65f217136de6db83a4a533165c2c9810908fe4a6485c8e86a6e71f443e382f706294dc656d8add21ee02ac54e536f904a355c44b535f992e0f8c9af53678e922af29b2c31105093ef61988fbca6bf2a2455983c117014d6e18c91649fa30dcc7e8535587c60d928b9c70922e51ff63fe885ea6932c440558aa8a68b034486a533785ae0f52994c50d08c94c7e3238c7b8db231ea044c0ff011238aa97dc7e3108a37ea932c32510a91cae1958669054a4c1c9328781002e059c1d2872b2279372e0b48dcb25f61792986c1031e794c1e3c182a324c94c066bd822305a61aba97dc4e3227938563b18e14a5eb196c195821704d54bce039821f16fd4bae1b892eaa5db1c241b791d4a5d70cac89e913f06a6087c0728078a5b31a6c0608696a5af1f8c13e884525be188c90d4e5f87ae211472f52d5a0f20aa25ccc47517314b3e56f86e115514b163808ed4a50f0f7c4654ec186323b0479646238c4647961fc883ea3830c6466d5191a2d63daa8bfc7e304fa211496f8e29251a188c75e514186320f8c9344fe3807a00e401d8dac9eeb0fe47f14cc59eea0ccc0b48cc49fc7059c74a8fe2a03f0fdc96983f90032407a7f1c0930c463f8c845c4eb250d3dd63cb82a31eea199c27587449c530fdc714502f88ea110a7f4c82710460f5c3b48ea29e5b0c641f191e49def2b945758ae921a62b541f186d923213aee2de870710313916081935e8963040c0808b2883e307c4557819b0c1a3aec305884b0e0212c48528ac31c8a01547964ebb83361834562860b0bea2b34565864715a629644f48ac7144a12c45618db90db224ec49e85ef1b7630744e28f19199b3e1c41344b18e1a27ea0f8cccd096207c2598c70920e112c60cd860d0c16212c38090a513f6391425849fb909616f42a6881900ce45121ddc5bd13f507c61dd8aeb1612066c3068b1515ee153c307860b22be29c45008a3d0bea45e42f785f10e8e1d243aa8cf316223bdc0f8808f015a2f8c75d43bb999a066c306860b0c1e17d41dd8afd15ea486c8bc8e770e8e1d244e2884b15f2237c3c189d1245a2a821ddc19b0c1a2cc42fa83bb0faa191c3278b0f14da27f48bc83dd1cee17bc2f889c3183a23a47d1911a87772cc40cd860d0bea153c8bf884b23820c8485289410e1e) (ReplayFast.packedGroup 6 0x2e1a1c6c3f907ee0f5c7cc8e2924360e3488a4495a1ee2b7213cc84b0e1e1cc20f8c077240d01b601087e70c12169c6f7920a80431fc403680210b7a212c386854d04f207c44fd860b16b909e6232860f04eb06b432041f183e200842de870d1096203c3ee87db1032153413a8a2f0c16183c8a284950e1a38f413c93930f9e1f4417e907b266e0e7a13ac84b145e182c307827519020584480818b074107c6010870d109615340f88a2f0c1e11967b98daf080507c601085bd0e1a212c40c854d03e228bc305914508ca125665d813b120111963868e3d04f24e4c3c187ce8843183c903438d87822d2a14ac54108fa42c499a41f18c1e422a0bcc333190500863f8802100db01b40f840f3997e119456d40f185120c12044caf515b62c249b68aa48043212c044802101e203cc19581790f060bf4181839f075244f42a589930bea0a5436a87be852b212c852829523c505e64258089004203cc19580f105b610841eb82f505f6125436a8179071a152c3da913d23420abc99981f711a249f423093711dee2e2c4ae896517a631ac5f38919104e4edc61c854f0c0617c48038c2d12de17bc439438d81e203cc04480211096108417d82f5092a05e436a832b237a1d1c1c685f50f7e20b41d488d1962a2bc47ac8ae3161e478c1b8931e905b11849b88ef7087e1cae1128da6871b0cac1c68db70c7218fc319c5c125f90e3689e838d0a0e17820bcd3070e5605e4333913d0d5e023a24ac50b0f9244f48d086af00e631ea210c097092a1eac1d4913d0a96266c2fa86330daa10843dfc7bf15e22b8c5878b9116311efe23093711dee10fc9db8c9727764e444e246338f5644f42a5832b1096429431947ab865630dc1cf816102d235ec98b4633a3c6025c24a884b13361f3c3e385f505e21eac1cf83a9052b4dc477b8295197e11968538b08852b118421f8a5681e703c4010808901e61da43c1927d16d64dc477b8295197e2dca14acccd138a31ba079c0f10042022442582950bea1efc1eb82f505fe0bec5b580f30daa209c4e289c312c2237c60e8c3f08ca36944168633199a4dc2319c2db0126025c155873f168a19143ed808f10261abc1ba83a9022a18ca416caeb23222aca319c7c3104e14044e58867138a237c4b08b9516e62e2c2f88755257210342078853114a23240e2830d032a093c1b444658daa2dac04b84950e8e20741d492e90d5e11949b891571ded11960bc846513a103ce2fa805710961f3c3e486330c561d1c65d880f0fba03cc35783a90f87209c468881c8f7f0a542fa80f1012e125401080570112212c3df86330a9618ac3e180971976203c3ee8a1501e6007441640f39bd604fc71d80f3031a36da50ac7dd0fb60a8c70947bf852a17d40788097092a0084044884b0f7e1f0e36a842116d64dc477b8c97199a2712210c2a302f21eac6d88eff02d210823dfc7cf0f8e0bc418787ab20f61d9c99b85070a1a0e7c35787df06621efa3d5c75b1ca611940b0925b08410a5607880210112212c3d586d5052a0f5c5b587c325a21ed450a93711dee11846668cc911ea27143aa87490ea64ae461c8a0514824aac55e4a15812e125404982ab142a2d4c04747c396d60f5c8de874716864dc477b8ccd19610a563d580f1012e1254010808916a6266c3e1854b25a2108404b8295060a091c00f8d14999b25846aa915725451eae07880210112212c5b587ab07ae0bd43e4874716864dc477b8cc9a4fa2dcc65f843f254e32c64e289b9165a45f441249d18126025c50a875d011e08a433492828f57266c2a5884b052a177c0b08079061e1f2418293371c72091a210cea3142a023a078c089004227443d584210daa266c2a5854501e2100c00a8019002e486c948915f2452241c1f1930b133931ee16a91be96e72bd44fe8a3914da2dcc55c4b9595ae28a452e89ed15622dce2a78f2c93a3022401087ab08421b5407889d096d72c545788ae3161e2b0455683c106323db24e8c9d10a7615142ed921b25224a348af8f990c8e10fc18c925c93a31eac4cdc84b1327412c2e08638926b393c5b5801f002e124c87347ab8bea182c30787ab002a3e2400b85db24364a44946915f24524c9c36d88ef006a25243238db91b7617bc49e89c51999108621092dd080510864258421214a0cac010808916a627444c989351962282a4c9c32b0a161f2489e89070ece41ec16a931688430084044884b13360dd48f1881116e61f745a989d108421da449a8cb11325266e010808910961704407899b16e74274201499b8fba266c4e8c315058a0b3c1cf499b96a610843b489351336264c914499b8a8a18e24c9cf890bb602ac8af4935812a422c3ce4421a44a1f242a285df02ce05847c48019002e176c8af92291f32394c36d92bd13390086425870f0e62015401085f50c16183c2108311126a0dbc40c82850c560c043e7493590961c3c39880210bea182c307842106220154044899307ae3dcc93182fb13a21f3c28582810e8e14ec31582d5101e01e43ee8161074a0ea46648935156638d46e14935972a153c49a854f1b1e2a4480c8a8293270c44307860b0e1e212c4cd880f0c561f3c3e8915913260a0419882d5044d266e188870f0fba264c4e8850b13361f7484083a7054641ea210d21b25224a348af922907c64b02010c84b0e1e1cc402a80210622))) (q (q (ReplayFast.packedGroup 6 0x1834424879b257a07ac82d92a715de2c5c57d8b1315a2153c327832111fe23ac3c6884107ae3d4a95ece4d06063642953d05b0c1a21243cd836b257a1e344208e0305ea4a9a95ec5c703d61834424905b0f360dac7c992bd0f1a210417a87c90f9e1d1c2a692c11ffa2b1a960c7f722c3153c32789a3135226844ca8b5b18d60c8456186dd08e245848c052bd959a1e3442082f5255b0ec4953ca030f911e6e3f4879b1075416e424860d20b5490e32c9242a4d31f6c96c525d9bae01b292dc42b091d05ae2ef85dd002a05ac277484f95ca2b1471a884f238949563b287ca9db7196476d522b8a5a1772905c23f194d48262168c890d29266e00a899a83db07b412251e38efe210a8efc6492359468643a8cf310aa46840809052a3ab19945114f93958a0f647c951cb82c21ae28e1c2c7055110063278400a35b0c64762406f807a00e40378a30a34321f45a3810121e54646570843f161945fe4748f5387623d4a7c9c9f114c22b1457683b10fee0c844d189a1232a39b44748b370e9e1d447c983829cb3196472c51739a0a023a8b4cddf220d45965bf821b00f145861af86b0875b0eb442951598dde19641c651578cc21bf46664e458a9e268c4d0894118d6194c7e78e451e79262642a8988a2630f0c9c051299f862b74891c6e316112eee5dd8fce9cd72bbc5768e6b15d1422e56892af158e2eec2c24e298ab61f5c845926881e30c1c07846ff8dfe38a287ec4670d9907ae0f5860d21ef212489350e78f760bc439f50d9a26a1fd2865c2412163014414050a78dee00c2840c7850dee1b32742c8d11d09403e52a900f14a13dd6028914484ff0de413f416b80ea137c046816a9e83085c8984d8f87ee2da2599c053098515ce2dc857284e73dd48ec41eb8c1a09cc77f8d8f0bbe2ccc68285dd09c61dfc4248031097620ec3ed8b6b1e821d640f59080a13744148b044bb9a0a17742ef84e302b6394c25d4f41a67e3d02840d2ad0d2d3cbe10f8f2ea0af1f5c1c15019a0422b2a704d021159910be10c828084e7183477f85dd010e09cc3f5925484e718342ee85df0292363c2178afb1092415c840854515a2377c1d8832107b209cc1c1878d11d6382446f863d11aa16d454a442f8c1a17742658eff21360dac853884920ae152c2a28ddf09de4b34139842f00f21da4979927d0fee268c4d4897916b642c45ba9019162142c65848adb15ea1b745f950a7a13618342ee85df1092415c2a28ddf04e61e34704863d0b6a3fb284dc60d2101422e1f08b58a103177c0b385dd1092415c2a5854509de42c482dc3f72411415e42485df22d218fc2da92fc850f0c4c10c8286a097263c3bd501995f22b7c7468b0a9fb7197c10a86969f871b5c7b6c6dd15b53d467a887f696cb24bc5b291dc9e9f0db48ea4b1f9e222c7c0464f118cc619940464e059c0a1b3277fc7e90f0a1834424883a9def2c5c3a48b0c9d0b4ba49a54e738dc61b9454e4e67848248ea71ec481097d38a612086cc9c0b198c2474deb8fc621147684dd78f0a2db26c7c8451b1d25463238319237608144a84dcd8c8e36926dcc3d9238526d61d889b511b930f62db8c3c9b6316ec1ba4daf9fe21a243a04d8f9b1e18346424da78632369a344cff10d121d126c7c7e325be363a50dc5bb1435369e1b28c451a85369669c87d71f81366e9cc8acc9b1f3cdc30692f88c4318843cc4d519a7211c43e98d089a7311c411a80ff1b3646ea25ec6f5097934561978b76999b1e4c8914cc9891e0e3263ecb7d1df6088403b845c985b066c215838c8f571e4c3a2462380da1f940bc87ab108a188a4cfc1671ccd1eae0bc806d0fca1bd4422827d25be12f63c291de88cb0fdc8d6417980da12f461686630cca19840bc8167037631f20bcc06d0fca12f437a85e11096182c23287ab002a05e41788cca8f5701b43f284bd0dea30b42f0884b08ca203c2e088110c12182c32c86650cc617d482b899f011e26441f193930e921f0c1b787aa9963386c3944c838806274263ec093011a0ccc4e84c7b99a6005a416cf59105930b625e806d0fca1bd45ca8c2d19a6183c00b4c2d80da12f430787e50dea2e5452b8c2d141600548688178985b1f9437a8b9500321e24417884b0bc21f3a5cac5330a6e1b224e8d2d5074d20be17b82f30d9517863158631101d12f603685e110961f9437a880f0b7a169c32c86650cc620bc5a9848f20ae010c4cf89910d9a1da425e8633938631ba2f0c06d0fca274437a884b0a8a066c31f86390c6617825c8cab915ea375c5474b8795fa2b046eb8a9696e72584341833b11fd2dae9038b5d853a1d7439f49938882264a3d5c3a90f552d1603a8e7296870a641d24a57871a318c5b786ca945f1c8470d882493a301b437a87e513a2334c84e801693a32d4c03686f50fca2742505c043008a1b3a4e8c5dd0bbe059c1c6842b0089266e00c801726f5264e7a78ade91a30c6455c482d95e22b8c5608aad152e426c587452b8902472a1c6c6cf22b21b220cdc5310a5a1b22036c06d0fc6211c626806d0c1a066c3f1884710761da46e683f907ee31f41c6917f25be321496b929125a600642ed801522be432c4ce438d80da18340cd87e31b9a211c63e852b25be1c041c685c11ba914ae036860d033637341fc83f70fc6211c41d8c7d0f7e01548b98a0b0a6214ac7e147bf86e2) (ReplayFast.packedGroup 6 0x88c03b883905aa42443e885e10bba275c641866b25aa0ec42f48ac899070e941cf81b31ee5275e1eb839f21050bce36486cd0cca09144eb82f305aa1f22592c48f2426025c95343918dea1f94425880f0b6616f46978bf1214a12ac6e9928120fa1f7c592862319ca0e443b487870f1237244e88c8307ae06dc04680c3018a4b542f492db1a294b565728af11c6a2b9c4ec925f975620926e4c0ef25fa4b543d181b50c510e46366824505e60bfc17c850b0721339637a878504fa09143664b258fca1bd44258b250f0a2db441e86cd0c320bfc1fd4b258fca1bd44258d2f250241f43ef86451ba6203c2d985bd17e212ac33583a906ae03141d88acb15862b1454d8acf255e1d24672466b89561bd43f2884b101e16cc6e985bd1a5e19ac5658ac3158a2a6c56792df0e921b9c21f8b248cd712ac3f286f517e2212c697880f0b7a16cc6e98e69214a19ac0a4907d0c8a372492f86cd048a0bcc66585e10bbe387670e8e3315c9497e3b487870f12497c57691a315d1497e2a78e331ad2486a6e4d08306421f6447f88e5138a4b741158dc90d9939a657181eb155a3d6458c8ad3161e3a04373832124bd19ae8418e6904561b3436787690c8a4be457181eb155a3d645698b0f1d021b9c33552f98c6630744748e1125bd420e1f190829cd34b7446e8c1d11d239a496fcacb1a4a2b3a96eceab244e0da2940c32d25014b6e57f874916054b665238af2a5af38d41b44d1595e6387457f8ae715462c0c68a8ad8a5ab0d5c51f83cb25a7152c9b952cb95fa3d6454b8d3b15a534563248ce5887e1b9c67244ab8dea1f9432c8d15003e085c79584ab1db61e8440785bd0b662df2255c84b0cb21bd468a82170d320cb497687e519a6007c40784ab16fa3c4c909848f254f1e1c912528da39626e268ac84b1a2946467ad8ad29c3b38cc70e4d158cb234543f286f51a5e46444088425198649a61a38b76a4bb17a45784c27950a2b1c9578c26a397237c49e91b7150a2b1c9578d08a36f46dc75551b3905e332a8c8c6591e9a3b6a8bfc7e51db61e1c8ac4d158dea19643f28d15141545ce3098638a2cf3f74644809523993d0e18c83ab1e8545861e08c74a0f341e48b383a0a23b325c1f192f11389416e83f8ac09e873d0c67c5041a2e24d5280cc1b923992d0e1988b429fbb16843f39041189d3e4e37187f49eff11ac2378b28890718442414f5397c619543ab4eff8cae2502761c3c11fb9070e206840f0612070a261c481089a130a726c7df086139063238cde9c6715442a78af29c1300740894dd1863e031c1a0433998a611040ff8d8b183a19246928efd06720f244a08b4190ea3c5c7c5417d816205f45a04cc581d615d25e4c4530af12e9e3e98da497070c5417882f5073d266e2cb810b13352dbe51990d700d928ce5b5817921060dbc5608af106e62a5c56983ab169628cc57e4b6b95e2290e2f48b0694672b0418c8a9715e21f9c0bc8ad30756336c4678b3710e203d462a49a786560d4c89f80eb05aa01e24cfc3e31a7e266646f8faa926b1964731462184561b32306c197032a0d92139c2910e4d07ae5788ec3161d03b68c88aee813707ac306925d0c1a03b45d381eb126a2bbc076860d10921504589862115f6267c3ed827315a20dac190877f013626644208b0d05922e0c8ec8ae105ea38624cfc8490c1a267c0764273926a03b46628272926b03b43068ba701da212449a499f8efe20ea49ac60d0a8224d41b581eb0efe20ec42087db0fba026c4cc82c92746318c1fd85df05f60bd4964814902be1f3c3a391730a9a38240fa8fc30fe607dc4d18c53171240624ccc75d14861f2249ac60d0efe20ec3ed8b6a8e2b087c34b46218c1a1fac72692bd133606dc0d98c55179217942d280868a831fa46e842d18a8238ca14ac6f320e103b6306899f10921e2c42092b7109218344cf82d10f1621041eb81eb15de4b7c6f2854f0fb615143108b13012a2c5c82d911d24d203b41248aab244a1c5411a82950d5e0c6455f893504264c044d3493580ee1ecc51f913f2596269a357c995133103b61688849133e4b7c3c58545223a49a45868ef700e62c5c0f58aef1bca153c3f587dd0c422c4c327809520b60c4c3e787cd0daa1c4449a82d505ae4644076906506322afa076c1eb0d5e03b20b8c19302e23dfa4cfc2d120b618348ec8849133e4b6c726499f85a2416c8ec899f15a20c840f58aef15f6153c58b8eff1626193c47f88eb0c1a0f647a946b981fe0d9c351858885a30b44306884912d2212482d860d0d721fac72692db13351ae616886b914662b3a35cc2d11092416c77f86b9158e28ce19083d917d618348bf46b983d6171c7c9860d0fee268c47486b922c2153472046b98c1a28cc56642d19092416c306899f05a21fac7268b6f1b210b4635c884920b6267c4ce862105a1447630691ca8d73416c42492a7133e4474168c60d006215143c587c70f9e0b4431f85dd0bbe060c35c511d83d6457c90d928d0032005400b864f0a9e252447780350fee3b144d189a916b64b4c88e8475218203fc1af91150d621b748d99290a5a717c49688e6d078617bc43a52d18e9e1d4443a499d8032005400b899ca58307142094b6f93362dbc2989311179217942d49058a4d31d9493482cd0f99472e2ee91cb0bbd4a9e3068bee986b250461a8362a0b7)) (q (ReplayFast.packedGroup 6 0x308a6cfc6451281340e6dc80cd23b21fdc4d189072452026c535855707ae0f7c1f08d03133a367c18c8995109230848af4d9f8032005c00a8f99225627440b68073079a38da681c0cd23b2241c91487f7134231ac04d8a6b002e006400a8045129223bc01a8f33056e457c5d2887d1a060f0c1e285eb19e5340e00a8017003203348ec89072452026c53587f71346307462d8c1b1f3225244778e6d0bda17ac3a38cf30eaa176c382865b20e1306e4a488ef06320f0459685ed0bd60cf41608cf2920f0f8c60d44d78aae17e47588585083e135a0f8c1f1120d306e60d8d9f22be1ddc68189a117a630e441389ad10ce2cdc4d188e9183a006400b8015129223bc01a8da512fe0c841d891f72192103c1c188871d0e05c26d2cd031886006400b8015129223bc01a8fab1f32367c4d08bd3104e17d46d2899d026237347008071240e256a743cc6b166e2d3c07f87d7064a0c8c46585889c03340c4d08bd3104e17d400b8019002a4dec90d4dcd9a0603344d08bd3104e17d46d2899d103e005c00c8015008a411c3f792070b2a29ac2ce8eba9b4b340c4d08bd307c6279c8af8d9f9a0626845e98017003200540228f330df2367c3664d03819a1fdc8ec4c29858a0a0260dc0cd177e476258ec64f1c01286e2a6919a93171fa43228017003200540228f33056e1b3c4ce86f30c9226424a8cb9d1b05223e37c90f889630c6c614414786ce0da41928323250d03360669291002e006400a8045007e3722066c019002e00544a89115019a09e44c540cd9836254488a85bb002a005c00c8a1b243601140a385db22fe457c2388701019a48a41f18235096214948dd897f12e623948898f99163a116c97544b1846a1b842388019002e00544a488ef006a19143e987d50ca6193c3288fd3133a2384471875911762d6c48186970d66162487681f7111e12c24a8c0170032005402281470bb645fc8af8c1b1436486c4a88f8918af36943e98fc0828f005400b80191836286c90d8147222a25447c48dcd22be1f9400a80170032306c50d921b028e44544a88f891b9a457c37a80ff019a01146e9899d245209143a48dc31f31286e3f3930492a31c3c06692291836006400b8015129223bc01a884b0b6620641b78f99097b0c644cf41479096005400b8019183616ec743921b0cda00fc60a915f0db211c44428f89028e25447cc40cd983603342ed87010b663752066c09b14d612f48af8015002e006460d87e3260a486c2388557108a19b43238c571316286c97d91151f32342418c80cc98af12f48af8015002e006460d87e3260a486c238809b14d6155c01f824d1b4a46ec88a896b028e340c4a04c1b802e006400a89af18361bd47a64c1b9096005c00c8015135e315c4038017003200544d780451e66026c036817924521f943668dd312fe36e46fd876906423e64408816b07560dcc2fa9115183620aa62bc019002e00547a58991135e01147c48f5912b6026c0368179048a1f9483e897f1f3245c43228c569eb3005c00c80151d753d3603688069e97005c00c8015008a45fc0368a6b1d7717a44d74d51846a0c6407f8d511a9a31fa6e4c5bd1b913a1e3f38e869cd30f8c18c8ec29b931c3465a4d1b8de21b3268ac019002e005487d4cef8ab219544a040418216042463d80408b231fb42c881b90719008e0118ea499cb1f9432c8f4d1db927ee8a28ea70c71019e3f387e50b7a1c1c2a6884b13f63aec04b8067244a14d42634ccf89a21db43904c2794d2026c53e468d8d1a3cda4ebd06b200920e62d98574875f0a341c043ad875e0eb2335cdd30efa46e439e44ab87ae30da1a3c25506d10bce331842520f909163f286f5109634bc179801f0cc641f421583470efa1b2c12290d10e890d1e3f286f517e2212c69782f3003e198c335880f0b6616f425583471a3639a2335c84b0dea1f943c286cb048a0bfc8d985e1108118ce7ac809b1c390d1e25586f50fca212c40785b305e6198c00f8d2f17e242941a386230cd64abc1d8863315da2ba48e28fd91a4918ce95786330a9e1da457a91a315f119ae37a87e51096203c2d98d2f05e6007c331907d08ce0d1c31190a517e2213c25585bd10721224215801d0c661da43c48019275a05240ad92f907520ec498b8acb150a2b0c563922715360c5c69f843f0dce33ba319c81f210641f423386cb045609148e58c27105e26e41d887c907231d1c40e43478fca1bd45f8884b103e12ac40785b3107234bc179801f0cc641f4233801d0b7a429470e863307221da4365822b048a20bc8d9850b0f9214ec3a3907b237e213c1a3928d103918ce255884b0dea42943f28bf11a5e203c2de85b305e6007c331907d08ce387440f8839082e007431987690d9608ac122882f0a161f243b3907b05ae46fc98b9083062e047496e46339c3a207c3358633199e33941f1925e8c6718cc2f48ad88c67275c3194ce59a123f3c2fc8a8c93af10fc6298fd50bde17c42f48a3514d22a8c96d90e50d0520e617987e50dea212c3319269102119ae1f192d487233d2c3ea83e3104a271446f900d1a7e1924547434787622b2c5618ac715364abc91386e7087e3f92179c6f50fca212c40785bd1a5e2fc4592839105e6199483642f38fca1bd4255884b1a5e2fc440785bd164a0e4417987850ed220441a68347069235ec6e985b3214a) (ReplayFast.packedGroup 6 0x12ae37c877d0f9e15143e487471ca614ec2a68759161e340c00a8ae30eba198468a84ab111e1b2c3f6921289570724371822b047e3d7402181590ff2268c4d08c53183a2cdc2558ced15e2038468b818e9a2b1df437c87c90e66394c3e785450e8e14ec2a68759161e340c00a8ae30dc61d74330801f054e05643fc89a3135226846298c1d18b6245c59b8c6b1a2a08ac2558ced0cfa19fc578843303ee10c49d7846709162c1c57e8557165a34244a08ac1152e0c5c80844ab8faa2cb440e836315820ea42554d15911e119c21291a515e215e406280eb20b5340e57186e30cc20904892888f0fda119c24792f708561fcc5bc89a313520a8c60e891715a646948058af1259a2b0265ad1b5237131e62e08ef498972bbc2f48b0494d71e245354c1b8c7e18f42a685c494d71e1c00a4a37953208d47034a1b964e2174429898f26421de2505c661208526be324864715261e3c548499d959a2354548427fa16209fa4c8c321158d262e0758078931316744248c230c2618f40d591a892ff2124309884092bf16fc0288a1a92b703d4611494980e22eac4ec48ef839618ea385c36d00a21c2c10e8f4f1bc63f1466187dd065e113450545498c4e18942a448b5807200ec63f46b790460bbc413461d8e1631e22edcaa314562bfa29bc8df11fe191c30e434395ea0d0c565442da56e20f429b883e82d7165c2d5842c806b15c42ba850d0da10066195816d1b6e100c61b40178c264af200ac0cd23b2176c7c48f3302d648a400b8019002a01142a4915f21024a4437487e90f0a3b6c4c887f9134630746298a370fbe0adc4af86cd013629ac4ce894911de00d445a84410e9210f46928f99030217a40fb820303f639ec1d48cf310ea26bc21b8357168e3c5c9ab80c5128244540f8c0b518a105ae40f854922be03348ec8017003200544a488ef006a1fdc4d08c4317a60f8c6378fab104e05ac3b48f990bea1adc90d85f912b625fc4ce840303e125fe06691d90fee26845e980151e66005c00c854922be0f8c41385f518de1da435b921b0c06011436686d50bb63e248ca89ad10ce0c2c4d18c53129223bc01a90cd19e61bb437b89912522192421e49078dca4b8245ac6d50dda4b844c8416b8032005400b897f019a47643fb89a1166e2f4c2a4915f129200d441288270ed217d435b921b0bf2180c4ad816b0e2e0c8472586c2900f01249474549819a47642ed8f890dbe00fc91487fb13422cdc5e989a916b6005c00c8015008a25244778035208e08d41f191e906d23f4c3ea8325192e13e441286b10bea160c0d1877724362c9c2ca885108d6169494844f9990e1dd428f86b287d31f5c3e986df1ab6208459d41a98b6232d201fd047013629ac06691d90bb63e2436f8019002e00543fc89a3007e155c90d8551184626ba01fc0cd23b24c7400c8017002a03348ec803f1322191c4a08c53103e176c7c488ef006a22ec5ad81a9215e3e3432386df046a356c192832321de31c4290841913121dea0d4c019002e005406691d9007e2644323809b14d6250418c8f99062e176c7c48c1d0dbe07dc2f489af0642356c4bf87691092335c1d483cb227a207418a874709f100fe00b8019002a00fc40389ae807f06a4424803e8353006400a801712fe03348ec87f7013629ac2ed8f89129223bc01a90471896268459b82351d560fa41f5832118d62e9494e8548807f06a401f45e793422cdc11a89a916b61b7c35687d506ce0d8c0d086510d663fd463588bb116a03fc08088cb168e179c7d941a98cb6026c00c87590efe1cfc39e84ed0a06492a01fc5db1f1208d406691d90fee26a45ad809b0dbe2674327876f25661ac429089070752176c0668019002e005401f904707823e648958cd7043e2f5c0d4911706a60dec2d1910b254a486a483c0cd23b21fdc4d08c6b1346307404d8a6b0032005c00a894911de00d4823881d0bd617b43a88c2310a6486c59385570bf642da2edc017003200540228f33120e48a44c585db1a06306c8af4d038fd2345260dc0cd23b21fdc60d8017003200546dc89af120e36949144c4b9846486a60dc9a1166e312c6819113047231ac4d18c5b183a241c9148019002e005404d8a6b129200d428a8ba510fa306a625c017003200546dc89af1316176c4839229013629ac06691d91f3208746e687db0fba1fa43f5901122be486c88a855701fe254462592909b9b3ccc00b8019002a01144c585db1a2a457c06691d90fee1c144d6886713422cdc4c585db1f32087400b8019002a36e44d78d03120e48a44a4803f11de411c799828305020db4183911508260704611921b01fe3a1c11c83689a2b1bcc32c86ce9317345448392291316191c8af4d15920e48a404d8a6b208e005c00c80151b7226bc06691d90fee268c68a8c232436155c4778e6d0786340c8ca89490bd621d44568dcd18a60934022803f12820c8c4e082090dae1b8c341915f252210cc87a4d159a0603348ec87f7120e48a48ca8015002e00644d6886713522d6c1268045129223bc799875305861d24429899d11920adc68a915f0c8e206c206830d00220b8c3564dcd935a219c4d18c5b183a2524477803506323de41e08b2d232a17ac19e911910ea07fc78b89409b73241c91488078136201a681c9072452026c5358019002e005475d89072452340c6d2d21b208e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3b4681b8afe8a6f45c446985371b35248628d8291118a248404285ff09e938563818e149d972aa43a48aa49d77114c34d4eb18ca625040ee86b09d5b17e473b4d7786da35da754c5a71ba93a2e24592429ad7007c32f8d6a9d0f114403c4e7b8e1234ba6bfc6591afd38de18a87ca865f0cb4197804481bf037c02244a9895249ca672c6171c6d31f632c8efb0fca20441ba8ecb19ca31f424492f69ce31f9c2144e518cb61d647724e378c320052199c3330089389e1b98a66906b20d42b84e018b6637f642592be9ab31d6432d86950d2e35644e991090a621cfa6f3c125024e02bc06c429fa1521b3c76f92f7053d37363d487a70c8606bc31c4dcb8f021e0c00a4db98fca3b42405cab70f4717a455944b986560e92046c7830f02023400a44b386e60a0402a84b30972393208ec321023a3aaa0b5cfa7138502360d681bb0f4500661958019011a19845bb40198fce0cac04b82a31b6e0e7c181905900320d5c1a98fbd0fc205ac111826f0cce168403b8ea90c4613b2283c73f0e8a141c276416b812e0cac7de87e10b32088c13786671b9601dc2768ea880330cac6db82a3073e41641fb80930176061407780190c12313a046c32b011a0d441a98d7b073e0e940d98db9002902363f3832b1b9a35ec15283570fc2199c02280b901760e844058015037605ac046480b8fce025440584029b9b1f9c1cf83a51b4a06cc82c8015101718947b4880b0b2d36e63f380bb030a03bc0b685a10c36473a41ec83b107a37d40dd80149b4b0e941cf81b3080534561fc83f70029189e313801498271f9c3898c129a0716cc90b85751eee03860708044996b0c646ae4c7f9c7641e2622cb15155a48b45694c29854a3ab24edc65b1f490fbe3bb83ef10491f163288f028f73083461493468f271204335c44b097d18de00a824323e61e4c18246358cc6122c285d3310c22140a1cec077053244f41ce4503a4e2164499844ab8d2e1a5410f845b00f1108632c86f104cd09be16a822284cf2e541c6410da23e27f2054c7dd06a102462f48af2811b06ec6f34045811a0112047cc6b17a601c45238588808b0244047801480870c845ff8dfc801f1be43be8b1b0956003c021875b0a961f2a021cb1b0956010c37c8a0b0456003c3309125047e04343a382a715a61d74729877d0d9209bc00a840326fa1224022815d066602a4133426f996a09ba153c9b5236d09be13781c9047e19843a282a702b2099a137c15b0bc504363be87cb0c62151400a84bb0cc219aa021c4ab0efa198408686310c6a1ee42a2873f0e7a010c25d8d050556177c93f8015052e01e2021cb072212010a086cb1b0956003c37c877d0f961d1c729875d0fee268c60e8f5b15a604340ac81c90842099e3fb89a3183a2c1c7368b2d07522b042f4818f01d62bc2086c4ab1636003c3be86f90f961d1c3f6875d0fee268c60e8f5b15a6316c330810d002a090444782a30f5646e421589db091e2b0413f813d86320f04713410d812e100c72987590e8e1fb457e87dd0efa19843fb89a3134230746358f5b26fa2b4c5838e130aae39b4596873307522b042f48eb907422bc494f8185239217d424485388153062c0c183a11ffa2b4a007c6f90cc21f143dd83130622003c31b80a900f207240e6818b030600542018a97195239c457e8b070aae03fc3fb90c11342119c59b8dd313061f741d08ad281530c4c3be866100ea499c583873d0a0a010e2b8925c801f0c44189877d0cc202a403c800f1ca20052007c3130efa19840549267160e01e437c8095001e223c36584670fda1cf457e850509c2155c247850321820144842400f86261df433080a924ce2c1c03c8311060e1be4115823f04da099c137850b0e7a2b4c28284e100860ccc09e86c900860254281800f021a165c2ce925c8a07119c57e848f0aae13242df9085218104f611587ed15fa1fdc4d189a118b62cdc09e835501c64972054c3130efa198403a80a9012a140c39e8c4504da099c89f91b515822c1c884831907822fd492e4c45996a223a281c313060e2b4c841832107623a9428588f3045623a47dd8d1481530c1c28180a915a5140e18880151ce22c1c20180750df21df43308ea30cd61cf43ee91b909ce223c021826d04ce057489f8f2b20f2472492e44ab8df21df458d84ab060e0c4c188868900f2140c00a84030a8a1f1c3a3802315a61fdc4d189ad183a219c622863f0a66223c596826d04ce44fc5604c45837a073490e92fd082a30dc9c5450389560c4c3be86f90d1201e458d83070cc2140c44786cb0fba32d40e4873d0e8e1ef40118ad30c7e39b41d48e568d131d6c2a587c68a0712ac18883130df208fc136826704de2c6c183822b0efa142c56987f71346268462d8b3718d6140c72987bd03921a2409e8afd001e18fa344c1c9079a3a2c72b863e827b2b0482d8c7f018a03d407f813d152d140e60e8191012a1df43308a7d1492283439e87c70a0601e465a816f1ba61fb489f8f2b236a2bf45608b0f160e13b42ab831920c2417c20b85eb2341142e7528c45236d12ae37c877d16361f2428587cf0e8e1d64729853b0a8a15345878d03002a12ac5718759161e1b8c3ae8e530e8e1df433086890e8a32d46e987dd236a2c1c3f989a3183a20741d485e915e215e4075818515820e9492b4d158efa19844478cb50e89) (q (ReplayFast.packedGroup 6 0x2a6c4b68acd0e02445c42291ff1baa3c4c8958ac30b762b1c5578d511509445e88b8aaf109644ae4b68701159a445454d8f131f9a2b1c5618ce318ae2a1288bcacd222a2a6c11a8ad313d2296451290831331445688b9115158d445e88b836f155e0dcc4b68709150a27a452c8a25097a380288bc84b222d38962d08e24a22f25b438490b78b662062854c65d008925b685b896d0e1e42a285bd0b7150a25b454d910b159a445c56391ff18ae2b0a88bc8470fc6184c6119163240142de885896d0b662b345658a9b0db6191c3df8aaf22de3fbc81f8bda92db25b45638ad3221627a452c8a250b66212c85b870f04f22064542836f097a2aba85bc84b221616cc4b68acd15a62a6c11a91170e1a42dc40c9083138a229c46f8aaf06e24b7288bcacd1596442c2d9896d158e2b4c3238ac308e246ec4b8890301162b242ba939f1e6d42de425910b15a642dc64b496d95962b3488a8a9b0db625b288ac7e70e1e2fc24b6d10b159a2b2c11a896d0bea4804627846701ea31c44b988e521060da24b6cacd046a442c2d087e715a62b2c4b680f50b32119c6388b5b138e325a4b6cacd046a2b4c841896d192d3c6e1b48f1b192d442e0369091159120562dd88148d4f1f5435383668ad307fc2b4905ea1f7153487cc7111be543d63098d96a1cf148c171887ca1af17c42f78cf31f0e433441250b78bea449a52fca5f21634c8494588728ad31f4c3eb8568a15f339441f50a981362b246ea85b3212317a4562508d916608ea813c6630cca02e23b0c76109553dee2cf8f7a875f0c8442a8851110249641d74f538b6a15d47bb80dc9c531564714400380063d4a809c81f26e13e262be902682fb009c0be4ccf8dce3e22179c01f05e52dbe3278cce873b026c5b742f785ee439a164c60f059105b6196901281c70cc41ce402181360082022c0e3008905760ae804482af055c022416382c6011206ec0dd0089036e06d804482d305a402240bd817a011205dc0bb008902b60568044803b00740b6401b803605b2087c01b021d044e00d8112a10b2a24840c5e9151941f6424863ea08f06f431d50438bf64c3281bc33317d1062e0c58183185115263f1854923ca033274ac1591d29409e9bb858719c203fc5435023831606241ab5013842e07d26cacd951bf201120afc15f00893f2e6f180df06a53d262a7843a86670cc41994e3d889a38f2241c5a5090515963e985650cf93c46372919292af26a44d085e716b62cdc63591d32376040c3e987d5211a255c72588809e1b17e493680709ddb11c42ab8d498c9e26546a44e058632191c36d8f0c98fb08d436d90129333266488948318c8e01c48a989c506460c9446f8d5506d220c46384b5386322d4a041c08101061de25a9c205133d2c7e18c820511fa4e3a52bc7e51762387c37786591e9216ec4b18c7d1dda0a7a4e8c5bb102502963f280a48213042490a499f9f560f04732492d8376295a41ac70f02f216cc425881902f20dcc1b7892c8d8f38ac42f85f508ce48020b2c1790b660592138ca6b0d9907be1f18ac082cb05e40b281ef0f121e1c4e841ef82ca05e437e87e520861e1c53581ef163e09c44cf86ce84e320d413843359d022cb2138c23f04e244bc2f293030ae109c60b3833483df059437e87e5101e435c3d681ef04e21b1c26341ef8dfa05e40b287e5101e1eb43c987af14d61b3c5a987e1225e01142b884af03dd2d4e0bc816514d620d60da924f0ae112263f28b9682cb05e486b86fd0fca12245a98e05002a274436586c9047e120402281650c1e20d2702c4850d9a09c45b9c543098d27464e8801496a705e48218e27012e20e479b8fb12499122637e8179163e122404b82411c0a46c258fd0431c4e18247e5448982f21bf43f28489206e15c47f8915d26a5274681b86650fbe059489781bb1e2227449cd857089131b2c364823f091202544cfd2f70ae1122600a8b95033612240228b5325fd24b641c8f371f62493a0bcc17900da0dcc2e090d6866b02548979037066a2c7a0bcc06d02f21bf43f28bf082f3411c04d817920fa45c449689f114c228b45788ae51512267c559492d925a2b045578a831e66409a496d08316e62b4c54b81eb125a2bf25b9d17116e627c45308a2d15ca267c5444b73a2e2408c50c8a4d13ba2a4c5438a8f15163eac76186490e9210fc2a78b72a0470f040688cdb19b245844698af920462b1a83ec06d20db16f477a506b8d9609b43e75047848a01b2821c7e5226d40de331866500891e6e2458cd08f333af43cc879b20230fe400a5005874a36dc1544ff585fe09226c8c6131b213f9642590de9fb31bd45ec4fc58922149c31c4fbb96023ede2f48aea8f2f18943c58d908f2b1e543cb8014975308fc5d44fb38dea212c2d3824519753e9e26891ea9f4b2bfc2a88ae89f332a8c2a88a9e9a731f5c3e9855715b22a8c5468d3916013e3691a8af09f1323845ad88bb11ba314c323823523760814809849b1f1912c657a8ac7156a2a842588af69ef32b6c5588ac3153a12c456e4f6995ea0d0c2ab8afe9ae703cc5838aff15b22a8c5468ac915ce35cc5804f67956e15445594f59812a024c3ce4c2d8cc630b27a7c3dd15913d360388ab49e972aa454e92a11541030e06180449e233edc7884f339ece2ae2781c4670c413b963f2831915753b7e57b85f91601) (ReplayFast.packedGroup 6 0x45b425f44d9902a1fdc4d08bd300d226a45ad89a312f21e6493e8ca5240e21ec36b8b0b14da4a543a889e71c562cbc1f384d919e6474c82e88bf0a364b9462444d9854246c440a887b0dae2c2c3fb89a117a638ac2a685f50be246cc2f685b10c764b6c2ef84d925f921ee12688150fee26845e989a916b61e6493e809907c620543fb89a117a601a44d68867194a481c95c91950586214c8e988c90d5b00cc643466b88fe19aa26cc56326ae469458587510f324a545368a39102a49f4652920707c6397c79688f9046e2d02150c6ad1d0212643cc8fd11dee3bfc3f989a1135a2f4c43382a107ce00cc40d840e854320547e88ef70d5a3a044d08bd300d212643cc8eff24fa26a45ad916f1ebe0a842be920723a601642f68887192d0a863568e81131212643cc8fd11dee3bfc40a927d194a481c8da87f308e23f8c4d189a913422c8c23b891716b62f4c63582a11d62486c951885f1c1a360c7238b27016a247c42884d9086e21ea356c98909321e647e88ef71dfe205493e86ad236a297e3f98471135226845ad8c6b1f42360a356c84909321e647e88ef71dfe205493e92070fd6184c3fd89a916b6476c41d80170f2e0f5c3b48015232a1aac356819108de08e48e9498994be262490a8e8101364b6c2a8859d2365486e35882ed0d553c061f3938894bf12643cc8fd11dee3bfc40a927d194a46d43f984710aae15642ad89a31352268496d891716b62f4c04d82a11ebe2fcc3588e8121ba45bc70687551e0242c41e28a5e93134854740809b25b615448d989890ae948567e88ef709321e6477f87f9135a219c4d08b3717a626a45ad87d7102a49f490383e322de33fc8648955232a0b0c9c24fd19fa248548da849924361e6480ccded225a459c7ee901922f5098687282608a93211413e87970a91486e90d8c3525b53f4690a91b50fce16bc7e891a51096302a7e8c799098248548da8fd1086610fc89691b29fa30f0440a879909821b6490a91b524fa2f6c1028fd11d95493603a92438a96419a90dc747242a46d43cc806d0fce2fc4060c0c11e6d485624c88150f3249f4238921525b6026c74083e3243627146aa91bb106a3b2a90dc09b1d021e6403688270bea4cfc79b5215902a11c43cc927d0aae212c90a8ecb2376315c4b58b5b2346271c3138e8112821f8c18c8ea9234948562ab881508e21e6493e82792346342449d893d138a189c74092fb1d8e4692313c3e300e118963128626a37f1d4471589e720ba217a4e8c79924fa20547af8ca5240e474c8df9253161520563cc881490af155c591479990ae3bdc3cc8489225e46cc31189d08f33215c77b92151d020fb43cc8c7923451e6642b8ef7048a46941db912f23661bd43f28b4b17e246d2294c8450fca1e64294883ca42b215c77b809b25b644bc61ac5e92365215e42b8e810f0a1fa491a921507b2215c74087850fd248d490a83b10642026c96d921b11ea23cc46f8c4311d21fe41c186d50ba230d290dc09b25b617b491a9215194a481c95c82c310a6229490d86d50fea268459b881b0bd2260c20791b301ea370407f8c23236948d6424922b9bea489e672883aa43721243a387c90f8e0c1c2a28ea5107a485242bc3e310ae46543fb48f9878a20944e5817b11f1215e5de8856990f0c34209485787c6481c61c885700f601f48e9485787c61fdc42b89ad10ce0b0a458c7ed190d215e1f188250fee26b4433885705c6206c20648578fee26b443389a1166e26a448b8c970bea0f8c61c869f194a481c8e98e0d0066068c86491b508260da4192832310ae2cac8d84857807633cc42988b1168e249c11d88570dd209542528419094d2d563c28b54a42b2b3c3a48acaa40f1d4c3a78b0aa3ef14cc91551eb8c22185400a4bd58fee2f54886512394d6318c3664eff9f86448a40acb090e922c42260c7f104f23b2c77b8b09102a08d41b884c1234a397c6758e809cbf29b44fe8a3907c62662260cef70b822c2458584c118b620541b9837125d203cc8d288d1067e11844ca80c51d02026c2ba8fa489833bdc40a896b11ba2c2493e837306e203cc26091a50ed2437472f911294cf158c53348159dee20548d98a6780da27462f492da902b16ec53388150fc63a04425827910321b54230481594ce274440a88450daa1c3c2308e8084cf0c8c77f41098fda49c42c9810b0212099a020c48b091a1fb402051d994d61f2a8e9d1cb16161d549c251cb8ea21d249c051bf8e921d5453a90b11621294e3018a52a36b2be43a48af4a3672bb43a48ae8a3632b7c3a48adaa34b4d9c55c51a395261d24547519b99ca2102643c59d091a164a04ccc870eea026252fc9a117a626a45ad928b135a219c52f89a2a3270c64864516f8eea2f1a724c319079239228b1c3e31f5545865ea8070a2bf17fc1f38826a16b19d485a515d8bea36ca89bc697043e085c681496d9cea0112244c96d09122b14897c5b31de922562198049198a15d483380c50a76225409150098b7629ca244c96d048a122207cc0f9019224de2b6893702453aa62e08c0a891325b437a8aaf12da1f944f48a59144a122456385a71d522b4c2f48ac918aa03d484192f11f55122624485c10ac617a4564809b20111226244896ca257121c3049330a2172d343ea8d5a92db25b488551178b4e354288ac5b31aa31c045cb496da22a))) (q (q (ReplayFast.packedGroup 6 0x9d662b8a9282e705cc0a888471baa0a2c75e83030f161ea413a8014851705cc130c78d19c905ce42387e313d6174c14588470fc60544409836f1baa1efc91581730136098412284890642026c5808af71522155c46a88dd1a76328c922426189120c8436a864707b209845518a8115420ef62ab915484c30ec41ec86470d3e0c8411a9111247223744708d3918a623a445d8af315ae29945188a8b087a0e0c2ae855f00920534130428b85161f8c42383bd096227ac57b44b182a23754387809b05160ef458085570fc6211c915848915760eac1ec817302a2204c6ea8375154e14dc58f88eb0c8a49f496182890e7e1ed47be8e52877b05cc32385d3108e1f8c0a88dd5245612241de8ab10e1e2a64292846708e243d455a43bd82a2375438781730ba6211c3f18151102637541de828b2456026c1ba851d0962184c4bf8c05190a0f5c07a924511ba0d9228ec09b0fc6211c91584890d5e054440985510aae1474309897f180a365c4b483d7025632242bb86a51f32333c56a46af95b22a8c667922c8a3b2b5c9b58ccf154112c632386d5091212c447f88a1128223f47bc88eb16a222ec5ad88dd119e11c48148c3f087a403c7af85db1726486c0ff820707b21454648814d1da6214c21b851d0845174e0a891fc877b1f8c423922b22e10a2e0a88ef482e71f8c0b989e3246a1e2c80f41738d7a12240b98ab911a2026c57f89fd147229b40a88dd51dea1c3c5848aa5166a237462d88e90f8a44cc1de92c3192207542f58ed282e705cc1eb88470fc60544409836f154a1efc547809b1dea31345848adb046a315c57a8549102a184c2448fa5190a0c843578b0a82e7211c3f1883f19ca1f8c94d415182e609145b381730f1e25dc1eb881f0b4e16cc31985bd01360a2c32285d322e212248aa8ad715e62b940a88af88ba716cc2e0809b21090ebe2f48a8885170a2c0b98b67091225dc1eb881f0b4e16cc31985c10fc61e1437a86cb04560ebc54789af02390ebe4bb87e302e61bd43c286c908ce0a2c5b391710f1e12241eb881f0b4e16cc31985c1109e0ebc1d58b4b13a10ebe55a8f3301fe265a145c17316ce25dc2d385bd0b82211c05292b706ea19643778785194e3b7413492f7198505ce2d383af1311054651889f514ca2ad40b980d10756336c46788d711ce23ec5f38c91070215b42e685d305160a3c0a843af96ce12242d385b30b82026c1d788dd16810ebe4748c870b4e2d9c244897707ae207c2d986330b7a170442387e30642219456e8aeb152225046528b1119de195c1d78aa71cf62aec1d58b4a875f03fc04d8b0114e2280451e832100922d3c4718baf1206048c74f90f301920ec41d74ca58b66169c5b384890642207c31989410c8a321c4bb875919d521966438b67091225dc40f85a70b6618cc2de85c11a920c844a0864f194a21945494d498eb2196c675d2c919ca3212643c5a716ce122440f85b30c6616f42e08c8715b62c24547847110ca3422643c5a70b6617042de8b670912321c6a48647103e18cc1908ceb1b0a49126a4c81f0c66237448a893b12d63e242fa8c85194a352446a8a869a93401c7c4864708e21b642c4921b12de2eb40d18881251e21bc23883211a9234240254d85990a17d47c44ceb92762d9c244881f0b4e16cc319858096cf25dc42387e307ee0fe46728b67002925de4f1897699930a7c67580970126090c66491591afb109477d4ceb9dde0a7a652cadf1b0a2a4a4cbc7d904be23942338e2e92ef265c2d9809b12ee2c0c53ac5e915d925de53a89770b66321e04d8fba94eb27442d385b30b8229d261aca8d01a22b9a53ac64f103e18cc04d8a750fb223942448b41a38a23548404a7586421222533caf30bd22b924f1c84704fa278a4bbc84712ee278e6728ebc93a3169c4c4c5b315ca026c048487ba0223af240ac5b31baa47fc897884b0a92308c30989692402124451383ff035625fc3d486408fa3314c6be867c8f33212c85b44c1902a0a8677b887b1d021e643e891a309821d2453a8a41194a0f8c15091a516a609e476542a193121f448d182a1101246c24c4c87b1d021e6440a8ef70fa2468c260874914ea290415091b10b861c3493e8ca5236601b496d85511e5a46941b8884b103121ee40a8ef7054246c43e88ceb23451f4640a8ef710f646cc42588151dee0a848d881150e1a1e643a38f130e1a15342de87d1103223e68c589fa90f7205477b879914cd205626c8e8101364b6c61a89890f3223e486c89a118d621ec26c8e8101364b6c15091b1102a481c2a688490b6218e48b98ce5236a0b6c5d291d30b0f155c2fd80fd0b0d262626c8e8101364b6c15091b1234617a48d985b90f3223e486c89ad10ce136474082a123621d1c2a6884918ba46941e086390c8633940de878d082a0c1c3e648f9854246c438884d91d02026c96d854d109237cc6729127186921ee26c8e81013617b496d44d98fe20a848d888150f3249f43fb89a3135226845ad8bd309b21b54018871101324b6c765915f0bda274226cc2a1236215343fb89ad10ce26845e989a916b6268c40a879924fa1d1c26c8ecb226a21ec04c89d107ce00cc41284130ed2278a43dc79909b244d415091b10a9a1fdc4d6886713522d6c40a927d0e8e0f142f891b30bda05ec2d892db082a0c1c3e587691b521aac2fa84670bba) (ReplayFast.packedGroup 6 0x364c52e809d00fe01f403d805d00b2016c62d83b706362e4c19f8b5703ee0314219845b08a61a5c795908f265a1b547878a6514a21fd423889a9122e128a0f1c6732061055660e85e9184e402c03e807b00b223a462d83b706360f7419f92c31922032c2b381551282227c46181e28af70edc18d833f018a2e4c0fb8cdb209e28ac67d8dd9145a28e42bd87f91a821b5436f8a291f2e28f22bdc03d1352245c2518a2908b216c42bd44a38dd2128a4a1c44d1d1d011e09d836f008d24de19787e0922736cc5d081b9021d23ee326832711f9235e3a791be916f0b4c0c6807890c34a243bb83e510c1151e2a38457099122867308ae4905b441404b91088e0f1c1c7a3452b86661f8224dc52b065d085610a807888bf114c81b434b8cc24caa14fd12d1bda04ae0958fdc82772ab40338ae310960a7c89785b3162a1b8424d8ce3152e04ec3f38d511026331458786472486117c2338ded1a3e14941a5896b0912006426087d089372b0414f912f162a38043808b0f0c8e2ab4102806715c61b842d983c11c0a2f6c45b896b18fa126c68f429f90960a7c60a8af1102b01b4521429f80ce2b8c55685a70b822a5c14f8b150dc204ea14fcaad00ce2b8c2e08a970092169c3198afd15e21f9437a8245158220b40688659053e3be421980ff126d14c606e857482772bf45d38afd01fe11c411a8d091b5a250c3ea88e5102904de39f87430a6213b2033c70d10961534450806700ee14349b94067914204dc03385bd0e1a212c40c854d120218e409d81cb039a3a9c6e48015084a32cc64084629143212c2a685bd0e1a20640338d0d0276190a09bc0670b7a1c3442588190a9a22842bb81371a192286425870d1e2644bc03385bd103215344508dc9026e4842450d089012e14d491240678a9a212c38685bd00a637242648425249a019c231912f1e2627ea033c84b0e1a16f46a880671975219604b92f6909f43f42c4484781b242b2421c65920e1205667b8afc900b1f7c3328663008a47523dfce0d175626fa3dac6630cca01120d3c3e70382350a07ec0fd034d1e3e07f89488f1b28f45388a0107c62d4a35ec77d0e7d174e06f80c2847b025c11e92828b570f1c7fc90688b331b7c4ca8cae88cb457c43e90cd20710eee229832e86ab0d545e4832e875b197c85442658cca1f820a3ca9907762afc1328abb0dbe08d45418a5513ca28843fc89a3135226844d68b5b17a62cdc433922d155e051c55b809b158207bc2cc8dc509f201a48cc919506160da43b48c9701f617d450d89db1571051e4d08c6b166e2afc11a8a5513ca0eb455a80ff0aae43042c38146875b26845e983ad0bea184c64b8ac0875b2afc4d48b5b13422cdc1d680f50dbe08d423283630faa1ac423385950bd21674559446587ae07bc3f588430ed24acc8f18abc875b1b7c11a836906ce0f5c0f787d50fd6184c7188d5a84cb0eec55f8a83153229544f28a2104ca0eb43fb89a1135a2f4c43385ab156a119456081ef192e457c61c9195061617d42e980f506d208c459385eb10a5174e3f685e917fa2aca232ca9915060eec55f8265075a1fdc2d58ab508ca2abc4c185e901ea308c559446595060eec55f826515320eb43fb8abf0b562ad430984650ba62d5400a45d38bd222c455945ab934231ac07f8557218235e42c390f313b2119c2fa8ac10fd216ac1eb88048b57235407f89ad10ce268c4bc8a5513ca28845a78369232a0c2c3ea822b04620adc0428b27157a23144298fa720ea1d3c39344fb99ca479400a43ad87762ffc55f426587762afc54c8ab704ca2ffc54180ff157e026c56085990ed207bc52a89e5144234fc8f483690fae0c9411582ed0fee26845e98c6b087638342c48b2708ce21443669051214e2ac2132cab50fda0eec55f8a99156e026c56085990ed207bc54185ab0ba619843f08f65062e1da452a89e51442012437487fb135226844d688bb122e2cdc4338fd31c96430c132822b167e119c24584a509460ccc28b84fb155e2c9c1d681c28ba72ad455f8ab701362b0454c8a5514422af43b987710b4a2ac402486e90ff626844d58bd3175e174a2d5cab7156a0eec55f8a9901362b042cc81ef150616ac8958ab08b572adc55a809b1582295451080490dd21fec4d089ab17a62ebc2d58abd0ee61dc42e9c8272526221a2d5cb3717a61fb404d8ac10d3e295451087170cc21f8418b8e4b21861b0a1ddc375077616ac7d98ab48b572a0c2d5912f156516ae07f87e50ac6153c6f58ac103de252455b86230912260c8c688e311be191448189c50b12209423387691d910eee1ba8a8315322aec2e9823500da2adc2d586bd1562357c55a80ff07761f8c56081ef1226276235ec5ab15762a0c54c8c57156a1abe3f391168b572a6455d8375150616ac5588c57156a1f9c2d38c168b570dd43578ab50fce16ac64e46af95762a6455c86db0892174c0368f67046a014c54180ff0d7a36b22e9ca99157608d402983751506174c55c86db0d5e16dc64e87e30fce07bc55a80ff06d223845ad8c710d7b119c6e446af95320dd455d8a831562315c55a87e70b42305a2e9cabb15063f345588c57156a1c047124599903e14de0f78bbe8a3b1b6c11a92891061117e2d387e722f6166430a91cd144e117c2bb44b1a27a0062145c18d074505ce2f6887482a31f8c0a88d5102e5)) (q (ReplayFast.packedGroup 6 0x252c53c86d314aa26268a68f2a93031b947aa88bb135241224a5c2290da6295402d807f00ba01f402c807b270a1cc401648f78c4629a2016c3c1005a49e2398c07f00fa01ec02e80590e8e472c32c86ef0d2d1b4e3698715848a29e2369c05b00ba01ec03e807f00b21cc49c08715209226ac4d68baf10ce031404e809f024e293495c80e914c217a436947318e2a031404e809f0cb21bb43fb89ab175e2dfc09380e514991c563fb89ad10ce3f2493c46d387c6309a35ecc1f0fe5098e07f8124845319841148a7904c629b43ac8f2b03ee129c3748a5d1b2629843fb85e9135a309c43383e32571129e38a87f484c702841148a79013a1b942539049135222ec131822b14161b4c3f48a7c8453091411486bd1e5229b235eca55049a19b435e87e514f21b948248bc1201d1af62538a0b04561af41e088bb11ee49e235ec2050142027412e42298cc209344e9873104520b5435e48158eb2265a398c24d13a6129c76a8693132d1c565e08f548da7028404f87f5135a219c1f18412894f129c37a8a78894f129c36a80a1013a35d44d488bb122e098c11586d50cc20274051877d0dee1b4c7d48a5c8ce7112c2bb44a78dda1b543f287ed14f2299425386f714b9129e02d805d00f601f403f80592702093404e80a30ff226a44d588bb122e2ebc80784a7086610fc5308579013e031407490ad1499163e51a910d146115ee99d8d688977196c38a43b3800a32ba1cec66121650e1e2f685eb10f104ee2d88c46814b311c03c4047808e0ecc2de84ba808f212c02383b315e204ec05288148277011c09d87090e622a5c1d9839d0b4e2bf407f8af115c60dbc5608319070d011e09d8047076607ac578884b04f237ec25d8a971582169c18c90ab15f90e761ce813a897704ec42584ba808f04ec3878b0f0fca2c541d987e70c662bf40238af1027609e43238ae30db211c454b805501fe34246d68f6f12750ed61088696876716cc09d884b0e1e203c02388188423084410d8d02870f0f046874173a70632020aacbc31a81000e0148879130233cc0fc8f1f019625040018f34800b276c0b9800518b60edc18d833f14662ab40fc83b3145629240148155183a402c280817f10b6446c4a583870af617cc32a8f90800b276c2b08173163609340028c5b076905ce3398c5b0b1e05ca339cc1d0ac2402c2808a33058200a40aa88e9063629141ee92c3192207540ba887910b633cc4c0894b0ce6250478f89888ce70b04339871d0ead15ee5198029183a402c28082c102aa33cc18d838712823c7c7c54173876a001618d8155146600a460e83b7201614040f18941058221e446288e918b60cfc2b38f8b02e617440028a2d0af60b9a2c7ca33183a402c16083b70a0200a40aa88e918b60c6c51583dd19220cfc1da911b13f6159c52141739466307480582c10a0200a40aa858f02e5290e2e88f8a9467316c5c949fb983a402c474831b12820f7438e92c293d7372c39f458f983a17b4805850102aa23a418d858f03c625021c3c155183a402c2f6838725a115ee60e900b0ac61d441db8d250a02055462d831b17662e4c19f83b517ea3e2c06292d108663c142ba88ad0b6a0e1c0028037143215ec10543878a02055447483b706360e1c2c7894093b7276c60e83b7201614040aa88e918b60c6c4a08bb3076a16ac88c911b0e3a47d21c3c6570ea20e1a4edcc1d076e402c280815511d2316c18d89db17262ecc19f83b50582159c7c58875145a163a4edc8490ac6276c4f1c6130b3a308c31e81ab2352423a4edcc1d201614040aa88e918b60c6c5c98bb3076a0b047c588750aae28c42c749d195d217a457f49bf8c8e2bd24d7ca4514122ca24a6c5e915d121fe32d887e907f109429c45c38fb620fa1c3c8e91e0a1c741c3458f8ba23c5c0ea8ed6870f3b4c1c341e38582488c0f14561935e05960b285db02a22daa25dc70f073b28cc40c41659186176c62d83b7013604ec2b089af073a2bc404d813b02ca1f948ab86fd0efa374c8fb91c124522a5c7da84bb0b8613ac2c7456198b60edc18d856100d9230e4a6809b0bb6230c62d83b7063616cc57885c1256924b65ca892c929b176c4618151160e16cc92e48c38bb61c046fe413d827a1a5a2edc8e9183a0c6c59683dd0e8e4b0c6488289129a19b426085db132e26bc575806d0c8e230c57349af8636316c1db85618b6615822edcc5b076e0c6c2b18cdb0bd2176c03689978cc21af22edcc5b0bb609e4842494d983a23a41ee8c9102ea2cb4280874706363e8c0aa8c5b076e2ecc5c9833f10f207dc4c087570e2e1304795894d0ac6159c0368eb71f75253660e8b2d063623a41ee8fa30a020554648817518b62ecc43c89810eae4b0c38e8065129a262660e88e907ba32440ba8b2d0a020c6c4a085d10be525de2e08d508947054453e415582aa29842518a79013e20e40628f428947316c1db831b1c7e128a461c5d11281128e02e805900fa01fc02d807b09464e040aa8a6118b6307480585750af210cc5c987f70cee26a448b85b12075128e0aa8a611186400c52e8c1d076e309c8058747013a01fc03e807b00ba0164051805b18b60c6c19f84a3018a191432c865b211e3c3c9c28a650dba11c43b58c8e9187230c2ab8a6502aa298462d83b7063648dc19f48c3983a402c18d89410c8a1d1c251c15514c2) (ReplayFast.packedGroup 6 0x15245244373806228c4522849f1492476c1eb8039148a00ec1b9449f807600e424f411f8d321a743ef865f0cba320406f8356807b00f4516884b148a00ec01c811f1492127e1f1837397fe0da208fc09b023d00f64258a4506e628840188a31007600e401e8e071472127c4d489a116b62cdc1b4898306ce0f8c51287d514921ac43f584290dba0eb4514859f1821127e4258f8486e7212c5228bff11690d765a482a500c5047e2f48a348063047c01881511491047e1ae8a350aae401c48189ab1f0900c61ae8a350aae00e401e85f90b1a240c4d58f85007a0d7451a8557007217e42c6893d138a15f42c7803d00760d7451a8557007217e42c6893f16b63124520811f006215f434f876910960dcc51c86d90db628a450e85bd0a9a09e440c88f90f9d0dce425865b0eb24b143e3854522121cf208fc35d146a155c018803b006e00e401e811f148a0dcc2c6893f122e2d6c63886b10d6628e4322864f0ed229043ac86950866212c3e3853b0a9a1284514411f86ba28d42ab811e86bb0d745228039007a1584514849f145a153c8604561807600e401e86dd0fe626a44d08b5b18d61ac43e98d82893f0d74522803b007a400c7038a3886bb1a7c0368839018a0d749ab8a21116a303c83f435d80da20e4062803b006e00e401e8a1921aa048c3eb893911210976425806d107216cc2a689010312419a018c03b007a1b540188a4506ba28e43238c7112d625c4629890304ba28b424f8a351ac23cda24fc031148a00f401d86d506ba28e46388971120600e42ab858d06e717e40a8804686bb00c43808a4484bb15f403740318d3e1fc40188a350aae1b5408fcc9b200d028e1919264814316c409d85750c8601e407391a6813f1bdc66582f5184102760168c6b1e7a04045e98f49104e1adc1ae901c80ff0a9414e816302b2138403c407d8126369203dcb2f0ac2270a02ec699084a2df202dc0ff06ce0da43eb81a51a6d009601680251fce013a02cc02d004a00dc439402d805a29440508a790df61e2c534806d0b66016452e871306e501663c58a69014229e437d806d1e6e10cc41c80c50e2a0974532807b00fa016c03f805900ba3c3c04e809f014611c424f891b113203fc08f4373814229e40168a510f320dbc1b9478b8e2a097453280a114f2054453e873181fe0f8c4a44715949a1c5453080a114f21bec03685e914d11c560508a790b7631741b9ca551fd60f0493c8c5f20fd09760168a51014229e438a836f14aa0c641b98a4d0782097447a88d3067e336c0628ded14c11c5638a80a1109629e238ac0a114f200b452885a721311bee0508a790df6091452a46fb8df61c5453280a114f200b4528809f07c6350c6d388f311e203fc2ed8bd3149a29640388e2711ed1c560508a790e2a44bc53047158df6028453c802d14a2169c3f286fd17ba295440f809f0ac617a45348c550c4603d48418da68df729f4050815114f11b4e3f484fa84c703ac51f40a184c61bec05044fb909248d46fa878b09f50286050809f08263a941eb83e314b229f44248df5215d1b3e1d685788c3b00145f544a391be2f4c6ff86a1165d098e13186fb2571098e633826318c90d860ae807884c701fc03e807b00ba016402d891912060f8c53e8c270fd61fa45328f0f04c629341b084a314ba1b744b744a38aae00b4528807f00fa01ec02e805900b6128c9c086d70c8e2c8c1ae87111a1639ba251c7db005a294430e85e914c10d862ab87db005a2944508807f00fa01ec02e89d500b2016c3a384a30faa0c64191835d064a29542c48d8308ea297442c870b115e0d849c044a39a5a29b403f807d00f6017402c805b0eb24e1458e87f684c7027404f826286c300b402d892f0dae268c5918c53138108a62da921101ce485a016c07b00fa016c03f805900ba00b4787822914f21b7c5cf807b00fa016c03f805900ba00b478780a1013a08a453c86df264509761e09278845308a495c83e3094508a603d807d00b601fc02c805d005a3c3c12688f5045222e403d807d00b601fc02c805d005a3c3c050809d264508a6370806714b900b603f807d00f6017402c805b04524e1412e831706c229543678a79078200b493c873111ea07dc73246cf86c22954367898906c2295412e831703ee0f0490192788d9f0d8452a805b00fe017403e805900f608a49c2890727010d8638a825d065629641b080a1013e0f646208412894f112c2b8436184ba093436a86e90936297212ec25d06c229e436981f700b6017403d807d00fe01644c0938086c308a402d805d00f601f403f805904ba4e148e58245005a295212ec25d14f219645bb425d84ba297437486d303ee129a12ec6d303ee0934050809d06c2252c53c86cf0fd21fb453e8a650fee26a44d088bb17a609741158d1b0ed229ac4118b2f221a17d452c909d14d11b3e1b0824d0da6196437886cf1d121e246e3494b8de219643f2917f0d9e024c6e34361890e2994240848508ce19641148e1509de0d843f287e914f229f44a58bbb200629824a5c5f50bf21774534436186c241b453c4361a00629842438a650a9e119c32c86d303ee028404e87f71352268445d8bd318d609742c4822b1cb229fc3b48a7d06c22092369c05b00fe017403e805900f608a49c286d314aa252c53c8907132e29b2483c2050dca241c6368f54932f)))) (q (q (ReplayFast.packedGroup 6 0x44c0dc863c80f7212c3808c7713a608443f187e50fb61a543e4845d0ed2007c11082c900f508463ed85b30b1a1c04108817304521a547ed84530a61084637d86a30b1a1c047e6884b0b6600843f180470fce1f743ed805519760ed46408575042206340c48643235615143de86290502395c115848921064b7446e88e31186240c3cccab5156e022c55846fb8d46163433687e30042011c3f387e51dbe3b9455d8a0107c6325c4e289cb11a6237c4338fd3133e074c45546a38b1a16cc3ed8cc50df5163601087e3008e1f9c3f2858d26ae1a8c383caf716021cc454846a38b1a1a8c387836f0f311a8e2c6935700421f8c02387e70d462a84551873115011a8e033858d26ae1f9c3518af5151e315c56d46a3846a1f9403380f30b1a4d5c3f18021008e1c1c40b8ad913da1a8a383c7e500ce16342d98cc50fc6011c3f380ab276e1da438348178c8e08d469c8471237625ac4b88c5312062f146848a8d0d470f8c43088308b1b1f8c01085b3008e1f9c3f285710aea10cc06280a3870e028c2fc89f913122ada1c3c9f513122ad2051c3e30146209c88e89c513862adc55d89e508922ae44b088df127a30742ab8f190b1a00b445783690d46465c34040a381fe1fc440b83e3104e27146aa8989156e2aec2248a8322a609e434c8c92806300c4051409d80620272016c02d070d000e018802d000526be01689ae83c700b40f14a1f805a446a50ec031005a458a50dc02d24dd235e01688d6943300c401690e28a3b00b428e4465806200b42324a11805a00c487349fb805a00c485849ef805a00c45a94999806200b44cc499f805a00c44cf4957806200b44ab4831805a20c24edc031005a435a490c031005a24824eac02d00623cd24e6c031005a3dfa4cbc031005a286a2f3c031005a179a0bec031005a05f226bc02d0062135a4c5c031005a425a4c4c031005a39a24c0c031005a3b0a0e1c031005a070a19cc02d00620ce2403c031005a201a25ec02d006212f20b8c031005a05c24b9c02d1c8925be0169362929700b4714493f806200b48d04939806200b4618491b805a4b4248cc0311a65241e018802d1f210036018800c920300b48a048f9805a00c479648f7806200b476048db806200b446d473580621cd2472c031005a361a465c031005a4aaa443c02d0062221a45cc031005a3e1a45ac02d00624a3a453c02d13dd1b0e01680310d852266018802d1da5224601680311f5522060188be290fb00c401690cc829700b4018814a90f300c478b4877806237a243ac031005a4392439c031005a413242ec02d1195216e016905c90b300c478f485580623d82429c02d00623b62428c02d1f150416018802d020920d60188858905300c44284803806221523d4c031168d1e36018802d164d1e2e018802d11011cae016803110f91c56018802d10b91c4e018802d10ed0216018802d01091a36016885a889700b443c4065805a019212ec02d10e908960168852828b00b46794137805a2d8201ac02d16b100863f387e500421f8c3ee87db10723cdc2d98137249e4e6c0b381450e8e00d416b82d505960e7c1128f770176498c0fa42259e6e10cc02388351fea1ecc0b4931b089617d4079872a828b1f9c3f280211e6e04dc92784330b6620e43f180470182051441a80671fe203cc2ee85f5192e27142608224828b06147bb92171fb602ea09bc7e70fca00842d98f370fb605143ac868d1eee116c72883b5226e274c09b41458fce1f9401085b3028a09e4387879904ba0dbc50f41458fce1f9401085b31e6e1c4c6918699028a4922389c7e70fca008479b937d211216cc3ed80531b92287c7f88cc51f6a372c748457b8ed220a2169cd571d190b263f187dd05a6320a09bc7db026e1cfc6e5857b1fb60b220a2c7e5028a372a383d2491e6d1bee3808c8109551a6613c8066836b1b845f9407b808e45c48418489036a01ec54c41b5836a2aec4538b2e836b08d468941458b82015c42587e702a21da47ac81cb0d32051440181b50c79190655d878d154d06d63f785c100ae072c02387dd0bea183c0dd81b9036a04fc83c9083091220ac4e288d311be35549b58d4b1ab2366c7468b34828b072c42585c1028a190440c46998396212c2e08371214a0514320c7a903721902339ce731e162a922dccb0d1626191c250458f8b7e2cca250c4a116250c163db83048ac3262c8e44549805a00c423889570ff1128656892391555127e1908ad086e74d4458a42b58e2212fa05bcb1b15a22c4c5868647229101be016803111d20c845978e7707da3b8c4aa90c90a46041404280b7016623144a08e1107120ad47b84039865e16e401c403b837618a201cc0e90ce500de1978fca806300dc5228bff006228f401d803906d2260c1f18a250da6292201ec4870b5a042201bc031147a44bc01b803d18d601bc516403d806228f401b8151149200f401683e3146223c44d9803b007227347b5911d165a369c47185f902f60b0c280890300de3e2a01ec245144100de0188fd9147900c61b9803d006228c424f803714721b6436d8a291826287201bc03114620dcc01e849f0daa3c4c51687e7007600dc01c8707101e28a42d786e11432287473d8a2106324d1224fc03114620dcc3f3849f0c8e445c51c449f9ebe25cc472803114620dcc01d803906ce0da4190848907c6) (q (ReplayFast.packedGroup 6 0x59455a88d5150529561028cb48603008452a42498632436a123c24704923fd41808ea29457196c738487b908a00846fa87970c4a21ea222ca2b088929662f4818494af0d94693812294ab212c6264a51a2be1adc3c64a4d838a1c4c45442f98456282a0f6c2f903d90cb632e84270d2901ae196806a8197032c069809089771d7425d45d79eb640844dc85d711fd20d641a908c94871dbc42e4a41934626843e28b3711c904fe09f8183018528f622588cc944712145b9425787820d1483480c51ace1a02127ca23160e061458287f7135a219c4d08b3717a60f9c7068033104e20945798413081e206c0d1876906d20d941158257046a093c3ea8b0119be1fb472c8afe9447061458287f70be22c1c4d6886713f2288c302888712b20f9418585ef00c9288e0c28b050fee2fb458348179422104a387c3c314c639b21aec6f70f0a027c91242c9942a466a0d8c66906b906160a881850912011c3878aa305922bfc4fc8f4f03622adc102831b133d06c63878067109600847548245102e2b9c80c81b0902f091442580211d521c3c03381850592158c6b94185830a2adc5208046830b28f4164870f030a0dc440b80190361205e0c28371079a44f442581b10a96169c83341b195e6011c3878aa305922bfc12281b114862c0440b8ad8830b00840c285b3182d0616164870f147a0cac01081851cea288a0c2c2c90e1e28f40c283cd154600845248a8d1f5a14ac3308b01109606c44098ad90b4e315c5794a49804229164258ea8830b0cac1a983511af612e403e80ef030a006c00e80da947b291455b8b03008e28f41228b00948b0b2496d8b030e1e2a8c57f8a4326724b82521c70f15460b2457f86e70db62b648368b0094830b2457f870f154627e41f189ee947b1c3c55182c922ee2bfa387c70102a2011c573802113f21c3c42582791a5e2a3455b896381a22622380c84b0b6600842d7c70f101d0fd68e3882486df274c6d142c990960b2458085af151a054402380210e0220444b18ab706de2a8c1fa8af318ae06c456c43f580421c041fa4963951a27e425e898915e63c4c61a42c98b5e2a340a880471762258c57985b315ce091416449638b4e2ec22d7c9630b5e2c024b1c0211c3e2a8c0a8804707c627e411a8999156e1c044b145af976216bc52b4a398f521f9251ac715209528ce5558a951bca3f0457047318fae2e3463587309463072c083813e945b28440a245919ec636cc5d086f70f0e1642515c065121528a648e8144944b087485d47618cb61d82132c32d04c928860228574937f4ccc5b4435581d20db410e83549203116c480499d804244524b8c07324aa0b345bf417182e2103a4a4c0e7031d240e32e865f01b524063b1869c91c72834500876b1409230e89e8db6885f1b542178672916f13fc40cc18110a1202e57a8adb01fe31423f3c49f11f91f963a8874f02891f8e00a8c6305f605b23dece230b2d1d964d08c6b13522d6c398cfa10b111c363ee8c01043a3204811863e8e0f3fac4c446fb90061e2a351cb0119c22b6234cc99d15ed163655a8557156d08467218aea811326fc57b403b971a2cdc88540218fce00841088e1d0fc6011c01d80890b1a27c41f183b503622aca2c6c5e90fc6011c01083e313f2022401d87e7042238741da81b1156d0ed644888df11ed06c62de884b0e1a019c1b7881881231ea40a2408980761f8c02387e507c6022434c8a9081131f9c01087e50fc6011c580878f15ed00ee3f380210fc6011c3f2803b0e0e00ec3f38021042238743f180470fca02240d8823501222b5c56c8a8707c617e47cd8d4d1f1106c63f380210fc6011c1f181b081231f9c10880211c3a00ec04483b50fc6011c0488fc1151a0f8c78643b5953e2a245728fc115a9022601d87e7004208443f1804701120ed41f1858d15ce190671a89488b1b1f8c02383e3004216345468f0d150d16363f180470422336407f824d0fce008470e87e3008e1f7439889f915fe2b6455b86470db211c41b7931f231a34246d68489127608dc89e8c5309e617c428ec43f171619f4160896e876b1f6c3ee92ed011200ec10880210fc6011c089908105930f8c07f8cd912922ada089c9f1151212f455940898fce00841088a66807709e42e0821100421f9401d8371109620647dd87e3008e0f8c3f3802114ce1f9c3f18047004206c436a870102261dd43bb82351c3a1f9404489f915fe2b645738647264e11c46d681030be208862f781b98e560512044c70100e227144b088df1aaa30fc5a6851d0faa0222089c825138a237c6aa81b92216044a0dccaa101562bd20d8caa102272a8c54e8f0d153d00ee3f38021042238743f180470fca00ec079807b07c627443238113156227b447c411382262ad455b8f0d1565044e18c8e1d0c8e23f44ae8bc511f101ee3208b088077015c10880210fc61f9c3f287db0e0201ec5be8b7f1ca21a5c20b87470076420c089403b839a170410880210fc61f9c3ee81b1027e31fc8d59285007506c600f87e70fba38240498e4f0361044e4058319008e12247f7816511ba270c61c8c750f864dac01389011dbd01ee01082110fba274c03d87470ec6044c45b80c51c760e948b88fef18ea202a03dc701109608443ed869500f60b349b982210a96007c22e41138b82212c02b87e719021d940e68221027e) (ReplayFast.packedGroup 6 0x103c1d88ac903163a4a30cc0a121ed129e2538a7089b306145828aff0fea268c6298c1d1e3206145828aff13f22c0c26c8d25116e39e2047c6f715ce028404790f7160d0d762a6884906b9023e0508db315e627e41f18b291342310c5e98b37143a209455b876926ae2a3496c8d3f06d21f5c11590fd011d14960c28b0515e627e471985f10441145e102825685ff129c51040a181422c1c2fa81851a3a2c12050c185160a1fdc0508ab713f2268c60e8c5b0a2e44cc83f8b2d04a305fc28082c110a1029e36f87f8814306145828ce504a2029c050813781e21fda050c51715ce0614582861919ca0bfc5798251014e17d44fc8ac90da613ec50a8b011606028456c86dd1c1e3164238864f135226845ad8c6b1fae35c4358876d026d028619588490a9a04ec050913d1b1d145e0c28b0519ca0b6c17f8af304a2029c2fa89f90fee2eec6a2810301e22b243698b0112e60c8c5a840f1935a219c4d08b37134623a41ec80f085ff061458286131a9e2c1a130c7c90c621f2a078c321076237fc7528381045603c2128c26107ae06145828b7310660fdc564832104a22b642a690f9013e2a8c59d8b0084a3061458280a704c22dcc419861315e60bfc57f83f715920c8417a82db07ae17d44fc84990dc61fe44d189a91342314c48b8b5b166e31ac6ff88d513063f5c081810104a2149455186f916021a8c746847111ca08dc48c851714b514960c28b051592268459b89830202040c46a8dff13f208b43d488a3076246540e289a484a33f5c3e487cf0e8e14ec5a387a9100621ac3c5846d0b0a12943e9804b04a219fa17fc185160a0fdc56482ff05ea1e5c9108b011606193c5bb8ad908e21494551870525592e163a38ffc96ef153438187ce96e706145828b070bea0f5c61942618376339420140a7814e0982514c3c113320c6498c40a7830a2c143b480a684c3098458340f79dc6430c07b80348e4b0694175888686c3153438187c680ff0a8c14e807f002a13748d783608cab1c8c392865509ee146c51484d496d7061458286e90dca2b648018afe96d31d4c1124b678d1a22a25b0cc2514412d66323809913f51c2e10e88850e152d5e979937296ab2c1c5a9c84908892d46080885c96970f843c64b4797360c8c1b14b4183aa0a42599c37d16522b2400289a29653061475f4b27887219d401888fc963f2c5404d8b00963b2bfc04d8b0e9503040c1b281a51a890cc62b6936101a908863fb89a108760882096c3190fee268459b8bd312aa268c62d8c1d128216ac2f8836706ca04b454585ef2182216c6a2412d8fee26ac5d789a318b60c640688cb502460944096426b866209aa53fc827170d29f65358e5894f31df43e54a718ae215d422a80e100f129b60288281219608fc00a8a6981ba28c2532c6dd1ae121561978d948f2f1fa472c46259052215421b867c8c1b198421444458fd61e5c6fa80150c4a4792000c0090002111220ac23907be0d8a1a0c3410bd617a44f88224868327e457385ef0449078e4d6886713422cdc1f0860d081d065e20681970829076657385f10bde30744fc894103c62072096c5f10bde316c5ef856d06820cfc85a81d9078e04b412e4a61935a219c4d08bd3117205141128825142222949604a5d8dbe08d477987f494b30f149a643d3844a0f4a481d0c314312216481924090e721cc0518b1290e7093489a88851612140482489a318b6314c1028a0107821d5419e9069068a0c7418f868102fe262c12e8aeb100610dc4398adc93a3316c759488599722c22439c5b120062c2410287f51346314c62d8256853f268459b8bd313463bc4116806e81e715d4062907e8147221403380d70b6600844258813066e09a414f80d701e60cdc2d9826913a221cc0a880470b660cdc383802b004e028a4e8c5b30042212c40780c12706394a363cbab1c8d16be01085ae81e7035c2d9802101e616be42585ae81e727440a8804710e6130459689b317a626e46aa896101ae019c0798a591aca2aa43638f4a94b32c2c36392a293a321cc2608b2d13722c244428aa720de019c079488581ae16cc19b827904d121ce4ce80d682270f044dc89c5103a1bbc2f687e481af0544023816513e22bac06b81130e1345ac284c3e31331044e3848151008e0cdc0b2802104f22fc40898ae481af0544023816515d601b457383c113e22ba432380d704f22a2447c83e30b9240d206bc16502a22ba40368ae70bd617b40238aeb078227c419b8a9f0a12019c65f8861264e2b543468145111a1bbc4e288d310e6035a377d15f208a1caa0cdcabd01a22a4a0bcc19b24b502be057836482cb05942b1824502f1178603b92d286eb1cfc8c487cc860310fc3738e7882cb0c042b1802102ca212c37790df0b4e17a40c2806d0cc21bd46dc877d1ba60dd483585e11a0a484a377c56318f205e60368a5882cb05940a8804702f217043778ab9109631e44428abb22fa02ac54c46ef82f217040b284c10602158c0a88047109631e4442806d24fa404c07989d1030a0c645c2417982ca158c01085e9030a01b40bc83750dea212c408426980423f920b2ca590602158c03681650dde00845f886590dde008466441658042158c311848900da1bbc1808151008e212c63c8bf11b7209a43b48165165d09a632c86ef004248ec76e826900b905964e289c311be))) (q (q (ReplayFast.packedGroup 6 0x45ac36d884b01ae2acc1f188611d5220c457280190b4e12c41e69242819b07b48dc8744811b03340108fbd011a058c04680211bf2199c1cd81590e86109c7d7808d004237e41cd866702b21d0c213832b0a49056672980cd011a05646e5408d80423ef4066808d051637e419581c70e5e1cb41d182d704d2113c2298079044e06345bc87830f421e943cf8575049620442598db084d315e42b8818d2011071e010808d019a0a2c6fc8269054615e422781c700f10a8e010808d019a0a2c1348df9065629cc2dd82a3053a309403c42a38cce1d0c213857084d3008404680cd051637e4195883901ce09a479b428b86661cdc29541c78fbe0ccc213932e8367039c7ef415d964215c2066c1b3066603345908f36819b06cc19980cd084a3cda066c15d05460a2c066873303660e6c1c7833306560a74726844f00f21a9c0e38948872b10942bc428b851606cc19580210b66212c90890de8517057439981b306660cac3ef8e9101ce06241458e4d04d315bc134428b8a66149c35641b380420234751815d053a37e43f08be903660e842d98a210ae2129c5a2915a836700840468ea31bf202ec41c415d811a3a8c010815d036637e405d83a68367057404687df06560ccc3a284270ae216ec5398fb10515057601085750af216dc22f8dae811b02341cc8021072e37e41ca8169017605740d986bb1ca61d0421491090af110a6942852f16d90236046839580423ef2046c021085237e41ca86670a621d1404687428a6310a42138f36885310a429846ad8b6618ea214c021065637e47de84291b3a25b406181b70d5a1aec363829d071643fa363c4b90e82475c89e46bb8f2a3dca356c73b097244f428285788a6314c4353c5b304d114c62dd853084d719a413546a3a27a269a345c0a3156519d636380708a77009c01483448a4b15c4804857889b3122456844cd808e2c6a048c4d3099a024216cc31305b11296751832b1c261d64318873d00fe30da1dcc6691ac50416989873c815f02c4057406f87ba21dc204889d044a0ac47ce400798720c84037800702090d061d6868b0d75098e3e986751941094612e898b11160cc2127c6652415076632e8eba830b1a9c2c44125863e200a090c7ed0d9103263a883b91cd902ce4aa86c28143070407d812080e72d9c6e0404fa4f6276a025c4c11eb500fe2a685a50c71000e0018ab700960f8c0c28b05007e1fdc4d6886713422cdc5e989a3183a158c4fc85f1104a325c61c804f078601cc2be8e0d0bde1494530808f85da3e6a039c185160a00fc2b18003156e1fdc4d18c1d13422f4c4d6886700960f8c2f8804f078630e464b881f13f2093c2f78145044a253c464860501021ab2027c40f103a1034161834110ed012e0c28b05007e1fdc4d08b37134623a460e89f9160e17c40278ad900e614ec0258af316aa17bc56483b107b20c844c18fa30706078c0a280b31135012e4248185160a00fc3fb80a113f2012c5f78b008097153c4d08c6b13522d6c48b89a308e2460436e89571d62342424e84a5020210d4025882910d901ce0278ad9160e21240c28b05007e1fdc4d6886713522d6c4d080a113f2023c5648b550da613ec5798e331602254423886dd12ae3e8455186470e1a2bfa027cb0710920614582803f0fee26b443380a10a9a01cc5798e33011e2b243698b0109320614582803f0fee26ac5d789a118d62cdc05089f90c7218fc2df81bd151a291c8568d1101924304879812508ea1a9c7628323006220a44a9886d0c0e013c11a805a811f0ec41ec90e9081d01ce2a68b07109216948b9400387820c640c28b05007e158c3fb8e6d134617c42f78c5b20fe35bc2b382c10006076201fc185160a27e40478ad900e62c1c01f8ab707822ccc56486d316021b7488183191cda09445b1403f830a2c143fb8ae700e62c1c01f8aff011e2b640c28b0513f2136456486d309f62d5458087db15e611c44ab8aa30e0a0874480826316fd13664fc83b107b2136201fc185160a01cc5838849011e2b6405089f90cda1b8c3fa89a3183a00fc56483b11eb6136496d83d726e900fe0c28b05011e2b6437187f513422cdc4d48b5b00e62c1c42480a113f21b4c5aa8b0115e6191c74684710ed2381c3b2884112960fe41fb8511007d18c689e845b0d360d3c2bc46198dba111a2c1c9cd0d61058e0b18dca80e70f8c4fc80730c322ca44d189a91342310c8ca8c53122e2f4c59b8891104a325c55b87690656160c318462186ae0d4c10e937e8b070f0c1d48ae7011e2b644fc881b1032286c27984ff00f203ac847835715e607dc3518685093a2bfc23384710b062c041b486ed0c411a8e0c28b050dc62dac57f821d154518c61f189f909b3268c4d684d9183a219c161881c8c33061458283e3011e2b6457389f915922ccc19083b1156e18643fa89a309b230744748fa28c33061458286d50dc62dac36e8aff15462c04501884280e718641d88073159118661578185160a0f8c4fc87f709b3268c8ca8c1d185e2142039c2af030a2c1440f808f15b22b9c4fc83a90782206455b832b00e62bfc37187f509b2268c3ae829d18a6320c39f8645087901ce195807300ee320410f8cd7147e0eb45fb408f95ce27e40478b010c322c1c1f18b29134226b46218bd310ce224467f8825156e2c0c3b480a10a9a16c417f863b037a) (ReplayFast.packedGroup 6 0x40cc4ef40738762103c7d18072811304bc7e18089026a155c3198ac726ae0ecc2c640899f861a7c3ea80890c8e27f43f989a1148231ac5d24135826a297c5618581195d04d64c88b22825f059400c812f026a3db4586416580321f5c2ab8afb158e3f0c3fc83b1134623a42e88382826b00640978b0d13fa0d0c5658af50ff217dc1908a40825f0064323812f134224bc24f8afb22aa2a52097cb3718d623f496e899106420d7c6c18ac2822300643bf88491b22056404a86170a8a25a441d87dd0c7218fc088812f039e17148d380750af247247f8883e825f1dfc424861710761f743ed8969039a04bc09a8e931ca63a4403f84e70185044604a85bf0222073c97e91a70316030c273847d0a71058e4d08b37134645c475a8b9082b3212432d877f0eb21cf40ac809b249615148848163244200541fc84fc82c70064424877f0eb2056492585450cb61cf404d854b09da36441b08163019a21042fa862b02ca057436a87051896207c319809b0ff2268459b8c6b1a964dac6708fba82cb1d6432d8697105a3b520b1c7e91db61bb40bc41598eb221fa0a8d27d21b2268c4bc872315522c2c84f8abc82571304736411780322c5c5b88b0c81c710cc53b407f8e7e01fc39e40cd90920b2427d40c186421ffa051c0191a6e2bea036cff30e81019e04d8002808f1d4c3aa89c51386214449e88e902ea415c6704021829e0e1200cc16502a2011c00c848901820f740108067156609140b28151008e01b457580030b5e169c2de8ae502562b52033c0190912054402385db11e623740108165018227c413c8a891dc6262408b8cf88043059406080211566028c0338c791511019e0b280c10032122454f80211566054402385db11e6019c56a83dd07621034184840f138624ec18d80a313e2069c7ec8ae51872267c4c0878b03f2031c08b9051100500860608165153e03345248a890b4e006424483b102a2011c1ee89f1004209146a8806d15d62ba400186a5015608d499388df0eea0a9c47a89c50ea6457c0e140cd8182059454f80c102ca054400c8489008e0084522832115ca0ec41ee89f1238a2a2446e88df183a23a447a89c51eb63e8c61c8e0d01c5030600c848902a2011c01085b3225e26744258701101e204c62686d501820dc484180cd02b2237446f8c53183a23d44e28e77187217d41b580031da23b7c2fc85ff21d6191c55089f515ae2a2c21e83b10385056600c8489064244447718f3b26d503062d9802110963134407912f01460544023801909123fbc55d83dd01823d6c3e189b90bea24f4066836b0f31030600c848902a2011c89780a307ba2aec010884b189a2ac42d9880f0e8e03040668003156a04ae238867481c714040e140cd909630646f7912f0b4215d4896812b2031023600288dc80f7079c8e1401980f600643118003019a16ba00cc07b01c6023400c8151008e05949da407b82b2038c336807b011a006401081510b66028c42585af00ce011c65e901307c64edc23887fd157a2aa4605827482b301ec0468af701c619b400c802102a216cc051884b0b5e011c55d8c4d197e2a9c6059013152203fc44a8f3681c71fc407181510999038e00c80e309820f8c0b189c511be24f44ce8019098205941f1881f00f6023431189f115d6387445088f715664da400c808d270e188c03d80211a564b52071c3e302c6270c60e89c51aaa0594046807b0032038c0ac81c70c462b9c4f88aed15d62b94958881d22a638b451785ed07860c9404841c780320f8c0b189c3183a2cb407189c51aaa01ec0468021133a118455c8c3d254505660b2881f011a00640ac938682c7059440f808d003220949548159933a4372071c9c3183a05941f1881f011a01ec00c881d03020f0c0718623270e2b9c4f88aed15ca4ac451785eb09a6454c082c03104b9038e2d986d500422e5a06bc801189101ee046801900421abc06b887b008e01ec071846080f7008403d80e38daa2fc203dc0d7003221ec023808d02b21abc03d81050b42130493e80210fa2270c64b85f5189e48046f6912d18ba03ac8b391cf20b2115417f83ff01c601e20acc0d7003221ec023808d02b212d408286af098249f411a86db07c61f4446e89c31e3505660ac81050b42006435784c1011a21ec02380d724fa0f8c0559349104a28bc4f089c5138613dc896870712c230744bc8433103a3c643918683030207544b74159820a1684357808d10f6011c06b807b18ba37bc80c410580321abc0b2808d10f6011c9bc80d781ae16842d740d7811a00840b285a701ae3034559408da25e059404680210dea1e146eb884504fa20f429492251bd61f3c299826d0d99023602383e30032188c0018021019a091437a8d51156613041e08bd911421f0a00cc08d003204140ac40cd82a2011c1f181650b4e0332082c65b00421df43ac884b258a31340824159803205440238165011a188c0108aeb02b245ac0b18a2b11420f8c64b89c511be25dc96b4163811a0594345415980321d6432d8165011a2cc4345401982ca0234010801902b2035c4258dfb156505660a8804702ca023400c83e313e2008437e815915660be44cc415980421832066c5c10c822b9200cc165011a188c00c8aeb0cc200843be884b0dea1a2436480cd0d9500660b2808d153e2ba44f88151008e188c00180210d3e)) (q (ReplayFast.packedGroup 6 0x2ac43fa89a30bd2314c5598d210b6240fa0dfc1bf00ce073c55d805915721b5c2248b53156a155c52f41bf80b20ab455c419987b6053c1c28383081a103c158828f0fae0ca40df819905b302442ec42ad957a073c55d86d71fde1af202ccabb039e2794033866d00e62af42e28aaf1fde171c559900315621b743fa89a3135226844d685eb0bda307448b8b5b166e219c7ad87511236089448488c9124e0b6454182fd0a7a111c1868049055a0162186c64f0022494217ec64f0eda2f1a16cc8c9114a045491682e1038a0204156c30d032d086e38283131fb61f24156821b05b10ab617e82ac8bb71b7452f45c78bd2019a2e2c0671576073c2e286dd156217a48018ab28b8b01cc0e78abd0c9e019c2f48ab31092111455a90030aae297c55845c1878608922decc6314f9083618d913a81bb257c24280510a9a1e4c1898a6d05aa08343e580dd146229aa2ddc1cd0c7506be3e981ae894b196c25245b98faa1cc22dbc7d5216916ce238895681fb070407e407f877201fa250c7ed094116be30888b08b5b171c314401b8b8e006a00ec5c7003913b62e384ec89e3171c27840038bc6000a2d3c5dd000516862ef80028b1f4cec001416982d2000a0afc15f00051396272800282b7056c001416182c2000a0b3c1670005137e26f80028b1b187c00145818c1e000a2b7c60b00051506304800289d313a400145398c36000a26dc4db000513ae275800289c7138c00141af8faa06ba1dac3e3076914c65c68fa08a5f16b494c4493964a124a0acc15909b114a60818b5081fb17ec07e40f98aaa03e2293ca37039d14964538508814b16c405245218fda3a2a283c70522c913f63748f3089cf1b5c72040cb804e032a0aac6e902a912fe2c784be89bb00a44ea44c38056262a259c02912dd0b462df82d0801b00ac00644b18dee288a254c65f0fc51286331922e847b024c11e449f8b3e19aa244c6591009117e3788e3c889f1bc426144298cc233321ffc36d0e150fde3c2879687472e8c13b416d8cbe05b21cdc66517510e5e3f6879a801f01cc00742958cb20a521c7cc9f04ed0e2e74c84cc86f7109425443798bca000a1bbc4591a510b760ed82dc82431984090401980323e021bac0190c410dc600c87e686d700649ae4361803228ca1afc019093d0d6600c89ae816f006405b43438032422a17dc0191f7d0be600c8c1a84ff006413f400f8032003a076c01901d90b2600c8e6a856f00647ff42a780323ce2151c019210d0a2e00c91f084fb006466b427b80320dea13cc019155509de00c8a0884eb006458b426d80320de2134c01906ed092e00c8ae0848b006457d4227803217120f3c01915dd073e00c8abe838f006454a41bb80321fba0bcc0191625058e00c8b0c82b32b347038aca826f083c9a7413588ea217401a83df06d1022623a80891731044600c85b881e305e436440cd92821f145a6855f0f52378204dc6d706322c8a044d21b0ef501ce07880190efe05644248d9100e6033461081112336026c0018afb15a22c342ab83d90c8e022487d84a081e31dfc0ac88491b2201cc0668c2102221c5c424919b05b6026c001881f026e268c4d480f118a62d6c4f48ac71596155c32386d7026a153487c8a9b046a356c7cf8e070a421dec016898c826f43643fc83110daa38647e14111803221248cd8b13026e2b32039c11107ae1dfc4248d910136000c03984fb0da6345441b8a0115ee15140b181c7134626ac8ca81bb183a2ebc18c8325103a2aec1e18fbb0bd217ac9ab868d0c7e2a4444681bd108d071e00c87f7162506ee4d189a1183a2cdc5968b4f1576450c7dd41638032026c00181110efe21246c880730da62bdc2ab84fb0fb62d7468a8545162605645848a0107ee1d1c3aa875307721cfc39e87cd06ea1f1c1c584e709ba09ec13b86d5015a01e405487f902de2aec4d18145063222044a040738032026c00181110efe21246c892b702c62bdc2ab8acd06422c4c0ac8b0914020f5c1d88073002a06443fb8e6d134626848ca87550ea62cdc6358941035f192c326893e80e704443bf8849256e058c56683b10136000c6c88af70aae0c8450083d7035e19146cf87d911fa03048aa88f311da26cc2f685eb00e506be00c81111626280c9644163813619842a081bb19ca318c17d82b70f5610ac283411180320f5c3bf88491b22056404d80030d3e044468a80890a9a058c24f8afb15a22c342ab86471282128446e88d5023a2a520b1c77f02b221241eb81111a2a02242a681630daa1b5c3e387cf159605963a383070045058e1eb81111a2a06bc3bf88491b222b1c0ac80890136000c2f48165158a16c40b141af8efe056442483d702223454044854d1b22026c0d789911676299c55081c3a24e43e467241af8efe056442483d7022234540448d910136000c0b281630b621fe44d08b37031717a48e241638032026c00185570a9a0f5c42486430c72419c0d7921d0bea33940c490f9237a0dec3a38f69125e268c0b18c531a8e0d620b2c54d109216fc3218639039a339472991bc825f1c447ba411d8e2201442df91448113364438b80190136000c0978115103e0224504849f15f62b845688b0d0aae1b641d88647023a03044a088fd11fe08e411b8103020223cc4ae88eb087a0e041c1814d02ca228c0a281c50562102a0b2c8bf0f52) (ReplayFast.packedGroup 6 0xc0e0b0800285eb11d43d442f382d21682150cbf70a9a1c0c5ab41d9848a44346ab81b482db0bd4181826082730dec6bf41338cc6122c21840d9892232240ec8577043e29ca069c4c70a6a4512061d313220d004e06182f300ce0a8c13a84cd01b2079c0e7831904ee1d443a7828b112214244c488d31e8a004c069890681871d1c06182f30542019c19582a304ea133406c81e704ee04cc2a782450a8224d42d085a702f200644f389c51aaa17c43f2885903a238b40b486d5065904ce09982750e8e030c17987510542019c19582a3099a0df406c81e704ee44f42a5839302da35fc7a0850f027205e426f8eb702d20c8c2f883a70b421f9461d8291917e0b6c148416d80ce0a8c266827508ae1414228800302d2085c0b68d6b1e5608ac36a817900324dba1c9d13d0a96019c2668289072604e42828002827309d46bf850f02f20064265864f1962279a099c74701860bcc1508067054609d426680d903ce09dc2f8891b074a0a2409c8d7f02f200643278eb713ce00c44e1841712f204cc39484cb000504e613a8067074a0cac1518427026636dc61b92851876183a099c32b073205840b481670cbe085c03588c11c720a649418351027204cc03c853f0ade18ea213c067099a09dc20b865d084e10940188bf700063adc0f6816702f21bb413843a58656019c15184cd04ee0e7c03e83a5250a12a40b4841700623adc0bc86ed1afe109489143f782c20d867438168858b0b141878da485e70364146c5e903cd086e0ad837882ef10ac7e3414f8bea16820a5c8eb138a052a061c0c3039e13641ec80d903ce09d4150866d000a23cc4e1814d00ce154400288dd0ea219b41d583d904ee444c11583f702f20adc32782371b32083446780d30c2244ca0a6c277099a22444f388d31451030e06182a082970e0c1c0814f029a1c6c1468145105617f439540c389b20d7c06c81e70e8e030c79585c7076209d40bc864f07b213344f385e9138a270c15388e90a820e0c0a485a08187087413c821f06be136406c81e704ea052c179832f0185052e1ec8179056e193c91c88df0aa2271403389e70999030e10e8217043e13641af80d903ce09d432c82f30296092c1ae8e15099a01e406f8935048a153c10d80f5018617a40af414b84ea03640f384d906be087410f82f307621d3c3a887471afe1bb413c821704ee12640bb845d01b6178442484cd02960f642a7821b01ea040c06181491c2223ac47488df127a3d1447991e91bb624fa179c7471afe1bb413c83d904ee105c22889b105e601e412287e902de153c26687e50436040408187a910fa08b4689421b9306030446f8719138a2cba0bbc4990e8e35fc219821d0dda09e410f84d901b2079c13a8277038e01240bb841708a226c403c824502de153c07f80f90fca030432b87a882ef071c6bf84d907b20d7c22e90930c16031452b80ff029724d412240d984ea09dc3a385630c1a092c1508177066e052c32c903d0dda3cac14a85dd0956085c13c832f008a05bc056908f06ea484448d8245227a071c44580ff09b20d7c02480d907b2295a0a5c17705421834125874702f2052c18b835f068209e410d821726ae071c62b82450b3a3ddc510421b868209f489e83cb079a116c3678e96829709d40bc864f02ee1d1c150874f0ea21834125827706c213641d883d90c2e1c145fb8355043a177448085df075a071c02a821b015a052c1158281062601e4847816f048a1f9448c915482970f643278dff11ba23844748b5b07060e0438d828d0d6a11bc235814a8c2f0f640bc8279056e1b8411a88dd16be23a498a436182f2092c1a082790dc208d430b80671092111427d82450aae4d5c1b0461782f209d426682a300322d7a10dc3d9046e0a3c1c088eb11be37fa0bbc2750e8e0a843a787510cda18341258277039e0a2c18c8177099a019c424861709b20f3c1ec800511ba186c89981f71e5605e415b8dff04f208dc382821b0416240403c88af02de112a30dc4d904ee233c47383830702053438e828f123621e41b846179092019c18c84450da613ec12281790fb6155c776864f11fa09e4467813d8e0a04f20bbc3190ea219b413b874707c614244c4899f112207dc0e988df1e5605e459e8b4d02ee184610588ad1235097e327847104bd183e6ef83788c1b400c150460b86a60d5c10e827a85e7196437682f30d291636199801518f643442c646098de619643c4824106221b343e5837b0d29179638285de8bc708d467b45df8cbe37da2eec65d08a61a521a0c705043a2fdc1a0869c8b8b0d4c1a880ef00f516360b483a68a730c640e7449383b201121c2c4cb0b4d01ee25c8db700f50ac643e8824807b1bdc01e41bf8b1a14e400a414b9006052a0b2c6652655008638d802110f90166424919a808701640b286630fd2073c27d8aaf037e329c1158042837f01643c281650cc6007c3f481cf15320d7455886e905621bb46be8eda82cb01643f484fb155e21243c281bf0dee15343e381650f9d06fe42480590fd21e140e78ab1037e2a6437482b10dda3b6c6c88492856301643f484fb155e01cc0e782ad8ff6268c60e804a837f2ac402c87e909f62abc03981cf037e2ae42608f5b0dc636020dfc8490fd21e14733922680b301cc02c40cd86c608dc51d80cc80b3073c55d805915721b5c0338abd037e))))) (q (q (q (ReplayFast.packedGroup 6 0x20aa04ecac115720e1c06887f7134626842f48b37013a1fb42d485410caa059407a9230813b31ac59b8bd313ca045456085e9183a314c55a879b0be2294c2f78805049a02742fa867915621b8c21f879f0eaa131c40e480595321b942f78ac117a631ac55a8a530be22cdc4f281150bd2314c04e85f50cf22ac421f879f0eaa080c342479f97be09740d7888b1faa0cc233ccac10efa198438b869f0b7e15342dd81ef1ca6162c41286c322e2392a32ac5410b2d16de2a08164870f0e1c289c4c1005d0e1e56087f71346314c1c38ab50f362af455c89e51346268460e8bd318d63d245298f1913b5034606880730086171c164419b8dc62b52068c0d102ab133413b81e7039e258c0e340d182aa03444f88af1025b11ec3fb40d182aa034454788d121c10346096819b073a05540688a9713ba2a1c7c9847b98862872099c4eb0265034633087ed01a20e8c3fb89a3183a316c83085f1217a1f8418b8d5d04c619e442c833b8bde05120cdc155033627f45858b0f151e13043fb8a071cda17a44d189a1078e0f2462d897917a62cdc2f78cb523261314225814510fa23144118b410ca9066e0aa812d09820e8c3fb8e6d13460f1c1e48c5317be17a42f78541028a2cac2db819b150e1b8c19d4155825a1fb455c8ac115661fdc4d189a91342314c48b8b37070e19843be839d0bde055437c8397141608ac2958ef1155d0556558843f0dc62a0c4f2857d0d3e2a643cf81551be2119c2898925124e2cfc486822b08f6300c2a9820326c208921c3c3870bd22ac43ffc54116551fbe9748e6c870f2ae42608f3319d904b609681cf03ce071c2668cd9048904b64028829100a0e1c4fe812d161d0e1e40287ff070e2a5c00787ef15590e1e40283a30fee268c4d08c1d18b62cdc63585f120c220b40688319196a0e1c1318ec4905b2a2c2f786f5105706bc8d648058ffe2a0c55a879b01fe43043fb846713422cdc0a381ef111e08ac1b447ff900a1ffc414c9f115e22a2425e8ae48fff1ffc5878b190c662a5c32488288fff130473683a3078e0f242f781450ffe04b65478af50a9e03fc09647ff8b6e2a4c8ef8a8a8b6f1fdc4d18c5b17be034485e88590ada16dc3ff4829863219e2409c5f10985204612e89df10050b261e082c8901f130459648058fee26ac5d7930913422f4c4d18c1d15722af45608ab315062ad43cd8f190f7e20067a489da8fff19e42f8831d063e130a3fecad30ff72a1456387f181fe276233cc0d10cf11fbe4e88a5489a31dc42688c611c361c823f3c7711b511f8e89a927d164500362d884c88003000400647df88a63fb23e8c17706051f3e3da8e628c3f187c2d081670029066e5858adf033621323e6cacb158a33b456147c998d62f4c73b92ee8f7b41641bc47ab8b4e168404393248f4b2bdc2ab93768f3f2a0c54c8cc715611e6e559854f15691e662a88e548f2f406c2d34621a04e15d21b1c55701fe2542105c225089618843c688af06c608c410546718dba2b52131c67104c51716195827b0b891d36327874c8e8b1df43a247958a4628d23c8d0c914311e0e11587458fda396219dcc530e8a362c5ef86490ad221644a0831f098615b419d92768e9b268c4a089a916b626842dc8fd504ce290a3a5c6490e9a080c33f47458e961d12015c02b004e00a48a389e487470e8c4f2477f854620923bdcaf50dae2bda3b2caf521ba44323a2cd8b02891c7e38f83808e8710fc6f8474195d22b145728a9f0dca409239bc58113d502ce5e98b3722be02ca398d19f15711cbe576864915d11cb60b385810b411c762a085928e37071453142bb88260aec207410191be0d7c47f93550c9a192c08047199b82104a386c4870dfe47ac595409d8a9e0272385c58100291c060af85a08dfb1bd44c890c88deb180c0818d448de72a0472586bc8a3b1f5418c83231dfa1472378c0310f1515ee46e876911d247e21d5c3dd07560c6c19e9205119e0c1c5e9857b0f95049618e81248d9f07bc41246cb99aa092a364c01110691b1e0ff8bcc8d7b021476641658fda4cc42cb848b02ca388a35dccb70b4d1ad627180030c2f185c0b38dca8d5f1be411f86cc8d5b15e47f880028d4f3ccc8a98ab48d4b3fc48ad87428d3b15047f985a6831b07bc7a64187831a061c31f85788d2f075c2594695951601c454b466b8cd62a5a345c7ed04c91a2657186e3161d19ae56988d515f9195e5e586848c831b5c587463f80063c8c2d0462b8f6a1642272c3f900390e6627283988ae703a42b9462996c201e22b9c4550ae511b6300846c8c4700647468178834b3b1c4d140cf834a033a310c3df1695187e27485a689db007c7498b7b00ea13b230dc4e30e850a3e4748f050bd6157c2e8825d10060a3c1c4461782c20fd4749816887eb13ac333873c87e70fcc3bb823907e918463328da08aef16a42bb453f8cb214fc6ee85a6872716a48f583930fda1ef2307d359002a16042d3446f8cc21e44237460d8bea169a2f0ce930b161f6c33387bc8b171cf45ae84e300f115de8f5899a8a7f17742ef82f28a1f2f4c7a48e0d0f19131e33e86850c9a0afc25944918fda0424020859688db11b42c54101820604041ac447582b61682237c4e90e79115e32c8ca888a301e40b085a0884f03c42d343a589d20e662b785a6836706cc90b43938b5218d2196c4e30b4d) (q (ReplayFast.packedGroup 6 0x3742648455270601e20bbc9e5134626848ca8c1d17a63c647ad8c97104a214455785f50ed213cc17985a70b421abc0b08e9302ed08ee3a384c10cc21df439e84e308de1be42a68a79241e0c4c00a80790b0211d20eecab913ca1fd44d189a1232a314c60e8bd3166e3c6464b8825187217d43b4847f168e3d6c55785a102c2127477e84b30cfd064e23e824d15822ae44f2800103de07743718ab1047614744e289c31396237c60e892b12f2219c78c802d1eb623144668193073a474455a41938bda27942f5825d028a093455e8f330a4e1da443e87730e1a17fc15d8ab50d4e064c2ab832506460b62293c7230e4241d426980311fa51476560818d22ba325a11dcab90dc62ac456084c1073a2ef40c641dd83de2b044f2869f0fea268c4d08c1d17a62cdc78c818d192e209401687ed0b3a17d4459859701ea0da41b282ed03ba08ea273cba1231e29aa23ecab9153241244d08bd31346307462986e515822794000856308fa07bc78c8c97104a30e48ca85f50ed211fc40e8fef0b420584231849d8c8a3ccc729807e88ff2cdc5e9869f09821d243a98145130a1de416d89550c3e45c223ecab9153241244d08bd31346307462986e51582279434f8001031a07bc0a38f1922be1fb42d78c39232a00f42bb8ab105b61b0c3958649087a0512177cbd305de21f48864463830219fc77e82bf10a10bbe6358bd30aae01c48868a5321da0bbc35e443f8a9a1bdc3e343c785f621a204ecf830d05000600081e70b8e0272103c96110261a0a04ec3c7000202740b181e7040e05e4266864703ce073c13b843f0ace262221fc1cf11fa26cc467828b103a19dc19e43c7800214e2103c4cd02f2058c29c81cf040e191c2f781cf0be209dc14583c70aaa154c12e88030ad207fc4b589c3067a026446988ca878f191c4a088fd11fe25ac4e1895d1122026486788b8840f1d541e3820713ad0f2642f889713ce0bac42e429f8dae1fcc4d4891713462c8c82f831f053d0b260b785ed1ca6150430b85a0853f01940a289290f5214f421b846b0939068636b87f313522d6c4d08bd30132268c60e906101361f5c0d080d113f506863018dab0342383a000c00115d20274575821115660a7c578807305910a7e36b89f10fe6268c4d489a1183a2d6c5e98b3720c2026404d87d701a2464c4fd40cb8ab2156c06540d1879205fc5b140cb80ca051448587a908861b1a000c5c7013a032c06889fd161e0004894829e825f05847298616800300042d2809d0196034458782df226a1b542a6812f00a2257c3fb84c908fe268c2318c1d000a17a42868acb0d6a203a097c5e902c9000604e80cb01a22c3c16f91350daa153424c8b09000216fc028895f025e1fdc264852d1d4e11f44d18463183a00142f4880f06f2143430b8aca80032bd454787f70be2268c2f78bdf183a316c615843f0ca2194c000443fa35a2bd216fc9fd053f11ec3f941658a8216942a6812d8c764bf42d040018b560002068c0cb013a034436b8b150213280409640d1813a032c068809d0fea268c6218c53180e2872068ca0d162a191c49789a30ad21fcc4d18c1d20c2314c2f890cf028a2164591831f09860b7c5e640cb813a2ae456084490e622aec065857d02ca2ac421f87f301a22d944d189a913421d1c3a98c5316b62f4c59b928b09ce16a42f48541053e09340f785f114320424864429f822a26a45ad857d1532149c9ce829f08ce1da4557859507720fd471144e795762ac439884490fe626a45ad916f13422cdc5e989a3157210fc5b28d35058227945418147049a139c3eb90c30be227ea273c7f31346314c4a085f10a39059655c8ac1013a1cc455d80cb0fea0fcc4d08bd3166e059406885e903fb16942a6857d158215042dd81ef1ca6209450c8769219217848b84165813a1cc422487f513522d6c55d89a117a602644d58baf1572268c9908c1d093227945418147049a325c78c85f1004a4a4c4fd4109979a4774160869681a32ae455d87310fe626845e989a916b64a2c4d19321183a11244f284c12332139c40e882510462f442f882bf10b5032e4f28ab50f361fcc23b89a31352268460e8b5b17a631ac2f88a5313f61d540fe84e6813b02740f385c7013a079c0e780d1105200f407683190b521fb406582790df2042402085e90ca9032e01e824b0b52073c0b180cb0fa615446a98541076e059426c40cb8dce201410289f31056193432580ca9057405478e4829813a079c122854f099a073c0b1827706320a8c4c0889111f2267c831864b040e032e2f780ca900b08143aa83c7171d19e62668277054627ba04ec0d1013a019c02180730da61e1442485b70cf22b54574872f158a1b8c18d88571b222b9233cc5c7013916de42485bf0a9a027c262cce50c71027604e8af1156627c4096438793e2287204ec09d070e034426285a9007a19e433987f9134600144028acb0bd216da402c09d01a2131401e83870cf219cc3fc89a313422cdc62d8c53100a07ac5718aad040a3c9c5c5881b20d120162d487ed0bd2150432a816501ea410233cc7ed0efa1be421486110725131604e8679161e2bd42f791ad0dea1fdc4d189a1183a316c5e98b371e9217c42d584c5270119e604e83a30fee268c4d08c1d166e31ac83085f1025a2bf42f786788f3f1fdc4d08c6b17a6294c11046798a2a) (ReplayFast.packedGroup 6 0xc6419e889100260bec47f8b2d1b861f0c60e857f048a16743f6824882d7009c0bc82bb099a073c0b1827706320a8c284899f0d4219dc0b58824867309dc2da85b1038e092c82786248577009c14584cd039e058c13b80010ac60aec34f82a30cf20c642848989112209e44cf896111be1be40ff80af067a004c13a82fb0cfa0ce447c88f3083a1b2219ec27713120314284822b14161fb490882df848a12f40e342bb804e13340e7816304ee05e432382bb048a0a8c18c83b51122156446f8d551b122392164c7ad0c750aee01381cf0002133414fc2770b3a1c1a12bc08b049508be43e8ecf0e55049671591fb138641d4987402b8eaa2da2013c02b004e01cc26087ee804f009c0158b0915722c3c092822f21ba49f458584c1101e26ec4d9897d17a61c843b28e2b09961832117cbeb0e2e00ac0928af5161e009c5848ab913fa00042b187f700c330745968501000a24ac62d89a1135a310c5e98c6b10ce22444fb8e0d00d21e34395891f128a251c451875700c2298c16085f3038a374426b412580564ba4587802716122ae44fe857d045e437493e8b0b0982203c4dd89b3137a25f45e988670e4201a47158f010a361e2c44384d30baa049447e422f97d61c5c0158ab913fa307462d8b2d0a023a14899817f0582287a0d0c7f51b52268c2e5868e813725045d680890249020e3ad86b4805700ac02180730a2500ae01580270002158c04186d70c8e1fd44d18c53183a316c603812b03422b045968753013607f6724885081371b5c3fa89a3183a2cb43a9864718a604ac62d85ed04ba07f457e859d04ae07fc04d41fd8dae1fd44d1864719e9068612681538dae1fd44d08bd313522d6c53d89a32642191c6298c1d025626b4433815100660f9c8ca8a3d0575054636b8647013229ec1178b588107009c58a8beb004e2aec50080010ac630748308b2d0ea6020c428817f1311020e0138abb183a2cb462d800102a22bdc2ce80830cee44ca041cc1d20c2280459687530bda1a3444f802d131a09741128c5b0782446469280051256314c3fa8257134226b462181ff17a6219c44888791e020f944a08f0f063e04942fe808282a330741e08d250fee08044d040838fea36a44d0808317a6054c52884cf0bb104ae3aa881d057e19fa065c6d70fea26845e989a916b6268c2f68c1d21d61b5c3238099264227ec42989fe813721e4763402b8256009c89a80010ac643644d189a118a6307462d8c6b180e41840158b15155a191c10290c50782095c19e880d0b3a16c43eb885115fa2b8c5d2829e805704ac015802721b2268c60e9061226a314c60389ad10ce26845e989a916b6001400081510136032c54d82c907823c045ac40cb8b3a07f204dd3210c8e026453d8c1d20c2158c16f820503fa16d46788b590136069c545409b8c8e0684065809a85bf30748308aa11c1a27ec117c72b21e229620fecc5b18a6145a0a8c873154d04ae0158027226a00044f28ac108922aec54c87f5134626a44d08c5326422d6c5e98f9f251604ac55a859d02a21a740bbc7f513422f4c37785ed0289054656087f513522d6c4d08bd301324a2c54c89a318a63e7c59b89e50e2e07bc0a3939d192e46540fe85ff132d04ae56087f513522d6c4d08bd301322a644d18c531f3e279470689fb03de4652068c32506462172015c0270002158c068802a81bb051404888bf04e50346260927d226a436484f89a313c20ce4554402b8982009c89a8ac115762af454c91990fea33f46d4815113462684119822f18a630744bc8bd323ba273c40e8b75104a0dfc4904027804e01cc3698464804f0b7c5068b0f005605dc0008563004e2b8c37187f51346314c60e8005067241845698b190256003c3a38aad01a22072013c02b05be009c00780dd08cb13047a8402780560b7c5878177155a009c890443fa1060a163fb83a31886224206ec0010e5a29ac37c80dd0b621534096856f002a090418886ff199609b414284af246510a6188826085b3167416c43ab87ca3c8219ac129191903468628818804f00042b1874709821d543a9812b1fde45c417b867316c60344013885085ef19843be873f0dee153421f87cb05ee4622177c18f0c5e1682095c77d08de0fd481583b90e160bca015c02b05de2c3c9748001066a167416c812a866b2bd42fc8d1c85df00ac0bb800105be003c58c864906320cd44dc8c4311fe1fd42ab86e315fa077457142df8fee05dc11dc9a3188608ea16cc6f90c6a1fb43be8dd30852184490f91eb231e165a11dcc5b143a009c83f420198d62f4c2ab85f9221a10ec52986b70d79077637c85b10a9a1e4c1cd84e70e1900be2c88ba10b3e1882015c17700562c3c01787ee819f31ac5e9855705de033c038402f93fa1d1c260871705be1b54339839d15ea17e42a681dd0a0200ba0eeca79154a0abc1008315075640ac565402f8bda287a015c177000200ac556838b19722ab482489a3183a41845068c53218a17b412e8c5b040a0f0412b9119067a1a0409284370b622b8a015c177005600ba0c9d15f032500ae0bb84c100561b94339866f13c20e74550855711f100ae3fa89a31886314c62d802b1439064e43e8ecf08c9003637b854d001905de23e824d15822ae4000819303de07743718ab104761be42b1854d0b621e4c0bb87f681bb16c42a686f900a2))) (q (q (ReplayFast.packedGroup 6 0x15142b780c30b4240f40b0897100f10c3e2a68a6b0dda19641878053089e38540b5897100f20584181831f0b410c3e8018a6b061e005430486ff0eb232043b187d0861f47842b78399047e0bca13fc72d01ce09fc1e482f194d619643768015070a0c74061816d02c20c0c078901b0fba1b3489181ed074d05b63768659190209840b6882f061e0bc43ee83d5073d0f26376856f01850b1616782c4818719642d085a702c2030a1c2c31d0dda0e1400a82410c1209c4640901b06050e162b786ed0a7e16840b08c8084ff29ac07386ed0cb215342df845f04fe38544b8816b00f216ec181831f8ade13ba13fc5bf0a9a1bb44af8051090a132400a82410c120c44349827e863b1bb432c87ed19520c744d8872d0dda19642de858c863b1bb432c8ca90fda449425e41fd8892009c000866d087e279455781fd1fde0f7410a85630fee39b44d6919510ce0b0c170c50110a108561ee89e5156617bc3fb8e6d134226b48ca8867042a0b0c50f421598d62f4c0648ab513ca2acc3cd85ef1e9217c4529822110a63c820fec0010dda19642be806f15061fdc4d08bd3166e2abc8b883ed12aa240a073d03d0b6a05cc2ba8f2b1ea6039c10a406f8fda16a428580410ca9009e037802704ee073c266817903ce07f4122854f076907f6013828b02f213340e781fd0afa150423e8275002600643278b2d01ae26ec47989c312fa3c0441288230e420f9420e40d792f20e14390402783fa01bc0008027162a2bc45068ac10782035c57e85ef0fee39b44d685f110ce0b843438b1885c31d1c33687170cb60e9430782e5143e138c2758015055e0b0c2c0807907ae3a5417940d797d615042d0812f1632316c560905b0632159c4ca402780de009c4f28ab31576035c55a879b0fee26844d68bd318d6219c2f88a5300d208841e18e6d03de0b0a06bc02703fa11f48cc8536804f01bc24e802701ae28045888aeb15ee0f042f787f71cda268462187511e92232a06bc0d70fee268c6218bdf1266287206bc9f115ca2bb43fb83c1134626a44d089ad183a316c5ad8bd310ce2cb47fb89f700d23834280808510a223340bf817b067e0b8418e831f0dbe0f22013c109093a07f41be806f082a1fdc2be89a3183a17c44d6886713422f4c4d48b5b12f2316c6218c9707822cb40348f010a76286444380271042146c28f864f1fee1f9406b8728882b15f49c392b115da0f0420a8ad50dba1fd46d489a9134226b45ad8bd310ce45bc0348f01110d10562a0854d0b4a0f8c20a44bd8e5a005224ec00103fa1d6432d82e508ff0e9400a85810c3d04762a6811c88fb04bc2a085a088cb2b7c6288a9283fb07f42668449958210b630e8ad283fb01bc0fe81cf02f2079c15e84d8883b146c44342bd800a270c47983b704ee17c446d83dd165e3c042078c390eee29320fec1fd00de065e7f7819713ca2acc55d8aaf156a1e6c1ee87f7232a39b44d089ad17a6219c1f782c30f3d065e30e8fef255e2b344f48ac7158a17bc3fb84771cda268c4d089ad188617c446582c1057a316c5e988670e1e32d40cb806914990f3e16189e7143d07f67f781fd079e2aea20ad04716790f3e557857d22e21fdc19ec3dd1342078c5e983ef14310bbe97e863a850b2b340538a9a83fb1fdc4d18c4318b62ed450e406f800201bc266828b03fa0cd400980191b9e20720fec28b0002400c1258179039e09dc26c83cf06360f74002899f130223cc48a89c303ee03141df8f01165e15d41718a19003216d4238865b0eb20bbc7ca833c80df0004801856300de2c545068ac115c61b743fa89a3183a316c0028b2d15a6140419a8b190ea207f2037c00100de0a143fb89a117a606ec64b90b90bea3d4c2d087df05e50f1e36f86dd1539018603089a286ff2bdc44b8af8866b0a14396865b0eb2372c0dd83f50a550a16801859d211e1504102837f0b4e06240d980871fb60cd42ca42058b3a15043d5406f8002400c2b1866d050a1fdc4d189a1135a30744748bd310ce08144f28aaf156a3fbc40e8e0d07ba2694280919500de1032102c2050e2e268c62d8bb5000a2b340308ac6876705cc2f28f5285df1c1432d87591daa17942ee845b0a0e03840af82ef0ae90a1600090030b3a423c2a0917121060dfc0c485e5050a2aec59d8a98831332040c491aa86ff16742a08f530f550cf63ac865b04f2400c12581c71f7210cc2bc869b1f62274c39b85a086732b8c56982bb8dba0eca102c9a3135200145ad8acd15862b1c7738a65159d07fe2f5814482d720544e98f28804f287455e4001804e058c0e7800102d601cc17d801303fe1b4c26c800511ba081413c835d0d95081636984d90fd21e1442486f91bfe260c11580f5194e1b346118663048a10b424788d50b6e071a0ffc02702d601cc00982fb039e21240b1800102f2081413c81ff0db2092c0e1c54d0385083687c84c483ff009c0bc828b02d601cc00982fb04ea073c18c884900ce058c000820d09b211141228557078e41944ca88ff1eae2574467843311ba25ec0ff8571082a14545b783390f190836013828b02d601cc00982fb039e0c6403381630002001446e887107b203d46118245077a155c0e39065041a16d46b642499092278a102c31900ce08144db86db1eae0edc2ab84d9088a09120b5c16b05761b5401381cf00020a2c13b84cd0546) (ReplayFast.packedGroup 6 0x2bf45718aad152e2c643fb83c101fe0c6462889a30bd63c145fd80c709b904e65359003207a1bb432c8c8116fe01e42ee8fdb059a25c41998e0b0a8a448c1b740c3a006015c06141138002017c81e80610cb2009c336850702de0ecc1d18109099a2b0457e8a97001e1fdc1e0855701fe0c6458c89a3134217ac736826703c62fec59b8c6b0ea243cc10541098746042416f81ce82130e8c3fb89a118862f4c50e818c81c3064c0ff40bd8002017c8018061004e042402b8269017a030e070903d0dda044a05ed083017a051c06185f9048a187456341138b6a452c0e68c8100f23f6c7a94109a10600040308027076602f406185f9048a2b1c30e8ab481cf44345978ac681c316d480186ed00ae05cc11485dd1fb629a2061c0c313421fdc26681c7019f1e3c12240c397a62cdc53f40bd95822e1c0468ad280c3000402f8061017a030c0aa800100be009c03087f7188617a4559838715e1030e30a80930dda1fb432c803d0b52072c08583930b2a01740f28e59059218f205ec0010dda115c3f6865914d600541c68c7b18d20e5c892882f00021bb432c80bd0ec6117477d40bd8002026e37681390f95018637687ed0cb2167431a80610c2a165c0d5918f013607a43f0409ba3563caa030c9350dda1fb422b8c7b0b3a18d405e908e80bf009c02f81cf099a05e40308277039e13341228557076901860bc8277053e030c0f3405f804e000433680e101ce085403085e91f6e017c57840618cda018458a8a0d15fa2b8c1e085570dba11c462c8e6d134626a44d089ad0bd617b460e8c5b16b631ac4338ba519c217ec067878b0f1a02143958225131a1f942d5809a819f0f04186921b0b56287a030c3c100c2280457b8add0fee39b44d085ed0402033c3f240618ac619b402fc3c10fee39b44d189a9134226ac4d68c43021217ac2f68c5b122e2f4c5d7886700be411403486ef02262414492814500c214f41608a6315ae0d1408d861882130f044d189a1135a307462d8bd310ce17b4596853b22be01a437785eb11461c6c0a240e781c2009c00090030f46400c92e90031f6e17a4801866d15ca27c43fb8bd50ed60182070c0270002038458a815d0475038601380e10f4603840138fb701c208cc15e802681c308cc07380010b3a042455d8ab103de1b743fa89a117a6279c4128abd0ed2196c3ac83b916ba0382084c59d0212280438341098466069c084859d0466185404a80010e0a0f0473687471eee15d42f2920901721652119c0270002400c7db80012006009c3d180012006042401382330bd209fa119c5a520061c0c2a6823304da17a41e08a8913e214241f186a117022092136c7f50bd209b2119c5a50c2a23ba084c02702122c54119823b95c61b743fa89a30bd2316c578859d0aea031482d4233804e00040aed00324b9042607380270466042455d8ab10dba1e8c3fa89a117a600040ae917d0d9d042611981090476280456e8aa708f6350211dc1090466069e1e3823b0fe905762ce87591b96069c1dc80e1a11e485c0ae80e0834f196c6e58b5c821304241198027000219b4178831b0fee268c4d489a1135626b460e8c5b122e2f4c5d78867208a4c242f48a8915aa069c1e08b2d00d21b742f5872b02ee2414492870f058214f41a2811b088d0c6e17880010b3a0f04187c7051cda1d1c7bb85750ae2177c8e680e108b647bc28342f180020ecc15ec5e915aa0e1c36e8caa8467009c000900304661e8a13fc9f10e1109b64f889a3134226b460e8bd310ce17b459680690dde17ac3a387e5028a2bb4531920f037a47ac31d42338002009c80187f7188617a41c341fd900e01241198ffb0d65039e01380e704ee073c266817909b20c6c00289c3057a0f740f38071130248dc1224197959a1b7456140e7804e039c0fe8197042b2b0455d8ab1042a2ad20cbc1970c3a2b345638ac3042b2e7404541fd81ce009c000866d03fa27945608abb155e2ac436e83dd0fea268c4d089ad232a17ac60e8bd310ce0f3c7ad41fd81ce065c013816d1fde009c84780c522e2420c19f88cf11b22f4c4738c970b9a172464887d9159a27a4292419786722c520b6c61d2121039e000866d2006039c0b68ac1155e3fbc10a416d81ce00048018197085903c65638ee717a9039e0009003004e1e8c0009003004e497401380e71fde00144e18f250b4a153431d81bd000a23cc841840e81cf00048018acd13d22b14061c5510769009e0008027018609dc0e784cd01ce0c7413f82de81cf009c06181cf09b2001446e84cd01ce071c0789395048903c60e784d9000a237413b87ed01e2167446d81e681e34b1c32a40e78186000401381cf01e2064426c8005138623cc266811501ce079c2f883dd077e39dc0b68b2e829b1bb43cb86cc81e3030c0e784d90002009c078814c82db350c5088c8a829b009c53580c3039e001446e84cd000205340e393951de21e0c122414d8186009c0e780051276237426680010dda196403780e7048a079c2a78ef1045609c4233901b0c1a1612078ca6b09b200144e188f311ba0edc266869f0cda31a412283ed1dc63bc40818c6f029a30e400886bc8187000401381fd0e5a09fc187805514d60c74376865901860054178826d063e05ac1d3816d02c20c0c0c380f10fba36da1d3c5a10b4e05848b4431f84824d92061c6ed0cb2)) (q (ReplayFast.packedGroup 6 0x26845e989a916b6268c4bc8155000e19b40e781cb0d2227dc3b5864f112e279c3018e7f17320bac38a85ef0be2248c46b84d50e41073e003866d0fea26a44d08b5b17a61a440e5864f112e279c04c872483974cf45678a0502fd0556000800720064d5c10287f713422cdc335800126ae001c80182050fee268459b8bd30ac6072c4e490830d3231bc4f3919d1dce055454941cb8fee26ac5d79309135a219c4d18c1d000e19b40d581cb159a4d0c5538f5b02b20c2c17041cb8fee26ac5d7930913422f4c4d4891703960f740bf41cb95362a145618ac71c1a01a4024847113ee22d20d8c93313e106ae1e38add0dd22a9a0d3c0ef0b410676000807909763cbc2d084ad096e4c92065c4651551022600085a709d6138c2b091c90eba25b479f8044800f001c0658b15141a2bf45698b0f0c8e1b5c1d887f5134626a44d08c53183a2d6c6358efd1eb63494095819d0c662bc447d85f1175a00ac0a2898701121cd20cec0cb161e2c5436b87f5000e06720d2c3290f51067600089a1166e4d5c335417b80024d5c07b854d0b62029433492e320ce45143d380628197032c58487f724d627f40bd8aca82ff1fd40bdc9a3134226b40ac8c1d17a6219c7ad89e702db0b0c093c501143d032e0658a01159a4d0c1d887f7134a39b44d089ad02b200ac5e9886710ee1032065c0070c8e1b5c3fa89a3135226844d68c53183a2d6c5e98867180e04ac94581270196051e56392af158a17c47068220824f1b5c3fa89a117a6191c4d48b5b2516268c6298c1d0256301c4d68867024e032e06581471c1a2d640acc3dd2329051e1d883dd1e022862093c0010ac61b5c3fa89a117a6191c4d48b5b01324a2c4d18c53183a04ac60389ad10ce26ac5d79321000e2b1c0a38e0d0f162d64484817f14b205ec9ab8a85024e330412c82550d0240bc0ac415d864203fc3fc89a3135226844a08b5b166e31ac2ad8559169e454482983eb046e00d442e86ab1d3a1db43ca41558fee2ce49ca40f7800216c417f405f90322072003c05f0afa001c5848b0f15962ba41d883210fee17a419e4007a106017c0038b1515e22b4c32386d707620c842f487f5134626844d6919518a630744748fd5166e219c0958d2507020e0c16e8eaa800f420c02f819d000e28045758155225216942a680f7076215f42a0815d11e2411c2074007833a420c02f857d0dae1fd44d189a91342314c5ad8bd3166e301c945800702aa05b20ced083159a27a436b81470fea4c9c52e89a3135226848ca8b5b17a6431c5ac415d87da0c845e98b3702ba39da0c6cacd07da0c845e98b3706e605764aa8c3902b905b67c683210f210576864888682ab0ec43fa89a3134226b48ca85ef183a2f4c43390eb1cee2cbc7808a2d0819017e02f91350fea268459b8c4500be44d43fa89a318a626845e989a916b623a48418c9702ba05541d885cd1c2105760008c6f0ed2325c2fa91350b3a33142be93570ae210cc0b6815d0b4e0cb47f884eb0ac20bfc0ce81b1042609f20b6cacd15362b2c542928b14ba03ec50c4155a26a268c6298c0713422f4c4d48b5b159a2a6c565932125163e7c0bb40cd80020864107862880bf00042ce816d02aa33140669129014a0abc841805f02e7190458a405f81ee2c2402f89b9094626ca02fc9fd1eb617b42f5805f098103de1d886d706421fdc4d189a1183a03da066c13d02da05543fa89a3134226b46298c1d11d22cdc4338c0702e62c5458783210c8e1f140959083236e033411b83b1088204e20b9c7f51346314c60389a1166e2f4c60e816d02aa15f40038b0906420fb41d880f79a4a02ca003c0430196411480b832107da3bc400387c501ed05b6126814682d7148c171888682bb130493e867d26810556000859d0ae24d5c2a085a702ca3fc20a3cacd13d22b4c0a98aca827b0cdc00041398bd617b40a28899117e0b9a089c65b0ebe138c1d2860e81e715041968450818f17d406b4061a002385a021c3f113fd009e3f68b2b090e1854210400580662eda000c027000202f4030828b004e01cc009827500860c6403381790c9e0014122855720ed001601387eb00c2010c03384fb09b200141ec85e911ba218c4ad81e680c301840138001017b1964376808d90921e143f48c21125a20ea030c113004e010c039806700c21e642f487f725620692030c02700ce010c0898001200603cc0398061011a13ec3ed866d0fee0e8c4d189a1183a316c59b8c6b0bda0f0459685eb0e8e1d4409e80c715ee1e942ab8515063235bc2fb82670415023605e8acd011a1a62079c027008616d43fb89a318b603ca089c02710921114021806702da092401341099902396c03c40c7878e1fe44d180c70aae0c644ca40c7878e1fe44d58baf2612268459b89a916b6268c56b8a8b15420bf418c876f046a16645a680491e0a300c2af8f8f03f21bea061cb11140a2be456f92cf0a922aa205ed171017a155c56b82bb158d02f64ca88dd1276268c3fc86dd15ae1ae4543406196222be456f83631525017e38b8a1e804f009c05e925d017a018402f869f004e000433685e90f322acc57289f1070e0c642fc850911f20f8c4698c9703be3bac45540bd80c2000402f86ed0cb2009c81e9003017a044c0b582690186031c0b78c8116fe01e495d81390bba0b1c04983331b49031e0a38109099a) (ReplayFast.packedGroup 6 0xcbc0ae805304f600340d4848908aa06e43e586c50fc106e6000854d0dee16c43c9832f037200042a686f70b621e4c8018560825b00042a686f70b621e4c1978cc501ee4d5c2b880a5042609ec096845504fa44e42c082cf23b106e616782cd04f9066600085b1198a394c17b41978002001c801908326ae07740bf8185177a1a540cb8769027700042a686f70b621e4c197900301ee199411f86af027615c42b084af0f71065e260908318de405c5698afd16320c8432485570bae36320c5ca6b241a00520c2c0010a9a1bdc2d88793065e4d5c0968575198a03dc2c087b5019a029411f8a6b03ea0c4c165826082ff153437b85b10f2603dc0008661065e400c11f820f027607d414d856082db17a45788ac51d5a2b920acc5810435049e3fb89a317be06c44d08c1d1eb62f4c5628ac71596383478c880081b317a43a08af0807f16c42a6912720ce190c0e485ac807700045678a9b15961b9452740398ff2268c4d08941166e31ac0c24035909215342df820c802f0c84755836501f600d2003c00700e6019c01d80d9007e065c00b803917fe1a6201cc6dd150e2b7c56b864f0aae460a00bc001000e00e401d803f0356065c42486d50fd6184c4b4817f1ad62e1400b403f800e036401f80392006019c3fb89a1166e062c84840d9800200ec36a803901b206ac10e81da81b300040038039007601cc03383ff200605647db86df153e2a6c5548401154100ee003807300ce207c0b680d9024e1fe44d189a9134226ac4d688e912562d6c59b8baf10ce4c2434c81c3039e193c01d82fd07620c3406485eb0bda06640dc41cf95f2235454941c3959e193c0e1415588e22e940aa4127800e01cc0b680d90072019c80187f913422cdc34c818b024d0366000816d0072001c3f588490c2600fc0e7859d0b2633144b48c8101b2485a0e7c00702da00fc0398067039e3edc3fc89ab175e4c244d6886713522d6c4d18c1d075e3d6c1d885ed0bd206345768ad5061a1f9417e872a839f001c8488066802f000430987eb20e2482432e85c30b36005c8c783fa82ff00042ce8593198a3204904416d8072001c039811502da073c0f280c302fe001c0338a01159a0f643fa80c907620c848ca89a50bd6078c1e9417f800e019c32787f913422cdc9b5817f1a950796000821d0e0a076e1b6888516fe41c46808d76839f05b401c800700ce184c2d481cf03b642447db800700ce17a493a8a9e83b7000410e870506da221402e8d968397491c000416d800200e4003807300ce0ffc80181591f6e001c03387990ff2049c4d189a1166e453c82a41598b7e1534424917282ab161c0fe412793462f7c0d88799024e2b1a01cc00700e6130401c815900e613040aa4039800e01cc2608039159a3a6c3fa4039800e01cc260803902d900fe3098849007d05b600380670ff2268c60e80f19eb6424201cc7f9000e21244f1800101e200e413d89a313422cdc003807324fa019c9b5855712820c5c0b69055149e2cd201cc7f9000e01cc93e84c100ce268c60e80390396073e00085b510921fac309923d0b2625a464440398002268c60e800700e603c426080391eb605b60008c1d18a613045658acf171234940fb83a904f903c63fc800700e6130493e815d00ce268c4d48c1d16b605b407881cb9eb6070e5638ac302ff155c2ed40f190921fac309859d1846164c0788a6f1f8905b642481c282bb4d5c00041598dae3ff456641559ffa2b2a093c9a118d62b3c56290430e9903c6309859d12fe34f46cb404380ce25fc90c8ac70bea35e201dcad702ba2a1a003c001024e001c01d8b1515a60ec4841832116762ab44e48b190c9e17a45788355152e0ef457e90030b3a33141878c81242e025430a8c0101b2164a01dc127000e420c01d8acd1f6e0c841d88a0120062b740218b110fee39b40648c430bd6052a021c0010e2e27240598aa71342350201dd083024e001c01d80f102aa010c3fa81e9136623c42f48f5b13e22bb495482c30bda0c844e1828f1d6d0556000866d0e2e27240b680a70bd22a7a078c1550077420c093800700760564000866d0cb61d644e48d9303561fd40bf89a913da278445d8c948077049c003803b1dce2fe40cb8f7b01e100ee00089e92106049c003865b0eb227246c98285153606ac56189a11676297401d8bd30faa1f5c19183250a621ddc8af89cc82b31fdc021c3dd134626844d68159183a2f4c4338f5b208a279c02183ef058614049c2416d87ba268c4d68159183a219c2f48f5b13e205b20aad091024f00040038155024e2c545068ad315e2420c1908b3b155a272458c87f70c9e0c841d889a31342465460e88e9132a2cdc7ad83810aa63aac3f281db0e6906361ed86c0824f05540e58acd15d6049c588818d15ee36f43fb85ef0dea1dc43b9815901923c3a0c6c1cb0afa06345dc41278002072c566832102aa2bac84180070cda1c5c4e48aa7024e2f4c59b818d18de30e43794127959a28044d988f10be23d6c1858126839707940f781e502aa072c1c781ce83cb07940dd80071b7e081600087590cb607e61fa893683cb15f40f281cf03df2ee40f4cbd3166e31bc3508dff1dcd079684180070cb61d645de81918a8215f46378c9718721da43bb83f50e7e1cf444384e309d2064400a91f3052e1c0403c41df8e2647b438741cb8fea)))) (q (q (q (ReplayFast.packedGroup 6 0x153c3cf413980021fb429085a90e3902c656a86e9153d016655686e915c5010e28085e910362bb457889f1158a3e343a88321029500ee37681070efa20547948ed51eba44143a288650d99004601380430ce6053c02180270ce6004426087f5134630747ad80010022130401386730fea268c60e881d1c060ea4629810d0272019c2f585ed15862b2c54d803b078639e40fb81fb04ba10dc43c88031e220c5c05880b51a0e314454240438022130401380590086053e00880270fea053c4d14043802213040138059000204f4003824d02721e14033801109821fd44d189a10bda17ac6298c1d166e31ac9ab8f5b103a2a14565803b0786010c25983d7168d04e6008802702722fac0a7c4c118a6307440e8e0307622b2c32487cc82730044260802700b204e400884c10fea268c4d085ed18a630745e9810d103a380c7ad8ad303260f0c0ff41418ac6050209cc0110982009c09c80599ffa016209cc563002213043fa89a318a63074086881d1c0604e456581418c92118a09cc011055904ce37192971f25025e0f58e7c80b32b0c3718aca80772b3c2208aca80230044039803b0e2e009c04b86730fea268c4d489a1183a23a46358059141a2b4c5878ae315fa0ec47ad85570eaa23ec06c864b086e11a47eb85cb084503662f685eb028a069409c405980e6009c01d8011012e19cc3fa89a10e2e420c02c409780e61c5c003800f21062ee402cc0070d3e2f4c59b807100b22b1a008c01100e600ec38b87f713422f4c59b85e9012d004600387ed00e600ec38b80270d3e420c16c86730fea268c4d089ad183a23a45e98b3710ce167406c8a0d15a62c3c5568f5b07621d5401683211d5623141c08011045a0a4a06ccc6f192e30e48af85f50d7a165c17680f506d1027e6358b3717a6001c34f80590ff5025e003869f15e20164562403b8002019c01380d90ce61fd44d1803b000e307404b81330e8e20741fe908307521d744d08b3711d20504335827b013e292c2fa81a68283000472983a5265219840e680e5031e05240a0801f09d609bc5bc84310b4e0d5c14484670bea0c5c1c483428283394c0ad80150efa123c0af82430c6e1edc3664133800e03643be866108de1cfc6bd80630b4204f40339083000e1df41fa846f004e036433987f513462f7c01d8097036230744d6886713422f4c2fa8581192e0aac5698b0f15e24b2c31980ad232a3d6c1618753022a23ec128406380020fd4197873d09c61cfc0a0807900c60a6c05d8356812f0004003802700761df433087ed012e4ca40998936812f000404b800682830fd40ad82ab02bd00ee000802701b219cc3fa89a1166e2f4c003877d00ce00ec04493570bea325c33540d98002001c3be8661004e1be400780d902421fdc4d08bd3192e17d421381270e8e394c73683a90b423ae40c182272355049e3be866108de1cf41fa901b0d5e223c12081270029048637c877d0cc21fb40908397224a184490f81bf024f163c2d040d980021df406c8e530eba03ac2bc910f1b5e10947ae888e81b3000401d877d0cc21cf439f83f520360cbc357888f008a090484d8f5c813f1fe43e489a0812f19840fc405986420fb44aa90c90d8500ee00087ed0efa198473a885509420e5c27586f903da2de2013c0070a9a009c3c2884906ba027c38685b719ca016489383fb035a0be2013c0010a9a001c37b80270936025c3a3812700a609ec3fb8e6d13460ea406c803b00021bdc640844f006d036600080970e8e001c0cb81270fee268459b8e6d0752009c13d90830dee1d641ce80d925ba19ac11587c9141617d40d38ee8824f001c0cb803d024e1fdc0d489a0824f00042a68197004e001c37b849b012e00f42df81410e8e049c640845f039a039473683a9031e01ac0af41418eb203640008e5301ca07343ac874707fa001c2dd85810ade190c3dd863704de283a04bc001000e1bdc013849b032e0bdc04b827b0fee268c4d08bd3028200ec49a816c807730742608f5b007505060008007032e025c3fb89a1166e2f4c013827b00a60bdc2a686f70ffe049c33586591c2a041c2278de3192e01e40af814e812f001c01382f7032e1bdc01e8097024e041e000865925e5025e00085bf000e00f401382f7032e153437b81270cb238546bf8f2b08be01e410b81b90002073406d863b012e0c543e58a6b020e055c0a08349031d025e04b80930b5906e60af863e824f13047368e03024e36d2013c197000e1bdc0dc8747039e076c3fb8e6d134626841d48e03183a2f4c59b81c90002420c0138be125ba19ac0b6844d0456209c19791e10bea182c6ef80ef06f1076e000854d0b7e0ffc1b68051050e13242868766839f00040dc81972106001c34f8717073a003c72988c7177a1fdc63789a1166e4b7417686c31c1a1bf457241b98002065c0038295037213040e187f71cda268c7018c1d039303c400381970fee268459b87ff024e19aa0e1c0010a9a1bdc2df836d00a2257c8c284b10902062c06d8a308373065c2a680070dee0e7400787f713422f4c64b85f5033206a65e9816c833329e4189877d0cc211bc39e818b09c611d403c41978002153400386f7200616c43c9832f032e06640d4907b0372014c13d800d08aa32b43b341b9800206e416a82d71a0d06e6000857300f106a60008007032e153437b85b10f26) (ReplayFast.packedGroup 6 0x2fe00080330a9a16fc1ff8703017e1fda02ec659000601720c7cf4903be052a05fc001135a219c4d08bd3000e00cc19583e3192e20942fa87690b7632043e58307058a10341d48b82815300042a685bf0e0615042dd852f0fb63854979807880bb00043818e1525e644f403c816101ca01ac5eb403380ba001c05486730fea268c629815d006607ac5788e7d009b17a4001403382ba017405486730fea26b443389a117a6268c60e8033022a17a42f685eb13e22ba478c915f0d1a05141f18c97115220940e28816806719cc3fa89ad10ce268459b8bd31352245c4d18c1d18a6001c00184c1103a04340c0814d0bde063c34f804d154a2b6c64b8b0b07860f8c5fc825d00ca08940a28c390ee62444494887d0a7a143c01981a31e2a0d1c209404d827a19cc3fa89a318a6001c00184c1183a20740a6818f0bde060408689a1166e2f7c08a8565020a264c78c81f703f6094405f804d109a0f8c05740bf8a8216a43f6816f0e3a16843968597085612349e180be815301740d280a924ba06b401e85e9153e2ba4572904907c645820d6d1350bd217ac4f88a9f15d22bac993886102ed069602e800701521fdc4d181a507162ab457885f10006069a0d4d13d053a12e20d3cb0f18a6130458c8e7d0aca19243a582671faa130a0d2c0a90932063c01e804d8fee268c5ef81b1031e1a7c4d08bd3135222ec4bc8c1d18a6001c00184c11cda01340a881a503372f4c3728aa915423c640cd404d830213045e9814d0bde01340d2caf516160f0c0cdc6f51001013659b8bd3022a3c6412e806510de263c02683e30286209461c8aa91ff61de20cbcf491c1a276a0c7d1350fee268c6298c0713423074003800308c2130493e93b50aca3bf466f867d025617c4593825c83071d1c17b84c082a32a7c3728ae8828719240c0800706fa447c73c8efd025601942258923118a0f8c64b8bf909ea2d1c3b9827281532024000405d800201749ab814324ba00049ab80a9026717a40af40a980024d5c12687f313422f4c09985e900021be49ab83e3192e01c42fa80a915c9050e000935700ba05440a1925c82a3000407893570bd2055a0a1c00126ae03c412681338fe6268c4d489a1135a314c60e8b5b17a6219c60385e915d22bac8af8f1902a10176000800726ae050c001805d03d62c3c0998ae280bb0004003800309824d5c02e912902521fdc73689a313420f141e18bdf17a631ac0d8815f0bde05140b686e3192e2c2c57a86030a9e43b4117416d97a62b5c56f8e0d1e9208ba0afc19b15d101760008007000613049ab824d00ba33a43f989a31342314c5e98c6b021a04a40a6810516162b6c57a8e0d0786153c87689da820b04f42f78ce90302131c2b28993087215ac13182bf020a2c8a0a6c10d15d21cbc23141298df21504054c5a9092101760008007000613049ab836d049a01742a085a919d20ea40b785a1010e1c742ca80a91dd204a410c86d10a9618ea001c001065604bc001847f09c6230a0a1c001000e0cac9ab836d00a21c4407885bf0a9a231c4af8287099201e4233842507a2057c0b7811d1d0605341799261041e050c1418351018a08ac1d4816d161e381c58f416d8002130438880510b7e1534264843301e24d5c0b681570ef6153c2b68c73103905be2a085a682db03c493e871100a216fc2a684c90866257c23387f31346314c33e8b09252a2f420afc0010e220db40288287118e01e407880f3025e053408e405d827a130467487f3134630740c089a916b6314c93e92a300ba17bc66f812b19da15942598adf15ba075c4ca415b8002001c097815f0002001c097832b02b612e46db8c371876100c1bc81b70e721cec275873301ce162a0afc2a5185219a489e875b0c35056e0008007227a020c0034159892600020abcaeb0dae2ba20a7c00119d2284c66f414d8ade136c1bc41478b3a485a078c0010df2231c0e18e5303b5039e2e9800081931fb408580411c4602f65358cd0813f17d42dd40818b460002037c56f0e150176603821108c5010e04082ed09fa0712013c04925263fec50c4021800216c437b854d0f260cbc31581dd007a244c1b54011830a04b2003c007002202f4010805d0fee268c60e80f1000e009c0088021007601743fb8c430085017600880270042001c376803b0cb2027c3fb8e6d134626847018bdf183a2f4c59b805d019201bc0d8919118de325c3b487730bea053411591b70786051a064ce6d0fee268c60e89ab175e26a448b88bb000e009c00893091eb606043768ac3158a2a6c54283c30bde1ba403289291be210cc2b58cc3198207dc20490a080bb00041d486ed0cb20a545f0821d210632049898b7d00ba05645358271072e08ac6bb92dc813f00440138021000e00ec3a38d7f26261fdc4d189a111d22f4c59b90830d7628345698b1915e203241d8874f064234641c185f10d1a3882010c0010022001c3768107207a01e4075802119ba000440e83a90af20eec1ba40218002001c008903d0dda041c03c80eb02de053c3a385dd065e24d484187f7134626844d588e917a62cdc6358baf24220dd4335809f26121ff41d480e70ea200840ff414f8002001c00880270dda041c01d903d00f203ac2bc84530fee268c60e81b9042e01ac79583a9072104e600087ed0a8224d42908139065e166c27587bc8297)) (q (ReplayFast.packedGroup 6 0x2fe66f80bf1645038e005824d05161fe44d18c53180e17a401ccaf115d2054c575400b81c6019c0058039049a00cc0d0927d0ff2268c4d489a10bd617b46298c1d12f22d6c635881d039a2a3c5848af51616161c5d283c30ede4e020e6c5ed0bd619fc095820b03ae075447e85570b9e1c9c57c41a180e6038e0058039049a038c93e85630ff2268c4d489a118a630745ad8bd3180e20740c081351dfa04ac33f820b03a6075c47e84630aae0dfc57e4135961204d458740e38e2e002c01c824d05161fe44d189a10bd617b46298c1d17a60a4c603881d052a0f0c5878afd04ba191c2ab88ad1382250203ac3a90399002e0058b53000d002e01c807524fa002c09e859d01c504f693e8b0f16164a540d040e38fea268c0718570801749f42be80390ac609343fc89a31342314c5e98c0700162c2458e813599fe2c2a005cc1d103a0604629867f02563bf4105868d0016075c4a0407580720934003847d0ff2268c4d08c53183a2f4c2f585ed103a01d45848b0f208a457c034913080eb17b42f5813d08663c1a01cc4c100e60a3c2608717049a00cc3fa89a31342314c5e98b3718d6301c03a8293052a2bf454b8d7901fe155c2fb85fb00724304191832502690a560a9828285272bdc1008b1480eb001c2608131052601d426087470b3a029413085711fe24402149c07901d6423a147c4c10517000c00342878346098c12142838c4e2bd205fc1d7041500d60d187e08067001c0d18035017e00cc42484fb0da61f6c14181ab050d0a0e2df854d05063df464042878066207c0038849088a057431986d300e6068c01a80bf00ce1fd44d189a913422f7c5ad8c6b036217a454f8ae525622bb4575823524a6166413386b1064a217429485fb1d5d00063e78000850b1714000413d827a131a03dc07b00010a0e150800084ff0d04000427d944a0002139c68b000109be3058000826f04dc000426d9b2a0002134c4a5000109964e4800084c718c4000426196c2000212cc3ff0001095617f800084a32884000424386ea000211dc42f000108ce2548000845b0994000422986d60002035c06b000100de01b8000823f047c00042218976000210fc3ad000108763b0800081bf037c0004045808a000210dc32f000108666628000842f04f46f3421589560002109cd6b0001084625c8000841f0a54000420d8d460002105c13d0965082697a800083fb293c0004131826200020fccbd7000107d6851800083e728fc00041ef84fa00020f5cf09000107a689e800083cb44fc00041e39cea00020efcc370001073e5f0800081d703ac00041cd86a200020e5c13d041106ce1ab800083530d4c00041a38656000206ac13d01a9063e1e58000827f0f340004113869e0002081c34d000103ce10f800081d3084c00040e5842e000206dc21d0001030e1078000814f0db400040358066207c0038849088a057431986d300e6019c01a8057a26a49f486c89a3135217a42f585ed18a625045ad8a9f15d22bac576916b088234841928c71083221d201ac001006601cc003815d0da6019c1b6803522520004003832b0fe617a44d18ae9149e2bb2019c001000e0cac01980bf014e015c5068059155a2b8c3fa80c30bd22bc40d18afd0b6603a458a40c38002015c0538033000e05740618b150dda041c6b580c881870004003832b006602fc053805700b21fd44d08b3713522d6c5718aad141a08d42d98afd0b52150404d8b1924a60bf472e846708d6165407a836906ce0f84378409b8002044c09781a901e5015e00080a7000e0cac01980bf00ae030c36a81ab020e03a46b5809b0fee26845e98103019303946bf800307ee18fa061c001014e001c1958033017e015c0c780c30dda1fd44d08bd301d235ac081809b80021bb432c832b017e32a42d487ed13620e4c064850301b61e24417813f1902026a074c001065603a481e913d06e9030e000818f014e001c1958033017e1fd44d489a116b62f4c0d981a3037607240618c970bf207ca0e4c0010656196c12392f51b2906ce3fa89a1166e2f4c4d48b5b0bd227c454f8ad515d60f8c8af8069046a47a45a687d5064a160a0d1c0010b5203a491e81b308b62f3a0c7c001014e001c019818f0cb21bb497980e51e5635fc10b815d2626000c31f830306c10396000875919020f340b080e500d641ca0c7c001014e001c1958033017e04540d1815d0fe6268c4d08bdf183a2f4c0d881bb038a030c0c789e725522bdc37a804e838b367400041c395ee013c2a78a52831f1fcc4d18bdf036230744d083e7031e013e5e98af715d62c442a7843b009d063e1f383e50fe6268c5ef81b1135a219c4d48b5b1342070c2f8818f15ae467457c8da905fa221a0e1cad515ca434c9588bf28347000409e8007014e0cac01980bf022a15f43fa89a3134226b45ef8bd3166e219c0ae83e3187220943b481c3270e12d447184950be20c2c0d18b1123d217bc4ed825d028a43244458859064a00c421a83308347209c4128c390eee221c0d18a5c8387196c5ae80f2817f00041b6821d110a072a053c03306ee029c05f925c837f17a40d241b980021d6432d82e5097638da0d2ca9f0dbe2baa081c5e90153189c57240a78002001c019837707fe02a402e81bb017e2bf43198b15141a2ab457886df014e179c3b4820516321d341f0810314b9) (ReplayFast.packedGroup 6 0x9943fa89ad10ce26ac5d789a1166e2f4c4d48b5b0066001c0d1930901162bac5788a89153e01a413d916b07c607ac8f48c971fa613e44129195061629742fa83e90faa0c943b480f501f614c403f878b0f1a2734018822515aa105c27985eb01ce0672045c0010eb209940038029848e08242ce82190aea05640798146801306ec0e440018002002436980068017068c6db806f0b41000600584c100021fcc67489a31342314c5e9810d030200a42f585e907862bc45768193028900a600584c1000233a43f989a30302314c08689a117a626a448b8979005205342f783c3044a051449388bf123a032c0718097020a00cc04580bf1cf2106c27a87e681c7032c00584c100021fcc4d18c5319d205340c0802901c6069c55640e3898233a41e187f3134630742f7818118a604344d6886713422f4c4d488bb12f2002407181059616065c57a40e3893233a41e18225121e2cdc5e9869f0aca050c5e9803315262aa457c814b1e920f94184882508263fec08c811b217e11e465040cb80161304019800900021fcc4d18c53021a33a40a685ef030200a41e18145117e089449389ab175e26845e989a9122e25e43ff816f012e132c05f8a8f154a2c2c56d8df10ad631446608195080a0ac205fc033000e0df44c9808b0c921c9c5ba81d519cd022e5498aa90e862b7a014c00b098200240008ce90fe6268c0c08c53021a001c126814d0052025c02b810507862c2c57a8bf90ee6052a02bc6f90fda15040b7872d185a29ac30882f28053002c00480010fe6268c2608ce918a609340a685ef030212643ff83c3004a00a45878b190c9202fa014c4c119d21fcc4d18c1d0302314c08685ef07860974456814513562ebc4d08b3717a625e401983e3187200a45478b0b000a08ba014c03302862704806400180161304004869f006600a43fa89a31342314c60e810d103a060400085eb00ae022c1e18145016a2ab45878a9715c62bf458c8e7d0aae110421b8f1103f621d40be81f08117002c2608029000217ac3fa89a3183a20740c083a918a604344d08bd3000e068c2ce8571086639f40f781f707861a140a281931615015e000800b098200cc01487f51346307440e83a913422f4c62980530012001c0d1800d005e10cc73e81ef050607dc32b40018016130401980290fea268c60e881d0752002400381a304f606a40628001025a015a014c00b0982002434f8033049a00a4045805501661fcc4d189a119d2314c60e8979166e31ac08685ed0bd60f0c0a280b5161e2a5c57e81cd0b0e06ba05acbd30326080457c40b38df21fb42ce863504320944066823f0c22334c14091eb0f5e1ec431c408b800e068c3fc89a3183a03dc40e80c3047e19941d481b30f6603ac052402980121be42b1800b0982001c0c280290fe61cb467489a3134229ac6298bd30786043440c84ff1cfa325c2fa85a70b42406c35786cd008705a412083990029002e004869f00661c5c00587f3134626a44d089ab183a22ec48b8bd3175e022c984828b0bd20ebc5788ae9153e080478c915f15ca0e7456a80490bda02cc40e85eb044a0974452888b042e1014204882500861b0a059c753009200ac12e8927111637c410b867b2142101c43b408b8066002400587f313562ebc4d08bd31346307462987170d3e09340079309051617a457483e301523c648ca80b3073a1f54191832515aa10f410588108017001c00486610efa2d74019800b04f604bc019827b000e068c39e83b90452088c02284e103c9020e3be85b101ee12c4276400b8516001c0d1800900161c5c34f8033049a003c3fc89a3134226ac6298c1d17a62ebc141817f04024c2456b8f1907c600b48ca80b3115e1f541918325087a072c408405780661fcc4d18c53021a015c0a08a8f10162a9202bc03315262be407f80ca80531fb40d18035000209cc33181690d59002e33087ed045a09b2004c00900ce002c00380730052015c42484450f3100a600480730982002c019800721b2268c60e881d0752314c60389ab175e26a45ad88bb12f2019c2f685eb24fa068c1e1827b03de08940a781a903ee2a3c5528b09161603148778b6f01421e32004c00b0256022c095808324fa13040058033000e068c1be8563027a1fe47368cdf134626a44d085eb0bda0ea41e181f70052314c4bc8b5b17a6051412e81b30cfa242406280e3155a2c5454b8b1903f6494c43c80dd0fc6002405a8c510885038e0718193162104ae003808324fa1304005803303461fe44d189a117a604ac93e84c116122c3c5859295018f031c715412b84f6053a069c1650d39020e00580830516022e0d6925c8107001c38b80330016014c86c89a3135226846298c1d1176245c5ad8bd318d6301c0958083052609ec2f5808b01a604be3ad820c811704bc03481771e322bd40458ada825f00cc5568a9715fa055457140e3a2be2d62069c5b10a9a09541dc8dcb1b9a034a041c1a3010604bc0f480e3042104ae003800b0346167410c8e53048e423c2b880390cd209ac15282e502263692071cd7b03dd00e6130825500f20a74352400b801600e400380e300ce49f412684fb0fd61fe44d189a118a630744bc84c1039a2532071c073007102fe31980bf161d00e6071927d0982002c12687f9134626846298c1d17a6301c40e8135007206042b285ef0256))) (q (q (ReplayFast.packedGroup 6 0x2434f8a8915e22bb457283e30756383469f92d718720214191908c807f002400086d5000e1fb41cd8487009a059c05e8168805f010c004869f000200cc2f685eb005e0154059803f09821fdc73689a113560f0c5d79309028a02d4344403f80121a7c0008717001e1fdc4d08bd304020a0c3718ad6805f002400086d50066001c017804f0b62153407b813b0f261994061823f0f0e13c43d9803f0f424b9c03f8078809f05fc00440438066001c004828b0982158c000804f00aa1fdc73689ab075206041e18baf009a4c240b3816110a213cc03c8313047608fc021404f830a0022026c1a31b6e077c61d85a08013013c0338001001201340df4009809e019c2f48007009e0024045803301b6068c049805b036603bc6db81df07f234548d3854319ca41f2027c04d000201dc0d285e9009d00de00086d50066001c32d82210eb238544a181e900f209ec01b404f80ee01340038001035600240d18003001601f40d9806b00f605840b48c81009d01f62a6803300a6000436a800703d2063c02d87630a8e039402793730c5a0bca005c033000e03bc005811300b501de026807700fa17a4049c0010ce22baa03ec009000e068c06d805b036601dc132804d00021b542f48af1270e2f5457285a500fa197c2ef823d23d6062203ec00901b6000436a805b023e11342a68007034606cc13280df017232040848483062626fc3ce925480ef002402680010daa01dc10980db0066001c0d1807d036603bc005407d800e099406d80010daa07a409f876316fe09f432e81690c7d01de004804d000e099406d80010daa00cc0d1805b0366047c077863e80b7000436a8007031e04fc084404f8cba250a026c00900021b54003808b035611642bc801b81d6087c64082148013000400481570b8e00040048157225200cc00d87f7134226ac5e98c6b175e4c2400e84c10bd239b40b2877b0a9e3d24529804d0dae2c2c1e189da809b1fdc4d08bd30036000400481571346307400e9129006617a40b2877b0a9e31ac52989ab175e4c24027401d809a001a00dc173000100260009129226a1b5400488490a9a16c46f984c4801300048948033000e0024260801b0ef615342d887f71cda26841d48bd318d604d436b8a91162a325c3f885f505de002a00dc001225244d436a80070b3e153410c849f014a033403b81f3008a001c14c818f0066068c5a18da500fa416409b801b0fb61952004c001225244d400381a3001206ec6fc854d0b6203dc33482a5026e36940f4813f169211543c084970569002600381310346002433482a5026e36947f081e88013167c2534001800e00243698033000e002402d801d00ce00040d187f9134626a44d589ad183a2d6c5d788672612024c13780ef0bd2077c5758a8915da34543b785ed012e144439580a0812700cc004801d000e00040f4813f109213ec2a584450fb638541139066803b016c00380090002022c00e81e90ec613ec3ed8262803b001c0008009006609ec05f8067034609bc0f780eb01ca007403d84e50175007603381a3073e0e8415480bb0126007202dc07300130314004805b00661fd44d58baf261226845e989a3183a17b492e8a75032602860ff87e517c9002605087f51346031457885f10012000400381a3126a18cc57e805b163200cc54b89ab175e4c244d68867134231ac59b8979012e4a7c07f90bf21e624e4303905307be254c4a787d500620da43f2841f05da1c82062c001018a0022050c0090002016c0628001000e068c49a80330fea26ac5d793090d3e26b443389a118d62cdc5e986ed01a20eac0718e0d01ce17c47a480a081cf00cc54483e31c6a34fc5fc83690fae1da4115884e81c700cc545809707c62862068c03315262be41f180ff012e20941b482ed0d850316019800703461bb40458099a07a041c13d81e900f203ac0d4405b80020024003805b102a1bb4132877d03da3b540dc837b0d99016e00080090cb2001c3768759043a03ac143403589be169a004c7f5135a219c4d58baf13462f7c00080330012158c01a8933018a016c58a8a9716322bf431980970e99016e3fa89a317be24cc2b189a118d62f4c60e805b03861fd44d18bdf1266268459b8bd301322be41f18d3f01fe20942dc86a906d102663fa89a117a60eac2f889a916b6193c4f3809907ce0282062c0350002001c034c1bb038900d600487f5135a219c4d58baf13522d6c4d18979000200cc01a8069141a2c5454b8b190c9e17c43b78fd5012e02843b68bd11c5a14642398a390e410286395878d0fca39b42f785c0812f00cc00381a303820f840508097081d01a62be87f5135a219c4d58baf13422f4c0008033000e068c2f4805b00d20eac1f180c480d300cc02d800703462c441f18069018b286478080a1012f0ea4062826e80b700cc5488cff152500d600385e9013500263fa89a117a6002404b80e300121fd44d08c6b166e26a45ad80010066001c04580e7006a283458a8a97155a2c6492982350bc6397402d80d0806b06ec3fa89a117a600040038c970bea17e401a40e795ee46748f34035806a42e432e82f281c700243fa89a117a600040198007012e022c13d80bf0197167410c8146817f01dc07981e4812f2bc41f192a88117036c382827f1202320403fc0eb03e50026000800704ca0024000865b0eb2) (ReplayFast.packedGroup 6 0x1c8403288af118a0784269890b024a110c36d81cb0d0500ae00084cd02c600bc13c80ab0002058c266815d005500be0008245099a05740e3802b221a271446f8d551d1a092c07b80c304d60a8c1158f9a805700bc78c87750eee001c2f685eb044a00aa017c001048a17e44dc89b3127a2f4c7f480f704ad00ae00081c7048a155c3df878c802f00040128245001e0df40bc81630c8e133401581e7000609d40098019002e09e436d932710c217bc00385f10072112c462802f0249005e0008179099a058c012802b001e000c13a8013003209140f3854f0c8e00cc0e387bf08ee00dc00b878c806f00040f3891f006e00e600385ef0be2089201bc001002609d40b186471e320f0c4dd89b3022e25f45e982b30e4238ac27a809c802f0b6c1f2806f002d00ce0008179001e00ac0018013004a09140b181e7099a00648ba824b0e2215340d180a7023a257c02885bf05a2076c151877f012a15bc29a84250f96272c8a582f3060e219c0de80c300ea1042015c001000e158c007817902c6191c266800304ea004c00c82a30efe28bc4e184f7183a3c6402f4025800200ac146800102c613340bc802504f200cc00781a30b3a0864055876900323a4c01b8229008a199c5ae40258002001c015800f02f2058c32384cd004a0a8c01c8275002600644f38a2f138a270c2f685cf11fe307413383251e32024201cc131006f167410c85711ca601e42829101007100ce000808103ce17a4015c001001e05e40b18647099a0076151800102f2150400182750026006400bc9e701ae270a007c001000e05e40b18647099a13641ee801704f21b6c9938861003a071c0198245001e17e40389179138a272c3a985ed1aaa03f41128d890f19003e0008033002e0074029827909b200240b184cd02f200ac0f3800f074a15342d891450432394c83387c102f500ce000801704f200740e38163099a05e443084d907ba0ec42be82b70222237446f88e911ea2714708818d0ba2286200ec001002e13640b184cd022a0072015c00109b200040038179099a17bc1228861264e17c4112802b005f180c300878c803b00040bc827910c20f741d882b70156237446f877511d223d40b88e10802f000426c817902c6191c266801703ce00740e3802f1d420912017c01d002e00940b280010a82136400484cd07ba0ec40bc816f0b42021c0a49059204238442cd874711d21f6c4e1819080570004003824502f2191c2668e7722f227143aa87530be224f415381451f9e0ca419382f4804b0004146401d8002001c00b81e7099a13641ee83b102f2058c323801d048a153c1af8371016e0a9c4d986030c0223ac4e28f5b0be20e04637802b05d21e3200ec001002e079c26c80090b5217a42a0801d000215042d484d9074a05bc2d0808709d6052438e85951c4640843ed810b01861d1c6e58062803b1534388805109920f442d340178002133400e8017048a155c2fc80b6802f0004003801d09b200240ae81c70e2e13340bc81630c8e167410c8e5306be009412586d907e6005c2eb85ff0bfa1e342f6802a802f0004003817902c61b6426684d907ba191c64b80b71b7627142af855d11be005a012c001000e0d7c26684d907ba0ec42a68711014a0abc18987cb0ed231bc68989c3046e23a43e280d8803b000426c800902ba13340bc800d001e03dc0dd81e2801f000400682450ac6058c125800f0bea02243b482d3165d003e00383dd076239dc0239178801b1674069400b938a237c15b4009800213340098019230d001e0008276800b1da478140018012001c369800f004a17a40078001000a016401980250012002c00e87f713562ebc98489ad10ce268459b8bd313463074006869f000e068c49a8285075203442f8881d07561d440a580e2804b003400280b10001003e007800b0012196470a800703d2003400280330509003e0058005006d003600580050012000436a8033000e068c04c400b8012001c3698005000219cc004838b0016130400681511cda1fdc4d189a1030217a43ff8bdf183a2f4c0d8819b07862bd458583ab0295003600280010ce600cc02980090daa001c0d1827b0b621534006879308aa07a40f281a901d6011407480a480170014000800b003a0542005c005000219cc004803300a6001c041828a800b002400086d50066001c0d180050cb2041c06d820f011609945bf8763027e07cc077800b049e4012005c0050012196400086d501b62dfc003820f0ec607cc045803301de04fc1328107001648fc0fc400b800e0014004820f0fee268459b8bd301b61d8c0f9865900021b545bf81cf04ca022c126844d01be0e6c02185e90015001600480070da600bc002800f09821fdc73689a10bd217b41e18bd313e22bc40708aec801f0014004802f0002003c012839d026500963fb89a117a600740544005806600240178001000e056c260800502be1fdc73689ab0bde17c41e18baf00ae4c240a286890fee26845e9800102da0f8c37188251616013c57a400582b613040198009005e093434f800109321fdc73689a3134226ac1d4818118a62f4c59b8baf261200fc02185ef078601940a2802512b225d43758005163218cc32482671faa082c2618682800b00cc59b8bd307c6325c4128c3900b60014302808f0e55016e5498a8b009f383443e40438066)) (q (ReplayFast.packedGroup 6 0x1bdc3a38013030611bc0c58581033100460038f190be20cea007c0010016002400a81c700ce13340b181e70afa1ffc12582a3003209e4373800f04ea004c180895d12ca259c5e98baf117a1dfc0138c96801f00243f686610022122c0074019800200242be80190026007402b84d8803b000403384cd2042008c8bc9187033e05aa00cc121001100560008067099a058c00581e700121a7c08a8019048a153c00a80ed0546007438b86610efa000c00d84d904f200a4144873f0e8e40848bc9187033e180417486bc8053000426c83b106be285c1c0830911d623a408089c31871007600081e70a9e058c13a82fb0bde17c400e8f19137226cc49888ff17a615b419280211112035200ec001000e079c2a7825d028a222c01089c5138624c47ea80d50ad9006e0008067048a1334004869f0e2e000c26c835f0762006c3a390211eb645e48c3819f1366180435e88e705d20e0200dc0090efa1be4093842900dd0056000800b03ce0064122854f022a058c00480f10306006c13a82fb003a000413c854d00121bdc00581e7048a153c03385ef0be200a43968433087212fc2428481002a0b6c015802d138a270c60e8fd504ce3c64103402d8002001c15184cd18723834010878b028a00c484a8f18805707dc43a93c3015900a60008007054609140f385ef0be2007c33e868304a6080c12d8039028a229401089c51396237c433871906d1008600084cd009e1dfa00fc00105460914266895d12ce2f4c433877f18723834185877300721e3200ec00105f613641af90950095006e000800901e216fc2a68067099a000c17b84d91ca6027c8bc40198002001c03384cd02c6002c0f380090fda00f409485a9049603b415182790e3a19543738467091a122c08580411c4615dc35f801904ea004c17d8e790bde25944b38c5310ce302418585f10fae0974018816f0996220a00cc00914d6019c00182ab23e60ff418240178002001c00581e7009203e4373854f09b20d7c1f6939522aa23844408917124a17bc6f84011801215043f6859b20b21682007c21b0fc1002e004800b0cb21bb40468001001600243768107019609140078557003613342fc8627138a24f40519211038d003e00580090dda041c81e80790036003c2bc84530436061c121400f8012002c801800d800600ea005c001001205740e3800b00ce1e1403982fb001a1b4c26c835f07b20ef41228c2312fe06dc087400d8002002c03982fb00121e14033815d038e1b4c26c835f07b20ef4122859d184625fc5378250801700040ae81c7099a003415180cf000200440e8801f05460574006800f034613340b180090fda1674010800b0696092c13c827b04ea004c17d86e709a207f44e18c090efe325c8af87d7064a1dcc2fa83590b26134c21b84671cf2220c4b2401180020a8c00684cd02ba071c067815d00121fb42ce82510916005c30a8592801b000400781a3099a05740e381630012000c00682750546091407f80110496015400c827904f6012437381fd1126237448a893b1386048c1b491e91a6211b470680af04620d6200cc001001200443968a6b0006004c00e801901861abc9e1901b0a66169a00cc0010546133400c81690099007600486f9073200541888241063e0a041388103072900661d481e90f8617d401a82f2802f122c5139270801f000400384cd02ba071c0b1856309b20ec41ee835f001e091446a88dd11be307447489c51eb63c6470880710ea605d4428400f87ba0ec400487ed0b3a00846048c1d11d23d6c02583810e8e1df4144806c801700240ae81dd00aa02ca004c0010016079c2e3800880170004007900304960024033800b048a155c0bc807304ea193c0ae81c701fe3f04060827901161362007c0010012019c1468007000200240bc807304ea193c033800b048a155c0ae81c701fe03040b180130bda17ac007824b0db211c412f8d091b5a0c942dc832312760d6c11c895d11e225e406e84411cf22dbc1e182b9086e102c0e08358801f0024424854d0b620864833400b80020024424817900e609d4327801300ce111426c83b10016079c40e855106e226ca005c24900130004004828d0002005c004800f099a05e40458279001609d400c864f2006092c0ec800f002e022c0d180cb031e03cc0f7400b8002005c007808b04f2002426681790cb61d646c9824b0dc2002c12285f908e200743b48060803b0004122826907ae19d2005c017001e022c3ac8028801300042668179003a0914004800b03ce153c00182750026006400080070c9e079c0d1837d099a0a8c3bf8eb7138617bc2f88323183a25e440e872307520f0c144814505223692012c1e903be058407781f500f1002e0008009003a091400784cd02f2022c13c800b004a09d4009864f2006092c0da896b16b6271c0634025801e002400e8068801700040078009099a0cd400c40098002003c26684d90012099413c80250ed2002c597402580021364004800f003a06ec102401d8002003c2668179002e026c13a864f0039005e00084d90012000426684d907ba0ec400781790cb61d64132827906be0adc11a857b1a25003e0008017051a00040038025048a133400b85f90aae003c1be817902c6191c2b1802b04ea004c00c8e2b1dc217b42f589c5138625846aa8c1d12f2188c78c802d0e46) (ReplayFast.packedGroup 4 0x2400186590dda0234000800b03ce17a4000800b03ce001c122854f000600243768107001e084c00680130022032439681c7070a03fc14280051a2d0046000800d002609d4151800b03ce001c122854f099a13641af83b11eb6461c4dc89b311fe239c38f400d801e00240068002801f000400180090dda041c00581e7000e09142a786591c2a01e400781c701fe00440098005103a3d6c1d484d902c2009439681f9250a08ca008c00300121d6413282f6801f000400180090dda041c32c8e1500f2153426685bf00ba09642dd84d90bea45e43a382f70025001e000800b03ce17a4000857d0012000c18e813909b2004c00e40038002002c0f385e90002058c00581e700ce00540e3800f048a153c15180ff000e092c076800304ea004c17d91550bde17c41928323002209e400f83008023000400581e70a9e002412686f9000a009a001c0010496091403384cd0006006c00b8278800f0004003800f048a00540e380ff00ce0a8c266800b0012079c2a787bf02c61bdc00c802309b2000c13a82fb22aa0c9419180050022008443e87a9138a28bc20f902c800b000415184cd137226cc46f893d17a60da42c480050efd009e00081e71e32004410584c319320082011c9b527290066000854d0012)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2458782 : (runProg 6 (evenMask 217) (s2458782,get4 s2458782 0) p2458782).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1_H3_R1.H2 := by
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
  have Z376 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z382 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z383 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z402 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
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
  have Z446 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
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
  have Z471 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z513 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z532 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z538 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z548 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z549 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z559 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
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
  have Z633 := (m.sepC 13 (by decide))
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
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
  have Z670 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z673 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z676 := (m.upC 13 1 [9, 5, 29] (by decide))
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
  have Z739 := (m.sepC 15 (by decide))
  have Z742 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z745 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z766 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z769 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z778 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z800 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z808 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z809 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z826 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z828 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z832 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z834 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z837 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z847 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z849 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z850 := (m.upC 17 0 [16, 21, 25] (by decide))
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
  have Z954 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z955 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z957 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z958 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z963 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z964 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z983 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z985 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z994 := (m.upC 19 1 [23, 27, 3] (by decide))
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
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1193 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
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
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1297 := (m.upC 25 1 [24, 27, 17] (by decide))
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
  have Z1334 := (m.upC 26 0 [24, 30, 10] (by decide))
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
  have Z1424 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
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
  have Z1475 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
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
  have Z1499 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1500 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1512 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1513 := (m.upC 29 1 [28, 25, 13] (by decide))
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
  have Z1649 := (m.upC 32 0 [33, 40, 0] (by decide))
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
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1718 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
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
  have Z1758 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1772 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1773 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1774 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1775 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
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
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1834 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1842 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1863 := (m.upC 36 0 [38, 32, 44] (by decide))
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
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1920 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1925 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1947 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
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
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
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
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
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
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2277 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2289 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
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
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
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
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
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
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2617 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2625 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2629 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2637 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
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
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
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
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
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
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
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
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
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
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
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
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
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
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3621 := (m.bitC 32 0 (by decide))
  have Z3623 := (m.bitC 32 1 (by decide))
  have Z3627 := (m.bitC 32 3 (by decide))
  have Z3629 := (m.bitC 32 4 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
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
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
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
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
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
  have Z3925 := (m.pairC 1 0 49 0 (by decide))
  have Z3926 := (m.pairC 1 1 49 0 (by decide))
  have Z3927 := (m.pairC 1 0 50 0 (by decide))
  have Z3928 := (m.pairC 1 1 50 0 (by decide))
  have Z3929 := (m.pairC 1 0 52 0 (by decide))
  have Z3930 := (m.pairC 1 1 52 0 (by decide))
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
  have Z3965 := (m.pairC 2 0 49 0 (by decide))
  have Z3966 := (m.pairC 2 1 49 0 (by decide))
  have Z3967 := (m.pairC 2 0 50 0 (by decide))
  have Z3968 := (m.pairC 2 1 50 0 (by decide))
  have Z3969 := (m.pairC 2 0 52 0 (by decide))
  have Z3970 := (m.pairC 2 1 52 0 (by decide))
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
  have Z4001 := (m.pairC 7 0 49 0 (by decide))
  have Z4002 := (m.pairC 7 1 49 0 (by decide))
  have Z4003 := (m.pairC 7 0 50 0 (by decide))
  have Z4004 := (m.pairC 7 1 50 0 (by decide))
  have Z4005 := (m.pairC 7 0 52 0 (by decide))
  have Z4006 := (m.pairC 7 1 52 0 (by decide))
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
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4038 := (m.pairC 19 0 42 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4053 := (m.pairC 25 0 42 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4147 := (m.pairC 49 0 50 0 (by decide))
  have Z4148 := (m.pairC 49 0 52 0 (by decide))
  have Z4150 := (m.pairC 49 0 59 0 (by decide))
  have Z4152 := (m.pairC 49 0 62 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4155 := (m.pairC 50 0 59 0 (by decide))
  have Z4157 := (m.pairC 50 0 62 0 (by decide))
  have Z4159 := (m.pairC 52 0 59 0 (by decide))
  have Z4161 := (m.pairC 52 0 62 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  intro h27 h28 h32 h44 h46 h58 h59 h61 h62 h64 h91 h105 h112 h120 h122 h125
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u105 := negOk (f:=f) (i:=105) (fun eq => h105 ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u96 := (R u32 Z1587 32)
  have u110 := (R u46 Z2329 46)
  have u48 := (R u112 Z2435 112)
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u126 := (R u62 Z3158 62)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2458782 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3086,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z856,Z3927,Z856,Z856⟩,(R Z1584 u96 96),Z2399⟩,⟨⟨(R u7 Z295 7),Z3385,(R u7 Z295 7),(R u7 Z295 7)⟩,⟨Z1000,Z4015,Z1000,Z1000⟩,Z1775,(R Z2565 u58 58)⟩,⟨⟨(R u27 Z490 27),Z3627,(R u27 Z490 27),(R u27 Z490 27)⟩,⟨(R u71 Z1155 71),Z4134,(R u71 Z1155 71),(R u71 Z1155 71)⟩,(R u46 (R u6 Z1925 6) 46),(R u120 Z2684 120)⟩,⟨⟨(R u46 (R u6 Z653 6) 46),Z3816,(R u46 (R u6 Z653 6) 46),(R u46 (R u6 Z653 6) 46)⟩,(R Z1450 u61 61),Z2185,(R u120 Z2835 120)⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3231,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z892,Z3947,Z892,Z892⟩,(R u1 Z1655 1),Z2422⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3467,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨Z1043,Z4038,Z1043,Z1043⟩,Z1822,Z2601⟩,⟨⟨(R (R Z550 u28 28) u44 44),Z3668,(R (R Z550 u28 28) u44 44),(R (R Z550 u28 28) u44 44)⟩,(R u57 (R u27 Z1229 27) 57),(R u7 Z1977 7),(R Z2721 u61 61)⟩,⟨⟨(R u7 Z703 7),Z3858,(R u7 Z703 7),(R u7 Z703 7)⟩,(R Z1477 u125 125),Z2252,(R u120 Z2887 120)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z3261 u125 125),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z931,Z3969,Z931,Z931⟩,Z1710,(R u112 Z2486 112)⟩,⟨⟨(R u65 Z411 65),Z3519,(R u65 Z411 65),(R u65 Z411 65)⟩,⟨(R u6 Z1076 6),Z4062,(R u6 Z1076 6),(R u6 Z1076 6)⟩,Z1847,Z2632⟩,⟨⟨Z576,Z3722,Z576,Z576⟩,(R (R Z1293 u28 28) u58 58),(R u112 Z2042 112),(R Z2750 u125 125)⟩,⟨⟨(R u32 Z745 32),Z3881,(R u32 Z745 32),(R u32 Z745 32)⟩,(R u62 (R u32 Z1494 32) 62),(R u112 Z2268 112),(R u120 Z2903 120)⟩⟩,⟨⟨⟨(R u6 Z261 6),Z3333,(R u6 Z261 6),(R u6 Z261 6)⟩,⟨(R Z975 u28 28),Z3993,(R Z975 u28 28),(R Z975 u28 28)⟩,Z1743,(R u121 Z2525 121)⟩,⟨⟨Z454,Z3577,Z454,Z454⟩,⟨(R u7 Z1118 7),Z4110,(R u7 Z1118 7),(R u7 Z1118 7)⟩,Z1884,Z2657⟩,⟨⟨Z616,Z3778,Z616,Z616⟩,(R u27 Z1339 27),Z2086,Z2786⟩,⟨⟨(R u1 Z809 1),Z3905,(R u1 Z809 1),(R u1 Z809 1)⟩,(R u32 (R u27 Z1540 27) 32),(R (R Z2326 u110 110) u125 125),(R (R (R u121 (R Z2945 u105 105) 121) u122 122) u125 125)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3096,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z866,Z3933,Z866,Z866⟩,(R u32 Z1601 32),(R u112 Z2409 112)⟩,⟨⟨(R u71 Z302 71),Z3412,(R u71 Z302 71),(R u71 Z302 71)⟩,⟨Z1004,Z4021,Z1004,Z1004⟩,Z1784,Z2573⟩,⟨⟨Z504,Z3635,Z504,Z504⟩,⟨(R u32 Z1168 32),Z4147,(R u32 Z1168 32),(R u32 Z1168 32)⟩,(R u70 Z1944 70),Z2688⟩,⟨⟨(R u70 Z670 70),Z3821,(R u70 Z670 70),(R u70 Z670 70)⟩,(R Z1454 u61 61),(R (R Z2194 u44 44) u59 59),(R u120 Z2839 120)⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),(R (R Z3236 u59 59) u64 64),(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z897,Z3955,Z897,Z897⟩,(R u65 Z1676 65),Z2434⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3472,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨(R Z1053 u69 69),Z4043,(R Z1053 u69 69),(R Z1053 u69 69)⟩,Z1826,Z2613⟩,⟨⟨Z554,Z3696,Z554,Z554⟩,(R u57 Z1235 57),(R u71 Z1993 71),(R Z2726 u61 61)⟩,⟨⟨(R u71 Z714 71),Z3862,(R u71 Z714 71),(R u71 Z714 71)⟩,Z1481,(R u112 Z2256 112),(R u120 Z2891 120)⟩⟩,⟨⟨⟨Z161,(R u120 (R u112 Z3298 112) 120),Z161,Z161⟩,⟨(R Z949 u91 91),Z3977,(R Z949 u91 91),(R Z949 u91 91)⟩,Z1720,(R u57 Z2493 57)⟩,⟨⟨Z425,Z3546,Z425,Z425⟩,⟨(R u70 Z1091 70),Z4081,(R u70 Z1091 70),(R u70 Z1091 70)⟩,Z1851,Z2641⟩,⟨⟨Z580,Z3743,Z580,Z580⟩,Z1306,(R u120 Z2049 120),(R u62 Z2758 62)⟩,⟨⟨(R u112 Z769 112),Z3885,(R u112 Z769 112),(R u112 Z769 112)⟩,(R u62 Z1500 62),(R u46 Z2277 46),(R u120 Z2907 120)⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3341,(R u70 Z272 70),(R u70 Z272 70)⟩,⟨Z979,Z3997,Z979,Z979⟩,Z1748,(R u121 Z2532 121)⟩,⟨⟨Z463,Z3591,Z463,Z463⟩,⟨(R u7 Z1126 7),Z4116,(R u7 Z1126 7),(R u7 Z1126 7)⟩,Z1892,Z2667⟩,⟨⟨Z625,Z3784,Z625,Z625⟩,(R (R (R u27 Z1347 27) u28 28) u59 59),Z2126,Z2806⟩,⟨⟨(R u65 Z826 65),Z3911,(R u65 Z826 65),(R u65 Z826 65)⟩,(R u27 Z1545 27),(R u62 (R u46 Z2335 46) 62),(R u121 Z3036 121)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z3100 u122 122),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z875,Z3939,Z875,Z875⟩,(R (R u32 Z1611 32) u64 64),(R u112 Z2413 112)⟩,⟨⟨(R u71 Z310 71),Z3432,(R u71 Z310 71),(R u71 Z310 71)⟩,⟨(R Z1025 u5 5),Z4026,(R Z1025 u5 5),(R Z1025 u5 5)⟩,Z1795,Z2583⟩,⟨⟨(R Z525 u91 91),Z3645,(R Z525 u91 91),(R Z525 u91 91)⟩,⟨(R u120 Z1196 120),Z4153,(R u120 Z1196 120),(R u120 Z1196 120)⟩,Z1958,(R u120 Z2692 120)⟩,⟨⟨Z686,Z3830,Z686,Z686⟩,Z1460,Z2214,Z2844⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3245,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨(R u27 Z903 27),Z3959,(R u27 Z903 27),(R u27 Z903 27)⟩,(R Z1687 u105 105),(R u112 Z2469 112)⟩,⟨⟨(R u1 Z376 1),Z3498,(R u1 Z376 1),(R u1 Z376 1)⟩,⟨(R u6 Z1060 6),Z4051,(R u6 Z1060 6),(R u6 Z1060 6)⟩,Z1833,(R Z2618 u59 59)⟩,⟨⟨Z564,Z3710,Z564,Z564⟩,(R u121 Z1260 121),(R u71 Z2000 71),Z2733⟩,⟨⟨(R u71 Z723 71),Z3868,(R u71 Z723 71),(R u71 Z723 71)⟩,(R u62 (R u32 Z1485 32) 62),(R u112 Z2260 112),(R u120 Z2895 120)⟩⟩,⟨⟨⟨Z187,Z3319,Z187,Z187⟩,⟨Z954,Z3981,Z954,Z954⟩,Z1725,(R u57 Z2502 57)⟩,⟨⟨Z437,Z3564,Z437,Z437⟩,⟨(R u70 Z1099 70),Z4087,(R u70 Z1099 70),(R u70 Z1099 70)⟩,Z1866,Z2645⟩,⟨⟨Z599,Z3752,Z599,Z599⟩,(R Z1317 u122 122),(R u57 Z2070 57),(R u62 Z2762 62)⟩,⟨⟨Z792,Z3897,Z792,Z792⟩,(R (R Z1530 u96 96) u126 126),(R u46 Z2283 46),(R u120 Z2911 120)⟩⟩,⟨⟨⟨(R u70 Z276 70),Z3372,(R u70 Z276 70),(R u70 Z276 70)⟩,⟨Z985,Z4003,Z985,Z985⟩,Z1754,Z2545⟩,⟨⟨Z471,Z3614,Z471,Z471⟩,⟨(R u71 Z1139 71),Z4122,(R u71 Z1139 71),(R u71 Z1139 71)⟩,(R Z1904 u69 69),Z2676⟩,⟨⟨(R u6 Z635 6),Z3791,(R u6 Z635 6),(R u6 Z635 6)⟩,Z1417,(R (R (R Z2164 u105 105) u110 110) u122 122),Z2820⟩,⟨⟨(R u65 Z834 65),Z3917,(R u65 Z834 65),(R u65 Z834 65)⟩,Z1550,(R u62 (R u46 Z2348 46) 62),Z3052⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z3104 u122 122),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z882,Z3943,Z882,Z882⟩,(R u1 Z1644 1),(R u112 Z2418 112)⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3439,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨Z1035,Z4032,Z1035,Z1035⟩,Z1799,(R Z2591 u122 122)⟩,⟨⟨Z532,Z3658,Z532,Z532⟩,⟨(R u57 (R u27 Z1220 27) 57),Z4161,(R u57 (R u27 Z1220 27) 57),(R u57 (R u27 Z1220 27) 57)⟩,(R u7 Z1971 7),Z2701⟩,⟨⟨(R u7 Z695 7),Z3839,(R u7 Z695 7),(R u7 Z695 7)⟩,Z1468,(R Z2220 u105 105),Z2849⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3257,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u27 Z916 27),Z3965,(R u27 Z916 27),(R u27 Z916 27)⟩,Z1701,(R u112 (R Z2482 u110 110) 112)⟩,⟨⟨(R u65 Z396 65),Z3510,(R u65 Z396 65),(R u65 Z396 65)⟩,⟨(R u6 Z1069 6),Z4056,(R u6 Z1069 6),(R u6 Z1069 6)⟩,Z1840,Z2624⟩,⟨⟨Z569,Z3716,Z569,Z569⟩,Z1274,Z2005,Z2742⟩,⟨⟨(R u71 Z730 71),Z3876,(R u71 Z730 71),(R u71 Z730 71)⟩,(R u62 Z1490 62),Z2264,(R u120 Z2899 120)⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3325,(R u6 Z255 6),(R u6 Z255 6)⟩,⟨Z963,Z3987,Z963,Z963⟩,Z1733,(R u121 Z2516 121)⟩,⟨⟨Z446,Z3570,Z446,Z446⟩,⟨Z1105,Z4104,Z1105,Z1105⟩,(R Z1876 u5 5),Z2650⟩,⟨⟨Z609,Z3757,Z609,Z609⟩,(R Z1321 u122 122),(R u57 Z2078 57),(R u120 Z2780 120)⟩,⟨⟨(R u1 Z802 1),Z3901,(R u1 Z802 1),(R u1 Z802 1)⟩,(R u32 (R u27 Z1535 27) 32),(R Z2302 u61 61),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61)⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3378,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨Z994,Z4009,Z994,Z994⟩,Z1769,Z2557⟩,⟨⟨Z478,Z3619,Z478,Z478⟩,⟨(R u71 Z1148 71),Z4127,(R u71 Z1148 71),(R u71 Z1148 71)⟩,(R u6 Z1915 6),(R u120 Z2680 120)⟩,⟨⟨(R u6 Z647 6),Z3803,(R u6 Z647 6),(R u6 Z647 6)⟩,(R (R Z1424 u91 91) u96 96),(R (R (R Z2168 u105 105) u110 110) u122 122),(R Z2829 u56 56)⟩,⟨⟨Z847,Z3921,Z847,Z847⟩,Z1576,Z2394,(R (R (R (R Z3076 u28 28) u44 44) u58 58) u59 59)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3087,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z858,Z3928,Z858,Z858⟩,(R (R Z1585 u91 91) u96 96),Z2401⟩,⟨⟨(R u7 Z296 7),Z3386,(R u7 Z296 7),(R u7 Z296 7)⟩,⟨Z1001,Z4016,Z1001,Z1001⟩,Z1777,(R Z2566 u58 58)⟩,⟨⟨(R u27 Z493 27),Z3629,(R u27 Z493 27),(R u27 Z493 27)⟩,⟨(R u71 Z1156 71),Z4135,(R u71 Z1156 71),(R u71 Z1156 71)⟩,(R u70 Z1935 70),(R u120 Z2685 120)⟩,⟨⟨(R u70 Z661 70),Z3817,(R u70 Z661 70),(R u70 Z661 70)⟩,(R Z1451 u61 61),Z2188,(R u120 Z2836 120)⟩⟩,⟨⟨⟨Z35,(R (R (R Z3232 u59 59) u61 61) u64 64),Z35,Z35⟩,⟨Z894,Z3948,Z894,Z894⟩,Z1661,Z2424⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3469,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨Z1045,Z4039,Z1045,Z1045⟩,(R Z1823 u44 44),Z2604⟩,⟨⟨(R (R Z551 u28 28) u44 44),Z3670,(R (R Z551 u28 28) u44 44),(R (R Z551 u28 28) u44 44)⟩,(R u57 (R u27 Z1231 27) 57),(R u7 Z1978 7),(R Z2722 u61 61)⟩,⟨⟨(R u7 Z704 7),Z3859,(R u7 Z704 7),(R u7 Z704 7)⟩,(R Z1478 u125 125),Z2253,(R u120 Z2888 120)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z3263 u125 125),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z937,Z3970,Z937,Z937⟩,Z1715,(R u112 (R Z2487 u110 110) 112)⟩,⟨⟨(R Z417 u105 105),Z3522,(R Z417 u105 105),(R Z417 u105 105)⟩,⟨(R u6 Z1077 6),Z4078,(R u6 Z1077 6),(R u6 Z1077 6)⟩,Z1848,Z2633⟩,⟨⟨Z577,Z3724,Z577,Z577⟩,(R Z1294 u58 58),(R u120 Z2043 120),(R Z2751 u125 125)⟩,⟨⟨(R u32 Z751 32),Z3882,(R u32 Z751 32),(R u32 Z751 32)⟩,(R u62 (R u32 Z1496 32) 62),Z2269,(R u120 Z2904 120)⟩⟩,⟨⟨⟨(R u6 Z263 6),Z3335,(R u6 Z263 6),(R u6 Z263 6)⟩,⟨(R Z976 u28 28),Z3994,(R Z976 u28 28),(R Z976 u28 28)⟩,Z1744,(R u121 Z2528 121)⟩,⟨⟨Z457,Z3578,Z457,Z457⟩,⟨(R u7 Z1120 7),Z4112,(R u7 Z1120 7),(R u7 Z1120 7)⟩,Z1886,Z2661⟩,⟨⟨Z618,Z3780,Z618,Z618⟩,(R (R (R u27 Z1344 27) u28 28) u59 59),Z2117,(R u120 Z2791 120)⟩,⟨⟨(R u1 Z811 1),Z3906,(R u1 Z811 1),(R u1 Z811 1)⟩,(R u32 (R u27 Z1541 27) 32),(R (R (R Z2327 u105 105) u110 110) u125 125),(R u121 Z3026 121)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3097,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z868,Z3934,Z868,Z868⟩,(R u32 (R Z1608 u28 28) 32),(R u112 Z2410 112)⟩,⟨⟨(R u71 Z303 71),Z3415,(R u71 Z303 71),(R u71 Z303 71)⟩,⟨Z1013,Z4022,Z1013,Z1013⟩,Z1786,Z2577⟩,⟨⟨Z507,Z3641,Z507,Z507⟩,⟨(R u32 Z1174 32),Z4148,(R u32 Z1174 32),(R u32 Z1174 32)⟩,(R u70 Z1947 70),Z2689⟩,⟨⟨(R u70 Z673 70),Z3823,(R u70 Z673 70),(R u70 Z673 70)⟩,Z1456,(R (R Z2195 u44 44) u59 59),(R u120 Z2840 120)⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),(R (R Z3237 u59 59) u61 61),(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z898,Z3956,Z898,Z898⟩,(R u65 Z1679 65),(R u112 Z2466 112)⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3488,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨(R Z1055 u69 69),Z4045,(R Z1055 u69 69),(R Z1055 u69 69)⟩,Z1827,(R Z2615 u59 59)⟩,⟨⟨Z556,Z3703,Z556,Z556⟩,(R u121 Z1249 121),(R u71 Z1994 71),Z2727⟩,⟨⟨(R u71 Z717 71),Z3863,(R u71 Z717 71),(R u71 Z717 71)⟩,(R u32 Z1482 32),Z2257,(R u120 Z2892 120)⟩⟩,⟨⟨⟨Z162,(R u120 (R u112 Z3307 112) 120),Z162,Z162⟩,⟨(R Z950 u91 91),Z3978,(R Z950 u91 91),(R Z950 u91 91)⟩,Z1721,(R u57 Z2496 57)⟩,⟨⟨Z431,Z3547,Z431,Z431⟩,⟨(R u70 Z1093 70),Z4083,(R u70 Z1093 70),(R u70 Z1093 70)⟩,Z1852,Z2642⟩,⟨⟨Z583,Z3746,Z583,Z583⟩,Z1307,(R u120 (R u112 Z2051 112) 120),Z2759⟩,⟨⟨(R u112 Z772 112),Z3886,(R u112 Z772 112),(R u112 Z772 112)⟩,Z1512,(R u46 Z2278 46),(R u120 Z2908 120)⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3351,(R u70 Z273 70),(R u70 Z273 70)⟩,⟨Z981,Z3998,Z981,Z981⟩,Z1749,Z2537⟩,⟨⟨Z466,Z3593,Z466,Z466⟩,⟨(R u7 Z1127 7),Z4117,(R u7 Z1127 7),(R u7 Z1127 7)⟩,Z1895,(R Z2670 u56 56)⟩,⟨⟨(R Z627 u69 69),Z3786,(R Z627 u69 69),(R Z627 u69 69)⟩,(R (R u27 Z1348 27) u59 59),(R u46 Z2135 46),Z2817⟩,⟨⟨(R u65 Z828 65),Z3912,(R u65 Z828 65),(R u65 Z828 65)⟩,(R u27 Z1546 27),(R u62 (R u46 Z2337 46) 62),(R u121 Z3037 121)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z3101 u122 122),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z876,Z3940,Z876,Z876⟩,(R (R u32 (R Z1612 u28 28) 32) u64 64),(R u112 Z2414 112)⟩,⟨⟨(R u71 Z311 71),Z3433,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨(R Z1027 u5 5),Z4027,(R Z1027 u5 5),(R Z1027 u5 5)⟩,Z1796,Z2586⟩,⟨⟨(R Z526 u91 91),Z3652,(R Z526 u91 91),(R Z526 u91 91)⟩,⟨(R u120 Z1202 120),Z4155,(R u120 Z1202 120),(R u120 Z1202 120)⟩,(R u7 Z1965 7),Z2693⟩,⟨⟨(R u7 Z688 7),Z3833,(R u7 Z688 7),(R u7 Z688 7)⟩,Z1462,(R Z2217 u105 105),Z2845⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3247,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z905,Z3960,Z905,Z905⟩,Z1693,(R u112 Z2470 112)⟩,⟨⟨(R u1 Z379 1),Z3505,(R u1 Z379 1),(R u1 Z379 1)⟩,⟨(R u6 Z1063 6),Z4052,(R u6 Z1063 6),(R u6 Z1063 6)⟩,Z1834,(R Z2619 u59 59)⟩,⟨⟨Z565,Z3712,Z565,Z565⟩,(R u121 Z1261 121),(R u71 Z2002 71),Z2736⟩,⟨⟨(R u71 Z726 71),Z3873,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1486,(R u112 Z2261 112),(R u120 Z2896 120)⟩⟩,⟨⟨⟨Z188,Z3320,Z188,Z188⟩,⟨Z955,Z3982,Z955,Z955⟩,Z1727,(R u57 Z2503 57)⟩,⟨⟨Z440,Z3566,Z440,Z440⟩,⟨(R u70 Z1100 70),Z4089,(R u70 Z1100 70),(R u70 Z1100 70)⟩,Z1869,Z2646⟩,⟨⟨(R Z601 u5 5),Z3753,(R Z601 u5 5),(R Z601 u5 5)⟩,(R Z1318 u122 122),(R u57 Z2072 57),(R u62 Z2770 62)⟩,⟨⟨(R u1 Z795 1),Z3898,(R u1 Z795 1),(R u1 Z795 1)⟩,(R (R Z1531 u96 96) u126 126),(R u46 Z2285 46),(R u57 Z2926 57)⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3373,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z986,Z4004,Z986,Z986⟩,Z1758,Z2548⟩,⟨⟨Z472,Z3615,Z472,Z472⟩,⟨(R u71 Z1142 71),Z4123,(R u71 Z1142 71),(R u71 Z1142 71)⟩,Z1905,Z2677⟩,⟨⟨(R u6 Z641 6),Z3792,(R u6 Z641 6),(R u6 Z641 6)⟩,Z1421,(R (R Z2165 u105 105) u110 110),Z2821⟩,⟨⟨(R u65 Z837 65),Z3918,(R u65 Z837 65),(R u65 Z837 65)⟩,(R u27 Z1552 27),(R (R u46 Z2351 46) u48 48),(R (R (R (R Z3073 u44 44) u58 58) u59 59) u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R u62 (R u46 Z3178 46) 62),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z884,Z3944,Z884,Z884⟩,(R u1 Z1647 1),Z2419⟩,⟨⟨Z315,Z3441,Z315,Z315⟩,⟨Z1037,Z4034,Z1037,Z1037⟩,Z1803,(R Z2592 u122 122)⟩,⟨⟨Z538,Z3660,Z538,Z538⟩,⟨(R u57 Z1223 57),Z4166,(R u57 Z1223 57),(R u57 Z1223 57)⟩,(R u7 Z1973 7),Z2704⟩,⟨⟨(R u7 Z697 7),Z3840,(R u7 Z697 7),(R u7 Z697 7)⟩,Z1471,(R Z2222 u105 105),Z2850⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z3258 u125 125),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z921,Z3966,Z921,Z921⟩,Z1704,(R u112 (R Z2483 u110 110) 112)⟩,⟨⟨(R u65 Z399 65),Z3512,(R u65 Z399 65),(R u65 Z399 65)⟩,⟨(R u6 Z1071 6),Z4057,(R u6 Z1071 6),(R u6 Z1071 6)⟩,Z1841,Z2625⟩,⟨⟨Z570,Z3718,Z570,Z570⟩,Z1277,Z2011,Z2745⟩,⟨⟨(R u71 Z732 71),Z3877,(R u71 Z732 71),(R u71 Z732 71)⟩,(R u62 Z1491 62),Z2265,(R u120 Z2900 120)⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3327,(R u6 Z256 6),(R u6 Z256 6)⟩,⟨Z964,Z3988,Z964,Z964⟩,Z1736,(R u121 Z2519 121)⟩,⟨⟨Z450,Z3572,Z450,Z450⟩,⟨Z1110,Z4106,Z1110,Z1110⟩,Z1880,Z2651⟩,⟨⟨Z610,Z3763,Z610,Z610⟩,(R u27 Z1333 27),(R u57 Z2080 57),(R u120 Z2782 120)⟩,⟨⟨(R u1 Z804 1),Z3902,(R u1 Z804 1),(R u1 Z804 1)⟩,(R u32 Z1537 32),Z2317,(R u121 Z2936 121)⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3380,(R u7 Z285 7),(R u7 Z285 7)⟩,⟨Z995,Z4010,Z995,Z995⟩,Z1772,Z2560⟩,⟨⟨(R u27 Z480 27),Z3620,(R u27 Z480 27),(R u27 Z480 27)⟩,⟨(R u71 Z1150 71),Z4129,(R u71 Z1150 71),(R u71 Z1150 71)⟩,(R u6 Z1918 6),Z2681⟩,⟨⟨(R u46 (R u6 Z648 6) 46),Z3805,(R u46 (R u6 Z648 6) 46),(R u46 (R u6 Z648 6) 46)⟩,(R (R Z1426 u91 91) u96 96),(R (R Z2169 u110 110) u122 122),(R Z2830 u56 56)⟩,⟨⟨Z849,Z3922,Z849,Z849⟩,(R (R Z1581 u91 91) u96 96),Z2395,(R (R (R (R Z3078 u28 28) u44 44) u58 58) u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3088,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z860,Z3929,Z860,Z860⟩,(R u32 Z1590 32),(R Z2404 u48 48)⟩,⟨⟨(R u7 (R Z298 u5 5) 7),Z3388,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨Z1002,Z4018,Z1002,Z1002⟩,Z1778,(R Z2567 u58 58)⟩,⟨⟨Z496,Z3632,Z496,Z496⟩,⟨Z1158,Z4137,Z1158,Z1158⟩,(R u70 Z1938 70),(R u120 Z2686 120)⟩,⟨⟨(R u70 Z664 70),Z3818,(R u70 Z664 70),(R u70 Z664 70)⟩,(R Z1452 u61 61),(R (R Z2191 u44 44) u59 59),(R u120 Z2837 120)⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),(R (R (R Z3233 u59 59) u61 61) u64 64),(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z895,Z3951,Z895,Z895⟩,(R u65 Z1670 65),Z2425⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3470,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨Z1048,Z4041,Z1048,Z1048⟩,(R Z1824 u44 44),Z2607⟩,⟨⟨(R (R Z552 u28 28) u44 44),Z3689,(R (R Z552 u28 28) u44 44),(R (R Z552 u28 28) u44 44)⟩,(R u57 (R u27 Z1232 27) 57),(R u71 Z1988 71),(R Z2724 u61 61)⟩,⟨⟨(R u7 Z706 7),Z3860,(R u7 Z706 7),(R u7 Z706 7)⟩,(R Z1479 u125 125),(R u112 Z2254 112),(R u120 Z2889 120)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R u120 Z3295 120),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R Z945 u91 91),Z3973,(R Z945 u91 91),(R Z945 u91 91)⟩,Z1716,Z2488⟩,⟨⟨Z421,Z3524,Z421,Z421⟩,⟨(R u70 Z1086 70),Z4079,(R u70 Z1086 70),(R u70 Z1086 70)⟩,Z1849,Z2637⟩,⟨⟨Z578,Z3733,Z578,Z578⟩,(R (R Z1295 u28 28) u58 58),(R u120 (R u112 Z2045 112) 120),(R Z2752 u125 125)⟩,⟨⟨(R Z761 u48 48),Z3883,(R Z761 u48 48),(R Z761 u48 48)⟩,(R u62 (R u32 Z1497 32) 62),Z2273,(R u120 Z2905 120)⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3337,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨(R Z977 u28 28),Z3995,(R Z977 u28 28),(R Z977 u28 28)⟩,Z1745,(R u121 Z2529 121)⟩,⟨⟨Z459,Z3579,Z459,Z459⟩,⟨(R u7 Z1122 7),Z4113,(R u7 Z1122 7),(R u7 Z1122 7)⟩,Z1889,Z2662⟩,⟨⟨Z619,Z3782,Z619,Z619⟩,(R (R (R u27 Z1345 27) u28 28) u59 59),(R u46 Z2122 46),(R u120 Z2792 120)⟩,⟨⟨(R u65 Z821 65),Z3907,(R u65 Z821 65),(R u65 Z821 65)⟩,(R u32 Z1543 32),(R (R Z2328 u105 105) u125 125),(R u121 Z3027 121)⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3098,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z872,Z3937,Z872,Z872⟩,(R (R u32 (R Z1609 u28 28) 32) u64 64),(R u112 Z2411 112)⟩,⟨⟨(R u71 Z308 71),Z3417,(R u71 Z308 71),(R u71 Z308 71)⟩,⟨Z1019,Z4023,Z1019,Z1019⟩,Z1789,Z2579⟩,⟨⟨Z513,Z3642,Z513,Z513⟩,⟨(R Z1186 u56 56),Z4150,(R Z1186 u56 56),(R Z1186 u56 56)⟩,(R u70 Z1950 70),(R u120 Z2690 120)⟩,⟨⟨(R u70 Z676 70),Z3824,(R u70 Z676 70),(R u70 Z676 70)⟩,Z1457,(R Z2196 u59 59),(R u120 Z2841 120)⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3243,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨(R u27 Z900 27),Z3957,(R u27 Z900 27),(R u27 Z900 27)⟩,(R u65 Z1682 65),(R u112 Z2467 112)⟩,⟨⟨Z368,Z3491,Z368,Z368⟩,⟨(R Z1056 u69 69),Z4047,(R Z1056 u69 69),(R Z1056 u69 69)⟩,Z1828,(R Z2616 u59 59)⟩,⟨⟨Z559,Z3707,Z559,Z559⟩,(R u121 Z1251 121),(R u71 Z1997 71),Z2729⟩,⟨⟨(R u71 Z720 71),Z3864,(R u71 Z720 71),(R u71 Z720 71)⟩,(R u32 Z1483 32),Z2258,(R u120 Z2893 120)⟩⟩,⟨⟨⟨Z163,Z3317,Z163,Z163⟩,⟨Z951,Z3979,Z951,Z951⟩,Z1722,(R u57 Z2497 57)⟩,⟨⟨Z433,Z3550,Z433,Z433⟩,⟨(R u70 Z1095 70),Z4084,(R u70 Z1095 70),(R u70 Z1095 70)⟩,Z1860,Z2643⟩,⟨⟨Z590,Z3749,Z590,Z590⟩,Z1309,(R u120 (R u112 Z2054 112) 120),Z2760⟩,⟨⟨(R u112 Z778 112),Z3895,(R u112 Z778 112),(R u112 Z778 112)⟩,Z1513,(R u46 Z2280 46),(R u120 Z2909 120)⟩⟩,⟨⟨⟨(R u70 Z274 70),Z3352,(R u70 Z274 70),(R u70 Z274 70)⟩,⟨Z982,Z4001,Z982,Z982⟩,Z1751,Z2541⟩,⟨⟨Z468,Z3596,Z468,Z468⟩,⟨(R u7 Z1129 7),Z4118,(R u7 Z1129 7),(R u7 Z1129 7)⟩,(R Z1900 u69 69),(R u120 Z2674 120)⟩,⟨⟨(R Z628 u69 69),Z3787,(R Z628 u69 69),(R Z628 u69 69)⟩,Z1415,(R (R Z2141 u44 44) u58 58),Z2818⟩,⟨⟨(R u65 Z830 65),Z3915,(R u65 Z830 65),(R u65 Z830 65)⟩,(R u27 Z1547 27),(R u62 (R u46 Z2339 46) 62),(R u121 Z3039 121)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z3102 u122 122),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z878,Z3941,Z878,Z878⟩,(R (R u32 (R Z1613 u28 28) 32) u64 64),(R u112 Z2415 112)⟩,⟨⟨(R u71 Z312 71),Z3436,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨Z1032,Z4029,Z1032,Z1032⟩,Z1797,(R Z2588 u122 122)⟩,⟨⟨Z527,Z3653,Z527,Z527⟩,⟨(R Z1210 u96 96),Z4157,(R Z1210 u96 96),(R Z1210 u96 96)⟩,(R u7 Z1967 7),Z2697⟩,⟨⟨(R u7 Z691 7),Z3835,(R u7 Z691 7),(R u7 Z691 7)⟩,Z1465,(R Z2218 u105 105),Z2846⟩⟩,⟨⟨⟨Z88,Z3255,Z88,Z88⟩,⟨(R u27 Z907 27),Z3961,(R u27 Z907 27),(R u27 Z907 27)⟩,Z1695,(R u112 Z2478 112)⟩,⟨⟨(R u1 Z382 1),Z3508,(R u1 Z382 1),(R u1 Z382 1)⟩,⟨(R u6 Z1065 6),Z4053,(R u6 Z1065 6),(R u6 Z1065 6)⟩,Z1837,(R Z2620 u59 59)⟩,⟨⟨Z566,Z3713,Z566,Z566⟩,(R Z1263 u91 91),(R u71 Z2003 71),Z2738⟩,⟨⟨(R u71 Z727 71),Z3874,(R u71 Z727 71),(R u71 Z727 71)⟩,Z1487,(R u112 Z2262 112),(R u120 Z2897 120)⟩⟩,⟨⟨⟨Z189,Z3321,Z189,Z189⟩,⟨Z957,Z3983,Z957,Z957⟩,Z1730,(R u57 Z2505 57)⟩,⟨⟨Z442,Z3568,Z442,Z442⟩,⟨(R u70 Z1102 70),Z4102,(R u70 Z1102 70),(R u70 Z1102 70)⟩,(R Z1874 u5 5),Z2647⟩,⟨⟨(R Z602 u5 5),Z3754,(R Z602 u5 5),(R Z602 u5 5)⟩,(R Z1319 u122 122),(R u57 Z2074 57),(R u62 Z2771 62)⟩,⟨⟨(R u1 Z798 1),Z3899,(R u1 Z798 1),(R u1 Z798 1)⟩,(R (R Z1533 u96 96) u126 126),Z2287,(R u57 Z2927 57)⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3375,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨Z988,Z4005,Z988,Z988⟩,Z1760,Z2551⟩,⟨⟨Z474,Z3616,Z474,Z474⟩,⟨(R u71 Z1144 71),Z4125,(R u71 Z1144 71),(R u71 Z1144 71)⟩,(R u6 Z1912 6),(R u120 Z2678 120)⟩,⟨⟨(R u46 (R u6 Z642 6) 46),Z3800,(R u46 (R u6 Z642 6) 46),(R u46 (R u6 Z642 6) 46)⟩,(R (R Z1422 u91 91) u96 96),(R (R (R Z2166 u105 105) u110 110) u122 122),Z2823⟩,⟨⟨Z840,Z3919,Z840,Z840⟩,(R u27 Z1553 27),Z2382,(R (R (R (R Z3074 u28 28) u58 58) u59 59) u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R (R u62 (R (R Z3180 u58 58) u61 61) 62) u64 64),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z886,Z3945,Z886,Z886⟩,(R u1 Z1649 1),Z2420⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3443,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨Z1039,Z4036,Z1039,Z1039⟩,(R Z1820 u44 44),(R Z2593 u122 122)⟩,⟨⟨(R Z548 u28 28),Z3661,(R Z548 u28 28),(R Z548 u28 28)⟩,(R u57 Z1225 57),(R u7 Z1974 7),Z2707⟩,⟨⟨(R u7 Z700 7),Z3841,(R u7 Z700 7),(R u7 Z700 7)⟩,Z1475,(R u112 Z2250 112),Z2858⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z3259 u125 125),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z925,Z3967,Z925,Z925⟩,Z1705,(R u112 (R Z2484 u110 110) 112)⟩,⟨⟨(R u65 Z402 65),Z3515,(R u65 Z402 65),(R u65 Z402 65)⟩,⟨(R u6 Z1073 6),Z4058,(R u6 Z1073 6),(R u6 Z1073 6)⟩,Z1842,Z2629⟩,⟨⟨Z574,Z3719,Z574,Z574⟩,(R (R Z1291 u28 28) u58 58),(R (R Z2035 u48 48) u56 56),(R Z2747 u125 125)⟩,⟨⟨Z739,Z3879,Z739,Z739⟩,(R u32 Z1492 32),(R u112 Z2266 112),(R u120 Z2901 120)⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3328,(R u6 Z257 6),(R u6 Z257 6)⟩,⟨(R Z972 u28 28),Z3991,(R Z972 u28 28),(R Z972 u28 28)⟩,Z1741,(R u121 Z2522 121)⟩,⟨⟨Z451,Z3574,Z451,Z451⟩,⟨(R u7 Z1113 7),Z4107,(R u7 Z1113 7),(R u7 Z1113 7)⟩,Z1881,Z2655⟩,⟨⟨Z612,Z3775,Z612,Z612⟩,(R u27 Z1334 27),(R u57 Z2081 57),(R u120 Z2783 120)⟩,⟨⟨(R u1 Z806 1),Z3903,(R u1 Z806 1),(R u1 Z806 1)⟩,(R u32 Z1538 32),(R (R (R Z2323 u105 105) u110 110) u125 125),(R u121 Z2938 121)⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3382,(R u7 Z286 7),(R u7 Z286 7)⟩,⟨Z998,Z4013,Z998,Z998⟩,Z1773,(R Z2562 u58 58)⟩,⟨⟨Z481,Z3621,Z481,Z481⟩,⟨(R u71 Z1152 71),Z4131,(R u71 Z1152 71),(R u71 Z1152 71)⟩,(R u46 (R u6 Z1920 6) 46),Z2682⟩,⟨⟨(R u6 Z650 6),Z3806,(R u6 Z650 6),(R u6 Z650 6)⟩,Z1428,Z2170,(R u120 Z2833 120)⟩,⟨⟨Z850,Z3925,Z850,Z850⟩,(R (R Z1582 u91 91) u96 96),Z2396,Z3083⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3095,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z863,Z3930,Z863,Z863⟩,(R u32 Z1595 32),(R Z2406 u48 48)⟩,⟨⟨(R u71 Z301 71),Z3390,(R u71 Z301 71),(R u71 Z301 71)⟩,⟨Z1003,Z4020,Z1003,Z1003⟩,Z1780,Z2570⟩,⟨⟨Z501,Z3633,Z501,Z501⟩,⟨Z1163,Z4139,Z1163,Z1163⟩,(R u70 Z1941 70),Z2687⟩,⟨⟨(R u70 Z667 70),Z3820,(R u70 Z667 70),(R u70 Z667 70)⟩,(R Z1453 u61 61),(R (R Z2193 u44 44) u59 59),(R u120 Z2838 120)⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),(R (R (R Z3234 u59 59) u61 61) u64 64),(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z896,Z3952,Z896,Z896⟩,(R u65 Z1673 65),Z2427⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3471,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨(R Z1051 u69 69),Z4042,(R Z1051 u69 69),(R Z1051 u69 69)⟩,(R Z1825 u44 44),Z2610⟩,⟨⟨(R (R Z553 u28 28) u44 44),Z3690,(R (R Z553 u28 28) u44 44),(R (R Z553 u28 28) u44 44)⟩,(R u57 Z1234 57),(R u71 Z1991 71),(R Z2725 u61 61)⟩,⟨⟨Z709,Z3861,Z709,Z709⟩,(R Z1480 u125 125),(R u112 Z2255 112),(R u120 Z2890 120)⟩⟩,⟨⟨⟨Z141,(R u112 Z3296 112),Z141,Z141⟩,⟨(R Z948 u91 91),Z3974,(R Z948 u91 91),(R Z948 u91 91)⟩,Z1718,(R u57 Z2490 57)⟩,⟨⟨Z424,Z3545,Z424,Z424⟩,⟨(R u70 Z1089 70),Z4080,(R u70 Z1089 70),(R u70 Z1089 70)⟩,Z1850,Z2639⟩,⟨⟨Z579,Z3735,Z579,Z579⟩,Z1297,(R u112 Z2048 112),Z2753⟩,⟨⟨Z766,Z3884,Z766,Z766⟩,(R u62 Z1499 62),Z2276,(R u120 Z2906 120)⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3339,(R u70 Z271 70),(R u70 Z271 70)⟩,⟨Z978,Z3996,Z978,Z978⟩,Z1746,(R u121 Z2531 121)⟩,⟨⟨Z460,Z3589,Z460,Z460⟩,⟨(R u7 Z1124 7),Z4114,(R u7 Z1124 7),(R u7 Z1124 7)⟩,Z1890,Z2663⟩,⟨⟨Z622,Z3783,Z622,Z622⟩,(R (R (R u27 Z1346 27) u28 28) u59 59),(R u46 Z2124 46),(R Z2804 u126 126)⟩,⟨⟨(R u65 Z824 65),Z3908,(R u65 Z824 65),(R u65 Z824 65)⟩,(R u32 Z1544 32),(R u46 Z2334 46),(R u121 Z3028 121)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z3099 u122 122),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z873,Z3938,Z873,Z873⟩,(R (R u32 (R Z1610 u28 28) 32) u64 64),(R u112 Z2412 112)⟩,⟨⟨(R u71 Z309 71),Z3425,(R u71 Z309 71),(R u71 Z309 71)⟩,⟨Z1022,Z4025,Z1022,Z1022⟩,Z1794,Z2580⟩,⟨⟨(R Z521 u91 91),Z3644,(R Z521 u91 91),(R Z521 u91 91)⟩,⟨(R u120 Z1193 120),Z4152,(R u120 Z1193 120),(R u120 Z1193 120)⟩,(R Z1952 u110 110),(R u120 Z2691 120)⟩,⟨⟨(R Z682 u110 110),Z3825,(R Z682 u110 110),(R Z682 u110 110)⟩,Z1459,Z2201,Z2843⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3244,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z902,Z3958,Z902,Z902⟩,(R u65 Z1685 65),(R u112 Z2468 112)⟩,⟨⟨(R u1 Z370 1),Z3495,(R u1 Z370 1),(R u1 Z370 1)⟩,⟨Z1057,Z4049,Z1057,Z1057⟩,Z1829,Z2617⟩,⟨⟨Z560,Z3708,Z560,Z560⟩,(R u121 Z1252 121),(R u71 Z1999 71),Z2730⟩,⟨⟨(R u71 Z721 71),Z3866,(R u71 Z721 71),(R u71 Z721 71)⟩,(R u32 Z1484 32),Z2259,(R u120 Z2894 120)⟩⟩,⟨⟨⟨Z164,Z3318,Z164,Z164⟩,⟨Z952,Z3980,Z952,Z952⟩,Z1724,(R u57 Z2499 57)⟩,⟨⟨Z434,Z3563,Z434,Z434⟩,⟨(R u70 Z1097 70),Z4085,(R u70 Z1097 70),(R u70 Z1097 70)⟩,Z1863,Z2644⟩,⟨⟨Z596,Z3750,Z596,Z596⟩,Z1312,(R u57 Z2067 57),(R u62 Z2761 62)⟩,⟨⟨(R Z786 u96 96),Z3896,(R Z786 u96 96),(R Z786 u96 96)⟩,(R (R Z1529 u96 96) u126 126),(R u46 Z2281 46),(R u120 Z2910 120)⟩⟩,⟨⟨⟨(R u70 Z275 70),Z3353,(R u70 Z275 70),(R u70 Z275 70)⟩,⟨Z983,Z4002,Z983,Z983⟩,Z1752,Z2542⟩,⟨⟨Z469,Z3613,Z469,Z469⟩,⟨(R u7 Z1130 7),Z4120,(R u7 Z1130 7),(R u7 Z1130 7)⟩,(R Z1901 u69 69),Z2675⟩,⟨⟨Z633,Z3789,Z633,Z633⟩,Z1416,Z2158,Z2819⟩,⟨⟨(R u65 Z832 65),Z3916,(R u65 Z832 65),(R u65 Z832 65)⟩,Z1549,(R u62 (R u46 Z2346 46) 62),(R Z3050 u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3103,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z880,Z3942,Z880,Z880⟩,Z1640,(R u112 Z2416 112)⟩,⟨⟨(R u71 Z313 71),Z3437,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨Z1034,Z4031,Z1034,Z1034⟩,Z1798,(R Z2589 u122 122)⟩,⟨⟨Z528,Z3656,Z528,Z528⟩,⟨Z1216,Z4159,Z1216,Z1216⟩,(R u7 Z1968 7),Z2700⟩,⟨⟨(R u7 Z694 7),Z3837,(R u7 Z694 7),(R u7 Z694 7)⟩,Z1466,(R Z2219 u105 105),Z2847⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3256,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u27 Z913 27),Z3962,(R u27 Z913 27),(R u27 Z913 27)⟩,Z1696,(R u112 Z2480 112)⟩,⟨⟨(R u1 Z383 1),Z3509,(R u1 Z383 1),(R u1 Z383 1)⟩,⟨(R u6 Z1067 6),Z4054,(R u6 Z1067 6),(R u6 Z1067 6)⟩,Z1839,Z2623⟩,⟨⟨Z567,Z3715,Z567,Z567⟩,Z1269,(R u71 Z2004 71),Z2739⟩,⟨⟨(R u71 Z729 71),Z3875,(R u71 Z729 71),(R u71 Z729 71)⟩,(R u62 Z1488 62),Z2263,(R u120 Z2898 120)⟩⟩,⟨⟨⟨Z190,Z3324,Z190,Z190⟩,⟨Z958,Z3984,Z958,Z958⟩,Z1731,(R u57 Z2506 57)⟩,⟨⟨Z443,Z3569,Z443,Z443⟩,⟨(R u70 Z1103 70),Z4103,(R u70 Z1103 70),(R u70 Z1103 70)⟩,(R Z1875 u5 5),Z2649⟩,⟨⟨Z607,Z3756,Z607,Z607⟩,(R Z1320 u122 122),(R u57 Z2076 57),(R Z2776 u56 56)⟩,⟨⟨(R u1 Z800 1),Z3900,(R u1 Z800 1),(R u1 Z800 1)⟩,Z1534,Z2289,(R u57 Z2928 57)⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3376,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨Z990,Z4006,Z990,Z990⟩,Z1763,Z2554⟩,⟨⟨(R u27 Z477 27),Z3617,(R u27 Z477 27),(R u27 Z477 27)⟩,⟨(R u71 Z1146 71),Z4126,(R u71 Z1146 71),(R u71 Z1146 71)⟩,(R u46 (R u6 Z1914 6) 46),(R u120 Z2679 120)⟩,⟨⟨(R u6 Z644 6),Z3801,(R u6 Z644 6),(R u6 Z644 6)⟩,(R (R Z1423 u91 91) u96 96),(R (R Z2167 u105 105) u122 122),Z2824⟩,⟨⟨Z845,Z3920,Z845,Z845⟩,Z1575,Z2393,(R (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3211,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z889,Z3946,Z889,Z889⟩,(R u1 Z1653 1),Z2421⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3446,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨Z1041,Z4037,Z1041,Z1041⟩,(R Z1821 u44 44),Z2594⟩,⟨⟨(R Z549 u44 44),Z3663,(R Z549 u44 44),(R Z549 u44 44)⟩,(R u57 Z1226 57),(R u7 Z1976 7),Z2713⟩,⟨⟨(R u7 Z701 7),Z3854,(R u7 Z701 7),(R u7 Z701 7)⟩,(R Z1476 u125 125),Z2251,(R u120 Z2886 120)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z3260 u125 125),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z928,Z3968,Z928,Z928⟩,Z1707,(R u112 (R Z2485 u110 110) 112)⟩,⟨⟨(R u65 Z405 65),Z3517,(R u65 Z405 65),(R u65 Z405 65)⟩,⟨(R u6 Z1074 6),Z4060,(R u6 Z1074 6),(R u6 Z1074 6)⟩,Z1846,Z2630⟩,⟨⟨Z575,Z3721,Z575,Z575⟩,(R (R Z1292 u28 28) u58 58),(R u120 Z2040 120),(R Z2748 u125 125)⟩,⟨⟨(R u32 Z742 32),Z3880,(R u32 Z742 32),(R u32 Z742 32)⟩,(R u32 Z1493 32),(R u112 Z2267 112),(R u120 Z2902 120)⟩⟩,⟨⟨⟨(R u6 Z260 6),Z3331,(R u6 Z260 6),(R u6 Z260 6)⟩,⟨(R Z973 u28 28),Z3992,(R Z973 u28 28),(R Z973 u28 28)⟩,Z1742,(R u121 Z2523 121)⟩,⟨⟨Z453,Z3575,Z453,Z453⟩,⟨(R u7 Z1116 7),Z4108,(R u7 Z1116 7),(R u7 Z1116 7)⟩,Z1883,Z2656⟩,⟨⟨Z613,Z3776,Z613,Z613⟩,(R u27 Z1336 27),(R u57 Z2083 57),Z2785⟩,⟨⟨(R u1 Z808 1),Z3904,(R u1 Z808 1),(R u1 Z808 1)⟩,(R u32 (R u27 Z1539 27) 32),(R (R (R Z2325 u105 105) u110 110) u125 125),(R u121 Z2943 121)⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3384,(R u7 Z287 7),(R u7 Z287 7)⟩,⟨Z999,Z4014,Z999,Z999⟩,Z1774,(R Z2563 u58 58)⟩,⟨⟨(R u27 Z484 27),Z3623,(R u27 Z484 27),(R u27 Z484 27)⟩,⟨(R u71 Z1153 71),Z4133,(R u71 Z1153 71),(R u71 Z1153 71)⟩,(R u46 (R u6 Z1923 6) 46),Z2683⟩,⟨⟨(R u46 (R u6 Z651 6) 46),Z3811,(R u46 (R u6 Z651 6) 46),(R u46 (R u6 Z651 6) 46)⟩,Z1430,Z2183,(R u120 Z2834 120)⟩,⟨⟨Z854,Z3926,Z854,Z854⟩,(R (R Z1583 u91 91) u96 96),Z2398,Z3085⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2458782 ok2458782)
