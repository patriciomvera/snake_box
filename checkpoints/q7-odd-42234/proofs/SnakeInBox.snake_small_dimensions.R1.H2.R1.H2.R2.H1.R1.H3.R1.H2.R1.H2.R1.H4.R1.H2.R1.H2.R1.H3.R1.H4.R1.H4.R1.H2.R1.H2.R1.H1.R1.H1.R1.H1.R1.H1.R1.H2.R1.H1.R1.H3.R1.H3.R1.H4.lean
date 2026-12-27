import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H3_R1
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
private def s2438883 : Store4 := (node (node (node (node (node (lf 17314627618) (lf 106115557187741) (lf 16175194319) (lf 17314627618)) (node (lf 828750302635262088) (lf 1468216364308684866) (lf 3178761) (lf 828750302635262088)) (node (lf 2751782947) (lf 5839167571) (lf 3490135) (lf 2751782947)) (node (lf 3557187619) (lf 16980353181) (lf 119858042454056) (lf 3557187619))) (node (node (lf 385055) (lf 1564735) (lf 24830951474) (lf 385055)) (node (lf 4093878293) (lf 1044949476249747592) (lf 3211543) (lf 4093878293)) (node (lf 11678351531) (lf 14295793812) (lf 3375473) (lf 11678351531)) (node (lf 4228276247) (lf 14967038111) (lf 117660227125306) (lf 4228276247))) (node (node (lf 1243022086335823893) (lf 105565935485086) (lf 208915598770236) (lf 1243022086335823893)) (node (lf 6375596055) (lf 14027432139) (lf 3178801) (lf 6375596055)) (node (lf 15906349229) (lf 12765570287955625001034) (lf 3506553) (lf 15906349229)) (node (lf 864792845361676440) (lf 23891640356) (lf 138551887888456) (lf 864792845361676440))) (node (node (lf 14429659287) (lf 5033730115) (lf 17249050817) (lf 14429659287)) (node (lf 12953329817) (lf 7449731143) (lf 3440961) (lf 12953329817)) (node (lf 62126769446959) (lf 68725718556701) (lf 3539327) (lf 62126769446959)) (node (lf 68723839311931) (lf 8389533805) (lf 2031736) (lf 68723839311931)))) (node (node (node (lf 145140366901257) (lf 139100906021045) (lf 1657386792662171728) (lf 145140366901257)) (node (lf 1270064574955225115) (lf 1646665) (lf 3195149) (lf 1270064574955225115)) (node (lf 1384489) (lf 6107586627) (lf 3342685) (lf 1384489)) (node (lf 1482805) (lf 1826911) (lf 102266661453876) (lf 1482805))) (node (node (lf 1433759) (lf 4362592303) (lf 3080313) (lf 1433759)) (node (lf 12684894365) (lf 120410416455883) (lf 3162395) (lf 12684894365)) (node (lf 4094042157) (lf 52232641372183) (lf 3482023) (lf 4094042157)) (node (lf 170427658059798) (lf 17248805085) (lf 138550948364346) (lf 170427658059798))) (node (node (lf 14295670933) (lf 1441187619047702576) (lf 140754468700348) (lf 14295670933)) (node (lf 12819112095) (lf 14027432133) (lf 3424565) (lf 12819112095)) (node (lf 7449468971) (lf 122060556427466) (lf 3375485) (lf 7449468971)) (node (lf 11584834534455804051482) (lf 130857454583974) (lf 131955623329876) (lf 11584834534455804051482))) (node (node (lf 18143619768341) (lf 4899512387) (lf 3162371) (lf 18143619768341)) (node (lf 1351717) (lf 8781650092566125297862) (lf 3408201) (lf 1351717)) (node (lf 11215908654132681343016) (lf 14832853197) (lf 109961363914776) (lf 11215908654132681343016)) (node (lf 68723570860077) (lf 68727060930605) (lf 138555109113976) (lf 68723570860077)))) (node (node (node (lf 13423149193) (lf 106115557138589) (lf 132507191877809) (lf 13423149193)) (node (lf 1286173) (lf 12101424440460528091144) (lf 3162383) (lf 1286173)) (node (lf 1333091880732508196) (lf 46734814781461) (lf 3514795) (lf 1333091880732508196)) (node (lf 1387141674136125460) (lf 6376087583) (lf 117659824472116) (lf 1387141674136125460))) (node (node (lf 1237141) (lf 4362592287) (lf 140754200363192) (lf 1237141)) (node (lf 1302559) (lf 5167996997) (lf 3211553) (lf 1302559)) (node (lf 7315365933) (lf 14899929286) (lf 3473779) (lf 7315365933)) (node (lf 136902151184565) (lf 140752388325584) (lf 119859653066816) (lf 136902151184565))) (node (node (lf 117110136348821) (lf 106115557171361) (lf 25636487230) (lf 117110136348821)) (node (lf 1318945) (lf 15906611405) (lf 3359035) (lf 1318945)) (node (lf 11879702699) (lf 122060489179290) (lf 3473789) (lf 11879702699)) (node (lf 104466222637210) (lf 16712016073) (lf 1753174) (lf 104466222637210))) (node (node (lf 1261025489527685128) (lf 5704851525) (lf 3227907) (lf 1261025489527685128)) (node (lf 3020234789) (lf 1513271052884099148) (lf 3211601) (lf 3020234789)) (node (lf 132504104607919) (lf 139103053766869) (lf 131951596797976) (lf 132504104607919)) (node (lf 68723839311925) (lf 139104396091597) (lf 68723839311925) (lf 68723839311925)))) (node (node (node (lf 1417373) (lf 139100905971885) (lf 9445818464107209818288) (lf 1417373)) (node (lf 6241361947) (lf 128106595147973) (lf 3293455) (lf 6241361947)) (node (lf 8560081976655523119240) (lf 12544200348022960848916) (lf 3342701) (lf 8560081976655523119240)) (node (lf 103366442524820) (lf 14967070935) (lf 136351522422836) (lf 103366442524820))) (node (node (lf 1220629) (lf 516143) (lf 140754200363192) (lf 1220629)) (node (lf 6375612447) (lf 7315529805) (lf 3162407) (lf 6375612447)) (node (lf 15906218155) (lf 1794139) (lf 3408249) (lf 15906218155)) (node (lf 106115288604825) (lf 140752388227232) (lf 138551351017536) (lf 106115288604825))) (node (node (lf 5838675991) (lf 9445602264933595480224) (lf 17249050873) (lf 5838675991)) (node (lf 10805829785) (lf 6376005711) (lf 3277117) (lf 10805829785)) (node (lf 16040583343) (lf 51133398294557) (lf 3408255) (lf 16040583343)) (node (lf 1548349) (lf 136905372803241) (lf 1785946) (lf 1548349))) (node (node (lf 6789122479188201341064) (lf 14228717765) (lf 3482023) (lf 6789122479188201341064)) (node (lf 99517413531813) (lf 14027432137) (lf 3473749) (lf 99517413531813)) (node (lf 1080961229026328744) (lf 14832804045) (lf 105564391079976) (lf 1080961229026328744)) (node (lf 68723570810909) (lf 1957999) (lf 68723570810909) (lf 68723570810909))))) (node (node (node (node (lf 1122313) (lf 139101174472891) (lf 16175194287) (lf 1122313)) (node (lf 1269787) (lf 13893181639) (lf 3211529) (lf 1269787)) (node (lf 3154452519) (lf 6107603027) (lf 3359067) (lf 3154452519)) (node (lf 483379) (lf 139103053717709) (lf 1376296) (lf 483379))) (node (node (lf 647199) (lf 4362592315) (lf 2039929) (lf 647199)) (node (lf 6241361941) (lf 1044949476249731208) (lf 3227927) (lf 6241361941)) (node (lf 1417261) (lf 120960574849172) (lf 3408241) (lf 1417261)) (node (lf 4228177943) (lf 122610245099727) (lf 119859250413626) (lf 4228177943))) (node (node (lf 1243039678521868309) (lf 105015844126878) (lf 208915598639164) (lf 1243039678521868309)) (node (lf 6375858207) (lf 13758980293) (lf 3211569) (lf 6375858207)) (node (lf 1433647) (lf 12765570287955625000986) (lf 3539321) (lf 1433647)) (node (lf 1116998273120665752) (lf 23891312676) (lf 117661971955796) (lf 1116998273120665752))) (node (node (lf 14429708439) (lf 5570650179) (lf 17249018097) (lf 14429708439)) (node (lf 864779649745649816) (lf 7449862223) (lf 3522881) (lf 864779649745649816)) (node (lf 62125695672361) (lf 12839352759550854397980) (lf 92369177608216) (lf 62125695672361)) (node (lf 33539064504365) (lf 7584194637) (lf 2064508) (lf 33539064504365)))) (node (node (node (lf 110512261243017) (lf 139100906021037) (lf 1657386792662171696) (lf 110512261243017)) (node (lf 102815008792731) (lf 44535120453701) (lf 3244301) (lf 102815008792731)) (node (lf 26940786663461) (lf 1744981) (lf 3162463) (lf 26940786663461)) (node (lf 33538661834773) (lf 6376087639) (lf 105565196386356) (lf 33538661834773))) (node (node (lf 1695903) (lf 4362592287) (lf 3080313) (lf 1695903)) (node (lf 12684861589) (lf 13826097355) (lf 3195163) (lf 12684861589)) (node (lf 7315267629) (lf 1540282755446358086) (lf 3359091) (lf 7315267629)) (node (lf 170428463366166) (lf 17248805073) (lf 109964048269376) (lf 170428463366166))) (node (node (lf 99516339658901) (lf 1441187619047702560) (lf 139104060407996) (lf 99516339658901)) (node (lf 14966595743) (lf 15906513101) (lf 3359031) (lf 14966595743)) (node (lf 4228243495) (lf 122060556427418) (lf 3391869) (lf 4228243495)) (node (lf 11584834534455803985946) (lf 16712081641) (lf 136353669906516) (lf 11584834534455803985946))) (node (node (lf 18143619768329) (lf 5167947843) (lf 3187075) (lf 18143619768329)) (node (lf 29139809902627) (lf 1712209) (lf 3457353) (lf 29139809902627)) (node (lf 11216124835161333661736) (lf 16980353243) (lf 116558433779736) (lf 11216124835161333661736)) (node (lf 68723570860061) (lf 8389501005) (lf 68723570860061) (lf 68723570860061)))) (node (node (node (lf 630813) (lf 139101174472885) (lf 9445818464107210014928) (lf 630813)) (node (lf 2214830107) (lf 1477220814650114056) (lf 3211535) (lf 2214830107)) (node (lf 1333091880732508168) (lf 1531274456545771588) (lf 3391845) (lf 1333091880732508168)) (node (lf 1387137825643986964) (lf 6376054863) (lf 119858847760436) (lf 1387137825643986964))) (node (node (lf 1269909) (lf 516155) (lf 17181909176) (lf 1269909)) (node (lf 2214846491) (lf 7315497035) (lf 3277089) (lf 2214846491)) (node (lf 11879686315) (lf 14899929238) (lf 3539315) (lf 11879686315)) (node (lf 101716973658265) (lf 122060556337312) (lf 1572928) (lf 101716973658265))) (node (node (lf 954862087519273109) (lf 7121298999747529801888) (lf 25636356158) (lf 954862087519273109)) (node (lf 35736342749209) (lf 8707854109071898132676) (lf 3391803) (lf 35736342749209)) (node (lf 12819243183) (lf 1810525) (lf 3539325) (lf 12819243183)) (node (lf 855787295844155546) (lf 16712016041) (lf 131955757547606) (lf 855787295844155546))) (node (node (lf 1261025489527668744) (lf 5704884293) (lf 3350935) (lf 1261025489527668744)) (node (lf 3557105701) (lf 14027448521) (lf 3342673) (lf 3557105701)) (node (lf 132503030833321) (lf 121510733455517) (lf 138548666662936) (lf 132503030833321)) (node (lf 68723839311917) (lf 139104396091565) (lf 68723839311917) (lf 68723839311917)))) (node (node (node (lf 1679517) (lf 139100905971869) (lf 9445818464106941382832) (lf 1679517)) (node (lf 2214830101) (lf 1044949476249747652) (lf 3326223) (lf 2214830101)) (node (lf 8560118009301034123400) (lf 1531274456545656852) (lf 3285391) (lf 8560118009301034123400)) (node (lf 101167217803412) (lf 14967070927) (lf 138550545711156) (lf 101167217803412))) (node (node (lf 46731190542357) (lf 516127) (lf 2072701) (lf 46731190542357)) (node (lf 4228112411) (lf 6241755205) (lf 3211559) (lf 4228112411)) (node (lf 15906250925) (lf 52233044189211) (lf 3424633) (lf 15906250925)) (node (lf 136902151184553) (lf 140752254009504) (lf 117661166649416) (lf 136902151184553))) (node (node (lf 5838725143) (lf 9445602264933327044768) (lf 141304224751809) (lf 5838725143)) (node (lf 12953329823) (lf 7449747535) (lf 3350935) (lf 12953329823)) (node (lf 1450033) (lf 68725718605901) (lf 3441023) (lf 1450033)) (node (lf 35738222026805) (lf 132506789159081) (lf 131956025983066) (lf 35738222026805))) (node (node (lf 720660063086346376) (lf 14228750533) (lf 3514795) (lf 720660063086346376)) (node (lf 11544101029) (lf 16174948557) (lf 3490133) (lf 11544101029)) (node (lf 1080969475564880044) (lf 16980353237) (lf 109962437656616) (lf 1080969475564880044)) (node (lf 95507501207548606221221916) (lf 7584211023) (lf 95507501207548606221221916) (lf 95507501207548606221221916))))) (node (node (node (node (lf 40134926082057) (lf 103916399665325) (lf 1974385) (lf 40134926082057)) (node (lf 50031738740763) (lf 14430052551) (lf 3227913) (lf 50031738740763)) (node (lf 1324083581899038754) (lf 5704933443) (lf 3391835) (lf 1324083581899038754)) (node (lf 417827) (lf 139103053717661) (lf 136350717116456) (lf 417827))) (node (node (lf 647215) (lf 35738356244511) (lf 3080313) (lf 647215)) (node (lf 6241624093) (lf 1663051) (lf 3408153) (lf 6241624093)) (node (lf 3288703019) (lf 120960574849172) (lf 3441009) (lf 3288703019)) (node (lf 170428463464486) (lf 122610245099679) (lf 1523770) (lf 170428463464486))) (node (node (lf 12147957909) (lf 1581121) (lf 140754468831452) (lf 12147957909)) (node (lf 86441664369572614550798358) (lf 14832738507) (lf 3375413) (lf 86441664369572614550798358)) (node (lf 4228259887) (lf 12765570287955624935450) (lf 3187075) (lf 4228259887)) (node (lf 1531963) (lf 195720318058532) (lf 119860995244116) (lf 1531963))) (node (node (lf 117658348617879) (lf 1613893) (lf 17249018049) (lf 117658348617879)) (node (lf 2617548835) (lf 13893198023) (lf 3547567) (lf 2617548835)) (node (lf 62126769446957) (lf 12839492372788972978204) (lf 98966247473176) (lf 62126769446957)) (node (lf 33539064504349) (lf 7584194605) (lf 136355548954736) (lf 33539064504349)))) (node (node (node (lf 11275534473) (lf 139100906021021) (lf 1657386792661942320) (lf 11275534473)) (node (lf 120409073901723) (lf 44535120437257) (lf 3260685) (lf 120409073901723)) (node (lf 26940786663433) (lf 51132995625029) (lf 3318163) (lf 26940786663433)) (node (lf 29140480991253) (lf 52232909938719) (lf 109963242962996) (lf 29140480991253))) (node (node (lf 1695919) (lf 532543) (lf 3080313) (lf 1695919)) (node (lf 14832345237) (lf 14631403723) (lf 3277083) (lf 14832345237)) (node (lf 4094009381) (lf 1540282755446358038) (lf 3391859) (lf 4094009381)) (node (lf 106115288703145) (lf 14966988961) (lf 116561118134336) (lf 106115288703145))) (node (node (lf 117108525703317) (lf 1441187619047604256) (lf 1153060608667254972) (lf 117108525703317)) (node (lf 12819095703) (lf 14832738501) (lf 3408183) (lf 12819095703)) (node (lf 7449468967) (lf 999920078253801626) (lf 3416479) (lf 7449468967)) (node (lf 11584825526706189451290) (lf 16175145161) (lf 138552693194836) (lf 11584825526706189451290))) (node (node (lf 18143619751945) (lf 5704818755) (lf 3195139) (lf 18143619751945)) (node (lf 3557072931) (lf 62127843418185) (lf 3195211) (lf 3557072931)) (node (lf 106114751783081) (lf 14832853149) (lf 117657945423896) (lf 106114751783081)) (node (lf 35738221977645) (lf 8389500973) (lf 35738221977645) (lf 35738221977645)))) (node (node (node (lf 630829) (lf 139101174472877) (lf 9445818464107210014896) (lf 630829)) (node (lf 1946378261) (lf 1477224663142154248) (lf 3244303) (lf 1946378261)) (node (lf 1333091880732491784) (lf 1531274456545771540) (lf 3424613) (lf 1333091880732491784)) (node (lf 1387141674136010772) (lf 6376054815) (lf 1474612) (lf 1387141674136010772))) (node (node (lf 1269911) (lf 4228341807) (lf 16712007864) (lf 1269911)) (node (lf 2214846487) (lf 5436448837) (lf 3195173) (lf 2214846487)) (node (lf 11611234469) (lf 14430027926) (lf 3252619) (lf 11611234469)) (node (lf 136901614280873) (lf 140752388325536) (lf 131954281152576) (lf 136901614280873))) (node (node (lf 1237015) (lf 9445602264933595545776) (lf 210014103650366) (lf 1237015)) (node (lf 35736342732825) (lf 1695823) (lf 3440955) (lf 35736342732825)) (node (lf 12819226795) (lf 51133398294605) (lf 3359103) (lf 12819226795)) (node (lf 103366643761306) (lf 15638012073) (lf 136353804124246) (lf 103366643761306))) (node (node (lf 101715094462601) (lf 117111747322053) (lf 3416479) (lf 101715094462601)) (node (lf 3557138469) (lf 132505178595529) (lf 3391829) (lf 3557138469)) (node (lf 132504104607917) (lf 139103053766861) (lf 98967321215016) (lf 132504104607917)) (node (lf 68723839311901) (lf 131957301805228) (lf 68723839311901) (lf 68723839311901)))) (node (node (node (lf 1679533) (lf 7084401006900703232156) (lf 9445818463007429755056) (lf 1679533)) (node (lf 4093911069) (lf 936859236700815496) (lf 3227925) (lf 4093911069)) (node (lf 8560118009301034107016) (lf 14765695172) (lf 3309935) (lf 8560118009301034107016)) (node (lf 103366241058964) (lf 14967070879) (lf 105565599039546) (lf 103366241058964))) (node (node (lf 46732801155093) (lf 106115691405487) (lf 68726792364093) (lf 46732801155093)) (node (lf 6375596059) (lf 7315497029) (lf 3457321) (lf 6375596059)) (node (lf 12684992677) (lf 51133398278171) (lf 3449251) (lf 12684992677)) (node (lf 136902151184537) (lf 7315431461) (lf 1638472) (lf 136902151184537))) (node (node (lf 1252047977422454807) (lf 9445602263833815416992) (lf 17249050865) (lf 1252047977422454807)) (node (lf 106113677893785) (lf 7449731147) (lf 3375425) (lf 106113677893785)) (node (lf 35737416622121) (lf 68725718605853) (lf 3473791) (lf 35737416622121)) (node (lf 35738222026797) (lf 136904835670185) (lf 138553095848026) (lf 35738222026797))) (node (node (lf 828750302635278484) (lf 1630279) (lf 3547567) (lf 828750302635278484)) (node (lf 12081004709) (lf 16174948553) (lf 3359063) (lf 12081004709)) (node (lf 434227) (lf 14832803997) (lf 116559507521576) (lf 434227)) (node (lf 106115557187765) (lf 7584210991) (lf 106115557187765) (lf 106115557187765))))) (node (node (node (node (lf 145138219417609) (lf 103916399665309) (lf 62129856946257) (lf 145138219417609)) (node (lf 1270046982769180699) (lf 14430101703) (lf 3178765) (lf 1270046982769180699)) (node (lf 11745435815) (lf 6107619411) (lf 3277149) (lf 11745435815)) (node (lf 3959840803) (lf 9298154428528259072156) (lf 138549740404776) (lf 3959840803))) (node (node (lf 148439304618014) (lf 4362592315) (lf 3080313) (lf 148439304618014)) (node (lf 12684861595) (lf 1486230763086635074) (lf 3490073) (lf 12684861595)) (node (lf 7315234859) (lf 52232641470487) (lf 3457393) (lf 7315234859)) (node (lf 170428463464470) (lf 1004422578034032798) (lf 131953878499386) (lf 170428463464470))) (node (node (lf 14295441557) (lf 35738221944865) (lf 140754468831420) (lf 14295441557)) (node (lf 10805829783) (lf 15906480331) (lf 3391797) (lf 10805829783)) (node (lf 7449485359) (lf 12765561280206010400794) (lf 3219847) (lf 7449485359)) (node (lf 11584834534455804051498) (lf 1908935) (lf 1736788) (lf 11584834534455804051498))) (node (node (lf 1253401) (lf 46734143692867) (lf 17248952513) (lf 1253401)) (node (lf 2885984291) (lf 14966972619) (lf 3211591) (lf 2885984291)) (node (lf 62126769446953) (lf 14832853205) (lf 105563317338136) (lf 62126769446953)) (node (lf 68723570860085) (lf 68727060930637) (lf 138554572243056) (lf 68723570860085)))) (node (node (node (lf 13423018121) (lf 106115557138605) (lf 1657386792527724592) (lf 13423018121)) (node (lf 14698373275) (lf 1477224663142154308) (lf 3326221) (lf 14698373275)) (node (lf 26940786647049) (lf 51132995624981) (lf 3342687) (lf 26940786647049)) (node (lf 1387141674136125476) (lf 6376087631) (lf 116560312827956) (lf 1387141674136125476))) (node (node (lf 13825851550) (lf 4362592303) (lf 17181909224) (lf 13825851550)) (node (lf 14832607389) (lf 1679437) (lf 3522847) (lf 14832607389)) (node (lf 7315234853) (lf 1540278906820018198) (lf 3424627) (lf 7315234853)) (node (lf 106115288703129) (lf 14832771233) (lf 117660629778496) (lf 106115288703129))) (node (node (lf 117110136316053) (lf 1441187618913386528) (lf 25636487262) (lf 117110136316053)) (node (lf 14966841503) (lf 15906480325) (lf 3424567) (lf 14966841503)) (node (lf 7449600047) (lf 120960977551514) (lf 3441021) (lf 7449600047)) (node (lf 104466222637226) (lf 16175145129) (lf 119861129461846) (lf 104466222637226))) (node (node (lf 1261021641035644936) (lf 46734412161093) (lf 3219847) (lf 1261021641035644936)) (node (lf 29140078370853) (lf 1513254010252525640) (lf 3178833) (lf 29140078370853)) (node (lf 132503030849705) (lf 121510733455565) (lf 1245208) (lf 132503030849705)) (node (lf 35738221977629) (lf 13429788193594314162220) (lf 35738221977629) (lf 35738221977629)))) (node (node (node (lf 147339658756124) (lf 139101174472861) (lf 8892402629997261095088) (lf 147339658756124)) (node (lf 4093878299) (lf 1477224663142137864) (lf 3260687) (lf 4093878299)) (node (lf 8560118009301034123428) (lf 1531270608053633044) (lf 3457381) (lf 8560118009301034123428)) (node (lf 103366442524836) (lf 12913148743045081579550) (lf 131953475846196) (lf 103366442524836))) (node (node (lf 10335994004) (lf 4228341791) (lf 140754200363192) (lf 10335994004)) (node (lf 4228128799) (lf 6241787981) (lf 3227941) (lf 4228128799)) (node (lf 12684992683) (lf 122060220711062) (lf 3375481) (lf 12684992683)) (node (lf 136901614280857) (lf 1153043565163184288) (lf 136352327729216) (lf 136901614280857))) (node (node (lf 2080579607) (lf 9445602264933595545760) (lf 141304224751857) (lf 2080579607)) (node (lf 1297054836638056472) (lf 5436465223) (lf 3522875) (lf 1297054836638056472)) (node (lf 16040452267) (lf 68725718605909) (lf 3383707) (lf 16040452267)) (node (lf 104466155389082) (lf 136905372803273) (lf 138552827412566) (lf 104466155389082))) (node (node (lf 101715631349909) (lf 13691846853) (lf 3449251) (lf 101715631349909)) (node (lf 10773132750418941878306) (lf 16174948559) (lf 3424597) (lf 10773132750418941878306)) (node (lf 132504104607913) (lf 139103053766813) (lf 102265856147496) (lf 132504104607913)) (node (lf 68723570810925) (lf 138554371571884) (lf 68723570810925) (lf 68723570810925)))) (node (node (node (lf 13691617436) (lf 9298023808193998979228) (lf 679987) (lf 13691617436)) (node (lf 6241394717) (lf 1044945627757707400) (lf 3277077) (lf 6241394717)) (node (lf 1342097980676988962) (lf 14765695124) (lf 3342703) (lf 1342097980676988962)) (node (lf 846777897163456660) (lf 14967038159) (lf 116560715481146) (lf 846777897163456660))) (node (node (lf 46732801187861) (lf 106115691405471) (lf 208915598770268) (lf 46732801187861)) (node (lf 4228112407) (lf 7315628109) (lf 3195179) (lf 4228112407)) (node (lf 15906218149) (lf 52232909905947) (lf 3473785) (lf 15906218149)) (node (lf 136901614182553) (lf 23891640388) (lf 131954818023496) (lf 136901614182553))) (node (node (lf 10671562903) (lf 4765294659) (lf 141304224686273) (lf 10671562903)) (node (lf 12953329821) (lf 6375989319) (lf 3408193) (lf 12953329821)) (node (lf 62125695688745) (lf 68725718556749) (lf 3506559) (lf 62125695688745)) (node (lf 35738222026781) (lf 1941613) (lf 1966192) (lf 35738222026781))) (node (node (lf 828750302635278472) (lf 47834058006599) (lf 3383707) (lf 828750302635278472)) (node (lf 1368103) (lf 1080978823360118984) (lf 3424599) (lf 1368103)) (node (lf 3959857203) (lf 16980353229) (lf 117659019165736) (lf 3959857203)) (node (lf 106115557187757) (lf 1648379043718479918) (lf 106115557187757) (lf 106115557187757))))))
set_option maxRecDepth 524288 in
private def p2438883 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x1c4601983228927052424940a78892029c222470f8e1e07221b8c371089211140a087110156007c30c871380660d3a388c371063d1c3e257856081df05fc077431186220f0a182c30508d11c361c4805506651466113863487df0fbc00b85188e17076c0c845858a2e15120f1c5850e0a1792077c1e301de063a206c16708191c26313844e8e0f11f42b0470582ce0922381c233034d1c0611b82350c091bfe2ad8183092d127624e848a8dfb05fc28146fb837a10ca251c4a309291be628185588ca7089c329851b83b6146a37bc18303490146028821103311bce00281148aaf15142d2454d8a8a19d42ce454787c2177a2a2c23308a514f61f0843e8a6b079c1f085310a6719a4220453181e6187a297c0490a5b066c0cc813d01f514ae1e884348a3705fc079818e8a0b088c12444db82fa1bca099c1510265005e26d8016804f146c01344718a3611c2000c535000112de29a84b6894714d4251449d8a6a1272242c535090913b62a384ec897f151c25f44b58a8e12d225cc5450971125e29e84968a07153429644e58a9a1412269c54d09a5123e2ab848e89af155c28140c589ca0312257c4e509ad10862998420892f14bc210448f8a561082246c5310841031625780c4804f125c0134017891e005a245c48b002d11c62468016800311c4000450f8362143a37ac2c305551bce0c280f7078104ce099817a8de3007410f46ef84061a3a376c28505351bae11c84508103002c04044c98a7a1322374c38b0b891b9e18385c289231244013413982720482372c1f908851b8e0a7814d03491b8605181908dbf0e2c183832a8cf3155422045258cf2149236ec1bb08ca0f4c21c46db82ee0f6c367446d88da00022ffc2ef07fa17fa36cc5210815140631385008a9715342a584408daf00c404046d5826a073a0d4c17d03511b4e150829f059209ea21bc3dd086d17fe2ff80268da30c1c2e246cf88ce0bf420d46cd8816110432585228d97060c11981c88d93006c00c83f4814f0d2c1a48141014e186400f46c784761b161ca8452870b0e141c1801e86ff0dfc1c0801e8d870b5c19546c18b4a1afe0f085b28a5b14b4210460b8606182a248c54509211af60bf818e8d77059c20745f187c217c227bc53d09ed17c613883130be213da28ac53d0a291ae60be851d0a9e1ade26781a68a53157420685278a52149a35ac459085d1ace11384508d6309c4357c4f5062519ce339844e892b1254013455f8abe069a356c4df0495138e04784e28a770d4c29d46ab83ce110a31ec42707c214ea2aac63d0a9514862aa85570a411aa6263844e8d4f14ec21346a584ca0c82351c28507a20a82350c03d03251a7e0d2855f8ab6133e29e84ce89f7157c27d83128d071a0c215469d8442114a23dc30108f60cb234dc4fd0a6d1a66180850180b20cb223dc47b0a011a5e0b3840a8d2b0c04189469386020c52348c61707811a3e1b5844889c70aac1a8447d88fa138a346c0590306069a2f7c5ef0a291a2e02c86898446069a236c54708d9181630280268d0f05f40d3468582fe076c0c74487890e005a29dc5f10a7511ae13883be88d311ac23446838a8213ec18a451d83e2110a286c03d0321126601383ff0932143428e468181e6064a328c2c304f518ee22f863b042e0fc4328463b8892111c1c2865a88ff11fc2aa85fa842f085c31d467f859a09ea303c217089108562228447042a181a33ec00500e5031e06380cd04b1181e1bb86068cf706e4070807e8c37100c30d467988ee1092275c52909d519de21f84c78c66152223ac475098e187a33ac22d08a519ce313832a89ff14f427f44fd8aae13f2338c1b70865199616c86648c8b06b4322450b8a8a142a287c1fd032d126e2878473804e11cc24d466f87a210ba336c17d0325112e104844a8cd7084c224465b87e2196a334c5ef0991199e1e5842e88f711ec2a084288ccb0b6c2274663836210ca330c54d098d197e28b844e8cbb0e6419945138a9a144a32dc3f3003d14462a084a78a22129a1ebc3d7085d11de23b853a89531514254463787ba18da32cc45305c61142249c0270112124c255c5470955194e32984c48c6b10a431a84528caf0cac170844e8cab0fec227465388fe155422944bd82ee096a23cc479097910c61e981bb086119461c184448c9f10ac221864d8a72192e2a6854a8c931194217464787a618da322c17704b9190e30a818e8c830d9c1a5463f862e13d627a863d88ea14e4214463b842a007a28bc635085113ee23d84fa89f30c5c28b852909f118e62a684f48c6f06d421a46358a6e18ce2ab85548c630f0c30bc617085518be29d853d0a4918b627585290a7d18ae0e384d188fe1342314c2850669189e27f853d0ab511be013849308de12fc08f462586060c5a30ac42b0c2a131a311c3cb0c43118c217461f82fe079c0c7461d84e20f0a30cc2c50c31186e200802e8c330b1c22246178a2618562a685388c27023c1a54611847e0742307c4790a2d183602c81a68c1709c4189460988ea13d418a460786ea007a302c4930913005c237848888d311a400046038002005c2348545090d180629b84cb8aae132a2ffc4910a8a13ba2fec1fd03a117ee11984508bf30f842fbc1f1088117d614283308be7124c01345f1887e17be23b854e8bdb1084213852b0aae14da2f5c04f0641) (q (ReplayFast.packedGroup 6 0x10d234dc4530cb2126a1ecc3d903811a460f8817d007a0644264854f0a3910e623284388d1f08ec0d380c108a51a161f58715057610fa26cc1f70e890cbe214869b065d13461af843e87970f2c0c484d083f711c426c81fa8ce707f40e7466386060c52315c4610d1d0ad615a82b70d29026e30f824b013e026c349461f814a02843494025872600922dbc2390dc611422afc22d034914ce07986908a6311943314529837e10ca292c1670221146e29981908a33153c22044d187a6008a262c1670a0912b61c58674894309cc1368602893b123c2a442e785ce0d3a246c1b708df013c0cc421b8432086c00f4385841608341c2801f059e111209bc1d1026e075a19dc525081104e60e881d502aa04e2128c2ef0e7e13c2127c1f501aa093a071c5150781032e1bd84450892050419d801f05960ec41dd82510196038a19dc0ab0c290b7e1388303091a0efa13fc1f707da11020e3c1810a0503be24480ee824f0d4c18e40ef85be030c2f940eb85f60eea04cc303068501760ba84188047008c2c1402587f609fc339402380ba146409382330132079c0bf802301d6026407784c5004903be35583570941009604c86ab06c20d7c0f3835702fe12b2011c023004a0e3c394409983ce05fc24e809901d7153c2a484c909a218cc30f80ef038e072411a80eb017a11ba04cc33b013112761c78659098e02620a4c4650df5049e28c8233093a079c0bf851b03ce05fc355844106be0d8409384890a6213142688633038e07242288659017a05242f9449d83ce05fc24e851b8a9e152426484d10c66187c0778738893b17240f386ab093a026228cc23308a6156c264853086770e441c781e702fe1aac0f4833b06b60d740e48489095e17cc2b08234895b12b405e80c103921adc26a44ad83ce05fc39484ad0e1e08d2250c1e702fe134431981c9046a196405e862a867f0f84204429986b60d74380421d8a92135c1a041e3895e154a02ec05d0b05047e07083b481530c042be405d83c605fc2db829900ba179c2dc822703b61d3a02ec21d08b20e240e280a900ba198426f8684812b00c4199405d812a1d2c1c78391023e1d34181817f01e614640c984a10be61c0c01e805d0abe08d208fc17f0d02185204ac17f072a0e4c1c585b1044e076c38284e109be137426484d30c661af40c880ef039208d40758095023d08762da81db044e11641c4817f038a02a42ed851b098a13440e4833f091d02a61b583b5088a1124054814104390a6639085e701e614a42eb8465071205fc32486fb0ae608cc14c81930cc21c3214cc039007a1734198831f06420de414c82768a530e2c2ee8393072a11941c4817f04661d5c079817f032600e43aa85cd060200f428c85730a5217ca3aac367063d1c860bf846504661d541c48721098a132c0d380550666174224dc49b072d1d56119838b02fe03cc3aa81d90d7a1d5e26284cb034e0c9c24747558d1e17622dbc7550b6e194c2da475583c61d54079846502fe15142ad84c90cde064c2198039037a15cc01e85cd063e0c841bc82768eab15142ad84c902fe1c86232872101e6064c01c803d0c2a171a3a9c4650cdd078e0f185828ea313bc177474f8e9e1c12294c52901c20bac1dc451982fe03bc38d84890a321236307848c846b08d43a4c3fd08a11876079861c8e0f09bc147461586f60c7a2dbc7070b65078e0f185e10bc6109c29c866102fe144c2db80f30623064c18885028b6f18540ec85c70a9b0dec224451984e60f8c38a41e382fe1d2428c854d0ea216dc11381e28ea3109c2a1847d0d0b08cc3a8454d82fe17942da822703b6109c29c85370cc2134c31980ef0e721a1228cc1c50a321c1c2db84270a9a14da383c2270e0a1c1c22945198bca14642da47518e0a16ca0f1c1e303b61d3e27084df09ba1324269863301de1af439cc1c90e72071a3a6c51b0b591d2e28d85b08e9311842f141e38b6e076c0f1452987fa057c29443e987d21d1e0b1840e83d307a43a2c3e908811d0e0a3814d02251d060f484408a5314a422842c3858609da39fc48901e20f0239ec3030625009e01380d6893b05fc1a9833b063e072401c849c8e7713240c847398cb2114407580bd029211ba334c66903211cde325870c8e6b058c1f4840a8e0b076c3824733844e114a340c0390d01009e01384b28a0f00142834731863e00cc1a541e582fe0792249c17f0392071c05e849283cb0794370472f857e1222381c237046a17ca346c2330d19141e33282e10529072e0c18702811302240e54071800a01c204cc17f03ce1aac22082bf024e0d8c04c80a3039212760c884c909a90d8e1b184710a0d049e0bf812680871274021472d8bde1102395c1750839047e08f85f2895b03bc23884ad01111ca60bf81e70c5619642ad85590992192c269871b01de1aac0e4835f0e5212a4243462b82fe079c0138491095a1cac355844106be0d84243812781de049c31584c48e5705fc2a78549099213440e487298e36022232bc3930cad0cae170832a8e4f00ec039472589da17ca386c4cd0ab2069c38684528e47051c0a681108947069c37184a300b91c8637d856e8e3f09c41e2454d8c66153238ec30106591c6e0bf81e50e3300fc0c844bf8196096223fc47f0a6d047e25584bf023e02240e64717800a0a5a30ac0f30c2a1af238ac0f30789) (ReplayFast.packedGroup 6 0xb0616082fe902b019401b4813806214b2297c1b70a5d02a6054857e902308cc2cf422385f608420e4c18303c21d9c11181c8901f1744306856e900f0aec403480d887e110c3c383e103c216d2405c2c506a11eae06f83b68f4b1e9422045eb831a0f0a284c5eb0eb21eac2374365802e14241b244bf819e12fa0aac15503a1125e0ff823d04b10c4628986610621120e24184969013063431f474187da1d02391c7670b651c3e2338644892f001c14b414b82fa125a0a2c22f0e1d04463918451028a052c088477b87da1dea403c2bf077d0b4e1b482d28eeb150c23e85390c9607d43ba8442900b0af421f476f83f21dba401c13501f51c3e3b8870e90030d8430f84428fff09cc1f583be8f53119c07087a88ffb0bec00f47fb86c20d7c24346cd83c21b323fcc3670eb11fde11685b88feb17dc2d946778cee11423f9c08f0c2604dc3e246bd835e1af23e2c3690f891f9e11e87e68fe309e43f7c36706391fb60e881d502aa0482328c4270a7218e42e386930ba109e613c86508fd707c42d9421588b6085213cc36704f11fa62ca87150b051f9e0b882588fcb109429c864b0d8211020d4c05903511f6e22087db0a911a662d785ad0d32159a3efc3890fbd09e617382788f5b17842ca87ad0c391f2e3e585868dab119c1d84207840e1b543e147e380921d523f0c1fd08dd1f7e2f087dd0c6901be2de85d10ade01bc2c147dd845a16ca3edc6330f7319d42d9471780920c7a037c05900dd194633f87b904f10b3601c863e84f3194413c82cd0eaa0f44389c2c30e2509e613c8650869b0d3419945898f4a16742c4462d884a18b438b47d987320d22398c3890e611f5e2d380230b2d013600f804d0e5d16760f8859c8fab00f431f40a38c7e028c35747d381f2065a3e8c39906611f3e116859c8f17036c39f41cd83ce073220cc17d0f15100e20181710831194632883890bc21cc621285370c66155a328c2cd06921cc432847cd8b4a089c2d947cb81e6166a174c39b05d10b36166836704f51f262e385d109ea17823bcc5d70b361de42b947c78b2a14742d947c586da007a3d2c1e703c2162a0acc1590f491f0e103819c869b00d41a647c18b2a1efe01185a485cf023c17347bd863e1eee01982e68f7319443ad44af8a2a0efa210c4af08411ede2a384408f6b151c2f1441988ce10623d9c5c90602174a3d8c5a10602167a3d7c55b08a51eb6079858288df06bc237427987a209e237ac2b706c50d06233834081d7119c075421984320fcc22342e785ce1bd41a746958d2a0c4c18185ce8d7b007c10886bc8aab15542fc47ab859a08423d4c2fd0771078e07c819e8393078c0e447a783e2092a3d2c15308311c9e06a87268d9b059c3664511850e00ba037c005085a1444037472f86fa0c7a0b7c16f082d1c1e15a8706865f0c0419746bd80960662108c211041e007a1f8c1f109c2153c2ad86bd049617dc28e812b0e96027c397421b889211141f8821a8ee7109c14cc5390a6e192c31982350ee60a641fd838f089d0a6611b81e9053212443a747738a6e18cc11a85390c9607a42298659072212442f987730e9d0806230866a83ff08040ff801e841b0834105801e870311741c0476188a2196424c455f82621d82080c1850202157a3d1c55909a61b2a3d0c13103f51e7e18085ec8f3b086c223879b827e06723ccc22d0b690f5e23183d685370f4414d437d86f20df400f4401850e0bdc200428f84e20a3a3cbc4670ead05960f9816504910d0607083b8817b0d1c1a080bd010d1e561ed841c8f27036c1da44c7887e131c33a47918d66131c3b3478f8ece131c399478d8c66135c229844f0682053c16e84988f17060c2c44789858a0aaa24ec49d087d1e1e1f085a6843f02ac10f40238312008a3c2c20308911e0e0f3851a898b0784262419b809e06cc0cd478183ce11023bfc3010be11df628983c08ef707cc22040e581ca0f023bcc17d0c191dde1f284868eeb027c125477386ba0d6c24440bf88a602fc196477183ea1dbe1b084428edb0d7c13783128e8b07cc3a2473982c21ce227ac4f50d291dae177840e8dd70ff4375432b85c60caa32bc4fd0c66195a39ec3570e791da61ab86a68ecf078422042d985b20b8c2044765845a18323b1c2710c611d8609582488ebf023c0ea460f87c2183a3aec357087d1d6e047834e8c1f0efc3078551087d1be6266860c8daf0c1c37c80b880ff1b5c03f4759809e0c7a3abc1770829081e1028207003d1d260a287488e9f10fc22183e703d6121a3a6c1b5036e0032057c2d1015e007a184c30900011006200839f05d10e063a6838106fe196c10584468e9b1124222820d0cb51d2e2288659016e051c2f9473f85fa119c1dd42e785ce0d2a39cc1650c091ca616782768c870e2c227461d82fa190a27cc199033a06d407d4455872a08c422a42d781da06040c941ed807a07b2112c00505ae1c5a0f6c27109f21872062c1ed01ea0652042c085044a0312390c3070e4109a613483c28e430e2c196471985ee104a178c66505e11c3e118860481730e2c22940b7816e02e4229417b82a605ea301c2490882192c26f42d785260b5c178426784ce180a382c2090339199e1ab844288af115c333431586060d5c18a470382b20902085c4c9099e11f40c781a502161af60f882488d6f07bc38c46ab87a6))) (q (ReplayFast.packedGroup 6 0x5d41be42e988ce186c38c861b005e05c420a42a987da181202ec46705ee0ba41cd805d05520c6a169c46705a6017418dc01f0f8a1b4205fc395017d037e233821104ae095406f8175003d0ade2e3875d0bb103b600a82bf056e09ac38a8482800f09c4318846b01e603d407683050902121c15f82b906360a5c01e80068c9b1094326876e8edb05f434746e182fa07e4370864e8ecb0e441188452897b038423384bc8eb71164337473b871217d2396c22b01a6093232ac3930ca91c4e14287d086231d543f783670e25071e0768311038d1c9e1f280f10e3d1c6e31b800d0d4719bc351828507560cc2341c36100761a0a27ac4290a72192c1af880509e91c2636c86c50c091bc61f280f507811b1611886c48db30ff41178450808318e402083148623107c188426b87820efc076826a89271c6c249435980760d62369c51d0b610d56181835504de1aba365c38b045a16ba33bc6970b0e15f43ae85808cd71b4c2ed415f846a057c36c46278602195a310c0e107650c3621f830d077d18662a385f68c130154390451980c218a226ac81f08930f1c030833488431cb41e243718c360f2210fc7dd0ced085605487550fde0d9c3dd40a9837e02a41e986208153191c01580830dba1ed42b785e30b8e10642ca803d043d020e1b584590105029e21085b48107115c1b880a9005611142248141058e0d3c04180a70712076410a44218b4e174c2b887b30ec908562d287a30f7102a61b8802b042a116c1ef84490cd6076410b8619069e020c3ec84190b4a10c421080a90d96135428a862707810dc622c8370894b0dc4015446384e2118a085c17d02150a7e2fc829f0a9d118e1f0851887b3118c1ec43598e4e0d6430484a487b310bc1ec84328197032c219462781e616521c1c335070600c419045018b260c0c2c743bb8c4e16420f7c5a50a0215ba08dc0e10235065607083ba82a7095c12e815302f1031606282d7032a07bc250421d843a10fa377c4e10a9e05943b8853a8da715c42e9818f80b2063a189c5930b1616442c7838b06ae131a135c46d04d61222133c303062a0c4c3b6803b04cd1b4623387aa87e30f843ae42d18bba0e2c2eb405180a20b3c16883f0822f0f3c0bb811687e301241914051835a014410883f08d9b175c2d085d30532173a355c38b060e140628085448d430b3c191467f83fe08fc12c467b856e1aea313c56d0afe16ec0f685c28c27060c2d045ef8c66132c2a2832703950f6e00583da831f02e43138720808703b416b818f0142010a0a7c44f029e114a25ec1b9097913e61c587b8815b1164104844708920b44056801f027200cc3c140ad803202b427c453b89a212221edc2fd07b60a8224fc17d0d4110de390838b0e1105b6116817d02d90cde14283368297052c33a418b88ca10da020c64b0c720c0c333843f062604c405082bd08e2127c020818b0a05146621f85ef0e290bfe071851883bf077c17f40dd8a7603742e1459d862a0c5c13885c08aaf0d5c2e3454b845a16c229dc0dd0da114762dc83570b59143e1d08332843f0fd42ce851a826f04dc10f81d0840b0dec102438387060cd207ec01d01f9138e2fd87cf08a10fc63e9801e870700c418f838304ed0b261f18776853f03cc1f080e2841711640f1c447088a082c1bf416d83e21cea08dc46704b90206040800b0cf5037618183010b9d02060dc800b07aa037402f802f0506011404040dd820e05b408d40818372002c04082a1053e0374164821103c6007a165c44505960eea0dfc1bf0d55042e0f8822d0a3a0fc40858552816717842f187df0712118421285370c661bbc2ab40938d9a160a013c0b30126009a268c3e709a1086e0f487fb043504d629d8428824304d4090438582fa1e7a1a8c2710c7d077639c848903ba092217fc1dd0911033e1ea80ce8537041c0058118848302bc3cd41a98bae15cc0d4859a823b05cc07c811c840b0e14224413d806a0d42067c107079102ae3e18205026a075203ac54b0999014e37885d0806f06dc295402b805600dc04680cf00a5019614286d3066a10d403a800c806f188c120802b07320e6c232843105360f4400882ff00ca023c09e802f006e143c055429b8c920906015839b011e00bc0aa802b0712076414d87b504810a6e22c836b041a18643ad40538052014a120c7db0bc5014e3ce81d680570904232843109c600ac410808f0c2604f41b6867f0a1e0a6c00882ff00a62052120c4e3005600b412087f290430a1c198429b85e60a6a40cc27101e615ea378c77f0b79138e04784e30c25006e00d86f0901720642ca44e39016138a40dc2710b750a6e141829a8f131c7c2de40ab815605523afc13f01f914360be850c82ab05540ea435186a21e241a540ab8156014a34fc69f08a119a63348442827b200c07d813d0ebd1e7609b81208e9f11f412646ff87ba206a22ec6ff0a8910de0dd84368297052c2ad421b83d21d3a065c4590195086622e821906fe086a249c2e309251a2611686888f0700743ce4207803a081a1fac17f0f0507360bf81cc815f050405742c7858e0fd20d8c1b10871207e0db84348d13060c344481d87c20784220854f099e1a2e0c1868a8d130fc426786888e771cec1f8442188421b2a3b2c1830a0613343b2481b837e10d240cc03d0add205e2ba86970b150bfe07081bd00fd) (q (ReplayFast.packedGroup 6 0x9f414984e90a26030429887e8831f09c43bf835f06c2063c257854e831f086c0f48491095e1c041ca87ae828f1ed41e983d10356178c2c18147029215ba0a3c5df0bb216f4298859501e60ff41fd82ff03f207dc0c7843f08c6153c2e384ff01fa051c2e8418f86b60d5c30285c701fa174411d818e83570f4c1e887b50bbe178c2c185d90b660a7c0b383fb07fa16540d5843f08821dec15b835d06b6076407e86050ba208c424686c50ade1584069874e8357177c2a785510a2a13fc29386bb03560efa0e8c7650c0906ae2de82710516171c36f819381fa17420bdc3fb071e197a0a6c02b0eaa00cc320414780b21c82099c02b0b4903f60a680fd07520de40a3833281fb04440a6845908ca0434007831d063e00e4019819304ee007407e801b00620ccc28783890a2206ac1e981070f6a04640bd813303a6169420c87b90ab61564264864b0f4a166c38585b88357064c0868111029a11940e083c70869064e18f8031066905360c98335029a00c42404193878e10ba0a6c335028f00c413b8320824f0ea4018831e82231c5c1bc827700920c82087c5570bb1043626a84490d6a178c32486b50b2a1ed42d9817d045a1cdc2fb40ef86ba122a06fc3e10ecd01de106832500ee0b2a060c64b0e4502461ab826680e7165c1f081c501221e94060841904661194337858d0e1a144c039846b0b1d03062cb809107c211040f5853d0e82166406080df0e261dcc2c940df8aea1634214830b07c214e429f82990a26149c275859306c61f4415d82ed04fa0f14207810f052103062cc859707c2163c3ae85930e2602762c684250a72144c23540918c96071420c82330e19022e011858a810f1a5c290864280e7144c32583bf087e0994093404186ae010202ec46702ee0bf43ca404386ba1b9201dc1ed0b05008601085e10c46151a010c03b0b661f7401087750851008628b803b0fba16cc21480210a8611f42af402187d6151c202803b0b66122427882f10962121c28584a90cea0e243ee865908a210a429c853f0a6e150c27284eb099611f402180210b6e05340a3841f030606140d58249049a11a40438055087a035c03580590ba20e5c19b83470b7a098414b4043807616cc214854308fa14dc265853f09d619d41c487dd0cb20fac2a3840505521b1405b80c10d1e174412681ab030a010c2fa85bc8087121c24484b908d213c408282f1021a0a5412f8296807700ec021805d0856036c2a3846707f202c41f583df0a7214dc31c864b0c6617ec22784510b4a0e2411c8071076e10741a9817508860df43e285c70bb20c541c780a1055101c606d846708220bec33f405d808602c401d8547080a0f7c2338757082610542c182fd05f605d400f84270a7e14dc23c8633099601cc3b08221046616940ff808b03a1010e01d854707be0ba201dc54707be00ec021827901220e24038861b00ba00ba038c3ed0122151c1e683cf0b0616f4213853f08f214dc31984cb008601cc03884eb0a72198421183eb080a02c43b082330b4a02742ca87ad02fa07e407982a901de064c332828f00721d542e3409d811a17f2048c547079e160c1e6803b084e14dc31984530476197c29f8479099601cc2028091005e0b5424c40918086151c1e784270a6e18cc2a285a500e2108c04685fd0f5a07640e84043813a00ec048802f016217642a383cf0b060f342de84270a6e18cc29f84eb0a721394330842307d610140a7865f0a8a169406f82a90cca0b84283856f07da0a3c24585c70fc216543d6817d008610f4184878c81bf0d743278097068a0d0c13182dd0e4a0a9a04ec03b012200bc05885d900e2151c1e78583079a16f42138541094e14dc26586330a7e11e429c866107d60e3c23380db00e60aa4370835d0b2a193c0ec809d0142095c0d786d080e716dc11c818308a201cc2d240918a8e0b542ec84270a6e18cc29c84e507d6119c048814f08a608ec154835d0c9e025c1a28343054a0c1c20085d08123151c17b85d907120e2c2e88401055a0b141d8405d85ee017417282d280e3151c1e78583079a00ec21385370c6601c411f861b005e0884229809108a2132c29f8479080a01cc3b040918a8e0f7c36383910ba21764143805c80e716f42db81030222051c20f817d022603a41de8595000a07f42b781af0fc2067c16685c680e308842a383cf0b0600ec2138537099618cc20285a500e21bdc081876080e302c4121403b8a8e10140a1803b044208f421385370c66132c2d281830d1e1d8201dc54702e200b41ef84270a6e18cc26580710ba200ec11d876d08a61654233840307120e4417d85d904220aac12c83af069900ee03885d10a8e0f3c2138541094e14e4330817102860f342de858307d60f7c233840305f6125c15480910dc2007c2ca820f01be09640d780d1075a0ebc2b78095000a0c7c039803b0b8d125e2a383df08060bec23383cf084e14dc3198171005a0f342de85830cb21c541198389071e176415585a5092e0ebc1a440718a8e0f3c21385370c6605c40a183cd0b7a160c1f583df0d8e100c17d807105520e4c38ac54708ce109c29b86330a7e13ac0b885450cbe141c2b785a501c2125a038c54708ce109c2a084a70a72198404886e1003e165410780df04b206bc068856f00b201c2368c67d0add120e1cf83a1005d12061bc831e8637) (ReplayFast.packedGroup 6 0x7042e785d30f421bac04b8013013101f60d780af00320be40ca837901c20d4c04086510072204c03e40af88c2054a00cc21108de01fc0708081051202bc39f80190d7902be21485390c9602342e185cf0ba60fc42eb408d885214dc319853f0a4e14e4325863901ba1b1c0468627015e16042ee85db09ea200437583e1092213bc24382ef0e8d02be1c58192811b17342e4810f0c79015629b86330a72192c31c86cd011a015403e8039015e204405c85c4815f132c3198627015e168c18a85a8815f1b1c0c185450b6e0e2c16884910436176a046c4fd0996072c39085a280ff038403f81b1042218ac3d487f901020a2421485370c66132c04680af0d8e184c347408d81c201fc059828901021fe40d887a9042218ac046802f05e60ecc1a984290a72192c31c81af02a200e408985d70d2617320a8c19f00fa200c01a81d482270d4c058c021087d023610880b1011a02be21485370c6614fc29385390c9618e405785a90b4215dc2cf85a70dd6189c27a84730be613cc1778801037502be26586330672060c2db8233015d02ce03f80e1036206bc1088151028610a429b84cb0c660ce42d2818304661a3c057c69b0bde123a03fc423016606bc1cd839d005e02bc070807f00060e243fc8081085214e429b864b0c661514229811303b207f43c3844082270884214853f08f2054412985a10aee167c0ad847b0346044a0a8c23d039e054412940af81c20bf4057873e838310a429c863909ea187c3d041bb87d212220a9c213010206bc070815283630be41b483b281770d5c18183e10175054e10c844704ba04ec0a941ab81c21cfa0d0c4bf0771066e1cf882081bf14640e040bd830a0002009c38f0722109c29c864b0eba199c09883570606139431c85f309da02f400980a1012e0c6406f8346817b12ac18184e50179064e27e871d0c66114c0d0848e8267064c2ac864b02b204cc29e85f90da5064e078802b09c5064623382590836036c17b802e830f039c38640eb86f203aa07cc04f033603e439741698e9205a2077c1af0235039e330864b03ce110c0f2817f08ea192c0f384430f020afc281812f0cc20644187836308ea192c3c0812f03ce110c15f80ef0c96079c22184d302fe140c19e830901ce07320acc15908ca188c21981bb0045056631181590c9616d41f0878082b3192c01085f6815f05c423380e10236096c05781588033007400c8386817b122415980bc811b023430840df84c20a9a060c4250c5e103a053c187091d00de3a980370e36037c060802b014d037e02480370e361d4c0c980df01e2156c27f81ab005b16bc016869881e3113c0788450835715642ae864b0a4e0f8433b40df832600ac2d284e30ab2192c06f85b2832716e42b987f70bae114402c855b086e133c2ee868b026502ee21f821d0a92135c1a183e1087e1524319844f08a6053c1fd80bb0be613b430782b104da0a9a0a5c6430ba1049e2b885b50d16174a080c38b0ba103c6365854a81831e6433540918dd2170a016c38b0b6100a60168029074d014e31481270be901262ef80530182178c0248435037e06f42c18091053e16ca048c053103e1652024c0f10092191c2c1404980a603c40d885b30ade01242e380c10bc60fec1fe87dd0296133c04884df09ba192c319877109a21ee408087450c0904061c880570bb2072c099409180a603c40d885b307fa0fec06085e30ade01242e387dd0296133c08084f702ce1cb4262824f02ca1694302802b07ce0d7c2ec84c701220e2c2de814d8e3617420a5c16709c21bbc39685f281e301242e3856f0182178c2ca803d01e20d5c2ec802b0b4a1ed41fa40f18b2a03c402485c70ade03042f187b5087e03cc2a784c9093d03c602485c70ade00f406085e300a603c434884390b6503c62c180c10bc606ec0b685b2809315bc06085e300a619242d980f1009216543e3855308fa08b40b686b900d21e9a024c0f10182178c02486a50c1d03c602984350c9216cc185856f0182178c1fd83fd01e206d43ee858302ce052c26f84dd0c9618cc3dc8389029a06ac3a28192835707d43db419383a20d8a0a6c3e706b611042ec814d0d81052e0b2824f0e5a18141ad81478fc61762078c35300a619242d9856f0182178c1fd83fd0b2a03c42a9847d028e17641ad814b06ba18141168164829708c406987a6828f1ef43f740f1818218642f140c18d6a014e0a380c100a6052c2d980830bb203c42e8838b0ba2116c37d807703dd03c6029814701e203020a5c3d30b06051c0608053010617641e8845901fa10cc2e8838b00ee169432987330b2a156c0db84cf0d1a15ba03bc45908660dec102854d00ee032a0a3c053010617641e88303060e064c2e340f187a20f1c1c140c18b8e051c060859501e215bc1e885bd07a6160c02981ed0b2a02b40c185a4828f171c06085950a060f4c2c183d10b7a03c42b7800504e2014c04185d90bbe13a414b840705bd03c602984590ce1030602980f108b60302078c3d307a2171c2c185bd03da15bc37d80c187a60f442e385830b7a07b42b785b3021a014c04185d90ba20e2c0a54053828e1ed41e883d30bbe178c2de858307fa0fec3f885c7005609c42d280c10ade04342e8805306be0d840a485b30d821e3c210839501e21812060c02b0b4a16f41388583000a063c2e883990662)))) (q (q (ReplayFast.packedGroup 6 0x140248589087616942d785910ada01f40ac868900d21ab202ac02d0c8e00b400280490b4a06fc3e68419042a176405c855b0ab2133c0ac860d0ac900b601680490b4a03f402a85af011614bc2b386ab0622176202ac5df005a03f402485a5000a089c0f080550bb2019404b857e80cb0e2c1f0878e80ab0c44016c52b0092169400280550d7e00b202ac0550e9a06dc35180490b4a00142da81e10f9a174c09384cd099e192c26984e10ab61d9c406850504961b1405c82bf013e0222016c04900aa1f340db85a5000a01d4032802c80eb01543a686a280cb019404b881d0ac501962b3868d07c201d202ac005009216942c487d70f7e15d42c58227012d014e05e848a809301240108004809304cc029806501b202b403b86230092015400240d98c4603f4295875301bd02b60298065000a188c03b85d9009205242ef85b3024a174202ac5d9015a159402a8590815b17640a5817d0ab6156428a84c90c9610fc1a987e904ca160c340832480ef04cc1b382e70fdd019609980ad0bc600840a380ad0266188c03b85e300ca0d4c38b4077867204cc029852f071601dc2ae8527029a14c4311804900a6046c2d7857f0d2e174a03bc1330a62188c02480530a5e003406c80f080a7191c1e9864907a604cc03b842f00a6046e099862301f901de09986230092085407885590c96176403b85e301620d4c18f8039006604dc03e82210236165203bc0770267171c00d800480fb01f42d741258c8615642ae864b0a4e17dc40b411b82fa1b5a044c2270e96091c2558489024a0222087c1fd033a06640d680fa81db109c29c86610d6e00fc20f8350800f109c29f84eb0a7218e428986f104e2001c3ea86af01da0d9205bc0b704990436051803f077a0312081c08d0181000618b826d0001040615c82bd0c5903760be85b681970384075821108dd032611a84910435030e0bb811a817708ac2f940af81ca06140d240a981ca041204cc0a103f5024e29b84fd0a7e149c19582d90d860cea043c05b034e030c23d4085885214dc32b84f50c09020e140825f0c7d01ce005829b005e011c02f405782ee095432287570192186a01bc76d092100ae1f3867a804b101c16d8441004712440f984868037188c0248023004a06dc00d8215008a14b200dc0250036188c08680570bb1009600d80370bb20c2c01585a5042a188c0248021004614c403980250a2a0efc13885bf012616aa012c54f0ab61d9c2d585b50b5e08d4180802480e7066c32e8399027900de010875d0a9e13dc2a9847d0aa2149c0118531006d015e1ab830b01ba015c3ae83e10b7e174c13884fb0c85015e2a7854909ee18cc34a8643103500de1ab83030c46006c01b85ab0be216d201bc01b0c46008c32380370ad216fc2bd83e102ce1a5c35d824f07fa0fec39e827305de13bc2788491091208c40b2403786ae182a016c5af015e15fa014c1010f71009e01782f7073e0d02011c02708ca1bec01384650862188c18580290046169401585d906060d5c010817d093900a61858029060214042c8802b00e61692014c01b0b1a165c1f08575061617c41ab85d900561694039809907760096012818e804f1654013843b0616188c08685df009204ca013c30b07b2009c1ab85d9005602a43e040278092008410f401b87ae10ec1858037003616943a980270b2e162c1f080490f21009e21d830b006e006c3a985890b4a1efc37f85df02b2156426f80290ace0f8411382350392196401387a68053177c0bf803d07c2146a00dc75308760c2c00d83d7006e00ac2ec83570052177c29e854f0a92132427f863301061bfc2ec830b00ae00b2041c5df06160f84189405783e212b4286856c805310ec185801b07ae00dc01585d90bbe0d5c21d8029071602ea01bc637006d006e21d830b00ae0f740c580830cde0a1419a85f5006a0eac1cf83a10dda00bc13d801b02a9015e1858056810718dc1eb803680cb012435480b0800b178c22c8065010a021c081810f02a6032c2de859508b210cc0da80830bb2169411380850ade171c002858282a7178c22b85de821f040c08785e282a302e42e8410f8b4a0f2c35a4103810e178c032808508b2115c05684a500ee01242ec8595045a11442ad84f70b7a15bc2e38271007a1892043c5e300ca16cc01dc531010a116406585c7010a15bc2de84590862020c2ec830300761652042c459086606f404185b308ae177c22c810d0d6a14a433885d9010a082c02483df0ba2021c2c140858b4a0f2c2ca40658eb6178a02bc3d100c90016181800506b2060c0818151021e0e443b280d300ae02142b04151871e1172081c3fd02061a7a087c49105920b7a085c05301f9036635180fc81670a0c17a82a0815f078404b409987fa057a04bc3e102ce180a048c3fb0be501ee36c860480bf036402f807a811b12443a8407f814a0d8a03ec5d702da164202ac059086d00a62c8857f0b5e042c2eb4013802606bc040828510260cd200cc1830bf61514119868f05c6128a009c08101c201fc0578019003a0be403e8467002618841c4802902f214240d784290a6e015431981fd0d3a094a009c07d08ce02bc00c82af00fe038404081af03120d4c1bc842900aa071421485370c6614e4272864b048a0a24009808d0bad004e06e864f087e004c04885c50f42025c1a140138c9e) (q (ReplayFast.packedGroup 6 0x171c01a80210cf210a40fb81f90a72192c058835f090e15bc21485390cc218e401e82d7060a005418b406980421fd201ac0010bc500562f6868303021282000c01b002a086400d8035000218ec00a4035806a006c03483810b8e16542d28303084e1bf429c40698002117c09b83f30cb6037c30340358036005603485df085214e42898015006a107c04385c7060602342d240878b8e0c0c0434035806a024c2ca40878002080c055814d0bea0f7c043403580d200d404b84250a72171c18185a50306140a01ac00108c200d43c240978002025c100409586061b9a049c17d0bd9023621485370c6608d4265868f046616140e5869b064e17b200ac01500d217442ca83850b8d021e23585bc802b023404b8015006b00042308087006901a61bd80690c2a000423087850e620252046c201000101a6034800108c20dec3c280158b4a00542e84069800211841bd81370a9a0504163821702321a8202cc069024100d61048446805309c41124001803600a43e68001043210a420c84050a6e18cc26580338d1e16dc3b040298702000200ac38b0b0900163cc851702c9000e2e185170959000600280010006006c2d284250a6e18cc39d81588007000402c8003003616cc2e385d10b2a16943e6842503b618d429c853707161984269863309261aca001c01b0002000c2ef85d100b2171c2d984250a7214dc2a186390c66189c23e86d90d8a124416487cd0135000e00080590bbe06242d985c70ba216943e68425060214e429f85370a8618d431c85270c66189c053847d072a08d42f984b50136077400a8273056a00a40af4001800a000402c8033050a00d400d85b30b8e165421385390a7e144c330852708f2177c2c1816701e6149408a80ff000602341fc840d05d60a7413283c2811b0f241e184491016031203dc5330b0500d614285f50742120c19a80cf006a055c38181d680670014000820900f602340198704811b01ec364813f003e0be416786ed07aa03ea03dc44b03c60ea42fa40018ba201ec02c8005000216542e385b30bbe006c21485390cc214dc18083e507c6043431986270e11000600d85d10b66177c14480010b8e0c0421285390a7e14dc31c85270c66102c204845502c20ad404640018b8e165421285390a261bc429b86330c720c041fe83fb038e1b140488495000200fc135408d8126023203dc07b022e055400d407b80f6006a043c20906fe00cc120407b8412109c01985370e0a18cc06c85d109f2023a02dc0b3005d00a635d80f680330e5402d847a800f021c3718498800b016400285bd0bbe16942e387cd0036109429b86330cb216cc36c854308fa132c29f84eb0a7218e431a81cb03061a3c2f98029000e006413781df01a500a604d83290e0e0772003c6590db21a6c2f9830306aa028c0ee4005803601642e385df0b7a109429b86330a72144c2d9843b000a165407686f1000e0d543b2817b00f5001602c85c70b7a109429c8513000a0c0c358835106a600e4225870507be03a438f4005800a02ac04b809e800b016421d801b0052006c2ca80050b8e0c0c2f685bd0ec606341a840058b2a109429c86610a2603542d985bd0b8e1d8c138812f0ba2001418082bf021a0d9206ac5bd08d6171a014c059084a14e429b86390c6600a41bf80970b8e052c01c820704420542019c033027100a621285370c6600a406a809e80b30dec02c8047808e0c7a06ac3890f71016600d805902aa185428b87b90712025202cc15b01aa01642e840d586f61854055813280b3109c29b84cb0b2a15bc02c87dd0d0d034e124824b01a603520b2c0b90ba5057e30b83c482b70dec38b41598e6616ca0aac42d0a6e18cc014410b80ea042c161871081ab035439c40bb845202ea048c3fd0121054e3ae843f01560d4c198807507660a1c160414d88c2025c226406180c20cca0a5c3530cc6025a04fc08f0215022e045809f003d052606d861a828f119c0598792827b0bdc05683b6822f025c22540e7844212f2007c177001e045a06fc0e701bd04860cc81970066036206fc0df003d03660ea8155024101f606c807d005d04de223844501be085a08cc033023104ce019810a80e70f6c141800b05fa05cc039813f082e011c02f861a824f041c1b8412582d205aa02bc3cf00ad046e181859c82330d3c2ec410b86961762047c08f0bb103f61b785d881e30dcc2ec40e786ee176206fc3750bb103661d285d881670e742ec40ad87361762055c3990bb1027e1b685d8812f0dac2ec408b86d21762044c3670bb101f61d185d880af06b402b401d803a02aa024c427009101de1e680b280eb0d242ec4005800a1f22034c0050385019600285e480ab00142f44049800a175201dc0050b9500b60028598801f04640dc800e80371784002c01b0a62006c36e8623000a01243eb4005809200143df8574800b0014144801b007601242d285e30a6a1652002c02d00aa16ec00d80490b4a001429884190b1a08cc0c34055803601242d2802d000a052429885690832163411980e70df100b63a9801b800a006c016805500ca191c2c7406580aa001400d802d0b5a01940df856a80cb001402485a502b2137c26681e1044e092c0e5806902d901560168005003615f402485a50b5a07841138623012e1722016c623005a01543238049037e0f4c3e6842f0216) (ReplayFast.packedGroup 6 0x274019803f80f601542be4013801e004400680130fc200fc21285390a26192c07080450a2609c401083be808b16fc31e83e109a20d84186801902a616ea01fc0730b9100c60188034806f18e4325809280670d5c31e4031801e020400687e1004f109429c851300650046007800d035e07f4022804b0136004421680e108ce03bc3f38257047e009c01b8031007d012e007800d008a1f840d781fd00ce026c008842b0a6e18cc070846701de1f9c12b8221047e009c01f80410172170a022c00f001a06bc0fe80c280170f3c0058044806314e429b863909fa1824018403f801e05c40ba803b0116012c11186d4807702b402d4031801e032c070803b00f200e4031400d801a00d200ac467002900b61808084801b008401f86a7084e003401680308067008406a40318b4a00cc018404b801e119c0d780ef01c205c40ba813d04ae00bc06680b300f21b5402587fc801b003c0068110807f1014018c5a5084e14dc2658633006100ce0c1808c8063060c019400d801a00c4360803e805b0d5c0164031801a025c21485390c9600c40168357016100b6016859e8063025c04d800d085214dc29c864b007a00c4319807d00e2017432a80c9013215aa02ec0990ae100c600684290a72192c31c82890b4e167c3c385a10f6213d44008018805b0a642e4400b801e0bf40d9800b023a0a8c1678030801b00340164045801e0bf41e6800b00ee0174022805e812f008409a809680bb186c0b7802e805b00843f2400d801e004c2338015085214e43258021016219e41a981d900ba00340168557028d00b61e6802c80bb003c36d81490e1d0056007801500a2017204ec0410b91026e009800e813310a4300868c812f1c5c007407d8466060c31984cb0a8a16dc32c807c812701ec3338099062901f6347849a80f706240074071872a08dc22940698742036c23380eb076a0c6c33f400f801e006a032c3fd012202a411d81a48003000428e40638002046a026c0010f6900ee00085cc806f00042eb403180020fda00ac3cd05fa00ec04b837d028204ec20d861b01b60682007c03100f6042401a800f0b2a0054185855507c218f421385390a7e14dc32585270c66132c26c844103f21bd419f840f07fa0fec0928037098100c601a800f0b2a1554018404387ce0d6c3534031884e14e432584d9008614dc26586330a7e149c1f0863d06b612242618533024a102c3b68090801f00c400085e70b2a003c2da81f1007f109c29c864b0f6d00c600780310b2a008404940318b2a01a4007803f002a00c421385370c66132c02680ab00c5013600085b90bae1b143fb80dd0ec100c60268031085214dc26580010fee1de201fc00f00d200fa031c089021500fe2ca8015061600d401084270d4e14e4289864b0bee09fc22085790d0a01fa007c03f00d2003c2ca4031879e17d4142862900c6049c03e400f801e0054010830b084e1a9c29c85130c960192007c001002a02242f3809b00e20f7c21385390a6e144c31984cb01ba003c05583330e5200c2007c0010b8205f41e78109013a03fc072800f020a03a425d826908d9027600081a901ce069201fc0690b2a00fc2ef403180620c9201fc0150616109c29c864b013a008421f84270a72144c01f8678813b000421385390cc214dc319853f08f2022401d85870f96170404e80a30ae602843be40a38002119c04480e1023e04f41c480b30c3a151401781d90fce16a2050c6f3025604041f7409d8c3a02843364069885200d42ca8539013a192c034409d806a165403d85390c9609fc02185370bbe18cc0bb8467004210fc220835306b6076404d8489013a066c0518389071e0e4419985f3018e050c01740a382ee0f3c32f845307f208843cb81910ebe041c007409d8ba213f431983070716190c32b80bf029e1262038c00102ee0f3c2338797083a0fe430d8071084e11fc2d4407b8b2a01ec0108034812f119c1e6803b05fa1cac1be40738c7a0f8421385390c96025c220404d85fa0f3c0058073054609d4026409b8e7e052436d40978a260f8401f4065807e1102019c2330065015631e83e1084e14e43258441014a14dc319817b05320d6c02a81fb090e1b643b2849080ab109c29f84790a4e14e4289812d02c60f142078115051a094201fc0a50782201c096836280770f340d5878b001a00b630d80770d9e05c40174015812e00ec00a8065013613342918559000201541f0802d02fa1a3c375803f013a028c2a7851504d603d407140a384fe14ea04ec5f30122199419f409b8002025c02a801500ca00ec016864b07c2144c186809a812f171c04e80970069027600080150b36165c1f0809d00020a242cd80150b2e0f8431e842706ae0d7c1b085390a26192c186803d0b22006621385370c661bac29c864b088214fc29380190c4e0214248812909de1daa01fc1f906c200fc334409b8a2618e432581c70a0609fc3b784a10bd60c5a04bc42b0a72071c21285390c9609fc289864d0ffe121c18285ed094220243184015803600542e34085885214dc27e8633017e0212043c0ab00c1010621480410a71005601a8595002a021c04b80210cf207640f885b30372030a04bc021085614e4289878910321fa2043c0870029024e3f58678810f008421486790a7207c432580b106a606ac2d9403d815617d200ac01b0b2a))) (q (q (ReplayFast.packedGroup 5 0x14010800d002e0004034819b005e109c35387e70a820d4c06884a7063e00e42b785830cfa16f2003c00100dd001600680170082119c0234003884a14e43258357087e0c0c1ab800d038a109432786af0a7204c415e8036800300d400180110002002400287690b5a1a9c1ae804f008610a429c864b088207cc23884b3091612dc244854308fa14dc27e853f0a4e00cc04a8067000e1a5c0b386bb05b602ec12680d7016a0e341964007885214e4325844103e6144c26d85ec800b000400180330ed2170a000c3e1000600cc00880010009000e02983e10006001c005801f084a0c0433c85390a6e18e4325863309fa189c30f84d1017e008c00f8011084a14dc27e83010c6602fc29c864b09a219e431c861f0c4e14fc2938513001a07142bc80270e4e058c39a85ff0181007e01980110b5e01242bf863d02ce14e429f85370a860d7c1b0864b0a4e18cc23e877b0d2e1aec36c83fb004a051405b4003800e002c00180110b5a15f421486a70a7214fc325852708821dec015807e8017042402680530016007c21283010cf214e429b86390c9618cc27e86270c3e134405f8023003e0c04212853709fa18cc05f85390c96134433c86390c3e189c289800d038a009c1df86eb025209c4081401f806600442d7822d08521a9c3ba85390a6e11dc1af85130c9618cc26586ef0ef6114425d83bf09160144032400b80a601340848003006600442d685c3001610a435385390a6e144c3258633099602bc220877b08a21b1403f8091057612d400f83c480a70134003c0030066004400085b50b921e642e984250c6a1dd427a86790a7214dc1c981f30a2618cc265848b077e1144003805184da02f2026c0010099008e36c8022809f0004033809c806700040048087009e00cc353803f86ae00fc2e4403380ce00cc043404f8012021c000806707c20272007c059001d012e087800e808f015c00740458ce6003a020c051001d009e03d81fa803f01ec07b401d833a003a00bc1fd001d002e11685ac800300d40048001004d002621385390c96044c0234003801e02243ac40018012025c008851900020084353400186ae000c0004009801610a429c864b001a007414480b1085214e429b853f08f2192c20280210cf202942e3835f0c66004403385b30ef6122c00b84850a3e002411684510cb2160c3a183fe803b003c027875901e203f400f808f003900ce21285370c66010400780f9002216b4116867501720e2403085c2801700d4005800f004203e421285390a26192c05880318b8e004e1af8679014a0efc186878904da04b402985ec802300d40078011006200343f080670026) (ReplayFast.packedGroup 4 0x1e00683530156027a002c0970012001408485c7000e16ca004c0050006025c21285390a26192c00681c5048a171c01087b7016202941af8027025a0022005c4250a72192c3db812d01620d7c05280210a260026186871f0ba200642ef4005812e109429c864b0162155c04b84250a72192c05880210a2600f40184003812e109429c864b0162155c01080970cf2109429c864b0162029429f84eb0006101400285c706be16cc0f9848909e2002400580970b8e000c00285b3004219e421285390c9602c41af80a50a26150c23e85370a7e11e4144867903e61224273830d0c6600042b785830ba200b4313822f02ba1144126874300d601b4041832e8017008404b84250a72192c05886790b8e0d7c0528003000a16cc0f9848909e214fc2758405007a0026000856f0b0600a42de40058042025c21285390c9602c428985c70026025c08485c7007a0014003c0210cf2109429c864b01620294289835f03e6122c25b8537099608b400084db101d00162d98003800a008433c84250a72192c05880a5001a005c12281c50b8e000c1af80270246023c3f64005801a09140e28021000a005400484250cf214e432580b1014a002c1ad80270246001c01c804a80170d4c0068017000e00e400e832310060b0c0228075047a00ea004c01508ce)) (q (ReplayFast.packedGroup 1 0x109429c864b000a02c401f8001084a14e432580030f6e0764002800d001e025c12285c70006109429c864b01621edc00380a5001a07141af800b004d) (ReplayFast.packedGroup 0 0x6c01a8003012e)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2438883 : (runProg 6 (evenMask 217) (s2438883,get4 s2438883 0) p2438883).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H3_R1.H4 := by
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
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z262 := (m.upC 5 0 [13, 37] (by decide))
  have Z263 := (m.upC 5 0 [21, 37] (by decide))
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
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z442 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z450 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z451 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z457 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z460 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z463 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z466 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z473 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z513 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z532 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z538 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z561 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z609 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z625 := (m.upC 12 1 [8, 28, 44] (by decide))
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
  have Z667 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z673 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z676 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z677 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z679 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z686 := (m.sepC 14 (by decide))
  have Z688 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z691 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z695 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z700 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z701 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z703 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z704 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z706 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z709 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z717 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z720 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z721 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z729 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z732 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z739 := (m.sepC 15 (by decide))
  have Z745 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z775 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z781 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z784 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z847 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z866 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z882 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z931 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z957 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z963 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1053 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1071 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1073 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1074 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1076 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1077 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1086 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1089 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1091 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1093 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1099 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1100 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1102 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1110 := (m.sepC 22 (by decide))
  have Z1118 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1120 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1126 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1127 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1129 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1130 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1139 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1144 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1150 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1152 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1163 := (m.sepC 23 (by decide))
  have Z1168 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1170 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1189 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1194 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1198 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1204 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1207 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1220 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1229 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1231 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1234 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1334 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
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
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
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
  have Z1502 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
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
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1552 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1562 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1563 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1601 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1625 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1658 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1695 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1699 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1743 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1822 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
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
  have Z1947 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1952 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1976 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1977 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1978 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2072 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2081 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2289 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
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
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2528 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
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
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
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
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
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
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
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
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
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
  have Z3929 := (m.pairC 1 0 52 0 (by decide))
  have Z3930 := (m.pairC 1 1 52 0 (by decide))
  have Z3969 := (m.pairC 2 0 52 0 (by decide))
  have Z3970 := (m.pairC 2 1 52 0 (by decide))
  have Z4005 := (m.pairC 7 0 52 0 (by decide))
  have Z4006 := (m.pairC 7 1 52 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4019 := (m.pairC 11 0 31 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4035 := (m.pairC 19 0 31 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4038 := (m.pairC 19 0 42 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4050 := (m.pairC 25 0 31 0 (by decide))
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4053 := (m.pairC 25 0 42 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4077 := (m.pairC 28 0 31 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4090 := (m.pairC 31 0 35 0 (by decide))
  have Z4091 := (m.pairC 31 0 41 0 (by decide))
  have Z4092 := (m.pairC 31 0 42 0 (by decide))
  have Z4093 := (m.pairC 31 0 44 0 (by decide))
  have Z4097 := (m.pairC 31 0 52 0 (by decide))
  have Z4098 := (m.pairC 31 0 55 0 (by decide))
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4148 := (m.pairC 49 0 52 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4159 := (m.pairC 52 0 59 0 (by decide))
  have Z4160 := (m.pairC 52 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  intro h27 h28 h44 h52 h53 h58 h59 h61 h63 h64 h91 h108 h112 h113 h115 h122 h125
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
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u113 := posOk (f:=f) (i:=113) ((cell (p:=z) (x:=48) (s:=1) (by decide) (by decide)).mpr h113)
  have u115 := posOk (f:=f) (i:=115) ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mpr h115)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u48 := (R u112 Z2435 112)
  have u49 := (R u113 Z2488 113)
  have u51 := (R u115 Z2594 115)
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u121 (R u113 Z2936 113) 121)
  have u105 := (R u121 (R u113 Z2942 113) 121)
  have u89 := (R u121 (R u113 Z2943 113) 121)
  have u127 := (R u63 Z3211 63)
  have u5 := Z3893
  have u69 := Z3894
  have u114 := (R u121 (R u115 (R u113 Z2516 113) 115) 121)
  have u117 := (R u121 (R u115 (R u113 Z2525 113) 115) 121)
  have u97 := (R u121 (R u115 (R u113 Z2528 113) 115) 121)
  have u81 := (R u121 (R u115 (R u113 Z2529 113) 115) 121)
  have u2 := (R (R Z3929 u53 53) u117 117)
  have u66 := (R (R Z3930 u53 53) u117 117)
  have u3 := (R (R Z3969 u53 53) u117 117)
  have u67 := (R (R Z3970 u53 53) u117 117)
  have u8 := (R (R Z4005 u53 53) u117 117)
  have u72 := (R (R Z4006 u53 53) u117 117)
  have u50 := (R (R (R Z4148 u53 53) u114 114) u117 117)
  have u73 := (R (R (R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69) u81 81) u97 97)
  have u9 := (R u73 Z368 73)
  have good : Claims4 f s2438883 := ⟨⟨⟨⟨⟨(R (R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5) u9 9),Z1510,(R u115 Z2838 115),(R (R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5) u9 9)⟩,⟨(R Z579 u108 108),(R (R Z1769 u3 3) u51 51),Z3351,(R Z579 u108 108)⟩,⟨(R u27 Z900 27),(R u57 Z2067 57),Z3722,(R u27 Z900 27)⟩,⟨(R u57 Z1225 57),(R u112 Z2371 112),Z4039,(R u57 Z1225 57)⟩⟩,⟨⟨(R u7 Z295 7),Z1534,(R (R (R (R u57 (R Z2929 u49 49) 57) u58 58) u59 59) u61 61),(R u7 Z295 7)⟩,⟨(R u6 Z650 6),(R Z1850 u108 108),Z3424,(R u6 Z650 6)⟩,⟨(R (R (R Z1053 u69 69) u81 81) u117 117),(R (R (R Z2167 u105 105) u108 108) u122 122),Z3826,(R (R (R Z1053 u69 69) u81 81) u117 117)⟩,⟨(R u27 Z1334 27),(R u112 Z2415 112),Z4080,(R u27 Z1334 27)⟩⟩,⟨⟨(R (R Z442 u2 2) u9 9),(R (R Z1585 u91 91) u127 127),(R (R (R Z3180 u58 58) u61 61) u64 64),(R (R Z442 u2 2) u9 9)⟩,⟨(R u7 Z704 7),(R u70 Z1935 70),Z3545,(R u7 Z704 7)⟩,⟨(R u70 Z1103 70),(R Z2297 u61 61),Z3863,(R u70 Z1103 70)⟩,⟨(R Z1422 u91 91),(R (R (R u50 (R Z2563 u49 49) 50) u52 52) u58 58),Z4111,(R Z1422 u91 91)⟩⟩,⟨⟨(R u73 Z504 73),(R u1 Z1647 1),(R u112 Z3306 112),(R u73 Z504 73)⟩,⟨(R u112 Z784 112),(R u7 Z1977 7),Z3616,(R u112 Z784 112)⟩,⟨Z1172,Z2348,Z3886,Z1172⟩,⟨Z1485,(R u50 Z2764 50),(R (R Z4159 u53 53) u117 117),Z1485⟩⟩⟩,⟨⟨⟨(R (R (R Z163 u2 2) u3 3) u8 8),Z1514,(R (R Z2880 u52 52) u64 64),(R (R (R Z163 u2 2) u3 3) u8 8)⟩,⟨(R (R Z602 u5 5) u9 9),Z1799,Z3373,(R (R Z602 u5 5) u9 9)⟩,⟨Z951,(R u57 Z2081 57),Z3749,Z951⟩,⟨Z1269,Z2382,Z4049,Z1269⟩⟩,⟨⟨(R u71 Z311 71),(R u27 Z1539 27),(R (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) u64 64),(R u71 Z311 71)⟩,⟨(R u70 Z673 70),Z1880,Z3441,(R u70 Z673 70)⟩,⟨(R u6 Z1071 6),Z2188,Z3830,(R u6 Z1071 6)⟩,⟨(R (R (R u27 Z1346 27) u28 28) u59 59),(R u112 Z2464 112),Z4088,(R (R (R u27 Z1346 27) u28 28) u59 59)⟩⟩,⟨⟨(R u73 Z457 73),(R (R Z1609 u28 28) u64 64),(R (R Z3207 u122 122) u125 125),(R u73 Z457 73)⟩,⟨(R u71 Z720 71),(R u70 Z1944 70),Z3566,(R u71 Z720 71)⟩,⟨(R u7 Z1126 7),(R (R Z2323 u105 105) u125 125),Z3873,(R u7 Z1126 7)⟩,⟨(R Z1451 u61 61),(R (R u115 Z2645 115) u123 123),Z4119,(R Z1451 u61 61)⟩⟩,⟨⟨Z528,(R u50 Z1696 50),Z3317,Z528⟩,⟨Z845,Z2005,Z3653,Z845⟩,⟨(R Z1184 u8 8),(R u112 Z2357 112),Z4020,(R Z1184 u8 8)⟩,⟨Z1490,Z2768,Z4165,Z1490⟩⟩⟩,⟨⟨⟨(R (R (R Z190 u66 66) u67 67) u72 72),Z1519,Z2895,(R (R (R Z190 u66 66) u67 67) u72 72)⟩,⟨Z633,(R Z1822 u52 52),Z3382,Z633⟩,⟨(R (R Z973 u28 28) u52 52),Z2126,Z3763,(R (R Z973 u28 28) u52 52)⟩,⟨(R (R Z1292 u28 28) u58 58),(R u63 Z2398 63),Z4053,(R (R Z1292 u28 28) u58 58)⟩⟩,⟨⟨(R u73 (R u65 Z396 65) 73),(R u63 Z1544 63),(R (R Z3100 u122 122) u123 123),(R u73 (R u65 Z396 65) 73)⟩,⟨Z686,(R u6 Z1912 6),Z3470,Z686⟩,⟨(R u6 Z1077 6),(R (R (R Z2217 u105 105) u108 108) u123 123),Z3839,(R u6 Z1077 6)⟩,⟨Z1414,(R u112 (R Z2482 u108 108) 112),Z4093,Z1414⟩⟩,⟨⟨Z466,Z1625,(R (R u63 (R (R Z3233 u59 59) u61 61) 63) u64 64),Z466⟩,⟨Z739,(R u70 Z1951 70),Z3589,Z739⟩,⟨(R u71 Z1139 71),(R (R Z2328 u105 105) u125 125),Z3877,(R u71 Z1139 71)⟩,⟨(R (R Z1477 u89 89) u125 125),(R u115 Z2681 115),(R (R Z4127 u53 53) u117 117),(R (R Z1477 u89 89) u125 125)⟩⟩,⟨⟨(R (R Z552 u28 28) u44 44),(R u50 Z1707 50),Z3321,(R (R Z552 u28 28) u44 44)⟩,⟨(R u50 Z858 50),(R (R Z2035 u8 8) u48 48),Z3690,(R u50 Z858 50)⟩,⟨Z1198,Z2361,Z4028,Z1198⟩,⟨Z1494,Z2793,Z1494,Z1494⟩⟩⟩,⟨⟨⟨(R u70 Z277 70),Z1525,Z2909,(R u70 Z277 70)⟩,⟨(R u6 Z642 6),Z1828,Z3388,(R u6 Z642 6)⟩,⟨Z1000,(R Z2142 u58 58),Z3817,Z1000⟩,⟨(R (R Z1318 u89 89) u122 122),(R u112 Z2409 112),Z4060,(R (R Z1318 u89 89) u122 122)⟩⟩,⟨⟨Z421,(R u63 (R u27 Z1552 27) 63),(R (R Z3104 u108 108) u122 122),Z421⟩,⟨(R u7 Z695 7),(R u6 Z1921 6),Z3498,(R u7 Z695 7)⟩,⟨(R u70 Z1093 70),Z2276,Z3859,(R u70 Z1093 70)⟩,⟨Z1418,(R u112 (R Z2486 u108 108) 112),Z4100,Z1418⟩⟩,⟨⟨(R u27 Z484 27),Z1637,(R u112 Z3302 112),(R u27 Z484 27)⟩,⟨(R u112 Z772 112),(R u7 Z1967 7),Z3602,(R u112 Z772 112)⟩,⟨(R u71 Z1156 71),Z2336,Z3882,(R u71 Z1156 71)⟩,⟨Z1481,Z2691,(R (R Z4135 u53 53) u117 117),Z1481⟩⟩,⟨⟨Z574,(R (R (R Z1743 u66 66) u97 97) u114 114),Z3335,Z574⟩,⟨Z882,(R u112 Z2048 112),Z3712,Z882⟩,⟨(R Z1212 u72 72),(R u112 Z2366 112),Z4035,(R Z1212 u72 72)⟩,⟨Z1500,Z2806,Z1500,Z1500⟩⟩⟩⟩,⟨⟨⟨⟨Z141,Z1511,(R u115 Z2839 115),Z141⟩,⟨Z580,(R u115 Z1778 115),Z3352,Z580⟩,⟨(R u27 Z903 27),(R u57 Z2070 57),Z3733,(R u27 Z903 27)⟩,⟨(R u57 (R u27 Z1229 27) 57),Z2372,(R (R Z4043 u53 53) u117 117),(R u57 (R u27 Z1229 27) 57)⟩⟩,⟨⟨(R u7 Z296 7),(R u27 Z1535 27),Z3052,(R u7 Z296 7)⟩,⟨(R u6 Z651 6),(R Z1851 u108 108),Z3425,(R u6 Z651 6)⟩,⟨Z1057,(R (R Z2168 u105 105) u122 122),Z3827,Z1057⟩,⟨(R u27 Z1339 27),Z2419,Z4081,(R u27 Z1339 27)⟩⟩,⟨⟨(R (R Z443 u2 2) u9 9),(R (R Z1586 u91 91) u127 127),(R (R (R Z3181 u58 58) u61 61) u64 64),(R (R Z443 u2 2) u9 9)⟩,⟨(R u7 Z706 7),(R u70 Z1938 70),Z3546,(R u7 Z706 7)⟩,⟨Z1110,(R Z2299 u61 61),Z3864,Z1110⟩,⟨(R Z1426 u91 91),(R (R (R u50 (R Z2565 u49 49) 50) u52 52) u58 58),Z4113,(R Z1426 u91 91)⟩⟩,⟨⟨(R u73 Z513 73),(R u1 Z1658 1),(R u112 Z3307 112),(R u73 Z513 73)⟩,⟨(R Z786 u72 72),(R u7 Z1978 7),Z3619,(R Z786 u72 72)⟩,⟨Z1176,(R Z2351 u48 48),Z4015,Z1176⟩,⟨Z1486,(R u50 Z2765 50),(R (R Z4160 u53 53) u117 117),Z1486⟩⟩⟩,⟨⟨⟨Z187,Z1516,(R (R Z2881 u52 52) u64 64),Z187⟩,⟨Z609,Z1800,Z3375,Z609⟩,⟨Z952,Z2117,Z3750,Z952⟩,⟨Z1275,(R u63 Z2394 63),Z4050,Z1275⟩⟩,⟨⟨(R u71 Z312 71),(R u27 Z1540 27),(R (R (R (R (R Z3076 u28 28) u44 44) u52 52) u58 58) u59 59),(R u71 Z312 71)⟩,⟨(R u70 Z676 70),(R (R (R Z1901 u69 69) u97 97) u117 117),Z3443,(R u70 Z676 70)⟩,⟨(R u6 Z1073 6),(R (R Z2191 u44 44) u59 59),Z3833,(R u6 Z1073 6)⟩,⟨(R (R (R u27 Z1347 27) u28 28) u59 59),(R u112 Z2469 112),Z4090,(R (R (R u27 Z1347 27) u28 28) u59 59)⟩⟩,⟨⟨Z459,(R (R Z1610 u28 28) u64 64),(R (R Z3209 u122 122) u125 125),Z459⟩,⟨(R u71 Z721 71),(R u70 Z1947 70),Z3572,(R u71 Z721 71)⟩,⟨(R u7 Z1127 7),(R (R Z2325 u105 105) u125 125),Z3874,(R u7 Z1127 7)⟩,⟨(R Z1452 u61 61),(R u115 Z2678 115),Z4120,(R Z1452 u61 61)⟩⟩,⟨⟨Z532,(R u50 Z1699 50),Z3318,Z532⟩,⟨Z847,Z2011,Z3656,Z847⟩,⟨(R Z1189 u8 8),(R u112 Z2358 112),Z4021,(R Z1189 u8 8)⟩,⟨Z1491,(R u50 Z2770 50),Z1491,Z1491⟩⟩⟩,⟨⟨⟨(R u6 Z262 6),Z1520,Z2906,(R u6 Z262 6)⟩,⟨(R u6 Z635 6),(R (R Z1823 u44 44) u52 52),Z3384,(R u6 Z635 6)⟩,⟨(R (R Z976 u28 28) u52 52),(R (R Z2138 u44 44) u58 58),Z3776,(R (R Z976 u28 28) u52 52)⟩,⟨(R (R Z1293 u28 28) u58 58),(R u63 Z2399 63),Z4054,(R (R Z1293 u28 28) u58 58)⟩⟩,⟨⟨(R u73 (R u65 Z399 65) 73),(R u63 (R u27 Z1547 27) 63),(R (R (R Z3101 u108 108) u122 122) u123 123),(R u73 (R u65 Z399 65) 73)⟩,⟨(R u7 Z688 7),(R u6 Z1915 6),Z3472,(R u7 Z688 7)⟩,⟨(R u70 Z1086 70),(R (R (R Z2219 u105 105) u108 108) u123 123),Z3841,(R u70 Z1086 70)⟩,⟨Z1415,(R u112 (R Z2483 u108 108) 112),(R (R Z4097 u53 53) u117 117),Z1415⟩⟩,⟨⟨(R Z473 u66 66),Z1634,(R (R u63 (R (R Z3234 u59 59) u61 61) 63) u64 64),(R Z473 u66 66)⟩,⟨Z745,Z1952,Z3591,Z745⟩,⟨(R u71 Z1144 71),Z2329,Z3879,(R u71 Z1144 71)⟩,⟨(R Z1478 u125 125),(R u115 Z2682 115),Z4128,(R Z1478 u125 125)⟩⟩,⟨⟨(R (R Z553 u28 28) u44 44),(R u50 Z1710 50),Z3328,(R (R Z553 u28 28) u44 44)⟩,⟨(R u50 Z860 50),(R u112 Z2042 112),Z3696,(R u50 Z860 50)⟩,⟨Z1202,Z2362,Z4030,Z1202⟩,⟨Z1496,Z2794,Z1496,Z1496⟩⟩⟩,⟨⟨⟨(R u70 Z278 70),Z1526,Z2910,(R u70 Z278 70)⟩,⟨(R u6 Z644 6),(R Z1846 u108 108),Z3390,(R u6 Z644 6)⟩,⟨Z1002,(R (R Z2143 u44 44) u58 58),Z3823,Z1002⟩,⟨(R (R Z1319 u89 89) u122 122),(R u112 Z2410 112),Z4061,(R (R Z1319 u89 89) u122 122)⟩⟩,⟨⟨Z434,(R u63 (R u27 Z1553 27) 63),Z3158,Z434⟩,⟨(R u7 Z700 7),(R u6 Z1923 6),Z3500,(R u7 Z700 7)⟩,⟨(R u70 Z1099 70),Z2280,Z3860,(R u70 Z1099 70)⟩,⟨Z1419,(R u112 (R Z2487 u108 108) 112),Z4103,Z1419⟩⟩,⟨⟨(R u27 Z493 27),Z1638,Z3303,(R u27 Z493 27)⟩,⟨(R u112 Z775 112),(R u7 Z1968 7),Z3613,(R u112 Z775 112)⟩,⟨Z1163,Z2337,Z3883,Z1163⟩,⟨Z1482,Z2692,Z4136,Z1482⟩⟩,⟨⟨(R Z575 u108 108),(R (R (R Z1744 u66 66) u97 97) u114 114),Z3337,(R Z575 u108 108)⟩,⟨(R (R (R Z894 u66 66) u81 81) u114 114),(R u112 Z2051 112),Z3713,(R (R (R Z894 u66 66) u81 81) u114 114)⟩,⟨(R Z1213 u72 72),(R u112 Z2367 112),Z4036,(R Z1213 u72 72)⟩,⟨Z1502,(R u63 Z2814 63),Z1502,Z1502⟩⟩⟩⟩,⟨⟨⟨⟨Z161,Z1512,Z2859,Z161⟩,⟨Z596,(R u115 Z1780 115),Z3353,Z596⟩,⟨(R (R Z921 u3 3) u51 51),(R u57 Z2072 57),Z3735,(R (R Z921 u3 3) u51 51)⟩,⟨(R u57 (R u27 Z1231 27) 57),Z2374,Z4045,(R u57 (R u27 Z1231 27) 57)⟩⟩,⟨⟨(R u7 Z297 7),Z1537,(R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64),(R u7 Z297 7)⟩,⟨(R u6 Z653 6),Z1852,Z3433,(R u6 Z653 6)⟩,⟨(R u6 Z1060 6),(R (R Z2169 u108 108) u122 122),Z3828,(R u6 Z1060 6)⟩,⟨(R (R (R u27 Z1344 27) u28 28) u59 59),Z2421,(R (R Z4085 u53 53) u117 117),(R (R (R u27 Z1344 27) u28 28) u59 59)⟩⟩,⟨⟨(R u73 Z450 73),Z1587,(R (R Z3205 u122 122) u125 125),(R u73 Z450 73)⟩,⟨Z709,(R u70 Z1940 70),Z3563,Z709⟩,⟨(R u7 Z1118 7),(R Z2300 u61 61),Z3866,(R u7 Z1118 7)⟩,⟨Z1428,(R (R (R u50 Z2567 50) u52 52) u58 58),Z4114,Z1428⟩⟩,⟨⟨(R (R Z525 u67 67) u91 91),Z1693,(R u112 Z3309 112),(R (R Z525 u67 67) u91 91)⟩,⟨(R u1 Z795 1),(R u71 Z1997 71),Z3620,(R u1 Z795 1)⟩,⟨Z1178,(R Z2353 u48 48),Z4016,Z1178⟩,⟨Z1487,(R u50 Z2766 50),Z4162,Z1487⟩⟩⟩,⟨⟨⟨(R (R (R Z188 u66 66) u67 67) u72 72),Z1517,(R (R Z2884 u52 52) u64 64),(R (R (R Z188 u66 66) u67 67) u72 72)⟩,⟨Z622,Z1812,Z3376,Z622⟩,⟨Z957,Z2122,Z3756,Z957⟩,⟨Z1277,Z2395,Z4051,Z1277⟩⟩,⟨⟨(R u71 Z313 71),(R u63 (R u27 Z1541 27) 63),(R (R (R (R (R Z3078 u28 28) u44 44) u52 52) u58 58) u64 64),(R u71 Z313 71)⟩,⟨(R u70 Z677 70),(R (R (R Z1903 u69 69) u97 97) u117 117),Z3446,(R u70 Z677 70)⟩,⟨(R u6 Z1074 6),(R (R Z2193 u44 44) u59 59),Z3835,(R u6 Z1074 6)⟩,⟨Z1412,(R u112 Z2470 112),Z4091,Z1412⟩⟩,⟨⟨Z460,(R (R Z1612 u28 28) u64 64),(R Z3210 u122 122),Z460⟩,⟨(R u71 Z729 71),(R u70 Z1949 70),Z3574,(R u71 Z729 71)⟩,⟨(R u7 Z1129 7),(R Z2326 u125 125),Z3875,(R u7 Z1129 7)⟩,⟨(R Z1453 u61 61),(R u115 Z2679 115),Z4121,(R Z1453 u61 61)⟩⟩,⟨⟨Z538,(R u50 Z1701 50),Z3319,Z538⟩,⟨(R u50 Z854 50),Z2023,Z3663,(R u50 Z854 50)⟩,⟨Z1194,(R u112 Z2359 112),Z4022,Z1194⟩,⟨Z1492,(R u50 Z2771 50),Z1492,Z1492⟩⟩⟩,⟨⟨⟨(R u6 Z263 6),Z1522,Z2907,(R u6 Z263 6)⟩,⟨(R u6 Z638 6),(R (R Z1824 u44 44) u52 52),Z3385,(R u6 Z638 6)⟩,⟨(R (R Z977 u28 28) u52 52),(R (R Z2140 u44 44) u58 58),Z3778,(R (R Z977 u28 28) u52 52)⟩,⟨(R (R Z1295 u28 28) u58 58),(R u63 Z2401 63),(R (R Z4058 u53 53) u117 117),(R (R Z1295 u28 28) u58 58)⟩⟩,⟨⟨(R u73 (R u65 Z405 65) 73),(R u63 Z1549 63),(R (R (R Z3102 u108 108) u122 122) u123 123),(R u73 (R u65 Z405 65) 73)⟩,⟨(R u7 Z691 7),(R u6 Z1918 6),Z3489,(R u7 Z691 7)⟩,⟨(R u70 Z1089 70),(R (R (R Z2220 u105 105) u108 108) u123 123),Z3854,(R u70 Z1089 70)⟩,⟨Z1416,(R u112 (R Z2484 u108 108) 112),Z4098,Z1416⟩⟩,⟨⟨Z474,Z1635,(R (R u63 (R Z3236 u59 59) 63) u64 64),Z474⟩,⟨Z751,Z1958,Z3593,Z751⟩,⟨(R u71 Z1150 71),Z2334,Z3880,(R u71 Z1150 71)⟩,⟨(R (R Z1479 u89 89) u125 125),(R u115 Z2683 115),Z4129,(R (R Z1479 u89 89) u125 125)⟩⟩,⟨⟨Z561,Z1730,Z3331,Z561⟩,⟨(R u50 Z863 50),Z2043,Z3708,(R u50 Z863 50)⟩,⟨Z1204,Z2363,Z4032,Z1204⟩,⟨Z1497,(R (R Z2802 u114 114) u117 117),Z1497,Z1497⟩⟩⟩,⟨⟨⟨(R u70 Z279 70),Z1528,Z2911,(R u70 Z279 70)⟩,⟨(R u6 Z647 6),(R Z1847 u108 108),Z3415,(R u6 Z647 6)⟩,⟨Z1003,(R (R (R Z2164 u105 105) u108 108) u122 122),Z3824,Z1003⟩,⟨(R (R Z1320 u89 89) u122 122),(R u112 Z2412 112),Z4077,(R (R Z1320 u89 89) u122 122)⟩⟩,⟨⟨Z437,Z1562,Z3178,Z437⟩,⟨(R u7 Z701 7),(R u6 Z1924 6),Z3512,(R u7 Z701 7)⟩,⟨(R u70 Z1100 70),Z2283,Z3861,(R u70 Z1100 70)⟩,⟨Z1420,(R u50 Z2560 50),(R (R Z4108 u53 53) u117 117),Z1420⟩⟩,⟨⟨(R (R Z496 u3 3) u9 9),Z1639,(R u112 Z3304 112),(R (R Z496 u3 3) u9 9)⟩,⟨Z777,(R u7 Z1974 7),Z3614,Z777⟩,⟨Z1168,Z2339,Z3884,Z1168⟩,⟨Z1483,Z2693,Z4138,Z1483⟩⟩,⟨⟨(R Z576 u108 108),Z1746,Z3339,(R Z576 u108 108)⟩,⟨(R (R (R Z896 u66 66) u81 81) u114 114),(R u112 Z2054 112),Z3716,(R (R (R Z896 u66 66) u81 81) u114 114)⟩,⟨(R u57 (R u27 Z1220 27) 57),(R u112 Z2368 112),Z4037,(R u57 (R u27 Z1220 27) 57)⟩,⟨Z1508,(R u63 Z2815 63),Z1508,Z1508⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z162 u2 2) u3 3) u8 8),Z1513,Z2862,(R (R (R Z162 u2 2) u3 3) u8 8)⟩,⟨(R (R Z601 u5 5) u9 9),(R u115 Z1789 115),Z3372,(R (R Z601 u5 5) u9 9)⟩,⟨(R u115 Z931 115),(R u57 Z2076 57),Z3746,(R u115 Z931 115)⟩,⟨(R u57 Z1234 57),Z2380,Z4046,(R u57 Z1234 57)⟩⟩,⟨⟨(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),(R u63 Z1538 63),(R (R (R (R (R Z3074 u28 28) u52 52) u58 58) u59 59) u64 64),(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8)⟩,⟨(R u70 Z667 70),(R (R Z1875 u5 5) u53 53),Z3437,(R u70 Z667 70)⟩,⟨(R u6 Z1067 6),Z2183,Z3829,(R u6 Z1067 6)⟩,⟨(R (R (R u27 Z1345 27) u28 28) u59 59),(R Z2434 u127 127),Z4086,(R (R (R u27 Z1345 27) u28 28) u59 59)⟩⟩,⟨⟨(R u73 Z451 73),Z1601,(R (R Z3206 u122 122) u125 125),(R u73 Z451 73)⟩,⟨(R u71 Z717 71),(R u70 Z1941 70),Z3564,(R u71 Z717 71)⟩,⟨(R u7 Z1120 7),(R Z2301 u61 61),Z3868,(R u7 Z1120 7)⟩,⟨(R Z1450 u61 61),(R u115 (R u113 Z2623 113) 115),(R (R Z4118 u53 53) u117 117),(R Z1450 u61 61)⟩⟩,⟨⟨Z527,Z1695,(R u112 Z3310 112),Z527⟩,⟨(R u1 Z798 1),(R u71 Z1999 71),Z3644,(R u1 Z798 1)⟩,⟨Z1181,(R u112 Z2356 112),Z4019,Z1181⟩,⟨Z1488,Z2767,Z4163,Z1488⟩⟩⟩,⟨⟨⟨(R (R (R Z189 u66 66) u67 67) u72 72),Z1518,(R (R Z2885 u52 52) u64 64),(R (R (R Z189 u66 66) u67 67) u72 72)⟩,⟨(R u73 Z625 73),(R (R Z1820 u44 44) u52 52),Z3380,(R u73 Z625 73)⟩,⟨Z963,Z2124,Z3757,Z963⟩,⟨(R (R Z1291 u28 28) u58 58),(R u63 Z2396 63),Z4052,(R (R Z1291 u28 28) u58 58)⟩⟩,⟨⟨(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),(R u63 Z1543 63),(R (R (R Z3099 u108 108) u122 122) u123 123),(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72)⟩,⟨(R u70 Z679 70),Z1905,Z3467,(R u70 Z679 70)⟩,⟨(R u6 Z1076 6),(R (R Z2194 u44 44) u59 59),Z3837,(R u6 Z1076 6)⟩,⟨Z1413,(R u112 Z2476 112),Z4092,Z1413⟩⟩,⟨⟨Z463,(R (R Z1613 u28 28) u64 64),(R (R u63 (R (R Z3232 u59 59) u61 61) 63) u64 64),Z463⟩,⟨(R u71 Z732 71),(R u70 Z1950 70),Z3575,(R u71 Z732 71)⟩,⟨(R u7 Z1130 7),(R (R Z2327 u105 105) u125 125),Z3876,(R u7 Z1130 7)⟩,⟨(R (R Z1476 u89 89) u125 125),(R u115 Z2680 115),Z4123,(R (R Z1476 u89 89) u125 125)⟩⟩,⟨⟨(R (R Z551 u28 28) u44 44),Z1704,Z3320,(R (R Z551 u28 28) u44 44)⟩,⟨Z856,(R (R Z2033 u8 8) u48 48),Z3689,Z856⟩,⟨Z1196,Z2360,(R (R Z4027 u53 53) u117 117),Z1196⟩,⟨Z1493,(R Z2777 u53 53),Z1493,Z1493⟩⟩⟩,⟨⟨⟨(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),Z1523,Z2908,(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8)⟩,⟨(R u6 Z641 6),(R (R Z1825 u44 44) u52 52),Z3386,(R u6 Z641 6)⟩,⟨Z999,(R (R Z2141 u44 44) u58 58),Z3780,Z999⟩,⟨(R (R Z1317 u89 89) u122 122),(R Z2404 u48 48),Z4059,(R (R Z1317 u89 89) u122 122)⟩⟩,⟨⟨(R (R (R u73 Z417 73) u89 89) u105 105),(R u63 Z1550 63),(R (R Z3103 u108 108) u123 123),(R (R (R u73 Z417 73) u89 89) u105 105)⟩,⟨(R u7 Z694 7),(R u6 Z1920 6),Z3491,(R u7 Z694 7)⟩,⟨(R u70 Z1091 70),(R (R Z2221 u108 108) u123 123),Z3858,(R u70 Z1091 70)⟩,⟨Z1417,(R u112 Z2485 112),Z4099,Z1417⟩⟩,⟨⟨(R u27 Z480 27),Z1636,Z3301,(R u27 Z480 27)⟩,⟨(R (R Z761 u8 8) u48 48),(R u7 Z1965 7),Z3596,(R (R Z761 u8 8) u48 48)⟩,⟨(R u71 Z1152 71),Z2335,Z3881,(R u71 Z1152 71)⟩,⟨(R (R Z1480 u89 89) u125 125),Z2690,Z4130,(R (R Z1480 u89 89) u125 125)⟩⟩,⟨⟨Z565,(R (R (R Z1742 u66 66) u97 97) u114 114),Z3333,Z565⟩,⟨(R Z866 u2 2),(R u112 Z2045 112),Z3710,(R Z866 u2 2)⟩,⟨Z1207,Z2365,Z4034,Z1207⟩,⟨Z1499,(R (R Z2804 u114 114) u117 117),Z1499,Z1499⟩⟩⟩,⟨⟨⟨(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),Z1533,(R u57 Z2928 57),(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72)⟩,⟨(R u6 Z648 6),(R Z1849 u108 108),Z3417,(R u6 Z648 6)⟩,⟨(R (R Z1027 u5 5) u53 53),(R (R (R Z2166 u105 105) u108 108) u122 122),Z3825,(R (R Z1027 u5 5) u53 53)⟩,⟨(R Z1321 u122 122),(R u112 Z2413 112),Z4079,(R Z1321 u122 122)⟩⟩,⟨⟨Z440,Z1563,(R (R (R Z3179 u58 58) u61 61) u64 64),Z440⟩,⟨(R u7 Z703 7),(R u6 Z1925 6),Z3519,(R u7 Z703 7)⟩,⟨(R u70 Z1102 70),Z2289,Z3862,(R u70 Z1102 70)⟩,⟨Z1421,(R (R (R u50 (R Z2562 u49 49) 50) u52 52) u58 58),Z4109,Z1421⟩⟩,⟨⟨(R u73 Z501 73),(R u1 Z1644 1),Z3305,(R u73 Z501 73)⟩,⟨(R u112 Z781 112),(R u7 Z1976 7),Z3615,(R u112 Z781 112)⟩,⟨Z1170,Z2346,Z3885,Z1170⟩,⟨Z1484,Z2753,(R (R Z4158 u53 53) u117 117),Z1484⟩⟩,⟨⟨(R Z578 u108 108),Z1751,Z3341,(R Z578 u108 108)⟩,⟨Z898,(R Z2060 u72 72),Z3719,Z898⟩,⟨(R u57 Z1223 57),(R u112 Z2369 112),Z4038,(R u57 Z1223 57)⟩,⟨Z1509,(R (R Z2829 u51 51) u53 53),Z1509,Z1509⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2438883 ok2438883)
