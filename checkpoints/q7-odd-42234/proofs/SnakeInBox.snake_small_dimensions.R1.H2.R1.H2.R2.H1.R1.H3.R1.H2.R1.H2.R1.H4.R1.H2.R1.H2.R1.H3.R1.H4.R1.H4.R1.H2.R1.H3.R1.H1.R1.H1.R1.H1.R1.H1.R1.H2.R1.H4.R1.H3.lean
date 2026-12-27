import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1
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
private def s2176902 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 1106040) (lf 155653) (lf 155653)) (lf 26940786647049) (lf 7822338331541218279556) (lf 59930565189677)) (node (node (lf 9961593105864873607174) (lf 102266661453876) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 12819226795) (lf 14027432133) (lf 141303419347177)) (node (node (lf 252219172996694024) (lf 15704342614) (lf 252219172996694024) (lf 252219172996694024)) (lf 66524279021593) (lf 51682885550102) (lf 3326221)) (node (lf 53328528793629) (lf 69823350956091) (lf 53332622934096) (lf 3219847))) (node (node (node (lf 1089541) (lf 13422960712) (lf 1089541) (lf 1089541)) (lf 8560118009301034107016) (lf 113263053914246) (lf 130307900350669)) (node (node (lf 1187977) (lf 116560715481146) (lf 1187977) (lf 1187977)) (lf 97318524526761) (lf 16040730831) (lf 1040443)) (node (node (lf 120407194837147) (lf 131956428636256) (lf 120407194837147) (lf 120407194837147)) (lf 105016045559963) (lf 120960977551514) (lf 3178789)) (node (lf 7084274890716363292816) (lf 35738356260897) (lf 9445746397715736690848) (lf 13422362629))) (node (node (node (lf 1630343) (lf 16107315312) (lf 1630343) (lf 1630343)) (lf 1053944579064430763) (lf 8560262138234951729288) (lf 69826572574827)) (node (node (lf 29139004497941) (lf 125357211287616) (lf 29139004497941) (lf 29139004497941)) (lf 33538661720085) (lf 101553310987325458780586000) (lf 1153060608667254972)) (node (node (lf 6241624093) (lf 15704457322) (lf 6241624093) (lf 6241624093)) (lf 35738221977645) (lf 123709890977949) (lf 3309887)) (node (lf 55528357437477) (lf 9445602264933595545760) (lf 129757741613220) (lf 16107217008))) (node (node (node (lf 1286289) (lf 10201530392) (lf 1286289) (lf 1286289)) (lf 12684992677) (lf 981897982156300482) (lf 131957436268718)) (node (node (lf 7822122132367603810436) (lf 138551887888456) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 12819308695) (lf 6174711828) (lf 3195139)) (node (lf 6375612447) (lf 139100906021045) (lf 69825498701911) (lf 3195229)) (node (lf 8412526040113556504708) (lf 46734412161093) (lf 495455339819909162) (lf 12885426183)))) (node (node (node (node (lf 548899) (lf 1106046) (lf 548899) (lf 548899)) (lf 252227970163572744) (lf 8412670172896167501956) (lf 68727060930637)) (node (node (lf 1302663) (lf 12080300084) (lf 1302663) (lf 1302663)) (lf 16040583343) (lf 15906480325) (lf 141303419314353)) (node (node (lf 101715631349909) (lf 1032278) (lf 101715631349909) (lf 101715631349909)) (lf 12953526441) (lf 123709622395033) (lf 3260687)) (node (lf 35736342732825) (lf 96114251527134608856825886) (lf 53332488618016) (lf 1089553))) (node (node (node (lf 565253) (lf 1187926) (lf 565253) (lf 565253)) (lf 10994736881380318609451) (lf 40136872591368) (lf 139104396091621)) (node (node (lf 1204243) (lf 125356808634426) (lf 1204243) (lf 1204243)) (lf 132504104607919) (lf 14966972615) (lf 8389501021)) (node (node (lf 102815008776339) (lf 15301656676) (lf 102815008776339) (lf 102815008776339)) (lf 104466222637210) (lf 68725987057749) (lf 3211559)) (node (lf 2617548835) (lf 292768064666533920) (lf 7248584772) (lf 704517))) (node (node (node (lf 79791760533807327459983364) (lf 16912621692) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 4094042157) (lf 1486246156383649867) (lf 69826572574799)) (node (node (lf 83417800140907063963435012) (lf 12885884992) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 32988905898004) (lf 132505178595529) (lf 69826438225983)) (node (node (lf 12684861595) (lf 138554572243056) (lf 12684861595) (lf 12684861595)) (lf 68723839311901) (lf 139103053766861) (lf 3342661)) (node (lf 95119098552483) (lf 1597507) (lf 7382818854) (lf 16912523388))) (node (node (node (lf 1417349) (lf 102265856147496) (lf 1417349) (lf 1417349)) (lf 1433647) (lf 7315497035) (lf 62129856946225)) (node (node (lf 47830836387863) (lf 123159530176596) (lf 47830836387863) (lf 47830836387863)) (lf 1368215) (lf 119311307415701) (lf 3285391)) (node (lf 6375858207) (lf 106115557138589) (lf 69825364418639) (lf 3162463)) (node (lf 56627600613411) (lf 97926090784102505085681668) (lf 130857723322570) (lf 704519)))) (node (node (node (node (lf 1597573) (lf 11275477032) (lf 1597573) (lf 1597573)) (lf 128104984289445) (lf 47834058006599) (lf 110016382146554406048989228)) (node (node (lf 1695903) (lf 12080431156) (lf 1695903) (lf 1695903)) (lf 62125695688745) (lf 5436465223) (lf 8892402629997261095088)) (node (node (lf 7969714099905612644488) (lf 15705260138) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 106115288703129) (lf 123159866572952) (lf 3195157)) (node (lf 87045020344130017658339344) (lf 106115691405471) (lf 141302345490641) (lf 11274616837))) (node (node (node (lf 1613957) (lf 15033573472) (lf 1613957) (lf 1613957)) (lf 129204227498147) (lf 119311039013061) (lf 139104396091565)) (node (node (lf 10403094675) (lf 12483231802) (lf 10403094675) (lf 10403094675)) (lf 132504104607913) (lf 1712209) (lf 141304224653533)) (node (node (lf 837756402579759250) (lf 138553766936676) (lf 837756402579759250) (lf 837756402579759250)) (lf 1548349) (lf 68725718556701) (lf 3195179)) (node (lf 11476983971) (lf 106115691389105) (lf 59380406452260) (lf 15033475168))) (node (node (node (lf 7379454313395251101828) (lf 98966247473176) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 7315365933) (lf 129206509478091) (lf 61030076833839)) (node (node (lf 117108257235091) (lf 13422477384) (lf 117108257235091) (lf 117108257235091)) (lf 101716973625493) (lf 132506252353741) (lf 141304224555201)) (node (node (lf 14832378013) (lf 16912466044) (lf 14832378013) (lf 14832378013)) (lf 95509714830349899919622172) (lf 123709890928797) (lf 3162443)) (node (lf 125905692565667) (lf 13356277955) (lf 128108474212521) (lf 1105937))) (node (node (node (lf 1679533) (lf 14631108648) (lf 1679533) (lf 1679533)) (lf 4228243495) (lf 6241755205) (lf 62129789829168)) (node (node (lf 10671562903) (lf 131955623329876) (lf 10671562903) (lf 10671562903)) (lf 35737953542169) (lf 120960776315028) (lf 3211529)) (node (lf 14966595743) (lf 139100905971885) (lf 123710025195727) (lf 3195245)) (node (lf 96218610196643) (lf 125907571876035) (lf 130857655943338) (lf 15301640199)))) (node (node (node (node (lf 1335443) (lf 12483436602) (lf 1335443) (lf 1335443)) (lf 6789194545579406164104) (lf 56630687948871) (lf 139104396091627)) (node (node (lf 139273) (lf 138550545711156) (lf 139273) (lf 139273)) (lf 62126769446957) (lf 7449731143) (lf 1040509)) (node (node (lf 1269787) (lf 1785982) (lf 1269787) (lf 1269787)) (lf 1531963) (lf 122610245001371) (lf 3277079)) (node (lf 106113677893785) (lf 12819325087) (lf 9445746397716005191888) (lf 12482723845))) (node (node (node (lf 581639) (lf 1187942) (lf 581639) (lf 581639)) (lf 129205167055019) (lf 128107668971721) (lf 9298226494919463764140)) (node (node (lf 29138736029715) (lf 116561118134336) (lf 29138736029715) (lf 29138736029715)) (lf 8855301943827497287824) (lf 53331750395977) (lf 140754468831452)) (node (node (lf 4093911069) (lf 983142) (lf 4093911069) (lf 4093911069)) (lf 68723839311931) (lf 12839492372788570325020) (lf 3277117)) (node (lf 55528088969251) (lf 141300197728433) (lf 130307497435301) (lf 1089638))) (node (node (node (lf 368669) (lf 125354526933016) (lf 368669) (lf 368669)) (lf 15906218155) (lf 120410416439491) (lf 110621361574202983892762670)) (node (node (lf 117108525703317) (lf 13422608456) (lf 117108525703317) (lf 117108525703317)) (lf 103366442524820) (lf 8855446076609772716176) (lf 141304157438144)) (node (lf 8117414157133615939732) (lf 106115557187741) (lf 139103053717661) (lf 3211601)) (node (lf 125906229469349) (lf 1613893) (lf 128108407095464) (lf 11275395112))) (node (node (node (lf 647185) (lf 131952670539816) (lf 647185) (lf 647185)) (lf 11879702695) (lf 14027432139) (lf 132507192107217)) (node (node (lf 13745439023113) (lf 1785942) (lf 13745439023113) (lf 13745439023113)) (lf 66524279119897) (lf 52232641372183) (lf 3195149)) (node (lf 12819095703) (lf 9298023808193998979228) (lf 1843297) (lf 3342703)) (node (lf 783718705347707014) (lf 117111747322053) (lf 62129722712141) (lf 15704342535))))) (node (node (node (node (node (lf 286725) (lf 16912449543) (lf 286725) (lf 286725)) (lf 252227970163589156) (lf 8412634141899923931268) (lf 68727060930661)) (node (node (lf 1302673) (lf 105565196386356) (lf 1302673) (lf 1302673)) (lf 16040452267) (lf 14832771277) (lf 132507057856721)) (node (node (lf 252219172996677640) (lf 16107044950) (lf 252219172996677640) (lf 252219172996677640)) (lf 12953526453) (lf 123709622493385) (lf 3162383)) (node (lf 35736342749209) (lf 69823350956079) (lf 53332622934048) (lf 3342715))) (node (node (node (lf 73733) (lf 14227767313) (lf 73733) (lf 73733)) (lf 1400875) (lf 1646665) (lf 130307900350637)) (node (node (lf 1319057) (lf 12482953274) (lf 1319057) (lf 1319057)) (lf 106114751783085) (lf 13893198023) (lf 876603)) (node (node (lf 102814874558611) (lf 15033368672) (lf 102814874558611) (lf 102814874558611)) (lf 103916399583387) (lf 122060489179290) (lf 3195173)) (node (lf 8264866511433774596240) (lf 35738356162593) (lf 9445746396616225063072) (lf 13422862408))) (node (node (node (lf 1122313) (lf 983057) (lf 1122313) (lf 1122313)) (lf 1053944579064422562) (lf 8560262142083443769480) (lf 69826572574823)) (node (node (lf 46731190542357) (lf 12885737536) (lf 46731190542357) (lf 46731190542357)) (lf 32989107363876) (lf 101553901283135817486237712) (lf 8523735135)) (node (node (lf 3394471143134332141588) (lf 138554169589866) (lf 3394471143134332141588) (lf 3394471143134332141588)) (lf 35738221977629) (lf 121510733455565) (lf 3350935)) (node (lf 55528894308389) (lf 9445602264933595480224) (lf 1062977070777794724) (lf 983045))) (node (node (node (lf 1417361) (lf 138548666662936) (lf 1417361) (lf 1417361)) (lf 15906218149) (lf 1053955576194228418) (lf 131957436039342)) (node (node (lf 7822230220957683957892) (lf 13422805064) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 1564857) (lf 5704810516) (lf 3219847)) (node (lf 6375596059) (lf 139100906021037) (lf 53332690001951) (lf 3244381)) (node (lf 8412526040113757855876) (lf 55530505183301) (lf 131407546245323) (lf 12886007872)))) (node (node (node (node (lf 9518817198302440767492) (lf 10200743953) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 92919941079177) (lf 1630279) (lf 68727060930605)) (node (node (lf 1433735) (lf 14631206964) (lf 1433735) (lf 1433735)) (lf 8781505959783715651750) (lf 15906611405) (lf 141303419117745)) (node (node (lf 119307280490633) (lf 15034171488) (lf 119307280490633) (lf 119307280490633)) (lf 12953526425) (lf 123159866671304) (lf 3293455)) (node (lf 53328528777241) (lf 11732696719070832476190) (lf 141302345490653) (lf 1187973))) (node (node (node (lf 1122437) (lf 1785873) (lf 1122437) (lf 1122437)) (lf 102816082665643) (lf 43985364631560) (lf 132507057823949)) (node (node (lf 1543675923) (lf 12483084346) (lf 1543675923) (lf 1543675923)) (lf 106114751766697) (lf 16040714439) (lf 8389500989)) (node (node (lf 120407194820755) (lf 128658162139236) (lf 120407194820755) (lf 120407194820755)) (lf 855787295844155546) (lf 53332555767837) (lf 3227943)) (node (lf 23092294615075) (lf 292768064398032928) (lf 7248584740) (lf 1089622))) (node (node (node (lf 79791760605864921497911300) (lf 1032209) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 7315267629) (lf 1486246156383641666) (lf 69826572574767)) (node (node (lf 83418980732527781374738436) (lf 138551351017536) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 270246767524872212) (lf 132506252353743) (lf 69826371108926)) (node (node (lf 14832345243) (lf 16107159664) (lf 14832345243) (lf 14832345243)) (lf 68723570810925) (lf 139103053766813) (lf 3162439)) (node (lf 99517145063587) (lf 4765294659) (lf 6912786470) (lf 1032197))) (node (node (node (lf 1679493) (lf 105564391079976) (lf 1679493) (lf 1679493)) (lf 3288719399) (lf 5436448837) (lf 62129856716849)) (node (node (lf 47830836371475) (lf 125358553464916) (lf 47830836371475) (lf 47830836371475)) (lf 104465954029718) (lf 121510330671253) (lf 3326211)) (node (lf 10805829787) (lf 139101174472885) (lf 69825364418591) (lf 3318163)) (node (lf 56628003282983) (lf 97926681079912863791333380) (lf 130857723322538) (lf 1106006)))) (node (node (node (node (lf 1204359) (lf 12080021521) (lf 1204359) (lf 1204359)) (lf 128105521160357) (lf 56630151028807) (lf 110016824881924623630434348)) (node (node (lf 1695919) (lf 128654940913716) (lf 1695919) (lf 1695919)) (lf 62126769446959) (lf 6376005711) (lf 9445818464107209818288)) (node (node (lf 7969822186296669536392) (lf 16107913328) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 101716973658265) (lf 122610379350219) (lf 3227925)) (node (lf 87046200935750735069642768) (lf 12953575599) (lf 123710025113761) (lf 11275378728))) (node (node (node (lf 73735) (lf 15301640209) (lf 73735) (lf 73735)) (lf 129205167038635) (lf 128107132035269) (lf 139104127590605)) (node (node (lf 10403111059) (lf 138550948364346) (lf 10403111059) (lf 10403111059)) (lf 7084346957107568115856) (lf 53331750412361) (lf 141304224653501)) (node (node (lf 981871590655615122) (lf 15301853284) (lf 981871590655615122) (lf 981871590655615122)) (lf 35738222026805) (lf 12839366271999003951132) (lf 3178801)) (node (lf 93469629776035) (lf 141300197744825) (lf 130307766132933) (lf 15301640197))) (node (node (node (lf 237585) (lf 102264782405656) (lf 237585) (lf 237585)) (lf 11879686315) (lf 120410282221763) (lf 69826438291535)) (node (node (lf 117108525670547) (lf 14631370824) (lf 117108525670547) (lf 117108525670547)) (lf 103915996881045) (lf 132506252353737) (lf 141303419248833)) (node (lf 12684861589) (lf 95509714816837451367415836) (lf 139103322218701) (lf 3195211)) (node (lf 125906229436579) (lf 13624713411) (lf 132506789159081) (lf 1187975))) (node (node (node (lf 918828892453732484) (lf 123156577386536) (lf 918828892453732484) (lf 918828892453732484)) (lf 7449468967) (lf 7315497029) (lf 62129789599792)) (node (node (lf 10671546515) (lf 14228062292) (lf 10671546515) (lf 10671546515)) (lf 66524816023605) (lf 118761551593620) (lf 3227913)) (node (lf 10671579287) (lf 139100905971869) (lf 123710025195679) (lf 3309933)) (node (lf 11342766243) (lf 117111747289283) (lf 1941613) (lf 15301927012)))) (node (node (node (node (lf 1597587) (lf 12885426193) (lf 1597587) (lf 1597587)) (lf 8560118009301034123428) (lf 98530627489893313900199942) (lf 132507057873101)) (node (node (lf 270353) (lf 12080627764) (lf 270353) (lf 270353)) (lf 62126769446953) (lf 7449862223) (lf 1024107)) (node (node (lf 32437673615379) (lf 125359358771296) (lf 32437673615379) (lf 32437673615379)) (lf 4094124075) (lf 122060556427466) (lf 3162395)) (node (lf 123705863938201) (lf 864796144299262110) (lf 8302034753247350751392) (lf 12483338298))) (node (node (node (lf 1122439) (lf 15704342545) (lf 1122439) (lf 1122439)) (lf 129205167022243) (lf 8560262142083443769540) (lf 9298240007367613317292)) (node (node (lf 46730922074131) (lf 12885606464) (lf 46730922074131) (lf 46730922074131)) (lf 8855301943827363070096) (lf 62127843418185) (lf 140754468831420)) (node (node (lf 6241394717) (lf 16912449638) (lf 6241394717) (lf 6241394717)) (lf 33539064504365) (lf 123709890978005) (lf 3309885)) (node (lf 55528357404707) (lf 141300197728417) (lf 129757943210180) (lf 15704342533))) (node (node (node (lf 630813) (lf 10201382936) (lf 630813) (lf 630813)) (lf 11879686309) (lf 129206509461699) (lf 132507192090831)) (node (node (lf 117110136316053) (lf 128656283091016) (lf 117110136316053) (lf 117110136316053)) (lf 101167217803412) (lf 1744981) (lf 141303352131776)) (node (lf 1302559) (lf 139101174472891) (lf 9298167940976408625308) (lf 3244369)) (node (lf 125906229502117) (lf 55530236715075) (lf 131957033337000) (lf 12080701492))) (node (node (node (lf 385055) (lf 11275272232) (lf 385055) (lf 385055)) (lf 12819243183) (lf 13758980293) (lf 141303419363561)) (node (node (lf 18143619751945) (lf 15033172054) (lf 18143619751945) (lf 18143619751945)) (lf 35737953443865) (lf 6308945990) (lf 3244301)) (node (lf 14966579351) (lf 1564735) (lf 53332690051153) (lf 3252619)) (node (lf 1384489) (lf 125907840344261) (lf 62129722712109) (lf 15704580202))))) (node (node (node (node (node (lf 286739) (lf 16912539772) (lf 286739) (lf 286739)) (lf 252224121671548936) (lf 8412670170696942895236) (lf 62129722662989)) (node (node (lf 1433745) (lf 109963242962996) (lf 1433745) (lf 1433745)) (lf 12819226791) (lf 15906513101) (lf 141303419347153)) (node (node (lf 88520954929289) (lf 983126) (lf 88520954929289) (lf 88520954929289)) (lf 12416622761) (lf 123709622493337) (lf 3211535)) (node (lf 53328528793625) (lf 69823350956063) (lf 436900847076114464) (lf 1089543))) (node (node (node (lf 172037) (lf 14228267092) (lf 172037) (lf 172037)) (lf 25841543503907) (lf 44535120437257) (lf 139104127639757)) (node (node (lf 1450129) (lf 14631256122) (lf 1450129) (lf 1450129)) (lf 106114751783081) (lf 14966972619) (lf 1702429936700964922)) (node (node (lf 120407060603027) (lf 138553498501216) (lf 120407060603027) (lf 120407060603027)) (lf 105015911211163) (lf 1810525) (lf 3227941)) (node (lf 8265006124671624773776) (lf 35738221944865) (lf 1876069) (lf 14227767301))) (node (node (node (lf 40134926082057) (lf 1187960) (lf 40134926082057) (lf 40134926082057)) (lf 1417261) (lf 8560262142083443753096) (lf 62129856897103)) (node (node (lf 46732801155093) (lf 128655746220096) (lf 46732801155093) (lf 46732801155093)) (lf 32989107363860) (lf 114912858317001) (lf 8523735103)) (node (node (lf 10805813403) (lf 15704506474) (lf 10805813403) (lf 10805813403)) (lf 68723839311925) (lf 139103053766869) (lf 3178821)) (node (lf 55528894341157) (lf 9445602264933327044768) (lf 61029808136231) (lf 1089656))) (node (node (node (lf 1679505) (lf 10201579544) (lf 1679505) (lf 1679505)) (lf 15906349229) (lf 1679437) (lf 1974385)) (node (node (lf 1237015) (lf 14227783764) (lf 1237015) (lf 1237015)) (lf 1515687) (lf 50583239688212) (lf 3227907)) (node (lf 4228112407) (lf 139100906021021) (lf 69825498701903) (lf 3277149)) (node (lf 1368103) (lf 55531042054213) (lf 130307900137643) (lf 13422878792)))) (node (node (node (node (lf 1204357) (lf 10201735192) (lf 1204357) (lf 1204357)) (lf 128104447402149) (lf 47833655337027) (lf 68726792429645)) (node (node (lf 1695879) (lf 123157382692916) (lf 1695879) (lf 1695879)) (lf 1450033) (lf 8707854109071898132676) (lf 9445818464107210014928)) (node (node (lf 119309428007061) (lf 15302606948) (lf 119309428007061) (lf 119309428007061)) (lf 12416524441) (lf 123159866671256) (lf 3326223)) (node (lf 53330676293661) (lf 12953575611) (lf 123710025179345) (lf 10200743941))) (node (node (node (lf 1220741) (lf 1786001) (lf 1220741) (lf 1220741)) (lf 129204361732267) (lf 43985364615176) (lf 132507057823917)) (node (node (lf 14295127719955) (lf 128655343566906) (lf 14295127719955) (lf 14295127719955)) (lf 132503030833321) (lf 16040845519) (lf 8389369917)) (node (node (lf 120409073901723) (lf 131956697071716) (lf 120409073901723) (lf 120409073901723)) (lf 103366643761306) (lf 68725987057741) (lf 3309863)) (node (lf 11208532131) (lf 292766964886405152) (lf 6778552356) (lf 1785861))) (node (node (node (lf 110512261243017) (lf 1187966) (lf 110512261243017) (lf 110512261243017)) (lf 4094009381) (lf 113813212455107) (lf 69826438324327)) (node (node (lf 86321931657363) (lf 12885934144) (lf 86321931657363) (lf 86321931657363)) (lf 103916265447589) (lf 123709085556937) (lf 141304224686305)) (node (node (lf 10805813397) (lf 16912449656) (lf 10805813397) (lf 10805813397)) (lf 68723570810909) (lf 123709890928845) (lf 3211591)) (node (lf 125905424130211) (lf 5033730115) (lf 132506789388489) (lf 1089662))) (node (node (node (lf 1417373) (lf 116559507521576) (lf 1417373) (lf 1417373)) (lf 4228259887) (lf 6241787981) (lf 62129722499121)) (node (node (lf 10256524826167014998022) (lf 14227914836) (lf 10256524826167014998022) (lf 10256524826167014998022)) (lf 1515577) (lf 120960776315076) (lf 3350935)) (node (lf 10805829783) (lf 139101174472877) (lf 12913153249393488019486) (lf 3342687)) (node (lf 56628003266595) (lf 112713432342723) (lf 1071986469458493610) (lf 1785991)))) (node (node (node (node (lf 1335431) (lf 12080783412) (lf 1335431) (lf 1335431)) (lf 128104447385737) (lf 56630687899719) (lf 110016824868412175078228012)) (node (node (lf 927837191354318982) (lf 131953475846196) (lf 927837191354318982) (lf 927837191354318982)) (lf 35737416605737) (lf 7449747535) (lf 9445818464106941382832)) (node (node (lf 7969822190145161576584) (lf 1785976) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 106115288604825) (lf 122610379350171) (lf 3162391)) (node (lf 123705863954585) (lf 12953575583) (lf 141302345490593) (lf 12080021509))) (node (node (node (lf 188423) (lf 15302008932) (lf 188423) (lf 188423)) (lf 102816082649251) (lf 128107668906181) (lf 139104127590573)) (node (node (lf 84672462880915) (lf 12483280954) (lf 84672462880915) (lf 84672462880915)) (lf 8855234388183685070992) (lf 62127843434569) (lf 141304224522429)) (node (node (lf 1286173) (lf 15704342630) (lf 1286173) (lf 1286173)) (lf 35738222026797) (lf 12839492374438441811996) (lf 3211569)) (node (lf 1351717) (lf 141300197744801) (lf 130307766132901) (lf 15301910628))) (node (node (node (lf 368657) (lf 105563317338136) (lf 368657) (lf 368657)) (lf 11611234469) (lf 129206375243971) (lf 69826438291503)) (node (node (lf 117110136283283) (lf 123158724870216) (lf 117110136283283) (lf 117110136283283)) (lf 846777897163456660) (lf 8265082710607389065360) (lf 141304157569248)) (node (lf 14832345237) (lf 106115557187765) (lf 139103322218653) (lf 3244363)) (node (lf 99517413531813) (lf 13624729795) (lf 131957033566408) (lf 10201653272))) (node (node (node (lf 253969) (lf 11275124776) (lf 253969) (lf 253969)) (lf 7449600047) (lf 7315628109) (lf 62129655382064)) (node (node (lf 711652314142883974) (lf 138552693194836) (lf 711652314142883974) (lf 711652314142883974)) (lf 31339638497305) (lf 120960574849172) (lf 3326217)) (node (lf 12819095707) (lf 7084401006900703232156) (lf 123160269275294) (lf 3342701)) (node (lf 11745435815) (lf 125907840311491) (lf 62129722712165) (lf 835591)))) (node (node (node (node (lf 1597603) (lf 12886089792) (lf 1597603) (lf 1597603)) (lf 8560118005452542083208) (lf 98531217785703672605851654) (lf 132507057873069)) (node (node (lf 401425) (lf 105565599039546) (lf 401425) (lf 401425)) (lf 91880723694654925561987088) (lf 14027448523) (lf 1024059)) (node (node (lf 1270046982769180699) (lf 15033221216) (lf 1270046982769180699) (lf 1270046982769180699)) (lf 279256166205571098) (lf 122060556427418) (lf 3211553)) (node (lf 123708011454621) (lf 1581121) (lf 9445746397716005191840) (lf 12885426181))) (node (node (node (lf 1237127) (lf 15704662122) (lf 1237127) (lf 1237127)) (lf 837765199746654370) (lf 7969930299079227113608) (lf 1957999)) (node (node (lf 46731190509587) (lf 14631305280) (lf 46731190509587) (lf 46731190509587)) (lf 1482805) (lf 62128917192781) (lf 140754468700348)) (node (node (lf 4093878293) (lf 1032294) (lf 4093878293) (lf 4093878293)) (lf 33539064504349) (lf 123709890977997) (lf 3211583)) (node (lf 55528894275619) (lf 7121298999747529801888) (lf 129757943210148) (lf 15704563818))) (node (node (node (lf 630829) (lf 128653061865496) (lf 630829) (lf 630829)) (lf 12685025453) (lf 129207314800843) (lf 132507192090799)) (node (node (lf 117110136348821) (lf 131954818023496) (lf 117110136348821) (lf 117110136348821)) (lf 103366241058964) (lf 51132995510293) (lf 3162371)) (node (lf 2214846487) (lf 103916399665325) (lf 1826911) (lf 3260753)) (node (lf 6641602578041397330052) (lf 46734412128323) (lf 1925227) (lf 12482723847))) (node (node (node (lf 647199) (lf 138549740404776) (lf 647199) (lf 647199)) (lf 16040468655) (lf 14832738507) (lf 132507192074449)) (node (node (lf 252219172996694036) (lf 15301640278) (lf 252219172996694036) (lf 252219172996694036)) (lf 66524816023593) (lf 6308945942) (lf 3260685)) (node (lf 14966841503) (lf 35738356244527) (lf 53332690051105) (lf 3162491)) (node (lf 22542605918217) (lf 125908377215173) (lf 68726792478821) (lf 16107044871))))) (node (node (node (node (node (lf 548883) (lf 1032199) (lf 548883) (lf 548883)) (lf 252227970163589128) (lf 8412670172895966150788) (lf 62129722662957)) (node (node (lf 1695889) (lf 116560312827956) (lf 1695889) (lf 1695889)) (lf 16040452263) (lf 14832738501) (lf 141303419314385)) (node (node (lf 88520954912905) (lf 16912449622) (lf 88520954912905) (lf 88520954912905)) (lf 12416622745) (lf 119311307448473) (lf 3244303)) (node (lf 53330676293663) (lf 11732417495893935505438) (lf 53332622835744) (lf 1187845))) (node (node (node (lf 303109) (lf 704529) (lf 303109) (lf 303109)) (lf 10994520702001000833058) (lf 43985364631620) (lf 139104127639725)) (node (node (lf 1712273) (lf 123157785346106) (lf 1712273) (lf 1712273)) (lf 132503030849705) (lf 16040714443) (lf 2072701)) (node (node (lf 120409073885339) (lf 15033417824) (lf 120409073885339) (lf 120409073885339)) (lf 104466222637226) (lf 53332555767885) (lf 3162407)) (node (lf 1335331) (lf 292768064666533936) (lf 59930162274341) (lf 14228168788))) (node (node (node (lf 79790579942186610048679940) (lf 16912449553) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 3288703013) (lf 1486230763086635074) (lf 62129856897071)) (node (node (lf 46732801187861) (lf 131954281152576) (lf 46732801187861) (lf 46732801187861)) (lf 30789882642452) (lf 123709085573321) (lf 8523604031)) (node (node (lf 10537361557) (lf 16107110512) (lf 10537361557) (lf 10537361557)) (lf 68723839311917) (lf 121510733455517) (lf 3227973)) (node (lf 88253503491431971867082756) (lf 9445602263833815416992) (lf 7382818886) (lf 16912449541))) (node (node (node (lf 1286277) (lf 98967321215016) (lf 1286277) (lf 1286277)) (lf 8707709976289488486564) (lf 5167996997) (lf 62129856946257)) (node (node (lf 47830433718291) (lf 14631469140) (lf 47830433718291) (lf 47830433718291)) (lf 1564839) (lf 121510599237829) (lf 3252619)) (node (lf 6375596055) (lf 106115557138605) (lf 69825498701855) (lf 3342685)) (node (lf 25841275035683) (lf 55531042086981) (lf 131407411765419) (lf 14228185172)))) (node (node (node (node (lf 1335429) (lf 11274616849) (lf 1335429) (lf 1335429)) (lf 128104984289447) (lf 56629748359235) (lf 68726792429613)) (node (node (lf 1433759) (lf 125356405981236) (lf 1433759) (lf 1433759)) (lf 35737416622121) (lf 1695823) (lf 9445818464107210014896)) (node (node (lf 6789122479188201341064) (lf 1785958) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 106115288703145) (lf 119311240331416) (lf 3178773)) (node (lf 53330676293657) (lf 106115691405487) (lf 141302345490649) (lf 10201636888))) (node (node (node (lf 1351813) (lf 15033171985) (lf 1351813) (lf 1351813)) (lf 102815948431523) (lf 128106595147973) (lf 139104396091597)) (node (node (lf 10134659219) (lf 131953878499386) (lf 10134659219) (lf 10134659219)) (lf 132504104607917) (lf 8781650092566125297862) (lf 68726725247036)) (node (node (lf 120409073868947) (lf 15301804132) (lf 120409073868947) (lf 120409073868947)) (lf 104466155389082) (lf 68725987057693) (lf 3162411)) (node (lf 11476967587) (lf 141300197744829) (lf 59380406452260) (lf 1785989))) (node (node (node (lf 7379382255801213173892) (lf 92369177608216) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 7315234853) (lf 120410416455883) (lf 61030076833871)) (node (node (lf 99516071190675) (lf 116561655005256) (lf 99516071190675) (lf 99516071190675)) (lf 103916265447573) (lf 132505178579145) (lf 141304224686273)) (node (node (lf 12684894365) (lf 1032312) (lf 12684894365) (lf 12684894365)) (lf 95507501207548606221221916) (lf 139103322218709) (lf 3227975)) (node (lf 99517413499043) (lf 40686628405315) (lf 132506789388457) (lf 1187847))) (node (node (node (lf 1679517) (lf 11274993704) (lf 1679517) (lf 1679517)) (lf 7449485359) (lf 7315529805) (lf 62129789829200)) (node (node (lf 10268893331) (lf 128657088397396) (lf 10268893331) (lf 10268893331)) (lf 35737953542185) (lf 990910679573102740) (lf 3178761)) (node (lf 12819112095) (lf 139101174472861) (lf 12913288357932668928030) (lf 3178861)) (node (lf 10846892702916925472774) (lf 117111478853827) (lf 129758144315562) (lf 15033491552)))) (node (node (node (node (lf 1597575) (lf 12482723857) (lf 1597575) (lf 1597575)) (lf 128105521225897) (lf 56630687883331) (lf 132507057873125)) (node (node (lf 1187857) (lf 12080578612) (lf 1187857) (lf 1187857)) (lf 62125695672361) (lf 6375989319) (lf 9445818463007429755056)) (node (node (lf 7969822190145161560200) (lf 16913219708) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 864792845361676440) (lf 121510733373595) (lf 3227927)) (node (lf 123708011454623) (lf 12819325103) (lf 141302345441489) (lf 12080685108))) (node (node (node (lf 319495) (lf 835601) (lf 319495) (lf 319495)) (lf 129204361715875) (lf 128106595131529) (lf 8855504637150434525356)) (node (node (lf 1220629) (lf 109964048269376) (lf 1220629) (lf 1220629)) (lf 8855301943827497320592) (lf 62128917192783) (lf 139104127525053)) (node (node (lf 2214830101) (lf 16107044966) (lf 2214830101) (lf 2214830101)) (lf 35738222026781) (lf 12839492374438441746460) (lf 3309873)) (node (lf 29139809902627) (lf 141300197728441) (lf 128108474179749) (lf 835589))) (node (node (node (lf 630801) (lf 14630977560) (lf 630801) (lf 630801)) (lf 12684992683) (lf 129207314784459) (lf 110621361578709332567638062)) (node (node (lf 99516339658901) (lf 125357748158536) (lf 99516339658901) (lf 99516339658901)) (lf 103366442524836) (lf 8855446076609906966672) (lf 141304157569216)) (node (lf 14832607389) (lf 106115557187757) (lf 139103053717709) (lf 3178833)) (node (lf 125905692598437) (lf 111063963566275) (lf 131957033566376) (lf 11274616839))) (node (node (node (lf 385041) (lf 128654135607336) (lf 385041) (lf 385041)) (lf 11879702699) (lf 3984911095072614334532) (lf 141303419363565)) (node (node (lf 1253401) (lf 14228111444) (lf 1253401) (lf 1253401)) (lf 66524279119913) (lf 990910679573102740) (lf 3178765)) (node (lf 14966579355) (lf 9298023808194401632412) (lf 122610177917086) (lf 3285391)) (node (lf 11745419427) (lf 125908377182403) (lf 68727060930667) (lf 1106022)))) (node (node (node (node (lf 873787397950718084) (lf 13422362641) (lf 873787397950718084) (lf 873787397950718084)) (lf 8560118009301034123400) (lf 113812943986883) (lf 139104127639781)) (node (node (lf 663569) (lf 109963645616186) (lf 663569) (lf 663569)) (lf 91882494582086001678942224) (lf 14966989007) (lf 1040491)) (node (node (lf 87421711769747) (lf 128657893703776) (lf 87421711769747) (lf 87421711769747)) (lf 105016045559979) (lf 999920078253801626) (lf 3277089)) (node (lf 123708011454617) (lf 35738356260913) (lf 9445746397716005126304) (lf 12885991488))) (node (node (node (lf 1368199) (lf 16107044881) (lf 1368199) (lf 1368199)) (lf 1053937981860438178) (lf 8560226109437932765320) (lf 62129856929895)) (node (node (lf 46732801122323) (lf 123158187999296) (lf 46732801122323) (lf 46732801122323)) (lf 31339638464533) (lf 62128917192777) (lf 139104060407996)) (node (node (lf 6241361941) (lf 131957099724906) (lf 6241361941) (lf 6241361941)) (lf 68723570860085) (lf 139103322218715) (lf 3277119)) (node (lf 29140078370853) (lf 9445602264933595545776) (lf 127558718357668) (lf 16107044869))) (node (node (node (lf 9887797121271134814212) (lf 131951596797976) (lf 9887797121271134814212) (lf 9887797121271134814212)) (lf 15906250925) (lf 129207314768067) (lf 131957436268750)) (node (node (lf 6641530511650192507012) (lf 13422755912) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 846777897163456660) (lf 6174711876) (lf 3187075)) (node (lf 4228128799) (lf 103916399665309) (lf 53332690001999) (lf 3342673)) (node (lf 8412490009117514285188) (lf 55531042021443) (lf 61030211084363) (lf 12483354682))) (node (node (node (lf 647215) (lf 11275321384) (lf 647215) (lf 647215)) (lf 11745452199) (lf 15906480331) (lf 132507192074417)) (node (node (lf 252215324504653832) (lf 835670) (lf 252215324504653832) (lf 252215324504653832)) (lf 66524816023577) (lf 5839044630) (lf 3293453)) (node (lf 1318945) (lf 35738356244511) (lf 53332689952801) (lf 3187075)) (node (lf 26940786663433) (lf 125908377247941) (lf 59930565189709) (lf 16107233392))))))
set_option maxRecDepth 524288 in
private def p2176902 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x118a388c02d02a6274a37cc02d006213d2112c839105220b42a288250a7e20c43e780970a4a2a6428680f7044a13842e389a70b9613fc27d82730156158c36ec08101da1c243bb8718844b20a4205882d0a8a14fc29288311532142c2868835104a029c0508a5f103a137c1ec83e7087e138442680b7106a105c20c80f7014602842b084fd0b02160c07280ab030e06340878225061a175a112c4230f9e025c3c386650ba6130c40887570eb21dfc3c086dd0e061be4388800b0102017c06481e9037a08940d54a5f905a1514414853f0a4a20c454c850d104a028c050884d0ac213f407284e1016e297a54cc825109a158426f83d914fe13ea54bc1b50b552a5630385aa952707942e54a91853619d253fc0a70142102c20a8a7e951f0c241e34a8d8c7e20f2545c4bf031e1622544c0a701421f4c0438443088a0fbc2104a87882a12fc2134a858bea16aa383c70701012a0e20a84fe934b0bfc17c881d134a2052540c0e5021d294e00d812f14a529fe21e882094fb0f642d44a7b8c0616a253cc6630bd129de31f85c694eb0cc42f986ba94b3102c52c4a73816e0f642794a71838616aa537c1c30b5929b62f985a894d703141634a69897e1602533c6431071269605280a3134929960438083109a15d42bb8a638a7e298634c884894bf0c2c0874a5d831e160a52dc29b0ce1296631e85c694af0cc435f4a558a7e1af2529c4630a45294632685c6949f12fc3374a4d897e19d2525c64d0b91292618183c6948f0f8c2d446e980be1bf437487650a71291636686b8948702dc520c30705b528fe29286be947b0f6427a4a3b8be61afa2ffc5ff14730f9c2d44a37816e0b6a51ac5f50b511b863c086e08e0b1c14040496b80be25ac3934a33849a091c1d64a31858a0504270472b907a1a7c42646e781021c1c373872b03dd28be2a2882c945b03041624a2b818a138a514c1e50b91289e29f882c944b0bcc19982c28def1bdc02f4a23871a0ef24b9c3d9087d1b7e36f89729443105427d4a1f818a138250ec0c50589286e1f285a88ea31dfc3a84a1987a611ec20349bb8d9e285c4d9862f1375285e35e86bb0ab2274a4f0c4d113c126ce1b789b29427284c50ac5530c661ae2509c9bd0d721aec2aa89b2942325f42304639891601cc2aa8638941f121c2004a0b890e101a503ca070c6618d45054a0d940e18c43178a0b930a01cc504c36f0d79281e35c86bb06da2612502c2f5008a040a4c2c54b1309280e18a819f022928061b582d893ff0ac41df49fd93821e924fdc26100e527362a486be936b05fc08a45af8f0e008407b87c30b5e0bb417c82ff0f2a1e743e589cd0d421a6434f87990f8e1eb43dd8361024e04bc16c896513ea03822d7c7cb004e009435086990d3e1e643e387ad0f7626d4014802706c227043d285450d7e17cc30f85af0f6527e604083870e7f1c243bb873e92f725ec3b049f7882a171a4fac5450d7d1da63bf876893e70d5416b470d861e0ac41de46ed81021bb438649f1897e161a4f7c12f0a4527b64d787b293d70e341e049e986c21afa4f3c62b00e527961b586bc93c70ff42dd49e18c561a5a4e9c62f13a5277e20a89dd8c86171a4edc4150b95276632185c893af0a1404a49d58816171a4e9c63100e527462a689cf87f213b238dc77f0e3527364e7838d1399273e4e787c70d321f2a4e7c9bf139b1e6435087ca9397180c2d549c985620f124e3c3610651271616985c093870d1416549c18052009427149bf86b60ca24dec63500e526ee2ab86b89373117c29149b78a7614724dac2c70f2926ce1b680729363153c27649af8052009c2d649ad8ef61caa4d5c027004a0b1a4d4c61f0d75269e20c84fb0936171a3a7c77b0e9d2696181836b078d268e19f82c29343121c039499f87ca16b24bec47d12f926762df85bd091218b4039499b847617c24ccc0b7132f06d416e499588be08ec00f499388fe14824bec47f0d7125a64be8969123d257e4af800a930f02dc270497d92fa249a4bfc1b50b8125f64c98925130e25f411c823b046620c43f787b112fe242c22f845d08ae007c04a8073025e152c4c849938d32249a4c8c32902fa14724c7c12f0a3926361c8832893170f9426f498792fa08e411988310fde1ec44c389270d322494485812d024e02544b280730bd21524256851a9313122c2f4498792fa08cc48588310f6214844938699124a261c2a5807292db002c0e2896c930f152429049858a9201ca4bec97d124d260e1b2896492fb25f441887b10d3224944c1832d12ff1a64492836512fd260e2f7896506ca0cb24bec8310f6225f40a489270d3225fc49289650bdd26062f585f104ca11fc039497d92fa1ec43f78831064e05d44c085eb0be211fc4c1801f1216049c22e8073012a098c14281b29307117c485498182ea20c43f787b10512025425389270bde1a64492890b024e25924bfc8310f621a64492890b06c6115c039497d825e242a4bdc7810e391c16382897980be1b8e37186f892ef18fc2e449758dbe02fc4b9c6dd001525c622f85ee92df002c4b6c05f0dba25ae3bf86f692d31a7c49349678e061dfc3ab49658c4e1894039496386aa0ca24b0c41f08b20f5a4afc0810dc21e04382495d8e0a02024adc3d30bd12566186811492af036c279495583b216fa4a9c02d0162051c098808300e5) (ReplayFast.packedGroup 6 0x12942f887ef04792c5e25484a507ad2c56254842096272c3c2fec9450bfa24ca588c17702612c3e2d48932961b17f42d44afd95fa24fc2fe892c9617023c2ba4b09805e00b416d4b07811a02242ba4b058cf61a042f44b038d3a1a6445a4b0182f603d257fc3f90879013e050804e95fb17dc301892a95f713cc0aa84ec900329942a1880095f31a744524ac784a617aa509c03d007e0baa4dfc06f026120262f588058b821fae0d787ea9003144c2a387ef00e51ffe16d82d904c2077a3fdc2ef0fef070c16147f388be0f5a3f7c5e904b217c23f6c18f05f60eb23f5c25503b91f9e0e085aa8fcb1b44509401f8f82007a3f1c7ab0fc91f7e3d387e28fb71e7c3ef47c98f921f6a3ecc7b10fb11f563e287d48fa71f343e947d18f7a1f423c1c7a30f051e063cb87808eff1e3c3bf477d8f721df23bdc7b50ef51dde3c987768ee31e6c3b8476b8f5e1daa3c5c38d137d1d863c587608e871e243a1403b805600ea04ac02f158d014613b8af8809f00ac028404b8056013a011c0990045011e04c80468067026402540238066008a023c033008d012e019804a802f005c04a4015802a0252009c0130129007e3ff801e8fcb1fac00f47e38fce007a3efc7e3003d1f6e402801e8fb31fbc00f47d59002007a3e9c809003d1f463fd801e8f071f9400f47818fb6007a3bfc7d5003d1df63fb801e8ef71fcc00f47778fb2007a3b8c7df003d1dae3f6801e8ec31f4c00f47438fa2007a045c08b003d0226044801e8083010400f403f807e007a01dc03b003d0236046801e807b00f400f405f8e86017a005c74300151bd63a186f481031dac04046fd8eee1bf2375c7770dd51d763bb875c8dcb1dec37247258ef61c9238bc77b0e2d1c4e3bd87128de71dec37947538f021dc2398c7810ec11cbe3c087528e4f1e0439847238f021c8a352c77f0d491c563bf872e8e171dfc39347098efe1c52352c77d0d491c063c186a481031c2c04046fd8e12020202fc70100bd1bee37d805e8dd71bf402f400b8dd6002a372c6e500150e263218388941b1b3c50644c18c7e27da14fc09d053d064604d81908327026c0c940cb804a032a14ec09d0539071e01381c681db00d407641ef806e07ba20dc0390835107601c841c87d700a41f543e980520fa2024c09f0981008e0118048808f008c02344c3813e130a025c0230095032601280c8958f09545634af9814a2be2507c031141d282e0188a0a88430104210440580621012028c03b00a1136605384d889ab029c26a44d7814e135a06fc02d01bd038601680e081c700b407142b5814a0ad2159c0a505650ae605282b88577029415d41a181460682027c03b009d068e05181a281eb00f407a44018062100215bc0a5056d078e01781e2834b028c0d241f9807e07e2203c031080d100e0188402881300c420441e1805e07820efc02f03bd077601781dc932b028c4ca4ac9805a2b2238cc47b0e3128660188a1895f3094c15b4af7831e0bc41d44af588ba146a579c45d0bdd2bc6256849f0d291a3e34784a10d2d04161c6810495df01342214aed88ba12ba575c55d0b352ba6026811695cf17942904ae587e20f5a571c3fb0b852b860bb832895bf186c30e807295bb17cc3384adb92ca1aea56cc233064d1c0e381808095af096411f4ad5890e1702569c4b10b0d2b46060834d05892b3e51f85888dff017c3b586fe8e7f1cfc04046e18dc2002a371c29d00be1b8c39a4acd80be0fa437d87478ef61d1a565c5f511dd2b26058814701c52b1e0d781e0958701340874abf84aa0c9a1c4c6450c8e020439f838892cf130c4b38080957308ec1934ab786622ab60da82c293c30a340f2821893b7102c561499582d605140d1421b94520baa082c309020a0bac0f288e511da086c4ed88ce843723b4184810505d6079447b88e5104a1e9c4ec85c911e218f432682b10ba62af447788e9156a15841198ab702fe161c25886950d220eec30d8329028a01ca082c2e9061220943d38ac70436265447882b10b9e0f141df821f02da053c1ab810500e627840d1421b958e0ba4072830911ee239447687e7104a1e9c4ca88f105620f141df816d029e0d541ab80730436233c556855d0ac223a447384d1033e14f428785988437174c10f821b009a078400c80f4932b23b418488f711ca190c4ca8abf13ee233a4cac64311ca1f9c3d38ab90aba239c5648173132a26fc477869b11e92b263f380f5159202cc4df88f4957f2b1c18488f711ca23b43d380ef009a2ae42b088e9033e14241e08abf022d2b1e47b8ac711e21b3c5624ac98fce2094564869b11dd2b2607a80b3065e148c11c845d01292b1e47b88ed0c860c244728ab90ac223a43688ac58d3223d2561c4b108792b0633881b5051a086255fc35506b2038a55ec6d309a61a524cac12d01e60cbc4ca852295770fec2dd4ab98b9213f40f280e505d52ade41287a7077a0d64039861b0bd2115c4734ab5865e0c9c0a4898093cf18b44f34ab3853a020438187328e971dfc3a54ab180de01b431b4aaf8a3a146c132814912fa01ca556c4150a012aae2ac855700e52aa62a9855500e52a9e2af8587154b124427d4aa380de01c41ba4aa182fa0e6a54fc4bf0c7e17dc3374a9d85b60b5c0a980e0953707342de49d7807e275a54cc7ed0129297e12e83748e071dfc381471987a6)) (q (ReplayFast.packedGroup 6 0x2cf44a2861f17aa0cc44d9846508ae1bfc2f785e90a3e1dcc111863d0232185418e8169170d0bd6350894f06760bd43678629119a28940da897f0d462cf44a285490e1d25fe36788cd144a06d431483190d461afc4a28aa30e1f17042de867b0b9a256c20042f58db60e744a5892710fe253c47b82f510ca2f445b382f7109a212c3e587cd121213f40728b330a4a1a8c4a2861f17aa0cc44d983b7058626d40da88e307f6170217ac2f50662287c2928bd514791ba6350887f129e0bdc4a8833b12fe1b3c46683330fee24cc374855d0d9e233419982f7058a02dc51281b50c52213449387cd1656151428d851d09ea1afc23d814900e6095c3878a3d8d462512387c6cf119a21343e689810cf62d3a374c6a1124e21fc4a78951067625fc36788cd0dd2246419982f710ca136c40387cb124e242451282c5036e02dc5dd8c0d0a0e238c5a880cb147a1c3a5a8c18d027e160a51ec6df081b103427d46e985ee0ccc3fb893314ba2d9c162833d016e1ba24bfc6a112a221fc4a7897f16a224cc5f28a3c96a31a844a7887f12960cec36d8b5110ca2fa45954b518d42252c5a88be58a8a24625a8c6a1124e21fc5f280f70aba13d45eb851d123125fe350894f10fe0bdc19d86db12a225fc5a886a110ca21fc4a5891917d30bdc42687cd17de2fa44844bef8a8a0cc44d982c507fe02dc27a4be98a8a21343e68bd50d7e2514319863500e60364606850711c6130449e497f8d4221fc4a782f712a225fc5a8c93303860b1c05b8b51123128f617b81c3058e02dc51e497f8d42249c4a7887f05ee252c4a8833b17ca2fa419886b312fe0b0a5f4c6a110fe252c4a782f7067a2d9c493895109b6212c3e589190a8a2f5435f89450be62fbc0c28be90b052fbe43f884b100e1f2c4938b870c7e24f25f2c3d907fa2fbc4714b518a8a28f651e8be48dd3149426d884b0f961ba4238846d09ea2ddc5a84c0d8a8a13c25edcbdb0325302e23d852085eb0bd450e44f387fa13ca604c09d0ce52c9604f8b24980f183c4bc4c05822604540a681a49807102c27d4c01897e190c3374bff897e19ca5a9c33316a52ff620583d6947728ec3384bfb8946118a5efcbdf0a352fe630b85ba97ef17043f585ee97eb1fac2de4bf38a562fc606384e0936b108c25f804f0a1626d42c34bef897e2dda599c5830b0205740c884bd16652fb61c08beb86662bda5f4c587097a1ba25f3c3fd0a212f9617b87f716da2f8e1988a3a97c301142144bdf82ee14825eec19117b71bf438f4bd98b0e11b42c14bd7828e02c406f4bd58c3e1afa516c61f0b810cf619e8a2c97a7251c321893897a30bdc5bf4b61964a2d825e7c60f0fcd2f362838bb4979715844444bc9831e0ea25e3c8150026005c00a8780978b2d7c2e44bc382ca057c0804bc182d2157c4ae45338a661bac3b24bbf802a1dda5dec0150fa92d265a480ca977702ac27e44b38966161a5dcc3fd0b852ede216881e976b0ff42764bb387ee13b219dc33b06322c0a5d8c49909f50cee19d8baf8d42226a5d6c3e70e092eae44a864311212ea60618102974f1af435d8635130902f6381895d16d2138426f83e707be1bdc05e86e0974b158427e433b86761a84493433b86762e8e350895097432da450f4b47836208f219dcb47167a1a84351887f128a0cec43282f5018a0b141638331038626a4499433b8d420cec4a74b9f818e02fc37b86fb0dbe2e7637981e91737008c102433b8d421a8c4a2887f067623343fd8a25126606d430f86b90b822e6629283d909bd0cee350887f05ee0cec5bf80f7109a212c3e587cd0d46281c49981c30fee16ac4cf85ad058e0cc41f384dd00be1bec3ba86f30c26008c104828d0cda0c2c2c4817f078d2e5e04c809d04112e56137827304052e4e381895d0dee2da41f384e497231c0c383895d0dee2da41ee86e5171f02fc27043dd87ba137a5c6c4df17170f642e04b898c86230a5c3c6710cde0a445924b85846217aa5c1c3331703061c1d44b7f867a2df606382c4968f2cf435086a310fe254447b89450a8a1af435c8b470662187c17787f712652dee00b8013007d2de631185c096ef01142164b758c0a12f43374b738ac223925b8c61f16df1a7c41e4b6d838616c2557c6bd155e1ae25a0cb3b0a92152c5a04b6b894a1c625b4c52b0a4e25e25b3c2f706752d6e2938b5a96cb184c02f877496c720dc3fa870494e716b453982c696c306442c44b5f83d607a44af4b5d8e061d125adc4b90b012d66314868c96af0a6c1d3433b867606fe0df82c29423187c5088aab0d712d5614d8672942318d435d826104ae17042f585ef07ee129c5084b5385360bbc1d34b5187fa238a5a7c5bd0b7e17cc31483fd12962d364718b4b853629325a4c7130df52d1e3e6884d128a2d0c4664b45813e026c2c34b43967615642ab8b4192ca26cc35d4a99905a2a6259fc3eb00161d2259ec6a112312cee35c86bd06de259259cc7170e0d2cde2f986b8966b0644599c6eb0e3d2cc629383e709bd2cbe59782fd05e6219a597c86b05ee220a3fdc3330ff52cb635088a496572464485856111f12ca611685ec893f127c2548442964f08ec55a4b25897a12dc3824431886210d43484b2381ba0da416c4b218602011410449e793ce01cc1ff85c0963f0a0c14381b2963b08ec56f85ea96372b7c2f44b198126) (ReplayFast.packedGroup 6 0x1e8c3be83e50b52267c12781bd09c602fc06280c7081e11bc23a83dd085a1b7c3778046881f1e243c2802112f21bdc37886df008e103c2144c378f7a1ed4008800f001a070c540877d0b5a0f9c5cfc3df0f7a1ed40e187890f0a008416381bf018a2e7a540c7bd0f6a070c4cf49ff8f7a19942eb86650022003c00687bd00d200c4015802f0efa17544ff8cdd01ca0ba410c828d056e1f343d58093011e190c5d2842101ea19cc3d884b10a1210f24ffc011001a003c332877d00d200ac0178cd319b608623c7c02d0056158450f8ba50b0631cc3c7479b802200340078ca71501111e008800f001a0bb43ea8b090f02111c179879e888f0044007800d0efa0044007800d088e1f7c3ea82ed16121e0417c878f05ee1e4c015802f0f36141c4ff87a30f560ac4549c415152608623cdc00d0022003c22387df0faa0bb4584878105ee1e4c17c878f0f361ec4016802b022e30dc0bf87ab0a4a337c2c149ff8f7a00ac01785070f4617543d584150f8b2a4c10e479b8a0a32a2223c4470f891e5e29484de888f0bb4016802f19b2111c3d882ed005a0044007800d005e1e6c16a878105ee1e4c4ff838d0f2d27fe008800f001a2a04008800d001e1df44ff801f19ba31bc3d58cdf8ac21f3266ec2eb19b707944ec87cc8f370044007800d195a1f241ad87978f361a843e6444789b60bb40168011001e0034017877d0f2e1f6c223877f05f2143a3cbc2ed005a00bc3cb4cd98f3e1e5e179850f85b61e5a223c4470a12143a66bc51b19ab12b42f44cd384f60ada668c33105852a0665687c88a1f1e8c016802b0f56143c2858415033e2a0427f4ccf860a0b6a666c72903dd30561388c14999706a4161496b92d607ba60ac26b074d1ef6008800d001e32b43e48c150f7a1a7c3e64cc98b12124c2614cc786c20b72662c7890f0a00842e585c9093225744bc8cc387ce16a4660c47509bd32fe14d8bfe837f0d040df4cbd86820b0c65dc247074d02b605f80ac99730d0c0c683a8996f08e41974cb584fe17aa659c23f06592df61a18b7c882315a420884fa99631bac3b28536995f0d1450e4b37966e16a2656c6990f9932ae30186ae99530c542234ca78022003c006876b194b00c40168ca38a8a13d2650c0c50f12008450f84e3028211c464fc35118771bac39c49ff8d9e27fa223c02d005630ea1e6c3cd088d32763a7841c869f1bac39c834e99370d6c1934c998a4a146c3b54c9784fa0ad25c1c37f170531be0728c6e992b0be450e4c938c9215a43654139875604e41d34c9188d611b426f4c8f99160ea4646c13b026e1382645c141191304f42704c878ce60e8c2c44c858da21af2641c1c519030d041614c7f847217aa63ec011001e003429285290df21f7a63dc4dd058d31e616385a709c931de0c5858882bf057c3824c71805600bc6384c7582fa05dc1954c7381ca05fc0874c7185620882637c4fd0f5509e6034802b005e08741108279056d31b614d86430ce131ae350879a98d32e3c0e281bd18cf031c632c3e707be25ba631c4a50a410d1e30783470d5d31860e285aa98bf188c310807298bb036c16c495f882e10644af4c5b86e20dcc03949a18d761ae41b88373134127ee35d86b90b7a055c4fd4c5986c60d94555807309121ae262bc1270a4131561e8842098a709641964c518652095c1974c4f82d6166a56bc329065a0a0456b4c4d83b216f2625c171034131264b488a6988f20c400a80130fb125b60de896c988b125c0b4895c988702e41624c418ba201342204c3f8b6a16dc2464c3d802a005c01e4c3b833e045a61cc2f70fed30de016803109ed20b61ec84ec8f5f14fc41687ae976f027c04c8bb68f5f1ebc5544c35815e037a619c0b7058930c61578692985f1b3435e4c2d8a9e14ec48b4c2b8c863022614c0bf0dc911de25d847697cb02fc5f24c278bb616f2612c26506e9308e21783d10805308629d84f0983f155435e4c1d83862a1260bc75700912cee59d8555182d306e1ec80b709c528160628a049813027c60449bd8c6626f260ccb97038620ca60ac61f005e00c42e04a65982a028c0538a650b45305e59d8adb06da2aa260ac0a3014e1682609c039006a13fa608c049181f017c3af4975858e25d437b4b6d87ce18145b64bf585ee0bbc4644bef8a0614ec5da4b899712231a5f4c5cd13c52f9607684fc97a3149452b4bcb85f6063c1d54baf8c0e19c25c6c1e90b912e1e5fa85ea96c313b45a7c3d315ab11ec20146e983ce2eba336c51d0afb2f5c27a433b911a0c6e5e5889a83cf1a740f34223882a109a0f3c6a112a221fc42588070f96249c19d894f05ee1ba447b8b6717a2088c49981c30fee1fec163831b119a031405f899f0b5616b4367847307be13744a586fb0dd61bcc372871f004606ac10481e70cda2d8417ac58102c21622111c6a112a2249c43f894f0dd223dc5b382f706760bd411186cf119a0ccc512857d169d1c3e56a870e969f23dc0da8629171915f642588070f9615f45b483a906fa2f0448442238d42254437482f50b4a249c43f894f11ee2f445b3884d1096201c3e587cd06761b6c4a582230a4a1ac43518b3d09be25144c283d916f21fac2f5863d12fe1bfc3b98615170e26d62b1890892ff12f4239866e863b06d45c5422390fe252c2ae85a517a22d9c4a8884d1096201c3e587cd0d46))) (q (q (ReplayFast.packedGroup 6 0x34509408d801a023201fc00d007d01060068040933b00345554985801a2aa24c1c00d156926060068ade92df003454e496d801a285a31cc00d0c71259600689d28fef00344dd47e5801a281a3e6c00d0fc91f1600689b28f83003450647bd801a26123dcc00d133901ce00680728f6b00344c047b1801a25923d5c00d13051e9e062818f0062040c5d086f100651e8e0ab814b06551e7e63484e08f37100c27a479388fe118a3c7c50701bd1e2628381108f0b11ec230475b85fe2f2239fc14902611cc612182668e5f153c5224685871a1a1237cc25504791aa60a683c28cf3186400f87d30cf2190c3be46798cf21f4a342c6a10ee1088e00682228cf300343b086a10ee20d842ef861f0c4e259433c86cb0aba1dac093832d0bca261428f4679801a0d8401f803d06f6271c0a382eb05ba0c140ef45df8d3e1f42234c56b070a1b2a224c5610b01111e1a286ae86970f9c1ef896c83fb08140fe828f06950f3e27f849709f907f62d587e703f90d2e5af895d0406092c4bc428f83d62e542e4427981d213f40b080fc84471b4459d42078b5607040dc82070cea080408180ff0276039c4b74207840e04ec07e810301ce080437286710eb60082103c05f0df61d7c372804901ce124427f4205838207f60dc896e83070be450e86ad05f2031427183e7143a0b1c64581c5196101ae0de82c680cf0c24175402b8b2610f2006c00d0f71008624a804880230d2c161400f8cf2167a006c00d0022003c033802b060a1e04035879f061a1dfc3cd87a70f7a1ed422381fb018a00c45be8caf09c2138c3de87b50f1200841f383e512f21bac37887650066040c0c7853680630d040e282ca805b2b4c21e402b8f560044007800d0eee01ac3cf87bd0f6a00c401581830f6200b426d81fd0efe14340c786f90f06081427d89db0b0d08163d5818319be1ec2016c00d0022003c3ef81830f621eac3bb806b0f3e019c22387bd0f6a1dac65287c9005a0c1c3c0802f83860d14161402d8022003c00687770f3e019c22387890f0a00b4017877f062e063c63e858905ba297434e8493066215842b187ed07520a3c39f838a83070044007800d03061daa0fec7bd0f6a0044007800d0eee01ac3cf8067088e07f20c1c7bd0f6a0044007800d0eee01ac3cf8067088e1aa43d3818303fb0c1c3c08a71038616b44cf868483071eac3de87b50af20044007800d0eee01ac3cf84470efe269c1e781830b9218f40fe80e908d209e40dc85ab040a080c2f980f9051a0a6c10384e10f8214c411186930d9a1f220fec7bd0f6a111c035879f0022003c00687770af21dfc0c182950f5617241e789a709fa07f42248189198a11a632a87cc852b0a540e0820288931eac3de87b50022003c006877700d61e7c22387890f0a008407e8101018602ec10383ab040609d40dc895e840f1ef43da87890f0a008414a828f04022eb42d641fd8ad61f320c1c3cf0f560044007800d0eee269c035879f088e07ac0f4827909fa07f40c18169020207fc1d541fd83d607a413c87bd0f6a1e243c2802112ba257c39880bb09c2138c10380fd07ce07f40c48537180e16aa13cc7890f0a008413c43cf8f561ef43da8011001e00343bb89a70f121e1401084ff0b96171c07480e703d62d7c4ae83df079e1cbc2d484690bbe1122103c7bd0f6a138c1ef87890f0a008407f810301d2039c0c48b5f040a081c0e0828f19891be620a83e517c11aa629d86f88d0b11cc5cf43dd83860b1a035c06b0f9909e607480e712bd01ae3de87b50022003c0068067073a0c0c3c0830b0efe0c243bb81c314e2111c008800f001a1a6435082c30f921dac1288ca100d5019e03387cd04f20e3463542798022003400787cd00ce09e434283dd0f811a1613c8011001a003c3be87ab0f9a019c34c8cdd0f920394342427980220034007877d16121e043d587cd00ce111c015802f195a1f24354879304f2007c4ec864319ba0794072821909fa0a343b585610ce21ec42f9850e8d531ef43da81c314e217cc66886ba84f300ac017827905622a4c3d146858da22e943d843dd8d9e0b5634c87c884f3174c638406980d207e2035cca50fbd01a61438cb480cf0044007800d0f3e0f74033801f04f21ddc018802b0022003c00687cd0f561df432189dd082a2d542058783096210fa033c06900ce01ac584837505a901ae03582d5801e0034008802f005a0b543c083dd0f361e9c018802b0f561df434287b104461aa43c1843f088a108458a850909461dfc64c8a1e8d531e6c3d38011001e00343be87ab07ba00ac0178a81082a1f143c9468b83ca0872111c7bd0f6a12c426987a307ca088a342c79b0f4e0044007800d0f561df43e6802f005a0b543c083dd006200ac34c85610f1e1f2427d8a210a4a102c3c186bd0d7e1a1421f406b87ba0044007800d00d2019c018802b005e0cc458487cd0f561df43c083790d5218f432687d10c3217ac2f4831f047201ac36687b10ac22e9427d8a2101ca102c3c182eb087e07e4345822080d7003c006801116121e041ee879b0f4e01ac35c868d0a4a12743c784610a7e1ec2354c7bd0f6a111c008800f001a0f74015802f0b92079410e87f70eed143e29f86b887bb00b401783dd0a1d103e35484de87bb111c008800f001a1ef43da879b0f4e1e7c3c2802113fe1f0461b87930ba6) (ReplayFast.packedGroup 6 0x89427d883d0a3a146c097845f0ec22ce40d38327186e20e41988bc712be0bcc05582c497b7060c41886cb0ac220a25d8c6070ded2dc630c86be83c3088410f81ad03c12ce604180611672006411d8130967302140318761025e08f2557c183014e029434a86910c321b6253fc6190d71299e05180a100c2299608b8115015e038a513c293155d269630582990ce10326064819302c22eea4a9c0a3014229fc27084ff016e0394088476d8dda1db42b7481581d215ac27e479b89362ec20c1c1830ec721243aac6991099112e249849b0cdd060e41480a3144e029c22588450d9a299c2ae859b010a020c031808700ca2a645f288350e56060c41285050a3a140c28d845f08061e6c27a85f30d6617945eb8953186e0b8c103ca9705ad060e22588450d9a299c0418085010e213442085690ad61b4440e8579030631bc19886a110320d845e382f3040e03dc3638b38840f21140438085010621340c18c6f0d4220641b08bc7066232544064183840e112c42280a3144e029c3668a670aba166c2bc8083010a021c54c8be5106a17cc35987630a12203404b87870b5606d43aa82d703061382103c44b108a1b340418085010e2a645f288350be616ac22588450da220740518a27014e1b34533855d0b3615e44208083010a021c54c8be5106a17cc35987630a12203417f84230f9e025c3c381b50eaa138c27083e707be081c40883050307060c5e34755816e03143aa4763943620823aac2dd102914d622f851a889729946538845109a112c4d2880d0a12141441088250be6286c5b88834889714d422588288a6b21345b88ca68897289c35e884d0896205423bc36117b5112e41a80a70146289c2cf86bd0662213465385f30aba29942bc8cad104a1414281880d104216ac621840d0be61a9c3e787870e5606f40e285dd0c321b9442087550822112c1628763104a025c3c380b7018213d437d853507b211da656c0a70146289c2cf855d14ca13f435e8331194e17cc50d87cf012e1e1c4108509101a039c0628a1f09c60b2c03583df0696070c370813b0de200cc0814ca7944e1ae2637ca270d7d1e6e0518a27014e166c032850318de1e6a5f2ca2714ce1574426851d16de187c5ea884d010a021c35088190646198c2f54bdb8d42206259cc7cf012e0e9c1d48c8f05262f6a533c6d1103a213451380850106021c5338835194e0e0c1c0838510321a7c41e8bd506620d845e382f3195a32bc41280f70f9e025c1628ca50a1220a44108be508222ce2657c505194932b64068c95104a0b1405b84f1105220e42818a21104132a62f98a5a994f21345338835010a020c043869f0d9620f4350863d0c3e206454c85eb0a7e2f54191851d0b1e3292533cca50b1e1b4440e87cf012e20a45338383070a329c07b85090a0a2084412841109fa0f9438384e30e2e2eec0764ca79052203434f883d09fa13ec073881d070220641c283830b4a08943e78097010a020c3c380871532146c28e883908be04bc4af81a70ec1299e4208a670d9532963738828830b06142c14ca184960e9a334c5f30cd21afc19883a6993304bc1964c7d81de043a639c34d058531c609b8c0f981e130a635c759098531a62ae8c68978b0cc41654a89825e1482531c55d144120b62a28bd48dcf20e43e780a70142025c3c3882d0dce28844108a63104a13f427d840b082e106453f844307b217442e684e3102221045dd86430d9605945e246e78dce08945304a63951217341fe884114fe2772416c5611062020c04280871532028c2ae80a714c6166a373c8350dce20c42b088350dce021c041857501460284042882d101a31ac27880db178e13f4072811509f629fc1ec85ad03860c3440846e78dce2992416c8350106021c2ba8c6b09e220b407b80850106021c2d485f315322984637c06300ca1afc28e895306c22f5a635c0850106021c27d8a7f143231a628d8a9898c7158452e4c5f81b613c2373c6e714c131562218c5508891b9e62f881d014e0284366884113b22774205841514fe20841ec84430b5a06a43734c5f8da22982373c5a50f9e029c0518097044a1b342cd88410bae157432189d913ba07ec365846908320e0c3734c5b8c420fd42f484ab07ad31661c68c59028e258a62cc30305b130f61b787b0986f0d841934ad592b62b52603c23b0bdd2e9e16d82d702a62e9a5e4c2d7175b0d741af8072974f09940394ba18dda1de25cfc239064e0a242f54b9586520cbc0ab825700e52dee1ac812702b12d0e245815700e5261659d8555130a25945a0c3630d752cee35e86b906ca2592593c7b106e61af258ec4f50b720b7258dc4d30a061662523c60d148d1dd626986d30b4518461798345088e2e3c34d82c3081e2df4127834b08e6017c3ba8610962b318c28e4b09901a005400b80130efd2c1e25e852708912b7e0c6852b0b052b6e0a980de95a718fc4494ab5886a283a557c2990e0900460e2801095570f2c27d49a18d7e0cc41d6400d801a2682554c00d18b12a760068c5a9527003461e49bd801a26f2540c00d18bd29160068ada943b00345a149fb801a27ea50bc00d155d284e0068ba6942300345a04a0d801a2dea4f3c00d13cd281e0068a1093ff003458e49db801a2c9a045c00d0115274e0068b069377003458d4801801a2002044c00d011100f6006803c9367)) (q (ReplayFast.packedGroup 6 0x154627884f50a06100a2a6c0610a9a15440394b278a86148258cc91915f71a6448b4ad392921a644a54a0d80c2257c4b98a0d0be6187c35b87b102aa0b740da85ab121919e60308013002e19e2506ca0d12be25cc35d836115272cb445a4a8d8bde17a4141823c94cf0a645d74a2f80c2005400980170ee128364af89731679275e140823c92e701842a4854b153a29124afc061164e1ae24a9c06107fa2ed42dd85bf15f6122c1318072909b018422b80730a82048428e482182e62082424c17d10812116093832c908305d428e483d8c8e1be22d0c19f0b4120e615783c6906b05e405a459380c2164c0ce89810d2520c623e8462905322a40e18868904b01b42ad4821816604c240ec06100262a4a408c89515a6224223cc49d08f2135a404ca190a46146c0a584870ab51f3e0a983788ec7018400a801700261f22220c441088612042034761809a08823aac2870107018404147458c023182330c061028e01ca32fc65f01261982387cb451665081601382048697009c1a546f98072257a373c6170e1d196601b8b5e889b113462d42ef81362f7213fc7b716c506fe17781be830712b458c40a780723112051c27f168d02860d786f8812f018400a8013002e1df2043c061002a004c00b87da810b01844eb4083802a2832031c951174a241a030c84d012e20d44a9882100c217342e88087010a1b9a030c061010e02140418063178e028417988448143028405187551092025c41a818310821f3c2dd83d9014e149426f4183810e02140418063178e196416186650eaa2124030833103060e7436d87450d791cae36d86bc8147025c05188348cb3025c41a81b50147028c2de40a7810e02140418063178e025c41a81b50b72337a052c35b0d7901864a98821012e20d439588110ba20184050c82501461d82030c81d0e56204404b883512a620842e880611092202442080a501420c2441c821f109a01960f289d880c3060c418852900ca018426d86a70ab6025c41a89531042174405380a10cb225cc26f472b8e561d8a3b0c9531042025c4f188348e571cac40e88090ec11d1603185250e8a20a2404c0a7014a1f3c36786968ec3213439581fb00c6025c41a8085010e198c34f883d14ce2e1a395c087010a07ec4a98821012e20d42e6884d0dcf198c4148097106a254c41080630d3e1b9c41e843514ce202223bc3fd09e9028e533872a80c711dc40e8761012e20d44a988210b9a0214043884d0cc62a34051869f0d3220f44248a2f00c5028e41c8841109a190c0c18831014a028c41485610dce1a64365850d10920dec188836b07792a364a98821109a10d4652476188ee20744a98821012e20d40c18829109a1b9c5b783fd07e22094546850d0ec20c440e98ce096df025c41a8b6f0b752a364148477103a060c41880a301421b9c2868311019e33440874477951a025c41a895310420ff44268755109211dc5b7ca6716dd11de04b883512a620842dd85cd08ed2a363b18097106a254c4108c1b0ba21734408884110720a6c5468477873a213423b8cda951b17cc5338a8d0ce1306e4148825030620c44a98821014e028c050884d0dce15845d2850d09f60394183840b087e306c0874ce1812e20d42df8c1b05b5337e52b82c299bb1b6c35c4cdb83061b6c35d40b981720b1a17dc04505f6082266cc7eb064d299e04b88350c3e1d8a4a9c183106220e4414884d0ac22882406c01901bd1f3e04b88350c521d8a3c3c01b0261018e04b8835010a018c30f85eb17aa17040d7835b04791d16043808501062f1c5c787551092287c26f880d12a6210442683d909b6025c41a818310621f3c031878708922c1c2b084bf0d3e2aac41e83eb0c3e1d142e08a670dbe069c0ee49538306137c1ec84db012e20d431485bb0b9a20e4285895294cf025c41a81830b7617042e882130a16299a668c0e517492f9e27a8be709e133160f98218996b109c2bd8a20995f036c18982da995b0c1416b4ca7861e0b5a04bc097109931be0d781de86a730ec1a949d593aa10f2634c50709e12f9611d85ea97430c34110429f87520eb4136829e9673030c2704a6183de172a511c3e90e8a206638581ee8cb3102c0428083010e20a421084fb07aa31a22e2ca330b5508960d485aa83cf2e8432c4097810e021404185c5178e060c51181e71032204404b881d0b4a29c42f98699109208941ad86be94471a8440c8a61012e20741ad80a501460c245114aaf88e6327a2e2ca610146025c40e836b014a171418183bc8b8b025c40e836b0b4a08942e285f313ca0ecc10345c5812e20741b585c4902b0c0c16f45c58b4a089435f42958036037a04bc1831062211441c839d167218f4326883d0c86210455786550ca61f3c04b88290ac21b9c5f28c6f0b0e0a5407b85110846130c3ab88150e050a560c188311052158442288391672194c32a864310820e7431e864d107a2abc3738be518de161c2c180970f0e203427d8a210b8a208426185070ba61d644128811052a2da2637c18310621f3c04b8787031a061c38186f709f6171420a88210ba6204414ac2fd05292f960c1883117b2063c40684fb082a20842838b3110492f6e23a846f0b1112ce2b284b29673060c41885a50f9e025c04280830f0e021c5ed837b07020e141c18819108a20a42b084fd0d3215d4424869f1532) (ReplayFast.packedGroup 6 0x36ee68486a1145d36e623d83d3080136de45886a1129d36d65d188b297c31a84451478d882a2f822d7c5af0f1936ce4a285f712950b8608882e1022d36c637488b49b5f1a7c4624dad82220c5a6d5cd2106421afc6a54da98db21a4c2ea4da78e320f4c0464da5905222023ffc3030ffd16362c6858f0d25356e6d08d5a9b470c4c16c4da18866120426a4d9f944224126bbc69f11b635dc49a4d9d8026007a4dfc017002626fc203473f8e7e1afa6cbcd971b371a8434f88ac9b2f28f445a4d879266251451a894a9a8f02c46c34afd88661204204424180de01c41bb4085810a09044248d8c850b073c13340858482212400a8281010a0a142db81b292872bf44a18930850b363c0478285003a006469081311b0e01bc6c28402850b090400e8d471b2e16dc1428015025a05f428f871908ae08ec20085eb0b9a198a142c2851b3308d40d94d979a8e090450c8d9702fa36324a1c9430bea25226cbc51f025a36361cb80149a97353c6a54d47848236342db8d470e32363c00a817d1b1e210400a4d959606364e35088b29b2322c44508c9510a5363e14482810bd5351e6a38d9102fa363a6c8c51f0242363e00a8085050206ca6c6c01d080e28640378d469b172c0c6a54d898da61a4a6b8cd67129d351e6a38d6982fa05d428f4d47803235c2120cd691a8e090421a809100322c542788d87828e04c2120c0911ad2024c00c8d870b6e362425284ad0bd209026c4caf50122024c00c8241962a04c4036824105cd361e0488d69003a0064201806f02622c526c2c43509e135ce2d488a89a8f35a40498091003a0f646b9844f08ba12742528401086a0e6c6bf8d470b320ed42cd4d8390ea22ac4618b53112136062fb86709af3044c08a814d01c535d64778a4b11d935ce6b48d750122024c1cd85b707b235cc28d8571095a17a46bc83fb1a8e35fe3e286be9afb0d9c6bdc30305ad35e600e840119d206cc03882409ae702446b48d75003a00642e68d73080135de51089009aeb35a40488a19003200742038d7380de35c609885209ad32c541928d690b6e0b9a6b7c41514a135b60e188769ad32c5419086bf07b235a42528c0716250ec61d983b10d2535ae1888c5c9ad32c54190851b08ba0f6435f8b139a922c4a6b3c69f12812c4e58989509a93353c6a44d658f2e25426b1c69f12d223144498af710b935766ae889a9ac31a6449d4d5f8b5a24ca6aec87f14de24ca6adc6d90d253566538889a9aaf0b5c16e830701c135564a889070ac224926a0cd4111f9354e48e856111fd35464a589030ac224826a7c6991a9b1a6c4a24d479a8e352e4a88d498d3e250a6a3c6990f2f249c3cb88f685cf0b9c0d94d45920a15844914d438d7e1ae41ad86da9a83158448d4d3f83e606ca69ec2d705ba0c4c0704d3b91d623bc51a88f09a730d940394d37824e054c1964d358d323422699c0731a63115c4dd484596de2112697c17902e60cba2d0c6d30b4134b60f28d2b8b9224f260fc1d9061e0b7a3e6c6d1183e1f32694c1eb1a4f19442e44d09802a3422152c2a51a4b0e4c1e24d2386e218c435d4d21962a1c642904d1f986613d268ec54514261ae430f89bd0292054c58a85210e3213d267ec07306ce33f268dc1d505bd346637880468e831ccc14e438b8e820e2a68bc2fd16ad34560bb832f15c2095c11f4d1386160baa688c1f505d5162e2c7858b09d9342e5d48d0a9a1f0e341944d0d8f8a1b0213dc27b0d2533ae35c8ceb185d342e0be84ad0512342600980170fa52ea6256817d051200520c4c18917511c9639286fa9a0f005c00980150fc5341619882de856f087c10e825b056d340e03983ff09d93406282854d09e133fe0278114909b15cc4264cfd81ae0b6267dc36113d20b6406b896499f31a24340826686cf0da41b3807299ef147428d812708ae01ca56cc36315b133d61828ba699e7217417f88c49897168c625859899e325b46758cef8d761ae42ab8a9c99db1af435c8ceb8c5e2a7211bc237002933a60f985da99cf1a1c2ce4ce5865a05d40994ce386b20d5c0394ce18d7e336e1b2836300e532ee35e86b906ca26f24c2c6cd130932861288ca0994b093465d4c5b845e0c9a61ec65b0cba004a030c06118792d0e0308b42972b01845ca4ba780c22e9a5e4c0611791261603089849677018459d422380c2088a006c06100192aa60308aa8953b018454e49bd80c226f2540c061150129160308a44943b018450e49fb80c227ea50bc061142d284e0308a129423018450849e780c2279a503c061140d27fe03089fe93b701844ed49bb80c226ea00ac0610029004e0308012802f018400b499d80c226724c1c0611305260603089808e230184388496d80c225b231cc0610c71259603089648fef01843fb47e580c21f923e6c0610f991f1603087c48f8301843e047bd80c21ef23dcc0610f71012e030804a80e7018403947b580c21ed23d8c0610f611eae03087aa988b0b0c16385ad027a11cc37d4c1b838a16ac12882c2981f18642f64bdd80c2151c2a18072977f0bc46214bbd80c22a7435d8baf84c60b725d6c061002e2ef25c3c06103b231342df8489174d2dbe0308bac96c716045a88c0e96bf01843d885ea968f018403987bd08a6146a33bc06106ca0d8c19080730f7a115c28f400f8cee003a599c061002e2efa570c17d15c1)))) (q (q (q (ReplayFast.packedGroup 6 0x286403780710a3638562908b111c270064546433980262ccc5178bad178e1dec19c8c389c2314746ed86610162383e5c280889c1b241c49d8a2111c1382e35088b09c1305dc6a34e058bb20c14667820d05d5371e21a84330b3136864548381118132ce5a78403090e146a584c8b30702232a4adc1c311310c962a28a0a857314ec505427b84f6190c320893484f724dc326893e82df1574291408582de021415c895b0f7a14fc1b18a1304f60b861c686da84f709ec0b7832516120ae42db808512b6152c29f83f707e2006c29283d90b9e1f0402781a51b8e142c07182e11b42380a4adc27b02de0c946a543b1872e32ca15cc16f04f60c9415c8e0507de1752192c3d30bde363c4ad83250a4605f41d84e05810a0ae429283d91a77137c69d42b984f60f4c0b7808505722f747038085057215146a542b984f60f4c0b7808505721ef47028e07846617ba702c0850a4a0f646fb42b982de09ec1e982b90a460c944b88d4a9c07137c47b4b13895e005a15cc27b07b205f45898d8f12b6196c00b427b82de021424382b90a8a2f7413d8dd91bfa352a700c933129629ec4a8433f924e253c466895111360cfc4324dd98b9e174c2014c639202158448f44e7928a1a6c4a8427b84f6139c15c4b0982fa3762273c5d707fa176a13dc16f071a021415c854502de13ac63183fd0a762f742a384e70a4a0f6436c827b009e0e640d282e10f1a368411985ef08ba341c58480869b431a7c6df427b8126368413d4c6382de0e340428487080610cc21b82b917ba151427585470a76139c0b7852507b21b6413d8399034a0b8458982330bde117468380871a122c266238c63161137fe2f7845d1a6937ee2d6877a857302140b7848707b2282c50785b70ba2173415c854100e637ec6fecd8f046617ac2f7845d0cc537ee2928df789be379a55ac699120d0ae650584871bee363c55a82b89bdb0c9429142b987320e3415c8ded0ab6049c291845d1bf334d43b14df7871a1b6c6a58df58f7a0d8c5094ded8f7a19dc1198266876b137c3ef41838c7e296a0b7c0851b2e363c0b7801d076a060c0be801682df02146f6853b02dd37ce25685749bdb021429283d909be35a255ac5130bd212b433144e789ce2ad20b7cd9702de02146f685451bdf37bc34e8db49be31ba46f7cb03116537b62db848707b2283c2e885cd0a4a378c6be8d0b0db625cc2ad43b58036117c1da4deb8a8201ca6f4c00d1afa1b6a6f3c8ef1bcb1a7c47b4d0b82aa342a6f1c6e91bc3137c4504dcd8366022a6b4c8a10d4223da685c15705b90ec6256801682df365c042816f0a2637340be83b117ba14ec0be8af3030615d21d8ca0b003a060c00b416f9b2e02142438c231a1610d421b84331ad214ec2a384eb0a8a2f741f7816f076202440478de30cc62e121d8c6d507620a241cd8af31bbe004c22e85d70a460aac1848821022626541e38ddd84ae17ba579c23115e600521d8cd8f1bc105be5ee85450a7614942e983b10cba196c0b78395145e00543ff86e882df37740b78de305c208c417381cf0dd2228c453889d10a6318c45a43b195da2e146f18ddd072630c41d88a2f075e0b643744de382f205d405a80889bc32bb43edc7db0ec50cfe1a2875a86730cfc19c88829bbb0e6c36c827b851209ea685c487169e342c2014dd9812205d438c85229b57137c4754d699432282c685c01b076b0ed4291484189be23d21dac14b02ea04c2042c0851b560ed442085b71b1e35a468583f7109237646e48dce9bb3363c4c78cf70a3a023411983210bd6099c33f86629ad32f541b18365063e01cc23d85ee9a1736ac4208d8f076a02146b4817d1b92342c1f88dce9a1735a40be8dab1b1e36e42f484ad137e342a6b4cdab076a021429a8c0b931e373a57acb6f05b921061da88410d7e0d8c1b28321181601ca420c84110920ed457a8dd91b9236ac0428d6907de373e16a87d29ad32d3c29083250bdd2bd642483b51b56021429a898f0a3a0c8435f87d3011602344dfc6990ec521061da8dab010a28646b48a890a3621042f48d0b095a005c16a85ef063e1afa420c28912b6022a1dacdab137e363c1da884907fe373c4df83b507ee02144248dab1b1e2bd40c18013108228ba57acd8f0a3a2bd4098877102921afc420c69d0f910ed66d589bf1b1e02141da817d0306005c56a83fb10821d8c6e7cd7f073521060be87db8d3a28ba1dacdab137e363c042837b07b214d456a8435086617441fd85cd10822bd43bb87d5003e0ed45ea8d7f0662345c3ed4af595ea004a1dac37b0fbe1f2404687710eee1f5426f8529188e166c2cc817f076a1f6c19c82fd07512b566dc8dcf080126fe4248dd9137e1afc35c83af073526fe6ec80851b5626fc4248ddb1bba004c58a84ad1a8e361456a4ddd810a36ac4df88491bba0fbc6efcb030f9137765a78521026201b45464ad595aa17a26edc51b0a3a2d3c6a38d849bb3363c6d54dd7858a22026eac2c51135374e4a78dd18d3225324dfca191ad237344df81830a3526fe50c89bf0a41373e0388a8c9b9b0a242f44dab9b56365a6e5c7c90d361f426e4c013094a2a226e3c3f505c62f226e2c98f1b4e146a6e1c94511c6252c49e84c1121137064a088df127235be6b789048f1b238c43f893d12121e344324dbf91b621dc49a89010f1a21726dec4d9095d) (ReplayFast.packedGroup 6 0x1dec53787768fff0834145470d92b621f2108c211051512061868218846b325442d421784760cba07ac12b010a282c07a848709d62f74107cb6f157e2bd207ac12b14160f6407a843509d2083c5a78a890bb2085c0da81cb1bf5085e66785d8841f16dc1ff8af481eb32cc50584f101aa037409589e9010a0f6454f8b0d08f6146c4e9812b14160f6404289e918be13c406e80d519662a7c586847b0a362c9c4ca83f9009617645ef84810ffe072c11a84ad01ea083c38682d7042e36a2107c5d906aa0b3c6d4820f05d52c365b78073064e08bc1198b0d0ef52a7e3ff85b707fe279c5b78d828fff0f6454f85d507f21ffc5b78c5b00e52a7e1fe83ff16de01cc1938233045e1e0c3e487d90efa007c54f87d09967282c09589e9010a13c46e580d518be385c6d38b4f0bb2012c6598bdf0ae208d404583051c4508d60e58015046a07c41538327059e08626d3c4f101aa03746d34e179b96035406e85d51b4f0fe46d34dcb81aa03741ff8da796de01cc6c1c327046608bc6e54a0b825602146c184871416283c5b78329025e369a3ffc08b011a02243ff4b0d8fa22c343e44d999b3200526c1c12b010a360c4f48d4b1512301c6e741f7802a08d40fb81b29bd3301c0468de18bd20a0c3314da78b6e0fec5b78329024e355a6c1c47b14322dbc2db832706522bd40978661046608bc6d340f59c2e03d2585c093161532d60448df8981b38646908719162302446a34a798506335c53c4237962224ea095c12b0b6e08dc6f78545141e17442e6853f0a8a14941ec8de30a7e121c6f44aeb8d3a37824bdc93d11c6249c335c8f71212137c20a8cb4846f365c0958def0d721afc4bd83d915d6173c11b83ff1b6e1ae435f87c50db62a74198866b0d42227c45588af16a7277c451466b929624f44718909113638444668415058a02dc6068429084e141443280fb075a19ac2e34aeb8d721afc4bd85b70bb619ec3668b050bd611ec6dc8257153a279c0a4851d0dd2227c455855d1442228a4bdc3310d4e0f6421a843307fa17441fd85cd153a1f1436d8db70af235a45758e1d0326190c70d8d828327387459786a110d2228c440889d09be28ac16d829b08d22d541d68c91032625ec29b4aeb965e35a442587cb116a252c49e887f1212226c4668b5309c60b0c14d837f06fa02fc0db83ad0df205fc57584fa9c4b141462f4e23810620741754e2189c623da70fc0b705b9387635088ae816702cc01e4e1b91560e044614e1782f6385a6a2cd45129d385e0b9851e9c2b03642784cd788ba335a116c22d05470a8c1334cd588ba3352709c8a70ac2228a708c89b05e62332702c6a11a112b562bd8672846f36e42008ad50bd217bc141806f003208dc0488662880b376c2b984050a39376e22e85710a3537362f587551b9a198a6ebc673049619ba6e3c3091365356e47688e51442233a354c1530d5108f60368125011608f2627cb45105d1c966c88880864b1c940e342db89c604fc26f412b85b60c940958d5b01222f7c38c8457169e1afc3e2843508661ae436d8573189e14726adc2db064a04ac6cb8d5b1b8e1afc35c8ddb0662163c2b88c21016e38640a98457169e01cc54e843704ba098412b85d716be1d5410c82ed1baa1a846eb4dc79b2e0b6c1928407143201bc03885211c2604c26adcd9705b60c9409585d51ab60fe46dac6b91afe1b6a6adc3251c2d2c46294891c846f04c411b84ad0a3d0a0e2f482830bdd2b1e0fa828a8fff004c3b180150ef629ec00f42db82560f6416d8db48fb707240d94405811e198c6ef4403811e198a16dc2db0d3a29ec45442db8d3a22ba15cc1d505ad0abe36b859f02d60682142c4a70e3104ae042812b064a0a146ec85d300de11ec2028cb30a42386435f87f7162202cc7028aa2850b365c2ec843502560c9453f87c10d7e19ec16d83f9181a2a740a9837504ae2d7a095cd97010a0f640958285090e282c2758bdd057237641578e1d06ce100c33d8303077d100e70e8b850ffd0a160958d9707b2100c5ef845714322d3c6ec84350fb619fc2f38ac71c3a0a142784ac7832e1dd2142c0dd01aa0d9c039828501111f6e6cb840317be2d3c21a84571bb228641ec8ddf0a3a13c42b98e1d01ba03546e344039b2e100c6ec85d300de01c423d8e151965100e6cb87db080528be17682ea8807365c2ec8433086a04ac16d83f90bd613c470c845d0672386c116825304aa28bc6c48d7d0dd10ce611b85ea85b728642f4412b9b2e0f6419c8487141613ac5ee82b9080637642198d5b158e04ac28b85e71c3a0b6c04480f301690b6e0e781b305ca0b6a095cdf1011204ac2918e0f82f602d26f8c2310bdd2b1e36c8ac69ab71b6456387db8cb61f6a563cac70d250ce66cb83391bb2174c037807108f6101465985211c322f7c5888019187a17b411e84f101260a9c2c68d5a9bbf04840958dc79c1e01ca19ccd970bb210d470b83f909e2386419c8ddf0c7a179c33d8dc70ae637c406a89d301ba38440394dc787f214746e38661016202246f88e11839e06cc0f28e110b9222aa708c6a11a59377e1ec8e110ae6377c70ec6e9115236942d643399b2e176421a8e1709e2386422e83f906721f6e32e87da867317ac6ef82371c3608b419c87629c3701cc11e80d30115377e06e80d500e62e146ef4e198a3638242904e17880e)) (q (ReplayFast.packedGroup 6 0x102c6bb8d5314a2318a143c085059a352c14387a315fa1f4c4128cd50eee363c0be8d08850f301c11d828708ae11742f581d100e6198c0938d8f042d1e8e6a582cd0f4633543bb8d8f02fa26fa3bbccd51bc2117c289845712b61dda3d1cd4b059a021456986991276190c2e481e515fa20946f487c908ae117411d81b303a217ac67b80730cc6363c3d14825825e292c4c785231bfa363c22b845d00e620940094afd88be0f5c2f484ab1bc10a1e603823b036611742f582870cc52bae5ee84f4958f147428d812708a601ca525c12f131e3144194852317ba13640ab8a1988fa156a3c7cbdd09ea1e3c276496189b21672402c96101191cc604285c08b3b167c21c859c859b02142e785cd1a960b3449e88e30f1a10bc2858d09143210bc2858a4b1a1104ae3f5812b03b90b363988d4b0a16173c04288050b82074c0fc8ac702fa05ec57082cd05d52b1e285842f137d294e1888cfc900b142c21788050bde14644df817d065d28662e081db143120960bc88249497170409687eb149607741cc821694970984196485b80262eb2398cd4b010a1cc42e081db10b628660968cf70a46115c1cc8b9490b7142c2178df8904b055405a47319a9617342e780850e6217023ffc4d919ed1cc63f585eb0c7a1a646ba450b8cba31fa26cc53d1bd510be22e865b0bd110261c68d12880f35bc4a043b58a7613b21d8c4ed09ea036c28842a18a862bd20d5c1b703d206aa121c071104908d66858d5682630ec4194412b84c20caa07ac017025a148a042cc5b0256286407a8487080e292c11a85230a96006c29283d9010a04c404882431bc234ea121cc5b0256286407a8487080e292c11a85230036152c0428131011e14fc3de8525048625c412b8ac6848710242e98407003a0f641218de3001a2a7467c81b50b5a36aa042cc5b0256286407a8487080e292c11a85230f7a2bf4611808506c6381c09683b50bae197c257801705421ffa1dacc5b0256286407a8487080e292c11a8523025a1ef41b18afd1846021435d867b16260c9a11ac0f518b614941ec885b076904ae11a812b003603d4217854b07a6292c2918131012213646f08d9689b3316c07a842f0a7e08d409583f10a16121c2db801d07a61ef400d854b1496148c0988091011e13640b58821010a173c02781f905d61cc40718dac8e632a746ab44d98f821f142ed8de105561cc2217c23501ea316c29283d9076b2bac42042359af216dc62d8a4b01ea121c292808510b61ef42a5853f06c6284c36d823509b210bc2198ce70cbe32cc1f883d914a60ed226ccdb90802136470383d10cbe148c257812d002d216e07a8487010a216c0398127172932ce65984ae90b7021407a8ce71a950ed61da812d10b602221dac015076935e62db8c5b149603d424385cd1b7210041e88523029604b40398d7906c6284c343867b162633e26bccc5b0b9a36e407a84871496148c0a580731c0e352a6bac90711c227dc49d4ce79966381a589c22b1625316e07a854517ba316c6a583d31c0e37ba62dc0f50a8a02140958c5b1a962f742f78cb38a2e314262dc54517ba08cc6a54b0d99c60caa525c0f5161a1ef45258515010a31446cb4b0d9496352a55fca5d10c52a7e28a8c5117b9292e525801d01ea144c24383d912e2335414182a3153e2afc546806d04ae156c6f08ac7960a1aea55fc52504661ef46b2869910812a7e52580f50a8a25c45ee82331bdd292e07a8515090e02145ca812a90b708bc19742a38ae215cc00b4277864e09dc1df423599c60a8c03940f581ea0f4c11a851a8e7f339c2cd423581ea0f4c00d823510b614845ef873e92f70a9c563485b81ea08d41e981f71b1508d611a80f507a6216c290812714960fb44bd85d494df221c0e1886c92f703d41e9823503ee2f7c1ec885b07da0fcc4bd89850ae926b64d681ee92f715742b88d7712f5216e07a83d30a42049c42d823494970fd442d4a2f86ae0a8e11582a2941724a446b8a2111f91ffe11587ff04cd08d607a83d31a9607de5ef8cd70506005a07ac1f70256021407a8a0b03ee04ac0428ab901ea04ac04286bf0469282e108847b19b6256e1088519042e0cbc119823900e6054c6e78e0f1b9108d611a8a891b9d1dde6f082358a320ca2108c521064617ba07ac1f70256021428d851d19ee11ec22e823301ea37641938233025a263c1308dcc81eb084407a81f7025633dc119851d025a146c22e808507b20c9c4c782610eee276c58f8014842307dc095851b08ba14740968cf7046617ac3aa85b712b6263c3bd87c9011637fa0fbc1f70422157411a85d31aee274a0f8c1f10515274e471893d0f1b15745108908846b08d407a83d91aba1a7c495889314de21da174c8750c9a21da108c12b13a60214505822f064e0d8c6a541f79a961afc042812b046a274c1748b6b17be14846a5865f0bae0c8c6a18571002a07c410881f685d3175c505822f05cb07cc3ed4235825603d41ec85b713a6006451785cf0b9a013c6a589850d7e0cc41b1836513ce36e429083230366079428582e505d235e43c68dc11b7e292c6ba8235112128be09589d30b6e352c6a186bf06c6282c2b8857303ed282e28d851d08f6049c03949d3825637145b58a890fa21a7c3e9403f807a00fc517485b90b601ca4adc12b19ee216e1b186be8ef708bc0d947778f02) (ReplayFast.packedGroup 6 0x194c32a8cf919be2e0267cc3e70a4e37da5c0c97906a62e044ae4ceb86c20dec61b89c7024e04bc6ab8c6f84aa31ba631c69f15fa352c61f8c6299bf32843f3424b85fa159c2b286c907062e3465987070fce070412582510de608243f680229967159c05e4c7d801207a420d85ca98b70f9c30685a8988b06342c44c3f8a7e1b34675486f90de15844394afd825619946a586a70d3e20ec3fc87bb125624d4449887714e2070c17b85f3010a16b457e847311de2fbc46286cf185209145b387bd115a0d6c3604c2985ee184c3b986ff018e0b1a5e2c1c305ee16b41ef8a71171a306c5e24bef83860bdc2d68a7108e60a3c5f786530ede0e1465086130ee62df437f476f85ee1c0c3b78c1b0c252fbe0e182f70b5a0f7c5388b8d037e2f166228c29058d2bf62a284f50d7e02dc5e247e5818e0d0c16542bb82d605140d042138e920fa20c9c9b709a6140c29d8b1b0e7e1a040b58145010a068421e810709dd057e17e82ff109d04ae0c9815f0b6a084c3f286d10576187c09585c103ba36c40eb81cd0f7a2a3422b8d7e8577365c0af8213025626f4093878a8427064c4a7815f0b6a2334109861f0256170445a81b503ba289444d421581aa13d2109c1930426174415d8dc28427064c46682bb129621fc14d893d128a18fc33885f3187d077667c81dc8327316c70585b502be337c30f85c105762bf462d819303b207340eb821504262a343de845717aa01cc1988153029e13d4350877118fa1c920c9c5b502be337c30f85c10576316c2ed8193073a088c5f787eb0bde115c6bf85250f7a15141228e1d1ad21ba43cc8881114e228c2708a1f0ac22e94063870e97df0dac0eec1db0f7a2f520c9c1b50c3e1a9c659833104c21ef435c86db0af22fbc67c8b2f0fd6077470e8d690bd617bc0d3863d08ba198c0c982690052302435088ab1102227445182cb08d202fc37c85c699f3098430f81d3153a115c5464ce78d42228266fcc5b1b2d3366350888099671afc509853f0db531fe2b9851c98b7057c09582bb0c3e09ec62d85d118db1a7c49a88db13ee240262dc15f025626f409382bb0c3e17cc13d878b0d3e36bc49f8a5b10ed0aee0af85b50c5204ac15d8c5b0b82076c0e987bd151a2f5422b8a9c98b7057c3148c3f8256365a5d6c8bf0ac222ea15dc15f0c5204ac2da8d970c52170415d86b9142609843de415f82be2eb4611c8b50d3a25424abc50712ad03be077803c95d703745754bad82be3652080c1670201298e17b830110a104060b081008bbf14ec71245b58b6602120afc12b0be616d42ef8d4b0c422a043118135024e316c2298a630ba22eb461f833102be24e44a3894f10f631b4464415f965e308c42587cb100e24f44a8887f119a226c4a586af15220a6c68b846d0ce20eb40df82750c8a057a611c699127621f44658c6d12912eb6093852502ae1364194837b18461a646b089491aaa190c3654a6398b617cc5d68c7f127a238c4848a6319ed31fe34c893b11c225244ef8906975b049c0ab8d0f1759316e0938b6f1a1630fe573832c975b149426c8bad18472544466844711352eb634c893b11c22524600892496270c0c4f942af855e147a4d9c35704b20c9a157c6d70b32142415745df8256185c6a5445399c6343a1e4c529124d0b865ee851c851737244c7428791c21054483412b810a0a1c09585c10f460a2c15d8afd05c21ef45ea836500e6115c5448de885c309846fe8ce717a90aee2e7867b0fd617aa145cdf50d7104ae145812b057617446e142bb8516253c14380850b821e8c095887f0fd60aec6a187bd04c2284c170832685771e8c44d82f7036a14fc66f428b82560a1c04285c10bbe24e414585d1039a075c46f87bd0d72350c35f836500e6114c3ea898f0aba367a145c5df050e02142e087a30256197c2ed87eb0516350c3de826103a2284c64c86db07921f52145c7a30fd614fc35c86bf0da20d941b182bb00e6077426681ad091a113c1458777873236322efc287010a1704095827b0bbe07340eb820d04261ef435c8d430d7e0d9403984530eee0dec190851d0aba1b2a3bbc9b3131e157417580e509fa164634f890088a72b1c2298591187d177e14380850b821e8c095865f0bb61fac2ef81d1035a1ef435c8d430d7e1b441988365057601cc266848d089e0a2c1bd869f1b5e24fc68b88768bbf17043d187eb03ba098435f8a13193214fc36d83c90bbd12be2b08d0687931fac0ee8261193220143bb8391071e005a095c2870b9e02142e087a30fd604ac1e481d1035a1ef435c86bf0d0e19ec344836500e6123422784af05150f2614389850b9e02142e087a311361734471892710fe24f43f581dd04c21afc5098c990a4a1514343867b0fa623dc5c78b13162e0f22589c777095f0e641cb8d0887930f243e5884b091e1164257840b0b96242432c8563144104ae2e78085050e17043d187eb130a04ac0e881ad0f7a1ae435f86870cf61a241b28073091a113c14583210a3a256e0be8574859b35dc34f8c6285170cbc145812d002904ae2e78287010a17043d187eb03ba098435f8c99059a177c63a8515162e005c1cb812a8f4727a40ed87bc859b021414385c1130a17342e781dd04c21afc50986870cf6177c0ee82610fd60b343bb87a3104b145c19647a3872e03d23bbc1dd04c23362166c459095e))) (q (q (ReplayFast.packedGroup 6 0x2bf40cb85a1008215143fb861914fe021435f83c309da13d4366850717ae0c5c56d851d162a0064057857516162124147c1f905d5010609585d915fa065c2d0866500821c342f9861d0d021a0c4c08bdd0e7e2c24147887514e22242147c12b0bb22c2437485f3178a2dc467c828e978b2204538886896e3049c599c3591a1d2c265ee8aeb01ba361239fc5030b460534610470d9ac22bf40cb873f010a010409585d90b421994147839d1b2a1a8434c87c7108e21f46c588990e1a0bdc53885ad18360b1c1618473027a327a537cce3071a2682439c0230411209667189a0851f177434c8c490f8e211c43e88cb1b3e0a3c44c870d17dd0a3e43e88cb05fa211c40187c7057a2c244ab886314ba063c5ec83a902820a3a39fc08502560ed42ec45a18c36115c26783f90a861232020c12b0bb22bf40cb855d00821682125c24500e506e604d809d0755064e1d58b6f06f62682020c5030a7626dc58d873f1bb614d4340867b0da605140b580850326068419c84ef01a201020cbcafd0bba04ac2ec8665032e20dc3db8875125223b46b086a70c3202146988d13123a1a8459888ab104a22440e182f71789065e125812b15fa17642118665032e18640428d3103721ecc41988eb1a26246c35088a90fae21b666d8b708faf149426f858108d631c45ed474f8dd222a20dcc619010a34c468981b910da21cc3508b3110d22094433874f0f8221aa3c8c01316651d3e40787d70f22186435385dd0cca2b7c1798c1b0dfe1dcc30985a90b560d2c05f8b8f17a20b120dccd130c32021469886a70bba108c33286a10372208c3d288a1104a221c537874f17df29c417e82c3037e16b41a1847316c9209630c8a9d078628343de867b0466209460741b9989218642ee8665135e2cc462781b917de14945ed858118e3194c631c4910b8d2fbe35386650786318c4d78b2f1106306c0e18c2914e12f6e29287bd09c2160c2c0824518e106e66cf8039166226bc35086a70bba0bf45f78adf051e0dec362838517b6171c29281b91a7312442c04d318c32115c26785490919318e3678d0c9863133c2464bdb8786220440ac9a115b234e21e1ca9d0d7d06e638186ef05fa14943de858314ba09141d18023017a06e41044197825633c4631824b032e313c56283c3032e04ac57e85d91b2a1a6462488cb19f22cc440a82ed05ee22646c5838d06aa01c455c81df13e520562ee866517b60d546c580710c36115c267848d180e14940ef84e1016e20525edc7c711321c345e2ca71183630a23a1c06f1a610f0e0cb824b02562bf42ec8cf9189e2b146cf8039135e0bf41ce85dd0846199434c8c4917de226456f8b31051e0e143628b090b8e186c22b84cf091a14942c0849112cd0a3e35086cb19be194c5c0419782562bf42ec84d319660a3c17e82f7032e15cc2b883c2832f1a642698cb31196065c44c428f95fa04ac2ec84d319660a3c2b98571175a1d0c1e1486f824e114a2c9c36710de258a1e1cd950d32232c3b186d319c61974154838f0b260f0a5d6c699108d1d0e3328ac5007226bc2ee8d950d322fbc3b1889904722dbc1cb8326851f04ac57e85d904961d0c1478ac5007226bc2698cb30d32232c0cb8c31113218f45e24b7396de2686194886f864e049c6c1474389a632cc3a18d78851f2b141ce8039135e134c65985dd0cca21bc5e7828f19bd21be350839d1b3e00e44d784d319661774332869917de226458486cb0ca6241c42084fd191e0d4c4bc83a902ba2572147cb0917de2262125c12b15fa17646ba828f1a26354c689886f1a26092c17e87c11759092e689824b16e51d3e3e088b88ad3063c5ed858908d616a2125cd130c32092c04f809b013a20bc3e08589103614944d0424b9b3e00e46898619084619942b481c10b5a0f7c1258dab0ac215942b387070e9e106c36185c684971f9c01c89af0d4e17745f78ca1049636a444645699a2615a26d5c7c1117d15a6211856918931a846244da986f60e0445389e91b4f2b643de428f851e3582659c61b010a1dba147c28f18c71a6443e428f851e16825b9cb7311d119fe26185888b431a646aa45699b3e00e44d785610aca159c6598c630e0d0a3e09585d909a635d42ae8afd19f20a3c3b785a10d32367c0cb88cb16120bf42b441978da60d9c618867f0cb619743b181971491367e0f586550b912c261bd8b0916de0c9c55c83290466077c33082dc8ad300e44d78cdf120e15a447a8907108215ac6478704908323d41f388411b1b11d42d445a189a61d0c17e8301103616844054743972e06d43a18d7d10351d0e04e809b0e860eaa618c4d30da6363430e8c309b1b01cc0ce89609b170d9c1c68c59064e360e11980728edf186c22b853d09191d0e04e809b06f60e041d6881706620c9c55c8329046604bc26c85350e850a3e01c89af0bba19946bc8699113223d438682f7178a29c414785ad0ca611cc3b7856b120d00e601c80370b9535e640982f7183135d60958afd19e235be6898d409a771ef467b4d138a7e1b3453f45a18a12168267ec457091933c634c893099d71c6c36f811d0159318e3a78c7c95fb04ac57e869f18c633ac6a5854519e21a0435089e911590ed628183b499f30f64536808499d721dc49a892b0f761fe441d82bd11de352c3538c3f0f82247c46282fd0d422b7c4568ceb0d96) (ReplayFast.packedGroup 6 0x21fc6ae8693838631ea0a1c945126617fc44d8745100e1f2c4258665028507f63668a54832f27a43408b3a823301044a288cd025624cc49e894f100e1f2c42586650a4a15142a487bd0a9614fc47b8245124e17fc08c889b1c22050e5c7898b11c6174c43f8d5d038634a41ef864f0fca1bdc4bc81fd0e961b7c3ac81970ac631f208cc04111ee04ac49985ff048a0c6435382bd0d260464194832d06f609545e482ed0752063c18388648233010449e812b12660c6447b8245129e17fc15e8693023204bc0a18bdb0bb1050e15e82450632201c3e5884b0cca108c2e9887f05fa34a432786d9031a050c1d480b706f6083a36cc6f712f22e04381875902d2065a327c64f0b8e125c42446938f96212c644835289ab186450c87bd170a19ec35d43c9808204ac499893d12a2265c581895106621a6c4a2894f07921a0c30e826104ba0d745b8889b1c2232d44a8869b128a1a0c30e8b7100e214ec36c82c5058602dc0e1887f0ba627bc291845d09aa1a4c31e865d0b92342441a81e50ef602224f7c517025e37c43e943c992a20cc434d8945129e23dc4f78d6f0be6099435787ff079135be4a8869b128a14d465ac98f0fa608ec19c812d07320cba4f7c95106621a6c4a2852502ae26045b88c4f16de11f460389ef0fa5313e44d8e1113160b0c47181c30ba621fa4cbc04112a22c0c0958041132e286402084e69433263c29a87d304762ae41968175024e260419c499792a22334499894f09ce1a7445a852512a2201c3e5884b0cca28642f9861d13021a0c0aa88f70c2216ac4cb889a9433313c5b88a19067232d43e9845d13dd28660968a1905c2356e119832c943304b4194832d02f208ec3e980b50a46055450c4cb5867234243e982391931313e2a084d913022e14119865b0cba3424096832c970b08cc5b88b8519321f4a623c53f167516160938521094a16141944b2985020ca2343c017188d11d64c0865d165108de00c80e0808311d402082370ba61a1a5dbc69f12691a1e2ae8d76846f11d46cb8237025601042e984750d0e263c28e851b142e04b4340867b0d121afc1b18cdb06460c84563844f0d3e1f440f8801494170f945db46878a4a1514343486d816e333a343c6870edf1a7c49546878d0e1a7c4c588ee8d0f1a7c46d467d8c3202141e1895f0d0e33f223acd6f046e0104095876f08ea19f43a1c6a1115119f630c80850e8621b4037807119fa19f469947438f7a144c70344758ba6282c30c808508ea1afc35c84f50d0e19ec0a98cfd00e6095c2f544758bba1a9c2e986650e861a843cc8817113e22841f2899f05b6137c23a8a1a9613095c35f47439416367c6278d5b1b3e31244d785dd0d4e19945988d850e861b2c1bd8b090cf629fa584c81515b22c223a1c63d0e86186440a85e902fa117c19c8cb49b0b262c50d899f0a56361265ac17d196a1e0a6cfc6190d9a134466d86c09417186429287bd0a8a144c7038da88edf35bc11b80410ba604ac3b78a0a96b71a84455476f8ba636ac2ee86a70cca344c4d78c4f0d4231243b7889f11420f9450d899f16b6367a3b7c5d31b561dba6d4c6a1113e262c4504d6f825608dc0208da91add1f7e3de85490fbd36a62ae8da91b57186404285450a3a146c35f85350d7213d422b867b0cc2377c1b18d469b5336a46898d529b53177435385d30cca26bc68988d5194e1b0c62489f711ca0f944cf8a1b1662367e16d8d8491ab23442b088d488eb11d46c2c24f16c91f7e54e8bee8edf18645b88d3b06c60ab411981c90ede32643ef4d7986f60baa6bac0e503ca019a65ac3971b9132ce22f8231024e151c2904237846e01042e986991c19329e04f8099104e10542154c9f843207d404144d189a232ca638c355194d08de11b8d4a987b332c0f74c0f86ba2fbe0ea8cac97b7075469e4bc5828e2bf65a784f4867310bc00a865d067108de11b8d948463117c1eb8a59137507260e4823104cd2b6e023842c908b117c3f742378aba04ac02085d3046e17cc30e86830d3224c44708a1b11e908de095823719e10b9622b8c0685ab115c0aa8072846f01042e98237108a1574341823305ca157434182ad046601c45b882d5025e292c64c852306ae117436c84d50d260e6461e48458aba2dc429d89b71bb6263c0968afd05a908de02085d30aba2b6c11b8cf70aba2dc4422823b04722f142ad84570a4604bc16a4bc582aa049c291845d196a20d65258835002521165e288450ab52f16093815706592dc622f842f0a1603d2584c06f1a6528a63ed884588ae17ba3edc84500e508de1218535131e1f6c46c88ed046e262a3edc23305aa2e143ed863d14512b6e2ae80410ba61ffc2ae823312e22b6c4c782e505a92bf6285801495b7149434c88e1131623d23b7c267193206d40e4899f0f051d3e268876e8e7f2a7435e40418e9e1cfc30c80411ae11cfe020873f1acd212656f858112f212443ac81968e7f0104705812b0bb201043a780851a621cfc40a817d072e10bc42d473f80821d3c09585d9010a34c439f88148e9f01046e845a18b4229ba39fc399072e216c22e865b1bda17b2386c6530832171a2c2c38f0722216a0cbc95d0986061c2c2404182562bf402081970c3233c20cbc0410256176457e81970b421c342a28d13078621b43a7470d82560104678468397ba33da020c12b0bb2)) (q (ReplayFast.packedGroup 6 0x249432181ff11320bcc2e481e516ea306c6aa86cb06f60e141c18ab509fa1c34072870305d61bbc37b830d00662d440c6810310c507fe34c89490c8624944658cf913b2364c4ab81e510c635240ff855d0d962974182837b0a4a0bac10a8b0083ff303c3414063825633c4095802f0bae374c0a180631ac22b1434c8949124a190c5ba88cb11320bcc42388030f8e2df460d86f71aaa2ad4365870d08d20e0c38140639ac21a644a489250c8627640f280631aaa039436583051af1050e017812b0baa050c0fe8cf083e3140c29d85df184213b406e84331895050e017812b1ba6175c0a1855d0ae215cc6b081f119e22b1455a89af00721c3456986990c863024465884111321d8c23482f304d2306c5be870483e32ad427e830501ca2b4c6ca869913b21d8c0f2839705d5050e6b0812b19e236540a1802f1ba62b140f8898f156a26bc01c8ad31a921a643218c0913ba276429a88cb1082226420b81e51b9e0bcc0d3823b0366306c5be81b512e907c629284d9048a2ad426f802907ce0f7c27080390e1a2b4c34c864318122764465889908d22e3c06386f70dbe07b438141a185e621420a1c12b19e200bc56281430dae04ac2ea85d7060a07c42ce814d0342090426682d7055e06d422b89430b5506860a68ac503e207fc0d08072829b05340a782d8834301b40ea81a1174e25bc048816b0036147c202846283ff1424026819b032a166403984c703aa0b5c12e8c9e83e3149426c84e103aa28da0cbc6a110a5050e095802f0bae17545628143032e2dbc1af84cd055e115c6a541979a96263c29a8dcf039608ec69e8d3705b9050e292853d09b213845b781d51c3d04660ea81cb09b22b1c60540418a7a13342cc402f808224f401785d311c61e340f8402f805e1f04020812b129e07c401785d90462249c211887f0aba24cc49e88071096233417e8cf90232136c2a284f5092613b405b83311212141c432818f0eb61fb45ec8587020603f40b2826d040207fc2d685c9155612545ae83e8823304ac020802f046204646d8844f005e04ac0208933064608d208cc041119a04ac4a7802f0bb208c4493887f05fa23dc499893d19f21a9c3e5884b0cca046444d8d5d038629c423981430bba065c614837b19bd050e4a7887f05fa1b640a141979a62205208cc02f03e20d840cb87bd0a2604643188e06846321fc49982310f82233213bc7110d7108c661f889b0d9a1fec62388b4805f00bc02081f10ba6274a017c04112a200bc58141fd99f20ed2017c12b0bb2108c020887f12a207c42ae8933129e1f2c425802f03fa249c11884db04ee226c0e182f714e2183430785ad12122aac6398acc84ef24cc49e835515c2135467c82150aea12942568d4f1966266c3e9423183e204ac0208933127a253c47b852919f21a6c4a2823111360bdc2b4423186aa2b8413b8127025e260411883390fa509de1aa8d0e83fb00bc020812b0bb225440f885710ae61b4c2698d0904ee21fc49981fd1ab109de15485f30bfa19746c441fd8ae215cc684838f06aa0c0c13b402f82561764211804110fe25440f8855d126624f44a787cb1096199446682fd19f22f3c0fe8927098611d44328957005e226a23aca5d031e14b429784750b0d130e2ae87cb109623dc62d852915be160423ac9790eb2130c24a8c6283fb23344a883b50ae215cc684866511ee353c268847516de07f223ac93310fe253c17e88070f96212c44d8d5d0d2618420fec4d104720cb43ed8519024e11d20f8c1f10f8207f2327c50718bd07f602081fd18450f260ea8d7c83fb01044a881f103fa0f246a7461b85f221921e4c98f143214d467187d30c360b920fec04112a207c40fe88f717ba353c1ab861d04662dc41e441fd8a4a01040fe889b12a204ac499894f0ad20bdc43f85d31316238a2b4c9331136262c47185d310fe29c40e186ab0585135649e854717ba33e434d89451966260411983c993de0cb20fec1f106aa01044a881fd143235320fec04103e2254434d894506aa0e346c58d0f1572122c0978b710fa507c6020812b12660f240fe81f106460cc44a784d51136384461c82c510fe02dc67c84f50ba6238c35387cb1096199447b8d970bba344c49385690a4e361226ac1fd07920104095893303e20c8c227c67d1b2d0c8e4a785250a8a152454e856883e307f41e48041025624f426a83c903fa0d941b18b4700821ef44c787d319b618bc0428361025614743c7851b142e0c8c190812d0bb2113c33d868903e2342226accdb0c5e0d941b18b470f7a263c3e982e5129e0d8470888cd0cd6261449341fd879207f426a823509271a0435e4235808222d449388cd025624cc49e894f0a4a15143de88f7048a15a411a85ff0926201c3e5884b0cca108c2e9887f05fa34a4327867f031a0cdc2c487e5075119fe37b89790e061d640c3867e8ad323dc45a88cd11360ccc6274235929e091445a86a7119a08d4249cbef0bb108d649388f70a4a24cc40387cb1096199421185d310fe0bf411a83e70ad2357c2728865036a290a11ac525046a2b7c0c683370b120ea4249837d0fcb0dfc4b342358a4a1bfc3b9861309be16ac1ef81b5040a02a411a44d5879207f40208927119a253c49e812b09aa04640cb8e110cd625b4340c6810d7d19ae49988f702861b642e988e307ca19aa36cc89b1266) (ReplayFast.packedGroup 6 0x1944908315009a02f435f87b10332045c08a40bd8ffa20fc21185250a8a23c405e811781ca2e9448140bd8226045405b817f09ca160c2c483e70ace259a032c315009a14fc368819f0a12280c2ce85710ae60a9440e4037806e01946b3403780ca2edc017844f0db6045c198812b0baa080403280af04f600ac23a85f30d6e0994558837500e625f42448a89098616ac3c78027037a07146d782f30b9219bc01b8c15013e277434f89010922247c4778469017911d6017844f0db6045c1008065005609ec05786a10d72152423a8cdb0bea22b2249c50709d9113e0328bb7025600bc2ea8509022e175c03280af009a00ac22785f507921a842668cdb1159045e0328bb7005e00ac1008065022e1b6c35d85f3015e09ec35e84758a4a15143de8245098611d43f0881b0f3a22e44628493150911d62e485ab006e009c23a44c38d3e224a249c79f09bd11d634f891f11de24042b0844908d22b7c36583831649045e0328117176e17cc0178065089e02ba202c5490d710c8e66d8e0a822f00ac29f86be80cb00ac191840500ca17cc3d58b5b025600bc2ea85d7152e190c026867113b20c344f04065805e045c36d80650d7200aa08bc405064600ac08b85f30f5611d208bc12b005e17542848405064601942eb804d040200ac042813f19b62d6c24983750336054c18681168927097413089d903ca1202202c32300ca00ac095802f0baa33e420286db09261ae2202c40509271eac70e4405827e336c70e432380ca00ac017872b00ca0804015812b005e17542eb832305421afc2f9840508eb2d6c227c12b005e175428485d7009a10ce321866f09620f22202c19b00da01bc284804d067f33dc2b88573061a0cfa1e4c64319f2275219fc115103a0e5c4d043238d4e225415086bf0be616ac2d481c51c3a066c09a87bf107e15e40938159016e036447883e719621382150c7b10d7d0196015812b005e17542eb87bd05420c8c1b1825d061a013403282188673230c179889080cb38740328b5a864700bc015853f0db6152c52242af894e198a150c02f005614fc36d87bd0a960984522420786d6081a100c02b04020dac095802f0bae081e18782350d7e17cc103428b824e2b9c3ed42358a920f243de4201805604ac01785d704021b6c03187df05161af2100c02b0a7e04ac01785d7046a0804145c3611b2d09b60da8cac848334f400c812f15ad08d6095802f0bae1754015853f03fa01bc1e185f304632a5c1b98cac842b14fc03783c300da20543ed8cf7050208ec2b885730cf1080635f85f3152e32b20fec53f0f6202140ddc1bb0d7d07c6284831301ae066c57441bb8a7e257c54e86b3027f133467e41198d7e368c06b87b0815f1a7c49f406392e6257a020c1d500e500ae095802f0bae018c49e893312962544301802b124e0104057889b01ce23dc2d5869d036a22d467c8d4b01d2242408c87d3025e04fc6718457164d04fe0978c9906520a04119839117ba0a2a08cc45f07ae102c27d85c70aba18f4080c7ef0d0503a611d8d3e81cf180c29489cb09c20b0435740af929624cc4a8830f139606d408c404180c600ac493802f129604ac49989510c0624f440387cb1096374c2ea8423119a010444d8e11068a16ac0e28e0119f2111c29285290a5a14bc16288f70df625e405b874709de0fa428383cb067e242427d85cb04e22f02020c0630056249c017894b025624cc4a8893d1ba6175421185d7008221940c782ff139606d467c869d116a242405788f7134e039c05b82a109e9039e403884b03f6040c13c80330dde32b4381833105260eb2057c9cb036a14a42708cab016e0cc418282de8083018c0158927025624cc4a8802f129617542eb8313139606d467c895711ee14a42708cab016e3412015c579005e018c4a5812b126625443018dd30bae175470089cb19f200ac44d869d038a22d409f804110ca0be40fe88f70a76140c27780b717ae0b141988d0e80830c540cf8509009a045c08a80af00820ed447b404189b62b2459980e28057018c4a8812b126600bc4a589cb036a175c015830f023100ae031890912a204ac499893d005e252c4e581b519f215e430188070f96212c6e985d50846175c0fd88cd0dae1a740f888b511ee316c4d3802b10ca0bfc080804109fa13ec07480e7040226940dd883c84031bdc4bc87030eb2191c024866e808315e4211855d00820914519817f12c104062988b3880831bdc4bc87690de215bc019810080570c4c284804d0082157427e84fb01ca102c0158114808314241898041179107f664a86ad143d04fe44d87cb109623347088345088e0b14238813f09ba14ca08cc9f31605018e095802f0bae018c08c8ad30d3224ec6aa89070c86276427e81fd0d9504660958cf11ac2018c017812b0bae1a6408c89490c8627643658ab509fa07f61bd8d74823300bc09585d503fa00bc56286991292190c42388030f8e018c0958dd30baa108c2eb81fb19f22774205811911322ad4420856b09f2105c1008863018a0be450f80fd01fe01ac09d80330d4233ac37742018af20c540cf8509009a045c08a843d016e02bc07184b109c204d46eb8cb083ff1d9c29b41198aba36541aa8119071a292c62c8d56828708ec0d94063805e04ac6e985d50bae050c0318cf11ac2108c0fd869912921f1c40188471196))))) (q (q (q (q (ReplayFast.packedGroup 6 0x33e42d483b511ee07241f380bf00be0b14199870083fb00ac095802f0baa00b44a7813f0f6217cc49982310bad065e45a83331ba904fe4a588cd0a7e021409f83c3113638441da88f70af224cc40387cb10961a9c0cb88b5066628945bf8c1b1baa02fc0e4834b0c0a017c3b3853709bd04162a286bd0d720d8454e848908fe386427a402d825600b43b7802d025600bc2eb85d5005624bc08281fd046a18943d8886f0e8508d6095802f0bae00ac016892d125e24a432185d5020a0cfc11a843510b2223c2928545143e23aa11ac0630db60dac11a86bf0c4a350436586a106f6164c454433f805a04ac01785d70baa00ac4978105125224b4321833f0c4a350436586a106f62054454433f825600bc2eb85d5005600b4496892f020a246c0fe833f086b1a846a188a8867f0e7407b87b30a4a15143de88eb048a113c47e41fd8db61a84454832300ce350a082c1050edd0566266843c820b24a44968643020a223c0fe815911821b4410a85f30f620184338819d051a2a3a10ac6d10a7e021409f8d0c82b3216417c853f125224b432186a11152065c2f987b10c4e1eac1918671024e33dc2ae85950d9605641cf8c3283fb14fc02685090d4222a40cb86250f62189c3d5819b067d065e29f8085027e3382082c1fd042a1d0a016c1971ace065c017802b005a04143d88627086a0184705854b0b0a33da21ac6db1c160c8e3d8854b05cf1eac35e42a58a8a13d46a18d7f0403115c70c41c98b560d2c2d4402d832e24e401789470c86080444b802d005604ac2ea81c90f620a942818c21076a2f5c06983ef136e1f542ae86a10d9622c41bd8216854b1ec409a85f30af2218442187c30d4e23cc152822311910a962d483e705e2031450f803119610726015853f032e00bc09585d5010a04fc19186be832f07245db802b039200bc0cb812b0baa080401682a505ce1ec435088ab0f56049c35e8d0f0db50b9e3d8813511221edc3fa88370be61a9c2bc843311da140c61083b517ae034c1ec83ef0a422d6c2d8877d0bca06d41738216886716ac2d481c5086d0726095802f0bae17542118201005a065c2f981fb086609ec26180af0392136c25084350d3e016c42e85a913ba0be40c580c10796040c1f480330dea1d220e4c27b03f6128421a81c90a56102221ac43500b616ac338866f13ba27640de826b08eb124402488190ead10ce095802f0bae1754211802b0402065c2f981fb0f6204d421984750943190c21a89af0b5616a4604867112fe27640de81c504d625aa23ac475005e04ac2ea85d703f600ac100802d032e17cc3d8813508660a9467c85a9094213d45eb81530a3a2c5429085750bca31d470e44a18be6217c2d581c505f21ff43df883f0f6204d435388f11c3a0f9c1a583190f561bfc62186bd0e761b6c1ce835088eb00bc09585d50bae07ec0158201032e17cc3d881350866108c2bc8475086b190c4d785ab0b52302433789dd038a11ac21a44758af21a9c41f87bf0ffa33e42d585a9076a0714478843787ce07fe1a5805f03fe2e3a219c8951756204c3ca8433111a16ac3388b7513b2091c112832488671e5440984230af211d44438503076a10dc21944758b5616a4338866f13ba0f9c123843589223042152c5250a8a1ef431381c8832f00b4100802b025600bc2ea8085020a0a940cb8d431b2d065e1da84c30d7e0cc40cb8c9508110a96082802d040200ac29285450393130c0cb8a1f0811065e34f885c820b0214095802f0baa04140cb8457054a33f20cbc12b005e17540158201005a02140828d7f032e04fc66e419799ba0ed435f833119b633643508d90820b00b4100802b025600bc2eb85250a8a15243de81970f8a128408286a11102287c4294105846625c408241978a7e151429286db00ce065c66c8a1f11d222e45f688a0820b0aac0e48105017a1dfc50f87808793220417c8852817b08cc64c40678a92336c35d403782f615d2016c12b005e175c2ea802b006e019c5db8065123a24dc18a839d01ee00b421c84351aa623fc27e80bd01ca0f2431287b103322b0c0a386a108a622aa1e4ccfd1afd00b6032891d062a01346a988ff19f213f407284fb022a102c0bf802c817b1edc29285450f7a23b4122844e80cf0f2405e8643025600bc2eb85d5005600dc0328315009a27640f284750bea247c4808561174a1b2c072837b00cd102634f88ee879302f4095802f0bae1754015803700ca0c540268201079210e4283843513b2079423a85f308121f142a48cfc881327640f289af08121afa23ac643158216aa204c315073a03dc29287bd048a189c15581c9043202544b88475081212860828ce68813113c20444758fc632645f0444f8ac22e942708583026e1c3a204c7d919321a8445343c9825600bc2ea802b006e102405e812b005e175c2ea804d079217cc21943c987921afc01543c9817a04ac01785d70baa00ac01b8065062a013410085490f7a189c15589d90792079423c84d70432128404a85ec817b00bc09585d70baa00ac1008037015e02f4204c7c500c2152422b8085091a0a962628de0817b019405e8d51120613f435080e5115e172408bc1e5081102f60328921112a1ff43df883f0846194c32a80bd0a0e23c46a889030fae2cc45d286bf0be61ec42d585a9026a07141a5897901d6257205ec6550ca6) (ReplayFast.packedGroup 6 0x1aaa320c64111dd0ace11c898284a70acc129825d064d1f9e5ca851c8a17185c28547e584662a042f747e38b7e098c2dd47e181ea04b45258217011103d6047809101e91f7e3dd87f910761c123edc7b30fe220cc38242a7854e07d410f47d996520cb234bc6970d1a09f415947d78a4620c428e45198a3222523eac397056d1f4e1328378864709845cf40678646019a1fac3f50b751f3634c89328f83117429047a7840e01ca31dc63b09aa264a315c62b15751e8e54487d28f3f133c21f479596de2f2416c81db01ae01ca3c9c6210fb51e3e30f87a30f1b170404285bc8f0b314411f4783882e171a202ca13080a336a3c0c18b0b050e8e1d185868eff061c2c343a38d960e8c339477d988a25e23b3c2930ce1019e03386b881eb117c07a476389f6106458385df08d21c0c53386f68487090c26a476183fa0b0a3acc69d1745175630f81dd0e62175239ac30d1a211c8e0098017002a1e0a33ccb8f03910aae15581d70cf11c8628484d315dd1c3e598870112f22da45f847018c0e318235bc0250d6d1a4e0be869289a3199426846f59a3a281a377c6cd1a461ebc67646d98da21f3450a87c48d6f2d145b1460f8c1e1712356c0290f3d0a2e14580728d5704bc41a4693811e3452345c0711779083e038820e8d130bcc65c423d824e08f2340c54509d9119e1818a00879b119c1e6467f87a61e1233ec265168508d64bc86f712ba08d436f4679862a1d82335c6730afe0eaa32ac09b013a0eb230dc61f0b7918462b181870b0508d632382348c1b0a945c945fd8c8a25722efc3830caa1b2a2ecc617085d161630f85bb0b0a16f22eac61f03ba16f22cec6b315c62a722c9c1d9195916166dc856f850602842f74569881612c421d4531836a1a2a070c0b1028e038228cc88f0bea224a277ccfd0785135e4808ba5123d100e048840289ab122c31d44d184f618fc4a244c5802a3672250c3e511c5120622b853d0a3511fe0da8a36880b18cc20241fd818e07f223ac4a708c5113e4e286be8873247c0c7885c886f0764667443586e22fba1ddcbd50a3a09840a48072876b11c46c6437783ae2de20e3ca81038d0bd63da825706ed090609e834e840f115c4c441f785560ef20e3cd8f0bd602842e0410188ba04020adc981085d04fe41b8ca7103d04ae30087e6823722ac4518a21113d037e49488d713ee23f2032c51d1a8e13d2017c45f03ed00b60368aea805700bc016894b025624cc49e802b0bae07ec2ea8065124e04fc1ce811b128a056c47b8545040e071c5588241146a0f6427a8bd701be2c54290801b0f2509062838c6909da12246068637071a26ca0e3c02d040e226c015812b005e175c0fd893d00ca249c09f839d0236056c47b8545129e175404286bf09da13d41988507016e186c6ea415b9296251431f89330bea201c3e5884b150a0a946c3867112ee0f7c123829d03521ccc39a86df0e462da45c781c6823704fc1ce802d00ca249c0958933127a00bc4a588070f96212c01586a70baa108c2eb81fb0bba081c44d82410be61ec409a854b023623dc17a85ab038a0a9467c84f517ae147458a857502b62c9433786750c8a2aca17ac0d918d1046e2d581bd038a16a40e483e707be25e402f87290e6a1d3438082a5053a19c433a8645164a046c05680eb08362982152c6470b9209ac3384241827e0194015802f010a0a9401682071136253c01588f70482219406282f905ea226c43288f7067f149450f4241840e04fc032812b005a00ac01785d50bae28441208315009a02146bf86bf00de33f41dd843914c90bd652b8dd484f30b1c2d384e28483252c49e87bd048a249c47b889b0a4a2e3c07b839d1266201c3e5884b09be13841ef80c71212269c1188b31039225e437b8563042a1b7c4ae823583da1722118c70f09f90856323866705ea257205ec233017a25c43e94207827e00b40958933005600bc10385d6827f00b40328927025624cc49e802f1296253c01585d50846175c0fd88cd0db604fc4a285f50c7e085444d8e11146a16ac2e4866f036a06f40f284bd0ce229dc14682930796288c3e5884b084607ec3d38865009a120210ac94b128a18fc49985f5057a2a14338897705260a640d481c710321c8209fc8cd1266201c42580631136384467c813f0be61ec419185ab0b5204d42a588b50666375405b81fd09ea23da0fec0bf069504fe031889b124e24cc3e5884b084607ec09f88650f4e23dc2a286b8827f04fc47b8545092504fe49986b900c6226c403884b0a4a019c5c788b516fe28941a584de80cb04ac0168933127a00bc4a5894f100e1f2c425802b0d4e17542eb85790a7e04fc03286d113ca219444d890905f233e41da88f7018a287c13c806b03fa25142fa863f14ee25dc2198671028209ac62186f883fb15e435382150be61ec409a8432827f15e4095802d126624f4017894b0056175421185d703f6233409f89450bea18fc0fe8235113616ac51a85c90cde06f42358230846b25144a58933046a0ed41ec8a34846b365c5588933129625142fa83610b5606d412041fd928a18fc2fa88cd0af2108c04283b511ee07f444d85ab146a172433781bd07ce08c63388a77052611d20fec53f13d2365a09fc02d119a04ac499802f129e201c3e5884b00561a9c2ea85dd027e17cc3d8813503fa226c70885ab038a)) (q (ReplayFast.packedGroup 6 0x213e46e89370af23544510421381b62902005c00b042520e63e883630f56267435c47d18d7a15645224775919a249c5a6887e8e0b054c13082d306e918d6462869f119918ae449869f1135167e65d899d0c6a2d021e3c9d312310a46148870516ed0f1634c88ca84ef25b42a782771429051e45e8381114903ce05a8088807b03cc01e40b186c2331c19680b1028e084215ac19f0da60f1a154c5cd0c55097601585ba81c7122c33e87d0807f038c597877510e21ba443482a910fa0d6c3c58127025e097456c87bd007d097643f869f10ed00fe3d88ab9005e00fa071c86705f22cbc17680e30da2167a071c84f033e038c3ba83c507820a3412e82b5192e21fc3ba88790d4221a41ad887d10ea0acc3218d8110ed1dd61c6887f0d4221a2071c84f033e038c2cf88390f5d167e43e82a98d3221fa071c19f0552167c009839501e20f0417587750a121414027810f02a6038c00c81f88eeb067c3ba8cfe8b3f067c26589c90b3d20e61b68838939315c443842a9855234924dfc36b0da21b0240ac373102926ce015891489df035c18382d88223044430f895f135200340ab84ee92c318d44b04997932e0b5a32ec65b0cba004a426c84d17bd050637d8b9d18c902e6062860709c6031417c806b0b4e02e4165814118c926963228c630cdd263e2f584a70bdd23ee1cb8cb690b732fc466409785362a442f98096903b1a0448c481595621aea3f3c927119a2a2c4a547d1865226cc0a5807281a7034c04447c98a6a263c044414d829a068a3c8c23b06591dc62a68d028ed716f42dd81db07fe01ca391c26303bd0a064eb828106cf0e44009408b921a2444542891281130224045408d861e2c8c1b382b881170234045801282430484290407d89fa13ec076807d08391a1e2818bb48c9b14240268a228c3b036c2c6c505142913160de800500d60b0c09e8b48895f1a84466431d862a272218bc5d113c50bee30f86b90b76121c4fd42538d7a155452242518d96190c489423d89da13c4244866084230d846728c3682230d8435d86bd135226f431a814b1a16074c098409785f60c745bb4087959623aa009c013012d00ee28284ec803f0b0c2d585ad058e04f41288aae802b27dc02440139a12007c36380131a1208444df40139532020c00b8013002a007c1bd881d134a021c68483810ee219343e8863d0c86131430e8983095e094c175803b1a6601bc11e8b73102a26843e78b950fce148418b814f0aea17942c68110803f341c684801f14421b0c4fb401f802a005c0098d090d421dc43b586990f921a7c3e88723003e1a1c2b086cb0c7a290a34bc83509bd007e0098015002e34243b5802b0d421dc434c87c9095e269434f87d10a7e007c30c86cd09a61b041b18696803f005400b80131a121a643e4876b0a7e216c2578791134a021c00f864311f526960098015002e1dac4d28d350f9238143b8835b139a29ba4d2cd090d3e1f42342c61f17ed12be2578d088cef26944b944af937e005400980171496007c25786870d0a1a7c3e880970c860844350855d0ee21dac33b8ad90ffd19de29f839b012e190c108855d0cee1afc3138cf6949712bc3438017002a004c35089850ee112be34f87d10026005400b876b095e36ec4df863d0af2290e50885751a7512be4df84af042128ce1b085928423005c00a80131b761b2c34f837b0ed61f4440a806f0c4a152422b82111465273631289cc8d0b342400b801500261a146e34a339b4e0a82511c4d30ba6110a50cc2b10ba62af24d2c7ab1349285e2668afe942b153c2784a138a06153c5da4a1180da08cc5af40958a0a2eca028c09500a20862503c8f70a522542501c0b701b627ce27088f693cb19f40ab89e493df19f40ab85c113cb121c1e98ddd00e51e8e01787a2887310e446247cf98a21f3c19449e18a9e1fe20b5c14f02d606924eaccdb0651274e34f891085730ae403949c58fe6296442249b78c0a2ec24d2c6bd0c4e1eba4cbc1db00e5264e0da82ca93130f2c20d497592be1afc1b586da92e71aec35c83630f5d25c633e8cee88ff11fc271496f80e626f455d419983322ba24b5c1cb03e6087205cc2f9017113be54085c103b6074c546847d00e513a6274814717ae1ec427749678d9a2c6a250c8f7094224ca4b0c1db0b79250e1468ba0898b005c262493f88e633023e8c017002600543e8486b90d60c0442a491b88962a94337443396fa10ca3ebc12d0fad18b631686908ec31d8426f48fb94b62f8c68b423f84aa08fa437c41910dd17ee14c85fb0ce123a660489c10ce219bc6488a26852f17ec14b867090e702dc06b84e3137a2e2a437c55f09f521661f2899f09c606d43dcc0b7198d1c161f08704866b1ee40eb8072837306e45138979066a0e9a36ec29b10e500d601a86dc8e63187c398861a9093237450d892c8ff71af43fd86b88f1301343c442a7861a0134153484190263064407483d809a3152336c67d175d124e249866c9077074c2e0483588e211ac2c0483383b62de2209c4bf1bae2ffc2e48b750b8e09ac37b84130e0520c64fb88fa903326f403986bf04c216f2401c2ad0442098c34847fd86262e1a3fdcab118491fe655486bc8feb0d14162435d95ea0d7412a832c8fe3023c3c2c785065d190632088f08c3b08cc30e85ea8fdf08bc19647ed919a2d5c43f46ab8fb2) (ReplayFast.packedGroup 6 0x252c2d2884f11360d8440a86bb0d7a122c03982630cda09645e480b1186e0cb4176810506f628d407081ff06261fb2427c5f50bba212c40382f3146a16ac1ec83c703fe0b1405b8ca303fa23da0ffc319066207fc47b85450d79213626e82c485cf0b9c35c473b8c0629c236ec1c305ee2a5437f86fb0e761bcc36e83508243055c0a9812108be03ca3f3c53b025a31fa3eec26102a601ca3bfc4cd07f611122b4c4df07b216042b484fa8143186c30f856f0b7619fc1fd83f101260284230477d91f61d761cc80128e631e8c7038bdc8dc7249c4f8894a8d831e3448c468b8f6a1e42230c5eb0bde129c2304667963e198a322c32707320e5c00945fd8126023c2bb45d59296293c493447f88fe16b2268c4d11279165e3f388e28b2b16543ec851d0a4212940094595825a26420ffc1ff0b2a226a0ffc665073a07fc292853f0f7a1b6c4c3868a8b2b17d44258807068616ac1a58b8f0a4a07fe35383e70cca0e74198884b0f96201c35e86db0af22a141268c8b03fe0d4a287c84f124113ae07284fc848f19bc33a824704de1b8a274c5611199120620a88b6889f113c23cc99d06e211e2227c44f137a03741b98b1c889f13a4240844e89d313d4240c3ff078511e64ce81db05ba26740ed8559137a13ac2e044338c8e17f21e4c3e5082a27dc21386670b510f0642b80c511cd0eee026896b09a61424390844507a2033c0778112872b172c13985c687270c1c62e431d8952128c28d421582ba0ea20b9c3d9162d02ce1c98395002500660598173003102ce0598173003506ee32286670efa0852042c19f0da60c7203ec4e109be2e3c63340658ace1dfa021c7d112e2257a010cdef1b2e22d41118043165a14fc45880650d9a00b435f807d110200842ea88a880432cb429f8043044622c403286cd005a1afc03e88810786115c450802109be0f641f2848d099a227a03ec2bd15460212032c0430a1e2cb2021c2231162227445a8b2d0c3e22a430c86250be600b445080210086220454e85ab13321382021c2f300c900861da86a70f32205c2bc802105b616b42d4824f196100861ec83e50042220402182f31099008644f85250d4e1e6440b85790dde088c457889d116a2cb401081350f6206ea010ccb10a6e181c14c87650cea19c43ae802080871a9c45982790f32205c2bc88a50a7e365c02188a91986019465881c518f616b2032cd970a7e010c45488b504f2205c3ee84e1171e137c3b0834b066216ac2f986c100fa12040324279818e28c2042c6a1114201966ca8b2d0a7e1a8445883c31102365c368889d05e6019445486cd115e2df438085790f32205c3ee86990866181413c8cb114ae1d8203ec6a11b2a1b4444e82f30d9a22bc5be87010af21e6440b87dd0d3215742ca858f114613f421980e50c0a09e46588bbb018a262c429807d113e1aac43440658a7e010e3988ab717a900b63508d97165a36542a2802d114e088c02186bf0d720194042873107fe0eec382858f142902162a286bf06621ae40178223113a0f2470c83c108ae0bcc04243c98a8a154450a858f09010f0605b8e19058a115c042c3c3110101962a28ca30d02162c282859709d21472021c5450be6052c31387b111520f042d483d919461a0403281530b1e2952016cb2d1b2a15143508799102e365c34c8579008602146518681016e386422b847909d214742ae88750be6052c3d8895b115204d40a9802d0b561f4444083c9058a1b6c0e2839d06a220d461d48758a8a36d2042c5451b2e0f644ad89750d7e1ae4042895911020f2419886db05861f141dc81b507f20ffc02582211b49010e2bc8b2d1b2a15144578d9710ea13d463483d9113e12fc451856113e210b427e817f00860394087895912b717cc0a58d7292b31afc35c83b70db521d62a280d91c321ec422b8db4909b088c44e4805893609bc38147f183ae1eba3b5c0b701e506162b38184828302fc163407d96da0bdc0e18a71133e16b430389b707be0504384874b00f908d6540876a823f00f408f80f2807300e411a44e98a8a13a2099c5290d5d04a609487f081ab153c4b3408981aa0222091c1230111047e08f8088825304a404440cd819a0222068c0d10111033e0678088825f04bc04440a98152022200dc01b0265006600c81328f2721a444e8d17115d1aae02689588c432464489890f121630044694617940e249a1e0c4d91099049609280888297187c6f780b582962a0409380b50ae615c4145c8fb002502d61e080b50c3e0a2c54086210be6185c34c8927140e1aba30bc12708a61a6444d83451199147e10b8ba913350f060a58a81024e188c1e040b58c3e185c0a58a81024e188c4a48925016a23d41e0cbdd0a422c542f2895b065d02d62ae81270782147c3e089070a4a055427e84df14d203941ec88e1016a201228fc12711f6004c570839902ae0cbc2f281208783085c11d8ba90be212943bb414b9502049c0a582170f22055c28f82e388ba1dda0a5ca81024e26e4311861f0f92052c044867d02aa1aaa145ca81024e188c17185e50a46188c54081270c422dbc3ec8ae10516004a171c79314510a2e66a862115022dbc5b9828b02aa0b8c16c414b8f921174291814b025e01cc2268088842305544ce854501aa095410843bf871a0d6c05286bb09160f041df815104be01ca433c5251a85))) (q (q (ReplayFast.packedGroup 6 0x132c347869515e219f40074181805620aa09bc6030ce9041604d809f104e04062b0858681cf1b4450e40a9971e137c5f98c64812f025c4a88525015201145818d4f0a1617646848399025a1f8410b855d0a262a7c01b88f712121e5c27084fb07b202dc20583d701e502a604b8def012e352c2a084d90fca08cc28b845d0efa0cba04bc02b0f7a1f8c2a28b9911ed0166096898c8017252c0228063124e16ac2d481b501ce016425f800b012e249c5f982bd11c60f6449388f71232151434084930a0e15743c088648017252c25f88e3026a016c1ec81b50f96201c2bd852b123223dc651868100ce141c44d8295121220340de8aab0152002a02cc059129616ac0da839d1096201c33a866f04de040409d858700ce226c0e1829d12121ccc2b18804820319bc33a826f00b216ac0da839d1096201c2c4858103160604225886501021cdc14e8a7111360dac1888a0305bd039e4a585ab036a16a4031839d124e212c40380e700ba1194238846b16ea20d42c486750896058413780810e6e0a745388d7d1135039e4a7894b0b5216ac0228063073a249c42587cb100e039c0e181c5048e1bdc37d84bf096e1d2c3798033020223dc1ef81fd069613842bd890909f613f4075860d0839040625f88e30f96212c37d874707b2136c1f4866d016e040443285071039040617c81030afe2aac48440e78b5606d40228063012f226c033c36b1af50116031839d1296249c42587cb12a20114301806711ee185c09985ab0d3a330c12684e101ce0902033c94b00c601144a88603073a249c42587cb00ce238c25f81011136025c4e58a71148e091a080c95112960114080806280cf25444a5804500c6019c080c9cb019706d45898b0280cf018c022892712a2252c301889b012e16ac0e1887f00ce242204bc34d0a5e1aba033c84b0c0616ac0e281fb073a201c2d4806708d62dd441a86750ac62014137874080cf07ec21184db073a212c3e588070df6091c3a383e91556158c59282a5127901164998067008a025c06540fd8b8e24f2065c06712a224cc2f9810481570e3c141804788ae2092022c06712a2032c1ec89330be624643c68045081e23da022c95100ce36cc493894b129e238c48c893300c6032c2da84bf07b210b430586090be6212c3e583f707fe011402386f112f214bc53480ab0b1101160da804510fe31340eb81cd113601cc17c89a3024a114c45a404780c6219402381fb01fa29bc6d840fd862208d41b48c5c819724cc2f9825d123102ae2ae895116062c6405588f70d061e3413081d1017902ae0b0839d10961f2c40384e1016e04dc375871f0322031407d889b08560d5460f82dd092e21fc0da82911641019e48c89330156019c12e40ab8296139a033c6d500c6252c49380671232185c1fb83ff07fa238c2ea863d09a22934146852502961e342f58cd7035e095414080730d52049428e855d13e205fc5bd8dee80cf0f6470189511296018c6a789271232052c357833116060ffc1fe89a111c62e7c1c88a690baa004c2ae863d0201018e031806711c602ac49980fd01960ff46b240cb9266032c4a840fd926625441ec80cb9232353c015814b0b7502ae4a5806300ce238c0558951119a253c493869d116a24642d480cb0b56111c3578d4f036a226c198834901fa23dc70f84e081fb0f6442587cb100e255c16b886505ba0bb40c78a5d016e16242ae844b01fa11ac341816700e2289c0c940cb919a2544493884b0f96201c30b85290a5e14b40d3889b1c220d1439d87010df61fd437987130e8e00cc1f48007019624240c78af7154e0eb45e18a26834f14b429785290a4a0f64471884b0f96255c43284f505fe063c48480b70c1e040c37d86f30e8e00cc1f48a910af62aaa055c06700c6252c4a88603126617cc47180ab020b246401585bb07b21e5a055c9510c0624cc04bc5f313c600ac48c406780c623344a7894b00ce24cc05585f3020a226c36089510c1617dc3048927097e233442587cb100e06d40ec81db10fe0bf414d885b012e080c13988651232069c30b8a690b1206ec0b0849b03cd069e06d8bdd09ea0f644848427082a24f2082c94f12a20bcc1a28aad0d8102ae0338933129e018c4a888cd123202ac44d8e11068a1a6c1618945036a052c3c640ab80ce24cc4a584230eea246401587fd00ce24cc493894b08461dd40ec891900562934146804b060a0882033c94f124e018c4a5842312a223342d286030d3a246452685d50eea2d2c45a829914f612841ed83e3139602ac0338d4e81570a643018b4b097e212c3e5880705e60d1422387f5037a14bc37b86fb0dbe1bcc62180ab008e10ac484849909fa158c5134067836a108c466892710961f2c44d8caf10ca063c2cb86e30a4a14bc2ae8325034e1f22031c919020a019c36d80631b2d041603388b5119a1b6c4a7889b1b623844199810511ee0b1417d80b70fa21bd455189331232328c43a83d914d90bee4a280670db6226c6d8894f1c22041447b88b5119a0ccc4a582fb126628d416283d9016e19b6651891885f7347448c4105916a2334199894f09b6289416281b5017e04144998a3d03ff187c4d482fb145a1ae44f785d1141d041646688b5129e2dfc512884b100e0d2c26f8525166d019e36d8105128a019c48c41058db6253c0828933080a2462082c5dd119a) (ReplayFast.packedGroup 6 0x4a400e812d011e0e643c241b1825a023c62883290f0a04841bc4129825a04a4170839918a104a6094817d02f62a7c1a48bde825302443eb817d153e2f7c231806f025a0cbc09481b115c204b469084f502f605f41a582cf05d50d2e0968d2109da13d40bd817d101a04341754349825a0ca46288457042e048403943458c8e1d9a0f8c12f0a41038e13081cf060e038a054c1f10265026e0e88132801f026c00780a8864f003c59a4325801e1b7203ec00f013601f2190c09b001e10ca188c09b001e27e205cc09b001e02e2180c00f136d0bee04d800f0cf10bd600784c4803f003c00f42ef801e026c20942df801e0c920dcc09b03710b0604d800f0ed90ad6007809b0ec10ace04d88e8806b003c01a42b1801e1c3a01cc00f00710a7604d8b3e8533003c5b242958136003c3b142918136003c5134281801e32c20e4c00f0136072213fc00f06a5081604d800f040909ce007809b0d59029e00780a684bb003c37c424d801e2da2123c09b001e2e42120c09b05dd08f604d8b24846b026c0078bc08407026c37041fd81361b920f8c09b0dbd079e04d800f12b9077604d800f0e0d0746007809b0e05067e04d800f0dd9067604d800f0df9020604d800f0101064600786ea8303003c37f405f801e017a09fc00f0df504de00789788267003c37b4105801e1962081c09b001e0e22080c65d137503fe45f84e9117503f62e9843a8017002c49940e3819e0b62052ca0d13a5027e27088f48137304c3f440998f6a08ec17a400d83b200342e140859772075c4ce4079824a03ca007c00f108501de31f866e80af11e427a83ff153a0b7202ac35b014a038c35d40538da20d6c4b980e30d79003e0ee80551036014c409800f0caa0ccc40b81d1108e261402b407584b208f202ac84b00aa20bc03a838d03f901d65d680531026003c0c88101101e026404d80851016040c06287f71045014e080880f060a014c07f805680a7014c02bc82f00ab209c5a285611095014e03c807700ea015c029805501fa027c3ed40fd90160404407800f0132026c21b80b70205027e4058101101e0c1400780990136040c05b82d9001e0cc407e883f027e04ca007c84b001e0414417409d83b2019a007c09d013e003c40582f905fe204c40d8137027e19cc41f413f8202203c4258181175904de080880f026e20fc31e8a19027d060636982b100ce0dac0ea8a490f5e06744b289be801f003c0ee41379096190c41b400f85da03fc40982f31036040440782b10da602140598181001d03fe09f8101101e04dc0cf80b7104601e403b807500ae014c02a84e307b2138429280ff0ba620fc13f8c090c86212a07fc05500ae01d403b807900a604044078509009a079c3ed809d013e0eec222883f099a19d407f85f30786211a0f3c5d10efe076467a85c2833f0404407882700f201dc03a805700a6015421b87db03ce067c52041e79046282c40f419f83aa072c284804d03e2044c03980e501de13341f6843d081613fa09bc0db195e07546804101904e212c04d809f026e04044174137908604dc17e881b0602202c0cf82f710260bb40f3883f0da6080c1aa89ea8407212c0fec6a1102d079e425807500ee015403c805300ae30ac13f41379096077409b8bac83bb212c0c8c07500ee015403c805300ae09fc615883e826f0774409813701322e5c0da809b05ae0b7418380b7032107760fd809b013e0af4420862903ba1b3c366881b105e19541988ace83bb212c3508817080a20aa0e8c3450ca9069e1f784ec8323040c405413786620dac099c655103503fe04e809f026d028630d80ff12c2187c2dd856f014211ec6dc899d078503fe3c781dc81fb0cc404e809f0caa206c1b58137108d02f607780f280b306d44e5403b9992160a008c6a71606353c58c8011007603f402c8c07032202f426c40fd8d4e2c0c6a7801100762c6407f80fd029624cc099838d157104ce11d85f30cfa1ed46ed8755152e366207ec6a71632353c0a58b03002200ec4c080ff0266338c1ab867d091218ec6ed8321025e004c3f982b3081618f407e41338d4e2c646a7814b1606004401d89810266069c3ff82a304720e3c19341a780e229ba099c12f065a096431d403b9632150401d40bd86ae02f207fc57307221f82065c45f005e381c26c4011802223dc35387591632353c581839d124e011430b80cb01fe137c1ec84e1016e011458c8059180e064449e855b040e18f432e85c7072204b43f0817b0157102c3f980f280b3115c67180730156016457980bc81ff1a9c6a78b03163201bc53740cb8f96201c42585f30296260449981350b56137c09983e7049a0d3c0de80a880231a9c58c8d4f160606ec00880451302151c01dc12706b21652008cb030d4e2c643f38d4f0a76376c009838f047209a42bc80cb10fe069c471894f0376052c49985f309b60e743e58807109616ac2d48a47036a0f64638889b00762194008894b0e9e26040938b0c807714ec01d401185f22b44008853312f2091c35784b5084a0b044ae80ff02ba040a065c6a71632353c58181bb029624cc2f98a711136032c2d541bb815606ec22b845d19c6016400941bb980e1cc20d3c6a71632353c58181a70b4201120d3c6a71632353c581853b0fce376c684838f104a140c4e8419380e615344e74191980e1e8a007c19f056a)) (q (ReplayFast.packedGroup 6 0x27dc00c8053117a1eb4469850910ae28ac5df829c864f035443889df11a60fec2e885ba84bb1afc2f9822d17aa0f1a116c0151116014c48c88bd070a0e0c12e890c802b014c48c8147117a0e141c1801906f60d8411686bf121e17cc00c80d511f215e432182ef0cde07446488757002908b629287af09c202dc10741d580a6035433281d48377014c06a8665037607560458352837709f448b822d03aa06ec3d741d5923208b40ea827d122e006402988bd0af21eb41c18385028e32ec1b08cdb121a222c232825d00630abc0828031056b0ad427042af85b6031c2d382c684bb035412e85aa845b09f448b822d0d7909760e18326845b09f4116891683ab09f448b81d5045b1ebc1bd80531232051c0f1cad9078d0756198827d0d7a245a06ac27d01aa245a0d3cb7d1986041401884e104e60ad42d58341053100c626e80310501041626f85ad038a0a0206ac0d51225006648c86990d42229448b801911a62614489890f13be23e206ac98507b9006647380d5020a0f1c58c8503034e07542a680d312321afc35088a513d2336c1b2823b180e0fe43da82af094e13dc0d987770cc620340f180190e690756036827d122e30b415081bb86c60f720d3c3c7034e189c58c41a7878e243458c854d0be6140c31287b10376034e0d380d2837706ec53e84f6837719840a9879107b9041647381050376188c1e341bb845a239a082c22d07fa014c45e8915020a21c417e85c10a06014c45e81b503b6222c50984f3122e02dc4e141058ba206ea06ac09311ce035458c4089834e0222049c27d122e246404986a103a9024e48c890f11f21574489864313ee234c34c8053117a024c2bc836711ce171c27e83dd083203942e485df08d2067c0f2808b0ebe0bac082800517760e6c27084e316aa11c402441058832105c3d6803504ba04140d4887114d60e2e182888a86cf245c0498367185a140c34384ed121a0f641f78a3512222cb44ed8ad901a500663228019065d07564c288a481270754049817d0aed07561bd8053154207544898985163107562ae838a8117014c45e891505da09f417e82f305fe245c438888b10ae0d8416b81b503b207543d7811901150e2e332891904a2243a1b3c919165a2bec1b3867713a50d9e58c86cd095a17f433141a39b0611820b6c28902fa12b4009405382da09f448b80531b2e09f4111891682db05b448c83670da2068a1b3c35b07b9094e1c7836683471a7c129891082db0e2c48b414d860602cc1de814d02da023c0d182ea87170e3457c42038f0617240d4820319990c9e47c890f0c861724386832686a7051c48c432783520e6a18ac6730ce2093c237813685df1e6c48d42d18aba2cac5ee8492855f17bc2f58403094e1d52069c4ed09e20fe4069807283c302041c5415f89e213b406c83ff1031001e0af886a8003001c00081e084fb1a9c58c424181021cda116c5030a9a2ed2106ccdb17aa1fc430d4201994232942d541bb83ae2ee20cac1bb0bd904560ca80f1022907e6654887683c30e441f541bb88ba004a09cc139035b012402f875e834706b40fc418587a616ea09dc57f075900660a4801881cf02fc06380a880c3018407387b101ba119a073c06106d61afc4ce80e704aa019a073c06106d61afc4ce855901ce1fdc6b5813b08ce17ac2f78403094e068c009822d04fa0b441de413b8fee17ac2f78d8f055d02361b580e7143a1fdc100808d1a8626741198ad901620ecc1088a00811b287430f87b10c4a2c8c06e808d0766331c6378c3680c306ec0738c490fee039c50e813b037601841ad8201041a14944ce891304661ac4469890f10ae1eb40f084bf0c86061433982ef051a24341a9831503ae176a106c7f701ce01841ad82011a8617cc31042018a8a0a84093859480c306ec59681bb01ce1fdc2a280610d7e17cc0168923128e237c600893880c3287435a80610f8a1fdc1d741e186b6350c4fa85251216234c42b84bf18ed06ee09d804b1232287407387f700560c5400585f313ea06ec1b683b9076e07846d8413b81ce1fdc106813b124e238c49e8909150e0f6448c8ca30a8a03643d881bb040221d2106c50f120504ee3fb80f70276083412088d7062a00ac46942418fee090449789b30629090632187f713ee00b447e835b105a23e2106c0e70fee247446c8d53125229a430f85251a86083209dc0e7073a0fb43db891d11b2354c47f84bf14d227c409d8411064e192c120815d82ba13f2193c4fd1bae2dd419343ed81ce0e7432183ed11aa234427e86a1134e2764365827102ca0c421f6c64301ce20c432180e70fee277c47c8545149e17cc43a83af88ae29e2106ca1d0fee187c18a8bd50bb60dbc1d783b70f8a0ffc516856f039a083422a84f501a230d417543dd967a2a4a0ccc0d903310c56073861f0c3616ec1ff83f70f8a21d42308bd504aa267217bc2f707b9066618a819887d3087412d821e82e3127c01b857502e204521edc30d15d10c9e0ae8326877716ac27081b510d90e6e4d681dc8723017c3a4438988060e6a1b4c1810ee61852042c5d10ab226f404243598626346a044c08909e10d5e3588e150f610d4e35f826713390d3e1b58c84869b074460b434b8e0a1702170ccd911350b3e1d58249849209fa094c50709ed03d6167812901ea117c5ef8bdd0466381c1328c74859f) (ReplayFast.packedGroup 6 0xcc466d82c30552051c0da861b145a121c6dc8b05197503261e3801b167a2294032890d019208cc13e89170c3e26a45ea8525133a239c37384df0fd60f642e785ba819309f448b83c70c3e006c4458915012622f417980150bde17ac253867f145a16ec0da82c3066226a433d86da80cb00544858093117a245400d888b04fa245c1e38b3d114a1eb40c080650db6078c0de80c9040a20e44734205837a219c00740c98126005436d83c704fa245c59e88a50c4e1eac35e8915012622f400d888b04fa245c0c0801512161eb406441e3922a024c00a86db117a006c445827d122e0bcc1618a750b5505d62f785eb094e1912032c915012622f400d888b04fa245c0c0817511a60f1c00a890b167a2294179861900ca11945988cdb11ce1afc292899d03c629cc04988bd002a242c2838b2b14ba215a0f1c3c70036222c59e88a5046609f448b8619036a070c0f1418185e6320a032c66502ea234c00a890b012622f448a801b11160bcc13e891903aa1a7c3d68299026606045388737040a082403283850742074455388f880cb00544858093117a245400d888b05e624640ea87ad02661994104820f03be01940e8420f9232005448585650d961e6c47c42099232005404988bd121e2cac2ef420590e2174c332801b1116245404988bd05e6005448582c3053e06d40c78857009a08144a183a6840b024c45e80151216061c48c838303a2243c38688f883ab0d0c65c82c50d8e2d420bac9190d3e0f1c13e89170036222c04988bd122a00544858b3d114a0bcc3d6813d11ce20e436d86650c3207541ec83e302062674102824502e908161e38093117a245400a890b0036222c59e88a504fa245c3d689190d3e04f447382f310721b6c30c81d507b2040c4ce82330d6a16ac53881b503c721c4156826683ab024c00a83c704fa245c3d68915121622f400d888b12321a7c09e88e7167a229441c86db0cca0bcc2d685a9038a05d41da84b9089223e20bac2990c2632e40c68773070a0e0c2598080827b2fcc5988a1b07ca267c4c5824f1456070c12682990de212fc56d40c38e2a1d4411383cd0bc102960e18a7105ee0b0c09e830080370054485801b11ce09f448b83dd078e024c48c80a50db618644f48525117a05d41b082d905da137c2708b3d057a1eb4182830710e2215c0c780c314ba1624363846b179609241d44175802a006c473827d122e024c05b891907ba0f1c05286db0c3227a4058c52509c1006e00d827d122e07544ce83dd078e084411980b0803709f448b81d5133a155c2ac83dd078e083c1ae82330f6205d400d846083ab09f448b81d501ba0f741b082a1078d075613e891709ea0f6402b81d514da243202bc4f500ae0ffc2dc83c283bf04dc635406b85e601ac0de822518362d442d68473053106ee54e84ef0571068e1838a9d09de265a0b2c18700620ea2011c98b0076008c1d28208828f01c44ce83ff02071afc1988d1e81ab2b7c0e440938126243a064c525133a003c473409387ba09f448b80930d9e01541c683dc81270054489809312322cac128409391f20054485839d00620f7418c810310de024c2e440bb87ca12fc4cf85a90386071426f842d0172093468c409384e20c42045c35505ba0b6418781de80a7190c12884fd06f6039410d401984661eba00ac147111609f448b8053121a246400a8465153a006434f81a31221014e0a3888b04fa245c00a8465153a006402988bd01aa18141f384df08da2a442d8826d10e1005648a801904fa245c0a3888b00a622f40b2801505fa21c417f88570376022c2f9890d012616ac50d81b511a632b467a85090d6612142cc4015811617cc00c8053117a0594486827d028e222c00a85790f5a323c0648871017616ac0da8ca5050228dc27040c9803223e402988bd01aa059404585f305de0054647890d0af21eb454885ab143632940d640bb828e0e2a045c08b003223e402988bd01aa0594486814704fa245c00a85790f5a323c0f185250f5e137c270824507be04dc09f871d0e2608b4438829b0756032405d80fb040a0822116c27d122e051c44584350f5d078e13e8917028e222c0eac9e907b906ee29287af09c20dc405b835881170354332808b07b9059613e8917028e222c48a801900a622f40b282fd05fe21c442b843703b221ca0b2c147111609f448b8919002a006447c8053117a03543d68c930d3e323c488861f02ca0a441d3833103472f5429287af09be0f64419416588d20f7431e89e914221eba0a3c27d122e005448a801911f2014c45e80d50f5a0bcc6478165034624340a385530c661afc48c833119260ea41d382910ad605720d1c16500a622f448a82f30032005406a88f9191e2cf413e84db0af21eb438081330502137c2708a1f04e60f9405b83c105862a1446983250d4a14244388c93061a0f6c026811302fe03941d584fd0ad60a420b2c01901aa11940a3890d0c0a28e20a3cb3d114a09f448b8cdb12321a7c4888bd50c3e15543d781a304661f9422d8644802b014c06a81bb0cca005436b403182ca05a427e401580a60dec48c8147002a078c3d74015802a222c02981bb1232051c45e86a7003207542bc87ad04ba0cc43598cdb08ca0c9c486803104590c9e47c85a508ca222c02988bd01aa024c48786430f060c9c14d8b8d16aa0eb4258817f0b36)))) (q (q (q (ReplayFast.packedGroup 6 0x14e02683e9043e03fc45d82b719a613ac39a402f965e0bb444182ff10a2222419d8059011e22140268e11067200bc44a84fd00a61a84072802b11021f54175408f91120cec510889080b30cec19c80591442221202cc33903ca220c17f8851005e38445d585c8808f148c00a404585e60be442a80f1011e384400a86a1113a1a7c02c88c4805f2cbc2e982a7009a0bb40228093005e045426987210d9a2f1c25584a90d1a2d6440185990c3218e2017c2ed165e01140498e11009a174c446831b111205c417080470d3e224c30c8097110e026401784450122196c1f78c0517ca03ba04cc4b1099e112466d8a3e812f136c27d8569002a102c29285350881011e02384c28127226c26188890a120cec59785d3054e0b8400a84fd01ca016630c842f00260e6409683491b4e1482023c619009a174c30d8bf9055207341f88cdb066a03bc35f80cd02a2043a022ce110d3200f644c894d05e6232a017c5d3107900460088d4a802f195c0cf8778802300546f78011005e04bc11d80170be20b8c4c140179bde0044017812f0476005c28b803d0bdd005e6f78011025a19745698093005e04bc34c8047002e01146ed801300b22c7a023c12d024e025c0234093802237bc017812f025a049c05e8093008f02d40234093802202f46f7812d0cba00bc0978127002e011c2f985e30a3612b454b8666808f0b9466b807300260c8c58f403d829637bc008812d0cba18f4017812f017a135434c82631a5a050a017cdef002204b4093845f013e005c01e802f0a36024c31e865d008a032c023893c812721143d3402f807a37bc008809f002e117c0938515005e260402282a3047217c449e863d008f17cc22f810100e6171c2448bfc807b37bc008809f002e117c0938699017a00bc2f9898115a616a41ec83d70816277449d40178f9a24c2008c0170022032434c845f0a4226e42ae8def065227941eb8c031211005e00880c90d32117c2908525137237bc0b6817d0be2200411c88f7002e05cc26f40119bde03d401e8329065a1e441198595012602ac34c8011008d024e0be81790a460b5407940479bde00f419682330f22165426c896917ba149419487d90d32025c02288f7119a24cc33284df07ca0f9c2708347016e03cc0bc8013091e11740b786b6807b03d46f7803d0d3200440238def01ea04846f7803d0d32004404987c90f8223ec009817d02f606c2049c03d0d3237bc07a801101320cc4049867d1baa08cc05b85ed01e61174697828a813300f434c894f01320044708409981ea37bc1aa804796de0d7c22b8099040e07c201ec04701ea37bc01e8b6f06be115c593809903e223d42928523015613840bd876a808f03d46f78ce308ae266c023403d81ea37bc47d8121007a03cc0a987cf0fa60c7c1cc8194807b37bc07a812111f600f400980ab0f8104864cd82e3042d03d66f780f508ba179c2f1832f1b1e1d7207ac5231bde03d4256851f03e2149426c8bdd006e03cc05b815b0d3227ca07ac233065a09942f740c988be032429040bd9bde049c28b80bd01ea04ba080c5a907b2271205ec5171bde04b409389510476266c2f7865d0916252403982630ef607944ec893a815703246f780ab025e145c4cd40ab9bde032429280bd02ae15040aa85470f22249403c80ab119603bc6aa8abe817b37bc05e823b0d1502f60648525008e232c080845d0a4615742b8892514ba218c05e80d102b504061458dee819337bc22f80c9024e03d609681011bde032404f85150a4a03d426c853b11ea137c1ec89c5127503d64a48907124a355453484fb11c2102c3f983ef10110326483845f1bde26e42ae80c902fa0ca44f28c0307ad03264dc8def0192211440084d901ea15d2064cdf309b20a8c065823304ca0a24195409f825a049c22f80b50fca0a0c039844d0025011e6f7809f008e032405540478f8214841298046815723d46f780ab071a37bc4a68963065222641988c9501de218a055cdef08be26e407a817b04a6070400b409f9bde048406480ab016e149404f41c184720a0c2458b0c815704844838def01e626e407a82530652279405540f5937203d42b88cd50296090a0adc98711e904866f7894d0a42115c22f80f30b2a02dc1988ce316de232c44c80fd85e60b12055c55d015613ea07acb1912a2352433287c7091e196c2ec845d0f8203d449885230a4a21f42ae8571124a16040ad842f100204d42f988f50b56286c66181c103bd03d64a88d49163237bc07a865d041e004c22e821101fa15c429140fd9bde2c6407a865d041e004c22e899b04221f04483893b0bb224c46aa812108160a1c2648aed09fa039421788010be629f407e4211824e056a090c9071aaa13ea07ac93b073203d409687e10652085c628855d0ae605ec1a48121120e2f7c0398487090613ec07ec02b08160a1c3f980fd087e03cc085850c841f08e41cb897a830717cc466893d12a221fc4a289650306252a104c50712a5081623c86bc83c7151400a41af835e08fa0a3cc570029034e09780148193150c5ee8ce31ab5024e0ab837880cb061c1c283a8803726740694015878e09f448b801b1116024c45e8915002a2cf445282f300ca243430f80c90db6350c4d4833119b60b0c24381b5145903261e38093117a245400d888b167a2294032890d04fa245c30f82f30192) (ReplayFast.packedGroup 6 0xc1c1098057003a2a742ab812901b60b4c1b98361054e022427a862f02de0a0c022816b10422c2c550810f05d6082c027404380861b6c312855701ce011400a81770cba17a20fac01d153a07d41fc855706c213d40b980e71b2d07d602b801d153a0d8428880898aae022415f84f08157252c1c088ae80af00741b08d97153a155c1b080e702e6015a044c0ab09e1015e2ab84f5053a1224677401d83c600740f180570c9e08b202bc1e3045a02240fa80570d7e13d42f983d905ba06d458785ab0edd0a0e00a8b6b02b507d62a7850309e102260f180dd011205c639589650d7d0226116854f0a060224055c17302e213b2044c22d0a9e140c04480dd015608bc3f786450576131c0fa422d83c608b400ecbd50d7e186415080dd00de010c36d82dd05b20c1400e8722845b1afc35e8393045a0a0c15586da845b1bbc6e186ef040b09ec636415582aa08b202bc20500ae1b6a094c0db0251007600e855085ab2d3c0b942d3953a0d8431983ff069613d215fc0e702e5015e31484790786015c35f806f00e20b4c4f342b9895e227215bc8cd05fa21fa094c3f902510aae06e8964854f078c30e864f0db60ec467784890e7d03ee05b80fb0b1a2192151c29d17ae00540ad847b0b150a7627884f50b1e11ec022429593261702145c63700e6267427881530d7d081e57082068513078c35f82a10c4a049c0a384a504a62752143c1e305422f545e242858a7206460c8876485071444278427d81e6011213bc0e70bdd09b6093826713fe034a133c0f10bd109964c7825d8466381c129814b16190946295852706a2064439c42498a4e25fc27242438506004c097804481eb03cc0b680f4847f17a407380728477049c0ad40f581ea03cc116c1210089089e0738044843f18f42f4420986de25ba042c2091a96021423b83fd0ba216fc0da8955016e0b1c31542098412352c04284770ba20ff44aa8bd7142635c4015878b1b2d08262e88208843b13444a5421b81fe1afa10bc0ff00890846069815a841f0c1c3ca41018c7a27da07ac0f5020201ca103c121002507d6090859a83e703fc4f441f187aa2fea0e6c15100e507060a280d30d7e0fd466d41858b9e2a6c0e0812701a606142dd809f090e01120e0c5cf02b6011c0a88143030a118c23a8073093a0ab431641bb972a16f42e0812d01a6052c2e883d11b7a004a0d8c1b1197506660a8819883631aec0a18cda835f050c35f41a597ae2f9a0ccc14300e5065619687d9035d064e0a1809682fb0d8461b89c701c20b6416e830518dd05ee35d86b902861f120bcc52b167105ce0228e09002905c65b587191622056a0b7cb6b08f62d3c142815b078610c40a48a5e8227141c4e740e981360ea205ac7851616056a04dc18d030e026a043c08711e1023e60a8d26807b138429283c2805f19c42378672800b22ec0158b2f1186220c17c8855005e001445b85d3009a14242698c55119a215432684a309562154284803d14a213fc46280e50d56066c4dd40058056220c5fa82f9118600bc5978855007a001201ac505016900164668a21150610440b385cb072a0e6c0028034807b102c3268481117500be461802f116e231c45d89f70c862332017c02f119a230c4ee88c6805f00ac44182f910aa1424017816f005e0ff446083d911060be442a8b2f009a00ac205808f118e00ac2d485f30c0600f42a784af0d7e336c44e402f8056220c17c88550a120bb4597804d1186102c45c802f002212bc44e88cd0c6a2e242e481e500a20f6427180b7057e044c2d680ef1182073407440518a12013421e8c41099a131c0288cdb0c8900be0158b2f11060be442a8509081600bc4608171117215e43ce801119861a9c31a80f107ae0f6416d810482e30fbc0b7c8cd13620f12066c561019905b603687e4802b148400a415b8a3a0052092c1250029055622c801482a3152c00a414b8a2e00520a2c5150029049e0938014825b04b400a41438a920052097c573002904862b880148203150400a40ff8a7e005207ac53d002903ce22e801481e3117c00a40e788ae0052066c6430529000e00182f48197009c18a40c98f2622c205ec289071102d636682768157140c0c9409f8b9e0cd202bc47900ad009601280e68133009c16f402980520a7204bc3070375024e283819881231744155408f8a06285a041c339127101e6708894e80b333cc4a0403f807e21ea029ca0d002100be1f88c40805700bc17988c3005e0bcc45d8053005e0bcc0158a21116d014e01782f301fd011628d8014805701140158014808b00bc179805900a6079401782f300f201140178b2f09920bcc17c8855117601341768091180a141c45c80ff095e13ec44e840b087e0f6426f84e30a4a02dc00a810f034a05140a78594808b014c59781f50106079401782f3008a01e64668b890b910116597805303e600bc1798045007a1a7403c8399113901e601e869d113a06c400a4053805e0bcc59782f910aa0bb402982a700b20bac03c8013008a0e6401e869d113901e61768b2f005e0bcc17c885500b2014c02683e9043a03fc45d809109923014283808f039a22e427d840b087e0f641f883fb09c601cc05b80790029023e01782f305f221541768b2f009a014c264821d036a0fa44608e110d3216b4465801507b21ef418e843e80b3039407f84fd1175)) (q (ReplayFast.packedGroup 6 0x8406880c107060e041c2837b000603e408580271152228c3cc8107113d009e0018579004e1e8446b88d101fe23644d380df110a0554094cb7d0243330c08740df86c205f427782a0804f037c2bc86a7004d041e1f281068233074414883010ce1041e20882db03a20c0415940f98c7a190c32481d111da03e44548799113e0f9416d830114350086060802101b203f2010c10701be03040688107021615e435386a11986008407f80270f4223446498469021e04d464787b105e627a4442410f85660a44303810d835a19ca013ccc307ca262c50d899f05b614dc30380270321042e00188cf11ca27dc4764109860201241488674820f030431e80f901fb1a8401040fb8f6208fa07cca1101ea04bc090801304720e5c4c140f581fe085c07380f119b601cc10881270f21034670e8003018203441bd838507062b6406c88dd11e215e449683e511e21a9c481841109be0b6c0ce87650a6e119466d80f900e5034600180c101b203d406888f081eb0bf417f82f310f2217c44a836101b7025c2a9811881a3237449683e50bba1a9c64780d109bd036630f80f501fe086c12180e719b5034649688dd0f7e267c42483b5194a0a62060c2051b8502d607e81f2812b076c3dc401d860e006e11b80e115ad000e001801b012a007430f86f517d21b6a00ec01d1ae1025600e8db70036025400e894f11be00742038938803b007406c82b8803b000c05a862917d203640688003016a007400d80c1116a36c451285cf036a186c6cb40c18036036406086a1023503660688003016a18a400e801b0056078c35f833119b60ffc27a80b70529034606d801d05c102d600d80030db61bd42cf8d9681130d0c1804003800602d40688933003a01e444d88b5119a0ccc00d82c5016e253c0c080630cca36c40fd892712122e0c19987cb09b61a9c0f184f10a0e21940c78beb067a022414f837d0abe0902068c0d1016a382a068c01d003600ac05a800309b61a9c0f18d9701820b844d5802d18921a8430c88a3113a22a435f84fd03aa060419880e501120b0c162817f031e20a405b878910a503063508e12816b0344001894f0036249c46687cb003a226c26d86a703c6030406c8865031e02d41bd868901f62bda068c01b012a359c00d800303c6036404a801d0056136c35380c101b603442d780b506f61a7c6b1863503aa10e407dc34101110366283811309e2336c06c8170816b02540f1801d01f6336c1b283f9022613d45eb880d016903ee0f1817101f3049c19440db8036025400e862a812b078c41c80950db5034600d8c488183078c00e855d02b6049c0b8836319b60fe416840a984e234aa044c58317b20a1201ac089117d000e0018d9703c6000c01a801b003a29fc30c86bf066204c41ba8a5f04ae098410984f509da02dc288810b021a1ed433d82210dd23694458888100560b2a001c1e3006a000c04ac6190d7e01b466d407588aa17a2036c0e7002a0116136812d0cb9000e6b8806d128a007444d801b005624cc47187451212249c46687cb09b6015c0b8833119b6119416280b709e213d42888b4f01ee0114001855d081a2d445dd80a880db006c1664057824e0a0c27a84ed01b2144201ac1e3006a006c36d80570fa21ae409887b080af00743fd403580361b6c03188391ace078c00e801b0db61af419887f909ea02dc41c80da8037006c01a801b00da015c314872e80db1b342a78503029d015e00d8057169e26142a7801d002a30bc39781490c620dd202bc01b0a9e13d42a78c2f0e221cba021c00505fe068200dc043003a006c6db801d0086006c2818a15016e00b444d88cd00f2065a00dc54f0a0613b41f783f9142a284c66d86bf003608b4068806d051601d4131825f098e0484022859b03e204240838443198a175a00dc4ed07f2006c5eb806c8087010c027c905128e253c46f89df1271010e021854f009e141404a858d02be13b406880d90b6616dc6748771161206ca027c04f0086015c2a78bd50662007444d87cb119a01e44a5890911c6219449e8d1f082a0b141ec80c10852109c07d80f9096a12ec1d483ad0a0205a4148404f809e00b2055c6a116a602aa02bcd97009f010c2a7804f0a0a05ba027c043003a167c2a7804f17aa1afc02b80fd824e26f2021c0430a0a153c2c684ed169e05cc2a780430a0a13b44f08b4f0b1a02dc00e820b002a048403a833119b61acc1f981f501b718d407e862a80eb1afc03a86448087043c094854f003a036c09883750f62095c35c821309ea162c021413182a6052427a8b4f0029036e2a787d102622d3c14380da826305cc022858f09e1043e094801d1072153c027810f054104a600e816b0262153c00e87fb0b1e04a402b4131803a153c098804f0d7d0556179800482632ac42a7801d009e0554038848909ea2f5c406813082ab01cc12c832d0c8a2f5c0aa8550845b20e4089835719c1084e5a785ee84172d8402241f581ce0a7460380d082df13b40af83ff0b6633820a7c4d31896168c0a78c2e80db336c1458c530d7d006e5eb806d02a60d8c406801a80db0a843c8806d003505ae2a784ed142a2f5c1414129808a2f5c57e410f828e049c5a780db8b16056a02bc15b0506162a027c54f19b60a8c4be8aa90afa0052021cbd702b5007600e8a9d00ae010c0274089924e0e04453404f83ea) (ReplayFast.packedGroup 6 0x3f44a740058042001400c801b1b2e009430f82ed001a001c0d1806f0aa613341fd883b091a01a422a80ef05d602f40e3402580f2055466c400d8ba210dc0ec859302a616744de800c8033006c0028021004a187c0198019007e2cbc5fa8896804b35c400d8005004a0554315402585da0d8416b80b50329006e00d894f004e382a00dc0050042000c01288cd11ee252c01380430c3e22d43e585790d4e03fc10d801b06622a7444d8b7d058606d430d8a2d0ba20f6443f84df16ce0a0449f807e8087365c013c003004a23dc48488cd000a009c01040338c3e174455d820c804f252c3e584230af203644a2821d127a29dc4bb89a70bf6009c149829b10fe28cc44d8279008601dc2f985f904360a4419880310066085427e4043992206b2019c87f0f9615e427c82c102c6058405683a904060cc41638a6b043602dc43289bd0a12066c1ed4027805e19cc03e8049191e1d5c018827103a1009607e800501b203f431a8005003a02bc2d286a704f61a7c3dd8901126a11a438680250c562df415985f3127e086c1b48331008500961b081f30b2607e200ec0030811006e26683fb01a1001600d8021000600144a788cd11ee24cc00e82ed00f20adc17f88650a12013404b8553099a189423f83d9091a10f422a8082803b0014484801d134e24f200ec01b000a24cc00e8027116a000c4a5890911ee23343e58021084615e4353803300f60dfc647804f10fe24f469587830402017444d83331996330c012405d860a11fc1ec83e7026e1ca40f7822501fe17cc06f83c2809f296c14d808080671f2c211857902422dfc16d8c8f00ba226c1ec837d0536077443f86f3006624f40c485c710ca102c2848097009a0562013c8b50006252c48488f7119a1f2c01084230af21e6c49e8647004e21fc14d805d009e0dfc1d5816102b9017619b8c8d0759013e0e8805100ba013a013c579116a23dc3e586a7004e0dfc647820100e2226c1998cc305020ad2038c5790d4e0c1423f83e701fe0a0433483ba804f07ec2bc893d0c8e242447b879b0c7a1f2c211832103ba074437980710066009c1ec83e7009e04d45bf81890f62226c4328509012e01342a984cd00ea123421e808388a2108200ec005119a253c00d801d00f20adc17f836101b6219200ec005000624cc4a5801b06321774353801d11ee1f2c380827919861a94099401d803a226a03fcc91152101c66478301147206e2002c00501f900263d880fb00e20f0a002c005120a0024043807e8103181c03e407f912e000c479892f128e23243e18021127201fc1788bf510c221ec386802100360bb4284804d022a020c5fa84690101020e07f82690106177a040c701010201443968343018e0b240de81ef13b1020e2ae827d002501fe49c870d0f86108c2bc8469025101f6017810c80a3079c0e88137060228e2004cbd3000b0c6400d857900061a9c004879d1172231c460801d000a220c380801f04f2330c0de828100f9002600d85dd0d4e02ac06080a5010e00243d988fd111e0554234892904f21c34159893f06d20d04021c24f0585002604380a5018202ac00d8021084615e402187a9111205545be88ff0b8e1724004807f134a125c24883010d962d54339870b073e30f2004c5c90b8e014403d83850d96058c0b38161015a0eac0e4829b06021c2c3a581ef0012106a028c5c90112177c152856d0ed20c02021c021084615e400189fd08d2330c06182ed0086020c59785c70e1a2764205810f03ca0b6c1ec8050818703fc00189fd0042108c2bc86a701862244386810f026a323c16d87b106f60f6456c807301bf1334068c0e70919030e3808b7d027e043c1408717079e287c5c780ec814b03040558021084615e400187a511d62394043888702aa1c0423488ed0b921c340448383052619cc017813881130744052839b044a022466540c1815600843218087018224a43248643084615e435386c30d8a23fc3db8bab0106323c38084fb1986041409f83df1939030600188ec8157006c2ee857900061a9c3df88f1125a021c44a8155034d021e00d801d86c203fc0f982a10c4e049c07a87d9040d006e6cb80210af2000c353801b003a021c4a2894b0bea24ca043c01b0d4e000c2bc8021003a35c428c8155010e02bc3b789c10be615e435386070c0a0abc07f828114ae0ad200ec319084635c400e894511ee252c499890909a224f444d8d8700ee17242d582ef07ce06a40e282a50092030c3ab401d8b2202bc3b78635003a1024338866f08d20a4c64880c0803b27f4320881102aa1c0466182790b5616a41408272803707cc1b080030d4e2ac400e8945129624cc0c18a85036a331c16b83130035007601080030c6a108c00e859104f62ac42f9857901560dec1c28383186e096403984650cde0306177834c815709ec2bc8de70cde19c42348c9319220a4c1a6401d956217cc1b0892d0b5606d4663801d05ad013e3ab810880330d844f4801902e90086010804e804b009414084e080430084484800311c60304055893d0c3e03446dc81010bd1034601080c10156187c4668a2d0b7606d42ed81d91136289406c88b481570084001893311ee252c471893d07922422013c27511ee1f2c48482db0062074418085a88043008445b8b89117627dc46140218182009c010838101b2227c05588aa804f))) (q (q (ReplayFast.packedGroup 6 0x3e006800700861774332800500061a9c0078381006a36841c1879911420164015888111562fcc02986c5198606042e48137053201ac01140538ac21b24029405980860e044508381008622ac1c283830c32384c36285c7008a00261e1804f01ce002432e81770029011656f85251a72006a004c3c300de002200dc1510286092c02f400f801a001c02186190bba19940028045001e016401586a10d4e22a44408799040232e4661801a80b30164022800f001a001c002805d05fa0bfc35080430c3221a4429809701ce01442ae821f0d95017602186a70d42017202fc1d1135e330c099405d857a22a43cc82011986384c2ef86cb15be194c13f80e880b30034003804316b501460a1804f8c32008601083c2808b003400380430006339a021c619008a010c0a1806c808723ec66d8329065a0e64119801300e603cc0a88146808300840e6815a804b2cc40124033831a0cdc1d4402581320a642d540238e52017200dc2990b520bec5e8884c8033149c34b40079ae2365c18c80050032247c00188ef118a25143dd800d000e18a44808561126a008c015889309f62b7c20c841511b6177c017801b03ce21dc39381bf045206ac123402393d214940a18a5d041e217200ccd970d3e006449e8909000a249c46687cb001a001c31480230056226c5f9886f004a2884471801b10fe34a401781e7037e093434b8136805f18445e88164803717343148a9b00361a4c0e085751be613242528691002a0ab40cc402590de2fcc3e5855d0ac6006c43f8d2903ce077437981bf049a04dc12384df143e0f840f481b71735008e006862913d214940a8814309c20254039401d83321afa00dc629030900660018de4800f35c4001801b000a249c4998945119a003401280070056226c49e88f70f962b7c00c87090bfe1d14332890909fa288443788e303be161c0c3818f0136008c432865110fe03b402685c90ba60c342988140800f0094001801b11ee00144938945119a00340138d970d462424499893d16620af456f87cb0d4e21bc0038865005e21fc0958d29026609fc0b281d0800f24f4437893316622b7c3e580070039009e00188f71266233400682ed056e0bfc4328097121211fc27d83d90942102c2e9804d0f3d0096001801b11ee00144938933128a23343e5800d0cca24f42ff8d970d46009c015862b17e61d1409b80230de200944848bf300321c6c3a285ff027e158c019811d0ca20e542e4878309f207b405681fc804f001449388cd001a000c01382b705fe00bc432402791ee24cc42c86a3127a17fc3e58665004e2194017887f025634a448480338ac621bc0cf81e701361d7c126803a804f0af447b8933127a17fc3e586a7031e05e4013827f026e242404782350eb500be1b083131b4633ec16b80d702860102013c6010b89008e5988bf305ee070c02f813f018a16b4161875f0de61374011402587ca262c515857b15b500760c782cf0eb5006e6d7876f000a006c001800d0cca102400e869f126a177c3dd8adf0d4e240426b886f16620094449818105321f7c07580d4804b000c002801b003a10246cb869f126a177c26b89011662039456f86a1004a1b2c2e4837b03ca05f418382ea804b0af449a800d0d4e1b1401282ed05fa016467d819305d1009643787bb04021f7c13f8164803317fc00c401b801e15842c8400f800a3122006c0050db6003c00d800d1b6d00860a18226801f003449c892f000623cc4a38005124623243e18063120a3514010400d800a1b6c031800f001a006c350889c801b001436d800d001e009431e8003022200ac30f86b90a4a26a40ab833100c6312403286a10036339c457879911020dd45f9824504ae09844c781ff0cc60324134823d190d009630f86b91352055c2f585e904ae25f4039400f801a001436d806300061a9c012879d117222fc46388c11712230c506802b1106276400786a10d96007c13882b1037a070c666400f8e0227642b285670d42007c5f981bd00a2003c1358ad4804b00342ee80050db6018c00186a7006600ac4f68c49009e009401380431252223c5f9802f0d960e8c2ef838500e212dc0f3823d0522032c640402f97e615942b386c7197a01a41498345005e0da2034c1e700d209344bf84de80e3149c25e8c8680d31f6c1488dd7068204ea021c003000a018c00680330056312436d804f004a010c013c02711d5009662489ed125a24dc012889480bb29c40f740538b8e1594661813d03aa306c09b82990e9a26242d4402591e2354448185df0e1a0092027c00500c6003436d80530c861a8402788aa80a70014031800d0db61a84457804f85ce05440a18cdb148900966a8890314422b7c5988c1b03be0092024c61f0bd617a43f58db91459010e00680050db6018c506802b00862dd44e080490d962b7c1c28383023101265ba89c10ace0c6c0ea86c7052219aa021c565096e0e8a019c00d000a1b6c50640278f4a23942b084690d960e8c029838316ea12dc015888703ce1c040ea8136804b026c2c3400d801a001436d801b1b2d003631a800500c602bc4f6800d003a1a7c480892b126a1584010cadf0199007634f891e803732ec0d8815113790036002801d00c5001e01881e104ea02a2002c005001a001a00cc7450265001e0038d96801b1b3407f8a7e800f2614002c019000a) (ReplayFast.packedGroup 6 0x1400480171b610026003894b12660014493800d11ee000c00480f711361f2c1ce800f11c60134484893d001617cc00f8525002e000c185817b005e1afa00fc86f0e022cc45f98b8f09be08c41ef85630071003e3e580ba801b001c4a58933000a00740048007000a000c0f180171b62003c0304009800a001c44d8865001223dc17c894b12661f2c006800a80130014003894b1266002400ec9450bea002a004c0071136219417c8005000600740f18009001617cc35f810307f21f1200ec01f0005003e04981130049003606280b918f1001e001800d000e003c1b581a30c6606ba007c00d003a02bc0078e1c803b0084003800d000a000c00e8013004e1ba47098b5b0c860c2c365837b0b9207941758cd11145009e002800d003a004c0038003012206640168d96803b00ac0068005003a00640138d96803b00ac002800d0062365c001838d0f16049c00e865f137a350c0cc8143028a075c517822f037500c630f800f006200b6001861f17aa1f141b6836f01ce03ec6f084031be609f2013c00f0bb61612007c61f0006003c0cc8143004d00ae003800d03c62f3400280151b36078c6a18057137900560f1800300362f543e283ff01ce1a12003c00d0006001c00a836b00ce076c0cc8bd5015d0056003800d000a005470e8019802600ca00ac0070056003401180ae800f00340028003005a001c04e846700ce0c0c07081d303b6066400a815b094a00dc58580b3051d001e002800d000e00646cb801380061e2c00e8127025a26f46a18199029608ac117801301a6107c57240198032001c0068d970067000c3c5801d024e1fac4de8c2680330064003c005005a003430f80170046001c3748d691102229c42980c5006600d419f8bd4806b000c19887c507f60a52019c869110203143cc85dd0b4a1a9c024889f0c7a281425f8a4f0492062c6eb83688047005c00183090066174430d81d70332008a019c61f000605ec025802f17aa00c60cc815102860ddc6dc84010bd2378420184ad0f0e011a017c0030f8a0db41dc827701ce028c2b78218805b0034227802b801a001401681e3000606943c5402784ba03cc0b6402384122f5200dc61f00060c5c030400d801a02bc00686a1002e22ba006c00d00361dba00cc00500450036001800d00ce006c00c8c6f003a1d0a00cc00d004e006c0018067039600643a140278006019c233836b09de1ec4150802718de00ac0e785ef08fa294a015cc6f019e03c42f7402780060dac27781930541006e3508003001a019c0da8467016e0dac00d8c6f003a16ac2f986bf03c6050c01e88a0803b000c1c68c9a8037000c03381b506d62fbc2d585f300390066001838d011a0062006c00d1b2e003400d800500061a7c49a84d713b2039408b400d801a005c3a1400d8d4200340028021002e000c1ce888111421e64455864313b20ac439e8e1311461b2c0188271070d00963e282a080430014624401b80361a8445480170edd006e0028021004a001c374801a804b0014010802384f6365c001830906b60e343c58995024e0ef40fb8073051a050c51d4021800a0084001839d0d4e31244f680170d421c9442988811142287c380825080430084006876e803f1e2c5eb801e801b00340164021804200b2004c5110011008600280030f162f5c4ca801f004600840034023800a000c3c58bd7003e2654010831900350086001838d06b60c240fb83bd04f626741468add1a85007e001878b071a0d6c55c8ad9133a0a8427a806107de048a00dc9af00060e74353869f0c5635b400f40198006258c56c80e10115005e007800302a2050c3d8807304660992007c00306b61afc150814701e617941298c9a801b000c1ad81e3051208ec150400983c613b416a84f0800f298c01f400580061b64001822300061b440038933128a001444d894b00061a8c60e88b510fe0c241df400780061b4400186a10d3e22b41c68054800b03fc1a78003800e003400280030012010c00780190dd2005c4584019808618642e78a9b0b0a186c2dd82a90ade075c1f8809f01e6054409286bf00821f7408f8574802f000c00680070012010c00780050056186445a889d114e220470988a3005e22ac2ef88a117e622ac3cc88a30236006443785cd03ce186c09b81b51901003e30c81110142173458280e71b720f0c41981cc801300244a7800d000e010c705400980120034003804305710026006800700861774332800500061a9c00787cb11ee249c49988b5001200ac44d818116fa0ccc16280bf03922cc414c4009800a003c493800311ee001c499800d008622d449e802300420dfc1be801715be002429280450036160424a85c6801318640044017808622d41be837f126624f42ee86650d4e1574027852502a2050c0398245002e171c24b80a703a2006c3a9875700b606343098a1b0075005e24d80168047003c0068007056e0bfc01388650aba014404b4021941a23dc4998043116a00cc10080210046149435a8a5d10ca0c1c4c382d8804724cc3e586190bba199435383c308ca039c14c85a907b230c42504021926624f41008043116a00cc15e87cb0c32177433286a70aba008469585c7092e013c4da801b03d607b401240218aba283431e8267004205440a186b500e6008c13783ab031e219418380e305ad008e24d89b500bd)) (q (ReplayFast.packedGroup 3 0x18c44b28199141100060018005000e252c493800906d6002c2d2800d11ee003c43f846700ce02dc0ed819917aa1afc4848e21128a08744de893d14ee0f2c260829704922e3409a80010051003e0058003013a0022006c00b089e0022005c00300120dac0028007129624cc23380b7001a23dc00585f301621afa006c00300ce06d4233836b0726037454289450f620a844ce843504aa096c4c7814c8013001c0028009001a00646d8400d8012001c0028003001a003c00988b5002a02440cc802d1479005600380050012003400780130046365a007c0311b85003600a8dc300360212004c007000a252c499801d000e) (ReplayFast.packedGroup 0 0x88001000a000a000c001129e00046b38001002e382a002c6cf02f6))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2176902 : (runProg 6 (evenMask 217) (s2176902,get4 s2176902 0) p2176902).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1.H3 := by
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
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z255 := (m.upC 5 0 [7, 13] (by decide))
  have Z256 := (m.upC 5 0 [7, 21] (by decide))
  have Z257 := (m.upC 5 0 [7, 37] (by decide))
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
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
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
  have Z448 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z450 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z451 := (m.upC 9 1 [8, 11, 41] (by decide))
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
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z487 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z512 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z529 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z538 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z558 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z568 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z592 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z604 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z607 := (m.upC 12 1 [13, 14, 8] (by decide))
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
  have Z691 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z695 := (m.upC 14 0 [15, 6, 46] (by decide))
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
  have Z739 := (m.sepC 15 (by decide))
  have Z743 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z745 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z775 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z778 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z781 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z784 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z847 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z849 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z852 := (m.upC 17 0 [16, 21, 49] (by decide))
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
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z899 := (m.upC 18 0 [19, 16, 22] (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z911 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z925 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z926 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z929 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z935 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z954 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z957 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z963 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z993 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z995 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1005 := (m.upC 20 0 [21, 22, 16] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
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
  have Z1056 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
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
  have Z1116 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1118 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1120 := (m.upC 22 0 [23, 6, 54] (by decide))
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
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1190 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1191 := (m.upC 23 1 [22, 21, 31] (by decide))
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
  have Z1269 := (m.sepC 25 (by decide))
  have Z1283 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1306 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1309 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1316 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1355 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1357 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1366 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1368 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1369 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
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
  have Z1402 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1403 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1404 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1406 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1407 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1409 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1412 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1413 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1415 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1418 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1437 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1449 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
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
  have Z1485 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1486 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1487 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1488 := (m.upC 29 0 [28, 25, 61] (by decide))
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
  have Z1531 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1533 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1536 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1537 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1543 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1544 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1555 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1558 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1560 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1561 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1562 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1563 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1565 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1566 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1571 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1572 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1590 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1601 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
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
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1773 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1842 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1876 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1878 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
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
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1976 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1977 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1978 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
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
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2352 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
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
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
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
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2723 := (m.lowC 52 0 [53, 54, 48, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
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
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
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
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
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
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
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
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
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
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3621 := (m.bitC 32 0 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3865 := (m.bitC 60 0 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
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
  have Z3924 := (m.pairC 1 1 47 0 (by decide))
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
  have Z3937 := (m.pairC 1 0 62 0 (by decide))
  have Z3938 := (m.pairC 1 1 62 0 (by decide))
  have Z3940 := (m.pairC 2 0 7 1 (by decide))
  have Z3941 := (m.pairC 2 1 7 0 (by decide))
  have Z3942 := (m.pairC 2 1 7 1 (by decide))
  have Z3944 := (m.pairC 2 1 11 0 (by decide))
  have Z3945 := (m.pairC 2 0 19 0 (by decide))
  have Z3946 := (m.pairC 2 1 19 0 (by decide))
  have Z3948 := (m.pairC 2 1 25 0 (by decide))
  have Z3951 := (m.pairC 2 0 28 0 (by decide))
  have Z3952 := (m.pairC 2 1 28 0 (by decide))
  have Z3953 := (m.pairC 2 0 31 0 (by decide))
  have Z3954 := (m.pairC 2 1 31 0 (by decide))
  have Z3956 := (m.pairC 2 1 35 0 (by decide))
  have Z3958 := (m.pairC 2 1 41 0 (by decide))
  have Z3959 := (m.pairC 2 0 42 0 (by decide))
  have Z3960 := (m.pairC 2 1 42 0 (by decide))
  have Z3962 := (m.pairC 2 1 44 0 (by decide))
  have Z3964 := (m.pairC 2 1 47 0 (by decide))
  have Z3965 := (m.pairC 2 0 49 0 (by decide))
  have Z3966 := (m.pairC 2 1 49 0 (by decide))
  have Z3967 := (m.pairC 2 0 50 0 (by decide))
  have Z3968 := (m.pairC 2 1 50 0 (by decide))
  have Z3969 := (m.pairC 2 0 52 0 (by decide))
  have Z3970 := (m.pairC 2 1 52 0 (by decide))
  have Z3971 := (m.pairC 2 0 55 0 (by decide))
  have Z3972 := (m.pairC 2 1 55 0 (by decide))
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
  have Z3999 := (m.pairC 7 0 47 0 (by decide))
  have Z4000 := (m.pairC 7 1 47 0 (by decide))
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
  have Z4013 := (m.pairC 7 0 62 0 (by decide))
  have Z4014 := (m.pairC 7 1 62 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4019 := (m.pairC 11 0 31 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4035 := (m.pairC 19 0 31 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4038 := (m.pairC 19 0 42 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4040 := (m.pairC 19 0 47 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4050 := (m.pairC 25 0 31 0 (by decide))
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4053 := (m.pairC 25 0 42 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4055 := (m.pairC 25 0 47 0 (by decide))
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4077 := (m.pairC 28 0 31 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4090 := (m.pairC 31 0 35 0 (by decide))
  have Z4091 := (m.pairC 31 0 41 0 (by decide))
  have Z4092 := (m.pairC 31 0 42 0 (by decide))
  have Z4093 := (m.pairC 31 0 44 0 (by decide))
  have Z4094 := (m.pairC 31 0 47 0 (by decide))
  have Z4095 := (m.pairC 31 0 49 0 (by decide))
  have Z4096 := (m.pairC 31 0 50 0 (by decide))
  have Z4097 := (m.pairC 31 0 52 0 (by decide))
  have Z4098 := (m.pairC 31 0 55 0 (by decide))
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4101 := (m.pairC 31 0 62 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4140 := (m.pairC 47 0 49 0 (by decide))
  have Z4141 := (m.pairC 47 0 50 0 (by decide))
  have Z4142 := (m.pairC 47 0 52 0 (by decide))
  have Z4143 := (m.pairC 47 0 55 0 (by decide))
  have Z4144 := (m.pairC 47 0 59 0 (by decide))
  have Z4145 := (m.pairC 47 0 61 0 (by decide))
  have Z4146 := (m.pairC 47 0 62 0 (by decide))
  have Z4147 := (m.pairC 49 0 50 0 (by decide))
  have Z4148 := (m.pairC 49 0 52 0 (by decide))
  have Z4149 := (m.pairC 49 0 55 0 (by decide))
  have Z4150 := (m.pairC 49 0 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 0 62 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 59 0 (by decide))
  have Z4156 := (m.pairC 50 0 61 0 (by decide))
  have Z4157 := (m.pairC 50 0 62 0 (by decide))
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
  intro h44 h45 h52 h58 h59 h61 h64 h91 h122 h123 h125 h188
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u45 := negOk (f:=f) (i:=45) (fun eq => h45 ((cell (p:=z) (x:=44) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := posOk (f:=f) (i:=61) ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mpr h61)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u27 := (R u91 Z1322 91)
  have u57 := Z2912
  have u121 := Z2913
  have u49 := (R u61 (R u57 Z2923 57) 61)
  have u41 := (R u61 (R u57 Z2924 57) 61)
  have u25 := (R u61 (R u57 Z2925 57) 61)
  have u113 := (R u123 (R u121 Z2936 121) 123)
  have u105 := (R u123 (R u121 Z2937 121) 123)
  have u89 := (R u123 (R u121 Z2938 121) 123)
  have u124 := (R u123 (R u121 (R u91 Z3029 91) 121) 123)
  have u127 := (R u123 (R u121 (R u91 Z3038 91) 121) 123)
  have u115 := (R u123 (R u121 (R u91 Z3040 91) 121) 123)
  have u107 := (R u123 (R u121 (R u91 Z3041 91) 121) 123)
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
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u142 := (R Z3452 u207 207)
  have u145 := (R Z3477 u205 205)
  have u148 := (R Z3512 u211 211)
  have u154 := (R Z3564 u207 207)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u161 := (R Z3621 u205 205)
  have u164 := (R Z3656 u211 211)
  have u166 := (R Z3672 u207 207)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have u184 := (R Z3828 u210 210)
  have good : Claims4 f s2176902 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z3974 u124 124),(R u1 Z5 1),(R u1 Z5 1)⟩,Z963,Z1741,Z2760⟩,⟨⟨(R u7 (R Z298 u5 5) 7),Z4049,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,(R u71 Z1150 71),(R u70 Z1944 70),Z2896⟩,⟨⟨(R (R Z552 u44 44) u140 140),(R Z4127 u107 107),(R (R Z552 u44 44) u140 140),(R (R Z552 u44 44) u140 140)⟩,Z1395,(R (R (R Z2195 u44 44) u59 59) u171 171),Z3380⟩,⟨Z743,Z1538,(R (R (R Z2456 u44 44) u64 64) u176 176),Z3868⟩⟩,⟨⟨⟨Z35,Z3992,Z35,Z35⟩,Z1003,(R (R Z1798 u107 107) u115 115),Z2785⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z4079,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,Z1190,(R u71 Z1994 71),(R u61 (R u57 Z3118 57) 61)⟩,⟨⟨Z610,Z4143,Z610,Z610⟩,Z1457,(R (R Z2327 u105 105) u125 125),Z3488⟩,⟨Z786,Z1590,Z2486,Z3915⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4008,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R Z1054 u69 69),Z1849,Z2808⟩,⟨⟨Z433,Z4095,Z433,Z433⟩,Z1286,Z2033,(R Z3210 u122 122)⟩,⟨⟨(R u6 Z653 6),(R Z4159 u124 124),(R u6 Z653 6),(R u6 Z653 6)⟩,Z1492,Z2359,Z3611⟩,⟨Z858,Z1636,(R (R Z2592 u113 113) u122 122),Z3932⟩⟩,⟨⟨⟨(R u70 Z271 70),(R Z4029 u124 124),(R u70 Z271 70),(R u70 Z271 70)⟩,(R u70 Z1100 70),(R Z1900 u69 69),(R (R Z2854 u115 115) u127 127)⟩,⟨⟨Z469,Z4111,Z469,Z469⟩,(R u91 Z1354 91),(R (R (R (R Z2140 u41 41) u44 44) u58 58) u170 170),Z3319⟩,⟨(R u7 Z695 7),Z1514,Z2388,Z3743⟩,⟨Z896,Z1704,(R (R Z2723 u49 49) u181 181),Z3953⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z3978 u127 127),(R u1 Z17 1),(R u1 Z17 1)⟩,(R (R Z977 u52 52) u148 148),Z1745,Z2767⟩,⟨⟨(R u71 Z308 71),(R Z4053 u107 107),(R u71 Z308 71),(R u71 Z308 71)⟩,(R u71 Z1156 71),(R u70 Z1950 70),Z2903⟩,⟨⟨Z565,(R (R Z4131 u107 107) u127 127),Z565,Z565⟩,(R u91 Z1406 91),Z2267,Z3386⟩,⟨Z751,Z1558,(R (R (R Z2461 u44 44) u64 64) u176 176),Z3901⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),(R Z3996 u107 107),(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,(R Z1028 u5 5),(R (R (R Z1823 u44 44) u52 52) u164 164),Z2790⟩,⟨⟨Z368,Z4083,Z368,Z368⟩,Z1198,(R u71 Z2002 71),(R u61 Z3166 61)⟩,⟨⟨Z618,(R Z4147 u115 115),Z618,Z618⟩,(R (R Z1477 u89 89) u125 125),Z2341,Z3500⟩,⟨(R u1 Z795 1),(R (R Z1610 u64 64) u160 160),(R (R (R (R Z2562 u49 49) u52 52) u58 58) u178 178),(R Z3919 u107 107)⟩⟩,⟨⟨⟨Z163,Z4012,Z163,Z163⟩,(R u6 Z1071 6),(R (R Z1876 u5 5) u45 45),Z2814⟩,⟨⟨Z442,(R Z4099 u124 124),Z442,Z442⟩,(R (R (R Z1294 u25 25) u58 58) u154 154),Z2043,Z3231⟩,⟨⟨(R u70 Z667 70),Z4163,(R u70 Z667 70),(R u70 Z667 70)⟩,Z1497,Z2363,Z3641⟩,⟨Z872,Z1640,(R (R (R (R Z2616 u49 49) u52 52) u59 59) u179 179),Z3936⟩⟩,⟨⟨⟨(R u70 Z275 70),Z4034,(R u70 Z275 70),(R u70 Z275 70)⟩,Z1110,(R u6 Z1915 6),Z2863⟩,⟨⟨Z481,Z4115,Z481,Z481⟩,(R u123 (R u91 Z1368 91) 123),Z2158,Z3324⟩,⟨(R u7 Z706 7),Z1519,Z2399,Z3750⟩,⟨Z902,Z1715,(R (R Z2747 u113 113) u125 125),(R Z3959 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3982,(R u65 Z23 65),(R u65 Z23 65)⟩,Z990,Z1751,Z2776⟩,⟨⟨(R u71 Z312 71),(R Z4057 u115 115),(R u71 Z312 71),(R u71 Z312 71)⟩,Z1170,(R u7 Z1965 7),Z2908⟩,⟨⟨Z575,(R Z4135 u45 45),Z575,Z575⟩,Z1413,(R (R Z2274 u107 107) u124 124),Z3413⟩,⟨Z760,Z1563,Z2469,Z3905⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z4000,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,Z1037,Z1836,Z2794⟩,⟨⟨(R u65 Z399 65),(R Z4087 u124 124),(R u65 Z399 65),(R u65 Z399 65)⟩,Z1207,Z2011,Z3198⟩,⟨⟨(R Z627 u69 69),Z4151,(R Z627 u69 69),(R Z627 u69 69)⟩,Z1481,Z2348,Z3519⟩,⟨(R u65 Z830 65),Z1618,(R (R (R Z2567 u52 52) u58 58) u178 178),Z3924⟩⟩,⟨⟨⟨Z190,Z4016,Z190,Z190⟩,(R u6 Z1077 6),Z1881,Z2819⟩,⟨⟨Z451,(R Z4103 u107 107),Z451,Z451⟩,Z1309,Z2051,Z3306⟩,⟨⟨(R u70 Z674 70),(R Z4167 u127 127),(R u70 Z674 70),(R u70 Z674 70)⟩,Z1505,Z2368,Z3661⟩,⟨Z878,(R u65 Z1670 65),Z2689,Z3941⟩⟩,⟨⟨⟨(R u70 Z279 70),(R Z4039 u45 45),(R u70 Z279 70),(R u70 Z279 70)⟩,(R u7 Z1127 7),(R u6 Z1923 6),(R (R (R Z2881 u52 52) u64 64) u184 184)⟩,⟨⟨(R u91 Z506 91),Z4119,(R u91 Z506 91),(R u91 Z506 91)⟩,Z1387,(R (R Z2166 u105 105) u122 122),Z3352⟩,⟨(R u71 Z721 71),Z1525,Z2410,Z3811⟩,⟨Z925,Z1722,(R (R Z2752 u113 113) u125 125),Z3965⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3988,(R u65 Z31 65),(R u65 Z31 65)⟩,Z998,Z1763,Z2781⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z4061,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,Z1178,(R u7 Z1977 7),(R u61 (R u57 Z3106 57) 61)⟩,⟨⟨Z580,(R (R Z4139 u45 45) u127 127),Z580,Z580⟩,Z1428,Z2317,Z3427⟩,⟨Z777,(R u91 Z1572 91),Z2482,Z3911⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4004 u115 115),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z1045,Z1842,Z2804⟩,⟨⟨Z424,Z4091,Z424,Z424⟩,Z1214,Z2022,(R (R Z3205 u122 122) u125 125)⟩,⟨⟨(R u6 Z647 6),(R (R Z4155 u115 115) u124 124),(R u6 Z647 6),(R u6 Z647 6)⟩,Z1485,(R Z2354 u45 45),Z3602⟩,⟨Z849,Z1628,Z2586,(R Z3928 u115 115)⟩⟩,⟨⟨⟨(R u6 Z261 6),Z4025,(R u6 Z261 6),(R u6 Z261 6)⟩,(R u70 Z1093 70),Z1889,Z2832⟩,⟨⟨Z460,(R Z4107 u115 115),Z460,Z460⟩,(R (R Z1318 u89 89) u122 122),Z2063,(R (R Z3313 u124 124) u127 127)⟩,⟨Z682,Z1510,Z2374,Z3690⟩,⟨Z886,Z1693,(R (R Z2697 u115 115) u124 124),Z3946⟩⟩,⟨⟨⟨(R u7 Z287 7),Z4044,(R u7 Z287 7),(R u7 Z287 7)⟩,(R u71 Z1142 71),(R u70 Z1935 70),Z2888⟩,⟨⟨Z529,(R (R Z4123 u45 45) u107 107),Z529,Z529⟩,Z1391,Z2188,Z3373⟩,⟨(R u71 Z729 71),Z1533,Z2435,Z3825⟩,⟨(R Z947 u115 115),Z1730,Z2756,Z3969⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3975,(R u1 Z6 1),(R u1 Z6 1)⟩,(R (R Z973 u52 52) u148 148),Z1742,Z2764⟩,⟨⟨(R u71 Z301 71),Z4050,(R u71 Z301 71),(R u71 Z301 71)⟩,(R u71 Z1152 71),(R u70 Z1946 70),Z2897⟩,⟨⟨(R (R Z553 u44 44) u140 140),(R Z4128 u107 107),(R (R Z553 u44 44) u140 140),(R (R Z553 u44 44) u140 140)⟩,(R u91 Z1402 91),Z2260,Z3382⟩,⟨Z745,Z1543,(R (R (R Z2458 u44 44) u64 64) u176 176),Z3872⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3993,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,Z1004,Z1799,Z2786⟩,⟨⟨(R u71 (R u70 Z343 70) 71),(R Z4080 u107 107),(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,Z1191,(R u71 Z1997 71),(R u61 (R u57 Z3123 57) 61)⟩,⟨⟨Z612,(R Z4144 u124 124),Z612,Z612⟩,Z1462,(R (R Z2328 u105 105) u125 125),Z3489⟩,⟨Z787,Z1595,Z2487,Z3916⟩⟩,⟨⟨⟨Z141,(R Z4009 u124 124),Z141,Z141⟩,(R Z1056 u69 69),Z1850,Z2811⟩,⟨⟨Z434,(R Z4096 u115 115),Z434,Z434⟩,(R (R (R Z1291 u25 25) u58 58) u154 154),Z2034,(R u61 Z3225 61)⟩,⟨⟨(R Z656 u142 142),Z4160,(R Z656 u142 142),(R Z656 u142 142)⟩,Z1493,Z2360,Z3613⟩,⟨Z860,Z1637,(R Z2593 u122 122),(R Z3933 u124 124)⟩⟩,⟨⟨⟨(R u70 Z272 70),Z4030,(R u70 Z272 70),(R u70 Z272 70)⟩,(R u70 Z1102 70),(R Z1901 u69 69),(R (R Z2857 u115 115) u127 127)⟩,⟨⟨Z472,(R Z4112 u127 127),Z472,Z472⟩,(R u123 (R u91 Z1355 91) 123),(R (R (R (R Z2141 u41 41) u44 44) u58 58) u170 170),Z3320⟩,⟨(R u7 Z701 7),Z1516,Z2389,Z3745⟩,⟨Z897,Z1705,Z2729,Z3954⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3979,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z980,Z1746,Z2768⟩,⟨⟨(R u71 Z309 71),(R Z4054 u45 45),(R u71 Z309 71),(R u71 Z309 71)⟩,Z1158,(R u70 Z1951 70),Z2905⟩,⟨⟨Z568,(R Z4132 u45 45),Z568,Z568⟩,(R u91 Z1407 91),(R (R Z2270 u107 107) u124 124),Z3388⟩,⟨Z752,(R Z1560 u27 27),Z2464,Z3902⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),(R Z3997 u45 45),(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,Z1032,(R (R (R Z1824 u44 44) u52 52) u164 164),Z2791⟩,⟨⟨(R u1 Z370 1),(R Z4084 u115 115),(R u1 Z370 1),(R u1 Z370 1)⟩,Z1200,(R u71 Z2003 71),(R u61 Z3167 61)⟩,⟨⟨Z619,Z4148,Z619,Z619⟩,(R Z1478 u125 125),Z2342,Z3501⟩,⟨(R (R (R Z814 u25 25) u49 49) u145 145),(R (R Z1612 u64 64) u160 160),(R (R (R (R Z2563 u49 49) u52 52) u58 58) u178 178),(R Z3920 u107 107)⟩⟩,⟨⟨⟨Z164,(R Z4013 u127 127),Z164,Z164⟩,(R u6 Z1073 6),(R (R Z1878 u5 5) u45 45),Z2815⟩,⟨⟨Z443,Z4100,Z443,Z443⟩,(R (R Z1295 u58 58) u154 154),Z2045,(R (R (R Z3236 u59 59) u64 64) u191 191)⟩,⟨⟨(R u70 Z668 70),(R Z4164 u127 127),(R u70 Z668 70),(R u70 Z668 70)⟩,Z1499,Z2365,Z3642⟩,⟨Z873,(R u1 Z1644 1),(R (R (R (R Z2618 u49 49) u52 52) u59 59) u179 179),(R Z3937 u127 127)⟩⟩,⟨⟨⟨(R u70 Z276 70),Z4035,(R u70 Z276 70),(R u70 Z276 70)⟩,(R u7 Z1116 7),(R u6 Z1918 6),Z2869⟩,⟨⟨Z487,Z4116,Z487,Z487⟩,(R u91 (R Z1369 u89 89) 91),Z2161,Z3327⟩,⟨(R u71 Z714 71),Z1520,Z2401,Z3756⟩,⟨Z905,Z1716,(R (R Z2748 u113 113) u125 125),(R Z3960 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3983,(R u65 Z25 65),(R u65 Z25 65)⟩,Z992,Z1752,Z2777⟩,⟨⟨(R u71 Z313 71),Z4058,(R u71 Z313 71),(R u71 Z313 71)⟩,Z1172,(R u7 Z1967 7),Z2909⟩,⟨⟨Z577,(R Z4136 u45 45),Z577,Z577⟩,Z1415,Z2304,Z3415⟩,⟨Z761,(R u91 Z1565 91),Z2470,Z3906⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4001,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z1039,Z1837,Z2796⟩,⟨⟨(R u65 Z405 65),Z4088,(R u65 Z405 65),(R u65 Z405 65)⟩,Z1210,Z2016,Z3199⟩,⟨⟨(R Z628 u69 69),(R Z4152 u127 127),(R Z628 u69 69),(R Z628 u69 69)⟩,Z1482,(R Z2351 u45 45),Z3545⟩,⟨(R (R Z840 u89 89) u113 113),Z1620,Z2579,Z3925⟩⟩,⟨⟨⟨(R u6 Z255 6),Z4018,(R u6 Z255 6),(R u6 Z255 6)⟩,(R u70 Z1086 70),Z1883,Z2823⟩,⟨⟨Z454,(R Z4104 u45 45),Z454,Z454⟩,Z1312,Z2054,Z3310⟩,⟨(R u70 Z676 70),Z1506,Z2369,Z3663⟩,⟨Z880,(R u65 Z1673 65),Z2692,Z3942⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z4040,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,(R u7 Z1129 7),(R u6 Z1924 6),(R (R (R Z2884 u52 52) u64 64) u184 184)⟩,⟨⟨(R u91 Z512 91),(R Z4120 u124 124),(R u91 Z512 91),(R u91 Z512 91)⟩,Z1388,(R (R Z2167 u105 105) u122 122),Z3353⟩,⟨(R u71 Z723 71),Z1526,Z2412,Z3816⟩,⟨(R u91 Z926 91),Z1724,Z2753,Z3966⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3989,(R u65 Z32 65),(R u65 Z32 65)⟩,Z999,Z1768,Z2782⟩,⟨⟨(R u7 (R u6 Z317 6) 7),(R Z4062 u127 127),(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,Z1181,(R u7 Z1978 7),(R u61 (R u57 Z3110 57) 61)⟩,⟨⟨Z592,Z4140,Z592,Z592⟩,(R u61 Z1437 61),(R (R Z2323 u105 105) u125 125),Z3441⟩,⟨Z778,(R Z1584 u127 127),Z2483,Z3912⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4005,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z1048,Z1846,Z2805⟩,⟨⟨Z425,(R Z4092 u107 107),Z425,Z425⟩,Z1215,Z2023,(R (R Z3206 u122 122) u125 125)⟩,⟨⟨(R u6 Z648 6),(R Z4156 u115 115),(R u6 Z648 6),(R u6 Z648 6)⟩,Z1486,Z2356,Z3603⟩,⟨Z852,Z1629,(R (R Z2588 u113 113) u122 122),Z3929⟩⟩,⟨⟨⟨(R u6 Z262 6),(R Z4026 u115 115),(R u6 Z262 6),(R u6 Z262 6)⟩,(R u70 Z1095 70),Z1890,Z2835⟩,⟨⟨Z463,Z4108,Z463,Z463⟩,(R (R Z1319 u89 89) u122 122),Z2117,(R (R Z3315 u124 124) u127 127)⟩,⟨Z686,Z1511,Z2381,Z3691⟩,⟨Z889,Z1696,(R (R Z2698 u115 115) u124 124),Z3948⟩⟩,⟨⟨⟨(R u7 Z295 7),(R Z4045 u124 124),(R u7 Z295 7),(R u7 Z295 7)⟩,(R u71 Z1144 71),(R u70 Z1938 70),Z2890⟩,⟨⟨Z538,(R Z4124 u107 107),Z538,Z538⟩,Z1392,(R (R (R (R Z2191 u41 41) u44 44) u59 59) u171 171),Z3375⟩,⟨(R u71 Z730 71),Z1534,Z2437,Z3854⟩,⟨Z951,Z1731,Z2757,Z3970⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3976,(R u1 Z15 1),(R u1 Z15 1)⟩,(R (R Z975 u52 52) u148 148),Z1743,Z2765⟩,⟨⟨(R u71 Z302 71),Z4051,(R u71 Z302 71),(R u71 Z302 71)⟩,(R u71 Z1153 71),(R u70 Z1947 70),Z2899⟩,⟨⟨Z558,(R (R Z4129 u107 107) u124 124),Z558,Z558⟩,(R u91 Z1403 91),Z2262,Z3384⟩,⟨Z746,Z1544,(R (R Z2459 u64 64) u176 176),Z3897⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3994,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,Z1005,Z1812,Z2787⟩,⟨⟨(R u71 (R u70 Z344 70) 71),(R Z4081 u45 45),(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,Z1194,(R u71 Z1999 71),(R u61 (R Z3129 u45 45) 61)⟩,⟨⟨Z613,Z4145,Z613,Z613⟩,Z1468,Z2329,Z3491⟩,⟨Z789,Z1601,Z2541,Z3917⟩⟩,⟨⟨⟨Z161,(R Z4010 u124 124),Z161,Z161⟩,Z1057,Z1851,Z2812⟩,⟨⟨Z437,Z4097,Z437,Z437⟩,(R (R (R Z1292 u25 25) u58 58) u154 154),Z2038,(R u61 Z3226 61)⟩,⟨⟨(R u70 Z661 70),(R Z4161 u127 127),(R u70 Z661 70),(R u70 Z661 70)⟩,Z1494,Z2361,Z3632⟩,⟨Z863,Z1638,Z2613,(R Z3934 u124 124)⟩⟩,⟨⟨⟨(R u70 Z273 70),(R Z4031 u127 127),(R u70 Z273 70),(R u70 Z273 70)⟩,(R u70 Z1103 70),Z1905,Z2859⟩,⟨⟨Z474,(R Z4113 u107 107),Z474,Z474⟩,(R u123 (R u91 Z1357 91) 123),(R (R (R Z2143 u44 44) u58 58) u170 170),Z3321⟩,⟨(R u7 Z703 7),Z1517,Z2390,Z3746⟩,⟨Z898,Z1707,Z2736,Z3956⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3980,(R u65 Z21 65),(R u65 Z21 65)⟩,Z981,Z1748,Z2770⟩,⟨⟨(R u71 Z310 71),Z4055,(R u71 Z310 71),(R u71 Z310 71)⟩,Z1163,Z1952,Z2906⟩,⟨⟨Z569,(R Z4133 u45 45),Z569,Z569⟩,(R u91 Z1409 91),(R (R Z2272 u107 107) u124 124),Z3390⟩,⟨Z755,(R u91 Z1561 91),Z2466,Z3903⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),(R Z3998 u45 45),(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,Z1034,(R (R (R Z1825 u44 44) u52 52) u164 164),Z2792⟩,⟨⟨(R (R (R Z391 u25 25) u41 41) u137 137),Z4085,(R (R (R Z391 u25 25) u41 41) u137 137),(R (R (R Z391 u25 25) u41 41) u137 137)⟩,Z1202,(R u71 Z2004 71),(R u61 Z3168 61)⟩,⟨⟨Z622,Z4149,Z622,Z622⟩,(R (R Z1479 u89 89) u125 125),Z2343,Z3505⟩,⟨(R u65 Z821 65),(R (R Z1613 u64 64) u160 160),(R (R (R (R Z2565 u49 49) u52 52) u58 58) u178 178),(R Z3921 u45 45)⟩⟩,⟨⟨⟨Z187,(R Z4014 u127 127),Z187,Z187⟩,(R u6 Z1074 6),Z1879,Z2817⟩,⟨⟨Z448,(R Z4101 u127 127),Z448,Z448⟩,Z1306,Z2048,Z3304⟩,⟨⟨(R u70 Z670 70),(R Z4165 u124 124),(R u70 Z670 70),(R u70 Z670 70)⟩,Z1500,Z2366,Z3644⟩,⟨Z875,(R u1 Z1647 1),Z2685,(R Z3938 u127 127)⟩⟩,⟨⟨⟨(R u70 Z277 70),Z4037,(R u70 Z277 70),(R u70 Z277 70)⟩,(R u7 Z1118 7),(R u6 Z1920 6),Z2875⟩,⟨⟨(R Z495 u27 27),(R Z4117 u115 115),(R Z495 u27 27),(R Z495 u27 27)⟩,Z1375,(R (R Z2164 u105 105) u122 122),Z3328⟩,⟨(R u71 Z717 71),Z1522,(R Z2404 u45 45),Z3757⟩,⟨Z911,Z1720,(R Z2750 u125 125),(R Z3962 u45 45)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3984,(R u65 Z26 65),(R u65 Z26 65)⟩,Z993,Z1754,Z2778⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z4059,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,Z1174,(R u7 Z1968 7),Z2910⟩,⟨⟨Z578,(R (R Z4137 u45 45) u124 124),Z578,Z578⟩,Z1418,Z2306,Z3422⟩,⟨Z772,(R u91 Z1566 91),Z2471,Z3907⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4002,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z1041,Z1839,Z2797⟩,⟨⟨(R (R Z417 u89 89) u105 105),(R Z4089 u127 127),(R (R Z417 u89 89) u105 105),(R (R Z417 u89 89) u105 105)⟩,Z1212,Z2017,Z3200⟩,⟨⟨Z633,(R Z4153 u115 115),Z633,Z633⟩,Z1483,(R Z2352 u45 45),Z3546⟩,⟨Z845,Z1623,Z2580,Z3926⟩⟩,⟨⟨⟨(R u6 Z256 6),Z4019,(R u6 Z256 6),(R u6 Z256 6)⟩,(R u70 Z1089 70),Z1884,Z2824⟩,⟨⟨Z457,Z4105,Z457,Z457⟩,(R Z1316 u89 89),Z2059,(R (R Z3311 u124 124) u127 127)⟩,⟨(R u70 Z677 70),Z1508,Z2371,Z3665⟩,⟨Z882,(R u65 Z1679 65),(R (R Z2694 u115 115) u124 124),Z3944⟩⟩,⟨⟨⟨(R u7 Z285 7),(R Z4042 u115 115),(R u7 Z285 7),(R u7 Z285 7)⟩,(R u7 Z1130 7),(R u6 Z1925 6),(R (R (R Z2885 u52 52) u64 64) u184 184)⟩,⟨⟨(R Z522 u107 107),Z4121,(R Z522 u107 107),(R Z522 u107 107)⟩,Z1389,(R (R Z2168 u105 105) u122 122),Z3359⟩,⟨(R u71 Z726 71),Z1528,(R (R Z2433 u107 107) u127 127),Z3817⟩,⟨(R u91 Z929 91),Z1725,Z2754,(R Z3967 u115 115)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3990,(R u65 Z33 65),(R u65 Z33 65)⟩,Z1001,Z1769,Z2783⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z4077,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,Z1184,(R u71 Z1988 71),(R u61 (R u57 Z3112 57) 61)⟩,⟨⟨(R (R Z604 u5 5) u45 45),(R Z4141 u115 115),(R (R Z604 u5 5) u45 45),(R (R Z604 u5 5) u45 45)⟩,(R (R Z1449 u25 25) u157 157),(R (R Z2325 u105 105) u125 125),Z3470⟩,⟨Z781,Z1587,Z2484,Z3913⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4006,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R Z1051 u69 69),Z1847,Z2806⟩,⟨⟨Z428,(R Z4093 u45 45),Z428,Z428⟩,Z1269,Z2025,(R (R Z3207 u122 122) u125 125)⟩,⟨⟨(R u6 Z650 6),(R (R Z4157 u115 115) u127 127),(R u6 Z650 6),(R u6 Z650 6)⟩,Z1487,Z2357,Z3608⟩,⟨Z854,Z1634,(R (R Z2589 u113 113) u122 122),Z3930⟩⟩,⟨⟨⟨(R u6 Z263 6),Z4027,(R u6 Z263 6),(R u6 Z263 6)⟩,(R u70 Z1097 70),Z1892,Z2836⟩,⟨⟨Z466,Z4109,Z466,Z466⟩,(R (R Z1320 u89 89) u122 122),Z2135,Z3317⟩,⟨(R u7 Z691 7),Z1512,Z2382,Z3692⟩,⟨Z892,Z1698,Z2700,Z3951⟩⟩,⟨⟨⟨(R u7 Z296 7),Z4046,(R u7 Z296 7),(R u7 Z296 7)⟩,(R u71 Z1146 71),(R u70 Z1940 70),Z2891⟩,⟨⟨(R (R Z550 u44 44) u140 140),(R Z4125 u107 107),(R (R Z550 u44 44) u140 140),(R (R Z550 u44 44) u140 140)⟩,Z1393,(R (R (R (R Z2193 u41 41) u44 44) u59 59) u171 171),Z3376⟩,⟨(R u71 Z732 71),Z1536,Z2439,Z3865⟩,⟨Z954,Z1733,Z2758,Z3971⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),(R Z3977 u127 127),(R u1 Z16 1),(R u1 Z16 1)⟩,(R (R Z976 u52 52) u148 148),Z1744,Z2766⟩,⟨⟨(R u71 Z303 71),Z4052,(R u71 Z303 71),(R u71 Z303 71)⟩,(R u71 Z1155 71),(R u70 Z1949 70),Z2902⟩,⟨⟨Z564,(R Z4130 u107 107),Z564,Z564⟩,(R u91 Z1404 91),Z2264,Z3385⟩,⟨Z749,(R Z1555 u27 27),(R (R (R Z2460 u44 44) u64 64) u176 176),Z3900⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),(R Z3995 u107 107),(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,(R Z1025 u5 5),(R (R (R Z1820 u44 44) u52 52) u164 164),Z2788⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z4082,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,Z1196,(R u71 Z2000 71),Z3158⟩,⟨⟨Z616,(R Z4146 u127 127),Z616,Z616⟩,(R (R Z1476 u89 89) u125 125),Z2340,Z3498⟩,⟨Z792,(R (R Z1609 u64 64) u160 160),Z2560,Z3918⟩⟩,⟨⟨⟨Z162,Z4011,Z162,Z162⟩,(R u6 Z1069 6),(R (R Z1874 u5 5) u45 45),Z2813⟩,⟨⟨Z440,Z4098,Z440,Z440⟩,(R (R (R Z1293 u25 25) u58 58) u154 154),Z2042,(R u61 Z3227 61)⟩,⟨⟨(R u70 Z664 70),(R Z4162 u124 124),(R u70 Z664 70),(R u70 Z664 70)⟩,Z1496,Z2362,Z3635⟩,⟨Z866,Z1639,(R (R (R (R Z2615 u49 49) u52 52) u59 59) u179 179),Z3935⟩⟩,⟨⟨⟨(R u70 Z274 70),Z4032,(R u70 Z274 70),(R u70 Z274 70)⟩,Z1105,(R u6 Z1912 6),Z2862⟩,⟨⟨Z478,(R Z4114 u45 45),Z478,Z478⟩,(R u123 (R u91 Z1366 91) 123),Z2154,Z3322⟩,⟨(R u7 Z704 7),Z1518,Z2392,Z3749⟩,⟨Z899,Z1710,Z2742,Z3958⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3981,(R u65 Z22 65),(R u65 Z22 65)⟩,Z984,Z1749,Z2771⟩,⟨⟨(R u71 Z311 71),Z4056,(R u71 Z311 71),(R u71 Z311 71)⟩,Z1168,Z1958,Z2907⟩,⟨⟨Z574,(R (R Z4134 u45 45) u115 115),Z574,Z574⟩,Z1412,(R (R Z2273 u107 107) u124 124),Z3412⟩,⟨Z758,Z1562,Z2467,Z3904⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3999,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,Z1035,Z1828,Z2793⟩,⟨⟨(R u65 Z396 65),Z4086,(R u65 Z396 65),(R u65 Z396 65)⟩,Z1204,Z2005,(R (R (R Z3184 u58 58) u64 64) u190 190)⟩,⟨⟨Z625,(R Z4150 u124 124),Z625,Z625⟩,(R (R Z1480 u89 89) u125 125),Z2345,Z3517⟩,⟨(R u65 Z824 65),Z1617,(R (R (R Z2566 u49 49) u58 58) u178 178),(R Z3922 u45 45)⟩⟩,⟨⟨⟨Z189,Z4015,Z189,Z189⟩,(R u6 Z1076 6),Z1880,Z2818⟩,⟨⟨Z450,Z4102,Z450,Z450⟩,Z1307,Z2049,Z3305⟩,⟨⟨(R u70 Z673 70),(R (R Z4166 u124 124) u127 127),(R u70 Z673 70),(R u70 Z673 70)⟩,Z1502,Z2367,Z3645⟩,⟨Z876,(R (R (R Z1661 u41 41) u49 49) u161 161),Z2686,Z3940⟩⟩,⟨⟨⟨(R u70 Z278 70),(R Z4038 u107 107),(R u70 Z278 70),(R u70 Z278 70)⟩,(R u7 Z1120 7),(R u6 Z1921 6),(R (R (R Z2880 u52 52) u64 64) u184 184)⟩,⟨⟨(R u91 Z503 91),Z4118,(R u91 Z503 91),(R u91 Z503 91)⟩,Z1386,(R Z2165 u105 105),Z3351⟩,⟨(R u71 Z720 71),Z1523,(R Z2406 u45 45),Z3810⟩,⟨(R Z919 u27 27),Z1721,(R (R Z2751 u113 113) u125 125),Z3964⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3987,(R u65 Z27 65),(R u65 Z27 65)⟩,Z995,Z1760,Z2780⟩,⟨⟨Z315,(R Z4060 u124 124),Z315,Z315⟩,Z1176,(R u7 Z1976 7),Z2911⟩,⟨⟨Z579,(R Z4138 u45 45),Z579,Z579⟩,(R Z1427 u124 124),Z2311,Z3425⟩,⟨Z775,(R u91 Z1571 91),Z2478,Z3908⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4003 u115 115),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z1043,Z1841,Z2802⟩,⟨⟨Z421,Z4090,Z421,Z421⟩,Z1213,Z2019,Z3204⟩,⟨⟨(R u6 Z644 6),(R Z4154 u115 115),(R u6 Z644 6),(R u6 Z644 6)⟩,Z1484,(R Z2353 u45 45),Z3550⟩,⟨Z847,Z1626,Z2583,(R Z3927 u115 115)⟩⟩,⟨⟨⟨(R u6 Z257 6),(R Z4023 u45 45),(R u6 Z257 6),(R u6 Z257 6)⟩,(R u70 Z1091 70),Z1886,Z2830⟩,⟨⟨Z459,Z4106,Z459,Z459⟩,(R (R Z1317 u89 89) u122 122),Z2061,(R (R Z3312 u124 124) u127 127)⟩,⟨(R u70 Z679 70),Z1509,Z2372,Z3689⟩,⟨Z884,(R (R Z1687 u105 105) u113 113),(R (R Z2695 u115 115) u124 124),Z3945⟩⟩,⟨⟨⟨(R u7 Z286 7),Z4043,(R u7 Z286 7),(R u7 Z286 7)⟩,(R u71 Z1139 71),(R Z1926 u166 166),Z2887⟩,⟨⟨Z527,(R Z4122 u127 127),Z527,Z527⟩,Z1390,(R Z2169 u122 122),Z3372⟩,⟨(R u71 Z727 71),Z1531,(R (R Z2434 u107 107) u127 127),Z3823⟩,⟨(R u91 Z935 91),Z1727,Z2755,(R Z3968 u115 115)⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3991,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z1002,Z1773,Z2784⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z4078,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,Z1186,(R u71 Z1993 71),(R u61 (R u57 Z3116 57) 61)⟩,⟨⟨Z607,Z4142,Z607,Z607⟩,Z1456,(R Z2326 u125 125),Z3472⟩,⟨Z784,Z1589,Z2485,Z3914⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4007,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R Z1053 u69 69),Z1848,Z2807⟩,⟨⟨Z431,Z4094,Z431,Z431⟩,Z1283,Z2028,(R (R Z3209 u122 122) u125 125)⟩,⟨⟨(R u6 Z651 6),Z4158,(R u6 Z651 6),(R u6 Z651 6)⟩,Z1488,Z2358,Z3610⟩,⟨Z856,Z1635,(R (R Z2591 u113 113) u122 122),Z3931⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z4028,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,(R u70 Z1099 70),Z1895,(R (R Z2853 u115 115) u127 127)⟩,⟨⟨Z468,(R Z4110 u124 124),Z468,Z468⟩,(R Z1321 u122 122),(R (R (R (R Z2138 u41 41) u44 44) u58 58) u170 170),Z3318⟩,⟨(R u7 Z694 7),Z1513,Z2387,Z3696⟩,⟨Z894,Z1701,Z2703,Z3952⟩⟩,⟨⟨⟨(R u7 Z297 7),(R Z4047 u127 127),(R u7 Z297 7),(R u7 Z297 7)⟩,(R u71 Z1148 71),(R u70 Z1941 70),Z2892⟩,⟨⟨(R (R Z551 u44 44) u140 140),(R (R Z4126 u107 107) u115 115),(R (R Z551 u44 44) u140 140),(R (R Z551 u44 44) u140 140)⟩,Z1394,(R (R (R (R Z2194 u41 41) u44 44) u59 59) u171 171),Z3378⟩,⟨Z739,Z1537,Z2444,Z3866⟩,⟨Z957,Z1736,Z2759,Z3972⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2176902 ok2176902)
