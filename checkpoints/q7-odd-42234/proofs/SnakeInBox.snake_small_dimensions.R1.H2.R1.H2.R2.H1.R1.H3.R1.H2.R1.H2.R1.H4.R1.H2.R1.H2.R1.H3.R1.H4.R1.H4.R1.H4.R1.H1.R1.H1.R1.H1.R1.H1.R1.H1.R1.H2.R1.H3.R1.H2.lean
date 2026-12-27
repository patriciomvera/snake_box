import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1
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
private def s2477943 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 572024230805094462) (lf 155655) (lf 155655)) (node (lf 127005338427555) (lf 136354072559706) (lf 127005338427555) (lf 127005338427555)) (lf 106115557187765) (lf 8389369885)) (node (node (lf 1187857) (lf 3227975) (lf 1187857) (lf 1187857)) (lf 11611234469) (lf 35738356260897) (lf 15637979301)) (node (node (lf 3246879176145877778452) (lf 15436144742) (lf 3246879176145877778452) (lf 3246879176145877778452)) (lf 33538661834773) (lf 1663051) (lf 68726792478797)) (node (node (lf 14966579355) (lf 11275206696) (lf 14966579355) (lf 14966579355)) (lf 66524279021593) (lf 3394597273064513765396) (lf 4501537042519412064306))) (node (node (node (lf 73733) (lf 141304358969537) (lf 73733) (lf 73733)) (node (lf 3837174995301750325256) (lf 139654620758136) (lf 3837174995301750325256) (lf 3837174995301750325256)) (lf 7084401006900703232156) (lf 6376087631)) (node (node (lf 10403094675) (lf 10201636888) (lf 10403094675) (lf 10403094675)) (lf 7449600047) (lf 141300197695665) (lf 131407277777095)) (node (node (lf 7969714099905612644488) (lf 12080783412) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 103916265447573) (lf 1053962173398221003) (lf 69826572574827)) (node (node (lf 864779649745649808) (lf 102266795671606) (lf 864779649745649808) (lf 864779649745649808)) (lf 136901614280857) (lf 14966907031) (lf 545000433883349080))) (node (node (node (lf 40134926082057) (lf 3178765) (lf 40134926082057) (lf 40134926082057)) (lf 8560081976655523119240) (lf 34638576148527) (lf 6376103969)) (node (node (lf 99516071190675) (lf 15435874309) (lf 99516071190675) (lf 99516071190675)) (lf 62125695672361) (lf 15235375299) (lf 66527500754985)) (node (node (lf 102815008776339) (lf 15704662122) (lf 102815008776339) (lf 102815008776339)) (lf 101717107957927) (lf 1695823) (lf 131407411994799)) (node (node (lf 8338730055520019054755) (lf 128655343566906) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 105016045559987) (lf 66526426767385) (lf 8389615723))) (node (node (node (lf 1679533) (lf 3195163) (lf 1679533) (lf 1679533)) (lf 102816082649251) (lf 140200686117039) (lf 1925347)) (node (node (lf 30238247673875) (lf 11275395112) (lf 30238247673875) (lf 30238247673875)) (lf 3959857203) (lf 56630151028807) (lf 131407546245323)) (node (node (lf 14832345243) (lf 119856968712216) (lf 14832345243) (lf 14832345243)) (lf 66524279136309) (lf 5436465225) (lf 508966138500743216)) (node (node (lf 1368103) (lf 15435874376) (lf 1368103) (lf 1368103)) (lf 35738222026805) (lf 122060556427418) (lf 563013732344234044)))) (node (node (node (node (lf 9518817198302440767492) (lf 4686022498755334094910) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 8486285992611741450374) (lf 15435956326) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 103916399665325) (lf 139103053766869)) (node (node (lf 663569) (lf 3309933) (lf 663569) (lf 663569)) (lf 12685025453) (lf 292768064666533920) (lf 127558517031076)) (node (node (lf 88520954929301) (lf 1106032) (lf 88520954929301) (lf 88520954929301)) (lf 4279914871868140961828) (lf 113813212455107) (lf 13429788191944845393964)) (node (node (lf 8191210140627843104918) (lf 100067638165556) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 136901614297269) (lf 121510599237829) (lf 8121131093))) (node (node (node (lf 1122437) (lf 141304291885248) (lf 1122437) (lf 1122437)) (lf 92919941079177) (lf 9298010295745849426076) (lf 8523603999)) (node (node (lf 12013756563) (lf 12080685108) (lf 12013756563) (lf 12013756563)) (lf 16040468655) (lf 9445602264933595545760) (lf 127008828350631)) (node (node (lf 7969822190145161560200) (lf 12483436602) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 846777897163571348) (lf 7315497029) (lf 62129856897071)) (node (node (lf 2617548835) (lf 119858981978166) (lf 2617548835) (lf 2617548835)) (lf 136901614182553) (lf 122060287819926) (lf 545000433077911608))) (node (node (node (lf 237585) (lf 3293453) (lf 237585) (lf 237585)) (lf 1400875) (lf 69823216705567) (lf 423388948413939744)) (node (node (lf 117110136283283) (lf 917509) (lf 117110136283283) (lf 117110136283283)) (lf 91882494649641645491191824) (lf 46734143692867) (lf 62129453998121)) (node (node (lf 837756402579759250) (lf 16644186232) (lf 837756402579759250) (lf 837756402579759250)) (lf 105015642841239) (lf 7449731143) (lf 140203773452463)) (node (node (lf 29140078370853) (lf 139650460008506) (lf 29140078370853) (lf 29140078370853)) (lf 103916399648923) (lf 136903762026649) (lf 8523833435))) (node (node (node (lf 647185) (lf 3178789) (lf 647185) (lf 647185)) (lf 837765199746654370) (lf 140200551866551) (lf 15504007363)) (node (node (lf 100615582834835) (lf 12214919222) (lf 100615582834835) (lf 100615582834835)) (lf 3691405347) (lf 13893165251) (lf 131407411962027)) (node (node (lf 12684861589) (lf 136349643374616) (lf 12684861589) (lf 12684861589)) (lf 31339772715033) (lf 7583965261) (lf 958547)) (node (node (lf 30239724199971) (lf 16912449608) (lf 30239724199971) (lf 30239724199971)) (lf 33539064504365) (lf 1810525) (lf 139104127525053)))) (node (node (node (node (lf 1204359) (lf 140203773386943) (lf 1204359) (lf 1204359)) (node (lf 1384489) (lf 15704391786) (lf 1384489) (lf 1384489)) (lf 139100906021021) (lf 139103053717709)) (node (node (lf 1712273) (lf 3187075) (lf 1712273) (lf 1712273)) (lf 15906349229) (lf 106115691421873) (lf 61029808365639)) (node (node (lf 119307817394327) (lf 16912539772) (lf 119307817394327) (lf 119307817394327)) (lf 4279914871868140847124) (lf 129206375243971) (lf 15906726061)) (node (node (lf 2214830105) (lf 116560312827956) (lf 2214830105) (lf 2214830105)) (lf 101717107875993) (lf 120960776315076) (lf 7852433461))) (node (node (node (lf 73735) (lf 3187075) (lf 73735) (lf 73735)) (lf 128105521160359) (lf 35738356244527) (lf 17114587355)) (node (node (lf 46730922074131) (lf 12483338298) (lf 46730922074131) (lf 46730922074131)) (lf 12819226791) (lf 1597507) (lf 1044962122311188646)) (node (node (lf 50031738707987) (lf 1187912) (lf 50031738707987) (lf 50031738707987)) (lf 1499191) (lf 14832738507) (lf 61030076833871)) (node (node (lf 11476967587) (lf 136351656640566) (lf 11476967587) (lf 11476967587)) (lf 9150418326558640242840) (lf 8120901717) (lf 141303956054201))) (node (node (node (lf 1286289) (lf 3244303) (lf 1286289) (lf 1286289)) (lf 58827831894059) (lf 96114251522628260181950494) (lf 50583441113120)) (node (node (lf 117110136348821) (lf 16912449541) (lf 117110136348821) (lf 117110136348821)) (lf 106114751783081) (lf 117111747289283) (lf 136904835915945)) (node (node (lf 981886983952621714) (lf 17046839422) (lf 981886983952621714) (lf 981886983952621714)) (lf 855785096552530070) (lf 16040730831) (lf 1144045712696787118)) (node (node (lf 11342749859) (lf 126456722931776) (lf 11342749859) (lf 11342749859)) (lf 105015911211163) (lf 4501428942933745877066) (lf 8255135803))) (node (node (node (lf 1695889) (lf 3195179) (lf 1695889) (lf 1695889)) (lf 1053944579064422562) (lf 140200551833759) (lf 15906709731)) (node (node (lf 12282175639) (lf 12886007872) (lf 12282175639) (lf 12282175639)) (lf 12148170899) (lf 1035941177349128326) (lf 1071986469458690218)) (node (node (lf 1302559) (lf 100066832859176) (lf 1302559) (lf 1302559)) (lf 35737953542169) (lf 6107603027) (lf 974931)) (node (node (lf 88859811084653856798556166) (lf 128657088397396) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 68723570860061) (lf 6241869853) (lf 139104060407996)))) (node (node (node (node (lf 1597587) (lf 1153061708313116862) (lf 1597587) (lf 1597587)) (node (lf 57728185999397) (lf 16643981424) (lf 57728185999397) (lf 57728185999397)) (lf 139101174472877) (lf 1135028616763703452)) (node (node (lf 3422724115) (lf 1187845) (lf 3422724115) (lf 3422724115)) (lf 4228259887) (lf 141300197744801) (lf 4353927054535982366758)) (node (node (lf 119307817394325) (lf 10201735192) (lf 119307817394325) (lf 119307817394325)) (lf 103915996995749) (lf 129207314800843) (lf 16980484269)) (node (node (lf 106113677910173) (lf 12080513076) (lf 106113677910173) (lf 106113677910173)) (lf 106115288703129) (lf 990910679573102740) (lf 8523800679))) (node (node (node (lf 1122439) (lf 3350935) (lf 1122439) (lf 1122439)) (lf 128104447385737) (lf 35738356211743) (lf 17114587343)) (node (node (lf 46732801155093) (lf 14227767301) (lf 46732801155093) (lf 46732801155093)) (lf 1450033) (lf 13624713411) (lf 66528037642343)) (node (node (lf 120407194837147) (lf 14630920282) (lf 120407194837147) (lf 120407194837147)) (lf 4353710855362368126998) (lf 14832738501) (lf 69826438291535)) (node (node (lf 12013854883) (lf 12482838586) (lf 12013854883) (lf 12013854883)) (lf 4501284810151336230954) (lf 66526426865689) (lf 140754200232120))) (node (node (node (lf 1417349) (lf 3227925) (lf 1417349) (lf 1417349)) (lf 129204361732267) (lf 140200686117051) (lf 7181459523)) (node (node (lf 7822230220957683957892) (lf 1187975) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 864788446912512144) (lf 954875284410613892) (lf 61030211084363)) (node (node (lf 6241624093) (lf 102264782405656) (lf 6241624093) (lf 6241624093)) (lf 1515577) (lf 14966972615) (lf 508967238281003056)) (node (node (lf 11611218085) (lf 138551351017536) (lf 11611218085) (lf 11611218085)) (lf 855787295844155546) (lf 122610379350171) (lf 563017031416119356))) (node (node (node (lf 1433759) (lf 3309887) (lf 1433759) (lf 1433759)) (lf 7315267629) (lf 9371810785588751483038) (lf 15906660517)) (node (node (lf 12282224791) (lf 14228185172) (lf 12282224791) (lf 12282224791)) (lf 12550824099) (lf 3246987285079943315464) (lf 1941613)) (node (node (lf 12819112095) (lf 116559507521576) (lf 12819112095) (lf 12819112095)) (lf 66524279119897) (lf 6107586579) (lf 1007667)) (node (node (lf 100617059377319) (lf 139652204838996) (lf 100617059377319) (lf 100617059377319)) (lf 68723839311901) (lf 6241820749) (lf 69826975227999))))) (node (node (node (node (node (lf 286739) (lf 572024230804963390) (lf 286739) (lf 286739)) (node (lf 127005875298467) (lf 138553095848026) (lf 127005875298467) (lf 127005875298467)) (lf 106115557187757) (lf 68725718556749)) (node (node (lf 139273) (lf 3342663) (lf 139273) (lf 139273)) (lf 12684992683) (lf 35738221944865) (lf 15906414757)) (node (node (lf 3246879172297385738248) (lf 15704342535) (lf 3246879172297385738248) (lf 3246879172297385738248)) (lf 29140480991253) (lf 58829979623499) (lf 68726792478765)) (node (node (lf 12819095703) (lf 136350717116456) (lf 12819095703) (lf 12819095703)) (lf 106115288719541) (lf 4280059004650550607892) (lf 1859763))) (node (node (node (lf 172037) (lf 141304224751809) (lf 172037) (lf 172037)) (node (lf 3837174995301750308872) (lf 139654889193596) (lf 3837174995301750308872) (lf 3837174995301750308872)) (lf 9298023808194401697964) (lf 8523604059)) (node (node (lf 12013707411) (lf 11274616837) (lf 12013707411) (lf 12013707411)) (lf 11879702699) (lf 141300197630113) (lf 131407277777063)) (node (node (lf 7969822190145161576596) (lf 12214255633) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 101716973625493) (lf 1053962173398212802) (lf 62129856929871)) (node (node (lf 864779649745617040) (lf 105565330604086) (lf 864779649745617040) (lf 864779649745617040)) (lf 106115288604825) (lf 14899937478) (lf 545000433883349048))) (node (node (node (lf 79790579942186610048679940) (lf 3195149) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 8560118005452542083208) (lf 34638576148511) (lf 6376071249)) (node (node (lf 117108257235091) (lf 15436128358) (lf 117108257235091) (lf 117108257235091)) (lf 62126769446957) (lf 1017924579749298371) (lf 57731273269289)) (node (node (lf 120407194820755) (lf 917521) (lf 120407194820755) (lf 120407194820755)) (lf 101717107957911) (lf 6376005711) (lf 140203773485263)) (node (node (lf 1351717) (lf 12483166266) (lf 1351717) (lf 1351717)) (lf 105016045559979) (lf 16711885013) (lf 8389615707))) (node (node (node (lf 918828892453732484) (lf 3277083) (lf 918828892453732484) (lf 918828892453732484)) (lf 129204361715875) (lf 140200686117023) (lf 1859779)) (node (node (lf 30238650343447) (lf 12080021511) (lf 30238650343447) (lf 30238650343447)) (lf 3557187619) (lf 56630151012419) (lf 131407546245291)) (node (node (lf 10805813397) (lf 126454038577176) (lf 10805813397) (lf 10805813397)) (lf 35737953558569) (lf 7583965263) (lf 974965)) (node (node (lf 56627600613411) (lf 15704342600) (lf 56627600613411) (lf 56627600613411)) (lf 35738222026797) (lf 999920078253801626) (lf 141304224653533)))) (node (node (node (node (lf 1204357) (lf 141304358887647) (lf 1204357) (lf 1204357)) (node (lf 8486322021408760414342) (lf 136354877866086) (lf 8486322021408760414342) (lf 8486322021408760414342)) (lf 103916399665309) (lf 121510733455517)) (node (node (lf 1187977) (lf 3342701) (lf 1187977) (lf 1187977)) (lf 15906250925) (lf 292768064398032928) (lf 129757540286628)) (node (node (lf 84122774184073) (lf 16643981319) (lf 84122774184073) (lf 84122774184073)) (lf 4279914871868140961812) (lf 120410416455883) (lf 13429788193594314162220)) (node (node (lf 1318945) (lf 102266661453876) (lf 1318945) (lf 1318945)) (lf 106115288719529) (lf 121510599237781) (lf 8121131061))) (node (node (node (lf 1220741) (lf 141304291852480) (lf 1220741) (lf 1220741)) (lf 128104447402149) (lf 9298023808193998979228) (lf 69825364451407)) (node (node (lf 801725406134829203) (lf 12214255621) (lf 801725406134829203) (lf 801725406134829203)) (lf 11745452199) (lf 9445602264933595480224) (lf 131407143297191)) (node (node (lf 1269787) (lf 12885426193) (lf 1269787) (lf 1269787)) (lf 828761849185206420) (lf 7315628109) (lf 69826572574799)) (node (node (lf 3422871587) (lf 126456051843126) (lf 3422871587) (lf 3422871587)) (lf 7084382990303170461848) (lf 14899789974) (lf 544999333566283832))) (node (node (node (lf 368657) (lf 3326221) (lf 368657) (lf 368657)) (lf 58827026571307) (lf 69823216672815) (lf 51683221241888)) (node (node (lf 99516339658901) (lf 1089648) (lf 99516339658901) (lf 99516339658901)) (lf 91882494649641645356941328) (lf 46734412128323) (lf 66527500509225)) (node (node (lf 981871590655615122) (lf 16912449553) (lf 981871590655615122) (lf 981871590655615122)) (lf 100617327796375) (lf 7449862223) (lf 1144045712696983758)) (node (node (lf 10773096719422698307588) (lf 12885491776) (lf 10773096719422698307588) (lf 10773096719422698307588)) (lf 103916399583387) (lf 136354006204568) (lf 8523833403))) (node (node (node (lf 9961593105864873607174) (lf 3162407) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 1053937981860438178) (lf 140200551866543) (lf 15504007331)) (node (node (lf 10268893331) (lf 12482723847) (lf 10268893331) (lf 10268893331)) (lf 12282405043) (lf 127007486173379) (lf 131407411765419)) (node (node (lf 14832345237) (lf 138548666662936) (lf 14832345237) (lf 14832345237)) (lf 66524279136297) (lf 7583965257) (lf 958515)) (node (node (lf 56628003266595) (lf 17046683720) (lf 56628003266595) (lf 56628003266595)) (lf 33539064504349) (lf 6241869909) (lf 140754468831452)))) (node (node (node (node (lf 1335431) (lf 140754603065566) (lf 1335431) (lf 1335431)) (node (lf 26940786663461) (lf 136355146301546) (lf 26940786663461) (lf 26940786663461)) (lf 106115557138605) (lf 139103053717661)) (node (node (lf 1204243) (lf 3219847) (lf 1204243) (lf 1204243)) (lf 8707709976289488486564) (lf 141300197744829) (lf 4353927054535982596166)) (node (node (lf 119307280507017) (lf 17046683655) (lf 119307280507017) (lf 119307280507017)) (lf 103916265447603) (lf 129207314784459) (lf 139104127639757)) (node (node (lf 4362346525) (lf 119858847760436) (lf 4362346525) (lf 4362346525)) (lf 136901614297257) (lf 120960776315028) (lf 8523817079))) (node (node (node (lf 188423) (lf 3195139) (lf 188423) (lf 188423)) (lf 128104447402121) (lf 35738356244511) (lf 14967070879)) (node (node (lf 46732801122323) (lf 12885426181) (lf 46732801122323) (lf 46732801122323)) (lf 16040452263) (lf 4765294659) (lf 1071984270166769830)) (node (node (lf 10404224882845128286226) (lf 14227767313) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 65425170161703) (lf 15906480331) (lf 61030076833839)) (node (node (lf 12013838499) (lf 138550679928886) (lf 12013838499) (lf 12013838499)) (lf 9150449853405433495704) (lf 5973385241) (lf 136904835801273))) (node (node (node (lf 1417361) (lf 3260687) (lf 1417361) (lf 1417361)) (lf 58827831861283) (lf 106115691405495) (lf 1859683)) (node (node (lf 6641530511650192507012) (lf 16912523388) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 106114751766697) (lf 13758931139) (lf 16712016041)) (node (node (lf 1286173) (lf 92369177608216) (lf 1286173) (lf 1286173)) (lf 828762948696850582) (lf 13893198023) (lf 1144045712428351662)) (node (node (lf 11611185315) (lf 128655746220096) (lf 11611185315) (lf 11611185315)) (lf 102816351084699) (lf 4501428942933745877018) (lf 2072701))) (node (node (node (lf 1302663) (lf 3178801) (lf 1302663) (lf 1302663)) (lf 1417261) (lf 7084410014100092207262) (lf 15638225093)) (node (node (lf 100615985488019) (lf 589831) (lf 100615985488019) (lf 100615985488019)) (lf 12550856883) (lf 40136939708425) (lf 1071986469458493610)) (node (node (lf 6375596059) (lf 102265856147496) (lf 6375596059) (lf 6375596059)) (lf 66524816023605) (lf 5704933443) (lf 974899)) (node (node (lf 96218610196643) (lf 14227996756) (lf 96218610196643) (lf 96218610196643)) (lf 35738221977645) (lf 51133398294605) (lf 1153060608667254972)))) (node (node (node (node (lf 1597603) (lf 140203706269886) (lf 1597603) (lf 1597603)) (node (lf 57727112224777) (lf 16912449648) (lf 57727112224777) (lf 57727112224777)) (lf 139101174472861) (lf 1135028616763637916)) (node (node (lf 5570207763) (lf 1089553) (lf 5570207763) (lf 5570207763)) (lf 7449468971) (lf 141300197728441) (lf 4353927053985891008550)) (node (node (lf 119307280490633) (lf 11274616849) (lf 119307280490633) (lf 119307280490633)) (lf 103915996995733) (lf 129207314768067) (lf 1135037413930401964)) (node (node (lf 106113677910169) (lf 136351522422836) (lf 106113677910169) (lf 106113677910169)) (lf 136902151184565) (lf 14967054535) (lf 8523800631))) (node (node (node (lf 1237127) (lf 3178761) (lf 1237127) (lf 1237127)) (lf 128105521225897) (lf 69823350956087) (lf 17114587295)) (node (node (lf 46732801187861) (lf 14228168788) (lf 46732801187861) (lf 46732801187861)) (lf 35737416622121) (lf 15235326147) (lf 62129454243913)) (node (node (lf 102814874558611) (lf 15435874321) (lf 102814874558611) (lf 102814874558611)) (lf 4353683833214512447510) (lf 15906480325) (lf 69826438291503)) (node (node (lf 15235080355) (lf 116560715481146) (lf 15235080355) (lf 15235080355)) (lf 4501284810151336230938) (lf 8120901705) (lf 136904768684216))) (node (node (node (lf 1679493) (lf 3277077) (lf 1679493) (lf 1679493)) (lf 102815948431523) (lf 106115691372719) (lf 7181459491)) (node (node (lf 7822230220957885309060) (lf 10200743943) (lf 7822230220957885309060) (lf 7822230220957885309060)) (lf 864788446778294416) (lf 1630279) (lf 61030211084331)) (node (node (lf 10805813403) (lf 105563317338136) (lf 10805813403) (lf 10805813403)) (lf 35737953558581) (lf 16040714439) (lf 4169459615997977296944)) (node (node (lf 12148088997) (lf 139650862661696) (lf 12148088997) (lf 12148088997)) (lf 846779546229620890) (lf 121510733373595) (lf 563017031415988284))) (node (node (node (lf 1695903) (lf 3350935) (lf 1695903) (lf 1695903)) (lf 7315365933) (lf 9371810785588483047582) (lf 15235326117)) (node (node (lf 6715326495144419672198) (lf 14630469639) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 12550824083) (lf 3837319124235667931144) (lf 68727060930667)) (node (node (lf 14966595743) (lf 119858042454056) (lf 14966595743) (lf 14966595743)) (lf 35737953443865) (lf 1744981) (lf 811091)) (node (node (lf 127005338443943) (lf 126458467762266) (lf 127005338443943) (lf 127005338443943)) (lf 68723570810925) (lf 8389369941) (lf 69826975096895))))) (node (node (node (node (node (lf 548883) (lf 572024230268092478) (lf 548883) (lf 548883)) (node (lf 127005875364007) (lf 139652607492186) (lf 127005875364007) (lf 127005875364007)) (lf 106115557187741) (lf 68725718556701)) (node (node (lf 270353) (lf 3318163) (lf 270353) (lf 270353)) (lf 15906218155) (lf 35737953509409) (lf 129757943185604)) (node (node (lf 3246879176145877778440) (lf 15704580202) (lf 3246879176145877778440) (lf 3246879176145877778440)) (lf 33538661720085) (lf 58829979639883) (lf 68727060930637)) (node (node (lf 14966579351) (lf 138549740404776) (lf 14966579351) (lf 14966579351)) (lf 101717107974313) (lf 4280040988602572242964) (lf 1851570))) (node (node (node (lf 303109) (lf 141304291885304) (lf 303109) (lf 303109)) (lf 97318121824421) (lf 9298023808194401697948) (lf 6376087583)) (node (node (lf 10403111059) (lf 11275378728) (lf 10403111059) (lf 10403111059)) (lf 11879702695) (lf 7121298999747529801888) (lf 131407143526599)) (node (node (lf 7969822186296669536392) (lf 12215001142) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 103915996881045) (lf 1679437) (lf 62129856929839)) (node (node (lf 864779649611399312) (lf 12214403126) (lf 864779649611399312) (lf 864779649611399312)) (lf 136902151184553) (lf 14899937430) (lf 545000433883217976))) (node (node (node (lf 684626317392527492) (lf 3244301) (lf 684626317392527492) (lf 684626317392527492)) (lf 8560118009301034123400) (lf 69823216705591) (lf 6241853473)) (node (node (lf 99516339626131) (lf 15704342533) (lf 99516339626131) (lf 99516339626131)) (lf 62126769446953) (lf 1613893) (lf 66528037642313)) (node (node (lf 120409073901723) (lf 1187952) (lf 120409073901723) (lf 120409073901723)) (lf 105015777091735) (lf 7449747535) (lf 140203773485231)) (node (node (lf 29139809902627) (lf 136351925076026) (lf 29139809902627) (lf 29139809902627)) (lf 105016045559963) (lf 14564368537) (lf 8389615675))) (node (node (node (lf 253969) (lf 3178785) (lf 253969) (lf 253969)) (lf 129205167055019) (lf 105015911309487) (lf 1859747)) (node (node (lf 10256524826167014998022) (lf 12080701492) (lf 10256524826167014998022) (lf 10256524826167014998022)) (lf 3557187603) (lf 12027628456416746422278) (lf 130307900137643)) (node (node (lf 12684894365) (lf 128653061865496) (lf 12684894365) (lf 12684894365)) (lf 35737953558553) (lf 5436448841) (lf 1007733)) (node (node (lf 56628003282983) (lf 917576) (lf 56628003282983) (lf 56628003282983)) (lf 35738222026781) (lf 120960977551514) (lf 141304224653501)))) (node (node (node (node (lf 1335429) (lf 141304358887615) (lf 1335429) (lf 1335429)) (node (lf 8486322024707362447494) (lf 138553901154406) (lf 8486322024707362447494) (lf 8486322024707362447494)) (lf 139100906021045) (lf 139103053766861)) (node (node (lf 1319057) (lf 3285391) (lf 1319057) (lf 1319057)) (lf 12684992677) (lf 292766964886405152) (lf 129757942939812)) (node (node (lf 101715094462613) (lf 16644104312) (lf 101715094462613) (lf 101715094462613)) (lf 4279896855820162596884) (lf 129206509478091) (lf 16980484331)) (node (node (lf 2214846489) (lf 105565196386356) (lf 2214846489) (lf 2214846489)) (lf 106115288719513) (lf 119311307415701) (lf 8389566549))) (node (node (node (lf 1351813) (lf 141304157634752) (lf 1351813) (lf 1351813)) (lf 97318121824393) (lf 1564735) (lf 69825364451359)) (node (node (lf 1220629) (lf 12214902838) (lf 1220629) (lf 1220629)) (lf 12819226795) (lf 9445602264933327044768) (lf 1071984270166999238)) (node (node (lf 50031738724379) (lf 12886089792) (lf 50031738724379) (lf 50031738724379)) (lf 846776247694688404) (lf 3984911095072614334532) (lf 69826572574767)) (node (node (lf 3615787041520735256611) (lf 128655075131446) (lf 3615787041520735256611) (lf 3615787041520735256611)) (lf 9150449853405433594024) (lf 1777753) (lf 141303956185305))) (node (node (node (lf 630801) (lf 3162383) (lf 630801) (lf 630801)) (lf 58826892337187) (lf 69823216672799) (lf 51683221176352)) (node (node (lf 117108525703317) (lf 16643981317) (lf 117108525703317) (lf 117108525703317)) (lf 97318524526761) (lf 46734412161093) (lf 16712016103)) (node (node (lf 981886983952629915) (lf 16912621692) (lf 981886983952629915) (lf 981886983952629915)) (lf 105015642742935) (lf 14027448519) (lf 1144045712696983726)) (node (node (lf 95119098552483) (lf 116561118134336) (lf 95119098552483) (lf 95119098552483)) (lf 105015911276715) (lf 1794139) (lf 8255266907))) (node (node (node (lf 1302673) (lf 3227943) (lf 1302673) (lf 1302673)) (lf 1053944579064430763) (lf 140200551866527) (lf 15772442819)) (node (node (lf 100615985504407) (lf 12483354682) (lf 100615985504407) (lf 100615985504407)) (lf 12550840499) (lf 15503777987) (lf 129207851638955)) (node (node (lf 14832607389) (lf 139648178307096) (lf 14832607389) (lf 14832607389)) (lf 66524279136281) (lf 14027440272) (lf 1007735)) (node (node (lf 56628540137507) (lf 119860995244116) (lf 56628540137507) (lf 56628540137507)) (lf 68723570860085) (lf 6241869901) (lf 140754468831420)))) (node (node (node (node (lf 1597575) (lf 140754603065534) (lf 1597575) (lf 1597575)) (node (lf 57727649128487) (lf 138554169589866) (lf 57727649128487) (lf 57727649128487)) (lf 106115557138589) (lf 1135028616763703500)) (node (node (lf 1543675923) (lf 1089543) (lf 1543675923) (lf 1543675923)) (lf 1433647) (lf 141300197744825) (lf 4353927054535982596134)) (node (node (lf 119309428007063) (lf 17046757502) (lf 119309428007063) (lf 119309428007063)) (lf 101716973740197) (lf 120410416439491) (lf 139104127639725)) (node (node (lf 4362346521) (lf 126455917625396) (lf 4362346521) (lf 4362346521)) (lf 136901614297241) (lf 118761551593620) (lf 8121147495))) (node (node (node (lf 319495) (lf 3219847) (lf 319495) (lf 319495)) (lf 128104984289445) (lf 69823350956091) (lf 140202699612367)) (node (node (lf 29139004497941) (lf 12885991488) (lf 29139004497941) (lf 29139004497941)) (lf 16040583343) (lf 5570617411) (lf 1071983720075411622)) (node (node (lf 10404368998033204142098) (lf 14228267092) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 2287648496959042666518) (lf 14027432133) (lf 69826438324303)) (node (node (lf 15235063971) (lf 139650191573046) (lf 15235063971) (lf 15235063971)) (lf 9150449853405299277976) (lf 66526426865737) (lf 140754200363224))) (node (node (node (lf 1679505) (lf 3293455) (lf 1679505) (lf 1679505)) (lf 10994736874783114616866) (lf 106115691405487) (lf 7181492323)) (node (node (lf 7822122132367603810436) (lf 17046741118) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 797232803100295312) (lf 14295802051) (lf 136355080093864)) (node (node (lf 2214830107) (lf 98966247473176) (lf 2214830107) (lf 2214830107)) (lf 855785096552431766) (lf 14966972619) (lf 62129856913489)) (node (node (lf 12148056227) (lf 12885819456) (lf 12148056227) (lf 12148056227)) (lf 855787295844221098) (lf 4501419935184131276826) (lf 68726792364093))) (node (node (node (lf 1433735) (lf 3309873) (lf 1433735) (lf 1433735)) (lf 4094009387) (lf 9371810785588751548590) (lf 15638225061)) (node (node (lf 10671546515) (lf 1105992) (lf 10671546515) (lf 10671546515)) (lf 12282388643) (lf 48933703852103) (lf 1062978719843958954)) (node (node (lf 10805829787) (lf 105564391079976) (lf 10805829787) (lf 10805829787)) (lf 31339638497305) (lf 5704933395) (lf 1007715)) (node (node (lf 100616656707747) (lf 136353669906516) (lf 100616656707747) (lf 100616656707747)) (lf 35738221977629) (lf 68725718605909) (lf 2089087)))) (node (node (node (node (lf 873787397950718084) (lf 141304359002361) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 3837174995301750325284) (lf 17046683760) (lf 3837174995301750325284) (lf 3837174995301750325284)) (lf 139100905971885) (lf 1135028616360984732)) (node (node (lf 3025491222364862709779) (lf 1187973) (lf 3025491222364862709779) (lf 3025491222364862709779)) (lf 4228243495) (lf 141300197728433) (lf 131407277777123)) (node (node (lf 119309428007049) (lf 11275477032) (lf 119309428007049) (lf 119309428007049)) (lf 99517816152213) (lf 981897982156300482) (lf 1957999)) (node (node (lf 106113677893785) (lf 138550545711156) (lf 106113677893785) (lf 106113677893785)) (lf 101716973658265) (lf 14967054487) (lf 7986798647))) (node (node (node (lf 1368199) (lf 3211529) (lf 1368199) (lf 1368199)) (lf 6789194545579406164104) (lf 69823350956079) (lf 1144036915530023070)) (node (node (lf 83418980732527781374738436) (lf 14630469637) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 62125695688745) (lf 13624729795) (lf 62129454243881)) (node (node (lf 120407060603027) (lf 15436226662) (lf 120407060603027) (lf 120407060603027)) (lf 4353710855362368028694) (lf 15906611405) (lf 140203773485287)) (node (node (lf 12013887651) (lf 119859250413626) (lf 12013887651) (lf 12013887651)) (lf 4501275802401721630746) (lf 5973286937) (lf 1153058409375531192))) (node (node (node (lf 1417373) (lf 3211543) (lf 1417373) (lf 1417373)) (lf 129204227498147) (lf 106115691372703) (lf 13060772241828601151522)) (node (node (lf 1237015) (lf 10201653272) (lf 1237015) (lf 1237015)) (lf 1466419) (lf 43435608825923) (lf 59930565173291)) (node (node (lf 10537361557) (lf 10201137176) (lf 10537361557) (lf 10537361557)) (lf 31339772813353) (lf 16040845519) (lf 508967238280806448)) (node (node (lf 12148121765) (lf 14227767368) (lf 12148121765) (lf 12148121765)) (lf 855786745484361882) (lf 122610245001371) (lf 563017030879117372))) (node (node (node (lf 1695919) (lf 3342661) (lf 1695919) (lf 1695919)) (lf 3984766962290204688420) (lf 9371806279240076607646) (lf 15906709701)) (node (node (lf 1253401) (lf 14630838362) (lf 1253401) (lf 1253401)) (lf 6863008549520194945170) (lf 3837319128084159971336) (lf 62129722712141)) (node (node (lf 10671579287) (lf 126455112319016) (lf 10671579287) (lf 10671579287)) (lf 66524816023593) (lf 46734814781461) (lf 811059)) (node (node (lf 127005875314855) (lf 128657491050586) (lf 127005875314855) (lf 127005875314855)) (lf 68723570810909) (lf 6241820701) (lf 69826438225983))))) (node (node (node (node (node (lf 548899) (lf 572022031244836926) (lf 548899) (lf 548899)) (node (lf 6715398561535624495238) (lf 128658296356966) (lf 6715398561535624495238) (lf 6715398561535624495238)) (lf 139101174472891) (lf 121510733455565)) (node (node (lf 401425) (lf 3309923) (lf 401425) (lf 401425)) (lf 11879686309) (lf 292768064666533936) (lf 129757943185572)) (node (node (lf 3246879176145877762056) (lf 917511) (lf 3246879176145877762056) (lf 3246879176145877762056)) (lf 2213861519564692815892) (lf 58829979607107) (lf 68727060930605)) (node (node (lf 14966841503) (lf 139649252048936) (lf 14966841503) (lf 14966841503)) (lf 101717107974297) (lf 4280059004650550493204) (lf 8389599349))) (node (node (node (lf 565253) (lf 1157564759124410560) (lf 565253) (lf 565253)) (lf 101716168335525) (lf 9298023808194401632412) (lf 8523604047)) (node (node (lf 12013723795) (lf 12080021509) (lf 12013723795) (lf 12013723795)) (lf 12819243183) (lf 9445602264933595545776) (lf 131407143526567)) (node (node (lf 7969822190145161576584) (lf 12482723857) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 846777897163571364) (lf 7315529805) (lf 69826572574823)) (node (node (lf 1335331) (lf 116560447045686) (lf 1335331) (lf 1335331)) (lf 136902151184537) (lf 14497136790) (lf 4464643554372395663416))) (node (node (node (lf 756683911430455428) (lf 3260685) (lf 756683911430455428) (lf 756683911430455428)) (lf 8560118009301034107016) (lf 69823216705583) (lf 51683221241936)) (node (node (lf 117108525670547) (lf 15704563818) (lf 117108525670547) (lf 117108525670547)) (lf 91880723694654925561987088) (lf 42336097181763) (lf 66528037642281)) (node (node (lf 120409073868947) (lf 16643981329) (lf 120409073868947) (lf 120409073868947)) (lf 101717107859607) (lf 6375989319) (lf 140203773452495)) (node (node (lf 29140078338083) (lf 138550948364346) (lf 29140078338083) (lf 29140078338083)) (lf 103916399648939) (lf 16711884953) (lf 8523833451))) (node (node (node (lf 385041) (lf 3277089) (lf 385041) (lf 385041)) (lf 129205167022243) (lf 105015911309471) (lf 15772475619)) (node (node (lf 10256632915856606773254) (lf 12214255623) (lf 10256632915856606773254) (lf 10256632915856606773254)) (lf 3959873587) (lf 12027736546106338197510) (lf 131407411962059)) (node (node (lf 14832378013) (lf 10201464856) (lf 14832378013) (lf 14832378013)) (lf 66524816023607) (lf 62127843418185) (lf 958563)) (node (node (lf 56628540153895) (lf 16643981384) (lf 56628540153895) (lf 56628540153895)) (lf 68723839311931) (lf 122060489179290) (lf 141304224522429)))) (node (node (node (node (lf 1597573) (lf 141304358756543) (lf 1597573) (lf 1597573)) (node (lf 8486322024707295297670) (lf 139653412798566) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 139100906021037) (lf 139103053766813)) (node (node (lf 1450129) (lf 3252619) (lf 1450129) (lf 1450129)) (lf 15906218149) (lf 106115691421881) (lf 1892455)) (node (node (lf 119307280507029) (lf 16912449543) (lf 119307280507029) (lf 119307280507029)) (lf 4279914870218672078868) (lf 120410282221763) (lf 15906726093)) (node (node (lf 4362346527) (lf 12080185396) (lf 4362346527) (lf 4362346527)) (lf 136902151184567) (lf 121510330671253) (lf 8389566517))) (node (node (node (lf 1613957) (lf 3162371) (lf 1613957) (lf 1613957)) (lf 128104984289447) (lf 35738356244535) (lf 14967070927)) (node (node (lf 29138736029715) (lf 12482723845) (lf 29138736029715) (lf 29138736029715)) (lf 16040452267) (lf 9445602263833815416992) (lf 1071984270166999206)) (node (node (lf 50031738740763) (lf 589841) (lf 50031738740763) (lf 50031738740763)) (lf 846777897163456660) (lf 13758980293) (lf 69826438324327)) (node (node (lf 11208532131) (lf 12214730806) (lf 11208532131) (lf 11208532131)) (lf 9150449853405433594008) (lf 5973385289) (lf 141303956185273))) (node (node (node (lf 9887797121271134814212) (lf 3211535) (lf 9887797121271134814212) (lf 9887797121271134814212)) (lf 58827831877675) (lf 96114251527134608588390430) (lf 51682952740896)) (node (node (lf 117110136316053) (lf 16644087928) (lf 117110136316053) (lf 117110136316053)) (lf 106114751783085) (lf 11953868503918561476612) (lf 15638257833)) (node (node (lf 981886983818403986) (lf 17046683665) (lf 981886983818403986) (lf 981886983818403986)) (lf 855785096552530086) (lf 14966989007) (lf 1076488969238724782)) (node (node (lf 99517145063587) (lf 119859653066816) (lf 99517145063587) (lf 99517145063587)) (lf 105015911276699) (lf 52233044189259) (lf 8255266875))) (node (node (node (lf 1433745) (lf 3162411) (lf 1433745) (lf 1433745)) (lf 1053944578930204834) (lf 140200551833775) (lf 15772442787)) (node (node (lf 10671562903) (lf 12885426183) (lf 10671562903) (lf 10671562903)) (lf 12148170915) (lf 15503843527) (lf 1071986469458690250)) (node (node (lf 8117414157133615939732) (lf 98967321215016) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 35737953542185) (lf 14027423888) (lf 974947)) (node (node (lf 56628540203047) (lf 126458065109076) (lf 56628540203047) (lf 56628540203047)) (lf 68723570860077) (lf 8389369947) (lf 140754468700348)))) (node (node (node (node (lf 1335443) (lf 140754602934462) (lf 1335443) (lf 1335443)) (node (lf 31338833158153) (lf 139653681234026) (lf 31338833158153) (lf 31338833158153)) (lf 139101174472885) (lf 995415378645057692)) (node (node (lf 1812111379) (lf 1106053) (lf 1812111379) (lf 1812111379)) (lf 3288719399) (lf 141300197744817) (lf 4353900032388126785574)) (node (node (lf 88520954912905) (lf 10200743953) (lf 88520954912905) (lf 88520954912905)) (lf 101716973740181) (lf 129206509461699) (lf 16980484301)) (node (node (lf 87045020344130017658339344) (lf 128654940913716) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (lf 106115288703145) (lf 120960574849172) (lf 8121147447))) (node (node (node (lf 581639) (lf 3227907) (lf 581639) (lf 581639)) (lf 128105521160357) (lf 35738356211759) (lf 140202699612319)) (node (node (lf 46731190542357) (lf 1089608) (lf 46731190542357) (lf 46731190542357)) (lf 8781505959783715651750) (lf 13356277955) (lf 1908841)) (node (node (lf 102815008792731) (lf 14630469649) (lf 102815008792731) (lf 102815008792731)) (lf 4353710855362368127014) (lf 15906513101) (lf 69826438324271)) (node (node (lf 11476983971) (lf 105565599039546) (lf 11476983971) (lf 11476983971)) (lf 1531963) (lf 48933972287513) (lf 140754200363192))) (node (node (node (lf 1286277) (lf 3326223) (lf 1286277) (lf 1286277)) (lf 102816082665643) (lf 106115691405471) (lf 6913024035)) (node (node (lf 7822230218758660702340) (lf 1187847) (lf 7822230218758660702340) (lf 7822230218758660702340)) (lf 864788446912544912) (lf 14295867589) (lf 1925227)) (node (node (lf 6241394717) (lf 100065759117336) (lf 6241394717) (lf 6241394717)) (lf 855784546461073558) (lf 16040714443) (lf 508967238281003088)) (node (node (lf 99517413531813) (lf 136352327729216) (lf 99517413531813) (lf 99517413531813)) (lf 855787295844221082) (lf 122610379350219) (lf 563017031416119388))) (node (node (node (lf 1695879) (lf 3277117) (lf 1695879) (lf 1695879)) (lf 3288703013) (lf 9371810785588751548574) (lf 15906660549)) (node (node (lf 12282159251) (lf 14227767303) (lf 12282159251) (lf 12282159251)) (lf 12282388627) (lf 3837319128084159971396) (lf 1071985919098699946)) (node (node (lf 10805829783) (lf 11274879016) (lf 10805829783) (lf 10805829783)) (lf 66524279119913) (lf 6107586627) (lf 1007699)) (node (node (lf 127004935774371) (lf 138552693194836) (lf 127004935774371) (lf 127004935774371)) (lf 68723839311925) (lf 51133398294557) (lf 69827243532351)))) (node (node (node (node (lf 1089541) (lf 141304359002305) (lf 1089541) (lf 1089541)) (node (lf 3837174991453258285064) (lf 138555109113976) (lf 3837174991453258285064) (lf 3837174991453258285064)) (lf 139100905971869) (lf 1826911)) (node (node (lf 10134659219) (lf 10200743941) (lf 10134659219) (lf 10134659219)) (lf 7449468967) (lf 141300197728417) (lf 128108608643271)) (node (node (lf 6789122479188201341064) (lf 12080021521) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 103916265447589) (lf 1053955576194228418) (lf 62129856929895)) (node (node (lf 725166411895472272) (lf 139650057355316) (lf 725166411895472272) (lf 725166411895472272)) (lf 136901614280873) (lf 14564253847) (lf 2039929))) (node (node (node (lf 1630343) (lf 3227913) (lf 1630343) (lf 1630343)) (lf 8560118009301034123428) (lf 69823350956063) (lf 6376104025)) (node (node (lf 86321931657363) (lf 14630821978) (lf 86321931657363) (lf 86321931657363)) (lf 62126769446959) (lf 15235342531) (lf 66527500755017)) (node (node (lf 120409073885339) (lf 15704342545) (lf 120409073885339) (lf 120409073885339)) (lf 4353710854812276670486) (lf 8707854109071898132676) (lf 131407411994831)) (node (node (lf 15235113123) (lf 126456320278586) (lf 15235113123) (lf 15235113123)) (lf 4501284809600976371738) (lf 8120901657) (lf 8523849851))) (node (node (node (lf 1679517) (lf 3227927) (lf 1679517) (lf 1679517)) (lf 129205167038635) (lf 140200686117047) (lf 1892579)) (node (node (lf 17044108140563) (lf 11274616839) (lf 17044108140563) (lf 17044108140563)) (lf 3691421747) (lf 56629748359235) (lf 131407546245347)) (node (node (lf 12684861595) (lf 116558433779736) (lf 12684861595) (lf 12684861595)) (lf 31339772813337) (lf 8781650092566125297862) (lf 508967238012370992)) (node (node (lf 6641602578041397330052) (lf 14630469704) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 1548349) (lf 122060556427466) (lf 4612235521360850026556))) (node (node (node (lf 927837191354318982) (lf 3211591) (lf 927837191354318982) (lf 927837191354318982)) (lf 11879686315) (lf 1581121) (lf 15906709669)) (node (node (lf 48930482233367) (lf 15435874311) (lf 48930482233367) (lf 48930482233367)) (lf 1482805) (lf 3837319128084159954952) (lf 62129722712109)) (node (node (lf 12819095707) (lf 128654135607336) (lf 12819095707) (lf 12819095707)) (lf 66524816023577) (lf 4280059004650550607940) (lf 679987)) (node (node (lf 100617059360931) (lf 14630649946) (lf 100617059360931) (lf 100617059360931)) (lf 95509714816837451367415836) (lf 8389369933) (lf 572024230805094494))))))
set_option maxRecDepth 524288 in
private def p2477943 : Prog := (q (q (q (q (q (q (ReplayFast.packedGroup 6 0xd641be891d1863023c04581fd047930be21684450956101c4944c2d8e5e1a52615c3810f5130a630f85de984f10bc19c4c258bd213142cb4c238ae615d45374c2185de0bc400e4c1f91ae226404080b1016e29ba60ec81d0fd520ce449883294f329e40354c1b8c3e192a60cc56b0ead305e16f8338982b1f1c397843b155d304e0c78439091530461cf824697e3023c046837306c22fc44964c0f816a0c2a606c1950c9d302e1f0848898131e543d34a6186e60b841f08a60980f15c4602c5eb0afd2106420804e98070d8442b4bf58c3e188c5fa4c0187be1f6a5ffc3ed0fb52ff622c84aa97f702e42c14bf9870224725fbc37f0f492fd62ef893897e710b41ea483186f21e92417c831105d2fc64928bef88be12b25f6c3f70fb52fae05c830a884b1bec3eb4423884a01742114be98f7e1f6a5f3c0a701f52f961c58af183fa091229bc41b15e114d629b85350d092f8e1c5834e97c32a9428e4bdf9026205c2318aac97bb14e426c4bd597a21c5c38c8bd497b71adc016802f116e1b0c5ecc8c317af197c3444bd59506018c5e9c41b0fdd2f463f587ed08322a0a5e7c3750082041a5e6c5c313f12f2e2f385df0b5602943078148979305dc0c184aa9507183c5414bc788be205a5e2c41706512f0e3658bc186fa1ea25dfc5c50b4d2ef6217848897771f244014bb983ea0d4a5dbc7950d7e1e825dac7cb10052ece35b87a097631e2c42b4baf8f161e8a5d6c6b70f452eae38e87fe97531afc3d14ba78b5a1ea25d2c20306a52e8e3cb87a297431b2c3d44b9f83c20cda354c6a90f092e761468062973716b43d24b99887620025cbc6c70f452e561d087b69727199c3564b9183c20d4a5c7c5c70f752e3621d833697171a143f18590970f1e6c5c34b8987421ee25c3c43b10052e1621a8802970710743f64b818cc21e125bfc379165515163c987a08a87150c2a24b7d8d721ea25bdc2ed08020c9a5bcc6c50f512dde1b688578f2e1e9241cc06b1072215a5bac3ed07752dce2b5864e95931e3c5644b718f061bc25b7c42d10052db635d84fe96d712dc2784b5b8f322d6a5b4c3890f752d9e0ca810696cb10343f84b63828e0f725b0c6c10f452d7e20b87ee96bb1e4c4014b5b8e721ffa5acc79916af1c9c3ff4b5587ee12225a9c417064d2d4622f8af89637114c58d4b4f83fa1aba5a6c2f308d20f5a5a5c2c504452d2631c8b478e8e204a5a2c2b100fd2d0e26d869296830e243dc45458a8a1ffa59fc39b0f712cf630f87fe96770e6c5694b398e4e200259bc3df09112cd6397869a96670b9c19b4b318c3e200a597c0230042041a596c7971645161e401854b100116062c087690b0d2186449886096571e2c3d24b2985e6101c1eb4b278a12130a592c51b0bc92c8e3c387a496431cac3ff4b1f882e0e0c2544b1d881a0f5a58dc2f306a12c66192868a962f135c0314b1585d60e241a84b1387ce1f6a588c62f161f14642f34b0d89a21642585c71900c52c2636883a50f6d2c1e27685aa960b18443f54b038b861eea569c5c30f71009e013802315a52c061cd87b695ff11645314afd8c46200a57dc61f0b492be6175838306a12bde31985aa95eb076c1934af38a36179a578c41900c52bbe175838506a52bb641187b895d70094011830c95d30e7c3dd4ae7872e076c11f4ae58c6216aa571c5ef0fb52b8617b82f5003921b6447886c95bf208c188c38f0f6d0c1e183876b06212b7640f87ea95b7208c56cc38f0f712b5e36687b495ab1c343f64881911e2202569c5710b092b4620b84ae959f0bac1c48352959b207c20b87ec95971e2c3d34ac985c20fb41844ac785be0d741864ac58a72018a561c16d0c3614c429e86f49583135c2c6832d082a2afe2098062957b15c43c04aa58a622a9255dc5c30b492ae634486870a761362556c55b15592ade3a4855b00fd2ad613386f695671e243d04ab183ee1b443584aaf8f262002556c2b500fd2aae335801c94b31e3c52c4aa98a660a140314aa18cc62a82553c1e70d292a9629987ea95470f242f04aa18cca007254fc25707b12a763358784953719943c24a9983da07bc52bca5700112a5e0568582952b070c3454a9388da18ec40d4a9187ae2a3e0c385e0951b051c2f04a8b83ce0cda544c53d0ddd2a1e3338784950b1a2c34286d303bd2a0e3068062950310445344a7f85f20bec00e4a7d8de21bdc148853300c529ee15881c094f3213c41ac04f106a210a53bc71f0d2920be417800894eb19b428d86f494e71bdc538c66d0cde0072537c009009e20bc448884094db20744094a6b8b5a1e82534c7150e26018a533c51914cb18d42ef4a6385da10041eb4a618f160c2252fc6b90f4129763c18a4894b71e6c222880094b30fdc3ec4a5780d620cc449884e94ab213c0354a53825602b40554a5185ce1e02527c4bb09721bba3d5c7970f421e9435c836713a91ea63d587630f51293607885a694971ae43ca87a2949307f43584a4783aa0bc418e801d148b13542ca4a438f121e92520c0cf0b2928fe35f89e4947b1ae451dc6c513c128e60ed8688946f265435c8998945728ac5144a2d86e6268a515ca2b145a076c51ac9a314670df44b84a3193de28be35c89f2945b28ac1b5836703b625d2515c359064e28a651389a306e62622513c36106ce2632512c02b014205740a4806d00c5) (ReplayFast.packedGroup 6 0x1e4c685c6230ffd342632f81db0d9e1a22683c43510012b46047808d07362b42682c2e1061531ce367868497e30d645f88c7312412146428806a9a071b143d04d0192320dfc4964cf59272014402a861719ea186a67fc79719da249267accf512a2188c2f485c3126233cc4a44cfd85d61e1267dc72f0ffd33de222880299eb16b463085c31262252467a8cf699f301b446c834917cd33de67887a899eb332c64f892519da24b2679cca7128933c6362894499db207c5e34cd999b2205a66dcc1712412a8602a80510c36253466c8459125a31842f488d9113a2a843c28a7f05da0f3c49085e707ee1e3c28d8cda954319845504cdf87be1f82550cc6100e201545508cdd8032051c6214aa191b222745504cd998c201540288cdf19b22074410894d128a206c496861b19da33c43c18cdd07ad33c64a086fb0bd21e141768cef124133b64a68c610bd2236444e8ced07aa29fc1768ce712421be4677c3f70f1e1f82676c8d9113a1ba4371878519ce29fa675c1bd0f0933963c38ce38f82109266cccdf18c201bc036805300a2206c67183d507ae33740a5801719b21e1266ec14719ba1e12671c94905da24843c582f3124a0d8417d82f918c2206c4a28cdf00de01b4029805119c633ac0a583d919ca09aa675c2ed12421e2c179892506c21e5c304893519d316c43d24ce78a3629d41e985e699c70bb4490878b05e624941b0894500aa014430e861b19c6339639e8a4b1279338e17c88d9113a29fc3c1807100de0154029874f0e3609ac1ec85db09aa338634286a10985337e630807100de236402a805300a222743f38cdf0f0629fc17c82ed0792206c30d85e70a3612e43a7871b0d161a1436781de99bf1f9c630807100aa014430d881b0f0a337400c81470bce0f74375851e99bb01c403788d9113a2aac538874e99b725043e087da99b31ba41354cc9811a022c1d085c91991333e3e187da999b1f0c3eb4cc7878e1bd265ec821011e023422f838f09592ffe3e28bfe991b0d9c5964b138f8a2c4a643c7c507da1f7a63ec041043d31866438c8d18c2333c569894898c3323463e8c61197a25344a88c870c3e0d646638ccd129133563628930998f1efc2e18cc70f69334e03688d9021a027c07d4c8d991a24946308951197a25343df8c7d190e187c2f4807100da18f42eb8ccf1292170c66a878f1242336466987ba99b325443df8cc78d9a331c4a24cd38736334a66ac951129a1efc66a894519b21ebc1d2892500de23643ff880318b21c743938445128224f449486670d5e2ad41034cd992a225343df87bb0fae2514038806f0df21bec4a086cd0cc2335e3a986ee99ab24944a887bf19a72e1c4964cd185da0f5a667cc87191a24946658c61197a253463e8ccd99362c8a665c08d01160d641b0836d124224642e28cc9819e04a2646cc8d128932ee37c87d6991b32344a4861f0bd232ea663cb57127932366308951197a31f4643861f00e201b446c889d0b86331c3dd87b90c7a175c4a2882919920bac3c28ccb09262c5407b8a711919332e33a8326999325343df808f011a014c02887ff1006316438e8727085a250449e84a50cce1bdc21483c70f09331e6308951197a25343df85e9071e0e244968921198b0fdc661c78f0fb531f66308951190e187c2f487930f36252449285c31262330448c85bd18fa2512660c08d011603c465fc395024d32f6643807100da182431e4c61928a014402a86310c36321c30f85e918c2252465dcca712612fbe047808d103e2fba65cc2f50f0932de38f8cad8caa1a4a653c56b0b76191a630c81d0b861ed463086d31239318640e85c30f6a1adc3dc89450c3e014444e8cb1127a329c498856b18c224b41d389190b7a01046564c61926215ac35b8c60996b0b7c1844cb383ce0872658c81d195f170c56b4cad89fe13f426284db0b2a169c04f80d2995716f43284c61858a20743b0875f0df21c7438f8c61128132a6216871d1029329e4988b89167e246449681950b7a192a652c4ed0985328e064832c9943076c36a4c9f811a022c1ac836706fe249448c80f10b8a049a64ec0f1177d326e2dd8930993316ec3d24c97875a033c1d94c95897e13c2643cc871289324e37483dc9923171c5c44c8f8b622aca643c9350c3e17a46434c8d928231663e38c5899171c9c3cc87c70ffd32263668752990f31fc4984c858f1216c452f4c838b66319a640c0b9061931fe2d78c7d8ad6191a63dc2df0f0131e6162848698e30234045835906f231c263bc6670ddd31d6078891898e7023c046835906ce2b444964c71923203c40934bf78f1216e45fb4c6f80a2227407880f701a931b602a80510c3931ae029889d0366077a634c4c50afd319e0ca864a9557236444e86691555319635b86cd127a25140f38c63858a0882630c06f00a6205440987ed0fd631841e18269037a06fc3c24c6180e2015437986f10bae130428e4c5f8f72123c037806d081a2d042394c5d858a1d6262dc08f01162bc61c98af098b31c843ff4c578c12177a62ac3c90291314e1c7892498a30e4c1a94c4f898a1612626c5fb0fad312e1cf87b69893080c35a4c4784061ac2622c19516e5310e28f85e695fb10d457e4c418e5e1a4a61fc195020130f6173833898770e24175832698731c7c60c4c37858a30d62b5876098671e5c4928795127a)) (q (ReplayFast.packedGroup 6 0x25246368a4718c201bc036889d11b201c402a85a50b461bb440e881710261ee436f834508e629c43c283cf1a6a29fa538cc6d18622524376881d18c201c446c88130b461ed43508c948ddb291c6308c311292168c26d85a5113a23644a886ed01ee336c3c2865314e225045558cc9127a1ed43cc872f0d6e1a4a664c89d11b231846188949148e169437680f718da168c66d878514e225044a887e7128a332421683450f761a7c49e87991ab9336e6a58d3515c133260368051113a236403880550f0635546b183d502911bb64a88c61148e30c44a48c6d0b461694304808d011601bc036805300a2227446c8055124a1e6c664892d08f610ec37687e7128a336c6b08d590f0935860538be70252036417682ef144a007469ac4bd0bcd336e4a889250f3603741ac8339124a0b7c173892112520e8469a46ed924a31845238c31129231b42d28cc9125a10ec3dc8359124a1e6c06e806d11b21bb407d83a119b51bb63cd80dd00e2015405380a50dda30f44944cc980da2364038805510461ee41d380fb17ce359a36fc345074e123c07d8be70fda33fc36f878498db31b4618894900a201542e1861c98db35844a685e918da3324490878f1ad235ac5ff89289adb20843dc4d6b8bd2291c63085a50b46023c046889d11b229fc25e84b70bce16541e483cf19a6336425289511aca24b26b4ca471ac231842d285a311b201c46b480eb0f0a2aac64a4d639ac61e126b4c5a500da2364038805501f616946b3c7850cc233fa664ca4718da30c44a48c610b4a3584037806d11b201c402a8cc901f62f9c0528d6712a21e1467f85e70dce206c4098821154211ca6b3c5a5014a249403880551ace10b422286ed1251359e2d18d6712491bb666e83dd0f0a1bb42f34d678f3625343df8801128a1c9c6ab893d09da34ea6b2c7bf19893586618894918c2014402a861d0b862aec2d180f71ac1358e53884bf188535862e18cc100a2227446c80711ac213b45558ae10f0935862788b6b097e165467e80d29aab01bc029889d11b235526a4c5ad1659350e69387a29a7f332c5964d238f0a1bbc378851b037a348a618cc311289349644e88d9003a2b8454d4cff803202946214c31948e17a46a48609129a1e1c6928a471a9230c449886c50c1225343c385ad1a8633fc49e8a471862352449886c50c1225343c385ad0f3e318439e8d39103620b422f8d3e99ff291c6a48c3112621b14304894d0f0e33fa6afc1db0d1535766ab8d5b8f8e20026acc783113a23646ab88010f961f1c494894114e2051c2f386ed07b9355e3938721127a199c4a04d55837e29c41354cd998c233626a9c1db047935266a489250f2e24d468c89309aa301b40288d4f81520522673c70d19cd352649a8d49127a32163ca8c849a93291c630807100aa352407885ab09da2b846a787850bce199c28f4ae1913a23645704d4f9a96353632f87849a9701b402882f305ee05226a4cc310f3e172a6a3c5ab01ee0bcc17a8bcb0a3600726a2c06f00e21e141a583490d6a205c3a84d438a8a25426a0c65f19f934fe49287970f4134f600c84ed01f616aa69cc73d102533fe2d68cd58f2a1e82618cc6119aa33fc4a68d390b4a03c448c8c31127a1e543c385bf0f4130c669c8c610b4a03c448c80f70b46335444e88d909da24c400e85c118621ea2638c041123930c61ac8c710702248448e81cf186134ee44e88d918421e1269cc9250f2e33fc4a6878719aa1e8c02880551996187269bc3a3094933fe66a8a4718c2182467f89349a6b01b446c8d3381f62f9c680c0a507ad33fe2d88c8f0f521e4c3cb85a512a2249467f80f11a0134c62dd87a89a5f16ec3d04c5385fa1e12617c08f011a10b46178c53095930be047808d185d34b60ca8d2b858a12325ddc623177534a60fb86ae948f014402a8a470c35349e35f89309a4b338c4a04d218e3a200268ec6bb0d25346e1768b809a231b343574cf58b821ea2523ca47128933ce3938aae948f291c4984c8b8cca2a6c0d9868a98bf16941a48784948f291c4a486c518be014402a8c8b103e185c49685bb193e1ea2645ca47127217a44a889490c4633ca62fca471292317c49c8c610bd22514498881312a2188c6534a4798be24e463089451a2225043e68a470d9a24f438f8cf51026322a67ac81d191725443cc8d0a948f317c6888941128a33d449c805300a2227446c80550f761ed440e87e312a2185c3118c8b0cbe1abc3438785044e06e452381de9917322c49e4d1180de014c44e807100aa1c3433086f10dde147400d84b904d22a1464dc2ed0f09317e67a8c6100de014c028889d11b201c402a8d1b1936252468e8d2118be1d4c36686850d0e344430b84d50a3a1e1437a8d2394fe09a262fc05300a220743f687b9102e123c62f842107821e12690c06f00e21d443a78d1f903a2b5a68ec06f00e21f8c3868ad70e9d326e68d89450e3a326c37c893119e2306268dc06f00e2198432f874e9a331b142da8ab29a2f1e4c68ac7c91a15326e67a8c61193624f468a86850d42168a68accf500aa01446308617193624f444e88d909aa1e142d185a50d42029c34381b30039326e038868f0f2a251435c8cf518c2236464d8b6b0b45326e64d879f0d0a1a2c36a81db12421e2c3d04d1385e21e12688c07100aa006c0d8851d0de9343e3e487fe9a1b) (ReplayFast.packedGroup 6 0x2e4c4fa8ba908b223e449a845508ae01fc22989a7085a1b3c6d48dab13220b7c32f89f909de1e6c5cf86b09a671464333873f0ddd2e4e427845913f2208c4fb8453134e1e6c3df8ba90da223e449a845508ae01fc216880113e613bc5c94ba9909e125422989a708b227e43cd89ef1a6627d46d68dab175227726e0c79b14621e8a539c9ed0a322c441e8814714e536c621687bf155d34ce4f7884f08a6269c22c89f90f3610b441189f313ee29fe3938a2f8f7e2002427cdc10d6e28bc47c89351176213c4ee8db113de34cc16889f30d8a27d41d28db50f7612744108a7e9ba312dc3584a7f8cbe171c6e8807b0ea2385434382250d622e042768a7e9ba301fc2ae8d3d1bcd34ce4ee8dc11c2234cc4ee8db11bd934ce4ee8dc11c22370435b8a2f134e0e944118da913ee26443c78d3307be1eec47c89351176171c6e84d339b8227741d28a2f0d6e1eec6d889ef11f224d445d83a50b8e01146994e158e221b8c387873f1c2a0f6270dc1d9048d386637186869c2338444fa4db19b62370270bc6f90fb1385603f813700c5384e37285e49c231b144f94dab86b20d846d54e0f8b7e2dfa6f4c1d90d0d213e6e089f313ba1aec4f7865f1bd1210e0ad84a885431efc701873500d6213c449884305421c0c380804e9c1b16fc3d24e0b8e1e1bbc29786849bd3370435b88f9117637a2704c18107ad381e37c87589bfb097c1ea484d909a01aa6fdc28504d5370651789a71b8227d43cb89dd1bfa37044fa8dad1bf538160c58650899f13f427f84b3099d380e30083fd0fb50a863ec87d707fa0fec2ff804e853f0a8414f83369c0311346ffc629100537f61d1839712be26442e08b7e816b02d41fe830a9093013c44288489bf728bc4d387971a5e27726fcc7c11bef1bec3ec4df58bde27b26e8c95f008a0d7c6e84df3898a13da6f8c2b9048d37066e08def874a36d26f5c5c70f7137066f583a5145e269c41189f313ee37bc4c8878f1b5e171c3d6895f06be37c46e089ee9b9f188c62c4dc191f224d445d8045145e269c4c882df1b820f7c24e8dce9b8323e449a88bb008a27742b58a2f1a6636fe15c875e9a6709146df84a503f61e0c53f8d3309da1ab42d5817b1b8137c64ee856b11f224d445d868f1b5e171c3d680450ebe1d5c6c582b90df227c412282470cc206bc5c081d9150a083c53f82b3149d37be1d28da89bd737ac4f9871d102a27e43938ded961227ba6f5c71d11f222ec41089f913e61c9c39089ef13e21b443338de98d5a13b46f3ca7f0f0937963df87d8906720cc0044de38bde338a5b8cb7107a9378613283d49bbf02b41854ddd880e1fb26edc0a102ba03626ecc1b9036e0f526ebc7830cc2199413583d49bab1f0c6e9c5ef0fad374616f8dcf848e070c1844dcd98b227c26e5c71d10352e4e38e8721172627c26e4c3d905f209aa6e3c79d03da195c34a4dc58a661c6a6e1c26707a937062ae807e9b7f0f5c6db84a49b7b0bb41ea4d3382ee127c6994d0185f634026ddc631103536e61b087a29b6f05d40ad819e9b6b1b4c3db4db18d7627ca517c93507162c6c07882f3069e07f44f78a2f13ea03e44ee8daf1b621edc41189f313ee2e046d9cd8b13e136c63d6822f095a129c0b2819e9b5f1b4c3dd4a2f87162c6c51780f10b7e257a66ac517098528be1c58dad05e60d3c0fe89ef145e33526d6c78b1b5726446d4c1db16f5369e1ee83d502be29f26d2c4010949368e0fe834e9b430b9c22283ba9b3f296c4008d9d886a268a6cdc20306ad366630487ef1b2f17842ef829102be2a9403144778306061c55d447588ee01e423a4c478cd6311a6cac4671559364e309861100c5364624d8493069d363e02f8061084136360c384789b1715ac38f86bb1b131bec3ab4d8786560c9c0b480d49b0b117407683509b071e746c0c6550f0135fe4e083e713a52ae655c8d7d805e1a226bdc6550d2935e61738d77885e0cda6bac1c3043d35ce0e886869ae31e7454544fb808213ea5a2c03d168935be015802f0b2935ae05c81069ad30b8416f89a09acf170c2c94d6388e2358631d88169abb243403f4d59902e35560c185aa9a8f006400d8c52909b22444264d458972147a69ac02b005e165a692c81b102611644164bf185c20c225f7c81f06b22fc45f789249a4711a41ab4d1d8eca1ffa67cc7bf0fad336e16287609843227446c8c2099b30f4c3c24cc985e61e12636c3e70fb92aae3c687d694e324b448e86c9186d1b7e5238c6100da227446c8c31129231b436f85c714e216ac555878517ce0d2c6a38cc9127a1ac43d68d449993236444e806d18c2291c6368c3112922aac3c28a710b561b7c2e38be71a8e25043478ae105e62f2c25c89290f9e0d0c17a82eb19f2023c046806f00a601c454289450e9e1fa43f1871f103612bc4a8892d086a1e644004aab98c230c44a48a4714e21b7c3308663155532560ca8488955716ac2e3806d11b201c402a8cff1a4a03ea538c8d900e229c425f865f09e129c626d8a4718c201bc44e88d900e21e1466d892514e2179c6a883cf07a629fc66c84ed127a2aac3a986f6955725443cd89311282254439786551a3a2512538cc61148e31b43c28cdb124a01bc029889d11b201c402a84bd0a3e29fc4948a710e1a348a538c8d900e212f427880550a3e1c7439e89510ddb1f2c52d46df9862))) (q (q (ReplayFast.packedGroup 6 0x1f445024ebb8fd61fbc20d8a689d73217c4284eb785ea082275ac3a70f713ace55284c30a7614e43f54eb1832e20dc4334eaf91b6245c4b081558ae217ac323864b0a86211c433819702aa174a756c3df17e13aae755837d06e625ba755c97506ee2632754cea906d60ddc4c44ea992de0d844b84ea786ee1e92752c7cb0f9226f2730c7cb1b3b36747304ea38b2a12dc2d34ea18bde280274fc6390c76005274ece77097e169a74dc42f07ce121a74cc2671b4d3a5e466890b128e28644b4864b0c8e06440c68e958ad2158c53c4e9381a210541944e919d2225c41c089569d230db41b589529d1f16ec4bb4e8d8f421e4c3cb89b49d1706040a54e898bde2812743c17b033d3a1615782b303813a0e10086b49d0326c44e28cf7144139fe03e85551cfb1bdc48482689cf71f143e089c09cf315642aa84c29cef00fc01d85a69ceb259c4b18d8b12b939ce67b89568a9f153c0484e718f861f044fe4c2d8caa1e646164e6f8bde27f2736ce611b3a33dc3cc89aa9cd710d422289a29b3b200c67b8d9c9cd333dc733c9af1ccb31644d64e6383020522730c9b7170e26826bec02d1af9397e0078661122a38ea67bc79b19ed39762de8e5b8ad6396602084fc9caf157431e8079030a1d4c35085a69cab00b4015832a9ca719bc728c2ef0f09393e3e287bf1391393633687849c933924725c5bb0b7e2572724c9690b7a279a723c6690d5939161778785036a0c9a023c08b008d390e2ca85930a72186c0b38e41808e04a271fce3f12e20d944a94e3f86f60d8c4ab4e3d819a164a71dc66109aa146c2cb86ef121217943878a249c73002c00682fc9c6f006c0de851d0ded38c6336866f003923c67178e3111e123d633086ef0aaa23d2718ce310fad38d62ca816b0b2124566308607122938ce07b83509c631f641f685ef132538be3e187c5137938b616a828b04fe1bc2715c5ef10dd38a617e803b007a0d52713c02d00560cba712c03f007a1ad2666c9b1117e06dc1a748f58cc223d4378868b11fb06c447e4bbd86b20e841c48967135e06545de4b3592aa0e544c44b298cc21bc434381bd11f924562eb860b1212018a478c8f1199a26f2488c42f06c6121a486c51b0985242637782850ded24163ce88f8920306541bd848c91fb0a040ef48f985ce10bc1b18a8a91eb293c33084d70a3a1bba478c5ef137923b63cc8b3491d31e1c710401d91960072472c8bb11d1238645a88e491bb22b447048d991a6237245fc8cf11b1224e46a88929123231c448488f916e223a446c8a91119221e4508886910b230c442487b914a21ea438c8b110e121be45f886e912f114c594407f913a01fa435c89d10d500e60148038808f00a4023404580520112010c0830062008203fc89700fd005600a807e8027004c03f4011802201fa00ec909003923a647c801c91cb23c400e48e191d2007246ec91100392366486801c9127245400e4891920a0072447c8f500392236472801c910f237400e48859202007243dc8e1003921c6476801c90df23f400e486b91b2007203ac075003901ce039801c807f00fc00e403d807a007201cc039003901de03b801c807700ec00e404f90f6013a035c88500d5211e4468846906f223441b4009911e002242fc88f10bd21664478858907f223c41f4855912621c2429c89110dd212e448886a8cbb221c32e406b90aa01aa423c85300d5013e425804e908b21140274837908e013a004c837001128fe35c8a3e956b19bc55a4ac1805e2b02670c66919c131961b18c64953300d454c4d3d802a34f25efc03f17bd02d63c780b49c031e6c7004e238f1e380a705c6611c152cd632a8b349c431e4c3d14d95807e36526cdc2f51b3536161c68d8497ff1e3c5ff4b1d85da2c7255bc36117612ac601f8ab681cb00cc07242c9810e0b22165c0870595065e0428196817b008c05e42c7810e0b1a0e5c0250395039e01980e683e300d40f844e5806e1392273c03709cd010e3358ab0804300840214e1f8f7e296270ec8231bb936a61cd8b7a99830e5c6d44ad190462b4262dc5c719812dae01f8b6a97bb00bc5ee4be78da2316a2b6c03b17cd0246048856c89e300fc27840478072011a2b7c0910add034e01580d281af00ac06b40d58056035206cc02b01b10b5604782d485b3023c16c42db811e0b6a0d1c08d0345069604681a4808b00e4022419f811a067a556c03f155903ee01d80fa841b00f41064207807a081a26cc02f09b1036e01580da85af023c16b41a1811a0682105c03d0415083e01e820e841300f410441df805a077a6dbc08d1b6d376e0158dda9a8b14bc6a24e15839e075c1354e11832a0dc42444ded82da1874030842a9bcf14642ef4dab8a321bd25c9c42d100129ce27786b4909f2e4c4f98dab109e114c4d3845913f21e6c47c893508aa115c03f8de713ee29cc2168935117620046ad87c913e227b4333873f1bd929ce3cd893511761c7439089f10cce37b44f687c914e537b628c86ef0dee29a41e8860f0bc9379e4fa884f08b227e421687bf155e213c22c89f90f7e114c4d3879b11f224d422a845700fe1c7439089f114e710b447c88bb1006188c5394dc18f16292a6d5cb9313ea28c46d583590746257c6d6c5bf0f5136ae5c989f51b5a213c22c89f908a6269c6d58dc097272e4c6f74ba9885a28ba5c9c84f092a) (ReplayFast.packedGroup 6 0x3dcc4ba83e11ef638444a94f7b8b8e16942d180ef01d605242f38553097a147c73b8f7994d23dde337825d0de13d9e48e88a51e6e187c6cb8a830c1a341c4ba85370fda0a2c40086ed085a3d9c4b84f378ffe3cdc7b9c8a5123a26043908f729eeb0f840c784889ee73b0c4bf4ed185c20fac6ccc0bb06151fce64c87f30f961f3c51189f9142e182438687ea8fe732643f98d991da13dc600a801100793dbe02082209da3261450f83771da12156430885504aa0ef404b81349edb1984388868a9ebb010427f4ed18f461b2c4f44d99876e366446a895113f218243f787eb1b2e0a445ea870d1eba10826cccd991da227d27b5c5690ead3b467a889789b33182469a8ed11b320ddc1b7894917aa275a6ccc6090fde1fac1488d35076e3dac30f8d990bc2177c02a8071144a165c3868d449ed718243f58d35076e200c21a8f6b17aa1c344a08c5912893dae30487ef0fd60a444eb842102d22e6c2c94e73883614dc552853b0bca39cc2cb4ed18c1234d448e8d970c3e3b427b2c30b0f4a02b42d685928fe732643f989f71446170c79887b90d9a286c506872710021bb421a89b3071e27627b1ca1b0e4e28323f9c7f312a23d7c4fc47f38fe624d445d89791ec6187c6cb860d15063da438c8f649ed30d641ba87b90b8e257a7b3c38f094d3d9645d89350fda0f7c29b89cd086a121c16289f29b2f1fbc6cb87ea9ec722ec49a8bd5170a2732761cebb0c1a183c7614f6194d21fb23f9c2e10c121fca7afc6090fde1fac1488d351b321c3438b80631ebb057c0b485e50b2e3b562aa8d449ce702847314c999d7a3264739899f1daa26727adcc8f1e1b1b2c4c74ed59326188c76a8f0d0ffd3b3e39086ec9ce73264739898713f228147678f5514413b3e4fc85eb0ae2261c7678bfb12d93d4e25b85aa9d9f171c3da87b90d9a0e541d38f17141d39ce64c8ebd1d9e3d4c7394f598bfa17e441a4f539d9e0ddc6748f529eab0ddc6744f539d9e3d461bb87a30d962772784c2f70f0939ce75e8e7313ee280c50f8623100633dc21a8f4f136627644b5838f1bd539ce75e8e730c4618a431389ed117a23ec49b8a011e1229544268f5312c23d447aa8bfa9eaf1c9c3764f5581720dd42fe85f910820fa40e483069ea3188c2b985751ea13d4e2e387b50f721b341ca83a713f627fc3938d9e9ea323ec45e8833038a3b72784c44710021c7439b8f08984707140e48c229e1703740804edd85c20dd46404e739d7a1ffc38e8e731dba3c2678489fc9ce73af44018435088e112421683b71ce627d4467890b128e3a044eb8f4f12d203c41c6835106aa0bd417b803d1d5e16b40aa4eaf8b4e169427684e90c7a01e41044e739d7a200c21a844708923c2c7a78e730b5a171c7574f4f8bd615c45fd4f0b8ffe1c747858f0913e13d363668bd69e9715cc2ba882e9d6b171c75a4e738f723b6c7a583a71ce53d2e67b89a29e9331fc4b34f478d9a27427a2c5af13953d0e2b585bd0c8d3b3e4c2897b0c461ffc38e8f091d9d2fee2d98bfa9e83187c06e8aba9e7f2e144c64f3d8b76263a79dc4b309cd3ce62e18ad89e6f2e144ba4f359d521e8a799c56b0e421d5a798c5c30f693cbe49d88ff14f13cb62de80411e5706540824f29920224444b6839513693c8e1bb87a29dbf1714656c0f10b49326676f8cad1e46188c4bd899314020ddc64c89de9e4732b47914f27832e1942792c1e503c6295a76fccad1dbe3c8e510899f130e3c661bb89eb0d961e8a77cc5c50b2129860e18a609dbf32b476f8985143e27a42dd86cb0f413bd62f68ee98aca191a76fcebd170a3b7c7748f191dea340c77c4f1f8d121a1414781de9e333af43ff8ee90e4226044f286cb1e313b7e78f8ef90b763b7a790c17b0c793c7e7748c591e3b16ec4f24edf9dbe275a78dc0f106a13c663d08ee8995b3af42e187b50d9a32b45018a2314362834789c62316ad3bce1628900995b170c3da86cd0d6e35bc779861f0b46136c6568951143a283c5f08cb7142d32b6311893913fe27ec3938be1195a27f25f0c70d17c2364c3f54ef38b861ed43668ebd1e263bcc4cf4f1583ce30b2789cf150b861ed436687b91e26261c50789eb0b7a25b41ca83a71e2f26d448289da9e2b0b847898a1d13d615ac3f985e90c8d3c4e2e187b50d9a3af47794f1193960e3c4d24f0f942215ac4f14be18e3219843f6828d05061a2c37886f509aa155c5f047f38b861ee41ac87b51ace1644056867d06160f7c3f94ef390061ffc21a8ef318b21cbc5044f0d932e1c747844f0b98b227ca784c6610e1a1bbc3f587ed154a3c0a783c4c503862f5a782c6610e1a1fac3f686850a723c0e0b686169e0317ac63f4eff858a0dbc2434efd8d9a278277dc44506713be64e58ef793c622dc4988ec49de73bcc3938ef5942227544a288cb1d893bce461893d13a23b145034ef18cbe1b343564eef9d561e92776c4d509853bae32f86849dd3275c76f8ee798b22862772c2bd0ebd3b8e224844714f13b863c183509dbf233c4a48ec514253b7662c89fe9db71ee41c7839512b53b662e48ed7872a1ee276acc5913313b4e0988a6e9da3200c21a89751d8a3b3e4bf8c5913013b362e48eb49d9715ac27e4ec986ea2fc2763c089010a193a762cebb0c261844761ca690a6e1fb2760c939002a0044009886e9d7f3a9c4fa4ebd8f96)) (q (ReplayFast.packedGroup 6 0x16f44ee859310a717a45ff43bd886a11141de892b12663ce449143bd886a111421685cd013609540198031006a23bc4738105071e062c25687b705721adc110425587da0b8405a8f8517e22bac223844917fe17fc7dc83bd15d602d42ff8841109a189c42981c51f7a095204dc5cd01351b763138e730a8617fc758864e81370fb45f881c505c20c2c7c28aeb088e11245ff8e230fb217fc7dc8841106e214c42d80bd01361e041de86dd04a93b764d38f9d12bd1976078812489bb0e3476e4005888e112417083ed17fe388c2f485ff1f822bac5f88f85061607144248837015a216c26e85ad0c7e3f142df80bd000a026c3c080010cb93f162c989f48cbb23a4360865d1f7b0a843ff44dd9f820b845758f8507da0c2c0568835088e112459189f5121629542c98597098a279c2b08fc3015e01047de84dd09f13f0e4fa85c512d13f064a38b231f7f16ec4974fbd97e23e140e28a6e9f7713542c84fb985c23e141858837012e218c09a4fb790020b841f6829b07713e9e05d830e9f3b171c6564f63838a3d8a7bdc5750166160a79fcead04353bbe30f80f106a216ac17a82f710f625dc27686bf12f93b76467842d0c3e1ff4078835106aa16ac17a82f71c52078426d89e709da282c36186989d5b17ec5ff4e738c4e3ab23f9c84d0fe6295264cc5b11645086e1db8c990436267c4548921133a1f2c76e89910c12365c30f8f3f0c121fac3f78e731b2d3b764ce87cb12de3b744cd8eef1ef63e9c7ce898c9ef71f2c40187cb0c3e3e9c4c68f7b12aa065424582c513313ed64cc872713293ece4cb872113313dee49088a91b2e2a0c307860d076e3e047bd89891f631c743764fa7924222a47618999132e1c844004f9d86f60d8c4aa8f8113113d9e3f78f670fd93e4632f86869ddf1f2c49088a9085a111421a8989131a0e3c76187b91332265c39087ff115224845e8861f1f22365a76ec99d0b6224844548bd51ddd1fce42084cb1065086e3f9821b130a288c7ce896b1dba27647d1c4351f1d3b767d08a1f01720dd41708edd06153d8e2b9857510653b7605c85b307be3b747d18fa703861f2c2bd8f6310013ebe26286889ec71c747d58f629f5b19843434fab8cbe3bc42768ab89f5313342c04fa78f961b3450d8b3914193e8e216844513660e3c254818b179e27a27d0c5b316fd3e7e0db82689f3b26147ce8377143e0dbc75a89d89f3b26146748a1f1f3a27642e38f810f6a26cc366890514193e766748eb5143d3e6e4d98f8b8672200c06e8afa84371fcc64c821b0f961f3c50b83b711aa2544761857b15aa1c343308d8f0fd62a0c141828d14ea30be26c868a8437086c4c38f8b06de30bc4ed4f9393b63e3e1f08e109f173e2c4c38c2f13b60f8463c8a1c9f1b276c21789b49f17261c7aa8a2105c230bc4ed83e1085e26d47c08beb12d93e062e38ed6985f254446a8bd48afb0bd417b8892843730bc10d857d13063aac48e88a517a915f610d8c2f06ee0dbc2be89d69eff354410185ab0c5e3dc26a8c20309de3dc210dcc2f1aa2086a79bc083010e088a75cc5af13cd3546674857d919e25245ea421b985e086c79b44cb8ae6132c2bf421b985e3dfc30f84351002086c1db8fa71f45086e1f08bf1185e35447bf86290c4e10d4400857d0386187c3f585e9043515f61f08e1119d213de170830b0166242c4a3829f86720a7c75c80e4843710d41f08e11043616b42d88969195a26c210dc43507c2384427b821b0f4a26c227bc7a512d1086e1f082e11da20c2c3d2890b128e03c42d584db13ce086c3c0857f0ca61314345421b804a308c2be856509f2086c27b4f7f900610d479bcce913ad3ab62a186469aa333a44c14c2f9e6e30bc1ae836f06ea35441ba836f06ba3ab47b9c92518b62462756cf7f1f263b6a6abceb512c935467c189a2985f3cdc1db8f8f1f363dcc617861f1f023ab436f89451aae17846a887849d5b0b841db8ead1f163ad464088a09f173e346408a830c1a1c747d087210c1a2a0c5348f7b12c93e061708f8a985f3e0461788029d5b3ab43f74f819f3a200c2168cf708fe3e027b9cf8f076e3e9c79b8f9b1f3a2fc41ef83e11ee61fba7cecead0fd93e6e0e18f9d1f361fb43f584190dbe2a0c017868d0d9a232c39388c29f3b0edc7cf861f1f4e3e8c7ce4fa780a2014c36f84210fdd3e8e7cc87191506365a7cec1c3076e1fb43f58d8f0c1e10847d18f9d0d0e275432f8fa58e4e27427d1c7fd0c3e1fb43f5860f0dbe0f7c38e82e1076e0c2c05c8c791f4301647bd89669f3f0b841db8d9d100610d47ce87b7072a256c7cf870d13a631644ea4f9f8fda0f7c5f54f9d9e8e1c9c4ea4f9b9f322f5438689450e4225027ccc70d118e1c844654f9793a61c844ea4f8185c22fc418683df01721fbc7ca84a705162a0c4568f8111413e561d3838f12ad3e3e3ff861f05c22004376842d1f1e30bc7bf838f0f723e2c7c887ef07be2fac7c9cbd50b8e22827c8cf8d0fd212a4253828b05aa01e42e3819e9f1f200421a82e11b3e22d44968d9715061c643f683df17d63e0a7c6c60f17a53e2e3f687eb07be106436f830b15063e2605c8f879d6a22827c2c3e903922fc27c1c95b1f03171c76d4f7f915a2f527bec7590eae0af474a4f73916a3d9e38c8a829e6f24744528f370c3e365c541860f0c1a0edc7b3871d0ffa) (q (ReplayFast.packedGroup 6 0x10d410c838d13ad085e3e583b7042e1b7467b8e8112e23d544d346dd8dba260c4bc85b11eb51b763f98eef06ea189c31482e10b6602e410d8fa1119a242c4d886ed14321cb436e8a548fe7216c3f98089010a251c2d886508fe7189c3148f55119a242c4d8844506ba1bb427b83e107d60fa450c872d109a3a5443281971d72194210bc2170fe63c9c77783750f96200c2238fa11f0a16cc07e8e968fe71fcc793c9831f4225e2786c70d0d151fce3f98eef9c1e27d2607c2e107d6303a3f9c3750c4e18a43e582e10b6602e410d8eef10023e84466890b14321cb47bd8f851da20c340e287f29ddf02e41ba862705c23e84466890b0a921b765fd8f630619085e10b898312f225dc68c898084ab10b421a8975071a3bbc6474217842e095426ec9f506ee27cc3638e2084ab09543e587ff100610d421683b71d4e233c4a4896913ae0e3450c872714160866078835106aa366c17b82051c523dfc2768af6842f216c30f87cb0136086426e8801042e086e04480850ca108662d685b1195a25a210bc61f05c23a9c4b480f10b56136c4f3821b07d602ec768830f0432085c27e856b1431086e10d847f1055086e31386291d4e242c4f38a190e5a15ac426821a89bb0edc21a82551d4e275c26e896884ab16c475c421b90ca3c9a04dc3b70436393c04d899f04aa1b744c9862319ee200c3ff8989086a3f744c646dd92de264c3118803086a111c224899b0bde0edc47887db04f60fc478686dd070223a236ec91f11c6229c7ec86dc9ce71cb477245498892111c52a42558136086c1db8e4f133e39cc4c882551f6e3ef467b8803131210d479c898c8a87150c2a484fc9f7b17a430f86410c7e170c55d8d670f7203740568359021a04044aa4efb85ce3bea7dbce7313222c4c4c68fb719ee1ffc7ee89889f6f2c4c4c68fb70dda170c56c898884ab026c4cd821b076e393c4cf896f04aa0e047de4fd99e7a266a12ac955133639cc4c888a904aa17a47ec8cf7100626242168435131a0e347584fd98c3e18fc76f8f5b9d521e9212ac955133639cc4c8892111521f6c58983df131a3d6c67b8803131210b41c680f104aa0bd41a84f5b92aa187c76f8ea91e7a1e92739cf5b133639cc7ec88029f6f1f6c3eb83ef07e23eda7adcf5b12dd3f7618886cd1f693f6e1f38c949f9724840088015002622327dbc6270c52247c47188a71f9629547db88349fb3189c31485fb0fae1f6c1f883ef123e238c4538fb7106a29544008fcb8e5a2662739c435131a11144c4838f088e112421685fb123e238c45387db0fae0f7c1f783f10952062c73985b31f6e20d452a86270c953ede38289989ce710d44c68eb512a91b76739884d0dba21942938f2684ab03c41c684a9094e0d540cd82a51efe082204dc21b013609547448bfe84ab026c10d8fb704aa0dd41ae809b04363f2c7ec8f3f13523b644b04fd984aa0ddc10d809b1fad3abe078835506a20bd417b8eaf1c5137d62fd8df49faf3a845ff42558136086c12a8fb79e7e25ea12ac09b076e086c72782551e7e24dc47d88bd1f6d3d962dd89de84ab3f2c7b28f3f088a23ec49b89a91db209544b04f659f963cfc7b24fd182ce04a27b2ca0117fe17a417083ed1ec93f2e75689ed1e7f17bc5ff409b9e7e026c4c389f91f960d741bb8375136a288476c896c9f973cfc04d821b13f23da47e0ca2107da2ffc2f482e11f813da65ff85e907da27e41708f6481373cfc10d83b71c9e026c7b489791f963f444014fd5802a00447e9c01310f53f461ac8fcf15a6260a7e7cea906f20ef44a94fcb90060b841f68bff0bd218fc3d289831f83377c6b34f69876e393c7b48fc106b20d741bb83751f96200a6aec949119e3b7c75886330c5e116c6ae4fcd802622fa7e5cad31f9326c41de89689f833da42e68e23156e200c000c2e100022bac59789230b863e2a597ce2305c23d44019833911cd00065ff86410c7e187c597800101063b7c55d8917026b0374082400197fe18a41f68f850bfe388c1708f51106e0004431813507752ade7e58fc110062ffc7e4863f119a2adc4554fcb9f82200c5ff861f0c7e19047e48b2f965e3b7c44f4fc997fe18fc7a887a512153da642d8f691f8f23dc49988b91f6f388c4018f518c4e18a45ff85ff1f0a20d47db8a5490b73d444fa409b9e7e0edc10d8e4f088a10d404d897912e225d442d8f3913053ba62ff8ee890b715841ac8379088a111c224842d12f225c44a983bd07da1f6442d87fe9d631714758485b8df225c44a988df114a228c48e891b0e3a0a8442d897e9f7b16fc59145619d1e2c8a04dcf3f076e086c727809b0ac23ef422283751f8e39ac76689569f8f10d42e18eda9f7b026c1ba8435139a3ad44af46dd906a1b7452a456184360edc7278f3f01360dd41bb83591f7a15827e2c6610d153f0e3978a0a9f7b16b44fa8445136225a4467842d17fe17a4758456184360edc7278f3f01360edc727844708920b841f68bff1c4617a42ff837506ee3f0c2b04fb983920c3a2b0c37713ea251c48588cd1f8a02b42c889e7061e131410c81c9042e20d427f856114a93ac60788351177e0d5417a82f70b2212dc01e485b9dbe03c4319862f06a20d543c182f50de20aac7b843bd8c3e3b7a04dc435088a00141de85ad013624ac56c8922813700141de85ad05c20fb418580ad0136) (ReplayFast.packedGroup 6 0x3e2a77ac7cb076e200c3ff8d9d085a10d439388b5125a256c4e883950431303e3e582e113aa259c21a836f1006187c7ce85c71f1626ba512ca2506ea1f2c1708f79100620042c386290e5a3e146078aeb1f1e273449588ef139616cc42688411d2a1b2477a44e79eba13f426484e69f730bdc17a88e09f6f1bbc3f185de9ef310d44e688b3125623bc4e585b30ad61b247be86271ef13df6364856b0b661f2c3ff872b1ef315247b1cf5b1deb13347ae4a259f462752413c7cb104e289450186231dea2e144ec4ef5800a209c5128a031dea25ac1d3862311a61f2c1db8cf7100626cc21688309deb286c31188d11296243c3e588030ffe1cac2a489e91dea3d6e1ba8c0f1f0a20d277ac5bd1de9289604d800510462bf45128f55886a3bfe1f08efe944b026c0028823144a1f2c1db89cf116a256c31188031b3a10b41ca883095fb1f2c4ff8afd13a9289604d8a2500093cee3298b429ddf063453c4a25904628943e588030c463e8c4e74a2590461f2c21a89cf125623bc4ea86230ffe1cac2a489cb0b7a188c49588b306ea303c7c28ef51069209e0028827144a3bba79cc56b1eb93c9e26d84c29ddf1f2c17088030c3e2aec06e8eef12d63b7c4d9835d06713bbe3e585c31006187c2d18a1b09b627a475fc5bd008215ac36484fc944b209c3e58801000a1f2c1db871d0c1234d4401861f0b86177c2f085930b2214bc25c83bf019a030c512814900a601ec0398f791a89209e002882701353ae630f8f9c9d5f011c094485b85c20fa47dc4827886a111421687cb076e3abc413861f0ffa216c41189b31f3a25aa42dc7cb12b63b7c6cf48278ffe216c38e85c91ade3ae44a689d913660e9c4138a1b0c0e182c62c872700c6285450686670f0a242417b82f50a3638a275cc5c91ade1ffc4118d9d125a27541ca872704322742757c435088a1f2c1db80fd10b6187c75789d90c123572757c823042e286c2e185a30f76136c35b8e5d13d135766b383bf0bc1228e2a9851e90b71ffc38e885b0c0e1b7c305860911a626cc0318a1b18b21c9c50a8a0d0cce1e1448482f705ea146c46c485b8ffe209c6ce89d518b21c9c4e989d10cce1e1417b82f511c2146c2f283bf1acd209e38e8823143626cc62c8727142a2834333878505ee0bd471d88d88ac3228c2ef4217871e208c4d94005842e158442d8561042e3f5c10b8bff0ac2260c10b809b0fa6209c002835d06ea26c44b483590bd23572002c00510b73ab44fa4005800a260a2b0c2170ac20ddc42d8ab79d5a25e242dc561042e0ddc7e783791d520d645ff87cb100610b44a988a50bd23ac22b0c2170ac2085c64c885b042e00163e58e230af61f2c0028ab69d2f1a2c740c8fd0de9397e27688be908f194c34a475581ba0ce21a0c5670dfa1d5a13ac2f50cde1e1210bc21704ea1d5450f83b70f963a043ff809b100610d44eb8a190e4e282c62c8a130cce233c38e842d06821e1417b82f5108e38921a0c6671cbe1e1417b82f50682389272fc6670f0a0bdc17a8e5f1c492dfe0c080aa91eb0efc2f247558f9609d43ff8803086a10b467b8217076e1d544b8897513021c9c4be8e0f12a60e344528831114a247410c48a383021792423c4ed0b560d2c35a43419cfe13b431e86b500f205ec1a08e2d094a1f9447a475586ee2e5c3aa48318b8a3aba3f9c197108e219a3aacf1d1d4d1b760ff834e877f057405080d284eb085c3e582e1076e187c31182751306287c50088cf129218242ef86dd10020efc7c789d714321c8450985130a6e13da1dfc6231402187c7e4896906ba17141df46dd8c4628044a3890b0c4e18a422284350ffa15247e489d706ea28647c283750c12251c4858949119e233460788350a4a279c29b86c90fe21be47be463f808213f479d84fe89bb00dc0188ecb11e509d610b82750b7627a42dd85ad0c46187c17083b709ba25ec7e783be89bb187c1bb89df05c20edc1dfc6091a6a16442c985e10bbe02b40ae80a1029212e4297830b00f601b41ef851f14d21fc213ac2171d4e3f3c3d242559dbe26ba10bc7cb042e09544018449088e10d413a891b11be25ec4c189790b6220c40aa427584ea3bbc7a78fa1140109d626e87cb100610d422384491eaa280448589471d72055212ac62312f627b47aa8a00842f026c10b825504ea260c4bc85b10bfa26045bf87cb0ffe246c40184470892237c395884710ce16c421a819715661d54327427584ea0efc77744f78e1a1fc21dfc3750f96200c22384490ffe3e84466890b128e286439587f284eb09d426e429b9d2a193a13ac7cb0ffe200c67b8f55136225a450c87270dba282a12ac5e905c2187c31f84f7130625e42f0812b04aa2dfc4a9425591be228c48d86270c521f2c12a8801077e0eec13a829b1eb2295212ac44504aa25c227bc63f09ee3afc1ba863f0c8202e474b8083020d3a5e1ba86270c521f2c7d088cd12163a5c4008a190e5a1fce3f98a549d2f3e8448588cd06ea189c2a487f39f0a3d6227bc63f1d7e18fc3f984f71d4e251a432c4db09f913de313862910ca233448589b1088a0d7437684f707d23d6452a872d1431219631f8ea68fe718fc30f85e91d4e1f2c17083b7119e25244b480f10bbe17842d5812b1bb612f42a9804709e21b743f989d707c20eea3f9c0f1071a047c24c82188dbb252446783b7085a))))) (q (q (q (ReplayFast.packedGroup 6 0x20c27f892e9d7315c42e94eaf813e034a74acddf0b25390e3938bb49c8302e40814e3b857e121a711c37117d5385e3668310981f1ffc62c8727140d2ed604480870ebd2c2e38b8b0a970b31645094b2f8cc21c34016802f0d150fae17083eb1f4d2c863e58b8513a924561bb836f13ad21b61f08c7881372454263899f0f96247c47188a71332026c314862716422ca4436463f8b7a18fa594c72d10012c8631386290f96247c47188a7088e21b6426883187de0fc442085ff0e0a1f5a1f8c60107e21f6a36ec2f50db9026e263899f0f96026c40142198ad616f47a18ee90c9e1804777409b898e267c3e587ff098e267c2228989085a25bc48a886d01361f4c4148999131e011c49088a9076e1c9c4ca82191642255210cc38f0b8e03c410c8ef506a20494418819d05ee0362590c5bd0e4e265438e856b0d922bf60208ab789fa136c77843ef87de289638387d89273088410f827705912456263899f0f96026c1db899d10da208c4c6843511e2187c3118993100226644b78823131a0b144cf871d0e421c9c4cb89950cce3edc3c285190a36234c4aa8f9d0b8e11d42d280a701de22347e581bd03720adc378828b05b523c610b898c91a70dec0ca848a913f3aac3d1486d898e266c4cc8fd9098e25bc36387a090b70efc2cb4853886a3252263c09b0002131c4c3885b144221b40238ead13f20dbc4ed837512da0d744da835911aa3bd424c88531d6121b64368ead13f121b64c38fc110b70ddc64c8f68898f000404d8a23098e208c4ed885b13f228744c382c5130e0dbc1f082e1061602b4224896d0b8e261c4a88901091a3ca44b6818b1c81216e41189db07c20b844c3836f061602b450e82c512021234794896d0316172475748278ad214a43ab45878ae215fa263c001130e3c6451043bd8b7627aa12ac09501c9069e32f86d482ab17142c940058c12164a000c15500022adc000800504aa26043e588df12360b8440185871002187c314872d0e421c9c2e185a3157621444bf897d09da037443686670f0a029c43d81a705ea07c419f897084ab00140008155088a10d44b88975071e131c4a983bd04a9131e000800502aa03f4413861f0c46131c4bd48558ad625da413c43512ea11144b8838f04ab2ffc2228971085a1f2c1db85e90bde25ec4c088a50ffe316438e872712fe25f4333878505ee0bd471d8e2880030554002800104aa3ab44138bb50c3e1f2c76e835d1f8d209e3e583ed05c2200c2248375104e1f2c71188b911ee3d42224c37517d5095622282550c3e11245ff85fb1db9112641384491d5a23da413c9330bf616cc10d444997fe189c2ff85fb1172234a12ac7cb1c460fb45ff87d90bfe17ec45c893311ee27cc3838b211dc500060aa87d3013620a4002815507da1f4c17084490c3e188c000893913fe170c12a885b12c23b7c72189a9015a15261ae830a84ab188c49b88fb117a189c3e583751c46227c7a840018c461f2c478854904aa209c1ae8000904f3e545ff85c30c3e215448a86270c521f2c2ff860110020fb43e5872d0e4e29543dd87d90e0e209c41a42558c3e1f2c464894312ce095476f835d165d15262e1861f088a3e5442a854917fd215646d8edf11cd1526222842d0c02187c48a862710aa152248ac9171dbe248a12ac25512cd23c65ff80fd0c3e17a46ae48d39eb61522263c8531ab911260aa8449098e3cfc47d44c7898e1f2c3ff872b10060554224889f8f960edc5ff8e2311e217fc2f78707117a24dc771485b874e3cfc4b044c782aa112479f89fe889300140aa84c70891139e0448e9488931f2c67b8f951006111c224842d0ffe139c3958727113d21566b785e90bfe164c42a80ad10b620d244fc5c30f7635bc1f68bff1c461f642f485ff0e0e21543668f2e90ab22ac758889e904f1b3446044e78f961ffc38e8803085a33dc1db8945119626bc4b38edf1d6203c410c835114121e0c39789151421131e00287cb19ee1ffc263890711ce1c9c1c785c30a8623fa263c00502aa17343e587ff0e3a33dc1f684c70e4e139c73489ab0cc21b343c28e171651139e3e587ff098e1c9c3958c5910060e3c273893b0acb170c2a1c6cd0f75131e3e587ff19ee200c170837507da23244a189af071e170c3dd89e50d6e16f40208ac90616150c0e280af0a9220cc7ad84c70aca13fa273c375159207147c283ed05c20c2c22384490f96388c42a854882ab00143e582e1013605544c2882312ea10d4273861f1f1e254c2e38f9d12e20d6c7c544e79046085c4ba4155800a1f2c170809b104e28944fb815513b210d41b78f8f12d6085c75c85c71f35085e21a8bb482ab085c501862308fe252c48787cb100611242238f4f11a6055210bca1b08fe23444a5890f042e18a431384e712d63ae44d9835d0dda1cb47c28ed114aa3a547ac87f30ca2234e2d789e889cf189c3148a1b1296243c3e585b311a6200439687271072220c4f4856b0d92010427348d38b66189c50d88d11296243c2a489e90ad61b247b142179436253446888d31296243c3e583b7100633dc3ff842d1366085c3938a0d13d23df410c896a944b208c5128afd1eaa27344e7862311de24ac3e588030892111c7a78f4502a928965128c0e9deb03c42e38126997f03c42e38cbe981f303c77a861f1eaa1f2c170895b1f3a171c73589a306ba) (ReplayFast.packedGroup 6 0x2354456879b1afa00ac007800d001600b45a1832b117e0d641cc87871c1a221a248ce2b2016124281fc32b091e0cb2806c36119311246005800d001e403446c8491115a410445f879720921e1c81f504190422052806ce2b0922207c8064e2b892222b47158812a03b16cc7c34e2b801a002c0078e2b111a207c41088d9117e00743c7879720924072715cd7d005600b4195832d2082123c40c4491892238ac45484630c76205c820cd7d005600b4195849b065938ae456800f001a002c2488e2b117e1e5c1b0878b207f007480ec7a31f0b1adc017802d0d722f62715c46310423582604c0b91ef92d0e6be802b005a4102248c71d115a124403e82af08c21d143a48f85001e002c0068885003a22b44638655203a22fc35c879d00b6147c6048b431c55302682486b90ed2003c006800b207a23946048d6ea03b003c006800b1042205c81e90549f0b231c827901d001e002c00688850f3a016402d8f85208640fc38d8671209622346c0878b0f22233c79888e4a07f413c80e800f00160034442879d005e00b43469053119e360481f88d9209622343c890559fd22392829c6b70f3a003c006800b2092415446c904b20a6223282ac7870f45410e007800b001a22147c288c7209e407438e8059005e016c01690330f3a1954017800f001a002c016904b0d12223435b9053119e37bc82150538f3a1e2c6c0504f9afa003c006800b0f821f3c46c904f10e141462dc8886a07b003c006800b0ae240f2823c79d06d62e5a248c8ad00b2003403f855d0ab6155c3a38743041e09ac715800f001a002c00e888520a2231c38e805900b63e1480e84910e36412c823888ca0a3003c006800b0d76223a823c00f0016003444288170f3a003c006800b085a411c4528def117e41243c583390f4e03742d685a8a08f1e740f39047066d413e22c904d880e0f52825cd7d005600b420b832ca09335f41ac83612089411e6be835906ba411672a88a889231e7432a802f0052003c006800b005a1a3435b903f11b21fb440b8491091e08f4821caa710f540fe3ce86551afa00ac01687c1207e233c6c0878f115241061cd832aa07f1e743c38780a03b003c006800b05ce407422c88709f0b1e744638655001e0034005881f1042203446c88bf203a1e1c3e087809c57231c007800d001600743b48f85103e23647158ce29f0b015c0058f84a06b116440b50338e361a2a7c2c8171f0a11640a4501d9afa003c006800b05ce0b7c43888a91fe710041ea4e2b801e003400585e90bbe38aa7c2c89d001e003400585e710de15c44728f850b563dd62e280fa981316b46044d7da06635f271cc2a905a9389e2198f749afb003c006800b1fe622fc6be88dd05d622343c5901d0f5238e43d04d7d801e00340058ff3117e1e5c7138d7c9fff0f1c1344feb903e1fb2713c331206a003c006800b1fe622fc1ac8fff06c223844548feb1c4d40f6318886ea06b003c006800b1fe622fc46c903510e20bb4179888d115a1e5c1b08d7ca0770b4415b50358f8a40d4007800d00163fcc45f87871a6a1f5a81cc74900fd38e6006800b001e0bac4468ff3117e0ddc452837911423ffc47083590f261e5446a88c31c7207f40788354a06f07e422d83549afb003c006800b1fe622fc3c1802f005600b46be85ad0d12165435b88bb0f121e8a81ac7831fe300bc0168ff09fff003c006800b1fe622fc1b983671ffd40ce007800d00163fcc45f802f005616b42d8859511c940c613286f09a6b003c006800b0bd217ec69a88e481ff062c06e802b005216b407f8121114140be3e58d069afb003c006800b1fe622fc3c18d7d0f5138e622c845f1c7140b60c3818107b140ae1b38856a05313c42d54f8b8f363e2a813c01d204b0b14469502381de0682810c059005200b480fc243048e0a9416b501d8f0635f635b8d7ca0371fac80cc6f90ead405e0f3879d0d2940562e3901387521ee27f9c00f001a002c7f9888ea02315b403d84f0a01f0b14804c7270eb13fce007800d0016402400e86cd110a1e0c016805b1fd230bc37c86b70ad63fcc3ab900f11c21c9c41088d4a01f1e0c007802d00b63fa461786f9001a002c7f9875711c21c7439388d51026403640a900b8c7618e4230807e8cbb00ac014865ca0131e0c6be500787ee0c2a802c2c51221400e3c8830aa00304a4092817703413ffe46e82eb11513ff641088e09ff706543284ff988b2208440b4ff78bf61f6a7f9cff311953fd61fb87e09fe71e0c017800f001a016c005802d185e1a2437c86b70da622dc61a82c510f53fc637c868a9fdf1cfc73e4fed8aaa17927f5c00d0016105c20382fc9fd3170c6b74fe7823e3f960bd81a09fc71c4438780629fc3033c1944fdf883a107c0314ac58fda1fac20e841f15892e763f687eb0d0e05b45ce4fdd8d861a5a7ecc40f0822364c031853b0fd53f5e09f85e49f9f0f5c14183dc9f8f33441ed82ad1bf53f060ed86869f7b0b14363875e9f4f11a41ea4f9b83b61c443878327065605a40314f9587120d3a7c2cbdf0b453df63c883ed06153de61cc8b7a9ed318e47b1c74710353d6e4108eb49ea305f407d4f458cd219ac4484f3f86720a7419d4b178b2616540b68b16957f3a4c55f4a778caa29da73ec7831cf93ca6009801500753c662d3855916d53bd62ad8b6a9ddf16dc5e74edd8112)) (q (ReplayFast.packedGroup 6 0x3c006800b115a22145378795111a1e2c69a88e10cba00747c287a08cbb007c1c5800f001a002c2d6865d1ade383269ac00d0016003c537888d0f1622b44428d2d86e6292c00e4a6f803e35f4015802d070a0caa14ec29d14dd06ae0d581a9061129be14b8486915b00bc0168f8691531984786401f803e232a07fc4c914dd007e007800d0016007c45f80ff0b5a39547c287a88923003c006800b1fe1007e72a801f1152124445a8d7d0056003c006800b005a0cac196839f07420f7c43d88871a5a007207fc8cb01fe22b43cb88cf0016003c006801f115235f4015802d06560e7c43d83a1110e0cb41ef84911de622d207fc00b001a003c00f88a9115a03fc173887120b223643b587791afa00ac016832d1a6a300282ccd7d005600b482bc40d065903fe00f88a9092222d44568d7d005e00ac007800d001600b407f842f10e20cb41ef840d11b235bc69a88bb0f1a1f6c3f087c10df23f144484ff18df63fc4330889081ff03fc72ac01f115235f41ac8e54999f1e3410ac5f5199d03fe00f88a9092222d46be802b001e0034005802d01fe233c195832d07420f7c64a888681ff22b419c8337003e22a424888b51afa00ac016832d07be122424380ff042a1ea282ac5710bea160a5cfc2df06b62e7a461c2c5114315ac3af485787e60724184407f88d60f52014c3f3061209dc243401f803e228424888b5115a0d6c007800d0016230c45d8791005216b42e38857117d00a6248801f114201fc0778057005200ac81ec1211fca169281cc7c90c462e1a5d8c5c50b2901fe00f88a1001e0034005807f1186239203fc491116a22b403f88d5003e0d6c5d88491116a22b403f88d508761e6c02b81a1003e228416f835b005600a43aa812097631e443cd88a1001e003400585ad0b8e1e9445f407f803e2284248800b001e003445688b506b601fc2d685c7176222fa03fcd7d0f0a00bc0158595117601fc81e87912071414e16f8c2786b6309a828c26507b940e6005800f001a01fc318886f115a0b7c007800d0016194c32f8661110a231c3ce8b438f9a1e02461c5c51add01fe456807f1186124402b81a1116a0d6c007800d001641442168b43103622fc81c878b003a292c4425051803e228445682df092222d41ad802b0052003c006800b0672037409085ad0b8e2cac45f48c38f2e1e7446788c3207229b203fc49100ae068400f88a1115a22d417f8059001e003400588d9085601fc82885ad0b8e323445f5051892222d400f88a1115a0b7c1ad802b0052003c006800b0242037482888bf0f2e0ce2828c491116a22b416f835b1fd222ec2fd8cc50eda0ce281cc747207101fe24888b5115a35f402c800f001a002c216842f10e20f5403f881aa09f0aac378504b84ca1bda824c2df06b61d52821c2b508f54076132846b07b9402e2fa8d649b330fdc2434c0b84d60f6a452c79107ea366210ac2b903c200a401686b7042a09044524bdb86b610bc605407f855e01fc3a1826a913b1c846ad489b8da21eea44ac7c31989007e007800d0016007c45f88ad0f2e383a00fc8ad05be124445a835b001e0034005801f11b2415414dc3f70f1e2faa14ac35b0911007e00f88b716863fa445d85b30172124445a81951c220f7c14a87ef0bd2402c4654295801e003400587ad0f6240845e7887a803f124445a88ad0016003c0068fe911762d0c70883f507e600742d98195113a0374071801f15f6192a00fc89b112a003c006801f001617ac43785a70b4a156430f863300fe0a5414d4b43892222d44568d7d00ae003c006800b085a10bc21d887111aa207440a88170c6218e431d8e8b00fe0abc1ee489d9fd222ec2d980b9092222d40ca88ad06b60402248c89d00160034007901d11b22d0c467849111aa2f6c4564f998ce21e125edc8231c3a0034005800f0f3635f43c286530ce21edc1d2887b17b63e6432f8aa711094076006800b001e2d0c4679055203a003c005800d0b5e223a80ec00d0016003c80e857b0fa6015c02d861d2092410c4475049892223546be800f001a016c005861f0c4621bc2ef8b810bc2147c7a885530b55410e2fd8c7f119540765a188cf0bf6171c5a188cf074e0034005800f005600a4094818b003a22dc805c56b0ca12d0e44e8d7d005600b45a188a908020cb27d4c2070d691cd639a884c97b300bc01686b70d822f6204bc097026528961fd8a249f131e6c22680e306713b462d68b22973718242cb4877906e21da5a1c8ad06c21e2c24888d5001e0034005801d1f0a388244ec8ad092222c45a1889d1da22284007800d001622fc46c800d0016003c825888d06c21e2c46a844505ce1e6c015802900020e8c19c80dd17360492768c00f001a002c45f8ed111b13e1e3678bd69da323543cd800f001a002c8258e0f11192276005800d001e2d0c46c904b111a227476890551e971e447a74ed1801600340078b4311b2208c7c3489d915a002c006800f16862364825888d104622741af8f86913b002c006800f1686236441188ad092222744378f5f1176412c44688b11f12208c46a8f8710464074006800b001e412c4468791088a0b9c3cd830b07be1fbc2f48bfb05ce1e4418583e9061a3b4445b82e71136225400f833703523d2c7d488409c57180c3eb4e0da0a222ea5a1c8b1001e00340058b43111a34d45ff4b438922) (q (ReplayFast.packedGroup 6 0x41ee49280130022005446e50798cc6199446e5077830a03ea320c7870fb61904244507585de0bc482f507385e2199c1778e2505d60bb473e84b9097a1ad468482069fdb3fb42f050719232004c00a8011110d41be16f835b066d41b638f8996a0d725bc4ca8989131a24144c54ac5858629e2005c00b15893f660058fd8957f002c55f4fdf80163f7a794c00b1e512c2e0058b0a9fc7002c7f14f6180163d82762c00b1d893e6e0058f9a973b002c5ce4b1780162c5a6cbc00b1b2d3d9e0058f669d63002c7584ec380163b0a5e8c00b17a135460058d509ee3002c7b84f7f80163dfa75dc00b1d752f860058be09d33002c74c4075801601d2039c00b00e500ee005803a9c53002c7144077801601da01ec00b007939de0058e76807f002c01f4e258016389274ec00b1d39364e0058d929b4f002c6d34d878016361a5eac00b17a914de00585369507002c5414aa980162aa2542c00b1509018e005806294fb002c53e4a69801629a2540c00b150131862f28c610bcd41a60b6816107b14166299851e9edf007482f88bf20c63dbc82c505f8016417a833c52f0a393ffe1418ffea0cb0a2416b506380161e0c01e803f0d6e1ae4831505f8b8639da82ec15f0291416e1388292a0b31ea41ac90590f421e1c3c588d9111a2fcc17588e106ce237282cc00b0f0600f401d803f0f2e1e4c3ca88dd112622141aa86b5209f20442d54f6f80163dba7f4c6c703b621ea5f9c00b007a00ec82e905b0016413c40f8893003a01cc03a88dd17e621c423e8fe920be418482c88930cc23ec43785061850209a27c2c00b1f09417e005904f103e208c45f88dd11262fcc438841700e601d423e8fe90fe241743c9801d064e0cbc3c1905f001600f401f906111ca323c64286b720c71ac44425061801621ac6c9858f1ed9417e449801d20b33b3c4484fe9a0ba413c40f8893104622fc20b8fe9064e002c82e904f103e224c41188bf082e01d44358fe9051e0ca40ed8b0b05aa058c2524bf3a0ba413c40f8893104622fc00e841705da2dec194800b05da1e4c039886b17e61fc40b590611122417c216905910021c9c5438884a0b3002c3c9886b0eca1f244378a830c12075c472887b0b62416282fc00b05da2c741ea905f02954186005886b0e4231646ad8623085a21bc1ea905f85022a0a5f9c2ed0e1a2fcc3908890a0bb413c41188bf003a0d641cb839910f6221c3638daca09f002c20b8075209e41741cb82d505161fb282ec00b209e105c03a886b16be1fb4145853d05aa018c0b581db065d416e1758352a0b30dac3d2504f8016105c435904f16161fb2827c00b003a105c435805d208a12bc1cd8397070622fc43d88dd0f2e1b1c5af8d93191e2392822c41702ce1fba818c167033d40860b0814a9fe30d845d14d53872e354a7f4c2ed10e20bac46e84450f261c34448889d00393e1e333873d0d693e1638e87271c4a22127b7c5ad1ced3d3624a8b1c97e7002c03a88911bf62fcc6ad4f0d88be38361c583549afb199c3a090309adf1cf440a4bd98c6616925c8cd6f0d292cbe07c835691ab0acc40a48cf84120acc82748cb904a12a2463c0dd172122ee0f08242916f1adc3d448b590421eda423c8230f6d197630f881680b717ec6b240598bbe015e2ae86ee805f1d0c31a881a805b1aac2d5402b854e0b5a00fc3ed0fb1003e1b987a2801b0e340788b1a8017232c007800b001a1974467805b110a016459788c7005e00b438f802b0d1a1be400f87b7104622d48108846803f00b4017802b0d1a1be402c8b2f118e003c005800d0cba233c02d88850e3e007c1c9838f10f6124445a402b8cba233c02d8059165e231c007800b001a221438f801f0d6e1b4c43d88b700560e3c46188b48057003432e88cf00b6015c36988ad116e003c005887b0d6e016459788c7110a1c7c00f8d7d06a615ac0158823116a0b143af402b80561ee42d685c701ba003c006800b10f62234443837500823fa472088ba91631e6404d48ad8562082202dc02f005a3d3202bc057116a016459788c70cba233c00f802f005a016c34686f9115a0e4c81048ad801e002c00688850e3e211e43d8491858a1af43ac405b80b22cbc463800f0016003444280570cba233c369887b116a0034005800f005622341b788b70d6e007c6be805b069e0d5c1ca80dd110e01047f488bb0b6e390202dc2c503c2016c40e8c2d11a9016e006800b001e00ac446836f003e3e047b7888680af016400f865d119e35f402b800d071e208c1a783511b6a1ee43db86cd041201e415284ad0222067a02cc00d0016003c32e88cf0056223400f8d7d00b200bc02d802d11b21e3c45688d5003a2f6424886b70da61b3443d88850f321c9c04d8c5d10e223841c78453069e0784423868b17021c6a456c8cb115a003c005800d0cba233c5ec86cd110a1adc458887b11b2124400f8d7d005e00b4706868b0cc2231c38f8c5d11c20e3c410834f102a395615982088057007c6be802b005a0e241954e0d97b235f47cc4bd980b200bc02d802d0d1a1a24330871a9163007c1c98db50da6208481048ad8016003400788d90922007c6be805900ae00ac016845f08d222d421388b1065a1f1452c888c8cbb22dc007800d0016197443d8bd9115a34c26b7c1e106ad34d6104835694df2ebc44648ad9afa0d641bb90448cbb) (ReplayFast.packedGroup 6 0x171c8814d3f80e201bc03687bf0f821f0c4a889411d82146c31885de954313542cb44b39542252436f84b31acd349e047808b176707440dc824089672a844a484b318622ecc5fa8051222a034a618c6d3228930464928d4b170d2ece369808f01163042550cc31127a01bc03680710f2a34fc7e58aa11c1e24625adc62716b52a866938c3109662ecc0e8886b0186436c5508d2709662ecc0e8886b1862030c86d893d0f2a02340458ed102512ece038806f00da34fc7e58d27186224f4259808f01162ecc061886b1a8608f40fa8931124a16ec596c3611659350e3ca878706b2350a5d9c4b317660d64550c391124a01c4037806d1a7e3f2c5508d490b252ece618893d0f2a1e1c259808f011a022c09482470b5a2eca69fcd270966076c6108d3f2037033c7fac39d065534fe618893d0f2a1e1c48c85bf21b9349e618893d0f2a1e1c26a8d270dbe406a550c5e90f0e1f4c67c8ff517fe1f844a8892d12520f7c5508bfc986312cc69f801909aa34248a9894900a230c48b051538dbe425269fc4b3217a21ac5fa86df22a634fc4a45153a22a359a69fc4b322b6454c0fe8925126216ec69f5153a17a21ac49886cf17ea023c04582450d5e0d644a286df22a625248aec5bb16f1454e8a9880b1e6142f6367808f0116074485e515b92a24484038806f00da12cc8ad8fcb22ba135400c878f00a233e42f491618b22165c2e280d2a2bb4574494915f85f643d28aec7bf003d456e610915989aa3422608c1db1821007e3c7801ea2af076c1cb8326a2a7359c04f8abaa28b17241d487baa0671e1c3eb44b3923a12cc49886c91289352e36f861f1ace170c3dd8cd3157512ce25989490fa62fd4029805522a6455c8a2912115c20bd46a582eb09aa31840ef851b206545163c3806f00da01c48a251578f821f144a0892922ab0bcc5c05153896625243c3891d124a1e5c1b587a2a2a306e41035139840e06e43c244b3923a25144989151123216f436f856b22610af63ce81e705be15ac2de80410442087c19d8f5d09fa0af40e284b309c244e28a8c9450b9224c42b58cdb125a453c1d389510f761b3449e87270ead453e4108ecc90ef3fd449643ff90ee0ffa8a6c0f116a1452e13386f0a183023c046805300a24304257514983ea0d3a61ec42f1879451e22c8814a28b374c7605143903e2d7a8a0c2df067544fe2cd86aca27b0104631513b86fe33d289cc8d70102226407180e114ad44de22f8be2a26b0d641c0837f06f22474496892108be0bac6d1513388fa1292898d095225f13147ae512d9d9a2cfc069512b8032034a894c3751ee5449e3e58800a24b1efc047808d172612b288cc06f00da01c430f86231d8244642f0427b84f209ec2465123815a041a88cc51b223144865fa87849f2b0bac7ca511f8c4616cc88ec5eb0c95446e30f85e0a23301b40289119002e099c0a4511980de014c435814704d1445e25e84f0a22b028c3c251138f0e1e82887c78f221d444637d8c5ca21f0fdc16f830aa21b43ac4a2510b84d244263a986f0a20f1e4c5f2c08f011601bc03680710f422c8c35b86bf0d960d6449e891d17ca091c49281db06c23f2a302c6050fb5180e3c68603220b13342bf5103811a022c0288129024e027c06c4ac5857e2b1275bc3511d6e0d52880c6850d1608dc36a50ff8d9a1eda87ecacf08f543ee1c58da2a1f3075419650f78d922d2e020837b169543d617c886aa1e71f141f387d8a1e3035419650ef8e4240ba876c51b0bbd43ae3c98d02a1d309a437b4a498d9e2922189c3130f09439e3628cf4a1cb0cac04f8d86a1c7063432550e1897e13c286bc0a50bc12fe61ab823106a1291e3048a4697eb435c5fc8bf5129243843d44bf997ea25248718789126a1994331886b0f162484064865f0f060d6486d832b1232076c5fc50e397ea252432f893d0f2a43843d090d78b5a1b7c86b50e18cbe24f45fa8d271291437e0a383daa1bb349c3d050db811e0234045806f06b2047c0748925041e0dac1b38361123a24b46a98920a1b31e0c1c58350a1af24c45fa89490b6a170449a89190b22164c06184bb0cca21aa80dca6b0b212fd65fa893095571bec5554bf597ea25444a2856b0cbe24f433089410e3e1aec36f8d8b129a207480d4bf5928a197c49e866112821c7c02a80710cc6147c36f87990f8e2fd286ac5f50fad434e3c68c4c97eb2fd43ff50d18f620912867c799205d433604f85a6a19710ec40350c98d763062863c5fb19f143160a385e4a18717ec6714bfd811e02345fe47a78d7e1e9a860c4ad08b210a285fc0cf0b2542f60fb82409b4b023c0468da4a1771c3c26986ef0ab6130a85cc40d1b7942de4d089c9216b3c544e050b386a622b41a850b18f32356a857c16b17ba42b600c80d4a157099c37a50a386560c9c0b490a2a1530bb419390a78812102c03150a585de199419583270d0e1a240b4853b21470a440314a3b9476282253dc66f0dc20a3c53d8da6a1430be417d88dc85330a64594509f8da22ba284ec13f02dd426e15a847d00f61d42745c78307aa0f740af8e8aa133199434550978c66050c2f050958b861642849c6310a39424629e816d00c5423e1768fe0a11b103c3f6508b94d2107c3f7508983f61aba843c81f1692420483d90858c76420e2318816a103207c83fc74908c2205283ec8211611)))) (q (q (ReplayFast.packedGroup 6 0x1c6c189881d12a2022c26a8c5b12821f1c33e808d125a2fd43c28ae118210c4e36f805300aa316c38d808b0cfa25140468bf500a224643db87ef062613543c28d3b22be1082189c08b00e2316c6a2808d17ea01bc036805300a224d418984210f0a0f241e085e5102e3b0430f8f009233316c4a080550df225142b5808b00de01c43a889191243136425b8a709233022c33e8f30811b022c02980551242246426c808d18b619f438d889990463cc2046c9210dbe251404689410102023c4a640818df60202046c91911322fd4037805300e202343a991210de22cb60de886b05f609a2046c919113224845fa86cd0d0e1e1436f808d011f208c3f5408d811e0234037806d00a601446108ae10366077c43583a505f610a48994919913224840458bf5011e0234037805300e2006c25c8b2d123244844118945129a020437d8941149e1bd43a982691ffe1b3417683cd0d0e077c1d284a4965b022c25b8899124201bc03886f918b625144a087510ad629c67788a709233006c44c892101162fd4037805300e2246452787530d9a1edc343839b1612077a48cc921128a15ac04584d5126a16bc25b8899098a01bc03887511de224f435d84ff1d6a37bc6388918913324840458bf5165a006400d84b90f0a208465e86df00a601545f28be718b61c6c8a1889905f92f9e36f8bf515ba1bd44a6894101021bec4a24be580de014c1348fff17f92cb649088210dbe022c028805509b22cb48908be50cfa2b7486087b30b26028c8964be58116015479884d8965b20841cd8b3f18421edc2c686810655248604589490b762484596894d01021e1c37c8be512892cb64908bef129124864a489511242316c4a289410d8a1c846354921929225443c98be7124232043c38789129a24d45238b2d128932064a88c811289327e3118c878bde191a640c94918eb16ec8754b2d882e13dc5964be7929216ec3c58be7129a2fbc886895097df16ec6788bef0f5131ae37c8c1912892f9e4a48be7128a020437c878b0b76022c5f2c6fb12822f945fa807100aa1e5c3ca8925127a117c39e881b0dde293c8494be792921e2c2dd910712a10c365fa806f00e225443a986f122321bba045c945061a25243628c7517ea022c3428945061a2524029805518b61c6c037806d00e23f2c3c586c50b7630cc3d490eb125a2fbc4a84ad18f163f2a186cbf501161a144a2856b18b6250437c830d14e324f435d89450e3e1d5a186c6df212a24d4029805517ea022c3428c5b0e361a240e1806f00da01c45388fcb15a22f9c85e8c81124a13b44358c6b0ea21abc11387bb05be1e442e3891901720d7c1864c6b97ea014c028881d20fa1e143f782fb08412b465fa868918d61e12538c05300aa2fd4045868518b61c6c4a286f91a122b44538422380820dec1114c8197ea01bc03886b11de2089c3a8881d1b6931be18e878498cb1e2c7534c5b8df21c346434c1f85e611a41a7492986d61ea2045c08b1289247617580f1070e0d4a263cc3312590af600b80d283c71e44640408b8dbe327c4a49095126a16bc366893d0da6247435b808d01160af40f18359098e1e740f3836306d224b448c8ad11eb6171c4a68951025217ec3c68727015a1a543bd8582898f0d6449e891d00de24947b982eb18b60dec279892d03aa2b4465e8209216625344a88c6f0f321c9c1948d912249078e35b8c9f12921b4c36686df212a0af449a85af127a24742b584c7124a3dcc175838918b601047ae84cd099213cc0e181d50446087c85982c103c6037460f810289e70bac6c390e5002e42ca263c6df212a24d4366893d0da6247435b8bf503ce131c48c804118ca087c49681c315a21a2c4a686f90101131e369891d0d9a24f40f3879d0b5e1adc046808b0742171c0948127015a037419d833d0ed61df43bf82e7085a1a5c2c2892909e63694632892c857b24d449e891d011a022c037806d00a201c47e58ccb098e0b7c3ce81e7057a0cec48c80dd0b8e048406c85a7003213c2263c91d00e201bc0368fcb19961e442d789251ee602e45e78041032a040c49680dd197a0e3c58d895112521e642634ccb86ba44a264fc6b700de01b403885bb0f5231d47e5878b06ee1e8448e87950d9e24f263ac5bb186624b43d483590dbe2fd463a89351996164449285c505d624641c0891d03b61a2c19386f9082e321e040894c98eb16ec619892d0f521e245598c8521d61e5c49e8951124a44d463a8b5098671ea464f837306fa24d4490891d1566076c6194b2d8dbe2b744a8806f00da0144038805512823164311861f1d8217842ef87f10a3e101c46bc0190291226640f840717f912ce3c690c6861f1b247994081a24212cc49a806f00da01c404089490b620c3c7e5889912520bcc5968924913301c4037806d061e21dc7e5430f896624d43c685fb061d21de3e2801e810312cc49a878d0bf601bc036807101020bec1788929190e3f2a040c4b3126a1e342fd8081061f0bb449487c50fad02d61f390048103349c48e84b3126a01bc03680711f9621dc48c8375017216cc16e878d0bf6235c040889917f6160418780b518461334498487780e201bc0368fcb096624d43c685fb10ee0e9c6a14d27896624d43c685fb00aa01443e9861d0da6349c4358d3f0fad0c3e16e878d01723204187835f07da249417989289a87) (ReplayFast.packedGroup 6 0x19b440b881510e215743a28011152e430275ec6f50dde0abc1344d6180a2325401587ed081a422c86d8ea513923f7c298866f0dea1bbc15787431ac221ba64ac05100561fb4206908b21b63a944e4841d1b2626ec7ef8531082e26dc1ef85e9085a440c15a87430e7a43744df886f08e2060c0bf89a11d7a19bc17786f5125a3254886c5ad0b6216cc4e28b8912b132563bb87650b0602b41958359192a25641d0839d138a411c4b94ebd8eee1d9487a86f50f0619b443880ab015a03044ac85b30b0521be028801300220054438402b80a2422c86d83b71d7a1f4456a841d1fbe1fa46c9853113da00ac500886f21ba440c39e8c8513f5440e37791030de521be3e88ebd1ade27ec1db8c8521b900ae028908b21b63af43e88ad5083a1fa420b8fdf0a62364c0158817102a15743a2863b1d8100ae02889cf076e00ac43786f50dde0abc498893d21ea1d0c39e892d002e004c4fd8471135224144bd839f047a0cac3dc811b1b0d21be02883b70f0619bc336866710de27ec87a86f3056a1d0c0088471030605fc4d4820f015624141928321018225ec883c0450479440e33790f5855a09a286ec9c30fa227fa86dc0510c1a183c7ef8f60a117014484587ea9d8701444118ec29fbb079c7ee50c18f0606145bf50bd8aa612f428e50bb8036145c13550b181ee0d5a855c1d11d09424e17d82f9111941b63a4881a9da305f476850618df6265a82ac13f07b521a61b689889097212c434417388e211bc7e540978baa17440b98096a06f118c2308fcaa01b03d40394fff830602aa7d5c5e919f13e9e3768988867f1114173833e9f3f16bc2bf4a7b80a2146c289813f028e018c53d80749efb17d467c4f7b8f7e1ffa7b9cce3132d3dc64c582e713113d46298851e9e8b0d6c1b789709e5f060c2394f258bce177c0b081489ddb017430e4ed1814a0522753c051102e33dc4094e8386ca10bc7ed4e7f80a200447944e69855a1bda730c99920da265271bc26107a938ce29c861c9b6707e41a74c3f81720dc461f4da582d210aa6d0c39307ba06dc1044d9f830a334a6a5c46f1a85352631c87431025350e3a288149a7f0ad43a74d3b80a2004c00a801111b1349e6d989dc99f70a9c1224cf783062ab2678c5eb17dd334e15984c69997268c14d8956898f01442634cbd80a218ec74f8013002241ec01e803b06ad32d66fa87d69903258c14d89d090631f144184c6184223182000c2ff000131c63cc8c5a8a1319b42844c6b8d9a3eaa5f2c79917c91d3617b8e328e9701440ae80628c331d2c03e874c8c2b185402f861898c31fd404d4aab8f822aaa611c2e11ef900960128c2280031fd40004c5b8f8e33ea62ac5bf18cd310601a8f2498671f2c73445098a1242ea604c2e118111fce04287f298431e0c71b48c191823cba60ec3b71cc130463e58d9e97fb1e4c3ff4b8d8f362e325fdc79720190a6e1b8829a944b1e3c5124bf58f163fc242bc36f10ad0fc63e283f087df1f141f74bef8f222fea224c79108912f9e2ae8e7e97cb19546204b458e5e42c2596c78d20a92b863c88f7a94e319ac7414a478f9633da4a8c7cb1b41253633790aa92930e2c81b494585e63e9a4a0c6631dd924f61558f9e926b154c88b4931837a3ffa496c1b120c124960528f509243199c7a2491980a2004c00880151109231e028801300220054470486b80a2004400a80131c491b7e0288b44898f004c7b8431383be1a2a186c4070fdd08562228b3280a30144498408d802e07546c3408b820a231c10f407186b632d2037cdd109b1015621d805383ce41ba028c08b00aa135410a8313011a2fd4029805100de291c3f887eb105601c436686870f0a34ec0d9842105f621aa038c21500e2022c5b5808d062601bc02a8a470fd620ac3f884d50b86359c5fa805300a2169c3c28d3b013e43d4210408185f21e12037c21512a20c4c046892d128a253441487bf0102250403785ad0b7616f44a48f730dbe2b5c3cd843b061a200a037c945129a023410a882900aa25442638727127a32bc0378948898f08544a88055011613544908945129a02044a087bf011a20a418984c7129224643ff492197ea1e6c3c28ae11249246636f8caf0619131e4a2821512a201be3c390ea80db187c65340558116015426c84b9003224d42d7821512a20c4c4a2856b17ea01bc0368071098e3b0448c894101022534490878500da014462a8c6092431b7c3f8491980da01bc038808b128a15ac10a8951126a16bc189805509b212e42638ec100362fd402986f504d21e141e98c60898f188c2f58646842b0c4c046892d01162fd4037806d00a601c402a84c7128229c44a486df12322534490893509b21e3400d84b90f0a1bd413483d305da17947e58ec107ee0852490c08b09aa0c4c5388949098e2504490807116d62fd43c28ae10dbe01c402a85c31ace169c2d180a319a618c443587b9101638da538ca71128a0c4c2638941124224f4642893494e3022c5fa84d50f0a0c4c2638941124224f42dd8071011a01bc0368c2115c23f2c492878b0f5524860458bf500de014c39e8a4f0de22cb454344c7928a0c4c040894d1232252436285bb011a131a48cc6df18390c4e046892d128a0c4c4a485bb0d8a30ca189cc5b1282014c02a871b0df225142b5808b00de01c4189881d0ea22484029805518b6)) (q (ReplayFast.packedGroup 6 0x1e543cf91b712c616fc59b8af514c627441bf8e15070a47d64be917ba402282270ac0f705d60d3c70a86390c6239fc15583dd22f6251270ac2eb069e205c8e88cd3056620b48f890b9081a0c9c0d88e150411298e07b82eb0706298c200834f1b6e0f546ec84a5055609fc01d8f2904d63a7c8f84af58f2a46dc59b8fe712c603dc1758af506b20dfc1c0834f13a225f48ff91e9141a3ca431c920314112bd68db87951fce47ec4e8838305d6258c2df8a0923ea1ea43638af512f9480e3b1881b19a6156c2ab91f1225a281c6f189faa3eb1e548db8a091fce2cdc8fd89d1070647fc50689630b7e0f7c8fa897d24031b1c3d451f58f2a46dc5048b3701ee1d8c3b691e91e5218e48f891f4a3ff105c8a1881f206212a28fdc795236e3f9c4b185bf032a037450482eb23f61ea41c286c712f947f64168816a3f7282408087a9015a1b1c19581db12f92cde3ca91b71fce258c06e82eb085a117c1a289d1032a0dfc2df8b37065202b40804b3793a20dfc59b51f982d603528fbc5f519c547d66fb8a06a3e70914121828705ad47c63a1881aa3d30bac1c28db2a36f03dc8ec91e923d61ad427785a1236e39fa8f7c4d70b2147b672487a8a3d719ac334803aa3d303dc1a682051ed23ca28f3c28705a93f9e0788fe6a3cb075419551dd840a11bc1a751d98e8e1d2473f4fe7a3ba47647f3838705d60d4c1a88205040611c401e86df09d6477a8f1c82d102547860ee90a30d15477e74f85aaa3bb1e547f3838705d63c6c238846f123218e422f89d101e224748ec8cad0b5616b427489e1007a07d45e1897ca3b33f9c1c382eb002e03a40608b5106a60d4423891d9216602ac8ed8229065547661c382eb01d20d4c1a88fe708e21b7c23791d8a3b7047c0ad81a0a3b335448ebc6390b553f9e7f3838705d61e543c98a0f1e362474078820503fa080c602803d018202ac023817f023e3dfc23c91d5833a0532602c7930f2a283c10280f10ee21d8c33484ed177e169c2d589f90b5a061c36f8f7f1cf230145024fe7870e0bac3ca87930ee21d8c8ea8a0f1e36247407882050406119c36f8f7f1aa228145df89f91fce224c33485a70b5616b473c8c05898a30127f3c91d070e0bac78d8467040a354422981fd01e203042d580ab008e04ec7f351d5870e0bac2348f1aa3a7283c4c38d09133d4746234881aa39f0bc41778892a39b0a9416a51cb8a7a208c8e584ab094e059c1d38063050a36dc1ec51cb8a7a0a2c031906905460b528e4c3a5094e12a4169816700c51cd639b8734a38f0e3458d484b81960ca214ec1fd06a5084e20a841300c507c66b3909502d214ec03141cb8bc2177c09f851300c500a61fb829d090e1e3c1848029042607c442581caa38b170c2d14dfd881e37f28e1c7950f2e26aa8e0c38505d6428a8dfd1bf12b60d9c4ab51bf86fe0db44d151bd92ca0dfc4e951bb8f9e1f344de51b98fda1fac3088fdea36f11bc83651b58d8e1d5a5d5cbab0de146ce4118ec4a3631c3c3668ef10d5e42f40db86f6a35f073c19351ad87be214a131c263002546ae20e832ca3531d2440a51a78f3200028d2c20303ea1b528d1c3db02fe052a8d0c4050806018a8cfc7f1233b10448cdc40f00c546663f787eb08222c2a8cbc50314f146561938c970659464e1fb8df6a323114c1a7518f8296018c0bf840f231b096c1ea518b86b21e8a8c4c5cd1c5e2b8a848c5eb140101460289090a147014485150a980a242a2852c0512149002e028800a9fb301447ec4abf80a22afa7efc0511fbd3ca60288f28961701445854fe380a23f8a7b0c0511ec13b160288ec49f3701447cd4b9d80a22e7258bc051162d365e0288d969ecf01447b34f5f80a23d7a5e8c05117a135460288d509eff01447bf4ebb80a23aea5f0c05117c13a660288e9880270144009401180a2004200ac05100293a7e0288e9e9b2701446c94d9580a236526d3c0511b4d2f560288bd497bf01445ef453780a214da541c05115052b060288ac0956301445584aa980a22aa2022c05100892ab60288aac80c701440314a7d80a229f2534c05114d12a060288a80a0430f6c1ea817f20412d863ca8b609bbb207c6ee518780a2131c0088015002600fc35951858f3a13b4507518380a2182c3038062a303033c8bfc1670b2545f63c583731495441e0289106a2f7057c0a5517987223c6a8bbc6630cca22fa8bac28f06593f3602880151f9945ce02891730c7618e4008517380a218ec31c80131d3e22fa8b8c81519a60d5a8b7c0511b261c6a8b6c05103b63f04344853b2145340e2da8d02a2d7287421d89d4a2d31d8c3b28b38a2cf1e3c0004ba386ce1e1c5d150a780a2429a8b2c28d22c705b4213516185220a3c1974fd580a220544098b49030e11bc7ea515f80a229a4378515b80a2018c541850f0bbd3f4e02880151fa533de02883530d6233dc357515386fe1ea289acce3140d44ce2ab912d8bce2b942ef912982c23b4252fc79514bd44964d589b1190a26ba890c5a52233027c07d511788d60f54157881a9c13061c70451158f061ac4723910d8566081a86ec1c30439436e30385e4a183430451187c3140943063df87c91405358650d87bf143900ae386802a992b28043e48a2080570144015908b21b617a43bb87650fda10747ef840d1b2614c475289bb139232548868d611d7a) (q (ReplayFast.packedGroup 6 0x439c59b917b0d6916e635482290f2a265417b82f5111a13b4524422994a61aa42dc835906e60de411481fd17c6256c0788353149213b47dc4be383fa307c22f8be30e9a0bd452484ed1c5108a62dc837906e60d642bd8a530d521e544e8896308be03c48e3874d22f20d544a490d905ea38a491491df096e3a7c0cd81891bb6047c11482330d1148ae90b863b240516e63ca85b913c21e542da8b79141148a600a84e923bd489e7c78962a44b0bdc23781f9216148863b686fb14b1487623880f306ad439e238846f166e45ec901878321cd486e238921581da0d52903c6fb10ed16e62dc9206984702e44db8c2313b1481e90382f71492484e276803ea41b03e48ec520783fa294c52e8b2f08de45ec5245203a42e18e400850e78cd207f48f58e7706a60e442e54b2f94ba0d5c85891d923d6488c01d45b983fa294c17a866b14ba2cdc23791790e921abc35b87a90b7229862da895c94bb11c45974a538f2627ac529879301e225b4354899f14ba276c1b985c116f22872529c79321ce16943ca8a0f0b4e13b42be920306ae061c27786a9133e29744ed837314c2294c4494a618cd6004c23282ad139229840e04a53885a1dcc3b1876d002211944e483e10616294c1dd52038f261e5450789eb0d52267c52e89db06e607f44c391d58d9634c2873c6a90f26267c52e89db06e616b44f592150f261e5450790e709da15f42cd859f0d52267c52e89db03fa0a741ab8391085a25b48ea8f8f139147562778d9508ca119c81351b7916e4882873c7930b5a1aa44cf8a5d13b60dcc3ca8a0f1492261c5d089ea9493197c5244ba58d9e1ac2531c4ef08ba116c9064a5d8d521e4c4cf8795141e287452e8a63002e03dc17b921d243627ac4c386c506ee439c8bd8d851749439e3548793133e261c1bb8a1d01ee27ac3628bbf174b33d44b64a638d521e4c4cf8795141e2974531896d06f2287487389ea94c703c45df838d174929763c98a1d0d52267c3ca8a0f13f2489c8db8a630afa13b452e896d01e2169c2d589eb0b5a481c362922494bb1e4c4fc86a9133e0de42dc8a5d2402261a52ec6a90f26267c1bc8795141e15f42768a5d13d61adc67a4a638f261e545078a6301e247ac4b691d5130e07f41c5921321f5475636391d494c71e4c3ca8a0f2436261c36391d512da0e341a98a631e3547563548793133e0ddc90151b78f261aa44cf8795141e03dc17b921b130e0ddc36391b7240625b28dbc0f705ee486c90e80ab0032005c1c691c71b0a011c8db811f1efe4752913c79313f22874354899f0f2a283c2d8922701ee0bdc90d898706ee4802913c79313f21e5450786a901ae03c41c689eb0d8a489c2d58ba589da15f45d28892a44f1e4c2d886a9133e1e545079207244b261c1bb87a8a40f0e3407881fd053a383490382f50afa4884911c4ed0d69487617b820508b642c290dc38b0539482e22983d6a36f15f48db52078f0619ac33491b786a603dc4494fe781ee47aa602c6cf15eb074455c4a63980a482a354c7950f263f9c531896d141e1aa457a85a11faa481c4c34af594c61e4c3ca8a0f15ea46dc4c38fe7243548663659218a43725b4903c381240d2bd63c98fe714c61aa490d8795141e07f490e922115ea197c3564af58f2625b42df8af5130d486e3c98a630d5248749108795141e3f9c4b682eb0d6a1acc33486b7112603dc1a98359243548860c3855d056a487e0088015112548763c9879514c6283c33582030d520bac90e84ef0b420d5c0c38013055a07540e0521d8cd6080c17586b50aba22dc6cd81851cfe075474248b78aba061c15a80128d531e4c3ca8a63141e3f9c35488b709de27ac90f9221130e1b2c53187932439488610183851faa073c0c18e7f054e441a90fc7931fce298c4b686a90f2a283c45b84ef241e276c1bf89eb0b8213b444980f71faa48565d08986916f1aa43c9879514c6283c7f3896d242e48544ed837f243e224c33485ab0b460d342d688b70d61487e3c9879514c6283c62386b7243b3f9c4b6921513b60dfc90dccf513d548563c98a631fce25b450e92150d8e27ac90cc5c11855485e07b85aaa42b298c3c982eb0f2a283c3548383130e07f47ea80f723d6484e3678cf6a4230b4c136520f88ba1b7c175838308b639fc1a9520d802645ea905c20311251aa63c9879514c6283c17586a9241216aa354c2eb24161aa41ab520b85d6482607b91eb0f09481e8fd89eaa40b1d0439f8e7e95eb1adc6154a6394c63f9c3ca8af4a40716e43d44af585d611c407c8351070a0d641ab863b10362bd48ffc63b01f200b28fdc6cb19e947d628d8ebca36f0bac1c28da2a2f713b42778011007d2cde101866b00261d1c5394a6394c63f9c3ca8b3716a227444b1837f0b7e28245bc89e09fab0bac1c2829c966f2cdc2378a631faa2034407902709de16aa813d18710d61a7c2d54fd594c62d4459b846f085a3f9c8bd8aef1faa204c556874723be004446390271fa53f565318b3722f62bbc5a8846f085a3f9c40886391d3e3f5400888c7204f004c8139070a2f72d2436f4b3785d6298c1a8838506b20d5c7f38795166e46dc4b1897d0f2a16fc8bd51b7840a3d8e31c84c6966f0bac5318351070a0d641ab8fe7166e08147b184c69c2b08146a885aa966f1e5457acaf512c5039e04a80e695eb16fc8fa4a639fce) (ReplayFast.packedGroup 6 0x32e2952ca1f138e267403692a38f16026a950c06d0f414a4e949927300f6005c31a85df1fda154c0a4815d25412dd61708b74a54319942c98ae50f0a171417a856ca527006c949850b09b14a7e4f889f313de25e44fb89cd058a1c7c94ec6fb0eb14a6e092812702c60362913c9bf13a2489c4ca5299938627544cc8f8f12cd4a5e4f8865513dd4a5622f91e2a5271a04332927300f6006c00b8c2f00be052431785e2a52314dc3f8528f84264a361c1832684db0bd400d84d9234a0704030826ca5171fc424987eaa5131efc3e38a14a50f0e647f052859d221ea2941ca13168a282a889c06d22253f0e7e18a12a5031e1c74651af873e46ba93fc39f064d49f650e8a09185a284273ace7512c949ee10681c0a4f3288c50a8c2d141949de3df87c1142d49d650c8a1324d627d2939c665010149c61698292a4df1fc43f58407105549b63358080a4d717ec5555269878a1fc2933c9a5135e26b46c589aaa4cb26744cd8999132e26447c2c5fb19c924867c287270e4224844425055a14e4152931c18302fa0f7219fc79b067d49863058d66a4bf28342fa89faa4bb1e3c04d525b825236bc023525585f60f72674c06d19d1494e220844314a949260ed8397065d487e38f86550d721a4a3d3c06d06f21e9a900c65f0b4e16942ac90e0993301b464c51d98026487a8e1c2d108b612b282bc2ed20ad212e7f68d450bc91e5e8e7832c837f1e2c6ef859680db06fc3cb806c8f27018c109884a80db01b43c991c3135e26d492991d924aa26cc924846324b226b437d9200a4b31cf440d5201a3b21e4c4da806d24a626944d786c5249215ac2318dcb0ead47663c989b5238601b49299201134e41ec27785ab0b4617148ec52538c7218ec83d52018f2626d48e1806d240213bc83d925308c6492292bc78505de0bc401f5253a38626bc3c989b50ec649544d99253103549563c989b52386421c9245201a402168a927c783065548062d689af238649242d5924f24aa48045d2c65f03ee2e9292ac06d23861e4c4da9087136626bc3b1925124a71cf486189aca40325c47489200a4a3197c92851d98cbe03ec8ec801724a31ab435a86cf040d493e8e1865f0b5a26bc3c989b500da0454077810f23b2269435686b50d8a1b3c103915123ca493675487a8a4931e5c0df92491349492e07a85aa980b197c6025249837e1e5c2dd89af0d8a01b43c989b52386492427784ed20f618ec3d491bf1e52197c4d1837306fa46fc4c489710b8a076c3678ab8a49316ec4d786c5249241ec31d85ab01de46fc3d452498cbe1d1c35a86ad0d9e491e1039151153549162e290bea487171491c80cf0b2614e46c98fdf247f075c1974f298b46169427780ef1cfd01b63cb81bf0f2626d48e1874900da21e60fd923c80db1e4c3cb81bf136a470c79489a3210e26cc03689a4889f01ac43c844e9e531e5c0df8f29135d114643c845080db06fc3cb8793136a470c3a4923f1b7626a42f789af00da206a91fc7930f2e06fc4da89af08c2268c91f8f2992e20df43638f28a483197c35a523f837e1e5c3c989b523861d24158923d8cbe1b3c3574ed3825a3b4a91dc9a72473033c5d84f638c763d8a91bc0eb01553ca669889a49cb717bc6624a5381d20ed2354c7e502dd08a617b82f51edd06fe11481bf14a61aa43cb886c966f25ac72d8a1a90db21b431d8639166e203c4058b2f197a1e0c4354b2f8c7618e45d38205165e1e0c17a92130d692cbe1028357165e16845384ba785ee004410290b0966f21b431c863b166e03dc17b801108de45c259bc86d0c7218ec59b881508de197c4354b3790da18e431d874910223a7c65e8b371f963f4c00e906306ee2e9c73b486da46e3ca44365237802e485c91b846f08e245ea91bd21705ee206c35590b09e533ca440d920d1b3648ce90985aaa46300f41ab4f2988de11c44068b3722f63ca403b866924520d3435a4f299e52409a436cb49178e205c9198eab085a11a4237847102e621bc59b8011118e21ec436801ca45b0bd403951d5998a274289bc5b907b93a5656e87ef1d17106c585479581e20e341aa45b985560d5a114c7950d5226540df897d06ee47544f041bf94a61aa43ca87730ec608a42dc899513de48c4916861f0c7618e4318891908de07e4912888505ea45e489b834f06ae258c4e883590b3a1e140df8e8b137e0f8462a85e91d2948b63ca85b913c216e43ca86a9132a08a44f78edf245948c63ca82290b7227bc354899514a648c4216846908de117c4df8e9f13a23b7c913523583f20d5a919c46f08e20052918c7950b7208a44f786a914a6486c4ca90e792c6439c4f0522f8b2a38d4069522d92c6439e8738a08a43703c476f839124073a7c5f1c1f906a916e61148a5317c616e2873c6c506f233d2827c39124352f8e0fe8be314ba413c3358b3708de1d246cd86b50b4241b2827c1fd17c62974597846f08be45ec901904f0d6a1acc33491eb0d6e169c47085ad06e61ea2827c46f22f648348274be383fa1e0c17b82f524261ad43a482f505ee1e0c0fe86b5241a477c7b788e48b7307f452986a90b721e0c17b82f5111a13b435a8749241a477a2dcc6a914a607f43c28a5d0cd619a4597888d08de45ec91542298f3e294c2bd86a904521e544ca85b917c60d644c785b516f226625f1c1fd14ba0a746d191dd241a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3f34036928a9bcf4c6c96783450ce6484434084d509ae18c45bad2b7085a17842ef8de70256052428c887102be1fc446c87c5266e11e423e8abf16ea3f2a99bcde7007600fc572531b868a19cc95b92112636061c5f3801525554ba63f5929125d14c6e1a28673242243b49554de79bce0042955d33b25561362974c80f08f14aae0308ebc868b0d1433992e510954a2e5988892a4431e7497150cd951a4c142ef41ab802215548624029835600a21a2c34525160d1495592112636488426a92e90d9a4cdc23e807d00ea13c46b385c321994cde22d85c325f24bd2974d22109ae135498d92d7068a4aac3409211085a1adc99b847d262201d498492d125d2187c9a3c80325dd481e4e28a13240e287a99cce8d0b5a392c0618592a5df4c4451092fd0f454ba634083452442135c90884d526364aac99b847d00ea4c2403e8d45054e0ac498886b725de178c2d692e90d9e4d1a99bd2ab267e1a0426b8abf0d6e4d7c9688edf1c924cdc99c535f88b613549558673268601dc8bd9216a613084c651c2f119452afe1758383157e0c9a910d31b0ce6484498492210d9a4c1c30f92d7085a4acc4019358a6bb28544d98a0d1e2a26129adc7db0bf627c46fb89f2a6b3285c51189eb143a362c5075357a6ae27dc3c8899ca6af1e3c3c68990a6ab16ac2d185c712494d4e98892bca6a32724511899f263a21da9a7d31125ae4d364019348a65b284c9968a1ea6934d245115345a6221adc36792bca443484498d930924424d129a5c32f25261792910c61f25ae10b435b92212622200c9a4ca1713f228847c28a1ca68f1a0436a8b6b0b56168c4928115022608f285bc9bf216e25ca988c06d258a2882984c34526364aac90893090d9a1b4c9a2845b0c5e476469d920f12321e6498853458ce64c1a984c3452556484499f9308a6871d444355341938a28846308982a67f116c35b862f25f2004469d8fcd0b5a444a974d2d125d24cf64e38a23000226727d9cfb3133d4cee29784b909b14ce65068a1f143626744b5837916f94cde96d87a126694bce2d292f30b454cd64e28a13240f2864903899aa66726fc39389c2a6633b442f1532f9cfe2dac2d552ed938e288c50f898500da3182974d2e90f422714510916713354ba603692e914261bec50c52d984260cb21a2d2ab0ce64c6c23a847900fa35141a287f10bca057c7848148a59b27144cd82e107750d16955931b08f2484423a8673068a13547848074868b4bb4955931b08f20d1436686d3056211d42168829259a3e0456792d8a64f26747c7896a868b4c9c98d92110d6e0d14910d2d5143d0d1696892ab08f201f46a282a705620ad423a86810ce61adc1a2922101e20d4c17b85e5029201d4949815b096e048c35a85ad2542284c996c9e714164ca66c58a18a4434b44022823d24ea026c93289b7138a0dcc9964345a5a211d435b8359068a4ca41c8932d138a284c4eb899b1432488404d532da5a24cae03687a2a6530ed42e586cf16d6169a993d31b255611e41588681263d4c963c4878713ed4c7e23a891d263e4c8e17590e506a54c7e23a842d0d6e0d641c28e49263d4bb6955931b25da11e298fc7a9263d4c864e086fb13854c7e4eb8983143240944b4531d942e1bec50e531b8c624c2298cc9cb13a627446c589d4a55701ec6a292aaa4eb01b493a52d9a5b24c5e98889c713ee267498ac79101354c46988931322ce27044dc89bf1b16270a989c999132a263c6c58996a62327e44e4878d01354b6696c930f94461e6450652d9a5b227e450b926b14394c3696d87a0a61701f423953098ce64844983c7850bc2177c05493059a8a12e403b5303a426169a980c2eb06554bfe968809aa5df4bbc2f152fd936a0d844cf52fb80da2c8a97cc62f002a4bde0088e76a5eb16942d18e7f25e703dc274803ea5e3270c43b8998a5df4a4c2c952ed80fa4bae6a285dea5d301b44e2887713354b9e1ce8328a5cb0f3c3c252e383ce29da516ca2d13620d6c4eb4a2d944e28b2970c9cd06ce269a96fc2eb17894b7682e87f08f9f1f3c3e587c713811f3e4e487cf142d4b6e0368a0b0f322882949c0a125254b663cc9226a5af39ec4e387cf142949d693a8a1ea59b167496652d580da323c4fb52c980da227a954c05f00c2109a908d211259e004c95486650d024b0a959d2b1136a1e7450752ad90062882954d211255a4b3c00982ad056a199434086f12592351442585df2552057c3f885c30dbe004c156866503820ad42cd8a7105ea0bbc378863125a24acc2d686b72542282c4e28a21142626c43978a5aa5a34b44969c7870f1e266a968ca1f0f162672967c18702fe1782966c45b068a4b2e41487b8a593005c2c9929310954b1e3908a5aa58b01b43cd89b0a55b484400d92ad0cca1a049618013028a061c2f18d450a261362961c2f905624b0613081c0a57f11ac2368012a51346fc3d15277a4ee4a2295ec09b1e6a271295dce4f0f96271a95cc9c513763e844ac52b7856a0ab437852b58f0e1e344fa52b39c9e4a269448a22a5631e643cd89aaa55f16c44fc5283a5062882956c01b09b2017c29792a9a5524aae0c3817f0bc54aa600b81490bc94a4e0ae8148a42349cc94992a882170bd436a91a524220e2c1a980450216044c2c9521185ea1b548d2838b0382484411e52a980f601f423e92a78cca) (ReplayFast.packedGroup 6 0x10d49414475938210d44e943d1802205221a2c3450a7211d41e8939d097212ec9ba931b0d0213543668cc925ca2cc402e939308f6387430e53ab90024e969d287270e42281a9d2ca090e5e2842598d2b3085a2a0c0319277027e179c5989358a73f0e6c19452e5a74a4b92605d1c5273e169a1e8c475068a14e49ce84b9096e4dd498d868118162a0c2078f67269a00542b793ab1056125c14983d10c5e179a9d5d3a5101a157a605d39d09aa11d49ba931b09720d1429c8c0aa69b0ab415382929817006c216861d00ba04fc0b685e71816187c9d2927726224d32605c46505e6302a9d4c5e702c218729bac4bb09721bd495b8a4f07a2179c0c39374a74f283450d8b3914454e96235863500294b9697285e6a747097c37a5393854e4e4a9cec345269e4e7423a53a1942e28745108ce514454e7e3178e7ea73b19cc9cc539b88f64c6e0c3931aa7331e1417d82f91ced4e5e3398784a72b18c49c88aad10254e4e1e08784a72318c42d151a785da469a9c3d2b704be1bc437a85190ea54dde0c18e7ea6e726b437d89ae9b5712544154b759506103c7b348118e3e31721e0c3cd07820a4a23ac3450a7219cc3408475256e20449bb8b75185e163c8c18dab08ee11f26d5d2b726e61e146d5937f85ee417a9bbc01b14d62f9c0c3801496eb0d149a784750ce64adc9c3918316ea061c6d592f8a6a7175c377855d0ea54d3e2c48bdc96eb204423a8673256e0d1435b8bdd0b1e1624304918316ea4da423e818318be4bd4367934789e216a297ad2d126a52dd695b93731b564bd2408c4750ce60d144088b74a68b208459f48118bae2044377533f938a2ffc4cd531fa6fe27d25b0c36b16c1317e3c28e5305e201ca5bac4750ce64adc1a2878514d62f742c491830b4a060c0538dab007529ae00c851b16e911d63408673068a14e462f933f096e13549c9847514d54b3e4118bd488eb1b4c36687cf003600640c3861f0bd210b43c2847515064b3c9c885c719fa4ab440192bca62b3d0c4af52bd939227e498a899ea55b1dc4956879913de258c5f78994a55b27e44cf91b797de25b223ac6d3008e1b342f493590c3a05ac0b3816d08ea4c5c17e8771261e1e6465f931313de2fbc4b1447599fa0cbc1cd847494d74e4c9a292db0f9e4cfc26a84b718be061c1a2861f0d0219cc29c842d0d6e18bc00a82ad054e29ac5419391052646dc7ef85ad255a4e0c3d04a6b98be4e4c9a292db267e135425b83450c3e1a0429c842d0d6e18740b5931f26ee4d5c903934f14d64af298fc345267e135429c8c5f0c3a05b40b581870c5e1b7c9a293930d020cbc98f83970da94d1699f84b718be19cc0c3862f0dbe005415a86b4a67f317c1a28673270e163c2c49393267e1b340c3862f0f0a13c42d383490ada11d41d38eb50932496a99fd393267e4b6c1a293870c124b5c2c4858f18be187c3408539085a1adc31784f10daa4af423a938b25a24d1a95ed03f149a4af299fd393068a4e1c304918318be061c34086730c5e1b7c9a182b5055a0a9c35a829324ae108c968933f26894e4e3188c5ea6434d7c99087d6a72311d423e8bd50a6e125c1568292a67f4cfc22d938f8c5e004a9b2c2ef05e239da62fc34526ca317a9c4c9bb13f200044c8535f97fe3dce7b98998a61b02e42c0513582d605b41964c5f868a14e42f493870b1218249af8c5f0d9a4e243668681085a4c3489a938f141a286c8b48a22a71f4db43c7899922d2265289ac6d3226a026c4e089c719c6270a89ac6cd261e1b349b68799226a28229b6c9c917fe267a986cabf26d9317e30485890b1e1a0435b8c5f0daa4c349c4d36909e2168a9b4c07b26d14c3681f8cad257b481c9688e49261940fe1c2930098bf18242c786810ce614e435b86cf18be11d484d9311207e4b4495e503fa61240fc1778e2498bf16243398c5ea6ef4b6c96b92d1013627044df89c513921cbc557535f868a4e1c2c4860b0ce64c6c9bb935f2712168a9c6cce313814e2e1099248a6bf4c6c1a291830c121a0433986cd0f0a4e2c230935f168e125c2498293037a09c29c5c82d08e60ad4409537788de4dda9c4c9350f0a353c2f3538797ba0d129c2c9f526fe4d029c1c78b0f122642947c2eb251d4e060e08074a6ff1e444cd537d903e2f529bdc2e71b054de61c39300a6ef4d7c9b18784a6eb157400a4dab84ba004c3378daaa6e709d49b8c18302fe01cc17b80aaa6df0fb41f3898ca6db11d49b5c82916814da603e847ca6cf271c4d989d9141a24144c25365803212e45ba536385ea0bdc03b535fa63635140088b74a63701ec0bf8d450bcd4b3e2d38785069215b423a921190463ad28dbc7850692169a6f3cfdf18a52dd62f3816102fe05221a2c42d24220d145ba8673256e46dc6f384d5259e4d7c9b181ab00ee236444987bf266e1b343a9931aa6bf4d7c9b1c5e126c30f3c5c051b789ee103c20883c300c614bc37a4de7a5d2061c5ba83450ce64adc9b09211085a4cec6f3855d236e005469d87bf19124cda9b0c67316ea0d14974935f90224c6e37883cd17014ba699d85dea34f429c1964de78de60f442f24b75868a48443398681256e4c6c26a92cf09ae2dd4974931b09aa484496783450ce64adc34084d716ea2f9c008886f085a23643e28de708f211f44498abf1f961e3c99b86cd0da6469c48c53378022)) (q (ReplayFast.packedGroup 6 0x32e48c5864125d9462e8c5934aa2d3286496389b0a1df187c619cc33232a27027bfc787143628349c9916899734c444e28a131442286487789d697f35074511426d943a28845078987208e26d2085d38112a24bac3408673068a3dfc36a826d17f20e2c3a693bd0dba042a5fcc6d525b632e496b8bf90afa0bd417b8fb9260e21c421a928a84db1b5499d84d927f60e2c3a693bd0dba09b29fdc05f256a1b5496d86b725524f2c90393fb01e239243d053fb97f24d8ca154f7f8ce60d147bf8cb981ee32e401d4f7fa7f63dfc9a1936306ad50ae35b85e507a21e8c0fc835906a950a64e18001133150864e08001132d506e052803aa0c341844cc53fb9b36081403a82f706ad3e367c689c8a7db271c2fd89baa7bf26fc21a89d0a70325449c053c182fa16aa9c0c07b1a8a1582955d3e70ffd465662c89c2a21748b43c24a7194421e1c5114951a5d61a04339895122164aac69993ed09ae4e043c286b70d9e34cc8ca92f52612394c8e7925714e221c47d888dca7031adc33992eb22164aac3678c5f25e93e9e8b38fa6a32b465497a46419c9e3aac04d898b139226844db942107ee10ec3205195a836465299cd3fb13894aae975910b12a21a0433983450d6e1b5495584d700b24f049ef882511961e14a1385e127020bc49689339280327145058a2114323d5c4d85381904a4c449c082fd25a24f1c009871d05525004253542782b6353aa0bd29302aa36da465c8cb047612aaa00c3590f4650029c0d3111ca64e048e75401938a28849fdc6ed13614f7e02c807927be1d4c41285e10de21e140bd81bd04d20b4c25553c1a83213c49e0878528364fec05180a7002250045df81a2a7f70bf49fd81bd03724f1c1548293282a018c2e28e3ca78313c4a0c85e12526164c2e289250b55016628c8058a7630b3c1495381a57621c446e844525154cbe1319380a21725449758673068a4ec436a92ab265e0e2c26b88251196129c16882d300c6210c0cc8fed22154ef601d803d1c194ec697586730d9e3504a0b532f92a24bac3408673068a4b6c36a92ab09ae4ec42c6932f277a4f0402bc51900ad4f0630f93d50b8a068ca0053bd80f601e4916817b030a06043a980ab02de4ef2997c5e10bbe146449a93df265e485c3c282f500e94ec62c993bf0a3224d4a0f85e10b4e4ec41a193c0a84b267c1b989da9f4b3e944ea541fa7be4a4aa00d3eb0bba05bc0318259059a0a4a9eac8c710de085c8ec53cb85d60e141934951a5d619cc35b93d5283e25443678d3327964fb699d856128014f2e26b821325e92546a0f93d525d619cc1a286b70daa4aac26b8213104a25449e585ad1c92164c31783a302d213c421482890b4e042425653cb92a2187c10992d12795254610992d107be177c2f0851902564f7c82e9339138a28844a889b0a7973a349e552aba676136495586ef0dea4fac02f801727da01ec3a9542382be353aa10ce4f1b3a5072a0dc2ef05e2317ca0d541f88464f5433986b70f0a0bbc1788c5f00ee506aa0ec9db174626d2a0dc07527f5506603d93df0c6617829ead2eb0ce60d149ea94190d9e505c10982eb070614bc1a786a30ddd505e96892ed0f0a0bd417b941700da22faa0cd3d50ce60d1436a878505ea502aa0bc57d05ea0bdc438916711194e063788cd327021d4a9eac4231a82108c17592a925d61a0433984d90daa40fc9df816901921464213828303e64422975c67327aa1fc4a0b92eb28324fe60af93f8a83317842f286351a89505e3188a6727aa1fc41a285e124b2057c768940ea82b01141d7823c84f31d7c13c8756a827257c4bc8ef3139950464e88d2b12f94f569ea86370bc20d14975817d24b201eca07c4f115c94bae31b807b25d55036008813d27b2018aa04c3f7136d4fee7e68d3b118e2e8c83d53d5a7f64f5426b8673068a1e14a03882d0c625022a05ccfd05ee0e2c714540994ce178440d9259252602a466987450daa004c73f938b1c1a0bf2a03c631102d4f561a293d49087057c42153d58c624f52595c06d165550161d6811ea807031496c52b5a56a4c9450f5401a6764aac9f58012a7ff04841d853fd894e12ac1d18db6a7f719cc99d84d90bca017c9fccd4f0f094fde4e289831416275c48289b0a5734ae44c553f593aa10bc4d753efa7de269a9f9c2e7136129c64358a711c494fc604f803aa7df10bc4e653ed8292098c2ae85e2a7d71bbc15786f4a7d30d841bc8956a7cf4f9439389af148e270a9f2c9bf148e26aa9f1ca270f4507ce12c81f300e9442e009910a83e707cc0e053e1839a07029efc0790ea64f0a9eec0790ea54f6e4e18bff13314f663a282590de14f5e0a18072a45b0bdc91653d590364f3c2ef41d783ae0c9a9e9d3a50ffd4f461778a9ca79f155c6a253cd936e10ec4d053cb938a26c45238a20a793169c04f8e76a78f19bc13186f0a78b19bc12e86f4a78704e40a193bda77a018a529c357069e294c01d53c18b4e1e1407b866f00754efe2ef93b50bc94ef67bb80729ee34a4c1964d699ad23dc29ddc351069e00ec0ff8e7ea77311144d353b7909600149dac18125254ece4e28a4713614ec631786330b4e1d3473f86dd1ced4ebe76885e4a75b25a42d989f4944f289c5168988a73b16ec4dc5393938e11144d95375938e283450a89b30e5e1bb2972c9c7086a2762598c9c513ae) (ReplayFast.packedGroup 6 0x522e9f18a13143237e450f5489811e433476a90c5117e01b41a2941f111a521c3c58baca90f00ec01e835906c20d5446e4e218f160ddc7105485811e51f40e5547985f61e12791c06d1e4551dea3c808f28ee520e17c8b80a8ef51e4047948324de51e404786671992520c367941f0d6e4b449888b8105f651daa41c3450e7a36eaa40c5590aba1ad2960c66b258251fe1008012a8f3023c33986cf28f2212aa3ec40f0fe151ee12d81c0a8f3051c3c283c905f21fc445f888f1c4a007443d889111b21c7437d856b236951de79a88bea8eb26d4a39c2df1b0551c611582b6a68701d403b8073268551be50d8721144551b68b589aea8d7274421d89aaa86f50dc4f94d2b9422274c695897ea8d3099c1ee5467924a169a943c2ed08024a1aa32c4d7234d51862fd89f0991f01b46475285941227bc50392851555515e4d3878d136550f6511878d13f14b069608012a1e30bb42008f7921e1507e0478673193550664a68077216d4dfe9d292770ffd42de37793eb0ea541d645f887b110a007482388dc9eef04242524549a77e164a251c205069d042e9f890b2811f152408586730d9a1b4c251943d0c123d7c3f884d70f0a023c3d68593289e05a4051805900c63dbca0f82f51eee17849598f170e3a187c60889b721962682613c1e7184e25d2251c10b0da6011c36686810ce6152426286b7287a50649a7858f230641d4a2b937f25664974a319461074e3ad40948125093e128c07582931cee0974a2d809b216d518e4e38a0d14363d5c4d95461a8ba26e44b989c312b215aca2fc5bd1eb951768b38999132a3d5c4c4545b8f1e4c4aa2bc6d30d9a4dfc959906b24ba4aeca2b89bf138626dc4d094598e4e2e62a2bd16726cd41d683a8784a8834e946085419a87a135c08586d30d9a19cc2a49441283251562e1944f0b25497692e8a22a833170c9bf859300b2507c2f0861f256613c4a0c93c9278e1c74a2a8a2325761ffaa2ad2b31c9e1ffc92e545392de2a9c4c4525d939249744cf5451a6ba288aa27d3bf10963514a25c07b25254dfe3c282f526fd5106a1e84d702161a04a20839b042641d41935441a87a042c36686730a92510466b944aa89b274c4d68a07120a25faa25c681109615849df93972846164c3d9832e99af4fac02c8cd6a883042c2a486730d021b34a1e944b0da624d4a208d450aaa471278bc9c9141e3c5c4c354419a26394ca20544b87124c042c6936a88930fb422445498216512c3668548a897042c40e8f5f0fd61fb429c8a83051a19cc61754498dce1e12a23c98113aa23e44d7454982160d142a48821280d510e5ff8994a863278c97189768a930d14a18810b287a19cc36987852886170c2a4544593a210bc4d5454985ba164c056854912e6271c4c589b707ee51122a4c0a30a92236417a9366a88b0dbc3c7830a8a934dbc05185490f1e41ac17a888c8a9302b416e944720d615244ba8f459e8a0c2a2a4d4450a92268aa23c0a3015a0b747dc82f510f62234a22c36f0615510e67e8d1305de510643d887111ba23844828884a87f1f14a17543d8ce62f7499d8681185e017c4658784a8774a144f7543992f2273448289a6a86f17ec50d52858bf628325e4c32d064e0e8406a48cb8bca15846a7410b8216232c3048bdc9197042c9a786731196287c2f49439267d232ea1b88cb02162f742c786cf269e14e4340867300da50ec5e492d1250950ee03686cf0d6e50e4968889ea8734d943c25437868a042c9a788cb27221a846dd5433803a3394448534791f226c2944d30925b20bbc45f528581364a125e4d36525b1232ea1992db02164d3c29c8681068a2f244e28a0b144228643938bdd0daa182c2c7918311964b449c5903f1821232e41286d51442287c4e285e91626275c16988cb07be2fa25e4d43325b6042c9a785390bd21a041a286b717ba1b54305858f2306209494482d327164b4446583df179234bc4f44bc99c9e1f6a465c8cb094e0e8c0cf8e8700f62f249a35289a5124b443c3903f141a286c4ec89e9136616ec1b38b7ca5134b6c94487a10f4639241ac8a2701e232b47f28122a5134b6c81f93651fea4a22a1ace4f0fb64dbc4e4898b1aca26daa19c345021650c69a7942ca85f1f6c9b7898b198a26daa16d3911b76156c2785409a6de50244c5542b938a4ad42f4941d9626275a9fcc7db0fae35fc37d89c3162627529a5c06d23174e0c04d918aa5d740bc4eb410ba5d6042c3f587f127f2135c9a552a393924a8c4cf53f98ce64cec2f2856127f108a61148784a82f4b843d453fb8e4e40ba9c0c7eb0fe24d2e29b882aa60f4b6c9f152f58f96085c7d287fea58f40bc4c6528b9e2a26c2942c9b912e6262c2dd8c64a31725cc791898a9d1b0bac78d84f292a326e421a89ca88eb200c4a884749973131c73f835492a31cbc9ef410ba702254497583450d6e042c988918b09ae32e44128e8d25a24bd436792070f461e841ac85ad1c92164c066806305a612b40848bbf232b16948b4c55909e13a364128cb909ae084c74688cb282e212a746d2d70d6e3a348ca89c522d2284a8cad2451c924a12746ca2113d629c42dd8e8c99734c4435b8cb90d9e4a2c8ca92d127c6481a8cad3a525ae46544e28a5b13614a2e5fc8a2099731adc65c92f5232b49148df91eca3174c449a490ef25d1190699d92b52622))) (q (q (ReplayFast.packedGroup 6 0x527c031813f02da0f5c17c82fb0bce4c1428d934f1ced527e97181f30a723bb25beca1f13ee286c4f48a0d144e16d45be549da5c6526e0f9853926760b349d4549792f2079c4d352e3a92e07cc8c18589059a0d1433984d5011e0f1c971814727fa0be49cb538fa34e0bb4140938ea92f07cc2c4834509aa50b21e3d3a304be176c28c949b1f9e0f1c1ec54958b76278a9fec03f007616a2971c5e729363f3c17d9304a55b0a0c37a518da5664b8a166d49f0c6618bc31882cd03e617642eb861f0a7217a41a286b709b219cc36686d3272e005485b8047231a2a0c3078bd1153e3f943e793fd19fa32fc95693d325794c5698a89dca91327cc4cc879128514ff695993b127fa4b8e5078987142e4b8c4da53fd8f9e52229d8c981141226bc0f3927ca31b1b348c6949519fa525a8c6d27726b20bcc8c65385a3420f629a4c78d27f12f464118bd0a4eb12ac3d784a488eb26e44bb89e1134a23e44e542cd8c620d140f985d924ea2a0c23a948f153e183ca4f861f0a7217a425d84b700321a0416686cf28424ec49c2806d26914e169fe9384a763002c7ef93b11055508615782ab0d694ff69519383013650a465389b8859b1a0435b92db0daa0b346a9934993ea286463f89e69aa74e0c97642cd859a20ac00542cd859a14dc14982ab24920e5c6a980d5022e1292976c7a10c8316c43204a9f881e2a7a93ad49f293a11d40f985d90c3e14e42f483450c3a059c0b68631291e209435b92b5097612dc93a93492942528c36793fd28524d049768ce52841528e9bf9348a9434ad41ec8cd119920aac15182af24ca1ad42558a2d0f464cb2a4fc4d508e9527623a84bb03e6175c9f5948e88eb07cc1a2808f0a7213642ec934f2306526c23a8fcea9370be412d83dc88eb0bec73b41f383e6006425c84bb20ba11d42ef54998b9242fa82ec7f10bca15843c283c920b911d63188474a89312ac746ce391029398e96b935a88eb512430f81f3097212ec6e18475068a398c34086cd0da65254a4b83891d19525e9ac92b31865525636693590da6524698b93571ee21e64942548f8c5e18cc00a4e63897200647314c0b8b86302aa45c55d0ea1398e2f293bf24c2398aa24c631289207cc25c861f0976370c23a927709761b34664935929134acc71b544983e612e42f2813f0ac24b74a2454718bf6269aa24c62f00294d2e1ea82a3094d4b7634084d32213468488480629ee3271c987809a88eb07cc25c84750bbd2c8e82e8f7088eb07cc25c8019164611d42f2856125b94cd61b589a68c8316ec4ee44758c6207cc25c8b230976370c1a2801b003212e42f28e6300ba09bc0ad856120ba12ec25b86b70d02135495a84750d9e51243208d4126964cd497654498bca056c02e8825095638e48e686b4a7fb35046194475a5ae187c96d86190daa18bc00a8ffd08ea4d627fec2d1094a08c415b447588ea1ffa591c1f30972179409f8ffd1645466e9c193069ffb134c8cd87f0964718c40f984b90976370c2f2813f16463ff29c7d0a707a93b9e41293fc964749dc30f84bb00321adc34084d50d9e33249888b2321e238dc9a44b23a6223b9c5108a23255e4bf45914ee7a622187c9c78ee714254e3e98892b51e6949ee20191089c6f200c71b8c5928d9442612b93b09ffb4b6c0f984b90976370c30c85e5027e15841a286b709aa134c36a92b50c5e018c00a82cd1ffa095c15b83df214e46840fc948aa19b26c421d89d69ffb095ca388292946b28d41b3836b12e938de4e98b87970e26b26e1c56100b24fac00a41f383e6023c6e18e372212177c2f090cd291e2a8c6a283cb153a0a3403e86730da63ff28c6d2b327a544260478e371b863b542f283c9272d3ff6664927a9c6f370c0f9808f068a1fc471b90cd291e0be48c64e379daa43142b091090c6a3ff417c8e3700253ff646c8891003a1bec03a86b70d9a1b4c442874f10f61c7c40a8c5d1ff9442676a856122120be41ea8261271d4cbe93b92c1a7a64d62884ced5218a224486288930d6e19cc36686d3110a21ec6648f1511b9370e0f9808f068a44246e18a8d0bbe17840e58aa3028a0f2c14692c12892206a960c519011e522433792c1265d522628c8075191219cc3784dc3a21218c41a2808f1b8607cc33986cd00b20f1c5c05109811e0d14696910928ef2a34a34c03b283f00fc2d551098c6244229f0c3d30de9336666c86f4a2130d140478d2d03e619cc3668cd7267617741eb82fb20bd370e4a685dd20e934b617c8dc283e707cca449477283e023c1a286b70ce61a0402c946927c214bc8ce863103574f842ee907500b20f1c1ee825f04ca018c0b491091a5a06aa884d2db25a222fca48888c878f0bec1e38075221151a627b94690c62521696892db216e17741eb82fb2126524445f546985f2099c6ec81c0a7c317941e586f4a0eb0be4a344d2d830a02aa0f9d41f29125214968808f0396097c5469477068a19cc340907503e60f5414982f905e60b4c45f8885003a289c52541f38bbe14642f081450396097c3788cd3151a2a8c20181f327c223847e689191a5a3f2a83ac08f2912072c12f941f290a4b445469477068a52541ea82f905e641d2a4ad489011e2a8c5c0549383ea0d3c11b81c0a923521c3d15489811e19cc0409488a91f177c2f0852f027e018a9f1d2d127c552364d6843b13a5) (ReplayFast.packedGroup 6 0x4e1481684551f994a0e5108e1f13ad47b609f86b7260e46848f681cb0bca1b9428c851b270a0f6c816842d08aa0be469d93370f7e47628f6d2d125b61adc9f187a0a3c33b9c6b087bf141a26cc4ec872721953b9e40187ff28da1c9ca3540d3835619c466480d3035619f433886b70daa3304773871b0a6614f49ac85df0c3e49dc96d8e369dcf0bb403091e108120a141ac839d07aa10b48f69282975b4e945574b7da8e626c2069c1ab0ce233240698b7d1727187c96d8b8594322e145104b7da5a24b6c35b8b7d133a36e44d94b7da5a24b6c5be8b9281a706ac069871b0a66046629e85de81a71b54a4d81ab00c2100c145828501a62eb4773938481a7526c20181ab050a289c145805d0daa4b4493b867d0df21adca6080d30bd24e849d294d513d2306450d40d38b2e164406983a30232209425754c18daa526c96892db109e534c0d5828b29364b4437c92db17261b5420192d124ee53549d285e11b623b9aa4dc1ab0ce2332435b949aa95310b49d5549ba5a249dc9838a19143e284ca4e8df6a60f4b44983520b85e6482a866d0cd1441521e8c185e09e6b17ec4ee43c7a95229920d5c08f03563cd4330868b29620f1c54184f70822018c28990c528310f1e330828d270e0f1c27b548591fa1bc25bacb750fd53cd60d58f3524de27ac50e8a2125b618247e2cd1913f13cd60d592db274a3f143c18f35142645dc0a3926f15063f3c2168d5a9e6b06ac96d86b71e6a49bc5418609081e19047b3882b1566213a537c6650cc62234a438a6e9e6b3f1433a86650cc61e0c0d592db0d6e49bc5418609081e3d9c4158f3517e62dec0a384951f9d3cd69c1948508a63cd2a42c7832936532286fc46708ca004a7e2c1ab011e1a2c36a81d9150649ba5d6c42d2505289e17d90de8bbb2d940ee8a828357023c35b8a270cc22eb42ee8fc52962224c17d81472982015c85b851303564adc0c391d88bbb521402b90b70a26177428d88bf05f6531c0d5c1ab214e0f5aa63d2b7030e3f325d6c66105f225341338bad0a26146437881d300c61d4c09f92b720e95216a5894c1117d3f165138d1b144e198435b8fc500ae42dc28d81ab085a4adc0c380131a761efc99b41ab80ae42dc28d85dd0bae144c83a81ab29093f1696892db0d6e1e845138661011e52c4a608fc5298e07446648f34a98f16b49fe54c185f6051ca658a8d0bce4e1c95b85130a32018ca608010a963146c26186ef1943156c85b4bad929a099c0e085190de20acc3a94a27944e288c53892db14422e4e50b8a0f143a1c7c32a931d0d6e1a4c3ab87a109ea27aa513d27725b6289c65094cd05da4e945c986750cca198ca588bad06b242a40309405298d52c6992878729622362650ca27011e328434554d9a306165aa02c2ed028e50145464a27a4ee4b6c51394cd25b653625c9cb9322ed53663c193a524ee531c5c9cb932995531e3328663283f07cca0f4a27a74a49dc96d94c71726289a9f1d1830c812df693b94cc944f1b5404786b70f0a440434581d9046a4cb417993e30bc2179c8c18531104a018c0b684a7144e2df29f1c2f307924b6c77393e2a9af17842ef813f0a1e018aa6ac5e90fad534e50d8d0313d1534626d8cb6a99f07643454a27944e23a2a66c61f27a55326a649176a997051c5468fcf07ae179c8c1816d0a621872a64c6650cc61e0c0f9801d110a00f443d8357208e41e2a63c61f25b64dfaa62c08f0d15530e0f08a76859b23f416681de8f270e643c954c1830653027e6c0111f9953060b580aaa1430bcc8504de1a56e3782a5fc5ab297b03bc2e554bb926a16aaa5cc0151cfe40a2a5bc7a10f521e1c4c2838112d552d61fd87daa9671cec42654b185da005c0a38a8d0192501430394af83ba469aa56d217286552ae7e791828593213443982c8a953145403b54a38a2a0052a4fd2b525d9526e0a383d69ddb0184776543383e616aaa02c5e70a62429c96eccd107b6416e156826a868b010472042d9851a10aa166c28d07b107ce33186650075023e97186cd011e0b341a292e3102e4b7440f81f30fce1824541925910364f3c3a3906d0d021b3c5ee82d9003643c482d52dd868a4b8c166808f24b2206c9e787470d4241b40f9912d0a7217a466e90f10bce4e5c0a282f91a7650cc7e650f1802a05142f3408f83e6526c878808f096e183c1669404a1e307cca4d8a83081e182430792e3059a14e435b86730d021b3c7b38cc90ade4cec26c882b0bce006425b92dd21e2051400a855f0e3a4e5c1e982930572168c2d6924d13ce228450c549b83e619cca4d858909aa4e64047549d93ae0fdc4cd54058972179c76885aaa5c707cc971808f0972527430782cd0bce3b447a94e6b9cd63e3260ac9c1139226fc4db8c1513414ea60239404a63f50744e252e3a5c60b340f98539068a527c98f8817267620749d4531fa93a07cc541949f26fa1a0433992e3059a14e41a286b709b212dc99d85e7081e4e4466487850b5a206c17683d30e3a0a4c15c94a729464e0c98f54a780da282c3ce89b0a947528c97688a113cd52962b589dca94728644cc8a271595527e340867325c60b340f98539293e30bc99d84b7199252869aa85e6a93f1a0433992e3059a07cc29c949f1506183c2078f671056442499d84d90ade4e8c25b86190bce157c0a28014a93f0b340f98539068a)) (q (ReplayFast.packedGroup 6 0xd434b48f99506072a302c5130a7d151e1fe8604896b151c25a84e4913f483c1a844a1a3824aa49e541ab86fa0dfc4a940d38d6e227a007c00f1442034c8f692db094223e4330870d03561a2c11592a303b207445418ebd0a264a4247cc00f01a6128450e8a0f23da1adc50b871f11f2105c537839703b627ac193856b0f0640643454a6f801e034c25088f9182a26d45078a170caa287438f92db0d6e2a9c4c348f9801e288496d86b7133e1e2c69789ea8943003c50e8a2101a647b496d89eb09422d4c585871928e63f123d1c0c90b2d128600789db143a2884507917d133d08ae2508b30801f034c8f692db11f208ac330870d0d16003c5058a19138a1c9c3d181d103b23af4541851325224baa3d1c9c50e1a19843d18bad0136266c47e87910dea27d4289860925211e8e97589c4801f47b4069822b0e1a198434594b111f24b6c35b87a303b607440ec8239046e3af4541851309ee4a44031816902ca057c53785972706003c6dc87cb10e24ae4074811e801f3ed40078fa49b73446c3ff4a6f8a26018c0b48a830b2e466a3d1d1ed01a608ac38686610d1623e496d86b70f4629bc5d6c4171663077454184f694df1c3433088fd0dea144c948860923151e8e38687a3051a2a0c53744a1851a1c3433081d51fbe144c75e422b91f2034c8f686b7094208ac50c8b310daa279c2b5838b08fe28649d287cf25b64f4c400861f085a1d348bb87851f72406434581d91506456c02f9290966308ac47c8b3084571284069822b175a30561758383082e0c9c33f81dd15061fc25d6c4a104560bac7cc822b01a62d4e3d18fdf0c1a29be41587ea8f4326ec81789cc8457128447c87cf01a64b6c36a8c1517aa47b435b8bad27a610b430f822b16161f8ca6d8b530f4108ae8f686b714de1fc420d841922b636e411591a50d164ef486b90d89b73383476885e094df2f543068a830fce0764169868b0526199486c8a6f04e201f467f4c1581a61adc96d8c150f424e0c666c82b1ebd30564158f5f0c812fe6963898a96a74e0c2cb815d0bc112869d288f9267223e406991ed25b62fe42508b5316161c5c3078c152716057487785e096a7076c3458783199a0e5c5a94ccda74a33323d1c82b1ecd12865fc88f901a647b496d86b709422c2c33f8719083e51cc6fb87a30f1236e44dd4df786b248ec7484db9a74a1bb489289a6982b4e9460a44a1a74a4b6c25087f1082e3052250d2db0c1a2a0c7ef81dd1ece1a2c41587830cc6199496c832717e61284050829304e201f428f90ef0bcd2fe69d288f90f9e034c8f686b717f22c2c38c860f1b721e2c4c58a5b131136e696d8c330c3e4bb42cb815d290d340e4e186ed135d2fe606988f9274a4b6c35b8bf90fe2333420d90ef0bc23b446814dab8b8a0efa681d4bb0bbd333696d8c15982230525fcc6091aa523e606981ab16161c5c33f813f08223d9c47c90a91b562c7247cc0d303562c2c307813f0e1a19c437c86b719924e9496d88f91727286455fcc1913cd23e655f876511f12afe47c87c7132e36e44d648f9a2364f4a2bec42d168909b64bf89ad11f2274a069d1ed01a62afc4e48a2314e228743e2826d0daa15f40ed82eb070a4f2c7cd83df1bee285a2bec0d3157e4d444cf826d144619844e491ed10ee1be4a5884f58afa1e12136cabf14e2034c51091ed25b61adc5fc826d09ea198497781db072e1a2c7cd870f1fc6473c9c5851b02d64efa27ac9eb0d6e288c50e8a0f142e4c7438f8cb7250213d43ab426d957e29c41364abf957e3cec50592db01a6271450c87271a062e4c1c592ea9727340c79d8b930cc20cc455f8a0b14321c9c06989c5257647b496d8801205e1ffc21689d70c3e1d34a668fb9199a524c9de54cd8cc2146ca5890ed2817179c0b08fe29e77340c5c98661157e287c96d80d3138a459c67e899a9727340c55f8a0b14321c9c06992db0d6e2e4c79d92069a072afc5058a190e4e034c99c4abf81a647b435b940b1a06533499287870daa076c81f89e90192033c4b58cf506fe276455f8607277e14cc287868b0cca2362a66d40b1a064b6c35b87a10b5a33f49f3d2010cc6199407b8e769f37076c3308f9b0d153dfe074803a82170bac345832b0cc619940854f3b99fa3ceca564d0381a63dfc68153e38cfe1c3c85152e38cfe1c3c7f182132477032c1974d03a816034c95d91ed25b61adc36a81db1a0619847b6868b1fc651cca6681db1eda1984345870f0f421e8c91d93e306ce534c9f392e31f49534e3ff8c1125c7187c971938aa99b26e4a6e89c29a074b6c68193a50f421bb491dc9a5247617044ab4d039372270c3d08d030b8226ec91c8958a817534ca6692d123da4b6c35b87a10b5a19843c282f505ee39dc32094b11c6a3f8a7dcc2f528163ee2a6ecd031375534e96892db0d6e534aa66d2db01a64aec35b92d129a61e84a6694db8b5a32b472454d9a90e460c42d54d38f421e8ca64c5bb298f263c1b089a4a98326441b089a6a937198467e547381a253629d0c13d0bc14cde0578c40a60f0ddc1c08954a5c71d2c2f0523b934a16d491d51ed8cfa4b8a7d5c3ed17d1034e0d586710cfe034c3878fe323da33247d55283a342482a8f6c13f05da429c89a8e1307b53eae0d580d31fc61c4438792d1027e1be48f68a21143e266c7d592832342072c2f286e50a32) (q (ReplayFast.packedGroup 6 0x7445418ebd0a2655327fec0d323da003c7fe90ed14ce17842ef851325021d147e68143027250aa7fed10b01a647b40078ffd263e271450f87430e8a3f342318983297e17a4330953918be4cfaa5fd1831eda070c146828703ba266c564835906ea12940cd8968a63f003c7fe87430e8a47b4a9694be9ffb034c885800f2a4e3ff4a8f8fcc9ffb19848f6952f001e11847fe510ba3da034c007931f0e861d147e6910b21da17842ef81430272144ca15c8bf00c6074c7b6510b801e034c8f68a1f263e1d0c3a28fcd28561984a96953522164fda98fc0d313ae287c33091ed138a003caad952d256a4c7c8768a670bc2177c28990f30df2555a98fd1ed2ab654b495a80d3263e287aaadc0d3001e54a49fb531f8bd24c7aaacd0ed27af4f5c2f05557a78644047e6555588c2118c7e655538e32074c345553f95061f8c8d5c1dd0d15034e06986d49eeb27344c681e312b5034e7ba80d323da54fca4f95512356177c2ab874f19a60aa49c8c00f0bbe24d42f094bb27223b442e581150226057c11e867f0fe146ae7ba80d323da54fca4f95510d6e2a0c306871903b21a2c3c186632a8e179c94991ab18a5551e2ab851eaa7f3dd4069822e9633165ca398b0b16321fc2a9ed447141109b61368a06a69b353c9b1805f0a3d40fe0ca89649aa7076c81f4c5380da354a138c6b7249908ee00d866318a508be007937d1b76551c11785e10bbe4a4ca5d823b1da20294985892500be057c0f9851f0fe21e1449a801b0cfe4e4417e8115065d08be007822f0da908ee6dd954f01ee0d24a518a9b007508be40987e70fc618345418dbb26fa47b40ec868b2a7a4d343c186652a7e52b413892f3047608bc2cf8352aaa31824a81553d9506204c6dd95470fc654f2985c07b2615553e237881aaa8f542c6dd414980f6006428a81490bcd034e7ba95470e1a19848f6868b045623f437a85132a9a18249c180d2aa9b13dc2f0954b851a55260af806281a73dd4aa3800f26fa198438691ed0d1608ac06955479eea01b435b91ed0e1a1984a96868b03b6354aaa2c6b72655550e4d3898917de255aaa0c5130ddd54f69a68472aa7727541f08998aa63156c2ab84c300ed527e03d80790e9d478e35b92a099ff029467f85e70a6217827bac6d500da1adca4f91e32a6254ec3a782a9056601e469f800f23da540c30391830c16205c416953d2a7e1e146a785e7126a147ca5d939100323dd2a9fc66321c2147c896553d9dbe0e2c022819f29da1292a9dd1e3001e44ce2ad9132aa7343b4a9bceed281554d6a0587111eda54ce1408a74aa6347b403686b70daa54b4a4f54bfa97e52e477685df0bc205f4a5d54bf801e52e4a85940b09e252fca16540b8a3643b4a0591f4aa5b54448c194870b2e177c289874aaa2307647b651e3a3c61adc96a91e3143627a42b586d525022854506871f23da003c35b88131b7620b424b84932a2a11848c181d9203209c2940d5272a59478e8f1878700da4a02a06c6612a2144069e3940d00e93ff636a82d10cc247b4544861d02ce05840b68ffd094a179c37291009f370e5c7cd552d801e204ca96882caa4f198403e85192a561bdc6758268a3c7003ca9391e2aa5f182c8c18fe31eda0a043785527801e549ca96cdbb2a161184a5c5527801e549c409538da6be4e349ed552b8a322422a94d2951035549e416800f23da01eca8191830bd201f43c38dbb0daa125c24981d91eda4b5c65d82719eda1a2c1388292aa4b29f41418426aa4705e40c18126aa430e5c0e7832e9513144c544551f88c6206aa8ec46108c634eaa8dc2d309494d1e50594a7268d54662368f9900e5545e29885e6aa2b17842cb817f252509c63328270aa27198495b95118de224b434554e58a325392a55c5d92955543e77694049887518450a43d187a20054621550d88de2052a85c6312a13060c0bf94bb0bcd541e1d184acaa0b11ac74c8074aa07178494985969b8719b428d8dc281a701b4069547380ba51caa80c631102553fe075803aa9fb4efc2cb54fb95021fbaa7cc5bf12a953de12f8a26a9eb2a0c3f182d3094d53ce15581b7041d53c60a38076a9df18343f554ed851a0a2411e54eb94d21fc2a74c9d106e62652709c13f1c263f4aa73c2eb195a247478d862f0c661b7aa72c909039548de0a382fb246d538e8b09182a9c316fc4b554df842612920e0c26703814fee50d89d927f6271aa6ec16302ca0ca2a6dc95912b64fec4b354d392b2256c589896aa8f70be4a3d54cb85f20f6aa59c2ad07ad524e12b83d4a77b468422a84aaa6a3005c06a5339871645243a693bca2930bd48a448f191e2262a537d1a114dd4c76175834ea46f030c91b4b318f7e189c31483f116622104a598800a5db272c2da89cca58f01dc28f52b98fae21dc9f652818d6e4bb28fac01b0cda47d20e6c1cd04ba0a4a8cdc66d0a3624228c5c0c11fe9456e4df8b1313a1446e289894ca1af144c0b58062a0ab17ec4724fff85f6532c7ff80109fa70bb482a80629f8b3f7c3f74fb98e5e3dea74cc66f05f23a627ccc2fb29953cee23384651f9937de58989c48397460c0e54db9801a262a697c2ed214e29ba60ac085010e122a5d6c0111fa52d4e7ef87f096630fc47714a6f87ae0f5409f8a6e921b19b44864aa78f7e189c3148a55106a18041fc87da94df097c0314697806e) (ReplayFast.packedGroup 6 0x55a605480a7162240a2990c5fb1c9e4d5c99040d3811a398c45a8e4f26ae26ec4c883ed26b61984a9c8785157206cc47282f72ae617a40694e63811a1eec2e395a91cc650fca849569138d54269ab95aca87f276c4cf8a231392563c4b64e63ab524d5c04687bb0b8e398c4e389d9133a566c4b54e63811a1eec2e39593287e542473189c31382362c4dc55098cc254e4784878505ea38a49b180752a11565e4ea829b12cd50fe04695a926ae1eec2e395731ad217a4ae4943f2b2e4c4aae4c08d0cc254e43c28ab903660bf405480a71622503aae3c435168a27c2ad4c9f7137602343dd85c712be56a4a2755c583b64f2a852c1d52149570e29c8684ab83125c12255bf92ca360c4b155bda6763a02addc8fd14e956e6acc836512a9566e1f0959aa87750ec3c6915aab6f070c03855b583aa2ae2ad9c6852b634cecad7d3eb125a1bd2ad6c5fb286956ae0f382209cc74dbc9ab8e62ab5356a433095390f0a0bd417b88e4ab5327349ab83e71cc53ebe0e18faeaa974c2c40d5163aace0234ad391632a961e0c1788d4f00be01740b0871b2b52177a8b1c5e10bce3bb4298861d22c61c6c0b583290f060bc4ad4d3050d09569e03d949f103605fc98d85e10bce3bb4298871b0a3e198c34255a592b610bc4ab55a3a7de269c4e6895f06ca567aad0c6612a72317a11dc5e10bce14c428f951d0475567e4e68fdb12bd56761c487b6ab370b8471148bb838622eaaccc35b06be256a5f5c9d9138e2fac4b583a9072a4d9a5f5c3e105c20d645f55349a69227baa27c9cd27de513c4d35597936e565614d8958989b1f146265593937e27bc4e889952b1e258a181c3030b055426a8494b897d320a45f4558b93b6562c4cf554bab220ca419592a92a955646050815d01a9563616e877f2b19563e170829aab1b2a5c194558b853625b2a27c3651fb542d658989cc97d302343db40d393ee2fa44fc408d81a6023485a8f5f0c121eb42c985e10b2205740478a69289d42d6aad90b4aaf754f44e14a95902e11c415a842d152a1d0c0b988c71f1e41c2a8ec0192a8e179a85ac08d01a64b3c36991ed0d6e50ac3d987ad1ece3ff4ac28d970c1e2a0c3f4828d1eda426434587830cc65474ac492b31e2e42d49d28c11137d42d678b92b32af635fc6088973216a2682ac4c0f72165561e4ee8791131d56167b38ffd1fbd560e8f69438ab0326544b189d12aff4f7c7c7557d9372263c4a8895d1f1e272aaafc09b137d50e63698389021633f2046d4392ab602344df8a0d2abe2654a1d8bfeaabf02345078a092abe281c50686fb096627ba046d55b011954b61ae837512ad2a5640b88131a9611c4a96408d81a653bc06986d3011a4d5c7b8957d256602346b48e4f26ae034c36991ed262e026cabc93890cc225cc4d093ed28560d742e387d712b21be454a81e2aafb023406986d309eb4d5cabc84f50f32000498b86612a721e1417a82f710e113d69ac86612a7213d2abdca1d0f3255c2abcc98b1162267aabbc877133d55d61b78ac8aae717842ef893526a955c6a448a1caadf0ac4107556d94361c9c51153dd80f64f72ab5c9c7144655a64b589d9133a4b947c755678cca3942ab2c1dd249e4584345551d80e601dc03a83d0811b034ca77808ca87353bc0694d7fa74a1c7c50b410b8cea19c4085408d81a602346bf89c72a3a50e2ab1c1611a9d547636989852a3a2764a4d8905136535fe0468d7f2873034ca1587ad263d35fe3308d7f011a034ca1595390f0a171c92b8c5f0ada2b929a4d439137535fe04680d30da61adca93949b269235fc38f86fb1b1625dc9fdcc5d139535fe96b89f11afe1e349ad5349a5ae27cca1b9348811b034c36986b72abe5594511935d2abe559450a86551446286c393930f01a61b4c8f686b707120bac7ce8c5b011a19d40ee90b301ee236434984db2ac64feaab2d55f01a61b4c35b956515572aac8c68a1ca89b51344e04aaba74a340c55593a51a06362c4e086ed13595596aaf93592abe2cc4ab28aab93ba278c79a8aaaaacb1adc06986d32abe0e249d2879905d63e7404690b301ee00ec62d81dd0cea47b4ab287670f1a26ec81789cd0d26136cab1556581a61b4caaf838916620bac7ce808d216603dc01d8c5b03ba19d48f68d8b1f3a1adc4e0897f13e2310c4b28b130b5e3c3c02089d310ca558e17583890b46130c3d685150a1e483c031821329ba12a2598c9c314222324483894313e61e345985561811a42caa61d4c3159d557e06991ed29365336330942b299a317c3c285c724ae15b42d5555d85de0232a06c6610d1652c40ee81d51d7a1464a068d1300e950363a9940c98b70e2462d555b81a650ac3d6950b902e4c7c409950b1a920ad4a5c55579e2a26baa9acc5d13b15476410881710261d0ca8e552d8e8621baa93c821178d547e0e180ad260153be2e1942a88930b8422454bf835e00f29ddc2eb241e4eeaa15d42b0b49316e7ce84f2966312cc38084b30e061e645988c5aa7734ee44dd542b8b4624d4894539193e21cbc4fc531f90264c7c40b4ffd8e2e53ba117c35d1335034e0698ffd045e4cb298fd1331a7d44a62ef91290bcd4a064fa8c4d143d08be7fe91ed001e1b54117949f2aa244cc3a78d3f19a60abc154881727222a0c3f387e322170764149422f845e3ff68f68ffd0daa1984386868b2a22))))) (q (q (q (ReplayFast.packedGroup 6 0x25faaeccd3b288311b4aeb501da8820bec0a3901cabaf051483a951980f218dca8c95d58a3643c2a20c74504ca510433695d38a361bda6d0c2f306a236841ab55d190061ffc216871d1d31573e3698fc0ab9b1f143e58a22ab972d5c50c55c983b64294adc55c795061782adcc24704860a9410755b192ea54244d155ad8c3e23c44cf55a983b643925f1c39117c556863868a16ab37288cab687feab1b2d5c4f955898e1a3eb449686f09a8711846a1555380220054aa955818e4e432c4d0557f935e24144c0556980220054009888eaaa7004c472553f8e3e27c2711c3e11c452aae9f78aaaaa73006400d82fcaa5f1e4405d85fd0b05542e05d85828e6f254450f42a18e6e0a82613c2e1184d463e00b918ea9cf005ca73410b8ce6042a58cd40316314ede30493b6a5f318cc97c4b2f88de2cba3f4c7e91c3930161788c04aa131af491045c18f1617025ddc06d1775490e1ce9242a43b0bdc90e41f180a207c2858c2f721612f867af8be0a3b74a4c8ed4de7a33a379aa2ed2b128b9384e70980629c6f1fd471b4fff828e3ffa613c79d184d46c633591b0893b0e0c24e54398ed656329fccd41287139ee73d93f8a31f463c0a7550586c6318aa7ac37503c5539e17b95888217197c08553bb87064eeaa6dc05129e90b2604382c8a96f01b4a5b51938f82464a644c55719114d2e22a934aa5bb0bb496e53b7a76e508a5d7c06d175d4a8e03692a2965f1d2459751cb8d8a30d2813ce7f204d1fa63f491ca94f71b9453d4cbd8c7232f27e3c2ed1f8d318617f8c60948701b45214d1980da3462711c7911c455336330952ea80754fcac245478f1e151a9c7c061271d301602f94028f4f006c60245c18b821e9a61fc5b3187d3df63c68f7ca22b006c88a512d8c6244b2865c79b21952e5e0368b969e0b2f8478243eb8f220faaa61c38729cd51063a295049aff1a3c6bf4a6b94d643b28d7c2ef235d07c614881f0a87f1e246744fa180da3e82624c66b1891470e1c591c2a2df14f48b750ab8cca42aa8c2c79b23093bee3cd8efaa08b12648224e0f80da383a6a8c2051aa131960368c6497ef01b45fb4acb80da2b2a3d2c06d0f492ace0368ab29cd70edc735543b88fe56e2a13c6652aa5508e3048590945b0bfc51652df87064b7a8f2c2ef23c942ee03e90baa15f163c857534d8792508a95dc7f525754c5e0ba9426a1270bb484950678972419a028c29100a1449e042808709193eb63868fac9b8b063c3254d9783d61a52693ca5f1331088e4e6895f294a3fea069c08d01a625441114bf98e4e1e648934b3183660bf24a8c6610e1a1a14ad886868c330f84038434b8cc21c3411586868447088c2e3942a8693283c8c686bd130d088e11180d31b2e208c59886190f9e02342f085df2ae652ec06e8ed1014a03e402e815f03e61fc43c28cfd0df20d0c17a834906964d343dd826f294616b415b82b917f24e9469389bf13861e644a84d27a87e50ec9d28d2712a22744abf899492a320044a886bb0eb1349ea6d896297f327e44b689db187e267a3d0c3a1171d088e1118d9701a61f8c541860d011a077498b42239b8a3e746cb80d30fc62a0c2f488231662023469381c303b251049d287a1137e26dc4e1895912e60b1435e822313711e86a1f87a101361e445fc544193f225b44cf92bd0ee22fbaa1fc7992b0150ee4ea9375886a4a629a4c6bd1e294c5e343868d0cc61362942c3a9171d371659892b31b2e034c3f18a831046023469381d9257a37144df89a112e627049908f149b8b4acca2092bc9a4f349c3434d9781a637146cb4f9392da3e4c4cf4dc581a60234306860f15063d9c585828d173a349e3468c5b8cc62f725f5ceff12a52fa62168aaa9663034c40e950a955727344c88f8f12bd223635e869881a7034c446838f152a4acc1d2839b011a4c5c33095392ae61e1455c8eed0366077a54ac8212a1522360698b3101a622341cf83892a16349c54a888d2a16349c069839f07124d24555943a952b28344f494510d862612446c0d3152a2234598c7b128552a569ab89f717d62672446ca95011a1ed42e380d306b22cc433095390f0a2ae4ab481c3036621c4564888c952b02343da85c710264c7c54a95c8966313d4ac995091376571c4e644f5a87e27e2069c08d0f761edc2e3804501a6429427a8be926ea2cc45068a1b13d24c3c50a86bb250a0bac24e94c318b656242cf803b03ba07ccacd86851b8a130a942d16328a12cc69ba928516624dd627a80d31a4f526ca9c957317ba5332598c4f51c9e02343db8be901a642943dd85c7008a4d649ba82eb093a316c859958903ba00ec0f98b311a4e1e342fd87d70df21a14acdd33b09a6084c031832902ba05ac2f1449d83b64f2c24e8246a6eb1eec2e3804522c62aae5559321a6421b0c35d8980a643279435e8976a2c742940ed824704860b441074be989ea2fa2731c8290f6d37c60ed8df089eb034c04687bb0b8e1edc41091630cc2526cad095390f0a15b492b8ae481a702349ab8e63116a13d49ac93a501a6283450d89e9261e3dc450a86bb26ea1eec2e38045196e35ec26d81e1295a485c2d58243048a1e141a4912901f2074416894a31c51034e0468e63116a13d499080d289eb02343db8e63116a1eec2e380450cc254e43c28ab9036655a417e94bf1c52125c442824509e9) (ReplayFast.packedGroup 6 0x1adc6e489d113aa27647b3c9cb1b16274a6e4cf9d26b9221e53f80d901b64acc9ac95fd01b220a453f83451b6a0e7c06d85c70b5a55cc7768ded110e005c7cc905b144d221eab986d31b9252ec2f3813f00c614f429c868d0d0a074433188869b9324940f980fb0f0a01e40c18dc89bcf09ac1ec40db85e60d142e385ad01b220a453f8cc90cc61994443814701ee02ac7a890b30712379c0b580da9ea30e4c6da4e678bce3d442f043459cce4acc53f80d910524d641a28f669f3b4d5c98983f726b53d9e3da91ed0b461694acb89351dda179c09f8147124a018c0f98b890a7a1e1417c8a849ccf4f9c6644db3a07e3c3c3274c178c5e18cc00992f896eb0bcc2328db2967b0d6c1b1896e910b1fc429f919c8bbb0d6c60b43458c3e2dd206cca7f01b2198c33285dd1cee0d140a389ef13f227c49c888850f321f1c59e45dd81b2199433187830bba29fc2d685c7110e379c306860f15062f748ce8b0b1ece289c3d682810d19379e0a38a8d218a18bc2ce851f0156017c06d48e18c1e2a0c5ee8b0b111f07643464887803a238403b807500e6221c44794b9032a15ac67fc61f0c9d0d1606c86650cc61e0c2ee8a7f1cee051c442861f0c5e18cc0088cff1bce4acc733920101ba2dd44cf89db136a261c4f5896d06b616bc1a24e678cc61994709ce7701d648026f3c1471f3a03dc23280ab07ae05a406d4cff94fe036433186651cee051c442862f0c66004430f85dd0da636bc3da83931bce431482c8cfe9bcf2a0c3f38257144d33fe95990c50fe235141ef868d03862dd44cf89db136a1e440384b759c2651ac7098c71291922162d185a519fe0f062a985e681b329fc66492b301b227bc4e689f913e24e444d3843b1ab503663c282fb05f20b7466485dd14fe424c06c85c701ae0f0431981a3110a523c5ba8b0b0c1e42725bac61f25662dd482e87ad150617643438a9f038610b4a7a488585f60be444890a1003a21ec449934911090f06ab9860d1bce3d9c3d68f1f260a13642f384b726a903668498cc925661e1417d82f905ba177453f8e772c16187c317948f1cce183c54185d916162a7c06c842d054e0f040e194f59c26267c4c394f512d9432e63f943113c1036653f90930bba33243c282f905f6582c30f862f01b2399e3c282fb05f239dc66492b30bba4174585813f0bca351478f86b71cce283c50e89b5130e5424ad04e67a74a399c86589d112ea3c544e940d9a126011c3c282fb05f239dc2ee8cc92c16523c30f82dd14fe18343078a831bce176406c8fe504ae0f6492d8121085a0d6406e92b31c260ce44da505da0ba1fc4b06c50f2339582e73b85a30b4a582c25b84bd01de3c7c2ef85e70c1a183c6f38ddb03423d9c3d7925aa1271e1417d8cc90bba1b4cb0685c701ae424cb0795730c66068cb088b0b213b104484e56118d0a1fc4269919cac1f183c5418b0b1bd1424e02286d305f60be455c9093214200f444988e100ea221c0ec843b23e6384454187b107be1fbab06c6d30f0a0bec17c8cc91b5e1ed473b83a901ae582c31981a301f6169c25b868516161f943f1909cac17168c2d284bd2c1324942f34a7f9a3629faacbc5a3126a177aac5c2a904894e1e148842a977303c45dc4de1851a37827cec2f31f3a03c41ca8f1b0c5e437c8594cbb8dbe0d4a640c03b007a0d4a53fc66119924acc9c38a7f13de27344f989f713f2269c393843b145d29feb04938726ae20a45c082fb05f20b743308cc914fe582c1d587b723da562c2fd92b3190226544cc8cbb131132062fd92b32b2e332c6408cbb8f7e1c9c400843b11c232eca58560b97020bec17c86610b8e011c3da8e7723da146c26194b119ae3f8c0b3813f02d6179c2d0812094ff58249c3882917020bec17c82dd202a562c53f89d1132a0a6c4b14a7f8cc2332495987bf14fe26347da8b99131129fe3df85fb270e4d5c3308cc925664d4cacb8ccb14fe10ec470851b19ae1f5c30e86f9027e2c4485b5609a70e198466492b317020bec17c935311b2288c28d8cd70c3a04fc2f395fd8c3e478266bc66119ae57f42f25387a6a61984386919d270e1fc2afad5f52745581e0b2819eac0b12bc22b9030a39347243f456038a321792b00c9ef13e657ec4f855ff98fe2782afec13f1fc549fe0ed927ea9ef187c6384d2b93a640fc69548118d7a204287ec4692291384e9d288069bfb0bb42068e1329ee37f401e807500e600ec87e4e1395062d943898e12abf754244bc50798cca198c83c801d112221eca848884a833017c02e871a8383198417681d503814e6e1d08fc6a6a71984387851327d642dc66b93530a12179c0a394189fa71b4c1cf916c9f8f0bb485390a90652077406580628bbb0bb4ac2840d2bc257e4afd8fc70fc618343078a830bba2f248548147144e1ebc58e825727361a327e3c40d16ca2c2c38b8719027e3f4c58e8fc704c22a3e547847aabf757e420682ed0712560c85283270bba2c2c09f8fc6abf3198438685dd2bef1a2c0478686a70f2a0c12f93a3270e57d62ed83d8abe71aec4504d23898e005473f907b2142348aaf8cfcf04d557be1fb8ef2abdb10dc15f848aabd715ac562875eabd332ec34255e78c6e57962368816abc70b7c5c655e1903a3ff67b38ffd23393dae3828f6aabbf064432555dd831e193a628c2f318a1576e66d87570e3e)) (q (ReplayFast.packedGroup 6 0x1d2971c6630cca01da960d419270d2d8e17d8b62a46347cc10781d11bb24346832824684af2a34130825729ae01d2863c66104be3f8c37a50799c5a1a142998062a0ab285ca3a899e9f3b01842998a849d8749cc1798cc90cc607cc9184e2d8d120a3c3424cd7921a05147cc907500e5243603c807b2ba913060ee832c81a711f431880d31ff21302458c07b152611b4aeb949e898311f431880d32bc249cc26095731dda22c44868e2d19ae5464a5c4e2d88fa18c406995e12ae63bb4486935304d6507c83c8f9d1bda289a66bcb81005e0f3c588490dabc218c4235901d1f324d4c83c941e916311f431880d3098249ccaf086d3250a036c02288b1121a01f410791f30f6254042ab855b2941243631894b908d636ec40b8cd305524342458d27300f65464ad344c1a4e65784318846919923e64a568663007d11f6260847d01a6187c06c92cf25820364967847d0982034c319862f071e22c4a73890d277632e63318cfc921b52449ac48b1871e36bc6f786d30b8e167402289491972131cae0447d8cc21e1445880d91d86130406986330c5e187c66b90c70736394c178890d23da50347f1867f082a0cbc0b593bf0a3601d423e8e2c921b036426080d30c3e3b0c45886610f0a335c86392e305e2394c1cd862f0f76166c82a80750a36243485b84d30d06084c19790af277d415633086330c5e1d4c69d95531c161e3482a52e387362e3c8f692e32819431e959925d25764aaa66bc0d91d86198426080d3074a36bc36985c7008a33ec9ab8cd705a2091415582b30de21be499793e729660fb44c890c7133d52ce4e493ed19f14f9e72787d8a65f4acc5068a232ada4aec9c9880099af18cc317847d291e004c0088e28916303641c78ec30982034c319862f293619849ab87851e120bd466b93e723da22c403a845b0a3624342d0932e916321bc8ec88b112314f9e66b86610f0a0bd478480d91d86526c9ab838f0982034c31787bb1e3e167499d90b70e1e415422d932f86aa0aac15986f699af19843c282f51e120364761949b26ae0e3c26080d30c5e36bc369859d12921d4c705905489834f9c9978cd70982187c960d27725664b0253cc8c5120624fc53c44c1a65e4f9cab98eed19ae130406c927326a6507c3319469028e3e642f384550a6209ac8d08a26a83f49cc3c282ed03be1a1c8f68a84a6a714f438d4cd7a65e4f9c06c8b8124e619849a982fb05da4d5ca0f862f0c66558466b845520aa00543d98e7699af4f9c997927326a62e0417d941f0c660364ab083a70ada198426094c323da1ecc2d38e77126a523ca588cd704ca52caab0d3e7265e49cc9a98b8105f6507c319862f25660364ab0842d08aa34ec8ec80150f7e00744908800aac34f9c997927326a62e0417d941f0c6618bc06c91a10cc21304a618e2d04ca01d41ec851b0bb2335a716c753002a38b473b87ad094d530e3178b8105da4d5c17d93530cc249cc78f90552676099485b8cd7296741a47f1541fa96655ca997d2cf01b1130606c8cc101b2507c9ab93e72566130430f94c3265d543e4ce89b305be26744d9896b29eb0d7c0f154c3a90603641d2941f27ce2e046d786d30cc20bec2e39353008a4684adc81d900c604fc82a845504ca0f6282ac6330c5e523c8ec8d3b20aa13643df95e8898303649f394c3074a55cca0f8def1b5e1b4c93985c7008a130422a8497041e0912260d2731dda3e64a6d80fb297616ac2f3803f027e130425b861d0a7a1a12a6dc07b00f2051403990f104d614c49c254c3a9060364a0f93e717020becab993532967187409f85e72976146c01d541f874a208c5e88407061a3ad454194db05a658129f3c0d908a60e3c3a68b1b03e633223f4c8230fd20c3265dc0f1072a32ec78d53e588f232e29c8d4b307b50156506899d13b2261402a89b2a693079c5c644c1898212fca504f9d8cca198c7ce941ea13b198c33288e496e703e473f4345868a27742d9895c868b16bc2de895e81b7168c2d289352c1103665b980db01b23c5c06d92b301b2034c30f8344a0bb27247c68f929b6727344af8365134d33ee369839f2b9130766d989d296e7036444380d301b64acc30f834513f2276c50e896d13d606542d98b7297f310d45fc48878b8e13d61d48dae868b0d1460e89b6868b4f941a28c1d2b010d1660e89c281b733ec06c80d30c3e41742e3859d01b60d1417583892ac1036e82e85c719f6036c06c949b26ae221c27a505d99f6011c06d882901b2034c30f8b41213a4d5c27a8345110f221c7b886612b261e143cc957905ba4e2404d959481b733ec06d80d901a618cc317861f2692171c2ce834520ba2b3a9a4ccfb008e036c06c80d30c3e42741a283892b061eea1a2d059068a283c4ed8a1d130e27ac6bf88c2868b0d144e6898d0f22221a1a2c7cf14fe0d1297cc9b9118625ca84ed4c3212703c41ca94e7253533ee1c980d901a618cc3178dc90b8e167402286d319f5417636f8b1499f7416c0fc8cfb06a9416e26391f29b930e4c6d74a7f8f324f4a443c9b71162274206dc0d901b50d169ef8963132a3e3c4df40db81a618bca4d86610e1a25443c290b723da0bd42eb868b150a0a3427b40d994fe03644149277068a171c9ac80db2566221c6e482ed2ace1e1483c95fd1f3941669908a0912fa1b244f04f9daa1e55ca6e4c3ab0f6e) (q (ReplayFast.packedGroup 6 0x5934350912d0b56168c2ed920d0b5a162c11d81dd2aca1a2c1ac86f90f522e4a813c65f0f0a177c2f093cf2c9e02a4a81921327811a7632f87850c6249cc17d82ed242651a42d584d521e2143c00a80ef22de5364367869d0c1249a21e0c65f0f0a18c454a8dbb2a02485c813860b0c0e18241e09649105a1b3c91e81f708c645ec35650279b76197c3c286310bbe1784b25951502fe02a4813964d2c71485e3188a952c7e3494304869c981718c403e84ef246e485c60556538286399ab1fc6312c4e2a545498d25230e1824b1f469d8c6217842ef8a952c4e2a340a294a328d21a7400987471a49594639e881324b2199c54a91830c1254acb24882d08c621aa920c65f29863514342941920f13ea68df87a487a319a4335807287832a54b24881b252a3ea48a883d11a9e0f049205535943654d44c2564f803606ccaa385330d15593633e808eac97177c03e80791a8a540a7d4c07b02fe11c473385e7003619a425e8fa8ac931d248369647902611844165645939626948028976abcf329c4f452698f0a0bb49398a9509aa0054af3846d028a20b41669385050a1a2a34ed6430f0a19ac34e92c7103614cc934564385f23dbab06cb0b0fe258344425641933230d44c7563b8cbe1354939963b0f0958fe2ef8a8d2c7158f63349620a2df197c93986851c5a1e148b794d72c770bec01e5639a98619ac1e34d37833634da83fca290f49389683f89d8952b2a543188abb238a13bc2768e252baa199c92c84770d9a5782aead1290a3e399c02f8ed09c4b2a5431891c509da13bc2e1926d1c4a337473b4e25952a18d6543873d0cce520c80e82fb29ca389431a95d4abfb07ec359551993b230de4f48c37130953c617691a708120a041ed54ef897a391a91bc7472a951f063e089d49ee70bd454e4c0b98163c9266fc1fd23e5302ea5195fd258d2a5631891c50b862a54a778469199212fca164bed87c2121a31bc36f12a518d631a863700292a56605881d19be2a545f68631238a136c50d8a0d142a26cc3ce89e91e8b1aec65b4beda03a520ca8c94e51a752a5666f86311576302c40e88b117da170c54a80db2b2e538c91b85e924e613d40f98e770f0a135416e8bb1015a516c7a289d519c6274a7a2cf7307ee3d123e0ca110f8226625f6d01d2906539473f47c18f822fb28c9c78f2325539631a87430a3253942f3866d29e145fe216906e834306840b1917eaa3301eca8c5637941226bc3ce957a9063213441856358e221a1aac5c01900360bf4726505ba0b6334cac5563181861652a71c5c9217e033c1d094e30b920e84520808f0f7558be21783b8a0ff271c4d9842f20fd501e0228cfaa10756c44e94c0b99be302c80e95e70c62204c3a194b8a0ff271c99389d899bf18c4a774c0b99be01ec03e8635102e204c5568c0a9ff317248094cdf99be1d3ca804cdfaa020ad4a034b0f99be0f6254ac821152a2c3c7f6c635168d2c3e4108a9520fe420c00a801100263fb254acb0f0c6a3fe454a4b0f961e420c410962f0021549e4f0951d8df63062a18d43113492c3e8418821161e18d47fc951c961f2c3c84188212a4e58bc448c013104237bc4484b0f961e420c410866f0cda350c7f6c03f18152c3e84188210f0a2c3c00b82f91fda004c31a951d9026155c7924fed904258ba587c78521062084b1880a9161e58d431a8fed1026181ca8e56359042420cb18878501522c3c00c86311ccd2c3e6a180110c6a2c3ab18d0832c6218d403b85151ff23c92b18d0831042549cb188d43002a417aa93c6312a4d58c6b1883a52c67170c6b65631a1062084448962f88c2501a448cbad002a246483d801d2a122242841c8210c6e420a844c7412111368e55c8f1f03be018426c4cf783fa0e4c67b8da2ac5b26e44e186c912e558aea6184bd2ac1588e3a086f6ac17270c59989aeac0b179c2ef81610291379e069961f2c0a18dc23695e71ff2496440e926d028a11b431b80792be20bb42f0960b1dda379ab02d61f0c62587c06996272c0a57d4b115629a9ba0682b02c0d32c3e589c00b8147151a00442f387470a32142c5369604ac4f11ac8365623ac46004c069866b2c3e1d1c27786acac4b261459b89e8ac47587c069865f007a5884af0906d002958863a384eb0d59587e069865f010158765418decac3711ecaf8561980f201cc17d95f0ac27276421d89b2a94315642ae86ac81030204b0994a10c66034ca3c95f524265582af8d5f107b9585e15482a50d5d585615582af0d5d584ea5080d300fa52042ac855d0d5a1b443c28cc922a155e6abc89f2ac23279439089e299bb051c66e8a8cac1737b42f056059dda1874135816d144d57f62ab85531891545e12d83da99bb545c66e55f58d9a034aaf0d5610dbe2ab43574fffa7223ffa01ec03d007e1ac2aebc7e92b83208c58455bd90460c32ad3c015002651a2ac9d26b1445560e35886ad05661d42ac0c6d103f61ac2abcc72113e155ce306919d1506183c534825f2be92a8e3c288f915461c543f855618d62334c35654a181a6197c3668cc924e61e1417d946924261ac435694a1222a07ec2ab851b0ea1530e2ab85530d5952ce357855b0d6152463868fad2b7a1a12a3ac5e7028e0f3c9718784a83f0e4c5ba540d941e276c4da899f00a6261a02ac05514454f9e9c88a2705f201d2997c6630cca) (ReplayFast.packedGroup 6 0x18c451493a9262e4c7c40f94170f12449452f87a506ce2742a0bc1cb282d4ea60e58640a62f28a403c807d0c62072c8368749210211bc15896652baa399c57285a52526172c32f923d0f0a495c98b93a89b2327741b38b78945328a4235807900fa18c46dd881719a60abc4168d9108d6072c51486311f3259a44f98a1b135e4cbc64d8bfb133159a6514863108d6072cb348817105a4ad464289a7109e411c4bc56698c6228a40e592b52c4e4074b3389ee946f0d8451b4a298c6201e403e81cb00fe4e0cb348a2923a2334c60f835919d128a6b3481cb0c6201fc9c195c7145233a2a6bca8329ad59a60e5863100fe589cae389ef132227348be89f2accf282450690c3140d28ce1b38a32ab8f11ac9ecc81f102d440603c807d0e8a19843868e0b27b247d488095c6abd71aec4f3407f85da103403f4341868257aa03fc07f04ae2a0ab32c0190cd2598435a566386ce50fa9d0c6670de2457c3f193a0acc312f4792565f8d9a197cab04aef9f962bbc5d6565d8cce1b4484454179462505aa62c70d298a3eb20b2c4a7095a4684109829102ca10a2b2dc979103a312ab2cc42d2049595e2178efeacab0e2417591dc8f5728243c487ab135d59464d3964f86ce1ea2b25d4a513e528ee51f8a3aac8f4e0c83f563f80f201f492c86672bc104860d08120ac73524c2f3560d84d62512b04c46d103507fe23781ff05ea0d5a8bac05122e9576603d85191e49565eb23881a945b28b4514899aa7d32cac4ca523588de48d2434d3e910d22552aacc99b138a21dc50f4f6f81463dbaa49c553097a399a9cad49f272942660ea909884af11aca49407f84ae01faa81c99d17ea26caa80c3df0fb95396a848a0aa99b54244c154b9943626641f689c2a8fb28a43d453c185da52aa88bcd8f0fe12a56334866b00e90b3e41688148477255c5b389a283972a540e5947d138a08ec318808d059e445c03c86612782182c8c186091fc6074c7168a1f0d0e13540e181dd03b222fc4cd898304124874564835d13614f0687685df0bc2144c09c814300c63f8c0e988bea72b05fc40d5117859e198488b8a670e8654ac8c15117952a072c9e08fcca04f51047e641cb8c620b3c11d90270f0e072c9ca942b2782445c03d955123061624a16c1dd1ed94e56813878703962a54a8092d0839718c416781cb203a5394a1695d8a04f18c411d93c12a0651f4a1585ad078e409a88bc2cf0c6208ec0468e53272a50ac54a94b91a92299c588802f105a182c2c58d4f092612541945027859e18c411d808d1ca64e54a1585ad299a01ecaa895972306181c2c49117204d53361678631047650ac48c8a670e861624a6653958c1255649ca55978c620b3c54a952905d609d47268c5f00e61b9c0a185e6aacb1984716551594be286aa72c7430a322ad4a725503a78218c4167823b28fa0234a1585ad2a2a1c743a194b9078e540aaa8d0ed0bc213c40be8ae4aa07278450495030ad61b143ab80f90df22bdc8708b6b0d09545611d947d0c6250ac2d69501152a5452aa6c3c712315456a9483c72a072784504899513561b145fa5027a04e26aaa80c23b0c62023416786090bc2177c9ca8513027255640318a6903a551f61678631039650b49e0823b28fa1d0ca208e7f002a503aa3ec2cf0c62072ca168a951a4950b6304871528f94f0611d8631059e4074046874500f22a54a808dbb08c220b49cac6092aa2135caa68faca653207c762512193c2448450440e981d245ba96bc78714bd45be1c38350a2431b149504f7782d25362554c6bf0f51170635c8bf4878f28fc95042cf84762a5416789e71426282c1e39329143d0f1e318823b0c1217842ef89352b2e16ac2e2892502fa02941e39551254e4c121e3c6090bbe178409f8aa923a211a485c93cf077e2e6a167c63104760f1c8c18607059e1704a15808d0b123ddc88bc1dd2ace38b4331930928d13dde11d86310b820f1c3048a95116320b498f45c1859e0f1c3048607230618c411d82ed214e445c9ca8459250e36ec9c783d511621d3c2c5825b25e64482167c3c70c1217a4318823b152a4b44167942b0b8a4e342e04e1b85a6386a167d2d7152a0f1c30492d1230618c411d8459080636ec7cc88b122de16b472485a30b4a50b42ad84b729720b3c2ca810d1eed45be93994690cc613548b752d7952a0f1c30492d10bd218c411d939528564b5c2e2942f0b8328344f4899d0b8225aa9cac3c70c1218c411d8a95105a3494458881708d234fc55693950aae16ac2e2960883a719940e98686878f4f0411d86310bbe24d42f095970b561714052817d1cfe24941e394a326c62a6aa6ccb0b00c61fc4146868695530f2c55487f0a78308ec31885df126a178403e80791a8a4f0423095970b5617146dd8817124a334c15795031b230bcc6c88944a7832a549e0882d0c62177c03e8d4500f2540c2358816a78301f404886310bbe351403c85e104762a545cd950302ba0284b068b0b265e01d4345868503a21b52934c0cf065d485e35f8baea2df478c71650f1873a45b2813c9d1191a283234ec46f17c518d61b987a487833f643f7423b847618d4318965124b2199c53385e12a2a05fcb2695e08477197c31883c10e8e1d2434e90272306182411d92411c5a44a45c9c5890b4908ee1e087470e921a743189027152a460c38e865f0d6e)))) (q (q (ReplayFast.packedGroup 6 0x1984aec813d151109c631886a5179644cc40992bf04e2023451b912d0a2a142c2d185ad15ca36ec24b849520fe044c075810f258e479457381d1048d2b9e82c924c84e318c451b85a30b5a2f2c352913300fe197c92886ad2ace2e941384a379796036c31886a52266204c95f8dbb092e126424a81cb256a01ec03f855309de1904aad907f1e4a177c2f39129002e17a4949820f1f6e047c0238ae7146d2f2e35286312752036c35286311546072c06d92b50d4a18c462985a30b5a2f2c22c8dbb1f323da42ab92e30bbe326c2f48a371f6f27dc4f88ce513e52f2e31880db0d4a47f4318947524e614545e54c5381b61a94318855b1a492f2e03f8631039601dc5468eed04d65014b0e8a2681b71a9431880db275244cc4098bcb0a3219847db4bcb8c621a9406d93a9254e01ec03f8c53179648ac2858515258d314e31886a501b64ea49be8c0b011a4a9c97981cb0aa613a42cf907f0bbe4d8c47090b320b20e1c6294c0b80f613bc605850b17954ea68e882f30aae4cba06dd37d0d4a18c406d92bfa2664c2c6dd40db8c621a945fd85a30b5a2b9403f92730e2a4df40e580db01d64b8c64d9646a4cb27444f088c312f92fee2ad855328ea36ea38ac4ef0e8e494206dc1cb0b96036a352c63100fe23e4352871528822fec892d12520fd46d6a218a0ca24b51040e580ef15ca5544a9b84f094c316fc530895ea0ff072c2e5942a97f71a94318807f11f21c54a2081cb256a4964333886b14d6118c3208c5f20fd1c56318807f0d4a1c545fd9121811a072c4a84f0d8c824a825fdc63100fe1a9438a88f903964964333886b14d6118c0c185a50b5a317cb2346a58c6201fc47c8d231b761d3c318807f11f2348c3528dbb23fa2fec198920d23fe2d44786886c97f718c40e5807f11f22fec57b8f85a97a168a5fdc65f0c6201fc47c8d230d4a072c95a91fd236a13b492b926522423e1450d8bfb135d44864d68bfb14293e167c294cc9a47060c0bf963915c91a96318807f11f236ec3a786a5241a47fc5728d9b2162484a352c07f1b7618c43a78817103e348c9d488f922421e2489295d51cce2b940a186a52426394483f5125a2421e2403f8dbb0c621d3c40b881f275223e42768af701de3ea2890c631102e207c9d481cb1b23269c4e68d9113e523e600895a68e2b23e438a825f081e289c53a91211a5a51a2691c07f0c6233748908dbb1a46335e3a7863100fe33748908dbb039647f466b81451cce178400d8eed29b5448623692bf002a51a2691c07f0c6236ec3a78cd7028a179ca498af701f218c403f8dbb0e9e335c0a285e72926168c2d68af701de072c58e9383281e3ea266bce7f15622b921e3c3c7224129960db820690d7496439e866708e221aa486c70d2a265934ac446e994ca3f34486846d0dd258225b1c33108d200bc66b8d2295471d0c6924a8995121872532c74314ca204a374c14520ea2a8c03986e916c52a8eab98aa294cb146453288f90fc6097c3794a378f4a4a8451b9124a9af26bc1b08998a99b34644f451b5839627dc4f8863113e61bec03f955308c6206c38e8ce30bd246d49208560a36b27cc36789792c9646d2a0bc0c11aa5503e40f9034a7b31d3c8e8532f8f0a4cbc2f353a1850209aa997c14725c54c7e0ed839d064d4c5e3a796091f99476e16186ff0eb145be09f8b0a81db0bac0764ee58e4a3b92827ca4903fa44048278ab0a20307f491e40ed81da45ba80ec2c5203a15ac4f3501d8ebe406636489e69ba3197c3678dd11a1137de4e0842f135934fe36286c712ed1eae33581f7296501fe31881cb00fe034c3d586cd2c7d1eae03f86310396034c03c87491bce41b41589665102601f4aea85a50f5a197caf042a9a7da1f5a03fc63103961eac4fa807f256a287c1548461103628643a290c314250aa63d589d7039601fc95a89f5143e17ec31891fd08d637da03fc63100fe11849ec407f80fe18c40e5807900fa0aa4aa7846f0e8a334c8588f25263e12f457285a301e2172a154c2a90e8a36ec330870d256d0aa63d5807f0c6228641548a0b011a284c03e89e70d7615ac69f95d5281d34fe38f807900fa00643318f251a8a28a680c8684855301e403e81cb20da1d2432f82b10d6a599491e95d51cce495c1d680470b4a476c2e5407f8f5618c40e589f500f201f4235807f2b8e206c4cd89d719a60aa4179835701ba03c461f896885531eac318846b10360aa4157962714164074509807d19ba28644d89273117e535c207871905260764a6648b18b5e19423d5c63111621d143d59596916318c403e8a290f5601e4b249597116234fc66991010f2a42c498b931f80fa57540ff8074a62f072cb3085cb0b4544060e58a290f564ad431896492b2e0aa403e807919a622c404693a9220227cc50d8a09135e2fec4cc8ae713021b04950510183961eac95a86312c924ea48808a5f2ccd440652f89ee8f5718c451487ab262e023488053178c621eac3a28a29039641b4b1f8813055a29ac35b93a100ea394c62947ab945201e403e863103964c5c98f881f0f56553c2378cd32162505c4f989d5287e0dcc9978cfd1331505e03e80790c6228a43d5846f2a9e334c85893a9262e4c7c40f96690f12297c3d2941729d159a60e589ef14be4e0ca0bd32f19f91eae3188a2927524c5c98f881f0396505c3d589f2a82f) (ReplayFast.packedGroup 6 0x28742b582c51cca36ec71586470ca2187c0ca896d0b8e32b44da8cb386c632ca732c1dd1cbf364c84a4e2b93f217a42f58a052b0a1fc441580d90cbe1b3434383190f09388e05685809bf715c45024dcd882e208c3f64dbb93d616bc4fc4d239a46226c0694d2387260e94691961f13b60e7c4cf89b505be27e41d4896d1c462722691c39f075233d6502899f12da3d2c4fc4cdd93f22f3484a87bb0a8647b266bc2ed065242a4068828f00c53336330870d12a233342ad86a10ea624d49f54ccd8cc21bbc37884bd126a4cec367868b24ae23f263cc3f718f132161fb847f0f1e0bfc8c49435005e26f2629c9bd10ee264a619c9a110ee2622605c1b90f0652cc35787410dc215840094bfb901620340c44bf78b46169c31c863b014e00ec73f874518412f2e3a1873d09e12f263308fe30d1607740ea8ebd0a62018a5d1c609170b188c4de4b63aa6647d2591c02f001e593484a80d296332c644f7897d0d8e323a58ccc852bf5190e321875695cb0db467a47978c3e00bc988879717092a8e017862f0b36560a3cbcae50f2e286c4d78aa313e61e242d88ab30f4a1adc1b0836b133226045b18a3f14112a8e3cb8ae5143600bc50e8a110f8e26bc30f8609163226645fa86b7005e4c4461993d31006101c937865f085a2c2c09f83d907ae0be4b0a8dfa8f2f187c017931115461e5c0178ae516461e244fc93110c3e3732591cf0d17462c8a5b1c65f082e34246608b6324912e8e20b86c50d721adc69f89e11a123304924865f16c73b54b0793be96473c34362864117451e5e30f802f26222a8c572802f26221e5c59187650f16187c5b193d29633182420b8b190fe2198c33c956719462fca5b1c61f0cbe2c645734b238c3e00bc9888b2316c61ae462c8a0696c7182463a92a1265616fc4ae9245298d2c8e30f865f16322c8c35b86c516c62e8ea6387a496c716b4a11963b276d2c8e017931116c6399258cc609082e2c643f884d709aa3b54425868316164c245f98561027e0bbc5914b63805e4c4462c8ff1132d1e5e3048ae5005e2d8c5d1878b133e105c3cb87f10cc6199433c8ca311252e8e5d1802f14be283a5d1c02f07792d8e0178b630d8a27aa5b1c02f15ca197c3cb899f0f164bba3cbc609005e105c58c87f109aa3b544258b0b0d061e5c09f93be9663323c4fc4ae798b2265a572c61f005e4c445728a2324ee38da572c61f005e4c445b18ae5005e2cc430f931115ce1e2461989f895cf187c5734b63805e20ac7fe4b31805e3332577ca4713892b9e619802f136a276c957902a95cb30cc5104aa39446316450a4a8986ca25a2535c1dd0d0d299e73f84c715dd28de3628ba2944f1b3c7e0490d88d2205a470c9750702256a45fc7051c5521aea8789f68d4b1d24409463193e627545fb8966892f197c92b41cb80da1a4a06dc19b2a0d01fe5f7895a805f072c318807f005e034c6f380db0d4a496439e8667085a29ac40988210d9a3bc4705849710d63cbc63592570b4a13640e185c70d0a1be445f89d9136e268c4c69599159122fe6b49357117e23848799595131523864dd8db31592264245fd327138d1a96318802f0396034c06d8de70d9a197c92087850bbe179c35295628e2b27dc4dd89a713e602d44bc44978396034c32f86cd2c7a52cc24b8ab91e1252fa352c1cb005e034c06d86cd2482197c31885df0bce3bb49a981392b86018a24bc1cb1bce034c7f68821246d050e3688c4a823344d45e44113885e0d6c19a40db839600bc0698631103a29b440b873d1a46036c0e5802f01a618c440e8b472cbd036e0e5802f01a618c4536873d103a205c6918ab0805f01fc31881cb01b627d408989c50286287c3e285fb092e00bc7e686a5225a492c28d88bf2ace1c52017c1cb005e1d0c28c8b1114ce576409e8eed0c3a046488146a581b6044c03f8fcd0d4a125c0a1863122491c564cd86e987da330a352c49701b6072c4fa8143143e17ec08989c5256a18c492c84ef2aaa507224bc0db039627d40a18a1f256a1a920a1c143022601fc3188497224117767c78968892f496439e86671219050e06d81130c62050c8998813103e4afc60584971432284c8998813103e302c505871f011a275c0e5855309d2279c2ef86bb11c2230c4c1414381b601fc3188fcd1a4636ec3a7814301f247fc5728d9b243a397a0a1c0db0c6201fc7e68d231b761d3c08981cb0cbe1e1451b865f1a4636ec0e586a109da399c55c925702862cc2089c1cb01b627d403f86310226177495a8a1f16c61a9650990c31431177623491d1039627d4374940f13ae17742ab855b0bbe179c5728a8301ba03c44b49591271e1a922eec2f323a23f349ec850ba3fe2972089c0db00fe18c4089850b1546409a285c11301b618c4692850b0e8e4cb2285c6311a4a01fc66b411381b626c403f86310dd2503c50989d7143249cc5448bfb0e2a2b9450594a701ba195438f81130a1614542ab919d258e4fc46dd8a27028e10b413594f10bba266a089d2730e2a282c5fd85a315ca28644d885e728ea4cbc0a389251b761e0c08981152a62279cb2686bb2462405c4c14a89a4e618c403f80db0dd2072c7e68cdd262e484c51bcf8515c91a9661f899a84e3051473340db8c621a9406d8bcb226654a4138449795ca03c483f42718c621a945e5913301b6072c1388b1114ce)) (q (ReplayFast.packedGroup 6 0x23741b387a90d6e1acc7f4891891f300e447c8ace91bb00e43fa8e7f002a004c263801111ba2b449f290a106a52b4600e8fcd27760d641c28ad10f492b3e00e8fcd118e1fd40368e7f002a004c263801127aa201c216843b11ba42841ab48f98c3e23e201cc01d1f9a23649dd8039003a3f3446c93bb0f4924862b88bee91cb4eec95048d9803a3f3400a801300221e1c3c588d917e63f2a448c65f0d6121ee00e8fcd27763232438cc8d1a7500760098011002a00fcb2f88910026004400a801d0da621ea00ed2f700260054008905f11ca034c76085eb0b8e41c4ab4801d27763fec463887111b22fccb324871a5ee171c838956900260054008905f11ca034c76085eb003a3d0c00a92f70026004482f88e512324eec00e95690ad62b3c83d879d01a63b0464f91d90b8e41c41b485eb1ff6231c0f388910f5a187c32e9035085a2ccc438489191222b3c83d92f70b8e41c4ab48013002a004482f88e5003a4eec640891901a61e7476085eb1ff6231c4238d3b0f8622d48ec89211a15224697b80130022005400e95690ad6171c838905f11ca4eec44888c7032a32040698ec1286717ac3284c818022004c00a803f2cbd224697b87b3159e0044009801520be00fc1d2839b221a368c06986612866224431e4bcf871e117c1aa4acf9cfe131c5678fcb25ee171c8388013002a004482f803f179e32041aa82f3085a23e44388f8f118e117c31e965f01a52f3e97b85c720e2004c00a801120be239473f84c7159e3f2c05c956927760e3c1c988c7175a06545e7566982d21fbab32cf4b1f95553638e9016a77716b497bc01500264bda831c76517f93fa635f9568991b1e1c97d8039191a231a01cd2a12a9a1adc1ac80150026004401c8e7f098e4eec43d8243003a3fa48318fcb06c20a7446e53bb802a004c0088c6506d63f2c9dd88dc991b0054009801125f632341be8a6786e6299c46e566180ba097c8af56498b764a82b23c82915ad590e2ca85391acd58f63c48a30ac6327e42fd8a22ac3b0bac8b6557d931e2574abe802f2c3958a62d081852ac1589ea509561030a169aabec9eb131e15ec4ae957d2c3e58767a589deac372fbc4ae56098bd63d0aaefc0b70b0550d63118c7ea0470bac177856d242650d26ddc5c3074236ec0679553024a04a441190229fcf0e841758cbf1e3605e4b144cf78da20bac7ea8fe719ed443632f8ef1215744343584b73949213b40fe86cf0cbe52cc88090b1007a0bd46cd90ab16e5576629c832d226a163c30b55d593d616f450e856b0d6e3d744c355c78b7a3fea956c05102da19b4345853909724ab403155c389aa165c028868aab4f24dc017894eab371f0c4da802f1351565e6b385952b2b135c30d55899a26559c64d8e7709aa2f247dd54758b8642542c98f1928ea446431985a2aae7269435d89570b7a15ac4b88ffb1eba17a42f584c5212a269aab1c7271a293fee2b58ffaaab74dcc3eb55538b9236eca719239217e554629c861aaa6f3bc4276865f0d9a31ac0d782271b4554ce02e861aaa531ab4a8fc71d1ef5545e51186231405461ea8f810687a319ac1e88a9500ee461aa89ce8914454f364d389f9207227b27c6c3e713ed39ae7c68e6b2799541e4d4843b139d536e18a8784a99b10ec19e54bd8f362002a49c58d26e12dfe29c806281eb03d45bf85a4a8eb3c645b5807b223151a6860959a9b4b3f3c6d283d6a887188c4d4544181f650d60c285a2a857223c82ec5c30f760e9447ac8291e61223e369928526c620742e187bb072641740228ae91046223c32f84d709aa50d46b3942b1576169c2ac88f503b2074403180c71ced23d626a865f1f5a1a1c76a8b0b0e3223d40638d4d0c7a39dc5d9807905ad50d66c987e31bd150ae9f8911903a21eac0fb80791f5a1d4491e505d8b861b4c3dd839315d24a149b18823103a223c26a8f1920ba359ca02d32f223141764928d930fce1f8c0ec81d30d0e3eb473b878301ea41749c8961aa0bb4acc3e7940520b9223e3699363212a364c3f1888ea83b467495783d6a81f3a94a02d3a5182330449e68800a7b326244ab89a31f4626829dbc08f28454ea63e387c913f94df617c951683af075c03148f5800a182447a4f198b863c629b1c6d31e613c6678c8abaa65f01ec0c28b6b23894cb62ca922f013e0064993cabb22d2169a98bcdd514094c262e49630893332fc24c8f1aa5e71e3c3eb52c783ba018a95fd2a314414abe17d9642a49b15ec5e6524b89be138452b523781ba0cea918c5f12bbd48ae9228e4aa12342444fa521d9bea280c2f589f6a407203c90151cf8da21eda8c0c3df199d44ce33386d119ed44b6a61851ea24b14e430b512188c65782869c783098541fe31c85a2a04f28645058a7714253fc6017800e9fdb546c0314fb783f60b441224f998f86434a7c2c213247e018a15dc2bb0862234a449ca5913b504d606889eb1c5625b47cc89db1f0a170c7db89b506ca3fb4196927f03aa261c020859302c216f40ca8e3509aa224c09a80aa9fdb03440b68d669f6f03441c48b6926020ca4340816d0b313e661cd8e931f0b473c792c4d51ccb170c71a4e2b9862011c6ddc0d1074217248c0812898bb283c2628dbb0d121a2c35b86f90e1a28746bf8c5c9b7713145078dbb0d0a1be43868a1d1afe12426ddc1c308fe283c35b867f13d6) (q (ReplayFast.packedGroup 6 0x405498a4541ad0e17a42a089cd202a27744af95c713e5150630f96871bce185408c85e92d12204c48688170e3a0ad423680110a821d1c3a1968b202a5a542b889cf13be27fcb4bd5c712c15a56aa18aeb2d272664b48c9552a5f2634ae3898e95d71e4416f959917de54bc575895b12c225744b3896312ca245c46d86250d760d02b44cde70c2a0464b448a05133e4054b47cf4b12d95a364ed95c714395a266f396870bd2188cb44568b8b5a404c1a2568993fe277c4e7856b1b6a0ea44388960ad0f379c30a9685904637ba8e4d1a110464722b41c16100c55a060638072a9eb0b7ca7a48318c5220c2a3bd0ed28ed59de7268072a9bb0fdc6675469a8d22832980c9f92cee27b2301c2eb071242cc03c818304123e52087d0a505d64c0430190b3021e027c9f890e503e61ece26a86888c07197c5eb86870a76428a07fc5c70f66170c36684f30d024fe205bd4dd033d02c63c685710b6e2cb42bf8603016e02c407f54cb84ce532ab3fd1f300f2416ab3ec0110402098c3a082b6ac53169cb1485a2acf71a1c34281dd09ae018a811c65f1a9a344c81153ad92da1c844b24a6194c24eb2b37d4a12ac155063679540a047408cb3756758cce1cf483d8f869a07340c50e50e98cce01f439f90e8aa7f199c29990bd2a7d46be38793032cea46bc7f786d1160220840e7803d072e4e2cb3cc0ad243a1b443dd85ad1a1213142c085ad13da27dc5e69677ac96327a7f7c6d116022084b2e8667007a587c689878500e63fbc28d85610a7a47e49c55675882a3f8ab39c62313d559c63689284accb1f0c3ec552188ae0f52981d1591fc5482622b8010a2b310540659248839f105c0e792489f0b484c35695312b05073e0e780cb1615355690986b51aaa1b7a147c16b2491089635794b30ea1073e1cb907122b200f414782250b96073a112d209082e00f41cb8b5f0a7a47e419783292a423e143c1921302ce1ac411284ae851f482420b839705e22f1419380c5051e018c29e8b5ea413456401e83972cca172c7ea81cf002e00641788bc50f0a1a7c9e441cf882e0e5c904966f064e073c981566f85de4c0a904c417072e03ec0c18177094a08d481183269fab0bac9048fd4acdb17ac4d4566b935e0db44b35665903e105c1cb870d1c8a35343c182eb05e24d0c909958300f6528469e55699d4a1ffa6aac1871aa93fbe33380112c563fbaaa0c65f22d94d0e3c182ef05e24d0a8acc6d103af208c58040758e42286201ec03d00ee14ec684407380e601d203bc3971d26084c0eb403d8d9e0bc4177878322b200f203ac07700ea0042a9fc6e10d5953f609c85e4a7fb17d46624e9d8cca07cc74e53e590420c429eac9ff1332286c44ac5ef11294eee13f82d4a5ef440c40d51d9870e3c6a8d1c787265543162d687a4a14316ec3d2508f801619dc67e50858f961f444ed802f139d41ee49e86f6a0e344045b981fd14922ab40c1835309da48b2810c02f20421bc437790f500c242f2810c02f0e1e1c4485e90f50ded236631d863911b13fa68c194fc9f9b39ac7c54fcb89aa48ba760c033006a45044734e978da622d2743c4590fd139fe48c8b0080df1a1c34282270b1214e40374dfd8cc21c3469dc7eb0d0a335e29c8b9c995711c40084ca3aa7e27ca646d30b102a157440b41a382a2068c0b74c8187362bb2403c53b0b211e8e03e847a8b331e6440285991005046620682ed100e1e8c08c801714ce1e145c08c45014a028419487b124013116176840d07b64b7402e8061050a185c5b24a8d87120ca2403c11914ce0bb420680c919460ca40ee87b11b26164a3d1c1190032005c533881d1046587c5688a8d218a1e8c6fe8ed48b331f2439389fe8233311408c8b650e321c34206859914ce201cac892dd00361994aae81d50f5e2ae2622c2ed02322d9482b8bf38cf21e122ccc11916ca299c2068b0b0e2e034466b90570f621a0c2cc4bad92c6282462289e0897f16442c9853b0e950466533881d10460bb42068ad1204204646c986130502096c1938bad07122fcc3c28e09097e471208cc11903622eb4632c6630f092b46304961e900f0bb420683a1211e0c9c1948de701960304403828100c62b443f6853d0fdd2b46176840d07420ca40608327211e379c065880703620a0440e8ad097e70bb40a5939108f633425d6c07700ea01cc00e4ad185da0e8419480c10196423c6f385c715a201dc039863d27f92b4617687851d3a19b4077814b25b9201e176840d15a12016403876d10092b468d190b894cf0bb420687ed0fde2b54585871902c244d40ea92dc923320741cd8dcd082e450c47284171b9a0e6c585867f2475239647284a9102e059c74348e588c6118481884af05160b52463c8211a863524842801c90e3065465540398f423f9c48e8233008d004e3118216802300747e693bb10e200e45d6801d1f9a4eec00a8013002223944638bf318ca3f2a472c039175a00747e6837d00722eb400e8fcd27762e84ab448d9803a3f3401c8bad11b2231c1be86c127761ea246cc8d900722eb400e8fcd0d82239201fc70d0cc23a5a01cc4c700260054008803f1122246401c801d1f9a4eec554956891231b3c44840398072231c108801d1f9a0054009801106ce299a567c28b05ad23e6389954091bb00747e68039118e4eec0098015002200fc26388f90e3a) (ReplayFast.packedGroup 6 0x27cc4fc80d52449173eae381950b9e193a912c0d313da27c43b18dce9edb03544f98f6d1ea2034c4f689f10ec6540440e922518b227e2a80c9f31eda034c06a89f10eca4d5c4fb921d03b61beca8093caa55b188c6384f6d9a0e4d5c4f780d5110e328c1a296851c0f27344ee89ef13e61aec4af80d313da592c0ca8f6d13f220744af89cd032a27cc45c893311ee571c32785e90be217b431286210fd62b147034f6d8c46193a683c6d3073e572436987a10089035668392ad26ae198406a90a704263db41cf95cf03b61b4c8e08daf18960a443448ab9267612dcb2c85c72cf15966b3a88289edb4ab49ab86611eda33f4a2b4f6da55a4d5c68380d5042627dc4f98979139a429c05a89ba8e2b4b1c19341518d92070c5a540d5a55a4d5c06a81d517020bc417581db02a21b3418ed21322190546956935701aa076c0238b81063a0bc418a82eb05da25e468381dd00c6070c06989ef0c2a525c38a89cd02a227cc4ee86c91eda269a9dfc2ed05e23af425c807282a306740b7811f02fa05427b6c95f06d231f206ad2ad0cc24d5c68389f32cb226ecb6880d5065e0c9c05182eb05de01cc4d393bf2d86032c0318fe31eda573c3438a4f0e2a1eb438e89cd268a1bb44fc56c393de27cc95693570ec61d94b3c8715139a20844fc872727722002b3cc6d3008a57229dfd2ad26ae27ccb2c89bb2da20c9c177832f014601cc17586610d9a1a1c5eb87111fc612dc25c96c3221a59d49df9678acb34ab49ab8d071b524e6c85482ed234e27344af9591073e0f5cb2c897881ab4ab49ab96d1065e0c9c05196d319220352b68c38907365b42b69c05d26ae5b4c1cd8def065e058e0b196d5895212bc15382d4ada74d5c17583b7139a5b446da8714ada327341db839f0e295b0e9ab816b226a0cbc175839b073e1c544e652ad9a0e5b0c617c6610e1a2b543f5816d00c60a349568c2ead9b198437a95af11fa46742a084f6ad9740bc4dd56c39a0e5b0cb64c6670d9a25447d6870d0232467434287f12676150474054918f425242b61c9f3103a27e43b1876501a627bc4f68727244a1ffa683d6c31a0e034c4f689ef2d925b2cb67881d2d9a27e2b67c7130fd62a9429c803ead9b1d8c3b292252b195b2e33087130da61a14343895109a60744a3c8072ad935b0c3898dcd0232341c06989ed00be5b2440e800b17921faab64c9cd13761d8c00989f8ad874d5c330870f1a0e034c4f689ef0ec61d94b61868b0a5e134c4f996c91e2627e2b64c66127d61bbc3a18c5f0021154630a853f012201f42a8892d0de55b1e31185d0ad874d5c0ea86610e1e5b0c2888d1300e55b0e3308c9b2b5d44ce31195689a0f199c68393570e1e1b3434286870a5e134c0ea807328f256ba683c6670ec61d9438986cd1c161a143438dfd0e3a1d0439e852f0a72208c4fc86f51a0e1fc44e6893111fa44cc5cc89a69a0f1c4c6e689cd023226ec33387630eca1bbc38e873d1a0e27e2abac6cd20f14f9e3b18d5aa62f4f9c9c881bd05f70bec0395215872248527bbc67b0b2d3b2698b8a22826b272436b96c7026a198417f868509ae3b2451196c10c1200147bb84f69d93198434381c3026a261c4e4857b1d9225b4afe957513b53b264e483ed0f1e198434381c3026a3b244c34135939219842bd8dc9136a5b24342868709ae13540e181d903a2018c03980c70b2617a43098a232b9a2b2409a96c2ad93272436b96c78df25684b62c87714455b0e1af896cad83198434286872b5e23f4b5fd0670aae1bc27e5c2ff1f965af2a89d51325e53f2e17f857b1862520c5c082fb00e62f347e556bd8cc2520c5c08f1f05f6135403956bbac763c7a3d1c07b0f455ae617683daaaef55dc4e456b7808a0902b5ad21d0fad20263118808ad671bc42ab86f494e71cfc53956b18de21bdc299851c9cef520c73b56af87162c6a828c46520a15ab6066816d0b255aae27794a1238957f64fc8e898b923a2209ac9f90b9204d4744c3a70f7504d609a899f198a276a66ec5e919ba3a2282dc5eb140a267c2f486d1073e2ba467b804520b617849aa84ed092d416e31786330b36416cafe801088f301ec03e8478a62b17ac5025225903a188c4fc4d87a62a15046c38119133e20748cc4d878da64a146c383a5073e5a4a6c3c6d3250a4c546da80452d5620a4b4982ed1fa649fc0ed865f0812361c1238cfb244a0b5ab55ccc11d2e267a98acde7262a33044c996ab13314c563fa8de7262a188cb568992a62b1fd498a96ad82320e7cb43c8291b694c56b4389988a83379c2f486150232150440e9315132226644c9899f2d57188cb43cc7f131d4c5698a8de70c2a150440e96870bd2221cb4796ab2d5e15c4b568bef12cd5abe4e78c8312c15ab66f385e90c2a5a1c2a09315110e2074b4796ab0ae22fbcb4d568fad1e2812b55c62313fe2584b54c623139e571c4ef56a7abfe282298acde70c2a150440e89ed13e627e43e48623262a0ea42e3889b16b227ba98acde713da18542a0881d13f227cc2f4862326295a96633898cad470f6c1ea817f08f54f369e689ccad4326344e78f4b12b55a267a58a048a834054b4485412d0e379c30a81190bd25a74b498bef0ae2273c4ef969fab8e27fab4ec9672d3731fc4ae5699969246a4b4ac46d08d600428d4cb49102e46a4b45c63b00215a264f985410bd2))))))) (q (q (q (q (q (ReplayFast.packedGroup 6 0x276c62e95d49a03134c03148e58cbe076c5138b0b0fca48ea1a5c0d50f1a286c3c889990f122864680834b13fe188c4728a1d1ca32074648434b8c3e046401780d30cbe1b343c28e51031a0d2c1788a8325d23e12472c8e50c3e04643118a1d103a29b47c68dd71e071b4c6254dd7902e0ad46eb8389191a3cbc3a7865f2ace344c9194dd7856a1edc366949f213a11ca472c39b082e208c96789ff0c4628748a18e9711ca3732680c0d50f1a286c3c889990f12286468086b70d9a1b4c50489811bae3c0c41189191f1a287450887b901fe555a781c0d50f2226643c48a190f1a286c68086cd1bae1b4c504811913863c0c84ec10b19f93c0e3b194469baf1b4c3668a090232270c3b1839b0712511a680c0d50f1a286c3c889990f12286408c89c30ec6375c5048d0107360e241cf94469a031d8c6804dd781aa1e3450d879113321e2450c811913861d8c6eb8d01908e34043db4dd781aa197c3c48a190f2226646e8c389073e559c18ecd130639340640e89d5042e287258cc7eb1e061fb253bca0121221404b634a3181aa1e2481c8a0081d30bbc178807281ab27cc06a938301d20bac4d38a7713de1ae451889cd06ce4482518c0d527064c9451889f914ee27bc07482eb134e105c40f91431f1a1fb44f88b0b02d64924afd4a3181aa4e0c07482eb05da29dc4f78765277233cc4f940e981aa28c44fc8a770f3e03a47f889ed0c4627bc3b187652b1928c65188a7701aa03a435b932527062c6468081db279628ac8904d0181aa1e7c53b86d501d130ae3f687ef161619fc89a4b19903e3e343f687170cfe3742518c0d50c824c949c18417139a29dc3cf80e90d6e1b54b2880d5270627749928417139a03a435b8a312276257a518cd530182427467e47938196525a074c793139a035499280e913e61c344f886f914ee27bc518881112f128c63c980d50f3e4c9407493830e2e3f7c53b963d03b647048518a2b073a4cda1ddc42d177503a63c989cd01aa4e0c0748fc112f20df453b89ef0ed61d8c1dd8cfd1516269a1ddc0d5264a4e0c074818d1f8225e43c98cfd085a035453b89ef0d824c949c18767134e4fbc80b89bb0e3a328c2068b6519a2382cb4140e994ee035451880d527064c943c98b19077610b43308a7713de328c3b380e927de30ac4dd40e98f264274074842d0775315630f8c5481d303549c180e9139a1e7c4af8a6122a530ae84e840d217233446808dd701420aac82b835703b6269c271d01712f10eee3c98b19185627e401789ed01aa19844f89325270652941ef8fdf0a4a0eec20689ba87771dac3b283bb0772093c27154a581aa198453b89ef194628c44f98793163230ac4fc802f213a273499293830fe25294aec868ca94b29dc4f780d527061d9c0ed8979204a405c4af89a70182525e1c38328917357643f844e384a2094c06a8a77146227cc4f788b9126623dc3b1812f025a3b4c420884d09c632da615ca7713de035433089f10e5e273499293830ec630ac5b296ca985729dc4f789f10e5e30aa58cc0d50cc242743c989cd264a4e0c030805d03ba10745a9832d0182028404f8b1912bd48960178616963317a462a86170c3e58e42d5479394ee03549929383082e1e4c3f687f113e6207c4fc92250cc227c4a4b806103ba2c62a4bca7713de1c9c615c0d5264a1d94615522581aa4e0c9928a7713de1e4c4f984170fda207c4fc87270fe21d940c68c2b950634344f6479381aa4e0c992879f0e321c5c3c9895f0e1a29dcb1e8a611ba2076c61589789ba327cc4f8841716334a3c19389a7072e2c6253bc0d5264a4e0c4f98dd1139a105c91281cf0e2e2c2c38c89790d8e25e453b83990f26032c17782eb05e20cbc039867f24264452912c9f301aa48949c1544f89a601ca53bc79f14ed489632f8a27244a25e299bca610f51489636386411a8224a44d34dd193e603546e889790d8e0df4890c6410f51422e25b8ab8818b0bc4062832c9ba3422c4fc802f01aa197c99293830d9e289c0ed870d1ba207dc89089bb05da311482b90f12b21448606a9383264a197c6e881e1144e1c5c0ed91c1134e0d9c3b587631aed37460ed86cf0cbe374455c508b88fe03543cf932527061d8c3fa882b14ce56144dd801313d93e36533870d21162b54005816d17912fa6062807294ef2984615895e831b1c6453540d593e603544fc8a7713ea06348908f8d26ae20743da96992352171c5f489ba9f1b3e344dd82ed1a9a06327c6d12101aa27e453b818d13ea48944af89cd266e33dcace9413103a3e3299bc9cd289e4fbc4fb90252cb5489689087a113e944860c686cd13e93db61c4932291871b2446140d594ee27344fa80d513e21c843b1902f18b226ec6f38df18c4627b253bc9f501aa27c47b689f9031a1b3453b935713ee0e6c3d086fb008a2774a528721061e1d746f8897894ef3db44fc89f501aa27c43b192cf14ed3db64fa818d1042197c36691a91692448253bcdcf13d906364fa950101aa27740c689f313de27c44118d8b13ed06364fa89ef1eda27cc06a95012cb227744bc86bd13e222e449987630f6e1ee42d68cb714ee138426f81e1292e3ad407f895f132201040c680dd179e48920c6c375020a040c0c69336acb325e406a89f1071e54244d3550193ea27344f78f6d12f203544f982c50d7a328cb25875ea44b) (ReplayFast.packedGroup 6 0x3e34ad786f1103e24f44eb82c519fa26c448883df09ee14c485e8f87268d29de2dc800b01aa1e243c8899b256a0d2c3b4876514422fcc39387211416284c32f870d14ed2fce00580d50f1228842dc879113364ad43b4876517e6284c386866114ef08ac53b95ae97e7002c06a8789144216e44e2879113361d8c78b8bf305d626c47c2c4451ab53c5e06a8789001628843b192ea97e7002c06a87890b721e444cd81dd256a105c6b18a0115062fcc3f84d638ec6173489945b9801603543c492b50b721c3450986790f22266c17681db13060d2c3b38d4d19fa282c4d8871f1a971af480b4c8d8e3e405a2dcc00b06964ad406a87890f22266c533876719360774176840d03b6260c0ea865f0cc245dc33d8a0b14264b7461780a5014216e440f92df251628822dcca130e3e20ac80b89b1128a11a42dc826a985f1adc35e868d03b6260a5e3d3a32cc2155c8334b35a34a2472573cd491a96358c008400b81aa1e44005935715ce207459a8def12de2eb46468c2f13122f1c56c838f08be18ec31c859d06aa334c40a4c8da3522d2481b4c2f869603543c889972a12265259ac00b01aa1e444c6834b15ce00bc4c985eb166a25546468ffb2b0d2cd6005935715ce20741a580d50f22171c908901515ae2634ac3896f175a39844614ae79e2e03543c8800b15ce25542e3899f0ec61d9461788010a860e9c59a843b13193c5e06a879100162b9c4aa85c709ea267c9ab8fb31f6a198436694909cc7382cb644c2f81aa1e443b1876501a63ed4685899295cf323406a87910016267c9ab834b15ce187c31189932c3e034c617865f0d9a35344b789510f4e583c2ef85e1298635140548f84991b16cc06a4ae781aa1e44005899f26ae1d8c57389932c3e4b3c4784ae781aa17ac06a87910016267c9ab834b0ec632344118def175a2b9a646c00b01aa1e44b524c2f933e587c967898b131a0b1421a88d2975b5b3c6174475874e211a18ecfb528a5002e18e800b01aa1e344f487a1008a11d44ec8e63175a26141cf81db2b92091c646828927952eb61a580d50f1a283435d87a11759398e23a80d500161e344f4831d0f4225ac2db804506920d2c7f789850d923f440178e6307123c5a7f7c65f073e076c5138247051632327e8c0d50f1a002c23a89d913d20c743d0896b06963db690e95c688eb0354005878d13d20c743d0896b06960e6c45a8475243a545c7a14475801603543c689e9063a0e6c45a8475141a0d2c63589850d923db2635c39b116a587c32f87a1008a0d240ed8a271a123edc7f78ab918d64ceca4596050ea13db618e839b116a002c06a878d13d211d4506865f069650f43dd87a112d616dc1a487630eca084478b82eb021e526c0ee8a150e4220042168b150e9a0d3c07c8f8500e6473405b84d329bd3c5e10887a1221a2cde26d8b3688eb1a3c23a431d801603543c689e906961b343698a0d130a0c7423a8f17073635b407f94572a12231c50a4f1781aa1e3400586d3130a1b3450686b713b22eb606a878d12d60dec020834b1696318c0e181e103ce3db4a2b447581a60d2c06a878d18b90c7636980470d9a034c00580d50f1a27a41a5831d08ea515c5d68f5b18bb4874a8b8c7e975b1b4c4c286cd141a27644828d1b138d11d664883a108e90c7664883a1063a11d617584991fcd0c7606a878d142a2614506834b2a12515a005c119063a1b34369800b01a6011c1d08c910b8e208c40e8fe718ba11d427b8bad224a2f225d6c0cb1fa111d6330870d1fbe3c5c23a851126ca2e0223ac7630eca1bbc38e8c10863b1e8402281d7063a0e2423a81db27961074646447588ea0c7417583890692539c85981f383e633f223acd41063b075c1a487a1008a11d45d6865f031a0c74646c1db203d2eb63d081d708ea1edc40e80450232254467d8c5c88eb002c1a4811912a211d440e839f18ba197c18e467189da495a23ac39f00160464ac28f8d08ea197c62e86710c3e04641cf87b50b5a0d6488e8c8d175a2742646c34b01aa32348659082a23b03544ba895312f6065488e4475a9b611d28c6c6231c6d31761a5905918ba463223ac00b0f6a0d242d68f8d2b0a0e7c1ac81190d0e2ae43448717096e3f7c88687ef0bd20d2c06a8dd708ea3234a2289be9baf26ac4d49573134519c67c681191bae29b223ac34b0ed61d8c23a83390ad603742d5861f0c8d0d2600d86652b69002e1a4866505de0754aae87af1856107c585800b0d150d2608c834906b21ebc1cd83891f1a03541a286cd01a61b4c1a58b5f191a19c44ba895312f625dc8e0c5eb2b8d32368418c8d085e26f42f591f88ce30d2c33890cb8ed61d8c5458c8daae626a25afc6d30d9a26fc4b189d112fa511481246718696274cad88f4686931b3436986b702320d2c5af86610cc619c433a810b249e4fc46e692010f5a1fac2f48c5d0692323487085ab0c3e03541a5876321960d2c08c944d0e3e47028fcc9b712b23fec4dc50cba19626aa8e0c34b24ca0d2c3b19431069631fc06a4c5d8fea39ac8fc4b5f8d9a046467e878505e201cc5af91c1103a1eb462e8e6b23f23334a2085a6a3f31d8c3b293aaa3830bc491991c1063647e43f751c1865e470420f8b0b0fd548ce33f83190fd947061978fdf00a23cbe269868a96bf105c4118b5f1b9a47e433f832e98bb1b4c366896d130e)) (q (ReplayFast.packedGroup 6 0x18664ab89550c32256280fc56b1ad206540f194331325399eb4985eb13252aae55589ba9cc7223c32f86d309da2ae40ed87a700e613bc94281e103fa1aac11391cf108e36bc2cd8e63103a1e14a3c82dd0152399c81b901e8a3f147c4de503790da50ec5c68cf4a03f268c4ed89b71f2e1bb280ecf6329153fae17582f1242624f27e8c505232d3e162de89589e9b1fb46c78b189e2f27ec2b889ee9bf7277c2b889dc9aef257c2b889609ac744642ca4cd7a77227e2622c2df06ba4d22609c00b27112fce4c9857113212c7e3118a468a3f262c4dd8f4b12b102ae055807281b303642f285e10aaa147c3348d4690db4f644da4791ad1e27e2079c815030e204a01dc0f300751e268dd89c10fa227f22dccdfb13f10d2e4d689d3207227f218fccd70fd50aee162898f0d925902137c821228d05de40b8463002103561758351163e05dc05b400f92de0de44a983610f163aac754835900da003c06a802f013625cc1798f1a81ab01b44b7878b001e26044bd80f10f2a471c4b9809b10da3adc159954f102a187c40f89850bde329c4bb40c585e647341a7400f88be114c4c3800112e5002e06a87910f12002c95a899b04de0aec20b800f05d64a32007c0c500164ad406a87890f22266c15d841704de0d2c0078717063e22a43458a130f06197c332917718560cb45058ff10142207c38f8a01188a358c510431f80164ad4007871700be031406a87890f22266c15d841704de59346bb88b8801f002c95a80d50f121e444cd82bb082e09bc2dc8783001e13dca628bf30c2d003e06a878900161e444cd85b905da0bc417787831426003c18f4afb8e423e12007c0c50016003c33e92b50e322c2c06a87890f22266c15d84170fc62a0c0b3816b14024e2c57d8a2118265554a244c1380e639e4a98881295f70d2c3908d628b73002c95a80d50f121e444cd82bb082e09bc96c83270732564459a85b915f52cd638686611152531445c4afb81aa1e243c8800b133609bc95a8a13001e2c2c89a831e801f002c95a80d50f121e444cd82bb082e3fac06282bb01aa1e243c8800b13364ad41a58a210e42358c5009291011e003c32f9402818b002c95a80d50f121e444cd82bb04de03141a545b99e9a299a18fc34b001603543c48a130f22266c95a82bb2286288439089b10ec63e144e240c59f5a284c20b83490b721c5c58580c522ee01cc34484b7251e0c7c57d8982863f105c5188045063d2bee4d8821129ca24f685586ac8b731a1c346866317ba1fc218fc417072e4f2c19395c90f06073c34342bb801603543c492b50f22266c18f82eb069609bc15d841f16163f7c2dc89d707be25a47798983070a439449e85cb15f516e69bc80c122ee1a2c34384d3166a01ca15dc0d50f121e44005899b063e0bac1a592b50b7242444eb826f121623349e5832d064e260c1ac8387058a25a45309591032a304c4e29025091a0aec21983e307ca139c3284c1394ce2d34415493d801603543c489d712d2065453092b50f22266c2dc90910c950c7e00592b501aa1e243c8899b0b7209bc18f8b0b182635dc19688b90d1645dc060893c9aef2c2c3c1868b224a1fc2609c00b256a0c7c585826f01aa1e243c8899b1fbe304c3c182ef05e2513c3454c1381aa1e2400589b1182603543c4800b1362275c3c8899b256a10344e283df069609bc2dc9091063e2c2c34584c513ce571c4b48d771c4740144c14d7781aa002c3c485af256a1e444cd85b9212209bc7118ff49827002c06a878913ae1e444cd92b5081a271421783df04de197c8bb8a0b120a260c8c58969032a0d942444bf3883e017438684f7115244d453bc2ef277d0c7e06a87890f22002c4cd826f256a107c18f8a31127b25a400580d50f1224f44f34a31873a48ea49ec0d50f12002c1a592b50f22266c2dc90910ce3571c4eb431f801603543c489b1256a1e444cd85b913ae0c7c3388a3114410c7e00580d50f12275c1a58983058a1e444cd826f00be0c7c4d8467180164ad4338871d01aa1e241a58791133609bc20f80c50b7242440659057065a0bbc4f389d713060b148bb86c918fe30d430f86f910361a1c9858d550da919c600580d50f12275c4c1901d069516e6017882b2b090c7e4b483b32152271421788d284df002c95a8a77005e16e406a87890f22266c0ed867104de0bac67e8b8122ee19e4a7380f7063e0c8c3f880ab02c20534488c63b272909be06a878900161e444cd81db13060d2c50586bd04de1d9c80b89b08ce3002c06a87890f22266c0ea826f256a29dc0ed8983069635346a082f100e6484c88a923313ce207c46189d684df002c06a87890f22266c0ea834b0e3a2444509871f1416197c137893d0ce2494236cc6d9186924f600580d50f121e444cd834b0e3a2444509871f1a82282a137c00b01aa1e241a5871d1222284c38f8a0b0cbe1e444cd826f19fa26c2137c0d50f12002c3c8899b03b6260c1a592b50e3a2444509871f141629dc84089d7058a01e403e865f0e4616e44e281d51216251c3b58763085e0d8c13786df0d6a304c469829f0126484a137c0d50f12002c3c8899b03b6260c95a834b0e3a2444509871f141629dc84089d706c6077416d81d50b7209bc4e2876b0ec60adc0f08d769223002c95a8a77005e03543c485b9138a1e444cd81db130607741a5870d0cc2) (ReplayFast.packedGroup 6 0x6cc55c4bd18d9a2a5403985610bbe13b4b374a958cd219ac03943d1805e32a4069923307a2143c039866b152a1fc4b0f8bd11b1e4d0c3c25233995257d254acca901a600bc29986cd07a32a54a7783d12259473e2768e46952b155c3a8954700f22a54b15518b82d20a341928420995332a430494550c124252654c6090b86462a568cca9005e1f3c6f385c3195200bc93b87cf15a2379c8c5c591109604fc26b8b0b233d3d4e4cb87c7133d3c567af8de69deb0ea48e74ca98f123c547388e6319511a9640b8b470d4a11b40084e719ce23bd450a4ca99e2a1e243b68119103a0c340528f53140e26b44e9918b048a32a28c5c7891e2a45fe40e82ae9ea71e2478a87cd103a02944d489fb1ea609148bf430d903a0c3470e84590a7a4722846c3db272209aa157d1991b261c6484640a585e611a448688150aba527c3a79171055e25141ee8411014a052a8bfc7cd2a1225ea78ad3a9142e1f345024ca98d1e416406993a91ea61dd4654897f132e285c0f3881d22fe405a654c68f01a6462a545c79d13aa26644c08a11167a0b7c0f38f150caa28745458695103a32a28bfc71d22fe20528ddcd83132d465e4c682df2161462e3e6871f1f3b3e744ef5177856208328a3d44318fd44966c589fca23b002c04d868f257a55c442a89b9222b50d44de50cb81ba4502858cd8313a542ae3ce945897331e74347898d133e3ed45cc4d9988760b141ae8d98a12310ec24350839e96257283bc1c31571235636988d4a06f2bd4b46501f8c4658227cec8c312f53e4e6fa8cc49eeb331403f4f6f92ce266460489c29ecf0dc418346379ece256c31b89549ecf3d9c1ba837112e93d9e4c6837b12dd215600589f913de1e649c4449189222154aed4beb9f1e2faa7a9c9ff0f9a284278bd21d2d253bd63e68a0280ff01fc4e64c23939a256c611898c9d0326644aa8ffb131d088e11189f29ccf1bec6e94e5792ce362c4b24d778e861d140084d3d943627644b58ccdab8e27a2644cf6713a930fe717942e97e719545e4c79d202e514c4a98f4b12f52bd698a89f895d7257c4b3896112da17f62f5943481f70914330870d0b0a1b3407d80d30bfa2eb440e87ad155728a453fc70d0cc224d401f8ef50ddd28a62d185a7030a395c31e85550ddd17f607d85850cc204647c6881d0f5a33345c08cfd0b46169c178907681f71614366870d0b862f845c0881d01f642549968e3502322f2207dc6cd0cc2135478c80a720be0bd40de80fb0dea1bc403c8c888b0b1c341228fad0b0a17e42e187bb17020c540d98f6f255e0014b6045f98cc21c343428fad12a24cec08c8e808b0b198438686851f5a135426984b912a20464b664245911e1b4c9428043048a198c02285850bf21c347d6868509a612e4b664585848a198c447804301a65a143699285008a17e430c85fd111e1b4c94296850086034c1228663008a17e41a285850efe35dc2b88bf31bf627fc4e7856b032a0dc461f81e30c9e03740e1861f1ea61a222c2c6d3250a223c1a296850086034c1228663008a17e469e86190016399c2c2896712c21c7c2f58f931ea25a74aa1862115d51b762f596928b0b3d2c05c89ff13be161438f856b0d76131451445f98da633ec1cf961c848b09142fc461993de3c5c29a4245848a1b4c44786611f5a52fca3c89508bf318642fc824500861b4c44788d52ade1b7246ac66515e91b763fa9685008617e4122888f01a6083c039807d00f20aac278863d26aa49545554619808617e46838245111e034c369928519ea20743db822715721994107956f11a917e6447804301a65a1436992851ea2372440e85ad0bf21b743cc86188dbb27444f0896313f628244f7856b032a50ca2fcc24503ea01cc17b8b811ea220746e4888f0086034cb4286d3250a18649d485f88c332f34502896d13d617acb4645f9872609140fa80730e9a10b417b8b8100864eaa122d6850da617e49428393008a09148f982a70dba42c403945f98bf2223c02180d30da64a146838a7f0c3226a44ab8f4b1311186636992852d0a010c6838e070bf229fc44780d3008a254430c81c304820ae4b508f75132a266473095f3131d3dd67ba89592b4a2fb27bac1951e962f6c4de4e07a87656644c64619ad42361c1a286189b0f27fc4b38c519e96266230ccd69001618640f1901f131d2aae95880d3281d29fe3699285111e5a1455545fd99460d1470345f9911e010c06996850da64a142a08f750cca19840399199103a17f42fc93cc8bfb03dc62845f9911e034c08c8d3d103a361c7c989ff117a23ec49b89cf12c227ec502871f14fe18a431396a90bf217f456295f32af929fe50293a914fe27ea7c9c88f01a617ac7a58f9312ce188cb4d4d87932617ac6c34f93903a5a3a7bac88f0da651e457a80729a7b25944fe8f4b132d14d64b189fb19e22652021c88f0cbe010ca3c85350f4e01ca29ac0431cc6046444786d30a82197c942801b09da391c66486b12b0214d469e4e63903a5a6229ac65f2d921c3426985351f3a14fa69ed01d0ea201ec69e40438cbe5a143699285111e398c3588ef12b022924021804512a23fbc80e85ab1a8e01cc05387849cc7223c36992850cbe13b455c81c303b6398c2778d11008a59fc1ac8393155635a438e800b068a3dd430c81e31332262c4c4898f085e407c01786ed1f25))) (q (q (ReplayFast.packedGroup 6 0x3c458d89c31d6a1b4c023809b05d612620cbc9af01d6287435b80811482034c4ff8a09032e270c2228598832f38c44d78999074e03d40408a411412065c4c08047276219840f3835d28f2432c94d45998c461662718c3a705da10041948ac781823a7464d40eb943a03d40408d611e563b9c0408a41001627cc06989ff143635842fa89d51cee49e456389990c3e16940758e3119362c4c4e15279943a03d49d54f2b9cee3cac30f8cac9e5702045048a4101a6166450e4e77958e2664216946d01e22c52563c9d5143a020452080d313fe3cac4f94a41a4f24cdc4cc8a41135e39dc4ea835b158e020450492851302079c98452798da639dc4ea8ac7266e266452089af0102260450481e706b649e2984ca0924f31e748bfd14101ba3c6273bcac7148226bc99b8999010228243ce85c9074e453c50e921114361e3c3dd86b70da61354a1493b124f239da8b5c0cd0c16164a563cac7143648445638a1b18624cdc4cc8a41010227544d789811412079c3ce957b20de45fc8b54ac7958e02b45d84ac797624cdc4cc878f148226bc618898106ba0b7c0668ac7229e401c4ea4ac7948202045049337133230c43c79321261226bc4c08999276238c47f1868b03862b1a6b0ca1b0f86358401789fea66f4c941d085c91b5d4c9602393059b763242520c5c9260a4c945208998a64b4c1476c83950b9202040788cad149a38d42ac84f1264a35b49018fe5008e32fa992d3050b9238d465683950f764c947f28cbf0da6011a992ca1d01ea172407883950f762bb458d8a1b13864c563c786d300014c2e0679378a60b0204979c0f11e314bae2e487baa4f303ac78c9308a49317bc67c4ca18c3614c429e86ef194228a28f5c3a71ad943beaf18998a017402c2078a811b261faa805c7ef0c263d82795d00b1435366e2e480d90c12001406694ea81031b3404085c71b363b0e40e87b49b37171c3da87a11332286c040802f13fe1f0c4108e5b13a9355607591ea8103020436687a08103020465dc5c7189f0e9c2a14081a466197c1d488b70b8e02045d3c5c715ad02064cc8a1d01ea1ebc5d389ff0102270c8b38a1b188f161406c408181025aac9cc84ed2c512e9e4d7899913aa0d6c8b582df143a1f247c54aad803613b488640f580da286450e87990f3628244d780f5116f0e542e38cad149a13bc2268187116e1e0c65d444d8e9a113245bc5c7149a13bc656818719762ab417a82f71aa903d650e879b135e1e64504806d143203d445b865f0d9a2a54462846724912316af094b32942231254aca6308ba2a5245bca1d0f32282432f88b6952b1ac4b3788c5869a385245bca1d0f3633f44d740f581ea27cc4f289670b6e28743cd89af0f3228240368a19116e23141c482eb19ee2c547ca874d21ca128c4c080dd01f2080c54a807323ce010400880b71de20774a9884d300c624fc4ea8b6786f63caa49fc4150949231650e806d143222dc07a89f313ca259c2db879b135e1e6450487710ec6266405c81970cbe1b346238c4f1e3d22de4b38a1d0f32282427680f50f3626bc0368a190d9a197c5b98ab9038622dc2cf8d9b162a368a45bc0f513e628743cd89af0f3228240368a190ee6150c5b4835903c6266207aca1d0f32282407a806d0d9a2862226d2130b42366a07aca1d0f32282432f8a1d0f3228240368a190b861e6c4d7844d01ee169c55d855905ee1eec1c9898113ca0e544b38041071e27541ac8867174e03d405685bd16cd219e0c395e0889b28740368a190b861e6c4d7879914122a54b5596292426080c357844d157622dc6cd444d943a1e6c4d7806d1432170c3dd8395072626044f2896700820e3c4ea835901ba16f47954413998a27520cbc9f3110e259c20986d1032d104e20982ff13e6259c2268847143650dc7a589ff2c3e4f6a0cbc0d3032d11364f98a1d13aa016c1228a1a88270bfc1d483a512ce50ac4f992491bce065e7a589fe813f034c3dd80d9005e2b44b2684130b2217a404f8a1714462874974899e813f034c3dd964d0b2217a42ca80d9005e1ee44148daf08261adc0cb809f011a305c996845b0f2a078493c945b2719027e2298b1b013e3b0a0cbc02f25664e94069964d0b22460c13985e908fe036456890ef142224fc4628a151e1e26b44cb878f198620043eb932d07fa1134225870501fa29e441b862710ce065c32650ef8bd21adc06c8ad121de2834504899525d31bec97950ef8caa00bc95993a501b24d74a29878f27621bec67c441381a61eecb2685912306036401787b910524ba420981dd18762dec95990ef01194ba606c802f26b14af60679000a55f31c49578be4a56b0e9441452af8c3e136c8e24e079c0e255c4c48371134548be4c6843b133d3fae7f585e7260a48ba945c5c90752226a5ecc5c701de2f6292bd67101a544b600587d69fd7006403d965299531e0c0a4c2ef1fd5036606c860d0c1e2a0c65480d3005e587c366865f0e321a140e9878502925284ac184b717b90526017912d096e0524ac1512da25a01cc05485e6a4ab25947c78996a493275450e9375138540c625784a702f240c291dc65f2c1d48ce2e3854297a3002c04d92bd138222744e143d18726226a06cd2cf07a232a4069802f2c3e197c7848d130f0a02a42f285e101b23b5402f957487a332a406983d117a2006c54a86cd0f0a) (ReplayFast.packedGroup 6 0x1354053905f17ee06f485e8bcb0ded0bc65c082eb1a0e2e0417782f100e63f8c23e80d109aa170c2ca447d8e1a007c5c082ed05d611f437c88c718990f1e7148d5d243a375c1e3834516be47e44c2842f1fb6254a5afce291aba48741a28b5f120a47e21e3c00b136e0f1c4ec4e299c7e256c4ba83691345357650d89c312ce27549fa8fda9a2727dcacf89ba99e7344cb3b4c4d801648749b38c059c5e1f5a601c6bd19b511f63308c9b1fc61c3c23e80d118060e6c109832f0d063992601c47d1fc61c34592c8290b863cc433e8e349583002c86096b4952b188c4bd4a418c46258223ec00b0e1a007c86086f90cc2487467e87d72566288c50693932ada200217ed25f13dd05962578a410951031e3938c10803f1c4401787e1003e031c0b282fd08f9031e00f866119fa031a1e3d0f3189a2732063c01f0fc21c440b283c7018e0bf432043c7805e5002063c165018e007c3f087110cc20bf46899567001601cca05861f078e28644fa89e714c317ec63f42fd8cc22c9409e4165803e1f843888164818f007c38687e10e22287c4d980c7001627dc2d89515141a059633081650a36502c276948f2842588a0b2c661027b03a43c240c78e1a1f8450f8a1b003e1c447f19183164a51cc06886830b2627a49158ac10d8a593c4ec401f827a19840b2801f0e221f8459282a923063f8c366878518160bf40639260827b007c7f18d5d027921ae87589b8827b00bc330801f0e221f8459282a926221c34968813d24ba4d0497f94291d222e5c4b9413d8e22007c8c181650d9e04f46058d4c827b1c443f0801f164a460c0b28fe30cc23e84039813d018e521c2c9859b212e5582154cf0904ea01ca00fc02f0e1a1f8470486f918060aa450f89c5003e266a154ca6102ca00bc38687e10e221be433086cd19e621ac7d58f09055255ac3c28a95071e3dcc7149213281618ccb2f42a98df21c3401787e10016382415486f9005e1f84abb887718093eae0058fab2aee30cc005879b09664e222c0c5811f5e53d27d5ca23267a1e6c4d9486b8df21c343f0802f02ca298433087110d9a33cc7048fe32cba007409c87850c66502c2f08ab9245a17a40e1912d10d52f6644d92b515ad2986601800b005e1c343f08e090df24a0453081650fc21c4433086cd17b233ccaf0801d2c2a585cb11967d0a36368a679c5190e7e41eca594a6198061c3437c8cf314c2495c50f4fa18a3243a2679c02f19e5300e017870d0df2300c679c99f133a30162598990980700bc386879f001605943f08a6113ee4a942d88c0316623e844b54b31872241c2530c02f0e1a002c3f08e090df24ae20b2c02f0e1a1f847f1870f0df230148098fab0f3e4b440b28a6114be258c4ca837927d1059637c816513de28342598a0e82cb1ae459890cb0d721e7c96888251c121be48048cf3085a05941d184b310a94026a0487d882cb1be40b282b92011432e35c92d4a0271e7c9688fab202635743cf8a0d25a225ac2df8a5ea027404c4c58d5d1c1e2562809c877132a297c2d6916b29f13eae9788a1a980b00bc38687e11fc630146ae800b01a627d450f8a21138a266c2fd8faa9abb17148b54c05980a35727c2cf851371357638687e10df2034caac4c178e9a45240394c058e1a1f8438886f923063014aac85c3182e3572602c7110fc22c948c1870d1fc601f460284f10b864984a3a82752791301637c955895832b0460282ef00e53cae09e80729c13573472789c69bcb25548b38958964b146c26a8fe890f7002c8f14135826a267a3f0c7e12026379a3f0d0131c1200bc3868d1b25a23cac7f186f90cc21f8409f83df1bca061c865960310f62c9498b50cb830e0f7c865939116232c4400850cb8bae0bec1e686f7056a523a6f2c3df07b20f5c17d8265291d1f866f296310fc1404e7f1813f0e22404a704cd1b0e1a4b447958fe3027e1c4450f8e0913ee404e8c185e50a363ffe17d8b809c1338244ce4c03980626ca704c13f1ffe26cc5888e089fff16c46014e09827e0bcc82880111c12119c0b683dd0dca53f2795cfe3027e3caca65816d0bc13cae7f1813f15e60bec388870d28ee3cac039805102d63ffa795d4770a32179c0b0814700c6142403944c18b1e13048c142fb85f20bea76bc9810d96279275cc6231d713a763f68e778a7a12a425381670516018a718c667121259d25d2cba524a12b1e20b81cf0fd92a2e8a1853d0fd906ee3c18353037642ca520c2a723cd1ef60679143073246e48b08d928b33197c24cc6cf039e3f02075c71709ae184429f40818b8e12644d78dc901d612644d7839515da020452081968933166450e80eb0102290406989ff0932208c81c89d48933166450e8081141212643de835907520e841d3898113aa079c87744998d6e03ac520808114121ee48098b89093116660758a410102282440e87b51dae1ee48098b890d6e26bc24cc3a7175a2a2a075c0eb0f4226645c79285072a0e9c4d782df0b3103ae36980eb093226bc7ad89d5148227cc04080d313fe286c6b0804727fa26641d0859905ce270c9cd805f158e40022ccc0811412279452089f301a627fc50d8d61135e27544c093fd13320e841b181e7008e16bc596808114121e7405692370249126607591eb010229046e4819781e20e5402394e71fce4a6a075ca41001603d407583a7032e)) (q (ReplayFast.packedGroup 6 0x1fd47734a538192294a238d05908e13a7e3c783089d030d6c8484e398fea4dfa718d2b12555387e01794b09b8b002c9ad4c2f8d7230ba63cc36f18f132d60058cb49a4b1cf471848d580362352691c02f1a4531b63e28c6c82270b8408948bf8f1a22fa5dcc2f51771339e0a0961898ef339c17d479385d61e4a61bd1c92b792d2e179905085ef0bac8ec414f8e7a31da064c2f5029d01ce0648072827704ec0394141828201ca07bc0f700e502fe05f80728187030c03940c1818201ca0a3c14700e502a605480728147028c03940a7814e01ca050c0a100e5053e17b80728127024c03940198032053a0a5c0190295005e00b814e8e9b005c0a5447192fa258c4f08a09169627420f9c2eb08e218ec31c86df03e511c61758c3708e207ce1a8874d03e511c623886de986f30dc07b92e319f9314e4b58c4d930a48644f44c379842011403e807b2aba0bac5a885a51c2a42cc0ed83270b9636d43d690d098430bac8ec80f1123a11c423792291ec63854ab38209282e01ca5e5c00b0f49185630a8a08970b07448834b259496185699586c113010b6e0ad8fe30e1a286c50f8a0d0d720b6c4ec861500164cac560c37d06fe0d9c1b9898512d626cc4ce80cb1aa5224e2f58dc48c2b1c3416d89d902b6287c50d8a0d0d7218542d685c50e97454c4b54615803e3f8c387870d0cc238d426a86150f0a2fdc7ff84f117962b0216dc2db0e1a056c50d8a0d1fc61c3c37c8b250e3a55b444985e90e9619843c2801f0e1e3eec5fb8fff09e22b06560863923e12c9650f86b91841224e3868a1b0cc21c74ab687851126187c6e592951a4a118c56085a30b5617142b64ac1803e1c3c33090bd204206f437b4893abce287a3a5c5ad0b8a1d2a16dc70d02b60b6c50f474b943e1ae496a8a5f296e4b44068938a85b7286c8658a0c82b7157c0ad86d305e2007c386928505b61d2a18ec31d12d91d2e4ce8a0313ee3d2c4b54615a61e545ca3442db8e1a007c2af921d05e21be456088c705b50a6e4e7829b12c1157e0ad86d305e2007c3878661250a170c9968dc909aa3c64a15878520222fda09acfcb0269068e3ff92f52665056e0ad870d1fc6068c59280c482b73f8c02980c5071e170c71a867d0f75031600580530e1a068c17887111fc61c3c37c855f143628344c2956d1ee21af4a9a838f08a64a0c8d0815b018a12922b7c08112cd157e37c870d003e068c560431d92ba29047a4419983460bc44cf870d14461e3c00f86f91d9105be59c89fa81af281486a89f880ab16dc596405380a6068c959870d003e43049d381a320b24acc17880550ece1e3c4cf831d132901560d1870d00a64acc00f90c105e21be404d80552d6a200c00f8fe30b8638d433e96bd1709014e02981a325661c3400f82f10e223f8c38786f90cc210b4449874b186e185462691a11a5a314c78f8da32676006425b80d700aa066470f84a502de1ec4a3341998ade487400586f902b606649c282650dc600742af861f19f2286c4fb8c7f13d1015602a8a229c3f1c443878661234234b42558f1f05aa38e4151933b0ded30de3a58893085a014c0d182f1003e1c447f1870f0e1a198433e8c372342314c93a815b03320f5c9c282fb04ca1b9400e84e921a5314e16a8e39054601f403c83d50dee18f42b694ba986f4acc626474b912610b402981a325660bc400f87111fc61c3c386819d186e1d2c626c00b243a4474aaf474b874e468425296d505aa0a8c3d683d90e96496a61bc05318670e9c5c7489383464acc386801f05e21be4449925d28c630cc6298dd5088a1e3c4c548938e1e014c21681a305e2007c38686f90cc2468469690591126286c506956d184330644f44893a0b2430402a889313323ed460c898e91271e3c3eb85e928f2170c7dd905e80ab4304a89899e80a71c3400f81a321820bc437c905900a611f458788930e1a068c37c801f05e241640298b0f08fa1e3c924950680a74acc8608055186e30849598c4d141226644c08053135d313661b8c4d12e2403c4d54c4d9c3e2e644ca4c37a5665032610cfa510012c3eb098a2288fb48bc4c444239a8e2ae20d1c70d003e11f417886f90346231c21148d9939e15c44e644238d6e4874211808105b6546230cc99519de274216dc00b1d6e0b6a211d21d068a108c50d89e913b23fec4b54423a43a002c74082db9baa273a0d1c2f103460b6c3dd87b510420eac040870d003e11f490e800b0df241642118993140633bc4e74423884637544ec44239baa30da1e3ce9f0b450b6e0d1870d003e11f417886f90cc2171c3c288c705b61eb41e38c4d05f6108c2b692288847231c386801f243a002c7f186f9152611b409b86e3161e34f21e3c01f0e1e198403e87451842368c78f95390972412a16dc01f08fa0bc42e388c70c32068c1d5871105b619843c2870d0df235243db83c705f2082c1a1846b0e8a099415b434391b2579400e41a386861c3400f847d0c2a0bc47f1866115ce171c41087b11992539c21181a29d6f3adc67789929d6f002c6ea4e8199de3a02732c9d9032a25aa1a1cae71c7e1c3400f847d0c2a0bc47f1866119921e1413a842305ee01cc1a18f1f0f5e065c0d1c0d7034601e423880f91d6d0d0e33e84b70f760d0c2d34e3f90422b626ebcc1927f52d7e9ea89d488fb007c7f1870f0cc21e142e18e351e32) (q (ReplayFast.packedGroup 6 0x1e0417480b092b3169c2d180ef1aaa59ba4a8c4ed0191116e22d845d0021227e175889e8fab483c17b447588ea05f43a64475a83605f40a544238d9e3fc20abc39320e1031e063865f0d9a270c4ac89c9084626843ea800b02ae11d44e3886b12a2270c4ac89c913721f542fe89ba92b326e421189a1018e1b349f289b71386055c45b8fca92a326f44378425138121be00f8bc916c61a1a23ac9c31372031c36687d51376055c4a880d92229108e06386cd17a20cc40638423138e075cb428aad1819108e0638bd10cbe1f540058973074a3a5c4e4842318d6289c4de86f92491108e063865f08ea256419887d51376262c437842292e7270c0638475137215ac3ea89bb12b216cc1988973155a58b40208c0d069221948864c0d818e197c3ea8ab9038611d44ac89bb29ea262a5e8cc4508eb11d43d0898a88eb30344e38475181a271c06385c70f6a20744e4879b066239acb3882ff0faa16145e84c0d98663032642d5371a2130364db815719091f563ea89c29793199c15447d5979226dc3ea8c0c9793031c3668bc918c70e945814bc99372270c2b587d51f0a25644b980412c5a031c32f86cd0b865aac43296288fab031c45b80c70b92313c3ea898b02ae26dc5e489c710d633125e4c0c70b922f2468f89c8979326dc4d080c7251625cc4e182c50faa262c74083df1b362f223eac0c70faa4a2c99247d58faa0e6c622c9b7138630364ac815721a122be2e1909e8fab159406345ed86f6318a1ffcd5106ad0a56729807282af270c06387d51392055c1ff85ff138e17b44de80d902b31b342c241578bd2031c0a986010be2055c0ac89c7137a4b3c06c89b70cce29a43c28dc3019203a44d08e6b052a262a3eacc45137617a401789bd0bde271c40e86458fd607c43f7451f8d92336a1ffc3ff136e31144dd80c70a3e1724627451f92b231144dd851f12e626e4b168f850ad617a4898451f8fea31144dd87d5018d0ffe4dc8c451376031c2b58c0d07fe4a2c2e488af0c8a147a457c0c72c5a4be439089c10cce15ac4b98cdb0df21cb438e88af124e23ac52a88350d9a150c688868704e60e84847c1af03bd0ffe62289bb0fea031c4ac8f8507fe1f56368942a87ff15ac457892712e658b466d837b00820b140ca810721ee240413d83050faa0ffa322c47f0fea31144dd80c71f0a19149458973008e22dc98282c5134239ac59e848a981b1cac606962d25f13036313856b018e4a2c4ac8f8518193116063857b0bd64fb44de819901b1147e31495dc83331b344a840c7818e034c4de89bb0bd6270c28f8199136e26e40638fcb110e065e2e381968a3f270c0cc89b7134231144dc80c7137616bc06989bd0bd626fc2b8800b0d7615ac28f857f110e13144b9917f058a0314330875f0d161c74a424c459372031c4dd85af01a626f42f585710016270c2b58c4520a3171c773c583015a0e8476cce0524b531164e18199018e26ec06989bd0bd63b9a5e4d039137906660cc89c290df070ca7a4199937226fc35d80c71376034c4de90510bfa272441088c7138219546c5871f138e06646f78e7f071e2f244d04199937e031c4dd8d8b138e034c4de85fd139220848288e971cfe147a063c199018e0e3c4e1905113723e142b5886f0b8638fc5768c45139121be0cc80c7071e2c0a063c9b710de06641c480c72936170c04f40c793863b644e380c7008e26e44de85ef2aa63f2e4ac8f851ff53b660cc82eb170203647e589c9103a567484793f890df06642e1913d005e26f443789c7103a3b6495391d9a65a135488e486f90de262a8e4c18b197d44f64db80c712e6270c4df89b90d86272439392f8a23b03dc78c507b81ee48020ccc0c7137e270c0cc907b136e25cc4d083630d7a079c4dc9325227a256283dc5c303320e6c4dc89c30ad641447c2934513922c0c5768c45a0f6271c64f89bc833326fc06389731342270c4c58199139231144db905112b21af44dc8f850ad6170c897932c8333262c01789bd0332207441089c710df1e3ca049188833344742e487f51342031c8bf81991a92562c27885a30b4e21bc31d94ff0e8a4f1a8bfc9bf12e6270c35e92211381447606389731342262c1ae89bf03ce1e742e19107a2fe4cb2063c9c321e60e7c4c5888f138e1e3c1d2940910d643bc4df80c7005e46244de40c793421e7406350f38da62c0a063c0c7139143be2e18dc8a1d358746a990a521c7198c03950d1ab8e26e2865cea72389425e78c8594a12313149965051937e270c84880d320a23d6c4e45051937a1e64828509193860e9c4df914f0b9227243cc872724222e3c435907b1a1626f283dc09f011a2c8c0ad86610bae417ead795f6a0a3188c825c7272ad100162e4916b01b2366ca11800514d2462c0478faca027538c0694fcb937a26fc23f8ea50c461e640d147899f961e22435c9c71c1200bc71747cf9d4a4aec3e587f50f9e404c43550218c124e02435c9c30eca21aa809c6090f3e16b42df8549000a256428980cd14d24e02808c0e90659403e2888ebc90df18e431d886ea013117c1c584a6a00f18a48714fcb805e1f3a7d7cfe32cf53eae29d871a9f4300f47e04f73830a48127b8cfbb01853cce37d8f329e93207440a4f098ad6286a773cf8523f13b263c79006832f22dc0cb42a18f1e0a82052c02f01492fde0178bf69d6f) (ReplayFast.packedGroup 6 0x42749d28a1d005e15bc50489d506f602047b792ab23e10ba62b789e50b7a00bc4ff85ef23a209bc30f8c6713a90b262b789e5274a28746c4802f13fe17bc5088a090caa02044a188c9120e1c7456889af0f3a0b2422182112c6e47ec3d68eeb0016328c79a857105d13cd62f7912c9dd749cc9558c9b14a3438c3efc6730b290b2635b82c908871b4c4c042c98e3a4e9450e826f018e11fc504879d14221cc439989e50ade241c6c4804103ce0da452887df0e062ccc22182c904412946005878f0b864d144cc47df8e3a4e9450e826f018e284450486550f3a362401789ff0bde2b44528857113e6170c9a287de9c9f117c8204d89941a286c38f8a149a4328746bf86cd141d2f26ab68a0c955b1b345564a418e3a4e942768ef0927f00bc0698157082b227c01285c31bce393c20a45e38d9a3baa20ac5c31bce031c06987d30016171c3ed87d707be1be420a8e7b26be178c54680ff0cbe42bc34244158b86379c0698667127d0c7637d830e804b0c744ff85c313da227c0058ce3004a27f218ec89f0b86171c2d68bc9063a25b4520896718fe257a18ec5ad0b8610544f98b2d063a314220ac5ad0b86171c44f8bc9032213146908f430c3e261c36480410b8627e42b585c70b5a3d2c59684fd133e02b426d82eb0712557454694ad0656070c2d590f701ee276c26180ff082a41e2690c56b193d2f264ee895d1e962cb44c7831d815a460454641918016161c9804025913e171c18e85ad12f627fc4ef86c90ad63d7444f85c7063a16b44ff89df0ad619440c8866111f625ec10d84c5099a2f244c98cc917de0dd40128ac9018d2f2633087d32182227c2e1800b01fe57a251fd68d13d524fe2e180d31b1221ba44fc7d30b8658c4a1b8bc928c21c8451f8d208bc70e3c2f1807b01f2227a2f1c2eb071e034c05b85e308b6128c00845e385d60e3c6f3807d0c5e13bc2d590e523ce24fc1a685570bc656447688415151924fe1c78de7127e1b3492093309a4337d46f380c70fa658c4376947097931f4c2e18c0b1bea379c06380d32c6217a40058bc928e21e6c548809a9793170c0698d891a421d044e090ed179136262e195f49a43199c35791cf0d5a080c2cd93d71aa1302e3e98df51b12379c063963101a6055ca3884450f3650dc605889d28c1302e6fa8de7018e51c4222879b01a61b443df85e90cce59743c289c10bc2177ca9c85190a2602a40088c0b1a424f0a6c4c0d30da2050c63588289523199c3c295f5029128fe3e985c32c6237d40698157147e17ec2e18df501a6055c4bc8f3513e61b24b25949b28c255e46c44a3f8bf625e43e996311bea379c06380d31e6a002c04d865f0d9a21bca3080f52c9655e43648d888ea71d4c9c885e10bca15540084753828a2a4217ac08114320e3464e80f11dbe156422d889f1e363b8422682f514122dac49a8a3f0ea61b5478f4753993a3b7c2ac845b0f2a07841c68f1b01920bd422680f1238e252490d87531cfa49f20b2c41702ca0c9a978c3bf1b492d7e17f87d316bd4aae2e187d325e24aac7dd93f10b254bc62e185a525e2135426b8f1924022b5c97a85930146353297ac6cd0c3620a402e94190c72202c343887903bd4bc62e185911c6a186c030853d24022a1295cc5c30d9a4cb2955c5e925562b4495c52e392ca4aeeae389e2a5733314b4952b5932a281c37d8ceea5572b442f489d313aa4ba44c6529b8cca198c2ca93f124014a567bb81dd162e1654194928389aa03a27bbc32b1eee0cba8bfc4fd098a136c71a917f0b292bf62de80fd15fa52dc4eb4afd92ea27644ea882915fa1c7439e89d30df6375a57ec9d50ad616f457e8974a5030bec6a64a8d85d62a3293cce6b29793dde3c195c301d131be637841d9b2610747bb4c6f98de4986585925f81a2107c2cb868309aa4042637d25f24ae438c637868aa1c71994871525f8b2e495e26b8b529eef184c6c98b0b03ba3ddc196922f8f0603a4916c4d50d153dde6c981dd0c262c2c2c7922c91730abc1768f771b2618243f181dd11720cb4916c68b284e438a7bbc2ed16ca2c2c38b80d1234e3ddc3c2522b8bde52d2910c971134a230c4d1431380c21c5c18941218b8e2b5c2a1865f0b4a18ec31c880b1a223534a9b8201014604828fdc813102a11ac31c46dd88fa26344aa899b13122cf44b791fb131d11f61d586dd08fa267a90cc79b0135484e6f380c68dbb25544c6898f005e264c90985c30dba2642909c999005e264c3dc881d133a483e2f795c688fb25544c687f508fa25bc812899897331fd45cc4c5193fe31442b751f987ee002c6fc83f713e2333c4fe51f193e63a044f851eb8cc603da8f1c1d9048145fe89582bd279144f689e89a312e226ac4d69373102144f69d5946b087656c4a46513182ba11d288ac16907b1434614283d8973326545cc8988a13f24140634fcb856a4dda7c2c0b5018d3a0637d88109ca717d45894bad9f1a2eb26ffc7d30016281c17e8ce29b3754b44aa8369131135e64c789dd18122572224c9f112ca265c224897e816317d405847dfa9721f7a6aac961017227b268fc1e71af12d3e3688b4e99b71fd407a9428989353fc81e443f887e37fa174c70305d131162e1839507124cb231cc6392d1530361af8c08869b312407b834d0cd21ad25e8c6df0d652706319862f002125ce3c7918885d3))))) (q (q (q (ReplayFast.packedGroup 6 0x1c7c1c4833d1f0a26aa3eec2a10e3e015479a802f13f60b2458187c18016378a19ec2a10df61c7c02a8f35005e10545688dff067a1f72359ccc51cc1105673785ef0e3e27ea209ccc5232639ba19ec71d23f61e0c1379079103a36241ef83f70d66398215dcad11cb60cf41508e6112aa26348309671057625ba19ec5ef01fa5a4c1508ad10bde0cf41fec997198a274a19ec78f19c50a8602a82c90e3a2b4450e802f13fe0a8450d85ef067a26641fe93e508250ff61648055143a0cf438e82a1143626643c7802f13fe17bc2b789af06be1f042b7826f1042031c7988c0913e50cf6164833d16d20e2402a8a1d07fe1c741508a1b005e27fc2f78b03001639ec8e884690b3a2c5219ec2c900aa287438e82a1143600bc4ff85ef067a10b440d861f0ade0ffc4ea819507fa192a19ec56f00aa287401789ff15a21c741648a110542286c2f783ff13aa26bc20a89c305da0d944a188c9120e23d43b587731ba61c0438187db07be0fe493f8841130211cc50487310e66079c42680e3067923d62b78055143a00bc4ff871d05920a8450d83ff13aa26bc20a89c305da0d940ca848907be23d42b887850d6627ca47ac56f135e0b2402a8a1d07fe27541b2819509120f7c2b78055143a2b4438e82c90542286c1ff89af082a270c17687850ca623d43c0879d0cbe282247ac00b0d67170c87185950cf60cb2239c2ed1a9910564d78e8313a90ffe1cd88b4869726bc4ea83651ab90a8640e8a6d1e9203cc3da87b706b20a840eb81192b3a0e7c4ea80c708e626bc4c082b10b361acc504879d1a3d0a867a4842d14da207404091fb0c72118494c40558696015450d82c9274a036469082a12af2188c38e91cf07fe4a044e143ff8fea03d40408b2103ae361a150c34b00aa286c06c8d210fea0b2431182a101ea2b4479888231c6d0ff62de89e485430d2c02a8a1b01b234843fa80f515a2188c5b7834b00aa286c3fa80f501b2348416493a515be3e5c150801313861c7417991cf0b862a7407b8ce707fe169a150c2c90696015450d8adf01b234843fa80f505420464063862316410a863fa8fb30696015450d80d91a4255e42b88cf10add01561509579069615bc3fa83fd1f6602e420a89af11ea379c69080552c2123d62b78721981a031a20ac2a106961fd41fe80f5274a1c7420a91012911105620a838f054255e41a5856f0fea0ff47d980b91bce348439085ad16591c8616487ba882b0a84abc834b0ade1fd41fe8fb31f2e563c1fb89c31bce333c69043fd85420d2c9d2871d07fa26bc32f8d1103c210547cb87211bce40e469047218ade26bc1b287f528da03d4b0544158e3a4e94164865f1a220d2c1fe82a101022b441cd90a5148203a48b6820700f2585c15880b7094a0f7c6e243fda74a1fd41648b6919ee1052150c7f505920ff47cb834b142215bc4a188c9120e2c0c1ac838f073626bc7d982df1f120a821fec7d30fea0b2423f88f487f70e9c414434b8e420ff44bf83fb069628549d287f505921e842e388b71f6626b46cc8c4f1f2d0ff61fd82c925090fee390834b142a1fd455b8fb3275a1cac3968ad1170e55e462185b3200e330c60e83fd07f61c1453c4c1d9efa21dc90989fc970f1fd49d68b870e4225fc9d2871d1de2136cb088f0f0b7a1b2472c4b878fea0b24a154ab78fea4eb45c38f970e424e94164871d156e25fc6848ef103b6197c25b8fa115712ade3fa93ad2c221b240208ab685831b24160870718692ade3908f0f2c220b249d287f5275a2e1c7cb839b0f7616b438e8ab6970f1c841a587f5059211fc4148b8712fe30747d9959d291a409260ec721170e25fc1a595ef14292e1e3fa834b08fe20a43908a15274a0b240a18fb300b63cc4abc434b81b2355c1a58d210c461c843fa93ad2c2216f460e434b81b23484164834b0c46355c7cb872115a24bac1ca8b86869703649d28eff1aae1c841a54eff81b23484abc8d571f2e1c843fa93ad207e447a6abc0d91a421fd4164884703ae0e9c7d993ad1aae3d2cabc4d57859222621a5c8b7069534864ff872113f90b2616486cd2749246640e8f0312310b263668d5705921c746908f4914da20748fd8639018e118483c82451dfe4144abf4eff8d9a0b241228d210e3a3d24536863908c241e440e91fb018e10b4504897d1dfe3984648902512c541e64ea89d30e3e2742828c71f12fe24144d65041a04a25f2651cca313dd0ba617489e48d3f13b434f813ca063364c028828b2061355e38e8d21059220745368165aa1a18e206ac2eb01aa0594348c45d016d0b2636682c88c33273c2f789d885932b449d28d8905920ba436980471e6a00bc3489041140e27ec4e886fb0bde571c30c8d571c56258a820c56b008e2b4438f89fd13a639bcae38965198a265c715800b13e215c42d790509c5717241d08e2b25793cd66bf8a0e8d230b246c493a50e3a2b443488a0f140e27ec13780c70bde355c8da8e4f8b864d126abc6fb19691a4636982e90d6e1c74568871f1afe25fc4fe826f104239bc063856b1c9e002c4f885710b5e355c7ad804108924d1407f89ad0f3a0b9c3c0869109f9393e6bf871d04de031c2e1934508872ffc73042e993c21c7c4f142c9a74a0b2450e871d1c9e1c746c493a5143a0b24174802f16be110a775d12323c92d7e5af83891331110e3698981254e) (ReplayFast.packedGroup 6 0x557402986cd155a178c0a4870f1fc6084c5f4939e80a7125c3308987143a1b244da83690082283c02981e71aea1a2a279c1352c62288c5b789eb12da0e3c5e684c5143a125c3308c09133e0bac5c3955d004a3d0c3dd85431992187c9f184f30c0642cc2d180b701ee24d427485510022116c1098f95054a1292604ca2319921ba60638e090dd12f3609a963113f227ac4b685bd261a267c09a963113f2002c4f5896d0b7a2e1c2dc857e970f034c548849696df04d44b689db13d6287424b80fb2c62571a09ac98713d625b402085bd0b8604d45b785a701ba2e1c5b389da970f47142e1857b15b20e3c4118a2313d628742b5861f0b7a33743234b6f826a2dbc27680c9150e125a5b7c96d13d6261c50786c3170d04d64b689eb179a136c09a8987141e1b0c02085bd16dd04d62e18ad70a86125c07d813517a30e6c4144bcd8b8627ac4b685bd130e47142d38185223216542628a1d0d923ce25c3c0410b7a136c5b7cecb143904d64cf86cd02692c86061859295fb48dc78c4aeb85061bca56fd16728c52ade37886f50aae1472520c9d111b2465a232c3d508ce119400846b3939640e44d2459b873e36ba24bc49713f2166c4f58a17143a288c37d80550d66261c423c6d328551ace3648c188b37285c2cd89f9143a0154447898713d622d45078bcd15b654244da459b93f21b342cd419f90460e6c20b84a7095e05e4822819e8b37015444c942b143a261c45a89ea892f285c2cd8497108e285c5208a0f0caa15ec2dc800b143a01544f586bb048a261c55b86b3202e26d255bcad110462c0456f9054948315ec57a8a1d00aa27ac520896d2b8e276c4118b0119e929064f596712422261c45ac8c313b521962bf84c50bc5211eac98a1c892f285c50e926b092d166e2bd800b15a21b343698a0f26b2034c2dc8af50b36267c82a86b310463ad48db46b395ea27ac50e89db032e1aca2cdc6cd01a62bd42dc89eb26b2283c0058a17143a2b4408c80c726f626d42cd89db00721aceae38aea8b371b4c07f8c80892f00bc06c8a228887030405543fd86f6010436481950b7a15ac0838f5d2b8e02b461242a18d920a82174c39525d50b2632f8fc085771a240d78f1e85432194356405585760b24619871d05920ba415d8ef109b60a8402a83fd1e622c0c41083a513d625b475f898687fb1c7416482e905760ff432f86af054201540058497116a285c2218a22892f0e6ca9b43fd8cbe1abc411884703ae3cc4a9b42bb85d20a8402a82c90e3a0aec5818b8f07fa036420a8a0513b627e44f591c112d90ff617482bb05922e3c87f8b03105200bc90e8d3d05d20b2438e91cf057643fc4149281160600bc90e800b1cf50d1e97189d2867b1ab427785a51036060caf042bb85760ba4164871d067a197ca9b86ae867b0ba4164871d239e125c77842bb85d2197c164859b067a0ba438e91cf0d5a1abc15d8abb0c7618e43c28d5103f603a41d542bb8b86166c17482c90e3a473c9cc80c70d5e078479883fd005e0cf4150835901ba0d1c15d93f103ee290435988f5136626a490789a491eb10bc47a4a4192ae569447ac2e706690aee2e1859b05d20b2438e91cf2732031c3578f3107fa00bc19e82bb0542359c2ca85e90a72186ca0c8687044e23d44b5895b12ae02d44a948f58d6633343eec6fb18d91ace4e589750d922bf22cdc3fd05760b241508055144620a4798800b088758c467143fd867a0ba4150805505921c741fe84159d8620745368f4901e62d242cd8bd087fb25b41228ef1130e27ac26d8ebe867b0ba4164871d239e22dc1d483a10b8e0cf406c8ec30cbe3bc435784ef2a6e0ff403c913887fb18f40088abb040253fa19ec5c705d2591c38e82e90752011c1d082c9239e197c77886af09de0484077947f29fd0aee02a82c9142e274c01789fd067a0e842e38ec30576285219ec055142e274c174871d15a2259419e899707fa28547a48e63085a3e3c06343fd805e39bc1fe433d92ca0a844e982e907120e7c4bf82c511a611cc6fb42e985420154164871d1e6a0cf46c4881d14da3d243db842d05d21c7c20a91fb0c72031c230950d20f241441cf9254882b01541508f35067a0b246c4881d0b8e1ed2174c05505423cd438e833d1b1229b430f82c9103a1ed401789fb082a17246518f0105d1105602a82a11e6a0cf41648d89103a1c747a4842d0f6e258c20a907908860e7c820444380aa0a8479a871d067a362440e91fb00aa0a8479a871d067a362420a8f49085a489a20acf4914da118431c433d8542015479a802f05921c743e9841508860cf413783ff236a031a221c2a100aa3cd4017841505921c7c35984430fba002c47a83ff271923d635982a10e3e41e416480551e6a110c3ee802f23f21e8473047dda5d6453c1d4839528991ace15080551e6a00bc20a871d15a209bc83c86b305421c7c16487dd0f4225923eec71d00aa0a8479a826f20f200bc38f84152575110e150871f12ca015479a802f082a110c95d9078888701541508f35005e1054164871d04de0ffc22180c6867b281c19e907900aa0a8479a802f0e3e1bec20a8ad1198a39846368c9b137d0cf615086fb0e3e015479a802f05922b4419e87dd073e2c0c65a47dda0f201541508f35005e105495a433d85421c7c4be907900aa3cd4017841515a21f7435990790542)) (q (ReplayFast.packedGroup 6 0x1b344a3892f040a16ec19542058d9a251c1c08205122d0cae5d08946840b2bd4366894706b20df41b5892b12460bac9f18d8518c21a8c101820518b60044195832903ba100410982690a1a1bca630c6670d6a48141a94c5b8cce1a8c10182050182004428b86ee95eb24bc36686b709b6251c2dd8083011213f2535c299058d28fe3308a6a92db1e1c79148478fa6125e61a8053892e211c0294497892e014c27a896d147e27e424b80531a465a2251fc49700a6166c4cf49c98752033c7f090bf29c61654b5695508f231b4c8744497a49a171c4e480532d0a011402989c9074a288c36987911b6a267c24b849d2b9246bc16449c9947e171c4e44a3f8b8e27ac4fc805312da40dc069905b147d27264b689eb00a627244da815701a640da4e4c96d13b606545ed89c91bce2bd451f4b778a360bea3c8c7d32c621b4c9428cb50f212d8633095f694af242c4668a5695075a042cb4867a942219a50bc3a51b5d283e17f8d9b12e20d7c4a942a98cc20aa24c3c2eb123a22b478d43bda30652ac7e78925157501be2f4802f00de283c5118987077a014c6e484970cc2007c7e086850b12347a1deca0f005e28845118a17077a4bea4c3c02f141e285c63586cd0d9e28845388a1d172e261a507c06f005e183c62d8b0b141e31ac32f8d410bc61b3c66492be941f316c54194270c1e00bc66e8c612aca07740ec8281051a1e0c33180d914424a8c0a383da80df00bc4da806f141e31ac5bb8a230c122a0c3078cdd0016034c0ec8a2116c2261a635c02f1fe234840294b77805e2ddc3308497005e1f4c0378a0f142e2884538932b0d7e27aa5bbc02f00de283c5bb8c6b01a6125c8c1801f03b257da635c02f143a1f4c50b8a2114e2292a5bbc02f143a1f4c50b8053130e28845388b9680df00bc5bb88b5005e014c32f86d32c1e20a424b8bd921fe007c0374b778cbe00bc5bb8c991946014c3698fa118d5326662d940296ef00bc64c8b770c12460c61a80530da60e940228e1a96ef00bc4cf8c9912da17a44fc85b3196a4b3c5bb4cb5805e288c61a8de70dd13266017899f1932014c510878b130e287436392ee993300bc64c8609251630d264cd671005e1b3c32f960f144628844fc8c99142f00bc50b899f19ca32d44da92fd06be2884443896c996b285c017899f19ca0d64838802f142e267c6728d2119ea32d2690c6d31fe133d6017860d0c0e034c61a4cb5996a05ac0178a17133e339403181d919ba187461a858b1b91337662d8b0b0d1932d60178cb5003e33d465a86f9005e285c4cf942525fa0de44b68cdd0f06198c3328f7f0156471c79589c916165b1266ec02f142e267c672879f0846007c37c960f24ee288c3c594d4996b00bc50b899f19ca17a466e95f703b22a0c8c18a231a3e32d45104d1f805e379c9b64cdd805e198466e8cf5892e288266ec65f0f3e3fc466e868d18b632d266ec02f142e267c67281d919b93396029898706ee288250bc359005e285c67281dd03b62a0c0298c3499cb493c19780512bed285e1ac802f142e288402986d30f6e166c2c580d30cbe289c91d8497235e20a250bc02f0f3e285c0ee8cdd950630d250bc16b06b217a40178cdd064e1e0cafb801f1616285c5118ce5143933763cf802f00a257dc32f86630cca3fc4060868d12da14e41bf821313b533362c78589252932d63cf8ca3805e30d262dcca30c12316a651d64d18c32a0c017860913f2002cb07818d00a6261c4cf8a2106ee33a2627c5630c42191a5bbca2100162ddc4da4c0d981a2882621c6851c5a1c6a61aca711442307650e8c0d978627aa45ac9eb116a29c45108a1d17871b14b2448b59056288450e8c0d13d6276c7c68c1d178635fc68c89f9083a165c87180d1116a2c2c6af8986978716ec17f8bc323a5309620e80cf0b2d307668c89f9083a135c7e248938c4a224a606ca21133e50943c583bd0f493026a7d87ea97db25ec4c98c6113792fa60618594979b006c3378ab6970f18243f84b6fa8ba518a555c0c90f092816795968110962e6a467d0c11bce3822390c42513f9180e4d18fa5297917e63308fad0e1a23f434296bf0de916e617d8784833313547ff41918d9a17e209ac0cf2529014e02380530b8e06444fc8135116e4bcc1ca8c9d197e03c46568e35126a05ec0dd85591fca13c422d863d1636006c3ca8fe9092e1c444674135808e014c0c889f9260a171c0cc8a23092e1b5cad08585276e04d22a8ce6b17d9066602985c70332154462789da8aa30664029847f0fa6171cb2344f38cce4e620ccd2b30fa6011c029819113f24c1492e899f033213cc4ed8cc50bd2337484a8d67021b043478c44f38fa627e42e395fd092e157c3308fff09aa3eec71a8e1f1941066656890c10abe19847ff95bb2bed0646029857b0322288cb18819913b613cc6f390c1198a267c4148c9089e706644ed857b032258c4511800b1626031a0ccc053074e15ec4f58a1d0ad60644b188a230b5e15ec2e3854301a6281459680ad1db106462bd849703222bd46f3819901a50646029857b13d628742b58497001616bc2e385850d9a034c2dc8ee7026b161436686610e1a2aaa029c13516de014c4118bad092d014e09a89f912da288c27989b500a61c846f3879080a704d44cf8b87140a2dbc1cd84f32c62288c4f5896d0b7a125c0c88661098a) (q (ReplayFast.packedGroup 6 0x21c1c0891706d6248c1bb891f1a420d640328067009601a4024804d020a23043608211123a261c0d7826919ca252a043c21b00ca019c02580690092013408288c1031a251c360808711d2252a102c2f32321021e15d891f040a0194033804b00d2012402681051182021c041818d128e1b0411081e712460bac79b81c3064e0e1c6d689168c930bac20b928c8577063465189468437250c0c689470576252cad385ef1f7e086a15dc94f00ca019c02580690092013408288c1031a251c15d892b0c92247c1bb8dc08c9306344a391431f7e17a410d42bb831a251c0328067009601a4024804d020a2304360808701060df415d82210eb6247c0c6894706fa0194033804b00d20124026810511821b0479b81c3040a0bac0c6894700ca019c02580690092013408288c101122cd453c871f1f790aee0c6894700ca019c025806900920134082917d11810636082892f031a24cc06989370b5e17ac10d418d925e0aec4a589430422063499289170b8632041fe892a831b247c3248211008e0194033804b00d20124026810511820aec4a589430d7a48440d0818d124506862e48edf197e05ee0bd81a08c9324bc0328067009601a4024804d020a23044a186bd122e16f42e186488917002c7a789328577250c0328067009601a4024804d020a230435e82bb1c86253a15dc2bb123e1f4c10887f52b4e17bc245821a8eb7079c491448b925e011c56542bb8422011c4a182ff00ca019c02580690092013408288c10d7a063449182bb0916424c0328067009601a4024804d020a23044a186bd031a248c24582bb010a02249798cad0b22187c2f4864c89170194033804b00d2012402681051182250c35e82bb125e0bfc0428917091624cc2de8649a1223b72245c0b91ddd0aee04180850b5a171c2e1891712660dd46b5418d80ca019c02580690092013408288c1010e020c1ae95aa821f0e240878b68820b06342458947020a35343c18211010a022415d81b30d9a3c7c0ef868300c20174324894b01b253643ad89370bd22e844a7475b903a0c7a15dc2bb0917122c082891f04221e2c4a186c72591122e2458947182a041448f848b128e1e2c423448b95ea32ec48b8c990d9a24bc2de8f37038632d45eb4105831a04144a38d1f125d04166a682eb12460bb44938af5010e0214082848b125504160828399182a3534175892305da249c0258069009a019c0248065031a29e4691894b082e1d6c2168445129e450c40f8e9c8eb701b40438089082e1d6c3f686f90ec2250a3adc81f129e22744a141059a9a0bac49182ed124e012c034804d00ce0124032818d14f20414324894b0eb6251c0368d2f1256207c4a78afb128534be6a682ed124e0bac4918af5010e0214245c42f09151d6e06c8823103a24dc495894f0f36004a324c04b00d20134033804900ca063453c8087011234bc4a180550df61d72082caf50eb6251c4a1810512961e1c5cb41058eb6245c3248d4d01d22bd43c181048c93251c2df8916820b020c0428089020a03742768eb30b563f1430f85e90c9134be4a38d238f0e3054423caf526551d6e4a18d4d0f06012c034804d00ce0124032818d14f2021c04480551a46211c3ad4d238df21bec4a586cd1a752bd66a68af5123e0bac4918d2306d2245a691cd4d15ea247c175892306c624ac690894706b2250c0c6804b00d20134033804900ca29e41089325001624cc87f88232186252a57acd4d1a422bd44a34d2186ee0dac48f82eb1245347e4a180550d922ed2680c92b19eb0fdc8934cdd8bde1942651c78b19450aee4a3818d1286015404380890eba2ed437c86b71f2109a61ac837d064e105c495420587be105c893892a831b06344a5820504d20aec64c8cdd128e33963c38fbf254133761cd83ff113e1eea65ac4c51db9227e2d6889f04350aee0c6894b12560aec4a3878706fa328e9958c158d9624ba15dc18d129609a410289431256199c108892f008e0aec4998faf1c56017c48b837b2b8e449c60a85ef07ce10b449b8d2f124d0aee108818d129609a4023892f15960aea64cc943108f1b2449742bb8bf6086a134c2bb031a252c48f878f040a199c13483df0d0e1be400f9665126d09a613489430576081433380870112211c343871d0df21d72423c2bb040a199c343801f2a7e1bda134c91f031a252c1028667010e021464c86af04d2211a64cc2bb040a199c70c42698cce0814b0a82bb042206dc103826904be482c64c873f0dc6334c3468141026e340264cc6670d5a32647f1813b026e13ac0084c998d1a1bbc25b852f028e42f2134c1b72c6a09a262dc84308e9211e49583f706de123215dc943123e084447e8847031a252c1028667010e022462d89470bc60aec37c86af0e3a1d72423c683031a252c3338211193200bc4238a75055216e449189270f36459a64cc6670de21bd439f906698b71e3c1bb8b96831b08146fe818d1256208c40f89471286253c3638c5b1c42247a62dc41709ee10746478932831b199c102870d0d0a11fc62d818d14ee3532630cfad031a1c3434295af0a5e4cec6c98b52845757e41154c5b842208142c28dfd0bf200bc4154ba18c46193257ac35d06ea248c45b8916959716bc2de89332aa6245a195c66709da1ad42d18f730b4d081636689470d6e081448f8377159624bc2dd8946840b) (ReplayFast.packedGroup 6 0x1be46ea433d895e0a2cb6a42bb83ba33343454031920e00c448588f30b761b1426e40378e32364c3f74035871641c2019c3a10a861b345ca865f21e23fbc68482c903b62394176811b267614ec8b08085105259d438d4031867e00d41c788ef006e23fc45b88db02ae237c47980310066010e2de8b66806b00dc47f8035121e010c48388df05762b5c47985ad0d92137215dc035121e0cf447d88e7103a208c3568912806b239c19f8359006a238c15d89130f363b0215dc8e7067a23ec01a88e30f1e241c15d88c71bc6240a15dc69111ce0cf447d87c3057600d619f8359006e23fc01a8033073623bc23988f511d50cf619f803711fe1b3432f8dd10679122e0a48784867b239c01789130f360cfc1ac833c867f00dc47f86cd006a00cc581848b11f600bc6f3891311d6194c19f88e68ca700dc47f86cd1606122c47d8de70a86197c437893f01b2243a245c03711fe150c3668b8f11b62c0c47b800b0b5a23cc24585eb0ae200dc47f8f4b0afe238c2628d09120e1b2446f448b806e23fc2a185ad0ca50aee24588ee806f0aec44680370f3a239c7c088db1ea223cc46f85bd0d86194e26e8906806f223415d80370d6e3cc447b803100661edc3da88f306b216b42e386c311b6237c7818e4111c500de44682bb0d1e00d401b86970ca61954481815b0d321c7444d89130e4e241a44dc81510264adc31c488d921601b4446876711e61afc34b488d921623cc5e18906908f10041769035269618e23adc39117710aee483875b0576242c47985bb09b91d6e15d890b0d7e23ca360ca7d04ce54922f6c559240613c215dc5ed11c60aec489802f103a208447d890f112a23ba15dc7990576237c01a80370eb517b62f6890f103a208c08c8907122623bc5fc88ea8bdb17b434889130f3217a434785ef0bf623ec47b8b230d811a4601785ef11f517b62f6879912262084423890711de236cae388f28bdb0aec46f803500621a444898821120e23bc35e88470bda236a423c2bb11be241c35e88f3008e36ec47b85af09b91d6e483872711191a46347869111f6034c2e186c116461ebcb269183285a027a360c5c3006a00cc5818b6906b20e6c47394cd11dd1a463df86230d211ab681c88ee8d232d5c48342bb8d1e0914369890f0d22244c3cc82bb11c6341c1cf961d0f221984069890311f6188c7dc42bb848a243c34889130f321a3c15d88f701a623ec2fa89070c4631fc47942bb8da6170c5818dc905751a46122890f0d1e00bc41088fb11de1f0c2f784150917331447144158da64a14683839f03b61e441ddc1f326450cf676088e285fb19943318be885770d647604269a376265210dc7891416284c9bd89c4822f286c4cc8a0f1edd04160058a0d05fa456a06dce2f0fa2280a044c26704be050409b851100c5021e03c807b08ca5a8a042d08b0d11020e36886670e7a597483e8b4f0d5e07dc333873d0d5a00bc20a91cf0c7245ec92c833d152611dc2e380c718be487471287c526de330c78b40698c723ca2024c0690092251c043891b010a0e7c1d4891f122e020c4a5888f01a6122c49b4083810e246c0248947010a0e7c48f835901063402042c049128e021c48d90f300d201244a3893301a624dc2f58089125d020e0248947010e246c1d280831d2e253a041c0831296021c48d8049128e0e943fa8049128e021c48d889f1b5d020e043891b0092251c44792cf2422250c4998937122e407c497406980d21fd4043891b0092251c36880831296021448f889f15d102160248947010e246c042892307a201a4041894b0fea227a042c083129601a43fa8087123601244a3808512560e9444f889a810b01a4041894b010a10ec1ad8b548107021c48d8049048a251a034c087123601244a386d1129e569c034894b103a3bd46258917123e3cc4245406980d224ac0418049128e021c48d8359073e33d448f4083925e569c2f780831266022604280891161020e0248947010e246c3688b0280d3253c0248947010e41f448d4049925e16ec02480871236020c042811700161e1c3c5894b123e076c20e9245122e448c033c41d0b2e135c26a8fdf202101968718688809b04ec03140499f7e01244a1404b8f8e200a024c0db12560dcc48f836712460dfc48b8087123601a40338065009a0124025810505ee247421681fd11821c9c52f818d8eca2aba082c94f01b624ac1b9891f06ce248c1bf8917010e246c034806700ca0134024804b05ee247423781fd1ec6230476f800b14bd036e1ac80871236250c10d894b01b6207c4a78fbf020a248c1b0836d123e245c0c6872711ca24ea082c08712360414950878b123e08f60ed864884371e1c08bc9431f7e045a06dc0db082e247c1b0821b1245036e043891b01b60b4c4a187ef1b26002c49985b1022f041495040db86b2021c48d80db12460d841b6891f122e105c25384af04d20cbc193811705de08f4563956e84d3021c0ed891a81b70d6406d891706f2247c20b82eb094e1a4425740db810e246c134894f1286036c76f800b18ea24ba06dc087123609a44a7835901b6021c48d80f1129227041dd893681b703c44a484a701b63c6c86c853711ba03242ac8eb284d3117c676881501b6157466987948437086c30f8ced129e188c5ea893684373efc763418d925e1b145da41058d8a24ba043c18d128e)))) (q (q (ReplayFast.packedGroup 6 0x261480b89b2914f034487191ab00c51ab633095af0d1519ce280890a82e71e2c00581730b76392c4c7818d883a49120b9c6730f1614040c6890b0016263c0b986ad0c46229c4cf4927801619849f586ef0dea053c5c08743126206f427b8d93050222a426a8b6b0b12029c2d346ad8f161404485898f02e6249c4cb866127d61bd44cc878b132e19844c7878512621ab427b49278f16140448587630dae249c3c585011216263c0b986730016229e48f899916f23aac4c6879f06b20dfc516907112aa03c464e85ed1dbd05ce339878b0a020634485879f00161d8c37c8b0b0e1a1f8c0a989971332141428186c5114e249c40f898d0f520d641bf8a2d12aa327475881730ab23b7a453c8a70c4618944cf881f131a23a48e546738f16140448586731616263c3c589990d8a002c30987ef02d2106c2c9898d0b8a454c4aa49279332265c62c899e8ce71fb4280890b124e1fac3c5800b1fb2135c29b84d50f3e364c2c4828d0ce62e7435b8aab28f919ce332865f0ce64804a7f80f7008a41ac1d795b8924f1e2c00589270a6e26343f58d93051a509c346868b0d6e198c4978bb112aa44ec4c7492f8bd2162c9f880c30b4a31544aa492ba3161a2a493cb050015242e005841d1216243e005841d121d248e3b18d1c923f002c48dc81f15ba1fb43088536922f1b144c749138cc21bba487cb0b24be002a483c4d70e2e14fa478c1850ad91a9e33786f4850b33f4770881b06ae0e143538208831b1e2c280818d050a241c00586090bca177c30f890b11e2135c5cd8dab284523c6017899f001618245c3876325224674478490b80162d4c26b890a920f0a140c6878b0a02264c483890b801610742cb80d121c61a2c0ee81d500c601cc29f89410a9a0242483c18d0f16264c142800b083a495a142c18d0f16002c14289931207107493042858f0e1e7c280800b0c12177c2f28b0b003e05743cb85970cee06d626a8228831b1e1c5018501036a0a143c3801f142a00bca37879f005e063453845d980161e0c8719174850b002c3cf92d1050a240c8c181dd0bb257dc7f886630cca1a342f3941b1725240e2ef8285836a187c3cf802f14e21d8c3b28802836b1e7c0178a710f0e4b44005842d120e0a1448181b525ca4e4c1c18e931216181c8c181dd251d242e48593af1dc1242e00595f72cf60774b2680630a9e14fa0dac1b504e24f0433093eb00b20042481c42d0016240c2ef918303ba4e3c87195f6920710b400592e527260e0c2ef912923063b8415d42858f0e1e7c968802f14e2241c1428902920f0bb41759392920700bc3c3801f142a1e7c538946f20c50a1630f842d0f3e00bc538800b0f0e4b442ef85e700a213048c1882524720a2c1428db71b7a12ac97246438f0e1ae4393879918b2190c95045d98cbe57da03ac05500e9119633186650181098638e9101274906d648181b509ae429a0dac8ff0bb249144e088ff12061764425814704c236f415384550c5e09c436f82ed08ca0bb43c28e45036a19ac1d98ff12d6d240e47f85d91936438c2cb45d9a306181c2ec840929e24df403948ff85da319222bc9c12c724712211ca13132e0d844d642bd84be4e1203ac075142509c622b827112060af43f08a751b86097c8c142bd89aa198c00d845704e2051403c95f105da0af447f9486857b38b421182bc91ff006c03c918304d615842cb902d0a1e46740b491a10855115e0a2807924e6115c8c194870ac2061c47f85971206143c28d806304d605a48164903a4e63ffc67348ff89aa3ffc4254457828a115c26a82fb1ffe4c6c7e74457a4e6051423b8fcf0f060bb471686d3057b0b34345829121a109c60a28187290e0af447f82711fe2060c22b48ff828a061ca4381832c9a4c6c26a87e105f6074c055445795ee353427682fa857b05142338457030e1784a4388ff0b16163c13882bd0846011c1d69522857b05142f0858b0c160af48958fff1fd509c603d8e2d2aca198c13848ff8c0e53c40ee90a9192e163c87184230d111a76078869d22e523ee1db89c51ffa1f943f3802f24dd23de0a385e4894700bc00592d10c1249ba1a7c38305d62be41a784a301f2080c4e080f7294644a247ac7030e022102117cea9130608bc4d848f383aa3de213bcf050da62eb2110c6111b2614dc38c87ec8163079c0208369043e08846e38277016120be417884091df213442040498092295a018c04900623f42418c031009220c2475c0310092492a058c031009202c21a0c03100920d02474c03100922b12473c04900622a9a227c0490062113a472c0490062494a471c03100923b4a39ac03100921cd210cc0310092086246fc0491eb1237602480311dc51fce01887f289cf00c4273429f8062012414f4833806220ca004c031001120be018882e91b700c40248a5490a300c40248850909b0124018884c907300c4024883880d700c4024806a906f012441b484980922122027c049009d21160248844906b012441a484180922102460c049188122c60248a98913f2dbc063486d948e031a002d2cf000a21b2446c94d0a622f32015cad10056036a435d3f313891ab62f48ca68d33269c4dd8df1148d036e06d886a8d2303a43484123833603bc091469788ea169a19ec4172daa0cf45c1469181820ca2151c2a32775194e20082ed065113763df959a867f) (ReplayFast.packedGroup 6 0x162458587b50f761a1c41181d907550496005811d09ae197c06f94d9024a208c5e941258016197c08e84d50452140448580df111e0eac581411d81be197c0058e2d1cbd037e005823f25a2197c06f85010f0a29c412840df82e60a1c4eb823f0cbe266c968800b09ae135411489b101be163ca6c87852c7601740b49681138a13dc3f781b307c204747118a1881bf05cc09289e70cbe02743c280df037206cc35786870e3a286437c8c1881bf05cc4d8828713ae08fc005963b138a10bc4cd83e10cbe1e1426b92d129b2017426a88cd0a021dac3b280a90bca28041748fad01bd0ba60b989b1050e275c4e2842f047e266c1f0800b09ae197c96894d900ba2334280876b0eca1a0c75e80df9426037c2818aa6824b05cc11f800b09aa0a1c4eb865f13364b443098d930b122c2c3c2963b04521a1c0e989c513620764053842f075a011c09285dc850f05cc11f865f25a214040058d4d14e208a417d89b1138a094426b853705ae18243098d930b1e1624585868703a6247c0ec8287014e011c2d2886705d2528479042e9a7fe129216bc173143213dc3f78a13103e3b3c510425180161a1471686891616364c0d98a82847f197c3c28501001629c4074409d82e6002c35b874b05d219cc4258b0b0e321c343098a19155e2b1c04e95eb1416094434189e70d92260c08ec1f70036002c30987ab0d5e08a46a682d70ea2585c5d9823f008a047471e42d7903e1d2416b941508671714034425182e61d2c42582e91616002c3098aaf0d6e1a2450c8ac5013b1d2c4258ac70fca2c2c005861302e60ba450c870d0e32140404e89c504a2423417d894109da26ea04ec17305d219cc4cd8ac70e9624dc40f89d707c2212c3868a13005e2804281850500162c2c3098aaf1432054c37c88cd0d6e02742178433086226c44748031049e1e1413e80c903861eca04ec17305d219cc4cd8ac70e9624dc40f89d707c21dac3b283b902e60ba43a5884b0e1a284c49b802f1402140c0058b0b01be093c04e493782e60ba451081730e96212c386800b05d2286450982538a021d8c53c8c5884a3002c0ae8aa10275037e50986130962141c5028a00813b1d2c4258b0b02a605cc17488cd108a1c34509825304a20edc00586130e3214043b58769126e00247f48597140202b4066803111c6027406f8968958f212c3a58b0b0016184c557817305d228643868a130e321c5c33988cd1ebe466450089c50a0e140c56384d50d06279c35d86c91416260c5658add126e46644e2800b0ed61d943f7822907be14dc4d8962f13ad2b768cc89c5001607dc3f7853715ba48f43a48593045241942e2941495bb275c3b18a2100ea40ba565c00b0c2659a2563c74b0016212c58586132cd2212c3a58b0b0016184c2cb4ac583a240644c14aaf8016198c3328677150526eeaf58a0a90970ba40b98aaf02e60ba4005874b1096364c35b868713ce07644dd484b82e60ba4339899b0e961adc005884b0fe20f7c8ce840709ae275c342868d0cc619940e18597015a030c7b3896890971d2c35b850110961984ad78fac909705cc174884b155f197c50589e70d762862425c00b0e9605cc1748a130fe20f7c35b86870d0a279c26b94d90a6e0a340af884b1402140c283817305d2275c00584d5138a23343b5876514321b244c181d1045226c42178aa7877224de1278253126d19ce339874a85d31d2c280890b05d12a6632f8af12c2e337a53ec4d50b712266005860901b215842f28b81269a13da174c74b14fa002c3a586b71132002c3a586b705d24164581800b0756170c32f800b0f6a06d60da8b8a85d3002c1748a99010225d436489ca85d3020435b82e912e21b244d24a9980161d2c35b85c91d86014c3b2843b0b0a0154a5e4a7d911e002a53cc61f0c46315c5004a7189da250252ac0cf073a076c7bb49bb94aa260a3a5c17313761d2c4c189e714ab1b2450c474b8e9626ec52a92d30016342426a8a5781d2353252ac1731376279c50586bb02e628624ddc00b137630c452a88af073e1e44a034a5593761d2c52a878f00161adc52b899f133230c44c7878f005e264c2f789552b8e263252bc7f520b9295600586b718c5283e61880451bde22bc24e8cfa9377002c2e186b70f761ed43a5878f20b224cc5b483a1073620a44dd8a0f12ee26944e584731f09283e01786c90ad625d44a9897b032a16f466e49bb92ce27544d784731d06031a4a4c957134a268c7968970926725bc4c786c913311d2e3a58a0d13d21aec50d474b82e6287c35b89330e960f460058173143e26744a48a171862197c1e8428b8516478a1e8c9d902e6287c1e889b300163994b55962909da4e645ed89c69293170c005474b930a1d2c50d49338016286c45789850e971b244f441738f0e05cc4f4874b0d8a286a3a5c1730f0e24cc4b5874b13662b944f449338f0e05cc3a589b30f3e4b4400580cf12920d641b589331eed25260b987871a6227a23a5c1730f0e27a42dd879f25a2002c4a489d90e96033c6a989ba8e9727642dd874a93772f044c2494f819e0e1c2e2929492970e1487449498f3e4b443c382eb00160e0c749894b1292135c6a98c4d247225aa4a5d2c7251d2526005879f25a2251e8718cfc928711bc655493b83ea53b20d3c68b034e1a3249bc4d709aa018c0498153105d24ce0ed8984925f)) (q (ReplayFast.packedGroup 6 0x1d942e9861f0b46171442542b782e604f4968865d1432029c505809d056e1fc427b86f90e66284a15bc17301be28041e2813d25a2286440f879708420a3414182890a02002c0b9813d014e282c1e292d1143202743b187e50d56284c65b84db1282409c0f0871f103e123c3d9880f22e6202c15b47b38016168c2d585c5282a4a9c07b46ab8a0219849f586ab0de91e5e0b989d70016279c0b4805d162e16b42e285cf12d119760b9813d25a2037c50080a71416027400587690eca2f84509865d0ba617a43f586f914321cce38f8abe8cbb05cc09e899b138a4b441e2867113ae0f843b2865d085a4b3201bc00b006e1fb2338c00b123e2c2c3098bd2825b140c283809d0ece1d8c09788e3025a00c43998d96891f002c0b98983027a029c505809d0a021d9c3b190170d261a544d884db03c2250464e92a7019203dc8598357091e0ed21e2c173014e282c51080df140214043388797078919c60b9813d25a2037c50080a714161c3433847978e3a1cbc4898a128ce34ab450945d9819e364c3f38672847f450c40f823e8b9f15ac2e743c58ec61d94685423f8f7a40c210fc767202d04f60b989e702e6087c4d8823f03b6260c0538a0b027a079c1e2896906d2070c04e8c7c878b4914005423f827a002c922817312d2002c11f84d501d205cc4f384d701be14044858a1f1d4228641e290e30f090f1696c8670847f05cc280890b143e04f40538a0b0016165c06890e30d163f8c50c8a131b16279a10fc0a701be04f410f823f0016251c2cb423f80160bac26b84d519fa559c9cb90e301ee252c2c9832d234e02ac0af814d00f2524c69a421f843e002c09e85d90b2d087e33d8cfc827b1404485817301be029c09e821f047e002c985896905d644d42f4861b0a7a1a2c34690e3249e29446a9832d0706275c95481950b5a199433180f701560f141ab820900fa438460d94ac847f087c09e8173014e002c2ec85950b8a08fa36cc6631efe06ea11fc5ad13ce076c0ea82eb0bd225a467e866301ee42cc1c1823f13ad17664a3800a843f05cc10f89e689830184a99421f82e626c409e85011216037c0538a0b013a002c91c8969098217644c1836903ce010410f8d750cc21b54344421f8a02029c09e8173001648e44b489831216037c505821f03861e5c3c1868b0a7a1b6430d4797838644d430d853d034d087e02081e706d2027410f46d980160344109850112160cb43c194190d15176600581db072e3ddc06890e30d1614f430d44c1827a05cc00592391c9225a44eb85e9047f3fec50c413d82e6002c3b184d709aa16242c78ccd06b208fc8d39289138a275c09e84c11362480406e8c3c8983199483d423f80161354074867b0f09037e0b980a7141614040058ff1047e4b4406f860b2306181c0ee87970db2179c3d9892300a2176462192830981248e0ee800b0d1a59ec0e984d50b12506c90047b3803e2d823cbc02f14421c9c50c46d98c3e05cc01789231441158633082d7803e417a129c6611f5d08fe005860901bf14040b985df0c3e00bc51080a714161d8c3b295ca814f05cc280800b014e08fc06f92d125a6197c367825314021824b2685610bca177c01f8597252633243cb425382e6037c053823f14321b3c4c189e725a2027428085cd0f66284c49882d704a624dc48f86d8926f002c585867d0b2e29c4b40425382e608fc06f85cd0f6628840058a131432094c96842d782e6037c0538a1913ce1b3c00d865f001608a44d889310b9a1ecc5098983013a49cc4e289370db208fc06f92d105ae3a2c48f493782e6037c93989c50036197c0058229136217343d98a2100ea1bb236cc9d7058a1b64461493181be05cc11f80a71432002c96886cf126e184c58585cd0f66260c32f899b1262288448f89d704524a044d89657138924de2808a71001524c60b9850100161d8c3b2807514f21ffa425d5c712d11ece06f80a7047e1b3c32f92d10a02002c386803f0dea053c37793eb09aa1a84514934f0fe21aae4988784839f105c0e787f08ce70e7491f44fb80e6164a06fc6cd014f029c06f800b07a322bc1d6c04705d10c5e005878501d20c5c52242e9a60a04762e19022814f047432f80df013a140400583ad0f5600bc3c280531e62170c53896ab0ce61524b1483d12306136c71684c5014e344438e80c700162f6441486af1d120ba44f4896b0b7a13ea174c7631f4d029e0058a710cbe06e435580a712122aec02a861f05d11eae501878f13251d2e39f86f687a308a400543ad8a02037c08e83d10b9a197c00585c31a9a29c455583ad0372454405196152b2e588c02e9419211e1a1a1d6c00b0a020474538865f01be2aacb558d4d1e62173468883ad00f21d2431e882915763a242b643ad81be197c688871d0a0219cc1e885cd0ec60eb4899805287a3047406f800b18620f442ee878f0bde25542e18a172a5d1abe4c2878f12dd19ce32f800b0b8629c49cc45dd94361e3c4cc43ad80163cc42e18b031a9a29c4034882101920eaa174c7630eca1ffc02942939e62223c581882307550a1e3f18e3d14d109463f882931b25049603e878522a252ca08ec00b0cbe047426b80df0f0a04942e482511c7a5362128c00b1862011c2e487b51d1213543098d930b1e1f8c0e980a720790496005865f023a135411485011216037c09286131b26) (q (ReplayFast.packedGroup 6 0x2d4c27b84d7082e178c415403784562f840ac8823006e1e2c3ac899f1326188c2e8403794422804311803684571c3432f8609298a34cc11581592522024426b860482b30564968882b17c11d663c589890cbe1d623b1c53709ed1d663c5879f25a2267c38687650eb2262c93784a31b26264cb3086230e3a2ff23acc4450dda2eec38e89930c1223e494845d19a821d8a01bc7f50eb2287c01b87690eca1d9c3cb85e90ba11e5e386926e8ecf1d6450f876727661d8e386865f00161d8c3b2822909aa1a1434586cf11fa2eaa3b3c70d0016242c20e8b530a22295a3acd2d31a8226c432f8c9b15dd1cce7cd84d700ed041e29b927081cf06541bd8b6701ce041a384c7652155067e1d28e9681ab0e243248823033e08d406a46ab93661e3c4c445d38b8615945e88ad68a03501478c444f91022142210ca471e823bea06fc96b0f1e2552053c9e90f1e263a04ec04f10f9010e0208042806f027405385d3135e037c005842112ae00dc4d989a50f1e262432e85010b86113c933465d805e26a42f795c70b864d144d145d3a54e108406f80a7043e002a2d0c3dd055657c210fc5c302e637240d1866309aa33f499641a3819203dc859409d843e174c3c7898f0842037c01b81a30d5e1b4c2ee80a7013a140400585c3265a13542d0805520c230622e9c00b01be0cc4053821f0842170c9968f190b9e44646b385e9006e068c3578a171a79173e9978f188b4319840ad8fff2b5e1a1a10fc1a3014e0cc406f8421008a33ec4c08977043e25d44a985010ad606542de95c70b9e193c2f48c2912f5153e6b39095015a3c2c78c43178b864b2a10fc0df0736002c0d183310842029c280804519f626042e18b03268a2944029844f193625fc76780c68347068c210803701be029c280821f062e2764198854e862f087c0d180df014e1404005878f0b422634330815b1936170cac495af062e03447bb45a1843e0cc421080df014e14042a7c00b0b86231c227c66102b61bbc3c290b727ba15b42ad85a6843f037c02a809d0ece405c06f8055006e029c04e8a0d140e549c50441a3806e037c053809d0346015410f8a0d140e4444504421f813a068c06f8055043d068e06f80370842029c04e85010ece19840ad86ef0e3a068c80b8a0c834711fc10883310f1e11f464d80c7016a068a210c03701be029c04e85010016172427a93370d5e10841ca83a70102113c3c7898d20d60b14939854f0cc2056c2dc93a309aa2a122a7c9971cc24a72227c0df0016172404e80a7006e4cdc27a8421072a1abc3b38a0d1366113c282c055202d113e06f8421072a00dc4d980a7141a002c04e93370b9213d435785010ece19840ad954d0ddd108606f80a7006e1404210800b014e037c01b85c91f76113c061850509ea4cdc3328aab24e641ac3c79366889f113c06f450581be029c01b85010842113c05380df006e002c2808421019a141403184d72129141605380df006e002c2e4850108423eec0618665229e014c99b92eb09ea1d8c2c88aab24e6593433e80c70f564f1456f8997255a2652227cd670015108600585c9084205ac2c7844f00c214f4645848fa66e030c3318a84889f186c031809f218e1582210c00b25d6172492d859502ce5934aca43e9902e0f163a28638856f2bac881424f9092222438441a38ec654f201bc0df0016029c280890b049e09fc2e1888f006e014c44c87630eca068c01f90950b2a38d46c98b0b284e030c331894109d21e14345953911fa0a3414b8abb01de11d400894a9153d0a5e816863c834700dc06f800b014e1404485824f04fe48442e1888f00a61d8c3b284d51e3253fc54d82f91cd60a5c2d1861f03450a5e3b2876314fe4eaa13fc5c3265a0a4c9cb8f19265e15b2127c00b254e170c56d888f008e06848ec417382e61354622403781be207401b800b03e2037c40e800b17c20154097824f014e037c504809d0016223c932424f814e037c280881d025e002c5f082af006e1fac6c9828d00aa242c44785c3049e3c64900868a849f002c06f813115a60d6406380a70a0203742d0894102e641ac09e876b0ec6309c19d4173988a4a9c88e413da44226ba098d0cb157504be40f8670825b064c0c7834081bf0f140b9813d25a2037c50080a714162334280800b04fe271415b812f0c26364c5858273025a174a097c17304fe271406f8a01056e04c409783c50fea04f44cd80a71416233404e876b0ec61d942478a130a0e1414096824f07d22864813871f0dfe22c48ed875907720a5c227427f82e6002c2108a13014e282c50c8501013a1d8c65b84db12820bec3c2827f0a02002c0b9813d014e282c9688a19013a1d8c2108a13196e136c4a086650cba1fc48ce84d7120e165c9f8854f0b5519765578b0a84ff14040058173027a029c50583c525a20abc50c809d0ec610845098cb709b6250417d902703c21c7c40f80df0ece184c6c987e704ae197433286ab03b245cc2d587b308ea09fc1ed46ab9306405c4d8846914a5197600581730a02029c5058a19013a1d8c2108a13196e136c4a085b8884304f496885010016198438693a31b26123a15bc3c502e604f496880df1402029c50585010cba207c4eb8a19056e17a43f184210ba7249c509442182e602743b18cb709b610844f3448f827a4b4438686ab09ed10860b9800b0ed2) (ReplayFast.packedGroup 6 0x273c4118a031042014c06286d30d9a1eb44fd879902360544063810f22ce264a0a8c6610d9a326c7ff8fbb09aa32840b58bb12571046e1868071139e208c50180c50da625ec3cb89de821f0c3403889cf1046208406286cd0f5a294402989ff2182031c0878cfd1351043e4fd879902dd03162e1830d00e2273c411882113be280c0298a170f7625ec1cd838f0f5626a43cd8bed2d7a1e5a038c9df00e2264c0629337008a046c087839f0f2233ea087c30d13fe046c4fd80711326031499b89610b7a06544bd804106f63fec2f4810f0f5a1ebc7dd815113523bac0d1415186f6010416286bb2b55043e0388993018a4cdc4b0897b008227fc08d89fb0d76043c4d481e72a09043e0a8810e823701c44c983d1018b0c340c8805313fe207490e9697061a064402989ff08fe20740388993006625ec1628a03243a002c3648ce313fa198408d86cd13f603140bd933b0d16070c3ac8cb3135105ee23f830d0322014c40e8071132600cc4ff897b140648740058ce313fa046c36680c50cc219c4377411b80e21e844c940338da623541cf81db0b36090c022811b00663fd4927832f01d2573c344829109a60bc438d4071861a0644029881d140611fc209877902f627b414d8887061a0644029881d140611fc209877902f627b414d85c7061a0644029881d14061e3c1fb84130ef205ec4f6897b0ece11fc14d8ad10cc21eec1ca89a900e2070c3438ab9010a031400d910c8ecf0dbc186819100a627fc40e8a0308fe104c3bc817b13da0a6c90e83f70f1e1eb43d789df0ad616bc328818b1bbe496a0bdc30d0322014c40e841301b62b4417f880b2d7a1d9c3d6817a9017198436980830abe29f4342476792c20c340c8805313fe20743b38a0282f7104c568830d0322014c40e80db0eea1db450182ff08fe30c44bd836f2d7a1adc36687af13f645544d4901703ce1c74837842d101605ec40d480ba4b602b48874413861a064402989ff103a280c662921d0b860fdc3c787db082629642f486610df216446b38fbb0f0a135c55b81bd01451d9eaf7897a8eb3171c6e480470342065a338c71d11851816332865f0db10d0e3cd906e832306443fa847f10520c32121c1db0da60e7c1218247054a3fbc8328c3b2b7106461a189ff048a25ec4ef88c300aa064499b80fa832327fc02a8727032227ea1a1c9ff048a25ec3ac89ff00aa1c9c4fd86cd0bf10c363cf830d139e04c402983430f3610ec33889fb0ece27fc3028b388ecf27fc0988053061a273c860867113f642ac1a146718d9a0c344e7813100a60d0c21d879b0ece27fc2c286708ecf0c343668f3113be1d9c4b089cf243a5a7a3b3c767174e27ea3b3d01512f60c344e7813100a60d0c21d879b03ce41bc64889928d4b1c9c4614343935204c41a18a0300a60c344e78f8101f601543528389023243fc06390cf13f51a964c989a91ea204c47c08053061a273c4ff897b0d4a3d5406346a592c20d0c50189df13fe0c344e782af23320d142f48ffa868726a47a8897b0262014c18689cf0fa627fc0128ad7168227ec3d587991d022fb4188d15513f904c64ff8343061a273c40b842d0d4a27ec0988961062226a47a8902512f504c6098805513fe0c344e790151f391a9656b85c70686205c35280c721fe1b3432f842d061a273c4b08f8f1ba2264a1a1c76706851f9690e87da86870d0c4fd89a9062304c402a89ff13fa19544ef86bb202e25ec12283108eb3230c4ef43439ea225ec18689cf13fe0b144fd86bd026201541a1413195ce04c21a1c8a113bd04c63ac815b13f60c344e782770cc226a444d8d490e8a277c31c834313fe04c4063921d2b8e1f923acc6610d9a1d6469c47e5920a258480a897a8623362c501430d86220c323cbc9fd13fe0154364951c8ecf1b3432f886723511d664338d6e861b0c3446389fd0eb227ec50189df1b1627fa3acc30d1bde1e7c3588758861b27fc3cf830d16761e7c1868ecd0f3e37bc4bd8961062227ec35e89df061a3cc495c856b0e5f16f4897430d861a1e5c4fd430d93be280402987671bde1a3c75a872f16022cfc4ff80ff13520c340638ea502dd0c364ff830d05da2e048928a0282df11140b7472f940237bc00580530ece1cbc04d80c68e5f28046f7830d243a280c081802515b1040e4ef89ed0b5e25ec36189a913260d74347805312c23554020810301ba1ecc30f85ab29761f944fe872f17e51f9633080c51ffe1ef627490b68f6731fc4ff479794020c463668f311bde1b34580831121fe0d641d3899313520b7c4b0865f13da2ab455c87698386078a3b3c7990f3627ec70b89a88eb327ec4ff897b140209dc4fe87590b3b117c6768ad91e9218e42ce82b3179d1d66a8489a88d631b3484093e5248e197c36686b10c722f7a186ca0113fe0c3470e95bd00a614f461b842d08a626a43cd82770ce322744fe460594022b4413bcbe104ed174686982fa84570bb47f9421b903e086c8408b4922e6555440b421b903e1fb43f7822b0ba2116422f89b1005e280440f86711616184c4fa85710435174640f8e7714262864505871f0caa17444cd8383072e26c46a589828ba3207c73b802f1402284c3e6867116161c64309816713ea12ac2b885d107163a322e8cb7d141508ae40f8ad482b334e46b784592aaa15542ac8d24806f2f843868037083a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xaa6366838f0f76197c4378aa30bbd08064f4802b14462764ae3921d204a379c972408f8056286c4f485c30682285c4c286c91446023c5818e89071e0e6c100878505521d9c17d84d526590aa64b585bd0056286c4c286c90b86288c44f96ab166e58a2100c6610cbe4d72047c5c3011e198c332920127e21f7a047c6cd00560d042e18a1b0402056c15484d509ae023c14b8a2885531b3450d834100561ecc100815b0b86288c84a8e350d1632845b182a928c508064f485c3142e2614364802b144628549ae830f071e2aac9538cfd0df2027c10047b38d9a00ac50d89e90b860d0450b89850d923324a2881518f0a0bec26a86cd0b86054400f8e1e8683170c50d89e90056276441487b515ae1b4c5e483408d43354c859454f8556299217cc1af041104862348e988057048401542e98e923cc431c86a1238904860908f5b13b104862a7871d05f2048450689e914360ba435d847f0f661d64330815b130a26cc37782c506c6079c99d87aba1ba1a2a2a7c9e914361ecc1a0c8c313090be609082f914190ba60908a0d05d20be650a865500aa27a450d86bb08fe1ecc3ac892e85d31724090847f005e1ecc3ac93370cc2056c3c2936705f60be4100c4d51f761304542412182420802081c5310205080610087b3130908064f48f09143600bc90e89f70b5e191c30f8651032601c44498c4f0d920844468871b142a01541a0402b94361ecc4c289e9005e25ac01589d91cca08040908f6c84030dec4f485bd143600bc7fd85e90a9e4872015c7b3005e01c44108201133a0ffc17483d107364d140158a0d018e231c56980ff142a002c4fb89b30ae24dea100c82113d225ac2de87b3130a286c3648f0905fe1eac798912f2571048617486cd0cbe1ecc0238f310b865aac410962909b613b43de812100d253fc10087491a211ef64c289e914361b244b585bd2c490ba63d9804705d2286c36683ff13b227a4017921d2b8e1e844b547b3833e1ecc3de803313391ef6369928512d600bc03887b31e9627da3d9c9e90da645144b585bd033e399458185c307260e7c784864f1a7a187c2f48abb212a164c08d8eaf0cbe020ca0c86d3228a135c26a819f0d0e07440ec80632d02359c2f48d3c8f5700bc038921d124227da275c01b09d649423cbc07908da57c23c8c66309721a12177c2ef21f10b2606986cd2482197c6f382c91fa63424a0c80e909a6187446546758d9a02346d4867519351d9e936865f0d9a5aea390ceed23e91c6e33086cd0e7a4964b1f8ef11a22382c85e86ef12121bdc8d890f523a2081a360c15f08e916a6330815b0d0d16061ef83e7151a031c2348b4d22622c522a4c8af006513c605980bb105d128e6eb8c1912ed11764ea8367135d00de3868037082e10743f84281873249a201bd32923664b6c2788281080e117401b8c950b5100de14080370a921604950445d8c1253ac09f8fd716ee1d4a01bc407236600dc330870d09ee128c6c98bc72a210a062788549265246cc96d858105021b0422e85448d833a9496d85a99432282c7898a00850346cc7f8828089e34ca48d98a21143a267c3c584f08a9346cc0848e4889e34ca48d98c0c88bb1e2c4c98fb522650a5e85e84f10ab61bba091caab2621042676293292366171414386610246364c30886090fce0a5c08480370a924c4422e8aaa8a934afc66d85e901364d044dc8ba3194d0a5e12f93a3156e42f428b82970b4500de99491b3006e1b54140445da6224b6c2768a4c82473b1414387f10b22135c29b41098cc204243f885910b2614dc268852f018633ac37a4109874619842a493291d8a364c308825d0fce0b4c091858f018619c422e80110c7a4adc9f5951b217a04242d4445d9a6e1174ac5467189d23352091c3a31762048c33884b7149a562a338d4ff156e09640088be70b491526304916b0a9253ac28985368b031adc140d329236619843868fad0d0a135c26a853720422adc27b82811b251406aa28684893b18446c98609233a463c9be425d8c22364c304825d179905d60ba817d024d104e33786c087a30e6c410884686230e3c58d845318b6482a186c72b11b50a6e012936a823742542808d66821f170c84a81039c6a186a038c071139e043c0818cc11326285c2d686d3061a208c062921d13da4a144b08d55023619846648581135106462258b288237031403889cf061a27fc41189ed140649ac4fe4103821e0c3403889cf1046031490e800b13fe280c41090c10206346c390410382061b340628191171e258432f811b155a2ae40e189a913da53d44c94191818a040c3668071139e197c08d8aad1572070c4d489ed07360e9c4c994f512c1040e08d830d00e2273c41080c5021e208c90e89fb03220e6c1d381028323043c062830d00e2273c4118a0313fe20844ef89fb1b1627f4330921d001643043eb86f90236346c0818fff02f6171c5148b8e82f712f43de411b861a01c44e7882113be043c4ff882314060e3c012854313f6362c188410f861a01c44e7810f023605be1cd88230da6076c9428045093a091cae482d31a120b248d78faa82370c3403889cf1042014c08d8627018a277c4ff856b018e208c0058a03117a25ec3648e731061046e06289ed061a01c44e789df104648743d9410f818e0c3403889cf1046031490e8a0317fe264a062c30d00e2) (ReplayFast.packedGroup 6 0x15493589e3140e341c4bf802711863222013c10b022e03fc68380270065041608b810500660f441e383ef0bf6320a1f7c117020a0bb408583ef12c62e0435943ef822e0e842e3810505da00cc1e8810b01fe00bc03887c30bf61e34683939b11fe011c02f9001018207546008326878f29844e54105822e00cc01780710f1a031c08285ad0b5e4d141e34105818e04142fd8c7f00663d6c01780710f1a0f1e72989ca820b00cc01780710f8617ec3c68105118e298421289e2820b00cc01780710bf6191c6278569018e045c08580ff006600bc038878d0af61f4c729810507e20fbc4d188b3106a341c17388e51c5235c44ba4365934a27849bd89e2868f35d434441178216045c4ca80ff131200cc01780710ae217ec3c68999068e171c7ad84f5131a25bc59e81e7058a1af44c7931302b619843d585af18d10d1e08b810b006617ec98988c72d25045e019802f00e20d9408b8f5b118e3d2c359411786ca0d1c019802f00e211f42e3808109ea045c3e185710bf61e34662942f24561f5c45f89cb116632244ba86f90b5e19842bf8583098a1324278868b0cae23f47ee86f10b72136c3a283c688fb00cc01780710af61f0c2b885fb1ee90d960858033005e01c43e185fb06c90d1e0858033005e01c43e185fb068e0d968ea810b006600bc03885711eb614d21a3c0ff00661e7408b88c7135a26946c589ae822f03fc019802f00e21f0c2fd87bc8217045c019819f0cbe020c368810b005e01c42b885fb0f1a15ec3e98345008a3fbc9208347250213b463484c2868f03fc7038033005e01c42bd87d3018e308c6ae8f171ad20d9466541178d9a00cc1a388212d32031c463857b021603fc1ff84490fa649ac08b43478d9a202c019865f005e11f41a3873d227e1c6a23ec7d3006603fc0858e290af600bc03887c313aa35747c9847308f90d1e08585fb24d60d1a407cde313a5202e07f810b0cbe1eec1d58149150e03fc08587bb075617ec3c684731cf5042e366857b02161e845c787fb8cbe3212085c0330e9200cc2e3806881ff03fc01987df0f46042c1a6882110311f7e5978638821715ec01980ff0a9200bc3d191d102151e8e3a38749241a00448ff8a5d12a216aa2a4d6550c7215244a18747069915261c481f31f290d364a182c989de0d342d540ff806603fc7ad875881ff0b24019857b0fa603fc8aa85490cc2231c67e8637184516a6330815b0b511526330815b0da615242d4d5b30b5103fe164803301fe067c98c40ff806600bc038878d01fe28246f18a0681ff15ec16480330d6632249f285f31c7e03fc06384490f46362c989897706ea35e23d1c9991ede0dd44c042c9859200cc01787a300e10b2616482f3006600bc03887c30af62e047c993128d67395c4ae454988d20bcc1c988d506a20b5e8f58cc8859311fc019802f021717ec3c68c3e80670b243e9857b05ae15240128f5102de00ca012c0d307120bac0128b6902161e122a4c2c905ae15ec67b87fb059215ec67b893f0d650b5e2a487df059215ec2fd82d70ff70094359c7d30ace591a16bc78d0af6379c16b938c8a9315ec069807100a6152435989e48fbf0b242bd888702ae034c03886b32106263a359c0530af6034c03886230bf6194e63f8c50859315ec329807105ae1e346f380c70bf64d7c029857b0ca601c416b80550fa6379c06382c91a061bb44d289ad26e60c3c4b842d781a6197c16b465380a6188c2b887d30af6233c2fd878d0d664acc3ff87df165a15fc05684c500a64acc3ff871d23c238e4718866102b61a1434586f10da623f41cd86528fbf16bc4f0872713c91ace02985710af617ec3c686cd1f321be42f184c50afe16bc1a28c330d651c860698a9101a6199c6f391af0f0a03a43908dc28f7b262466289a28f6f188c7bd47b38cce54a23d1c581199d0b5e6f3801f05ae4cec2f1414382de050a2f9c26f10420e3c4868205163615746cf45678d9a0e3c9f28543127e0092013c57b005e37d441080268a9317d431195ff0c461f0c5ac40279d6a0e6c3db8b3f01fe43fc2bd80d300e2002c2d688c707a2009c02a857b01a601c435b87d30af6002c6028ce32cce4dcc4b289e3016225fa0b1d0ad00ba058a1b2c5eb085e0d942a491c1204a25da2a4c47f076e15ec005895d12a615ac16294d312ba254c36480fb00aa1d7a1b2c47f0bd615ec022836511aa090c4aa824517fe00aa1b2c365085e3f6c296c24500550fee81c805286233c542038310869f1bf42f984cd0ace140c296434182820f5a154c519002108069e88072811f1e8cb58402b93d2286c04782a90d9a08040ab92850682379c01585491c4900ae4f48a1b011e0aa410081570056288c1a08de72726031c4d9879b0d9a4a1402289f7161205bc1d2896b136626741af950f11762cca1a0c9e91436023c015834e855300ac4fb80d318b9080601586cd0402171c5c783fb15ad080650d808f130a25ac100865f0d9a00ac4f4834f1bce1ecc4d9886f068249042f482a88f67379c063800b0056288c3cf879b0dda4cf45488074868300ac4f48a1b011e0d3c1a08de7130a25ac100865f0d9a27dc2d7800b144621bc50a9241113a0aa43b88eed26a621921a7cc5d13ed0d062168a1b011e26144b582010cbe1b3401589f7001627a45118de7272621bc92082a90bd231fc3fd834f2679)) (q (ReplayFast.packedGroup 6 0x39e32f8fa114aa46fa041c0670b1a438c345406b80d61142032c0e919e50016073827f256626d411d89b309ba04c44d585c300ca26bc393808314a2326c608813101ce0a1c2af85c300ca020c52889af000a09fc08d85e9134a26d44ab839b0576460c0b8428781ce08ec93389b2810708ec0738131000a020c13f85c312e226ac4d286c3136a4cb444f84d51ffe4abc4d6406581ce04c40028083047609fc08d85e90b86269495989b512ae1ed458180651e32173c2b682870d560eac04d8495018e26bc1de8170850f04c4073800500ca3c6406e8b0306b20e6c00280831291019658185c3265a1654191806484ff269411d89b3005e26a42f784dd026200144ab89af0cba571c35589a3118e556a11dc13101ce001408d841d04fd05c6a218f428263039c09883a9134904c60738083134e009c4d981311346208c00280d32cda26a42b88e7f2a8504c64d3800512ae16cc4d780e701a659b47fd89a481cf1b3407389a7134a020c4b889af050e268c00283fd12ad039e11d89af010625c40028957134a010414389a3026205c445580270b6e26cc08c89a101ce3bccae3885d07c6237a11dc08312e200144ab89a500820a1c714898907562c0c3dd89a70b5a02e411d4287810625c40028957134a01042de8287104626cc4d780270d9215ac4d385c3027a45fc27f4287826201e403d80830d9a197c55690ff1e622c0455c87fb134e368c01381b313662e04843875082a30a8c1ec4131935e00144ab813102a2269c01389b3259e59b42d99087134a26d42b5828682a326940418971000a26bc3648957008216f42b58f5d09fa131426d85c31ac6169a09ec39b0ac904c60418005135e25c44ab86cd0cbe269402085bd0ad60a8438e9220810704c409e89b5005e020c83e89a9134609144d9802726e617bc4d38cef0b86166c4c4413d8fea04c4368942b134e009c12289b2826304f42f48131000a046a09ec1511a0e04f20a8c3a521e604c209ec13d136613743de413d911e04c64d289a701a659b409889a3135e0014ae389568263269c01396851365001600286d3000a1b3409e83ef13120f444d18131229e26d400287af0b922bb44d992b322ce031c1f8866102a10fc609880050f5e04f41f7898907a2268c8a785c915da26944d789b513661adc79989ac87df4cdc09e43d1800a1b4c23f8131000a1ebc09e85c90a8626bc4d583ef103a0f421f7c47f136620a426e802f1cb626a2002c13d0b9200143dd4131827a3b347fc8131136626bc5f08055244104c609e85c9171226247fc89711d9a268c3da87d307de26ac4d78e81135a198409887f51eaa0544063413189ba268c4da8c6b1cb604c21f7c13d0b922b5a143d4430c8d04f609e89a7004e26cc4d28287103a48cc1d4c9b5134e26bc069966d228d0a1e6f5813d934e009c4d983a707520a1c40e8bad00aa04f2143c9a7050e0e9c1d483a106b226d4a2183ef13490a1e1d389a3135e0ea44b882c5074226241ac802f07e100161d0800513661aac23e82870bd20e9c4d183a113120fdc26e87da88fb0e844c483a7134600144d984dd13520fdc3558ae2800b17243da847d0c12001223ec5c91d8626d44d783a707520e843cf85f900ea4882212cfbb0b26164406180cd09ae1994a6c42878b921ed41d3802f105200162e48593005e0e8406c82871b86030ca41800487df268c4d78971058a26242bd83ef2cda0fc66f3855113410fbe63f89ae87a326d44d189710e4e0b1435e88a113490f1e26b8c248697002c3ec433983b62c2c7ef8a30866f0d648df961d035706ac47041cf83de10dc19b40d79982076c7e0961d22da1a2437c853b01d24e2c26a90ad097212dcac88045215e458c2f281cf1c8e036ca0c871d0e7a0ce406b8cd7134e52f44fc43399366271c52d8a2281af002c06b8f7d1352296c4de42a988ca493a14bc47f266e0a5c06989ef13f6009c3118a0d0232085c4df42978eb24ac2106c9d1141200bc14b89ef004e283440e827700aa08344b1901512fa230c4f0420d805e27ec2f5820c852f2744504829712c60aa44f095c7103a17a432242a9805e27ec50685ef04190a5e4e8802f13f64cdc4ca82971862282440e8be120b201549324297912a2832106ca092b8e2782105c2df1e7d058e0358874822f0aa437940c5818a041601385c31399031606289db0f1e0414017807113aa009c4e6880f021f135c26a802f0abe19843c2829717ed041601389cd005e01c43e187d30c320bfc2c8929b021e130429e8a85198649cca0440c593aa1f4c01389cd13a21e3c3fa87bf0f3220a44e5856b0d76170c79886d3000225d4063811713460b7c062929b02a244f2062c027139a13548f68fff020a031208bcad30b863b6c3978c44820b274c7d289d111660414085c7990f7e4f4a082c6550f321efc30f862d0c56168c3c084db0d3615dc2bc88b081ff0cbc193816301d1025604a8338816314a42bf4033841608348bb82b31d31009e07f8027135e042c504879d0102259c08b80330fa6341c4c0905903ce02c41a588c700aa35ec50840b181fe009c4d7808112ce042c08b8d07130227945049059119200cc01780711a36015405840278066009c082861f022e042c07f857b02b6198468d85a90f0a03a41e385ab0b46171c3d68d590ad90f1e49a84b70d59009e08b810b01fe) (q (ReplayFast.packedGroup 6 0x39340a383dc8333042c74c819905d20e5672680a107b90ba6174819902161e0c17682fb0dee12e42c885c922560efc88a42e98332042c834831105d229a430d42e99d322dc437890a7233a46843c1866d014236920ccc19905d20c4629e85310de50ba6085819920d20ba20ccc1990b2d0ba633085b922be135430d859682174d84085426b931a263c461896e8217042c052826b1ffe393433683cd08ee087c37b84bd0a2e471431e827188da11ac00e426b9ffe0ff4726866d0a2e0f3437a874b02b5095e2e19642843f35dc821410b821607fe1fe96030a32181c8c185e72342097c04483db0f0654aa085d48304e200bc05290430216179428d85b90622199c052811a8217460c8cd8ffe814b0bcc052810b04e207fc7268275028e2d2c58841ff83fe0bcc05287850cbe05ca0ffc1ff05e602943c286650cbe1b6410f41ff82160364017839303fe114cb4341ffa83e0e4c08582f30f0a4524af88663028d042e179810b08d207fc1c9941f21fa0d4412b95f108ea01740af960c84af042c23482f303fe0e4c2c0835083ff042c23480a505e607fc174826b103a3d243598d9320161574294840f04ae0072135c2e903fe042c23485f305e61304135816d08563e5458a847507ba0aac1048a872be109ae23482f3128a2d340b0847506ae0aac1048a8704d50ba60ff810b08d217cc05282f3093a130417485a1072a10ac5a6891102c21d32215c16d08550e56085846905e63e542648b1485d334b43378267158507fe1798b81014a0bcc0ff878505d203dc25d909485d3042c05282f305d211a42f98b15072a0d420ffc10b08d20bcc2d0865d06ae07fc6ec8da102be24443a6465d82160ba423485f3014a0bcc2648c1f1f2a0e561ca92f11acd13260db84c91bb116861798a9c85d311a4052881d1e920ba434143118b922c82085c10b00560bcc05282050f0a197c1888759043d08161798a9a8217042c8aa838f1636081422982f30cba1e14331941b0b4119760db8dd907ba498c202874c8b030bcc726948301ed042e8aa87d300a6195c4148f5120b2042c5048a071e662782085c05300e2188c085429b998a0312052c715014a00ac013865d05e60a6c4e6838f19922a1c34d429b88fe0294015858100a6009c6f3921d0d8202942c0865d1bce0a6c0154581814a00ac0138de70be648744e6802700e21f0c0058cc50fb616044c84715814a00ac01386cb93e6379c01389f10f8201c2360cd6513211ace40e890c8d5731444f940a586221d6407d86ab1cc60292355c3110eb2046432e8de700a6195c1a28cc924e6198c07b81a324021ec48cc85e9044601c42b886a10ade2fbc4cc46a18ae2188c63f961b131d1a6ea41866d03451976122865c8d07207460480a48cbb00ac013884f139a379c03887c300160bcc3f2802707be0fdc93f89908caf0bcc6a6431190460c42052c81d0149191630f91990c8a0ea431180710cae036463b8b808caf187c47d87f122de1782322c23b103a275a1adc8e906b61234af683f311dd18b606389c48a07438c03343a980a6288213fc5070a0620ba0b8c12d0ca102de2068fdf0e261e22033c59700ce135c3418b52813319bc8a5409581320252038c071140202dc4e7817113260ea41ac836706fa0dfc4d4897b12c218b4175901b001609fc0388a0125421adc15490f08c5b02dc4e7817103b6264a1d4c07114023d941d443ef870e0bac7ef87930e290ea60388a010f4a0ea450180b7139e01c4500817113261ea4487800b0d6e0fbc4bd81db1f82438c033462ba1c619eca3245f9a9fe2efa232c6650cbe11947bf83870d41173e3c180e906323cba2dfc2ed070e11a43c98b4d08ea0d422dbc0cf25cd16ce3f883df037d16a6331922c8af31fc45b8825f1b2514d63c590a08647116492c40b780e2280405b89930f160c8a27ed0810c7113ee15184a48933207c8408b4702ed11f633381fd14e6116c87d8e0d019203e4902922285431e2c5e14221903e088411dc81f1d2902de27d80b713fa526c05b89fd0542199c24c89ff047626a413f80710a6a2802150c0b713fa0a8420b827f00e2280427b841d07a3002c95040b793fe08ec05b84fb04fe01c45008ab30f5227b41b6841d248a2582150c9fb00e215e450040b78542136c23e89a900e2280403689ff016e07f490f89fa816f0a8423e89a909f6192420b81af03ba473405b8a63115902de175838305ee2be425280f9016d0a864d482a109fa01c45008c9d07a10a860388a01054227ec2bcc6b913fd0a8623e89a900e228040fe82a112f511f623e89a889fb13f44b0447d923a258423e84fd80e228042df83a90f52383c5018381132613f4324457787064c7224ec613093915460af874c8a6b24a44bd452983021e5a286c021106620f227ec1db12f513ee1d48a0289bb0e1c58e959120ad132636083dc86870fdc014c34305be00a223ec23b13fd114602f84d70b2e44ac1df80a307ad022615a81870aba0042026c26504be0224008850d2176013221cc6c5175d0ff622a920887e32c3427d43ef80e20a8450043e3930e03c43ea82f714c639e42d543d1991e27b21d4c07114021e1c191c9df178627fa15dc5bb176d0a8636589de850f10e446d427f80e23d94500423b80e2280436289de82e301c450083730f163d943d24131ac2a09aa06bc39701ad) (ReplayFast.packedGroup 6 0x274404780c7288a28241628f5511a6265414b896281bf037c04d41b1804e023c063800b139a034c6fa8b1282eb3f34029415b81ea1774a1441198ade0dec4c0410d888a3e2a071c3310216038c2e1802f00e204349a28d6d074a08844bf898100561abc6f1410d8f3a023c06382e70662046440e888f15a625d41ac842f021a184c6c98b0b0fda0a342d4875504dd04362e18593212a043408d4119805e01c4015815b0056023c06387d10bde04620adc0c512ea10544c641198056023c063811918da00ac1988d07198a418208cc97f0fba2602071c33101c6042e04785c30cc2056c08787851c6a165434581b32b12562c05140e381c600ac108822100aa1e7404780c7066209b410890590231038e0f3879d011e031c08580fd06d23a0c07186c302e9042e085856f2a1239d48a789d28217023c84f40e38b86079c3ce808f018e03f41b48e8301c605d4020810b13a64d14883899682eb170c04780c705ce272c9a28afd2659042e08581e702321c7c398884d10e624e208cc1e70f3a35ea085c08f018e0b9c2208d7081c70b9c071833a814b06c49d040a1a55a014a047c0a10232023c0f8884e811f04640508de700e2042c0478ad1014a01540ba802700563a1c3f48053256610b440441758142042c04780a52c02001208cc24102ea028408c426b8d8630b208ccde700e2042c0478ad1014a001402a822302321b7416f905900160a6c2b88cf12b7d088e1a2802b243a009c11142418142379c005810b011e2b4405282451a0e00ac0138991139a0fdc3f2417582ea171c120802b04d6134c17d92731c261e120bac17500be09c4135d39b0b8e13d40508de70016042c0478ad1014a001490883ab1482042c82c8081011e01546f3807115a2029400292650d7a09ac2b8829a84d7002c13588c305be360c4f143ab8102023c02a84f51bce01c408580a5000a1e7c4ba897d20720ea440e8ec316321adc153c6f9092105d60ba8270853727bc94b84e284e300ac120c5c709ea009c050897913ba042c01389ef0d86023c94b80a50a0a00120bac5c709ea028493981750cc6384a0bacb0b0232379c5428313081e185c3f840a18216023c05285c30142006c33184d51f7638d4138933718623c7c023829b048203641578b0b103a1ebc345805325660a9c0ba847705990a9e085808f15a2006c0a594a905990a6e2ca8061093a123a120d3370bd2042c047802b0c3600bc029809f074e0902138c5c3014213542ca8e350cc6326c89540a1a4e60282137c5c3264d0906085808f15a2029414d8b988143028417d85c3011e09bc9f88593048201740b6908c848309bc9f8825700c652bc13793f104ae018c12085c30b2a53fc17d80a5272e170c1499596848309bca7f93f1008a170c2c9859504ae028417d810b011e02948f6809f077a115c3c294f11e6255bc24a82a70cf609041d5426f8b86042c99340a18b86042c93980a12836425a085c10b04e209bc3b3427184de0eb4085426f821622bc085826f0da2318a137c10b0da23cc4936865f04de1b44085928b011e20a4940963b2c42178c62182710a7a4b04228426f911e042e08580270056398c08580270056029413783cd2bae0ff432f86cd02490f36052800500a61e6c6f38071011e2b448c6426f821607c6013852c8217379c03880a5000a042c4e683fb03e2398c01541f1811e1b2a085c1f10216014a0f8c459104246a2085c08f00aa379c56880a5000a1e6c1e6408f84de023c0158027021607c402983e90e4e27ca0f8c8c703e10fa6047802b004e042c052826f000a1e746f380710f860f366f887fe84df023c0158027021607c44278de7014a00144f7826f00a61e6c6f886cd0f66547c1e4c6cd0cce3444705854f217a1bda137c73d04dd0ba633382651afa54fcb1141f19a36042c047802b004e27346f380710f8648746628990811f042c6f3807103e2014c3e480a5000a1e6c047870d1c3a0ba41e687f10a820f221e6c2e90216379c03881f100a61f2405280050f361c3470e83cd0b72199c75b43cda33a19b42888cc70f090f2675b87ff0cce35f438e85b9040e488a0f8c81d23f607c41f442e98f3e187c1e482e907510f260858de70c4601c21cac5eb13990ba6536881d102e07c63a18270811f042c6f380a5003619bc13381f1150229a469694cb02c204dc60495bd103a087c04741f18216379c1338071111a1fac40e80530c46042c6f3807104ce22343f5881d00a61f2405280050f3657420ccc02f079904ee2c9859509a2186a085c1990216520c0f88f25027611d20f8c1f12906066408582e900c6095c1ca83c908eb0bec64985b88793520c0f882e900c6095c1ca81990e3a02940028e4d0cda134428882ed212a174433893eb21b644ac6c9801100e200ac07787c31576187c1e28053230a1ffa1cac0a11c9a19b428893e085d307c4a4185c30216097c17485911ace0e543c182fb09724e8a174c10b0b8607c423a840f04be01841748fcf05f629d430d42e98216170c0f88475081e097c030948307920ba430d447584be0f541ec878305f64e8c53a84bd0d2d07c62e1819902161b8c0f883d91fc6017483484be8333066412f8b810f060bec2e18475093a018c26a8e34893b14f440344758dde293c2888e3500c50f366ea80708333042c74c819905d21e0cae982fa85d3)))) (q (q (ReplayFast.packedGroup 6 0x23c063868f01c63d5c029408b803a0014045868f01c60314447882926c5031604780c7003a0014045868f01c6014c3e5842f0b8600e46b48b3d1f15022e00e8005011e031c21785c30116090427a80f4811703142e1801d00722b5c366865f2d5658a4276810500e2022c015888f05262e2c21280470b1e364c30987e303a63122045c08f018e1f441f0808a820b00bc6238828818b00e44cc898f132a1b34082896f021e1614062410f80721b34082896f003a2664002808f018e02d401541058072263c4cc888f2ce250ac0158955005e483c03840c580aa230a045c5ef198501fe00e8005011e031c2178039004e27cc4c88c7912f1007600e857b0116034c03885eb00721e7c08e8197021e01fc35083a9020a031203fc01d0af6047401c810f0016023c03f80c6823b07c400e410b82ca204a050c071005e0ea2045c8b70072055c31b801d0af6009c015800b011e031c3668c4700e2010c03fc56f133254ec05c8d04808717ac36680392d2217ac2b880390c6e15ec04780c700fe15ec1a280a0803b00e404780c7008600740458991139a27bc1f088b702ae504a045c08b04de022c021820c8117010c047805301164f7c3ac80f58072023c913408b8b86591c2e186cd0cbe06d456b401d808600e404780c713aa28244f9808b0b86007402980f502b6004c0388c472c9a508a00ec02f0fbe1e8c8e28abb14da13bc27680f9005600740648b5f23b9010e01c808f018e010c08e802f00e2042ca9d89f3111e00ac2ee91888217010c87789cd021615ac3478043023a04ec017895f02e6207490e887082e73d44021413b872603c42e38a4d195a17b43dc411d80860e4c347808f018e014c1368799139a034c0098070808700e4085868f011e031c82c80470086014c3cc88550b86068499684c5023a1c9c2b5902f12b6517c4ba411d8072023c06389d50ade3e8c4cc40438d1e00e408780c5020a020402189f28217042c347879f0f320ea408e80390276272a08ed0ef13b9042e34789dd0216047209dc9e5021e041208ec5c30072023c0638dc90eb2010c053809a82171a3c01c808f018e223c3ac8043131e272c4f2817312ed02861f082e1001615fc783830881174a2c02283930da22a6201cc0390116047408580d300e204ec2f5921d13de27c4648881d014104ee04587a1021600e408e86b70da604ec0158027253d04ee08e86d30216034c005803901162b4404780c7027637ec0cb83648277047436986b70216034c038803900aa022c0408c91032e20740028053286a0a6a085c08b074238ac97585c9019e538c02382390756272419780e92d5a04ea045c08b073e011436990a504850366017807081170364015802700722b4408e808f00aa416494f808b00a620a42e18b4124f20012045c11d04820364015811d004e00e482c929f0116042a06cc03915a2047404780c701b209c40028e2905ce0a5c12080e300160a9c46c90b0854f023c06382e7085e35c406c807112f2254c4bb91c113010a5e0478271000a00e402a8ad124f2014a138c03900aa036408e827100a60dbc3cc8240844717ac641410380560a9c0138db281f7188c0294039823a040c069803901f6088a081c03901f6040a085c0e30009040e081808f018e00ac3e28039023a170c5698b41073e042c0298e6b062e180a081c829023a040c1c4810a8207047414b85c30f7600bc04782f10cc21a04ad781030b210a5e08e8f77052e30ec085431b97f635da14bc0d1005e023c954831b084e39348518283179a01ca01cd33700723944005808f018e00bc14b4039811e031c02987cb023a404c0388623007239b21d5cff90bb2526208ec11d048a1b3432f848a86df01c4311808f2ad10d362d188f10b4d0476366802b004e023c06387a1069a04741cf8b032b450d361c4959d16061524414411d8f4204720a4c66702922a1a19dc80f13a90476714811d054d0c5e0158005011e031c1f38e8312a602d45de42a78056009c04780c727de344a14bc02b243a009c85a426f8fbe1e8c1a6881a84db223c18b41739eaa014a06ed21900a5010e31b82410b864cb40718f19000a0374062824101c6001408289810ade010c4f2410f8eb218da082c04702e60684082881d021d05ce017824120b2065c111881d15ce01541538119811e3d32087c08f018e00ac1f385c3265a4164087805509461bec69540c5805e01c44c680c5005620740828f831e962732082c17315a5022e175838920b2023c06381051302275408c856f13ca06542de804104da014c42983df1876070c045426d820a27542b7819513ca04644c0826f091210b458a80dd008504161c480471fce09b414b802f04e200ac11181051606294467e42979396014c14b8ad318de20a214bc9cd01a617f4038426d8482023c063826d052e2fe40294297808e3f9c4a98977005e01c4138920f005509b61c480471fce09043cf826d12ba1a941d4802f04e2088c84e8b0284e30e2440e909d2b3909be04780c707be0f9c01582eb103a30acace426d858a023c063879f204a2404216843507be0f9c7ca83a9187600ac17c82b31e9109060238a09048209bc136899484df25f44e8808f018e0f841b78ef3282247244b1426d848227844be89d1008e3f9c1c4896308e20dec0ca85bd0082461a120c79f048208341d4424192fa) (ReplayFast.packedGroup 6 0x2702021caf30cda007c02b4039800a00bc7048765143e1794289851b05f61d4c8d090a713b218d44ce402b85f602aa013d2390a7216dc80d9243214e4592012c40d1171007664d90e30c56165a002c005004a014c062802700a6282400e8005004a170c640802b0072010c03885ef00fe48e402a407f803a0014012839b199a007400280250b863204015802700a617bc5048039008642fc02acf4312c5014e00e8005027a009201cc025003a00141cd808f0c3e170c58191c5268a014c31180710d3e0232013c005013e031c0508081008616f4021802704221a3c04f8025007201542af80c70e721cec38e807f005600140628071003a034c2f788c9011e0e6c2e1929501a229440408ee92462192c803818b109a2104139806309ae42543458311064a0a8c49682ad24e900e6063879900721ffa069c0c70f3200e45ab40c7803a0014012839b0f3e58cc1d440a7882e10743f7409f803a0014012839b1605020600e8005004a0e6c581868f013e014c2b780050e4e1e6404780a7014255a2013c01d000a00941cd80270b862cfc3dd8081019e36ec12b80470472084c1404081804a001400e808112a5029e01280c50009027e00e80051c9e0092013c01d000a00941cd96330d1e00140128043004e01fc01580a71302031404f8f42814f0074002839b004a05bc56940818da6283a03fc01d000a00941cd882315a5009e30f8053003a0014012839b011e170c581808d0b362a52012c07f000a007404780810056009c053882100a61e840b786cd01a6009434c40a780fe32440024081a422007203fc01d000a0e6c03f80270056208c0eb84172d0a03fc33f8dcc80ff002c002801d0f3e27cc03f83a9005e01c41ff88c713e2378c48c802a80ff001400e808f00fe00ac96781d701aa1a6203fc7f5068a4c0406987d3008627cc00e80050e42050c4f8831d12f10016040800b00fe007404780c7014e014c06e88232b82026c3cd8e1700090376047802b0102009c4c880a701ba302c37440dd810200ac01380a700a601fc00e808f18261e6c2b38004814f020403f801d011e031c83e80a7000a03740158027132225e41ae8ac90d9a197c07a40dd80fe022c00e40a7803a208470b807e813b0274267409f8bde01c2045c4fd0931020603f8043003a023c06386cd0cbe3a240408823104200ac02985650b8650acb55838f02b658a400284db0f36459c6f2896f12663972040ccaf00ff01fc047808b010202342b085d71645022e03f80d3003a170c040809f2c9a0e9c996408180fe00bc029801d259e034c0478b0328560e3c44f407f80fe020400e85ad068a285c7ad80e280ff01fc040899113de007405380dd0056208cb42808b01c6167406f40e380fe0204047885481bf25e482c805513de405c00240dd8086007404780c72602231c7ad819f0892362c4f940a7811e031c94b808b005648745ff408b803a208c13b408180e2010c00e85c30116014c31180a7071e2b6c581802b0bde0204504856b1e8619344b1818b01e2327476f81270ab2011c119845b242a18f2040c071003a170c0538adb005617bc04580530c46010c04780c70f32020450b80df1e86056a040c0530f3201c401c8f130101029e047800500e2022c029862310d9022e2e1801d0072453c4638e3f000a046c07185e904422654503802b25d2282203fc027005615ec00e807f033e208c5d6800b00e215c4047859d1ad200e400282690bd63d6c5f795be80ff01c42f5804300a6188c329404380fe263c02189dd004e00ac00e92cf00e2208c75a908280ff007402189dd004e00ac0eb8efd003a010c4ee80270056279403f8053259e01c4b39808f0f32412a03fc01d118e010c4ee8027011e031c03f833100564b3c6fd8823001600e40cf86b106c901fe00e804313ba009c015800510461672021c01d0b86010c46389e3268a00bc03889e5044200e401580a71ccd010e00e803900a6010c1cd89e5160601fc04589e10e4e02843ff40c58b8600741cd929501a22c0c5289589013d028600e861f0c4619d4038408b803a014c02185c31902174a03fc01d00a6010c1cd80a11605010e00e898f0086208c03f8b03011602863cc8efc811700ac0479315018d01fe04780c7003a11fc1ac84211e21010e04780c7131e170c00e8ad91e622b4c00283a50f3625dc8b3802b1dee2794a848efc8073023c063879f0fa21f2c050401d803a001401c808f018e022c00580430f3a031403f809a818b022c00e86d3048a4a14081407f8116010c34780d300e200e4047801d000a031c82c81b10056207413b811900aa1be435587d10d1e002c14d85710922465a021c08b0086034c4f780710bd6083407d96a68087022c0058039018a010c2e380dd005e01c436685431d861fec015873d00fe0cea06ec01d000a00e404780dd018d010e01c80c5003a1b740478005018e010c2178beb253103d655690768087031404589cd13aa009c0158f47188e010c03840c58116007412296710205022e01c808f018e022c842898d018a274407a888f0da200aca159409005e186466140f5811603144e88039131a007407a802f00e20414015878f06763d1c333871b0e7a18ec1e4966e820b03d404580c51962274207ac01d000a00e4045898d12ea0d7404780c7210a170c6b48174818b022c4ea801d000a)) (q (ReplayFast.packedGroup 6 0x3c45f14053a9fe014a002c0051f85075e002842283a7001451641cb800a08ba091c005024506d6002821a834f00140d34159800a05620d8c0050d3906be00288b4834300144354049800a01220cfc005185d065e0029026830b00148fe4183800a1cda0bec0051e7505d600294a682e70014866416f800a52720b2c0052589056e002931082af001496d4143800a481a09ec00525fd04ee0029414824f001499f4121800a4b4208ec0052549046e0029340823300149374117800a4692087c005122904160028fc88207001472440ff800a0eca07dc005076903d6002898281c7001446640df800a275a06ec0051055036e0028a1281ab00141d740d3800a0ec2066c0051361031e0028a18818b001441240bf800a287a056c00513cd028600285ca813f00144fa408f800a266a046c00512d1020600286d480ff0014505406f800a4fda02cc5c5019a3a8a013c0272489013600291bf13622a244eb404380163c32015c0150fb5007e23482f3009a0d5c00f8dd9128a0aac0158d4d041100ae02682f308d20d5c00f8945055600ac5a6401f85e611a40268357003e06dc15583cb2be1007e179846907ba01341ab801f246a00ae0fe96af122200ac008855d0ab616aa00fc04d05e611a41ee8357005e0164021801f00fa3da4104405985e624442858a92803f0014179846906a2007c8b8404d840a0b5a021c3d50aa20f7201cc0051059007e24d882c802b0054738802f24ed005600287750eda005403890c101b61f0c50f801f0e3a35dc39e846d141a358435c803905e62e4400a90c1003e35dc07c8039800a010c00a80710f86430400f873d01b635dc236805905b635845068a1f0eca26cc026803905da33441ea813704be018c269868b03b6411c4c24039800a005403887c3143e26cc4ce83612182007c39e803914190136002801500e21f0c4d990c1003e1cf45068a1f1ac21ae402680050086005403887c301b6007c8608d7708da016439e8a0d143e358435c871d0eea429c26985111e4e072a021c0152182007c06d8d7708da0bec037907507ae010c1e288170312346c055849f1b4901be00a80db05f6430400f8d7702fa050400280152182007c3a180db00e21f0c39e8d7708da016416d894d20ce283450f8d610d721a2c0d781d506ae540a02cc66f0cda050423a405785f60d02026cbf51339010e00a80db05f6430400f8d7724c6099c80640399ac21ae401c401f800a010c00a80710f86287c06d90c10eca198437886ef04ca007c4ec804d23a226cc1b38a930022154c862907e80a702fc055404d802a036c02186610de2099431c90c0803f005406d80430cc21bc413290c10c72001400a80710f86430406d80430cc21bbc3788265003e013402989b315fe267450f8323141a17046b0405388b20cc41798cbd23a1010e0028015218201c43e182db01b6010c191861f08b235843878fe3143e18e413282e920d24e1433e815d13d2165c90e8ca68087005403887c31ac2014c0214055a2f64942029c005143e1b144f44043800a005403887c31fc6287c4ec8ac100731d94995402b800a0b3a00fc005002a01c43e180db218204844d98a1f1d3211644ec8367156a006c133866f2d62154c23580990eca0b6c6b08ba5172e261200ac02f1c1200540a2802b05f6051c133866f003e1bdc6d3809914f614641fe90df08f5007e00a802f1c1200ac0a382fb028a04fc00f87e10cde446c02c806300223784742402b80860056002802f005600e400a402b805e382417d802b262e0f5c1ed94cb04be1d4c58881870306179c86b80aa80570014017802b00731efc61a402b800a014c0178e0905f6287c01589d900720dfc1b9836712d626744d9805700de110a01cc005005e00ac50f80531c12015420490a70816144c86d841311ee27dc01c8a428057014c0178e09080646842898ab511ee00e4015405580a600bc70482fb00aa2d2c02b806f015605a46d293870786119c08b406f805e382402980f700af2ad483a851921bd01564ec899d07be014c0178e0905f61d9458789b300aa015c209816d2b6e00bc70490750cde4b0c5474057805e382417d876d209202aa02ac1691b4a4e1c1e186610de1014e002802f1c120bec3bc876500a6144c28c86e70dd61b841ee83db256e0ff47e5808907be429c0088467145a17840b6842b05b2015405580ad00de1efc185899c80ab00bc704947b00aa1efc0374055800a07845168779144627645c689b280a7179c0178e0905f602240294015805e382428d8af30bca015401c8015233500e60028a1f230616c44fb40158aba19b412f93a305220f6481682b50029007e0178e09003e00e40a3401f8bb600bc7048267003e1a9a02ac51b0cda006c0178e09008600ac5798633138209945a593eb0dee014410f83d8808700bc7048039828a04fc28d866d0fc2431c9f580630a120042015c02f1c1200ac01c96030bca0ff4289851b05f629ba01cc005005e382450f85e90072010c1fe85190bce286c30f95e6808700bc70482fb07ba29bc13285311382179a01cc02f1c1219b428d8af3008606141fe8055002900ae0178e09007201fc02b802a80ff460c0ff86070579015e05685e90eee1d942c189f6805700bc704802b007200bc704866d0a362bcc02183fd1382015613293eb0a7a4e12029c3dd04ca) (q (ReplayFast.packedGroup 6 0x438200ec02f00f20b7437c8223003a023c170862d003e332423481ff06a20d5c07d822704621a3490084d70b12467a00ec223005e01e406f810301b2023463385e90bde007415580be8447036403c80df005e0234111809e855718b40d082e1011e10742818cfc805f00bc04f830b078e0b742e28c9d129e3b7c0788559011e18e44a182e106ae18b4155801f128a33248ce84d705f90f1e185802f013e01e422184150c5a0b8404783c707dd105606e82ae861700bc04f80cd03420b7c047819f804a110a017c3dd005e01e406d819f0615004e53380130c590c2e3b983a9113a031a0cfc0bf0752037c16e86f9085a10d40b991790c5a03c417b835703c2037408c87ed081e467484785390d1a1a2c35b865f185a01fa017c3dd0af61dcc16e80db0df202fc017808f05c20b7c31680cd08d203c48bc83e306ae07840cb402f8efa0b740178c21034100be06c840d16ca23fc017931f019a03d4063819f019603041d685392131067e82b87851a9a19ec03f819f19190ab637f86fd1081013e027888b0e1501e62118079055a110a0dbc1b7013d0ab60d0862d05c2023c156838d05ba105c32483ef263e075434884d3061501e621182dd0df2114406682df011e3de4200839911e63f1c348805f088637743f88079082a021a228c00d084511262d480728847108c06681a105be023c66080f505ba353406380db2a1201fa211c42308870f7405f44419a8232e40d14205877e165c26a8205028d108e37c84230c5a0b840478383082e1fc42f4841d013e0d14a1c4423811a0b742038453112e1fc43f683d502c236dc40f83a900ea110421183551fda13ea211c4070fe2225c16e845307aa0e0c047842304b610aa220c7730ef2342a215cc65028d108e2f4877f1b262fbc04f442186aa018a043d6b92722029203cc079014a021a20ac14b06a9104e3e3843f0e6a2002205c0a10b450d4e1a9833b002110263e3878087733d2c046437586b20dd478d808c8637023459880f485f30dd404642b78f8e2af214ad02f01bd004e06f82e1011e1dcc3f68fdf0fd6004c1aa42018b8a16ac1df84ed04010a161d093b500e109d676a8d4528960e7a0c9c66b2731063e0c9818f11dd082617084350f8e201436d83b8836f16bc05641a597de0232076c46f23d201e403e82eb01b21d149e387850cda03dc0d18357055642e437983a700be14c40a687f1064202aa00bc63905d6036457380171c9a09d414a80f701560a142d5817f128611a44068553029a017497b401795ce18e467682eb01b20adc3a18d77101a297407680f906a20e1417c820909ba006c33781b70dea0e9c02f81a5002e0c6a15bc6391036250c8e882eb04ea1e1433680f70b5616942a980a1056e4bdc16b80c10ce50ffe95083fb9a7e3b5a1f4c3e90593250c3a387df05910fa61e482eb07c71f7c7b4881b20da142c00843dd81b61bec06343c98792263a1e6c54f040e1bc437b801b0e2615541d343cb81121e921e4c999011e16ec1e1808916f10ed64ca83c3011e02241da8aa9131d0f0e047812f13320ef65e1898e876b3cf4047412f825e04821b1ca33019a0d8c07a42b1923a0ac417b42cb94d60b2a185c01b061505ee276817a85e3055c17840e78d9e039a1d9c6fb0c850b663a382d8859f21e416742ad8cc60ab214bc81f052d0ec602e90c6875f173430d43ad8b9a185a00cc5cd0031005e2e68016829717340a543ab8b9a14821d3c5cd0a390e962e68522829b17340a640718bca01c21d0c5df00e10e7e2f08070828f051c038439b8bae01c21c9c51500e10e463038070871f182c03843898c1e01c21b7c5db00e104e609c8070827f04fc0384145828a01c21b2c60900e10d76287807086ab183403843538c6601c21a0c51900e10cee3178070865f146c03843258a2601c218ec78f0fa60054701402b8fa600aa18bc7d3002a3312188c669003613b449e430b870e0f8a0bdc66d02f50bc6090955e81cf252c07342e998a602fa173c16518210b6e0b28d9c80cf1074033402f805e16fa0e7c79d039d0b6603e84ea820f01840834023804613c216bc387130d021ea908086859f44045d242bda1ce01fa159d2d5017d0ab60748464854f19b4338429d8cc2318214dc669244508563cd8214852f105c545429380a239da140c2b3203909de3c18a7684e3199c844426d8cce588a134d4e1017d099e22e80c684af1c4451f42458cbe289a121d4f9011d0906a6380ac8473530404f4233a92a036a117d2fd0751086e9ce862c83f346f406d41879d1e03d205bc0b70029003e00780f4811302241b9878b13aa2f0c4e5408983a63aac4c6837f12aa263c1ac80f1045e53a4044818722f20324179806d0576002c90d95ad1dbd061e75581d303f20d644c6837f12aa03c411794e9043608e40c38559098d086e75581d306b203c4117823329d102261ac81d31d5626341bf895501e208bca74898f04360d54044824104673274119424183a603241798783131e0d64755898d06fe2554078875b045e53a435f84db09d224d44a1942517ca265c7348e7c81130d640e98eab131a0dfc4aa80f1045e53a404482399dbe08ce00582ba845f07f414e83550f0603242769223011216aa10fc5e700e1086e078839106a50836063807f2be602b20ffc6630cca03da0cbc0c700fe03d435e819683e3) (ReplayFast.packedGroup 6 0x166a680048003068c002801d0fea1be4000862d07ba031c03a80bf0232047413580dd04d61f9c1c48355018e0bfc32f8cc924e6353417d831109da1adc056856b034e1a0499d910906a616ac10f85a3124a045408883cf1b7e12920d3c2fb034e434c1c9836f07fa0b3208ec5e9013e188c0e2400185fe068c002865f003a027c00587f50df200040ad811d0bd217ec05f87f10fd64a9c09180dd0a6e134c189411d803a002c00281a30fea00040ad8771076e0bfc32f809f0df2078c1ee811d015a4a9c0918d4d09da3e7c26281a721a6077c14687f10736168c2d580f10141078e311801d013e031c0e2cc7f0159068e002865f0fea1be436783dd017e1a140d180dd063d068e00287f5034606a601a815a8347001437c83dd017e031c00e80db014a22720bec1fd04490296027865f0d9e1a1c34287f5085a05f403e80a5034618b422280cd03fa52ca0d1c11920d22dfa0bec42d0d9e197c34287f502fa12dc5ee8b7302320334222862c82fb1fd4367865f2b05041e0ad81731ab5001600e80130df2068c002810708861fd406e826a820f1be4009801d02fa068c00280db00fe06a420387f107120d5403181d924f6041c1a9825b0afa07143c1842b07ad07163c2868b07a64cec10f41a9802600740be81a301b6027c03f80051982023c05f81a9019a0bcc229838b06a22dd48a481ff01f203dc1a995f100220e4c09f84e9074238cc26141a98f8e038c5a28b5b1c02112c426854711e90016002862d041218b400287f502ae0a543168013003a05f406d8005013e01fc3fa821102ae031c37f86fd038a15d42b98c71168a189c314847f01c610b422388dd109a20e4024887311060b1caf984e511da07840d4857707d6023a0e2c655001610220d1c0db00fe19543fa8157013e002c15b417d800a01fc00e80db0f8e089c31681c5055a4ab41798cc924e6198c0ff81a3028e078c1cf833b06a605f489b41e3a4e63324331814705e607fc055827b0642078c6f642ad8fea05cc156427b85e63324939842b27220d4ca568935043d09ae8cc87ed03c70d548ce41c5844e03d406d807f0fea055c00e800b002609ec1858c710c5a027c2ba80e30c4e15cc31488c1001a0234229826b11da187c2b9857505e6038c26d84b5295a21fc64d8833011e0dd40e281e286171954204427b81ea036c03f80cd03ce30b403f80f50d8602b2113c0db000a1f1c13d8226855b52f4066427b803a002c3fa8157000a0a543fa815701360e0c1758a9b0881007600e8442844f296c06642098dda03320cbc6651ae501e633184d50d09007600e80db0f8e1fd437c8079080e1fc41b280750c46065c0ab93d2832f188c3fa865f1992056c3ff40798df2036c00e8079032e01fc03a87c70412188c32f87f1082e106429b84d70d0a1a2c36781df00361fd409187fe8413031c32f862d0fe214dc26b8597050a0d74114819f9d9e03320cbc079003a1be40cf87f1082e14dc26b8597032e3be4046419781b603f40cb419fa55a036a0cbc3bf29ee0e7a03cc01d01b601e404683650c4617a4063818d9e8602b203cc3650c461fd4017807f018e316402dc15b071a327476f8a630899013e32f86cf1bd100be9568364803b007404683dd017e1fd406d8415031a023c06f862d07c200bc1b28623041100be3fa86f901ba1faa00ec3dd017e1fd437c801d011e03748dc401d87ba02fc06f87f501ba0abc7d1862c8027036c03c802f011a00741d48013044e013c08180df032a1dac0718197086a10f4316802500b602fc381819511ce192a0cbc0df032a1dcc3b5877901c6065c316802500b602fc38187db07f2104c4204197876e06845a28d4100fd013e017808d00f2037c0cb80f5003a0ea4071852b033e18b421a837b032a09ec8128fdb09120f94027419f844e067c00942278026065c00e83a9005e1dcc3b580db011e026c16f862d019a089c2f482ad00fe31c430f8623040a0e7a156c08f05be03343b981970ed6007404d82318cae18b2113c079003a004c3b981970ed6026c316808f01be105418b80be80b71be429285270a561c0405f919d0fe22e841b24013805e023403c8197003a1dcc3b5809f0026023c04d83a901be016c05f862d0efe1be41134013803a0ea403c86f907ba037400980be832f0f7400e80790df202fc0cb84150c5a0684170808f03b610749e5808323de3f7a0cbc0bf003a00bc3bf86f9032e023c17082310c590aae1c484208463023c04f808d044f2fbc2f48118832f00bc1a2809f017e00741d4807901be1dcc3bf876b0df209140ed8005032e06ee817862c832f2d9482b85e9152d007601782dd0df2007406681a105be023c0cb81db07ba02fc0128b65081a415c89a92252b224d4403092dc832f007406682df011e068403c802f05ba03fc2218025081a0ca419380fbab22021a00ec02f00f2037c16e8227003a065c05f82ab004a1e146a680fb03fe06ea0cbc0d90ed61f4c2f782ac803b089c06c801d0c42189430f802f011a01e404f83450462065a156c01f03cb2c4c316419787d201fc06c85eb01ea1dfc3b580db01c6031c0cb81e5109a577c15641978ee6065a118c2dd05fe0b8407d862d183e47446a68a9b1ca9089e00e861f01b200bc0468227013e3d2c04781db070a0eea113c2dd04460aac2214223999235348e894ad0ab6))))) (q (q (q (ReplayFast.packedGroup 6 0x31c07e847f02be18a431387f30e5a112c517415f802a031c07e847f032238043ff872b0fe50536333873f029904e60af816302720484a6492a0827303ac1b080510046072c0e994d70212075c1e4899f032e2654017899f023204e20cbc5c5009e1b3c6c9842482c708e40b194d682bf535c3628240804703ac4348023011d050e008826304d904e6767898a80a3014409c814301d601441b083c91f65050e12080510df2535c3628c1882731c34a6b812117860902028c19f01d6023c1af808d032e1be40e581d306b207440628051033606740088fe305a202fc09080150fb2050c1ef83fd094d01460e8819f018a02fc0908015018e056c11780eb011e065c37c81cb03a60d6402882d10022076414984a902721114316840523423f8c29981d718b2492430f81a28273227440180db0c3e188c7f18139073d014600a84af095a0144148842d07fa200c214861f0c46057c1cf41d98df20ff443b862c83a31c340cf81d1085a08bc0eb87c700ea056c40041d1833e08bc38681d703a603ac047835f011a2c2c0ce80750836031c0ad847f06b212a43f181b98f8e3b3c3ff86450c59067e0e9819f017e074c097833f01b106ce0cd8d3701de0a44aa48188834f1d2443c41978df203ac0e9819707920d840cf819981d60f241b080bf03a604bc0cc419f9616106c0da4197832e02b40cb822f0df2074c1ac819f1fc61c3409080bf018a33e42f485ef068202ac03893691085067e0cb80c701d6023c1af815b045e074c23f835903ae01d40cf8153017e03146c5807f18b2197c0e586cf0df208bc924815b03a60d6430f94c3145e068e21682930741054e063856b011a056c37c8b0b0e2e067444e875d0572054a0cfc00b02424f9c38c84451b2618b43228c58832f1be4075836129ae0904362856b02e21c347d9875682e304845e141639a3209020a9c42d088a12948d0862c81d703ac4d7414d86821bba09dc4f707420c9429b4131827e0e7a096c1d10d1503fe31486270fee1ff43af82790532058c16540f7864a0e82075c241019a0a844c440ab827e01c2041c6bd0d7203d203ec2ff06ee003a03dc6691949008e1af808c800b12f44514001815a0f7405f80010752008c00286f90442037c06d807f018e1c7c461820d01ea01ec05580f700fa171477c82fd299e364a03ec0c700fe1aec06d8cb70572088404180d501fe037c0468195011e033406c84db17b618b403e81d91b261fc42cb919d082244ac75791d701d501f62d4813b29e6083c128807d01d64672041c41d03b6020c2c840f7819a088406f871f118603d435d80e309aa3d1426d84e1025a03dc098808f00ce559c0394131808a135406682b90442037c17f80d517b618b417d8785272e19ec12340ff953606e45c240f794aa17e4047927317b618b2055c0db00fe031c38f807b0442037c46180f50d7603dc95384d5015503de03d822101be036c03f80c70e3e230c07a86bb02964a9c33180aba9a202aa03dc22101be036c03f80c70e3e230c07a8175254e01ec26d80ab0cc613540a540ab819203dc91a86390b5501ee11080df01b601fc063871f118603d40ba80ff020615ac35d81311be605d407f808d254e088406f80d902961e0c33181ff295a088c870862d00f6156c40d842d02a6165c05586130299054e8718f8f011d052e3458cc903b2364c3f8918b0b2d04c611080df01fe02340ca8cfe81ff06c476f402381b6001403f80c70e3e1bf437f83dd017e00041d480d901c61be404f85eb015a1aec2d780ff0046037c08ac56b189e05c2011c07f018e1aec06c809f0ae2002c06d871f159a023c08580cd02ea32dc26f85831b8e008a085c81f19da117c08582810f2903fe06c809f018e023407f808d0ad6036404f85eb10e2037a07fcacd01273d2c0474053a472135407485c5247242fc29c83af226a05840ea805280770ca419681db01fd007664e91691dbd004e1c390a505ad001600e865f00020ea406c86f907ba02fc009803b000a1a2c05e80c903660c4c0ef805d051a1fc41d68a7105923da41d5400581261a0400280c9017b0b241f14005898a03642d48004812700ec32f80d90d0e353406481b309aa134c0ef805d075a536201dc65f0d9e065c88081fd14921a143a384b71562250c064803b06ad004e00083a907ba02fc063801d011e197c00980db0df2033408a86cf032e013c3428131063e207c0e9814b1a8e1be436781970126023c32f8685063e207c06f862d07c210bc34381c3009e1bf437f80e3033e15ec6c984d729b2054c4228859060e3e3c05e419f89b22f7488b414b8d9e197c34286870386013c0a587f11b262f7429c82d900c65a54834414b87be467426b800b0611045600e80f5019a00041d483dd017e031c047865f01b6036437c80ad022a088406f96570c5a04743f8919d081e135c3458313211e006c07587470d6a154c2a6853e81d702441d280ea823b0abc06c86130c221f9c94082d90b521354b4a83ab11fa0f64670814b0302206a08ac0f5018e036404f81b701161bf437f80e301be17ac364856b11863b94391818f0ca1007632f80010752036437c82ff07d20f746a680bf01d20b6400e868b06321fc427684c3022314c41d5401d898a1354002c00b013e06dc6034001800a036c000808f003a18b4175819f018d0076000808f05da) (ReplayFast.packedGroup 6 0x15ac016826f019a02a40cb8222815310bc7c7808c805b009400280df01c2000408080c7015a15ac1378d4d2a72088c0808d4d04de00940d386cf015218e456784330e8e011406a8011176647cc806802c81c3001405680c701c201fc35d815c81c3001406f80e1018e02b42b5800104461b3cb1d814081c30384080c10101ba2f82080c005082a18b41d480df0202188c21a80751009040600283a9004a023c06f836501da171406e808d0fde0dc410740058202009400283c9011214d44e5412d8192135403c814b01010406012800507921e2c0448101025a28f4995412d804a001408083c90112282490b89e4820304b40808025000a0f2404481fd04de05e44dc83e11656040c0cb964482f3001401282a1079104b638c8d930cbe0404012800507921e2c044878505ba07f415089b907c206fc33e87a50b5a109408140a98e32364c58581a70d9e0b3c31c812d22f6204c40d9681015205e435441fd800a00941e480890a6a2792080c025000a0f24044810103fa1cf413141fd8cc259846c981fc820300940028101079209b40128089000a14d41e4426d93c245f44f24101800a00940448101000a038638b80e084c70f240fe811d04b70204b5e41fd8cc21c343f8919d09ae07f208ec6610e1a03646c9861104be0ec4a8896b309aa0e9a080c65f07921e1432b928105ba13542d981410239038606c86572502135416c83ab00f5001600289cb000a00944c680890a6902be05780e1020100160128089035e0374157825b086a001212dc98b138610e44dc425184de008a123c4311c75063e0c786510c9e17c441a81f684830bcc05e423990061ffc216871d0af108be2c8842509ae19f48cf422996561ea448b8998844f287421a89c281db03b42c9422581b20eac2aa85572a95001600281ae81db0a1413a8590802f03b400b42238a3e03d2107d1ad0c59019e2d28ea70b45009620e80670a0600940688b0b16a61fc426b892a81f30bac1a891e901f200448a483f100e616342cf8b2684030d8c51a80de83ff050402784d71b264a420fec78b0a0107de31288da83af10dc143415d818e036c000807f187202b2092c0631b26164c0b487f0816f4ab41d4404ba19202b2002c06d17760d9405b80050a6e101c20d87cf1006200430f83a1073e14bc1928ed10b22165c10093a4800b01b400288030f9e075c5dd83650fe207dc02594eb0e2604fc055832f2839012e03688030eca012c402961117862842002cbbb06ca1fc4036861f07420e7c29981fd000a2c2c09f815d0f9e165c9d584b90cee35149e7867d059e08a409241fd86ca13da0ebcbbb06ca1fc41cf806d1006075c3e741f7885a2eec05b806d0c3e200c3e7833b07f902de1b287f500da03743f787eb07be078c30f88030ef202dc3e78089078230240df8f5283c71fac3f7829107420e7c552954882ff0d9421687f500da078c3e788030c3e0e841cf817f2526165c297853709ee1fc49d58d450cee19f4462936883c70d9408c845506ca0d4c1cf81d7827e2c2a0e9c3410741066606882450d9e342426b84d500c601cc0fb828a8303024c046414dac4e168a0a1c3250de904e60ed922f0e6501c603883a10302353a09bc32f0cda1bba096c66b1a5103ae19290b6817702ecb59816281771e0c336814707b50146523862c805f05341928ebd00e20e840c08142804704dc117812d0272031c028802301d6074c017809f0332046405d81d19d9e18b20ccc12d027200bc04f80c7026e08bc0ad802303a60d943118c590177042406d402f826e08bc09c80c7005e04b40568051039617f405d838906aa013c031416384be4e8c1fe836f270902ee0178137025a01440e581d3017604b409b822f0272031c0ad80eb03a611fc0eb8075037102ee2bd866702321fc429b8419064a1e9c75e402f826e056c117812d027202b4063805103a601fc0b1862d080e00bc005823902321f4c09c808f01c6008c07e80eb039608442f4819f0e4e1aec2b5827903a216bc0cc8ae11b8e02ec12788270996143427f41d18e4e43220cfc7270d761b5c0008c18805f04e403f805103a600dc3f8802f03ad06662d787270d762b842c1877b18fe18a40cf4163827201fc7ab80ea82bf1bb43164137825a04e402881d302be01fc6ee813682bf022c0e941418cbe31ca09bc0d9027218b43e8812d00a2074c48d82390ae2207c09780eb011e0b7c3ce823b036a14dc55285390d5a36040eb412d82be07440e98139017e02b406380510046072c0cc807f025a362c0eb412d8cc207640b184590c7240d440d8d77033603bc5fd813700c6078c0f78511025a05020f7c66119b1078e29784d3129a05020ecc2650e8a1bc20ccc1d302be074422c81390396069c0cc80010c7249620ccc19902bd07460af8139017e023c31683ed12e603620cfcdc70d2a1a4c0f788ea82c70b4c201825f2215057e0ad822f0272005406380eb011e008c0e9815f02c618a4313819f0322236a0cfc139011e02fc00a80c701c6074430085ff033d074609c808f017e048400a80c701c61f5c3828707063a20d20d1cd7d03461cfc1fe8011033603bc0a28188834735f433380990dde0d04197832507fa00448d0805682c7031c056856b017e0054071831d0c9a17fc0b1819f944a20d20b1c0c7002a0644700830d0ffd057e05f831d017e)) (q (ReplayFast.packedGroup 6 0xc4004846905e6400c05c808d0cae025e06d800100fe20448bc80f480130b9417180088063028c06c400981b617ac2b880e30249001e06c80db0f9a17ac2b880e307be0fd41f98b4d128a04ac1248893000e00243b78ae10b06175404b830504de00c40d681eb00fd025e3e6827f0ba9002606c80db0ae22d0c32a824100fd001e2b883010b05000e05e80c7005a0364002809f01be005c1e480cd00460b7c2f58009000e000c31683e1085e400c7088c3d1c4e091c627885110be0952001c009000e00b400b83c9000a02f404f80cd05be008c0638003200602e405980bd01be00b406c8005013e17ac6278893002e0f2416f80f700fe073c428885f012e03940f69140800700240038017004602f40668003018d001e07b8174800702f406f802d01b2001404f85eb189e224c00b83c907e60b7c45280e3015e000c00380f7026201fc2b488b10ca2120483740af817a00b406c8005013e17ac00b83c915c2025e05e80df005a0364002809f0bd6313c449801707920b7c07b807f1ffe073c2588048801300b400b83c901b2001405e809f019a0b7c06f80230bd6229406380e3001218b41f0842f200638440598e27200a091c2438c4f01ea214416188e9107e217c273802101ca414c089817503c2224405684db099a13e2004c0bd01b600b400b83c901b2001404f8571019a0b7c06f80230bd6229406380e300160edc057876f0266400c0598893189e04b41618487086e0ccc0eb885110c2025c2838009038e09340d640978f9a025a096c57105be17ac45280e3025a04c488280ac82670014005802d01b2005c1e480bd01be027c011889301be031c06c85eb189e0fcc06683b7015e05d400082df114a038c0968d4d05f60b64b4a81310ad2194432384830c3e372c3ae413180060b7c41a835b10ba075c46d819501ca07a419a412d81b615c416f85eb114a038c096812584fe049426587cd106e218c09985d4825b17ac570412581b6000407180090092211415f87250ad21d72057c0db0bd6038c09686590cb6224c62780af15c20492096c7cd0ae231ea092c83310ba236c072820a81ef197c00b802d000a1c3439e814f2676050405440af832a02bcaf680091066214409285630c9d030e0028641017b001400b80891795005e00b8005018606da00bc02d01ee0bac05e812d0e1a005a096c0c3000a00b407b80e101ea0bac05e807f018e037c000881101b503de06180df019a04b431681a1085e03dc03f8131040235c407a4131818600b409880d9000a027c2f585710016076c63488a88263030c07b807f02ea00b406c812d0c5a1f440d08005013e15c40058d8101b503de01680f70e1a037207bc0c3005a0364002809f0bd603da096c0c3019a0bb4239807f1702030c06380db025a542407a412d805a036400280c3013e17ac2b8800b03b62a5c82b41258c4207da083c00b13de25e482389f28187030c002864081c30e140ed81f3123a4c8a061c0c3020e030c002800b13de0aec4ee40c3818603847ea83fb1565038600280c305d6002c4e687a506b20df4aa089788187001406180e110f60a7206ec6610e7a053c12286f10a9e3e1c25e8a568187030c06e810794762aca061c0dd018603de239802d01b215c4002800b0afe13146a680e900f6089438b85310b9e1fc2070c0dd081a0bb4515943e818700b406c85eb005a001406c80c3072902de00580b681bb00146c840c3801640ac4d340b78c821e92016c0c302ae041c0d780f71a1e02dc0618157020e037c0d781bb005a037407040f7818602dc0ab810701be00b40d7861f0c4640bc31680f7024a0e240984125a33a00b406e8f6081ef0d5407b40c3820e02dc06380df005a03746fe86cf0185041e01680dd0e3a041a08ec023021e0dc418d41078e1a1fac56a816d0cc21bc43778283154a018a070cc0907120d548ce8f60816f00b406e800500163e346fe80892a8902a638686f10dde23f499d88a8805b03740d7802d01be036c03a80e102ae01fc05b902f015218b2070c1af005a01d406d80c701be041c01280c381ea230c056402d805a28ec0028042805b01b4061802d136e06bc7cb8789000a002c17380251a82026a016c65f035e001408e80e1287e323cb3185b101120df435b8337024a00b2070c00b01c104965858717083e1e4c19c8970823b030c3c480dd035e00140058227138601b45dd88030c3e078c1aa838900c62c2c0278b830135030e06e8a67000a030a080cdcf132d03865e189dc8187002c32083ca8153466413583891615028e2b885f72a1502661b389b481232e5c4be40799eaa023a016c00b21d60f443d286b707f60dcc7e0898e804b197c367910116e60ad40be4005800a040406f8025005a1c34330807901221e14096802d0cc204043c28025000a037c03c80910c5a1c3404780cd2b1602a42e280990c2209745fb94ff2329026600280df004a023c080802d00f218b406680a90b8a562c330878501221c3427b81551b1e030c0928bf7126a4f12048c62d0cc21c34047873d0de209bc6a681bd019a562c05480a30b8a055403482591b2501e6330870d00aa16e426a8079054e0204048811d110a13dc288919c80ab19840ec873d152602641378054805b001405680c70002036c016807f0d7630e2016c025000a023c06f80e10c5a040400080c7015a) (q (ReplayFast.packedGroup 6 0x60c39f86a308b61e52033c66100a23324002804f006e002c08d809f0e1a0234033812302f60cbc9f583530815019e0028092806f00141d480c70006042401b809b254e02340ef862300ba1064a7585e903190146002804f0752031c0ad80510016027c08d802d0091014600280cd02b60ea404d862300a200141d4809b0c461f24001870d080e08e2027c0050752031c072809f009e03b42f480ad286a02da027c00502b603340278005018e0ea403f956300d63d5c316404f81ca00141d480c700061c34367804f04e2019c15583530275019e04f802d8bfa02b2003c7cb0219001605d80f70006001c40f9143052e036400283ad02ce00b40b592df082e0174b6a8acd02321e1407d80e9096e028403385a70c7615b208cc7830cf244d207dc003000e022c07b80bb0f0a0c540408688800b000c00380bb103e001207bc003000e02ec14b914301b20e5c07b83ad0006001c05d9143082e0a3a07bc003047e2b32079c0811bf902ee0018007103e041c1e480f300fa088409780f7021602ea07bc003000e0f24079807d01ee0884a1f80fa81e7001c079800304421902079c003000e044c011812f0f49004600184992102207c06c873d0cce03cc1e694810021044e0018ced103e117c40a855d0196044ca4f874f03e20b448e196072011044e001881f15cd041e6a48d430c7205da07bc0070197022c0014021873206740658128800f001c010800b183900866378007133e1e2c60e4007800e31bc01080b987f6010a059c00307323f1c38b8355023100860108007002e02be52a80a6800f02bc320800707f60f42003c0af0166001c05b8025014d02de001870d0cc2012423e80ed05560e24a88933b024a2f72059c023015e02da024c70d00060124155835501ed02be003809b004202bc1b285c5045d026e1b2800301ca13dc29b84d7064a00fa003c0070136002c32083fb0a89026e3e480b30136098468640b3800e000c04d847d014f1904083409b804602dc003c0030042026c4f282f50b76001a04dc06d022602e401080a7016601b4001809b0202045603e8db88227000c01080b3071a029c302806d0e1a00dc47e86f10e3a3452059c0a700da008c05980b902030fec99540b381660082053c0e500da029c05cc78b0201029e31180e50f922ff463a96108043029c4b38003004202e411e8981070250fc63789f2817302e4053c0210006029c064c23d0c920e0c0ea8440814f029c1a2800b022a008408980a7068a000c02280c9020d049637790b727ba157446b821e8227029c1a2800b0226045600787a48227000c010847d014e043e1a2810794760f42076c6611992000c1c5870d1d7613dc29b84190926305c8a4900e814f31bc083802101da029c1b28003040a225a053c0ed0006029c0bf8021008a03241c5836500da1f3c607861f182e0e7c26a885a81db03b4083c00f017903b631187c9014e008403682610ffd03261c5865f0d9e3edc0be40a78042000c386866101ca31bc01b88fd014e050c1b28762814f1c3433080e518de008401b88fd0de21c7468b40378e1a000c2d480c9150e00da010c0211d2203b405340978006105c533809705da12541eb9591027e4e3c58582ab023103ee08389a681ef19840b18341076103b663780211d2202f2010c0c3002e00840ed8a3b01d2040c1e889030b510396386800303fe00da061c023017b040c11440bb868a1e9205cc9671c1e2662059c109000502c608192a0815f0d942e280ec815733a44f940a386a6028a053c3451795028e0e9839f028a004204bc003082e0bb45bd80fb178901ae0248003080e0e241aa8a6900c6097c16981cd0175012600184070fe253ac055832f06821b9417d83fd209900c633384f30f0a13b41a6402d805a000a007d307001d00b61cc833c8043000c20b9156802f16640014009854a4ef2003c0230451001605380038006001406181b6800702f406f80c70fa6001401680170006001c38680f722aa002413980d9013e0f24316807f001600840878371001e023433080f10eb606c4a5d8ebc80430b0c2f58c4f11260f841709003048e121c05c80b3085a023401081c717e10086161804909620324078917906ae03d404181e103920872004c00b01b20f2404f80a30dae17ac2b880e3001202c412740098016037c04f862d0146224c03f85eb018e038c010800909ce194424287610d6e060a010c5eb189e037c44983e105c2038c80182470172139c426818f180620ec01080ad099a2db2004c07f018e037c15f87290419001e01680d9000a02f404f80030bd6031c06f80e3002e0f2400580db000e18b417083e1112600c41618009091a313c8018247090e065446d80b3085a02340358833038e0c22035c4b10192025a018c02d002e0f2405e80df000e18b41f080db01b2001404f80030bd6031c071800b189e00c4004824709ce063c1a780ac801303642f580df01c60f240878371001e0234827807f0e3e02b435d8114800f00b406c80bd01b60004002809f000617ac19880c70ae2037c00b83c90fea002c1db82f308d2001c4498c4f015e0024161848d090e0654035808d0496039404bc097209e215c07a40e5860609f2057c46905e6037c1e4810f06e2003c8bc808c80130014005802d01b2005c1e480bd01be027c0638003076e224c2f58c4f000e) (ReplayFast.packedGroup 6 0x2cc2f780a507ba306200cc0b301da171400c804f0df20f746be94831ffe081c19540198b8a17a408f8fbb0325002600783a90cae031c056856b01661c7403a80a529063ffc2f7862309da0a6c4a085110c9a49440c58008800f003c001808f018e02b42b583a9016600d4066800702060054376862d193e005e36780a5021a050a00ac6cf0e3a01d48e7923d1ffe078400a40078d9e197c1d485c512b2001c27693990c59000e076800f02ae006408d83a9018e01fc39380bb011e02cc0018017013e17ec048833101a6046408983df085a12a42538db702a1024605985fb017603340a083df0231005e076800f02ae006400b811a80fb031c059915500d3036c02ccd8b0159000e076800f02ae006408d80c700fe0ea404780e30166003406680590006027a02cc00f002f031c03f80b3015a02046c596bd01b5000e00b80c9000604b446d4019801e031c03f80ad0d7615ac10883a90e4e055c23f80c501fe02fa007c001001e0164061400f80320164011800f078608a42d68069034e0fec4b6818680b30064137800f80da01640798091004601f46dc800e814b3ffc1978a7081230164076810080b3006402c835920e2008a02cc059133203b41de4059817a006401a86cf0cbe04bc07687a5265616b44ac84ed1e3a1b144d280070b72086a003c2df000d005e0728123002e20d200cc0ed00320244049813700b1007e8aa801e80bf03b402f4091803203b404889950486349a048c01901220de44b3896302064b5a048c09100320af40768a4a812300647078966803303b400c8091014a024c03e8b2480af19840ec84591a5a18e440d8d77033603bc02b818923be24d40f74091803204240e580ed022a02440e580ed164904560e580ed0c29042600c8109078601f400e4109803201b40798115001a04bc00c80ed19b6292c084411f9ee2055200cc0190046054a02fcf1d0f49007651d91a28033006400e405994be025a00cc45f01b20e8c078800d0f2a07c499c92290c72486c8ef84b70336062448889351bb60064356811f00be08b40d9401d803a00060438001012d0076097801d147603b495085bb046627841d989e4803b28ec07692a101e216b43208a4d003a01647f1817a82a703b451d932a829f4c1c17c808e829b3ab404f414b83ea2e120a2c5ef024d0096012809e828729c4940412b871e018a090cd4923f65a541e28120812b04ac05982e1205e10d410b854b1f1e3b240828095053d050622982f3001a482c1ea8db7054612aa09fc1fb0e821154132903a8007000c0c8413d80064352000c00102e1014e00080528277000c5ae4137800209a200fc001003d04ce001834a8263000c819412f8002125a096c00316b504ae001843e82530004174412580060b9a091c003117d048600081848233000c6614113800652f2086c0012481042e00094188213000417841078002128207ec001296d03ee0008eec81ef000415940f3800204f2076c001024103960018a248197000c16d40c980063802062c0030ffd02fe00188008177000406240b7800226ca059c001017d02a600089d8814b00044ce4039800200e204dc00112d5025e0008a1a81270004506408b8002288a043c00113d101ee000861c80a30004213404f80061f5a024c001130900fe00183ed0c02330a01bc341043d00b621d8342804b00040018ff7017d005e0018546802b08543164011865e01ea002c4050049000e00a8001802e001403680f5018e000c028815b07520bac5c080008007001403680c7002e03d4001802d04420042016c00500da023c001809f005a055c0ba80d9103e041c08583b8805b032c0544011875200dc000c0010136036a002c01118de000c0088417007e001406680510752013c38684f7005a0124155862d03ba2cd40748fb1026d00b6002809f002201441d4802d018d013e002801100a20ea401f80cd01b6013c3168ecf018d013e00280db013e004453380a50752013c09580870166025a043c7c70bd63ae2027c2ed0006105c58e8087092a2dea008c0030022088400880bb007e013a008c0bb007e005c0018093103e022c06d801101e5022e05d809f012603642b880030016023c01f80cd05be1f346c1808b00fd029600184070369024e05d809f07520294063802d0125029605d80a4807f00fc0648002807f001400b8003011e02a406c881f044208ec0da809f0bd214dc2b88aa50a7200fc08581a4815300dc00280a58752036c000801701ea031c04dc30f0159024e00280170092026c005811a80a3001400184170369005e00b805102ae044c0ba4051802e000c04581a8804b0ff42554017800600140638025082e06d41d4823d002e3304028406b87520146316807f00971c9c1044025800a023c001802501b2207c09781130116041c066807f01b60b7c32a87cd04422af404f4025806e00141d4804b02ca00940ab404b806e0144002802500fe0ea403a80010096031a028c005075200dc047802300a201ac03f80ad000a036c0cf80c680d71b3c00280cd000602b403380fd0746001406683a901b61f1c03a800302a60294a5e40678cbe027c16f808d014205343b4808480a30014027c0c7019a0ea401b807501b6000c23f804f06ca06e2027c005018e373c06d4037800a000c3e9804f0cc2014466480370016046c0ab80670152)))) (q (q (ReplayFast.packedGroup 6 0x354c00b90e30b1603e200ac001229a004e00e8359002600540d58a3500360004175802c803700740098015003628d200ac0010026007400a804d003e3f54087401f800200740098015009a0d640ed8d532b8a041c2d480d1008a01cc49d8050802b0004009801d002a00ec02f802703b6197c3678085003e0b3a013c01d0026005401e803a802b2cc4053800105d6009c009c015002601841a283fb01f9004e0308015003a004c02a80651a32019e4bb836b1349019699a897880ab26bc1b58980802700741ac801300aa04ba009c0150002247416b81170025018600a800307f6040c07e40358cbe00d200ac001003a0d6405d801500c2197c07386cf048a34240ed8ab9006a00c48ac853b096e018c10982cf05a6426c253406180023f5400ac01d00be005402bc0570f0e28ec05840178002354c87184d7093a005a00ac05f020628ec00a83d080bf02bc000405b80920dac05b4057816e0db404d402d9e360ac423c8d8d01e22c1c016405580020bac78d8d85123a03c4216813b0c3e3852027c0490702026a01fc0a906ce02da01ec001003a013451a80270b8a48e407484b70b46187c065403b8132276a00dc001003a06ac16b82b105ee006c23c8d8d01e240a2013c027000100e64b1836d135500d600086cf01ad007600e808722ba025a012c001048a00f401c401d8f0e00740128034807300047ea82451a122954085853b09aa011403180e903320a4401d40258f0e04040008a55004900d6000865f26561e9435b83fb0b5a0d144ac81db010900c6000865f0d9e4c0c06b402f81ba0002015c0011fc603442cb84d500c9001e000802b005e00c4ab3800680630004a1688a70256165a017c0010cbe1a1412b82771a99008600085ad0042040a016c00105ee247410186df01824dc2015c66700c20e44017401d803a024c04b86b9005334c4043402582064bea011cc210001007e38e8124801b19840064017800259ec34581db0101001e00084d709aa1a04003401580020e0c00a8081214a110200ac001128e354a007c001072e076c7bb80d11fc604e2006ccfd0001001e074807325b1000e00083990b8a04d2000c003000e000404780df023a000400683a901b2000c06f808f112a02ca006c0010006037c04780b3000e1a3c076800d005a0332006c001001e03d400a800d0c59005600080c7000601e406f400f800e000c00080df01662cc45b9802b011a10b47ed862c801b195c0034001800602240008999122e0032000c001002e005400f8029001e1b144f589dd29ba036200fc023002f000c0448025002a0fdc0038031002e00e400f8d4d25020b7401a4039807200a4001808913d61b148d140398062005c01480030112009400a83f7000e28744d7801f25020b7c01ac2d909aa29c408881be806300a40038003004a00540368031006a003c35b83fb0d8a069c4d289b9086610bc06a8045173e47ca01ac0030112017a018ca1d13d628dc4da4029800602240038025002a1a3c076800f00521b1401689a480531fd4012801507ee000c04480070d1e03b4a368029135d005e0018089000e005c1fd91a2805744045248d9516e500960018089000e03b4012802b26560fec3628b73059227aa015c025000e09bc50e4025800e003c1fd910116e61c746d840238006022407680aa802b000c4ea800f0d8a272a003c015076a001c059800301be225406c401f8006006601c8120802b055c001812f000e031c03f8727002a05cc05f4015825e001c059800302de055c07680250662031c03f87270166000c06f808f002a0dc40828f7a802b01fc00180df011e025403e862c801f000c044800d81da4caa003c0030112054a001c0030032003c00180070046023c059803501ea053c0068015029a18b200cc251000d005600180070046003c076805b1662003408d4003801e02cc00180d90bde001c011801f024d002622f90fa800f001c06c800f016603b400c8007002a036400780b30bde031c015809f00120c8c30f81c48057001c00a80d9001e02cc2f780c7015a15ac004832300aa187c7f1928109aa191c2d68e3480330f746ea4015801e001c06c80b30bde005405980ed0031005600380d9001e005404f8181001e02cc00a809f0012001c06c80ed067e460402b401987ba013a00ac009001e001c06c80c7016603b400a8de301b50056007808f000e036405985ef018e03b400a825b1ffe1354330801f019a0b7c22c80d9016617bc056856b0206375437c85a90d0a070c11a82371d3e0f7c70284a4802b3ffc26a85c51c6a3f8c08c83df00ad002600380d9001e05140594007801e031c0478003000e056c11880b3029a02cc0ad803501ea0ea4071857b00b6023408180ad007e15ac3648041058239cc0048f6b013900263fc872b0431001e076800f0012046c0598007013e000c1d480150056006405080308057003c05985fb0752031c07680ad0bfa013c37c83dd1afa0d4c0d1401581da003c004811b000e027c05d80b3002a0f7c0a040158bf600aa004c0030d9e003c003809f01760ea40478035019a0054033800f01660ea4376862d018e02b42fe800900330f742594009874604fc051835303462ea41494007801e031c00180ad000e03d4076811b0ad602ec1d480b30cae002400c810300ea013c1ee8c9f014901d606380ad0d92) (ReplayFast.packedGroup 5 0x1041a3400f800a002433080ad001e007406c80090026027c2d7800b1baa004c2fa86f90d1613142c34005802600fc004807f000a055c1d487270f6d0016004803f002601fc0568005002f362c06d4005807e002403f8035001a020403183a90e4e010c022801701760d4c05182d5003601ec0b38161006e0012022c00900d600fa021c05b071e010c00b80a2806b00fc004807f075200d4316800d0095010e004815f019900fe00480c6805331b4009c0b30013002400980290d6e00fc02280970d8e040c32f8049006a010c03c8bca808b00a41fd8787007e004c0048103006a021c7d440438012007401f804d006614ec0218013008a021201fca3b0053004c01f809b00a202a41bf803f0051014601f8009006a004c094403f8f0e004c058401b8cc20c9438780eb129a087c2848146802f1154132806c8027002400f8017012e004c51d86c700360122009c01700ca004c028803f00a64482032c01700a2002400f80d900ca35340494065802e004c04580b7007e025c05487091495014600b806501ed006e00d8074802f002400b8027803e353200bc0270c82005a013c00900e6009c0298155176202041c785e900fa04c437c80508003052400040879faa0002042c1990001014e029800080fb18ac0004079866e000203bcd1b000101d6aa0800080e72954000406d84560002033c2ef000101964a7800080c7095c00040619936000202fcca90001016e129800080af03a4000405584ee0002028d67b0001013e1a48000809b09140004043a34e000201ec213000100ee83980008073428c000403599820002019cd09000100b60688000804f033c000402385d6000200fc2ed000100760ed800080370e74000401580020bb43308033038233ca009c00100120bb4200931f250e02e2004c001003a0d6400480130356013417580150f0e076c6a995c5020e05a41ef80510512052c5c081f9003637e4318401b8892000200ac01300120074054837f0135004e00a801d001228d40118012802b00040048a55003a006c133801507a21b144d283671395005600a8009003a16d497683671349006e0008a5501c2004a00bca3b2225005600492e100390026004801d002a013c3c3810307fd00560048013003a0054011805a802b0074004801500ce1e1c5e180548013007400480170016006c01a80392cd60d1452f401b8002004c0048017003a0d640ed82a9003600040ed86b7147628e434380851572456429d82d90426018cab082d308c634da00dc043002f0004004801d01ce295402b40098002004c00e835905d62d4400a95a90002004c00e835908be0bac0048e9300ee)) (q (ReplayFast.packedGroup 4 0x3532006c0010012036a003c001002600241ee4001800a000400f8a86800300fc00280090026005c07a800101be0b14003862d04de03341008e9a800300fc0048005000e02b42b58159002e011c39e80d904de0004006870f1fc619fc01080110c3e49642308495007600e2008cc8700250036002802f000f00fc00980090c5a005c07a800d019a001c05a80de800f002400680cd075218b458f8007000a005c6a6805700be0044197867d00aa017407d8070800f001433380070e1e3f8c01e802d071e019c015401780ee00140048013009a00c406f862d07ce005c09980050066135402b8d4c802f001437c804c802b1a3c002c0090026001400a809f0016005a002c01300120f743308015013e006c06c85f500c200240098015001600140f280de802f006c09e80d8802b002401f801300fe01a400a80130012001406f801b01b217bc01480190c5900560048017000a007400a806e803b1be4330801d0b52015c3c2401b801200fc002801702ea01fc1d481730e4e02fa00bc013007e0024056807f001a005a007cc6d01bd0016009803f0012001406d805900fd0016009800f000a036400d800b00ee02040278b8100ae0cfc03186610f223af200dc009007e198403f800d019a003c07a81e70106000c3c2808d00ae0da426a80ad0102) (q (ReplayFast.packedGroup 2 0x18b4004803f000e02b400d800b001e000c60c400f802600240038019001d000e000800d000a002401f801500221c94391802501ea00640568003011a15ac7a1863f0c4a113a00dc03f001a004c6718019802617bc0084017801647dc04f401181b200140138009007e003400880cd03a20ea2008c0050046) (ReplayFast.packedGroup 1 0x28001004e000a000c0010022003401f8013000a002405686c901ea009400b40038012))))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2477943 : (runProg 6 (evenMask 217) (s2477943,get4 s2477943 0) p2477943).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z255 := (m.upC 5 0 [7, 13] (by decide))
  have Z256 := (m.upC 5 0 [7, 21] (by decide))
  have Z257 := (m.upC 5 0 [7, 37] (by decide))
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
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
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
  have Z471 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z473 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z475 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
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
  have Z534 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z562 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z568 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z573 := (m.upC 11 1 [3, 27, 43] (by decide))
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
  have Z632 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z648 := (m.upC 13 0 [15, 5, 45] (by decide))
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
  have Z701 := (m.upC 14 0 [12, 6, 46] (by decide))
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
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z768 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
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
  have Z850 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z868 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z872 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z873 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z875 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z878 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z880 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z884 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z886 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z889 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z892 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z909 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z911 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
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
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z958 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z965 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z966 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z967 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z983 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z987 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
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
  have Z1008 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1011 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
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
  have Z1054 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1055 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1056 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1065 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1073 := (m.upC 21 0 [23, 5, 53] (by decide))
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
  have Z1116 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1118 := (m.upC 22 0 [23, 30, 6] (by decide))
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
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1189 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1190 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1191 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1194 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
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
  have Z1246 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1249 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1251 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1252 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1255 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1257 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1258 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1260 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1261 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1263 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1290 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1296 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1297 := (m.upC 25 1 [24, 27, 17] (by decide))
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
  have Z1340 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1343 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1350 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1351 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1356 := (m.upC 26 1 [27, 18, 10] (by decide))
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
  have Z1402 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1403 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1404 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1405 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1406 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1407 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1408 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1409 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1410 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1411 := (m.upC 27 1 [26, 11, 59] (by decide))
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
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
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
  have Z1497 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1499 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1500 := (m.upC 29 0 [25, 13, 61] (by decide))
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
  have Z1546 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1552 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1559 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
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
  have Z1582 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1583 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1590 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1601 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1604 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1615 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1631 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1633 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1655 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1676 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1682 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1685 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1694 := (m.upC 33 0 [32, 35, 37] (by decide))
  have Z1695 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1718 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1724 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1725 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1727 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1736 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1741 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1747 := (m.upC 34 0 [35, 32, 38] (by decide))
  have Z1749 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1758 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1772 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1783 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1804 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1821 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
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
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1921 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1925 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1926 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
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
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1976 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1977 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1978 := (m.upC 38 0 [46, 54, 6] (by decide))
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
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2072 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2081 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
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
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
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
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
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
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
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
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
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
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2505 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2506 := (m.upC 48 0 [52, 56, 16] (by decide))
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
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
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
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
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
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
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
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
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
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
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
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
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
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3328 := (m.conC 5 (by decide))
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
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3481 := (m.bitC 16 2 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3897 := (m.pairC 1 1 2 0 (by decide))
  have Z3898 := (m.pairC 1 1 2 1 (by decide))
  have Z3900 := (m.pairC 1 0 7 1 (by decide))
  have Z3901 := (m.pairC 1 1 7 0 (by decide))
  have Z3902 := (m.pairC 1 1 7 1 (by decide))
  have Z3903 := (m.pairC 1 0 11 0 (by decide))
  have Z3904 := (m.pairC 1 1 11 0 (by decide))
  have Z3905 := (m.pairC 1 0 19 0 (by decide))
  have Z3906 := (m.pairC 1 1 19 0 (by decide))
  have Z3907 := (m.pairC 1 0 25 0 (by decide))
  have Z3908 := (m.pairC 1 1 25 0 (by decide))
  have Z3909 := (m.pairC 1 0 26 0 (by decide))
  have Z3910 := (m.pairC 1 1 26 0 (by decide))
  have Z3911 := (m.pairC 1 0 28 0 (by decide))
  have Z3912 := (m.pairC 1 1 28 0 (by decide))
  have Z3913 := (m.pairC 1 0 31 0 (by decide))
  have Z3914 := (m.pairC 1 1 31 0 (by decide))
  have Z3916 := (m.pairC 1 1 35 0 (by decide))
  have Z3917 := (m.pairC 1 0 41 0 (by decide))
  have Z3918 := (m.pairC 1 1 41 0 (by decide))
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
  have Z3935 := (m.pairC 1 0 61 0 (by decide))
  have Z3936 := (m.pairC 1 1 61 0 (by decide))
  have Z3938 := (m.pairC 1 1 62 0 (by decide))
  have Z3940 := (m.pairC 2 0 7 1 (by decide))
  have Z3942 := (m.pairC 2 1 7 1 (by decide))
  have Z3943 := (m.pairC 2 0 11 0 (by decide))
  have Z3944 := (m.pairC 2 1 11 0 (by decide))
  have Z3945 := (m.pairC 2 0 19 0 (by decide))
  have Z3946 := (m.pairC 2 1 19 0 (by decide))
  have Z3947 := (m.pairC 2 0 25 0 (by decide))
  have Z3948 := (m.pairC 2 1 25 0 (by decide))
  have Z3949 := (m.pairC 2 0 26 0 (by decide))
  have Z3950 := (m.pairC 2 1 26 0 (by decide))
  have Z3951 := (m.pairC 2 0 28 0 (by decide))
  have Z3952 := (m.pairC 2 1 28 0 (by decide))
  have Z3953 := (m.pairC 2 0 31 0 (by decide))
  have Z3954 := (m.pairC 2 1 31 0 (by decide))
  have Z3955 := (m.pairC 2 0 35 0 (by decide))
  have Z3956 := (m.pairC 2 1 35 0 (by decide))
  have Z3957 := (m.pairC 2 0 41 0 (by decide))
  have Z3958 := (m.pairC 2 1 41 0 (by decide))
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
  have Z3985 := (m.pairC 7 0 26 0 (by decide))
  have Z3986 := (m.pairC 7 1 26 0 (by decide))
  have Z3987 := (m.pairC 7 0 28 0 (by decide))
  have Z3988 := (m.pairC 7 1 28 0 (by decide))
  have Z3989 := (m.pairC 7 0 31 0 (by decide))
  have Z3990 := (m.pairC 7 1 31 0 (by decide))
  have Z3991 := (m.pairC 7 0 35 0 (by decide))
  have Z3992 := (m.pairC 7 1 35 0 (by decide))
  have Z3993 := (m.pairC 7 0 41 0 (by decide))
  have Z3994 := (m.pairC 7 1 41 0 (by decide))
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
  have Z4011 := (m.pairC 7 0 61 0 (by decide))
  have Z4012 := (m.pairC 7 1 61 0 (by decide))
  have Z4013 := (m.pairC 7 0 62 0 (by decide))
  have Z4014 := (m.pairC 7 1 62 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4019 := (m.pairC 11 0 31 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4035 := (m.pairC 19 0 31 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4048 := (m.pairC 25 0 26 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4050 := (m.pairC 25 0 31 0 (by decide))
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4064 := (m.pairC 26 0 31 0 (by decide))
  have Z4065 := (m.pairC 26 0 35 0 (by decide))
  have Z4066 := (m.pairC 26 0 41 0 (by decide))
  have Z4068 := (m.pairC 26 0 44 0 (by decide))
  have Z4071 := (m.pairC 26 0 50 0 (by decide))
  have Z4072 := (m.pairC 26 0 52 0 (by decide))
  have Z4073 := (m.pairC 26 0 55 0 (by decide))
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
  have Z4077 := (m.pairC 28 0 31 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4090 := (m.pairC 31 0 35 0 (by decide))
  have Z4091 := (m.pairC 31 0 41 0 (by decide))
  have Z4093 := (m.pairC 31 0 44 0 (by decide))
  have Z4096 := (m.pairC 31 0 50 0 (by decide))
  have Z4097 := (m.pairC 31 0 52 0 (by decide))
  have Z4098 := (m.pairC 31 0 55 0 (by decide))
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4101 := (m.pairC 31 0 62 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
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
  intro h48 h64 h100 h105 h107 h112 h114 h120 h122 h123 h125 h181
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u105 := negOk (f:=f) (i:=105) (fun eq => h105 ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u181 := posOk (f:=f) (i:=181) ((endpointIff z 52 (by decide)).mpr h181)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u43 := (R u107 Z2170 107)
  have u50 := (R u114 Z2541 114)
  have u57 := Z2912
  have u121 := Z2913
  have u205 := (R u181 Z3801 181)
  have u207 := (R u181 Z3803 181)
  have u210 := (R u181 Z3805 181)
  have u211 := (R u181 Z3806 181)
  have u212 := (R u211 Z3830 211)
  have u185 := (R Z3839 u212 212)
  have u209 := (R u210 Z3861 210)
  have u188 := (R Z3862 u212 212)
  have u208 := (R u207 Z3875 207)
  have u190 := (R Z3877 u212 212)
  have u206 := (R u205 Z3881 205)
  have u191 := (R Z3882 u208 208)
  have u5 := Z3893
  have u69 := Z3894
  have u137 := (R Z3405 u209 209)
  have u140 := (R Z3432 u206 206)
  have u145 := (R Z3481 u209 209)
  have u148 := (R Z3508 u206 206)
  have u150 := (R Z3527 u206 206)
  have u154 := (R Z3563 u206 206)
  have u155 := (R Z3574 u208 208)
  have u157 := (R Z3594 u212 212)
  have u160 := (R Z3614 u206 206)
  have u164 := (R Z3652 u206 206)
  have u166 := (R Z3671 u206 206)
  have u170 := (R Z3707 u206 206)
  have u173 := (R Z3738 u212 212)
  have u176 := (R Z3758 u206 206)
  have u179 := (R Z3786 u208 208)
  have u184 := (R Z3826 u206 206)
  have good : Claims4 f s2477943 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),(R (R Z3233 u64 64) u191 191),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z937,Z4137,Z937,Z937⟩,Z1508,(R u48 Z2345 48)⟩,⟨⟨Z315,Z3645,Z315,Z315⟩,(R u70 Z1089 70),Z1590,(R u114 Z2583 114)⟩,⟨⟨(R Z550 u140 140),Z3968,(R Z550 u140 140),(R Z550 u140 140)⟩,Z1275,Z1852,Z2761⟩,⟨⟨(R u71 Z727 71),(R Z4044 u120 120),(R u71 Z727 71),(R u71 Z727 71)⟩,Z1395,(R Z2139 u170 170),(R (R u57 Z2929 57) u185 185)⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3297,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨(R Z976 u148 148),Z4166,(R Z976 u148 148),(R Z976 u148 148)⟩,Z1528,(R u48 Z2384 48)⟩,⟨⟨(R u65 Z399 65),Z3904,(R u65 Z399 65),(R u65 Z399 65)⟩,(R u7 Z1130 7),Z1631,Z2626⟩,⟨⟨Z575,Z3984,Z575,Z575⟩,Z1307,(R Z1902 u69 69),Z2808⟩,⟨⟨(R Z789 u112 112),Z4063,(R Z789 u112 112),(R Z789 u112 112)⟩,Z1417,(R u107 Z2214 107),(R (R Z3073 u64 64) u188 188)⟩⟩,⟨⟨⟨Z161,Z3372,Z161,Z161⟩,Z1000,Z1545,(R u48 Z2439 48)⟩,⟨⟨Z450,Z3927,Z450,Z450⟩,Z1176,(R u65 Z1685 65),Z2656⟩,⟨⟨Z618,Z4006,Z618,Z618⟩,Z1350,Z1958,Z2845⟩,⟨⟨Z840,Z4085,Z840,Z840⟩,Z1455,Z2243,(R u57 Z3110 57)⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3443,(R u70 Z279 70),(R u70 Z279 70)⟩,Z1041,Z1569,(R u121 (R u114 Z2519 114) 121)⟩,⟨⟨Z477,Z3946,Z477,Z477⟩,(R u57 Z1223 57),Z1752,Z2729⟩,⟨⟨(R u70 Z668 70),Z4023,(R u70 Z668 70),(R u70 Z668 70)⟩,Z1379,(R u48 Z2016 48),(R (R Z2885 u64 64) u184 184)⟩,⟨⟨Z898,(R Z4107 u100 100),Z898,Z898⟩,Z1482,(R (R Z2325 u105 105) u125 125),(R (R Z3184 u64 64) u190 190)⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R Z3237 u191 191),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z947,(R Z4154 u120 120),Z947,Z947⟩,Z1512,Z2361⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3816,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,(R u70 Z1097 70),(R (R Z1610 u64 64) u160 160),(R (R u114 Z2591 114) u122 122)⟩,⟨⟨Z554,(R Z3972 u120 120),Z554,Z554⟩,(R Z1291 u154 154),Z1879,(R Z2778 u50 50)⟩,⟨⟨Z735,Z4048,Z735,Z735⟩,Z1405,Z2154,(R u57 Z2949 57)⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),(R (R Z3314 u112 112) u120 120),(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,Z980,Z1532,(R u48 Z2392 48)⟩,⟨⟨(R u65 Z411 65),Z3908,(R u65 Z411 65),(R u65 Z411 65)⟩,(R u71 Z1146 71),Z1636,Z2636⟩,⟨⟨Z579,Z3988,Z579,Z579⟩,(R Z1318 u122 122),(R u6 Z1924 6),Z2813⟩,⟨⟨(R u1 Z795 1),Z4068,(R u1 Z795 1),(R u1 Z795 1)⟩,Z1421,(R (R u107 Z2221 107) u123 123),(R (R Z3077 u64 64) u188 188)⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3378,(R u6 Z255 6),(R u6 Z255 6)⟩,Z1004,Z1550,(R (R u48 Z2457 48) u176 176)⟩,⟨⟨Z457,(R Z3931 u120 120),Z457,Z457⟩,Z1187,Z1695,Z2666⟩,⟨⟨(R Z627 u69 69),Z4010,(R Z627 u69 69),(R Z627 u69 69)⟩,Z1360,(R u7 Z1977 7),Z2850⟩,⟨⟨Z856,Z4089,Z856,Z856⟩,Z1460,Z2265,(R u57 Z3117 57)⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3488,(R u7 Z287 7),(R u7 Z287 7)⟩,(R Z1051 u69 69),Z1573,(R u121 Z2528 121)⟩,⟨⟨Z503,Z3950,Z503,Z503⟩,(R u57 Z1231 57),(R u107 Z1783 107),Z2739⟩,⟨⟨(R u70 Z676 70),Z4029,(R u70 Z676 70),(R u70 Z676 70)⟩,Z1383,(R u48 Z2025 48),(R u57 Z2917 57)⟩,⟨⟨Z909,(R Z4111 u100 100),Z909,Z909⟩,Z1486,Z2329,Z3204⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3257,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z951,(R Z4158 u120 120),Z951,Z951⟩,Z1517,Z2372⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3866,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,(R u70 Z1103 70),Z1615,Z2606⟩,⟨⟨Z560,Z3976,Z560,Z560⟩,(R Z1295 u154 154),Z1884,(R u114 Z2786 114)⟩,⟨⟨(R u48 Z752 48),Z4052,(R u48 Z752 48),(R u48 Z752 48)⟩,Z1409,(R (R Z2164 u105 105) u122 122),(R u57 Z2956 57)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3318,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z986,Z1536,(R u107 Z2420 107)⟩,⟨⟨Z425,Z3912,Z425,Z425⟩,(R u71 Z1153 71),Z1640,(R Z2644 u123 123)⟩,⟨⟨Z599,(R Z3992 u100 100),Z599,Z599⟩,Z1322,(R u70 Z1940 70),Z2818⟩,⟨⟨(R u65 Z824 65),Z4074,(R u65 Z824 65),(R u65 Z824 65)⟩,Z1425,(R u48 Z2235 48),Z3097⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3385,(R u70 Z271 70),(R u70 Z271 70)⟩,Z1019,Z1560,(R (R (R u48 Z2461 48) u64 64) u176 176)⟩,⟨⟨Z466,Z3935,Z466,Z466⟩,Z1194,Z1724,Z2682⟩,⟨⟨(R Z632 u69 69),Z4014,(R Z632 u69 69),(R Z632 u69 69)⟩,(R Z1371 u123 123),(R u71 Z1994 71),(R Z2856 u120 120)⟩,⟨⟨(R u114 Z875 114),Z4096,(R u114 Z875 114),(R u114 Z875 114)⟩,Z1468,(R Z2297 u173 173),(R u57 Z3124 57)⟩⟩,⟨⟨⟨(R u71 Z303 71),Z3519,(R u71 Z303 71),(R u71 Z303 71)⟩,(R Z1056 u69 69),Z1579,(R u114 Z2568 114)⟩,⟨⟨(R u107 Z510 107),Z3954,(R u107 Z510 107),(R u107 Z510 107)⟩,(R u121 Z1252 121),(R Z1795 u100 100),(R Z2748 u125 125)⟩,⟨⟨Z686,Z4033,Z686,Z686⟩,Z1387,(R u57 Z2070 57),(R u57 Z2921 57)⟩,⟨⟨Z921,Z4118,Z921,Z921⟩,Z1491,(R u48 Z2333 48),(R (R Z3209 u122 122) u125 125)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z3262 u123 123),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z966,(R Z4162 u120 120),Z966,Z966⟩,Z1522,(R Z2378 u112 112)⟩,⟨⟨(R u1 Z376 1),Z3900,(R u1 Z376 1),(R u1 Z376 1)⟩,(R u7 Z1118 7),Z1623,(R Z2619 u179 179)⟩,⟨⟨Z566,Z3980,Z566,Z566⟩,Z1300,Z1892,(R u114 Z2797 114)⟩,⟨⟨Z768,(R Z4059 u120 120),Z768,Z768⟩,Z1413,(R Z2169 u122 122),(R u57 Z3010 57)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3328,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z993,Z1540,(R u107 Z2425 107)⟩,⟨⟨Z437,Z3917,Z437,Z437⟩,Z1163,(R u65 Z1673 65),Z2652⟩,⟨⟨Z610,Z3998,Z610,Z610⟩,(R Z1345 u155 155),(R u70 Z1949 70),Z2823⟩,⟨⟨(R u65 Z832 65),(R Z4078 u100 100),(R u65 Z832 65),(R u65 Z832 65)⟩,(R Z1450 u157 157),Z2239,(R (R Z3101 u122 122) u123 123)⟩⟩,⟨⟨⟨(R u70 Z275 70),Z3415,(R u70 Z275 70),(R u70 Z275 70)⟩,Z1034,Z1564,(R u57 Z2505 57)⟩,⟨⟨Z472,Z3942,Z472,Z472⟩,(R Z1214 u120 120),(R Z1741 u100 100),Z2703⟩,⟨⟨(R u6 Z653 6),Z4018,(R u6 Z653 6),(R u6 Z653 6)⟩,Z1375,(R u71 Z2002 71),(R (R Z2881 u64 64) u184 184)⟩,⟨⟨(R u114 Z884 114),Z4100,(R u114 Z884 114),(R u114 Z884 114)⟩,(R Z1478 u125 125),Z2306,(R (R Z3180 u64 64) u190 190)⟩⟩,⟨⟨⟨(R u71 Z311 71),Z3611,(R u71 Z311 71),(R u71 Z311 71)⟩,(R u6 Z1073 6),Z1584,(R u114 Z2574 114)⟩,⟨⟨(R u107 Z519 107),Z3958,(R u107 Z519 107),(R u107 Z519 107)⟩,(R u121 Z1260 121),(R Z1821 u164 164),Z2753⟩,⟨⟨(R u71 Z720 71),Z4037,(R u71 Z720 71),(R u71 Z720 71)⟩,Z1391,(R u57 Z2083 57),(R u57 Z2925 57)⟩,⟨⟨Z929,Z4122,Z929,Z929⟩,Z1497,(R u48 Z2340 48),Z3228⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),(R (R Z3234 u64 64) u191 191),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z939,Z4138,Z939,Z939⟩,Z1509,Z2346⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3651,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,(R u70 Z1091 70),Z1601,(R u114 Z2586 114)⟩,⟨⟨(R Z551 u140 140),Z3969,(R Z551 u140 140),(R Z551 u140 140)⟩,Z1277,Z1860,Z2762⟩,⟨⟨(R u71 Z729 71),Z4045,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1402,(R Z2140 u170 170),(R u121 Z2943 121)⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3303,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨(R Z977 u148 148),Z4167,(R Z977 u148 148),(R Z977 u148 148)⟩,Z1529,(R u48 Z2385 48)⟩,⟨⟨(R u65 Z402 65),Z3905,(R u65 Z402 65),(R u65 Z402 65)⟩,(R u71 Z1139 71),Z1633,Z2627⟩,⟨⟨Z576,Z3985,Z576,Z576⟩,Z1309,(R Z1904 u69 69),Z2809⟩,⟨⟨(R Z790 u112 112),Z4064,(R Z790 u112 112),(R Z790 u112 112)⟩,Z1418,(R (R u107 (R Z2217 u105 105) 107) u123 123),(R (R Z3074 u64 64) u188 188)⟩⟩,⟨⟨⟨Z162,Z3373,Z162,Z162⟩,Z1001,Z1546,(R u48 Z2440 48)⟩,⟨⟨Z451,Z3928,Z451,Z451⟩,Z1178,(R Z1687 u105 105),Z2657⟩,⟨⟨Z619,(R Z4007 u120 120),Z619,Z619⟩,Z1351,(R u7 Z1967 7),Z2846⟩,⟨⟨Z845,(R Z4086 u120 120),Z845,Z845⟩,Z1456,(R u107 Z2252 107),(R u57 Z3111 57)⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3446,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,Z1043,Z1570,(R u121 (R u114 Z2522 114) 121)⟩,⟨⟨Z480,Z3947,Z480,Z480⟩,(R u57 Z1225 57),Z1758,Z2730⟩,⟨⟨(R u70 Z670 70),Z4026,(R u70 Z670 70),(R u70 Z670 70)⟩,Z1380,(R u48 Z2019 48),(R u57 Z2914 57)⟩,⟨⟨Z902,(R Z4108 u100 100),Z902,Z902⟩,Z1483,(R Z2326 u125 125),Z3198⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3245,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z948,Z4155,Z948,Z948⟩,Z1513,Z2362⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3817,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,(R u70 Z1099 70),(R (R Z1612 u64 64) u160 160),(R (R u114 Z2592 114) u122 122)⟩,⟨⟨Z555,Z3973,Z555,Z555⟩,(R Z1292 u154 154),Z1880,(R Z2779 u50 50)⟩,⟨⟨Z739,Z4049,Z739,Z739⟩,Z1406,Z2156,(R u57 Z2950 57)⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),(R (R Z3315 u112 112) u120 120),(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,Z981,Z1533,Z2396⟩,⟨⟨(R Z417 u105 105),Z3909,(R Z417 u105 105),(R Z417 u105 105)⟩,(R u71 Z1148 71),Z1637,Z2639⟩,⟨⟨Z580,Z3989,Z580,Z580⟩,(R Z1319 u122 122),(R u6 Z1925 6),Z2814⟩,⟨⟨(R u1 Z806 1),Z4071,(R u1 Z806 1),(R u1 Z806 1)⟩,Z1422,(R (R u107 (R Z2222 u105 105) 107) u123 123),(R (R Z3078 u64 64) u188 188)⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3380,(R u6 Z256 6),(R u6 Z256 6)⟩,Z1008,Z1552,(R (R (R u48 Z2458 48) u64 64) u176 176)⟩,⟨⟨Z459,(R Z3932 u120 120),Z459,Z459⟩,Z1189,Z1698,Z2667⟩,⟨⟨(R Z628 u69 69),Z4011,(R Z628 u69 69),(R Z628 u69 69)⟩,Z1362,(R u7 Z1978 7),(R Z2853 u120 120)⟩,⟨⟨(R Z868 u50 50),(R Z4090 u100 100),(R Z868 u50 50),(R Z868 u50 50)⟩,Z1462,(R (R Z2275 u100 100) u112 112),(R u57 Z3118 57)⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z3498,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,(R Z1053 u69 69),Z1575,(R u121 Z2529 121)⟩,⟨⟨(R u107 Z504 107),Z3951,(R u107 Z504 107),(R u107 Z504 107)⟩,(R u121 Z1246 121),Z1784,Z2742⟩,⟨⟨(R u70 Z677 70),Z4030,(R u70 Z677 70),(R u70 Z677 70)⟩,Z1384,(R u48 Z2028 48),(R u57 Z2918 57)⟩,⟨⟨Z911,(R Z4112 u100 100),Z911,Z911⟩,Z1487,(R u48 Z2330 48),(R (R Z3205 u122 122) u125 125)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z3258 u123 123) u125 125),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z952,Z4159,Z952,Z952⟩,Z1518,Z2374⟩,⟨⟨Z368,Z3868,Z368,Z368⟩,Z1105,Z1617,(R Z2615 u179 179)⟩,⟨⟨Z562,Z3977,Z562,Z562⟩,Z1296,Z1886,Z2787⟩,⟨⟨(R u48 Z755 48),Z4054,(R u48 Z755 48),(R u48 Z755 48)⟩,Z1410,(R (R Z2166 u105 105) u122 122),(R u57 Z3000 57)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3319,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z987,Z1537,(R u107 Z2421 107)⟩,⟨⟨Z431,Z3913,Z431,Z431⟩,(R u71 Z1155 71),(R u1 Z1644 1),(R Z2645 u123 123)⟩,⟨⟨(R Z601 u5 5),Z3993,(R Z601 u5 5),(R Z601 u5 5)⟩,Z1340,(R u70 Z1941 70),Z2819⟩,⟨⟨(R u65 Z826 65),Z4075,(R u65 Z826 65),(R u65 Z826 65)⟩,Z1426,(R u48 Z2236 48),Z3098⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3386,(R u70 Z272 70),(R u70 Z272 70)⟩,Z1022,Z1561,Z2488⟩,⟨⟨Z468,Z3936,Z468,Z468⟩,Z1200,(R u114 Z1725 114),(R u114 Z2688 114)⟩,⟨⟨Z633,Z4015,Z633,Z633⟩,(R Z1372 u123 123),(R u71 Z1997 71),(R Z2857 u120 120)⟩,⟨⟨(R u114 Z878 114),Z4097,(R u114 Z878 114),(R u114 Z878 114)⟩,Z1471,(R Z2299 u173 173),Z3158⟩⟩,⟨⟨⟨(R u71 Z308 71),Z3545,(R u71 Z308 71),(R u71 Z308 71)⟩,Z1057,Z1581,(R u114 Z2570 114)⟩,⟨⟨Z512,(R Z3955 u100 100),Z512,Z512⟩,(R u121 Z1255 121),Z1803,(R Z2750 u125 125)⟩,⟨⟨(R u7 Z701 7),Z4034,(R u7 Z701 7),(R u7 Z701 7)⟩,Z1388,(R u57 Z2072 57),(R u57 Z2922 57)⟩,⟨⟨Z925,(R Z4119 u120 120),Z925,Z925⟩,Z1492,Z2334,(R Z3210 u122 122)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R (R Z3263 u123 123) u125 125),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z967,(R Z4163 u120 120),Z967,Z967⟩,Z1523,(R Z2379 u112 112)⟩,⟨⟨(R u1 Z377 1),Z3901,(R u1 Z377 1),(R u1 Z377 1)⟩,(R u7 Z1126 7),Z1626,(R Z2620 u179 179)⟩,⟨⟨Z568,Z3981,Z568,Z568⟩,Z1301,Z1895,(R Z2803 u120 120)⟩,⟨⟨Z771,Z4060,Z771,Z771⟩,Z1414,(R u107 Z2201 107),(R u57 Z3012 57)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3351,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z995,Z1541,(R u107 Z2427 107)⟩,⟨⟨Z440,Z3918,Z440,Z440⟩,Z1168,(R u65 Z1676 65),Z2653⟩,⟨⟨Z612,Z4003,Z612,Z612⟩,(R Z1346 u155 155),(R u70 Z1950 70),Z2824⟩,⟨⟨(R u65 Z834 65),Z4079,(R u65 Z834 65),(R u65 Z834 65)⟩,(R Z1451 u157 157),(R u48 Z2240 48),(R (R Z3102 u122 122) u123 123)⟩⟩,⟨⟨⟨(R u70 Z276 70),Z3417,(R u70 Z276 70),(R u70 Z276 70)⟩,Z1035,Z1565,(R u57 Z2506 57)⟩,⟨⟨Z473,Z3943,Z473,Z473⟩,(R Z1215 u120 120),Z1746,Z2704⟩,⟨⟨(R u70 Z661 70),Z4019,(R u70 Z661 70),(R u70 Z661 70)⟩,Z1376,(R u71 Z2003 71),(R Z2882 u184 184)⟩,⟨⟨(R u114 Z886 114),Z4101,(R u114 Z886 114),(R u114 Z886 114)⟩,(R Z1479 u125 125),Z2311,(R (R Z3181 u64 64) u190 190)⟩⟩,⟨⟨⟨(R u71 Z312 71),Z3613,(R u71 Z312 71),(R u71 Z312 71)⟩,(R u6 Z1077 6),Z1585,(R u114 Z2577 114)⟩,⟨⟨Z521,Z3961,Z521,Z521⟩,(R u121 Z1261 121),(R Z1823 u164 164),Z2755⟩,⟨⟨(R u71 Z721 71),Z4039,(R u71 Z721 71),(R u71 Z721 71)⟩,Z1392,Z2117,(R u57 Z2926 57)⟩,⟨⟨Z931,Z4134,Z931,Z931⟩,Z1499,(R u48 Z2341 48),Z3230⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),(R (R Z3235 u64 64) u191 191),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z942,Z4139,Z942,Z942⟩,Z1510,Z2348⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3756,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,(R u70 Z1093 70),Z1604,(R (R u114 Z2588 114) u122 122)⟩,⟨⟨(R Z552 u140 140),Z3970,(R Z552 u140 140),(R Z552 u140 140)⟩,Z1286,Z1866,Z2767⟩,⟨⟨(R u71 Z730 71),Z4046,(R u71 Z730 71),(R u71 Z730 71)⟩,Z1403,(R Z2141 u170 170),(R (R (R (R u121 (R Z2945 u105 105) 121) u122 122) u123 123) u125 125)⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),(R (R Z3311 u112 112) u120 120),(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,Z978,Z1530,(R u48 Z2386 48)⟩,⟨⟨(R u65 Z405 65),Z3906,(R u65 Z405 65),(R u65 Z405 65)⟩,(R u71 Z1142 71),Z1634,Z2632⟩,⟨⟨Z577,Z3986,Z577,Z577⟩,Z1312,Z1905,Z2810⟩,⟨⟨(R Z791 u112 112),(R Z4065 u100 100),(R Z791 u112 112),(R Z791 u112 112)⟩,Z1419,(R (R u107 (R Z2219 u105 105) 107) u123 123),(R (R Z3075 u64 64) u188 188)⟩⟩,⟨⟨⟨(R Z189 u100 100),Z3375,(R Z189 u100 100),(R Z189 u100 100)⟩,Z1002,Z1547,(R u48 Z2448 48)⟩,⟨⟨Z453,Z3929,Z453,Z453⟩,Z1181,Z1693,Z2664⟩,⟨⟨Z622,(R Z4008 u120 120),Z622,Z622⟩,Z1354,(R u7 Z1968 7),Z2847⟩,⟨⟨Z847,Z4087,Z847,Z847⟩,Z1457,(R u107 Z2253 107),(R u57 Z3112 57)⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3469,(R u7 Z285 7),(R u7 Z285 7)⟩,Z1045,Z1571,(R u121 (R u114 Z2523 114) 121)⟩,⟨⟨(R Z496 u43 43),Z3948,(R Z496 u43 43),(R Z496 u43 43)⟩,(R u57 Z1226 57),(R Z1768 u43 43),Z2736⟩,⟨⟨(R u70 Z673 70),Z4027,(R u70 Z673 70),(R u70 Z673 70)⟩,Z1381,(R u48 Z2022 48),(R u57 Z2915 57)⟩,⟨⟨Z905,(R (R Z4109 u100 100) u120 120),Z905,Z905⟩,Z1484,(R (R Z2327 u105 105) u125 125),Z3199⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3246,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z949,Z4156,Z949,Z949⟩,Z1514,Z2363⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3823,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,(R u70 Z1100 70),(R (R Z1613 u64 64) u160 160),(R (R u114 Z2593 114) u122 122)⟩,⟨⟨Z556,Z3974,Z556,Z556⟩,(R Z1293 u154 154),Z1881,(R u114 Z2784 114)⟩,⟨⟨(R u48 Z746 48),Z4050,(R u48 Z746 48),(R u48 Z746 48)⟩,Z1407,Z2158,(R u57 Z2952 57)⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),(R (R Z3316 u112 112) u120 120),(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,Z983,Z1534,Z2398⟩,⟨⟨Z421,Z3910,Z421,Z421⟩,(R u71 Z1150 71),Z1638,(R Z2641 u123 123)⟩,⟨⟨Z590,Z3990,Z590,Z590⟩,(R Z1320 u122 122),(R Z1926 u166 166),Z2815⟩,⟨⟨(R Z814 u145 145),Z4072,(R Z814 u145 145),(R Z814 u145 145)⟩,Z1423,Z2223,Z3095⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3382,(R u6 Z257 6),(R u6 Z257 6)⟩,Z1011,Z1553,(R (R (R u48 Z2459 48) u64 64) u176 176)⟩,⟨⟨Z460,Z3933,Z460,Z460⟩,Z1190,Z1704,(R u114 Z2675 114)⟩,⟨⟨(R Z630 u69 69),Z4012,(R Z630 u69 69),(R Z630 u69 69)⟩,Z1365,(R u71 Z1991 71),(R Z2854 u120 120)⟩,⟨⟨Z872,Z4091,Z872,Z872⟩,Z1465,Z2276,(R u57 Z3122 57)⟩⟩,⟨⟨⟨(R u71 Z301 71),Z3501,(R u71 Z301 71),(R u71 Z301 71)⟩,(R Z1054 u69 69),Z1576,(R u121 Z2531 121)⟩,⟨⟨Z506,Z3952,Z506,Z506⟩,(R u121 Z1249 121),(R u107 Z1786 107),Z2745⟩,⟨⟨(R u70 Z679 70),Z4031,(R u70 Z679 70),(R u70 Z679 70)⟩,Z1385,(R (R (R Z2062 u100 100) u112 112) u120 120),(R u57 Z2919 57)⟩,⟨⟨Z913,Z4114,Z913,Z913⟩,Z1488,(R u48 Z2331 48),(R (R Z3206 u122 122) u125 125)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R Z3259 u123 123) u125 125),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z958,Z4160,Z958,Z958⟩,Z1519,(R Z2376 u112 112)⟩,⟨⟨(R u1 Z370 1),Z3897,(R u1 Z370 1),(R u1 Z370 1)⟩,Z1110,Z1620,(R Z2616 u179 179)⟩,⟨⟨Z563,Z3978,Z563,Z563⟩,Z1297,Z1889,Z2788⟩,⟨⟨(R u48 Z758 48),Z4057,(R u48 Z758 48),(R u48 Z758 48)⟩,Z1411,(R (R Z2167 u105 105) u122 122),(R u57 Z3001 57)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3320,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z990,Z1538,Z2422⟩,⟨⟨Z433,Z3914,Z433,Z433⟩,(R u71 Z1156 71),(R u1 Z1655 1),(R Z2646 u123 123)⟩,⟨⟨(R Z602 u5 5),Z3994,(R Z602 u5 5),(R Z602 u5 5)⟩,(R Z1343 u155 155),(R u70 Z1944 70),Z2820⟩,⟨⟨(R u65 Z828 65),Z4076,(R u65 Z828 65),(R u65 Z828 65)⟩,Z1427,Z2237,(R (R Z3099 u122 122) u123 123)⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3388,(R u70 Z273 70),(R u70 Z273 70)⟩,(R Z1027 u5 5),Z1562,(R u57 Z2499 57)⟩,⟨⟨Z469,Z3938,Z469,Z469⟩,(R Z1212 u120 120),(R u114 Z1727 114),(R (R Z2698 u100 100) u120 120)⟩,⟨⟨(R u6 Z635 6),Z4016,(R u6 Z635 6),(R u6 Z635 6)⟩,(R Z1373 u123 123),(R u71 Z1999 71),Z2865⟩,⟨⟨(R u114 Z880 114),(R Z4098 u120 120),(R u114 Z880 114),(R u114 Z880 114)⟩,(R Z1476 u125 125),(R Z2301 u173 173),Z3178⟩⟩,⟨⟨⟨(R u71 Z309 71),Z3550,(R u71 Z309 71),(R u71 Z309 71)⟩,(R u6 Z1065 6),Z1582,(R u114 Z2571 114)⟩,⟨⟨(R u107 Z513 107),(R Z3956 u100 100),(R u107 Z513 107),(R u107 Z513 107)⟩,(R u121 Z1257 121),Z1804,(R Z2751 u125 125)⟩,⟨⟨(R u71 Z714 71),Z4035,(R u71 Z714 71),(R u71 Z714 71)⟩,Z1389,(R u57 Z2074 57),(R u57 Z2923 57)⟩,⟨⟨Z926,Z4120,Z926,Z926⟩,Z1493,Z2335,Z3211⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3291,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨(R Z973 u148 148),(R Z4164 u120 120),(R Z973 u148 148),(R Z973 u148 148)⟩,Z1525,(R Z2381 u112 112)⟩,⟨⟨(R Z391 u137 137),Z3902,(R Z391 u137 137),(R Z391 u137 137)⟩,(R u7 Z1127 7),Z1628,Z2621⟩,⟨⟨Z573,Z3982,Z573,Z573⟩,Z1303,(R Z1900 u69 69),Z2806⟩,⟨⟨Z777,Z4061,Z777,Z777⟩,Z1415,(R u107 Z2203 107),(R u57 Z3014 57)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3352,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z998,Z1543,(R Z2432 u112 112)⟩,⟨⟨Z443,Z3921,Z443,Z443⟩,Z1170,(R u65 Z1679 65),Z2654⟩,⟨⟨Z613,Z4004,Z613,Z613⟩,(R Z1347 u155 155),(R u70 Z1951 70),Z2843⟩,⟨⟨(R u65 Z835 65),Z4081,(R u65 Z835 65),(R u65 Z835 65)⟩,(R Z1453 u157 157),(R u48 Z2241 48),(R Z3104 u122 122)⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3424,(R u70 Z277 70),(R u70 Z277 70)⟩,Z1037,Z1566,(R Z2511 u50 50)⟩,⟨⟨Z474,Z3944,Z474,Z474⟩,Z1216,Z1747,Z2707⟩,⟨⟨(R u70 Z664 70),(R Z4020 u100 100),(R u70 Z664 70),(R u70 Z664 70)⟩,Z1377,(R u71 Z2004 71),(R (R Z2883 u64 64) u184 184)⟩,⟨⟨(R u114 Z889 114),(R Z4102 u100 100),(R u114 Z889 114),(R u114 Z889 114)⟩,(R Z1480 u125 125),Z2317,(R (R Z3182 u64 64) u190 190)⟩⟩,⟨⟨⟨(R u71 Z313 71),Z3641,(R u71 Z313 71),(R u71 Z313 71)⟩,(R Z1079 u150 150),Z1586,(R u114 Z2579 114)⟩,⟨⟨Z527,Z3962,Z527,Z527⟩,Z1263,(R Z1824 u164 164),Z2756⟩,⟨⟨(R u71 Z723 71),Z4042,(R u71 Z723 71),(R u71 Z723 71)⟩,Z1393,Z2126,(R u57 Z2927 57)⟩,⟨⟨Z933,Z4135,Z933,Z933⟩,Z1500,(R u48 Z2342 48),Z3231⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),(R (R Z3236 u64 64) u191 191),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z945,Z4153,Z945,Z945⟩,Z1511,Z2360⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3773,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,(R u70 Z1095 70),(R (R Z1609 u64 64) u160 160),(R (R u114 Z2589 114) u122 122)⟩,⟨⟨(R Z553 u140 140),(R Z3971 u120 120),(R Z553 u140 140),(R Z553 u140 140)⟩,(R Z1290 u154 154),Z1869,Z2768⟩,⟨⟨(R u71 Z732 71),Z4047,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1404,(R Z2143 u170 170),(R u57 Z2947 57)⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),(R Z3313 u112 112),(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,Z979,Z1531,(R u48 Z2390 48)⟩,⟨⟨(R u65 Z408 65),Z3907,(R u65 Z408 65),(R u65 Z408 65)⟩,(R u71 Z1144 71),Z1635,Z2633⟩,⟨⟨Z578,Z3987,Z578,Z578⟩,(R Z1317 u122 122),(R u6 Z1921 6),Z2811⟩,⟨⟨Z792,Z4066,Z792,Z792⟩,Z1420,(R (R u107 (R Z2220 u105 105) 107) u123 123),(R Z3076 u188 188)⟩⟩,⟨⟨⟨(R Z190 u100 100),Z3376,(R Z190 u100 100),(R Z190 u100 100)⟩,Z1003,Z1549,(R (R (R u48 Z2456 48) u64 64) u176 176)⟩,⟨⟨Z454,Z3930,Z454,Z454⟩,Z1184,Z1694,Z2665⟩,⟨⟨Z625,Z4009,Z625,Z625⟩,Z1356,(R u7 Z1976 7),Z2849⟩,⟨⟨Z850,Z4088,Z850,Z850⟩,Z1459,(R u107 Z2259 107),(R u57 Z3116 57)⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3472,(R u7 Z286 7),(R u7 Z286 7)⟩,Z1048,Z1572,(R u121 Z2525 121)⟩,⟨⟨(R Z500 u43 43),Z3949,(R Z500 u43 43),(R Z500 u43 43)⟩,(R u57 Z1229 57),(R Z1772 u43 43),Z2738⟩,⟨⟨(R u70 Z674 70),(R Z4028 u120 120),(R u70 Z674 70),(R u70 Z674 70)⟩,Z1382,Z2023,(R u57 Z2916 57)⟩,⟨⟨Z907,(R Z4110 u100 100),Z907,Z907⟩,Z1485,(R (R Z2328 u105 105) u125 125),Z3200⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3247,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z950,Z4157,Z950,Z950⟩,Z1516,Z2365⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3854,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,(R u70 Z1102 70),Z1614,Z2594⟩,⟨⟨Z557,Z3975,Z557,Z557⟩,(R Z1294 u154 154),Z1883,(R u114 Z2785 114)⟩,⟨⟨(R u48 Z749 48),(R Z4051 u100 100),(R u48 Z749 48),(R u48 Z749 48)⟩,Z1408,Z2161,(R u57 Z2953 57)⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3317,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,Z984,Z1535,(R u107 Z2419 107)⟩,⟨⟨Z424,Z3911,Z424,Z424⟩,(R u71 Z1152 71),Z1639,(R Z2642 u123 123)⟩,⟨⟨Z596,(R Z3991 u100 100),Z596,Z596⟩,(R Z1321 u122 122),(R u70 Z1938 70),Z2817⟩,⟨⟨(R u65 Z821 65),(R Z4073 u120 120),(R u65 Z821 65),(R u65 Z821 65)⟩,Z1424,(R u48 Z2234 48),Z3096⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3384,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,Z1013,Z1559,(R (R (R u48 Z2460 48) u64 64) u176 176)⟩,⟨⟨Z463,Z3934,Z463,Z463⟩,Z1191,(R Z1718 u50 50),(R u114 Z2677 114)⟩,⟨⟨(R Z631 u69 69),Z4013,(R Z631 u69 69),(R Z631 u69 69)⟩,(R Z1370 u123 123),(R u71 Z1993 71),(R Z2855 u120 120)⟩,⟨⟨Z873,Z4093,Z873,Z873⟩,Z1466,Z2278,(R u57 Z3123 57)⟩⟩,⟨⟨⟨(R u71 Z302 71),Z3517,(R u71 Z302 71),(R u71 Z302 71)⟩,(R Z1055 u69 69),Z1578,(R u121 Z2532 121)⟩,⟨⟨(R u107 Z507 107),Z3953,(R u107 Z507 107),(R u107 Z507 107)⟩,(R u121 Z1251 121),(R u107 Z1789 107),(R Z2747 u125 125)⟩,⟨⟨Z682,Z4032,Z682,Z682⟩,Z1386,(R (R (R Z2063 u100 100) u112 112) u120 120),(R u57 Z2920 57)⟩,⟨⟨Z916,Z4117,Z916,Z916⟩,Z1490,(R u48 Z2332 48),(R (R Z3207 u122 122) u125 125)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R Z3260 u123 123) u125 125),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z965,Z4161,Z965,Z965⟩,Z1520,(R Z2377 u112 112)⟩,⟨⟨(R u1 Z373 1),Z3898,(R u1 Z373 1),(R u1 Z373 1)⟩,(R u7 Z1116 7),Z1622,(R Z2618 u179 179)⟩,⟨⟨Z564,Z3979,Z564,Z564⟩,Z1298,Z1890,(R u114 Z2796 114)⟩,⟨⟨Z760,Z4058,Z760,Z760⟩,Z1412,(R (R Z2168 u105 105) u122 122),(R u57 Z3003 57)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3321,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z992,Z1539,Z2424⟩,⟨⟨Z434,(R Z3916 u100 100),Z434,Z434⟩,Z1158,(R u65 Z1670 65),Z2647⟩,⟨⟨Z609,Z3997,Z609,Z609⟩,(R Z1344 u155 155),(R u70 Z1947 70),Z2821⟩,⟨⟨(R u65 Z830 65),Z4077,(R u65 Z830 65),(R u65 Z830 65)⟩,Z1428,Z2238,(R (R Z3100 u122 122) u123 123)⟩⟩,⟨⟨⟨(R u70 Z274 70),Z3390,(R u70 Z274 70),(R u70 Z274 70)⟩,Z1032,Z1563,(R u57 Z2503 57)⟩,⟨⟨Z471,Z3940,Z471,Z471⟩,(R Z1213 u120 120),(R u114 Z1736 114),Z2700⟩,⟨⟨(R u6 Z648 6),Z4017,(R u6 Z648 6),(R u6 Z648 6)⟩,(R Z1374 u123 123),(R u71 Z2000 71),(R (R Z2880 u64 64) u184 184)⟩,⟨⟨Z882,Z4099,Z882,Z882⟩,(R Z1477 u125 125),Z2304,(R (R Z3179 u64 64) u190 190)⟩⟩,⟨⟨⟨(R u71 Z310 71),Z3602,(R u71 Z310 71),(R u71 Z310 71)⟩,(R u6 Z1069 6),Z1583,(R u114 Z2573 114)⟩,⟨⟨(R u107 Z516 107),Z3957,(R u107 Z516 107),(R u107 Z516 107)⟩,(R u121 Z1258 121),(R Z1820 u164 164),(R Z2752 u125 125)⟩,⟨⟨(R u71 Z717 71),(R Z4036 u100 100),(R u71 Z717 71),(R u71 Z717 71)⟩,Z1390,(R u57 Z2081 57),(R u57 Z2924 57)⟩,⟨⟨Z928,Z4121,Z928,Z928⟩,Z1494,Z2336,Z3227⟩⟩⟩,⟨⟨⟨⟨Z35,Z3294,Z35,Z35⟩,⟨(R Z975 u148 148),Z4165,(R Z975 u148 148),(R Z975 u148 148)⟩,Z1526,Z2382⟩,⟨⟨(R u65 Z396 65),Z3903,(R u65 Z396 65),(R u65 Z396 65)⟩,(R u7 Z1129 7),Z1629,Z2623⟩,⟨⟨Z574,Z3983,Z574,Z574⟩,Z1306,(R Z1901 u69 69),Z2807⟩,⟨⟨(R Z787 u112 112),Z4062,(R Z787 u112 112),(R Z787 u112 112)⟩,Z1416,(R u107 Z2205 107),Z3052⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3353,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z999,Z1544,(R u48 Z2436 48)⟩,⟨⟨Z448,Z3922,Z448,Z448⟩,Z1172,(R u65 Z1682 65),Z2655⟩,⟨⟨Z616,Z4005,Z616,Z616⟩,(R Z1348 u155 155),Z1952,Z2844⟩,⟨⟨(R u65 Z837 65),Z4084,(R u65 Z837 65),(R u65 Z837 65)⟩,(R Z1454 u157 157),(R u48 Z2242 48),(R u57 Z3106 57)⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3425,(R u70 Z278 70),(R u70 Z278 70)⟩,Z1039,Z1567,(R u121 (R u114 Z2516 114) 121)⟩,⟨⟨Z475,Z3945,Z475,Z475⟩,(R u57 Z1220 57),Z1749,Z2727⟩,⟨⟨(R u70 Z667 70),Z4021,(R u70 Z667 70),(R u70 Z667 70)⟩,Z1378,Z2005,(R (R Z2884 u64 64) u184 184)⟩,⟨⟨Z892,(R Z4104 u100 100),Z892,Z892⟩,Z1481,(R (R Z2323 u105 105) u125 125),(R Z3183 u190 190)⟩⟩,⟨⟨⟨(R u71 (R Z314 u69 69) 71),Z3644,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,(R u70 Z1086 70),Z1587,(R u114 Z2580 114)⟩,⟨⟨Z534,Z3967,Z534,Z534⟩,Z1269,(R Z1825 u164 164),Z2757⟩,⟨⟨(R u71 Z726 71),Z4043,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1394,(R Z2138 u170 170),(R u57 Z2928 57)⟩,⟨⟨Z935,(R Z4136 u120 120),Z935,Z935⟩,Z1506,(R u48 Z2343 48),(R (R Z3232 u64 64) u191 191)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2477943 ok2477943)
