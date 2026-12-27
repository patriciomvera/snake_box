import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1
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
private def s2438848 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 3424565) (lf 286739) (lf 286739)) (node (lf 6789194545579406164104) (lf 139654620758136) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 5436448843) (lf 127558718357668)) (node (node (lf 117108525703317) (lf 3473761) (lf 117108525703317) (lf 117108525703317)) (lf 3959840787) (lf 6107619411) (lf 8389484589)) (node (node (lf 2214830107) (lf 117657945423896) (lf 2214830107) (lf 2214830107)) (lf 68723570860061) (lf 9150593986187843141784) (lf 3080313)) (node (node (lf 11476967587) (lf 116561655005256) (lf 11476967587) (lf 11476967587)) (lf 47833655337027) (lf 69825364451359) (lf 3293443))) (node (node (node (lf 630813) (lf 3178821) (lf 630813) (lf 630813)) (lf 1053944579064422562) (lf 1695823) (lf 127558852591782)) (node (node (lf 14429659287) (lf 3506535) (lf 14429659287) (lf 14429659287)) (lf 103366442524820) (lf 121510599237781) (lf 69826438324327)) (node (node (lf 12684894365) (lf 119858042454056) (lf 12684894365) (lf 12684894365)) (lf 12819325103) (lf 1810525) (lf 2072763)) (node (node (lf 125906229436579) (lf 128657088397396) (lf 125906229436579) (lf 125906229436579)) (lf 118211393151171) (lf 140202699579551) (lf 3326221))) (node (node (node (lf 1543675923) (lf 3342667) (lf 1543675923) (lf 1543675923)) (lf 3288719399) (lf 13893198023) (lf 136904835899593)) (node (node (lf 10330428900450345582600) (lf 3506547) (lf 10330428900450345582600) (lf 10330428900450345582600)) (lf 66524279119897) (lf 1540282755446259734) (lf 140203773485287)) (node (node (lf 10805829787) (lf 125356405981236) (lf 10805829787) (lf 10805829787)) (lf 13356277955) (lf 68725718556701) (lf 210015244632158)) (node (node (lf 127004935774371) (lf 126458467762266) (lf 127004935774371) (lf 127004935774371)) (lf 119310502125765) (lf 123710025179345) (lf 3227927))) (node (node (node (lf 46730922074131) (lf 3424599) (lf 46730922074131) (lf 46730922074131)) (lf 12819226791) (lf 12396716473473078771788) (lf 7449960491)) (node (node (lf 50031738724379) (lf 3473789) (lf 50031738724379) (lf 50031738724379)) (lf 34638710399003) (lf 123709622509721) (lf 132507192074449)) (node (node (lf 88521357631641) (lf 131953878499386) (lf 88521357631641) (lf 88521357631641)) (lf 117111478853827) (lf 9298167940976811278492) (lf 141304224751857)) (node (node (lf 89462576903014139050622984) (lf 136354743648356) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (lf 58829979623499) (lf 7181492323) (lf 3309861)))) (node (node (node (node (lf 1335443) (lf 3227961) (lf 1335443) (lf 1335443)) (lf 32438747488291) (lf 5436448837) (lf 61029808136231)) (node (node (lf 954848893111279762) (lf 3195235) (lf 954848893111279762) (lf 954848893111279762)) (lf 33538661834773) (lf 6107586579) (lf 8389435469)) (node (node (lf 2214830101) (lf 126454038577176) (lf 2214830101) (lf 2214830101)) (lf 103916399665309) (lf 51133398278171) (lf 25233924152)) (node (node (lf 29139809902627) (lf 125357748158536) (lf 29139809902627) (lf 29139809902627)) (lf 56630687899719) (lf 123710025195735) (lf 3449251))) (node (node (node (lf 1679517) (lf 3162439) (lf 1679517) (lf 1679517)) (lf 3288703013) (lf 7449747535) (lf 136904835916005)) (node (node (lf 14429708439) (lf 3244397) (lf 14429708439) (lf 14429708439)) (lf 12819308711) (lf 120960776315028) (lf 69826438324271)) (node (node (lf 14832607389) (lf 128654135607336) (lf 14832607389) (lf 14832607389)) (lf 17114325151) (lf 53332555816989) (lf 1925339)) (node (node (lf 125906229502117) (lf 139652204838996) (lf 125906229502117) (lf 125906229502117)) (lf 963883583378350274) (lf 9371954918371161129118) (lf 3260687))) (node (node (node (lf 1812127763) (lf 3342673) (lf 1812127763) (lf 1812127763)) (lf 4228243499) (lf 16040845519) (lf 136905372803241)) (node (node (lf 119307817394327) (lf 3408249) (lf 119307817394327) (lf 119307817394327)) (lf 12416622745) (lf 122609976533143) (lf 140203773452495)) (node (node (lf 10671579287) (lf 136351522422836) (lf 10671579287) (lf 10671579287)) (lf 1613893) (lf 139103322218715) (lf 1720444884026638398)) (node (node (lf 11745419427) (lf 138553095848026) (lf 11745419427) (lf 11745419427)) (lf 128106595147913) (lf 141302345474265) (lf 3490073))) (node (node (node (lf 46731190542357) (lf 3359067) (lf 46731190542357) (lf 46731190542357)) (lf 62125695688745) (lf 132506252353743) (lf 61030076801067)) (node (node (lf 10404368998033204142098) (lf 3383707) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 11584834534455804051498) (lf 123709622493385) (lf 141303419314353)) (node (node (lf 123156108132508) (lf 1638472) (lf 123156108132508) (lf 123156108132508)) (lf 125908377182403) (lf 53332690034775) (lf 1157564759124410608)) (node (node (lf 10920724719606218129416) (lf 131956831289446) (lf 10920724719606218129416) (lf 10920724719606218129416)) (lf 12175256455500821782594) (lf 7181459491) (lf 3408169)))) (node (node (node (node (lf 40134926082057) (lf 3506491) (lf 40134926082057) (lf 40134926082057)) (lf 10994736874783114616866) (lf 761933) (lf 1612349146650951718)) (node (node (lf 47830433718291) (lf 3391845) (lf 47830433718291) (lf 47830433718291)) (lf 11363464596172608782372) (lf 51132995624981) (lf 13429788193594112835628)) (node (node (lf 6241361941) (lf 138548666662936) (lf 6241361941) (lf 6241361941)) (lf 851282596235411612) (lf 12765561280206010400794) (lf 136904835801273)) (node (node (lf 55528357437477) (lf 136352864600136) (lf 55528357437477) (lf 55528357437477)) (lf 12027736546106405347394) (lf 123710025162959) (lf 3383707))) (node (node (node (lf 647199) (lf 3375433) (lf 647199) (lf 647199)) (lf 11879686315) (lf 6375989319) (lf 132506789404873)) (node (node (lf 13745439023113) (lf 3309935) (lf 13745439023113) (lf 13745439023113)) (lf 12752191654) (lf 1761367) (lf 132507192090855)) (node (node (lf 4228128799) (lf 139649252048936) (lf 4228128799) (lf 4228128799)) (lf 5033730115) (lf 68725718605901) (lf 2072701)) (node (node (lf 1026919682631073957) (lf 126458199326806) (lf 1026919682631073957) (lf 1026919682631073957)) (lf 1646665) (lf 53332690051105) (lf 3490067))) (node (node (node (lf 5570256915) (lf 3375445) (lf 5570256915) (lf 5570256915)) (lf 7449600047) (lf 62127843434569) (lf 9150666052579048063144)) (node (node (lf 6789122479188201341064) (lf 3506553) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 16711622809) (lf 999917878962077846) (lf 8855513644349823500462)) (node (node (lf 14966579351) (lf 109963645616186) (lf 14966579351) (lf 14966579351)) (lf 55531042021443) (lf 121510733455517) (lf 17114718431)) (node (node (lf 1035923583082487970) (lf 128657893703776) (lf 1035923583082487970) (lf 1035923583082487970)) (lf 128106595131529) (lf 9445746397716005191840) (lf 3277083))) (node (node (node (lf 10182981046451145187346) (lf 3277149) (lf 10182981046451145187346) (lf 10182981046451145187346)) (lf 132503030833321) (lf 1008921229322191048) (lf 7584178277)) (node (node (lf 102814874558611) (lf 3506559) (lf 102814874558611) (lf 102814874558611)) (lf 11584834533905444192282) (lf 119311307448473) (lf 1153054011731607728)) (node (node (lf 2885984291) (lf 1835104) (lf 2885984291) (lf 2885984291)) (lf 125908377247941) (lf 53332690001999) (lf 1157563659344281824)) (node (node (lf 128104984289447) (lf 131957099724906) (lf 128104984289447) (lf 128104984289447)) (lf 120410282221763) (lf 6778806309) (lf 3195179)))) (node (node (node (node (lf 11275534473) (lf 3309887) (lf 11275534473) (lf 11275534473)) (lf 129204361715875) (lf 14027432133) (lf 128108608413863)) (node (node (lf 10268893331) (lf 3359079) (lf 10268893331) (lf 10268893331)) (lf 103916265447589) (lf 1531270608053633044) (lf 69826572574823)) (node (node (lf 10537361557) (lf 1376296) (lf 10537361557) (lf 10537361557)) (lf 1564735) (lf 14967070923) (lf 136904768684216)) (node (node (lf 99517145063587) (lf 119860995244116) (lf 99517145063587) (lf 99517145063587)) (lf 127007083520195) (lf 140202833862815) (lf 3195149))) (node (node (node (lf 1695903) (lf 3162443) (lf 1695903) (lf 1695903)) (lf 12685025453) (lf 14027448523) (lf 128108608430249)) (node (node (lf 18143619751945) (lf 3359091) (lf 18143619751945) (lf 18143619751945)) (lf 12752044182) (lf 1540282755446358086) (lf 132507192058063)) (node (node (lf 6375596059) (lf 116560312827956) (lf 6375596059) (lf 6375596059)) (lf 5570617411) (lf 53332555767837) (lf 141304224522429)) (node (node (lf 56628003266595) (lf 138552827412566) (lf 56628003266595) (lf 56628003266595)) (lf 1477220814650114056) (lf 1585320401457250336) (lf 3227925))) (node (node (node (lf 10403111059) (lf 3490133) (lf 10403111059) (lf 10403111059)) (lf 16040468655) (lf 62128917192781) (lf 9150666052578913616040)) (node (node (lf 7969822190145161576584) (lf 3375485) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 136901614182553) (lf 136903762043093) (lf 7584211025)) (node (node (lf 53328528793625) (lf 123157785346106) (lf 53328528793625) (lf 53328528793625)) (lf 11953868503918762827842) (lf 139103322218701) (lf 141304359002361)) (node (node (lf 22542605918217) (lf 139653010145376) (lf 22542605918217) (lf 22542605918217)) (lf 8560262138234951729288) (lf 6913040483) (lf 3277089))) (node (node (node (lf 99516339626131) (lf 3342687) (lf 99516339626131) (lf 99516339626131)) (lf 3959857203) (lf 5839167571) (lf 8389484645)) (node (node (lf 837756402579759250) (lf 102264782405656) (lf 837756402579759250) (lf 837756402579759250)) (lf 33539064504365) (lf 136904298930329) (lf 811059)) (node (node (lf 6644097059) (lf 1966192) (lf 6644097059) (lf 6644097059)) (lf 1026937276964839618) (lf 52232909938767) (lf 3219847)) (node (node (lf 97318121808009) (lf 136355548954736) (lf 97318121808009) (lf 97318121808009)) (lf 1053962173398221003) (lf 15571132612) (lf 3211569))))) (node (node (node (node (node (lf 548883) (lf 3473717) (lf 548883) (lf 548883)) (node (lf 8560118005452542083208) (lf 139654889193596) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 5167996997) (lf 1892455)) (node (node (lf 117110136316053) (lf 3490145) (lf 117110136316053) (lf 117110136316053)) (lf 1482805) (lf 5839151171) (lf 8389533797)) (node (node (lf 1946378261) (lf 119856968712216) (lf 1946378261) (lf 1946378261)) (lf 68723570810909) (lf 9150593986187708924056) (lf 25233924152)) (node (node (lf 11476983971) (lf 117661166649416) (lf 11476983971) (lf 11476983971)) (lf 56629748359235) (lf 69825364418639) (lf 3326211))) (node (node (node (lf 630829) (lf 3195205) (lf 630829) (lf 630829)) (lf 1417261) (lf 5436465227) (lf 1071984270166769830)) (node (node (lf 10671546515) (lf 3391851) (lf 10671546515) (lf 10671546515)) (lf 101167217803412) (lf 119311307415701) (lf 61030076833871)) (node (node (lf 14832378013) (lf 123156577386536) (lf 14832378013) (lf 14832378013)) (lf 12819325087) (lf 53332555817045) (lf 2089195)) (node (node (lf 99517413531813) (lf 131955623329876) (lf 99517413531813) (lf 99517413531813)) (lf 127007486173379) (lf 9371954918371161194702) (lf 3162383))) (node (node (node (lf 1812111379) (lf 3457359) (lf 1812111379) (lf 1812111379)) (lf 4228259887) (lf 16040714443) (lf 136904835899561)) (node (node (lf 88520954929301) (lf 3539315) (lf 88520954929301) (lf 88520954929301)) (lf 66524279021593) (lf 122610110881991) (lf 131407411994831)) (node (node (lf 10805829783) (lf 126455917625396) (lf 10805829783) (lf 10805829783)) (lf 13624713411) (lf 105180088500219139439820828) (lf 210015244632126)) (node (node (lf 11745435815) (lf 128657491050586) (lf 11745435815) (lf 11745435815)) (lf 128106595147973) (lf 141302345490649) (lf 3277079))) (node (node (node (lf 46731190509587) (lf 3473751) (lf 46731190509587) (lf 46731190509587)) (lf 16040452263) (lf 114912858317001) (lf 7181459531)) (node (node (lf 50031738740763) (lf 3506557) (lf 50031738740763) (lf 50031738740763)) (lf 33539064487963) (lf 136903762043081) (lf 132507192074417)) (node (node (lf 123705863954585) (lf 136351925076026) (lf 123705863954585) (lf 123705863954585)) (lf 125907571876035) (lf 9298154428528259072156) (lf 141304224751841)) (node (node (lf 10920724719606218145828) (lf 138553766936676) (lf 10920724719606218145828) (lf 10920724719606218145828)) (lf 50033081278531) (lf 6913024067) (lf 3162407)))) (node (node (node (node (lf 1597587) (lf 3359035) (lf 1597587) (lf 1597587)) (lf 58827831894059) (lf 663629) (lf 1612349146651181126)) (node (node (lf 954862087519248530) (lf 3228003) (lf 954862087519248530) (lf 954862087519248530)) (lf 29140480991253) (lf 102157552558725185994768402) (lf 8389435437)) (node (node (lf 4093911069) (lf 128653061865496) (lf 4093911069) (lf 4093911069)) (lf 139100906021045) (lf 12765570287955625001034) (lf 141303956185305)) (node (node (lf 55528088969251) (lf 126457259802696) (lf 55528088969251) (lf 55528088969251)) (lf 56630687883331) (lf 123710025195727) (lf 3482023))) (node (node (node (lf 1679533) (lf 3211591) (lf 1679533) (lf 1679533)) (lf 401453) (lf 5302214727) (lf 128108608659657)) (node (node (lf 963857191877664914) (lf 3309933) (lf 963857191877664914) (lf 963857191877664914)) (lf 12819308695) (lf 118761551593620) (lf 69826438291535)) (node (node (lf 1302559) (lf 131952670539816) (lf 1302559) (lf 1302559)) (lf 1144019321196232862) (lf 51133398294605) (lf 1925307)) (node (node (lf 810742502202319010) (lf 119861129461846) (lf 810742502202319010) (lf 810742502202319010)) (lf 1035941177416278210) (lf 9371954918370892693662) (lf 3293455))) (node (node (node (lf 3422740499) (lf 3162451) (lf 3422740499) (lf 3422740499)) (lf 7449468971) (lf 8781650092566125297862) (lf 132506789159081)) (node (node (lf 101715631349909) (lf 3424633) (lf 101715631349909) (lf 101715631349909)) (lf 16711622837) (lf 122060287959238) (lf 140203773452463)) (node (node (lf 12819095707) (lf 138550545711156) (lf 12819095707) (lf 12819095707)) (lf 46734143692867) (lf 123709890977949) (lf 17249067247)) (node (node (lf 127005338427555) (lf 139652607492186) (lf 127005338427555) (lf 127005338427555)) (lf 119311039013061) (lf 141302345474257) (lf 3162395))) (node (node (node (lf 46732801155093) (lf 3391835) (lf 46732801155093) (lf 46732801155093)) (lf 1369155862660497452) (lf 132505178579145) (lf 58830516477995)) (node (node (lf 87421711769747) (lf 3408255) (lf 87421711769747) (lf 87421711769747)) (lf 11584834534455804051482) (lf 136904298930389) (lf 1153054011731804368)) (node (node (lf 123156108132504) (lf 1736788) (lf 123156108132504) (lf 123156108132504)) (lf 117111747322053) (lf 53332690034767) (lf 1157564759124410592)) (node (node (lf 97318121824421) (lf 136354877866086) (lf 97318121824421) (lf 97318121824421)) (lf 12175328513094859710530) (lf 106993846205060452603936802) (lf 3424553)))) (node (node (node (node (lf 145138219417609) (lf 3522875) (lf 145138219417609) (lf 145138219417609)) (lf 96218878664867) (lf 14027432139) (lf 13208364209366475784230)) (node (node (lf 47830836387863) (lf 3424613) (lf 47830836387863) (lf 47830836387863)) (lf 11363464596172608782356) (lf 46734814781461) (lf 1957999)) (node (node (lf 6241624093) (lf 139648178307096) (lf 6241624093) (lf 6241624093)) (lf 1135011022429913260) (lf 12765570287405265141786) (lf 140754200363224)) (node (node (lf 55528894308389) (lf 138551887888456) (lf 55528894308389) (lf 55528894308389)) (lf 12027736550504854511682) (lf 140202833862871) (lf 3178761))) (node (node (node (lf 647215) (lf 3424585) (lf 647215) (lf 647215)) (lf 11611234469) (lf 7449731143) (lf 132506789404841)) (node (node (lf 31337759301653) (lf 3342703) (lf 31337759301653) (lf 31337759301653)) (lf 12752191638) (lf 52232641470535) (lf 132507192090831)) (node (node (lf 6375612447) (lf 102266661453876) (lf 6375612447) (lf 6375612447)) (lf 5570601027) (lf 68725718605853) (lf 208915598639164)) (node (node (lf 1368103) (lf 128657222615126) (lf 1368103) (lf 1368103)) (lf 44535120453701) (lf 53332555735073) (lf 3522835))) (node (node (node (lf 82814444134824463330082835) (lf 3391829) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 11879702699) (lf 62128917192783) (lf 8855486620552901755048)) (node (node (lf 7969714099905612644488) (lf 3539321) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 101716973658265) (lf 122060220711062) (lf 9372026984762365821102)) (node (node (lf 14966841503) (lf 116560715481146) (lf 14966841503) (lf 14966841503)) (lf 46734412161093) (lf 123709890928845) (lf 17114718399)) (node (node (lf 1384489) (lf 131956428636256) (lf 1384489) (lf 1384489)) (lf 8560262142083443769540) (lf 9445746397716005126304) (lf 3490077))) (node (node (node (lf 86321931657363) (lf 3342685) (lf 86321931657363) (lf 86321931657363)) (lf 97318457409704) (lf 1080978823360118984) (lf 8389533803)) (node (node (lf 120407060603027) (lf 3539327) (lf 120407060603027) (lf 120407060603027)) (lf 12819341499) (lf 136903762026649) (lf 9445818464106941382832)) (node (node (lf 6644080675) (lf 1867876) (lf 6644080675) (lf 6644080675)) (lf 954875284611965122) (lf 69825498701911) (lf 3162371)) (node (node (lf 128105521160359) (lf 136355146301546) (lf 128105521160359) (lf 128105521160359)) (lf 129206509461699) (lf 55531981545509) (lf 3244331)))) (node (node (node (node (lf 13423018121) (lf 3350935) (lf 13423018121) (lf 13423018121)) (lf 837765199746654370) (lf 14832771277) (lf 131407143297191)) (node (node (lf 118207768879251) (lf 3408231) (lf 118207768879251) (lf 118207768879251)) (lf 101716973625493) (lf 12544200348022960848916) (lf 62129856897071)) (node (node (lf 12684861595) (lf 109962437656616) (lf 12684861595) (lf 12684861595)) (lf 69823216705583) (lf 14967070875) (lf 2089213)) (node (node (lf 125905424130211) (lf 123159530176596) (lf 125905424130211) (lf 125905424130211)) (lf 118211393167559) (lf 122610245099727) (lf 3244301))) (node (node (node (lf 1695919) (lf 3195211) (lf 1695919) (lf 1695919)) (lf 12684992677) (lf 14027448519) (lf 136905372803301)) (node (node (lf 10330428900450345598996) (lf 3391859) (lf 10330428900450345598996) (lf 10330428900450345598996)) (lf 1515577) (lf 12617996332616565440534) (lf 132507192058031)) (node (node (lf 4228112407) (lf 117659824472116) (lf 4228112407) (lf 4228112407)) (lf 6644359235) (lf 68725987057741) (lf 140754468700348)) (node (node (lf 1324083581899038754) (lf 139652339056726) (lf 1324083581899038754) (lf 1324083581899038754)) (lf 1477224663142154248) (lf 1585320401323032608) (lf 3277077))) (node (node (node (lf 84672462880915) (lf 3539285) (lf 84672462880915) (lf 84672462880915)) (lf 11745452199) (lf 62128917192777) (lf 1925227)) (node (node (lf 7969822190145161560200) (lf 3391869) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 1116994424494424216) (lf 119311441764505) (lf 7584210993)) (node (node (lf 53328528777241) (lf 125356808634426) (lf 53328528777241) (lf 53328528777241)) (lf 11953940561512800755778) (lf 139103322218653) (lf 141304358969585)) (node (node (lf 31339370061863) (lf 126459138850916) (lf 31339370061863) (lf 31339370061863)) (lf 8560262142083443769480) (lf 7181475939) (lf 3359011))) (node (node (node (lf 117108525670547) (lf 3375457) (lf 117108525670547) (lf 117108525670547)) (lf 3557187619) (lf 6107603027) (lf 7181475917)) (node (node (lf 981886983952629915) (lf 1245208) (lf 981886983952629915) (lf 981886983952629915)) (lf 33539064504349) (lf 136903761928345) (lf 679987)) (node (node (lf 6644129827) (lf 2031736) (lf 6644129827) (lf 6644129827)) (lf 1026937276964864197) (lf 69825364451415) (lf 3227907)) (node (node (lf 128104984289445) (lf 138554572243056) (lf 128104984289445) (lf 128104984289445)) (lf 1053962173263995074) (lf 15571132580) (lf 3309873))))) (node (node (node (node (node (lf 548899) (lf 3506485) (lf 548899) (lf 548899)) (lf 8560118009301034123400) (lf 6241755211) (lf 61029808365639)) (node (node (lf 117110136348821) (lf 3514795) (lf 117110136348821) (lf 117110136348821)) (lf 31339638579237) (lf 5839151123) (lf 8389533773)) (node (node (lf 4093878299) (lf 123155503644696) (lf 4093878299) (lf 4093878299)) (lf 11658617006051033448476) (lf 1794139) (lf 25233924152)) (node (node (lf 93469629776035) (lf 119860189937736) (lf 93469629776035) (lf 93469629776035)) (lf 47834058006599) (lf 69825364418591) (lf 3350935))) (node (node (node (lf 147339658756124) (lf 3227973) (lf 147339658756124) (lf 147339658756124)) (lf 3020251173) (lf 5436465223) (lf 130857387475110)) (node (node (lf 118208171532435) (lf 3457387) (lf 118208171532435) (lf 118208171532435)) (lf 103366241058964) (lf 121510330671253) (lf 61030076833839)) (node (node (lf 12684861589) (lf 125355600674856) (lf 12684861589) (lf 12684861589)) (lf 17114325179) (lf 53332555817037) (lf 2089179)) (node (node (lf 125905692598437) (lf 136353669906516) (lf 125905692598437) (lf 125905692598437)) (lf 127008023044291) (lf 8265145767599913156766) (lf 3211535))) (node (node (node (lf 3422724115) (lf 3178833) (lf 3422724115) (lf 3422724115)) (lf 7449485359) (lf 14966972615) (lf 128108474212521)) (node (node (lf 101715094462613) (lf 3252619) (lf 101715094462613) (lf 101715094462613)) (lf 1405189058262794264) (lf 122610110881943) (lf 131407411994799)) (node (node (lf 12819112095) (lf 128654940913716) (lf 12819112095) (lf 12819112095)) (lf 13624729795) (lf 123709890978005) (lf 210015244501054)) (node (node (lf 127005338443943) (lf 131956025983066) (lf 127005338443943) (lf 127005338443943)) (lf 110514274869385) (lf 141302345490641) (lf 3408153))) (node (node (node (lf 46732801122323) (lf 3490135) (lf 46732801122323) (lf 46732801122323)) (lf 16040583343) (lf 123709085573321) (lf 7181459499)) (node (node (lf 50031738707987) (lf 3539325) (lf 50031738707987) (lf 50031738707987)) (lf 34638576115755) (lf 119311441666201) (lf 141303419363537)) (node (node (lf 123705863938201) (lf 138550948364346) (lf 123705863938201) (lf 123705863938201)) (lf 117111747289283) (lf 9298167940976408625308) (lf 141304224686305)) (node (node (lf 10920724715757726105608) (lf 139653278580836) (lf 10920724715757726105608) (lf 10920724715757726105608)) (lf 58829979639883) (lf 6913024035) (lf 3227943)))) (node (node (node (node (lf 1597603) (lf 3391803) (lf 1597603) (lf 1597603)) (lf 58827831861283) (lf 6241755205) (lf 1612349146651181094)) (node (node (lf 954862087519273109) (lf 3309923) (lf 954862087519273109) (lf 954862087519273109)) (lf 33538930286613) (lf 1744981) (lf 13429788193594113032236)) (node (node (lf 6241394717) (lf 131951596797976) (lf 6241394717) (lf 6241394717)) (lf 139100905971885) (lf 12765570287955625000986) (lf 141303956185273)) (node (node (lf 55528894275619) (lf 128656283091016) (lf 55528894275619) (lf 55528894275619)) (lf 56630687948871) (lf 140202833862875) (lf 3514795))) (node (node (node (lf 13691617436) (lf 3227975) (lf 13691617436) (lf 13691617436)) (lf 368677) (lf 6375989323) (lf 128108608659625)) (node (node (lf 1253401) (lf 3342701) (lf 1253401) (lf 1253401)) (lf 12416508055) (lf 120960574849172) (lf 69826438291503)) (node (node (lf 2214846491) (lf 136350717116456) (lf 2214846491) (lf 2214846491)) (lf 1597507) (lf 68725718605909) (lf 1794235)) (node (node (lf 1026915284316102818) (lf 123159664394326) (lf 1026915284316102818) (lf 1026915284316102818)) (lf 1035945575462789314) (lf 9371950412022486253726) (lf 3326223))) (node (node (node (lf 5570224147) (lf 3195219) (lf 5570224147) (lf 5570224147)) (lf 4228243495) (lf 1712209) (lf 136904835670185)) (node (node (lf 119309428007061) (lf 3449251) (lf 119309428007061) (lf 119309428007061)) (lf 12416524441) (lf 122060287959190) (lf 9372026984762366017742)) (node (node (lf 14966579355) (lf 139650057355316) (lf 14966579355) (lf 14966579355)) (lf 55530236715075) (lf 121510733455565) (lf 17249067231)) (node (node (lf 15503515811) (lf 125359358771296) (lf 15503515811) (lf 15503515811)) (lf 128107132035269) (lf 9445746397716005191888) (lf 3195163))) (node (node (node (lf 46732801187861) (lf 3440987) (lf 46732801187861) (lf 46732801187861)) (lf 132503030849709) (lf 132506252353741) (lf 13355938164155175485482)) (node (node (lf 102815008792731) (lf 3441023) (lf 102815008792731) (lf 102815008792731)) (lf 11584834534455803985946) (lf 123709622493337) (lf 1153054011731804336)) (node (node (lf 1335331) (lf 1753174) (lf 1335331) (lf 1335331)) (lf 125907840344261) (lf 69825498701915) (lf 1157564759124345056)) (node (node (lf 101716168335525) (lf 138553901154406) (lf 101716168335525) (lf 101716168335525)) (lf 113813212455107) (lf 1876069) (lf 3457321)))) (node (node (node (node (lf 145140366901257) (lf 3277117) (lf 145140366901257) (lf 145140366901257)) (lf 129204227498147) (lf 13758980293) (lf 131407277777095)) (node (node (lf 1252017190694215698) (lf 3457381) (lf 1252017190694215698) (lf 1252017190694215698)) (lf 11363446580124630417428) (lf 1531274456545771588) (lf 62129856929895)) (node (node (lf 85837127663781805736280084) (lf 98967321215016) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 1135011022429913244) (lf 14967087323) (lf 140754200363192)) (node (node (lf 10773132750418941878306) (lf 139651399532616) (lf 10773132750418941878306) (lf 10773132750418941878306)) (lf 113812943986883) (lf 123710025162911) (lf 3227913))) (node (node (node (lf 148439304618014) (lf 3457353) (lf 148439304618014) (lf 148439304618014)) (lf 12684992683) (lf 7449862223) (lf 136904835915977)) (node (node (lf 18143619768329) (lf 3457393) (lf 18143619768329) (lf 18143619768329)) (lf 12349390998) (lf 52232641470487) (lf 132507192090799)) (node (node (lf 2080595991) (lf 1474612) (lf 2080595991) (lf 2080595991)) (lf 6644342851) (lf 53332555767885) (lf 17249050845)) (node (node (lf 56627600613411) (lf 131955757547606) (lf 56627600613411) (lf 56627600613411)) (lf 1477224663142154308) (lf 1585320401457348688) (lf 3178773))) (node (node (node (lf 10134659219) (lf 3424597) (lf 10134659219) (lf 10134659219)) (lf 11879702695) (lf 53331750395977) (lf 9150634525732254580904)) (node (node (lf 7969822190145161576596) (lf 3187075) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 136901614280873) (lf 123709622509781) (lf 9372022478413690945710)) (node (node (lf 8191210140627843104918) (lf 117660227125306) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 55531042054213) (lf 139103322218709) (lf 17114587327)) (node (node (lf 26940786663461) (lf 136354475212896) (lf 26940786663461) (lf 26940786663461)) (lf 7969930299079227113608) (lf 9445746397715736690848) (lf 3178785))) (node (node (node (lf 99516071190675) (lf 3277151) (lf 99516071190675) (lf 99516071190675)) (lf 131953275027628) (lf 1080987069898670284) (lf 7584178253)) (node (node (lf 102815008776339) (lf 92369177608216) (lf 102815008776339) (lf 102815008776339)) (lf 855787295844155546) (lf 136904298930377) (lf 1153054011328954544)) (node (node (lf 2886000675) (lf 1884262) (lf 2886000675) (lf 2886000675)) (lf 1026932878649893058) (lf 69825498701903) (lf 3187075)) (node (node (lf 128104447402121) (lf 138554169589866) (lf 128104447402121) (lf 128104447402121)) (lf 981897982156300482) (lf 1603336999258325028) (lf 3309867)))) (node (node (node (node (lf 13423149193) (lf 3547567) (lf 13423149193) (lf 13423149193)) (lf 1053937981860438178) (lf 14832738501) (lf 130857454854342)) (node (node (lf 10671562903) (lf 3424615) (lf 10671562903) (lf 10671562903)) (lf 103915996881045) (lf 1531274456545656852) (lf 69826572574799)) (node (node (lf 14832345243) (lf 116559507521576) (lf 14832345243) (lf 14832345243)) (lf 69823216705567) (lf 14698504347) (lf 2072811)) (node (node (lf 99517413499043) (lf 125358553464916) (lf 99517413499043) (lf 99517413499043)) (lf 127007486189767) (lf 122610245099679) (lf 3260685))) (node (node (node (lf 13825851550) (lf 3244363) (lf 13825851550) (lf 13825851550)) (lf 846773498580123812) (lf 14966989007) (lf 132506789388489)) (node (node (lf 10330428896601853558792) (lf 3424627) (lf 10330428896601853558792) (lf 10330428896601853558792)) (lf 31339638497305) (lf 1540282755446358038) (lf 140203907735759)) (node (node (lf 6375596055) (lf 119858847760436) (lf 6375596055) (lf 6375596055)) (lf 6644392003) (lf 68725987057693) (lf 2089087)) (node (node (lf 1324114368627269666) (lf 123159932829786) (lf 1324114368627269666) (lf 1324114368627269666)) (lf 1477224663142137864) (lf 123710025212113) (lf 3162391))) (node (node (node (lf 1220629) (lf 3359063) (lf 1220629) (lf 1220629)) (lf 12819226795) (lf 12396644407632502292552) (lf 7449960547)) (node (node (lf 1269787) (lf 3416479) (lf 1269787) (lf 1269787)) (lf 1531963) (lf 123709622509769) (lf 7583965233)) (node (node (lf 1297054836638056472) (lf 126456320278586) (lf 1297054836638056472) (lf 1297054836638056472)) (lf 11953940565911115702338) (lf 139103053717709) (lf 141304358969569)) (node (node (lf 31338833174537) (lf 128658162139236) (lf 31338833174537) (lf 31338833174537)) (lf 8560262142083443753096) (lf 6778806339) (lf 3457315))) (node (node (node (lf 117110136283283) (lf 3408225) (lf 117110136283283) (lf 117110136283283)) (lf 3557187603) (lf 5704933443) (lf 7181475885)) (node (node (lf 981886983818403986) (lf 109961363914776) (lf 981886983818403986) (lf 981886983818403986)) (lf 68723570860085) (lf 8265118743802991411352) (lf 203416228479026)) (node (node (lf 87650737709102135901454371) (lf 2064508) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (lf 1630279) (lf 52232909938719) (lf 3252619)) (node (node (lf 128105521160357) (lf 139654083887216) (lf 128105521160357) (lf 128105521160357)) (lf 1053962173398212802) (lf 127558718357668) (lf 3375413))))) (node (node (node (node (node (lf 141841429446674) (lf 3522869) (lf 141841429446674) (lf 141841429446674)) (lf 8560118009301034107016) (lf 630859) (lf 61029808365607)) (node (node (lf 810733705035423890) (lf 3162467) (lf 810733705035423890) (lf 810733705035423890)) (lf 31339638579221) (lf 6107586627) (lf 8389533741)) (node (node (lf 6241361947) (lf 125354526933016) (lf 6241361947) (lf 6241361947)) (lf 103916399665325) (lf 52233044189211) (lf 25233924152)) (node (node (lf 1351717) (lf 123158724870216) (lf 1351717) (lf 1351717)) (lf 56630151028807) (lf 105784551419033653416149022) (lf 3416479))) (node (node (node (lf 1417373) (lf 3342661) (lf 1417373) (lf 1417373)) (lf 368683) (lf 6376005711) (lf 132506789404901)) (node (node (lf 14429642899) (lf 3195245) (lf 14429642899) (lf 14429642899)) (lf 846777897163456660) (lf 120960776315076) (lf 69826438324303)) (node (node (lf 14832345237) (lf 126455112319016) (lf 14832345237) (lf 14832345237)) (lf 17114325167) (lf 68725987057755) (lf 2089147)) (node (node (lf 125906229469349) (lf 138552693194836) (lf 125906229469349) (lf 125906229469349)) (lf 127008023109831) (lf 9371954918371161194654) (lf 3244303))) (node (node (node (lf 5570207763) (lf 3211601) (lf 5570207763) (lf 5570207763)) (lf 3154468903) (lf 16040714439) (lf 136905372803273)) (node (node (lf 101715631349911) (lf 3375481) (lf 101715631349911) (lf 101715631349911)) (lf 12416622761) (lf 119311441649815) (lf 140203773485231)) (node (node (lf 14966595743) (lf 131953475846196) (lf 14966595743) (lf 14966595743)) (lf 111063963566275) (lf 123709890977997) (lf 1720444884026638398)) (node (node (lf 15503532199) (lf 136354072559706) (lf 15503532199) (lf 15503532199)) (lf 119311039013063) (lf 123709890961617) (lf 3424537))) (node (node (node (lf 29139004497941) (lf 3539287) (lf 29139004497941) (lf 29139004497941)) (lf 1450033) (lf 132505178595529) (lf 61030076801099)) (node (node (lf 10404224882845128286226) (lf 3359103) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 34638576115739) (lf 136903762043033) (lf 141303419314385)) (node (node (lf 88521290514584) (lf 139650460008506) (lf 88521290514584) (lf 88521290514584)) (lf 125907840311491) (lf 1826911) (lf 141303956250849)) (node (node (lf 10920724719606218145800) (lf 128658296356966) (lf 10920724719606218145800) (lf 10920724719606218145800)) (lf 58829979607107) (lf 7181459523) (lf 3309863)))) (node (node (node (node (lf 13020446866) (lf 3440955) (lf 13020446866) (lf 13020446866)) (lf 10994520702001000833058) (lf 630853) (lf 1612345298024710182)) (node (node (lf 1237015) (lf 3375461) (lf 1237015) (lf 1237015)) (lf 33538661720085) (lf 51132995625029) (lf 13429734147099646853164)) (node (node (lf 4093878293) (lf 136349643374616) (lf 4093878293) (lf 4093878293)) (lf 139100905971869) (lf 12765570287955624935450) (lf 141303956054201)) (node (node (lf 29140078370853) (lf 131954818023496) (lf 29140078370853) (lf 29140078370853)) (lf 12027664488512367419458) (lf 123710025195679) (lf 3547567))) (node (node (node (lf 385055) (lf 3342663) (lf 385055) (lf 385055)) (lf 499757) (lf 7449731147) (lf 136905372803303)) (node (node (lf 18143619768341) (lf 3285391) (lf 18143619768341) (lf 18143619768341)) (lf 12819161239) (lf 990910679573102740) (lf 110620845065368920025317422)) (node (node (lf 2214846487) (lf 138549740404776) (lf 2214846487) (lf 2214846487)) (lf 4765294659) (lf 51133398294557) (lf 1144052859522465978)) (node (node (lf 1026919682631049378) (lf 125358687682646) (lf 1026919682631049378) (lf 1026919682631049378)) (lf 1035945575865442498) (lf 1843297) (lf 3391763))) (node (node (node (lf 3422773267) (lf 3277139) (lf 3422773267) (lf 3422773267)) (lf 7449468967) (lf 53331750412361) (lf 9150666052579048063176)) (node (node (lf 119309428072601) (lf 3473785) (lf 119309428072601) (lf 119309428072601)) (lf 16711622825) (lf 118761685827734) (lf 9372026984762366017710)) (node (node (lf 12819095703) (lf 1523770) (lf 12819095703) (lf 12819095703)) (lf 46734412128323) (lf 139103053766869) (lf 17249067199)) (node (node (lf 15503581351) (lf 126458870415456) (lf 15503581351) (lf 15503581351)) (lf 128107668906181) (lf 8302034753247350751392) (lf 3244315))) (node (node (node (lf 10182836931263069331474) (lf 3490139) (lf 10182836931263069331474) (lf 10182836931263069331474)) (lf 132503030849705) (lf 132506252353737) (lf 130857655943338)) (node (node (lf 120407194837147) (lf 3473791) (lf 120407194837147) (lf 120407194837147)) (lf 11584825526706189451290) (lf 136903762026697) (lf 1085498367650955440)) (node (node (lf 2617548835) (lf 1785946) (lf 2617548835) (lf 2617548835)) (lf 125908377215173) (lf 53332690034719) (lf 1157564758855909600)) (node (node (lf 128104447402149) (lf 139653412798566) (lf 128104447402149) (lf 128104447402149)) (lf 120410416455883) (lf 6778806341) (lf 3162411)))) (node (node (node (node (lf 110512261243017) (lf 3277119) (lf 110512261243017) (lf 110512261243017)) (lf 102816082649251) (lf 14832738507) (lf 131407277777063)) (node (node (lf 1252047977422446610) (lf 3506533) (lf 1252047977422446610) (lf 1252047977422446610)) (lf 11363464594523139899412) (lf 1531274456545771540) (lf 69826572574827)) (node (node (lf 10805813403) (lf 102265856147496) (lf 10805813403) (lf 10805813403)) (lf 1135011022429847708) (lf 14832853147) (lf 140754200232120)) (node (node (lf 10773348923201055662114) (lf 117661971955796) (lf 10773348923201055662114) (lf 10773348923201055662114)) (lf 118210990497987) (lf 140202833862863) (lf 3178765))) (node (node (node (lf 1433759) (lf 3490121) (lf 1433759) (lf 1433759)) (lf 11879686309) (lf 100949364644900102929465414) (lf 136904835915945)) (node (node (lf 31338296188951) (lf 3482023) (lf 31338296188951) (lf 31338296188951)) (lf 104465954029718) (lf 52232641372183) (lf 140203907735783)) (node (node (lf 4228112411) (lf 109963242962996) (lf 4228112411) (lf 4228112411)) (lf 5033746499) (lf 68725987057749) (lf 16980353213)) (node (node (lf 56628003282983) (lf 136353804124246) (lf 56628003282983) (lf 56628003282983)) (lf 12101424440460528091144) (lf 1585320401457348640) (lf 3195157))) (node (node (node (lf 10403094675) (lf 3473749) (lf 10403094675) (lf 10403094675)) (lf 12819243183) (lf 62127843418185) (lf 9150666052579047833768)) (node (node (lf 7969822186296669536392) (lf 3219847) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 136901614280857) (lf 119311441764553) (lf 1974385)) (node (node (lf 1318945) (lf 119859250413626) (lf 1318945) (lf 1318945)) (lf 55531042086981) (lf 123709890928797) (lf 1153061708313116862)) (node (node (lf 31338833174565) (lf 138553498501216) (lf 31338833174565) (lf 31338833174565)) (lf 8560226109437932765320) (lf 9445746396616225063072) (lf 3211553))) (node (node (node (lf 117108257235091) (lf 3318163) (lf 117108257235091) (lf 117108257235091)) (lf 131953275027624) (lf 1080987069898653896) (lf 7584178221)) (node (node (lf 120407194820755) (lf 98966247473176) (lf 120407194820755) (lf 120407194820755)) (lf 1548349) (lf 123709622395033) (lf 811091)) (node (node (lf 3422871587) (lf 1917034) (lf 3422871587) (lf 3422871587)) (lf 1026937276696404162) (lf 69825498701855) (lf 3195139)) (node (node (lf 101716705222821) (lf 139653681234026) (lf 101716705222821) (lf 101716705222821)) (lf 1053955576194228418) (lf 128108474179749) (lf 3178801)))) (node (node (node (node (lf 368669) (lf 3490115) (lf 368669) (lf 368669)) (lf 1053944579064430763) (lf 990906280989769924) (lf 130857454854310)) (node (node (lf 118208171548823) (lf 3457383) (lf 118208171548823) (lf 118208171548823)) (lf 103366442524836) (lf 121510599237829) (lf 69826572574767)) (node (node (lf 10805813397) (lf 117659019165736) (lf 10805813397) (lf 10805813397)) (lf 1432179320012783646) (lf 999920078253801626) (lf 2072795)) (node (node (lf 125905692565667) (lf 126458065109076) (lf 125905692565667) (lf 125905692565667)) (lf 127008023060679) (lf 140202699579599) (lf 3293453))) (node (node (node (lf 1204243) (lf 3260747) (lf 1204243) (lf 1204243)) (lf 1433647) (lf 16040730831) (lf 132506789388457)) (node (node (lf 10330428900450345598984) (lf 3473779) (lf 10330428900450345598984) (lf 10330428900450345598984)) (lf 66524279119913) (lf 1540278906820018198) (lf 140203907735727)) (node (node (lf 6375858207) (lf 123157382692916) (lf 6375858207) (lf 6375858207)) (lf 97322144410151951708749891) (lf 68725718556749) (lf 69826438225983)) (node (node (lf 11342766243) (lf 125358956118106) (lf 11342766243) (lf 11342766243)) (lf 114912455614661) (lf 141302345490653) (lf 3211543))) (node (node (node (lf 29138736029715) (lf 3408215) (lf 29138736029715) (lf 29138736029715)) (lf 16040452267) (lf 12396716465226540220488) (lf 7449960523)) (node (node (lf 32437539397651) (lf 3441021) (lf 32437539397651) (lf 32437539397651)) (lf 34638710399019) (lf 136904298930391) (lf 1657386792661942320)) (node (node (lf 1297089471455674396) (lf 128655343566906) (lf 1297089471455674396) (lf 1297089471455674396)) (lf 112713432342723) (lf 139103053717661) (lf 141304358904033)) (node (node (lf 31339370061861) (lf 131956697071716) (lf 31339370061861) (lf 31339370061861)) (lf 50032947060803) (lf 6778806307) (lf 3227941))) (node (node (node (lf 99516339658901) (lf 3440993) (lf 99516339658901) (lf 99516339658901)) (lf 3959840803) (lf 5704933395) (lf 8389484621)) (node (node (lf 1286173) (lf 116558433779736) (lf 1286173) (lf 1286173)) (lf 68723570860077) (lf 9150562459341049888920) (lf 2039929)) (node (node (lf 11208532131) (lf 2080894) (lf 11208532131) (lf 11208532131)) (lf 43435608825923) (lf 69825364451407) (lf 3260675)) (node (node (lf 128104447385737) (lf 138555109113976) (lf 128104447385737) (lf 128104447385737)) (lf 1679437) (lf 15369535652) (lf 3391797))))))
set_option maxRecDepth 524288 in
private def p2438848 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xd25f3c389097d29e653c870097cb2ae43804be38c4e17e25f0c0350f5222bc3e1809491972334465870897bf00d43d488af0fb20572441c885110518561b485f90c2a0d1a5eec08f09812f6e17e873297b32cac43d4a19800e28643ea4bd78d321d025eac08301b52f4e59d873297a31a645e7c8e70e812f3646d887c97970b4406c4bc98d2a17843054bc780ba2f1a5b0c0a116c12f1e1a484aa978b139c59f4a5b94b600d23c4cbbd0f121c025e1c39f0c6a138c1ed4bc189c61c625dfc06b05292ef622d85b4977723b444ec8cd11392ee60358b7f96fe1c1a5dbc0a101b1289e1be8a26976b217c46e88ba945b11e41c48355097228b424a47898f12232a5d9c2f70e651e363c6885917452cb65968ba28f2321743c8887b0b6d2ec61618706975f2cac4634ae395c621925d6c0d30556036a5d5c47909292ea622d85690b692e9e34b8740974b0b5438a4ba388f2125a507c6fd141e1c1a5d0c1cd0c492e7e0e68620973b1a843054b9b8ae61d025ccc2cb053d2e5e1c4860e972b1a843064b93869a0e041dc4b918eca1cea5c7c47d08fe286a5c6c62f0ec21c5250fc05d05451dde46b87768fcb287c01a477d806a1e9c3be87e503750fa6336840707d1226657c88989717019c1494ac780d62b1a3cbc79700492e2655c8704970f11e45c2c06b092d1dd616087048ee71dd43b94b83871212e25c0c70100d62dfe4688a99092d2df60358292916300d435787ab10ee22c25bdc3e707c2286a510c0a1144120e646a8838862b0d0c20a837886270c54013831296f305fc15682a296ef071c1024b75883217e25b9c6bb0396187a5a6c3a716992dc620e837296df0e9430e84d30d761ae45b6c0a900792dae5b5898709be260a5b5c4e309ea26b25b4c41d06f11bce35d86f296cf0af45b2c01101812d8e1ce861c966f1adc30e47ff966e1ffa5b0c4db099d2d7e35b86ea96bb0dbc2788a0496b706cc0f24b598dea09643754b57833617ea5aac1470999214e0df82b48f0f214c3c38b5391921c025a8c8b710692d3e2c8839b09a12d3635c861c96970da42fc4b49834217ea5a3ca8d11912d161b784aa96871a645924b4185a21c5a59fc2d70e2d2cf616b871494c7298c3054b3b94fa236259cc4e70e312cde46e87e8966b06cc15a4b338ae62bf4598ca5f09712cbe4668860965b28b425c4b2b91d22172514ca290e812ca601a831f0f5222bc40b4b278bc22c961c4860a9547069c5514b238f7a23543ea4ae5884e2b92590c5550e751eb643c8785806a1e143d64b1f85fa0baa58ecb0f0e812c6e44c88e910612c6642988dd10f92c5e1a083aa962b0c641594b138d561d02588c2cb0e311fae46687ea961f29f44474b0d82a609841954b0b952e290a584c02d06e217fa508ca111001298e53188a0960f284442a4b058d3217643054b038bb2183a580c5d90d32183257fc1c70c3d2bf62b9874495f71d0c473c8e715f31e4457bc8c70e012bd61cf861c95e7071c54d4af18e8229f443d47c595c21f12577c26100791e263c4887e945328a44734aed8c5e1c4a575c2cb0e2d2b8e3c68ae295d315d4573c5b915cb10a43a04ae391a21c12570c8dd0ffd2b7e2c484cc912323744484add91a21f2644287c895031c0c34c8a8095b71a843094ad986d6129a56bc78911951f2e46a87ca95ab193454444358e8a10d43a14ad3806a03a43d287cd91ae1f321f6c3ed068d2b4625c84330e812b3e34e8740959b0b3c1594acb834e19142fd4ac986e200b2563c47909311fb616582b28f171e2c3f64ac58dfa1ff447488b895870d942534ac18f22239c3a04abf874a134a55ec70715771ccc55cc8c911b7237446d4ab78f0e236c3994ab594fa1ff2559c4d90e312ac626c8716955f071c15a4aa989be2aa2556c56d0e892aae26a8aa98b26133252aca5503c92a9e2ce84d2954b069c2fd48078d26187a3c7c78f100d2a8e31f85fa9543137c5244a9f90a61e1c54ec8c90e092a6e16382b495331e3442c4a978932225644a88b710ad2a5624c8a93852a2a4642c8a8f910a2012546c8dd10a52a2e53e883095130b5438c4a879462200a542c36f0c012a0e2aa84a695031d0c53fc8c714fb23a44734a7b834e0a7a53cc60b14ef29144634a758a4e1cca539c3870c1529c62ec85f494df20d445b88ce94db1d0c529ca5311cd29ae46287e494d30ba4405c7911015299e1cf8a5694ab29543f64a658c521c4a531c3b9106f1e3441b4a6189de1c4a52fc861119a23b252ec39f0c41296e3d3882d918a20b252cc5e10df915e62408579071a12e252bc4d7099d29563c588cf0e0d294e3c88a51918e1c1a527c707146b28d43ff4a4d85960ad2525c62f14931d9c3894a4784f20bf41484a4591d22262521c3550be9290626c84cc947b111c51e4a3f8d96111c01e4a3d84ca00f251dc5db0cd928e634a89ce946f224451ac8dd1191227e45b889e9467017424b4a318f162252517c355092928b6514885c9457019424b4a298f222142513c79110ba12e2512c60d144706cc15c4a2189ca133a50fc7a50ef300943bc8798943b1a5430647738ee6001a50dc007004a1dcc46a8796943323543b94a17873e132a50ac007006a1ddc46b87a494271e9401a4a118f12237a507c8b911d2231a506c0a1099d282e0e3862094130da42ff4a0786de17e2502c0830955) (ReplayFast.packedGroup 6 0x21a44754cb5994e25b437e897096471c744e846fd88f609e42918cc910be21f425c84bd0b6a16dc212812f0dfa0af4591850d10da21546628842964704bc07080e502ba2c8c04a46fd884a064c23d86fd0bba177c662885110b620743c7850d0a16309c07080e5080232d2662c5df0bba176424a8ba306aa019466246fd832611ec13c884310961bf44368a990f1e14342858ba3184e0384200806b05f2332e0ae87830fb13326291847b04f22a344328869092a2e8c286850b0bb217742ef85db06aa0d5c036806b00ca038c66384b9165621ec2da85b7084620fe0ae83eb107e1f62663c42b198b0e44003882e9987176c660c71d138532fe13c8a8d15c221a414a8c270bba177c036806505f21dcc3cb8535197b0d5c24a4cbb8e3626e265cc99b133215a44cb4cb7920a32bc4814cb585f2286a659c77301c632c63ea815c995f11ec29185b50b6e2b943ce87d902ba0404084850d092e21544364cad8f9a284a655c48109792ba62db8ae90a6a1f92654c919057e24d2653cca7195226f42bd89ac995315b42b989aa994f27644dd8569139532964ea8527138d328e2cf85a10079328621e844507b530ce22c84530fc92e56161801103d12d564ec8527139528e612f82630309072e0e5862491d319e44f948dd8c62187246bc445075d23562f08b94919b274429389c2918b27dc33c89e4917322e44f8867913bd230e22d80110775169e01b85aa8b47169c01c85a29183054426748bf82a202aa45eca3913a122e6339868313b922de2558127094d22be05382b29113002444448a797b622363418940846700a407c4181830208ca445c193148d222603e888785460a8411d81ac910b13bc43bc6350e310f16278871901422d5452b80d7078a12aa437c4ef1037190438c4233846606aa012c81b0049001e40d8006806b21dc01a478190ee1e023cec8af0f391e0e45787828eff22bc3bf483f915e20fa3e9c8c50fa51dee462877a9013231440447df918a1f7a3e0c8c50f811ee646287b88f2b23143ca45eb91ae17aa3d8c8d70f6121ae46b88a69077235c41d47f191ae1fc23dbc8d70f6d1f6e46a87da8f5f23543d747ef91aa1fba3f1c8d50fc51ef646a87bc90872334421486991ba30ca029c8dd00a5219646e886a901b2374406481f91d2207a3d5c8e90f55207647488688f5320743d44813903a204a19fc885067d045644281148f4322143d0484f910a21ba426c88510c910de45b843682fb22dc0be46fd91861bf2425c8c10df9210e45e86fc903f22e437e47dd917e1bf22f5c8890bd51f6e44385ea8fa7222c2f547b3911a17aa245c84f09151ec6426848a8f5f212c2454437908610da19fc81f067d05f63ee817c8f571f6c0be41158fa60452029c7af00a51ea63d980528f431ec402940358f5600d23cec7a9006900963d080248f371e6c01247838f3a0092003c783000d1e063c080068eff1dfc003477b8ef6001a64fc70513a9327634a8b2695b7178456d4c6d85b231b264dc64117812ed620a8bb4986b30dc61a4c998c861c6252cc3a70c4922ee46e88bb14b1325e376843f0de9325600b83da914b22dc4524c5b98b6268a649c8c714fa2e9a400c8cd1001228e46e88a29923322435387a5806a1e943ccc8d70f321a0433f8024991f12044cb4c8d80be02ea3d1c7a30069322e1dd83bd065e0d72644c53d190f0c0c3994c858aee1d12641c06706060a4a640c11105251e7e01288770f3d31fe2bd8c7d890212e263dc52713310ed62fc8349076931e646d885e98ef19cc4d347778eee001a412c8c5104931d60c3860098e7211c411c8d7104521864668861097931c63498c6f86fa1872636c01709f60362635c679134131a61b6860098cf1a843a04c6586c617e2631c567099531861cb84ca98bf055c2dc4c5d8c861c5262dc673134131663268bc098af193438c4c51934631444d34c5589022662629c36d0bf120a646a882898a31a0c4ce4c4f838e0ac2626c9a718971c744d04c49839a0ae2623c14f02a62902622c3890e022ebc2604c1791be21fc29e8c170e65310e37c8c150e8531061d4843b088e1bba61fc3231479087617a872b04be08722adc55f0aba00b22acc5590ab600b22b8c5710b72109425c4c3d805200ac1884b5585a202845aa80d90792133a5aac11f16aa05a261dc153065530e6151829f024a022261bc7250e5a259a61ac9cb0e4e255a5d2c649174930ce45d86fc94c700445314c3192a625444ab8c2f88f628ba616c2570de130ae26c84a8985317642ed89e68f4723543d14bb586860fda57cc6fd176a12e242ecaf910b9309e13c8290912b125444a85f4984b02bc5d14c238eb61c4a610c1b30c1d1e36035878d11c5307e35886ee983b2c1c24a4855919a215225bc4b70775224e46688928f8f23343e34c15982a23ba60dc6fb092d20ce46688329833135c50b4c17821616da60ac89f0c15304e0d385fe98230d5424e4c0f83260a52606c389181712e43058c09913e218a603ca7f0e8130165dd87409807070430f4c0185ee2aea41ac8cf002222dc41a83b897ff0c641584bfd8c52187a5fdc34917ed2fe647786df116b22dc45a4bf78e022d1c24a4bf58c56281a5f9c38917e32ef45ec84b897df18f45034bed8ada2f3a547c37d0995216642c8a8f05252fae34c838917d32cc43a047a78f4e)) (q (ReplayFast.packedGroup 6 0x120413c87450e820c7418d871d1a66189c69a852318de18ac34b8d3698df148c4fc8c6f0e0134de4f9898d0f1227c269ac9a1174e268a699c48113d634b466cc701198f148c637c8d11702220c6574bf1994e2fc44ec89bb1352272c4a6852308f209e466c871d13ee31bc2f08af910d2207c1be838910be21f44288995097a16d42db8497092a1134057834907a613ec4894c6f84f226ec4d4847913b2148c389871505a2244c27e806b07622e8c4288b2b103a207c25c84bd0a16179c2f48091198d2fc65f8896c95e31a645788bbc97e3329c5f88c6f126934b64cc899f134212046844c6f92de31bc4b84c7589320a541a48c7498df09e438e8ca7090231bc684897698df12046538c6f12ea336c27d8d3310be2a346964d3392ea120425c837d1a361a4c3a088ed10aa34b647d8d3112d531be389871505a213f25f8c63b0c8231bc49c893f127a34b44a3893708f2148c5f84c6f8c8218a431d8c6f133226144e289c11a4f11e45f54ccd94be1d02637c6410c5218ec2408c6f13a6273c5f5898698df120413c86410c7617b46378ccd1a4e12e2666c85f109a2a3447887410d3233344d18d3180d6148c24b4d2789020e244c0898f0a461a643a088ed11e221544218883196933364268b2b11e221ec3a28741063a0c6c34c8caf134531be24086290c76267c69389e90a462ef443f887d10aa2cbc4328497092a1434285806b00ca038c666484f8dfa31bc4be884f12fd34be0c385fa99b318a432089ef132a0e2457c85e119b1213e42789349a5b18a43208943071224da606c5e11819213e42789709a33061c68c4d278c5219044c5484f994e25b44b7884f123134262f086a110d223ac3a0484f909e337c2f085e70bd2349c314871309de342468c85f906d2127c39d823b035634ae0bf8b9f0c3e34a622383a89a13196c2408d09097221344788d0d974e25e2684c629090212341be8d1b0c421a4c13187410da623b447884210886200459788831a1a12f46948d0912f134a601f81cd001d349e42785e112e934961b786410bf1347638e898c909f120413c848d15f221a440f884b06fa217c43e88eb0ffa213c25e87450e82338c34981871a36347468c8d239a3e1a64690c71d13e1347e38e89e69a3b2e9c3508d1913d1346e314861c9a3318ec2fd4c6f891a1bf42f68ca718de27244eb894b13fe26e44978a03090209e415f87051192231c570886510d229f466e4c6f98de24d268bc69717d9343e5f686970d42251c313894298df31bc4bf4d09800e1dcc41787b507222ef4294852519ca063c3cb4c6f994e31bc4db891f057e294c3a086930e3a26cc5d386a1136a34244d84c6f994e343c637892d11ce1d04349871d125217845d389271a1224aa637cca71a1e31bc4768ad71a0225ea68ac62b0bf134361b4834698df34344328ae10dee17b43a086931a160afc68a871d0e0a270c46385e1174e2cac4e089c50972189c6374d158e8a0c6c18e87410dee123466e871d13a2179c2f486670d4e144c3d380e50ef5337615f874506360c743a086f70e0a231c4688b2b110612e425e833b0c0a10cc67187a7031233743e94d0f84f2343c49689211a271204688c86916a5343e13c8d0d10d212042418485138e0afc38288cf118e29f43a28741063a0c6c349871d13862e9c35086a7138a27043d386270ef6187c0c4820d036605f2686c8c911d63404685c7410d2633fc5d386a113f227ac684c6270bf21bac30e836f06e2338621d84708dfb1bf44b94cdd8ef6199c66e46fd85ba338437e4d07942619ec3bc4d05863a340e18d87e49a030afc3824cff8e3a27ca670cca719c225b267ec0af0b6d3386670896e99f718bc38a4cf98e2e0b4447d4ce199c225c267bc2f70e7533d647d8cf389e62d02670cce1126933c604782b299df1c744a24ce981ca286a670c91919d209e42408ce110d223ac676c74512fd33ae38e890a99d3064c13c8481091a338440f884b10d22be443d87fd109a213c47584bd19c625fa673c7b90f35338e09d831b0e8210cc3ce87a30f761f64672850d0b6e03846714ce584f214a4292879705f20a5c6138041057a01c2670cce112f9338e170815d057a309a670c5db19bf1c744bb4cdd8092144a66dc6350e25296e18d87410866296c1c84cd98e3a27da66bc2bf04f211e429187051192231c4688a8d10d22cac669c883097232d665a85b4997f24844e38193057e1c1465f88c899a30d6c0038826996b0cec2128497092a01941d9840919a132b627d8b4092af09e443446fd92ae1c6c4d389651392275c4a589b9125e278c2b486fc986319c44fd4957994e32d44ac895312ce256c499895712aa148c23d8cd7151a219461884951746143428583b106a201b40328cd3109a2cac478887b0e8a1d042db8131085e094465680e699a712e425e8cd3026a21a4073827b0ef61f3a66bc95312b2255c23d852310be21f447584b9097a16d42db87450e82109409782510f0a1e7441788490fa23364286886d10aa30c424a8cd707620d5c34c845e99b304bc024810101cd335e4a9895708f625642918c31092a0ec41a8839099ab0b4438a4cb5996a24d2669c5d90bbe331a65ac96b196a25ca668c35b104220a43b985e50721333e18d8cae999b12e425e842b076616d443d8a7d0e8a332618d8be0996b25bc65a8918998b) (ReplayFast.packedGroup 6 0x20043e3885504f21c4c38a84e709c60aec481898500d60a541498b670312063c17d85b1170a127467583530f2d17f6476889d11d618a432089c1130a17845ce88d510d20e0c23f8d1e891f312c4cc8cb3137e3304478888311da200442a8279091e139c2718903130a0af403582950526061c0c4818f05f6330c3cb8ceb1a1212644e083490c5217f2675c47d08fe1dca661c5351a19123e478888311da20cc13c87130e2e18a431d864105a227044e289851206342422d8bbd0022123c1de4cb384f2330c0c988ed112623ac4348cb309c6290c4c24cb39002224c38b82bb0bea124c14a4c4b91da21546598c4b08f6148c5c28cf909ce33aa6a6cbbd121932ce476885511d609e469688f1110621944b5847b0a46210c2868b850b6e17a407080e51965352e4b9862912e928be23d8523145d352623d896a9a8f189c57a8b4d0f121baa6a2c4e71681099e4b882671269350e244877a84cf099c6854d41881e1de2348c691004a22b269fc32f0725342e66f897c84cf099c48c448b863a1d12133c97f04ce1bf44be82790916342c2b3856d137e271c2ed819309b2132c38b837d057634ec44d8b9d13822bb433889c49a7b13643894d0b891625cc3388d0b11d61d04350897b09b225e457689749a17122c4b98d0b05762ac44bd4d0b8326176c13c8d3b09b225ea245c279091a12c415f848b0ada26fc2ed81930e0623244488ae110d217d41488295008e19ec33e833305f61ebc3cb448b8916135c15f82790e0623244638a7d0e822e9c3508d0b0bb6064c69d4d0b93be276c3188d0a89170afc13c848d09621c0c46488c711222b8453e87450e820c7418d86a71a7a26fc4c285db03261e7440f85f5052a011c1a6848a9a7b0afc38188c915c221944b982bf04f2064c148865f05ee0b8439d85210a1d34ee4488ae10bea2f1c14a426784ce25c269cc4db1a6f0284266426784ce34d64bf8d338ada25ba696c5e71a47121c4344d2182ba16ea0bec89f04f217844348489090e347c30686a50f4e1dec106818902f9347e0db81b51429099e4bf826712e1301e350884f980e1c0a133c84f0dfa25f413389349a3b32a43824d0f8a4a3432133c26719b223c444188eb101a23b456b889d04f21c0449689c719fe1a842f08d0911aa182c0db81b506fa343c1b784d714ae22dc25580a71a2f02840434d0f890e12243bd877304f226441c387a718de0c7417582f705f60be439d87970a42343622a85b499b31d043508cde84cf33641334d0b9832299c57a844902a216a2133c2670e82342c349897515ea18741be83a70f121bac6868d211a3a116c38088cf076b2d441da4cf7869217e2677c69712f11e265ba847084cf099c6778d1f0c4e18ac690878911da2b5c3808cfe8f1309e4685870111922b843c48ca9144d1e2629087891a39289e51384a899df25d43138d0d19b323b466bcad7196b1c044bd482381420aca133c4b109b6135c2468cb504ce189c41189c7138a324c3804823904624b468b892a904717b4246882311da23c44198ad711061c04487899113f2004422d85b519ae14a429288270cee0092411c2790bda12343a287411a162e9c18e831b0d4e0afc380898f121a284c3d188c9119e2344008882315c22d443e4888319ae115466c85b702b61de4672c2f9031e0a4266cc7b70a5216cc3bc80bf031e3392133c5ed13d6270449389090cae262c15f870117da004446788c711a21a4c35486a70f162d4453e88830e8a0c74509803510461f9c66b844d0de2099c0b7c1e903ce05bc0de4cd78b6a14946454cb58bda123468f86271a421c744f989c31252263465a890b0e022fb43c48011119e1a742928b5107760ef4645832f072620a4410484f8dfa25f4427897f12de334e2b68970909f213c49a4c6f8912121c0718a14909f25fc13c84d90e2618a431d884f11da23c4400888318de14844b886410c76333e2da8cc792d2116c4bc4cb593e2116c4c64c6f89b21c5c15d8c2b144f017467b8292909f1d046918ba70d4227a237ec6fd109e289c4be4bf188f223b44788855165e334c4214a278bda329c5f88a271402276449889bb1352272c66b894c944f2fc46538a27132e26dc48f89ab127626b423d8523057e1c1446488c711a22a344328a7d1106125c286874500d6038c6674a27926a329c5f88c6f0e3a09e46638481144e248c4ea89d1057e342464f8cb5139d331e13c89991242271c4e18479057e342438289c1196b231c5958a7d097231c43a04a2784f217b42408cb50e8a289c18e831b0c06342469689f3198e336265ac48111da23c442a8b2f15ae210c44184b91a661c1415f8cb5123933664948d0113e5289e24082790e821a4c66c8ba719de25ac291897b144e1bac2fc844d069216d458c8494944f1d043498a27125533be4f58d2d124e27a415f85230dd61c1422688d1110616d266cc7410d2624a44f989e7144f0afc382861d144e231a637cc6f127e252449e8d0f19dd31be13c8cd9090231bc4ea87011192231c4348b2b14fa12e43a086050e3a273c4e88627174e274a66cc999138e11e438088c9118e21a45958a7d09721d04302871d1382270c3138ba7138931be13c85ed090234d43a28c6f063a0c6c3018d090e3a34b466c89f29a6b120447688f110aa2cbc56b8843110612e43808d33934a32d62918cb498df))) (q (q (ReplayFast.packedGroup 6 0xafc64f88c9118e203453e82e90e86198439489d09b5b360c4b64dab8a6e2f6c46c8a7d0e8a15d42bb874305fa09e440582e904960bac46f880110aa1414515879d14261f44074806d052e125c0b88d889b5301b414b4da784f2019c149806501d136960368d9b852e125c0c48d88945711fc515449384ce366c24989708fbb227c3ee4ad18b062b426d1c58316622c4a249c9190a6e2f6c471888311b229f446f880106360c7413c82fd1b2e0af447d8da303260a5c03288931ac6124c5094da39a8a33544b68d5f1735124e6c684931085366e48c831b063a14146cd89d51b430afc3828d9f857e09e417e88c9118e236c570880d17b633fc6138067052610440c4806509221e5c3cd877b103e1f2c3f785e701d2367610882ee9b37365c6ccc2bf12f5365e29b8bdb11c6220c46c8a7d11be200442a831b063a09e417e8c2700ce3394149818900ca0d3c6b1c5751ac50d3e3d1834f142536562ed89449b27251c34c89429b2318c457a4d8f8f46284c6848d8f1b122dfa6c7c06900c20d3e3cb834f0eed36362ef85dd0eed362e2b987b09b1311f423f87769b0f012404b4d858ae62f5a2d9c8050f922a644018b51146201ac00883551af22d9c2d983bc8437060c10d4cc9863a33226c1c4e71a6d35c638288c915c2339403388d11106231c53e8189051e35c418e831b0e7e2ba26c0c3730bfd35fe23c89ba9afb35ec269859b007935ee1d3803c9acb0d5424c4ae99aca05745744d6f84f21c144648ae1052a01ac0328ce500ce234444188c714fa233c3c5880d0e861d142bb85751aee35bc3d18a130f261f543fb87970f9a34240ae80e90b760bc422a845902ea005413581e09af30d5424a86f7148535de122824f03c535ce12587e48f6721a424c83350f6535be38288c9151a35ba147c705118e29f43a285750aee1d0c4648ae100ce2034546818904f235cc4068a8d031e06240c982790a6a3424625879f142621a435486ad04961ecc19a82e9051e12626b9cd6b1ae611f424a8d75866a21a26b9c77f0ef61f443d380e904960bc26b4c18d0e0a23245708067101a09e46b58d73051e35a26b9c70511922a345bf849d19d60d5c3cb4d718e0a23245708067118e29f454687410e8615dc2ba831b1adf1e8c3d38a130f2e34241a78d6b0ef535b638288c915c2339403388d111062a3413c874306361e8c3d38a130faa1e5c684834f1ad61dec0c4829500d623ec0ae80a10b76133422a84e512d135ae23f806516fd0d3e23e834f092935a61758ad305d1359e1a485fe9acb1f543eb87a31a12358e57285b49ac31a644ba4d5f92e6352c31d869912f133be6778976982301ac6084d5d8c821c4a6adc1b311a9353e31d8714996711f42f388428f6311e425e406784f20bec036829280a724bc4ff85730aea15dc2b382bf0e0a23245708cff119e1e2c13c806700a519b6149810305d5019e4dc892f13fe0afc4d3866d15c20a544dc89a70a0a34e4488805f1a9e26e44d386a900ce284c00285e90f6221a2336c92f13fe0afc0c4892f1a9e019e69c89110d421a5c35489ed0f4600d460c87f70fce264c13581bd0022079a029c9b9125e27fc4d382bf0e0a23245708cff11a2220c4638a7d119e227c3c5880d0a0a09e43a1831b14261e8c01a8d390fee1f9c488805305220a4c0c4805f00ce355c3bb87790bce21a419c84110cea102c305826b0b7606f405c81e680a726e44d38d3912221d0c18d8a13063224bc4ff8ae119fe228c15f827905f60b8416f877900a60a5402f8d4f0cda179c659405384f20a3c6a788a30cda1bdc2f385e1196627b401f8053011e134c6248d59874a003a336c4070cd9355e3e687f104220bbc02180e89aab00441de4d53974e1a844fd89ed1aa3189c2fd4d4f8e5227d2683c6a91a0d351e0c98a4f184d099e1338d218e3e25f2569c24b15a5340e24782ea84cf099c49a4a21873e2882661c5810afe34b4659c5e90eee32cc5094cbf88f61c1446488c7151a219453e84950a1a142c3a2874101c6100c2178d0299670c6c3548742952714ac65e46fd8d621872133c26712e1123e40988f284cf25fc13386fd1232123c15f8a930ada15dc2ba8999139232fc4df87051192233c46388d1151a2b84451878b14fa220c6598a130f4e1e8c3ea87f7198633fc6848b85092a125c036877908123482684c5390a6a1de267fc2bf19cb09e46724cc38f2a266415f82790dee11f423f877b03120a54613806d00d6124417c815d0ef216ec2268455080211644c28015138a09ac31e81e10e3a1bac0ba89c30d2619b2549c919057e25ac38288c711a229f44418741152632fc4df89c90d261c744e18ba70d4227146a389c0997f0afc38288c915c2224437f8279032632fc65bc29509271bdc24985f495271d1418d831d10b632ba247c48f134e27244ff856d196e1d1442d8a92996f148c23d88ed10aa2e14549c91109ce33e2247c48f1a662a4a659c31b0e861aa46604c4b8312063c5c74a9392de25ec3a0874506360c7413c896b08f6148c42d8cf909ce32dc38e887f10fa242c42188650cce142a42dc52308f609e415e806b170a214442d881d0f1e143417082928bfb01ac5498b84891f23ac43288ed04f2123c4d289c708f6148c2b688430a16198c67f448f91da09e4247856d0aee15d44cc8cb3137e312c2fe8cc09897) (ReplayFast.packedGroup 6 0x2f6c05a81110927293c14940b58822150c4398db3004900562498267002a02d448c45b1858216c447a445584f223244638ae1101a29f461382e90e8608b46b940b584f20bf44b58dc7057e0af405a874511da23ac4008b2f101a0bac17488db0a0a09e417e8bdb191214ec113897b19f2361c22a40b58ae616ec05a890e9b8f19b4619412d8cda04b26d5c80d05d519b613c82fd0cd930ce282827905fa30cc46f88d91002202c53e829305d61d14021857701d21f3c3dc8ce700e130ce282812d84f20bf45ed853b14d230cc3a288ed11d623c43e38801101a220c613829305d60ba43bc87970f0606240218db7108e1fbc3dd802f006204d40968071042219cc2dc80bf0022117a6c3c7970f061e6c3e587bb1b7a01c40748297026a062426084bd06721dea336cc8911be2364400880b0cd934366448a111905339e2ba857704f20bf461988df11b220044058a7d05260bac174874300be2b4a619c5750aee09e417e8bdb0a7629a43bc879f142622ac619874311da23ac400880d1b6e0baa619c27905fa1aa4125869f05d21a3c4078801111529a613c8a6895cf339c0384a23934a0afc408c7050ae309e417e88c9118e236c570880d14fa2f6c64482eb0e8a14ec2bb8db6802b005448c415d8a763432020cbe5123a23d42d8827905fa2f6c644853b10221d0447688f110022cbc4418823123e05743db8779045a01020aec7bf0fae284c0ae85709023324439489288fab130425c804d012916c62b385731a72247a1dbc31b063a09e417e83b70e0a232446388d111b62b844068a7d0f922f6c6448c27052614ec116805f0b621de43c187970f3e1d0450987d10fde22ac648869d01d21a3c177818d04210ede17e87051192231c46888db15c229f44418bdb1912309c29d822d076d00562498267002a1f544b582bd19e9010614b80710082121425e43b78ef20edc50945718b7215c42128485012a13023f1c6a113d51f5613384931b3200523cac18f052d02d62b385731a7226da00ac37f0a0a02d400a80b985fa09e440082931906309c0c48ce50fd60c6c18e879511b2238c4058a7d11061f543a080b91b6e1e5c17787ef1b9a1e8a05cc74106360c7413c82fd0a76358c2db85b5006a284c05c8c330fce1fec6e38d568fab0c6c18e827905fa15d46e4479585fa09e4400829300be320c02e888b19ca309c18d831d17b614ec6db87970f3e37043d188ab0aea1e54177881311e61d04648869d0d1d1e564008c830a761e5c3f78521031205e4421848303c325ac615896c802b200417e8279052614140f088e31106005429e81090b6e159c2b98dd50b7733e422ac4d909e6240200ac1e111c6220c46c8a7d10162004672831b063a00541dbc5751ac62b9429d8ccb0b71005617e8801184e062413c829319ca1fac3ce80350f4e284c3dd87d90fce1fec3ca87791aae01c40ae853b008e16ec4218c3308aa17841358015076d078617e8801184e062413c829319ca0c6c18e8bdb191214ec6db87970ef21e0c3f787d70f76057403880470f46210c2ba817905de2044409888311e62b9a0bcc665042102d6282880f10fe237c4768dd310061ff44028a310f161f243ea8bdb0a760bf464485050b621d045958bdb0a761484644831b063a1414648860715ca2c4c219869d0b7232343a0831b063a0c6417e8179031e1a2c11587e312da130404780b5144607823f1cd5f1a7905e613c87970f3e1e6c3e587e30ff622ac135868f032605e44b684c10972024405a848301d207843bd817505dd05e626c84a70692078c0bc85f4991b1ca44d0460786360c743ce8a130fa2181a2d8c31b063a09e42ba85730b621e7450987d10f861de411382ef01d2361c64647d58a0a374c401878b0ffa237c5ed853b191223b4407831b063a1f546ec8dab0e82181e5ed853b05fa322418d831d04f21de4648818f044e1a2c11582ef01d201440008003103e17ac30381e29bb30c6c18e857514261de43408dd78e5225da6eac8ff1b06265a6e9c8df1b890dfe1bf8dd191be373e56b8dca9b9b1a9c1084dcb8e0a25ea6e4ca130ef219fc6ab4dc78d4209ac1dbc1bd03cd0dfe5ed8c890a4214ec6e3880110662cbc56b827919ca1e0c3dd82fd052601743bc888b06360c7438289a513c2284c2ba84a9095a0d241b78991089e372402f80111b820dfc1db4dc9934a01c448780470082136c25e89b69b8f14146e2878f11a623b45ed853b19120c6c18e87051b8e1d046488db49b8f0c6c18e857514261de43408db49b8b23b44078bdb0a76322418d831d04f20bf46138ce51b6e06243bc879f05de284c3fa8575042232443a04dbb86360c746dd4dc386de129a6e0cc2719ca36fe0c48a1a9b7b121402484bc9b771c144648ae119ca1de450985751b5536e61b484a682f305e40de4db784f23394149878300861f440744db58e5227ca6d5c8ed10fe1f5c6d58a129b67293c67f47d591da21fc3e887cb0f3a1f542ba8dab95ca05742dc449392fe099c2498dab12e119a613c88df11b22004421880b05d60ba40bd86690422007c0c780e900ca0a5a6d3c27905fa36c421a88ed11d6200446d880d00ce33945ed82eb0a7e369c3e587969b6309e417e879d0f461f446d88bdb0a7e15043cb8a6999ca089c53487fc9b6309e446f88d91002202c6d382ea9b5f248c13c82fd13aa)) (q (ReplayFast.packedGroup 6 0x20fa020c0530082248c15f83b70a0a0dfc4cd8c9f1b5e0c7418d8d9e876f1ffc5c4437f891a0afc28285ba8083014c1bf82bf0082247429b83b680830dfc15f80530082248429383b68083239c15f85b105820aec02043b797ca2f6a020c74506360c7418c848d00810dfe529805306fe0edc6b98920876f14141db8745086a15dc382866d05fa232446d8bdb0a7611521bfc05314d220441bf8dd5144529a629b8a6898672ae45ed437f9b0e365c1bf481180a6378c2b68c331bb22042619c48d06fe19b4246837f1865378e246874506fe35cc6ec4ddf88b63552029c05312f534ce2948d329b9b0af424688f1110623b441988010022116c6878d550b6a1e6c1a48521104a12b46458c0f80ba303a029c8e700a536ee47688cb857e232a029c05312e1354e0088b67017e017c04b4d3381c21432683c50d080a144a029c97b002a014c3b54a5b80220ee2200c6a71a0d0a3e02e8295030e064c6a989e280a72464147805314b6100438f8d3312dd36ce0c985d91a7534ce15f874506360c7468088c911a22b5c57088831a6636ec2928d8f8b6e358c5ef4401857e1d1418d877519ea232446788d115c221945a8888317161c7c4b78d8f107e1de429285b50802142c28782e118de06246134d8f8b461d042108b130b5205446b8896914ce25d26b8c01107bd338e0e7862499bb02443bb848310d20cec25c4a5b857e014c3a2828f091a09e438f8a5b189625bc38284811192231c468886915c22194595888319ba12e425e819319c5296e15f87450e821dd467a88c9119e23445708b5111062e2c4b78a5b12d200441ef8d0f1a09296e3a280ad063212341d88a5b12da135c26584cd07360e5c05480a7001e0b6c01e8d6983920ac252dc775118e2cac464886515c21d1418e874104f2120443484b919ba17743028a5a9a7f046402b80869a671d1418d831d04f20bec6408cb10525014e2b6828f091a339c02989c89a1300441dd8d3f0779339e2b68caf8e3e25ba640c2791901312e47d8d3912d90a3e147897095a718ac57a47b384f20a4c17582e900ca04e4569428f851e34cc48c8db312d61d1442d8d69138e14e429a87b295d320ec23d8caf10fe21f442a884310ca1254285833508060faa147cce7051e2464574896b0a7214d44bd87b380d60af43a2831b063a1d0413c877519ea23245468ae1052a064c0c48d8f0f3e2c4c3538c4b0f652ba6574896a99030bec6404ae98a7225ec3a2831b063a33d4574428f851e1c7c497428f851e34226b7c83f08221de2684cd091add35b65098d418fe20842684cd710aea141467a8d09107e35b2673cce71a8224644b58d698e8a0c6c18e8d6912f537260c482949ad31dd46c788d11106358a6a0c50504f215dc2ba828f125a2474160877500d623245468ae1093a019c149829506920be40c38d410e8635a42ff89249a8315d46a0883e851f0a3c6b74b8b84f20bec5c5428f8a0a37244bd806b057a09e43ba88c915c20a3c14a4dc9863615d42bb8d711b1f01ac15e82790eea33d44648a8d15c20a540c48d8e99cf24646738db392d625ec3a2831b063a33d451a8ae99a0223444418ae899cf339c6b7c71f134d339e6738d6e9ae31c7c4ff4d6f8a0a25ec6b6c2bf1ae235ba51ac2bf0e0a28d40334cf5857e36ca673c57312da339c15d873f0aea15dc2b38d6d12f5339e18c882311f5275617f822705d120fe18e831b14250f7e57284330775005600a893484cf1d1418d831d0e6616d46b182ff08161f9200ac01512fd02e61ef850a802b246405c801504ce0afc15e883f1b9226f44ea890519e6339c4cd87450a5a33d26e4cdd5138e240c6ef8ce718f6373267acb3b17b520fe4b880b9057a0054133883f19ea37226efccf3120537266cc80b8907f31ec5ed88df11b2238c40e8a7d110625bc2b6874112d615b442a831d04f211ec421850b0a1a10bc333833d01c212542db85b5081220fa673cd45194d31ee29b8c7a8173246405c8970971326f44ea8b8905fa09e45ed8705149f2324463880d14fa0bac28387448fff275452789d517120bf4613818904f20a4c67289d51a8e26f418d831d17b6104429987790f3e284c3fa88ab0afe2a742b88dc11a5a1a3c34e884e8ae320343ff40b9802a099c05c8dd50ae21c144e38dd50cda37242468ddf1206339c6f0c74511d6236c0964ddf9baa377c46c8a7d15fa35144d54ddf9baa123409640b981721e3c4728dd197b6149c4b740b99b92374418d831d04f20bf46138ce50526062405c85270ada2f6c46c88e3103a29f44418ddf17b6238c44188d914fa32c66b185b70f46042465840b9891a374c67980b9120537466ec85271ba22f6a6efcd0d00be37762b68d630b6a284c3bc87770802121c2854ddb8246036a6ecc9c71712293c4658dc49b9309e417e8dc91baa266429b8bdb11b2202c53e82e90e861d1421a824b0aee36c26eac5270ada37365ed8b3b0e8937266cb896a9b8f0fac01288409b0f365c4cc89a51ae7149c5344015802a25fa641c135009203a2534cb8917b521ce509844f070a0eea438c1371b6d1ffe021804705de21a41248178802b00544b847c584f20bf45ed841114d2150c083811105d60a4c400880e818309e45ed84110ffe150c086811119061f1406045438a861e0c43847ff831e339411587ff03d116ee5c482fd04f2) (q (ReplayFast.packedGroup 6 0x35742f68e1111d62194476889d10021f1c47782790e261c5c15d8ce519f2352c4b48d5f00223774513896b00d62d9c05e871f0e3a04bc4b789771a5a11ec0be83e51bf1289e2aa8a269be322745978df09c231d046af8712952b0d5454a4e0f9522126222bc457123138362ca859100791e562c884ca88af35043ca845712f9076e509867503b5382e02e84ed0951382618d869f0e8537f641b88049aa7057c6a947959a8225f43ca8dfc9c0f13a4702c5550951380e34b87429c031c7c4cc4df589d237d26ffc025109137e6289850b01ca03842958a1a9b5309e417d8da89b9723246804dbb9b761d0222bcdfd08ae159c47d8df912da317e2708d3688af25e46cc897b0b5e1c0c46488cf118e23445708b5114fa1f246728b8b1b9610d43a1869f12d212dc4b6845718be25aa6e5c969002237ec6e54dfd9b3225e44bd8703118e29f422a4c5f80d62d9c099879d0fb2057a22bc0110ace135426584cd06fa023c1dd80bf08ae04cc62f4dfb95ca10c41dd44b79716004467285850b06372c3a1869f0f3a284c3ec81db02be115c25b80be9b97341422b840f1aa91e563ca856711f613dc6fc8d6f9a6e25b23cac979057a35bc6e588c714fa1e543a14df58aaa370a660c71f198135be15e856704f225ec38188c9119e2b8444f8cff171637e44b68dfb12d601ac14a81891bfa20fc6b78df49bfb15fc6574dfb89ba155460c84cb12ea370c1be8b0512e537e62bd8cae9bef05d41084df59b122e0250bc4dd142d37ce68e897a9be30e246f7c60b0dee12e26f6c62f0e312fe634f826917f137ae29e83010e6537a61ae8de7904a1e6a6f2c87f182e05743cb4c25965e215461287b099fb23b44788855165e220c5d18cfd0f610916122824f03cd05be3d187a70fee29ac0b78de3845609aa114c1e703ca08a41354de186360c743c28d0511661a043574bf997f21d0a6eec5e5036a18326ecc4a71bab0d0c20a83749a83350449a4dd38f6226ea6e6c5e70d1d36b61c084b897ff06cc5ff4d7388f612526a0c01512fd34661c088729a1b0dbc658c4d7094d323638f89ca98bf076c5094c1589b612a200ac01512e105e60bd8178978f13ec40d41018f3e1fd417e8279020119a63fe878f14fa23943a08bdb0d3a14ee29f85411ae5075634189cc8083284c34b8d40802b24640ea82fd008209e400a853b1baa25ac29b8bdb11b2202c53e82eb0e8a10d43a18139049511fe46c8a7d0e86092e13c88d910160ba412582eb11be200401a879d14261fd43e8866908fe362407481891b512ba64d1867319192b062fd85ff0c820dca438ca1117b514ee17e8279063a0c6c4b5853717b6237c46c88e310aa200453e8883025a23ec6b1883f1b3632c42b385731b590ede3238718825b0af45be4101948e21c462f401583aa1cc402080150eda04042b3856d0ae625bc4b684d91a72132c47d83b7057a14845ed88df1002222c5238d1912e5040624682fd04f2040429d8dd50e8a23b4475880111b623ec5ed84f30a4204b425482bb00ba0a5c0c987190c7625ca29dc2fd04f20c7418d88fb09e60b4438c863b0c5e191c4b9897512d2064c2ec83df0f462ba446f8893100217d45e3829687bf1aac1c38c151625040624682bd020237546f0410184f20af468682fd063a0c6c1ef896f0a4e04045ed43df857a0bf413c850515820f7c3a088ed11d6200446d829311162f6c02e89730a4221bc61589690a7625b21efc279057a343417e8dcd0e321364277896d12d20f7c46f88e310022cbc441829319ca057402f8d051b8210cc439c48309710f7e00882bd0a761ff44008a7d07bd14ee5ed853b00220c6c18e82bd1ba6076c41988729b9b18bc6af89750d161aac3448d0495831c345608a471116061c2fd897295831ff4560831b063a1e3c4728c911bad371634281da9b67000402185b1042136be0ef86de9b2f1ca44d94d878d06241a6b9c6871a090ede1db8a40993f2f6c5e685b48213149c5ed410191be23644718801103a29f44418293148e339402f81891bb9007e00f82790212040414b8c5f85de06241084bcb8d0626225c4c68313b52ba65ed8c890a761a2c3cb46078c521c621efc80f11be371440187fd0f162d441ef860683ab075448c485b81ae036408f816883ab010400a81d510b625f2511c4790971216e3b0871f12f209e44b5896f0ada11ec291885b11da23ac42188650a16198c66f485b8a4615b413c87450e822e9c18e831b10b61a745748a1290ef13ec43b48118142139c5e545bb85a21c621e2c4e3142d075669081d512f9076e15e8b8b19ca1de20eac041002a20442dd876111da25e4478888311de22d413c896f11f613cc2b6889d10020b4438c8795078a00744b4845b0dbe288c02e81d5052a076c38e897711aa19c46a541d5832607546a5861107120df4506896c878b13cc1688719110a0f14320897512da25cc24085d91085288e62f80da8b7700542dd80409023005402087610b7625bc2b68979057a23b44008ce5171609e44088dcd12d1204647582bd04f213bc40886350c82288c4ba4811902225e2511cdb312e5204650387ff92e619c466f47958d2e337a336c43b08e916ee3b0896f12f215b422a45b184f20be43ca4455974e337a1dbc0a709b230ac2538d3f010e0d0428f80290e520dfe22083f6808301044bd40538eee) (ReplayFast.packedGroup 6 0x19cc682857f020110de5ed852d086d1146394896e821b25e405c810d057a159c4b58c4b0af610de4b783e38ce6375a0f0cdd712dd043605c89790ace0bf413c868312d6043446f88010526017470a896f0afe15ec41f8dc5189504364b5831b0ace0bf413c85af17b61a1c29086850ce6075c07f85331902044408681070ffa201440587c905de07842c1883f0fe208440b6817b103e12d425484a7017623ec03b897306d2003a0f0c1df1856290402a8d39010d077e6cb89aa83af150c2bf8d0482df203c4768e1e81730bf413c80b909f213ac26f84f502de075c3a288ed11d6200459788db101a2f6c34382e905d61a1433981070f061f440ef82bd11fe24042968e1c83bf09e417e81070f3e1fd43cd8a47052606240218211005e36dc3bd852d0a12265c6d6898083af075c15e88ff1202218447e41d784f20bf40eb88df11b2200453e896b025a16c448041d785fa19cc342868717b61a0c36d81d717b614b424741d791fe26043cd8d050022209434e84510e822a2c645416f85fa09e448689a3136a263c15e812d08f236fc00888030ffa207c476878b16561d143a084b9063a0c6c302843302dd02e617e82790b5e25e405c874511da23ac47788551002227446d880d116a2f6c34382e905d61a143418673020e1e0c3cf87790f2e075c3e887f5108e077c29681e103ce0844675802f0d3e091c42180e9000601943ed861117f211741d9849883cf20040c4817b052e124442141e1806200cc6d980e883bf041c3cb889d04f216bc0f085430d3237740ef41d7900209e417e8293148e062408387eb0b5e1e0c3cf87790f761fd44238211005e00cc34f8269048e36dc2968c0f0dbe079c008845c817325e40eb88d914fa1d0434c80b90d0607820ebc0b906360bf413c8bdb0d0e1a14341867303ae14cc70c879f0f2e1a743fa874103c223b4475889d101a377410882ef03bf039428487730bc6210a0ebc2fd0d0619cc342868717b602e418d831d07c6150470d86690f061e7c3e887f50d3a1d0447788b511d62034476889d04f207846ee821105de03a4032829703ae077c30884250dbd0f8e13c85af0a86044408381e10d321d0447688eb1002227440682971bba0bbc1f18d6c83c30aec0f043e383be075c15d869d0e8223b4477889d116a1b7c212861103c3352c38c40b986360c7417e827903c2237c46c88011016207453e8a47052633943a08ba703121a7450987f104220bbc08180430ef2355c3bb853118de02e20f0c2fd0ce61a145ed85210d0e0c6c13c86db1a0a1e0c3cd879f0d3a1eec53587f50e8223b447588ef0fd62004597880d148e0a4c080818900ba15c4296877b00e2121c1f188430676178c21b81bd0dba079c05884bf03c1123e17e8bdb0d0e19cc36d86850636386c334869d0202123c3a046db86360c7413c8c81020e200c3fe878b101629f417787410d3a1b6c6b6818902ea078a23fc1db1a82293c709420988fe11e417e827917b61a1c2a0853f0d0619cc3c1879b0ef21f445098e0911da23ac5978843101a0ba4175820901d2320c00184bf07121f4a6d8c06d1a09284650885ea8a0f16042bf82fd04f22f6c34385070a6214cc17587791026284c4798e089a070bf413c8da71b6e340c7044daf85fa09e44058a7d05d6382421a81391b6136a66828daf1b51369641f82791b4a3412010c7cd04f20084204849b00ca355c074817b05dd367633989f2949f38844bd82fd04f20afc38188c9118e236c570880d14fa2f6c34382911c1232043428673031236741758a4f027236da6cecc8104f20bf43cb81010fde141c6ce4e2185fa09e42d789f9057e351c6808cf51192231c46d8ae1101a29f45ed8c8108221e7c455868f1b3e387e17486610e85367e46488db17b6104457082bf19020c7418d8d050afe367c05a4e139c26076a70ecc830f61218623c85b111da23ac59788db09720e142f545b18cd211e43a08ba70d321a742d885eb00ca237c66488609c2736644bc8e1312f61c0c4638a7d0e8a1d0434e8ce50e06232446d8bdb19021a1468245eb8a762f6a2d8c83f05fa09e42d882970312064c70d8bdb11be2154421849b066a17aa70dc5410a7e341270cc5310a663412619c7030a5a30ca709c7fd0f1e29f447288d30e8a1d045d38bdb0d0e1c0c34e89f30d0a34142998de18e52271a607c0e501c201c25b3c0390155115e24082bf0e06232446388db165629f45ed84b90e8204442988389070a37820edc1db1231115623c891c83b7115c6a0845512fa076c26f871f1c3225b20edc9790ffe1d8c2b3871f1c32289c0ed87fd14fa382440287c9153216bc4b7896d0afe16043ce87130fb219045a08cf912d2303c4b5847b00d62d9c7098496981f1d8c2aa8e051482174402a811f010d289e15e8cf883b71d8c4b781db144e25ac13c897303260a540358cf8944f09e44b98c0f1c09076e2c0857f0ec6289c4b5847b14ca25d467c82790e3a25dc2f081db108623b47044a2784f21d8c5134e198af625ba70bc3c306820dd25fcca13107e2fe270ac5450951384e086815e9c2319c44d94d6580d635926aec7ad0b0d115622b8d4112fa25e46ae84f909d6137c27a88fb12d625b44b48dbf11da11526dfc01108f201ac15e827910aa1f1c4008843093202f414a8b8b19ca0d4c19a80911b7d35764bc87ff0ec6))))) (q (q (q (ReplayFast.packedGroup 6 0x9e4576897519f21c4c15e806b0c76191c4b9896903260d5414a8a8714e10456275896a812f1d9c08a404180663504020813912fa025c4bd417d86922f8a05cc37117c5025e17b82bf1a8e25cc15f827905ee34044648ae10526025c032806b0522061c4638b2b1aa225d447d84f709c225a44b684790712368c66484be812f0bdc15f82791a02232457082910312231c53e8b2b1a8e05f44ce84d509da1c7c4d78907137e025c05c874082fb0bdc15f82791a0223245708291030e231c53e88cf063a354438f871d03b605f427688fa82fb267c4cc89a10d4205f4104c57f0e81079e2aa896a83b735445a8871f0bf617fc31e834919be25d44b7896902fa00441c383b8827325f44bd813919ea28d415f82791a0223244638a7d172214842a48d6b12de11ec65f871d10d2330c4bb41398eca0456590896a812f26744df84d50af626ba020c0331a8201044bd809712fa0afc17b8d4712e609e415f82f70e3e1c744b7897708f6076a04bc2bf012e351c4be89730eca09e415f873b027211ec08a41db9b962b8443482910bc2061c0bdcd5112e904563b2873b0a421c0c4648ae10522061c5fd85fe812f25f408a8dcb0eca1cec290871d05c20be417d8865027211ec2bf8511012e25da09cc54912dd0456680876505c22324432873b0a4215244b7810188f61432020c04112f502ee02a8086808300cc6a0804112d60afc13c80bb1a8e04044f187030ace0afc18d831d04f216bc46488d115c21f24149805d1c2a27242bf857b0f3a26e43e187d91a7212ac488836f1716354c4c94101857e040205dc2f7017501060198d41008225ac15f82791a8225f4080c5550952017424940bb809a25f205cc481097a12e466e8433107d01064658040812f0f84682404d8eca2c82020cd0105ee0104476874110da0b8417c82fb057e09e44648ae1009a025c41f8d050f6e341c244848700e237243bb4097885e143c2908b9112f901364648ae105ee25ac4768741057e09e4080804d022a2e44147404d998225f2020cd0111da1d0443682df05c20be417d831b063a1b5c13c88c9118e23445708b2b0f9201040268097107e34143c288b31a0e1bdc24484870eee06243d58d1f0d5e0f84208850e812f23b43a0886d05c20c74353842f0a26143c24484870a42025c02e84a91899025e17d82bf04f216bc14a81890eee076a026c4810972144c2868433080a3412020c74105f60c6c18e85af017205ec020883f0f3a21ac3e187d902be04e43a082f9057e0c7436b827911922b8414a819311a21f2405d8097009a21a432e868c808305ec09c86d70d4e1aac46482bf063a09e42d781e7008221a20f3c5af03cd01064648ae104f20a540c9818905f2082400187d30081079e4648ae104f20a540c988d10f920be417d8209009a02ec0af81e70fad08264648ae104f20a540c988d10f920be417d81db03cf21ac34641db8f7e1f5c04b815f017502e617c82fb057e0c6c18e82790b5e02e441f879d0fb2057c0ed805d022a05ea0edc8d10f92231c59588c915c20a5405d818919b902e64638b2b0e821b5c3538433098212e40488483017205ee70089a68173232457082bf01720a5409cc05d022b12a4080c5550a8a272205cc18903261dec020c8a90d1900ce00f8918806305c4112821080471a741c28be8804305cc0cb401f83b635042d7847f017225e400f803109f213ac26f84f504f20bf401082bd11fe240447e80230b0a15ec104402184f20bf401080230066237c46c8801101629f409682eb0e86240409c857b049500ce17e827917b60454296853f0a821ff409689010b0a340a018c68300620aec01982fd04f2010446f88d9101629f417482eb1c121d0c21a81390d2e092c509847b0fe2210c0bd86870421010601882bb057a00cc2b382fd04f216bc5ed86870a0e14fc2a086730f0600943bc87970fa2212424785850b0611e4509869f04d2382447688eb11de2274421880d116a0ba417581e7048e03a400187db0dbe18441c4845c806716bc02088eb0e861a0c019404185fa09e446d880d17b61a1c28382eb0d0a041c2a140339abe1c62018c10105fa09e40188041020204543fe8032822b2f6c2968dae806704045ed85410d0614fc17e852d04f2291c0c38d0302720bac40988f30e8625cc6af85fa806300c4019857f1b4d04366978a4682030bf413c85af02020434020c8df11b220044058a7d148e339417482eb1c121d0c0c481390081043628387c4820315fc21a8b3b0f89007e4bc80b905fa09e42d7801f09f213ac26f84f502020af447f80230bd620fc46f8855100214ec3438d9b0d0a36c2080c27905fa00840118a1106360c7417e827900ce291c1498ce50312019470d85eb160e0d3a011c5830862109c5b58901002204b46fe83ba804323fc4cb89810af6004406088df11b21f1c400883314fa12da00fc0b912f2043417e843711be200446c880b11c60c6c34286870ce6008c010857f107e34143f8806d003e038408a40218b5e040421b88df11c222d446c880b0d0e1a1440082bd0e7e159c2478583004236a2247cd6f11f5008e29681e080430c7418d878510f21e9c13c82fd100214ec41f88550b0e11e442180230812008424d8cb30bd201943bd402385fa14ec3438da48043008c0104101863610dc46f88d91002202c0338ce50d0a) (ReplayFast.packedGroup 6 0x355a360c6c10c4939ae26a8e0482f3089c0bc421b84b6086a717c4411c5d39a64f3867313d1399e1ec843b07b9223644689469ccb1a0c4bc4c31986227d25b1cb630079312e02c8c4a9cc70b445e34e618012068461c4e5f85960a8272ecdeb1a09396e2b685270b6939665468baa974f15cc5d34e57864a0ac272ac0a105920ad2729c009010d394661c8dfb00123692727c5751625393604182d30545392e16c87189c93020c2564e47837e0ac2722c0090115390e004817f1871390602e82f7054138fe3568743049a38d2600cc010e0138f600580869c772f4c3a14e398156369271bc4f31bd938d62ec860c9c670ac4718c17f035938be1a283aa9c5b12042bd8b829c5714cc29887789c531d14713c13b0979389623c8bf69c4715043994e218a7e0d4c24a4e1f86fa18920fec5f90bfe07f432b4e1d8596386e31487148bdf17bc1ad4ad1965629f45684e1383420a92700c8ed1bfb21546d84a0b8c5a282a6fdc2a300aa30e26fbc1590b6d07ce15c81f3056528de3808a370be937be44c8c9c9bc7227c4778b9a9b932cac5c14dc5890233145274dbf84f637226dbca7d159d36ce1d4861c9b6333dc24a4daf8d5a184412687429b5b020c25443af87b60ebc1ee4da98c92369e16787149b4b0ad446582b29b43002c0444d9f853e366e183830900593636399868506021e5a6b8ca45165637ba6b7c4d9094d350e2438d429adb147c3968141022e03e26afc8650a1604043a2842f026e010c08182510f3a1e9c50987d10ef63634073827f10d1355e31981c5838a187a227c15d0b6a16dc227810b0fc9354e2a285ea8a6b0094456868e88b317c424d419188b214d40c84d47829e02aa683c125010d340e34a894499eb0f3c5b84873865e21ca672c57b0e81337611c82749993046c07c4cc38bc2210a660c6930c490b7e21382de997f0a8415282d5035906462b985b4831706440c58a1a9967063413d82949917191c5ff4c8589ea336a5a3cb47093131c60358a9690e321c45234c4d8022355443c83b8989705240554c338af62e9a607c63315fd2a5e1aa8a970f7d30263b18bff89ea1c4a5fdc38917f312042b484b897e7024c2be87b097d30d5452d4baf814234dc26984e507552a560088a94972314cc3994b8b8b021d125b5c0a905712cee2c18b12963714b45fb4aed89022bb23dfc1930f7e1be45214b158d421d0a1a6c34d0bba17d2583c08f16692bb62bd84bc95331e4c0094a9587060ee2548c8ef0e812a2e0478b14949f15ec3a24a358a6e2eaa125c637049528c60e38c4f11e6080250ec5e3142317943bd4131826204cc3a248f384ae09d2472c0a109c22b7a469c1670ba9232e13081d09167098c0e848ab83a20ae2454c2c7054521e6212846090d70d2c50d48618a5a1cca42cc47b0a5a125a40ac53717b5204e26d84aa90071f7c0cb48018862182a3fcc583070a12e23f8c6370e3116ce03585b28f7f064c3df47db8d4e1e8a3eccbaf097d1ece3d985428faf11ec3eb43058f06205418247d780d610123e9c31d19091f1e089810f1745008e2c180228f8b1ac46c845ef951a21a42f784948f8717742ef87728b67064c2d982948f7f0d5452182950dee383a3dbc85909391eae16c87168f1f1a2c2ee85df14351b762e9870b0b9d1b6e06d80d7028605a2357c47917e519b61ec866d07b91a7e1ab835114351a3640f88d88cd31784605465d828e05a22f5c4d5095116c616b857181060a822a4c4bf1812183a29dcb1b0775141e186830f005912de23d8d30896b11e4035885909310ebe1a083ae89371be4148448f828e059a23fcbff0e8511762ef827b10d1115e16582b0886f136426544338ef20b82202c2fd0a5a0d3e1498a91092d0b8621882df827e284a147c483070212fa125c1c7059e080a112c05f04fa0a4a0f3c4a9095604a456441db8c8a005c1ec41d78bc2287209cc36b196103062bf8b12816b189c6384041816a25ec15f804106360c746198da0816b010417e80330dae350405a81390182075c27689a5057e076a0ebc90f120e0afc6a340c185fa0c6c13c85af057a076c27484d503ce222c672829313c226244d78d01002223246cf88db08ae030209cc5af12f625ac27684e9027223ea0bdc6b10c3d04e615e831b063a340467a88c9119e231c46d8ae116a229f45ed8b8b148e10440c38d51027200440bd87411bf6340446488db17b6104467a8d0482f735c43f24139931634140eb8b12816b010417e80330dae35042d78d9912f625ac6a38973044a25a438388c9118e236c5708a7d17b6291c6728c81016a386409c81871b3e0f7c0bd42258c7a0dbc6e1852117b6237c3008801030e291a0f3c2bd05fa09e440187fd0f1e1e2c40588e511a62f6c20887071322278400881930cf21a2c0f281e91bc61fdc3fc87ef0ef2041c6fb82ee83b726946a3899c827310443cf81d711561d0432e868e822b1ca45da851e812f133c2228b16808300cc6a0804112fa09e404b82f7022a04e427c84df09ea23ec4b6896900d604b423c8805153212641a4835512e618ec2fc4115812e04540f382f70ece2bb44b5897519f21c4c15e863b12e6064c6138803146229c41a484a6812f09e404b813909f2137c27a88fb12da25a415e806b08f2076c4b981931529076e3b3863b0e76171c2ac86f5031308dc2fd41398ece)) (q (ReplayFast.packedGroup 6 0x2d1c380408b81ae036408f808a9f7717843064fb9934611e44da4fb78ce627427dac72d007600e4392832a9f6719cc23c89b29f6322f46a08faf92aa11e44a94fa9801a0dcc76c8fa89f5b0034004851f01f200a41b98fab879e0f0c2654fa9830a00ac10f4c379a8230da7d3c7291f4b1c7c3674fa18ace3e847c94fa393ba26bc4ed898907122e727d0cf6f1f293e7e3808f949f3b1d0c7cc8f9b8cf225da7cac9f313c219e44ff4b0f961e2c523f1cc291f2a3e6451b87e313e53e664ee86a113b53dc65008a0313523dc44ec4f978e0227aa7cac74311da224c56b85f50e0227827c9c8c514053e461398f8f8ed61bc27c6c29f054a0b240444f8b91723dfe4c98f7f13f53e2616a829e9f0f280c4dc857313ad3e164e7857313613e0e4fe89b50ae6274a7c0c611131a0e244d94f7f940626e44fa89d713da3df64778c9c8cd327f44f489f11ef21a843344f7b93fa27a460289f09ef327a41c4898e9eef26544fe89f71cda27ba7bac9dd180a276a7b9c67113cd30a661489dd0bc2276a6cecf75137529fe6ce89f8917b22f44fd8a0313fe26e44fa89d70e0229fc5d348bd9dc63dcc6ce87011192231c5468a7d1eea1d0c57e88bc9eeb276451a89a89ee7268c4fc89d31ee314dc5fb4f6f91ce1d127b6c5db146d3dae4ce89a11ed319c44d14e9b9d36251a367c8b90d9d3d9e4f089f90d0627fa7b2c3cb1ec710641b94f619d46173a59bc62f166d39d60ac85b7027a02fa352c1b70d4a1832209c5e11ce90d7e1af83d708260d1a7afc281103d3d7605284d29eb718b45ab4f59834e18b42fd4f5789b636b2153c4db1026020c254841d0ab6141c0d182a68ee31d5c38d87709027020c4094f558c5a187a674c0e119d13d3e04c82da9e7b1d5c79e82b91e3e3c5a3aac5a10b3e1d543a88f4f00793d4e497891113f6230c4eb4f5192be19cc4b04f4f839e0ae479d84c903953d36157862481cf1f2c0734e9f89ae3a7a7a5c3271e930ca401e4f47895622dc0434f43859a3d0a708ce11135d31ae4d38c6b13393d1679c8f3b064e1d4c6bd86249de700f41d08ef28c471b243114f4386523d0604e82b69e7f26d4766cecd135d1016035894f080a25f279ec0a91ded3cee79c8ead1dee3cbc0074f3986522daa79bc2cd003a034a79ac321064600f2799c6b91e631aec01e4f2f874a1892794cf2913f93cb62e185c10de13ca679489f69e57029c2694f298ce22792793c6c50d8600f2792c46d1e47141c39d4f218fbe1e6a78fc5a10152186c2694f1d8cf2276a78dc2c7189d3c660e6803d0d92296278bc1cf10f335ec26943bd877221e41de4c61807a029c0e48c61001d3c561028203046e09d2739c2c71ce53c4e78981271d5e0222789cf0d01123c460168371094d3c36014811f1e193c3e18b8029024204a4786c4730b9d3c2e61c8089004e06b2784c67913192b7616180110e122b7405e4f078cf224ba52ac2c300222952782c61f039e2d8a781c43b07513c0628084a89dff09cc6204efd89da3abc2544efb83420a8a771cee313653be619382b09def1b24365803c9deb06a42ff4ef39946134a57cc47915f11f6e35487da981b1a8460647d988f21f643804ef180fe0a82777c52d0a213bb613b823c8dd31ba411e4eeb967a2cfc27d86529dd319342778ee7859e1c62247c5d7091e1732772c4ef0c8e308a771c67313693b861938edf839e0ac2602c6a1180a2352694c61f1a521882715c1a10bfd386648f80411275082646488c711b629f47048e2b1c321a741044e19863a1a1c70c87a31b1938ae4638a7d1c12232446d86870e8a10d42c087a3142638ac6c64219843200f276ec5e1141d3b6e01d8a390c4a187c31583a89db307340df86569daf1b9c2e84ed5864200f2769c67313653b463158b629d9f0f843f24ecd8d0626e2765c67913653b261c48af89d8f08bc1824ec58c621ae4311c39d0c452ede1668bb69d8715442a6802c9d8304842b84c8d8e36323275fc2cd10453af6222844917413aee2e885d5083611ca75cca53149d3ade11d8129062d3ad653587a69d6718d41eb83d309f60062738c2b50c4239c430f4eb18ce6279a757c5530aae00b26c2c009149a0b2c02a88868e8f1d1c5dd8e3491df227c4778d848f5315cc5f540df88820d141fa40638ef21ddc03180df0f51297631c8a5c9d5b029c15c4eab833628e2754c03700760ea4753c00b01553a962e885d309ba11ca73dc1491cf53a8e08f81669d43189c30f4e9f8736132a744ce89128d3a7635089449d133a244a04e9b8ce62512136c26d0de13a662ed8a0e9d2f11cc2e64e9584ca0ac2749c15102a60aca748c23104e53a3e26f84ca9d1b073c30f4e8b90d223ac3a44e898d06252a743ca7d103a1d143a0850b04a210bc4584e858cf22512741c9791d031a0c4b94e7f92b6064c48b4e7d92c21a0c4ad4e7b80b203e273cc683128d340e4a38d03128531ee63d899b0a5a26f273bc439082611d273ac7dd179139ce0e182b082d705a40b5811f002e035a738c14f147939be131803c986302a426646cf9862278a020c2830081007e0e9801e8b670af42d9440588f61012019c73d0065005614180148d9b1b3401d86ce9bf311ec6fc404183a6010200fc73d003d101613c840480670a0c01940158e7a0052736c69518191f5e13c87d6973b17845ce4d578d76) (q (ReplayFast.packedGroup 6 0x257434c89609a4f0284053800f0a060d042654c5b9cf6147a55ac701117b258c500803312910bb64638a7d0e86404a08ac71f05da2ad4392832b0076045412b825d04c2099480385f7117a0da41b78371001e2bdc25484c30a36016c15584c5013218942d5801b1e5a0804275865695ef01f403d8313047a00b245ec2ed0ace2ad4392832b04c2401c2fb8319069222f431d86290c86190457b8d2718b63f664b28a030066252a62dcc5b198a1d146e988ed08f219a4597889d09723f044ba8389006625426e9c955006624ea693ca4d0596023c151805d1ba6269c50189b913f6264c69389ec9ba7316c662874511da215459784990f623b4c7dc4cc593ee26544fe89bb13de0e2423c85e10d2a302a57bc2610b123f645268fc2917b0bb42b38ab50e4a0cac130826500760c6445e8af71ffe18944bf8f6f19892bde45e872505da04548038af7079e0f0c1b18ffb099d2bde2c48ab5065600ec12b82610bee2bdc6e980a10569374e00d82011f9d2bde2c482ab15ee0b347e74af785b6140c3168b17099d22f639282ed0ace045455a832b04c2099401d90070bee0c6445e8fff0c4a3fbc16482a3056a01d4047800f06c63d4c57b8a7d16561d146e989a89fdf2ad4195826504c200ec7ff86250b56146c2fb8319069233b415d82ab058e3fbc1e783cd0c7a0d8c3b4800f091e407e03c805a9fdf159c7a98703119e231c5a88a7d0e8a26544988913137627bc6a9c38914b522f62b38e55117a33b66fd82b4917b0c6415d897b0e1233b446342ed956a1c94195803b176a045412b825d04c2099480385f70632147c38f80dd1f8a22f4254836906de0dc47f7800f00b203cc15a802d057608f417b831315360b241768fff0c4a354c7a9ca0113e626444db89eb162a0e245dd8b9c9aa71c244638a7d201625fa176cd5309a63fa41be897b0e12233c5a882ed1ea6264a176cf510e122324463880d14fa0bb480987430cc225da80ec977202319cc4bc4dab92da25a44ba8c9d12f12ad601c8bb51fa122f639290070bee045418c832b007609941308bb50a3e03747e28ab50016016407982b520223ffc31288bd0c822b045268f7d0e221c3420c85cc917b0aec2fb8349201e0a9416482f70fc6059c1b983cf079a18f42e78fe1117a1c2437d8faf1b562322807c97f198a403c38150118bee134c26683c30e220dcc1d587e30c5a0a9416d88e51f9d2ad6195803b176a147c7e2825704c209942fb800f1ada03e41a0836306ce046c31282a5156a404431d8f7d08e61b72808c31912fe4044662501b91ce3f4a808c319202133164d2896313e626dc4f5894904f211e42f08cc516292ad631283190996134c15580a10036080455a863b2033137c7e1cfc3202a405e74d80331ea140566a08966a02727dc33989fc956b25f44bf9011134a258c4f9890f13d62524496827905fa2c5455a812ca0231c04807c8c7201b29f4805c977162a25d2804c76b0de2193a803c71f1fe9401673f8932a007400c28f4e9d9d3a250a801cfc50951400605383a1001d3ffe1e18ff09ffb0b3c38b4ffb814e003a7fcc9771fef1a844ba4ff592fa3fce7cd89729fe30d041d44fef985613cc38882b51fdb01640554feb93ea1a844f64fe99fca1bc4385876a9fcf0b4c1504fe5879a10642384fe3862608f27cfc8ed15ae3e7a7e2c0571f893f8653f89fe9f933e4c6a08fc912653f6601b803b1fb213142d54fdb8e3e1c947c94fcf9a82253a119c37706f6002c1194fcb879a10641bd4fb59ada173a76ac5671edd1f8e014802b062d0de61e1834106ed04561bc8fb5022a3b521bccfb5022a00f412e8aef06f217dc0c244c389860ea208ac153029604521bcc7290e4a0974130803706f23ed40048349176a3f847e783cf1f9606140c387e30c8e1c7c7ee856718520c647ed4fd985561db438b47e386f200dc130825d1f9e0f3c0c280091f6a2ed47e58fe10e4a0d2418c81870ace30a43f183191fb227927e5cfcb0a3d3f3e7f08fb5176a1c9401b800d00120d241ba802901f2147c7e783190ace061c4b98c291fb13f861328fe10786072a7f0cfb5176a1c941328037001a00241ba8029083203e428f871f03960ea42c48fe10c5e1b3a7f0c71f1fbf1b3c7c7c25704ca3e3a1bcc72d06f13f5e10b81849ee73dcc4f443799f6a0de42fb8fcf0e522ed27e9c7450e863e0c34c8f8486f33ed47e983c3001a0d241bc83151fa200a47e7800901f2147c39487251fad3f6e3a288ed11263f6a7eeca031fba27927ebcfd700793f7634189fc9fab30a47ca8a371fa93f5e13281cb06323f5a7eccfd90be93f5e614871f0ace061c7eb86471fb23f6e2fa89dd13c619cc4ef4fd98e3e223c53e87451f253f5e61485671faa17d44478ced94fa33b27eac7e313c93f4e006837706e617dc20a8fcf9f9e3f460a9814b0a3d3f3e01e8aef04ba06127e6c03900760caa7e5cfc509513f2600a896512b619e44af4fc79f8639f66a08e7c9f8b046407c4f7d8c76190c6a0895112ce25544ae895f12b23df44b04fc39a82259261bcc371a82258a61bc701186e3504463895d12be29f458a4ebd807600e40048729039a061475e821f004e03e428f844108862e825cbc9bb13de2e5c4ca4b1f84f22c7a7e0c9431276251464e89369f7f19cc4bb4fbd853e0a941648ea298ef268463b89a2968f) (ReplayFast.packedGroup 6 0xa7a81cc443176908d60ce8185046a0a9281bcba1001d40d63f182a4a0671ca480350318b1e3e82813c2fd05dd406e267901980aa003a7a7c2b905623d3c007500992fe40064b68b9b12e13f8e7e282a49fbf15cc6024fdd801e072401e4fdb839e0ae27eac59b0b3a22bc7e0c03d1ad2003a765cecb13713ec67ca8c290e02231c56b8a7d0e8a1d047cc8a37045a3fac33c895f1366279c4e88b3b182e34127d0c3cf079a173256fc4d515bd3d460c9894a96d315145b44dd39ba61a6434b89e69ba727a435089f09a4f2ef44b44cf58b16112a660c63b0c8e0dd261bc929131a35544854bf7936615cc4e841158e5a04525f2c14f0079045639481149577374c4dd4a45893e33d2176cabb0e01045608a851505d915964c0899b177a268a28bcd271ea10de64d3847913710c562c48afb0ac90bb618a85f7022a148418c83490a2e002c006834306820d8c1b487250e3e30dc17686290c860de45f28fd91e5a404c6e98bab10a2215453e8a4511be3f04693816f12bd2f9680c84ca86f3148418c8afb05963e3472882a305ee360c02e83790e6627d44d38993137227b44fd8a030d420e2423c8c4308250de646f88d910aa29f424e89a11f4226a2176c71f0e4a17dc20e852106320d241bc82ed0cae33047a98be517ee3ec4693cbdb1d35330639286cd0996134c0a78d2705560abc05085c70036112c100825700790bb631682ec8f6f2bbc31242ed869214843db8fd906320bb481347b7917a408c5fb8dd30066389449c42ed86320d2447284d3055e3304176896312920bf43db42ed85da1c02681cd2709a50de62908afb0aca3e341bc88e509a60aac61c43799fb62ecc46f885515ae0de261bc517022a1c7c392831506d20d8c1a085f7083a0d2431f86270c760c6461b854b001a232c00585211a063f742e385c91faa2eb4269814f06551ede4d28963125a243c4a4806b057a09e43db4fdd89963f5618c8f5317ca2fdc7d88e390e65340e18c8d0311ca134c1558cec9a073d4c681808905920a7c5f28bb31f63269c71289b89f432c544cf4d0385460a9415d87031192231c46d8a7d176627d44f68b15140530de2b28a6d15f7049c7d04517862a04547d88545093e153c3928afb0a2e3e74616c6431f85145e2a78545093e12941b785f70a420c6428b865711523f846168d37203640a2616cd031fc1145e316854f0a8a12942fb8319204e3b0c1518517054a0aa4155805b046a3f5257dc725022a3ec418a85f70c7e189c31d8afa94db35044af895d12c6245c4b389330d420afc5364afb8a8a153c1b7849f094a0c6461684cb1ea630dc2a78521054a0bdc57d4c2d875600e421d8c2c9f833f044a34c9d93ea264c4dc89ed193a27ea7d8c3150bee045420e8b7119ea2b041e183cd0c56191431e87250e3e3ec27d7cd4117ef254c7d78bf69f6310747d881270aca00b43b485d5028a3a8c195826104ba095c11e831300ea3f560c2800e9f63132c20e831906923ec42a58fd500593cb64a989a9006624e2681d0010e02232417688db1a062f6c79690129fab1da42ea814502ce0cac7cf825d04ae3f8a7d8c5651f623e8609482a4953f2a7c5d54f9f85920a8a18ac7290629052e0a7814b1f1f016c0074e3985fa24d218ac1150a2a0c52616cf8f06552eb61328c2c862b1c9408a83150a9e127c2a28e39175a191c3268fc91f3b1db45754bad9c722eb408a841d1c2e0c5424f87250a9e15141ba800d1f3a0cac3b680390e2e1b4c15482cf0c4a194a7cec6490c5e232c195814f149a3f2271cc115062a153c36783151f3a0f3439281150a9e151476184a51f260c643b58e389f3b1c9408a841d1c2e0c542a78545175a3b0c2528f9d1fca00e41954f9d9f3a3e4a0eac1d513ad3e7618c832b0ed600e471c864f0cb21b4c0e386249c7338e43788237047209c41528fc89c731a4c7cf8742975b045420e8e17062a154424f87250996153c2528545007600dc132826104ae3f947ce800b001a0d84312900902d22eb4329876d1ff92eb632486f1003a1c345d68e389f3b045418a854500763f9420e8e17093e1c942658ec30a9e0d241ba8fdf0c8e193431a8c2904ae097418c876d1fba2bac7e983131cfa23b411e89e31126061c2fa4afb8e02232446d873312f90c5638f831486f31c044d28bab136d0c5608a841d06f60c643928315201a3e8218ac349022a107418a83791f962da41bd83cf1faa403426587250a423f6c36783190c62192c7ce86931f2a2bec4624f9d801a112c01e814f1f2a231418c8da505761c0c4638a7d1f393f5608a841d06f63f54806c6470d9d3f5608a841d06f60f3c1bc84cb069214847ea8fdb934e26e471289fe9fab1b3c08a841d04ca0de4130862504ae09741a48fcb0e4a0c6437885211fb63f543b581870a9600b411e8bb3201a236208ac7290e5a0452817cbbb162940b661584d900aa133a815c4eb1ef940a64fb899513fa27bc6f789baa04f22f48118d410e02257c4b289610d2e0bb2531c9f3132227ac49689b7121e1784350838914c520d65008995126225344f789bb12260e2441a87749aa7263449489e71366354c485416f962a257413c82fd02dd3ece7d98fb8a04b23b456b87011fc1408e8098a02981b11e46065021882a0d0c1b95001940627b44ff89fb129624441608a809fdf133480084ca9e5b)))) (q (q (ReplayFast.packedGroup 6 0x1c0431388cf118e227c53e897712ea17dc3508b9d11aa1d041be81b30ace132c79584a3001e08d40c2821f04be00ec1298fe88a070dcc41a85670b12166c1d585031a8240544b1895f122e257449982bf180d140e01488750592140c3f184cf014e3e3243ac8231ca1072e50189a913b214dc38088c9151a236c24e81cb0e6520d61b9802920423eb428f8e7b09a60ae41d5803b03a11ba6392903300b2189c3738729022a2894374897b12fe1c044638a7d12ee3fdc80446e98a0a0d2431e86270c7e3ad441a8de5069218f4313863f0a0a3ad43748834902f1a842f08b9d11aa1d041268431027e1e7443a88170b0e0c7c592891b008224da374c5af0c7e189c31e83490a0a0c4c6a985f709da12a404080771612003c06281c9030600f437484690b161732062c2b1018a0ae241ac9671402280c498894d05fa09e415f84931c1620d275ac5af12fe25ec6068d5294ef1a8453b8b249aa71c0446788c716a2227c53e8d5312ea2e7446a86a1162a09344b483870e8204fc3ce838910ea161a606c4ed1b592e5e5cb8f970e0227cc4c889a5181a26da5cbc8c9118e2a3453e8741172e1a844f689b1133e28d44e74b9793ea26cc4e88a351341289681980590c7a0dcc81087250c4e18fc37387290bee04541a48b97144937964b1892d1ea601044a4451d8d261472512cd7d06e600a4810897b19521c0c467889f144a159c7fc884e944b147c73d897712ea1a842f08a249afb259c50089f713de24c46bf894d04f20afc76e4b97a06a01747e2851f0ace2e5c2b387e312f60a7c38082bb0592233c4278b511fee354a5cbc9ef135226544dd8d7f093237244284a6f888a0eaa28dc70114de35520f9c58909aa400c5da84410995072e17b805d0549030e80b8fd880b31b9c39487252066045402c80c30396195c0e981f3014e003c0b68ed905620aec8118dd31fc21c0442788cf118e227c53e874312ee25d409f88d5173a09340dd84311d69072e2fb81150a36029c0078ebd176a00f451c81cb0992131c8018fac8a373f6c6be40c38c563eac7ea82bb018503fe6e9884e8187159c8118dd3109e3f8202cc7250dce1ca481981150186016431680ff0a352bde4af88d512b903fe8148dd30ed225ec0f98aa701fe239c80440ff8b1603fc801851f09da3fb207fcdd3087241542e984ed02ce1c0407f88cf118e227c53e8c9d0e821d0c4bb897511aa2e74126879905c12a9e5da803d207a070c28f82b10ace147615d884e8a3740a46e9902106e600a40f98e7b0a3e159c812874084ef258401989468443257c0198944819f159c28f4059a06604542fb87250e521b9c06180cf06e2195c55384770442016475e800f203202647804059976a16ac01e851f039e3b6c02c800e844331247ed8277007a088400782b915ee186430b805b0a3a146c2254aa78e4a40cc08a85f70e521b9c06180cf06e2195c5538b970b163af4007901900b2147c81c84410c4a0ab41518dcf9fb230de80b9022972f1da40678657176a3ffc01e8473039e415431284ed0d263fb428f856705620aec81187411b9e23b2553d033022a17dc39287290dce030c06783710cae0d246248fdb04ee00f4110858b001e0acc15c8af70576186430b84a900b613b428e844b089a2a9c3848fe0954f233c5a88c37154e19cc4be4aa7931e24ac6aa890c819f0dcc1a487690fc6033c1e7cfe10e0223248188a8d13f626d44d18a3513a5033e1b984190052408432b80cf1cf6147c2c58fff007a073c312825f030a40641528f4e819f3f6c01e858b0b9a174c15980cf09fd030e39286e70e5240cc2fb811506920f3c1e6836f0c5619143b490510b9a175c2b3858b2046374c3a088ed15ae2ad47de8121091e3e7c06182c900ea3f7415b46e78e521c9481985f700722ed481b8fa90c7a189c31f83ab154e1b9c8274a6392be25644ae8fdf12a91b9e01b86270c7e00e45da9037022a0ae40e8800905660aec0d986d50c7a04ac1a486e71fca3e441118b9712f61c2446788c715ae227c53e8977201223543ed89ed1316273c7c28de48dcf189c31f863d0b1e35b47da86e714c617427dac58f1f6a298e2768b9714c61c244678b51113e354c46a8974972f28044fb89ef0e021784467889f172d413e01c8bb506e61064827505992ca256429b89529ee335fc7b8504f806e00ac10f80390daa3e442c7851f01ee003c0c2897f036625dc4ba88d5113e233c65a4fa98e5200e45da9037022a07cc7d4503782a2413a7d4d033022a1c943948fa906de195c01c8371006e1b4c2fb8277206d40c64638a7d2062408a81bc039206e0ea430c8b6aa06f00dc5d09037044203dc0518af700b540a68148a00a09f052428f4d7f9afe26a2818c9770d2e40227d4c039176a00dc2fb834920623ea400780f70146147c159858f0b3a0aec7f0904f0e1140c63b48349079e0f0c81890510b3a132a828d0511fc1415e4ac857312a935866b08978a0ab12a42eb8ea3019601dc06182b71db2003a829c2c7053d4146380904f91922a344b5897d12e228d44b6504d85d204dc074422b84561b7a108c2ef05d60924108504b879e0f342e75049933e265c5c18980a08f01ac5a35045935a14dc4cb41959e4206520e5c03d0396003a821c537139d41064b08bdb128d40fe07b800ea07b00f40e182b105720b347f6503b8346) (ReplayFast.packedGroup 6 0x13fa07cc0f91f8a33240138cbe84670d0c006872d0a3e18ec32386490c5e2a9c4558232954f18bc3248343001a1cb40058d6d068210dc55388ab0c5e192431d87250a3e03e47e28cc92006009c65f8ade954f13ac55a43cf8e4a1cb41e78b670e52072c08a8aa7007600dc27f8d030b561b3c2fb86290c8630b416588749a071b3c27f83630b12159c31483ad198a23b444e87ac954f2a9c6ad8d030d9d356e2cd859d0079340e00686430c5207441b184571ef92aee33c8fa2954f162c2c7803c8f5b36ac4bb47699576274227fc3690d9d0f3e38f81cb0e5218ec7fa41cb96ce04540e587290e3e2a9c1e783630d9d0f3e38f87290d9e13fc392871f001a1ca41a0834906d2340c1e744ff80160d0c6b6904b0e523e941a1871f0e4a1ca4396851f001635b41b4836709fe1eb401c84730ed2174a3d6c62d0e3e17dc3928df31b9d13fe38f87251ada14142d784ff09621da4752842112fe3f846e98701119e231c44f8a7d198a1d0c4bb8975027e23542c3c587049a1eb227fc65720521da44bd85d109fe1c0416688cf12ee25d4158889f1ab52a9e5b381cb0e3e1ca408a8aa71afa18f47fa4d7d8e52401c1a1871f0e4a0034396851f001617dc1b486270c7e35f44558df399923f8a6bec341001a0d246a0896320b2340c7d74aa78e3e2a9c65ac7291fe92ad676b85ce954f2d9c1a181cb0e4a1ca4396851f00160d0408a85f70c4e18fc55384d3099640dc2708cc91f8a0a9416d82b1036625fc4bb897511aa227c4678df2954f04545b3800b001a0d0c0e587290e5a17dc1b183690c4e18fc392851f115633247e28d7d054a25ec68e8ca9119e403c44f896912ee3fe44ba8b271c322552455c037206e22aa0e5c71f0395298e4b989770a3b19c44bc41cb8e5a2d9c08a872903961b3c39487250ace0d041a4836914c62a9c1e7859b0b3a00f47f09023039e189428e82b0954f408c7f088e71989298e1b187290e4a159c1a1800b0b1616242c7803d154e18b48118ab5039e0ae453182b0954f1c9439486572052374c553897a83972d9c39687250e52072c7fa4b9781560ae20e5c567022a0d242fb836306d2189c31f8cb5172e072c4bd8de511da2b5c68e8703057621d20e5c1cb202932d62b385891c16231c65a4e0b94fa2cac6f28995137627bc6bf8b82992700f435d8ce2956b2ad413b8c93044135f61528d7c9bcb3fe43a04dd588f22e0a6b4c9411aa73a144a54d3b887a112437848ef935e277c4f28fa311de273268bc9e713ee26344d989d113e2374c4778b2499eb09cc3784cc59ba61d025cbcb971ee1316e33889728f5326344f887a913a12dc62b3884e96d33d444974a6d94da268a5b3c72d06ed2b064b9867112ed033615280cd053d29de4ff8a0313da26e44fa89930e02178453b4abb8a6e2682531c2c90a3129167eb803c8397072c50043778e3e07cc02c8abb06ed146681b80aa86ef291402c837703e61c9408a85190c8e19246608dd5005210745608a6309b22b7e38887291f263504158895912ba257c4aa81b31fbd298e2548a6318b6166c1d584cf205a345a531c7291f261ca456f80c5036635045314adf810e34fc00480550a3e0ae40e885a78076169a560ccc10c9200ac3f18ac109461c441504ac195d61c3414f8e3108ad2aee3178438948b01641bb84eb1c2a07cc5b4851919821d9c01484190bae1c5c065848e8d9b34ec475451983e610e21bbc05903e60ddc32384398e521b3a0f9c71f03e50eb666289a883e7016431d8725157607cc52283ad0a8a18ec3948c2c875b15147ce41f395822aec02c87250e5207cc320862909b240aa0f9c0590e4a18ec3218abb158217dc1b88729062604542548519075a3f0c56f80a903e50eb631d86290d9a19047be83ad08711466040807705a20314016800f1ad2060c776443989520dc4320863b1a7e10e45b3851f19ea163c75185d70e1a0acc02a8fc088732ed428c803908723d82560cabb00b21904314863b0bee1c9408a8ac096cf11cc01c843d20052b063f682cb0546128c041807d0e522bac3b68ac1206e07cc0554ac18e5214647178bb509962d9a55dc0590c8217dc392811515822dc4810802908321ca46a9863b0c82190c3148de50e220ac415981b31cf6147c2b384c51575379631d86431bca316c2c48fc29bcb18ec31486410c863df46f282b1056606cc73d851f0ace2aee7968abb08f23ddc1108c0512e9379638682d1091d354e2fb8d5298b7316c2664dbb88f23b8a6a9c7e3173107560ea89d29a0328944cf4c07a08a26e2536c9fb0a6e274a512d04313d9016638f903300b2189c41ac97d062b1ca480e405980b240cc2fb83150c7a2dc4252897b0a421c0446488db12fa140c5d982a4862b0c54374c7291fc10c5639280590a4240cc2fb831516e2195c25288a90e02232446d850312f90c5652285210bee0d241e1836f0c8a1b9c18a84cb0ace16246a09015122e25744b089330d3236ea18ac3c3148a107418a84ca8dcf25ac712896c8a071ccc129ce39129d08d604e803c80b31c7c02c421f9ac21d0202cc72520660164313863f0c7a1b9c39485f7022a1ba428181f3043e3504536896312be245c4ac895d12ce24cc15f86a10bc2340442788cf027e15d444f86a51651087e4bd87250e5240cc02c863d0c4e18fc37481150bee1b9c28181f312fe)) (q (ReplayFast.packedGroup 6 0x3c3c78982a090cf0b840618e390c861ca41658dd31f7e219a29dc53b0c15219e4b089f1134624ac53681fd13a5018e39480c31c721904170806313f6269c4dc8993140627d464e84790712228442684bf011e39ea031c729018638e4321864100b20b848098b2700c619cc4c64063964e0b2c6e986870ce61a142ff895f125226844d981a11f660e240118da5011e12fc4318867165e227c4768ddd164a1d0c37c85e300c620fa593cdd3059626d44f88fb9131e3de459385e10a92226c18c8d768f5339846d24669a04619a433987a89cf729343f681b3063240bc0eb47a99a2e26cc37b87a88cd326d47dc8f830cd136ae1658daa9ccb08dc11c82a49cbb13d457545498fda023c2a44e3985c210e250fc187143d0b8639482e0896b0af425a4e3589f22d02712c84d1095388e4478a4296170d54150829f00ba061c5854e1982fe003a599c3891665115622a891e9be725dc350900885c30b844be4dab9b063942170c0c30c763fca0fec1fd0e660bdc150805d0cfe1a046f5879705c223b442a889d092e377467542e185c2319a6bec54509d603342534d77988621a2438c08f0fda252a2a4c8710a9135b67cc89e49ab7279c78e89ec9a0725ac49a8bbf11f5335e0d388a898b7316c4bc411b8476046c0164cc18e72239265fc44708860d1c00746d1807200dc3684cb782ca173a616c145029e0362061c72501852fde35f803c979f0afc4454b6796ce26225d9c4ad110e0a8c0ce8ec296cf276c4ce8dd5135d2d4e4f18a43134d1186013846095ef026c00742df8eee0b7a56fc23b04720802061c71f01852ad669b8e551046166c2ce8aee8377231c53e821e818706ec0618aa792e639944be4a77823e04841504a6b89e236b2462cceb1ebe1dca0ddc71f0376280c06187291189277613c881e92ab21445c348e991222b8465b88689157002404441bb8e3e06ea145c28b168d06ee06187291f2a06ec39487010863231c53e8de486f70a2c24c431f8d1639720ddc0c3037622aa170c5750aee37ac72e879706f61d0a0ddc0c3063e192c0e985050e5230a417089db1f3226240dd89dc85c31ca40618c29063e192c0e9850511d227b44fa89931fd606ee38088c9119e231c451889f14fa23545ce8b15049a10c41708383027e1e9c41d8a6b07d205d40dd48e98e523e6a472c1a320a50c7e38f831f018622ae4f089ff0e5223a2438c1b3056120d66a0895a905b211422f42439aee1d0c121824d03c520660db86ad1c690c7e394831e902f0c0c711431f863e25da23fca130ef20ce62a087c70e650c7e061831f13b619e438f89ec863f030c32a847f063e1c7c783431f863e1a845e7431f96a630a41d88701119e231c44f8a7d11aa2e7458a86a1027e10c445181b7006a1e9c40c882d063e0ce440b8868867310c42598339071d205e14082e51a3e0cdc51d447f818625ca08bc141022e059a061c0c312fd07f646f88d9113a29f423f8fba8187030c4bd40cf9cd227b2061c0c30e3e20d2061c0c300b218fc31e85ff03520684396872903fa3b0c23084ad005a0a6c3808da5118e39ec80c8a7d07e2033c6f241fd8e523fe40fe46e792ba1a844af41fd8e52045448c897512ee25ac4b485e10e02232446788c7113e29f43528ddd173a1d0c6f2838305c236243738776822b1cb44a740c38e52030c322863f00b217fc0fe81ef05620c64473881681871c7c3968729018618f408a897c909301f425647b38a8214fc3cb40998132003a373c28110d1118604286e682df1e14424816e886b0bf413c82e882670afc16188f6817f0b0c00880930e0e231c4688b2b0f92130409980be82df0ee41dd840908c10456282816f126625144a18d410b5e1c0446788c7113e29f408a416f8e02141446488cf118e2b5c46d8ae1101a227c53e816f1a822f6c2d7841110e210d408a8928886b0bf40208cff057e1d0c3a2843519021eca0b7c8c714fa233c44f88c915ae25444ae891712be2bdc15f86a102de2e744278b2706fa10c41c18567027e255468f827d09a622ec04780a1008e2b7447c4871924e279c020816e902f374c3a147f78d7a1d5a373cec309591b7647288fa8a2b11e45f344ff894e12b4041850086f71ab43d143438f461fdc13541cb8d42302a08ac8171629033638f80590e523fd431383ce80b31c7c02c8115083a03340e583430871072e1a480cd00b20454290841d03960dec7d587290dce3e52066c71f019a045420e8059068620d21e7d01d12f907ce0a18eba819b1c7c02c872d03e617dc0e58115069214841e7800b0682132c27f80cd12f913fe66b88de819b14842818bb315f60a940668088879f1b9c4bd43779336116c4c040598e4a016408a85450a9e072c20e84ff079e385c21b87290e5a0ddc1b08f8a89ff016408a85450a9e129420e863b0c92330400687290e5a3f24165888680b31c9408a849f0396107402c83cf1c2e132a02cc1150a8a153c1a483cf0e521cb47c9805906c23e5453b8701119e227c7d186890cf22fdc7d843cf86d22d9a1a1c63b0c8e0dea119c92b13f6277c4b08947121a064c15e88708397145408ac11516ce002c00683430682072c394871f079e147c3968725046613fc36e86cf0686002c2fb8c2d1be640dc3f646dd9ada1b7474783cd083211cc7e5803b0c52190c0e882b905620b4428c44ff8466) (q (ReplayFast.packedGroup 6 0x1b3c7e782cb0f51392e21c871f0eda1cb45758fce88731c7c3b68c5d0871382e7058a4c9c47138c62b4a9b9536382e57787ec98af0b3c62b483b92ce26a44ec894d04f220ea62ec2cf18b9375e4ba8c0512ed36d61a085f89b57096410248538142214a6d3caef0569365e4f283f11735330e0d38f88993f1d6c5d24c6d8646028c3f64b2d88f22cb261bc63b0eb63b5a5acc1a90bf52d0e6cd8d9f054206a403f802c946b17fc06685fa87671bfc39683b2925309ec66848c3859e326240dc38911851e3673189948a7314e40adc15b0b6d163673c894a8b1713ec3268e4a876f162c43f43ad89f60eda08cc93502321c7c1d689ed0f1a24a21d6c1fd0ace0eb42c685e10f1a087c4768b2f0596206c5a18a351baa365a5a1c2cb10361bdc4cb89a317d626022c6c3ad03fa159c3c6821f11da2cbc44e82cb1036163451a8dd51db226e251ac98f132619cc394898c8b1b265c4d18b4313010eb60fe858d0ace1e34165881b0e520eb240dc4f51035258e3218aa48f1b1d9c2a4c63b1dad046649a871f0a9210e408c81fd0b1a159c3b382cb1dae38d46d486470e5239440c3897312fa382c7118f0882331c7c08c43b3876625ea334c1530fd915263948c28876725d42a483b30f1a1c9449a871f0bb21db44b98ed70c821ca43348f7e8f1b17640fe87250b4e30ec49a89730c76115c5a48aa503a115264ba83b312d615244b6468d9dae1c7c3b645498a921c940fe85a7187624d43f6808f08f2159c25e8b2f11da087c4bf458b965e362a2a4c1fd0e4a169c61d89350fda054401e843d08921fb422b82cb12da11e42c58969071215222c5c6470e3213ec6fd817f03a207ac37743b392f6046e08d89750bc2375a08dc975129e258c1d9858d0b16163c2b3896b12da11e413c884b109a375401e89690d1a046c4bf468d8ece191c2378b588767258c346871f198626c44cf89cf12ba1bdc2b38283144a27b43928c370f1a327c5ed8c6d11be262c42a8b2f146a0ecc25c4c7998f21cca661c5e11d0a1c942f086f90e3e25ac3948cc313ea20544e84c6d89f6005c3268ca10b5605440a38c6c8237046c10f4c078c9a369a346c68d1a412ba63ad8da88d1b253c603868d15d130767318982980f253c3948c068d1b09e439882830d19301e39882831fe618ec60e468d8d1a301c6d5468d88f21a344b8496383fa27ac6da871f03fa27fc39481fd134a258c13c89b708f2210c476881f11b227ac4f987251402205c58a8b3b0d0219fc6824c9589ee11bc64a4db58bc236d27a7c06d092d357e23d8d5e99231aa46484f378e7a3f1a6c6c6871b193c7639e8fd298c302a46304d77801235da789c5af00293c363658e8c854f0b4c1534eef88f63bba031c6d700c536de2c18db680831cf40204da3871a368a783c1271e19007e141801e837317940dc46a58bc21a92780cf3701a92ad61648ab480c7180c0314eed84f2409a771c59318bd36fe15f8dbe9db7073c6bd4dcf8a9e129a261c44509851a3613c85370d1a2f6a0dcc69b037218326c4c57318cd345e021821083fb1c7c0fe4c6998d2141a41dcd1713c9104e37a8c9708e107f602c841303fa137c38c82cb082601640fe84df0e321c4c3b38725059e1ca46e741fd83fa0b2c41d420d92fa08344b541fd92fa25c44a7897500b232d441d872912d6238455289770a6e1a840fe891891c31c944bf48a59f6e274a41dc50512d61c94394897d041b25d44b8897f0a6e140c47088d911c6229453e88831ac637944bb85770bc21a8449a894f14fa1d0c4ee831b08fa284c41d8d89041a0fa276cc7291dc534060d390528f1b34043c689089cbb19cc3b4478d8f1a2f6a6f9cbb50bf11f763b38ed6882737cc65a805908260b2c76b85bb0e32015c27a85c91cb9104e4a7872500b237cc4b687dd12ea25e44b5893512fe11e413c8033059e1c6427a89690712104c6eb45bb89f216ea3eecdf300b21c9476c872912da25d44a7896b12d224d44bf897708f209e42f086a10fb93b663b38bfe9be725f46f989749cbb147c81085f89be7016465a872512d625c429b872912da25fc23c8e011be5330e46f88d914fa37cc6bf8cc313ed30764b589710a6e397437b85f9069230742814ed785961c5275ec9b11286249c4848eb113153ad639189a09d6311e4638c2bd18e108ce34182328237255c47541198e5231aa02bc05705420a8c3f1811a80af015c08c80889d4b139c7254e858e52257a519ca330541397649a82791b5625f271cc7291fe530464b48c1111f536ae28188df108611e44b64d8388361bd202cc71f00b135de0538da49a2f25344ca89310b66244a61bcd4112b92c9e3b18e5c85c3190c019405985c201644f6892993d21ca475840598e4a030c71c864300b20b847ec8059018638e432182e10e5230da3eec7dd1649219e13b89fc90931a0c019894088c327ec34c8a0287e3277c34c89e480c7374c34a89f680b3018c06182cb10ce016432184611dea3b0c0168d6f1092129c2798317053e06846d2800f07e21462433c0c300c60b8439280cd1252219c2778f9c91df074422b48678e520334494886711de3dfa494c54509d6129a433c86711df13647ce4867985223bc33c8d1680c71c944be80c300c61ca471c86430c820b841658d831b5639840d48da5014e24a443390229253360c16584df1fde) (ReplayFast.packedGroup 6 0x11046d94d6f80b62e343588ff4996b016c1658b8d196a35ba28cc5191fa21fb26b7c2cb171a1f744b789711983149c4be4b5596aa280a636c62f1f1531560e68d2880ab221c02a8f0a988f20cc6aa4c2b9afe1c9439a40f787523c0c07b47dd8c5e1f7239ac735201e265a5efc9bf139219e44e14a8990b212644c9835513c51ce62368e4a80b7016c379c1a11aa103de35c86ea80b718bc02d80f71b6a346a07bc6f30ece03dc02d4735a01e3152379c62f1dad18564be852d12d5016e317805b1dad02967b086f280b7003c30a805b01461cd202dc61500721d6c3b080a50c5e003c5ac802d0bf20db420a83a90dfa31b402d872e8c2b18bc33486150e7122de01d82728e73187c0fe8f308cd33fa435c8bde8c2b0294165861b12c618bc5ac861516c6098476f4615875200ec77f40a58c5e003c5a68739014a3a1401e8e6f073e3d8437786ed0ece1e22052c62f169a258c5ac8037014a09cc30a866915a63eb239cc62f001e187c31086bb1af60294526473581d6407a334c59509be133230ac0a50c3619a47ae40f78d6218bc2fc90390d761ae45528b5906c60d9c01e801d005a2c441658a770c2a03dc5b780a90cd1185604e861482c302740b0861580fe034207bc61506c613f202dc0a301ee1fb402d8fd100f21074016465d8c922a22230c5930b9909d650184610e8108063998407020a3b1a043c4d91dce3ff43b1875909b219343868637010e028469c8b61012e111445b8dcf0cba16a44088c4703ea0ada043c6371ffa193426c80871ade40d4660855a810f3ff438680870402156c39c903a840313647fe87590c9a1c3431b8097014e02a410084cb0ec630ac04282750a0e40ec016427586ca0334390800f0b52391c01d8c3a84030d0458b800f0076391c390832a810f193431b80970c86029c10084371c2e00a42ae80871855080626c86430c9a1c7c31b809701523ff438687630eb240dc2b385a90076080439a84a88403029c00d80870052009c1ba8275001a06bc10081b30e3a375c4bf409789b2025a7fec4d91ff9025e04b8a40a06f19243b08d3ca06b12ac7a380550016290453784cea0671d8c71a50318936290a817c4eb1f0940b60d4802ca0571d847fb84130e2a08dc0fb8272a053003469550278bf21c2c39d438787060e1c50a415b8a52056a812cc7b1392275c29189a69b9b0f2400e47c38f86373280ac45d04f61a3c2f4886883ff18dc38a40db85a2020c2798e4d0e3207bc0ff82b1202a036a2d8c5b101061ce4283836b095d405e31b8f8aa02b30b47be4a1f943e1262809c3c106e60ea425185ea8f6311041fb45ab82a216921c8c785105e11e43d884b917c2000c1c843d787320d8c1eb45a58b4a1c942d55009a01e402424b500f88f611e44d5500998f6148c4e4435f87320d7a801cc4f038e39c221fc43f089217527ffc36f116d3b0604282d709e63b0406d4ff79ff217e401d82591fee1baa7fcc5f9192e1bd47fbc3cb0f113fbe23d89ca9fdb19fc340879a9fd7246416188fa9fd3189c30e4d8d81d205c417747b38d0e1ecc6c64fe58bb634427f1c0e905dd3f7e03a8cd69fbb25dc2f08fc69fb7069c169829e9faf061c51a4a3f9416071c7aa8f43147d3d560e38f549f5702747d54d6780ba359c5a34fd586a61f927e9c5fb034a00b27e5c1a718d2414a5efc6291d092e8e29b88c9118e234456b8a8d1656220c60b8ba314461ec42da85b7084a04bc0578bde9f9314dc2814fc7929e277449a4fc385963b827e0c9dd118d0dde1bb89a29f7b3fc42fc4dd5939e266c4c38dd51359188e0e386229f6f0b3400b826e9f6b005c1d74409881a10242da4fb393ea176c4f14fb187320d1a7d7c01907ad3eb63c486ee9f570b241594fa986522bba6f9c4411be53e9613886ee9f470e641e94f9b868a18727ccc75b19f53e5e0e38f1482d305a408f8123095136ae01e8e6f1b55281627982d7140a033438c4f9589de2b52530c64114c1071636281c49f230ea47424f8d8bf617e40d5802b06e53e2e0e382cf1f1339c46274f858ec61c4a7c1c441068a3a12785cf0b110d170e38a85c30e313dfe3ac86ce90ef0b5c43b4f7d94ee05a27bbc2730ddd2dce5b9803c97a72f4c3a04f71888a112430e4f6184b2095430f425f8b821714389425b84b6097c30f4f5f93be24344958c71131d3d4e2e387129ea30efc2e74a3d9d0a2bbc51e861e9e1309943694ed998a600b275ec6210c3a098c3694eb1859e313a742c6211cde1872220c443088218720fec61f088e188208cc20d0232162439681fc9cf3229c4884da789ea315a5a9c2550dd92ad64dc89a713c6264c4a5892f1d62244254dc2390de9046e3b38da88233083437f872d023604623d5c4f90f56194c3894a399d7a276a453cd871219224e16c8c98841b1c94106459d914e41022cdcbcb131d10e60358296836306c451c43b381420b446d3882284df09bc0e18204841b10e4106871f07661cb40fe859d0b36159c1658a9b0e5239e46148ab51ca2061c70584c50e32191c4498de51f25224e47688931fe62d4c4b44ab589ce2ad273cc2cb0c762d2438c84c51b492a6e3248a89098a2a6a106c72d0a0a1c7c394820c956f0bdc55b4e4b8dea1bac12c8272982330444b94b3987b60f6420c84748f530b5c59c443988721c7c39681fd0766392c27384c50e52)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xe7c1e284491e21412e13282b89d2f3aec01481231d2d32fe007803d1da20d8c65f4c538c7a314a815cccd17c105de2f2886902ee183a6a3c4571a8e2932357c5690d5d3fde26f90409bb71c6438a84df0ed901fe03f8dda8b3315b457845118eb22f120f6c7610c761c5438985f90bf61c8439d8c3d20560dcc2cc834103da14427c6cff71ec708dc1394f2595461d8431d871316b215647fc8ff704e5321603f8c848ab31d942ac8f251c95321616482a0976701e40074b7596ea392a35ac3bf1ec5166631785fb0bf21d846428aa10fba1ad40e68f8d03560d0411d82371fd21cec5d986f48b2f165c2cc504985ae13e43035043811e2e32820c75d0e2540b6816829ea07b190476c45998b3200f2623cc4710fd3e260e386331f1140ee3199039858e400a7a0c2cd1e812cb60068d28961b1c6438b86470ed91ad60fe8fbd0c411ace35986b500791e364ec848d0232272c29182d113de26ec653878d13ca28b44ca8cad075a373c3b6478d8a460b44056878d07122fec596885f165e21fc5d489fd0c761c543b08003140507d616888231caa2c340fa5037828a050c15c4a5989ea1db241ec6c314b104a6040812909510d5e1d38f71086d013e2ec835106ae227423d8b010d322c14421874102ee23ac43281010a16013c215877b107a19c41f5501f95e225e2720c87f10fa215446d8a891c82218280ac98f1796264a807ca8d10fa2ef47118968963327a44c58b1913b5277e4c78c2f13bd3ff618c8c4e9fa31a646724fad970a2a347cdc87d1a4d2f664c089991336265c39a8ba917b22e0a7ccc4eb1e0612a46dc807b80f6003a13ac27513d9375659788550e6a375480490489efb26a44cd899906ee396a477c2cb1b4a00dc0a788ee90d711ec42c84951c4201a4030886a9ebb1ab418d87429e2b1ca406f866e9a47178c6914dab9e2a00dc6d54f5387320d841e94f47874a3cc626585911e23133c46084ca9e073abc7884ac98bf617e40d48ac89ddf02142ab84a89dcf1c6c3674ec593ca27342b689be8d8b1b1401e4ead940226dc5c689c68da7187c0fe86d2966312045984eab838e18cc0bd4e5989f2292a71bc9a50a5a271a70cce0d09a537b61ce88dc9bc7240448f8983132e31c44d74dcf8e3625fa6e6c2c91045234e2308aab0b26155c05488d29b8713a46e1409b969a132c266809b013e2dcc6ac4db5999a113a6d9c75f0b261d5a402c4f7002e20126bfc3ab162e002c7a34a7794ee059a5afc63116bd35ee0418d6f89da38126afca4f14be2bb2598c57b1662293a573c18d000232cc148810f15cd34d64bf8bb78e4a25ba311c3270652188c01e416b802e34dc0508bb7028e05aa683c6431f1533363a082510e8933263228a06839715ec0e54c5589be3e125f5c28312e625ac0c98479158b2b146814bb38ec61b847a94b3989b20e7c31a8c1919422ce258ccbbd163230ba0fac7a909ce198c72a80a103ea37342684b93802205ba288c62d0c41101e20385108bfb148c23d85fc900b11bc32583da8f4309e424080e50122017c11287a110092e36576857b19992de6240857b17d52d6e24185e710d12ade38b87190c921db2502c1290ac527264d4853714051aee37686bb0dd5230626481511d0922b67b888c11d091f0e0e680548d1f357c3a0466385ae204441181451ef917be50583a5038e18b40fe8f551d5a003c6248eab16d901be2e685d50246059a022c5551cd6341c39d400391b62a3423d8861092a08bc087840f0f2e1e0c01287bb104e22b4331800300de0a244e487c310d1000e00180450bdd198e546847b092a103c432835506961a3c4e4806f008a010c43486631ddd27265468495081e28ac80a8772885b000c0218eef020210b41f548898d3221dc2b986f717d521de6f18b248fd713cc7608a05102636b420e8560816f0b2c05b46bb88e200ac13940b78fba3e6405b89711a6a2e344be872900b63fca100ca030ada272205bc0b7040225aa182c72b12a508063ee89711f3225fc65a8b8d12fa0a0c1008851151a215453e887d11be099e60b85b50e66102c1178267060918763958ff2840308044b6862f00b632d46f68b8d016e25f427186bb093a187402e88eb156e0a8235dc97306aa25a230ec7a9093a01743a283190fda313c22b88af16f23c2a100cb8d12fa18bc02d8cb5016e080443b8ff30dfa0df44b4897312d6288c1aa85399cb2217a100c7dd12e2016c65a8f99171a02dc4be828311f625cc4bf896b040216dc29c8c2511be23b439982670d123b1a28ccec50079130e0e683a99ce20ac2100c87b14fa21f446d873315fa0bdc18c829f189e115c3f680f982fe015205bcc6d0fba25c46f684d912da0a0c02d87dd196a37b47cc8b8d1c6e221426c80f9194e25f447d8973123225fc4b4896f00220ea40ae84810b6e056c10087eb10662cbc5c98aed011e024405b82b503162d6a100c86d11be23b4285850d04ce08021d4c87f10f62cbc53e874506321fb40478aed12dd03e66f68e370c5e1f7402d8d6f01f21ae435d83a9001a00f444484d9110e128428c43a9910a13644448c55001d03e644484d9110a03e430f861d1c32130c1d4829f00720a8c3968cc90942147a07cc4d9001a18741a083a31af616944448bb309421cb407c851e9af7222426c851909422eca6b7cded09b222143178d6f1f36) (ReplayFast.packedGroup 6 0x139426849058a56125a13ac905122508061008274974733045d4490591fa24145968d4c970b35244b74b4f80ba023c06b4b3f83420612596c9050ada240a591c8af1c8e003a079c0f3001d2c7623c8ad0961f0d8c7d146c3807a1b0c5b14b0d89ba2d3a581c8c7174629f4666410b8216044c2db408b81420b4400e8d770cc6022a57ac389150f12040e5c5e1039529c60418f9e94bb13cc38c4a398a1a142c081833114350bce179829e939f23ac3a249c18e5622e24dfc71b13f5266616884e71a6e28344df88af133126fe2738a0d074e34dc0a983b29367186422b49999ab2132462443c58c6a0f124c3c4e711263e9a36dc0830db526162778b0c8cbb136432e47f198ce2e742b3837d086d06be16c894709de006c26c8637035d0b6627982d90fe10f161e28af48497405c08c41af859e071c1258b77165a08dc0d74947859e1fc2188c12504760a7418849238c76308a134c2691faa355245fc911134e20ec4c94897938a24344a387d712c1225647d8935057a2462447c8f7122600cc47c483b929624bc63889e2906f3aec74b8166906b2f34430476192d62e1447d43cb87962742202c96b11f624d4202896e8dcf3d2c1d38ba087970f2c4d045998a46166209ac08712d6021c09a81190dce11ec4b746e78c863a940438c55026a04644b18761106e20ec41a89030dce317241dc93d0a4636c241bc7610c8631547528963120a24fc41ac06b19ee12623b0c64318aa25c40438135023225bc3b08c5c8dcf021c005811908f6148c25b81ed0dce24342b68af11c4623f23c6c56d18cd1d8600585230dce15b480789788dcf1d644bf43cb9216270c25b894483db24244e089cf1a62250a0e0c1c114b904d650581c70c860e9c5fe8ea5073e006c00582cf1b55025e4be896b1f9225c2022c3e51d9d002e09a876103da002c57584d912d5002e390876103da351438d81350796191c3178649001625ac26c90350692025c053871d130e10dc02289730ace30a43738d41122d1b9e6f1897f1a821b9c58e85f483db1c7c4b783cb0c5e25d438d81ec8deb09e442541ed80160f2c31781ed0dea25b41c4897f0e3a30a40e589768deb0f2c32389688b67359447a41d985660ac445f800903a104d638d83cb0c8e25a438f896f091a07642d983550e4207b41e5862f0c92002c3b081350dea0b2c5758e511aee137c0c38f0b02fe293422b80a906561c7461488950bea148c44b8bad120a248c41b844d1aa91bd609a81d90b6612340f683cb0c5e192400582cb1ca21c746148b0b061a38c46c28d468d9b13e459f4135879618bc3b081d9178a02b42d981ed0e3e38d4653878d0d9a148c09a896c8d9b273c4d685d90712072c59145b3801625ca0ecc00b12e61d840ec8d4503da0f2c31786490b66250c4938c71121116ce1e581ed0c921d840ec8d4506aa17642d9891511ea01ac24c8851103e1c845cb45b383da12343b081d91a8a1bd20ecc1ed0e3e0f2c317864900161d842d981d912fd16ce4df89ab1242270449e835518e2064c4818a711c6a223c6538dc883b31c840ec413586aa1254428881d02022cac53e87f915da36f409a902a83b30f2c31781ed0c8e1924005876112da15ec2d98e35106a07644ba45b3947225cc0eccb8310c6227c5a8885f11220e241aa85d90b662c0c1dc8a4303b22e5a0f6c3cb0c5e1c7c36689b30c8e261400589990c921cd438d81ed0ec2351441d8d95059639446bb8f0b030e05fc22b871d063225ac37b847b14862c3c4e1483b8e3e1b343b087351a8a20ec1e58647130a002c4cc864912661bec37b82bd03262fac5218a87177d2fae366896a9367270423d899e930b261423d8980933326fc23d899c9267248423d891c907723fc23d89028d9b1d8467983cb0c8e18bc41d84d915d640d404b80a7008a20ec26c876100160f2c324862f0c8e33cc57590350e421c5c4c384cb0ace1c7415d871b1b9e1bec37b8d411bca24cc4ad8e7f0d99261e6bf8e170076111c21d802b19e9257e4d88c05136520ee38f896d090225ba2e3c84d170516ce2ec8ec887971d846d487610e2a0b2c3b08713079613ac390871b1f9d0f2e3b0871505a21d8438a82cb0ec21c4c5f584df12be1c74390871f001636a441d83cb0df636546a489bf137a261449089030b6626621e5c9730b8e25ac4c389bd130a248449e8903079616ca4c3cf251246261c4828c71127d3c9648c89690a460d5444a8de3832624d26cac93d08f624e25f5c7611b522faa646cde312752fae4af8969001625cc48c8beb0e3e1cd437a4beb8ec23b5a4afc7610e2a0b2c3b08c8b0e26138c38a82bb0e3a1c8438d800b1b522fac646894d13ca27640fb89131262257c4d44beb857620d42e38935123225b44a7827917d5257e0c985fc9077002c26f871b1075171e2e385db002a257a5cbc91704f2245237ac8fb126a31c44b545c79b2a25021e5c27912a631c447c41f792ce09e44a640a38146003a0f6cfef1351002e31d87610e2607b4005863b0bf61d8438a81f71e2107b6005863b0bf608dc2fc876109d63c9438a81f70356392c0068f64801718ec3b086f50dda07b401b826504c617e43898ff9154213ac27c8f6500162e5a0f6c7610c76325c37686f50e3a17e438d8f250e261b541e58ff909d6171c0f64b5384c62d4a788cff91f1a17ea1e2c4e30c6a)) (q (ReplayFast.packedGroup 6 0x10fe3ae87230e36322c36741f384ca2f92063c0fd014a1d742c9871703e6171c01c8465161a10fc063806e8b8f07cc7fb86350eba029407e85c70e2200f43638ee683e71d7405280fd1fee171c2c987ab0d961b2455481f300791eae3ae80a501fa3fdc2e385931d1e111c3d587118e461b422e3c5930d7e1af4370803d0baa050c26640fd814a1d74575871105521d7407e80a50e4a1c8c38d90410e2e38d4167883b064e1d5c2b38593201a3b2c5ef84811852356c42585c712d120ee2cb8cbf065200f4037846908ca194a388c71b01fa1c8c393894f04f2354a154c71b0e46029452586ce81fb1c8c38d80f99fe6278a067c75d15d6029638d80f9019e1c8c05287dd0d9d03e606780a50eba3872052c0cf0e46029427a84f909d6137c3ae8327065200f4364871b1b5603e470d82a917f903e639e8c2b117d033e38d80a5064e0ca401e85970eba1c8c07e873d09be13ac61584f509f21c9443580cf08d21af4375863b0e2230a47f989a7132624444f1883b161629dc3f18a050ba5033e4a7873d18561c9463b897d10e2033c4b488fb12de03e44bb487191361eb2435cc5d15d21b3a07ec325014b1c9c07e80a510931c8c7df44bf8a5a21aa07ec0a50dae253c42487230e7a137c2758c2b09ea03f444b871b193a27d44c9889b114222ec1c4884d04f221c425f489781fa170638d89ec81fb13ac27c875d0e3603f43ab85c10e2a185c15845c18e4a26aa07ec4df09ea165c3a880fd1dbd02964a7872309d613e43ae8725014a17044f489bf1fe6268c70d862905763b5c44b45c18e4627c42f0884909ea263c27c890d0e4a271427589a30e7a137c615875d0b8203e44df45c1931e217c44d8b830ace1d5c3498b2481f314b447a40a5929e1c8c27c84eb0eba1c9400580a513ea270c4d0890b1fe618ec38a82bb0fae3b5c4a240a581f225d43ae86b7197e1d5c31785c1014903e600584eb09f21c944d580f891eb2a3445d827f0d0221aa07cc6030bc2137c27584f909ea1c8c47a81d300161cf461589210c7622fc22b87ed01f2394245fcff3117d24863ae871491eb002c4a7884909f21cf426f84eb18561d7439289ab15d2002c497891d11ea248465d89dd12a932ee48a87151ca2115c3f6863b01f126ae15d82cb0809212639184df09d613e43ae87251356265c48088491fe632ec4da863b0e2a0aec393894f0fae3b5c49d4cbb89be1c8c769884989be32ea3d5c75d0f5620da07ec2d1039e03f4671427784ee253c39e88491fb136ae31b8afe9adb00cc49a4cdb9852276c6b6898913ca336c4e6457d890215f404984bc9b2b0b4c36d4d858b223a7a618c5951861093e307824f0c15360616485709aff00a4236841d091d04be26c82d1059640d2085cd410229036e06d801c81cf1c9c4a740d780ee035a025c5690a4e232446388d111b62cac4418733045e219424084bd021616dc434850d025e012c3cb82e301cd10ce3408c67162a10cc5ce4c878a66321a6bbc481141d2c6e23d83551635359635c8dec814f029c17a4c978dda325c36a4d59888e1baa6a6c52d0005352608c80b70e5a092c7e74d47814e40fc3974d31859a33de0508aae99eb16147144cdb90ee26ba65fc5970ead326e26a83a709952c4e20e837490032c4c355880095731c0455c881698e713845064c618d5629ca624c13b0e8930e63b68cda98130c642f74c0589d6292a5f5c2cb056229340a78ea6979b0b2c0e682b1149a2efe0a7808895b73b6c15c4acf8b062b3a524c7671915022e273808a8d5f148c35748e98c7629223c8cc6711da2cbc44e84c1160e2b6a2d3c5270ad21e445fd41d98b4e30ec0ec48af859e2ada027c56d0a4611ec7e888ed10aa013c24a4875859e194a3f2c64118111e560c6847308b91bfe72a8c5f038638322d0c4e30c6a2c4222fc35b18e6117a2a0c5410aef01a45bf455f8d1238fc3f244e58aee04c42db44c58aee37da001ca8d000621620b5c2cd09ca05aa239c6f70df623a21d0c5fb159206a404284a90abe3b0c39740fd9d520ae2055c0a301563e3a07ac47308761e52045c999011503c6246900880fb1bfc020400f80fa003a075c0f1001d02ae075800e814f03d4007407380e6003a03bc077001d01d603a800e807f00fc0074009801203f2044c009015501e62688e61036601e42c985a10b3e328c57780a71dc221d415988af0032061c26284c9001e1d345758bbf06c60f641ea83470c7a39da03cc1b309a201e405383a1030e3ea415980a91cde1d5c04489fb0eb62efe4bd8bbf11f52f164978a5513252efe48c8a5512d127ee38d839792fa075e391901c811301e47d482b3015222bc391871b007a3b842688e61001e06cc3928c9b072e31841b184dd068e40941fc802918a6022415082f71fc21c0446488cf11b6227c067873313ea075c4fd43a19bf6394415983291e2d029e0d381c31bf63d24159407989a2398401c803b00f20e6c7958cbf1872069c0e84079807600e42688e6100f2029c6fd800f034e1c8c1d081d10e363bdc7f483ce920723fc481886112212486490852d12392ea630a896e80f3134401d80391cc20acc7798f17064a36940d3829f1cc2003c66b80790e361f8c18b83731de913466e680a11caa0ca419383251de62bbc65184d11e2e2ea40e88fdf001d2ea60d0871b053e1f8c6c044d18736) (ReplayFast.packedGroup 6 0x236c17e87330a42046c3af8725101a1cc413c8ba912de1204284896d05d6164c26a8aab063211842e88db308d2050c5fb46e7864e0ca43738879055e3d12084c80d1a5a199408443e38a12350c0b88eec8237236c17e811b14ea25c208dc72511b637444de410999d20bba04bc09702121b1a086c22d1e42008204bc09712fd042604b88e1021a025c46d82fd0e6204244e587e510c213ac4d4410991b60bf4052810902361cca084c0a5021a236c084863b0eb62ba4788410d812e236c4bf8725014a043431d83e30213274c08489c487c7236c17e809712fe1ccc0528725023719cc39188cc821b2b8438c82bb0219025e08d809707c613ac4bc868312e6230c019411b812e0f8c08d879112e5046e1f180970ece13ac570811b1232289c445479189d623a21f1c97107c6228431d8d2f07c6228446d82fd0e66148404b8ae104f2309c14b805d117e18ec15d8ab310de0a0c25484f3112a25b44b48d070ae625d41c48790917f0bf446d8a7503c1228646d82fd14ea225e71c896e911f00bc07443e391b61cc417e873312e225e41f183b8812f223c46d873105060b7404b896b02322b8417e8279062a1d9c67d8e5905762df447d488f91b61cc45d48bda90eb01747eb8296804317c4010487386de13a42554333866635d2438c533157921ae72a88cb1045127e252849f03cd0a261448c1a88a7114c2b585b490a7236c40b484b80a6392241dc5df106f09fc40f47e596aa1ccc50142359dbe08d415947ab89c230c2219c67f08651dce11d812500591d46553871192fe1d443b98711079d1dce3958d6d129d1d4638886410ea11d764e1852d13411d4676b8a5916210646478888311da2cbc42a8bab032221cc515892917e11c463908711129e1f946a047118c8217ec3208c650c822d640d0903d061e2ecc72f43d986fa0f62371c63b15911b86139802b1e291b6e04181e68da321841d98858879b11b41e646bf8ece2baa34ec72b129d0f362a9848e819713d42aa873b1c0a129c09283cd091e032c2eb435d94922ffc3208635129e0aec65684f506ba2e144b98919126a17640c9827915890fc61f889da8d2b0b5464c40938126024450a42599b562ddc12c8f968c47188c75845f78e3625f229cc53914450e5e2fb871b072e17de677902319de373a2e3c76d14c917061688a5c8ad30df463f453b91222a3450f85f4887f148c4ef43b9998225ba1bbc2d709e63b0436d406380c627ba1aecf850c82276c38e8f72804b25bc21f83b909b2137c27384e312d200944898b2d121a23fc5de887f10fa19cc42a88db12162164399805d05ee397c395888e804b25e426c84e309ce137c1dc843f12d20ddc258897f08b615b472d887f10fa21ec42a883311b6219453e87330ce61a0c1178685004a121c499847b0e820d7434c869d104220a4684402585ee14342858105066237a422d84b710b2017472f8915004a004442083bb08560faa1d9c05d07650dde29d88ff06ee24746238f7c8a7711ec24a885110ae2a3442a8a7d16a221f446f82750e6608bc29d89311bbe27f229dc4c50ada36d221fc4df12e10ee639884d909be0ee45368e5d09be13643948c7a8773136426f83b918f6083465a810a877331ec80b820c87670bdc72f433590ba2e0a189c63916ed079e15181a903ce0a82147c5690ae634d2058c2790e02232457088db091a2f6c33986870d061a144b980b1022214cc14b8fd712dd02c64b982790e02231c59588cf16a223244068ae10f2e1e6c3f787b90fbe0c4c148828f090602c4688431392e609e438088c915c20a4c14b82bf030e065c51a81731a2625ba148c0710002345a147c279058208941488773030e05cc51a8d7712dd02c61c08335051e02c41dc42df9fa22eec58042a98d3a15fc427429b857617ac6dc885300ed09061c48968847b096c74886ee807f00fc029c55b061a08f201fc03f00ba020c47d8053094e17fc2fc8187034e0a6c14e8919204e1cec38d897b048225a46fa863d0edd090656e8b0714a9014e01f808311f6021402e8721129e0d241b8836f06d2128c283802d12d2003c38f871b0e7606a45ac829f02da25bc4bf82bb0e1a25ec38482c7119e231c48c8b5114fa00446aa8add07722b94047837d099e25b41c08a4f0122014a01fc4a9095a0d241b8836f06d2141c4b4871b05421c7439d82a512fe0aec3878187034e06842fb897b123200fc3838d81119e231c47d878b16a229f40088d5514aa2e541dc81b304820df431089751bca402c54a81b505bd08f62ad81a9054a156c0d484a50bfd08ce71e8e532035060e119897281fb1a0c4be40cf89be30c462f85910765031e299879a814b1d7471a8723019e164c06380a5208219043ae88e918623a3c41b843b00dd033e3ae80a5018e299406789e70eba02940638a6511d227a433985c0819f033c06380a52082190c320875d14ca23a4392897912d225bc4b6897711f6246434a838909020044605853b0ace113403780370da20ca465f40cf819e03f42f0871b13e903f6067875d014a031c53285c0819f1d7405280c714ca23a473485e112ed031e067843f018e03f4052875d0e4e1c8c38d875120820aa42e386bf0d7a192437086e3007a17342ea8163062640dc0e8818302fe08f47578ff31569171e15485c68d8f1c8c7f945c78eba029438b904110ea))) (q (q (ReplayFast.packedGroup 6 0xd8425340418eb21c42018c0530e7500be2fc86b10e5219bc20a80df0df9008e0008dca804300b47578ad8803f1d8c38a4001816225fc46d801f03a6008440b8000803f017c46d82fd0e662b841418f131952005400f80228043017c46d82fd0e6600844068ae104f2074c000853d020e320429982eb1dda0aec160896f063205c447d896b12e213b4411896d008201f44b9400191b60bf43998411004208b440682790f0604343e8886900620c74038802f00023632018c8db05fa1ccc010880d086a2c7c0b88509005f008446d822d05fa1ccc208879f0fea1e6c3ef87830fa2203413c81970cf2084402880e9005e04dc018407d90ea3852020c22d101a19e42f8821110d21fd424284830f01008e64082790042236c17e873308220434434822d0b5e2b84149849100e2150a00fc02111b608b417e87330822007c4068ae104f22f3c03e82bf163e0a4c64085350082124401140718042236c11682fd0e66104408480c6808f11a422486ea8087034406a84f70039008e284854280432b8413c82fd052e309c00f880d11b61ccc2088111004617b402380210f0614d43e887bb00be0b04434866505d20bbc09b804302e603a2020c097101a09e443480410cca10d2010cae104f20bf414b88db0e66044461380b1012e203411389d505de04dc02180b30a5a10e407487cf101200840388a0080432b8413c82fd052e236c3998111101a089c177804313aa04dc059852d01d21f3421c848d0d02011c0108c2701621cc41418ca901ba242c394890281bb123439880dd12fe2ea44bb86dd1d5620fc4b68da312e9037629b848d06321cc44ec89d11d5620fc5128ebf1b464112059cae104f20bf414b880d044e0bbc06e802300420174613828300be0b04654896b0c7e17ec2fc819b06d23e3c04c88fa80e30104162405f812e25ea023cae104f20bf414b88db0e6604446138097101a1244023805f0d02089c4ea82ef026e142407487cf0f7201c41608de113e5017e0238491022210443c187bb00e20b044bd402395c209e417e829711b61ccc08885210822008402e8c270162025c4068ff30cb6008c248804700be01c416080b3057a28044f089a5125a1a2c755879f13d61fd411282eb1dda0844682800502ea1aac1488505194a17ac75642918d561e5c37b85430f5e393c1c688ed113a184a112c5091bc1017e46d82fd0e661044058880d04f21ed43dd87cb0f061a2c11389d513ca0bbc18e850901d1008e570827905fa0a5c46d873302221044613809710d2008c160805f0f1e2782011c27910d2236c7f9865b15c20bf414b8733022210440108c27003e02c404b880d0506008c4f089e50a6a089c4ea8ca91d560bbc4ed80430bca178c3bf87810fa21eec3fa833302e72184038402391b60bf439981110822203413c868b08ba1e0c3cf87d10f761fd414882110a5a0a6a010c979003f02c404b880d15c2236c17e82790e6619cc34384110d0605cc246833b0a0a14cc00f8c27052e01743bc87830f3e1eec3fa8291058202cc15e8a0113c232944968cc908c226444db8481004620fc6af401f8676203446d82fd01621b5c33986870e661044299879f0fea089428487e104f221a4010801f12fd0cee0b9848d11b60bf4058873308221a1c570828307c60cec0e982bf1a8232042d7854286770f8c19d88db0d060bf439986870ce620343f243e38e62025c36b86e9138d05ce46d80970eba02c436b89a50f661fbc3e58817140205cc17e8733101a2b8413c801f07c60a5c2488065053621a419982ea8ebb05cc46d80b10dae1a0c34382fd0ce61ccc406833b0eba26a400f87e587c6041c776822502e2200c3f943e391b61a0c17e873308221a1c339880d04f21e0c3cf810d0fa21f843fa8869032e089402883e28ebb0cec46d868305fa1ccc20886870ce620345708279102e1ecc3cf87cb0fde1f84112829b05260afc0cb800107c705c4826429b91b6205c17e8733101a09e4248806510d203a409b829a8677236c17e80b10e6610443438673101a2b8413c8283184e0a5c15d82c1022232a43c1879f0f361f443dd87f505221244032886905360c641998c4f143a27ba199c31b063a05e47f1429b886a2c7c447817882e7236c17e809701621b5c39984110d0e19cc4068ae104f2141443085331c6e26a43c1879f0f361eec3fa801f0212309c14b82c10521042646d82fd0e6614cc208880d04f20f8c43c40b191b60bf439281090e6602c40b986730e461d72018c031086905ce4e28861134502c6084897911b60bf4084873315c21c9408d87e5016232042088a47045a1e7c3fa880d0ce605cc112c2fd04f20bac7768249006105ce46d810915c21c9408d87e50162291c11682fd0e66320413c8411091a16bc2a1850910d205cc67482fd15c2236c392811b02121f940588a47045a1ccc640880d04f210443c187bb0f3e1fd4149848d0ce60a44112829b0fc2008438288cf16a21a0c02e833314b625cc43989688537236c0848ae10e4a046c3f280b1148e08b417e8733190210443cf87e100420cec6e040b185fa1ccc2908731050632a41608979175223ec34184ed12e60a6c664896d016225a243cc10d10d11f960848731012e1c8c7f044618a4217ac71b410988c2236c17e873308221c9413c896f10d204243918976821317a4340810888c3) (ReplayFast.packedGroup 6 0x236c39982f71cbe017424b80f10e5236ea02fc025091a1cc43a881cb05960cec4b8897f12f20c543a2874106321a4c67787ed08ae08d40e68729013225bc2d183f30746112c68d844d00be396a18ac2cb179a13f430380550fda0c6457e8ecc8397009419d897112fe1cc429b81cb0ea20d4418a897886a3123408c833b12e21cc429b88ed11d6375446d83b2862b3c743a083190d321fb44c589b1011e0edc5de41cb92c6123408c896f004a0cec4b885370e623cfc074858b1cf233f44b887311e7e123408c873512de0cec4bf85371e3a2e6c18c87ed011e362c1a883f081d314dc398901501d22c645168d96804b25c44bf8731091a14dc01282cb039604644b7856d062a31644b19015203e2c6218ac1190e621b1213ace2f0be1072e0128731202e0c54362410b862a25ba012c9710a6e1cc4273802511be238c42a8883039626641c2810b04ea25fa0e5c02511b229f446f885512e225fc246811912de25e423d856d03962f5c0f641cb8e62145a012c4e70e6200940e585178eda3512012c4e712e214dc28b80250a3a3fcc395859d129d147639885c68a2f1cb43948516839725fc39881cb0e223fcc3958f368397123408c896f12e225fc0e5851d131d139e4b8897f091a0b3c62c84e7202e04644b7856d0a3a262c4c7893711fa1a6451484b68a3b25c44bf848d023225bc2b6847b0a6e14744bc45b3898a1e8a28ecbbd10fe215457881ec89cf25fc4b88537133225e427389870d06224c4c48ec515e2276a13ac96f12f209d42b684b7177a24da074c53711da23c442a888301d210fa25fc06b1a9910b637e8ff2870b138c61c410f88f62a3446d88651c42125439986730696043c3cd87970ef620e421642e191da215444e8ddd0d0e12fa0e5c52d091a11ec28287310ada072c484898b124e116c5de801110fe21f441981050775072e2b6852d08f61a64578874111fa246c47688eb10aa22744328495092e3774342868700c228e2096c4df15d501c62d9891a808b1c844be401f92fa1c844be80710e3e25a43b1896f003e1c744bb804512e600fc5c280a512fe2bac76b84df1a96072c4b640458e3a14744bb401f92de40cc005897912d21c741cb89770d1e19c44bb800b072e253c49a8279014a25bc47d897f12e61aec5c2896b00d604b417c82fb05c2315400f896d057615ec1c285e70bd21ba453e8b2b103a1d245f98df906360112374c8510ffa31d21c2c57b04f2277457c8e8b10a20e144828d0485c325cc49a80a505c225fa35dc76316411a3e4a78935206623ec4b480a512fe002c17b851d12e604b44b582e1205d04b64b9894f126a09e4052897f0ec611ec09687fd14fa2cac7e385e10bce17a44ba8d4b1c36315415d896d0f4215ec3fc85a58eee20fc3a4412d825a317448c451d80161472038c4f512fa2c9c7c2864d0ec61c5c38f872100e11606047831915990d4642f8b2f151a23b45d5849706a21a3a29fcae50f4620b212fcb3918322f0c31a825e86b30d642fa4445888a0ad40a9c15315dd03ae0758f8e840316043a440cd86920334100896e88c7136477782cb1e0614fc1b48ef483a305fc0e8439d8eb6029435b8b371d1a1aec07bc3a301ed0196032806d14350b4e7539018857b192c23583dc80ff005c169807f1b2906fe3e087a682930e7423383da828305040a480d881af005c16682bd005a399c1b08237037e026406b4237840608dc10242bd86d6118c1ee4147994216ac2d2814701b105a615e81688dbb0b2c3b387dd0a861b3472843b387661cca362c0251f3919a63b38710814f17e41b4863b17ea016c6a881810c261cbc0538617039a0d5c22e8f3516d5029e02d8d51030206ac11d82370cd20c8c05346698c7619a422e8c408d7b069c32182d50406081c12a8cdd173102c600580b08ccb3eec7c046179a5617ea309c627005d17c610d866f0c2e22ca2f1cd911832299c31886b91181072e1c481ca8b63338437541439d4605140a182b28467159c28f8ca6840335544188b5114fa220472d8200842f00f41908d3f046601ec092821705e908ce11980bb15b60eaa2cfc2cb0352367a2a1c4eb0d7d14fe7fd8da48a7b003c4778ea68a673e54277800b0b623baa294c03b0d7a3dda0ccc1991151142600784a8893f00ec01b8f9089230a7425644719c96104c45b8470834b0694542418983121bba0f3c0830592136c0f3448589aa234a241c1bf15bd11860428ef500590c4618885fe88bb2d347998e8d0079112627884ae882b0ad415981b3082910e6340867f0f2d10d6289850f1a8614a43cd441795ee1332113c87f044d041643288db204a19cc399850d0a161a1c3428105066e10ac6e3441586321d1a1f1c93b127a38b449b435d8bb2371219dc971051e25b2199c66f082e3c5217ec4f71f5d0b1615a8bbf05610a6e14d84a6857f3abc2f5429b9afe0dd214bca4d08ae38d45df42939e960ac2148c83d0d8908b6778802c844f333460b8d8e844b1f1c76342118352127c2ff419b8b22326a0cbceab1fe505ce7998f0482e3239c556416980d61efa088c59f0fed04362c88c5e8213135c5a24107834e29c2074cbbd1795037e29f8cbc81bb135c7ff40cb80a612b41b885070549031e0008a9c8167020c72681a31df902c638e839680fb13cc69c8811028e05a2038c0cb06b9017e23d8e4080a3)) (q (ReplayFast.packedGroup 6 0x7fe02f848d12c6000c052897f0d9a07fc314811912de0b2c5758e6109be23bc6d28ea7011e406472f82f710c2237c5978aed12d907fe76b805e825b017c00187670a9204b4001805f0ece1b345d287dd091a07fc26f86dd05960744526829700a9092e015873883ff017c35f8002826f00f42c8806e825b017c0018767025a00dc01d800300be1d9c3668ba5091a0b2c705808900a903660b1809d01b1017e125827712de14b409b805f020a07fc46f8855182107fe4b7852d03fe3fca125c27712de14b423d824b00061d9c6d486d7026e017c08285af128224dc47b891506aa004424a885710aa2d4446f8d551fe62184205868b077a211c3bc83010d3909de02f8e388497017c00180a512fe1cc412582d10e5a09da168c96f08f6092c09b805f020a22347408f5e8497041409b805f091a1cc4125896f114e3a2423d852d00d62a247f9885511be07fe5ed869c826f017c0828731091a000c052897f09f238d43b38979019e04dc125894712de405479f8b79171104de0018e350ece017c052897f0e62187413b405f8006029402f862903fe18ec09b896f020a25fc0bb897883ff017c321863b026e000c2468731019e22540c8840480bf017c49a80031542029426f88c312fe072e019894f03231cac80e405f800616ec09b896f020a02944bf805f18ba1d9c4bc8d0702ef25a44b68b7912e9017e09b8895126a25bc296847b000602944bf817711f625b42bd8b8700be21420bbc48d0e620b742024137891a000c08c872d0c52253c09b82530b7605dc2fc8349123224d413c88fb096a25b20bbc003091a046431481370e5a253c052897f154235b209bc48d1a0e0462082c003014a13d408288e918ae1c42082c0031492000c052861d129e25fc08280331b4e000a082c0030e62029427a8e8915aa1d42074c81d020102be3148ff28007000c057874d01d102be0018105015e0b4409b40e9820a02bc168800301d21b247a5823481d302bc1688105000603a409bce1b0d8d03a6074874f000503a600187570eb6075a057c48d00060414057810f202e1c9439380e882631b24365803d1e3e3ce2087cfc31946043c7a586c90dcd043e16590170fda115c03c87c281e30e9c7a684d2815f041400189710a6e02bc0eb80b702ed02be4718883091a000c082872512de25c4398896d015e18a407883b1174613f4611897881e3000c05785ed12e214dc471888306761c944b7847b11b2207428585b50846237c42a84950662100c22f86d701e102be4b88537091a0cec47188830b6a11340828003015e25e43ad862f18462d7c27e40af92e214dc4718883067625b42da844d0b6e000c392896f08f6237c42a8497092a0d24597810508b6361c057896909760df431a86231d650416082810f00061d6c74141058322043c38781050262000c392896f091a04dc73081cb10c20bdc1508cc31b4a23bc16941cb8bda043c001875b02620cec392896f12e2237c4718855110625e4078c0f103fd04de0c8810f0e16000c392896f08f625c429b81771bfa237a087c137021d05de3938502826f0b2c15d8003020a123439287310e4e1012087c00302620414246819109fa1c543208647026d04160c884fb12d2064427d81310676000c392896f12e214dc24681cb020a043c18a8c7916cd043e29b8835177904160e5819109f604c419d80030e4a25bc23d89710a6e1234398833d12f22ef443f887d165e22746ea8105045e288c087817713610cf636b831512e5072e098833b00061c944b7847b12e214dc2f68c2f10a2215440e88df0a1a1c9c4a7873305c6072c40f431585a225e43ad8d4e83ff11ec29b886111be23644718855103a220c24a850b08a610245de833106b6208441c867307d506460c881d7000503c617b833b00061c944b7847b12e214dc4bc8bbd01e212dc47d8e6312d107b660e890083971c8c614419180061c9c001875b15d61c94246873115d22d0444a8404826f1c8c45c40e9912a03a2098c0030d8e000c391901d00061c943ad8c370c761c546a282bb0e4e03a62468731080900963a0872b1d39000e012848d000635244b74003804a1b5c4b8897f0a6e11ec2b6800305ba03a453e881d0e8a1d0466687d30a16143421780e505ce284c40f8667067a3a1c2f2877681d325c429b885111b21ccc28182f701d1000e4b8897f0ada11ec29b805f10a2236439982f7000603c649a80e9859628ca001c9710a6e25fc46c848d0e6608bc43d88510ada11ec01286d7096e1d8464482d1075a25a471080030b6e23ac0988cca80bf29f440e87450e823334285850d026e10bc594402592e225fc2468537004a0cec02f80f1023203a42f6819111da072c42a89790ce607fc731872b079506464b880250676017c07880e9091a046439a897f0a6e33143a08d93062a123408c88df11c621544418979177a1a644c58e6303d903a624681190e6a25bc4bf87311d123cfc0748ff307620644666831511be236442a8b2f15a225e425b8cf51fa20e4218ac8150d3906464bf853712f21a0c0c841ff91e2220c5de8983032224da0e5c48d004a03c408c873500be25c429b894f1a82190c70040f181e218a474140f1891a009407887310eda1c4c66a84fd0e223a0a078c731059e1db40ff405f8396017c31b903880bf00944b887310a6e017c47688eb10aa) (q (ReplayFast.packedGroup 6 0xb2c097815d8e3621244be412f92d225d402f801f12fe04145598ab10ca600fc3b6410592d604642cc896e814b1c744be405f801625f402b805f0c7600944a784d912462acc00f82cb1a81017e005897d000625ac4ba800b003a007c02f87eb12fa0294558875b12fe041443e88eb025e25dc394896f12e625c44bf80c1004a253c2b6896911f61d140ae815b0d163412082c97f004a253c4be801f11b604144b989690bb225c4344831f0aea0f7a082c8db12fe007400f87eb12fa3fcc394896f12e61a2c06785270ada29d447d8745123225a447688f1113a220c40c84c5089d033e00f8970814b0b2c02fc9350016025c4be401f803e000c4b580a50a86007c0528c0500be24d2052c01f0e6213ac05280cf0d2a2a9a067c0a5019e06bc10840cf814a13ac46140a592f20294067896e814b085427580a512fe00944a78d7d006624d47778ac8819f04144b4821509d602944bf850508a625b4275801f0e6202940128c31019e24d404b86291e623b6c397829117f9033e06784eb003e1cc405280251dde3c0c01580f503521cba229c5ed004a253c6b68b791a962c42082c105042b3a0c00f4211803e1cc402f8e888353137c7778f03035230c4165860714ee118c1088215030a173c0e48e0c884725b419d897712ea25e44b484811cd9101604286e285bf25ac2918970808b120471284bc804b1cb43938025008906460058f72814f25f4005897f1eea3dec4af82df1ee5009630e872b0e6206440538423004a34943b68c5d1cd20f8e4bb873107c610bc22543e392fe25bc452856d198a23b444e8b9d0b4619cc20240258322108c1f1802512e10f8e31d8a06804b25fc4b7856d0c76029c21183e315460b3c559802487c7108c31d80a707c61364588844b812e24d21f1c4230c76170405383e305962d246d2853d05420c2437143e3814e25fc4b7856d004b025c4a1802514be0f8a053c731084618743148f8b0e56029c80e41918896108c60281908897108c275805f0c3a23a4225872b1d35112e21182cb08963abc7cc81a107220a7a225c02b0b3d10be362897c88471c84203440b88f615b457889371f5a23f2204c52315e21a645c68982880f015c4be404f92fe148c2b682cf0b1619345e085b712da30940278906880b0df47bc843713690636382818d0326246420288c7080e207c2ec8974880f231c53e848709121ddc4bf856d155a1d044ba86ab107e253a202c8c714fa071c319897f0ada201c3a04403856a390c6d243f38592141c642902c87e307344438abf00e90fae37b85f3168d0f860418fe68797232446388db14fa32443a043bd849a2ca21dbc89917910ece38382bb166a3eea1c2c8c714fa233c44f838480df11bc26e806e8723366c1b884910bfd0e1634c8acf07122c9430885e50ef90d8e3d18a9902dd0d4627682c90db5069632281a4868f11bc3af8b5e80a3014428443438dda1714377433d827e161a198c001139d0c5658e8cf505c10c0e561850885c338243d187b285a7300414f42d18bb220042af407f89e201fc535411589e2192c08a42af9c1a317a14bcf331d4109de1578e7084eb18ac1cf80a91ff60d8c7c18346844f2b5c06682268197032c25185fe84cf176c6bb41ff9cea1e920dac531036907a643f88df11da099a0f2c3711095072e6a88627035215620dac86d080d056626e8158805f00bc358823c82b30e7c3188f30825b1cac4f3411581ae3edc01e40e787c214ac28540cd91a2220c4638a7d09c9025e4ba800312d6017c1418969019a136419d896d0712039c4bf8115129e350404b885f11d613042c08744822b045408dc72d12dd0456073897f00be000c4b580cd09b225b419d84f311f625a44ba897109022fec2d38b331b46217c5978159012e23b46668b2881cf000c4b580cd09b225b402f896912ea25c4392896f17f6217c08d80e6819b033408a89230d8d0456096805f0e6225fc00a894f12d2007408a896f12e20ee4395805f12e215b44ba8919000625ac4bb8dd70f1a178435081b711e20f7c43b8bd3110625b4181807d087216cc47d4115825a017c4bf8015022904be44d88eb0fe104b6066805f0e62192461188ae819b03340eb897e819b25e4398800312d625d402f89710e7a2a9c3b68d2512d2116c444896d1a7a190c48c8ab11a7a136439e8cf9019a04ba082c4eb118602943348a6080bf02944bf805f00ae13ac3988aa71186072a02fc97500ae13ac3c887671b5229244b98cf9123225a4008805f1fe613ac3b387170576064c2ec80a512fe1ca4395896f129e025c13c888b0fd2226c3fe81e518c22064405881f036a31bc58f405f8ece36a45248969123213ac67c80110e2e0aec3c889730326176436b80a512fe3fcc345872b129e025c18d831d0fd2226c0f48c610685015e4b58003825a25e4740810500be12340968003014a25fc02b904912f2033c08c817712dd015e02f82cb03fe1cc4246812d0006029413a86290c0e170c6ed85c900ae25bc39a827712d9015e31482cb0e5a1ca402b8df30a3d09de02f82cb0c52000c052897f0a5a09dc2bd8e0110be1d145458aec84eb04b44bc848d023225bc02f82cb020a04b44b18e510352398400180a512fe246447d896912ea35840bb84df0e320b843a187410ce60c642b3897708ae132c395827484ef017c54688db0da1) (ReplayFast.packedGroup 6 0x15426c800b00be25f43b68a651d01017e02a800b1332022400c825f0e3e1c741cb8ac10c520d5c75e837d019e25fc4b7856d001625a466383b515210166005897880af015c02c82cf00aa08444b540598082007c012894f1a82015e02b83b10c0601040d440578c06002c02c805712fa017c03e8ee90b3501f602080570c06017c012897d0016033c00f8e7d0e4a25bc29389690306015400f85c100fa0f245b0405f80aa1364020801f004a253c4618d250352350202bc055010e015a02cc05500160104012898109c6315c796871b00161c8c63b405580aa007c012894f00be04644b7873500b209e400580cf012e25fc653896b043e25d429188ed108617645f8896c812f015410a896a80bf01544b5821500bd015e38d805680bf405c02b4059808224d202ac041126a002c4bc8025129e017c02c8ee9019e0154392896f012e31744b6896909022fec42689730bb21bd202ac05f00b202247748055195e25fc00580cf0ada117c4b44097819e007c012894f0e4a25bc3ac897d0676149c0008f9a81133ba416c801b0111017e02c8ee900be006c4ba8089859e002c31b825880bf0b644ba405b99d20f7a02cc04f00af00944a7801f00823502027c7230e360f3c005c0af0016013c3ad862f1dca34f4574831e809f00944a78041003e3504636800b801602bc0278055808225f4774844a809f007c0278041035d013e0578ee50eb6015426c8da9009d01560578ee51846192402f804f812e010602082d700aa002c1d6897d009e015a02ac04105ae016c02a8bc700b214cc1ce40598082016c02a858b05ae2f1c77580b112f2033c00f8025023225bc02c800312fa1d644bf856d03ea029c66281b311da2934597808f1b16384202cc04105ae01545e380b11ed5015602d80cf009e04644b780550a4625aa02ac05b009e04644b7804112f2007c02a87a9167a043c001897d0eb205dc4bf4055809e02c402a897d000631da02ac05b00aa194c027811912de02c40208979015a033c00f8059131626044c6808b03da0a3c6e78e7b011e102202cc04f12f2016c08c896f0082033c4ba896b020a1abc4bf851112d9015632180b114c5013e020801f01b60dda020c04f00b6010416a805500b2022405b80b11dcd02de108843e80b30154027800b0cba101a02ac04f01620154005897d15463fca02ac0b100b601544bf80591bca23b444e80410f590226027804100361af202cc01f0675015602780b1193e1c6c4b186ce809f02c4027897d00aa016461b8ff280b3016c0588041009e25f402a805f12fe007c012833b1bca23b444e897700b225d43508435041a199433c81b319b6293422b8beb080a17ec6258fcd1cbe16ac75b87e307ee147a02cc63b15750156027897d000602c400f8c7700aa1db405b8089003e013c02a876d00b600944be80030162010463b82cb07c63b5c0ec80588113016c4ba40558e4a25bc067804100b602c400f812f0845013e02d89750e3e25bc02a8759009e002c01f808880ab013c16580b10e3e25bc020805b0016007c5588422809f02c400583970e3e10bc020c04f0c8201541658ed710de101c005804080ab013c32082d51f2a29ec0d38c69080d013e027805b13b602c47fa805b01620642027c05b016230a40678025129e113c4b78291091a000c291847b12fa002c1cb82cb009e100c02a816d1c86115c18c814f0e360cac4bf823f0ada087c74588eb0502310c43281010a16038c19b842b1429013e165800312fa002c4b780cf00b6007c6038c590eb2329c4bf821f11da23c4441804f12f1113e0589006852302c4227846309de2bac58886471efe022605883970596141402d8c29019e007c012897f0ada087c476889d0c1a182c0d9837d149a115c7e6814f0b5210dc044829088c702c44d0899d080e002c7b4444f9f2a25aa21fc11912de007c16f80cf023225bc4bf856d12d6087c47688f110aa220c693843e816302c4227801f05961c8c38e8984889f1c74227445f8d32087c4768df112d9113e391844f016e016c00f87230eda0b2c22f821100bd117e391844e88a729d4228444f92fa007c19d805b12fe0a0c06789750e5225bc293896d12d22fec59781e8886b033c4b7805b12ea23b4597896d17f625a21cec08309e60b5c52e801f06ee00941e8857105463adc257410f933e32e45ec40b18e3a101a057c00b080d016e05780b100b602bc005810f0b421c7c1ce842f8e3625fc067896f0ada1d04478888312d6148c66743df886a1494287439d8c52009438e84d90e360e82087c0af001625e43ff80ae816f1364575405b80b625b2057c05b12da0e7400f83df0c6e00741658663015e043c3aa84d91562132c3a789b2815f02dc1ef8637003e25f42178729015d0f7e3d480b7003e0b2c76b8ab3021e1db21cec5a112fa000c02d89970596221202dc0b700b63e9c1ce405b873a1c9400f805b0c521a321cec39d003e0b2c05b87230e3a25f43b68e1b1d050e761ce80b714c50e764b7805b072e18a476b839d0fda023c5c6897f0e360f3a1cec02506321d3c4bf8fcd16620df475e431f8c5e0e72148c8870a7a369210ac0030bed084600f808709b22ada0d7c0251f9d025e392896f003e25c448c897512d224d44b6809717f625f4431800b0eb22d444bc8cf3103623ea0d4c935012e17da097c05f12f2))))) (q (q (q (ReplayFast.packedGroup 6 0x23ec6548141000e004e0c8896c800f0aec49a8141195204d416080a512ea000c4b48013047e25e40aa8701119e231c44f8b2b000e0cd45f3813d0e460e144bf401392f223ec157896d1bde1c044bb88c9119e231c5a8889f14fa2cac003833517ce025401e80130b0615e469a4013827a203447d80490f26004c1dd86d9164a18442f281b30efa3d0c126874312fd025609e880d084201243c9801307761b6459286110bca1df412687430e4625fa024c08f0f7a1e8c04a869b04fa012430881b3048e093415b82f10e86253c192897e800f1bdc240860b176e1a644bf4003926a0b0447d8ca9014a050415d800700060364157896c81b313dc00b80d9007a076c1a4822b01fa0dbc4b587d9169e2d1a115c4b10dee1bec240835706de32bc55341db88ca0f7432280fd92e625e40ed897f0e3603f20edc97512e625e444c8b04800f050449a82c111f613dc65480a512ea25e41be8c7312da001c142822b03b60d72142c48109662f4469a422b800e0dbc4b98349014a25d42ec8935146e0a146884007814a25d46548141126a0b0447d837d18e625b41c584f7002e25e44b5870108f223244678a8d116a001c2ec86050bca25cc32281db07b60d242268495168e08ac2088064800f25e40a08935058223ec003837d18e60d5a003c0a512ea050449a82c111f60df4639870111922a344b6896b08f20e2c1d8827d04f60a1c0038497168e209c206835b06ef1a0c3388d0a86bb2a0c553435792da25ac23c8d10869f09ec573402f8c4e00ba19bc57316050cc67718484855711ec5444277855609da03fc0b300fd05861648160865714142d6431f8a0a1582189c5050e5d0bf628285a88013141400442fb8a0a0fea16dc50507f10b6628283f485af14141fe40fb8a0a03ea079c0f312dd0b562a6896e859f15444b740ef81de25ba165c54f12dd0a9e2c7896e852716244b742918a9625ba147c54712dd0a362a2896e84df0fbc4b74269801a185a06bc4f101ad097e01483cc81eb03d423b4259978a041204dc4db0135095e1a09012846f1d5479e402189d20082113c63f1fa5039e23d80e6843f0b0c5b24215859221aa108c2fd07a505263188148841b18ac58742058c560f5a0fac6b71d4107662ae813882af0d0435a412f995204ba001cca9126a0b0447d8141032225b40e18017014a25d415d8ef912fe3584158831904ae310c10280030c8a25bc1ae897282ab02944ba83b712ed054e00b84f701b2054a052c2bb195224d40aa897f014a055c38088c714fa3ff43a141578d26303c67740a58e02232434e8001014905560e38e57129e1c0446480010bed054e0e3801702a9050665482bb126a0b044b888fb03b225d40e3814112f21c044638a7d165633dc4b6833b02a625fc392896f147e395c2408bf912e6253c1be82790d823f944bb415399ee25b40e38ba712ee2abc047809d1e4e387c2604141995224d40ec8975038e0b0447d8c0f1a621adc799896d067625fc7a0814102ae25f2061cebf02a6030a0f6c71d1bc907660ec8701118e29f40f6897d0e3633644bf41ed83b224d44b88701118e29f446482c10e6200044a7872712fe089c39683b883b324d438088cf113e232454682c111f60aec2b3833b1a7202844b584d306fa06fc0ec897d05da0a3424b82b50dee30820ecc567126a0cec16088fb0142134c1be8701119e227c38d897f173a337a0dfc96b12e20b7c29b8d2112dd06a628f896e82d70c8c4a7415786320c8c198894e82ab18e40d4826f0a31050665482bb02823e244ba41418e3605044bf41478e020e244638b2b1ae21f5435586ad037d050647389711b12337a02cc64b1f6e005c0ec897102d625b40a3833b0e02231c4688b2b1106016422684670b7200f40ab809d185a05040aa4059802e192c02c83db00720df45ee885a83b3192c7db801701b211bc64a87651ab200f20d7c323056506a60e38313046e23cc627419198be38340e180c28083192c7db875f0081063e2238e6f20961b52061c0a1059a0ad202acaf700a9000e00180c28307000c27f417780063d9a0b6c0031179053e0018770826b000c6cc413180060b6a097c0031259048e001897a8233000c3b74115800627ca088c00313f1043e001876a820b000c4ff40db80061402067c003136d02de00189a48163000c4a440af8006243a053c0030cad025e001864e8117000c4f0408980061962043c0030ca101f6001865480bf003c02f4073895a29ac1ba405f8a122c4c255401f803e3d5a02cc64b1f69015e0018a7e80ab01cc7c7404f9b6604445fb4041802e192c166872508de13dc2cb80d90baa17341ee8123083a04542b14025892a125c034869e803f204c20e83e11c9a0a9c6cd8eb68017376433740038082007c012894f00aa000c2718c57009e3502001c057019e123402f811912de148c02a8041003e000c4ba808b00b2102c0d4897e8007015c001897d00aa04d4167805f00161c6c05b405f80aa266480b8057078a000c4be800b0e3e25bc4bc800b000625f438e8397008224d4067852308f6010444a848d004a253c13c88fb0ec225a448c806b0bfa3eb442b845b069e063c2b5856f116a2d4436f82fb04d1015e4b5805500be015c3aa8131086e29043738757074e0e940548ffb1e323b6c149870d1e19015e02b897480bf016402b8975003e) (ReplayFast.packedGroup 6 0x1c7438d8d81005600fc2aa812300a6156c3848223059614844b8897f0387234444188c714fa15b4066897312ee1d04200815b11f500fe38e871b007e25fa02dc56d1bc900fe657812300561c8402d803f0e12360446388d114fa220c4b9896912ee23ec4b8894f17da15b455686a71a1e056c0aac67d1a09016e02d87211b02048c015804d1cd613540428c31094e059c06d85cf0ace38340aa81991e5105566808db90742055400781cd014d066652980f599de1d0206dc41901e9016e6578721024600ac0d1897f1b02066406d84a9010a060c02d8db906e20e8400782fb0c4e002438482330861016e4bb897312d219f433d896d12e20cec02d894e834732bc091802b009a066638488c714fa25fc0b8c97712da30cc4bc40fb955a293c4d640cb8106032a07bc50706160dc418884ac80571c6c09180f71fd6068c2ae802b05761c840e18caf01f6066418c817083330acc73980a9007a391c181800f0946131c1f6417192e205c44bf40fb8052066425683651ff62c8c7c7814b01f5070e15d81230056079418c82b3011e070c65741e586763dbc4bf41c3867625b442e8caa81ef068c2ae8083024629c40c381e5095a0d244b98f6d19bd032e1b58448805735ec07b81231fd600ac0d3809798b6337a015c1a3005200ac15d81231fd6008400d81fb01ee28c404b80cb1e05025e00d8097040e080c0e18cdc83f703dc09182bb1b020a7c38e89771fd6069c62d41a382460aec2838d8105420a7c042802d03463faa07bc5550eca3c8c2aa8c0d0e361c746578765057600a4015846d04be008439d84d501ee07ec11581f3007507ee3b2873b0e36082c01d81fb0daa098c74a41fb8dd61bc40fd807c840f006c04b8206851f1c040914287827e389a142c56d109d09862b78a1284b33c243db424f86c23ec2123c8ad0995085e2708e0d042e105a040cf0301020afa10bc4e11e8d07c626b8cb110260e7c60c801907aa106c21e847483df0a346e1406380c627f20f5cf551e1217ba0aac00f1dde2cfc1098f028287282c3168fbc81d333c457640e18a5e03840748494827b317c5f784d50bd630c46dc84cb1d460eac23485ce81930a4c2c88e0d0b2a164c5f784d50bd6129c6dc8b17027a406c0e48313148a068410b40478b2208fa01dc46900761d9439d871b0e42141c1868fcd008e092c139807d1a760554378404788d200ec16382b10566011c64b8d3b03de0322023c2c708d207c40f58047019322a42e985cd0192050a120c1c30eca141c163846d175a0ac211fc7650e76135473584a7024a040c58b802108de0f0c54d41039cd6049426a8765099e31cc08180ba82af055c5f142399e66303c746803d08d23d8c37742378c4e3ccc6078fe91d1a2d8c7f883a31dfd02ae3138bef01722d2c6a8823b0ee600b415f90291a52127c05581c704e600f479984690ddd08ae15181430ba63a4c195420b861a0a6410586331c620b140d6420ba00615620fac4d50bc6129c618803d1e66064422e81cf19c63cbc14d8e17000e30f20f9c03b08d21ae437886eb047218cc13941db85922d0a0dcc83711890646313845c82cb0a3c148802c82ab3e84221841e823b179c08e40ef81de06a20a7c34506fd04762f4806481c7203c47682eb05d2038c070866104161e5c3a4857f0f45040e12f8506820311ec285810107ce0d6c0818de680ab204c1b484db102636b420e831f15f604740d08054827b2d845378d38822b071c369411188f6046a07ec56d03d103de1b88491161103a6074885081e3355c19081cf02620ac206ccf1b15e618cc0e38fcd015207cc5b98f2f1ff5035e1648dcd000e39540508c3b07e1029626b84a880af24d4391871b0e4e03c406c82370e963fd406c8f1b15a6015c6d981f50c4e035c0e78b590f123dda02bcad301b237343aa80f700ae3cec15c8f390c4a053c59f81a1098e00f41098f0f054a3c1c78188aa80af03646e68f1b0eaa06cc0e7803d0152134c30c85fb030e03f402b80a481ef03643aa83a70c4a134c15680790336053a078c71b0e4624d40788ff5079e035e36480d71fd103c6391871b1fea24d40788f1b01ee27ea07ec0a51f7e24ac4c78a55121903de35b8fe90c4e3a342fc8b591fe20efc7bb40d78876035a078cf4b06521d4c3a783270e361c8c7fa8ed1079e3fa431380f680b7176c24087011192231c6888865165620ec1408d331a322dec02d40d99e961b243aa80f08117045408886710115035e7ac862716b214a2052c259122101661c7882b105e1ddc0dc8784809317843518a7280832bbc14b4017814228342228d36802718c41d440079caa09846e64003926a050465482c111f6004c0a08ca9014a25d449a82c111f6000c00382bb096201244b4864b002e201427b846f07ba0ebc223839511ae01647d2834912fa01044bf80d901fa04f406b8eaf196d04f64b586150a7103f607e896b10ba288a09ac1650522173a07ec4f701ae0a3465b40d98af61c0446480958002046c4a74049828232a40528975126a0b0447d8003000e04d436b85af0e02233c4638b51113e29f4595804912fe025437b8801049e0d8c2c28c49188902565c18be70ff204f46d7836280932edc39184810e4e3f72003c37d18e62014120896c800724d416088fb014a25d40a0800312d2001c1be838918e625b2003c9350582)) (q (ReplayFast.packedGroup 6 0x227c53e8c5f0c1a200402c858680a71374315805280b3000c02c89a913ee27bc031894d122611ec2f0904717023b7453c852b04f609f41978cd080b312c46e9897912d625dc4ba893511f611ec2f087031502411c76e88cf109e0aa409f8a7904fa227c19780588157008404b872101561c74091800301760024061897f12da374c4bc896b12ee253c4ba89190e0211e42f08da317a2233c6888a790b0a227c140838b1a3e1832061c6451f9502ee15d862b200632a47f58b5907e600a476c40ab824625fc38e81fa812704fc1de408b8526132a029c39f1e61013620784111755008638e8020805711ec549402192ee25fc010872118b625e40158122806718b47aa85ef04ca0452015c9690d2e16bc004896b129e1c0446488cf118e227c53e86751c061d047048319005600cc49a86771b9a3fac47d8caf08f615fc682803f8a5e15da015c13f063212c40e985ef12ea17846308fbb1aba1df423d827f117500860918701118e29f40b88cae802b0d2c1f38381067d0026091871b0042002449a897f0e42253c00a8971028200ac38288c714fa32bc2b687410d263d5401f40478e5625da01fc71d00b500ae38d897f024632bc390802b001200840a08cd312e224d44b9894f051e3dbc38e831d118e29f44648ae1050a3c4c13c80f51bca25dc0c68d310cfa309c01f81c2805725fc38e872100420024657812302821c144638a7d010e1a4c029802b181e3f3a01fc113080100ae4bf871d004200240458caf02820792010c71b0aaa00ac3b280211cd613546188093009a00fc7518191008e1742049c55502b2361411f403f804200ac01f804d89aa155425387210eca28340868341075607d4026403f8aaa008426a84a700561d9414d834102060132010c02b0e421c74004802109da32bc01f804d05ee30f409480ab1ade089c091805d1952014c4a681f7092500fe091897f0012000c0108caf0aaa13b425383490125008601587210e3a0024010803f009a02ac65781230006014c4a689bb12ce27dc4f78705090217847e040538e0a231c53e80531bc900863b2855509d2008201fc12300121c8438e8003007e0d246578093137627940fb826713ed024e0048705118e29f401587210e3a24d4029874112e625dc34985db1eda064c0498c0f03d9024e48f8b971aed014e2bd896c807f00242aa84ad12da0174657897f00061c144638b2b14fa2324570848111f615ec5768ad112d225cc68c8ccd126a32cc049402b8aaa00ac73584d51862129c01f8a0d021a0d0401e80770392031412e80530102067c0c24053805600fc050855509aa129c50683411862043401e8e6b00ee072415a82bb018a0c8469b80c30012014c0b680cb12fd014e58b8089147900fe0158e6b0aaa13542538c3100123a8c01f8df501b6173c38e85671c1a1644029812312fe000c07f4053839e07ac09882b50562132412c403f805639ac26a8c311d4600242aa84a7007e36141b0803d0232159c091897f0006032c05d8ffb004e03dc02941199ea2132a07bc39f038206c45d040cb94ce13342b3805383761c0a01fc02b1cd613546188ea30aaa129c06d85cf0ace048c004897f00061c740cc402b824625fc0048caf0e3a05c44768ad700061c12010c46f091e175c08f84a880131c6c00485070aba048c0108f57019602b407b830d061600ac4bf894f12da25a438488c714fa00fc4b8833b15fa1f4c0a3831914e20b244ba8f1b1c6500fe6bd80218e360082018d0571bc9008601080090a0e157407b83ff0616048c0158caf0e0a231c4688a7d11061c744b9897f12ee23ec4b8894f155a15b4142815b0d4e0552010c009061e0c3401080090a0e157407b830b024600ac01f8765195e097c26a8705118e29f4595803112e625a44bf88fb129e25b418d848115a2014a052c28105ca28ec1f383e5142900fe00485070aba03dc1858123005600fc38488c714fa2cac657897312d225fc47d8979129e25b46db8e090902014e5768c7f10760e04049403f8012141c2ae80f7061e048c01584d50e3a129c618841902ce3ca42e78567033100c64bf8a4f12d9002638e871b1b0200fc0048e0700620b2c2ad805309ae12ac1b082a5033a3fec52b84cd1f1e0e6c0a682fc80a700c4165803f0012381c091802b12fe1c144638a7d1656021c4b6869318fe016c1be88dd02e100c6004803f014a00fc00480531c0e00c4091802b195e12a425682a507820d240c381190346294c02d41a391ba1a4c5298086823327dc7b689e4810f33943a0856d1359014e7038118801300fc091802b010a00240ec802d00a600c410182cb094a239400c81a309ae07c4043866c83e3135c1cf81f10c72091a101c03f00a60024091802b195e04640d1c5e30e06231c53e897f00b7016c4b8411982321cea029c085007e00240ec802d09ae1554028819d1862361401e81c904260612004c03f024600ac0d1803100120b2c2ad84a50942239400c805312fe1c144638a7d1656081c4b6863107b231fa029c1230056014a018c03117de0462004c1a30e4200fc091802b040632bc38288c714fa00244bf820786763792004cb2b14fa02143188d6520720064103824f001e00240e68b9f0466187c1be869318fa1d044dd420785ae0d7c16d420392fe07ee65781e594a605c2029c709118e29f40b88f28807f) (q (ReplayFast.packedGroup 6 0xae091802b009a2edc49a87230e4e000c032803312a609e46bb8ee3132d0196026893500061c9c3918bb708f61b1c0048fb3012e2592026c009009a269c49c800300e21c144648001060901360628003017600ac0268a2100da1c1c46480650002030c065c72b12b5030e06280030056013451080bb00da1c1c464806500022b844488a2100da1cac4a8900504a640c2032c00915c22a3444889e313261e54032406d8d6218cc0e28c03042d0196004892f16d21efc5218d79069a126c208822f00c901360268003017600ac38380c31191013600480c5000602ec50189b906f200244f1865b0dae3aac4978b690e0e23244638891151a2b8459580cb13262a5c521806d08b20134117869081971ac4228856911b9031605d802b0e022324004894b01871b5c0568d4d08a102f66a688c881230b340a9402b824600ac3918071176e1c9c391893508f63fcc0048fb3122225941608096805700ac0914071801231aa015c00900e20244015899d11fe269c3ba80a5919219e40008305134100ae0ac802b1d56029438388c90e56002405e895b0002278a05ec891017a0004802891711f225442398c70817b0024488899302d224ba015c00902b203e47f9800913ea2444160806b0e0e00ac4648965151a0aac08d4091801201c40ac84b10c0616bc36b894b128224e447b893706aa1c044678b510d1202f475586b1122a024428d8c4d06fa10944228ce3174220a470c8393065a3fea038c5af024625ac05d893512fe000c38288c91d5601e4000813100e21ac431888dd02f63a341cc81cd0d86028c0b582b281773fcc03cc00912f901c600480a5156a1c0446887c9118e2cac53e88c915c22a3455c8071124a241c4d7898900d62b1c23c8cf51b7e0d2c03c407180122ad455c80a50e02231c5958a7d119e1e2c4648a8d017601c434580df191a064c3cb8cf515a2090c3d140bd801235a2015c5db0e0e232457087950056255a05dc455032611ca055c00703a23952052c133025d01f613c857b151a2b84406886512ae2d6c03e8cff01ce17a46fc877919d20f94335883f05e1024647b891517d224da047c47b191d01e6008821f017a057c0488a1880cf348c508886880b701941f5829480131c6c00440598ad60982022c2c7034e01e472a8cec802b1ac475040098e3a048c4bf8caf008a019c00a800912d60164291870108f623244638a8d14fa12540be805a80cf048c4bf8701195e019c02286d7002a002446488c711a22a344328a7d110633344b5897112ee25cc16f80e7145e16d4066853e80cf32bc2b68059802a25c2022c71d008a048a029c78d02350116473801512fe33bc4b88ce70e810056091871d002900ee1a9834b03721e5a015c67b0cfa019c5c7402184fa1a7c1bd85f4802b25fc01080150e4232bc004896b08f600ac4ba89770bc200ec657800912d611ec390894f1546011448c863d12d22bd44b680530e0e3fac00bc4e1002d014e35088c9119e231c45d889f14fa09fc14086a5173a0e1c18e8200808b2a8c02c402b8e4200246a8862717c6014c0c38239069232bc001896b12ee253c49a847b04f200ac4b687ab11f6340c0358e0e805724d45f18349030e15ec54e847b151a2b8443289570932309c07382f9023900560108009002a30a4657872112d6253c23d802b0077000c7e38a5080570a0c4ba89770d4200244b5847b12e630a43b2804512da023c383802b08de13746188017026e02ac7f5402b92ea25cc38382bb12ee00244b58c290eca25a41aa8b0b0a761cdc283889b007600ac1d9824116d9023e350847b1192233c46380a511222a34434889f1076159c33d8281173a317c1be88fb0996137433e8969004a290c1c1852f03160652022c6a10af62a1c1c6838b014a1c1c15d8415011e2bb40228b2f04fe0a0447685a4814b232446388a310d229f441d874906360c7405240ab975a39ca00bcdcd0592005a03ec47b0a5e3d3a015c07d049500560048721195e02ac010801502b232bc39086d70b5e002481d80d71fd61c1c46488cf151a2d444b5897712e625a448c88fb08f600ac1aa8499189a19f40348dfe802b32bc3908009002a02ae4b5897712e624d44a7800308f6176c04bc279141d00560108caf0e421d94004903b12d625dc4b9894f12da11ec2ed857b002a0c6404b82bb1fd608d46b281f3161625a204bc31d063611ec3818e99119209fc17388651146144c32f80a4802b25cc010903b123215ec2ed800912d611ec4a78765002a0aec16180970a76217c47584b915da1d241be808f0d261a9c354862517420acc46e88871f9a2bbc4b4805d02562c2c24c8be105ee215433e867b0502038a04bc34906aa25a4237863100261bac30d8210802b15ec2ed847b0e063a6446488c711a20a044488a7d165619ec3a484b90d260df446e896906aa005452180e10315018e60781c70d26410c15c405996b21562029caa3039500ce4d085db13390086091871d0042025c055805300661c8426e806310ce25fc6548dd3044225d4381884f00b2233a031c0330156008426e809700a625e405d8feb12fe374c031897481770fcc10a836d1c55018e381884f119e25dc02cc567113e2a3c5e440338156025c010800901861c742f6803312fe000c1d8897512f2374c25885af15021c0c4278977027e233c46385670bc2) (ReplayFast.packedGroup 6 0xc404d80c9006e009c0968027000a00c400480db0136032419185ee804f0014018800901b6026c06480370c4e165450b80d3013e2dbc098802701520ad2013c09f026202a40e682b302960234014802706e606ac30040d38162038c4a7409f92fe1c144638a7d15fe1a4c6048742806f165401b8627144213840b1809f042e3d6c2fd801d02fe034c7508e45024e04742e840c9800a189c5a68f33007a3a147b080050c4e055c377409b89aa30c43138b4d1e6600f451e8b731aae035c08b809b0c4e096c7b08d570c3e2d4c6a886ef035608ec2e580c88137189c5a6803d1ec23ccc1a1809a8013048c06d8009025e25fc063c97512da031c4b4412f81b6001449a807917de04ba004c9350012036c03c812f8dae047a004c009020a00c2096c131025702a40d7405389ba30c2004c97f126a25d4096812b00a6036c018800500f2002416e872b012723ec48c8bb1119e231c44f8a7d0125002636b80ad00120206019896a801313840408b611a720284004872b031e38342de85bf04d904b609580db006201e436b812d023f1c14464811f12d504b600280090aa6155c113412b926a001406d812b00f204b4296847b177223ea096cbef12d504ae01884dd000a18f402980a1161a00f419082b91a6e098c12a834282532e4c00881b7048a1842036c06d0871047e54684bf10b1041626a8c3081c702dc07187d7015d03ae3818abd119e231c180889f14fa3d7421940c795c638b2004c4d5094e0dc46dc85eb027a16440048b1705b203aa026c0c7009a254a075c6b30cde086480d409392ee1784400809280a7014c09140db81d6048a029c705126a01e406d88c88063048c4b880310dae03ac08280790c06014a088cd4d127104164bf800500622fd405c80eb01ce189c2b68705118e29f43a086930b623fa2075c0790236037638288c9126a036e000894e809b14b423d8705009a2dfa029c7051192033454689a900a62532066c52711a2220c4638a7d15ae15b43a08ccd019a358c45883cb03d1035e30981811aa100c6018812280a712dc6a64031806200142f6805313de26a406b89d9020a253453487051ad6259c4648a8d11b6214c399822f0512036c4fb8fed00ce30d206dc6d70cb614d420781110929014e4b8803101b625ac03c8705126a232446d85370e66231c53e88d11106358c0668a8d11460b7414489750e5625dc80585e10d421e3402940db81b61c1446488db126a03747e4807881bb0384000895280a722ec0298b2908fa20e412483e881b724fc06d80c712b100c6018812280a7322421c403192fe25c40188d41129e1c144638a7d0e56037406f805301e9037608d88c714fa232446d856d0a4e1d044bb8e9d019a324203dc52703fd00c649a897f00f201ec38288c714fa232446d8001006229f439582068063094c4ac8453006101ee49a8079000a039c06e80c7129e047c1b883690c7e2d5c2098ffb04e200b403d80ea81bb18fc1b784d71a1a03740d28a85005a0af40fc8d82823f18fc2fc4093962a319c04988d4823b1b942e74005800a048a064c2f51a7e17aa004c009019104660048d4680ab002402a411780120c4a08ac0091d6d044e0048aa6821f002430a410d80120de2082c0091391040e00481d481ff00247c340f9801229b207bc0090fc503d600489f481cf002408740e380120412070c009134d037e00489ec81b700244eb40d78012280a065c0091325031600489b88187002418b40bd801224ba04ac00912c90016004800513c63fcc54e8009000a278c4a080010195001600280478e4602ea010cf4b08d20cc2002c00900f2001438188c9008e253400080211f25011e38188c9008e025449a4047814a253c33c8046800b01e454e80051286000433c812d12b9029638188c714fa233c44f8097060221c204bc68b0bb22004344855f1a0a2e2a002c0790d8e25cc1bb800480e30a342e78117035211442208bb5094d0016002889700f100163828079000a24d44648001032e27044b04023965629f4240857b19ca2b4467a8ccd1161001649a8005004501b65958a7d090201b41438a4e804700244f18ff3124a008c0654005926a00140048a03126219e44fb802300431cac4b34005926a008424680790c061a2c34487031192236c643879b104a1e7c3fd87e7118e29f4467878b15c2224448c8193048609ac0f181bd000a0d3c2ef8b9506b101b653e802b0fb63392035c46f0c6208f2015cb2b14fa12045278ce519ea1fe412888b080430024015802102ed019e23d8066809b12fc4644021801200ac6288973009a01e40018020809b00242c6802b8056048a010c70511922a345708020805700ac0a0804c80b70cdc380404d92d600240158935009a278c4e68a690c3a256a026c70511922b84546893500f20086345802100b6013438240218e0a232437c86fb0041016e37b85df0bba037c02d402b8056048a010c891151a236c3ca88690d16205c01040658b0a3dbc09d8c44805700ac4ce89390012269c05287008057002449a802b13c61b5c03280ad00061c1446480011a9a01aa032c00913c6241c032870080d7046c4ad4065919200044ad8a8d00d6216408d402b926a000c015806500f1013646487950099019638188c90f2a25d42ec804d8d162ae4344879719d6344413e869f051628da019c0bd0e01)))) (q (q (ReplayFast.packedGroup 6 0x4480e8009008a2fd42288049011e043c68a834900450126004804500c625fa022c0111d0500ee00180568023002401d8347002100be5ac800080471c144648a8d00a50066011896c8023000401d846f001218c40ac80490022011400c870511922a34025802f16b2314c10281731aca00b41fb8051011e043c5f1834900a712544b5405182ca0a9c077404b801200ec7f9804908de18c435886fd1d1a307c03586e0808b0004004803b08de18c427b82c902e6130c0b1809d01aa01d41cc820d0859004602484e90022011400c8149022e13a42378631051a01c402882a716e5012600081c7058e004a022c00108de18c42748f5302f60734028800f1d5e399460f401180022fd43188091002100ee001800900ae000407380090c6200ec02287051192231c5468a7d00923fcc7ac8be316b20d247258d9d077e40043498fe8809318c43588eab0dfa3a3437686eb04e611ac1188f14808b039c0048631073e1f147f98a0b1e22091a01dc0e700122fd47f980010c621ac40bd86fd039a0e64375800f078e0efc255401181060b242618886801301e4008800903ad009e5ae8000804300cc4d1400980f2019c03080950012009c0088723004216bc36b8bb712ea1c1c4638b2b119e227c5a88977123225b44b488fb0d4a0e242bc857d1725009e0088723012a0024033863d17de02340088bb712ea1c1c4648a8d118e2cac467889f011e25ac296849712ee24644b688fb0d4a15e42be8068804300445db89750e0625dc4b8896d0cfe178402540098022009c0048011012a009c02287230dae2edc4a789750e0e232454688c7009225dc4b5810f12d21784340847b0a8200ec24a40098ebe008400440458b261d7c0294027812a019c0088723176e1c0c46488cf11a2236c44f87c9110625d40228061129e23ec4b88deb12ee24640138968808b1c0c467889f1192219446d8a8d0bda1c8c36b8bb7076218f45038049008a25ac296847b092e15044308971092a08bc4bb8919081e1e643528059020101160228000812b019c00880ad0dae2edc0308081011700041648a711b02020c0d081151b4a01be2568369013101a603487a4809300cc47f402780921a9401340678d8e0042029c05300dd0196000808314e2360411d8efc80c32a8c000401180f225fc0088061129e25e41048702802325fc4ba806100ca00444a78977021e03aa032c6d700c2022c2f6865b0022253c4b5810f08f62af438182ff060223244638ad70a6a29f40da80c100ca3d7407282e300ce1e9a008c00101162a8c36b8bef0002018438188c714fa0304467889f16a21e2c56b808b129e031c48c896900ca3d740f3803511f61fec0088031025208a44b8837d0c121354631884e80c3042c4bf806112e90236552800080c31144030407d82f20bba030c703118e29f4467889f1192236c546807d0b5e0184046897711aa2c544b5824d067210ca046c703119e231c44f8a7d1bca25dc2f088d5162a200419e407d92fe11444ba8061129e25c44bb896b0a6e03aa030c0010dae022c03085af03de0a34606807d0e0a233c463878b16a2227c04689ef132a244c4dd8389154624c400880bf077604a421484271ae102360008061051a303404581ef00fa1b5c55189750e0a231c53e88cf16a216bc4a78f5d12da246447d89691676013c1c48b9280c325fc4ba80610e0a231c53e90010d420782030c45101161c0c03088c9119e231c46d88a3113e29f46f289770d4217845ce88d5162a20044b88969027e09341c18785006a1e8c42087f507d205d434084391bd6083a03dcac9000100c6001803080c300041b7810900f61182028c00109d20142012c47b0a5a216441d8061004901f626a828d095201f4253408b80f2253c44b897f12ea02944b9407d852630c40458fc5035211445da826f029d01ee16a81388063149c07e400592ea25cc4a7897f12e21c0446488cf118e227c53e868b0061000e1418001824624d403c80030e062324000894f0e56001480e407787460262032c31d1715018e56980630d262dc2031c39f0c562e7c13a84d2809f1614245404d81fe031406f80cb007b01940a340058246000c0024039812e00de1808b908063236c6f587d305a100160918079000a1c9c06e40298a4e266a013c01100f50026082804e800b00a4013800901b600140188037007200f4098897f0246347475c88c706322cac074403d8c4e2bfc5058c3f00c625fa01cc08f019e031449d8901132e14b45dc4037806200240148027000a189c06d80ad006e25fc09180050dae347446488c714fa2cac01c80c519ca02d463f4039823e044201bcaff14160b3461f8c4e806300a406d86d7006224d403c804d006d00c6013802912fe002406d8005006200f449a80050c4e1b5c06b85f90692048c04780390e0a025406280e101ea02f403e88c8807b189c03b403181b600c40048091000a11bc0178116806f00dc4a74039809a24e449d852d153d00de05880af0fae02da014c005004e00243138031005200dc01e8323007204c426182b30bf20da4051403980722fd40a1403d800a00240188027005200dc07886271e6600f42348189046e17e201bc00500122fd4013862701b600dc03bcaff0d72050a01bc0d7022d00a63138bf509da2d2c6a88269013208e403b81631e01009e002800901b6) (ReplayFast.packedGroup 6 0x740078009004e0dc400d803c801f0114024803b1a6207340d64001801e000400580ad000a1c9c4bf8701118e234453e888312e2001c01080870db2396a007c04705ee003c00a8025000a011c00c800b004e029c03d40258016040c29382ec802b0014023803700560b5425683710011003e0028045001600543958a62800301340038029009e014c0058005001a003c411800112fe0c64012872b05ee374c71d404f809a014c0058005009e0bdc17680f90ce61cac3b4404d80a6002c026802b004e014460a80a7059e01ea029c00b13820012005c0050e4e002a000c0ab0001014602a8000809f3f6c000404d820e0002025ce13000101260f380008007000c11240479b020002022ca710001010e777800080833eac000403d8306000201dce55000100e60018ec6806f366c0004035810a0002015c0830001009614f800080470a94000401f8542000200ec307000100661848000802b069c000400d85920002005c07912fe0014009800b002a000431385fb001a08e200ac0010026002c3138b59002a0184012400b800200640038015000a004c03086d7015a0b241a8800b01560bcc4114019800e00540098001000a018436b80ad0032002c6c082f70722006e29082ec803300041648055015600a41694015802600140008c5303b5004e0048078801b0c8c7d540098c3a0012003c11b000b0024002800d1fd601e4003872312ee0184808400d801a25e40ae8004801b001436b800d176e01e4008c96b015a00ca007c4d100010036001800d000e001402b808a801b00040038005176e069c083800d01c2335c23d8d66801b00040068007020e02b40028bb71a020bdc17680210ce614b475a400d80022a8c003c047000b002415d800d000a3fac4bf8079001e25e44b58011129e004c0038000802725b423c87011192231c46d8a7d16560c52008c00f12d600344bc807912fe25d4008896d0e022f4446488c70b0a160c46d8a7d05c2253a008c0050031003e0008009000a3fac15d808314e2360411d81150186048400780271df6007401d400f800200240028feb0106003415d8887002202240074011800200240028feb1b0229c411d80c30242045404182bb09e22f5425783d1001f130c00f400580020014007801119ae340407b81251b42004c1b98c12802700045658010801f00040048005057600440d38cd71596340450480850036003c24180c2800b001403c8001001a3d647414005800200340028011034e335c02e85ff0692004c37f896b168e11ec7dc8479021a19cc0ef40138e022324546896b037e1272008c00d0225001600080ad0022041c059807f12fe0014026400d8002005400482bb1f123fac00680130c4e00bc5a48023003a00ac11a804104ee058c0b08043005a01d41b38be2805700043138b490d723f347f480770565008e0008627169211bc27b8173041a058c04e807501a9004e00482bb002a008c7c4800d1fd6019403c80ad12fe004c01588968027000415d863109ee05cc2618163013a035403a83990dfa02ea006c01500120aec7c480e7001a189c017802500020aec31385fb005e3fac62980131aca05cc11681cf046a02740a2829d04e63fe406a400d8002008c00482bb002a3e2403c896d12fe3fac01a80831b0229c444380f7022a00340e6801306ea060a01ac97100b625aa011c001002a002415d80351fd6001e41180071f9a30ec0508abf004500d606c80008057005430186d7008a1c0446488c711b600dc6a68997130201b401540158012005401c8feb12fe005c4b6806500f200244ba8701118e29f459d8b2b119e227c5a888c9101a236c5468feb007a02b42d786d7129e25ac48c8f5d009e00cc23c8339006a1e7450987f50fa201244b483890a2a38840b78be119061de40ee828105fe01f43074049800218f423784f718a611445ac8de5005a159c09a403d92ea1c0446488c714fa2cec46d8a8d129e25cc4b5868b1eba013c344847e802f005c000403980f200044bf8975154600f438088c9119e231c46d889f14fa253c01c8972807b00045518896802b01e400a897f0032007c0048feb015a1b5c38088c714fa25d480086a112ee0204228401f80123fac045801e807701bc068401f800200247f58d8114e2045407b80830576221c0068072803300040048feb042a001c6e6800d1f9a30ec5d7401580f2000455180048023007c000400b8066267c4cb89810af600f2004c079001200ec4bf800b0e06004402489788023042c005c0090016005408b80010016004400c80090c4e2d2400a802f1eb22f8c81080250c4e00bc0b28d5117c608e41538051035200b41b38118804b039c5ba84708033009400c897912fe1c0c024c209129d0096004800b0032005408b401982160004004800b0022189c0178015017200b404282cf095a0da437980f31f1e1ec40d48f71118205447c840158c4e00bc309821b0029002e7f98e830e4625fc228800b0e06231c36b865b0012180c00c400b88a2004438188c9001601144638a8d0dae25cc345896b004a3532022c95112a62c6c4ad400b8e460044004800b008a25fa005c0010d6213540cd8c3119260e9402f82190666002a022c7030dae11440048603019a25c2015c981135200ac4cb40298a5a00a2011c0011b9a39540e68aef00ea052a008c01103ae)) (q (ReplayFast.packedGroup 3 0x232446d8001000a0b744f8890b13421a14430800900710036006800f80064072006c97f002601840018001000a0b74049897480171c0c46488db151a001416e852d08f621840198d730a82103c01c400988f600fa000c00100f1000e3958004800300040058685000e002400282dd021e25b44b582ed0f0e000a005c0070022000603280008013005c000c0130012001c014800500020054005800f0e4e25fc006870105da232446388d105ee2a3453e8883003e03ec043805d06321a4c39f88591dbe3b442b2401586460102007c00d000a00ec41180a102563b6c18c832509a63b544bf40098002001402382f7006e) (q (ReplayFast.packedGroup 2 0x4c0068ad7203a2fd400080050c4e018405c802f006e00b401a804b0046061c00889131262265452a81b31d4218847998c3f01da0872008c627005e02e45fa8061000a00dc01680350046061c00088fb123225a40188a5512e206cc75780430c4207f412b84ac8013004433980088023002c4d140098e06) (ReplayFast.packedGroup 1 0x48c002872700f2000c0078013000201847f540038006001c0068009001a001c36b800b12d5003600380030e06)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2438848 : (runProg 6 (evenMask 217) (s2438848,get4 s2438848 0) p2438848).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.H1 := by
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
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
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
  have Z385 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z386 := (m.upC 8 0 [12, 0, 40] (by decide))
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
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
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
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z529 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z530 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z532 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z533 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z538 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z559 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z572 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z586 := (m.upC 12 0 [13, 8, 28] (by decide))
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
  have Z618 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z619 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z630 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z631 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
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
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z763 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z766 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z778 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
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
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z866 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z868 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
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
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z911 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z924 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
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
  have Z953 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z954 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z956 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z959 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z962 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z987 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z989 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z993 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.upC 20 0 [22, 16, 28] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1031 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1037 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1041 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1043 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1051 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1053 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1054 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1056 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1073 := (m.upC 21 0 [23, 5, 53] (by decide))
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
  have Z1163 := (m.sepC 23 (by decide))
  have Z1170 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1193 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1214 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1234 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1235 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1271 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1272 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1281 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1306 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1309 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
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
  have Z1389 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1390 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1391 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1395 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1400 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1403 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1404 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1405 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1409 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1410 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1411 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1415 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1416 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1417 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1439 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1440 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1458 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1475 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1481 := (m.sepC 29 (by decide))
  have Z1486 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1487 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1488 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1490 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1491 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1500 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1502 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1512 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1513 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1514 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1525 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1526 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1528 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1529 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1530 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1531 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1555 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1571 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1572 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1573 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1578 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1579 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1649 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1650 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1655 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1695 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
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
  have Z1747 := (m.upC 34 0 [35, 32, 38] (by decide))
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
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1821 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1835 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1857 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1863 := (m.upC 36 0 [38, 32, 44] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1879 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1883 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1890 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1902 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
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
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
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
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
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
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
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
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2305 := (m.upC 44 1 [45, 46, 60] (by decide))
  have Z2312 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2318 := (m.upC 44 1 [46, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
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
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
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
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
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
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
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
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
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
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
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
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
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
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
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
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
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
  have Z3105 := (m.sepC 60 (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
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
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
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
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3629 := (m.bitC 32 4 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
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
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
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
  have Z3913 := (m.pairC 1 0 31 0 (by decide))
  have Z3914 := (m.pairC 1 1 31 0 (by decide))
  have Z3953 := (m.pairC 2 0 31 0 (by decide))
  have Z3954 := (m.pairC 2 1 31 0 (by decide))
  have Z3989 := (m.pairC 7 0 31 0 (by decide))
  have Z3990 := (m.pairC 7 1 31 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4019 := (m.pairC 11 0 31 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4024 := (m.pairC 11 0 47 0 (by decide))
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
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4038 := (m.pairC 19 0 42 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4040 := (m.pairC 19 0 47 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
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
  intro h32 h44 h52 h54 h58 h59 h64 h91 h96 h122 h123 h125
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u27 := (R u91 Z1322 91)
  have u118 := (R u54 Z2753 54)
  have u57 := Z2912
  have u121 := Z2913
  have u113 := (R u125 (R u121 Z2939 121) 125)
  have u105 := (R u125 (R u121 Z2940 121) 125)
  have u89 := (R u125 (R u121 Z2941 121) 125)
  have u61 := (R u125 Z3105 125)
  have u5 := Z3893
  have u69 := Z3894
  have u2 := (R (R Z3913 u32 32) u96 96)
  have u66 := (R (R Z3914 u32 32) u96 96)
  have u3 := (R (R Z3953 u32 32) u96 96)
  have u67 := (R (R Z3954 u32 32) u96 96)
  have u8 := (R (R Z3989 u32 32) u96 96)
  have u72 := (R (R Z3990 u32 32) u96 96)
  have good : Claims4 f s2438848 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),Z3566,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z998,Z4166,Z998,Z998⟩,(R u6 Z1909 6),(R (R Z2593 u118 118) u122 122)⟩,⟨⟨Z460,Z3761,Z460,Z460⟩,(R u57 Z1235 57),(R u57 Z2076 57),(R u54 Z2762 54)⟩,⟨⟨(R u6 Z635 6),Z4022,(R u6 Z635 6),(R u6 Z635 6)⟩,Z1491,Z2274,(R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64)⟩,⟨⟨(R u65 Z824 65),Z4102,(R u65 Z824 65),(R u65 Z824 65)⟩,Z1748,Z2398,Z3325⟩⟩,⟨⟨⟨(R u6 Z262 6),Z3632,(R u6 Z262 6),(R u6 Z262 6)⟩,(R Z1056 u69 69),Z1958,(R (R Z2644 u113 113) u123 123)⟩,⟨⟨(R u91 Z510 91),Z3791,(R u91 Z510 91),(R u91 Z510 91)⟩,(R (R Z1318 u89 89) u122 122),Z2156,Z2817⟩,⟨⟨(R u70 Z673 70),Z4039,(R u70 Z673 70),(R u70 Z673 70)⟩,(R u91 Z1571 91),Z2329,(R u125 (R u121 Z3138 121) 125)⟩,⟨⟨Z880,Z4118,Z880,Z880⟩,Z1783,Z2427,Z3380⟩⟩,⟨⟨⟨(R u1 Z370 1),Z3670,(R u1 Z370 1),(R u1 Z370 1)⟩,(R u7 Z1116 7),(R u71 Z1997 71),Z2687⟩,⟨⟨(R Z553 u44 44),Z3840,(R Z553 u44 44),(R Z553 u44 44)⟩,Z1391,(R (R Z2195 u44 44) u59 59),Z2843⟩,⟨⟨(R u71 Z714 71),Z4056,(R u71 Z714 71),(R u71 Z714 71)⟩,(R u65 Z1670 65),Z2348,(R (R (R Z3232 u59 59) u61 61) u64 64)⟩,⟨⟨Z928,Z4134,Z928,Z928⟩,Z1827,Z2466,Z3425⟩⟩,⟨⟨⟨Z425,Z3719,Z425,Z425⟩,(R u71 Z1153 71),(R Z2035 u8 8),(R u54 Z2704 54)⟩,⟨⟨Z590,Z3877,Z590,Z590⟩,Z1431,Z2256,Z2891⟩,⟨⟨Z766,Z4086,Z766,Z766⟩,Z1721,Z2379,Z3301⟩,⟨⟨Z972,Z4150,Z972,Z972⟩,Z1860,(R u57 Z2499 57),Z3495⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3583,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1015,(R u6 Z1918 6),Z2613⟩,⟨⟨(R Z469 u66 66),Z3767,(R Z469 u66 66),(R Z469 u66 66)⟩,Z1275,(R u57 Z2083 57),(R u54 Z2770 54)⟩,⟨⟨(R u6 Z644 6),Z4026,(R u6 Z644 6),(R u6 Z644 6)⟩,Z1513,Z2283,(R (R (R (R Z3077 u44 44) u52 52) u59 59) u64 64)⟩,⟨⟨Z847,Z4106,Z847,Z847⟩,Z1754,Z2409,Z3333⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3642,(R u70 Z278 70),(R u70 Z278 70)⟩,(R u6 Z1069 6),(R u7 Z1968 7),Z2675⟩,⟨⟨(R u91 Z519 91),Z3813,(R u91 Z519 91),(R u91 Z519 91)⟩,(R u91 Z1353 91),(R (R Z2166 u105 105) u122 122),Z2821⟩,⟨⟨(R u70 Z679 70),Z4043,(R u70 Z679 70),(R u70 Z679 70)⟩,(R u91 Z1579 91),Z2333,(R u125 (R u121 Z3148 121) 125)⟩,⟨⟨Z889,Z4122,Z889,Z889⟩,(R Z1794 u67 67),Z2432,Z3386⟩⟩,⟨⟨⟨(R u1 Z379 1),Z3696,(R u1 Z379 1),(R u1 Z379 1)⟩,(R u7 Z1124 7),(R u71 Z2004 71),Z2691⟩,⟨⟨Z560,Z3859,Z560,Z560⟩,(R u91 Z1404 91),Z2214,Z2849⟩,⟨⟨(R u71 Z723 71),Z4060,(R u71 Z723 71),(R u71 Z723 71)⟩,Z1693,Z2358,(R (R Z3237 u59 59) u61 61)⟩,⟨⟨(R u91 Z935 91),Z4138,(R u91 Z935 91),(R u91 Z935 91)⟩,Z1835,Z2473,Z3437⟩⟩,⟨⟨⟨Z434,Z3733,Z434,Z434⟩,Z1170,Z2045,Z2713⟩,⟨⟨(R Z602 u5 5),Z3881,(R Z602 u5 5),(R Z602 u5 5)⟩,(R Z1450 u61 61),Z2260,Z2903⟩,⟨⟨(R (R Z789 u72 72) u96 96),(R (R Z4090 u32 32) u96 96),(R (R Z789 u72 72) u96 96),(R (R Z789 u72 72) u96 96)⟩,Z1727,Z2383,(R Z3312 u96 96)⟩,⟨⟨(R Z977 u52 52),Z4154,(R Z977 u52 52),(R Z977 u52 52)⟩,(R Z1874 u5 5),(R u57 Z2506 57),Z3509⟩⟩⟩,⟨⟨⟨⟨Z161,Z3595,Z161,Z161⟩,(R Z1027 u5 5),(R u54 (R u6 Z1925 6) 54),(R (R Z2619 u52 52) u59 59)⟩,⟨⟨Z478,Z3776,Z478,Z478⟩,(R Z1291 u58 58),Z2124,(R u54 Z2777 54)⟩,⟨⟨(R u6 Z651 6),Z4030,(R u6 Z651 6),(R u6 Z651 6)⟩,(R Z1528 u96 96),(R Z2301 u61 61),Z3098⟩,⟨⟨Z858,Z4110,Z858,Z858⟩,(R Z1769 u3 3),Z2413,Z3341⟩⟩,⟨⟨⟨(R u7 Z296 7),Z3652,(R u7 Z296 7),(R u7 Z296 7)⟩,(R u70 Z1086 70),(R u7 Z1976 7),Z2679⟩,⟨⟨Z529,Z3824,Z529,Z529⟩,(R (R u91 (R Z1370 u89 89) 91) u123 123),Z2170,Z2833⟩,⟨⟨(R u7 Z694 7),Z4047,(R u7 Z694 7),(R u7 Z694 7)⟩,(R u1 Z1647 1),Z2337,Z3158⟩,⟨⟨(R Z897 u66 66),Z4126,(R Z897 u66 66),(R Z897 u66 66)⟩,Z1799,Z2439,Z3408⟩⟩,⟨⟨⟨(R u1 Z386 1),Z3707,(R u1 Z386 1),(R u1 Z386 1)⟩,(R u7 Z1130 7),Z2017,Z2695⟩,⟨⟨Z574,Z3863,Z574,Z574⟩,(R u91 Z1411 91),(R Z2221 u123 123),Z2855⟩,⟨⟨(R u71 Z730 71),Z4078,(R u71 Z730 71),(R u71 Z730 71)⟩,Z1701,Z2362,(R u125 Z3251 125)⟩,⟨⟨(R Z947 u67 67),Z4142,(R Z947 u67 67),(R Z947 u67 67)⟩,Z1841,Z2484,Z3446⟩⟩,⟨⟨⟨(R Z443 u2 2),Z3746,(R Z443 u2 2),(R Z443 u2 2)⟩,Z1202,(R Z2059 u72 72),(R u54 Z2754 54)⟩,⟨⟨Z612,Z3885,Z612,Z612⟩,(R Z1454 u61 61),Z2264,(R Z2909 u118 118)⟩,⟨⟨(R u1 Z798 1),(R (R Z4094 u32 32) u96 96),(R u1 Z798 1),(R u1 Z798 1)⟩,Z1736,Z2387,(R Z3316 u96 96)⟩,⟨⟨Z984,Z4158,Z984,Z984⟩,Z1883,(R u54 Z2548 54),Z3519⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z188 u66 66) u67 67) u72 72),Z3611,(R (R (R Z188 u66 66) u67 67) u72 72),(R (R (R Z188 u66 66) u67 67) u72 72)⟩,Z1043,(R u70 Z1944 70),Z2630⟩,⟨⟨(R u91 Z503 91),Z3784,(R u91 Z503 91),(R u91 Z503 91)⟩,Z1306,(R (R Z2141 u44 44) u58 58),Z2811⟩,⟨⟨(R u70 Z664 70),(R (R Z4035 u32 32) u96 96),(R u70 Z664 70),(R u70 Z664 70)⟩,Z1534,(R u125 Z2316 125),(R (R Z3102 u122 122) u123 123)⟩,⟨⟨Z873,Z4114,Z873,Z873⟩,Z1775,Z2418,Z3373⟩⟩,⟨⟨⟨(R u71 Z312 71),Z3661,(R u71 Z312 71),(R u71 Z312 71)⟩,(R u70 Z1097 70),(R u71 Z1988 71),Z2683⟩,⟨⟨Z538,Z3833,Z538,Z538⟩,(R (R u91 (R Z1374 u89 89) 91) u123 123),(R (R Z2191 u44 44) u59 59),Z2838⟩,⟨⟨(R u7 Z701 7),Z4052,(R u7 Z701 7),(R u7 Z701 7)⟩,(R u1 Z1655 1),Z2342,Z3200⟩,⟨⟨Z911,Z4130,Z911,Z911⟩,(R (R Z1823 u44 44) u52 52),(R (R Z2460 u44 44) u64 64),Z3415⟩⟩,⟨⟨⟨(R u65 Z405 65),Z3713,(R u65 Z405 65),(R u65 Z405 65)⟩,(R u71 Z1146 71),Z2025,Z2699⟩,⟨⟨Z578,Z3873,Z578,Z578⟩,Z1421,Z2252,(R u54 Z2862 54)⟩,⟨⟨Z746,Z4082,Z746,Z746⟩,(R Z1715 u2 2),Z2369,Z3291⟩,⟨⟨Z954,Z4146,Z954,Z954⟩,Z1849,(R u57 Z2490 57),Z3472⟩⟩,⟨⟨⟨Z453,Z3757,Z453,Z453⟩,(R u57 Z1223 57),(R u57 Z2067 57),(R u54 Z2758 54)⟩,⟨⟨(R Z627 u69 69),Z4018,(R Z627 u69 69),(R Z627 u69 69)⟩,Z1486,Z2268,(R u57 Z2927 57)⟩,⟨⟨(R u1 Z808 1),(R (R Z4098 u32 32) u96 96),(R u1 Z808 1),(R u1 Z808 1)⟩,(R Z1744 u66 66),Z2393,Z3320⟩,⟨⟨Z989,Z4162,Z989,Z989⟩,(R Z1902 u69 69),(R (R (R Z2588 u113 113) u118 118) u122 122),Z3546⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z3568,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1001,Z4167,Z1001,Z1001⟩,(R u6 Z1912 6),Z2594⟩,⟨⟨Z463,Z3762,Z463,Z463⟩,Z1269,(R u57 Z2078 57),(R u54 Z2764 54)⟩,⟨⟨(R u6 Z638 6),Z4023,(R u6 Z638 6),(R u6 Z638 6)⟩,Z1500,Z2275,(R (R (R (R Z3074 u52 52) u58 58) u59 59) u64 64)⟩,⟨⟨(R u65 Z830 65),Z4103,(R u65 Z830 65),(R u65 Z830 65)⟩,Z1749,Z2399,Z3327⟩⟩,⟨⟨⟨(R u6 Z263 6),Z3633,(R u6 Z263 6),(R u6 Z263 6)⟩,Z1057,(R u7 Z1962 7),(R Z2645 u123 123)⟩,⟨⟨(R u91 Z512 91),Z3803,(R u91 Z512 91),(R u91 Z512 91)⟩,(R (R Z1319 u89 89) u122 122),Z2158,Z2818⟩,⟨⟨(R u70 Z674 70),Z4040,(R u70 Z674 70),(R u70 Z674 70)⟩,(R u91 Z1572 91),Z2330,(R u125 (R u121 Z3142 121) 125)⟩,⟨⟨Z882,Z4119,Z882,Z882⟩,Z1784,Z2429,Z3382⟩⟩,⟨⟨⟨(R u1 Z373 1),Z3684,(R u1 Z373 1),(R u1 Z373 1)⟩,(R u7 Z1118 7),(R u71 Z2000 71),Z2688⟩,⟨⟨Z554,Z3841,Z554,Z554⟩,Z1395,Z2201,Z2844⟩,⟨⟨(R u71 Z717 71),Z4057,(R u71 Z717 71),(R u71 Z717 71)⟩,(R u65 Z1673 65),Z2351,(R (R (R Z3233 u59 59) u61 61) u64 64)⟩,⟨⟨(R u91 Z929 91),Z4135,(R u91 Z929 91),(R u91 Z929 91)⟩,Z1828,Z2467,Z3427⟩⟩,⟨⟨⟨Z428,Z3721,Z428,Z428⟩,(R u71 Z1155 71),Z2038,(R u54 Z2706 54)⟩,⟨⟨Z596,Z3878,Z596,Z596⟩,Z1434,Z2257,Z2892⟩,⟨⟨Z772,Z4087,Z772,Z772⟩,Z1722,Z2380,Z3302⟩,⟨⟨(R Z973 u52 52),Z4151,(R Z973 u52 52),(R Z973 u52 52)⟩,Z1863,(R u57 Z2502 57),Z3498⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3589,(R u65 Z32 65),(R u65 Z32 65)⟩,Z1019,(R u54 (R u6 Z1921 6) 54),(R (R Z2615 u52 52) u59 59)⟩,⟨⟨(R Z472 u66 66),Z3769,(R Z472 u66 66),(R Z472 u66 66)⟩,Z1277,Z2086,(R u54 Z2771 54)⟩,⟨⟨(R u6 Z647 6),Z4027,(R u6 Z647 6),(R u6 Z647 6)⟩,Z1514,(R Z2297 u61 61),Z3095⟩,⟨⟨Z849,Z4107,Z849,Z849⟩,Z1760,Z2410,Z3335⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3644,(R u70 Z279 70),(R u70 Z279 70)⟩,(R u54 (R u6 Z1073 6) 54),(R u7 Z1971 7),Z2676⟩,⟨⟨(R Z522 u67 67),Z3816,(R Z522 u67 67),(R Z522 u67 67)⟩,(R u91 Z1354 91),(R (R Z2167 u105 105) u122 122),Z2823⟩,⟨⟨Z686,Z4044,Z686,Z686⟩,(R Z1584 u96 96),Z2334,(R u125 (R u121 Z3149 121) 125)⟩,⟨⟨(R Z892 u66 66),Z4123,(R Z892 u66 66),(R Z892 u66 66)⟩,(R Z1795 u67 67),Z2433,Z3388⟩⟩,⟨⟨⟨(R u1 Z382 1),Z3697,(R u1 Z382 1),(R u1 Z382 1)⟩,(R u7 Z1126 7),Z2005,Z2692⟩,⟨⟨Z565,Z3860,Z565,Z565⟩,(R u91 Z1405 91),(R (R Z2217 u105 105) u123 123),Z2850⟩,⟨⟨(R u71 Z726 71),Z4061,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1695,Z2359,(R u125 Z3239 125)⟩,⟨⟨Z937,Z4139,Z937,Z937⟩,Z1836,Z2475,Z3441⟩⟩,⟨⟨⟨Z437,Z3735,Z437,Z437⟩,(R (R Z1187 u8 8) u32 32),Z2049,Z2719⟩,⟨⟨Z607,Z3882,Z607,Z607⟩,(R Z1451 u61 61),Z2261,(R Z2906 u118 118)⟩,⟨⟨(R (R Z790 u72 72) u96 96),(R (R Z4091 u32 32) u96 96),(R (R Z790 u72 72) u96 96),(R (R Z790 u72 72) u96 96)⟩,Z1730,Z2384,(R Z3313 u96 96)⟩,⟨⟨Z978,Z4155,Z978,Z978⟩,(R Z1875 u5 5),Z2511,Z3510⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z162 u2 2) u3 3) u8 8),Z3596,(R (R (R Z162 u2 2) u3 3) u8 8),(R (R (R Z162 u2 2) u3 3) u8 8)⟩,Z1031,(R u70 Z1935 70),(R Z2620 u59 59)⟩,⟨⟨Z481,Z3778,Z481,Z481⟩,(R Z1292 u58 58),Z2126,Z2806⟩,⟨⟨(R u6 Z653 6),Z4031,(R u6 Z653 6),(R u6 Z653 6)⟩,(R Z1529 u96 96),(R Z2302 u61 61),(R (R Z3099 u122 122) u123 123)⟩,⟨⟨Z860,Z4111,Z860,Z860⟩,(R Z1772 u3 3),Z2414,Z3351⟩⟩,⟨⟨⟨(R u7 Z297 7),Z3654,(R u7 Z297 7),(R u7 Z297 7)⟩,(R u70 Z1089 70),(R u7 Z1977 7),Z2680⟩,⟨⟨Z530,Z3825,Z530,Z530⟩,(R (R u91 (R Z1371 u89 89) 91) u123 123),Z2181,Z2835⟩,⟨⟨(R u7 Z695 7),Z4049,(R u7 Z695 7),(R u7 Z695 7)⟩,(R u1 Z1649 1),Z2339,(R (R (R Z3181 u58 58) u61 61) u64 64)⟩,⟨⟨Z898,Z4127,Z898,Z898⟩,Z1800,Z2450,Z3410⟩⟩,⟨⟨⟨Z391,Z3708,Z391,Z391⟩,(R u71 Z1139 71),Z2019,Z2696⟩,⟨⟨Z575,Z3864,Z575,Z575⟩,Z1415,(R (R Z2222 u105 105) u123 123),Z2856⟩,⟨⟨(R u71 Z732 71),Z4079,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1704,Z2366,(R u125 Z3252 125)⟩,⟨⟨Z951,Z4143,Z951,Z951⟩,Z1846,Z2485,Z3456⟩⟩,⟨⟨⟨Z448,Z3749,Z448,Z448⟩,(R (R Z1210 u72 72) u96 96),(R Z2060 u72 72),(R u54 Z2755 54)⟩,⟨⟨Z613,Z3886,Z613,Z613⟩,(R u125 Z1458 125),Z2265,Z2910⟩,⟨⟨(R u1 Z802 1),(R (R Z4095 u32 32) u96 96),(R u1 Z802 1),(R u1 Z802 1)⟩,(R Z1741 u66 66),Z2388,Z3317⟩,⟨⟨Z986,Z4159,Z986,Z986⟩,Z1890,Z2551,Z3521⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z189 u66 66) u67 67) u72 72),Z3613,(R (R (R Z189 u66 66) u67 67) u72 72),(R (R (R Z189 u66 66) u67 67) u72 72)⟩,(R Z1051 u69 69),(R u70 Z1946 70),Z2639⟩,⟨⟨Z504,Z3786,Z504,Z504⟩,Z1309,(R Z2142 u58 58),Z2813⟩,⟨⟨(R u70 Z667 70),Z4036,(R u70 Z667 70),(R u70 Z667 70)⟩,Z1549,(R u125 Z2318 125),(R u125 (R u121 Z3132 121) 125)⟩,⟨⟨Z875,Z4115,Z875,Z875⟩,Z1777,Z2419,Z3375⟩⟩,⟨⟨⟨(R u71 Z313 71),Z3663,(R u71 Z313 71),(R u71 Z313 71)⟩,(R u70 Z1100 70),(R u71 Z1991 71),Z2684⟩,⟨⟨(R Z550 u44 44),Z3835,(R Z550 u44 44),(R Z550 u44 44)⟩,Z1375,(R Z2192 u44 44),Z2839⟩,⟨⟨(R u7 Z703 7),Z4053,(R u7 Z703 7),(R u7 Z703 7)⟩,(R u1 Z1656 1),Z2343,(R (R Z3210 u118 118) u122 122)⟩,⟨⟨(R (R Z919 u3 3) u27 27),Z4131,(R (R Z919 u3 3) u27 27),(R (R Z919 u3 3) u27 27)⟩,(R (R Z1824 u44 44) u52 52),(R (R Z2461 u44 44) u64 64),Z3417⟩⟩,⟨⟨⟨(R (R Z417 u89 89) u105 105),Z3715,(R (R Z417 u89 89) u105 105),(R (R Z417 u89 89) u105 105)⟩,(R u71 Z1148 71),Z2028,Z2700⟩,⟨⟨Z579,Z3874,Z579,Z579⟩,(R Z1427 u96 96),Z2253,(R u54 Z2863 54)⟩,⟨⟨Z752,Z4083,Z752,Z752⟩,(R Z1716 u2 2),Z2371,Z3295⟩,⟨⟨Z956,Z4147,Z956,Z956⟩,Z1850,(R u57 Z2493 57),Z3477⟩⟩,⟨⟨⟨Z454,Z3758,Z454,Z454⟩,(R u57 Z1225 57),(R u57 Z2070 57),(R u54 Z2759 54)⟩,⟨⟨(R Z630 u69 69),(R (R Z4019 u32 32) u96 96),(R Z630 u69 69),(R Z630 u69 69)⟩,Z1487,Z2269,(R u57 Z2928 57)⟩,⟨⟨(R u1 Z811 1),(R (R Z4099 u32 32) u96 96),(R u1 Z811 1),(R u1 Z811 1)⟩,(R Z1745 u66 66),Z2394,Z3321⟩,⟨⟨Z990,Z4163,Z990,Z990⟩,(R Z1903 u69 69),(R (R (R Z2589 u113 113) u118 118) u122 122),Z3550⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),Z3569,(R u1 Z17 1),(R u1 Z17 1)⟩,Z1002,(R u6 Z1914 6),Z2606⟩,⟨⟨Z466,Z3763,Z466,Z466⟩,Z1271,(R u57 Z2080 57),(R u54 Z2767 54)⟩,⟨⟨(R u6 Z641 6),Z4024,(R u6 Z641 6),(R u6 Z641 6)⟩,(R Z1502 u32 32),Z2276,(R (R (R (R Z3075 u44 44) u58 58) u59 59) u64 64)⟩,⟨⟨(R (R Z840 u89 89) u113 113),Z4104,(R (R Z840 u89 89) u113 113),(R (R Z840 u89 89) u113 113)⟩,Z1751,Z2401,Z3328⟩⟩,⟨⟨⟨(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),Z3635,(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8)⟩,(R u6 Z1063 6),(R u7 Z1965 7),(R (R Z2646 u113 113) u123 123)⟩,⟨⟨Z513,Z3806,Z513,Z513⟩,(R (R Z1320 u89 89) u122 122),Z2161,Z2819⟩,⟨⟨(R u70 Z676 70),Z4041,(R u70 Z676 70),(R u70 Z676 70)⟩,(R u91 Z1573 91),Z2331,(R u125 (R u121 Z3143 121) 125)⟩,⟨⟨Z884,Z4120,Z884,Z884⟩,Z1786,Z2430,Z3384⟩⟩,⟨⟨⟨(R u1 Z376 1),Z3689,(R u1 Z376 1),(R u1 Z376 1)⟩,(R u7 Z1120 7),(R u71 Z2002 71),Z2689⟩,⟨⟨Z556,Z3854,Z556,Z556⟩,(R (R Z1400 u27 27) u32 32),Z2203,Z2845⟩,⟨⟨(R u71 Z720 71),Z4058,(R u71 Z720 71),(R u71 Z720 71)⟩,(R u65 Z1679 65),Z2356,(R (R (R Z3234 u59 59) u61 61) u64 64)⟩,⟨⟨Z931,Z4136,Z931,Z931⟩,Z1829,Z2469,Z3433⟩⟩,⟨⟨⟨Z431,Z3722,Z431,Z431⟩,(R u71 Z1156 71),Z2042,(R u54 Z2707 54)⟩,⟨⟨Z599,Z3879,Z599,Z599⟩,Z1439,Z2258,Z2893⟩,⟨⟨Z778,Z4088,Z778,Z778⟩,Z1724,Z2381,Z3304⟩,⟨⟨(R Z975 u52 52),Z4152,(R Z975 u52 52),(R Z975 u52 52)⟩,Z1866,(R u57 Z2503 57),Z3501⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3591,(R u65 Z33 65),(R u65 Z33 65)⟩,Z1022,(R u6 Z1923 6),(R (R Z2616 u52 52) u59 59)⟩,⟨⟨(R Z473 u66 66),Z3773,(R Z473 u66 66),(R Z473 u66 66)⟩,Z1281,Z2117,(R u54 Z2775 54)⟩,⟨⟨(R u6 Z648 6),Z4028,(R u6 Z648 6),(R u6 Z648 6)⟩,Z1525,(R Z2299 u61 61),Z3096⟩,⟨⟨Z854,Z4108,Z854,Z854⟩,Z1763,Z2411,Z3337⟩⟩,⟨⟨⟨(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),Z3645,(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72)⟩,(R u54 (R u6 Z1076 6) 54),(R u7 Z1973 7),Z2677⟩,⟨⟨Z527,Z3817,Z527,Z527⟩,(R u91 Z1356 91),(R (R Z2168 u105 105) u122 122),Z2824⟩,⟨⟨(R u7 Z688 7),Z4045,(R u7 Z688 7),(R u7 Z688 7)⟩,Z1640,Z2335,(R u125 (R u121 Z3150 121) 125)⟩,⟨⟨(R Z894 u66 66),Z4124,(R Z894 u66 66),(R Z894 u66 66)⟩,(R Z1796 u67 67),Z2434,Z3390⟩⟩,⟨⟨⟨(R u1 Z383 1),Z3699,(R u1 Z383 1),(R u1 Z383 1)⟩,(R u7 Z1127 7),Z2011,Z2693⟩,⟨⟨Z569,Z3861,Z569,Z569⟩,(R u91 Z1409 91),(R (R Z2219 u105 105) u123 123),Z2853⟩,⟨⟨(R u71 Z727 71),Z4062,(R u71 Z727 71),(R u71 Z727 71)⟩,Z1696,Z2360,(R u125 Z3240 125)⟩,⟨⟨(R u91 Z939 91),Z4140,(R u91 Z939 91),(R u91 Z939 91)⟩,Z1837,Z2482,Z3443⟩⟩,⟨⟨⟨Z440,Z3737,Z440,Z440⟩,Z1193,Z2051,(R Z2726 u61 61)⟩,⟨⟨Z609,Z3883,Z609,Z609⟩,(R Z1452 u61 61),Z2262,(R Z2907 u118 118)⟩,⟨⟨Z792,(R (R Z4092 u32 32) u96 96),Z792,Z792⟩,Z1731,Z2385,(R Z3314 u96 96)⟩,⟨⟨Z979,Z4156,Z979,Z979⟩,Z1879,Z2541,Z3512⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z163 u2 2) u3 3) u8 8),Z3602,(R (R (R Z163 u2 2) u3 3) u8 8),(R (R (R Z163 u2 2) u3 3) u8 8)⟩,Z1037,(R u70 Z1938 70),Z2626⟩,⟨⟨(R (R Z495 u3 3) u27 27),Z3780,(R (R Z495 u3 3) u27 27),(R (R Z495 u3 3) u27 27)⟩,(R Z1293 u58 58),(R (R Z2138 u44 44) u58 58),Z2807⟩,⟨⟨Z656,Z4032,Z656,Z656⟩,(R Z1530 u96 96),(R u125 Z2305 125),(R (R Z3100 u122 122) u123 123)⟩,⟨⟨(R Z866 u2 2),Z4112,(R Z866 u2 2),(R Z866 u2 2)⟩,Z1773,Z2415,Z3353⟩⟩,⟨⟨⟨(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),Z3656,(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8)⟩,(R u70 Z1091 70),(R u7 Z1978 7),Z2681⟩,⟨⟨Z532,Z3829,Z532,Z532⟩,(R (R u91 (R Z1372 u89 89) 91) u123 123),Z2183,Z2836⟩,⟨⟨(R u7 Z697 7),(R (R Z4050 u32 32) u96 96),(R u7 Z697 7),(R u7 Z697 7)⟩,(R u1 Z1650 1),Z2340,(R u125 Z3187 125)⟩,⟨⟨Z902,Z4128,Z902,Z902⟩,(R (R Z1820 u44 44) u52 52),(R (R Z2456 u44 44) u64 64),Z3412⟩⟩,⟨⟨⟨(R u65 Z396 65),Z3710,(R u65 Z396 65),(R u65 Z396 65)⟩,(R u71 Z1142 71),Z2022,Z2697⟩,⟨⟨Z576,Z3866,Z576,Z576⟩,Z1416,Z2250,Z2858⟩,⟨⟨Z735,Z4080,Z735,Z735⟩,Z1707,Z2367,(R u125 Z3253 125)⟩,⟨⟨Z952,Z4144,Z952,Z952⟩,Z1847,Z2486,Z3469⟩⟩,⟨⟨⟨Z450,Z3754,Z450,Z450⟩,(R (R Z1213 u72 72) u96 96),(R Z2061 u72 72),(R u54 Z2756 54)⟩,⟨⟨Z618,Z4015,Z618,Z618⟩,(R Z1475 u89 89),Z2266,(R Z2911 u118 118)⟩,⟨⟨(R u1 Z804 1),(R (R Z4096 u32 32) u96 96),(R u1 Z804 1),(R u1 Z804 1)⟩,(R Z1742 u66 66),Z2390,Z3318⟩,⟨⟨Z987,Z4160,Z987,Z987⟩,(R Z1900 u69 69),(R (R Z2565 u52 52) u58 58),Z3524⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z190 u66 66) u67 67) u72 72),Z3620,(R (R (R Z190 u66 66) u67 67) u72 72),(R (R (R Z190 u66 66) u67 67) u72 72)⟩,(R Z1053 u69 69),(R u70 Z1949 70),(R (R Z2641 u113 113) u123 123)⟩,⟨⟨(R u91 Z506 91),Z3787,(R u91 Z506 91),(R u91 Z506 91)⟩,Z1312,(R (R Z2143 u44 44) u58 58),Z2814⟩,⟨⟨(R u70 Z668 70),Z4037,(R u70 Z668 70),(R u70 Z668 70)⟩,Z1550,(R u125 Z2322 125),(R u125 (R u121 Z3136 121) 125)⟩,⟨⟨Z876,Z4116,Z876,Z876⟩,Z1778,Z2421,Z3376⟩⟩,⟨⟨⟨(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),Z3665,(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72)⟩,(R Z1105 u118 118),(R u71 Z1993 71),Z2685⟩,⟨⟨(R Z551 u44 44),Z3837,(R Z551 u44 44),(R Z551 u44 44)⟩,Z1389,(R (R Z2193 u44 44) u59 59),Z2840⟩,⟨⟨(R u7 Z704 7),Z4054,(R u7 Z704 7),(R u7 Z704 7)⟩,(R u1 Z1659 1),Z2345,Z3211⟩,⟨⟨(R (R Z924 u3 3) u27 27),Z4132,(R (R Z924 u3 3) u27 27),(R (R Z924 u3 3) u27 27)⟩,(R (R Z1825 u44 44) u52 52),Z2463,Z3422⟩⟩,⟨⟨⟨Z421,Z3716,Z421,Z421⟩,(R u71 Z1150 71),(R Z2033 u8 8),(R u54 Z2701 54)⟩,⟨⟨Z580,Z3875,Z580,Z580⟩,Z1428,Z2254,(R u54 Z2875 54)⟩,⟨⟨(R (R Z760 u8 8) u32 32),Z4084,(R (R Z760 u8 8) u32 32),(R (R Z760 u8 8) u32 32)⟩,(R Z1718 u2 2),Z2372,Z3296⟩,⟨⟨Z959,Z4148,Z959,Z959⟩,Z1851,(R u57 Z2496 57),Z3483⟩⟩,⟨⟨⟨Z457,Z3759,Z457,Z457⟩,(R u57 Z1226 57),(R u57 Z2072 57),(R u54 Z2760 54)⟩,⟨⟨(R Z631 u69 69),Z4020,(R Z631 u69 69),(R Z631 u69 69)⟩,Z1488,Z2271,(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61)⟩,⟨⟨Z814,(R (R Z4100 u32 32) u96 96),Z814,Z814⟩,Z1746,Z2395,Z3322⟩,⟨⟨Z992,Z4164,Z992,Z992⟩,(R Z1904 u69 69),(R (R Z2591 u113 113) u122 122),Z3563⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),Z3570,(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5)⟩,Z1003,(R u54 (R u6 Z1915 6) 54),Z2607⟩,⟨⟨(R Z468 u66 66),Z3765,(R Z468 u66 66),(R Z468 u66 66)⟩,Z1272,(R u57 Z2081 57),(R u54 Z2768 54)⟩,⟨⟨(R u6 Z642 6),Z4025,(R u6 Z642 6),(R u6 Z642 6)⟩,Z1512,Z2280,(R (R (R (R Z3076 u44 44) u52 52) u58 58) u59 59)⟩,⟨⟨Z845,Z4105,Z845,Z845⟩,Z1752,Z2404,Z3331⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3641,(R u70 Z277 70),(R u70 Z277 70)⟩,(R u54 (R u6 Z1067 6) 54),(R u7 Z1967 7),Z2674⟩,⟨⟨(R u91 Z516 91),Z3811,(R u91 Z516 91),(R u91 Z516 91)⟩,(R Z1321 u122 122),(R (R Z2164 u105 105) u122 122),Z2820⟩,⟨⟨(R u70 Z677 70),Z4042,(R u70 Z677 70),(R u70 Z677 70)⟩,(R u91 Z1578 91),Z2332,(R u125 (R u121 Z3144 121) 125)⟩,⟨⟨Z886,Z4121,Z886,Z886⟩,Z1789,Z2431,Z3385⟩⟩,⟨⟨⟨(R u1 Z377 1),Z3690,(R u1 Z377 1),(R u1 Z377 1)⟩,(R u7 Z1122 7),(R u71 Z2003 71),Z2690⟩,⟨⟨Z559,Z3858,Z559,Z559⟩,(R u91 Z1403 91),Z2205,Z2847⟩,⟨⟨(R u71 Z721 71),Z4059,(R u71 Z721 71),(R u71 Z721 71)⟩,(R (R Z1687 u105 105) u113 113),Z2357,(R (R Z3236 u59 59) u64 64)⟩,⟨⟨(R u91 Z933 91),Z4137,(R u91 Z933 91),(R u91 Z933 91)⟩,Z1830,Z2472,Z3434⟩⟩,⟨⟨⟨Z433,Z3724,Z433,Z433⟩,Z1163,Z2043,Z2712⟩,⟨⟨(R Z601 u5 5),Z3880,(R Z601 u5 5),(R Z601 u5 5)⟩,Z1440,Z2259,Z2902⟩,⟨⟨(R (R Z786 u72 72) u96 96),Z4089,(R (R Z786 u72 72) u96 96),(R (R Z786 u72 72) u96 96)⟩,Z1725,Z2382,Z3307⟩,⟨⟨(R Z976 u52 52),Z4153,(R Z976 u52 52),(R Z976 u52 52)⟩,Z1869,(R u57 Z2505 57),Z3505⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),Z3593,(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69)⟩,(R Z1025 u5 5),(R u54 (R u6 Z1924 6) 54),(R (R Z2618 u52 52) u59 59)⟩,⟨⟨Z474,Z3775,Z474,Z474⟩,Z1286,Z2122,(R u54 Z2776 54)⟩,⟨⟨(R u6 Z650 6),Z4029,(R u6 Z650 6),(R u6 Z650 6)⟩,Z1526,(R Z2300 u61 61),Z3097⟩,⟨⟨Z856,Z4109,Z856,Z856⟩,(R Z1768 u3 3),Z2412,Z3339⟩⟩,⟨⟨⟨(R u7 Z295 7),Z3651,(R u7 Z295 7),(R u7 Z295 7)⟩,(R u54 (R u6 Z1077 6) 54),(R u7 Z1974 7),Z2678⟩,⟨⟨Z528,Z3823,Z528,Z528⟩,(R u91 Z1365 91),(R Z2169 u122 122),Z2829⟩,⟨⟨(R u7 Z691 7),Z4046,(R u7 Z691 7),(R u7 Z691 7)⟩,(R u1 Z1644 1),Z2336,(R u125 Z3155 125)⟩,⟨⟨(R Z896 u66 66),Z4125,(R Z896 u66 66),(R Z896 u66 66)⟩,(R Z1798 u67 67),Z2435,Z3403⟩⟩,⟨⟨⟨(R u1 Z385 1),Z3703,(R u1 Z385 1),(R u1 Z385 1)⟩,(R u7 Z1129 7),Z2016,Z2694⟩,⟨⟨Z572,Z3862,Z572,Z572⟩,(R u91 Z1410 91),(R (R Z2220 u105 105) u123 123),Z2854⟩,⟨⟨(R u71 Z729 71),(R (R Z4077 u32 32) u96 96),(R u71 Z729 71),(R u71 Z729 71)⟩,Z1698,Z2361,(R u125 Z3241 125)⟩,⟨⟨(R u91 Z942 91),Z4141,(R u91 Z942 91),(R u91 Z942 91)⟩,Z1839,Z2483,Z3445⟩⟩,⟨⟨⟨(R Z442 u2 2),Z3739,(R Z442 u2 2),(R Z442 u2 2)⟩,Z1196,Z2054,(R (R Z2749 u113 113) u118 118)⟩,⟨⟨Z610,Z3884,Z610,Z610⟩,(R Z1453 u61 61),Z2263,(R Z2908 u118 118)⟩,⟨⟨(R u1 Z795 1),(R (R Z4093 u32 32) u96 96),(R u1 Z795 1),(R u1 Z795 1)⟩,Z1733,Z2386,(R Z3315 u96 96)⟩,⟨⟨Z981,Z4157,Z981,Z981⟩,Z1880,(R u54 Z2547 54),Z3517⟩⟩⟩,⟨⟨⟨⟨Z187,Z3610,Z187,Z187⟩,Z1041,(R u70 Z1940 70),Z2627⟩,⟨⟨(R (R Z500 u3 3) u27 27),Z3782,(R (R Z500 u3 3) u27 27),(R (R Z500 u3 3) u27 27)⟩,(R Z1294 u58 58),(R (R Z2140 u44 44) u58 58),Z2808⟩,⟨⟨(R u70 Z661 70),Z4034,(R u70 Z661 70),(R u70 Z661 70)⟩,(R Z1531 u96 96),(R u125 Z2312 125),(R (R Z3101 u122 122) u123 123)⟩,⟨⟨(R Z868 u2 2),Z4113,(R Z868 u2 2),(R Z868 u2 2)⟩,Z1774,Z2416,Z3372⟩⟩,⟨⟨⟨(R u71 Z311 71),Z3658,(R u71 Z311 71),(R u71 Z311 71)⟩,(R u70 Z1095 70),Z1979,Z2682⟩,⟨⟨Z533,Z3830,Z533,Z533⟩,(R (R u91 Z1373 91) u123 123),Z2188,Z2837⟩,⟨⟨(R u7 Z700 7),Z4051,(R u7 Z700 7),(R u7 Z700 7)⟩,(R u1 Z1653 1),Z2341,(R u125 Z3194 125)⟩,⟨⟨Z905,Z4129,Z905,Z905⟩,(R Z1821 u44 44),(R (R Z2458 u44 44) u64 64),Z3413⟩⟩,⟨⟨⟨(R u65 Z399 65),Z3712,(R u65 Z399 65),(R u65 Z399 65)⟩,(R u71 Z1144 71),Z2023,Z2698⟩,⟨⟨Z577,Z3868,Z577,Z577⟩,Z1417,Z2251,Z2859⟩,⟨⟨Z739,Z4081,Z739,Z739⟩,Z1710,Z2368,(R Z3262 u123 123)⟩,⟨⟨Z953,Z4145,Z953,Z953⟩,Z1848,Z2487,Z3470⟩⟩,⟨⟨⟨Z451,Z3756,Z451,Z451⟩,(R (R Z1214 u72 72) u96 96),(R Z2063 u72 72),(R u54 Z2757 54)⟩,⟨⟨Z619,Z4016,Z619,Z619⟩,Z1481,Z2267,(R u57 Z2926 57)⟩,⟨⟨(R u1 Z806 1),(R (R Z4097 u32 32) u96 96),(R u1 Z806 1),(R u1 Z806 1)⟩,(R Z1743 u66 66),Z2392,Z3319⟩,⟨⟨Z988,Z4161,Z988,Z988⟩,(R Z1901 u69 69),Z2583,Z3545⟩⟩⟩,⟨⟨⟨⟨(R u6 Z261 6),Z3629,(R u6 Z261 6),(R u6 Z261 6)⟩,(R Z1054 u69 69),(R Z1952 u118 118),(R (R Z2642 u113 113) u123 123)⟩,⟨⟨Z507,Z3789,Z507,Z507⟩,(R (R Z1317 u89 89) u122 122),Z2154,Z2815⟩,⟨⟨(R u70 Z670 70),Z4038,(R u70 Z670 70),(R u70 Z670 70)⟩,(R (R Z1555 u27 27) u32 32),(R Z2324 u105 105),(R u125 (R u121 Z3137 121) 125)⟩,⟨⟨Z878,Z4117,Z878,Z878⟩,Z1780,Z2425,Z3378⟩⟩,⟨⟨⟨Z368,Z3666,Z368,Z368⟩,Z1110,(R u71 Z1994 71),Z2686⟩,⟨⟨(R Z552 u44 44),Z3839,(R Z552 u44 44),(R Z552 u44 44)⟩,Z1390,(R (R Z2194 u44 44) u59 59),Z2841⟩,⟨⟨(R u7 Z706 7),Z4055,(R u7 Z706 7),(R u7 Z706 7)⟩,Z1661,Z2346,Z3231⟩,⟨⟨(R u91 Z926 91),Z4133,(R u91 Z926 91),(R u91 Z926 91)⟩,Z1826,Z2464,Z3424⟩⟩,⟨⟨⟨Z424,Z3718,Z424,Z424⟩,(R u71 Z1152 71),(R Z2034 u8 8),(R u54 Z2703 54)⟩,⟨⟨Z586,Z3876,Z586,Z586⟩,Z1430,Z2255,(R (R Z2884 u52 52) u64 64)⟩,⟨⟨(R (R Z763 u8 8) u32 32),Z4085,(R (R Z763 u8 8) u32 32),(R (R Z763 u8 8) u32 32)⟩,Z1720,Z2374,Z3298⟩,⟨⟨Z962,Z4149,Z962,Z962⟩,Z1857,(R u57 Z2497 57),Z3491⟩⟩,⟨⟨⟨Z459,Z3760,Z459,Z459⟩,(R u57 Z1234 57),(R u57 Z2074 57),(R u54 Z2761 54)⟩,⟨⟨Z633,Z4021,Z633,Z633⟩,Z1490,Z2273,Z3052⟩,⟨⟨(R u65 Z821 65),(R (R Z4101 u32 32) u96 96),(R u65 Z821 65),(R u65 Z821 65)⟩,Z1747,Z2396,Z3323⟩,⟨⟨Z993,Z4165,Z993,Z993⟩,Z1905,(R (R (R Z2592 u113 113) u118 118) u122 122),Z3564⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2438848 ok2438848)
