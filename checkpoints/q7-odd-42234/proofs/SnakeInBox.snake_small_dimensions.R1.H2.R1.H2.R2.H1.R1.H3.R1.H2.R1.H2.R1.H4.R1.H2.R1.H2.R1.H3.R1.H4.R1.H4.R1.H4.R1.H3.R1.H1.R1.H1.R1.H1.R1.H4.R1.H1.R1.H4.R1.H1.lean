import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1_H4_R1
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
private def s2471399 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 811091) (lf 155653) (lf 155653)) (node (lf 12013887651) (lf 3506559) (lf 12013887651) (lf 12013887651)) (lf 855786745484361882) (lf 52232909840411)) (node (node (lf 647199) (lf 17249018081) (lf 647199) (lf 647199)) (node (lf 89464347826477860678565896) (lf 15704580202) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (lf 17248526521) (lf 53332690034719)) (node (node (lf 7822230220957885309060) (lf 3522857) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 16040452267) (lf 138549740404776) (lf 16040452267) (lf 16040452267)) (lf 15637995657) (lf 7047258211)) (node (node (lf 4093878299) (lf 3277149) (lf 4093878299) (lf 4093878299)) (node (lf 105015642841239) (lf 139653278580836) (lf 105015642841239) (lf 105015642841239)) (lf 16040845519) (lf 131407411962059))) (node (node (node (lf 1597587) (lf 140754200363192) (lf 1597587) (lf 1597587)) (node (lf 125906229436579) (lf 12214255621) (lf 125906229436579) (lf 125906229436579)) (lf 103916399665309) (lf 120410684874907)) (node (node (lf 401425) (lf 3178761) (lf 401425) (lf 401425)) (node (lf 1400875) (lf 12215001142) (lf 1400875) (lf 1400875)) (lf 5033746499) (lf 17114587355)) (node (node (lf 6715326495144419672198) (lf 3359031) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 1466419) (lf 119858981978166) (lf 1466419) (lf 1466419)) (lf 12175256455500821782594) (lf 61029808365607)) (node (node (lf 8117414157133615939732) (lf 3457381) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 66524279119913) (lf 5704933395) (lf 8389484621))) (node (node (node (lf 1122439) (lf 17181941980) (lf 1122439) (lf 1122439)) (node (lf 56628540137507) (lf 917509) (lf 56628540137507) (lf 56628540137507)) (lf 69823216705583) (lf 53332555767837)) (node (node (lf 10134659219) (lf 3391763) (lf 10134659219) (lf 10134659219)) (node (lf 1053937981860438178) (lf 1187952) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 55531042086981) (lf 123710025212065)) (node (node (lf 6789122479188201341064) (lf 3277119) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 12550824083) (lf 136351925076026) (lf 12550824083) (lf 12550824083)) (lf 5436448843) (lf 1071983720075411622)) (node (node (lf 12819095707) (lf 3375473) (lf 12819095707) (lf 12819095707)) (lf 12416622745) (lf 51132995624981) (lf 62129856897071))) (node (node (node (lf 1286289) (lf 141304358756543) (lf 1286289) (lf 1286289)) (node (lf 8486285992611741450374) (lf 12080701492) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 105015911309471) (lf 123709890928845)) (node (node (lf 46732801187861) (lf 3211553) (lf 46732801187861) (lf 46732801187861)) (node (lf 12684992677) (lf 128653061865496) (lf 12684992677) (lf 12684992677)) (lf 1468229558381068294) (lf 6913024067)) (node (node (lf 120407194837147) (lf 3457359) (lf 120407194837147) (lf 120407194837147)) (node (lf 103915996881045) (lf 14630649946) (lf 103915996881045) (lf 103915996881045)) (lf 5302214727) (lf 16712016103)) (node (node (lf 1335331) (lf 3506553) (lf 1335331) (lf 1335331)) (lf 94905178124558541550665754) (lf 14899888326) (lf 140203773452463)))) (node (node (node (node (lf 548871) (lf 1859795) (lf 548871) (lf 548871)) (node (lf 29139809902627) (lf 1089543) (lf 29139809902627) (lf 29139809902627)) (lf 68723570860085) (lf 104576584825608357357895706)) (node (node (lf 1433745) (lf 3195139) (lf 1433745) (lf 1433745)) (node (lf 128105521160359) (lf 16644104312) (lf 128105521160359) (lf 128105521160359)) (lf 17248493745) (lf 69825364451359)) (node (node (lf 10256524826167014998022) (lf 3260715) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 8781505959783715651750) (lf 116560312827956) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 127557309087940) (lf 128108474425541)) (node (node (lf 4093878293) (lf 3318163) (lf 4093878293) (lf 4093878293)) (node (lf 855785096552530070) (lf 138553901154406) (lf 855785096552530070) (lf 855785096552530070)) (lf 62128917192783) (lf 130857656139978))) (node (node (node (lf 73733) (lf 8389615707) (lf 73733) (lf 73733)) (node (lf 125906229502117) (lf 14227767301) (lf 125906229502117) (lf 125906229502117)) (lf 12685058221) (lf 990912328639266970)) (node (node (lf 1450129) (lf 3178765) (lf 1450129) (lf 1450129)) (node (lf 10994736874783114616866) (lf 14228267092) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 13356277955) (lf 17114587343)) (node (node (lf 2214797333) (lf 3522871) (lf 2214797333) (lf 2214797333)) (node (lf 3557187603) (lf 128655075131446) (lf 3557187603) (lf 3557187603)) (lf 129206509478091) (lf 13208337187768711561254)) (node (node (lf 6375612447) (lf 3424615) (lf 6375612447) (lf 6375612447)) (lf 11511308765289750265880) (lf 1745107) (lf 7584129069))) (node (node (node (lf 1122313) (lf 16980345020) (lf 1122313) (lf 1122313)) (node (lf 88859811120685952352403462) (lf 16912449541) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (lf 11732412989545260630046) (lf 68725718556701)) (node (node (lf 10403111059) (lf 3277077) (lf 10403111059) (lf 10403111059)) (node (lf 4094009387) (lf 16912621692) (lf 4094009387) (lf 4094009387)) (lf 14295802051) (lf 1153045214564942032)) (node (node (lf 828750302635278472) (lf 3178821) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 33538930286629) (lf 123159530176596) (lf 33538930286629) (lf 33538930286629)) (lf 761933) (lf 57731273498665)) (node (node (lf 14966841503) (lf 3482023) (lf 14966841503) (lf 14966841503)) (lf 136901614280857) (lf 12544200348022960848916) (lf 61030076833839))) (node (node (node (lf 1417349) (lf 140754602934462) (lf 1417349) (lf 1417349)) (node (lf 1384489) (lf 12483354682) (lf 1384489) (lf 1384489)) (lf 140200551833775) (lf 139103322218653)) (node (node (lf 99516071190675) (lf 3457315) (lf 99516071190675) (lf 99516071190675)) (node (lf 7449485359) (lf 139648178307096) (lf 7449485359) (lf 7449485359)) (lf 1695943) (lf 106993846205060452603936802)) (node (node (lf 102815008776339) (lf 3342673) (lf 102815008776339) (lf 102815008776339)) (node (lf 846776247694688404) (lf 125359358771296) (lf 846776247694688404) (lf 846776247694688404)) (lf 7449731143) (lf 136904835899561)) (node (node (lf 2886000675) (lf 3375485) (lf 2886000675) (lf 2886000675)) (lf 105016045559963) (lf 14899789974) (lf 1144045712696787118)))) (node (node (node (node (lf 9518817198302440767492) (lf 2039929) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 55528357437477) (lf 1089553) (lf 55528357437477) (lf 55528357437477)) (lf 68723570810909) (lf 122610379350219)) (node (node (lf 1695879) (lf 3293443) (lf 1695879) (lf 1695879)) (node (lf 128104447385737) (lf 17046757502) (lf 128104447385737) (lf 128104447385737)) (lf 1153025970829459616) (lf 140202833862875)) (node (node (lf 100615582834835) (lf 3244337) (lf 100615582834835) (lf 100615582834835)) (node (lf 11215841098488869093392) (lf 126455917625396) (lf 11215841098488869093392) (lf 11215841098488869093392)) (lf 127557309087880) (lf 127558718603428)) (node (node (lf 12684861595) (lf 3490145) (lf 12684861595) (lf 12684861595)) (node (lf 1515577) (lf 138554169589866) (lf 1515577) (lf 1515577)) (lf 14027448525) (lf 1071985919098699946))) (node (node (node (lf 1122437) (lf 8523833403) (lf 1122437) (lf 1122437)) (node (lf 8412526040113556504708) (lf 15033171973) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 16980091037) (lf 53332555817037)) (node (node (lf 1812111379) (lf 3293453) (lf 1812111379) (lf 1812111379)) (node (lf 102815948431523) (lf 15033573472) (lf 102815948431523) (lf 102815948431523)) (lf 13624729795) (lf 6510338141)) (node (node (lf 88520954929301) (lf 3391803) (lf 88520954929301) (lf 88520954929301)) (node (lf 12282405043) (lf 139650191573046) (lf 12282405043) (lf 12282405043)) (lf 120410416439491) (lf 128108608643271)) (node (node (lf 4228112407) (lf 3391851) (lf 4228112407) (lf 4228112407)) (lf 136901614297269) (lf 1794259) (lf 8389435437))) (node (node (node (lf 6198790635083801870468) (lf 69826438225983) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 100617059377319) (lf 139271) (lf 100617059377319) (lf 100617059377319)) (lf 12819325087) (lf 123709890977997)) (node (node (lf 7748434236364146507923) (lf 3277079) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 401453) (lf 98966247473176) (lf 401453) (lf 401453)) (lf 125908377182403) (lf 1153045214564843680)) (node (node (lf 50029859676187) (lf 3162439) (lf 50029859676187) (lf 50029859676187)) (node (lf 11363464596172608782356) (lf 14227996756) (lf 11363464596172608782356) (lf 11363464596172608782356)) (lf 14027432133) (lf 66528037642341)) (node (node (lf 10625756950164884652048) (lf 3424627) (lf 10625756950164884652048) (lf 10625756950164884652048)) (lf 136901614182553) (lf 120960574963860) (lf 69826438291503))) (node (node (node (lf 1679533) (lf 141304359002337) (lf 1679533) (lf 1679533)) (node (lf 31339370061863) (lf 14630838362) (lf 31339370061863) (lf 31339370061863)) (lf 12819341489) (lf 8265136760400524181660)) (node (node (lf 117110136283283) (lf 3211559) (lf 117110136283283) (lf 117110136283283)) (node (lf 7449468967) (lf 116559507521576) (lf 7449468967) (lf 7449468967)) (lf 127007486173379) (lf 15369789603)) (node (node (lf 837756402579759250) (lf 3391829) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 34638307680295) (lf 136354475212896) (lf 34638307680295) (lf 34638307680295)) (lf 14027448519) (lf 1925227)) (node (node (lf 87650737709102135901454371) (lf 3473789) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (lf 105015911276715) (lf 8120868889) (lf 7584210993)))) (node (node (node (node (lf 1204359) (lf 17181909224) (lf 1204359) (lf 1204359)) (node (lf 99517145063587) (lf 11274616837) (lf 99517145063587) (lf 99517145063587)) (lf 12685107373) (lf 121510733373595)) (node (node (lf 927837191354318982) (lf 3449251) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 8560081976655523119240) (lf 11275477032) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 1597507) (lf 15101321375)) (node (node (lf 12282175639) (lf 3424565) (lf 12282175639) (lf 12282175639)) (node (lf 11879702701) (lf 138550545711156) (lf 11879702701) (lf 11879702701)) (lf 58829979623499) (lf 127558718357668)) (node (node (lf 14832378013) (lf 3342691) (lf 14832378013) (lf 14832378013)) (node (lf 31339772715033) (lf 17046683760) (lf 31339772715033) (lf 31339772715033)) (lf 1008921229322190992) (lf 7584178221))) (node (node (node (lf 73735) (lf 2072701) (lf 73735) (lf 73735)) (node (lf 30239724216359) (lf 15435874309) (lf 30239724216359) (lf 30239724216359)) (lf 1564735) (lf 68725718605901)) (node (node (lf 5570224147) (lf 3244303) (lf 5570224147) (lf 5570224147)) (node (lf 129204361715875) (lf 15436226662) (lf 129204361715875) (lf 129204361715875)) (lf 15235375299) (lf 6510321697)) (node (node (lf 101715094462601) (lf 3277117) (lf 101715094462601) (lf 101715094462601)) (node (lf 12550856883) (lf 125356808634426) (lf 12550856883) (lf 12550856883)) (lf 981897982156300482) (lf 1071984270166999238)) (node (node (lf 10805829783) (lf 3162479) (lf 10805829783) (lf 10805829783)) (lf 101717107875993) (lf 14698569875) (lf 62129856929895))) (node (node (node (lf 368669) (lf 1720444884026638398) (lf 368669) (lf 368669)) (node (lf 127005338427555) (lf 10201653272) (lf 127005338427555) (lf 127005338427555)) (lf 17114325175) (lf 139103053766869)) (node (node (lf 29139004465171) (lf 3195163) (lf 29139004465171) (lf 29139004465171)) (node (lf 11611234469) (lf 119856968712216) (lf 11611234469) (lf 11611234469)) (lf 125908377247941) (lf 7181475939)) (node (node (lf 50031738707987) (lf 3162443) (lf 50031738707987) (lf 50031738707987)) (node (lf 103915996995749) (lf 123159932829786) (lf 103915996995749) (lf 103915996995749)) (lf 1695823) (lf 13282196226605860028456)) (node (node (lf 10805813401) (lf 3408249) (lf 10805813401) (lf 10805813401)) (lf 67624193466427) (lf 14967005383) (lf 131407411994799))) (node (node (node (lf 647185) (lf 17249067233) (lf 647185) (lf 647185)) (node (lf 89464347826477860678582308) (lf 15301927012) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (lf 17248542905) (lf 9298167940976408625308)) (node (node (lf 117110136348821) (lf 3375401) (lf 117110136348821) (lf 117110136348821)) (node (lf 12819243183) (lf 126455112319016) (lf 12819243183) (lf 12819243183)) (lf 15637995717) (lf 15772442819)) (node (node (lf 981886983952621714) (lf 3359067) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 11437233557518980268054) (lf 128658162139236) (lf 11437233557518980268054) (lf 11437233557518980268054)) (lf 14966972619) (lf 7181262891)) (node (node (lf 15235063971) (lf 3383707) (lf 15235063971) (lf 15235063971)) (lf 855787295844221098) (lf 1794139) (lf 13577312605488242360368))))) (node (node (node (node (node (lf 286725) (lf 811059) (lf 286725) (lf 286725)) (node (lf 15235113123) (lf 3539327) (lf 15235113123) (lf 15235113123)) (lf 1548349) (lf 50033349713947)) (node (node (lf 647215) (lf 1157564759124410592) (lf 647215) (lf 647215)) (node (lf 128104447402149) (lf 917511) (lf 128104447402149) (lf 128104447402149)) (lf 12685025441) (lf 69825498701903)) (node (node (lf 1237015) (lf 3162411) (lf 1237015) (lf 1237015)) (node (lf 12819226791) (lf 139649252048936) (lf 12819226791) (lf 12819226791)) (lf 15638077637) (lf 6778806309)) (node (node (lf 6241361947) (lf 3342685) (lf 6241361947) (lf 6241361947)) (node (lf 100617327796375) (lf 128658296356966) (lf 100617327796375) (lf 100617327796375)) (lf 8781650092566125297862) (lf 131407411962027))) (node (node (node (lf 1597603) (lf 140754200363192) (lf 1597603) (lf 1597603)) (node (lf 99517413531813) (lf 12214902838) (lf 99517413531813) (lf 99517413531813)) (lf 139100906021045) (lf 999920078253867210)) (node (node (lf 663569) (lf 3211529) (lf 663569) (lf 663569)) (node (lf 32438613270563) (lf 12482723857) (lf 32438613270563) (lf 32438613270563)) (lf 5570617411) (lf 14967070879)) (node (node (lf 1253401) (lf 3408183) (lf 1253401) (lf 1253401)) (node (lf 3691421747) (lf 123157516910646) (lf 3691421747) (lf 3691421747)) (lf 12175328513094859710530) (lf 56631493189671)) (node (node (lf 1302559) (lf 3539301) (lf 1302559) (lf 1302559)) (lf 66524279119897) (lf 6107586627) (lf 8389484589))) (node (node (node (lf 1237127) (lf 17181941948) (lf 1237127) (lf 1237127)) (node (lf 56628540203047) (lf 1089648) (lf 56628540203047) (lf 56628540203047)) (lf 69823216705567) (lf 68725987057741)) (node (node (lf 10403094675) (lf 3522835) (lf 10403094675) (lf 10403094675)) (node (lf 1053944579064422562) (lf 16643981329) (lf 1053944579064422562) (lf 1053944579064422562)) (lf 11953868503918561476612) (lf 141302345490641)) (node (node (lf 720660063086346376) (lf 3309887) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 6863008549520194945170) (lf 138550948364346) (lf 6863008549520194945170) (lf 6863008549520194945170)) (lf 630859) (lf 1908841)) (node (node (lf 14966579355) (lf 3408241) (lf 14966579355) (lf 14966579355)) (lf 16711622837) (lf 46734814781461) (lf 69826572574799))) (node (node (node (lf 1417361) (lf 140203773386943) (lf 1417361) (lf 1417361)) (node (lf 8486322021408760414342) (lf 12214255623) (lf 8486322021408760414342) (lf 8486322021408760414342)) (lf 140200551866551) (lf 139103322218709)) (node (node (lf 83417800140907063963435012) (lf 3244321) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 846773498580123812) (lf 10201464856) (lf 846773498580123812) (lf 846773498580123812)) (lf 13893165251) (lf 6913024035)) (node (node (lf 102814874558611) (lf 3490127) (lf 102814874558611) (lf 102814874558611)) (node (lf 846777897163571364) (lf 136354072559706) (lf 846777897163571364) (lf 846777897163571364)) (lf 6375989323) (lf 136904835915945)) (node (node (lf 2617548835) (lf 3539321) (lf 2617548835) (lf 2617548835)) (lf 94905178115550791936065562) (lf 122059885166742) (lf 1144045712696983758)))) (node (node (node (node (lf 286739) (lf 1859763) (lf 286739) (lf 286739)) (node (lf 55528088969251) (lf 1106053) (lf 55528088969251) (lf 55528088969251)) (lf 68723570860077) (lf 104576584816600607743361050)) (node (node (lf 1695889) (lf 3219847) (lf 1695889) (lf 1695889)) (node (lf 128104984289445) (lf 16912449543) (lf 128104984289445) (lf 128104984289445)) (lf 17248428193) (lf 12913153249393756454942)) (node (node (lf 10256632912558071889926) (lf 3309867) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 1450033) (lf 119858847760436) (lf 1450033) (lf 1450033)) (lf 114362498449544) (lf 128108474425509)) (node (node (lf 6241361941) (lf 3342687) (lf 6241361941) (lf 6241361941)) (node (lf 828762948696850582) (lf 139653412798566) (lf 828762948696850582) (lf 828762948696850582)) (lf 62128917192781) (lf 130857656139946))) (node (node (node (lf 172037) (lf 8389615675) (lf 172037) (lf 172037)) (node (lf 6641602578041397330052) (lf 14228168788) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 12685058205) (lf 999919527894007962)) (node (node (lf 1712273) (lf 3195149) (lf 1712273) (lf 1712273)) (node (lf 10994736881380318609451) (lf 14630469649) (lf 10994736881380318609451) (lf 10994736881380318609451)) (lf 13624713411) (lf 17114587295)) (node (node (lf 1677893641) (lf 3178809) (lf 1677893641) (lf 1677893641)) (node (lf 3959873587) (lf 12214730806) (lf 3959873587) (lf 3959873587)) (lf 120410282221763) (lf 13208364209916567142438)) (node (node (lf 2080595991) (lf 3457383) (lf 2080595991) (lf 2080595991)) (lf 12416639157) (lf 14698586323) (lf 8389533773))) (node (node (node (lf 9739988966106397196292) (lf 140754468700348) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 96218610196643) (lf 16912523388) (lf 96218610196643) (lf 96218610196643)) (lf 11732696719070832476190) (lf 105180088500219139439820828)) (node (node (lf 12013723795) (lf 3162391) (lf 12013723795) (lf 12013723795)) (node (lf 368683) (lf 17046683665) (lf 368683) (lf 368683)) (lf 15369543875) (lf 1013431976714698912)) (node (node (lf 828750302635262088) (lf 3195205) (lf 828750302635262088) (lf 828750302635262088)) (node (lf 33538930286613) (lf 125358553464916) (lf 33538930286613) (lf 33538930286613)) (lf 14027432139) (lf 66528037642343)) (node (node (lf 8191210140627843104918) (lf 3539313) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 12416524441) (lf 121510330785941) (lf 69826438324303))) (node (node (node (lf 1679493) (lf 1153061708313116862) (lf 1679493) (lf 1679493)) (node (lf 26940786663461) (lf 14227767303) (lf 26940786663461) (lf 26940786663461)) (lf 140200551833759) (lf 139103053717709)) (node (node (lf 117108257235091) (lf 3195173) (lf 117108257235091) (lf 117108257235091)) (node (lf 4228243499) (lf 98967321215016) (lf 4228243499) (lf 4228243499)) (lf 15503843527) (lf 15504023779)) (node (node (lf 120407194820755) (lf 3227987) (lf 120407194820755) (lf 120407194820755)) (node (lf 846777897163456660) (lf 126458870415456) (lf 846777897163456660) (lf 846777897163456660)) (lf 7449862223) (lf 15638241449)) (node (node (lf 3422871587) (lf 3391869) (lf 3422871587) (lf 3422871587)) (lf 103916399648939) (lf 122059885166742) (lf 1144045712428351662)))) (node (node (node (node (lf 1204357) (lf 8121032761) (lf 1204357) (lf 1204357)) (node (lf 55528894308389) (lf 1187973) (lf 55528894308389) (lf 55528894308389)) (lf 11658617006051033448476) (lf 122610379350171)) (node (node (lf 1433759) (lf 3326211) (lf 1433759) (lf 1433759)) (node (lf 128104984289417) (lf 10200743953) (lf 128104984289417) (lf 128104984289417)) (lf 1153025970829394080) (lf 123710025195679)) (node (node (lf 10268893331) (lf 3309873) (lf 10268893331) (lf 10268893331)) (node (lf 11216124826914795126800) (lf 128654940913716) (lf 11216124826914795126800) (lf 11216124826914795126800)) (lf 127557309071496) (lf 1044961022799544484)) (node (node (lf 14832345243) (lf 3514795) (lf 14832345243) (lf 14832345243)) (node (lf 31339772813353) (lf 139653681234026) (lf 31339772813353) (lf 31339772813353)) (lf 123709085573325) (lf 7584178277))) (node (node (node (lf 1220741) (lf 8255266907) (lf 1220741) (lf 1220741)) (node (lf 1368103) (lf 15033475168) (lf 1368103) (lf 1368103)) (lf 139100905971885) (lf 68725987057755)) (node (node (lf 3422724115) (lf 3326221) (lf 3422724115) (lf 3422724115)) (node (lf 129204227498147) (lf 15301640209) (lf 129204227498147) (lf 129204227498147)) (lf 14161600707) (lf 53332690051153)) (node (node (lf 84122774184073) (lf 3440955) (lf 84122774184073) (lf 84122774184073)) (node (lf 12550840499) (lf 116560715481146) (lf 12550840499) (lf 12550840499)) (lf 129206509461699) (lf 131407277777095)) (node (node (lf 6375596055) (lf 3441003) (lf 6375596055) (lf 6375596055)) (lf 12416639145) (lf 1728707) (lf 13429734147099646853164))) (node (node (node (lf 237585) (lf 1720444884832075870) (lf 237585) (lf 237585)) (node (lf 127005338443943) (lf 1187847) (lf 127005338443943) (lf 127005338443943)) (lf 17114325179) (lf 139103322218715)) (node (node (lf 1220629) (lf 3424537) (lf 1220629) (lf 1220629)) (node (lf 368677) (lf 100065759117336) (lf 368677) (lf 368677)) (lf 14295867589) (lf 1153045214430625952)) (node (node (lf 50029725442067) (lf 3211591) (lf 50029725442067) (lf 50029725442067)) (node (lf 11363446580124630417428) (lf 136353669906516) (lf 11363446580124630417428) (lf 11363446580124630417428)) (lf 14832771277) (lf 62129454227497)) (node (node (lf 10805829785) (lf 3506547) (lf 10805829785) (lf 10805829785)) (lf 9150418326558640242840) (lf 117112082825364) (lf 110620845065368920025317422))) (node (node (node (lf 918828892453732484) (lf 17249067261) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 31339370061861) (lf 15033171975) (lf 31339370061861) (lf 31339370061861)) (lf 12819341473) (lf 9298167940976811344028)) (node (node (lf 99516339658901) (lf 3227943) (lf 99516339658901) (lf 99516339658901)) (node (lf 7449600047) (lf 119858042454056) (lf 7449600047) (lf 7449600047)) (lf 15503777987) (lf 15772475619)) (node (node (lf 981871590655615122) (lf 3424597) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 34638307581975) (lf 138553498501216) (lf 34638307581975) (lf 34638307581975)) (lf 14966989007) (lf 7449960491)) (node (node (lf 11208532131) (lf 3506557) (lf 11208532131) (lf 11208532131)) (lf 105015911276699) (lf 8120967193) (lf 62129856913489)))) (node (node (node (node (lf 1335431) (lf 140754200363192) (lf 1335431) (lf 1335431)) (node (lf 125905424130211) (lf 11275378728) (lf 125905424130211) (lf 125905424130211)) (lf 12685107357) (lf 122610245066955)) (node (node (lf 1187857) (lf 3482023) (lf 1187857) (lf 1187857)) (node (lf 8560118005452542083208) (lf 12080021521) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 4765294659) (lf 140202833862863)) (node (node (lf 10671546515) (lf 3473717) (lf 10671546515) (lf 10671546515)) (node (lf 11879702697) (lf 139650057355316) (lf 11879702697) (lf 11879702697)) (lf 50033081278531) (lf 1892455)) (node (node (lf 12684861589) (lf 3375461) (lf 12684861589) (lf 12684861589)) (node (lf 66524279136297) (lf 138555109113976) (lf 66524279136297) (lf 66524279136297)) (lf 1728595) (lf 8389484645))) (node (node (node (lf 188423) (lf 8389369917) (lf 188423) (lf 188423)) (node (lf 56628003282983) (lf 15436128358) (lf 56628003282983) (lf 56628003282983)) (lf 34638576148527) (lf 68725718605853)) (node (node (lf 3422773267) (lf 3260687) (lf 3422773267) (lf 3422773267)) (node (lf 129205167055019) (lf 15704342545) (lf 129205167055019) (lf 129205167055019)) (lf 8338874188302428700867) (lf 12986944728738600452128)) (node (node (lf 88520954912905) (lf 3309885) (lf 88520954912905) (lf 88520954912905)) (node (lf 12282388643) (lf 126456320278586) (lf 12282388643) (lf 12282388643)) (lf 1053955576194228418) (lf 1071984270166999206)) (node (node (lf 12819112095) (lf 3285391) (lf 12819112095) (lf 12819112095)) (lf 136901614297257) (lf 1744981) (lf 69826572574827))) (node (node (node (lf 630813) (lf 14093884496544365527102) (lf 630813) (lf 630813)) (node (lf 127005875298467) (lf 11274616839) (lf 127005875298467) (lf 127005875298467)) (lf 17114325167) (lf 121510733455517)) (node (node (lf 46732801122323) (lf 3244315) (lf 46732801122323) (lf 46732801122323)) (node (lf 12684992683) (lf 123155503644696) (lf 12684992683) (lf 12684992683)) (lf 8412670172895966150788) (lf 6778806339)) (node (node (lf 10404224882845128286226) (lf 3195211) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 103915996995733) (lf 125358956118106) (lf 103915996995733) (lf 103915996995733)) (lf 5436465227) (lf 136904835916005)) (node (node (lf 15100813469) (lf 3424633) (lf 15100813469) (lf 15100813469)) (lf 33539064487963) (lf 14967005335) (lf 140203773485263))) (node (node (node (lf 253959) (lf 141304224751841) (lf 253959) (lf 253959)) (node (lf 89464347790445215167578120) (lf 15435874311) (lf 89464347790445215167578120) (lf 89464347790445215167578120)) (lf 17248542897) (lf 1826911)) (node (node (lf 6641530511650192507012) (lf 3408169) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 16040468655) (lf 128654135607336) (lf 16040468655) (lf 16040468655)) (lf 13356277897) (lf 15772442787)) (node (node (lf 1286173) (lf 3391835) (lf 1286173) (lf 1286173)) (node (lf 11437260579666835849238) (lf 15301738596) (lf 11437260579666835849238) (lf 11437260579666835849238)) (lf 16040714443) (lf 61030076801099)) (node (node (lf 11476983971) (lf 3408255) (lf 11476983971) (lf 11476983971)) (lf 855787295844221082) (lf 52233044189211) (lf 1007715))))) (node (node (node (node (node (lf 155655) (lf 679987) (lf 155655) (lf 155655)) (node (lf 8338730055520019054755) (lf 57349) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 33539064504365) (lf 104576584825608357357961290)) (node (node (lf 9961593105864873607174) (lf 3162371) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 128104984289447) (lf 1106032) (lf 128104984289447) (lf 128104984289447)) (lf 17248526513) (lf 69825498701855)) (node (node (lf 30238247673875) (lf 3195179) (lf 30238247673875) (lf 30238247673875)) (node (lf 16040452263) (lf 100067638165556) (lf 16040452263) (lf 16040452263)) (lf 15637979273) (lf 7047258149)) (node (node (lf 2214830101) (lf 3162463) (lf 2214830101) (lf 2214830101)) (node (lf 105015642742935) (lf 15435956326) (lf 105015642742935) (lf 105015642742935)) (lf 1712209) (lf 131407411765419))) (node (node (node (lf 873787397950718084) (lf 8523849851) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 125905692598437) (lf 12482723845) (lf 125905692598437) (lf 125905692598437)) (lf 139100906021037) (lf 999920078253867162)) (node (node (lf 1187977) (lf 3227913) (lf 1187977) (lf 1187977)) (node (lf 58827831894059) (lf 12483436602) (lf 58827831894059) (lf 58827831894059)) (lf 6644359235) (lf 140202699612367)) (node (node (lf 1677910037) (lf 3424567) (lf 1677910037) (lf 1677910037)) (node (lf 3959857203) (lf 125356540198966) (lf 3959857203) (lf 3959857203)) (lf 113813212455107) (lf 13208364209916567371846)) (node (node (lf 2214846487) (lf 3359079) (lf 2214846487) (lf 2214846487)) (lf 66524279021593) (lf 6107586579) (lf 8389533797))) (node (node (node (lf 1368199) (lf 140754468700348) (lf 1368199) (lf 1368199)) (node (lf 88858040197222780681601030) (lf 16643981317) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 69823216672815) (lf 68725987057693)) (node (node (lf 12013707411) (lf 3195157) (lf 12013707411) (lf 12013707411)) (node (lf 1417261) (lf 16644186232) (lf 1417261) (lf 1417261)) (lf 11953940561512599404548) (lf 123710025113761)) (node (node (lf 828750302635278484) (lf 3350935) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 1482805) (lf 139650460008506) (lf 1482805) (lf 1482805)) (lf 663629) (lf 62129454243941)) (node (node (lf 12819095703) (lf 3441009) (lf 12819095703) (lf 12819095703)) (lf 101716973658265) (lf 6241820693) (lf 69826572574767))) (node (node (node (lf 1679505) (lf 140754603065566) (lf 1679505) (lf 1679505)) (node (lf 8486322024707362447494) (lf 12214919222) (lf 8486322024707362447494) (lf 8486322024707362447494)) (lf 140200551866543) (lf 123709890928797)) (node (node (lf 83418980732527781374738436) (lf 3277089) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 1433647) (lf 136349643374616) (lf 1433647) (lf 1433647)) (lf 1630403) (lf 7181459523)) (node (node (lf 120407060603027) (lf 3178833) (lf 120407060603027) (lf 120407060603027)) (node (lf 846777897163571348) (lf 138553095848026) (lf 846777897163571348) (lf 846777897163571348)) (lf 7449731147) (lf 15638257833)) (node (node (lf 2885984291) (lf 3187075) (lf 2885984291) (lf 2885984291)) (lf 94905178124557991190806554) (lf 14899888278) (lf 1144045712696983726)))) (node (node (node (node (lf 548883) (lf 1728691) (lf 548883) (lf 548883)) (node (lf 55528894275619) (lf 139269) (lf 55528894275619) (lf 55528894275619)) (lf 68723570860061) (lf 104576584825607806998102042)) (node (node (lf 1302663) (lf 3227907) (lf 1302663) (lf 1302663)) (node (lf 101716168319113) (lf 16912539772) (lf 101716168319113) (lf 101716168319113)) (lf 855787295642878112) (lf 15101321435)) (node (node (lf 10256632915856673923078) (lf 3178801) (lf 10256632915856673923078) (lf 10256632915856673923078)) (node (lf 62125695688745) (lf 123157382692916) (lf 62125695688745) (lf 62125695688745)) (lf 1044949476048404616) (lf 128108474179749)) (node (node (lf 10805813403) (lf 3375457) (lf 10805813403) (lf 10805813403)) (node (lf 855785096552431766) (lf 15704391786) (lf 855785096552431766) (lf 855785096552431766)) (lf 12396644407632502292496) (lf 130857655943338))) (node (node (node (lf 303109) (lf 8523833451) (lf 303109) (lf 303109)) (node (lf 8412490009117514285188) (lf 14630469637) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 16980091061) (lf 1810525)) (node (node (lf 1204243) (lf 3244301) (lf 1204243) (lf 1204243)) (node (lf 102816082665643) (lf 14630920282) (lf 102816082665643) (lf 102816082665643)) (lf 14161584323) (lf 9371954918371161129118)) (node (node (lf 3825410069) (lf 3211577) (lf 3825410069) (lf 3825410069)) (node (lf 3691405331) (lf 136351656640566) (lf 3691405331) (lf 3691405331)) (lf 129206375243971) (lf 13208364209366475784230)) (node (node (lf 4228112411) (lf 3539303) (lf 4228112411) (lf 4228112411)) (lf 101717107974313) (lf 14295916739) (lf 8389533741))) (node (node (node (lf 9740061023700435124228) (lf 2089087) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 100616656707747) (lf 17046683653) (lf 100616656707747) (lf 100616656707747)) (lf 12819325111) (lf 105181121517887267174711324)) (node (node (lf 12013756563) (lf 3211543) (lf 12013756563) (lf 12013756563)) (node (lf 3288703013) (lf 17046839422) (lf 3288703013) (lf 3288703013)) (lf 117111747289283) (lf 1153045214564941984)) (node (node (lf 1269787) (lf 3227973) (lf 1269787) (lf 1269787)) (node (lf 31339638464533) (lf 126458065109076) (lf 31339638464533) (lf 31339638464533)) (lf 13758980293) (lf 62129454243881)) (node (node (lf 1318945) (lf 3359091) (lf 1318945) (lf 1318945)) (lf 16711622825) (lf 121510330671253) (lf 69826438324271))) (node (node (node (lf 1417373) (lf 140203706269886) (lf 1417373) (lf 1417373)) (node (lf 31338833174565) (lf 14228185172) (lf 31338833174565) (lf 31338833174565)) (lf 9371806279240076607646) (lf 139103053717661)) (node (node (lf 99516339626131) (lf 3227941) (lf 99516339626131) (lf 99516339626131)) (node (lf 7449468971) (lf 100066832859176) (lf 7449468971) (lf 7449468971)) (lf 1892551) (lf 15772459235)) (node (node (lf 120409073901723) (lf 3277139) (lf 120409073901723) (lf 120409073901723)) (node (lf 1499191) (lf 128657893703776) (lf 1499191) (lf 1499191)) (lf 100949364644900102929465414) (lf 16712016041)) (node (node (lf 6644097059) (lf 3416479) (lf 6644097059) (lf 6644097059)) (lf 103916399648923) (lf 8120967253) (lf 7584211049)))) (node (node (node (node (lf 1335429) (lf 206716307046456) (lf 1335429) (lf 1335429)) (node (lf 88255274378863047984037892) (lf 10200743941) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 11658900734477227884572) (lf 121510733439179)) (node (node (lf 1695903) (lf 3350935) (lf 1695903) (lf 1695903)) (node (lf 6789194545579406164104) (lf 10201735192) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 1153025970560958624) (lf 15101321423)) (node (node (lf 100615985504407) (lf 3375413) (lf 100615985504407) (lf 100615985504407)) (node (lf 11216124826914660876304) (lf 12080513076) (lf 11216124826914660876304) (lf 11216124826914660876304)) (lf 1663051) (lf 1044961022799544484)) (node (node (lf 10805813397) (lf 3195235) (lf 10805813397) (lf 10805813397)) (node (lf 31339772813337) (lf 16643981424) (lf 31339772813337) (lf 31339772813337)) (lf 15101206735) (lf 8389533803))) (node (node (node (lf 1351813) (lf 8255266875) (lf 1351813) (lf 1351813)) (node (lf 30239321546787) (lf 15301640197) (lf 30239321546787) (lf 30239321546787)) (lf 139100905971869) (lf 53332555816989)) (node (node (lf 5570207763) (lf 3162383) (lf 5570207763) (lf 5570207763)) (node (lf 129205167038635) (lf 15302008932) (lf 129205167038635) (lf 129205167038635)) (lf 15235342531) (lf 6510338129)) (node (node (lf 101715094462613) (lf 3522875) (lf 101715094462613) (lf 101715094462613)) (node (lf 12148170915) (lf 119859250413626) (lf 12148170915) (lf 12148170915)) (lf 129207314800843) (lf 131407277777063)) (node (node (lf 6375858207) (lf 3457387) (lf 6375858207) (lf 6375858207)) (lf 12416639129) (lf 1728659) (lf 13429788190295175299116))) (node (node (node (lf 368657) (lf 1720444884832075838) (lf 368657) (lf 368657)) (node (lf 127005875314855) (lf 1187975) (lf 127005875314855) (lf 127005875314855)) (lf 12819292335) (lf 123709890977949)) (node (node (lf 29138736029715) (lf 3490073) (lf 29138736029715) (lf 29138736029715)) (node (lf 499757) (lf 102264782405656) (lf 499757) (lf 499757)) (lf 15369609413) (lf 1859683)) (node (node (lf 50031738724379) (lf 3227975) (lf 50031738724379) (lf 50031738724379)) (node (lf 11363464594523139899412) (lf 138552693194836) (lf 11363464594523139899412) (lf 11363464594523139899412)) (lf 14832738501) (lf 66527500738601)) (node (node (lf 123705863954585) (lf 3252619) (lf 123705863954585) (lf 123705863954585)) (lf 1531963) (lf 990909030104334484) (lf 140203773485287))) (node (node (node (lf 253969) (lf 141304358969569) (lf 253969) (lf 253969)) (node (lf 57728185999397) (lf 15033491552) (lf 57728185999397) (lf 57728185999397)) (lf 17248542909) (lf 9298167940976811278492)) (node (node (lf 117108525703317) (lf 3309863) (lf 117108525703317) (lf 117108525703317)) (node (lf 11879702699) (lf 123156577386536) (lf 11879702699) (lf 11879702699)) (lf 15503843527) (lf 15504007363)) (node (node (lf 981886983952629915) (lf 3178841) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 11437260579666835947558) (lf 139653010145376) (lf 11437260579666835947558) (lf 11437260579666835947558)) (lf 16040730831) (lf 7181459531)) (node (node (lf 11476967587) (lf 3539325) (lf 11476967587) (lf 11476967587)) (lf 105015911211163) (lf 189124053729304) (lf 7584161873)))) (node (node (node (node (lf 1597575) (lf 17181909176) (lf 1597575) (lf 1597575)) (node (lf 99517413499043) (lf 12080021509) (lf 99517413499043) (lf 99517413499043)) (lf 16980091067) (lf 122610245066907)) (node (node (lf 139273) (lf 3547567) (lf 139273) (lf 139273)) (node (lf 8560118009301034123400) (lf 12080783412) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 5033730115) (lf 140202833862815)) (node (node (lf 12282159251) (lf 3506485) (lf 12282159251) (lf 12282159251)) (node (lf 11879686313) (lf 102266795671606) (lf 11879686313) (lf 11879686313)) (lf 58829979639883) (lf 61029942616163)) (node (node (lf 14832345237) (lf 3391845) (lf 14832345237) (lf 14832345237)) (node (lf 66524279136281) (lf 139654620758136) (lf 66524279136281) (lf 66524279136281)) (lf 6107603027) (lf 7181475917))) (node (node (node (lf 319495) (lf 1711436586065559612) (lf 319495) (lf 319495)) (node (lf 56628540153895) (lf 15704342533) (lf 56628540153895) (lf 56628540153895)) (lf 34638576148511) (lf 53332555767885)) (node (node (lf 5570256915) (lf 3293455) (lf 5570256915) (lf 5570256915)) (node (lf 129205167022243) (lf 15704662122) (lf 129205167022243) (lf 129205167022243)) (lf 1613893) (lf 123710025212113)) (node (node (lf 101715631349909) (lf 3162431) (lf 101715631349909) (lf 101715631349909)) (node (lf 12282388627) (lf 128655343566906) (lf 12282388627) (lf 12282388627)) (lf 1053962173398221003) (lf 1044962122311188646)) (node (node (lf 14966595743) (lf 3309935) (lf 14966595743) (lf 14966595743)) (lf 136901614297241) (lf 5704933445) (lf 69826572574823))) (node (node (node (lf 630829) (lf 141304358887647) (lf 630829) (lf 630829)) (node (lf 127005875364007) (lf 11275395112) (lf 127005875364007) (lf 127005875364007)) (lf 17114325151) (lf 139103053766861)) (node (node (lf 29139004497941) (lf 3277083) (lf 29139004497941) (lf 29139004497941)) (node (lf 11879686309) (lf 125354526933016) (lf 11879686309) (lf 11879686309)) (lf 1630279) (lf 6778806307)) (node (node (lf 10404368998033204142098) (lf 3244363) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 99517816152213) (lf 126458467762266) (lf 99517816152213) (lf 99517816152213)) (lf 6376005711) (lf 15638257893)) (node (node (lf 15100813465) (lf 3449251) (lf 15100813465) (lf 15100813465)) (lf 34638576115739) (lf 14161600663) (lf 140203773485231))) (node (node (node (lf 647175) (lf 17249050873) (lf 647175) (lf 647175)) (node (lf 89464347826474012186542088) (lf 15436144742) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (lf 17248542881) (lf 53332690034767)) (node (node (lf 7822122132367603810436) (lf 3424553) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 11745452199) (lf 11275206696) (lf 11745452199) (lf 11745452199)) (lf 15638077639) (lf 8634112179769926238370)) (node (node (lf 2214830107) (lf 3440987) (lf 2214830107) (lf 2214830107)) (node (lf 11437260579116744491030) (lf 136354743648356) (lf 11437260579116744491030) (lf 11437260579116744491030)) (lf 14966972615) (lf 61030076801067)) (node (node (lf 12013854883) (lf 3441023) (lf 12013854883) (lf 12013854883)) (lf 855787295844155546) (lf 51133398278171) (lf 1007699))))) (node (node (node (node (node (lf 286727) (lf 1666398938913718322) (lf 286727) (lf 286727)) (node (lf 1351717) (lf 1105925) (lf 1351717) (lf 1351717)) (lf 33539064504349) (lf 104576584825608357357961242)) (node (node (lf 1302673) (lf 3187075) (lf 1302673) (lf 1302673)) (node (lf 101716168335497) (lf 16643981319) (lf 101716168335497) (lf 101716168335497)) (lf 17248526497) (lf 69825364451407)) (node (node (lf 30238650343447) (lf 3244331) (lf 30238650343447) (lf 30238650343447)) (node (lf 16040583343) (lf 102266661453876) (lf 16040583343) (lf 16040583343)) (lf 15638077577) (lf 13134550210374361710628)) (node (node (lf 4093911069) (lf 3211615) (lf 4093911069) (lf 4093911069)) (node (lf 855785096552530086) (lf 136354877866086) (lf 855785096552530086) (lf 855785096552530086)) (lf 53331750412365) (lf 129207851638955))) (node (node (node (lf 1089541) (lf 8389615723) (lf 1089541) (lf 1089541)) (node (lf 125906229469349) (lf 12483338298) (lf 125906229469349) (lf 125906229469349)) (lf 139100906021021) (lf 999920078253801626)) (node (node (lf 1319057) (lf 3293449) (lf 1319057) (lf 1319057)) (node (lf 58827831861283) (lf 14227767313) (lf 58827831861283) (lf 58827831861283)) (lf 6644392003) (lf 140202699612319)) (node (node (lf 3825410071) (lf 3473719) (lf 3825410071) (lf 3825410071)) (node (lf 3557187619) (lf 126456051843126) (lf 3557187619) (lf 3557187619)) (lf 120410416455883) (lf 13208364209916567371814)) (node (node (lf 4228128799) (lf 3408231) (lf 4228128799) (lf 4228128799)) (lf 11511308765289750364184) (lf 12470404363979179180050) (lf 7584129101))) (node (node (node (lf 1630343) (lf 140754468700348) (lf 1630343) (lf 1630343)) (node (lf 88859811084653856798556166) (lf 16644087928) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 69823216672799) (lf 68725718556749)) (node (node (lf 14161191059) (lf 3227925) (lf 14161191059) (lf 14161191059)) (node (lf 3020251173) (lf 16912449553) (lf 3020251173) (lf 3020251173)) (lf 13758931139) (lf 141302345474257)) (node (node (lf 828746454143238280) (lf 3547567) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 33538661834773) (lf 119860995244116) (lf 33538661834773) (lf 33538661834773)) (lf 630853) (lf 66527500755045)) (node (node (lf 14966579351) (lf 3457393) (lf 14966579351) (lf 14966579351)) (lf 136901614280873) (lf 5704818709) (lf 69826438324327))) (node (node (node (lf 1286277) (lf 140754603065534) (lf 1286277) (lf 1286277)) (node (lf 8486322024707295297670) (lf 12482723847) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 140200551866527) (lf 139103322218701)) (node (node (lf 86321931657363) (lf 3391779) (lf 86321931657363) (lf 86321931657363)) (node (lf 4228259887) (lf 138548666662936) (lf 4228259887) (lf 4228259887)) (lf 15503777987) (lf 7181459491)) (node (node (lf 120409073885339) (lf 3211601) (lf 120409073885339) (lf 120409073885339)) (node (lf 828761849185206420) (lf 139652607492186) (lf 828761849185206420) (lf 828761849185206420)) (lf 6375989319) (lf 16712016101)) (node (node (lf 6644080675) (lf 3219847) (lf 6644080675) (lf 6644080675)) (lf 105016045559979) (lf 14094483606) (lf 1076488969238724782)))) (node (node (node (node (lf 548899) (lf 15168323762) (lf 548899) (lf 548899)) (node (lf 29140078370853) (lf 1187845) (lf 29140078370853) (lf 29140078370853)) (lf 68723570810925) (lf 122610379350227)) (node (node (lf 1433735) (lf 3260675) (lf 1433735) (lf 1433735)) (node (lf 128105521160357) (lf 17046683655) (lf 128105521160357) (lf 128105521160357)) (lf 1153025970829459632) (lf 123710025195727)) (node (node (lf 87421443301523) (lf 3211569) (lf 87421443301523) (lf 87421443301523)) (node (lf 62125695672361) (lf 125356405981236) (lf 62125695672361) (lf 62125695672361)) (lf 127556637982856) (lf 127558718603460)) (node (node (lf 10537361557) (lf 3408225) (lf 10537361557) (lf 10537361557)) (node (lf 855784546461073558) (lf 136355146301546) (lf 855784546461073558) (lf 855784546461073558)) (lf 12396716465226540220432) (lf 129207784521898))) (node (node (node (lf 565253) (lf 8523833435) (lf 565253) (lf 565253)) (node (lf 8412526037914533249156) (lf 14630821978) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 16980091053) (lf 53332555817045)) (node (node (lf 1543675923) (lf 3260685) (lf 1543675923) (lf 1543675923)) (node (lf 129204361732267) (lf 15033171985) (lf 129204361732267) (lf 129204361732267)) (lf 15235326147) (lf 1843297)) (node (node (lf 84626873552489231146975240) (lf 3359035) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 3959840803) (lf 138550679928886) (lf 3959840803) (lf 3959840803)) (lf 129207314784459) (lf 131407277777123)) (node (node (lf 6375596059) (lf 3228009) (lf 6375596059) (lf 6375596059)) (lf 101717107974297) (lf 14295916691) (lf 8389435469))) (node (node (node (lf 11342651529) (lf 69827243532351) (lf 11342651529) (lf 11342651529)) (node (lf 127004935774371) (lf 17046741118) (lf 127004935774371) (lf 127004935774371)) (lf 12819325103) (lf 123709890978005)) (node (node (lf 14161240211) (lf 3227927) (lf 14161240211) (lf 14161240211)) (node (lf 4094042157) (lf 92369177608216) (lf 4094042157) (lf 4094042157)) (lf 125907840311491) (lf 9445746397716005126304)) (node (node (lf 32437673631771) (lf 3342661) (lf 32437673631771) (lf 32437673631771)) (node (lf 11363464596172608782372) (lf 128657088397396) (lf 11363464596172608782372) (lf 11363464596172608782372)) (lf 14832738507) (lf 66527500754985)) (node (node (lf 10625473221738958618640) (lf 3391859) (lf 10625473221738958618640) (lf 10625473221738958618640)) (lf 16711622809) (lf 120960574963908) (lf 69826438291535))) (node (node (node (lf 1679517) (lf 141304359002361) (lf 1679517) (lf 1679517)) (node (lf 57727112241189) (lf 14630469639) (lf 57727112241189) (lf 57727112241189)) (lf 12819341497) (lf 9298167940976811344076)) (node (node (lf 117108525670547) (lf 3309861) (lf 117108525670547) (lf 117108525670547)) (node (lf 4228243495) (lf 102265856147496) (lf 4228243495) (lf 4228243495)) (lf 13893165251) (lf 15369789635)) (node (node (lf 120409073868947) (lf 3375445) (lf 120409073868947) (lf 120409073868947)) (node (lf 34638441930775) (lf 15033303136) (lf 34638441930775) (lf 34638441930775)) (lf 14027448523) (lf 1117020816129425576)) (node (node (lf 6644129827) (lf 3441021) (lf 6644129827) (lf 6644129827)) (lf 103916399583387) (lf 6510256153) (lf 7584211025)))) (node (node (node (node (lf 1597573) (lf 141303956185273) (lf 1597573) (lf 1597573)) (node (lf 95119098552483) (lf 10201636888) (lf 95119098552483) (lf 95119098552483)) (lf 12685107381) (lf 121510733439131)) (node (node (lf 1695919) (lf 3416479) (lf 1695919) (lf 1695919)) (node (lf 8560118009301034123428) (lf 11274616849) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 1153024871049330848) (lf 17114603743)) (node (node (lf 10671562903) (lf 3391797) (lf 10671562903) (lf 10671562903)) (node (lf 97318524526761) (lf 136351522422836) (lf 97318524526761) (lf 97318524526761)) (lf 50032947060803) (lf 125909249589412)) (node (node (lf 12684894365) (lf 3309923) (lf 12684894365) (lf 12684894365)) (node (lf 66524279136309) (lf 16912449648) (lf 66524279136309) (lf 66524279136309)) (lf 15101206733) (lf 7584178253))) (node (node (node (lf 1613957) (lf 8255135803) (lf 1613957) (lf 1613957)) (node (lf 56627600613411) (lf 15301910628) (lf 56627600613411) (lf 56627600613411)) (lf 9298010295745849426076) (lf 68725718605909)) (node (node (lf 1812127763) (lf 3211535) (lf 1812127763) (lf 1812127763)) (node (lf 102816082649251) (lf 15435874321) (lf 102816082649251) (lf 102816082649251)) (lf 14161633475) (lf 6510321745)) (node (node (lf 88520954929289) (lf 3178813) (lf 88520954929289) (lf 88520954929289)) (node (lf 12148170899) (lf 123157785346106) (lf 12148170899) (lf 12148170899)) (lf 129207314768067) (lf 131407143297191)) (node (node (lf 10805829787) (lf 3309933) (lf 10805829787) (lf 10805829787)) (lf 16711622839) (lf 14698569923) (lf 1957999))) (node (node (node (lf 630801) (lf 1720444884831944766) (lf 630801) (lf 630801)) (node (lf 100617059360931) (lf 10200743943) (lf 100617059360931) (lf 100617059360931)) (lf 12819292319) (lf 121510733455565)) (node (node (lf 46730922074131) (lf 3162395) (lf 46730922074131) (lf 46730922074131)) (node (lf 11879686315) (lf 116558433779736) (lf 11879686315) (lf 11879686315)) (lf 15369674949) (lf 6913040483)) (node (node (lf 50031738740763) (lf 3342663) (lf 50031738740763) (lf 50031738740763)) (node (lf 11363464596172608667668) (lf 139652204838996) (lf 11363464596172608667668) (lf 11363464596172608667668)) (lf 990906280989769924) (lf 66528037642281)) (node (node (lf 15100813471) (lf 3375481) (lf 15100813471) (lf 15100813471)) (lf 34638710399003) (lf 120960574849172) (lf 131407411994831))) (node (node (node (lf 385041) (lf 17249067257) (lf 385041) (lf 385041)) (node (lf 89462576903014139050622984) (lf 15301640199) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (lf 12819308705) (lf 9298154428528259072156)) (node (node (lf 117110136316053) (lf 3326247) (lf 117110136316053) (lf 117110136316053)) (node (lf 11879702695) (lf 125355600674856) (lf 11879702695) (lf 11879702695)) (lf 14027382981) (lf 15504007331)) (node (node (lf 981886983818403986) (lf 3277145) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 11437260579666835947542) (lf 126459138850916) (lf 11437260579666835947542) (lf 11437260579666835947542)) (lf 13893198023) (lf 7181459499)) (node (node (lf 12013838499) (lf 3359103) (lf 12013838499) (lf 12013838499)) (lf 102816351084699) (lf 189124053827608) (lf 7583965233)))) (node (node (node (node (lf 1335443) (lf 16712007864) (lf 1335443) (lf 1335443)) (node (lf 125905692565667) (lf 12080685108) (lf 125905692565667) (lf 125905692565667)) (lf 103916399665325) (lf 122610245001371)) (node (node (lf 270353) (lf 3383707) (lf 270353) (lf 270353)) (node (lf 8560118009301034107016) (lf 12214255633) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 6644342851) (lf 14967070927)) (node (node (lf 12282224791) (lf 3522869) (lf 12282224791) (lf 12282224791)) (node (lf 797232803100295312) (lf 116560447045686) (lf 797232803100295312) (lf 797232803100295312)) (lf 58829979607107) (lf 61029942616103)) (node (node (lf 14832607389) (lf 3424613) (lf 14832607389) (lf 14832607389)) (node (lf 31339638497305) (lf 139654889193596) (lf 31339638497305) (lf 31339638497305)) (lf 5704933443) (lf 7181475885))) (node (node (node (lf 581639) (lf 141304224522429) (lf 581639) (lf 581639)) (node (lf 56628003266595) (lf 15704563818) (lf 56628003266595) (lf 56628003266595)) (lf 69823216705591) (lf 68725987057749)) (node (node (lf 82814444134824463330082835) (lf 3326223) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 837765199746654370) (lf 917521) (lf 837765199746654370) (lf 837765199746654370)) (lf 55531042021443) (lf 141302345490653)) (node (node (lf 101715094446217) (lf 3211583) (lf 101715094446217) (lf 101715094446217)) (node (lf 12550824099) (lf 12483166266) (lf 12550824099) (lf 12550824099)) (lf 1679437) (lf 1071984270166769830)) (node (node (lf 10671579287) (lf 3342703) (lf 10671579287) (lf 10671579287)) (lf 12416622761) (lf 5704933397) (lf 62129856897103))) (node (node (node (lf 9887797121271134814212) (lf 141304358887615) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 6715398561535624495238) (lf 12080021511) (lf 6715398561535624495238) (lf 6715398561535624495238)) (lf 105015911309487) (lf 139103053766813)) (node (node (lf 46732801155093) (lf 3178785) (lf 46732801155093) (lf 46732801155093)) (node (lf 12685025453) (lf 126454038577176) (lf 12685025453) (lf 12685025453)) (lf 1468216364241534982) (lf 7181492323)) (node (node (lf 102815008792731) (lf 3342667) (lf 102815008792731) (lf 102815008792731)) (node (lf 103916265447573) (lf 128657491050586) (lf 103916265447573) (lf 103916265447573)) (lf 7449747535) (lf 128108608659625)) (node (node (lf 8264866511433774596240) (lf 3473785) (lf 8264866511433774596240) (lf 8264866511433774596240)) (lf 94905178124558541550665770) (lf 14966907031) (lf 140203773452495))) (node (node (node (lf 385055) (lf 17249050849) (lf 385055) (lf 385055)) (node (lf 89464347826477860678582280) (lf 15704342535) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (lf 12685090977) (lf 69825498701915)) (node (node (lf 7822230220957683957892) (lf 3457321) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 12819226795) (lf 136350717116456) (lf 12819226795) (lf 12819226795)) (lf 14027382921) (lf 1876069)) (node (node (lf 1946378261) (lf 3490139) (lf 1946378261) (lf 1946378261)) (node (lf 101717107957911) (lf 138553766936676) (lf 101717107957911) (lf 101717107957911)) (lf 16040714439) (lf 109412288176132714901618730)) (node (node (lf 15235080355) (lf 3473791) (lf 15235080355) (lf 15235080355)) (lf 846779546229620890) (lf 52232909905947) (lf 1007667))))))
set_option maxRecDepth 524288 in
private def p2471399 : Prog := (q (q (q (q (q (q (ReplayFast.packedGroup 6 0x13746324c7589ae144a639c3c306a62872638c75b103131be276873c98db22e44aac9d512a931ae36f880698d31bac5d54c6789ba1c92632c5a90bcd318e43c86970da130ee61d891698c310b424b4c5f86620ec41c54c5d90e6316e216884298b313b43b0873d1012179a484c9bb1211315e1928409069d31561918393047a0d4c394891518a727e44d24c518aaa01ca627c54f0f1d31363d587ad00bd312e2a78840989316a42f24c418afe3102623c7e10afe0262622c2bd0f21310e12787630e793106183809898431bdc0124c098a6e0af40124c07980e2db44138b73181221246208c211812301c5b6882d16ea209c5b9883316b22ac453a8a33084e10940398c430c4e149c607886c9887301c5b68c41184220b45ba83e910d931066038b6d105a2dd441986a116b130866048c0716da20b45ba882716e6308442e8840984330246038b6d105a2dd44138b7310662d645588a751842217c607857b0c4e0fa44224c3d901a0fb43124c21980e2db44168b75104e2dcc605c87310d130266038b6d105a2dd44138b7310662d645588a751466197432f8073084a30246078c21181621a2610cc210c260ab41fe4c0f88ce119404c4c0b980e2db44138b73105a21cc5ba4c0998120d0453a8a33067e00944068c0716da20cc5ac882d16ea1a94298862b07e621b42bf85e09813301c5b6882716e620cc5ac865d156228cc32f8073084a29d460483f907f60ac430b816f181e0092604cc0b180e2db44138b7310662d6432e8ab11466197c0398425105a2dd453a8465184230241ff861702de29d45198c0f004a30fc61e8b68987f1bc44074c3d8f262dba61dc9ed13b130e656d80df161930de4938c35939226aa607cb6f101e1bbc3c98b6898130ac41fa8c090c55302e6038b6d104e2dcc4198b590cba2ac4519865f00e610944168b750c32114c1fd4c0798162dd46038c0f0f0a1e1c15d82bd156229d45198bc5185e02642bb85330af217ac01280cb101d30be23386ab10d9302e6178b73181e301c15d82bd056a2ac453a8a33105e302c5ac85370a6a14bc6048025013201cc0b783410cbe30c2619c0d306a530564548c14985f303c60382bb057a0ad45588a75146620944148b7516b214dc29a852f1812009404c8073185e05bc1a08467033e0fea618c3fb03921892617cc0f180e0aec15e8ab114ea28cc412882916ea2d6429b8c21004a30b60b78624985711441fd4c2991362682613c23d06e9303e5198a75180e0af45e28c0e982b1ea402f4c0f980e0aec15a8ab114ea28cc6078c1516ea20944178b7316b205b40b7816701322fd403987890cba16043114c15980e303c1fb8c150f06203a60acc07156228cc1fa82bb14ea1e245fa886d02d2306a607cc15181e18ac5ac882f16ea20a45b98c2590e6210a611c4dd0bc1303e60a8c0705760af415a8c0f16b220bc4148b7516e6308c3c4885d1085308e405884310c20fea607cab114ea28cc3148c2116ea20945b98c0f0cbe01ca60acc0705760af45588a7514660fbc60a8b75083a2dcc4148b59181218ac610c6a70d4a026260fc6f3101d3076444801098371aa404c4c198eda206260acc0707de0af415a8ab114ea28cc412882f16e62d642138073181f19743148c098b7216dc0124c07956228cc6048c0f1012202c1ff8c15180e2dd4412882f16e62d6421384250c52305e32e8072980f30546048c0f101610045588a7508ce301a60acc09181e202c1ff8401156229d45198c0b16ea119c23280990a5214d460a4c0f94ea2ac46078b75182e30143c54c17981e2dd46048a751466119c1fe8401067e0d04012878f156228cc29b852d182b2d644148b73084e10940394c0f981229d4519882f16b21e3c29b8c0b07fe303619f83410049302e4128b73084e302a604cab114ea28cc6078191181a05b40b78bf50f1630145ba8c0b181130366068c0f956229d4607816f01920d04067816916b20fe44178b7508ca026460485770af217aa609c4bd0ba5303e53a8a3317ea304c5fb8025067e303a609cc1302e6064c5ac882910922dca609cb59105e2dd45198a7508ce070c0df83f91812203419f8025096217aa608c0d30ba5303e1fc878b03822ac453a8307013215ec6044c0d96b220a420e8b7298172ac45198825105e2dcc5ac84250a5e01ca604cab114ea28cc3c7878d0df21bec012816f02d22d644178c0516e9301e3c68c058fba1f6c04c4c03916e300602f8bff911622aa5fec7b90e4d2fee3c98b6c97f3221c06d8885910a00425fbc6f90a6e1e3a5fac6f90df600925f9c01100be22144f288a897e327944424bef86ea2fb64eb8beb93f224825f4c8b513ca25925f3c42510912f9629a86a50c452f8e199841707f52f864058bbc97bf10fc42a4bdd89da17825edc4e317b314c425d4bd78482090c5eac011010a22244f388b697a7222c5e8c8b701092f3e3d28b6e979b22644f74bcb895e12ac3c44bc98a22143c2a88598978f0ee40a44bc58b6616d40124bc3849e1cf25e0c1190bcd2efe3a58814977b095439e4bbb869e2ee61038716976f134438b4bb58ea220525d9c0f10ba52ec6110833706ba00945d7c4d10ba52eb626b87169757135c3874ba981ee174a5d3cb110e962c525d2cb4d0e962d425d1cba116fa2e1c3a28b9497432e845bb874b16f52e863a387511709) (ReplayFast.packedGroup 6 0x36a61d983869b4b369433388409b4f076c33486cc9b4b21044218669195d368e62585389b432194434845d1881367e2aa84da9b3b28ec51b8d9b8dd61c526ccc841108610bc60b4d978cfe2d8a60bc65f182d365622c88689b270f2c6c8c1dd0291363e21683649b1b13ac39c4d8b9012174a665cccb06a536264168852923f03dc0a2489d923e227440a4d87860a0a726c2c21b1b071bc43884d8190121c426bfc24b053535f60f983629af709341c54d79901a0e226bbc6951aeb13a42f44d73809e05226b8c2330e8135be12d838a9adb13e42e94d6b84421c42647c4d70bad31ee1708072800329140938a15000233f2465c3c9103900065228c8f00010e9e37987388003291463d800106e70e4440e400198f629140008391020600b4015836f10fa21dc5248a4d14820dcc5108cff144a0c9420483551236226c4d08d6a86e70e4c1b98a1886df0e4440f410b993e27a2000ca4518f60e4440f8127000228141b7810b074e232c4f2892a86df290443b8a4d06de1d846b58d6d147135ae3a187670ec235a26aac4031085343650a8cfd879e2072665c323144131ee5228ccb19fa2874081881f0e8600b401587670ec231ec51a8a39046634346aa8a2113420e2c44d832112360d4a665c127079e28521b9c7430ed21d8c6b78a3514720dcc36b87bd1996355267ec127142a0f2440f81031ad6288462f823318f71d0c3b3876118f633f26b4cd69147135ae0938a150792207c3a18103005a00a46858d0d0ece1d846b58a189adf1d0c3b48763146a28e46aa8d6d8f7a268442a889b13fd35ae13e8c7b947231ec51a4d699aaa28d26b3c0850892250645d89bb1281359633588489ac71bb44074d618ca6211a6a2c659109134d637687109a67157469a4d2989da1442693c6631081227644e89e2930b27944c24d238636123245fc333082e0d8a44ac085112a22fa68bc40907c13446405878a9a1305bc3154ca58b623292675c7cf10a53216191835291f30ec440f41278246040c01388f9024e29142f885f31a1228a45188a4d0b5233ac4188825105e28945248a2d0cb205bc0b385d101f631ce2118848824f23e43ff81270206323c63e8c731442245c68b889711f634ca63dcd451aa9281e0b7840091f323e452281031a1229342f88a29024e29046328d1109da1ef451c4901913a240247cc127020623e46988a1d18fa28841918a0706e634cc47d8897122e31ca503c103024e23e46988a1d0646281c69448f9910221dc6918a31149a29045148c7b18ca13a46248a3909ba19ec3de885313ee27f444f889911f226a46428a211a4e1cac67e874d103e0f3450c4c85876e321440f823319f923f64ee88fc9abf0eec6aec76d103d356e1ab8d59979a20f26abc07309b21c5a6aac02f005a324a6a9c45919852f365e689189aa31ef46a7c6d70e49353636b87289a971b5c3de87450e4d33fe2268cfe9a93095439d4d478672118c1fd4d459a5623ea6a1c6a91a831f7c4324d3f8dd634f627687389a77214c64f898c9a730c0c04c4d378762207269ac55f10a524de49b84149a67206467ec02d00521d0c3b68cfc9a630f0c40e4d2f93da245a688c5a918ca1794276867b147234444294ca58d1a1792639c02d005631cc40e4a07940e29346848d171489281e68b8a450be217cc5148a310b5208cc5078a0718ca17942be84ed0cf61a6451c8099047a286418d885713ee227c48a89d7005a00ac40a83530e861d1c50e8ca5146934b627685e69a5727b44ce4d29805a00a440e881907860f343a18a1d14320c8c13e837517d623e2693cc6509da28e411e8a191a1a34961e6881e91ab264c46a4d238be217bc6914ca3977e1ef46514d23946222045224d2189ae1c5263dc5ef18f5347e27685e89a3b1f1c3964d1b8cc2346626985ce9a2f2064686c23318b2343268acbbf1a2722644ed4d1199422efa687c71f1029235e4f288d69a1b28e43b6823d1431342e3b68ca89a1317c42f98a29198228c2683c8570ad62152682c08502ba22dc46cc9e711b1340e19c841d07f534063e1885299ff0ce41c44cfd84fa286267dc22719f31dac3884cf793be30d43934cf589b201ca679c33107620e2247fc89b11fd33c6438884099df201c48a89f9139933b634f85350c5533ae412882f149228b42d8865319d31a343124ce7883a210a672c4cd0b9d338e1e6881a99c323644f388cc99bf19ec4294cdd8cd6210266dc83d19b3276466bc9ed13d53356440881899a7327c48a4cd18786206a667cbeb122933362298be2999726743938cc9912e269a663c67f10ad331633d85e499870cc41d58388998316a465fc6970bc9324664888fe997b1a8c2f54cbb844e1c4265cc7b70e7532ce2d58cb2996f14dc3154cb590fa210a659c64f0c4932c644e891e995f10bc0394cad93b227b448b8352995721f440e4c8f90ee21f4647497193da25c2654c3c7103d329e26b8718994b0efc113829699472154650c9d7193f27e44fb4c9d98a6275a64dc7f91933276c4ee89c4992f1a842f54c958c6620f2649c6d70e0d32464e489de991f29344128a48991b281c013833d06760092479c9d511e5322e43e8c89876e206a643c3df125f227c4974c85941e281c1db838d08ae115404c4c8390e62102640c32518ff00b4015835298fb0edc40e4c7b945231e62768c6498ef)) (q (ReplayFast.packedGroup 6 0x38345648e43158a2b344128ded0cf62ac47168ab90f7a1d2c42989f7113e275c40a85f3072238d454a4e4384062b347068ac91bda16a433d862d0116021c52a8a13076e207c40e86bf0d5a18445608e430662203c722847519e604745fa8e478f2a2af2722ca5514260d941b180f10e162fd455a87931579390e56488250152029c54e8e4313ee227c4f4883d08061024246844d1549390e56488250152029c031806110a6215c6f487b70f7a10e455e8ab9091a1bcc3c8843707d6203a720cde90f7a2af460f8ab89c7f2b0471ec7a51569263e66b898e9c770edc40f4e39814e029408c83bd029138366f6808b010e196433186ac8407018403286970d4219d45588203158a383471bce151c6b37b405580a7014a05240a585df1c6317342854e2d8b5202ac0528a55142613b463c850b023a1324713c02518420cec4074e0d9bda1a5c558806100ca1a8433a8203158a16a405580a5072238b43a18e0d102a275c44f89a51c62389c632850b023a0dfc26b880f18421dba713c7431582022c03284dd09ca13b429c8ab90ede389c55e8e338f721b7c3924e3187723852716c697156237b403080650d4219d41018ac50156029c05285130a2217342ef81431c29383634b8ab100c20194350867504062b147068e158be62a52706c697158237b403080650d4219d410185a9015602940458a5514263834632850b0226135c2648025156a14e43c98abd0df6203c100878e9c1b2b141c88743102a276444b891713ae227c4908aa10152029c05285df09da050c55c80d301ee2a741918351080638343b58a99047a21cc249843906e938361e5876e93431bec622420390de206470a886f103238847068ab910de206440e8ac10406268454e82131c5a219c4378e2f88de210a716ca9d072221bc05480a710c60edc2498aa108060c8c1a74deb86720fe24d0c86f1a61080e3a1886f040634c454e489b8872219a101c91b1136268448a889f134a1b5c43780ab014a084c3838793097a2af4285820309ba37aa609c0d3182538ae6aa834e9c53040c2f34e238232319270bc4bd0a1537b603280611bda1a5c35086709bdb37b45604dfb84261c1a6f7c783080137b603280611bde19c430885b1156237ec5548e171542388c566867b01560294045808914aa01945098e2115721fac3de8ded157a389c55a87450dae38a426d850b09ba177c39289a9113227f44298859106210e45528339101e0e241c786fb07760982714c08900c6008c37c8791101e0ce415f4ded8f7a20b436f885313fa22644d48e290ece37b2714c0ab014a144440f84dd07761c943a68a989bd320b46f44e278112018c376878f101e0ce419d82be9c2f2b34554867b1c2e17b45628acd105a2af455480a7014a022c0448e210fd617bc54a8e270bbe0f3c0a44e27815602940328a130a1614443b38bcb09b538962768ab898db137c63680849c2f385c711c5ed1589385e70b8ab91c4302ac0528e1d89da1d842884e178f7a214c4fe8899135238742f68ac51c2e207a70fc5ef152938761c887bd10a627f444c89a913ee227c4eb8bbf158a385c70dc87d1031386606f83529c2f1d0c3b3876d156a2a6436b8e01847a1c9a6f7cacd155219ec31686bf0d1a2ab42ce882f1c022b1440e88191c0634c454e87671bde38563b68a989bdf2b0455c8ab50dae1d0c3de8def15420c8c664c23d100e1c9c66489ce9bdf1ef405580a5077a2a5406f885313ee27f444f889912de26a42e48def0e49384e1ba8e1193fa383e4ee89249c1b1d9c55a4e0b93fa38264ee89a89c071d8440c4e01959a2aa47018a9d1c122a841cb83230d1a2ab4554862d1c0138266fe80a7014a381e08c83b5029138062ce867b1c0e27e47004dff814e02941c883a31bfd381e4178979139a27dc302880710a6145436a877b0f6e38163c48abc9c071a345568aa90d7e37ec3168acd105e1674701867b0152029c700889f13ee215c21c842d092538067008dfc9c0702a4053839118c138064eb896f0156029c05288150e86144428985df097a050c06985c89bff2a5408c81489bfb17c454a4dfb80ca018433c868d0ced37e60318a1303ee08aa610ca5514261bd46104df7866237d6375880e9be7100c41e4df18426324a6f7c4bd09ba142a6f6c793156912e60438061096f033c0b9420381160224031886710ca210c42084b907ce0afc1008203096e1e2225cc08b00ca1e343c58611097214e26f5c7b70e49333e66783769bd31eec4294de78b7205c26f2c3b71541378e20188489bc30f1c40d4ddf84b61d026eec25b0e79376e29d862a9bb302a405287430eaa0a7c54c4dd78dfa203a6eac7c70e49374e21c843f092610745524dd18f8e1c9a6e7c23d0e5137362cf85a117e5372e20183629b931964420488993ce222260ec4ed0a19222e44584bf1839300e60180849b8f0c8c1bb45218efe150c2904dc581ba0d426e1c7650e7122a6454805e9b831e4c5604dbd8cf619fc6de4dbf8f2a2b025e9cbd3115536f63118aac910f10e41fc4885910e22126ddc0df06a133b62d88cec9b7302143e988bd131226f225bc80f096e368c30a884092b327944ac4db78956153426d4db58b56189266ec84319ba32ba6d9c825107a27a444f89f717bd36c620184969b5f032c0904caf886232ba6d6c2590e7936ae2d885a90ced) (ReplayFast.packedGroup 6 0x3a0e1a1880e9cb3277c4e489ab1cb13a0642989fd13ba26a472cc7251c5f13747304de59cb21792492ce6704063a044928acd10d238bc40e49259cce198c5588e81040624926e9c0a9014e10e46e98de509292496556867f105e318454e881d07220edc55083231ba6215c4fe89dd124a0ddc0818c489ba702a40538dd29d0321f47334e7f8e8a354470588569cfb382c4294e7b849e1cea73bc7bd0e49399e5d88ab51ca739445644bb1840602ac053806100ca2ec433a86d11ca621e45664e539762018403286750cee2ab456488290b52080c05380a90112284c045862d109a39cc5628e471572399c7298a9d1cea20544ec89db13da27744f589fd107a100c56087eb0f7a1e5442a8abd08721bb43c4848d0a72008425584b10ba6178c09a80fa9ca718b41018e47158a16a456485e10bca16a45608e77096a12a42e98e531cf30cc44074e779572284c52a84d7188a174c3b580f101ee394c54c8025152a0eac1988221074a0d8c5df840319b539d671a8dff154139ce05580a711021b42738c439070d39be3ad873a9cd31d9c6224e678e8631125d8cac11cd221fc5d84e25994220526fcc0ab014a1d0c3a58e250a212ec66fc8acd17622ab403080650c5a2ac43388c450e861d747338ab89bf3080c05580a7014a01845098a5500ca37e433884d70a16135c2d484e50bca174c06080250de230fc736c1f70e2d39ae27985e09cd32ec455682030156029c03080650c5a1b443388ac1188a1d0c734875d157139a605580a70da22ac44328acd1ccf1ef405580a5105e19fc42989fd13f627744f689a912f6135c28584dd0e4a1b5440086df0c0a2af428a87889ccb27fc3fc8e639392271a694c333101d2ec65d8808901161bb437587e6976302ac0528bb115721d746944bb1840602ac053808900c2022c032871b0fd62ec43388df990e21b425d8ca1314aa16a426b880f0e1e1c5c5d8876b1bf139862d485e098c302a405383c318c1397e3af870e917322e40424e5d90ae38441bb4e579c6a2a8472ac8731b2926464c989909ca7021c52a80f701e2048225cc4530971393e55c8e478b522f72610c02102de376a25cc20300ca018472984b910de21d45648ac110da19d433c8e470b56080c52a8a131c9e30841fc4e4f94aa284c3c1880f1843395c60648978a721e2225cce5304060224043806300c221b444b83f907f630840b984b9003e393c4074c218c2e05bc610880e912f21e444b489f93b22efa44bcac506662a7419c8aa1072e0d0419f8a5514263034406880b0642080c43687b71582394c044808700ca018c0308ab11caa3974338817307fa0b043c287d515722efc4eb89d9113e225c4d289171cbe134438b8c11840e30441a94e5f958a2b0455c874b156a1b5c39284dd099212ea72ec6591cb717b45544e5982060dda72bc80d1cad395652a8a13181a2034101806500c219e433a8e551caf14dc31583f717ed3956564833f14aa284c606880d10162b04045808900c61f9c16083fd0f4a186455a84d10e1e1ccc25d4e538406022c0448a5500ca018c0308a13107e2b24729880b101a303419f833307da21b443c8ac10cea18ac29b84ab0fce1e9455a87170e1e1d7c1154e53907e080c045806500c221e433c86750b5621b44078c21004205bc31584010f0a14ea610c08b011229545098c2117ea1f9a727c7830581390640587889c1b1d6c6f6c6eb0e21345654a80f70782052a63ac82b081220f2622c0ab014a31d25f8c23d06f122660088bf111bd080e6228e41040620745624203988a345455082031c1a2b245668ded0cf618b471a88989c83311468a8aa1040638345648acd1bda19ec31683911c9e2b1444ccac10f4a2ad42d4889893ef1ef44294899904a02a40538a551426394c44f89f710a6215c21c843f154a124c2018417107a2a744f78323113224641a880d30ba62b042688c0d1c81394e05580a513ae20543a18c749c9f2a8441285a910321d0c72785e709ba394455a875b0ed22b0455c8a990f7a08f44298e0b0e55373e36b8dce9c9f20641c88aa1104a040c7278e3e9ca31e945604e4f8e861d6c3b48ac115722a643de823d10a627f444c892513520de471bc8030e4d311668a82031c1a19ec316808b010e1afc35686110c2638dc6228ac49c9b27dc725c9f9138131165668ac9104a2b047258817079a0f0c23c8481153a31144fb889f13d220f420487a50f2a2a9455a8abd07f61bb46fc8710988b2a840448a5510a6215c6f487b70f7a10fc55e8ab9154a1bcc39d8c4504bd392e564881f1582022c04487a50f2a2ad455e875b0dda39263f587889c8b0ccc1fd4e378406022c04386bf0d5a184c3088ab11a2a2a847068ac9159a37b433d8e351c6e11e42408e49102a17cc54a83cb1c8a2a62724c8250112018c4eb889f13ee214c42b87b7087e2a941fd83fd10160cfc3c482c09c8b02ac05287430eaa144c26b8ab49c8710e4201848c9c6b029c0528391072e0e7454e8a9501ee052a716c10b1079345656082031c1a2b247218ac5159a20946f685a90cf618b452a8a131c6a1afc71683911c8a0cc419c833b067a0dfc54e8aa5004a179c20484f3107a2ae468a89ee9c8b0e4441283b315321d5c40a89d7113e27dc72088529c5b209472289e9113e27dc42987bd1c5a2ae2722c0a9014e36c441e4e358406))) (q (q (ReplayFast.packedGroup 6 0x23ac626821501ba0d4a78ec48f052e100c103834e9ddb1dac08b804f02260a7414d831b0436026401284e91dd930ce3b5881f16a63bdc58f8c0916120c8c0818c3315ae0e5440a89d913ae27b44fc891712420de41198f1314da28ac7278121037e0fec72bc80b1e3930ce6048b090ed6013c40f8b53072e205419189d913ae27b44fc891712420de4119829d0536122c1038c3302952f263b58a6d15522f2443388690d561a5c3548c0f06360c142478495053a106c09b81de97933bdc58f8c0916120c8c3b581030e3629b4515887710f221cc5a98b55072e20544ec89d713da27e448b892106f208cc5e48e571e26393c24681210636025461781bf0fce0fec3768f1d981a3c6e265870e9e27100c2428f1297932d445368aa9022e013c5e4886d180a392a604c227117d2f2635485df17912fd677b8a6d169630245fa8f0b1e1f10742488e4f0372048277ecf0b009e29b45548a2b083a123c248831b063a076404c807309d2164428584c71b3e211a604cb4b1e1e3bf45fa8c0916a13c662f98b489e270d3c10382969caf06e42438e5698132d4c5ab8ef7163e2b5c1ce881513ae27e449089db13ba27f44ef89c9135627644f689cf0dae040c3de8edf1d020dc477d887f1692107477b8a6d155228ac7278121181206fc0e381b9100e214c246859b0cfe0c745a38c170c49393e1a08e4e981320bc5a385b114da048435181bf18120ff2771c80710a6166c33d85e097eb2fd45a84c0994da2aa4515882d105e2d3c5a382b5182e30243114bf596963bf45ab8f0f16a61e945aa8113022e2d2c77b8b1f14da28ac5fa8f131dc620346068f1789ca1782771c41d0226013c08b8b4b07f63a2c2d881731dc607640a54e8b82263a2a789c7bd022619ec2ed885313fa3a2c4ee833313b62c241cb8bb497eb29b45548a2b105a20bc5a78b4717ea16c44078c0d09ca178434f809905762fda77eca6d15523c4c43388690d52303c17d848f1dfa2d4278ac6a110d93c4e4398f0a9e2316c44074f0f8eda2084786c87d1e173bec5a84f09836e06340ef4f0789aa01ca782c04f1b213c0e0278d929e031e4c5a74eff8ed2206a77ec41d1df71e945aa4ef79dee357c5a94e4b8f2a2d3a4d2ce4b13493be65a88ee116a93bde1d98339070e09341288cff14da2aa45158bc50232047c08e8ad7013200942f984ef16921a542f04ef589de1782779c5330f113bc629984ba9ddf1dac3874eed8996143a775c16307f53ba626a870e9dcf1bcc3c54ee585fa1e2a771c19d109125464f289509dc31e945a54edf8dae1ef43934edd8f4a2d4276dc255070d3a2e5368a2b0f263a2c5a74ed9865610fc1f04ed784b60e3a76ac1c5039231226eec6f71bb93b4e61d834e9da319b433580729d9f199c33480729d9b0a3c14685129d97120423a83869d931d1c40a8c9d0e513b1e1b38363033603f2762c457022a0e22761c0370e293b064e788069d7f07142f24d39808a34e275ec033006e174a75dc46f10393ae6192832316393ade2d485d0981f02646078eb29d6b11ac759c6ab10d13ac654480989d5f1b5c36c8b82916b279445a4ead895614ea755c033006e1752754c45310d926e64f289b89d4f0c941a74ea590de2192751c2330e513a8615e878e92e727744b94e9f8a6e1e22739c7a5159137066e08ab498c31e54564499f93ba267a25cc92509722b1473986591552194c5588c611c72387a469c9dd11a53186101892509722b1473985b10bc213742f2865915522a840438a550116019443e8c61103a206454e83cf079a1d0c54a81211b5e2a6406f8e93101e1b5437686f3156a2ae41098c549d3b21dc4344e9b90ee207274cc87710c939ce25c8ac5040639cc56484b9158a01840328e990cf137ee36b87491bf53a6656087a51cd22ad274bc6df0f8e3802494c94712513a56376870e897312e45604e93804203246ed4e918dda3a3e11387169d1b20b442a4e678f0e100271ec7bd0f762ae43798abc9c4f03340b844b9924a16c41018a1314aa18b47468ac90972179408e8e27157238f454e83310f2a3a2c55e4e3d8b62179408e8ac9142629546ff8bbf13b227b44f5879518ea2af45528bf51c6b0ce44074e278972080c49285b10bca04742f08a1314aa13cc71344b9924a16c410184b917ba2ae225ccaa11d1e040c7468ac91bf224942d882030c5a178471e8acd1c6a20544eb8e6713f21edc490886d10ca10e41bb832b09722a9271ac2030156029c03080651c6a19e443c86d09ccf137455085b1010e29544ef89c913561c9439586d50dae08cc11e8ab51532399c6d7880e9ccf02a405283cb0ed60a7271ec4dd154202a405388250f7a38f44ec89df13b627b44e489dd13d626ac4fe883d0e5621545ef8403047a10e45528a991cce0f2c2464e3d815202945098a55102a0e441cd839d072e2a6454a8a9d022613940128219053e1dac71e4e8f924a16c410185e49d1b249432986591cb62ac2740c3770ffe2152733c08714aa395e0908daf1c9f03241fd4925840602ac053806100ca24943388677176321fc36849258406393c1018aad17622ad47338663156224945628ac11d022b342d485e109ba395c3a886d7177e277c4e489ab0e4a1edc43988649d172fd44074e818ea220bc33f8e4715721b5c3de8e809d13084c1a94e879942214a742ce2510ad) (ReplayFast.packedGroup 6 0x27f45158a6d096e2d343b284ed1dfa3c7c7718f2519be1782771cf1915ad12de25b8b509c9f076c24949eb8dae2d2a4d5c41d16aa1e945a5876b13d512de77b8b1f052e0e441e68b53077e2c2419183cb15ae271c5e48b571e3e205479185f31692276c4ee89fd13be27244d589d913da273c48b8a6d14563cc45a5876b13d63b8c39287fb0dbe214c5a7867b1e3a17942f08e4f09ca048460684b69dc713743918f251dc53cc636b8d5109ba1e945aa8ee3083a3c965368a2b105a20bc5a78b471e3a1a342f04f2393b627744fe89df139226ac3938f3b0ff6337a78fc297079a2d4c1e58ad7138e2f245ab8d87169a1d947984d878f7a2d42444c88900212f2643486971e31271e14b83cd16a60f2c56b8ef7163e0efc584848909020e447928b4b0ed63cdc191826917922d344e38b5116a63c8c5ab8b53102a277c4e489ab181e276c4ee89fd13b227b448b8323154e28a45358b55104a361c42a82e70f5a3c7c18889e7121d3cee4eb89f91242277c4e489ab06f23ce63958c1b8206301626e85e8938f21cc43c8b5116aa271c5a44bc98ed629b451584ed0dd63bf439e82331791271e40a89df139226ac4e389d913da245c1918a6d154e28a45358aa9181e3ce4119824318361eb43ca8b4f180a068c78f89e7116e243c04283110b121fe278fc7ad1e3d306e5368aa918360c2415d8e4a9e7320544ef89c9135629b451587270e561b7c26e8b4f1e3a2f2279bcf3716ae3cc67988b509a7f34fc5a64f3790f23c625ffc31100be2ffc4874f259e4a2d4279ac9df139226ac4ec89ed139e1b5c39288070946137a799cd1107f125364ea894c9e4b0a5c1e68b5307963c9456b4f318f6e1ef43dd8b4d169e0e9e27683a69e5f0aec1fc4f2d840e1c62790c0d306a1252e4f3894a9e27030c0c780fe9e1f07d41184f0d83fa07ec1fc4efb809e2b5a714c6ef1e352fa616c83f8896f06fc1fd42979dee2c7c5368a2b096e2d3427687651dfa0a5c3758c09103e1cf45848b5304660c8c1cb8bc9902a275c4fc89211c520de214bca2b14da12dc5a684ed0eca3bf42f38bc9155229b425b8b4d0eca3bdc5a584ed14560a5c18d8b5117d23c3c77d4f078f6e1eec783429789da1d9477e848f092a1c4c20b841b083206e409081df003e08c42f082970d2a094c04c4bc9945629b425b8b4d09da1d9477e8bc90bcd3c1e1d38b4e9dfb20245e18bc497932f24242831b096e2d343b284ed1dee2c7c5368103133a2d4c5f48ad7073a20544eb89f91242393c09081bf07f6202c190873d1caf08cc1bc4be994da2aa4515804f022e144428780990aa215cc26d85b30bc12f265a584b7169a1d945368aa914561c4c40f8b531e163c8c56b499d8eca207a389c76509da013c14f829d0a2207cc1298bc50bce178408b8573013112de77b8b1f04d229b45538a2914d62aa45158bc9133a1bfc3b58c09103e2c245a98323072e12dc3898b57102a27644ef89ed1392245c4e389eb091e1244185831d16a21ef43fc858517d22b5c6c3884316a9361e1cb881513be27244d587bd181e276c4ee89fd138e27644f689170646209442a8447088a3c82607c2410dc61c9a5f4c76b009e0764783851293d72aa45158403083610641a78073040e135438c471390ce21a478686a9009e303c18d8d86896f1dac40f8b531dee2c7c6048b09072e0c8c40a89d913be276c4f689c913ba245c4e389fd1e5a2b5c25b830b16a21c4c5ab87bd0ff215147918b57154e29ac5aa8883104a1abc42988551a6616340da844517d11c4e5a88485063629b45548a2b10e62d543ca8b4f1e3a306c42e85e4896f1dac6048b091dee2c7c191881f16a60e5c40a89d913da245c79689db13ba27f44f5871316a2207c5368aa9145612dc20e887f1cad12de5ab87bd155228ac5aa8883104a214c33d84b70806106c2438419107a01cc3168eed8b2e1b2a25bc48d03ae076c5158a6d1dda0fec65284b70bc91c4e56b876b103e2d4c77b8b1f18122c241cb881513ae27e449089df139226ac4ec89ed122e0c8c1ea8a6d154e29ac5548a2b109a21e45a88e570806106c20c8f13069e01cc119820709aa0de41ba810712821c9c36a871292831efc3e080851282112a72bce571df93cb602781470292034c2458353040e0a7a4cecb4b133a2d44793c7a519ce2d52786c86710d216043558697181e0c6c24784950836077a4cec99d16963c345a98f2716a13cae3e388529e53163c5f4cbe901093c9e56b8b4b1e4b1e945aa8f2390fe3c6260dcc2f183621b278ec80d178a3c1615e83f89dfb0fec784848c9ddb20346068c3389ca179a4cecb4b1792013c0a481d3133a3bf25fac33307f12676515804f028e05240ca84871aba2d4c24581d31e0a3bdc58f8aa714522aa45a88bf516ae220c4888bb5072e2c241998be301d20fe40b988bf05b2305c42449118f7a1b5c13489d913be27b44e487a70f5226744e389ab1dbe3544119824309ba0a541038707097a126c261850b129a16144ea87f912220c425fac8731df52f2677b8b1f04d229b45538a2914d62aa4515810317ea1bfc3b58c0916120c8c5e48b57103e2d4c6198397102a27644ef89db13ae27b44e489dd13f2245c4e389fd12420ddc1bc8447088a08cc1208eed15ae3c3c5aa8f1d06162d44790c8250f7a1fe43d68d33010a22dc4f38f1f9156)) (q (ReplayFast.packedGroup 6 0x924c9ca790049262652e802492ff29a4012497b94e200924a2ca550049023e0478024811b02340124047808e0092022c0450049010602080248123024401240438086009202fc94500bd00464a2801091ef251447b408593120212448c9891121229e4c488a6915f26ec45748939376224a447c9bb111d23064ea88c0911b2754446497993aa26ba476c9d511d9233e4ea88ce918f275446348a593aa2292374c9e70dd1256e4f3895a920b279c48248eb93ce23aa462c9e7118924f64f2893c92072794481496193ba25824b6c9ed1d8122ee4f688ba817f27b405f496b93da25ea498c9ed126123a64fc88e8928f27e44bc48b3928e22ca49ac947126922f64c988bc92c7264c4bf456d939215b20f8c9c903e1201e4e9880692c3274440348e9939a201a374c9950dd1239e4cc86e89187265c37445a792da169a460c96b0b4d15b64b0856c917b258c2b641f191d207c245dc8e703e102fe46080be9167230c05f4085917a0212457c8bb0109017e459805e915b22b402f4893915e017a008c893002122464488010911f223c008488d911a00424a0c7bd12812f5e01e8bd69d2716e47494c218b7230826d0c0471b413b2636b8ec89e7b1bb479f4d1d8dbe3472671c76919c53b5e19d8ed69d8b0ed47624dad8dee36b26d3c87f1b4d311e0238c46821300ec084431381420c4a18ac0a10629073e04f81ce83a3027c0e840e5805603925efc83117bd0c460508310842b00b410a410d80760432123c03d048d091601e8244849300f412444df807e137a270c03f09c1131601784c4898700bc261458d81461632621c6f71885012e014804a8b1f028c2c7404d80520132071c02b01c53c4e41288549e1f1d9c40f4f0985b23c3a783c87d19cd3bee1e188be98130efc6044d9f806e367a6d7c0431b5d1666055859881f700cc07d40fd806603f207fc03301fd0c7e054831e80a3010402841df814e077a620c04718810486021812084cb0114132425f808a097a080c0330201098e022826284cf01141334261808a098226dc03709b508c601a8230845b00d4116422f806a08ba115c03504553b860538f089dbf00cc7894ead8a9a3ab26dbc0371b6d393610c82230581337e19c8eda938f14d431149ab8a6a1e3a488c5910a151c4e34f8622852f1c4c14b8a6d1552113c228809912220f341e5847716a62b5c2f98b490b2a271a488cb510e2626ac6738910979313d43a0491196a6244414b844d163e114c5ab8a6d1552113c228809908722d545e487a516961d7c3758c0919be2c241918ede98d707743694bc9852e114c5ab8b55122229b4554844f08a202647708efa978b1f5c48b49ab93562d424edce4d10a9273e4f689cf18d5271e34a86d0922f14d43c44911969a2d445e48b530e2624445aa841d138e0a5c2298b5714da2aa422784510132113458f84391789244614b845316ae1ef42268b1f0872209442a89fd13ba276c5df87a519be2d2a389c29708f2245c5a9891108a62d5c5368aa9089e114404c844d163e10e45a887130ebe1bac6048cdf16120c8c77d8edf89ea3b7a77dc4f51e0d3b7e39c873d0fae08cc5a783751c223a32389cb4b122e2d4414b8479122211ec2268b1f08a62d5c5368aa9089e114404c84390e253a0629a86f30fae1e22389cb5314da2aa451584eb0eca3c1c74089fd13ba276c5da839d0e262b5a740ce8d169e1bcc3eb8d3c92230a5c23a844d163e114c5ab8a6d1552113c22880990872245c5a9891116962f1666f8b4d155228ac5a88ba50f7a20544ed89dd13fa21547468825105e2d3c5aa8b470dda14d43c78849056a305a4d4c5350b0524465a6829708a62d5c5a887bd08f2245c5a9847b089a2c7c5368aa9089e114404c8439122226a44ee89fd178926a63a389a913b63b7c5df8233073a3bec14e4bc590aa2164417867b168e13a4490c5b10bc124465a6829708a62d5c3de891716a61d1c23c847b089a2c7c21c8aa714522f145848397102a276c4eb891113ba27e428089fd12422164740867b1d17040c2f44bc5969a245c5a98747052e11e423e847b089a2c7c2298b5714da2a9c5148a2b066622fc10c829112222efc1ce8ad7178a3a2c0a44917852e11e448b49b5939226d2606ce4b16a10a5e7a182970e862aa45158c0d083610640398f3d1e8e2d4c7a5c75116a1303679e8b53052e2d443a88b4b1e861bac3a18a6d155228ac6064f49809e052a606c70f0e22303426a822500e53d1e5a586eb1dd13bae4eb8c9f1bd1303638787110996086c6068eeb0049337e1c8839719bd24664ee89189e8b08943884f439e7a2d4c5d28296936327b44d848b78e86207a0c6c18d092122ae4128f270f96021445b89e711561e8c3d0805e9e83132c25d4f3f8f1215343874f3d852e1d0c6924f3b83860fea79bc2b507f12f4e3e187c517a522d645a808497a7209478f8f2717a53cc634b88689e4f1914792c41110793c8e17982f106e93c7e2238c4d8d0a215a5e9cbd318993c7606e841106a13c660c583509dfb15dc3c448b180be26244584ee18ebe3b8277bc19d0d953b8e3198b4699bf30245844bc9879a26ae4d58eff138f3c9c5a549ab879a245e43e8b5116aa1e945a584b78ed2207a14bcb51052e0e441df8b09079a2d4c77b8b1f06460f2c56b89c717922d5c40a89d913da245c4d589db13ba) (ReplayFast.packedGroup 6 0x40bc2f98acf2063046463c502f9f5a2bb440a8ca11edd1e7e10983a1102a27644eb8d2f193e1e7c753502d8f262d82815cab714f6300a812cc7d164140361098c129f9b205460989d89cb33f345cf4c139a5634bc3838c1306a537fe7e08ff31bfe19ec72c8b7514e62dcc5188aaf14662ac457a8b5916e22c3480683a10d0e1a245b68e47204a2daa814c5a9204f04642f24e599bfe19ec7f990270cfe28bc5798aad16162d945b183a1201a2d7c7238b5d0e9e1f1c36f8e591029409e6ff867b1fe63f045278b9d149a2a3c5658acd16062e7c5b38b1b201a0e8433e86811726391c5c590258e9e20544ec81f113bd408e3728eeb8b4625b20f8cc35064a1b7c4b685a50b463bac39387c911722234153820903e13bae11d823717a937fe7f98dff173e2c6c7758b9d16060e845c5874f102a276469783250b52135c2e980d3203f35541a84eeb8dd61d7480e4dff9fe63f046ff8b7314662ac457a8b71161a40341d08b6d1dd62dac3a787c71d0f3a1c40a4eeb8dd62eac3a188151dd62dba6ffcff31f8237fc58c8b0117360e8480f8b890e9e20544eb8c9f10a61ef45cb501f9f821d7480f89fd1a2620543ab8b969bff3f046ff8aeb143e2a7458b900d1626408c588874f0f8e1b7c42989fd0be638246898ad10e4a205426e8e231f59408e2d4875d0be62b44796c4d718f213b42e981330a1d37fe6ff8f2ca03713747114f2d8b523af426b8c450b9e3b4438c82e1108537fe796901b13fa344c7eb85a91d7a1d0c40a8fad1bfe337280dc71b1f823f9a690c2071a413cb680d85a91f823cb4810c6eb2039407e37588530f6e34f2796c325170e2be47f383a113fa246426b85d301a63cb41a9501d9c8e31e469e8581038e1ab280dc75d1fc540661da901782320e2280ac405041e0d3a809c28104fe078c124500da01a3b4442050118b4a168c0ab8bd4a01f00f41928c7f046e09ac4468ea7080e22b2806c6ed10860b8416d87170f161e3c268857b1b45402e4b086050c0e3fb437085410ab605542918959115140267ea83509fcf3f9c4295007969e37a45a850058dda1e24420884318964002801c6ed1082210c38785552003067c3384fff83e61c427fecf6f087e0e4c11e8ff69ff7383c7d44ff9840e1c427fbce111f513fd621f8c269fe71d9c40c4ff1879e208a7f7c43f06ed3fb636f87c71fd725b44fd88529fd31d9c3874fe79fc61ef47f2cac1148633727f1ca3b157233727f0c6eb0eb61ce27efc75d0e1d3f7618687f89fb728dc55a8cdc8f3f215c42987cb0f3a1e7c2038fd9888611046014fd7948e2b1466e488f81ca223c4644fd58806212a7e9c3bd10393f460ac8bf29f9f231c4564fcd949e2b3466e4fcb955a007400c801b12f53f262628011129d3f1e49483749f8b0c944b64fc38f262e5a7e0c831106e2d9a7dfc8cf11713ef619d82609f773dbc7dcc96d13f53ede0e7889311c93ed636b896c9f6723840e74fb18db61b745ea4faf92b6148a7d6cfad07360e845824fad95d60e5c5764fab906220bc59a4fa986560dd27d3c2af0f193e965b8863316c53e8e35486ab00393e862b9857d0a213e7e7bf84b50bcd3e762c5858918053e6e4c9879b135d3e6607c842b06c93dee7bd8ae89f2f3e5c57683a515a53e5e1ce839b159d3e560e181729f272dd43198b669f232e043aa8b029f1f06f40ef4f8d86020c141024f8b84b21d027c4cb2d16823dbc5ce4f87857a1e2a7c2c5790f113e0e415882716793e062be857909753dfe02380430bcd3df63b78c790dea1bdc0214f7b95aa3dbc5694f799052209c5af4dd18dbe37427bbcb6d0c662d7a7bacf6f165637a45944f73838605c27b8cb930f362e027a8cf51171a1e6c5bd4ec3806a3b0a7b7c43f10ad373e5c08b031716373c5984f6d8b021ab404981c70fd61ccc2f34f6b806a00cc1b34f698df63d9e19a880e9ecb20ac4128b449ec716b437c880e9ec3134c2854f5f8992142a7aec6f50e713d6e3a9875716f93d6619a880f03f20d8a7abc36506d60cd41164f558ba617442aa867503323d4e282814a9ea31e543d28b789e9f1e945be4f4d96d217cc56e4f4795021e947a1cb690c662d6a79fc6f90df60092784cd510cea173a760c03709a229f26a8c5d3033a173a681c3370b5e203a548c11d07112a36414882b16692a2618f82d70f152a164bd86331399296600f833714b12a0663a87a5161d29f61a18043008a0e3253cc06f02e129d601a803306d529c602380450e8129b659689c903f60e1a4fcc1f513f129a63ab881494cb1bb43c58711040227e2530c21318ad2976308878894b303c452ac36706ca0b841164a138ec2207a505c537097527e616c822a93db21fc6d249e78e8a3542012ca430049275651589d493a7288c4e949d1949627424e6ca331399272652389c89377293c4dd49af947e26ba4ccca1f1331265e50b8996932b28ec4ca4993946e264a4c4ca1b131125fe513897e92f728bc4bd49e5889a340a04cca13013125165098944808300c402049dd806a3c22028c03100a1012e04e804a809b0274026404b8072012a026c039009902665058098803b007404c401b8036026200cc01901310096542802493ab29b401249d394ca00924e8ca8d0049273653a802493932a2401249bb952200924d7ca81004926665308024932f2964012499594fa)))) (q (q (q (ReplayFast.packedGroup 6 0x167c83bc6e512c141b637d82b30f153cd6192840701c20d424c1ca1b153236623cfcaad0f3e20c483b8b9e8f3f2ab44c1906d0f3e2e7a462c01d003201123cfc79f16aa2c045cd8f350d061a1433d85ab07423cb44ec8d2f13ae2fac4988325212e2144462840720870d440bf83e0918b34bc5808b9b07422b1c5458b5520860d4c8438b2f06ee3c8c0578bd1118a17cc07250878f6e2d542d5908f17221bb4843508fa1322d52821cb0117360e842d58207211e16ac82190998f8e421284bcb0117362d542d583a11e5a275c64f8bdf165e40a484ac5f315cd410e5c886ed101e0cec19e8bb713a13cd634186850cf62c045cd85ab07423cb44ec8d2f20ba34ac5248ac715160c945bf87552102101c79a90432109423e6f28b2ea117040c2f24f358eaa275c64f8ac715162154220889512ae3cd4842479f96aa2c045cd879f16fe2d5458085ab07423cb44eb8c9f10a6422c847509391b2241415483e301620572845c7b721162e44376909193f21e2a847d08b17221bb438b84d716a942363768716a11737a45cb479f973616ac1d08f2d13ae327c7b78b2f10a61edc4ec8a49158e2a2c19287550f3e2e4481f908997121bcc843c80f06760cf474f89d09e5b20543a187550e9e17cc5bf8b891e5a2b9a842ce471711410e10986d70fa2410a841c1cf0d7542061098755113a3a9a83ec919206f0d447f3c0d30ba1260e556906d16aa2c045cf85ab1fce260c33d86850d062064624881d020640dc83e8b7f0eb62e5c5c487bd17be0edc597507d8e8620747f38a49158e2a2c192821319fa0edc5738b2f087e2f7c1bb89231a5e304c1a986db0dba03544448bd10f8a2e5a81bc32513fa383c1db8fef165d260e4c18ff316fd3f9e1c9903693072c047f38b548c9b017c4c1864c9fcf204440c87431fce40ea83bcdc916ad41b66e4906ca0df0bb4682506d94562aa46cc501f8af23ab27bdd06f07c12ab65568f7b16122c3480f85ed162d407e5868b09201317bc801c81d079e2b427bdcaad1ef62dcc57a906d16e20e848018cb113c6401683c8814a0073f0457a83a116ea0c94804901f16b21a243438b4915ea41d45b483a10b3a2abc5188a73064a036c83e89fd20f220544ec896d20ee2db480290030f6e1d7442a8b6b088241fe37086e317a941de3448687204641da83cd07915e941f657a8d1320f7205483cc75716dd41de373888920ee2f42804caf507420c9480f8fc116922d6457a907516d240245ba80d301be2b6c83c88571ede10e459183b502320e341c48147101a0cec19e9059008141e65a483a116b2167419289fd13f6344c4b0896b102a18143a1877520062db2804caf5064a402283bc4410f9a2152804c62d074217148045075874216745578a3114e60c941098755102a2764697896d20ba0d4c36d86dd01c2036c44288a90f4e2dba836caad1ef62d245ac859d1f8241b47f98b68a0e71d6c38750718f762f7a837c935140541b657a832520da245447486d71c062daa836c21306e60c941a9906b81be41a667e8adaa0cf1d6c81ccb6b0f7a2dba7bdcaad1ef62d5c81c90658bda2e7281cd03916ad418e2f78ae8a0c30c2c3fc50398bde401e67e8ae89ef72ab47e090391ef6401c33f905f8bda2d1a31ec6410c7a300282ec3a1202b0c9480a50078bda401a824c3530b8720042e18706a00f40e41d08b55209e27644eb8d2f193e214c80390491695401e3db9005200d41261d082132091413e40a875716a1413619e880e9ef73f047bd8b5516ca2e6c33f904d1ede40da826c67f0c5e16745248a8b064a27f44fd8a0112c225ac4c885ef0c0a181c0aa815902ae41548294f7b9f8241347bd867f168e413c5b1505b8f7a2f7a24fc49f09893dee7e0885708720f547bd8b53148e3e242f78ae502320ed41c4838d101a0cec19e804520b3179c2f284f309de1ab404982609ef73f041ea9059103a17bc63e83cf1ef541667b7905798fa2c7a826ca01132227ec4b589fd064a0f548268b53148a2a1c5b1859d0c5e19fc4b085ef0c0e181436a815502b2055c28a905516fa1dd45c79005108621043c7819f05b60c0433882bf0aaa07d438b5055894e1b6436e8889002223844af81cf0d7615042adc55b0a454136826867f20a941368269055a09e2d1a828c59f0b422212827c5ef19fa2b62826d04d20a2413c2f790539032207463e83cf15ba2b4c3ad8ffd15bd413e5a58b4f2006413c40e48999132073a828c32510322074827859d1fda17bc1e78add0eb62b7a827cb4b0eb60edc5a68ffd163d41361b98213209727f448c90499aaa3a9a81ccaf12072411e2f68afea07b04640a2503995e220741e790358bde2b3a72cc0df159d2ab65568b73156228cc66e4aad955a287c54e8cdd163138ae811896d1bff16944464aad9cb237fc7e09035207240f4556821307420c943aa881513b234bc1a789d7193e16a442b83d71c5641045b250458aca300a821c70717a2151c60050419a5e0d4c069896b0ba2304c31688010c0d38ae10983a11a5e38aa81fc2130dae304a81cd039207b3f6c5bf5039955a40e43a1875310322e52556c67f145e2ab466e8b64a0733f047f39039173640ee7018b88a0733f5c7018fe29fcf3ff47f38b9b206f31f45974fe79fae1b5c38d8213064a16a440e8391182627ec7f3503596022a6450d8cdca067) (ReplayFast.packedGroup 6 0xf8a270c44108860c94204868309c22f42875cbd1180213863d0909284ef11042218325081231d4793862d0c86434413b89191a2631fc753901506a229841048c011162224c069895311921ac435b88c30be6039400680b512c200142708bd091872d4c45ec5ab0ba1138640a874f09c2230c455877510a622f450050d188122b0c55390810b5623dc559427784ee31d431685f316a616c447b8f4f172932364fe893318ea190c793844108860c942048ea7202a439c1048c0111620f8c5e8890b0d060aa4455885284ef31d4316840904ee2b9456b90810b562b7447bc4d70b9d239e7539015114f08245f9427798ea18b421f843908120f542d888a704ee2a1c5358a6321020ed408c8a7707120cec19e8ec10b9d229e5228a29144242041da8119146a0e24646870189a2173a13bc9fd126631d432184091e4e110422185f9064a43443588853115609dc1f182cb180222c45e8890b136e1f0c15487b303de33bc530427790a6110421f8443064a1024873891b122a23fc4748701041e1ec416890eb02ba002c00690ed19d6230c47388a711ee092413b50ed810a22e446188a50e4209da875c8db11ba229447988af19d609dc0f682488e033004458889311e2243c5e889b711ba33ac3e1815d06261ecc00582130e02092413c50e7864a40541a888930162439646e815ca1a327f44998c750c861024793844108860c943588853115643441f182cb1162224c48582a90b4f002c00785a6a1a3110421f8443017a057446d88dd114a23cc46088af1126003c675820f202a0b44124891b11fe09de0258276a11f1e7c8478b751606433e867900787420e7c8038b9ca19f18fc63a89ef12320c9420485ed06a22e7406f9006a11f1e7c1ea8f65211e433c57a90db21a24394192840921ce215c4fe89fb1232335c1a885c518e9439e1928409035e0f84499906b923241ac1a850d1a1b62bd42fc90e721ca2abc5188325081243a48688854a1d31f145b750e7a1b62bd45578a3114e617e486f90e5873e41a2871c8b112160aa2870c32513de27a448c8961125e0f841ef81ef0efa0aa402c820f02ba036c1aa50df864a102486e8d0721a327f44fd891919ae24c479a901518ea0f8432390d111ae22a286ec325081222bc45a88dd21ba31d432386491152321e80a82cb190e245286ec32513de27a448c892f21a20f8286dcaf5064a10245b883a121022da480289d913ae24c464f83df10aa1dcc15087b721821e2c5b65005a00a2dc2867c325081218fc63a89e9125e327c1f083df10aa215c176867b0d0a411c2f790cf0b6217842768af90f7a2bf2867c9ef0bf2102486d8393219d436e1768919064a3a9c80a835121a208242df88dd12c2242486cc77d0551435e0708354a08f1a0c342867b208e374e31f8c7513de24642fc84090bda17bc2d88a8715862b945e888d921a20e4c6e950d1864a3cd41a880db02b9423e1ea879f1eca10fc84790d118fa2c8a868c43f21a231f457650d1a1a20e7c86ac43f219d434e3d28ae2a1a318fc63a89ef123210fc192840906a2037c867ccfd219b31f4569508fa11e411c57a508f888210fc22185f9211e29cc5188aaf16462dc41d090cb102a17c43a785b115b642b45b550cb87420c9420489d913ae335c697893118ea41747538f3506a2152410480db0b8222a4456888d11d2235c48186e502ba432615483e2a11f10fc21c83d520120e441d0839f165a423c57250c78b62409a804c63f18ea27bc48c843f08720c9420483d506a2037c2f68b2d155b2b941da908e8f3f2ab43cf8b1911163724584488b961a222c8048b16a18b2c543de8b10911717b4586432fa16623a4383832f111542ce36e86db11111e7e556879f21662dca861c71121831bac3768b6b217f1f1c5b650bd912a262c34550bb9f7e06cc1bb50b3956228cc6cc48d196de1eec5b6479f8f3e234485985ef15cd42e62cf85a1111142de18584949fef1ef411e8ff710a942d60fd82bea16717b467e8b9aa163248c4fd837710ae33160818cc491a31e7c55688d1106242c2468c8d121632b345278d989d4704646968b8b0bce1d3c26e84e5215e203c1c786d51d4542be19d833d137542b608c8d2ca15716c484e825b0bd61a7c462509d84b613d4462508f948e16c408c909c91a3234484750a9807200f413e50a5813a0284140509d8712179c84dc33b067a139453e42f186ee2cb2174c2e905e209e284cc2ed1805423e2f68a47158a36627dfc3771e463efc0844dd3a04e2cb24c1d0870551234646889830726374a71ccaa11c722a526e9c843108210bc25c909a91a3260c6e9908f21321a143418851064a210c42090a5080610bc25c8915182e2fac4978a0914220f841ef82ed115e234484e8377016e17bc084509990862104201842f09723a9c60b8915193e3dbc84c508f840e084c4218841085e12e460b8037146e1c643ad8a430f7a28ea825cb7b0f762de26e9d08f209621545ef8dd32139429e1e783b715a5423e4c18325040e084c853885517be10e46e9908f19121d0c1db884310824294217891b182e30d401b8a370e2e1d6c40586ed14760e1c51f82331ba1429e19289fd123242964218841080610bc25c8351182e428e06f90a199fa285a84fccfd15b942764218841085e426e60b909998fa288a84bc4b91081423e5118d98a10f)) (q (ReplayFast.packedGroup 6 0x2d5a6fdcb57160616ac3be8b9d081231d4834891b18522d5c31685cf097a23dc7018b811bf62e2a874c6d70e921c1a834c62d130140de0d690e68efb2d5c192840921022e04890840921022e043be8b5693030c9481b40b5816202d41f1896d05d643ba014d08f0bf20f543cf8f6500522bd45a485ab130241a4682caaf146229cc1928409224a27bc4f48919125e327c1a883e110aa215c683817f016243a40d78d04a24b0c942048c750a92321c325818303160f84891c351123224ca4c0c98120d30e841cf906916e1260621f8b2320de31f45b8464b8c96224c4c0506f96920c94204908116d241bc890c9ef1232447e1a8911981a63eca837cb49081242045b4877d98ea18b447b4029a11e17e43cf83d51eca00a43be8af120de0e4488c885713f6335c63a862d222e44761c88af10b56286c54c8fad07462b3c8148c8d0d461a7c22a801d0032446e00d8988a2330e448869117903a2bfa886cfad07462474567506f94322a5c1928409208641bc42b89fd13f6246466b89311d4e0d4463a83e107be0b1c0f280b10c8622b4458889311da242c46e821502ba1e6c84cc07f055141be8218a5b152e0c9420486850d0644244f789e9123224bc64f835107c20f7c42a80b120dd415e19289d913ae34bc4988c9f1d4e0f7c42a82d321311df61ea8f6520ae1df41c8839307420e7c886885713f6335c63a862d103a444288ac20501260992888cb2d22222b92889c35501620392888cac5148e16ac8148c8d1d631a8c34f84551d61443e00d89c8a21b2074885cb2d123a2b923bed0570b5617e41928409208640c466789ef13d224644978c9f18fe3a9c80a835114c20f841ef885510ae082405882ed0d0a057446d88dd118e242407282a90f8e1df44b088c10012440c5598c71156d333e192840918ea18b4884885720fa27f2000c00118fe333c51050d18d0a10246438c750c86410c19291011126001401d8a6311ba0ddc0ae892312620f82821c3250812410a818c5f9064a102481889ef13d224644978c9f18fe3a9c80a835107c20f7c42a8857041202c4176868502ba236c46e88c712120394154877d12c2230400491030be62b0a818c325081231d43168643190e4344884885713fa27ec48c893118fe0d4453083e11126034c05888c901ca17cc81851098d6231d282bd0ff22120e4c82b5109864a102463e8b1f220e410e79389ef13d224644979042a20f2a9c51485f9064a1024883885713fa27ec48c8e0f19ae24c41bb8c7507c206ac32190e6a20f29ac5538a290bf20c948808cd70b6242c2882cf27179a3c72881c6830d0a0c94204910113de27a448c892f193e0d441f083df10aa035483751018d061a14192840918ea190c6438c0111622f444db910110aa27f44fd89191262439c1f05101864a10243e682ed0f8a0f7c3d9893312322982643c325190d3f3e7e780e4a1ff2a9c51485f916a60e8482790fb864a10244ec89d719ae34bc4988c9f18ea3c9c1f088570c861a148734029a11e10fc0148aed21f643f663e8afea1f72bc487cc43f15da10e486ac5f314360f5456783b521370464632909b071100a684783d50f3e3d940148391103a435287bc0d306a943563cf83d51eca423c014839f07420e4421f843916a62cb4572891d21aa27a464f885321eb43d42d58b2d148e323287ac7b7148e40a408c8c65071a0e24405833b067a29740228b8f09e643ce3e38b86a1ab2d4c21f8b2d15ca16ac523843918ea18b46464d0d841e0d52646c119071231941c6833b067a173c2548044923b19ec8144029887e09dc0148c7d153d00a613b8441087e110c2fc8325081200a448c8c7f1d4e40541a88a610412034c86a8f1d025243cc2d585d10c5a31d44f489f3125e264435c90eb0d761c767ce90f48d73298c8788a76805317e449989ef13fa323463a891b122a247431686b10d7223fc46a8d0d00521c7401d803914d604bc876c0d31d6d00a60158029024e04ba38ec853087e1c72686cd0d087e43b4429871d8bf21c743e190f598fa2caa875c44108860c94204868321d543ce58f8b4b21e30edc78750ef8eee0aa238ec441088622bc5e888dd0e3943b667e8a568e3b31d432184091e4e11042218325180222ac10782cb0f620b441f1815d017a002c00688e90dd21c7439082789e532c7c6f6d0c715ad32364f78c750c5a10241928c7f06a232340698eb714d509de21f827713de344c6f68ac3154e2a7c40a85f30b561d3c54990ad156d37b6204832504ee27bc48c835101a63a9c104820714c2405463f89f3132227a464f892f1a26110421f84430bf240c440a85f309c21d3c3ab805b0c8a03640c2817f07c61b945358a5714c629ec2d590ac8dcb1b9435d8d331e511b9668988150e8617cc33d8683010a22e4485888d05521b944b0859b21da37b48148e4715bd37b65928ded164d43b658f902715ad40c65a98b7d0b563ece26b85d28b0f04640a344e193de344c21f88150be61d3c2708a6b14ae298c8188a7a89c310244f789191d4e08241928351202a31fc4f9899113d2327c49784410886138432186b121ce3004454885307c62f4448187cb055113862f984410886138460088e117a2073c3418d330d7513862f9844108860c9420484e110a643b42c387cb0d76424c7d950ed915e2f44464909301ca02d405889610efa) (ReplayFast.packedGroup 6 0x214c5828c89229b2a0458a5101a2022f7c8a1cc7d16091c76014888b16121c744fe8d132285452e2f98ad0a2872c5c5868aeb07aa451440a85f307223eb4568909b2052115422b869f222d1c760148b170f3e0f547b28b1b161a17cc58b888b161216ac1ea8ad10e3a335c8a191499ede215c5828439228f0ed484dca1f2135450e33d9029160a3eb4195843f21611c76568888b161216ac50f8b0d0e3a18b43588f6f10ae2c1421c912e8e3b2b4458b888b16122a7450f883d0806450c7b78857160a10e41da81190e3a0cec1c451458e861d543a78b0f18d22c428a1cad115d619ec8148b051f5a0cac21f8e4716223ec63a7823d17df2fbc40a43dd93de27a44a386070c0a05641ee85651f622582880c83d08161034880513f8cf6431a89dc5b121593226644875b2189445e54e8019003a006c4cc5101961a1a0c3428a9b14be287488b8bd122023002532ca65101d445e3e28b14a2031eac58a50079f522c1238ec119076a1244247838d03a60bdc855826080531e7c014871d200d145e28b8604a1ab20543a1874f226e2e2a867c57f0fd5401e58190071606433c7c98c7513de24645308b8121aa3fcc5ce50d596ae16a43be50cfa19e2dd238ec02907aa1e7c7b2871d0722435457a8a9714b62bcc319912b18ea10e4221843f088227a45768947193e4404578911714360e441d190fd159d440633f88530b3a17bc30285650bda22d449583a8a1ab1c74014879f07260e841cf90d5220244ea89eccd718e944061ea8f65225644045b150d58e3a0e7c1d0839321aa44ee5918b711fa62b6a86ac71d0722207486a510196423f4c56c50d58e3a0e441c983a1073e1e7c01490d508720f545238b2d15ca43f62d48119071a0e2419d833d20b229f286ac3d51eca20742a04ee38c7e3b8a2a0c44108860c945a98b631f4a2a1c561859d0cfe31d44f789e913e625844a38c9f1322181430388530aca1dec2538155112a22bc4af88e50a46073c2a086ba8e3b00a43cf83d51eca1c7457a8af3225610e421f8aed21fa41ae57a85ed21aa2bc238ec029064a1e7c20483d51eca1c745ac910120d62454658892f193e27d41f088570bf631d2835d101218241ac5a4832508120f547b2835114c2034c5b4913b13d2327c42a9067103144ee63a91398c5a3ada835cb59064a102431b8c7520d627ba860cb59064a10241ea8f6516e242045b4913b218231d489f8915125e44f2860c9ef13d2344c64f881510aa1d0c3a787b7218244e289fc409064a0d440698ea7040e31d4316913f102a1d0c8a0cd810ba144fe4ec89d7126244f664f83e10bf6215a89dcb71064a2d2431b859d18ea27bc4f48d1312c2327c40a86d510aa1d0c3a787b7227334f45b5510187aa3d9421f8b2318fa430e5ac840916e242045b49101218632c44f188150e861d3c6348b6aa18710245b8908116d22d648808ea7040e430c4f78d13102a1d0c3a78b6b226f135c6cd50c388123a9c1048207064a0d4480a8b7121022da45ac844108862abc5188a7318ea152431d8c0111622f4448589b70d0e430c05a88e720461ecc3ab87c31d0d430e4ec89fb102a214c3a190c2816b24c405a510196e210fc5918439064a10245a4863718ea27bc48c8d1306a2205406f874f15b62dac1da88df823235e4856471d80520f543cf8f6511be1c74821912b145a29bc55590fb204a2d8c89b89151962327c4fa910110ad44de8958aab14de28b482188df064a10247539015041233f456c910310ae27f44fd8cd7126231d466783e107be15242cd88b121ce2584485807f21dd40962049081102a2d6c3a1874f20422d7238ec43f226e1c7465889f518ea18cc812471da26e110421f8443064a102463f901506a2298489c86330cfe31d44f989912276441409486b90d76028c38e513b94c2414a89cc43f204944de21f88df064a102406c863318ea27bc48c8d1306a22984069913116fa44d626b91338b52174a898c8150be61d3c2d486e59f66138656e8b25215a2dda06cc441087e110c2dd8325081228b45378aab16c6420489889ef13d227cc48c8d13125e327c4c88ea7202a0d4440a8207041213843a7875700b619140c280d902fe1b941f15131887e2c84517843918ea18b42f98ad90b5244be1da8c8ca25b1d0c38848df864a102446f912b145a29bc5558b470c7e31d44f4892f193e0f7c42a88571a0e0bb434290dca25718cc33f8c750216215a6cbc63f18ea27a464f85ed1b2e215a46fc43f1a7e237c5a38b1f0c6619fc63a89ef13d2246464f8a6110a62d2c644875b1bf7361c5a648df888210fc2218325081218fc63a89ef13d227cc48c8947193e264463f8ea71e6a40541a88a610412036c06f8dfb0cfe1674429860512c215943bd84a72252237c86651298a46257c02f8a510021237e02b85410d76073c46f88b514c629dc893c3bd1e1d37ee06f863f18ea27a44978a6f155643ac8294d3f881237ec5a38b530c6619fc8408c75169627bc4f48d13193e205442987430e9e1edc69f4dfb8882110c19284090c7e31d42f689ef13d22d8c5228a87158624644a38c9f0cfe1674753835110a618144b0820901b615942538bd4805300a458190071bf544860d580b702b9423e1a880d320d331d431685d09bf7423c0148b570b562c0c192879f081237ec4f7891906a229845c080d31f66))) (q (q (ReplayFast.packedGroup 6 0x2df26f1caff0e8631a47ad4bed8cb216ac4fe8e0f10620c941ea85f307062b3c3728aed1f5a40bc21f8377020623dc63c8ba28dcb19642d585d101d603d42e78eab20521a7c08c85e7095245ac023438393fa16ac32c83250742378c83e410d821a0e0c5b98af516e20e84372867b22ca2b6c8148b2322b22fb28b2c67b16e20e848b28b23087e2fb67238bed16d545962d4867b22ca2d64344868716e20e845198aaf146229cc4188e4716d61d3c40a89d913be07c45b68e610bca139408e8f7f22e70cec8b8c6fb101d459609185ab0cb2189445985d0a2bf0cec61f50758742457a372c8311ede214c59187b716de37a43de86e516d91c860aa86068dcb2dac51990751c8d0e0e08687210dca0e0a7c4c80f0b9e0cf419d84c9139100361928d2f12d60d54072800d02b2148c306438387aa20c47c48853172a1ef45c38de9171e1bcc52387b720ea16a4407833d06760e0c53850758de645942d4880f067a0cec83a8a70a2cb1bcc2d591648dcb20c43908f6f021a1b9459785f315ce0ed48148ae710623dbc5978a4b10ae10e41ea90fd15ce20c47b78b2f1592292c42987b710ae10e41ea85ab0232323465e83890c222e2440587890f8e2e428b2c80f067a0cec74f8a708dcb20c4390885310ae10e47b7810d07aa1b945768afd0f7a2be42f98acf076a286c87e8a1b153232f2897c1c30c510e0e27985eb07061d0283acf8509e61ab40e38c648dcb0434418872110ae10e44298f6f07aa0e842f990750eae1f0c3de881513b227846978991190241748b985a922ea3af43728407225e2a4c8b88a9ea25f16a422084430872454445788e522ca420c5908ad90c5a44ba372c3a110623dbc192908106a2034c37250839f3a420a8baca0914ae45c4531517387421d5c40a89d91a5e45b61929142a0eb043439090750be620c442b84391ede0f545718b2b22da16a475e9171876a43f28b7c1cf115e23928b6c8311ede2cac1ea85ab0cb23aac2e785d1099203d4075869f1efe45ae7b9833b0c52203c37d8eaca2cf09743a0507590621c8442b810d0be6459c83a5169952640a454f51679062214c3de8f6f0b52391c593902715bd45967ce8c01039e18c435d516394ae40a4531516184ae0e1a8afc84908064202459c18f018603ea390c10d106219ec33f88b317362d8c5238ac50b5619643118d0f10aa2e543dd8b8f0a5e1c828aec67f16c616ac88583932286451e69790b09feb08f45c34d0f8cf619fc5b186591b6a16ac21f910b165a048c2f28d0f0ba122ce2f988b29a1f04740c780fa916719ec08688b316022b9c1d090291c8e2cbc5c4843f17db1d3c11e881517da3ea2459c67f0cf60c944598af3221a2b3c8a190291c8e24546588aed15f22fac4f1843f17be343c1ba48b38cf620c41d08ff5102a1d3c3ab90751166391c5ae48b3864a19648a18db5122a053449788b29feb19ec19289d913ae34bc5f5914315b240a47238b211fea2d728a1c5ab0cb217440698de306a141d621f86e8a0b30c948a348b39bc60f82390ccaf10911ba657190291655043641886e916e22d240868f6f10ae214c21c8b6f0f7a17c45918b6b156228cc1ea8adb076a046465e8389071a3b5c406833d20b22732086cb490be219ec5a4914316b21a1c344883115ea41d45b4859d15b60e845578a3114e60c9483c881513b2275c4f1896d17d61b548ac88550f6e456c5b587d10dc61c843708bd111720dd444488cf02b2036c08688b2a2b71d7469e5159887210fc5919157876a35e608c8d79204d450e56d867b0b62409c5918bdf16de1ef45ee8b6a8dd31ba48aa914322ae2d444188f6f163e214c3de8b4d15ae215c1da843911bd455e41888570872214c7b785ed165a2b941da8b950f7a237c5c351558cfe2d1c2f68b62955b1edc5565147880e3c62445c90505511ba641883d511161ba47b78f89220317b458f46e9a202450c341868510620c948a38aa714d62d4c58f83a1087e2f7c82789d913ae34bc5f58fbf06ee3ea4791800b001a02bc05c823d17a22d441a9896d0f76084c37451478cf617b45968bdf0b622e543de8bdd170d222e44591438bde17cc5a94dc5864a101c6e2510195fe426e2f68af09bdb277c61a872a911720c444588531bda2b5c5a887bd22762d326f6c83110ae1c7621c83d50e3932f62d8811907120e3476b833d04ba29f485584f3197932261f18aad85421e2a445c67b1bda19ec3cfc5ed218e2b9238ec5ed155900a61ea879f1eca00a458d8aeb161a1c745858633111632244fe89fb1c1e4402644cb0d161619fc8a1488b961a222c5848aeb07aa2c5c64489fd1a26451440a85f307223eb4801cad1213640a408c8c6508aa115c2be911699132c34585867f10ae10e47b78b05162e0f542f9914715a11c76014879f07aa3d9458d8a9b143a2c3457585f90e3a32244fe89fb1c1e24c488086430c8a31f4582832b087e102c45488d720060e648aa83768817102c16583dea2ab448441d83e09fbb1f147ee5151888611045e8510199ae44028a6c3b71609440640c881d07220edc582843f1f5208f4588875b22993226014879f07aa3d9458d871d161a44043588f6f10a62c146448b0f0f4a2c52880c88b161244044f78e0f22a2450e7b79142a2a71ec460051518cf6312440e810307220edc582914f86563fba880d1011ede) (ReplayFast.packedGroup 6 0x2e42140d12f0c4504361db80d990fa2cba008c8310022036457f8b71021a0e7c1c98b2d05022d4c1c18b630a8244aa1c1cb710c7e31d44f48c9f125e102441883250706215c42a83e107be341c33d868505da374a1c1c71d16e10a0606c8aff002204341c98b2d073e2b941c88a4716e220c41ea82810e3e2d8a140c0d915fe00440868393073e0e4414089fb19ae31d431691108503036457f8011021a0e4c1cf910b165a2b941c8883110ae214c21c90f4821b2dc457f840910620c94140810d16a6365c31f8c7513d224bc64f83e107be21543ba885685032b0c5438a4516e22bfc2048831064a0a045b18fa50cfe44ac63a89ef13d224644a38c9f18ae0d4453088530412034c5be8fb30b3623a43028607094e15940ac888922a10366008883101b229cc5188aaf15ea0e8440985f907062d2480290db0886110486548139062430c86043838b760e842d5906e81b303641d0838321351dd61769046870703641d183a1159e286c7d68391002220c41ea838315e61c7e8958705887243f21c1c5bb07420e0c4fd8cd718ea18b488e43838b560e8488683a3159e286c7d683911062215c42984390f6e204c81981192052323457c83890c221f1c405878915f5036600885ed01b227f448c8d1318ae205410387050e860e0c5788ca715ed0e0e00880d913f6335c63a85ed10620e0c08690ff1dc50e0e00880d913f6335c63a863313fa344c140902481b3004441880d907062bcc33f912b1ede10e48358aec870717b45788a5b14322a5c41885ab21f2215442b8d070cf61a141c185f3102a1ac456790271c8e31d45768af913de1c7c7fd43839062410c20489d919ae31d4321905681b300442f6883101b2043489590ff168d09de66c8c74821b20c469f900904ed03660088831021a19fc14080d9204a28b455590fa850316ec4188277208616ec4188277206104362dd8409210220c41928f6f10ae09dc06c863318ea27bc48c8d1306a2034c8984011821a27f4689801115ea2dc41d0907a80230434140838315fe2d4c5f6839107260e7c59680110cf61e7c8aa4011972a2b945a98ac3150e291457f89ff1cc627ec4b589fd1c1220c41928775170e1d343de8c8f16c61674317896d1fda181430388990dc61b840ac805d061e00443fc895f1be316242914d0f8e2e27e43c7477596a62a1c5228a01132227ec4b58831064a343c5b1859d0c5e25b439086050c0e1b5428a815902ae1dd482a8b8f16fa1e3c3ae8de393f21c42687cae507aa2b145238de31d6232f25f6c281021a0e0c5a98ac3150e291457f8a01132227ec4b589fd123220c419290151e6a2fb48aa8b630b3a18bc2f7896d0c0a181c36a851502b2055c3ba9055171e2df43c789f90e2222643ae8b8697db04344fe828107062d4c57f8e0f064a343c33d85ef15ca1e7c5968bed087e3fd41ba4de382320ed42d88ac5148e378c65e85eb1d8a0e2c22a909c9bc7046419e833b0bd613cc4e44d0f95fe20c45a98b9513fa38246878b871ffa1ef459685ef15ca323e1da8b9515fe2e1c3a685b10232323c36a86df0dae2e3c5be880f067a0cec4e48bf713f2132c38b4c8f8b622b14392872709ba08cc2f5838b071a1a8c34f833d067611546474d0f96a627f470783250bde2fb45724c8f803a27225f6c5b11be10e0e4fe8d130706426a3dac5b920990e0e1d085ed209d0a0608689fd123220c419282810cfe0e0c57f8b9b16c6343c8ae839f22850e0e140867f021a27f4689838316022d941d085ab1e590e0e08689fd050219fc48c8325070644348a18af2870704341c19020850304344fe891910620c945f68de315fe2e6c5238ac516c60a047be8b871ffa2cb45ca87b5058a10141078ed106aa034c3d48c8f16f91ed65728ac3150e29144fd896b13fa38244188b950e9a1ef47f78fed12da1c8444c86d70c6222c44db87b49fdf200480d8724913328044c889fb12d627f4418896d0e42181c80586e30dc205640ab88990d753df61408ae513fa383c19285a91be216a457f8393215a2cb26f8cd2d215a3fba390c6350e4131de5c786d916f9162e3c98b8e85032d8c5618a4515fe28044c889fb12d627f4704891911fa267c418832502460e7c80a8b951efa2e1c3a687bd0b5237c4316866d18ee0d4c06a812b025209f414086bb2016162c2d1900e98ef16a4103821316fa135c2e9871701f61b540608c770e493df657f89fd073e2b1409180511c1e0c9463c8f7d1fdf040c7f78b2c9efb291c63c84ed1c8e071c08e86ad0ae616047d08f5f0eba27247be8dde9bc704344fe8d1317da17cc6f1883107aa408450d8afd20fa2be43a58bbf205e0e442d49027023243f463284570afa1ab283ed07d206720c4819507d8e861d446348af6a04304344fe8d13074220543a78757170a1d5c3aa874320422dea6f1cacf074220543a187550e9e3d348108ade97db04344fe8d130b562fb45808b9b07423cb25f6c5ab021a27f448c83250cb22fb457f8de3165a0e4c83e4de3821a2fb46f18ae507aa1b926f8c5cf11ee12f46f88b7ca0fb174447b80d31d122df26f1c10d17da2bfc4fe8e0f13f620c4192839f1bc62cb421f8ffd06ee2e1c7c4c10318f1378e5ca8aff073e16ac32c83251bc62e1c3a68f889bc72e5457f839f0b5619641928de31f1119362a4864c9f133e2447b86d5201a)) (q (ReplayFast.packedGroup 6 0x4a441883d510ae3dbc21c91750d6e20c442987c310ae11042218f6f0022043413680290252204c2dd8811142a27cc4c88a5d199e17d645789770be9333e051809f0d75297621c83d50c6628bc56c90fd164128564188c751e4e190c31987ad145a2aac7ec48139062429c1e7843f22562b6235bc02900220434136812910620f545218ae316c20f3c8958439087e43f4595412988120c941cf86b70f4a204c09489fd13f6246466b835118ea034c89c4129873e20c419291050252215a4bac63318e9204e2048325102e0edc40989fd13f6246466b835118ae31d47a380d3040e18b48a0481390623dbc7ba8b21164a1bb43198c7513de24646908c568d6f20c4192839f220a2d84319912b18ea10fc4f48b2b193e0edc094c12910a509b6008810d081220c42d5881312ea27f44fd89ff1232382466b89311cc631d4793862d0c8609b43d28a5d0d6e23dc53b46b7906210243d6879518ea190c3168f270b560c9450a8ccf07be1744069835504ea09cc75887bd0d6d3ac62d5862d0ba2034c1aa8209005a365c35bc6b70ff1365e15087b70f8a0aa448588b115763b9c55b4a15906210243d685ab18ea18b47558f27064a10e4221843f088228542e88e3901a60d441aa827504e61fe43e187bd1b2d38e60518f9c94bb20c41c890a7087e333a136c32514822afc57183cf0ba2034c0e6835106aa22c413a826d042626dc5bd87b31ba2207c3ad8b8492eb20c41ea88571ede214c21c90a712ea28245298a571506298c3de8cbd14f525d64188f6f214e215c21c88530b5620441ea8a5d0f861ef471c8ebd12ea2a4c54f8cbd156d25d6220844312e939fe02c8325030a05f41aa8dd387c608241544975916a25d42dd85f49b2f207c75e8c751e4e18b432187ad0f4a2854815875b15ba32345924a159442323450a4d3f946a1d6c51c4bed8f4a2dda52ec83110a61edc42b84391ede16ac1ea8ac114862cac5719029191a046465e8389170a202c3e38a5d1719204e2d5810d08120c941cf881313fa27ec48c8cd7211d204e008810d1062214c3db8f6f0b562fb43d287bd10263dd45928b270dda29963ad8a64902720c4429839f10ae0c94882881299b31d6c40f4bed9062214c7b78857064a0e7c8828b2b10270edc094ca131e1e204c541812890271e943de8b76825320c45208abf170a2dec67591510f5e454a086c0110052043443e8b00821b0044014812910fa2d545248a8b10620c940868b650cfe16743178cd913fa27ec50085ef12c225ac4c88ae70e42181430383cf02b2055c82a8d3e821b2e5c40989fd1c122fb433d85b1172e178426e84ed17121d343de89e70e562dfc11e810d1e1d2fb64fd89fd0bde2b9c1e78831064a2fb46498b891ffa2cbc7878b7f1cfe1b5c26e896d1a1b166c5e04c93879e284a5f6ce09087210fc5978a1317123c3c08c8b7f071a08cc6a54813972e204c33d85b10bde2b9c89f8b2f0bc22f7c3de84ed1711292e3b08d3c90272fb45cb4775877a284a382c1030466316231ecbd1115e18f4472908289371d9c38c44058b622f72094c70513fe398c4fe8e09133e27ec0088129080a00a45b2881315ce0f3c5cb867f10620c945258a1317121d347878b7f04261b5c4b087bd09361dd2525ca4b07aa10e421f90fd165d1c160088129080a00a45b2881315ce0f3c33f8a4b10620f547b788570e0a2cba409c67f19b227f44fd8e0f073e20c41928813087e0ddc7fe81031a19204e08688b714263c3c6498b8916fe166c4094cd9972e19fc5f6c8311ede214c0868bec991f0e7c6e290151801204e36b89608eeb166c609464d8ae21662094c011064a04a4202877513fa27ec4ff899f1c1e38247318cd915ce0f3c3268b2f07260dd411e88128c9b2e5c41888b7227e323c6cb864d093716ec5098f0f17122dfc36b8e7f0f4e352c383849b04e2130c3fc89490b12254426f4d9797da2e5a647c8b70b560c946474cd98b560c941cf8cd9165e0ddc1ba8103047a343663c8b8899b30edc45b8c93873e323e5098f0f171240fc5bf47759062215c33d8855172e1ef48424405802221f401443839ee618a2094c0110052110c21f8441070627f4500899f123226440948391073e21f45978ae7172e22dc89f864d072216ac1928405080e0d5406985d3097a284c7878b8919262dfa326c3911b2d10161c8877514922b1c202864c8eeb1ea469f464d873e29245638a8b0722420c4708c010f4e34fa202c5ab0bf216ec316864d0ba2034c0e6c325080a3432094c02900220e0c500899113fe398c4fd893113fa246421f916d165e04345cb88b7025219ec3ba902915cd04a65638a8b0882110c21c85f90b7620c40948c8f19b207342038ea71b2f084c69fcf0f16fd073680a832518fe3e7484187f90d76238418581cd180212343cb840306a23a9c104909299b340541928c7f20b21932647cae7087e2cbc5648a4b08720f543de8cbd171104a65638a8b202a0c9463f8441088610e42dd8dc51f3a2fb43fc830b0c9a1aec0e68129091a100c1a84bed8f7a204e5098b88870710fc4188813070619ec43e8b2f218e2b9a44cc6f3101e1e2419e833b0a6e29f2409c43f10620e0c33d8775824616ac43e810d165e1c7e6248e610e3b207c08e85410cb603ec6b645419d6e22cc6da438390a61edc2d5887d172e2cbc6f487bd2112) (ReplayFast.packedGroup 6 0x24c463a8f2707c20f7c205862d0c861e543d288ad112622c447688dd121609d40ae800b016208541aa427580fe0aa475b81e521ed04a60088059021a20c421f8aed076e2bf413a8acf123a04a2187c7a515ed09d602c8011087e2bb41db810d024609d433d867f0b521c7c579427595fa10fc57683b7106204a60948c7513d2327c42987bd14262be2094cafd087e2bb422084430872296c50c8a9710620f5432186450c662bcc2d5812913fe398c3d687950f4a3f6471c88b115f62bdc3e189130dda0c4440787f9067a0cec76081cd8e861c3a094c5ab15fa286c4298de90f6e1ef457d889915f10166086801102520164418912b08120c940e6849f0cf61a14341830f0c7e31d44f789e919ae383c64f885507ba157c55582750b620e4c85843dd807600f45378a5706fa0f722afc32513d224bc1ef82ed07c227bc48c86b1010a22bc5e8890b11ba43842d090b902ba082486b430f839a127c33d883122562d1c18783932086441a24fc40910620c9442b89fd13f6280448c8cd7126226443588c751e4e0f842058a150c8618fc4568b51118e1e543d28b4f16961bb41398207222509ce3b38710839b20c48958409064a09cc42b81cd0c7e0174151cbcd18e907361cf81cd10620c94882912b145229ac8814273873e07341929105081227f44fd891919ae24c4358805d18ae405463a83e107be2d4410486430f2a22c4873890b213101761cf8dba80b310fc02c867b0cfe017485382a3061e09d41398a6f14ae0f768638a6284eb2aac54990c7153d09ce21f867b0cfe09d4192840918ea27bc48c89e9125e27c4731885107ba09cc3d6832518ea27a449788310812110c070868322a2236433f80db02ba0f8c4f789190d6243ac0f785bf12c109d65958ae3218e2d82139c35504ea09cc10986b50ff222da1eec32508121ac433f883118ae0d4480a8f350d6d0c3e7948b46854718fc7948ee280bb1024192839f039a0174535863f01be31d40e7cbcd06a107362f78aa680bb20c4192839f220a19fc204805d18ea27bc4f48919125e1ac462b8351202a1ada02ec831064a0e7c88286830c8618fc5148a5d16a1016621f840910621ba4853871d13d227cc64f899110a6285402c8633199e20c44f48c9f10a60c944f789190d6227cc4c889470882110c40881cd0b3a1c841ee89610c0a18f448484a70ef601747d79150839b20c4429844108862d443e185f480b320c438e89e9193e214c667871d13e6264450a883113d2327c429892f13de246447e8441087e110c2048325039e016402e820f039a157c24f80db1026454444a88b922de23644b488a511e61aec0ae804b0b1e0f8c3de830f0fe60a8c124827a90271f0c3e78b2b15c62d8489d8b84893f10fc21c83d5155228ac58f8b5115ae127c5a3455f887e10e41ea863f1dc62aa45158b1f16a22b5c24fc7bd197a2d320e7c71d13e6264450a883113d2327c4298325081227bc48c86b1125e204c67081cf00b603841aa82090426127c4849150893f25cc4a590b912c2127c2e441cf9062214c192840912321ac422084430c7a084c1aa80db0b7e258485988e122a2073c2af86ba8c7b242431e88b699c320c442983250d6211042218b511bd21f0c8a888af120a23948418e7f0fde1aea409c6451025333e54187bd142629ea50acaa70c7e333a484c7c3116f3c3c5bd48138c8618fc7ec87c316a11c7663a863f16a21e947878b4a8dd310fc2048831064a0e7c37489ef13d2246464f8a6106a2214c06f8b1f16a22d2c1db87bd19b22d32374c831064a0e7c8828441081231d4321863f0c6628a45538a6b16a21e543d68fd911621f0c485885313fa27ec48c893104db315c81b8dd2825300440868409107220c419281290cf619fc1368b610b521ba44098ad9103e40a47aa8b2101a610fc1c9914706a11ba633f8aab14de28b43418831064a0e7c8829103142a45444f789190d671eac647426d8d0a19fc2048831064a16ac136871d0dd21acc1c99109208627bc4f489191c1e24bc1a8837707c202c40848ce122411ace34186850cfe19ec2048831064a429c8b491630d6631d44f789e9123224bc64f83e107be21543e287bb010a22bc48588dd116e057402c817f055208241aa48b7801602c40e682a88d6722dc33d916322d21a0c342840910620c9431686430c8a1acc2e880d3121221544fe89ff1232398c1a8835504e61fe2484c7c50f7a2f4440f87ad0f4a34fc60046e98cfe19ec418832514822afc57186e920520e4c8688cd721611c7633d843f214e1ba43d2871d1e1e2c9238ecc4902323c3c35cc7a515b91ac6015802d06a909b6342867f081220c4192839f220a09b4358910913de27a448c892f06a2315c80a83e107be0354104815d11ba242464f88550f8a1eec15446b1873e1e944188325220a102421f871d0d6231d44f789f113d22464731892f18fe0d4462b901504121ae442884410d0a19fc4188e3921d6028445b87f894bb1eb47ec471d887e20c4192839f220a048c2d5867f0cf610241db8ebd14c6288454f8aa10a8218b432b865b18ea01cc4f789e9058a2464497835118ae1ade10490ea84db20c4192839f220a048c2d5867f0cf62a0c5208abf22063984624843f16560edc38e4129821a0044014826d02521adc4098a5d13f6335c7878f4694bb00a4008810d04da))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3ea4597426b874219ec1928e4722b62d545bf80df1d1107c633d8439087e2cbc0f8915715cd07c64288441088634bc82e8c351cc61d5c1d08ac914922b1c5458831064a1abc0918dc500a210145c4826b112a3f644c587a716fe1a2c0f88b910d6e17c45aa46b78b521ada135c6871a66159c5b287f913ce1cac2d88b7f04d634841a980df16a910161d08dc5087e2cbc82e8a49158e2a2c33d84051fb21e9c5bf875d09da17842878ddd0b6a12b44e8488f8c9e223a690c64f11ed101633d8687080a2d92647c831191e348442b4c8f991e34864fe8d1310fe34165cd8b97074229a2670c7a71fb1323e41888530f6e110421f844308720c9443f8a8b158e2e6c5cb8b2f07421d5c6f487bd0f8620545c88b8922a222e44ec89df0de622944798d2f11fe3044573804b03ba0ed4809830b091a100c840835116fe034c3ae81450e761ce4088825b09ce2742608cd2f14922b1c64787a722b62dfa372c02900b22c6c5868aeb162a1b9433d867f161616c46084ccf85721e2a52ec7c5061a297265ec7ad18d21eac4544c698c8a103441e4c11906217842f284dd09da13a42728b110e9a1ef4608885513fa38244f3872b161e08f48a68f0e982310e421f8b05076e047c08e911713321c1619d91608dcb1b9402c8b1500522c6c5758831197a215c4fe8e0f18d22c143828b11047a1e946678c108e0b0cac50983910e0a333e1c883b7200d32f621f8b0518d30edc3d28c119e1e2c3a014c6e51072220c01442cd84fe09f4166831297a71bb45d54bcd8882110c44a8fd9137e1e8c3e946e580b200a458c887d0dc9297673288548e0b1c141bb46e580b22c645868b170dca28562f68b08931f08f47d442378dc608dc39349098de61d746f1878a8dcb016458b8aeb12122c3c3aa83d50dca285440a46e580b22c545868b1b07aa275c64f898f15a2297433d867f1616391c3728b1120b62c1252ecad1163620c41ea9148931f01644c78b169213016458b8aeb07aa242450ac3911f5a0e94801490980b22c6c4848aea93e722cc2ea4909962e20c458687f30cb22c2c8a2867f102a275c64f890910a5263e2f98b0c92132c543de8b110dd31d746344059801a01645cc86e90e3b1e945c046e996061ba45ce871d07223c3a471c98f0d751c7638e88e1970222663d28b988e3b2dd438e8cb113ea31d43168f930c7e2d5c447c5ab11ed1c7658186e9173a1024192871d16ae0174574888b879e3c3a38ec409064a0d440698c57040e2c0c374871d17391df64c886ba8e3b1d9c26b8d8b0e291ba62048b75074242042f68b8116ae1ba463a89ef1232344c62b820721a91ba65ba83a10bda2d5c7c985ab0ef901660068029173e21f40068b75173a01642fac5ed16ad016602c85f50b5219ec0068b9d16060e845cc8757102a275c5f583250e3a2ba48148de5166117d60068b9d16060e845cc8757102a27646978b9f0b762a3c52683250e3a222c5c0821321020d4c20386e91f822d9c2d490750c5a17d460981590db61b74447488b801a2ba458183a117321d5c40a89d91a5e293c19284d70b52174c06980eb06a6081c38b86ef0de23dfa3f9c4d70ef716a42e7471f815e042202cc00d173a2e6402c85a90cf62c0c1d08757102a275c5f583250e3a2ba48148b311c8e2e2c11e908b06f11c76006801117391ba632c90748d6f135c608908c8c7b084c7f3835280b3003458183a10eae20544ec8d2f064a0164840834f06a22e0410380d309ae174c404871687b30b9c13f40598872003458183a10eae20544ec8d2f20ba27844c889df186a25ac5cf8acb151e29345ba8325080e0f641eb801115d201642fa8b8109ae09d45b386070b3616942d185d301a63a8c1a98b31041210ec21e888d11c6420a2fac96b1a5e084c1a980d30b7e2d9c303859b208116fe2d586590ba109d62d5865911ed016600684030c5a21245cf40118be62dd2006c0590052004443e8b7315ea20c45b78275001a16fc42a87bb16da1ef45b586f30f6e1e945b4878b20ce378a2dfcb4908122abc518832513fa27ec48c8cd7126231d41f083df081618dc32386490f2a1e9444988b116da2da42c7c8dd12161bb4139820706aa036c2e0815d12c201fc2afc1ef21dd0036006867b0abe0e7c1c98adb20522c8a2afc00d0b5216ec2048831064a1e946828b69093e31d44f48cd7193e42c442a8b2320ce38ea24fc3250c5a17ec75b83e101a6448a006c5bb08122abc5188a7310620c9442b89fd13f6246466b893118ea102c1f083df0f561e543d281830c9622b4458805f16da2da445481590bfa231c485895f0dda25840f782a9110a020c3708b6b0eb61c441038c57073e0032136c8b112161024192826c87bb20c448a8cb1193e27d44298c750f86191c3248a5c84eb0044014805910fa10fc59183b716de2dcc3d28f0f16d104a63d28b68821b2f443dd888a80b30044418810d00b204a4578863f18ea27a464f83dd10aa2bf43db87bb04e90f76418843f15da2bf41ee867b0cfe2bcc863903487bb214c6f487b704eb1ef457d8af90de6292a094c059021a04a457e883122562bcc2d58a5b14322a5c192827510ae341c42a867b0d0a1f143dd87bd1cc2312445c8afb15f213cc08188f30de6203c065898903c20cec1238aed06fa2f4c66b892284eb286454b8409064a27f44fd891919ae) (ReplayFast.packedGroup 6 0x1b94357881304ee215c4fe89fb1232344c66b893118ea1eb41ef83e10f561e943ca88f107420e7c1c98b7d171e2b9459686ed03ba04646b68ca501a62d8c1aa8637040e2eb45a948f183060c9420486b11062315c534820704122b0c7a78b8f180222a4376896712061c4415487430106163452e4277887210fc13b839107420e7c5238b2d15ca04641c4838d101a0cec19e85e709ca011213bc441081220c41928c8918fe0d4480a80d304ee27f44fd8d1319ae24c45348c75158618b482c87ab0f2a09b431b8eb716a509de192840919120d440698441087e110c41888531bd21ef47608ac311e229a413b89d90b52335c8344ec18f7a1edc7608f4f1a662e1a773c6b315c93b063e187bd202a0c9463f8441087e1d5c53489d913be335c47f8c7520b21eac3f888ad1fb239fe47980392025399631c863b1fb109de5618aa714d218dc13b48f198ae082480a8ac31cca29a412489d911e20c94204835119ae24c463a9059212532262048831064a2454658892f193e27d44f1885710a637a463a87ad14d21edc3e18b8f0f5629145438ac31e9e1bb47ec81831911399604e80a1158630a63ab8a69192209fa5e6c15902aa0392409c831172a2a0c5208abf074230a45a88e65122a32c464f89f513c6215c7b7885318ea205431b86490c8e1d3c2f88813179939961d0840910620c9462b835100ba034c57181dd1ada2cac21f8f6f04df27f47078d131f5209bc40a4d6d876a40f2614c3a1081242045bd83250b52447c1d08cb113c620543a786e9170928be3a18d1310290cbe37281f1065e28bc5804c1183ba1b32517c87b1cc90cbe0f886e51cfe22045178b9718222dfc1098753065d208644081dd079e1b4427e8820865f2dfc5248ac71516220433d8831064a31f466a8cfd103a2cbc5738391087e35b41a9891b122a34bc6148beb193e42c41bb88971a0e166c2d481b3020a2f441978b549adb034c06f8b550b5235b47304da58b56193c2e84c11906231f46388b2f171210fc1c98ff6945f30444408c7d1dce0e4c1928dd3145e27f448c8f28945f0c944408c7d102220c46e98ee7087e000410188971a0e3b041098753145e1a24794891b122a30a447f8beb214a2fe41bb8bd11b4a220413590a10b3a04141974f299102080c760821306a63694851826a945f3b0410983250d5e28bc48d891511fe2fac8528bf906ee06cc85e4ee78406288c6d24a2f9d8228bc10984031d4d28be6d288450ca628ba760ca371b493ac643d8ff29cff07c43728e7f110220c463e8b2f1ffa40ea751c88118e13a264409097080939fe4408e03040631f46d2883114763ff45114dd391023fca0f8c1f11602374c3724e6594362a646d24de58d321a544624dd394362a644f64da795ee33863c98afa97f300e401e8a771317084c13e48a3814602843fc48979062110435bc7c510a9170e8528213156510164f686ed1bc9080e1018d5484d700cc01b8a2b0cc6175a101c0a70156080c36941f1880a1b9435b8ce103e2291c5628da5173507c633d88310dca0e8453489d913be275c6978c9f0b8607c442a87b70f761ef45c88b890de609ac57381dd0da213b42ca85970bc216c42d988968b870e8453489d91a5e41741928c7f13be23fc695875710621b944c58f351b4e374c10987a7214a0d4c60080df0b86228c4b6804b0db61b7413e803d17f1374e51b8ab51b49369e1d08a6913b21b944c583250cf620c41ea8da70b3a25b436a8d551ba6379601a80370e2d374e4f686e49b4f34844f68d55814e02ac3684d219b4e004c51786530b6236ec31281d702e1262e1d0898b1aaa42024c5c98b1fb62d2a4c5c98b155228ac4f64d05916a22840254ce1972e30465218ac113d91ade20288310dca348435b8a8b158e2e6c68283a10eae27644ef89d711fe327c42b8f6f10a637a421c844308822cbc3db87bd0f862e4445c8bd11712229447986f318222b9c02581dd076a42dc80946b78dca338435b8a47158a27b26ddc6530d1a1b326c5c325080e435a5fcc325202a3cd41a98bf911511ade418832507421d5c53489d913be275c6958d2f11fe327c63f88571ede214c6f484390f6e1ef43e18d8b0d6e36ec6e98213214a0d4c2e180db215220c419791509ba72b742708b25101a40626ddcd3314762ae44f646b787422b5c35b8b1f03ba2d2c1da908108061242670c6e519c220c41928dd310a627f448c8fd71b762d4a6e9c39f064a1edc3dd87bd1fae2e3c5c38b530de6242406f8b7d1eb6084c1a9891b11fe13b43a082330fe209e2670c39f10620c943ab8a6913b2277c4eb8d2f11fe327c42b88531bd21edc3de87c31b1633846e985f11695374e35b8dbb9aaa0172670c39f1b8a0c9463f9015042642941a980df14d633826c5c6631fc61ba47ed8fd5210134fe3758fde9a4320c45ca8b970742348442b89fd1c1e344c40a87430e9e1d545c28b7b0dd634fc57181dd09da1cf41198fa9165642b46ee8e070b6a16cc0204d3f8be2262c5a84d2194862b0421c843f1656348457181dd076a12442178caf1d9e165c3694d338dd6456a690cfe50be22d42647c1dd1c0d10163728405191d262e33187f28d6f2d3c4848b4c880b19ec418887f17362e5c68283a113b2277c4eb8d2f17d6327c0f888550f6e1eec3de8b9117121bcc1358ae709da1d042f482330232)) (q (ReplayFast.packedGroup 6 0x214c4fe89191a260d3c40a8207225902d63d587c30fda3f6440a8c3b20b1000619786e5021a02d413b812b00020e4c186426d881220c41928cd7126231d43d685fb07c21eac0c1864a80030bc41368001081220c419284a5093e09b400085ff122a15b22ffcc750c9220c43d686471162242c20487950c6e0c944978c9f1b2e0f7c44b8007055115b61368c8918e91296418808100fa020c34390de84db0004178826c80032044192800106da24d2178c7a510622acc1788ea3156d0bc63a687bd13b6228a136c40910620c94357826d05e2127e4f789e91232383c4978c9f18ae40541ef83e1112e215410481af0f760aa4485808500760ddc48d42f1881220c463a91250bf6127c535426d90621a1c683810b224904ae05a827705e21294220843f10621e9449a891b025615b44f789e9123224bc79a90150f561e547ec868704d915b621f867b18ea18b431b87951102304444086cd03ae22042b68c7d164a2ca465285b10dda36bc40742f185e2129621f830d873e1292178c0b5087e09dc2048325126a246c095830d05e227bc48c835101a636942b6868722a21acc252c51b094915b61378b2085e310fc186812b123624d433d86af18ea1eb431687ab05da05ec178451b910233f2252c88121990c361378b1e85e33adc6248e610182208407d42ed8c961a1c7ec4277816a0bc455f8a4115060c3413b840910620c9425289ef13d224644978c9f18ae0d4480a83df07c22154683820901b606bc17688b9010a22344858982894b1024418832518ea191c3248c87116230044db84a50f66298448a892f193e0f7c1f088551a0e06bc1768bd0894b20c419284a51232421c1a880db11cd1296418893313fa1dca186c27716a22afc5208a83081220c419286af061a27bc4f48919125e327c62b8351202a0f7c1f088551a0e082406980b1035e0bb445c8085111a36944858b61055217fc83b430d96a22afc5208409106231d424f9124816b1024418832511e202d442b89fd13f627fc48c8cd71262398c3588c750f5a0f7c1f087ab0f4a1e540c1851b094a0c3228dc83100ea01dc03c812b156622047fe8c7120550c3648c83250812315c10481830d621abc4588c011216259c15480830f8a0c3466a87430a2f16343fc40b591e21e9405a84a5873e20c44409052816b110421f8443081220c4192891b126a04ac05a89ef13d224644978947193e315c1a8901510a637a410487c317a2241415483e302fe02c46009093111218e48088516825709bc54f40b5906210243ca87ab18ea1eb421f89351236110419287f11fb2224c45688b10f862324479890b10a627f44fd89ff11fa24644988c5706a209b410480b50c6e223407285a30a36258425286e10ada09243fa87f7025609fa49ac26f1441246e1378a628fe3110421f844310620c9482c81831236245447f892f193e0f8c42987bd0f861fc43f689350552242c4838e7f010924d610481e904f123c62048831064a1abc5418a41157e0bc442b89fd13f6335c4988c7508160f7c1f088f104ef0e4c13b48f18306152445889b7115a2464204832514c2315c1a887b3041202c43bb888d1c56421c32542f1887e09de595826f910231f2086c32f0dca09dc1378a5d158a19ec0868391073e0e4c5728b2d1af2409c08c845708aa16d42d985e9139213a400d410d91e209bc52e8ac3150e29142048831064a0bc434386890bf627bc4f48919125e327c62b901507be225c42a8209021917ee3448687081220c41928c750f5a17ec31c863b07c2300449a8bd11406225a178c26f14ba2b0c5438a4508120c945b182f113de27a448c8d9706a22d4c0698da485e309bc52e8ac3150e29142048831064a1abc63a91250f5619246cb891506a201740698ae503ba3b040d781b307c224cc6b68e0f05e13b062048831064a437c8738f7b112d365e2048831064a24bc64f83e1112e341c0d790dc91e309bc52e867b087210fc59688f107220e7c6bc8ae493eb1e545c748f184de29745618a87148a10241928f4f11e22454658892f13ea31d43d687ab0f2a365c5b186871cc9365e316843f165a11045618a47148a19ec4188d970c9222a448185b1194a17843118625023a12c40a6804307c607841544d97911e2d4a478ca5d087e2cb45618a870cf61024192835101a6365c343915111e22b0c52290291dcd365e192835101a610fc5968b631b4a23c65a9805d11e129762048831064a0e843ab8a6913b2277c4eb8cd71a5e24c47318c9f18ea1eb4358834f112e41643d58795041229741ef88550f7a365a52ed059064a1024358883110a2228c454826d120617ec864477387be1dcc42a426f972a0e8455f8a411506102441883250d5e29741378915196224bc64f89f507be0f8442a8c7505da06bc2fd90df224909be5ca8a5d074210248408b7b157e2a0c192835101a644d45a8805d15c609bc4098b2a84df0e842048325069e09bc20483a1064a0d4406d805d106221546838ec118ea27bc70790ba9d830e84644c32508122eb62e2835094bb0e84204908116f6290c33d843f1656297465889e3102a1d0c3a78b850dd613b42f485e10e7a377408e85b30089297621f8b2b07421024192835101a629745a8805d10262b8a52ec3a1064a10241a880d3210244d45bd48f195ca204e0ee8d6c84ef0cbc2048831064a) (ReplayFast.packedGroup 6 0x4c01a87190e861e544e88843083a10b44348a27133210e4238846f052a262411e83930e4e30dc7d4501587860d9a807c017002a004c195900f08a625fa809ca3f002e0054009802510e61e544e8501181321f6c7ceca3f002e00540098f9ca01f0dfc00b801500260cac191897f143e402e20b83f8a013166c2f04fef8f721b7c664437f86fe3fba773c2fb063d3136418844318990dfe0098017002a3b9c4e9803106fe323c50b4f5590fe210a773cf551dce21fc7f74ee786da3d547738842a00f0fac15f50058d4225ea7aac017002a004c7aa4ffb8d2221a21bfc017002a004c1bf89c9101a00dc01985f11ff5400e128845507193d564e88017002a004c012880b006e00d47aa4fef9fde28ca7fec4451e4621527f7c017002a004c7f74ffb8ba627527fbc2bb0f153fd600b8015002618b431f8eab13a93fbe1bf89c9101a3f962f68ec09fc707240e183fc9fb717c44cb4ec19d7a275253ac45b10cd0dfe7ed837f1d36293a1bfc37f143e0ccc5138013002a005c7ed8a75085a274441584031d8228ac7d78a330c7e20f44f4892f193e01ac03386790662288c4068f6f1db219ec33f814d0c4a25ea7edc37f0786287a1bfc017002a004c1bf89d110fa3f6a7efc6db0dba22127edc013002a005c1bf89d1103a210c1db8ee686ff005c00a801306fe1d9c7b94fd7802e00540098f7a9437203434b8a1a9d87219c62ac6ab0d52116c04c4587806600c42c3437f86de202c7618a371d8228ac01b8031002e0054009850f0a26206440f84dd09da26541bf80df079e285a1bfc6d71d8228ac190880d002e005400983cd1312084c3a4835318aa24644e989ef06720dfc51385e518ea1b0c31f8a329fab1e944e84faf910234c27ceca371efb1e4c012464d8a1e19342894e9d88a63a727bdc7a500492fce26084bf17e53dce01287a5146d3d563d28f478e2e28da796c8e913d13ca62bc86289dcf0054009842d083a0d0a760c80d1d7939fe1e48e2b81ee0d926f1c433086a01ca628c843108210cc21a8c5098f7210c4208711033e31ea6d0cb750bde2d5a6cbc213160535e61fd82db080135b60db86ca99eb203c062833f008d3226401834e990f118c1fc4c3b980e20dc59b4bfd980e2cda5e6cab1003600644e64bad8dba0c9c4b64a6587620e1a52ec03f180223aa50dcda10bc1280e5f588e906ee0dd43708105020e2f5a4edc3c1117d26de35487df10d9260e43b8cfc926b21e4798491b837e0482478c6f50dee26ba475c56711bf06d45e8482186ee0bbc1bc47f781aa0ca41a847f18ba2174c0cf8cf48fdb1dac027850e8f671b7c5fe47738eaa2052359c4d30ef51ac600d801d008517fe0ee814a8bf71a1c675458f864a10242b6d0ed06a1129601980370bad127e343885287bb17c456e432f8b3a181a186c0c101f507be4ec8814821b1edc3a18e86816b1b94197800115fa02d4418810d03de2bfc18688550f6e1eec3de8afb15f21bcc3d28af70f161d6c6f1430d94322a5c204832513fa27ec48c8cd7126231d43d683df07c218dc32386490f4a1e5444988b115ee163c57d41ef821a296c54b840910620c940f7830d13de27a448c8d13125e327c1ef83e1112e215468381af0f762f44475890507ba0b1c7d683a306aa2b3c0698812861b19ec52d8a19152e10241928c750f5a17ec323864915e630041868919175a3eb41d190c7159d0c36418893313fa0f8444b8d07035e2f42136cc3b06a107be0868a19152e1024418832510ae27f44fd89191a26335c4988c750f5a0f7c31b86470c922bcc45888ef07ba3eb41d182f1159d043652d8a19152e102441883250d5e2bc40868aff03de09b44fd889710aa341c3db87bb0f7a2bec57c830d13de27a448c892f07be0f840d7808512160b1c62b839111022072163c1e5058e0aa2186c6f314b6286454b85fb0f4a2bcc57b85ab14c907be50c8a97081220c4192885713fa27ec48c8cd7126231d43d683df07c2060c3d587a50c96224c45885fd119223bc4b081ef042a315c1aa812d179904365788a5b14322a5c2048831064a1abc0868857112e341c33d826d13b20c344f789e9123224bc1ef83e1035e22e447683dd1f5a0e8c8148ace87bb2ed41a781e5058e0852186ca5b14322a5c2fd87a515e6223c57b410d88120c944fe89fb1232335c4988c750f5a0f7c1f087ab0f4a060c44988b10c96232447785fd12c207bc10a834f06aa0e8c5e640b5887e2bb41378aff016a19ec21f8aed08722bf40868391074635e456742ed8ea22bda086c67b087e2bb421c8409064a043417689ef12320d4406f9157159d0bb633d843f15da31d431b8af3218e04ae2f88ace821b10241928af1021a2bc452d8a19152e1abc63a87ad0f561e941768af70c76223c57940b595fe10fc576843915fa20c405a839107462b3c095830d13d2327c42987bd11be2be2186cacf087e2bb463a863715e60bc634690c683cf079c10a412b95fa20c4578812b13d2327c42987bd15f21ba413bc30f15f904ae5788aff15fa02d41d18acf072210fc5768439143631d431685a9191902d621f8aed14b6286454b8409064a02d457883dd06a2034c06f8813159d02d62048325016a04364f789191a260d3c40a8bbf176a081c3a18af9226e2bda05aca5b14322a5c2048831064a31d43d687a50f2a2bdc57d86ed016a))) (q (q (ReplayFast.packedGroup 6 0x6a442b4a23870a17aa50fc3b5006f046467f4035806e00d438c826b0ece291a508c30304c126964d287f894130ed44bdc1dd091909ae013826b145617c450b83b50b0d24ee0eb86ca92731164433432d865a16844b648a78b621892422c42306d11c5641389ce8bff18dc414883c893718fc63a44718576100220ac8ed04290dfe2b38724824b0aec232840080b3083c45340338f763a32018c8571a0e42f2013c017002a004c02c8027148e00c478389d08063009c5238017002600547b98037006a126a013c05906fe00cc01a8027143e105c1b44027944611c45278059002e005400980311312009c51b8037006a049451d86eb0e2d04961cb8415102a277c61a8037002e00540098035047a37440924415806e00d43a1874f1b35009e1ea8fd704261d541cb8323102a27646978353069e0624508802705aa105449d88b10f4e290a252c44706ee06cc42b447f8162056a0f8c447020e0dda018c031006e005c00a8013006a00943d28a370f2a049684689ae80cf1dac38c403180b2005c00a801313a200c44cb8013002a005c4e8841d00ce17cc51940998b561752035c67f105e215c3038439029a0fea033c013002a005c4e8887f00cd01a620a88931271019e42286631e8d00c65118397002e005400980250062367440a4031879600cc018814713ae2fac1e585ff1466016420e8a23072e0c8c1bf806900ce00c400a8013006a040c1bb8379087208cc1fd83f9052a06fc17a8173058202642d8869f0a6a188c32c8ff480b311c4513805900d6049450b8a4f002e005400989c913a240844cc840b0bda28cc0ee80330062052c1e581f08817005400980170815049600b8015002627244e881250be63daa092c013002a005c2f889c880d7004c00a801700b227442388a4f144601ac51981250bde102e4ea826b8b523af2092c013002a005c02c89d110fa4282035ca27106210fc195806b002a004c00b90211332315443e812512da248c1bb8375020608cc40e83cd1312316411e8994824b0054009801710fa04944d78e89146e1b5c7018a3a824b1b6436f8a3718e228ea035c26b10fa005c00a80130b3a25ec3468d2080b3289c2388a2300b2049450f806b1f3a291a035ca2308e2049450f8a4f186e20e41bf80370066005c00a8013006a01ac4eb88150e860d9c20583bf1012262438a8755146d102e1bf8033002e0054009803506ce3af41e08fdb145501ae418843f0656327c5f58f6f06ee19ec08185e506fe019c019806b006a36ac1b38369183a11fc3664125949e20c421f832b14222824013840918aa04941a889151232327c5f5892f13de3c4c7b78d0706ee3c8c1f0840b18ea06cc45a8549030622a2092c409106210fc1958a111412129463a8db313de27a47078c9f125e0ddc68383e1015e04940d58fbe894b005c00a80130c5a171425289d48bff00cc01885fe98ab00cc0188391072a17fc50b405988e2293c5138831144610fc00b8015002628cc62a8999225601644bd85b11d82291c1e684b71ee531561bf8033002e005400980351f3a0d9c51fc9c9078217cc4cb4471947e31542384a8586ce11bc1b444718026005400b8ec313a228fc2388a2306fe019c7f289c9186e401443c8c1d004a26646ce881513b2335c755897f201e25ec7ca8a85105237cc1fd500f8d4228fa802c47110cd3fd62f68a2a9fcb21dc4334ec388e228fc4398ec2947f11c451f8a229fab1e540124f478be228aa51fca3f10c93b0600b801500263f9251fc0150026005c51f899910ee27240128c371b3a20544ec89d719ae34bc4988beb1d8221b2755ca33002e005400985ed18ea27543168a850b563aaa760c017002a004c43989d110f228cc1918a110062009c01a843908a611e423d837506ee289c1198409105631d4634829507c2190c31989890356439a51fc37f006600d41b38369183a11bc435447188e228fc50f845d0d5630744344413912624e42094c1d86fe00cc01a836709020da251fca23002e005400984711d823f544e4845d012a00dc035803506460e5c49a86ab146621a443989d1004a166460e881513b2275c66b8a3f1fea25ec41488e90f4a1b547a34ff586fe005c00a80130b623fd463a897f02da40143154ff58b623fd260ec03700621d0c3a58c1d147536763a18037006a1d443a58d9c9b37366c51d50058f0a100265ec82b19793f5622e88771d653e761bf8033006a4052760c4710d56166c22e8093012a0dfc00b8015002621a443989d1004a3e743f38ec11ac628da7cec7d5147f1e5451f4ec1802e005400988731fa911c63db8a2308e20c0422d87dd0fc23e748078017002600544ca8025144628fc36f900513921d2c61b8ec120121374808c725186a277c5df4ec18b36005c00a80131d8140162cd8017002a004c43b88691d834014760500f947e404c808900f002e004c00a8995004a00dc01a87190e8640bc3a186df186e40ce40a903191d2275a817ca4719c63fbc4c44f9d88e21f747ce501186fe005c00a8013104e20d44e8902f12fd401600b8015002616748024cf7847a0e6c67b8a6888e3288c00a80990b021f7c3ed82672022005c00a8013004a265451f87b7202611c2817c453204b10741fc502186fe00cc01a901b885a0da27b5c26b146530de1bf8391072e3dac50f44718dbe00dc0188017002a) (ReplayFast.packedGroup 6 0x182739c6d70e4d396e2d58fca94cb0cc45324e5383e608b270bc3391e2137e605480a5053e07cc14e4061810e01846fc801f057a05c26fcc08900c625140b782be9aab2b14032906a81571f143fc40659582019455480ab0b5223dc55a8e5b1ce52a76069835101ee2a7231cc63b0c723002492c2bf04071fac3c540ab80ca2aa4327892480cb428472d8ac9211e2b3441280650156029c0528089010e022c1018881158a2b0425c86cb1aaa323c33d8fcb1bf22a8431b859d208a385c4b78c9f10a6394c3db87bd156a34cc55c5045904a294c04d8089010e283c04583910782205488b89d913ae0c8c66b896b193e2fac252883d0f5a181442990770822411270bc0ab014e02940a5814901a6177c70b85c8a143396c56487ab15814276324883ca133029c05280612127052c0a480c101fd3ef61c48fbd0719423e05580a709721a5c365508b8eb6206a844c5b7101d41ee3e284451e2538861d98eda985b16e46164e0584420da26fec7d11e25019672d8ac9096a02ac05380a50112022c03284b91bfa2b1410186cb10ea1a345608e53156a38843b387eb0a26132c29c87951c09394e7298e5b90fe080a71ec5370c452ef63af8bbc9aab02ac053868d0d9531862ed880e896b12d455a80651aaa41f425c8c611cb62ac434b8acd1c7a2b026dfc36701823b1a630cc61158a355455480a7097202ac6df506b8bda2ac272dcc61158a355472d4dbf8bda41aa6dec42d1091355625c88091aaa12bc2e88dbd0df625140608dbf18c937061c78289071136fe25a8ab5011602240438809097217446aa84af1b7a1bec4a280f1222e1b546308ac50de62ae43a384bd01d62a541d1881513b234ac38382131532018c11880a9014a137427c8ec904660a626decabd096a37026aac4b91012173a25ad08913fa422c56084b5156231846228ac4896b12e43768abd1b7e2b246aa8871159a12d46f44d558972355483d8dbca11742244fe870918c22b146df8ac9101202ac05384b90b9e210455485ed15822ac436588711b7b19ec6de8acca1131bac55c86ed157a1b5405580a51c1242243a187092116142a844ce090dd62ae43768abd0daa02ac05290890a22422e26e87250f722b02844c6eb15723184562874b158142160b783fe9c7f202c1d983889b7f38fc6df8abc9c7f1bb471f4c45988a396a630cc611581420606085e69c7b12d471e8c3513fe36f283ec4af09b538f605580a50a26142c39884dd13ce2ae26dece3d1bd2214c55e883121022a9225ac8090156029c04480870116019433d86cb156217842f2867f1b7a12d47e5853b0c4a1bec064894498c3318455a907d0f4a21f456450818df61be44a2880b10120224043808b10a6216441784391f9605bc73386289b7b20246de4c6195821bb455e908118c1420e0b78628a10321f483ec4b920fa1bb455e8ac11082318283ec4b91c7e2104564507b8d2e355283bc4450f8a216283ac3ef109141be21c8856a0d71b2c558506981ee1742833c70710060d4a82ec4cf0f1215fc25d5057889a41540c78be2a0ab0eac1b2505388462fd2827cb1d168a3a5c59e504d871628441c45047804203f2821c33306c6410620f842100e540fe23287dd10d940f617386b6a07720f43d5840d115140de1e383c900a140d64b18a00a05f1bc438b50218f4a2c9280ac5b90b6e274a6ffc5a31bfd404e4208ecf201f10944215007854a1dfa802c2530e753fde594879516553fd622e88689fcb21cc53ac7e114e93f6e550801b003200744e94fd78dde1bc44e94f9f866a0cdc5194f9d8a5a1e3a6b8c43f17be0dd43db8d709e5316ac7948db4932f2a5400d801d0032265a7cac7b9162531461b380c71d8d004e0098c509bc7004c6f14de580263792358c0130d6133760098cdc98f7004c63d47f180261fc267ac01319e932360098c8c9eff004c84e48c5802623127b9c0132155355e0098d56811f004c047408d80260232021c013008529f60098a7c8123004c0484045802601127b5c0131efd011e009804694e3004c5384f4780263e7a768c0131da13b3e0098ece9d8f004c7634d9980263662657c013195d305e0098c1680e7004c0394ee5833e064c1fe4ed38a9a14e275ec2db200d3aae0c881709467004c5194a3f802628fc62d887310fa272443f89cd085a023402180470122212475e86ad1d563b0e40485ea9d5727344e48ec306ca203c2e58eaa9d87004c0218047101a17aa718c19d1c6219c2760c2d9057d28de0098a369d7b1964755c5ed13a928fe62d887f139a21f451f4cdf832a124a60ec19903bd237e1cb83231da620522aec55d11bd28de3db87bd14e22652519c80d1efd285e379874093db004c4f6424783d2091a2c3c23b05d21c9a205c3b3089a337a135c20d064e0d4a01ac459004f0ecc1c64017823e0e2200ac4591269004e00b80150026009c13589c8804f102c01380351465009e01385ef142e0ef42c340359d5600d451b8017002a004c40e887b18393aae1db802685470a8c62b4e898de61f647fb4df38faa219a6d5c87b1031367634488569b37047c1c740dd882203741ab4d219a4209826b0c87f1ac134861828ee498ab220c2484c378f8e3a3260ecfd713a1293e23188668b0f161c0134a4790fa206a521c6e10dc6223251dc623145716043c44a278fb61a9443641a9834e)) (q (ReplayFast.packedGroup 6 0x1d2436b82130e0e266c4d18c5317d624046588e730e520dd41bc858704f20d3c1a9856903620b3c0c488b5126d4566405873d1eba455e182825ea2ab00a4330866500e5454e42c8e0b1ce5453632b8628a293451c2dc85b713a220944dd5147a28a2e7c4148b66a28b20944178b64a2872e5c4128b98a2831e3c3c48301057d44fe2f78ad4a2771e2489d878c878f0f1c40e513b8df60bfc15f51399bc6210a89bc02910fa3662898c0291dd231ea29ec097057614f2897c577096214e2896c0230a660b02895c0290a5e01cc32a81610c4931be3b28c6ea24b04741c7512384363e3288fc341067e266288ec7e110d941760df905ca22713a42f051118d2a44362748e60a217442c58a45bd8b7a1c1a885d0e7161d44261ce8b04a20f1e4c587510583ba1b42881c795162543fe48188a888ff182c30281af08fd43f608d808ca1f7071406850f993f62f7a87bc43f06560df287ac10f011943be1288da8a1db05fc89450eb849e0a6a42dc96d13f6216a873c7a5163136e617083f88acb327c4a3885710a6181417985651b714386583832b1609437e2a7853aa1af2ce41098aeea16b18ac311819302e142660368678a12f2cfc3d28b38a0bb03240b8502b805221a46c68864a04700a400c86b0a0071b5c8014f95962a3e5458850038e4a1d243a28afc9dc73b8c5a4863716b13fbe08980ff02953fb67e1862b0c46064c2a986789f8715bc2a585989f1736dc315862303263dd62aa86789edf045c2f24f4784a20e1a76cc2ff0f153b062348e689d7b1aa4750c7db10c939a63ee88669c3f0c1c3f34e158052006c00e801913a137e628785110aa2136a6eac7891ea136360e28c409ae3013c14f4d39860a018267bc11f0bc932362f78ad280c300a4030408b81162dfa643c0290d563e8c00d80191fb60114021838e98d30cac6b840b5868a02d2566c74d1fdd0006134800095232134566400d868a0032292c6f90a491f9619e8a908fc700a40c780728ce71f8c04b87e48cdf19bc0378672816b09a405a4001909a0002622c74f19ed2b361a280b4959320ac895400d909a00323cfc5ef0f3d2b164168fec958320c47ba45258a4a417255eca3920552ae64158c68956b16a46464721906e1c82558c83320452aa62c08f84954b1b7c6ea4aa190123d1a2aec0a30ab917ee41785fa91d700fc4754a998dee3e2a54ac8311edd294e4188ed8941f1bec75049458faa285a48dc3b32005157e19c8c8685970b2c2af48f185fa42d2462c2011d79211e0fa8ec08973032448d44b58de623c20a1cb830f2a2e12054c50f0ae2144a053c7a517090296014801b003200744ca409b8f4a2bf2045cfc3172102266c680658052006400e801b14e1018e0148d3880c3006c462402980c62ad40148ac51cd22aa40328ab11c3e0182043c41d108d018601490df158900a60318ab500522a643b58060805300a4030c063156a01946228ab08053022c0448087152a445c1d082691022018c55a80650eba2b0455c8a6913ae327c04d8acd0fd600a43de8aa500c22b2420e909680c312d43ca8825157a12e4429878b0f12018415e8944813742640318ab51582022c0448087152a445c1d0875d157229a44eb8beb13b234bc13488110152029c0528e1515420f4c11e832306f20dd4081843901362b2443984930806050a04dc063156a2b040458089010e2a5488b83a10eba2ae40328ab114d2275c5f590991c2a2a84191823d06f20dd40d8884d13be30d44ec8d2f19ae1d0c529809b141e1eb46fc87ab128233dc39587fb0dc23c9c02f8c0112ae24fc26f8083089538561da8e149bf3022c0448087152a445c1928063156a0194558840918ea17b41a8862d1bf22aa406984d70ba9426684c8e1580ca38545585099952a435c84c50df80c63c3c55a50dd86560de286dc3ab08b20e1a86bc4b900c61fcc55a4e75887e3ea254ac063156a01945588e75158a39a455485ef152a0f247874e7580ca2ac42f98e749d8f007c1108ec6a1ab100c46f50d1867e203a866c8771a61432e2d4880e81ab03541a940aba07a02aa864c33102320ebc1c550c382320ed47de50c1803e03ea680c6831a0142ee0108170a16f037c1ca8350a1671da41e850b18d0633aa855c0f7078a0d9a854c3bf06c50f461e8881ea14f0ce46b14cb9846632e273ace751529428e0fa822c82870d440698142a1432284025827e98cf319c285509789722122847c1191aa539d60328ab10bda12e45548e5b81ee3ada64bc5b1192d394612683869c87007c07f4df980ca2ac40448087011618fc3198e5b155137662298866928b16d42d989449aab008c26d4d1586460de2031ce51158a019455880631c292a7620e88488c7b1f4478982ef1ce5018e03189d717d62764697808b0112021c68a91171ca22b140328ab1014e02942f684b9155216a47038e7515420c8c54e83cb0c7a2a6254ec0a9014e02940a4814b02062a74721837680c7022c04480871a2a445c7288ac500ca2ac42f98a9500c617b440a8e751551018e68a8e51158a1bfc03187430eaa2a641e58df91bb134567288ac51aaa2aa40328ab1014e02942f98d149aab39446aa5077804203ea835cc7d19fa048270fc3cf1c3d39467288ac910fa425a822ce2d10a901860328ab10112021c045867b0cfe3f2c03086249bf337e411840618a6e) (ReplayFast.packedGroup 6 0x280c474844520fd3dee7bd8992a4d707140df8400a4d3196c75b5267971218dc5ae52658e8e39cc64ecc9d1029498e2f68b74a4c317b43468b749c7b16dc71e525f887610f45e847c984761f24393525d8d321a548fcc01b23f1496e2a885550da5496618d8455092921161998844a4af16ac7948ead0c51495603991ab236d43ae10c90eaa4a70acc3c752518a9e283a927c555235549363ea886ca497203c19a8337008d49264058366a48f16d408d85eaa48b089c3af8710a48748ec07b85d10aaa3b446f1924184460daa91fc117204548f63c98b2aa47703dc899523996561e9459752378dd61d7c39d4fd182aa3f4291acb290f262c9239fc4ed0e7d477e35591dea42b391c63c86ab0d52408a908c11301a1477e3548060a31f1bac8c751dd867a0cec5194fa3967a1e5459f46b18e6e1aac35486b110c221747618c8710160192761c6ab0d523b0c12e8fa310160cec90b87409f4709741c792110bbe2a62761c33d0032097489246b18e6e1aa435586b1023a0cf400c846922c51ac639b86a90d563b0c433846923ba1ac455080649d871cdc35486ab0fc2218c7d18c8723ba28ca39bc7371d8648d239bc01f23e61cdc234846b23bd1cde8f9833d10da1cdc8924ec39d8621b488e92151dae485c2f591c1101a01141c74ec388d211ac42f91dd23be3b0c04886f524360e143a04ec38d623b0a91ac86910ca11ac90a9233988217a2918c33b011948be08c85e91e6221942358c40a45b1eac55e522b82320ed41c6522984a20e3a913c46908d60072912c5d31aa203ea911c11920520ee47d1922184a20e325f0c76509ce2f8290fc6bf0b9d487618d8294a437007427791c0a4332d6c8168b5ea42f13cc0235215823e4712909cf7d135d48466cd838f224a47148e692050085366e2358d9aa41f34e439e4bbd8dd62ef2906c11f08ae0e3a8f6c4f508ae11548f6520b8f2a2e7a904cb81240f1e945cf520589e61d02901c44d07f54806657884aa3ff31e408e91cca3fb363471051fb9c8e15cc7af51f5a3ea2e628fcc019003a26ea8fbc58103920c1c00d51f5a3e22e4a8f9c11d0b6a17aa8f8c793170147be22b806306620eac22a9023071547b600d91dea3d747343a051e98fb21f5c81151e791da22b28f2c79515f5478e355811f08d6024c76b8737238217ac2da808ca3c30cc41d68eda9fab3f544d751df89e613d400c8046a3bb096c37b801b0fbe2f228bac331075a46d2761d17500ca1cc47614f7f84ba3dfc2f551db8eae2be28ecd02308d234e443651d78f4a2e228eac7db10d9474e19883ad1e8d474603991cf89b2173a8e6c6f70dea010a8e5c2dd063d1cfe3b2873ea39345542e851c784420d9a8e2c7df0fc2408a8e1c2290e2d47067d185b30bd546fe231886ca2571a4c89551bd879607740a24d3b9a761aea8ddc2f7063d46e61da8cfea36f03cc1b251b584aa0e2a141c8150bda0e445b4828315ee0e6c59291b38662432408c90171d8a35dc03142838722013c6c981dd022e3d24079828306360c74811807309d21a542ca850b0aaa1b2a141c04f1b26044c0ee8f4901e646cc6478b250206213414a82330506123420b90f7167146ce111821900e6264c2cb84e5098e142a141c04f1b26045c6478063060613a42ca846d0a220a0c4ed51b1902a17b41cb83a316d22c948d7c2f115b946b631b860aa35710ac2148072a35303d403951a5a34a18928d3c5ab1b6a469631181670a5e01ca8d1c8090f1146862128f369b5321c47984c47906a20cc59a403584aa116401a8da9022a202c5f08c471a91467e0ea846b022a072a73ec7c71cfa37428cec87d19b9399610c83628c73088438b449f906e27644eb8cd7193e225c31c8e650f86127a732c4430f5a20dc73288b5207518e64eb8c9f112e276466b87ad106e215c6838689116a2f4431c903aa337014428542b98572006a8ccc86510ce072434d845b0035465e7688848a32b212423a8840a0631b7c81851898fc2219a2e5c5cb086610d48c445cb901a0da42e58848a3270ffc0e08172a323106c20c8072a31f1d74044518d884e1094039518b8a32300a8c4c8091aad461e404878aa30b11341c3518382e601cc0e0842523030ac41fc4c958bf22a3464a517f90122f728bec0eb0ba140de81b8af70e9e2dda81bc7470eaa2be2014c029206d410e0149042a02700a480940138052004a6f1c0291bc537960148de48d6300a43584cdd80523372202c0290809286e0148a1a98f700a463d47f180521fc27bfc0291efd3dce0148f729aaf00a46ab401b8052006a00cc02900310076014801c9f4700a47d14ed180523b42767c0291d9d36660148d9893db00a44f64caf805232ba60bc029182d311e0148c4680a300a40284c4180523102039c02900e545ee16a8412a2f3167c2d08bd6a2ef21cc67351758052018400c801d0036011c39f516f8d7e19ba8b6c0290cb6195c039516b86ce08640215031a0622efa0a7c8ad029e22e2118c2e1046145a61dc9016a2cb1bbc37889c8a27300a489c510f80520074887516390ce34e41c75161964608f45b5515d8b6a0482820c02920813d5e07983c11ead446e014801d22353636014838b0e7a363439d515b8f2a2e0a79dc57b196316c43158c970c46314e0c9905c93472c8c2f68b2c926f0304090458783923cea167c393047a)))) (q (q (q (ReplayFast.packedGroup 6 0x17a296dc713019a0e0c6db92db21064c7c9aa935710c6160400e89d501224d64887868d0bda2f329acc7610fd54d5e3c4878d10120fd43145355860e2f2c047531f8c46189c40483f50f1d4c6e4fd8f128e27033438987091db20e0c98d81c926854c6e06687130e123b641c18e3d09f229e44e380430bd1271e2dc89c7003129e60e0808d0b721892389c383019a1c4c978908114f20e0c066871325e24c7a840c5ab2636189253cc383019a1c4c2d583071796023c27c90808e2736dc96d83e90e264c343118aa90b0241f4038913a8e2736dc53c801d0c52136c404807122810fa61838fa72275033638980cd0e120fa42d5925707e6203a1f4c7130ece0fa29a9d30326a3382c61b5331803a3f5470a43e987061c4c38680cd07d24cc42d893390d1a1a7c00e8019139227542f689cca67330b4993862287d3025c17f82f925f23ab48418629011e0fa40b384cf2671465600c8579210716e484140cda32a1c4c26b80cca103420475b534b973a4c8c40a40cd8e261d9c066534997222cbc5c48e9716014ca641e863f181949fe9948b9e9f074ab499f4a859f06275c64f8857269d03360669349070610e49a5867b150a1a347c1874324fe4d3c42b89fd1a264bf497b8815072e3fda9a7d32b173d2a161c18713019a4d24998846d25f21c3427c84cb1ed6179c19b80c115094d361b592ff0c514d2e998846d25f24aba827cb3b209e2bba9a4d33107064d1495853478fd201929a2c455268716c4984534188fa1b2299ad33516854cfe5a08b9d15222c5a066c71307061c242d880cca67b2dbc5b58b6d16464c0c57a533ba3560da2066c6a101994ce61718072a66f2d0c5cf933595222c62999cfd513a14cc604a8ead25b54cbe8818a911f454cb63728b44a6572e4c994c795173132066408a24917b2d5c57485f11739033640786250c46033499347138e2622f41c1925702de0fcc2d5880f095e3daa993cead09560242992c33106cd435e86b8b06a6472cc41cb8b1aa6430eac52a531f8b564c2298ec5e51cc2408c08e84ef008d4c6e97f85d0a5cf2e443e38b88917b1c4c92b81c125fe22f2389c7131b6e49e41c1931b0b6e4b9a98dcdb7263316c498bc62902de3daa98ac01900494c4e2dc93119ef627427becf7d13253e6e7cd89d0a60708f43d9471387064c0c389530f8662363a972cb3d16721e4c59f47139b6e4b6c9728a79261a1c4a972cdb725c94c362db85b9012129e600e801914f2136a985c69f00394c2634f9307803a00647b553039b6e0e0c97c862924f213e498153058322417241ac835106220b459e4835968a20d45c953038bce4174980c19110914bfe06192cca3d7179c06491ea9f073e0c5a1883517214bf64fa8b9aa5f7032425c92cd02954be62db85b9011d44fe89f8b36a5ef2d542f68b72a5bb4b745a552b985062d2a940c21d05c50e0e940838325724bc497552f5867e4a32979c9fd1a264ab2940d2b907064bc4940801aa5e307240e08db4a5ab17cc5745281a5021bec76c528181260e0c2d5801f25aa495a1c1d2b907064a04378870d25da4bc400d816d0392189c75682bd0f161d743f552f1867e0c0c977c2b704094bb6232846700354a061c192b91b6e4a040e492eb889e006a953ceaf13b2275c6958c9f0e0e4a9c42c52e790920fa431452df972a162c5be499b97022e4c5ce86d913354a4e7058e96a3ef4a4c5c24827904e4b7a1c1c023003e47dc404870909b636dc03783830c4547de95c84f90e864b9c386875d0ed61d9c8fb8ead1db2006c0e48ed9003607142f452e99eca20c45a152e1959e3ec456952d98be22b5276cc3071db147de21c92d925d219ec0e491f70036018c3c482ff040a20341908335067618a40c888490d424b84975885713fa344c9568aff1682000458b52eb96062e7458d83a116062e2c5ce8fb116614ba631381610036018c17f8205101a188a973c02309b636dc96d806f003e05c4972c5b10c514b8e4708b9ea5c33d9496fd2ab173d4b762f68b68933719ec383899b193e215c930d26116ad4b6696c92db8392070431352d9803e006c031817105fe18a44068204a5af11ac234801aa5ab4b342e852d384de4b4696586e5212d4b3e19d92b501f2087403952cd831e05c2965c6e51685345e1928d16a5932e3c963c79517354b1636f8726a5872d3c36f8b4ca5832e6c5cb8b9116022cbc5c492bf8f724af636f8c44a5771e545b65161a2c22bd295cc69f25614ade6578848a56b46ac959c3ab06c54ac62d892af89f2178273ecb9f172239f45c45095a12a2dca956cfad10294aae412882d17214aa61e08e2aa1e743cc5c752a796f21f1c5bb52a5973a4a8e9318b569ee33dc45cf52a18bda2d3294fcb7f15162b1c5c48b01165e2c64167c323059d4a7611e9152a5372e645c28e7d17194a661328204a52f2de45bb9295905a39f2949c79317053abe7578b790dbe2dda413c825104e2e4a4fac9f517294a4650786730b054a3e18e82e2a51b1bdc407528b953a49e2944c24d04094a1e1b18369078a03f2942cbfb16d14a0e5a58b4f0f262d42940c5b10c4549fe58c9103a2062c5293ec3231f6149ee50792799ea2022a93bcb910f262dfa93acb15220f441c589527396fa49c65ca87a5173549be2138072946f28dc3de87bb096a2652936c333116541fe3ca8e149407) (ReplayFast.packedGroup 6 0x2cfa18bcb3b152a2c9a09ac7650d3e4a9c27c938d09a619ec28280130e8604d42e8865b22da184430982af24a63e9c3c7808f0f6e202c0688113275d04d634f92a7279e249403693b7062e0abc3c58305278603142f393a501f604d49e8c21705294f0e9e7806d0cf60abc3c587b7060a4f0c04780eb275f4ebc97193cda5d23a1a9dbc0f104464edc0478335055e4f340474925a79e01cc0cd80ef032a24929e7c6fb274924969e7801b12494f3e04793a305f6124a9c6cd9f27194f361258204a7972cac58a839706a14f269db93c78fba4e8c04753c59f1613e473053c3842e08129e0c3cb028d4e6604987eb27314efe04987eaa77b2cfc63a8b14a77705ac04653b9863a080410b81fd05c6120414a5231867a48c29dbce15276b006c7bd48f1a4f21dbc27c93b50de63a042f08c790d46408c8f4878b0e820abc47853b58de63a046cf84db1b6e01c43c78281057245029d9c7e104a61d029d8c22306c54ebe1c88f8f063612529d6cbcf16d10b6e16d8368a757046c06853a9968a2e7c58d8f65274f10241f153a58bce03047b553a38df60ae43c552538df6494a9d0d39b0ba14e660b0816b273201ca9cfc23d24c94e2e9c58628a73b179c407811d0df6010a9cdc623272218a29ccd06d0119438675c90e0a72f0e241c3804304ae408a9cac43f163d4e4e92b85bf2723070c97f538f8d3e1a8c2f387e520461c147b5538d89b636dc314806f271741742f3538996e22b949c3c5ef16a54e1621f8b2ca7072d0c21f8b2ea7032d0c5c48b91165e1f1c5ef537fa59e03c4021536b84262c62684c6591b3d26ae00c817093533b8424947138c9e367a2c1cb8f019b2d3c2f68b6c80270334265801287030e043de87bb17050e065c287c7171909ce1e1836480270e04066871300263c1c93c40cd802609cc2c180cd0aaa004c1c084f909b616ac32c916d0a061d8415a89a908ee1bec9b5878d060e4d642c08d09012126a62328467135226aa2c1c0130b0609ce384870d04e5160e06685551336136a009c0130996160a9aac2ff05f20b8a7d1cb4f0be22b822c1c3810026160c389c4af095616dc3c78ed917960fd431581c926a9160e0668503002612bc25484ab0b6e0e043899279182e10947d1937f0ce6113c00e869f0b054dfe232801d0d4a160c42f88429f4716dc7d185e0a6fb2c941cb8b0ea44f0ad43c740138026135c06680131f06489c1c0876522da106432c85ab24f20ad423b86fb101642147b5536b8c223982913c0130b560e049b58381019a004c8b68451089e19643b792791d0226ae4d59226a6d71c24970471383921c4a970c80f06820cfc7b552db8e12203a93ecb8315f649f45945093897217a24d4c6a50fb626a2431c6a112410d1e19992da802703341c08555097a1d0c6cf87090e1a141427c85030eba1dac7c180130caa01cc23b85b1068d11de76c82b50f161e3c29a87ea868f194c32a862d0872209c6948e17201e4b047d692ad13b2275c4b88cd7193e440c41e936b2656215c33d8477068e07748494347868e17242f8880510c50d1e1a380df10c74b8456f4013802616c44318ed926f64df429a878f07ea18aa9beced90bd24d4e0e2902290c7385c21c8863201f2e745c78aff170e2e549a98b2c90c74ab44ef89d7186a327c99e85ed26d5004e2aa833326d2410c33c8479002511ee8078c1687030334431847b07021c2476c875d25624dee30887890b021faa431c47b07021c2406692b10c22218c3c45379968231d458b537786c60dac19b80fca6df0e6c7d85345901e3da419b808ca0c72dd48318b5688f70e04265847aa2fb19540394fa383921a7c031801d060e1d0223dc38109ae11ea7c1c6a125612a169b78fa288f74ac40e480cd0c1e0e0438687090aaa09cc27c876b0d422a1460b917d08da3664657847b05fe0b8a542c1c90cf610e43a19373150a3e0c9a2845526eb1a7c00d53738c1e1a3433c936926e30cd419b8f6aa6d72d3c9b58b56a6df31d4881536d86d20d8c1d780fca6d730dc5a65369833a067c1b451b1812a46c29b3c3ad26494d963ca8b3ca6c70c1c432447788ee11e436852b586624ad29b0c205011d4d7e5998b5715222c229aec8731b31441643c9104a6af0ebc99253558b020072990d097168526ae159801b0df626aa985c33126414bc60e281c1011a0cf406852a78036489e70a80191ef5263e7078d13102a2d0457f8b87131e2cb21c0c381019a155427c92b10392184434f83e9003a408c63284da825304a45b951b1812e11b21c0c0cd0702266e32c92788e2702540e08ead0c550e060668555097a36dc27c8d9f20fa00842db871324f218ac0e4899b0bce203c1c08daf1d0721f467e499b9d0607249858c170e860c1c18187410ede19ec941830706061d0475782f905fe20d421c8caf05c6081c111899b254e215c4fe899f0e0e2df48d88b0ea2fb3c441c085e69d0716dc011802110c21a9491388431bc63a0a49bd1f716ed1c4e0c981c102e10e0e4248425084e0f9c039854d0f1d033606689370e123b64389838322fa4d740e491950eba132c04887eb26ae186c9aa52dba0820da249bd2db25e21c4c9ae89370b560e0c2649355a32a3daa8bec6a126b924de96d92f10b561c4c066838308be4d5427c917d0ba224dc632535d8e2603341c1935b9c7a30b498fc043008e)) (q (ReplayFast.packedGroup 6 0x17aaa1cd28b026a16c461e8d62a6eb0fe415b9374a51704d4a1c928aa88309341c3828f040950fe1c08852a87b17c4574543b8c4618942a6816700e550e609a85b10e12434497785b1026a140c0098743267219ec80f9083139226644ca89af286a1a844dd87c7286f20b47435435808601141c88397071a274a977c13500264bbc7408e89286a0cfc15e801b02da1002a1ad2ef0de616c409a94311466203aa19c5b1026a2f9c8d254318682203aa17c3a11d0d50b66169310a85728dc9c654298afa16043a052ef8eba4a2c09a42598dee4bbc12c801aa84f2e645818b31284b0c8c566536ba6d62c029b9c793135d49ee0478091011a4d1a7fdcb970f762e7a5f4cffb16a1296615e84008a0704d400983330a0629642aa85cd22da41045f483469efb3df425a4f9b8666105c9544a59826a140c2d5801318e6174407c80f109ae134c199904100e60fe415882b51f35140e09a80130a0615546cf90410eba1d9c722816f14b1140e09a80130a06420c639937324f5508e31f8b4e8c3b1874200541d8c7a300a93dd27b26214fbe977824b254d4bbe977801aa71b20947435373826a1c249b6c3331e214c9e50780911f071e249db87ea94b31c34199876b09aa41041a383f91c8a059c3f1936d056a0ac44e48989135e265401292bf13a5140e199854d1b6e410438683f91c8a0d1c0b787e3056a0ac49934135826a4dcc2818d0910fa2102281c50326e63e0c09a876d25a24e3426981350eda4dcc1e191ab14b24fbc2e6916d06d6087498853efa71a16ac2e89417271a16ac2e884f91ed24e92281c1350ec2140a389c25d070d140e09a93730e263e0c281876d27de5072a10d3c320994fbe9c68da501e216ac9b9871309a63e0c93c93ef27ce3da4a0fc08f254d507644086d303ba09bc97190e1283e507484b538d826a4dcc3b084f91b3e3e0ca108809271950866db92790b623922a0fd0e116862e245cb8b0116322cbc9c1823d0f7a2f7c1c98e12a83b2a4458a8b1115d62b44582823d0f7a0e64a0dc43f1c262f7aa0cc7bd0e55505e2d5939b24ae3ab4a0ac09525fd39269db8a3b1c914e862d593a0a8272fb45c2532586620ec4992880f03f22952094c12916dd4dce3b381349ff72e5c31f8b6e931f203431482811c4d229e43a8ffa826b1d0c09a87090e1a229c4c784f90eba1dac7c19373267e2e545ce8b870f7a2bfc5a08c170aaa10cc95a8b2d270a08f421f832b17be4e644fe937b1c1e3a2c1be53738ca619649b993f1a6be1b949f853738cbe305c32c8555086616c49b8937306c60e441e080fd018217a434f86a30c2200649db940f906a19eca079260931f04d43ae898ea8234dc44075373a6e24cea4c7cf83114e155409a9373170e2e745ca87bd16821c343a1876b267e46ac95a8b2d087e2f7c4fe898f07224f367cf8362a6e73e0c45381350e1a1d0c27c84d70ed64dcc490867b0d1a1b949968aef16762cfc58387bd07424f329fccc7516362c443de9304a6e716c42aa9373255d4e0608a9022914f04d4453938110914fce8ee880ea15f42bc407538189aa32ba9a4d3491c164e029f6ce971c162f7a9f1c2ef0ace06d485e538f969a17b45b5534d80c2408c1c648a7a7f2229c7c18135271e4d32560cac127c62cf2997d32f266d4d3638687430eba1daca068381270a4fb49f992b10b6219ec34f93cd1d5a0e449a68faca70b2d049c2900ea81b2e645ce8b9317162c0c95f8b30a71f229c7c18135002616c43a184f90eba4abc9c783912819503e1c08e86a81b19ec9a78381279a4bf2a05cb3f15222c52a04cb3d15222c4aa03c0c90085501617e82e2a7f3229c04a8ead27f1500e4928852a7c737a459f48a7826a1d74453530595222f7c58248a7826a1c242d888a7147714d451d48a7802604d43848f83260a4f8c3b593ed1106135445385b109f21d0c958867b101e179c6d7811300860cd49d1932d267e3eb43db93cca7330abc544c31905c5229e04a809327321fac5448493037a229aa00c2b926c14ffe15c8204a7fb010c0228026945714d451553fb86620eb41b153e39f0604d438684f90ed6135495a93e927c54fe62d88280a7530b7c21b50e5a1c22d145cc8b9f16362cc49d490e5016209b2982cf83026a13e49f9868d26094fde03980f923914c162d88625260a17a29fac5b1012a4e643518624a7e7135c3b584d523564d7c372933f27e317b459b53efa7ce1a4c9cc8624a7db13e49f5c68d12414fa6857833b067a25fc5488998a7cf14d43478622a6c31e2c69c93610fd54f96349893aa7c716c49ce53e187c64f7e1ef81ad02b9239e37088e685a30b443fc53dd87c60f8417582a8a7b7058403953a790564e9a872c82b0f5a20f41f183df0a9210f444990e4a7b339e419e83b314f94f5e3508868831b06440c64285850a12329eac80d04ae0e3a66fc19b19bd2fc65a68b1f17e22bc209ac5b102694f4e1958b2ca79f019454c8a70a78b14bc95b426d84da205209ac1351a1213e49c684d3256d4f0e0608042a47b3c045a55081964a48f459441358b6204d26b6c3bf06cd04d609a871321021a4c31285031ad9420609a868d210148e691c8b24a76f1e24180878ea10304d43898623210236da9d7c39707462b4a478cb3917be2c9209ad3c50d4649e447893c51f0649cc4418134924b0c5c3de8b2b152a) (ReplayFast.packedGroup 6 0x1e2c42a82b513f210e48d2807322fa0a3c0cf819918a9511e29b84bb0f12507e2bf8f82a6db283c15e82050a6a1e2c18287ea826b4d3c413813526da507c97e88270cf61c2c1c087431d0e0e4445f541fa5fa1c2c3788809066651a41c8904300e2511ca0f546990120e043a1881513ae327ca0f885508723f5a9b6d36d0269511e199816f288e30b2a33c4e5097504d63b58134a83f1bc4377880925de507aa27c5b725e7189431181670a5601ca960c4dd1c654a465c88e33172d04d61c088270e864a4409a880910161bc4241816f1fae10046bc867b058250fc17e89fd1a264bf474392ad07220e1a241c48322c93f5e0b78c2d1af20fec315916d22fa067c2a7867889071bc4377880b0daa4bbc0128995008a26241c78c451fad04d63a192910026120c38b89f9026a05b496041358cf61c5c4fc8827287e27fc7319291070219cca27822b067e07cc20083f90c26187c8c885570b0a15cc00d83091c2e0c2c3fc813489071d0c9488013090605b438b89f92583508c19f8400a5230e0441392f325f9120ea3087430026513c115833f13f20fe4200819100e6519497e8403045607cc4fc86732522006c184848509064b02a32c5ab22da173a960c82728ca385c96054659c2e1d0c95689d913be335c61a883d265218b4366933ca89f27e41c088270ce60b74170821f289e4bf2a31c26306120072a27d2f307f220341a0833904c64ab418489df186a2f6c00e911b014a513c7ed4bdb97b60242a30c0130e2d403e21c844d201d517e36484870d954a462c8852709d24a42979c43910aa1134979542393f2508c115542f8782495288bc67b0036385400c9117104a50bc4c4545d866616c46b1545b838a516a887c019221d516e0ce80d09e5f3b64797517d8ca245f26dccdb904555166207883ca8930ccc2d5801f02de30b407894470cae08a41a351f3a3e65122a2bcd7922d9515645a890d0625514e2d5801328a3193c2e7544f9d2e26baa26c5310039512e0b783faa13301c484c5449a5de17aaa23c62b0a9e410472283ff05fe0b02a1dd2ef101d508e17083fca5df1bbc3788042a5b70f0c52a52b18eb649e283ec5b7003a05b4315401380264ac2755caf1047a2c7a1f6c2b517ed09661a3833305b24bba101d227056a186429a8eab1af2080c1fe401387da096430885550d421a7c00987670ec241f47c1860fa26e49e209acafd170a2cac11e929a80270964309860f002645b426494230269342657e8b9716f62cfc58a8ae304260e7c1514503a3220ff21f6c50304b24b6c1f686531a12132c94192df0bda50d65b48bfb16dd500618082fd0e813c461988f10a5b7140ca0083ec9a1313241f6450387da12bc12c8611276e50ca1f6c2590c26183c00981350a0650d46848c1725b63aac1f654358aaa183c33d8743286a136c96d875d06820cfc35083eaa86b184c307916d28473aac1f68d789d570cfc158840087db0d047b5425984b200842db84ab095e508c42486290502203c1f68eaaa8671a7c351801ca85716043f4542384b212ac25791812803132c93c5375964618fc58f5359a8462db2999c3f905ea123a98bcb0904262bc2977d04107f12a2620c82ad15114a6612f9428a30316dc1408a3b207f4edc00e4259a07e16c409a825923024bbc3118625267250ec61e8ead07de4a3421282e1012e49e4384876925314bbe81f81351e0e04d42d8918104b2407c31483ed25b649e273ec8271cf94a6671a9298a30309642d8813500262124977933928760cfc8c052efa03e0a04977901f21064cca977c33f26e9096681f85b1026a004c9779317185a188c31291a5286630f40b683ef05c209644368781101d096629a813526b21bec12c9400a6b314d404793590f161c249885317a5de16c409a8013285650d4213842500e6153498b5435a5de1a840098135285650d4a258013026a50ac81f85b10af2399c3b08203101d50d60098135285640fc2d887090eb628ec1018d62a5df16c409a80131e0a21249778c2d2885507e02385eaa5df1a84977536187ee1e3a977c013026a3c14977944b0c3e50d2977c013026a3c1481f85b10e121d6c724861f07f64a2e1a08a32a07f4a2c97785b1026a140c0098743207e507ca15944926c2399c84186290502023c04883ef0f1a1fac42e8841254d4d86a23854d231a50ac9c6936126215126a0f8013026a4a2c81f942b2892399c424944ba1064c42a24d2ef283e004c09a928b207e50ac2d88a3b2892420c7c1878910ba212c9885449a516507c0098135207e50ac30f8849286b0fec1a09310a857283c30f8a589ccf202c30f8e669e0b0cfc782541fa07e4a2c97785b10a0604d400987430e121c3451d942b288e15348c686a1271b511c30f8a59147619ec1018401056a0aec039819b07d6507c8ca43eb939226644ca802513762744a1a87bd2719080e1a083eb011e080aa15c84928921a8488fc67b1f06187c1fd8341223e272401289bb13a250d4a155449867e0af47868204a88f18a4a1cc3ef0f1d296619f8a58a83f071c06853618d4e0d040b78125232940fe94592ef0b6204d40098c2d0c4618948d294330a6a05b415a9439207e0fe419f941ea07f0ad40b68c2d187a0b8481f9361288b1bec988503f82da40fc9535439826a4a2c2d891a5056a30b4009943907f20cfca21c0470086))) (q (q (ReplayFast.packedGroup 6 0x2e745cf882b17322e2c5478a4d159617e4581940d07361dc440a8fb113b210f421d8cd70f5a29b42f187bf116a32f481d8b75111e2d5c6e0c6490c8e22a22f1cb8b047a0e6c5a2832b0e8620544eb8beb06f2277c61a89d919ae2e646228c0f0e561b8426e810317322d145478a4d1596178c5ba8cbd110a041457483c11b81178e2d8868d0bc529b65cc8b45173e2cc4581839b102a276466b87ad13ae327c4988d2f17160cac7d8843b149a2b2c58d93f90812315c82c87ab0412438c8724933802645247888e911e22445c1d991170b6224cc8a486ed026a2e6c0098a6d13f6335c9bc862d1332392451d852f27ea443c76c87050fca29f49cb4a6da22e16c478891490dda0db44998b87172a1ef409a92e90026215421c87e524aa49f4536944127f9495637694469e23445c8a486ed126604d45a08a911e222c5a8a4c93325f9445e4998b87172a1ef409a8b4125d2004c3a18b2d087e2f7c4fe89fb1c12335c4988c0f222e4524113908d259145265a08b9b172a2b0c52292fd162e4de43d687710dda345c842854903060a843c5878f116214d448587eb05ca0aa288bc933165a2e1c5ca87bd0e8604d45a08bdf13fa383c21f938515fe2a4411e8b171f520e441cc8ae51b83004c92a49338ed6445c6e08932822304440214dc187563702636c6ed1e2124ce88b813525d2004c3a1876b229231b4499881507223e5c92ac6ed0e2e495411482210a6a450292ac5b10dda266438b8f8326e208a4297925492674ba48a489d7193e24cc5c48b9720b62cba499c9d7193e4c14492885112662cac3de8b2692671edc19589d717d627644988d130dda266438b878b0f1224cc11482210542211c297840307ca4be40478073029a0cdc07680d106ca040c1c8914ea60b275c64f89df186a2f7c42a885315da2cac59384410f5a08dc5938b2b153e288453186ed0f56266438b8229044245044e9852f015a01cc0bd88ad14ba2234370872498db2d0c59d8b3f15de2c746da87bd188a205440189df13ae30d464f8beb18d945261c0934922ca452440a8ff70736479457e4ba98b562ea2901c5ed217945261c089d7193e45228b2cb3b167e2bbc59e92bd1639445e09a92e90e864594376876b266e4c1490191170dc9480e3a192e90ed6004c98286ed24054c16a0590e11f5a4ab44ef89d7186a327c5f58c6d152243149824c6d94ce2a8c59d8aef163a1ef4622823d20f6129442986e10e56159c636532784361c5a93ec33b27b12ab66978aaca40716c4407833b067a511c4bf519586221fe28b2c1350ed64cba8a4cbdf1fed447e5848397163d445e2d8868d1242203c27293e8a1ab023404783ab26992ee62d59450955b2ee462b4933926627f41ef8aad10a94216204832507bd403e1d083a515a10f6611d83d8816b2f7c57680b516093a365dc83529b830cc42d88e790dde1bc43859421249136d6577839b1639262626e867b124119ce2048db28c374644213447787022152213c3392405080e8b68db483330fcc298862a826b004c09a81990dda1c5c4cc8203182e212421380730a5e420c99342038dda0b8423b8203109111ee23d884083331dac30d86f103321bbc4dd816f026a2794a06461b83322e7409a80130e861c5c103861f1636186c1128c171c2e212486a8b308c37066470b940c833304d43a181991016186c8b2876b02de2a7460b900f1af1186e3b581990e161bc4377880b026a1d0c54e8c17084a210c30d8a3f117e05bc23c8d788c370e043398439089a3eb495689d7193e3a3430d46739016512c2414199826a004c38b8dc1131204d400987170c3e19cc4fc8a9d182e0b8410f8a2b0332272280ac65310fe21024c4c13500261c5c4c48dc1844a37024c4c13500261c5c4c4821f1b83305c54e49898e2e187c4fc83810ce608ac1708a2b033200944d7899513121b7c6228e1713a506664fc822b05c228ac2db8bdb03321144227801c94570d04842461f98e608a460b461ba4fa2c4a0ccc22b05c20b744fc83f928460ce40b69462826b004c3a181350dda370430f8199133226ec1a085b902de516c5158f830a5e186c76c81c923f126662db94468c3f26645158f830a5e187c29b89c90682405430dc61b20820fea80aced90392443a6e0c6ed067e283c15e936d0a5e14d43c5821f00e61fac0b38ed914b126664cc85b70b7227224ccd44728b627220ccc13528ba04d43768743033228ac7c186110a6e186c76c81c9014a465400d80250f7a1dac88b461b94563e0c29b861f0c3618442978a59271a447a0ccc1350dda004c3a1899913be066461a87fb228620945c487bd0e4e08cc80a85b70b72452499382bd0a6a18846e050158dda511ca2d932713a214bc29a833f057a51a41024999826a1bb44cc85b70b724c9c29a8621202a4c7a4ccc743026a1bb4009944728b6423498f821b1c2e4ab20ccc1350dda004c4eb8c9f211a06642db85b9264e14d43108999202b0af46e0ca590f163b643f549998b6e16e499386210a6a203410387431332023c0218995004a1fac3de878b10aa27e421c8dc107f6435480a4199802604d484689d7193e1bb4a23945b264e06642978535057a51a610f878b234a01cc3f58ed91dc9516e1a0816f1fae30b431584771db214bc29a807328b600620ccc013288e02440479327132a00943f5852f0f7a) (ReplayFast.packedGroup 6 0x50b4722940d29060daa4eecf13036a10e41df8a7715661abc2fc81dd009e0bc40a48b2511e2045c83d84171c8a42f44ee8559204506be0d791d693bb0c6c0ee804f0296123422792fe835f02d4939876f0e8606bc6e68f0b102a277457385f128a62d524eec68d07222e5c3de874313b93c2e5cb87bd13ae327c009885310b24aac97484390b624fa4a20942126213736a29867b035e2e5c3de80b524e61dbc3a18f0b1b9a20542f8839115ce27760ee804f05e2052c0a48b2f0182045c1cb8b191fae27f44ff8e091cc6004c4f38d4b09ba08cc4ee4fd78b622f7c4908b4309d21394023942d20463cfe125921c9b9b06bc5cb898993be30d44c489e693bb0efc0ee804f0296142c07985850b2e1fe4039830b28ed06bea2981ae924b277414a41af904a1e9436b80b524e61dbc3a18f0b035e373440a85f1072216c43468ae303ba013c178814b02922cac081811702260e5c58a9485124a214c4fe8013214524962d8868d290a044c08b810305e21edc1c08f3f1fae4f0c96682191c1e4fbc4fe89249b9b20944eb8c9f0026214ca1f88570f6e10e42d88dcd27d20ecc0d989249b9b1edc2d8868d27d206cc49289210fca394402341b39f0e510498841af9e161e9436b80b524e61dbc3a1867b036620542f883910b622b8c0ee804f05e2364c0a58b2b0206045c0898397162a52140d780131b9a27f4851ce0f1c121e6c3928b8d09ba3cfc9f4850b27864b342ca82191f1a4a9a6e6cb2b0cf62a0c55f86af0bf23c4c4998439036a111420b848d217a0c7418d855922fa4bcc95341af8f4a3c2c3a185f115c620541c8804f03ba052c1788b2b072e2c542d8867b290a364c089811702062a0c5208abf104a1b5c2fc87b707021f3c3e88f3f240606bc7eb93c3259a078410c892327de24c43d78b3f0f62294c195840d1b9a25b27ebc5b11b8f4abc9f441b38cf63c2c3d28a83157e209435780b524e61dbc3a185f913b2277c4eb879b126230d464f8beb171a004c31e90a30f9e21449648b15217a06bc0d98d170b622cfc6e38b2b1c2e0ce42268fd71e7d371e1cb8dc6a147275c64f90a2a5931e943db87cf10a219ec5418abf0d5e17e42d8948527d242f40d181b329224b34571839d25922caa966c3bf03ba013c8d98d9302962cac08993c31e7e08649f78b3f259a43dc676823327fd4fbe4d0853527dd52460d99491292717c45715491877e077402791b31b26052c59581132786453c1bd8f3f04322cfc119948f857a08128ebd1d7170952369399489a9124b72a45c5ed1695522678592f70f4a521e2f68b6e832f2e148eb8b76832b06540cb8364a90b3c5c9b8548382ce03f2a16c223043245f4979942c8beb19642fa548184664992a3fc33f07fd51f617f83fa9bcf188c6f38626a8f70ab41fc519b83ba466a5e6c01d179941266958d2f209225b2a3cc01f01f951de1df822305293cae4168f2aa8eb0ecc9fece510fca4ff2728c33b1ca14c2648d9308a8e70ce42268bfda3222ff2908c0eb242151c673982ef10a951be15a8a2b28d62722a36c41f04460ccc1b1546b842e0acc17154698796077424b54638a5e283aa2ec52f033a01caa0ecf27283943ee1a08fd721f60062a2dcd2f0b8e0d4aa28c6590ef5512e37c8e9ea88316c40b783411fae33b420086a3057600627c3c6fb1f0d06a60d486baa843283c782940f8a5e4642a06c3411fad4fe67b4931ea7eb0cc41d58386a7e341742f251a7a2da469a940c2b325014fa637c853728cd4f668b685ab01f217429c6c5f315bd4e1650f8b06a6db4d2459b534d8be62a4a9a4c5f315a9446e00c911aa4df2ff48d0926ea65f378c4245305a35612425fec3fb07f2059c8a442e990622ff2173c2e91e260b9c1778278a147428c78952f99646431c56d52c9924249f61d5833109d213948f787e5272d282e37c8a0aa4ab2a9c2f68aae847708ec3e88e72a34b17c45735149856a01ca88bc03f007a1ca2872c5f115a1428e36b89d7193e277c61a863d10a206d47398725007a428a871cc17234942be2978556a13b104484e50a38ace42f27d8c2d921453c462f68b4e9d1f159c25184de9b33047421dc4e5008d050e0a18b88826b47bc1c440b5816a10ec0098d9910fe3a3c37681350e2e0b0c857932c9d1f10ec0098f11085a3a3c1df822706c6202c38b4e8f816a10ec7888e8f28193c4605a843b1b3221fc09a876b26590b0e1618a6c816b10ec0098135016a1bb438b8f11215e2d044f68fb10dc93c46009843b016a1bb438b81351e2242be10d82252282305c9e24f11802610ec05a86ed0e2e04d47888fb1885a29b2788c9ed0dda27e43c7852f256e19649f842c385c21bb41108de30a5e450205ac76b058610ec05a8e8f026a4cfa161c0b508760b0c747c331075610b41b18a6d8452305c42442c38ed60b0a244c6590026178a161c1350876366443f827527e102d609a8743016a1dac9c240b5816a04d421d80130e8636f432e8c170cb2378c11488430e2e202440586ef0de24cec1b18a3f0722122406182e30586025c29d940f0c5524ce59f8bdf165502d609a876b0169178e2d585ce816b0e043a192ad22ca275c64f80b4887724cc9a7843b0b621bb40098999215d10ee4998b9f026a2d14009874308764d3c3768e8f173a2c6c991934b155a276221dc13512662d14598832b0e86)) (q (ReplayFast.packedGroup 6 0x1794431905d09ca376a957c2bf0ede4abc05a5309863a123297cc45b08ba4bce00e801927694abe2d585e5255e218c9f48501259a3c543ee9023023606fc98f82030df64ee486552cd88b63afc81142bfa4f214d405a87db012e1e243c688090df60afc315806d27e14b262d580130ba54ae6233808d255716e4a06524f8a9e18aa842c82b2109487600d801d1325184e3099456a4034d645c849ab935600746ed5181a89a14ea780cf0101693e8e23488669e03218c2d886a12056179275fc6a11d7d371e7c3808e9b7716ac31292ff0ba9282e06185d2939b1be429b91808b1716dc50544898226010a0d7d31f02261792080c2b5139a2fdc4dd40b5816a3c045ce81af0026498ca288b56816b02d40d7810116fa12245b4858b002617b42f18b4a8b171964a45448996ee2dec3de8a7715661d0c2fc86af09122de44168dbb15ba162c58783a3102a3a1c4ef89d7186a327c55287b327c630da2c5c42d1ac1122643f86530026371c900410182022e542c581af002612242d5865901322a7495b852f27351226244810115ca3c049c38b709e0327b40d741018912004c0808f011f461dec8fbd0af23ee2b5a7d1cbb907ba1e4c7d14f01820212240d786590ca627cc78085f123ef17b456d51af8f262b82857c5f318cf17c45a44101835e12240808adf18ce004c3bd8dcd8be22d32633c653131104060808013091206bc2d893e9256e14bc8578e490c5213f440585e7273a12e23cfcfc30b320a462ba8788820306bc32e8caf016a1dbc60b831d28d6004c2d893e90cb23734244865f0202194c3cf869f0c26184435185991f06202c7b580d10032177c9cc82910a151e7e0d7865d0b62194c32c84891b9a1d0c4f9879f18ce14042f0479f902a452c1d193af15ae1e7c56d514ba2962c32703cb0707462b524e6c2b5145512262448b95139a162a5fdc2fd03f6099a4e6c0b50b6212245c3876f035e36ec1e5804f1b9a004c5fd89cd016a1dbc0d78dcd1b7612245c3801310922fee2d893e9172a1ef41e5804f0cb2197460b8caf063a51aca3789c91682044c0a381491dbe074c67680190b32246c2858b2d09ba2f7c4d1ce0b13cd122605a876f035e12248fb85b11b762dac1e5804f134621244e6c41d195e10c42978629273641740a349a38cb24a82244c1af0912268c0098dbb17f6381c3bd89cc9c0f19644e6c5ed1e01268e0d789a3083a32bc218865d0a5e004c2ab84fd0b223e0c404938a934746bc05a876f035e196432e8c17063a51ac0098489016a1dbc0d78dbb009e37343a185b127d2319c40a89a3223e381c08c921d218d268e2d883cb009e048c2f689cd161a044c1cb814913464be490ec1d32611319e2d889df186a279c63384dd0b3215cc2f0521182de0242244c1af1b76521c2448b509f8b20c47e24dbb90fe07746dd52038f262cf28d7c849035d465607a8da498cf1d0c36b87bd0026319a86acb6f214717b45a84fd7966e17b45994dcd835e02d43b78fd7085a37327ebc1af016a1dbc027842d10920efc216865d182e088c18e9477256a0d8c19a8f0ba80a099a6e6c849077e10b432c8c170cbe088c9bb4dc78b2e42ba1f5c5990a150f76a498b50835f02d40d792e2836716ac0b78341242106be0d780b503662da4939876f0e8616c41ee8b0f07d620547a6937d009e428a1f5c5b116fe20945bd8b770f7a29dc5598a3504d21d0c4ec89df13ae335c7318c9f0f5a3c9c4298d011e2619ec342843907d641ec592879507663c2c6e38b7887d7021471c891323290f762d881af016a06cc5b492730bda3d341418b4a836706bc05a92730ede0f740d983eb1b9926269c68b6a87d702d43b79273035e0f740d987430f4a2c641f58815072e2cbc86381190d3e1a8c48d8e1487d702d43b79273035e0f740d9874313121e945c487bd009e16c44ef89d7186a327c00989e710a6216426e92ab25d210e428593e928823f0c50783ea931316c433d90270f4a2e2458c8b2f072e262440a41b396de2c544ee9143170a2e5c2d88743009e3f5c0d98815072e2cac851d0c70232381c0de869f0bce246c00c84e50036011a0d9cb8522862e5c5418a41157e16c44ec89d719ae1ebc64f80130f623c9c429943f10ae33ac7ec87b727d210e40d98b3e9faf2a0c5208abf0cf61a0c342902716560e5c40a89d913be275c66b87af186a327c3d8941c87bb16c47eb83dd050637321eec3dd1fad0a0e91d828309924dc27ebcb6f13ba004c2f6923b16a137363d2909493e72dbc4eec5f315c50f763d292f6850748ec834924f255106be05a92730ede06bc5bf882516ee2dec3de87430506214c74389fd1c1e344c1ee8b0f26fa0e8c8d743dd8e86514c95c83dd16950a0e34685b116fe2ddc5bd87bd156628d4134874305062c3c4ee8add074620544ec89df13ae34bc61a8c9f0f5a3c4c21c8fd7164a0c8c78e8dcd1696193c659801313e53f5e49084e507663c2e3f28e51262137363de83a30646303c70c821511de1eac45849dd961e209453b8ab30d5e17e41e581dd009e0bc40a58149164a4df406981170646205413689d70806327c5f58f1320f6129421c90bd091a156418d902285071d0ca298b4b13ba27f47078d1305060f724eec3bf0d1a2ddc5bd87bd16fe3c4c21c89dd1b9a23c449087e509d2139472890d49b9b0efc34685b1082e) (q (ReplayFast.packedGroup 6 0x3bfaa7ac4b921bf18ac86f8624a9e7143c2578df8a6071a7c351801b26053d1e19c845f1e8d53c61128718a9df3d1460b54ed8b6217842f284b1097218aa6bdc1191af553ae1708f2ea9d3010c022838aa9bf537c9134e139c2621520e7c1cf107939367268fb0a9cf14d49868628a5774aec5b95447985a513c4d7537b9b8e006c97692b89c9316dc29b8e49288e4edc9bd8f8aa9cb1bb41998221291d420e11487109377420c4dd54e3866641048218365045203cc039461f8dda187ca70c71700261c42a6fc61907f953766bc82c0a9b70ce41c354d9877612daa6bc4672571371e6e3834102de049295cc16d14b2024c353907d257153563b683d0a0fb14dc83e4dc78fba0aec6e386f90a6e1e42a69c4dd0a11534642994cf8f6e3e1a844c6f92111533624b82f90921532e4158831173d3eee418832b1f7553261b18229285d531e1828866a4430ee491054c598322a42a4ad49516f5530e59e8795168539a622d8e688217042c54a54c18f722d3aa5fc6ed1db152f618e82251ae14f060ea86cc9157135403947cd8f9a22aa81dc7ad20754e4e02793c0a3b3047c8ec5183803e460a693c87b1a4d4d0e32c9392a6071a8c9a14ec388d23b0a921c6af00193d5e2158f56a35b1d349815125878a490a82bc59d23590cf619e91248843108482b54bb8faa21d443286f30d36219c0e48ed900c915964178564a07720ac81d50fb82de43ea1f5c04107d5460e8c18176a3371b148cd537787564ddaa2ac0a128a94cce2279332a5f706fc97d5393a726514298ec5a926394a9e00e92a69d871f847614c878d52321a7abc06d1ead18f63a3863c80030d1400054b78dc652da5edd30d17b508ee3a4823a84b301c412c54178b9a505a53cc1c914f147ee27491fa8f931b7c3e44cc7905e331a8d9c3af2365490e2d49242a35b20a48d6515980464562658c6a119613dce12e8f72a90b2034a4242838b520a0a6e3c7dd1b8d36ee34e8dbaa8ef0c74a3b544d8e3651329ecc06d27b14fa62db93e8a3e720248f953a7864a4e9a68bc82b1a2d467e34e919ea33321e48cc4ddf8dee377a92cc3b324b148be34b922ea2471bc4891514d8b56453282bc33120ad286e43c8a1aa7c71bc49f1530f87564c3a92ec69724b9471e19a91c6a25b025c89652e9909a4ba2769c4ab1da552e6192863f10563cb463a4d71879635c2a5bc7c1047e1c9aa5ac7bf17a1515e05893dc819744dc0654d998bca36642f0529397324a4c5c2543b9fee2cba708c11d2875376e708914e819716c4a2b82bf0bca178427484e518a6032c6ed8ead25de1c3a065c6ed101e1c4406581f7263d52cea558227053e0a6c18d8266a9630a9c29054af9102208aa56c22727f552ae1108d82a953155438754a78bde2cdaa52cead0e1d528e0748364939724044e554a1a76e211c3c7549f90ea2062a2bd457057e3352a4ec8811fe1515e15f9457293721dc40c50d3a1a617bc56e50d38bde434aa2bd45729330f0c1e692d0a8af0afc40f40fd8186063c07e540590320afe15f9137280950763728b3aa5270e049495405857e1d9c15f94050b625072a02d457280a525c99b9097292a1c72a4bd40b173152563d28a91161d524e1818266a9232e5c3de8b9ea9072dec3de8b80a77f02549df54458df25112a37c265060a1e2a7b3c6f11ecd26ae0468091011e26aaa2bc76d057d0fae023809107d5514e4788b80a89b0e043dc8b929c4f064c713502f844240baa16c70b23854c5600d9314a5272e3457e8b2b252624ca9a8cc5f19e608cc21c93510f65501615f876728093b1e19a8ec6a80b0afc3b6940524f150762f285e110ee40aaa06d3c314a950162d882bf0bc21394a4285e51ed24f0c96d521d803248729ffc17b00e54fc643b8d94a7df1e545bc53978f362e329cac1f300894dde19891ef272d4c961d88f6906624c94407904d0df24f0a9b8c02102414b1e9ca8b329bcf025403786510a4e379a736c393162d0afe15f8b951cda2e3c9bb92c698a7188c629862aa59b08941714e6d8b6239b2929ce090e5539b692980b51cda494c05a93712599494e05a935d27dd185660b861524a54fbe15f9272a7c7087c38b53b9a386305a9dac22726cd4e2e04a80210a6205c431542bf857e4dde9ae80b4a403046c8114ebfa2022c8a15fd201057e02d443c8ebea40302d415f887910c93cee2bf857b09760242749c09501261f9a70fc8791b2936ee43c8ff489071b8426242bf9b764ddc9c58f3b1c3e4ed43db82bf00261d0c2d885e51bb6120c407920113b23a4c97b52018b6247dca4290c725593a4e66b92010b624ee478b80429bb70324749862b0a9e18926ddd37727163cec3f38093002602d46ed8dbaa7731c5c1108a84a76b1dac15f4f3ba6ee02d42bf8f3aa71b1e14102538b857e4ddc05a8e6d8fba1f6c00986ed0b624fa42f2880f2046046c7368042a6ef4ddc9c380b4a2cb459459d8b3f0f722cf2385c80b0e160d8a9c3c4e910c548065f4879524014dde05a85b125994dc63768916a59b3c5496685e4a5f311644364ebf9d7e21a2780cb1917522b9a15fc2bf1e013afe18385b11d7e17946208f3b20450afe05a8879057d4abe0dd81c502910afe93c82bf255e02d497c87dd23ee16c49acd23f0bc94be695792f7057e02d497c886c9bb7195c32d85ab1bb54abe95792789bb7) (ReplayFast.packedGroup 6 0x64c9c5428783320a1c3538e9c850f06643508286896b1bac93c447b8792284a143c47b0332032c30e88a709e21d6c25a8287003512d6065875b08f6229c0cc861d14561bd439784b5004a0244752907e945711ec45380cb03321874515801d00ca487401287d526e528ae0cc80cb0fbe4c340488bd91d4a3e2a453c0cb0332187400f85b902de30b400c862b0fbe14d42938ea514551876232911c89e3032c27886f70332006c3ef95092a1621b40f9861d1b02540230ec4f10036032c0cc82878fbe3a9414344f18332032c27886f50dd612d4012808f01221e4c90e44f1aa1a13c4a8e911d003913c63ef84f10e7111ee0cc80cb297621d434888a71a8211ec23292ed1c2a00747ea41998196066437586f30c1d06660cc86a30c3929c64128e2d10a518762d880cb0332187489b8a710eb63a2474092a694e34c4ca8e950f09e65104a888f6a8c3b3c1c06592b10332032c98993472a3a29c493d880d0c3949ee06592f501960664989951d268e29c4503927aa62715f42c08738a5d714ac314527ba42e543a825d4dd08012f16361881894e30bf4180873a850f49ec93c41998196066437986eb20950666065819914e211ec5e292b1050e032c0cc8a71178a11eca8481f3249f1c4493c50fba6722d42143c0cb14e22f1414390fb01950a1e0658a71261a025ca84950b0c5605bc04884f10e7215d41438e3504bd0a1e2888287103d29c62d88a70a1f7066423d92b094e34bac0cc847b019629c49588a710196548ca898c21008e12a4387904baa0a066274fd04b170129c62d892eb033211ec06590fb0eb629c42db931294e3032c87d875b033211ec9278a711d120062538ca710fb24a9a538ce9f14e143ee0cc847b019643ec0659523249f39dca18808ca1f75474a6f4c2182de30846164199819643ec04b819910121bd437b86f3012205bc616862b0a9e3c1c515d0990cf20b040cf8a2aa35f46bc5714199a1f6032c0cc924f287249ec95880cb24f654240f98d8124f149ee29a927aa8730664975c33f251a032a93dc7d71341493e0cc833f101e41f430b833f0cba305c8c68ee585620ffa0cccee521f64c34a8c880f0332024287dc0cb21f62024379943924f605bc610d24f184143ee77290fb08a24baa87dcee50196114422793470b623b9487d816f07ea2fdca2150fba26e3b9431586250a9e14dc33c8ed9033a43eca2155238b6e16e4a86551daa1e018c620873aaa370c1c3f455198b7250c2a86c045008e1cf25ecc4f117b150e60658f7d8dd63df293dc0cb0dd650e2774cee900e541f643e80869dcb032ca8685b12a3a54649558f8b2a3641f47408ee4a0fb032c2d895192556546ca868f8b2a3a41f4772d0d1213249ec90b84bb0a9e19e47729401058141f695585b120fa3a24a90c01d0036510aa8cc0cb2a3a16c4a8c951f89ea1782a8cc65d0b6254643798c212a35546632e85b124de3084a8c551d8b6230b4a8c951b8dea1bdca215519901e0cfca8bd2170bc1545658783231649537e955907d1d12007400d804729bd544e39e8739060a1fa2a88cf870fb2006aa6fd20f279d50e60658c2d1ef94ce63dd8b4e91a323445ba450d985a188c99c804700823f0c286526f8cba463460b82b529bd30f661e880d24de14bc42494390c4d30f64078c3d10913df637b86f51ef9543e39e8d390e71543606586eb0b6253f44078341242e2482a85c57b0aee1ce2a84c73b0afe1cf2a80c62b02de0fcca19880e9e7715eca7e862b02de50cc79d40cb8e0a1a34065847b110233f4137950129d9541e35c8ae6aa0b11ec93c54dba8fa28ac19f808e9fab00647ea54998dde1bc404754338dde1bc40484a078682281aa13c2bb0dda1e2a822c82520894c460ed81a0a5731bb4913529d9726509c58d50b7864642da35cc6b915c5494e913917ca0fb39dc0b692ab14b2023273bc093012a41f223dc87b08f51c162d887050d42032c43185e509d21394815886f1cee408c2328dc72556510ca7e92789cef0254617846725723a4a619c04f09ba53da382c7050c1e30cc065869f0cf644dc9294e498dde39e2382cc3301961a8c34f867b0b6244dc9298ef9025252646ae8705103e1d0c968929d1ed23d947249089101e295498886d5274a03a426e88e1280627f42f78e0915be39dc57152539e1e222c3b383b707860f34a4b941d265a1b9402887bd25d2500c5778b1d29ee27f411e874d09ba494a94ecb89173e2c045978b7f29224e0c94e4e4990160cdc72493108e0b4a9c22a87e50e0a4c4437c8e4898675414351869f28663c1ca6d8c3324f139f65c48b01165e08f473e4c338b623c3ca7e888b0ece30cc40c834102de0064240947caa0b3c1ca1994db29da222c93c5503947a29fc55d8c02a9d328d453b8ab3180550ce783950129d216c48b88f6b28661be429b93b6aa0316c42f085e509d213948b885b1263e4f0ca20844f21f553a6351869f2882113c00c4e19872a386225bc3cd096d536e2268f0706720edca6d87e519fe16c471a92ef03fe53a4844927898db16c46369324a9ff2d3c5b685ef15c153f637890d0a8fb51f41ff54fb8bca178408984e525de43447b554f98226179aa7ac11f204530ce7b58121186545c619f9170a9db16c42f085e529da13a4a7a54f78a22143c2a8859898bf317c0318cf2a5774aec5b74eff8776))))))) (q (q (q (q (q (ReplayFast.packedGroup 6 0x2dea176cf5b05da2bfa2f1c01d1d3914ee35080650a76032c88e861d0a761a842d880650196024c3f08287223a0c0c2f180970d4914ee350853b10c6116c43687dd25f91436315850d0bc1218e350845b181518763798ed88a771a844cd861d012e1a842d888630bca139429d46a58a76179230ec4650126025c3508f1510d234e4180921100ca1a9485186a50d4211940328dc7132a3c543db861d0bda4b0c58f8297188a2bc2352c6a51b8e4aea4cac6a10d4a18746e381428d4b1a84352488f809e52ca353cb6b0e962dba352c4651815178e01086f50e8216dc25890b48b871d6c375950e8a4f1bcc3b18bd885b7518469a4299838a21b209ec493027a123a12bd037102905ae286862a8237119c43640fb88d2095c19d838e80cf2a6c2e18a9680cb01943488cb300ce030c6d2406780ce0194348888f1faa16ac3278be51c7a046c95380650d22193c65981b710f21b32032c0670b56178c26980650d4203ec19b80f10a4e0a6435282db02d64eaa16dc019138e1f6c16d916c8d4b019c350899a81f7178c03284c900ce16ac07d8f69011903ee2f180650d421a9426b806709a6149c07d92a68d4b019c26480fb0237024c9e340658d42019403385ab2226179408d899b00310a666e38994832f1d5457e409b81362c02032c0670d4203ec032417196fe43a458040fb8b561a9450540658d4e178c26b86a100ca2e8c26984c900ce16ac0b88a3329ae023415f86fb22e62a040369273176603ec2f0924f2196174426e84fb0f6e07f43168299032e4ab25d9c5ab14661a847b74299842e0c7414c4a81a7b6080a519c1710bc6135c26493c900cd274e3ee878a82e31a842d586590c4a05c40df85ab0bc905c62d586a10cb218942f184d3260201cc5f3817080cb019403345e38b56178c5d985e30d42019c2d593e927f126ae5bf8d4f1711178e35089ab0b56178c88992010bc9265635294d70031178e2d585e32449065e4ec89df19ae30d40cb87250dae2dec59c8a8116fd178e35085e31356019c03286590cae16ac4e98a0b0b322652505c0950a6a42d24e9c0670d4a4deca6b90d09357019c4cdc7dd08b621b24cac2bf0b56174c28981330bc916fe9d7910915a103160628a3280cf019c4478fda8a4f1964997406780ce149c26b927880cf149c03394170b7d149e3508c2d0bc6195c0338d3f057e1c3c378865b0b561bbc4d58a0b0c5614347e185088a1b15dc25890de87d73a4c0e0886c81330f2c6b940678d421a9c0338f3b2892266c1f5809925f90fae26b833322da195c20f927b25562f6c7fa90d081331a8479d806709ae266c1f586e928920ccc2d586230c4a02640b6850d00e2107c9558bdb230114360b687e30a4e40bca27944713a6023c4ca80250a1a1b7c3dc876b188a446a955c46528f53cee93c80671337196463940678d421a9c4cd84d70bc619641f5806725f90fae37484d70b564be419c8463101e3cec3f392ab2931019e350899b09ae16ac2e9806717b605bc075862b1f8615dc284850b0ed60142033c99b09ae16ac2e980d30d42178c033865718423fdc881839706464d1c37886ef07d54d1e38787170e86081c656ccad1029434600e83ea97b7135c2d5943321a22f6a033c6e90cb245b426b85ab17222e5c5c486df0f72019c5808c45165e0ce4231915f101e4aac37789d080cf0894033527b88ce05b46bc499b933649ea99cc2d709194cc658c88df165d4bb65cb8b1508122cfa964cb910db22dfa958c4e709753a7600d8e9ca4f749e4424918d084a134ca324e4188b61f7443544f1a9ae443a16dd06d0b56025c29a84f101221e3472080f1108e0b6a92bc2292119493e22e8f148d4b1f6c29a89a10d492f9e32c8be6a43b21cc66e521385424f82908c3391d96157a83fc0f706d53fd619f801b056e4bb41fc4d83843e360a032c7d5249a1bcc48b8ff508ba0192839c6eb2a165292802cb970ea22dfa7fac45b22393f6e93c8fd590e237227e3c33f14653a76909921c9c5b46441fc4d81a4ae173a29dcc530a76437c037905c868f0ccc1a3841f05b20ffa66fc6eb20e530b6a2892788d4b16ac35287db0a6a245c31586f924212ea63ee93a28687008401183431ec525fe1e48ba90026207a353c8770d4e25fc53a8cdf003a0064030801b185a011c4a24cdf8d4a3502616c87712fe29d461686a70032006c998497f90ee25fc3528e9d280925fe4bf86a710ee360400c497f8d4e21dc2d5897f0d4a3a747ea497f9c5a337c61686a713063f1c4bf8fdb011e1bc493c4fdb99be38b461686ef24f125fe00d897e985b21dc6e4497f90ee00743f38fdb0dfa219c6718453185a0cac4bf4e2d99be21dc66e86ed2889337e35388770b56203c716801f067e337c00d86a51fab21942bd90b499bf21dc3538e2d1faa16ac4078dc903ee0cd400f898308b6219c17d8cdf2592493a66fccdf01f53f56734801b0d4a3a82716c5ab10ee38b440780c525922062716c6a70b5638b435280910a623a7485a4e2d8b56203c35388771f8e38b4734801d14653f1e35093f09c5b38b41e68e9a9c5b16ac40783210d4e260c43b8c2d1b03116c9eb4c2da23600744cb80a50fce3f6c01289af235a219c11e8399135a10e47e346a790ee1a9c7fa4bd98fb24012515c255077647f2453d50b0962543a397cb3f1f522caa278c62b0c46) (ReplayFast.packedGroup 6 0x43e263850b0aa62122021c283022639dc23685dd008613942d985e1021e15443b680b5050639dc23681130bba010c2728c5d085a045c08c804f095e408c356831b10fe51a2257c0970ae6099c2859477098e01ca236cd111d3a045c089810f0aa21db405a8e7702e604641e5804f1d423c04236831b06060a54a3b821900e6010c263852d09ca12bc25d446da04611b4274841706660ffc15a82bd00e6010c26389109e03045c08c8113079616cc02182191e7e276c2364ea188b6408c27486a91d323af4a4285b308ea39940214e9d8aa21dac93c4e998d52178273bc3cb01e635fe0ec8f48895f16cc2728117021e15443b680b5009e202c2578f170a1615cc811806308b651dc3568597285d34462a8876b022e044c1e5804f1afe39dc27285b30a1634442a584bb0df249e272dcb95170e1ecc5c74d118796396c7a481d91a21396e1e580f30262396a73bcf9f0086086479f902309d2142c2c891ab06c535fe08b81190226043c1e5804f1afe04c40ec8e7720463444263804304323cfa73bc0971cee008c263826728ee01ca73bcf9f22d535fe14185510ed613e43b681170796013c7a480f31cb6131c9e182191e7e408c77c92731afe389e2f681289aff1a546b940b580ca02d26b9c5970a16367c36545dd84320cd421692868aa3045c2a88d730bba13a481145dd9ae60c6c6b88219022613942ee85df2885154608783cb009e03dc07981311afe4f0c2a884e50a1d35fe0118219295635fc00d84e91bf115469e184c7235601cc18e8e26821f0f2c027876521d638f4087902309d635cc288850f01ee4f0c2ba84cb29e634f2087c7650796013c875810f038a074c0468f4909ce03cc288850f0aa2396e8d5930900e538f6129831b0539389e6e3829d091a0e141334dc7812e024c18d829d00c612326b9c3cb009e3d24288850f03b21544688d1ab248201ca06ac3a306520352659c59d16cd32c62168cb4992f199c6f14c3d879a26740654c338402344227dc501101613ec3874c0b80ca2cd2447c88f13fa302c5818b8b0dbe51346224c0b87022f7c59d92bd15dd223e9508e090bda46b457846a1826617a229dc67b00ca14ec4478b8f173a2cb45cd8b950f7637a480a89fd16e238246058b5318661d0c2f786a30d3e2b9488786a1170e1b7c8d68aff0636013c1e594f7053a1374119872c98672d4c0328b9d172a19ec5c78de913fa382480a8b71165a17bc34f8ae50d4202d45c391ad154a30cc57f4c21844e0efc1b1880b19f5302e6058b9a911f223c5cb901516de428c447853b04ea2e5a447c68d184214ec44786a1185b1a9c603c5ed1749223e75f867b00ca30b434886a1016a223c1c08e87105a20d47888c06911f42bc1c8839b187a17b456b888f15e130f656d888f15e91a86375875d0d4130b633d80650d2230b42f68b4f223e43eca1b4c2d91a20ba458683971d0d1a8603286a0834b069c0d28376984314ec33d80651842209c5c88b2f185a1d2c3748b88985b01945cf87bb1d0e0e5c1ce84d71e01308613a853ba5be022c3468c0b21aa14ec96e4c0b8cb22a749a14be79cb62ba2350c69f09da544a348c06524c114ee3c98582823731c493c406582360194348853b1d4214ec03286910b623cc43508be7038a3292513c01d26291f9e7a2917c8a1b1e843d188ac82371f9c03286910b62143408d83eb270e2f9a4e4c74b1c6526be00e8019003626ba3f3c0650d2214ec350d3631e6114362d880650d2214322f1d1a516a914ee43c8064823716c4032869117b9019608d86a100ca032c29d87d51d31170e2d885e48a771a8408d806501960a1c2e1875b0dd641cc2d8880f0c4618ac71380650236032c29d85c30eb641cc37586a10c4618ac84c8161295201ca2e1d2790a77019408d80cb0d4221bc75288690faa302c3f380650236032c3508ea50faa21bc6a0853b0032170c2f147e780ca046c06586a11d4a21bc3998818823714ec35080650b6230f45b88b5302362d049ae8b9b105618fc3f38a27221e30b464b8cb1248e047c08b853713922cb4572832b1ae63d9c6104be5872a073a513c5b100ca289c3ed8be4985b30f45b8806516a64d745cd863f02362d04415853b0d42443c659811f08d6354c58b8409064a30b457280df09ca073c9188391071132ce61e8b2d196635ce61e935d24e532ce61e811b16820cac29d910f0fce2dc40328b5326ba2e6c31f882b0b621a8461686ed15ca13949258c21962e10241ca80df039d1f9e61e935d25f913c68f18d9a823730f429d86a102361f9c6b984f08fcf046c61e92fc823730f429d86a11b8e046c2d88cb2823716c4a7e86a10a7630f408d8c212a2e1f9a6e3c11b25bd37060b690de97cb14d45f24d738fb63aa2659c5e10b6215fc2bb95011e2930f69c386a10a7616c45f3806523ee30b62d88f6e8d630db43584c0b8b6207140e0816b192d2f9e00c952097cb2f9484c913a97b71eb46e0903a90c71f044314a0783f6097a3c1c23d04fd046e503910f1cee119c3c1811a940f1f6c5ed478382da29645f3808d0f06281a5f3d26f18792f6e29a89a1261a438c15a878c97672e445cb874b25892a060ae83e2946703a49da4a0b8dee29524e3c2270e31266e16c82c0932b089c1e283628fcf1f9c08d910e90c7090c73946a584aa48da30ec6eb2489065e1768b95032e)) (q (ReplayFast.packedGroup 6 0xa32090c4ed0192030440485b30b6a0234425876500a216c42ed85e304b607ec39a8121012a06e46b9846f0a721e4493c47e995d21eec57045e38182176c27680c90d8a20242d985b5011a212c14c876500a21d0c40687410bc604849bb83ab0b2a0e1c28584db1b3e4d046b945e38f6e023406480950126047c0e281bf0fd23e5c52c846f102a275c64f945312661e942f1429989da030440485b30b6a023442580c90d2e347c14c89450e8247140e28d6d9b5249e214cc25b0e6a0a6409046c58b6a16cc04688090d8a35ae3ae8d6a909737e439e824f00a11b165ca8f4f173611be2168f548183032427685e70bc219ec0e3926f0d1a1a5434b80c1003247340908ea1244a459c3a187b70fb2546c389839125be0a3640a89d7193e0a342f88b4f1b122d5a146cae915b220bc74340c9a3ee4e22060c28d0eca014427685e10bce071c010926f01822df45728b530bde2dc40649271085a006a064cd9f0d7a142a060c28d0eca13b42f3811d1f2e1d0c01080c9066e007c40a89d7193e11bc060446da5320062060c5e700a217840e3802101820cdc00f926f06d23ec4116807105ba136c28585730b321b0c36280190a721af4249884b060e11b2237c5e10bce071c937867b101e5034379846f17c610b45608f70851b13b42f085e7038e0084060833724de48946fc86f300a235b41468d8f24f135b601084ed0bc2179c0e3926f1bf2014406083371ad949be375875d244b4c4ca874ea19d424892628c80d18a124ce4998b98a42348445ad526d8cfe2d22930cb8116d219fc5ad525d88a20fe2927c7d724971f6400c524788a20062922c28b092d48c60398671063a51a2022c80b0dea1bdc0228d8ea44b203419a92170bcd16e62dc85b7011948567d58852a4231d445b0520190fa33428f1c7bb172935c61df8f99235635c20b0c1610c513bf677e8a16a3272d5c31b8b66a3032d4c31b8b62a2d737942f5512389da4ecc90a511b847a3b22887c87f195e1242811cb9b14e22e727e7c491092a06349d44f6b96fe1d4c5804a7590f229d27a5cf4b16953ace16b831e9c2b2e14595939f15f9368e9cd926d0c5133161d790169883327c5f58a95198a453a12fc1f304bd09ae106800b04d60d3c0c48fce977b1a9419e8255177a31040e2838b09e648c26c8c6ab0d520062687c03b007a34545314cf190a60bcc42b4cb58ec62a4264bc76b175531ee376913098b3155463d4bcd88d60062550d4c116a128de2a9851283330ec41b240918cb20662047c42319690236048808f011a0062513c3330846464c82949d589da1d8472389479f4253da035cc9f128e01aa4e7c877135f39a475e801908ba3aca4cbc353069e062416a806893270e6c11e8e7490e333ac3e785670e55029640288010e9e3804428936e80c321c46788c971085011e41989ce80831bb4687401d9d9e212a00dc87f1095006600c801b003a446c00d801d003227545138025014a01045e685ef079e265a020c0a5003a006400d80251ed616c498f869720462a84023804100c231643f58a3710321d9c4c992a71b461e4c4d74a37902e1b0c28840a5804a2074052887b1c2a3c3c97940a5803a006400d80251ed616c498f8e9b0d590096052801d003600640209023221e0094891931f0b5216c433d89d51f9617b42f88bcd132e497451b882f1d0e0e446c851578b2e3d82891c01b260d446e2d48f6a935f1e244d740a5a2360294891910f0e96289a891c7430036007400c8047008253dc2888bc5263d446e3a1801b003a0064023902300c22a8439e51138cc623da884c5cf0c2212ea875c5d30aaa3ada776c6611dd9438e5ab863f173d437e2ef81c72a1d4346989950f038e179a85ad1cb09193a8619883351b5e485c75050af8f4a2d9284cc4ed1c3a292c2ba9512a0e7455c39e433d977a13cc12a875f0dd65424352833d2a1a0cec76b912329e940562aa836926d217343384ff587360e945988ae9066250ba7edc8811831336e66d88149fab0efca3649bb939a26ea7e3caab00ca2b2a2b1c5630a453e4e4148b3100ca2c827bdcb2716621ef433f882f10a53d6e33d8e469e7701b433a4f15880629c2788cb9f0cfe2d92785cf93173d3c069ba8b2e9dcb451c5cf949110a53b8e412883d0a8606048bd4ea1838e178274ec87d183139fe59f8b3913ce2cea73bc82d105e2d7a6ccc33f1dc935c69d88072982b1e9c60a4d4996622e2c11e8d149a2308a4039434186823f1a5f3c7670e3928fe3788d9894572dd42f98be693ef2dbc5b58b59187627dc5ba49d19dc62d945b9862f16a924463b1881a915739fc07b883f1bc6134c2eb45dd8de61d8c5154551a97a22aa257c6eb1a922ef422b8c4088db1e3493c410f9016203425d404581d228fa021c0430796013c0a3809901d2074c022810f095e17a4272931e821f01140218d74808b043c021804f0796051c07b8d93008a3e843b5876d291910ee5ad87a516c10116021809903a6013c1e5814701d212bc21d804f0796010c04c81d3095e11b402244af84323cfc00d4045821e013c1e58043028e03a407b8aa1008a274463790c9095e1dac7bd44afa96637e2236c5b30bcd043e0878043009e0f2c0a380e901ee39dc2ee84e5147d043e02783cb0086051c07480f71cee177451f842d021e01cc1119477063a4ad46b887651e15) (ReplayFast.packedGroup 6 0x35d496b540d8b5204647878015019150165a685f115bd4fe62f485e70d561aa48c353f1977e20543a78afca7d316542748508a7c321e480acec120292f1e0278bc69dcb3c4477253b38682358a9abc8b715c54bd63b38bd2a3a319948e852d384420812933c87510d2219c3ee869a9a07340c7b1808ca42f19fc5ae51cda4ce2d3217cc49705f212428a1c4390921438e26593e897b3438c5ba47b58f6a45cc046408997b20222895d17d225505960b2808c9ecb532c7b28b42a2130f04a71500d83ba1b2a044c0190fae022216bc32105ae2c542168b9508de2dbc80692a913b940365a894871729289e0ce8ed10cb203c416c8a2685af2e54190832506462cfc595841d089a27948128ce710fe2dbc806910905ae123480b8ee0a2133b44851500d864a2a7459f41ff90160e2c0ff904c9efb03cc98742f985f2472a7b6c0f7261d37665cb8829228601945b04d7d81ee4d5a4c5c6750a9e1e24a0f8f6c91f7489c8b648b799260f3c45b8b6100ca032c787897f11f62cac6af8f7c91f722dc5b08c9301960f3c7878b7b12fe2c545c285ab11f6262c682c3230dae0e4c3a4900c91f722dc5b08c93019625fc58a832300ca23ec5cc88312766450a47dc3cf192622dc5b08f0f16f601945cc8b8502462afc54188fb1317357457e48fb93f6269c49188fb047a0e4c3a4898b047621c42528d04916f33f41e788b710fa2e5c4408b6f0c6644241e7812319262e146be8b2b1d362e644178323157e2a0c52086d729aa2bf41c98749042635642078411239a34bc4b690490f5e09ac6ec51cd8e9208f447d8923134e27ec13c84a5047621c4a2a498b847a0e4c3a4898aa2130f3c74d8b99162a010c6be8b2b19262e147878cab1f5e2dec5cb8b6f0dae19fc90b90970666105c7ab85f922123ec4a5191cca42f3eec2ce828316a1473620b92bb24ba05ca893c1f304c544264ed8367167e03dc7dd8fd38b3a2d426bec3cf1926260c8848b151fa6535419881192192405c82684751af944268938d5f068a3df61e78cab023233fc9694e6b93f6215a040c07f01021f4a411c7611045044e08991cc83670f3c40f873103664bd497092171cd6004c8844d599ab20d3a398cf7d0e6253e285fd1ed08ae1cf491283851efd2f9e5f38b98995319ec730454196d642fc5ba43d18c9e1a341e88ca90a814eae33d8e2e908b211469e433790160cd419b41bb892e123c0dd8c1ca0fb13cc7ae4091a75601944138835012241f26e4cdc9050d4eae9f08f799ef24eac5c853e19e0e311a73bce77172620cc5b353db95d62b3458953d7860609929e7c79516bd4a9e15e92a6a793006408b85e8a78f1a5c432499d879a26729d9cf07167d4ec68c39278a75720cc5b253a996462bd45b6942516dd461e94c82b9230d48ce3ed87dd003116d62da85b310121764355885d279d466696b84f51bbd41ae43b85b5253236ec49a8697233241ac9194f8590ee31f27b6c5e10bce071c7b68f850d594e7e33f8f2aa72b093c6374c438dd613b47f08c43253221129c5d1df28550cde1988337242e41ca8c5c51d23154e263338cae9f7b006408a84571f7949b69368b46a70f2d742ce8b4ca6f72d6c2ce8b4aa6ef2bcc2ce8af0a58f4b1c5ab53759d5e311c4b64dd99bfe22b2068c0d10119311e6238b3d106e2d7a659ccb316ad316662c8840908b1d842768bdd0b021b12211c8771bb1063e1998423108a0ffc061818f144d4da6434845d00313dce19890c902323b147b951b99052335c4b5883d0c0e100c0a683fc94fb2bac1d18acf1f5a0e4457593690232405c3f291b9101a0cec9628a7ca6e70ce4246937305ae0fe29b9c33923760e1a9b4c459089a2c0c5488aeea02b1a6c6ca42db8dda423416d9014a0e741cc39c530d866a4c3275acebd1d823ad400c4e0b9c1638028aec94729ee17842f4809522b94d8e3b38e1d09da34cc2ba94f6a06b40d4303535da06a18126f0c7691bc14006420900110854d0e378822aa6834a6471a531f81e60ebc1b25015a02a212234ec67f1bd103b6076808c8d371a6c34e531581fa0d92989cd1106c534a694c8d28a61b0ccc19b914109560232983c491092e0be418f530185421e3234ec69d00314a2ea6d947d04024a2a97ec1c700314bce769857b0f154b7e011801f272a1cd4388512ba2560a02962c4e517814aee19983fea54f2024950c78b0af61e3a5e4c7d717914a662da85b3011913061d98cfe897f15542e9447188be11c20f5c3cf103d02ee36b84bf098200bc704859d105e352c3de89e712c2445c42981eb13f625ac197860501761584446895d0f26148a943c7a516b549ee1e68d5ca4c319fc93090afa15e2d82938c46708ca00628fbc7dd1b2147462f185d10e0203be077808c9c330c8c70c50df904e50fa772cee517113d3e8dd849483bf06540ef4cb78b6e32da775c2bd28fd3a863e8844110a937d63708eea9b53117422d80189b1316bc2d6808d101235ce26b93269ad7139c264850892771a6449d49458dea13cc425c5e10d2a1b162f390df0bc1048606085a90241178e8aa91d085331c44387822909b201ca146c0f90cca1742090c6eb1bea340c75040c1818220242d985b5011a35ac27680c901821b142da85b3011a16c4406880910961d0c3b28299024217a46bb867b0d3200649e78d390fb20c1c3db838f1f2e))) (q (q (ReplayFast.packedGroup 6 0x1ce427a85e510da0714a8e411b9c36046c25a811b0f6e292a08dc11b21f6342462f949aa1f7317c08d949b17313a9646e815b0c15046e08d8ea5172e4d5c45b8381109a317c6d588d10bde43ec69294649d4b0e043db8d331ea1046e62f81eb0f763a945b68e1b0702220408d51d18dea1bdc0464ea5909a1fa475285ef21f53a967528e1b24d2014493c86af23a20e02934c99d07013a9662f8e7f8786207a70dcc5f1c35368e5b087bb16bd317e62f87610701317e6d18c5f0f6e4bbc752845b1b21368e5cc8b931a121d6c3c98e9e9a1351345c54c5f8ece49e2629cb89172e1ee45c847b58f6a263e238865728e51ed62d587b50c5a19644c79173116e04749698c490afa1a8c62f8d5f1a11263e5cb8065173216ac7b1853728960cc43db92ed14e219ec6298c488f6b22dc3da8f630a6e263c6d192688f6b16ac3da80651732357c992940a88e30ce484484709ccf01943d28ba1a9222e22499cba1102a275c64f93212472514c499881513ae327c5ef920694f3277c4eb8c35193e373c5ef8e7e88e316ac71a917326b605bc23886291e52006453c8e66a9bf16cc2f085e70d324dc285bc409216d53765918b7511a22f7a618cc3128fa18943148579003130c60b68c309f4716a47d15457901a173a7d1c11919ee40a448d869500310b7e22c83b503ba512424882df063e3b9c7d15343885a0be41b147f1a8a253721b3c36704521fc42e9836509a23e7a1b3d4df06cd15c6072800b28ad143e26b87670a26143c2b89342a9f320bc3e186871d0d53ce7b48d0283330cc40cc54dd90123eca5dbc6ef176d172e2e584339da210cca6e45cb8b9653cc2e754518de25142a79c4d9265d5376768822929ba0da4a6fc80b176e3e7aa6eced10452173438b93e328a151663199458a9b734b408b926f0bc152d62f88b08980b3014395549f8bde4d5a9a9d07721823312933c02925c641ae548910a9d271bcc970487590ea1d9ca4f4d6d8c7622b23e0c7c1296932fe183935290eb1a5c43a84e920d6178243ac87520d632fa43ad49f0ec221d47498019060e1f746b64e939d260714933446590ce2194232869a90eb21d49e354d79ea22dfaa65cad901be2d1aa63c8b30ba54d666c8910d26b133de34c8cf6a6eb0cac9ba4e2b875e38aaa61c0eb028d0dc61b8896ca9830ecc7a34f258c763c92a5dc32319de42daa59c6951c8d52a62d4951ea94f15f42bb8622870b377c08e83850dea1d02a52c6950d320062a51c6e5005152665e185e682272f0c2f385e1022e044c9124bc390122f0c94c548da532179a22bc45508ae006209ac331026933ae8f7861490d71a6c43547cf8f9e06fc3f247cfa80e06fc0b9437f99d61f3c1bf54878ebe02d286bc3970646129278cc323072e104478c8cda9c771d8471d4029a1ae1d84014547f9c0613b4440915d133a014214ccf0f26c60f340284029a1ae00a45a190970dd613b469988450e7a4b7c94c402980522ccc14c8ad51b56529a3dac6f30f6900a68ce9321096e435c990875b19aa0a64014805123a31d6c26b850f0a2613ac9a142999926435a014c2991a4e00a214cd0d700522d0c84b875b0dd61c4414c822904424742014d47f0052275486b547f9426435aa3dcf69011951de25585cea8cb01444ea45dd81fe17729f5c8811c0544fe27693eaa1af435c3b38cd528ca2ccc89f888b21ad4d0e26b859917561c640389342a8db0f0c7875465967e435c7f992f510fa530aa30ccbb276a52aca28c6ef011940ae34b8cc12056398286bd0971686467486b8b1d28a22b5459985ef04de2cda86bd45115aa032ca308b451f562cec5998b350b3a2ce436b836d294e3ebc58390e111d2245470c8fdb21ad518659c8b3f139e480aa28c3cf19564c82391c8030e460de2a27c9cd23ba358a824c20d20922eb2a24c1dd076a1252a20c9ed25d1311ea208c46a5d32d0c7b28065151920d67d592e9109a4e8441a53c58cb24ada9d0c659278a4e82605c6830cfa302c5a254478a5a4502a22d2992192409c1288de48b97172c11080f0a8871a6408b8d1e98071ebc31e8c02895f1d7c2578e20a883019441a54398652036c1a950498ffa20044029048a8671bd437b93c2a86345542e7541f898a1722a06c87918d54f5e11484d5285d4e962f18d8301d54e760e391e8a63f4f5ca638264a5df21bc43352d781e2203a86fc84d21bd26ee03289ba82030194080499980ca2662969d1dd273945ae94c916a945728ac5ce43eb83860faa8ecc0651f05474607891d09b4720346d14ea190623a827bfc5b31e2d35ee19d8d7a998b4a649d24be1866a4b4a519c331263d25162d9894490c71d144314471867211c230ac331198916be2d6870082f318542dc40ff97c24772078c5ad01fd0236078808c82c7058c046416982d2023208ec11d0119039e073808c81d703ac04640e981d202320b7c16f0119033e067808c818f031c04640ff8b5e0232061c0c3011902b6056808c8043008407f4173804205ca0bbc02102f1007e00f81768fcb007c0b9446b866203ec23586ab0d52018c1c487e525de39e2235ca3308d60cc48ec838888d711ac0314a3394663b1c07d8f7f023a3bd4046521b95e618dc5784f7f81f61792519c33101f6331408c90c908d611a490d91df1efe3d9c1308a33011903ee406940d07120e2c94c80fb23be) (ReplayFast.packedGroup 6 0x154204832506a20d541c8860f15263364a748213152e1d8ca4e460f8b76032c1cf90b7152e2a7c66885dd0c1d236e31b8aab0c7e2abc6978409064a17c454988db0b82283246dcda1064a102431b85f115262aac31f8aaf0c5a34bc46d80db141b0d441cb82f1153d236e415832512da2aac03b807500a624c450688db120e057416593a6941b20ac192896d152e294450680551a5e102447681e71d4e0e5c54f8dab111a1b9c3718bad15762adc55989cd23ba12ba6d5c4990db61b848ee8ab3095e2ada0f3c70303cd368631b80011f8d322e31d8cda942321fc66e467780e201b433b4543a53242b223fcc010a86151c23f85c88ca70cc48648a11202d087e032813917022e6410f8652917b132483b85d28e0b3d8c046465380ca30f443d421f8cb2481a09cc0650272087ca6c887a843f087c0328f0b0c9e04e403282f11179087e09c80650ca6305c38293e30b72087c6d086eb1bee1d7c71a932c843f1c1460b93e30ca601948328c8b0452089416c82e110161bbc996816f07fd04e60328b31043e2e2c6d08139173e194c32c8c170e0a4f8c8328c8b019608a4112880b0dde2e7458d8b0306464dbc996843902de35e26d0c065016a456443d413980ca3684376813900ca368437886ef10122e746d58b750bda17cc5ab8ae909ae4c926d5c0650c9e2d5c2f88ae9091232926d0c21f1b4236ac065946d22d936ae032883928e536860328b99107218b443d8f0b22fa1e545c994e11b06081c11482e102024dea645c7050e1d087e3758065043e3684645861d10f5368638293b89917019478586eb22fa08a4a70421f80ca087c5748dab1b4219646458f0a9b43019410f8ae91b4236ae032864f226e36ac5ce513780ca1f9e2f88b568beb3a2400c421f80ca1f9c43d8b9d16061bac5cc87572696276466b821f16ea17d4785421f80ca18b48be8653173e44dc3ca84191726087ca7054a786820ffa3f3c6eb0ebe1f9c7a2916ca8e73c2c8be946d844a53823f3cc9300ca1d7c3758b9d16ae1f9c93151598ed202d2832c7050e31385e43d8b0307422e72382c0650ca619645ba8b571c2e1bac38290649c2f004c60b8d8300ca194ca7094ef21060b8416c887b16062c6c5ce932d1c2e2cc4191946d07fe0ff421c834126de12a48ac8b8aa8db132c0b74c2b82da30aaa32c40727b95136285851309da02d2952c33125653c2e5cc8b9f0f4a2e7c5ce8b9916ea2e0499586ed254a1ba464b8b8b16063c2c6898bbf0be60e84574828316353c2e3768bab28963c2c26b8717192e2e7c4f785a90ef6354433a80710a9e5134110927ea89b44dc507822aa4ff03c491d877b0ba63544028808d00e6139493f4bfd889e4edc2978bfc843f087c080544b8eba02d2a12c4df0ac2159c30253a991de08525ddc80b06422eea034c7a900d105862dc819f0336058429b80d0a7031c4c9c08388a6f72c0c43d8b4516364cfc1d082a2a6b72bcc585800116694c9607585d2a26f44dc5a252f380461bec70d50ed85c2066c03942118766246c1c4930308ae529c2f541718bde541a059cfaf213221ec73f87430ec2032c65892011df204a44e892f324c24c943b880b3293e032c1a287a515662d6c5bb8af714ee28d49bd87bd14e2214c20189fd13f609cc4b98e0919ae25ac06982370f56181c30287ad0b923b8c24e8fd0816729245808b7f172e2d945c48ba11dca167436b89fd13f6267c4b98e0912c202ec4b58171135608dc2e486070c0a1e9c10884a10ac202cc8765325a13232c493c5261a4c204a2979c80b101a3e7ca4284e50bce071c3568aa924f148068a382871ec94266a36932523e2222c0289099240247c4048935b16aa2d945c48f0f0b3a0edc979535b9fe622048f8888b26b630329b1cb610cfe2dba9add4ff0f2a527c5b752f396022e5c58c8b91284a2cba8f8d1f125e64c960658287264a00a2979d2f323e31bb43b394ab0e221c3c11484d509964c348d591f100e54c9687d8e02908b21142768ddd25314bce3b39268a1331d9c3759098a5db2d7c31b8b4ea53b165c26a8512a41f510c3eb920ea4d31bb469a89f90e1e4bcc3c752019e0e48040148eb10dc948063b39200a0c74a644074bd98dda34d4a50870f1da613542658097108e386a43dd2690ece04e443d887d18f521ee934876702721bb438882070e1e132c26a887b25ea2c0c5cf8bd920c62c6c4fc888b15d20e7c1518029050e386a831d26902721bb43b3870f099613543888f9f045250bc43d926902724bd4831526990f62e049348899173e3c1c996527f8aa6142a934ccb125c5482e47d89ba86cf03dc1b351f181da09ca89bcc751635374e68289a697cf03ac2e8487b97ce2e646e98b8110f6481a0e0c1c10fc92f9e40c89ed17ce2e7a6d5cea317322e043b08dab240d43ee44086e49c371e2c3c7857b0a71349e1fc846108be0062671d3a916d533464408ce298bf222c645413982722d5c62f8d27269d317e09c8b931732317c9054c8b9e1e0f0c1e680510a1d317e7418c5e827f1d9c26b881f027e44ca62fcb5717322e4c74e80511962143c8f84139972643ec70d8c5f24fe04e42dd8cb31d3a2e2c048887d19a2322c94e413997322e4c2dd879317021bac8318a131a664d8c27681392a2616042f450fba6562e7c6d58e1b8ece47d262fd137269d292e0468364896b)) (q (ReplayFast.packedGroup 6 0x345c15482ca9117335c415840900ba087c41e85490f5a1e542c789311a5e0c942fc85ff0c7646045ab8a2914d6224c45888ad1192242c00087f71d4e0d541d185708fef335c4158409107a18ec2a4858f12620c943fb888a85d72d842ff8b50858f20ac204832507c24e9c17582c691171c244b646cf8d2e21e4367421f80ba10dc5ca821f10f21a5c3ca8b8f0d9f390436746db90f21f549e34437843e1b6c21b86cf90f23af46dd8018886f087c6978409064a20ac66b84370d9e0d44069806511151b6e6978409064a20ac66b821f086e1b3c1a880d300ca1b6c445c83d0c5a3adc97646db843e21e473446cf90f20d141c883a1074629f441e86cf0d36116c18d849503ba2b8476093ae8d9f18b443c8d9518224eba21bc21f10f220e41a283d50f2a1b6c1c883a1072e0e8c57e8b2b15c611640ee94491f9e124492c831d233e10dc34d801910d6067c2ba86ce8db71e545208a8300ca2d846978c570b1e335c4158409107a18ec36d850c8dcf335c204882b107a18b446d46db8a92163c498882b08120c9436d87f712d91b6e41586e70f461b6a3bbca87148a2f5236dc93115621ddc36d47f78bfa37fc0f293a6843f335c20483d50fee32545b7840919ae20ac41e888b107201944e8821f1e861e547bb86ed09ae2ab2445c40907aa335c3fb8c95105620f4032805d1f4a20e44e8862d07220e5c1d18b2311162b6a3fbc83900ca335c4158409107a274402e8fa50c5a1fdc1c8839707462c8456c888b88b22ad23fbccd7105601945ac8f27145a20e4204883d13a2087c7a185bb0a92163c4988d2f064a315c1a882d3116222b4454890b118e235c5b0879516be15c437687f7155a136426892131c35087e032821e8e071e34150889b07bd1b6e7e883e2843f335c20483d50f4a1c0a102cfdf12d9017602e820519ae087c43a86db0f4a2da44ba8b5a90371ec43d68b7a8e130b4c8f381e680bb081402e88e0843f0174032887b187a0174032887b0e121d8c10f8d2f08120c942d58a0c8e13017410f8d2f08120c9406585ab0b9e004c506470396de32545b046db96de25d45b045dd8dda432a2ebc2a103f639c41ef4205840a0174a6c8f8510f508166978409064a017425b887b1d360e441a880d318ae081c63f8877103231c443a80650b1e24c466b882b10720f5441e82d30c5a15244e890591162224c2eb85d111de2374384859b101a03c44b6931f03ce081415083df07c606b4058815d192a29cc4738b6a80bb017444094c481cb376c54a405d80ba163c4988d2f19ae20ac20483d5107a152407286ff0f4a1ec43cd8f5116de4d5c5208c950c8a2d8445888930f6a242c46e8b2b14a610fc1ca908518ae1fdc16382a980fe0572072ccd71056102441e862d00ba34bc19280e516d22dbc3ca800d16da1da43768711040e086c1aa80f11fcd039607282a9096e0032154ccd710561024426883d0c8a0f5464a858f12622ddc51a8b7b29061e543d68cbd001a235c4818d5f08120f5459288f114a610fc4fe9121210a383c87b824104860aa2072ccb51a4a003202ecd2f19ae102419283450db6032c02e80e50bba126c5b486eb29c2081c1aa888b1871177602e8cd70f4a20e45f48c7481cb017436d884d16923b7466b882b081220f43168f270c8628a4065858f1a5e0c941a283d516961d6c3758711040e3a9c1aa8b5126521eb44e6935f1126086c46485dd015a03941ca8b1e80bb1b6c065805d0e063a8c5a547039dba017636d80cb12221e94697870311020c94204881b0ec64d5c02e8afc9223220436d80cb1a5e1c0c8458345295e1d8ca4a470388120c941c883cd079e315c1a88a61040e037c7068adc8db7335c52887031a5e1024488851b0db60e441e68c57040e29847068a3894c31024192835118ae0d145308e59262d1b6e3818911110210248458a390f4a2d447e98a4115061b6a51cccd70bfe2d2a488c8811a5e24441e7908b087524465a38409064a2b64a65805d06a22bcc1c889108e0734bc66b8409064a1c0c51c8b4716b62944440851b15b242dc02e8b211dfe2bca528c83913a231d251cc70319ae20ac204834507aa28e45a5884d107220f49af8cd113a128e666b84090bfd1c0e5288a39169a29ec5ae93870db71e6c3d787b10b1e24c4697882b08120c947e28bad0db61c0c7e893dd1b1643fa528c82b064a1e9436b896d1fa62d82506c81f0ba20e44790460f9da6173a2c7c58f1586183c5538cd7157e283454f8abf0b1e2b0c6978cd708120f543ca87a515762acc3768a5118ae081c38894e10ed22aac5488c95159621d45574a5187260e5454b90b315252836415840907aa09bc5578c95107a1e5455587a50c5a2aec2d5944f1565163e02b805300ee01e402a80750b1e1c06a7487a5157d163e408860f154e34bc66b882b08120c941ea858f15563f1c2d5883d0c5a1c0400694870ba226060698355040e538438c86ed282d1c0666b882b0812163c41e862d0c1e2a9c55585ab102226041d083a3152e2a4ca438701232a4e946d249818c1e2a9c2c78aab19ae20ac204883d0c5a16ac46dcd2f1301163e3078aa7227a18b43198aaf0b1e0e841cb83a3152e2a7c7d18a928b1f183c5538d2f0b1d183e66b8c750b7634bc31f8637155e2aac46d8ac30196183c06f8c931525183e2dd80cb00f201dc03a805700a6) (ReplayFast.packedGroup 6 0x2e0415c881526960e441d191dd15d20f842d58a3b0937115c80b43e1825a2e7434890c6835b086ca70416582022d140768b1b00ba27640968b9d02ca0f8457483a3035a20521f0c1390b7228ec0808b4501da2c6c02e89d9055e27340968b9d07c22e0415c934b23ba115c8b443e182ca53820d6c2b9035a2e0215cc7511731059609c85b9147604045a280ed163601744ec82af139a20e409694a10a5e2e64785856d23f23b6418d82b900e6059467442b9963604b45ce822505c22e045da93230746282457440ed855e04e44e68101025a2e7415c85b901da088ca50852f02ba01cc0b286910c4903b609c82b90b7228ec15783bf139a20e40968f0b0ada47e49db852f23560dac9cc80ed00e50ae61578139020220e410c89cd1f3e04b478583e10a920ae21f0c9cd1f3e0f8421485b122550f8610c90a885734e8c7c691f8855f04e44e68101168a20e40968b9d16062e64785875703de2c6c15c80b507c2163c3c4878b0a5e14d4157906d03ea126c7fa92b50ae22e02157d1ab0b720aba2c7cb990dda1c722b8ce6712650f8615c8b8b025a2e740808b4516062e643ab81ef163620e478581390f6e4efc2a487eb1a72163c1f086d50dda1bec3c08c4527364c2c59843e1825a2e740808b4516062e643ab81ef16360ae409c88391e164efc2a491d90a5e46ac3f583011a7202d44e6857111322e041a683e08b1f0c0440485b90ae32f8438e4549939a3e7c29a93e70d1e189c4048de725fe528499d42b9827227340968b9d02022d145818b990eae07bc58d8f9f0de60ae42a4880f025a2e743ab81ef163616e43d28b8125be2f822a4c2b90fb21bcc0808b99108e538438e42b9825a2e740808b4516062e643ab81ef163620e4785813905721522157c56d23f20abc1f0456da7761a4c31242b98de61e2c74089cd1f3e203c2dc82b903f61d0427e93e48a9304b45ce8101168a2c0c5cc875703de2c6c379813910723c2c38e849b8f1214bc8d5878b139a1c441a681f507c301cc076816526210d36376908283df01741d081ee859702342e84211866241520aecf9f1ae104e609c88e08203040419f86fb2842283c5fe84510a6a47e2080c21116ae04b45ce9263020216e4165917d068205bc0ae940f1861040620c810085971be429b925313990b1e1df88be8423084437c86fb02de0b1c0ae914d22da464408042c78df21bec0b7880b0f0e14bc8c883fe842308445fe82c70a5e14d48c88c2b00310b1e507920a84230d0419f85372415081618e8072830701cc8aa8d1882bb283c4dd412da4f621ea02ec21f017a2e64096805d017a2e52096ccd710561024102812d017a34bc1928345150600040ae8b6104222dbc163909d03060d3417893ca858f02f45b783d5043e0d14a4b8cd71056102441e8549025a0b4c016858f1a5e0c945a8864b03163e8c9e54211817a0004541815d16c220e41ea821f068a525c66b882b081220f42a4862d025a0b4c1028123005a163c4988d2f064a1abc24d8f2717d2224c45688b10e1216ac464890b12da0b1c37f879b1ea215c44e693cb23ba046410842c791da0b4c10a800b001e2302102c0bd00ba2e545418ae3000205742f88204855317cc5ac420599ae20ac204883d0a9204b4169802d0b1e34bc19283a31e3a17cc325418390560c942c7812d005a335c204883d0a921c244b6859b05a61abc69783510b82192c0ae86e714d505760968cd705a620ac204883d0a9200b42c787f71ad904b6697832508120d540158ea7017a01742c7893119ae20ac5ca8a83107a0e8c2a4818b025a3d445bd881b0ee2224c45888a91192242c2b885c101b60812096c0bd081234bc753805d172a0e8c571839716560c941aa8cd71056087c41c883d0c5a0f541a2949701a60e44498812d10262fa2096c5d110122034078821b0bae4a2205ec58f126234bc66b882b08120c9441e87950f5a152405e85bb02ba18ec0c18ea706aa00ac44988b11192242c0968570830705744988cd70812087c3ca882b0f5a20f42a4858f0c7600b4458890b058e17f447780bd0c5a34bc192896d03ce09a40008e170ad9057605e85bb19ae20ac204821f107a15243d6858f1a5e0d140ae889b005a060c13483a10dca4164357864a8307057444d8cd70f4a20ac204883d0f5a1e544988182835b1bb4a70415d87aa0d1466b805d043e1e944158409107a18b405e85bb1a5e0c945b18b7d267e521c4c088c2817b335c2c7805d035a291410f8b5317b6240c46b882b213a2e744458409107a24c46978325000202f41aa85c101b605744b682cb07c106b64458cd7043e1e9441587ad08121e5441e893111360aa45ab8001030702f40c193a7058e079420a8906817b00b466b87a51056102441e85490f5a1e542c78931064a224c458870911ba23bc485896d042a0b1c05e81ac8553226c0168cd70f4a20ac204883d0a921eb43ca858f126234bc192909d17b622c446b890311de0b1c0ae83510742085400581ad83ca4f7a0aeccd710564274204883d12620c942e080db12da05740d682a89137335c4158409043e20e441e862d0a921eb43ca858f126234bc19283451d4e0d541c883a1074600ac0c58a7d112622c445688dd1192242c2b885c101b625b4154843905962a3c9a78b67264627348ee8edb14862e2a165c44108860b2c54042a9a10a)))) (q (q (q (ReplayFast.packedGroup 6 0x1d403b805500f2014c02b8067157a023c561874f0142028c0488ac7013a2a6c1d087a50a9207bc3ca8bbf156608cc11e8aa31576277c3768a9f08c60ce473187f9071e1edc3c58789237e0aec2bc92fc813b023c5618091158e2b2c2c7808f158609a443c809d07360e9454f82df152502760478ac300ea01dc02a807900a6015c0338abd0e9e028404e8795177e2aec4ef93e111fe175a048cacb00ea01dc02a807900a6015c0338abd011e2b0c3a780a1014621cc62e8a9b07422efc4ef8e6311fe1fe40d687b712722a7a047c27b158e023c565886f00ca0dbc04887b702364bbc13a8843200201c4625878d07ce44ea13ac27b158e023c90e8aca812309ec563808f159621bc03a807700aa01e4029805700ce2af455f874d114627147048ff329d21b5c7008f85153d023e1b78aaf00ea01dc02a807900a6015c0338abd04f62b1c55f874d04d221343de88a31382327c0478ab3213209d497a8aab0122187e33f943e811f01d403b805500f2014c02b8067157a09ec5638abf0f7a1d3445189c1193e271470482690dae352c7008233153e023c54d8a911e0e2a8a047c08f14ca2a8c21c883110a90dbe13d89ed158d09ee1b788fd04f62afc2b6c07500ee015403c805300ae3c3c2b6427b84f62a6c03a807700aa01e4029805700ce2af455f874d014202741c883b10baf09fc11e8a9e86df2afc03a807700aa01e4029805700ce2af43a680a1014627143fc811b0f7a273c565427b957e1e94559876700ea01dc02a807900a6015c0338abd0e9a09ec103836f138a23f40d690f1153d0dbe55f80a101461fe469a811a84f72afc3d28ab30ece0d1403a807700aa01e4029805700ce2af43a682690142028c13d88fd138a1fe408d87bd1596019493441ad80ea01dc02a807900a6015c0338abd014202741c98782827307cc8644067957e175c561836f0272202c02a807900ae01dc029807500ce540c373875d0359175e09c880b00aa01e402b807700a601d40339503157e175c30f4701984a2b2a313c4c90b9d187e3c9879515662b1c3ad913086df04e41b78ac307222afc033805500f2015c03b805300ea540c2eb908b0c4d175e43e8795158d0dbe1d0839b15360cc454f413980ce015402b807500ee01e4029813929d2015403c805700ee014c03a95030f262afa13dc36f214904e627681390eba1bac103826904f62b0c7f0873d060a211412f427b957e1d7437587570142027439e873904661edc13d89cb114504e62eb8ac302722a6c30f8abf00aa01e402b807700a601d403395030eba1b9a30fcabf0742015403c805700ee014c03a80672a06187c373c07900ee01d402b805300aa189e3c994e88c3f1bac0d645d780aa01e402b807700a601d403385d72a0504e609c8ac30786284a2ebcabf0f263834559413982720e6c1d28a9f15260abe15791b3155d04e6408805500f2015c03b805300ea019ca8180a1013a027c09c80d30bae53a43aa86d90ee627644ef89e111fe235413f861f152603047c4812e8c3f08cc07b90c9154e2a7c2f68aaf227e2aac419859d12da0cac4ed8aa28baf1bac090875d01e6420c774413980ce04e480d8ac68273015403c805700ee014c03a95030f2a2afa033c13900ce39fc561858f0bae1bcc4a284ed0b52391c9a292248baf1bcc06084ed241e34f22c7caaf055f17b42f98aa705062a4a0d6cff90359019e0338ac700f201dc03a805700a6015455f82af0adb1e94a744549814202741d08c28855f0abc09c86f30e2110160c687ce85870e843b942af80f201dc03a805700a6015415794e9157e019c2a442af953609a44fc82af02721bcc38742af840e019c5638abf055e2b0c3798269080a01940768bf7058616ac8f842c3a5c20b0a202c6f30f161e3c3eb8ed285872a4455142af874206b63ab82af14d1019e09c8067156634d463d820710fa2b0c55f8757035a2a6c1d08815055f324485241ad880a2abc2168849086617b455341799a6a2f6430f82c280cf04e40338ac3148e46744f683cf154e2abc2f78a9280cf2afc3a986ff04d205e40d6881513be23fc62d8066835b0e8462d8a9a82f31bfc379826910fe06b41c883a507360e845498a9f15363df4198930f085a212440780f706c605e47d88c4f0ce106b655f875302721bcc050809d102a277c73188ff114632e413f41398272163c56141398ada0abc1c8875d0de609a41d2839b07422a4c54f8a9b085a4c3c19883631d8a3ec409c81ad0e661e2a2c7c56d0b1e32c454d458f855e0e4c1cf8a9f0eea2a4a2b6cac700aa015c03a807700f2014c3ae8700855f0abc3b08ac2855f15b44ef88ff055d15c608f91e88adb015402b807500ee01e4029875d0ee653a22a4c7a5158d0f8626485d285731bcc15c42af814202743a1827f04661d7413480670de60abc4068f9f057313cc3a085e1273a179a157c7430142027413f82330eba09a403388110de62f2412e8aa7018217b455784ed2886492c3a0425d8de6432a0d6c6f30e8247a41c541398de61cd412d825d01d23bcc00c4101a07a0c42076c12d173a04e44e680ed10121bec0808ae9035a17cc5ba85d1278632920d6c10102cb2ba409687e7173904060968b9d01da1bec40482af027227345f38b5709123c0c93140ed855e04e44e68101168a04b45ce80ed163601744ec8165035a) (ReplayFast.packedGroup 6 0x1ec52f83a31d9229dc2f985f114e629ac3b585a90fee135ca7885e280f701ec2f985f114e629ac88891ee80f70eb4198838923a6394408f80192532047427785f30bc21a545394005807a00ec3b18a87000a297c541807d14ee01ec43f887915162a3c41287bd10f621144d68c35072224a44ff885510a610e433d873b14b6089c6048a6721ee298c19886151986474c728811f263a36fa39dc3a507361cea03dca73000a297c3b1807b150d087e2f98a5680fb001452f8763150e01f4541887f103501f6539807b8bda17cc535828314ad00de2f68a6a800b1d8c543800500131d2c54140078bda29ca002c037151e1d8c543887914e6001440a85ed0be61d4c1cb83a114d6295c5318a5b08b2488c8ee4005804a00dc547806514de21cc545882910f229cc3198a8300fa0024003807b000a28144ec89df19ae25ac10f8c3528b21e5479391170f5644a444988011d491d4e01b8a8f10f229cc3b18a87102a17b42f98397074229ac52b8a630ea6296a01bc763150e21bc1c883a3072e0e8452b8a6314b600dc533889b151601744d3887b1505228e3b58bd290f700f401f887a91371d8c543887f14e617b4535888b9c461d4c27291dc90f71d2ca0c486f950621163b18a870f0300f401f874b0f7a37b45df476395061d8c53b87a50f01206e3d28a8a8ec71d8c25b8a5b0e3600f401f887d151620944408a8314e61ef43a6872b186a27fc429867f14de317c065478190fa2a2a3b1c877151d1cee52b861514c51c0665382251da115b623f8baa8a4f2a2c3d28a76896b2a0c53b874314b62fe41cf87a514ae3a0c545449d8e2e1216404847f8de21bbc99242af893a252c4ad82ae853f00943438689102a276466b85ff05aa18dc2ce896b12e220a445c8bd1129a256c14f805b031206042e4860b093a0abe291879b09890a7e01288d90b3a25ac4b8847e84630f5c42b40a3962a4f6c58840a1866209548f083ad22ea3634a198364813f2ccc5a185ff16690246a208079951a20dc5b240778e861c3c5d14075857a0ad40b4815f0a5a01ca033c1d321ea026202bc95f0a450156242829d053e093c11840538ec61bcc3ea85270e76093c37987d52532364425a402580a62b1c0338a97004a2b0c1e68abf004a15b4561405380ce2a5c0128e9d1585009602a805700ea01dc03c8053012253a40128751157d009655f802500aa015c03a807700f2014c04894e9102a275c5f589df186a1e043db87930f4a2aec56380a1156e028c01282af153e027c1198acb1cea2a8c20e87b70de61e2c15a89ed0e01028e04f8067152e094c11982af153e009405184391f52114c55140a3813e477c43640a180aa015c03a807700f2014c04894e90f021edc04f8233055e1c6c6a58acb17f61e2c37d949310e6219a048c09f055e009403c807700ea015c0298055157e024455e874b01422aec3768bbf13be398c45187b717f61e2a050cabf00ea01dc02a807900a6015c0488abd0e96027c11980a101461ee44d287b281231ba4553809100ce2a5c04f824f10274a6427694da8fef135c6c48d508e7f20247ff9298813f019c54b807900ee01d402b805300aa027c55b87f729d21cfc3db8781157d1fde04f8ab700ce1ccc54b4781804a1d445da8c9911451cce3758c6e8e07362447b4701a32e495204fc0250142027c051870115462afc3a58bbf13be278473189910ff21edc3de8acb1f8e114c433886d10e621e433d8ac7155e18cc35d47018e022b1c55f802500ce2a5c05080a30e962efc4ec89df00ba398c54d87f90f721e9439947018f021c042018703195d1e064398abf0fee2b2a381cc4b157e0abc54f832b004a1d2c5df89d913be24c473188a30f6e1ef43dc8acb1f8e2aec41b87028e031c041578a9f004a20c421f87808fef009405080a30f7a1d2c64d8bbe8f0f058c0394783a39203d42f1471d83ba0ecc3b58f03009e3d24a5e8115253a01cc0cd819d1b8e00642ca8fa120190abe38e91dd101a0abc9628a930be22a9c3bac4c91aa222f238ec067152e0ecc3ba8aaf0e3a019c54b916907120e1c7288a93023e09446f285f1263a2a9a38ec05500ae01d403b807900a6009421c844d08b22a8c56588310e3a2af43c0cca3157d1c7622c8acb08ae10e40128067152e095455f871d102a277c4eb8e63193e228c01987b715761bcc77e477580ce2a5c2f68aa7269a1d4e08c916918ca40a42be84568dcf1daca3042af80ce2a5c1578a930be617c45578aa70b5233dc888801908ae474a1f3c6e707cd1cce5598abb0dda33ea2c7c227035900960128aaf0722019c54b858f15360e8c1cb8a93153e17b455381191af64a645e0804f09ca530a2c7c0250b1d1c760338a970ea21d2c5598ab7095f03fc25746e7a156086407845d78ed6271a1f3c0f72156088c8e4402580ce2a5c0128a9f072e0e7454d8043152500960338a97004a0f9c5498549809e323a1f3c067152e0e8c2f88a9b154e05741b7c5a91a3500964088067152e16cc2728cf71782178454986950746009422b91d3153509ee18e93d0811f4774264945680cf023c5618067074a2a4c1cd8a9f07420abc54d427586724612048c5f11525019e048807500ee015403c805300ae019c55e808f15861d3c1348abf0f7a228c4e28d1327e106b6198842d256502460488abe813b0cc486d40919596)) (q (ReplayFast.packedGroup 6 0x2c0ca06887906e719dc98342d586662bbc1a282f71602167431b82d485ef19eca4242d585aa2a5201ecf9f008620446b08b0115fa0c3c265803c8137010c2cb91ab05ee2bdc1b98d6101350dce2cb804305ee3d5c03991ab0b2a07741e08373092e124417c831906d6006442180f7039219dc9e043738d86521217bc3c103ba3e7c265880b0e2e1c3c1ae8507029500f6405944b0e1d00ee02183c105062bc42f68af503ba0024580803d15fa00ec34686cb0f4a165c57b82f1a356532201dc04305062bc42f68af503ba00f400483c100761b2c2cb91ab0136532457b42d5804a2c044148afd143227f44fd897319ae25ac41e87ab0c0e181416a818101363b8c4568fbb02b2231c4a684a701c6507a01dc04315e62bb41418af10bda2bd40ee803d043e2c0c0048b010cf600ec021828315e217b457a80091602077401e8afd043e2c0c5799377243619ec34c869500320bc41e0848d05f60bd48f2801905e220a45768f330f1a2bbc28a935d15290bc64148439060e0bfc42b89fb12d61e543028afb0a2a1e3214cc1dd07821b343a98c6b0d2a165c00c91ab2999087e43c86970d9900f6021828315e217b457a800903ba0f0401e8b0300ca318c43c86770b2e46ac983403d80860f041418af10bda2bd457e8009160200f4328917d23561e9457b822906c500f60218aed05062bc42f68af500122c041e08afd15e619dc01e879515f6026c57b86ed06c60d94a1782210aaa153c94c946701d1042e404836329f63d64116403d904a18b420191ab082e17fc2a78aef13d20cac21f8db3193e24bc01983df0f6e4c0457d403b8806105c2ff810b15dd00260ee8043078221fc9a14007a866282a002c29914ee001454587a5150500160028a7b00121ba40034009801229cc50880068013001c0048a87007600f452d83a507420e6c52b8a5f1eda298a01ec2f1007a0dcc52b403d80122a1c0028a7b073a0e8c5318a5f085a028201dc009150e00ec52f82f71a1e249c47f803d14b60dcc10f403d94ee0024543875517f100ee0048a8714ee087c216800700122a1c01e803b01ee4aa4987832114c60de44948a8313c62ed21b9c005022629ea17bc009150e001c2d4800514f617cc8568a568533001c00286e914f5001e0048a8714d60a640028a7b000e044c52d400780122a1c5358007053317c452b427f9e364772003c00514f6002454380070eaa29dc3758743007313b4699881325be1cf2003c009150e001453d800707360e941d08a6314ae297c864803784b6150a003c009150e20541348a6b006e298c01c8a5f04fe295c50f8a67000e2a44547427f801217c45434039806e298c01c803d13be23fc13e820713b2335c004800514f60eac0d68a8b04fe29bc7b980c084ff0cc45358dcb0bfd00de01c803d13be23fc13f830b13ae2fac0038a8f14d60024543800514f600ec87b8d1506f6299c52f8439082e17b40608a73078225ea003c009150e0a6452d800714c60e6c01b8a7315061d5c40a8009150e0e6c01e803b13ae2fac1bd84391269001e5358009150e001453d80070d2e1cda01bc009006e2a1a14cca6b00122a1c14c800685e300143b28a7a8533001453d869703ab13b43b28bc317b9044e3b284ed022501f61e788228013001453d8e0310fa0024541403f8ec2324c71d947e8013149c004800514f61d6c40c8881079e0a62004c00519b229ea002c009000a00fc3a18818807f001401e803f05e21b5436f86d714fe29dc03e872b0f6e075417b8a8e85e300240029117135a240403e82f106e6296c25a8bf9073e3fc452b437385e2445c4d6892900120dcc1c883bb1a1d0dce004800510390bc6004800514be0f1c0048a5f222e26b40028a5b05e234dc53142f1800a00244658a571252240401e803900760e641bc827d0656081c1b9407d935a24a44808009000a00f401c803b00fa297c6f08a5b05e209f41038d3714c60de419583739df600a2178c00506e6002203ec9ad12520024002881d07220edc6874009950e00245478a830e960bc403e8a57102a0e742f98a63002a29ca03ec009151e2a0c3a582f100fa296c9f883a10736297c8478a6285e3001401e803b007e277c4eb8c3517d638cc394872b14fe200c3db8eb510ce298c21c837c80fb00245478a830e96001401e803f00fa277c61a8e330e521cac53f86d50f6e075643288671db2364203ec009151e01f4531811900f64a642f2891b1b2101f640a83970086297a004c00914c62a0c3c0839707360e7452f8a5b0086295a03dc3b91af5002603d807d001229cc2f68a6b0b52388c26b84e522be4c92004c07b023235dc004801919ee2034762400980f60bc4537882f00fa075408c803d007e002424d88150cf6277c8138c35253234749ea94bf14fd126e74382f78f7a2a0a03eca7700f601f41c881d514e617b45358e2309ca13a48ee849a83ab0e4408c80051aee0bdc0ea869902921b4427f85e885ef001400c845724560bdca2447538d324f0203ec03f007a3b2203dc03d007e295c03d8a5b074a01f452f85f30be229cc53585a90e763b2453b473b851a135c2f185d30452514438b407d94ae0e943a78a570be229ac2d485f314e60d1401e803f1d92205453b89d913be444c26b88f719ae30d454585d31aa218b463a911726a641dc53386d519e901ee52b803d007e) (ReplayFast.packedGroup 6 0x1244246885d063246ec03980f3034247ac3b791091ece05dc25340e5a28e204478588832286215a022c045096a46ac01e80b501ca248227fd1b700e506be7b29037102a275c5f58c9f13be30d44ec904f05923dc205ac065001200ec02183c10246204426e84ed09ca02d47cf84a72956125c61581ae892f3d9424b44b5808a00f44088065001200ec02183c1024601c444180e5260e105c7b2892109ba13b42728497094e02d4a5544a781d212240a2449b8266179a24bc025000a40dc40a89d913be275c61a8c9f17d6373c245832b17be2a5421f82c9094a15ac0058fbe89172cec59c911b15dd0b26012800512620cac5ef8a95087e453c7fe84a50ad63efc04280b9016e242c4b68a5307ca0b2486c43e9826e179a1ddc1310bcd097ea4285e902620d920d7c333082e13942748019089e51f45fa82b702dd01160728921078200f402280e50b620a0c2729489238e06ba072d3030cf6019401e881111060a0c004803b0782097c072841706664cca072c81100ca3c2c2d88f650776536c2f393210206039212fc03d1022220c785828300760f0427684e51f3e097c7b283bba80627f46898c2d1029097e20b9332808b20442d88283027604c469680b5008a251c27280e929565222022c5b11a5a02d42f48fed09ca513407494ab1f1500f6004803b00860f04408842d008a01942d8803d03a6097c09d81311a5a02d41dd94851aea17a41b1801909ba316c536912708fa122c7d8903717ea125a1ddc94709ca3d64074425f885a20e41b58d8f14da3e7ca428fb117ee14ea01ec3c11022097c6c7803d2909097e2168811007a212421683c1290a0d8c2d88c17043a3c5c074403d885a20e41e0853b260636f401e8c170c220c641f4848c808b010c1418c5d001200ec04d83bb085a010c1e088111b1e0d8c09d81310936025c2748d7504be3e842b985810a161c343b780450e81126e1dd83c11b1e04c4216836303a6010c62e800900761ab400c85e91086137427684e508fa122c89380e9044207d481b9053092f0c2440a87b714f10f8604b91b121690eee021828318ba10b4004803b07822044424809b1b1e0d8c079867100e2154c2aa854f07760f8424d8f83092e2bd45b58b6f16da234495e449b83f203a4377822c892f00ec021881100ee3e0c40a8e7713be275c61a8c9f092e137427280e90442373ca1f867f2431125e284876f04424a6425d80e887c310b402183c1008a34fc2768e531f621d043c78ee7078f546c24643bb812e13a412f85090a1604cc6ba8581077608b43b781f90e810eee110870b25323e04074409b9022202c406832106663e7ca42809b09ca19ec40a85e713ae040c08b8c9f17d60de43568233155250a42c189f7111e4a4a17bc0e906c90bd617a8eb285ab2a3441e423187be0f940c0912082ab10e44289061091900f62278bf505ea1232004c03d00121a340aa4009964200240aad48507750026012803d00122cbc16a815500760bdc66d840306fa2c7c2ce881513ae327c4ec896b19ae28841a2867b0d2e18143038b3104623b8a1ddc03d00122cbc16a815500760bdc66d840316561e941ad8b2486fb0dec95442f780122cbc17b8b210c6e0a0c58f42f7807a1a34a4282f6807b00245978b23007a18b43198f0120d216ac590403d9646002459782d50076055466d840306fa00f216ac8251f25055602182d515d900f60aa8b22801310b401e92a9163e17b40048b22807b0dec01e8b1e86fb0dec8804155a552440201dc28300760e6c0aa8ebe85ab1d5c595415585aa07741be815525523bb48d5415586fa00ec1cd82d502aa2c8417bc1dd05e246ac004835b24710bc62cb86510d950556178803b07362c7c16a8009165e0bdc59886370d0e1a2491c8005004a0df401d839b16561d5c16a8009165e0bdc59888250d5e2884021835b080646ac20b883d0a7e13546da89ef13e227a469f8e091cc6327c4978b271d421ef444a808517a208dc3d68969121630042c681550ff21e541388e3727b90d6e0ee83c106c60d94114822101d250bc94c86ef098e13942cb84bb0a9e1b2a178c03b07362c7c16a8009165e0bdc59882f106b62c82178c37d00760e6c59582d500122cbc17b8b310782204489f8b27247202d43de94ab077618b4806859705e10eee53884031fee0d9487180e886b70d6c595437d80760e6c59582d500122cbc17b8b310cf60a0c58f868d16420d6e31b87a5164a0d6c20191ab14e213543de8d3f164d0d6e1e0836306ca08a4110942f253203a426a86ef09ca12ec2968ff685ef0b5400481dd00860f0403288790d2e4414366859723564aa41b942d580760e6c1bd8b1f05aa17b459142d580860ccc6da82d500760e6c59582f7066e1d7481042f7907248e45938b2b03ba20ac1bd8b1f1f3e202c02183c11022132c38b870f06b20d7417c80b5029621e459085011662167431b810f0f7a1454a42867b26ba214a16ac03b07360dec58f8b2f007b10b42f68f55164500ee021803b007a2bd41bd909a81373e7c4058743066e3c6c81b403d9f3e0ccc406804315da0f040ee837b15e200f420191ab085610b41ad8b01028a417450d8b0301362bcc32892ea81370ccc57785ff13d2327c17b8a94807b0dec0218aed013600f47aa82d486f73e7c40680f707c10b560218af303ba0f040918af105aa))) (q (q (ReplayFast.packedGroup 6 0x281a01ec7650de6022201dd0472785007e0378e1a8013007c01e9443000e1a5c43c8d1f238a2192003c01f007a44fc2769443078211bc14180090076010c8a38045080646ac20b8597000e347ca2f81030c5a155469f850925c61d0c40a8cdb13ae2d0c5f5914e800f44fc8a384ed0d2a49bc00c92e30136179c048880b000d02463628743102a27644eb8cd7193e2fac634809e808b007c01e913f08de451c2769443001200ec02180450cf61a54937801925c6026c2f381030122202c19083370e86205474389d70f6e2fac72b8740812300f427685e70782024204dc67b10124a64912810d153102461b29433101d01162769443227e0f040ee8043290a178468f917f01224a641b18f57043a1f947d88e5307fe1d041f08ee723d20f1a01ec01f08de077401e868d0b620bc48d580b50bc100f61e0801f08de0774141803b0086204401e8417066604ec43c9147008a19dc35f8091021640dc3b792e3102a275c64f92791e5e0c7c246843908a2215400c87b727d236dc3c44045803e11bc1e0803d082e04ec43c914706660774141803b0086026c2cb81af12761b2c40a867b0d2a27644eb8019193e113c022848d16ce2e7c659919305ea46e204dc01f08de0f0401e8417027621e48a3833307aa0774141803b0086538c81b92e31df220544ef89d71cc630d464f8045201a161404d80e510aa2e840aa8ca317d90556002903714822bf45b08b8516f608ec14f40e5a06e05544288e1516f5026e19984170782215c21c84ff26720fe2022c67b0d321a5486f885700320aec443403d803e11bc004803b0086048c07291ab007a011440a89d717d6026c048813b10f24b8c99084971836453a09dc46f03ba0a0c02183c106e60a6204dc6bd0d860a62048d48506b501160ee804307821d0c81b94ab1c52129a01ec01f03ba010c1e080450e8640dc283803c808b00ec0048283003e11bc04881dd18c6026c07291ab00860f0440a8045027619ec80694850cee13fa022c81513b2335c04d8cdb05d6027c8c980452399039600f846f0122077414180090076010c1e0859718c6026c07286cb0cf606bc40a89d70276327c66d9403232506be81b84d5007904ee4ec89d712d6327ca018b0316ce2d145c58cb32326181c19583d726dd039601d80090506007c237809103ba165c631809b00e2204402183c1024618b42aa803d19b6100c983916f290a0d6c3b794d3092d026e5cb8b4317122e7c022c43f194500f63a190372956142427284a6803f0a0c01d803d008a007c201841700f2039404d407980f24ba2072c03d008600ec1418045003e46ac20b80e509aa34fc61641338e9e2e12072c40313a204cc40a89d919ae0b5404f8b65106e0392099d0790bda3d2a072c4030137274466d92f6803f0f04072801f09ca4f3200fc3c101ca0dac00f809b0bce04cc9e684c70a16152c087836281cb007c04d8071050600ec02183c110220394116881309aa04c427286ef0976152c29680770a1620544ef89d7186a2fac99e849b06ca179c19081030bda2fc2098cf9f05ed039600f83c11eb1007e04d806f008a00f414180090076010c1e081231012166c40692990b660d8c1b2822103ea039400f81d304be1f9426e84ed09d20ffc00c8497206e116c436881509161f749ba89d8803f07cc0fa807100de04c409d845d022e497400f81ca8277204409d876f035e36a4184848c835f13a46ba81331bf104ee2768741238a17a2098c81111060be2072d29903e607d4406880902462044098813b077607843f283ff01c904ee35486ab05f221749d841318bb24a640f085b3101a2024091881103a604ec3f28df907fe03943548d9108b61dbc2da918881cb1ab42bc858128521e440d7409b8782026c406929906c60874a17409b808a039418c813109b6026c0e986ad07d23e8204dc1310bce136c098804501ca0c6401e82830cde010c1e081170d5a3e842b981330a120dac04d80730a020684a5584cb280d026e1e0836b008a0a0c004803b008601b416e82d90f9e123404d83ff2361136e2f08131808a039418c803d001200ec02183c11022137427684e509d2136c29381d900e617940988489043a0daa293c8110782048c25394ab092e179408b8019089e315226dc3c10d5a074c1ddc1c918a90c6614183c107761aa46c886ab0632076403985990a4e13942ef8f9f255605d429d813b01d2144ca5584da8a773e7c1b5821d01a1149e2f38137128d0c666c8845b0d520a0c02183c1091a0c642cc807301e605141b585df0a121404283d4ab0996129a280cd5504590eee1418043078217847b78f7f0bca13a424480192956116c26d85990a2604dc246831906133b9c43640e5808a002401d80430782204407281d900e6149c28381d900e61d0c02183c110221aa46c8831908b6123c42e88150b32275c5f5850106320f040ec83bb0bce0b64114821d020604dc3e783090912142c5f1823317960de419592e48a4f074c3a18045007a00ec02183c11022451c40a89d7193e3c2c44185070cf61ab442b84e908720eec16e848e8a0f097c280c4ed09f250b43b743bb87760daa25ac7cf0bcd03961e080e509ca13a428084a70292052c08b80f3003201cc18c821d26aa1232072c743008a00f4141803b008620544eb8c9f0bc219bc1e088110cf603946c886ab08b6) (ReplayFast.packedGroup 6 0x2cbc23d8b1906462c041c98a0516fe4dac0f58743138e33f487d8b43008a304c36a92c905724b82022c47b138e2e7c67e90fb168607ac28d8b73102227ec39881b3228e3c4442987b7108a4b844e084f300890ae6697835301a6174c5e58735057124062d4880f068213443ad8999120128164e3881a940744fc065456d8b52135c2b6481b8ece335425b881a93ef21dc7f949eba76a41324e3c9c72935278e3c589cb85fa281a4e3c767139e49e24e2c1f304c127062d4920525c112ae37784ab0e1d26ee19a8e048f3f1eb412f46a183221f3a287c0db01c21dda27bc3c120fd02260448b4088fb40e423e9362831f10b466e83331a8a2a7476882b52342063c23c8a271b1d11f63de9216828f3f047d58b4480ab337490e8a1100aa2a7420e8ed10cd619644c082b5028e0d04075848907f211f423c8144828f16a426484e50df2265c899879f0a1e1a842854055828e16a402a8b07167e26ec27284f6937726ec0758981134926ee90e8b4527422cd45088b370cfe20bc8ce8b410b5217444c0848918f22cec3de8e8707424e4c577499789de3bc227bcbc10685051e1ea93a1142213dc1e5804f134a26044cb86f901d612240a349a590921acc65749978cd626043cf89972266051c2648488932f03ac2728e3089ef487450886e481eb03d44ba44eb9c8e13b4351922480ab46743a18067032e0f2c021805485230ecc13dc0ff04aa47f2033c6ed1a6a1c3c26c84d1195e4f1470d884905b23b4202ac04f0e86284466e919d174638f402a82910a2635ac28884d309d6006403381d3049e09ec8d48f4885230a4427b8d650c990a467e186f3052253da4c5c66b1da219648c691831b3126063358ed10cb20acc9794591874216424bdc8090ba125d61e58d7e92970ee4088838a928303c42e845918eaa084c6564149836e06fc0a4424d809e0ee4126801904a2250403984d30a26154c2e74115822a2f1a126c04f0772164403980a90992250412681112985250614d82dd0539164626985910a2524ce2748018925f23ac4e788fb243110161db8cff089a101421349218f860c5a488c2f70ced23ae4888cb1025a2444490935b102223aa488c91116c924864888e9d16c9244621d88fb896e23ea35bc4450d6d23ee47d8ff310ee4262476c4b111d9240637685a90eb64ecc2d784d11316067489948fb9fe6220462f41ff8de21bac0ff48f193f236e2476c4ef1f0523ae7838b6291cf4a9c94c410f821e0d0246ec333201510d60ce843506c9236e18488f30489235674884d91ae1232e1cc8c26803732bc00d48c9995e4a3a461d1dd023a41321e4c3c906cd22ae465837b1155143e7f186ac827f3a74758850f027e0142380c76b0e0123063b587010fe522fe07885d491731aa488641ff8dde04440ff48b580e23cea458c335251922be10c9366915b0cc471548a9878a49021b3c0f706ce471c078489b89b232ba44ac4d1068104fe09f850e91271bd4958489189ae154c7668ca6911f344495a488d88d22f3207cc0f928a2470c0394639901218e40784889844e1dac653488789ae1bb464b8040910b071c6d7487b8df61e3a422c11b108921be37786f101d11a963db86a50701219604b83b308ae348a107c20f081e237a163c219058d0a06199844d082e0eac9528bf5070e0bf4726416b8b564c0c0b58e6082c305840b680930b564c0c0b58093260639820b0c1610b5614dc37c88fb050121765c78b130f3b0e5c59446138f3a1842101cb9d170249945c5416182da058410183411daa35e20b0c85d068216ac0e481c70c260584140485d8b560d0404a8dc10392184c0b68d80908b478c5c7416182da0fec6bc852f14b20584039482b8f461e8411d460d8c1a182426d86350531208e7d68aff1cda2cb21abccd306ad128611089da80af25ac66b89d10f2a20f430386050f5a1eac0c084a10ac2017c02b481b98be42623e6c52d0f111f064f58b4c8f031eac3bbc31904751d8e17b823a8ea70c2c8c8848e804b00943bb4709804a1c22034c0251f6d00c60128068800b001401280308e6f001401287c08e530094002918a8e1700140128d668d7b00940028c028cef009460a426b804a09aa02cc025000a0162325c005004a2fca308c025132d17660128bda8a1b009428645b5800a3f222d9c02517fd104e01284128b070014a2a456b804a001485e4565804a001492f455d800a00947e8453b800a3f7a293c005004a280a24fc025000a127a0a7c025000a053a167c025000a0b3a283c02522f51406012917889ff0014012856489b700146ff44c7804a40ea253c0050ab9126e01288ea892f009465e448b804a2972237c00521711176002905088b70014012915087d300940028fd887c3009432543c7800a38e21ddc005004a3efa1b9c00511210d6e0028888863f00144464319800a221218bc005004a2f42184c005004a22e217bc025000a22d2178c005004a2252175c005004a22ba042c005004a021216ac02511250a7e01288b080bf009402f4299804a22b212fc025180108ee01288a8835f0014012894082ab009400287cc827700945eb410d882e4972085ca0f0a9e4bca072d1551d6d02d69e98b40813f0c5c5c5409b973a2d045c38b7d165a1b5c7dd40919062500a044cba3172a2e1c5be8aff173a2cb43de823d087e454a022c78b2802)) (q (ReplayFast.packedGroup 6 0x4e656c80f71afa04e49854a05925e2d8c5008af3074a2b645ac824d072217b41b38b469407194c08c8ceb0c2a47b494c8f810bd523563d28b5b11aa4f3a500c24d125e2d645b1804313ef17cc56c49d58dae0dfc35e424d925e2d8c58583a1072e0e8c5798ad913aa2c845b0824d0ed64a1a126c0f5022a16a4126411583a604524eac92f16c60e8c56c839716420e845798b4700f6046494c891b13aa529481349d5925e2d8c4e3c5ed16b12206113888119f527068d98008933b30244e08ad91f3623ac4ce8b46938324bc5b185f1168e16a426b828d0bc6495c9e748a1968e17c456c44158dc60c7a166c92f16c62d9c4eb8c9f1072451c5f583231ffa435c5ae89d919ae42744ef8c3511fe28b42f8841515e61d3c107823d10e20bdc450890d0476012c3d582cc882b275c4978b631072451c5f583230bda17c456c8b5903ba2d744ec8cd7213a34bc516826907963c0c7a4810316c2034c68a87ab0f4a1eb41a982410829268e4978b63102a044c5ae874b16c126764978b630be2002456c49998d9e4f3a4c7c9ed16c924065ad806517010596374816482830f2c073814091570cfca4748a7a53217aa44ac75d0dd613b494c811f023a132c45384ba903b1bc46b9481781e2173c2e884d301de01ca165c0f105950f3615d801887933e7c68141eb912a2eea06cc0d9165e46741e440d981b220e491c40d990360f2406c81eb00a221d43b384d70a2619342a9877a83d70f340f5881e8ed344640e743c9963e014c05d8b2301b232320f5c769079a32ac91c40d999fa07ac40b8cab01b21da491c40d981b20f24582851b19fa260c59881eb102e32ac91c8a91005220743768900903b33f40f58817195650ea1e4c0d9079222ac91c40d9879e207458f805301b125fe2769072808f2d4c2ce80468c8f2d1c3248647145a1c244b64415882a0a624b4c92f16c623e62f88b46843f077410f48eb83ba0ebc20b844d26e522de4ec80bd093e2c2a44dcad9166a0e7421f832b03e20012440c86f24912086448822b194d1df619188208a77021448943b180f64a621c9c9d717d6327c4ec8e75046a0b22137cbaf2765099637b86f501d2282a059c0210911014e0298875103609940148053107216ec43a812d01663f6c835426580a63f6c137426384c609941828f8684df3d4402993eb00a609bc41c85bb00a60ec443a910b050e24bc2ce9201247214ec1878bed0726014c43a812d064620e42dd8287125e18dc2ce92010f4a1ef43a6823d1c26220421c909f19fa037c0e784031e0a4a6466486d525c21394a6f453b86462e1445b8ae316f62bf410986d719de38621d8c8750167342c05940cb8dda34a415e946f29c901f6017802b0b91014e02990cd0195014e02989f70195014e06588771832014c1d880cb00ca24bc414859d00fa2c94a8a8af716f62b344e78b7880fb14ec3d2949e80a7504c065807d00a63d44621807d876201f4028876109da457203ec0cb10ee01f23a2cec31b210f1e1c285ea87633e1406541719c92230a065c0cb0b7605c41d88d5d016505c61e380cb02e2287ca5141718a7620e42dd909902e10f1e6af80ca82b702c40bf815a819714ec93d803f025a16ec065892f0cfe20e4900863f213202cc91c910b0646434c09188b7061e0e4c5f687a50f7a08f451a8a7110a6384c3d687ab08222804222844700d20f1c3be47318de641cc39c873d067e07ec3db87d71a723c5492e4091805204b401f80908a774eb429d89f716e914ee426881a880b372420e84048987226c2e740bb93da004e0098b55140a2dfc4e38b9f172e130c5b9803f1712032c77292610a761d1447589d113fa2c04059936b133e02ec874453b9a162c646af8b2f0646271c2618b73002648045aa8a0516fe2e240658ee50dae23ac4fe859d12c1130e7ed801316aa271c50188eb0b3a2e5c9008a0516fe2c040598f6b163209bc597832327d62e245d0847b8dae3322238c16907f50f468238dd684731f1411c8e12877b14ec38340458a7619da009c013133a004c022805113aa391c70e87611789066626187068027271c502927b16022dfc5cb8b890e8a2e842d4801304de3ebc597816b1631004e4e38b9f140a011493d80511602004c5bf8b9717121d1436b8ba116e63b944fe8e09200638046a584dd165e08cc6328e6118fa0edc13a811f25a21ab419885731d963d7c7b0937f03310afe2c6805f12d1004e93d89c7140a16ac5bf8b9717121d145d08b0100262c6499b816b165e263c045428199da00620b5c6d71ba63802009cb01138e2e7c50285ab16fe2e5c5c487450dae2e840228ae7002631b47b48b2f073208f470089ad125239d45a183331ec6023496d4013877a271c5cf8a0516fe2e5c5c48745008a2e440098e7d0cf653b2009c5ab076223e49a8801327b20a042e782bf20ba45b432b8f8f08524ad40b582dd08aa12321deca050116271c5cf8a05077a2ee426484bd0c9e36942d5947b16324cdc5488471253d0ef63b683d0808b535402241b3a04e2f0433d84dd1346214a022c045036611ec19c83bc88f7271c99b43bd808a0ef42d490271782046415cd0170afa0e2c0e48062836701141de8a05066203dc6be813914a901165808a0516fe271c5cf8b2f008a2e2411e851b16e62e5c6a589a7186a27fc77285ab12fe341458c40458b52) (q (ReplayFast.packedGroup 6 0x3c4c42981b503e205148c88f05091a0bec1b7857510261faa0a2c06f028907c64978b6316c20e148a28b651076037407b813916160f2c1da8af316421d5c19185c504d907361c28b6501ee2d844978b6314d22efc57981d516b905165b087ab0f5a28b45a38649047620ec09c8b0b03d603dc3ca8b5f0f6e1e945ad86ed086e11444ec89d71a5e327c7898853036a07341a885c1168e04e458580f71a5e0d4406d80d3069e07740f58a2d12da191c104831909321b840a28b5d0f9e47a452c90f4839b07ac3db8f13145a2d843d687ab04be24fc09c87a516b61e545af86ed086e0f544268b0b06420c8c590844905ca0dbc2ba854b27023e0a06ec92f16c604e458581eb16c203dc3ca8b5f0f6e1e945ad86ed086e11443d587ad0d5e28b456c847308ca100c8c881cd11f216ec26c83e10e2e1c3c1038743113a03720e6cb5b01ee24bc5b181f119b613640e6447395b22d6c37681eb027211cc0f88f0522aa03c415a922707fa15ec76994c688e724bc5b191910cc223e2232c92f16c604e40f58b6101ee1e545af87b70f4a2d6c376843708a22b6447c8f0501e223da228c92f16c610e41f38ca30fae2d7221bc0f716c224bc5b18b0b145a2cd49ad805d116e27ec40a8bbf17be1d0c5ae829116410e1643f8841125e2d8c1c281dd15b2198c47c438590fe04e41c2901326b50e164978b63070a198c22888a0870b21fc366428f860e07242c0801883e325a456c413ba29e07c4082813a85170c8c7fe41eb83d62d82129c74f0f921b7c1bf8e97186e3cac126c1b50e15081607b892f102a2d8a0f5c98f02722c2c5168839279e26645b39147070a276445b8cd71a5e2cd47c381eb0f5a08120f5c0f7082242743d28b4716b603c40f58d62840b4f3c41c8205049a04e45858a2d228a0e144ec89d7116e335c64f8beb166a3e1c3d28b5b0dda1e243c582bb04a60dbc41e840300ea0fec1a084ab0a662f2c00c871703ae508c147828b091901d615d82b500ea0064294912d0f0d0dbe51687ab0476261412f8839228a1abc316836f01061a2c678436f862e156449d801884a70aec15a892f16c6068c86b8019164214a489687870c3508164f68b65279e04e458589ed16ca08145b38a2d070a22dc59a82530d8e0dbc1c280f70f4a2d6c3ca8b5f0dda1e243c5856f0a9614e415a853d232216bc0398019168e057c166842716410e164978b6301ee2efc4ce425393da2d949e7825316ba27b45b2836f8de61e943c48b5b0ade3b4c69f4253840a2d9c4978b6313da2d9409c8a2d116e2cd44ef8e630b0a09343d287bd0e962d6c3fc879506162d7c37687890f16152c15a91911c9e01ca102c92f16c627b45b2824d02722c2c43c886b040a276421b8465166908164978b6301ee2efc1b78a6916ba094c57941db90fe32bc887848f03b60812126c92f16c604e45858385049a0e5c1d083a316ca2c845798ad910fe115c2288c6b0b26006a228c87f0cc619a47678667085e48c21c2c38508a2451c5b38439125e2d8c5b08ca308e626765ae891f925e247c5b1447396ca10e409c8b0b0d5e28b44eb88b7193e2fac59a8f13089a1f145908323094a0012228c45108e63d5248fc8151a66484246acca1176911ce43f8caf08e6199c36944519eaa10ee2cb8cae87cf113c9234385887204e4585845908a63ae459a89ed164224bc5b1813916162d9421b892313b20dd4119836f925e2d8c5b08a69177e20545798b5d246e4842170c7ab0ec504e609c8b60837324bc5b1874f0eaa2d743748b5a827306e44978b6311362d9c4c780f707ce2d7421d881513ae327c41c914702720b8421c88570cf62cd422784512952006209cc139164224bc5b1898f11362d9c07b83e716ba10ec40a89d717d6327c4ec8cd71072451c3578a2d07aa10fc195914f06de341c25281030782077448f8a07168d0b8659a898f07ce2d749e786f3082e3c141998d03037104e609c8b35089a0b8209cc92f16c6263c44d8b6701ee0f9c5ae843b102a275c64f88d51e261edc6d1838523c2185409c80c0870b1bcc22a845723da2f246ef838522d510ee4978b630876484246ac3ab066224bc5b180f7145a10e422191e10e26330c579813914d22d1c4ec89d719ae327c503855929e90f9e4c788391136451c5b3892f16c603dc3578ca308722354590833107560b8459a844101ee24bc5b18bbf13ae327c4ef8c3507cd23564978b6311362d9c4c780f7177e275c64f87a516b6416c4ce8b34915321e49e38a751b761f7c00c489b9332263a21dc92f16c61d5c30e8af287cf0f5441280f7125e2d8c65187bd0e9610e42219215070e15ac119887086df2cd45f58c9f125e2d8c44d832b1ff90b8666184210f9e2f8a0dccb47125e2d8c2f68a0516b104e61d581b915b20d9c09c42a996b224bc2f98b62837324bc5b182e1055104d61d5833108ae12340ef81b902690b861d583311f320dbc447843a81ef24bc5b18391049a28045048b4707ce2bcc1d2839b15b22c8407b83671afa0cc410882e11ca646ac8aa8ecb0b2e31aa1f3c24d140228245a3892f16c62354590839d15b203dc1f3880d239210a445448d5849a0cc45b0824d141223545a34a0b81e233941654a09940228141264a07912e0bdc2ec4a05925e2d8c2f889c115b12806126892f16c62d645008af3074a0e6c5908a0520be) (ReplayFast.packedGroup 6 0x1bcc21c83e70fae13d45e4873904661d0c5f7410b925e2d8c0438b5920be042c5b2817b125e2d8c154808716b201544fb42018e4e1cac37084de82f708040bd892f16c60aa4585810b16ca08045b091771cee2d7c36f8b670f7a1d2c1ea808716b228b41918397188a2efc3c99437194627644ef86850d0611146978c35010a303c47787970f3208543084201925e2d8c0438b590402417a1c1c873135d08062328b5f07c22d6c36b892f16c61d1c1548b0b166a0c940858b65010e2d641c1921d16ce051c5b080010f7a08047e68ca31d0e4994106843f0882110c34188da88cb0f848168b5a84030aa4585892f16c60e5c1d083a304022c82228c79704750f864978b63010e0f844e38b4687c32cd40858b650552021c3f98ed10e0210bc61286e482170aa4585808716b224bc5b1883901ee042c59a8079064a017420485ed13b22d1c10283e10e8e18b42d4876916b510de177870a87c324bc5b182050e8e1fcc5ad41eb9efe12220bdcb21010e2d644978b630be6287c56c410b96c224bc5b1808716b2417c08593cf0f4a07aa085d3cf02f608cc1ea8af307c22c8419c844d02160e3c7b1811c82f70f5457983e1164224bc5b180f7177e277c61a874b0f662d7c1c1817b0e4e1b5471a417b96420ce422687b70f7a2d9c8df8437190e1aa415d817a886f11344338cff090207c21f0c92f16c60aa458580f7177e275c5f589df186a2764697874b145a0c8c8d6823d0f4a083c1ba837916be2d6c0d8810b0dda06bc6078c450ff61b8478c87ab05320c7c05680af09a23a321d8c4451bf90e0e08580f086df105c199836906ca0efc11643618df21e2219ac0750f110aa6154836d010e2d644978b63001227da154cb21066a021c5ac892f16c617b41548b4715b240a42be8cea866b2c840438b59125e2d8c2f682a9168e388c56c42a9810e0aa2165c92f16c6021c5ac88150bda17cc1d08b4704032b644458af283e3157c8df81b9857636420c8c66d1315042e08586fb010e2d644978b630be62b642d493590fba333a085c10b08720d845ae86fb16ce06440dc8b6503e2275c64f94cf1e2507c607b892f16c620543a18747076106e60c885a902161bec4c083830b9d06465b3810b08720d845ae892f16c62cd40dc8b5b0e8e06445b281f113fa344c40a836f0b5245cc59041f186c2042c21c8b67028e021c42b847d10a906464978b630e8e021c5ac8a2d107203dc06e88150d0a1a0c4ec89df13ae335c61a8c9f15720f82085c10b16b642bc2d481910df626043c7878b0af6183a0c8c6fb0401042e1b08b5d0df610dc0858b3503222c2c19a90ca832324bc5b1921d16ca2d8407b80bd817a227a085c43706c22d7437d8023125e2d8c19f8f87057a3c1452c87dd2466100c0c8926b16c207c43a5810b09b20b2c38b8b0b040e086c4e288df071e2c8221bc3610df6008c4978b6303722cd419f82bd1e0a296420181910fca07c4049810b00e213641658d571d2a2c2c103821b138a1d0c46f920d164106e65b38fc103722d9421b898104424cbc26c908c886f021c40e86e4837324bc5b180f70372276440a874317a506e607b892f16c60d845ae808716b228b466b81b9102a275c64f8c4d21623a8417b849716c10f863d886bc83730d845ae892f16c606e43a38af3103a2d6a1d8cbab16b50e160c887e484030804865436186c216a43ea8c33183d0dbe497836f16c50d861b08e4686df0e741cd839715b22bcc585842d043213da1b0c0870df60d8435685810afa50a43c58ddf049e272a1b0c1c718f10d46278801885f708cc6cd42cd8762409a165d04109b21c5c1108361117d0826717872a83d7228c5ad41d781e2189c40b41cd81e2189c165417b8672349c0a2c6a1080104e64d8877e81bb24bc5b191451d09021e4978b6303d61edc5b080dd0cf605145b3828f010e21fc35f8b65228a03dc4298e8713fa1d5c9088d1315e61c0c5a385f113462b62043c087125e2d8c0a28b6701ba19ec0f587b7294a0c1417d817b092a124c1c88e87028e10748a34087925e2d8c0a28b6703d603742c0867b0f6e04e458581dd03ae1b0456c8d39074605ec7438147010e451a0bdcb61125e2d8c3ab874b24222bcc3998b5c81bb03745b3814591362d8206ec13903d61edc1c28b6516c21e945ad879516be1bb421b914501ee114406e87ad0f5605140bd9191039a2d743ec8f050411073607b8b61125e2d8c0f587b702722c2c516874b19462efc7438cdb036a277c4eb84111cc630d464f825f0476243c50f8b21088a129c17b87f910e208f4080417b828a0e145b2914501ba077409c8b0b03d62d8407b879516be1edc3d28b5b0dda10dc228884d00de05ec5a381cd13b2335c41e84031e0a0d442a793b704120b3459083b5084e4dcc76f87cf237908263eb820886a304e40f58b61070a45145b280f70f2a2d7c3db87a516b61bb421b8451028a03740ee81cd13b2335c41e84031e0a1b2c2ba854b276e082600c92991edd05ee038806f22aa08243654145870a2d948a280dd03ba04e40f587b716c21e945ad879516be1bb421b87ab0f5a1abc516862d028a16ec1f086cb0b5e05ec0f880710413152c2f18a0f01e107c68a48e1a828b0e145b2914501ba077409c81eb16c203dc3ca8b5f0f6e1e945ad86ed086e11443d6884d168e19240e689d7193e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x369c7c280d91306433400f90e110ee3fcc7018e9b0722273c49b8eaf023616a440c87431c0208f44d6892906f2040c63284e509f235442e990c1018a0aa219ec63312d6335c17c801f00521eb455c8299192a136c30383db1bea157217cc01f0052204441b8831007a019414242c98aba067a143c0650079099656e847b159d07d67cf948509ca221463241d786ba1c120cfc60d0c621822022c1590089058e2f088850bcd05864058264827f007c93340cb83ea266a02bd24505f1007e7838057003e49e202bc05700a6032a02bc057027e1bbc2688fe8827f16a4a7e813f0b524f0c7d9413f82c20d042d48c4901a202340778ff31e1e135c3b3813f243e058c032881a82c723dc45a88210ce905862d4816101863eca0b0c5a929f9043e3748f5081973c1c0094057803e2d3c5a88f070f2a004a00fc0cb003e015c08788752131032e02b80bb00a6007c14b4057803e3c1c009805300ae3b745a5405782c23c1c0098053003e273c0968d871e0e004c029801f052e0b240b08eab01b22bc45148287007a20a4936885313fa27ec70480cb0e861cac7008b511002015a065cf070026014c00f829702c21c6c16480cb050e49a20b0cf070026014c00f8297050e27441648b4d02c204b4936810f0eb61cc40b187b70fae29c41f384031e0a337c25492992765058e3ad86f31cde3cf44e5912f0f2105863ea8422821f007c783801300a62d2c00f8f070026014c76e40e5919a1c7a00fc0e5003e16a48b8810f02c2058c0e041618b5213246a8410f8b5245c4072801f02c201cc875819f021e07061a08def25c1043e0b080731ec6133429684e5021d067e0618f630df214b49b04161803e16a420c80eb856a0fe41fe880b0682489c5fb84b10969039607280eb0682202c7c382b501e21e245e5852d1aa201ca075cf8701ca0ad40eb801f03820fec7c380f101ca0ad40cf80730aaa174c072801f1f0e058401e82b51da2004c41481c107f618b420180f11ac63d8c16480d901a651ec075910b2a0e0c8c5f241c181ca3e1c0788f63056a058c0618073097e3e1c96b8f63018625ea0b0c2bb056a05848d3916d003215e4794931907ee4222072c01f1f0e03940e08f63018610020e0c1c11f0e03c4405834128ee1e42072c0e5038307042a7878c8383007c8c88f3281cb3e1c4a040c78a723b4c2a785d4803f031c1f9801f1ec605bc0788163280e030c8ce83e71d6e43ac6bb8674803f031c1f98f6307ea45c437d85ab003e0702063c0c70b5245c2063c0e5018e11d475d40e587ce3d8c37c853307e21e3a063c2c901b2114c096833d233a451c1f380f1018e10e41a093b307fe0ad420280d1020611cc03983cf01ca442ca83926106460e5472e43cf879e146c40f81d91ea63c22239c0f121d510169e18c490afa3312063c3331ec6105c1398eeb018e51ea19ec5ab22e216ac1f394e70a6a195c8b6862b23220ad414783ff1016245a164c33d0592004a1f0c6fb11550edea68943e867b0edc78783b719fe0cf47a883bb8b520ce47b1917102390cf616483b70026014c7878ef885971be446142c990fa1012154c6fd25ad0a260148b40850b04b45ce42458a3e14643bb42059da2075a0f4c2130b220d3c0dec1890ced05ee12281e9001e14820aac3af0662378c51993128017341c19582c900160eea0a3c6f10dd621bc08883af13d5042e22e867681ef0ce4708838e81bb212479982b51da100f60858b5d007a11ca040c6850102214a04ac21305cd021e229924c807b037401e86ab16cd00f604a80dd039219ec043803d16ca042c5ae82a9161603dc59a805d001a27ec19e8a95164103de04a80dd0392070c07b8a59125e021c0858b5d16b22d8c2f9881315b103de01e9145109a03740d180930cf6021c5b280f702162d741548b0b16b228b45af942b123e27644eb8cd7193e055442940dd8cf624bc043803d16c6051c5b391470d5a15640bd8b5b2422042c4978087007a2d9407b8b6305522c2c5ac8a2d040a037474389d905e6335c3d887af1e4e0a7c4de879b0f4a1f4a0bdc087028e1ab42c0810b16ba025c8c7414782162d746c887e11a6602565ad90af007b042c5ae84f7007a02540e381470ebe13b4a4c414789ee00f404a81bd0392070c0858b5d0a7a24bc15480870dca2cd420e8fe313ca161c255880d06820f4c27994da812b042c5ae84f70a7a021c35684f524dd00f65b08b5b02162d7427b853d010e1e4c5af86f30a96042c5ae82a9007a13dc29e8b6726b610740e38587101a34b201ecb5b02162d7427b853d16ce125c4978b6305522c2c0a387b71b461bcc0138b2106460e5c5da89d7193e2a5459a841d02f600f404a81bd050a0f8201ec10b007a2d720a3c92f16c61d440858b5d09ee14f45b3849705962d7c2b7810b16ba13dc29e892f16c61d445b382a91616125c1658b5f004e2c841cb8e87028e1074191817b1e0a4a6404a81c707c213cc2f3428589e61d0483e8289050915be37980870a972aa435642cb925e2d8c1548b0b1bd250dc4fe83971a260b2c590453d9fca364227bc10b08e62d72255c2f50919091e1238230892f042c5ae867b08e511f64398fe51a824da2239c08716b224bc5b185ed1c8e2d1a013c6f304aa2f2422b8e21004e477408f91e92409119694c85e087c33c141a083fb07f205a415d8fca82f7) (ReplayFast.packedGroup 6 0x2e6a0e0c01316a506fe0098b168373004c572416980262e1a0afc01316f90516009876e825b004c5d14125823e35ba08dc4e91d31033e6c89299144621b2064cc2f1f0e0aec00c92991b2214cc2bb84890bd501e693c806588c60ce4064838f00ca3c342af8d4705fa032c03c82610dd6203c38b84ad019d01e606484c080cb0ce423180c9071e01940fd82fd07de412a032c0c90982032419c846308020e3c032812500f2046c04b89b704c1049619c83eb09e230ba08dc33908c60e2424091628193118c19c8065019205141fc40c98192118c19c806502360c0417e8a4f024a3b2c1fd412580ca0ce423180c902360c048df94070dde318208dd04b058201b43e740c988c60ce4032811b056e032208dd26b00f10326064869b1c3d032619c86f10232432c05dc0130191024600989f480f30fe41c2840080a7014c7bc8065104d014e029914700f2024491987dd0faa119c096802301760ce408d838f07120ecc130411b80a6451c0489233023e02ee009812d00a600f4414914701221f5403c923308ce049405d8b7f1bb22e243db8b9b0ff62cbc0b4811b066639141fc815f056a01cc2678717044e3114580411b80a600f4414812d228e024403c923308ce049405d8b7f0996004c0b481b900a600f44148b9b165e2c641cb812d228e02443ea8079171237643a5923308ce04943ee87b70ff620544ef8c350e4a137408d84ba837304b4011929882d304b4011929900a601e40b49191025a014c03c8091228e48cc23381250a5a519a0b4c12d00a600f44149147012201e49198467024a02ec2658b7e825b014c8a3809100f248cc2338341025a0fec0dc91f710d2121c0e5412d80a601e41a09147012248cc0df81690026014c8a380910fb601e401e88290faa48cc233812501762dfc5078ed31e0a100c5c48b9b1bb21d2c38b820703e608841c79330824b202437d86f902d2070208dc785025a0ff206cc34108e102ee06c80130dfe014c01e8829228e02443ea8b89173637643a580792466119c3db84dd135630d44ef81c90386046c05d81bf0249046e0098053007a20a48a380910faa2e245cd8dd90e961bfc3db84dd023507260098053007a20a48a380910faa2e245cd8dd90e9601e4199833916322cbc1cb88148387014c8a38079012248cc2338f050b0e0fec0b481bf09661792092c125165e0e5c20b8b1881b303640dc8053228e024491981c9038617a20e4c1b900a601e48a380912466119c52c91f7114d06e602980790682451c048923324d60af487e40d980460364831413f823e48ca05dc053007a20a48a3809100f248cc23383910176005c59740bb802602ec5cd412d837e4702092c0130f6e2e6c1c4838f0722520208dcc9d13550366029880d228e0244063d1f70bc10246029914700f2036404886f903721e2a048c09101b2014c03c9147068204946c8409180260364029803d105202445cd8079228e03b440486f901861aa46c8869705761e3406392f681db0cd43c540d980a6451c754807881770e5c6668b1881470bc44df409180a63e1c03c405380ca3d9404880a302de0af437d878b012201947b280a302de0d040b6816700a6283c31086fb28c628ec039801929d63e32051c09100a62732048c0651eca028c29b85b7196e02443148825050a0fb48b68690814701947b2834101464a2c1fd83ff1dd60ad42dc8c31050216e40e481c50c56517406840a38146209403280ec814702ec0328f650832464429789a101464c6205dc0651eca0d0405d85350f0a100465f828f0b8502ee0328f65017618ac50785b8817701947b28341051e100415d9302812301947b285370b6e18a404880a380262e6c8be916d25ed024637c922680a701947b28619012205bc37c878900ca3d94048816f0df218640b6903f00ca3d94048816f0df218640b3857f00a5024630c8065141e3d92029c58b0aaa489c039403f883e0ab495d402995d22e7c2d48285143e2cc47cd8b1b06464c8c0148b81083a3ecc06988490b9a11fc9a340298dfe2ba45cf805523e9007e29e847c8027014c0098f8501b1004e01f88fb003e3a0c009401f807e014c47d949b139e046c3b08eaf10ee34c43b68743003e00a41958065007a0be449b80131086100c941859d014652ec1324053807e014c25b909880a700fc00f802900263a7465889ed0dc9004e00980531df100fe17c82a9025a00fc93d80bb1f5e0f0c658828318be04a440f80510e86024409f827314ca33cc1878233023e49f47308ca925361ed41e74273866249ec14180511a62115c23a910d09d215cc1398c651ec23d7c9bf430f9962004c3d28a350f7a49ec18783c3103e1d0c17c8a6519e608cc08f927d1cc219ec429929713fa27ec6368e09007a08dc3d5833c879f1ab404b8573138a3d8495a413f807e2e1405d8cb100263ebc62f8bec812302ec01f8cb11f5e317c0099413025a007c01480d9087e0cac05d8cb11f5e317c1419507002649ec17c8091061e1ef411e83991c250246096801f0052036421f832b01760f0c40f874319623ebc62f82832a0e49ec57e8b7b047a232c4938e0f186a27f46a693ab012102ee93d80bb103604fa05dc01f005220e474e80bb0dc90aa643b88190e86380c7f98c19219a3e1406c85a9139e046c49b82a915fa2dec0b58b14855321dc60c8ff3139e)) (q (ReplayFast.packedGroup 6 0xe40b486ef09961394202870f17820be43a18e0104c907ae94c81eb0bc900e6375875d00710c863cc845081970d440af86a701961afc05a8289064a06fc0a383b5064210b40d68155132a0884098826b899e09aa065c6a706420d440af86cb04ca0c8c0df89db082e0f0425094e3026201bc35f88490d361a4c06546cb943e1a9a363ca1f04c91a9e1a8815f0d4e099419181bf01761b1c21986be8d8f0d44356815e8d8351e44dd46a78d4e1afe04881c282e337dc0b846ad8fe602ea353c35102be1a9c1448325037e10b4424843301751a9e0dc82b7083a27944248843029a18b44398285108a1ab420e884913ca0c8422683f90d4e0ac435446ad900a1ffc33f903510a51aa60b786170dde203a353ced10bde07021a8c6ff06a10ebe1d780ba8d47064c32c821d0d43193c039469f82e6196407440cba57651f4065469b8126032c92e469382e6193a1a3c2b70cfe1674562403f8b6231cc19988b1101e194c32786f500e605bc1a3803f2866180c2f246918ba20ada347c3e50efe053428a83068d1b0a9415380248c07192c3068018873f0e7c0dc45fd855211bc22e892d047617bc1d48f348ba317bc0dc43e392d626c41f186030bfa033a1f1c96b12620f8c3bc82a7033d11a62d5865105fa0e3e2e885ab071d0d7e32885ab06be0e3e1e3838f0b9d0f1e311939100790e3e80f8ead282a18921afc6510b56174217ec65105972124169918c85931bdc970413f900a180c1f240cf8efe181415385a3059101860678545027e0c0c165806105fa0d44a1a89dd06a21a3423342fd88d2474c049809706620a1c3ee93a3230e203c37c811d11860e3c17e90530f1a14e4037854f02ea21241af80d0859711a48e98093012e49e43ee93a3013a0eac1658d20827f15141e392791b224be409f8d5287a30eb4198884927f60d9421a821904464a6476883d08d1b1e4c5b686758be62b821e3cd911ca90d4614082610f26057a067c5450662033c1a88d431119033e33a885f078e11a444684f52332033c3a043c790be2184446880909ea0f1a0b0c6f70dea0cc41d78111236a058233ac54506620d463a289b710da44741a8467189da37742a1466f89be19a64a9895706b652dc1784667979615ba331d29911ce49c4782465f8e1e1c5c3b589f88a8b151458681bf162a197c3318b19161e440c37684ad0bda2c2445184d70a661c5c3ee90908cc7439c32fc9ed161a06fc90e8a148c2b339c870454593da2c64367910289630d141d184b100ba2b9a193c59d1e5a17fa0b0c6eb02c10c562a287f8860743241818614859b5294166410182020c52135c02304d5000e19380028b8b13cc2e245c3889a170a2e0c76b0b8103b67c380ec828f1bbc0a345f98bf219d232ec5f90d59196e2fc86708cb317e43f241738bf205ca0bbc5f902ed18a62fc866e8a7317e429c41758bf205d201ec6290079188e311803c8c4b189401e416f82de00f2298c5310079195e32b803c8cab196c01e46538cbe00f230cc6190079059e0b3803c82db05b401e46178c2e00f2328c659007914ae295803c8c9f197401e464b8d4600f2323c693007918c6347803c8c571a3401e46278caa00f2310c6510079183e327803c8a6b14d401e460d8d3e00f229bc537007914be297803c8b7316e401e45b18b6200f22d5c5ab0079182641c80531e4d17ae41c8053107905ae3a4816a84d70ebc5014003800609aa145c397051508e622282388b8b1be447645c3876a4dca1bdc473267907d61bd81f48b83224438144eb89d640722d6c5ad117916de1da8fbc8b6b2ecc0e1447188e2373a2c5c0711191143e015850e8a8f47744a542af8a8e0aba2c3c0f1264915fe1d7865285bf21e416f457d931205a202cc02d00b115463b585508af700bc32545778bda0a221a3c071068d15d601785b488ab529498e433b88aa43ba092c33b0249051e7cf81468adf1be44cb42918eca0a422afc6f52409152e0168708821b0ccc086453d8672349a299c5a926b1146e03d9444860b0c149c5451990164c3227bc6f3179113c63b594bc87731bc4993428f87720a3a1e2d09503850cfe1e2888080eb0af403a42d38cd61aca0c8c33f0321079e16981e6897f1bdc9ca43dd87ba098225bc6a7056d12d67eb8288896740140e144b19c0e0a22256d14b037d125e9be815e88ff447c0e0447da6460a12239d079056d11c67c8828488cf3d340af4463974a0702211cba7037d107e53e82f8880b132c3f6438d80f64a645e0428f823201ec94c8255236a0e3440591dd09e6481414785ea860f18ac01e42ff8ed6442a128c11900f64a648138bc1294a0944910840505fe0c1c40591dd09621e42202c11907720e2a200c6ef0de204721fbc74b0e4d0cf6130816905f21d3419e43f39062215a1f8c11924410fbe40a874713110e1e1c383ab07661b92009c01321e5011e009804687db004c42e43eb8026208a0cbc013032d080e00982028113004c04443d380263c2a05ac0130169009600980248137004c04d4077802601da1e7c01318ed0b5e00982d68787004c81140c180260302090c01302410e160098a2a867b004c72d42ed80260bb219ac01324e50c3e00993788603004c99f42f980262bfa15bc01316e10aa60098a448503004c5c7427380260f4a132c013165909860098b948393004c44141c38026) (ReplayFast.packedGroup 6 0x362440e91350ed62eac37793c30bca331427488c109ae12143bd862d01a6014c3fb82871b5233046c885f91f1e0c6c2e08719091a081c2018d5a83c3362440e91350ed62eac37793c30bca331427484d7090a5144405877b0c5a230402987f7037e06e414282871b5233046c885f924523e3c18d85c104ca1c642468323072a07820c8c8c10ed62eac36a913528a2135c242881d0dde331426e817d0ef618b440580c309d236249e185e50cf6056c02987f703222c545718b9907460a1c6d48cc11b2217e49148f8f063617045958719091a0c8c0f0c207080635620c8c17d22b61d2c39289a7186a335c4ef8a8522061e545df84c10f3905f60e18b8916322b9c6298b970e960e8c808415b80a60e0442989fd13f6382466b815b03862e445c489c9172d056e5388a8508060f9c1fd41579dae229a0a9c71329ea0e220a8c5b11c69053e310862700e505061ca81b881cb19ec312404786b60392009c013012227b40e1401380260a1404881c3243a011a065c4e50b0d02c64398e5508b224e4182922a808f004c142835101960a1c1408833028205a436f82610f321e5c15b81c10c5e16743dc80910386057c154804711d2201c4b089a7138625bc4b189b3017605442e480d3016219ec340867d03d607840a7832101c206fc81789bb09aa378a0a7c59d0f721b7c41988d712a20bdc0a7860b0a3e143c26f81bf1c660cfc3a682f8829f20cc300900702b502c606982870c5e167441982a90c0a0cbc0a680b102fe09140f0929903d611440a7848901a20d041444151850205a4130859d0dbe20cc403896311d2245431787b902be0aa425e85c702ae1814197851f0a3a13144a4894f12a2017c26f815102a61cb417b823f0ae9055e140816904c21ee433d86b503d61bc481783b900ee1c5c0df82f9067a1fe4103827106a5053e143862f0b3a20cc33d8d91065e181439082e502ae1ca20a0c35102be033e374814080270d440af80cf0026050601c80ba82731c4438789f918b2155441f865b00da064c11581f707fd02162658ee9004b07640a0401386a2057c06580cf03220d1c012828102d21b7c009882d0b62021420e88490ca6193c03982251512162c30182a10562053c21c83f5186e0c1c4fd85150271053e67c880b0d520fea042c35102be032c0678191068e0a040e081690b62009460481bf04d2004c15b81c3010a099419c844d07660e247a38e510802047c08e860320960064298816709de188c7ba84ba810b1b7c41682a9010a27ec61b90b11e3e111417882f7062e257c415909d082203844f789f11232421c4b089b506aa11bc0f28520810b1e843d18795105a0aa466b8715213a20ac286825f08ba25e40428c3721623c7c2228316810b27f47048759181d00961a8815f0196033c0c88347002605a40e082810512009413286bf105a1b7c5ef89fb065a24c44fe8961210e383c21f82b7055209843cc879703c6294c1ef82a5054e117418f8321029e19040be808483c710fc41684031092194c3278073044a162c15083e503020c8446b845d0462090487b40858d06162469d402585120d440af80cb019e06441a3828100261afc0e08169109a16c41b682690dbe20b415b82610f321e5c04285a10b3e078c79589fd13f6246470489311362163c0df85fd054e1dfc1ab8439088611040128561154a34743a18233070e202c13f43578b621a3c1ef860d0c96180c201845710ca0fc460e8848804b0bc4012895f2961078e36f882d0cf61a1434181e3186e27ec49889b10d1a1a3a0f1c6830d0a1b7c41682a90872110422d83e905e200944ad8957054e14844d989191c12137c68e823303c64fd46c581be810b1b7c416896112da2b144d989fd134e19ec3428683186e225c22d808512b623d40bd8c231a390d1e1408169068e07020c8c1910512033c1ab8a1f01750ebe3778f4086af064414482f9050205a436f8013019e070441680cb056e099411e83af0872111c222835719924a546e8859d0b42167c34189a7135a0c5c18480251a5e26c4494895b119e148415081e511ba06fc1f58d151c3204221abc16906ae0be21d7c2f902d2099411e8281186e27f4704833c83230be414081690026064413293ed06af1d3413041918502032c067884d06a2057c37283af02d20cc436f882d056e0d5c4fe939f0b6206421abc33112c2166c0c8cc3f02e1033e06786be81ef100471f40cf86a2057c140882d056e033c20e88490ca2064433f80f10dd250fc4fe8e090e0205a4130828105f20cf48d6823304ca113407b40cf850220b41a8815f019e0f8c0b48845078e0adc33f815f0dd62124201842d085e32bc0df84d90e1e1c5c3af82070456008c2d485d527e6034c42983eb06ad0f1e13086eb051216ac4248403085a32bc0df84d90baa1c3c38b80d3078e1d7c103852b27e609941f5835720e10f8e067835102be0f8c2d584c310910f8e15b867f05021f1c36f871b019e0a2441680cb05522124130943f08061e643cb8ac507c627ea067c28906a2057c14080cb1da210cc0df80cf02d204fc00082f8827f1bac3af8f44819f0adc328867f1da20b1421981bf0c5a20b415486df0f8e09843cb8de913f624c44b589b1019e25b43bc851d07c604fc20383e88d3710cc35646938ca61a82267c5a909ae1dec8178d51086649fc03885f888a3))) (q (q (ReplayFast.packedGroup 6 0xa7418d884684ff074c13f421f83ba3d24059821e85ab0fac16a8295914605f2010c01b0042004a059c19d0131008600d801d038605041f5804f072202cc33d80210c5a0b543b586ed175611fc31f8637056e00f40ee8f0325f60a5216ac01b003a0cd2010c01b003a0cd4059801d0036050401083eb0ed61bb45d5847f02261bb43b58bab09e21bfc0e18261109a014c02781bf05520e440b487bd0ce60a2416a885508720d2415b81c90cfe0d2c0ec855100e602a41c4c52f1f050d2e248841b01310d26376876b175613c402781dd253a052c03942d5864627f44fd8e0919ae1eb484e87ab107a08ec14c834b12a225341908e8f10021174120872c81671dc400d801d038609844268053004206fc19182a902820fac089833502d21bfc45187bd08fe214c4fe89fb1c12335c02e87ad213a1eac11d82d50532240c4a88977129a02cc15b863f07860d2c1a483211002167c22e824111761cb415583578106137a190c97312c2120c2e442178b3a37d4a0f40b382461abc2fb409b8b3a0a8200ec0b3195e212400d814106ae02cc04d801d08f9026e6578c24803b11fc1cb80b307d6050400e804f07220e543298073063a044c190858b042e026c33d81ea81370fac059865300e60e440a0804f063a0e5c08983210b16081c24b801b02d21b5c13087bd025a052404d87fd10a627f44cf85bc81370fac32980730b16085c4268caf00360e2404d83b9078e4a8400c43cf878e4a841a943c790161be40b783fe8773194c0398097089e0d4c40591a0872b196c0ec8394872f02cc65783eb02820e44278807303b221241cac19d1e910e26010801b037e0c8c1f683cf1bd220b47dc40b381660e240a083eb072201bc1698099090e2122190cbfb124902660278fef013102ce1c4887308fa006c1f58141003a0adc1308021037e0c8c335864f0aaa11fc2ce882f0cfe02cc0b483210542057c3b58e9487130fac0a08113108219ac23f864f0b3a15541908ce70706006c14483eb0282007415b802108fa19fc7dd809b0daa3bba00ec87f003a4e2421d8c6a86af01540094353856a489c1f386190a050d4629a83e6868f1bac72f433f8576274a19ec6b710a6129c42a43218036004a188c31d08320ad4966403d8dda077411f83e7007a1064984403d83ba053c188852f232200f40394311a76e283c00c85b90c8e188a11fc5352572283c11f4305921e261c188807f05ff020c34542d19d121bcc7c387890a6a14dc29783e70032464406c42a78f8a2482133c6b71e3e2484429424b84961aec69d898d0f8a1f0c64f87ad1e3e0b82125c6090c8a238a061c6f30fae092a059c3eb0226050202bc6511091006e00d83eb00420e5c0a080570226442c45180c280af05041f58021072e230402a927480370fac010839702820e4423f8057163217b458681dd1e063d24059819d00de006a02bc14100420e5c02b8b0d03ba0fac41c83911e063d24059910b05fe052e133814a828300842df8141037d0a9634a84f509ee1784127929885431b5c3de8fea81cf0764329803d82ce3bac0d085b901ce14dc01e414b809e026413f814b003202cc0cd8dc6852b16c4312427f822e0262138c04f0ed6144a133c04f0ed616547a48fa11ded092e29a8788848b01cc0b38624847f053c2dc82318a6a18c431141db8832106c2f1401d90fe51a418e801c83971a14341884f10a21fe4168903d0a7604020e2c52f0c4503d62188ee8804303d413285bf00422c8c1f581c5092e1dac2b680568293045c0e992af0292192c0e541c59646099437f9239195e17b41698b1e81eb09942df8021164603d40ec81c52472076c13285bf0042015c59141c58b7e0fac02784f10ed6154403985130aa61fcc02b40f5838a48e407a82650b7e0fac02783910132052c11880b39c8602ca118c2650b7e076e02a9080838b03d413285bf07d6013c1c8876b0aa2371c04c80a9247d03d613285bf00422c8c1f580f500ad018e0ec804f09e21dac6418551146e01ca02bc5ed08fd008613280630b2a00841f5804f1b2607741c881c5022e006418d8056838b0fac1c882650042018c2cb81db0b2a013c6c9923f049648e4118848880c716fc01083eb009e364c0ee839100c6071418d824b092a122443f92390463139420241c5a94a013c0ee814b201a1b440ce887f0226099c91c881d1c85018e02781dd0296015c18e806324721dac94e85110536144c039821b0952039a031c87f1d9e1b4a02bc29d092a1dac43f923880430e441f5804f03ba052c6c981c5046208fc288850b00421dac34a94a52472018c18d887f24b6015a11fc3eb0722165c2ca80190636018c02bc29d052a1dac876923910fe015a010c04f201a1444285819d0b9a1dac0108d9e84630fac027839103ba364c0e284e509d2177c244801900c60c6c79f829d043613f45d89238804b013c26580250aa108ae3bd923b09da391c028850b0aa615cc2cc42258ee247d44eb8c9f03ef3d6c6f441e58e9a1d2c17c41e18c1e16ac47b4191868a0e8420f417d8dd2030a0adcb8d017a2cf2061c8c10ed6135c3bd862d1756202c89a9451103a1bbc0618cc509ba13a46c493c30bca19ec0ad84850daa05f40f081911f2a07940f1cd89103a44d43b58bab0dde4f0c2f28d91198a13a426b8485101636a40f19229275d07966848b9883c7) (ReplayFast.packedGroup 6 0x275c64f803f084a01ac1cb843f269101ae5f58c9f166e170473a8bdf0b521bcc11987b71162157c1e4403f93da27cc4f6846703d20ccc28f841d01ca3e5c4f68bb513be275c61a85950f262d3c5b682d7007e1674317806a8b2b03947cb89ed176a275c64f81e90a3e50d41cb843917c623742ca867f0ca241d22cac9d7193e37a433a42d7832e0e04757859483d3147c1ea80e51f2e065c41c8273255a276469781e914822dec5c68afd162a0b5c109861283d3147c91a89ed017603940cb92ad13b234ac28f89d7193e34bc7cb89ed08ce27b49428397083a065c0178057088e111433f850d29f237a419182f703d22bea28fc9ed0a3e02ea2e2c41d1e0a177a28fc51f01ca3e5c0cb89ed031e0bf4956882f0cfe1a2434389d913ae2da45b78b2314622c3457a8d2f193e1adc2ea451f93da171405d4479883a0ccc28f8a9d0ca6193c03982b523424aec23c93148bbf0ccc5f191a101fa0dba2eac32305ee07a22e2c41d01ca065c0c792ad13ae327c17e882f01b903964f680e50175091e418905b1cea453c195843f048d17065918b3720b62daa06bc0d716a10d861b0862502da00621d3c765074d16e62d885370977171425d43cf953a1074329864f00e60ad418e946b079d11a63798a9d0ca60fbe327807301860d4a165c6f31d26203c0b1c4f302c503964f684670b9a006c07289f3176a275c64f846913da17041698caf13da0b2c33685ad068220bc2dc8513286903964f685cd0036119c2de83ef13ae327c2ea8651059603922eac01b13da20bc0cd94030b9f19fc5918b3720722f7a1fac5ab07e903962d588350b7a3adca0188b301c9173616985c783ea35c22e0cac10cfe16822dec7650de613aa2dccc791c8e12e433d906f07f5066e417841d13da16a40cd8ed10cda16b406e83411d2619fc8d08b6b16de10e465145a1a9ba2cda2cfced11539107e807841e8b2b2ca457d8e011705161e0898adc81af2d2c46a8586817f0cac2ce8159020a035c05f458996562c545c283231f69161e5a792c7006515fe3e08b1f169a37ec7e28c4516660a5c578454d8a9a14e22bac83316de2d245b5859d206104261ad88cd062e04243be4571a7f247dc2f4456d84820aac45d44159bea10544b643e38cfa0f8a2b0cb4d15e22d449618aa11889154e33d85b1204d14c633d85b10a6114ee37284b48a03202c78d834086e314041b845318c9e0712290c4ed1bbe150a017c02f005600b48338a1c8a3f210432791388a3b08cc24b4513905e187a288c757034d1436589869d1619140e59d8a91162113f62bf84d5205d117e3ae84ed0dd61cf439f884a859b0ce48b4845f059913de2d8862b147e38d223ec59709aa11f2266caef04a22b52262c82f0d0e15843024437836a10da261c9e3092d12562d8862b0bc1124624884950fb2529224bc4ed142d125624885711a3d124637984ed1bbe459c94c94a517b90a963a1812d032e13b437982a517861b1223fcb3f14822cac397832b094a11fa243c743074e04b2241c4dd0cf617a223fc50112d909ee379876504f50afe18a82be88fb14bc2ab446f8b622f7222dc11316ed114608983dc857f0afc3fc40a381461f4a21dc5b10c4510c659d8b3d15de4afc58e44258dca4db2203c32509b615744839465053103ae03680ea81b348cc2f084e501b110162e7866b0c99047663c8e4709da42b48ff811f1bbe370c32e811d00a247ea1fac5370729037642b885308721edc06e434f83120d3a164c5e10bca13cc164848887e3025c32e43ed8df21f321f2c8b320ee529a1c7c6eb1c69066e75b884903361094860820486d301b41024347a54214e218dc5ab071d08ae11581450c9908ae2d484ed045647443b2831a84cf282c03941759ec651ec1b440d18b5201bc19888af0baa133408e93fd01a24bc40ba413f9422004c5c68b6d027e2e0c1c0874b034e16ac3288849068e32bc8e78b78834f20bc33f8e86827f069c5b68013171a28f409f8b790f520d1c3168651105e0f9413383ed16790d1e5b68013171a2ed44eb8c9f072e27644988d2f0f4e1ea451e8849153a100c6238b3d1d4e340419283ed08b608341f4890502fe4f7209fc347027e136476892b687db0c943a88bb504da275c2038c9f0cee313444b8d0105ed099e0d38b6d00262e3451e8a9d081618b43288ed1165220bc33f82c5027e0c8c5bc87510f4e2ed41368e8713ae27843f78c9f13221aec133818704bd069e5b68013171a0d14921940915f62a743ab8a690c5a194476894f913b2275c4f0882f0cfe0b146978c9f13223a1c1cb943f19e21fbc37486bb16f2069c1f28213190a1c2a1f2cb6d0cfe20bc5c680130ea21e9c5da94f91d0e275c4f087c50fde327c4c883970d7606140d3950287c71a0418b43df8f260a021dcc2d3195d0e5e66385ab0ca20e5c657841d106a215c33d86230a9a173a1cbccc700ad0e56264889286c314d4311434b882e0ccc1b48365077e3ec495d43498dd61d744bf431ba1a2178216acf9f1cca023214ec80b0df61be4525421f8a5e1e3a0a0c0ed17c5032629b836080431bdc73d401d80ba43e200dc01b037e05041f5839104c2013c00e81c300420a1414382d508fe167410f82b702261e940af876b04fe0a74a5c828900261bb4919878b01921e2214ec1690daa1b7c14092330f161e240648bfb0536)) (q (ReplayFast.packedGroup 6 0x27b45b68adb11a22c341d185a902fa2bd42398a9114d23a1c59b89df0cf60e3c71a8c3516d64b048f94067806e1bb445185cb03e627e4033821f0ca24ada033c0370dda228c2e581f313f21e2c3db80670e86107c0d380f483e7135c84640f5806e172c451841f01e902864f689f313da028405d41bd8ac22c7a0cdc6ed06a614d495c40a1806e27b434d803713da02840a2c6510d5902860cd85a9028a0284028803713da06f44fe8d1309ae10143a192ac837b20bc1c0850d0a262c8c57a8ce316d62004622419b8dd200da0a2c0370dda1fcc26b913505a6221c328866d0cbe41dc1a340f593da2c3457a8a9114d22cdc4eb82fd193e066a06bc0f5109102a618484db0ad502864f680bb012f230401b403f840e321201bc9ed007e00dc5b78097014210b445690a2814300dc01f80970142287ca0540a1806e00fc04b89ed1116435204bc03713da27ca01bc0d7007e025c0d68043219200dc102409793da119c4f6803f01ae06b410381bd0142065c02883311f62039462381f91d5e05140549203012e07cc1c340a98872115c23b89fd133e1c1c25e80a8812f00fc05081f9028a014406b83ab035a4c3c198842d13da08b4461904d00da0b74823811f026a025c2778947263907e601f80d7035a27b4115825b03f24fd422b94291c8e02ea115c03f0142014406b81ad261e10b44f6822d00e20b7409a84f501763314264822a814306f401f80d7085a028421683d081431d9405041bd81ae06f401f81ad261e0cc421689ed146622b442480431f62091c10e887b0a9e50ba123cfb101d208b437c80710f1e196c29b4205860627148644125824a115c9c041bd807e035c4f680bb036706b498782d3259e075a09fc3ab0662049422b81350e26472a092c6f31f624a82086c125249d0396226902481af00fc4f680d7027e039450f8b390dca17b44458b4a81cb04fc07280d7007e27b408688310dca0a3c1c0807b253217b40d9888b16990436072810d240504fe07289ed2869043606b8a1f007d039606b803f13da0394372810982320e3413f891b1265039607289ed007e035c073ca1f0969039602a80d793da02ec4f6846713da035ca1a85f3235d035e01f80d7083e03762d480e522e6115c10284e900da16b496940d781ba035c4f680e70dca4d22073c0dd176a275c64f8397087200fc072c3b327fa39441b485ac81bb035c41a803f13da28c456d8b37161a1b941d18bb513b234bc6e280dd004e2daa06ecbb513ae327c4ef8c350ea21ea436b8ca306fe1e9c1f440d7807e27b44f28ee101ba035c20f40dd807e01ac3c9813f220d035e226841d07664c242cf406b8672113420e91a1232d00fe01f800700d627b45b790a300d6035c00d8b2b007e0ee407340d793da01ac5b780dd007d01ae01f800701ae2c940358b39087e20c44f6803f00361b94651845a81af00fc003806b007e048c4f6801b21c22ed44ec89d7193e2fac08480e5158219fc1af85ed01ad03964f6803f024601ac00d90e1176a27644eb8c9f17d60424072910101ca27b4035853b13da01ac00d8bb5007e048c87089d913ae327c5f5810901ca043413481bd106212d20decbb513b2275c5f58c9f1262340435b84a5062e0c2446c88f3048e12d2086c9d7193e331c2f692c682132c8c1748b37094a10fc0058bde81cb015401f406b807e001c03580e513da2dbc595841d007e006c85180e7962a2e344f68b6f16f604240cb80e700ad04265c689ed00ae2dec5b780e7022604b2073c67f06461b644168a4102462054a1b89d913ae1f2c558896d193e2fac2cd85a51e3e04241068c1281cb00fc003806b007e27b45b780dd80aa428a035c03f000e01ac0728b79164a27b45b48e9f007e006c06e819715ee4ab40d3943713be19ec61a85b1235a0b245bb40dd93da2da474f812301ba2da40d3858702590396035803f13da0394003928501ce17b491e40e78ea2006c95689d91a5634bc01789d7193e1074670805700361d44417850d29f21e4c0de8b2881cb00fc003806b007e006c4f6943501ca037617e80dc81cb2ed44eb8c9f286a044c289406b807e001c035803f13da2da402a948a81bb17b414b406b807e0394035803f13da2ed44eb8c9f05ae039c06e89ed00aa3afa073c41d1b7a276c7d888dd021a4aec21c83e70d46331c1e392a081bb27b401f806b05ae2ed44ec80dd05fa039c1e4832d0ffa17b42bf8b08865b2ed44eb8c9f1a0217b419643c98de60fbc54e40e7883a039a196cbb513b234bc3a88d2b005e0cb206ecbb513b234bc3a88d2b005e275c64f882f29f217b406e832d95e206f458440dd905e19fc20e80dc85af2ed44ec8d2f07aa20e45918a3115ea001c586832304261e9c30841bd976a275c64f86b717d61d4419190d70426164417b81bd11bd01ae01f806b01cb001c00d406b93da0f3c01f8bb513ae327c0358b2302263dea035cbb513ae01ac2f680e5052d07a62d8860306c1039664f841d05fa20bc33f80dc80d700fc003803f13da2ed44eb8beb05d2327c58690d7064628c44ef8c3513b21d4402a829702262dac36b89e712da0cb41bf84a30cdd00fe4f6846713e627b401f806b01ca3e5c5da89d7193e16843c9867480d727b44f989ed08ce27b40358b230be62b4a035c9ed00d602ea0b1c5b10de6203c0b18f9e80d703947cb89ed176a) (ReplayFast.packedGroup 6 0x25ac68a872b065e509426280b70cd10126008801f060200cc02a841d153a3b4433682b507ca44d2019c01f00220adc019804900c60702035c543021a1482031c0110602287c2e840498066007c008806b060100ce00881bf003e0be40af8213050a098441c801b04ca0c043728323006607040248169047a0b3c6a5945b134d01260088285003e0c0401981c1083a006c0df82f902be084c15b8469105e19fc2ce862f0ba213b402487d7249e0f9c08b8f052919012627686f3032e125c11989cb0f2214547e18db70c0a142c4be804911fa09f2019c01104ca057c17c81bf04c216a402a82cb02d21ef40b5401f80220adc00f80330212004401bc5d1038100ce008801f03820adc0df801b04ca00dc01986ed0ed61c3c6c285ef099606e4244802480670044130828502d21ef419182b70552057c36b8063079e0a24418843f20b6384c4fe8241123200cc4b04063905e19fc04d4037803e044c05d40339e6a042a00fc77100220a1415b81bf04c20aa445185a900aa057c06e801b04ca0c8c2de8169025a1ef436b89a50ca23b44417867f058a214c15089fd13f6168c70489311826303c10387a70b16101c15a82888023004462e801113da487486a801110e626bc4f6921d003e02c405d401f802221cc4d78033003e27b490e8287006e018c2f681bc80c72c8c57a8b6b18762d245b6859d159900de4398614806700440198c8313da487405d83cb00c602cc7a44033806627b40088037070617b4941403780220e0ca1a401f803e0042019d21d002300444f6802980664a8a008c029002227b40198433070900a600889ed00662e645c08029006e4a8a033d0471185015e1d58331024a04fa01bc1ad075610b4456879317260a744248ed105b20b749508134805300cc4f692a3002210b402b803317022cc40148b0307361dcc4eb8beb13be30d44ec8b990ea200445268037171611c436b91ad047a31145c987bf031e00245a28ae9106e0cac7d490dd1bea137c21e81050cd100de0198b81166200a4581839b0ee600445cc85a9044a07d45c986f329e500a601989ed254600cc4f68b7525aa4494008c011024600cc4f68839254600dc014932c806f00dc0be803323ea00de008803313da0154951401180662ba401989ed002100ce01b8067006601dc0a3858f261e06b40aa822104d603a203bc067000e00ce4f6807b21aa00cc03d8077006e27b40fc853b13da00dc033807700f600cc06680e513fa02140fc84af0bda311c7048b0916662d345a7846325860c94719896109ba3432042c6ed01ae02149af86e50aed0396019807700ce00dc4f681f901ca1b945838aef032229a44ef8c350aa637a407a940901ce140a07ac7bd10a621643fd843907ee08cc91540e7876a030c69f84572702132c8ee40e5806e00cc03b81f900ce13c434980f50d4a311c2a98852819b00cc03b8067019a04642d890271236180a066c1eb006701ec4f690d5006601ec4f680e5019a019c01b8ebf0bda00e42b0403381ca033400d8077006e27b45b68af5012e29a44ef89d7186a327c1bd80330dd610e454e86930eba14046c188f10e210396066801b00f601dc033803713da0394278869301ce07644fe8d13102a17b4089846283b32b0433d85b10c4a188c76f8fc312ea154413840e780ee019c01b84f10d262a72072c0cd003601dc033803713da13c434980e513ae327c54e85a081cb2efc0898b6a819b00dc03b80d700f6019c4f680cd0a75035e54e86930c9e066a066c6ed09e21dac06b4097961a2a4459b407b80ee194401b807b05fa0c6a03dc6511146212465784d90a5e010203bc9ed00ee435403b8067006e27b403d86e5012e12d41da81ff083a0ce42e180e503b227e454e871709aa196a04bc09700ee27b403d801b01ce03342f687bb0a222bc2073c01b012e01dc4f68067006e2c8c5b68b0d064600e42ba409780ee27b403d86e500ce039c04b41eb93da1b940338115943e2cda04bc07700f600dc00d8097022217b42318dfb034d0446376875d121234fc69a87d709aa132c4fc85390f1d025e00d80370dda01dc4f6807b0dca20bc5918b0d15ea11cc59b8323047229a4a7c8a9d13be275c09c8c35193e2fac252830912aa1d745b591612072080203dc06713da025c08a807b071a07ac274865c812f025c03b8067003604440898381180e069a088c01b012e01dc03389ed16462db45868323022615d2042c4f10ed6013c6c2870f010a132c0884097806e1bb403384f10ed6013c6c2870f010a132c244407793da019c04b827f04b608ac3728077051f06449c2422b91a22c34239822b0322389213fc0970036096c13f807780ce00dc37484d70702121403b81a684ff006c417806713da2344586847315224ab47438b370b52277c33d8c3505920dea12dc05500cd08ae417891d10a5019e4f6806713e5087e21686ed1092450421a854f0cb5019e4f68067017507e64f2833901ca05b454e86930c32185c15682b1003205bc27183ae83e7169c46d40d78d26035a0a2cc6715b503d637680a1076621044248caf085e11d49fe8e51288d028620e844d1e0a4d02033c0a1006e019c19881ad075610cc7cc82211416223a033c9ed006e0514033803713da03d40f98051083e1ba426b85130b5227f4517840483e7019c0be803681eb20bc03380a1006e)))) (q (q (q (ReplayFast.packedGroup 6 0x34bc548801114921e9c308832309222cba007c00f1731015606185f4805f004493c400f805e003c018804900aa02da017cb7b0022011400780a10e3600bc0cb8b971482525c57e8b6f102a084c4ec89df13ae335c47f8c9f0f361ec43d7860905ce2e3411d89b901020bdc34188530f6e0b42017c0110062003c30785ab172e525c3cd8b8d05a23a24927864706c1003e5bd8b99001e00bc08989f2805f00440178815054a49e2017c0b70142003c018802f00ab16f47a8402f805e0a949cb402f808a276466b87b11e4a275c5f58c9f00ba34bc6958031005e1e6c59f8b8d08162cac14590d70b5252cc02287af1d12097c00c94a5062e17842f2868709e6534487e400f96f62e64050871b006216ec0cb8815019a27644ef89d71a5634bc47f8c9f17d600bc05b805515fa01143d8881513b2335c79287af053e244c1898299129a23d412f879b13ae2fac64f89df11fe34ac109800f04f2237c86b823510760c5c26d868709fd0336022836d01421c6c01885bb102a27644ef89d71a56335c69788ff193e00bc05b8f250f621ebc14f829911ea244c4a68afd001f084c173831304f2092400786dd033102de0088b96806300440188334806b1d9401a4031802200c477c4057808a167420a403180620044713403180223be4018805700222dfc031c6cf1ea1015e008803110f2015c00d901524f1015e031812d006221e42a28057008a0a1c3d2859d0be22b8c40a89d9245e162203bc6cf24f1015e43c86cf00ad018e00880310db649e202bc01109664b2403b403180220114018812d01421abc031881500ae27644ef89d7146a2dfc5bd8b8116ee335c7318c35193e017484e87ad0f56520c651825f10a606d449f80b30892126c25394e90e561fe42fd823d060902ce0228083207a0afa031c0110142006c0c883a30212541a02bc011025a20544ec8d2b1ad2015c02e85f12642541c50f923900c6011440a89d919ae42743d889d717d6327c4ef8c3521ae029c058c04513a9015e0088045025a20544ec8d2b1ad2275c64f89df186a34bc5d08b97173e2e2493288551356214c36b8085036a159c48883711e6a1c2a018c0110142015c0188b7f16f62e040588b252a2a022405988150be2161c0cb40b3802201145bf8a3513ae327c5f587ad0f5641ec86b825f29d20a9c4298687009102c638d836d0be22b74270867102320ed4290880d0e6a0e2a02bc0110722006c0c883a308160a4407f825504f61bdc37a8e210a8e10e45738ae909622b8c3f4931a806302842f880490b3a02c401887a51482114402b8afc806301140088a4909662e5c5cf8b2f15ce2054191811313b2275c4748b0126d62a446978c890f4e1644070803081630044248927881430044885409b822a2b6a04ac32506461b1c1444089808a104432480e1039d021602287d128e101ee022841119b6062c1364077808a0044143859d102a27644b683230be22cbc9178ae680c72e2c36b8045149a20544ec8d2b19ae017482487af0f6242745a2823b08ba25b41918329166215ec1668d970e0d015e022875504260b0c4ec8d2b19ae34bc82487b1213a1ebca1c823b0af60ef202ac04505160254576405380224692024c62b08dd0116029801193da0042014d0e51611007e0958af0802301240148c5d008a004415b828500aa06e400f867f0a6219449974055885a0df200fc049005231740228011050a063c144801f04ca2a544fe8e0f0b96015404482f907323e248a740458022004a020c20b04f100a6024842d008a010442480290d26495c11482db09963e7a014c049085a011402088490c5a31740148261050a070415b805505f2007c13282a90b3a20bc33f805702f20a243a1875d1f762a540b486e113fa27ec11e87bd1c1e38244b590f70e56181c05b81ab098a19a410040578092011462e8041085a2124376833305b6088411480bb078250bc09892990a9e155425d40458052070415b805505f2007c13282a9009210b40af804104c2065c612828500ae02d41448831008a01dc03d81690b62018a03dc7bd08f501de2168c25050a01540cb826105f209942cd880100c605a43de8e0b20b5018e02a86f302c60f044078f9f066e16e406485050292493a022c8310c5e167433f8fbb152a27ec4b58721008a181a02bc041009201541998057153a11e434986530782276c10e82471b1d015e024802900820adc02a8057017636f47ab89db0cb649441234057885a3094142867f105e070431783330696363c0a683c1065e17144b584391cd501060098029809231740144037800e02ea019c0bb204e2f0408c83b50571007e00880130066007c0d6822904420eac198842d0dda21242e586930142087a019c01f00220adc02a803310e648746418c25038232bc6258555008202c42e8401f8022007c0098e5510e611644338581056e0154760921d1be616dc01b401f8022004c00f8055035a10b402b81b3040a02ea00fc01102be098400f83de80ab0044009805500c606cc2e6406380aa27b402180ba80ab27b4024c011006621cc4d7801280670044009801f8022007c01986ed00920284180404980661bb4008801f05f20a1415b81bf04c20aa400d8265064601240e0830101ae2a74417867f0b3a18bc09c8743022205a43de823d10a6332470989fd13f61b842238e0f1c12) (ReplayFast.packedGroup 6 0x5ae022832e82c701146834155808a25820a6c04512d905260228f1e828f0044524413f808a214a09cc04510a904d6022860682570114305412580222e4208bc04510ad045600881c88227004459741118022070a086c0111631042e0088ae681ff00445aa40f580222e22078c01116e5039e0088b9e81cb004433c40dd80222dfa06cc0111601016e0088b428003004402d800116fe2c3c0078b7716f62efc4ec805d1672114c49a8011008a00045bf8b7b001e04b402d8287161e2ddc5df89d900ba2ce40188b690c663d4466d84530806021e78280f11172021c8fb80d8810f30bc1e68f3280b70004587800f006201140088b7716f604b45c0948300b62da46518b7f177e275c64f8853036a19ec3ca8b790872276402e8b3919ae1eb44ef8c350b5201dc3d58f2529f253a4177820880ef183c00183610a6e14bc15d80dc80b700440228ca316fe2efc4eb8c9f10a606d44ec8cd70f5a277c61a8a35216218243d594e905320bbc02ac9550401000e2d5860f0c450006008800f23ae004403b800116e6003c04385450062004402285bb050e00bc3b88747102a27646958b970f5235a44988d2f0dae039c02d805516860c946e2896d1bea000c203405580220114143863500b61d1c40a89d90f5227844c889df186a25ac69786d70ee20394597832310c601544b68df5041a169426d835b12ba0f8c07a826d0302061c0cf855b0d7503d6022863500b606140bf86bb1be2067a073c0110e8e20544ec8d2b172e35a44ef8c35050e16ec017877101ce1e9c0228747102a27641928df50dae25b469587a912620a64203894d041a0662073c011008a2d0c3d486d7050e1dc40728b2f0646218c4b687a706461b5c14c829f09b6242c106856c81cb26bc3a380e509020eec67f40778e8e003c000881513b234ac6b480871ea22f3c02287710a8a0a1c3a3881513b2335c79286d70f6201744eb8beb13be30d431987af0f4a4ef441e8299053e100c48580e500ee2cac40284db041a0904607837511760bcc15540e5867207c43db923305f639ca043c011001e475c008804500020f4c007812d102a275c64f89df186a021436b837f13b2442c09480e529223a1c42a89ab0d0a0bc44ab808707aa1c2c1918e8f12d9021e02280110002003c096881513be30d44eb8c9f07a61b5c1bf8085025200c42dd910b01ca5244743868505d6069c2d58b9707ee2154965932104d2021c21f81f281cb011400883d3025a20544eb8c9f13be30d44ec8d2b1ad22fac66b812900ba1ec430487a5264202c486b9239143e27ca070cf230486080a06bc011008a2e241bf830911e60bc44af8b9125ce4e7c0bd8dd0810f01140088b890e8e20544ec86d71f8a25b45a18323165e0ecc22693fd1e8e09d467f8233023e499400c87b70cce4b9a03bc0450f4a1622000c01100ee004400780310002021c88587a517320044053812d102a27643cd805d2642275c5f58c9f13be30d43d28b8d01ae16ac307862b03d2188c15d844f0a6e14bc06ec3411c59035e0228011025a01749908cd70f6234ac6b48f250162068c34490d7076e48e4a608454819b01143a3881513ae327c4ef8c35019a103464540cd808a1ec43a386d706fe1ebc35e83e91b39021e0078031002201145c48747102a2e7c4ef8c35172e2e844f393ab1d0d00060008899002200c40078001010e028412b89d91a56029c3d28afd042643a425e805d2642275c5f58c9f13be30d42d480cd0c1e18ac0f494570c460aec227852f1c590336022801100621e9457e8d2b042643a425e805d2642335c3d890371ad23c9405881a321ae1a2491c83b7045e11545449430810f3d44000c011008a003c5c486d7173e2c0458c903704ae277c4eb8c35193e02141bf8b9700022e846518c45049a3a1a02ac323069e3212007c00f019a1f541d38011010e003c0668b7b16fe15141768af703de015459c40cd8022535c043c0870f4a003c01880cd005e1bcc89140cd810e003c008879317221f54379878b0d62272c24b4087801e02dc0438f510faa121a043c0b7001e151440a89d900ba2cfc3cd8b8d00ab3a246c88086801f00440078055241102060d8844a80ab003c05080310102035c066802f0de6037402a874309d501560228b69102a27644eb8cd700ba327c3d6805481570114055405596721824680804516d220544eb8c9f07ea0d047ad8cf110ae534421c816f07f6100c66d864329d2068c02a40dd801e1e9406bc031001e030c06685bd0022003c99a8081018600c42d583f51d2503360248081801e02840188081019a035c3d287950b7a2de206bc04505da20544ec8cd71e4a1eb43d28045102a27844c889d7193e1eac51a8b6904be18cc33f81a7054e1fbc0d440cd80220204007803116fe12cc5b98bb5034e275c3db8ffb193e2e441d38011008a1bcc5b9867f266a53440788e4718f204740e383f108d9030e0089276810300c400780cd0f4a02043b280c327dd033600880810eca00c40078b7f176a275c64f81f71722030e37985a9296613b43624081801e02841768a9101021e9457b8045167220544ec8cd70f5a3c944eb8beb193e277c73194f90d5e00bc02286f3146a1eac744823b04be259c2c68fdd05ee068c86b924f00322c946ea80ed0a52186a040c01116fe003c176881513b202843c98b9126d6)) (q (ReplayFast.packedGroup 6 0xfc20f8115049a0db40408a312072025c5b584b703324fc43ca82470cf606d44ec89df13ae2db466b8e63193e1eb41558403232207ac316809329f209f404dc0b30e15024e2d881c48103005c02f803f0dca09342be841f0155005e01f801707461ae414a80ba802f093402f8001076604540408b6b177e1e5412389d916da10e402e94751ca22cdc94c8339008e0b3400b818d02e5020602f803f0afa00043a587950f7a091c0d384390b62011ca3a815b0a6e1bbc179405f807e27ca023c44d054e16c4a3a860d1de900fe02f810d0136044c191803f032203d49f889d901020a1c101800101b2277c61a80b7235a04944eb8beb047a0de49b781b103ca03c40a3812301260f5404381af0806303c13680af008d024e09280010dda17b407f85a90686432c299811b226a03140498ba8810304340c880d901ea4fc44ef8c35016e0c8c4eb8beb047a0de408181e5049a084c0cc84830e55017e01f812301360fac02a884d050e15140408a3116d62dbc25b8b2315ea45849f887ab041e0c8c9b781ef13b2277c4eb807b040630d45f5829f00be05f2040c123007e026c02a8545050e0fac00086330196020457c875703de07ac59d879508062e0c043c6ed067e114c3318d9110da3dbc9194081807e026c1f593f113ae2fac4ef88ff13b234bc09180550a8a0a1c31980cb03ca07ac204841108061eb43ca87ab109a012e0e58453109a17b410b832318fe0a7c14c8943114a012c043823d26de0f640408378810f2bc40438afa842f2ca40438ebe83970fac9f889d717d6277c61a89d903ca438458e8a2515de080c14f805f047a4dbc0bec94312ae0de40d881af08960d5c39540cb87d600045c28b2b15fa02f49f88323047a275c5f58379020617b45a885a918ca135ca7e80ca80ab0fac372824d00aa2c34518903916d62dbc25b8b2315ea45840cc93f1048e0c8c10789df088a01ec61a872b0f56122a02ac3eb02fa43142118b11162a0664956824713be01544eb417d87d6085c0e58b2715f20c8c5348757047201ec4eb820f193e05240be922c83970fac055c1e527e21ef412389df13ae066402ace63186a327c34186850f7a1ad405581cb06121c2c11e8054842f0fac5c28b2b15fa4fc43a78323047a4dbc4ef89d7041e111c22288ff186a327c168409b807e026c2a28191000211641da80fb202e4b148ee40bd970a2cfc57e874f03dd026e01f86e5051e00fc37281230136287c126803f0dca0db4a05941d15de1d343de8247033210e4605868521860b94385403f8212006c000803f01e217b414a80fe807f0c542a281090036000405e826f16d62dbc25b8b23064601ec14387ab14622efc4ec87ad00be253c14c8d2f12e21bfc01f82970c6e085c06d8056807f16a43ca803f16d909be05e8109065100fe13793b301a600fc5db40bd862a1514084801b059e2dac59b80bd16dd0b3e00d81e38a8a00042f681e3052a0b3c44f8b4c83c7078c5a843158212006c134824d062a084c07880f5016e1d2c123832110290c56084831300360c541938b0c862b04241898115049a006c1e58269065a28c481c8b6b16de12dc5918247102a0c8c222843913be275c03d8e63193e1eb4145853f0ea60c52145c25f0b660a2c3fc432d82120c4c194c01b064f00042f68295052d0c864ef89d70332398c64f86b503950c4e126801b06360c4c0c780f5048e02da18dc01b16222c1458a8b07087e091a189c24d062640e459b801d16450c4e126801b000217b414a8ebf096a37ec00e4305a01e0e7c0df430380363e8c0c8400d82460adc088836d143e0a240068ac900ba09a4220844313f60ea410f82f71255023e17e8e610c060cec8ee808f0caa16b217ec4e509d2115ca3a40b199ae2ae462680b085f703fc2f680f085e713947a042cf859e2c2200bc461002d0bb6103820a85d3014c07f42c995e22d3c3a782c8833718840cd814e85cf01744fd8923064a10fc00e817b1e46001216dc9d913be275c02e8c35193e2cec577825316790ab68c88073055a14f216cc0bb097e204a16bc3b10456083c168c1f305a10b4e1298ace85a30bdc2c190a0859f03fc02e8b32859b0ecc22682a70c3614949fe42c9902a277c4eb8c35193e094a162c5f302150b0e61b8f2b086e374215fc44d1bd50ae634483f2856300040cf42ab889a0ce450f842707f23b8417a8492854f0ce4260833b29e901160228414854b011423f4217808a085a150c04506410a2e022833c84ff011435b424b808a092a13ec0451e4909ee0228326802300442fc4279802218a213ac011078901e60088078801701140054239808a08e2135c0450725096e0228cc884a70114129424d80220f4a124c045284904060228100848f0114651422f808a3ff2115c04521ad00160228004844b01141bf421f808a42c2109c011174108360228f18841701146ac42098022541a101c0451be907e6022885a83ef00441e141f3808a21c20f5c04519b507660089290839f00442da41438022050a0e4c0112641071e02281ce83870114a0141bd808a11da0d9c0451c2506b600884b28357004491c41a980223be2094c0110251068e022909c833f004419a408b8022022a0ccc0451d0d063e00893828317004499b4187808a34ea0c2c045206105fe022852682fb0114680417b808a12920bcc0452065) (ReplayFast.packedGroup 6 0x1abc3a58bbf0f5627644ef89d719ae30d45f587ad04fa01540478b031a922934598823d04be0c8c1ba893f12a606c422581af01060802047cbbf13b2335c13e87ad13ae327c697874b0f561ef4a7c813f0d12023c19183b118fe1d8a047cbbf13ae327c4ef8e63144202ca02acbbf13b2335c13e87ad13ae2fac4ef8c351a5e1eac05580010dfe09a40478a4d16620c8c101805515d2026e14a807880ab0c8c12f874b018a0152047c269177e276466b827d0f5a275c64f89df1cc61d2c3d583d50d5e1ef412394f9027e1a240478a210135023e5df89d90f5a275c64f89df1cc634bc0c6407580ca02040008097002e1abc143808f164e2e2c19180d501962be44ec89d70eae083c11c8d2f193e2fac106822b000a10e40a186ed0f562af42ac8f830a5e14dc1a0919107f201d41fd40d5811e000400b817d011e02040008017007a050a047c0170c560204143806507aa000404b874b177e277c4eb8c3517d6072c0478b031662352411e832326de040c0d881af1809023e5df89d7193e277c61a874b07aa1abc3de82470332023c0f081dc811f091c3a587bd033206d45df89d919ae1eb44eb8c9f13be30d47318d2f0f56068c06a8323088a31fc2b5808f047a07ca0eec1b51d562c7c0f984450ad5072e04b8bbf13b2335c3d689d717d6277c61a8d2f0e96005c040828700ca000437f8269039629345988323041a077401e81e115d22d5c70c87ab02960a7c06293a883bb0a1c99541cb84d22efc4ec8cd70f5a275c64f89df1cc634bc3a583d50d5e1ef4123819903c20a5c3d581a301aa06361918c7f011d0356510814b01a901960408001143e019456f85f1169a07140a1417d95be07846e640658102287c00b800100ca0db41ea80970d5e2efc4ec8cd70f5a05f413e87ab031a2ba499587e7038b0ce42ee418d977e275c64f89df186a398c4ec8d2f0e961ef412385fb03321a2438582ef07ee200c63f80b3847624f4059417d802e020427b800082b718ac2d8862502ce07a404982310559052e3d687ab0346097a06ac1b5127e261c17f8448817b13bc23240818002020404b8b11002e151458d879516261bb421190c50332205450e8b07093e091c220844306361abc2d8856b0ab23e0c29b93f28103025c00b8081019627644ef89d719ae34bc02e8e63193e2fac3d68c8116762bbc05e827d0f56097c06a90e1163a10c411e936f0d9e34545a281b10bf608e418b40d58f56097c49f86af06da0354059c74b0f7a091c0cc86890166112205ec0cb13b2017459d874b15de275c64f89df186a00043578287168a1ef41238199036a02f48708b1d047a08e40a2c1f30ad502f631585b10179032e5348bbf15f102f614389d900ba2d1416d86ed101e02f48ee40818002025c00b82690102032c083c29500f25012065d0e10e962efc3d5807b13b2277c4eb8d2f00ba398c64f87ad19022c740478b450d9e032a047c74b0f7a41ec14540818102000404b8017011e1c7414a9404811f2efc3d589d919ae017413e808f01ab2d149f080cb8f2a056a047cbbf13b234bc64087ad04be243c4eb8c9f13be30d4731805d0e9609a400086ff0f2a1ef4123810102b6066421c87f9099a51d42538499296e0152040c269012e005c3578287011e02045c58b2705ce2cea040d0e1050e1d2c5df807b13b2277c4eb8d2f00ba398c64f87ad19022c745a2907b0f7a0202047c0170c5616c481380cb011e5012065c0170c5616c41438001012e2efc4ec805d168a1e54123815b08721bb4a3a80bd8a6e188c183862721764efc3c4409987aa0b94a13870b0f6e04e2032d3e100c900f61e5803c812f2c545c28017012e06449f88afd017a00044ef89d707aa30d464f809907ba16a447b8fb30c1e1984332915520ee0c346608d77173214e412992b91719026658a8097017a005c04c8b99015721e42298f308133048c5c28b15012e06449f889d717d6327c4ef8c3511fe02f457e874f143e2cac11e82d6812f005c04b801b162a0e8c571871d060600c204bc01700020a5401f8079879607743b5814b013100fe14a83dc802f00fc00b827480ab0a7c14c88ef0195012e8538078802f00fc00b85bf012e012c5868a3116d62dbc25b8b2315ea458456d8bbf064607bc107936f13be275c03d8c3517d60de40838105035e380460786e10f01012e01f84ad007e15f401f8017012e0154143863313e616fc0f287ab03d61eb43ca8403082210245df89d717d6277c47f89d91a5e0794143884d0be6012a02ac5f300a9025e01f80170b7e000437f8269012e0a1c2a280ab14622dac5b784b716462b6c5df87ab064627644ef89d7040601ec6978c3517d61eb414f829904be23bc06280cb842a035418f40c58482303c1bc81070e6d02ae04b803f002e16fc19481e2812f00fc256824d04d200fc00b85bf015628c481c8b6b16de12dc5918bbf048e0c8c4ef89d7088a01ec7318c9f012d02ae01f80170b7e0c9c18940978f5a02063d5828a802f00fc00b854508b2020420f8001012e12dc57a81ef166e01e419c86ed2196051204bc57d13e60a1c319841f000207940f58403012e01e419c86ed1e0a07c46908d9b2465025e20f82870c6607940f584092691020600b84590766394401f947525321dd405d405f87663d1c03c8459054e36448ea4017807e12b400b805f0dca))) (q (q (ReplayFast.packedGroup 6 0xad42f1402b8002067c00ac2950601003e00082b7002a070400782b10072174200ac2b10dd2003e00a80bb002a0004007830105f20a1413081690f7a045415881bf002e09941398323047a06cc21c8001037e044489a84d701a622cc3bd862d038e100c1fe82f5091d005e0008111038a024200ac001001e0c04130816903ca0be414287bd05621bfc08a82b7037e0aa40888095143e099411e8239036610e422380150382022411e87bd002e27f470482371c021eb43d586e10a1e00aa00bc7bd043e005c184814b12aa00c64f78e09040100562d48001037e0254088913509ae23dc06984850c5a071c201813d05ea0ff404880ed0e2e0b74773400f801e005405d402b8c7e1eac014c7bd0476097c14c8017129a27f470482a1181e1172012c3250812071a00ac001022209843d5800102220aa40df8261050a0adc1588169001e070404a810904ca00540448123004a27a464f879f002d0096044863f0f7a1eb40a5823b0fea005c4fe8e0f004a01a40c3868305ee090c2228374804b1a140d2824a802f052400b4015811209a43de8015138627ec3d58074802b022431f87bd0dfe335c3d6814b0f5608ec14c894d002a005c4fe8e09181e11740a682a10dc2143a00bc27f043e0c5a00ac04f0ed60f2c134807f0292111c2d989fd13fe06cc7078e6304660ddc3fc829b0206161410d802504e1003e14a82b08003003c00b88a90001003e007810d00520e4400d8015032100a6007809701fe00a4029401f88860ae2007c001001e0e4400d80150322107c01380a0802b000400b84af04aa00c4a59845702a6202c637400f802e0004007804900ca00a40418015143a2c6c015805115d629a424f8b0722061d746998349253a251492782bd23220d0492e4015810600a403280490002003c0b28001001e00ac04c80150eae1ba400f402b8002003c04d8016802b0c8c40a807b13b2275c6978c9f17d61eb4015801481370754276869924dd026656985f10dd22c7a03ac27f0f5a0a2a00ac27f04560052032c001001e00a403240498002003c00b84af00ea009c04c8ad1143a2c6c5758a690092127c5839103038a52d204cc001001e009c03a84af012e02642f88b5726be2bc42268757005902662578acf15d21d5c0f78ad5089a00b204bc0010dd2003a041c0010092005a03ac001001e12bca4b8a1f00cb2b8c2f886e916a100b669980650f6e19ec0cc4017800200b400b801b00ea003a00bc0010d62005a016c017000200b400d800f006b1d744098d3309da36b43ef8d91279100b600b8545000200d40c88027001d005e00b86e5005a006c0c89385083d01d637480ba80cb13b43ae8ddd112a055a016c001019e003a014c0010072003a013c75d0ce1005e00080170722006c0138bbd005d005e000800f0dd20b6200ad4f905c1000600b80830156005404b80d9016e03d4086802902160e8c5df89d7193e277c61a874b028e084c0738199027206d40168001022500b65f58c9f07460c8c11e80a503e63454082817e8003005407380b701ea0434014810b07462efc4eb8c9f04261d2c0cc808307aa277c61a8001002e0db401685fb058604940e2808e805b039c4eb8c9f042604e40da89df186a02dc07a874b00ca01d40164083802a025c086805b03160c94041402d81ce0f544eb8c9f13be30d405b80f50e960db401682c30249025e00a810d0052042c1d18001052a0ba2047c5f101fd020e00a80b701ea0434014810b07462efc4ef8c350e96005c34b86cf024a07640c284dd2011020617e85e08053005c04080ab0102005405b810d0052064406589d717d6277c61a80d901ea1d2c10980e7033219ec50f8113047a3ce468a4081802a02dc08680290322032c4ef8c3501b203d400b818b05be044c8d686cf024900a6014809b002d01d62b381d880530054086801700620c0c0004015802a005c014801b162206441d1854915bd0156263813502b20c6200ac015012e005c3ca8b13014200a400d8055083e323c08c8d7708ae406440684fb178101561288ad10be20a545844015805200540c88029003611341c88017054e51d4728869501790056014801b002e01540c8854907460054574405580aa00a41d183a10322025c00d8391002e1ef43ca874b06da020402e89a713f604fc7898ea10bf619ec34484391ca24a642f084dd00e902062668b3c80ef16c4315902680ab015401440758e561c940f688da80ab064400d8017007b0bf424a4029812e005c357808100aa28742a2842316222c6c40a90c50f2a091c4ec89df13ae06644b58c35193e06d401e87ab29f200a458283b1181e0c5c18484db12b61eb403a825f1c0218ec37081eb0a4606040954075902a275c64f83b105ee259448689df0f56398c080851680531e545898001143e0714014403d80aa2c4404b80170a8a2c6c21190c5007a0202016c6ed13ae327c1b68099005900f61238199036a20544eb8c9f13be30d43ca8b1300021abc01e8aeb00ca2c141d8823d028901960cd815a807b091c21c87951626066433d85b100ee2c24000803d21c900b611f8f83003214bc0b6861a805700ac0168cca80ab020404b801700ca01d40558055164e2e2c04191db002e0154083800081070c8c40a87ab29f201ec4eb8c9f17d61eb483d822b1579015600b8081015601d403283d5012e) (ReplayFast.packedGroup 6 0x2dea023c0710305006e2d4860f008e3ada001c015000603d407380dd0dae1d1c02d81470d5e20544ec89df13ae30d464f8beb1d42089400d811306562a5473a817b029a0904054401b80020cc42d4828d00920cec00c92b5016e006c06140498002088c10c915504cd000e09688e1102a27646958d6913ae2fac64f80490392000c0278053803e03342fd8b2528a60cac21f8e750016080c09d404f8b5231045934049802a000c00cc001075a16a467b8331067635c4a5280190cc20344730859309de517c16a4003802a3d44000860f0c56000c049853702b9011e3158cf725fe189200ac0150096011c81b804f00920722027d03704ae27646958d6913ae2fac4ef8c3519ae013c0298b8b16622dd44808b0308e21b5c19587af15721ec47008c2704be15a42b24053a06e095c4ec8d2b1ad2275c5f58c9f13be30d40298b7715ee264c592405399ae1ec40298b6b164e027c3d78ab9189a0cac11786830ec5014e3d880b115ea264c591404f800240dc12b89d91a5635a44eb8c9f13be30d459d8b1d168a2bbc59b8b39209e08f43d88149043e499435e87b70c8a07ac06484031f3e4aa49a4404b81ea016c07380dd01e2044c0c78747102a27644eb8c9f17d604e462685f30015011e00a81c9008e04b4024c81513ae327c0248b8116d22c9421f8cc6809320544ec8d2b1ad2275c64f824d019a2dac33f809e808f000400a85c70063195c3594015802a03d407380dd01e21b5c3a3881513be275c61a8c9f010a00c401282c4807b00043a3881513ae327c1989265027208cc21c83868063039c02d881513ae327c62689df186a27644d8836d04d2035c000881513ae327c07383311ae20cec00d81a7198e1edc21c83ed28e9006e32b86030125005600a85a90035009600082051af9006e7a8801780020cc48b98f63011a4c2a00ac00100860eb41988d711f320bf400a84d318ca39843bd811f0cba15cc7c7862d0a1614240968115052636c40f5401580020cc419d82fd0c063982007c345000100360a7862480030034007801b0002012401384af00290036006800f00360004088801727c2024200bc001001e005c18282f902d2098414287bd0092003c00d8001050a00341c881bf0222017414a803d0512070431b840903ee411433d84390102394494c4017801a003c00d80010a92005a006c00d004a0004024800d001e006c25782f9002e0c12012c00f0d62006a00bca1f0601005618282f8801b0124007801b001a0e4400080150382005c08481ff0062004a00bc0010d2100560008111056e00341438633001e006c024839101f6012c18789ef123206fc1448409064a44d426b829501a60be41aa8305040e1272006c00102d2067c000801503820a14007801b037e005c15b800d0ba1005e0008015001e006c00b8301021202ea00bc00f0036000450f8305008e0be200ac001001e006c00b8014801f00040888091001e00943ea8d33056100c622c8109245640640fe8d20804b003c01880248073106479b4031800204443678090804b000400980250062012402980bb0002003c229828702220adc31981bf012a287c131804f25324ecc01c8d6280a700c405d8001022200c40e081bf004a003c02f8265064602241348287056e18cc0248261010e100c3d5820b0a9609ea01cc6ed010e0cfc8c888c51f3900960078287000200c40e0859d02220adc319816904c206fc144832505460094a5c808901b61b8401c82f90f56016201cc001055205a437186e106e623bc13481e68063012401c8030809f3c141f0840305d900e60008261022200e400081bf001e16a4025826506460a1c08882b70c664ecc268804f226a1dec0ce85ac809f16a49d984d12266034c0e38403010d00c60008111001e0a1c15b8633037e0a2401280d3226a012200ec0310221003e007801d08be0126000819e80631e940af402b8c4211f200ec00104c205a402481e505f2007401581c1033e1bfc00781bf0222013c018826500a60242018c59d050a1ef41548111064608f411c808904b606cc37086e3088e019434382f1062e255c018814a80cb044431b859d050a1ef4154813f03ee27f420787ab0a1e0a644a682a080a700040cf86ed089a38d494c8f871e0a29649df841b0cb1013e000811101220136029804d06a24ae2026c5b100a610640754049803a0004015826102d2067c00781bf0222013c04881c103720c44029859d01be09a414287bd0d5e0aa4088805d04ca0c8c04480490d0e1a2403282eb06120c5c47288a50296074402689ef13d2234c0bf8105025d01961218445036501763b582a7089a4fa4265947480a716c4315814f01260912027c0010056067c03c800e8093044431b859d01120a143de82a9027e07dc4fe89fb081e1eac48c81550532152ca1c8056803b000401581c1050a09840b487bd001e06fc08883010512017400e89fb04ca04fc09c8549076619ec21c81b927fa394406f9299004a18b431b80910a6e188a01cc795050100ae000819f02d2003c14281110b5200ac0ed804905f2013c04885a904c21ef40df81c5007209948aa8323047a03ac21c81b2809f0004130816900920be400785a9033e00ac0ed82850f7a06fc0888095143e1e0c132823d036610e407580908093000414a819e807316a475b85af11660d0477583ff01de)) (q (ReplayFast.packedGroup 6 0xc37985ab07ea504200bc0010006004406080030de60a4437480170b5231e4248811f249e047200bc5ab002d00460008003000e0f04198816100223d44000875d1a7e4f5c388401180d6000a002c10f00070014027810b0022000c030808e800b004400186cf010a000c0368063009e01ec1439365000a1d2c8ad4005902a1eac4ec897119ae1eb472586370b3a01f4002879505322b845c18b29065602fc022408580da013c1ee407b80020eac235809c80c70044031800280bb000443c8d5300ee223c038805c80db000c008806190f240aa02ec6610b2e060c2ed86c88023013c13a804f002202ea02cc29500d10046008800100060a1c44484ce8023013c05d8003025a20544ec93ad19ae01641438c951ea2100c00082870b5207d40ba880f1ed20a740e681d7077e174c11684d300da004202cc00f00c1013e00180418002002484780008033010c000400d99f60002005c7430019000e0008003001603d40738041042602dc3a58019177e091c0d389df0872063c0788c35075601d49fa8ec7046601ec0e74019801603d410980e700b6000c00c8113031e0cac0d9823d052a036200cc0030016010402b8001075616a400c915f02e1010600580e701ea000c05b804f048e10e40c7801b022a010202bc05904e901562d886ed00c9002e001800b171629345a2805d049a2e645df874b13b21eac66b896b0f5a4cac3b8808516ae18dc2ce85d9000a256414c808716620cac101817900ae1b8c0ac80550ac6415a043c5f100ea2ba2042c24d010700042d4873a80a7000419883ab1f32014c447405d8016000c02e805f96ae093400089c1287901760f0824c80a7000426c80710c72060a01ec4d50bae000200fc00109b21344386805c80170004001800b0e86003401e89c1003e0004a55929919ee49f403284010bcd00f6005874300060034616401f80a61d2c1ee401582662bf2006c0010fe22eaa005c015102a27644eb8cd7193e2fac02f800d003e00f40e1868701020cac21f8bdf045e453c00581bd1bf60bdc1848127020a1dc42ce85d9008a028a040ca21093e2caa01ec0010006005440a89d7193e017c006803d075601d4763929900fe06f40328171087203da03fc001075601d4763807b80021bb494c8075075633ec67b8051118649f426582f30bc2142c2b7852d23361b0c22b930480eb46cc000403d822a00f421c8041087e070c33f8b228083000419883ab00ee223c03893f52032330c08f8dbf03be089c7a7403d9e26331c81c400d8002017c40a89d7193e277c61a8e6313b2335c00a80030b6201d4357862b007a006c0e1804114422cac58f8ea10f7a1e5412387ad0f5617640028b2904be0fa437684a70ab208943fc86e10dc60c2c18c8f830a6e14bc05691ab13764a043f1800c80f300042d8807301ca0d3492b862509f2424a03bc00107560cc4036842b032a52b4983400b93ae2fac64f89d9087e002c5ef40758002017c01b80010b620cc4019405f8002205400185a9009e1cec4eb8c9f0006017c2e781c280bf017c034c4cf0001017e3738000809f012c0014015802a2cec3a58b3e802b000c40a89d919ae0054599805f0bfe100c027800106620eaca568363040a4b6202fc01500be12d2032ce790001017e00d804e802b0054001405d9f3e023499d405980020f041b3404b8002135c89a803101f1005600085a9002a0a342f18071111e135c14a925722c900560008b370be60a0c56a40058c9210342f54003800a005400180f500b6039c06e804b01fe044c36b87470d5e0cac40a89d913ae05342ce803c800b00540018005169600042f8800715b900f621f832b193e2fac01e8a94800b226400a8003000a014e0008b4d0be2001c56f404196762c9c21f832b193e2fac04f803d845e058c01e400580821abc00a80030dae1d1c3d2881513b2277c4eb8d2b186a327c5f58d690c7a089402980cd000a0a9421f81aa800b2c7c963832b02f60012029c0150006013e0008b330be2001c56a4041800200540018036807b05ec2b54015802a000406e80f50e8e20544eb8c9f01ce084c9328139046610e49fa401580020054357812d007a2ddc5c08b39146a20544ef89d7186a327c7508b7b2906127c123813f0872110c9fa856b046607ca01ec0a711321d1c40a89d91a5635a400a80030f4a0724066807707b9006e00085b119ee49f424a401580060bec00192dd00064a8c00a903704ae27646958d6913ae277c61a8003096a4e3c3d88c9f007a02c406687b70a8200041d583310192230c37d87890f1614d40fd8457070d005609680032546000c96e8003096a20544ec8d2b1ad24e3c0008331067603342d886030101000e0019037002a037440a89d7193e277c61a80e701ea084c6a793ab027d00560019037102a27644ef89d71a5623fc61a8beb1ad2006c00a8b8b16622d145c08b0308e21e9419586d7047a1ec461380e106f238040a6843d0ad2128c05c85830612010418f40158036000c81b881513b234ac6b489d717d6327c00a804f0392127c00f805315f22c9c04f826b06562f7c73a914f0d0e08bc0518235020a0c5c558835a809f00042d4860f0c563adc7a880930c4a4fdc0e6948525fe087415986fb2229006e47080150036000c81b881513b234ac6b481c9093e2e1481b881513b234ac6b4849f019a) (q (ReplayFast.packedGroup 6 0x1040188061008a3e5c04d8150800f0224002808d000d00660018031000a016c03680a500ea00ec67f40118082005c018805b089a01b4052809f00d633fc389802523964f0c160848d07fa06dc0b94007800e0064995400780322054044800300c202c400385f11819001e04480030046006440a89d7193e06f403089df186a10e4003851301060dea003c003000a00c403080a7009e0bd40b3803303c203f4008808102de053c039852b000d00ce08a89a880330064044824d0106017a00cc033004620544eb8c9f13b225ac66b89710112001400183d500c202f404a86370b3a17fc03e80a90f5653e403781890be2060406485c915a6415c123827f088e006204ac81513ae327c5a88b4d14522c7c6fd94f9048e09fc2238095061102f6044803301060162059c6ed0a5e0e2450783070a4a05ba054c00507b900ce0018089009a00ca04acaf1163e001456b881513ae2fac4ef8c351d563114607872b0dc20c7c082872280670224002804b0175008e01180890b760014001803100c2016c03680a500ea019a011c08900464cac0448023102a275c64f81bd087200be011800500060104018806100b601b40598047005e01ac05480332376009405f81150375008e011800280e316a404a803280d701c4013806a80471bb402a8e352532239c01180010a9a283a058c9d7193e277c61a800500060f545748adf05a62b82044c03d000a042c0478089007a02dc00280030162032c06685a90596030a044c003011202ac0584089807a037407a86d7016e000c10980b10112036405e8c450225033605e80028197022400140b1807a001413a408b8006010412e4089808202c40458661017d00f601e8f50805f001400183d5005e2d5c1648b4c807b0014104803d0112000c05e85a9000600c40028209008217cc0948095030600e415a83e707fe12e46bb40c9800a5012062c005017502f601882bf1f62027a05cc44f0576029a044c00301120a5c00285f10d7102267a88003008216a486586f90df602f404480b880871a242238116802b010c00a4001a05e0002060c141000102fe5058000817b51ec00040b986de0002059d3f5000102c61638000815b128400040a9911e0002053c8dd0001029610880008147538c00040a18262000204fd2a5000102761a680008137514400040999f3e000204bc51900010256146800081270304000408d82420002045cd71000102267ea8000810f53940004085a90a0002007c00f0825020612c800080f746ac0004077a85e000203acec7000101be007850680db1084000406ba0860002031ccbb00010186604800080bb3914000405b87560002027cbe3000101261ae8000808f0d8c000404586ca0002020c333000100de00780e28063105c000402d86b20002013c22900010096110800080430f040004019855e0c5a003c62b0875001600080030666105c1e0800729c612844ca836500de03a40028287199a114c0b988dd03a612aa003c0030032001400083c1082e0a1c666845311ba3ec417a836b091a03cc0e9869e800b00140008003003223ac0034005800200640018f9b022a00dc00083c1082e113424782f5057d000e0028003004a009c7cb8021005a017403d402d8062009c05d4021800600940108027808200160008005004e048401640438e96476a017caf1074a2b5a016c001005a000c1c88005004e3b1c0128f9711864a643778064804f0004003802f004e0012017c07500020014012811500ee223c27e8000800b00940018021000227040128003004200040128007023233ac6ba85810a420012016c001004a000c1c8802d1f2e0cc47cc802f111e01c401880338b52178a018c02f00060094016800107223e5c1988f99111e01a4018402f804a000c016802180421ae41d28276805b0a0c0004025805a00040128003008600ba012c001006601141138331004a000c1c8851b067636fc62894a50bc901160128075041200cc01ec5f1035100ce0008003004a0cc41c885a91f32011c6b8402580060064012802f005b00040168c20805f06ac1ce8208804b000401294ad005b00f48d54025803204a42f98208804303641d2810a801307d4000400580020cc4012811919d635d401985790b02468c01740038002000c0048021000900260018005001200ba002c00501ce016c00180450dd61d740168113031e0cac2768d330e7a1edc11981b2805b00040018045000a02dc073861d01b21d5c000875d29561bac0169299217d011600280b701ce016c00180dd176a275c64f8beb0092044c8388bdf1cea01140924049800a000c0458001075612440358274808b1edc28e4035800218e492b9430804300d409040178c3a0002004c7d50de61ac41d384c2800b000400b8003000a1ac40048120802f000400180050d6200240608003000a1ac400081f50b52307c7a840118d820002002c0010006004406080050002004400180c1008a005c00880030dd200840288197009200042768e470b5231e48889157294a1a64146818326e214e43ec8fa6809320544eb80030dd2093484b85a918820202010c00100061d940278021101a3e7c146818309ce0e547ae804908520c743c282e2804300043b283bf0de635c47cc866109a6165c50580490aae093c9c68020809f16f400140458002004400180c10002) (ReplayFast.packedGroup 5 0x1100060004005875d003e024a001c0010dd2002a000c00500060244005800700120a1c36782790176006c01086cf0dda0a1c000880d0132021408d800f09960bcc272852d0d5616640138049005a15c40bb850b00e604dc0d04001901e4a640128001008e135403d400980161bb400680092195003e6b180990dda1c5c5e584a9018d0036003805b00161bb407d806480170054001801c800f000c0028091000a0054001800f02d2067c376800d03ca0be40098007038218dc2ce801704ca0a143de87ad0f56006405c94a5003606e40288399004627f409c800b087213542cb80c1219e142a011c01500060be411e81e51c1e3824700872b09ba3a2c391400b802a002c02087bd04fe17ec09c804308720c5c01c93ff04bd006e01886ed004202b405180a1253214b4179401980060054002800b0f561eb4132823d0f7a0a2405a905b1b66096c4fe89fb081a1b84704896b04be1cac4a98248802f001400180910006003c0cf805300fd004e0018169033e003c00a80050006006c132862b010a0a143de80910dda0134015800d00f60be411e802907220e6402381b9004e01da007c015000a000c0b482850f7a067c15b80130cfe18cc09f80910f5a1eac4fe89fb0dda38244b5800d05f207945388237001e01a40e0400f802a002c3de859d02d6060400783d70aba0f6c37081f88027004400280150006067c37685b10032070400b8265056e05a414287bd0f5a1eac00682f903ca08f401181b9073200a405c860303d202cc03c819300260d4418340298006099414480b52835008e00185b1033e0a140b481230042008c05c80a30c0602ca011c003000a0054005863f04ca1ef43d28289016a416c6d9840d005227f414c8e0f118e43dc0578036803f1bb404e870f09aa025c03b40198006012c0cf40178006067c001800500aa024200ac00304c1004e8c8805d02ce03f404080728023000c009400b80060aa2002c1110007000c3a1800b000a02dc0d687570dd6018c06c400580160014046803c8017002c001801500220014064874b007d002e008800b000500460968002800f135c01a40038006001c05580c50112000c003828701560162003c005000e042c04780050112023400380890006018406c80f5016e084c02b80110226005c95e8124802f000c0308263006a01c4043801f0139004604480030b7600ba003c089000a001c0088023002e00647cb40238022001c0448391000a01d40018041006201840228f9700da019a008c0070112001400180230066005c7cb808b002100ce00385bb0112001400180611f2e00be226802e804702240018391000a))))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2471399 : (runProg 6 (evenMask 217) (s2471399,get4 s2471399 0) p2471399).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1_H4_R1.H1 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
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
  have Z292 := (m.upC 6 0 [2, 14] (by decide))
  have Z294 := (m.upC 6 0 [2, 38] (by decide))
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
  have Z377 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z383 := (m.upC 8 0 [10, 0, 40] (by decide))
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
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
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
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z498 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z499 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z510 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z513 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z531 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z537 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z540 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z542 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z543 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z548 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z558 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z561 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z583 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z584 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z587 := (m.upC 12 0 [13, 8, 44] (by decide))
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
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z641 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z642 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z647 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z650 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z651 := (m.upC 13 0 [9, 5, 45] (by decide))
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
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z763 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z775 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z781 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z784 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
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
  have Z898 := (m.sepC 18 (by decide))
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z911 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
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
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z953 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z955 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z956 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z962 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z966 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z985 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z991 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z993 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z996 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1009 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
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
  have Z1056 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1065 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1071 := (m.upC 21 0 [23, 29, 5] (by decide))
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
  have Z1118 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1120 := (m.upC 22 0 [23, 6, 54] (by decide))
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
  have Z1170 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1189 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1190 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1191 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1194 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1216 := (m.sepC 24 (by decide))
  have Z1220 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1229 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1232 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1234 := (m.upC 24 0 [28, 16, 56] (by decide))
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
  have Z1280 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1281 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1283 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1300 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1301 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1303 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1328 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1333 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1351 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1360 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1362 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1373 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1374 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
  have Z1377 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1378 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1379 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1383 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1384 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1385 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1389 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1390 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1391 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1395 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1398 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1400 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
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
  have Z1425 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1432 := (m.upC 28 0 [29, 30, 60] (by decide))
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1440 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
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
  have Z1486 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1487 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1488 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1490 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1491 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1499 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1500 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1502 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1505 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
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
  have Z1532 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1545 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1546 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1552 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1555 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1558 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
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
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1615 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1619 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1625 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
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
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1650 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1655 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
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
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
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
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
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
  have Z1799 := (m.sepC 35 (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1835 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1844 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1857 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1863 := (m.upC 36 0 [38, 32, 44] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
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
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1921 := (m.upC 37 0 [39, 53, 5] (by decide))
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
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2002 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2003 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2072 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2081 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2098 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2104 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2107 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2121 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2248 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2289 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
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
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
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
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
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
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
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
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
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
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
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
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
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
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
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
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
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
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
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
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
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
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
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
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3909 := (m.pairC 1 0 26 0 (by decide))
  have Z3910 := (m.pairC 1 1 26 0 (by decide))
  have Z3911 := (m.pairC 1 0 28 0 (by decide))
  have Z3912 := (m.pairC 1 1 28 0 (by decide))
  have Z3917 := (m.pairC 1 0 41 0 (by decide))
  have Z3918 := (m.pairC 1 1 41 0 (by decide))
  have Z3921 := (m.pairC 1 0 44 0 (by decide))
  have Z3922 := (m.pairC 1 1 44 0 (by decide))
  have Z3923 := (m.pairC 1 0 47 0 (by decide))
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
  have Z3939 := (m.pairC 2 0 7 0 (by decide))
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
  have Z3957 := (m.pairC 2 0 41 0 (by decide))
  have Z3958 := (m.pairC 2 1 41 0 (by decide))
  have Z3961 := (m.pairC 2 0 44 0 (by decide))
  have Z3962 := (m.pairC 2 1 44 0 (by decide))
  have Z3963 := (m.pairC 2 0 47 0 (by decide))
  have Z3964 := (m.pairC 2 1 47 0 (by decide))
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
  have Z3993 := (m.pairC 7 0 41 0 (by decide))
  have Z3994 := (m.pairC 7 1 41 0 (by decide))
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
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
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
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4040 := (m.pairC 19 0 47 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4048 := (m.pairC 25 0 26 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4055 := (m.pairC 25 0 47 0 (by decide))
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4066 := (m.pairC 26 0 41 0 (by decide))
  have Z4068 := (m.pairC 26 0 44 0 (by decide))
  have Z4069 := (m.pairC 26 0 47 0 (by decide))
  have Z4070 := (m.pairC 26 0 49 0 (by decide))
  have Z4071 := (m.pairC 26 0 50 0 (by decide))
  have Z4072 := (m.pairC 26 0 52 0 (by decide))
  have Z4073 := (m.pairC 26 0 55 0 (by decide))
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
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
  intro h44 h54 h58 h59 h64 h96 h100 h107 h120 h122 h123 h125
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u32 := (R u96 Z1587 96)
  have u36 := (R u100 Z1799 100)
  have u43 := (R u107 Z2170 107)
  have u108 := (R u44 Z2223 44)
  have u118 := (R u54 Z2753 54)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2471399 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R u57 Z2926 57),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u65 Z835 65),Z3885,(R u65 Z835 65),(R u65 Z835 65)⟩,(R Z1480 u125 125),Z2291⟩,⟨⟨(R u7 Z296 7),(R u96 Z3309 96),(R u7 Z296 7),(R u7 Z296 7)⟩,⟨Z977,Z3970,Z977,Z977⟩,(R u96 Z1626 96),Z2386⟩,⟨⟨Z473,Z3515,Z473,Z473⟩,⟨(R u71 Z1152 71),Z4046,(R u71 Z1152 71),(R u71 Z1152 71)⟩,(R u100 Z1835 100),(R u54 Z2542 54)⟩,⟨⟨(R u6 Z641 6),Z3746,(R u6 Z641 6),(R u6 Z641 6)⟩,⟨Z1360,Z4152,Z1360,Z1360⟩,(R u71 Z2004 71),Z2738⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z3103 u108 108) u123 123),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z880,Z3909,Z880,Z880⟩,Z1513,Z2320⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3351,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨Z1004,Z3986,Z1004,Z1004⟩,(R u1 Z1653 1),(R u107 Z2420 107)⟩,⟨⟨Z521,Z3572,Z521,Z521⟩,⟨Z1216,Z4068,Z1216,Z1216⟩,(R Z1874 u5 5),Z2607⟩,⟨⟨Z682,Z3780,Z682,Z682⟩,Z1390,(R u57 Z2074 57),(R u54 Z2761 54)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R (R Z3205 u118 118) u122 122) u125 125),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z913,(R Z3931 u120 120),Z913,Z913⟩,Z1549,Z2342⟩,⟨⟨(R u65 Z396 65),Z3403,(R u65 Z396 65),(R u65 Z396 65)⟩,⟨(R Z1053 u69 69),(R Z4008 u120 120),(R Z1053 u69 69),(R Z1053 u69 69)⟩,Z1710,Z2465⟩,⟨⟨Z574,Z3610,Z574,Z574⟩,⟨(R u121 Z1261 121),Z4087,(R u121 Z1261 121),(R u121 Z1261 121)⟩,(R u6 Z1909 6),(R Z2646 u123 123)⟩,⟨⟨(R u71 Z726 71),Z3826,(R u71 Z726 71),(R u71 Z726 71)⟩,(R u96 Z1413 96),Z2124,Z2813⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3247,(R u70 Z271 70),(R u70 Z271 70)⟩,⟨Z947,Z3948,Z947,Z947⟩,Z1572,Z2366⟩,⟨⟨Z440,Z3470,Z440,Z440⟩,⟨(R u70 Z1100 70),Z4027,(R u70 Z1100 70),(R u70 Z1100 70)⟩,(R (R Z1770 u36 36) u43 43),(R u57 Z2502 57)⟩,⟨⟨Z610,Z3684,Z610,Z610⟩,⟨Z1312,(R Z4136 u120 120),Z1312,Z1312⟩,(R u7 Z1971 7),(R u100 Z2681 100)⟩,⟨⟨Z792,Z3863,Z792,Z792⟩,Z1451,(R (R (R u107 Z2217 107) u108 108) u123 123),Z2850⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R u121 Z2942 121),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z847,Z3897,Z847,Z847⟩,Z1488,Z2300⟩,⟨⟨(R u71 Z302 71),Z3319,(R u71 Z302 71),(R u71 Z302 71)⟩,⟨Z986,Z3974,Z986,Z986⟩,(R u96 Z1631 96),Z2398⟩,⟨⟨(R Z496 u43 43),Z3522,(R Z496 u43 43),(R Z496 u43 43)⟩,⟨Z1158,Z4052,Z1158,Z1158⟩,(R (R u100 Z1846 100) u108 108),Z2570⟩,⟨⟨(R u6 Z650 6),Z3756,(R u6 Z650 6),(R u6 Z650 6)⟩,⟨(R Z1371 u123 123),Z4156,(R Z1371 u123 123),(R Z1371 u123 123)⟩,Z2019,(R (R Z2747 u118 118) u125 125)⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),(R u57 Z3111 57),(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z889,Z3917,Z889,Z889⟩,(R u96 Z1518 96),(R Z2327 u125 125)⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3372,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨(R Z1027 u5 5),Z3994,(R Z1027 u5 5),(R Z1027 u5 5)⟩,(R u65 Z1670 65),(R u107 Z2425 107)⟩,⟨⟨(R u44 Z540 44),Z3579,(R u44 Z540 44),(R u44 Z540 44)⟩,⟨(R u57 Z1226 57),Z4072,(R u57 Z1226 57),(R u57 Z1226 57)⟩,Z1881,(R Z2618 u59 59)⟩,⟨⟨(R u7 Z695 7),Z3787,(R u7 Z695 7),(R u7 Z695 7)⟩,(R Z1400 u32 32),(R u121 (R u107 Z2093 107) 121),(R u54 Z2766 54)⟩⟩,⟨⟨⟨Z141,(R (R (R Z3209 u118 118) u122 122) u125 125),Z141,Z141⟩,⟨Z924,Z3935,Z924,Z924⟩,(R Z1555 u32 32),Z2348⟩,⟨⟨(R u65 Z405 65),Z3417,(R u65 Z405 65),(R u65 Z405 65)⟩,⟨(R u6 Z1065 6),Z4012,(R u6 Z1065 6),(R u6 Z1065 6)⟩,(R u100 Z1721 100),(R Z2482 u108 108)⟩,⟨⟨(R Z578 u108 108),Z3632,(R Z578 u108 108),(R Z578 u108 108)⟩,⟨Z1280,Z4115,Z1280,Z1280⟩,(R u54 (R u6 Z1925 6) 54),Z2651⟩,⟨⟨(R u71 Z732 71),Z3830,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1417,(R Z2142 u58 58),Z2819⟩⟩,⟨⟨⟨(R u70 Z275 70),(R (R Z3260 u123 123) u125 125),(R u70 Z275 70),(R u70 Z275 70)⟩,⟨Z951,Z3952,Z951,Z951⟩,Z1578,Z2371⟩,⟨⟨Z450,Z3483,Z450,Z450⟩,⟨(R u7 Z1120 7),Z4031,(R u7 Z1120 7),(R u7 Z1120 7)⟩,(R u107 (R u100 Z1777 100) 107),Z2511⟩,⟨⟨Z618,Z3696,Z618,Z618⟩,⟨(R Z1320 u122 122),Z4140,(R Z1320 u122 122),(R Z1320 u122 122)⟩,(R u7 Z1977 7),Z2688⟩,⟨⟨(R u1 Z804 1),Z3873,(R u1 Z804 1),(R u1 Z804 1)⟩,Z1457,(R (R (R u107 Z2221 107) u108 108) u123 123),(R Z2856 u120 120)⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3052,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z858,Z3901,Z858,Z858⟩,Z1500,Z2304⟩,⟨⟨(R u71 Z310 71),Z3325,(R u71 Z310 71),(R u71 Z310 71)⟩,⟨Z993,Z3978,Z993,Z993⟩,(R u96 Z1636 96),Z2411⟩,⟨⟨Z503,Z3547,Z503,Z503⟩,⟨(R Z1184 u32 32),Z4057,(R Z1184 u32 32),(R Z1184 u32 32)⟩,(R (R u100 Z1850 100) u108 108),(R (R Z2589 u118 118) u122 122)⟩,⟨⟨(R u70 Z667 70),Z3762,(R u70 Z667 70),(R u70 Z667 70)⟩,⟨Z1375,Z4160,Z1375,Z1375⟩,(R u100 Z2038 100),(R Z2752 u125 125)⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),(R u57 Z3118 57),(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z896,Z3923,Z896,Z896⟩,(R u96 Z1523 96),Z2331⟩,⟨⟨(R u1 Z373 1),Z3378,(R u1 Z373 1),(R u1 Z373 1)⟩,⟨Z1035,Z4000,Z1035,Z1035⟩,(R u65 Z1679 65),(R u44 Z2436 44)⟩,⟨⟨Z554,Z3591,Z554,Z554⟩,⟨(R u121 Z1246 121),Z4076,(R u121 Z1246 121),(R u121 Z1246 121)⟩,Z1889,Z2623⟩,⟨⟨(R u7 Z703 7),Z3803,(R u7 Z703 7),(R u7 Z703 7)⟩,Z1405,(R u121 (R u107 Z2102 107) 121),(R u54 Z2771 54)⟩⟩,⟨⟨⟨Z188,Z3231,Z188,Z188⟩,⟨Z929,Z3939,Z929,Z929⟩,(R u96 Z1563 96),Z2357⟩,⟨⟨Z417,Z3427,Z417,Z417⟩,⟨(R u54 (R u6 Z1073 6) 54),Z4016,(R u54 (R u6 Z1073 6) 54),(R u54 (R u6 Z1073 6) 54)⟩,Z1727,(R Z2486 u108 108)⟩,⟨⟨Z584,Z3642,Z584,Z584⟩,⟨(R Z1292 u58 58),(R Z4119 u120 120),(R Z1292 u58 58),(R Z1292 u58 58)⟩,(R u70 Z1944 70),Z2658⟩,⟨⟨(R Z763 u32 32),Z3837,(R Z763 u32 32),(R Z763 u32 32)⟩,Z1421,(R (R Z2166 u108 108) u122 122),Z2824⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3293,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨Z956,Z3962,Z956,Z956⟩,(R u96 Z1615 96),Z2377⟩,⟨⟨Z457,Z3500,Z457,Z457⟩,⟨(R u7 Z1129 7),Z4037,(R u7 Z1129 7),(R u7 Z1129 7)⟩,Z1784,(R u121 Z2523 121)⟩,⟨⟨(R Z627 u69 69),Z3708,(R Z627 u69 69),(R Z627 u69 69)⟩,⟨Z1333,Z4144,Z1333,Z1333⟩,(R u71 Z1991 71),Z2700⟩,⟨⟨Z814,Z3877,Z814,Z814⟩,Z1465,(R u44 Z2239 44),(R u54 Z2863 54)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R (R Z3099 u108 108) u122 122) u123 123),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z873,Z3905,Z873,Z873⟩,(R u96 Z1509 96),Z2311⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3333,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨Z1000,Z3982,Z1000,Z1000⟩,Z1640,(R u107 Z2415 107)⟩,⟨⟨(R u107 Z510 107),Z3566,(R u107 Z510 107),(R u107 Z510 107)⟩,⟨(R u96 Z1191 96),Z4061,(R u96 Z1191 96),(R u96 Z1191 96)⟩,Z1860,(R (R Z2593 u118 118) u122 122)⟩,⟨⟨(R u70 Z674 70),Z3774,(R u70 Z674 70),(R u70 Z674 70)⟩,⟨Z1383,(R Z4164 u120 120),Z1383,Z1383⟩,(R Z2061 u120 120),(R u54 Z2757 54)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3158,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z903,Z3927,Z903,Z903⟩,Z1534,Z2337⟩,⟨⟨(R u1 Z383 1),Z3385,(R u1 Z383 1),(R u1 Z383 1)⟩,⟨Z1043,Z4004,Z1043,Z1043⟩,(R u65 Z1685 65),(R u44 Z2448 44)⟩,⟨⟨Z561,Z3602,Z561,Z561⟩,⟨(R u121 Z1255 121),Z4083,(R u121 Z1255 121),(R u121 Z1255 121)⟩,(R Z1900 u69 69),(R Z2641 u123 123)⟩,⟨⟨(R u71 Z717 71),Z3818,(R u71 Z717 71),(R u71 Z717 71)⟩,Z1409,(R u121 Z2109 121),Z2807⟩⟩,⟨⟨⟨(R u6 Z261 6),(R (R Z3236 u59 59) u64 64),(R u6 Z261 6),(R u6 Z261 6)⟩,⟨Z937,Z3944,Z937,Z937⟩,(R u96 Z1567 96),Z2361⟩,⟨⟨Z427,Z3443,Z427,Z427⟩,⟨(R u70 Z1089 70),Z4023,(R u70 Z1089 70),(R u70 Z1089 70)⟩,Z1736,(R u57 Z2493 57)⟩,⟨⟨Z599,Z3661,Z599,Z599⟩,⟨Z1300,Z4132,Z1300,Z1300⟩,Z1958,(R Z2673 u36 36)⟩,⟨⟨(R u96 Z777 96),Z3859,(R u96 Z777 96),(R u96 Z777 96)⟩,Z1432,(R u107 Z2207 107),Z2845⟩⟩,⟨⟨⟨(R u7 Z287 7),(R u96 Z3300 96),(R u7 Z287 7),(R u7 Z287 7)⟩,⟨Z973,Z3966,Z973,Z973⟩,(R u96 Z1620 96),Z2381⟩,⟨⟨Z466,Z3508,Z466,Z466⟩,⟨(R u71 Z1144 71),Z4042,(R u71 Z1144 71),(R u71 Z1144 71)⟩,(R u100 Z1828 100),(R u121 Z2531 121)⟩,⟨⟨(R Z632 u69 69),Z3733,(R Z632 u69 69),(R Z632 u69 69)⟩,⟨(R Z1346 u59 59),Z4148,(R Z1346 u59 59),(R Z1346 u59 59)⟩,(R u71 Z1999 71),(R u54 Z2710 54)⟩,⟨⟨(R u65 Z828 65),Z3881,(R u65 Z828 65),(R u65 Z828 65)⟩,(R Z1476 u125 125),Z2276,(R Z2884 u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R u57 Z2927 57),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u65 Z837 65),Z3886,(R u65 Z837 65),(R u65 Z837 65)⟩,Z1481,Z2294⟩,⟨⟨(R u7 Z297 7),(R Z3311 u120 120),(R u7 Z297 7),(R u7 Z297 7)⟩,⟨Z981,(R Z3971 u120 120),Z981,Z981⟩,(R u96 Z1627 96),Z2390⟩,⟨⟨Z474,Z3517,Z474,Z474⟩,⟨(R u71 Z1153 71),Z4047,(R u71 Z1153 71),(R u71 Z1153 71)⟩,(R u100 Z1837 100),(R u54 Z2548 54)⟩,⟨⟨(R u6 Z642 6),Z3749,(R u6 Z642 6),(R u6 Z642 6)⟩,⟨Z1362,Z4153,Z1362,Z1362⟩,Z2005,Z2739⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z3104 u108 108) u122 122),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z882,Z3910,Z882,Z882⟩,Z1514,(R Z2323 u125 125)⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3352,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨Z1009,Z3987,Z1009,Z1009⟩,(R u1 Z1655 1),(R u107 Z2421 107)⟩,⟨⟨Z527,Z3574,Z527,Z527⟩,⟨(R u57 Z1220 57),Z4069,(R u57 Z1220 57),(R u57 Z1220 57)⟩,(R Z1875 u5 5),Z2610⟩,⟨⟨Z686,Z3783,Z686,Z686⟩,Z1391,(R u57 Z2081 57),(R u54 Z2762 54)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R (R Z3206 u118 118) u122 122) u125 125),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z916,(R Z3932 u120 120),Z916,Z916⟩,Z1550,Z2343⟩,⟨⟨(R u65 Z399 65),Z3410,(R u65 Z399 65),(R u65 Z399 65)⟩,⟨(R Z1056 u69 69),Z4009,(R Z1056 u69 69),(R Z1056 u69 69)⟩,(R Z1715 u36 36),Z2469⟩,⟨⟨(R Z575 u108 108),Z3611,(R Z575 u108 108),(R Z575 u108 108)⟩,⟨Z1263,Z4088,Z1263,Z1263⟩,(R u54 (R u6 Z1915 6) 54),Z2647⟩,⟨⟨(R u71 Z727 71),Z3827,(R u71 Z727 71),(R u71 Z727 71)⟩,(R u96 Z1414 96),Z2126,Z2814⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3257,(R u70 Z272 70),(R u70 Z272 70)⟩,⟨Z948,Z3949,Z948,Z948⟩,Z1573,Z2367⟩,⟨⟨Z442,Z3471,Z442,Z442⟩,⟨(R Z1105 u118 118),(R Z4028 u120 120),(R Z1105 u118 118),(R Z1105 u118 118)⟩,(R u100 Z1773 100),(R u57 Z2503 57)⟩,⟨⟨Z612,Z3686,Z612,Z612⟩,⟨(R Z1317 u122 122),Z4137,(R Z1317 u122 122),(R Z1317 u122 122)⟩,(R u7 Z1973 7),Z2682⟩,⟨⟨(R u1 Z795 1),Z3864,(R u1 Z795 1),(R u1 Z795 1)⟩,Z1453,(R (R u107 Z2218 107) u108 108),(R Z2853 u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R u121 Z2943 121),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z849,Z3898,Z849,Z849⟩,Z1490,Z2301⟩,⟨⟨(R u71 Z303 71),Z3320,(R u71 Z303 71),(R u71 Z303 71)⟩,⟨Z990,Z3975,Z990,Z990⟩,(R u96 Z1633 96),(R Z2404 u43 43)⟩,⟨⟨(R Z498 u43 43),Z3524,(R Z498 u43 43),(R Z498 u43 43)⟩,⟨Z1163,Z4054,Z1163,Z1163⟩,(R (R u100 Z1847 100) u108 108),Z2571⟩,⟨⟨(R u6 Z651 6),Z3757,(R u6 Z651 6),(R u6 Z651 6)⟩,⟨(R Z1372 u123 123),Z4157,(R Z1372 u123 123),(R Z1372 u123 123)⟩,Z2025,(R (R Z2748 u118 118) u125 125)⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),(R u57 Z3112 57),(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z892,Z3918,Z892,Z892⟩,(R u96 Z1519 96),(R Z2328 u125 125)⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3373,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨(R Z1028 u5 5),Z3997,(R Z1028 u5 5),(R Z1028 u5 5)⟩,(R u65 Z1673 65),(R u107 Z2427 107)⟩,⟨⟨(R u44 Z542 44),Z3581,(R u44 Z542 44),(R u44 Z542 44)⟩,⟨(R u57 Z1229 57),(R Z4073 u120 120),(R u57 Z1229 57),(R u57 Z1229 57)⟩,Z1883,(R Z2619 u59 59)⟩,⟨⟨(R u7 Z697 7),Z3789,(R u7 Z697 7),(R u7 Z697 7)⟩,(R u96 Z1402 96),(R u121 Z2096 121),(R u54 Z2767 54)⟩⟩,⟨⟨⟨(R Z163 u36 36),(R (R Z3210 u118 118) u122 122),(R Z163 u36 36),(R Z163 u36 36)⟩,⟨Z925,Z3936,Z925,Z925⟩,(R Z1558 u32 32),Z2351⟩,⟨⟨(R u65 Z408 65),Z3422,(R u65 Z408 65),(R u65 Z408 65)⟩,⟨(R u54 (R u6 Z1067 6) 54),Z4013,(R u54 (R u6 Z1067 6) 54),(R u54 (R u6 Z1067 6) 54)⟩,(R u100 Z1722 100),(R Z2483 u108 108)⟩,⟨⟨(R Z579 u108 108),Z3633,(R Z579 u108 108),(R Z579 u108 108)⟩,⟨Z1281,Z4116,Z1281,Z1281⟩,(R u70 Z1935 70),Z2652⟩,⟨⟨Z735,Z3832,Z735,Z735⟩,(R u96 Z1418 96),Z2150,Z2820⟩⟩,⟨⟨⟨(R u70 Z276 70),(R Z3262 u123 123),(R u70 Z276 70),(R u70 Z276 70)⟩,⟨Z952,Z3957,Z952,Z952⟩,Z1579,Z2372⟩,⟨⟨Z451,Z3489,Z451,Z451⟩,⟨(R u7 Z1124 7),Z4032,(R u7 Z1124 7),(R u7 Z1124 7)⟩,(R u100 Z1778 100),(R u121 Z2516 121)⟩,⟨⟨Z619,Z3701,Z619,Z619⟩,⟨(R Z1321 u122 122),Z4141,(R Z1321 u122 122),(R Z1321 u122 122)⟩,(R u7 Z1978 7),(R u100 Z2689 100)⟩,⟨⟨(R u1 Z806 1),Z3874,(R u1 Z806 1),(R u1 Z806 1)⟩,Z1459,(R (R u107 Z2222 107) u123 123),(R Z2857 u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u44 Z3072 44),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z860,Z3902,Z860,Z860⟩,(R Z1502 u32 32),Z2306⟩,⟨⟨(R u71 Z311 71),Z3327,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨Z996,Z3979,Z996,Z996⟩,(R u96 Z1637 96),Z2412⟩,⟨⟨(R u107 Z504 107),Z3550,(R u107 Z504 107),(R u107 Z504 107)⟩,⟨(R Z1187 u32 32),Z4058,(R Z1187 u32 32),(R Z1187 u32 32)⟩,(R (R u100 Z1851 100) u108 108),(R Z2590 u118 118)⟩,⟨⟨(R u70 Z668 70),Z3763,(R u70 Z668 70),(R u70 Z668 70)⟩,⟨Z1377,Z4161,Z1377,Z1377⟩,Z2039,(R u54 Z2754 54)⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),(R u57 Z3122 57),(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z898,Z3924,Z898,Z898⟩,Z1525,Z2332⟩,⟨⟨(R u1 Z376 1),Z3380,(R u1 Z376 1),(R u1 Z376 1)⟩,⟨Z1037,Z4001,Z1037,Z1037⟩,(R u65 Z1681 65),Z2437⟩,⟨⟨Z555,Z3593,Z555,Z555⟩,⟨(R u121 Z1249 121),Z4079,(R u121 Z1249 121),(R u121 Z1249 121)⟩,Z1890,Z2626⟩,⟨⟨(R u7 Z704 7),Z3805,(R u7 Z704 7),(R u7 Z704 7)⟩,(R u96 Z1406 96),(R u121 (R u107 Z2104 107) 121),(R u54 Z2776 54)⟩⟩,⟨⟨⟨(R u6 Z255 6),(R (R Z3232 u59 59) u64 64),(R u6 Z255 6),(R u6 Z255 6)⟩,⟨Z931,Z3940,Z931,Z931⟩,(R u96 Z1564 96),Z2358⟩,⟨⟨Z421,Z3434,Z421,Z421⟩,⟨(R u54 (R u6 Z1076 6) 54),Z4017,(R u54 (R u6 Z1076 6) 54),(R u54 (R u6 Z1076 6) 54)⟩,(R u100 Z1730 100),(R Z2487 u108 108)⟩,⟨⟨Z587,Z3644,Z587,Z587⟩,⟨(R Z1293 u58 58),Z4120,(R Z1293 u58 58),(R Z1293 u58 58)⟩,(R u70 Z1946 70),Z2660⟩,⟨⟨(R u96 Z771 96),Z3840,(R u96 Z771 96),(R u96 Z771 96)⟩,Z1425,(R (R Z2167 u108 108) u122 122),Z2829⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),(R u96 Z3294 96),(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨Z962,Z3963,Z962,Z962⟩,(R u96 Z1616 96),Z2378⟩,⟨⟨Z459,Z3501,Z459,Z459⟩,⟨(R u7 Z1130 7),Z4039,(R u7 Z1130 7),(R u7 Z1130 7)⟩,(R u107 Z1786 107),(R u121 Z2525 121)⟩,⟨⟨(R Z628 u69 69),Z3710,(R Z628 u69 69),(R Z628 u69 69)⟩,⟨Z1339,Z4145,Z1339,Z1339⟩,(R u71 Z1993 71),(R u54 Z2704 54)⟩,⟨⟨(R u65 Z821 65),Z3878,(R u65 Z821 65),(R u65 Z821 65)⟩,Z1466,(R u44 Z2242 44),Z2865⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z3100 u122 122) u123 123),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z875,Z3906,Z875,Z875⟩,(R u96 Z1510 96),Z2313⟩,⟨⟨Z315,Z3335,Z315,Z315⟩,⟨Z1001,Z3983,Z1001,Z1001⟩,(R u1 Z1644 1),Z2416⟩,⟨⟨(R u107 Z513 107),Z3568,(R u107 Z513 107),(R u107 Z513 107)⟩,⟨(R u96 Z1194 96),Z4062,(R u96 Z1194 96),(R u96 Z1194 96)⟩,Z1863,Z2594⟩,⟨⟨(R u70 Z676 70),Z3775,(R u70 Z676 70),(R u70 Z676 70)⟩,⟨Z1384,Z4165,Z1384,Z1384⟩,Z2064,(R u54 Z2758 54)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R u54 Z3178 54),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z905,Z3928,Z905,Z905⟩,Z1545,Z2339⟩,⟨⟨(R u1 Z385 1),Z3386,(R u1 Z385 1),(R u1 Z385 1)⟩,⟨Z1045,Z4005,Z1045,Z1045⟩,Z1687,(R Z2459 u64 64)⟩,⟨⟨Z564,Z3603,Z564,Z564⟩,⟨(R u121 Z1257 121),Z4084,(R u121 Z1257 121),(R u121 Z1257 121)⟩,(R Z1901 u69 69),(R Z2642 u123 123)⟩,⟨⟨(R u71 Z720 71),Z3823,(R u71 Z720 71),(R u71 Z720 71)⟩,Z1410,Z2117,Z2808⟩⟩,⟨⟨⟨(R u6 Z262 6),(R Z3237 u59 59),(R u6 Z262 6),(R u6 Z262 6)⟩,⟨Z939,Z3945,Z939,Z939⟩,(R u96 Z1569 96),Z2362⟩,⟨⟨Z431,Z3445,Z431,Z431⟩,⟨(R u70 Z1091 70),Z4024,(R u70 Z1091 70),(R u70 Z1091 70)⟩,Z1744,(R u57 Z2496 57)⟩,⟨⟨(R Z601 u5 5),Z3663,(R Z601 u5 5),(R Z601 u5 5)⟩,⟨Z1301,Z4133,Z1301,Z1301⟩,(R u7 Z1962 7),Z2675⟩,⟨⟨(R u96 Z781 96),Z3860,(R u96 Z781 96),(R u96 Z781 96)⟩,Z1434,(R u107 Z2209 107),Z2846⟩⟩,⟨⟨⟨(R u7 Z292 7),Z3302,(R u7 Z292 7),(R u7 Z292 7)⟩,⟨Z974,Z3967,Z974,Z974⟩,(R u96 Z1622 96),Z2382⟩,⟨⟨Z468,Z3509,Z468,Z468⟩,⟨(R u71 Z1146 71),Z4043,(R u71 Z1146 71),(R u71 Z1146 71)⟩,(R u100 Z1829 100),(R u121 Z2532 121)⟩,⟨⟨Z633,Z3735,Z633,Z633⟩,⟨(R Z1347 u59 59),(R Z4149 u120 120),(R Z1347 u59 59),(R Z1347 u59 59)⟩,(R u71 Z2000 71),Z2712⟩,⟨⟨(R u65 Z830 65),Z3882,(R u65 Z830 65),(R u65 Z830 65)⟩,(R Z1477 u125 125),Z2280,(R u57 Z2923 57)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R u57 Z2928 57),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z840,Z3895,Z840,Z840⟩,Z1486,Z2297⟩,⟨⟨(R u7 (R Z298 u5 5) 7),Z3317,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨Z984,(R Z3972 u120 120),Z984,Z984⟩,(R u96 Z1628 96),Z2392⟩,⟨⟨Z477,Z3519,Z477,Z477⟩,⟨(R u71 Z1155 71),Z4048,(R u71 Z1155 71),(R u71 Z1155 71)⟩,(R u100 Z1841 100),(R u54 Z2554 54)⟩,⟨⟨(R u6 Z644 6),Z3750,(R u6 Z644 6),(R u6 Z644 6)⟩,⟨Z1365,(R Z4154 u120 120),Z1365,Z1365⟩,Z2011,Z2742⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R u57 Z3106 57),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z884,Z3911,Z884,Z884⟩,Z1516,(R Z2325 u125 125)⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3353,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨Z1019,Z3988,Z1019,Z1019⟩,(R u1 Z1656 1),Z2422⟩,⟨⟨(R u44 Z531 44),Z3575,(R u44 Z531 44),(R u44 Z531 44)⟩,⟨(R u57 Z1223 57),Z4070,(R u57 Z1223 57),(R u57 Z1223 57)⟩,Z1879,(R Z2615 u59 59)⟩,⟨⟨(R u7 Z691 7),Z3784,(R u7 Z691 7),(R u7 Z691 7)⟩,Z1395,(R u57 Z2083 57),(R u54 Z2764 54)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R Z3207 u122 122) u125 125),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z919,Z3933,Z919,Z919⟩,Z1552,Z2345⟩,⟨⟨(R u65 Z402 65),Z3413,(R u65 Z402 65),(R u65 Z402 65)⟩,⟨Z1057,Z4010,Z1057,Z1057⟩,(R Z1716 u36 36),Z2470⟩,⟨⟨(R Z576 u108 108),Z3613,(R Z576 u108 108),(R Z576 u108 108)⟩,⟨Z1269,Z4089,Z1269,Z1269⟩,(R u54 (R u6 Z1921 6) 54),Z2648⟩,⟨⟨(R u71 Z729 71),Z3828,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1415,(R u44 Z2130 44),Z2815⟩⟩,⟨⟨⟨(R u70 Z273 70),(R (R Z3258 u123 123) u125 125),(R u70 Z273 70),(R u70 Z273 70)⟩,⟨Z949,Z3950,Z949,Z949⟩,Z1575,Z2368⟩,⟨⟨Z443,Z3472,Z443,Z443⟩,⟨Z1110,Z4029,Z1110,Z1110⟩,(R u107 (R u100 Z1774 100) 107),(R u57 Z2505 57)⟩,⟨⟨Z613,Z3689,Z613,Z613⟩,⟨(R Z1318 u122 122),Z4138,(R Z1318 u122 122),(R Z1318 u122 122)⟩,(R u7 Z1974 7),(R u100 Z2683 100)⟩,⟨⟨(R u1 Z798 1),Z3866,(R u1 Z798 1),(R u1 Z798 1)⟩,Z1454,(R (R (R u107 Z2219 107) u108 108) u123 123),(R Z2854 u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R u121 Z2944 121),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z854,Z3899,Z854,Z854⟩,Z1491,Z2302⟩,⟨⟨(R u71 Z308 71),Z3321,(R u71 Z308 71),(R u71 Z308 71)⟩,⟨Z991,Z3976,Z991,Z991⟩,(R u96 Z1634 96),(R u107 Z2409 107)⟩,⟨⟨(R Z499 u43 43),Z3545,(R Z499 u43 43),(R Z499 u43 43)⟩,⟨Z1170,Z4055,Z1170,Z1170⟩,(R u100 Z1848 100),Z2583⟩,⟨⟨(R u70 Z661 70),Z3758,(R u70 Z661 70),(R u70 Z661 70)⟩,⟨(R Z1373 u123 123),(R Z4158 u120 120),(R Z1373 u123 123),(R Z1373 u123 123)⟩,(R Z2033 u36 36),(R (R Z2750 u118 118) u125 125)⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),(R u57 Z3116 57),(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z894,Z3921,Z894,Z894⟩,(R u96 Z1520 96),Z2329⟩,⟨⟨Z368,Z3375,Z368,Z368⟩,⟨Z1032,Z3998,Z1032,Z1032⟩,(R u65 Z1675 65),Z2432⟩,⟨⟨(R u44 Z543 44),Z3582,(R u44 Z543 44),(R u44 Z543 44)⟩,⟨(R u57 Z1232 57),Z4074,(R u57 Z1232 57),(R u57 Z1232 57)⟩,Z1884,(R Z2620 u59 59)⟩,⟨⟨(R u7 Z700 7),Z3792,(R u7 Z700 7),(R u7 Z700 7)⟩,Z1403,(R u121 Z2098 121),(R u54 Z2768 54)⟩⟩,⟨⟨⟨(R Z164 u36 36),Z3211,(R Z164 u36 36),(R Z164 u36 36)⟩,⟨Z926,Z3937,Z926,Z926⟩,(R u96 Z1561 96),Z2354⟩,⟨⟨(R u65 Z411 65),Z3424,(R u65 Z411 65),(R u65 Z411 65)⟩,⟨(R u6 Z1069 6),Z4014,(R u6 Z1069 6),(R u6 Z1069 6)⟩,Z1724,(R Z2484 u108 108)⟩,⟨⟨Z580,Z3635,Z580,Z580⟩,⟨Z1283,Z4117,Z1283,Z1283⟩,(R u70 Z1938 70),Z2654⟩,⟨⟨Z739,Z3833,Z739,Z739⟩,(R u96 Z1419 96),Z2161,Z2821⟩⟩,⟨⟨⟨(R u70 Z277 70),(R (R Z3263 u123 123) u125 125),(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z953,Z3958,Z953,Z953⟩,Z1586,Z2374⟩,⟨⟨Z453,Z3491,Z453,Z453⟩,⟨(R u7 Z1126 7),Z4033,(R u7 Z1126 7),(R u7 Z1126 7)⟩,(R u107 (R u100 Z1780 100) 107),(R u121 Z2519 121)⟩,⟨⟨Z622,Z3703,Z622,Z622⟩,⟨Z1322,Z4142,Z1322,Z1322⟩,Z1979,(R u100 Z2693 100)⟩,⟨⟨(R u1 Z808 1),Z3875,(R u1 Z808 1),(R u1 Z808 1)⟩,Z1460,(R u44 Z2235 44),(R u54 Z2860 54)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R (R Z3074 u58 58) u59 59) u64 64),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z868,Z3903,Z868,Z868⟩,(R Z1505 u32 32),Z2307⟩,⟨⟨(R u71 Z312 71),Z3328,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨Z998,Z3980,Z998,Z998⟩,(R u96 Z1638 96),(R u107 Z2413 107)⟩,⟨⟨Z506,Z3563,Z506,Z506⟩,⟨(R Z1189 u32 32),(R Z4059 u120 120),(R Z1189 u32 32),(R Z1189 u32 32)⟩,Z1852,(R Z2591 u122 122)⟩,⟨⟨(R u70 Z670 70),Z3767,(R u70 Z670 70),(R u70 Z670 70)⟩,⟨Z1378,(R Z4162 u120 120),Z1378,Z1378⟩,(R u100 Z2042 100),(R u54 Z2755 54)⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),(R u57 Z3123 57),(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z900,Z3925,Z900,Z900⟩,Z1526,Z2333⟩,⟨⟨(R u1 Z377 1),Z3382,(R u1 Z377 1),(R u1 Z377 1)⟩,⟨Z1039,Z4002,Z1039,Z1039⟩,(R u65 Z1682 65),(R u44 Z2440 44)⟩,⟨⟨Z556,Z3596,Z556,Z556⟩,⟨(R u121 Z1251 121),Z4081,(R u121 Z1251 121),(R u121 Z1251 121)⟩,Z1892,Z2627⟩,⟨⟨(R u7 Z706 7),Z3806,(R u7 Z706 7),(R u7 Z706 7)⟩,(R u96 Z1407 96),(R u121 (R u107 Z2106 107) 121),(R u54 Z2778 54)⟩⟩,⟨⟨⟨(R u6 Z256 6),(R (R Z3233 u59 59) u64 64),(R u6 Z256 6),(R u6 Z256 6)⟩,⟨Z933,Z3942,Z933,Z933⟩,(R u96 Z1565 96),Z2359⟩,⟨⟨Z424,Z3437,Z424,Z424⟩,⟨(R u54 (R u6 Z1077 6) 54),Z4018,(R u54 (R u6 Z1077 6) 54),(R u54 (R u6 Z1077 6) 54)⟩,(R u100 Z1731 100),Z2488⟩,⟨⟨Z590,Z3645,Z590,Z590⟩,⟨(R Z1294 u58 58),Z4121,(R Z1294 u58 58),(R Z1294 u58 58)⟩,(R u70 Z1949 70),Z2662⟩,⟨⟨Z772,Z3854,Z772,Z772⟩,Z1428,(R Z2168 u122 122),Z2843⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3296,(R u7 Z285 7),(R u7 Z285 7)⟩,⟨Z966,Z3964,Z966,Z966⟩,(R u96 Z1617 96),Z2379⟩,⟨⟨Z460,Z3505,Z460,Z460⟩,⟨(R u71 Z1139 71),Z4040,(R u71 Z1139 71),(R u71 Z1139 71)⟩,(R u107 Z1789 107),(R u121 Z2528 121)⟩,⟨⟨(R Z630 u69 69),Z3725,(R Z630 u69 69),(R Z630 u69 69)⟩,⟨(R Z1344 u59 59),Z4146,(R Z1344 u59 59),(R Z1344 u59 59)⟩,(R u71 Z1994 71),(R u54 Z2706 54)⟩,⟨⟨(R u65 Z824 65),Z3879,(R u65 Z824 65),(R u65 Z824 65)⟩,Z1468,(R u44 (R (R Z2247 u36 36) u43 43) 44),(R u54 Z2871 54)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R (R Z3101 u108 108) u122 122) u123 123),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z876,Z3907,Z876,Z876⟩,(R u96 Z1511 96),Z2315⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3339,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨Z1002,Z3984,Z1002,Z1002⟩,(R u1 Z1647 1),Z2418⟩,⟨⟨(R u107 Z516 107),Z3569,(R u107 Z516 107),(R u107 Z516 107)⟩,⟨(R u96 Z1200 96),Z4063,(R u96 Z1200 96),(R u96 Z1200 96)⟩,Z1866,Z2595⟩,⟨⟨(R u70 Z677 70),Z3776,(R u70 Z677 70),(R u70 Z677 70)⟩,⟨Z1385,Z4166,Z1385,Z1385⟩,(R u57 Z2070 57),(R u54 Z2759 54)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z3181 u58 58) u64 64),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z907,Z3929,Z907,Z907⟩,Z1546,Z2340⟩,⟨⟨(R u1 Z386 1),Z3388,(R u1 Z386 1),(R u1 Z386 1)⟩,⟨Z1048,Z4006,Z1048,Z1048⟩,Z1693,Z2463⟩,⟨⟨Z565,Z3606,Z565,Z565⟩,⟨(R u121 Z1258 121),Z4085,(R u121 Z1258 121),(R u121 Z1258 121)⟩,(R Z1902 u69 69),(R Z2644 u123 123)⟩,⟨⟨(R u71 Z721 71),Z3824,(R u71 Z721 71),(R u71 Z721 71)⟩,Z1411,(R u44 Z2119 44),Z2811⟩⟩,⟨⟨⟨(R u6 Z263 6),Z3245,(R u6 Z263 6),(R u6 Z263 6)⟩,⟨Z942,Z3946,Z942,Z942⟩,(R u96 Z1570 96),Z2363⟩,⟨⟨Z433,Z3446,Z433,Z433⟩,⟨(R u70 Z1095 70),Z4025,(R u70 Z1095 70),(R u70 Z1095 70)⟩,Z1746,(R u57 Z2497 57)⟩,⟨⟨(R Z602 u5 5),Z3665,(R Z602 u5 5),(R Z602 u5 5)⟩,⟨Z1303,Z4134,Z1303,Z1303⟩,(R u7 Z1967 7),(R u100 Z2676 100)⟩,⟨⟨(R u96 Z784 96),Z3861,(R u96 Z784 96),(R u96 Z784 96)⟩,Z1440,(R u107 Z2211 107),Z2847⟩⟩,⟨⟨⟨(R u7 Z294 7),(R u96 Z3303 96),(R u7 Z294 7),(R u7 Z294 7)⟩,⟨Z975,Z3968,Z975,Z975⟩,(R u96 Z1623 96),Z2384⟩,⟨⟨Z469,Z3510,Z469,Z469⟩,⟨(R u71 Z1148 71),(R Z4044 u120 120),(R u71 Z1148 71),(R u71 Z1148 71)⟩,(R u100 Z1831 100),Z2537⟩,⟨⟨(R u6 Z635 6),Z3737,(R u6 Z635 6),(R u6 Z635 6)⟩,⟨(R Z1348 u59 59),Z4150,(R Z1348 u59 59),(R Z1348 u59 59)⟩,(R u71 Z2002 71),Z2713⟩,⟨⟨(R u65 Z832 65),Z3883,(R u65 Z832 65),(R u65 Z832 65)⟩,(R Z1478 u125 125),Z2283,(R u57 Z2924 57)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),(R (R (R u57 Z2929 57) u58 58) u59 59),(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z845,Z3896,Z845,Z845⟩,Z1487,Z2299⟩,⟨⟨(R u71 Z301 71),Z3318,(R u71 Z301 71),(R u71 Z301 71)⟩,⟨Z985,Z3973,Z985,Z985⟩,(R u96 Z1629 96),Z2396⟩,⟨⟨Z480,Z3521,Z480,Z480⟩,⟨(R u71 Z1156 71),Z4049,(R u71 Z1156 71),(R u71 Z1156 71)⟩,(R u100 Z1844 100),(R Z2565 u58 58)⟩,⟨⟨(R u6 Z647 6),Z3752,(R u6 Z647 6),(R u6 Z647 6)⟩,⟨(R Z1370 u123 123),Z4155,(R Z1370 u123 123),(R Z1370 u123 123)⟩,Z2013,Z2745⟩⟩,⟨⟨⟨Z35,(R u57 Z3110 57),Z35,Z35⟩,⟨Z886,Z3912,Z886,Z886⟩,Z1517,(R Z2326 u125 125)⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3357,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨Z1022,Z3993,Z1022,Z1022⟩,(R u1 Z1659 1),Z2424⟩,⟨⟨(R u44 Z537 44),Z3577,(R u44 Z537 44),(R u44 Z537 44)⟩,⟨(R u57 Z1225 57),Z4071,(R u57 Z1225 57),(R u57 Z1225 57)⟩,Z1880,(R Z2616 u59 59)⟩,⟨⟨(R u7 Z694 7),Z3786,(R u7 Z694 7),(R u7 Z694 7)⟩,(R Z1398 u32 32),(R Z2086 u43 43),(R u54 Z2765 54)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R Z3208 u118 118) u125 125),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z921,Z3934,Z921,Z921⟩,Z1553,Z2346⟩,⟨⟨(R u65 Z403 65),Z3415,(R u65 Z403 65),(R u65 Z403 65)⟩,⟨(R u6 Z1063 6),Z4011,(R u6 Z1063 6),(R u6 Z1063 6)⟩,(R u100 Z1720 100),Z2475⟩,⟨⟨(R Z577 u108 108),Z3620,(R Z577 u108 108),(R Z577 u108 108)⟩,⟨Z1275,Z4114,Z1275,Z1275⟩,(R u54 (R u6 Z1924 6) 54),Z2649⟩,⟨⟨(R u71 Z730 71),Z3829,(R u71 Z730 71),(R u71 Z730 71)⟩,Z1416,(R u44 Z2132 44),Z2817⟩⟩,⟨⟨⟨(R u70 Z274 70),(R (R Z3259 u123 123) u125 125),(R u70 Z274 70),(R u70 Z274 70)⟩,⟨Z950,Z3951,Z950,Z950⟩,Z1576,Z2369⟩,⟨⟨Z448,Z3479,Z448,Z448⟩,⟨(R u7 Z1118 7),Z4030,(R u7 Z1118 7),(R u7 Z1118 7)⟩,(R u100 Z1775 100),(R u57 Z2506 57)⟩,⟨⟨Z616,Z3690,Z616,Z616⟩,⟨(R Z1319 u122 122),Z4139,(R Z1319 u122 122),(R Z1319 u122 122)⟩,(R u7 Z1976 7),(R u100 Z2687 100)⟩,⟨⟨(R u1 Z802 1),Z3868,(R u1 Z802 1),(R u1 Z802 1)⟩,Z1456,(R (R (R u107 Z2220 107) u108 108) u123 123),(R Z2855 u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R (R (R u121 Z2945 121) u122 122) u123 123) u125 125),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z856,Z3900,Z856,Z856⟩,Z1499,Z2303⟩,⟨⟨(R u71 Z309 71),Z3323,(R u71 Z309 71),(R u71 Z309 71)⟩,⟨Z992,Z3977,Z992,Z992⟩,(R u96 Z1635 96),Z2410⟩,⟨⟨Z501,Z3546,Z501,Z501⟩,⟨Z1176,Z4056,Z1176,Z1176⟩,(R (R u100 Z1849 100) u108 108),(R (R Z2588 u118 118) u122 122)⟩,⟨⟨(R u70 Z664 70),Z3759,(R u70 Z664 70),(R u70 Z664 70)⟩,⟨(R Z1374 u123 123),Z4159,(R Z1374 u123 123),(R Z1374 u123 123)⟩,(R Z2034 u36 36),(R (R Z2751 u118 118) u125 125)⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),(R u57 Z3117 57),(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z895,Z3922,Z895,Z895⟩,(R u96 Z1522 96),Z2330⟩,⟨⟨(R u1 Z370 1),Z3376,(R u1 Z370 1),(R u1 Z370 1)⟩,⟨Z1034,Z3999,Z1034,Z1034⟩,(R u65 Z1676 65),Z2435⟩,⟨⟨Z548,Z3589,Z548,Z548⟩,⟨(R u57 Z1234 57),Z4075,(R u57 Z1234 57),(R u57 Z1234 57)⟩,Z1886,Z2621⟩,⟨⟨(R u7 Z701 7),Z3795,(R u7 Z701 7),(R u7 Z701 7)⟩,Z1404,(R u121 Z2100 121),(R u54 Z2770 54)⟩⟩,⟨⟨⟨(R u100 Z187 100),Z3227,(R u100 Z187 100),(R u100 Z187 100)⟩,⟨Z928,Z3938,Z928,Z928⟩,(R u96 Z1562 96),Z2356⟩,⟨⟨(R u65 Z412 65),Z3425,(R u65 Z412 65),(R u65 Z412 65)⟩,⟨(R u6 Z1071 6),Z4015,(R u6 Z1071 6),(R u6 Z1071 6)⟩,Z1725,Z2485⟩,⟨⟨Z583,Z3641,Z583,Z583⟩,⟨(R Z1291 u58 58),Z4118,(R Z1291 u58 58),(R Z1291 u58 58)⟩,(R u70 Z1940 70),Z2656⟩,⟨⟨(R Z760 u32 32),Z3835,(R Z760 u32 32),(R Z760 u32 32)⟩,(R u96 Z1420 96),(R (R Z2164 u108 108) u122 122),Z2823⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3291,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨Z955,Z3961,Z955,Z955⟩,(R u96 Z1614 96),Z2376⟩,⟨⟨Z454,Z3495,Z454,Z454⟩,⟨(R u7 Z1127 7),Z4034,(R u7 Z1127 7),(R u7 Z1127 7)⟩,(R u107 Z1783 107),(R u121 Z2522 121)⟩,⟨⟨Z625,Z3707,Z625,Z625⟩,⟨Z1328,(R Z4143 u120 120),Z1328,Z1328⟩,(R u71 Z1988 71),(R Z2695 u120 120)⟩,⟨⟨(R u1 Z811 1),Z3876,(R u1 Z811 1),(R u1 Z811 1)⟩,Z1462,(R u44 Z2236 44),(R u54 Z2862 54)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3096,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z872,Z3904,Z872,Z872⟩,(R u96 Z1508 96),Z2309⟩,⟨⟨(R u71 Z313 71),Z3331,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨Z999,Z3981,Z999,Z999⟩,(R u96 Z1639 96),(R u107 Z2414 107)⟩,⟨⟨(R u107 Z507 107),Z3564,(R u107 Z507 107),(R u107 Z507 107)⟩,⟨Z1190,Z4060,Z1190,Z1190⟩,Z1857,(R (R Z2592 u118 118) u122 122)⟩,⟨⟨(R u70 Z673 70),Z3773,(R u70 Z673 70),(R u70 Z673 70)⟩,⟨Z1379,(R Z4163 u120 120),Z1379,Z1379⟩,(R u100 Z2048 100),(R u54 Z2756 54)⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),(R u57 Z3124 57),(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z902,Z3926,Z902,Z902⟩,Z1532,Z2335⟩,⟨⟨(R u1 Z379 1),Z3384,(R u1 Z379 1),(R u1 Z379 1)⟩,⟨Z1041,Z4003,Z1041,Z1041⟩,(R u65 Z1684 65),(R u44 Z2446 44)⟩,⟨⟨Z558,Z3598,Z558,Z558⟩,⟨(R u121 Z1252 121),Z4082,(R u121 Z1252 121),(R u121 Z1252 121)⟩,Z1895,Z2639⟩,⟨⟨(R u71 Z714 71),Z3816,(R u71 Z714 71),(R u71 Z714 71)⟩,(R u96 Z1408 96),(R u121 Z2107 121),Z2806⟩⟩,⟨⟨⟨(R u6 Z257 6),(R (R Z3234 u59 59) u64 64),(R u6 Z257 6),(R u6 Z257 6)⟩,⟨Z935,Z3943,Z935,Z935⟩,(R u96 Z1566 96),Z2360⟩,⟨⟨Z425,Z3441,Z425,Z425⟩,⟨(R u70 Z1086 70),Z4021,(R u70 Z1086 70),(R u70 Z1086 70)⟩,(R u100 Z1733 100),(R u57 Z2490 57)⟩,⟨⟨Z596,Z3651,Z596,Z596⟩,⟨(R Z1295 u58 58),Z4122,(R Z1295 u58 58),(R Z1295 u58 58)⟩,(R Z1952 u118 118),Z2665⟩,⟨⟨(R u96 Z775 96),Z3858,(R u96 Z775 96),(R u96 Z775 96)⟩,Z1431,(R (R Z2169 u108 108) u122 122),Z2844⟩⟩,⟨⟨⟨(R u7 Z286 7),(R u96 Z3297 96),(R u7 Z286 7),(R u7 Z286 7)⟩,⟨Z972,Z3965,Z972,Z972⟩,(R u96 Z1619 96),Z2380⟩,⟨⟨Z463,Z3506,Z463,Z463⟩,⟨(R u71 Z1142 71),Z4041,(R u71 Z1142 71),(R u71 Z1142 71)⟩,(R u100 Z1826 100),(R u121 Z2529 121)⟩,⟨⟨(R Z631 u69 69),Z3729,(R Z631 u69 69),(R Z631 u69 69)⟩,⟨(R Z1345 u59 59),Z4147,(R Z1345 u59 59),(R Z1345 u59 59)⟩,(R u71 Z1997 71),(R u54 Z2707 54)⟩,⟨⟨(R u65 Z826 65),Z3880,(R u65 Z826 65),(R u65 Z826 65)⟩,Z1471,(R u44 (R (R Z2248 u36 36) u43 43) 44),(R u54 Z2875 54)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R (R Z3102 u108 108) u122 122) u123 123),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z878,Z3908,Z878,Z878⟩,Z1512,Z2317⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3341,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨Z1003,Z3985,Z1003,Z1003⟩,(R u1 Z1650 1),(R u107 Z2419 107)⟩,⟨⟨(R u107 Z519 107),Z3570,(R u107 Z519 107),(R u107 Z519 107)⟩,⟨(R Z1212 u120 120),Z4066,(R Z1212 u120 120),(R Z1212 u120 120)⟩,Z1869,Z2601⟩,⟨⟨(R u70 Z679 70),Z3778,(R u70 Z679 70),(R u70 Z679 70)⟩,⟨Z1389,Z4167,Z1389,Z1389⟩,(R u57 Z2072 57),(R u54 Z2760 54)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3200,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z911,Z3930,Z911,Z911⟩,Z1547,Z2341⟩,⟨⟨Z391,Z3390,Z391,Z391⟩,⟨(R Z1051 u69 69),(R Z4007 u120 120),(R Z1051 u69 69),(R Z1051 u69 69)⟩,Z1701,Z2464⟩,⟨⟨Z567,Z3608,Z567,Z567⟩,⟨(R u121 Z1260 121),(R Z4086 u120 120),(R u121 Z1260 121),(R u121 Z1260 121)⟩,Z1905,(R Z2645 u123 123)⟩,⟨⟨(R u71 Z723 71),Z3825,(R u71 Z723 71),(R u71 Z723 71)⟩,(R u96 Z1412 96),(R u44 Z2121 44),Z2812⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3246,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨Z945,Z3947,Z945,Z945⟩,Z1571,Z2365⟩,⟨⟨Z437,Z3469,Z437,Z437⟩,⟨(R u70 Z1097 70),Z4026,(R u70 Z1097 70),(R u70 Z1097 70)⟩,(R (R Z1768 u36 36) u43 43),(R u57 Z2499 57)⟩,⟨⟨Z609,Z3670,Z609,Z609⟩,⟨Z1307,Z4135,Z1307,Z1307⟩,(R u7 Z1968 7),Z2677⟩,⟨⟨Z787,Z3862,Z787,Z787⟩,Z1450,(R u107 Z2214 107),Z2849⟩⟩,⟨⟨⟨(R u7 Z295 7),(R u96 Z3306 96),(R u7 Z295 7),(R u7 Z295 7)⟩,⟨Z976,Z3969,Z976,Z976⟩,(R u96 Z1625 96),Z2385⟩,⟨⟨Z472,Z3512,Z472,Z472⟩,⟨(R u71 Z1150 71),Z4045,(R u71 Z1150 71),(R u71 Z1150 71)⟩,(R u100 Z1832 100),Z2541⟩,⟨⟨(R u6 Z638 6),Z3739,(R u6 Z638 6),(R u6 Z638 6)⟩,⟨Z1351,Z4151,Z1351,Z1351⟩,(R u71 Z2003 71),Z2726⟩,⟨⟨(R u65 Z834 65),Z3884,(R u65 Z834 65),(R u65 Z834 65)⟩,(R Z1479 u125 125),Z2289,(R u57 Z2925 57)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2471399 ok2471399)
