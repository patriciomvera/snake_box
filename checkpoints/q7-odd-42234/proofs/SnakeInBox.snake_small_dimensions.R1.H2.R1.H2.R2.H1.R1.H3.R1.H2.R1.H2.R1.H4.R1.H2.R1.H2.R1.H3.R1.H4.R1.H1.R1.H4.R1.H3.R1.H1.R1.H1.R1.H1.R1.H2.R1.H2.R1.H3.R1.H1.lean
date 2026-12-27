import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H1_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1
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
private def s2398580 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 811091) (lf 155653) (lf 155653)) (node (lf 55528894275619) (lf 3252619) (lf 55528894275619) (lf 55528894275619)) (lf 17114325151) (lf 140202699579599)) (node (node (lf 1433745) (lf 141304358969585) (lf 1433745) (lf 1433745)) (node (lf 92919941079177) (lf 10201653272) (lf 92919941079177) (lf 92919941079177)) (lf 15637979273) (lf 13134550210374361710628)) (node (node (lf 118208171548823) (lf 3309861) (lf 118208171548823) (lf 118208171548823)) (node (lf 8781505959783715651750) (lf 128653061865496) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 132506252353743) (lf 16712016103)) (node (node (lf 1319069) (lf 3490125) (lf 1319069) (lf 1319069)) (node (lf 855784546461073558) (lf 131956428636256) (lf 855784546461073558) (lf 855784546461073558)) (lf 12765570287955625001034) (lf 69826572574823))) (node (node (node (lf 1597603) (lf 2040053) (lf 1597603) (lf 1597603)) (node (lf 125906229469349) (lf 3539325) (lf 125906229469349) (lf 125906229469349)) (lf 6644342851) (lf 12986944728738600517712)) (node (node (lf 1450129) (lf 3326211) (lf 1450129) (lf 1450129)) (node (lf 1342130966160039970) (lf 15301927012) (lf 1342130966160039970) (lf 1342130966160039970)) (lf 12175328519692063703115) (lf 9003074085041038983332)) (node (node (lf 48932092846103) (lf 3522861) (lf 48932092846103) (lf 48932092846103)) (node (lf 1080961229026328720) (lf 100067638165556) (lf 1080961229026328720) (lf 1080961229026328720)) (lf 14698569923) (lf 61030076801099)) (node (node (lf 10805829783) (lf 3277149) (lf 10805829783) (lf 10805829783)) (node (lf 66524279119913) (lf 139654083887216) (lf 66524279119913) (lf 66524279119913)) (lf 9224371956933029609626) (lf 132507192090831))) (node (node (node (lf 1122439) (lf 1153058410180968632) (lf 1122439) (lf 1122439)) (node (lf 88859811120685952352403462) (lf 10200743941) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (lf 55530505150531) (lf 9445746397716005126304)) (node (node (lf 14161207443) (lf 3326221) (lf 14161207443) (lf 14161207443)) (node (lf 7315234853) (lf 12080783412) (lf 7315234853) (lf 7315234853)) (lf 7315628109) (lf 131407277777063)) (node (node (lf 720660063086346376) (lf 3424567) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 1466515) (lf 126456051843126) (lf 1466515) (lf 1466515)) (lf 48934106587207) (lf 8781713157805590528170)) (node (node (lf 53330676293661) (lf 3539301) (lf 53330676293661) (lf 53330676293661)) (lf 833265998702641304) (lf 1826911) (lf 8855513644349823500462))) (node (node (node (lf 9887797121271134814212) (lf 69826438225983) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 1384489) (lf 15301640197) (lf 1384489) (lf 1384489)) (lf 14430101703) (lf 15369789603)) (node (node (lf 12147990677) (lf 3408153) (lf 12147990677) (lf 12147990677)) (node (lf 7449485359) (lf 15704662122) (lf 7449485359) (lf 7449485359)) (lf 16040730831) (lf 66528037642343)) (node (node (lf 14698143899) (lf 3490115) (lf 14698143899) (lf 14698143899)) (node (lf 34638441930791) (lf 125358687682646) (lf 34638441930791) (lf 34638441930791)) (lf 122609976533143) (lf 7315693645)) (node (node (lf 2886000675) (lf 3342701) (lf 2886000675) (lf 2886000675)) (lf 1482909) (lf 69825364418591) (lf 141303419363561)))) (node (node (node (node (lf 286739) (lf 2056437) (lf 286739) (lf 286739)) (node (lf 55528894341157) (lf 3449251) (lf 55528894341157) (lf 55528894341157)) (lf 35738356228129) (lf 9371954918370892693662)) (node (node (lf 1695879) (lf 141304291852528) (lf 1695879) (lf 1695879)) (node (lf 128105521160359) (lf 12080701492) (lf 128105521160359) (lf 128105521160359)) (lf 127556637982856) (lf 128108474425509)) (node (node (lf 118209782145171) (lf 3309863) (lf 118209782145171) (lf 118209782145171)) (node (lf 35737416605737) (lf 98967321215016) (lf 35737416605737) (lf 35737416605737)) (lf 6107619411) (lf 16175145189)) (node (node (lf 1810589) (lf 3359063) (lf 1810589) (lf 1810589)) (node (lf 31339772813337) (lf 128658162139236) (lf 31339772813337) (lf 31339772813337)) (lf 12765570287405265141786) (lf 69826572574767))) (node (node (node (lf 172037) (lf 2007221) (lf 172037) (lf 172037)) (node (lf 8412526040113556504708) (lf 3441023) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 97322144410151951708749891) (lf 12986944727638820388896)) (node (node (lf 1812111379) (lf 3482023) (lf 1812111379) (lf 1812111379)) (node (lf 129204227498147) (lf 15704580202) (lf 129204227498147) (lf 129204227498147)) (lf 129207314768067) (lf 61029942616103)) (node (node (lf 84628054252196339615170568) (lf 3309873) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 3557187603) (lf 123157382692916) (lf 3557187603) (lf 3557187603)) (lf 14161584277) (lf 13355938164705535279146)) (node (node (lf 12819095707) (lf 3375457) (lf 12819095707) (lf 12819095707)) (lf 66524816023577) (lf 6510321755) (lf 132507192058031))) (node (node (node (lf 1122313) (lf 17114816747) (lf 1122313) (lf 1122313)) (node (lf 100617059377319) (lf 12080021509) (lf 100617059377319) (lf 100617059377319)) (lf 15369543875) (lf 6913040483)) (node (node (lf 1220629) (lf 3260687) (lf 1220629) (lf 1220629)) (node (lf 1417387) (lf 1187904) (lf 1417387) (lf 1417387)) (lf 5436465223) (lf 127008828350631)) (node (node (lf 828750302635262088) (lf 3162431) (lf 828750302635262088) (lf 828750302635262088)) (node (lf 1387139475112869924) (lf 139650191573046) (lf 1387139475112869924) (lf 1387139475112869924)) (lf 48934106488855) (lf 1941613)) (node (node (lf 123705863954589) (lf 3457383) (lf 123705863954589) (lf 123705863954589)) (lf 1116994424494424216) (lf 53332690034719) (lf 1974385))) (node (node (node (lf 1417349) (lf 1720444884026638398) (lf 1417349) (lf 1417349)) (node (lf 26940786663433) (lf 15704342533) (lf 26940786663433) (lf 26940786663433)) (lf 127007486173379) (lf 15772442819)) (node (node (lf 30238650343447) (lf 3162395) (lf 30238650343447) (lf 30238650343447)) (node (lf 7449468967) (lf 16644186232) (lf 7449468967) (lf 7449468967)) (lf 14966972615) (lf 62129454227497)) (node (node (lf 2214830107) (lf 3227973) (lf 2214830107) (lf 2214830107)) (node (lf 11437260579666835947542) (lf 136353804124246) (lf 11437260579666835947542) (lf 11437260579666835947542)) (lf 122060220711062) (lf 132507057873069)) (node (node (lf 11476967587) (lf 3342703) (lf 11476967587) (lf 11476967587)) (lf 35738356211743) (lf 140202833862875) (lf 132507057856721)))) (node (node (node (node (lf 1204357) (lf 2056419) (lf 1204357) (lf 1204357)) (node (lf 95119098552483) (lf 3187075) (lf 95119098552483) (lf 95119098552483)) (lf 1441187619047669792) (lf 53332690051153)) (node (node (lf 927837191354318982) (lf 3162371) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 8560118009301034123428) (lf 1105984) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 50032947060803) (lf 130307766132901)) (node (node (lf 7896026202252887867526) (lf 3457321) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 91880723694654925561987088) (lf 119858042454056) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (lf 6107586579) (lf 15638241449)) (node (node (lf 4228128799) (lf 3490135) (lf 4228128799) (lf 4228128799)) (node (lf 66524816023607) (lf 128658296356966) (lf 66524816023607) (lf 66524816023607)) (lf 122610379350171) (lf 69826438324303))) (node (node (node (lf 1220741) (lf 206716307046456) (lf 1220741) (lf 1220741)) (node (lf 56627600613411) (lf 57349) (lf 56627600613411) (lf 56627600613411)) (lf 15235326147) (lf 141302345490593)) (node (node (lf 5570224147) (lf 3178761) (lf 5570224147) (lf 5570224147)) (node (lf 15772016811) (lf 16644104312) (lf 15772016811) (lf 15772016811)) (lf 5436448843) (lf 13208364209916567371846)) (node (node (lf 101715094462613) (lf 3375413) (lf 101715094462613) (lf 101715094462613)) (node (lf 12282405043) (lf 131953475846196) (lf 12282405043) (lf 12282405043)) (lf 16443285653) (lf 130307900334283)) (node (node (lf 14966841503) (lf 3490145) (lf 14966841503) (lf 14966841503)) (lf 136901614297269) (lf 6510321741) (lf 131407411994831))) (node (node (node (lf 6198790635083801870468) (lf 2056427) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 127005338427555) (lf 524293) (lf 127005338427555) (lf 127005338427555)) (lf 56630151012419) (lf 7181492323)) (node (node (lf 99516071190675) (lf 3195157) (lf 99516071190675) (lf 99516071190675)) (node (lf 15906250925) (lf 14630920282) (lf 15906250925) (lf 15906250925)) (lf 6375989323) (lf 8781695141208057757862)) (node (node (lf 87421711769747) (lf 3375425) (lf 87421711769747) (lf 87421711769747)) (node (lf 101716973740197) (lf 15301640256) (lf 101716973740197) (lf 101716973740197)) (lf 52232641372183) (lf 59930565189677)) (node (node (lf 1008894837821505680) (lf 3211625) (lf 1008894837821505680) (lf 1008894837821505680)) (lf 1466539) (lf 69825498701903) (lf 62129856716849))) (node (node (node (lf 385041) (lf 141304358887615) (lf 385041) (lf 385041)) (node (lf 57727649128457) (lf 16643981317) (lf 57727649128457) (lf 57727649128457)) (lf 14027382981) (lf 59930430972003)) (node (node (lf 47832447049751) (lf 3522845) (lf 47832447049751) (lf 47832447049751)) (node (lf 12819243183) (lf 98966247473176) (lf 12819243183) (lf 12819243183)) (lf 1712209) (lf 13282196226605860044840)) (node (node (lf 6241394717) (lf 3211591) (lf 6241394717) (lf 6241394717)) (node (lf 105015777091751) (lf 126458467762266) (lf 105015777091751) (lf 105015777091751)) (lf 66526426882073) (lf 131957302050988)) (node (node (lf 12013854883) (lf 3457393) (lf 12013854883) (lf 12013854883)) (lf 69823216672815) (lf 123710025162911) (lf 141303419314385)))) (node (node (node (node (lf 1335431) (lf 1859763) (lf 1335431) (lf 1335431)) (node (lf 125905692565667) (lf 3416479) (lf 125905692565667) (lf 125905692565667)) (lf 1597507) (lf 53332689952801)) (node (node (lf 401425) (lf 3227907) (lf 401425) (lf 401425)) (node (lf 8560118009301034107016) (lf 14630838362) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 58829979639883) (lf 9003074085041039229092)) (node (node (lf 18143619768341) (lf 3195179) (lf 18143619768341) (lf 18143619768341)) (node (lf 132503030849709) (lf 128654135607336) (lf 132503030849709) (lf 132503030849709)) (lf 1728659) (lf 16712016041)) (node (node (lf 4228112407) (lf 3391835) (lf 4228112407) (lf 4228112407)) (node (lf 35737953542185) (lf 131957099724906) (lf 35737953542185) (lf 35737953542185)) (lf 120410684874907) (lf 110620845065368920025317422))) (node (node (node (lf 73735) (lf 141303956283625) (lf 73735) (lf 73735)) (node (lf 56628540137507) (lf 139269) (lf 56628540137507) (lf 56628540137507)) (lf 14161633475) (lf 141302345375905)) (node (node (lf 12013707411) (lf 3195149) (lf 12013707411) (lf 12013707411)) (node (lf 3288703019) (lf 10201735192) (lf 3288703019) (lf 3288703019)) (lf 5436448837) (lf 13208364209916567142438)) (node (node (lf 101715631349909) (lf 3506485) (lf 101715631349909) (lf 101715631349909)) (node (lf 1499315) (lf 117659958689846) (lf 1499315) (lf 1499315)) (lf 134154513055892) (lf 131407411765419)) (node (node (lf 53328528793625) (lf 3391845) (lf 53328528793625) (lf 53328528793625)) (lf 101716973658265) (lf 123709890977949) (lf 140203773452495))) (node (node (node (lf 368645) (lf 3113052) (lf 368645) (lf 368645)) (node (lf 8486285992611741450374) (lf 14630469637) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 12027736546106338197510) (lf 7181459491)) (node (node (lf 12147925139) (lf 3211543) (lf 12147925139) (lf 12147925139)) (node (lf 1433647) (lf 15302008932) (lf 1433647) (lf 1433647)) (lf 7449862223) (lf 1908841)) (node (node (lf 120407060603027) (lf 3506497) (lf 120407060603027) (lf 120407060603027)) (node (lf 16443187381) (lf 16643981376) (lf 16443187381) (lf 16443187381)) (lf 12617969311018801217558) (lf 62129722662989)) (node (node (lf 2617548835) (lf 3457387) (lf 2617548835) (lf 2617548835)) (lf 12819194011) (lf 52232909938719) (lf 13577312605488242360368))) (node (node (node (lf 647199) (lf 1153061709118554302) (lf 647199) (lf 647199)) (node (lf 89464347826474012186542088) (lf 1187847) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (lf 14027382921) (lf 57731139018789)) (node (node (lf 87421443301523) (lf 3359011) (lf 87421443301523) (lf 87421443301523)) (node (lf 16040452267) (lf 119856968712216) (lf 16040452267) (lf 16040452267)) (lf 12396644407632502292496) (lf 128108608659625)) (node (node (lf 10537361557) (lf 3195211) (lf 10537361557) (lf 10537361557)) (node (lf 855785096552530086) (lf 139652607492186) (lf 855785096552530086) (lf 855785096552530086)) (lf 1794139) (lf 62129856929895)) (node (node (lf 1351717) (lf 3391859) (lf 1351717) (lf 1351717)) (lf 12819292335) (lf 140202699612375) (lf 8892402629997261095088))))) (node (node (node (node (node (lf 286725) (lf 811059) (lf 286725) (lf 286725)) (node (lf 29140078370853) (lf 3375481) (lf 29140078370853) (lf 29140078370853)) (lf 140200551833775) (lf 140202699579551)) (node (node (lf 1695889) (lf 141304358969569) (lf 1695889) (lf 1695889)) (node (lf 101716705222823) (lf 11274616839) (lf 101716705222823) (lf 101716705222823)) (lf 127557309087940) (lf 13134568224772871192612)) (node (node (lf 118209782161559) (lf 3162407) (lf 118209782161559) (lf 118209782161559)) (node (lf 1450033) (lf 131951596797976) (lf 1450033) (lf 1450033)) (lf 16175079633) (lf 136904835915945)) (node (node (lf 14832378013) (lf 3178833) (lf 14832378013) (lf 14832378013)) (node (lf 1515577) (lf 136354475212896) (lf 1515577) (lf 1515577)) (lf 12765570287955625000986) (lf 62129856897103))) (node (node (node (lf 873787397950718084) (lf 16712114357) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 125906229502117) (lf 3359103) (lf 125906229502117) (lf 125906229502117)) (lf 5033746499) (lf 12986944728738600517664)) (node (node (lf 1712273) (lf 3350935) (lf 1712273) (lf 1712273)) (node (lf 11745468587) (lf 15435874311) (lf 11745468587) (lf 11745468587)) (lf 120410416439491) (lf 1892455)) (node (node (lf 48930482233365) (lf 3178801) (lf 48930482233365) (lf 48930482233365)) (node (lf 1466419) (lf 12080119860) (lf 1466419) (lf 1466419)) (lf 14698569875) (lf 61030076801067)) (node (node (lf 12819112095) (lf 3342685) (lf 12819112095) (lf 12819112095)) (node (lf 66524279119897) (lf 139654620758136) (lf 66524279119897) (lf 66524279119897)) (lf 9224362949183415074970) (lf 132507192090799))) (node (node (node (lf 1237127) (lf 140754200461496) (lf 1237127) (lf 1237127)) (node (lf 96218610196643) (lf 10201636888) (lf 96218610196643) (lf 96218610196643)) (lf 1459208065340948484) (lf 1153045214564843680)) (node (node (lf 12013756563) (lf 3162383) (lf 12013756563) (lf 12013756563)) (node (lf 11068532859376786292772) (lf 12214255633) (lf 11068532859376786292772) (lf 11068532859376786292772)) (lf 100344827939109294114947140) (lf 128108608413863)) (node (node (lf 828750302635278484) (lf 3473719) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 1482805) (lf 128655075131446) (lf 1482805) (lf 1482805)) (lf 48934106587159) (lf 9224444023324234301610)) (node (node (lf 53330676293657) (lf 3359079) (lf 53330676293657) (lf 53330676293657)) (lf 1116994424628740264) (lf 53332690034775) (lf 9372026984762365821102))) (node (node (node (lf 1286289) (lf 210015244632158) (lf 1286289) (lf 1286289)) (node (lf 26940786663461) (lf 15301910628) (lf 26940786663461) (lf 26940786663461)) (lf 15503843527) (lf 15772475619)) (node (node (lf 6641530511650192507012) (lf 3424537) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 3154468903) (lf 16107044881) (lf 3154468903) (lf 3154468903)) (lf 13893198023) (lf 62129454243881)) (node (node (lf 14698111123) (lf 3539267) (lf 14698111123) (lf 14698111123)) (node (lf 30239992635415) (lf 126458199326806) (lf 30239992635415) (lf 30239992635415)) (lf 122060220809414) (lf 7315693613)) (node (node (lf 3422871587) (lf 3162479) (lf 3422871587) (lf 3422871587)) (lf 12081004700) (lf 105784551419033653416149022) (lf 132507192074449)))) (node (node (node (node (lf 548883) (lf 2007267) (lf 548883) (lf 548883)) (node (lf 88253503491431971867082756) (lf 3473785) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 35738356162593) (lf 9371950412022486253726)) (node (node (lf 1433759) (lf 141304291852512) (lf 1433759) (lf 1433759)) (node (lf 101716168319113) (lf 12214255623) (lf 101716168319113) (lf 101716168319113)) (lf 127557309087880) (lf 130307497681093)) (node (node (lf 118209782210711) (lf 3375401) (lf 118209782210711) (lf 118209782210711)) (node (lf 62125695672361) (lf 100066832859176) (lf 62125695672361) (lf 62125695672361)) (lf 5839151171) (lf 132506789388457)) (node (node (lf 1302559) (lf 3408215) (lf 1302559) (lf 1302559)) (node (lf 66524279136309) (lf 131956697071716) (lf 66524279136309) (lf 66524279136309)) (lf 122610379350227) (lf 69826438324327))) (node (node (node (lf 303109) (lf 2039929) (lf 303109) (lf 303109)) (node (lf 8412526040113757855876) (lf 3473791) (lf 8412526040113757855876) (lf 8412526040113757855876)) (lf 13356277955) (lf 141302345490653)) (node (node (lf 3422724115) (lf 3514795) (lf 3422724115) (lf 3422724115)) (node (lf 15772000427) (lf 16107044871) (lf 15772000427) (lf 15772000427)) (lf 119860593516738) (lf 61029808365607)) (node (node (lf 84628054252200188107210760) (lf 3195187) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 3691405347) (lf 125356405981236) (lf 3691405347) (lf 3691405347)) (lf 16443482309) (lf 13355929156955920744490)) (node (node (lf 14966579355) (lf 3408225) (lf 14966579355) (lf 14966579355)) (lf 66524279021593) (lf 53332555816989) (lf 140203907735759))) (node (node (node (lf 9739988966106397196292) (lf 17114816731) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 127005338443943) (lf 12080685108) (lf 127005338443943) (lf 127005338443943)) (lf 15369543875) (lf 7181475939)) (node (node (lf 29138736029715) (lf 3293455) (lf 29138736029715) (lf 29138736029715)) (node (lf 15906218155) (lf 14362001425) (lf 15906218155) (lf 15906218155)) (lf 6376005711) (lf 131407143297191)) (node (node (lf 1269787) (lf 3211583) (lf 1269787) (lf 1269787)) (node (lf 1387139475112869908) (lf 14362001472) (lf 1387139475112869908) (lf 1387139475112869908)) (lf 52232641470535) (lf 62129722712165)) (node (node (lf 123705863954585) (lf 3506535) (lf 123705863954585) (lf 123705863954585)) (lf 1564851) (lf 53332690001999) (lf 62129856946281))) (node (node (node (lf 1417373) (lf 141304358985967) (lf 1417373) (lf 1417373)) (node (lf 57727649128487) (lf 15704563818) (lf 57727649128487) (lf 57727649128487)) (lf 127008023044291) (lf 15772442787)) (node (node (lf 47830836387863) (lf 3195163) (lf 47830836387863) (lf 47830836387863)) (node (lf 7449600047) (lf 17046683665) (lf 7449600047) (lf 7449600047)) (lf 16040714439) (lf 66527500738601)) (node (node (lf 1946378261) (lf 3293509) (lf 1946378261) (lf 1946378261)) (node (lf 11437233557518980268054) (lf 139652339056726) (lf 11437233557518980268054) (lf 11437233557518980268054)) (lf 999917328870719638) (lf 130307900350637)) (node (node (lf 12013838499) (lf 3375473) (lf 12013838499) (lf 12013838499)) (lf 69823350956087) (lf 123710025195679) (lf 141303419347153)))) (node (node (node (node (lf 1335429) (lf 2056403) (lf 1335429) (lf 1335429)) (node (lf 99517145063587) (lf 3219847) (lf 99517145063587) (lf 99517145063587)) (lf 1441187619047604256) (lf 53332690051105)) (node (node (lf 1187857) (lf 3187075) (lf 1187857) (lf 1187857)) (node (lf 8560081976655523119240) (lf 14362001415) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 58829979623499) (lf 134705812644037)) (node (node (lf 7896026205551489900678) (lf 3506473) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 91882494582086001678942224) (lf 123156577386536) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (lf 1761491) (lf 16712081641)) (node (node (lf 6375612447) (lf 3178841) (lf 6375612447) (lf 6375612447)) (node (lf 31339772715033) (lf 131956831289446) (lf 31339772715033) (lf 31339772715033)) (lf 121510733373595) (lf 69826438324271))) (node (node (node (lf 1351813) (lf 206716306915384) (lf 1351813) (lf 1351813)) (node (lf 30239724216359) (lf 1105925) (lf 30239724216359) (lf 30239724216359)) (lf 13624729795) (lf 141302345474257)) (node (node (lf 3422773267) (lf 3211529) (lf 3422773267) (lf 3422773267)) (node (lf 15771984035) (lf 17046683655) (lf 15771984035) (lf 15771984035)) (lf 5167996997) (lf 13208364209916567371814)) (node (node (lf 101715631349911) (lf 3391797) (lf 101715631349911) (lf 101715631349911)) (node (lf 1482931) (lf 136351522422836) (lf 1482931) (lf 1482931)) (lf 134155184259268) (lf 130307900334251)) (node (node (lf 8191210140627843104918) (lf 3514795) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 101717107875993) (lf 6510321693) (lf 131407411994799))) (node (node (node (lf 237585) (lf 2056411) (lf 237585) (lf 237585)) (node (lf 127005875298467) (lf 1089600) (lf 127005875298467) (lf 127005875298467)) (lf 56630687883331) (lf 6913024067)) (node (node (lf 10268876947) (lf 3227925) (lf 10268876947) (lf 10268876947)) (node (lf 1417381) (lf 15033171985) (lf 1417381) (lf 1417381)) (lf 7449731147) (lf 1044962122311188646)) (node (node (lf 10671595675) (lf 3408193) (lf 10671595675) (lf 10671595675)) (node (lf 101716973740181) (lf 15435874368) (lf 101716973740181) (lf 101716973740181)) (lf 12617996333166656897094) (lf 7315742797)) (node (node (lf 1008894837821472912) (lf 3359083) (lf 1008894837821472912) (lf 1008894837821472912)) (lf 1466523) (lf 69825498701855) (lf 13577312605488510992464))) (node (node (node (lf 647185) (lf 141304358756543) (lf 647185) (lf 647185)) (node (lf 89462576903014139050622984) (lf 16644087928) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (lf 15637995717) (lf 57731139264549)) (node (node (lf 84022336846697872777953286) (lf 3178785) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 16040468655) (lf 100065759117336) (lf 16040468655) (lf 16040468655)) (lf 53331750412365) (lf 132506789404901)) (node (node (lf 6241361941) (lf 3227975) (lf 6241361941) (lf 6241361941)) (node (lf 105015777091735) (lf 128657491050586) (lf 105015777091735) (lf 105015777091735)) (lf 66526963769369) (lf 130307833233580)) (node (node (lf 15235080355) (lf 3482023) (lf 15235080355) (lf 15235080355)) (lf 69823216672799) (lf 140202833862863) (lf 141303419314353)))) (node (node (node (node (lf 1597575) (lf 1728691) (lf 1597575) (lf 1597575)) (node (lf 125906229436579) (lf 3441021) (lf 125906229436579) (lf 125906229436579)) (lf 4765294659) (lf 53332555800657)) (node (node (lf 663569) (lf 3252619) (lf 663569) (lf 663569)) (node (lf 1400875) (lf 15033171975) (lf 1400875) (lf 1400875)) (lf 58829979607107) (lf 8707908163813707907236)) (node (node (lf 48929945346069) (lf 3244331) (lf 48929945346069) (lf 48929945346069)) (node (lf 132503030849705) (lf 131952670539816) (lf 132503030849705) (lf 132503030849705)) (lf 14698602707) (lf 9150666052579048063144)) (node (node (lf 6375596055) (lf 3490139) (lf 6375596055) (lf 6375596055)) (node (lf 35737953542169) (lf 136355146301546) (lf 35737953542169) (lf 35737953542169)) (lf 9224371956933029675210) (lf 110621361578709332567638062))) (node (node (node (lf 188423) (lf 141303956283577) (lf 188423) (lf 188423)) (node (lf 56628540203047) (lf 1187845) (lf 56628540203047) (lf 56628540203047)) (lf 15235375299) (lf 1153045214564942032)) (node (node (lf 14161191059) (lf 3244301) (lf 14161191059) (lf 14161191059)) (node (lf 3020251173) (lf 11274616849) (lf 3020251173) (lf 3020251173)) (lf 6241787981) (lf 13208364209366475784230)) (node (node (lf 101715094446217) (lf 3522869) (lf 101715094446217) (lf 101715094446217)) (node (lf 12282388643) (lf 119858981978166) (lf 12282388643) (lf 12282388643)) (lf 1098999269451923604) (lf 129207851638955)) (node (node (lf 53330676293663) (lf 3424613) (lf 53330676293663) (lf 53330676293663)) (lf 136901614280873) (lf 14832853149) (lf 140203773452463))) (node (node (node (lf 368669) (lf 25502253148) (lf 368669) (lf 368669)) (node (lf 8486322021408760414342) (lf 14630821978) (lf 8486322021408760414342) (lf 8486322021408760414342)) (lf 13893165251) (lf 15504023779)) (node (node (lf 99516339658901) (lf 3227927) (lf 99516339658901) (lf 99516339658901)) (node (lf 3288719403) (lf 15435874321) (lf 3288719403) (lf 3288719403)) (lf 14027448523) (lf 62129454243941)) (node (node (lf 14698127515) (lf 3522881) (lf 14698127515) (lf 14698127515)) (node (lf 101716973625493) (lf 17046683712) (lf 101716973625493) (lf 101716973625493)) (lf 12617996333166656798742) (lf 62129722662957)) (node (node (lf 2885984291) (lf 3506539) (lf 2885984291) (lf 2885984291)) (lf 12013887643) (lf 69825364451407) (lf 13577312604388730732592))) (node (node (node (lf 647215) (lf 1153061709118423230) (lf 647215) (lf 647215)) (node (lf 89464347826477860678582280) (lf 1105937) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (lf 15637995657) (lf 59930162274341)) (node (node (lf 100615582834835) (lf 3178789) (lf 100615582834835) (lf 100615582834835)) (node (lf 12819226791) (lf 123155503644696) (lf 12819226791) (lf 12819226791)) (lf 12396716465226540220432) (lf 136905372803303)) (node (node (lf 1286299) (lf 3260747) (lf 1286299) (lf 1286299)) (node (lf 855785096552530070) (lf 125359358771296) (lf 855785096552530070) (lf 855785096552530070)) (lf 52233044189259) (lf 69826572574827)) (node (node (lf 29139809902627) (lf 3424627) (lf 29139809902627) (lf 29139809902627)) (lf 12819292319) (lf 122610245099679) (lf 9445818464107209818288))))) (node (node (node (node (node (lf 548869) (lf 679987) (lf 548869) (lf 548869)) (node (lf 55528357437477) (lf 3408249) (lf 55528357437477) (lf 55528357437477)) (lf 140200551833759) (lf 8265145767599913156766)) (node (node (lf 1302663) (lf 141304358904033) (lf 1302663) (lf 1302663)) (node (lf 97318121824393) (lf 11275395112) (lf 97318121824393) (lf 97318121824393)) (lf 114362498449544) (lf 13134568226422339960868)) (node (node (lf 100615985488019) (lf 3211559) (lf 100615985488019) (lf 100615985488019)) (node (lf 35737416622121) (lf 136349643374616) (lf 35737416622121) (lf 35737416622121)) (lf 1080987069898670224) (lf 15638257833)) (node (node (lf 1286293) (lf 3211601) (lf 1286293) (lf 1286293)) (node (lf 35737953558581) (lf 139653010145376) (lf 35737953558581) (lf 35737953558581)) (lf 12765570287955624935450) (lf 62129856897071))) (node (node (node (lf 1089541) (lf 2007269) (lf 1089541) (lf 1089541)) (node (lf 6641602578041397330052) (lf 3383707) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 5570617411) (lf 12986944728738600452128)) (node (node (lf 1204243) (lf 3416479) (lf 1204243) (lf 1204243)) (node (lf 129204361732267) (lf 15436144742) (lf 129204361732267) (lf 129204361732267)) (lf 129206509461699) (lf 61029942616163)) (node (node (lf 84626873552489231146975240) (lf 3211569) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 3691421747) (lf 117659824472116) (lf 3691421747) (lf 3691421747)) (lf 14832787653) (lf 13355938164705535475786)) (node (node (lf 14966595743) (lf 3318163) (lf 14966595743) (lf 14966595743)) (lf 35737953443865) (lf 9224371956382669815962) (lf 140203907735783))) (node (node (node (lf 1368199) (lf 136905574121656) (lf 1368199) (lf 1368199)) (node (lf 100616656707747) (lf 11274616837) (lf 100616656707747) (lf 100616656707747)) (lf 1459221259950268420) (lf 1153045214430625952)) (node (node (lf 14161240211) (lf 3211535) (lf 14161240211) (lf 14161240211)) (node (lf 11879686315) (lf 12215001142) (lf 11879686315) (lf 11879686315)) (lf 1695823) (lf 131407143526599)) (node (node (lf 828746454143238280) (lf 3506487) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 31339638579237) (lf 131953610063926) (lf 31339638579237) (lf 31339638579237)) (lf 52232775721031) (lf 9224435015574619766954)) (node (node (lf 87046200935750735069642768) (lf 3408231) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (lf 1116994424628740248) (lf 53332690034767) (lf 9372026984762097385646))) (node (node (node (lf 1417361) (lf 210015244632126) (lf 1417361) (lf 1417361)) (node (lf 31338833174565) (lf 15435874309) (lf 31338833174565) (lf 31338833174565)) (lf 15503909063) (lf 15504007363)) (node (node (lf 1237015) (lf 3473689) (lf 1237015) (lf 1237015)) (node (lf 4228243499) (lf 16107315312) (lf 4228243499) (lf 4228243499)) (lf 14966972619) (lf 66527500754985)) (node (node (lf 981871590655615122) (lf 3178821) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 34638307581975) (lf 128657222615126) (lf 34638307581975) (lf 34638307581975)) (lf 122060220809366) (lf 110016382146554406048989228)) (node (node (lf 87650737709102135901454371) (lf 3285391) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (lf 1564735) (lf 123710025195735) (lf 141303419363537)))) (node (node (node (node (lf 548899) (lf 2007251) (lf 548899) (lf 548899)) (node (lf 88255274378863047984037892) (lf 3506553) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 11806208975238511067168) (lf 1843297)) (node (node (lf 1695903) (lf 141304291786976) (lf 1695903) (lf 1695903)) (node (lf 101716705222793) (lf 12214919222) (lf 101716705222793) (lf 101716705222793)) (lf 127557309071496) (lf 134706081112293)) (node (node (lf 6715326495144419672198) (lf 3408169) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 62126769446957) (lf 11274813480) (lf 62126769446957) (lf 62126769446957)) (lf 5839151123) (lf 16712016101)) (node (node (lf 2214846491) (lf 3424599) (lf 2214846491) (lf 2214846491)) (node (lf 35737953558569) (lf 136354743648356) (lf 35737953558569) (lf 35737953558569)) (lf 122610379350219) (lf 61030076833871))) (node (node (node (lf 565253) (lf 66527500640313) (lf 565253) (lf 565253)) (node (lf 1368103) (lf 3506559) (lf 1368103) (lf 1368103)) (lf 13624713411) (lf 141302345490641)) (node (node (lf 5570207763) (lf 3547567) (lf 5570207763) (lf 5570207763)) (node (lf 11745452195) (lf 16107233392) (lf 11745452195) (lf 11745452195)) (lf 128656686538946) (lf 56631493189671)) (node (node (lf 84628054252200188107194376) (lf 3277107) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 3691405331) (lf 126455917625396) (lf 3691405331) (lf 3691405331)) (lf 14832672917) (lf 13355938164155175485482)) (node (node (lf 12819095703) (lf 3440993) (lf 12819095703) (lf 12819095703)) (lf 101717107974313) (lf 6241869901) (lf 140203907735727))) (node (node (node (lf 9740061023700435124228) (lf 2089211) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 127005875314855) (lf 12214255621) (lf 127005875314855) (lf 127005875314855)) (lf 1876165) (lf 6778806339)) (node (node (lf 29139004497941) (lf 3326223) (lf 29139004497941) (lf 29139004497941)) (node (lf 11879686309) (lf 14362484822) (lf 11879686309) (lf 11879686309)) (lf 7449747535) (lf 1071984270166999238)) (node (node (lf 50029725442067) (lf 3277119) (lf 50029725442067) (lf 50029725442067)) (node (lf 11363446580124630417428) (lf 14630469696) (lf 11363446580124630417428) (lf 11363446580124630417428)) (lf 52232641470487) (lf 7584194667)) (node (node (lf 123705863938201) (lf 3539303) (lf 123705863938201) (lf 123705863938201)) (lf 1564843) (lf 69825498701911) (lf 62129856946257))) (node (node (node (lf 94568470151300) (lf 141304358985951) (lf 94568470151300) (lf 94568470151300)) (node (lf 26940786647049) (lf 16107044869) (lf 26940786647049) (lf 26940786647049)) (lf 127008023109831) (lf 8634112179769926238370)) (node (node (lf 47832447000599) (lf 3244315) (lf 47832447000599) (lf 47832447000599)) (node (lf 11879702699) (lf 17046839422) (lf 11879702699) (lf 11879702699)) (lf 16040845519) (lf 66528037642281)) (node (node (lf 6241361947) (lf 3342661) (lf 6241361947) (lf 6241361947)) (node (lf 11437260579666835849238) (lf 123159932829786) (lf 11437260579666835849238) (lf 11437260579666835849238)) (lf 66526963769431) (lf 132507057823917)) (node (node (lf 15235063971) (lf 3408241) (lf 15235063971) (lf 15235063971)) (lf 69823350956079) (lf 123710025162959) (lf 141303419347121)))) (node (node (node (node (lf 1597573) (lf 2056371) (lf 1597573) (lf 1597573)) (node (lf 125905424130211) (lf 3375485) (lf 125905424130211) (lf 125905424130211)) (lf 11806208975238511067168) (lf 53332690018385)) (node (node (lf 139273) (lf 3195139) (lf 139273) (lf 139273)) (node (lf 8560118005452542083208) (lf 14362402902) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 50033081278531) (lf 128108474179749)) (node (node (lf 7896026205551422750854) (lf 3522857) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 91882494649641645491191824) (lf 125355600674856) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (lf 1794259) (lf 136905372803241)) (node (node (lf 4228112411) (lf 3211609) (lf 4228112411) (lf 4228112411)) (node (lf 66524279136297) (lf 136354877866086) (lf 66524279136297) (lf 66524279136297)) (lf 122610245066955) (lf 69826438291535))) (node (node (node (lf 1613957) (lf 1693419987324829752) (lf 1613957) (lf 1613957)) (node (lf 56628003282983) (lf 1089543) (lf 56628003282983) (lf 56628003282983)) (lf 14161600707) (lf 123709890896033)) (node (node (lf 10134659219) (lf 3227913) (lf 10134659219) (lf 10134659219)) (node (lf 1053937981860438178) (lf 17046757502) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 6241755211) (lf 108202919607636519910162470)) (node (node (lf 101715094462601) (lf 3424565) (lf 101715094462601) (lf 101715094462601)) (node (lf 12148170915) (lf 139650057355316) (lf 12148170915) (lf 12148170915)) (lf 120960373522580) (lf 131407411962059)) (node (node (lf 1318945) (lf 3539297) (lf 1318945) (lf 1318945)) (lf 136901614297257) (lf 12839366271999406604316) (lf 140203773485263))) (node (node (node (lf 368657) (lf 25502253148) (lf 368657) (lf 368657)) (node (lf 127005875364007) (lf 14362001413) (lf 127005875364007) (lf 127005875364007)) (lf 56630687948871) (lf 6913024035)) (node (node (lf 99516339626131) (lf 3277077) (lf 99516339626131) (lf 99516339626131)) (node (lf 15906218149) (lf 15033573472) (lf 15906218149) (lf 15906218149)) (lf 6375989319) (lf 1071984270166769830)) (node (node (lf 120407194837147) (lf 3440961) (lf 120407194837147) (lf 120407194837147)) (node (lf 12416622757) (lf 15704342592) (lf 12416622757) (lf 12416622757)) (lf 103366625961301253300994070) (lf 7315742765)) (node (node (lf 1008894837687255184) (lf 3391851) (lf 1008894837687255184) (lf 1008894837687255184)) (lf 1400987) (lf 52232909938767) (lf 13577312605488510992432))) (node (node (node (lf 385031) (lf 140203773386943) (lf 385031) (lf 385031)) (node (lf 89464347826477860678582308) (lf 17046683653) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (lf 13356277897) (lf 59930162520101)) (node (node (lf 84023517438318590189256710) (lf 3211553) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 11745452199) (lf 10201071640) (lf 11745452199) (lf 11745452199)) (lf 62128917192783) (lf 136904835916005)) (node (node (lf 10478164982626875818004) (lf 3342663) (lf 10478164982626875818004) (lf 10478164982626875818004)) (node (lf 101717107859607) (lf 131956025983066) (lf 101717107859607) (lf 101717107859607)) (lf 1549291054346977304) (lf 131957302001836)) (node (node (lf 15235113123) (lf 3539313) (lf 15235113123) (lf 15235113123)) (lf 11732417495893667069982) (lf 140202833862815) (lf 9445818464107210014928)))) (node (node (node (node (lf 1335443) (lf 1126034062429536434) (lf 1335443) (lf 1335443)) (node (lf 99517413531813) (lf 3473789) (lf 99517413531813) (lf 99517413531813)) (lf 5033730115) (lf 53332555800609)) (node (node (lf 1187977) (lf 3260675) (lf 1187977) (lf 1187977)) (node (lf 1342097980676988962) (lf 15033491552) (lf 1342097980676988962) (lf 1342097980676988962)) (lf 12175256455500821782594) (lf 9003056068993060733092)) (node (node (lf 18143619768329) (lf 3309867) (lf 18143619768329) (lf 18143619768329)) (node (lf 132503030833321) (lf 136350717116456) (lf 132503030833321) (lf 132503030833321)) (lf 14430134467) (lf 1925227)) (node (node (lf 6375858207) (lf 3178845) (lf 6375858207) (lf 6375858207)) (node (lf 66524816023605) (lf 139653681234026) (lf 66524816023605) (lf 66524816023605)) (lf 8191345281055680184474) (lf 132507192090855))) (node (node (node (lf 319495) (lf 141303956185273) (lf 319495) (lf 319495)) (node (lf 88858040197222780681601030) (lf 1089553) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 8338874188302428700867) (lf 1013431976714698912)) (node (node (lf 10403111059) (lf 3260685) (lf 10403111059) (lf 10403111059)) (node (lf 3288703013) (lf 11275477032) (lf 3288703013) (lf 3288703013)) (lf 7315529805) (lf 128108608643239)) (node (node (lf 101715631349897) (lf 3359031) (lf 101715631349897) (lf 101715631349897)) (node (lf 12282388627) (lf 123157516910646) (lf 12282388627) (lf 12282388627)) (lf 134155184144532) (lf 9224444023324234498250)) (node (node (lf 35736342732825) (lf 3457381) (lf 35736342732825) (lf 35736342732825)) (lf 136901614280857) (lf 15101304989) (lf 9372026984762366017742))) (node (node (node (lf 630813) (lf 25502253148) (lf 630813) (lf 630813)) (node (lf 8486322024707362447494) (lf 15033171973) (lf 8486322024707362447494) (lf 8486322024707362447494)) (lf 14430036163) (lf 15772459235)) (node (node (lf 10537345173) (lf 3277079) (lf 10537345173) (lf 10537345173)) (node (lf 3288719399) (lf 15436226662) (lf 3288719399) (lf 3288719399)) (lf 14027448519) (lf 66527500755045)) (node (node (lf 10671579283) (lf 3547567) (lf 10671579283) (lf 10671579283)) (node (lf 9002839869819446395028) (lf 119861129461846) (lf 9002839869819446395028) (lf 9002839869819446395028)) (lf 12617996332616565440534) (lf 7584194637)) (node (node (lf 3422855203) (lf 3178861) (lf 3422855203) (lf 3422855203)) (lf 1126004372394033306) (lf 69825364451359) (lf 141303419363565))) (node (node (node (lf 9961593105864873607174) (lf 1153061708313116862) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 89464347826477860678565896) (lf 1187975) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (lf 15638077637) (lf 13134568226422340206660)) (node (node (lf 118207768879251) (lf 3195173) (lf 118207768879251) (lf 118207768879251)) (node (lf 16040452263) (lf 125354526933016) (lf 16040452263) (lf 16040452263)) (lf 15101206735) (lf 16175145191)) (node (node (lf 14832345243) (lf 3293515) (lf 14832345243) (lf 14832345243)) (node (lf 828762948696850582) (lf 126458870415456) (lf 828762948696850582) (lf 828762948696850582)) (lf 51133398278219) (lf 62129856929871)) (node (node (lf 55528088969251) (lf 3473779) (lf 55528088969251) (lf 55528088969251)) (lf 17114325175) (lf 140202699612367) (lf 9445818464106941382832))))) (node (node (node (node (node (lf 286727) (lf 203416228479026) (lf 286727) (lf 286727)) (node (lf 55528894308389) (lf 3424633) (lf 55528894308389) (lf 55528894308389)) (lf 1144019320927797406) (lf 9371954918371161129118)) (node (node (lf 1433735) (lf 141303956250849) (lf 1433735) (lf 1433735)) (node (lf 101716168335497) (lf 12080021511) (lf 101716168335497) (lf 101716168335497)) (lf 1044949476048404616) (lf 128108474425541)) (node (node (lf 118208171532435) (lf 3227943) (lf 118208171532435) (lf 118208171532435)) (node (lf 62126769446959) (lf 139648178307096) (lf 62126769446959) (lf 62126769446959)) (lf 1728595) (lf 136905372803301)) (node (node (lf 14832345237) (lf 3342673) (lf 14832345237) (lf 14832345237)) (node (lf 31339772813353) (lf 126459138850916) (lf 31339772813353) (lf 31339772813353)) (lf 12765561280206010400794) (lf 69826572574799))) (node (node (node (lf 73733) (lf 16443547829) (lf 73733) (lf 73733)) (node (lf 8412490009117514285188) (lf 3408255) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 6644392003) (lf 12986944728738332016672)) (node (node (lf 1543675923) (lf 3449251) (lf 1543675923) (lf 1543675923)) (node (lf 11611234467) (lf 15704342535) (lf 11611234467) (lf 11611234467)) (lf 129207314800843) (lf 61029942616135)) (node (node (lf 84628054252200188107210772) (lf 3244337) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 3557187619) (lf 119858847760436) (lf 3557187619) (lf 3557187619)) (lf 14832787605) (lf 13355938164705535475754)) (node (node (lf 10671579287) (lf 3342687) (lf 10671579287) (lf 10671579287)) (lf 66524816023593) (lf 1810525) (lf 132507192058063))) (node (node (node (lf 1630343) (lf 140754200363192) (lf 1630343) (lf 1630343)) (node (lf 127004935774371) (lf 11275378728) (lf 127004935774371) (lf 127004935774371)) (lf 1614019) (lf 1859683)) (node (node (lf 7748434236364146507923) (lf 3244303) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 11611234469) (lf 524305) (lf 11611234469) (lf 11611234469)) (lf 5436465227) (lf 131407143526567)) (node (node (lf 828750302635278472) (lf 3522871) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 29140480991253) (lf 136351656640566) (lf 29140480991253) (lf 29140480991253)) (lf 52232775720983) (lf 9224444022773874507946)) (node (node (lf 88521357631641) (lf 3424615) (lf 88521357631641) (lf 88521357631641)) (lf 1116994424628641944) (lf 69825498701915) (lf 9372022478413690945710))) (node (node (node (lf 1286277) (lf 210015244501054) (lf 1286277) (lf 1286277)) (node (lf 31339370061863) (lf 15436128358) (lf 31339370061863) (lf 31339370061863)) (lf 118211393151171) (lf 15504007331)) (node (node (lf 47830433718291) (lf 3490073) (lf 47830433718291) (lf 47830433718291)) (node (lf 4228243495) (lf 16643981329) (lf 4228243495) (lf 4228243495)) (lf 16040714443) (lf 66528037642341)) (node (node (lf 1286173) (lf 3195205) (lf 1286173) (lf 1286173)) (node (lf 11437260579666835947558) (lf 131955757547606) (lf 11437260579666835947558) (lf 11437260579666835947558)) (lf 118211594469526) (lf 132507057873125)) (node (node (lf 11208532131) (lf 3309935) (lf 11208532131) (lf 11208532131)) (lf 35738356211759) (lf 123710025195727) (lf 141303419347177)))) (node (node (node (node (lf 9518817198302440767492) (lf 2007219) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 88255274414891845003001860) (lf 3539321) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (lf 1441187619047669808) (lf 53332690051161)) (node (node (lf 1695919) (lf 141303889133792) (lf 1695919) (lf 1695919)) (node (lf 6789194545579406164104) (lf 524295) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 1663051) (lf 130307766132933)) (node (node (lf 7895918115861830975622) (lf 3424553) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 62126769446953) (lf 117659019165736) (lf 62126769446953) (lf 62126769446953)) (lf 6107586627) (lf 136904835899561)) (node (node (lf 2214846487) (lf 3473751) (lf 2214846487) (lf 2214846487)) (node (lf 35737953558553) (lf 139653278580836) (lf 35737953558553) (lf 35737953558553)) (lf 138003676373211) (lf 61030076833839))) (node (node (node (lf 1122437) (lf 206716307046488) (lf 1122437) (lf 1122437)) (node (lf 30239321546787) (lf 3539327) (lf 30239321546787) (lf 30239321546787)) (lf 14161584323) (lf 123710025113761)) (node (node (lf 1812127763) (lf 3383707) (lf 1812127763) (lf 1812127763)) (node (lf 129204361715875) (lf 16643981319) (lf 129204361715875) (lf 129204361715875)) (lf 128657491869899) (lf 61029808136231)) (node (node (lf 84122774184073) (lf 3309875) (lf 84122774184073) (lf 84122774184073)) (node (lf 11289650596080848748562) (lf 128654940913716) (lf 11289650596080848748562) (lf 11289650596080848748562)) (lf 16443482261) (lf 131407546245323)) (node (node (lf 14966579351) (lf 3473761) (lf 14966579351) (lf 14966579351)) (lf 101717107974297) (lf 6241869853) (lf 140203773485287))) (node (node (node (lf 11342651529) (lf 16846250203) (lf 11342651529) (lf 11342651529)) (node (lf 100617059360931) (lf 12214902838) (lf 100617059360931) (lf 100617059360931)) (lf 1630279) (lf 6778806307)) (node (node (lf 10182728842672787832836) (lf 3178773) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 1450157) (lf 14630469649) (lf 1450157) (lf 1450157)) (lf 5302214727) (lf 1071984270166999206)) (node (node (lf 1270031589472165906) (lf 3350935) (lf 1270031589472165906) (lf 1270031589472165906)) (node (lf 1387139475112755220) (lf 15033172032) (lf 1387139475112755220) (lf 1387139475112755220)) (lf 47834326425623) (lf 7315742821)) (node (node (lf 725166411895472272) (lf 3178857) (lf 725166411895472272) (lf 725166411895472272)) (lf 1564827) (lf 53332690001951) (lf 62129856946225))) (node (node (node (lf 253969) (lf 141304358887647) (lf 253969) (lf 253969)) (node (lf 57727649128485) (lf 16107217008) (lf 57727649128485) (lf 57727649128485)) (lf 8486466157489704943750) (lf 1876069)) (node (node (lf 47832446984211) (lf 3277083) (lf 47832446984211) (lf 47832446984211)) (node (lf 11879702695) (lf 92369177608216) (lf 11879702695) (lf 11879702695)) (lf 8781650092566125297862) (lf 13282160193960349040680)) (node (node (lf 2214830101) (lf 3162439) (lf 2214830101) (lf 2214830101)) (node (lf 11437260579116744491030) (lf 125358956118106) (lf 11437260579116744491030) (lf 11437260579116744491030)) (lf 53332287348761) (lf 131957302051044)) (node (node (lf 11476983971) (lf 3441009) (lf 11476983971) (lf 11476983971)) (lf 69823350956063) (lf 140202833862871) (lf 132507057660081)))) (node (node (node (node (lf 1204359) (lf 1859795) (lf 1204359) (lf 1204359)) (node (lf 99517413499043) (lf 3391869) (lf 99517413499043) (lf 99517413499043)) (lf 1441187618644951072) (lf 53332690018337)) (node (node (lf 270353) (lf 3219847) (lf 270353) (lf 270353)) (node (lf 8560118009301034123400) (lf 14630469639) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 58829174300739) (lf 9003074085041039229124)) (node (node (lf 1253401) (lf 3162411) (lf 1253401) (lf 1253401)) (node (lf 97318524526761) (lf 126455112319016) (lf 97318524526761) (lf 97318524526761)) (lf 1728707) (lf 16175145129)) (node (node (lf 6375596059) (lf 3359067) (lf 6375596059) (lf 6375596059)) (node (lf 66524279136281) (lf 139653412798566) (lf 66524279136281) (lf 66524279136281)) (lf 122610245001371) (lf 69826438291503))) (node (node (node (lf 1105927) (lf 1693419987324829752) (lf 1105927) (lf 1105927)) (node (lf 56628540153895) (lf 1106053) (lf 56628540153895) (lf 56628540153895)) (lf 15235342531) (lf 141302345474209)) (node (node (lf 10403094675) (lf 3178765) (lf 10403094675) (lf 10403094675)) (node (lf 1417261) (lf 10200743953) (lf 1417261) (lf 1417261)) (lf 7315497035) (lf 13208337187768711561254)) (node (node (lf 88520954912905) (lf 3473717) (lf 88520954912905) (lf 88520954912905)) (node (lf 12148170899) (lf 12214337590) (lf 12148170899) (lf 12148170899)) (lf 134155184259220) (lf 131407411962027)) (node (node (lf 35736342749209) (lf 3375461) (lf 35736342749209) (lf 35736342749209)) (lf 136901614297241) (lf 15101305051) (lf 140203773485231))) (node (node (node (lf 630801) (lf 3113068) (lf 630801) (lf 630801)) (node (lf 6715398561535624495238) (lf 14362386518) (lf 6715398561535624495238) (lf 6715398561535624495238)) (lf 12027664488512300269574) (lf 7181459523)) (node (node (lf 10537312403) (lf 3162391) (lf 10537312403) (lf 10537312403)) (node (lf 1941677) (lf 15301640209) (lf 1941677) (lf 1941677)) (lf 7449731143) (lf 1071983720075411622)) (node (node (lf 10537361555) (lf 3473729) (lf 10537361555) (lf 10537361555)) (node (lf 12416622741) (lf 16107044928) (lf 12416622741) (lf 12416622741)) (lf 12617996333166656897046) (lf 7584194661)) (node (node (lf 1335331) (lf 3441003) (lf 1335331) (lf 1335331)) (lf 12819259547) (lf 69825364451415) (lf 13577312605488510795824))) (node (node (node (lf 385055) (lf 1153061709118554334) (lf 385055) (lf 385055)) (node (lf 89464347790445215167578120) (lf 17046741118) (lf 89464347790445215167578120) (lf 89464347790445215167578120)) (lf 15638077639) (lf 59930430971941)) (node (node (lf 84023517546408279781031942) (lf 3277089) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 12819226795) (lf 117657945423896) (lf 12819226795) (lf 12819226795)) (lf 62128917192781) (lf 15638257893)) (node (node (lf 10805813403) (lf 3162443) (lf 10805813403) (lf 10805813403)) (node (lf 105015642742935) (lf 136354072559706) (lf 105015642742935) (lf 105015642742935)) (lf 1549304248956297240) (lf 1957999)) (node (node (lf 8338730055520019054755) (lf 3359091) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 11732696719070564040734) (lf 122610245099727) (lf 9445818464107210014896)))) (node (node (node (node (lf 1597587) (lf 16712114405) (lf 1597587) (lf 1597587)) (node (lf 125905692598437) (lf 3506557) (lf 125905692598437) (lf 125905692598437)) (lf 5570601027) (lf 53332555735073)) (node (node (lf 1319057) (lf 3293443) (lf 1319057) (lf 1319057)) (node (lf 1342130966160048171) (lf 15301640199) (lf 1342130966160048171) (lf 1342130966160048171)) (lf 12175328513094859710530) (lf 9003074083391570215076)) (node (node (lf 48930482233367) (lf 3326251) (lf 48930482233367) (lf 48930482233367)) (node (lf 797232803100295312) (lf 139649252048936) (lf 797232803100295312) (lf 797232803100295312)) (lf 14430134419) (lf 59930565173323)) (node (node (lf 10805829787) (lf 3195229) (lf 10805829787) (lf 10805829787)) (node (lf 31339638497305) (lf 136355548954736) (lf 31339638497305) (lf 31339638497305)) (lf 9224371956933029675162) (lf 140203907735787))) (node (node (node (lf 581639) (lf 140754200461544) (lf 581639) (lf 581639)) (node (lf 88859811084653856798556166) (lf 1187973) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 1613893) (lf 1153045214564941984)) (node (node (lf 12013723795) (lf 3293453) (lf 12013723795) (lf 12013723795)) (node (lf 7315267629) (lf 12080021521) (lf 7315267629) (lf 7315267629)) (lf 6241755205) (lf 131407277777095)) (node (node (lf 6789122479188201341064) (lf 3408183) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 1466531) (lf 125356540198966) (lf 1466531) (lf 1466531)) (lf 1761367) (lf 9224444023324234498218)) (node (node (lf 53328528777241) (lf 3506533) (lf 53328528777241) (lf 53328528777241)) (lf 136901614182553) (lf 123160135155868) (lf 9372026984762366017710))) (node (node (node (lf 630829) (lf 2089087) (lf 630829) (lf 630829)) (node (lf 8486322024707295297670) (lf 15033475168) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 15503777987) (lf 15369789635)) (node (node (lf 12147957909) (lf 3375385) (lf 12147957909) (lf 12147957909)) (node (lf 4228259887) (lf 15704342545) (lf 4228259887) (lf 4228259887)) (lf 14966989007) (lf 57731273498665)) (node (node (lf 120407194820755) (lf 3359043) (lf 120407194820755) (lf 120407194820755)) (node (lf 1499191) (lf 123159664394326) (lf 1499191) (lf 1499191)) (lf 122609976631447) (lf 7584194605)) (node (node (lf 6644080675) (lf 3195245) (lf 6644080675) (lf 6644080675)) (lf 1482925) (lf 69825364418639) (lf 132507192107217))) (node (node (node (lf 1302673) (lf 1148555359906676926) (lf 1302673) (lf 1302673)) (node (lf 97318121824421) (lf 10200743943) (lf 97318121824421) (lf 97318121824421)) (lf 14027366537) (lf 13134568226422340206628)) (node (node (lf 100615985504407) (lf 3227941) (lf 100615985504407) (lf 100615985504407)) (node (lf 16040583343) (lf 126454038577176) (lf 16040583343) (lf 16040583343)) (lf 16174948559) (lf 132506789404841)) (node (node (lf 10805813397) (lf 3342667) (lf 10805813397) (lf 10805813397)) (node (lf 855785096552431766) (lf 128657893703776) (lf 855785096552431766) (lf 855785096552431766)) (lf 52232909905995) (lf 62129856929839)) (node (node (lf 29140078338083) (lf 3539315) (lf 29140078338083) (lf 29140078338083)) (lf 17114325167) (lf 140202699612319) (lf 9445818463007429755056))))))
set_option maxRecDepth 524288 in
private def p2398580 : Prog := (q (q (q (q (q (q (ReplayFast.packedGroup 6 0xf946828a4906720dec1a783b512662914452830f12a6105a6c3c02d0056009c421883f076a1b6438987010e1a29145288a6d14ca2984187864904fa1a046c2cd5d1219360e4418a511a6629d26c0c6011aff1ee443b4d7d88ca1b326bdc24d195135e664f89a89aef00ac0148027025a0d3c6b288e09aeb0bec0484d73914e26b266ec6df19ba207c5304d718df620fa6b7c3b11adb208c4214d6b9aca254a6b4c5d10c4e359e26688629a1f00ac01386d90e32343a6b2ca191265358e2f285649ac30d3468a89309abf11942b34d5d943226e26adca0d1ab326cc4734d57978a1e046514c6d98da21926aacd2b14e2213451980251102220c5368a5d09ea144c6328821189e113c232845d0b8217e45328c0114b21e0c40e85a90c8e189435d8c5b1351354e421883f0db21c4c3808d4d14da29943c088649aa334ac538802b004e208441f86d90e261c645368a451a1709e418789111a1610526a7c713107d35360158027144628a445788a71216250413c8367148a0c941dd8a489a97113434e4d498f161aea6a3cc9314b1351649e8a2512a1350e41185651492170462688669a83208469ac83f18bb08b462e8d349a7f2f1469ec8a7140d23a650888e89a7721cc6274d39882234de5038a0912a934d65328719046e2912699c8671a63288c4578951082133362088951115e288c6664d2f88ca08dc5324d2d99aa2912695c5731a53332452e4d2787ca1042692c86709b22192691c8130ac934864718d1f914e255420848eb942623aa68ec6d90056009c11b827d14ca0c3c37d8a6c9a3732844334d198aa6135c4314d178f0e218a68ac8af1446219a689c2731489344619c837a9a1f09e45224d09805600a41a789311266342449a4d0d910e29b40158027108a1b6438c8a4504f20c3c488840f1a1722a44ab4d09915e22944538a2312a6286c432840f0f9e215a683ca0b13921aca682c33107620dea681c8a9122134062fb8cff894e169267ec45d0acd33ee49888af1446218a67cc719108d33de3d2887899eb20cc679c85919e32814677ca19142d33b65028ceb8b5233a64528a1710b1339e410884499cb221c432878114d9338e5e585f10ac93386410883e99bf11942b44cdd8db21b8c5368cdb910220fa66cc02b00520c941a6836717ce24c266bc8a51389335638c8ca699a71c6441f4cd18b8e219a667c513199b219c665c5c10ac9332628985ef0ac9331e3728cc58056009c63acc7504f1323e6478910998717ec2b54caf947228c44198a03115e288c433886509b232ba660c86714e932e665c893c997f1ddc3674cbd8a2a32ca65dca23197322bc5018832996f0ed46464cb589521692659c5b70b3d32c61a78a48995f1e5c03e493b915a24ea656c34d1266229450288329957281450c8933069932a619883ad06f9329e41183bb10893296604893699472194650ca03193f28945114c9b8c92326a64ecc5b1405326e016802b0d02326660c8834992f281c50489ee992b17e42b54c938b522162648c6490d01323e4f98a0a991b0ce41be4c8b944622bc644c931069d321e5198025190b0cf419d8022990728044834c81914a24cc1a74c7f867231f41c04c7598ea244263eca3b14660fec1fc809098f711342464c7980fa231444b88eb029d31de37a883e98eb22a4505883698e711946324c7188aa154c26c86b098df2634636ca09145131ae23286d298d328044b94c678a12175422a855298cb144c2b34c17982e24ca631c33107620df2630c6fb18bf221c41f4c5d88ca1c0436988170acd316e51289c298b314dc0c4806c98af192433f4c55831216fa629c8831085314606c8536989f144c2b24c4d864a288c51488af114e24c44a889410696104408c836885b70b6c14e4c4b92ee28444b24c498d32311e3b6806c985f13ac6174c458f7613ac0484c4385661d1a620c64b0e961c9a61fc2470e061b4a61ec7a7012130ee3ce87469873208c40e4c378c961d3c3924c358c961d3c42b872518672854618ca2513a530be17f8090985b220443b4c2b887630a63338022984f192c3964c1d8cbe3072612c77916f9308e13a8c21938628944854c1f90360f4c2cf4c1d8cc2008a60dc661103930664dc8c179432281260ac0f101de304a4e4c9f31391304e11c823b17af2f5c0074c118692303e0fc869e981b1004301887e981703241a64c09915226f2603c0ed06d1301611b83669807198c40e4c01867e0d040114bff8e7e0b5c0364bfd845a07e40fb4bfb8f6e1ed40484bf9918a2fde030889711712fd63bc86b297e722440074bf18cd212a43a24bef8cd219ac0114bed801e01844488a11116d2fae1b38be994062f9e512893c97cb230c508898297c7129c2fe859a97c320645e04bdf8eae215a5eec4650ac52f6e22d8bd9894610f25ebc07d112a284c4624bd5918a01f25e9c85517a3229c50d4bcf886210b439e4bcd8766051a5e5c51d0a3e008a5e4c2470da52f1e0818566978b1b844184bc388ca2f0612686d2977f0ce440e4bbd8dce20c25ddc81b101a145c28c80df0046084c1ae4bb981be14e25dbc39110652ed6370882e9767088434e4bb1965a1b845984baf873a2cda5d6c44d0a652eae5d48b37073a2c825d4c38b07222c8a5d3cba7171a2e5436d8b9e974f2e9c5c386e117152e9e36e86e717252e965b0856d16f5) (ReplayFast.packedGroup 6 0x2982002c07d07ea23244f2894c8003294407b80ed149a102c538800501ca000453a8117005600a40138833140a283445288ab1266239c09681c314ba0ff444b8cb08003102c5388005005600a44198a05114a24cc1a78027005200142058a7101ee20cc50688ab11ce04b40e18a5d140622bc51180ed149a045c0728a33004a292419888290002299444b83e510ce17042eb8a590a2a16dc429881d0b3631446154897866228ec519802506f60e041d6822d148a014466286ed0dd61b645368a610007140c63d4001800a03dc2058a711066292441480ed149a0cc450188af144627dc07580e5195e231444b892b0002000c1f2886710ca15342eb878b100e296453486470a2a34ea001c331191500060018001065d3376426887a81ef00142058a7101ee0e8c663c02b005232b64198c8199022812472c02b00520c9465640f781ee294244dc6e51a9903de2058a710752295400280e50052009c07b8a751b3a04b40e18d2881ef102c53883a914922394526833114aa00140728029004e000451888331406283445788ab1446239c096818f01ee236c44d88c7195e331c5324ccf8996359a663c1c314ba144c66783e50aca0e042f68cdc995f0cc465783e519170e041bd822d075a331c52248e591ca29424d3c237198d2396205800501ca2392466c9a7114701f445188cc91cb009c0148a71072e20cc50688ab11ce04b40e18a5d140622bc5118a55199229d41f58cce8817102c4728a4907362942472ccd5148a0e94528440b91ca03b400280e50816322a666c5090b86160a645cc8b1499102e5268d1f14ba221c4418a5114da29d4666840b1492208c6828c6307620f941168d0c881700ac0148027069e342449983e508162294486833906f60e041da822d1a2533365288029004e04b447188a712aa333268fcd1f0386294268fca51004e00a409688e3114e25545268ccd9a4e362a5e5c1630b4928e628d8d6291cb295407288e514a228ec5198025071e0e6c1d28a4d149229146828c63049209145e585670aca13a40d8809091cb294451c8a55000a03940158029004e20844218d351152239449b812d038629746648a75199a0fac1a78d1e9a6b208441f89111b0e343c69a8a4c999b20846664d1f9a3e2932666c83f0e021c646c38a65148a293411b8d5299130fac6888a4c947328e45284bfb9436216251cca55000a03940148027147229d44418a5d038604b447188a7135a313c2e085f90c4616a452c4a39999a06641f28a55000a039451c800114620fac1f68a4d01ee0ce468288db0702292444d88c717f601f445784c51912288c6728a6519ba29740e18d76999b33345284d3b909e2072690c325069933360028029004e333453a888314ba070c690812c9a570ec44224ccd94aa00140728513189e33342b34d1f87622922666c5c11042144c016802b0052009c2328a6510ce288c45788df136e04b40e18a5d110e18ac5368533089a298432487570d05001608f8d83000925ce6c28c908243058c1ee400594a2001453880e514aa34ac53a857314ba144c090811f199a295428980e5147628cc51c802b004e000451883e503320fac1f680f7149a236c19c889b18ca15941c088c709d211942e085f1045a01f453280910f2a09244318a45145e1b9413c8915915a2452002ca51024200145268973191533963ca886299bb28ec519802504aa094c66e490f9412243a671cc9f136d322e4108d8692e700145268a550242047c072802b00520004518897307ca066468280f71492236c44d88c7191629d44418a5d069e313c49a85f9114e296450d8c9299170f946828a49147228c41f6807d17f622bc5118c891916218a66ecce30121322e3ca8d4c991317042ed8da30ac92fee0158029191125ce015802912e629d469d8d051ac125ce4b98a49005600a462785c11916219a4b9cc630762208c42286d9045a00ac0138da7148a09e468f890e800b29540728a3b146600144b983e506ca0fac53a884d18e621ec43c8a650c0618040488bfb0f5a29a4536865118ca2084227883f19ba365a4b9c121023e03944b98a751a8235424b9c12101ca25cc4068d4292e704840728d351aa500160748a550242047c0728a33147200ac0148025000a28c4672836507d60f9c53a884d1aaa31cc441888100fa299452e8a6d118e226c4b98c650a26313c410845708ba17e46008a59103a16a43238cdd148a33545248da9869e342e6cc885899bb00ac0138cdd061e09dc61086b699cb00ac0148ce514ea31cc4408a6514da342c5228cd51ac329242088d6b069d342e015802719ba08dc6854ce599ca2924192802b0052313c2e08d6099cb33946a6cc7314c9339608b8a33147600946d38051148a208c42f823719ca22343898513189e21142e088671a9a1b7c530844d0a7212341ad87eb0d4133966728887144629b4457830f12a210526d3c02d0056329c36c87150e1e1c0c5368a6114ca1e043248865144622bc4db86809a4f349c6824da5882229426d1c51b14b136861d48a50992300b40158c909b3f113434b4d9d91ce22ac6cdca0d106536665e889349b2f1c645224d958f02364e32486b09b23192435b4d8f8e3221026c6c24d0d9d362e6bb8a489b1317344334d8381da2934072802b005215c42b78547024229c452e88211b0e221c6c18a5114da)) (q (ReplayFast.packedGroup 6 0x269c5248277000229040728a3b146600943188a550ada15242a3854314ba34a40278c7f028e05140bf81cb0c72034c2058a650e0a1234245842b08c6008c0368091048e0c5c14b440b84ee039401580291ac220c45018a05115e22944e18933069a0c8c40183250815358636c86dd091a11345304d2984ee18c452a8547134e29240128a4519821b6437286eb0dda29945308a6d104a113432d869d0d2e1f743b686cf03ce0892660c27701ca00ac01480271062280c5028a0b115e22944548a23126624441a6827906460c941168a4d07020f941fe8cc098ff09dc0008a41005600a41d98a51149a0c941a68931126624d445788a5114e27dc5118a051436201c68f88310c8e29d436c888514da1b9c5308857104a11343a486968c63269c52480011482039428985670aca13a463f8a451a523584318804f028d35864d38a4901ca144c2b3856509d231fc5228d290002290451d804f028e05140bf81a503a134a607285130aca17044d38a49000229040158029076629445268325069a24c44578a231a3e29d46648d2914b931fe13b80e5005600a4013889b1062281450588a5115224cc488834d04f20c941168c7f149934a62e08001148200ac01483b314a22934192834d126222bc5118d1f14ea17e452c85a91a513556129837c99631b6413b800114820ee45288a4519b220c45368a050e121bf44528a6114ca26e464849a799621b6413b80011482039406f88291aaa29544188a07114e26b46b089a7028a050c24081b50a7214f428a85a70c6e296452e85c30c45269e13b800114820ebc1dc8a4d14a2291466c89a714da1bf45324d618db209dc4188a03115e288c41480011482037c072856d0a8e29746b081450286120431b853c9ac309dc0008a41075e0ee45268a51148a336468f8a6d110a29d26aac8290002290406f80e50a26159c6a8c4730a71351e534874f14c132c64148cb104ee000452080e51aa22934198837b07ca351c4198a07114e255406f8143036a36926a9c5a710b1354665880011482039413b8d47106628144528a03115e288c06f81451372013c52289a714ca33145288cd91a5a29b26a3ccb104ee000452080e5147600946a38a550ada297406f81430c6e073429b881b06ba0b4c0364d479962000452080e501be144c0a2853908ea159a6a1c0e501be35060278144996309dc0008a41075e0ee45268a51148a32c466c8a6d0056009c405882714c21bac4188a03140a282c45788a51152288c4dc8911192209e4532822d1a5a1b3a658c2770002290452883b9148a0ebc5268cd914da32c44d3883314ca280c50288af114a288c4dc80df1a7734b46624d2f889e08b436a4d2d8eee1e9453a8d2787d62192662c02d0056349c53086eb0d023314323822d0d9d349e51980250cb61134366869d0a72117c10d8519004532c613b8001148229441dc8a45075e293466c8a6d146600946588a550ada151c52e888501be29d468f8a23115e280c4188d098dd61b945308a650cb6113434e85390436146428b802299b300ac01386ed061e20c4647827c996309dc0008a41075e29341dc8a4501ca00ac01385131136159c4188a0b115224446978278995f198c3664c2b9042210a205ca4d0d6e08b41be4277881629c413b8c2b14a21b641cc8a450e1e1c0c38a8a6114ca29b46488c899376229c50d8bde990f225c42a4c2b8706339a44bcc9f142909de524840b14e229441c18cb10db203940158027112e2934631822d0e2629b466a8a45061e09dc48688a513721b64386870101ed225e1c68d2c881729c42058001148232bc5248c2b190e210c36c802d005600a440f8a61112e0d3a643c821108130ae0158029076e0efc5268a51148a0c941a68933114a24346158ce0937b1e7c6164897926e22a44de88970d0a1d5c5364c2b8056009c36c8c2a881729c46578a4901ca102c66c8c8714ba221c4418a5114da29d468483e51911321e5288d27149a33646578a4910422114410860d005600a469d8881069e34a453689350b4e16a44538a59143614544258bdf0a6629842258687190e2072693ccd9195e29240158029064a0d344988933126a22bc45288a7144624344a98a1b18ba208453a88811a4e29b44228a4517be1c3c5304cd9995e29240008a41005600a41db83bf107a29345288a45064a0d344988933115e22944fb8a23121a254c6938a751a3e0fac2a68cd910ca201c11682370eee191c3678a649a4f00ac013888114da0c3c1398365081d31762e68d1e881729c452a8d27195e29240728821108a1b6401580290e1a1c042058a6114ca08b462e8c91149a26f41be88a9064624dc1a64c7d805600a41a6832318fa0dea69dc02b0052223444b8d35994a0d3a694c02b005236a2693c001148232bc52480e5005600a41db83bf149a29445228325069a24c44998935115e22944538a2312a6286c6938a5d110e220c5368a75061e0fac2074d27989e170468f8a750bf2351a68fc3eb10cd347663785529a2728244c64d0f944a2622657c0e5195e00045208d0d877a32c64118844995f3354380840b148a2994116823718c62932645c3bd1ad930ae68e827892e700ac01386e3061e09f2495cc5b136d102e36c870d0e02102c68748978db21bec38380f781ee2992205ca6512e62982000c40b14e2368400040f79922) (ReplayFast.packedGroup 6 0x381e0e186229c0b1b642464e03813e027403f8a7d021e04541d781489c03343c5014dff80fe018c06281649bfb03b42ab4dfb823210426fcc43b095537de199881c9beb0c3c3ea4dc1814602840328dc09be7028404e83b518fd37c63bd88629b8337044314def87ca219a6f6c1b90c4d37ae205867e9ac3028404e8383072e35826f4cc190cfd379e12986d69bcb094c3694de3895a16926f0c66d1039256e20888ad915a256a6efc78b0d6137762e688629bb7213443c4dd99a5a2f465e889ba9baf070c1d284169bab028404e83b50531374e36e882e9ba31e2c3594dcf84c6103a6e6c50b1125372e2e0859a9b93027c04e807f14fa037c1ae813f066e0cc408a4dc7846e1ada6e2c335066e008a6e1c36718da25026e0c7771b6536fe1f58ac89b7b192c3a586e70cf936ee0de80cd024d2256509889497f32fe403e4db981be0d2c5604db7889e15626dac0a3014201943d28db38ee61fe26d8c2bd082d36be19283689b5b1e2c6934dab83760fa420a4da9873a2b226d3c0cd069536961fe88789b4703942b54da183f21d2462b4d9d8e0a1b3245bc8b700c1361e3fc8ae49ac30a5c1268ac49a9b1c141d58abc9a870e8c4194d2d8e9e215a684ca0517e7229450b88569127224c5f94d01940a33664528a1710b5331e42d8d87142d331633e8bd397a626ea660c84f0a363402658c07d0f32232c4d289e692ef28444bb4c9b8a2a167a05fc0bf021931fe1268296987b1ea45ddc2510d9d269e23689a693a7008423586cd0da61ea412b49b98f521ff2488c06501461dcc3ff48a98cb61a7244dc85b142a22bc4e989f70e4a15fc40346318f5613fc3fe4139827229422a1c4630d990d9640b8538827304e4522827706ca29242a183a7198d150e13b854314aa0d945248139148a0e9c2b6854714ba330413b8001148228ec01286d90dd61b945308a650cb61134412869d0d2e0b5403680dd0b7a14f22a1c27706ca292409c8a45074e18c21b2c139148a09dc1d380011482039451d8a330056009c1b285431136299406f88291776050c41a8a03140a282c45788a51152288c4dc891104fa0c3c53686fd198a1ea43d38d2d012229340d1833106f52eee13b80011482037c658489b84ee00045208a33004a1b9464d8a61104e113406f85391036146428b835d0436008a2a1c277113629541b28139148a0e9c2a18001148203942b68a5d01be20a45dd8cb1039631fc1d38a3b146600ac0138cd9106229b450586fd0a0622a4488827d06061ff43d48c3c98ff04e4522827701ca28cc5328c7f149a0cc41bd837d06ba0bec0f3825891370d9413b8139148a0e9c072889b1a12353269dc6fd0d9d342609c8a4504ee039401580271a8620c45268a0b066222a46ce837c86cb09dc09c8a45074e0004520802b004e0ebc52680df10520d9465888351406281450588af114a22a451189b9122209e413e8237061e299453686fd1a7532c64148a33004a1b64684436584ee04e452283a7000229041d78a4d1ac2295406f856d14ba368463f8a650a8e150c015802719b232c44188a6d1406282c28188af1152288c488827904fa0d9418187fd0eee1e944348a749b4320a451d80250db21bac3728a6114ca113432d869d0a7a088c2de806c9b3b244411682789ac300045208277075e293409c8a45074e039444d8d4d1a8709dc09c8a4518ff00ac013823704f224444548a0b1061226e09c8a4504ee039444d4bbb81be050a31cc5c11a3d18be1ce883282730004520804f1a86292413b802b005204e463f8c811061102e60c882e82730004520804f01ca150c6a18a490816295409c8147028a05fc31c862f14a118e636c80011482039402785431a8629242058a5502720514069814704ee072c6b08a65177628ec519802508c6117c04880230496199c14b82f30d9d18be13b839d147629740e8856d0c5e02344198a4d141e24ec31c413984ee0004520802b00520e0c1d98a4d064a0d3449988a5140a18bc52e88310db20004520804f04ee04e45ddc48b0912140c2268bba827309dc0008a41009e358453286d9147628cc2318d9d0272072c0488da114da1b9c5308825089a123431ac6350a79368628187a906361ff26cec277000229040278d6114ca117c36c80e5147628cc012814101a6037401186671b3a11c42818a6d00da1b9c1088a61104a1a726cec6450a5a12326b0c6e11ac2140c536462f8ada2392205c0011482013c6ce8d43149229440008a4101ca051c2898565034a09dc6398a6518ca113c0a2817f14760e740e8862f081536761c1802b1a86292413b8029000229041d98a4d064a0d3449988a5140a03946398c650a26299422e8831000229040278277147628cc01286d90dba1b846b08a6114da11c4412853901a6037401182150cc231226a1c00114820ee46a14d97940a2eda6c5c0df0289361e4528d83940a20ba6bbc4610acd34a6122837c977729b43738a608a87150c13b8bbb1a5135b65148c7d9a7a20ba5ddc2770a8631f41c18277000229040728a3b1466009406f88291776050c29b818300da08741ae833114a20e445264d678bda358e23085689a5329141d38a5098ff0e0c13b8001148203940a280df18fb29441ce8a48934f1e9c366463981ca31f22a1c277134e29242a18cc68c6309dc0728513113615942e08cc08a87))) (q (q (ReplayFast.packedGroup 6 0x169c53e8a3f0a2a229440e832318020ccc1eb8ac10b4a0e1421688591436229c49a834b019214e2452c51515aa1cdc1fe8ac5159221c41f2884d1b92028c04e88a5185a2ba41c88e6f106620c42b686d9159a158c232848d15ba113470c48a580c62b5456485a700ca2b9444788af0cba2b643ab83e310ba39c450b8ab9114a0e3c0e18953082122be28a8dc90b4e020c4578c1d803e058c6f148af8c8e29f451f8c2915ba22bc60e8ad8915f2b843bc874d0146027436d8855142a286c45788a7138626ec70686b09c6730cc39348ab903612a45f883db0b491cde03280630e6e0ccc1f1473780ca018c1f18ac90e6e220c442884d1b9221fc5748ae50b4e216450b8a1b114a229c50289bb1156144c7018eae91572b9457480830102207445580d90a7210fc7198ae10f8236f432d8ad89c67191c57287af0cba2b645d388e78eae19f239bc84d1b92020c03185bf0a2a1cdc440887f103a22ac00f81630b4a0f7439c84ac9157020c0408a7d147e30a45f787c08e6f1cdc56280630b7e145456a8ac91b9201fc53e8ae9111e0e4471980c901be036455c810d0ae6070c4198a0d1156239c09380ed0aca2b32719c3910a2a21346e485a710fe1e9456e8859142e229450288310dba3a2429c473780c616fc28a8ad5109a37242d3887f103a1ddc39b8ae9111e1f843d28859142a285c45788a5138628147198383075e39f44194e3395ba191c050809d010229f41bc822d03e61acc12c86dd0532088456c4737909a020c0408a7d147e220468283b106f21b1c3e0873717de02f41ee4dc98b4e17047198acd1d622ba45648ea51ce22ae46e4862b15aa15bc75d8eb3135537266e48ac51d4a3ac46b78ae89b933ac45748e33159a17042d3806500c637243158ad51d7e15bc55c8e7107c53afe5648ea51cd23aea738c09f013a39c275dc09f013a188c0e18ab91ce30ef47384e9b81ca156a6e4ceb115d2208441f85a71d622ba474d8ac91b923aec5724ebd8a1237f275dc6d90e322af41c6830f10b2285c452895313da103c1f28ddb0eee1f543ab8eb715b13ae668583489ceb154c4c4ce7513113836706867c9d6f2084386883e9d6b0f443a24eb19d622b22759c8a5142e354a758cdc915ca354c50b88a5140a3ac4560839d1d5f2ef47574eb19aa6285c4528a051c66372457285a71c063a64757c8311d5b2b64755c6d918f5380e1c883a91c3a2b1455c80fb01be380a74fc5151039372674d8e33159a169c74f862b11022b545748ac90ada37245628ea9872233d2752c06500c60f8a6e4c5c11d363a7c4408ae91592169c3158ad51c66385c55c807f0106181428a886d10de21cc04f809d1d4a372429781489d4b019403183af07c537265648e17157233cc566856d0146028453e8065147e3a94419862f0ff20e9c5608abd066237241bd881d044203ec5f787729d3f3a6c2d38ac91d3e2ba4753c71319c13a7e0508ea70f3e2b8474f891118f7028c04e8c7a9d3f3a7c7524ea7814602843fe8cf31d4b1b6441883a71d453a7e50288a5142e3a7c42a4ea38e2e2af2750cae10f3e1fea74fc74f0e122b6274ec6fd0e122b743248ad89d3738cc041807f0c1216dc3054e85814602847424e99977a1d5c6804e9790c638e435c4dc78c92371a74ac7131c8a2b9456e87570f0221547208e8f98b6285272dc859040e24ee510893b069138ce7198e5b0b82169c7474e9394463a4651289ea9d1f2b145768ac91cee347a746ce4515b93a2e051809d0db21bac2468e89889a2b62743c09f013a0e0c1c5839715822ae4738c0df029138ce7388ae91c6639fe7168ac89c6739bc7198ae51cb639c45748aed0b82169c05180a110621b6473f8e858ffe1ff43a487771d072154740c89710c539fe7388e5b0c56222a73ec573157139be2d38cf29c0b028c04e8e049c6739c457485a71cde20944148ad915821b9c3ab8e331cf734044184e6f9cb62bb428985c10b4e0ce47374d3f9a7e286a739ccf3106139be70a88af144639bc4314e719cb62bb428985c10b4e020c03f88211ce22114421862b0c0e16342c787131ce62b9273ccc871be139ce7398e77944639d64578e149ce7218c6f887770f022b8456e86630e8e0f4440e4e7180ca018c1d883e29cdf37c43c08ae115ba21446014e6d838639ae3118e6990b2399e67789aa9ccb027c04e8103076e051a731c7790ca21ac2730c3250695397e0648e569cbb0c941a44e2d813e02741c18391075238b45624e5b80c617bc2fc85be9cb3040c6324e178ae6385a1e3c3c301be0f1a72bc43f0a7139561038c569ca710fc2424e51840e1a02727c73707b9393637d87fc9c971fec724c7490cf9391e2328adc9c8b028c04e8e4388ca1c042454e418db21c3438c8ad9157a192471fc2370d65335e11b88070d66335c4fc4e3d945238ee50489409c7328a471bca09138d38d615987449c67027c04e8383074638b2718c7810ef62b745708e2f8cc61cf2716cab91c57040c0a34e2986662b02713c99113662512712c01d003e19b2711c98b143227e2710c237157930a653e8a3f0cca30a270fc65b1039387604f809d07060ea470dc1471571386636e8ad89c2f0ea40e188330c4635ce6b98a069c2b285442c4e13840e0d3a708c3eb06d9383e187827a9c1b10fc705c44f0909382607681c30aae262445789a90c45) (ReplayFast.packedGroup 6 0x3c0677385529c630c946034bef9c622b9405f8bef0a7e3bf63898ee49deb1d3c42a4ec78e922152718c8c710422fbc56e8dc91dea1e047638e309df70c3c3ed4ef58b4e02fc5f78add0a7e3a547628ad90c921d5c77a8e0b087e331277acbef15ba192405f853f1d2a1ac475989c49d2b1b647724e0b814602747054e798db619f21adc35b0d3938c63bb87790f022b84576884f10ed37161f28ac506720e025f7c82117dd300651f8a7d1b892fbe7628bef0cc6231c4278dc9147e29f428a881d1802198c4278065095216941ed88ab18761dd26c3c7d319b227b25f7c701017e231c2d38ce117de14544108e771b0d37062b78e069b0f221c56a888115da17345648c5d1b822b1432d8853177d2fbe57080bf118e169c2db882107ae2b54572874d15da173473c49bb941226ea471ca0911c522be77e8a2a817f02fc4638dc9159a146c4298563147e29f4600843307a6169239dc3eb1e2102fe2d388c71e022ba47878ac51b922b3428d8565104202fc42980a3014202040328a3f14fa020c39d80fd103a30a45f78add15c23b1456c87730e9e215450d8a091c622bb43e38e95115e361a718cf0115d237241eb883f10ee1ddc718473b958a2b0419288210a361594072807f14fa2ae40868389017a1cec1b48ce9127d1cee041873a817f231c7808ae910423724566851b0aca3c3c03f8a7d010639c408680bf017a3c5c576884b103a3bec2d287351de91cee1f2873a9e2f146c2b280bd10be020403f8083080e1cea78ac4111a8a0da239dc853183a0f7440e873b0b493c461928859070a3bfa787c8c70b6e2b347808ae9118e146c6e48063147e169c4108c4f0ac639940848f0f15da212c78a80e30a7210ac642881d185211cc78888449e2b3c0457483d71add3c3e42f8e651042146c7878f111e27210c422871311193c4656e882100c628fc1d883b51582038c55e88590a72286c21f8a091d8a26ec56c8e518c921b7c7284f0f8a3611ac6148c851e1b214c40e4f0b9d8a2b62783c84f15c13c065668dc91e023c1c737882f1d5a383456e4f098b6e231a783c8c70a3637242b28103157215cc782c5b715a93c0e05180a10e921fec3ff879d0de63c0c5704f019e0237247064f038e9e2b62780cac51d0e2b742d38ead1ce53bfe50d8e3b06d1251e4ae89469dfb27243584efb803e02f46f14ef98cc635f2756c6dd1d593bde55c810315893bd61eb88769de71cec1ee4ef18f021dec56e866315c1321651f8a7d19093bbe3d788769ddb0cc4413881c9dd71ddc39f4ee9840e0d32773c9c9131d3b96051809d14fa020c245848d088e11ba770c82f1d1b32844314e318e322af436c89bb138e39545608d6f1c822b126cac78b15c1288e3bb8e30931b38e443148c7918e2b645688dc90146027c03185a70b7e190c4c683831db22b943ab8855143628244e38ee115d220844418a231d1a2bb45648acd0a26158c422844f1b2a2b743818abd074a0e64771cab91ce22b02770c98d1dc239fc5664ee1918e2b6403185bf1b92028c04f8643131a3b6457286e70b4e1d5c42a8a1b1412281c1c1809d105e15c455c814901be36a45604ed9910e2b245748e03873a38b4701498d9b92028c04f80630b7e190c4638ad10b4e3b64746898d15d13a3656c888714462b9456686db1d19263676c86d91b92028c04f80630b7e190c56888c715b202742d38e051d321b742968ae515ba122c442844f08ca2bb456685d70a123b6c42a8a1b141226342a9855d0ae23b7e072814115713b6e05180a10e921d3c3fc879d15c13b666e480a3013e018c2df864315a2231c2d38ed9159a3b6c511c50915b20194443888315ca1dd457687570bae215450a8a25132e288c2c088631be2123c76ec7770f022b8456e88511c5d3b6e7398ae89db3144c6e480a3013e018c2df8643118e2b642d38ed515d2221c4418ae515da158c3ab844f10aa286c50489c71b2a3a3276bc2470d9d3b562d38e72918f3724051809f00c616fc3218825118e3b1a761ccf11061231e03185bf15a23b0c6e485a7118e372442f80a3013e190c444870918f53b4e4288ae09d9b33cc5e248c78a26028c04f8643104a221c6278ac90ac6113c4634ecb8eee21924a0c3e506f1231e4638858920f0ccc76848c781ca2b9450a8a251446231c1f5894110ca0e0c3c088450dea2b72463ca15144a288c572885f14f2024c56283391d962b743c0886510c606741f685db00fa231c50089071d9a2b84768c65d1d9f214440e4ecd8f0228744f989d9143628244e3874d0ca2352439386b103c21b8c11e4ecb86720204041865b0dea2074422885106ea1f0c3674941942a28945118a1b141225041f5836d10ca08b43bb877b0f022b8456e865d1d931bd43674ec39b92028c04f80630b7e190c4128ec31d8f0f5c5764ec395a2169c7614ec58e1a31ea761cacd0bae216450a8a251446218c63d86f70e122b74760c78115c9391e051809d0db21b84723848a93e327cc4f84e039c062b0275fc5130ac53aee32d82210df21a72758c74b1d5f192c33f4e89918e01f273eccf3105d38660b5814e9ac30ff443d49b18756358455e4737936626c21ebc73707fa2b1456485a700c60f5c2df8883110a2ba4572839119e63aba706c51317b90f5e2db83d6914f1d5c42e48a58e9a21521ebc73707fa2b14564884d1b92)) (q (ReplayFast.packedGroup 6 0x29f4011499194f6008a043c087004502160428022808f011c0114045808a008a020c041004500de01b8022929f28cc01140898112008a021c043004501864a78060801f253c007491f929e247a03ec9a500f9227e4d2889e92fb26944be48bd93ca22f2450c9e5114122764f2889c92f727944bd48999402226247fca0111fd236e50088da91a7280446948b5940222d24c0ca1313bd25e6509899e92c7284c4bc49199426246247eca1311f9234650988d0929328444a449179422245a481ca111205235e50888d6924328244904961943227e24afca19133123e651288f89193289446441e5944a07924aeca25132d0b0e4ae82c282eb25740ba44c39366130a465c9b3119524be4d9899a925b26cc4c8480793fe201a490c9fb100d23e64fb880691e327f440344c39302130a214c9630851232e4b084289193257c214432f925a0cba460c92f065d0b0e49082c283cb23e40f2417591e205d203ec8cb00f922f6464807c80c3230403048bb91760182450c8bd00c1003e450800e913f227c007489d913a003a44cc899001d310e3358851188531361c48c4c9e9b21447a6492b8c9224aa4e9c01b13a5305601d8c14982700f46094c1d8a463072448c02b11213cb63248f2c9157213c4554dbb873636ea488c0a1122135263288d489f930efc67c4f458db63d12799c0471e653cfe19d8f3e9e3b207c78e4e558dbe395261ec667187923961c588e48c5f15b43174c45808e311207ac03b01e90c5604c83149877198c61d431381320c4a0e2c0970389033e01480ce86230264188420b8056082a107c02b041d0836015820c81e700ec079423f807a08fa11ec03d0479090601e824088af00fc22b4459807e1162221c02d088513e604d84f897c7213c5f14c3f8cce30fa025c027009513ee04d84fa809b009c0264445805a111260fc815183d3f1e4248c029f8b1c347af4f6f858e3dba7ddc0a11f7526f642489bc9d77208478c4df3904e3aea606c7031be511be023846e8a0b2134606431f81461412071c03101c50b6e050831e839f027c0e741d3813e074a028c04100a1075604f81d485730ae416d4c2f808e30ba086c0430219043e021810e8227010c08941118086044212ec04504b9095e0228256822b010c08a432181420c82115c0330455074604f81d084b7011412d425f808a097a12cc04504b12fc64278bf0845300cc11442278066089a112c03304493cae4298f2a9f871c3c7af4fc1901a158a6dbc36d06d208b44028db70da9224632486530caa003c1068891142223ea7dfc5711bf93ef6401832b041619fa7ddc2c506413ee619c8f429f6f070c1cd84109f6b129c2cd4fb3894e1d127d8c46d0dad3ebe74988649f5b1fdc27087fe9f57285c5134fa9894e198c3d8873c9eef129c7bb4fa78e8e1cf415587749f4b013c2454fa3894e13ba7d0c7a51bb527ce6bc862693b327cc4ec4f9f88ca120a7cecd0910653e6e02781489f330d2449aca091269275650288c59432275245ccf370f2201f44628a131172215c3aa875300c13e5e224843c9f2b1da40364f9382e62162461c8c300f93e462f7887a9f1f0bac17483669f1b0fcc2e988669f1705cc1a54f89942e281245fc061134a22fa7c3c5d71f0b14242a94f838e921a7a7c0c74d10ad3dfe5f9893e9c4f0c94076838906d6389c2ad48979be2225c4524f7d845a03941b54f7b9ea21f4a7bcc8b3112b2254007496b934a25aa7bbc5a70b353dd60308443117625a650089689ee703241a54f71900a37f24b3ca1312cd3dbe0f482289edb16a442a4f6b8b4e188a7b4cd09105d3d9e5f98a269ecb1ddc43f4a179432285c5ef46a184721954359469b8d36202c3504f638f16218a5f2cbe500f93d862e38ee09ebf207c4224f5d88ba158a7adc5f910fd356e6ad812a9eb3169c4524f57887e3a46278848493873a444e14f558a061ff27a9c7d51ea3215c7a7ccef13d93d361ee817b17fd3d2e03e88c3124525be508896e9e9319fc342864d08853d1e427873e9e8b19243c086b29e8709341bc49c79412271c3594f418dd237d279fc25307013cf623186d29e7706b40d88c4e9e73286c79bc5b310b13cd62f088669bcb199c6f248af900622bc4324c6d98da271a799c3fb185d3cc617c82b49e5f305c1a44f2d8dba20c464e86b69e5721345bc49f993f2201a794c2150d3135d60228d749e4f1eb4792c3ff10f13c8e18d87ad0ff93c8601880350a713c7e21984ac9e3b1c1c3504f1b8a36167a78cc5130a6d3c5e202860310f538161038e051ca93b7e55880909d0b06b42b54e238c92192c5c848c39422230a702cca50691281e21684ac92571ac4495867c927b201c7118552926700c401a853a8233381456e8e8515da231c4258bef017e37242d381190b6e2b945748ad50ada20bc5028a19142e229457087af07af223c43b41199c0a2b747428aed118e212c5f78ae9017e372404f809d0f4a21fc43b83e5110a2b54564856d105e28145038a0314322824512893312aa24f41fe83d7158a20a4297839115820c941a5841106d2046476f4e0595ba3a145768ad917de2ba405180a10db21b9c57287a50ffa0f5c2958e049d0b231c7828bef15d22b6405f85a70c1a15b42e68e851cf9278e50889e29d0b2ba442f86d90dce2b944458e8491bb01f407988c913ca2372787c3fd0701) (q (ReplayFast.packedGroup 6 0x44ce2268538a263142c2a9512f99de332a185c30b0ebe1f52896c6d9108944ae8388acaa03b026c80e51298dea3d7a893c145028e05fc0e851258e0235f2891c4dd063d44868828ebaa23f14544108ebb0a6644142158c9b0b3a213c27184aca21f443c2cd511d8ece1a5a88dc8d3019d4466291833d1039445e5cd864b1719445619d91138cd62072888c0f30ab9443e0d585a2a21b22f447b510b84aa1b5a884d06f15fd441e1278378995f2d946578b62a20b05e405b80e2a20713045fb510183f60d3287fca0b13921ae287ec763144943ee0e18410a1f32b0400b801b0032277a87bc56d16d543d632d8d9ea1e71134878c5130a7143be0c18148a1db208482050eb8c921b7c34049a18b6a22844d050e98032266a873c01913f143962b98d4291cb239452650e3943e1cdc31150e197a2215a86fc0a70a1a155a86ec78b1729436e081837b18ca0dfc407833b067a14cc2158044a1b3032475d40018052009c0008128a1af113434d50d582060512869cb8d0a2a43464128536a19f20945d650cd83f62fb2057c50d015e155a865c44b0a6543260c88622a18f207c34c50c58a3641ba861c9c911e134662ef8d18a183135c2a94d1d8bbe347467250bf8ec22fb284fc5d1213d42f633186d6a177192c59750b996621e0459650b7965e1dec59850b58dfa35f2859c64f0c9a2252858c78b16fd42be5c0877b16fd42b632e8698999724fc513836910ce039466550ab91f226dc33f50a986760cf44fb50a78206357a852c25308da424a851c095013209f2850c2e105d209d2210c42112c1427e6678620a13b1e045a9509b97161dec5c4509996aa1dec5ab50978c962d9284ac66b05523d1a849c01b002e0112848c727096e1cb2847c65d0ed61a7a846c65b0de61a623acc75909ee1f4a845cd5d2113081c3425087926a0d2c842c0c90a6d420e2728a06a1030b4c112507f8f3a1b3283ecb7d0f022e0283dc5c101ca313a83cc511113141de56d8aa317f141d618a827ca0e735746b286811cbe0d32838c51320df040c2b2506d8cae41ae2878960a0d308d41188bd6a0cf3a3441850659c1a31cc6be84ed035e181a831c69d0d2e0b541125061861e103a82fc10306f541761878dd6a0b708dc6e8505989ce12aa82bc02900560d32637cc6f10c541566c48fb720a722b451750518e0e1a62827c6510f1625845138862a09b196c37a86cca097145c7cb50498cb61a5a823c0cf113a2352822c6fb1081410e36c867ea0830edc421503f91a622ea81ec701107d40ee04d80970c4d40e65bd8b610b862dba568cad10036005c00c8998a06f2584513400f807e133c22c800f12e940d63248960a0672c9c2e18b24a06314242ab502fa05e0e9c1ce8b08a05f2c341d08b22a05b40b41ca83a1164140b6584838b161540ae815902d16da175c5af502d8b8e17345ae502b970a2dac2e18b78854b0a943a15029970616a45bb50278c02180c00d502589be13a42455023a00610dc2b35021961a1ba45ab501f85663d3280ec4f709ea2fe280dc9f913fe267c4fe89e5176e40666788d2ca02f03b42ad501596861d3c59f501383560592808cb850b522de2807cb8f0dd62c7a806c2f905fa07da805c2510dad40261598f950e7d401e7ca873ca00b1bf43665003808e010c2b35001838618927ffc4e908dd37463288dd09ffb2dfc2d48b729fef3fdc7fdcb9d0e9e2e3a7fcc7790e493fde5ce8ff1171d3fd6711874f0cf93fce4f2899f1fe3192c33e4fd79fae2e643a78b8a9b8f2e3c58f8b971b8e2d227f7c08b0c113fb6019803106b93fae335833510393fa604480850c113f9e3f087e70e793f9628b866910393f8e0d7810e9fc3111c2424aa1956a2a827efc1af02293f7633286cc984b30945bf4fdb8dd21bb45c64fd99fb22c2c1c78aee9fb30e941c68af29faf1d343ab8b889fab15bc3114fd396f615cc57e4fd196f616a45b74fcf95f203b459d4ab5956a2d7c2b88afa9f9b12ac3a34fcb8cd219ac0114fbd9f7616fc2994fbb8a72061c2994f6f866e146440e4e05810601fc3024c1d82120dea55ac56d0ae62bda558c9fb0ada2802556c9990b5227ea554c42d1f4d29f6414801d066e29f2552c75716552a865c18b690ade2c1254ecb29164a15b45994a99808e011436b4a958c922a4611b89610d6e153e2a7836a951b1a7c51fc1e9147d2a263768830950b2bc41db8b2095031b6c58b4a7d81b2089e1ae82d3044d29ee4108a6b8e02211252dc20706910b2e39e82cb0e8d28fe1638224946f35142074a3389561cf2512c20518ad28661928fbc94271b7c70249d38cca274a508c8531839008e53780229403295c50049ff94a627fa4feca4f13f927ee52f89fa93f329cc4fc49f794ee27da4f2ca6b13c9277e52589de9367290c4d949a594ce26924cfca63133d266e523899a9333296c4cc4091947e02424cbca3f132d264651e8990808300bc0204037946a00da4a7c025129d28260198f6e85db0bb47dd4051805e0142025c0950095013604a804c809700e4025404d80720132048ca370121006e00d8090803300640484017802e0242011caad0045280654a802293ff2a4401149fd951a008a4fdca9d004527e6558802293ef2ad401149e59552008a4efca89004526ce5408022934b2a94011499f9542008a4cdca850045266654c8022932f) (ReplayFast.packedGroup 6 0x288471d8d3d115a291c53992a5077a4b6c4d980ed06d948be3a68757245e279432e8a62a54b293c52983eb14ee213444192a49fdb4a8c5258a53149e48d41c183911fda208c5394a47a46a00c401992a3149620a41ae801500260044419883125be291c1dc92dd936615c496e52df8dd649d453152dda50a280296dd2a31496294c52792350062005400980110066208c1ae83bb1336103c11b830f14ce318453752d984060d2296bc1d906914b561a482bd081d4b4e12586d4a5a31e7c44752cf80ce00c40178513259b05049148564a5971bfc36752c985620f72963c8bb258b23fc10652c389aa1ac2932c7b924c933a66748952a5830bfc20352a5a46a019c00883e510f621e42f985f50bd24a9295fc2b107fe0f7295ec5a70c7d4aee1f58325070a28a451789351c7622b41a48dcf06cd4ae6192838507d203c41b450cd8406433269ccd3910654ade0e28410a56b06d420852b383420452958c3bf255f1c0c4225281806a00c494052ad806a00c42898534a557219c69285e2a55344bc42c52a780d2019c1f14d0b9a160d2a499c015002600444998aaca54b404c04882f907b94a8e034806706860f8a950c71507814a7e01a8031104243c28d6c067006a00c429c91ad0a2a16fa94ecbe713514a6e4188a0519de48ea94cc791118549d601a80330db21b9493a5297840e1bac94ac38b064a3cbc41843f387e60da40cd8866a5271d848449291897e2152947c3f301d20da2946c8331c021562945c035005e4942944c03500661c2c34d52878df222a2942c5131e414a0e01a80310b4e4a068d6880d0a6924ce28a8932a4ff107424e527d902621da93dc84d10fd43262e790c8a4f303c42ab527794062f9c1b552759152299a8c2c6e9230949ce418927191f2280a683c237072a341c544526f9fda292a66bc7790ca2335a936c3e524d7170443f5269915a103a933c30d081d49963dd8090a4c73404419522f806a00cc917526184120d2292fc3f11f1e219292ec2b10e7d24ce2d38932a4b70c0c207525987d60d9a92bc7491f3949563ce90b4a4a70e7467a52518a061232927c6eb040e37a66f48830a49b1eb43d58090a4971b3c17782daa4931b3436987a904ad491e326864f1125481690289c4a48b0efc4215243861e49063c08f52a47f221c6a7523d869624d490a523b8e92215a91cc2070dd20c3c8f08955081d48de0a4814503420742891c4892246123291ac81b101e3c82919c757004548c638c8844a45f1d243ab869f14c548b647c8a14a45713942d15229834a0742913c3ab10653abe1048eaea44b1dac0365223846e194c1b580ef1131488603587729dcf156477386b6a43f1c4c246521d886a1374237521b88a611545eb520787ba0b4c903521982b6168a90bc921242b286c42b52138a06122a908c42b08dd483e2848920a41b15bc2e59016a417169c42e520992c224fa903c17b07c548166b2834aa4070f7416483e2a4030b241ee51ff864a284a8fec8210a7947ee17181e1053947e641391f784421a628fac30f0dda1f628f9c399040e47828f8c647102e46ac33e51ef90a2207405c833f008d3bfe1f583251dfe215a8f6c6e90c961dec33e91eb9e8247a66ae89eca30b192c8c28eb0a3cf06f420b51e586d246f48f1c3e9118547864dd89350cfe477e4018348a3bb06940e751db87620ebc55051d98966110a8ebd1850cf9475656a8019002e27ea8e9c64f064e24828e8c405021d473e432822d128141fe331907ea39b1d8c42b51cb8c9e0c9c4b044b98eae192436d878109721ac45f989c489731d5c7a884b8a3930ec41bc51c7807e472225cc7811f56218c26a803f10ca471c0ce86db0c921d5c8bf87d31186228c4c18975097219f46048a1d10aa12ec30884f88973135420d84b908ae173427c51c997ee46fa8e3c7810db61d5c17382df1e8a270c3ea51c58c021ee443f51c3834e04328e0c6650cce27928dfc4d5033a2f528dec36905ce0daa8ddc0cb06520d2a8dcc711236f013c2444bf58ca22fd28dac6eb106146ce00c801b008546c62ed8ce4a35f1e7436751ad806200d429e51ab887e14ca8d4c5db10c5469e2eb8b60a34b02d407151a3940a20c28d0cc170695467e3738b14a33b077c106519b9c0220ca8ccc6531241465e3ab87d2a32b28544ae8580a327323c13d51918a2a16dc29b48cd8dd23ac22f1c8cd0bc53ac61038eb0a31f218c6f88781172146362f885ed2125462e6de918999c637c28c3c4f10c85461660488f0a30700e401e8a9f2303081c13c517f813602643ec517d8f1221928bdd0a3040e2b5a8bbd177013e028c6e48644a2f312ac7d35177813e028c3215175807e00ec2ac51738ef621928b8c8b1009545be3288960a2db01844c3516b944e37c28b4d05310cd459e1d0839916b145965a98e0d1695458e28990cea2c316dc8afc515219d457635888010aa5456e37d8844a20f0cec88351598ebe215a733ce6710a9455e22688250d2d45563aa8856a2a70e940e18414a2a3195411886b2a1eb1bdc87a514f9cce18928a6cbf703760c145ea4365903e1c3422683650d39452e0e180cea293195c44c5147838205cc3115145889a450e2898532981707e4605514185be09ea886d10d038944fe49a834aa27b1d743e9513b903e1c3434c51399b320d2a89bc5130a2a40aa89ac5070a71))))) (q (q (q (ReplayFast.packedGroup 6 0x11a54cc01115313a460089022988f00446234d3580223d32624c0111f292ffe0088c4880db00440364a7780222ffa539c7770e4929be1c391fe94cf175c4314a63915a105a52fc2cf0641295e3bb86d694a71d5c62b4a4f80221ddc3c08a9913491b460088045008e1b6436e89a50cc61e743684a258c92291c5128a4f14a5290e2ac84d50aad289662b8a251485294e8348bd504ea0afc5fb4a4f846a42843594a4b84c609b435b86b3025a04a4170818f2635291e1028a4383fa2fb2093c011008a010c19183251e1e27f2018c201064e0d32012c0ed024d00563bb8da48027081c69a4011948e00540098011004a4a8c525803107620ebc4fc89b30ae2280441492849267208462f406990a2198c3d9925c804b291c018802514860ebc95340338f5e21e2012c011002600540198031148e4a8c52583b113f23fb453183ad13361bac41b8a0519de34b44f28857004a299c3318a4700624a8c52583ad1fda298c03487490eae29bc3ce86fd249600cc00a8013002200c452392a314960ec44fc8fed14c60eb44cd86eb106e283439b8a53004a299c37e87f909e2140c52f81c3126618a251ec6eb106d28d60d3810e8fe7069c0b247df8bae37c2320c7df0c81024637491f280cf1b9c41b40358dfe3632017c209069d00965238031004a0eb4953402594a61a8c0188fed14c6291c00a80130022266c36f8091149e0ec41db89df004a297c94085a710b2286c8f9875700ce140c53740258022005400987f30a2a26647f68a63133600c45238a4f0762277c10383b71366141c0488a570dbe294c0198a3d146a00d401780250386170c53b8c670c6e154c07380eb089e114c8348a73135a1224487871304ea0c3c0114a778022005400987f30a2a26640488a570b86291c0188a4f076e26cc52981c31a2626b42d48622949f3fb45318015002600445274a73806a00bc2a98627089e3a423f9cfed14c6005400980110fe6293e4fc8dd3140a33bc52747f390423c82033c067006a00bc00a848d090a20f42378fff011a4baa048d2a514e6297c51c8fed14c6005400980110062291c952851b249a29dc5398a5f0bca4bb494f83b113f2374c50589c9097229bc4cd86df0d46019c1b98375021648d40e78fed14c6192400a801300224a2c28185630c86113c23087f31bbe024418082b113c929ce539930f0c1a00c4523882b0792040c967530f80623fb45318a47002a004c00883b113f2374c5028cef10b224ce306882912654a7e94f83c8a46b4c8428d923509d6158a91ac8531fda48d40348067002a004c04887a30cda2074932c35907c549369528853148e005400980111336294c3518033246a0ff42fc932110f621fc3bb924d24ca008c1c0810313664c5452f930f1fda298c4ab89f10eae3d0298aca531fda298c00a80130022220c4fc8dd30eae282c4f88f40a61f005400980111336070c6eb8411061e0f945379321249a21fa952c011002a004c4cc8a47254a0f941fe930f14ee131498a929f0026004400a8a4700623fb453189f90792374c5018c9f10ce1704838531580623fb45318a47147a28d400a8013004a00441d889f91ba628145018cef193e219c43285dd0f2e230c98a87630ec222dc956c5af10b14a9600880670d464c840b2801500264ab495289de94e74a7c53952ad8022005400980311fda298c52383b113f2374c5028cef25594a961a1929f0d4600cc91a8013254a096417a931f07b94ab642c85a725594c8652392350026022c08592daa63f3fb45318015002600444fc864913be266c9278fed14c6005400980110e9e21444f2531d82160e0298dc0e724354c66066834ea62f177c672531580663e72985c50926154c4e3c58864a6230c0c3fc530f948e0fec1fc8090a61b113c796530b8bae155a984c8ad1f6d4c1e4aa8fb6a60b0f947db530387fa376a980c82118a54bf61f78bf8a35b175c433403180624a9a31bc5090b86155a019c015002600441c1863713f200c44ef839d14a500c691a8031006620a41ae463787060054009801125fa277c31b89b3073627fa31bc821148e00c401790ed02924a0431b91aca4cb004c93292e4a5ff12e401152fda46a00c4019882306b93fb64128feca5f7166c97cc4ed0e794bde3da85fd10fd4bd60c8819310cd4bce1788320a5e30ff4977c87f0fc221ea976c10314714bae0e78642a5d30bec12c52e193861f627f6cfed14e64b8495352e78ef24b8c4ff52e585fa0962971c30f1ea54b865239235006200cc1d8835ca5bb103c93ac85724df33bc4a9494d929a0fda7f6c015002600447f6899b24de49d401a803325ba4a6c34f52df9a1220c296ec8171e414b6e12c8380a54b291c91a83790702040c1e4526fa46a0e0c1d0926ea51306740024fed802a004c0088fed13fd4a0e763869e9fdb004c008801525b6277c523839d254a3fb41d992dc9fdb00d401780331fda4a2438582990fde12327f6c0130022005496d89df250626941ce80231fda34245e252db948e48d40188033075a0d7296bc90504794a9600a801100263e743a492891fda008a943c2e7250d078e0f192d6a50f0b742075283806a00cc943522f814e2fb27f6c015002600449174db79c76344c6db4a4fa5062162523d2831fda4a8c5258a4f246a00c400a8013002200cc41491ad250a0d7452b88591436) (ReplayFast.packedGroup 6 0x1e1c06f8bd521f200c444a4f458192020403f808301be3d1487c50c9813a027c0a080c9028e1c1455e86d90146020403f808321920ebc24290f9087e3d16103935481cf039456e81191ec22b64051809d01da03ac0738ac521923d1424250c98d86117c6428def07013d1637e8ae50db210fc4318a79012628ec3c4878717aa42cc4734dbf94963a5408c8f6115b22b7429f8a790146028404e80931476122c246844f085610fc7a28833140a280c6ae8c9f1a1e154c2ad88010a1a142c072886310ce1ddc1f282eb033236fc55c9017158a32141c0824d157a1bac33e86810e9207f43fc889515ca1e1c5ea4dbf813e02740a080d318524a7c6df8ac49ec3028c04f85c10b9a18f456a4f458142027c04e808100fe020c1c189b11572051c0a480b5022a037c4cb825321f20a5c1d08abc9d2b292c56e8c158dee31ea525c53f1d2a3d147b08a03268e45749a38ad9182a292c2d390c915a94576351853f1dca1c242268ae51c161e048ae534790be14fc051809f00fe020c2b68ad514964d6a7b0c85f0a7e028c04f807f01063d842b68ad5268e4d6e56c91610c16231c31e4f618a7e20bc74ac6a31d293d162e68ad500fe020404185d715a2027c2e080a31c9716dc31e4c1595b2292c56a85cd15b2292c56a856d1ba6280c6878a0b139228146b28d5d1a7a14fc041807f0dba1924351809f013a024c0408a3b10563d8455c936126b64d8c06480df21f2392c0728147070600c49af845308aa382c21f8ee50d02081c55e83b31e8a30545624e4b94962b542b68dd31406343c5028d5d0dba192405180a10ab63b8470587770f0210fc7258ae4a6c729e404f809d0126020403f8a3b0106050429b853501ca20a421f855721f219f4340850d0a163ce43b1876104022fb29b0c09f013a141c86d85571c1603942948140a6bf343c64f8a79012628ec2a9855b0d6e4574286850b05d21e546c4889903323a229adc85f1115292e52591769ec3045c56c8dd31406343c42f853f010201fc0418ad50c123d849ad935f087e382c2998553101220a4284910519362b429afcdd3141a1cdc5018c9f140a357469e86dd0c9229e40498a3b0cfa1a041608ddd09723ce43b093170f2e4d760308bf7130e2f5497a84fb0c4d4d6e56c8dd31406327c5028d5d0dba192405180a1010201fc0418f610a6e14d4414843f21f219f43408ddd09721d24103877715ca3a8c3fc4f619ba6280c6878c9f0dba29e4049808100fe28ec04185070a32145428b90db0aae265c56880eb01ce075c8d68f6105d6486a864ca79012628ec6e98a051406283469e8cef193e1cdc79c88551bba4c5c6c487630ec21e5c8648bf8a6b3217c29f808300fe027c051863d0c1615c455c851526962b049abc82901be14da9aac68110060d329a9cbdf15c94d4604f809d010201fc0418831105e0e0c2b88ab90292037c6d490f894974d1c7378a03193e20ac98b885f11124d2c5608a0f115a28346ac8a0b139228146ae8ac90a7e29e4051809f012601fc041863d0b82182c433886307de0fb43bb878b11862b8442986a30a7e028c04e808314964d3624592110919292e36e86490d4614fc53c80a3013a024c51d80830e2e1f9c55e83a721fa4d349a78485087e1a0433e87610a2a20a429b88b70192037c55c91e70ae2292a9a7c46f086e10cc39e534d8dba19240fe82310d023cb421f8e0aa6970d0c7525349921208f29a3c6dd106220bc2b68ad522ee3b6425c8ae49e8b1b744188a0b13923d1438b8ae4a68b13ac21e48418e2a0ed44204033909200ca9a1c74b0e49153e402854ea6830df4974837a9c6b214471a533ba6760d7299fc3df07c201b299ec827066a19841ae86992677061416b806ca6731734431855309ae116299bc33f068227f299ac3ff0f6e21fa8bec2df22f94cce3818ca6a2bb316c687915ca6630eec1de8050a65f0c3c5448c970fa94cae289932aa65b19743318b3f09722d02995c8210a654ca6291852113f94c9e0c4806ca0f3143c83c532588ca31cc85a86d51fba03f433380449f3f214c2cd4c79958a1bf423285031f3e31e4992851318e638340d785ed261e1ea461e90b513fa202c05a8536a64b2b1437e85030b7a31cc706806d035e18ac2f6930f063226e263cc0210a3a10c47ee85630da61ea4008416d8b1216040ca816d18f14c8e477814ea64326ec49a91df0d014c7e281863aa6371bfc98ac24b0d9d4c3e5628019002e006c4fe52eb8cbe19844fe52cf9c1a31cc0d7810c8c2f185c42c92a78c26183c69c46179436288469e88ad1066185c20852a590ca349497a82e117a94a8e016802b0d094a7e36786cd08be094c02349e180c227843b2528b8cea477a942cbbd183236f2940c0d901c20592915c5152456326a4bdc49f12f623ba92ec0c11fc5493655c80190036005c4d9524b864a0e141b3523590360de41be81ad021d4876246921d091148960c280e2a3df1de459751b390f63f8c1c0518d861a2fe2898c41b2261436e040807f0106141c28a85530b862b42852c7cf082d0046008918ca12700448d950238022489262cc01118b1407e00891eea013004486d500780224292801c01121253fb600890089fd3004480f40878022021a7cac0111fd13d360089006810b004404240438022010a044c0110111011600880449e43004480140478022)) (q (ReplayFast.packedGroup 6 0x4e8e0728d04a74307bc1ee539f8a4220729cec78907e221929cdc75f1f394e66170840ea18313648604d199a1e327c68c53978a46058c429859ea72b1d347ce539387da1e5c432539190a21cf29c7c163132d4e360098df68187030c19f8996a717132c26c87d2a7130fac60353878952166a5e0c6f917814e164968a0d105d4e0e18784169def028c04f8ef70c794e066c68abc9def17940738acc9c3b0e4470e83a91dee2b329bfc74b1bd54df60dc8622a6f710dc2375379857e103a9b9c7cf081d4db61c0828906f53c163a5892a9d4720bc710cc190d0137268a1846e8d8b06dc20840138026198432f89970d8a372446380830cba2842009c01315d21b1471085a715ba2b643988e8799e6374a710c6a30cb60462398c8c7017e15b478246c580262ba440b880b0146028404f809d0e6218f456a936b0d8a15b42b98acd1572433c70685630aca450c83880d315b22b74227843708e604c456289971d0e07b479682991c411b160098ae926e62b6475186dd0dce2b74572936d0d893a8e0098ae90816205c40585330e624dcc56c8431087e4dac323808100fe020c340867d0eae1d3c5728ae10cc619ac4cb80b501b2159487c8ee5040e3a8a9b9c817219d4dbe3a7867ea6d7202c40b8536a013113429d413f813e02741c1813f01f63a1c5624f9384423bc638882989db316b442e4e478eae2b9263dcd6519de3e4c1a7473180262ba43988aed01ce2b342e08c7b15c23b6456a900915ca3bc46f88e470e9a28a45138a2b1a7a33bc4f8882f10aa186c3e9500998f61cc405180a10102020c8048ad90cb61c249bd936ea0133b6456a8c7b15c2202c032866f0e9e1dcc36291f100262ba43988aed01ce2b342e08817136e302464f8a0b10ce20bc41883e50ae60e0c7438ab920122b1276ccc7b15c2004c574873115da170440b880b00ca45dc29990cf087e2b643b9874f23162b9476c86c5106230648f846c580262ba405180a1013a1b6436e87f909161b1456e53479cee218a63dc66b0cd2265c40b880b00ca018c9b585368e63004c574880b00ca31ec3a4936d15ba4de49bd8ad90ee61b7433586690e62265c9b9937d268e217450d89bb23e14df640b8811101601fc04186050b4602dc29b537b81460274384868b09194de603287710cba1dd29b6c0650cc6196c3b94c7b98f64db28b6d16d09f54dde4c284faa6db205c4058532a68f020403f80830bf217bc56885a915a931ee040807f01064d1c2fc85ef15a22b549b68ae50b5210fc0098ae90c8e391c9ba8ad90d0e31ea9bac75719894db69a385ef15aa01fc04080830bf22b442d48431087e205c405936d0db21a1c56c84730dfa14dc2b380b5132e19ac570874f17a63fd29a3c431087e004c57488171016191c566844d15b24d1c572936d0db21bf438b8add157a14dc9b98ad50ada374c5028d5d0cfa1a043a7820715c22b0433580d9132d4dce4429176a68f004c5748acd086210fc40c88171016191c37387570cfa3024505882f106215c42b683830a6e2ae456a934701a645dc4cb887303e60de29b6c0a301421fe443787fe9b67028c05080651b654d661dd829698531d5c72a401397de205c40580a301420274040807f00ca020c29b80c926b22b949b68ad926e6198c3338c290e0229ec57080d909160e0c87c82290d920a4c55e86e900263ac29b9c81710162fbc299936d15b24d64572843f0c8e2b7436d93718eae322433e536d902e2fbc8675359902e202c5f7853326b2028c0508081010622049b68ad90cb61974343868b26dd4db640b880b17de14dc9b8936d18514dc6405881717de14cc218866f0e264d64440853701460284040806501064db44cb866b0ee64dbe3e387f8a6db0194031936b81b20f8a9b4d26f08214d9e44184b915d94d962cd8ad0a6c7058c2d1536193da33bc452535f9c262af2750c0a301421d243a78ea0a6b71e7c5704e4195b22b741dd83b115922af45628f41138639029acc80b10862fbc40b806500c60f8c1ab8536a6a3258449f8c069efb142481b91ac9d3f1ddc3d787d50e9a2b82525c82b0a7e0d7c9a38a4b0786027c04e807f1d3e037c19b811502813a7e0738aed0a7e20a47be88c710963a7a7bec09f013a01fc06f81410a6e030408a4e9f8d460464463865b104e3a7a525c53f06be4d1c1c1808100fe020c1dc90f9149620c45018be7140a359419280a1013e027494a834b03f203241498f7d0281292e29f835f14964d1e04f809d00fe36fa525c0e715da0e0c5258ae50dce31ec56c4a4b814602843d287f90ffa1d244428ad50ada3e72073ca4b15ba039c2b68ad5182a04649ac515d90524642880c0a1013a432612683b3052d3d86192923c9e8b0ce44288fe5103a14644cb4e95813e02741d78146913b0c9c880432f913a0cba70dc5a307aa1d126dfc149028e02d408a4459a4761fe2073ca4b15ba29e4051809d14763a5456c81191ec236fc36c87050dfa4d4455e8ae5140a280c6ae8d0f01ce156c2ab8e8d089e2004286850b0f0e121422c843f12e21a040fe889481cf292c56e8e951b7e1b649a88a031a1e327c5028d651aba1c1455e809f013a039407383830756386a073c0e515ba1bf45728705157a1b6408c8f6115b229e404f809d0126020403f8a3b0106039c55c81410192432456280f101de3d1489888630f12) (q (ReplayFast.packedGroup 6 0x2b344368ad50b9a37544318a2719de3b6a6eac61f1bfe2f0c56e86db1dfa2b925e1c6d90cde01947408bc315d23b8c56e86df157a0ed46ea8f0704513b8e5e18e4515d12f0e36c80130dd61b7455e8bc315b93a0636c80a1013a39fc57486eb0dba2af456e83ad18fd39fe36c8d2b904634aa6ffc86d15aa37fc5748e1d1406327c6ee8dff15d238745018c9f10c621b456a861f1dc637fc5748e1d140a33bc1f28339141627245018c9f1d022b349c780bf1cfe020403f80830b82171c568859f02c64e441bc806500c649929c8c22d22ee2b74129899708d6158a8bbc6490d653a064368ad5010201fc0418e8110da2b542e6856d1dc137fe77183e51bfd3a06566851b22ed39fe4368ad5010201fc041885315a239fc2e38e809bff187c19c886d15aa004c040807f010620846ff8513271e207450a8853193e45de56885c710c537fe30f8339104221b456a8013159a17344318a2719de37fc73f881c9bff0ce403f88130a2a146428b8dff132e0f740f7837907020edc0874faf8a2a2b42771c86d15aa3ebc56e864922ee2ba49c88acd0b9a21a45148a2f137638dc45686b1089e21b456e864915aa028c04e8efd15ca3b942428719087e2af4340830f040e454c7715391a2ee2ba430f8865144e33bc2898821271f004c73f8bbea3930cc48e453678a362efa7d7c61f1f5e2af4606917715d138764368e1d15a945de4368ad510ca28a469e8e1d906220bc2b68e1c9f5f21945148a271a7a33bc7018ae91db7215c3ab8ae50df63b6a73fc86d15aa020403f808310a2214c5708ad10b523bd2701c3a72369302e1f586490dbe08dc63686b28ee7081c94a461f958a302c55e83eb10da217c05180a10ee6187c3ab874f15ca380c570461f8ee6302c55e8ac507d6187c5708a2315ca39fc78dcf6710c939fe42f886d014602843bb878b0ff21fec56e86fb1115288e3bd8ef68c3f01fc040808310da2b545628f0915a21dcc6058abd071a0fac3378013109e39fc57286e90972046477b877714461cfc2548ead0c3e317468f8acd0b823c6a30fc30f144e28ac5178cef13e222b442a8efb0c3e105277bcfaf1e8139fe4368ac518162af43b983eb10be028c0508e039c061fe43fd871311151dce5628c0b157a0e341f5866f00ca1d243ba87731c063bdc5748d091cfd3bde5628c0b157a1d248bb8ef7158145de1c68207064a24ec42b4ef780fe0204041886d15aa1d247848ad1109e208c42b8a15193e3174566851b2719380e3bb879d10ca2b7451486490dbe371611b89c698730f6c40e4c0b958a19bc4368ad50026028c050808100fe01940418dc515ca380c3bb8ef715d21c543fc87490ee6302c56083bb1e0e0ccc7848ad1109e30e42918521132d3c262d48c871d39302e1f58c0b24293c1e050809d0532079c14b4ef790da2b545628dc515ca380c3bb83911cfe280c64f83eb1dbb185c68f4ead85664e3a74ec5c71a3d39fe4368ad5002620c441986dd0ada2b7485a8acc9c072b144368ad5014602747018ae9072239fc5148d3d106220cc36c86dd0ada2b742458465159939fe6938ac49c072b141f588651b8a2b9438a8ac507d628a46058ca71581302e71d893517de028404e8385064a492c701822d159a0a4c6058eba9c07028404e8385064a492c603822d15720efc14b4dc5958a37145748391177a280c64f83eb10ca39fc7018acc9cff21b462e8ad49c07004c3bb878115ba1c146be4dc58f92208442f886d1a9b1c64446883e90db028c04f8f0922ee18f42e0886d15d2220c4438ec515da2b245728ad91a9a2b147d58d1e9a9b027c78480a30c7a45dc4368ae91106020c03f8ec515b22bb44438ae509722b74722860b0a2a0274380848d088e10fc3ab8ac91042004c9b38c85157a20748f68f0690db027c78480a30c7a01fc041886d15da3bdc3058e7f1b8926c66a689b09b8b3c2404f80a30c7a21b4041807f15da3bdc3058513219e2b642e08ac91c06113c2b0846515ba3ab47968831045a280c64f8d1f1b8a219a701d1771c062b94784809f014618f4436808300fe2bb477b860b0a26433c56c8013013a12147f0848b087e12ac36c8e9d0fce1f844188a051aba19f43a7939115c1380e784809f014618f4436808300fe2bb477b860b0a26433c56c85c1013a01943e484b9177a1dd456e8a0308ca327c7f08df110c612ac76e486d813e3c24051863d0b8245dc009809d010201fc0418885274e17a45728ac915a2380c28493c9089e21b424686d9106228145018cef1aca343c2a9855d0ae2039455c81410192037c87c8bdf10ae0d3c56c874903f24f1e412869e90db45dc5648e03110a2b9404f8f09014618f42f4886d10de004c041843f089a111c9e353c9a2ee2b24701888515ca027c78480a30c7a17a4436886f0026027404184851fc210fc22693c789562b647d3928515c14f160b884109b7303246dc5367a2ee221c5728c0d076a2b747e19366a78715ec3925367a6ce2b629e0c74d25c54efe0b18c9aa77b020c28a85190a2e12ac62189969553112c55453bb8f8a3d1a9dcc8670332155a9dbc3831f394ed666c898aa7670e0c73953b1a576347a9d7c3b710894eb61de882314d54eae1c8836ca31b0c1c8c653a98ebe0c343ea53a78146027c56680bf0bde18f2905ccef2415393605180a10f4a39329d2c3e51d95) (ReplayFast.packedGroup 6 0x1b6c4178a0519de1d5c324867d252221b456a806315ba15cc36d882f140a33bc79b91cd1416272432487570cfa024c51d806112da030c358841b0885030e3ab806315ba39544368ad50ae61b6c4178a0519de0e8c79b8a3b012647345fb88b3009a01844b688b71206294c1008a0d1ab2282c4e486490cfa29e43c28783118606e4221812b083603a411e86b680cf018c56e87570db6294c0fc808100fe020c08c90f91caa2af406180671b1d04660738aed00c62b7432487570db619f421f886d15aa19bc051809d1592046455e830f10860ec45628237091a1214720844f0eee1adc43c89cd07ca22b48a941198776363a061c0a1013a1c641494067851220fa031c66f0d4604644368ad5010201fc04180c315d215cc0318ae10d86019c4d88253049a2af43758c8521f23264103864b01ce2bb405180a11d6219fc57287490f4a1bf43fc4c8581ce2bb40098829181a265c4268f6e981b145c435c4470a651b0e4368ad501862ba42b9886b01ce2bb408b8013010201fc0418ac51d3e3b4c3618a0317ce343c726836b15820c8c414884d1ede20749678515159a18dc56846c39d3e21b456a864d8ae620ca031c86d15aa030c574857310d6039c576808100fe020c3d78063105243e41d18c0d0d8610fc3268ac510662fa4726464d874621b456a857314f2024c51d806704a637541268997105e2af40528a05040e35746778c7b0d021a148e6864f0c9a42fa361c0c315d2020c040807f00c620a487c83a310da2b542b9886b01460274642883314062f9c7268ac500ce1b0c2464e4d9da632e6192836a990b028c04e8484981b028c04e845f1fc1018e0738aed0f5e212433786a30232045c009808100c6303400f80210a2e111c22f8fe50a761b3485e80e30e0a0cc412b4c0d81ce2bb43d780c315d221ac729886d15aa15cc1918c85158a3a7c7698cb906d5030e33786a30232039c5768013014602743808821091a122c22380c30f5e4ef480f85368187039c57688210e02028c04e848d088e10fc7268ae50cde1a8c08c886d15aa004c040807f01062b84503864b181a2af437493750b522b4442585150b46030c40e4c0d81ce2bb453d83831c9a2b94435808100fe020c60683bb158a43e47698bdf064a286c71d836a9ca74ef47e34e4d91023932722c86d15aa144c86d8acc9b97193c0ec867e94c70ff41bc49b187522b22435c22d10d62b14033ca6315d226c44368ad50026039c5768d3b15ca298c574857300ce28145018d5d1a1e391422f8dcb190a03947874e458026039c5768d3b15ca028c04e86d70f5e2b847298dbc9b9719bc351811901ce2bb44368ad50026020403f80650106113c232845f159a156c31b8efd0b822b44283884b0b3e166c25687750f5e3ab47a34a638026039c5768d3b15ca21b456a8c0d0e022b2455e86cf03860e9418786e90eee1ebc570874b0faa298c4fa486b8026039c576822d1a762b9433786a3023221b456a808100fe020c74f8ed310d625144a3892d141e019c5748e450e022b3436786d30ade18dc3d7844f08be3bf45689017095a141c4258dca80cf15cc033486b81ce2bb474f8013045a34ec572886d15aa028c04e886b100620141928ac11db62ba42b980671406343c77e86d70f5e2b8472992849dfb113c232855915993b6e00980e715da34ec572886d15aa028c04e8e450e022b3436786d30ade1ebc2278ae10ab21d2c4c58d5d1db62af4374867d087e123276dc0a1013a4d6274fc38f159121ae116801301ce2bb469d8ae510da2b541b483e510d607e474f8ae90ae6019c5018d0f1dfa21b456a80671406343c33786a30232028c04e8ae1250a10fc24684850e0a113c2328abd159a081c86d8ac1105214ca74fc01301ce2bb469d8ae50146028404e8701091a1b3c149843f0f5e2af45648ae1061e1ba43ab864b0cfa47a474f486b8026039c5768d3b15ca19bc351811910da2b54051809d010201fc0418edb15d239143808821159a20fc246848b0d9e15bc435886f087e111c22787af15c212b43ab864b0d0626dc687863721b64d9276dc01301ce2bb469d8ae510da2b542b980671406343c76d8ae11dfb21243d7887f0dae17042278465202e2b3276dc6e70c964dfa69dc7a51a753b4e07280ed18e62b32760c8c31ccb1e5c43282e722ed38b61d185731f3936ce23286fd20fd365649883489787007c07140e781ce2b2230fce7710c9039e073861f1b662b347328bef1786217c436801300c620842898ebb1b2a038c19883b11ade20747168add22b62232716c78b1da53656289882110be21b4009807f01060cf4084881d189e39143038add109e36526d9c53f01ce2f0c3bb861f10be38b4410866f10da004c380903d0d9e094c7a28db31119399e73386229d2b20848ad4e2d95ba3bf476040e78c3e21b456a8ae91db62b74073856d0ae62b347168ab881cf3a540738acc9e070afc20b4e9595d23b6c56e8e9515720ea45e1878115ca1ddc42f925710da028c0508ee391161fea74acedb15ba2ba430f8e2d820638b436e8e1d140a359404f809d010201fc0418141028e3a5406483b326be43e276dcae910da187c5e187771baa38745028cef10be222c42b8bdf1e062b92740c5d31bff0fbc4334dd580261b6437593809787187c6ff8bc3159a3754073c0e715d1375630f8dff1786)))) (q (q (ReplayFast.packedGroup 6 0xc3c11b827503f2113434f486d80fe1d240318ad90026367a398c06315b230344368ad50ae61cc455c4ae180c62b644138013089a01fc3a486970d3e1c2410d8ae51c163d145704e9f870a3972745c5a91cd539c619f881c9ca7144c40e4e4d8b8e16a43104e478652033a722c0cb069939060818a4a98fb31f43e94e2d86822072714c3bd1089382e3a6807e9b7317346f84c7d98fa27ba531c33914c53056257843c98030cc408183af06f92fbe184840e932f007407149118e9201fa09fc5d11a2d04660f3869c80ff018c56c807f1819027e38788251ba902062e88ce480ff01fc040808310da2b5404f8ab90ae6300448890f8813f30545f7806315b2027c10a89970a32034c09f811907662b247148ac48233018c56c8c1517de027c10a899701a6382a04fc083010201fc60090f917de018c56c80a1013a027c778806315b20e0c1d98eab158a20c41928a051aca36e204fcbef013e027403f8e0b07060ecc5648ac5023238a6041808100fe300487c832510da2b540318ad9104a215c50d8d3d210e18bc05f4e0b813e02740a44c01982a2fbc0318ad9104a08846008e0b1c3b037c1dc835c9c17018c56c886d15aa3aac55c85731ed130560318ad9104a112c60a853f017e450a60ac06315b230545f787111dc9381650d8d3d21c937561df8844982b018c60a8ad89b93213440e4bef957a2fbc0738e8b15d136d61f5924a981b3b145744bef81ce37245744aed87424b7a51dc3391da1231e0f8825681cf018c78540678a9e37f2031c08100fe020c0738aed00c62ae403388c7147622045728ac91ce243e46068a1b17de019c41080631572363e1df9230981b231c42b4bef81222af251dc083010201fc60690f9118e019c5f78063157220848768843158a28ec1c18325019248f2606c06700c6322c55c48c7918e019c0738aed1102391a525c3fd06f528ee04f809d00fe14dc08ccc0d0281019e033886d02321f24447411995d22b2408c83a714962af208ccea51b1e28ec2d38119105214da51dc06315722ba43988a3b19e620da6c7c06301be2ae2525cae50e2e292a566c2b30e7d292e52580e715da028c05087490e9e4d6c3fc4a4b95d2372451dcae900c62ae40738aed0cde1b6436e86e70dd62b745728abd220236d483f8ac508ca292c566406795d228ec36c86e700cd28ee5748d8f00c62ae43988ac914762af41d38dd48e6321b456a856d0e622b3406f88291e31325628d8c949477018c51d8ab89bab20dc4638d089b932b246848e1c9b5347cc90a4d8f8106020403f90f91b52468c67788c710ad303628c851302292b06122837894df468441849b1877226c251dc3b9013e26c606f8f9a81870fa4208406781862b92031c063118e438403348c781ce2bb43ab8ea115c90a263ab8a6e80c7019c6048a1d1416018c56e80e715da21b456a809315d222049a9411990da2b54040807f010616a47d740938ae6374a033c0e715da024c0318add0c92019c572811911022ba436e886d15aa15cc6f5874f15c22124009934b158220a45648c0d1bed04660738aed1d42410c06140939592039c576806715ca0464606886d15aa070c4d88849022e004c049808100fe28ec0418289103a0c8c19990f9040e08241cd88c71b1e169c2d885b317ee249453c908712a9363e4368ad50f3e212442e8a1f14421cdc456841107ca21fc43c85c10bf222045508622918f004c40e8323118e3266842923c990b0f949358622981b21b456a808100fe020c2898515159a381456885c3137a16a470b8ae8851326c40338ae501ce2bb408c879f1092004c04187490e7a0a245608c0d09560ccc7f24c0d802614542548c0110390a260338ae501ce2bb4750888115d221b456a85730cee20bc50788ad140a33bc1d487610ec6070c0498a3b040e3cdc14449b180ce018c56e886d15aa024c040807f1476020c410882915d243e42b986dd105e0e8c1038209140a283c67788ad1e6e26c43b08bf7124a2b240e18a798822105c16f831293630e8c4368ad5012628ec56481c310ba16c4144c411082e2fdc16f8925062504664368ad5010201fc0418ae10e9e0a2408c882110522ba471690f892230e8c7ce42898e9e018c56e886d15aa169c05f8bef0ade2ba436e8cc682332b843a7806715ca018c56e8649014602740418c0d0232030c36c82890cf91b0e237848482331d3c0338ae500c62b7432480e715da21b456a888115d215cc36e882f0cfa281408c8cd8851310fc6e484848187039c576866f014602843fe879f1221019e03388211052030c574406781ce2bb4426806315ba19243ab86db0cfa10fc529886d0f92004c051809d00ce223c144881d0d862af438c848c8d87081c714428980c62b7436d886d0eae192433e80670f92223c14480830d8610d423746c390da018c56e86db0eae294c324867d00ce1f244478289159a2b2421f81f901460274040807f01061b0c87c8e55157a1c6424346c390da2b542b780a1013a1b0c55e83bb051e08b470586b7139624b472246c390da2b542b781c3061e0e9420b89551a26382c722428997de10fc995406780c62b7436d886d15aa020403f808300ce2ba42b9882f140a33bc06188a70b522b4428a938c823321b456a808100fe020c2d385a915a214548d540c390da2b54041808100fe43e40318add0ae6) (ReplayFast.packedGroup 6 0x240e99182ff12062c944108b33105e1b6440593dd21f2269c9ec53dd901a06c49eac1ad0ac94c8e99193d516594f6e57883a916454f3e0e98146a647240c5928821166620bc36c880b1af9470e1cb8b2092072084599882f279e4f544818197166a0f943bb8b2d27b62ca44328a2719de0bfc59887a721f206c40d193232386169c281863ca7b720845998197166a0f943bb85cd10d2289c67782ff101a20244128b2b0dce470c59885a70b521e9c59390f9036206a42cf53d590424f5459953cf90422ccc41788330db24f3c9eccb2d27ab374c99153cf90422ccc40593cf1b1a40ba9e6cb3317522c827bbcb3112071b9c991419790422ccc0cb887510e6240c2f9860109be2a747bb93cd105e1b6497b87f517614f360cb890310422ccc50788ad1eee4f5459784df10e621d41f28b2307fa2c849e68ba9104a2cac3a58b3124b61fea7bbc7491eee4f360cb89030bfa2c9c3008821166617cc54e8b2917524f329ead3d51eed4f5e027828ea7ab202440581971206139443a873d0c0217f45938821166617cc54e8b2917521d244108b33279b20cc913ca05235733bc7b64903832e06c491344bf920623ea0cbc3fd032e2cc41f2882116662afc5248a8716424f345028a0b1406283c6ae8cef13922f9c45691ab165a2ec49e78b2324ce209459586490eae294c33e93d110b212fc45d88ff27a60d9c35b832b065a106c44c53d3846e08e410553cf964220845d48b32a3572c849e68a0519de46ac0cb8b3108020ffc9e790f8a7a3283c4568a0519de4f1442e53cf9016118c36686f717be2caa9e6c8211666065c5988ba9279946ae4108b33032e2cc45d491ab279b2ef499151ab85fe2cc45028cef080243e43da8f81165d065e8d5840107fe43e40cb93cd10422ccc23193caa79b208459986d910161b349e5cb2d0dba4c8a0cbc197264720945954197832e3dde1fe8b20832f202443b888516520f944108b3310162ea44188a05140633bc4af8be71eee34b4597819706ce08b456a86cf09c63f9a0cbc805032d3dde4108b33101221dc5d4883114062f9c5028cef110a2ca41f29323100a0da40728f77279334b45974f778026203c406880910163ddc3a4873f0e7a0f6415582b3094a01b44ef80d7018d4c8e596864910422ccc4048877175220c4502895f19de22145949265165e25840cbc013157e2924404880b065a3ddc3a487610ec61cfc39e82ab091e129c0368b2702ce16a42c388a10b02065c9914f77901a20247b688551eee2c9a9dec7ab10ed1ffe38b87fea74f17b42f890f8820f041c0425391835a031a9c7c013051a01429c6c1a7035a0f729c4c0f901094e06200887aa6ff10fc9ba53659ece218a9afc9f10fa94d6e25c8b30a6b3203c0d781b106f54d4e16282daa69712e4596534384aa1b3a98dc63b0c7e13f40d190f8a5ef06c440586cf0d9a13a403252d9922e0a7278fc4e31e3d4b3e2f088670332157295fc78b186949ae513926599de34b2927c2f7247348ec39f522787fe43e290dc48f0e8d47be64f895d10ce218c2c082eb09a632c28f6c48f1f4d47667eb8856a387215477a8757165e1e7459851c19a3e2cd28dfc2d7045146ae3d687ab080243e28d1c4651f8146869168854a2b70e141cc8b0aa28b004c43d8f6f10ed44062718433095543f600980172125436e32490da9cf3192473c50f5966247bc59650db8d62430e36f86db163542fe1ff887ea17b136c18f4e51887e3942843d0c31cc53506124837883a707440e9817f1a8141de009880f10160ac469a5069830a0f8a825c2010691410e1da83dd03de09627fac4031fe9402e30090038f6a21da7fac7b710f13f8617f87c09f5f11847e04f93910620247c98f909f531d2439e8fd69f27004c40688090bde159443b8fc11edf06b46174f4583f2294a793c04f052d3c2e17e80629e0f042c2b240638026018a77fc74f0eae2d943cf8b66952b1b7c54a4cd78dc6335a77ec74b23d93bc61c793889d5f1c747fa4e31871238c2529c6db14a51d463a88eae983b0cf460e47bf802605e403647bd8f7a023c3df4ee5873248e276dc7571ea5291e0158a469a0f1b946834ed3807e486a762c03d20d13ac61c28efe9d5b0e849274aa988622aa2755ca6520ed3a9632593429d430e6496c4e918ae2489a007c423001d377e3288dde9c6b205c7484e0b8dbe43f26cfc7a9263535d642792f698ef214495f4c0d807e46fa574c66720152b964148f6e95c321347934add8cd638d256cc84f1f512b563d790bc9593209487a4ac5903e31da55ec41d23b12ae632f904a946b02f48e149118cc64702436c48909ba1232398c0130032005c00d89a48d87004c00c8017003627fa2a1c543017d039e05e8a34817f004c00b801b00322a62050c1af0701020e58e824d172901fe06980c680cb004c6ba40638032400a009c06315b220940318ad900fe1bdc38880a11222004c032844d01061a7c0108224814724d474f409d876e3f1203fc07f0e92018c56c801322ad020e0318ad9014602740418825089a02fc36140a181ce1cc457480a1157a0e9c56440a181ce0e0c0318ad9014202747c9473180c62b64413870d10d9039e0738ac8817f14fc05f8063228a2b62073cae1158a039c574873100c62b64413801300fe20cc3a48a0b1a0621b436c87110e121bdc55e8ae515ba)) (q (ReplayFast.packedGroup 6 0xa6c3bb94338c9634b43a78e329b2b07e41098b25064a23e46ca542fa85a1b64289943116c6205c6a58517285e48d428c8a011036204c406844d15921a740f4821507ba2c3c0bd8a89188e2d9a6a5c51328622d8c36c85190a2e2804406881703ce091c58786eb1a9550be1f285130fe62ce4a16943116c61b6428c85171402206c40688170d9e1b4c3bb8c2f08022d2c5b588651452289c49a88c5285e07dc14d82b316ca50cc6a5cd4b16c150ce325874f0e4d50be0fc8e9f164a084c10d8b0f0dd62d823f9c513285a50c45b186d90a32145c500881704a637943678f33285a1b6428985190a2e2804a188b631bca205c12986cf09d648d441585151036204c79f942f106650cc0f483dd02f61fcaa19c5131036205c0fb900d05660a9c87e87c3035e068407f8aa10a064fbc31e54318db2144c28c85171402203440b86e50dba2c3c5b082151a9550be36c85130a32145c500881b1026203440b8f3f04a6379436787a5188a2d9c0d386e707ba2d840f48d4aa85b48d4418542b9026205c3dc887f09d21b5a91ac513246a50ac59c52358a2648d4592839d169548d61c185130a32145c500881b285a0df491a80df1696506c1d38b0ea85b091458783a7169550ae1c88b4a996321946928cb0845f0e34195822f24b150a640b8bdca84f034c29b5327a64e2c543728b86a64f1b743758b168027004c993533180264cc299dc01326754cf6009933c8023004c00850938026424a811c013204531660098c58a00f004c8034fed80263fb27f4c0131fd13d360098f4c8033004c00c40178026005a00dc0130035409e0099026988f004c6234f3380263cca69ac0131a6931260098c48988b004c6224bff80262ffa028c01300a130be0098c2e94ef004c53b54258dca08dc5f5cbeb1061508e37e87a72843118c36a541f8026018c00b801b0032011c36a541d8c921b7433e4e2b876638aa036c0130b7601b2a0dc8291036145c28c835d0426010aa0cc39d178949c69388bc4a6df192c9b7541785a608a2a0ac5130672213466485ef0212042c43f856309d643f417c941387ba50460bd8164a81f0ecc82f540d873646eaa05c65f0cc227e2873c0130036439aa04c84f0e793b7e00985fd0bfe3b7aa02c013280a180c3008016a80f22545fb83271d41501600986030c02006481389f8a80721e47858380a803004c1108827267647e29ffcba107d62d5a9fec80306d54fee28f810ca7f346b42b88cbaa67f004c99f53f791a223d29fac01300d919063ee8640a1d3004c00d90e89edf004c1be86d31ede1b3a9f9c0b502194fc617e8256a7df004c2de806ca7db21a49f5ce3922ed37a63738de8a7d3004c22686970d3a3eec16a806ca7cf1e046ee53e58042129415a53e3802601b42dc81550b3d4f7e38186ce98d71c1463553cb82120e027d7c215201935de1a0833f13bd240e00f810e8d1b1eec43f4197a49e240c5018c9f140a33bc0cb8b3507ca203440488670b8235dc3a488550b4e3ebc5979313165a1a3423684e3164a166c8d68b268d1b065c59a83e51206280c64f88651f5e2cbc9898b2d1aee1ddc5028cef10161b3434693ca9f5f240c5028cef032e2cd46bb874910aa169c5018c9f07ca219c2e0924f101a20247d78fb5164d3ebe4818197166a280c64f83e510ce170492791ad1f5e2c929eec17f039d35de0cb8b351206280c64f83e510ce17044328777249e20244058d77165e1cf425384e3164e46b47e08b249aef065c59a89031406327c1f288670b82493c9898b2d1aee2c9c8d68b2508da3f026bbc903140a33bc6bb93cb9a5a2caa6bbc197166a0f944818a03193e21943bd8b3126262cb443385c10eee493c406880910161bcc36684e31aee166a9d3c74d165d4c8e37986cea49f240c5018c9f140a33bc0cb8b3507ca20244058825165621943bb8d2d165e4c8c92790f8a647065c59a89031406327c1f288670b8220340d693a71652173499153a7835206b40cb8b351206280c64f83e510ce17044068cb3164e46b4991c565164932ce406880919654c6e37b86ce9aef39bc481c8211666202c4818d7710621b6498d8af10ae615c49ee8b29164a4e9c41282ff165635f436e8b2ca6374c6c4108b33120635dc41886d927be4c8c9e553e185e21fe29d3c80d21f24e9c9ea5323802620344058d7d2346357c17f81b126454f7e98d88211666240c6bb88310db2202c54e882516562ef48da86dd16622c245968503009e367c24690f90a6206b40d18140a637208459989031aee20c436c931b1f5e2a7427e8825165646d436e8b09165a013c231848aa69711842b1531b90422ccc4818d7710621b64276902525ee013c59686e5161135de009934b011a023c0cb840710422ccc81793dd15e20e0c59a8d77009e2a7427e882516564f7c98d8463165a12e45988717091a14c40a48145039a0ddc036831d052d4c6e0cb88210916121438b852b11124c6a9efc8251656208459988091016170427684e909ca40942428717087e3e9c598918b165d35de40681031aed4f762b9857116522c949edc5ed27b3118475f534b90422ccc9ed838310422ccc9a581ad0346051c027902ea6970e0c0cb8b3510422ccc87c806505e240bc0278f27104a0a5c5988b2b0e0a4d2a7bbc78b165d3c9e38b8f2692072084599882f12063dda991c0fd2125) (q (ReplayFast.packedGroup 6 0x53866098366a5ff4bfc4cf4743834e02f408a47418e8620443a04fed90a23fb2a6fc207073209e2a6ec6dd22ee536e64e8830a9b31c248ab5387909e14849c354d7846a1e3c3595479803251e2843c651210d37ae3ab8dea80cf262c49f8066a9ab145491594d3940e168aa68c7a10f4643f2a67c39d1d873b0c5ef54cd8a12170c2b68552a9971ebca5d54c98c02180c98754c7904e207419a8337008d521e32d8247290d53166778f80a987196c36686d70df2095aa60c6630f5e35f2a5fc5630aca11b408090fca97b257450154bb909221faa5cc82901be43c2a5bc0fd0ad552d632d86f90d9d52ce1d39060a8bb1194a2e54b19c1a31cc301860121f94c9637e9324a863196ca1854af81f60f22a56c4050bea21fa9f4c8250cb61bdc9f451eb919a1d2c8f554ab83560ce4a54c3dd05920ad2a53cb130dda2e02a41c6030c02529c12a948310320ceca4786d6a90709541c094830ac22ba2a53c33d002e09549e5543d8206348c2b48f9110ee101461751098ae650f488454a5925229e2a51c1c317be29e2a50c2490701527e20184050035038e29c8fbb01c55276124837ea9371c1422f8be0a92b0ecca4a54998c5614caa10c7b92841525e274887ea92b1014a49c0ff06fd4b2e3d292caa92312a4a04548f88d6011aa46c10b28a1520e98e838127965144a2f948300854c76202931ca9170fe400c547ba8ee51eaa44cf0b0da52f0632d8bc0a90f1be43695485a0e62812a41c46b0dad5206639810928bd51fe17887faa8fb123c2c0547b836213b417f9479802e006c4fb547789da06c417f8018a8eb1ecc3d890fca8e71e9c3d490fca8e31ff43fa82d105b551be47f88baa04f180c085840501163cfc36590270ad6147c042546d8f4a1412a35c331075a3d0aa34c46b08da005c02354678036005c00c8a00a6bf282c3a6935ea8cb0954803856a916322c40264f5b90963d6aa31c88f10f5512e2b986ed2896404a7aed0fd08060424785824f10fe010c4098f5c86430a5c14a82cd0641518619883ad1a81517e33386650085517638286d4a8b70954201868d10221b3aa2cd3ef0a6d515e413821b06b9515612a945388060de2a28c7b90f7643f2a27c1890a7551364f887daa04f409c28e856aa89734dc41b4df3972e2c7c59a8df3171d49ee1fe927aa7c717ac9f144bf8f460c6c3fc42e3904a4fa20f8c1d905c60aec25f41eb83e207ac14954498dba0e2c41a52998f264a62a23cae110f21eac87e5445849a0df2a21cebb288306149fa543f81ba4fd2917d22f0b3d4a9664d922f82b64fd2881d287081e0d2496a8263097f08fc25f820c8d570fac3558653245d0afe4aa8a1b1452103c208885710b20afc952817122054af64aa8a1b082221640da92bc9a730ea40e18d38a87b15b43f94d6b881e35ac1a4543b876e0ed40285439904250de38c9435876a21121cbc39715ea0e44579439787520e5c59b51dd8c8a477431d542f8e26336a917c385064a21945148a27145e24d471d8cef115a0d9c1b4885910ae4b541a581e302e61304917527d9b564072938c2150d3926363c5898d1ba148d637a904d0d9e44040f78746a0270c3c8a94ec1855e006272ed05d15ed352e328927097fb1eec43c47f38a2614545ae8acb1526295440988170fe628145018cef193e2ff45b58d4b07ca0f344328d2510ce1ddc2ee885710b21d2426085af0e7e2d943aa879317f1352e3f98a051406327c2898d4b16c23b045fe8b6b1416272467785190a2e28045658a551036204c40688171cba059c0bd83dd10ae216415981e90e9213045b28699211a1d5436c870b16c62fdc587878b1ba2377c9898863046a303272ec7f3140a35942898d4b16c23b0428a8b5d19de48d428c85171402206c409927d07ba059480981a7033e21642d385a916be50bc0fc81e704360e045928e5d167150be406881717fe1fc631e87f10c7d49f615393f497fb144c3f98a0317ce28146b285190a2e280440d8817267e2c9493e83e507fa0f3459c8b4b1d3e2ff4925527d8a26352c5b08ec10fe6282c4e48a0519de146428b8a010a2a2d7440d8813101a205c93e818902f606041ee885710b207a43a485a90d322d7c4428ddb0fc6191293eca01188e4fd493e821905922d9434c908d03ee0f7436c8b63045a404c3288f650d653b063f98a0519de48ec40985150a32144c28b8a010fe628146778b671d82205ca17927d856649f2a18c6f70a853b062898b670fe628146778ec1285f3e045b2542d89262fe2760c51316d614546a58b610fe6280c64f8a0519de146428b8a011036204c40b82b31d820f9477fc8650eee48e2760ca0105660f740bd8165204602342558adc9a971fcc5028cef0a26352c77f4d9585ae1dd26a5c5131b2a2dac28a8b5d1a961fcc5018c9f141627245028cef1026205c5658a9314aa34b442b885916ca1d243b187610b5e1cfc45b87770f3a21944318b63033a176c36e8ec0a4fb1cfc56e87b5095536566a587f3140a33bc28985190a2e280428a8d951dff2f7c5b34d959b2a3bfc42b4d9596ba204c40b8d2d16ca1cfc6218749095613947b6927d110a2d7a6a5c7f3140a33bc28985190a2e28041598d2d16c91fce91a85130a32145c500881b0a0e205ca1686d928622d8c3f98b391a961b3ca178b61177a46d45b38b0f0f3a2d943258d9503ee) (ReplayFast.packedGroup 6 0x569e19c83f910a610fc36c84730e36567440e86470cc62e92a3fc9b30a5651fc34385152b4556865028d5d2a3551fe4d986fd08fa12042398a5f00da14b42dd85b70a561454429843f0db2222ca3f933f2b3a568420381ad02c206c4aa095a32b4b20643359576ab47214c1e5881cab430f941fd833903a255841e48aa12b420aac7d992e906fa43f4a6884a70e8156866719518ab3b555420381ad036215a2aaac3fb2a3e17dc00c9554a84b17e4acd8c2f10ed297e52f8687136614ac28a95a094bf26cc2db85bb08020744036852d0a5614542d3843f08e6120423e82d307fa566c20083ff07ca1b6499f95a1284a567438295a31f66097c7d190fd0282297a7d1c5fd0f6a3e8a52fc3c514be0a3aacec8190c8e1b6438d8fc71749509636c86fd0e2e0f0c0a4956f154256741558fb30f3e1d04253801721f21cc4874930f13f2049ca1255a3a9fa2e92ad0c3cb1b915676ab7959d2b3f2da45a38b5916662c140768f10ab3b20bc5028d5d2a362cfc5c38b1529d22caaacdc5f92a3d5666429952905563d1c3a284a70f89565e8178e72ab2b0f642d2559396861d345a2559197362c745ca8b9f16b21d34ac7c77925c556363a282c927e9562e1ca9424ab1316e49fa5587875a5562ac2c2ff10ed560e0fb8086a8970ea4a2553c1963a2e7c9e08b58ab030ebcaac557f89da006a7d9c84f055200643358fb2aaef031c042556fa05e3f645ac55459fae215450d8a151376327c4338ff6a8ff0bfca3f4cc59dbe102e00d8019002e27944cf8ab10e9e102c7f84ba59fae53ac66c8a05105e33145d24cd99fae3362aa0c08d0352281c2d254eb971a4dd45cf5427a9fa215450d8a151376327c7fb867d2a2a21924d9c44d13654ec60939013a67e43e24d9d0132a8255fc9d895690a2a53ac1f286d9088e267c04489f7284e28044d987130e02008c25c8730936727dc04485c10a2a439c4338a291a7a20bc418857113664d5c87c839d0d85509eab48f20a0275504abf93b12ad21454aa2884f29d610fc1fe887310ea17e42fe85e9261e1b0c5e7847300ca11f456a8731133e19248ea83e50db2509c4fc87130e32008c4cd8757051219f487c89c126ae22b48095427933e0f94ab753b1aafe1704aa085152a8a213ca7583e5087e023c1ff83f92a5201a4abb8647101611cc23e9427267e14dc9f980d718ca18248ee93b10e261c64a828867144e33bc42b950f0eae4cb45a88b2b25762c52a87cb4516362d5c95d8b30aa0b54145d053b18db2222438b950f17462ccc58e8b5927622d1aa87d5351406327c4338b6b160e15c4a87557faa8a213cabec3cf1935404e80989b2aaf70e4441855798e261c043e2557785fe2f3c04355758a365552ab9c84f0a463ed400b557183520214291859eaadf006c8ea80170db22ac4751882f140a283c6ae88ad0cfa1d5c01187fb0e2e0c0c4cd820721f24d5c4d991530d8555b65c68ba32a7b54f45ca4e399c724c4aab5c853277e556c2cd5569802e13949b1c8530a464d8a9b3c85326cd440e0f19102aaaf2e8caab8830a16f42dc59a556797022df45bf8b3d2a9e2c4aab2c74d16c900060008a40aac72e743a68ba09adb35b4a95556182820dcc0a4555f96aa4c4c5a9555d956220baaadca07085a0222aacc33106b93dde7bb8b2caaaf2d241c58b34aaab17dc00d80171e41119e2b28ebf21fa04242338046aa830234aa05553817a043a7cacf211f29554600b8022aa9f08dc5fa554d975e2d1c1c28b58975f2ea45d7554b90722072aa4c5fd0b36551e2908523011154f625c8b9ea9d753acaa0801910a654f4aa2553b8cc21a54a9d554590a60f3ca6a55439ece219aaa0c1b10352326c2ce884f140d54fe1878b50aa4b2044a92553d8cd654a2a9dc33f05f654e615681f6aa6f0ffc2008018aa6b0e5c4185517971e545ca965533971a2c745cd8efd9dfa2d62a98cb15170e2e2459f93131c72416aa97cb0f1c062d2aa96cb1f1c062d6aa95c86710ca540c3c09506aa530bfc17b873eaa4f40b441845a1836206a42cec59d10261682a92c81503ed548e20284030031085e10b93f4a23f447c75f55218ca21acaa8fc51b0ac554762398562a9d7214ca75551ba9fa544e3408eaf165e081c58c551197462c7c5ce8b8f166a1d3c7564ce399c640bca898a05140634f46ae8c9f10ca5444a8a802b1d5e2b7c55382bf16a9338e5cd8b8d172a4c4c6718eaeaa332e8c87b882f2a2f30647fb5511a9fa5444a8a8ea321bb43745cd551597121e2c5c35513a05e20daa87d50f166954464328a29137634f4340882f171954365ca8b172a1a2e1aa87cba3163e2e3ca86c2071d453b8e16d8ee2aa1708dc4c65509aa065414a8384b929e353c45b0550796fa17345b15505963e2e3c5cb8b3505122d22a81cba116ce17345c055018cce2072a7fcba1172626345cc54fd9c462e243288b86a9e72e845b38b810b9a53caa7dcb690b9a2e0aa7ccb9916362e2c5cf8b3129ef192c75654f5974a2e3287bcb8521ee2e8aa79cba117322e2c325886719c619f2a78c5cd16f553be5bd8b7f250a2e0a6decb6916c22d9c6de8b64a9db404c45689c0a9d70f3c91554e9864a5092a73cfd717e553965998b2116622cbc5958ba92509293e3f990ce9223293c3c0877b12222692a71c38307160df498753dd8b6e140c8c893dd0c79)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x33bc4e48c9f2b76239c43296112a4258565a183eb16a956ee5758a7515662e5c5ce96152a4156be8179066ab5727dc3c59066a317010c022838307160dfc4fe508b90a60f648c58ad900d21bf4845833f056600640b083dca1171c148c594ef0dee01a43318515267e10fc36c908b0b82214cad5834102c655a440e81af0a6256eaad5c9f913be008c4fb899b122254ce1d09066a117214c9df89f913be008c4cd899f0742422c54454ef87b211ccad7518b8dfa462a3b9cb9b17122cbc58c87731685462e37b851510a64cfc1ec94d502c2058cb12918b0e0a53baa8bc4e909da1b5aa77c667067e214ca6a815b02c6058421f86d9090211f49fa82d31fae545c44495db04a6094440e83c329de14c4a7c8115028a477455095ab2a65462e21f956b0b82462ab12c43f0db2568c2fe84732c4a199c00c87bb2b8558962f485f9010e2f2ab11c33f2c43199ca9c961f84a200628c5c9f9133e008c4f2918b13ed58761928b45119a2c2a719c74d1c663e02b0dc85310f6376c2fe900d0f8158664fc89df008a010c043899f0112021401189e529c64a12845c757211628128a4d1491d115856b0a96179f022e82b0ac77b10c20afc5ab5613a7fe2d12b08cb5307d62d02b07c8c50e4d4e0e5cc8b5527062c62b06c2b307b954c659f8b5107d654c2b05cb510e9e2d52b04c77720cd37666ec8eaeac032e3458a8b512a2a5802b03c019049e54e2aaec9f90086021c04480852bf63254aae560597362d547018b18aa2f545c5d156039f022e4aa9cd539003158061d39066abff214c56e80892bfb5024adf87c49fdf023c7f755fb810e022404292feabf31e0460555f784aa0de2afad5c1268157ce74788a4abe31e0435c55ef9c7a0dbaaf6cb091c7e2c82af5c3310762556440e81ed044d57a61878edaabcf03fc87e55e586f204c41c055e382e2105aaf0c06321fa0dfaaefc74d0fa9577605e8042a74f4e9c5984cc38a36330aaedc2c903ed5766a7d8ba2a5f7213c97d55d7911218ea97dc4a725f557567609582a5f3213c25392f8aba72cd41ce8b5aa13b42745ab55d1909e129c2f3859aab073d1c78595830f89573e425859f0b4617f450355cd96a64e0c58b55cba0ae2922ae4c0ed15f5571e81d8ad2ab8b51bc105553faa7e2c52ae1c0bf15d22a62ae0c0b5008556fe39e82f90e8956f61c583a315e556ee29b880f018d4bfe00b873100324bfca3c555d802e0064adb8c192ab956e659f8b2b07160d2aadbc0170e6200644cf80230eae5072adac21103ed56ce0e88140ab63022c3e255afa996198c56c80330bfe21bc56a8f4705ea02fa9eed3dd2b5b09241bc83810766554aad5cfd72b4f40b47ce55a390fe55dc2cd559d967e12e45a2557f89722d5aa72d54d29c955de2738a069dfb2e3477e8b1caac3159c05a8f20aaaf19ac7608f46aaab19ac1548744a8ff213c045953d193606bc2f580c728fe3b8aa9ec15502be51fc9fa54af87020de4a578042aa0b306487554ed8ace2074084866b008551fe84a8084a84f206c1c08379075e49722a7cc5b17ce153c35b53dd802e424c0318380a5672ea4aa68b2094fb052453e92b302893ece5c78b9d1fee2f4477a4f9f88fa18ea662cb3f168640547f84695a6ae3e7c34a93dc979717f42ff8cc4936717a444285b70c751a560468a0687b31a54290843107b21a4cad148e791ce1e043bd8b9091cf2e4c3c58b9887b3214c34a83d90a42550421688e71366169c21f86d90e261c04a3f94268d2b239c34a953d1366239c38985a707ca10fc36c84730a2a16dc2dd852d00da120423e87190e020aac7d995990cd62f2c253858d1d7e4cfca7683fb07f251e4398801725fd53b6a828e772a552f2e429874105fe55e42768bcb01113ece1f283ff08023e8c0e88fb30e62005c8ea90fd0d8643a4011899f02821d5c324867d29da4932a9ec8e72a7a1a563438695227554f64d988e70e26169c21f86d90a2a14ac3808fd7284e54f4247885d2a8b53f450d8a1d1376276433e8b8917163fe45c354279fae0f94a13553d90a60f2c40e866d2a6e17f452f547f8a42214ca3f8a5e91cf111c47343d9886210b429088530e8a54a45e783d90b4a06c4abf54eb971a2e6c32594eaa8ff0ffc2fe801a9adb0aac3a24a5f879e1692473c9b30a2a14ac52f88e69a7301fc0204a5f8d0e568a473c9b314be51fc38b852d087e1b6423984810e0a16dc03685bb0a2a214c2d383e51a724cfc6b695990cd6191c40c954511ce101c0d681612aed239e1f285a71ada022c17f82a5010e07442c980c702263e6c1c188e72aae20c4a9e48e7940a280c6ae8c9f2a562e3c4738ba0aa8b01b428a88532b3a0bfc152858d1d7d35b67eb94269a7316dc2dd851507ca0fec1fc955503a255845508d391ada54f6a9e8b8c9a732a845c28ba316b634e4583553b96ca17345bf54ef9c1a31cc2fb90fca8ff51fc52f89b30b6e14ac28a88530b4e569ca77868729e654ec1e58ed0aa77214ca9d84072a8306c4aa0553b811e022ca9d86091422021aa79c81d06820cfc79054ef936614ac52f85a70b6e51fcad3933f0a2a214c1f2843f0db211cc38d95ab29de198c0348407103a0d0419f8084a9df54647eb94e52a8a2e94a79954d29de173484bd09716c156ae28a83e51c1a56742e080692a89569e28a88530672569cad4c6871039) (ReplayFast.packedGroup 6 0x1b6499f83d10f7a4afc7d98cd908fa111c38c81630b26058451395fb09de4acc15392ff2a12093c9b843d180da566c1e855ab8e1a2e92ad4c71317492f3e3cf8bcea05b102c8734ba5974a1a4c2c583d9205a212c2db9462a05b0f645d2884b0b164bba5d2c6930b6e14542c585a707b210fc36c902d089a11cc22383d129fa158c5d243d190a601b41e888190cd648040b195fa87a3214c6b68593094e55741e89200a05b14542c5951d205956863a78b50aab7011c0218568a05b214c2238693089a16dc2d383d9087e1b6499f8717205a3eccb1495d72b9e5684a7852bf8b4a557490083412ab540b603682ab13f62064335920102c64afa4fdc8530b6e01b43a285932aba48041a0902d140227ec2e689f6a9ff2c6c5c98b45046e53fa2c5c58b0e0256a4ad5869300da162c1ec85910b1e480419983392aba0d0422387191aee27f4adfc99b0046267c14489a4ab770aac3a055ab8e1a162aad4c7130b15566e1558bf0aaf30cc440e458b888e162aaa2d1f314353e5615580128b171a4c1ec95450b22163c2c5843f0db201b42db955d24020d042268f94aabb0cfc15383dc9f2b3c840438bcb1f29551634983d90b1a163caa288192a321d12aa2c5910b1e0f74a8cc2ab00d9541627687c2a9df179c2f5801aa9cb53945c55089a1123fc459754e59f022e229b8c2cf060142267f8908916314bee4278738a5cf219c4d98df12c25462e5a383eb16b13fde5a88d1f167d386e12483008d27111c3494c39863a4fd260fc4df09da1fea4d9cb551a3e2d0a39cc521221e4becadf801a8d271ce428a8853087e1b6461c89b30b36307c24787010e261a4c7eb954523b126ce42985151872420c2d183d507a6056c88793630e724cfc1ec8e1b0e0226cc2fe80191fe61a4c7fb880b03e63fcca7e8fd7087e1b6438c853727ea489416795e506021ddc8ec8a1b137638dc33e908baa1a331471f8b149fef214c34987012a96586c169871904553fce4408ae09367214c28a87391872420c2d183d30e02170421f86d913663fdc349c6932b51386e8419363087e1b644f287130046386c8ec874d17a23fca70dc9e500461d3436c86f50e1e2694973899a98731ce428a885307b230e49df859b0b3e48bc60f816107aa0b4c70d887b10fe1cd4aa54e1b8e26129c70d866b2c42575270dc713094e021cabc8f470d0e462a61cc3d928fe26cc39c843f0db230e4a7790d3134a008c386899f0c924dc261cc3d928fe145461c908b26c6386c8c5c6632bf5422e1ec947f0e72145442984e51de6208438083d1103930e61ec947f0e72145434986870dea4bec1e88ed0975f30e43a249b38e261ce64d9908b0a2a214c99f83d9087e1b645d7844d28fe1ce423994e51de64d8c88789f913be021c4d280230112462ca8254e5887e51fc9dd85e921a6557239cc71707b226cc5d7947f089a422c28a933f0db211f439c547f90a62b742cb95108e731ce440c8ef326c627e44ef80450086266c4cf8381040e4a544fe4ef39032214c2cb8ef28e7310fc39c90d3257d1ce670d85970b82214c81683dd05560ac439c93f5030a4afca3f9568a777214c70d85972a224bec2e083d107ba0aac15893f5030a4eeca729568a77727e44ef89a5004627dc8c5878120cd0f461a083d1010e4eea816c34106720f444fc89f7205a58247a34e1b90a6386aa88c33f2c1953960d780c6a1a717fc1a0816318ee55a25d7c9b321161454429933f07b210fc2cd859f245e129c869847329ca1c5c155816110a64efc60f82d3175e560c33595fa975f058442993352b360064873873121f24f740118baf2a0b56dc60c8bc4a9cb434c99f89b310a61454917859f02c2166c253908b07b210fc36c8853277e307c16992bf0cd63fa48068018a57f27e44ef899f134a266cae782072a09434e4d985150d26307c7684ce3962e1e2c58c49b3a1a61c5c4d9844d267e338c84586d929fa54442e0843f2c02575c6ec8b9a99c7434c84589b32b560cfc22694fd0a2a214c99f83d9087e1b642cd859f2b7611f438b848f2aee05840ad82d3059e54443fd888b0c7a073ca7292bf2b9e575c8628ce3045a576c4059518abaf573c5028d5d29fa544cb0052bf97362e3495f8b94ab9f40bc4184ce3a9fa54445028a0b1aba2724671950d1ba21adc2a28b64aa1b546c5c34ce3a9fa544467188610d6654345965519903a14dc0f995e4a9cb54c46ec8772a1a7145499f908b089a56ac4d990d30db2170421f8ff7a3b2286c50a89bb193e3fdc959c8e710c5434e23e833f10a656ec15382cf2bae55b438d8211090210fc36c951d2a32239c869880b2b6a08b412292b329ca419a869c81d03e60a3c1c19626936758ac38b962b0a2a56ac226908b267e0f6436c848108e611f4acd962d1366573c0ad8161067e214c21f8bcb0f5a0ab40e883e306320c0411681f3049e20743a187730a6205046ec90d32ade2cac59f8b6115fa549c0768a0317ce32e2b16c51510a60f64ad1562b8a2a56ac226908b07b21b6438d84812b9e0584b1285fd0032090c0ad843f27ea084418b828f0706589cb14cb9b1bb22e32b13cfd725bd589642995a2ab57422c28a933f07b21b64ab585c121064d8c4fc89df134a27948c595ab0a2a1134ab5908326c6021c21f86d90bf217a45e555bb90a648ba959d2b3106228145058a031a7a)) (q (ReplayFast.packedGroup 6 0x25c44a08ac284cb1e2c431898d145209944dd936e977320a45dc4971872a0e9c3c594fd0af249944e28a05144e377c41793132c7226dc61884d50a8a4a241728c272122108c22b849d12c625c2944c4d5007e4a22b1ccdd104ca4dba4a0c33124ca25022a5d0191061109626a854b084a115ab1bc0970132105c56356358b2a2c543c5960129fa1b64b1a83a716a158d641485151062419c50585c11392586ca7886958b6e1a542995633a5ea1042b18c19f02ee073ab17d1fb0e5958b64b68442ac5716dc98f4c0d9062280c64f8a0b1392419c3588865181a106c4b38442ac37419cb0d86b0ac431e2c4e28a271bbe218cb0dc44f0b82547a4a0c9c5140a289c6e88831262608b41c18940ac33081c9b756018db21654ae78a051aca33bc6ae902f29fa1454b008b89165e2c6442c9513040e169c21f960d869e032429a56018db21654ae78a0b1392281467795fd0f16377cad7844f0b82547c42985c10a2a57fca7893c7918a33bc77a93c7186d57fe28a8cbd0a0616dc98f87f10fce067c0bb83d9039e121409b8534abfb34b45c3459590a616528e7c78b102a286c50a8e37193e473ca9055d58212117402355bf93b228aaaccc0fb0085560e32986b0977314545dc5569a71613544f78e371bbd502e2d38ec683371454070940a8327066c0c95141846a45020c9c193025554a628a85b726ad490e34783d08b2b1b642ca87490e124cfc3889529172a2e7c5d18b1d24862d62aa4c86710c6584c3c09610a41720c49058a04aa770b5c3b85529a05e4b7a8c5d18b1745522e0368c9aa1cf10041fe83ff002e439a9b1c4ad26c54eee0ad83e2a1cf0f941ff840121cd128e2519548a1cf4c3c39890e721d21afc87c53459c76492a994c5fd27794be61fd948a9f67327c68a9507262654ea500c33f07ba0c042ccc161003116561ec86d90e123ecc32e9329140216649a289f70a46566497c85952a5206c4a3c53458a424d12500ca0125f24eec2cad33f0b294eeea9481b12bad4ca632e833f15ba0accac184a71e8e08649fa87c502b654a4a884a019402148429189f894034d14acc89f88b334cfc7d9865d0e121b642cc92f92bfa163425485952a5206c439895690032008c3c087112a65165697c95fd095216542c693ba8b3328047d9865d0e121b6441893290a42148caff84a70b325804aea53298e121b644188fb30cba0f649a29599265256fcaeac9df07421c444cd53298cba57fc253869f101e560c4ef8085010e010c02294e294033ecc32e870907b2280c64f8a012baa148429195ff094e16649949601856654447a395290f894ca629085232bfe129c40d81f90db2277c0438043134a008c3e287811e8e219451f83e526da4a5499455d587b21c247d98a010cba5664b0095bf84325752accc34102c658249df85a52b3254a425393f52b7e005ab00c3d9268a022404387c51e8e0aacaea4a018cba280434f5345895210f4a0484eb2bf928064079583101a280c64f93451401560e56e82b303ee129c7a382fd0f894d165028cef1aa64efa500ca01094e02249a29408940357f42548047010a021c02189a50046560c2b58781055628049178ddd2b1247527d9cfb30e122e8ca848b9d1742531436c8a0510620e843888b1e990f321c4324fb3a67e3ecaa05c06d0a753ece3888fb2a78f169c247859a9f671c2447386d91f664f1c32388190cc2502c0b1960907ba48042e0829b056a4acc17a8a291a7a58045cf8e3317355806833952707060de2a05d601281558260b19335277d5806330865f1032191c3498023134a01144cd83811a0e4baaac8cf8117354f1e36c8709278e3ece7d99590a78f4f1c1698225067e28fc1ee817b27e92f6e5ed8088a78f0f649e34fb387ca3ecaaf0c80d101e167c9008012aa67170400c801721f254cc4cd55bf835a56faaebc01721cd5756009922eab7f061c063533786724cdaad5c7a305623d1aad4d20127e9566e3d19076aabf129c3d09408aaa716dc2995509a67e2cd2a75c69f29d307e41a75335a40201b295fc8c312460c52118c2d300d907960fd832704620792251c4a30111422e251801a9f6740bcae78a031a7a327c7d9502d9a323aaa7d9d55f1f464c4c56d8aa314ca0afa7d1cadf154e29a415f4d0184464fd25d2c2d307c527ee4ef89fd134a27e44cd86bf872a53a2349c65f0cc2010a2c5cb951bbe2e6a1ecc3d10e020f641e8858b13f6532c425887f2aee1ee435f868d0d262e9421f86d9142216dc75f85150b4a05848164cd98a42006c0b085a493f7214c349847307a2162c1ec86d90a2a01b42b1933f19b210b42c99201257e1c1440c89fa99b314541e8858b0d262e94295806d267e169c21f85a502c6336468088190862198c33396189a031b645df8d6d1fae53ac3828d012a4d336637e83d0975f4aec62e49fb855627ea5d2c6f707a113be5878b6316ca2ce411b952087a32e942c586932b5611cc75f83d110960f6443f877710f620f497785b700da14b42dd852b0a2a169c21f86d9267e120423e84470e3213bc2c9816103a205245d795531fae0f4c1bd94fd10ba286c4dd8e372a36422a5d7c16102c6212c99a8fa3175e5554af090e90e6243e47e5899f051227f2277d55d240235dc19c83412b7e4cda1e8c853174a162c34995ab08e63afc2db95a900da14542d383d9087e) (ReplayFast.packedGroup 6 0x169c2c685b92b125294a7743d185ae0f429c8c2650b2a2e3ca688a1b1a5a2e744278ded0ed21fc46a993bf19364e444fb54fb867e576aa68c59504ca2e3ca688ba2a9df2e3c5d18ffb10aa286ca68cd3d0e2e54b2652c681194a3a7a8eac01b23a9529662487a3054938b67128e2ca923026c04b8628a8ff05c453c4ac186762b0290cd5330a2a213ca4889f90ed23124254806d24314e460b0858aa5b748ec39e475190b20fbc4d0807d02e25292132c71704c91a5634a8750a54b0c94665497192e216922c5c66b2abe162a771c66909520b2a6f6c84f2549307e1f283dc95db0d04b049391002d1fc642786690952557cad58cd88b1719acad5801884cb09942ca8b8d0b1609943f88749163a16545c68b950ed23124a778c1f166525064c28aec8fe309942ca8b8d0fe2162e28a86d9128217045cd8b950f16214c9e389c52c42162ca7d844f2bfd25065ca8b9b0f16250260fd0e11ca91fc62ca8265267e2c745c68b33040e459c6f683390fe25344a8f8fef183e18240d881af28fe4b6a60fc88b094e1e8427f8c1f0e820b14771551f86721454427951f1c8e52443d087a32bae554e0b0920129155246a9989f90cd25242a8fc84f07f60fe4aeb84a70f4256543a054d18a2a53442fd85f72bae1e8c15895ab07f23bcc3a047f18a2a0f642db87f11c9257442f5880b2b56575aa68c56502165344a8f55338cd60cfc7f4535da5ea1892723c3412c1137b65ac8ae7155e29c45a3918b1d3e24d415f4c0d80c22fdc4c38c0c984f1e5422a86b0981b2f5427d8dec97a30fec1fc95d695db2f5427d81bb0c4925c656e816313f11fa6705869597a24732132c5950db2099434a8b150fd21d243b48c4929de2bb459547e98b2a1a5458a8b87153e2b5c132871d0f921b646068b7b267e2cac1d08831140a280c5078cef1aca327c4568f370fd2419c67288670f2e2d441f78bd510ae216446889810b621d9410183091d420d3c6eb8e468fd3165436c8695162a4cfc59583a11062283c4568a0519de34f41328c0d16f62a7c56b8a6116a20afc42b885907da184c2d88f032c011a5613287c90db225c461387490ed21f9c3f48c4900da4d74a778695162e2cb46d48b528d2b1654a7786d90c921a54ae78c19186153be03685151052038429b535d83021912613c5150db20f646138b17267e2cb410383a1106228146778d6520eb354cb064c278db21654132897107b230343e48694916b15cc55b46958d2a29145418abb16262c3469c8aef1772573c81795af140a34f43ca8797057e33bc94483ef239a554a34ac649267e573c81795af140a282c5018a0d0f2a1e5c6ae8cef1a06272464f873719221a548498c27169e2c8c1038f37252647349ae88bf117615cc49488b5009641d2613c86707de2f5446189831aca33bc6ae92891c162fdc6138b2910b25026103934f82e60d3a69cc0930752385c2b98a051406283483385b30b6233bc64f87370f2a1e5c8e6935c981b0f6428a86d90a0616dc3f88e492ba214d42f285eb1016203c4148c0d0eee1e8ca779532981b1454427934f2aae502424284a90b2e01440978d3892e3099460686d9162e25c45028cef16a647341d38d5d1a7a17043f88b7d14ca2a8c56d82bf07da5804949933f1659303613285c1109e30343b492a580da4a92606c3d904ca17043f886d9181a2c4c55d8a83148a586c04995cf17722bbab0dca051416280c67792891392327c8e68e652c01303613285c10fe21b646068e0310620e541d5961a981b1b6450589c9046a19248498a051aba324467782650b821fc46068b4f158e382c9449600ac83025c04c8414981b282c68185950db2303499f8694981b0e9c36c8a0b139208d43249093140a35746488cef1a7a09942e087f1057e218499f8e0b25123034b0090eb040e2ca23f8c515109e16dc65e931f0fe257449c387e70fc205dc0cf83d92bfe073caab853501a6011ab1fc01721d158f626486b0ac770b3c16d5639930613eab1ad33f16454286850886505be0b9c13a4971906225c41d08b2cac3717045a78b3715ea17348628b4aaa3f146ca8f856508c2117408495572ab558062e885d32aa72f5479b8bf6846b08d43cb9176aa3b0aac9fa53c58132025c20b5291941e22b45028cef278a2162944ccef1aba1d84948941ca12700fc01e86b68d2b2afc1d0917a84cb16543e494fd2c0209945c48b190d2a58145018c9f1722218c3cb8ce5105229a45538adf140a283469e8d5d19de1cdc7058c3117722c047248b7f0ae63ce49ae90918b621d8442a4e498a2a554a618c6d9087e39241e84c2797ee13ec2d981c10c491a561328b910b2a2e24b0094fd2c0a280c64f85c116321a545bf85cd16ca309c1ca83ab168641c45804c278b821a545bf85cd16ca282c4e48c2710ca1ddc61846959052145434a4c319052145458c86d918622d0ca8f951d26961594227845d0a6604240858f2d008601b4849822d06320a9c1fc8a0190a62802618ca0317ce282c4e482370d6e0db422780e50ad1309e2e086d910c21ac4227961b16ca17345bf88532bfd09962ca8265162e2e1c9328a051c062d4a4b8c5c110620e541d58b4115fe4314a9495068a97134493f4265ac02165436c878b2c6a09942a58941a4d6218a2a5c5c1203220bc93289c51bbe113c2a2951f161d09962a5839504ca))) (q (q (ReplayFast.packedGroup 6 0xbec12f564b97161e045c755b1811a56c2b24c2d70d3d591e02380890b29591647387791739554600c955098f7005c63d4a7d81be0ef453e56439c7a0db2b10c1e700893fae1d888231fd60cc4af5881d268219a4ae0561b803e0432b06cf7716695826a8a8b8e9db70c1c3c28edaabff139c256558796ca301c580557d96fe070c580555f8442561aa52cb630ef22d9aa23cb2b0c922cb29eac08d01161f02847c1cd0c793fe63288ff8858f20942dd806d2046423c1638f46a77f3a3c8bb5329834606b40a35233802e0064919899e83371c240cd52f1909610047238084a4331db4623815b291527ee32e955e833727ec049819b1dbe486499f8b59171a2e6c3a786d91666215c50d91f30e2e2c7290cd2190fce2b8290cc2b10f5a0ffcad593bf0e8125c676f87ad07fe212c90c90d306822ad20cdc09310964bbc4fd809310960ffc20095d703364ca2132c4a704c91fc699f8b3283371f9c1ec809313f60ffc20095d710964bc45a38b8d172a4f545b487f1064a066c59947f190960ffc20095d70fce14543f88b9b098a0f94978957d0e9e19242d38ef52342286c510850b126a38ec456933f12e14f5628a934a92e32d645a38ae714e22cccaa68f11249610441a580a7031e304a3f8c4a70fe225c299ac33907fa511ca0149fba67e27ea898c0f11da531ee00c801b133d2a463bb927a93f7024c89885e90db227ec0498a910e2e4f54ae78a051406343c89885c118f633bcb048a6115ae2dec42c85b10b66215c3aa88bb12d211145708bcaa2631b6438b8093109627ecaff87ab21ce4bba548d33f15212ad62c893349523024cb0688730bf217043f383d9110a27eca7e87c90db22ad45028a0b1406283469e8cef1aca27245f38d0f0e6e1c5c8178c7b22622a44b048c7aa26340bc28a85f90b820ce46968a6115ae2a7c5c38b1516a22dec5b08b2b10ae216479c87550ea6169c45d94a515fa14d406495e5113a0d2c11683290d6e114c44c4c7ba05e3574a7e8b8917222cbc56f8a6916aa2dfc58c8b652a26382c6d482070ada44c43b08c7aac1b4cfc38b80930fc227ec36c95ffa4f61dccae78a0317ce282c4e48a05205e53f4aff960915232e1c58a8b6116562cfc1928a90ac134064ae755ff8a2a3d6c9a590e686c71adc1b188f8abb7576c5b25425880621e29eac515109617e497794250bf24f5255ac6d9105e2ad438b8bb92b9d576e5aa8b7f16022d0c0e18024a1d302d408749fb93f631240ad80930f3e1da43a4933f10961b6428a85bb1bda2f8c2d185ff21a612a4ad786c321f200644cf87171b5243a2ad7c3ff2a66021a4fdc7170a2a4cfc049884b0db2573c81789fb140a01b49178d6521a61ce42ff858b13be267cad7899a8e7319a42548738ab5f049c52d49fb81261e7c84a82ab17e23d1c3a084a7277e0f941ff83fd0802005c4fd53bf90963bcc977419ba77e20a4035819aab2b03f402152bd81ba4af2aabc9c913e21e148bb82dd0fa9547e6989312a9df2ca42b98af0a99f0bd40f7825ea5fb058c04452bd8a2a14da8eecb53073a2cb22cac31f090909961658dec8127024c1328ba10b2a2e3c3ab8b972ada2d6c99f8b351a125062884c2d700d943565be856d16c50f4628a935717720f440364f9f89722e0269cc38b1b5d11de15981f6812709942ca956d0e361b6423b809317162e1c5a887811a72218c8338a2907060ea41c8839d1a7a2bf459f8b2b105e037c02790d529e934e63c08b7b153e2b5c53094f11a7220bc41894192af63f4c1c18b2b18622cfa69cca051416280c67789f1193e4ea443283ed2c021d463ae85b110a9024e36c809317262d4c5be87511a7220bc418957b0ae615b41c1839d16822bfc5b18c31165934e63ab8a05140633bc64f91cd10aa218c09f88670b6216cc3c483ef1d551d465be8a6515462b6c2e095070ea220bcabd910916811d463ab8a05141633bc4f891cd10aa18442d887d30f125802049c6d909722b8c5368aab16ae2e040498b31073a20c45028a0b140634f4b0d8cef2512272464f82bf19ca473479b8e6525f9024e25c86d90ea220bc41880932af615b41c18b03168a4e44618c0df009e43523a8c4b9155629b457186490db22814b0d8d5d1a7230c45dc8b028c7f19ac0fb447784ca22242ca956d0e361b6423b85c10c7e533c36c875117162d445958781073a419a3a8c60d04c21b642bc84b915c629b45558b5716620e744189067140a283c69e87950f2e33bc94488ad057e47343a8463f8b6e14544149529232214cc070847d23b911de2db85150db23e7c31f863b1c9214d423b84fd101e20a465980c91d7e067ca6792bd14c22b5c54f8b8b16a22cac5b08781073a50648338a0b1a7a29bc2f089c9057e200c19383290d620fb476952bd89722d5c598839d106229bc69e8325257a2d141f293dca99f2e4c5c38b2d299e2d4aa68c39d15e14efe1ef93f4a72312e45b342658e2e099283ac0ad019d3dd61ef806c98f731ec7ba42658b2a099458f93910b822e3c5cb8649174629d457587c90db22d6ca68952d074e26b450d8a05141635746b289c91862382c9df8b850a2a52945838bb9166a081c83a54a58ae6385c0e185b10b66189c5fb898509f61334b1e53bf97462e3ca968a051aca2c7c5ad83a710a64efc28a8e490a6a20a40648e1316694efe2f385eb28f2) (ReplayFast.packedGroup 6 0xaac8118744ae5b2f7c5c94cb786720ed465b806506f55cae4988e9ea7234e445b1572995fe2c0c25c8afca45f56249175727ac22584c1f59726ad175a2c5a9572789722d42b92c8e710c95c8e99f96e8ae431a7416a86969a4f239c693571f969256745a0571d864a0e1468556d99fae5b645c556a9811a141420096a927a94d6e5968b3526b62caab8dc06b0ee95c665348aa715be2fe2b8bca61153e2b5c5fc5715808e010c2b556e782060edcb73905eae270c6c1248296ae231984738570f8aca158c07e845d0d2639c4790570d8e9e2cba67ec10b21f90436790810d19f9444e19f9112ae175c24b7ed61110cd5bc628d85630aca5bc423096fcae133d8c4d95707988e1a5ab82c31f09155c0e63180651a095c060318320adff2e047c08b7eadfb28d46f156fbadf22e42abac5f70bf60064aba4d4186720fe46a04e399c72377ab7ccb93162e1d2c7a056f7870a0e3458456f596422d0c59b8b4523d62c2ab29d653166136be1c28dae9af3189c6bc8f62ada75b4cb0896d31ec65852b79c9c32a9d542e5a98b0d2a162d52b78c51b0ac615942198a350b495bbe17f87c484570b5411556ed9cee5522b75c3f907f6018c1be56e985ae0f8a694c1031a515b9e032837cadcb010c022837cadc70e3c07a56e1a4d659aab5cc8532d715b7e7a0926513d95b7618796dba4de375a9c1cb552afa4e0ab6ccb8716a22c545c4958f8dc6563ab6bc32d11315b565c38b8b171e2c543719530ada7239c43456cfab5e0064a9b96a8a5e317fc97856cb8ef25b2a975c6e325c527fe330865f25d6008c4f2899b13fe5b3c4d256d180d61dc2b67c7790e9a5b2ab66c06b04462ffab65c6e32a9e270c6fa4d459a8a0db2b64c69f07b21a62b63d5af1aea5aa43984f0f80c6006c87e930f266e3c3ab62d27b16895b0e0778558ad8356bc6ba96a90d85560e2299582ad7f03bc65c56bd903e1c1c88e56bb87ce3b4a355c325070a1aacb2c56b98bfe4e02b5bc3251241184620b895312ae33bc4f8885d0c221f5a0dfc1bf0c455ad60e08416ad67389488c56b1860e1f52b57c03f007600f477356ad88025aa2b55d64f2d5231ecad7d5af0682058c63b56a982c25444b53564f87fe54dc200801b2c9d5a9e04585ff2d464bc2b52c3ff08021b0ab51c4a919b156be42987b7056256bc33496a189521d1ab4fcb912d3a1cc2916c32524595a761ff87b720ed5a6e71b8e3b064a4ae4490850b0a1a3b4c44c86b10f063a22821c33906f6410c1c0569990ce218c1f296978eee54cab2cc32507d60e14b2c539f8cd24e7ab4ac3b72d271c4c42256918dbe36a2b47c8f91c295a3625482b301094e469c88b60ad1755fc5a8568984424cf414c829505de097a88ec65d22395a1e586954f166d438e0e190e2ad03100cb4056858db63d044e18e3ea93b0ecca4e46ab8d564962b31c7152cc55a0e72a8b1aad0322043d68878a08f0e6c5794f6b870a3a7c1a58201208d24f639b8f6a89b3142c229893c8997136426587d69f4b140c7d2567f8eb6082462b48b98f2622e2911c65524452bb64298aecab67013cad9552b90be54aa7aec10b1eb9288e3a58a22a9c743f4a71532f874e4cbaabac5fb2ae9520e2019482a95706c4a55554f8dc6553aad2c6692b49516e3dd945aac8b1f24b2252fb89524beaa21c01328853fd64248ff4a7970cf49e5567d8f5e212444188770bd2198c2f988790362019436b80bf29c30bdc8808746a0770da407880ef29c1289636f8a24981b40ec60654a38736528a99cc56d267156de00d95b6a5cf217c9734aed82c62bb2355c03d0d5548d63339234acf71bac6d44f49a5463d2251bc385146d591e0209646abd7208caf554e380c6538aa8dc66f2a3559e642683d6a65f1ba499751f1901647c268ec4551a3928669518a189db71b6c76d55578db6555a95fc099257d56b604595ac88cf144c23352ff80364bfaa41c7bb290552ae04594aaaa8f1b747325233803648ca99ac84d26690b1e32e82c6956b163c55a4bdbaa8e2f6a11ac6df046933664298cd8aae306c4ab855a5902e5692b03c33b2c0d54e619f9538a9af1944a6b522f90a248ba6f5c6e71bd54f8e42793e2a82b0ff4a0a4c59904a316295ec5bb257956be3db95aeac8b1a8cb2250d3a1a64e5aaf0c8092bc14bee33492fa9adb21446b644a39096128a0f2c65503c92f3e4248bcea8870b5ca214de78cce379a98dc65b263550f62f7943c9f5f19847d7500b9092402a03fc51900fd22761d0889ca00f09548034fed8cd63fb2b3bc8211c91152e259854aaa232144a88554d86865532a2bc33528ad50be410942ea7cb023c9f2524f9052493a93fc4b324fd51ee43a947a9aef0ccc6bb525d8abe4972b3ac42d0955004e16b8012ace72b0412284030641173e2e781bb0c4559c63c18bd48b9724b446585530b961282b37c3ed0f2e21a2b36c78f04765482b35c5cd1ec527ee3b389faacd3138c24555d58aca57542b14dcd8a1a373299ec21b2679599e2298b38accb07e474f5663877e211ab30d65d071e2bc2b2fc3bd1f8959761c2838915e9596e9168bde9f3f2dec5be8f9f1709596649082bea27f44fc15f56578dbe4dbab2acb61164a2d2c58791eb16c9594e595874b165d59465958b091e822c8aaffc01f0a4657fc2d24d6b861e35aa51bca372495593e00b899eac9b)) (q (ReplayFast.packedGroup 6 0x212c012853f0bf2313c75f96a9089e2694b78934b2e1e11746c790fd1fae5b641ff8f5b0eee12b42cd85a710ba286c50e8e3713e2436cb7d9164937f5d245a249a59042145442595af2226024487e48b190ba0c941c29138804b165444088830a2a212c012870d089a0b8c52f85fd2e76058c2d290bd2ea10996677916f1e6e373445b40258b2a22044108515109600945ab826522265b0404896a484cb2d445a986db166e20845aa8e2d04ca2c8c1448b0d1b1e038c21f8dd884cb1d5c36d88210666335440e968723e22712012c5951102220c410851510960094ad7911325e24cfcbd180912d563c3c39880172466006cb638325008e5c1438c96f72eb1024628a884b04c9009641085151fae00945dc8d8f2db222c45c98b2d2c062c5c0488a1a916353f445889a5137e2c641448b2e937f5bdc3bc968516125ea41928cfe934b5bdc5c58b3123fe2c6a458cb45167e5bd43bc8b42804b14544108e2d0ede3f5ca7e933f01c610fc22383d9108a0e0c1e08261004a29945518aff16fa2d8c5a08b87165a580c4d281c30ade03b41928a1b03ae48f4471977d0256373445840259fae038c21f97a729fa5eac0128b7b14c22b5c5c48afd16c22cacbb3899f0ef2070c0768f81247a075c7198f151436032c17283e91c76344c4908ed32f4a0daa012ce79137e30246ac8a1d2dfe5ea45808b652afa15bc012885d01925eb62d38536af572cfc5a197a98db63762bd3d4fd17262b8c5368b03168a2e045b38b8b1662008c0e180ed064a075c78a8857247a0f9c1f48a1b019638ec689977d1da632e4bd2c50b241a304a4e1c9c32e954bf64dd8a529dcf0fa47698ee6a3e3357467791f10b4e3bd2132c5fd0f6a129c13285a50cd24bf2772c75707ca3b92bd1d2f12b5e145442589df21f219a42fe87b504c95b1e00b801b00815a9e0e8817f030614da978c08d2d4d397e89c885c99ff397c91e49dfab5e212c97889df21f2058c67f5243ad4e3c3a8d9c7791ef5442632e82e29e4b1ba49ba4d458db64dd25dcc51526ae442441083bd17720f644224067943633bc6898067202d297e28a844d05c64dec18f8482946f03b478a45958b2a27fe4108cd28b2b16544ff835f1fea5ae41fe8d751e1d27fea1785951042145442596b92b5e444c4ff8a371aea5b1c78780172c7e006c87c802305123adcb554a3793fe1654a17884b14be21dc3da8a3694bf17f451b49ff909616544108515222656bcb5c942f066620747f28ed10c8e322c4ff88791aea5b04b6387771e1e005cb1f96ab24665a1401149ffab5e5ae44258a5f10ee17a44ff4a5f8eee1ed4bab49ff87ca17e42fe96a51e1e4934a338731002e4754b1f8fd9038603b4011830f046e351420a45958a2a212c2ca85fd10f6297c43b459590961654a1787c110ee21e42ff801b002e00644f287310036005c00c80230ef2208475b883f0e325d5a2cac9ff15c216524ffc515109616dcb3b85e9140e166a2cac84b1e4a212c3bb82ff10f617e44ff91b301a62084421813b01920e0c645883f248a14542ca881d06463adc7eb876f07b214cc2d3831f090a113cb6c885d143624d471b834b21b62cb22cad37b2e821dbc2ca51b3904220fc28a853924865e824ffc2f905fe208428a884b024227fc40e8eb7107e210c3b783d901c60d4c29c49ff9096022c17f8f0b05f2048443d85f9104220648d98cd326f601444ff876f2e0a16561ec8594a487208428a883f248614e2bd0c76f07b133fe2fe8cfea62b1ecc98a579f849a0ed4bcecf6f1e855e6ebad84332ebd5e663d987468f87011c02280872ed21b5433187c2af2f1e94a0f5795877a29aabc9c7bb010e117c7ee468d87fe1a32234c7b908d21b32bc8c2550da95e3e71d8daeaf1b101ca54578b811602141a094a8987b30f400c578989d213b4366578785e60bbc36757858c5a20fabc1c2f505f21b3abc0c62b107d38c65958b61167e38c457e577f96d62cd45a48e31160d5956b2a8b66a1132d448109088aefb26ec341834712415dee15587690e7d5de640f9720aeef426c5c75775903e418abb9cb4f167a492c5945771a5762192bb7c4e709c6379abb6cb5b20c22c7abb5c5210a465da2adfd75f00ca30bc36741d585fe1f0a0d9c7252b7e2192088c11103aa06cabb4c045008e1b4a5ecc46917b15c5633286672e295d9e5958325167d5d9636986cd05fa1f0aa44d4892b8542be8578b84aec7214c9cb859b2ad6011c02090bd090d5d861da8fb8aebf1b4c78586ccaebb4cfc1e0575b89ce138c3665759942658fa52fc4e714bd5d5e20083ff2a6e5a94787801b18f6005c398963f004619243ab9684a08f59848234c53877a314a51bc40107fe0f9487c95372d4a3c3c00d80170e6258fc51b8022aeab05840d695e0996f43f465b5753910e598aba8c4e309055d3e6248740a7770cfc4298a0107ba0b3c9dd412190a60482605c4b918162c6a693cd272afd5d363288726ae971b8c6fa5749ae3a2cc251bc30f046e28daba3c01b0032005c0118f8113c95d16b288b30aaff55fc5a95037864a40daba1c4fd0c795d0632f8661010d5cfe34b973dae421dc2b01d60317215cee32f866101115ce6b6896e882430d040905737846e1e046e15363803e4d8ab9ac3812e67039c1ee55a1a02a58541f595a0ae634884b7455ab8ece1974ad5572f8cba) (q (ReplayFast.packedGroup 6 0x14544258579078e2e6c5cf8b83171a192c3a5852b174e2e543bc93c713da1f4c27a85990b4e166c24787588b33192c4529375143a27648d98c368a5700945cf851510961a34b3c87770f72575c0b0859f0b4a169c24788a5186630da1e3c121004a212c622884b0242297c2cc852b004a59e4036880f15722f2c3dc831f078d2ae6425840102c248022ccca5f1fae1dbc2d38121004a212c55c83d90b322e9c62293d68b33009428a884b0d1a59e4abb87b90b4a166486d4c4587fa518a55ccab9188a14544258e2d01c5311652f8fd70b4e048401292e51c1a2a8466397a32b7a498a55cc121004a14544258539157231141eb87c109d61384bd54c7d8b26058466c8019156131160908ab9004a212c1ff8bcb07ae0ce417e95e49797297c2d38025174e3f5c9eb4ab9804a212cb3c87b9063e544c1e34a5f8a2a212c090859f02c20094b3c859b09ce55dc85e83c710eb3f84a3147598e4a30cc8ec43c78d1a311400c96c70909048699f802502423b7c1ff8759089a209428a887513aa2ad41a083c701c511ee5ca86510ef238ca090d33f10ea2754012806d0eb2113441285ff0bfa17e428a847b1542580c5028cef2e8e0ffc151812101c511ee43a89d50eb217fc2fe85f9078e11ec8ea856d28cd27561fe8f7488f721d43ac85ff0bfa2eac4198a0519de5d1c1e3c44d104a145429c80d30b1a17fc2fc802507fe5d04a9382e315721c4423d83c714bd247e32d8dc890eb457c3acd33f004a21d45998b9b171a2e7c2fc8b6917063b7c4ea87770f762e9c5ca869524ca27144f6958322ee1d646ec9433088647ec48f896c93ab009476f83ff2f2521d62ff85fd0bf200942bc8f690eee21d47f191d5002e006463d802313ca2ac43738c7d13aa2f2c27a91b3957a312c93f4875a67e00947b487bb10ea53948d955278b2201b4425955d211153965d38fd70b4e3dd49ebcbab1cf546ce7b482f910ea04840128f690f762e9ca7e884b10ea17fc2fe85f9236610fc22394d5010e0cfc9eb8a051062573c9ee8baaa7af3f5c6ae8cef0cfa53928d9c0251ed21eec5d394fd05e60be442585ff0bfa3c2c43a87770bf21454bd2880b101e0f742cb97a915422a7486a85352bca46cc0439417087a113c35889c9141620c4a93838327ad46ce5d38fd700424034bd781f909e24a545a191b316895ea642582f910ea203c1ee815b0b2e202c3dd94fd0bfe17f43bb882f140a282c4e4969f0d62113c21e8087174a4032b4fcb8724ca5a7a5ddd7a917755ed6bd497b0af67202c5dd57b188be10f2bd7cfff2f57120c242804f0e355e8e59886e716553da62ff85fd0bf25e8c7f18017003231ec01189e515621b9c3a58f68af5319943338086af4f2cbc7c08b30af4b145429957a387fe0094bc9c88f1bb55df63828290aec75dec6f6553da70e167c0aa8c492a79483622a920caeb31974b9040918f6a129c621809089b3194c26c5749875e0deab9fc3e918255cd619c927b07fa139cabb8f0b06f24f741c083c9026214d2b7fc3fd2dfd5c3e18e821d053157fe0b18a112bfe169426d82cf0ff15bfe425835f067249ec90087ad0f56058478756fb8cc2086434c501b8032406ab7ac3ff10f5306660c941cad832eacadc834b2e1957f6afe8b90ad735ba43fc56b3863a0a6416a87f8ad53100ca4e56a582be378ab51c84b0f5e21dc012888eac070e5c41955538d1e0f6263ec74b18f902fe2fe85ff017d2f663328bd9003542261ff9089010d544e44796b8a423209432d844b2e22484440e52f19dea1dca974c08902c6169426d84e30daa095c18e82d70ff111a63328468a5cb212c346835f24f60ff419c87b92aa63c3a4eacc7b2bae30dc4ea882ea487209432d973ea4230d04bb444a3aeb6199c25151d197361d3c5c65139968e2cccb7b923ca18b092ca5a50c3840e2cca012c025218617e470650c390420094380883f110650bc53d85151096397c86190c50d1a436c04687b908c650842a1927b1fba095c40c97630112363c14381630226122429680c6a1b7284486d84470082011cb8250dbac8e0c7c22f8482a18b430c42585151042009472f8701107e17f42ff887310de507cbc9834102c62ad4a6a8532a187009441085151f8e1ebc331884b222656bc1a0809115323f8cb51508986822ad2822c1c315f93d764409044985b1e946164e5f867e5402088c40102c2044267fc3251cbd297eb538dbe8b2b0ceca80404581ce52a2012c8210a2a212c2ca88831102009402285f9218a313c084810b26965754a1c95231eba43f44d291151eb6472488394fd1fae1ddc88f80e30706169c21f96d910ba286c50e8a21137627c445690892a264e0c86196f8808b00942ca88811106208428a8a5f19fe0112712d2112e09297e7e2870d089a50ec4368a5e808b00944108515109638941db8045088e0ff45df83390cda07d40f997349c4b1654440876f004a50e44108515108a0f642998e2510e63dd2022c84b10420094b598515008a038a7bac33915693896425927b177e298c0f992e49aeb100c43f4cff86be212c1fe95af222635d49214c1b87322bba4d2c33b1835011601288210a2a212c19883b1103a38944d281f3008a10ec67f82491fc63dd42cd4fe38bfa17fc00d4cff84b20bf497493411fc621fa4d2c3b10662318c8e88378804b165444088210a2a) (ReplayFast.packedGroup 6 0x9405f819b0a2a212c2cd859f272e281c27184a302c2056c27f934b0e8604845508cab07ca2eac5c18b3316d22d645828b472a9a28da5d5d4fd1756580c5028a03141a35746778be71ab238c4afe86dd198a3abc7518b2f2bb60d1cac34cab8a2a5892090c9d5091603240278cab166647445a38325024132ae5d59327106228146ae8d652a363722118c83323ba08c46e98b2a8ee70934a1043c7878e1692118cdd31a862bf2088c0670222009405f819b1096209490c97a504621a6a088c77300ce009405f819b195637642dd806d2dfe33fc5508dbf197a1eac0888e1a997b009405f819b00ce376403696ff1b7e32ac67f87731c5a32f26dfc0bf0a2a212c6df4cbd954201b42dd85a70336386c27f8e1d00a2121c2318cbd2ade2ccc5c691d1168e2e548ff8b1c9c3b0c74b5c4dd9909602fc012819b00ce1dcc6ec4a3783860c9451b4cab80ce009405f819b0a2a212c6df8cab02c2100471685a510f60f1c3f284829b7f28440b18dbf0b4932ae03380bf109600940cd87731bb201b4b7f85bb0b4e145470e8c7d09fe4d2c2468483022a2a74a7a804f08c62754aa680c919564c9c4188cf125e131f600d95d70032378caad8c7c9c5b212c200887e9c3b074470d84ff091a120c02784631c3a4d2c1e180c9022a050a70eccab175620cc5028cef1aca372499392f09c37006c80d4dd98a2a166c2cf8161211612b46dfc4ff2ea133fe42596f093ab07444ea4cbd99e6580a655cb3323a22d1caa68cfe8ee7019c05f87ad109642fa2cbc24b0b23013c149419b8dfa066a033c5fd0bfe019c00b8591003a007c84445918bfa4d8c033d33f00cd102e3d286fd0da9094662394d880cf17fc2fe85f9017e0094128843f089a019c76f840b18f61b6436e97970e61019e12884471096021c033806d0b220ffcaae406784a2111c043859700cd0996201824f06760e02033c84b29aa441401285f91542075c05f87ad089a10fc2ff85fd0b8214541ff815b055a2e941f193bb2c460adc116824f048655bc29b826517362e345b48b47160a019c6964265aade53f45509603264e386c5028a0b0ee632ac0148d5d19de340c75795a7007e543442c8cc716f62d84bb384c104c9165e128884b29aa111c04380bf0f5a17fc2fe85f9004a0ffc0ad82ad2dd20f8c91493bb07b20c6412782430ff20f0c23f8dbe84a317fc2fe80bf004a094476f8fe30032279402396c70b2e31ec38484888b2f0064b63804721f2192c3a78ead13361c5c2444251817e145412887092e820b8a128c2510b7648a42cb4c178766013cb8949d5ab660f0c0a14597817e094403683190b1a169c3d685f9004a14541ff89d505462ad4a938fdf0602206440783232f6a10f4009822d0336113c3fc847901c614e40a380c90706305c2cb8b3323a248f260bcd0b1655165e7968b910e9e32f2128c5150a6a48941ff97a5101e212c06e920301ba5e9406483ff101617fc2fe85f9017e009428a859704a2066c6ec8c17010e3ffc2448ba5009e581c70dd3272b9e28146b2877324ca372260bc0250bf20ffc0648dd90b2e202c28a8021182e10f26ecc80f17362ccc5c691d1172a34b450d89bb1caa2c74ad68b472a9a3d8260bc44f29fa17e41ff880f0bfe17f460b93dd2bca4c9c817822d1955305e22780dd07fe02fc3d68c1704b64fd41ea93709b935d9cadc4cc7957e45ec55d4c17975653f405f8025033617e406e80c90bfe17f418d804f174a0a4c1168cab198e3724a7a97671066305cb604dc98dba33663a78b90998f32f47968b2b2ece48f265ed0d51f3932ae4188a051416272435b969e84a35ec469d8251010d311618d8e1a824344e45ac40bf824202fc2db90d3267e048405f85e922c214542db8be3270e56bc0128c45087e5ab487c80632bae0064011804715aa1cc4adb8c09141650643614c45824202fc2f491610a2a16dc5f193872b5e00947248535101e0324b5690f918f6575c00c94e3024e008c60cc6e714dd2f6e4148e1c817f048405f95af18652eee027934c95331bac58d487597162dec57e8b152a7e375c5a840bf8242024409096ad017d0f5e1e28294817f02fc43a8447024200944258a992ab60f5c00c4a9990ea009422680bf1776111c21f8121174e56bcb6796ab0e622a64aeb4bbbad46048205fc025024221d421f844d088e02fc5d385ff0bfa17e4ad796cf2d563b7c3988a9980461d5c5588473983220ba05fc5ff0bfa198c3d795c3017e2a642398bba90eb2f6c090887518670244b56801690eb2f6c09080912d9e5ab443a4bdbab5e0482148c3c505210f5e3db83d6979755349e64ab98e2249c23acc403294104deade91c315e1048628a884b024216dc2f48cbd026e0f3cad14137824216dc2f4884b0a2a166c29a8cbd1c9220a4882848f004a45847eb8161026e53f45d38bcb15722e6c5cf8b950ef21d625e5d0712e692ae67eb8bab25bd04de42585e9197a05842db85150a6a392441491050b361a345ec84ad09fa118c31e81370909166623a86d28a571bdc32d9720878f138c2198de283534f540d4887e82434cfc09083c71096209422685150a7214ac2cc816301a6169485e84e309061214388805094bf32ac41848758036591a2ccc44d104a1454425973b1ce22f6a295c121078e212c012852b10ea59e2295c44d0dee490a1e3c121004a))))) (q (q (q (ReplayFast.packedGroup 6 0x6c00c801710662edc1d39621873a57fe2fe89fc8da3006c00c80170dce1b447b055fdabfa210a922c3bf248a57f642287151119576e4108d8e98a306bc414810f24ba3142a00c3312801571608080fd187a010aa5bc6cd102e52dcb8a55c38ac206bcbaf4fc188ca1c0481e8fc110162034bc4975f035e159aadcc4651c8644942709764a09b196c82693f1a7e21b4aad7c0510919569e6af90b5020251ca9e5cbc108d6093437c865b1e7a277c9e5976906763cfc7d78cfcab471e047468bb4ab3f4d3404690252b1b18ec3218183039d561e275848aab0b1fcc29b557d876a3f0aab9c4990f1a1c92ab7c013031219a4216958caabf145c412844b0a76556e009869ea19720948655551959e009457555278b9a170c5a480251675546e2df8ebaaa27554cb3b550da3c24852717c8491c5d53a67fd802526953dc62b78f70a9cf01ac2df54e587c20592a4fd20f15f9518e12986cea89355f45aa53dda0fe1e7442891010e794f5ea1190fca113142484453cd96be16a45ae4f7198ba28a471d8d131ee1492633292489ee33dc477853bb8b522de498e9542a6e32d3c59e8b8526c70facaa15249885649229a5cb6f0e9e2dca991cfcf16b94c7659d83eb16994c1e009853a9c0f2bdc5af8e0716954bc6bc389b8a5d31c546534a7d9042363cb2f935701be0ef4289853d108a120453e52e5a40241a2969c181033e0742968cd1f07d65e3c514529f90a6326a93fcb3d0b8e2cea938c8530b45498e68f8b20a4872cd47308b48a44b2ca45a79225167948a6b098b57166236bc5a2522587d636ba90cc5a72655483e076856f0c6d480e9078b78a3ff311cb7d93f4a3db093463551c38a72123440b85130a321f9494f921ca33f113441090cf0a7a205c06494e90d3945ee10386e90eae47822d5c7010e1a2e5c6148b8e837f16ac0df4c5798ae1f546e582bd04c6571273fc65912c10cbe407880b065d07f64118d8f0b5219bc0fe8b990662208c1db85090b86183473f801d004219ac87680df06ba2164b108a1506f225744468581109221c48f64d15942a0f9468a4e7f8cde0cc441183b701be089a197c7032f3d07f62d4866f0e3a3f5c325834306be14242e18a6d155645ec58d8e7f1eda468450d8a151376257433f867d0b02160c0fe841d01660cba8bdc8231b1d451e0d78604a2731124243460989722dd2302c605004a1822886cb9f172a2fd45cd4093804a024a873cb75170218dc5b350dba7222daa869c213048a0a5285fc01f022942f640a88111e8609347b74e4587460ca47225095917641e44d0508b89c213b432149f78a2e14644fb414981c20ef40c0814898470e3411b8c231c7d4226306853f16f240ac2d48e08a04f2cd4bbf8b071c764c1a80dc30f19d2103a6e7c3eb10b20afc51089351c7622b41a48dcf24b13f8e1cd83eb1de23f8671d82be831f06440c783689fbf0a743954f69871e2c127b0c01b2aa117f687e80630bf93d6e8fc8abe9aeb1edc6ba4edf8df247e2757c18d02d24432738c4f11df5391e2dc95891c63087c5ff4e2d82ee4fd270ec7530eaa22ea4f2c01b002e00644f24e1ba1021a7a6fbd5851f2137663dd8876993b1ac464e957a9b7f0c943f84d83a9ce2812051c0a3143533fe813931c998b05846f14cbd8eda1fe2655c65b0de61b3264ac1010ac931f643f92d110f530ce0f7825697c71014a4f80172dc92eae413955e95334cfc5904a3787725a224eac33113a9277e12694b493ab03fcba449b792c2360a4b8c8dd173e2a645c548dd9fb6467c58e484b8cb64c8a2ffcb7d0dc22e022fed0f9195258fa2fcc35f1e1d17a601d88dc8a9f198c381931488e7209c6fb43d7a0422d4207cc50d100a0e44b9f903a817f1c149694091889e1b52033cb7f16f62ca44668b12804b02fc01285e9110a58aa012d33f07ae02fc033854f08e600940cd809080ff03e403f409180da02fc3cf85bb18924254012884b01225ab4a0f80632d8e21fc873831d174a0a4a1ebd33f0a2a019c5f180250a9e212c23980bf0f3e54f4aeb90f90d860e74ab993870032049c8ea90fd008e3254a33862f140a35941a580c9069207e402080630336507c2cf8ded2dfe056c4ea887f07ae439a2e5c08b011e532c33195be88e717fc2fe85f90b82009405f819b00ce1e7c28a84731052153c76f8fe3002e43f48ea80190d865b1c55885cb249a037cb5381408b970064b63941f0752070c4198a0d0e6e189c278934c8a9f56bc03344738a9e111c226843f0bfe17f42fc85c1004a02fc0cd80670f3e1c7428a857912e256bcb678c332d56277c5588f0f283e4754a3387310d86253c01b899128921b4432481271752280c506847314de4a5468787370ec21d8c8a390df040222dc4bb88931b9a114c2e5454f8bfe17f401280bf0336019cad796cf18663f8cb6380470911128e8eb854f136d0486993883080cf4cfc0334111809e0502033c111088e113403380bf004a145442581212aee1eb43d5859b0b4a284403681612dfe31f480d41218222111c226843f004a02fc033819b24f604842d385bb00da14b471684a313aa33fc5508a3707ca0ffc6558bab2b3d32ae93d80bf0a2a212c2a1941f0cce4ba251bc84b10fd128e93d80bf0a2a212c25183ff21fa4d2c08a96e92bfd128e93d884b1c8e3d6c08a412180ce49ec088844d087e) (ReplayFast.packedGroup 6 0x5c4c88041129e00dc87e899b196e4c3c19282891fc6032492683bf0289266e3e194790d86006400b801b0bf2008c87e80632c7e0c3c1cc899b07d64aec4888864933727f499b838112220f94489c86524d228ba3e1c7c323aa220c00d8019002e244c4ff899a92273c3c00c8017003617e40118f210e621b8c4cc94670d860c3c0128ad10a121f0c8ea888302fe26444a7838d046e244c07680ef01e2493464590f91eae492c1f283e7109a376c43d87770b823c04769865503f6308a780cf010d713d5e11b8019002e006c2fc80230dc6220c4a18d0304ea081c75b8c7a92273c8439882370d860e3400c8017003617e401186e31332519c187802515a214243e191d5110605fc4c8894f122624b42ac85570b82176477389431c7627c44e4895517ea2794424887b10ee0f943bb84150fb206d48c34ee786d60db4196832b2d75244e11b838d1226251413a836b06da0774401832d07ce3b9a790c7c323aa39c64418e35904240f2637d30b0bae31ba3e1c5f90032006c00b8047008218343e187310e025c126c3cd871eae4dd23e1c7c3004a2b443068019002e006c2fc8023008e010455686c32e0a1b643868719133e48ccb1f86491eda4dd450e843f13e239c424247c3802e006400d85f90f8638d439847c38e021f0a71ac60d0d4617e400c801b002e011c02097050e1a4bfa4ccc01b002e006479045f98036006400b8f210032006c00b8047008227e48ea87130d8617e49879467104250bc24494791ee2266428a96a71c6a006c00c8017008243f429681411b16493271ac5150036006400b8991129e00dc29b80c9267e38d27b8c01b0032005c3898041008e27e48ea86c3285e51e424584f10bf24c3c0bf8e9d145a1cdc7264ee5864a3f8a6c5c5cd1ee12ebe2e18e088bf3006400d8017008e01044fc8baf0bf2493436191d50386005c00c801b1e42519c87e806318c643e41cd947906be4cdc1c083e51a6236225d7c881266917e61db8d8a82ff006c00c80170c6a4c04926817f076e17e20bfc17f1ec218d45d7942f28f12ebe00b8019003618d47909467261e4c0492686c31dca0ef41df90f92c7e4ecc5d791d4a7674c3c31a8ee5260249341de90f9064a0efcb1f83830d860fac00b8019003605fc7b088211322253c01b88871ae21cc411b8fe106cd3b96361930f26023b94926530182fe3d8400b8019003618d47909467008e01042b789f923a93b9600d8019002e2644020894f006e43f40a280df019238d614490f89b17006c00c80170bf30ce4b72428987d60e14192913e82ff1f2431a80190036005c023804102fe0a2441e84892e0a113444187c325fd0a26144924d0f9205fc31a8eb70036006400b8821207a57ec4cf923321fa011c63294670e6219244ff963f07061b0c2fc9703261e08dc07696850eee1de44f2884910f20f947bf836c8bf317e41e0428982fe18d475b8821207a1cc44ff963f0036006400b899f20820ef4987828921f105fe361801b0032005c31a8fc5133e1f2487e80631b1658fc0bf89fd18c60dfc77290f89b17006c00c801700821c64b80417f8036006400b86351f8a267c53d87311042211438c963f071a0c3c11b817f249a362cafc94789b1718d400c801b002e011c87e930118ca47542b7946682ff18d400d8019002e010487e8147028a06d40bf80df03a243e4980832528f249641f58e3b12aa10524fcc713242518d66c585131b16206c00c8017003638d401195d713f2010487e94670ae2493428a8ad10c6a51e42eb891110c628a469e88310706538c0a280df21f12ac606e81cd028118d6aeb8019002e006c71a8d8b101a2ac4a338571249a0104023881b13f243f49d98485291218d40a054898036006400b80c901be43e4a71812714dd4ece00c80170036008c023804121fa018c21f844d0a52267c0a28383177a4a1450289e51aba2b54adb4d8babae006400d80171b1638d401189f91062281467793b317be267a9d9cd53219d362e00c801b002e010487e83830d860e741d490f91b16493271ad5d70032006c00b804721fa38d463296249c6b38d4aeb801b0032005c9d98f2115614ece00c801b002e011c02093b329113c862898f20ac570c941c58a6ea913140c24253b38032006c00b93b3249a15c4a3387f31e414ece21f87310036006400b804121fa4ecca448529028a1c2438b8383133e58fcb448a051aba43ac1039012a76727e400c801b002e010487e85a70a5a4ecc0a25489887e006c00c801726ae43e43848717133e58fc1d0820721d6302450596889c6b575c00c801b002e011c02090fd0916140c6328ab093f3006400d8017008e010436c89f90e6238d4b3c95d69c6b27e439886d90032006c00b8047008238d401186db2c8d38d600c801b002e011c87e8c650032006c00b804700821b6471a89f90e62267c36f899b0916140c8ea94672bb615bc9264e358032006c00b80470db20104b1549f98db2006400d8017008e010403186d51c6a27e4a44880b107e5a7c3f2848aad3f1b6400d80170032011ca44880b107e01043e188832e0938d600b8063003243f400d80470db238d402096250912008c373844d18f538d671a86d2ad1320c436c80190036005c02380412cf31b74b23cc7b2c5711342445623ac461b0ab12c0190036005c02380411562140c37e848aac47)) (q (ReplayFast.packedGroup 6 0x34244f2924d039a2c1a3f7c79d0dfe198c3678f55063a1bfc12388510f3a198c3f792330e791fbe62487ef039249369f78644a46748cc83f4f558dfe1e747aa52338cc64404bb593e3220147de12686ff235d1ea63d487a7002d15ae008856a8a6b14d4406853ca3c7118c80251d599de1bac5ea88a317ee27a43b092890f32215425d8efaa35f198c8d75187804a2d728b8c66310a23d328a0d347174544c69e68af7161e4136b6e8858a0272dec3748b129d172dd45b38b03170215bc2e181c31d15400e300860308ca02fc00b42918b220a4275ec5711d793e861d7905e9ec3204c40485371eaf03849fa4dc3845a370a790c5a919e93c3e02789109e032d6c0128b4c8ee7100c2028773002d38ae4ae8a1483a7013c83781031c5606940e94ec5820231ca704c849004a53822a8d4c90c0618042a840e39036203c22580e29bef00ec01e8cb9151535de43182eb10cd31ee2b6862298cb1c448ab4aad802e17cc8014a339692299c59c435b90421c347e2844d1d6e4cc42468633219e14f440b835a93fb220c41f49e58ae220ca4c8cb45167e1b6c5a0494f96320ed45a14731811e101a368c56f1c1105fe2848582808f11943808e0d006f4094b82401b8eae3db200cc5ef1bed005e01b873100363bdca3c80170032011c205802300c62b544f286d10bf2575c0bf93948817018c77b94790032006c00b8047006e102c39846c38dd65862020c75310a900de00d8019002e43f4031855113fa00dc1f28f00806f049ca3c85f92bae0104b1f86c3074e1b940bf88370036006400b8037132234f44a782be8aa317e4aeb80412c7e1b0c1d386e502fe049ca3c883714062f9c64f8a0b1392006400d8017008e43f411b83eb06da49644018d1f0d6e17042a8856928cd267e672879509aa1ae24ccc803064e0ca444c8ec51d121e5c3594127a1fa009456885f92bae0104b1f86e50036006400b817f0da220d450281270a12519c0238c648da30104b1f85f92bae0e9c36141278036006400b8127133e19249d889608bfb1de4ba54127824e1b0c020963f0bf2575c787839502fe588c50788ad1406343c5028cef004a2b44372801b0032005c4c8894f006e43f473988570b5a2ab42d78cc9110a519c0118c6701de1d7ca59878523c622da093c5f92bae05fcb118a0317ce282c4e4802515a20104b1f86e50036006400b8991129e00dc7878395046e17f409380231332142407787770f0a376c1f2958b06da200c195832d22620d8a077ca0317ce08dc1ca8a0b13921b94359880306d60d9c0cc86530d72454468180ed01de3b4c44991712281049e32e884d004a006c09345fd808258fc78782370bf2575c0bf96231416272437289e50ca259b4a9086b709ae0104b1f85f92bae0e540bf96231406343c5028cef004a2b4400d8019002e26444a7803721fa39cc42b85ad155a16bc3aa8cc917ee519c5ea85090bb249e2093c7670f3e28ca020c0190036005c0238063024e31ec3e187310da23bdca3c85f92bae05fc41989991e1e280c5f380411aee1b0c925823b1a1e28146b28cef1dee51e400d8019002e1b440128ad102fe264401b92b918ce230c790404180c6006400d8017008e049c63d87c30e6217e4aeb817f2c461c4450788ad14062f9c2fe930f024e31ec87c82210da2006400d80171aee3bdca3c86c302fe2644020894f21fa018c14a829307720c0c9268415038606dc8ea8cc928ce03b47ab823b06d91f0e37c87c28bfb09842fe46d18d8609842fc95d70036006400b83912c41049e6bb8ef728f2009456886c304c217e4aeb817f0036006400b9623024e1b441c895fe8da317e4aeb817f1f3a1b0c6bb85f92bae05fcb118ef728f24a4400b80190036283c4568a0b139209840238991129e018c3b093790e9e1d5c5fb89e5124a2b5436887310c92103c189928705c21aca093ca0f115a28146b28cef1322253c01b839d024e4b549298857252216b41a4928b1176080483c89609aef35dc4ccc99928cd35de36185f92bae05fcb118a0519de3bdca3c802515a214241f2801b0032005c787884d07ce0fa47b089e51aee21640939747155a45bc4428fa10e6135de00d8019002e43e46bb94e529513d8636185f92bae3bdca3c8f0f072205fcb118a031a1e009456880190036005c0238991006e018c56a873118ce230c00b8019003617e4aeb8ef728f20094568817f2c4628146778d651e4243e44c8894f10b23e742d785ad0e9222dc414939b0ec63d8463d870b0cba47da790c991129e216409388570b5e16b41a482c1116d3bde361801b0032005c87e80631e423bda4cec99d098216d27f1c5090bae05b42a98423093d3bde77b8d3d0bf2575c36180190036005c4c8894f006e404c7b8c39d057d3d5e6878be7180e03b4402832d06563b4c2ac4f2187ca0fac4fe8f01a66e0e0277bc5f92bae05fcb114cb7858a0a4a4cdc5a91ce52446281871709151f0e32d86d28bf31f0ca3c86c321fa266c87c9703261e0fac00c8017003617e40118047196e58fc1c689111dee413439887810dc6371611b88651b8628a44018dc49def1c34488ccb72c7e1f0ca3c86c321fa266c87c9703261e0fac00c8017003617e4011899f2466244477b4cb7933643e43e185f90036006400b804107765c0438787032bf5266e4cc94670f8651e4361801b0032) (q (ReplayFast.packedGroup 6 0x57c29181b129515a9641092b0a08f5b1c6be45238a46007c04696a49277215c823893aaedb0ed4957576b8cca199c042576988d63f726ecc0ed25a135fe43d8d7f1bb25d46200801699af2c8c1928cd6ae930bec12e46918566206c40b81f70d225892ba3c70719b5335e5868cd716a937163518b2316122cd485c83eb1b895d062f78876a8ef0c946e7c3991b9d45ee1cc8bdf22f6286a715ce2b0b05504628d851f2bfe588ca3b94112a2144eeb9c913aa4835ca45834c1b8ebe49021cfc39f15ea306c578439fae820e7c1cd8b0cae832c8c1d28b08a54320fc9508842a77b18049de5623abfe204c7609622acc31ed43db8016821b1474010801f246211741da85630ace06bc086565dacc25974591573f8b8e3d8ab9dc24718d55cd642894f2a85b1264a164be3aa462f8a470c8e102555c5659c850916755c065b5850916f15bfe046808b0f8d42ee5898d89161d031e0638084820b42ec5954043820a010ab72cb4316aa2dfc74e8b72ad9f2d8c2eb8b70a34f469c5b74a5b96422cfc52d8b0aad8f1c042328bdd291b13b49d9497da07a1c04232888d10de21142b4948d28a204041e0454b89a20a7448e897d00fa17742a556c196321d3c58a53f1a7e21b3253bc77714ed3c5e8058ff51e2e005a819cb25206617340128b34ad771974a0050ef81b643ba9fdc0372e0a158c2b4808d27f55ae63308224866f0b6c3fc4335866a0cdc04240d581aa0212b46c5f32d195ab6a558604ad570ef489456a789da1812828c65d0ece4142b46c5f5002d0d061a08084a8e714cc503859ca15313a405ec1af002d02d612686ff2d1a42a4b53838123ee4cfcb4f8383076a0ecc58396ab28be0414a3986d5017a02d433388171022202ca549201063608a414984750a715aae854838101ca2e8c36986cf089e1ea408581a7035e2dac2b8928d0a0e14245bc8f2b078d5a9e126942307f65a8e1fc8016ad3f093437f8f43288a06b47b794730cce093437f86d52846005c18d97132efa11e48df87f8ad1b1bfc126866508be1b4aa49c3b329255a26461926f924629e27bfd26f082d038e5c780e313ef207c1a196470a2a27dcb3c83831efd59e6159865d0d2e5894b3a8adc9eff1d243b390231742215c51088ad2eda0f940bd951081c721441a18383171e207c04f83b5160e3dfc8898ed10682038c0424f7f9692197440d851313ee2dac159821501da1a640fb8749045a3dfc65c564790a219748898ed120c60d04b1fc44b010958f69089062a1132de42b79088a7771e843d180169c3f57fc70f5195a32a21529b8c705076a0cbc42253018db61e0cb1e87d28c9f1924327823e8e6302343984fcf9f9e2d347588b3a8e5f57fc2b24641912a11045fb45a18e2e0a421f0c76718921e8c3d0879d0e5e1e7c00b81a303621ddc3a480130b4219041fd83e107ca3cec81593712776187c42e9301171e2cd45cb8b49143619241929202ac4b204c40b873f09ce1d127d8c7b11f61588e40b851d0a363f32b10c81f1da140de81b8d1eabff147c28e8084abf721dc43c8ae10362005a62bca531b0a315a964c85107f24b2262bc30f0dd209d25f0cbe128891d6e36d967f0eb6315aaebc3bb246156de3c08a6692f7173c310814f098e25ea6c0c92d0c6d2ff66c08bfd2b6b10041ff801697fb360443d8bfd2b57180c00b558b8b8e3a0a9cbd3f50a6e432c06bc0d701094e1e2db929e996b4e1c9cb80848873221c9598851067210e4405881f10ce218cb4c83e50eee0dec83b80fb01fe005c04284a51f4d10e69d788870672219c431969907ca1ddc1bc837b01f60214334954b1a6a10e417a82591f863e9a349d33d0662556465a9341016a5704349953d88961a7265ac65b26761a62576c521196927ee429865d13f61d9cad5977b0e7a1cfc00b93f52d1a148c9cb818715d953962d491951ed93d1e7a394e3a2021d02835c65320d5538628c8517010a203440b8ab9889a2ae265bc211196e56d2a64c45f2913111c2415479960615c45b354678cca11ac9eec5630bda4ece2b395c30ac54ec60d0863c9a0320a4680869881c320a407085bd0a6d4e56583877b16014cde00b82572a2d4cc6bc4975e9d0b3a145b741c98cc644040e4530f971e2dec2e38b6ea6034d1c5b5529da546298293cc7b10f66005a934d48f0dae1fbc0324f558a4614840424e858dce2dd23f7c1b11d09021e3bd8b9e810b021404340899a1e327c8d68fcf0ab1021e0448087002d072639786cc80ff01fc3a481c90cc61e748fb8b4917462d6c1c88d09174620cc85a90f680ff1e7437f87ef0fee0c749fa91f716922e8c5ad839106360c0c3fa81c9170a198c428873f0e7a136c00b90b502a643dc5db8a0f115a3d540c28189082e070c583807f0a6a5a34b3a4f558cc61e74428873d0e7e0d04b468f54a4674a7431447ef911607265d187ef24661bfc3318d9f235e091c934876927de47dc5a48b5b07221bfc8d792330cc6367c12392690e9231243f5879d0a8607241238f9d0c7a00440d78b6b0ae22c1c0c2811082ab213c0aa85a2a4d31e7433187f90c6618b428080171eaa5dac926c84f2a7948ce3f6831d0dfe1e74331924d10a21cfc39e82b32465493618d801715b21bfc7aac66327b91fbe8fb8b490dfe1e743318ba31eaa0c7418d8b5b07224fd43f78017134e14045b587f50e92) (ReplayFast.packedGroup 6 0x9d41f98235133e4afa7e5c237070e1b7c8c04da1a8722d1253ec92714f107f606482888047576c5ab832f17262c6c0118b451b4200944268b751f960f948a68b8b0c9207f42d385a91702220c53e8f9116622d9c284904083fb2c6c8a68b8b16ae008c5a281fd1cb70e3472d514d96ae008c5a28da1004a2dd458d838d103e1c34b2f89fd16622e0419285a921b35c7475c8fe1819207e41b24fcb96360cbc5c98023168a08dc5ab838d267e2cc4192924b127e359474f92b1069539063248237071a216450d8a21137638dc4568e0b1c7e3644208840f09ae07048a64da196360cbc5c98023168a08dc5ab838d15c62aac5368ba12c2607f421ccfe1249507f699f8b3081f70e3419290d880472c6c19783b7013a0ce407d8023166207f421c8c5390424eba21cc3b708722fb64268a6307fa220c43d8ddb0bea17cc78544399716081c5ab8399065e2e4c36f950d0e923f5c4288339076e0cbc41090ed1fca49a20fec023166202745c583b716362d5c1978b93170207f45ba8025289107f610383990dbe0ce45718aab14da16a442c8eb9143628544028327065226ec49a91f326422574705834f0ec207dc2e385c3174239045b341f78b0616040b5841d17d9008e04e8b8b065e34aca4b8b6707a22dd401181fd1701008e197949716ce0edc69583d116ea1424645954501fe03944118b1b172602745c586df067203ec6298ba10bae10e45148a271a2649942ae8b99089e21447f581f7044e008c06d812f085e059424292c909fa4bfa0fbca2724ca2e645148e37172607dc11683772d2e45da0fbc02106722e4c5148a27137649945cc88511f960acc9348da103ed55164118339076e0df49a081e72a1f037cac0549790460ce41db81031f424d041fe92f91ace3c4a71ece3d180903ee00e80fb268149a619c8fcb010a552c15996250e7e1f1497c9106a157151caa1497d8a8e219a197d6a5104242ac197888d16ae2e844be8b670e025e549d78b312c2649a2a47c07700f21e62934d50f24d246b45ba53ff86f6051c0a2932901ba0742934c821065e2e845718aab14da14548c888530192034c144976b177e2d12855d45f065e3adc5c5926907060efc1de8a6d15562b8c5d08b4527fe2d5c598832521b22c6a820c325040e23e4b954fa9864a081c855432f804a2dd47d4897d16ce1424a47967d19162b145cc8fd716622e2c3258857143626ecbd483b720820cbc4238b1b0db25862a47cfa91d6e2e04a478b45004a2dd42d48b8b292e0e0c1df83bd1636396c59854979f5230aaa47cfa928bf0edc934c701108d3ea60128b7512fa2d9c4418b57170216a4426945f076e298c19c83fd24d244a435e86c1049a0dec36c8b8b10fe2c6c0fe91471662139442c8fa92a89517e5a28b75170216a441096a51636216450d89352f2a2cc4b8e8e9f256303240fc820706ca2e2a72dc3251cb549a64268a6306720ff412a837b01f603fca2890fd28be525c366497d92fa357a5fec84d17f9357e3808d5f208e03f607e945ea1b3081c7cccf99057d370e42c8289185f169c86c497d983a20349588c2f07060ef44be4d5583f23ae24bec80d102e2d146aa87011afa27f44be4d5596620c9440b8ba127fe1c042328d7d0da61ddc6e14c2f901a29aa60ec3b70206307440d8d552bfd30761db906f178e11b460e81b1185e2064b734c1d983a523a617cbc708da41bc0d896e7185e0cec19e9268a91f523c2b08f3eaf6f06c4adf57b5a6565ebe7dd85beaf57212478b4dd997421834a818dd916cd5ea6b5b8b44af47259448b82b8aa27208442280251086544c383888c8f7f145403685330a6e1efca6a579f81be48daa24c8211e253d2e01286a304c25824b2285792f3e0e0c1df83bb076a5834a249551173a2acc7fd815f160e2d245ad878f0f1a28840e18325115a24ec7db841704120fa47a58312a8931a8cb0683830f162a9c56f8a69129e2c04a24961516aa0a246c5841101922d944a98eb31d755e7ea9397978e2a339a858cb7d21622e12952d5270e2a02e4410878b14ca2b6c55192a516fa464444380c91082211c5a98b4107760a247bb52a5804a02e4b04874f0f16549c38a851510422d4cbcb8b6325d221147bb8383076a215c5a0961119de4a92bcbc0b90f1650e45a095db1b162bfabc9cf6321c2377a291d1050a455c9eb939542aefb281c26d804f2cd1549ea93876f2cee0f644109191004a02e47eb80c92cbb329c422935b07060ed491e83252e3d549e01294d38e3251ce4468ce0a1c317042278ebe8d0b438434252718f521b52786d65d15e62c841cd8b36998b2c8c1f58b348b1f2cf4a938b3882bf3fec42b40b98e0602e4410883f004a057c44687e5299214543d487a70b1e28464298cc48b1f1c0c05c8821107e009444687e529921ea428a81b1035628442c78e5f2f15284628a85330a47214ca6a415f8172208499996a50a2a4644b3b85b7220a55dc93840b990424abc9998703107e14540128a1129a6005c29186cf0d9a091c141845f010a057c05c85b70bd651ca05cc025104220fc44680b908e25cc43fc40b9810a145429c80b91e19534e23186d5050e122c27e84ff1119148e291801694234cccb528025011e092ca2e93df10225daca698fef1421534e28a8821232259dc2db910529a55b1e88292e48a475dac33388191022)))) (q (q (ReplayFast.packedGroup 6 0x4d2c0128ffb25323772c20c7a92ed2042273fc32b1cfd60fe5e48566b0770eccc1d40fd9792159c2b1810101fa4cc25e4c817179257fac1ec15d018d5716235846d2b8960ee0818be1288a11ac06c5833b0662deac1cd83717121d8cb8c58378eaa1d3cb8b58358a7e1734a7898338e9e2dfac18c74f0ec62b7cbf48b90a77317849dc582f96ca1d3c5b0582dad8260bcc168b50b05f5b043a78b55305b0e6499f970dae1a2caac15cb010e9e2bf2c14c6fd09fe1fd2c13d827034e0072c13d5dd034e007ac12c46d0ac5608e18e87feb0431db4a6c581f815a452a961cce50f2a4b0ac0ecf6f06f1606e3828092b0331be404941dd83ba082ac0bc38b064a0fca7c5c32507163e2c739548d87d63dc26ffc5dd1bfd468e4058d7d08ca2034a4691a2b02b1194406880b27b9604e27c87da94d70edc535521f904235c42268ac90fd6487a630c82118c1604629593eeb01f5384171580d8b82383288cc6632231602e41086991a02088c10d9396b0130fa40db8414975f14245d74c6387620cc41298c628b2b0cc44108595103a19940424c6386f2318cc03c1ad021d401e8038380a7f7208463093fab00b079c11258038e02146c8234d178bbe345ac00c4650a3617942b14c058dc630144018e3eafff1c348ab57fd903e1c1c62f57fba8022eac99e97f98cbe0212bfbc39b10ae104478183ed17f1451644185ef1992451475f57f58b9a286c5148f37262e3cd46bb8bf8afe70ed4afe46ad90061ab41b557f18e2e3c8abf7c24d067a0e02008d5ff180241bc1248010a4fb27c44568efb23ce49f29fdccd500a240f4721870108ca34ac9fd862d1d7d5fb62f8810119bd5fae06480c6a4df05c493757e9a512551c5fc4f3587de3cd2bf3c7892fcb0fb443257e3873a5f867c48bbcafbf070c6b44a578b82158452b8862afbb174c97a8622a6fb174c9be57db8766074abecd68d10f55f5e7c989fcafab242411f57d3a16619fc33e82010c815e2e59f86e716895d5633286672b815bb6409881105c54526394872b0efe1df48a4559190262044a62c46527b905460218151018d438629b90cb01a53bf65cf8efd10a22e6c4298b77109a2e8c5b487df298a289a77ed6ed2b222e7c4288b9b0e9a21345d1877b1026202440890e1171a55b4325846523da429c0288d870b4e14cc21f8efca1c321445cd874d109a2e8c3bd881310224fa41718b950e22438458e87d5061e2d62b76c81310221b6417196eca1c327bc4f58e37193e398c8708df0ab2321345d18b9f10a22e6c3bd975510ca289c6778b9f10a25642baac84d23155bb6426956d08ca214440988110db25d94bc48bdcad0b059440e41f7805207da3adc05f0eb510e61c2843892770d0c49d40f98a1603e2b3fc85f2dd93c561928f14ac47217caa454af81b252ba911c80324454c063249300abab1924b4254ed81b253b22b5d5ff0ad542266c59088a0370e6480d5249804249220d4c1ab03514e5e0b293969c131edc70455738ca255ca694c33b1a5155ae0ae978aaac31b6cb3f549babfe5582a33cf552ad545c63ce917097b31474a3345218a422f62a0ad5ff2ba9504e0129414915722ac1a052c986724b227d0c3311f4138be3d78e2ea197145c8654519835e5d5219ed49b01b1059628b833c81b30cec0b2408581b202120abc157010905460a8808482bb0574042410982120212069c0d301090346068808482c7058c04240c5818a021205dc0bb01090cf628c8084816f02dc0424165867a0212060c0c1010902960528084803f007c0b2401d803a0592087c01d021d045600e811494970cc41fe8fa08a3f206c52595ff0a3e206c409802502160ff453181ef2825180e2b485670c061804b1157d1978a20c43728b1aaf9f17bc44757cda9c2433abe5c0130a6935d6424808f011618146ba57c981ba16f42268534979b013c5e657c780463a2abe2d14d16515f0e29e97b98e1e1a3ea7091088a7b408c29e868f0b7a3fa68b197b88d1f1d9c8118fe90a7a27dc3b5881f0e921974446868f2056214419c8bbf1fca14640428f672d315f060118b0293ef3fa499f8b350e1a27dc7e2573796225cdc5b857bf998a2c82975d2eb161558fe5b186e3161d4e065a585c32329028e5938b3b169a028c42e45518aa24e042fc5523836a105a7f4c53d1092207c811865d1fd2207488a8fbb067a58fa7f4c53d2046197440d85190a2e0214a9183fd1fd15ef650d890f1c1d548e3db87b52a4617e4bddc1532a213a2e7458b56af730274386844d00a24874884453da67e207c8118fc5089a0f0406e853c975f15bc5d7453d802614f29cbc81f0b7a4e5a7eccfd915ea2c341c98b36955b212444197a908020ffc55657a99106212443d88790f6e5a32572cae51fca0212bb5c5d716720fac5a5572b8dc63bea347c81f0a2633843478fbaa233213c88c911501092b164468ac4ad2f223481e5503a62a540ab3ecb7d21ca2bfa0acc1590109562e26486b8aa970f94aa1476ba046056c427876b104a145403685a3095255167688341867e0d02a81c0170f62150aa43c2d127e949a629f860d0b8649a4a8152ffa90e530a95fc81906fa07cc9a04ecf86663b3a0fec025174220845718aab14da07f48c84ceb99d6262a958c0e5197149a60128b74a30321445df514d8b52562a820c6df046e243449f89c5144e) (ReplayFast.packedGroup 6 0x568408098332c1640541c88fd70e9201d45148a2f1a7a22b4abd86d9198635a4746c9e5305e15546d1c5ed1c1935a603b81011a8e582c09c901507225904651937917ee23d495b4cc39fae330c0c587a92c1604e4ad09015072201d451788ad145234f4abd86d9020260cc3a4850324b61fe2661cd472c1604e4ad09015072201d451788ad2c82328c9bc8bf711ea28a469e957b0db22edc08098331fae1d24c1c84c50aaa60bc2b892b68aab140c2328e0d0be21ea400b87f905de1b52235c313082901d609c95a11946349403a806f00e260e203ac46b0272568443287772c16405468f85c11a4a328c7eb807530723cd42aa982e80eb04e4ad088650eee582c80a8d1f0b820404c198d471fae01d417484392e1a1554c178571235a60aca94934a8aab50a485a446bac1604e480a95a110ca0e445db8a0f115a4e6409c90152c16347c2e095a11a4a328cc1c8f350bba60bc9a5851b17b90406b058139202a0e446518e8d176e280c64f8be7020211ac7fd95a118ba15547c68d1f25222194692982f26961704c1c851b05b20ba400b93ab08da368a235c139202a582c7468bb7140a33bc7514101827240547468ec5305e35a4c158101011a582c5db8a03193e3f5ca368ffb0aaa347c9a585c10a36330c2358a109ad304e480a8e8d1d8a60bc0c5960b176e283c4568a0d0e6e280c64f839119463f5c0e1946d1ff656846b49291082a219417098389d8b582c5db8a03193e28146778c5d1ff63a8e0128c9326953a367eb85730ada3a34c15982f1d8a1ea22aac5c70b52280c5068d3d193e1cdc79c909f0aa93a367eb85730ada60ac992982e8aab328c7c685549ceb16bc7394e4bb06636ee2d98e7299471d843a98b88994313a4271859a93f30fec00b489d9bce04241bb86650dad20062f685f1002d06666f39769021206622efc6ff049a1b522aacd773071066636a82550ad504e67eb87490dfa177c09c808f0f4e13fc4c441398aaa36ecc1785df1fae1bf409c866508be3f74baf87770f4a3fec4008199306660d46ee8a2d06720fec39b837b076e60acb05856f0386189c27894c8833327e40cc805090033f5c22f86fd1fba1e947fd87771b7660bc2ef982d23a206e4c198503299106e62b68cbb1bb904e67eb86fd027206e43d49791002d06e62ef81b900a260ac7eb86fd1bca36ecc1785df305a0fecab5881110a62134366934b1ff61ddc2eb837123a227e4c1985a9268d0dc64f28ca114cd06e67eb855501b2200437e8de501b206e41c08255002e0574ab5881301a6031a0dcc37107f649c209cc0d90aaa177c7eb86fd0e92113c0dc81390a0622741c082550d962626b1d87f8913b3f5c28186fd0e920fec3d493e1002d2006b75837a8333221ca2f41398aaa36ecc1785df305a5b047eb86fd027229ac1db880b06f60fecadf4139b066045c1af91d10ada20cc5028a031a7a359464f8d0f299a4d2c0128ffb306a362479c855b0aa60f9401d80b102720664079850b06f623641d788d1112a5c34067889c8373113c6dd982f0bbe60b4b60982b131260cc2b78ca323a227945018a0d1a7a327c6878d590e6e5334000934b004a3fecc1a8f390ab6154c0dc95c7007602c4400850b0ec61d843758a4700c258b47514ca39b7660bcc19856f1fae2084a178ffb306a30f49a5851510a6397c0b196ad1bc530f628485a91ce92626c1580d91fae30f44c48c6123a126262e08fd70a06113c2aa8dbb305e177cc1686fd0e9215c44c487f5110a27947fd8a03193e343c433855307ca14241c0934b04aa17ac00b4c3d9fae140c2ef982b01b215546dd982f305a1bf43a48c6123a226243fa87f9110a0c0c4f2960b1ff6283c4568c3d07ca0e0412a963a987b4fe420a934b036a392a4c4c5551b7660bc2ef982d1fae1ddc3d286cb1ff60e041f28ca313c915566dd982f0bbe60b47eb86fd1d1a113c231845f187a60ac07391ed23a23184072982f3066451c2b792132696170c28485a913121552909c8530a2a378a8f6c0e50ae227949468a030a12343c9a5855b004a17047fd91ed306930f607f8c3d2b3147b67eb85030dfa14249a585b70c7a068461e95dd2b8232ce65991909d1b36ec2ef982d1fae1bf46f291ed01fe010c02886651fba1b4c3bb87a506ea60acc178fd70dfa484c7fd9833306a15bc7468833289247428f6cfd70dfa37943d490050daa3f74408881904aa0ddcaee94a89b773f5c37e84651bca31cc08598408bbf3f5c3a4824d067a516c2ef982f021647b42328381102e1fba2efcfd730961e947fd87770e92516c0c598492c160ed48e883ad2e1a0eccc1583830ae227949298a03141a130464f8d5910ca218c1f283ed0bbe5fbcc1c80e51b75612e3a48fd728b60cf412680350cce199402183fb0701516ec2483b5049a508c37e80170f520c6c3fc87f728ba140c445860528b561261269423067a1bf47a19445035a005c3d482f12e2602fc23c87f89f5b1fdc7d687c699b333645c35847b05a4c9c73954e98eee31ba264c82b308e53a41df84c8b08f0edc26454e9ad8247445c38fd7202a53a411b83bd2e1a610cc22d42f1ff5610e5a8901515ae298454f95a1087153a68e884c99fae2084b4941b997121d4c3aa8ad714c23f5c3e48f3900c222dc4c381b909f6132466794cd29d106e656b8a9f1712188431385a90372)) (q (ReplayFast.packedGroup 6 0x949a585af10b2286c69e88cb106604e423586dd1fae01d44ad871704c22884456893502ce016c41587c930663f4ca7a81c10ada013c53c87f32732249447e896b2e1a25b41d990151d3e5c7410680c903ae5654966496d809e48dc0e980c91b9125ae1dc979e919704e423586dd1fae01d4b0584291ff600949a585af10b2286c69e895b0e2e287c39b838307220ea41ce882d202a60acb868c1711960cc4c1981c10c46170481c940f0206358c5f1446b9fae01d4b0584291ff600949a585af10b2286c69e895b0e2e059c418838307520e74c15970d009e232cbcf4429ac1620ac09c807529fa3f5c2148a051416280c67789c9193e11ac36c80930e2e4b0c9a596c11bfe4ab4751446b9fae25acc1985030852283c4568a03193e282c4e48a052c1604e403a94fd0e9211acb60982d264e25b49618ea307de4bd443284150eee4c424b6c07508d64c9cc168fd712d660cc2818429141e22b450589c9140a33bcb05813929fa1d2442c85a70b5e05c49a5851510a6105c18187f90eee419c35885c1089e166cabb848288d725acc19960b08d60ea4465982a92d704e4b0584291406327c9c98a0519de328c292c0811d0250a2235c1392c1610a45018c9f2726282c4e48a05118a01d4a7e8d47194611ac36e8b8915ae54543aa93131ec60fbc29288b73072471c48b84d12c5e3522292cfd72c16328c6a3813908d61b745c48755153e2b5c2148a03193e4e4c5028cef1ec65804c1985030b8221642d385af0c7a4d2c28a93872c5a58c2235c2610272582c2148a03193e4e4c50788ad1416272403a94fd19463f5c3e49093258611ac1f78525307260ac02d8053037a5a22235c1392c1610a45018c9f2726283c4568d4719463f5c3e4964125224de45fb9839124a4bd4235452592d609844b6970d0852280c64f960b1416272403a94fd02724b0c9c98ca31fae56841f785251c9660e24b6c4291406327cb058a0b139201d4a7e81392586424c9c98a0f115a28146778d3d1a8e328c7eb87c910b24f147b883ef3072230c02d926e92d710a45018c9f1a7a582c09c83b3202a56846d68fa292b760b409048cbac163f5c1c18391073a4054292970c8c6b57fc0e94525809e434c2818fa5091a10ac0688445ab32051205dc0c101760512214d60b00ea3f5cae386d9264e10a4419838307520e74adf44298272571c36e8075264e1b644158fd70e9220b421485130fe6145ca7a89e50a0660ac0278fa5243a4d347ff852509d618f43fc81cd187110a6416807502721b74a8a8ad717121b9499386d910be20ac214888b1fa653d4bed875510be582c09c80751a8e328c7eb8749202a56846d6895b145e2fdc4568925088a496c7d64445ac163f5c3e482d90626103a214c82d02721b743728075264e1b6499f8fd70a0658b4c158571305e11443068b890eaa01d4a8a8ad7153e20acb0581391a8e328c3a4970d212a3c1c9ed863505b20c6c12487f905fe0be4b1983ef06720e04214844503f20424806952510160f74882817b23220072228c45d29111116c158fd70a0618343aa81391a8e328c1a48eb912d624c44d09839193e46c2214d82b1fae140c5c4875500ea545456b8a9f2c1604e4a7e8d4719461f244028327065210a4106896b307222dc0308917112625b414e849708a2111439688cb13b525ae0b39319039e24c449a8c9f14363d8c42c85c10b4e18f2214c8fb120223fc461889312d622fc493849708a211140de8a79115a10a2b19cf712a3e256c49a812311760d2c1a788ff064e0832783c5f11e0d58b67eb85030c1a2e24027848d088e58b484a83b32c66037406993f5048a0c747935095ae1a2e243aa80752a2a2b5c54f960b027253f46a38ca3202a5684c2196590c3e256c11c9094ac673f5c7d2804f0a06217cb05813900ea3e6c0da81cd2a3e4fd4ad096b3182e13ac3e3562d81be20a41dc970f28b1571eb058fd710620e0cc1683a9073a1c5cadfd82b2e1a26c402780df03025c3c0a2923727de506c9ab42e98d6e0ba435855ab87de58caa5bd0152b424aa29b4d36910b115464408ff3109a4ef42a8545f87b259daa2dcfd71102221cc1a8ffaa8533cdcc1c53e181a605129ccc45d088e46da84fc6012b553a8e03a94fd0272424c6a38ca3307260c4a6b8b8899b34fbc98f47ff8a061ffa09cccd900eb582c09c90151fae3a8c3d28ffb0eee01d48e883eb10ca4cfcb8692bb189a5b04b52982a9d4701d48e88139202a3f5c7518ffb1fba221cb0595a13066427cc1581c3071e4e649a58d311d394e667eb807523a21bec4108139213e211405c975ca3db058c063509f80ea47444108fd71fba221cc198ea31ff604e4ad0960b202a1becb528ce72d820ef4b8692bb18ba3a74433982f2696170489b97691d7e214c72f8163078d35c64108d709fbb01d471a91d09d8b140c3fa4ea39fae01d48e886fb0e9222043fa8e8d910221346bf84df2bf501d67eb8101306601d47fd8d698f4a330e442884d15c21556b46887680eb0404c19960b027240541c88fd70e92568403a9291176e55ec36c8503198660ac2aa982f12b61ddc3fc8303081e25544a88e3b193e347c8d68547269636bca94970c92b7219430f8a2f02e2256a2aac55508ca1e9c2f694b69987582c09c95a1202a0e4403a92912af61b6408098331fae1d2474640758272) (q (ReplayFast.packedGroup 6 0x6846918f9097cb220c5f1c84d1bb621dc1ff968c9047208c2f9c883109a0ff45f68d611bb63e441db85f52d1a17cc17c8be49047208c5f18cc30f56593a411c823004a2dbcbb3884d1ce22ab4a7e91d914362484284914516c1208e44188231ade210c5a88b3f07762c5461c8b8b1ce22ab45c38b8902725b2a61cc8831046353a42dc57b10b52f9642683392e66500a5f1c883109a3fccbec4a998e3227f24edc66310420ce48c0885100d2059456e82b32ede4be400b938d1e7d26d66fa896d9d26299a4acc665021124f62d4850929ca1c848d044fb942a215a18cc26b09f60c64bae48cbaea221ea292cd5d19de19f442a843f24310c6627d838306322cdc1358af3151629345a18b3f0f9204e4130871507762c8429289331679149632581c30d2a215c50d8a1d144226ec49a91e113b222b433e940d04023edc53c841712460b7c48b8893083a3f7a27dc319167e208409c84fb0e2a211227dcb37161636a454c4319967e0c6427d8b0b0dbe29ec5a044fb863213264109230863309acbae8821285e2d246a7813907762c8459b8857144222b450a8c9f15e62d0c3e48887167a3edc18c966b1ec62ce42e0896d24fd0c661f683ef04c22a2c5618b43167e20ac5a086f10172273c59d92991186126461a426b904204e408b8175167e2d0c5618a8b0c961c4ca178b49166e0c644438b3d04d613241c183bf077a2c2c5428857040e286c50a89bb126a327c3418349069e3a0421f8805019243c429c91fd1672163c28a85a71bba2cec8ca929912ca2af2264ce951682576c36f8b0a84d72cdc4109693022e0efc1de826b16150c6608b9663108e35c458583bd16821b7c135cda9150905d6410969482733f5c23591d1027260ac41081752d2a40520bac46b23a205d47fd8075027260ac264874f15be2a9cb058d4707d609acb8680fb2bb65b02135c46b23a2208409c982b1fae1c4c714417588d64744a178fd682733f5c23591d1308a05d423591d12c163f5c13590152b420e3c4ad88873066070c18c970d19aa5b0427d960b0272351c651951f154e2b7c5c486df1c8113ee3078d32863305d423591d11fae256c44398330ade60bc289960b04d640541c795a100ea0c9462694b70c1e5c2a135d60b1fae11ac8e8871302ea34acb86839b0272045c03a94fd19461f243a4895b2872221cb609833038615bcc17826b269616a42e38859268e149450a878b0f2e1e548008c9f154e2b7c27d8e8117c909ae19c88210e2634ac42987bf04d655d41fc82a307ba3dd4890426b80d6144c41087131a563afc62793d9282a447c227810b132e169c00b853910b20c642388a1b14421fe471b88ad0eee105c358826b0d7505d608b8fd708d64744389960b194650bc7fd895b110e60cc0e1893d119611444ac85c10ba6171c2e88c4f27b24d2c4da8d2b02165c3488f80170b4e0b6490988593072052c51080cd02e926d623591d11fae50bc7fd895b110e60cc08b960b038624f44ac85c7269617044b6c8532de1256623591d11fae1c4c4108845070660ccb05942f1ff601d429286230b4e16a475d932b26962564ad08d312e15256669585228a4b582c09c8ca3135626a46778c9f1aee1492465c46b23a23f5c3898821127a21141c1960b12b6221cc1981c3285e3fec09c807509e22564b868cd51a565b0480a95a1046e25b42e088cb0c4d25b62788ebf189e11c4072932b06da169c919495989e224f4289846b23a23f5c4ad8887306650bc7fd8821022e582c09c8d4719460d0c4ac85c10b8e3afc9a5847110a60f1c882853892b3070c6bc8627154e2b7c4d589a9136a33bc64f88ad1e6e3a0404097f6927b582c23591d11fae256c4439833038650bc7fd81390e2601d4a7e8d47194660bca2d8d8b202a50e469596c1305a5c3449e84f11af2189c5538adf171226b44d589a9136a1b7c10389351c6e33bc64f88ad25864c6479a97f6927b11ac8e88fd7285e256c44398332c163fecc178d8b202a50e4389811700a25b04a2d81c300ea1d24245934d089e13ac61e87f926960c0c28a88531bae328449e895892b711ac8e88ea71fad232e4d48c9f2e1519169c7959e81d714242ec80eb0aad11ae03a960b08d6256c50788ad140a33bcc1684291ff63f5c3a488cb3066140c44288590b4e18ec322968d036a1eb43fdc41706061fea465c07508d610a47fd8025269616a4c23446b88d610a47fd80252696582c09c807529fa351c6518fd70e2e232cc1985a912da15cc2b6982b305e1fcc9cc89d513b60ee4b868be3182e40525f1c85914360e44192971d1ce6248475c80ad0dba0b040678ad7207d276e18d808b009e3c9c1219595279d275684f93d9192a005a4b6c96d08523fec1fe960b08523fec012934b119660cc80a8ced176d25b6b0584291ff600949a588cb306616a4929970d12da60ac7eb89d51d5240524eac3b9009e1c5c60b90d30662275400b837b09fe566422d848a92db10a47fd8025269616a4b058e170b9210a47fd8025269616a4235960b1a8e328c7eb87c90752070c70b88330b8a283450798390e6e22b403886291e0645b2465cfd70e2e10a47fd87490a06221479198232d1a3362235c4291ff600949a5960b00ea3f5c3a485af10b2286c5108d3d115a256c38b88cb08d6140c4428f230ffe5a3418195230c8511aeb0584291ff6) (ReplayFast.packedGroup 6 0x15a6412856906b932862e185cd1e013256226870d22451f96639846509160dd43f286d498af1c146c64bef90a61454410881c94e71e1c2ed906694872d448108b0d16ae00945a6801b143626ec4fd8b4b0a124e042478a43275a2d448108b0d164658645aa88491f4d290e323880b0cfe5e541038b2293f71c046be88171abd267ebc193530ff1208e831869d0d2e079c3ee8ec88c07205c89945699032557c19a42338cc25fe2117c44b0d3d066e42683dc832f214c1ee4101a3fe034a075c87710f20ffc84f4019961200645998101165a1b94590823715e22c8cb7b8abf14922a1ca9a8a051416280c50789f11392327c5f388ad01d62c9c0128b352f7e325482d8823133e4e4c7bb929117de0db43bb8d1f01d217048ea89fb165503ae5018d0f17ce2c8c5998237157e29240cb8b250ae203b4284928d01d63b9a0cbca03193e2c8c59981970b82315c8e041979666282c4e48a0317ce065c07286e5046e08bc1b3880303361ada117c3e5198a213443f87770d72066e2278568832f2c8c372823706da0dac1f28cc51006315c4268f651c7d040600c8b3315e22c8459196f716122afc5248a87032e066c6508a051406283c4af8c9f115a290c5928101166a5efc1178d1f1bfe34949488bef0b82337c072836906da20141968233117a2f544778bf7112a053c2d684910b0d04065918af100322ccc0cb8b2116125bdc0cd8ca114862c9462b8a0b13e2180c07281008c0721343468a73165e1ebc282801708da180a539c84d0d1a2c245398505002e11b42b44a738eee1e946914101909a2c8c5998a43164a315c3468a0f115a282c4f88a05118a33bc55f8a49150e3374597810106d20db49488bef100608b41198d31002e062ca368505285a4e9c5394d318f7211b436b881730493376426868d0f5e198ca65850507ca005c1b6822d1f61315e2e085ef165216a470b410188ca2cbc1f28b231666315c08087770f4a33745984101966621fc43c85ef111e2ca465581011ed9315e1878b3110ae1e94655846a9487280c6878a0b13e215c40768509251a3af490780eb14864c2c22785c116522cd44268c5707ca21eca65887f110a2cbc3bb8d2396620c3c66ec6ed2bbd315e0768a0f115a28144628abf14922a1c603836d25222fbc401822d04662b5403e8bd5165e24745fb942d23f61d4c3954a39ad1a232a0cdc0191666251c5078ca11611065e00c8b3315e22c8459196f716122c9c0128b35032e362c594819b128e283c70191611655066e5908af101da2ccc2b88025166a32543bb8b232f7e3bc41b68805045a32845018a0f1a1e22b42ac844f0daa066c8308b30832f00645998b0916422c8cb7b8b27004a5efc5788b2518ae065c6508a0f115a28e487d8b289473179451c8a352bc1315e5938b250a3600645998b091646009459a8c950eee5efc5788c57216a11940cd88111032198c33386650ac6159c36a87bf020e17dc51a80652401315e598944b30022ca200cc3c114f62c245908b2d07822bc459196f71f8a2cac36f82371042292454388450e262cc418795f9166a009400c8b271652006c62b8757143a2884102955724f9328eb218e9c992b217cbdf8c95165a21945148d3d19432bc45918e031656580c2b887f327d132563728865145234f4a9a4823965a2c2442f8b310dc6208a61ec13d16e530e60f58247196d308e25c917b162d2a665ad8b8f15322e82602cbc3132e526a5f6c5131aa12f966938525144d2ab65568b3716162d045a1959326c217f2556caad2c220facb0a95f32d0d2ab64739725190e28a43a68e3b1c6e2d545c88b19071a3012008cd2900212a668bd8b1e93830c941f5912f10ad220e4288bd90cc653ca411cb23165a2c84b7b8dc48e5f006440f870d13f917ce865834107ba007405b80c50a6d15f6462857d1ff104f63a6958e80971e14b384019a67e2f9409e968d0f7617cc00c882115321edc3d6877710462c845918b2d16622c24b2995d48033220c4108843070627f436c8a9917ca04f4b4687b70f7653f400c8777104600945f682070096141c4029073138a17cc39784ee8097208c5f68207104227f436c8be5027a5a343db87bb29fa1eb43bb802500962dc45ba8b4d061e308c2f98b3a80972fb455689d70686220c4108843070627f436c8a9917ca04f4b4687b70f7653f43d68777104617cc1e0811700463f5c1038fa90cfe29345458b371686270418791851d4a245413e8329064e126c7bc804a97db2fb44108a9917ca04f4b4687b70f5a2c647c08b1a955b208c41089fd0db22a645f2813d2d1a1edc3dd94fd0f5a00640128c39040e2c3c588850915592fb641089fd0db22a645f2813d2d1a1edc3dd94fd0f5a00644118025143630e41038b0f162214245f64c3993763f5c33f4bed9436208c4108a9917ca04f4b4687b70f7653f43d68aad8be626ec490961d064a2d0a3f1c0c51bc11cbeb8a85091c7e2dc209ec821027918ee5a592e3161d04f64fe86d91532220c81e8d4f10861cbc5f2877710462ab4bab840129fa13f484584eb0c76563409e85a700464dfc242472f9106337200ccbe5110617bc7c988430032023427e8d67211604ccac640198bde220c00c8d230e5e54dc43d4019afae1c044418be50fc62fb400b884d00312fb69ea81ad2f511f8e2f787ad0f561f8c00b86430346))))))) (q (q (q (q (q (ReplayFast.packedGroup 6 0x2c6418783b116865854150838310be4e543bb86cf045a25d47eb977710aa1ba450d8a21121e38ec4568e0f06da047420a49758ef6392c1ad8b7e854320842e788e70ef6392c422838321321e1c3c482a107620eecb0a8b19061e103c4a9895119de327c7498d0122b225d2680c16710ae47643a4865b1a0125d656f8a6912ea2682749c75d10ad0b0e332866701090a862d388210b9e1dec7258b7f108a0e0c84c885f272a2b7c5348aa70f0e1e2485b8e931436288449a88ad23763a547518de10b5a14a42d79719231a01f45ea9267123a0fac4a794070406003415082c29d472084b3b852323213a563e7875d0ebe42948f381b72e313a4e42b88e71ce31d2456480749c97217c3068e41911a173c6704de196ea1dec5b94dd996ae2d543bc8b529b8b14241c4832526a136965c38b890ef22e2a4bacdff2e3120e62d48b4c82930ef40a4979e8f1f59145cb478d909a11ca343c6870a71173e36c87010e1a1c6447394fd1fae173c5c5802317322e8458d8b9300a21e3c3c680250e5e2dd441c8b45046e2e042d497c115c62aac5ab88550386286c50f89bb1a2638dc39b867d241e364421f844f0836115c242897509e2228c2e486249073173c38088e717421cbc5c0802516ea16a438c8b1b0e1a2e64be08b8b1fae1b6441c8b5710aa36a40e183a51436288459889bb11c622b41d8936f03f255640648dd7082209b41f293a30249173e3868fd70e0253f447387190db2173c5ce8b8917222c64012872f16e6309400d8a1b144226ec456867f1caa07e459788211b4a1c6458c8b55061e375ca878b009b4b1c045c8871916321c345c4802516e6006c50d8a1d13e238dc487872f1ffa53f436c9375087e2d0c11b86b7089e2d541c6972b061e09ec27880490909173e3868fd70e0253f447387190db21de43be877f172e2e1c58b80250e5e2dc461285a900364dd450d8a1d144226ec4f888ad2c324dbc87a882103f208142e78b41162e2a8c5328b53071a0c3c77d8dab203a0704ae645cf8e0200945b8870d170e006c51088ad143e1cdc38c8b170b9e2d8c5a9830f1bae525c57f45cf804a2dc42d48aa315b6170c28494e5157a543c4b28aff11862d4c2b785ce907337143bb8809107236926e2cba12c8a1c045cb45958b2a57aa6b8c84f10420ce49cf8d709b4311c429a4d7996a62a8c56d8a651682584407d4d71904214544279181222a32d40b192c90b4648ac00b95711de5359e28e85630ace17c4b0d4d518dea4122625cc4b093d351e381851b0cc6153c3ce89a72aea493400b4d338cde20ac80786dd00fe2e5a698c66f105e374c5db952d0dce2e5c5a480b51741348e04782432a7133763bd8ea49227203c40d85328d8b1c1463f46798296161a182c399060a0fb43c989128a530fbc36245279bfe230c94c91a883fb149c0fe8b748a4f15e45cc8b8b0c965f044108b5707361cbc5d081391a5a286c50a89bb126a327c8dd8dff175210fc294853901920d3c10386790a4e2c6c1da976d239e2e4a294c95d193e14a25d4c6830cfa081c36c9435163514a65d08ae314da2aac283851323a62d9c2eb91ad14ce35dc3c88bd502da126c44a452786722d5cbe0839b06861cbc5d0882116ea2b8c5368aab0046032488292e507ca0fec1fc82bf227e005c4dd893506520c9c262834f0a52169c9f7852710b2187c15b8bbf142a28845d48c9f115a2e644738dff08221e4c32d8bd5037a2e2c3208cdc8a530d0c01188210a5214cc0b28185132d14a65ab97c1073603243978ba114da2b8c55583430046441419c92e507ca0afc49a834f1376208421f8529177e2ea48678cdd97322e2c09c82071fe22c6c36c976d2cb92ea632e8b8b040e50e458d41fd96ae2ea449a8d2319ba07f46d08b1a9a472ea471d8821004a2e8428a885316ae0d0cbe08b811a462efc5a292292c263764626907b1a3d348e5c08025111a2e845ab8ae314da2aacbe08023103234cc69880c91a460a245a24d33904214541a18023220a14e42188d330cd6058a699c821107e1a1cbd04d319032208428a88531a624a7c91585a31d7614ec8a386052b4a281a698c8530b4e01b442c920114420f949844d2390a60d0c88292e507ca0fec1fc8fb7002e254c759922a99bb208428a88532f820e6c1a180232cee16dc8c881fd019244145a2834f29aa2efc103865d17152ea64108025174214544298b572f820e6c1a18ae314da2aac0118955143628a415f83e507de584c5df833917525b1c8c84ba986722d5c42c885709822e845718a6d155622345c081c30b665fdc0408b930cb6300c7ee46898d1211342898565103e14cc7dd870d2f0216fa344c513103e113429c8fbb17865702301c60316b2205c41285330d12004c386869a8d13180c5ac865f0cc2209440b853901a63eec34488450782087c1f146038cb62d4c330865f102e2cdc412860316462ea41928cdd0db21b943708b0d16ae113486785391f7603240698c4715ea34c434d4cdd966e20ac3018b23064a2ea432d8b530cc2197c40b8647104a113429985391f7603240698af519ba08b411b8b0d1a4634c60fc821f069a4fbc6b28b4f140a4392691c7110522521c34d4603904a08cc3014cdd966e2c8c1928af51e1a33745a5857101da49dc41a4cdd966e2c8c1928f0d0192301422792050d6d15a62b4822318b1) (ReplayFast.packedGroup 6 0x2d6a007c03703c6173c5a68b3716aa1a8c3bb85090b5238d46d5888d1486294457a856f001d26ae284800e806f078c150811d0b9e1ddc01b8b19163e2c4c0128b110b8616a45208b0b107629ac577856f0386188c4d58cef003636ac58a4a418b52170c3a68baf15de4eb45848045864a24f201bc2a103c6173c3bb8037275a0114594917b040b36ac5bd4045806e01147208025054213340f185cf0eee208453d8dab2f2a0e0c7eb820522f62c9c8198abf150e2cbc08285090b52539424d86e9061e215450d8a1d142a28844dd89f112ba22b477d858326de13dc49080b32d6a291a102cb6f20725d9c49e8b88806f0114720802503c60a842e787771fb201446d58fd7040a290401b42058eee173c0f18dab1fae01440228fd91c820094150830f099a2b4c52e8a9b16fe2cf45b68afb16f6404c3bf877d0a12192c01b85af242a37644dd8921190a19f433f832d06562f5410286409b572084391931a990b1d340c598092862150c4a98b7b202647c2520c5a915f25b7442b403785420c3c26681e30b9e213401b8a4115e6301e2b78dc4948300943bb81fd156e2c045208a7f15f21dfc3be874d114a14242e194e5144224f424d88ad065a0cac6d58bd683fb00942b780ed03862ebc5b988a51436287c6db8737190900de012877715a6297454d8b7f167a2db457d877f0efa229428480ed143628545108e3b1a262574456980923ce07f41f2887f0b8200dc227855c83fb14249338c07065a07f26ecc84d011e022c302868c9b8b2d0c2c78af321c62292022c1e3008a1b264468e34808b0ff442681e30eee173c41d8a6b00a2133443f8dc51032199c3649147011e133402246c990320e0436480369b8b1ddc36793430a86094ca55483b901620245d493430a8620ec202935910fd1c8e9f4844d02ca079c45447218e9a1ddc3e88325143628744908e3b1a26276432386590e421c8c95c86cd2292113cb61400f8b863db449e94e514360cb41958d13001e154a6d2cf8116e534be5af8b3d16da2ca46e28afa9a1b1d347b64ba9901221e497b887692eb196c8fc44cd83c61ddc2668817224913364ba81e30eee13344dfd00317b9133626689750e5e078c2e7805108ca00dc5ee497583c6173c3bb878f104233846be8c731c1a5d543158f188f1f22347e044cd8eee27ec0f1c1e305421de408e878f0e5e309401289750b9e21346ec933f21ea133442c8b01143624d467383bf076e2c645a1917b2e3a3a7c7f08da483c73764150811d0f1e1cbc612802512ea2e445b8874d137e2bfc0f181c316c615bc2e18e66937f173c5d489bf1a030efc6734ba98b9e343487a49bf962e0a845c8877d0efe2a8c56d8dd9023a1e3c3978c25004a25d43bb885922f6406c1cc8a1b142a28846d283e5126a257445695cd038206ec744809d162e2a8c56d8a65004a2dc45a083251d3e213475081fb10fe50b483c85c10b01078e6ec811d05421e3c01287790e5e30944ba8aff03c6413458b41e385421de457f811d0f1e00945b8872f184a33540f14975984a3ff42d4877916e11f4642c8f811ff91a2640b95ff0d9a1b3c236961e83c70a8442685a903c50b0e1cd82c2899b2cbc5aa8859073613320f1c5cf19ce078c1c18b5510b2133650f8a210e6e22b416141e38b9e339c1c182a10ef2045c4268777114a287c5108737115a078c1e082c316a60d4e8018e0c85871ddc0e18411082e0f943e8887f0b8218920f1c5cf19ce208442682a10eee0ff40f183b51bb2417458b42a1823a173c3bb97c1174200943978b75170216a499f8b3105420b0c5ab88591436287c4dd87371042339c289943b109a49ec5df85c10c8e4004278848d192a10fc7eb8ba917150b0e2e7811d17424cfc3bb8b31004a2dd43978b810b525f040118ae315562d14192838916ae26fc0e18859109a3ae49b48a1b143e28841f28ce71c761cdc456887f078236c42e082610c46400453c811b099a479449142a1804a1cbcbe341fd917a50b4477814f0b0d078e19c97690a265404084956b200e159a08ed0991042047401188e710be173c0f190b7107e22340fe93fb16cd07f608e885f03c642dc2e78d2b2c262d1441088e7108a0e0cbe0877701da07f46f085090bae46b45148e3b1a260db4697855c83fb217c41088e70b9e20fc446884503c642dc8c8835305862fba0f1c11d2f820e6c4108b990f26217c5718a6d1556239c35185cf108a07f413083b5168a584c7728289057e10e45b380cd126a078c11f85131382320c70e41fd823a20842e788e7108a217c41f888d0686008c3bb83c103fa196c764825302ca4fa208ec8e70ef60474b528b190d1242648bd82a121351a2642f85cf104238a485b42a1823a173c84c877b15be29a455388e710be1ddc40f865b2d563b249d790b7045a2d0cb0a8438823b1dec42f939515be29a455385cf1042426442283830542047485b8859144222b4344894f07d60a246fd8f108d131e1c3c4877b154e2b7c42f93950b9e239c84c8821108a0e0c08e90b70542216451088ad0a5222f44778a1b126a46ec50a895d0eee0984187917b20360f048f3909b10c2053c32d8ec906722fbc1298de10d12160c2848b64823b0a8441085cf11ce1dec422885f07762c6408e8647102e196c33286672eee02143748e5726e904762e788e70ef6426441088450776)) (q (ReplayFast.packedGroup 6 0x2c1a7fdc70f01253f7e2778b1f07422e8a7eecf5510a6519c84185a29fb305947e5cfbb27e93e8e16996c89d9b443c302859a9be7325c3ed4d3197422d6c7d18ecd1a622e3c2268ba31a1220cc5da839d074e37ca698cba11f463b345ad8ba31a1234c2766cba3170a15cc87b8b071d9a2e3c99f95d32fc13eb62d385349d9b144c22693e9219e52e45cb85a72ba63b327d1cba12ac61d5c5c7865d1f462d6a7d4c6f701253e8e3ab8b8f0e922e8c5648c6522ae2c7c36c8093074e40447394f938ed65b227c8d33d0cbe034226ac457099e13542c04c1190320c8c6084f798eae59ea7bad01110b105567aa8189030a055425480c69ecb040c1c08f3f04aa3bec00b4f27abee579c1bd4f2590a616dc0b085eb19353beeaff8f069dcf034c29c4ebd804219ac4d54ea785a651020acc15929152a664318a9910c931b611a879707da31b2751d1a709725b3a74acf9f261e3a542e384b916e13a565ba85c71701371e82384651bca57fa4fbc65d0d3227dc34b4ca5914a2d9254cd76b263927de51f8449135513be4fb8a9903fa54245ad8a9913ee2c7c1cc8b85194a2d2419284ee994b3f142268eb70e1a207c04e943b160e487c24491c3091a032427884ff0fd65ffc78e88170cc24dec0fc90cf282a0d3c2d385c112721cdc8004a9993ee2c7c5c7933f166a3a545cb86df16b62a643898ca518a601446e38b8f1ff636a26e3c71318a62cd45ad8821107e0e6436f820713f210fc9908a1b10b2169c6b8901093f3214419c91c3091a441427f92e5259227e2652cb8f172e192458f86df040e2d2474f8ca5126e10fc68189c91f96371c024844f09113906720801a9d2b4cfc59a8b5b15322c7c1cc8701171e081c4108a7b1c6a3a545ce8ffb02be192c50d89bb126a1a0c74f834f087e2d24064943b23853a5641089f715322d6c380933f166a2e3c58f91af1d2a14540b2901104a6396c5a44e958e022a6483f845f0cc6399e42883411039395e3808513208d392e0d5951086af0d5c75d4e41a5fa286a71ec79d1e8e41fa714d07f1bc3267c7a3456981be15a26e2c6632e6936de33191809ac7070c1d2812a993321447f545ab8b562d22642c0d30a6d301e428918106723f940b282b31355291e9cb93f493ef27dc523888715332a64a844a47aa1233843898a9913ef3adc44382c313ee290632e97fe93571cfc82c874492db175c9a348cd92da1f6241dc8871d4d1df6047808b0c151c8642f835f165a2c9459397bf161238f48d644ef89de169c8af901089df0e1486c435b83fa0b0c01b809d06b63f141df84ef16862d54b0a8b2f2ee22c62277cfc5077e4584011870d006e02743908b0b16762cdc09e8f811682285432d84ef193e28ca390c44d06b60b0c01b870d0cf2180cb9c91568cf31d342e7c3eb1e3516ae19288f889df1194adc9765026a5e246b144cdac7e13ba161c67916d6173c2668b35173a2e843a682c3143624d44dd882116b616aca1b8b49064a3a7c1c2923d03f203248c883652406192c5c745ab974220845ad8b1f153216ac09e8399089a467cc088b968cf3173c5ce84cd0586286c49a89bb17422cd433c8b070a2620843a68b5b07361c84a1b89ff1692490c74f80c903f23aec29c83650c5610fc5c78e0d1cf22e5a390cb5b17422c7c54c813d27d22e5a33cc5131042363c6af8b5b163e04f45cb45cf8b9e534c58f45cf899a2cd45ce8ba10586286c4dd88cd03fa2e3a266c2c3143a27c45ce8ba1006e335458f84cd171e1d2c3748ba11bea2d6a266c35b03f90b0eb0b8b9c85430eec7e141fd911a3ada0f1c05119290116410870d089a3d7c09d90f0806f0474007872f0eee173c15081e3099a2e743bf877d006e2d6ca84872f16d61d345758a7515663e041928385143648f471d80c925722f5441091912406191c32b86590d9e225411696be806f003c397811d1692078c2e78777006e34ac59a40378e5e2d249b88dab1531003e00784cd023a2dac0128b5f03c60a842e78777169600dc59c883b14d6290c8984037899a003c5af811d16d60a845b2877d0efe078c2e78777006e01144268dd903fa1b3ca1086670cca005c200956a83fb0d7c12b81fd0cce1b320fec45f066a118c587835f004a2d742d48b65152629545658257002e075c0f7818b17aa3a244b390791b562d8484b8d0d1e4a285455e895d109a54dc33c83dc808b13340078b4b006e2c3c1c682a116be04745b5802516ba16a40f18b2522f60c945b08eb90cb607e489d4037899a003c08e82a12bb62d2c5b58af719aa2d7c0128b5d0b522c943e88a1f14421cdc456884d0585003e0f186c9006e003c26681e30542173c0128a43148e0efc0228b3716762bcc2d48c06808b173c0f1800f148e0eec1df8383004a0a8401b86a3023a01140fe856f14822d345aa8a51135507f60128777008a15bc0fe85a71ffa16a4410874d2aa2296454b8b270e420c942838c98808b2c0457c8af10e9a170c02241fd975e3cac0fe4a4794f6078a0fec38f03f900de00781e30542173c857803714871dccbb04037804a2cf401b820599aa2ca201bcb6d0a122dfc3bb87d1064a286c490864b0409003e01b8a41001e2d3a520c2a10e9a2d52007c5cf0542078c01b8b0d001e2d543bb882114f636ac1d8969716a22c8c01288cd169a302450e8f6c801f00dc08e800f004a) (ReplayFast.packedGroup 6 0x14c03797191c7a3dfc5635011889a22a27bfc3991ea349d49e24e3d80e601c4037805700a61d24c1b865b0dea431a69bcdab0f5e07f2206d33f013201cc038806f00ae014c04d8055081a2b8c69b97170eae1ba43ed8abf081a2b8c02a805700de01c403980531a6e5c5c374875713de47cc5634d379ea22afc69b86630132025c71e8ae7103e1a643a48ac710ae0e647bf4e3d881a2b8c55f8d370cc638f27bacdf3151138f61d086ed151238f4505822d13e21b3c3bb917e9c7b026404a83a10dda464c544490d87422a22206c40d1ea22afc69b826100e601c4037805700a6015471e890d2e2d38f63ce86630ece1a6c83f8471133d243669b866304c246bcbc181ef04ae34dc8d7822d1eea340c505890d19de30ec57388570e92276a61dc3a1236910363ce8abf1a6e198c039807100de015c02980551c7a5c5c61d840d1eea255e11691ae881b026404b8d0312ae34d41f28ac70732103261dcd37102a41fc61d843306813dd61038099012a09cc1cc8ac69ea3098451f81f9157e34dc3318099012a025c5638399082e2554487893504e63a7c1a4822d15860c8c42886cf0da63ccc9034e3d8ece198c71e4ef3a67e2afa6d8ca0b236934de69b8db115ce3b3e1d38ac69b63015402b806f00e201cc02986f72e2e1b6404c809b1b6134de02a805700de01c403980530dee5c5c36c8099013634dc5738db18df62b8c3ab8f510fb534de37b86d904c236c45058d031a6d36c602a805700de01c403980530dee46d4b8b4d37a67e331a699cd372789291e2238538920b198c767464f952e299c54945939a661b9c5d044ef87462792261d599018d0b0e33484a925f635b4ac441ed8cba1dac7d4915681c721642d785ad117d032e27780e316b607b41a1826114ea2acc410859328722e841618b492f720c941c28b8f0eae363c5838857247a286c06480cb1c7646442618b970cc6395c5b5977f01da480c1f3836b2166241432744c383da13bc5ad859317420b0cbdc8b8f0eae215c50d89bb28722d241928385247a032441087190c9239e4261843f226907b60f684ee8b57208434c8215043e291a2c9c0e3104213bc291c8870e2a20fa261c82109de21141da88570b562852071c0e30b2507b666a8b3481c713bc410924509de4ba40718821166a130c0f685150a6613ce2918536898713bc583943916920c945ad839b170a070c0718b9d10421f241308a7515662bac5bc9011208e40fc7ba908926d23ae40668a1f14422dac1f383e9115a144c20b8db10a720c4ca16843f124624944618bf709e61d4c26140e389de2d6c38a87c9170a098453a8ab31de62de48089049160e40f481f81c3166a032c1cd943910b24da45a48a1514420f9c19288ad1d72105c6738db10626038c49189270402491c83c85aaa093208492284eea08f032481fd01109de2d6c81e8b3528725c745a4503da5d213ba779c82109de3bcc9228b069de707b46b888210a2a14dc5a484ef16b60e3c08b80c9109e07b45c292e922262cd48828cb50b46490c2548d651cce254c9828ef29aa3207c32d92111aa21a743a481f91275409e26d9674a02b10fc29a50138212031a806c64916c13ff62848b4a97af2abc5388bd69ff7204443d4bad904a141c5d64fdf858251bc33a4fa389ca1d027c9d7892f6d1a1e40b86869ee72084422853707063dca4f9c097013617342b689f31bb919d633a919c9e97209422685390a6a205c2d392829e3b3eb442c4e31804a2a5a210c41f08413536aff90a6958b16dc0f680251a6107b601281ed0b6e164e4108d4d09dd07b601284ef0b2601b40f680b90f3a213c331977a83db00942db8b85104216ec28a8e3109de2d6c5628383077e0eec58381c31cde07b45b585a706822384763c3e526d12386429806d156a480451a8c4e83db14542dd8821004a13bc718806d0b6e2b141df83bb1cde2d6c5c28b0703860e0c5cb831d0e2a2d242c98b8f0af214fc2b780ed204e3cac1f28341103a2ad490081630cd607b40f98b9d1e960a4c9e3804911c139be2238bc30a712b16012979709dd164e56285931c630094a1c84ee95b30ecc07345938b6e38c42c98ad900da391e10f90d69c6300947ef8ba3163e16dc56c8e6f10621b945648b9695b3009469885bb188d164e0128ac51fbe169c71886f50de61be45d18ba11a622c7c54495890b72281467788a51d8e2e7442983392e5e0aac56c80690b26005c1fd83dc9c6300940498ffb09dd2b160128ac50cba38c427785bb0586311c036821f089a3c72718c025158a198432f881710163f7c5d18e6f106616dc5c28573160e11347734ac5804a2b145cb8fdf0b4e38c45d08e471012203c40f8ba31a6256242dc8bc5140a33bc4528ec7173a5cbc1558593094e1cfcb7792009c8f38c40128ac5172e391c7c982c31ffa01b27c9c02517423f7c2d38ba31a622f14ac48a05043e33bc76396c89c8f00945d08fdf0b4e13bc58f8ba31a622a24ac48a0519de3b1c7d14e31b04201b2562c02516923f7c2d3865b158a16dc69886f3201a2cd419288250b7635545ff4ac58cb6009440f84ef0e1e2b14ac48e47043e3e4c1614ac5804a13bc40f865b0e1e2b1403685bb1c612b160128ac4a01b00942db88270cb634c437996cd00d9401e03480169ffb087c7c94fdfa67e009459a8fdf16b6574c1cd8ba3013e))) (q (q (ReplayFast.packedGroup 6 0x35455d8833106215cc2b686dd156e2b2c3f98ad727320b8c22688251d9f19847734def81aa2aec4668717158e074c63f895512a238ec69e8c9f106237bc71eca3915d537be36e8ad700062b0c06a8abb07d636b44328adf0d521d9c32e924b1eb528e6426888519862b843d58a3898ff000c56181d30132025c20a83e507d62bac426888515c25f6256cc2330a7523365718ac703a62332489c15727e9000e0e98ac7000637ba04ac37915b20e02001cac703a6035455d8095159615c455b83b31226205c40d8165048a2b041f2964112aa34f441886d900063dbc56d4913958e074c69980d5157602545658571156e013c1d9891303a620c436c800315b609349f48c7f052a0b341148667067a5e72001c6d901aa2aec04a8acb0ae22adc0278e3d158e244c55f86dd28322b5c0018ae2812b38f456381d301aa2aec04a807300e201bc02b809700a601547678ab70a264f6c783801704920ce41fc838101ca4f144aa895311c634f467781251062032436c88590b4e433c78c9717302a1b747554ecf9c7a2b1c0e980d515760ecc0818d292bfe3bec83785c10bde17b45758017293a0f948b496409c7b035455d8ad31c7a15cc2b68ab7159636e61d98db89c7b2b1c0e98def9a6620ca391c1d3012e026c3914913958e074c699891303a620ca618c5c30b9a55424d7c3ad0e225fea489c0d515760eb44898ab70ae615c45698acb0fe63c1c9ed8d41002d244e19880d51576244c565856d15a60876663821c9227035455d83ad1861074e06a8abb0706244c5698ac707520e441ce8ab715862afc19889af0ada2b2c66381d2935f2b1c1ce8abf07222b0c06a8abb135e2b8c6f78aeb1c7a2b6ca3586ff0ee538f65638391158637bc575839d157e0ea455b8e3d14962b2a71ecdef2aa22b1c1ce8abf07222b0c1d48ab712262b4c1c180d51576025c04d85c30c4e26b469e8dd3105e2b5c36c8e3d1f222eaa6f7cac7073a2afc1c88ac312262b4c039807100de015c04b8053013601547678acb0b9a189c4d689a91a7a327c6f78eab105e1b647bf4def81aa2aec6f7946a9eff244c5698ac7012e026c7678acb0b9a189c4d48c9f135a34f41ce8abf07222b0c1c180d5157659ac6e98adf2d762b5a767cac707222b0c1d48ab712260e0c06a8abb1b7334a431a49af958e0e7455f839115860ea455b80d5157601cc038806f00ae014c02a8f7f135e40f456549afa0222b1c1ce8abf07222b0c4898ad30706035455d80970136173431389af13523b3c64f86e71b722b5c56f865d1c7940467bf8ac707222b0c1ce8abf12262b4c06a8abb00e601c40378057012e014c04d80552aa240fc56585c30c4e26b4689863701ca35ec808503f9efe2b1c1ce8abf07222b0c1d48ab701aa2aec039807100de015c0298055207b30041269011976a3aaa7bfcac707222b0c1d48ab712262b4c04b809b141a1cdc31385c11efe55442e1912a9eff244c5698ac7012e026c50687370c4e282c1c88ac307522adc06a8abb1d9e173436c86e1159660ec56d4ecf93e23b3c8bf4f75812e026c2e38f518b52453c42c491392262b0c1c88ac69227244c55b83a9158d244e4898abf073a2b1a767c77701aa2aec3bd878115be2b6c62bc66318ad244e06a8abb0662331c4894e3d8e225002663cbdb04260592489c0d515760cc410ec0df10522f6c10e945884e70364223891281ab09cc5738ecf00de01c402a807300a6015c06a8eab04e62b9c3728831141e22b4b1b49f583f220a4a8748cd9a662f12139c2731de51a4e3c088cc84e709cc571869315ae1c34037807100aa01cc029805701aa3aac3718cc703f238f44fa88ad1f8a0e0cb1b4e3d903e2b8c04c809b0fb61f643a490ad006d331e1398ae30d262b5c386881f068601bc038805500e6014c02b80d51d561b8c13080990136331c48789ef0fb61f643a480370f022144575802513ed331e851838310891a4e037807100aa01cc029805701aa3aac37180990136081c3ab8a5323d21f6a139cac7104209cc1c1969284e74f146638821157e01bc038805500e6014c02b80d51d56026404a895512a2243c64f8e3d0db21b7c56b8cdb15d61a4c69581f9158608dc139469380de01c402a807300a6015c06a8eab04c24144b8c86931b5a2b0a349c3b10d2538f64878821157e01bc038805500e6014c02b80d51d56026404a827b046e2b0c1d89692998f01bc038805500e6014c02b80d51d5609841a18399278a25544878e3d2e2e1b7c6634e3d87324f144a98cef12aa24d46b9c8590b4e1c1c8cf47dd8e923d42206c44906810356206805500ae01bc038807300a60354b8c9837267e2b1c7bf8abe8e471f7431340d581aa1bdc412865b0e461b4a06ac0d50dee209432d840d089a5cf456449f3926a467a3eecd731065035606a8ae70d871bdc71a8dab0fba2b2206acac9188e196c22684651596117c37b86c3104a09844f98aeb1a76079c83180d51b0b059429c49f39592311c9f4851502ca2b3c10d81e7157e212c1d0877706e227cc55b97c915a51b0e02a807300ae01c4029806f081a5c6499f8abf1c7a2b9c3618ad7104a3dd2361c3a1040e1bac3618d8521453dd602a807300ae01c4029806f081a5c6471e8ae7267e2afc1d08f7515c61bcc8084f758132026c376874d1ee938f699f840d157e0154039805700e2) (ReplayFast.packedGroup 6 0x2acc54d85cd07a200ec01f855d0ab620142b78a7f18a62a2c559803d00762a3c68f83eb2bdd0f463498aaf07a21c4c55543d1956e2a7c3498aaf110600fc01e86d9156e2a7c6c889c91456272c49687dd150e1924351803b15765abc2ae856f0b8629fc1e88a969577142454b802527ce2aca55bc6930e1a2aba3eec693155e1b6401e803f153e36444e28d5d0e321f72441ca9b0e5e12e455947dd8e262aac54f8c2915051a4e36c803d007e1f745438693153e36444e48a0b11061c5cae74883955650645474693956e15c453f87dd150e1c24388844d104a1a4c44147dd956e1b6429f803d007e15b42b88a9b14fe1f7454f8d911392282c4d88a831c062a3a4d8c0df1362087402783b903960cd419890bf02891f76414857114fe1c24388844d0d261f7255bc6a31056024c54b85090db225d69c2917491071c4455588250d4620ac0498a970a121b6454183a1089a22d42b68571153629fcbe488830d3e205c486c6610cbe3b9a45ac8351c0245d2441c03f20462a9ca6d8e628fbb037c343955b0a691a4e36c81f90d262a1c10d80df1b091a4e541803d00720e8413c8d0314165f4220ac80d102e14fc3518a9f243a1a5c34e816503f2141c3518a9f043608545438a8300a210545578fc50a7a02741c18aa7151637dc32883252411105601e8039007e15b41d086e5153609e4be4890b188e408c62d8aab1cc62a9a1ddc6f707762a4c2b68571153629fc4128ac927d25f2445494e102ca311c541821b1556243454343bb8dee196c2328d7d23461b4c24188a903ce1384aff93b283a70cacb6b41538dfa4bc44dc881105e233da06ac78b1c72108c0d9409ba0662ca204cc2ab02a64fd204bca09237e1cfa039c88117523d72038d33f164d01be38187af0cc61b3401288492f7250bc22f846322f1015e84f94be80ab2084b42405399aa4d6a013c003004e00e45fc400380aa014c02b806f00e201cc06a8abb00062b9c0e98eab012e2b3caa880990e32458445a84148133000c57380972aa21f741dd8acb01aa2aec5698ac71b161a4a04bc3bb1596025c04d809915a630c47a8409980062b9c3978aeb013201bc038805500e6014c02b81d31d56035455d88830b4e22d457184b92f9a2b5a45ac00312662b9a441c00315ce1cbc57580991042220c62f8ae29107000c573872f15d60eec565806f00e20154039805300ae074c7558e772b6d02660018ae701aa2aec36c871501311f7655b800315ce0354aed8aba813302645714693a8722b0a04cc3bb159601bc038805500e6014c02b81d31d56026404d86928777035455d800315ce1f741dd8abf076a2b0c1928383158e4f144aa8953126a33bc1a580c91aa63aea3eec00315ce03542648aba8e473d3c7b64415ae2e12e457141d39de6035455d800315ce074c9b88ac283a72b1c0e984151596000c57380d51576025c1f5855501da5a9455b441583a6035455d800315ce1c0c20a8ad326e2329c5618abf10425a9463085131e1a2b8c56389c10e9a220c56f4555870a3c5220acac703a6035455d800315ce1c0c04b9371194e2b0c55f832507d60e149e289551eea4da449a8acf0b4e146c7b941d3958e2bac0018ae70e5e2b4caa885a903a60e0c67493c483a7000c53d8ae68007015402b806f00e201cc02987dd2e2e25d436e8adb00062b4c63f8acb08ca1b6406a8abb1c1a170407e88b50e45000e563805500ae01bc038807300a61f74b8b89750dce2b8c36e8adb000635a4575400380aa015c037807100e6014c3ee971712ea1b7456d8555045a000c56181d3082a0fac4aa89511c7634f464f836d1066347c07285c10a8e337c5654975958e074c69988308fbb155400181d300e601c4037805700a601543ee8ae312ea2f6c75586e117ea2b7c32e8bc5141627c48bf87770f022bac42494cf0e7d2fd63ee8ae300de01c402a807300a6015c5ed8eab0dc21554116809901361de49708bf497b72b244bac0d5157625d46f78ada92eb1d243ee8ae303a6026404d86e11be62f123eec1d3158e1f745ed8e3d158e035455d870b00062b0c039807100de015c02980551df6105455f895123f225d464f865d1d5636b4b8c4efb8aaa08b40018ac3082a0fac9a2895497b720945698ac717b6554457580d515761c2c0e98c7f15961fcc42697111df620cc50687370b52524277dc82501aa2aec2b98ab7089a4e647734bdb8aaa08b40018ac303a6035455d841507d6255471d8d3d2496496455f8323044220cc5ed88b4992f209422694e11f75233640b880d2bfe079c34c47ef9016199c773441580062b0c0e98099012e0fac20a455581aa2aec039807100de015c0298055119a2b6c2aa8ad31df65c5c63f8acb18d651742328811102e198c33386650eee325c57187a90fde55aa77dc55515a6233456d80d51576196c6358acb18ff15b461887228aab233456d855515c631fc3bb8c9715ae035455d8defa9c24fa264bc1d30dce2ef464b917e98ff035455d88cd15b61c140e9809900e601c4037805700a6026c02a931b0d9e5c5c33186e7177a5c64505874b2899155606a8abb119a2b6c38291af0aaa2bac5638def18fe1ddc4a9931b19de11ac42b4def80062b0c0e983eb2c82414c43245558a061c144428d3b0f4a3c8c4088554919b035455d88cd0e2e37bc5698efb158e074c6994efb83a6)) (q (ReplayFast.packedGroup 6 0xf401f8f2d1a862a7c50589c90d2635245558847154d191601e803f135e2a7c79683d187522a3a092ca0b140627245f393fd212500460928aaf151e0f445438015152600f401d803f0fe620a40088f2d153e263c5018be7135a2a2c9d583eb156619143c649ad824a2abc01f803d1e5a2a7c4c78a0b139200543f983d1150e26bc54186e52126191c3288eed10a22a9a008ca8f155e0e0c1d483a7072229fc5418a8b00223e8483888731115263e1e88a871052049455780150fe620c436c82e30c8b1134119853887a3049455783d11566009454b898f0dc21b745558a9f110a2a6c54785a9073a216450d8d3d104a19124c7c3d1156600545498125155e00f401f8a8f073a3cb44188a9f1416280c4e48be7212637dc3238651154e212419c890b904a394a1e8c125155e0f444e48a0b135a20c41ce8a8e87a30f440928aaf131e00fc01e83d11b22242a4d6c125155e0f444c7c6dd1217209454f43d187a22a3a349c03d007e1a4a483c45d01b11a4e37095f08c8b00fc01e8125155e3cb454f8015152643944188a7f0db21b9454187f3082b0b8c22693991d9d0f460928aaf002a00f401f839d1e5a2a7c1e88415154e35244e28cef10b2169c5274501807a00fc370878121fe2f1220ac03f007a0494557839d1e5a2a7c32e8015152621442898bbe87a300fc01e8125155e0e747968a9f151637dc49f8943128e35944e48a0f1a9255eca0c8aa70db22aac32e87672cca1a62092c125153e0f44559841509722aaa20ac88307a2049454f888710422a6c5478ab3007a00e401f84151b22273448a894729be36d454197f31515105601d86d90dbe2a0c4228d8f076a29fc54581c307d615521e8c125153e00f401f80250e5e220454b8a9b15561b6c00d8a1b1c6e3642092c03d0072049454183d1150e105455980250e5e220454b8a9b15562a3c2d486e307325ef442c441587a204945438a83103e005454986a3007a00fc5478399082a2aac38385011a922a9cbe1911d20a2214451f865d0e7e1d143d0842d2cea146caa2450195062a1c5478399138a33bc6b28d72882b00f401c803f0f021b8c35c8c211c1d0f460928a83007a00e401d83d1156622045558a8f0dc6597c53f83a51c1e242c3868c5b17ce34ac84993fd15150f460928a83002a2a4c01e8039007e0f4454d888715562a3c3c086e30d7227344e489151456383c43283a5071a0f9453f8fa115150f4600a8a93082a2a5c28d83d1107a544a1e8c81f007a00ec01f8f5f1a560e0c5458a8f07d60db44a189c91a920f4220ac03d0076171c20a8f5f1a560e0c5458a8f07d6328a20ac03d007e1b643838aab0f023a5a1e8c907154d049640f81252bae2a1a092c01515260494559870f00763d7c289957d07062a2c6fb8a8f064a1cec49f85a71aca3dca092c81f002a2a4c3878dd514fe00e401d80252fae2a5c54d8a8f0b52070c1508a8710b20e6c50d88e3024a03248794015807600fc3498a970a121404559801512ea1cbc322855c802b140455984150d262a5c284803b007e2abc37086dd15562a7c4c783d10eda00542ae94cd0b82336454d4015882a2abc36e8a9f0dc22aac3498a970a022acc3728a83131e0f443b38aa70ca214244c5892d22de283419189ad150e213400a49ad955e0884413933b07060ee44f28a7e931f00fc4428a9b19d653321e8c4150dba2a7c3728a8307a2435c22694e1043e20947e540158d262a5c2808ab30a1200f401f898b131e25844e483250d7600545454501882a1a4c54b8509007a00ec01f85d70aba263c4e48d49154e140455786e10dba2aac54f88478cba1d9ca6c45018d262a5c284803b007e175c2ae85010c8b33ac54d4501807e1a4c54b85090076175c2ae8d13145214fc327803f007a1a4c54b85090076175c2ae898f13923524553841507a214fc35187770f022aac4438501153e1b7c54185032ea6211c32287fc8a03221c32e97c32d7a1fd428088512cea1cf220ac693152e14241e886a3007a00ec01f8415155e25d42ae898b131e33bc4af89c91b221adc35c8a9f0c8e19443bb8aa72f8626b455987811556324c54d88871d8926b6397884915361cf42d4947c92eb175c2e180cb0e5e2a6a3eecd49154d10563498a970a120f4401d803f0fba15b42b88a9b14fe25d44e289cb125a15742eb8ab3082a2fcc3a48a9f0eae11ac555879f0a0622143fa441587a219bc412844d082a2434171497587a200f401f8d910d6e2a7c323844d082a0b8a3eec693152e14244ba4693807600fc0128ab30d262abc3ee8a9b0ada17342ad892d141a20bc3498aaf0fba2a6c2b68025156600fc01d85cd0ab624b45068dd3153e00f44c789c91a922a9c3b5865d07a21b9454191f9150e18bc54747dd8b6e14540128ab3135a1e2c55395d10fba2aac3498aaf07a214fc351803d007e45842818a9f269a1b746c889c9141620bc2b88a7f26ae013c5438c3b150526b62db85150d262abc01e803f22c22a7c36e8d931e5a2724505882f0ae229fc9ab8a8f12670e7454347dd804a2acc25c9161153d1a4e0128ab307a2145434985b712662aac25c90cf153d1a4e0128ab307a200f401f8a9b0b9a1a4c4c78d13139226b45148d49154e1f7453f856f156e2a2c54781c30c46169c6b84ab7807a00fc7138883a67e2a1a3eecc53151631745474693804a) (q (ReplayFast.packedGroup 6 0x29fc29f83a70a3e2a7c8da86eb1416280c6818c9f2306193ca948a868a3f0054557857114fe00445518ac922c25f243a48c47152e2aac37689b4808700445518def153e0044551824d0e0a0cf428f804308c6117c2a8864514fe0ecc79395990cce3dba322ca93002a2abc01c803b007e045c1d486350ae2039c54d8833140628346878d590ab63e1c09485c1152e032465945518a3e2a4c0088aa3067a00545578039007600fc6bd97ef288a2a1c1f28383076629fc31a85711a864fe454d8a03141a2a5c6878d590b6e156c094812b0b8203240da8da10c79010e28f8a9300222a8c382824d002a2abc3698de50daa202c33186650eee2a9c0218d7b2fde2f8454383e50766219453f8a290ae234f46a140438eee00545578011154600ec02195990f5229fc55583a90c6a15c49428a9b18de10fc7248a968a3f004455185018e0a0934639846518d637944ac44158be21ea21c9c0110e0a2a8a1c7c4650e0a2f245ee40658e0a119407e4015871e343c00a8a93007600fc0328ab3004a2a5c28489750ab901960088aa314f60e0c0328a9b071e343c5f38701002a2a4c01e803b007e1734092855d0ade201453f836b18a62a2a032c38f17ce00445518701007a00ec3978ab314f631841c18aab151e0e4c54f875700ca2a0c8bd8a871a563844545439380222a8c3978ab3071e327c380801522c236ac3bb864e871f2a3c46f8a15002a2a4c0088aa3007a00ec1c98a8b082a2a6c1c78a7f275a2a1c192838506d638ec514850118ba2aca280c02519262a5a092c03b007e156c31b85cd02490e3e01c803b03860e3c2b7812a882b0e4c54580150c1a1cbc559888307a3000c1f58a9312a2285401d8a3125a2216442b83850aaa175c0b89379098226821c9c8df00222a8c3808015152600e401d943918a62a0c6958a7f150e0e4c54d856f1ac50e4e0088aa314f60e0c5418931142a1c0441d8aab22f6216454f85a7233d04967188ab2802b00445518fc1002a0044551803b07262aac440933f15662a3c5438125152e0f44541937101722a2c6a385a70e750f464408ab3151e0044551933f150e049454b851b0df6098423291a3108a600c6af85670cca199c08483c0824b049454d8011154600ec2d485c710b24b4450f8a8b0e6e30749b88a7f00a240042788e42872704940088aa30f920e4c541870308ca468c07e8bc9307e30fc0868107111a51444df4393951e005454f86e90eae1f240928a9b00222a8c01e8039111a009454b8f6d1436287448789f11c1e37d41d2877713f629fa092c015153e1cbc4438ab315562a3c3ab8065150645ec441406580222a8c01d937126662a2c7588a86802b0044551865b0dea371c545801507064cfc5438df7127e33bc6b28859185e398200ac01122522a8a008c0650022005436c8ce0802b019400880150c923adc54f4015807a00e484989cd122a049454f801507262a0ca6f8a8e8727005484989cd128e01940088cf907060ed46fb401580ca00444108cd300ca2a1c84989cd00222a0c00a8d6f151500560088015152601946458a7f128e245401e803900760d7c1c9836d151e383c1f58aab0aa22aca092c06500223ada032c3d114fe2abc0328ab3002a2a4c547812507220e745458a4b150d04961e88a7f155e005454980651566004401e803f0a023cb454f8415141627240928a8b0a3e2a0c37290930ca25eac553451f802a2a4c1d9851f2fb504965018be70d4600f401d835f024a1b643728cb915062a1c0278a36882b00fc01e8f2d153e005454988310db21b943f98825082a2a0a280caaf0a02019451c8ab287a32abc280806515660f44547863514722a6a31ac039007615cc0e18d5b106514060328ab315561b8431a850114fe2a3c1d48bc48a0301945598aab0dc218d42808a832fa20e9c5474635802a2a4c008803d007600fc5058a0313922f9c73186b70d722a9c401877710923c5c43c8a8b07ca0dba280c06515662aac00a8a930dc2004401e803f009e140450589c91cc6364435b86b9154e2a7c32387771092402c388887710f25d04b828e09213d140600a8a9300ca2acc00888310706191454580e1287a18d2092c03d00760492032c06515161f7455586930a011f760328a8b0d26005401e803f1e5a2a7c41a8a830dca20c450589c90fe61c2488487dc906b00fc01e8f2d153e0194545803b0e1620d41b683eb151d20d601f803d1e5a2a7c4a189c91a922a9c3b3865d22ad1a4e1c88a8e8c8b55ec54743ab87660ce482f427b8bda41ba070c3b31a5101960708015152600f403287f3104a41c472c844d0b8211747738661134a0b8c36c8851131a2a9a032ca9f01c20054549827b070641c472c845d08c2036482f81b100ca2a3c600893284f700fc01e8f2c81c3005401e803f14fe191454186e50756263c543827b0ae62a6c3f980e11e5a2a7a070c0e11052113486793f50a72169c11182331f0639ea13dc6e5002200f401c803f106a282c68189c904f61a4c6a48d910d720c0c5558aa7153e1ddc3b387090fed263e53f83ab0dca00543f98343152600f401f8f2d10622a7c5058825089a272429c8fbb1a92424c6028bc3154e191c80f464594fe0054549803d007e191454383a31e5a263c54f857315361c443f98c9727b60b8c4128f071cde2064330801702120fe4a50498f8746) (ReplayFast.packedGroup 6 0x20d2563c8b910690eee1dd8b86958729541448b24957f19247be49c79452200c4e34abbac222d4c58b8b71257646b20e9cb1709722c52071d0db0bae3a8c5ba4007800e074a001c00301c52ade0018bd69567000c7ef49e180062782557c00700065232555c00700064aaa293c0070006149a025c0070006012a553c003000e50b2551c003000e5f4a54fc00720810016003800300092a6e00180072fd107de003800303ed2a5e00180072fe903ee001800701f510e6003800308712a4e00180071f312a3e00380031b85152e00380030a951d6e001875a8c83000c00386409517000c00390cc950f001c00191d481df001c00180ee9333000c00389989507000c0038f7094ff000c0038fe28513001c00182889497001c001913e948f000c0038ee4947b001c0018eae81f3000c07c4a3780063872518c003207517a600185e8944b001c6e649fb800e3daa4fac00700065a6a4e9c003000e5962355c00700061aaa4dfc007000646324a0c007000625024d7c0071819178e00180070bc526b600180072c012686001800719610afe0018007057d263e0038003253125d6003800323dd25660018007280d05b6003800302d9251600390789287000c0038a249267001c911492f8006001c8f2491580063b4a46fc0072165230e00189a0917f001c80e489f800e227a44ac0071129226600388989127001c44948bd800e000c5ea48bb800e000c74448b98006001c46148a3800e000c45148b7800e000c45e407d800e000c03e48a18006228245ac003117d018600180609123000c45d488380062fda41ac003116d1f7600388908d27000c00388b88c9f000c60946459f3e5a2c86d8d8b248118e66c58af08c6b2d3c6508b4a8aa3160428fc92f143e216225dc4ed0c1511a6001800714aa2c945878b4b28ee2ce21e8c003000e2cac59f976714c22d446e78b1487772cb46bc8b16872707a475e4279963a2e345ca9657173504a658e8b8d173647445ca8bd32cad04961be980706f104669f78f6081fb1c5c24140578e8e13947e640438e0a198ca81403f8cca199c083403dab4e11944e985670cce565201dc82b106646d4a7a4039897613e200ac3351036203c06f8a46802311ac7b64007951e0054557804315160e440038057153600f401d863514fe4eac1f58ab3004a2a5c0088aa3007200fc5558a930f4a4c92003c015155e001c0218a8b002203f45514057800e010c5458015155e0044551805701fb251c5078bb71c062a7c22683ba80af00e45558015155e010c5458011154600f401d93ab07d635a45594039802a2abc003804315160e445448c8f000e0054557804315160e4401e80390dda383a003ca8300ae29fc00a8aaf00862a2c1c88011154600f401d8007152e009455983eb275638ec4a38a29141e347c4f285c1071e2a4a003c003002a2abc0218a8b07222a0c02b8a7f000e28c499f8a871bee0c9449f894719de3594507885910ae3a7c6d395350b5a0b0433b92c680af0054557804315160e4402b8a8702322acc0128a97024a03f454d412580222a8c094803f802a2abc01d803f0ada1424946411982322a6c00a8aaf00862a2c01e803b07d64eac71d8a2900222a8c62e81288233015c54380fd8666087202bc119002a2abc0218a8b072200445518df71c7628a40928aab0dfe015c559827901fa571431c856484f3010c5458015155e0e446fb8947141e2f9c549862f07a1015e08c812515560054557804315160e446fb8945125a24fc1928011154600fc0128a9704f2092c02b8a93299a35a454d427980222a8c0128a972596191c4b08509025301945494125802a2abc0218a8b072237dc4a38a0f00222a8c5de93e9153d046600a8aaf00862a2c1c88011154600ec01f88170a0e206c3f981650a2a331c1238a97150e37dc4a28947125a283c2ae85d7156634eca708aab177a2a7a021c015155e046440d8043074e0e741d48a83150e331c53f404380222a8c08c816504a6005455787f3102e010c559803d007204942b88a7f1a762aac0948a8304f21bb4564931b1c1e1d243bb890f13de37d2094c705009e0eccb3941258232005455787f30a0e049208cc043156600445518015155e046453f812907060e9c1ce8a83150e093441483312a1e32a4a4a94550426005cacc839308d104a608c8a7f00862acc0088aa327d209e4541824d07661c143b9833d06f104660218ab3004a2a5c08c8a930a12005455783a90ae204968cd91748233010c5598015155e046454d812514fe0ea431a412580222a8c838948300ad046602194131565010e00a8aaf00862a0c1d3811915261fcc0928a9b1e0e00445518015155e11947068c7327b64fa42e08017153e095437590670eee1b5c5748958824b0054557804315060e9c092863514fd049600a8aaf02321fcc5498011214e2a8a08cc015155e010c54183a702322a6c2b6919b0249046600a8aaf00862a0c1d3803d007200ec08c851f153e09e451e86eb14fe283463a88b51ab2081c2848129150e2a5c064915c8a3f0044551803b0cb6209437b844d22c21a7454b94e900222a8c9f4931b03ce059208cc015155e010c54183a700222a8c2b88a7f0a3e1ddc13c865b104a1bdc9f4844d263604640b24279802a2abc01e8039153e46d43758a0b1a06460c13c89f5150d147e00a8aaf0ae2))))) (q (q (q (ReplayFast.packedGroup 6 0x5d5429b4adb810a14da2b4c0df0ad2515c0b245958b2a318c0b24a818f621d1a534d26916cd231e047881d118e3cf2525cb6f293e2cfa31cc639164528460b28e668c732c8431c8b2492df2bec5af8b3d01da48924a0c6052dea005a022c0451929208e06f83b9009e4d5ca0d81448fa71994bd8476b8ed61ba4540476b96361b7c5c9473996f62d4456d8baf019600945b747358026435a352cd8b0da22cd42d48025164d131e80084b1098e220c4a0461b96062d9c5ba861b1689191657f8b711682186e2d48bae8c2b04ec028452f804a16fa1bac0d906ea031a28cc06b197a0b345ff44cf8cb6208a1b0c65b22ae4fbc69b877084cf56540a041e184421c4486b40d58e12435a01cc6e1007219443c0956910c628a45138e37118a1ac42678ff880731b843c080d50c3637c40f089d713b2231469e8a1d13da20bc42a87d30c2a00e20f0c6e10a3214bc0ce88bb19061e04ba688571436287471b8d3d13e2374441887d506c20784133823c8c371b845148a27145634f467788c513e220bc42a8ff90fa612d430d84f881ab1b8428c8781130603549b2452f8f023c6a06ac65112de22e40ce85e11c72035422b45198ca21e0428c8a2b22e645f41728ae72bbd14663c089f113921f5416e8dd08877058c7ee4087806e021a068c65f0cc20342143d4e121a103d619c8287002d02c61c583250f2a1e5c50d8a151c7634f464f883110664394c0b86a90d4a15b445d8cb91242236c05880f4878f29d4532878b14d10b1e57f857116c50a3657e857116c1075609c88568287214c04581610b2600841468143066652a40d883df2915050e14681430b26008416381610116145442981d5078e17040d894ab2952206421d8a2719de14647ee85328a33169c145443b804a032c4d9970b25ce218c95282570df632fa1e3c8530116058414681d507863c9416381430b2600840468515253e16941e385a7140e10ec5df80250516285464f81390196145429c80c90a32163c31a8ac318ba22c45944519804a032cb8592e701721bec9f843c38a2a55d41e38ebe83ab0a340ea81610a2a214c0459575078e022caba8ebe851b164c28a8853095219a4887806d05ae35b20eac59300420584045885303aa0ce4143c3fb295107560128f25058e050c2c9802102c2022c28a88531796075414694a907ca06c4aa0929f078e169c09c8287051639ec50d86d91a7a20cc01d90f7154246dc85d428d804a3c9416381d51796050c2c98161011a14544298323051a17042c78635253e16942d38a070516286c49a8d3d2b9620cc87b8a9d0a720fac0648a4a851b04e40ea8bcb050e0a3487b8f9c851b218cb8592e70eee206422f9004850f289c677828b0b4e21aa0eacba315d647448c59542826304c429c4155a64e39ea0a1c0251e4a208428c8829101e202c2c98021058e0584046851510a605541f281b103460fec94f8aed078e169c29782870ac607540498143051704e442a41438c8a050c0a083c3051a0a2c1484645942a327c50d8d3d1c762a84bbf823115d65c2a0eac0250dae1b4c37e81d4850f05842c98021101e20a428c8155036214544298aed078e0fec2b1828682ab05840458853240252a40aa83e2850f022c2c9802104be2084012822d1e4a146441482c702c2214c1f281b103464a7c57685a70a5e0a1c550807510aa286c50a8e3b1a7a327cbbf97732c0636245b44593858e05840468853004a0d0439c876b253e522c2d3920105560f941fd80130c8a202c410924f0e7e55343bb861f17462e3c2c98e72850f050c0a08287078519160b0876b253e3c944298341291648040128a1111161ce4167801307f606b428a85a5058e444c40e80c70cc61cd406980930fee159469886452e3d28460b0876b253e214ca4580250682480439c83df1e4a0fec0d683e50b4e14540658f3b2226031c0648859142a327c433858f0c6a2b0cb8e8c5d16511dae39c8341036206bc3b547398a2a214c1a0808d142206c455a84ad221d021e0438b9a8a5734b45c642c782c2023428a8853058e14ac39c8341240201b4a45910f035e12b43b5c85302c24804a88815527e91ce64298be10ed62fc4a8c873897c3112c32f8021058e14ac41281610116214ca54833317f25c84c0c8be097f3145403690690a750b1e41281610a2a0b1c0368bf5288214ea5fbd7112a8a55aa5fac8250a2a214c225954529a90b1e41281610a2a214c163844b06825514aa09200858f209428a88532e220584163920110320cccbbc870f17c34204b2442c7804a032c4128f2502c214541f281b11e764a7c5f085a70dea1c1cad882c71f663852295c85302c206c4a4588250a2a2fd45fb8be1012620940d8885302c2522c5fa852b17ef214c0b081b1291606b441285152aa65504225876b06825bec0634bf582c206c494f88532916209428a852d1f522f8604697212eb2197c5084bdb82065aa4a024bd78f0a5ac231fc2b30c7d2f564298f5502c6168a5e9c7550ea620d2575cb8316d257642e1802516ed2ba622688131012204417191431f763ea42df4ae7ac1e27b2571d5950ac92b7e4018a0317ce0e5407789331f1e22ea1b1ca031a1e282c4e483630ab12b6e5a88d8b16f52b5e5b6908916992b4e270958693ef5f0c4fb4acf964a14245934acba01a2d8a355c385057e38ec3554ac99126) (ReplayFast.packedGroup 6 0x286c69e89ef0766013c7a18b6309ba1b745b049efaa5e2c3c5b086e527d22d8a309c3b31f3512061ce883324a6283c2d885b30c2622b44418f031f39054e1d38b4c82931bf43d2815328e1009e0138b11013a2dbc5a68a1316ea45ec59389ef0e5e2a5c0a480df077a339c2408c550a692a5e0138b11013a2dbc5098b75061e27bc3ab872f16da2be4b6d8856942750bc4f7cb4d004e2c4404e8b6f02562db499f8b2722f620ec5ba49c782f64b2249dc207064a0e1c1a48a131aca1d8c54f485d8eae0c3c96e46098b662b1a095c0cb025602745b78b751042009c5888b4d267e2c9c103839910ba18245b9934b02ea192c6968da900a2286c36c89bb126a1a0c1a7883f087e03248e1485d969a02745b780271622296459d931d01f518264288b4d02564cfc59380cb013a2dbc5ba88210c1a009c5888a590672512438983b7287620fc57c89f9038610fc2aa8b5d205615bc82a8e6b07ca16c43048b710f3a198ca9980548c130e6410386df0fd24c8454b45559042214419c8fe50a2636cca76911508c25054084860701160fec63a412b8c1a032c04e8b6f0f9212e43648b7081471e1c45e4027804e576c57c402793fe01c41a8860d0c122d74a1c8b3b004e220456b4027804e2dc4a1c860916ba0d445ba8b4d16760c9404e8b6f0c1a045c0518a591b16032c0378b7300ea1f442d885b31276192c50d8209040224845128834804f0d4430480a3013a2dbc42e8b75169a16c42d994390736070c36d8b5d022e296459d93230aaa0f9c1f4802712aa27bc20b830d137e22fc3c19196804f15bc4dd88e31a265584095920d004d21763048b5d14b222045a680cb148e50e459d460986a2183441080a30b4e29649958ebb087e03243048b7110ba2dd44408b4d01965fcc1448b3a90bb02745b787570c83322473c460994b24dc49578b3b07062d341448e61019624d4440806f14361f445ba4351822e02745b78b6d0e5e032c1a8888716ea2d343ab84b916e24ccc9b88b2716764c747e78eb1189a03a4bf38aaa86a31cbc0658821013a2dbc41f87150e061822051c9ff267e2c9c41080a30e2a22044438b4d01962db442c8a21115a340457c8fb72fe64c72051cb75013a4cfc5938b6f14b21d5c3208b712d4a2be41a88a21115a028c5b6872f01962d349b8839b16764c741448dfb1d61028e5a6860d267e2c9c04e864116e20d4451088ad143e1cdc50e89d9143624d4b528af916ea2dbc3ab8a590736070c4468fb7082e01bc183830d28722dcc01b8b3b0146192c7198c37064a0fa4100829d1b4e22fc48e900109a201f2320cb75013a2dbc3ab933f164e208452c86db0972032c3978b6d169a217450d8a1d144226ec49a8e3713e222b4ab08a531cf22f5c10084c91b1e50e41c18af9167639848dd8fb7019a19041f493011179229e41085132f691a2e9f588648c1318245b84351813a2dbc4538b74813b2d3404e8070866b197440f870f00de5f0c34c8697042a112c1a0805483c7197440f964702ca145cb3c82b32f86072454087af1f99027604e8b3b03c6286c49a8e9f03f20e1473080c906c9078e75b8335019622045ba872f0fa2215c32e87492ffd027619a80cb0e5e027475b88812afa078a19aca5919422c4419a868b16ea1c1c4e38351267e2c9c6518c531675328e95d843910ca08b43bb884a86a32dc43458b750e0e0cd46508b112cbe314c1a88b26938f314c98e468b938e1a2c1c18fc4938f1f2419a881f14b21ddc01b87810cba2dc437a96ab0d9e4ebc593822d16764c7421c468b866a3284345809d138d1a2e19a8ca11622207c37a96ab275e2c9c59d931d2ee10cd66508eb700a20cd434586338e1a113426e848d0c664caa4e3cb710f022c443718b3b263a08dcb9b89c710c91a2e37a865b1d6e0cd44438b751942207c8948ca330160f043458c070e9a2dca651d12919421d24bae868b866a44a437a8ca116223adc57c83a500a20ec45938857143624d4226919f0c66123219ac85f1d6e22343618eb710be22343838af91942207c19a8ca30cc21a2c84090d68d17197c3308817188e1a2c06b93069947328419a8eb710be2dc45888b2706a2323c5b9888d0e0e328c3a48857142a327c7b1913705c5328e75b885f29b22232647c81f0cba14f4603435194b22cec98e823708710cd65b88eb710be2234383881f1a562cec98e8ad716ba144c6738c8f10320cd41a8953c991f32845888237074a323c71d8e3706da0394b10856716e6113c6a44c8f9452323a547d12f151d328640f8a591b1e2be466a8b27073650e459d931d064a0a247f08a92991f4c4cb108b7298ff0ff46ed84ed2d024cd40d78c758356410a637ceef1f2600ca631ca0f115a4dcc9e84c5f811e022c3024c5d9176320c11e49ab83964e240a042c9a7ea0b244d54c5ba16a383463986fd0f4e570a61fc81310221c34171496792ce22f261dcaf90b862bea618c3b50e0642f2617cc69117530a64438d6e93d727bc4f58e37193e5e4a092c33b02493086b998d0489bb1134244848d09ba4dec90e82e29827315429b4c0d86660acc02a4c05965a2cbc87a96f32bbd0dde0d0818107c60074a7d83772ab925de4bb88348c2b11347e290cf0e1a487429a94e10c29300640b915697f350ec64a4be18f0226d2300c60127b12bb62898eec866f023c3d5833695cf)) (q (ReplayFast.packedGroup 6 0x1ac33582a92aaa0b2c5408c4905a71ed47cf421783a220ac550804f0a2a606c0f58217204a3ed210bc82b15420744c0d81eb004a43dc28a97cd267e2a7404b856d1d9a12a410b8f9f0ed20b4c06985930b150b4ebe68b7b16fa1b74035804f14ba284c59e838b106234f45578b4e842f164c02141eb8a2a07ac76684ad140e10cc8db41eb809e21b4812977d0b35074641580970ada2a840e883b3167a085c0f54299a1ee40ac81b428f8e0a013c555879d1e9a59d488091b6842f025c2b68b4f0b4e20ac99f8a9d29ce009442c90f7142a0fac39d8c9f12f907ae415933f153a025c2b68aa103a20ecc59e83250706169c0368b6d0a1221647398eb914361b6449086470ce6603c5bd41d190562a84027812f246e14b49fa82d303a2448cc0d94e683a31c5c18e8298825f03740c18f9a812f20ac550812f012e183a0cfc04f077243bc4b5409796720c941c5821716c2025c94b8b0e812f2ce4192838b042e013c0cf828f101620244078097019203740e88705236e117c0698247196e4fd20e8cb6116c61b7453741a596c22d9c86d801b230d025e5af83250716085c5b0853503a22d8c36e8831140a33bc04b8b672722006c5628b5c812f0c941c5821716c214d42d381d116c61b744188a0519de3bd45b28a0f115a282c4e48d3d009e0d0c38b91b710da113c2378f2d1b2600841168777012e06920e8c5350b4e013c3f98b5f0e0a46dc246886d08be0c7c2b48b4b25961b3c5b5877709024d1a0cfcb5f16720c941c5821716c210fc0e8819f16ce4a145de8b65140a35746778757003639e45ae8b630286010a0e8c0c90a6207aa0cfc43f16720c941c5821716c2067c5b18acb0dba20c45028d5d283a1a040fc81d11daa56120e8c74916720e2c192821716c22d8c36e8831141e22b469e880b101204e40d2822d299e3baca6e41a58e2e013c1c58a55105616445a58303155e105c2078b6b036a0f9463e8111204a451a0cfc717088e2d7c59c83250716085c3f9819f0ad214dc4058b4b259646bc5b5846b07d61204aa1419f8e0a169c027844716720c941c5821716c21fcc0cf93f5030604440728e9916961cec5b38f1116d62aac2b483e50f4a4b2c8a3881110fd067e382804f16720c941c5821716c20d0c03581a5033e2d9c18e82930422505a0cfcb4b088e10fc59c838b250a2ef45b28a0317ce067c08880e50e8636bc1f287ee833f01ac0e881a3033e1fbe1a08851240106960278447087e0c941c5821716c21fcc116856916ce4a145de8b6514062f9c0d245698496091c382804f1556005c9c48141033e0d040634437a90a20c20f5cb39064a0e2c10b8b6103d630645b341a586ce32e41f280e52b6605040d28b4b299649645b541eb967215a45b18325071610dc02784470fe61fbc9fa831d121a14dc06981eb048e199c65b490d96720e2c4864aab88c6297e27f848a921b169c1928d0a8fdf0374ac285a71a1515a6192838b042e2d8436e962a886f0e2c19286d914dd0a3e59c83250716085c5b087f30a7203242b4828f1022206448684370e2e1c145b38b63178a28145058d6513e200c43f78fe50cd63b9a3f7c8c51aba2d9c5b0882b16ca36f43a582c4886f013c8db886d086e1fbc9bd490d8fe61b6436e91b716c610dc3f7428f96720c941c5821716c21fcc29c80c90ad2013c7dd828f236e123443693f5063e0c74b1586dd16c6117c61c8ee68ad32c3c1a6c6eb040e297a147c6d90fe614e4064962b1671085e3f9844d104a433c29c8fbb0b4e03240f682e30e221c245878b67151228146778d651556303c1a641ed904a2432097c82b0fe62a841478217153a07b42b48ad7089a4fa4384853905c6137440c8661027604bc9a04ad7961e2d8410386eb0742089c4184569961e0e844128b610dd60c5e8da8207044f28146ae8cef1aca08961a791df01921a0421f8f1c83db20ac55087f3051e085c54e8b0f16ce2d2c0f68825044907b65b3828f161e2d2c1d3882b15421fcc10b8a89140a33bc11385391f7614cc18b85a703da2d82113cb67051e2c3c5a5882b15421fcc10b8a9d089a08967bc8b60842f20a49ab91db0ad2005406f9581044e062410b41ed955633bc2d38825089a22945b2885103da1974a73869f07260892555d0231949183e99f8a9c862f380c5028d65074e20ac55080c901be384c54e428f851e2aac30783170b7e14d218bc3170e221c5c3828b630c1e20ac55080df153a2d845af8b6716ba2d2ca0c8a0519de006a162c7791ff25d343ea97a315790a3e18b871716ce1c445b08aab0c1e20ac550804f076610fc22393f51426037c0698a9d048a084414782c505a22d2ca928ebd073a4a145b24a13876648da18bcaab10562a845098316955720ac55080dd0302184a18bc04f07662a7c18b8016942720ac550804f07664ca407f97ef292605145b184dd045a091406f8b6101a62d2c54e8447073a4c34244460f90562a8402783b30fe6183cc0d8317153e284c00b80ff17992a7e02783b327ea21b422382cd048a2a5eacc93e0859b0a541668296862f092414b831727e9284e4158aa10fe6183c0a181d093df40948a38605034a051a307c5bb257a0374404861302ee071c2cf922b0c0912062e685c716ba145452a839d0ba2174c306882b0c2e0f941f683eb117a2ce424083391542183c73988590db2) (q (ReplayFast.packedGroup 6 0x1454429858f063e541c37d933f01360c941c98d011aa202e21c9c09b042e223437d8821019618d416983932422133a1c9c385064a0faca78813901f600a491e431f804a032c31a858f07d6085c4468821069a0a6428a814310a617043c59313144e4f1ca7887072e220c7cb2f833308e6044c32f823323d90c7e2c7863501360c7c95d8ce7077e0b4a1a6c5150286214c2e08ded2776444c3b482ab1dc632d44558741267e058c2d384a70136480442c801707ca286c9648e3b0b1e36bcb8e80e52fd50d164268d60863f163c31a83eb145238ec4b7828f2066313457b42dd96fa0a3c5b142d396260a3c58742cb913e5f5210bc21719c10a665bf8b65051f17342e180cb004a009a10bc5c1051e085c81580cb0b9a1c4c53482990e921d343ab8b6529e2207c28a88ab1da10a6653480cb0b9a1c045b190db0f0229a406585cd0db21c3c31d4217851e18d401280270b86170410b884d16c621ec43b8d6108021ddc59c89410f561ed45348b650e9a1c3438c8b612baa2c3a147c6350e261c0414781fd1f3d0a3e5c087010db21704426887b10ee3584200877712821ed45bf874d0e32097e5be8b811626270cab34217909a35fa0a2ce0d08ca17ec9984097a172299a01dc82b012e15b401d8b7b089a085c5c0814504c2529c99f8a9d074220c45028cef1aca097c76a80c9104a1134867881710ae1d24a75425f9062281467788250a6a14e42d38817102614540b28e7b114a1d245bf83930d3d09462d382278192405201dc227028a4cfc337882b153a0e841038f2f0075089e41580970ada085c5c0814504c24cfc54e83a1044e081ca5388030eae19fa113cb811812282c5444217828a20ac99f8a9d012e15b4550821703a22dec10386eb0742089c01d42179056085c28b8447267e2a740a283a1012e15b4550874904a203747dd8535104a169c5bd86eb1cf509463a4814510564cfc54e80970ada311c6248b7b29ee2dfa10bc181002606042d3882b154207440a2882b267e2a7404b856d16f61bac1d08e7283a31134a6c81c7902e07b20c0c82b15420604069882b154203740648145267e2a7404b856d038e2cf419281d103d609445bd41eb87420d320e8c3a104c2191c40588170cc2199c5bd9327040e10da0e3c82b267e2a740a283a1012e15b45508273038e2df43728831140a35740e8880b102e19842998e5116f5074604b856d105609cc0e88025267e2a740a283a11542071c5be86e5106228146b28cef01920d3c42b8859040e1d24a6c8fd083a320ac99f8a9d028a0e8404b856d1542071c5be86e51062280c64f8a0b1392037487b81d107ca57941168dd116fe31247f6969929b21ddc2a28d9316f50746989886516fe1ddc7f641c784a65794a1192f8830320ac99f8a9d028a0e8404b856d0a6a11345bd8207030200ec5028d6523bd06060a2882b267e2a7404b856d0a6a11345bd82070dd610fc1d08681181236c20a2c82b267e2a7404b856d15422c4c0e897cd16f6085c0ac8b7f0c96060421f844727ea03745a7839d038e1c5c0f58b6d0a1211ac0a28857245a2cf20f5d2bd101207aa0a2c7172f9a2dec02783b304e60514b4f959916fa091436e8295106207e471041c7a50a2e020c0c0970ada20ac58981d1042e06045504159842e025c2b6882b162607445508159030350fc29a4159842e025c2b6882b1626074499f8a9d1542111c9fa80dd02b206040b281c7101e14da0c0c04f04be06040a0425f8302184c08a81ad2f75071e0b397cd16f6297408b80a5038e010c5be86dd0c92097c59e8325169e55ec5028d6512c2142c4fd4177828205dc063425f876656641be415990562a8410b93f501ba059c223843f012e15b458981d12f9a2dec027933f153a0a3c0b28537101620240e3804302b20ecc222415984be533c0478c5f05fa05647e641c781ba071c9c48110851f08b42b68a5d03ae091c1228b7d167a1b74324832507160a3c3b18761106a289440388f1128e27241b585491b21085e41580970ada2c4c0e897cd1542013c99f8a9d042e20444048813102a14dc299843f088e034c42882b716f62c4c4158b7f08d6192c1478cb730360a645b6428f845a091c1228b7d167a1b74a0e83250716128a10bc0970ada2c4c15b882b03a25f345bd8aa1009e4cfc54e821716da14241478b7f08d6192c14c82cb05a62e0489186e7087e475c94283450d090b4e325804f063a34b450d8921064a432459e42cbaf9a2dec5be86dd16fe49945028831073a2d3a14ccb7f0c962c4c52e86d90e2e1c145c08b7d184a49944e289ed140a398ca9095df2832113c16e83111b0e24942d685af11050a3e04b856d10560744be68b7b267e2a7414787170e0a2e045be875717e62814a0c8b4e851f085c4158aa1009e0a3c88091b7204e122a147c82b03a25f34550804f012e15b41478165063e0a62147c82b1542013c14784470cd2448c3b48d6c851f20ac550804f012e15b40e882d30532034c147429980d6084433595550596312416891232e0a38943658292851f20ac55080970ada0744169821716da142403597cd16f6013c99f8a9d142614d429b8b3d10160e2c165877705320a3c3d78b8121ee40ac373906685332cf4550804f16fa3894324879f05322d3a169d7cd009e02344368447063e034c29b880b0596010c3d082d2863f) (ReplayFast.packedGroup 6 0x65426980048ad302a470c454988f6189229ece7725651476012870d103e21244fb44fb96fa2e0458986e316fe00dc3a6825e89ab22043d28ba919b5133e40f9746899737fc6bb88bc895b091431f44a398920aac0b187412592129c00b448186721c4c69588211a9e5fcc02885130aaa213c4fc939f1ae24454296810923d911ee66788b92c71011e41080471c1a390c380978488df13e4030898688d7276c222d71b2dd1110633188212cee16dc28a81432ba2399c215975e83db07b417141e39f8a597c3978025089a137430a81e30276539c29c8771180110de22688a6884b21243978025021a144c30085050682444c00b8c77016e055ca8d44138db619244b088f123ae27144f689d907731a8416243939f9a0cc617a8c3285a71194440872f1d7e52c4023886f017e014215ec3fd2a650a665cd847b173d085e62f887e83bb197c28e878c82eb208472f865b0dea58f2037c21702ea40ac440820f03ba286c0378bdf207101be14c8175004e0af42d48a5d279a17542ec88210b5e16b40ee8a1b12aa18d403782d3042e40ac440820f061e026c1cc87d122b2215c207865d106a1d2445c83e7180e163a14cc1dd1436215c03782d30c6a05d415e93cd2cbe30ec1d280270b5229742ea85d90b5e16b40ee8955042e40ac440820f061e1d343af8299106a103c424865d11720f941f3858f0662303461042bd97f607762e08175205601bc0ee82bd06de14f4520436f8cba212437a87af0b963b2491a927b04ad0d3645b894c863f246445e42bd80de0b4c0ba82172056220410786352072077442485c1057a1ddc43f83e510ba0e3493d858e857b05d403782d3042e40ac440820f0c6a1ba4af441dd842e05d48158881041e01bc16980270c6a00dc14c874d03ba40e47a0864b13da33bc46293c310a9083e5348b8083bb0a6410b81752056220401b893500de0b4c31a874d041e169c0ee809b07324b8c36c919e83bb085c0ba902b110201bcb2f8051057a1b640ee42bd80de0b4c31a817505321d3418782172056220401b8f52841f0a643a6863500de0b4c187821702ea40ac4408037114a287451089f1115a1f5c107828f0c320af404d965f1cb90af618783990c21083e03782d30c6a1d344528a1d13e217f416e830f099628844568a1512ba207c49a8175004e29745af85090bb2083c08b93ad14d63f1404d858f0706406c192971d082e0f9c750816f147a2a9c2c3420f82ea01bc38682172056220402881dd889a448a037c17503ba40e403782a10135076e3a689d71436216c7fc406f842e05d48158881004e076c2e18b8103ba40e40378a1b0fa2212419a406f8c6a01bc16e81db02ea009c28481dd20721c3c49a82bd0b1e0c9474f892103f219441078298857b05d40ee957d20710aee0bd982683b701bc0ba81dd20721c3c31a93cd03b60aec32e97c323f2026c42c8a1b126a3a7cabe858e8577076c0ba802716be17142e48217205622045b38a5500de077481c881f05ba18d401b82990e9a3db450d8a1d126a27647fc84931b1e2bdc15d8cd501350aee0e1839b0c224c644df41db842e05d4815888116ce077481c870f00de07e410782990e9a05d4815806f03ba40e438781f9041e0a6410b8881006e009c5af85c50b924f345b3881f05ba18d442a8261143a28844ec88ad2e9a076c15d820d1b1e23ec57b88b903860c1c1728412841f207c32e97c30d31077603782dd04c205d401382172056220431a864903ba5f1c04d87570db62f7c50d8a1d142a3b6c4dd8e3713e239e45298c91271608041078b5f0b9222ec45e8945057a5adc16e85c10b1e317454886b4857b106c44a832911f1083e71b85090bb227d44908c5d0652245435b41dd80de0b741308175004e085c81588810c6a170410785c30a1217642ea8a5d170207742c786db0eae192442b8edb1436287445d88b9137624844f888ff000e260c73c8a531432110415e981283bb1b6c3ab83430c92098427d88f910ae3b6c50d8a1d117626ec4f888ff14a60c7c0ee420f868601bc16e86490cde09840ba8027042e40ac44086350b822d7c5b393cd0b9217140d287570db6390450d8a1d142a26ec71b89f112ba2f5c45d88ff18d2083c2c7831f041600346e5927b0eee1ad421284d4863f2a449d4420f82ea009c5af85c50b92085c815888116ce1d5c03782dd0c6a1b6c33781a5143a27c45eb88bb11fe236c51088ad143638dc71d89bb1c82192413085c1041e0a64424831f0eee21fc1f2834d057a1f6c30c8412869b082c50c93d300120dbcb718366863f1acc9d493d2841f5294350820e80df4cfc037420f8416083c15d943280df085c0ba902b063e163c0378299110200dc38186a304c218d4be3809b0e9a1f4450d8a1d126a38ec4ec83851d3e39841929057069a3a94392872903e2195c32c82bb06d60834053889311f50d360fc8299042e05d48158881006e009c31a84990af6126c44d86470c96196481c881f0d325b449fa82b7041a23ec44980a7125d0c7e3818a4282eb14544108853063e2efc10b8025111a050ca1c834d107a1f9c1ec86fb0a724afc0ba90e8869b085c012888d0c6a032c410834d063e50e4169851510a61704629805119ce0ec404d87bf00d639bc1c98e5f1556058c6f14393aa0e1374a7881392d210c7e31a8217004a22340658821069a)))) (q (q (ReplayFast.packedGroup 6 0xedca1d8b0d15ea13742b78b510c921b7c10385ab1452289c51689bb126a38dc67787371c164c6411a8c27212226ba2d5c56f06be0a3c5a98ce51aee219c7b1800516aa0d4401388390a124df42c889a889b302744108277285e2d4c0658b4f051e51241c1871306862cdc19284d9161a0f042d597092d320594b23813d0dbe2d422d5c53f16a628a45138e3b1c6e33bc54a8b510c2a502c0e844d9966e0c94147882114a2363c57a856f01da13642d58a291c76344c9478cb91bfa4834286864e8b5720846c78af50ade2cdc1478a5119ca35dc43197091f1a22e4bdc8b510b5633bc79b9091239a20d22d5c0ed127e262c65c86af202d128e4e28a272f250d4619c814310a614544109113277635c47f285bb094601b209ecb5301962c3413b87c906860d4409e844590421c1cb234351961a2d4c11b8387019602745aa950b20b6170403789cd0aca251c958427796a602745a78b5704ee2d6c012802710720d445a885cb0036192436d9375040e286c21f8b0d1a26009c5a78821286e363c59b8af5241e229c5a54351813a0d445fc8fc486a30d0c226870d0c065ffcbbc97c30ee109de04e885f03fa5a2a04ec72f0196047404e883b2d16073e7e28eb7287618ca04ec72f019604745a98b37039e2c3404e87c92ffa04f649d8b50813b047459b81cf064a1cbc065882106865a2c42d809d027a5f0c32e81db02ca55142258e1a83b721443f741cf823a2cdc19288210e5e032c291968b0b5604f442d809c827b2d5484e8b5716a629440e785d7027a2d2a0e7c74d2566413c741857d144d04f632885c10bba176c0ed8ebf1c6e248422786bb0a1e1444327411d90421cbc0658343027a04745c38a65039e0eec5a0852305122e4c064875723223ac4b9380e50b82313cb6741cf827a04745c388210e5e032ca1b870e823b20ec1a8872f0196047409e88210fae073cb8f915b0fa216dc13b41cf823a04f44108343039e205c28a8445180d073e08e872f01960d4409e87d727222174397813d01960d4408e87d710a2208419c8fe5222646040e780cb2722058c0718806839f0ce44288343270e4b2407188410a6e034c06b92e507f6005c0e7974290bb20848c0885122260ce47f2872f01960d0c2e088072592210429b8d7101ae4b941f283fb27ea550c00b84bb05561d247d148418b4e4fbc42c8d152401201e0a58163016e009c9b585090b4e38ac42c47d78e5e032c42888210686144c9ed91130fae0ce478394151fca005cb7394ed2592441478c8bed2f011f5e289971f22b60c941f587d11d66332a1a8c72f019604f441083430a4650dc6c7971f2e523c3419283eb189a2194b2587810c9229b44e98a470a0e2a3c86d427781960fac9c8882b004e038c28492d104ee1aaa08ec13d104204e442b8a15193e0474291872f01965c941f58350823b047439780cb027a04e442b8a1b137620ecb6c84b92d05047639780cb027a2e1c08e870f984620ec5c9411d827a20841a1811d110e5d4c42086ca823b2e4439780cb023a2e4c33c8351a8725c7a09ec72f01965ff409e8261013e55f47e185ab023a201c1a88b930cf22d022d5c70f2f8619742d543518e5e04f4abe809f2ffa032c1a88b03168a584c3eb43518e5e032cbfe813d04c2027cabe8fc3100e194408e83431e1a18343a68f810cf2286c50e8a1514422934579893513b2327c456940d0a52216c7fc96d32fce0d4424d84990afe15ec45e91a1064e2252403c94f2c2a2c043ebcc4d2e4904f640387d710b6323c09e885c836f06dc1f7951e90f7286c514885910ae1d0c2d78bd290bb458c30a413d8e5e032cbfe811d10b6027441083430b4e16f49f788590c3e4d1c15b8a1b143a285451083ef07da17042eb85db121e38dc4f889d9193e22b43a188bd123204f40118b670a26313c8d29132827b04f45878b191d7e1d34328974d089e47ec35d413d873225cc187813d2e96105c5b2875d20e220d40de8b008faf201cbfe872f019620845c98b17061e217442d85a7191e216408e8b91143a1d344f892e30fae1b6489684f1089a50ec246485d8e5e032cbfe88071fd22c5c1cc8b93023a2e443a68f8125c6286c36c89f2900f5ff439780cb1042216c4038b9314ca2c5cb088b410512406c55d80c90b4e3c645b1485b904216dcb3b88530a2a2fd4865971102c5201e39780cb2ffa0d0c04e88070b4e16f49f788592cfe33bc2e085d708d2144c75f825d22022d14556880f90a25cba403c0cb22b6208486583410fa22d1458587810dc604f49718b430e92197442880550fdf0acc75e47d1864a0fac3d0802b14da35ac52247a187d60a2435580c90a0e14da3c6c3eb08711d0e6ff91b111711cee1868c1a8deb029c1b446e98562307a0a3c1cb01fe051a365c88725411ade592867f96c22c3c8bd8b4a84bb0c941f583851995096e12d825d2e920bf4a994673806e4efc145451d8e1a207c011809f0a3a00dc3398b372b264baa339c32519ae216450d8a1d1d7224844f881f90c8e194434c8b190e925d2a061c18f018518fe440863b909a186657093bd213e232a308ca4b16c1183e3818fc108ca2f242b1886f200517664408cf68bab520c84f45cb96ae2d447208b528b2722044268c7f0689161e64f895d10ce161c43145918b8e327c4ae88671aee02042c181950009161e6bb85810b06) (ReplayFast.packedGroup 6 0x2d148bd8b3f009227f438c835b2f92408a024c3bf16160ef45908b370e2a2d148bd8b3f061e2cec1c18b3d0b52216450d890f126a32548cf80490276539c1b2836103f22d04371827c820320fc0128515257a14dc44684c721960402263c4c704d51c668ab844d038d1ad642c8d990d691c5627a8b0b167620845268ce7107e336c59b8383077a221c5a48b21167a49fc2d488591436285449a8c9f12ba1ad438a8207167d1c560fd81f9166e2084526905116865c2c32d8bff02ce0a3e9a38791051d1ad675c834f100a0c9c2c18581268e05ac269828e83ef0c9c1948935264225740fb834e89eb1c546804425966e2bcc3978b3d0386009459d85a9167e50bc5a2801b143e1cdc2128e3505a6163c7ea8b38884b009459d872f167a2cfca178b45003628844568a1f0e6e28744ec89f1143638dc4dd8757166e2bcc0e18b4113222f5c72086491cf210fc4098b0b19aa1c645908f0d082208041f282c5168610943bb87b70f6a3dec00b84f109ea062c2418c5d089e1ad2212cb3715e61cbc59e81c3004a2cec2d48821109221fc2e086230ade109459c4813804a2cec3978b3d285e2d1400d8a21115a417459b439390422cfc59e8d8f16162cdc1c98025285e2cec5a2917b00362c8450d93ad077a037c00a89bb16823d141ae4393966e20846c78b0b022e2cfc5a48f1307060ef45428859040e45ec50d8a151d722d144dd89351a2638dc64f83230e2609ac1a7885101923f9440983bb0f3a198c8d78bef23c60e4a409cb49167a3a041948805040e045c5268c6d0dbe43ac04085e9087e266429c90f1083644dc2ae8b38900f52ac9d083808fdf209c5d947d79622009458f47d184760f9c1b340c3941e22b45018be701851f3e3e7804b032306442074771a7521acc44881d925891c3e37288308d770e9c372823710622fa49d541918322105a327c1c5082d18ce23286fd1bca2f64aff81090acd029e1c88325140a35941a58a0f115a280c5f392d51a723edc44880a72235180e1c883eb0c064a9c68f4603945228bc69e88ad1066187420845cb96fa15cc86a8db915fd089e11385cb1729089e1309327170e0e648da8a051aca357410385a723be0d3c11386808b972e1c2d3811d16fa16a40138025172e35e42e589351436215c6b881388b972e1c08e8b7d0b52009c28a8821040e0e642d39085069d11463db909e808b2d4c0228aff0e5e2df40128b710b521142022c72f013e207c3868045187e078a228c72f16fa009441084510ade2d8c28990cf089a5eba228c72f16fa070c73486230c52170403784f10e1a144c627845101b60b8c33095c08b572e1c6158fc904d60ef458b8e5b1659162e384844d0a0613cc246821f00a115266848a8889e71c24226850327de5f34ad744d996fa38147b644c78286214c06e8c490b164eec9fa8ee301a5111654f8c17002d036e412913281a3209c06d80d117fd0f1e07095fe84ef283439b8a03193e5f720ffc12b0196216450d8935013a218c68f8343021a09dc1cf8027078e07fc85843c790ce0f941cf885109020c8c19c8a5b088a588a0ffc0cb10b2287c39b886310ce0fbc6bb918f078e1364004805d03821522004c4cb11a223ac42c8a1f0e6e28544ae8a1b126a219c1f78d77051e0024193814f06960d242c280cf03fe131a26cc0810f222e42147c859142a257443383ef1aee132c45d88eb128a160c2b4828e89035b1c609427786860e7c065809d0256141c409851502ca009c13b886710c637fcb4c83e5216216a442c8a1512ba16042c184d30296132caae88eb07c615a40b3828f9a160ca40a74277868602742898515004e205c0658a29144e38ec677885910ae169c2d4874912de301c30a8138821b032c04e834310425fcc08688171026206c02a85130a2a44dc01382771452289c71d8cef192625ba13bd6992e15043604e8719107e2234bf995fd0706032c0958343021a01bc13b828f0b4e216450d8a15143e38ec64f873712de347c5798dc116710a3e1a185370a66032422383412d8e0f944338a29126a38ec730896f15e6415459c4277987e214409c93630631043604e8719107e2234bf995fd0706032c0958343027a0434b76813913820c62086c0cb2fe61c64086834109e60f943988f3b046a1efcb7885c12a861d247238138846b181c2b293f3182504f608683410e3220fc44697f32f72214488984f32c9a1cc479d801727760c6c38c941728860a4c3fc847908fe526c29c412b813a0d0c5a78b53104209dc38982351696144c09e8d8f021a04ac2d38839051e450c29b911f10a6444ca4d80d72aea11c462484be827b0d0c13b8713046a2d2c04e8b53090213645a88b370a2650bc58686df027904ae1a187130902136459b83250a2650bca248383019620845a783c1021a0d04095885109e60f9495444f38a262084b63853711c23152095cb37064a0d0c5aa812b05151366289844d0c060b8a095c513019628546778c9f19963d8cb9f83e50b8204ac470911e8903144ca1780cb289220845a783432fe60edc586848116aa0a3c26c8a1519de327c2518f632e7e1b7c2e0812b16a25054330936689b3208438983430516215422687491f762e9486b428f8a26169c41c84f3228501062d88040846b027413b942f28920e0c5a980cb0e261f244108a51169e14fc14784d92fe6)) (q (ReplayFast.packedGroup 6 0x34205ec02716ee01d42e087c902a602f43768e850dc22c444ef8b70817b009c5bb8b790143346c418407589da01d417f81b11dee51ea03ac02716ee01d45bc968d0f5a1eec3db8b7516e22dcc37081530e9a4b7a03ac07516222d340138b77074e1ddc2e0886320ce28a437686eb0dca34f45ba8b6f16e2105406840758eee17040508b3b263a21a45148d3d05e601d42e08777169a009c5bb8869145e22b45148d3d126a1e8c5b8879d09763a1203ac07501422cec2e08777169a4c744348a29145e22b45138cef126a13b45b980bd104612ee0138b770d460e4452c866f00e210e621c832522050bce0138b772af62d3205ec85f0f7a1f1c179923b0ffd02860138b7710be13b43bb85c10672054c431906714521b6469e80bd10de02845b896ff0f8e1b7425d8b6f29423ebc28185610212112424140a1849a02843d440bd8f4602f45b847a382a6009c5bb8b4d178a1b745ba8b6f0f462004068486f804e2ddc3de95051d0a4f2c3be407590de2de43bb85c1004e2ddc4318a29144e34f4677894102a620c44b58b6f0dba2dc43ce807510ad25ae0138b770c562d34068894f8a7e293a4a0cb750eee009c5bb886f16f217044318a291a7a18ac2768b4d129e1df425d87c51282419c5448e852f9a2c424a0c02716ee0e441d383a91281253e3bb802716ee21bc5bc85c110c628a469e8b4d10020bf44a6957b20ce2cec1c183a906fe040c57c494196762c444a08af8929b2dd40138b770dda1b847428b1116e2196c63549478a1a25824a0c24d2925244e192925e8caf140c38487f4896b0674002449d85ca127204cc2b10556026400b93e51225127639387290cae12d42688977093924be0138b7702a61f245e2892f151224ee5b8824b162124be0138b7716ea2a245e2883116222dc4a5a8e84921f33bc486cd2d16e524165b786dd16e123c60138b770dca1bac5b884c716dd22763b08882904734b45b7456b9bce22742b5421d82e2230a0a9c8f102a62d340138b77074e0e441d48b11043a2cea0a9c02716ee208c0a98b10904723c40138b77033e241457c419f833e208a482c3a9169923c64788b26888b1c5c22248f1804e2ddc1ce8b4c81a3009c5bb80d116220e9c41886e50443131c5b840d1804e2ddc5ae870901a227944788af90eda0742068c02716ee0e741c883a9164e2cec57c822101a22eaa478c02716ee20cc01d93ef2f9923ae0138b770dce282c417957b1c062cec5888615115123861f488bc91a320a457248cbad1a223a464c02716ee1b9c7c4957a916f10fc7d6468f8e221a3a455c6470c922dbc388980e8fbb560c3ee86b30d62076448a889525724b5a3d9c33905fa4b2415d8380817b13b412687b3017a0e02454cb6d004e2ddc01d85731b722be2452c6e516e121764918312908311340f64807909a0ff419c87ab2d4e451c0d588069027070c57c4715804e2ddc8ef834f069234b442c8deb01920c945b985a716ea2cec38a8719804e2ddc37586dd162247dc5b84715a02a1a02250ca031a1e282c4e48c7108a6128446446558caa2262361c6dd16dd18560138b77106255ec1ce83a916762c9c10ecaf906720872307cb97004a2dc223bc33f08ed163e50d8a151c76327c433977e8a9f40ac03697a4898f113437b865b22ae131cbe544e790663804a6644c980763e72263c825089a1bdc75388a889131d1439f95b109ce3c2a22ec8250cc22ae2220c663111220845084437a35a2c92212c79d0ff110360d793b0850b140c37e879d0ff2198c42880692ef61cfc39e82db05660594367804323c60a149f1967509190efe0b2853701ae4fd21dec16510522b6a1c9c04f0526165c123801706cb034c4d54101804a2bcc59d8101002a2d1c6a18dd316422cfc22687ee86c320a4482435d904a103460843198c9236441748c5c84fb198c4248c6e820333b459e401584fa2d2418c810116162cfc00a881315e509f618c827d168256740808821002a1c4cbae8844863309f40808015054301443868fc5187e113426e84890782144c22e94c70466036a13ec101002a4cfc1e08a7a8203208400a8af302020a8459e83190b1e2ce42b7827d168a2cdc0e18e6b0b52009c28a814306ba1b0c05c435d8e06153c331907f1cce10ac290427d8f9209f4150801513fe1094446431982020c643078b48863304041ae8b451bde04046d9831886bb217c15081010e061f24a3942a182021c0c410883f0542144c72b8e0d18e618ac57342a1820231845a2870304fa2cfc5ef8a15193e1cbc5a482a1006e4cb441087770d9a117c9ef824714210a863818a99088202e213ecdef020320840808b3d0e5e148cb8f82a1013a2c82080c1010b4e005413e8cd50c2a2c84212810c84fb183413e41018c1a040413ec01519aa2c840868025086e1092080c01515e62cdc0e1860d0b1e2ce4024c56f1cd5005600a8b2104fa2cda00ac101009220f441080df1772597c59d8b3f275a2d043898015168a0d74b8f81f90e5e390459e427d8202012441e84c90202012441e8fc51616012459f917b0e262d12024c82100922112080c8211f92322c41f8b3716162c843898eb7168a45ec59f4049877e2c2c59b83bd1642208441f8049004a09f444681010b4e0e4c41092bd06b7311c0e8427d910e2d148bd885b167d012641083bf16162cdc1de8b210e2a) (q (ReplayFast.packedGroup 6 0x20945b8802716ee2d3410c93ef2f9a433c29a8b11102e059406483a70d3e07e410d8b271902506210cc44d104a2dc45a6802716ee066458883a7049e086434f88190cc2197c34395c1010a4d0210ccb4d004e2ddc0fc82190446059459380db28320324640424f83322c442268825169a5d6461e41998e22391a006c08916e2140c0068b6f0e121134246819911e22c44be6804f27de162c3b690d683332094384844d223a2dcc32885030906113c03a8153004e2ddc4188a0b13921ac46ef877716f2221425d865705a23362006c07502a6009c5bb87c906be02245b88b4d0c1a296436e8649106228145058a03141e33bc4e48c9f115a052442b8e730ec61d842d388c3263e4a440b895e3110a0b7c5bc92c307de22ec03e8969125229e4006820704c62c9c8bb85f510c25a62006cd6519de357411286810886002c00688c1084105260138b7702a620c44878a04811301d40138b77098e38345b78b5d0112052428186fd299203640a9819923ee2dcc6968a1b1a7a279457c89b107665a7a0ccc14902a61bf428194c9004e02242638b6f169a2ddc58891b5140a33bc0cc879d0cc641fc8d7825302ca093c3a48de0849f009c5bb967b164e20a47334199921a2dba0a4c02716ee2dd42638e8516de054c7614089898e2dbc5a68b3b01121bf44648b748113022459d8b75017b131c5b788c91699022603a8503017a02245bc88850f4a1fd466c82d10ff902f62638b6f017a1d241428138817b009c5bb8b11169a2cec1c88d09236902462818885029102265a68b3b004e01d47068b5d16ee296498e80bd140634f464f8be7155e2194593877713622be499185711de24eac402822d0122022205ec0bd004e2ddc5a6839100ea38345ae8a59106627942a38af913622c9cbc78aae817b2d342638b6f004e2ddc1c880751c1a2d7452c8d1f014228a45138d3d19de279457c89b1164e0c94549867710ad01d65a6802716ee170405e819916ba093c1798b790efa054c28185ed16e21bf42638b6f00ea27947018af916223e9402784e921521234bf78ab12cea4c748b884292a8501d65a685c100ea066412782f316f217b45b884c70dfa140c013877d017a28145018c9f1a3e2cec19c94c9082a13a485480171e7e0e041bd97ef035602140b28374810b034c04283c8882b2dbc37e802716ee105483f900516e610a48f845ed849e2d341798b7903321df45ae80750b8203445018c9f1e6a3d8c6728d7716e617b4130963b0d862dbc38487670c291b0e0138b770b82093c5a682f316f206640688a03193e33945ae8f351aee17b43728075017a3d8c5b99533140a35946778d5d02a621642d385f5164e182e10382248beb0594414886b077903460a9802716ee20c406886c28bdb228c4d1807d12522c441278153169a009c5bb82f316f21f240cc85c10c1a17b45b780d10d1e280c5b98c9f1ec517b636e88311ce628145078cef251222b48e685b50626578a179ca39049f0bcc5b9824f16f25a345ba80751f0233c449742f3804e2ddc0cc8b5d0bda15c457c824f16f20bccb4680bd00ea3fd4315827310920af483b81650a6e3f9406945ed85e6093c5bc968d004e2ddc5ba80bd00ea17b431581531066281467783391b4a0af49649077056234d440b8669016e14da2f9c2b10cba34d22f6cb791e565092179c02716ee2d3459d824f16f217d4b468b7503322d7405e80750b8224bc5018d0f1e5623245b782f30a0e3efc5f18af90c5620340b297c9055a17ca179cb4d16ea2cec4648b6f049e2de403a8f2b017a433c3158878849f009c5bb8b7502a6093c4188a89178a3a145888def16e1093e42f8b4d16ea06645ae80bd00ea17045028a0319de327c6f897e710ce3cd44318d1716e64c743c088b906722144a998b710cc65a1405e80750672198c69a82ab10a20664127860b09ca4b6a127c60d26b20d641f1885710b2059c4ce4199817a01d42e088010be217bc2f68b7903322dd41278a03193e37c4433886316e64c743c082f30672504483b8c0316e1093e5ba8153004e2ddc4188a89178a24ec4a6419982a617bc5bc8b4d00ea170412786d903322cec98e8d1f144e28bc67788ad10ae103c3a483030c2b1fdc31687f88333093c36c8801017a01d419c86150ac2157c0cc841510221e8e1718b6e8c2b009c5bb94a107022c4412a88a48333093c36c8801017a01d40138b770ac2116420a8199055a2dbc5b881090dca2c44281844901f9093e0a9802716ee17bc5bc8801017a1704418906701422814501931d19de327c179885910ae169c127845905620ab409c90cb0211116619c82fb85760f72127c5ef16f2009c5bb81531062281467788570e9202f440085c101424c7419c8075070208b412a82f5049e2dc4aff8567131a538c5b942f3867220444288b730f162dc412a8a57070102f62e08b4d004e2ddc1f281b1017a023c17d84590c2a2de4305894d05e518561ff80bc88b302f41ff84588977140c38487fc88b30f945bc85c1017a12ec4338a2719de1b6417880750a06116225dcb4d004e2ddc5bc83e505e70fe459d83910143009c0508b76817b06c41f280750b822d340138b772d1a20045688b79080e13a405e8b7505e62dbc20a84bb16220e9c68d91b489772d345bc85c11a36185220ac02716ee1bac36e8b110bbe2dc2179cb4d1a36) (ReplayFast.packedGroup 6 0x23c15887411bf21cfa03acb7300ea2d340138b77073a02245028cef10ae1d240a98b6f2fc22dd43cf80bd16e2198c37e8e2f22021b3205ec00d16da009c5bb8b4d16e602245028cef1e6e296442c85b116de4734030897f116a24a44488835073a5f845ba88570e92169c50788ad1aca357403a81a3017a19240c98b11294629e438b8af90c3a0894100867b05922d744ea93992d3a3212164ca25094226dc10cc3291131064e5b7802716ee2d341ce860a82a70d0c32e8825089a319470d40bd804e2ddc47886dd04322c42044c1a3004e2ddc0068b6d169a18bc0a98b5d0db25304884890480f32d345bc802716ee00345b6808916e202f45b780790c5e054c87287f30db2210457c4079969a2de40448b71017a2dbc0138b77073a00345b68a59140a283c67788ad10b2215c79b8f810b621d243aa8b75116a24a403c86e514f207444094079801a2db45a6802716ee281467788590b62296479b88570eaa22d44948a3711a62f4c4a48b7901122dc405e8b6f0b4e098c7c08a0f115a283439b8a0b139235945018651073a064c1648349069e0ca406781c31f6e29e4a6b83f700f206744d742c9940a33bc42b8f8116ea1d2405e8b6f03f203520c9cb6f064a2eb447c40bd804e2ddc36e8d2d19e2054a044c71d169a009c5bb839d001a022459d80bd16ea1e942638b6f269659ec7ce8b110076400c0c942af855e174445e42af940a280c6778c9f0d26218a154c6630f6211b47d886cd045a1b645f542858d661ae4329845684c700345b6802716ee15b4527424f89ee44f210ccb6f0cba31920d1c07502c9054e0138b7702a620c20a4c00d004e2ddc289803b02a620cc5028cef10ae01d45b988170e924d2c3a694d916e9049e175849c80eb01d40138b7702a6049c419407580ea21443358021001a2db40138b770ae600ec57c85130c0227543db82af1f99049e5028cef00ea049c428866b056654dc3da923880eb049c1f2885100ea2dc4335800d16da009c5bb8b790566054c0a481a3140a280c6778c9f1dfd068e0a9802716ee20c436c86dd0f45052628987f3007632ec6c44127804e2ddc0a48b6f00ea2dc436e81531062282c4e48a051aba049c428866b034621fc3bb879f22ee2dd41168a5303f211da0d1c14916de01d45b88b79004e2ddc36e81531062280c64f800d16da020450589c9140a33bc52c91cd1e6e2a6c2e996988293214433580212a2205ec81182c8824f54440d580a182f6007203ac66b004201d442487af0142532c019805703de0aa456a86cf22024c6c7178fe70ee9028603a87af109219ac010812707ca01d43d781930142440462140a180ea022459d87af0cd6009c5bb8ad50d9a08b412386d916220e5441b8a0317ce0d9c192807080eb19ac010800d004e2ddc5bc807507ca054c0508833140634f464f8867226e399c1f2802716ee29644148b2715062d32050c15307ca064c2e08f930db2028203acb790292064c03a8b3b004e2ddc0068b6d14b2054c4198a05140633bc64f95332d323e343bb879d0ba221945ba885710b20fc43ae875f0c1101d6428833b1e7e54cc1598074832700340138b771c1a00ea0a4c851001a19ac0108e4b0c0e13b4274951700ae379c1238330824f015c0d881ef2a2e3b0207cc44708790226013800d02a62ddc04485d5007633d404485c10baa2d740138b77001a00ec99f8b2707fa0ce442f8f2b02a620cc5018d0f140a35946778b6d14b216cc2d8812701ca06bc2ab94510a0e2014286850b10f2215c07c83491516223c9a591f71621049e04485d5004e2ddc006803b267e2c9c1fe833902a620cc5028d6519de357479f838102ca093458880f916de081c38a40f9904a247a068c00d004e2ddc8da883311522c42044c00d004e21346b0927b0f4a223a03ad38d28e901361e3906e801b2d340138b7701122dc40068b3b072201345ba80f916f24c740688a05141e33bc4568d5300ea140c5a692b50c7903465a6802716ee20c406886dd11e2144c5b78b11219e325c623819927dd03e603a80270a062ddc442931f19b2190c2d380f90f5a1eac3cf812703463fecc10895b16de1b7473d40f980ea221432181b50b4e2d34763887c809b2cec0a48b79009a009c5bb8b4d07222f143bb877916e6212407c8b5d0f0a1e0c50788ad0dc201d430694bb07ca064c07880ed117223cc63192b683272d745018be7004e2ddc5a683911b5e0da435d93ab164e200c4028b110d5e26c41b1857115f103e603a8cc927b621fc0d683ff21f901360138b77169a0e445e28a0b13921b8403a8a59009a22ac588823701de1ae42278218809b009c5bb86e1169a0e445e28a0b13921a845068d591406343c5f38a0500ea296464e8e3f0d66113c588823b043214fcac1845501f22584192832d164e245444a89b111662be40268fbf0ae2064a10cc02716ee2d743f985628293009c5bb8b4d16760e4498e8d56801b02245b8802716ee00345ba86e104322dbc0a4802716ee2dbc5b88b750dc22d341af807502a61d5c47584b9181227c44e4955716f24c0493d87772cc24cbca6e818b1b963172111c16510d60efa10cc089001a2dd410c82d7011200345ba82190e9211345b88b4d27de5f348678535162205941118f57164d088e0138b770dc2506450589f10bfa37d45b987770f020af45bc4219889a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xff439788211a0a0dec1db8480801f0024426814d07fa003c0e98265208605ec0d4801c83a70024426814d07fa0ce40df8a6323920edcb6381d31d76043a0e9d3d5035e49ea0dfc1ef0576066a007c009109a0534397800f001a0ff441083391e7e199c1298e5f1ca6298c8e4942b2f8e451c1c183b708b20d1414d81e9107a5ce434c813905be47648d58a1d12a627649c18c4110e904760b288211909038e335847681bf5a64959404982f205f475d40478a260ce44288fe522260422004c009008e003406580df01c63a54b458f9f111a16a48769729038604740249390823b208419c80470012037c06580e31d2a3e7c44690ed037e21447f2851329da444c6b78461282a12041fd860681c7037c02380cb00120034410835f01c609ac08e97f3039e171c0dfc00d019604e48d58a270b52208443181ff037e3dda0e7d4fd02722dec5bf8b7d1626046636f8118823b04e47b3806f0196218c858811d037f0ec4a24411d801a16a40658863104207fcb0640e390424cfc0718c07102e214419c80470e265124a1c8c53287612041fd83f92776005c27f848b0ff24404add82da81c7011c3a48c4910ae285464f85551042214419c8fe5019601bcb4c886700aa055c1f2873307b9037e02381fd008e0024383844d1f8a50ec45384dc8013131c19c80df0df6002442891af0cc6094c02a4009801a032c023811d267e215c50f8737142a257464f8a1b126a26ec06f86fb18a650e41cf835f01c601bc4318009165229745bd8b13169e2bec5af8b7f040e46ec28491ad0f22192c3c986b50d064c64265816d0b5a10744ac400992ba327c1cf85a900122d2c2848586801316a40048af11b822c92004c5a905921ad40df8b1516c22e242848008837f16a4103820116322bbc587828f0ade06fa071c6fb18a650e40288ce10fca339a06fc6c9008f032c06f80e318c2131c02383b114f5011e5c59371162a2d44187811d001a20845958857143a28544f88c9f039e2e2401b80472bbe50ec89641cf823a208419c88511806144c1b4404797162e243ef80470cfd038e0e7809d01be032c0068b2b16a22e1c6148d2b2c962e2c36c9439162a038c5f08df521b6144c4f58c991711038e3a4813910a23fac40b8165181a064cb12833b0f89037e06f800d1076038a08cc5250945038e42880e3013a19bc9ad83df0231038e40880cb1862318472b81d301c62d2a0e9c0370cde04e41b140e3806e19bc09c8b67161e5b7c5b240df8cde00340658821067220ac0fd822b01be50e40718c61065e2d9c58d85950bae2cc408e8da910ae550c1578a1507ca327c5338777010e54cc7f28440823b1d244ed813881c707ec337811d01c6049641d935a81c708ac06f9439019619bc61480231726038c0928b9924d64aca092c76b076219bc06583391fd6205c0b28c0d024a3084116848907ca4fb4b8d8a7681bf08ac06581fb0cde20843e484b90eae037c9b8811d2d9e4d6c1ef93ef03a63d9c8c741d386723f941de82130959037e3ab80cb09721f2411581fb0cde003441580df16c6074c08e876b2d9e26d49ad80871fd605947d5969881bf1d5c337882106d234ac2ca86d92a1e037c1ef81f90d0a4fbc80a43698f92003441586b706c611ac04343639ece299a115c1fb0cde208419c85131e0e2efc323883b06d250e49ed83632dce08ac3b543698a263c1c011943927b601442fc804707f204749ad91c92e060bd422c43638a263c1c065866f10561f243ab852528724f6c4f696e700a2011c0e9811d1e824d6c7f5808683f7032c0068369110e2d5cabf9371204207ec60e822b80a2011a0fdd3710eae032c4108b4b0bae07ec40b816504a608ac591954b239108ae1298b0d0cde0d0c1b18b5513b608ac23b43699042210c6b7883f07060ed459186d9161a02741038c6116ae1d5ca864363a31258620fdc75706722efc6018b5523e245aa0a6c3fd0bb2164a004c89710b20e6450a9347193e25743c880090b06160435a84cb029a126c0fd889486770fe43d94331a362132a179c859268e39ac50a87950382327c004840910cd0bae6e582c485bf2e045a78b7b16522dfc8f58b1285a306ec1f78410859300a4015834e855f1b6441f41a381962e8a0a4c49b09262b22068c833007615cc0328b0681630e7493040718efe5ac2013c88326ed00360138b77169a4cfc593800d0162494a006c02716ee2d3499f8b27073a068c5b9814916de5f845ba885100e2217c006888b16da29642d985b10c062cec0688719140a280c69e8cef193e0afc42b91cd1d020fb43a48835135a22e483387950eee2dc43318263a3ee08be034977b05b61bf43fb41a3a67e2c9c5a6802716ee01c40068b6d14b21c7411080b10b4e180c1318b3b16de4d2c454967b162102c60068b6d004e2ddc2b98af900764cfc5938b4d073a01c442c8e7311e22c4445480651676068c0588b7084430e7492988331f3a16cc2d88a031a7a1d5464f82bf11063a041f682ae83472d340138b7700e200341108b6c829320940a48b4d004e2ddc038800d16da214432e81a3177e088659d931d0c06187a0d1c071108e2dd43c08220832719ac5664153922a0ca44a340ab86722efc60186670cca55ac0849465070101d605586f480e301d403841498292059205ec433298501e632f822e80eb2de403c80748113) (ReplayFast.packedGroup 6 0x192c5804073909a1bec3d28c2d11023fccafd8e8d28e201cc3fe84e905061b52089c749091e4652073c66310a20ac403481c92f3102a60c783e926d101b60b580a903be109c44c889311da233c2b480cf07d23eda02ac05500da059428a933f2a2205ec0a6406d81ce2084428911300da044caa28e6702ae058c0ae86632cc204f42df933f024904f64108851222601b40898e67016e4daa089c06d104221441e98fe480db208403682d700264fd40c2853680db2084428805501ce06b47f281fb00da14e40ed93f480db2084428911300aa039c0d6806d03f63f9419980c91786044ca8e866910a21d1462a813c80db01b45f84113904221447f283330226039c3bb8009002a1cbc16180cb032e003439780cb0bae33ec39783331042002400a821702ea5bdc1c285232d4a08aa0bac00d0e5e032c19983231042002400a8e6102ea1c84291822b813e4d6a0bac72f01963184b52832f02ea2a941b1421786660c8c004801516460274b528175161a2d441c38ee883f706140fd421389da138431e41fb9042015407381ad03f610b4a2741fb9042214402a80e7035a3f943348eb48227039c02a882110a2144c889811303f6055c0d641fb9042144c2238fba835b21440d6411382264fd20d6c3411c9e399a089d44310422144289911300aa0aac08985331d7606b40edc819068210b46b6411380aa144ca2182ab104221440048113240220641a08d6d17e255bc21985bf0ace158c6b381310c56210a089c0550a260f7c155882110a2444c07383d31fca3b440898dc502ba16fcb308124832f2b0c5a540e790420154a9980e70556088c7ca80e680db0ac41558851028637b4036801709ca48ac5ea83db273d039e02a953310422144073811310325a841a0411390a23f940b1819681cf0154a99882110a2039c08981ad9fca02dc1ee411382260154a9981651042214440c83410e8e04f621685328227039c02a818927ea0b5ca9988510e7e4cfc40c8669016e4b92073c1130312039a089c0552a660594410853681cf0154a998165104221449fa80e71cce5dec554853881cf4cfc331865d26d616fc397812480ab0f3c42880e702260acc75e81130e92208442891130a260acc3358021267e039c1f296e9027a0154a9b87b500ae26f4b8d97c3066a0dba02ac06f00a904f6089933f2dd2039c159866b00422144004872f0e623f3409e83e12b62131cb8d41139042214408983cb1fc9047620083ff0bf1044e0b2933f01ce00341f2882100120d04aa28e670c8e198c0d681fb03b61cbc20084ab09ca26f408985a70b52047469741fb82ca06b407381db07fe427c8808562835b20840b28e670cc6191caa28341267e039c00683e50012076c397840107fe005c0d6888110e6044c2d385a9023a180469741138e5e191c00a81130192570406981ff189e34bc5918b2501362b3c3528af082271cbc32381651042005406380e50c025f1c0898ee7087e07ec5968d45165507ee788812a835b076c0d6885101d607ea0ffd71d025507ee0ed8401035a0d040b2933f00120f343a096e90026035c08e8113018d076e00487311042059473386630c8e551499f80e707ca04940ed81fb1e7608d20fdc00d00de34bc2c78c9283b70474a7381d2824b027409241ad9042059473386630c8e4cfc07383e500121ddc09e8f3b080206b4ad295b10196034c365800d1a5e16a430f413dacc24b02073d33f1042214428a9113028600941f280090e62101c960813d1936168c25495451cce047433180e7013a1b2c9ad40e7904214540a180250012039c302413d804a032c41088510a2a444c00485a70b6e01b47718e670cc6004c42c82a5142a163464f886700de313caca80e7827a0f04a24400986722084004802510a614540a180cb01ce3f946b89119222a3b442db806d06a2058c446968b1f3e480496490ed07ca005c99f924119824d6c82a90da81cf076ca1d83b70762002419c88531042145440e87bf00d639bc07386610cb6036c38681632d8e13741fc83c281cf208400488530f7e01ac0ed83b7076214540fd89970a72039c0ff87132f41039e004802503b620841d883b710a61efc03581fb132e464419c8515103a4dac2d3828b143a276429c843f03ea07cc72f81d702720adca1c86470196050c0cb8ab50702039c2b182cf27b2073c2278a010bf21ddc16c93470ba6174445e8919053a1c9c5c88b8916321b7c49541ff801200940ed882107620edc42987bf00d607ec4cb91910672145440e936b0b4e0a2c50a8c9f2876032c1f292f906e640942b2806f10cd07ee0ed83b1076e002428a882110a61efc0358e6f28760ce440e81430cda058c380920107f20dcc2fc80c7245614b443641db801220840128fc5108a1c4c3b7945f28910156aa180ca801f0aeca544009a87201540b2800f00120ff4397884d10420ce4a73818903a64724682982703360bd412c8c032951015600780090e5e539c02a81d383120f8a02ac00907fa0ce48e481bf1a09003e00483fd109a0ce40078055057a5444159966102f64e34682814dadd2076a02ac8210012213419c800f1fca0ff43978165023a3f1c7688feb0901003e004884d07fa1cbc4108339001e01540a681d3021210c499541d382ca074caee84310a65074e426819b240252a47988216829b0024426833902ca)) (q (ReplayFast.packedGroup 6 0x208491f805500da2e44022874f003a002400a82dd16fa0124039d3630195012600e806d16c6011433780550012009400688810c8a16a42d5404580da20ac02481a300e62e1c267804480e720ac02481a3285e20ac02481a30e5e0094006801d00da0154004803700e602745b28b5f16ce1d348d589c5013e133204ec82b0092068c012800d0e5e01cc04e809f90421134a708fbc813b20ac02481a3004a0034284872f00e6007403680550012005427d85a9175e5f0404e809f00a21c3426e409f861e1b8c0048015071a20ac02481a3004a00342d4872f00e601b402a965f0a3a301204ec821109a00740368aef0e1a078a039c01d00aa2084004801517122d8409c8b7b1fa22e2c8d58739138a2bf4aa78d8f16290126004801507d620840248a29144e28bc49a8cef115a01cc04e809f064a21641c290570872169c3d0409f80aa04e43a48009003a4e9cbfe8b2903a218e204ec00900e6015409c806d2cbe33541504073801200541f58f670093217c0368009003a0154b9288652e165824bfe806e803b01b402a8009002a007402480730c7e032c09c8513013a2d44b049531162a0fac1c686d9190e270467385a706ae2caa04ec04900e618fc065806d0012027400e933f07750276024805500e618fc065806d013a338c00e8139001253f400a878b046e1b7c5aa96150a4a0e3449f8a2706da41ec4d9409d80aa007403981390c7e032c024806d29fa027404f8b5502322c3204fc07300aa007409c80090c7e032c2e78014813b01cc289882100aa007409c806d001218fc065804929fa2d4c1dd8b172c22321c43285a71452289c517932b26ae26ec29288ad087e2bfc341923f04de454c0e74073813e0154024801d00da002400a809d004a003408680a917122e2c58a8073170d04360368055001213ec5a740a980aa01b400e94fd00921dac09c852513da0274012800d013e144c4108037001200542d48f6d143626ec33e843f265614e4a7380c903fe180408e9745109a00941998e531fb207d4054409d80aa007409c804900da53f4004801501960274b6a409f809201b402a801d29fa002400a872f01965b5409c809d8ed62f92024c09f00da007404e82050092007402a9527001a00dc04f813900da002400a8f6d143628744dd8e3713e2276466a8b2f16562cb45988e790db60ee2054c19b03524a02024c09f00da007404e80550272144ca7e8009002a13d4974863f1e1a2cbcb0680cb198a012464381b3001a169c24788532242168a04fc06d013e13d431f810c813f007402a9527001a002400a8325068601b404e81390a2620840958385009248f40648539109a01b400e809d0a2620843008d8f088e04741a08480813b2084397852300a7027402940739a1a3a3caa7401d803a008432f844b00e6597c04f870d2ee901ce00e844b103e197c2898fbb0a722f0c61f8472803b144c40f801d187e5c42024c06d0012032c2898055002a01244e0812a80935834be2401d803a144cae080da803b00741a08513103e01b402a8009189e031c06b80d31d6e113461f9499009200943df81fd05421db40cc40498b7e433a00ec513003a02dc06d401d8092144c40f971110a6609c00e81ab189d01b603680551ce101b6263806d02d6003437d8ce7001202a4036811b0286145437d80730cca4924bcd97b080e70024054933f0782050c02a88210df601cc28a88531cbe05d400b87a902c6484c9928fee82eb214c04788c7103219940b1978c82d7002499f806d02d61bec05483c119cd05ae02a933f00da05ac42a8a15193e15e437d811b0152002400a84d501965b941e88175169e2c8c2e3914d064a1ddc49e932508d105d61f58e9d14ba2ca407d8b1282d715e403686fb02364cfc0548009002a3f442d48a5d16522c4c1928207070e13545a780cb07d62a4a0a6c32513f501b608d882100da0094b4b406d801a29ec1c1814d023601bc99f8055006e02a400480152f8e0b7cb2a88570b5246ac2848a1b142a254c4f694e5126a2574b288583064a415c490816b07ae22c40368e9e82d71f54a9f864b16aa4b8c58c414d8a2605345fe8d5f05a505363c7811b829a196c00480a9267e205c08d8a7b1abe0f020a6c4c71cae046e08d800d0e5e032c02a8c61006e4cfc05483632ca9046e630872f1042015442985150b6e59dc42d8e5f28ce10ec3b785e70cca10ac1ec976481732d2c9078af481534cfc38180550152338472b84c71c1a31cc05c97551d7618ac62a40a99c6a131c00480a90e5e032c02a8c61006e046c54c813d944e049667781d48237015442d80b881531c0c02a80a9004a214c28a814301722234908865b1b3e2fbc290834081535a94004801500aa0034263813910ae286c68980a916522c949078af08153002400a96a500aa003409c8857024a08b450f87371436344c0378703064a02a428489210c8e1b4c227811b0ab902a602a96a500120054006813910ae286c49a8f0d064a415c51088ad024a287c39b8e3b00de1c0c5af93cd16c22d2c84b8af72002468474f8f091b4e5c0494380a90412135445f8e8a824b015400480150272215c50f8737143601bc7868125001a2c8c5678b29164a2bc42d486d0824b38ec65c811b823657245af411b864a344c09c800d0b5218440928b4b15ee381c08d88b0824b344c284920f1242) (q (ReplayFast.packedGroup 6 0x6042ab414380120ce401283fd013a213400781bf14c60e0c04c81f5103a032c14d81e9054e039402a800d034e609c0be9539244205e4a15933f025649ec98185c12d1a427c26f888f0a6a0cdc21f86d90266048401d87f31406343c8184133801258a2095c00900aa1ddc3d58fd705320476a7e8121140a23143938b1917123ab459740cb87fa2b041d9925d068a49ec3bb83ad07060ce401281bf109a02640fa829b03d20a9c02a837703a6032c085811902371fcc09c8f9d051a15c4a198b00823300245cd943317190436206853508fa11fc14940cb801254e43d58213111d027602a83fd067221340128381013a093412294a900da06a405bc7e302f6007a036c84d06720ff402a837b075a0e04122973105064db451c80b72956427c403806d0c0902de51c833907fa0dec1d98381049a0e0c02a835f24f61ddc3d58017031604e442b8a1b1a7a02dc062c83310623f4c36e85ca816f0024012800d10be2e6c5c691d1172a2d645c19029160a215ca1981c3143a4da44ec82e52ae60d3204ec055013a4884b91409d86720ff41c0884d013a20740f982590d7a1994363956b24f6507c26f898900890276004833907fa0dec1c18381045a01544268025001a027412c81ef00de0f740d481ab147249ec3bb801117362e345ca8b1d0a561b7c50d89bb2c321fc2008d4fd02424c9c5028a0b19de2724359801116f902761fe8f3f02c901b626f87f880ab0ce41fe806d0702213402a81ef05ea0f54a544055819654ec065806d00aa027419c83fd07022134360825500890276004806d01960ce41fe805526da21341ee817b070200940d4806f003e0964062808f05fa500c93d888f0c56433a02ac33907fa21341ee817b00da0dec04e80cb06720ff442683dd02f601b41bd8381004a043408e8055035201bc00f8f0b2806046c05b927b0c0a18ac9b5811880ab0ce41fe806d0702047442683dd1e7e196c12a8055002e11240ae411d87fa0ce44268025011a023c03782590f72196cbc4927a821b0ce41fe884d07ba0e04012811d00de043404791c504b1047619c884d035233fc282410d80120ce41fe8381109a3c2ca0197cf24f5032e19c83fd109a0f740bd806d0702311c065810d023a427c97788cd0ac9047603680cb02f6311c19c83fd06f60e0413282fd05de57fc08d87090ff21a6c238856682370d54840410d94720ce41fe83810236043417e8c5f24f5046e19c83fd109a0f741c080250cc2079c03781ab25de04664128698821b213412c87a519561bcc93d84e92956507a065c17b188e0ce41fe837b013b0eb40cc83e280db0ff419c884d004a0bec03683fd06722134012809d011e0be493d80cb1986317c084855f0ac2197c2578f968197002419c8025109a0ff4036809d05f24c0c17a80cb14c649ec151888f0c5617bc086946107664b9492e8c58821b04348659598821b00240458903077a0f22065c06d004a609c0be90cb2bb9028600493c117350276a5482b500d6609a036c3fd067221340128099055a01b204cd38d00dd01b699f829b01325a3493d82a7067200941fe81bf14c6027407f813300da005a04ec29b013228e4b4682ed24f607a4153809d27aa504c087409d80120ce401283fd037e298c1e494510f861be414981d308f2103204cc009013249ec1a2809d0216005c3d5888e813b0ce41fe8025037e298c04c927b068a027404fc339004a0ff40df8a630706075c072809f106628145018cef118a343c05093cd10b102863bb80e5004a0034818863716fe21642bd872d0e5219443a68b7d0f4a439a04fc009004a00345388b9b16d240a45758b830a1240c44c58d1312be46ac2c185810eaa1c7c4b08f390166052204ec009154204d426384dd0fc2223a04cc339004a0ff40df8a63109a06bc84f80172d4e043c09a80450e124092039c025001a00ec4198a031a1e40c45a58b25279a494a037c0a107b901b60e9821280ab1a6c34b88272101014e39f80990e79012619c83fd0be601160048ddb119621fa019c0090066232ca654037914627a2011c2b107f2311200ec025001900568228b5080130054004806d02550056b1a8009803a008c01b806f00aa0114337813900120054a178072806f20ec011c0450cde01b404e80230e5e014a011c01d006e2d7c02a8b65008a0124337809d2a4e008c36d809f001a01b471181a5279a46ac50d8a1d0ce64dd44f689bb13b20baa01bc045009219bc02a809d2a4e008c04f800d006e01b47118009002a335428486db10ae286c50e89bb1c6e24844f889d91cf21a8419282c5165d02a618f829c804700740048b810046186a04fc0450cde01547eb409d80aa00dc02480450cde002400a809f1fae027204fc72f1816032a04ec06d008a1dac02a80370092388c004801d002a097c04e8b67041e2c6cbe094ff1c7e15bc0768025001a36044e5409d8092015403680451c46002400e80152baa2c3c58c84b90fae142400d91ab0b52104c50e89ed26ea0cac4ec82c48093011403680551722012401b8b930e9602745be809f0c1e02a439196f8815320ac04f81a3004a01b404e8b7d003a2d8c41080091b1e191204fc06d013a2df400e804500aa2e440248b9316c62084004801507d6362c5118aff1b1e2c5a04ec04500aa01b45c8804917261d2c00480150e5e032c7b38d268093) (ReplayFast.packedGroup 6 0x365a09ac00900764f340b285090aa60d844968bcb1b3504763cf91e282271e7c42486ff0fce4c0c43b95fb10f206c42728c43266d043e0048c490ed21d2451c80f9108e1e7c012800d0f922e0c5c68f6d2052286c5108935115a04d408786470c922e540a18009004a0034424879f147240a45758113023a0ccc46841438012211c5c687c90f3e03e451c8c4917060094814800d0e923db450d8935144222b409a810f0c922e5432388490a0a18643f380e781ce269c00b41358012059c012800d0a122da40958134826300245a3850f0a2220145388130826b00245a3850f0a222014538933f02632ccc5e58e5b1d3e27ec1008209038604a64a28a7c821f00240128749147240a4624879f234204a4087812ba4f6271c84f41298012211c3a48a3901f2009481491a1064600345c18f6d143e1cdc50a895d1436344c4dd8b8d1892059c3b4879f10921c745b48aeb00da044c2c1814b016604a493d83fd03364cfc3998b33023a2e5472a8b1d025618842a984b108a625ea095c00900222a82094c0090e9228e401290292342043e6df8b4681f300245ac8a39108e009407c8b51107258d41a1812916a61b74095810f0f3e49ec84f80232b2d04ae00486dd2a9a39ca094c0092c6a28e43cf81290b8218d493d94cb166e55341f295b5064a0aa2094c663004a0034094850924aa2d2a094c79f1092198cbbd96350686009407c883914720034089811d82ca316c8f186fd200a3764ada941f08be21fc0ae81af068241a406341139886044c0c9410f807639f2086c5a91d0d03e651c8b4e81970ba43cd40c58e2e2eea04fc009072e2d1c7b48b58813b4da49368e6a81331cf4247802500da40a428f406d801200940068b690a122bac8148580803f1d9c0e8401187661c5c02789ee801f002404f8055013a0094426833907fa0044036800f01320a6c0df8a6303d20a9c00f8fd705da011406583b3018a4f543e0810f09da504c4478344818b002442683fd018a51440d7834503a6043444740cb80121ddc1c183c9023a03fca28409f80120094426833907fa0044036800f01320a6c00f80551736445c0048b9f109a01143bb8e32813b0ce401283fd00222134036800f037e298c1ac809c80db004404e83fd109a009422c82f514c60d640658025109a00441fe845905f249ec0368c5f0c560bd4156809d1016031429a80f92b3210ac885809e81f3002404e8025109a00441fe845905ea298c40583c9013e1c14bc140c586725794b63409f80120154012884d00220ff422c82f514c60e0c14d801f1fae2e9c96f829880db0024012884d00220ff422c82f924f6032cbe7801f813a20a4004809d1016004451c880d00aa0ff419c884d004a01b400780990536007c3d5801701fe042c550809e803f002419c802507fa00444268055013a202c406806d001e06fc53183830272007c51c80e524f617040d7909f03aa043c0398a1b07662e345ca8b1d166626ec72a406d801204e400f94fd14720ff442680250f5a116493d829b05ea0ab40ea8c5f14c6286c50e8109020615841c18d3d13b20f240628b9b0e56123c07c401f94720ff419c884d004a1e9493d81af0baa317c302800f037e545a008c05507fa0ce41c0837b0706004412a801f00da28e43d2927b213e046e01d883301830494502406d8012004419c83fd0702007c126837b070601544b89626803f002419c83fd07020044126805523a209544268f3f2952052c00f897100da49ec3bb80a080df0024447406d80120154008833907fa0e0412a884d1e7e52a40a591d1003e52acb46909f2d4e011200fc009004a003451c87a5170640a493d8f6d0b82427c50a8b6912ba05fa008c00906720ff41bd8383070208b404e8055109a0094006801f03de09141ee806f06b206ac0d4927b14721ddc0088b8d20522c7459982070251007e004801f00aa0ce41fe837b07060e04116825900da2e9c05b8a1b23b102de0048e371a7a20c4886401f80120154a7e833907fa0dec1c18381013a203442680250116032c132875905fa0bd493d83dd06b205ec1e4801f01a602dc62f8a390c563f5c5d396d90a6a10fc33e81331812282c09040b7804a39642f792cd0b7e11d429a409d80aa0ff419c884d004a027404580c10702099417a8255016e0f72060c09d004a21341fe8459055a0304aff8bbf021210c41518fd881830274012884d07fa116417c927b18be032c31582f514c603041d78c50818302740608025109a0ff422c82f924f6317c065862b0672046cad692e50a6d046e004884d06720274060881d004a0ff422c82f514c60ab4a5783c9086204c2060c025109a0ff422c82f924f6317c065862d05ea298c15680c1085e10d492e81350909032e045808f07fa0ce442680252606500c17c8458813b002419c884d07fa0274012800f013207d440e80cb053606fc02a811b171a474458e811910ae1ddc50d927b13765a3484f91472a2e09e4a1390c282370ce401283fd013a213400781bf14c60e0c04c81f5103a032c14d805502560ebc92e927b0eee050c00b810b0235050e004805128561eac27584e10e36122a095c009067200941fe809d109a003c0df8a6302860e0c04c81f5103a032c283829b03d20a9c01080e500aa4b940e983c901fe040ca9c9585285604840958a0324f6011468785c12d1a)))) (q (q (ReplayFast.packedGroup 6 0xe0c08181470a063e9412f8b2521f25acc22d84e309d2099462183e5017646b4917800c8507093419e86c5059a4bcc7a1427984be09ac0fe425984be07f48178b2307522bc41c1804f028e43e412c826bad1a49ea12cc4fd16460ea4578902f009e07f412a838304b2122c22d84e318862a5a132c1fd070654cc54b425f83fa40bc59183a915e20e0c12f804f04b2051c56990f884bf095459183a915e207f41c19661080a03fc68842598e2e1c449ad410382060384aff906f178e2004124949d04560bdc17f8819102a0364219874684ab2c8c1d48af1205e07f41c1825504b20384aff906f1a82200212ac1fd04be09540068141165207f400795d30b8e4d1a12cc25503fa096412fc00f2c19095659791dd004a095412f95d284b32c9459183a915e2477481781fd001a09640078b3484b32cbc5338a291a2638dc0278259089e244412fcb31274e00e212cc5d71f0a20b46ef4255965e2c8c1d48af123ba40bc0fe8383004a574c12a82590126013c7d28503269a179c27184eb2d6656242ce8e2d0c790966592817f165259ac5148d3d046204ba12ad2ed1b7108d637f824d296a363440c969e84630744226882529c23eec623422b82060ecc1be420f9032199c12a8665041d085e32f86610211084e37086b2841f04241c04205906220cc36e967d29dd002600490dc810b002404241ff80122ba20fec009179507ee004897083eb002457541f3801214aa0f7c009053107a60048bda83cf002455b41e3801234c20efc009222d076e0048efc83af0024148407f801201fa0e7c0092281072600485a0837f002463e41b3801223720d6c00929f106ae00491d0835300245e840938012024a0d3c00923150696004954c832f0024ab6418f801258120c2c00921ed020e0048082830700248b3418180123f6a0bfc009153905f60048aa082f300241e44175801222220b5c009163905760048b8282970024538413580122d62098c0091735044e00483c4821b00245a3410180122e7a07ec009111503e60048b688197002459940af80122c1204cc009172902260048b8c80ef00245d340739d0235dc45c405781fa022402b8a3901f2211c3cf8849004a003442f871d0f9201cc01084190cd2145c39e848f013200ec06593cd0a1216a42d785ad1fa229745be86dd0c92374c4db8a051416280c1918d5d19de340c4e48d0f18ce02bc58983a71c16000c44889e700ee0ca44688140815f1e7c4238a3901f2015c07e808900e6026401d84190cd2145c5e788490e7a123c065802508663f4400685a916fa374c5018d0f140a257c67786dd279a142432489b7064629742d685af00421c5c08681010b1202bc468885716521d8c1938ac88203009400685c124f60404192933f0281043638b91b6819700ec4248025001a494c08980cb16fa2d8c59685c30219044e01d9253004a003481c8b611656043628488292af21604a5e8134819700ec743409980122124334809880e7002404480fd00ae28e407c88470f3e2124012800d0f9204c499f807301962e3458e8b332052396c5a381931aea0ff412c94ae819700ec0978cf3007604bc5018d0f14162724502802501960032039c009267e00940068847147203e407e80890262015c3cf87c900e62a840898231140a282c50189c91a1e032c0048aa10219044e0048aa117062bac58290291cd901ce0048261267e00940068847147203e407e80890f3e1f240398b83171a40a442c8a21115a044c1d98717009e27bc93d4073a67e00940068847147203e407e80890262015c3cf87c9007604bc5028a0b14062724687807301974f346338141004a00342848cef1092217c38e85a90b5e16b47e891cd14ba1b7432491cb0326224441a80a51132278c06541418b522ca2097c8331ba60e745954073a67e009451c80f90112015c3cf88490e2e013c09781410e7a202c33580d300e5050638b84ab2202297a097c8170e7a12ac26d966880e7013c01285370b7e04bc0c183830282039401d9253013601ca086c10d1d0e2dea086c10d1d0e2d82086c5c31c2e043457e4143838239aa065c4530196560a03bc8991286454403b879a826300245be8b9516c616a401d85c324a6385c5968aff033e4c9c73e412b99262cf2089c00910b2286c49a8b33172a19245388b4717960c9474f8921040208240988945038229f2044c0570f3e212401280890225047699395ce82271e7c424909f10fe044c23095b4822721243cf80570326427caff8562821f070c9b440fd80ae1e7c7178663004a440480240e78752193202bcc490f3e2124012810f0a0a186409587e70fda1fac07386012b6a005c02b953305622064334815707b9015e3cf850510920094ada801710fe0ac418080570e8e096c219842d01f9039e33180e6821f043c6248749147203e442388490076044c40c866b0cd2198c399815707ba0ff40a14113821e28e401d874901f2211c089811d0287342409acbb7167e374c5a0411d821e28e401d8749108e1e7c012800d0e3a0ce493d83fd260635d42e087e7023a215c50d8d131a7a20cc1c1837b01ca40c45b08dd3195d04761fe83392152050a089c10f147200ec3a480f90f3e2124012800d1bb2044c36681c9089e310c08e95b5283e21fc0d785c1026a0ce40a1d3b706f504d601d8135276a3e145af8b392356) (ReplayFast.packedGroup 6 0x2b7a0d7c66704a660720cfc7d5097a1f6208acb4b026a00ec2b884c70a062bd4787804f033e08449f793f5039a2ac406e86130c7a06bc8548115063608a417a42119e1e118c027850329920c741c982d504221fe406989ab0f510e1e12592708507015c0ea40059646018c0fe902f07462bd4002828316960ad41c2428380c607f4817828316460e8c57a8005070614fc38b804f1e1e140c9a684eb08b63ffcb598a9f27de423a0a3ca9f004b0d44847400596460e8c57a902f03fa0a0c0318383004a00140a38b4b070b20040264147809e051c00b838b087e11341c28b5316ae1b845a8968d070e1ddc3da8f0516a90e2e29f84fd090a1234275845b1ffe1c441c3d68b24f62d6a012c1fd00c62c8c1d18af5070640bc02781470506113c1c38485237213f400b802507090e1e1418b53089a2d4421f8b570c821d5c5ab4385ad162d6a02cc05b00b10dfe193904a828716cc0a143799b92022201ed0a70079014e0c9805280731d3401c419f9362067a17dd0c505f501ae035880e86ef15e42df43758af2181a1b9c579095500362d1800c86df166c006436d8b3e00320b1c16300190da62dd800c82b7056c006416182c200321b1c5fb00190d862f5800c86b3179c00643578bca00321aac5b900190d462db800c869b129c00643458bee00321a1c4a900190cfe7aa800c8677146c00643378a2a003219ac85300190cce427800c865f00ac3b8405980b21d6a190c3eb0d550c7e1c5891286034a8c5514145828a419201ec06500790bfe1cd8528837f21240df405390a2014a17ec4c709b9054606c815085f7277c97f42f780562a2a17ac7050b2d0bc61ce8a6e85df54bc07c42eb9002119a16fc33f09590b7637e8aaa85a70e1473042cf80562aca166c51305c5022e0458d22858f144c4ea42c58f4e60a2161c7a723c50aee3318fb0856b1c5c60b42b38cc64c52157c8512ef50ab63198c78832721440c942a98a26036a03cc82500f10a9e3d2884a851b0a3404442a591ca052a151c2c701310a86160867481d72134075429b8cce5cea14ad78b021901fe02b807e8523196c76f428f8bfe057212fc84d0d190926a7780ca8457574c0d140e1a01e068a049cfd30111023e5d880ca804b07f481782490706298a002c1fd067207f48178b2307462bd40318b57000a040c5a58249009e0a0c8ee86e10706514cae9909d06f20f9417888af052e024c388800d157e2d42002d02f03fa092459183a315ea001422780251696241c1154025850647743708b551cc62724515902f03fa092416c8383011e0094006840306f214241919086811f0a0c8ee8b5503fa0d7c12f4005850647745aa82d90dc22c8c1d18af5205e07f41af838301c22d2c0028e63139228ac047825faba638e47b19317096900160fe902f16460e8c57a80e116960a0c8ee8b5504920b64370835f07060a3c5da8a0304be327c22a8f6326261784002428f83fa40bc59183a315ea03845a58b5505b20a0c8ee8a5104c20d7c1c1808f2ba61514147898c81c30384aff8bc6851f114c2a08545209e0ca4193889f2691023e124808f004a100c883837f06f2566440c881b088e3052141cb2307462bd4031902f03fa0e0c122c04f028e0912132c7a904690916126804f0535018e81781fd0706007c1ce83a315ea018c5a9824504b1097e5318b5a84b3013c3828282848b07f4817801f073a018c5a9824d07462bd41c182350f5202ee1fd94928137167400640638d46007c1ce83a315ea2d3c81781fd070636e4027803b169618d403186d901260034284882f1406283468787370aae03945e693ff04e606d42d38c7a80c740bc0fe801f073a0e8c57a8db90706026c124824500c6039407f90fd2b32116c31a8b4b0076013c3518b4f04b213fc24380bb089224b45a88a0d1ba509665ab8bb51406343c12f86371e01018e00f839d205e0e8c57a804f0706099404d902f03fa0924031838304b2344212fd5a316ad026e00f839d205e07f41d18af50706026c60b825f06fe0a3c1fd840a851f0e0c0fe902f003e0e741d18af504be013c132c08d224d097e04d8c17009e0a546dc803b0d4603fc87e84ff017624b4506825f1ba62d4212fc04f042a566422d9138817718d405d8b4a8137013c16682971b7218d45a5803b16ae0c849798bb5011e527450180e51a1e156c2279704803f40bc0fe838316460ea4578828f00762c9404d826504be013c14895d30536007c5d890b91dc10a6e19e8705288a0a0cb8993d6852340bc0fe838305222cb419e82998e0a1dcc7a14291851e009456781fd16460ea45788b2504ca026c01d83830d46007c5988bb51406343c2ab80e519190a3e59183a915e240bc6dc81fc84cb40bc0fe824d23ba2c8c1d48af10a7e026c01d801f16620994ad195d284cb14fc012800d03fa40bc1268b2307522bc400f8b31009e4774594803b07062ed45018d0f0c6e039419c837b080a449a12fc1fd073a0ea457880ff07060dfc12cc3fb03f905662d2800c8177013c38b80c5091602342278e9b224d007e05d8255164607f48178717182e47741308a2904b234f46dc8159003e04ba05dc25510a2015cae98b23205e013c38b826103fa0e0c05d8b291b72056459289ef206637746c4877707ca10241328e6b0cd20504bb1800c8177095402b95d303fa40bc38b8c17009e)) (q (ReplayFast.packedGroup 6 0x35dc29340ab846206aa04fc35527e9027624584eb2699021606c80852be9016602c80bc80f307a483840598262016404c86510156068c00e80d502ba16a403c80f90a125a3a03cc0ab03460a6406a812d0e92022400781d1003a05742d480af013e043c04e81dd00f23554065409d803a04d4057884d0a2618ec0e1809f0b52027442687ad0f5621c45fb8016825b209404440598532022441282990112196c05581a30e92016405e86f3211a0a9c3d28697195611c428c87f904fe601202cc299011202ac0d1874900b202f4148865b0de6073415387a50d2e086c12b8cab2f0e11c43fc40f58cc23ca2054c2e501510336412865f08961a5a055c2990112209406a815d0262052c3a480bd0e9a1d543a980cd0b4e16a42d98337116a24a40ff80ab0196113456c94d88157045c1ca8337104a02ac0649008815704d41cd815d038604c40a582890696043449b8931127235944e48c9f1ab2254c0968fb714f2105c134827107ca374419a80f5015602620ffc1ff0111033605e829901121d2406681ff83a202ba066c1310ea61d5405e8299011203540ae8749021e4cfc09a81c30296032c1cd8e6b26d2342c2e985d107da0334563410f822e04d40be82a929b2032411980cb0736342a06ac299011204c43a483a3015e0e7c0d180d502d607fc10a810f02fa0aa411994d90179043e09a815d0296043c1f683ef0ea61d343aa8e690386087c23d8628843f289c5168cef0e6e26b4311410f826a0e94087815c842b0a6404483a30b4e0e5426081ff015e04d406a816b074a0e7c402815d0262052c3aa85a90b660cd441a8215098e026210ac1a3026a070ca8f81b7034e0fb445c8d1d01f22bb4119936a83ff0a6404480d502d60e7c0d1813502ba0e8c05781c3100604c40a580cb064a0c9c194810d0ea607fc2d38395043e026410a85c10b8e44dc19a826d871a0db210fc1ff01960c940868299011220940ae865b06c616a419b8bbe842b0e943c58f632a3e06dc5148a27145e0fb44718935118a22b47818417042a033444888351132245c45c829d092e1cb210ac12d04da0d3a0ffc13102ba0e8c057839f034603543a9816b06460a6404481ff019604d41d281c30e9a0c1442c9369142a0fbc64f847a83ff02bc09a816b074a05740e1885926d2287c1f287370c5205f415481ff2d8d035699f8299011202f41308135074602bc402832302621d240658325064e0ca41cd810d01aa085410f83e302ca1d4c3aa874d02ba02bc0e1814b02ce2f4c45a88931252106453c80d702ae25540638d1301ca042407c81f502fa155a1d6c163018d0e8e14c80890e92074405e439f87324cfc0654399864a003c0864395a2c605f21c9c009268d0e3619b8825220a14ec22589a502c50e2e03c816286c7204405e829901121d24a6c435b8dfa00f21a2c363068a005a17dc6fd02810b56065810d03fa398207ac33902ba04c407c966b01322efc333866502c652a462f836c81572efc0558667041e19941a2816301e90a6633781aa837707040dd8ac684f3032c1c181a5030608d40b5426b86e61d12124d56516cd016602c800e839b209c84640bd82621d3408040598e92212433187af0e7e0ac43d7805700b201bc98140598f5e09aa024c01f00922ca402c86650532073442480bd295a09243a48e2f086612948858016817b09241058b31039a0a6402c8021003e1d243ab8e2f00d202f4595424984f2082c1248b30839b09e41058b3101962c2437681cd2b9d0a6613c820b1662007c3bb87af165e2c8c584830f01961bb49af95ce84f3016400f845f003e016433282990da609340fe820b1662032c13c82d5177a131c59542d5803e1ebc10581cc85331c1400f427984162cc400f80590cca032c13c86d70d9a0bec12686d9165607f4761427980b2117c00f420b803e01246b48b2880b30124594805914722cc202cc20b00b1097e159803284932c24065902f0a91082e105801f01960e0c0fe902f01b20a62114c5ef1b46141412f8016828311946f28d4c8093032c306806300922cc400e81411d32016659584c7003d012600f80cb0c1a018c3d2804904520072024c0cb0c1a20cc0bf93250491007e0658049070607f400f902f1a8209e2024c0491656016402b8b3104171d5c0658d09177901660658b2d00922cac36e8b23003a0b5402c81390715016659780cb165a2cac36e9447166243d4b298bbd29ba37a45028a0b03b2357446289f12aae01646208df504164b6447d42d584aa032a0a4c1490b1108c611897c906b508c62c584f30eda0352024c04900ae2c8c065801d00aa08c459087491472050416a8ea88463012402b8b2d019609541c686e516120e4c42a8a1b1a7a20cc1188a3904910e4e2d397cc871b032c00e838b9cf628e40a04049966201241c98b2e80930e341c58b2901962cc4596804903fa2c845e280cb072a2c942f787f3072f20942b19545219610cc03593ee872b032c52480ef0d1e2c22024c65d109a00741fe833900921ed4b3088251fca2fdc0b297bb07c6408c1b98d6c8727032c596871d1f02095469f438da1ea1ddc065808f071a1a3c817929a871b1974424838d0e7d0e4634b869f0e2228fa1c6c65d104a11343478a8c8717183404780cb00c6007417ac1411ce50b560e88248845333b459441cd940a33bcbd340f181e2) (q (ReplayFast.packedGroup 6 0x18cc1228b2515e215c47ce445596622cac4188a0519de11548fb93c888ab20c45028cef1662115417a8857066a0cdc19c8749027201a40f4827f0cc61e746db924f002e544497281ff04e2054222ac831140a33bc42b874908aa04e222bc5030dfa267a22acb3108971e7433185030dfa38a2224c1df073223e221fd7e72b5610fa220c20923c110fe45e80a3199e465a03dc07b22fa067a21ec0af073604d221dc2092a19101e6ef8dd126260b9c48a433b90a2059c9568c4906ae0cec739827f080d10de1bf8a248847472caa38cef239a4a244af85d7255a46b441a8a9b02da224c21192ce886b39cc0b98a6e87431b744178a0b1392280c64f95472586281467791cd1a1e35944db91cb27720c9419489151536156418c85e9040e0e8498c4433801e5d9a218c15b189209fa217c33b06ae140c31e963106d9099632492c3153508562818b3506ae0094bdf88650eee085207dc10d0346052c0d380fb026908d61d9824d04ca08d49d29492885b2abc59c433f86661e7433186fd200a46bc22f825301b20cfc601442b86ae0cec2b2424587660912214d7ed0dfa0d6c3d48688871f0d5c1c744278dbe316c04c44218d2e5ae434d441596fa45bc5bf441386760d14140440b977a280c64f8a05118a2c4c58c8df119ba4a1409f85c72365101e2d3836c85030a041b68161002d10163828ef888072c0c2b98b8085230cdc14843ff8e0a198c0a243f78682117c6ce43f180ca2bf21f4cb4516622e4c192903487cf1b64ac843e3829e16221f0d06b0caa258217ec5c505f90f7e0a8860487af17441eb43db96462ca4819926287b32d3c5a5966b16a50f5e0dd8410805b00b4014802b26aa2922152c2a514910f5636c8d8d03f509ee19c827a874f0e9c38743d396c2582453343d187060014817944501fe09921e7d25f13410bbe1778b60879721941f58a3286c305841b0836c83cf126c0f343c986ae0132133c04f04cd0f1eb098b4516361afc5c943858672503c1fc8384878b1bdc2328de51c3d040e09a839b030602bc081816a87870014081902e821301dc08481fa87771b6477c8076834b04d41cd81a503060f0c057419f833e0eea1e1c25902d50e3e19d8bdc85f3119405f8801071d0426232838f05361c142f8880117b260fc05f83412bba042417c92c107b90f06054931285770fe40d487b108da15ac15d43bfa592005a1dec361002d0eee23787d8806f00dc3cc438d9be245cc3bd938b033a0e32055c33f01550d8e5a88b89171e2e2c1b18b3e877300ec65d838884330c9c10c43b7adfa2e5a0e0c1c1303d0b2e94382ca85230d0c14843b582da1e44392400b8016108c0b643a987522d2a1d8c20112890ebe5a78d1f167909fe13f816127750ea668f8b38848f1bfc12386d4874b0df42994005800a0ea4a684259876609621d1c3a3177a0a3441943a396622c0ca3c8d42812f2cd404b8b24873b0e74002439f820a3df45924395af7e10da1c6c0a9188102e60be8b37169e20cc70080b88713299c43185c716bd0df6006908306d90d8e1f5917286ab33448d68b5e8647068c537834f1c260c940fc8b1f05be2d22188c5c720cd0c1603a80ce85fb172445e42e387ce238216bce0d29621eec80142998026066664b8c4703324fd213dc27b03523d92148c4470fa50a061a6836e804300841b98c4284ff056c1388fed02c509c619983430cd21cf211dc3f10f2e08ec345421586760852134c6671dad004e347801284af213415887b70e7d09264a291991131027e428834d00d62b7404f40a38f12028a119d39d1f1a028c431421f9e6e16cc8a741e98cc61ec40f4421b8b820dba10acfed03fe19a457141ff855e4fd20f6c789062107a61a6873c83c31d74441409f813e0cfc0e8c34d06b20dba0e6c5090ada299c6bb93b92672430461741ab9406327c50589f1140a23146ae877b10ca37c42e0819d1c1a53c4325874b0cfa3374620938b157a0b944b341378dc61b840b540ed86a2036e19b90ce80275384867871129c20b8c26381ab03a203b409b80db039a131c0d581d101da04dc22688250076004c419819903d104de2d381310202068c07c81e1112e175c1a840db8706117432f94e101b6570440c84c703561c4417e81d103ba04dc1be82810e6907a60f18a03193e153c95941e1826204040fa889683a31c44a70844d104a07843f78233260d03b600e84c7035607440f481ed01da14245b28b6704922f143708a050afa39ea0f6c4c703560774a708b9105462e4c4198a0519de3d6486740ed83d2074426381ab00920774a7080ed001e07fa076c32503da2e645b28b01178a1b840768571140649cc9468be70d5907fe5a29593219e1b8490541eda2de352c5029479106507a626381ab00920074a70813100b2026407c86510a12003c08683252342169c86741d1898e06ac02481dd03d202bc1c4800f03a107a6024800f2b79077638884c7009e13720e8c71129c2113408681ed2b7907369f782d7033106aea70845d05521c44166865f2b8215942e08825089a450c2d3853d08ba0aa438882cd0cbe57042268233104a450c2d38c970356073466481a3174208ac5cb86e11cf5073629781e283570aa438882cd0466209422691430e9206640e9405980b202f2096d5f719fa0dea087d2e5018d02ae19a816306d90166055805881ab) (ReplayFast.packedGroup 6 0x204440c9481007e28d418d978c806f029441988310042001c01b805d07ce042202ecb5716ce51e428485d704b2584c5a295430ce240da01bc021005a00da018c8570062286c4dd8935005d00de30680a5106620c436c802104c2001c2818115299205fc42b8a1b142a28844dd8935193e22b40178dff006201748fb879d02ee1da462493ef07961a8c01b840f05c2268201bc6630d460f941f683f72a66055c01b8d3502ca035c06384c50562103400b405d96ca175c2b889b3048a2c02018c857142a327c6ff8a1b126a0b2451088ad12ba28744ec864b020a23cc491814914f2017424981c5186e1cac09187930f2200c418980a9081d05fe00380a510621b640108833022a53243a481390e9e1d8c3b0867723ee1e74212830302ee28544a88931255a105c1648349069e22441948123223505de3518c9f17ce37fc0bb91ad13420c7c59c41778cc61a8c1f583ed10a228cc01b873d098a0dca085c0650805041e6d981451c1a31cc01f975526d61ea41ba84ff06ee48843fc40a58042001c5028a03141a34f46778c9f1a1e1cdc08386ff014a03f442b81d50e9247dc3ce87f509e205a41c4803b06aa218472683ae820f47349568a6d16ae215c15f8dff23b21d243b083e507da584c03488831f7222f41268339076613142ed8381002e218c08584d716ce51e47c340a599de029428981d50dfe2f643ce907f056609a4a348801020e1592052c95f1aca33bc42b81390e9e47dc052802914a20b4c52640a58dfe47349568c9f0a06532442b86a302721d848fb88b51142279c47780a50b82175c2169164814b218c6bb83a92d32523c3cc8509014a134c1f141698a7e36cc62d8c7323460a2cbaa85a72b0903ce6878c9f0a12175c5338d19277235dc01b400b80160732016c6ff0a06532414d82f505f10086003802d17162e3c58a817710ae3e7450d8d3d10621b64010803b0126144c01e402196a2215c50d8d3d10621b6450a8c9f1bfe2884456895d1a2624d46778b8b0d46183428194c901e614242eb8e9102d200842d69195092625d20b4c05b04060c24750834f082e0ca40e293f7019d03ce5b087f304ba0ab2010c83116a2298428485d71d2200842d786b50b0609bc0b484168043299c3bb85d71aee347c2848dff14c2220c41a971711b2041426284d717120084079417797162984351874902721c740bb86d91b662d8428485d702fe140c0c7818d098212dc2a8418f884a0adc03482da831b175c28489e10eca4ab42d789dd142a25b44f1948f12e905fe5b085d70a122dec01d85a9106609dc4ba8a0282ef2e2c09c879d0cc61d244188a0519de214439f88590b52115c5bd415b93362dea016c007005a038418b8b1e81cf33bc6ae8d650c1500b6003802d25be1b640fd86eb148a039c306850329922c3442b8f9d1436285451089bb126a344c69e8c9f12ba22b46ff815b11e6248c0178a79029201740e284ef02460bbc14482ac805f0adc104802f27de477c06490150d05056e5868dff0d46235c4f18105031e1e746d98b0f0a12175c53391ad13ca347c6bb879907ca135ca9980f38aba029407941499246264c41a8a790b5e06f40b485750a12175c2c141059bfe149c4c797e481cf2c4c7b6914d14361ddc06ccd3d1066439401d932515dd00b600387490272198c01686d903f61bac338879d161a29146d98b0f0a12274c585907f08be036407388330076115c7a340e7948a2c343ce86630e9234f467682bf16260f9422b8d34805b1d843b186a3106228145018a0f1a7a35746778d6512be327c45692ad005a22d44418835125223d447480e7057e21646ff8aaf07ca0fb42d488bd098a176c83384d3020a2c2c53c8339038a045c8dd8179029e04b42c48509161d04161038e13069215a4402858881cf2c343b18831140a33bc9568761116a24a44848a03193e282c6818d65040e4a5410390a1062a09d41bf824081bb1bf4928400796565f8416c82fb16422cd4598800716465efc06e8b29020a28a469e80e710662bc4032817e820b2c8c5908d1f301a0f6a06ec3370dfe0d441c78503164a53240128af1020a2792012c50306a21bfc02782111e1e4fd40128ab101ba42a49b58d9e820b2c8c5018c9f1a3e21942e08777066a02ac1b7836d048e056c7f68f1e800f2cc416c82fb16422cd45958a4916465efc1b28f0916520e545148a27145e38ec6898cef12be231445691cd00062474082800710a9041637f850329920d04331879d1b660abc59285090bae4fe4578804f1e1e0b7422780210aba059406993f501ca05da003c5af149216b444888351e122ca45978105000e1ddc4c782f90bba1044592839f031a1424196832b0291001e393872523f6126c0039258872b2c8c5908b35072a603468f436585f65efc16c86ff166a1d2409c879d1b662c941ca93f914522bc469e819300d2013c41982dd02fe005c28194c906c90bd663981070f510b665958b09236a28146778bdf16562c248da8a03193e281467782fb16422cd45248b3105ea2c8cbdf91cd1a3e219469292910b82215c3bb83370d4604e43a787610cc60ccc41a89e30f320b640ff836905010bd65988b2b161246d45018c9f0dd60bec59a8395003210a417a42fb96565f845958b31164611543758b0923ee2cbc22c90191652039c4198af105f605fa22cd1f70272))))) (q (q (q (ReplayFast.packedGroup 6 0x86003801d0042019c01b807f170201747b68a1b1a7a20cc2018065007501765c0801d02721ebc1dd805c80ff001c3d28283143634f44198353007500de01b80678042001c024801d00ce1b6403f8091014a2d9c28480c70cc61ebc42480430d9a023422f83731f4d031e5cc864b001e2d141929216814b17bc7064091803a1d2409c8e2f0cc61ebcbad86cd08be0dca03fcd69000d019e024801d106228146778d6524ca35a45cc87af0452215c5b3928b0e92142403489612d1a0c94b624021800e0124010806703f61bac3d282831626036450d4067804200de003801d10622814677828313362e02010c007001602440fd400b800e20c45028cef10ae1d2409c80570cc61ebc42482570e7e0f3401940078042001cbf08b8e800f00843e4800b000e029401b866301ae29845bd80670db20514063803b16c220cc0dc8a05140634f43bb87cb19de327c79c83d510aa456414a85b1110608ca033cb7b106228145018cef193e456403f40378f92019c5bd8b892eee06e45b08705018e31cc0a288972eaa00da052c00b00421f2405280e186a20cdc6ca811281af5f8401040a5827a0084005800700ce1f24bbb838f16c22e247eb8351066e37c48b98d170b82178419a836f091e02945028cef118a1c94394865922b202a2052c0210f920e8c12c836280cf1f246c18bbc800f002c01081b3106228145018cef193e4564052800700ce2dec03fcf37027e2dec4188a03193e281467780c71aee39cc42b85b10e925c5c0c5807e818f170470694f080cf00840d98ec2800f02940038021036620c45028cef22b235743e48fd700ce0a2c94e8f370b6222444b480c703562e22063c831140a357420582071e910296005833700420d4405181b3106228146778109247601fa051c1b3014a20c203fc33501ad002e01080070d4601fc05180c716f616a42e3889717120ffc5b083b900761e243c3883319762814501895f1a1e002a063d7e31d3216a45a740a3836620c45028cef255a45640638831141a1cdc5018c9f140a02ac5308b7b110616a42e383112356028c3e6935c818f006c01f400b99a2171c284800b299902ae3ae85ad1cf502965028cef0f92476203fc60d0042001c03f8705007e029433180ab16a2298401087c9000e1a8c5b085d7017e0e8c12c8b3f1fee2abc1f58a2f126a22b421c40bf8bae28145018cef193e4ab48ac88571a2e078426540a58c1a00fc5a887c917125ddc052867915fa096459f40ab8a265312052c7050f922e24bbb837116c21fcc706846517b20a6c2e093dd293600dc44b403f8dce00fa03fc60d0042001c0d9883114e628145018a0f19de327c45692ad22b200fca9f885916a206442d697e72e2d00fe4188a0519de45649568a0b13e2357453997e30eae3a6495185ad116a220c4488929130a25a427c8f49232e1f6c10381ec804302940558ba1004202fc03f803f027206147ce40bf814a02ac5c28a75171e2e840108007163e038410391b5140a357467791cd1e6e4a4c4488969020a3d22055c021014a2e840128021014a2e3c5d08007163e2d6c055967a814b029400380bf018e2e045ab87050216198c1ff8b67007606e492987770c0636345a2410b9fae046c0858f9c82270ccc08480d783d2401a063c02106a2029419b838f018e042402140c796ce02947eb91d91f3a286c50a94791c76327c12c92e70a8e48a205fc0a50042009407e803f0076046c331879d07ee495c029c2910f3a198c19a8337058a07fc029819306d20db406b9147018d026e5a78b3d07d60afa012c33706a204243d486ff004a140c04d8359002e092c18d80bf0ff226e4091811303ae0a5c8df84752f66526204dc351066e18f4b18836d0136204440483332eb6281c2994123a3ee1bfc28194c9066e0d4408487a9066a00d4134880b02c60e92084c33506c1029601080070d4602945308b8b16a2042442b8f9d1436288449a8d3d115a20c436c8115167e037401d81410125037619a833706a2140ca64834100a20374331879d235e03446db82c32686094c624853102a2005a08ac3eb087103761a08351066a0cdc06e8050821302ac082c0fd020d029600380a503f60c5c58d40a580420cdc003810501fa041c26480a518b60d6c7068a1b142a191ca4085c11a7a327c75683af21ca2bba083c7490272198c199879d045d04161c7800701564b7c3758b0d161e04145858f9d07d642ac758410586a20cdc37e8503299209cc02881050cc60ccc3ce833f235e4d0c068853104a6150c0a88c48820b0cd406ec37d02c2058c3d4866728c502ae1a88749015604e2068c66301a102ae19a879d03d209c40348193077a02aa068c79d08ae1cfa028c6fd0a06532406e853500a204ec0d780d2807f1bfc62d8e0d08ca31cc01f8387068902d6ab59468814b1bf40b440378b4e4daa016d34f118500860038021006e2e3c5a8802d16f602942d485c71c2e0fc2016cb8b005a2d445c58b610a12175c05a883110660a3453082610d461bbc4e8824511fa2cfcbb383eb13a6550c1508a92816b28145018cef193e07548fb8ff6814b2dec02ec03b1e4100de0108007006e2e8403f80b502722e745a4864b064a01740af8a1b124214240168b6a80bb2e1491380d0806f0084052883110661b6401b803b00ca100c01d8db3028a019414d8c73020e) (ReplayFast.packedGroup 6 0x280c64f8a0b13922814677802116522c8c8e68e811b760992010c6dd1062280c64f8a0b139219249618a0d0e6e281467787c9239a4a24018826525ea00b401d80210ba6009c313402d8f9200c4289802c80631b744188a051aca33bc79b8b4f1ce65024018402d8dba20c45028cef239a280c64f8a0b139234f4132802d169e0fbc541402d8dba20c45028cef0c9235748e6928900c225fc45a891d1122234c5018be7193e282c4e48265302e20d473292c312be35942e98e8120ce219c7b18b55166e1ddc1f28195053e2144b4c8339006600b40268b0d0862008c90081d3082500ce59b833910a22584019821908621064972901280cb1d842d88e7a809b143c2d4849f0b0900b640281eb005a41d2019c5a90b2100b610381e521d6391420f88928043192436e803b16be01341d088050869006620984312591002e5328b7d2a0e00ec5b18833140a280c69e8cef1aca327c79c9091239a35dc41a84371a1e327c9dc902c8007001c005801d0092006436e8021106228146ae8cef1aca03dc9568ec3239a000c42b89090ec22244032803316ce504c11283b10059019636e860a80bb0ff4ad68c76805b285c1f44021800e002c024801900ae04e436e92de803300b402b88850272215c0108f9d143634f441886d90a065fc4b468cd90c860c7431880170396068466482a28017001c0058261003201dc4188a051aba03dc0168ec3174200c4b45404d90622814944864919de47345018d0f193e282c4e48d6504ca20d4448843712c24b3c2298218805b01dc4188a0519de5cb200cc00b0c1a001c00c86dd106228146ae8cef1aca03dc8e6802d166a057c42b885910a21d842d3804d066e10c4461810906da3e2c9dd83591692008c00b404d8dba20c45028cef10ae1d843248d5d239a359413092ad00062244484803316d61fcc1128201128a2584192834716920c8c78382eb007f4eec01140338dba20c450589c9140a192428491cb12c20c9410c84531e5a0ba411e402d8dba20c45018c9f140a1f24130802d066e0d44018926516aa0cd4084843106da00342e083590686219c00b83410dd100c636e88311406327c50589c9140a33bc8e68a0f115a56ac36e864925863994132807d125251fc739402d8dba20c45018c9f1416272432492c31cca28149448cef239a343c5f380471646499401992ad16aa2d2c54d818b0bba605c9dd9699166e008c17540198016001c5cb8b530032254c502883110661b64281802d06a200c41ab863d036a1044b088335009a10ba018c3510a062d4c15180c506b2051c31e9611256900b60038b970032281441886d916a6254c5968a272b5620cc49f87c900160984016851300621c7401e8b412c220c941e740318c1a04e40188b90805b140c5cb8b630546175c02780c5076e2a7c81285bd211d00660038b2d16a629943068cef1a5a473442b885917221d842d3885100320cdc46181090862059c0b993bb06da07fc9fa828906b2206490096a3168100660038b2d16a633bc6968b9110ae359453287c9005a2d8c3f980190cee00f474f8b40803333bc8e68a6510ae1d8495688a111de000c4f38891110635949458d2d12be357441882251406283c69e8201193e22b454189452b560fb44b08eab065208642ed8018805b33bc8e688570ec24ab445088d511de000c4f38891110635949458d2d12be175c28489610652086400c8677069e033c2b889e501e6280a00cc83120ce280ca478c9f029e132c24a8588801700640039327024228146ae8cef1aca002c3058b1e801700640038121140a33bc8e693271aba03dc5018c9f141627246b2800b0c1a017401f84b91cca4a2458d82072d162164023802c807f47345c98b171d32081c949934f007e230a02ec0070242281467791cd264e357407b8a0f115a280c64f8a0b1392017403280e7161a0cecad5826480cb19249618e650f92039c67791cd161e2c3479a8859153622e442e95e280bb2d4c58b822710b100ce324850912c20ca421140198016001c993935b288e2cb40198b250fe60062023c8311406327c3a18e75106900665918b351062282c4e48a03193e4b0caa38b09140a357470589f114921c7401e8b212f7e0064af68d1f252208542ee8a86807b214419c8f0727b64eec00b92c907f20ac4acd80471fca05ec21583732e9d00ce4288b351062282c4e48a03193e4b0c5848a051aba382c5248b231e6a2a6c0b39291189239cc1f297bf0b5e0ce413f95a8804304e4a7e81211d5a28149328b18801704e4003932725bd001e003801d004200cc5bd803d0cc61ebc02e800b0db21b34202844f0076139c5b0405d8042001c01e8057171600740198b7b0b5206cc739403d800e0074010803316f616a40248139051639ec50d86d91a7a20cc872803b0126144c1f8803d036606b2019c021000e01740198057006d00ce5a88057171606cc58a8831140a283c67788ad10ae52cc3a483e500d200ca02ec021000e012400e843302722e246b48b8b0146049449f8a0510621b640528b6107461424027825916a2075414a92b9247a286c50e80c9126a24844ec83490c8e196402e82691b3a1b3c22f8463049626ac00b405d84c2007435187770f721eec00b81cb022203941b591bd03e208fc3948909093201f2021c0c110610086bf08020806f1c14021840104bd)) (q (ReplayFast.packedGroup 6 0x7d407c8033013201045138cef03e6215c42c81310e9216a4021c6630f3a041c1fb80528083026407c81f501fa04d40d1815d1bba36243bb83e5034e0ce401a8da910ae05ac0418a1b1f72177c1c08d130766113c072817d0ab500d63a480590cc6214413140338c9200cc5148a27145e38dc67788ad184e005416888bd07da1e5c94393ec806719243e480811d02347c6bb802100e622ec6d488572a1a248c50d8a21041208041898e37115a0c6420b8453122a06ec10c850d0b624682013c0fd000605740138035144e00ca01accef03e636cc09840338006057407e8027026a068c06580891b6601646d4816b301a00c637f8d1f10ce218c08683e50eee00d42ef82692ed2204410780b4804f000c0d180cb01120264013802d80b204c4004813310ae543434a8c352866286c50a82011c6e327c732854b1ec5009e09a80cb029621440138a29144e28bc49a8e3b19de22b48e690911e6e216445085a70b5223542098431259204340d382d51f6e0c12013c5130f9204d40d180811d02009c6d488572a1a05ac50d8a21041238dc4568e651172248c1898a79081e070c1f281a7075602ba013c851026a068c0a587630ec200842e085c708620db40ac85a706d20d0c42c93f50682286c51092011c6e22b41f28e6507ad00863b087630e923a04040966f10c601cc0dd88bd0eee20d400a821f144213c445687fa802b47348488f371105002e2d4850912ba25d40ca8582800f1d8c44e4003800e000c5308b2b170e002c5c58077178a28145058a0f19de35944e488ad22b2005400e80ab255a2244450888311ee00843068b5110ae1f3c0138b610a12560c10c927306920f84167940d061e06443274027800e000c5c3800b17162f1450788ad16562814677915914c201dc00a801d01564ab44418b5110ae1f3c0108a0317ce35942898cc90bde504c2b180e5167e5d9c227836b1d3e327411b82ce8043000c005800700ee00540ad801c802b000c5958007170e002c5c58bc5140a33bc8ac8a0f115a280c64f8d6500ee29845c7964b0072218c5c485c110a200545bd8b5110b25f9c42b85a70eba011c19b802711860a041b683432bc64d3c0b1953f03f219ac04540159aae2f145018c9f10c606745028cef22b2282c4e489f114c202040dc8f37049e5c5c44882e718d20a12005c00700062cac0058057086604e442b923d1f3a286c06489351a7a0d2441881f90db228e400e8057086653f409c8857143624842848b610c0234f408e8093058e4e646dc831b039256d41a094cf0486066c96982668017001c0018b87171e002c00a80212c1253f45c4813903aa287450a89d9193e1c941e98f63091e0cdc1a8833504350086001801516c2002c5c780070042262c5028a27023a20cc14685031e1e013c062844f011a13a427180270bae14247fb855d088a03945584027866e0d44199836e80431c74001801516c22d44005860d171e1f240038b8716562984677885910ae169c3a48851003220c408e88330db20a342818f0f009e031404e845b09c6064c39e80d326d50066677885910ae13044af8d651406283c69e8c9f1a1e22b454193171e6a4e4c45e88b912c625e44c088f30eca016c78182c10b6a0714722857114fd00560018b51001618345c78007170e2cac530853f002a5824a7e8b890272075450e8a151442276464f88ad0e4a4e4c7b195ab09a222ec2f1849b0afe086447c40158a26000c5a8800b171e001c5c38b2b14c200545028a27106200f459f83eb0f1a1aa443240158e3a144c0018b5100161f245958a6119de359442c8857098200f459f83791d3e05cc16089e08017000c5c787c9000e2e1c5958a6116f62d4400585c70b520bcc42c8e73007633bc01393268017000c5a88b7b171e1f240038b871656298419b8019007653c45b0812f0442494c7ce814303722814507800b0b62180c3a489e105821ddc6b288ad167e3c0c1a7819304e210c41a080150192130a00ccb5116f62e3c0109327004e33bc00c81d4804f2d445bd8a05144e20cc0498db9167e3fdc1f5861680330ccc67788590b4e180c00c4021971e39cc02185a70c060ccc00cc019167d002e5c78b871406327c0408a0519de3cdc4628a612c122e24145813910c6219402091550ba6049cb8b4003800e000c005801d009200845be8a650b523a645c9805729fa0a2c09c8a1b144213647568155126a34f44568aff106600ec16382b516820c948d085110a1e2d4c05888b11d3e05340b782010251008636e80030042002c0138ec31701009e00e86dd1335008600580570dba00740018831140a33bc09c8f6d24ca2dfa005c007001601dc4188a0519de5cb4003800b00ee000c4188a051aba03dc5018c9f141627247cf81e30c924b0cb458e8119de473479b8a9a8017000c003802116fa2cb45cb8b530016009c993802d140a289c1028db91682584476e402d99de216442b85a70b52180c09c833500322d02013cb5314ca2df441880651ce628145018a0d1a7a089c2d9860319de327c39b8a83162e2d048e68e8107ca0fb42e58339281e3aacbef8afe8043000c00386dd106228146ae8cef01ee008459a8b8516b63cdc032885902be169c2d4885108620cdc006836d06860d341a08027068a005c8a381b12a22043a013c85125920ac45a483dd07ca029a010c6dd1062) (q (ReplayFast.packedGroup 6 0x1d0c017940d1246245453c855d023e3e1a003c0030346032c0448135000e04040cb875717be10ec50d8a1d142a28844dd89351c7627c464f88ad087e006c08681a705aa01d4208816f0601006e00180890196002c09a81010eae54341008bdf142a327c50e89f1087627641c681310cc607e48bd816b05be00b400d80f910a2169c1a893ef12da175c284919505561ddc90d402d8006002c0658135020202243ab843b2a1a08045ef8a15193e28844568a1d13e210fc4ec838d026207e48bd816b05be006c07c833910a2286c49a814b04b202bca0688df0092175c070401b8576006a003c003026a068c06580890296001c351802d021a069c07d83250f1a0a2415f816b152626ec71d86ff040201d401e80590262077c33e926513a6254c20f82ca807b052c4ab878c805b001c0018089019604d4005802d02d636a43a4844b00b100b6001800b0112032c0d18135000e009c07c91f700b204c40ef88572a1a499450d8a1d142a08044a98a27126a27644ae95ab046a02bca0680250bae14248d68a671aee1e440f383b4804f0ce42898da304f63c1c0d4812d002e083c6cf8178800f000c09a81a3019602240a580990c92009c07c8007021a069c1928321057e142c71d8e37184e28c2003c0030346052c04480cb026a00b401380f90132192400580310bae1424026804102d6081c6d48c6d0fd21d8401e85af000e224419888d3145228bc49a8e37124222b47098c270652033c17f88bc809b068c2d393ef10b2073c3b482ab143628543bb87950f2e1d044908c9f12ba123c194816d10cd010600180f90016052c0448135005a00c42eb833910a2026432480410086012642b954314360f944dd96c7202a19f2021c50300620ce44288749008602341fd840d2d8e14d4223837315ba0594c1e40438e2e140c3a484bf0ec6098442887c92776005c0c987f9063a088c40581ff0e7a059c27280070c7a249419881b520a629e2020c00b007f140c38b804f018a2a7c812908e807b216475c8a1b03ee2852018c33706a200c2016c0030132032c0168088806304242188021077d009e00180990112032c0d181350f92002c2898027006205ac6d4803d00b100c6044803101320e14057803500b204c4004843b2a1a49940db8c35023208045138499078100d62898f07277600fc4008467002e3afc2718c428063144c1a8833506ae41bc2174027826a068c0a5810d034e03ec192823b0f1a0a2419082bf152608e40568e3b041236bc072842b0a1e251444989270626103c4a98cef10ae4ab43b0883480430ccc0e8401b8a263c1c6db82eb24f241da005c00b003a000c0ae80cb01120084080801b142a009c36c81fb00ee0b5c07c8509089201bc13e402780060574044800b003a0084080801b143e1cdc50e89f1143626ec50a87570b52032c0a581351b5247840b58201004e04c41cc84491fe201c491e85110a1e224c44a88cf12ca0bf40e0862509ee110a013c06f0202009c01b8098804f1c740ae801d003628544ae8a1d13e2286c71b89bb0eae39e4980802300da12cc20e8c4b1579008e80580eb2b6a11440df402180060574005801d0b52032c044814b0f92015c02c81df07320a2c8d08a210a22143c4568135247a3ae41038209040225144498927119e070453c400b8006022409a80cb001604045ef8a15193e45ec0b581970346008436c802303ea347c431810d0eee021c3318d8c804738340a283ff0b8252049734021826a068c065810117be285464f917b02d600840fa8d1f10c604343bb8c57010d00860d187572a1a08045ef8a1b0882285464f8a1d13b227c48bd816b071a0ffc098400b804e03f400181a302ba0224010800b144e33bc0f9885710b204c43a485a90046010a005c0030112068c07e802700421b6409a815d0196052c740803103ea03e468f8d7710c604343bb803510ae286c50e8a15144226ec49a8d1313b222b4005813103be1e444c788bd117625944e7891911b600cc0b582070d060d2455e8805064e0ca410c872b0572106c6eb911080671a8c3e482610de1002e431877710ce0f9435187c90e3a198cb4c934300160032018c1350346032c019980d1a3e00c4086816b2902109a019c6a30db2052c33191af084e08b4041878d0219008e6d9805880431f2409a815d0196052c04c86df004228a45138a2f126a33bc45691cd21223cdc42b8015114219dc49288d506920d3c53c83292295008604c86df02d619243e4813502ba032c0a580811d0200cc0fa80f91a3e219c6bb8863004204341f2877700121a9c42b95330046286c50a8d1312ba00342d48509199a0bcc490855d016615bc2f4400d82ca214419c843125ca48049fa8189050200341a1834d07bd00ce09a815d1d02026404086df0c921b64065803310ae286c4dd804102620024b9f9313186a50cc1f691b3117a1a0c48c820904020a72020c15d0a2605ac3e48851008217042e3843106da05641b4834318924fd41a09201063a0f9476587f68083032c09a8857144222b450f8737143626ec0ae8e8102d6347c4338d7700e604341f28923067236e405796c7038629e402f820908f61a0c45b86248067144c0a580590cee008442885c10b8e10c41b681590b4e0da41a1834d1d724fd41a08325240206a4086402781fa000c09a81a302ba032c044814b004e) (ReplayFast.packedGroup 6 0xc006803b1066280c64f952b07ca3774473909d10a2494c19c96c70b4e0a1a02cc04f00aa018c0018057929e0aa40c38bc3132e021202ac06300a7000c0068012809f013c0298063001a00ec4198a03193e078c026800d0076078c0258063001a20cc50788ad1406327c50589f1140a33bc001805514ba2df45c0828f169e41f4589931706160c3c92995e3033d0156024885880a7018c028c003129e11342d381c7059a1b64739404f80c6000c6dc81dc809700340258b66809b2ca485c8ddd1649012e031803b1066281467791591406327c5af8a5516963cdcbf38e81007900be0b2802e8093169c2d480da805b0c944188435140a280c6778d65193e2f9c8ac8029273a605c016404383b208fa01fc6f7028100f609f88bd0ea2220a016ca7301562b1a015c237140a280c077896117ce1e0c078836a805300a40158d211499006e5e28a0519de4ab437080ab22b2280c64f8a0b13e21e046ab95b714e6218c0ce8a551106252c45e939d0059005619288830dc2005400d4033867220942898ed0805b1b843c08d5720ce177403d83f480432a245e28b16802f04240108016804f144c1a890ce803722d444889010035009651d800e803708347228898802b08e4350836b01d2012a008c06b27e9003600d81fd001a1a8c00880cb026a09e40c1839b0f5205ac04180bb015d004600d81fd001a0ce41e8400d803607f401e80110196006c21e80110196006c0c1800d02d5004600d8005003640bc006c043001a07f40198717153e16f401f400d804a009c021802501f2057404c81a30196006c0068183005a05aa006c043004a026404481f501f205740d180cb0296006c0fe8183026a05ac15a8011001a5b84098400d90a200345138cef10b2169c2d4833705010036324801b03fa1f24740966f10ce3394b4c88bd11760f94204800d002a16a42848a1b142a287c490895d0e6e08642c08625092211ea021c01b03fa010c02480cb0346060c09a810302d60e6c00483c9015d012600d804303fa0f0c1ce82548087009401380250196006c0fe81831b7205aa013c0cb087a006a012c0630037006c2638027004a015c02c813104160e6400e80990ca2010c07c8509242d010e0128057004e01641058399003648f4020c0c90551009e0128a39004a082c02b801b004e1e941538cab045a113c024803b1066280c6878be7140a33bc00e8055109a04ac192836707ca21fc2e08f8516be010c5a54027804a082c02b801d0036012401d8833140a33bc0138055022e04ac05c832524a616a45af85090829009e01d8833140a33bc00e804110ae4ab402a87550ea60a94095802711420c9446a804d0a2233b420a404d864a41b46b28893019e39fc1698ffc8093009400e801b0552253c0c38376808716a4929404180763c845bf403d80ae003a004c099029604c402c80090ca2215c50e8a1513b2327cba695730e4a37fc7b1931305ca126c2bd88bb0432226a01aca051416280c5078cef1aca272464f88ad10ae21648aa931727263cd4260807d118624a40b98171069629e419383290dca101a019c5030189006600c8a04804b0094118801a805f209487040258036131c012402797a63b6441a4025803600940a580cb0346057404c829902d604d4017810d006203e4423802680630ce44128513006a3b442e385a9072500be11b878c805b00b4013c13100b23d9cb354025803600bc0128b97170a2cd45ad8b1f074e1b947398a050b4e16a4677833710ae1d24018803b104a113438490d70a7607e40134031972e2c7c3728e730b4e253a012c02f003619bc3e48025007620cc5028a0b140633bc4e48c9f00622df45948a5d16be2d3c58993931e6a006437286510f16377c8a881528063327c01d884700623a0401e88250f9211343848032807b29945968221172100ce040939311722774019966b164a295411040338cde216442b85b10e921d9415b8420804b00bc00d88250a2600945be8a5d169e2c4c1d38a031a7a327c04d9393067200d443d8ed116fd0096017801b006620c441986d90ae611340128aef15ea0e9c57f40339406327c4238032806b0ce42898825066a2efcb88865f042e02141d640338a262094226870905520b340128fbb132e469432f8565010a1704b85402d8e161d9c01680cd068100c61ec8b54805f066400d402d8e1620943b38ed101ea0592013c0c9195900962898825038e3eecb83401b803628e4005401b8036001c36c80030346002c0658089029604d40168027004a03e40b5820701ba175c017805903be215c50d8a15137624d464f895d0d06384c12886b4805f140ca6483390cc61e7442891af26860abc06882530a864fbc1118c4902ca01442988150805b052c0d18135021a069c192803d057e01640ef892110ae3ac4aa1850719de153412e80f8804b000c09a800b23ee009c0128059026203e442b85d7142a327c06a89cf0065006e0018099000e068c06580890296006c0868325026a069c3c68a930d5219dc78d401b8016000c003808901321b7c0d180cb026a006c02c81310012046442b8c351436285451089bb126a327c456802f2b56218c98984d106fe02a200dc1350196068c0b580990c921f240a58035006203e428485d7009a00fc057804310ae550c50d8a1514420fb41f789bb126a344c8e98c9f115a)))) (q (q (ReplayFast.packedGroup 6 0x2240098a1b126a38ec4908e9f03f2191c95c83250fa220940a5844d0d3a1a7c388874902d64b8c49987831175004e00780110002007400f800d10b200240808099021a0c9407c8509002a022442b80bd0cba169c3a4884d104a1134867801322ae0e44865816504b61a4413540158c92596a007c001003e0024008810d064a02640068101026a052c0fe801d002a003c05e813103de215c3288779143624847a98e37016e144418686a123f6092448d40158002007c0048011021a0c9404c800d020204d40a581fd003a002c0448cc90c921d5c5ef80e51436287471d8e3723c224844f88daf040214442879301112a0b8a008c00903fa000c0068017002200543768013162d0056000801f0012004400a8b408023005c000801f002200240fe80030cde00743709419015639cc5028a0b141e16a42d78cef1aca27c44e488ad22b2215c01488831122006c47a8023004a41ac1a48027061e0bdc20b8191281a0712013c2cf065d009640183250432599c3584023801207f40018001003e004400b9419140a359467788570e920d740148a0f115a1b84739801d0156456400d8f81141627244f885af109a19bc007890b1686191c94a8d07065d005e00481fd000600345c980170dca004c58d40178002007c0068009168a0056192801103fa000cabd82f1252a281406481f919de3d2a008cb53001a2d5c0048b370dc207f45e28a05118a000400f8a0b139233bc8ac8a51064a10d400e80ab106a245c00a8b550006003c00840158ef21d34ba6966d0d420a72008c001003e00345ab800903fa2d4c5e28a0519de45645018be7141627246b286e1166e0c9421a801d20d602ac52880030cde2d2c284802b161a00540ee8af4801f144c00785ef072d003e006806f00450026000801f002204d400b800f00120e0c0c1839b02d602bc424800d07fa0ce402e837b008a03fcb3040098022026400681010012006609b801300ed0026004800f801e0002004c001003a004400b80f90a1202640068101026a052c00f884907fa0ce400480890c921d5c8bd8bdf1db62fcc0b58a1b127e271402e892123c2110402283290eee1f7200bc011026a000400f801703060e6c0b58079015d005e000941300220034000801f003a01bc0ae800b2f5616a41cc80411a150046000801f073a000c004c339001e21341fe801d104a3f940128165057a54443da817b06e60042000c00d0032052c0658135020202640d181970f0200040fe810d034e0c943c6867910ca187c549822d026231342d381f9015e038c01740018032032c000818302d600340098196800300640d1800d020202643c081970002002407c8027144e005c0098136804f299c0764017819618340068cef1aca215c42c8749017a169c32e8027255a4d3c19b809f002e07e4084960707164b22013c00d020204d40658cef10ae1d7442c8d650e761e040a588c3110622442eb85092b6e26545148d131c6e560c10c834b07c250342bb90de801300640d1800d032e04d40658001006600240134021801a33bc42b803301790066006801903fa000c3378021166a2e5c5d08a7516b62d243709419064a28145058a03141e030c7399295086a33bc4f889c917ce22b48ac88570fa21d7400d889111061a8447f88bd041a08dcac591f4804300640fe803b00060004306800d006200b401a8a6516822abc69e8013004100d60fe86e128321cec6ab8e73140a282c5018a0f07d633bc4e48c9f115a29347498034806300640fe803b0006003400983c6805b00640fe803b000600040068b5316ae2cdc370802d01d9006600c8b97045600345d08a7516b62cd43708e732832283c4568a0519de456442b875d0036558c5018be7141627246b2800300662dac01884352bc64d3c194830f060e1f72018cb5b166a00345d0941914162724370822b14ea39cc50788ad140a33bc8ac88570eba006cac18d650006224410c82f1069203240fc8f4a803742943e7817111050066006801926b6006c009902e8037003400c935b16622cb401c8b2f104a023c4188a03193e0ce40198097066e3b4200cc35f000218341ce803d0062006c00c8021140a282c5018a0f19de35944e48c9f115a456442c88570592130401a8b632b9a02fc10e4035ab565f9c3c086e1008e0124461830f2bc500661ce80030cde00345c98a6d16ce2c6cbe880190dca1e2c83385d70069006e006803d073a000c000860d16a62d5c00d80ec8093011c461843510060c9c10992c318b900f61ce80030062014402b4031873a014a000c00d03c600040a580cb026a040404c81970f0200c408681a706420a2430f85070192169c8684031801a078c000819702ba0264006803d002600c201ec00d02021e040ae81f500924d1a000c055001a078c031800100760f1c0108a05140634f46778d65193e4564014954901363cdc2e9803d273a5f9c59b403b801a2cb4bdf8d571661000600681e300b200ec03188331406327c026804b2a560f940278a0d1ab2000450788ad141627c4001805b00be2df45c0828f169e41f45898afb262e4e6c18791e7033d017e412800d1bba1734473909d01be2144929833902ca5b1cbd6404d801a013202dc00d00b2078c031803b1066280c64f804f0006012c02d8b7d17022d3cadb95a324a60cdc19a85c10b4e09b202dc04b00c6) (ReplayFast.packedGroup 3 0x1642f8003026a032c0a58005021a069c15f8e3b1b5e03946398000800b000c006800503b61b64080813500020044004816b007e0ce400780af078a254c82e981502b90046000800d0a0207ea002c85f001a000c08081350196052c00086a3000a04340d38007064a0a2415f866f126a38ec08a895312a233bc64f885710b24564bf38d2507e61d740b98ac6800b001400480330006003404380a0801f000c010400590be001a001c001001a000c0fe902f04b20012004c00113be2f0479993ca8007000c26380018022026400681010032000400f8009002204341928099001a040409a81fd003a003c07c8509002a)) (q (ReplayFast.packedGroup 2 0x52c00086a300160224003818117be1b640ed81fb1436285449a8c9f1e6a345cbf388bb19060024086878d00863a7a004c003001a04040448bdf142a327c07c885f02ea00043518259010600241f281a907f646b41ac84fd2b190026000833d001a0964b63809507ba48040e982ed14124dac29a85990525) (q (ReplayFast.packedGroup 1 0x740068101026a02248bd8bdf02d6285400380f90a1200dc22440078006002c00281a3014a0002002c001098e000c00280f910be003408081350196) (ReplayFast.packedGroup 0 0x267e003400080030196069400084c70006032c00080050346))))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2398580 : (runProg 6 (evenMask 217) (s2398580,get4 s2398580 0) p2398580).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H1_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1.H1 := by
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
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z255 := (m.upC 5 0 [7, 13] (by decide))
  have Z256 := (m.upC 5 0 [7, 21] (by decide))
  have Z257 := (m.upC 5 0 [7, 37] (by decide))
  have Z259 := (m.upC 5 0 [1, 21] (by decide))
  have Z261 := (m.upC 5 0 [13, 21] (by decide))
  have Z262 := (m.upC 5 0 [13, 37] (by decide))
  have Z263 := (m.upC 5 0 [21, 37] (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z271 := (m.upC 5 1 [7, 13] (by decide))
  have Z272 := (m.upC 5 1 [7, 21] (by decide))
  have Z274 := (m.upC 5 1 [1, 13] (by decide))
  have Z275 := (m.upC 5 1 [1, 21] (by decide))
  have Z277 := (m.upC 5 1 [13, 21] (by decide))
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
  have Z377 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z383 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z385 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z402 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z403 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z408 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z409 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z411 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z412 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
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
  have Z474 := (m.sepC 10 (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z500 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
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
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z531 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z532 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z534 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z537 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z540 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z548 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z559 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z561 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z570 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z587 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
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
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z642 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z648 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z651 := (m.upC 13 0 [9, 5, 45] (by decide))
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
  have Z745 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z766 := (m.upC 15 1 [14, 13, 11] (by decide))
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
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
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
  have Z869 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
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
  have Z956 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z957 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z958 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z963 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z964 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z970 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z983 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z985 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z991 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z994 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1028 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1030 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1032 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1034 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1035 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1037 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1039 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1041 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1043 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1045 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1048 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1053 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1073 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1076 := (m.upC 21 0 [17, 5, 53] (by decide))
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
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1190 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1193 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1216 := (m.sepC 24 (by decide))
  have Z1220 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1231 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1232 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1237 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1246 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1249 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1251 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1252 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1255 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1257 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1258 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1260 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1261 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1271 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1297 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1298 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1306 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1308 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1309 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1327 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1336 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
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
  have Z1422 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1424 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1455 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1456 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1459 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1460 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1462 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1466 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1468 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1471 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1480 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1481 := (m.sepC 29 (by decide))
  have Z1512 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1513 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1539 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1540 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1541 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1543 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1544 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1552 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1555 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1560 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1571 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1572 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1573 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1575 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1576 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1578 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1579 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1593 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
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
  have Z1650 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1655 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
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
  have Z1699 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1719 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1721 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1722 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1727 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1733 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1758 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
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
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1835 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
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
  have Z1864 := (m.upC 36 0 [38, 32, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1876 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1890 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1895 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1902 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1920 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1921 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1925 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1926 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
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
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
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
  have Z2117 := (m.sepC 41 (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2162 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2245 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2249 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2305 := (m.upC 44 1 [45, 46, 60] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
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
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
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
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2578 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2581 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2617 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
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
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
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
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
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
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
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
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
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
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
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
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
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
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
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
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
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
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3621 := (m.bitC 32 0 (by decide))
  have Z3629 := (m.bitC 32 4 (by decide))
  have Z3631 := (m.bitC 32 5 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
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
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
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
  have Z3913 := (m.pairC 1 0 31 0 (by decide))
  have Z3914 := (m.pairC 1 1 31 0 (by decide))
  have Z3919 := (m.pairC 1 0 42 0 (by decide))
  have Z3920 := (m.pairC 1 1 42 0 (by decide))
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
  have Z3937 := (m.pairC 1 0 62 0 (by decide))
  have Z3938 := (m.pairC 1 1 62 0 (by decide))
  have Z3940 := (m.pairC 2 0 7 1 (by decide))
  have Z3941 := (m.pairC 2 1 7 0 (by decide))
  have Z3942 := (m.pairC 2 1 7 1 (by decide))
  have Z3943 := (m.pairC 2 0 11 0 (by decide))
  have Z3944 := (m.pairC 2 1 11 0 (by decide))
  have Z3945 := (m.pairC 2 0 19 0 (by decide))
  have Z3946 := (m.pairC 2 1 19 0 (by decide))
  have Z3947 := (m.pairC 2 0 25 0 (by decide))
  have Z3948 := (m.pairC 2 1 25 0 (by decide))
  have Z3949 := (m.pairC 2 0 26 0 (by decide))
  have Z3950 := (m.pairC 2 1 26 0 (by decide))
  have Z3953 := (m.pairC 2 0 31 0 (by decide))
  have Z3954 := (m.pairC 2 1 31 0 (by decide))
  have Z3959 := (m.pairC 2 0 42 0 (by decide))
  have Z3960 := (m.pairC 2 1 42 0 (by decide))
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
  have Z3989 := (m.pairC 7 0 31 0 (by decide))
  have Z3990 := (m.pairC 7 1 31 0 (by decide))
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
  have Z4013 := (m.pairC 7 0 62 0 (by decide))
  have Z4014 := (m.pairC 7 1 62 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
  have Z4019 := (m.pairC 11 0 31 0 (by decide))
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4024 := (m.pairC 11 0 47 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
  have Z4035 := (m.pairC 19 0 31 0 (by decide))
  have Z4038 := (m.pairC 19 0 42 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4040 := (m.pairC 19 0 47 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4048 := (m.pairC 25 0 26 0 (by decide))
  have Z4050 := (m.pairC 25 0 31 0 (by decide))
  have Z4053 := (m.pairC 25 0 42 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4055 := (m.pairC 25 0 47 0 (by decide))
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4064 := (m.pairC 26 0 31 0 (by decide))
  have Z4067 := (m.pairC 26 0 42 0 (by decide))
  have Z4068 := (m.pairC 26 0 44 0 (by decide))
  have Z4069 := (m.pairC 26 0 47 0 (by decide))
  have Z4070 := (m.pairC 26 0 49 0 (by decide))
  have Z4071 := (m.pairC 26 0 50 0 (by decide))
  have Z4072 := (m.pairC 26 0 52 0 (by decide))
  have Z4073 := (m.pairC 26 0 55 0 (by decide))
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
  have Z4092 := (m.pairC 31 0 42 0 (by decide))
  have Z4093 := (m.pairC 31 0 44 0 (by decide))
  have Z4094 := (m.pairC 31 0 47 0 (by decide))
  have Z4095 := (m.pairC 31 0 49 0 (by decide))
  have Z4096 := (m.pairC 31 0 50 0 (by decide))
  have Z4097 := (m.pairC 31 0 52 0 (by decide))
  have Z4098 := (m.pairC 31 0 55 0 (by decide))
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4101 := (m.pairC 31 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4140 := (m.pairC 47 0 49 0 (by decide))
  have Z4141 := (m.pairC 47 0 50 0 (by decide))
  have Z4142 := (m.pairC 47 0 52 0 (by decide))
  have Z4143 := (m.pairC 47 0 55 0 (by decide))
  have Z4144 := (m.pairC 47 0 59 0 (by decide))
  have Z4146 := (m.pairC 47 0 62 0 (by decide))
  have Z4147 := (m.pairC 49 0 50 0 (by decide))
  have Z4148 := (m.pairC 49 0 52 0 (by decide))
  have Z4149 := (m.pairC 49 0 55 0 (by decide))
  have Z4150 := (m.pairC 49 0 59 0 (by decide))
  have Z4152 := (m.pairC 49 0 62 0 (by decide))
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
  intro h58 h59 h61 h62 h64 h93 h94 h96 h100 h102 h106 h108 h123 h126
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u29 := (R u93 Z1428 93)
  have u30 := (R u94 Z1481 94)
  have u36 := (R u100 Z1799 100)
  have u42 := (R u106 Z2117 106)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2398580 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R u57 Z2926 57),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z854,Z3854,Z854,Z854⟩,(R u93 Z1576 93),Z2425⟩,⟨⟨(R u71 Z302 71),Z3295,(R u71 Z302 71),(R u71 Z302 71)⟩,⟨Z980,Z3944,Z980,Z980⟩,(R u100 Z1841 100),(R Z2565 u58 58)⟩,⟨⟨Z507,Z3495,Z507,Z507⟩,⟨Z1158,Z4027,Z1158,Z1158⟩,Z2045,(R u100 Z2681 100)⟩,⟨⟨(R u94 (R u70 Z673 70) 94),Z3677,(R u94 (R u70 Z673 70) 94),(R u94 (R u70 Z673 70) 94)⟩,⟨(R Z1374 u123 123),Z4143,(R Z1374 u123 123),(R Z1374 u123 123)⟩,(R Z2297 u61 61),Z2811⟩⟩,⟨⟨⟨(R u65 Z33 65),(R u121 (R u106 Z2975 106) 121),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z886,Z3879,Z886,Z886⟩,(R u1 Z1650 1),(R Z2456 u64 64)⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3327,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨(R (R Z1030 u5 5) u29 29),Z3966,(R (R Z1030 u5 5) u29 29),(R (R Z1030 u5 5) u29 29)⟩,(R Z1876 u5 5),Z2593⟩,⟨⟨Z537,Z3534,Z537,Z537⟩,⟨(R Z1213 u96 96),Z4048,(R Z1213 u96 96),(R Z1213 u96 96)⟩,(R u121 Z2107 121),Z2712⟩,⟨⟨(R u71 Z717 71),Z3746,(R u71 Z717 71),(R u71 Z717 71)⟩,⟨Z1390,Z4164,Z1390,Z1390⟩,Z2326,Z2835⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z3100 u123 123),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z924,Z3903,Z924,Z924⟩,Z1699,Z2485⟩,⟨⟨(R u65 Z409 65),Z3380,(R u65 Z409 65),(R u65 Z409 65)⟩,⟨(R u6 Z1076 6),Z3984,(R u6 Z1076 6),(R u6 Z1076 6)⟩,(R u6 Z1925 6),Z2627⟩,⟨⟨(R Z575 u108 108),Z3575,(R Z575 u108 108),(R Z575 u108 108)⟩,⟨(R u121 (R u93 Z1261 93) 121),Z4071,(R u121 (R u93 Z1261 93) 121),(R u121 (R u93 Z1261 93) 121)⟩,Z2172,Z2749⟩,⟨⟨Z755,Z3783,Z755,Z755⟩,(R Z1422 u96 96),Z2382,Z2855⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3231,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨Z951,Z3925,Z951,Z951⟩,(R u100 Z1777 100),(R u121 Z2523 121)⟩,⟨⟨(R u106 Z466 106),Z3433,(R u106 Z466 106),(R u106 Z466 106)⟩,⟨(R u7 Z1120 7),Z4006,(R u7 Z1120 7),(R u7 Z1120 7)⟩,(R u71 Z1994 71),Z2652⟩,⟨⟨(R u93 Z622 93),Z3629,(R u93 Z622 93),(R u93 Z622 93)⟩,⟨Z1327,Z4125,Z1327,Z1327⟩,Z2214,(R u62 Z2770 62)⟩,⟨⟨(R u1 Z804 1),Z3817,(R u1 Z804 1),(R u1 Z804 1)⟩,(R u94 (R u93 Z1513 93) 94),Z2401,Z2890⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R u121 Z2931 121),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z863,Z3861,Z863,Z863⟩,Z1593,Z2433⟩,⟨⟨(R u71 Z310 71),(R (R Z3312 u96 96) u126 126),(R u71 Z310 71),(R u71 Z310 71)⟩,⟨Z986,Z3948,Z986,Z986⟩,(R (R u100 Z1849 100) u108 108),Z2571⟩,⟨⟨Z516,Z3505,Z516,Z516⟩,⟨Z1174,Z4032,Z1174,Z1174⟩,(R u57 Z2076 57),(R u100 Z2685 100)⟩,⟨⟨(R u94 (R u70 Z679 70) 94),Z3716,(R u94 (R u70 Z679 70) 94),(R u94 (R u70 Z679 70) 94)⟩,⟨Z1378,Z4148,Z1378,Z1378⟩,(R Z2302 u61 61),Z2815⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),(R u121 (R u106 Z2982 106) 121),(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z896,Z3883,Z896,Z896⟩,Z1661,(R Z2461 u64 64)⟩,⟨⟨(R u1 Z373 1),Z3335,(R u1 Z373 1),(R u1 Z373 1)⟩,⟨Z1037,Z3970,Z1037,Z1037⟩,Z1895,Z2601⟩,⟨⟨Z551,Z3550,Z551,Z551⟩,⟨(R u57 Z1226 57),Z4055,(R u57 Z1226 57),(R u57 Z1226 57)⟩,(R u106 Z2152 106),(R Z2724 u61 61)⟩,⟨⟨(R u71 Z726 71),Z3758,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1394,(R u62 Z2332 62),Z2839⟩⟩,⟨⟨⟨Z141,(R u121 Z3142 121),Z141,Z141⟩,⟨Z929,Z3907,Z929,Z929⟩,(R u100 Z1722 100),(R u57 Z2490 57)⟩,⟨⟨Z421,Z3386,Z421,Z421⟩,⟨(R u94 (R u70 Z1091 70) 94),(R Z3990 u96 96),(R u94 (R u70 Z1091 70) 94),(R u94 (R u70 Z1091 70) 94)⟩,(R u7 Z1965 7),Z2636⟩,⟨⟨(R Z579 u108 108),Z3606,(R Z579 u108 108),(R Z579 u108 108)⟩,⟨(R (R Z1291 u30 30) u58 58),Z4076,(R (R Z1291 u30 30) u58 58),(R (R Z1291 u30 30) u58 58)⟩,Z2179,Z2753⟩,⟨⟨Z769,Z3789,Z769,Z769⟩,(R Z1427 u96 96),Z2386,Z2859⟩⟩,⟨⟨⟨(R u70 Z275 70),(R (R Z3236 u59 59) u64 64),(R u70 Z275 70),(R u70 Z275 70)⟩,⟨Z957,Z3929,Z957,Z957⟩,Z1784,(R u121 Z2531 121)⟩,⟨⟨Z480,Z3441,Z480,Z480⟩,⟨(R u7 Z1129 7),Z4010,(R u7 Z1129 7),(R u7 Z1129 7)⟩,(R u71 Z2002 71),Z2660⟩,⟨⟨(R u6 Z635 6),Z3635,(R u6 Z635 6),(R u6 Z635 6)⟩,⟨(R Z1345 u59 59),Z4129,(R Z1345 u59 59),(R Z1345 u59 59)⟩,(R (R Z2221 u108 108) u123 123),Z2783⟩,⟨⟨(R u65 Z824 65),Z3825,(R u65 Z824 65),(R u65 Z824 65)⟩,Z1540,Z2411,Z2897⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u121 Z2939 121),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z872,Z3866,Z872,Z872⟩,(R (R Z1610 u30 30) u64 64),Z2437⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3317,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨Z999,(R Z3954 u96 96),Z999,Z999⟩,Z1857,Z2580⟩,⟨⟨Z524,Z3512,Z524,Z524⟩,⟨Z1184,Z4039,Z1184,Z1184⟩,(R u57 Z2083 57),(R u100 Z2689 100)⟩,⟨⟨(R u7 Z694 7),Z3722,(R u7 Z694 7),(R u7 Z694 7)⟩,⟨Z1382,Z4153,Z1382,Z1382⟩,Z2306,Z2820⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),(R (R (R Z3074 u58 58) u59 59) u64 64),(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z902,Z3895,Z902,Z902⟩,(R u65 Z1676 65),Z2471⟩,⟨⟨(R u1 Z383 1),Z3351,(R u1 Z383 1),(R u1 Z383 1)⟩,⟨(R u93 Z1045 93),Z3974,(R u93 Z1045 93),(R u93 Z1045 93)⟩,(R u6 Z1909 6),(R Z2615 u59 59)⟩,⟨⟨Z556,Z3563,Z556,Z556⟩,⟨(R u121 Z1246 121),Z4059,(R u121 Z1246 121),(R u121 Z1246 121)⟩,(R u106 Z2163 106),Z2732⟩,⟨⟨(R u71 Z732 71),Z3762,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1405,(R u62 Z2343 62),Z2844⟩⟩,⟨⟨⟨Z188,(R u121 (R u93 Z3149 93) 121),Z188,Z188⟩,⟨Z937,(R Z3913 u96 96),Z937,Z937⟩,Z1758,(R u57 Z2499 57)⟩,⟨⟨Z450,Z3413,Z450,Z450⟩,⟨(R u70 Z1099 70),Z3998,(R u70 Z1099 70),(R u70 Z1099 70)⟩,(R u7 Z1973 7),Z2643⟩,⟨⟨Z607,Z3614,Z607,Z607⟩,⟨Z1297,(R Z4095 u96 96),Z1297,Z1297⟩,Z2188,Z2760⟩,⟨⟨(R Z789 u96 96),Z3794,(R Z789 u96 96),(R Z789 u96 96)⟩,(R u94 (R u93 Z1459 93) 94),Z2390,Z2869⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3246,(R u7 Z286 7),(R u7 Z286 7)⟩,⟨Z970,Z3933,Z970,Z970⟩,(R u100 Z1826 100),Z2542⟩,⟨⟨Z493,Z3458,Z493,Z493⟩,⟨(R u71 Z1144 71),Z4016,(R u71 Z1144 71),(R u71 Z1144 71)⟩,Z2011,(R Z2672 u36 36)⟩,⟨⟨(R u6 Z648 6),Z3644,(R u6 Z648 6),(R u6 Z648 6)⟩,⟨Z1353,Z4134,Z1353,Z1353⟩,Z2233,(R (R Z2803 u102 102) u126 126)⟩,⟨⟨(R u65 Z832 65),Z3829,(R u65 Z832 65),(R u65 Z832 65)⟩,Z1552,Z2415,Z2902⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R u121 Z2943 121),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z878,Z3875,Z878,Z878⟩,Z1640,Z2444⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3321,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨Z1003,Z3962,Z1003,Z1003⟩,Z1866,Z2589⟩,⟨⟨Z528,Z3519,Z528,Z528⟩,⟨Z1193,Z4043,Z1193,Z1193⟩,(R u121 (R u106 Z2100 106) 121),(R u100 Z2693 100)⟩,⟨⟨(R u7 Z703 7),Z3735,(R u7 Z703 7),(R u7 Z703 7)⟩,⟨Z1386,Z4158,Z1386,Z1386⟩,Z2320,Z2829⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3089,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z913,Z3899,Z913,Z913⟩,(R u65 Z1684 65),Z2481⟩,⟨⟨(R u65 Z402 65),Z3373,(R u65 Z402 65),(R u65 Z402 65)⟩,⟨(R u6 Z1060 6),Z3980,(R u6 Z1060 6),(R u6 Z1060 6)⟩,(R u6 Z1918 6),(R Z2619 u59 59)⟩,⟨⟨Z565,Z3569,Z565,Z565⟩,⟨(R u121 (R u93 Z1255 93) 121),Z4067,(R u121 (R u93 Z1255 93) 121),(R u121 (R u93 Z1255 93) 121)⟩,(R (R u106 Z2167 106) u108 108),Z2742⟩,⟨⟨Z746,Z3776,Z746,Z746⟩,Z1415,Z2359,Z2849⟩⟩,⟨⟨⟨(R u6 Z259 6),(R (R u62 (R (R (R Z3181 u30 30) u58 58) u61 61) 62) u64 64),(R u6 Z259 6),(R u6 Z259 6)⟩,⟨Z947,Z3921,Z947,Z947⟩,(R Z1769 u36 36),(R u57 Z2506 57)⟩,⟨⟨(R u106 Z457 106),Z3424,(R u106 Z457 106),(R u106 Z457 106)⟩,⟨Z1110,Z4002,Z1110,Z1110⟩,(R u7 Z1978 7),Z2647⟩,⟨⟨Z613,Z3618,Z613,Z613⟩,⟨(R u94 Z1308 94),(R Z4099 u96 96),(R u94 Z1308 94),(R u94 Z1308 94)⟩,(R Z2194 u59 59),Z2765⟩,⟨⟨(R u1 Z795 1),Z3806,(R u1 Z795 1),(R u1 Z795 1)⟩,(R u93 Z1468 93),Z2395,(R Z2884 u64 64)⟩⟩,⟨⟨⟨(R u7 Z296 7),(R Z3259 u123 123),(R u7 Z296 7),(R u7 Z296 7)⟩,⟨Z975,Z3940,Z975,Z975⟩,(R u100 Z1832 100),Z2557⟩,⟨⟨Z501,Z3477,Z501,Z501⟩,⟨(R u71 Z1152 71),Z4023,(R u71 Z1152 71),(R u71 Z1152 71)⟩,(R Z2033 u36 36),Z2677⟩,⟨⟨(R u70 Z664 70),Z3663,(R u70 Z664 70),(R u70 Z664 70)⟩,⟨(R Z1370 u123 123),Z4139,(R Z1370 u123 123),(R Z1370 u123 123)⟩,Z2276,Z2807⟩,⟨⟨Z845,Z3835,Z845,Z845⟩,(R u93 Z1571 93),Z2420,Z2908⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R u57 Z2927 57),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z856,Z3858,Z856,Z856⟩,Z1578,Z2427⟩,⟨⟨(R u71 Z303 71),Z3296,(R u71 Z303 71),(R u71 Z303 71)⟩,⟨Z982,Z3945,Z982,Z982⟩,(R (R u100 Z1846 100) u108 108),(R Z2566 u58 58)⟩,⟨⟨Z510,Z3498,Z510,Z510⟩,⟨Z1163,Z4028,Z1163,Z1163⟩,(R u100 Z2054 100),Z2682⟩,⟨⟨(R u70 Z674 70),Z3689,(R u70 Z674 70),(R u70 Z674 70)⟩,⟨Z1375,Z4144,Z1375,Z1375⟩,(R Z2299 u61 61),Z2812⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R u121 Z2976 121),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z889,Z3880,Z889,Z889⟩,(R u1 Z1653 1),(R Z2458 u64 64)⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3328,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨(R u93 Z1032 93),Z3967,(R u93 Z1032 93),(R u93 Z1032 93)⟩,Z1889,Z2594⟩,⟨⟨Z540,Z3545,Z540,Z540⟩,⟨Z1216,(R Z4050 u96 96),Z1216,Z1216⟩,(R u121 Z2109 121),Z2713⟩,⟨⟨(R u71 Z720 71),Z3749,(R u71 Z720 71),(R u71 Z720 71)⟩,⟨Z1391,Z4166,Z1391,Z1391⟩,Z2327,Z2836⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R Z3101 u108 108) u123 123),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z925,Z3904,Z925,Z925⟩,(R (R Z1715 u36 36) u42 42),(R Z2486 u108 108)⟩,⟨⟨(R u65 Z411 65),Z3382,(R u65 Z411 65),(R u65 Z411 65)⟩,⟨(R Z1079 u30 30),Z3985,(R Z1079 u30 30),(R Z1079 u30 30)⟩,Z1926,Z2630⟩,⟨⟨(R Z576 u108 108),Z3577,(R Z576 u108 108),(R Z576 u108 108)⟩,⟨Z1269,Z4072,Z1269,Z1269⟩,Z2174,Z2750⟩,⟨⟨Z758,Z3784,Z758,Z758⟩,(R Z1423 u96 96),Z2383,Z2856⟩⟩,⟨⟨⟨(R u70 Z271 70),(R (R (R Z3232 u59 59) u61 61) u64 64),(R u70 Z271 70),(R u70 Z271 70)⟩,⟨Z952,Z3926,Z952,Z952⟩,(R u100 Z1778 100),(R u121 Z2525 121)⟩,⟨⟨Z468,Z3434,Z468,Z468⟩,⟨(R u7 Z1122 7),Z4007,(R u7 Z1122 7),(R u7 Z1122 7)⟩,(R u71 Z1997 71),Z2654⟩,⟨⟨(R u93 Z625 93),Z3631,(R u93 Z625 93),(R u93 Z625 93)⟩,⟨Z1336,Z4126,Z1336,Z1336⟩,(R (R Z2217 u108 108) u123 123),(R u62 Z2771 62)⟩,⟨⟨(R u1 Z806 1),Z3818,(R u1 Z806 1),(R u1 Z806 1)⟩,(R (R (R u94 Z1533 94) u96 96) u126 126),Z2404,Z2891⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R u121 Z2932 121),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z866,Z3862,Z866,Z866⟩,Z1595,Z2434⟩,⟨⟨(R u71 Z311 71),(R (R Z3313 u96 96) u126 126),(R u71 Z311 71),(R u71 Z311 71)⟩,⟨Z991,Z3949,Z991,Z991⟩,(R (R u100 Z1850 100) u108 108),Z2573⟩,⟨⟨Z519,Z3508,Z519,Z519⟩,⟨Z1176,Z4033,Z1176,Z1176⟩,(R u57 Z2078 57),Z2686⟩,⟨⟨Z686,Z3718,Z686,Z686⟩,⟨Z1379,Z4149,Z1379,Z1379⟩,Z2303,Z2817⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3052,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z897,Z3884,Z897,Z897⟩,(R u65 Z1670 65),Z2464⟩,⟨⟨(R u1 Z376 1),Z3337,(R u1 Z376 1),(R u1 Z376 1)⟩,⟨(R u93 Z1039 93),Z3971,(R u93 Z1039 93),(R u93 Z1039 93)⟩,(R (R Z1900 u69 69) u102 102),Z2607⟩,⟨⟨Z552,Z3555,Z552,Z552⟩,⟨(R u57 Z1231 57),Z4056,(R u57 Z1231 57),(R u57 Z1231 57)⟩,(R u106 Z2160 106),(R Z2725 u61 61)⟩,⟨⟨(R u71 Z727 71),Z3759,(R u71 Z727 71),(R u71 Z727 71)⟩,Z1395,Z2333,Z2840⟩⟩,⟨⟨⟨(R Z163 u36 36),(R u121 Z3143 121),(R Z163 u36 36),(R Z163 u36 36)⟩,⟨Z931,Z3908,Z931,Z931⟩,(R u106 Z1727 106),(R u57 Z2493 57)⟩,⟨⟨Z424,Z3388,Z424,Z424⟩,⟨(R u70 Z1093 70),Z3995,(R u70 Z1093 70),(R u70 Z1093 70)⟩,(R u7 Z1967 7),Z2639⟩,⟨⟨Z580,Z3608,Z580,Z580⟩,⟨(R (R Z1292 u30 30) u58 58),(R Z4092 u96 96),(R (R Z1292 u30 30) u58 58),(R (R Z1292 u30 30) u58 58)⟩,Z2181,Z2754⟩,⟨⟨Z772,Z3791,Z772,Z772⟩,(R u94 (R u93 Z1455 93) 94),Z2387,Z2860⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3239,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z958,Z3930,Z958,Z958⟩,Z1786,(R u121 Z2532 121)⟩,⟨⟨Z481,Z3443,Z481,Z481⟩,⟨(R u7 Z1130 7),Z4013,(R u7 Z1130 7),(R u7 Z1130 7)⟩,(R u71 Z2003 71),Z2662⟩,⟨⟨(R u6 Z638 6),Z3639,(R u6 Z638 6),(R u6 Z638 6)⟩,⟨(R Z1346 u59 59),Z4131,(R Z1346 u59 59),(R Z1346 u59 59)⟩,(R Z2222 u123 123),Z2786⟩,⟨⟨(R u65 Z826 65),Z3826,(R u65 Z826 65),(R u65 Z826 65)⟩,Z1541,Z2412,Z2899⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u121 Z2940 121),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z873,Z3868,Z873,Z873⟩,(R (R Z1611 u30 30) u64 64),Z2439⟩,⟨⟨Z315,Z3318,Z315,Z315⟩,⟨Z1000,Z3959,Z1000,Z1000⟩,Z1860,Z2581⟩,⟨⟨Z525,Z3514,Z525,Z525⟩,⟨Z1186,Z4040,Z1186,Z1186⟩,(R u121 (R u106 Z2093 106) 121),(R u100 Z2690 100)⟩,⟨⟨(R u7 Z695 7),Z3725,(R u7 Z695 7),(R u7 Z695 7)⟩,⟨Z1383,Z4154,Z1383,Z1383⟩,Z2311,Z2821⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),(R (R (R Z3075 u58 58) u59 59) u64 64),(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z903,Z3896,Z903,Z903⟩,(R u65 Z1679 65),Z2475⟩,⟨⟨(R u1 Z385 1),Z3352,(R u1 Z385 1),(R u1 Z385 1)⟩,⟨(R u93 Z1048 93),Z3977,(R u93 Z1048 93),(R u93 Z1048 93)⟩,(R u6 Z1912 6),(R Z2616 u59 59)⟩,⟨⟨Z559,Z3564,Z559,Z559⟩,⟨(R u121 (R u93 Z1249 93) 121),Z4060,(R u121 (R u93 Z1249 93) 121),(R u121 (R u93 Z1249 93) 121)⟩,(R (R u106 Z2164 106) u108 108),Z2733⟩,⟨⟨Z735,Z3763,Z735,Z735⟩,Z1409,(R u62 Z2345 62),Z2845⟩⟩,⟨⟨⟨(R u6 Z255 6),(R u121 (R u93 Z3150 93) 121),(R u6 Z255 6),(R u6 Z255 6)⟩,⟨Z939,(R Z3914 u96 96),Z939,Z939⟩,Z1760,(R u57 Z2502 57)⟩,⟨⟨(R u106 Z451 106),Z3415,(R u106 Z451 106),(R u106 Z451 106)⟩,⟨(R u94 (R u70 Z1100 70) 94),Z3999,(R u94 (R u70 Z1100 70) 94),(R u94 (R u70 Z1100 70) 94)⟩,(R u7 Z1974 7),(R Z2644 u123 123)⟩,⟨⟨(R u93 Z609 93),Z3615,(R u93 Z609 93),(R u93 Z609 93)⟩,⟨Z1298,(R Z4096 u96 96),Z1298,Z1298⟩,(R Z2191 u59 59),(R u62 Z2761 62)⟩,⟨⟨(R Z790 u96 96),Z3801,(R Z790 u96 96),(R Z790 u96 96)⟩,(R u94 (R u93 Z1460 93) 94),Z2392,(R Z2880 u64 64)⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3247,(R u7 Z287 7),(R u7 Z287 7)⟩,⟨Z972,Z3934,Z972,Z972⟩,(R u100 Z1828 100),Z2545⟩,⟨⟨Z495,Z3469,Z495,Z495⟩,⟨(R u71 Z1146 71),Z4017,(R u71 Z1146 71),(R u71 Z1146 71)⟩,Z2013,Z2674⟩,⟨⟨(R u6 Z651 6),Z3645,(R u6 Z651 6),(R u6 Z651 6)⟩,⟨Z1354,Z4135,Z1354,Z1354⟩,Z2242,(R (R Z2804 u102 102) u126 126)⟩,⟨⟨(R u65 Z834 65),Z3830,(R u65 Z834 65),(R u65 Z834 65)⟩,Z1553,Z2416,Z2903⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R u121 Z2944 121),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z880,Z3876,Z880,Z880⟩,(R u1 Z1644 1),Z2446⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3322,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨Z1004,Z3963,Z1004,Z1004⟩,Z1869,Z2590⟩,⟨⟨Z531,Z3521,Z531,Z531⟩,⟨Z1196,Z4044,Z1196,Z1196⟩,(R u121 Z2102 121),Z2695⟩,⟨⟨(R u7 Z704 7),Z3739,(R u7 Z704 7),(R u7 Z704 7)⟩,⟨Z1387,Z4159,Z1387,Z1387⟩,Z2323,Z2830⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3091,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z916,Z3900,Z916,Z916⟩,(R u65 Z1685 65),(R Z2482 u108 108)⟩,⟨⟨(R u65 Z403 65),Z3375,(R u65 Z403 65),(R u65 Z403 65)⟩,⟨(R u6 Z1063 6),Z3981,(R u6 Z1063 6),(R u6 Z1063 6)⟩,(R u6 Z1920 6),(R Z2620 u59 59)⟩,⟨⟨Z567,Z3570,Z567,Z567⟩,⟨(R u121 Z1257 121),Z4068,(R u121 Z1257 121),(R u121 Z1257 121)⟩,(R u106 Z2168 106),Z2745⟩,⟨⟨Z749,Z3778,Z749,Z749⟩,Z1416,(R u106 Z2362 106),Z2850⟩⟩,⟨⟨⟨(R u6 Z261 6),(R u62 (R (R (R Z3183 u30 30) u58 58) u61 61) 62),(R u6 Z261 6),(R u6 Z261 6)⟩,⟨Z948,Z3922,Z948,Z948⟩,(R u100 Z1773 100),(R u121 Z2516 121)⟩,⟨⟨Z459,Z3425,Z459,Z459⟩,⟨(R u7 Z1113 7),Z4003,(R u7 Z1113 7),(R u7 Z1113 7)⟩,(R u71 Z1988 71),Z2648⟩,⟨⟨(R u93 Z616 93),Z3619,(R u93 Z616 93),(R u93 Z616 93)⟩,⟨Z1309,(R Z4101 u96 96),Z1309,Z1309⟩,(R Z2195 u59 59),Z2766⟩,⟨⟨(R u1 Z798 1),Z3808,(R u1 Z798 1),(R u1 Z798 1)⟩,(R u93 Z1471 93),Z2396,(R Z2885 u64 64)⟩⟩,⟨⟨⟨(R u7 Z297 7),(R Z3260 u123 123),(R u7 Z297 7),(R u7 Z297 7)⟩,⟨Z976,Z3941,Z976,Z976⟩,(R u100 Z1835 100),Z2560⟩,⟨⟨Z503,Z3488,Z503,Z503⟩,⟨(R u71 Z1153 71),Z4024,(R u71 Z1153 71),(R u71 Z1153 71)⟩,(R Z2034 u36 36),Z2678⟩,⟨⟨(R u94 (R u70 Z667 70) 94),Z3666,(R u94 (R u70 Z667 70) 94),(R u94 (R u70 Z667 70) 94)⟩,⟨(R Z1371 u123 123),Z4140,(R Z1371 u123 123),(R Z1371 u123 123)⟩,Z2278,Z2808⟩,⟨⟨Z847,Z3837,Z847,Z847⟩,(R u93 Z1572 93),Z2421,Z2909⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R u57 Z2928 57),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z858,Z3859,Z858,Z858⟩,Z1579,Z2430⟩,⟨⟨(R u71 Z308 71),Z3298,(R u71 Z308 71),(R u71 Z308 71)⟩,⟨Z983,Z3946,Z983,Z983⟩,(R (R u100 Z1847 100) u108 108),(R Z2567 u58 58)⟩,⟨⟨Z512,Z3500,Z512,Z512⟩,⟨Z1168,Z4029,Z1168,Z1168⟩,(R Z2061 u102 102),(R u100 Z2683 100)⟩,⟨⟨(R u94 (R u70 Z676 70) 94),Z3690,(R u94 (R u70 Z676 70) 94),(R u94 (R u70 Z676 70) 94)⟩,⟨Z1376,Z4146,Z1376,Z1376⟩,(R Z2300 u61 61),Z2813⟩⟩,⟨⟨⟨Z35,(R u121 (R u106 Z2980 106) 121),Z35,Z35⟩,⟨Z892,Z3881,Z892,Z892⟩,(R u1 Z1655 1),(R Z2459 u64 64)⟩,⟨⟨Z368,Z3331,Z368,Z368⟩,⟨Z1034,Z3968,Z1034,Z1034⟩,Z1890,Z2595⟩,⟨⟨Z548,Z3546,Z548,Z548⟩,⟨(R u57 Z1220 57),Z4053,(R u57 Z1220 57),(R u57 Z1220 57)⟩,(R u106 Z2148 106),(R Z2721 u61 61)⟩,⟨⟨(R u71 Z721 71),Z3756,(R u71 Z721 71),(R u71 Z721 71)⟩,Z1392,Z2328,Z2837⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R Z3102 u108 108) u123 123),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z926,Z3905,Z926,Z926⟩,(R (R Z1719 u36 36) u42 42),(R Z2487 u108 108)⟩,⟨⟨(R u65 Z412 65),Z3384,(R u65 Z412 65),(R u65 Z412 65)⟩,⟨(R u70 Z1086 70),Z3986,(R u70 Z1086 70),(R u70 Z1086 70)⟩,Z1958,Z2632⟩,⟨⟨(R Z577 u108 108),Z3578,(R Z577 u108 108),(R Z577 u108 108)⟩,⟨Z1271,Z4073,Z1271,Z1271⟩,Z2175,Z2751⟩,⟨⟨Z761,Z3786,Z761,Z761⟩,(R Z1424 u96 96),Z2384,Z2857⟩⟩,⟨⟨⟨(R u70 Z272 70),(R (R (R Z3233 u59 59) u61 61) u64 64),(R u70 Z272 70),(R u70 Z272 70)⟩,⟨Z953,Z3927,Z953,Z953⟩,(R u100 Z1780 100),(R u121 Z2528 121)⟩,⟨⟨Z474,Z3436,Z474,Z474⟩,⟨(R u7 Z1124 7),Z4008,(R u7 Z1124 7),(R u7 Z1124 7)⟩,(R u71 Z1999 71),Z2656⟩,⟨⟨(R Z628 u69 69),Z3632,(R Z628 u69 69),(R Z628 u69 69)⟩,⟨Z1339,Z4127,Z1339,Z1339⟩,(R (R Z2219 u108 108) u123 123),Z2776⟩,⟨⟨Z814,Z3823,Z814,Z814⟩,Z1534,Z2409,Z2893⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R u121 Z2933 121),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z868,Z3863,Z868,Z868⟩,(R Z1608 u30 30),Z2435⟩,⟨⟨(R u71 Z312 71),(R (R Z3314 u96 96) u126 126),(R u71 Z312 71),(R u71 Z312 71)⟩,⟨Z994,Z3950,Z994,Z994⟩,(R (R u100 Z1851 100) u108 108),Z2578⟩,⟨⟨Z521,Z3509,Z521,Z521⟩,⟨Z1178,(R Z4035 u96 96),Z1178,Z1178⟩,(R u57 Z2080 57),(R u100 Z2687 100)⟩,⟨⟨(R u7 Z688 7),Z3719,(R u7 Z688 7),(R u7 Z688 7)⟩,⟨Z1380,Z4150,Z1380,Z1380⟩,Z2304,Z2818⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3072,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z898,Z3885,Z898,Z898⟩,(R u65 Z1673 65),Z2469⟩,⟨⟨(R u1 Z377 1),Z3339,(R u1 Z377 1),(R u1 Z377 1)⟩,⟨(R u93 Z1041 93),Z3972,(R u93 Z1041 93),(R u93 Z1041 93)⟩,(R (R Z1901 u69 69) u102 102),Z2610⟩,⟨⟨Z553,Z3559,Z553,Z553⟩,⟨(R u57 Z1232 57),Z4057,(R u57 Z1232 57),(R u57 Z1232 57)⟩,(R u106 Z2161 106),(R Z2726 u61 61)⟩,⟨⟨(R u71 Z729 71),Z3760,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1403,(R u62 Z2337 62),Z2841⟩⟩,⟨⟨⟨(R Z164 u36 36),(R u121 (R u93 Z3144 93) 121),(R Z164 u36 36),(R Z164 u36 36)⟩,⟨Z933,Z3909,Z933,Z933⟩,(R u106 (R u100 Z1733 100) 106),(R u57 Z2496 57)⟩,⟨⟨Z433,Z3390,Z433,Z433⟩,⟨(R u70 Z1095 70),Z3996,(R u70 Z1095 70),(R u70 Z1095 70)⟩,(R u7 Z1968 7),(R Z2641 u123 123)⟩,⟨⟨Z587,Z3610,Z587,Z587⟩,⟨(R Z1293 u58 58),(R Z4093 u96 96),(R Z1293 u58 58),(R Z1293 u58 58)⟩,Z2183,(R u62 Z2755 62)⟩,⟨⟨Z778,Z3792,Z778,Z778⟩,(R u94 (R u93 Z1456 93) 94),Z2388,Z2862⟩⟩,⟨⟨⟨(R (R u70 (R Z280 u69 69) 70) u102 102),Z3240,(R (R u70 (R Z280 u69 69) 70) u102 102),(R (R u70 (R Z280 u69 69) 70) u102 102)⟩,⟨Z963,Z3931,Z963,Z963⟩,Z1789,Z2537⟩,⟨⟨Z484,Z3445,Z484,Z484⟩,⟨(R u71 Z1139 71),Z4014,(R u71 Z1139 71),(R u71 Z1139 71)⟩,(R u71 Z2004 71),Z2665⟩,⟨⟨(R u6 Z642 6),Z3641,(R u6 Z642 6),(R u6 Z642 6)⟩,⟨(R Z1347 u59 59),Z4132,(R Z1347 u59 59),(R Z1347 u59 59)⟩,Z2229,Z2792⟩,⟨⟨(R u65 Z828 65),Z3827,(R u65 Z828 65),(R u65 Z828 65)⟩,Z1543,Z2413,Z2900⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R u121 Z2941 121),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z875,Z3873,Z875,Z875⟩,(R Z1612 u64 64),Z2440⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3319,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨Z1001,Z3960,Z1001,Z1001⟩,Z1863,Z2583⟩,⟨⟨Z526,Z3515,Z526,Z526⟩,⟨Z1187,Z4041,Z1187,Z1187⟩,(R u121 (R u106 Z2096 106) 121),Z2691⟩,⟨⟨(R u7 Z700 7),Z3726,(R u7 Z700 7),(R u7 Z700 7)⟩,⟨Z1384,Z4155,Z1384,Z1384⟩,Z2313,Z2823⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),(R (R Z3076 u58 58) u59 59),(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z905,Z3897,Z905,Z905⟩,(R u65 Z1681 65),Z2476⟩,⟨⟨(R u65 Z396 65),Z3353,(R u65 Z396 65),(R u65 Z396 65)⟩,⟨(R Z1053 u69 69),Z3978,(R Z1053 u69 69),(R Z1053 u69 69)⟩,(R u6 Z1914 6),Z2617⟩,⟨⟨Z561,Z3566,Z561,Z561⟩,⟨(R u121 Z1251 121),Z4062,(R u121 Z1251 121),(R u121 Z1251 121)⟩,(R (R u106 Z2165 106) u108 108),Z2738⟩,⟨⟨Z739,Z3764,Z739,Z739⟩,Z1410,(R Z2351 u42 42),Z2846⟩⟩,⟨⟨⟨(R u6 Z256 6),(R (R u62 (R (R Z3179 u58 58) u61 61) 62) u64 64),(R u6 Z256 6),(R u6 Z256 6)⟩,⟨Z942,Z3919,Z942,Z942⟩,Z1763,(R u57 Z2503 57)⟩,⟨⟨Z453,Z3417,Z453,Z453⟩,⟨(R u70 Z1102 70),Z4000,(R u70 Z1102 70),(R u70 Z1102 70)⟩,(R u7 Z1976 7),(R Z2645 u123 123)⟩,⟨⟨Z610,Z3616,Z610,Z610⟩,⟨(R u94 Z1306 94),(R Z4097 u96 96),(R u94 Z1306 94),(R u94 Z1306 94)⟩,Z2192,(R u62 Z2762 62)⟩,⟨⟨(R Z791 u96 96),Z3803,(R Z791 u96 96),(R Z791 u96 96)⟩,(R u94 (R u93 Z1462 93) 94),Z2393,(R Z2881 u64 64)⟩⟩,⟨⟨⟨(R u7 Z293 7),Z3257,(R u7 Z293 7),(R u7 Z293 7)⟩,⟨Z973,Z3937,Z973,Z973⟩,(R u100 Z1829 100),Z2548⟩,⟨⟨Z496,Z3470,Z496,Z496⟩,⟨(R u71 Z1148 71),(R Z4019 u96 96),(R u71 Z1148 71),(R u71 Z1148 71)⟩,Z2019,Z2675⟩,⟨⟨(R Z656 u30 30),Z3651,(R Z656 u30 30),(R Z656 u30 30)⟩,⟨Z1356,Z4136,Z1356,Z1356⟩,(R (R Z2245 u36 36) u42 42),(R (R Z2805 u102 102) u126 126)⟩,⟨⟨(R u65 Z837 65),Z3832,(R u65 Z837 65),(R u65 Z837 65)⟩,(R Z1555 u29 29),Z2418,Z2906⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R u121 Z2945 121) u123 123),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z882,Z3877,Z882,Z882⟩,(R u1 Z1647 1),Z2448⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3323,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨(R (R Z1025 u5 5) u29 29),Z3964,(R (R Z1025 u5 5) u29 29),(R (R Z1025 u5 5) u29 29)⟩,(R Z1874 u5 5),Z2591⟩,⟨⟨Z532,Z3524,Z532,Z532⟩,⟨Z1202,Z4045,Z1202,Z1202⟩,(R u121 Z2104 121),Z2700⟩,⟨⟨(R u7 Z706 7),Z3742,(R u7 Z706 7),(R u7 Z706 7)⟩,⟨Z1388,Z4161,Z1388,Z1388⟩,Z2324,Z2833⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3096,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z919,Z3901,Z919,Z919⟩,Z1687,(R Z2483 u108 108)⟩,⟨⟨(R u65 Z405 65),Z3376,(R u65 Z405 65),(R u65 Z405 65)⟩,⟨(R u6 Z1069 6),Z3982,(R u6 Z1069 6),(R u6 Z1069 6)⟩,(R u6 Z1921 6),Z2624⟩,⟨⟨Z570,Z3572,Z570,Z570⟩,⟨(R u121 Z1258 121),Z4069,(R u121 Z1258 121),(R u121 Z1258 121)⟩,(R (R u106 Z2169 106) u108 108),Z2747⟩,⟨⟨Z751,Z3780,Z751,Z751⟩,Z1417,(R u106 Z2368 106),Z2853⟩⟩,⟨⟨⟨(R u6 Z262 6),(R (R u62 (R (R Z3184 u30 30) u58 58) 62) u64 64),(R u6 Z262 6),(R u6 Z262 6)⟩,⟨Z949,Z3923,Z949,Z949⟩,(R u100 Z1774 100),(R u121 Z2519 121)⟩,⟨⟨(R u106 Z460 106),Z3427,(R u106 Z460 106),(R u106 Z460 106)⟩,⟨(R u7 Z1116 7),Z4004,(R u7 Z1116 7),(R u7 Z1116 7)⟩,(R u71 Z1991 71),Z2649⟩,⟨⟨(R u93 Z618 93),Z3620,(R u93 Z618 93),(R u93 Z618 93)⟩,⟨Z1319,Z4123,Z1319,Z1319⟩,(R Z2196 u59 59),(R u62 Z2767 62)⟩,⟨⟨(R u1 Z800 1),Z3810,(R u1 Z800 1),(R u1 Z800 1)⟩,(R u93 Z1480 93),Z2398,Z2887⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),(R Z3262 u123 123),(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨Z977,Z3942,Z977,Z977⟩,(R u100 Z1837 100),(R Z2562 u58 58)⟩,⟨⟨Z504,Z3489,Z504,Z504⟩,⟨(R u71 Z1155 71),Z4025,(R u71 Z1155 71),(R u71 Z1155 71)⟩,(R u100 Z2042 100),(R u100 Z2679 100)⟩,⟨⟨(R u70 Z668 70),Z3668,(R u70 Z668 70),(R u70 Z668 70)⟩,⟨(R Z1372 u123 123),Z4141,(R Z1372 u123 123),(R Z1372 u123 123)⟩,Z2281,Z2809⟩,⟨⟨Z849,Z3839,Z849,Z849⟩,(R u93 Z1573 93),Z2422,Z2910⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61),(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z860,Z3860,Z860,Z860⟩,(R Z1585 u96 96),Z2432⟩,⟨⟨(R u71 Z309 71),Z3307,(R u71 Z309 71),(R u71 Z309 71)⟩,⟨Z985,Z3947,Z985,Z985⟩,(R u100 Z1848 100),Z2570⟩,⟨⟨Z513,Z3501,Z513,Z513⟩,⟨Z1172,Z4031,Z1172,Z1172⟩,Z2064,Z2684⟩,⟨⟨(R u70 Z677 70),Z3696,(R u70 Z677 70),(R u70 Z677 70)⟩,⟨Z1377,Z4147,Z1377,Z1377⟩,(R Z2301 u61 61),Z2814⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),(R u121 Z2981 121),(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z894,Z3882,Z894,Z894⟩,(R u1 Z1659 1),(R Z2460 u64 64)⟩,⟨⟨(R u1 Z370 1),Z3333,(R u1 Z370 1),(R u1 Z370 1)⟩,⟨(R u93 Z1035 93),Z3969,(R u93 Z1035 93),(R u93 Z1035 93)⟩,Z1892,Z2600⟩,⟨⟨Z550,Z3547,Z550,Z550⟩,⟨(R u57 Z1225 57),Z4054,(R u57 Z1225 57),(R u57 Z1225 57)⟩,(R u106 Z2150 106),(R Z2722 u61 61)⟩,⟨⟨(R u71 Z723 71),Z3757,(R u71 Z723 71),(R u71 Z723 71)⟩,Z1393,Z2329,Z2838⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R Z3103 u108 108) u123 123),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z928,Z3906,Z928,Z928⟩,(R u106 (R u100 Z1721 100) 106),Z2488⟩,⟨⟨Z417,Z3385,Z417,Z417⟩,⟨(R u70 Z1089 70),(R Z3989 u96 96),(R u70 Z1089 70),(R u70 Z1089 70)⟩,(R u7 Z1962 7),Z2633⟩,⟨⟨(R Z578 u108 108),Z3579,(R Z578 u108 108),(R Z578 u108 108)⟩,⟨Z1277,Z4074,Z1277,Z1277⟩,Z2177,Z2752⟩,⟨⟨Z766,Z3787,Z766,Z766⟩,(R Z1426 u96 96),Z2385,Z2858⟩⟩,⟨⟨⟨(R u70 Z274 70),(R (R (R Z3234 u59 59) u61 61) u64 64),(R u70 Z274 70),(R u70 Z274 70)⟩,⟨Z956,Z3928,Z956,Z956⟩,Z1783,(R u121 Z2529 121)⟩,⟨⟨Z478,Z3437,Z478,Z478⟩,⟨(R u7 Z1127 7),Z4009,(R u7 Z1127 7),(R u7 Z1127 7)⟩,(R u71 Z2000 71),Z2658⟩,⟨⟨Z633,Z3633,Z633,Z633⟩,⟨(R Z1344 u59 59),Z4128,(R Z1344 u59 59),(R Z1344 u59 59)⟩,(R (R Z2220 u108 108) u123 123),Z2780⟩,⟨⟨(R u65 Z821 65),Z3824,(R u65 Z821 65),(R u65 Z821 65)⟩,Z1539,Z2410,Z2896⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R u121 Z2934 121),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z869,Z3864,Z869,Z869⟩,(R (R Z1609 u30 30) u64 64),Z2436⟩,⟨⟨(R u71 Z313 71),(R (R Z3316 u96 96) u126 126),(R u71 Z313 71),(R u71 Z313 71)⟩,⟨Z998,(R Z3953 u96 96),Z998,Z998⟩,Z1852,Z2579⟩,⟨⟨Z522,Z3510,Z522,Z522⟩,⟨Z1181,Z4038,Z1181,Z1181⟩,(R u57 Z2081 57),Z2688⟩,⟨⟨(R u7 Z691 7),Z3721,(R u7 Z691 7),(R u7 Z691 7)⟩,⟨Z1381,Z4152,Z1381,Z1381⟩,Z2305,Z2819⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),(R (R (R Z3073 u58 58) u59 59) u64 64),(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z900,Z3886,Z900,Z900⟩,(R u65 Z1675 65),Z2470⟩,⟨⟨(R u1 Z379 1),Z3341,(R u1 Z379 1),(R u1 Z379 1)⟩,⟨Z1043,Z3973,Z1043,Z1043⟩,(R (R Z1902 u69 69) u102 102),Z2613⟩,⟨⟨Z555,Z3560,Z555,Z555⟩,⟨(R Z1237 u29 29),Z4058,(R Z1237 u29 29),(R Z1237 u29 29)⟩,(R u106 Z2162 106),Z2729⟩,⟨⟨(R u71 Z730 71),Z3761,(R u71 Z730 71),(R u71 Z730 71)⟩,Z1404,(R u62 Z2339 62),Z2843⟩⟩,⟨⟨⟨(R u100 Z187 100),(R u121 Z3148 121),(R u100 Z187 100),(R u100 Z187 100)⟩,⟨Z935,Z3910,Z935,Z935⟩,Z1746,(R u57 Z2497 57)⟩,⟨⟨(R Z443 u42 42),Z3412,(R Z443 u42 42),(R Z443 u42 42)⟩,⟨(R u94 (R u70 Z1097 70) 94),Z3997,(R u94 (R u70 Z1097 70) 94),(R u94 (R u70 Z1097 70) 94)⟩,(R u7 Z1971 7),(R Z2642 u123 123)⟩,⟨⟨(R (R Z601 u5 5) u29 29),Z3613,(R (R Z601 u5 5) u29 29),(R (R Z601 u5 5) u29 29)⟩,⟨(R (R Z1295 u30 30) u58 58),(R Z4094 u96 96),(R (R Z1295 u30 30) u58 58),(R (R Z1295 u30 30) u58 58)⟩,Z2185,(R u62 Z2758 62)⟩,⟨⟨(R Z786 u96 96),Z3793,(R Z786 u96 96),(R Z786 u96 96)⟩,(R u94 (R u93 Z1457 93) 94),Z2389,Z2863⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3245,(R u7 Z285 7),(R u7 Z285 7)⟩,⟨Z964,Z3932,Z964,Z964⟩,Z1798,Z2541⟩,⟨⟨Z490,Z3446,Z490,Z490⟩,⟨(R u71 Z1142 71),Z4015,(R u71 Z1142 71),(R u71 Z1142 71)⟩,Z2005,(R Z2670 u36 36)⟩,⟨⟨(R u6 Z644 6),Z3642,(R u6 Z644 6),(R u6 Z644 6)⟩,⟨(R Z1348 u59 59),Z4133,(R Z1348 u59 59),(R Z1348 u59 59)⟩,Z2230,(R (R Z2800 u102 102) u126 126)⟩,⟨⟨(R u65 Z830 65),Z3828,(R u65 Z830 65),(R u65 Z830 65)⟩,Z1544,Z2414,Z2901⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u121 Z2942 121),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z876,Z3874,Z876,Z876⟩,(R (R Z1613 u30 30) u64 64),Z2442⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3320,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨Z1002,Z3961,Z1002,Z1002⟩,Z1864,Z2588⟩,⟨⟨Z527,Z3517,Z527,Z527⟩,⟨Z1190,Z4042,Z1190,Z1190⟩,(R u121 (R u106 Z2098 106) 121),(R u100 Z2692 100)⟩,⟨⟨(R u7 Z701 7),Z3733,(R u7 Z701 7),(R u7 Z701 7)⟩,⟨Z1385,Z4157,Z1385,Z1385⟩,Z2317,Z2824⟩⟩,⟨⟨⟨Z88,(R (R Z3078 u58 58) u64 64),Z88,Z88⟩,⟨Z907,Z3898,Z907,Z907⟩,(R u65 Z1682 65),Z2477⟩,⟨⟨(R u65 Z399 65),Z3372,(R u65 Z399 65),(R u65 Z399 65)⟩,⟨Z1057,Z3979,Z1057,Z1057⟩,(R u6 Z1915 6),(R Z2618 u59 59)⟩,⟨⟨Z564,Z3568,Z564,Z564⟩,⟨(R u121 Z1252 121),(R Z4064 u96 96),(R u121 Z1252 121),(R u121 Z1252 121)⟩,(R (R u106 Z2166 106) u108 108),Z2739⟩,⟨⟨Z745,Z3775,Z745,Z745⟩,Z1411,(R u106 Z2356 106),Z2847⟩⟩,⟨⟨⟨(R u6 Z257 6),(R (R u62 (R (R (R Z3180 u30 30) u58 58) u61 61) 62) u64 64),(R u6 Z257 6),(R u6 Z257 6)⟩,⟨Z945,Z3920,Z945,Z945⟩,(R Z1768 u36 36),(R u57 Z2505 57)⟩,⟨⟨(R u106 Z454 106),Z3422,(R u106 Z454 106),(R u106 Z454 106)⟩,⟨(R u94 (R u70 Z1103 70) 94),Z4001,(R u94 (R u70 Z1103 70) 94),(R u94 (R u70 Z1103 70) 94)⟩,(R u7 Z1977 7),(R Z2646 u123 123)⟩,⟨⟨(R u93 Z612 93),Z3617,(R u93 Z612 93),(R u93 Z612 93)⟩,⟨(R u94 Z1307 94),(R Z4098 u96 96),(R u94 Z1307 94),(R u94 Z1307 94)⟩,(R Z2193 u59 59),(R u62 Z2764 62)⟩,⟨⟨Z792,Z3805,Z792,Z792⟩,(R u93 Z1466 93),Z2394,(R Z2883 u64 64)⟩⟩,⟨⟨⟨(R u7 Z295 7),(R Z3258 u123 123),(R u7 Z295 7),(R u7 Z295 7)⟩,⟨Z974,Z3938,Z974,Z974⟩,(R u100 Z1831 100),Z2554⟩,⟨⟨Z500,Z3472,Z500,Z500⟩,⟨(R u71 Z1150 71),Z4022,(R u71 Z1150 71),(R u71 Z1150 71)⟩,Z2025,(R u100 Z2676 100)⟩,⟨⟨(R u70 Z661 70),Z3661,(R u70 Z661 70),(R u70 Z661 70)⟩,⟨Z1365,Z4137,Z1365,Z1365⟩,(R (R Z2249 u36 36) u42 42),Z2806⟩,⟨⟨Z840,Z3833,Z840,Z840⟩,(R Z1560 u29 29),Z2419,Z2907⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R u121 Z2974 121),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z884,Z3878,Z884,Z884⟩,(R u1 Z1649 1),Z2450⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3325,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨(R (R Z1028 u5 5) u29 29),Z3965,(R (R Z1028 u5 5) u29 29),(R (R Z1028 u5 5) u29 29)⟩,(R Z1875 u5 5),Z2592⟩,⟨⟨Z534,Z3525,Z534,Z534⟩,⟨(R Z1210 u96 96),Z4047,(R Z1210 u96 96),(R Z1210 u96 96)⟩,(R u121 Z2106 121),Z2706⟩,⟨⟨(R u71 Z714 71),Z3743,(R u71 Z714 71),(R u71 Z714 71)⟩,⟨Z1389,Z4162,Z1389,Z1389⟩,Z2325,Z2834⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R Z3099 u108 108) u123 123),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z921,Z3902,Z921,Z921⟩,Z1693,(R Z2484 u108 108)⟩,⟨⟨(R u65 Z408 65),Z3378,(R u65 Z408 65),(R u65 Z408 65)⟩,⟨(R u6 Z1073 6),Z3983,(R u6 Z1073 6),(R u6 Z1073 6)⟩,(R u6 Z1923 6),Z2626⟩,⟨⟨Z574,Z3574,Z574,Z574⟩,⟨(R u121 (R u93 Z1260 93) 121),Z4070,(R u121 (R u93 Z1260 93) 121),(R u121 (R u93 Z1260 93) 121)⟩,Z2170,Z2748⟩,⟨⟨Z752,Z3782,Z752,Z752⟩,Z1421,(R (R Z2379 u102 102) u126 126),Z2854⟩⟩,⟨⟨⟨(R u6 Z263 6),Z3211,(R u6 Z263 6),(R u6 Z263 6)⟩,⟨Z950,Z3924,Z950,Z950⟩,(R u100 Z1775 100),(R u121 Z2522 121)⟩,⟨⟨(R u106 Z463 106),Z3432,(R u106 Z463 106),(R u106 Z463 106)⟩,⟨(R u7 Z1118 7),Z4005,(R u7 Z1118 7),(R u7 Z1118 7)⟩,(R u71 Z1993 71),Z2651⟩,⟨⟨Z619,Z3621,Z619,Z619⟩,⟨Z1322,Z4124,Z1322,Z1322⟩,Z2209,(R u62 Z2768 62)⟩,⟨⟨(R u1 Z802 1),Z3811,(R u1 Z802 1),(R u1 Z802 1)⟩,(R u94 (R u93 Z1512 93) 94),Z2399,Z2888⟩⟩,⟨⟨⟨(R u71 Z301 71),(R Z3263 u123 123),(R u71 Z301 71),(R u71 Z301 71)⟩,⟨Z978,Z3943,Z978,Z978⟩,(R u100 Z1838 100),(R Z2563 u58 58)⟩,⟨⟨Z506,Z3491,Z506,Z506⟩,⟨(R u71 Z1156 71),Z4026,(R u71 Z1156 71),(R u71 Z1156 71)⟩,(R u100 Z2043 100),Z2680⟩,⟨⟨(R u70 Z670 70),Z3670,(R u70 Z670 70),(R u70 Z670 70)⟩,⟨(R Z1373 u123 123),Z4142,(R Z1373 u123 123),(R Z1373 u123 123)⟩,Z2287,Z2810⟩,⟨⟨Z850,Z3841,Z850,Z850⟩,(R u93 Z1575 93),Z2424,Z2911⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2398580 ok2398580)
