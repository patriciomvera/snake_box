import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1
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
private def s1643423 : Store4 := (node (node (node (node (node (lf 141841429446674) (lf 35737953558569) (lf 1826911) (lf 3342687)) (node (lf 50031738707987) (lf 105015911309487) (lf 195720318058532) (lf 123157516910646)) (node (lf 93469629776035) (lf 8560262142083443769480) (lf 811091) (lf 93469629776035)) (node (lf 7449485359) (lf 1008921229322191048) (lf 3244303) (lf 7449485359))) (node (node (lf 1679533) (lf 12416524441) (lf 123710025195735) (lf 3359091)) (node (lf 6241624093) (lf 141300197744825) (lf 1071986469458493610) (lf 123158187999296)) (node (lf 95668787273890) (lf 6241787981) (lf 208914457788476) (lf 95668787273890)) (node (lf 8781505959783715651750) (lf 1531274456344330260) (lf 3457321) (lf 8781505959783715651750))) (node (node (lf 172051) (lf 4094124077) (lf 8265145767599913156766) (lf 3359103)) (node (lf 4228112411) (lf 5167947843) (lf 130307833036972) (lf 1785946)) (node (lf 8560118009301034107016) (lf 5436465223) (lf 17249067233) (lf 8560118009301034107016)) (node (lf 1080961229026328744) (lf 123709622395033) (lf 3359035) (lf 1080961229026328744))) (node (node (lf 118209782210711) (lf 69823350956063) (lf 8302034753247350751392) (lf 139648178307096)) (node (lf 53330676293661) (lf 113263121064130) (lf 1144046262788374702) (lf 53330676293661)) (node (lf 3288703013) (lf 16040714439) (lf 3350935) (lf 3288703013)) (node (lf 1499191) (lf 6510321755) (lf 3260747) (lf 1499191)))) (node (node (node (lf 13020446866) (lf 3825541145) (lf 53332690034719) (lf 3490145)) (node (lf 120409073885339) (lf 140200551866527) (lf 131957033337000) (lf 139650191573046)) (node (lf 3020234789) (lf 113813212455107) (lf 2105577) (lf 3020234789)) (node (lf 7449468967) (lf 712787) (lf 3211543) (lf 7449468967))) (node (node (lf 1695903) (lf 11584834534455804051482) (lf 123710025162959) (lf 3506547)) (node (lf 14832345243) (lf 9445602264933595480224) (lf 7584194667) (lf 139650862661696)) (node (lf 26940786663461) (lf 13758980293) (lf 210015244632158) (lf 26940786663461)) (node (lf 62126769446957) (lf 1540282755446358038) (lf 3178801) (lf 62126769446957))) (node (node (lf 10470228117) (lf 4362575917) (lf 53332555735073) (lf 3506559)) (node (lf 10805829783) (lf 630853) (lf 69826572574799) (lf 128657893703776)) (node (lf 102816082665643) (lf 7449731147) (lf 17248952545) (lf 102816082665643)) (node (lf 450611) (lf 12765570287955625001034) (lf 3162431) (lf 450611))) (node (node (lf 10330428900450345598996) (lf 69823216672799) (lf 9445746396616225063072) (lf 109962437656616)) (node (lf 123705863938201) (lf 1646665) (lf 1974385) (lf 123705863938201)) (node (lf 12684992683) (lf 62128917192783) (lf 3514795) (lf 12684992683)) (node (lf 11437233557518980268054) (lf 794717) (lf 3391829) (lf 11437233557518980268054)))) (node (node (node (lf 110512261243017) (lf 106115288719513) (lf 69825498701903) (lf 3457381)) (node (lf 981871590655615122) (lf 9371810785588751483038) (lf 61030076801067) (lf 123157785346106)) (node (lf 94569275629730) (lf 129207314768067) (lf 1908921) (lf 94569275629730)) (node (lf 12819243183) (lf 6107619411) (lf 3162395) (lf 12819243183))) (node (node (lf 1812127763) (lf 104466222637226) (lf 140202833862815) (lf 3219847)) (node (lf 12684861589) (lf 6644342851) (lf 7584194637) (lf 139651399532616)) (node (lf 128105521160357) (lf 14832771277) (lf 141304358887615) (lf 128105521160357)) (node (lf 11216124835161333678124) (lf 122060287959190) (lf 3424565) (lf 11216124835161333678124))) (node (node (lf 10256777031044749778962) (lf 106115557187757) (lf 1585320401457250336) (lf 102264782405656)) (node (lf 12819095707) (lf 13691846853) (lf 140203907735787) (lf 1966192)) (node (lf 102816082649251) (lf 14027448523) (lf 1157564758318907584) (lf 102816082649251)) (node (lf 3959873587) (lf 122610245001371) (lf 3408193) (lf 3959873587))) (node (node (lf 101715631349897) (lf 106115691405487) (lf 7181459523) (lf 1376296)) (node (lf 1008894837821505688) (lf 110514274869385) (lf 1657386792527724592) (lf 1008894837821505688)) (node (lf 15906250925) (lf 62128917192777) (lf 3227913) (lf 15906250925)) (node (lf 104465954168982) (lf 761933) (lf 3359063) (lf 104465954168982)))) (node (node (node (lf 368669) (lf 12416639129) (lf 69825364451359) (lf 3309935)) (node (lf 2214830101) (lf 11806208975238779568160) (lf 130307900137643) (lf 139650460008506)) (node (lf 96218610196643) (lf 1679437) (lf 25502253148) (lf 96218610196643)) (node (lf 16040452267) (lf 5570600981) (lf 3178785) (lf 16040452267))) (node (node (lf 84672462880915) (lf 104466155389082) (lf 140202699612367) (lf 3441021)) (node (lf 2214846487) (lf 13624729795) (lf 132507057873101) (lf 128657222615126)) (node (lf 8560118009301034123428) (lf 15906611405) (lf 140754602934462) (lf 8560118009301034123428)) (node (lf 132504104607919) (lf 123709622509721) (lf 3408183) (lf 132504104607919))) (node (node (lf 118208171548823) (lf 1564735) (lf 141302345474257) (lf 119856968712216)) (node (lf 14966841503) (lf 113812943986883) (lf 140203907735727) (lf 139654083887216)) (node (lf 837765199746654370) (lf 13893198023) (lf 3219847) (lf 837765199746654370)) (node (lf 1387141674337452052) (lf 120960977551514) (lf 3342663) (lf 1387141674337452052))) (node (node (lf 7969822190145161560200) (lf 106115691372703) (lf 7315431461) (lf 102266795671606)) (node (lf 6644129827) (lf 128106595147913) (lf 9445818464107210014896) (lf 6644129827)) (node (lf 8707709976289488486564) (lf 132506252353743) (lf 3260685) (lf 8707709976289488486564)) (node (lf 1515577) (lf 123160135155916) (lf 3359067) (lf 1515577))))) (node (node (node (node (lf 1335443) (lf 35737953558553) (lf 53332690034775) (lf 3408225)) (node (lf 10404224882845128286226) (lf 105015911309471) (lf 16175145161) (lf 1490998)) (node (lf 1351717) (lf 8560262142083443753096) (lf 811059) (lf 1351717)) (node (lf 4228243499) (lf 1080978823360118984) (lf 3260687) (lf 4228243499))) (node (node (lf 13691617436) (lf 864792845495894168) (lf 123710025195727) (lf 3391859)) (node (lf 10805813403) (lf 141300197728417) (lf 129758144315562) (lf 1572928)) (node (lf 100067236446375) (lf 6241755205) (lf 208914457788476) (lf 100067236446375)) (node (lf 1450033) (lf 186923151294484) (lf 3162411) (lf 1450033))) (node (node (lf 204821) (lf 4094124061) (lf 9371954918370892693662) (lf 3383707)) (node (lf 6375596059) (lf 565315) (lf 131957301805228) (lf 131956025983066)) (node (lf 1400875) (lf 6376005711) (lf 17249067201) (lf 1400875)) (node (lf 1080969475564880044) (lf 15101272217) (lf 3391803) (lf 1080969475564880044))) (node (node (lf 819742003801809042) (lf 69823216705591) (lf 9445746397716005191840) (lf 100066832859176)) (node (lf 53330676293657) (lf 117661167575234) (lf 1080995317913600174) (lf 53330676293657)) (node (lf 7315267629) (lf 16040845519) (lf 3416479) (lf 7315267629)) (node (lf 34638441930775) (lf 53332555816989) (lf 3178833) (lf 34638441930775)))) (node (node (node (lf 40134926082057) (lf 35737953443865) (lf 53332690001999) (lf 3514795)) (node (lf 120409073901723) (lf 140200551833775) (lf 1925227) (lf 105565599039546)) (node (lf 335909) (lf 129207314784459) (lf 2105561) (lf 335909)) (node (lf 7449600047) (lf 745555) (lf 3277079) (lf 7449600047))) (node (node (lf 1695919) (lf 11584825526706189451290) (lf 140202833862871) (lf 3252619)) (node (lf 10805813397) (lf 9445602264933327044768) (lf 7584194667) (lf 119860189937736)) (node (lf 10920724719606218145828) (lf 14832738507) (lf 210015244632126) (lf 10920724719606218145828)) (node (lf 62126769446953) (lf 1540278906820018198) (lf 3211569) (lf 62126769446953))) (node (node (lf 1237015) (lf 532541) (lf 1585320401457348688) (lf 3539327)) (node (lf 12819112095) (lf 112713432342723) (lf 69826572574767) (lf 131956428636256)) (node (lf 129204361732267) (lf 6375989319) (lf 17248952513) (lf 129204361732267)) (node (lf 483379) (lf 12765570287955625000986) (lf 3277119) (lf 483379))) (node (node (lf 10330428900450345582600) (lf 96111964126363120197550110) (lf 876643) (lf 117659019165736)) (node (lf 123708011454621) (lf 44535120453701) (lf 62129856716849) (lf 123708011454621)) (node (lf 15906218155) (lf 53331750395977) (lf 3547567) (lf 15906218155)) (node (lf 105015777091735) (lf 6510321693) (lf 3424597) (lf 105015777091735)))) (node (node (node (lf 11275534473) (lf 12953526455) (lf 69825498701855) (lf 3359083)) (node (lf 1286173) (lf 9371810785588483047582) (lf 13355938164705535475786) (lf 1523770)) (node (lf 11544076450) (lf 981897982156300482) (lf 1777849) (lf 11544076450)) (node (lf 16040468655) (lf 5839151171) (lf 3195163) (lf 16040468655))) (node (node (lf 10134659219) (lf 104466222637210) (lf 122610245099727) (lf 3375485)) (node (lf 14832345237) (lf 6644392003) (lf 7584194605) (lf 119861129461846)) (node (lf 101716705222793) (lf 15906513101) (lf 140203773386943) (lf 101716705222793)) (node (lf 106114751783085) (lf 118761685827734) (lf 3473717) (lf 106114751783085))) (node (node (lf 100615582834835) (lf 106115557187741) (lf 1585320401323032608) (lf 105563317338136)) (node (lf 14966579355) (lf 1630279) (lf 132507192090831) (lf 2080894)) (node (lf 129204361715875) (lf 14027448519) (lf 3162371) (lf 129204361715875)) (node (lf 3959840803) (lf 122060556427466) (lf 3440961) (lf 3959840803))) (node (node (lf 7969822190145161576596) (lf 106115691405471) (lf 7181459491) (lf 128654135607336)) (node (lf 1008911880453079196) (lf 128107132035271) (lf 141303419314385) (lf 1008911880453079196)) (node (lf 12684992677) (lf 12396644407632502292552) (lf 3178765) (lf 12684992677)) (node (lf 101167352037526) (lf 761885) (lf 3408215) (lf 101167352037526)))) (node (node (node (lf 147339658756124) (lf 106115288604825) (lf 69825364418639) (lf 3408241)) (node (lf 4093911069) (lf 11806208975238779502624) (lf 131407411765419) (lf 109964048269376)) (node (lf 100616656707747) (lf 5167996997) (lf 25502253116) (lf 100616656707747)) (node (lf 12819226791) (lf 186923151409220) (lf 3277089) (lf 12819226791))) (node (node (lf 1220629) (lf 1548349) (lf 140202699612319) (lf 3473789)) (node (lf 4228128799) (lf 111063963566275) (lf 132507057873069) (lf 131955757547606)) (node (lf 8560081976655523119240) (lf 8707854109071898132676) (lf 1153061708313116862) (lf 8560081976655523119240)) (node (lf 106114751766697) (lf 14564384969) (lf 3424567) (lf 106114751766697))) (node (node (lf 118209782161559) (lf 35738356244535) (lf 141302345474209) (lf 123155503644696)) (node (lf 1318945) (lf 118210990497987) (lf 140203773485263) (lf 1318945)) (node (lf 1053937981860438178) (lf 14966972619) (lf 3227907) (lf 1053937981860438178)) (node (lf 1387139474911428628) (lf 122060489179290) (lf 3424585) (lf 1387139474911428628))) (node (node (lf 1269787) (lf 140200686117047) (lf 195720318304324) (lf 105565330604086)) (node (lf 11208532131) (lf 8560262142083443769540) (lf 9445818464107209818288) (lf 11208532131)) (node (lf 1433647) (lf 123709085556937) (lf 3293453) (lf 1433647)) (node (lf 4362543159) (lf 123160135155868) (lf 3391835) (lf 4362543159))))) (node (node (node (node (lf 1597587) (lf 4362543145) (lf 53332690034767) (lf 3440993)) (node (lf 10404368998033204142098) (lf 140200551866551) (lf 16175145129) (lf 128655075131446)) (node (lf 2751766563) (lf 1663051) (lf 679987) (lf 2751766563)) (node (lf 7449468971) (lf 1080987069898670284) (lf 3293455) (lf 7449468971))) (node (node (lf 148439304618014) (lf 1531963) (lf 140202833862875) (lf 3424627)) (node (lf 10537361557) (lf 9445602264933595545776) (lf 130857655943338) (lf 128655746220096)) (node (lf 100067236438178) (lf 7315628109) (lf 2089087) (lf 100067236438178)) (node (lf 62126769446959) (lf 1761367) (lf 3260715) (lf 62126769446959))) (node (node (lf 237589) (lf 499771) (lf 9371950412022486253726) (lf 3408255)) (node (lf 6375858207) (lf 5167980613) (lf 1957999) (lf 139652607492186)) (node (lf 32438613270563) (lf 7449747535) (lf 141304358904001) (lf 32438613270563)) (node (lf 1080969475564880040) (lf 14564270233) (lf 3440955) (lf 1080969475564880040))) (node (node (lf 963857191877664914) (lf 69823216705583) (lf 9445746397716005126304) (lf 102265856147496)) (node (lf 10625612834976808796184) (lf 117661570236615) (lf 1144046262788145326) (lf 10625612834976808796184)) (node (lf 11879686315) (lf 8781650092566125297862) (lf 3449251) (lf 11879686315)) (node (lf 11437260579666835947558) (lf 761947) (lf 3211601) (lf 11437260579666835947558)))) (node (node (node (lf 145138219417609) (lf 11511056563710617518104) (lf 69825498701911) (lf 3391845)) (node (lf 120409073868947) (lf 140200551833759) (lf 59930565173291) (lf 109963645616186)) (node (lf 368677) (lf 120410416439491) (lf 2105529) (lf 368677)) (node (lf 11879702699) (lf 680003) (lf 3424537) (lf 11879702699))) (node (node (lf 13825851550) (lf 105016045559963) (lf 123710025162911) (lf 3449251)) (node (lf 12684894365) (lf 9445602263833815416992) (lf 893035) (lf 1638472)) (node (lf 10920724719606218129416) (lf 15906480331) (lf 210015244501054) (lf 10920724719606218129416)) (node (lf 11215908654132681343016) (lf 122609976533143) (lf 3375413) (lf 11215908654132681343016))) (node (node (lf 47832447000599) (lf 499757) (lf 1585320401457348640) (lf 92369177608216)) (node (lf 14966595743) (lf 13423386818) (lf 69826438324303) (lf 139653010145376)) (node (lf 102815948431523) (lf 7449731143) (lf 17248821441) (lf 102815948431523)) (node (lf 417827) (lf 122610379350219) (lf 3309887) (lf 417827))) (node (node (lf 101715094462601) (lf 96114251527134608588390430) (lf 811075) (lf 119858042454056)) (node (lf 123708011454617) (lf 1477224663142154308) (lf 1657386792662171728) (lf 123708011454617)) (node (lf 11879686309) (lf 62127843418185) (lf 3383707) (lf 11879686309)) (node (lf 105015642742935) (lf 6510321741) (lf 3473749) (lf 105015642742935)))) (node (node (node (lf 13423018121) (lf 101717107875993) (lf 69825364451415) (lf 3457387)) (node (lf 1946378261) (lf 1581121) (lf 131407546245323) (lf 128655343566906)) (node (lf 11544101029) (lf 1053955576194228418) (lf 17248887001) (lf 11544101029)) (node (lf 11745452199) (lf 5839151123) (lf 3244315) (lf 11745452199))) (node (node (lf 10403094675) (lf 855787295844155546) (lf 140202699612375) (lf 3391869)) (node (lf 14832607389) (lf 13356277955) (lf 893005) (lf 123159664394326)) (node (lf 128104984289417) (lf 14832738501) (lf 140754603065566) (lf 128104984289417)) (node (lf 106114751783081) (lf 122060220711062) (lf 3506485) (lf 106114751783081))) (node (node (lf 118207768879251) (lf 103916332482716) (lf 123710025113761) (lf 109961363914776)) (node (lf 12819095703) (lf 47834058006599) (lf 132507192090799) (lf 131957099724906)) (node (lf 129205167055019) (lf 14966989007) (lf 3187075) (lf 129205167055019)) (node (lf 3422855189) (lf 999920078253801626) (lf 3522881) (lf 3422855189))) (node (node (lf 7969822186296669536392) (lf 140200686117051) (lf 7315677253) (lf 131952670539816)) (node (lf 2885984291) (lf 114912455614601) (lf 132506789224625) (lf 2885984291)) (node (lf 15906218149) (lf 12396716465226540220488) (lf 3195149) (lf 15906218149)) (node (lf 855785096552431766) (lf 123709890977997) (lf 3424599) (lf 855785096552431766)))) (node (node (node (lf 1417373) (lf 12953526441) (lf 69825364418591) (lf 3457393)) (node (lf 6241394717) (lf 11806208974138999439392) (lf 130857723322570) (lf 117660629778496)) (node (lf 100617059377319) (lf 7315497035) (lf 25502122044) (lf 100617059377319)) (node (lf 16040452263) (lf 186923151409172) (lf 3293473) (lf 16040452263))) (node (node (lf 1677893651) (lf 4362575931) (lf 140202699579599) (lf 3506557)) (node (lf 6375612447) (lf 1613893) (lf 131957302051020) (lf 139652339056726)) (node (lf 8560118005452542083208) (lf 1695823) (lf 140203706269886) (lf 8560118005452542083208)) (node (lf 132504104607913) (lf 14564384921) (lf 3506487) (lf 132504104607913))) (node (node (lf 118208171532435) (lf 69823350956091) (lf 123709622460577) (lf 1245208)) (node (lf 53330676293663) (lf 118211393167559) (lf 140203773485231) (lf 53330676293663)) (node (lf 3020251173) (lf 16040714443) (lf 3260675) (lf 3020251173)) (node (lf 1387141673934684180) (lf 1810525) (lf 3457353) (lf 1387141673934684180))) (node (node (lf 50031738724379) (lf 140200686117039) (lf 195720318304292) (lf 117659958689846)) (node (lf 11476967587) (lf 7969930299079227113608) (lf 9445818464106941382832) (lf 11476967587)) (node (lf 3288719403) (lf 132506252353741) (lf 3162383) (lf 3288719403)) (node (lf 3825655849) (lf 121510666272924) (lf 3440987) (lf 3825655849))))) (node (node (node (node (lf 1597603) (lf 4362543129) (lf 69825498701915) (lf 3473761)) (node (lf 120407194837147) (lf 140200551866543) (lf 15638012073) (lf 131953610063926)) (node (lf 303139) (lf 12175328513094859710530) (lf 203416228479026) (lf 303139)) (node (lf 4228243495) (lf 1080987069898670280) (lf 3326223) (lf 4228243495))) (node (node (lf 1433759) (lf 11584834534455804051498) (lf 123710025195679) (lf 3473779)) (node (lf 12684861595) (lf 9445602264933595545760) (lf 1941613) (lf 131954281152576)) (node (lf 1384489) (lf 14027432139) (lf 69826438225983) (lf 1384489)) (node (lf 62125695672361) (lf 1540282755446358086) (lf 3309867) (lf 62125695672361))) (node (node (lf 10470203538) (lf 4094124077) (lf 1843297) (lf 3441023)) (node (lf 10805829787) (lf 598085) (lf 69826572574827) (lf 1835104)) (node (lf 10994736874783114616866) (lf 5302214727) (lf 141304358772929) (lf 10994736874783114616866)) (node (lf 1080969475564863656) (lf 1794139) (lf 3522875) (lf 1080969475564863656))) (node (node (lf 963870386419851410) (lf 69823216705567) (lf 9445746397715736690848) (lf 105564391079976)) (node (lf 123705863954585) (lf 117661570228418) (lf 1144045712696787118) (lf 123705863954585)) (node (lf 11611234469) (lf 1712209) (lf 3482023) (lf 11611234469)) (node (lf 11437260579666835947542) (lf 6510321741) (lf 3375445) (lf 11437260579666835947542)))) (node (node (node (lf 145140367032329) (lf 106115288719529) (lf 53332690001951) (lf 3424613)) (node (lf 837756402579759250) (lf 7084410014100092207262) (lf 61030076801099) (lf 117660227125306)) (node (lf 95119098552483) (lf 129207314800843) (lf 1908953) (lf 95119098552483)) (node (lf 11879702695) (lf 679955) (lf 3490073) (lf 11879702695))) (node (node (lf 1812111379) (lf 105015911211163) (lf 140202833862863) (lf 3187075)) (node (lf 14832378013) (lf 4765294659) (lf 925805) (lf 131954818023496)) (node (lf 101716168319113) (lf 14027432133) (lf 1720444884026638398) (lf 101716168319113)) (node (lf 11216124826914795126824) (lf 122060287959238) (lf 3391797) (lf 11216124826914795126824))) (node (node (lf 10256632915856673923090) (lf 499741) (lf 12986944728738600452128) (lf 100065759117336)) (node (lf 10671579287) (lf 13691822274) (lf 13503521126143666798638) (lf 1917034)) (node (lf 129205167038635) (lf 7449862223) (lf 141303419248833) (lf 129205167038635)) (node (lf 417811) (lf 122610379350171) (lf 3350935) (lf 417811))) (node (node (lf 101715094446217) (lf 106115691405495) (lf 811043) (lf 123156577386536)) (node (lf 864779649745649816) (lf 1477224663142137864) (lf 1657386792662171696) (lf 864779649745649816)) (node (lf 12685025453) (lf 62128917192781) (lf 3211529) (lf 12685025453)) (node (lf 104465954168998) (lf 6510321693) (lf 3490133) (lf 104465954168998)))) (node (node (node (lf 13423149193) (lf 12416639145) (lf 52232909938719) (lf 3285391)) (node (lf 6241361947) (lf 11806208975238779568176) (lf 131407546245291) (lf 131953878499386)) (node (lf 1368103) (lf 1053962173398212802) (lf 140753059381432) (lf 1368103)) (node (lf 12819226795) (lf 6241804309) (lf 3277083) (lf 12819226795))) (node (node (lf 10403111059) (lf 103366643761306) (lf 122610245099679) (lf 3416479)) (node (lf 2214846491) (lf 13624713411) (lf 892973) (lf 1753174)) (node (lf 6789194545579406164104) (lf 15906480325) (lf 140754603065534) (lf 6789194545579406164104)) (node (lf 132503030849705) (lf 15101272279) (lf 3522869) (lf 132503030849705))) (node (node (lf 100615985504407) (lf 105565801250972) (lf 141302345490593) (lf 117657945423896)) (node (lf 14966579351) (lf 1468216364308684866) (lf 140203907735759) (lf 139653681234026)) (node (lf 129205167022243) (lf 16040730831) (lf 3195139) (lf 129205167022243)) (node (lf 1387141674337452068) (lf 122060556427418) (lf 3547567) (lf 1387141674337452068))) (node (node (lf 7969822190145161576584) (lf 106115691372719) (lf 7315677221) (lf 139649252048936)) (node (lf 6644080675) (lf 128107668906183) (lf 9445818464107210014928) (lf 6644080675)) (node (lf 15906349229) (lf 123709085573321) (lf 3244301) (lf 15906349229)) (node (lf 104465886920854) (lf 123709890977949) (lf 3490135) (lf 104465886920854)))) (node (node (node (lf 1679517) (lf 12953526425) (lf 105784551419033653416149022) (lf 3482023)) (node (lf 4093878293) (lf 106115691389089) (lf 130857723322538) (lf 119859653066816)) (node (lf 100617059360931) (lf 5436448837) (lf 208914457788476) (lf 100617059360931)) (node (lf 16040583343) (lf 186922480205844) (lf 3424553) (lf 16040583343))) (node (node (lf 1677893651) (lf 4362575931) (lf 140202699579551) (lf 3539325)) (node (lf 2080595991) (lf 5167947843) (lf 131957302050988) (lf 123159932829786)) (node (lf 8560118009301034123400) (lf 5436465227) (lf 17249067249) (lf 8560118009301034123400)) (node (lf 864788446912544936) (lf 15101272265) (lf 3178809) (lf 864788446912544936))) (node (node (lf 118209782145171) (lf 69823350956087) (lf 9445746397716005191888) (lf 131951596797976)) (node (lf 35736342732825) (lf 118211393151171) (lf 1144046262788374734) (lf 35736342732825)) (node (lf 7315234859) (lf 14966972615) (lf 3326211) (lf 7315234859)) (node (lf 1387141674337337364) (lf 6510321755) (lf 3195211) (lf 1387141674337337364))) (node (node (lf 50031738740763) (lf 140200686117023) (lf 195719646969892) (lf 119858981978166)) (node (lf 11476983971) (lf 8560262138234951729288) (lf 9445818463007429755056) (lf 11476983971)) (node (lf 4228259887) (lf 132506252353737) (lf 3211535) (lf 4228259887)) (node (lf 3825655833) (lf 123160135041180) (lf 3318163) (lf 3825655833))))))
set_option maxRecDepth 524288 in
private def p1643423 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x11b43fd47fd8b3203923fdc46f0dc117fe11e85fe8ff31fe43fd86bf082a1ad23fdc407081a1aca3fcc6cd0d7a100c362435586aa0d7c18047f782ae12fa1b4c36f06d215fa3fac6cd07c21b123f9c199033a04023f8c7dd0939190e03183b287df0fbc32147c984ba098c33d43ef8a5a18bc1f746d58f5a12b423d46438d161c2c33c463788d611ea318c4af095a1b52317c2630a5918b601384e48c57009c221462981ae0192313c05f03e118960e0817102ca127a311c245095e182c30bc7330a35044624e8167098503f607e81108c17042c38445ff8396081408581d68bf7096c10082968b9f0c4415d4167893a05ac252411182ce0442000c5cf000100962ff80248b3b17fc2ce45778c2e15da2afc6170abd157630b855c8bc3185c2f0455b8c56156a2b8c62b0ae1177e31885de8b9318bc2e445a38c5e168a2c1c62d0b0517e631b86228bef18dc2fd45c38c6e170a2ebc6430bf1171e2eb85c68b0b182c2fb45078c52141a2c1c6250a0d15e63138506804b161401245778b06009200dc5770035157e2bc801a8003157c000455d8aba00022adc55b0001029611080a484f308843e44211842209e23e6c1670f991fbe1db83ae8fdb038c10382988fd702d41ff87e98042095a3f3c36306aa13f230fc1ff0ded185630f86148fcb004403c47e383ae16c631685b08fc3028c15347df81a608ca3eec4b90976008a2bec57d004906260c5818903c909a613487db882614b22bdc01b0bfe15ea3ecc50108f51f5e255851a88bb117427f47d589f20ccc27e47d3819a0aaa3e8c6350be5155e2ab80008aeb006c2ba85aa8f9f055411840a5890e0f1428b4035806a029402347cd81fa044a3e5c0ff04611f2600883c500ed1f1e1f085188f8b07a4081811702711f0e3a1851a8f83121c1dd85168f7f055c11847bd85b60eca3ddc0c7014603c23dcc4870a2d1bc6277851b0c6a186a25fc2390462029c37844bd897a008425f43ef84ba19ea04dc6390c0a0fbc28e809b089904c6134841d0a5904be098812f0605102e205845106820e9a13cc27900ae07c234ac695047e1a921c0c3330701188e31185068f6f0bac22547b589b20a1c29b47b3836e136427e478187161e023d8c1cb039219e23d7c28d087e14e23d6c46b0d9d15f6317857c8f57072c0eb47a980960eaa3d3c6390a411e9625782c70a321cc41cd45eb8c5a17aa3d1c5650a31183e316860e8b1b18b42c647a183921d640fd87a08bb718b42ed47a18c7216ec0f3479f8c8e14aa2eac005006e17523cec4c5093d187630f861c8e230dc417645ef8bde1c440ec477589521dd2300c6010a5116062c080248c13182c304479b895614623ccc2450a391e5e07f815a8f2b1474085863f0b6e075a3c9c7430a391e4628c878f8e8614a23c6c44d0a3a1e2e31a86028f1307240eb478789ca1272310c371089516ee31685ba8adb15b431085068f0b01341d445f18bce01342b685f107511dee3bd81d88f0706ac2774781858e0e6a3bfc38907351df6201844a8ef7172c2d64779898e14a23bbc38907391dd6235847c8bab0c541ed456b8ad617522b2c6390aca183c23e4773881a14a23b8c38907d20e7439885208edf1bd436dc6db0c1d1db61b884f08ed701343b4c25b03cd1d9e1f485188deb12b428d45578c62155a2acc55905861bd22bfc57f00491d960e481e68ec712b4371471f80861c7a2b9c57300351d8620084648ebf0e243aec0430739155612c82308aa715542a9475b895a146236ec6dd0bd51d66125851c8c33010c0ec44cf88f61b743074329804a133c2c285ff0c310ade15b8329059d1d5e29a853904fe1c123aac335059d1d4e104800b00d51d4606480d505511d3e13d85388e9b03b403b474b8782119a3a4c4ff032613da3a3c11b03e5177630f85dc8e8b14643a1c6410c651d0626887008e7f18e428c4725881a1c2e12f852c8c031c2c1d345f58c5a17d22e5c6430be1161e012826b0b06185c2e5434386861c922b0c601004a15842c3473d848a08a2394c7290745112622482ee8e7712bc28c4739856a0b8239bc08d0471167e316859e8e6b1474399c6db0b611cc636d85ea8e5f09bc0f8472d881a14b2395c19b00591ca62f584530aca18122b4c5ef0a3a15a431e47278b5e1742392c3450a5116be31b85ae8e4710841d8460d8c6e18322c7c60b0b1d1c8621585388b2318bc2c8434f8a5a0d3c29545938c62164a1a6c3a7069a14a238fc389073d168611f851c8acf159c2d0471d88660c3c1ed46358c6e18d238dc40107611c6610b81f28b6f15ac2db47178ad217ba308c39f0c22187c2f6471583b61c4e2f787118c1616d22f4c6370bd1190632186408e1f10d41da470d844e17062b685c08e1717d431686468b4b165c30b85a48e13072c12281d68e0f0b1c23f470586c21c0a249c46b095a124a309c46b095a1b8c24986330c86184a381c19f00591c0629f85348dff0cb41ec46fd851210fc29e46fb811a0f5a37cc5670c211bde02681e68de71bcc2f845638ac616bc0ec46f58aae0002379c56d0bcd1b9e000810d0dcd1bc624f84a502ee0cb401146ef833604022bfc57f0ddb006c2bac5590ae9154e2a980008dd70c4425146e980021b9e00d85530c5e15ca372c4af0dc7092c28d46e1800200942ab86310afd1b7e2bf80248dbb146436dc5650c71) (q (ReplayFast.packedGroup 6 0x4ac3cc851b02c606c41f983f10ae915c631985d7079115862e3863e89971c5c28344b3840e1862179c54d01da087c23184670a2e0cc417983530705107e2b0841e8963042c3ba44918e260e7a246c6f90af1104e1328411899614aa121c1cb048620ca1c7c2c909620faa1c6c4b30a350ac61f4873a848f1e2c28c41b18362058c123851a80ff01fc369401b8ae2006a106c6450c6a02120a2c0f9041901fe03f86c6818b042c41c882c81270914042c4af0a3501fe338807f01261244122848d082610441f487990c660066320852b039618cc2e08227030a08a431c85b1004a15dc36f85a70b2e00641c7838d010a04144194093848a072c133826504ba03143e483e90f3218e4319863d0bd616c432086090212194c40e8093102e15f4200840d106d04261048618818b152c08485cd07d2098c2008407081a19640e582450f3218e42d886330b8217ac208826504ce024c2c08593102e01040228085045603140a2838d0ab6160c158839a818b1e641338045082209942bb859b0c7a182412e80c48cb31a1c32f88310d7509b639981d8821317342cc863d0c1218cc32086390b620974132826704da04241f4857c84db166431e86090c6619040e582450c7216c41f4883504ba0994133826d0bc3039422645cd848a072c10485990c7216762d886188b330fa43cc439387260e9a0d3c1a7096613ba2cac7990f16112a07bc20701ed123e1c483a684830974296410983960904084447388e60f4a1f1c3e300fa0f2a239c0d307b1039607285770b35114e08f81ee86d30c94376433f85720d6417040f783961c9a062c36908a502fe123851b02be089a049c26704ca1b7a040c23f01c60a6203fc0c5012619dc3fa87990c7a182431985d70c7217ac36286cd039620bc1c581fd040a08242c186890cc203dc1e483cb00fa020403f82b3089a112c072833f0b32167423985528127031411280bf091e19bc33683e109221e6412c826704ca097431c86330c7a199c2f586410c12101c0fc838b0eba024a247c0bf018a07f4104848f0b9a1afc340865b01ee14b41f285948b9b124433f865901ee12361f4848c8b2b1d0c3cc448f817e08240fe80c50396099c132848f0d7e1a0432d80f707ca0e2c3cc86390c66160c2eb864107920f2c294834901021fea247c0bf041208140fe81f9018a09941338259044a0fa43cc86390c6618f42eb86410c1216542038529080e17ac13381cb0716160c1e483cb0692123c159807d0b3b0e6c226844b063e17822cac67f0d3e196404980f7880220c43fc40bf818a072c12285950cde19b41f0840709221e6413382650c7218cc2d885d70c821eac0ec8529071601042c183c901ee02fa2cac0c5105e1afc1f283448afb2074226857d01321ff2248c3e1080e12363cc840b8e8614b205fc34905661b82018c0bf006202121f6c1cb0e190e5624586d4821304240ee426d882220741a183ed100a1142106c48d028d03d61ca8031075103161e381cb048a03d4366867707d21e6431c86330c7a17ac2fa85c10c1220bc0fe820504121a24354866110521af41c4877f0eee16fc2c182b1008a0314114822701f2156c2ca8085081e02dc22640c5841a031405d844c841b1ddc022877f056216fc1c481cb041a060c11580850b2a11bc2ad420d84da17342ce802501ca102a07ac20d01ea1b1a00cc1cb0c7218cc2d885830b8208a411380f90922051c00c8109010a20e602081dc8e1b203c0af870d0b5920de418869c81eb0fa43cc86330c8214b420884130a5609140e585c1044e061411486390b6217ac1e385bf0aee1b7c2cb8085008a07741ce80f5071920d60858833808a0772418c3bd1025205e0ee839d020a0e322dfc38f00820e72106c20d0d8d0e66004811f00590d362418516857f106c1a6420d84ba09941318267048a0fa43cc86390c6618f42f585b10c8218241cc82bf039620742be86df0b7e0834021875d03ba041c1c642bf84ca099c0e587ab102e07640208641020e043415f439987d21e6431e86090c66190431c85b10c1e099413381cb048a207436f810b03ba010441683990b0520be1f483458f3218e412ac5b10c15024e22685290896036c1a282a7055615f40b7859904aa024c07242bf857e2076208881c857f15f436f8573057e155a416c46f08da155a3a9c40d10310f9e1f3875d071b0e341c78556889316d42c787170b66177437c804300160b1c40f84490ea520ae07f81588e3716e432281e70a5a012c38d4829843e0ef4108805b076207c4219827700591c9e11e8726904f0e2435e48258d52096c3444823858e0e7a410c07b07ad207e163839b0a021c1a15fc38d057e0e6a40ec343089511c6238814689030b1c24045a5810a16940a3481b843e084c32743a3858e0e8a1b7c36f089d1fb61dd830288e30e3423885828e4f010c3f6872703b120661c483a8902f072c121804503b1205600582ee87d7042c24043e787d60f9c376480f8396203a1ccc501073211fa38ac0430e2a1d721b5c3e706d5204e02d83b088a70394229436b86d6112a408c05b03e1203e120810903ad203632285289017099c132857e901302043744807839617e2401c46f10052006237846d07361ddc163804110012016072855f0b35178607283070bc2166a401c34710030b5c00085d88fff0f9c164839a8ff7) (ReplayFast.packedGroup 6 0x4740f744bf82aa12fa41fc217047203fc090483d8286129241dc28b106920e621e883789b614d241ac4dd0a6d16f60cf84e28b1f10f4034c2dd075d01360e48389009a010c0ff86f70b7216f42f4858f0b0a0e741ee806885ab0b5437b483385fe0c0419782ce885715042158720905f129c24e863090570ef432e442b876e10ac1d88535075e20a606a870490470a34145802c903700440a04817833a00b2400c061076115f62be83b100c20164340867b0c02193a2bec67d0d6a1a740f880570c02195a270c38910010936125824c8893082422440198a4a006226fc1c90af90fee26f802b09c10fe61fc801f07f50936127824c8213072c084457d83fe15f2300c2070c01200e159880283eb083c0fa414582be051240ac1951055041601b81048c2300dc308480f8c7214722b7c05f0add1e260fd8788900b0a140f745b3848a16ca3fec04303fe07622cdc23f0b351fee122851a8ff30e243d247f5849609941f647d9823607ba0d7c003008d05fe14c829d02fe06ba2a2c4d10a8a1db613a85368c3f0fa425787d90735181e16383e9099d167e0e4861e841708ec3c9852a83570c04096c2b5059d002e005820b01c606ac1b884510c0a181c2cf85db0c3a04b440a84790ed90d0e293834306010986130852c8a0b081c28242c587e614720d4c3f1058a0e6a0d2c1a503511f6e18287da857f172c32082be8fb7129c24e47ab8eb21b8639886e08f3f08fc28d471386220f4a379c08d046d1bbe256847c899f12bc26745c987ca146212ac371058e13b412a847a8b0301e403b803300cd15de1808343060515be38981f28ab7055c2514495892a05d437784be882305fc20843938ebe206a135c339016a008a0e9c5f7079200c42968349018200bc04a818b0aee160436f85970ab620b404181d30bf1079e30785b103ce11fa126c245049a09ac2e48572855f10fc0edc27f0a710606295834f0176060436f41a9835215fa035c2af0725003e02180e303b6092403583e70ade003a1d4c0ab05510b26125852282570b24161812a86970eac1a583a880d30ea4379806883b7041c0e681da8e271c4c0f84491808612423c5c4850a2d1846067806489230b1c30884908493092408681de8ef70dfc29347758086077a337c121033a19ba248c10b0922140c383450587d21804282875c8ec30e4420183a88e670fa43bf4727861e134c24e472587a60d8c24e40bd89b610e429e40bb817602f4296471383360482378c1ab04961bc22e8c6350ba11c36025872e8e13151437cc27b0a6d1bce06d87608dcf0f9428e46e187160f941ce46d58c821c920b0c24903ae058414b46c582ba1ba200dc1550471003600d800c8cdf065424f46598b761e7a30dc19f052507960aa8287047104a6125825f039207ec323864b0b6216ec2b581d703ca04a430b461987ca105420587588c2f092c14b460d84ae08ca305c1c903f61806125804307d218022f7c0430bde1d7a300c1d90b6218e43ac45f187161d7c20a85f08893010c22445fb876e0ec21a6c54b06990e36126838c8b9b101c29683cb04b201ec11940978786025a2e3c5830f4d04261c581088837129c29142678116099c1ed432181160f5a133c49b0471042602181088143099c3ed409f863e0c843bf4099813e0a6404e80990eed027e050809f0eed009620d80248b6f109429c41f5823a09dc0fa44758c6a14642f485f908ea0e6a224c10b0892076a248c10b058e1c1c0ed8501092116d6236846f0dd116ce30b81d88b3706ac2fd457d8712010c3bd87848af309d42a185388aeb011416482c30dd1159e2b686328ac70e243c286f30eb9157e00f801d0981149e2418302891b0e2c238c3df0eb90fb631c851a871f0e2402185ef073d0dce1bf830086870ad417342f386fe11a216ac5630b7105a61198169047109961258205021607a2131c78304ab183430d420d88d6123425841e98c1e16c423e81e78a06075a0e0c0cd01dd06c6246847a834f0f5c0c3c3db016a0cac011418588de07342c1412b820e1b9a08bc46f039a17e2084c24507ca0764389839c820b033c03140c583ce061c0f4403d807a073c0ec409781da01e2049c04302120e242da8717104500c61c583ca80330064338402589920b54300401980fe00c400c8025048a072c08584af0a3618e4319860f0b621704320847d0452104c1a780c3018a1b7a012c0310a4e006422380930c7218ec319860f0b621874320810b095e090c1c781a709da0fac3768343058e17941b940198062045c00c83c30cbe0824012401988020914012820504121a9c32f854d01da118c17983dd075e1e6435d8633083a106c20a8018804b09140e580970c7218cc2d885c10c821c240ec880f044e08a4295834f020a010406181850b0200942ad85a708e1025e12281cb0f32146c1f883f307da1bb430585ad0b82190411382290a560d3c06181850dbd00c61228031012e083429640978062024c31986410a5213240e582450c7216c4307826504ce1b7c08584af018a11f2018c2450396045c29686470c8a17d431a85c30f32146c05f8229012e0c942af859704aa081410481fd0d4e197c34383e50d8600c441488190d75045e12c826304ca097434386a7042615340f781170256082432f80ed05560a9c0c7816f038104ae08582450c1616cc2db85670c7e))) (q (q (ReplayFast.packedGroup 6 0x402431c8630d0d22f6351825f0d051f5e12587d68edf055c11c43958ede0e5245dc02d023e220a45cc08b084e0f52441c883005922de24e88a309c918ae015862a8f0f0064349472591461c943c3474d8ce217fc35146cb87d21b2a2dbc5410b6d16863a685a0916b14743f0c2450fc122ce12086a2916313d415548af806e0022456c07f0d212096412869891570fa434848a98d2609743514725861e1c92449c1b302f1054e0a981008f0b0c3c21183d28457127c40b889283071adc3c2865c828f08ac1148183028d1f86125868a814f029c3f043a981620ea2453c3890f0900ce0198008914b0fa436348a3893a0664251462f8d2618bc341414b8296002408c8100821f043c0804215805a019608e81ef03ee085403248a1836a0a923adc389036119e6345825f0cf10e661cc81ee8d2b14743ad8694898f1b4426386ce8253192430481290c421a6a44fc42306c9227625586a69137053c2514899886a22643828534913310d41d7489790fa053c44ac49f09460c3c27243cd879a12741b184e48ac309142b042a187ee008a14fc29f0542119a449c1010011168e2a385a28ac31e642b0822682531a1c33a81290d4d224624184e4911f067c24e488d876a0ebc1de810491170ec444583ae8daf1b5c25586d89117017c444c2df0011019601b806488d71b5c35886d90d9a11ac3034887821e05e2442c19b110705440804881850e21fe144802c90fb067c0cb849e8e7b01fc34940ab83961cf203ac07500ee02ac023468f8d2e1a9c36580f70cbd19ce1c4868e88ff1eb423f8395021619ca43dc6c7081a1ada35ac3e90d6921e6371851907d21a823f8c02306161fc243bc0d5019e08e243ac19b0525019e067803700cd21ce1f286c09013153c2d1474b84ee0aaa271c0270052138a070c37f0e95017602e83b4801b0384071800c80fb01f440448718086193a131c4b10952098a437c5610451185e1258298861309bc119417189fa13dc0b881be83870c241b2832f057505b609f813d02da070a1b4c2850a79021e213808683031ed429b84d70059058e1eb83d301120c2c011409d8496174c31c86470c2e0a64371875902c6060404e836890db086410b8012838311a40e0845e82a7054c01644f389e6118a435c25304a2008a316c0290c59134e26984d5005921a61188233029e022401146ef88d61bba433c173022500f6103803c90cb14dc40b81f690c71b6412f86a68707118c2338331070521861f4875a90bf0d741ed870f07a61f7e054808e8f1703643ef4159832e05621acc21d0a961e2a189c35905720c4a043c30b00460fdc04383d6811f033c047485d81aa03441da833f07b5216e044823690b310a403445a381da119a2b9c5a30ae5215e26b853490ab035401c424789fa13e41b384a7048e112a1a1c34310a704cc00947e584421f92428c213109f035c06c81f082cb05940df484d88aa03ac3ee84fa90870eec19f482f8f1e1d6a414c3bb05991f16188830b01120234011849500111da63cf874d8e86090239fc6410bae14b429483c903160d241944711843e1d322d9c48306fe0efc1a6845f043e0874009858f8a4e15f618082b50ea9126e24183bf05f50fe61958314870f07ec3b4433b87120cb62b3851885eb07ec1028662859b0ebc1d882f10a120b3415b832710860d6419f82b906060bd429e80d50e56208c016819703220cb402a80110012040408a802102ea0fe418a432d875e0ae41ac83b105e21434284833b00260414001813907ae044c1958317803a0ffa17ac3af07620bc416682b70a120c9c421833f06060ae41ac850d0a86012c1d2853105ea009c0308059019e138c00983d70616126c1ee83ff047200740e1832d070e1ec42be87990c720c5c25786a6870f12bc34b432d8e7e1ec42be83170ca61a2c0ff80430b650c5e2dd85b1049607ec3e2878885eb00b426e8199062a007c010832b04ae0f5c118808f806e023a178c539105214d2166c739075e150c28682f50c720c5c166882f06c20bc218bc73905ea18e41d8804b075e0e941ac82b9062e0c4c00f8021065a095c1fc853109361374118802d00c201641c343f98a7a127c06a819700590bd628c84af0eb21a9a178c3b10c620bd4016805905e10b3642187390a1a150c16985190c72176c16684bd05ea0fe4016858f0d8e1b443568497858e1c421fcc3b100960e9406a806100b2033c29e849704720e1e2d885eb0e721ec42be83870ca61a7c1c5875c870f092c3d081fb04b60764021865085eb137429e82ed832e1292166c2cd0a86210c39c85190c72142416982ed05ba0b6c1c282cf0606150c39c82ed0b620bc440980110d461a0c338824b02161e22178c5eb0a86211a166c8430e720fe41d88543059a0e1c17882f500b2213217ac01f0a861ce41d8850d01e60bd4426c519109718e4424c5eb108f1b1c35185050cb921161c586c08e730fa41f286be867700b4004873900c50bd602a804700f10bc617882f506751ce64118452870f0e1c39c833a859b163c1a982df059a0cea421c3b10a860f6c1e980cf006e02a41ee87eb011e211416e82db108600b2422c54305a60bb636884af0d8e1a8c35682c906e20b1c31c85db05d9210e004828702a208c2193c32707b60f4c054833107fd0c9e1a8832707090ade15b83db07a602a419a83fe9083) (ReplayFast.packedGroup 6 0x16c432e86ad064e1d320eec3bb10ba00b20bec0810e02136426287410f5a14fc4738539005a034406a827f051a0f6c1eb87b1060a0cac0be82b90e1e1a5431c863b0b0618541c484930d7102063638081114a1b4425789230c7217ac2fa86330c8218f43048693039618dc12285b10da61cf40508413072a1974021881d03ba1b7c086810707cd18de36986b710f60e2419d83a7103a13822cec6070a021e921cac1a9077a1694193c3c500220adc193830286a3081c2ce408f858e0e52040c6c70102023c34986d3114a1a8c45488b50396180431a865d10620ef4341824783f61c6a047c081114a18da040c6770d8e020404781a90a961a4c36988a50e7a1adc43d81cb071206f423a82470c8a13143b9408f8352152c28b83bb07ae0f4c381833f076a0184047801f003a029c13b802d061e0d741a884c109ed0206040854b07ba1b4c35188a90c6e22d431c85eb0a16211c1d8883100961e8434145d183961802040c5d107ba06a4394851703f21cf411080808e530f7434986d30d8e1a8c454863701ee20aa358c7310a0917460d485d10cef087439e45d18c4606f439e40818d261b4c36386a31152197445a85d1010118de34986d310f6168435146238c4618dc1ff46238672188a31bc0b5015e0ab2311c33109fd187e35886770892198217bc6b10d521b3433082c706e2010c0718728841b132c1cd41a98d2609140e581a90c6e187c2db85410a6a083424386ad05ee0b1c35b862309b60e5436746238a8214d40cf802d051a076c06586830d460e0c0fd83c3071e1972106c1a90c3e16dc2a08535033e131431b86d1095e1a4c0e58671124e1bc435b86a30712076c016820d09b61b3a30fc1a90d2618dc36888a50f3218e42d8861f090e1ab417b85b50d6d187e338874d0c4624b40fe86828b6b22943fc41a98c3e1b4c34986370da212bc3fd86390c1e17ac00c84870d5a1c8c16384810d6e11ec08683890ff206a41cf83f3008216d230fc6930c6e1b4445287990c72183c2f586c700fe121c35682c70c3d24be0fe82090c9d06c616381b08e070f5c1e9833f111916f62a682a48a2b0ce4261434587ba1e1c34c83450ced0bde2d285150a7216f429a82f710721c0a496c5430e9d18de31b87410d261214241892d0e4601fa496c693048a072c24186ad058e1b4c24286710d6e01fc488865d10be23e633886930d4622a43a6820511f12446104838e91631dfc39888b490bf217c437c5490906121400b821f01da0f0c03b84670b020354458485f8426120c242801701da0f0c03b807909e6014c1fb80468fbf03ec00445a58b4a0ec231bc7df09061b1c36786ad095a0b1c43086db0c6d11fe163847e8fbf120c39186b70eb71eb43ad4723876e1c8c2d2c3af067e16923adc6930d9e1ab42568389058e072c0d845d58f5a1a4c2ea86ce8b7b14d42de85388bab1adc3568683095a0b1c0e8875a8a77138c29d45bd8baa16f22d2c3d30fbe0f6a2a3c04512210cee1f4833a8533074411f879f04b621ba0bec35d062902de14b829902fa02dc2d2436186c20d7415d800883b7151c0ed40878542021c1e945d586c2217a01bc0370baa0f6c19583d69257067c13f802c924f249c29c4929861e0442493c19f05ee1c1442f802c924b032c06a807692471b44452873a92430a240c3800892371a8c3498683047e246a1e7c3cf02d1247e3ee8726923b136429b4181850a060248dc1d10451246626c88db851614da17bc43501aa034417b83da8d2b1a5445586c9095a1e7c43086a085ef0bdc46d4917850e1fdc0044915886a14d229dc27f087614ea489c05500112446020812a921f053c379452f8c8e14ba406c8071019243632088ec9217189c3ec8008921305cc3e749078c360442482c3f506f6117a481c85b011221360cb8232883f06e426a884c855321ac13882a88187030c20f49018616156a42ac18710aa00b247fc3110e4e237446a48f781120f6a2f2c5e511ed23f604681870e3a08e421b8155005923ee2ad87bf061621aa47cc5b1013923de36f837501ba113a45fc311117d0b164358868849f093c16240c7818e028e05180ee8ddf042c377405f80be0b6c00448f586fa008a479c3710d6123c621383d68b3b167404e489580a6002207fc66f01fe047c44a42f7876a0bdc1d8479d894e171432382270a56050c3ce40ff81fe19ba477c2450396089a476c8bd0a5923ae263852a82d709440b5823091d3191431a86e30d451f463e8875891cf10e442b48e585060a0401648e384720684045802c916f0c4415d849d06c222da470c55b02ae0404187849f033a13923a2c7450a5522fe16d82ba830f023437d8169030e08ca3e5c16911c1118612887cb117d0a8e22f82a308c123860d3823291bf0a840b147cf90fa1f3a150c3f505410ee61dc880891bb21f446c48db867e0ed246cc4d5097d235e186802c862f008418b414d82e6095a0a4c3db011a05340a4800905be2356016808b07b5234e3e48824913b147428c88d104962272468c7590d49233e19a82d0919b099431c48cb886610dc01648c98846109c0164893832a07ba364c3e90d910636118818d054913ce279846090c70944449470b8a5a1c2c3bc88629127052444948c787d21e42462c14904611c2e352870b0d091ed629f87b49187156c1e8876e9183131c29448bf829a)) (q (ReplayFast.packedGroup 6 0x2cc248815b87e20c54003815a87e30c440ab8008875302141c6c7b50a7e0c964738325087600b2192c53f0f6a09e643f8538849f0f0c2c041f5828204f40c78124817f0a2c2924085804a09e41278693084a108c2138401017e1adc01686d3048a0c943688019010a18e431985f50c822064317804b03e90c9601686b70a9a100402981b90cba137c341821304ee1eb420f82aa828b08743dc40bf8a0610942118427080200b436986a302f622a42d087690a5a0fc41f986450c6a170c05f88ef0af6169c0a2424f804a09e42128423084e100435b86930da60e24403864511661adc1c486930396141c38b824f00a60ea432e86ad058e1c7a127c693048a1b4c0e5856d0c66201c32286d10ff6203428e824f071a14b419284c910150bce1df82f28753014c24183bf06fe0d641a0c0130aed014e2a6823f01da087c1e1856f090a005c2c0807900ee014c0168047037209dc1d4417d843a05f41ac42eb8a92120c1bf8748853306dc24d4279804a159c35b86c70d26140420088a50682138439e82990b2a1e6413c86390d5a17ac2fa873305d60e9a270c4390876150c2c7802c8683229436386930a021a8c3ac86390b2a17ac2fa83a7068213822cdc54b043a06f43f3844301b21f4a2c7c27d0a6e13743d6438189fa0e0427c45678d6e1a4c2b386c68aff1b743af457d84fa20d22b7c21f078a0d322b3c389070d158613e85258a7e24721cbc61103e109e61e28011090e0d5422180d7019a09e20b0c39703b100360b0800c89cf081c327449b890a13e20e9c38b03a50d46125835084b7072412d4499800615ba007c207001d05f62a7817c892b14943854491811a2152232c1cb0ac11176437823e831b09c40c64065804e019222cc4990f89115e2a585b2859b10ac166444782ae125220fc457083d10762158828881f0f7c3be43d589ba245a0edc43103b50f1e1bf849a873f08944694395852a02aa0e8c42103a109ae0bb826a870f072c1f485670f31086e10d881a86cf103c06e844c84bb097434b42558d8e1b4436782550d590d3e1d888430769060e0c1868280bf0eec1d8805f075d0976353825d0d1d0bde17b86d8868b198407b86a884ab12a412a43438086195a17dc5350a72239c26c81dc85ab1aa434c86cd0ba2198214fc817027d0a66452865d0f321cc43af425b808607fc16a41a9878a1f92070c5b90b3d03261e180c88147119405183d48193088428b40c384ba0d9a040c54906fe032428b403f8a920efc28b80e10685009604081a9007e00941db83b103a2030c2a6823f0a2e07e4109821d020a0d141eb40c381861a4a0e8c3b707621fbc2a082f08187009404083b70762012c1d2803f088e06a41e386d10d4612bc3cf86390c6616c42dd86410b8207442a086d31152030c41883670cb9030e36988a90da223b448d8413069e030a0e8c6a3076e0bec34187b1070d009634981a90102009411f803f0da21adc0e8865d095e1ab416382450e3e1cc428d423f8a9a0f0c10f851683a315340d483bf03a2145c369821d0f0d07462a683bf0a2e16dc0ed827d053e05761bb802c804b1a4c01f80810352074436886a30d6e1ab4257823f07120b1c3fc879f07e60fc431c86330c1e17ac2d886410b82120423d839f0a0611b4237825b0d060a642a086d3004a22a42098769044e10740ae857e85330bec1e1871f0cb9096e3cf86330b8208fc12d8299044e00bc36241d1807e02040d483bf03a21b4435184af047e1e7c31c86330b62170422c82fb0a821b4c3a681cb11520044114839510411166257879f0c7e15ac1df86830532166c03d86710442004428b83d7072b11642be830283a302041df803f03521b4435186b70cba12bc11f851b0c7216c42dd81d10d060bec2a086d311520d9e11f81cb06a10bee28b82170e9907460e882030ed502de169836705f500fe0408549007e02dc2d9821d043e1c8c1c7c6b70ce219741ca86ac816f00fc0408549035202dc1db83b10e460dfc064c0e108ce117c05780c901dd02de040803f03520e3c10b821908ba19cc332865101261a341df80b70685117601f838f10da086410b8081048a1adc338865d0712072c04989110d5a0af41df877a871f1a4c040803f03f206a435186830d6e08fc12d81d107120e3c22e86f70cba088407088f90da61d042ea445d847e16e42dd86350bf21eb43a086d30f3a146a1c7c6b703f20efc1e186ad0cba0b1c1c740e18a920dfc070845f00e2163a1a1c54906fe119c22f80af054203bc0148027068613fc27e84bb09cd00fe01f8692872b0e24049c209092100fe04081a90a92145c1db803f07860efc00a81cb048a05f4338865d0d6e024c356417d837a04fc0a080fb10ce044c156817508b900fe040803f0352152428b83c3048a072c05b86a30cba1b4c4548350816f15242db88e7104500fe1e380810352152428b83bf076e0f0c351865d0d061adc356823f04b6080c0e883890dee0b1c2dc85bb116217a431a85c30bf2174c1f9839f0dea246c05f822708de00fc05b40ab83f607fc32940818d2602041ca817d048a02ac319851d0a3612bc36540ab8a8614e412c85350b8202ac03d83db06ba24aa1cac17d01020e5441485a5077a124e34986c70d46174432e4395872a1b1a1f3c5670dc90e560be81a90d261b4435189230d6e18e40e586010b6a) (ReplayFast.packedGroup 6 0x86407b83b305f2145a005c001026e0ef408f800f004a10040054137823e005c00780250802000407b800a823f1544000800f004a10dc2198217049a00b40e3811d03e6016c00a81ef032e06440cf887d094a04dc0ba83d106cd03de02d8219093201d2079c07f0d15002e00586990d9a072c30f400b84ba01fc348868b0d1a1994005865080ab22a432e80f70d25003e0008055001e0eec0e3400f80aa000408f86310d8e003c18c80f2834304141ed83f907ad03ce07986d2801f01540e3811f0aa2000405281a10802003a0d0c3b100d200dc195411f80aa15441fd80010d8e071c126811f080205be3698631098e231a08fc3af0762017c16e806111ca00b40a8811f046205bc0d0424d842e1f020e3c7ad08d6131c12a412f8d4604bc367400f8da6049c24a86470bd616342d884c70f5a095417486c70d46003c32e416f82de071a09cc281108104be368867109521e0a079c4c7025e03cc351412f8d0a19ec34382630cc503ce12f83b1009603cc263865881e707ec3b24073875e0ec415c805d820a0f6a02ac0550d8e000402e83bb00e604bc00480f30da604e42008433086e0a9401684a7067504e603983b100d20cac02c802d0252107c1e9845907ad04a647087cf01ff05cc08a40f380020eec126841f079a0ec403483d307ae0184094405d80aa1b1c00080f302720174004851301fe10cc21b802d0676129c20f832511ca0e6207fc00102da238407f8115062e1c0a0b6c41f07ae0f4c045830f0253116401640ff82ae03fc2ad849f03de0c3c0cf84e480bb000409c80550d8e0fa447e808d0e3a0b8447286d300ba10040b688ed049604a202ec001011a1c74381805d05ed03ce02a86c7000204bc0798267094e107c1928393079b10cc21b88bb02ea04521c9c3af067e0f4a097c139000101562a8800100aa0eec05287c1042e04e4039800902ae0cac2198437005a046408781010676130c1998337025d0cee43e88c286570ec4034831500c501ce47e808d0e3a01cc046871d0df60c5417bc7eb083e1f3c016416d8f2623b202ac6c707d2000402a801502720cac19d85130a1e05b41c984a7083e1c0c20082a505ed0e4e0ab800311c2156c24f87df061e13940c9813e82db242c08d828102d90cee001800104ce107c19d8703086610dc17086428677055c10b890b02362394087843302c50cae00480f311fa023438e85130a1e23940fa87cd10ce1bca09cc3110272107c38983d9119602240aa84a5033e0ca6118825782ee095a079c00911fa023438e82e1075e01ce21b802d02aa21f4379817706cd01563638001077a0884039805501e6099c253841f064b1c0c18cc4010da60a963b38269921a18ca133c1570ab6127c187833f09ca067c46183ae81e7016c3a34073862204e420f871307b211cc465803501e601cc1d685cf066e0b4202ac055001106260c48830849b000409c824d02ae23842ad849f022a0c3c48484e4849b002402f88cb050223f20f1c83104320626408843311c903c639581f280ab015404683b30e3a0b82000c0010d6d02b615582a5015a03c205ec26d0a3902ee265875c8003000405e854b010a02ec2b083248177000404281890f5a1b1c36986cf114a12b428c833b0c7207242f5868301760e4c38640bb87121d4c05d85f30bd21ffa0c4c0bd09d2122c12686c70da622943418389039211d42dc85f30c0619143a9881d0ee609a439681e303120ca2126c001010a09bc10981ef058a007c01084b912021fc433784d3090a166c13340bd8002021405e824d0a8609d429c853b0a6e10e440b83ab0d8e18c43d6868303920cea126c0bd0f5a18c4363833b079a0fa428c832b0c7102f60008085049a09d405e424d8002021436986c7049a078413782130e5e0b140258319017509361f483890da21a0c0e484af08ea1d9c2f986030c8a18e42f5863681770fa420687530be617d431a86050c8e147422687730e5a02ec0c5824c879b0fa43bb85e70bd6190431c85190dae103446043ab842620121b3c4c30a2a1bfa09cc3110e4a22dc45183cd056d03660ca8138817b036405e834b00590796044823881b3036404681e48697022c3b780270876248416bc31111a9036626e815507aa013e18884a480031adc06c83890d8e1a8c45286d104961d643fc84af0ee218e431e8041008617ac2d885f5030a182439983670586151c000855d0f1217642c5804f07560d2c16b441f862e14521f9c1f1107e07da1d4c52d0a52096426287f681b31adc1d4841f01b21b4c1ad8401010a0fcc48f87270112129c1ec87eb04660964205c40b10f1107e35b80d9010a05ec1f9c7ad0d8e1a8c45286cf04961d64256863906761dc4195c60f03aa11f20bdc30f11ee247a0adc1c9065903661d4808502f6110c315878b01a6035c06c87eb047205a41ec8257003e02c401c815a82f70ea42748085062a0cac369802d02f60a041f887cb042a0fcc35a869d0d7219ac3ac84ad11990fce3d6838910f61b1c35188a50d9e19c43ac882f095a042c31c84cd0676183c2f58185039e207c20683e907121d6431c863d0bd618243ff87330ab21792195c085062a00b41f886b707120cac0e4868287e3237425d87dd02c61fac481432b8f5a15b43198879095a1b2446840f381e602b44814315804e022c1eb83db06561fac18b83ff046e)))) (q (q (ReplayFast.packedGroup 6 0x7243fe40bd8df60f4c3c28163011e00b422387cf02e62382056c3110e260a84135889a811f0024188871307ea0b4408885cf06c20b92039c4c700bb23a4295404f912e053c1358236809307240fd80bc801f003c04581870ede0022007c02700520b5a005c08b050605a415088f0800300040058435004a15e400780490a7e0bec44c8538801f10d4166804f0a16245429c8287050a1c1400781dc809f00a437e82890696138a024c0290629003e1ae80f680170004005800f004a10cc21b80490776013c1ac873c809f100433b802d009e1b4c49187430c5d013e1dd80f104ee07c40f783ad023a063c009800d0a1202b2024c001001e009421b84330016012439e854b043a0d640de8485077a0e0400a829e809300040078025086e10cc200800b0cee00b40e3804904ee189c0f78399032a067402740498d8e0fa449186330c7a1904304862f089623cc36c4037837209dc0564033833a1292007c00b0002003c06c803300e60eec01b8401086610dc02e854b0ade120c009804905de00b40a88271037208c4435825101f61f52024c43708660014046802d106606841d6804880bb05bc3634037800201cc1dd803301b2003c005805d075e0ec42b7805905ba0b6c01b802d0c6200241388151046208ec28d86390c1e1b4433884b10d9d01fe16386ac80e700cc06c86c70d9e1ab443086db08fd018e367808f0d5900ce007800b000201fc1dd80f30ade04641d8806900e6041401987cb000609cc03140f3800201fc06c800b025210cc21b80f3005a09c40aa84bf058a205c010830b022a128c4418337117e0022094c3bb075e0ec416e82db0066055c43b802d04e204a425f816b01f704543f94033801200cc47e8271092101fe06c800f0016000407d807f023310cc21b802d04e22362079c4370866078c47e407f80021c0c18b80f300fe001c0ab817b022a0b84080888d0246069c0d0407f80fe12e447f800881f7002c000823d02d901fe000807f0e050366000800b043a003c0c48433086e09540a083bb090e0d341fd802d04e206d407d80d902a2046447140d985de02340b482390226036207dc011043604fc3e680fb04b9050610e81c706b206f424283bd002a04fc0a0872b005a065408c825d90ce08c212ac0010312002c11ec43708661004016825d04e212fc12a88c283130004005821d001e098c38181890479098e000800b043a003c1dd848700d20d341d88327020a1f2c13981e384e200b20c4c00100160874007870303c605b6005818902da055c2ad88fb093e0c3c13884e4809300e4129804884bb00b4138815511fa002418886eb094a095625384c50da622943c8423d838e078e2a581bd090a188a0c4c001056e003c0058703083e22dc00480f391fa023413982710e3a00b203fc3ff01120f6c1888008801f002c137800104261cbc030862703de20440078433075a00b440b8399031e065425f8231047221ac1e887bb05760aac165854b038d003e007800b04de084c00088110e5e018407981ef00fe1f2c3dd81c70a960a9c11d82a5026f18e408fc60f08fe1ab2079c3bb00be01a4229802c80ff0b14010830b02c60ce42ad866e801f000400582130e5e01841378627026e04e43ec802d00120c3416f83db07a602241ff8331066a0ce41b285cf07f6152c0de848509fd002e000800f004a100403f8437001603cc34a86330c82047a079c0f30c8a047e1f786d281e718d42e18879116a129c455839f11de050c269849e80ff00040078025086e10cc08f80f101e601fc45640f180b60864078411f8002003c01284370866100410b802d023a07bc08f81f300b6212c34a411f84b200b408f82d504c621f208fc05b01e303c4408407f80fe0bdc328400f801600040f1800f08021b4c13386c711da1d0c08f400f83c6000400783bb0016062415c86d28343213411b400f801600040f181a10d8e1b4c15c83bd001d06860d08401086610dc12e86d283c7002c00081e3047a00040d088cb037f0a0446c419389fe13dc0c981be801f003c17c83e904aa197217cc67b0d36194c33381c908910bde1f4825483130fc4034818882370eec10b8137023604e4034806100590bbe00480630f790ba61f482550c9d003e00786d2854b147428d84ad0d9103de44683da801f03dc0058001054a003c1de82b98f5a1a8c34181618392092c12f81fb0e3618d42d785f902c21472007c00f0d461a0c305865c854b00040d08267880210cc21b825d8d46229412e4263894e102a12ec7590c661904296802d04b223620d0c3f103410956358875881ef002c0008217027203dc09b81a1047b1b1c351865d0d9e1ac4430411b826e085c38c83b5069e07c408d83db05061cac0468888834305ec0c4c3150059047e1f4811e826f085c09c88ca823f146425688d081ef085c0c4405d875e0ec403982dd034101561d783b1067e0172007c6a10d02196c12f81c906a1003618082ff065e0e12005c00b001e1cf2005c00b001e0094200800d0f6203dc09b862f0c8e16c402a811e826f1a6441283450d99047e34886a10cb608f425940f78aa20292006c00f004a100400581270d8e0034369405580aa1a8a006c6a30f6218bc45486d10d061ab432386490c9607ec16383710b62176c304856b08a20bbc1b5800c8017003c0008551023e002c24983bb00b6) (q (ReplayFast.packedGroup 6 0x10840078069076200d4016801500a6096430d826b011e237c44b8111003a095c07b40538d06108405687ad0da605843514035811603543e5401580be046c03088e5117603f40f28230801f002c00084210fde0edc1c9833f07ba0fd41fb82a107b60524045800f00aa005403282b9019100561ed808b04ee241c056400f8002002c21087ef067e0f6c04583b707260a840a483f707ba20c4077800f0a920ae42338379005a00fc1408231047604dc28e400f8002002c21087ef067e0f6c04583b707260a840a483dd0762003c472870503da222c0b381010f5a18c408187a2801f10843f7833f07b6022c1db8393054205241ee8231015a08ec318851f0c72183c00786a308fe0994334400f842e00fc16f890a80170004005854d001e00542008423084e00d41df8683005a05cc15b8511031a08ec43583f508d203b4152403583c600d40be8053071d00d62a68683005a05bc35b865d09be08ec0b6838e802b002c000854d002a0efc22b8905004609cc138802d06ee117c23383dd054203b4151402390d61f2c0c380350462022c04483fb097a0aa200ac00b001e000400a8017004608f41c7405d84e600b201ac08f0589008e005800f00021a0c0948119004609cc07940158016003c000817d0d06072400a825904e6008c3d686d30d6e0e242c1805c8047046405e40158002002c0be821d001e1f2c044801510d6008c0dd85bc802b023c0a0400f8002153413782130e5e07bc00a88c9042609bc000854d00e6003c07683c1120a21ac1534015832a063c11c82ab01da1842007c21304de00042a687cb00e600d411f80ed0786217c09a8078801700040058549001e108c2138063002a0efc241837f0a2e15dc0c48087044601c417983cf0541021e2418189053e04ca00ac0630002003c200800b002a232436981c711b2237412c84a70fba077411d8902802b018c000800f084e108c200800b0a9212140328015005a06dc04380fb031221d430d837d02760a640ba84c081f706dc242819101f6157c14c408791b223740aa8259094e1f7412d821b10b5018e000800f0846002c2a48063077e120c1bf851710da15da031c001001e108c213803f001623240df8086807f013c016400f80160004007803f0d46092c03140fb836e064427c87d5034e1302064c6ad036a18e43ac86a2807f120c01f40878d5a06d431c86a30ec61b3a039c3970f95003e005800102f6237c0a784bb11ba127c26286d3005a022c00783d7046e09641ee820a80cb152424280c880170004043800a809f085c09c400b809e1eb400586830392019441386d907ce1aa2032c7ad0d6e0e242c188bd00bb191c475400b809e002c12c826a80170004005804f07f601cc3e5818700ba1b4c263863100ca0f7428c863b0c3a04ba032c4c707a60c1435186130d9d017610b821500ca1f641338008809f000402e808f015a013c141819f098605dc08880f788b20682056c08f0f96061c0448869015a095c0a688e10011023e01083f502c501d6008822100e90176000808f04b223943c2830f07ea0a840888897098a129c02e86d2811f000400580730f96022401a808f01ee1e1418783f5054221a412b889a81ef00b40aa84bf0462205c12a408f877e121c10b82150a2e07c43c2845b03521842039c00100e6021e2008423084e1b4c0168169010e18c40a84087850212fc0aa88170e6e07dc0f782190c5101ce04383fb0da618c435b807307121a8c12c825f0dc61f2c0c386830c72022c2fa811f042e023c0f882d30f51023e10b82150fb2002418681c305a20aea043c00101ee021c17182e501f61c4a043c10f011e021c027828305a20554261817502ee173c44286f30011023e0c3825d011e02f43df87f701f6205c127410f821e021c027828305a20554261817502ee173c379814a821f061c12e808f017a055c3fb82a101f6205c08740f78002002c05e83f70542053c07d88e501ee061c12b814d015a08aa07dc2a1029e0fdc1fa83dd01f60c3c07b825709450ae626987dd094109ae13586d284ef1b4c45e827685470a8c25388970c610ade2a683bf028a08fc1a0417386f6115443581731206008a154c7cd00461184431800904ce00b2152c6b709be1972151c6b70afe1972099c483026600b427e84ff0332157c19441898c360624149429f890604cc01684d509f9021e1fa830b1172186c1768292809f0a4c213808b0642013c043428390fa225c14982a1084e058a12dc6bd0d521a24330824b04b509de47586450c6a2272135c63100e5099e1bb82d911ae227a131c69d0cf6229c329425d884e003a12ac187005602b4004824f9106079607e81e5029908f622e842702d505f62a4848502fa032400a421b847607763e1852c838f1ab447681b50c8d06f63088238836b183c23f41b384961a8a0d8c1750225069e12b88c48323009c0158199102e08e4118813b011205320c4c19109f905ce0d982a882df153411f821f01da0f0c2c08135891204d4155416d843a22820b5c21f01da093a0b4c8ed0c8a18d435186e50da1054647488c082831a0c094c6b707121eb431886ad039206c208cc3dd07ea0a8443580f704e609c401680fb84b2225c49484a7098a1d1436940f78542243c3df808e81e71bec389800900020b1447d87bf0666129c11d82a3078619741f685b101b3) (ReplayFast.packedGroup 6 0x26604c8693039610ac03a806900fe067c01285410f5a02443f0856d0c6614841ee846308be032c0ae40998d2601a403f819f004a150408784d1051e032c3f0846307ba026405280ab101e072c2d881d901c3010c32e40998fc21b4401184af0f4d01fe2a0853880d3150407086930002026403f842b0a6e14d403a824504b210040a0827d026e040c36088730d6e1a8c07c8069014a008a081c27d00021a4c12280750b0605342b685fd0c7216142d6811b02060f941e48521060a129c44780908237150424380a504c61b9408d86d0826f0004349824500ea1b0435688730d6e0b1c106877f0bd603e203fc54100fd02662a080e101321ec2070c5370a6a0a1c0a04099809a072c349407f8a6a236c0a0406384fa09fc01681410a82215a026c541050a05e403385370e4208642188141085e06640db4025876e1adc09c804d05160a3401681410a82043c13d8025077e1a4c3d688570c621a8c3cf86390c1e01fc23d404d827209641df83c30d5a197434182c701c217a438f402582720a24143802d0a82050429a84d706ae0a1412c83c3076e009435d865f009a1a1a012c3b7027209d40c386a3050a0f0c00080630cae1ae433e887309560092031c3b7027209d41448287005a15040a08535030e1a8c00083c300ea096414284c5026e0cf443986cf09561e6c360865d0d0618e431d863f082e080c2f5861d0ad6026403141378d46092c439851d0c7217ac2fa839d026e0d0a09cc3b7078615040bf81a5034e14dc09c85390282067429c840100ea06d20dbc1bd10c906d600086d10d9e1974439875f0bce17ac2e58639026e1f5c1d586a2834f06940bf83bf0eb5042636081090cb901a6034865c834b0edc35b41398a821ed409c418b885a20020b4c53f0f6a05a40c5401f803e0df419a81c0834714340f840cf87220f843e883a6812312b436740038122033c0014091915e033c04841a1883209820cdc24b0dcd043e087817e8103150c496827b0a6e2144040413d92321c24107827b0e9e135c09e81f08273050429c4107905a11f423d81070271064635686070d8d04de1d28182808f081c09b4005800a011a048c0050121000e0018090831f0a3439540258406010c012418b823209e2087c83b051a043a0c3c54102fe0a24143810e82ff150429c853709ba0502043c05b010d05ee10f854304f607bc29c853704220d8c40b409d8402072404e4179900a0a142a085390a6e10c42178816826315d40ef409d8216027204dc40d0bce17a42f58641057e180c04d8131022617820bbc73503ad027604e824b0fc502ae055864f040e19ea091c19b0245023e163808e82eb0814372824b011218e2047c4af011d05ce39c87aa82df1d7407d839a82db032c1c1404982da0124329416d8412081c3334169887a215a0b3c65d0d8211c4363414d8396141a01cc0390d59024e0f881ef029a18a201cc67101261972004c0390011058e35b84150d81008e2d8802282c3150c3b6415f81da153c1564037804e00da0acc6350bee14741e5823b00f608d20a8c0810a6d05360018120829706e43a54149907220ec3d7802c828310bc0a0408186c602020a0c431005904fe1af813d81ae00b209dc5710a3103f601480fc8273155c16086ec826f092c3ba401b8502006a09ac50107161afc36186070d5504ce30785eb0b061c1c0ea83a081a308dc11880d1052504be34e867b0ac6194a094c6e10b91047e0ab823680bb05640cb805c81f317142fe86390452089c1e4852101f20acc18e815f00f9046e1bf87b2823310fc21e802c822714a40c5852c821f00b4217883682071a7c2ff866c81fb00ac14940fb858e195207bc355001903ce2a1857d10720abc01640ef895e1f1a06fc5a901be05fa06ac3df07161c5205ec3bf09060dca05ac0b507f902b60e985288147117c23380af01dd027e2a683bf0289023e28c86db07d501d60008074811b20941cf8678811710b42fd4089821612bc0f44087902607cc0f8842d08521caa019c8150065021609f813d0376044a040c001088101d61c583890d6501ce1ab836308cd01a6103824b07ca17ba033c2850a71017e350805f0d4d018e27784ed013e069202fc4970d350156122869280a70c8c18f844a804b0724125802480930814326403584960122012c26d0591008e3a68692802b1e4c294400f847e15341df8301028a004a005c01f0fd10006000800b084a00941c6800b0002109401285b70a8214d414282870af2074400783bf11020ddc26d835d08be119c25e83db07ba0a84046822f00ce08b40638075038a05e408186a304960052007c00b000210942a08535004a16dc14282590af2220400784db06ba0d5c1e18631097a0f4c1ed84670d460f741fa82a1011a08bc11680db04960b441b082c90c7e15ac30b829b05ea068c44340158c621eb42b28522801f0a1421285350512220426d835d06ae18c425e80a30d460f74150824b059218e431f85b10ad600541ed8259045e08b40074015872a139a007c297034605e4081878910e2077a005c001001602142108024801700040058421076e1fbc1d88035001e153400a806908ae241401682710045005621083b1006a0e4c19f83f5054221ac0a4823104de09c402a802d01da0d4c233400f8002002c21083b70762003c00a8483010100560058001076e))) (q (q (ReplayFast.packedGroup 6 0x4360843d02320eb441180bf03de04740ca88170026026446d85090dce003431c85eb00f9019e003805900021b1c1f4850d0a2221b40f581490a72024421e8119075a02fc00686dd00f901661d8843d087e208c0d18864802b001c10c83bd00b6204c40881f3087a063a008c53f00cd001e00880070d8e1b4c1f4805900021b04203806d0d46101c1c583e90eb2092c31980150c82175c08981a107920f2c1a486df0b2600bc0b9406d8d260004360838b03c20a542a5807504761b9c00a86330c82175c296811307920f2c06083490b0d016600884e90d8e0fa401085990c8a18cc02c81cb0da602842b680010f5a1b0424584070e7d0046008805987160362008c6c707d201c431c85eb0eba1b440088693048a18cc2eb86d300b2104c050800100da1b04294824107c61324072878c80231b1c00380710c66175c369805903c20fa411280010d821b441c5840707920f2c182807b002214b429481130182131426481110b0e0a54005407b8da600042e686c080e30ac4368405987d2191431a873b0da100be01780950105001e00380010d821b1c1f480590c8e17ac02740598d8e1b4c203838b07d214a426280590bce17ac2eb8639079214643ed80aa80b31b1c1f4804f8f021ab2008c04f0f1e02aa003c6c7000e016400080110d81016602c86d30ade01a202cc6d300021b04203806f0da1004634181c907160fa432e8071008602ec06a84770251001e03d86c70da6000436084070716121c1f48007052a1a0c35b81c90be2026c32e83c5015a11d43018058800f01ec36386d301f200043608407090e0fa407b83c50442004400382690155001e1c58085000e0ea40ab88330c8a0b9c07e8158810b07d443381b10f9a029a03dc6c70da603e400086c1080e0e2c1f4807b0c8e19142f586350bee12343ac851901561b9c1e484a704760c142ad84870cba1a8c1108011010a1f3c092407b87761b1c36980f900021b04203838b090e14a4262810b0752040c476821d0da201ec0fa801101de1cc40b341038da6101c1dd810282172304081c35911d903e636386d30d26008432280f9080e036207cc62f0da503de36986c707d2038c097875905ee0ba431986d50cad037e2a980de81a705cc360406781a6019a056c5f30bea17a4323877f073a0b0c05640eb8082011437440e38d8e1adc20180d980021b0203ac2130e5e09bc03a830881a70a1405f818101ae034c1f940d180ce1d0441d8535016e14e205ec14b005902de05b84db104502de31682908157024428c40a98aba165a053c7cf01a10276032856f001101a60348670811b10042168429118214b401681550aa901be1f2838b095e04ec28c86330c82175c3bc806e80ff14dc29a887d023101f639c813502dd01ee3e681b1093d01d6053800280e710440d64071925e198c0ff864c8043000431a82450d8221cc4228521095a12d425b85c30b5e09140e58807022e11b423b807d028e090c2b9401d804200741fe40238d3a008c131406f879612bc28c86330c8218e42f585290a5a044c26480c10dbe177c037831b05860c1a037c4cf074200bc416406d8d8e101c36040598efe0af422580b7091d00ce085820504961d643fa81770c7212dc0e781cd0b6204c40f3402780b2022a011c4150d3d007e1df81ab06050026241854906fe002400f8021066e064a00fc009003e0efc24185490a2e008c1798071025a02f2011c009077e120c2a48517003e08641bf80250eaa0ad400080bd016a01b403883b308ce008c015807302e10026241854906fe0efc28b801f0a4e01c42348075078e119c1af806d00de08640128001062602d41fe801d0152064c08a855f00460b6c2168009005a06243b7803302a5008e2008445004e1e2c0b886d3098a008a03ac0210672064a011c08d004614ba00fc37f0a92120c1df8013017a0c0c15a801f059d013e26386d3004a00042628739009e058403d869300aa1a0c3cc86390b6201d406c865c80eb131c3698075009e150c10f80ab0a2e0f14356404f80fe1b4436784ab098e1b4c01286c700021ce403a84c5013a088442280ab0d5a0f1400887ad070e0cb434981c90d060a14027836903e204fc07b40ab898e1b443698001004a1b1c39c859c813b19c436881750d4501fe32e84c70da6000436080250d8e1b441f0809d0f3618f431f86090ad61a8c103807e813b1a943ac82070c7a18fc304856b00ff131412580e30c2e0a7412c84eb0a7a1004227407b8a861be203ac0750da2131c3d686d3004a064203ac6d10d9e131c24386d30ce2000401286c10d8e03bc31c860f0ddd01a63518683117a0272031c35b0949013629a8537050e0462018c1750ce100960348031085601d40268069004a150429c819f00c601ec01684db06ae1eb4048845f07ba0cb40e581c90d260a14341407b805205b2031c069033e00942a084d70e82018c01687ad0122032c146828908c61ec43f083dd0b8d0136034807f0063050426e87ad0332136429984010856000403a86310132146c31c86330b06175c0e581c90d26013411c867f00f60f94018409984760914118869280ff01a403f8541004a0514000853903b61d5c0cf802d06ee01cc22f85a301d6004c1fe833505f901fe03484c5004a150403f819f0132061c144802d06ee135c05180a50da21a8c04886f10ce1) (ReplayFast.packedGroup 6 0x13cc233801d016623d2008c0e700ae01da007c549078608fc076821f00ee003c008892501ae0aac27a88088023087c0768549017a05aa007c3c301da087c03b80970a9200a41bc816b101211a41ad835f119e02cc15d81af11290016003800d0a92000c0058017001200943698027001e016c034821f012e0014016837908520ee2002c0ed00b606e40af82ab01fe02c4091819702020014489400f800e002401380030016005c1e180250da60ec421480f10e2201a2006c6d10016000c00086710d5a1b041f2808e8017001c00483c30006009436981270002019411086c10da20e2c1f284af0b9218e431d86330c6a183c2f5861d0c821ab416387f9074204cc24086b7008a01040c2846d021a021c08380eb0d0616ac1b6800d00e613c2004c00900021b04070800b0252000436083e50716000c00384af001e18e42f585b107460e84357847902fa011c34d400f895e00043608003000e066c368817d0d45002e070800900021b041f2838b0006001c07d83a10bd618e40cd85c90ca612bc0be865e8013000c00086c1071600e2001c007077e009436980030d26002c04e85490906145c01085f3001e002410b87c90022000436080230c32030c32b4011800e002c007800100221b02007c48306fe027404f8457001e004c214842d002a1fb2005c0030d26001c01286d30016027c00c400b800e009400186930da6006400186930396001c00580010d8200941df87e10da61b9c31c85b10c6a1a8c259865d001a088404386828017001c012800300161b4c34980210c8a00040b188b28017001c0128003013e1a4c00c86d28007001c01280030016000436086d30da2058c037400b80020efc04e837f0a92003c005845f08ce028c00e80c7015e032c306400b877e02742a484830a2e006c0008025088a1e2c066800b016a0bca00dc37f0052028c3f3885306a9003e241837f08ae003c1af82b6800700043608007077e000c04e837f0a92120c42c8011028a115c009842d0a4e005600f802d066e0baa008c0070a92009400883bf0906145c0fc809d09d21b4c00481270d460f941c58759049618e431f86350bd616c42b5800d0c9e06140218047007a0e84124812b0586037a008c3bf0906152428b824d04260022001c00700021b041f283bf004a1b4c001809f0d461d6431a8859001a1a0c0c5803e801b072412f82468007000436083e500061a8c01880330ce9000e00383bf10b2000436083e50a9a00340018683039219c40fe80150022087c00d8105023e08cc11b814f00b9006e00086c107ca0e2c00380250da60ec40458401011a00b4322827102aa0562008c54d077e009428b818d0022022c016401584761e52008c18d112200b431287508007084c137807503e207bc12980030ede006c090400d800e153400086c107ca0e2c006821304de01d40f881ef04a2094c0018239032a1e5a006c7ad0122056c34140078d8e001c00086c1001a00441d28015005e150c1f486830da21a8c0e480ef0b3a12bc0d9817503f600d430080490c7218f435681770ce200ec02280410cba11bc236860f0b76182408681a9020e03ac06d803706dd012600086c107161b1c1f4832d095e1b4201bc589080a102436f8051018900be0088015001a001c00086c107161b1c1f486830da20724077859d095e18e4356832d0bd61eb40b380f3014a00c435140158022003400380010d820e2c36383e9005e00540b487b0805f14fc00086c10f5a03cc3a084d108020464026807f0a6e065c3f084a7094a14841828570802b001c00086c107161b1c1f485830c7205a434982450a4214fc253809109a201fa008c0010d821b1c07180110d6e0e2c1f480ef0c7218cc31e85eb0bea175c304839d0e6616fc3b083c907961884226806b002a02e42c18387005e07340544015891e16fc4014011802a0044368800d01c6001c00086c10d8e00dc1c583e90d061a8c0e48781058e179c2f5820d0bae18e43d683c909a21514182849d00aa106a01bc6ad0ade1a8a00ac6b70d8e038c00086c107160fa43ac824b01a6033c31c86330c7a1e342f585f50bae182406e873307920f2c20787b700a60d1c01b8375070e178c2c8802e8023197400680e300021b041c586c7091a179c2e58182801b0054285800d0a260052006c007001a004404086c707d2012414287e11092203a024c007001a0122008c015078a1ab400380010d821b1c1f487810bd618e407786d100221e6434940378d6e123c07a8802802b001c006808101c60004360838b0d8e0fa400a803703661b9c31985c10bae0f24182804b04b20a142988693070e23bc41e87ac809707c402586e70c7217d43b086b6806f00540068007009e012200ac007001a020401b8219042e0052027c007006e003404080010d820e2c36383e904b20a14411828b0d260e1c23287ad0286034405b8062809314e44278150806f0034003853f009209ec109813d02f600dc04985388093001c00886930a7e000402484830a2e07e410c810880931f8400086c10d8e0fa42b4804e802b1a8c02486c707d21d6431c85eb0da2092c28280890c99003600a800700021b041c586c707d2003428583bb029205bc04886dc801b001c00086c707d20164006892d075e0b4c178853f083a01f42f685eb0bba18e43ac805e801b019c003805900c2)) (q (ReplayFast.packedGroup 1 0x1a410c85170022032400984d300560de400a87dd01d201e40598468802b127c0b284fa80270044222802d002603a426a87dd10fa224c24f401380f2) (ReplayFast.packedGroup 0 0x380030012002c00b800d000a003c2a483c3004a1b4c00086c107ca)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok1643423 : (runProg 6 (evenMask 217) (s1643423,get4 s1643423 0) p1643423).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.H1 := by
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
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z261 := (m.upC 5 0 [13, 21] (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z277 := (m.upC 5 1 [13, 21] (by decide))
  have Z278 := (m.upC 5 1 [13, 37] (by decide))
  have Z279 := (m.upC 5 1 [21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [4, 7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.pinC 6 0 (by decide))
  have Z282 := (m.pinC 6 1 (by decide))
  have Z298 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z311 := (m.upC 6 1 [14, 22] (by decide))
  have Z312 := (m.upC 6 1 [14, 38] (by decide))
  have Z313 := (m.upC 6 1 [22, 38] (by decide))
  have Z314 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z425 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z473 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z510 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z513 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z561 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z570 := (m.upC 11 1 [15, 3, 27] (by decide))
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
  have Z610 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z616 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z622 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z625 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z642 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z647 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z648 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z650 := (m.upC 13 0 [9, 5, 29] (by decide))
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
  have Z688 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z691 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z695 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z697 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z700 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z701 := (m.upC 14 0 [12, 6, 46] (by decide))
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
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z778 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z781 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z784 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z847 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z872 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z925 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z926 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z929 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z935 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z991 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z994 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z996 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1009 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1032 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1034 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1035 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1039 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1041 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1043 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1045 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1048 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1051 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1053 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1073 := (m.upC 21 0 [23, 5, 53] (by decide))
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
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1191 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1194 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1198 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1207 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1214 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1215 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1220 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1229 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1234 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1328 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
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
  have Z1380 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1381 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1386 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1387 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1389 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1392 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1400 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1406 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1407 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1408 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1409 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1410 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1411 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1418 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1419 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1420 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1422 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1468 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1476 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1477 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1478 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1479 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1480 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1481 := (m.sepC 29 (by decide))
  have Z1482 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1485 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1486 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1487 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1488 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1490 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1492 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1494 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1499 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1500 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1509 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1510 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1532 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1533 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1535 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1541 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1544 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1555 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1559 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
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
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1619 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1650 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1699 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1720 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1743 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1745 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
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
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1835 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1879 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1889 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1895 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1920 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1925 := (m.upC 37 0 [45, 53, 5] (by decide))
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
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2072 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2078 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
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
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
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
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2496 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2505 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2506 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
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
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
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
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3927 := (m.pairC 1 0 50 0 (by decide))
  have Z3928 := (m.pairC 1 1 50 0 (by decide))
  have Z3967 := (m.pairC 2 0 50 0 (by decide))
  have Z3968 := (m.pairC 2 1 50 0 (by decide))
  have Z4003 := (m.pairC 7 0 50 0 (by decide))
  have Z4004 := (m.pairC 7 1 50 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4019 := (m.pairC 11 0 31 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4024 := (m.pairC 11 0 47 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4035 := (m.pairC 19 0 31 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4038 := (m.pairC 19 0 42 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4040 := (m.pairC 19 0 47 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4064 := (m.pairC 26 0 31 0 (by decide))
  have Z4067 := (m.pairC 26 0 42 0 (by decide))
  have Z4068 := (m.pairC 26 0 44 0 (by decide))
  have Z4069 := (m.pairC 26 0 47 0 (by decide))
  have Z4071 := (m.pairC 26 0 50 0 (by decide))
  have Z4072 := (m.pairC 26 0 52 0 (by decide))
  have Z4073 := (m.pairC 26 0 55 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
  have Z4077 := (m.pairC 28 0 31 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4090 := (m.pairC 31 0 35 0 (by decide))
  have Z4092 := (m.pairC 31 0 42 0 (by decide))
  have Z4093 := (m.pairC 31 0 44 0 (by decide))
  have Z4094 := (m.pairC 31 0 47 0 (by decide))
  have Z4096 := (m.pairC 31 0 50 0 (by decide))
  have Z4097 := (m.pairC 31 0 52 0 (by decide))
  have Z4098 := (m.pairC 31 0 55 0 (by decide))
  have Z4101 := (m.pairC 31 0 62 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4141 := (m.pairC 47 0 50 0 (by decide))
  have Z4142 := (m.pairC 47 0 52 0 (by decide))
  have Z4143 := (m.pairC 47 0 55 0 (by decide))
  have Z4146 := (m.pairC 47 0 62 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 59 0 (by decide))
  have Z4156 := (m.pairC 50 0 61 0 (by decide))
  have Z4157 := (m.pairC 50 0 62 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4161 := (m.pairC 52 0 62 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  intro h42 h44 h50 h51 h52 h58 h59 h61 h64 h115 h122 h188
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u188 := negOk (f:=f) (i:=188) (fun eq => h188 ((endpointIff z 59 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u106 := (R u42 Z2117 42)
  have u114 := (R u50 Z2541 50)
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u122 (R u121 Z2930 121) 122)
  have u125 := (R u122 (R u121 Z2931 121) 122)
  have u113 := (R u122 (R u121 Z2932 121) 122)
  have u105 := (R u122 (R u121 Z2933 121) 122)
  have u89 := (R u122 (R u121 Z2934 121) 122)
  have u60 := (R (R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64) u188 188)
  have u5 := Z3893
  have u69 := Z3894
  have u2 := (R (R Z3927 u51 51) u115 115)
  have u66 := (R (R Z3928 u51 51) u115 115)
  have u3 := (R (R Z3967 u51 51) u115 115)
  have u67 := (R (R Z3968 u51 51) u115 115)
  have u8 := (R (R Z4003 u51 51) u115 115)
  have u72 := (R (R Z4004 u51 51) u115 115)
  have u124 := (R (R (R Z4155 u51 51) u60 60) u115 115)
  have u126 := (R u124 (R u122 (R u121 Z2973 121) 122) 124)
  have u90 := (R u124 (R u122 (R u121 Z2976 121) 122) 124)
  have u26 := (R (R (R Z4057 u51 51) u90 90) u115 115)
  have u62 := (R (R (R Z4156 u51 51) u115 115) u126 126)
  have good : Claims4 f s1643423 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),Z1380,Z2382,Z3757⟩,⟨Z599,Z1571,(R (R (R u50 Z2567 50) u52 52) u58 58),Z4069⟩,⟨(R (R Z840 u89 89) u113 113),Z1850,(R u57 Z2926 57),(R (R Z840 u89 89) u113 113)⟩,⟨(R u7 Z1120 7),(R Z2059 u72 72),Z3385,(R u7 Z1120 7)⟩⟩,⟨⟨(R u70 Z279 70),(R u124 Z1421 124),Z2409,Z3833⟩,⟨(R u6 Z653 6),Z1620,(R Z2750 u125 125),Z4094⟩,⟨(R (R Z947 u67 67) u115 115),(R u6 Z1920 6),(R u62 (R (R Z3183 u58 58) u61 61) 62),(R (R Z947 u67 67) u115 115)⟩,⟨Z1158,(R (R u42 Z2142 42) u58 58),Z3512,Z1158⟩⟩,⟨⟨(R u42 (R u26 Z431 26) 42),(R u26 Z1486 26),Z2430,Z3880⟩,⟨(R u7 Z700 7),(R u50 Z1699 50),(R (R Z2804 u114 114) u126 126),(R (R Z4134 u51 51) u115 115)⟩,⟨Z1003,(R u7 Z1965 7),(R u124 Z3296 124),Z1003⟩,⟨(R Z1212 u72 72),Z2267,Z3589,(R Z1212 u72 72)⟩⟩,⟨⟨Z519,Z1544,Z2483,Z4031⟩,⟨Z755,(R (R Z1795 u67 67) u115 115),(R Z2854 u115 115),Z755⟩,⟨(R u6 Z1069 6),(R u71 Z2003 71),Z3328,(R u6 Z1069 6)⟩,⟨Z1322,(R u62 Z2332 62),Z3666,Z1322⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),(R u26 Z1389 26),Z2386,Z3762⟩,⟨Z616,Z1576,(R (R Z2696 u114 114) u115 115),Z4076⟩,⟨(R u26 Z856 26),Z1879,(R u124 (R u122 Z3089 122) 124),(R u26 Z856 26)⟩,⟨(R u7 Z1129 7),(R u57 (R u42 Z2067 42) 57),Z3424,(R u7 Z1129 7)⟩⟩,⟨⟨(R u71 Z312 71),(R Z1451 u61 61),Z2413,Z3840⟩,⟨(R u70 Z668 70),Z1637,(R u50 Z2754 50),Z4101⟩,⟨Z952,(R u70 Z1938 70),(R (R (R Z3232 u59 59) u61 61) u64 64),Z952⟩,⟨Z1178,(R (R Z2193 u44 44) u59 59),Z3545,Z1178⟩⟩,⟨⟨(R (R (R Z473 u66 66) u90 90) u106 106),(R u26 Z1492 26),Z2450,Z3885⟩,⟨(R u71 Z717 71),(R u50 (R u42 Z1710 42) 50),Z2814,Z4142⟩,⟨Z1032,(R u7 Z1974 7),(R u124 Z3307 124),Z1032⟩,⟨(R u57 (R u26 Z1220 26) 57),(R Z2297 u61 61),Z3606,(R u57 (R u26 Z1220 26) 57)⟩⟩,⟨⟨(R Z550 u44 44),Z1553,Z2487,Z4036⟩,⟨Z778,Z1799,Z2859,Z778⟩,⟨(R u70 Z1091 70),Z2019,Z3337,(R u70 Z1091 70)⟩,⟨(R Z1346 u59 59),(R u62 (R u42 Z2341 42) 62),Z3708,(R Z1346 u59 59)⟩⟩⟩,⟨⟨⟨Z187,Z1407,Z2390,Z3780⟩,⟨(R Z628 u69 69),Z1584,Z2713,Z4082⟩,⟨(R (R Z892 u66 66) u90 90),Z1895,(R u124 (R u122 Z3093 122) 124),(R (R Z892 u66 66) u90 90)⟩,⟨(R u71 Z1144 71),(R u57 Z2076 57),Z3441,(R u71 Z1144 71)⟩⟩,⟨⟨(R u1 Z379 1),(R (R Z1476 u89 89) u125 125),Z2418,Z3868⟩,⟨(R u70 Z676 70),(R u1 Z1650 1),(R u50 Z2765 50),Z4112⟩,⟨Z992,(R u70 Z1946 70),Z3246,Z992⟩,⟨(R Z1187 u8 8),(R (R Z2219 u105 105) u123 123),Z3566,(R Z1187 u8 8)⟩⟩,⟨⟨(R Z496 u3 3),Z1509,(R (R Z2460 u44 44) u64 64),Z4018⟩,⟨(R u71 Z726 71),(R (R (R Z1745 u66 66) u106 106) u114 114),Z2834,(R (R Z4154 u51 51) u115 115)⟩,⟨Z1041,(R u71 Z1988 71),(R Z3314 u126 126),Z1041⟩,⟨(R u57 Z1229 57),Z2317,Z3615,(R u57 Z1229 57)⟩⟩,⟨⟨Z570,Z1562,(R u57 Z2505 57),(R (R Z4042 u51 51) u115 115)⟩,⟨(R Z787 u72 72),Z1829,(R (R Z2885 u52 52) u64 64),(R Z787 u72 72)⟩,⟨(R u70 Z1099 70),Z2028,Z3353,(R u70 Z1099 70)⟩,⟨(R (R Z1371 u89 89) u123 123),(R u62 (R u42 Z2346 42) 62),Z3716,(R (R Z1371 u89 89) u123 123)⟩⟩⟩,⟨⟨⟨(R u6 Z261 6),(R u124 Z1411 124),Z2398,Z3824⟩,⟨(R u6 Z644 6),(R Z1610 u64 64),Z2736,Z4089⟩,⟨Z925,Z1905,(R (R u62 (R (R Z3179 u58 58) u61 61) 62) u64 64),Z925⟩,⟨(R u71 Z1152 71),(R u42 Z2126 42),Z3469,(R u71 Z1152 71)⟩⟩,⟨⟨(R (R Z417 u89 89) u105 105),(R (R Z1480 u89 89) u125 125),Z2422,Z3876⟩,⟨(R u7 Z691 7),(R u65 Z1679 65),Z2782,Z4127⟩,⟨Z999,(R u70 Z1951 70),(R (R Z3260 u123 123) u125 125),Z999⟩,⟨Z1198,Z2256,Z3574,Z1198⟩⟩,⟨⟨Z507,Z1534,Z2475,Z4023⟩,⟨(R u71 Z732 71),Z1773,Z2841,Z4164⟩,⟨(R Z1051 u69 69),(R u71 Z1997 71),Z3320,(R Z1051 u69 69)⟩,⟨(R (R u26 Z1292 26) u58 58),(R (R Z2327 u105 105) u125 125),Z3651,(R (R u26 Z1292 26) u58 58)⟩⟩,⟨⟨Z579,Z1566,(R u50 Z2560 50),Z4063⟩,⟨(R u1 Z811 1),Z1835,Z2907,(R u1 Z811 1)⟩,⟨Z1105,Z2045,Z3376,Z1105⟩,⟨Z1375,(R (R Z2376 u106 106) u126 126),Z3733,Z1375⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z1381,Z2383,Z3759⟩,⟨(R Z601 u5 5),Z1572,(R u124 Z2690 124),(R (R Z4071 u51 51) u115 115)⟩,⟨Z845,Z1851,(R u57 Z2927 57),Z845⟩,⟨(R u7 Z1124 7),(R Z2060 u72 72),Z3386,(R u7 Z1124 7)⟩⟩,⟨⟨(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),(R Z1422 u90 90),Z2410,Z3835⟩,⟨(R u70 Z661 70),Z1629,(R (R Z2751 u113 113) u125 125),(R (R Z4096 u51 51) u115 115)⟩,⟨(R (R Z949 u67 67) u115 115),(R u6 Z1923 6),(R (R u62 (R Z3184 u58 58) 62) u64 64),(R (R Z949 u67 67) u115 115)⟩,⟨Z1163,(R (R (R u42 Z2143 42) u44 44) u58 58),Z3517,Z1163⟩⟩,⟨⟨(R u42 (R u26 Z437 26) 42),(R u26 Z1487 26),Z2433,Z3881⟩,⟨(R u7 Z701 7),(R u50 (R u42 Z1701 42) 50),(R (R Z2805 u114 114) u126 126),Z4136⟩,⟨Z1004,(R u7 Z1967 7),(R u124 Z3297 124),Z1004⟩,⟨(R Z1213 u72 72),(R u124 Z2268 124),Z3591,(R Z1213 u72 72)⟩⟩,⟨⟨(R Z521 u67 67),Z1547,Z2484,Z4033⟩,⟨Z758,(R (R Z1796 u67 67) u115 115),(R Z2855 u115 115),Z758⟩,⟨(R u6 Z1073 6),(R u71 Z2004 71),Z3331,(R u6 Z1073 6)⟩,⟨Z1328,Z2333,Z3689,Z1328⟩⟩⟩,⟨⟨⟨Z161,Z1392,Z2387,Z3763⟩,⟨Z622,Z1578,Z2700,Z4077⟩,⟨(R u50 (R u26 Z860 26) 50),Z1886,(R u124 (R u122 Z3090 122) 124),(R u50 (R u26 Z860 26) 50)⟩,⟨(R u7 Z1130 7),(R u57 (R u42 Z2070 42) 57),Z3427,(R u7 Z1130 7)⟩⟩,⟨⟨(R u71 Z313 71),(R Z1453 u61 61),Z2414,Z3854⟩,⟨(R u70 Z670 70),Z1638,(R u62 Z2755 62),Z4104⟩,⟨(R Z973 u52 52),(R u70 Z1940 70),(R (R (R Z3233 u59 59) u61 61) u64 64),(R Z973 u52 52)⟩,⟨Z1181,(R (R Z2194 u44 44) u59 59),Z3546,Z1181⟩⟩,⟨⟨Z474,(R u62 (R u26 Z1494 26) 62),(R (R Z2456 u44 44) u64 64),Z3886⟩,⟨(R u71 Z720 71),Z1720,Z2815,Z4143⟩,⟨Z1034,(R u7 Z1976 7),(R u124 Z3308 124),Z1034⟩,⟨(R u57 (R u26 Z1223 26) 57),(R Z2299 u61 61),Z3610,(R u57 (R u26 Z1223 26) 57)⟩⟩,⟨⟨(R Z553 u44 44),Z1555,(R u57 (R u50 Z2493 50) 57),Z4038⟩,⟨Z781,Z1800,Z2869,Z781⟩,⟨(R u70 Z1093 70),Z2022,Z3339,(R u70 Z1093 70)⟩,⟨Z1354,(R u42 Z2342 42),Z3710,Z1354⟩⟩⟩,⟨⟨⟨(R (R (R Z188 u66 66) u67 67) u72 72),(R u124 Z1408 124),Z2392,Z3801⟩,⟨Z633,Z1585,(R Z2721 u61 61),(R (R Z4084 u51 51) u115 115)⟩,⟨(R (R (R Z896 u66 66) u90 90) u114 114),(R Z1900 u69 69),(R u124 (R u122 Z3094 122) 124),(R (R (R Z896 u66 66) u90 90) u114 114)⟩,⟨(R u71 Z1146 71),(R u57 Z2078 57),Z3443,(R u71 Z1146 71)⟩⟩,⟨⟨(R u65 Z396 65),(R (R Z1477 u89 89) u125 125),Z2419,Z3873⟩,⟨(R u70 Z677 70),(R u1 Z1659 1),(R u62 Z2768 62),Z4123⟩,⟨Z994,(R u70 Z1947 70),Z3257,Z994⟩,⟨Z1191,(R (R Z2220 u105 105) u123 123),Z3568,Z1191⟩⟩,⟨⟨Z503,Z1510,(R (R Z2461 u44 44) u64 64),Z4019⟩,⟨(R u71 Z727 71),Z1746,Z2835,(R (R Z4157 u51 51) u115 115)⟩,⟨Z1043,(R u71 Z1991 71),Z3317,Z1043⟩,⟨(R u57 Z1234 57),(R (R Z2323 u105 105) u125 125),Z3616,(R u57 Z1234 57)⟩⟩,⟨⟨Z576,Z1563,(R u57 Z2506 57),Z4043⟩,⟨(R Z789 u72 72),Z1831,Z2902,(R Z789 u72 72)⟩,⟨(R u70 Z1100 70),(R Z2033 u8 8),Z3372,(R u70 Z1100 70)⟩,⟨(R (R Z1372 u89 89) u123 123),(R u62 (R u42 Z2348 42) 62),Z3718,(R (R Z1372 u89 89) u123 123)⟩⟩⟩,⟨⟨⟨(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),Z1418,Z2399,Z3827⟩,⟨(R u6 Z647 6),(R Z1611 u64 64),Z2742,Z4090⟩,⟨Z926,(R u6 Z1912 6),(R (R u62 (R (R Z3180 u58 58) u61 61) 62) u64 64),Z926⟩,⟨(R u71 Z1153 71),(R (R (R u42 Z2138 42) u44 44) u58 58),Z3472,(R u71 Z1153 71)⟩⟩,⟨⟨Z421,Z1481,Z2424,Z3877⟩,⟨(R u7 Z694 7),(R (R Z1687 u105 105) u113 113),Z2783,Z4128⟩,⟨Z1000,Z1952,(R Z3261 u125 125),Z1000⟩,⟨Z1200,(R u124 Z2257 124),Z3575,Z1200⟩⟩,⟨⟨Z510,Z1535,Z2477,Z4024⟩,⟨Z739,Z1774,Z2846,Z739⟩,⟨(R Z1053 u69 69),(R u71 Z1999 71),Z3321,(R Z1053 u69 69)⟩,⟨(R (R u26 Z1293 26) u58 58),(R (R Z2328 u105 105) u125 125),Z3654,(R (R u26 Z1293 26) u58 58)⟩⟩,⟨⟨Z580,Z1567,(R (R (R u50 Z2562 50) u52 52) u58 58),Z4064⟩,⟨(R u65 Z821 65),Z1846,Z2909,(R u65 Z821 65)⟩,⟨Z1110,Z2048,Z3378,Z1110⟩,⟨(R u26 Z1376 26),(R (R Z2378 u106 106) u126 126),Z3735,(R u26 Z1376 26)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R u26 Z1386 26),Z2384,Z3760⟩,⟨(R Z602 u5 5),Z1573,(R u124 Z2691 124),Z4072⟩,⟨(R u26 Z847 26),Z1852,(R u57 Z2928 57),(R u26 Z847 26)⟩,⟨(R u7 Z1126 7),(R Z2061 u72 72),Z3388,(R u7 Z1126 7)⟩⟩,⟨⟨(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),Z1428,Z2411,Z3837⟩,⟨(R u70 Z664 70),Z1635,(R (R Z2752 u113 113) u125 125),Z4097⟩,⟨(R (R Z950 u67 67) u115 115),(R u6 Z1925 6),Z3211,(R (R Z950 u67 67) u115 115)⟩,⟨Z1172,Z2170,Z3522,Z1172⟩⟩,⟨⟨(R u42 (R u26 Z440 26) 42),(R u62 (R u26 Z1488 26) 62),Z2434,Z3882⟩,⟨(R u7 Z706 7),(R u42 Z1704 42),Z2806,Z4139⟩,⟨Z1009,(R u7 Z1968 7),Z3299,Z1009⟩,⟨(R Z1214 u72 72),(R u124 Z2269 124),Z3593,(R Z1214 u72 72)⟩⟩,⟨⟨(R Z522 u67 67),Z1549,Z2485,Z4034⟩,⟨(R Z760 u8 8),(R (R Z1797 u67 67) u115 115),(R Z2857 u115 115),(R Z760 u8 8)⟩,⟨(R u70 Z1086 70),Z2005,Z3333,(R u70 Z1086 70)⟩,⟨(R Z1344 u59 59),(R u62 (R u42 Z2335 42) 62),Z3690,(R Z1344 u59 59)⟩⟩⟩,⟨⟨⟨(R (R (R Z162 u2 2) u3 3) u8 8),(R Z1400 u60 60),Z2388,Z3776⟩,⟨Z625,Z1579,Z2707,Z4078⟩,⟨(R u50 (R u26 Z863 26) 50),Z1889,(R u124 (R u122 Z3091 122) 124),(R u50 (R u26 Z863 26) 50)⟩,⟨(R u71 Z1139 71),(R u57 (R u42 Z2072 42) 57),Z3434,(R u71 Z1139 71)⟩⟩,⟨⟨(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),Z1457,Z2415,Z3861⟩,⟨(R u70 Z673 70),Z1639,(R u62 (R u50 Z2758 50) 62),(R (R Z4107 u51 51) u115 115)⟩,⟨(R Z977 u52 52),(R u70 Z1941 70),(R (R (R Z3234 u59 59) u61 61) u64 64),(R Z977 u52 52)⟩,⟨(R Z1184 u8 8),Z2214,Z3563,(R Z1184 u8 8)⟩⟩,⟨⟨Z484,(R u62 (R u26 Z1499 26) 62),(R (R Z2458 u44 44) u64 64),Z4015⟩,⟨(R u71 Z721 71),(R (R (R Z1743 u66 66) u106 106) u114 114),Z2820,Z4146⟩,⟨Z1035,(R u7 Z1977 7),(R u124 Z3309 124),Z1035⟩,⟨(R u57 (R u26 Z1225 26) 57),Z2304,Z3611,(R u57 (R u26 Z1225 26) 57)⟩⟩,⟨⟨Z561,Z1559,(R u57 (R u50 Z2496 50) 57),Z4039⟩,⟨Z784,(R (R Z1820 u44 44) u52 52),(R (R Z2880 u52 52) u64 64),Z784⟩,⟨(R u70 Z1095 70),Z2023,Z3341,(R u70 Z1095 70)⟩,⟨Z1365,(R u62 Z2343 62),Z3712,Z1365⟩⟩⟩,⟨⟨⟨(R (R (R Z189 u66 66) u67 67) u72 72),Z1409,Z2394,Z3806⟩,⟨(R u6 Z638 6),Z1587,Z2729,Z4085⟩,⟨(R (R (R Z897 u66 66) u90 90) u114 114),(R Z1901 u69 69),(R u124 Z3095 124),(R (R (R Z897 u66 66) u90 90) u114 114)⟩,⟨(R u71 Z1148 71),(R u57 Z2080 57),Z3445,(R u71 Z1148 71)⟩⟩,⟨⟨(R u65 Z399 65),(R Z1478 u125 125),Z2420,Z3874⟩,⟨(R u70 Z679 70),(R u65 Z1670 65),(R u62 (R u50 Z2770 50) 62),Z4124⟩,⟨Z996,(R u70 Z1949 70),(R (R Z3258 u123 123) u125 125),Z996⟩,⟨Z1194,(R (R Z2222 u105 105) u123 123),Z3569,Z1194⟩⟩,⟨⟨Z504,(R (R Z1532 u90 90) u126 126),Z2470,Z4020⟩,⟨(R u71 Z729 71),Z1751,Z2836,Z4158⟩,⟨Z1045,(R u71 Z1993 71),Z3318,Z1045⟩,⟨(R u26 Z1277 26),(R Z2324 u105 105),Z3619,(R u26 Z1277 26)⟩⟩,⟨⟨Z577,Z1564,(R u50 Z2547 50),Z4044⟩,⟨(R u1 Z798 1),Z1832,Z2904,(R u1 Z798 1)⟩,⟨(R u70 Z1102 70),(R Z2034 u8 8),Z3373,(R u70 Z1102 70)⟩,⟨(R Z1373 u123 123),Z2357,Z3719,(R Z1373 u123 123)⟩⟩⟩,⟨⟨⟨(R u70 Z277 70),(R u124 Z1419 124),Z2401,Z3829⟩,⟨(R u6 Z648 6),(R Z1613 u64 64),(R (R Z2747 u113 113) u125 125),Z4092⟩,⟨Z929,(R u6 Z1915 6),(R (R u62 (R (R Z3181 u58 58) u61 61) 62) u64 64),Z929⟩,⟨(R u71 Z1155 71),(R (R (R u42 Z2140 42) u44 44) u58 58),Z3473,(R u71 Z1155 71)⟩⟩,⟨⟨(R u26 Z424 26),(R u26 Z1482 26),Z2425,Z3878⟩,⟨(R u7 Z695 7),Z1693,(R (R Z2800 u114 114) u126 126),Z4131⟩,⟨Z1001,Z1958,(R (R Z3263 u123 123) u125 125),Z1001⟩,⟨Z1207,(R u124 Z2259 124),Z3578,Z1207⟩⟩,⟨⟨Z513,Z1538,Z2479,(R (R Z4026 u51 51) u115 115)⟩,⟨Z749,Z1777,Z2847,Z749⟩,⟨(R u6 Z1063 6),(R u71 Z2000 71),Z3323,(R u6 Z1063 6)⟩,⟨(R (R u26 Z1294 26) u58 58),Z2329,Z3656,(R (R u26 Z1294 26) u58 58)⟩⟩,⟨⟨Z590,Z1569,(R (R (R u50 Z2563 50) u52 52) u58 58),Z4067⟩,⟨(R u65 Z824 65),Z1847,Z2910,(R u65 Z824 65)⟩,⟨(R u7 Z1113 7),Z2051,Z3382,(R u7 Z1113 7)⟩,⟨(R u26 Z1377 26),(R (R Z2380 u106 106) u126 126),Z3737,(R u26 Z1377 26)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R u26 Z1387 26),Z2385,Z3761⟩,⟨Z610,Z1575,(R u124 Z2693 124),Z4073⟩,⟨(R u50 (R u26 Z854 26) 50),(R Z1875 u5 5),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61),(R u50 (R u26 Z854 26) 50)⟩,⟨(R u7 Z1127 7),(R Z2062 u72 72),Z3390,(R u7 Z1127 7)⟩⟩,⟨⟨(R u71 Z311 71),(R Z1450 u61 61),Z2412,Z3839⟩,⟨(R u70 Z667 70),Z1636,Z2753,Z4098⟩,⟨Z951,(R u70 Z1935 70),Z3231,Z951⟩,⟨Z1176,(R (R Z2191 u44 44) u59 59),Z3524,Z1176⟩⟩,⟨⟨(R (R (R Z472 u66 66) u90 90) u106 106),(R u62 Z1490 62),Z2435,Z3883⟩,⟨(R u71 Z714 71),(R u50 (R u42 Z1707 42) 50),Z2808,(R (R Z4141 u51 51) u115 115)⟩,⟨(R Z1027 u5 5),(R u7 Z1971 7),Z3300,(R Z1027 u5 5)⟩,⟨(R Z1215 u72 72),Z2276,Z3596,(R Z1215 u72 72)⟩⟩,⟨⟨(R Z526 u67 67),Z1550,Z2486,Z4035⟩,⟨Z772,(R (R Z1798 u67 67) u115 115),(R Z2858 u115 115),Z772⟩,⟨(R u70 Z1089 70),Z2011,Z3335,(R u70 Z1089 70)⟩,⟨(R Z1345 u59 59),(R u42 Z2340 42),Z3707,(R Z1345 u59 59)⟩⟩⟩,⟨⟨⟨(R (R (R Z164 u2 2) u3 3) u8 8),Z1406,Z2389,Z3778⟩,⟨(R Z627 u69 69),Z1581,Z2712,Z4080⟩,⟨Z872,Z1892,(R u124 (R u122 Z3092 122) 124),Z872⟩,⟨(R u71 Z1142 71),(R u57 (R u42 Z2074 42) 57),Z3437,(R u71 Z1142 71)⟩⟩,⟨⟨(R u1 Z373 1),Z1468,Z2416,Z3866⟩,⟨(R u70 Z674 70),(R u1 Z1644 1),(R u62 (R u50 Z2764 50) 62),Z4109⟩,⟨Z991,(R u70 Z1944 70),(R (R Z3236 u59 59) u64 64),Z991⟩,⟨(R Z1186 u8 8),(R (R Z2217 u105 105) u123 123),Z3564,(R Z1186 u8 8)⟩⟩,⟨⟨(R Z495 u3 3),(R u62 (R u26 Z1500 26) 62),(R Z2459 u64 64),Z4017⟩,⟨(R u71 Z723 71),(R (R (R Z1744 u66 66) u106 106) u114 114),(R Z2829 u51 51),(R (R Z4153 u51 51) u115 115)⟩,⟨Z1039,(R u7 Z1978 7),Z3310,Z1039⟩,⟨(R u57 (R u26 Z1226 26) 57),Z2306,Z3613,(R u57 (R u26 Z1226 26) 57)⟩⟩,⟨⟨Z567,Z1561,(R u57 (R u50 Z2497 50) 57),Z4040⟩,⟨(R Z786 u72 72),(R (R Z1825 u44 44) u52 52),(R (R Z2881 u52 52) u64 64),(R Z786 u72 72)⟩,⟨(R u70 Z1097 70),Z2025,Z3352,(R u70 Z1097 70)⟩,⟨(R (R Z1370 u89 89) u123 123),(R u62 Z2345 62),Z3713,(R (R Z1370 u89 89) u123 123)⟩⟩⟩,⟨⟨⟨(R (R (R Z190 u66 66) u67 67) u72 72),(R u124 Z1410 124),Z2395,Z3823⟩,⟨(R u6 Z642 6),(R Z1609 u64 64),Z2730,Z4086⟩,⟨Z898,(R Z1904 u69 69),(R u124 (R Z3103 u123 123) 124),Z898⟩,⟨(R u71 Z1150 71),(R u42 Z2124 42),Z3446,(R u71 Z1150 71)⟩⟩,⟨⟨(R u65 Z405 65),(R (R Z1479 u89 89) u125 125),Z2421,Z3875⟩,⟨(R u7 Z688 7),(R u65 Z1673 65),(R u62 (R u50 Z2771 50) 62),(R (R Z4126 u51 51) u115 115)⟩,⟨Z998,(R u70 Z1950 70),(R (R Z3259 u123 123) u125 125),Z998⟩,⟨Z1196,(R u124 Z2255 124),Z3570,Z1196⟩⟩,⟨⟨Z506,(R (R Z1533 u90 90) u126 126),Z2471,Z4022⟩,⟨(R u71 Z730 71),(R (R Z1769 u3 3) u51 51),Z2840,Z4161⟩,⟨Z1048,(R u71 Z1994 71),Z3319,Z1048⟩,⟨(R (R u26 Z1291 26) u58 58),(R (R Z2325 u105 105) u125 125),Z3620,(R (R u26 Z1291 26) u58 58)⟩⟩,⟨⟨Z578,Z1565,(R u50 Z2548 50),Z4047⟩,⟨(R u1 Z802 1),Z1833,Z2906,(R u1 Z802 1)⟩,⟨(R u70 Z1103 70),Z2042,Z3375,(R u70 Z1103 70)⟩,⟨(R (R Z1374 u89 89) u123 123),Z2359,Z3722,(R (R Z1374 u89 89) u123 123)⟩⟩⟩,⟨⟨⟨(R u70 Z278 70),(R u124 Z1420 124),Z2404,Z3830⟩,⟨(R u6 Z650 6),Z1619,(R (R Z2748 u113 113) u125 125),Z4093⟩,⟨Z935,(R u6 Z1918 6),(R (R u62 (R Z3182 u61 61) 62) u64 64),Z935⟩,⟨(R u71 Z1156 71),(R (R (R u42 Z2141 42) u44 44) u58 58),Z3510,(R u71 Z1156 71)⟩⟩,⟨⟨(R u42 Z425 42),(R u62 Z1485 62),Z2427,Z3879⟩,⟨(R u7 Z697 7),(R u42 Z1698 42),(R (R Z2801 u114 114) u126 126),Z4132⟩,⟨Z1002,(R u7 Z1962 7),(R u124 Z3295 124),Z1002⟩,⟨(R Z1210 u72 72),(R u124 Z2266 124),Z3581,(R Z1210 u72 72)⟩⟩,⟨⟨Z516,Z1541,Z2482,Z4028⟩,⟨Z751,Z1783,(R Z2853 u115 115),Z751⟩,⟨(R u6 Z1067 6),(R u71 Z2002 71),Z3327,(R u6 Z1067 6)⟩,⟨(R (R u26 Z1295 26) u58 58),(R u42 Z2330 42),Z3663,(R (R u26 Z1295 26) u58 58)⟩⟩,⟨⟨Z596,Z1570,(R (R (R u50 Z2565 50) u52 52) u58 58),Z4068⟩,⟨(R u65 Z830 65),Z1849,Z2911,(R u65 Z830 65)⟩,⟨(R u7 Z1118 7),Z2054,Z3384,(R u7 Z1118 7)⟩,⟨(R u26 Z1378 26),(R (R Z2381 u106 106) u126 126),Z3756,(R u26 Z1378 26)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p1643423 ok1643423)
