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
private def s2460740 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 1720444884026638398) (lf 155653) (lf 155653)) (node (lf 6641602578041397330052) (lf 14362386518) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 95509714830349899919622172) (lf 52232641470535)) (node (node (lf 1433759) (lf 3211535) (lf 1433759) (lf 1433759)) (node (lf 129205167022243) (lf 15033573472) (lf 129205167022243) (lf 129205167022243)) (lf 1581121) (lf 52232909938719)) (node (node (lf 18143619768341) (lf 3359035) (lf 18143619768341) (lf 18143619768341)) (node (lf 132503030849705) (lf 123157785346106) (lf 132503030849705) (lf 132503030849705)) (lf 5839118407) (lf 1630363545496281162)) (node (node (lf 6375612447) (lf 3408231) (lf 6375612447) (lf 6375612447)) (lf 35737953542169) (lf 14027432133) (lf 140203773485231))) (node (node (node (lf 1089541) (lf 141304358969585) (lf 1089541) (lf 1089541)) (node (lf 96218610196643) (lf 1105937) (lf 96218610196643) (lf 96218610196643)) (lf 139100905971885) (lf 136904298930391)) (node (node (lf 1812127763) (lf 3522841) (lf 1812127763) (lf 1812127763)) (node (lf 11611234469) (lf 117657945423896) (lf 11611234469) (lf 11611234469)) (lf 106115691323553) (lf 122610245099727)) (node (node (lf 119309428072601) (lf 3424579) (lf 119309428072601) (lf 119309428072601)) (node (lf 3959840803) (lf 119860189937736) (lf 3959840803) (lf 3959840803)) (lf 128106595147973) (lf 62129722712141)) (node (node (lf 14966841503) (lf 3457393) (lf 14966841503) (lf 14966841503)) (lf 101716973658265) (lf 14027448519) (lf 132507192107241))) (node (node (node (lf 1368199) (lf 9482770506747171700960) (lf 1368199) (lf 1368199)) (node (lf 101716705222823) (lf 14362402902) (lf 101716705222823) (lf 101716705222823)) (lf 69823350956063) (lf 6107521051)) (node (node (lf 86321931657363) (lf 3227943) (lf 86321931657363) (lf 86321931657363)) (node (lf 4228243499) (lf 128654135607336) (lf 4228243499) (lf 4228243499)) (lf 1597507) (lf 141302345490593)) (node (node (lf 10404369013426501156891) (lf 3178833) (lf 10404369013426501156891) (lf 10404369013426501156891)) (node (lf 11363464596172608667668) (lf 131956025983066) (lf 11363464596172608667668) (lf 11363464596172608667668)) (lf 58829979623499) (lf 132507057873101)) (node (node (lf 106113677893785) (lf 3473789) (lf 106113677893785) (lf 106113677893785)) (lf 34638576050203) (lf 62128917192777) (lf 9445818464106941382832))) (node (node (node (lf 1286289) (lf 3449251) (lf 1286289) (lf 1286289)) (node (lf 58827026571307) (lf 10201735192) (lf 58827026571307) (lf 58827026571307)) (lf 140200686117047) (lf 1024097)) (node (node (lf 84022336846697872777953286) (lf 3309873) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 8781505959783715651750) (lf 139650057355316) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 5167980613) (lf 24025874470)) (node (node (lf 4093911069) (lf 3342685) (lf 4093911069) (lf 4093911069)) (node (lf 11437260579116744491030) (lf 16913465468) (lf 11437260579116744491030) (lf 11437260579116744491030)) (lf 1053955576194228418) (lf 7584210991)) (node (node (lf 11208532131) (lf 1187973) (lf 11208532131) (lf 11208532131)) (lf 35738222026805) (lf 8855446076609906966672) (lf 141303956054201)))) (node (node (node (node (lf 548899) (lf 141304358756543) (lf 548899) (lf 548899)) (node (lf 810742502202318980) (lf 15033475168) (lf 810742502202318980) (lf 810742502202318980)) (lf 106115557187741) (lf 1540278906820018198)) (node (node (lf 1187857) (lf 3326223) (lf 1187857) (lf 1187857)) (node (lf 1417261) (lf 2031633) (lf 1417261) (lf 1417261)) (lf 35738221944865) (lf 69825364418591)) (node (node (lf 10330320810210796666888) (lf 3178813) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 132504104607917) (lf 138550948364346) (lf 132504104607917) (lf 132504104607917)) (lf 118211393167559) (lf 1630363545428901930)) (node (node (lf 4228112407) (lf 3539303) (lf 4228112407) (lf 4228112407)) (lf 106115288719541) (lf 1695823) (lf 1144046262788145326))) (node (node (node (lf 565253) (lf 141304358904001) (lf 565253) (lf 565253)) (node (lf 783718705347707014) (lf 11275395112) (lf 783718705347707014) (lf 783718705347707014)) (lf 9298023808194401697948) (lf 136903762043033)) (node (node (lf 10134659219) (lf 3277083) (lf 10134659219) (lf 10134659219)) (node (lf 12685025453) (lf 131951596797976) (lf 12685025453) (lf 12685025453)) (lf 106115557171361) (lf 140202699612319)) (node (node (lf 7969822186296669536392) (lf 3342663) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 31339638579237) (lf 16644636744) (lf 31339638579237) (lf 31339638579237)) (lf 128107668906183) (lf 7315742765)) (node (node (lf 53328528793625) (lf 3424627) (lf 53328528793625) (lf 53328528793625)) (lf 136902151184553) (lf 14966972619) (lf 141303419347177))) (node (node (node (lf 79790579942186610048679940) (lf 3162371) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 128104447402121) (lf 15033491552) (lf 128104447402121) (lf 128104447402121)) (lf 69823216705583) (lf 122060489179290)) (node (node (lf 810733704834072708) (lf 3408169) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 7449600047) (lf 139649252048936) (lf 7449600047) (lf 7449600047)) (lf 5033746499) (lf 1013431976446263456)) (node (node (lf 120407060603027) (lf 3391829) (lf 120407060603027) (lf 120407060603027)) (node (lf 31339772796951) (lf 128657893703776) (lf 31339772796951) (lf 31339772796951)) (lf 12175256455500821782594) (lf 139104396091597)) (node (node (lf 7084274890716363292816) (lf 3408255) (lf 7084274890716363292816) (lf 7084274890716363292816)) (lf 11584834534455803985946) (lf 114912858317001) (lf 2072825))) (node (node (node (lf 1417373) (lf 3383707) (lf 1417373) (lf 1417373)) (node (lf 58827831861283) (lf 12080783412) (lf 58827831861283) (lf 58827831861283)) (lf 105015911309471) (lf 1024077)) (node (node (lf 100615582834835) (lf 3424565) (lf 100615582834835) (lf 100615582834835)) (node (lf 35737416605737) (lf 117659958689846) (lf 35737416605737) (lf 35737416605737)) (lf 918844288368394372) (lf 196819963920422)) (node (node (lf 499741) (lf 3375457) (lf 499741) (lf 499741)) (lf 104465954168982) (lf 5167996997) (lf 7449960527)) (node (node (lf 1351717) (lf 11275378728) (lf 1351717) (lf 1351717)) (lf 33539064504365) (lf 679955) (lf 8389500989)))) (node (node (node (node (lf 1597573) (lf 140754602934462) (lf 1597573) (lf 1597573)) (node (lf 30239724216359) (lf 16107217008) (lf 30239724216359) (lf 30239724216359)) (lf 139100906021045) (lf 119311441649815)) (node (node (lf 663569) (lf 3211543) (lf 663569) (lf 663569)) (node (lf 7315234859) (lf 17046683665) (lf 7315234859) (lf 7315234859)) (lf 11806208975238779502624) (lf 123710025195727)) (node (node (lf 10330428900450345582600) (lf 3375425) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 8855301943827497320592) (lf 119859653066816) (lf 8855301943827497320592) (lf 8855301943827497320592)) (lf 1646665) (lf 130857723322570)) (node (node (lf 10805829783) (lf 3457387) (lf 10805829783) (lf 10805829783)) (lf 106115288719529) (lf 7449747535) (lf 62129856946225))) (node (node (node (lf 1613957) (lf 141304224751809) (lf 1613957) (lf 1613957)) (node (lf 26940786663461) (lf 12214919222) (lf 26940786663461) (lf 26940786663461)) (lf 35738356244535) (lf 136903761928345)) (node (node (lf 1220629) (lf 3391779) (lf 1220629) (lf 1220629)) (node (lf 15906349229) (lf 98967321215016) (lf 15906349229) (lf 15906349229)) (lf 106115288670369) (lf 9371954918370892693662)) (node (node (lf 32437673631771) (lf 3457353) (lf 32437673631771) (lf 32437673631771)) (node (lf 29140480991253) (lf 123159664394326) (lf 29140480991253) (lf 29140480991253)) (lf 128107668971721) (lf 7584194637)) (node (node (lf 53330676293657) (lf 3252619) (lf 53330676293657) (lf 53330676293657)) (lf 9150449853405299277976) (lf 16040845519) (lf 132507057660081))) (node (node (node (lf 6198790635083801870468) (lf 3227907) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 128104984289417) (lf 16107233392) (lf 128104984289417) (lf 128104984289417)) (lf 96111964126363120197550110) (lf 794715)) (node (node (lf 47830433718291) (lf 3162411) (lf 47830433718291) (lf 47830433718291)) (node (lf 12819243183) (lf 109963242962996) (lf 12819243183) (lf 12819243183)) (lf 13624713411) (lf 1153045214162190496)) (node (node (lf 120409073901723) (lf 3539285) (lf 120409073901723) (lf 120409073901723)) (node (lf 34638307680295) (lf 139653010145376) (lf 34638307680295) (lf 34638307680295)) (lf 120410282221763) (lf 1080994218401956012)) (node (node (lf 1335331) (lf 3539327) (lf 1335331) (lf 1335331)) (lf 103916399583387) (lf 132505178595529) (lf 17249018089))) (node (node (node (lf 385055) (lf 3293449) (lf 385055) (lf 385055)) (node (lf 102816082665643) (lf 12886089792) (lf 102816082665643) (lf 102816082665643)) (lf 140200551833775) (lf 53332690034775)) (node (node (lf 118209782161559) (lf 3359031) (lf 118209782161559) (lf 118209782161559)) (node (lf 91880723694654925561987088) (lf 131953610063926) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (lf 1630279) (lf 136904835670185)) (node (node (lf 10805813397) (lf 3514795) (lf 10805813397) (lf 10805813397)) (lf 1515577) (lf 663629) (lf 8523735119)) (node (node (lf 29140078370853) (lf 12214902838) (lf 29140078370853) (lf 29140078370853)) (lf 68723570860061) (lf 6107586627) (lf 141304224653501)))) (node (node (node (node (lf 1335443) (lf 141304359002361) (lf 1335443) (lf 1335443)) (node (lf 3154436131) (lf 16912523388) (lf 3154436131) (lf 3154436131)) (lf 106115557138589) (lf 118761685827734)) (node (node (lf 1712273) (lf 3408153) (lf 1712273) (lf 1712273)) (node (lf 4094009381) (lf 100065759117336) (lf 4094009381) (lf 4094009381)) (lf 106115691421873) (lf 140202833862871)) (node (node (lf 101715094462601) (lf 3522881) (lf 101715094462601) (lf 101715094462601)) (node (lf 3557187603) (lf 16644571200) (lf 3557187603) (lf 3557187603)) (lf 12101424440460528091144) (lf 130857655943338)) (node (node (lf 12819095707) (lf 3285391) (lf 12819095707) (lf 12819095707)) (lf 136901614297257) (lf 6375989319) (lf 13577312605488510795824))) (node (node (node (lf 319495) (lf 141303956250849) (lf 319495) (lf 319495)) (node (lf 10920724715757726105608) (lf 12886007872) (lf 10920724715757726105608) (lf 10920724715757726105608)) (lf 35738356211759) (lf 1794139)) (node (node (lf 3556941843) (lf 3227941) (lf 3556941843) (lf 3556941843)) (node (lf 3288719399) (lf 109962437656616) (lf 3288719399) (lf 3288719399)) (lf 9445602264933595545760) (lf 6510223393)) (node (node (lf 50031738740763) (lf 3195211) (lf 50031738740763) (lf 50031738740763)) (node (lf 11363464596172608782372) (lf 138552827412566) (lf 11363464596172608782372) (lf 11363464596172608782372)) (lf 8560262138234951729288) (lf 8389501005)) (node (node (lf 123705863954589) (lf 3375485) (lf 123705863954589) (lf 123705863954589)) (lf 34638710399003) (lf 62127843434569) (lf 9445818464107210014928))) (node (node (node (lf 368645) (lf 3293443) (lf 368645) (lf 368645)) (node (lf 8560118005452542083208) (lf 16912539772) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 106115691405471) (lf 745501)) (node (node (lf 30238650327059) (lf 3309867) (lf 30238650327059) (lf 30238650327059)) (node (lf 16040452267) (lf 128654940913716) (lf 16040452267) (lf 16040452267)) (lf 4899512387) (lf 23891312676)) (node (node (lf 1286173) (lf 3473751) (lf 1286173) (lf 1286173)) (node (lf 11437260579666835947558) (lf 139653681234026) (lf 11437260579666835947558) (lf 11437260579666835947558)) (lf 129206509461699) (lf 7584211051)) (node (node (lf 2886000675) (lf 1106053) (lf 2886000675) (lf 2886000675)) (lf 855787295844155546) (lf 132506252353741) (lf 16712016057))) (node (node (node (lf 1695889) (lf 3260685) (lf 1695889) (lf 1695889)) (node (lf 129205167038635) (lf 14362484822) (lf 129205167038635) (lf 129205167038635)) (lf 9371810785588751548574) (lf 53332690001951)) (node (node (lf 6715326495144419672198) (lf 3506487) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 97318524526761) (lf 105565599039546) (lf 97318524526761) (lf 97318524526761)) (lf 5302198343) (lf 136355079848104)) (node (node (lf 1302559) (lf 3457381) (lf 1302559) (lf 1302559)) (lf 35737953558569) (lf 893005) (lf 132507192090799)) (node (node (lf 88253503491431971867082756) (lf 12885991488) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 68723839311917) (lf 5570600981) (lf 69826438225983))))) (node (node (node (node (node (lf 286725) (lf 1720444884026638398) (lf 286725) (lf 286725)) (node (lf 774711505958748292) (lf 14630469637) (lf 774711505958748292) (lf 774711505958748292)) (lf 95509714816837451367415836) (lf 52232641372183)) (node (node (lf 1695903) (lf 3244303) (lf 1695903) (lf 1695903)) (node (lf 837765199746654370) (lf 15704342545) (lf 837765199746654370) (lf 837765199746654370)) (lf 35738356260913) (lf 69825364451407)) (node (node (lf 13745439023113) (lf 3391803) (lf 13745439023113) (lf 13745439023113)) (node (lf 132504104607919) (lf 128655343566906) (lf 132504104607919) (lf 132504104607919)) (lf 98530627489893313900199942) (lf 1630363545496281130)) (node (node (lf 2080595991) (lf 3424615) (lf 2080595991) (lf 2080595991)) (lf 31339638497305) (lf 15906513101) (lf 1144046262788374734))) (node (node (node (lf 73733) (lf 141304358969569) (lf 73733) (lf 73733)) (node (lf 100616656707747) (lf 10200743943) (lf 100616656707747) (lf 100616656707747)) (lf 139100905971869) (lf 123709622509721)) (node (node (lf 3422740499) (lf 3162395) (lf 3422740499) (lf 3422740499)) (node (lf 12684992683) (lf 119856968712216) (lf 12684992683) (lf 12684992683)) (lf 141300197744817) (lf 140202699612375)) (node (node (lf 6789122479188201341064) (lf 3490115) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 3959840787) (lf 123158724870216) (lf 3959840787) (lf 3959840787)) (lf 119311039013063) (lf 62129722712109)) (node (node (lf 8191210140627843104918) (lf 3482023) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 136901614280873) (lf 14966989007) (lf 141303419363561))) (node (node (node (lf 1630343) (lf 9482770506746634698944) (lf 1630343) (lf 1630343)) (node (lf 97318121824393) (lf 14630469639) (lf 97318121824393) (lf 97318121824393)) (lf 34638576148527) (lf 12765570287405265141786)) (node (node (lf 99516071190675) (lf 3260711) (lf 99516071190675) (lf 99516071190675)) (node (lf 7449468971) (lf 131952670539816) (lf 7449468971) (lf 7449468971)) (lf 4765294659) (lf 123709622460577)) (node (node (lf 102815008792731) (lf 3244369) (lf 102815008792731) (lf 102815008792731)) (node (lf 12148056213) (lf 16644784218) (lf 12148056213) (lf 12148056213)) (lf 58829174300739) (lf 132507057873069)) (node (node (lf 123705863938201) (lf 3539325) (lf 123705863938201) (lf 123705863938201)) (lf 32439015923739) (lf 101553310987325458780586000) (lf 9445818463007429755056))) (node (node (node (lf 1417361) (lf 3482023) (lf 1417361) (lf 1417361)) (node (lf 32438613270563) (lf 11274616849) (lf 32438613270563) (lf 32438613270563)) (lf 140200686117039) (lf 794653)) (node (node (lf 84023517438318590189256710) (lf 3195187) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 1450033) (lf 102266795671606) (lf 1450033) (lf 1450033)) (lf 598085) (lf 196819963920422)) (node (node (lf 270365) (lf 3162463) (lf 270365) (lf 270365)) (node (lf 105015777091735) (lf 17047683198) (lf 105015777091735) (lf 105015777091735)) (lf 1053962173398221003) (lf 69826572574799)) (node (node (lf 11476967587) (lf 10200743941) (lf 11476967587) (lf 11476967587)) (lf 35738222026797) (lf 712787) (lf 136904835801273)))) (node (node (node (node (lf 9518817198302440767492) (lf 140203773386943) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 1368103) (lf 15704342533) (lf 1368103) (lf 1368103)) (lf 139101174472891) (lf 1540282755446259734)) (node (node (lf 139273) (lf 3391763) (lf 139273) (lf 139273)) (node (lf 3288703019) (lf 2031761) (lf 3288703019) (lf 3288703019)) (lf 96716463925156082222497824) (lf 105784551419033653416149022)) (node (node (lf 10330428900450345598996) (lf 3277117) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 132504104607913) (lf 139650460008506) (lf 132504104607913) (lf 132504104607913)) (lf 118211393151171) (lf 131407546245323)) (node (node (lf 6375596055) (lf 3359083) (lf 6375596055) (lf 6375596055)) (lf 101717107974313) (lf 5436465227) (lf 1144045712696787118))) (node (node (node (lf 1122437) (lf 141304358772929) (lf 1122437) (lf 1122437)) (node (lf 819750800968704134) (lf 12080021511) (lf 819750800968704134) (lf 819750800968704134)) (lf 9298010295745849426076) (lf 136904298930377)) (node (node (lf 10403094675) (lf 3178785) (lf 10403094675) (lf 10403094675)) (node (lf 15906250925) (lf 16644243480) (lf 15906250925) (lf 15906250925)) (lf 106115557105825) (lf 140202699579599)) (node (node (lf 7969822190145161576584) (lf 3375433) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 31339638579221) (lf 138551887888456) (lf 31339638579221) (lf 31339638579221)) (lf 128107132035269) (lf 68726792478797)) (node (node (lf 53330676293663) (lf 3473779) (lf 53330676293663) (lf 53330676293663)) (lf 136902151184537) (lf 16040714443) (lf 132507057856721))) (node (node (node (lf 79791760533807327459983364) (lf 3187075) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 128105521160357) (lf 15704342535) (lf 128105521160357) (lf 128105521160357)) (lf 69823216705567) (lf 14899962010)) (node (node (lf 810733705035423876) (lf 3424553) (lf 810733705035423876) (lf 810733705035423876)) (node (lf 91277957943850287122169894) (lf 100067638165556) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (lf 5570617411) (lf 1153045214564909216)) (node (node (lf 120409073885339) (lf 3424597) (lf 120409073885339) (lf 120409073885339)) (node (lf 34638441930791) (lf 131956428636256) (lf 34638441930791) (lf 34638441930791)) (lf 12175328519692063703115) (lf 139104396091565)) (node (node (lf 8264866511433774596240) (lf 3441023) (lf 8264866511433774596240) (lf 8264866511433774596240)) (lf 11584825526706189451290) (lf 123709085573325) (lf 2039989))) (node (node (node (lf 1679517) (lf 3178761) (lf 1679517) (lf 1679517)) (node (lf 10994520702001000833058) (lf 12214255633) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 140200551866551) (lf 1024029)) (node (node (lf 118207768879251) (lf 3473717) (lf 118207768879251) (lf 118207768879251)) (node (lf 62125695672361) (lf 119858981978166) (lf 62125695672361) (lf 62125695672361)) (lf 109964384813188) (lf 136905372803273)) (node (node (lf 10805813403) (lf 3408225) (lf 10805813403) (lf 10805813403)) (lf 101167352037526) (lf 630859) (lf 7449960495)) (node (node (lf 29139809902627) (lf 12080021509) (lf 29139809902627) (lf 29139809902627)) (lf 33539064504349) (lf 6107619411) (lf 208915598770236)))) (node (node (node (node (lf 1204359) (lf 1153061708313116862) (lf 1204359) (lf 1204359)) (node (lf 3154452519) (lf 2031621) (lf 3154452519) (lf 3154452519)) (lf 139100906021037) (lf 122609976533143)) (node (node (lf 1187977) (lf 3227927) (lf 1187977) (lf 1187977)) (node (lf 3288703013) (lf 17046839422) (lf 3288703013) (lf 3288703013)) (lf 11806208975238511067168) (lf 140202833862875)) (node (node (lf 88520954929301) (lf 3408193) (lf 88520954929301) (lf 88520954929301)) (node (lf 3691421747) (lf 123158187999296) (lf 3691421747) (lf 3691421747)) (lf 44535120453701) (lf 130857723322538)) (node (node (lf 12819112095) (lf 3539307) (lf 12819112095) (lf 12819112095)) (lf 106115288719513) (lf 5302214727) (lf 62129722499121))) (node (node (node (lf 1105927) (lf 141304224686305) (lf 1105927) (lf 1105927)) (node (lf 31338833174565) (lf 12482723847) (lf 31338833174565) (lf 31338833174565)) (lf 35738356244527) (lf 1117015867454570696)) (node (node (lf 29138736029715) (lf 3522851) (lf 29138736029715) (lf 29138736029715)) (node (lf 8707709976289488486564) (lf 100066832859176) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 141300197630113) (lf 1843297)) (node (node (lf 32437539397651) (lf 3490121) (lf 32437539397651) (lf 32437539397651)) (node (lf 33538930286629) (lf 128657222615126) (lf 33538930286629) (lf 33538930286629)) (lf 8560262142083443769540) (lf 7584194605)) (node (node (lf 87045020344130017658339344) (lf 3449251) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (lf 1531963) (lf 8781650092566125297862) (lf 141303419314385))) (node (node (node (lf 7379382255801213173892) (lf 3252619) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 6789194545579406164104) (lf 2031623) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 96114251527134608856825886) (lf 8389402715)) (node (node (lf 30238650343447) (lf 3195179) (lf 30238650343447) (lf 30238650343447)) (node (lf 16040468655) (lf 117659824472116) (lf 16040468655) (lf 16040468655)) (lf 13624729795) (lf 7315431461)) (node (node (lf 120409073868947) (lf 3359063) (lf 120409073868947) (lf 120409073868947)) (node (lf 34638307680279) (lf 131957099724906) (lf 34638307680279) (lf 34638307680279)) (lf 129206375243971) (lf 1135037413930401964)) (node (node (lf 2617548835) (lf 57349) (lf 2617548835) (lf 2617548835)) (lf 105015911211163) (lf 132506252353743) (lf 17249018073))) (node (node (node (lf 9961593105864873607174) (lf 3178765) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 129204361732267) (lf 13422362641) (lf 129204361732267) (lf 129204361732267)) (lf 140200551833759) (lf 69825498701915)) (node (node (lf 118208171532435) (lf 3408183) (lf 118208171532435) (lf 118208171532435)) (node (lf 91882494582086001678942224) (lf 16644489270) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (lf 47833655337027) (lf 136355549880520)) (node (node (lf 12684894365) (lf 3375461) (lf 12684894365) (lf 12684894365)) (lf 35737953558581) (lf 7315529805) (lf 8523735087)) (node (node (lf 3020234789) (lf 12482723845) (lf 3020234789) (lf 3020234789)) (lf 35738221977645) (lf 6107586579) (lf 16980484285)))) (node (node (node (node (lf 1597587) (lf 141304359002353) (lf 1597587) (lf 1597587)) (node (lf 3691307043) (lf 17046683653) (lf 3691307043) (lf 3691307043)) (lf 139101174472885) (lf 999917878962077846)) (node (node (lf 1204243) (lf 3424537) (lf 1204243) (lf 1204243)) (node (lf 7315234853) (lf 102264782405656) (lf 7315234853) (lf 7315234853)) (lf 106115691421857) (lf 123710025162911)) (node (node (lf 119307280507017) (lf 3547567) (lf 119307280507017) (lf 119307280507017)) (node (lf 3959873587) (lf 138551351017536) (lf 3959873587) (lf 3959873587)) (lf 1477220814650114056) (lf 1941613)) (node (node (lf 14966579355) (lf 3375473) (lf 14966579355) (lf 14966579355)) (lf 136901614297241) (lf 7449731143) (lf 13577312605488510795824))) (node (node (node (lf 581639) (lf 141303956250817) (lf 581639) (lf 581639)) (node (lf 10920724719606218145800) (lf 13422362631) (lf 10920724719606218145800) (lf 10920724719606218145800)) (lf 35738356211743) (lf 6376087627)) (node (node (lf 29139004497941) (lf 3309861) (lf 29139004497941) (lf 29139004497941)) (node (lf 4228259887) (lf 117659019165736) (lf 4228259887) (lf 4228259887)) (lf 9445602264933595480224) (lf 1585320401457250336)) (node (node (lf 50031738707987) (lf 3244363) (lf 50031738707987) (lf 50031738707987)) (node (lf 11363464596172608782356) (lf 139652339056726) (lf 11363464596172608782356) (lf 11363464596172608782356)) (lf 8560262142083443769480) (lf 8389500973)) (node (node (lf 106113677910169) (lf 3391869) (lf 106113677910169) (lf 106113677910169)) (lf 33539064487979) (lf 62128917192783) (lf 9445818464107210014896))) (node (node (node (lf 368669) (lf 3326211) (lf 368669) (lf 368669)) (node (lf 8560118009301034123400) (lf 17046683655) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 140200686117051) (lf 8389353549)) (node (node (lf 47830836371475) (lf 3457327) (lf 47830836371475) (lf 47830836371475)) (node (lf 12819226791) (lf 131953475846196) (lf 12819226791) (lf 12819226791)) (lf 4899512387) (lf 195720318058532)) (node (node (lf 2214830107) (lf 3490135) (lf 2214830107) (lf 2214830107)) (node (lf 11437260579666835947542) (lf 16644964464) (lf 11437260579666835947542) (lf 11437260579666835947542)) (lf 129207314800843) (lf 69826572574827)) (node (node (lf 3422871587) (lf 139269) (lf 3422871587) (lf 3422871587)) (lf 103366643761306) (lf 132506252353737) (lf 16711884985))) (node (node (node (lf 1302663) (lf 3293453) (lf 1302663) (lf 1302663)) (node (lf 102816082649251) (lf 14630469649) (lf 102816082649251) (lf 102816082649251)) (lf 9371810785588751483038) (lf 69825498701903)) (node (node (lf 7895918115861830975622) (lf 3522871) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 106114751783085) (lf 109963645616186) (lf 106114751783085) (lf 106114751783085)) (lf 5839069255) (lf 1925227)) (node (node (lf 2214846491) (lf 3506533) (lf 2214846491) (lf 2214846491)) (lf 35737953558553) (lf 14027432139) (lf 140203907735759)) (node (node (lf 95119098552483) (lf 13422362629) (lf 95119098552483) (lf 95119098552483)) (lf 68723839311901) (lf 565269) (lf 210015244632158))))) (node (node (node (node (node (lf 286739) (lf 141304358887647) (lf 286739) (lf 286739)) (node (lf 810740302977712260) (lf 14630821978) (lf 810740302977712260) (lf 810740302977712260)) (lf 106115557187765) (lf 1540282755446358086)) (node (node (lf 1695919) (lf 3260687) (lf 1695919) (lf 1695919)) (node (lf 1053937981860438178) (lf 16107044881) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 35738356228145) (lf 69825364451359)) (node (node (lf 31337759301653) (lf 3440955) (lf 31337759301653) (lf 31337759301653)) (node (lf 106114751766697) (lf 131953878499386) (lf 106114751766697) (lf 106114751766697)) (lf 113812943986883) (lf 13355938164705535279146)) (node (node (lf 4228112411) (lf 3457383) (lf 4228112411) (lf 4228112411)) (lf 35737953443865) (lf 15906480325) (lf 1144046262788374702))) (node (node (node (lf 172037) (lf 141304358969537) (lf 172037) (lf 172037)) (node (lf 100617059377319) (lf 10201653272) (lf 100617059377319) (lf 100617059377319)) (lf 7084401006900703232156) (lf 136903762043081)) (node (node (lf 5570256915) (lf 3195163) (lf 5570256915) (lf 5570256915)) (node (lf 15906218155) (lf 123155503644696) (lf 15906218155) (lf 15906218155)) (lf 141300197744801) (lf 122610245099679)) (node (node (lf 7969714099905612644488) (lf 3211591) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 92484965266054652776169490) (lf 128656283091016) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (lf 128107132035271) (lf 8389501035)) (node (node (lf 1318945) (lf 3359091) (lf 1318945) (lf 1318945)) (lf 136901614280857) (lf 16040730831) (lf 132507192074449))) (node (node (node (lf 1122313) (lf 9482770504547611443392) (lf 1122313) (lf 1122313)) (node (lf 128104984289447) (lf 14630838362) (lf 128104984289447) (lf 128104984289447)) (lf 34638576148511) (lf 122610245001371)) (node (node (lf 99516339658901) (lf 3309863) (lf 99516339658901) (lf 99516339658901)) (node (lf 4228243495) (lf 16644374568) (lf 4228243495) (lf 4228243495)) (lf 5033730115) (lf 141302345375905)) (node (node (lf 120407194837147) (lf 3342673) (lf 120407194837147) (lf 120407194837147)) (node (lf 846777897163456660) (lf 138553095848026) (lf 846777897163456660) (lf 846777897163456660)) (lf 58829979639883) (lf 139104127639757)) (node (node (lf 123708011454621) (lf 3359103) (lf 123708011454621) (lf 123708011454621)) (lf 11584834534455804051498) (lf 101553901283135817486237712) (lf 679987))) (node (node (node (lf 1286277) (lf 3514795) (lf 1286277) (lf 1286277)) (node (lf 58827831877675) (lf 11275477032) (lf 58827831877675) (lf 58827831877675)) (lf 140200686117023) (lf 8389402701)) (node (node (lf 84023517546408279781031942) (lf 3375413) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 62125695688745) (lf 105565330604086) (lf 62125695688745) (lf 62125695688745)) (lf 630853) (lf 24025546790)) (node (node (lf 4093878293) (lf 3318163) (lf 4093878293) (lf 4093878293)) (node (lf 105015642742935) (lf 139654889193596) (lf 105015642742935) (lf 105015642742935)) (lf 1679437) (lf 69826572574767)) (node (node (lf 11476983971) (lf 10201636888) (lf 11476983971) (lf 11476983971)) (lf 35738222026781) (lf 745555) (lf 1153058409375531192)))) (node (node (node (node (lf 1204357) (lf 140754603065566) (lf 1204357) (lf 1204357)) (node (lf 30239321546787) (lf 15704563818) (lf 30239321546787) (lf 30239321546787)) (lf 103916399665325) (lf 12617996332616565440534)) (node (node (lf 270353) (lf 3522835) (lf 270353) (lf 270353)) (node (lf 3020251173) (lf 16912449553) (lf 3020251173) (lf 3020251173)) (lf 11806208975238779568176) (lf 105785658228184424664121374)) (node (node (lf 10330428896601853558792) (lf 3277119) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 7084346957107568115856) (lf 109964048269376) (lf 7084346957107568115856) (lf 7084346957107568115856)) (lf 927851487757353094) (lf 130307900137643)) (node (node (lf 6375858207) (lf 3391851) (lf 6375858207) (lf 6375858207)) (lf 101717107974297) (lf 5436465223) (lf 1974385))) (node (node (node (lf 1220741) (lf 141304224751857) (lf 1220741) (lf 1220741)) (node (lf 819750800901554310) (lf 12080701492) (lf 819750800901554310) (lf 819750800901554310)) (lf 9298023808193998979228) (lf 123709622395033)) (node (node (lf 10403111059) (lf 3211553) (lf 10403111059) (lf 10403111059)) (node (lf 12684992677) (lf 138548666662936) (lf 12684992677) (lf 12684992677)) (lf 141300197728433) (lf 140202699579551)) (node (node (lf 7969822190145161560200) (lf 3408201) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 33538661834789) (lf 139651399532616) (lf 33538661834789) (lf 33538661834789)) (lf 128107668906181) (lf 68726792478765)) (node (node (lf 35736342732825) (lf 3506547) (lf 35736342732825) (lf 35736342732825)) (lf 136901614182553) (lf 14966972615) (lf 132507057856689))) (node (node (node (lf 79791760605864921497911300) (lf 3195139) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 101716705222793) (lf 15704580202) (lf 101716705222793) (lf 101716705222793)) (lf 69823216672815) (lf 14698496154)) (node (node (lf 1237015) (lf 3457321) (lf 1237015) (lf 1237015)) (node (lf 11879702699) (lf 102266661453876) (lf 11879702699) (lf 11879702699)) (lf 11880072519325024026691) (lf 1153045214564843680)) (node (node (lf 102815008776339) (lf 3473749) (lf 102815008776339) (lf 102815008776339)) (node (lf 34638441930775) (lf 16644833376) (lf 34638441930775) (lf 34638441930775)) (lf 120410416455883) (lf 1135039063399416012)) (node (node (lf 8265006124671624773776) (lf 3473791) (lf 8265006124671624773776) (lf 8265006124671624773776)) (lf 11584834533905444192282) (lf 132505178595533) (lf 2072757))) (node (node (node (lf 1679533) (lf 3211529) (lf 1679533) (lf 1679533)) (node (lf 10994736874783114616866) (lf 12215001142) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 140200551866543) (lf 12839492374438240419868)) (node (node (lf 100615985504407) (lf 3506485) (lf 100615985504407) (lf 100615985504407)) (node (lf 62126769446957) (lf 123157516910646) (lf 62126769446957) (lf 62126769446957)) (lf 112163408068740) (lf 136905372803241)) (node (node (lf 10537361557) (lf 3440993) (lf 10537361557) (lf 10537361557)) (lf 855785096552431766) (lf 7315497035) (lf 69826438324303)) (node (node (lf 2751766563) (lf 12080685108) (lf 2751766563) (lf 2751766563)) (lf 68723570860085) (lf 5839151171) (lf 17249050861)))) (node (node (node (node (lf 1335431) (lf 1153061708313116862) (lf 1335431) (lf 1335431)) (node (lf 3691323431) (lf 2031749) (lf 3691323431) (lf 3691323431)) (lf 139100906021021) (lf 122060287959238)) (node (node (lf 1319057) (lf 3277079) (lf 1319057) (lf 1319057)) (node (lf 4094042157) (lf 92369177608216) (lf 4094042157) (lf 4094042157)) (lf 11806208974138999439392) (lf 123710025195679)) (node (node (lf 101715631349911) (lf 3440961) (lf 101715631349911) (lf 101715631349911)) (node (lf 3959857203) (lf 128655746220096) (lf 3959857203) (lf 3959857203)) (lf 44535120437257) (lf 1071986469458493610)) (node (node (lf 14966595743) (lf 3178861) (lf 14966595743) (lf 14966595743)) (lf 136902151184567) (lf 6375989323) (lf 1657386792662171728))) (node (node (node (lf 73735) (lf 141304224686273) (lf 73735) (lf 73735)) (node (lf 89462576903014139050622984) (lf 12483354682) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (lf 35738356244511) (lf 1117012018962432152)) (node (node (lf 1677893651) (lf 3178789) (lf 1677893651) (lf 1677893651)) (node (lf 1433647) (lf 102265856147496) (lf 1433647) (lf 1433647)) (lf 7121298999747529801888) (lf 6510338129)) (node (node (lf 50031738724379) (lf 3539273) (lf 50031738724379) (lf 50031738724379)) (node (lf 31339638464533) (lf 131955757547606) (lf 31339638464533) (lf 31339638464533)) (lf 7969930299079227113608) (lf 68727060930637)) (node (node (lf 87046200935750735069642768) (lf 3187075) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (lf 34638710399027) (lf 1712209) (lf 141303419314353))) (node (node (node (lf 7379454313395251101828) (lf 3260675) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 8560118009301034123428) (lf 2031751) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 106115691405495) (lf 745549)) (node (node (lf 47830836387863) (lf 3244331) (lf 47830836387863) (lf 47830836387863)) (node (lf 11745452199) (lf 119858847760436) (lf 11745452199) (lf 11745452199)) (lf 111063963566275) (lf 23891640388)) (node (node (lf 837756402579759250) (lf 3408215) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 30239992635415) (lf 16644915306) (lf 30239992635415) (lf 30239992635415)) (lf 129207314784459) (lf 1135039063399170220)) (node (node (lf 2885984291) (lf 1105925) (lf 2885984291) (lf 2885984291)) (lf 104466222637226) (lf 123709085556937) (lf 17249018041))) (node (node (node (lf 1302673) (lf 3195149) (lf 1302673) (lf 1302673)) (node (lf 102815948431523) (lf 13422960712) (lf 102815948431523) (lf 102815948431523)) (lf 7084410014100092207262) (lf 53332690001999)) (node (node (lf 118209782145171) (lf 3424567) (lf 118209782145171) (lf 118209782145171)) (node (lf 91882494649641645491191824) (lf 138550679928886) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (lf 4899528771) (lf 136355549880488)) (node (node (lf 12684861589) (lf 3391845) (lf 12684861589) (lf 12684861589)) (lf 31339772813353) (lf 630853) (lf 140203907735787)) (node (node (lf 3557105701) (lf 12483338298) (lf 3557105701) (lf 3557105701)) (lf 35738221977629) (lf 680005) (lf 140754468831420)))) (node (node (node (node (lf 1597603) (lf 141304359002337) (lf 1597603) (lf 1597603)) (node (lf 3691372583) (lf 17046741118) (lf 3691372583) (lf 3691372583)) (lf 139101174472877) (lf 122060220711062)) (node (node (lf 1543675923) (lf 3473689) (lf 1543675923) (lf 1543675923)) (node (lf 7315365933) (lf 105563317338136) (lf 7315365933) (lf 7315365933)) (lf 106115691389089) (lf 140202833862863)) (node (node (lf 119309428007063) (lf 3359043) (lf 119309428007063) (lf 119309428007063)) (node (lf 3691405347) (lf 139650862661696) (lf 3691405347) (lf 3691405347)) (lf 1477224663142154248) (lf 7584194667)) (node (node (lf 12819095703) (lf 3408241) (lf 12819095703) (lf 12819095703)) (lf 106115288703145) (lf 7449862223) (lf 1657386792661942320))) (node (node (node (lf 1122439) (lf 141303956119745) (lf 1122439) (lf 1122439)) (node (lf 10920724719606218129416) (lf 13422878792) (lf 10920724719606218129416) (lf 10920724719606218129416)) (lf 69823350956087) (lf 6376087579)) (node (node (lf 3556974613) (lf 3326245) (lf 3556974613) (lf 3556974613)) (node (lf 7449485359) (lf 119858042454056) (lf 7449485359) (lf 7449485359)) (lf 9445602264933327044768) (lf 141302345490641)) (node (node (lf 10404224882845128286226) (lf 3293515) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 11363446580124630417428) (lf 123159932829786) (lf 11363446580124630417428) (lf 11363446580124630417428)) (lf 8560262142083443753096) (lf 110016824881924623630434348)) (node (node (lf 123705863954585) (lf 3416479) (lf 123705863954585) (lf 123705863954585)) (lf 33539064487963) (lf 62127843418185) (lf 8892402629997261095088))) (node (node (node (lf 630829) (lf 3350935) (lf 630829) (lf 630829)) (node (lf 8560118009301034107016) (lf 17046757502) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 106115691372719) (lf 8389353501)) (node (node (lf 47832446984211) (lf 3178801) (lf 47832446984211) (lf 47832446984211)) (node (lf 16040452263) (lf 16644472884) (lf 16040452263) (lf 16040452263)) (lf 565315) (lf 195720318058532)) (node (node (lf 4093878299) (lf 3539287) (lf 4093878299) (lf 4093878299)) (node (lf 11437233557518980268054) (lf 138554572243056) (lf 11437233557518980268054) (lf 11437233557518980268054)) (lf 129207314768067) (lf 8523751535)) (node (node (lf 3422904355) (lf 1187845) (lf 3422904355) (lf 3422904355)) (lf 104466155389082) (lf 8265082710607389065360) (lf 141303956185305))) (node (node (node (lf 1433735) (lf 3326221) (lf 1433735) (lf 1433735)) (node (lf 129204361715875) (lf 14630920282) (lf 129204361715875) (lf 129204361715875)) (lf 9371810785588483047582) (lf 69825498701855)) (node (node (lf 7896026205551422750854) (lf 3277113) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 132503030849709) (lf 117660227125306) (lf 132503030849709) (lf 132503030849709)) (lf 5302181955) (lf 61030211084331)) (node (node (lf 2214846487) (lf 3539301) (lf 2214846487) (lf 2214846487)) (lf 31339772715033) (lf 13758980293) (lf 140203907735727)) (node (node (lf 99517145063587) (lf 13422862408) (lf 99517145063587) (lf 99517145063587)) (lf 68723570810925) (lf 186922480205844) (lf 210015244632126))))) (node (node (node (node (node (lf 548883) (lf 141304358887615) (lf 548883) (lf 548883)) (node (lf 810742502000967812) (lf 15033171973) (lf 810742502000967812) (lf 810742502000967812)) (lf 106115557187757) (lf 1540282755446358038)) (node (node (lf 927837191354318982) (lf 3293455) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 1053944578930204834) (lf 16107315312) (lf 1053944578930204834) (lf 1053944578930204834)) (lf 35738356162593) (lf 69825364418639)) (node (node (lf 31338296188951) (lf 3522875) (lf 31338296188951) (lf 31338296188951)) (node (lf 132503030833321) (lf 16644522042) (lf 132503030833321) (lf 132503030833321)) (lf 118210990497987) (lf 1630362445917274154)) (node (node (lf 6375596059) (lf 3506535) (lf 6375596059) (lf 6375596059)) (lf 11511056563710617518104) (lf 1062963875027697860) (lf 1080995317913600174))) (node (node (node (lf 303109) (lf 141304358904033) (lf 303109) (lf 303109)) (node (lf 100617059360931) (lf 11274616839) (lf 100617059360931) (lf 100617059360931)) (lf 9298023808194401697964) (lf 119311441666201)) (node (node (lf 82814444134824463330082835) (lf 3244315) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 11879686309) (lf 128653061865496) (lf 11879686309) (lf 11879686309)) (lf 106115557171377) (lf 140202699612367)) (node (node (lf 7969822190145161576596) (lf 3227975) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 1482805) (lf 131954818023496) (lf 1482805) (lf 1482805)) (lf 114912455614601) (lf 7315742797)) (node (node (lf 35736342749209) (lf 3391859) (lf 35736342749209) (lf 35736342749209)) (lf 106115288604825) (lf 13893198023) (lf 132507192074417))) (node (node (node (lf 40134926082057) (lf 9482761497348356702400) (lf 40134926082057) (lf 40134926082057)) (node (lf 128105521160359) (lf 15033171975) (lf 128105521160359) (lf 128105521160359)) (lf 69823216705591) (lf 14899962058)) (node (node (lf 702645114753925252) (lf 3375401) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 7449468967) (lf 138549740404776) (lf 7449468967) (lf 7449468967)) (lf 5570601027) (lf 1153045214564909264)) (node (node (lf 102814874558611) (lf 3375445) (lf 102814874558611) (lf 102814874558611)) (node (lf 1499191) (lf 139652607492186) (lf 1499191) (lf 1499191)) (lf 58829979607107) (lf 139104127639725)) (node (node (lf 123708011454617) (lf 3383707) (lf 123708011454617) (lf 123708011454617)) (lf 11584834534455804051482) (lf 101553901350691461298487312) (lf 24830951474))) (node (node (node (lf 1417349) (lf 3547567) (lf 1417349) (lf 1417349)) (node (lf 58827831894059) (lf 12080021521) (lf 58827831894059) (lf 58827831894059)) (lf 105015911309487) (lf 8389402653)) (node (node (lf 87421443301523) (lf 3391797) (lf 87421443301523) (lf 87421443301523)) (node (lf 62126769446959) (lf 109963377180726) (lf 62126769446959) (lf 62126769446959)) (lf 112713432342723) (lf 196819963920422)) (node (node (lf 237589) (lf 3342687) (lf 237589) (lf 237589)) (lf 104465954168998) (lf 5436448843) (lf 8523735147)) (node (node (lf 93469629776035) (lf 11274616837) (lf 93469629776035) (lf 93469629776035)) (lf 68723839311931) (lf 680003) (lf 2072701)))) (node (node (node (node (lf 1335429) (lf 140754603065534) (lf 1335429) (lf 1335429)) (node (lf 2751782947) (lf 16107044869) (lf 2751782947) (lf 2751782947)) (lf 103916399665309) (lf 122610110881943)) (node (node (lf 401425) (lf 3162391) (lf 401425) (lf 401425)) (node (lf 4094009387) (lf 16912621692) (lf 4094009387) (lf 4094009387)) (lf 11806208975238779568160) (lf 123710025195735)) (node (node (lf 10330428900450345598984) (lf 3350935) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 8855234388183685070992) (lf 117660629778496) (lf 8855234388183685070992) (lf 8855234388183685070992)) (lf 963883583311200390) (lf 131407411765419)) (node (node (lf 10805829787) (lf 3441003) (lf 10805829787) (lf 10805829787)) (lf 136901614297269) (lf 6376005711) (lf 62129856946257))) (node (node (node (lf 1351813) (lf 141304224751841) (lf 1351813) (lf 1351813)) (node (lf 1384489) (lf 12214255623) (lf 1384489) (lf 1384489)) (lf 1564735) (lf 136904298930329)) (node (node (lf 84672462880915) (lf 3277089) (lf 84672462880915) (lf 84672462880915)) (node (lf 15906218149) (lf 139648178307096) (lf 15906218149) (lf 15906218149)) (lf 141300197728417) (lf 8265145767599913156766)) (node (node (lf 1269787) (lf 3424585) (lf 1269787) (lf 1269787)) (node (lf 33538661834773) (lf 119861129461846) (lf 33538661834773) (lf 33538661834773)) (lf 128106595131529) (lf 8389533805)) (node (node (lf 53330676293661) (lf 3539315) (lf 53330676293661) (lf 53330676293661)) (lf 7084382990303170461848) (lf 16040714439) (lf 141303419347153))) (node (node (node (lf 110512261243017) (lf 3219847) (lf 110512261243017) (lf 110512261243017)) (node (lf 128105521225897) (lf 16107044871) (lf 128105521225897) (lf 128105521225897)) (lf 69823216672799) (lf 122060489179290)) (node (node (lf 30238247673875) (lf 3522857) (lf 30238247673875) (lf 30238247673875)) (node (lf 11879702695) (lf 105565196386356) (lf 11879702695) (lf 11879702695)) (lf 13356277955) (lf 9445746397715736690848)) (node (node (lf 120407194820755) (lf 3490133) (lf 120407194820755) (lf 120407194820755)) (node (lf 31339772698647) (lf 138553498501216) (lf 31339772698647) (lf 31339772698647)) (lf 129206509478091) (lf 1135039063399415980)) (node (node (lf 8265006124671624741008) (lf 3506559) (lf 8265006124671624741008) (lf 8265006124671624741008)) (lf 105016045559963) (lf 123709085573321) (lf 16913465524))) (node (node (node (lf 918828892453732484) (lf 3227913) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 10994736881380318609451) (lf 12482723857) (lf 10994736881380318609451) (lf 10994736881380318609451)) (lf 140200551866527) (lf 1826911)) (node (node (lf 118208171548823) (lf 3522869) (lf 118208171548823) (lf 118208171548823)) (node (lf 62126769446953) (lf 128655075131446) (lf 62126769446953) (lf 62126769446953)) (lf 112163609419908) (lf 132506789159081)) (node (node (lf 12684861595) (lf 3490145) (lf 12684861595) (lf 12684861595)) (lf 104465886920854) (lf 5436448837) (lf 69826438324271)) (node (node (lf 3557072931) (lf 12214255621) (lf 3557072931) (lf 3557072931)) (lf 68723570860077) (lf 5839151123) (lf 17249050813)))) (node (node (node (node (lf 1597575) (lf 140203706269886) (lf 1597575) (lf 1597575)) (node (lf 30239724199971) (lf 16912449541) (lf 30239724199971) (lf 30239724199971)) (lf 106115557138605) (lf 122060287959190)) (node (node (lf 1450129) (lf 3375385) (lf 1450129) (lf 1450129)) (node (lf 7315267629) (lf 98966247473176) (lf 7315267629) (lf 7315267629)) (lf 106115691421881) (lf 123710025162959)) (node (node (lf 119307817394327) (lf 3473729) (lf 119307817394327) (lf 119307817394327)) (node (lf 3557187619) (lf 131954281152576) (lf 3557187619) (lf 3557187619)) (lf 1477224663142154308) (lf 129758144315562)) (node (node (lf 10671579287) (lf 3342701) (lf 10671579287) (lf 10671579287)) (lf 101717107875993) (lf 7449731147) (lf 1657386792662171696))) (node (node (node (lf 188423) (lf 141304224555201) (lf 188423) (lf 188423)) (node (lf 10920724719606218145828) (lf 12885426183) (lf 10920724719606218145828) (lf 10920724719606218145828)) (lf 69823350956091) (lf 1117015867454455960)) (node (node (lf 1946329107) (lf 3195173) (lf 1946329107) (lf 1946329107)) (node (lf 3288719403) (lf 105564391079976) (lf 3288719403) (lf 3288719403)) (lf 9445602264933595545776) (lf 6510338081)) (node (node (lf 32437673615379) (lf 3162443) (lf 32437673615379) (lf 32437673615379)) (node (lf 93089501971846011145191444) (lf 16644751446) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (lf 8560226109437932765320) (lf 68727060930605)) (node (node (lf 87046201075363972919820304) (lf 3219847) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (lf 34638710399019) (lf 53331750412361) (lf 132506789224625))) (node (node (node (lf 237573) (lf 3285391) (lf 237573) (lf 237573)) (node (lf 8560081976655523119240) (lf 16912449543) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 106115691405487) (lf 1024091)) (node (node (lf 47832447000599) (lf 3260715) (lf 47832447000599) (lf 47832447000599)) (node (lf 12819226795) (lf 123157382692916) (lf 12819226795) (lf 12819226795)) (lf 1613893) (lf 23891640356)) (node (node (lf 981871590655615122) (lf 3424599) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 34638307581975) (lf 138554169589866) (lf 34638307581975) (lf 34638307581975)) (lf 120410416439491) (lf 1957999)) (node (node (lf 3422855203) (lf 1089543) (lf 3422855203) (lf 3422855203)) (lf 104466222637210) (lf 132505178579145) (lf 16712016089))) (node (node (node (lf 1433745) (lf 3244301) (lf 1433745) (lf 1433745)) (node (lf 129204227498147) (lf 14362001425) (lf 129204227498147) (lf 129204227498147)) (lf 9371810785588751548590) (lf 69825498701911)) (node (node (lf 118209782210711) (lf 3473719) (lf 118209782210711) (lf 118209782210711)) (node (lf 91882494649641645356941328) (lf 139650191573046) (lf 91882494649641645356941328) (lf 91882494649641645356941328)) (lf 47834058006599) (lf 131957033337000)) (node (node (lf 846764701413228692) (lf 3424613) (lf 846764701413228692) (lf 846764701413228692)) (lf 31339772813337) (lf 7315497029) (lf 132507192090831)) (node (node (lf 3557138469) (lf 12885426181) (lf 3557138469) (lf 3557138469)) (lf 68723839311925) (lf 679957) (lf 2089087)))) (node (node (node (node (lf 873787397950718084) (lf 141304359002305) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 88858040197222780681601030) (lf 1187847) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 139101174472861) (lf 123709622509769)) (node (node (lf 1812111379) (lf 3490073) (lf 1812111379) (lf 1812111379)) (node (lf 11879686315) (lf 109961363914776) (lf 11879686315) (lf 11879686315)) (lf 141300197744825) (lf 140202833862815)) (node (node (lf 101715631349897) (lf 3391811) (lf 101715631349897) (lf 101715631349897)) (node (lf 3691405331) (lf 117661166649416) (lf 3691405331) (lf 3691405331)) (lf 1477224663142137864) (lf 68727060930667)) (node (node (lf 14966579351) (lf 3441009) (lf 14966579351) (lf 14966579351)) (lf 136902151184565) (lf 14027448523) (lf 1657386792527724592))) (node (node (node (lf 1237127) (lf 141303419248833) (lf 1237127) (lf 1237127)) (node (lf 128104447402149) (lf 14362001415) (lf 128104447402149) (lf 128104447402149)) (lf 69823350956079) (lf 6107586587)) (node (node (lf 3557007381) (lf 3211559) (lf 3557007381) (lf 3557007381)) (node (lf 3154468903) (lf 123156577386536) (lf 3154468903) (lf 3154468903)) (lf 9445602263833815416992) (lf 123710025113761)) (node (node (lf 10404368998033204142098) (lf 3342667) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 11363464594523139899412) (lf 128657491050586) (lf 11363464594523139899412) (lf 11363464594523139899412)) (lf 1663051) (lf 139104396091627)) (node (node (lf 123708011454623) (lf 3441021) (lf 123708011454623) (lf 123708011454623)) (lf 33539064422427) (lf 62128917192781) (lf 9445818464107209818288))) (node (node (node (lf 9887797121271134814212) (lf 3416479) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 1400875) (lf 10200743953) (lf 1400875) (lf 1400875)) (lf 106115691372703) (lf 794701)) (node (node (lf 47832447049751) (lf 3211569) (lf 47832447049751) (lf 47832447049751)) (node (lf 16040583343) (lf 138550545711156) (lf 16040583343) (lf 16040583343)) (lf 5167980613) (lf 24025874502)) (node (node (lf 237595) (lf 3490139) (lf 237595) (lf 237595)) (node (lf 11437260579666835849238) (lf 139654083887216) (lf 11437260579666835849238) (lf 11437260579666835849238)) (lf 981897982156300482) (lf 7584211023)) (node (node (lf 10699336765825203077155) (lf 1089553) (lf 10699336765825203077155) (lf 10699336765825203077155)) (lf 1548349) (lf 8855378520966094717072) (lf 141303956185273))) (node (node (node (lf 1695879) (lf 3162383) (lf 1695879) (lf 1695879)) (node (lf 129205167055019) (lf 15033171985) (lf 129205167055019) (lf 129205167055019)) (lf 9371806279240076607646) (lf 69825364451415)) (node (node (lf 1253401) (lf 3309881) (lf 1253401) (lf 1253401)) (node (lf 106114751783081) (lf 119859250413626) (lf 106114751783081) (lf 106114751783081)) (lf 5839052867) (lf 59930564976683)) (node (node (lf 4228128799) (lf 3359079) (lf 4228128799) (lf 4228128799)) (lf 35737953542185) (lf 15906480331) (lf 140203773485263)) (node (node (lf 99517413531813) (lf 14362001413) (lf 99517413531813) (lf 99517413531813)) (lf 68723570810909) (lf 1761367) (lf 210015244501054))))))
set_option maxRecDepth 524288 in
private def p2460740 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x9c0128a130f92285c3e589eb188b310c1fb8340988723b4432894f1879310611c89e6987f2714434899b0f2d30f60148025186d30ee2e987be98730f5c4f94c378bc617f2618c38f06d1233643188cc98531f1c47289c7134926ee35084898ab6193a001c489085e27fc0668a13137627dc00189ef18070e541b440038006041c0c180cd06a6300a611c7c91833198450b4c0393ee10bc02b89db004e009400089d31806286c223844d027a228c452884b109e22ac44081b700e61dc433d87cb13d60cf4608c8e510d227143fd4c03804e00940118c23104a281c60889e70f96300c4f54c11834a0ea425e830b141e30643f28625182130663788c11982227ea4ddc9ff019a06c450389bb1846286a4ddc18300ae00044e98437087a04f407288a5136e2242447c9bd137512264ff8a130006041c0c180cd00ae00044e98c2913de039444788911126212c427885311562294441813d027e12244f38027004a008c3e589eb062a300e19e8be591ce217c46482388913015c4ed8027004a274c60c8a1b091227dc0db867317ca27ac18a833d11ca21a44e288030ee2300a5f2c9dd13aa276c4e98be5183e089422f80870b1201cc3b98803138a21a44a38be3805200945f1448998320ecc0138025090206c45038c3113d6122461ac029004e3002619c8390ffa1d745074c318c420e645f28369044a11ec34d861698330e646118a07036230644fb4c2f97062392616c6b70ffd30a66148313184930ae42f89809853009c012835911e221a44728c27867a30963e589ea9847188460d4c218cde185a60fc38906d130762ed86ce98371a6430b4c1988c20da219bc30b097d000e06683370006035c4f789e70416284c60bc39906d5300e3b9807291df219c47748c387520c2c12d48578d46204220ec41d00dd000e19b89e70416041c0c180cd00ae276c001800113a6300c4f780e5111e224444a884b109e215c45588a5118604f410f82c5057e305c4f5831514260e645fd836d11ca21a448089c5078a0f844fb81b708c21adc3ff8a1a982f0e2c1b54c03820e0d546018a12982b17f4609c865129d304601480270046170428f892d181f217c4ba86d8981b17f44bc89a31299302e2fe833d129e30264b888ec980f26f44a44c058b821d7428f87fd17e624aa601c029004e00943e589eb067a300636c8bf7975223aa5fac4f10c392fce4e389c497df1a8c30e48c189f21b7a1dfc9b111810cde1df820b020e060c066805713b6009c011800113a62fdc06b89ef14260cdc11e88c7119221a442f89c511ce2fcc4f9813d17de22941b78589109e10bc2358881143601cc16387fc97e72f945fd89ea89130c5419e4337841627bc5fa82b917ca27ac02b89db0002274c24480731102213c452813d062a2fcc19b8bff878a2ff64348900891316245f7848913e52fbe5fe836e891316245ff89f70912121c5f289eb062a0cdc4e38bee97ff27744ea839506da117c22e808697fb27744ea846908ce021a5fbc3bf0416041c0c180cd00ae009c011800113a608544f780e51122224c4278853114a220c09e8a1317ca27ac5fd88e710be23245fb823c97f70c545fcc027004a0cf25fbc20b17ca27ac18a89db13a60ae40398bf3066e21a45f78bf5885e121c1b6839513ed2fce17181a507be12241f689f7142e0e5441884be97df0b8c0d28901138a0f141ef848913ee0e545f784be97e31f142fe4bef904a20ec50d8a0f0ec61ff2499c86512652f8628086050b3a1b7a5efc803124f255c46bc9b313950f0e4d88926877f060c15f8bdf077e0f0c1058107019a015c00088d7027e08544f78be113fe17ac19b8bed90d226943e34be789f6146a19bc027004a239419b8be713d52f864f782bf0416033402c89db004e0094001800113a617fc07288911126213c42988d3110609b4039876914262f944f5833711ca239c434885f12fe24b45f68be113f52fb63128beb8c322fa627886de97c717942fe4be18052008c5f148d7857e082c066805913b6000c4e988a51152213c42b88811122235c039826d17c227ac10a89ef17cf284c5f2c38f06d52f860838027004a0cdc472886912fe08545f04be38a36163428f4be18002274c07285010ed21b7a5efc05900ae000c000813d04d62f764548bdb9332235a5ecc31507da0ce25ebc31306ea085419e86e517ab23945e9c9c712fd2f4627186d8979f17943e34bcd856e09aa5e1c5af17852f2e38e870297931c943804bc78e4a2dcc3808bc59372262e4e3898a97870b7c0434bc1904220322bfc57f054a01ba5dfc57f0c992ef63bd8bbb903620325dcc0df01ba2dc25dbc3590dc22ed647b8bb3934626125d8c46f0d5a205a5d7c1530c952eb626e86d497571b545d4c86312f12e9e06b835a974b08541ac4ba389f62c8a5d0c80b07ad2e7e42f88e706752e764348946973723945c0c86917012e1600581f717092e6620a8b7e972f1c4c38c82b10afe01ba5cac2db03cd2e4e4408b9180be2e3e4278874971b1d6437048499092002a5c5c55d0e2d2e2605f8b8780162e1602f8849136a21ca5c1c9c711e12e064bf86de96ff1d1c3a2806e96fb156c5bdc6a70c8d2de620283d696ef111c3fe4b758e5e2dce1fb87ea96e3086c10e8b6f801601cc42689b711012db6440807296d721844df4b6989a21c425b3c0f10c31) (q (ReplayFast.packedGroup 6 0x31c6406881108ca2f0a635cc6b1646188458f4c6b8c4a18ac5984c5f8706011c0884c5d8ce62d0a291c6170a461872622c191033a12ea621c5ab0b3e1f0240ac4630efa2052620c461102130d61d381c7025530ce31686ce985b0c2c25b4c238f860b4c3dc4c1b83fa301611082589263088c1b54869934624c242fc6970a12186a3f0c43d0ff90006509885f077225e4431894d000230f44ff434d84160daa000c0cd0002278c3f083711846281c1dc897310d227146388617183627bc3378a1b069a1ffa3f0c62913fe1f8461e48e797e626e242fca130002278c3e589eb11ce27fc42f8c0513ee033401380250f9230f450b894f10ca23b419e8bd9062627cc63a89ee980b009c01287c9142e0fdc61a834093cf1dd45e048e78f9627ac00089e3019a009c012862911ce31c44f78313186a0cf2473c00113c61f2c4f5885f804e00941cd83ad13de279c189833d11ce217c464802700463012613c9c712e5309621e87fe9833249c3024c0b9366255a4a9c9c712a5301610a823897eb0bbc11e4be397a625ca4edc97912c71ff443189cc88a301cc228890d910a2664486490189f61b7a000c001142516462c78590866f0e7419b4889936a258a42ec2ff09690d5e4b3800380e621744444001819a000c00080d713de0d5c1b88c2513ee31d44f98c7310d224043e589eb0f920c541b48a17085e274e1f683c690af31e43fd485392fe271c49543578002035c06683568d73178c605435793de1f2c4f5835713ee0e5463a89f3062a310c61343578f9627ac01380250f92311450b400193fe033400083570d711f864a6886312f20ee235cc37118e227bc3e5837713d514660148023180900064ff800106af18843f0423591d20f1c4308904800308d44ff80cd0052009c0128023000227dc3e58c7b13d627bc1898853143614641ab833d11ce23b442f886511322324496894f0222310463589fb140e1ae428f48538f9627ac63d89ef0626009c012833d11da21944a78be314061a8c30b45198f9627ac63d89ef062600940118c2711ca239c476886910be21944e28899129e04446358c2d140d000611a89ff019a146421780011436306c503865110ae280a000c0cd13fe14640c4842f0001146628c8a1b18361f866118a068a33009c0128c5d140e1f2c3e48c6b13d6285c4a783f710ca23b41a0423593fe033428c82350c421f84503885313ee20c460c4853885e198450b8819143610f41b489ee846b30cc11a8a1b104620645fa42358a32062421789ff019a00064ed800113a610f421f89ef01ca30c41b4889306de27ac1cc88530416279c44182348a331464619c9f7107a20c45facc19140d14664ff80cd005200940118c330c42189450389fb0362044444d889d10c2218c4b689310cc2285c4168a0f0b821aec28c866f17e930ce01280231866286c4118819140e285c0d881111136218448a8c5e986727fc0668c5d140e31ac4a38869138a30ca62ec025004606c40888c5d112d31fe0a983dc98fb0b641ea48cf90ce233a63dc39518e108d611a8072919726cc4654c7997e625ca11ac23510d2271461088c78ee21fea11ac027004a008c46388e5046a120c1a04c03938a21a43a5c9730db1000e0018a12877300a401386d8827b1d243e140578e921d2a001c003027a035c4f780cd00ae10bc61889eb0772300c4fb4c3996d623a21dcc42f025e0e0445283df077230e202bc0cd0306000c09e80d713de015c1b88c2513ee31d44f98c7310d226943e589eb062a178c3e34c778eba1b7a639c94718790ef63ae86e080af04bc01280230222226442f88e70f9627ac45283df00ae31cc50d40578046009408887cb13d6229444c885f11ce009c02b89f7072a31d44f983bd067931d622a836898e731cc4f983bd184d31ce23583d680af008c0128111112e21a44e2889b10c2245402b849297f719dc3ff405780ae276c00089d30ffe1ff4343867f057a311a4b4cbf312d122960138025004604441a0884f929222621a9c20b06dd04f65098057030600044e98353068e0394448884f114a04fc09e89ff000603345fd837118e218843288a0698e327744ea86170c320dac1b481a10b5a31b616d8086984b0e046124bfb804a008c088889910be239c5fd8c2486ab252448943538006009401189ef06aa0d341a98c6c8b2316443fd490992121002620c027004631c43f283a9188131c601380230de231024a4c9bd11cd0d560018025004625241a7835518db044444c885f11ce31b2637c61f0c2d31b66138a1298d72f8c5018c5b8d1e185a613c027004a309a628c92d12eb26f44ba474b8e9601ba4a4c0031291227e4b8889e929325241bb8c5b13d5252601480250046044444b889910d2217c478894918a131a646b87fc98cf1d743fe4c658d322042631c7670dd1318647889c71221317e24783f71849228e4da88a298bb21a44e28c210ffd316e3e58a1298b3068423e4c578ffe16743fe4c5197e20d62623c073027e2204083c9b71149000e0c181070006311c6288a071846284a62ac72f0dad312e62588e498a7102c1eb4c5180ae276c00086b3036e22ac42588a3027a284c6288a17004e310c3e58bd913d5314601380250f9a27ac18a8c430679313e302859b0ff531363b187fa989721a44e287fe98930c2c25e44898d221222623c003020e) (ReplayFast.packedGroup 6 0x31e01680c6819300b4064430f812e0c3a186c0970619072604a81c8839f02540e74051807a0142029c03d00a52f361458bcc839702540e54bc380862f0a07cc03f01f103ee01f80fa8457010411540fd807e03f2065c02d01950c4604b8310841300bc10441cd812a0732116c041045908a6020822889db00c427644e9806213a2277c03109dd081e0178206840700bc1014205805e0812100c02f0401366604a8d989b6700b46d94d5f8afa357a214c031085137ee31086149bf30a7c1884df783620e042474df580da10b246bc7c711ae200a6f9c04f025537c62ad86469bdf172429a4ded8d9a1b1c0e38634938b27143fe49a7937a269a6f5c1c1097d37a62d885a30f81379e3dd85a50f85379628987949bc7013c29d4de186ee2e9a4c8c9a31321377e30f8614931b013c09648e98e1a1932440c33910eb26cc474472d937a2632395c16b09710ffe333876d00e622044db887507fe1cb4395805e9bbb066c1eb4ddb8bb21b326ecc0b30215375e3a0874300dd375613c83d490ff21fc0394dd3854a0a126e8c66f0b6a1aea1ffc7eb07fe0ff4332805e85930b2416383589b9f113c6e6c67d0ffd372e05d83ff067537260b3833a90f7017c4b2887a9b8f19fc2f586049b8b1c7c3f546c38d861f0a6e1c7bb0b061f026e0c195097936fe0e284ba909b21340054dbd85e22e3e02f8b8f11bd36ee13f83d49b730f7c1ea4db78eba332a4abc9b312ae181a6dac6f10c621f926d9c0ab02da03226d8c1e3040d36be0f283d49b5b013c318812a9b57013c29e4da991ce1faa6d3c757102d243610d86e088a71d7c3b08073121a114a6d2c6f10c4a1f926d1c7670ff5368614083d49b3f141c30c4d9d87be12da6cdc6a3102d364e2788d929b33063c0b581ca9b2f069435d4d9582d60f5a6c9c5b50a6936463978d889a271e544bfcd1312fd363e37887e49b1b20fc2ed87c09b1716d429d4d898f2e1fac447899c9b0f082c066836c8e9f0f741ea816f172d1d363a6806d0e9d260e4d989830dc1361618d8447078d360e5bb87fd1b0310dc572447980d601a43a8447788f2020423b4d7f889e35f634487fe9af734545bb4d79930a1ff2634cc69130535de55f8b4b16a22c041778437091935d633a86bb0b1a1812212c06b00da10926b9c5c10eb21c7c3ca4d7188be03b41b44d6f96060f9c58a4d6d8b0617726b5c3790636328e2188358934f269c3e349a5938e26946514c5198a2146a6a6c2151a9a1b7a636c04118d935a63be846d101d359e180877d0f81359618a831315c52f3e2718bab97562f3a6b0c1f51ac2309a6b1ca55010d33966518ce519bd30ae27d87c718561b7a43fc9b510fd2eae5d589aa9ac32fdc19c4d5f89a215826aec6df1ab72f8c36a4d598f8e339430240e180e6038444289991129355e21788169aab0c5419c4d53819a18226a8c46b06dd353e69e86049a9b2ed41ac4d4b83d21b5a4a5c9b3129525de4d9897692c7264421b8962913726cc44d4985930a27326a4c48f18c20d6a497c9b3125d351e3b38d009a8b26fc47a835a91f7246c47d4d438e5e32226a0c7570e2534fe27886149a7b2ecc4ac4d3b8eba34e63e387fb11af235c4d44d3798ee33dc3ff4d35885e0d9a699c9cd0f3a26864d189a09a6313ec604c5c10a2d253e4a78c09067534be21b87fc9a5b1c7436b4d2b8eba13ec60c87fa9a53035c1bd8cdf087a33a41ad4d2786b62ee41ac4883910601ca692c4fb1a4718144ac89859346261436f4d218eae1efa68fc81f188125be4b8896e978b2f143814d1d8e5e1b5268dc395097934660f282849a2f270c47783389a2b1e544e2c9c51a27271c4cd4d118eb21b7a687c313067134363cb8757101d309e0fa86d691e3309c4784d0b8eae1fea430c98310c234264e587fa9a0f1e243884d058e361b52681c0bd0679340610a86e099ff08543e386e1185730ac4d34cfd887a309467dc35919f3272c47ac9b311e933de4e58cf59366260a679c1f5067233c65fb8bd099df03c41c9812a99db03c40954ceb87c20f1a674c95b12e223e2673cca306b2269c4de88f299cb25544de89a697eb07d45fa4ce383ea1b62670c4f10a692196432895b0c0d337e06b860699b7336c19d4cdd85de1e5a66dc95311c933663ad87fa92f31d5c406486390c625e45e841a983521aea439c05f0a9224dc4394cd79912138c606491993a2123c433c867123133564b986d699a71d9c36f4cd18eb6332a667c9bf199b21844bb86d6999719dc3fd4cc996d632925cec5e5179e17f45ce89a4998f0c6c1ad4cc584621e5a5b5cb6b12ed330e2e08794998313ec3724cbf8ece1b8265ec389097d32ee3ab86e09973138436a4cb781ae32d6218835a996708543724cb18cc632be2f385e9170d32b63938cab89ca1b52654c35b021e329e47889c7112d329639287ea99470c6c3e34ca18e3a1b520d6c1ad0176042a64fc00b117e21364db884c97272e4c0394c9d81ae182264dc8530a2d3266189835a992f1c24381856d0a91325605d833a986f02f461b4c9387c2123a648c7c91515323e439805e991b19bc3664c8b86322122644c4e30da9212e60686d49093212c4244c8789f61812642c315190702f419d4937936a24da214c4d10afa13b2213c42900d2109a640c33d067e0dc41ef84be883b107c20e4c7b87220d9a639c1c50d95))) (q (ReplayFast.packedGroup 6 0x2e0c5fe835b059202841e34e37862a3a8419d80b914a62a241648ebb11e50b261ad82c91c6e038a75dc903078e311c1e24eb98c72229c3ff8eb7886e2c62453cb19139621d4750831517f2274443389c9120610dc1f08ea5078e0f146aa833b03aa02e409f8a53114e3ad675688509d671d7458b4bdd827e2f741364eb187560e5454c4eaf841632fa756c5e711653aae05e8df706aa0cea754c2770e253a9e2f186069d4b0f840d5848e9d47178c4594ea1862a0fac6e44e2793a2219c4e48903139621d418a843707c20f1c1e2833b091a027c09f82b71c4d3a7e0ca84ba9d3b005c00980409d37041c469826d0796027c09f4e99808e147a74bc7310b7e1e5236ec1f50db9311e1618c469d2b16a46af4e939d1e0f1a748cadf0f922b72747c90713a13a363e48b629d172fb44a34e898cc6197c5c84e5d862a3972743c5f90db13a163288b449d070c547194e818eba2dda73fc8a1131139f6434889c9cf730bc5124e7989e231da73bc7c9168539867308aaa9ceb2d0c739c5e5116539c62f385e9109139be36c85f9067939b607881269cd717cc4284e698e7a017c4cb4e6781e2185a732c213041e2dba72acac51caa2d6a731c2ef091939861c98e5f81e20da272ec3e91cb707c419c4e59926e323a72bc86713a133e66fc844706ea085467c8e249cab0bbc1bf848c9ca7111c1ad4d398ece34e2728c9c90ff5393e3918b909c9b112c2248b929c970c6c7194e499c662fea723c0cd06d1391609d8b869c87170428e4e418122023435d4a7d94fa005c0098015124538b67168e3f969a19445a14e3191ca28924eac2ef13a938b671686511c6138f63e48ac69c771ca44de4e398892038271bc893110538d66fc8e33934e2722718c7c9169d38be0d9885b115d38b63e48b449c570c544d34e2990a224ea625c43718962892713c10716d928961f08a249c4b0c6c1ac4e238b4616b429d4e2185021d3a70fc5bf0b762e4a70ec72515dd386e0cd81569c3306540e54e1785b20b740f34e158502375c3894e139bae1c424f0c0850b521c644f082829c23010c01f86189c0336047004e0f886e111c5724d818ffe37e46c04e0d8daa382e3928b589c1337e45788cd915dd381e3ac87009c0b066c0aa4e038e4a1b52700caf9184a2b8a6ffc72f0e4a2d4a6fcc4470ffd36c65648cb315ed318604086b098a701fc03d86b094bb067c07d4a59833e03f252ac759169129460498054949b2934559837b152929361c283791531018e00c82d50506018c0094a4994522b2a522caa301ae2baa520c0f506d128f64918653135128e61f6872f145228d661c87ea946301ac0aa4a2d8e2227843aa420183c60802514c1f517b1289618a837f144307d419c4a0588620de424649e18e220a9438c49d983620e1424a4201854208024eac31b08620de410a8359138f318424649bd83e61b5a00fca11003d26c650089b0935f27e44d749ad93e226b24d5ca19135526a650489a8934728544d14999943a26624b8ca0d12e125964fe896492bf27b44af495b93ca256a49ec9e9127924e64fa89389247281449149b788aa314a043c9e1010d24864ef8920807b00ac01e403393ae00ca487c021121d26d60178db093670b346fc405580560152028c02b00a1014e01580528097022c025404981160122026c08b0099012e01a804a809300d4024404d806a0132043c9d9010d005e00b8086802b005404340138026021a00fca51003d26c6520801e935f28e400f49ad9462007a4d5ca59003d26a6524801e9347295400f499994ba007a4b8ca4d003d259651e801e92bf28b400f495b944a007a49eca29003d24e651a801e9247291400f49219442007a03ec07d003d01ee03d801e8087010c00f40418082007a01ec03d003d00ce019801e921f275400f407f80fe007a01fc03f003d017e487805e8017243c00548bd921e22f2039c96500e521664b28858923f259449e487192ca21c243cc99910f1216e4cc885a90ab266442a48519362214245cc9b11171224e4d8889290df26c44374325936e0c9248dc9b71271234e4db88d2916f26dc45b48d1936a2342459c9b3116522364d9888c899b26f426641df937a077a053c9bd014d240e4de8902910f271c44348859236221243ec91b10f9241e48d89069143246c450488b92e2222a48ec97112bd238e4b8895a8597268c16547c7935e1f1a46dc9ad0f8d22ce4d487c6916326ac3e344cd923e1332446c9210999222e49184cc910f2474266432591c60c92165c8db0595077e45881de910b22cc0ef40a79116029a43ec88d014d01ce443807290f32214039405f90fa017a43bc87700bd216e43c805e8017216c005485990b2002a42ac85500152146428800a88a71d742294bb9806e2ee25b8c03916e131c60218c70835b0e040d64dfd8eb224026dac3ad1b6936b61d68dac9ae30e4c6b8481590522052639c83718e5038e01b80e285eb023c17a42f3811e0bca17bc08f05ed06ce04681b2836f02340db41b5811a06d2178c08f05e107e601381f881cb00dc072421f8072087a281c03b0a05170e04885c28097008c0254049804601222e3c0910b8d171604885c4809b008c0264db1854236c26fcc0971bf135b604c8d6c8a1f010c287450d80861432275c03109d5015601e80548bbb02642ee45e1813217822efc0990bbd) (q (ReplayFast.packedGroup 6 0x98a782c8e70ffd3c0e0c180a1027d3c060c2809e9dff005449e4efd802a268a777c3151ddd3b6e5b587ea9bb32e446ec8b6c9c5f1d9c5aa41f183e20cfa0d9c8ad16da06cc2dbc5b70d75376633d85910cca38bc35d48a58892111c22583150cf619dc35b887916da2294454889517220a441e5813f1db6376277dc0f102513be628f8a729def23b444f810c813f0c5472e833b10b6027c77ac8a9027d313e1318c4f1dcb19845a84c4f862a098c627866115022afc5a68ee51dea0dd41bf838315da2c4c5528edd1662178c3448e330ffd3bd677a87ff1d22272a77ac31507da061c1e38e9112093b965a68abf150218e418a8ef51dca0dd41bf838315da2c4c5528edd1662178c3b98e330ff93b9653f8a07062a0fb43b98ee50ff93bd65a68abf150229fc5038a470c720c54778837506fe0e0c5768b13154a3b7459885e31c66291c5038a7f07da315c43f8ef30fd619a4335873b191d3bce18a8ee29de30c541f68eed18ae3b964e589c910ea240c7508e5d078e19a477288a3191d3bb618a83ed10f221fc4548eed0fd619a43358c8f1ddf39741488bff97fe2392776c315137e26e443a8bfd1dca0f1a775c0bf067d3ba63148e669dcb0c54750833b017204fa627c263085e112c2238449086e38b43308a81157e2bb45898c4f07062a9476e8ee49dcf2ecc4584ee59662178c576831507da19a43358ee3154a2c4c1ca8a81141229fc5038a470fd6329439d8b49191e21fc2c4836906ce35c407486b10c8e157401f822700293b8e45989be989f2c4c55f831507da313c55280bd0676239447789c30fd619a43358ed107da0c5419d88ed113e2c4c1ca8a7f140e28e439d8b4b172222b40db8c5f164631ac770c6eb0fc9313e55f8a8114fe281c52383ed14522394477895317e6270c3f586690cd61cec647887f1dba2cc42f18687189d30663438c19118d3b7e0f78e489d2321d45144e2d8cc22d32131c2631d21365e191884890ab138c28d42e98cee3a9a131c26310aa2d3a083c37f07c210dc18a88e511da25245fe8bf31826244c1e383c50ffa1ffc247848d030e0b0c2ce815b05d221fc5b680031156323c0838967036a04fc34580bd0bde15d42fe48558f922d32131c3151c5a098c5638b6510aa2ab41c18d97163610dc7624d9783ea365a724c5e70bd221326cbc0bd062a0e0c5b08d97067623b444f88e517e623ac4668e4917f61ffc59c866f0d6e317c0858b2b019a189430b4edb81420392724c383085e111c57a839506ce0da410580cd0216069425e82e3046d365e0fa83e907be02f41c18a17151a295c18a833d11ca23b45f9896f1b2e1ffc3fe867d0cf61dcc75d4d97942e2a3452b842f0896111c2248af51d760e5433d85911b2e12e242acac7151e0c5442a837106ea0dfc57a8b6116363b7459c86770bc639242f18315085e0da40668ec29c73112c71c4855958e0c545b08855163610dc5128e8d91ca25245f98bfb0ffe2ce433786290c2e30840788af490ab2b1c0fa8e8d10aa3552746cb6107560c54472894917e63a3459c85e31db62fea746c3ab151e18a47468edd18422bd242acb6107562a3c18a88551db63b7c59c86291dba2bd44d38c2191e627241ad87ff019a308276fce8317f53b761d586291da93b6e21784471d1a2bd459c83690cee033471589550c0d215631c8ac716c20fac1d58a8f142e2a3452b83150bc6179c2f48b390c523a3476a8af510aa25cc4728e6e90ab2e0c5fe8bf306b21ffc3fe8dcf041a19ec42a4ed59ae203c430b836906d61a8422e801504513a3621784471cbe2bd2131ce2d04c63a32762c3e11d5539862f18b3a99ab2c742188af697d72fb466a42638f922b1413183710f920dd41bf838316323b145798aab03ea39843ff89cb15163b6c59b80f11cbe2fac22e845f0eae3b5276dc7ff1db3272c76bc3151d452fae67a897701e22fac5e88b2897d7189c5f54e61951619bc33b8e61166e117422f80f10c3a185c5e1862716523b4c4e587fd1dab0dac1148767002a07945aa855b0e313b4e4bb8bd09d8b2aac5798315085e39841b480cd01e22cdc2f18ec38c0e3b064d389549d73138c2fe4e618cee397c59b42638f923ae45628ec5085e112c223844903ea3b0473088c703ea3b0473087fb0c723b0c13188e49da3178c5f6426397fa2a245298b6d020e220c50983151d76016c1f48bed0bce17a409f885104c60f2a730caf31512294c50983150cde19ec33b8b371cc223ac4728ba917fa3aec1f4864b025e0f2c1488c269cc30c5419e80bd1cc13b3e3ae8b5a9d9b0d6c5794ec583ea3b043ff87fd0cde19ec33e8ec49d9704bc3254ec98e36309a763c2bd058e08da762ca8914a6284c18a86630cbe192c0978ec311ca2ff41e383cd07d20b0c5c94ec39512294c5098e5d1aaa3a241ef8b6d0fea1dbc3b28b550e7e2d6a760c315139627244bb88751cde38aa42ac85510a222a4441813f05860f3275fc7f50c963af61ef812f078d3aee7448b6c9d731f2458c87c9158a0c541f08eb90e36358275cc315086e0f8475586390f922b1445387fd0eae3ae433b867b0cfa19bc75d8d5511ca25245fe8913078e0f14247848d025e056c161808d05c60bbc1748b5b1426294c5558b371c6e1efc43f8af3191e193c07885650b3e148c2ee4ebb8f9207d45624e37862a294c5448e3711ca) (ReplayFast.packedGroup 6 0x331648a8913122221d44818bf31cba35541e38f35078920b61f08e628b7f20dc5b045bb83b209b2172cb1907c23952119c76505ca16ea0d9c1b315ae198411943e587de1cdc3f543e3877a1cbc66286d684c70bd414b83ef0fd508ce0d98ae115ae2ac41318adf1ea620c44168acf15b610dc17782330cde19dc56983e315a217041f285bb9a661ff21f2c82d15b61d7457043e38c4a1854278875d0ffa272c67a8c7684672ac45678ad707c62b3c56b843705de1ffc4e88867139a26844e48903139633d44bb8a67145627ac3ae8f4d1a6e3a5c1de8cdd0f3a08cc39986d9098616ec0d5849107ca323c7388849064622ca2ddc5bb0426387c73283e502660c8c1e343e3886e1ffc4e689a115620bbc1f185c10eba1e721f1c4370ffe27444338ab105de124c0d5848d07c60f947aa89cd1342272c4658a67145627ac3ae879d0b7e387c5c8886d0096084c11d4f55870a06c42494f5383662b727a8c2151c493d3e39987969e9b083c3704f0d89a215f42744235886e3c320d9c1b31dca08d27a5c7eb1e9326fc7a1c977184d08d60d98b650f9208d26bbc86f10ed317627d8c478c0a311c28b423596c606ce131823503662afc6bb8b4f18ba20ec7a18b129e4f3c9c0da4f43940e29fc5238657020e289262ec1b304c608d46bb8b4f16963174633cc6707da27244478f429e8f21d419d4c5d84c608d40d98d7716962d3c55f8f470cde3d245528f4b137e317476b8b3098bb18a462e42eb8cd219ac1758e4c9e9719bc2238aed07da29fc5038a470fd619a433587371c9a3ba43438b309e930e0c51c4f47836608d41318d77169e3d144dc8bf31c6d07c618a83ed1e5e111c334866b1c9a07c405c8e391d4d3d161f68f438e5e1faa1f4c87b11b20fb418a83e89e770fb447288ef17e6270c3fd87eb0ec619a433587371c993cb6224844b1e2239347968e9a9aef2afc53f8a47062a0ecc418882d16262d2c21b83e106fe35dc48a8913122221d44818bf31cba35541e383c50ffe3cd662b87fd03d6061c1618f2196da1d6c79041b38cc206ca779c31513722ff41e282c3078e26fc43a8e8d10f22db44548ef30bd2392409f81eb1dd53cbe1c18c829e0307d419f4ec590ea320a1f4cbd91e020fa24c2c77109f2261446342eb85d61cdc3cb4e8d804a009c19f4e27811e1e7267cc0911c3d311e4a9892a87d30f2c0f5826c84230e0476241b3846a38f411a831504c61f2452b8a8d03662c6c21b83e106fe3b145568c4b0ce619f433d867716723a341f486291d422bd47138b771842240c62341b390762d7450b8a8d14ae3cd44e5889b19ea06cc3378677167233e45958f2f155a0fa457a837504213cbe05e86b718bd33e641d8b5d0c4a39e430a41b3939e25bc4e689a11392272c60588f50902285c5468a57062a3cbc55683ab0eba33e45288b2b0b82197c3ce86bb0cc60b9417581a5172206cc225817d1d4e2ce4314812b01e23cec57a4cf987560c543188f4319f22bd469b84f1134e178c5b38b389e8733d4217844715ea3d147a18b389e8b03c41b6820b07793d0e6058e471d4d3cf62f186049e5f272c43a831507063cba79ac83b16ba3cf479a8aad07d23a0457a4f3590762d7463380bd070619dc59c867b0cde20ec5ae8a17151a295c18a87f91e223d0c59585c11e693d0e312861503ea13c47a0c33d1e7f23ac5d98c769e7b20ec71b8b5c9e770dd41ad4f39924a140a79bc5c10f393cd679a85c1133e1e741758e889e6b21d44978f2909be3a62794c383192a39745c848a7886e1ffa1f4c66f0cee229a0f8c31507d207c2453cee916710d367948646846b38b45a6823504c62b145b088a706ea0dfc1c18af3163220d45558b19062a2d6c3ae89cb19ea27241a68b370bc6269a453c23513920c544538b431e3317944d348a784c608d418a8ac516c2272c4538f311512294c50982111e322bca108c67b0cfa21d472e88f5062a111c1ac82111d75229e5628639114e20d45ad89cb19ea0c5467c875d15e63cc4555834d1db22cda1a6c39301e20d343704f338bc638aa798c9cb10ea3cbe05e81f506793cb62de87210f293cae023851a9e53066c3264f2790f222ba792c5710d753c8e11383669d9f1e543ce829705e1390e01d80351c8628ea11ac235169931762238e6715d9311e18a833b078e0f1405c8187188d08d6131823518ba3b3a11ac263046a3b3a71bc75d0ff508d656282351c6d22962bc8b90846b2a241c1867b0cfa19bc31c831516c2284c529864b025e22943fe8ec5163220d45ad876516da3a241f482351cb922965298a130cbe198c1c186b50cf61fe47888eb71d1220d41f48e5d16b623ac47288ed05d626845fe889f114a1e6a790c8d304d938de31c8f19151219dc33d867d16c2284c5298af3088e0dd45bb8e3707c20fa458c8e89106a2db43b28b5a9e3319dc3378aab166e03c478c86469e3f134c2d3850c992b0c541f58c949d8b0c547624ecf8ff61ffc21b8b61163220d47674f1d87963c6e12f87129e33185c30e84d30b4e3c5e313850c9e2b185c0788aaa989f2ab454e88351551098e1318c4f1e1d3c4e1f787eb05220f12788c44b08922db2729c31b1ca53c3e3308ad69e1b06c42474a6994d2004c00b801512bd3c2e5b6873917213c260f9873b0dad3c1e3308f08989f313c1318f071e13195c59e4f078cc2)))) (q (q (ReplayFast.packedGroup 6 0x284c35986830cfe3c4443f8b371156187c3118b291556137c61c8e6c85cb1fe45448a5314260fb418a82e5137e27044dc887513422ff45ec833b1cba07ac7978ea1155618b43118b29166e1a1c79643e58d0e2cda172c43708962a245298a1307da0c5435987eb07ca1cd4736866b0d0e216c59b88af0c3e188c0db8b29155602f4797884f18bd08ce33783e905ca0e0c1ba8aab15e608cc33f86b884672d6c1ba8af307062aac5448a530cde0fb47338b370d121a1c119865b93722fcc77987fc846739541c18aab038e2a245298a1307da1fac1f287350d9216d43358b9104650b961f48b5b1512294c50983ed062a0b9434186850c7a26fc4dc887517fa2fcc5ec8e5d078a3d943fe81eb1e4118f6342868307da0c541f2863d0cb619741e38b91120e2db44e88f6485cb2d6c5448a5314260b944ab89b885cb2d6c5448a5314260fb418a87eb0e6a19ac4ab891111ca0b9419d8f2f01622aac0e3809f030e1a240c583c7166e24142fc88f51d99027e1f683151de2027c7498f6492af0fb418a8bfd17e60f1c7b28c57030e3bb21f4c3e916b60e0c5558c831372111c579866f062a399c4ab4c8387ca111c5798a8914a6284c3378c830d0e1ae67338b3687d32d6c5448a5314260fb418a86b911ca23bc5fe89c30fd60f9439a871f1c722d0c34183e89c73111c57984491512294c50a8a130cde19ac6418c8f0d0e234459b8c5b0c2a191c32580f509a604bc01f83cb03a209b235cc3ed0d7226e418a833b016210dc58c844715e63cbc55581c70bf2255e7688b368d7339742238af31512294c509866f07da0c543f58ea10e6a39343438b371e5e3c520f8c5bf07da0c540d98eb71daa2d6c5098a8903e21ffc4e589c910ea302c44789030fd60f941e283c70e6a1c7c0af8c8f11463a341c18aab0c462cdc74d8f031d4d07c65448a53142607c41c18aab0c5a188c5948b370bc61ae44e589c91816223c30284f71cd91ae679d85e3088e1fec3b18e3d1cda02e44df8e3912ad07c635c83ed062a07c47978b370c462aaa76ac5bf07da0c540d98b5b1daa1ffc4e589c912060f1c09786571686192c3478ea39d462cda76ac42f088e3b541b8838315e62aac1b480cd01e22cdc71b8f019396302c7534ed5888e0fb418a86b9067602c457981f11e5e2cdc55581c70bf13a360af831507da3a345ec81eb1512323c468826d00e2195c04f4e9b8bd622ca736c3e5190538f61f683151e01320e33586691c990fa632d865d1c9907c632b84491cba0c545fc83ed03e2272444789030fd62a2433586690e3e0fa20f8ca5315121fec3b18cd90892112c5ec81eb1cba0c545fc8f11190625540f84cc5920e270a641c31507da0cec4818ea11d351ae61f6831511ca23bc5fe8bf313861ffc3fd8cd90fd60f943ab876316aa1c6c39a8a1314a62a24726815f1e3917e61c98e6c8b7f16fc2fc8e3c8d170e0464145f98b7e0c540d985f90d161f2452b8a8d16ba2c6c21b83e106fe33122efc59f0bbd1a2e337831509021f245ae868b03ea1ae459c861509e239f45568383017a3d0273ec83d1cf91ae641e84810d1619bc34486870d720e0c5568e7d838e1b2a119cb6d1e2208ca35cc5e3107a0c5461481f5142e2a3452b8315067a3db405e8b6d1e222ab40e38f7104651a2e50b8a8d14ae1acc31786210c562ab459c8b2b1dae02f4344868713963d945b68879115e137c476889f18be058c0db44df817a0e0c7508f29036e16f426f8c5f1cfa3a621abc3570d1517e62df85f90f922d7435c8b1a9caf1b2c36885a30bbd1ae61bf8e568bf316fc18a81b30f9207d42fc862f0c4218ac5568b390d722caa2fcce63062a38dc4e589c912ee21d40fa8a8f134e1b642f185e50bf22ce45a2833d06e20e0c1ba8aad1daa2bd2696c1f51a591ae61c180bd09c61ae2769c5e51a71398e3e48b5c8b7f16fc5624e1f994234ce63c8cd88b7f16fc72a83151a653316662882c8b7f387c2df8b5b16c2294418a81b31da62ca47b48b371eba07d47318b550eb62f44679897313162fcc5e583b70ff9398e18a8f69166e2a2c50a866f1cc62d0c34285e50d0630a40fa8a8914a6284c18a833d1eda02f45b68f11155608cc0e386231ee316d43674f6f8f2208da7b6c3151cba3a845c88f531ed72ea44584e639cc6191c3668555038a10745bf87f49ed319bc2ff867f1686178c6f685b51cc62d543ad871d116226843ca4e639cc6191a7b3c035007207d411c4e278122389a7b2c4491ec71d943fe4f6189c632827afc1c7072612e2769cb2903ea38dc76989ca9ebb0e0c1ba8aab19de2bca73ac09501321b42677c1c70c4633ba70fce1f0b7e0c540d983b31cea19bc5ad8b611eba2cdc30f8f591686179430a84f11dce31da7aec66f03ea178c7af862d1eb93d7e0fa86cb038e3d7655583831eb702f4614833c9eb331cc7ab864b037e05540568c5a9e6700ec01b86089e631d6c3fe404b90fe21ac0254e758b7e2d6c18a81b31e622aac0e3862d1c6e272c4e48f33166e39d47abc68f0d953d5602f89449dd70c541f58eea9ea7139439886dc9e630e0c18a875d1e621fea2dfc315036616fc72a8d339d6e34cc5ad4f358c46399a75bce5516b62c6472bc437105a395c3ff4e638ab615542ef4e5586fe2c6270fcb5b1d6e1d743fe89d110ce0b92699ceb714a62a2458c82e507c2) (q (ReplayFast.packedGroup 6 0x3a4c1ad4ed19d821822766c9bf0fd5253e2f180bd129e17f2764c5db0a753ae6267850e9d6f176c3684eb5937e3a6e4bb86d49d27269c4794e9193021b82746cf6b184d39f61ad8b9f973e23ca151c3d705460f72229c313184e358410a897307ee2f4c5c186e106ba0d640c484529cdb0f9c4ea4e3d857e07641354d45887a0c4c6a28b729c7333746f2c975133934d67b58d2c99df0d6c131843b10fd333e0ca81c8990711ac1ea4c679ed61b5261cca81002a004c4d44c11862e22ca5fcc3f707020d040598b8583de2e125ecc3bd0ffa18061058d3489c30ff41f1c73b0fd50d4618b89a683e31cbc3ae83e30ff607c436f8d5d130233d4014857512ea223c4cf86d70fd6389c3ca81690532017c2c886b5128a138c2e141f18eba0f8c3fe8bd9085e1fec397803b03e21664270899f133a25dc67a888f0dae1b541dc83bd0fd6130c105857502d20a642de8bf9124a140c300835097f3082c0e9842f109a17a41a8c8b315120d441968a6b14ce27de1c783668b7b00ec5fc44e18eba0f8c3fd859903e200ec3fe8bd9031a1cbc713879510fe25042b886b50b850f8e3ae872f139627244e6897719ea223c4d086d70daa0ee41de83e30fd6389c3cb829903a615d415c8169172221ec46f88bb05e22dcc0fc41f18eba1cbc0f887fb139627344bb89a11bca1b520f8c75d03e2389c4cf89771a8507c633784fb0eba1cbc27087950f2e16f42da85c10772281c4ff897317522fcc4e087fd0fd6120c50989f70c4207c2270c03b0eba1cbc4cf899d133625dc4478bf30dae1b541dc87eb0ffa0a64270816917b22fe65c885ba8b7b00ec3ae872f0f2a1e5c2de85130daa25cc5d48bf313821ff43f58bd90b7605a414a8b9097b31d7439782c505760ef45c7c97f0f2d255e4158c648b7f065c07c45bb8b32109e0c68b6c84c70d6c162835c816702cc18c833a81770fdc1c0887512ee0d0419c80bb01660c5c36b86d90e721cec26d8b8680ab16fc3f38447085e07ac0d983b30b76109c41f805515e607d44ab8aab0c5a188c0e3839314a22ca425e84e3055210ac0ba8123019a098c3a5495787da0c544ab4a19802a005c01f4263966e178c594895309f6182202ac1eb03660ecc2df87e70b76109c41f8447085e39d457980550b7e07ac13181b280ab01545554735838e04b232dc683118d16ee2df83ed03d60c540d9865b12ae10dc223842f0b75196e2df8437088e10bc0f581b30b76098e1f6843708921e3418a8f2f1426294c5448b1911ca23bc131883f17e6270c2ed87eb0cd219ac39d86c71c9a19bc46345bb963220fc32d426387060fb418a88eb11ca23bc4668bfd13861fac2bc8a1315122ca402381f5194a1cec11c823d04c6237446f88d11722057c2dd83ca8cb72bcc7af8aaa8b7f10dc22381eb062a06cc2df87c915ea2c6c32d83df0e6a18bc310862b155a2ce459580bd1e5e178c4768c131d711cd641c83950fca1bac5288b2b03ea138c36c8cf312e60e0c5f68aad0bc633bc59c465b8f9220e42238af5086e2c6c1ca8a8f142e28645468a57085e0c5432d84b9096e06940e2830900de159405e87350c4218ac59c8b2b1dae317c4e5889912923ca478889e38d0e231a39ac0bd07060e543f286eb165607d462f884f067916fe0f581b30b7e1cd45b083df086e111c2178315106628545458af3163210742ec81f512ae2aac316862307262ca459b8ded06d2138c33780cd1d4e303c4aa495787063cbc4728bed0bc633cc59b861f165122be048808b1df11cd65b08437088e10bc18a883315e62c647af8aab070602f40fa833d11d62ea44198ec90fe916fe21b842f03d60c540d98a1515162d8458c88330b7e0f7c20e85d90e921b1c368866f0956071c3df8aab0eae304479745bf942a16fa02ac1c7072612f4154842b02ea1b4409685db00a91ae62ec86d08b7f20cc73a87f500ae07142df465b95ea2c6c556883f1ebd18f618487be8b7f12ec3d886d089bf1a3c7ac41eb8b7e027c56181eb18cd0bae0ea828d04d907ae1f6842f088e10dc5598ab7158a0e54561836704161cbc3f589bf19ea0ef204fc5bf0366027c17581ea84671cbc66787ea83e320f436341eb8466293c5078a8503e2137c3178aa9070607aa26fca85141e293c33781eb06fe0e0c58b8e7d155107ae1f6831509be26fc4dc887517fa2fcc5ec833b078a0f1c3fe8c5703d602e40c382c31d6a220a26fc3ed062a1fac334866b1dde2e4451488e517fa2fcc1e283c70ffa315c0c382c316d90fa6012802300022fe477b89e2846708cc175cf4505cb26fc4bb81f518a908ce1f68315141e2a1454381f10ffe272c4e48c0b111e240c3f58f13078e057c2bc885b11523a441bf838306ea2c5c5548af10cae2d047818edd1d4e2cd20f8ca85141e10bc2238449086e2bc458b8395107a0d9c10581f107062aa40e384bd09720b3c154830e83e307d41f68a2911d623bc46689c3046e1fac14b82630cd619a45c7409f8b7e0fb40d981f116b6294c544823305ca0bac04f83831556188c59b86890d0e196c7a242eb85ca2a245298a1307da0c5433f863d166e26fc31188751e5e2aaa04fc2e51512294c50983ed062a19ac334895711ca3cbc04f8aab0d12188c59b42e59512294c50987f907d20b941c18aab0c462cdc3438e6d1382268417543e9886e11242258a8914a6) (ReplayFast.packedGroup 6 0x3f0e149848c9f7b22141f9826e9f4302e443e4f6d8022003c0068fbc9a930c4c1b98ed4944309fc1ee49f18c2614d2289cd77009102767d0809c8593166436f409d8022003c00689ab1f6a019c03283270a263e84216809d143a0034008800f144226c434c8f6d13ca3524164851313f227c40338011001e0034217843112720f547e188169a93188c016802b037a03bc09242c993e20c4c28989f906e6003400780111f4226ac1fb8f6d13ca28844d886231a92027450e8699059204543658fcb9046268a164c6230022003c0068c5b0cae248a04ec51313f2003400780111f4226ac1fb8f6d13ca28844d8862313e20c4c1b989df13ae00b4015843d1f960d6c0668125034a123c48a891110ea2fcc19d87fd18ae3eb404e82c89f970fdc4ef89d7004223cc47a888f129224544e58b7306723f2424787ff0ffa315c14d857902c60af40c08b929f8f0b543894fc184fe1c6270dc2df08f928867e387c91441296613f846d07b928867e38fcb143a208c193851300ce0194008800f001a26ac2168a210a2627e44f880650022003c006842f086224e440883d70d26386a510c51313f20fdc7e38fcb143a208c008800f001a3db44f285ff0c5e3f041d6893d13e20c4c1b9802d0056288424781a5024a29643654a2187ee245443a8a209f9b0fdc21e831306e6272c4e8887511ea219c19c835904623f227e5c51313f227c421e8011001e00347b689e51f8e17fc3178fc1075a24f42f1831306e6085474983589f930fdc2464fc78022003c00689a29f8b0c4c1b9843b01be0d6a6e4c3f51b9113de34384f70c09324e1b9843119253f0e16c80870efe0a127e0c02d00560034094812d032203f27b6c011001e00347b689a29f7f1ffc62b83568b7721342dd4f6d8022003c0068f6d14123ef63e4866113553db64f88f6d1402035c189851313f20dcc008800f001a1f244d583f7017a39f466d833b0cde23944768b83113e0d6c085843d034a28747ddc8230d953db607f8011001e003431087c91356195c7b689229f531bac7d445138022003c0068a150a263e5a678c0bd19e13ee6008800f001a1bac7a04fb78c42185a748c50d0b421b1a68ec10d194e0d722fac2151d21144e007800d002228543e5895f0a2628744f883130bea25f44778d1d127a0dd40fa833d017a279439a8fb58cc2282268ec011001e00341d48fb11e8117d6007800d002228543e5895f0a2628742fa89e507563ecc4fe84e31ee627a47d88d1d003d1cd631787349f670eac008800f001a18c47a08ee190763b822fac9f1001e00340088a150f96257c2898a1d03e228442fa89e907523ec63768f768beb02f41bb831303ea0cf447285f517d93ebe3b6887e9f5b113c1ad818b0ffd3eae22780d306b53ea6018802b0bb6187c29e4fa785ba08b2200c4011217216c4854c2d906a30b27cbc7c913551cd61d587349cfb0044007800d0c4218bc3158a0112b627f451ec4e3129d1e6606b80bd1cf91cd6016802b0e69144e008800f001a1e647d089ab0a26118c23280870d4e1a7451e4513801a003c00885131f2e203a2cbc5971f4b13142a44fa391f60d727d0c011001e00347cfc7c913451e6628987989f3b12743654f9b81be181a3ccc00f001a00447cb880c8a270044007800d0a261e644d14f9182a23e443274f9982a2192a7c8c70f07b93e0e27d8c9c8f331194008800f001a2094408869f0d521f2451e89aa8a2727c43cc877d05b2118c16e8781141a3e0c7c8875700220034007801f13e2144c50a4f839f320044007800d0bca178c7c14f998022003c00688111f2f20944d14f9588b63e4e20583d49f230044007800d06363e4422d89389f1b116c4084799810e1dfc506800f045a0044006877b003e16ac2d8875713e2019450a88250f3220447c6845b02a91e66412881108b627d418d85138e3a00ac0178f8b1166269c63389e9133e26041d486df04b21bc412989fd05c6144c3cc4f918022003c006831b062624e44f68f8f880a0f527c6c011001e003432785e512453e2e3ac8cfe9d4b0b4c1874dcd886a3a92225c44b1b9931c640f8c7082c3124c0b0848c9f1320744064f8782d2058c2474f858c4e185a7c1c9b10d46248a2efc1c70d961b3431685de9f031a4c4084f7f844a11741b643d98e1a0f627bec43d06b117d64ef89d7004219a433585f50daa1b6439d81ed195d3dde015802f1eed3dee34e8bbc9ef31a7c0434d49805a00ac0968129034a03346a44f7786160972690c77d0ef6021a47bce71116a07e211dc2151c4a23cc47b8975119a21a45d986d50476147c370871b05c616d46904cf183ea33c419e4f7580ce00ac017825904ba0b3c1884f7383ea2f425c7c2ef042a2e3c3704f718022003c00686ed19c624f277dc02d00563bea7b6c68f0c9616fc62d4a35946a0cea502c2ef14093dae46d88e31939336e2f180bd19b6337a7b4c1f505de333448a848c9ebf116c7aec82510213d6637280d51cc93d060f8801e9e770044007800d0dda1bac49e8cf313f93cb627284dd170d3c86016802b03763c7607681229e2b143430e4ef983ee1b5a77bc06b00d21d4a779c6091de334f43724eef90a61472776c21501ae13ec0238c9d12b2257446688a111f608ec087848706bd3b76375853c884713fc2808b6e88431084211806e9daf26043724ed58862))) (q (ReplayFast.packedGroup 6 0xb46868a1d08c20da4017800d142a1bc47ba8db51b4a3bea686cd0d0022003c0068e7d1e81210642082289cfb3434017802d142a3b843158fb49a1b0044007800d1f3e26aa017c011001e003401789a293fb11844ab484185ba3f1a39ac4b9096a1ed442041238bd639f2017c02f005a048c7b68a088247003c00680110f96257c4fe8735107a256c27180bd024625ec60985fd0bca178c49189b10d1e1884748861482470044006800f0f96257c2718f711fee007a017c9fd005a0044007800d142a1f2c4af802f127a048c41d87e509c63db450487350c42256c50080bd0bc617f44a68ba919c5048e006800f002200b40178065003e0044007800d127a1f2c4af809d02461f244d58a3903e224e450e8455101e3f8c1b3402f813a00ac008800f001a00bc7d8825d003e0b8c09187c913561cbc0f88d43143a25d4230899d1a193d763b387fc89b7136c36c4f3b93ae008418c8317109100b6008800f001a00b44d14f21813a11a423380869cfb19fc3034d53813a0044007800d019a03c47f2895a97f306c408545918b22171a5ecc86b009127a66e48c8e89e718b429a402d8022003c0068f971eda2824007800d002227e403289e9143a00b441c8f40805b01944fc8f6d141227a450e8011001e003401689650c563ee43f2402d80ca27e47b68a0913d22874007800d00221f2c4af83f713be275c01084e3005a39f431786210f8a256c50080bd0bfa251c4a689511296254c43488ef137e13dc5ba84e10cd219ac02f8bf9128a13cc4f2c5c70a2d00b6271800f001a00443e5895f07ee00b401587e503e228447b88f3b12e625ec3e28953182617f405e89e517b204a47fa8d53140127a6007800d00221f2c4af83f710463c844fa83151cfa1f9479d801f14722dd44f489bf12ee350c7d94f21813a11ac407836710220b747bc4efb94ba2042506c09d085e11ac10889f4906311045c9448990362042091c011001e00344188825135607c450e4065824626fc4dc8c0b19ea2fcc50a84891df6019439a8a0c9df70dc47bb8fff143a27a47ae86f11ffa27f2506c371141a01925eccefb01391226007800d00220dc409189bf142a1f2c4af809d13722fcc67a8c0b12b60e0c1c089e9135e3ec4790801f17b22872091c371013a0044007800d142a1f2c4af8489130227240918a1d1fda256c1c1838113d226bc7d8801f17b31d745ec4fed8246287424489c91302255450a8371013a0044007800d1eee10bc032873514122fec4d88efb8c523bea506ca0d14110196007800d00220dc43e5895f013a0194016802b13f20dfc4f490051fd93dde007800d00220dc43e5895f013a0da41b380cd01e2082c50082e914121cd44fc837f13d240041de86ed1421048e2448955001e00340088371142a1f2c4af8f7713f20dfc1c089e913ca048c7ae8ffd1f671bc44b24123813a0194016802b08e63fb41b281231f6604a27f6c067005600bc12982590dda3fb27fec09d06d20d9c06680f1041628042f18ff989f63bca7bbc48912aa0dc450a809d08c220941b480cd1e4203c47fe8a009e4302741b8846106ce0da4412800f001a00443e5895f00ca256c1c189e9044a3d7412284bd032203ec0e580870d5637ec2d788128913003c006801106e228543e5895f013a122450e8f77135e118441283691e42256c1c189e91ff2067c4084f21813a0dc40078011001a3ddc4d7846106ce20947908ff9101e401e0078fe29ff302741b8800f002200347bb89af08c20d9c41282251022203c2d880869eef003c006801106e21f2c4af837f070227a44f28ff91eea1f943e4862f1f6a26aa244c00f001a00441b88a150f96257c04e8065005a00ac0178f77091227e41bf838113d227947fc8259200b0d94091812903263ece31781cc89133ddc007800d002228543e5895f013a019422a845d08be27d40aa80870f9226ac1f68ca50cc2195c4b88a090912248a7bbc00f001a004450a87cb12be3ddc49e837f070607d44d789e51f2e25d47d98bd113f93dde04e8a1506e20d9c1b48011001e00347fc82251eee007c0f88f969eef003c006801106e21f2c4af809d1eee27e41c089e50f9203b44d5808716e61c6c392865712e2248c801c55b0eee1c42800c5e3006200ac008800f001a0ba43048a0909e213ec4b2862b0a713d761b8809d06d203347ae8a011ffa3dd64108f749ebb02741b88367044a0da4007800d00221f2c4af80f101ee256c04383810d563d744d74fff86e202741b480cd001e003400887cb12be0dfc1c189af13ca1cd40788a0914020ba450e88251ffb3a9c7fdc66f10213fe6008800d001e25d437686f1003e27f47fbcd431f2d283604e8f2100ca0044007800d085e118422a845d143a055404387ff17f61ff433989b1124626ec3b38a0c9feb0274008800f001a13c427d89b11fe703c431186189fe3191c2d887109fdf1dfc353881682ff05fc0c087fe9fdb0b441884feb902e1e8c4084fe981e2188c62d4fe785b608a27f2c1b1017a042a7f1c2dd04513f8617783f71b113dd64128f749fbf0e4c0e384b49fbb08a41b74fdb831a11427ecc2c50572123204ec011001e003404e89a29faf0c7c2f489a69fab1f344d547938f261252646c1a519193de634e8f78813b02743e589ec9fa7178c3378c869cb70fcc72d4fd188da0f527e7c3f30672) (q (ReplayFast.packedGroup 6 0x1860308a711cea20f454540619516025c549808919222a3c04c80950c5e1b2433787cb00ee01d403c8a6900c20e6c1d68a6d14ca024e7e68c2480c302540498061025a04ac05480c888430b9c21047378e6e0bb43cb482f8c5e2a2a044c0891526025e8048c91151e026404a8fe50d9902268048e750132025c04a8d2b150e1b343378fff0ff61d5c3e08a8b105e298450f808913ba18ac3768a7514ca08d427d85ed12553ffe4178099012a4024366866f1cea178c4e58c0b151618ac7ff4d2b951620bc8048e750bc6026404a862b0d9a29d43378d2aa0170dec05e83f706262e7c802500999222a3c5458823152620e40f88a869f3f1d9422687fc92cf000c4b3868c94f303543448606905f29e45458f9f107220bc543500787ce1faa2c7c58f0b3a1e52802c43d174d40062ae86469fff321c53a4ffd8f121c4a3c9c7930d753fde14b848c9feb0dbc12383689bef10bc6fb4fef834e123a7f6c15307b53f9e39286d69fcb01dc03a80790cc2195c540869314f93f8e2f18d249fab19dc4304fcb975227045ba482f905e208c54781f115253f1e0a9864c9f73170427187951bca1b527dac3751ac13ece27d84e30c0a1b547d8c97512a93ea618a83831ac13e7e3108e749f2f0c6c7734f79934e23cc5d34f77825a04ac05480fc9d7314ec75c853c9ec70c2c3dd4f59883e287279dc41107a93cae38e870080cb01941b54f2185021c5a207c40d081e01ba5cac70b055e2e543a74b8185763d8a2f6cbd312a62e04302860b0ee217b42f78f589e2f10240a581769df70c645c34e6b8be239aa763c16b02ad3a764bb86d89d231ce465c4e7d88ca2042710c463101d385653680150026005c4d64e13906a0c2c3e1417f8ffa315c0bf82bd16d9328e58d8b0919462bd2708c5db107e1b426ebca61002a005c009895a9ba30c4c6ac4da786260dcc1ac4d5395a22b6c56984fb1a461d6456c4d2195622b2c56d8acf13aa2b32686cf5115f910861768b92801b00342104a19801a2862646c00d1d39317e0068e1498a70034710407d801a01f2606c00d18a52e660068e1280f7003403d403f801a00fa03fc00d00fd01060068040972f00347084043801a010a3a7c00d0e9d2e160068dd680af003402b441d801a10722bfc00d0afd01be006806e96ff00345cb4a1d801a2dfa50ac00d1731284605e81b1005628360888e8910da0132229c37508a5282633f87fa940305bc0aa42a185420a0a4fcc1710975109e2c7842693eb1a24220880093db139426e8b8493bf18242cc86068fc71b5c4de87e293af084c76386e092d7181c646810a92470694366491783e61f8e0f68b8686a7178c2fe81f5010e137419e8341063205a436b8851053a21da04ec00d008200fc1898315135a354449c408783de0c5c19e406787220db2032cfe706d1003e05e800e806318ac770402d8dda1f92010c81b101d00460cb80fa801f138c6068f72801b00b404e8011001e00340108399134500ae1f981f706810086008800f001a268c0108a010bc6019c5048011001e003449e8e7d13f200b4032809d071e0e6c4af895b017a06c4043889912aa25ac62f89650056198433b89ab143a283440c8ffa805700b4018802b0c0a1aec27885b50a6a1f8c29b40678022003c006893d1cfa27e40168065013a28541c7839b12be256c05e8066846b13ec2718f2a80cf07d4018802b0022003c00687c90fb626ac1fb834111d62ea46138bd10e5e259450885db1db90086008800f001a00b404e80651cfa248c0338a1d004228243478fe91df60044006800f12b624f44fc895f0762188430b8615017a03342788087113226040868c77008e28447d489648043019c50e809d0022003c006893d1cfa27e40168065006200ac010875d14223cec4af8a150736256c0d880bd010e22644b58d5318be259431286171ba23b72010c02d013a0044007800d1df6008449183530d423c8473e8011001e00340168065013a08d41cd89a286a7019c50e809d005a0d4c21783630c3a13c46bc4353813a0044007800d1cfa00b40328353010a08a41b780f1122d0d4e04e8011001e003473e802d00ca0d4c48bcefb04690d4e04e801101e2399c78b861c846b003c006801112be027449e89f912b602f404388991302354c083c3530dc1021e0fa89751292309c36c8341067a0a741fa8e9080cf248c010809d0022003c006893d1cfa27e4032806708d61a8c6868811102e1d5c6909007003e0dbc078895b046a282448b810707be320c16c80871fde0a1248bc011001e003448b89a119ba28543978819135508d6008800f001a3f2a010c923013a0044007800d127a00b40108efb13d9041e008800f001a24f40d889d9091e0bbc2178a111a1a348440b402193ea019473e89f9144a252450a8011001a003c18a8f7719e62594312809d005a0e6c4ad891311d62ecc31c89df13ae00846d38a1d046a041a6d3c09d0d46185430b84f106c6369c36f4f7787c227b4008800f001a0f9c7ea4f7587c23dc618a8d6092470034008800f124628547b6c6571f2d3cee0068011001e00b404e8efb871e268a748c9df004215dc26e8f3b191d39f6016809d0022003c00683951345343604e800f010203dc7ee402f81ee0dba016c02d0022003c0068d0d143a00bc4d1800f013a11841b3882504520b74407402f813a) (ReplayFast.packedGroup 6 0x20b464d846108d6414a64dc7c90f322d3c5ae903d0f222bd4813882d07be352464d87cb15be203c40887570efe40dc81c8229033e36bc1b48b09072a4142813c399204e203c408836706d21dfc0cf901ea04f35243e48c9b16721f2c56f842f08e61184235903916362c243bf880d042219bc5568c47208120b63e48799169e2d7481e879115ea1f2c56f8ac7204e10bc230846b16362c241bf8a2506aa20b2813c7c90f962b7c56381f5207a1e645a78b5d0f222bd46a48c9b101e20443ab877f206e40e41058229033e066c37081e506d226041ee8371129235545844d4988e23dba64dd04f2052203c3c090268f231f243e58adf0626326c59c903b1a922b1c10a837503ea358419c88eb119a2ecc11b87910dc140ee82787cb0f922b7c81d902720724156232846f20a72c6c1f08b08a0771e0481d880f1612118c828c3e1163535263e487cb15be326c59c904f20a21e0481d880f1612118c6a48b1aa0a31f2c3e48adf204e40e4232846f16363524584504f8d5641163bf880ca04f1f2440890270d5a40e281dc46d1edf1e044074d4986e610c41088aad0c5236d459584e30b823dbc27886150c321a8c0668b450bca35227b7c517125a24ac49a897517a6219c36a86df0f22123264dcf6f10222034217875705be1dfc81c846508de2c6c584904507c22ab44ea8ac71b6a2cac27d84e30b82326c36f4f6f8bc60c4c3378dd10a0213fc458866f188e2cac2f18a8d142e2ea44668bb32076337c7538aad177236d43708ac706ea07d47b78c26a077257447d903b085e203c3c0877f208740e43548e84a0770c4c5468a57142e349c543837520762b1a623c5e309f6138c2e08c46a07b1f245ae8799169e1f2c56f8b570eb21c7481e880f102219bc2d8878705b20b741699043167240dc2f1901b1a46414427d904f165541463e485e30f962b7c1ef83d516120f846728b1b155a0eac25b504f8626336c5568db51f6a2b1a821d04d102140f63e48b5d16ae1c743ac8799169e1f2c56f903d2036410c59c8fb916561894824904b101a41363518e84a0970b7c3c350498d56411e2848614a0870c4c21785e30f8e22c447d8ba9150e410c556504586e60c4c06b80bd03622e9c653810aa07b10bc38e875908c211ac58d8b091eea3ee41088ac7165640ee6da8aac8f3301843e487cb15be208c8178b390bc640ec217903d101a1d5c16f8799178640e42c4877f0ef616945ab8b5d0e3a411457a846108d62c6c58483151eea319c56384d709c62cac31586f10a6541165468a57142e0c4c4b58aad0c5e1b3c0e38b1b06e6410c4b98bd317061b7c27f8d26a08734b47b08ac7208336d4595496b8626178c06b80bd06ee2e9c47c889f11c625aa3ccc823207a10bc3e4902f16721f2c56f846508e6064c2378b1b20362c246b2837307c241043cc8aac973f2e7c5d350418c5e1b2a81fcc29144940f63e4902f1672178c5468a170f962b7c337869d034240e415a846308e211b458d901b161235941b98d4907c21f1c4d380df01ba23bc4aa8d5503de108c302503b8f9240bc59c85e310462a3450b87cb15be203c40887570cde1a7434f901f206e406c18990390efa1e045ae8b570e3a319c45889a709ba2ecc4aa86df0dc214045dc8606a073018400a8017002626aa81bc0610cde1f2459c85e306ce0dbc1cc87db0fb20e6c0288a5d1a4a006c59590358a1e40ce29c853b0b0213b2817c823205e3192818c2d104b540be03086210d32185c4068615205b06745e1502b90462032814c06108e611c46368015002e004c5cb8a190fb60daa813c6ab1022205c3e985af0c2940965878b3515760fdc397837f1ac1408e027825ca043013c12d501f85ba323280ec0f70c2d32360308c8ca00b1c943978b330eea2cd202ac32700a9027e117809e99e30e0c67841eb8fee07aa7bfc37b2009336e1898cda8f0b1ca477c47838f0602143c24055845e01527b4c37f1ed1027e3fb809e922f009c48b49ed804e27b2776c3791dd9108e01d842283d70c9c0f54e65807239926a2c3731a89336e1bb8cda9eeb0dfc7ba4e5b86fe396a4f0c5b113c1109e048842685430e447bf41e383c60a822dfc0ad0b7d168629c85a10a7928e61bf8a38935f018400a8013002e26ba008c0ad0021406e57a87c915e531b60308c6c991b0054646501996ca0ba459c4d0f86e6343a80bc6671c99344e2e087591a2637f280ac46b06cd404e078838d06d52f960238be51a0540463b08ebaa01f006c0aa500d817a0ddc19d4a0587ce2812804c67b118d3ffe1f687ea9f4710f46d3490b9f462622201c90b08052fa65f485349fcb0a043894f4b87ee3d2a7e6ce71134d39d611183669bc300640644cc78862331a229c72f08a534ae32283d68577123c24a82bb05e5345e189835c993f0fe43f54c9183a61b5a549cc9f043d2a3e2308c7a95171dcc3fe82c50dc10f8e1f783e2950f0c4c6f04a8199ee200253ac4cf09d929c614a82f28b6f19ec2db4a6d8cfa299622087fe80c301845454a618412079a030c06115021f243308a8e943f1ccc6474983887a260a4e2c75b138a33724eec37903ea0c4c1fb8d1716e5260e3fe89cb042a260a417c25d04b607841034099815a192a04bce8910d90256189833a81130b1c5b640798bd619fc643407780320552030c089105e018203ac1890c0d))))) (q (q (q (ReplayFast.packedGroup 6 0xed456681510296054c1ea857f14d2155c2a6807f04ea01ba7d9c7cb05fa203462ecc5d15c11e6e34487ff031218322bfc7cb0f922b7c56c872515ae0bf44068ae11f661a1c5338a2b056a1a2443f894116da27ac29f857f15b61d6c5e4898f13221cb44bb89c1133a3d8465286690cd6170c5c882950f3515fe3e587c915be2b6439282fd101a2b842bf86eb15a2138c27d89bd8ece35722bfc0610a7e1f2c3e48adf15b21c9415a82fd101a2b847d986871456299c3448b6d0cfe2b542f189eb0ece3d745e4898f132225dc45989c1194a19a433583df076a192c5c88acd137a0fe41ea814b15622b3c2bf8f629f671f2c17e880d15c2178c7d98ad50c8e14fc78d8ad920c6368c3e587c915be1c944e589c91166223c3968ca50e0e0f7c12f9068a0c71f2c3e48adf085e1ffc4e4872d0ece2f2278dc7cb05fa20345708f1b0ffe10bc8314f1b8f96178c17e8fb315aa192c32387c915be27244478f1b05ae1c4c38d9067159a401c567845d159641be18d89a6a0cf01842ae85550296054c0378b9500f93c6e4e48903111e272c60587cb05fa20345708fb315aa192c323855520de04bc3e48adf0e9e2b348338acf200e10dc1f3871b1e360f22833c06120ce12e425b81c505f601ba837c06102de2dfc139806ea0cf178c1ca83ab1596337c54b506380c21f2c3a78acd1bf2229c5658acf072a0d9c16a82cf096e12f40b98b7e9f671f2c3e4865715bd31763b38ad885fb1f2c3e48adf20ce19bc83187cb0f922b7c0f88adb107231747d982fd20e241bc53450718d224192837c7cb0f922b7c34a906485fb1f2c3e48adf03e22b6c18182d1059a0bf4567906f0f721c6c838874f159a41ce80388e7114d41c638d87cb159e1f2456f8ad91dee1d9c21687fb07aa2724566888f200d41be3e587c915be07c456d830115620c0c56782cf059a0b443ec87ad06ce1c4c5658ad920db1d9c4c14fb38bc61f043df86eb0e363ecc5684c5d8bc616d42ed8ad109c63172835c39506cd41a61ea83bb1599418e33787cb0f922b7c831906795c21a4c832c65715a9418e3e587570f922b7c0f88adb0ff620e44e5897719ea1b7c27884fb15a218ac37585db0fca14cc29d906309ae10a436a8e030e362b643e187790e2e0a7c126830ca0c7178c1ca83ab07522b2c54b8ab1042a337c830cd3d0dc1417e2ed862b0d8d4176271905b89f6357282cc6eb0c5614ca320c2df0eae10bc3e587c915be279c3bd8ad914d21194237819908e62b3c5668acb06360f9c45888b3132224145e483c70a7e19043278ad4a0af2b3418d8acaa0ab0dcc65a50538cc22c4a81ecb05156a29bc5718a3308a540ee0fa8ab494932924559502986e60dfc5594d21959e2b341f38d20900f1f2c30a8617205a1f4481e8b9b1d0a191c2d38f1f09a614f44038817033a31b48148a1905ae4144075804f172e079c104806d055e40ec2b050518c2e410e2df864a900f1f2430a8617205a40f432384d30b4e20943e588072086065c325504d8e5e2c12821ca190f020b642b0806b00da10b432583d5208302b40aa502d80c22044816880ca07b3c1c04d503b902e1c4c0ce82d7143130262718c08a04f2b6c6a18ad0943301840098a18910f0b5c38c479981d6032409647918cc22d2a04dc7c90f962b7c50b8a57151a1e645a7879110421f4c5ae809b0ca22d148138b2b110e2ce481bc6151e3e191a813c7c90f321e44410809b169e1f443e988250ca22d147428b9b0f9614cc29e86470b4e134c28786170c96065c0569039007a40dc035806d02aa10b48135037832e40e405685610f02205c81b846d0eaa01a40aa5037902e1c4c0ce82d72071409e2368fbd84f60f52742c64717eb167c2bd85e0910f178c27d84e30b82145c496892b0cc6197c4ba8c070c8e1b642fe853f03de07dc05c8887170d2e6e214864681371f2441088250fa61f543e88b4f1012413404d47939dce344204dc66f0f922d7458d8b4f0f962b7c59c8c4716562e6c066819f1d4e25544ac895d181625d46038949119a2284433896d0cc62fe45568e8501362fd40d281cd02e605ac1eb85fb16121b541f087929d0b0dcc1bf8af5158e0d9c02782251c4640e25fac09b016226340968ac7008a2fd204dc19f1672178c5468a57142e17f4043802b0ca2197c26e8b4506a6323c3538ac7109240e404d80fd193708941b34bf9817a0e045fc4b9b8f922d743378b1b151a295c50b87cb15be0da4416901a839f07340e78171009e04a23a7c06104fe1d3a416c3730626178c6e887c71162269c693850109fe23bc5d98955086210e421d8ea7110601cc06e8bb910a2236437081ef0eb23ef419c47918f921e645a78791105a203c40885b10efa410a416c7c9169e1f2c56f8e85203620b482a8b9b1636118c64d4b9ba0aa0c4c2178a8d14ae285c1b983e1161211b481c877b101a19bc3558d27167120b63e587c915be2d3c742901b062610bc416880d0eae0b7c3bd903908ca06740cc8b1b06e6409c59c86170c3a18a42788aad017a2e6c19d502786e60c4c5468a57142e349c338864b168920b60d09027105a40e2813c66f062610bc5468a57142e118c58d83731a4e413459c4d278bc635643e3850109fe23ec6934e858f9211cc2388c9ba0721dec406882d8d4e3a123c8c7c90f322d3c3e58adf16ba40f43c88af5204e) (q (ReplayFast.packedGroup 6 0x42c62f385e916e142be03083d507ae09e40a5806e99db0e5c67650ad90ee04c444150ab855a081a854c3971cbd02ce1c080b29dfb018400b8efc9ac7018435386a91ac5429e407901f06dd42965af843d162d428e5e98cb29dff0854576440f80c2103a6eec2b1055e0d124ebc061143a1c4a484c6150c3a189c07c459b80c201bc2a886468907018400b8efe86bb16ac3234295834237720b2c375042a07d436c897312fa2f4c5c188cf11de1b84372835906ba275c11b8339067a166c0c482950906059443f8908a143006c00c84ed00da081a84fc80119ee1b82540c75d15020ef284ec43d10013d3e38b871105b20a0a6dbc2ed1e9d24e603080150026005c49c487d976627346db402d875220ec016455989f637f469e860a826700742ac8284816f2e4442680b7026621f284bc0f506dd41060cb90408f5f1b2c3d786c8a10306740cc90810c39424633e8b6ca11b068483150819e3e193a83bc14b07b541a634b9046a0cb1bbc81050638332192a7d9c30b1bd13c6e239847114d1392e0e386ce983b38f44688c8e93cb1dec40649c38dde1f0a387c2fd15b9124638d85b50f710bf63e587c915be19843e5908115b641a456b883905fa417c568444980c2093402842fd8f962b5c2488ad30bc60bf456c906921022b6c4f38ae10f922b7c5338a2b09c613ec60c870f138629a40bc844920f61b543b9866912f6000c499894513c911263e587c915be124456984fb20ee41943e587c915be1cec39c82fd15b241a48408adb13ce2b842488ad30bc6306453389eb145619ac3258c8f1f6621fc56684490ee635e24e1d0690f960bf456c87c915be195c831855b15a91c3e3e587c915be0bf456c906921022b6c4f38ae109222b4c2f184fb183220e453389eb14560ad43bc8f1b0cfe1a2456a800316da21fc49f8c1d0e321c4c38d870f1385307603087cb15aa0bf456c908115b61de43e48adf20d2279c570849115a6178c27d8c1914ce27ac515827f04e62b34387871b0e721cec3888c8f0aaa0564037470f89f6138c2f186d518ce19a44bd83210646152c445884c89231f2c83487c915be425c31286170c2a1424248908d14d1124631287cb21022b6c37590690c2a1424283870f05fa2b643bc87130e321d042af84911387424456644918f960bf456c862521022b6c37590690c2a14242838e4b0e1e1de438c87130e82157c32580610f9641a48408adb05fa2b644f386250ef21c4c5c287190c2a142428387410abe307454b8743056a185c37587c915be2b845338a2b025e02b42df8b97044e079c104822f07323b843f28367159e20e4217900707ce41cc56b89b9138619f433d81b117fa219c03983c90922238414582f2983b1f2c3258db302d61f5460e81b28fab0eb44c6470fa0d21f2c17e8ad921022b6c4f389b50e1e4274534827f05aa0b3456690770e1a1eec3ea88392141427683486170f961f2456f908d832e195c3258ad4a0ef41a4831470fa0d21f2c17e8ad90e1e418a725d0690c4a185428385090c2e1f2c17e8ad921022b6c4f38ae10f922b7c38d90770e221c5c3ab908d14d203dc0cb80f31596193c5cb8ad5050217945668e4b16ed41de31287cb21022b6c375909f213a1f9441c9076a14309540d9509fa0d2189430a85090c2e03343e582fd15b2420456d89e715c21f2456f8757211a1c3c53480ef01ee065c0ce8a9715960f74566844706362ddc4e588f506b60dc41bd8ee1159d427603087cb05fa2b6438d871320d2189430a85070a12420456d86eb0faa1ee43dd85d7059a0a7c2af806f14d2426e0a2864aa13327245bb50978f9641a43e48adf0cc22b5c31086151e3e418a848cfb30c9542063e587c915be42443e587c915be198456b9069104642044065095888e0c6c1b040e781ce01ea849c7d70fa21b1a848c1f115c1423e1ca908aa11b1e043bc8ae103e22b6a845c19f03420da2844c0610d7e07145c287bea10f089463d46418fb6096a1dac25f0e050bf683487cb05fa2b6c1da8821178220443bd877d14d219040ce81990bc617945698ad50c2e187432790858c4a3c7a841c83920bd307641c8c1c9e1f34bc4739006876b1f2c3e48adf1e1e41a43e587c915be1c941da875721062b4483d84f109f637ec56950838f960bf456d883920d2417a1dac7cb05fa2b6c41c906915c21f2456f8725076a2b4c310861509e21d9c83d8ad120fb176c363507b89c63572838c44711ad0bf637d878d20e21e0c83d87cb05fa41da83dd07120f641f4411908190220b7c3e587c915be195c8318ad50b56192c0cc8a68a0ff14fc5e4507d8df641c43c68782a0f71f2c83bd07715ad41e63128806a0ef1f2c3e490758cc22b7a838c7cb0f922b7c0f88ae120e220344118f0ea0e31f2c3e48adf03e22b8478782fd8f9640bc17e8ad2a0d31f2c3e48adf0cc22b5c32b82fd15aa1a3c56945ad8b5a31b2831c7cb0f922b7c32b864715a93ece0308153029605442ad85550aba29a4037895f04fa419c38982df1c2e15fe15683d48777077413643b58f961f2456f82fd0bc6299c4f58725076a272c4e488b3111e1cb465286690cae19ac56a86470a7e1c1c5e482c303ba0eec1478c8f11a209aa1dac6fb1f66018417e87cb0f922b7c32b8ad50c8e14fc32586fb101a2b8435985e30ffa2f24217898f132222cc4e08ca507be) (ReplayFast.packedGroup 6 0x1a8c8ce86f11bfd274e4e989070f8d37fe6ff8b0916ae2d7457a8ac716720c6c2f18f8a9bff04bc6ff82fd207a3594875519f8daa319c5d4914b1382401a8cece2d16c14666040918505a20b7c8c184d70f7e1bac8cc519b8c32465605691950b7d466621788092289465e05680fb232b45640965179a2f2462a8c9cb5719422d728c8cdff0fd5463e5b28b1d1c16461c8c6cb6b200d462e7728b64a31307c45ad51879c1a2d928c2c4eb09de006c51851838a56160427751818b021efa8bfc521099e13aa8bed17d0dda45fc5b28b5716ba1ffc38e911ca2ff37fc7e5911d0ffd3f2e5708b5f163a3f2c706517da25e450c4eecae115ee2b2458e8e0b13b945268b4845d22e134a613d81e694c311b4237801484574524115801d085e135c276842909d601ac0368f210a5a14bc32381a1002a31b413d846d08ce34a437886eb22fa1f34530517d8cde45ee8b891798ffe45de4e589770daa45ce6ff8b570e3a2d72694c1a1002a119c236845704f631b4337801922e61f3406481e70412092c377917701fa04a456e8b6316322cdc5798aab0bc60c4c69451778d1e193442283cf0fe945d61e7864ca2e73c842179144a2e32b245b28b5916be2bdc706821512e62f4c5c6516f85be45b616b8712a2d7027c56e5149803a13b4214806b229145a65648b6516162d6458e8b5f05de1d641f38d90a2cf20fc3df516592e62fcc3ff8b62a29345248b1c1a1033219228a4c0192291458623984710029455e8ab915f83664576585915b83e22c128acc16d02a9455e0d98b08a2ab06cc5834cc1967633045965153862a274a36ecdff1ffe1b7455a515195a62b646fe8ad082e304a409581710191453e5828b1715b62d2c1088aa8a29b178c59a4eff9dfe2afa423c461108d452e2f18afc845708ac041842900320074276806b229305543265147885219328a2d13b16c5428e5968ac916b22d9459d8af709f6380c8518972a28744fc8a0c9cb0ffd44fe4bb913d8db2380c56c81f5158144ee5aa8b611eba31e470151379c5e44da89ac8270d8d08ae115801d226a44e637584eaa26b08ac00e84d709da10a4275806d0dde44d289bcc030ff944d6790842f0c9a191c1e9866f0d4e44d40f382090f9a44ce5b1913316c144d6217820b16c638bc84f51338ffe272c898c9771c062d5288cc21510c138de595911916b9379688e8e369ae72d445968b591c1a37946b949bd9bfe2d7c5a98b35222626f2897ca57151a2b1c57a8adf02cb0c4c0b2512596ca2ce433b8b4ea2332d9459c8b57169e21f46fe511389f62c9a115d11922260074276842909d601b42c085210de208ac892512d96ba2d9459c8b57169e44ae38e86d5225331e4668422b8d223c8432683d304561f2c104422b810a19bc0f3820b045611543e482fd22522d944308b56a253445c3c889c9224f38dc77251259e421e0c2d95123966e19dc5a6511d98f21b5288cd113003a135c276842909d601ac296852f1e42006421786470c9a19bc3508691079e448c3f387cd0fea03243878845094a127c2408455025a313e627911912ea301c61b911ca24719bc716912196ba2d9470f8b56a23f1984598511d966a32845994c4f989e2a9c70f8aaea23713ec3c951179bfe445a88cc8f315e62aac5438b36a22f223c88acb7320a5444e3538b9aa2231054037510f829605d41ed510d96e20d625ccc06f0aaa2e62885c19d032e0f72884c2db08f9441e0cb80ad01f9441627d85e30a2e24cc46d510380d601b4215423983ea0dfc11c4445907e392a221c443088a2db2880c2130ed61b82866c01521991ae641f86b8a1ff0bfc87ec45d097943ee3bb8779143143e6273853721ef15ec26a50f58102020c3c34c338bb630ca879c32317d943c60ff83448a2706bc0d885129c8b04d472250ef88e61a7c40b4fe18e3e3f82876cd2d0e3a38e2875c3ed1ffe331666283c6a1d303c4311861b18ca20342398bc2a1cf03c41c9836ca1cb1df401050e387da3712870c47108e6005a86fc22506d9437634e8f88a1b70bfc12950d98aba1c4251ac0bd1469435e32b8b1a805f11cc01750d587ee123a869c45507ad434620e87f4a19f0b443df50cd8026005c4cc50cb88be31b41c4845d14320daa45cc8b910ed43262ae8f4ea18f0bbc6c450c582e60722861c017002600544d843119d960f1a153c25b04b20a9c18850c18716326a423c84710193f2623588168803035c6818cdb0cc2198c32f8bf903ee10027d7c5e31ab122963b78fae882f106420b806e82ff192c323814b0aaa01ba0b1c3f7122a26fc4e58fc9091e2dcc14b817f02c622921aac48d06aa0ce26eac39b07320142667c4131ba92e1e40e8c6487e31b4466786c687df0f341e4832106460fc41f78b8690c31d9c4308cbe9a1b2ba46868aba84fb09f400a50bf8f661b2a85ec409080e01ba85dc415082601ba85cc541172542de652872517893fde22a8366853b0a747fb4fc385323f0a106c379063a08347be50b584ea0f52859c75b13b53d663bb8779002501860308f58972b01845ca4c7180c231c2006c0610019317e0308c5e98a701846294b9980c22e6200ac0610029004e0308012802f018400b4b8580c22e1202bc06100ad1076030841c80a30184028405380c2014a5e1c061178501be030806e96ff01845bf4a1d80c2287250ac0611429))) (q (ReplayFast.packedGroup 6 0x89c50c4857a332000442b8b9b09d614b429584ed085201ac3269041033647fc419868f0da21fd480781c70f9a12a41b48b63160e2bcc2239162a3ff215c5cd84eb0a5a13b4214864d00d6466437785210cde00048ff8b6324021f3456e8a1314a62a245838ac515e62cdc6b28375088e349a900d0410c3147fe214864d09da01ac70280190336410430c86b1010a3f728fec19b1bfd47ee3e681b290af46645cd84d716c619bc5aa8b611c061d9c42b51f9960e2d545b08af30e4a44746fc51f7a08219328f1d1e316c547c6584844715e947be8f7844723e147d6296852b0d8d47ce5848b5715ea1d9c5bb51f19c062c0a8f7ce1d0da947b67868646a3d72c2421b8b1aa3d31d9c69751e7960e2c6421b9144a3cb2c0c21b8b14a3c72c1c57984472289476e0fa8adea33300048ed8feb21ca10a435486a72331476e275852b0002476c4148feb1ac61df48f0c3030f7d477e0098154a3bb323450c836ea3b7135c5b08b550e4a380c5d48633160d47663ae876716a5475e34885b289d31bac27451d585ae0b4415951d384f21c5a8e8c0151011473e35191cb178620328e6cb3915be2bd45438aaca3971a8c30a51c9a2de09e438987170ab61e221e9c3d30c9d471e0ce8a18a38b332c57e4d219a422b7a8e1c5e31671278604189e0a2a3454456d51c196ae2cac59c8dfd16b946fe16f880c893b127424f86cea37b079c03e4e4b9056392a8ddcb3915ea2b7c4b58aaca2c72cdc5798add12d62aaa115c3e10455433e1f683e7159d3d4647a8b07158a3d445794b6985be433a4f0c08508fd08ae5848af516362d744ea8ac680032784000822b0852458c7e3864716d21c4440585b1002e13ac03f89a30dd61e225b4c2df16d201f26f8cdf100252786000822b13c146e67a389caa3132d8c8c48b6093c310a48b191b5236e278432351b7885246628dac2df0e2146ce67b8f5c9ed32ebc7b48646a363004c2d48fc6a1c72c1c5aa8b6116b6438c56e51af96ae2bd46a38ac69a9b0dd46a651ad8c3a185431485bea2d72c1c5b1916b15893e7624f8f9ca3572c1c56e8315078d46a65848b6503d62b7a8d3cb59165a2d7c59d84fb0bc61d6469151a596c62d545948b371eba13ec8d1ccf719a5461e5ac871f16bd45967768a9aa2932c3c5868dfd162d33ae18a8ceaa2572c1c5aa8b3715ba0c542f18e331eb9428e0428474a0771d9c4014f699abe134403f4d7396ca35cc5af4e0ba0762b32627cb0315fa2c048958b04981b2d9459d8b2d1c16416a404c6a1002e004c5cb47b58a16010a07dc0ad01f518ce4e090071631125e3b38b5686c70fdc7b4400188520d8c85191170fa20d8c21490a30c8e445c404866f0f9a1f9c0009163045610bc26b87b52292120422a8497106e1294387864d02a636cc60680170d42441c62781270a5a18ca606c4eb181a14b45cb51498c8e445c404866f22c62114348916516c51ed61b184292146191c88b88090cde1f34000916304561ed44199149002e193435083d3079e052c8ba84e70dde01bc10282b2a2eb2d8c5aa8b29166e1d9c7f15149885213ac296864d02a645065cb8c0ca22f45d43fa50a380020d8c2149163045610bc26b9141230e428c5cd866f222e452400b869122f1452633784d7229213aa8d0c013003d445e8a09187173619bc2149163085e135c22a91a1002e1a8434887cb05fa44b488b8fcb13921ffa8d0c42909d61bc48cdc64d02a61f6401f8064a28726ac7a08998a14708ac1b18001230e45041d9842922c6460c21784d70dd61bb427584ef002e01b432386a10b6219bc3e887bf061a11543e5912f2286428a8c3d1412341459600b801312e2387c00f51418852458c26b846b16f6385400b8013207213ac4b887250daa25cc5e98efd0dd61bc400f8483226708545c6400186c60ecc2149163085e135c04282df08ae11b416884670c9a191c1e7866f22661f343fa87c90e1e45f4650866f22fe20cc3589141019a00dc00086190a5a13bc2b28a8916c62d545798b1906263d748b288611a72272c3c2821b1ce221d44f4517d95e60dcc58c514196c6450447a8c9915e544ce8c184d70cde44cc65087cb22f9451e5ac8b5f230e2cec596897317a637f2899c66f0f7e1f4489943638852458c8c184d706c6468c8cd847b228e28c4323866f0b6246943e4842f1941125e24f84970fe9469641a847709321fd28cdc42922c6466a8d1c42922c610bc26b91a3228e461451886470d421a448a286eb0de244b43e5915ea34710a48cdcb7b23331934518c017002628c42765159862a1b7627d8fae86c7460c8bf84290456021404082df05b60b443268647230a14b429786dd22b20d8c22e847723361ac43e49198a33720dc3fa849b0da1466637a91990f9a1fd4855849704a5466624f84a5233511de41a87be86c71b743e48081085208ac32686dd0c8e456423b91850a5a19bc16882df010a460c8bf842f09ae0d8c650cb630ffe272c4bb8b5519422d6a8bdc16f20810d8e6ff87bf0dde20cc358861906c64104034816f04060d148aa51598102118c404900f8fea1f34212816f201e13b236ec4290c9a191c8cc86dca2931bc48bd4dff8156456236ec4290c9a191c6ff8081230a19bc21784d723421bc48a487ff139627244bb888f23261b7417e51a1885e135c8a24dff8102461421784710d26) (q (ReplayFast.packedGroup 6 0x3a54949cfc7134545d633786a122e94a46323864b0afa052c037528f95de10f458a528d8c8e15f42764c3f99b21d6c61f528b84ea079a5e2c71f178a3712429cd3110a64702944c811101e1a9c70b8786a50f07d43b38e9d1a1108fe11f82e0a3b7476c56350a5a14a2bc26f6c83f1bd94a163968702a5070fdc6e2528185020f728bfd17f0a5a13aa8bfc7cb22fd49fe8b986d5175225d44e0899d23222b1c5ae8b5716361d6466e527d935626a633089a899933324701527b802a089c694527387be44c65aa8b61226226fc652517fa2fe49c63e6919ca2ff215c8c184291f8e135c8bf913524e249cc0f48b630db225cc5f986470cde38bc3fd527389ae215c00084290f9a3f1c276917f09d6460c89a927100d649cc708883f080a071c8fa83d5018e1a441a284b122ce0b643c55273a26a49dc7e38b630c8e1a444d180151a52089c939506d95762c3c599906d15d149ce58c913b087a2bca938cf21134545fe42b842924ee1f348bf91831f8e1bd493891431e4207f43c191d724e549de0a886950c9149ce69482211e8149c634986469a5334a400a51a595e62c6421e91a4a26b1a4c89a51f78eea2e6271bcf2100fe2756388922f0f11215e42b87c913a931860428c609ae735cc71b81f1137945a65ae8ac716362bd4736c75d130538267368b6494732b245708a3916392756938885709d61bac3788e0922ae382442b84eb0de21bac29684ed00d610a48c192710002135c4ea883d0da2071c8b4927b235f415c93b9275207945a61ca91f693ab382442b84eb0de21bac29684ed00d610a48c192710002341c939916913aa46ba939d27323ef47dc1b44e098f96215a63ccc791c1149ee5858b6516be2bdc397831b23e639846335279a0aa2ada93bd05716122d745638adf15ea47c410a875d16ee0dd467d527583d62b6c5588a97159608543ae837d088e33ec5bb4fe19562340456549d59cda3f840f590cf15b62ac456789d515953f8655a8b0b160a2b3457c8b030eba3f82683d22f1fe2341a736cb0b16be2b2458e8e6d15ed49ce3ef839b07e149c693887c910ad40f681e8acca4e3000442b8f8109ae13b4275806b00da1bac3789271104a1f2c408880f22061aa475284b709760eac0e552719f02495c3e5926d24e219845638b1b15be30060fa8c01144949c65a78abf15ae28e45894a55a2e649b452a8661158e2c6c5ab919305de1d644ba899d0f2d29565a78abf162629541f382ef1b2149be88f8b38845708ac58d526d8f222d727c0c8231f0149ae3ae8d2e9ad708546b54d3196722d745a78d31165547ce34786469d67229c75987faa35f46bc67b91f2a4d333dc5bb4cc196162b2457b8e610636085466088b0a3d32c048f48b128f6f1edc25e526795f610dc586526596ae498e3308b48a4c3015456e525f8ffe1d9c8f2525d991a28641b652058e3e1e5a704ce09240a2c0a92dcb0503d62b6a92cc0ad007d335666a8b0a99832ecc6605257961249563308b00a49f067c9275253887a2be2928d12316c5493e0cb8648a49b48b43fd520599b22c128e2d2051a5e47145804ff18ab63fc2139c273237b0bec159427d84fa46f2033c03f0082019a925c9af1272229c8665249855210aa914c08324521a943255247a48a1a54914864aa48b156c3488646a37b1c4c80f91bd0f11490e325864d0d4e357a920c901164548fe5548af12226327214bc79d052e1e5291ecb3115ae30dc552523b87960f1c160826c8e5705bc3955239848a12d291bcc8715cd48ce113836e93f305d44fc520d896e12ec1d38d98917322e40fc520b962e10c4578520186362bca42bc85701060d346af855509d9313e2f18cde90af483442b40a9815200fa42bc8570002135c5cd866f189e1a4c348868f1abe1934850c6f523ba32865b18ca12462111c5818e1f1609313e9058b9b0cde215c00084d70de61bd4296852f0a4213b4214806b0c9a41048509201020f2d8c65091d90ff6313c4e5844719ea041c91850a182aa19bc35386a323be1f348ee90a10f9a1f9c919881f05fe1fd440783df05ba094c1d3901b166e2b7491accdb155548ce56e8a1314a62a2480d8b3716b620b458c523195de387c578522f8e220b6438b520ba41648369068b9aa45b1d745788df916093d060099039002a3d04866428385061c4a906c4ed085201ac036920ca4572ce456f8c37155948a6040878923fd489e1398712a447053c03d520b90ae00049059219173619bc91186950d22357c913864ca3bb03ec8ee522789ae44843e78a3116c643048ec8ca118f21fea911d219173619bc911522596d63ffa911c4d709da13ac214917f0f9e01ac296864d2082186491140fb844a0d9c1b7839701f5488e5b1912122e6313c8a290730cc2111c5898c1f15d9485640b92150c8d48860f88af0a43f07c458b4c7998f247ba90ec2ff096d486e8be8adca43310a432392178d26467290ac5ab1abd482e42b86f4a4071bbc27551b795f210f457140218eea00827a8cf511395215e905885724061de43bb91b6a407480c42b52139d1e0f12908c3ed0795483e13e8712a41b193470280191e9d482e214834ca3ff05140a791ff00dd48264c18e14a40f33dc6975205963a2c3c6658b12a3fb191c8fe864ca40710a438851ff9d5201ea8cccb39190e2caa82bcd6520ad403e1b48367007e) (ReplayFast.packedGroup 6 0x1f443e584eb1009266637686b1010a1f444cc4a318a5e041c13a84d104fa0d3439a918b0dda00748c183b30cde000426b883b0f9628c4350801706061f643df8757203e0d9c89787fb227e272a518d18b076619bc3588085045228c4835912e946344fc4e587fb0ece499239ac6a71356005a297c1070f9209d4083852f09a21a5437591850c9914be13a86950d22005c083883909a219340a584eb00023e04917868f0dda1bac33784d70a5e1afc277806d0e6a1f2c402c42d07a91cd641c8303038e1f2c3df8757181a1fec4e5894b227e48aa297c83923061f5c368452b8ff61d9c295410784ea13440838646850f2ecc757423f872248e463d4125a17e1b22083c27509a2007400d80010cde08fc39a864d069a09f48fe8e05140201a40b587f5050e1f348c2852d0a5e449c08386a70d46207c37a91dd024a2b7458383e11631041e26b834d0c9a461489390a1108a135c33791850a5e14b43c186f5100a28c4350810719420e448cb50a18cde1a4434790a0a24f206c41986ef22a944862f18b36a2332c1c895926115891cd690b8734a16b337c552473584ea134413e866f09ae3ef40008275047e134413e864d003638140b5834d1402135c39a91e710e5342e03584ee90e7463c58547358cde342c39a88730dde45541c491e29a1720fc34884bb0606005a439c6f9061612d41c891f916c5201617f84b5048e0b8217cd25f0ff508fe13a84d10c9a052c685834d000221cc353801721ca1bcc37a84e700de104c17c87f5100a08fa7fec75b1f7121ce13a84d104fa19bc26b88731f7b2d8c699cb5516b61c74699487384ea13443268d0b0f9a09f41a6866f098200047de856509ce1be41178873081645d400b82b51ffa284c5298a8916aa2d8c5948add169a1d9c43087fb139627244bb8bd10f0a198c0f78877077e21447eb821e9ffb1a3c07d91a516c521ce13a8fbd09ce1594268827d1a161f3433784c1000218e43fa883307aa097c5098a8916aa2d8c5948add169a1d9c4c287fb139627244bb872d0f0a1c2433188729f7b09d42688d0b0f9a09f433784d709de1bbc9184d0ba432342a7b4c3f719e534ce5aa8b5b1a661b52786c4071ae53a563ff852b19b242926b9c2712379342e13a84d104fa342a695caf3087a2c62685c4d724e600045b183d504be135c5b08b551c061c943b3897313161c0a4d8c5e3190d08fe138823f0565266600b830d10ad13ae16684ea90fb09c41ea48578b4616c43df452b962a309457744eb84e20b648c0806e84fb0d347f8922f002d09d65cd82750f9209f2274cb59164a2ccc5a48b5323b221f4480427d90ae14ac13e8e95069a0f7c13a917f000213a44cc86a7002a26ac3e89289055a13ac3788208935720846b449998a5609f41ef866f09ae34ac290d12123b21fec4e589c912ee223c8c8919289d33a547e384d712e226ac27486a31362266400f91910e3e3ad2274ce950cde13a4290452b84fa09d442b917f00021f242958f69216a4a42295ce951f8e0d342958f810d4e49f47de801493331bac4108965101e1c9427d87571ab914ae74a834d0cde135c89c852107aa09ec00a86a10d2235cc378912d24da44f44b98bf3224d148674a8d0a89d31bb47e38971133224f48cd9119135909f613a8857000214ac2908baf0c8e192c0bf815107a20ab413e87d1102109f62be84e90ab609f42be84e90ab601f47fe452184ea1f240008857252634ac29583df09ae3c34290801f13561cbc8f6cedb0da93c360008857252610a46854d2ba27209d2295c27510ae00043e4852b250e191a295c00110ae368413a852b1f02148493e452b8a56000442b8da11a56342e7e391428a57000442b8da104ea215c3758f0d1f8e1bb449e84d722fe257c0fa86d912e62fcc03f807d23da19bc1a684e900da01ac685427584ea215c000928d23ee480c2be852aa5273c843229280a3ef09d442b80011b424a4a685d1f71732342c866529384ea215c0009293250f15f4857452ba406191494083dd04f209fc0378175134614ac8d852038c9a0f4438b452b833e02ba290c6a902a629648d842758a42480c13a852b22fe19bc26b923196c62b745aa9287158944865ac8cc916c909d62958857252a45fc0008647252214fc13a83d50826101c5b18add16aa2d8458c8767178d148637a852b10ae4a548bf800109ae2e6c3378e95069a448429087f507aa36bc4da8d290d421a445b1884518f648c456e8b55166e0c4c883c5e31a71148642b800122fe4a542958b9b1d2a19340a580190de60d3489080c908160f441ef866f0a4214bc29687830dea441c0e69215024a1a8430c80150b7e08844c6824b1a51485611183670496079a883c019019219bc348868f002a4774110910705c2093c0b881c90249448633784d7224248548c883df07aa09ec00a8691233948564df89b912ee2fcc70691cba3b21fea295d29510ae00049218151239614ac3778f0d16f600543be827b04420c04170452ba396215c9218151252a45fc00086f90a564854353929721ca005294bd2430296358c13d83d5246a10b403684eca46b1df441491e0a42b000490a51cb90ae490c0a58151252a00648bf80010dea1bcc296852f0a42472c90a866f0d4e1a4c00a827b07aa0f7c90c8f95039a03248ee8125a20e2b740928af3246a2cda94ac8571ed2)))) (q (q (ReplayFast.packedGroup 6 0x315c41f8b0724d21a543488fcb0ef24782934c5db256a105c41f92ab0c7a0c243ab87770ef23f2c0df8cbd15e649a468043e58df62d845628a8914a6284c31c8b1907920f9495c8b0720e6229c39c89cb139219ac33088f519ea017c43b8b4d1ad624fc57992b1166e4b142a585930ee21b7a958c68f25614b162f189a706460c8442884dd09fe223295ccb6118ae38b277ec4671f95315e2ed92b5255e3bf4348917087cb000495c8b611c5a19bc1e486fb1512294c5098efd160e10dc1f3866b0cd22e445b589cb139223d467a8d6b04262bcc1dd92b107c92dae1f384370cde1bec5448a531426315c3fe877307762db447986891ad62cdc9588af287933c245b58c9e877725d44818f0910f62e4446c8b6d030e0f241dd83c69dfb103c5d790010c8e268c2ad82811e2a0f6c0a88efca58715748a451a78296469a960d0bd215d4afe19184228907004c24152bd8b1a1b7a95dc73f257315542eb8586a22342bc6679110a56f231c72687fe99432e1465052b58e82000495452b3a5422e4264fc73b193d4ac62ed861f18b603dc87d92b10f521b1a921c3890a12141c8659242a563185430b85090a0e03d490784e88427084c3b986e0a55f103c85752ad8af21b5231ec5db107e4aac3a1863ca55701bc0e28ffca5531d0495152a7807600e43724d3f9a7e1b92952c73f1066176c3fa8ffd0d8e05cc316864b0c8e063c2aa841d03914a8e2aa85869a0b135c6828000906319ac41852a189ca1ce436a529f8b2a3e9272cc7fb13921cb444789cb12ee3f9c7018ca5179215d414c81690b2639647d240079236234c003529d907e30ce0e38c32a537102c3fa4c8b99160cf294cc62d252f063c94ac16b03910c962ed861f0d8d001e19280070a921c0438487291c794a460fa8fe689e71cb488e8bc8823332fc669820b09e20d9c1b783b1023213ca946c0f52517141c0215289a1960da2943c767160549fe18d8ceb20aa060c0508b70a4e71a5432552618a7e1c0292fc991139947a617c8d2f23d219dc5874ec59d8a058a921ca41201d48e60688422a18f0f9c863523181d200fa90cca77147e0d5a8fcc58f0b32267c67a8cd28a5318742948616a3ef052432551e7800625148f34d41920a272c1e287fd04be3502087c18b021d06061f683150789043e0c0810ea3cf146c28e856f0b8d478e3448802a37b15940374d87885e361a5eacbd5067546c685e90d2a34f42f48cdc64d0e1a0f6a8cbc7ff0ff61d748525193a42a268a8c7d1d90ff90a9620382a507a945467578b7322a134ae6958b62a30b45fc5955181829610b28bfc661164536e68d88bae96f736e45bd51798d4e27928bbc77b0f7d45d6234846700290b861ee82e102a200528b8d16f03423f2a8afc55d09aa1c442d789d483cf3c8414081e70ab61c4c16e8788a2ab247c46c51498a0e135289cd11d0e0144b6325864702961544037512789e2344288ec53f0c8d42fe1b88366a14337145a4506b880e36bc9454ffd8d9a14c43654fcb80263bf27ded16f1b753d2631184449e2b45bc7024ea59e3e1872702c7790e9d379600b8a191e2913be22b84ee85eb21fc46e82f49b73155c03f4d738aae005a685c85111a92f961ba8313042a2f92650c63d00dd31e65418a4b1416058c5ab4c0d855a10b25bcc15316f129566698b549403005c0a8864e82cb294c5448165158927de5628ce315b926f658c83f715b914867078cd489d72aec6808ae889d3010c01f861a89a32bec55c8ae71ad62c3213ac66f1f7905960b28af2820f1c947a48ca4800309d426881070f92000432342059f962b7a000c4eb04ea134413e81070036000426b820509d23e0492186a91c0a2804034816b0a421bc44de8a5524ad26f641284bb1d4a203a290d2431a163812274c20509d619bc13a84d104fa041c00084e90a4226f437887cb22ad26f626b86f71b72462c39a8c7922f11cd68b98d7316b9148633784d100361a3c8c185210a5a1934702816b0fa21b42290d17309ae3282274c66f09ae14bc429912d0e6a1bc48c591d9239626f4290925709d245e44e483b70e5a2f2a39ac4d7225a007439a822913ee457a429c6a10d4a005a297c6910d2a005a102c52f04ea1344326814b069a13ac13e81070002135c1028de50d4e1a8c00b8c0d0de20bf442991731d6a4452606c4d7181a1bda7e5cb2b158e33c45564eafa2922c526dcc39919353036273806f24fe09c46dc42058a5e09d4268864d02960d34275866f04fa041c00084d71bca1a9c3518825101e005c606875705a60814378920d07be214c88f85e31a4613ec6648b24840b00741024de58a5e09d426884eb0cde09f426b9173231637949364d9d8cc22bb26b9cb5716563ff45a7473589ae45c426b917723950816102873509ce1bda606c405073e28c2297c27509a20d34348801704fa00040838f810c9a052c275852f181932868d3911d239530367c0866f09ae1f2c8bb91cb1f962d92297c66f09ae20f429783a905fe3674290452f8cde00743e5852e94630f5416684b68a5f08142974999964a2b045998ad9154e20162f1800e8a5f135c37b852109ce0f7c2974735a17a14be6b9806e89df0c0c25d44eb84ea134427581070dd6006c277806b1c0a1932275c1070f92041c37584ef00da09d4268834d0e6a19340a5852f000228c44cc86a1002e) (q (ReplayFast.packedGroup 6 0xab42e98253044a32321f2cb611c5a10bc59489b1166e4b1434787a921b10f8e2718975111e2f4495084e10cd607bc6478877126e39c42a589a70632214427a84cc82332d8408c8b0707c627243ff88a7085e2c644be8e2c87c72c1c3778b29130a138c4ba888f25421b541f1871b1062272c60589b1166e38b4347863d07c920c65448a5314261ffc453842f202e2c644be8b4c82332d843778b29023225544e487fb0ffe1d5c21792af0e8243644d892c5166d046608c86ef16522614271897517a24a8436a829b0e3620c44e58c0b13622cdc4de8e2c96f30e8455549bd8d1e05fa418ca8914a6284c3fd87ff0eae1dcc217883121b22de458c4331866217f24bec3ef11770c2c1ce883f082e12da1f7c5d9256909de00386ef0c722ca413b8b550ece2d843928a8914a6138c330907b2276380c82d8599031a25cc1ab8bd3058a32fa13bcb61000e1bbc59484e31dfa09dc56e83ef09c21cec75a43ef960e0c541f684e30cd20fbc36c897312fa2fb447785f7067d0fbe544866b1426323c468831507da1bec529866f03de39c445989051d9648ea13bcb610cde19845a687a916c23bf43308b4d0cde09dc1f2cb8900020f9213bcefd16c219bc00386ef00d20fbc13b925087df0a241938b07000e1bbc5948a8914a6284c337822f0c7218f44df89b912ee33d45fe8e9117a20fbc459866b064222e21f7c8f70bce074c0ea86e10ff216741f78187197918f61448327160e1bbc59484e31512284c11790010c7a2c644de90070cd6268c39c887b03a23aa445d875703f2300c6974efd96c219bc3308b4d1f521ea63d487ab1dfa2e127d4c17f083219845d78b4d13463aa464587a30f4a05443668193054504663a181189deb09e47f681fb13450f961f2806f1dea47dc4d14f519e3e185277ec6cd02d6192a77ad09b191532f63e285e911ee074c0ea86e10ff21dcc1e683c510f2057477a4c8ba0062dae5b58014989718dc30a4b89803a43225b5c779241d0ace41f833684ef192c32390411d4905560aa864a83f707ec13b82b28c7b07fc183806900da0e7441f84170c7a1eb413983451be2031a4dec64b248a053c0098f59244d1eb61d381c7097d18f641f81bf066d16ee2aa8f20883315748018f15140110360a5864e87cb17649544119881a0c1c13c81ff0565001e56281190e36001c39f8b550ece0f943fd89cb12ee309c1e943e5800e046402b873f0df219bc2dd81658296192a003c63916c2001c0b28b6102321e843d687a90e361be45c2874107ca38b4583907316322b140e28e110c5a2aac20c8add07da3ea220ccb07083232f425f84bb15e60dc42178f511bf10f960ac8ac516c238b43378b071512284c31e8b190792401c4dc866917e62e445b5416596c218e400381190e862e143a08b611c5a2b140b2814b02fe1a3c1f291a715ba07d45b08b19079226f472a8b8887cb103c8cd41658cde05fa08cc6f907ca059408c85bb158a2c1c6258b19106a1f340d991190c3e137a2ddc66f160e2b142dd8b19106a1f340d98325223116ee5aa87671a5e272c43a8a2507a504660b28b550ece0f940008ac50df216ec43087fb042a083c4e58af312ee21d467a9101195a2b145448a53142604645a687cd15ba27dc0fa8e550f0a13743f1c663191e17ec64541198bb61f343f186950d223bf408c45bb87ca16ec880c835253516ee337816516aa1d9c1f28ac51512294c50986f91632260c57987cd15ba07d472a87e3169a494429480cd01e22aac05e8bf91132227444b897512922ecc5f989f71a06021c52a91011eba137418c85ba8fc720cc2ed86cd0fea1b1c0b9862d0c9605440e441658df20f9400092bb228a1be41f287e3158a2c640b28b071897312c1e9c7cd15b9059637c83e500024aec3f383b30f9a2b741e981652222068423390031f950f4e1f286f900024aec3e68add07661f9c0b283d3222105965628e5503ea2c645798d2b02ca08541898da711e625248fdc5fb06791f8e00092bb0fc6451641a90d08fc719bc952925100024b0c30091fb160d18060bf841304f23fb44d18da11d520f4c1ed81511c350f9631c8b6107ca001e00383fb96aa1d9c5448a131cb21fec67b8a54800f2d845aa8725158a1be40038b190fc62c1c1fd8add244a309a1fdc66f1426294c5448b5507f62bcc3b3838909e626044e48cbf0c023d727edc98f17911f8e3378a1314a62a245628b5507f61d9c1d984f316aa2a245298981139229548808f5d0b323f6a1fdc7251a8e26044ba8fd71c064a8426e866b0fc5001e5b08b550e4a1d9c7878b071e962d8433786390766001c59b92c71c59001e5aa876713062d841e48a8914a6284c34386890bc6001c21f8b6d11a60fec1358f4d03ba3b9a1fdc7250e0642dc4c783fb12ee4aca003cb550ece2a2452991451eba13944e589c919ea22cc3968cbf22023d340038b6ca58f2d543b3861f09e618544c084f114a9436662990d913450f4e23484671f96156c3bb83d30e294b160a98baf13760f74352827f00250f961f287ce97132d845448a5314262cdc2f186691712272c46392b8971321d474e8c1111660d0426e831917114ae60b18c57887e20c20d4c05f172225140d445c58ee2140436f41a996da17140d443e596c22b1437c83e518ae38b2958c6e124d3082c1b351e188ae11647e54c578bb6) (ReplayFast.packedGroup 6 0x1d1450e81c1025a04ac0b689f09eaf102c20e841f0aaa19348fe904102510a0e103825305fe128c3c49111050527c64dd85e10c9a192c21489f09113161c2e489d48fe30e9c0278837038e18b461a8ffd1eae1a4434a8f7721fe286235ec68d000e1bcc35e8a5315122d6c56e8b550e3a1fc45a688890c4e448c59b8d332396178c4e58d3912ee0c6436b8d058cc627b2444c7f1000e2d6c35e8b550e3a476437986f5009e34146d18f5d0cde49447338d2a8fe3001c5ad86bd16aa1c7458c91d90de61bd4027868d211218b46828d2f1b463d74583866f085e34ac7f4839721b60f5485d85d51cde1fc40008587111214d286dc25f136626d45e58253131e082c67a8cbe8d7b1a3484480070dea08bc37986fb16b62c6435e83df21b2285465850d98eba2b745298a13160e10dc18a8d2f1396272443a8cf51166240c1de8c77099646ac1e280a503b20afc42c88c511b2087c1758d0e9963000485d85550b764a8c7e3852509aa268a35ec00716b61d7458c868d15ba2a2452990890d7a2114864871b143a05644748b07062a34bc4e5897711661b5c65886d4a1931fd484446bd800e2d6c3ae86f30dea013c844862d0d7a1c6c50e874721922c1c6978d05939627344bb8cf513423412864c14b02fe1a4434a8fcb04fe0f6a35ed0890d1a2b740038b5b0de600043fa886d22be49149238fcb1f7a2c1c18a90c912ee33d44598c7717d2178c27886bd1bbe2cda868d0c9160923a60a588e920ed34163ca85b517d31d746828be89b07360c57c87e115c5432621b83e1062a350284dcb7715e522262a685510a1d21b62ea92a28d1b1f34844410f991e2e44444886d0d1a01340874e9f9d3e1b22844c0072311405e0f88b4a9f53185428383911dfb290473a91429deb16d43ca49618442436a336c05f12c219b276fc9b504a53b2e1568fbc9d7f2d7458d926b16113aa63638e9f8a4a1852737c5d50d8d396659a81f11671001e0038b629c33102c22b920d07ad377673890f310912fde36c8bf71a1d365e337868f038a2cdc25d85e3085e235a65ec1a11d3d32c62f489ec99430c4c0fa83751a8e312e08c898098730c5446b4c1da0ee052c601c2d707ad2e2618a8bec906314fc41849bd8a7e19224cac5e312ee302c67a88b30daa2f8453c8cbf06461374732497d86061de484448578712191c2d591671bba37fc32547a991e60d621a6c73f20061ea43fa864d069a480c917841f23bd20c638087b3931625ca3d4c73f0aaa43423d1c0171871106685e8457097504664ba89491cde269a031c39d03fe094a003c06316aa1d9c00386ef16522a245298a13045e18e427181190cde368c4308985139627244bb8cf50e5a32b45e886d514aa24040e9872909ea2cdc3478b4d08321ecc58344199512284c1d98663191e234449b80908233001c377811900c62ca42718b551512294c509822f08322c1c3d18b4d0f52272c4e4897719ea32b45e886d514aa32fc0e9872909ea1ece1f781f911ee22d46cb89a68f532c1c3b38d2f1eba2ddc58c842f04ee2bcc03583910c9641041b447a39652138c5aa8a8914a6284c41987cd15ba0c543d189cb139225dc67a89030c7a1b5452a871b09f23c4475f47a38ece34bc7ae8b77163210bc13b8af300d601b42ec83910b3637b45208e751345106600386ef0232018c59484e316aa1d9c5448a13076610645a687a31b4621844e589c912ee1cb465686d50e52191c29f8663183a1c223d1cb29169a138c5aa87671512294c50992510cf619f432586470a7e3c7c3e68add0f463d7489b89cb139207dc67a872d197e1c2474482bf16d91e8e21787a31a5620d4205830b24191e8e8548c4a883304645d78063000e1bbc419816500ae192c3fa815107a20f3c2058413217644b42ec89a30d9a1b1c90a81c90c4646921f7c31503de32c44d340919c7a325a031c1190fce001c377878d0df60fbc594806308322c1c04889cb0f9a2b744bb84e317a21b5414d8a5314260c540f788b31ce2178c4ca8b370e7a1a3c32f8b4c81231064583873f114e37e43ff809116322bcc217883506160e4484587f510ae12f43588e5f083e386220cc73f000210642aa92a31f8e1ecc3d2911721b1106639f90bb215e400c8b84063800e1bbc59483ef02321064583806313962724605890313622cdc3258647025e3c7c3e687a915ba20d458c843719d5018e8008b070e7e229c6fc87fb0ffe2c645798757085e20d418583911cea12f41b390030e26192c4d1818f00c5106620c817e8c0342ec3fa43ef82321cfc33787a322462cdc41987cd07de178c80087f515ba0f7c20e8b190c022c1c18a8437116635023d1c1190cde1cfc00386ef2002192c32385551e3e1ea43d191ff1916268c056861c8f53191c2aa864b20021cfc3fa841d02de1874300904084ef10bc21b8447163209dc579463d92ea269c76f86d888330c1c39f841908263bd228ec12f19d50fee580831515ad09de20e83911859046631c827702320fec5b043e593f629cc59287670ff639648d140918ff61ffc4538df90eae10bc58c863d15e5022e048808b14ee13ec28e41198df609dc00386ef0c72284c5298a8916522d844c2811915ba0f8c4aa89c90ff61ffc3ab842f07ca2c1c4538df916322bcc716863d87220c2c37783ef107e12f425b81c5037e071c0378ca100a6))) (q (q (ReplayFast.packedGroup 6 0x1af4555803d00022d541178b19169a06c41c0871d1512284c05e82751b4630fc4e582ed11362832000c00716b600f45aa871d0eba1a3456e86f5045e18e4000848102ca34cc4308da3187e13944e589c9139a0ae44bb872d13421e14795879505e2162c11fcfa5123e23820b2d089000220dc35e8aab0d1a2b7405e800716b600f45aa871d0eba294c37986390cde47e47fe81a502ca2cdc2f1884b09ca08fc4c7899f13963cac5e587970f2a1ff47d282b717d108fe4bb889b19ea22cc36b8a550652180c08541658c3e2852000c6bd15561a3456e80bd21121acc003803d000211e45ad8b550e3a1d745448a5314261f9c37a822f0de618e458c8165047d072648c8f5c82cb2c648f981c90a7e2c1c4b18f2a8003001c5ad803d16aa1af43468add21121bcc37a822f0002059412582c589022d3438e8a89142609d44308da3187e272c15c89770f0a0bc474488de84eb2d3438e875d1512294c509866f0c8e14fc795898f13221cb44bb8cf5139a26743c283bd0ffa1e541628e89084d092e00386f30dea08bc84486bd16b61a3456e803d000205945a68b550e3a1d745558a8914a6211458c83810fea0f7c13a86470a7e3cac4c7824b12ee21d46668b070daa02ce0598ea88497192c5448a531426104c20a8baf0b36092c1e883cf1346448c59b9215105a2bca13ac66f04ea368c4e58875199a02cc682424b882a104c3258baf0a52166c1e883cf232616fa0b2cb550e3a1d745298a1302ca20dc3fa841d081617542c38b070a7e0c54795898f13221cb44bb88b31d5a27344ce86d70bd23d943fd87fd0f2a07bc426842682cb2aac05e875d16320e040b28b07062a0f848dc8d2e82cb2c645aa875d04961a3c0b281c884972aac05e86b316aa1c745448a5314261f9c31c823f966e178c74f884b07ea137411f85e310c230fc69c8cdb05720c5c18c8a92847f0fd42f1838116aa1d745448a130cde1a24323853f1e56263c4c9887519ea30444338f87016629544f883bc83931c748f9868f0c3e14fc3258f2b02a21cb40e4899d1dea1b2201ec00716b61af4555868d15ba422437a822f09be2d3401e8a1d0e8e08fc03081590e361d745448a5304962c1c1ec85e70bd20a0c4b98bf30ff619bc8008a8914a6284c337867b0cfa191c325855b028a05247e589a3056a07445b743d99ca238ac4ce82738d6a1e52125c0bd02b21c6c5448a53142618e40a5817f21a619bc579824b166e178c4258cdf21362552125c9bb0c9a47841ec423f8df62b745ad8b19047e21b4583423f8fe2287201eccb10002137c0038b5b0eba1a3456e90890dea00f45838d4b000e1bd4844868d09be0004658803d160e2d6c3ae8add1512294c35e86f3258609cc125806b02b2107c914823f0cde39443fd85e9139625dc141c6d713da1b5201ecce10aba00f2139c00716b61ccc3988cb10902000426f875d0d1a2b745448a130d7a422437985110dea08bc2ff92c3007a2c1c125806b02b2107c914805f10f608fc49488e11fe219bc7e58e510ff60ad42f389cb139a0bc467a89a118ee1e742c6850284974224003824b05061072125c0070de6000496186f51a0e3fc42aa922900de072c11f8fcb060a45c4139824b096900f6670855500793aa664a89ec9963137c37d800716b61a3484486f5045e1bcc4228b1921920f7c65890d89a97448c59b88e98bc6394226fc00716b61a3456e86bd21121bd411786f309be28743a38d4b166e28740ac87470e8a1c6c359875d15562a245298a130fce18e42f18e9f163220dc20f92ab11d219bc7ab4e9f817a178c42584e50eba3a7c4aa8981133a29e41de879705720bb464785c510fd3a7e1c080bd129200ac3364d4b8df62b74347861f02fe31cc5838b1910db0f8486c44dfa112001c5ad875d0d1a2b7435e86f50de6000443684df166e178c8af8ff1248e3f2c8b79111160e38ac72889c90cde2ddc32580fb15e52fa648d8426942b1a3c75447f1942a23a226fc00109be1fc24f8c2c5084500f67f8841d215e116401e449f962e434456d42838aaa341a11fcff10c9614a46cc85bf143245bc11f403d883a1fd48578fbd093e31b48e480151b7200f414144df906e21b430f87f52176137a3f8c001258621b4347861f248e192c94a8e9e8d7b422400386f30dea013c35e83a70fe22d6c3ae89f116aa352c33792510c4e191c29f8bf51e56263c4bb8cf517d1352e38e91cb10c230fc4e5820b05c625dc6a582529e2f0b540f2822c93e3001c5ad875d0d1a2b745448a5314261bd437990890d7a1fc45a6863913e2448c59b8fe90e361d1450e81590382178c6918e5109fe1404583814b1e2e46c40588af31096426c4aa89811d4e2ee41de509b89ca0c4c2f18e5112ea1b5c0fb89ed10b6037405388a905d205046058185139620027f4cb37000e1bd437990890fe2448c5ad875d009e00047f485310bc63944583840b25463384857855b23c13fa659b912316b61d742f18d2309e214d45fa8ce11eaf2c1c728ce2b1ca133867e38f2122be268a4f8c0070dea1bcc84486bd0fe20e9c027862713e2001c379862716b61bd484486bd0fe20e9c02780011eae3fa44b98d0717a62fd46708c769fd3001c37a86f321121af43f880012586189c5ad875d074e013c6838ff117ea15545f4922917663f2c4e68fbd22de2c1c72f909a93e3) (ReplayFast.packedGroup 6 0x2b8c8b28af89c3b0c6c57a8ae71c3a41726adc757163e2ce4275900509c6356a7f8c5e311621f1c5d988fb120213426ffc4651dea430c00a8013002e355e4b2897109f61c9483d4a0d8636178c45887c718ce2ecc27284dd0dbe1b844868501043a2ee405b8b6c9327412c4064707977a3f2a346c1670cd90f6687a83d8890b0dd456e42c586363a7a11fc3150f25053e383803d0dea12140a78a0d0e0e2d6c0a78b550e3a2c1c2428481058a1d5c37a822f0de600f431c881f1a3e400c5798b370636178c5f688b30f2622c463389731336263c280827509ca1b5c3cb8e07052608fa0a7c485058a00f43bf87811f9611940a784c7903e20420a7c485007a0b143bf87811f9611940bc87570e0e1bd45838b5b1512284c5b0872f2002192c323814f028a065c2aa870b13461a347fa806f03a22cdc5798305063607ec1ef87eb137e270467a88b304ea1b7c2f78422898b1c7418a89bd17121e4c219843512e614045b687851d11121601e8707098e18e45ad8b070dea08bc58c84c522462d345aa871d058a1d5c5298a130c96191c097853f0b56381c3c3898f13261cb415a897710ea241c4ce86d70f2e1e5414983d319d610d42428ea119f12f1644c8bf8898f131c3e68bc4998b4004911864a978b131c162803d0f021dfc7e58b190e0e1bd45838add062a2f14325908d025e065c7fa8af31d4610c44828cea978b0b1438386f3160e00f47f8852901de2e1c07b8aab169a2bcc2b7c4310421131e16286fb16321c1c37a8b0716b62d84397900707ce26fc4dc917112ee2ff462a86d5098e00f43c0877f1f9611cc67a87570f9e0e2c95842c58e0e1bd401e82c50ade43fc506cb6116b62d5438e875909e626743cb82e30c96191c29f8bc9131e26444bb89c118aa438c6e281e9073a0f7c1a28dff08ca063c25a49bd862a1f1c4588907132233ac703812f137915be01e8707160e18e45ad86f5045e0b1458c84c51aae2d5438e864b0c8e04bc29f8e071326241c67583d2898b2d5438e87591512294c5098b61200e0f9c6c889bf138244c45e2917105da25dc4d0899104d231543ca8e070ade13142c58fa5127e22f402f8003001607e421a8131063243aa162c03d198a43fc66287cd007a2df4662864b16322c1c3838f89141a2bcc218831b025e40045a686f31512294c56e917d07c208445559111222e14a4162920f019a410438d835b02b223cc4ba89490daa1b5c0b2833aa2233a8c877c905078d28368888a0c998b1c1c5ad8b610e5e2c1c01e881716fa192c423812f03322bcc6628fcb08c62c62685c46308ca3f2a662c31b07ce401c2188cc4908f211c8778a0d941a205a263ca5314262bcc18d8431078e0f1445981d505d6131c0528d0aa2e30b9c3b08d90a2bf33745675145959e340c54e513b8b56158289bcb1715e235ac56151239f122074825c6470b56412c408423f847e0bc2851c083214544662388816a22f1fc46cd511188e6205a5eec48d091e0adc0bd8bdca1ff207c40650f38aea4ab286dcb1707c22b6a868c82b1881432631180f8a13720ac73e50898a7e381a6fed26d230a49bc6fe9264908f211c40b49a585be119449c90c3134a3852801cff1102120b640882df10593ff62ad8a2c9fe30b7c3f8852906ba28627f5d25d01da3fd27f4c193033a04aa7dad14d20de2bc27abc199102d3bd6231846520713b5e18284b49d532c2459c8af5134b178c4d24ea59526203a74fc215134e3b5a710cd6b1a972ed46594cb1975e01ea0b5c18f02d6477a4ddc19308e91e86239847122f220348618013002a005c3ab890112c91c1e01e87070f4226ec6b18a5588da43924ddc81b102211b42378a548f4300f490b803d0f423faa0b4c975111e1cb40b447a1807a1c1c236846f1f9645e401e8b61104e38b2383c03d1376206c3d0870722f2358c7e584651fd51e8601e89bb0f423fac8728d628f432c6401e89bb10360a6459b8b071512294c509842f15262bcc18d87a10cde349c1b983d28f4300f440d87a108f3206c23c49bb807a26ec4148cb1007a26ec414846508c62952699c31b07da3ed2682cb85200526ee5b08b07007a2c648ce8693104e26ec59b85e31fd60f9c2178a9315e60c6c4598905062133863308b6099633fac6b18c538efa203a5f4cd6b15e52a4e239847114ab45e47e54a0d88e23f2a383c46321c9165e3be8e208117022c53942998d46295450641699c0632943928fe7005215d41ef816905320f54647825f126e1c0c2cb870694ab109c29491791fd61df48e34a15963e2b442f18b888f4345e44068feb0f421df43fa87cd084a191c8468d730ac12836351842722f23fac3be87f11bc921b68bc886c93e325e448049bb8d26319421387f1239e45e43be861f1bc9258e3be891988e2203a436c80d1fd61df4416c47320711fc6351819d03321a3432745fb8bf61b6235ed25724c61c9480390528d1b14a47524603838a1b322cdc3a7097914c62368c5300f9137e86787ea88f31dd4406427d8aba09f2213c6a310190f6623286a910250f46075803e858b1a8c31384e901d614a213acbb313421d8437082b90f2d05f6398817d191d092e298812c82fb021c19e8e710da617f20b2c0b913d900f60008b62800f05f40da4001800e1bd4117868d16b62b7401e8b5500020b1400386f50de614445ad868d15ba)) (q (ReplayFast.packedGroup 6 0x2d3c5568b1b15be47ac1084ee5942e2a345ae8b2b16ca2ce43ae868c9d632b0c5788aa915b607d405e8bd69d3b1cbc6994e9ba3b21d645ac4e8b829e40dc3ee89929c8f00548d04e319dde1b7a3f8d0370fba20444c9880d0fe2413c16f8de48f23462c0f887908d1b178c271890120b6260439987310d19388659684e3228d382e57e8d91a0ba2bea6bcc2ed1b2135be5828b35229a444c5548af1193a3ed44aa4d31a136269400b8015002625cc00f8d4312c9293639781f1165a293458e4cb38aaa191a581cb4f16722d745468a57142e2cac2718c471a6219d433c892d125625d45e98bd10daa240414d901095072094408880d0efe3bd22facac315e23ed42fa4a4da31a350a49ac8251022203423184650efe400a1f1c8251881061e0a7818713ce0f8c58586eb165a1bb45648b0320fe39843e58d7915c10f8e1f1814f0dd62cac58486ed126a41fc59c85e30f962b7c8ed83151add24d61f1814f1612061c4f386ed15050f8e0a786eb030e2c0c83f86ed07c60a6449a89f314de2bf455a914b14662bec57c8acd1c1613ec27183c906fe306474e8669257124d637686eb126a2ae45868a151c622b4249ac6ed219e24d4505cabb161e2b4c1bf831519e524d686787e98bc613ec27182fd062a38ac7d78c671166260438d89010ff235023cdc31b1ed517ee27184fb1c1e17ec11a823b125a24ac49a89ef15ca25d45f98bd312a6219c52683c91d223e1c3cd8a0a8bf72a747108a9887c7053c375907f0df61bb452886390bf627cc5378afd156a452c5198afb09f630643e58acd07c624b44aa8981046a18246598a9b019a3ac40e3862f025517ee0a786eb20fe1bec37687cb0fd22ae450a8ad112e6239418a83ed03ea17ec19f47b790721bac3768a510756071c317812b0d9e3ddc0ce87b68fd31bb409287e915762a84569831507da38361c18cf28fd31bb427d84e30bc6306470687e915620c547458c368fd3178c2718235125a24ac4ba8e2b17a6254c1dc8e910daa28ac53389010426321c33587e90ff20eea706ca97152a35e618a81f51adf2fb44b98bd0824b071c31781249983138c11d4c5d83c201022b3c56724ad30c627d8c19086e0f9c4c0898712ea238c748866b1af2321c3b983ba94174a9c1098a0b09f613e453b8b929607053c0c389e70dda1f2c525c1b324ad282e9538cb30dbe29ac3b88b928acf06cc14cc7cb029d061e0a787d1030e0a640a786ed0ace2a0c5844567829e1bb414c81870dd6159c5418afa8acf053c3768299030e1bac5058a4b0f1a159c5818a838f9606ca11dc047088e0df411d456789c61c943b38e0320f625cc4bd803b09e213e427a8bd3131624cc30a8cbf17921c0c330862903b22afc5038b010ace2a92525c2991dc9282e8bf887389c63b9493287250ece416c9374187829e061c14c86ed0dd618e483f88578d66215c59c8b6516ae285c5468b2b0bc613ec24b84e31aba1b7c393872913021a36603868c90af21cc5928b2d161a215c57d487389c621cc5ac8a0b14962a0c5608b33162a35bc8f283c90bc613ec7068c1923da1ce43e5913f18ba0dfc95c48738e4a21cc5878b3b15fa3f6c787487389c6380c4b98bd309f6334c439485793521c9478745c789c644f22b3ce991bba0b162b389410b8d061e14c814f0dda1bac83f8187058a2cec58f8b3916663f6c2718e0312e62f4c2758cbf072a49a2162c2c5072a33045848b651656125c48085e309f6260442b8e2b019a30c456f4cc199822ae45928afb0bc6356c3928bed12e6432a660c39509f6178c4cace4710af49a477942c59fe233041628f9723e224044c0897509c647ba0c3c299029e1bac83f86b30dda18e4217904b0b12215c3ab899516762bf455d8b1f16722ccc39284e31c063a6c4b9890513962f4c40182132432061c8a982fc932b053c37586ed053241fc82588570eae174c21786b30c7226545ab8a17151a2cac48085e309c6260482d8c070e4e1ca4346c68d0bf926560a786eb0dda383455c8b25132a2cb2865cc2705f9412e8258b1f16722ccc7ed872509c61b544b98bd309d6117422f90c2a0ff188481b504b885e3fc422e845f219624e481c80150026005c534896512e20c542f184e30e4a319a7f8c5ff19820b147f88f9795722c9457d8ae70bc63e5c6a34ff198d22402162c9a9250e1d9c2f184fb15820b1457748578532053c37585d310ae3fc458f8b3916661c942718e9b131e2ccc3928fdb20f613c483f85b29fe3188430a85a78b4e191a7edcb3b0ece2cca6adc31505f9215e14c814f0dd6215c5848b651656125c6ad890090af21b40a7842f0dd6215c7068b25165a1ff427989c89c1b24044c08bb312ea27343fe84e31c19356e2f189811aaf38ac17e49958e4a2bec53989fb0d8e18bc54f8647132a14fc7ed4857829e27842e980830dda1bac2f189a909c61b340e284a100de459c42b871b227a319c4258ba91382317419787ea93532c943b38b2c90db153432342999aae053c410880d0efa20448bc82990dda1bac8258d5b10da11cc8b090e1002626a26adc7571ab63fc470e9256a097119477a9003802a37fe00980171351355e0a78821101a1df43ab9179053220443758dff200621b4239916121c2430c0098d56a0071e943be875710421bb4375847503261b3c3178d5b1fe21f1470e8ab515f6) (ReplayFast.packedGroup 6 0xe7c1d491568e6b031c3e591570cc22c2450b8a57151a2d945ae8f8715be0c544748ca3155a02f439a8af506ee2ddc4e589c9139a21d445981191342021c64a81f71d2e32ba39ac0c7161223a45ae8b6519021cd45958fb917363a1438d90010c8e4a8c77e855b2452117481c48e996ca2ce489288e89947012c31489c7206d320631286170c2a3ea407b85090a0e11747a049c78c62013c5cd8e850a79147610883ad1559031e063851d169e281c5238a7f16022d4458983e7086e271c3e58ad707f62a0c5528ee90c522bb430b8373019a30be0b18b0391ea4152541c3811d89298e7a3816293c7138c66449c78a3a2d440638b13169e2c0453f8a47140e2cc42f187cb15ae0fec71588b3139226fc8e289e3114e44543358c9f0ee61a2478549c58636269c4798f7e8a3b27143e580c70cc22c245b28b1b23d62b7c18a8211155a3ba43148af506e6308432589030a3927163e580c70cc22c245b28b39224a2c6c56f89178bc606de74188a6818f1f2c063837107520e541d581b7169e2c045a88ad7157e2bb477f8a29088e30bc71241b7a0ae06dc82886250cc208120dbc661122d031e3e5883b0902012c3f289c5018e2d3c5038a4714fe2c045a88ad716620fec1f685e31c562fb444c89551302251c472866b0cd212448c28631154a48f405e8a791e5e0cfc55f81e903ee27b4185825d1722034402288ad036e0422248c5e311622ea42718901220a1b543ab8490818f031c4e2c04b10761f94312864b0c8e3d5478f861d01ee410403580690e56117450c855b0b56167c3a987b882db0ddc69340c7809620ec3f282fd0c96495c9378315018e18c46cc866114ae2a3455686630bc602f47158bed12aa251c4729019186e03444f68d0319020e0c1858ac6818f49bc8c284fb0cc244947d740ab815605b4063497996a22b5c55f8b4919422bb249ac3ed19e5245e5b28b3923e2415c50b8a57151a2bd4563912515be0dd469348cda24a46623f8cac3160a2b6c58b8e7b226d053e8af8ab08097053c3e4804a8faf42948a745f59cda3fc22b3d1291a5914a638e89c486c713ac5da8d0c86ab271c6d342999432004c0b8422ba0ae2b3493a8ae0830f10c493f416b83de2f72025c299030e053c0b5804b06aa0d8c37885290c4a033430a902d10462094690856704562c222b3cd2120ae40f4936872f09be26fc4bb88f5184e49e455943638fe2053a1aac2990096415c0b58187029e0d54378836316122d745638b3915ea2b7c2f18375042a159c5418b1b1cf6328a2b3cd3516ad0d8e0a786f1207a415c2b387d71022203421787570bea0d8a3ebc823104a245a2fac72f0de21f5c2f185f518ce22cc5f689a70c5639bc014890512e626049558c55254e0a247f09153184e298c559866b141a04dc4f647d795a62aec6998ae88beb178c4d389810dc2198477f4567960a23342fa882512f10d560b5814f030e18e41aa8a17151a2d745958b3916061acc41189790d190d560b5814f0532061c1aa87d70e5e159c57e8afb09c6495c49a905a8faf1f5c93689358eae40aa1aac187053205ac0a78825101a2044231804b20ae0d54416c35d1a610d5649a911f0bc6269c4c08dfc809705ac0a78299030e18e41f1835500961acc7c08823085e20343ee86f11a9a2c245638adf163620b47ba877f22e535363ab8363919a1cbc4ec8ab515f20d8c56649d99a9a178c867872f09be36244df897719ea22cc62a86e1062a08c455848cd960a45345618adb162e1f7e18a903e8fbb1d5c7b587570fae1cbc2b38e0a8faf2c1459a914d164e2b6c48083151dcd0d560a783550a52189407a80f70c2a1424283902d143213a43ef84711e450d560a78e8b206e1f744088d49209e11cc6f2404b8fae14443788eb11612295c5468b5d158e2d3c59c8adf23b62c6c2f18315144a0dfc17783e111d623944a48355119a2ecc4a98913086a10cc11e8be113b2012a758d26d24ae245e39786f109be26fc4bb8c550daa4a8426e89171a9b2b4c18a9024922f33d495385e311660fec19183151562299c33189168faf2c0c93692550acf1cbc26f89bf137225dc6a18a1482d7053c0b586f1030e18e42b386b320fe1f5c772915d0fd30bf41f6831520962cd45af87e9164d1f5e77287a9a2e638848ec8e5903e22c9c889907a8acf053c0b586f1030e40443eb903682d70a640c3814f0dee28e42b3862b107a05ac82b87a91bf613c429286cf038e0bf47588e9d158e2d9457a91f11f0e353274ece9d22b91ea60b5829920ae159c0a78187147220f437b862b1cde4aac14482fd21c645748658b5f229a2b0c5788375042a111c71587a882d7053c0c386f7053228e42b38395107a18ac73792ab00d2424c365864b0b9e05ac820845d06d1438e5848a1714ae2a345ae8ac716ca2ce48ed8f87062a178c71587c717da26044e488ef12e6084c2e28eeb1ea6393464788030d1221fa865c31503e21cbc5648e611d19412e0f8872f165a39842718c669eab192c3238f1f235916468ae8a4d22ba2cd45af8a0f150a45345938adb09c60c547158c67220a272439d85730cd63d542c850118f222c0a74ed1af15922bdc74e8ae094733fc48d4915d03e228e27f8d25b16bd3ed68c587910e693e5e16d822c9f0f2d743ae8b649ed7285c5468b5d16561a3459c4ef5907a12da777cb0916ca)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xdcc61741878166031c3108617013a012c3f287cb205e08d451c8db5208502ce06380b3107a02740258187209a457457e880d02aa1d5c6c8422b907a18bc1d587e4830f031c059883d013a012c0c383950fca18ac1f1838e830f031c059883d013a012c0c3822b0fca0e7c1d590571ade412c7c0880d08c612742d28d30845720f43178d6f03e21e6c7c0880d08c620b20c3c0c7016620f404e804b0c561f941b8839f07520eac82b815506c608ac3e38e9d11de28a45614155907a18ac3f28f9d1f0102ce04e80c7016641348ae8afd1f02208c406875705be417457d862b02aa26ec7dd915c816702cc04e80c7030e208c1c7c7e90f51061e04e80c70d661f2c2c887cb018e1acc31c87dd101902ce063862b013a0e3c063809d030e02cc063862b013a012c3f283ad074a1fc451c880d0eae27621d1c31b06f632da059c0c70c560274059838f82aa061e411818706c745340f88e60846b0e641c78a38830f1f2c17e90cf062a22cc4df919109be1c6c397849f16bd055604e80c700961f943e5839914723e04406842f1a9902ce04e8155166a29dc51f8b0f15d22a8439783e706360dec3f5919f137e0bf443a80b31999055604e80c70f96178c8679057116624140aa8f81085e0c420aac5e320ae22cc4df84df0e5e2d7c58b8aa915e2402c56d409d818e012c41c851d06e202741ca905f073e0ea41d5907f20ae05548a58acd156a2a6c0078afa82ab055458f8ad3126a2aea0aac5e317da269c50a897311ca24ac4aa898110964a841dc8a4901163ccc5f0849108862ae47948ad0813b031c41c809d0c4241f483f409d818e14740c3838f07320e6c04e914b159a2ad454d800f0745027628e8187071e0e6c06383711072012c04e82fd02aa297c1f4409d8a3a061c1c790cf0732031c359809d141631aa04ec51d030e0e64063862b071e433c1cd83711072012c31c85e3013a0fa442b89eb1456299c5678a9715a22b8455886fb09f610dc60c8235186224b449582130cd619a41dd85ec813b20e47c0917908e211cc8b087a121c23c6c0098981013a269a0c3c0c70a3a0dc40c3914b15f22b8c1b1862f074a0eb452f8acd20ae2ad47b48afa86c72be457e8a9b06c60e8e8418afa86c7138c27d8eed193a2ad44aa83a3180e30dc5664187818e14741b185fb161e0f9c0c383a5075a297c5058b1e830f2ba418d8b0f08620f9c51f8a7713fe20e45508a5f163e138c0c38b3b150608ec56983a3157517ee41c804b0bc617ec1d283ad20ae269c479898114be124426845fb8bc60dc441c804b146a297c2fd8a3c94bf20e483e4a3590723e045e0877d08ea132e0c986ca86c7031c28e88390d66012c315862f147a28d44ff8a77147e2c3c6358ae907ce0c6c21881870f36297c54183a315a5061e57484310636138c53b89ff06e2279c5e08b330eae4014701836320f6319c4b983a3099613e45e98b8317fa2b4c0c386e0946b20e4315862f147a0dc42f18a350bf71e6c707884b20ae0c6c1d18ae70bf62aca51ac37110723e044f38bc1085e1d5c70e884b8bc6269c4798981174e1244573451d818e20e402587e50c56188431780530a3a2a6c8a58afb10962be43e582fd0d86003c55a484b90721f943158afb09c6188457e84fb0c5e2a6c5198a6f13e6014c51a8ae305fa055405e8c3707022c2c425894b0e721cec60c92b8946b13ec06b8c9d1dda3bcc4aa8ab5041625d451a82588a3b031c02588390fca188428e862f0c56014c35987cb0d860bf41f68315142a33046358d219c1a2aea660c0bd07da0c542f18bed128e26e44728c371ffe1b4c19f46c38616096c12e81e12156081c25f82af0d8529ae3e5905694bf31ac5748cc1157528f654c831b142914760638a3d0a391e6e7308b2d16762abc57b84fb0f3528f602588390fca18bc310862b0f960bf40aa831507d228541c08b0f134a2c3250aca9f154226962f18ee709210fa618a90cf07d226945878a9d147a2c324d2c315134a02f419d88eb11ca21d45d98bed142a12447308a77147e10dc0b149a5862a2abc5118a5f153e2a8421b89a482ab20e47c089e7178245e4238847302a91476063804b0f9620e43f2862f0c4218ac82b851d14d62b845678acb152e2b4c580c5e3138929ae8678b0116622bdc54c8ae513de29ac5178e0f15052cc61b9837715392c0686783e9160202f419d88eb11ca21d45d98bed142a12447308a77147e2c3c707816296032abc54e8a2314be2a7c5508e0f134b058c67a84908a3b3e045e0877d07f7418c23a40c7818e026c06383fb07c614744d2839f075240f493686611b3a1cbc56b8d33157d269692a80c707f60bf428e83ed134a26e43f5872f24d92696412804b05fa1f944088463085e20341f18bfd22a604bc32785ab0e6a26921fdc3fb0136031a51ac1e917a10fee3e58b31018e147483c90370c5219845808b4b16260fec56b8aa5219e1cbc1c08a34966314743308b4b16260fec5988ad70bc634367718b74995f0c6c7498d6a8e6b18948408de48a3b031c5e0877d13ce20848bc881120c6055600980170c8e44ec0358154818f031c39a8c8119461e445848b65163647ac6578a390a3a2b7a657c38f074645a239ac04b018e328c39a88430fca1f2c6578b0916ca2c6c8f58f8715be08444748629155932be063879099472d3c80b8b509903) (q (ReplayFast.packedGroup 6 0xc542f18833134a2fb459488e50bb61a2c363862d1555223631685db1bc5059604e8b19013a2c1c5b08315166e178c5f689b916ea059239ec43519d5059604e8b0707c22cdc2f1831517da26e43f5871b1166031c193816516c610dc6a0912a82cb2d6c1f085e3062a2fb4472868b1556269c4aa86b314a62a2431c87f702ca2ca44d889a712aa13ec304818b11622ecc5f08c2b0dca0b1c4b341658bb618b489a40c7813a2c1c0b280c6827b175c09e40d58fce2d6c5298a89142603547268b9100be200c4cb87670ee61cf45b680db050505965a68b370bc62a24509866116c22e244b9888d1c56260419a816490132d8c92884c58eba394219ac2bb1d1105962f18a53151225544e488af17c205945b642bb8e663be20b2cf650ec22d8c3708d1f043a2bca063c09d169a198404e8b37160e0c9c0638b2909f618e458c8b4d0bc6294c5448a1316c20aec5ad84c50df6138c604892d12ea301c5e885fd0172059c19a81648577027415d8b068edf0fdc54143ff8ede0ffa1d0d0c107410e7e189839e8a271a94404408d811a144a50ac31914292cce3c68e9a96630d6c06f80dd221905f6399817c94230e045084353987a0d4a0d4ce41035110061bb8400816f392405b46c3907e1b0a581c7f71d292b361c08eaa86ab0dcc1aa4ab385fe38621d0c3a11fd52a4e3e6870e80ab1fdc02a47b78a02306217ac7b70455023e04782f491ef009c47b4a3188ae28c2524c197232903ee04080fa947b005c7a045138046144a386c70d20cd28d641d905e900f40bc403497d85022e5204fc327013d1b06360897c94530c4c82a4a158bd23e821a6c835069914c63c0853094171a7c84d4063860a018a4f5c3152421276634c90e89377176c82c4521876614820aac48102a9089e347822693471a4c7c449378ad24a7a099c085026524d62b48fa49223063c76348af9392255433c844b1d4e2d8c06f8d1f15e522365a68b370bc619845b083151512294c5098b5b1c5625544c089c911622f845d4865f01aa215c5b18bfb0cc6393242bc83522f2342c24440d5906a1e141a68b5481132f845448a53142607a40f781f503ee2b145c88c8f061621243cd84ff15561b9436f860901aa02223cdc3a72045031e3cd809d0096284c5298a89169a2cdc56e8b190fd22d6c0638aab098a22343318856911b2b741b88e5522fa2b14027888d115e03a41b4847308e237c2457d0011345223673a822308e20a9a10cc76104321b8242bc6fb0c722d6c1f08315166e178c5448a531426059405c833b11d62394476894917522ecc4a98c1312262f842fe8dcd10ae1b5c399884b1d75215e0fb86d304ea3aea0b2c3e10bc6059447588e512922ea45d9895312260a0c5f0865f1b9a1ccc647887f10971d847ec86e082cb0f8418a85e3067635540fb81ef02ca197c1f08c8f172224dc42484ff109624546e68857130e1b9436f8fd911171d7c5b6485791c6222c30286750a95212e27f8c0b19ea22345f0854a898b027456e8b3716322d345aa85e316b62a245298a13098920b65ad8a8914a61c74141479b813a1e6c58347f1887e1dcc400479b813a1e6c15dc2bb08f21fa659b8add16322d8c92889168577027415d8b068fbb1dac3eac21d0dc11e8633b8da285771e6c04e8b4d013a2c6404e8b3715ba2d542f18315134e272415d8b630ece47a215dc09d15ba1adc8be82ba8d6f206c549848885772b7418a8b370bc6269c4aa8b8911ca24445448a5314261e3432f831507c20cec05c8dc91aaa178c51281f703de3a2464788df10920aec27f86b70c091e6e8ce809d8f92027228cc75d1f721ccc2e087fd0a320fbc4e689cf1456299c5678a97134225bc0d8879d0d7616dc1738e8921210fbe3ae8fb90e621ccc27187fd0a32272c4e48977125e2f444578e4307dd17ee9338b23161a2b441088a9e8b2310dc6978e8f19d515d630b90850c39149e3128617251a185228ecb13162a1274586449f955e2b841088b1c893b1c747dc44958f86379c2ee449186762e244724433914604fa1f4c80d102245e43be873487c7407c12d43bba4560e962ba866c873f02f41bb8b9e871f18c43ea42358c5e078e1d687e482ab2cc41bd8a96818f0f8418a85e303620e04108868b086a10cc47288ed1292254c4b789131aea12545b682ed1d1102ce91781e30e2d027602580c7013a02cc6fd862109e2055441e822b0f961f9455682fd072a0ea405e8af5158e476c5eb4155844e37ec27886211612055452f907e82ab2c6c5b28b5d1f0e481c63b40b3813a2c2406386b3009618e459c85e3016620f40aa823516563b946ad89a4846b20f4584905f0c561f941b88395073e0ea47548adf21c62b1c4728e5c82ab20f440681550f960f8c3ab8b2b20ae30aa059c09d1672178c58480c7009602cc5b282351d7e355c4e44235967220e48418b2b134a0c540c3c7cb15bd02ce04d809d818e012c05986210c2e027441e822b0fca0e54821409d818e02cc04e8dfb0c42185c0c38234844f188430b82271bf508d68ae8227904640b20c3c0b3018e41fc05980c71bf6141c28486210c2e033404e804b030e208c1c78ee9046a03d407b84e91e82403c3e5822705a228e412d85270d924a54325438f871e07c43978af7163a401c3e5831b137e2c0c570438f96be283c5278a85162e2bc490582fd0636) (ReplayFast.packedGroup 6 0x13163498b630d2a1a447e585e30cde2d842f684c516b517b62f18e2b12aa26c459489c91302294c5448a13107e0c0c2ed8d8d0f861d5c3bc871b10062d5438186690cd609942e28e4c836f027c04480d50d262c1c59b85e30cde2d8c0db8b1881ab027c5a68b07062a2cdc2f180890cde17b449c8b631c562fb47d78955139225cc174919d01aa20245ad40d58cc614043c6865f01a924e618a8b370cde1a9c6b18d0b19c2207c8728b5b056a178c5298a891426236c5f68d5911c625cc28086631d4e0cd45b680df01b62bcc4168d4916a91fa61cb90de8bdb027c5a68b37160e2c6404483270fd219845b085ed16b619bc6b182b5160e0f8418a8b370bc6294c5448a13064e3a8c46d8bed1ab2241447189730a023a9c19a8b6d086a060c8d545ed9ac62c6418a8a531512284c337877d10363a94579917d0862349a26cc3a91b1d078e49389b0818f1bb40f1409f8112031c34986910d2a19bc04f8afd22962c2c49c84d90f9224e48a58afd064e17b457d84fb1f5e415c1ca845d132917b6584832706c6456a26ccb0b0c721f2457c82b514de27cc5198b090bda2bec27d89b11f5e1edc4aa8c0b062e0c644e586690ffe368c220800316da24fc426854b09b213322f6cb0922b618ac57c8b09056a29bc4f98a33064e20e454186eb0e361f945b989bf137222cc5f9831720ae0c643ff839b0732110454d8ab5084617b204fc7c9013d12c63158eb6813f0c5404480c70d261a4434a866f064e12c441e809f16722d942f188db17da269c4718973139226c4595862b06c62d747c3880323e20e543f286f10576438a1b1c6dd0dd627e204fc6950d221a4c337809f062a0d8c5f689a7137227243358fff09c219a43978a4f141e2a1495b8b5e813f0c9c25886dd013d27e631585db005a26f60288eb88dbb20f411581c7075618bc48b86ed14a23ddc096812b01d22864064830308ba27e204fc3ed062a027c37686eb0dba2a8455d8e0d163d1b7618a85e31ab2330427d8a9e813f0fb418a8327013e430c55086dd163e014c3618d208dbb18ac541802d1dc21c6c36e8aba813f20f418a85e3134a2fb44d389b9139219ac7ff84e10cd21c6c04f8b2d14e627ec51d92b6813f20f431585db1c22027c77046c387521b0c01644b1862a12c453b8b3b13fe28fc5878b39086e0f84334866b114e272c4e488751166223c48185e90bce17dc78983c5067e21dc0ea88508dbb0dc46b044df98521a2a258c5e3062a0c9c25888db17da269c47189b9139226c426f924b0e3626f454186dd0e5e2d7a541c8390dd6176c61149bd961a229c5964165860205924b3c83b07520c2c6f486b103423702474c7c11ada1eea0b6c7a30cc240e2063c089018e265c4b3816d11d21f248ae8b0891d3259c0b6866f0f92178c4748661169613145a848e99f0e23a24b3c9670f92495a4b3c16d0d4e1aa44b389978f9249ba4b3c7c90bc60c5441283a516962d3c3d183ed08c62fb440789b90f0242821d2c661013506b62318f6e82db1f2492b87c90cde05b448b926f062a06b41d24917875618c4770416d8f9219bc48b816d24de0c5433785e312ce291c53f8aa5169e02f471583ed0f8e2fb44aa88ef128e3a9c19f8c3701a219ac4f649678bc60c54193883b0cde19845468a57155a3ebc71587c717da13ec4aa88ef128e2cac80c922b0cc61bac06889ed1a06423c1c186b11f662b1a0b6d26f02da2a945a78aed07da336a0b6c3150cc2285c5468a5716ca2ab48f8816d15e9245e33786a70d5222bc8618dd7122e38541ca846124b9245e2f18ce4915f118c4108c52912f00441b448578c62013c3788e230d62067c0ca8dac8dbb3a0c759468d8bee0cea336c7590939110e0098017002a2592063c089018e110c3e48b0888870224063866f08861f24258cb1b1672245c5b244438112031c04d43a58dba2caa084c2a90f7d031e3f3925702121f9c82980c7062a19845f68b4b13722dd2084c7e724ae19bc18a8109223e178c459866113962c4c4538b50835b0c542f1866117463562084c1090d4e1aa44108775101e06b42f1911e835b0c545f686611372239458987a3222a2894168871b157e059637687ba82130c543f386bd137e22cc063c5e324dd027e25887c28113027c06386b3013a2c1c18a8b370bc62a24509804b0c7202243f38837171225cc4a3810916b60aec323853f02ca32cc20e85df0fea2aac50e8c3702b20e920b2cb5b22462d545998f2b026f26444584109906e178c42b834d116626945b18b550c8e263c59487670a7e176c38086cd0e361fd425587c281130c5459b85e314a62a245098b6107da2fb43e388b1134e25cc47d8907176625540448b5b23121cbc95082bb21a219ac5798b9105062f8422180dd06c208748a9813716d9022659b85e3134e25544588bb317da225c4728947107e26945948c330bb62aac05e8f2f186e0cec19f8ac509ca19ac1b881e901120c2c36680d104ba06940228108813f031c0b287e7013a2c1c58c83e10d660c5459b85e31512284c0258639115e2d6c4b38b55013e2d8c4d1881d0eae1e043bf868d1f962ca40bc8cc503a2265c555868b070223ac476894917522ecc44f891321e60aec36f884b0cda48e40d649978c5a06f4365409f96b62c1c1f08327013e43624b3cb5b160e1bec38e9123137a10dc5b148af87c2))) (q (ReplayFast.packedGroup 6 0xfc020836a82db08bc07f83ad0f92210c58d8a1716ca2a3452b8b5d1b4a3e1c5958ca3012f138c2e08fb90e6630bc497851f012e0122083c4bd096e05cc0e540898112265a06dccfb0ff902263e5810701b61f2441d81b7011222bc8bc86a902d902261ec810701b61f240db83b30802178c0448ad7140e29fc5a88b49169e2bb43b38725062641744d388b10f8e2fb459188f312aa26444778947122e2f2491e8aa50ad20ddc06b8cdf201a2e9c6e582630c120ff42de4401836e041c06d83d9080e1f242008b4f10e62c8a203c455072a0da41b389170022192c1ee82a318c23462200c661020e06dc22a839506d203341b3820b07b21f245b29019092e41821ecc1b7020e036c3c687c907b2101c17e84810bc6114c5238b51169e2bb455f8eff062607d41ba89a711622324479898117521002229c1b7020e036c3e483d9076602263308088880f20ec18586ed0752259c206817f0c9601b40348743080e054478a87c3097e32342ee9065039510061098f09046e0d642e2844f011d02262f1883b15be285c8928401122e2cac46684e312aa44bc7f1897506161bb43ab80890da90f6608381b708aa0e541b38369258201ac03687410b762e6442090fb0dda259c7c840db8f96036a1d2c42f213d036e08381b70766215c06d882508b620441ec880f0cde1a9c3ab901f1a161f248b985e3074a2b5c5238a7f16962d3c576905d08a60c4c5918abf134e36d44aa90b488032a3457a84011559215e08381b70f92036c4128b7d0a622a0c354900281b71f2465186611946041c0db83b315be285c5b29125151a295c5ae8f87188e2cac69089f708022ab406d8ac70de2215c4e344018626178c66f895512ba252445084009a432d9422a839518ea0d9c066820b203234f41de4d0b872a4052683cf011b45041e3e5810699d32d9424b8ce89a0b11ac73a4ce996362d94563898315e933168b48b64977f2efc3aa4cc18aba341a65bc2d504a932ce66e8ab892ff2c745b28b5f16b22bdc5649187166644cc4bf8cdc9963323450c8d511c290ba64d5882122f2280417489ae98d70fd45c84c5788720b9c249414191520502629c4ff0dbd30ce0a583dc8d531aa4618c46f10210cd618988b285d31aa440840db9a1219dc2f18d2309fe14044bb8c0b19ea0aec7a983350cc60ba41098f4d10ee2db406d8850985f267c3ce82e7090e19f433d8eba890f272c4cf896d0d762004243879c984725d419a41a983623c940d44c199c72309a5e0c313087a0dcc59841078f92041a5cfc89b10ea2842083c10720ea2b5a5cdc66319f12a0e5be85312072296623788e68a6314c40a98a5891cf054494080810d52239c6584a0188da11bc4d748e78aba2802298c78104fe14c42e8c55d0e31041e08385d116722d3c50b8a57151a026c7c38b5d0bc62d9489286631a4613fc47349f98bc6348c280899f1396197c3f889f510fe36dc64748e78ff6272c4bb8c1111660aec32f8efa8ba3041c3c881070ba206dc3538b9b1d0a414c93786611696239c5ba846b1f9226fc40887570b5e33d43e987d10a6649022e8d26f020e06dc82988e708d619845a5872f16ea26fc7a18abf073240541b482250ba1239e2f1866116962bb45ba83131dc5181623687810e9d174650c86a91f31041e3e4926f0f920bf44fc85d1020e462c2d4866f0b1206dc31c86051a0a052c32647e39e0a4452302c7e3169e285c52b8a8d092e2d5c33185e30ff634e44e589c9062e0c64605872d0cbe181427f8851127621dc2a487290e011f8e82983f70cc22d246d188e7194917463e4926f0f920bf44fc8107036e2e6c206918b0fc62a0c5a78b1b142e295c546912516ae178c6d18d390cc6272c4e883170632302c433865f2332406430286eb0ba2033427884ff0a6e14cc4288dd50c6221dc1b48aad07e637da541d05305fa27fe93186470ece14fc5e3440d8ab6103468247e3820e1f244fc82fd036e192c0a58d05173e462a083c9f90f9206dc08386b118c20a540cd819f03420f74151864d085a01ac0ba80af13fd041e3e489f905fa06dc7cc8a83231605b42338ba30c9647740838b39169e2c6c50b8a57151a125c8928b57158e476c2f187fb1a720dfc4e583171a4625dc43a84ff195a38ec3f186d8820f19845898b49157e0fdc0834a83836e1f247cc89f905fa2a0c0b68ba3173f2e7c59c8b1b15ea285c52b8a8d224a10f41b983131a4d2e7e93785e3173e0c4c6ce4ba39e2a1d0c0bf4b9f97da26e45cad11515371c949324a838f9227e48c54a778cc22d920e6c1cd02e63072539cb1d15ee0dcc18983f7159227746b0871b1e2927fe4ff8561003a0a124ffc55d050201ea4fcc7c9036e26ac410809b22f227e4354816c93f320844d5881114c211bc6ff49f7a4422bd24cac62f1eed24e662b87fe90131e7439885c2898b0c6c71a41b7836e000426245ed84ba0964167822c898b2d3456e87cd19c106de00082fc81ab272c60582e8816f337c67483a281131c6c3dd40018112027c58380d5036e1a4c5b18001062a2cdc2f18a531512284c33783271c563a8c5f687c712aa26044e4898f12e626c459484c50bda2d6c3ae83bd18ee0aec2e28803041613fc788842f088e2bcc63d836f13ee2b1406684e51e9a02da2f6c8370d262d8c34a86911f960c0c2ed8d8d0f861d5c02b87f31b2d) (q (ReplayFast.packedGroup 6 0x98c82987cb0f9203cc17e83f7077226fc4bb8661157e4a445a4426381120ff435086a5053221cc429801500261f6c131429988ce3812143c7c30f720b4c186420593522ae44c18ae6839b0c4c67840f3955a081456f8ac716561f14007409396262bb455f809315ad032659584e3225d026604c8b510f9229da04cc089012e0a1c3e58511045e03cc3e482fd0aea026433786a10d4a03242438661142e2ab458d8a8d08a614aa064c6250f960eb40278299060207348328dad025a0b54075910f019102663128099208e185430b83ad1f32141c0758a19172e0c04110906481e7022404b82870c4a1f2c288822f0f920bf42ba85fb090e18f43528661155a2c6c57a80f3087a0c4c1408c8b159a2e141ef90768c7b2e8c82386171f3228622fdc6250f960eb402785fb1746411c7cc82988bf7013c35086a5053238141808c6d20c915d63128399093e15d442b90470b7703dc50c41a9972e03e46cf40f38f1a285c5568adf16362bd45468a57062610f45cf8acd12da272c1ef83f307ea03cc33787f110021dc40d440f38c2e16ec27480f3258a36e416b8fec850f1f248c587cb050d0ee654d87ea853b46b43274287850e025c3e48089053a0ee431482fd0a32367482985f586260fdc21e8373184225242f0c68d134d146650b8b1b15ea2a3452b849716ae10f4189837301b6308408c89a7043625d44a481f71ce232b44f443b9890e014c04b86ed011249943308f550ece2ab456f8b1b0cde1a8435287fb07020ee214ec6ed0f92022417e83fd0cde1a843528519075a121c330829c8a3314643308b1315da1e8c21e8f150b7b1c6c3f1451996362bd4595903909c6381413f83011e2a31b45c2825520ee07a41ef8bf687fb2e8c2de429d80a62ab456f8b1b15ea0e041dc8c24850f02242ba80cd012e0e6442b87c90f96127c2de829d0a320a1c4e5889b07f915d624f8399182e18742ba83690446193c2348c6d02a61ed224fc39910ae127c43945bd881a3e646f2451f96562d5c5e88be3197d0ff61fe8661155a2fe456f451996262d3c4ff8ad6893f0e6442b88ae850f0a1c1fec66116350a1e3308497155a2b7c5ab87fd17f210bc44e828706cd0a761cc83fd05390ee64e583b9087a23d443a8661155a2b7c81c83131b4e0c04681820b03d2095a243ca07148e29fc5898b4f15da2a9456b843d06261dba1dcc66115e9023671383b91d2e170479b84e317a20a5c28f86bb0572198c118808d1b7905b629d85390b02178204bc09712ce05b4243809712ce05b43e5882503662ad42fa8ae2890f1f24704409792ce05b404e866f0112025c31287cb0a321f5c24f85fb1396226c47a8cf50b7a0dc42438da48b7b415c63b84f10c3203342de835b1ca6494a24fcb0b19aa127c5a845fba45a36048db88008a3336d4243c7c91085025e0b687c90a321f2431c816d013a19bc4b38097194608bc3e584870fad025e11780ff0f96328c7da86fb012e14665858b5f149a2d92243c4870c7a2be2243c4870bf610dc28c48f78e5a1c745e586d704ca23dc4d344878eba2bec57184e30b8242742438fb9139e24bc398873312de265c28f4097812e2be458b863d961a2b3c70783ee812f415c04b8b052416436c5428a4f141e2bc45938adb1b020dcc2718985139627244e8863d11ea219c6d38dcd1fb22db204bd0570eba25a46c089cb139227344e789d110ea23d44978cf5120626844b788671c4e025c56884e30b82197c28f8297132f023435d4097886e1d741f08591078a025c6498a291a1e24341b981af01423f0c5ee40978eba28bc4f7809715cd25a63ae89f3146629bc04b8afa92cf05b43e489670f9628e24b3c7c9108602240b6809d0d4a1a841cc8967147a3ed4112836b01e2014c1b382d705a20b7c8b7871904a60abc3228bbe854f3234153482583662be20b6c08902da1f2441286251f6920963e4816d104a328c4b4866119d125a60b687c91f6a14446518825108602241178db505fa02643378a770cc22c0c58d8a17151a2ab4229cb9f1395026630b809908a520960b687c9108602243e58ca31f6a259c4b48b1d16be2b245ac882515c125a68ec866116ae2b7c58d8b5d21da2b1a4b3c3991b4924c638e866d196523360d880ca915f1a84352860f191a305a450cad916a6306456048738d421a948e8485788ce326a427c37306f22ac2420cac916b2209659990ec8f232bbc5768af10cda2b9a28ec51d162d1a9e1b98c9881971aec4b48da2815f054c13980f508ce02bc1eb8175019517764278bf88b7b2b2c5728aed17f22a622ddc6150c2e134c2df864e82db1f2c0b6456988ce11a451e451383ce3ef4156820888a7185c7cc80f882db05b43f38790885b0b4c12d440787aa1006158842c87fb03c4498429d8c523ba472f84670a2505b6044816d0f92328c58d8adf142e2d945468a5716ba33145638f8706fe306438d8273155a02f41fe8b2b0112330414e828103ce3c8438982090ab63b2c3c4429d8c4a450c293851308ce4b12139cee901e20e6c72f86a122ea01920b6c089045e05b43e48ca310862c6c56f8a1716ca2a3452b8b5d155a3e1c05e838103620ff45958b9f1b4a24544cf89cb07323a5c8cb901b0cfa19ec189843d18ae2db41398acd053a31aa1fec4e30b823ee43998663185e252c43a8bf102f90f66636836a84c7) (ReplayFast.packedGroup 6 0x213c1898cf28bf712bc31786c6840b0814586452f8cde1a4434a852f002640e424189af002a430c22190cd0792243c0198921136226143348c0b139624e22e8cdd70906430c221880514d117362419209135d16f615782068b67100443e457f8102021416c901f07ba0f5412b814b1819155e59c8adf073e2ab228cc2d10f81144e59d8af715c2336c55744af8d9a4a5c3254271975e09ec138912d00f910664d790392186433470a8dd7201629a21dccc0b07710bee17d8418893f20f411583ab038e18bc7bb82518dee094425e448787524872213c3ab038e26521f7cb3b1cc22cb45af8c871f62350a1f4c0af232e39644e585e312ee0cd481343e38732305c6368368877326c4592438f91ca343a152d1cb1396272467a888f22a10a76189900c84c707c4554417d975e191c922817f02fa00544be8fbd055a079a0d4c1f1214905f68009142820f178c61540f3a3b21f82057c9f715ed024e0a892728113022403386a3013a024c7cc882107d2473c40840938d46201c05787d3084e2044236846b1786024c39a40af81062ec423788e721e9024e2d5829c80cf02240498067013a1a8435287c90f9603cc31280af005a292a057c6250f960bf43e4866f190228f405791570de2328c53b91571aca328c92689f7139627244bb894b10ea33d43308b5d020e31dc02784f102d9041e50b8b09151a295c5ae8aad017a0ddc64a8fd702fa0a0a057c625015e11741b483670c260894167805102da1f4408340f38f961f240448067013a1a94350809301e6292c41d83a9005a0c2c376862911d2014c1f140f385fa1f240448067013a1a943508093190228f47da80f308ba29041b3900f05aa0b742e840f3994619845b28b0916ba2cac8f883ee80cf019c0d487c901e60bf43e589790cc22d945638b5719422bd2104cac915ee36c41ba81f50626312a0e6c043007e1872079c067012602240798625039a245c82886a10d4a17ec1c783b9172d073604480f30c4a1f240d48093039a1a84352838f0f9628f422b827f0e9e4b0480f806d0aaa082438b8d290b0a4b0c8a041cd8c4a185430b85090a0e0734140910b0f9628f422b85130e9e0a941048e16839b2ebc27440f38352019c049808901e6098c35086a50bf60e3c3e581cd0773005422b8e04839b450431481cc871f1a9435092c508ae004a0e6c93d12ca26b44ad81cd12bd098e7aa808881e71f24049808904c603ca0d4c7cb0112024c3e483a900ce127c35086a5071e121c31286f11dc21e0c51e845705fe0ee40d4827b04420b820d4c1a902a60a8c1ee8207196d0ee6027879b04b626d40f083b8890f0ea47da802d06161bb4314805304b609746368c8d05aa08841dcd0ab07a90e3e044849f0d4a1a8404987c90752019c1dc86250de236947708ca3147a115c17f827f0e9e0f541ee901f095e36cc12a838f03d216fc30c84f10cc22d945ae8f3f090d0ee6044849f0d4a1a8404987c90752098c016830b0dda17ec314805304b6097463692c518b9098e35286a1194628f41dc84570e9e098c949449f8112019c7aa808901260ea403386250de23b8430b89c72085121e56f8af506262b7c57a8aad08a70ddc68143b9994628f422b827f258a450c2ae8b8b0e32098e38d87570cc22d747dc8b2a81e702247aa80678f96024c22a87c901120e5463a80f714820d9c72f80670d42184c92e901f201e0b3c16a874f07aa0f7485e86451b32135425e84e710763ed2033c067012611543e483950112397c63a80f704c603cc1b380990c9636641058fb5107612f425c830307be42f464683b90a9a17344df8cf51a7e184465d85b284c7189429390471e46005204cd2c1012f01b40bf40678112024c1ca8c7501ee11545208367093e215c73a8c8d00ce155c32340938112024c04e866f0f961f2413180990c520bf4352809708a6146435e84868a3326e45f9857e890f14645b24453a0ae18e437d8453090e27242bfce012315121e4478903222a1c6c92b8c8b04fa14840c0927d04be3d64389445396ca47ac5848b1b15ea38041f08373098a272c4e489d10bd221d448188671d4235547e783fd99d605ac1e242638f921f2c0498263149502be078839b015d098e3e487cb05fa0224049809d0d4a1a84337839907fa08941b3826306d603c48c58eef0f6a1af2131c42f07fa098c8c58eef0b7a45ba1fec47b24b90f661808273844a096a131c0f1015f0f6472f4099a3163bbc33084868127025c04480990f920bf43e580af04c61a8435282d304e619bc04942d388a62d92049c6fb07661e340498b1b20520b4a131c0af0f921f2c04482630c4a026404b863d04e70ff467440af8f921f2c17e809704c61bac0448625013209cc028868d0afe19bc4398467015e1dbc28385390a76135c2da87a3163a2d945ac83f719911e8e3d18b950f6b26e45f98da324c51e8e5a78b1b16ae2334556476fa0662e5c30992328aff1f2c3128527208e3e648ba927b136a15fc104468d853221cc31e464f98060f6a2fdc55d10a61de47e042d3942e2b7c58d8ac7151a2bd48978313042a13947be88f312ea25246138dc91cb639a2131c0990766025c04487c905fa1f2c13180c905a60ff6330897885a70ecc06483fd0cde1a8435282d308a729cc86642d387660324049c6610125098e3e487cb0132025c044827301e6)))) (q (q (ReplayFast.packedGroup 6 0x18ac51a8e6f0132116422b8a3d021f173c3634099a17a192c5d7809907aa05440a587830e9a144a079c03300ca0ecc3e587c9011203cc52880c9100e0bd407d840d02fe1d0c04c8f1508b213aa07dc209021e109a079c03300ca1f2c17e87c9011214ac057831301e610bc22c817d1c4239642f188b30a6503ce31c80890d6600cc3e487cb0a563b941d4864b029603cc85e806f060a3bd2079c0970f510196044883d08aa0e5463a836701e60194348869524b901961ca8455011220f411a8065038e18b473790bd097103ce16a82cf07ba12f40e3801080cb0e5422a8089107a1f2c32582351b6608ac0e3862f024a094409640338f961f2404480f3107200cc348869501f6019431586eb0bb61f9475c8165075e047c25841658dd61464402824c80cb03ec04480330d2a1a4433780f307661f2c17e87c900ca14bc06482d30e32381478a842f0e362e1439a83df1839019607d808900661a54348866f01e620e43e587c90d661bb40d4805308320c040b480650a32442470d85d904ae0594157875280cb0c0437687cb0f9215fc0328ef702c905a631c8e051e2a09fc217871b170a0eec2ab876f20ed03ee04480330d2203cc41c80fb0c561bac2ed87e51baa3ae207dc08900661a4434a80930cde03cc3e486390a5e0a6423387a301f62cec5488b2d16b226c40b4895481f71f243d187cb07ca1a344e587fb01f60e6c087c767133103ee1b3820b095d024e1f4810e806703cc1d987cb05fa1f2404480fb210600cc04980c913ba081435e868d09c618f41fb9029077233243fc8c78812700cc04480f3210603ec0d48053012606a437688390c96054494b847d22121b2c1808640812706a437688390f961f2432581510296019420c85d30bf50196180857f0f76370c2d987528067022407990830066174c41c85fa80671f2417e80fb0112024c152803308ce192c079883900ca08d494b87db0d95019615287c905fa03ec04480930066119c1cd8f2300ca0d9c066820b07c62cec7308ff916590f8e3e487cb07c613cc257c5c712e62f4c37286e109f63f6a1f1d1db0a3d00ce00b9039143226bc00a90cd191a004c2418971121e00cc490836f03ea0dfc392842f199a058a152c089012603cc41c83e90352043c2e984ae846b225c325410f94320f8a07dc0f307661f2c3e48089081a025c07d817f04f21d0c8e98b8b1e2a1c4c214850f0eae26ec08781a9019218447cc85cc835320e43768234821f10347cc841881f71f2c04482990126005c50c8c8d0a1e13b41f1836b13760e6c2e840f38f960bf43e480890d6618e4152851101f619bc3488695147a06a42b4822f07d202bc362831301e6043a2b4d1730eaa1f4c8e589c9111e2dcc90f43e98732215a0d4c6950f921a4451e87cb104209fc0d488010fc2386c3a741a987aa0f740a5864508021fc207dc7c90f960bf41f480fb015e0c4c0798e6116be2c746868b6481e702bc72c85e301e622cc0d485339396463a07dc3e90f060a9407d80890f9214cc2b440fb81121f2404983e90f060a943258baf01f61ed2299c5a70b9e18ac8eb8429212614ca3dac2fd0f921f4c3e587b50ea91f4e5af884116391ed68ec91730c8e14fc90f8bc711411d568b98b65092e1f5a07dc39923ba03ec73a87d322850fa63e587c901120fa404b81e70fc61f8416f874f8eaa0ac4516870d8e1a193a0f3c0970c962ebc0a590af2002100460681e7228505c602783ad02e10fa604487c9104a02243e480930f96192c1f49245147a09fc3a783d5203e1ed2412d2450ad10fa692291dc854b1f243e580890d6618e477288070cde1a4434a83ef147a0fa4410917305492086233874f04fe407c63f836f06ce0e6c52e48078c72022435987c91dca1ea404487c9012605f20a7c14f12fd0b8617083d507ba0aa48c046bf907a18ac26c822b13790bee2ea86bf217a0bec60e806e8a2726d4037906b1e1a450c3e98a3c880f144c72c8cdb04c62ab2126c6eb1b6a093420c87c10f860b6477b84068a33386c28c847c900b1bac6da824d08321de43e048018aaa49dc70d888708f91fc67e3827d1c6d1f8e049847c8fc345bc8e4847d0d2a05fa1aac3f705de08541aa455796762c7457b8ae1155e0e7e1fb839e87772ce450b8b65151a2c6c57a8adf155a155c54383f507e623cc60383ba829f45cc8ec87d70ffa27244e6888f13421fac90f83f7029e2b6a3ebcb5d16362b7c60c8ac681e72c6c56f80f302ab0c4c719410f9676286c5488b5f163a2d945708aaf02aa1cbc1fb8313129e0a7466d84e50cd623ac4768ba91342227c15d858f021d1b1631586f1009e08d41d68eb90d8a3dda2abcb1b087a155a3e9c5cf0a0a35cc8eb47d1961e2b946278a9c8f6b2ebc042900100fa34a4361c20118663032275cdd72186110c5348e150906035c05e8377008e0c4c10a8d1c884f109c2e3897317a62404275420996762cb457084fb0411109e5688ae7164a328455c42f585ea1a54213452b90721bb4361823500a50ee61dc8b2d13c62d621dcc20509c641b42958cc90772272a3d1cb3916ca2cac24b8fe28c7b1a344e587fd20da18f482e476f87be1cd66d487fe8e330814295868d13951bde00883dc8d7b2adc5678b1519422b92346c9770b8d13ce4d48b250dc213cc4c0463d8e4a4a3a308cb2d163a2bdc5708ac907ee) (q (ReplayFast.packedGroup 6 0x2d6c2358b55166e2d345448a1303ce0824288871d21da0b9c13a8ac50f2e2274475899f142233d45558b8d072e082c80a43559f9211ac14cc4890f0d029e07c82e1036e029c5ad814190361aa438340a7814e45f41e940a785c203e40db878d06222cdc5798b55014e23cc4aa8981133a0f4c5aa8b4d0bc60e7c17080f90f1a0c442c48b191512294c5098313028225444778dc90eb20a9c3ee8cf916da1e543908b90828316242f1866306260e7c3ac82990281029e05383d282831d64598835918a6087475d8cf5133e0a9a053c5890eb22c6459b8b4d1512294c50980a712b225744d08bb311f60a9c3ee8fc51d75029e59b85e3169a198c0db83b30c720e7c18989750f1a178c5448a13105a0aec65680dd0172216c0a080a686231e1c1698fca829f14040a742a785da1c8c3cb42999c4e30f42f1839f08722db40b887211c9d05c67138c3d0f2e1e542b88420829f19d479e411d89c62ca207cc033233a0b841b180f9160e0b8417d8299166e2d3404080851632047488c84710f02407c02590970c8e0a9c5fa8d5f09a62fbc30a80cd01e22aac31b853700a2430456e831507c21774345411d85322cdc0b882e10102053c188811d12110c460a782e105f62d3414c8b3701f22c645838af3063610c402584f10622185c066864717ea10a429e804506aa2b140278aab03620dec654435595e6352c5f44311829e03e45a68299166e2c645838af30862189c183caab04220f4a0a7c2e105322cdc0b88781200220340408085206e143431b8bef01d6053c01f417181f22c6417082fb05322cdc5a68b0716aa2bcc218831b16b6294c04080850e3a1d643368b8f165208140b88bef0c2e13c43138d11155626044c4837b042225d447d8359043623da102c01b075903e6170846d1022205c16c80f90fde320a07cc2e1060e2b7414c835516322cdc17d8b4d15e645f418980f9113a23ac6e48af316b614c45aa8759010a2ebc5448a531426020438e866d21da2ca450883ad12122aac325807d09e2189c09782051a22357430b83df131203346878a1513d903e6170829906aa2cdc17d8b4d13422ecc07c42f592060b5e1f38310854f02140b882a700f9053e3f6920e823b1e0440b82d705e903e62368d9b0eae02141708531175e020436f84f117de185448480f90f221474379811b023a34040a78ac112622b0a1d6c50712110a6614c919c873f19e47cd42998bfe0a640db436388c6131a14cc2e105f60a6458c835588da131a14cc5ff036e0ad417086390a6211b45a68b55060e2b74104cb5b0eb22a245298a130e3a082433c867516da308c4ce87950f2e0bb45cd420996b61d641d985e31a460a641044307882209c214cc66305310bee3be8bba85eb47dc4eb42e180660b846b140e1806e0382170c6a305c214c40db4173896e12f485e8417056205cc21542e180661a8c0db82e114aa4672174cce515550b8601992710d462d545a68add036e11b41d98b5b0eb219bc3518b370cc6178c15a86391a460a64104c7590bc6348c27f85011512284c4aa89811d4e08245c6429996b61c743ac8a89142625d4396882d0f0a32b4002805f10f624fc46c826b0e0a0a6436a422b960e08ac58c42d388de205a153c47124650a961d38df284e309c47e842998b2624d213dc4630f02204a131c37515e5094652c8fca849b4004325850d032e2fba11ad0f51ead08ae5798be907462de45624227860e07fc12e4209819a082c5dc836f15e5081600a827b14c20f52100c4b9249212f20f3cb5516b61c745948b3716aa2d346898b5a82ff16fc30e417d96aa1c945b041718c8e1584325806b208105a60d7848e82cb0dfc54a414f854e407c2164125a14611d4636903081f723d435340f3853e0a12064cb1b087a2bd2057c22b107a18ac29d84d900a1027e13c87430e2502760358df481331d6c38e80978e02497c3fe4065802e00540e64033811200cc11388230d263e0404e8f5f08da11bc3e482fd0f96026c00f82e922f2279c1fb8a611962005c009809712e20c4c1b981a90e4a3584241401f80661f2c3e480890d2602747c088231ebe089c00f862b021e11bc2368a19002601940b88096803f00cc3e480890d26208c4068757013a3e04113835d08de11b42218a61002e004c81c90c3003e1cbc82e409788de11b42178a69140232c481c90c3073e375a032c46f08da10bc5348a61140232c400b80132072120c1aa801e8067022417e8033013e1a3c04e40338f961f2404480330d1e188430b8f9900ca20f404b9047146a39bc50c84570131025e347903680cb0224019868f0c42019452f8033011218843478065208e185c7cc8a19019237ec28387cb05fa1f24057842f2212386c168809720a2053c37883ad2041025e04b817f239228b403484010e1902be057868f0c2e3e6450c8baf03ce07343c1827b05c20884674897f0bea487a064c7cb0f92149c2ba80f722ea49ec10086c307a9019601980890d1e41fa019c7cb05fa1f240448639006620f403280f30cde1a4434a80c90c560d8c0578a3d05f61afc3ec8a3107be1b440e3840681930bf406484572186385422185e309f63742064c3b30f960bf43e481250a561b7406485d11c0a03ea092c83d0d663b9405783ef147a127c72c826319b60f7c1ea848704fe03ea079c033011220f43e587c901e6) (ReplayFast.packedGroup 6 0x175436440e983ae013c074808301de05ec00e903482f7075c1d380e903762634076804f02370d0c2f640e983ae0e9c0278271131a09343e5811b1432142471185050b5e05ec00c80e90f9a08b412d830b0966128440991888237075c12683a7009e0bfc3cd825b03fa089408d80eb0a0e184c0e6427183ae0e9c02780c3018a044c18f80a904e214e42828507143203f417f8272863f00740fe8c05002a05ec284903284e302a4273841700de0c14138431d882e3b5c03741d783ae18c4316802f06231f34183cf0716c10bd65a1865716c108ae318862d2339075e31881d7022e0e9c027830b0dde41943cd81e104e2105c0fe863105ea00fc3e684e72312013c37785d7045614da17ac631074e013c07487cd23121bbc2eb822b03fa14dc2c287cd23120c2c3de8fa704b509c6128825b096a0d941164251810a020417f825b18da12d2126c3a7009e263429d85390382160411ac41721e201ba115c3a7009e08ac07585090a0e03bc01f8c1b143108ae1d3804f0456096c3cd81e1023635c40748225143214140bd411b845a0214040811a84571f2c18581d78f9a46220bdc03f01fa05060fe822304b1046e287801b01f903e618682cd05a20f52032c9ed0bf9012e2e181f9117a2512017c033005e1a4c07c804b0efe268c436880d104e3ff2025c04b005e1a4c07c880d10221e048468fca809700bc40e8235160e2d84415882701f21a4c025884702f601943ab8fcb02f22cdc58c83e716b62a24509872f22e218cc3f58ba9176626fc62a86df1d46075c95f404b805e20745b08235160e20ac58c80f915e610c418d804b1f96046c0a082f5019a03bc4798cb5024b0dec555411b805e209c40e823516c220ac349804b1f962c1c5798b19166e046c1fd8816823705e41f38b5b0eae35e45ad8a8914a6284c3978a0c809700bc40e8235160e2bcc18d882b163210c45b0882716b603e434980810f02205c17a88f3122624b45028ac5009608ac0a080cd196a0dc41bd81251556013c08d903684572bcc5838b19166e00041d18add155608ac0928045009e04745f38b28846b03e429882508413173c6d541b7802e391a032c02f0d2605ec0a080f700c905ee3c09118828300bc3498c5b17de187c800850c81f303e411a814122f22d6a0a0c0f9005e1a4c3c6899281f308d45aa802f104e20ac40e8b5b16322d8438f80f90282093458390071382264484491f2828303e40db8b55005e20745b0882716b620ac11a80830d260e7c0a9814109e208244c08d1081f32d54017881d16c2209c5ad871f10562c643ac827115e603e456282ef19ba431c6c4899d160e0f7c39683b5190503e61388af314262d5411a802f104e2d6c40e8b61166e05ec3ac871f0b12294c31c80f9137e27044bb8cf51322381c38181dd06222c1c191830686232d5411a802f104e2d6c4158b19103a2d8459b817b0e3e1d641388af301f227044c8870303ba26fc70389770b1218e41d989a10daa09d439b893522aa09aa07cc02f103a2d845aa882716b61c7c4158b19046a020c07c9283200e2b74583838b1b7234145bd427194262d5411a802f104e2d6c40e8b61166e05ec18e831f0eb21c7c2c48a530c7209c44df89c112ee33d44c88e07060f1b546298e29126909c65098a8916aa00bc4138b5b10562c6440e8b61166e05ec18d831d063e294c6e286690cd60fe464788d1109213fc3ac871f1a22260467a872d133e1c0c5e6920482f71d642f1871f1166263c183415b82f6056c793423581f23f2c13880f91f9600bc3498827046a06da17ac02f0d260bd2183c02f0d2644e217dc46b10210936017869304990b862e1879485af18b43634271805e1a4c8468810849b3f242d591f28123235449d809081f300bc34980f905f60b84138824d16aa2cdc0008af3160e178c56e831b17da22cc4dc8905060e2d6c3be881510262c6421782d6860f0c6c38f8f8b1b8a401c56283df16320bfc1ce8463096d0bee238881085c346fc63242098e3e00bc349872d041109c65b0802f0d260bec891424d81f200bc349846d102103e60178693104e20ac40e8b5516c22d6c58c871f01f22c1c80389c11322082688e8e06836f00bc349864a828300bc3498bef2192185207ccb55005e209c5ad8759103a2d8438f869301f227044c8913881f300bc3498dc507be09c2053c1bb0b3500be0198b4d19c206dc5be81b702822d3405380f905c23f2c10484731b361d5c07b8bef09e2347c58c8b07049a0a6455587cd005e0da456e820b06e20f8405e831517aa1b8a104cfcb160e2bcc1048bef01de067455584c70f9a2c642b78adc84132bcc5838c71163210c42788fcb08f22d6c10487570dbe261c4998c0916520a6418342099f9642346cd41b782822c1c5a680a705c206dc1ae8d9b101a10bc40f8b19073e169c5f780f1060d06de05380f905c23f2c83181b682832d3407c82e1028233847e4820906ba0d520a0cb4d19c22d3405380f905c205041048b5516b60c447cc866d06c62ca2188cb5b04122d54188866d0a122ca21cfc35d2146366a1b1cbaf12110a660778f8480cb004c03241b78532366a053c0a7036d0b4e3b087d4814f029c07c8b7d04a108265be8fcb08de3e4416941e78f36078411640a7a33a0b8405381b7103e3e32053c0a7036e0b847e486b70f9a2b743ab8b190c72))) (q (ReplayFast.packedGroup 6 0x3a320b1c16307ee220219ac33515e1081e2de820700da12521e9c3d315cd1916237801287bb11ac17d880f0b6243d43c390a705b2320c1ee8415015a055a320c69910190b961728b748c7b2ab431e8b2a82cb190454e8165152d1906320838307022ada320cacf070a2ac231ecadf001e2b1a319c6ab13c918c686b8b108c231dfc3c080128c072a8c5908ad515d62f9455e45458a8a42e22fdc31511b517d6223851c8bdb045c1b645d1886214722e6c5e51579171e25581bb0a5e11da2d9cafd15a62c3c3ef8aba87c72b3c55b8b0f15f20c541f145a79ef6167c4b183e88b472c4421b8afe8b3f439429884888b37203c0d0880c8b33111c81d41f3a1da2b740f9803315a907ce876859b087e11045158a670e3a33744ce872d17963cac2a28b6d11a616640f981ed04d5166e38e8cdd13362fcc7ae45958b2a09ac46c891f00e61a1449b45998e3a3374666899e8aff071c41f84be8aef0c0c23184bc8aeb14cc407457187ba079416a82288adf0c0c87e45399882282c29c4569838e158e31686d08ac3106c2abc8370fe914e634e801281ab03546684537834202a2298c69d0a6114ce2d880a8861f12e425f82d1061d14c634f80128a5f1ddc3bc801281d30dfc0fa89751292309c36c802b067a15dc26e87c501d1149e0c9819106dd14963af92bd0f2914865228b111a8a2baa28fc3750626309c4788ba48a3b0c6c67345138e2616ac38b450f82aa3092283c1a1002514161c88c7489e7119c51044eb83b6195432c81d710ee3cb41df86d911720cb427541d785761ccc0eb44eb83b622e418983291096087a23ec3db07aa066423e44e98eba282226cc46f08da004a263caf10626236a229c31308a5130e14083da896b20fc30144af88ca118c009449b8936431203fc19f1eed01f622c801280f701ec03f807d0025128685e84590975127e1d586290fc9121e32b8b4289071b3436585db0c6911fe33f8b4488f33c448f18b6c888720dc20e84b8885b176c6b34427853e0c3a0e7c38d1cbd06560278e6701e233b40ca81ce88331ab43558012882300dc01c8d17145d10361d38c48880f234c426813b24751006009869d20890fee2f2867f1a490fbe41e87e487d311cc00943e59622289455e43e3864e07d42f18c2922890f4e7b08aee816f2bec58f8a9f016e2b9a1ddc8c70ee2166437343b9983e06ca009c0131f950ebe18586ef1b19005e6a786e6802b1bb44614013802a005c00980331eda29f21d6c62b07590dce32b809a818b10f41b9831301890eb63758ec880d301a413c89d6874326d44d98252873f3ae471186c686f715143b4870086c720f431584d886bb1d747ea890086ab398401781cc86872d143928b3e860f291459742db8cae17f4149c4e3165509ce2ec828684e32bac21e8b1084b71484712424d8d363eda118c225151d03ee612843d01f6272a115c731143d089e0198b470f92195c5b241ff89ea13e45b741e78986140a0ebc6d70f2e32441498231117105b67838b45023719445a740eb9cce0dac1b4869b0d2e31b2074c949134e0d441a0831910920fd464740c587ee298a033c19f015100fe3e6803e808700bc183403f845600fa020c3a7009e079c12d403f807e0e9c0278129186a031415280c3037603a402080eb03ae010c0b6802f00ce00f408d416d83fe046e75c853902da1604113806e808700fc02783a70252030c07482a5037601040758c350086134c323811b03ff1bc471f411b807e0a9402783a70252030c02081bb01d6010c00b82a10235075e30d850709d1010607480c503ae0104182886d00dd010601f804f186a0e9c094802f00ce00f406180c504b61e6c0f0804103fe141487c806e83af0c9c17e803f009e30d471f40e9807e013c61a80e904e2388a0bdc1f1168103a601f82a50376013c1d38129018630d405480eb2516013c01f82a5037630d407440eb83fa258400a40e98c3202a6357802f0d6100fe3e680a9049a05ec07780eb01d21bc401e81d7018a055c07883a7009e09cc1a182ff05b6094c03181fd00de00fc273855322910d0e50c847f0a1210141ed8279050201bc01f84e71bdd09ce23190491431093605481d701d21bc40bd80ef01d61bbc1d3804f0e9a0934139803e849b075c062817b01e203a4378803d009e0074283824d0a6a139c20b806f03fe018c8ea822c818b0e9c062831d83822632126d18309aa15ec2cf8562815305ec07780eb03ae0e9c02780a9049a141c29a90f706390c7e5ad8b8d16a90c760eb83a7063a26340e08234863b0e9c06281130639093601f81fd12c2286428485350b46411a054c17b01de03ac07486f10dde075c1d3804f0152044c0e0824d143208d4273803f03fa2582188c06300dd02a60bd80e90de203bc37781d7074e013c4c680c5063a139c054827383fa258450c824da09246220bdc3a702f603b412680c5022609cc18885cf0baa286422e831c8623075c074817b0f9a09cc37886ef2312392c230869d074109ce07482718de200f471f424d81d21bc401e81d7074e09344c6417b81d21bc401e81d7074e013c0bd8f77049b071c71f403d805e00f20bdc0e90de2075c1d3804f010606ec4c680c502f6149428784d3033e1b24126417b833a0c740cf86f10dde05ec138853517ea493c71f4271885209369278310839b17942f18b2e82f7) (q (ReplayFast.packedGroup 6 0x208c16d82df036e11bc087c10f002506de17e86dd062a1fdc81783550f9202dc16d82df0116208c017809b17da26e431886cb0d8e2dd40c985cf0bb606da16dc8231021031e16f91c6816f1f2c411830705f60b6c17e902f0136203c406866f0a62118c05b8463005e1b743fb8355116617ec5f689bf11c62394063865707c9031e41186f11b6a1f445ba842d003d02de36e83ed0fee0d5404588231166269c4df88f3016e0d845878ae90b662dd43aa801f018e2a8205bc4d1161a02dc5ba81a9003d0d8636e876f0bf50b6e41182da85f7208c18382fb20ad0c1e407880d08da14c217dc1031ab61b7216dc80d123214c213bd0dd0b3624640094165842a242c6804103904611ac2de82fb101e31941cd869f0a621a7416c83e2811709dc36e87f70c420d54315862f01162c7c55087cb15a602f405ac4e3182a17ea045c7c902ca022c2388473002614c441186c508c209dc310862b0dba1fdc1aa802f13ca45cc05a898123823abc80389bf12ee1b542718644816b355c36e408b805e1f2404582db15d5022e35986210c5e18ac0b2842f04ee1b7405a808b0fee131a045c7c90f1a1fdc1aa802f11e624b44aa898101162a7c5738a8705f9022e79986a909f61824163808b17c20c1c0c5888323ce21bc08182db8cae2bd2081c4fb06363a7c64e8048816b1884317862b0fee0d5413b86dd06e61564081831b134e09dc36e802f10461884317862b0fee0d541b9855902060c6c354866f02ca10bc479892d1302022c5f089f113f62c8454f868101ae236c7688361182613fc3e48b71016a0b6a081cae71532138c27d86090c7624b44c085170a362404081878f19ad18ee4ba89a71a86415c3e68af48ab318ac4aa895912ea21a45d9855915ce138c27d89010a2e1e3c36a455992aa09dc36e87f70c42131e1aa906e86e72bc433c831b1d8109de13b882302ca11b4298880d08de004c2d2846b085e188431787c90f9646ea13bc16508de11b400988230a6220343bd87570d4611ac3fb862106aa18ac317802f0ab20dcc4c0898711c6131c33c872d04ee1c7c703864509f6182431d83068cf348fc59a43738c5618840b2846d104614c44068757005e19e41b98b1e8cf3059423688230a6220343ab89010c560594237846d0026208c298880d0b4a11ac217862f153e2b9c4b587cb15a115662ac86458cae2c822acc373130e238c35484c78cae2cba1b9c65712022cba0b2c6210c5618bc411869306e605944078645102243d4298869d05b20f8c3e588110cde026c3fb83550d52238c0178d53098e195c1838b3f0ab22c821f1c6f7214d05961b986930fee18841aa862b005e1b740b2809b0f96195c56a8b21062a446c59f4277964a2a9c7c18aee82cb05943158b27005e2d041b988230cf209dc40887570cde3f8a0b2c37310461884317862b0f220f8c11786dd0fee18841aa862f0f960bf437187df02c90f8e3e4862b0c5e014c411802f0f461af437683d907c51af63e486bc8f470e6435ec6bd158d1e463fb835514d6236c4718ffb0d510dce310802f06e62cba322c82313560f8a1ffc9bf1396373c1ff444991a6237a1cfc6451021050637585db0c561f0c3f28449073d030e02781410bb618b4446853d099e030c91881288f0f1a6c80e42c78dca0b1c36f478380d617641f8476f91c626c2392c7e70e491da641f830b0ebf176c4e147438ba61d0a3aac31318520a723a9c8271ad21d3e298880c8e8720a48bb47378f76379c3c547358c5a3842392c17d0066195c1a1445f88ba117c00944b9907e105c25c84b7038a0c24037401b8a62204a00cc01b032e006200dd259032e006a222c445246a14c2164c8c70ee20b22391c6dd160d1c6631187188e431dc446045a990521dd4407880d0e2216a425747058d0a299229cc7f30e0908c641582310a7110360e3883f08191c661c983ba87df0e541f745378b5214da386c68718991c1e066860c8d8b1004349459d83de1b141a84475838e0e4c25e40218b4e1dd439f802122de166c23a42bd8b3a0af443f47058616176c37783af0f86015c25a81c50b6232f425d82df00251bce2208d7c8dcf1d9421f87fc8dc7208c1ca853908c2246416e83668dbb1f24584865700662bfa0cac3970c4e065219ec31901720cf2362c7c502311b0e40e84011a920f8e298881087bb21d434542779032203a0ebc05d03ad05960b283e284b700bc1ee4157868e096a0a3c7c904ed01ee0a3807a829b053403d40f581ea01ea060c0c100f5030e061807a82a7054c03d401b8036055a00cc01902ad03f600c80fc8d7f2a8c32b8aac8d7b195c55e46b796ca3e1c06487fc8d6307345a28af5239a2ab459c88f901ae19fc43246af838a395a064c0c916c91ab62f28b108d5702c406681288d5348dc3038c8701ae2a7a200cd4908e61002351c8230d2611bc23684008d27208c408880f0f0214c2346ca411cea01ea0a4c14900f50a7e30b861d0c3e143213ec61f10bd02b622a8f93136e102c51884b709721cac213829f00de31d473a80ad00f60a14488874504f903ae07883ab01d50eee07880ea811f085446488f31302272411b8fad04260eec04746798cae2d7233ac139172512561bc83130929007e731801f0cae2d022ded01508d6208c408880f0d3e1a7480f449583ea058a1c7c31303ea2fb41c743f78626) (ReplayFast.packedGroup 6 0x67c36743a98f7e2da4186401b8eea3524200801a869b2c1c58c8ac5195e2bca19fd201160d0b365b18b07098a2bca155c1c70c4e3842148c1bb01de049a01cc8290c6600e2131c2cd084d08e622b8dba831312fc155830e829b20ac34c86ca80ab1a5c02a403b838e1cd201cc815002500de407880d22de106201aca53031200dc51f8039006a4a9c4c0898912ea233c131803b144e05347b38239070628dc24f8a228077098c953898911f6261c4998a53031200dc51f803500760a446d2885514750a461b883990821098e17e8a5283a71a5c79a418994a6074c52d82630312293a131c7c91072295c3308a4683a700bc40c808b1486295c3298a46806f074c52185eb007200dc01d8a5304c63bc430642638cfe19c4113808b148d074e0198a52831307c40c4414d829a293c5138c270e5e06263e48a56829b1bac3768a3b1ee6289a058c28104f205340a1855300dd000639f87c9106a1f3456e80b100021fd2058c7c9165220d439f87f50f92138c3e68add08162c1c1a683151cee17940c480b106162fb4562897319c506263e4841d069a176471f40b1830a1f242058b07083a0d3473b85e50e7e1f3456e83150aca0f7c27186fb1426294c058847716c61d5c7158bed0f8e26044b989070e421b7c37086d909ea074c0fb8e45080e3c441e34001883a1cfc3e485d700022b143778e1280031f240588b6308162c1c1a68e770bca0c540fa800117da1d2a058c73f0b5100060fa87c9083a0d3473b85e508162c1c18a856507be1bec0008b3717da239419c8263083a175c3e4840b160e0c541ef873f1e5e0cfc55580b10c4e171c2fc4001830a1f2458381f5062a284c3c687e70bfe178c751800117da38ac4828e7712e623944aa89810cfe0ea436b8eeb1e5e0cfc10985c51cd202e41488ea7078a062407043a98bca0c4c1ba81f517da23948fd43738dde3d8a1b2c47f167100562958014804706140118d7700990d1616e804085b706f43684103904e1d4c6b4877b020508061858200840f14e43b44201874e419203dc07b00dd07862ec883f0aee14c43664185951206143e48a8c830b00cc32b8a7a82e71cac00c415f97020bc209fcb451b8e2ce201ec30500dd00561d4883b06161bb400a87cb04ba0784103401f8942007c5b18027911e007c01e8fff0af211bc14d8027068a240c18a8a53163210dc0c0915303aa057c7e68c8e814b188c89040558d36004a01ec03d08de240c09f8055030207544478fff0af211bc14d8027068a21dc00f8a53062a0dcc05289a680ab11bc013888f1ffe0fb42bc829b068a00f409f885b11fa007c07f848112920c542238055070e178209fc01f098e2d6c481894907da1f9c18a832707660564333815f1d422d341e38371107e071c2178200814b11bc4478fff05360fb42bc8345004e21ec46c885b1152240c18a8ca52476029409f8071030a12c201ec4c7003e2d6c00f8e2d003e0fb418a803d15562524797403d803e2aac01e81730fce0c9c1d98ac506ca2bcc1bb82da86cb20fc1c883d885b7007c555894907da321201ec46f004e007c1a28975062a294c555803d16860b6c56286ef165207dc0f789a71d2239ac32e887685b7252418a83ed1e5d05ce41f85d302e6007c5298589010611bc0138345111e3ffc38d8579053600f45a1865d1c9a0f945aa852f03ea1efc1858ac482e7174c41f846f03d2007c4a483ed0fce0c5419383b3155602f479782db06762b1457983710616097412a87c300a605cc1b2848704fa00021ecc30b08be12f40b981bf0ed2004c02983d8899f20fc23a44cb8a5e1c4a237c31512920fb4237833e898f223c7a2446f862a11ba1b9c903062a0dcc4d344b185d606020d6c82b035a131a13dc699105609ec25844c79056118c505877f002512c6415904f1416004a250c02f003e121a0b9c4b7220605ca239ca5314262dba231c80f101a118c298446d904e11b21f2c01f1426294c1a289030302454c13381350ce90dce31f8e6b03aa27aa00fc033003e0dcc01987e7011605b200fc033003e0fb418a81f1134e073435685e516820f942e6808900590f964a4897503ea3a1c19f401f803e12044a483ed062a19843458657006625243f383e5167a06a435f401f911e007a237c5f7134d007e5ba801e88db282c29781ad0e9d0d1632b8a7b00662a22101c203068911ae22f8fde875b00741d642ad855a05d4037442d84261dcc21f8c6887c7314436c43d3837e12821d6c7130e2e16ac2af439f87aa0a1e23484670025047e37588390bb60f4c08f806d0b0a0a1a08fc3d3073e18ac37588390fca12c408f8a7507590f4e37588390bb618ac3f2839f1dba047c368439f8bb620e4375862b00a20eb429e84cf0f0613b21b9c657168d0d8605e8cd6866b1bcc4938a7885f711040d390d485b70fb414e40898c42022478342d98ef21c4a0dbc75b1e55043e2748cf70779040e298839e816f1d84445408b816e0bf404d808b0a62202c3c0877d05b21c940db8ecd0fee40bc1aa810f12ee22cc18a83130dba040c1e98334811702dc045882310220b7c26580130b4a1b1a087c0b7021e14c43c082d90efa202c817802f0fee1f2417e809b06aa45cc0db87eb137e22cc18a83130dba040c32b8aea836f0f7c1f683d50db9043e05b81b71046022c4088a0b05be043a0dbc0b70116))))) (q (q (q (ReplayFast.packedGroup 6 0xc5c18c81e903ee0cb41948b09030e082c1de86e50dc22d7427a8773002a131c0ff8b1b11be069c22082f30915061e1cc836704a63fdc21782e3091a2c6a0bdc9531826048c35585fc82df05bc57a817b158e0bf404d8033003217945b282931656285c1898165134e2fb44c0816d0caa25cc0d48bd116ba07dc0f78c7709ea03120bdc09b006600642f28b6515ea0a4c11782150f962b7c89783750be905be1498af5155a061c05e831302cb026c0198b9d0031058e7c381648283058402fc5c300be251208cc1a118d904264c0899d0dbe243429284c71e7103e6469849e818b02e405f865281870d3c37240a788ca029a05dc50d0b5e1c4204fc3a7063902761168f1705b1023e44984868117063c0cb812a81130f0c28140478dde030a018c0190116031200cc0190dba089c0448abd140639dc5a280311622168c3e58ad503ea0c541bf816280630bf400c86dd008e39dc5a283ed062a022455e81f509022d040bd8b3d044e023c575839500622c846798bd1070625cc5518bed0c5e03ac0e640478f1a050200cc17b167a089c0448abd1cee2d1413887cb15aa027c07c8b1103e20b945a088391e961c6c00c846908ce14bc00985d302120ea200cc0f9162239dc5a282270f962b540448abd05ca2d047a5871b03e2027c04e8271008e01bc13c82a316fe0eb400c87791fb9011e73b8b45044e03e4588827101122af40bd8b3d0f962b541728b411e96027c0f8842d0e721cec08f8b2106fe07d4501815902de104494084f304520d9c1cd8aa3008e02ec48a82fb093e13e427183e281f3027c1ef8089157a1f2c56a81f51cee2d1407c8233168103e604f8409217a05ec59e883d09020f7c3e58ad504e239dc5a2822701122af43c680f90232129c0cf8c5f011e0c0c1148ff715d5023e0fa831306ea0ce46b089490e76023a0cfc08900622944590883d157a14bc3d3819f0fca2a8c31081cd001d04663a085d9107a022455e8ad503ea459c3e1852f0dd606fc68d84bd0756180a07cd0bd0e82116422b84990a5e03e204fc7cb15aa022455e809f15d608dc38d8119085e147a08cc2271cee2d143e58ad5013e07c40a0817b167a20e41388237170a071408c4237844e39dc5a287cb15aa027c0f88271068608e411b4343844e39dc5a287cb15aa027c0f8817b167a050441c82710a5e11640df8119823212ea11bc7cb0282089c73b8b4515aa027c0f8817b167a20e407c811985c61f2c56a8089157a027c5758375062607d410a82370232232207cd1670ba617641e98012813f05ec59e81411072022455e87cb15aa09c473b8b4502e62c447a5871b01f211a4233852f0026174c04f83a881f320e46d083d507ae09e413f80f904520dbc0cb852f1876004a0b9c39518ea11540b990d2828339dc0a0427185fa39dc1a18b3f168a022455e9291175227041388b73162109c673b8b4501122af4948897317a6089c6a38cbf15d6082c1ca8ff683e32c440448abd14062bac138849482f739dc359816c82832d140bd8226818b1f240b640898f9205b40458227168a280c0f88b410dda20e40d487cb15462b5405e8141165e022401687e516220e64062414182da022c1138b4503e22d0441c86ed0f962b540d485ff09a62c84315836302821f9438d83990a41134e2f1816d0116089c5a281f1168206a455187cb15aa02f43348a030a22138c66b852b186e1edc39d8b1112960e042de40c5818a2baa165c4d30595142e40785370e210b2e28589d483b7076c0ee82ca877f121c1df821e8a8b10742ab447184ce09942a243c38786121a00ec0830102143400e822c87d311c41f4415b82b6123a33cc75d23f21fec4e589c919ea1cb436f85931c0d19d6042839108be2172207c40f0c9d0e961b5836904160e92338c33f17d919765a68b3724a219c40178b42890b2b142428af2886706bc0d58433080d05a61fa81688ca71284203463b89c62f4436a829b0c7511ce23f8406830b06142394035806a06147df40b7806a061405b43ff806a06141ff4545830a00d42a242bd830a00d415e408f806a023a228c035030a114224ac185006a12520b1c185006a058a2cac035030a16520ebc18503ad13ae01a818509d508ae0c2822a88f3061401a847881d300d40c280e883ff00d40c281fe8c8b00d40c28f2c80cb061401a8064818b00d40c280c482b700d40c2815a8c77061445c4633830a308a0b8c03502e118c60c28b3081c30614070460d830a36f2304c1851cd117e601a818513f117de0c28bc08bc306145cf4421806a061421045cd806a3772141c185006a0a0a2e3c185142116f601a818525710d5e0c2803506ad16ce0c2803523cd16a601a81851149166e0c28035215916160c290b0880706142014579806a39aa1a9c035030a0d4a2bbc035030a27b205dc035030a02ea2acc185006a33ba211c1850845154e01a8e488a7300d4738451b830a3a2228bc035030a3c42276c185006a3932274c035030a3762268c03510b1002e01a800a898f00d442644b1806a2142250c0351091127e01a818516d9121e01a8185110511fe0c2803510fd000e01a8185000511de01a818510f101ce01a818500e511be0c2887a80bf061402f4427830a21da208c1851721101e0c28c8e8803061473243e5830a2dc21ecc1a9122e047a0cfc1bd107218bc09587e50f4a) (q (ReplayFast.packedGroup 6 0x3c42243b9801e2d521d6c00f16b50eae0078b288753003c59b43a3801e18da1a6c00f155506d600786f481bb003c37c4043854211741dc4037801e4672017c00f069900860078b4c8037008400d804280431cfc40d801b0eea2eec01b850a80371dd4413880f001e10bc2368775104e190400d802f00620ea426c802101ba176c579833f166e2c6458385eb134e0d3447983a31556037e377804f0c5a3ae206ec6410df6003c0178031075603fc35983ad0786284c19f8b3716522c645838b610bd60f9c28e831b134e2fb4459821d0436037c06e891312e6241474883c5078e04d41e988ab080e06d4145848a87a7234425082eb09b50f0e0078af2875b003c579800f22fa00bc0188a13067e2cdc5948b19160e2d842f584fb07ce0de44d38bed116626044b989050dca3a441e3821b026a18ea1d5c3ab024b003c579812516310eae00783ad07562bca1d6c00f0bd62cda1d5c00f067e2cdc7bc8aaa85d3003c5798b3705d22c1a1d4c775104e1a74406401b904e006a17ac00f005e0bd21d2c00f0f9d0e6e0078cf5063d0e660078b61216e2d52021c00f00850e560078b60826704cc389437f8efa004a18dc31b1da902be23080af10220dfc1b382dd08310dfe406891908310dd627d85eb1ab10d96017803086c71c0c238870086a713c471843498cf626121a1c9cb07fe332a07cc0f904d50cde2f58ec286670c5409c88b321dd0cb60d58441091d0ca629f84d70b0d089e1138b62863b151c2a0865286233ef438b871308fa16ac1cf42fd9d2e101a138c423063209c2004c21f03b2002464b42fb8a12004a172c0ed0a910b66331828285470c64258403180622d0a149c8350816116c244880f0a66066c5d04205840a0f4201cc8290072165c20c4039905239f401c427388fe2f642d942718bde269a126c42f1e6108f641f8ddb0a8908e61648356846f394c7d580cf07c904ce03d8710816320fc058841d0bb21d2436684ab0f7d02c641f80b10266015c3d88dbe826717642a240b1907e1fd425a805680f709fc13c80b10026153c099807a807b20dc20e8443096e071401e407d88ae01f2119c82b08c508b6185839d096d08a639c841083e317542b441eb8dae0ccc3f541db80aa3cd20e6c30b0afd06f621d849e83532074361825a834f2374179419f89122ef41f4419784fe004a022c6e5058e0efa019c75d139627344bb88cb19ea268436c823d18ee1e7426b80451b25003e019800e831f139426e897501d20aec06241878aea31020bdce7b17d105ce10e843906b105be2e985d9107e22ec20b8337032607146368310829b188c0e3814c82db1da4206863482cb01cc4704163874e37aa09fc3890bb2174c22f84b8823f1f24717411b86161eb2080c4471ef103b6258893a81d701b413940c9837a03b409540af9022422c2ba40338066195c018400f8f92003a04dc31501d634ba049c35b194e0432016c98b17da1c0438183210033151c2a082650ca500562f28360801f003c00a86eb01260f642ed862b155a1f2c17e80bd003200b41f780af158e476c57a84f117ad00660498015001e20e417e87cb0c561bac3f283d9155a176c04d8033003217945b28b1b023e0e6457a80c906261d5435889a707c223cc58486a7019a09f430b824d0cde004c28c88d71c0a125a075ce731395005600a8093806605b200ac00f002a18945ae809b16ca00cc00c85e501d608bc1b187cb16362b7c080834707320eec3c38aad017a0e040878315161241a4049410f934e2fb44c089c911ca0b241de86e70e0a021c1df4101801e03ac3e58adf06c6026c01980190bca2bd41898e330d6d03ae04d80330032179456387cb15be03ac57a83131f0e33fa075c347001e026c3e58adf23b62d745638015006600642f286b30c4a14445b28a171f0e07ac082897506a21b6415d8f5309ba03140748b1b107a03ac0808383155904164c0899d13920b2410987fb0ffa1a14228847f19ba0bbc4a088088203026c00c85e5129238ac1a08b0907be05ca00ac0330136003c00c801502020d8c08d4101802a026c5b2836500322ce45ae8ac70f962b7c0808aad017a0e0c7c3810515ea0e541d280cd024625544ba8c0712923d4c1a941058706035c18981628203040404d8b5d16ca00640878b388203082c00a83ab01361f2c56f8ac716ca0d948e18f87042a2bd41b38ff7085e30e436e40159672005404d801916ca3e1c50440159672026c5b289cb181604fc2808b39013600644e586550cb227344d08977142e00540808410802b2ce404d80191396195432c89cd134225dc00a810196ba2d9450b8f8703ae043a00acb39013600645b289cb1816048c06689d110ce273458d836523862d7450b8101155a005457a80c901be108426288b30a1e100c1a4848c8203252c19a80d10842127c3b2843f1166076c32285fd020a0404249401581360e6c5b28f870749003e3e5816f001e0e6c00a8a5123b6059431480f11cbe2d9c733836b1fd216b20b2c033167205b4595816f001e0e6c04d803300320a4c5b2862f17a217944b9817b12f500560b7800f0736026c019801916562d9400a8f8702da0fec31783bb167100560078033035205b2007c09b006600642f2816f05262cac5b28a17155a014c3e58adf0c7a003c05e85fd128e25344a88bd31752219c0b28bd1016a) (ReplayFast.packedGroup 6 0x185c14c820481e715cc39140958a7e1312047c71b02fa124404a87232202023a048c45507aa3fdc51884b71b5e03ca047c08f0f8a02541dc855d044e05f4394872700420f8c1ec809103660c5c18c8f5d139627244e8894b19ea1cb443381cf065e0cac05f8025065a1234247846f080e16a446c8bcd0e12150c26481af1fb2318a0e7c0210cc6136c2fe41b3952605f2085c7cd02f9024611383b915260f6401083e3062e0c64220843f0122146c24f40918eda19ec3fd89c90e5a198c237840711b2128413585430e11023e0be80950e460ee42ae822709221ca4393802107c61c6c007833d0bd2178c1d48091085e44041ec8463087a10fc22081cf069a2a4c0d881b3070202f444c89c90216402404780e4839f03c485481cf1cbe0dbc1f6870f06e2082c0fa8c4b0dc1024638d817d012a1c8c248910101220f0c19e85e70bd20ee42ae8227012a003c0e5872907c63d744e589c9129621d467a872d08660fb47a686e10dbe12c446a893b1c7a1c242c98c9688670f6419e85e307521574113800f0866065423983aa886705f41dc87290e4e0f8c1a681471525024619e855d044e003c04a83b90e520084048867b1006272c4e48cf50e5a427c11385e70bd2003c1dc83e3043612c446a8e3d0e12164c66943eb906a0c2c55987368123179c2f481cb0e5200841f183eb0cfa200c4e4872d0866086c25880908867008433e909e87d70f8c2c291b3197d0cf62ae822702fa02541dc84910e521c6c45989cb1eba089c01083b90e46003c69c867b0cfa269c4c088b3131e072c88083d9087e127c469833d04d6076465f433d893e246c3848c970992334a17ccca10785072e01086731da506ce6038949028f02f41c08dc91a06021c20386d30a7217f204ac3b90aba12440be87290e4e1c6c2b980950f9a1c3c2418021044e19ec33e866f0772003c0e5883505f2272c7ae84470786051c0d942f98772089c00781cb10ea33d44598ead0bd2083c15a821307da0c2c39b86ef0fba1b7c1d583c309e211cc1d18614841f0f8c24f8185082207bc77541cb87b234bc21b83e1139627244598ead120617a41e2826704d206120a7c5470a42004a098c3c3088e0ecc1ec84951c0102561dc817d092215742b98227001e053c3e683c30b3227247eb890313963ab467a8875088e235c4e887290e4e0f8c3878ca107da072c29c8025080e0fac6c2829d078a04c41a68267213e1b7c10581ff0756080404a41cb84d207bc10d8884829f05f41dc80210e5215741138727092215cc00786510f9a1c3c17c820f0bf61f1c5c488b111ae238c4778973176610bc0a781cb028e0fb40fa86d90dc23bac10584db21ce0cf41c1834c829f00841f183a9029e198c276420f87c6008439486510e4e178c1d481cb0a72198c20341cb84d207bc0e583ed041e3d344428988839709a40a388031392240c39687090a7e10ca0a3c391061620d42178147097a01ac854836901ee072a219c3cd025e00c217cc70f07c60ee40108227001e19441d983d905f206cc728843707c216444e589c9139e17a42f3821108661194481896f069a06541e283ab04ce09a42db84b10b3515ce18a8a9287970f2c1e2813509d915c61e586ff0c85157e19f9070812b1c3c1e18489012911ce48083a90dc2082c24c41af835e06ac239455d8042156e32883648a07142430e449187721c741d6421988fe08aa001c503124a24a426382190005106640d8419033d0de61e1837907d9049e1d384bf02ea049a1e7c11f11ad0bde18a849083af1e5c2b9879c83870a0400940e18026174c36681c300ae1fd42a88369079e11ea002c6e5058e0efc00280e0831f18b402785350baa173c1d090bb073d057e33b81d6805300a40c7405b82be0bda02cc05b00b104ce7f28132852700e414945558c72157a018c64d0061154632580308a9f488c018415382a600c20a4c149006105160a280308297052c018415182a200c22a6c5510061151e35280308a831a5401845378d2200c2295c68f006114962ad80308a431a84018451f8a9a00c2287c55d0061142e2aa80308a0b116c282857106dd075e3ae85f880b301640eb41f38eb607ca0c3c461030d031603586ae804b00940624047871a011a26dc0290c890826316820889b31174843429382060a4a0d4c1030351134e1c49288840f20dc1034235873a08d21ddc62307750a0630f906880f70a0403d4277903a09da24dc81b0b4d064e0c9849a823342a408c84988833258c20c44c58c8e00c225dc64900610db6111836c894f3cd402a8225093303c41cb836a82d347641d683b91b46497c5e540fb844e1d741f182cd011a179c2a988df124a140c2c68ece8143415c244872300421c3c1ec83c31b020f8407d8cfd13922744481886708760f140b4848d01420a2c0ec8bdc892f0eb4113901b088e34da24ac3e12425009e6fc80271391003e0078e2e82f7003c0bd416d801e05b2244c00f2435121600784848907003c32e447d801e19c219fc00f067d06160078184814b003c05242cd801e0b32238c00f09050c7e007831e823b003c08e417d801e05f2236c00f17d111960078ea288c7003c6954457801e37b2228c00f22f9110e00791888877003c8d54403801e458a1ffc00f22d50fbe0078e548763003c1d843ed801e2b121f1c00f14250f660078b1887a7))) (q (ReplayFast.packedGroup 6 0x269c5f688b118ce26744e4897313221e5c66c8b770dae1e1438181b7170207bc2ca42b9891212141e1822708860eb43878371143a018415c802106260bce2f286731a750ae60e0804f01820bcc31382b9025a292417bc6130aa10bce1d4848305bb178c16641eb92ea223c0f54177906e0ac43a88583048903060a584c302ee03042878030818b20dc12280c50b0601ba077c0ef0573189c15242b1860a0ac43d642a9883e058a14cc82906163d8c6f3837e84d7052c2a842578a4a14dc26241658cfa19ec3fc879d052e2e040b2805a8347142c262412b907e107420f840b00ae17644f08b690a0e08f203fc12b00fe1b2a045c0ef03763fa404585470345093e3cc82a48493189c15280ef009e09440208013060a1684284806f0b0214ea096c627025a36cc018842917ea14d2123c2010dde0c2c1a24245906e1b42001c00318ed090e0a58030800f001c248420d89fe12820e9d0bb07ad06e6258894282fb0e141c183d90ac21c3a0bac5e5098904861f48b8681c313c427c8615010b187c1d5408182a61542006cf350f0e431436540078162001c047871b02fa126c41987f5044e003c006808501c214dc2d88697020e0202070c5d3010a020c24d822710661b3436390c5022e04840e9862d01c202061d483fb075500360be87cd0e36023c058817d10661fd4040800709361e2c00681078bb61efc3dc82a90dde0c32006c007011e05f424d80810f16004c113800f0e3620cc1dc87290e4e1fd405883d907560474006820d020e176421287b908d2093c1228366820f0aa41ef90bb00de09ac08381b902ea0d3412082431e39083638d808f016205f441987f5023a00341d5870f000e126c040878b0026089c00783b907be1ca439383d90e6e1efc2ec90bb0e4609ac0838315069a091c12481db01920ea40528c2a8103001c047817d0936089c007871b10661fd405883b9022a047400687cd0602089438d8115075620cc040849b044e1fd41ef87290e4e0f643878257020e42ec20a82870bb23fd410683670cde0e5c7f183f10c1e0ea2083c70f0e460c54135834d0932041c1d4426b8e1e1c8c18a843707c61a2c05e838110ea0a641354257844a0eac41983df0f861eec2ec82df21761c8c18a89a5075242a41a680530d16095c47581e910c5003641983d907da037407590bb001a1c8c600870e822b20cc2ed8b6905721d7c3df82dd02290ae641985db16d20c0416781158bb620cc3e6836f06ce0ec408a8562841b1b3436390c5024217b20b6c3d50e45042e0ed834c816302c438d808f107e1fd40be40b1800e05b4106808f107e1c6c0be840b0836107411e87230e1e17640df81c7032612a425586c7069a02c43e1861f017a0eac06e80531cea02d485585e504a6042c80f416d841a023c41f871b02da174c22b86cd02fa4a740c984ab083a04f405891f50b56161a0b6c3a90bc605b4387841b02f905b60b68723081605f20b6c00708be0834047871b062a2e24472817d07be20fc20e85d90d9a1b1c0e3816d069a3cbc1f6420d811e001c1dc83e30e3605f424d87270e52089c3e6870f05720ea42f1832b07be102c39183150bf61f1c459891d120e083417980131ae2422c1a68371017a0bda179c66f0b1214dc1e58299078215c215cc83f0a5601542f287f5041b1f34387845d0606133c1a680bd107e0f7c205841d0e46176410690bf05ed0a767f183a8842f147c262420d86060b743df410b8b561312081c1510a82154205fc5d30a6e1b32003c32f0772040c1b280bf0786023c38d83d908c6042c3878489062605f4248871d0e4e1ca441987f507be42ec2ec80071b9223945c18bed06b6178c06683a90a56185c2a886cd014a4a5a003c3130d660f8c2038411115a237c10685391166269c5f6891511e623941ac800706b508361898365044e07bc68788e512922e0c5f6891306b208342f1821707520bcc29589230915040e248832f07b202fc39283950bca0ee41e1808f0d660f8c3c681030f9a089c231870f09121c9c3948313134e2fb4479891311ca3e8c3538dc9082222b446f833d07be001e14e800705710cf6419871b0fe90ae61c7848b05720bca197c0bf0e4a0e54047871b0816155a05fc0bf02f90cb61bb834c8583185430e8623019a0d341bb835a817f02fc0478491107e0cfc39183c307721c6c19682c106ca089c3fa854507be107c19785e3075214ac26285510a9a147c820829e865f1f1c48383c51b0a1bf409788d70cde1542160c32d0bca0b02196c42f088e167c11342c18f8e241c38d82c1078a0f7c195c83f0fe90b063e388fb11622ecc38d86fd0582089c3e680390e1e0ea44808a8707560d342ed862d08890b0645989cb0dfa2dda14cc90513960a6205fc72307b2042c38783e109120f0c218833f011e0ee416087270e5209ac05f81ef04d22ffc687426b8e1e1c8c19d82f711ca178c5fe83a9087614ac13540bf8e461c3c1f0843107c602fc01284071d5a179c451890506363c0c21d42c18e460f64085870f07c212241e18431067e0ee41f185e51e3211f419982f7116614744c088e5017e241410e821b1a1e0f1414d86fd0e4e009420386df09fa11fa14cc3c7078a04e409a86fd04ce101c401868308fd09ae0978550840b3af42a841cf89060eac1ba83a883670ea4241910681f30b0407c41af9cce) (q (ReplayFast.packedGroup 6 0x1fc1b880b7072a20d42058557097e12dc83d807d039613c42908615022e187205bc227001e01b424480b10e1e0f0c0f5898113920aa2059c485091201b4185870f00b601fc1e186ef048e08041b980410f363c5c1108f97105220d4113839521561c4c007816d013f007c84c408b837603ba036c06d01160bd4113408b80da1fdc221406d80fe121405b804f07861c3c189805b09120dc43f38133004201b420e87f5103e089c059808b013e0ea42f1865102ba0b34060806f1dae09e4289807c813f022c1d6824b0c4e013c07381c1013e0a940968db305ed039e313804f00de042418284a5029a07ec08987170252143c1e8408b8042013c3378673090613142a88627011614946d981af0026027c7de80768167122402d806d083a1fd440f8227016e1c3c1e183b9000e476405983ad0bca0caa059c3ad0e1e0f0c1dc800723b20c32036c4890166207c113848500fe016c05b81330042013c1d683c30e1e0c4c3ae806d0cde19cc2418627098a2fd42be850b0a6a0ee400384f106561e4a036c4890166207c113807f090a02dc02783ad07861c3c189805b06e201b4125824901f6135c273857d0a5a0ea470f815d0bc60ee47bb82a5059a3c84073424b8bca34ea124c81f0e1e0c4c07d83a90bc634e41dc850b11110576244881f090a0dc425284b3029a3e4c16e40fb903e01ac09980210fce013c1d6822f090217fc08484a5096605347c987231bf2111c24b89cb139a273c5408977125e26844b7821d043603ea0a6cf171dbd044e6d9811307ae186439184f1092d0426313804f049d01b608484890166207c11383ad0eba01b4035848500fe016c05b8133009e0f0c387831306e220bc25184ad096609241d485e31a4606cc16684f107720f5c6d090f902a5042624480b3103e089c036806b090a01fc05b804f075a0f0c387831306e220bc69d84ad096617ac12483a88167122402d87f5081601b4035848500fe02dc0278371029a135c2be810901661c5c7a78f171bc20964129852d09562632084c0b70a220eb41e1870f06260f8c1dc80070eb2319c36a85e90bce178c4ba8108829b016c0a685870a7e1224242807f016e04cc02783ad07861c3c189815d0772001c703898f19ea119431391270a69057601086510a150536244807f00b602dc09985b517ea17240a681bb002648bc244805b00fe02dc099815d0785053605b8489090a01fc02d813317ea16d41e18371029a05761dc83ad0eb2001c3fa840b0e4600846bd855b044d05363fa840b00da01ac02780b30e2e3d3c78b8de104960962099c8370aae15a42ea841c816f0534113832f07560eb402d8489016e20dc010815d0e46102c336835d07720ea47de8651029e13142a885250f1204ca0b2c1650ff9091633e813482bb0eac2e0875d07861c3c18983e3090a08bc2448481088e3a044e589c9139a33d448189a1121a3cdc14b826d079a0f140ae865f05a6183205bc14d044e0cbc1d583c30e1e0c4c02d807f090a12241b8833d07be10742058723088e02dc1d6875d075609142bd85cb056e0ea427d85e30f2627541dc42b7838e188c365866f00aa14ac17f85e5097a46d41e74245838e1b34122866f0c46200c0f183a884db35ec3ce8297000e0adc17886fb089209b205bc565075a1d741f180210b823a046bd89cb139227340038cf5120626846c28297025e02dc2858030867b0cbc02d87f4829b0d940a682338ca200820a6c365091217941d583c30e1e0c4c03f814d04660ea43ab8c2a826b243437086df043a07fa05bc139026a04ec2088427016e243425884f50dbd0cbe1ca8443065b195c1b242b18cd61042157c75d075909ee13d871085531b841a587fc84f7142c03741a182a214bc09940a5848e0dca02dc0a500421224242807f00b60314093c661072903f6226844f09d10296244848500fe016c062839506e20c2c41f81c7081a15fc15880a5085601f432b80be814b01fc1b88489090a016c1e1870f062609ec18580a5018a15fc41f80fd0c460ea40e3839507561024391801f12aa3f4c36687ab134903f6185857f107e0ac420681c70e361ae43d786d100de06842e987ab024e31b412a90ab01fa2eac295427b86e2121403f805b09120c2c052811c818b0c2c02b88350551029602786ef105e0abc12e407f87860cb4387405b80b609ec113807f07560eb438d84850912031405280210eba3ee2052c1c70c4602940bb40c584f6110a052c7470189016e244827b044e12141e1807f0752110c1d583ad0e360294171805b1afe272c67a875d00fe24041d542e38b721d8c68a870c814b1c6c3b28f9f1392273439689a119861e5c01082e3056e20dc5e587ad00c20ee202dc48904f6089c2408485045e0f0c38783a908860c4c1d6871b08fe237405285e3116222cc5d489a113961b5c3cf81f700b50296244807f07560f0c3878313075a1c6c24285c10042071c41b82b1018a029415cc11d18cd09ee1b2807f07560f0c38783130e362f3a03fc3710912121415c855d009e071c415862d02ee09ec03f42b9890a013c2448371057218b40bb844302c7071c41b8a1d00c2058c63982ff00aa01fa0bbc1c702ee1d3215cc227075a1c3c38d83c305720ee48ec830d0bca1c6c195c51107c6178c2f485e70cf204244ba872d0daa1b5c0db81ef01db03b449a430d8626) (ReplayFast.packedGroup 6 0x8bc8ec85ff0d661ff466c86e708c6110421e866f06ae121c79a85e5069a057405e8981021e0c7c18b83be82cf0eb4039c3d9077207cc1f640098f9a1acc0738007076614441f183d90772089c1d691d907521c3c0f986790bc600244e589c9139a25dc0ae89a1195a250c17040098772178c1d691d9061a19e41f18a0913ea1b9c24f8073090e246c462815d13020c7c1df80091822263a0aec975134e1b5426e8116826b250409a40e7875a089c1d583d907c6039c08e816702da10bc2208437087e1c8c66780810f9a1c3c3ae81710eba17940ae8d3b0d06196410c415d862e0c640ff86df130225d4603815c82e335745e784f909ea0c5c18c818482db059c08e83ad044e0eac1ec83e301ce1d743e6870f02e214ac2a8812f0b221c8c0b6815282e31d742f287fd139627344e8897719ea22cc4d0886717a21b8418c81f509d5054e09580810a561544036850f082609e40a8801302a60f5416f920e82db1d7438d89db0da9059e08e83ad044e0eac1d485e30f9a1c3c3ae8901130225d460389a702bb0cc45e8414d845605c209cc5410025017e02f879c826b08ac2e184210f3d04b650e827a810314ac262850b0a1e42ec03780810296130a073c0e7077104a63968f191c0e046e29f812a81cf039c1d683d9000e089c391811d086e42cc36a410b90ae042a073c22723b20eb41dc800707b2046c1d9811d0daa25cc4ba898b133a06dc153853f02521c3c09585e50daa25d44ce897313162fcc633831701cd04ae29584c482530ee41d6822723b2001c08e86d512e6262c5e5825f17e6093479d412794f20d32073ccd91e621d6c2c7818d01cd046e1ec800707720eac11383a9075a04747b091d905c6178c70f897b12ea335c3448167182626740b84117862e0a8a089c1390e7904261698bb502e503f63988cb881f7145436a40ef8a16068401840e781f22f2a063c2d51ba5030e0fe82231cea0dac129819d05a211ea060c37907b102de26888c480eb063403a40b3887206f200cc6fb000e0f8c38080190e05029e32c8362813f0f0c2af8722813b20cc044859900ff19bc192405b80b60eac03f834d0df6001c04e8a930f8a0d8204ec3ab0ece1bec0038089023a2f3c82e86d5075225cc295898b24c205d2044c6fb000e0ae202dc07f069a1bec00385db0112015c0e284b51c2219bc30f83a90bc634e437d800700fe0d340448057038a384430f85db096a107c10383ed10661d9c07984ef0f9a0a54009870f0a6e309c02d897307aa262c1da4089840e0fb441985610fea44040be870f07be3dc4391407f80fe00ee01d83aa80ff20cc044841d02360fb40e387670fea01fc3d885d30f9a11ac17c870e80ff1b3403f86d08113071c41987490bb21ae411e85610ad24404311866f0e1e0eac3919159075101fe3378623053901b629284c480b70ea41a685db107e10bc22a845b08060f0c11384050566035c1f6812306fa257447d821506bd010600383b9044e003c6d186e119a60b2438087030cfa0afc2648088804f094c12a86ef00a5007e00e801f090600840138365044e1214244806d06161c3c02d807f07860dc4053804f0dde091c1008041014a1ef411088350b6a175c1ca809f013a003a04fc7fb013e273c391896f217a1aec0d28250814f0eac00e801f0906009c1b2822707520f0c053800f09f634246058cf50166182a053c01f004e0d94244806d00020e541d5801d0906008411383a90e1e0f8c03f80ff0786120427d8665014e25b44df89cb0cce138407e8bfa814f302c67a80c30c15007e244806d06e2121403f81cd038e009c1b2840d02560e5438780a7217a1c8c00f898112aa24b402d876907561acc113801d07521e3407f83c3045e13ec37282c7069e1c8413986890c1502ce1a786e8814f20fc88180bf00f9009e242848900da016c03f8371004e0e5441a80a5014e071c0e6840d083a078409540a7803a0f0c3878313039d009e38783c3062600741d485eb1166272c0138489090a01fc02d806d00e2089c18583e306e2029c02786ef0ed2010412e882f00420ad40f482890686199c33290090181029e1d485eb0e1e0c4c4d3895500f20eaa013c01d07521224242807f00b60f0c387831300da01c4113867f004d01c61858829014e0a6437781cf0e8612bc206401d891201b401c80b3090a1224036830b07861c3c189805b00fe0dc411380b700020e5407781cd081a0f7c217801d22ce17642e990bd0e46007c479807101ce14ac28682c080e30eac3878723003e260439088f3085e17fc18983e301fe031c07d8905116604240388773026904262f885ff01fe04240bc916d002504261f28487212a224c07140fb8e1e1c8c00f89810e4223cc1f1843b030204e412f81350e2a1dcc2aa84870982224c1f280e32129031e2f9813b13a50076311840d039a0c2c2978777018e1a6c22c82910c363d2488182ad003a1e9412a40ef816e0084244806d0002049a073c50f0e21030623784270822236424f826f1b9e272c4e488b30af2086c0ef40b7844e02cc1e1870f001e02dc391809f00da016c03f848509120e5406081c70aae04ac20640c18e46008403684890772089c00780b107560f0c387831307c6047463386d50bd225cc5f98bd3048a166205bc3b9044e003c0368489016202cc1d5848506160f0c387831300b6)))) (q (q (ReplayFast.packedGroup 6 0xc941d585e5179e138c36a83230cb200b44b940198bca0ee421b88d710061964190832313921cb400c40338772003c00387cd0e1e0c541f08033025614ac29f8f350e020d341ee898e80670c5421b83a908ca178c482898f11ae33ac380866f025e14fc25d401d844e002400380510f9a1c3c007801d006603741d5801520f60d342788ff2806717943e6870f0772001c41983a920ba0eac2ed80330fea42ec02589c91411012e396810506521c02019c3a90cfe1f3438780570fe6056401989551392048c40180cd085e0dbc1ea81e5018d00ce00383a920ba0eac33f85e507720f8c4ba872d1e320d440828c270e060dec18c84d709ba136c1f6825f04c2131c377839f07aa127c104842f17be026a00ec8330066012c064810307561fd42ec808920ba0ea4295801d218a1b32082c975180e269c19886da801b14ac00687f481d709e418840e78a72101a06ec61f0f0e20cc2ed82810026119c368811500ae1fcc6ca40d18e36015c36b86d502b215da064c83300961802044c0dd01d500ce419804b0fea42ec2ec8103006614dc08a80128097040c02b87f30296193c025855080a30024113846300a20f0c3e6870f0626007c39f86fb07b220cc044872307c205ec1f680c90bca17ec45987c70ba20c6c3aa833311c624144e588ef043a10ec1e2807f1aaa04ec07182eb17b62252064c72307861f3438783130e7e03242328905078a020412f809d8a82132a044c7cd0e1e0c4c39f83e31066017478a85e511661f1c4d38bed139623bc47d895512e6251c5d2835b07da033403f83a900aa31bc30b83ab023a188c5e786d90caa0d3414d814680ff19fc03c880307561d5c2ed86ef0f7101461dc83c3044e0f64004800f00a21c8c19f807f075203242f28f191392027203fc33f0e460f0c41985e3138a027c044834d0cde176c16b4051844e00241e1846310661f34387831300a20ea406485e5011201fc46b40518786089c3e6870f19420fb418984630bc6022446b867f00a10326419852b025615441928f1f0132187431185be81031cfc41987f5040a1c8a02ec73f106603bc300405180121bbc2ed883302061464019853700260c0409e87c1217631f2019c6c70d9a4a642a840298a563cd200ed0a908ce076a004c0330012007454983d907020fbc1a684a707d9007600480330f9a0072004c3ad044e0f641f180e7001200cc30f80c90eba00a43918d2f139627244e68cf5134231dc1de84f1041602642f28e2b11661c3c809805d045e0bbc0da80511b161e7202ec3230eba34bc4e58cf5077a274443389cd134225dc2754029875a0f8c28886b3076602042f287cd0e1e00a44598d3b17da267c4e586830d0a25cc47286e71b920172014c75d068e1acc18b80d1020a00a40fa8c0e81a30d1c1f186b301a20ef44c08bb319ea25d44e6899f0e0a196c373865900b9034618c83170eba03444e589cd13a225dc67a89a110ce13aa068c7050cb61b9c1df40c9875a089c1ec80e70066187c1e180c90e460cfc74089cb11ea33d44598cc718ee179406684f10a56186a064c3c308c60eb411383d907c6002401980810bca02dc3fe89cb139227344e8897719ea26844338e6d077a22cc7eb84ea816f1d7411340998a561852040c0810e8e054a02fc49314e2123a02ec47f0216017409a4033844e039c28886b300660f8c1ec83ad07521c8c2f182af1a5e272c4e489cd19ea268402f809907da0bbc3ce81d718a63d342e289a70b860c8c0dc4099868e0eb469789cd1342272c67a897713920f8c288822f077a314c02c85c5134e38ac19083230942134445a8941118a07e410f86d705ce202202fc33f116500ce00480e70a221acc1f183d9075a0ea42f182af0f9a1c3c05b89cb139227344e8897711ea33d44d088670dbe0ef462985c509e2082c2fb83c30192017c04c835108ca00ac18c862d098e22fc10f82ef03ea00ca064c70f07b20dc41c083ef069a0fb4027818f0742135c21486d50e361c5a04cc3d90e1e0eb437d85110d66026204dc3a90bc6049a04cc3e319ea0ea42e2805f18a623d42fb83bd12ee0aec2f18351013611942208319098e22fc10f82ef013100ae1d489cb181621d44a5834d0246196405e8c3701a200ac26d405f887e0b9c0b087970e66017a05bc70f0bc60eb41ec83e30012039c05b8371070211441f7834d07da18b402780c9021e162434385c50a020a1c00989870fd2238c383410f81ce0024504837108a2043c4c086df077a13c4105818f085213141218537143a2752087c9f514121bec373809a816f0f8c37d80b680bf075c02f410b893e11fc208822b195502de4fa8a090bc61b9c386847f090e026c4c0899d18a6045c5f6894711ca37240a6409b893e246c24385e312ea0d444d38271022e137426686d50ada152a04cc79d03ae0502025c5370025002600480b707b20ee411383ad23b21c8c025870f086e026404d811a8097039c004822707b21c8c8ec83ad0772001c28886b3064e10dc69780990a52272c4e489cd12ee1cb44d08cad0dae2f2c3ca82a70b16075402540b780121f3411383d923b20ea438787231db234ba004c227000e00243e683b302ce0eb41ec870f016e0dc41c0810b08a102de1dc83e3045e043c4e589c9139a25dc1cd81290b3a09d436a83130632087c26e80b6821f0ee433c83d907c6) (q (ReplayFast.packedGroup 6 0x1494006403380121fb450e8ab30066090c292801280f300241d3804f0266058c0bb40738f0e070a032c065001220dc01e86c680cb002426c8054807b00241c885cf0baa117c01e405f801220dc03e805f1f2501060048837081611540568f930fea0e44131804080bf00cc0cb405d801220dc095852b04ae1544285850f0bbe01462df829e808336fc50e401d803a0022019c009081611643fa83d70286287200ec541034615442a281451439006e09b87028033006c1e1400980120d9400c823280370c4c78c401980121f34387836507b200640d482770d861c8c3ab80070772006c00486c3000e09dc1b285e5103a1f34387869913b204841a685a506c20214363401b862a0f8c2328905131e044c053401980120d942f283d907c61f3438783c3003e0c4c00e86fb003600641d6872302122fb4459843107c225cc4728905067635541e28dc901720bac14188d10455007600483650772001c3e6870f07860c4c00f85e507b20f8c78c8bed11b622c447988e5123a26440b986590caa0dec00e84070822156423f80b3030603640c583590c86086c18e401d83ee0fcc6874019903a1814183853118621842006c295015100260048233001a1bec00c878d00121f9c1f183d90042089c02080330e4610dc3e6870f062a08441a6805100ba0fbc1f687ff139611944bb8195023a197c33186d9003a1b5202ec0330e460f8418a8227086e008437d87ff139627244e888751166240c43386631f9e0ce42f483fc80a30024010822707b20064006804100661c8c21b87cd0e1e08441a6866f090603c4733861d0c4e3c7c2624041844e0f6400686fb08c60f0c3e6870f003e0c4c02080510e460f843ff8131139627244e888751206219c6878dc91f9e36147eb816a80a30064006873f01de003400c873f034201440e9916f18b101061e187cd0e1e0c4c00f8463044e002401083d907c6003400c878d0cde19ec33e80510e4605ec1f08041120a24544e583c5091a34bc161828b057a069a028c73f03421542020c8f5116616140ab40338e7e068407784f321760f5c1ed846904f2004c03785250485003600480210ca2089c00783b90012023c01083d900661f142f385e30bd206cc00683470f9a1c3c020834d00a219bc6d189cb12ee0b62020c3e303620e0405e805d0082368c06589cb139225dc44d887501d2044407d85c6808319ec33e804080bb0e040d8843f1eba07244e583f512ee0a0a020c0bd070211dc0c28895010e03942ee400d8bd2178c3e28227001200841ec83e300321e3423183c3001a260c4e589d111ea219c02080ff0f9a1c3c00f86a71b4e05cc10d85531122237c07181ab00bd01061e187c507b20f8c1a681250362036c0b9805f0436154c46f4033844e003c1dc8009011e00841ec802d0bfe1f343878033068e01041a680510cde14846d189cb12ee046461383ec80a303c4733861d0c4e13c483d83aa80830f8c05e805d0082368c4e589c9113621d408280e900a1017605e89a717da22644b9894711ca309c2fe805189c6171a020c67d0cf619bc020843f0097025404b4041862e0c642438185112613740728105178900ce11383c302aa0032016c02107c60ea424181b31a0e1e843db80a313962724605872d0cbe3cf4381870109fe0774172402b89fe108c25882670ed624ec64b4019801200843288041006600b41d6800900420f6400c86fb044e1f34387802b0e460ffc21b8d2f04222a0405089cb139a273c1a68977125e26844b78195011a0eaa015c01900120f4c01580512176012c121870b0fe901463a2850b034614844ea4041805a0eb4004802107b20064113866f0ce619ec33e87cd0e1e010439181a304d6012e85d8019143a03ac0374041886e34bc18a83e1139627244e688b312ee21d467a89031342179c2f482bb077a0f1474b82bf041d00ce01683ad001200841ec83e3044e0ea424185e31a461f3427f870f0cc6057c4bb82bb0cbe109c08b8d3a805b02dc1d6402b80d204b420a814b0aa2193c0a740198772002411391d9000e0eb401083d907c6127433c80190bfe00ac4e589cd12ee33d44d086d51a220a9c0f3851b124900ae004822707b200642ff83ad077200848ec849d0756001c33c83e3001a34bc3738a6d08fe1f34435870f03e601cc0268195069a06c42f08381017a263c0888e7f008100661dc8007075a00841d484830f4221840b48c3f1c3e27240ec82ed00420ea42f180d50cc6269c05184da801b118c3fe4009801220cc02883d9044e006439f87cd0e1e00ac391831507c200b400685e50fbe1f1c1f688ef094e1a2c1a6400d801a04ac29587f50c3e3c7c2a8917b0c3900b63e6870f0e460f8418a84370e7e20cc1d484650bc624144e58e2b0fbe0f144aa83ed04be01fc04e80808057002411380190e7e014478a802b10661fd485d85d901ba015479a80890d9a43140c9852703223fd41b482410f8500ae1d4873f1e2a01743e6870f0df60f64419878d0fce1fd41ef90bb0aca176401681070eae14bc0bc802b0c5a0b6a015c5e5069a137c1a680bd07020ea433f85e507c60c6418b802b100610fc2118dc712aa1964603894900ca0d02016c5e507c60eac08e807912aa19644ba81050db200760fb86088033089c1dc8009000e0f641f1805110660074391800f00660064337867f0752) (ReplayFast.packedGroup 6 0xc4c17480c500e1009600a8003001a00241858391044e002441a819f08c237040c34023802a0d941134015802a000c1d485e3001a002400083b901621fdc3b3905d00b60eac24186ef013e0fac3e680c500450056004839100060ea42f1800d00020ee4058830b106a1d9c82e805b0756120c377813d083a30b4217845501e6235a006c009002a00340448226801b0eb43ae80030752178c0068007077201a400183a9075a1d74006800720ba0eac1dc85e3001200541c88347045e20dc01e80ad0e461f342b4870f062a38ac11f801b12aa2604280826904ce026c1df831e801b000c1d485e3075a1d741f180250042120c3288d23001a13fc39187fb1a76272c4e68323064225dc67a89a10962197c37080590cc6109a012c0030752178c1d6875d001200541c888370f9a02b438787231c5626044e486e1041631ec217845f100619fc12b401580060ea400a8007077200e4113801987861f343878313003e0d942f583ad0eb20f8c00480190f2622c43e3801b18ce23cc4c0850109fe2ea4477825f09ca24343188785004a0cec1db8f950e4500e61d6801507721d6400380030752178c01c806980421944016403980060ea400a8007075a0ee43ac905d075600e41dc800700061f34011c3c30e1e007c0114015802a089c1b28085046500563fb80030752178c00a80210906194400682cc802b000c02683c30f9a007c01c87cd0e1e0c4c1d485e3069a035c00a825700be0404391404d87520eb41d5804d044e02140108483188d01362f184fb00121d741ae905d1a460fec010871b0cde068c2a240398c5a01e2011c3a9069a035c18980bd0bc6269c3e38f79003625544778075088e277c043833b051e03e200ac67f066d000e3e680030072089c03480150012047c0018835018a0134039870f01620ee40118020809b01b4052402387c60eac08e907b0daa13e44b98bf317a632fc105849907860c4c5f685850cfa113c4014015800600e41138003007201cc00a807f00120c2c3778835027a1074288808b009a008c1a6404d8722136425f814f1b321542011c70f003e0f0c11780210772008c2f4800f001202c41f1804d0e460fac02b80d11062090a026c5e70bd20c4c05e8447176e086c29c886b009a024c06983e50cf616644e5897710ea3a84141408b80e608ca03fc00906161bbc41a813d083a1cfc1b98e130a5e311465e8522802b000c01c822700060024034801507c61c3c1d5811d01620ee41a6800f0daa0d8483d89730bd2179c27c8bd3131632fc381870103b215ac172401580d2000c004870f075602c400a834c80e701cc024403980720022024c049044d01ce001806900b7002402d83b880d3000c032c0010011008e05e831311b61f1c609889f11de197c33185fd08a607dc2bb8023019e0432001c7cd0012000c03288370e1e01a41c884a709b202b41a68723017a01cc1d580b50bca007403dc257002501ce30f807280d30eb40018049044e1d74032870f0786017418985e5134e236c458898118262ea463b890d057613c403483ab023a03f427a80250bf901a66ef82810cde017c04f406580060ee40038009106e1c3c1d6807b072202b4391831500d20eac30f806480f7000c024822707724764003870f075a0f8c00f83c3062604a4479898105a631dc1de890d09e201a41d5861f00f20d347d5807b0bca006c4598c670eaa263c26e828f06f6381c11b859501f2235a03dc52b1bbd01a67b08bcf12e604ac4c59088809300243878365010a27f44ab8007003e0f0c21784af00320c4c5e788f307560d6c066827c800715741d68227008647641dc8021093a0eac11780070bfe1c3c1f180090902012403680690e460c5404785e90bce000c4b982d880930eb4113804323b20ee4010849d0756001c38783c306260bcc195830c8087010c010804907fe00ce328803280931c3c02183ed03ea089c1d6801f07860c4c10a8c4b0779010e1d682270012022c3ae8347045e0084240865100661c8c03d807f01fe01b407883870756010c47f85c1029e21c430e804906a501fe387808b0042089c004865100661c8c18a83ad072208bc2ff83e30902023404785110bd2179c00189730cc60a0c115871b0a7207440f784d90db2053c26b807f0d1a03d4281845e80f7089c045870f0042002432880330e460eb43ae83e3012e01b407883ab00863ee41a4814f0e621ccc03d88eb139a3a8427687fc812f1c3c0458021044e002432880330e460c541d6822f0bfe0f8c240834d017a0234288808f0bd2179c001897311ca0aec32f8ea1010e039a001cbf317a640242258002811f1d7469d88b30d6a267c4e58164811b0084113808b001219441d6875d07560e8c7dc871b09b2053c30a8f1f059602ea045c70f003e0f0c1d682270eba0c4c01083e305e6003439184471d02036c4e589cd043625dc43a88b313420aec750853905f902261188009103e0e440574085835a0022040c00908aa3e4a036c0f100da022c15082fa80f703c45d98e790c3901b63138b668067002422a89b7199e3e4c13f807b006501a60048391081611544db8d991f2619d476b8e75050900ce0a8814b0026287403787110b62068a006c009081600cc7de806d029e0a54299800d00d204b2036c06d0aa20544009407f8a1e0b2c26a400d8012102c0a582430aa2))) (q (q (ReplayFast.packedGroup 6 0x1c0078f0e8017195c01040038042195c01083e3044e0004001800d0772001c007801b0786009c1f68d4713022ecc4ba872d1fae27347f38e030e021c0c0f684dd04be002c039893f085e24dc4014027801a003c00383b900da20fc035830b00f228c403e8061004e0ea482e83ab0dde310c262402780420a0408e8e0312e6262c08d870080370034036883f00e20242001c001044e1c8c01383c3067e111c00d83ed042a000c1d485e3134e14744c0837d0dca0d3427d803a8007085422380030772001c0078d47176e26041be8975069a322415583aa800720fc026834d00060eac08e823a800720fc001401b844e1c8c01383c3088e0cfc117802b0772001c007803f075211942f1898f139611f400d88d70e0225cc132826904ce1a1c23c88b7123601bc49a86da807f00841f182270056003c00383b900d6009c19f83c30002017c295803f07560474029907b00ee319c70184f909ea17a44b98bd3131632fc4868701041612c4031893b0a9212d48de403f8a5620fc192402b804e0cfc1e180010d66089c3c6802b075211942f189cb08fa269c4958955130200fc1a6805d01ae14bc76883af09f60eaa01fc5e3045e03fc01f83ab09f613dc5458d7f04e500ae035805f0a5604ac12b85510a1e0142013c3e300421c8c00082270f1a01c4032802b0772001c007802707da010c1d485e300d21a243438067130227241098cbf18a611e4200891b06461194633898f126e2f22021c02107c60d3435980430a560eac08e907b1912038427a897312f62f4c4c589331e9a2f2474c85cd0589009e1f1807100ca1c8c18580550752178c013402b80e2019403a8057107e2e14024805d00560c2c02c40158186005203cc22d002901de0b7801480eb04fc00a40739f1e0052020c0410c75011e0238014807f00fc00a406380c60052038c389002901be02081f880db101400a406b873a005201ec38b002900c61c68014801b00540068031007a142c207400597660012015c52f170a1efa013c0690d0e1a2403389810dbe1b84105802703d22fac36b8323064225cc4c5802a80cf25d45d6806680d3348c28084ff00ce25544c089c90c0e1b846c3880280cf25d439689a70daa1c04191832101d9016600a806500ae20fc181830900c201bc238805d0956004c28f84bb00b202ac1014065802a04fc41f81c70ade1b34030c5370271017e00a8623038e073435c841680ab136402f80550e32015c10b8015046a02ac2a8405f802a16ec269405d907e06fc2a0847080b710d47f74059810614dc03b84ba80af005441f838900d6071425c80bf08bd0136295883f038e188c3654049808600ca014c0290011010e00a861f0f0e490c04c4041864e005201ec10300f500e639680950e0100de2ed80de806714ac12b84c51e3e143c30e80f716d603d2000c001006d0096000839880470004221402180020e5200fcda310c2272471e9284803b1cec11440198a563d44262401780020e5476d86da802b00041d2400d82962e140d040098a56187c2ed83250d92154441f92968007187c2ed83250da21b0402a40018f9a00240068837000600041f6870f002e00541b8801f07060d340e3801900c2062200cc0090e3220dc2a281f10099005600b80010e1e003400c801d078600542f1805d07510056006825700be1c8c18a8085044e000c1f6801507590076006825700be1c8c18a801d0026002400183ed03ea20dc22f8023069a008468185e311d60ea45d4812b0dae142c38d854480470e4c23a82cf06cd0086006825700be1c8c18a800307da07d40104019801a005c00085e500321c8c04282270e1e000c1f683ad00820f0c189801480433d6c1a640198012003400b8019143a07140308837000600043a3830f0e361c3c18a8085044e17941f683ad004200541e14021862a07d41c9834d1a0623ac5d48c2680331c3c18a800d0bca002400183ed03ea20dc3fa83df18520ce200bc0010e1e000c1f683ad0012003441b8007077234b44b98017044e01241d4835500322e2412d8722802f0eb400183ed077234b44b9898b000e00348ec81b7179614fc12f80170bc6179409583a8802f000c1f68d2d12e60fdc5c483c301021c8a000c0090002003400b83650041005e003870f001a179400b802180b6089a00bc00307da003424d83f7078500363e6800c802b1d7467f400d8042156c387802100060fb400683c307c6002411380150002010c1d683a90906178c157821515020ef400b844d089e26042808633093d0056113870f001a0f0c00183ed19420ee2006c7cd0012003441a800307da000438780b1004a089c20c8d1f0752005401140258466003400480010162008400183ed004a1c8c18a83b907c6003c613897317e62f4c4c58bed0dbe3d3437087010bd2179c2a985930802145c33e8802804b00244db814b00ae4402011c973184d0036010855b00190056230880f0b620d942ff85eb030e019c5c4819b0a0a1c8a006c7cd044e000c1f683ad0e1e0ffc040825f001a0ea402191d9077234b43d98bca801b1c3c113802100060fb41d6800d0ace0ee2006c00307fe00cc01040038f9a009400680090006081c00a802300ca089c149905701622f3c1d54025801a000c00a849b044d000e00187cd0752003400a8025004617ac0018009044e120c38783c30526) (ReplayFast.packedGroup 4 0xf64004834d070a089c21680010d661c8c21b83e70bfe00441e1846d005e23cc47a8903122a272c6c2805b0c7e00d2008c0210cae000c1ec872300360004014811d0032008475a9006801300141f680010d661c8c001822701fe0044004801587b21c8c01083e3044e19a41d4842d079219ac208801d00271a24343849e802300841ec83ed085a10dc1f383c3018211b44c188f311ea1dc4481891502b63612004c03107750016391800307b2089c002834d00220f0c0048b0107510026002801100160004004852b0256154478f817e8023000c002800b00020f64391801b002a0074337803d04ae13142a8850f002200ac009822506d500ae01e819906da153a00ec02107c60ea411388a720e6272c39d87390cd6302c23284071e7a0c8c190820c802b00f40028003001600041ec8723003600a40298015005214ac09580330aa2143c0a48b8480331c6c019400580420f8c000822700060f64391843707ce00641d485e3000a0cfc23e82cd08ca26e43448687120a272c803866b078a360c00e82c3093d001601085e301fe08bc1a38047075613ec33487b700561a2400283210cd600ea002c8b1000a3b4201dc3e300822f8c022402b83c6229a00cc0210002188c32b852b004e188c00c40278bb61bbc027853d0852131200dc021044e)) (q (ReplayFast.packedGroup 3 0x1c007800b07da0f24216866900420f8c335801708de2364009801e8017089c001800907b2001400083b9000e003c00583a90bc600341a683350f6e0054008849e802b246c00a801780420f8c33482b0802b008400383b907b2327c1fc89c1137200944c88bf3051a1c046d18937002d004615a843f00c2012a006c0050002001c00483a9044e003c82e83ab0772002c01b862d0a6e009a005c3a90bc600b2000c00d0001002600580010d6617fc002800307b2089c295800d00120ee4003800f088210fc01c8981139208e46d140098a5600341dc8007001e012a002c009000a0fb400180148013008400283ed0006) (ReplayFast.packedGroup 1 0x420cb40118021065a008432b802100120ea400283b300060f6411380010772)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2460740 : (runProg 6 (evenMask 217) (s2460740,get4 s2460740 0) p2460740).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.H3 := by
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
  have Z258 := (m.upC 5 0 [1, 13] (by decide))
  have Z259 := (m.upC 5 0 [1, 21] (by decide))
  have Z261 := (m.upC 5 0 [13, 21] (by decide))
  have Z263 := (m.upC 5 0 [21, 37] (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z271 := (m.upC 5 1 [7, 13] (by decide))
  have Z272 := (m.upC 5 1 [7, 21] (by decide))
  have Z274 := (m.upC 5 1 [1, 13] (by decide))
  have Z275 := (m.upC 5 1 [1, 21] (by decide))
  have Z277 := (m.upC 5 1 [13, 21] (by decide))
  have Z278 := (m.upC 5 1 [13, 37] (by decide))
  have Z279 := (m.upC 5 1 [21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [4, 7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.pinC 6 0 (by decide))
  have Z282 := (m.pinC 6 1 (by decide))
  have Z295 := (m.upC 6 0 [14, 22] (by decide))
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
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z382 := (m.upC 8 0 [10, 0, 24] (by decide))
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
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z448 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z450 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z473 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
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
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z500 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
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
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z529 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z530 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z533 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z549 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z559 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z561 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z562 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z570 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z572 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z583 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z586 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z592 := (m.upC 12 0 [14, 8, 28] (by decide))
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
  have Z619 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z622 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z625 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z641 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z642 := (m.upC 13 0 [12, 5, 45] (by decide))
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
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z763 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z769 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z775 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z778 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z781 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z784 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z800 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z809 := (m.upC 16 0 [20, 24, 0] (by decide))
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
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z866 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z872 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z873 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z882 := (m.upC 17 1 [19, 21, 25] (by decide))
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
  have Z909 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z911 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z925 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z926 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z929 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z935 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z953 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z983 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z987 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z994 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z995 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z996 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1008 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1009 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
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
  have Z1055 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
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
  have Z1132 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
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
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1189 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1190 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1191 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1193 := (m.upC 23 1 [22, 21, 55] (by decide))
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
  have Z1220 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1229 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1231 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1232 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1234 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1235 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1237 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1271 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1272 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1280 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1283 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1290 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1316 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1325 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1327 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1328 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1330 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1333 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1334 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1336 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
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
  have Z1383 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1386 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1387 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1389 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1392 := (m.upC 27 0 [31, 19, 11] (by decide))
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
  have Z1414 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1415 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1416 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1417 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1418 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1419 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1420 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1422 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1429 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1433 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1436 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1442 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1445 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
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
  have Z1490 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1491 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1492 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1493 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1494 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1496 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1497 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1499 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1500 := (m.upC 29 0 [25, 13, 61] (by decide))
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
  have Z1529 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1530 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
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
  have Z1581 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1582 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1583 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1592 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1601 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1608 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1615 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1619 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1624 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1625 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1630 := (m.upC 31 1 [27, 23, 15] (by decide))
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
  have Z1649 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1655 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1695 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1720 := (m.upC 33 1 [32, 35, 37] (by decide))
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
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1773 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1774 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1783 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1821 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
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
  have Z1852 := (m.sepC 36 (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1864 := (m.upC 36 0 [38, 32, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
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
  have Z1902 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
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
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1947 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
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
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2072 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2078 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2081 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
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
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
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
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2617 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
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
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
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
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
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
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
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
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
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
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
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
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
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
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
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
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3621 := (m.bitC 32 0 (by decide))
  have Z3623 := (m.bitC 32 1 (by decide))
  have Z3625 := (m.bitC 32 2 (by decide))
  have Z3629 := (m.bitC 32 4 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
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
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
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
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3909 := (m.pairC 1 0 26 0 (by decide))
  have Z3910 := (m.pairC 1 1 26 0 (by decide))
  have Z3911 := (m.pairC 1 0 28 0 (by decide))
  have Z3912 := (m.pairC 1 1 28 0 (by decide))
  have Z3913 := (m.pairC 1 0 31 0 (by decide))
  have Z3914 := (m.pairC 1 1 31 0 (by decide))
  have Z3915 := (m.pairC 1 0 35 0 (by decide))
  have Z3916 := (m.pairC 1 1 35 0 (by decide))
  have Z3919 := (m.pairC 1 0 42 0 (by decide))
  have Z3920 := (m.pairC 1 1 42 0 (by decide))
  have Z3921 := (m.pairC 1 0 44 0 (by decide))
  have Z3922 := (m.pairC 1 1 44 0 (by decide))
  have Z3923 := (m.pairC 1 0 47 0 (by decide))
  have Z3924 := (m.pairC 1 1 47 0 (by decide))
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
  have Z3959 := (m.pairC 2 0 42 0 (by decide))
  have Z3960 := (m.pairC 2 1 42 0 (by decide))
  have Z3961 := (m.pairC 2 0 44 0 (by decide))
  have Z3962 := (m.pairC 2 1 44 0 (by decide))
  have Z3963 := (m.pairC 2 0 47 0 (by decide))
  have Z3964 := (m.pairC 2 1 47 0 (by decide))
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
  have Z3990 := (m.pairC 7 1 31 0 (by decide))
  have Z3991 := (m.pairC 7 0 35 0 (by decide))
  have Z3992 := (m.pairC 7 1 35 0 (by decide))
  have Z3995 := (m.pairC 7 0 42 0 (by decide))
  have Z3996 := (m.pairC 7 1 42 0 (by decide))
  have Z3997 := (m.pairC 7 0 44 0 (by decide))
  have Z3998 := (m.pairC 7 1 44 0 (by decide))
  have Z3999 := (m.pairC 7 0 47 0 (by decide))
  have Z4000 := (m.pairC 7 1 47 0 (by decide))
  have Z4005 := (m.pairC 7 0 52 0 (by decide))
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
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4024 := (m.pairC 11 0 47 0 (by decide))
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
  have Z4038 := (m.pairC 19 0 42 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4040 := (m.pairC 19 0 47 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4048 := (m.pairC 25 0 26 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4050 := (m.pairC 25 0 31 0 (by decide))
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
  have Z4053 := (m.pairC 25 0 42 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4055 := (m.pairC 25 0 47 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4064 := (m.pairC 26 0 31 0 (by decide))
  have Z4065 := (m.pairC 26 0 35 0 (by decide))
  have Z4067 := (m.pairC 26 0 42 0 (by decide))
  have Z4068 := (m.pairC 26 0 44 0 (by decide))
  have Z4069 := (m.pairC 26 0 47 0 (by decide))
  have Z4072 := (m.pairC 26 0 52 0 (by decide))
  have Z4073 := (m.pairC 26 0 55 0 (by decide))
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
  have Z4077 := (m.pairC 28 0 31 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4090 := (m.pairC 31 0 35 0 (by decide))
  have Z4092 := (m.pairC 31 0 42 0 (by decide))
  have Z4093 := (m.pairC 31 0 44 0 (by decide))
  have Z4094 := (m.pairC 31 0 47 0 (by decide))
  have Z4097 := (m.pairC 31 0 52 0 (by decide))
  have Z4098 := (m.pairC 31 0 55 0 (by decide))
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4101 := (m.pairC 31 0 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4142 := (m.pairC 47 0 52 0 (by decide))
  have Z4143 := (m.pairC 47 0 55 0 (by decide))
  have Z4144 := (m.pairC 47 0 59 0 (by decide))
  have Z4145 := (m.pairC 47 0 61 0 (by decide))
  have Z4146 := (m.pairC 47 0 62 0 (by decide))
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
  intro h42 h44 h46 h50 h51 h52 h58 h59 h61 h64 h115 h122 h188
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u51 := posOk (f:=f) (i:=51) ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mpr h51)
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
  have u110 := (R u46 Z2329 46)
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
  have u49 := (R u57 (R u51 (R u50 Z2490 50) 51) 57)
  have good : Claims4 f s2460740 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z3236 u59 59) u64 64),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z892,Z3920,Z892,Z892⟩,Z1505,Z2181⟩,⟨⟨(R u71 Z311 71),Z3384,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨Z1048,Z4000,Z1048,Z1048⟩,Z1587,Z2395⟩,⟨⟨Z528,Z3589,Z528,Z528⟩,⟨Z1196,Z4082,Z1196,Z1196⟩,(R u51 Z1763 51),(R (R Z2721 u49 49) u61 61)⟩,⟨⟨(R u7 Z695 7),Z3786,(R u7 Z695 7),(R u7 Z695 7)⟩,Z1387,(R u70 Z1944 70),Z2847⟩⟩,⟨⟨⟨Z35,Z3295,Z35,Z35⟩,⟨Z925,Z3941,Z925,Z925⟩,Z1525,Z2255⟩,⟨⟨(R u1 Z379 1),Z3439,(R u1 Z379 1),(R u1 Z379 1)⟩,⟨(R u70 Z1089 70),Z4022,(R u70 Z1089 70),(R u70 Z1089 70)⟩,Z1621,Z2419⟩,⟨⟨Z572,Z3625,Z572,Z572⟩,⟨(R u57 Z1234 57),Z4104,(R u57 Z1234 57),(R u57 Z1234 57)⟩,Z1828,Z2756⟩,⟨⟨(R u71 Z732 71),Z3829,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1415,(R u71 Z1991 71),Z2886⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3311,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z982,Z3960,Z982,Z982⟩,Z1544,(R u46 Z2285 46)⟩,⟨⟨Z448,Z3501,Z448,Z448⟩,⟨(R u7 Z1124 7),Z4043,(R u7 Z1124 7),(R u7 Z1124 7)⟩,Z1640,Z2471⟩,⟨⟨(R Z604 u5 5),Z3689,(R Z604 u5 5),(R Z604 u5 5)⟩,⟨(R Z1295 u58 58),Z4136,(R Z1295 u58 58),(R Z1295 u58 58)⟩,Z1860,Z2782⟩,⟨⟨Z777,Z3877,Z777,Z777⟩,Z1442,Z2028,Z2910⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3333,(R u70 Z271 70),(R u70 Z271 70)⟩,⟨Z1008,Z3980,Z1008,Z1008⟩,Z1567,(R u46 (R u42 Z2341 42) 46)⟩,⟨⟨Z495,Z3550,Z495,Z495⟩,⟨Z1158,Z4062,Z1158,Z1158⟩,(R u50 Z1705 50),(R (R (R u51 (R Z2616 u49 49) 51) u52 52) u59 59)⟩,⟨⟨(R u6 Z647 6),Z3749,(R u6 Z647 6),(R u6 Z647 6)⟩,⟨(R Z1348 u59 59),(R Z4165 u60 60),(R Z1348 u59 59),(R Z1348 u59 59)⟩,(R Z1901 u69 69),(R u51 Z2813 51)⟩,⟨⟨(R u65 Z821 65),Z3902,(R u65 Z821 65),(R u65 Z821 65)⟩,Z1482,Z2061,Z3097⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3247,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R Z897 u114 114),Z3924,(R Z897 u114 114),(R Z897 u114 114)⟩,Z1510,(R (R Z2194 u44 44) u59 59)⟩,⟨⟨Z315,Z3390,Z315,Z315⟩,⟨Z1057,(R Z4009 u60 60),Z1057,Z1057⟩,Z1601,Z2401⟩,⟨⟨(R Z549 u44 44),Z3598,(R Z549 u44 44),(R Z549 u44 44)⟩,⟨Z1204,Z4088,Z1204,Z1204⟩,Z1777,(R (R Z2726 u49 49) u61 61)⟩,⟨⟨(R u7 Z703 7),Z3792,(R u7 Z703 7),(R u7 Z703 7)⟩,Z1402,Z1958,(R Z2857 u115 115)⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3299,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨(R Z947 u115 115),Z3946,(R Z947 u115 115),(R Z947 u115 115)⟩,Z1530,Z2259⟩,⟨⟨(R u65 Z396 65),Z3446,(R u65 Z396 65),(R u65 Z396 65)⟩,⟨(R u70 Z1097 70),Z4028,(R u70 Z1097 70),(R u70 Z1097 70)⟩,Z1625,Z2424⟩,⟨⟨Z577,Z3651,Z577,Z577⟩,⟨Z1271,(R Z4110 u60 60),Z1271,Z1271⟩,Z1833,(R u50 Z2760 50)⟩,⟨⟨Z746,Z3837,Z746,Z746⟩,Z1419,(R u71 Z1999 71),Z2896⟩⟩,⟨⟨⟨Z162,Z3317,Z162,Z162⟩,⟨Z987,Z3964,Z987,Z987⟩,Z1549,(R (R Z2324 u105 105) u110 110)⟩,⟨⟨(R Z472 u106 106),Z3509,(R Z472 u106 106),(R Z472 u106 106)⟩,⟨(R u7 Z1130 7),Z4047,(R u7 Z1130 7),(R u7 Z1130 7)⟩,(R u1 Z1653 1),(R Z2483 u110 110)⟩,⟨⟨Z613,Z3708,Z613,Z613⟩,⟨Z1325,Z4142,Z1325,Z1325⟩,(R Z1874 u5 5),Z2793⟩,⟨⟨Z786,Z3882,Z786,Z786⟩,(R Z1452 u61 61),Z2038,(R u122 (R u121 Z2973 121) 122)⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3341,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z1022,Z3984,Z1022,Z1022⟩,Z1572,(R u46 (R u42 Z2346 42) 46)⟩,⟨⟨Z503,Z3566,Z503,Z503⟩,⟨Z1174,Z4067,Z1174,Z1174⟩,(R Z1742 u114 114),(R (R u51 (R Z2620 u49 49) 51) u59 59)⟩,⟨⟨(R u46 (R u6 Z653 6) 46),Z3758,(R u46 (R u6 Z653 6) 46),(R u46 (R u6 Z653 6) 46)⟩,(R (R Z1371 u89 89) u123 123),(R u6 Z1912 6),(R u51 Z2818 51)⟩,⟨⟨Z845,Z3906,Z845,Z845⟩,Z1486,(R u57 (R u42 Z2074 42) 57),(R u46 Z3178 46)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z3260 u123 123) u125 125),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z903,Z3932,Z903,Z903⟩,Z1514,Z2205⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3424,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨(R u6 Z1067 6),Z4013,(R u6 Z1067 6),(R u6 Z1067 6)⟩,(R Z1611 u64 64),Z2410⟩,⟨⟨(R Z553 u44 44),Z3614,(R Z553 u44 44),(R Z553 u44 44)⟩,⟨Z1213,Z4093,Z1213,Z1213⟩,Z1799,(R (R Z2747 u113 113) u125 125)⟩,⟨⟨(R u71 Z717 71),Z3806,(R u71 Z717 71),(R u71 Z717 71)⟩,Z1406,(R u7 Z1968 7),Z2863⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3303,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z952,Z3950,Z952,Z952⟩,Z1535,Z2269⟩,⟨⟨Z421,Z3479,Z421,Z421⟩,⟨(R u70 Z1103 70),Z4032,(R u70 Z1103 70),(R u70 Z1103 70)⟩,Z1630,Z2433⟩,⟨⟨Z583,Z3656,Z583,Z583⟩,⟨Z1277,Z4124,Z1277,Z1277⟩,Z1842,(R u50 Z2765 50)⟩,⟨⟨Z758,Z3854,Z758,Z758⟩,Z1427,(R u71 Z2004 71),Z2901⟩⟩,⟨⟨⟨Z188,Z3321,Z188,Z188⟩,⟨Z996,Z3972,Z996,Z996⟩,Z1555,(R u46 (R u42 Z2330 42) 46)⟩,⟨⟨Z478,Z3517,Z478,Z478⟩,⟨(R u71 Z1144 71),Z4051,(R u71 Z1144 71),(R u71 Z1144 71)⟩,(R u65 Z1673 65),(R Z2487 u110 110)⟩,⟨⟨Z622,Z3715,Z622,Z622⟩,⟨Z1333,Z4146,Z1333,Z1333⟩,Z1883,(R Z2802 u114 114)⟩,⟨⟨Z792,Z3886,Z792,Z792⟩,Z1462,Z2043,(R u122 Z3089 122)⟩⟩,⟨⟨⟨(R u7 Z295 7),Z3357,(R u7 Z295 7),(R u7 Z295 7)⟩,⟨Z1032,Z3990,Z1032,Z1032⟩,Z1578,Z2383⟩,⟨⟨Z510,Z3572,Z510,Z510⟩,⟨Z1184,Z4073,Z1184,Z1184⟩,Z1746,Z2693⟩,⟨⟨(R u70 Z670 70),Z3763,(R u70 Z670 70),(R u70 Z670 70)⟩,Z1375,(R u46 (R u6 Z1920 6) 46),(R u51 Z2823 51)⟩,⟨⟨Z856,Z3910,Z856,Z856⟩,Z1491,(R u57 Z2081 57),Z3199⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3291,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u51 Z911 51),Z3936,(R u51 Z911 51),(R u51 Z911 51)⟩,Z1519,(R (R Z2220 u105 105) u123 123)⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3433,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨(R u6 Z1074 6),Z4017,(R u6 Z1074 6),(R u6 Z1074 6)⟩,Z1615,Z2414⟩,⟨⟨Z561,Z3619,Z561,Z561⟩,⟨(R u57 Z1226 57),(R Z4099 u60 60),(R u57 Z1226 57),(R u57 Z1226 57)⟩,(R Z1821 u44 44),(R (R Z2752 u113 113) u125 125)⟩,⟨⟨(R u71 Z726 71),Z3823,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1410,(R u7 Z1976 7),(R Z2882 u52 52)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3307,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R Z975 u52 52),Z3954,(R Z975 u52 52),(R Z975 u52 52)⟩,Z1539,Z2276⟩,⟨⟨(R u42 Z431 42),Z3491,(R u42 Z431 42),(R u42 Z431 42)⟩,⟨(R u7 Z1116 7),Z4036,(R u7 Z1116 7),(R u7 Z1116 7)⟩,Z1636,(R u46 Z2450 46)⟩,⟨⟨Z596,Z3663,Z596,Z596⟩,⟨(R Z1291 u58 58),Z4130,(R Z1291 u58 58),(R Z1291 u58 58)⟩,Z1849,(R u50 Z2770 50)⟩,⟨⟨Z769,Z3873,Z769,Z769⟩,Z1431,Z2017,Z2906⟩⟩,⟨⟨⟨(R u6 Z259 6),Z3325,(R u6 Z259 6),(R u6 Z259 6)⟩,⟨Z1001,Z3976,Z1001,Z1001⟩,Z1563,(R u46 (R u42 Z2336 42) 46)⟩,⟨⟨Z486,Z3524,Z486,Z486⟩,⟨(R u71 Z1152 71),Z4058,(R u71 Z1152 71),(R u71 Z1152 71)⟩,(R u42 Z1695 42),(R (R (R u50 (R Z2565 u49 49) 50) u52 52) u58 58)⟩,⟨⟨Z633,Z3721,Z633,Z633⟩,⟨(R Z1344 u59 59),Z4161,(R Z1344 u59 59),(R Z1344 u59 59)⟩,Z1890,(R u51 Z2807 51)⟩,⟨⟨(R u1 Z804 1),Z3898,(R u1 Z804 1),(R u1 Z804 1)⟩,(R Z1478 u125 125),Z2051,(R u122 Z3093 122)⟩⟩,⟨⟨⟨(R u71 Z303 71),Z3376,(R u71 Z303 71),(R u71 Z303 71)⟩,⟨Z1039,Z3996,Z1039,Z1039⟩,Z1583,Z2389⟩,⟨⟨Z521,Z3578,Z521,Z521⟩,⟨Z1190,Z4077,Z1190,Z1190⟩,(R u51 Z1752 51),(R (R Z2697 u114 114) u115 115)⟩,⟨⟨Z686,Z3780,Z686,Z686⟩,Z1380,(R u46 (R u6 Z1925 6) 46),Z2836⟩,⟨⟨Z866,Z3914,Z866,Z866⟩,Z1496,(R u42 Z2126 42),Z3231⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z3237 u59 59) u61 61),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R Z894 u114 114),Z3921,(R Z894 u114 114),(R Z894 u114 114)⟩,Z1506,Z2188⟩,⟨⟨(R u71 Z312 71),Z3385,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨(R Z1051 u69 69),Z4005,(R Z1051 u69 69),(R Z1051 u69 69)⟩,Z1589,Z2396⟩,⟨⟨Z529,Z3591,Z529,Z529⟩,⟨Z1198,Z4085,Z1198,Z1198⟩,Z1768,(R (R Z2722 u49 49) u61 61)⟩,⟨⟨(R u7 Z697 7),Z3787,(R u7 Z697 7),(R u7 Z697 7)⟩,Z1389,(R u70 Z1947 70),(R Z2853 u115 115)⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3296,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z926,Z3943,Z926,Z926⟩,Z1526,Z2256⟩,⟨⟨(R u1 Z382 1),Z3441,(R u1 Z382 1),(R u1 Z382 1)⟩,⟨(R u70 Z1091 70),Z4023,(R u70 Z1091 70),(R u70 Z1091 70)⟩,Z1622,Z2420⟩,⟨⟨Z574,Z3629,Z574,Z574⟩,⟨(R u57 Z1235 57),Z4105,(R u57 Z1235 57),(R u57 Z1235 57)⟩,Z1830,Z2757⟩,⟨⟨Z735,Z3830,Z735,Z735⟩,Z1416,(R u71 Z1993 71),Z2890⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3314,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z983,Z3961,Z983,Z983⟩,Z1545,(R Z2302 u61 61)⟩,⟨⟨Z450,Z3503,Z450,Z450⟩,⟨(R u7 Z1126 7),Z4044,(R u7 Z1126 7),(R u7 Z1126 7)⟩,(R u1 Z1644 1),Z2479⟩,⟨⟨Z609,Z3691,Z609,Z609⟩,⟨(R u122 Z1315 122),(R Z4137 u60 60),(R u122 Z1315 122),(R u122 Z1315 122)⟩,Z1864,Z2783⟩,⟨⟨Z778,Z3879,Z778,Z778⟩,Z1445,Z2033,Z2911⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3335,(R u70 Z272 70),(R u70 Z272 70)⟩,⟨Z1009,Z3981,Z1009,Z1009⟩,Z1569,(R u46 (R u42 Z2342 42) 46)⟩,⟨⟨Z496,Z3555,Z496,Z496⟩,⟨Z1163,Z4063,Z1163,Z1163⟩,(R u50 (R u42 Z1707 42) 50),(R (R u51 (R Z2617 u49 49) 51) u52 52)⟩,⟨⟨(R u46 (R u6 Z648 6) 46),Z3750,(R u46 (R u6 Z648 6) 46),(R u46 (R u6 Z648 6) 46)⟩,⟨Z1354,(R Z4166 u60 60),Z1354,Z1354⟩,(R Z1902 u69 69),Z2814⟩,⟨⟨(R u65 Z824 65),Z3903,(R u65 Z824 65),(R u65 Z824 65)⟩,Z1483,(R u57 (R u42 Z2067 42) 57),Z3098⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3257,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z898,Z3929,Z898,Z898⟩,Z1511,(R (R Z2195 u44 44) u59 59)⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3403,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨(R u6 Z1060 6),(R Z4010 u60 60),(R u6 Z1060 6),(R u6 Z1060 6)⟩,Z1608,Z2404⟩,⟨⟨(R Z550 u44 44),Z3602,(R Z550 u44 44),(R Z550 u44 44)⟩,⟨Z1207,Z4089,Z1207,Z1207⟩,Z1783,Z2729⟩,⟨⟨(R u7 Z704 7),Z3801,(R u7 Z704 7),(R u7 Z704 7)⟩,Z1403,(R u7 Z1962 7),(R Z2858 u115 115)⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3300,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨(R Z949 u115 115),Z3947,(R Z949 u115 115),(R Z949 u115 115)⟩,Z1532,Z2266⟩,⟨⟨(R u65 Z399 65),Z3469,(R u65 Z399 65),(R u65 Z399 65)⟩,⟨(R u70 Z1099 70),(R Z4029 u60 60),(R u70 Z1099 70),(R u70 Z1099 70)⟩,Z1627,Z2425⟩,⟨⟨Z578,Z3652,Z578,Z578⟩,⟨Z1272,Z4111,Z1272,Z1272⟩,Z1837,Z2761⟩,⟨⟨Z749,Z3839,Z749,Z749⟩,Z1420,(R u71 Z2000 71),Z2897⟩⟩,⟨⟨⟨Z163,Z3318,Z163,Z163⟩,⟨Z992,Z3969,Z992,Z992⟩,Z1550,(R (R (R Z2325 u105 105) u110 110) u125 125)⟩,⟨⟨(R Z473 u106 106),Z3510,(R Z473 u106 106),(R Z473 u106 106)⟩,⟨Z1132,Z4048,Z1132,Z1132⟩,(R u1 Z1655 1),(R Z2484 u110 110)⟩,⟨⟨Z616,Z3710,Z616,Z616⟩,⟨Z1327,Z4143,Z1327,Z1327⟩,(R Z1876 u5 5),Z2794⟩,⟨⟨Z787,Z3883,Z787,Z787⟩,(R Z1453 u61 61),Z2039,(R u122 (R u121 Z2976 121) 122)⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3351,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨(R Z1025 u5 5),Z3985,(R Z1025 u5 5),(R Z1025 u5 5)⟩,Z1573,(R u46 (R u42 Z2348 42) 46)⟩,⟨⟨Z504,Z3568,Z504,Z504⟩,⟨Z1176,Z4068,Z1176,Z1176⟩,(R (R Z1743 u106 106) u114 114),Z2690⟩,⟨⟨(R u70 Z661 70),Z3759,(R u70 Z661 70),(R u70 Z661 70)⟩,(R (R Z1372 u89 89) u123 123),(R u46 (R u6 Z1914 6) 46),(R u51 Z2819 51)⟩,⟨⟨Z847,Z3907,Z847,Z847⟩,Z1487,(R u57 Z2076 57),(R (R (R Z3180 u58 58) u61 61) u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z3261 u125 125),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u51 Z905 51),(R Z3933 u60 60),(R u51 Z905 51),(R u51 Z905 51)⟩,Z1516,Z2214⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3425,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨(R u6 Z1069 6),Z4014,(R u6 Z1069 6),(R u6 Z1069 6)⟩,(R Z1612 u64 64),Z2411⟩,⟨⟨Z554,Z3615,Z554,Z554⟩,⟨(R u57 Z1220 57),Z4094,(R u57 Z1220 57),(R u57 Z1220 57)⟩,Z1800,(R (R Z2748 u113 113) u125 125)⟩,⟨⟨(R u71 Z720 71),Z3809,(R u71 Z720 71),(R u71 Z720 71)⟩,Z1407,(R u7 Z1971 7),Z2875⟩⟩,⟨⟨⟨Z88,Z3304,Z88,Z88⟩,⟨Z953,Z3951,Z953,Z953⟩,Z1536,(R Z2270 u106 106)⟩,⟨⟨Z424,Z3486,Z424,Z424⟩,⟨Z1105,Z4033,Z1105,Z1105⟩,Z1633,Z2435⟩,⟨⟨Z586,Z3658,Z586,Z586⟩,⟨Z1280,Z4127,Z1280,Z1280⟩,Z1846,(R u50 Z2766 50)⟩,⟨⟨Z760,Z3861,Z760,Z760⟩,Z1428,Z2005,Z2902⟩⟩,⟨⟨⟨Z189,Z3322,Z189,Z189⟩,⟨Z998,(R Z3973 u60 60),Z998,Z998⟩,Z1558,(R u46 Z2332 46)⟩,⟨⟨Z480,Z3519,Z480,Z480⟩,⟨(R u71 Z1146 71),Z4053,(R u71 Z1146 71),(R u71 Z1146 71)⟩,(R u65 Z1679 65),(R u50 Z2560 50)⟩,⟨⟨Z625,Z3716,Z625,Z625⟩,⟨Z1334,Z4158,Z1334,Z1334⟩,Z1884,(R Z2804 u114 114)⟩,⟨⟨(R u1 Z795 1),Z3895,(R u1 Z795 1),(R u1 Z795 1)⟩,Z1468,Z2045,(R u122 Z3090 122)⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z3372,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨Z1034,Z3991,Z1034,Z1034⟩,Z1579,Z2385⟩,⟨⟨Z513,Z3574,Z513,Z513⟩,⟨Z1186,(R Z4074 u60 60),Z1186,Z1186⟩,Z1748,(R (R Z2694 u114 114) u115 115)⟩,⟨⟨(R u70 Z673 70),Z3775,(R u70 Z673 70),(R u70 Z673 70)⟩,Z1376,(R u6 Z1921 6),(R u51 Z2824 51)⟩,⟨⟨(R u50 Z858 50),Z3911,(R u50 Z858 50),(R u50 Z858 50)⟩,Z1492,(R u57 Z2083 57),(R u122 Z3202 122)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3292,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u51 Z913 51),Z3937,(R u51 Z913 51),(R u51 Z913 51)⟩,Z1520,(R Z2221 u123 123)⟩,⟨⟨Z368,Z3434,Z368,Z368⟩,⟨(R u6 Z1076 6),Z4018,(R u6 Z1076 6),(R u6 Z1076 6)⟩,Z1616,Z2415⟩,⟨⟨Z562,Z3620,Z562,Z562⟩,⟨(R u57 Z1229 57),Z4100,(R u57 Z1229 57),(R u57 Z1229 57)⟩,(R (R Z1823 u44 44) u52 52),Z2753⟩,⟨⟨(R u71 Z727 71),Z3826,(R u71 Z727 71),(R u71 Z727 71)⟩,Z1411,(R u7 Z1977 7),(R Z2883 u64 64)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3308,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R Z976 u52 52),Z3955,(R Z976 u52 52),(R Z976 u52 52)⟩,Z1540,(R u46 Z2278 46)⟩,⟨⟨Z433,Z3495,Z433,Z433⟩,⟨(R u7 Z1118 7),Z4038,(R u7 Z1118 7),(R u7 Z1118 7)⟩,Z1637,(R (R Z2460 u44 44) u64 64)⟩,⟨⟨Z599,Z3665,Z599,Z599⟩,⟨(R Z1292 u58 58),Z4131,(R Z1292 u58 58),(R Z1292 u58 58)⟩,Z1850,(R u50 Z2771 50)⟩,⟨⟨Z771,Z3874,Z771,Z771⟩,Z1433,Z2019,Z2907⟩⟩,⟨⟨⟨(R u6 Z261 6),Z3327,(R u6 Z261 6),(R u6 Z261 6)⟩,⟨Z1002,Z3977,Z1002,Z1002⟩,Z1564,(R u46 Z2337 46)⟩,⟨⟨Z487,Z3540,Z487,Z487⟩,⟨(R u71 Z1153 71),Z4059,(R u71 Z1153 71),(R u71 Z1153 71)⟩,(R u50 Z1696 50),(R (R u50 (R Z2566 u49 49) 50) u58 58)⟩,⟨⟨(R u6 Z635 6),Z3722,(R u6 Z635 6),(R u6 Z635 6)⟩,⟨(R Z1345 u59 59),(R Z4162 u60 60),(R Z1345 u59 59),(R Z1345 u59 59)⟩,Z1892,Z2808⟩,⟨⟨(R u1 Z806 1),Z3899,(R u1 Z806 1),(R u1 Z806 1)⟩,(R (R Z1479 u89 89) u125 125),Z2054,(R u122 Z3094 122)⟩⟩,⟨⟨⟨(R u71 Z308 71),Z3378,(R u71 Z308 71),(R u71 Z308 71)⟩,⟨Z1041,Z3997,Z1041,Z1041⟩,Z1584,Z2390⟩,⟨⟨Z522,Z3579,Z522,Z522⟩,⟨Z1191,Z4078,Z1191,Z1191⟩,(R u51 Z1754 51),Z2700⟩,⟨⟨(R u7 Z688 7),Z3782,(R u7 Z688 7),(R u7 Z688 7)⟩,Z1381,(R u70 Z1935 70),Z2840⟩,⟨⟨Z872,Z3915,Z872,Z872⟩,Z1497,(R u46 (R u42 Z2135 42) 46),(R (R (R Z3232 u59 59) u61 61) u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3245,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R Z895 u114 114),Z3922,(R Z895 u114 114),(R Z895 u114 114)⟩,Z1508,(R (R Z2191 u44 44) u59 59)⟩,⟨⟨(R u71 Z313 71),Z3386,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨(R Z1053 u69 69),Z4007,(R Z1053 u69 69),(R Z1053 u69 69)⟩,Z1592,Z2398⟩,⟨⟨Z530,Z3593,Z530,Z530⟩,⟨Z1200,Z4086,Z1200,Z1200⟩,Z1773,(R Z2724 u61 61)⟩,⟨⟨(R u7 Z700 7),Z3789,(R u7 Z700 7),(R u7 Z700 7)⟩,Z1392,(R u70 Z1950 70),(R Z2854 u115 115)⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3297,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z929,Z3944,Z929,Z929⟩,Z1528,Z2257⟩,⟨⟨(R u1 Z386 1),Z3443,(R u1 Z386 1),(R u1 Z386 1)⟩,⟨(R u70 Z1093 70),Z4024,(R u70 Z1093 70),(R u70 Z1093 70)⟩,Z1623,Z2421⟩,⟨⟨Z575,Z3644,Z575,Z575⟩,⟨Z1237,Z4108,Z1237,Z1237⟩,Z1831,(R u50 Z2758 50)⟩,⟨⟨Z739,Z3833,Z739,Z739⟩,Z1417,(R u71 Z1994 71),Z2891⟩⟩,⟨⟨⟨Z141,Z3315,Z141,Z141⟩,⟨Z984,Z3962,Z984,Z984⟩,Z1546,Z2317⟩,⟨⟨Z459,Z3505,Z459,Z459⟩,⟨(R u7 Z1127 7),(R Z4045 u60 60),(R u7 Z1127 7),(R u7 Z1127 7)⟩,(R u1 Z1647 1),Z2481⟩,⟨⟨Z610,Z3696,Z610,Z610⟩,⟨(R Z1316 u89 89),Z4138,(R Z1316 u89 89),(R Z1316 u89 89)⟩,Z1866,Z2787⟩,⟨⟨Z781,Z3880,Z781,Z781⟩,(R Z1450 u61 61),Z2034,(R u57 Z2928 57)⟩⟩,⟨⟨⟨(R u70 Z274 70),Z3337,(R u70 Z274 70),(R u70 Z274 70)⟩,⟨Z1013,Z3982,Z1013,Z1013⟩,Z1570,(R u46 Z2343 46)⟩,⟨⟨Z500,Z3563,Z500,Z500⟩,⟨Z1170,Z4064,Z1170,Z1170⟩,(R u50 (R u42 Z1710 42) 50),(R (R (R u51 (R Z2618 u49 49) 51) u52 52) u59 59)⟩,⟨⟨(R u6 Z650 6),Z3756,(R u6 Z650 6),(R u6 Z650 6)⟩,⟨Z1365,Z4167,Z1365,Z1365⟩,Z1905,Z2815⟩,⟨⟨(R u65 Z830 65),Z3904,(R u65 Z830 65),(R u65 Z830 65)⟩,Z1484,(R u57 (R u42 Z2070 42) 57),(R Z3103 u123 123)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z3258 u123 123) u125 125),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z900,Z3930,Z900,Z900⟩,Z1512,(R Z2196 u59 59)⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3410,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨(R u6 Z1063 6),Z4011,(R u6 Z1063 6),(R u6 Z1063 6)⟩,(R Z1609 u64 64),Z2406⟩,⟨⟨(R Z551 u44 44),Z3610,(R Z551 u44 44),(R Z551 u44 44)⟩,⟨Z1210,Z4090,Z1210,Z1210⟩,(R Z1795 u115 115),Z2736⟩,⟨⟨(R u7 Z706 7),Z3803,(R u7 Z706 7),(R u7 Z706 7)⟩,Z1404,(R u7 Z1965 7),Z2859⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3301,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨(R Z950 u115 115),Z3948,(R Z950 u115 115),(R Z950 u115 115)⟩,Z1533,Z2267⟩,⟨⟨(R u65 Z405 65),Z3470,(R u65 Z405 65),(R u65 Z405 65)⟩,⟨(R u70 Z1100 70),Z4030,(R u70 Z1100 70),(R u70 Z1100 70)⟩,Z1628,Z2427⟩,⟨⟨Z579,Z3653,Z579,Z579⟩,⟨Z1274,Z4112,Z1274,Z1274⟩,Z1839,Z2762⟩,⟨⟨Z751,Z3840,Z751,Z751⟩,Z1421,(R u71 Z2002 71),Z2898⟩⟩,⟨⟨⟨Z164,Z3319,Z164,Z164⟩,⟨Z994,Z3970,Z994,Z994⟩,Z1552,(R (R (R Z2327 u105 105) u110 110) u125 125)⟩,⟨⟨Z474,Z3512,Z474,Z474⟩,⟨(R u71 Z1139 71),Z4049,(R u71 Z1139 71),(R u71 Z1139 71)⟩,(R Z1661 u49 49),(R Z2485 u110 110)⟩,⟨⟨Z618,Z3712,Z618,Z618⟩,⟨Z1328,(R Z4144 u60 60),Z1328,Z1328⟩,Z1880,(R Z2800 u114 114)⟩,⟨⟨Z789,Z3884,Z789,Z789⟩,(R Z1454 u61 61),Z2040,(R u122 (R u121 Z2979 121) 122)⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3352,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨(R Z1027 u5 5),Z3986,(R Z1027 u5 5),(R Z1027 u5 5)⟩,Z1575,(R u46 Z2353 46)⟩,⟨⟨Z506,Z3569,Z506,Z506⟩,⟨Z1178,Z4069,Z1178,Z1178⟩,(R (R Z1744 u106 106) u114 114),Z2691⟩,⟨⟨(R u70 Z664 70),Z3760,(R u70 Z664 70),(R u70 Z664 70)⟩,(R Z1373 u123 123),(R u6 Z1915 6),Z2820⟩,⟨⟨(R u50 Z849 50),Z3908,(R u50 Z849 50),(R u50 Z849 50)⟩,Z1488,(R u57 Z2078 57),(R u122 Z3195 122)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z3262 u123 123),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u51 Z907 51),(R Z3934 u60 60),(R u51 Z907 51),(R u51 Z907 51)⟩,Z1517,(R (R Z2217 u105 105) u123 123)⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3427,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨(R u6 Z1071 6),Z4015,(R u6 Z1071 6),(R u6 Z1071 6)⟩,(R Z1613 u64 64),Z2412⟩,⟨⟨Z559,Z3616,Z559,Z559⟩,⟨(R u57 Z1223 57),Z4097,(R u57 Z1223 57),(R u57 Z1223 57)⟩,Z1812,(R Z2750 u125 125)⟩,⟨⟨(R u71 Z721 71),Z3810,(R u71 Z721 71),(R u71 Z721 71)⟩,Z1408,(R u7 Z1973 7),(R (R Z2880 u52 52) u64 64)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3305,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z972,Z3952,Z972,Z972⟩,Z1537,(R Z2273 u106 106)⟩,⟨⟨(R u42 Z425 42),Z3488,(R u42 Z425 42),(R u42 Z425 42)⟩,⟨Z1110,Z4034,Z1110,Z1110⟩,Z1634,(R u46 Z2437 46)⟩,⟨⟨Z590,Z3660,Z590,Z590⟩,⟨Z1283,Z4128,Z1283,Z1283⟩,Z1847,Z2767⟩,⟨⟨Z761,Z3866,Z761,Z761⟩,Z1429,Z2011,Z2903⟩⟩,⟨⟨⟨Z190,Z3323,Z190,Z190⟩,⟨Z999,(R Z3974 u60 60),Z999,Z999⟩,Z1561,(R u46 (R u42 Z2334 42) 46)⟩,⟨⟨Z481,Z3521,Z481,Z481⟩,⟨(R u71 Z1148 71),Z4054,(R u71 Z1148 71),(R u71 Z1148 71)⟩,(R (R Z1687 u105 105) u113 113),(R (R (R u50 (R Z2562 u49 49) 50) u52 52) u58 58)⟩,⟨⟨(R Z627 u69 69),Z3718,(R Z627 u69 69),(R Z627 u69 69)⟩,⟨Z1336,(R Z4159 u60 60),Z1336,Z1336⟩,Z1886,(R Z2805 u114 114)⟩,⟨⟨(R u1 Z798 1),Z3896,(R u1 Z798 1),(R u1 Z798 1)⟩,(R (R Z1476 u89 89) u125 125),Z2048,(R u122 Z3091 122)⟩⟩,⟨⟨⟨(R u71 Z301 71),Z3373,(R u71 Z301 71),(R u71 Z301 71)⟩,⟨Z1035,Z3992,Z1035,Z1035⟩,Z1581,Z2387⟩,⟨⟨Z516,Z3575,Z516,Z516⟩,⟨Z1187,Z4075,Z1187,Z1187⟩,(R u51 Z1749 51),(R (R Z2695 u114 114) u115 115)⟩,⟨⟨(R u70 Z676 70),Z3776,(R u70 Z676 70),(R u70 Z676 70)⟩,Z1377,(R u46 (R u6 Z1923 6) 46),Z2834⟩,⟨⟨(R u50 Z860 50),Z3912,(R u50 Z860 50),(R u50 Z860 50)⟩,Z1493,(R u46 (R u42 Z2122 42) 46),(R (R Z3208 u110 110) u125 125)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3293,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u51 Z916 51),Z3938,(R u51 Z916 51),(R u51 Z916 51)⟩,Z1522,(R (R Z2222 u105 105) u123 123)⟩,⟨⟨(R u1 Z370 1),Z3436,(R u1 Z370 1),(R u1 Z370 1)⟩,⟨(R u6 Z1077 6),Z4019,(R u6 Z1077 6),(R u6 Z1077 6)⟩,Z1619,Z2416⟩,⟨⟨Z563,Z3621,Z563,Z563⟩,⟨(R u57 Z1231 57),Z4101,(R u57 Z1231 57),(R u57 Z1231 57)⟩,(R (R Z1824 u44 44) u52 52),(R u50 Z2754 50)⟩,⟨⟨(R u71 Z729 71),Z3827,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1412,(R u7 Z1978 7),(R (R Z2884 u52 52) u64 64)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3309,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R Z977 u52 52),Z3956,(R Z977 u52 52),(R Z977 u52 52)⟩,Z1541,(R u46 Z2280 46)⟩,⟨⟨(R u42 Z437 42),Z3496,(R u42 Z437 42),(R u42 Z437 42)⟩,⟨(R u7 Z1120 7),Z4039,(R u7 Z1120 7),(R u7 Z1120 7)⟩,Z1638,Z2469⟩,⟨⟨(R Z601 u5 5),Z3668,(R Z601 u5 5),(R Z601 u5 5)⟩,⟨(R Z1293 u58 58),Z4132,(R Z1293 u58 58),(R Z1293 u58 58)⟩,Z1851,Z2777⟩,⟨⟨Z772,Z3875,Z772,Z772⟩,Z1434,Z2023,Z2908⟩⟩,⟨⟨⟨(R u6 Z263 6),Z3328,(R u6 Z263 6),(R u6 Z263 6)⟩,⟨Z1003,Z3978,Z1003,Z1003⟩,Z1565,(R u46 Z2339 46)⟩,⟨⟨Z490,Z3545,Z490,Z490⟩,⟨(R u71 Z1155 71),(R Z4060 u60 60),(R u71 Z1155 71),(R u71 Z1155 71)⟩,(R u50 (R u42 Z1701 42) 50),(R (R (R u50 Z2567 50) u52 52) u58 58)⟩,⟨⟨(R u6 Z641 6),Z3724,(R u6 Z641 6),(R u6 Z641 6)⟩,⟨(R Z1346 u59 59),Z4163,(R Z1346 u59 59),(R Z1346 u59 59)⟩,Z1895,(R u51 Z2811 51)⟩,⟨⟨(R u1 Z809 1),Z3900,(R u1 Z809 1),(R u1 Z809 1)⟩,(R (R Z1480 u89 89) u125 125),Z2059,Z3095⟩⟩,⟨⟨⟨(R u71 Z309 71),Z3380,(R u71 Z309 71),(R u71 Z309 71)⟩,⟨Z1043,Z3998,Z1043,Z1043⟩,Z1585,Z2392⟩,⟨⟨Z526,Z3585,Z526,Z526⟩,⟨Z1193,Z4080,Z1193,Z1193⟩,(R u51 Z1758 51),Z2704⟩,⟨⟨(R u7 Z691 7),Z3783,(R u7 Z691 7),(R u7 Z691 7)⟩,Z1383,(R u70 Z1938 70),Z2841⟩,⟨⟨Z873,Z3916,Z873,Z873⟩,Z1499,(R (R (R u42 Z2141 42) u44 44) u58 58),(R (R (R Z3233 u59 59) u61 61) u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z3246,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R Z896 u114 114),Z3923,(R Z896 u114 114),(R Z896 u114 114)⟩,Z1509,(R (R Z2193 u44 44) u59 59)⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3388,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨(R Z1055 u69 69),Z4008,(R Z1055 u69 69),(R Z1055 u69 69)⟩,Z1595,Z2399⟩,⟨⟨Z533,Z3596,Z533,Z533⟩,⟨Z1202,(R Z4087 u60 60),Z1202,Z1202⟩,Z1774,(R (R Z2725 u49 49) u61 61)⟩,⟨⟨(R u7 Z701 7),Z3791,(R u7 Z701 7),(R u7 Z701 7)⟩,(R Z1400 u60 60),(R Z1952 u110 110),(R Z2855 u115 115)⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3298,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z935,Z3945,Z935,Z935⟩,Z1529,Z2258⟩,⟨⟨Z391,Z3445,Z391,Z391⟩,⟨(R u70 Z1095 70),Z4027,(R u70 Z1095 70),(R u70 Z1095 70)⟩,Z1624,Z2422⟩,⟨⟨Z576,Z3645,Z576,Z576⟩,⟨Z1269,Z4109,Z1269,Z1269⟩,Z1832,(R u50 Z2759 50)⟩,⟨⟨Z745,Z3835,Z745,Z745⟩,Z1418,(R u71 Z1997 71),Z2892⟩⟩,⟨⟨⟨Z161,Z3316,Z161,Z161⟩,⟨Z986,Z3963,Z986,Z986⟩,Z1547,(R (R (R Z2323 u105 105) u110 110) u125 125)⟩,⟨⟨(R Z469 u106 106),Z3508,(R Z469 u106 106),(R Z469 u106 106)⟩,⟨(R u7 Z1129 7),Z4046,(R u7 Z1129 7),(R u7 Z1129 7)⟩,(R u1 Z1649 1),(R Z2482 u110 110)⟩,⟨⟨Z612,Z3707,Z612,Z612⟩,⟨Z1322,Z4139,Z1322,Z1322⟩,Z1869,Z2788⟩,⟨⟨Z784,Z3881,Z784,Z784⟩,(R Z1451 u61 61),Z2035,(R (R (R (R u57 (R Z2929 u49 49) 57) u58 58) u59 59) u61 61)⟩⟩,⟨⟨⟨(R u70 Z275 70),Z3339,(R u70 Z275 70),(R u70 Z275 70)⟩,⟨Z1019,Z3983,Z1019,Z1019⟩,Z1571,(R u46 Z2345 46)⟩,⟨⟨Z501,Z3564,Z501,Z501⟩,⟨Z1172,Z4065,Z1172,Z1172⟩,Z1720,(R (R (R u51 Z2619 51) u52 52) u59 59)⟩,⟨⟨(R u46 (R u6 Z651 6) 46),Z3757,(R u46 (R u6 Z651 6) 46),(R u46 (R u6 Z651 6) 46)⟩,(R (R Z1370 u89 89) u123 123),(R u6 Z1909 6),(R u51 Z2817 51)⟩,⟨⟨(R (R Z840 u89 89) u113 113),Z3905,(R (R Z840 u89 89) u113 113),(R (R Z840 u89 89) u113 113)⟩,Z1485,(R u57 (R u42 Z2072 42) 57),Z3158⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z3259 u123 123) u125 125),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u51 Z902 51),Z3931,(R u51 Z902 51),(R u51 Z902 51)⟩,Z1513,Z2203⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3422,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨(R u6 Z1065 6),Z4012,(R u6 Z1065 6),(R u6 Z1065 6)⟩,(R Z1610 u64 64),Z2409⟩,⟨⟨(R Z552 u44 44),Z3613,(R Z552 u44 44),(R Z552 u44 44)⟩,⟨Z1212,Z4092,Z1212,Z1212⟩,(R Z1798 u115 115),Z2742⟩,⟨⟨(R u71 Z714 71),Z3805,(R u71 Z714 71),(R u71 Z714 71)⟩,Z1405,(R u7 Z1967 7),Z2862⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3302,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z951,Z3949,Z951,Z951⟩,Z1534,Z2268⟩,⟨⟨(R (R Z417 u89 89) u105 105),Z3472,(R (R Z417 u89 89) u105 105),(R (R Z417 u89 89) u105 105)⟩,⟨(R u70 Z1102 70),Z4031,(R u70 Z1102 70),(R u70 Z1102 70)⟩,Z1629,Z2430⟩,⟨⟨Z580,Z3654,Z580,Z580⟩,⟨Z1275,Z4123,Z1275,Z1275⟩,Z1841,(R u50 Z2764 50)⟩,⟨⟨Z755,Z3841,Z755,Z755⟩,Z1422,(R u71 Z2003 71),Z2899⟩⟩,⟨⟨⟨Z187,Z3320,Z187,Z187⟩,⟨Z995,Z3971,Z995,Z995⟩,Z1553,(R (R Z2328 u105 105) u125 125)⟩,⟨⟨Z477,Z3515,Z477,Z477⟩,⟨(R u71 Z1142 71),Z4050,(R u71 Z1142 71),(R u71 Z1142 71)⟩,(R u65 Z1670 65),Z2486⟩,⟨⟨Z619,Z3713,Z619,Z619⟩,⟨Z1330,Z4145,Z1330,Z1330⟩,Z1881,(R Z2801 u114 114)⟩,⟨⟨Z790,Z3885,Z790,Z790⟩,Z1457,Z2042,(R u122 (R (R Z2998 u106 106) u114 114) 122)⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3353,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨(R Z1028 u5 5),Z3987,(R Z1028 u5 5),(R Z1028 u5 5)⟩,Z1576,Z2382⟩,⟨⟨Z507,Z3570,Z507,Z507⟩,⟨Z1181,Z4072,Z1181,Z1181⟩,(R (R Z1745 u106 106) u114 114),Z2692⟩,⟨⟨(R u70 Z667 70),Z3762,(R u70 Z667 70),(R u70 Z667 70)⟩,(R (R Z1374 u89 89) u123 123),(R u6 Z1918 6),Z2821⟩,⟨⟨(R u50 Z854 50),Z3909,(R u50 Z854 50),(R u50 Z854 50)⟩,Z1490,(R u57 Z2080 57),(R u122 Z3197 122)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R Z3263 u123 123) u125 125),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z909,Z3935,Z909,Z909⟩,Z1518,(R (R Z2219 u105 105) u123 123)⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3432,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨(R u6 Z1073 6),Z4016,(R u6 Z1073 6),(R u6 Z1073 6)⟩,Z1614,Z2413⟩,⟨⟨Z560,Z3617,Z560,Z560⟩,⟨(R u57 Z1225 57),Z4098,(R u57 Z1225 57),(R u57 Z1225 57)⟩,(R (R Z1820 u44 44) u52 52),(R (R Z2751 u113 113) u125 125)⟩,⟨⟨(R u71 Z723 71),Z3817,(R u71 Z723 71),(R u71 Z723 71)⟩,Z1409,(R u7 Z1974 7),(R (R Z2881 u52 52) u64 64)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3306,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R Z973 u52 52),Z3953,(R Z973 u52 52),(R Z973 u52 52)⟩,Z1538,(R Z2275 u106 106)⟩,⟨⟨(R u42 Z428 42),Z3489,(R u42 Z428 42),(R u42 Z428 42)⟩,⟨(R u7 Z1113 7),Z4035,(R u7 Z1113 7),(R u7 Z1113 7)⟩,Z1635,(R u46 Z2439 46)⟩,⟨⟨Z592,Z3661,Z592,Z592⟩,⟨Z1290,(R Z4129 u60 60),Z1290,Z1290⟩,Z1848,Z2768⟩,⟨⟨Z763,Z3868,Z763,Z763⟩,Z1430,Z2016,Z2904⟩⟩,⟨⟨⟨(R u6 Z258 6),Z3324,(R u6 Z258 6),(R u6 Z258 6)⟩,⟨Z1000,Z3975,Z1000,Z1000⟩,Z1562,(R u46 (R u42 Z2335 42) 46)⟩,⟨⟨Z484,Z3522,Z484,Z484⟩,⟨(R u71 Z1150 71),Z4055,(R u71 Z1150 71),(R u71 Z1150 71)⟩,Z1693,(R (R (R u50 (R Z2563 u49 49) 50) u52 52) u58 58)⟩,⟨⟨(R Z628 u69 69),Z3719,(R Z628 u69 69),(R Z628 u69 69)⟩,⟨Z1339,Z4160,Z1339,Z1339⟩,Z1889,Z2806⟩,⟨⟨(R u1 Z800 1),Z3897,(R u1 Z800 1),(R u1 Z800 1)⟩,(R (R Z1477 u89 89) u125 125),Z2049,(R u122 Z3092 122)⟩⟩,⟨⟨⟨(R u71 Z302 71),Z3375,(R u71 Z302 71),(R u71 Z302 71)⟩,⟨Z1037,Z3995,Z1037,Z1037⟩,Z1582,Z2388⟩,⟨⟨Z519,Z3577,Z519,Z519⟩,⟨Z1189,Z4076,Z1189,Z1189⟩,Z1751,(R (R Z2696 u114 114) u115 115)⟩,⟨⟨(R Z682 u110 110),Z3778,(R Z682 u110 110),(R Z682 u110 110)⟩,Z1378,(R u6 Z1924 6),Z2835⟩,⟨⟨(R u50 Z863 50),Z3913,(R u50 Z863 50),(R u50 Z863 50)⟩,Z1494,(R u46 (R u42 Z2124 42) 46),Z3211⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3294,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z919,Z3940,Z919,Z919⟩,Z1523,Z2254⟩,⟨⟨(R u1 Z373 1),Z3437,(R u1 Z373 1),(R u1 Z373 1)⟩,⟨(R u70 Z1086 70),Z4020,(R u70 Z1086 70),(R u70 Z1086 70)⟩,Z1620,Z2418⟩,⟨⟨Z570,Z3623,Z570,Z570⟩,⟨(R u57 Z1232 57),Z4103,(R u57 Z1232 57),(R u57 Z1232 57)⟩,(R (R Z1825 u44 44) u52 52),Z2755⟩,⟨⟨(R u71 Z730 71),Z3828,(R u71 Z730 71),(R u71 Z730 71)⟩,Z1414,(R u71 Z1988 71),(R (R Z2885 u52 52) u64 64)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3310,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z981,Z3959,Z981,Z981⟩,Z1543,(R u46 Z2283 46)⟩,⟨⟨(R u42 Z440 42),Z3500,(R u42 Z440 42),(R u42 Z440 42)⟩,⟨(R u7 Z1122 7),Z4040,(R u7 Z1122 7),(R u7 Z1122 7)⟩,Z1639,Z2470⟩,⟨⟨(R Z602 u5 5),Z3670,(R Z602 u5 5),(R Z602 u5 5)⟩,⟨(R Z1294 u58 58),Z4135,(R Z1294 u58 58),(R Z1294 u58 58)⟩,Z1852,Z2781⟩,⟨⟨Z775,Z3876,Z775,Z775⟩,Z1436,Z2025,Z2909⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3331,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨Z1004,Z3979,Z1004,Z1004⟩,Z1566,(R u46 (R u42 Z2340 42) 46)⟩,⟨⟨Z493,Z3546,Z493,Z493⟩,⟨(R u71 Z1156 71),Z4061,(R u71 Z1156 71),(R u71 Z1156 71)⟩,(R u42 Z1704 42),(R (R (R u51 (R Z2615 u49 49) 51) u52 52) u59 59)⟩,⟨⟨(R u46 (R u6 Z642 6) 46),Z3739,(R u46 (R u6 Z642 6) 46),(R u46 (R u6 Z642 6) 46)⟩,⟨(R Z1347 u59 59),Z4164,(R Z1347 u59 59),(R Z1347 u59 59)⟩,(R Z1900 u69 69),(R u51 Z2812 51)⟩,⟨⟨(R Z814 u49 49),Z3901,(R Z814 u49 49),(R Z814 u49 49)⟩,Z1481,Z2060,Z3096⟩⟩,⟨⟨⟨(R u71 Z310 71),Z3382,(R u71 Z310 71),(R u71 Z310 71)⟩,⟨Z1045,Z3999,Z1045,Z1045⟩,Z1586,Z2394⟩,⟨⟨Z527,Z3586,Z527,Z527⟩,⟨Z1194,Z4081,Z1194,Z1194⟩,(R u51 Z1760 51),Z2710⟩,⟨⟨(R u7 Z694 7),Z3784,(R u7 Z694 7),(R u7 Z694 7)⟩,Z1386,(R u70 Z1941 70),Z2846⟩,⟨⟨Z882,Z3919,Z882,Z882⟩,Z1500,Z2170,(R (R (R Z3234 u59 59) u61 61) u64 64)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2460740 ok2460740)
