import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1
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
private def s1846902 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 3211529) (lf 286739) (lf 286739)) (node (lf 99517413499043) (lf 139650862661696) (lf 99517413499043) (lf 99517413499043)) (lf 69823216672815) (lf 1826911)) (node (node (lf 1695919) (lf 3211615) (lf 1695919) (lf 1695919)) (lf 102815948431523) (lf 97926681079912863791333380) (lf 130307766132933)) (node (node (lf 7896026205551489900678) (lf 14630838362) (lf 7896026205551489900678) (lf 7896026205551489900678)) (lf 132504104607917) (lf 120410416439491) (lf 132507057823917)) (node (node (lf 2214846487) (lf 100066832859176) (lf 2214846487) (lf 2214846487)) (lf 136901614280857) (lf 5704810516) (lf 2040023))) (node (node (node (lf 172037) (lf 3178773) (lf 172037) (lf 172037)) (node (lf 56628003282983) (lf 131955623329876) (lf 56628003282983) (lf 56628003282983)) (lf 140200551866527) (lf 123710025195735)) (node (node (lf 10403094675) (lf 1089543) (lf 10403094675) (lf 10403094675)) (lf 4094009381) (lf 1630279) (lf 132506789388457)) (node (node (lf 119307280507017) (lf 10201735192) (lf 119307280507017) (lf 119307280507017)) (lf 101716973625493) (lf 14027432133) (lf 61030076833871)) (node (node (lf 14966841503) (lf 117659824472116) (lf 14966841503) (lf 14966841503)) (lf 103916399583387) (lf 14564384919) (lf 1040491))) (node (node (node (lf 1122313) (lf 3162407) (lf 1122313) (lf 1122313)) (node (lf 26940786663461) (lf 128657491050586) (lf 26940786663461) (lf 26940786663461)) (lf 106115691323553) (lf 9371954918370892693662)) (node (node (lf 99516071190675) (lf 14362001413) (lf 99516071190675) (lf 99516071190675)) (lf 4228259887) (lf 1646665) (lf 131407546245323)) (node (node (lf 32437539397651) (lf 14630469649) (lf 32437539397651) (lf 32437539397651)) (lf 855785096552431766) (lf 14966972615) (lf 1080995317913600174)) (node (node (lf 123708011454623) (lf 123157516910646) (lf 123708011454623) (lf 123708011454623)) (lf 68723839311925) (lf 136904298930377) (lf 17249067231))) (node (node (node (lf 1417349) (lf 3227973) (lf 1417349) (lf 1417349)) (node (lf 128104984289445) (lf 15704342630) (lf 128104984289445) (lf 128104984289445)) (lf 40686628405315) (lf 141302345490593)) (node (node (lf 47830433718291) (lf 17046741118) (lf 47830433718291) (lf 47830433718291)) (lf 1450033) (lf 128107668971721) (lf 68726792478797)) (node (node (lf 981886983952629915) (lf 17046839422) (lf 981886983952629915) (lf 981886983952629915)) (lf 66524279119897) (lf 123709085573321) (lf 132507191877809)) (node (node (lf 1351717) (lf 128655343566906) (lf 1351717) (lf 1351717)) (lf 864795044787683500) (lf 122060489179290) (lf 141303956119745)))) (node (node (node (node (lf 1204357) (lf 3178765) (lf 1204357) (lf 1204357)) (node (lf 125905692598437) (lf 125357748158536) (lf 125905692598437) (lf 125905692598437)) (lf 106115691405487) (lf 69825498701911)) (node (node (lf 270353) (lf 3178861) (lf 270353) (lf 270353)) (lf 129204361715875) (lf 117111747289283) (lf 129757943210180)) (node (node (lf 18143619768329) (lf 835591) (lf 18143619768329) (lf 18143619768329)) (lf 8855301943827497320592) (lf 981897982156300482) (lf 1067481769849749676)) (node (node (lf 4228112407) (lf 119858042454056) (lf 4228112407) (lf 4228112407)) (lf 136901614182553) (lf 118761551593620) (lf 1761463))) (node (node (node (lf 1220741) (lf 3162395) (lf 1220741) (lf 1220741)) (node (lf 56628540203047) (lf 119861129461846) (lf 56628540203047) (lf 56628540203047)) (lf 9371810785588483047582) (lf 140202833862871)) (node (node (lf 29138736029715) (lf 1187973) (lf 29138736029715) (lf 29138736029715)) (lf 11611234469) (lf 56630687899719) (lf 136905372803273)) (node (node (lf 119307817394325) (lf 12214255633) (lf 119307817394325) (lf 119307817394325)) (lf 101167217803412) (lf 1695823) (lf 110620845065368920025317422)) (node (node (lf 53330676293663) (lf 12080431156) (lf 53330676293663) (lf 53330676293663)) (lf 855787295844155546) (lf 119311441764553) (lf 876603))) (node (node (node (lf 79791760605864921497911300) (lf 3195179) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 252227970163589156) (lf 139652607492186) (lf 252227970163589156) (lf 252227970163589156)) (lf 106115557105825) (lf 53332689952801)) (node (node (lf 117110136283283) (lf 15033475168) (lf 117110136283283) (lf 117110136283283)) (lf 7449600047) (lf 40136872591368) (lf 130857723322570)) (node (node (lf 10404369013426501156891) (lf 15301640209) (lf 10404369013426501156891) (lf 10404369013426501156891)) (lf 31339772813337) (lf 1712209) (lf 62129856946257)) (node (node (lf 123708011454617) (lf 131953610063926) (lf 123708011454617) (lf 123708011454617)) (lf 68723570810909) (lf 9150593986187843240136) (lf 17114718399))) (node (node (node (lf 1679533) (lf 3227975) (lf 1679533) (lf 1679533)) (node (lf 128105521160329) (lf 17046683750) (lf 128105521160329) (lf 128105521160329)) (lf 111063963566275) (lf 1013431976446263456)) (node (node (lf 47832446984211) (lf 10201653272) (lf 47832446984211) (lf 47832446984211)) (lf 62126769446953) (lf 8560262138234951729288) (lf 68727060930637)) (node (node (lf 6241394717) (lf 102264782405656) (lf 6241394717) (lf 6241394717)) (lf 66524279021593) (lf 132505178579145) (lf 132507057660081)) (node (node (lf 29140078338083) (lf 139650460008506) (lf 29140078338083) (lf 29140078338083)) (lf 864795044384964764) (lf 51133398294605) (lf 1157564758855778496)))) (node (node (node (node (lf 1335431) (lf 3293453) (lf 1335431) (lf 1335431)) (node (lf 8412490009117514285188) (lf 13422788680) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 106115691372703) (lf 52232909938767)) (node (node (lf 1319057) (lf 3211631) (lf 1319057) (lf 1319057)) (lf 1053937981860438178) (lf 125907840344261) (lf 1062977070777794724)) (node (node (lf 252219172996694024) (lf 16107044871) (lf 252219172996694024) (lf 252219172996694024)) (lf 33538930286629) (lf 6241787981) (lf 69826572574827)) (node (node (lf 10805829783) (lf 136350717116456) (lf 10805829783) (lf 10805829783)) (lf 9150418326558640242840) (lf 118761551593620) (lf 16712016089))) (node (node (node (lf 73735) (lf 3211553) (lf 73735) (lf 73735)) (node (lf 100616656707747) (lf 128657222615126) (lf 100616656707747) (lf 100616656707747)) (lf 292768064666533936) (lf 140202699612375)) (node (node (lf 46732801122323) (lf 12080685108) (lf 46732801122323) (lf 46732801122323)) (lf 12685025453) (lf 98530627489893313900199942) (lf 1117024664621449416)) (node (node (lf 101715631349897) (lf 12885426193) (lf 101715631349897) (lf 101715631349897)) (lf 34638307581975) (lf 6375989319) (lf 132507192090831)) (node (node (lf 53330676293657) (lf 12080611380) (lf 53330676293657) (lf 53330676293657)) (lf 35738222026805) (lf 123709622509721) (lf 8389369917))) (node (node (node (lf 7379454313395251101828) (lf 3309873) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 97318121824421) (lf 131956428636256) (lf 97318121824421) (lf 97318121824421)) (lf 7121298999747529801888) (lf 436900847076114464)) (node (node (lf 117110136348821) (lf 1089638) (lf 117110136348821) (lf 117110136348821)) (lf 16040468655) (lf 128107132035271) (lf 130857655943338)) (node (node (lf 120407060603027) (lf 15704342545) (lf 120407060603027) (lf 120407060603027)) (lf 66524816023607) (lf 53331750395977) (lf 62129789829200)) (node (node (lf 8265006124671624741008) (lf 105565599039546) (lf 8265006124671624741008) (lf 8265006124671624741008)) (lf 106115557187765) (lf 1794139) (lf 141304358969585))) (node (node (node (lf 1302673) (lf 3342667) (lf 1302673) (lf 1302673)) (node (lf 8560118005452542083208) (lf 139653681234026) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 46734412128323) (lf 1153045214162190496)) (node (node (lf 118207768879251) (lf 12482723847) (lf 118207768879251) (lf 118207768879251)) (lf 97318524526761) (lf 12175328513094859710530) (lf 110016382146554406048989228)) (node (node (lf 10805813403) (lf 125354526933016) (lf 10805813403) (lf 10805813403)) (lf 106115288719529) (lf 8855378520966094717072) (lf 141303419117745)) (node (node (lf 55528357437477) (lf 119859653066816) (lf 55528357437477) (lf 55528357437477)) (lf 69823350956091) (lf 68725987057749) (lf 3187075)))) (node (node (node (node (lf 1597603) (lf 3244303) (lf 1597603) (lf 1597603)) (node (lf 1368103) (lf 123159530176596) (lf 1368103) (lf 1368103)) (lf 105015911309487) (lf 69825364418591)) (node (node (lf 1543675923) (lf 3252619) (lf 1543675923) (lf 1543675923)) (lf 3288703019) (lf 8412634141899923931268) (lf 6912786470)) (node (node (lf 119307280507029) (lf 1106044) (lf 119307280507029) (lf 119307280507029)) (lf 30789882642452) (lf 7315628109) (lf 62129856897071)) (node (node (lf 12819095707) (lf 102266661453876) (lf 12819095707) (lf 12819095707)) (lf 4228341803) (lf 6308945942) (lf 1040509))) (node (node (node (lf 1122439) (lf 3195173) (lf 1122439) (lf 1122439)) (node (lf 819747502366670982) (lf 139652339056726) (lf 819747502366670982) (lf 819747502366670982)) (lf 106115691421873) (lf 140202699579599)) (node (node (lf 46732801187861) (lf 12885991488) (lf 46732801187861) (lf 46732801187861)) (lf 15906349229) (lf 118211393167559) (lf 1925227)) (node (node (lf 7969822186296669536392) (lf 14227767313) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 279253966913847318) (lf 14966989007) (lf 140203773485263)) (node (node (lf 106113677910173) (lf 109963377180726) (lf 106113677910173) (lf 106113677910173)) (lf 33539064504349) (lf 123709622493337) (lf 8523735135))) (node (node (node (lf 1286289) (lf 3309887) (lf 1286289) (lf 1286289)) (node (lf 101716168335497) (lf 128658162139236) (lf 101716168335497) (lf 101716168335497)) (lf 9445602264933327044768) (lf 141302345490649)) (node (node (lf 7822230220957683957892) (lf 16644087928) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 12819226791) (lf 114912455598217) (lf 62129722712109)) (node (node (lf 120409073901723) (lf 16644186232) (lf 120409073901723) (lf 120409073901723)) (lf 35737953542185) (lf 101553901283135817486237712) (lf 132507192107241)) (node (node (lf 11208532131) (lf 119859250413626) (lf 11208532131) (lf 11208532131)) (lf 103916399665309) (lf 14899962058) (lf 141304358904001))) (node (node (node (lf 1433735) (lf 3195229) (lf 1433735) (lf 1433735)) (node (lf 58826892337187) (lf 16644014200) (lf 58826892337187) (lf 58826892337187)) (lf 55530505183301) (lf 7248584740)) (node (node (lf 100615985488019) (lf 14227767303) (lf 100615985488019) (lf 100615985488019)) (lf 132503030849705) (lf 129206509478091) (lf 132507057873069)) (node (node (lf 12684894365) (lf 136349643374616) (lf 12684894365) (lf 12684894365)) (lf 106115288703129) (lf 1744981) (lf 9445818464107209818288)) (node (node (lf 88255274378863047984037892) (lf 128655746220096) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 69823350956079) (lf 68725718556749) (lf 3260675))))) (node (node (node (node (node (lf 548883) (lf 3227913) (lf 548883) (lf 548883)) (node (lf 125905692565667) (lf 116561655005256) (lf 125905692565667) (lf 125905692565667)) (lf 96114251527134608856825886) (lf 53332690034775)) (node (node (lf 927837191354318982) (lf 3277151) (lf 927837191354318982) (lf 927837191354318982)) (lf 129204227498147) (lf 112713432342723) (lf 130307766132901)) (node (node (lf 7896026205551422750854) (lf 15033491552) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 132504104607913) (lf 129206509461699) (lf 1080994218402152652)) (node (node (lf 4228128799) (lf 102265856147496) (lf 4228128799) (lf 4228128799)) (lf 106115288604825) (lf 50583239688212) (lf 2039991))) (node (node (node (lf 303109) (lf 3195157) (lf 303109) (lf 303109)) (node (lf 56628540153895) (lf 136353669906516) (lf 56628540153895) (lf 56628540153895)) (lf 140200551833775) (lf 123710025195727)) (node (node (lf 10403111059) (lf 1106053) (lf 10403111059) (lf 10403111059)) (lf 7315234853) (lf 47833655337027) (lf 136904835899593)) (node (node (lf 119309428007063) (lf 11275477032) (lf 119309428007063) (lf 119309428007063)) (lf 103915996881045) (lf 15906513101) (lf 61030076833839)) (node (node (lf 8191210140627843104918) (lf 119858847760436) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 105015911211163) (lf 14430036119) (lf 1040475))) (node (node (node (lf 40134926082057) (lf 3211559) (lf 40134926082057) (lf 40134926082057)) (node (lf 22542605918217) (lf 131956025983066) (lf 22542605918217) (lf 22542605918217)) (lf 141300197744817) (lf 1843297)) (node (node (lf 117108257235091) (lf 14362386518) (lf 117108257235091) (lf 117108257235091)) (lf 7449485359) (lf 44535120453701) (lf 131407546245291)) (node (node (lf 50029725442067) (lf 14630920282) (lf 50029725442067) (lf 50029725442067)) (lf 1515577) (lf 16040714439) (lf 1144046262788145326)) (node (node (lf 106113677893785) (lf 125356540198966) (lf 106113677893785) (lf 106113677893785)) (lf 68723839311917) (lf 123709622395033) (lf 17249067199))) (node (node (node (lf 1679493) (lf 3342661) (lf 1679493) (lf 1679493)) (node (lf 128105521160357) (lf 16107044966) (lf 128105521160357) (lf 128105521160357)) (lf 13356277955) (lf 123709622460577)) (node (node (lf 30238650343447) (lf 1187847) (lf 30238650343447) (lf 30238650343447)) (lf 35737416622121) (lf 8560262142083443769540) (lf 68727060930661)) (node (node (lf 1286173) (lf 92369177608216) (lf 1286173) (lf 1286173)) (lf 35737953443865) (lf 132505178595529) (lf 141303419347177)) (node (node (lf 24741763391523) (lf 131953878499386) (lf 24741763391523) (lf 24741763391523)) (lf 864795044787683484) (lf 53332555817045) (lf 141303419248833)))) (node (node (node (node (lf 1335429) (lf 3195149) (lf 1335429) (lf 1335429)) (node (lf 125906229469349) (lf 13422608456) (lf 125906229469349) (lf 125906229469349)) (lf 106115691405471) (lf 53332690001951)) (node (node (lf 401425) (lf 3309933) (lf 401425) (lf 401425)) (lf 129205167055019) (lf 125907840311491) (lf 129757943210148)) (node (node (lf 18143619751945) (lf 1106022) (lf 18143619751945) (lf 18143619751945)) (lf 8855301943827497287824) (lf 1053955576194228418) (lf 1080994217999302828)) (node (node (lf 6375596055) (lf 11275124776) (lf 6375596055) (lf 6375596055)) (lf 7084382990303170461848) (lf 14497259668) (lf 139654621479094))) (node (node (node (lf 1351813) (lf 3195163) (lf 1351813) (lf 1351813)) (node (lf 88858040197222780681601030) (lf 123159664394326) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 9371806279240076607646) (lf 140202833862863)) (node (node (lf 46730922074131) (lf 10201636888) (lf 46730922074131) (lf 46730922074131)) (lf 12684992683) (lf 47834057990211) (lf 136905372803241)) (node (node (lf 101715094446217) (lf 12215001142) (lf 101715094446217) (lf 101715094446217)) (lf 103366241058964) (lf 5436465223) (lf 110621361578709332567638062)) (node (node (lf 35736342732825) (lf 128654940913716) (lf 35736342732825) (lf 35736342732825)) (lf 103366643761306) (lf 136903762043093) (lf 745531))) (node (node (node (lf 110512261243017) (lf 3309867) (lf 110512261243017) (lf 110512261243017)) (node (lf 252224121671548936) (lf 125359358771296) (lf 252224121671548936) (lf 252224121671548936)) (lf 141300197728433) (lf 53332555735073)) (node (node (lf 99516339658901) (lf 15301640197) (lf 99516339658901) (lf 99516339658901)) (lf 11879702699) (lf 43985364631560) (lf 130857723322538)) (node (node (lf 102815008792731) (lf 15302008932) (lf 102815008792731) (lf 102815008792731)) (lf 66524279136309) (lf 53331750412361) (lf 62129856946225)) (node (node (lf 7084274890716363292816) (lf 136351656640566) (lf 7084274890716363292816) (lf 7084274890716363292816)) (lf 95507501207548606221221916) (lf 9150593986187843240088) (lf 17114587327))) (node (node (node (lf 918828892453732484) (lf 3342663) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 6789194545579406164104) (lf 131957099724906) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 1613893) (lf 1153045214564909216)) (node (node (lf 47832447049751) (lf 11275395112) (lf 47832447049751) (lf 47832447049751)) (lf 91880723694654925561987088) (lf 8560262142083443769480) (lf 68727060930605)) (node (node (lf 4093878293) (lf 105563317338136) (lf 4093878293) (lf 4093878293)) (lf 106115288719541) (lf 132506252353741) (lf 141303419314385)) (node (node (lf 55528357404707) (lf 109964048269376) (lf 55528357404707) (lf 55528357404707)) (lf 1564735) (lf 68725718605909) (lf 1157564758318907584)))) (node (node (node (node (lf 1597575) (lf 3326221) (lf 1597575) (lf 1597575)) (node (lf 8412526037914533249156) (lf 139651399532616) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 140200686117047) (lf 69825364451415)) (node (node (lf 1450129) (lf 3285391) (lf 1450129) (lf 1450129)) (lf 1053944579064430763) (lf 125908377215173) (lf 61029808136231)) (node (node (lf 252219172996677640) (lf 16107233392) (lf 252219172996677640) (lf 252219172996677640)) (lf 33538661720085) (lf 7315529805) (lf 62129856929871)) (node (node (lf 12819112095) (lf 11275305000) (lf 12819112095) (lf 12819112095)) (lf 9150449853405433495704) (lf 1761367) (lf 16712016057))) (node (node (node (lf 188423) (lf 3244321) (lf 188423) (lf 188423)) (node (lf 100617059377319) (lf 131955757547606) (lf 100617059377319) (lf 100617059377319)) (lf 292768064666533920) (lf 122610245099679)) (node (node (lf 29139004497941) (lf 12214902838) (lf 29139004497941) (lf 29139004497941)) (lf 15906250925) (lf 98531217785703672605851654) (lf 1117024664621449384)) (node (node (lf 6789122479188201341064) (lf 12886089792) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 34088619008038) (lf 7449731143) (lf 132507192090799)) (node (node (lf 87045020344130017658339344) (lf 139650057355316) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (lf 35738222026797) (lf 119311441666201) (lf 68726792364093))) (node (node (node (lf 368669) (lf 3326257) (lf 368669) (lf 368669)) (node (lf 128104447402149) (lf 15033401440) (lf 128104447402149) (lf 128104447402149)) (lf 9445602264933595545776) (lf 53332622835744)) (node (node (lf 6641530511650192507012) (lf 15704342533) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 11745452199) (lf 128107668906183) (lf 1941613)) (node (node (lf 120409073885339) (lf 15704662122) (lf 120409073885339) (lf 120409073885339)) (lf 31339772715033) (lf 62128917192781) (lf 62129789829168)) (node (node (lf 1335331) (lf 109963645616186) (lf 1335331) (lf 1335331)) (lf 106115557187757) (lf 6376104027) (lf 141304358969569))) (node (node (node (lf 1433745) (lf 3178833) (lf 1433745) (lf 1433745)) (node (lf 8560118009301034123400) (lf 136355548954736) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 55530505150531) (lf 1876069)) (node (node (lf 100615985504407) (lf 12483354682) (lf 100615985504407) (lf 100615985504407)) (lf 106114751783085) (lf 12175328519692063703115) (lf 110016824881924623630434348)) (node (node (lf 10537361557) (lf 10201382936) (lf 10537361557) (lf 10537361557)) (lf 106115288719513) (lf 8855446076609906966672) (lf 9445818464107210014928)) (node (node (lf 55528894308389) (lf 123158187999296) (lf 55528894308389) (lf 55528894308389)) (lf 35738356211759) (lf 53332555767837) (lf 3195139)))) (node (node (node (node (lf 873787397950718084) (lf 3260687) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 30239321546787) (lf 125358553464916) (lf 30239321546787) (lf 30239321546787)) (lf 105015911309471) (lf 105784551419033653416149022)) (node (node (lf 1812127763) (lf 3187075) (lf 1812127763) (lf 1812127763)) (lf 3288703013) (lf 8412670170696942895236) (lf 60480052314150)) (node (node (lf 88520954929289) (lf 17046683655) (lf 88520954929289) (lf 88520954929289)) (lf 32988905898004) (lf 14027432139) (lf 69826572574799)) (node (node (lf 14966579355) (lf 105565196386356) (lf 14966579355) (lf 14966579355)) (lf 279256166205571098) (lf 5839044630) (lf 1024107))) (node (node (node (lf 1237127) (lf 3227941) (lf 1237127) (lf 1237127)) (node (lf 819750800968704134) (lf 123159932829786) (lf 819750800968704134) (lf 819750800968704134)) (lf 106115691421857) (lf 140202699579551)) (node (node (lf 83417800140907063963435012) (lf 13422862408) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 8707709976289488486564) (lf 963880284776317062) (lf 7449976939)) (node (node (lf 7969822190145161576584) (lf 14228267092) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 105015642742935) (lf 13893198023) (lf 140203773485231)) (node (node (lf 123705863954589) (lf 116560447045686) (lf 123705863954589) (lf 123705863954589)) (lf 68723570860085) (lf 136903762026697) (lf 8523604031))) (node (node (node (lf 1417361) (lf 3350935) (lf 1417361) (lf 1417361)) (node (lf 128105521160359) (lf 131956697071716) (lf 128105521160359) (lf 128105521160359)) (lf 9445602263833815416992) (lf 123710025179297)) (node (node (lf 7822230220957885309060) (lf 1015813) (lf 7822230220957885309060) (lf 7822230220957885309060)) (lf 16040452263) (lf 128107668906181) (lf 68726792478821)) (node (node (lf 120409073868947) (lf 1015825) (lf 120409073868947) (lf 120409073868947)) (lf 35737953542169) (lf 101553901350691461298487312) (lf 141303419363561)) (node (node (lf 11476967587) (lf 123157785346106) (lf 11476967587) (lf 11476967587)) (lf 106115557138605) (lf 14899962010) (lf 141304358772929))) (node (node (node (lf 1695879) (lf 3277149) (lf 1695879) (lf 1695879)) (node (lf 10994736881380318609451) (lf 139654620758136) (lf 10994736881380318609451) (lf 10994736881380318609451)) (lf 55531042054213) (lf 6778552356)) (node (node (lf 6715326495144419672198) (lf 14228185172) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 132504104607919) (lf 120410282221763) (lf 130307900350669)) (node (node (lf 12684861589) (lf 10201563160) (lf 12684861589) (lf 12684861589)) (lf 136902151184565) (lf 51132995510293) (lf 9445818464106941382832)) (node (node (lf 95119098552483) (lf 131954281152576) (lf 95119098552483) (lf 95119098552483)) (lf 69823350956063) (lf 68725718556701) (lf 3326211))))) (node (node (node (node (node (lf 548899) (lf 3260681) (lf 548899) (lf 548899)) (node (lf 125906229436579) (lf 119860189937736) (lf 125906229436579) (lf 125906229436579)) (lf 96114251522628260181950494) (lf 69825498701915)) (node (node (lf 1187857) (lf 3318163) (lf 1187857) (lf 1187857)) (lf 129205167038635) (lf 117111478853827) (lf 128108474179749)) (node (node (lf 1253401) (lf 15301640199) (lf 1253401) (lf 1253401)) (lf 7084346957107568115856) (lf 129207314800843) (lf 1080994218402152620)) (node (node (lf 6375612447) (lf 105564391079976) (lf 6375612447) (lf 6375612447)) (lf 136902151184553) (lf 119311307415701) (lf 2089175))) (node (node (node (lf 565253) (lf 3227925) (lf 565253) (lf 565253)) (node (lf 56628003266595) (lf 14228095060) (lf 56628003266595) (lf 56628003266595)) (lf 7084410014100092207262) (lf 140202833862875)) (node (node (lf 84672462880915) (lf 1187845) (lf 84672462880915) (lf 84672462880915)) (lf 7315365933) (lf 47834058006599) (lf 136904835899561)) (node (node (lf 88520954912905) (lf 12080021521) (lf 88520954912905) (lf 88520954912905)) (lf 103366442524836) (lf 15906480325) (lf 69826438291535)) (node (node (lf 1318945) (lf 123157382692916) (lf 1318945) (lf 1318945)) (lf 104466222637226) (lf 999917878962077846) (lf 1040443))) (node (node (node (lf 79790579942186610048679940) (lf 3227943) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 26940786663433) (lf 136354072559706) (lf 26940786663433) (lf 26940786663433)) (lf 141300197744801) (lf 53332690051153)) (node (node (lf 99516339626131) (lf 14630469637) (lf 99516339626131) (lf 99516339626131)) (lf 4228243495) (lf 44535120437257) (lf 130307900137643)) (node (node (lf 10404224882845128286226) (lf 15033171985) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 35737953558581) (lf 16040845519) (lf 1144045712696787118)) (node (node (lf 123705863938201) (lf 12214648886) (lf 123705863938201) (lf 123705863938201)) (lf 68723839311901) (lf 136904298930329) (lf 141304358756543))) (node (node (node (lf 1417373) (lf 3162439) (lf 1417373) (lf 1417373)) (node (lf 101716705222793) (lf 16643981414) (lf 101716705222793) (lf 101716705222793)) (lf 13624713411) (lf 141302345375905)) (node (node (lf 47830836387863) (lf 1105937) (lf 47830836387863) (lf 47830836387863)) (lf 62126769446959) (lf 7969930299079227113608) (lf 62129722662989)) (node (node (lf 2214830107) (lf 98966247473176) (lf 2214830107) (lf 2214830107)) (lf 66524816023593) (lf 132506252353743) (lf 132507057856721)) (node (node (lf 29139809902627) (lf 136351925076026) (lf 29139809902627) (lf 29139809902627)) (lf 864795044787617948) (lf 68725987057755) (lf 1157564758855909600)))) (node (node (node (node (lf 1597573) (lf 3244301) (lf 1597573) (lf 1597573)) (node (lf 125906229502117) (lf 128656283091016) (lf 125906229502117) (lf 125906229502117)) (lf 140200686117051) (lf 69825498701903)) (node (node (lf 663569) (lf 3342701) (lf 663569) (lf 663569)) (lf 129205167022243) (lf 125908377182403) (lf 127558718357668)) (node (node (lf 252219172996694036) (lf 15704342535) (lf 252219172996694036) (lf 252219172996694036)) (lf 8855301943827363070096) (lf 1679437) (lf 1957999)) (node (node (lf 6375858207) (lf 128654135607336) (lf 6375858207) (lf 6375858207)) (lf 9150449853405433594024) (lf 118761551593620) (lf 2039929))) (node (node (node (lf 1613957) (lf 3277083) (lf 1613957) (lf 1613957)) (node (lf 88859811084653856798556166) (lf 125358687682646) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 1581121) (lf 140202833862815)) (node (node (lf 29139004465171) (lf 11275378728) (lf 29139004465171) (lf 29139004465171)) (lf 15906218155) (lf 56630687883331) (lf 132506789159081)) (node (node (lf 119307280490633) (lf 12482723857) (lf 119307280490633) (lf 119307280490633)) (lf 846777897163456660) (lf 6376005711) (lf 110621361574202983892762670)) (node (node (lf 53328528777241) (lf 131953475846196) (lf 53328528777241) (lf 53328528777241)) (lf 104466155389082) (lf 119311441764505) (lf 8389501021))) (node (node (node (lf 6198790635083801870468) (lf 3178801) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 252227970163589128) (lf 15033221216) (lf 252227970163589128) (lf 252227970163589128)) (lf 141300197728417) (lf 53332622934096)) (node (node (lf 117108525703317) (lf 15301910628) (lf 117108525703317) (lf 117108525703317)) (lf 11879702695) (lf 43985364615176) (lf 1071986469458493610)) (node (node (lf 120407194837147) (lf 835601) (lf 120407194837147) (lf 120407194837147)) (lf 35737953558569) (lf 62127843434569) (lf 62129856716849)) (node (node (lf 8264866511433774596240) (lf 12214829110) (lf 8264866511433774596240) (lf 8264866511433774596240)) (lf 95509714830349899919622172) (lf 9150562459341049888920) (lf 140203773386943))) (node (node (node (lf 647215) (lf 3162443) (lf 647215) (lf 647215)) (node (lf 8560118009301034123428) (lf 136355146301546) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 46734143692867) (lf 1153045214564843680)) (node (node (lf 87421443301523) (lf 12080701492) (lf 87421443301523) (lf 87421443301523)) (lf 91882494582086001678942224) (lf 8560262142083443753096) (lf 68726792429645)) (node (node (lf 6241361941) (lf 116558433779736) (lf 6241361941) (lf 6241361941)) (lf 101717107974313) (lf 132506252353737) (lf 141303419314353)) (node (node (lf 55528894275619) (lf 116561118134336) (lf 55528894275619) (lf 55528894275619)) (lf 35738356244535) (lf 68725718605901) (lf 1157561459784024256)))) (node (node (node (node (lf 1335443) (lf 3162383) (lf 1335443) (lf 1335443)) (node (lf 8412526040113556504708) (lf 117661971955796) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 140200686117039) (lf 52232909938719)) (node (node (lf 1712273) (lf 3309935) (lf 1712273) (lf 1712273)) (lf 1053944578930204834) (lf 125908377247941) (lf 7382818886)) (node (node (lf 88520954929301) (lf 16644104312) (lf 88520954929301) (lf 88520954929301)) (lf 32989107363876) (lf 6241755205) (lf 69826572574823)) (node (node (lf 14966595743) (lf 139649252048936) (lf 14966595743) (lf 14966595743)) (lf 1531963) (lf 52232641372183) (lf 16711884985))) (node (node (node (lf 319495) (lf 3277089) (lf 319495) (lf 319495)) (node (lf 100617059360931) (lf 136353804124246) (lf 100617059360931) (lf 100617059360931)) (lf 292768064398032928) (lf 140202699612367)) (node (node (lf 46731190542357) (lf 12482723845) (lf 46731190542357) (lf 46731190542357)) (lf 12684992677) (lf 113812943986883) (lf 1117020815994978472)) (node (node (lf 7969714099905612644488) (lf 13422362641) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 34088619008022) (lf 7449862223) (lf 140203907735759)) (node (node (lf 87046200935750735069642768) (lf 102266795671606) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (lf 68723839311931) (lf 123709622493385) (lf 68726725247036))) (node (node (node (lf 630829) (lf 3277117) (lf 630829) (lf 630829)) (node (lf 101716705222823) (lf 139653010145376) (lf 101716705222823) (lf 101716705222823)) (lf 9445602264933595545760) (lf 53332488618016)) (node (node (lf 7822122132367603810436) (lf 15704563818) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 12819226795) (lf 119311039013061) (lf 62129722712165)) (node (node (lf 102815008776339) (lf 16107044881) (lf 102815008776339) (lf 102815008776339)) (lf 66524279136297) (lf 62128917192777) (lf 62129789599792)) (node (node (lf 2617548835) (lf 116560715481146) (lf 2617548835) (lf 2617548835)) (lf 106115557187741) (lf 423388948615217178) (lf 141304358969537))) (node (node (node (lf 1695889) (lf 3211601) (lf 1695889) (lf 1695889)) (node (lf 8560118009301034107016) (lf 16107143280) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 55531042021443) (lf 59930162274341)) (node (node (lf 118208171548823) (lf 12886007872) (lf 118208171548823) (lf 118208171548823)) (lf 132503030849709) (lf 113813212455107) (lf 132507057873125)) (node (node (lf 12684861595) (lf 128653061865496) (lf 12684861595) (lf 12684861595)) (lf 101717107875993) (lf 8855446076609906933904) (lf 9445818464107210014896)) (node (node (lf 55528894341157) (lf 125357211287616) (lf 55528894341157) (lf 55528894341157)) (lf 35738356211743) (lf 68725987057741) (lf 3219847)))) (node (node (node (node (lf 1089541) (lf 3293455) (lf 1089541) (lf 1089541)) (node (lf 56627600613411) (lf 14227914836) (lf 56627600613411) (lf 56627600613411)) (lf 140200551866551) (lf 105785658228184424664121374)) (node (node (lf 14295127719955) (lf 3219847) (lf 14295127719955) (lf 14295127719955)) (lf 4094042157) (lf 8412670172895966150788) (lf 136905372803301)) (node (node (lf 119307817394327) (lf 17046757502) (lf 119307817394327) (lf 119307817394327)) (lf 103916265447589) (lf 13758980293) (lf 69826572574767)) (node (node (lf 12819095703) (lf 109963242962996) (lf 12819095703) (lf 12819095703)) (lf 105016045559979) (lf 51682885550102) (lf 1024091))) (node (node (node (lf 1368199) (lf 3309861) (lf 1368199) (lf 1368199)) (node (lf 819750800901554310) (lf 125358956118106) (lf 819750800901554310) (lf 819750800901554310)) (lf 106115691389105) (lf 8265145767599913156766)) (node (node (lf 83418980732527781374738436) (lf 14227767301) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 1433647) (lf 963883583378350214) (lf 7449960491)) (node (node (lf 7969822190145161560200) (lf 14362001425) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 12819292327) (lf 14966972619) (lf 1144046262788374734)) (node (node (lf 106113677910169) (lf 117659958689846) (lf 106113677910169) (lf 106113677910169)) (lf 35738221977645) (lf 119311307448473) (lf 69826371108926))) (node (node (node (lf 1679505) (lf 3178821) (lf 1679505) (lf 1679505)) (node (lf 101716705222821) (lf 15301836900) (lf 101716705222821) (lf 101716705222821)) (lf 1597507) (lf 141302345490641)) (node (node (lf 1237015) (lf 1089660) (lf 1237015) (lf 1237015)) (lf 16040583343) (lf 119310502109321) (lf 59930565189709)) (node (node (lf 837756402579759250) (lf 1187964) (lf 837756402579759250) (lf 837756402579759250)) (lf 66524816023605) (lf 114912858317001) (lf 132507192074449)) (node (node (lf 11476983971) (lf 125356808634426) (lf 11476983971) (lf 11476983971)) (lf 106115557138589) (lf 122060489179290) (lf 141303956250849))) (node (node (node (lf 1433759) (lf 3342685) (lf 1433759) (lf 1433759)) (node (lf 102816082665643) (lf 17046683772) (lf 102816082665643) (lf 102816082665643)) (lf 55531042086981) (lf 59380406452260)) (node (node (lf 7895918115861830975622) (lf 14362001415) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 106114751766697) (lf 129206375243971) (lf 130307900350637)) (node (node (lf 846764701413228692) (lf 139648178307096) (lf 846764701413228692) (lf 846764701413228692)) (lf 101716973658265) (lf 6174711876) (lf 9445818463007429755056)) (node (node (lf 99517145063587) (lf 136352327729216) (lf 99517145063587) (lf 99517145063587)) (lf 34638576148527) (lf 105180088500219139439820828) (lf 3350935))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 3326217) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 99517413531813) (lf 123158724870216) (lf 99517413531813) (lf 99517413531813)) (lf 106115691405495) (lf 53332690001999)) (node (node (lf 139273) (lf 3342687) (lf 139273) (lf 139273)) (lf 102816082649251) (lf 125907571876035) (lf 130307497435301)) (node (node (lf 18143619768341) (lf 15301927012) (lf 18143619768341) (lf 18143619768341)) (lf 8855234388183685070992) (lf 129207314768067) (lf 1080994218401956012)) (node (node (lf 2080595991) (lf 116559507521576) (lf 2080595991) (lf 2080595991)) (lf 136902151184537) (lf 14497259716) (lf 2089143))) (node (node (node (lf 1122437) (lf 3277077) (lf 1122437) (lf 1122437)) (node (lf 56628540137507) (lf 139652204838996) (lf 56628540137507) (lf 56628540137507)) (lf 9371810785588751483038) (lf 123710025195679)) (node (node (lf 1220629) (lf 1089553) (lf 1220629) (lf 1220629)) (lf 11879686315) (lf 56630151028807) (lf 128108474212521)) (node (node (lf 101715631349909) (lf 12080783412) (lf 101715631349909) (lf 101715631349909)) (lf 103366442524820) (lf 1062963875027697860) (lf 69826438291503)) (node (node (lf 53328528793625) (lf 125356405981236) (lf 53328528793625) (lf 53328528793625)) (lf 104466222637210) (lf 123709622509781) (lf 876635))) (node (node (node (lf 79791760533807327459983364) (lf 3309863) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 26940786647049) (lf 14630748250) (lf 26940786647049) (lf 26940786647049)) (lf 141300197728441) (lf 53332690051105)) (node (node (lf 117108525670547) (lf 14630821978) (lf 117108525670547) (lf 117108525670547)) (lf 7449468967) (lf 43985364631620) (lf 131407411765419)) (node (node (lf 10404368998033204142098) (lf 15033573472) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 31339772813353) (lf 8781650092566125297862) (lf 1974385)) (node (node (lf 123708011454621) (lf 128655075131446) (lf 123708011454621) (lf 123708011454621)) (lf 68723570810925) (lf 136903761928345) (lf 17114718431))) (node (node (node (lf 1679517) (lf 3211591) (lf 1679517) (lf 1679517)) (node (lf 128104984289417) (lf 1015910) (lf 128104984289417) (lf 128104984289417)) (lf 13624729795) (lf 1153045214564909264)) (node (node (lf 47832447000599) (lf 1187975) (lf 47832447000599) (lf 47832447000599)) (lf 62126769446957) (lf 8560226109437932765320) (lf 62129722662957)) (node (node (lf 2214830101) (lf 100065759117336) (lf 2214830101) (lf 2214830101)) (lf 66524816023577) (lf 123709085556937) (lf 132507057856689)) (node (node (lf 55528088969251) (lf 12483264570) (lf 55528088969251) (lf 55528088969251)) (lf 851282596235411612) (lf 53332555816989) (lf 1157564758855909568)))) (node (node (node (node (lf 1204359) (lf 3260685) (lf 1204359) (lf 1204359)) (node (lf 6641602578041397330052) (lf 136352864600136) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 106115691372719) (lf 69825498701855)) (node (node (lf 1187977) (lf 3162479) (lf 1187977) (lf 1187977)) (lf 837765199746654370) (lf 117111747322053) (lf 129757741613220)) (node (node (lf 252215324504653832) (lf 15704580202) (lf 252215324504653832) (lf 252215324504653832)) (lf 1482805) (lf 5436448837) (lf 62129856929895)) (node (node (lf 10805829787) (lf 131952670539816) (lf 10805829787) (lf 10805829787)) (lf 9150449853405433594008) (lf 14295793812) (lf 17249018089))) (node (node (node (lf 1105927) (lf 3178785) (lf 1105927) (lf 1105927)) (node (lf 96218610196643) (lf 14362132566) (lf 96218610196643) (lf 96218610196643)) (lf 35738356260913) (lf 122610245099727)) (node (node (lf 46731190509587) (lf 12080021509) (lf 46731190509587) (lf 46731190509587)) (lf 11879686309) (lf 56630687948871) (lf 136904835670185)) (node (node (lf 119309428007061) (lf 12483436602) (lf 119309428007061) (lf 119309428007061)) (lf 1499191) (lf 7449747535) (lf 140203907735787)) (node (node (lf 53330676293661) (lf 136351522422836) (lf 53330676293661) (lf 53330676293661)) (lf 1548349) (lf 123709622509769) (lf 8389500989))) (node (node (node (lf 7379382255801213173892) (lf 3211569) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 252227970163572744) (lf 128657893703776) (lf 252227970163572744) (lf 252227970163572744)) (lf 141300197630113) (lf 53332622934048)) (node (node (lf 117110136316053) (lf 835589) (lf 117110136316053) (lf 117110136316053)) (lf 12819243183) (lf 128106595147973) (lf 129758144315562)) (node (node (lf 102814874558611) (lf 1187942) (lf 102814874558611) (lf 102814874558611)) (lf 35737953558553) (lf 62128917192783) (lf 62129722499121)) (node (node (lf 8265006124671624773776) (lf 139650191573046) (lf 8265006124671624773776) (lf 8265006124671624773776)) (lf 95509714816837451367415836) (lf 9150593986187843141784) (lf 1153061708313116862))) (node (node (node (lf 9961593105864873607174) (lf 3195211) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 8560081976655523119240) (lf 15704490090) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 55530236715075) (lf 9445746397715736690848)) (node (node (lf 100615582834835) (lf 12214919222) (lf 100615582834835) (lf 100615582834835)) (lf 91882494649641645491191824) (lf 1663051) (lf 68726792429613)) (node (node (lf 6241624093) (lf 119856968712216) (lf 6241624093) (lf 6241624093)) (lf 101717107974297) (lf 8265082710607389065360) (lf 132506789224625)) (node (node (lf 29140078370853) (lf 117660629778496) (lf 29140078370853) (lf 29140078370853)) (lf 35738356244511) (lf 53332555767885) (lf 3162371)))) (node (node (node (node (lf 1597587) (lf 3211535) (lf 1597587) (lf 1597587)) (node (lf 8412526040113757855876) (lf 119860995244116) (lf 8412526040113757855876) (lf 8412526040113757855876)) (lf 140200686117023) (lf 69825364418639)) (node (node (lf 1204243) (lf 3342703) (lf 1204243) (lf 1204243)) (lf 1417261) (lf 7822338331541218279556) (lf 7382818854)) (node (node (lf 84122774184073) (lf 1015815) (lf 84122774184073) (lf 84122774184073)) (lf 32989107363860) (lf 7315497029) (lf 62129856897103)) (node (node (lf 10671579287) (lf 100067638165556) (lf 10671579287) (lf 10671579287)) (lf 4228358203) (lf 6308945990) (lf 1153058409375531192))) (node (node (node (lf 581639) (lf 3178789) (lf 581639) (lf 581639)) (node (lf 783718705347707014) (lf 14362312790) (lf 783718705347707014) (lf 783718705347707014)) (lf 292766964886405152) (lf 140202699612319)) (node (node (lf 46732801155093) (lf 12483338298) (lf 46732801155093) (lf 46732801155093)) (lf 15906218149) (lf 118210990497987) (lf 1117024664621220008)) (node (node (lf 7969822190145161576596) (lf 13422960712) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 30790016876566) (lf 14027448523) (lf 140203907735727)) (node (node (lf 88521357631641) (lf 105565330604086) (lf 88521357631641) (lf 88521357631641)) (lf 33539064504365) (lf 136904298930389) (lf 2089087))) (node (node (node (lf 9887797121271134814212) (lf 3277119) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 128104984289447) (lf 15301656676) (lf 128104984289447) (lf 128104984289447)) (lf 9445602264933595480224) (lf 123710025179345)) (node (node (lf 7822230218758660702340) (lf 16107217008) (lf 7822230218758660702340) (lf 7822230218758660702340)) (lf 16040452267) (lf 128107132035269) (lf 68727060930667)) (node (node (lf 120407194820755) (lf 16107315312) (lf 120407194820755) (lf 120407194820755)) (lf 66524279136281) (lf 101553310987325458780586000) (lf 62129655382064)) (node (node (lf 23092294615075) (lf 117660227125306) (lf 23092294615075) (lf 23092294615075)) (lf 103916399665325) (lf 122610245001371) (lf 141304358904033))) (node (node (node (lf 1302663) (lf 3342673) (lf 1302663) (lf 1302663)) (node (lf 1400875) (lf 139654083887216) (lf 1400875) (lf 1400875)) (lf 46734412161093) (lf 7248584772)) (node (node (lf 118209782161559) (lf 13422878792) (lf 118209782161559) (lf 118209782161559)) (lf 106114751783081) (lf 120410416455883) (lf 132507057873101)) (node (node (lf 10805813397) (lf 131951596797976) (lf 10805813397) (lf 10805813397)) (lf 106115288703145) (lf 8855446076609772716176) (lf 8892402629997261095088)) (node (node (lf 88253503491431971867082756) (lf 12885737536) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 69823350956087) (lf 68725987057693) (lf 3227907)))) (node (node (node (node (lf 73733) (lf 3326223) (lf 73733) (lf 73733)) (node (lf 30239724216359) (lf 128657088397396) (lf 30239724216359) (lf 30239724216359)) (lf 140200551866543) (lf 105785658223678075989245982)) (node (node (lf 10134659219) (lf 1105925) (lf 10134659219) (lf 10134659219)) (lf 7315267629) (lf 8412670172896167501956) (lf 132506789388489)) (node (node (lf 101715094462601) (lf 10200743953) (lf 101715094462601) (lf 101715094462601)) (lf 103916265447573) (lf 15906480331) (lf 69826438324327)) (node (node (lf 14966579351) (lf 116560312827956) (lf 14966579351) (lf 14966579351)) (lf 105016045559963) (lf 14967054551) (lf 1024059))) (node (node (node (lf 1630343) (lf 3326245) (lf 1630343) (lf 1630343)) (node (lf 1384489) (lf 14630568026) (lf 1384489) (lf 1384489)) (lf 141300197744825) (lf 9371954918371161129118)) (node (node (lf 86321931657363) (lf 14228168788) (lf 86321931657363) (lf 86321931657363)) (lf 3288719399) (lf 963883583311200390) (lf 495455339819909162)) (node (node (lf 1269787) (lf 14362484822) (lf 1269787) (lf 1269787)) (lf 12282290327) (lf 16040714443) (lf 1144046262788374702)) (node (node (lf 123705863954585) (lf 119858981978166) (lf 123705863954585) (lf 123705863954585)) (lf 35738221977629) (lf 136903762026649) (lf 17249067247))) (node (node (node (lf 1286277) (lf 3195205) (lf 1286277) (lf 1286277)) (node (lf 97318121808009) (lf 139653278580836) (lf 97318121808009) (lf 97318121808009)) (lf 4765294659) (lf 123710025113761)) (node (node (lf 30238247673875) (lf 17046683653) (lf 30238247673875) (lf 30238247673875)) (lf 8781505959783715651750) (lf 128106595131529) (lf 59930565189677)) (node (node (lf 981871590655615122) (lf 17046683665) (lf 981871590655615122) (lf 981871590655615122)) (lf 66524279119913) (lf 132505178595533) (lf 132507192074417)) (node (node (lf 93469629776035) (lf 12483084346) (lf 93469629776035) (lf 93469629776035)) (lf 7084401006900703232156) (lf 14698496154) (lf 141303956250817))) (node (node (node (lf 1695903) (lf 3162463) (lf 1695903) (lf 1695903)) (lf 129204361732267) (lf 97926090784102505085681668) (lf 59380406452260)) (node (node (lf 7896026202252887867526) (lf 14362402902) (lf 7896026202252887867526) (lf 7896026202252887867526)) (lf 132503030833321) (lf 129207314784459) (lf 132507057823949)) (node (node (lf 1302559) (lf 98967321215016) (lf 1302559) (lf 1302559)) (lf 136901614280873) (lf 6174711828) (lf 2089209)) (node (node (lf 125905424130211) (lf 12885917760) (lf 125905424130211) (lf 125905424130211)) (lf 34638576148511) (lf 105181121531399715726917660) (lf 3178761))))))
set_option maxRecDepth 524288 in
private def p1846902 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x312650f879b1449311e3cd8a1e988b1e1c6194c4388d615242724c418c5e1e8c50b4c3f8c12166261ec4910d1130ee3cc8a2498730eb41d2817515712c561e884508e0b1c0458a47038e0601a43824c378dc61d443a986790a9e0a6c175806f102a2132432c89b10c930d63ea8c33944a30c63cc8a26985f12a42ce4c2d85ae0a42615c6070ca630a62958596984f155438786d70ea13096194832502f60352611c5230add30861f68332983f19dc23d8a04983b07fc3454b07807a2c1a60dc2f90e6e1dea60cc029005a163260bc9150105205644d8814982b11942854c13805200b42c7488f9136223a608c2231745303e23d84c6981b1b9c33c4c0b84321a62604c2e90ead2f9e04a808f094212a45f34c078f322fd25a1c6f5168530161f58bde9807082c1354c018dc62cfa5ffc38308a12ff64ae8bfb8f0a2e825fcc0a3074d2fde3c2896097eb1dfc4b04bc787ee0cd207bcbc701ee24aa5f9c4a917e315542634bef866a2b641994819903201ba5f6c0e717d712a42cd4be98c0616625f3c4e5126d2f9636a867897c71e744ae4be1890a1ac25efc0dd06692f76371867697b7078433c4bd98da61a2a5ebc34b17452f563e386c897a703740524bd181ba16625e7c79f125d2f3611183369797254c397877897930fac1d78450978f0244047834306960d5c49389210b5a033c09e4bc5974225725e1c70f0d292f062508b92977f029c5dc4bbd81920caa5ddc38d019e0e4a5dcc46b0b192ede0f98678976b1d0c3644bb38da619da575caeb00dd2ec605b8318975f15543264bad83e60c5207bc091011e0d0c1b0892101ee04ea5d5c1670c9d2ea61138696824704bc09180a4974f24bc3cf895c974b24845638ba38f0e24aa209c09301220d0c1ab841297431e644b04b9f8f3225725cec1f30cf52e6e174824c973312842724b978362193a5cac2e90ea52e4e386869497231c34592894e971f1e0c4954b8d8aaa1d5a5c5c71f0d2d2e261b5845a970f11e433b4b858f0e2582121c243021d2e0e0738b7a970311ac2c74b7f84461a625bec0a70b012dee1f683348dbb1b7423e867696f3166c254894e96ef1b5433b4b75800e210c3f9c89d0fe52dce0d78817902e01ba5b8c29b0ead2dbe073859a96db0a8414d843696d7039c19b4b698aaa1d425b3c3f501d60cd25a6cb4d12a52d960d483f508692d8e049809106ba0d2c209893296c302cc18b4b5f816e16025aec1b10ca52d6e3c2893e96b30ec42194b578e1a086434b4b5586ba0ec418a4b538daa2cfa404c80900ad2d460f98ae6969f18c449f4b4d8f3625725a5c40d08ad1fc623584e68fdf1fc43f74b49929e2d1e25485968827104c4954b45816e15fa5a1c79b12a5104e2098458968302dc18b4b3f88f619da436c89b10d90f8e232851d09390f861f1806507c12c462b58b10967b148c290868880bb016c02e80950e121df22d5ca390b56289a59dc7350ac61dea59cc383039204ea59bc77d166b0b443b94b33845e09c2598caf911792cbe301864e965b0b4c11e4b2b85d2093a594c81b1126215a593c5490cd92c9625486949647082c35086f50d152c061bb8b0095eb0ddc57a487f913621fa57dc02500422bea590c3d106492c7e1bb830308a1207e44387fd80de1ff440f4b1d8e9a194a58dc5550ca52c663008652962f056c1d64b158dfe01aa589c60d0f792c4637f877c961f1c5434a4b0d89521a62585c7150d2d2c2620e83a6960f0b640414b05891e161a414c89b105120ae44e882a96071b8c33c4b018606116257fc62f15fb14142f04afb8be2160a57cc0250042160257bc40d152d2bd6181845a95e70094011867a95e3129c34a484591322112577c8af0046008418c4aed895e165c29a869495d72064434c89910d1184630884af0b2d2ba61dd831495cf11ec33d4ae58d1a1a2c292870100d52b8e14686d095c3141c146801a956f2adc527879b14a52b7e28f85de95bb088c34b4adb8a7e176256cc0eb01d22a4256bc3a30bc12b56053857e95a707843474ab7956e294a561c3a7158306842ed4ab795862adc145828d128e240c46487990f3a295451d85071582006c568c15b0bb52b3e20583a6959b039c19a4acb88f615f2564c22306652b1e073859895872b0c55a4ac58d9215142ec4ac3956e0a2c4a3890314a61e7451d85d9158318dc31a8082957b02c42bf4aa1800e07d45504ab79206251c5568a55157a2aac3688ab714a61e7451d850501062afe20f83ac957b2ab452a8ab708420eb255bc9471206232455b81751566056455c8aab15692ae636586d10572147c0354ab7928e240c5598159074a2adc368850514a6020c3cc8ab895770b640ef4ab9883e295255bc199128e240c16e80830e722ad65568a54956728ec558c79d14a52abe39d86ca955b1e645294aab8e761ce40414817902e202e02b87f58fea202a554c70f0d2d2a9e3f880b10fdf1fbc0034aa58a0e1b3a551c0071543015c3f7889b10112a7e40a889b10e52a7615683a49537141454cc6350bb12a5e1e883a6952b12d4549c50108d12a461138229151f001c03787f3113a205a546c81700dd2a2e23286c89513033c2c64a8784161a32541ca8315012a161ae89b695072a0c542820b136e0d944c04a8595060d541a8820b13092a0e1a18325150329fc4db835d132d29fe1a583511335) (ReplayFast.packedGroup 6 0xcdc1628bf90c16181c5944bf98ca616740d384a5165109865128c3104c2311412f8a0311f624ec45f87db144a28643c28555142a323450e84a9184e132c2638a1f008211ac61c828b051a08f413982e1171a1b4c3718689143509861308a249023015c442881084c330c46298a230e8e31144dd825f140623ec49d88bf0fb6289450c85550f0a28542e48c8d143a1ac42548c2718be131c2658a1f133e11ac0208c3906960a2c146823d17f20b841308b8d0da61a3a5fcc26b03c20c5418c83af014e2fe409c8c68991b1c34645cb25143932260b386549903179450b4c7f8cc61df2632c7750a461dea62bc46b098d31060ca8458888f037419b425f847e10b462289bb0982097c1a1838312da0ddc4cf844718660e5449c88bd11f21edc5708c5701ce0cdc19a82c5143a2ea434a84af095a31040c18b28988304440868049015220043f9c7f3000d2b8638687cf0f0a180450a8a1d01ce0cdc349859c888f30cc12f8343188a26ec1bb899f070625b457080e7066a0cdc2238395127222f447c87db143231941d38a1d027e1a5425684af01ce16643058a9101520272570c25f088e28543c283a7074a289c3d18a1702b61e845708a1f05163102632c42d127223e43db87d9144231fc50e47f585d6015c3fa884e98c328843ec8c3298b3015c23f880d10c322644304c4785820afc199444f85160e9212fcc45137624ec45f844f0d4e317c4cf8c6512da0d2463082fd04be0ebc1ea831500d60784248868c84bf31144dd8c5918ca25b4073844f18be267c1a4825f0d4e318417e8c5314460cdc10c82f7127622fc22a83a7074a06940b88c4700d609c424881ff0d121bec1484c61988a26ec2278c5f133e31944b6834918b21a9c12f893b117e114c22c83af07aa0f4c0d2806b092231846238a230f2e1704344868d189e073437d81ff075a01f41484c65988a26ec2278c5f133e1a9c12f893b117e012c61a8a230696319417b82fd190201ac24886890d1a1bec0f081ff05220c54643c3af074932061ea81c308a931de1d780a7062d31962298b2d98ca09d2227c25f1436316462289bb089e25b40738c5314460d5c5968303144231b41708593085a0e543a9878b186f30dc50e4c5d90ea217e44e885e965b31144dd845308b20ebc1e881a5165a267a629c77f1865113e50d8c450096113c18182f7144231b46298c55943a23ec49d88bf18aa1c343878a1f187219e414681e1047a09c2629cc590b26097c61a8a1b089e0c0c5108c6d05c2288c62289bb085a0e541308a1d0f162c844cf834b0ea630de3db893911f21c343e786010b32165c075869318ea0cca227c25f186a288c0258c45137631642168395127223e422983af07a2113c4cf4c358d5e2f662e38796965b0c5419b8c4703c2314a227c34b062a078413a826b0d5a086450e8a21066e2c2c19980eb18ed097e62289bb18b2164c1ca88bf186e30d45118b2d089e112c1d38c5d18be267c1a58c8318de25b40738335066e1e2c353830314420b842c9842d127223e43db87db0b9628746408c7f04be2f643a94c83814205cc06c4c5d965a112c1818a21089e0b8462289bb18b230d45118593186e0e5450d8c5d064e267c1a58c6f12da039c19a833719061e2a642c1db0429320e216893911f21edc5128a1d0dc631fc3a94c6f809604ca62ecb2d08960e9c1818a21117e02840b980d918de2c82596cc451376316461a8a23186e24ec45f8b2d14361a9c62f899f0696320c4b680e7066e08641398c5d188e06942284c838d4e012c13a827303c207fc1048319062a029c1d78133074a070c169829100d61bec61e4b2d988a316461a85930f1631144dd8c59190625b40738c35144624ec3ec87db165a28845128a1918d2311c37183af0f6a191c2cc4c83988a316461a859300961e2c596cc4511f624ec45f87d90f7e28845128a1d0dc619e462a81e10e1e09ac50f8c39051a2cb2640cc7f0eaa1a542a484a109d531fe63a8693031a167263ec1dd074931c602585c7027531866318274988f0104025896d01ce0d5c0884c3798b2164c62288fb186e318462286a711f624ec45f8a2517f20f541e9806b09221a2437d8c46986f31642c98c4511f6318461b8a2718e228725fcc45117f206440814c7b85520e9261bca1b186e037462289bb0faa1f645118a21144a1b8c33c81e104da2c8410c899f06960cda638c0dd18b231c451087e318f531c650d8c37188a31642c988fb0e2a28943718c7d01fe040400a807d047a31c263ec04b18a930de6228c590b2623ec61b8c6188962fe46308102986f1abc5118a1d0d5a288406e8c45137631642c9842d072a08fc47d893911f230ec51387db144a2864371867903c22c844cf834b066e0cd410c822904d6012c080817f18ea30da63dcc3f143131e610c833698ef1a5c63ac7170e322ca60378b29080531ce27f85d8953f2a7c0374c71943609b4637c1e10cf231b63718a24988323ec49d8c410f46020c3198a1698d70a341d24c69874e313c2284c6786062882632c3af18c7078418a4c61832e0e9a62ec3af0896317262fc20b1641317618a8c5b83c209b262ccc5718652b8647d88bf0f421e8c50f8a1715c2176262bc7851429315633c87530d2e07841708c53843209aa628c79d142d313e0c78171039931360e081590345312e0e485cd0ccd)) (q (ReplayFast.packedGroup 6 0x332e51186c89993020429e86d111f60a3a663c79f0f362782662c5410a7a11a2661c19f020133062a084be997f1e743cd8a40997332e465eca710db6297a65dc19b02b932e633b8a5e996f1b6c33b4cb58cee2262651cca314d61b6c52d4cb3932a29a45bf89ce996315143a1807d0c8132be0158029065132b603d80770c8132ae3ad87630d9132a63cf879913d1329e0cf80fc994b067c0814051811e0142651c6d70dc62962650c01505a60a3c02d800e993f25bc07389be993b1e7464ac79f13b1321615386ca923b11942448914921f0054487491980ce057248ac6c911f61c2a489c68f11ef076c47b490f81920ca419382b50421242e28384ff0932161a483c3591759240e24689018a0e11a247dc6c9055a1b4247bc2a9041d23d61f6834d159123ce0f886788037235c00d48ef918623ea476c8bf11ed23ae45c88f491d322cc47748dd91ba23ca473c8c911d9236646c88ea91cb238447448c791aa239a454c8bb11c9227e458889e913b22ac44e489b91a2226a44cc8cd1131224e4568892910b22dc4424879918e21e2041c8a9010521be454886e90b7229c42d4039804e00e2017c8a1005d214e00e885291ff00ac64248a385963252028c02700a10136013804c809f009c0274047810e011a022c087008901260438048808f00c4023404580620112024c0310091020e45180828027004c04140118022020a007c00f0105006e489801a91f723fc00d48f791f6006a47ac8f5003523be477801a91e7246400d48ed9206006a475c915003523a648e801a91cf243c00d48e591ee006a44fc8ed00352276474801a9137242c00d4899920e006a449c8eb00352216479801a90f3240400d486f91ce006a42dc8e5003501e603c801a80ef01dc00d403f807e006a01ec03d003500e601c801a805f00bc00d4853913e006a03dc07b003500ee01d801a80af216c02b400790b6001a424c85b10a520fe42d883e900f216c403406f910a01ba407c893101d1fee44987fa8ff3224c3fc4805912620123fbc8990fed20ee44c883a904b226441248039132200a420c89d10f120e644e886e90472274424481d913a20e240dc89d1045204e44d884080df2074037480f903601ba02bc81300ad203640680568ff7203c02b40078ff6001a3fcc7f9000d1fde3fb800698eb1c5463a4ad980662b62548c03515210176049805c99371c3c5924c35871230d2638c38918e12d8e1a18b6285df022c17742ed81160bb20d9c089036506d604481b4817b008405e42eb81160baa0fbc02303ed07e601181f8845b00d4116422b806a08aa258c037096112ce01b84b289030094240447f804a11fa2abc08d0aad011e00f8046808b007c022455b811a156a2acc08d0ab1012600f80488177008405d4c858552321264cc37b164132560498c9498bf0ddc62f4c23812a308a2bac0950ae912fe01f84be897700fc25d44bd807e12f224dc02d0935014601c80508aef02542bb456f812a15ba2b9c0950ae515c604a857081a700a406940d78052035a06ac02901a9036601480d8860f024c183430581260c12185c09306150c36049830c839702440e541d181220742026c0390099013e01c804e839b02440e640fb807603ea07ec03b01f9040601d810081ff00ec07f423b807a08ea081c03b0205125e016849681b700a406d430981260c2210bc02b042d073e04881ce847300f411c423d807a08f211bc03d046d1276016849c893300b424c449f805a127a10ac02b042908460158210842700ac109420f8056083a627c091189d320e0148c82982b147460a43e3805a0f8a64bc1fd040e0a4264ac2a70611324e37d868a992306c41ad8432991f01a41f44c8d809604ea645c5050bb131b628286ce84bf097c2068c329897312c3364c698a0a1b22633c5450a721dea630c04b09d531162828546986f0d245664c31809604f25fcc6c50bbd2c660b8845495c31bec364851d0d112aae0cd83a684bf28943cc825e94471bdc37c806a92db0a6c18a4815850a0e92130c81500dd097e12f8a03144e288c1c1896d188a26ec1a1826115c21e146458a149447098462289bb18a6288c12f8c31133e0d2c58c8a190f0a28545fc82e105ee0bf46338785142a10b461b87550ea6152451286d311f624ec45f86e30dae286c50f8c610382020c555862b0f9d318622a83af07aa0c5403581e118c22aac316866c986f0e5461b4bf991f624ec45f845308b20ebc0e4831512da013c0f080e718f209aa58cc26104be280c5128b190da62fe4510830308b206943c28a15191a1f3c3bc86010a92194a5fcc25f1406314c5118c45137609845fc8a2516321b4c618899f06960ebc18a81e107a624ec45f83d500d61e1437186d7142a286c50f8c8d18c31b2428e868e97f3114c22a82e1060606945fc8a209633097c5018261127622fc58c8a210606114c1ea83d300d61e6c3ce8a1f142e315639786f709fe1b2258cc555171a1d44170870d08b21f3c0d28b189863314c1308c4504be280c47d893b117e0f4462f845308aa286c170830305ee06945108bf9143207240278c6d0d6231525fcc5550eaa194c594c70d0c021f3a130c26118c123e616482c70665098661d8260816702cc1e4831684c3097c5018261070625b462289bb068610b41ca893911f2289c3ed8a190aaa1e1450a80e7066a) (q (ReplayFast.packedGroup 6 0x39de014800d001600240158e670652226c1bb83791126381c44e4e758ff621541e54e738f0a23ba46ac79b11a9398e731800b001a002473788dc9ce318dc2ec4e6f801a002c004879f110a3994736c6371cd705642ed4e6982b2177436383ac9ccb0024006800b1c8d398e732873b1cc5399e1a1834b195e22c2732c0830e72398e46a800d001600243cd88dc9a4f0f441d243ef87de349a589c36116811c6e38d8b129cc300a401381c90b8604d272fc50f0a2215f272ece5b086605a40b3857e9cb705bc0b5857e9cb308a44684e5785ca23e43a94e558466103c1a04e3f9c7e224a70fc02d0056387a729c1f5077a0c52728c22711a1393e14586ca9c9b003400580090be2392e60988ec9c930024005800d11ba391e3ce88789c8b15ec18c4e438306205a720c3331c7f088c4684e3d8342066c1d44e3b8c5a020a71cc0dd034a04ca71bc6f50d1d38d63cc88dc9c6732a446e4e318f0e2382717c223049138b61e08bac9c5712a45bf4e298f3e2372713c1b10ca93896371801a9c4711f423a8aa29c431e644704e1f8da61b8c70ec68f1199386e29e85de9c331bbc1e187b49c2f169c2c54e1583ea19e2709c6fd0df601aa708c0cf064d383e03380650e1138361d7832a9c171aa42764a8f895a12bc5474e0982a6177a703c0e7179938163cd8a709c0715b4275446388c612fa700c56d0ce133663038cd89bff0f0418a4dfd874e0eb415583e89bf70e9c15583ac9bf3062463a4df784161a2a6e7cdcf0ced37d61e281ab086d37ce19a8ddf07ea0982485c58b16c2242c2ef4df1832a072a6f7c41d074937b610586fd0df60c94194817b00d537ae3cf8ab713b537a64a38011001e239a550c1ed1541379e01b880b1bc137961bc8b209bc717c42bf4de18a6206345464ddf866a0b1419b4ddd8946166a6edc0a9062d37662378aa29baf1a9c02584e89bab1a0c34285269ba70044009803a9ba30d7c5d64dcf88d6161a6a6c08d010e35326e6c30108ad372e18087789b9302c43fb4dc7961e299a30dc81f0c3514e633586710a7215c26e2c46b16f934360468d0c9b87024404a866c9b8334cc0f989489b7f11dc2634dbd805200b42c888be9b77024404a86709b7300dc019859a9b6f015c43b4aa786322a9c4044db5875e11526d9c1c108ad17a62f4857c9b6316d46a54daf85860b1c1264dad89261a226d5c363036210d26d4c6e70ea5369e10e86969b4b11946d1c51d093136865b0858e9b3f12a42634d9d900620326cdc783139d366632681850ca9365e2a985170ea1365634a8a689a5b07846964d938946165a6c8c1af02da193a69acd35139d363e2498d889b1b029c2c74d8b95a60c526c4c5a90b0d361e2d6858a9b0b214417587549b071a2c34786a3092d3606249858c9aff1ba43a84d0d81161d52671c08d19c5233e4678d0c9afb15543aa4d7b894211a26b6cd6d0bb135e637a86889aef0aac3654d7591ee1b3a6b9c5f31ae302e42bf4d6f8aaa2ebc0b486529adb066c2ef4d6b8366203c41a4d698ca614443274b6182e6028406943b987722d826b3c0450995359637788f29ac7031c0be4c818b7a352a394c3b5036210ca370c47709990bbe493800f0026004444f410b8be22a34130806f1a7a202c42688950002001437486e10a26145c17787290caa160c685810a830f17c4640409b830e026c0a34d61895229a26afc0dd179935762a584a50995356e0c48183022135660c68607151921ee2fe87fb10f5355e00888929aab004446c4d53813216626a8c4ff0add353e24986909a9b133449a4d4b8926161a6a4c1e51545351e24685869a3f347c1ca8ca89a8b060c3274d43836630aa6a0c5330b2d34ee1308d3b151934fe1308a8d1a2215fc2be847d08ea202405787f29a7b09845468d110afe02d40558d3b901211c43f94d3984c22a3440c87f71012344423841dd83ba0a3a125c047049534de1d88c909a6b0ccc1118a689a67021c045824e9a630b0c16382489a5f098440c8a8d101234442388abd0fed11c6238857c9a5b11ac3474d2b88f619fa694c2830d95349e1d88d25835210ca691c3b91a4302e418b4d1f8f4a29f268ec013001e00f2085c10b0499346e37e868e9a33010c2664d178e3e299a68ac6e50aa61d42689c53d182934462f985ef101515462f785509a1f1bcc02b888c9a1b25344848816977f07cc33d8bbf0631342e110821d151d34262a4864c9a0f098442e45518aa21932682c68d0d120adc1074d03967a15ba680c2e9086133fe0f7831499fb0ba43aa4cfb8d3a1a2a67cc3870f2d33de41080bc99eb284c679c2e9171933c604680890ca5250e4a18013001e004443c41658902001e0038862828b060404d8165028933be36f88f299db06cc3fd883499d717bc23e857c930b285c3018a14930326041b2835d12fd26064c2835f1335241e483835506be265a483c97f06962602309c3b1120d181667586051476184c51546058c0a18245144ceb94aa28e43018a4899d309fc3664ce78a7215042754ce5851a30e2671c5530a9e205a670c59912ea039c4e34cdf89aa136c3bb4cdd8f36231a66dc0d107ba0c9a66cc0e70b39258e4b1898106d2259a4b1c35706aa258a66bc9c70db6270a66ac19b02bd179652a85e51491334e0ca81cc99a31c1403584950d1d333e16b82db03bd33361468a230d95) (ReplayFast.packedGroup 6 0x22ac45388a100be00a4013801d01ba0cc409a8e93034a073c0c78c2b0c9e0e9c54683af1d12344267fc8b309462d0445588b711720d1402f8029004e0cd406e8de1026912ae4598b41115622dc45c83450052009c1f98c471bbe10d406e8e8e843722cc73388c30946232445b88b9068a2d04455830f182622fc255823f071a33fc10d83f3043e0cca10dc8b7117222cc1a28e671186128c46486bd0dc22d9c45388a1003a2a346978d111016086c72f83371d26193267fc029004e181c6158e390b311af61de8cfe895722cc45b88b9068a352445688b7117222cc1a28e671186128c4648c13117e1b845b386bd066a0ccc0748e951ca212aa5bac41f074912ae45388a1003a34bc3038597151e12ac5ba822c9d2b0ef418a8823853610c235ece670946304c2e484c1116e22e44598345118600340058009117e2d9c1ef87b7114e2284016801d00563a4407483311d26165c44d8a8f095e2a340378823112a1a5c35e801b0e1e3a540f688cd0d4e1a3274ac31503ae0ef413d46bd805a00ac3a386ad0e561a3435e88cd03da075a749c5950d322342748c8b7117222cc1a28e671186128c46486e116ce229c450801d066e16642cd86031ab2181c4158819029221a47438e8d0afa117c54884b29d1b229c00e86471a220ef4744cb6d0629398e453801d062e398c2bf4e8781620272741c3af074d37860d281cf0326063c6f04805877e06bc21943df9166399c46184a311922d0445588b711720d1445388a1001a002c00483ed07623a0c47683df0b7a22ec21981af03520c5418b8333066a10c404c8241188e02f4410882704c220140228d5c87bf22dc187806100be0e541ef88b9076222cc1f68e6711862d0445583450052009c21981a51d0e04d2741c8b7117222cc1a283b1062a399c46183ed066607545b386e10946232445388a1001a002c00e800908620a6c6238d2f0c0e165c257889a9bc322dc45c88b3068a0034005800908662d641d78de09ce716b42c64e678012002c0068e2111b9398e1de8d109c431e147104e5985160eb2720c5ad1831128e73184a311c1329616e842889470024006800b1ce6128c6528e8899ab017c006800b001218ac316862519aa020c43c87a70f56231c4428abf85162afa6dec62519a9329625188b7117222cc1fb800d001600245a088ab0b261714652838911260d1472044a3916622dc45c834516ce128c6a4c3f31cb20cca5b3c34516cd128e45b88b911660d146de88bf001a002c0048b4111563a342e186e11176229c45084a310022a3425285970b3614b407484c7099611dc23680451a923a0c18a4d49914e228400e8d2183de3522251c8b7117222cc1a28dbd117e2d044558e8d0b861b8445d88a71142007425187ff1006098425285970b3614b407484c708ee11b440687f3077a07a418a46e1877e3482251c00d001600247418317062a02c445388a1003a128c3f981e503d2011437044a3914e007423684a30afa131c26485111cce011273fc8a1003a0cc40ea8e7e8dc3202c72f86e09d1f069409a4e8d861e22dc5a088ab0b2632941c6823f1d192d661a283ed16b13a3645b88b911660d146de88bf168222ac18788a71142018402f8029004e0034005801d001223741f483c1062e0c5405c8e87026a0694219843716da0fcc1fa889b15da2a34130880b109a17e417686e90f693a1e4598593116e22e41a2800d0016002406e8103032e0cd40ce83ed1bc30e9c4424dbd968222ac2dc8c18994b00a40138009027204f40c88102968322cc65288c90012003400588b711720d1446e8b4111da36f446180e70782229c450801d1bb60c5419a8ddf066e075460c859b158e16d46f088bb1cff37743f94dbd805a00a42d3858896830f045a04ca5801a002c0048ca511660c3c45b8105071e22e41a28027005606c473f8333086a08641708dbc9cff0024005800d116622dc45c83f711c2304c45f8e871ce5393605b8de29c9739344644ca5801a002c0048e7f194a2324006800b00123a1c7254e8b8c062b1a744c77f11c13a1e45980e7116e22e40d88345016e0432742c3bd1bcd329645988b711720d1465280b7062e22dc45c800d00160024741c3c111b93a0637187b49cff1e044774e7d8c122b1a73bc7df0d521e5a733c1ef101522de45b88e11cc71e647314e65805a00ac35086909cc70034005800911b90f361e68e618ff62152724cad90b3136f61358e3e994b0034005800911da16dc6de48b78012002c00688b3116e1dfc46c8785194a392431b863501060af40058009001a1e14461889b1cce39dc44f8cc10c021edc56388ab1cc610b445388a1005a009c006800b003a018c00485990b2e2d1c07580e9066212bc4548a8f101e01bc7308ba910ae225420187a907321cac0eb874703ca07b42b988ad119a1a9c2734e638c02229c450800d0016007400487851136230c19983350452089c07580e9151e165a45bce63116600a4013800d0016002401588b70f9e0fac20a84170efe1e1446c88c30206399c44d823d06660cd411180e7115a22ac1c1826b088204ca45bc00b001200343ed88c911ba22dc3cf88851c9a1e6c4638e7905163992737c4af0d2935163058d449ccb0024005800d11ba39bc0418a9b1cc939ee07585989cf30e9436583af0da61ed245bc00d001600242068e29116d)))) (q (q (ReplayFast.packedGroup 6 0x25842ed85d90c1202842838b971a9221bc28a847f03a6001a698c46b036234c26a4c45f0b2d34c62c780a7021a039c5d140098012374a695c0091c2534760048dec99ff002468e4cd180123342666c009199933960048ce480f3002403c4cad801232b2665c009199501de00480768077002401d407b801201ea01ec009007900fe004803e8e0b00243824c39801230e2511c009144530960048c2495cb0024572406b801201aa55cc009157133561a580e701662b1c19a8ddf0b360cdc6f386931b2d32be2928498983316f40694c138b7a04d2601c51d0a112d061588308954305d40ae48e185520a3a46bc17708ad23561a5831491a30ddc60148cd8f42231a464c61907f61ef2461c6090c9922fe1e087b4917311f423a8aa0915b22ac45688b7117122ee2cd85310b3122e66858a8d04920a7c40548b7844234c434b48b381ca16640c2810c9163091c08748ad8cf222ae0f881e71545229e0f6831891430dc41a0487981ce0432421c6ab0f2d1e5632f84e48b9b0f1c18a455b8c06165a23bc1f30631091625f84e683571eb42be40838782324202fc5430f9d00b62f8857c8057141439886c880531514364402786da0ca200ec8430455002e162800a801b075418a400b857e10c2004c00d0012002c46e801d0f3238c200ec00d0016002402f88d7003a233401388ad1cca1bd446a88dc804f0034004800b113600b44598b41159100760068009001600744548b41116e22e401688b3010610c4170805f11ae11dc10c8e3f004e00ac356826e803b00a40d58b87003906ae0418029168222dc45c802d08620a6c33c401d968222dc45c802d010610c40148477057e10cc02f88a7003a17340b4880b109e06ac17688bf048234aa014cb41005a22cc19988a70052146400e8b41116e22e4016808308620a7c2198169101621d4427805f057e06ac17688bf048a11ec26684c90c96086e295855a80532d0445b88b9005a22cc006800b0012020c218829f0866086c4588029005611dc2e684790a26133412288ad06520df444e810906691736006800b0012020c23b88b711722d04016843308622b2c0d588ec88ef22cc5a0802d066506ae453801d0356202c42780290056086c458832900be1e5423b88b711720afc176823f072616e42e681a9119106ae23b88b7117206bc0d588c90b7222aa2e6c0290056086c458832900be1e5445b88a711420074404880b04c220c442782ed047e09141c981051c8206d46ae88c28107086c458802900563832031c1b1172e018632a852d0ab1017e4688477168200340058009116e22e402f88c91166086c458802d066a00a4015832906560ebc21882e9115a0df444e80e711de169c45f8433020e16bc45d80df03560b9c1998227114e228400e857f0b0214542368aa280bf22dc45c802d11662d0410d88b10052009c015805f075e10c421982e105d206940d888ad11560df4099826b01ba086419c405f843622c4014802b065500b610d88b1005200ac70680090016003445988b711720fb444288dd07ee23841f5805f00c2235c46a872f005a1f5c03187cf1b7a2afa016c00d0012002c45b88b911660fdc470889b00c2235c46e88d5005a233435c878511860fd41f988a7114200744648e4b0f6a38643768aed04c201bc4398809112a06bc39586550d2a12a42ac40638fae30643e7402d805a00ac71b40618e8e003400580090f2a11dc10d88b111ba00b4014802b0652352470f80611c9622ac2e185b906fa22ec45f8b3f119a1adc346406180120034005821b116222cc45b88b907da221446e879d10f21e6c463802900560cac3a383f711c20fac0308063020a32bc66a85cd0e16020c67f86ca81071ce439d8e69010517363ca80290056086c4588329116e0e4c45c88b307ee2384016868d0d4e1e5423b8785182617326a4ce1f0f6932be45b88b91682232472581b10f6a19543a784368f2b11dc10d88b1005200ac3ca832888ef086c45888b7117222cc0168029001a002c004802b08ee0fac1f683f7110a2384657832b075e237472587b51a921b4c70e4d49875e003400580090f6a3a043cd879d0da6235c46388790e5e352431b863501062afc14585d70d99352673c8cff8742176a657c8b7117222cc23b83f711c20024006800b195e1f5c46e801b0c86086c458802900560cac1d788b7117222cc1fb88e107ea0fcc5a088a7114200b4006800b003a00243c28e1f0b1a230c44d87b5117e1e742fd85f915da2a34130880f101620bc44182e70c3a10dc56381b4995f0034005800908ee22cc45b88b907ee23841f588dd19aa1f3c386879b118e1cbc00d8e1f0ea215243334477968211da60cc62b1c752d0610d88b1068632ba255c47d0cee128e28c857c88ef22cc19a80dd043622c445b88b90052009c006800b001200ac19583af0866069409a889d01ce2374004800d00163884477421b9cce230c25188c90436238430488b7117222cc1fb8345001a002c004889b0f7a0ccc349859684371dfc10d43df85d235f210dc21b0012003400583df183223b21efc3df116e22e425188c91166399c4618345043633fc25588a7114200743708b41066e16642cd8e911ab2398c74680b10afa39fc23b8e8506292d0673388c30012003400583df110a22dc45c84a3119222cc1a2821b19fe0fac2558b671682) (ReplayFast.packedGroup 6 0x258404288a507961bbc3768bcb0fb224cc05a880b10ea2b2c03140b5816a15fa1e5c5b1128e17c42098085114a2cfc33c86770f6a11f4150879f0afe2d1405a880b0ff621d442a80630795104e2d88747173e258420987d30efe1fb23e9c41312ba1b8c33b8b03173e25843ea87d30f6a1e7c1d782a1125e1e140488093173e25842068451129e256423587470ce60254047893f1cd2335449186b303e6139c4938937174a12a45b7892a99ab16c44a3808500e601c4452807506ee3ab41778cd512551f4e2098b9f12c21f544ac895d0dc619dc23585b1128e17c449d858f014e1e1476083571745104e4ae86e30cee11ac2d88947173e258475d89590fa624cc2098ebf0be224ec2c780a70f0a3b062d88947127e1e1c49580e7021a191c5634ebf8dc62e7c75f89608fa7253c75d89590b62251c4ae86e30cee2c0c5cf896111c6021445281b106ce2db43e989371d822e5c74086550a5a0f143c3892b1cae338c2a98809031637ca760c36708d616c44a385f112763624003893e8fa716c44a386e3173e25845c38555171a1d4432986550e2e17dc3e987850c1624fa75fc79f0f6a24bc1d78b4a9d7b1c641754ebb973e2fd2734c4a10b62251c039807100ea24fc25f859708ce39a275ccb6d0cf13ade0ea86789d6b38c43964ead812602441b8840708a130160498091011e235418c83af014e114460281329793024c048808f027604f406e8d6717920cd25d2c36b17493a6628c85130ca93a4e0ec82109b871b9c4044b4980e201645a48015051a05725a4c07300b621bc0ad828e8b632f144ae8091012a16c449d8b49126e16d474c86689b7705a42194d67814e0c5c067892696932e7c5a44d0b911e20225a4c96116b62d242d8893b012a02443c387c1129e24ac33484a90b722dbc4904be79b1a0c5a48ec48d12392d262d8893b1b76169c49f8095012219b42da89370c022d225d2c407162916c64ae85b117412e4e048808f00b204f409d809f01b116c62d8894e96870d4419c47d391c6021445285e785ca179a314c6eb05ce1d4a2d8cb4312ba1f4c2d887d712ae024431480951d2619a42e189370bd61edc32184a9168e166c0c5869511c602145f187191a8118a62be8b93129d16c649f85b10c512e4e3e9846b17262e94314c095012224fc3148668974b02440478be70afe166c05380dd02692e4e3e988e30122023c04288a50b62170c49f8937095211b42cb859b0afe03740c58099014e04cc57686991a162a44491837512552d0e3e9810511c602440478085114a36ec6e185c50b8624dc5d28b4312ae15f4235847b08da252c2bf80a7129e12a45a3859b01ba062c04c8787026624ac5c9870d0d362ea41118a910fde15343ff8d6697270d0c4ab86010f0e24ac4a788e3010a22943e783eb17261b4c2968bee97271a2434782630d6d2d0e4a787d31b76170c49b895d17262d0a5d2c95d012a0244749866c9687024c04a87790da62cfc5a1894a97271f4c6dd85c3126e370c2548b928fa71f4c04a8091174a18043364ba5973e25845d28eb09c970d3c7564d418ffa221c30e4be38a6a35023e9ceb11242257432188e3010a2f8c3cc89610fb61f4c499895906ce1e1c49580e7158e377c56688bb031a207e40f8e4a9657010c1b18b2a9d6711ac3444eb197fa24fa757c0d5065514b629685350ea13ab61fb8acc9d57141c2ec4ea985d210da753c0b712413a9604b886e9d470a7c2184ea182b60eaa468c0930122023c0398343026603bc495823d06aa0d441a589231266234449340db825e036a74fc3c906293a7606185ce9d370f0418b4e9980e601c403a86251d213a5e0b38db79b6e1562749c07300e201d42f885eb128e18944a14e918f3a250a734c6010c0639a2747c15b0bbd3a3611e826e9797025404986d30db62f2a744c72f12a52d2e04980911695370e49f86291b853a1622c840d07cd39fe048808f00e239e238ec4010e3a1ef273cc13d0276027c0814e698bb2250a733c0cf0b153996275846309d92c5604980911629398e37d848b0d92150c2344e51880e39440b98a969ca30dac193424b86061dd20f3c33701d2039c19981890d2e12a447c8a8f04c2079c3ff824a9c971eec30e4da39516368a378c79b0be215f455e80b90de21ed2720c28d0d9d38de194832502f638da71fc3251c770f5c1ec806a9c730ca4192868b0d1a05ec2928e37857201aa718c7fd112d2aee36082b7157630e2557c28b155d38861bf83810099387e1ea815302f9387631981570bb5386e3cc89ce9c2715b42da8666970f1bb45c34e0d92560044007801311d119fe4ff89e718422732012c025004619fa446c35d078222fc55e879b062a06ac37086f1854622e428b8057111a1bc26f6c0c901a2057a6f3ce1b0bb5378649080110026003c44e4dd3868a0cca461c5530bde230a6dec1af0be6193a6aec17b01a534c638789aa900f201c19983350446039c4b94b4d92fe26a44cb899b11ea2662403cac9145d179e17388168b9b07d42e6400788d6164c0d881050af2190c3c688e3010a01cc03888a500ea163c2c380a70b9e043408984c101ca038400389430c06165c6158b971a9214542f3847f10ba218c4328807096622b40244007836211ac2c780a7021a03842c9878d020a190c2c385cf09822d342bc88e300e2229403a8d310c82)) (q (ReplayFast.packedGroup 6 0x2d2c1d383a507972d2428387c10bb10bb605b8349062d016602c8c0712b10166039807100ea2d6c177805912420d84176879907962582176c5b100b2001c4a5858f09261e342c58bfb0b9d016602c82ed000e252c5c081ff10de030c5e48007129601641768b8103fe21bc06188d103c201d4039807116b60bbc048808f026603bc4958b9f180a24ca5c0c07500e601c45ad82ef00b2253c2d8894705da001c4a588e30126023c0428b81014e030c4378bcb04ea09ac35086a7043208c44ab8937125615541a58751062e0cdc19983bb078237e25e5c343070624cc1e08d6697030bb45c08bc9870624cc5cfc07500e601c45ad82ef0b62251c4a78007129622fc2c7858b08d6124c2d68937127e12a42638645168d2e064a785b1128e0bb4003894b01260244047813d04ea16b42de86a1127e24dc4ab84a90aaa2e042634b5b85da001c4a5820b16b62de60678b6386fa0ca25adc00712960bb4105894f12422d8c34686a716b52d8e003894b129e24842498b5b926e1e644b087870f0a24ac5f6893e80b3253c2d8894705da001c4a58059002e12345ad85870b1e36242d6893701a6082c34686a112ae15543a8871517ed2d6e003894b091a1e3417685b10b0e163c5ad820b019e1a3435385ce96b7001c4a5848d0b1e161c49f8017129e0bb4039807100b201d406985bd025e24dc25e84a916b61a844ab8c9b12a6240c7484b5b929e0bb4049808f181609ca5a7c37706490bb64918c0712b2253c176892b16fe0bb4495835504462d3c5fd893e969f1284003894b012a023c2548937092613942de83cf96d62482176c7871741001e5cf89610efe001a07bc1db0421018e73083ce800f018c00389210b6201cc038807512ba0bb43a386e30fda2d3c17780f707062edc49140f780ea01cc0388b4f05de018c2d882ed0e8e1fb44ae86e312b2001c4908b9f12c219cc4a38095012602440478ba7081a11441d787b50cf217c40f081f30cee24ec491846b04ea03dc3588e690b7a139207bc00712421e242d6892b01ee2f225a7c0630b620bb43a387ed12ba001c4908b9f12c20de45e78927881a2c52176c06312b22e7c4b089570fb224cc176836516c6248a176c00712422d6c031895712ba0bb43ad89270db6254c3b186cb195601cc038807516c6248c3ce879f128624bc283828d129e2d2443780c1014a03bc5a7892a96c725744ab82ed0d5a25744ab89270db6254c339806305da1d6c65587631b4624dc5ad800712421eb4565893b019e163a5adc06312ae2574176875b173e258449386db12a61d8c3658cab0fb224cc4ac807300e2016c02c807505de0fa41ae83c10f3a1e7c18b8943125e141c1468b4910de2c2449583a707d60cd40538bd2924f2e7c4b080630fb224cc4ac879f125e0bb43ad8763000e16c44a3808500e601c44528075124e0bbc1ae83c10b9a22fc3cd879d0be217d42fb8953062e250c3fd8cab0d96209c283828d1d4a02f2493cb9f12c2018c3ec893312b21e7c49782ed0eb61d8c00389210126023c03987d112560d444a78679169e0784491837d04d61e6c11e895310ab0a3436542ed85da2e7c4b0809501261b4c36d8e890eed0bb65cf8961174625645cf896100c61f644998007124216c44a3835110aa1ed42f8867705da24ea42acb9f12c2018c3ec893312b20d441e0892710aa2d6c4914855800e2484049808f06fa2f6c13a406392b22e7c4b0895d16c62154031893296b7253c5a7c2230d32088c34b8533173e25844718085114a079c5ad4063973e2584031892306ca238c042807300e2229403a879d12861f44495894f04461a5c34c83330e1a14cc1f587cf03ce2d3a031c06306a21f444954063800e24841be85b1128e018c0498091011e19e40f0826b04321f44495833701ba04cc05380cf1bc624ea5b1c5b1128e2574031800712422e7c4b0808500e601c4452807505de2d8c5e58933078219e445f81f50be217d42fb80570ff619dc18b893b10c6209c23580a7017a162400180990b5a11fc5bc893e97972e7c4b0807500e601c4177895d000e248466a83831796248a66ac0930122016c02c8e8508b52f2e0318bb696df16f42c547d1973e2e12209c37d0b7a033c61842ed88d6359c2c74063973e25843718bcb12ad01763718bb6800f018c5cf896100ba104c4ab82ed0fb21f444ac85b1128e24cc33d8367000e2d6a176c95d173e25845e5867880bb25742098957173e2584471808500e601c4452807505da24cc3ec8bcb00ba19dc5b782ef03e607d40f689230d561ab44ac893706c22e1c23780b30f3e202449787ef16960ebc6ed4b6f92ba2e7c4b082ed1266104c4ab87d910ab2f3c3e9c3d116950bb60f08413129e04145cf89610b62251c4718085085a06c43c287870efe24fc495834f01ce04345b680a70fa6249c194832b07260ebc11f8433086e0bb416083f5109a1f5613084af19b11f4e2d88947173e25843c2877f12b21e1c495834f127e018c3e980070ced1f4e2098957173e25844ae8bcb0fa225642d8894706ce1bb437781b1010a22940f983c101661f4a176c433086e0b0417647d3886610dc40582c1109e0bb21e5c79f125e01d4039807105de029c5b08317075e0f041d3840d1265018e031895c80bb2e7c4b08673012a024c3bd872f00b9018e49d85b1128e17c42098957173e) (q (ReplayFast.packedGroup 6 0x35ae46e8d678f322392698ccd914fa33fe3ce8a4899b31e643d18a4699ab29d43cc8a7699931b3c36482d7051d32ae56e8982984b0b9c6d44c11800e004400780131109302e3e486c8980f0fb4602c35117dd2ff616a828e90870e143ef884297f70064281829097ef001c27f806b17eb05342ed4bf190161fcc057814101392f5e0ff8cce97a706845e7c1990bb52f2e0a983aa978b0a1436546f18d5a1bc25d3c71907952e965768bee973f2e7c4cc4ba38446089c0fb4b9f8f3e26c25c9c3c305ce10c25c2c3c51b761ed2596c8091cae098258ac1c90cdd2c1e02585ca951f0a9c182495d800e197c0e38a230ef1255e4ab89b092b30ad41d249578f3226ca4a9c0070a0e13fc0a9815b00d62aec03c494f8ada1704333494b8f3626aa4a3c9e313ba01744c1493f93ba07cc4c1493b8f3e24de4f186e313b924ce3cf89d08e530d3c1f68728925f1e74521492b88f62fc2004c007001e0022348ca1d13521a445264927935a34c44d44923830e28642f58a3a92431764471c5370a3615ca470c3e30bb122e60bd83e891571eac52347a78f4e291a452c0070022004c00788dc8fe312fc3e9c4e909d6148424e47d18f36296239fc1e116051cf602582748de3012c13946bd85b6016e003805a8d2339344b944478626111a2d8c6df1c29160e003817300d513d639e80810e7d111e01086f08047008c45543cf804622e21e5c037151d0dc627a8e6286c702246b5435986b21af20eec545199102561b88e5481270b4c0ee409183b62382047c0070022003c009889a810b1e7c4ea4075800e0044007801311d501c60038b0680b7004467f405994fa30fc51b400780b210b402d8363126e001c4a58b9f0d461a9c34f8959124626044ab894f05d20f2c3e8892b044609240f0868f08d6124c26d807080e711ac2c0407180b201d4039807100b60bbc49d842d071a16045c98ea680b3016475d895880b30d8c49b80071296021449186a700b224ec1e583ce80b30214491893312ba16c44a3800712960d8c49b86a700ea01cc038805b05de024c048808f00b217c436980950fa624ac2c18921070609d413981e104320c64053844718dd160e03a807300e2016c1778007129602dc5d8858303c211ac34847d380ea01cc038805b05de1e7c497800712960d8c49b86a70126023c1b88b2d1d5902562d889470be201d4039807100b60bbc2bc800712960d8c49b86a7012a023c1a1836112422e4c2d98e690fe215f2042c085173d0f3e1b18937000e36b44a54085978a02144ae410b8c0e165a042c00712960d8c49b869f12ae01d4039807100b60bbc1af894f0f0e24ac11183370666062447180850f3e042a190c4930b1d042e63a8adc80b7016c75d89590216248c190836512650c8675d895900b6042c4918355174a24aa085c05b06860d8c49b80071296024c047820b0d4e09d202dcba31266001c4a58363126e02440478b9f0d4e1a7c4918957129e016c5e5893b12ba2e944958223021624842d983790fa5042e56e80590dd616c44a385f111c6021445287170e321d243268655030a06b4085405b974624cc5cf800712960d8c49b869f12ae2f144a7807300b62e9c386870f12a60f2c36583cf09261a3c102828f081a2c54190858e879f24fc5d3870d174624cc5cf800712960d8c49b869f12ae2f144a7870f12a60f2c36586a712462e944958223124e0de41e74927800e252c1b1893700e6016c493828f040a2e1434784db1cfd2e9e5d18933173e001c4a58363126e253c3538923174a2b744954ba5974a2e9a5cfcb9f12b92f2e1b18937000e363c4a54bc9814e0c9a5d1c7d1125616c44a3800712960d8c49b895d00b21b4c4a78b9f0d4e1a7c491895705d2088c12481e10d1e11ac249802d12752e860d88878973f01643698363126e001c4a58689173e124c49d4b9f800e252c2d8894700b22e462f886d3171f3acc2be4b85802a08146124b8187822dce1a2831486c73ac44ae8ba1129e12a434c800712960d8c04983cb012a2e443bb86a1124630444a74b5b87ee2d2e1118dd286c70d8c5e24b49894e2a321b1c94f12ae16c44a3855506c611ac3c28d9f127d25860d48b7290df0d746ff4363800e252c43783cb0d11093e0218363049d234647b83a490df001c4a58bfd127e21bc4ac869d12ae253c5fa84a9161d21be003894b10de0f2c347486f8b62251c5a4878d09821adc4a78bfd127e001c4a5820b11a22d2c4378960969701d4039807117ae0bba468cbfd127e253c5a4800712961e3426086b70416098c0f088d112c22e8c03a807300e20bbc049809111aa0ebc4ae8ae9078224bc499840d08a12d265fe893f129e12a4003894b0d422d244958b7f12452d265fe893f129e2e14468c5b1128e21be3048b4687971b4c1e547d3888e04ea1e5c95d00b3016449d85b1128e17c4039807100ea21bc468879d0f6a1e6c3cf8943075e254c4978ba10fa610341d283cb152d234646885b1128e24cc4378059127617c43cc87b512c20ebc2d889470be2001c4a5857f014e0cac0f0820b12461e1c4a7892b04460924217833291a316c44a3893310de016449d85f1000e252c1a187b5075e0c94105892306ca0d345c7895890df2f3c03a807300e20bbc2d8894700b224ec2f8807300e201d43cc879b0f3a25844a98943117e1ed449983af081a) (ReplayFast.packedGroup 6 0x29bc4c989cd14ce3de63878adc9ee71a7465489ac9d5b126c54c846b1d5a3dca7bbcecb1eeb0dac1924f7380fe006400a846b0bba05740338171092e136c26b86691eaa3dc66548f4f8f4a279a7a6cb471461292e5258a1a9e97126c03f83e3002a006424e806702ba1e3c23585dd1d5b188c2a286c91ead1e3e31a85dc893702043c78de70746126c34286a11d59126e3c7801908d6126c35484990a3a390454c8f4a971719ec65b89ab03e6263224dc49b0f1e11ac5c58f4f0a7a3d327a1c7991e8510f621f843d0ef13da61bc8e109e9f1e3c24d8b8b0bb214142358f4a9e6f1e644c94b8b9bce054c03f80190c6a2a6427b85370932136c26f86ad0f0a2e2c5ddc7d70ccd2e2e20e806b081a073c2c58bbb1cf22d841008e3e89371e3c00c8b8b0d521a7424d4b8b8f1e00642358f690d3e125c28e8e411ee22e2c300862f0c463d547b78e05197328445a38a3697171e3c7b48f7100321a7c24b851d1c82148403386a10d0a020400a83eb08d63d3c2ee8f3707460e7c386875b03be32e411d8407171619b40d28f731c0a3d0a7b9ca7b14fa28044d989811de92e2e10c8f5517163dba7aacf5514f93dc634f86350e6a3d3c79b4f698f1e006424e83e3093601a429086ad1ed13dae7b589b29edf1e645334f659eca29f27b4c5d90c5e188c31a85451ed13db633d8a5c9ed726545ce8a5e9ed302047b384070f153d9e18287e90ef10cf60ef833d0f153d964ca8a5f197a3cd65db89b29973020403f8325065603546f2836f08511e3e040878f1bce0e8c65c86850d4a3cd275dc37f1d753d8e1bf83249ec329744c98b9d13613d7e53e8a370c12294a7aec99514be01744d94f5b94ee28cc3048a5097172e2c34d8a0d095228c27a8cf5114713d665088a371ea72d1c5334f5194262d1c5344f358f0608ec0ef4ead83be0cf411d4e058f3238123c7cf3500fe32e4342878f1bce124c24a83a3073e054c0ef806b1d5a3c6415d82fd0d6d1e3e79a846b0f1e14f43118e411ead1e3e65c8f3508d63d4426d84cf09ae3d4c282878f1eaf3d143cc8f5594aa00b45134f539c8213d42a34f519e9e3cd400c84971e6e147472084f49e9f1a1404080190f1217642ed84f70746125c0ef86a704751e3e3338669088a1e3a65ccf351e9e14142358cb91e653d3e79a846b1e9b39047a5ccb91e89292e2f88a4a9e931e6452f4f47864a0cac1be80d49e8b29f47a1c7a114dd32e63cc8cb89e8328b45198b7714613cd63bf8f349e7f1e6c5304f359e6a1a1479f8de7092612541d1839f02a61adc0ef806b04ae0aea79fcf350d0a18d420e80811e7e1a9c11d81df0746176a79fc019092e14742ec49ad94ea28dc5088a67193629ba4cec9a9134226b44d58c9b13393cf64a589b09e770d745644f398f3629b279bc019092e147429084bb0a8d3cd679a839f1bcd3cd631a86b30d6223846f3848f0746054c03581fb0576095c0ef4f3394ea29bc5bb8a5c9e6329b4797c79b14f11e3e3c787e69e5b054c0bd83aa9e57003c3cf88849e532a441994f2782a6176c3198f229e4b1e645754f2395d63c863cc88a49e3f01ac27f8cca9e3b1b2c37b8a231e3737e45e54f1985b210a278bc1970146040a58ac7e316293c563108a389e270ff41ff8a8c834f069c327818b02213bae11087230d2d2bae0088eea83cf088c34b853303ce0cdc19988f9096206245754f119bce30542ef4f0f8ef21dcc16582a70d420c12786cccb1446368a785c48309ce146c2344ecf80d63b2c7674f0980fa01fc3a04f078b5a399a782c20706593c0e42682ea9e0321642024eff82ce0d8a739c0cf1ce534061b28d009dfb0f8c2734efb8b1e04642c34ef985ee09aa77bc5070d913bd61e084329ddb3ba47764ef390d22032778c407074d3bbe16787789ddb06842a282dd1dd7003c00988e49dd315140d082dd00213b9e3bd877305660c12772c83b10193b8e2838cc88993004c007801111dd086e264821b09993b861398271055e0c2276fc06b092a161a76eca111db71e6c5064ed986d23b5e021810e9dab0abc1834ed38b72162a768c4b90b492fde3138bf69b7f397c6df4ecf81960c9a766c76d0ec60aea765c3dd07b601aa764c5db0bb2054c763c4ff00d53b16762896b06a2259a762c36706ae26da761c97506ce27e26f8c6711be2199a760c1ff0d193afe1748daa9d7707f41924eb3809a1392144c28900213ac60d284329d5b08c435b4ea78ed619aa752c3d507a601aa751c79d14513a461928bbb06553a26519870f145d3a161528ea290470a844114e7f85020e92734c3430652241a55dc0c316dd001e0038aba9c43001c7104e37800e38da71fc0071c7d38e60038e389a57001c6954d1d800e3472668c00719a133360038ccc99cb001c6724ccb800e332a008c0070021003e003800e8027001c0094705800e1c1261cc0071871288e0038a2295cb001c572404d800e0132027c007009d01ae003806a9573001c55c4e63862a0c6433d816b0a2e2032730c1f50cf20a9418a4e558f4629f271dc2b504290d6e1ad8dda9aab001c0098d54982f001c31a8637182d37fe003820b1bee1a342928e369bf3001c71d48318afe193c6a98167020e06cc05d881b106136de3268d911b6d355e00380131aad36ee10583289b53027c07d4aab83422aaa6cfc4a70a96132a6c7c3f70f79))))) (q (q (q (ReplayFast.packedGroup 6 0xbec3bc501f8c6a18dc7ce501d801e05727ebc9e714f2264c4e689ff06aa0fb47eb501b943e00b45274b0d961a28da38fc3ed13e91c4638f87150e22298238fca630e3e29aa80cc6230a8d405e00d8bdd113140563bf849a89331a7435484989fb711943678f7315160e8c2f081a11fb5404e2be8a1b14422ddc50f501194ea403e3cd8a6aa01b107c31a8012a0170a1436750098afa289a803ca5f14ee2f7453e408394aa280453e89b3010625f2802c6a10d5a1262801c2850935400636785051e493ffe33d88989ffb28dc4d889cd1ff730dc4bd4c458c6a1ce46224ff999463ccc3cd867714b13fde142872f0d953fd67b982850d961b3c28287429fe728e47f8c799146d3fbe2be88ec9fdb1e6c4fc4feb9952279a7efc79f1fbd3fa61aa8ac89fcf26cc7f2cb4512f93f8e7ef879f04ad3ea603c8fa89fc30cac192836f01a93f7e2be89d49fbb077c03c4fdb8a8a004a636c28318da00427ecc3bb076a266a7ebc9cd14ce2b244c94fd58f3e27927e9c79f13b93f1676583269ddf0b747774fbb8fbe372a7cec8a50026004400788c7196e2262213c57d1435095e2be8a2483bb095c7ce81dd084e1a147b98fbb091a2f4c2228fc51f6a35aa7e2c4451ee62b4476485db00f60a141cf86cb05761d7c3a144458f9611127ddcf9d084e3dcc0ee82571f8a3f4c0d08fb51f76121c6b54fbb9fa606847ce8f731f8a3eb47dd4fd39f8a3e740ee82571d563f465688d6a9f8b1f2c0ee8421081a10747ce84271ee61a1412b83eb1d562b442ec807b11d623a427f8fad1b061a9c0478d55112636ae1a88ac8923337e419544279b56109c5e981dd12323f147da8f9d04ae3f442428d6a9fa32f4c6d28fbb8d9215147908eec9b57109c5e981dd12323f147da8f9d04ae11ac3e287cd0c6a189454586c91f2213fc6d284db1b553d765ee801a9b57229444c83eb1b56162a714c7991acf3d7453b491997a607747ce82571d562b4403c807b114a359c7ce81dd088b3b2414287c90d95109e0ee8f9d04ae0f8c2138e8f0bb2111436487cd1dda15140098e34888b0b74545807883bb2464222848d04ae2f4c7ce8f731f7607740078e2918213eee7b98fbb1f9f38a444244459f3a3dcc12b84450342077445281a11f9b1e7c6084fa9801e004c47686251f5111167ce89191ee6095c2358eab1c66136c26b86a70d462f3c2228fbb9916003a222c3eb11da237403d8885112623642be85f11bd219a433381a5088a23ac1da8365086538ce7d68fbb092d368e75588ed00f611ac2ec85db1f5a057426d84d702e219a47d449199f8a095c7ce891917a63f1c719800f1bce15143098f571b4538ce12b8f9d12322f4c7e68fcf090a38ca7e7cda50bbe05740328cc89f9b3f147ce8bd31f972a6c7e4cc110f3e22926d5c0131bd2003c33d86770dc6006c3bc86ad05c2224c0f982ef1cce034444e806b1b56372c03a4da39b461b227e3c5d90bb636943098f569f8b3dcc7ce4fc394f63f063cc8a789f7f3dc47cf4fbd93ba3ee63cf8a5c92330f8c2138fb9123207742ec491987c624642ef4fbb80d233227dcc2dd0d913e767ce87a89f6f2b447cc85d89f6b003c29e8e8e9f6722946f4802d11d93ec64f2879f14f13ebe3cf89de824304841354fad8a3a119424b4fab9d960caa7d4c02d1bd13e9e53886d714ed3e9666e88dc9f47275c563896893d727bc4f589f7193627ea7d0c8dd11da00b44734f9f9a3e27a27cec2571e22056c7cc8bd30936107c54c80131f3733744524f99982a119403d493f927e26627cbc9cf069626ca7cacb2514d1345e68b8a6e9f270df41934f9189ae14842b74f4d941a3d345304f8f801e006a7c6c6e11a1d2a1654289cb068a27f2542ca7f15092466009800f123212727c3c1e104d5184e0508292893f279c4d889ff0c26264a19ec4d70a42127a12bc25717a600447b9833c9efb27d41e089a6867b0cf412b8bd31ef90cf612b8bd300220b54038833d0d0a077a7c0ccc71359328e6518f8714b90cf67b9807d067a006400a8f1102ba0a4c0338f5709310cf612b8019067a3e043428f851f1600440ac81a10bba305427f828d092e1b2c34f87429f170b647c4c28703bd3e1620f842100213e0619e825707c63e147c04f8794de1b5453a4f858342004420f8f839c82126a7c0ce410bba05647bec011083e126e7028f44867b095c24d8685067a30547b9801103423dcc5e780109ee70b7416a86ca867b0cf47be81a11ee534d64ca8a7b13660d7c69a89949efb17740a68f73802201c416a81de8937006424e83e300ce0cf2215c7e30ef10cf619e8427834206642ee433d802a05742ef42578936109c12b84db00fe00546f3858b052705cc0ae425780fe126c0408257002a3df4342842b0c5e14f42a286c91ee6379c19e815d00ca0a4a215cc8b00fe020421580151bce05743c1878900ca0a4c19e4f7d80fe126c00c80150932019c0ae8de684af109c24d808100fe005431a8a9b0bb2379c27b815d00ca05cc0ba81710526095c7abc4db0b153d2e33b89dc84af006424c86851e961dfc35b81df0f0e1f0c12d825708b610927a5c6a11d5b077c3c3823a884f126c040807f003211ac7a58ead09ee141429b853d092e136c353869f1efa109c7ab8667088a19a23d4ccc713ce1ea45374f7f827204ec0bb80d89efb1e1c6638f7b94ea) (ReplayFast.packedGroup 6 0x17624c3c12103ba42d474789870d3a1dfc85d4f899f1200424c3c6850242077485a8e8f130e1a7c24b80671d5e42fc24d8e8f1c8235aa757c3d11bca3aba85fc4df0d3e125c290868502423a3c23585d90f8e18d43e08fa90ef23c3c00882cd03bd2eee3128bbaa17b1cbc78f49878242077485a8e8f130e42ee24d90b79c8201ec7f0c6c920aa1d0a4c3c12103ba42d47478fe1092e019c290846b0f0a12ec85b89872173406c3cd8fde930f311482a8e4100ee261a85bc1dd216a3a3c35b86851e8e317c23586250bba19a40ac83a103961b3c5b180a7216e1e6c2c08a24a16f160450f4fe18d0a1a9c2488df912320e941d381530b063f8414282811126231c44d801b1ef223a285ac51d07c637e434283a5074e24640ad8583050a0a047cc40fda13203f2859d02f0b1542c65338a751326273438a8adc824304847df50afa05e3c4460a807f0c252ed682a8ac5176923d64f48a69132a280447a89ce82431dfc09049478f3e251c4cc5075a0ea28da856ca750be22942831d06314cd42ae195832507020352854c7871fad429e03b8fc8a14b1e7c4c189df15ba26d2851c6210bb142862dc8e66a13f05a421b501ba03629ba84ec05b00120d025a7cecb169d028e051803aa137279c4ed85f113a942660cf81970bb9196632c8657212f3c3c36550958f4a1e644f35093819a162a848c0cd1da52b162828ac4a11f0bcc15d508d85123f72014c5050051422e4d9835d140142261b6832487cf0ac41f350878c8a1d52842ccb10bb104860908fbea107141431185d89fbb1b2c35e8fdd0e8541fe2ed85df0c6a305282dc04f071e09aa4b9ca2f158e25ca82cc755053e1d42738ca671c6728dc5928a109943053403544cf8f3e275a090c1210c6e133c26f8ca100fa01fc342846b1ce2176c28e818f02ae410403b870d0d8e1e143df81df1d5a086435385710cda38cc7efca7514a6299c51b8bf3142138ce3cf89d313be275c254869a9b472c944eb4ca18c6e01fc4decc150bb1137e31b807f1ce2176c28e8c150e5e4102090c4cf09be125409086250bb61ea454d8e331373003c0a8904d00d5099e4dc89c9138a271c64d89bc82471cbc3e74121899e137c24984950d0a07743d48a9b1b461e145ea86b70246099c007873b209a416c17b86cb00d6162c65081510241099e0ee84cf0d0a137c24987a91b461e1c3c28bd50d6e048c54d846b0206099c2ed87c720723ece00d88e711de22a45f9889a84cf184c0ae858b02ea05c413385ce82472a6c3f68e33001e1cec826905b0d961f3c049858b1146175c090c5cf024604840524e33a0b23f226d1c4df0f522a6c7c884cf0d0a1cbc81c86cb1b46176c3e087791e1e0c0417d828e9b471cbc365903920fa41fc6684b1982ea2c62133c3830266099c22844df89be18942678da30f51261e0088fb289bf133c0ee846b0f0a1ea454d8e3309b6137c35384910f0e2f546d186010f821f1c2eb90390d963ea4007904d059601ac7ef88d7014a037466181c31cf20d0c4c390778b3228da46bc17b11ad261e30080dd20ee28744dd8bcd130d41de2cc9076a10303147d54da3953638cc24885db1b461efc81c86cb20fa01ac83fd04d203941f6032815100f20a3a83dccf112893f7e7ef8fd6932327944c88a6513fa23d44e54fdf810a41e42f88fdea0f31e7c4ed5077805a28aa83aca2b0be228526d1ca9b03ba1f3c39d800f0022368c4524bd597aa1762719cfad1c6641540084fa98c6a3ea446e507388a6115c1c18c4ea0e3305482386350f9d41be33d86770dce3b9677281f6a0cb41944dd506d8b0205b42be506b947241a64e78ac712f93e8e7d189b4a0cf027c01d506587da27b24b5cac712d5418e2f88a4ca0bf0ddc194505ba0aa13fc81c86cb04fe40da82ac6c905ae1b3a7a5c34b06c2259a267c4cf1f7d2a3e13f906100f1133e54787a90d62136c26784d7188a3d2c31b9055091e11ac2c5905b20be01aa830c22f03bd417e235904d202d41764e189a706960c5a80bc00f202d416e063901720b31cec82bd03900f1405e4528011202d415624e83e300ce01a42ef8cbb002a3322829c1fb03bd414660981390706073a49dc93b0f69413e3cf89e2a09b1cec13f86caa08b055c03b503d8d2e3eba7a5c7a90bb617648228a8f0d62136c470848f08d6162c7e3903d0b06028438686c700ee07ec0ef82191e961a5c5334f4b92761e7c7a54f33994611ac1f185d90c4a404c79986771495412e1038324a0931f9c336818f0395098e19382630655411e29f8c14a08b2a3c359504392f6166407389cc951f2a3c7df503985121b2a7b3cd6d09fe01f482085db033e189c05290391ecd41060a68157207201aa81fcfd9114940de035828f018e01e2817c5d9205e177a7ecc00f1aae30446aa82ef11323f646e84a8f8f521cbc0ee8a9b206e135c54787d90f9e372c3bc863705f61b2c008828e951f40dc35684d709b61ea439786c90d9613fc1f1858b207a1f043bc82cb151d40f62ed8fc70b06028481ccd2900ed221644d88eb1126221446c88e906a240e281dc613065540e61f68ac8a06f409c81ac6010c6240ce7ac879f2063274c4eb8b4713bd40be0cd8612a05b1ad41b6802704a60d02815ca7f150a265a814c4db09ae199a66bc9c319ae19da813cda50bb140964f383f113fd408e0f989b0a043)) (q (ReplayFast.packedGroup 6 0x4840ee8fdd0cb21a145ce846b213a14747b39021200243125cec6590d0a077409084df1fba3d9c2358b9d1d1e43125cec1dd02423c9c7ee468583ba048426f8fdd1ece1a145ce90050a3a3a3c2ef83a10d9a1cbc6b54b9d8d0a077409084df1fba3d9c32c80fd0d6a135c5ce4f679c82175c44e4b9d88d6427428e8f6720022e727b3d09d0bae0eb4142828b0d8e01ac1ea817b173a3d9c7da468589be04840ee8c6b1fba137c09081dd216a1cbc79386c88cb33f7426f812103ba11ac3428ac50cb21a843538fb3213a147484e85d7113a3ea4810d09d0bae22741d68285051601ac0bd8d6b20423ed27d9d0bb20be3ea6318862520023eca32cc6851fba137c09081dd0cb23ea434f909721770a3463e81dea12f2b1484b90b59e4e42b67478d6aa12f1cbc31b863120021b2481c88ef1136224c45485d709522c245bf88e89f53137c32c8ac50d0a3f7409081dd08d61adc2498fa920bf3f84793c5d7074d19667ee84df0242077482f869f212e427428e85d71f5a227484e85d7075a1964142819f00ee01ac0bd80a48cb342742eb8ac5075a0a1414586c700d63ed41ea8f2702f632b432c858aa13b177c1d086cea12f2b14090872f0c4a1b2c7c882851e3e1f041ea9096a0bf1a147ee84df0242077423586b709b6135c2498491158a3ea47f085d7113a2b141d68285051601ac1ea8f2702f205ec3f38671195a1904810c19f01493ea631b900120423ea2800c63702b62afc7da4fdd89be04840ee846b0bb2176c764851d0a0a0a14800905f200a0e94142815915a20ad47ee8159155e405a82fd00101fa137c0908ec9050a176c0ac85d90a0a077423583a515a20ad45ce902199ca333c0084b9d913e22645ce8892a003137c090868520021a8435385d90a0a176c0ac8ec9050a1b2c35e870d15a22a3c8298fdd011e22a43c28b2511dd400626f81210bb214142ed81591d920a1436586bd0d0a2b442358fff11ba4004249869f11da3f7401687bf2052239a800c0790d961adc39790009ff308bc16f4fa58c02261e5a38a3889bf126c7d289870242077483f81591ff2137c3568da51532004439b8287045e0be416f44df9ff204847d2898701fa077435a84d709be41fc0a9846b203e1cdc14383a5075e25641f482f505be08d4801cf610f36408a4acc7370fb2408226fc12103ba3e0c140895909bd3fe64c3846b1ff13e960908fb71a263a3c46390030242261c7db8d131d1e01e4235901e9a9b26ac50f8b1312e9261e3428fa51a9a1a8424d84df8242137c82f86350c4a1f047c88986a0bf17647c18c15050202047564d4d9a9a126a7c1c5d90bb614740a9806a9a9b04847d2868501fa0774235907f0f0e05646a685d90c6a18947c48011045e1adc2498f831ef5353683f81530f0a1e1c0e986850ce611ac28e8c1500d60204294829705023ffc75683a5043208fc35383af07a6099c798902b133a0cdc46a8033066607e40c488371a9a09841f982c90d2e27da7d2c1211f6e344c7478fa4a05b19ec33b86db1e49408e5368a59135626344e381f311a9400e3d088e49fff0a040ef4f838f36406a129c25305bd3c9681189929d531f8c6254e7fa15a2882668d0c9003531ee03583d31cfd309e53589f91d52263244ec28d07590cf66fc8c7b123103f607e8791067a162c0648cd1024203f444e81dd184e409c3bf8781195a03f4090833d113a07742c58c271b4a1dfc7c14c27819203443bf8c2699a30cf407e85b70b16032406881dd0efe048444e8c271b4a4302613c48f1bf201ac73f8d6a913b1a1424a87931c7d03f6090833d08d6309c26d858519a236948138e8f01fa22725b1c3d11ed1227630086b5113a2d8c0f081fd1ffd2d8e35a8b630b9e18c424d489d9c82226446e88e70cf6078482f8b630cee23ac44e87ad172d03f60ee833d0242309c26d858519a2169c8508da51d1e03f4816902721763e0c30088a9113a226c47488ef01ce30ba668c685092a2462613d003067a162c06480d1024207742358c2719a24274034851d1ada42d403c889911ba01ec65b88c7217a3c9285ac121067a11ac0ee8e670b160344064900319a2427428e848f009e1ad46b68c27219a390454c849aa13b37e403583a505020a1444c88dd196e231a668cc270d0a12546688df92169309e2358c270d62123c8628df91cfe01aa613c493092a37e403583a5050a0a0445488dd11ce226c00d8c27118d400e19e812103ba162c86180c91cce432c8018da50d6a013c8138d6d2146180431190cd115201e444e889b11de30bc07388e906da4272866c1fd00220a1c11782f9074a0c7c13550038b16432c06884d7091e2eec6fc806b20060e92865d0c301920344358848f1bf201ac1d28285050235ac3128fb6a187032406884951bf201ac85ac3a5050a0a047d2433d8242077485a833d09b6432c86187910b91432e2cf85d8a193326c46350c78be2287a7d0c7d114b90cf609081dd216a3a3c23590c31f42390419e849a930f00447c48ccf059a1de219ec98703ba048485a846b1d1e430c8638fa1067a2a6426f85d92196078486450cb8cf6109a864c0110e6e3e241668a4b8f821de2213ca5d1496109a863c9870242077485a8e8f08d643147208f330935431603c807b00ee405a861c12103ba42d474790bb21833e0c6b550bf82b2189c2ee50bb8c4a) (q (ReplayFast.packedGroup 6 0x188433350f18bb615b42da8e130e3e1d8c0c7817101fa072c27281250b11169e2d38586a19f12dc01f4f3b89f601e2763c0c90b1d390e31385da9c7b18842d785a49aab1b4c37586e90d1e202c0ff820902c63b1c6644a898b7a2a2268ec20b1a3a1a3a340c6d315a507be0f786811f3d34d6068858e8d0307bc7b8411183160614088451193060d544da42378d0203f20f7c2370da6355424d86fb1a561bf40b181531a6a07bc78a8e3d0d4e3cec1d78fc31302433c4af88df123629a453e8995140226cc53b87b518120ba468085110ea610dc1ac82c90e2e390a867c79914ce264c4ff8a7505d21c543a94e3d8f1238f45348a1314723b243008b469e2b3a947784e3d8f32299c53a8715219d34d60a98df91e7507be11b849b1a561bf437d8d550d0238f4353815302c61b4c8738f1521de257c46f891b14fa26545008d351366273c53b82e907822dcc60483f507e61d4c0f7852f0a22205a873cea51e7743c42ef4f15a1ce1e644e68f3b07ee27fa71ecfc302a63c547528ec90bbe1b142828f271c7a102479150f18d8a0eaa78ac6d3205643bc5348a7d142628044d983c1117e3b243008be7144e17c45a38f15156d43be87686011d9143b666a879914ce27344ff87151b1d439e53e8a01117e26ca6eacdd50bb9438e2cf8586a0930f4c54e4dd58fce199c2e190489aab08dc37a849a9533114c22b81c30721157e2af8a109407108420e841f001e2a623c7c15307d11a467a6869121ce1e6c874455f940617c450342398d3e1a8411b80fd0d1e157c1028239083e1074210878f185b3ed4568478f8a02355211cc0fd0d1e157c102820d0d3e08dc3c78df907a230b43b5852704721f042ed42399bf213dc102815b02b20e8411c4c2d846e37541d68c2d0a36177a6eac15b02b20e8428082398f0e1a7c35082391aaa1cdc03c82df09f61dbc6ea4d55802638340478d5711521e1471588ee8f1f43041d2815b02a60a44280806b00f213ec23487850979157e07e868f0d4208dc47b8d55041e157c3c787d92172054c3e183ac8f1f083c00a88f721c6107c20e840d073e2a64182878f0e6a14dc3bc50e383b20eb40a9815921724394008863521c5439639b82fb05bd157e872855e9aab1a8447b8237056a080c7508def0a020e9454cc3eb083e10846aa45018a022a626aace0d011e35547f48d56a1d7004414850e9942212a451b50e78f36299c4c98b7f139943963e183a4a1c71cd43e7455f87560e940a9841f081a3e1403583050e6a157c3bc50df8d421d6c47b86caa1bb106c20c8010a0bf0eb416f81590021408610782b511a108de07e82370936437c82f90dd11ca2b4401490211ee6068457550e19bf20e9a86fce41051a436c27f85050d96080c035874302a63dcc44e505f893608dc86f802920423dcc0d08f20a04300a47f0850709fe408482f50df893608dc07e8cd50f32299c38a86970432437456888dd051a077c1018ec8a1bb141c23486c90a863f8286dce41051a077c28286cb05b61d0a86cc4b708d1435e2ed85d902a613ec0354c198b1e30642c34a95952a01ea86ac3d318fa3ffa868c667089a19a2864c66d09c219aa348c69114cd08de34f849b0056433411b8aeb14d2284c18e86010c66261a18ec02b219a39ac5754237a192126c86686a101fa43543478205046e43440d0819f0c662aac18e83410f153b3e1bc8ecea1ab433401589130d9e175c79081a1075943268648fc0a1a7003c6aa50c9893603f4864868f041a3b22868d0cd00563c82864c49b0d3e1a8407e90c90d1e23dc365870d219f1e6473850cd8e66393a227cf73089d43267b786a101fa4322865c7991421432601587890d1e241c0f088f70f321b2c4c989b1139a1ccc11188d5114a0ccc1d7815907d60ea2863c36912f5430e2c3858f019e173a0f2c1e5043a075a280c50100f53c3e2808012985b30b478750c1874e0eac16a8290a177372c0354f3b94ce264c53c89ff139a3cec4d850b9856a0fa285ac01302b2178284bc7370f9d423e22a82b108b137366e6806aa11b37e48554fef80223fba81dc57d143d40162b290189fbb0ac416f4fb38e5e2a2a7d4c4c9164a22a27c8c22f20a53d9e01f803b0b493cce8278a749e4f3a941d44ea78c46189c00949eb93d627e25f0d0c7149d2e761e8837b03b9292e3cc90b083bb0e94165845281fb077407e8465024240520eec0fd08ca07742ec4791954240ea38fcea70cd11a1615d8ecd0ede19b232cc71f13b9077607e846503ba04843d4442785ee114412d82de83bb03f423281210bbe054c6b681dd0c6a18c431280131f221a142138be11e65109e07e84650bbe054c09081dd0c6218946b6863500263e44342860108d61e4432c84831eb2109c65b8f4c8cb31cdc32c806a8f231a1439b848509121ad403582f114951a162358487091a122c03590b90e6e196617a8a4a89bf0f4c13e908e893308cc16f41dd81fa119424d81219ada2b1482a801281fb137c3bf849b09be048432c80fd15a217642ed8ec902b20ad43bf851d093214148468d6a81fb196426f877f03ba04847b390ad0f22077409080fd0a3a175c1f18da51d4a136c342481582f637f23c8c1dd0242137c07e86a3213a3eb428e85d71d4a1e44342cdfd02f6162a32cc12103ba196440a8ec88cb3137c3bf81dd024231ac85a44df89be) (ReplayFast.packedGroup 6 0x448e2838e092229146628c80630d5a07bc891912721c6430a49ec51916ae07bc03186ad224e169c3cc8f58810f0234043893d0952132a893c0fd1b4a382451150cb80c61ab48655125880e43fe7528f769a1f0fc418183770fc63b2c22943f18ad60fc228cc6b903de018c35687470f32236c4ad8a5d1422289487f847b15ce0a8c565906d0a32343a891cec91eaf1be47ab4b5796ae126a890c3d720951b6e0c6861a84371b6c37687b312a2234c5068a1f08f617ec589880b100221d4022821aa23f01ec2854b5796ae3dc288ec66d02e2176a88cc02b22320042771c0191dc5446e475807522331ccc81c51178fc62bd288ac50708d22f04665511383f60a0c15d51118a0e23ea887c7e303822bd2886c79f13a5442e050832a96af18045ab91098df23b22883ca5d21ff284459f8a24a1fb13fc72050f391da17c44734f1b9e3638d2878c5070056433485a50e782a6178278dc4ff0d9d38d678d806a96af3dbc30080631d9218041428aa515a238d40fd8d2916ae077a86cd0cd0021431e5088acb144942ee2b590f29eaf0f5c17f8285040e0aea77bc64d101614ac43a824c80c7018c7e04e8599ca3bdc46c4e6f82b62b4457f83ad0c660a2c0074d699c8231ac27f8ea492531c94737471f9a9211fa126ca8d0ab206a4328406383de018c414416f8a0e4362031c1ef0d6a126c03187b90e8e1c7c12686d30ec61d945118929126205bc4c58bb7135105be0f786b51262347c3698e631ad243e40b74e6393322edc4c14d6982a6439a498cd3501a23d5a494c5b50ce20d660bb858a849b3dbc24d80631cc603f438f81ef0d6a1ee43a3816f085a3dc43d2879911b6256c4c9824d13623c941af8bb70cf6398418c83150a2e05ac1e6424d9512431c742416f8d721e6455688db12b6264c4ff893102de26c4792835882df264c4ff836512b6245c46d830f12522a244bd8b97036235a4219816f04993cde6fc8f769cc703f40f790fb0d691c7e38f8f6e8f731bdc27f8569091e149a38fc1ef0d6a126c03186010e3e1e643dc899315ba23ca728c089011610d2149c5db1d563b1c2c790410525369e21a8df907d63dda38fc5b50bb6384c38f90831d561d8c3ad87e302e2063c07e90f1039640e42c480c3007d018e0318f6e8de7003c6ab4359976e0d9418a83590cf60efc28b8d0e853f14ac34a406383de20a479b829f00c641ec61d8e6300c607bc24d86b51ee21e6455689ff21f233ac379834306aa0d7c4e689b11ca2101c1e8806918d6084459046f38d721d1c3798da71d093e360f38b7e8de7236c4d88f25176e39843794e85924a39441f58ac91399398e031829f03de126c35a90f920f630ec4988dc115e60d9421686b90e8e1e645568e63136236f4675824d1252369e37b8b1589fe15a4293424d8f4a1ef474287251a49018e0f7849b0d6a15b41f8806306ca0d7c12686270c463e32126c7990ada0fc44ff8b151361018e24d81ef0d6a15b41f880630c4e188c6d3824d1f19409651190ba924b3b2c4928a969f1b3dc43cc89ff114a1f8c752895d8e660bec204895d08ad369e3cc895a849b1d1c61d842d1b822bcc35c8f710f32398c45289b1051637e449483a5159210644e6406383de126c35a829f049a018c61d8dc115e615b41f8879913fe2c5488289b10e1a369a7bbc3a7124b0e940a99100849b15b41f8824d1249018e61d842d1b822bcc2b683f10d721d1c0318d651eee3a12031c7a5085a24c46e08af30ada0fc435c87470f32398c4d889290f7a2b2439289cd0f1228dc12b85991cba018c405843303022a327bbc9291cc626c274cc1b11d321954699c50f0ced0a7e14f8f6e87e31bdc07e90f2853f3cdc1f890ff03de1ad414f83550f3223ce4448f5e8c2f156432a429f89821e644ad8f5f144a294c30b88f303e20a7c124822311131e244e646179262370457986090c1a183c69f90fd10310fc60f786b50ada43fc300849b21f2222487983f10f3224c458a89ff12520d9430b4b158fc63b2c882870d0ebe1cc43998add114a27340e08b8892630884393869692530fac8128df9074a31ac1d382850422160c19546179b822bcc3008e850c2e16bc3c48f8d1399185e51b8617144a28dc12b86191cba205a12bca2508fa095c48fc5190ced0fc62b6824d06ca0da44988b15123d093604580871a6609340f0822312520fc47bb893087e3022c04483f1086944162b687e322061be46e5510380d6071c8644e519d96101c72883a522030a1403550f38dee3a1a1f8c08b01120fac1f88437125a0ebc63583a702b63aac42d48899b822bcc35c8747124a1e644d88a251e4a0d7c6d38e63176e22dc33d872513fe145c87988890c3228da6e0c037006a1a62492c92506be370287fc1ef10512c562e18b149d0f13fc29348298f3229720a4c8290fde052474350fd90d2087287dc5b50b0d43e62358bb301f9349640580631a4a2a3287bc2a901ed3a1674288f29f1b088c34c8339094203742d24d3f8c1e34fa10ec005043a12c434c4dc988fa1bb433b488b835e1952379c35f0de6222c40880b90631369e0f9835f0cf611d45db8da71cc23722731c1f306be19ec5db8517116e398c392888907f63a147c6488986be09844448e610de5398e0f9835f0cf611d45db8da706b237267318dc9063143d60c78171039543ce3f1856d0b5e)))) (q (q (ReplayFast.packedGroup 6 0x39bc6b5828d20a63b220a4c06303de1ac462c8148885719a426b90fa82d308bc77c414980c630ec3cc8a750e2a256c48b88db01f607bc7e186b109821acc11f85d121f22c3c58584a10a6210ac4d886db1fe2095c30c8595095a219c4bd80b706c22d14086810f114e05a402487a502921ffa433c643070607242e1804b027a04ec27280a7013e03642a4857f02c641642ffc05710fa17fa36dc95b122e190c2e885931c7a1e2406e89cd10ca08a436d442b8c020ddc3d289e708562c82432c34b06690fee14681de81f7018c0f78fc30d621acc4c3886510523dbc260823f0f3229d446d891712b627fc529871501f626c41ae86970432345458784a11cc21eec87687bd07d60fec1fc87891fe2166449480dd04c20d043ff880906ea01246c881af022625ea3ddc6011ebe23cc3dd85a917be169207dc79914ea1c544ff90f9161e2c2c7a78a89094208647a180fb0c0243b43de836d07d622241a08ec7194d03ee764806922420f5c1428f3706da0eac750819901f643b47af85a90b4921960f7882903de018c35986b11f86261c4338f6f18761e6453a8b0f14a61c5468a89ff13620d7434b895b122e236c3708e61101221947af8ff10f7a24a446483f904c12196260859310ca1e2487648658e2a3454306860f04c22194172908690cf3dbc43386010f3229d44ff8a530e2a2c2c87687bd04320db41f588890682037402c486790521e6453a8a530e2a43e45858f4f0432219c02c8f5f01ba43b43de836d1279219e10c8f4302de2b447648d6b040e0a140ef48658afe15f423a84b110ce21ac43287fd05ca08943a987f30dce02bc404488987ee22224c3c06303de1ac44c3882918b343e487d4bc78b6a42842c5858701a2135c6f84aa7856a113a4c3c06303de3f0c35989870c02188431186271ede2a9c4148c3b1fe22bcc6e0892919aa1e6438a8d0d13fe095c4d888a511920d7415e8e610dc2205a553cff121da16641b680dd19aa3dc43cc8b0b114a086420c8340930f3dbc0f788291ee2261c0318fc318762b445e38ff115e6370466a8f430f321c546868b0f16163aac4ff8257136212b410c8d6b06ba074c14681df1cc21b840f08aa6978f07bc03186b10fce3f0c2d7866709a21e2471e902b01ba1e644ff8bc71399261e7b881ef00c61acc35889871bf20f642b38dd509fe126a4c3c49b15a23aac6b581fd051a3d1c796832a849b093424d442b840e07f486b8fd0863b159c333424d82de2b4486485db1d92420c6b5818f07ae081c7918f8b18d5018e18e81ef00c6297c53e824d0d5a43e42158ca914d2284c300898714fa18bc3198aeb0812381489187331cde3394472442b80c607bc52f831d049a1ab4509842b14f629f45008c5921f232f44d9908b1e6b0f045f34cbd94be1ab45098c592186297c50990e318b3289c23d8f5488570934031831d0d5a284c53486211f4909360318a7d195207bc35a84c100c6265453e831d0c02297c5348a7b11be257c126842b14aa32f42bc8f3513663d940f9835f176e1ee436986ed0dde3a9407e867b22463dac51c8d491d3e31627b5c62f0c66449a79aca5f14d20f4455590f91d8e3624320853d0a8a38148918ae311c932f618e860103de018c52f8a6914f6289c2f890f90f36193c5388cbd13660d7c8974cbd87a22aac65e815302b6288c88a911911c932f61e88aab061e10b43008ef1074e273c1f5840906aa088c57583390c5e06044188a388857093403181ef0d6a29f418e86230c4e1f8c2b68aeb05f610ac4ca8a5f1ed63cd2215c2fb0da632f4399842a9ed7188c3138aeb0812297c1e881dd21960dac2508cb2849b07bc35a84c100c6265453e831d0c02297c5348a7b11be257c3a38a0106ca43e46b2824d14aa3dac777897d151238b44d94eef972e06c42fa85f71dde194a7b5c60111be257c5138dc90be236f43268eef901621d42ac852f053d09365008a7d21f6188c3138aeb0e8e289c70283f1049a37e4777424d94be265453d83651236237c4af89b31ed609344464eef87e20a2c1d58e350bae054c77751338b7a399a898c6f721f944be52f89b31596284c3568995176e07cc3d78314a25b08440ed8f1a9c8b2024405826110ea06a430b48ad9596284a126c1f31c890876404880b115a21943f78875049a182c10e431d80c629f46548a7d0f3629c476486f9063944ae5119118a2530a141d55127a2322bac472828b1d41443e16a83a68eb313dc29387590a8d382613e83a49a1f0c0c1f88d0f222e443c03881c71c1201aa32dc65b03923aca865c4570cb6072402690f909c93f062b690c90cce063c2e181ca9f6b004c6f44eef94461ccc6744e1d9d4a102422b4e0986ee081c1354dd986ba2f9a5abcb471151023604680890ca9018e24d80631f8123666728e8511b2288c2838e08927b0fac1a0406383de018c41447e9899e28da031c0631ee114668518da50b4d018e5ab80630d5a1e6453390f922463d6428c8e6f11ba339444e875902b2446228cd0cb127a1e645ab80630d5a146453390f922463d644d883eb0f7a1c3477788dd15a238747da8419081240ac4ff87e91cc23762777c28d15c63334365850500ca1b4c76486790c6607840388f889bb30fac4ad891711b6025c0ad8ad11c3a3a3c57f8fb509fe15bc20c8eef139a1b4c5118dd30cee3adc0b184791bb1) (q (ReplayFast.packedGroup 6 0x249427f8bd491e7018c39788f3130e019c0328ee30d962c3c7e780c520fa3f3c2ed80a50c0218c406e8b6f8b321fa2587d1190c6e41042ed498791e6018c4c3893da17a1cbc694820700561b2c364904d055624f257fc7871375261e031872f01fa1ad458a806b1a5223cc01586cb0d92413415582a9127b141c7e78929a216003c31b85da90fb1f2c3c3887c91e709a4031872f11e6019c03283d902a63cdc71a8abf16120fac21086c9051a30b4282850711ba23b444d802f10a6216c475889911d243cc3c2835111de3fbc23a8ba491e7018c85e8f5701fa1ad458a806b00c61cbc0348d29050a0f5c30c8f771bde2a9444d88eb112623a41f58daa916710847c28013001e23b2453d10d14212286078803a91130cb43c3839291032b244da426980c61cbc31287d707e21f3c443802b1ee61b2c440840d1d96441404886b5064a09a468748878eca447451148818fae1cbc31287870f9e302c7b986cb0a0e21f643e85da90ff0214512487da0820e8c212486b95aa0caa433c0cd16dd1eee38c8697057e1d4a1dcc3b91011089611286968f431c643a48d9915191e561428619154a239236dc18103690f3e33c83cf0ced18764cc836112d118661428ea0849b16f42c341ef8c12363a07dc15317f238d204fc4f709f612fa041c20700d5018e0f780630d621acc7e180fb14d2297c53b8a7d0dc6020c04f86790f3e07844f490f9093603940b78a39049a23940ad86191d4a13fc2ef461982b63a841d382d5081630b20b7c16f11ca056c7378aff08161024575460d8b3612b426bca91066d093628384690942165c34a86010e1a044647d8ec881cb0a340ef821904621a5c4e78f970e1a0ccc1f58c3881b31b8c2f88b030afe0c4c3da409f94ee297c53e837716060784306408381f6027c52a806314ee07bc52f8a7d0dc629a448d88df12be3f0c35884c1140203644d9908b078219e40fa900721f222fc2f885f50bee0c5c513880d1016029c430858908fe16f42d4845f010628e42cb8699058a356206cc0fb013e29540318a7703de297c53e8a691f861ac426086b3047e03644be81b106ce2c0c0f090f901ca28e40888a2715da363448d895f047e044c43c88b30092273c3ff908904c20ebc1728436822306c437183671d722c0c0f0891b11be257c2f880b51b9215fc5768e81172e029c1d7860b065a2cb41b689ce81cb06c437183671d72237c4af84c10ba2164c0728d89144d03961b386e30be202d46e48b9710122034296887f1006187c070c049034d036607d809f14aa07bc52f8a7d00c629dc35886b306fa2c0c0f090f91512289c2f88e81075e2b54196409f8c86018c07d8a7703de297c53e86e314d2237c4af8fc30d6608fc35885d1200e2c0c87c824d147203844d9879f03ea27a436d842d013e25f41b080b310522bb43dd8a270b6a16240538b61062e22cc1d7861d1de22b1c4e7409f94fa0e0c0e485c3009604f409d809f01b243ec51340d9814e26cc2bc857f190603643d88067062e3c547cb40e181f629f40f78a5f00c629dc58181e10d66186407d824d147229f40f78a5f14d2018c53b8b0303c243e432186e31236237c4af8fc30d621304359823f14021f9c3cf8bc713d2289c6e48aed09ae25f41b380b5022216642cb80e501c21e5431481eb174d1e56404880b04c221d438c85570ea1044632184c10ba218040888b6d034a432205ac5fb01690446404880b10fe200430e80490221135e1be85c30096135c30085990b2e037425087950275135e2e1837d063a38fa126c1ef01f6297c87c8a7d00c629dc58190070c861b8c7e186b10d66174431085af049a26cc3cf81f513d21b6c24d816f0f4225f44148a2709ae176a414cb130f622d123ddc881110e202c424850f0ea23af43ab47a1936616bc1c181c900961e2409e813b139e3e5c05380dd20ce0cd418b828d07d6321a36dc9b311be257c500908b078222fc18b851502da15ec43d424d83de018c07d8a7d14be29dc58181e10d66093430cc3770c1b2c84654424d83de018c358862101f6297c87c8a7d0d661f9c3cf824d13d103ee0f780fb105105260378ce31b0903ee0a480fb00c607bc359860d19aa1e645338f5f146e1c5458585990c1f18643de460d80c6052407d81ef1f861ac4359860d0c1e335436d87a10f32299c4bd89b114de1c54585836121f21ef410c8f7102de0fac73788dd18d60a341d78c6303bd1b6e7b787150f32294c4bd89b106c22c3c25087bb187602dc2c08bb1168a19d432287508c1b07bc03186b30d623f0c07d81490c1e3354306879914ce1c5402585b321f22c3c3de84a11e863dc41f584e502de39bc2a488e31ad61d443698e408c1b1e243cc88db122e256c5338a531362273438a860d06961a5c11482271cc22c3c69f84a10f762892307c60f19aa3dbc38a879921f21ef47a18f7107d605bc1e88e6f18d62372307c8670db63dbc1878593098208fc38a879911b6245c4ad8a5312f6183430790f91a2a2c3c5858789139a21ac6c48a2490d72ea41148d3d1032014c434906f08ea12c2433c04b1ede16cc30086db21f22c3c4908b988db71e6453a414983de052441444d796c216220a4cf6f01f6018c0f786b10d661e640a48a750e2a43e458587bd04323d0c7b883eb09ae3fc42cc861987d6086406e83311142273226bc62102de) (ReplayFast.packedGroup 6 0x288c37b82130f8a19d4403c40d21fd1f1631281c70cd919d60318b0f02c61e1436986750c0218d47e4841509b61e1c83d87c5075e2f1c48b8a5d144a26c451b89cd0b3203a41e747c588a6115c54c817104b6177c36282de89b7018c3c288d70b1e162c26d85cf0d6a070c1c184588ceb2c3c3e784151f95084e07b8a230426054c031872f0f0a1be436980f11d922a6c2ef86010c6e4004283876d05de004433a88990d5a2edc6ab476d883e339403c4675811e13240088b56842703dc3b180630426189444342138cea03dc03186d301e21e1c109909b0f3e3f5c35691068ceb03dc51180630f0a1b4c07886750c0240cc356876b0f3e42a23b5ce6313b919d62ed814d060b3f1c12942138f0e084c26086ad0ce9084e88388a711123f4c3da8ba715960c4c4cf40f781ee0c14031872f01ee1f645879119042603f40788c5502422a6c12986250ed61ab43bc876d11491de64ac84e10b0d1db60078c1105de355c44c83bb1ba11dae03187d90e5e1ad449883030ef1094e57a85da81ef03c4031872f0f0a094c07b86ad02422a6c49e86010c6e189480091191152446c42d889f11ce00bc44c885311de23741ae83c1062a0c5c7308b871b2607b46c88d531545094e03180f10426094c3b581210c6e4464312863518aa1cbc07e876d0d5a40fc88c83e1024201e44038b9921791db635a856f0ef20be47e4476b80c621f4129c21301fa03c4031872f0ed6261c1f088f30d6a2c5431a86370f8a44640908e871f9201e4129806b018e163a129c76d16de09fc1294b15930e1dac10980fd00c61cbc75585db1d0e2c525d3cfd30cf21e7c3d7899911aa26d25ccc151018e16240be85bd03a12dbe13f8ecc962b410457ac6130b1d23ce07886ad130e018c3c388f2930f018c07b86ad130e180431b86312232400409088a911362d1c47749878e5e24f65e28ec881ef03c4031898101ee3b248008121153618dc88d9119113e22644498e2d11b924c649886350add24c639787cf181600ac6a8487d8e5e1f3c60586cb1ee613fc283887c911315fc04242139112084c3568063114e24c430086310fd23d4c5a38fae8243141c09049318e5e00ac36484ff0a0e176c82089b922323f3a492cbeb1f5d23ae3cf89b49113084c35680630e5e22243ec8303081a1de43e786350c4a3544364488981e2018c397874711d6249467287cf0c6a18dc31290cd002622940078888924b3fdc5b748eb8e5e1d1c3eb8ff70f863394365828b1d9218d431b900100262294444d0f310b6227c47688eb005e214c446421380c61ad4109830511121f6485e8ee30e5e2c3c88c87850d962ff4147907d0f9e256417d80790c0218942a488d7014a037483b89250b3241d2492c64d20f1222639787d9161e372c2b1904d1f910c16031872f081a03dc36490bd09fe0f547bb421381e2084c18286b501fa018c58a888900d523ce7eb879f127e266443789d09113130433a86250fae15b488e46758f0e3f5c5d289810f0e3f5c49e8fe31fa619d43d7879f062a2662182c0f10426018c85e81530e5e2f5401586cb219a176c283828d060a180431b862520021f043bc88a51bd243cc684421380c603dc10988078e5e34a4034878717aa00ac365904d1fae141c43e89871fb1084e03180f707c21cbc694821300d23b3413f872f0f0e1f040158fd71d56176c8208fd881ef3fdc03140f180c603c407b8a230f0a034469a89310b16369435a85df0bb205d43128ba70b9d03de07880fd01ee34d4031880700d242f2403c06b1eae1cbc40382ab1571201e1038d290d920cac28380c91f9d03de07e80f100c61cbc35a87b921f62a24134806501ee1f645878ecb0602372c3c281cd0ac6138422d8457171216341a183eb082a383406488071aad09a6498806a81ef018c078872f1aee1e1c36582a91d2103c603188f30ec61d9c51186f90dee03c41ee80f706ee2bd40bb832684c7003c009892481ef1cbc58782631d26084407b86d10a0a004420a90e484c73eac0b988d70f96176a078c06304d21cbc47987850dee1be451187650ece1b4c07886ad1732441c5e383af04c6006425d8c4503fa0cac71b902f02e6096c362888884c7098c062902f0a0e3f3a5d3c0cb1f252e6679b8b6f8f963b22492c4c916ae023a078c06304d21cbc47987850dee1be451187650ece1b4c35a84c1124a03c400c849d0f0e3f5c5e383af16de01342e58b9896df032c5b78ba6978f2e943da4ba7865a0d0c1b7893c974b1e7c84d4b6f9d2603dc368850516de05d4444c5db0c6e1f2c16f801081e31e1410880f1009a172c5d28507205e177c0ba8888974b12745ccc4e5153612fa078c0cb01e2141c2ef817506552dbe3c38327068624f2078c0cb1f9e054405285db01ba03c43008b6e927b3f5c7d78fd315e619dc3cf8dc1125a27544c189b5125311d47c649258dee1be451183d902a638d458480f71c6e0cac065839291e709a4031872f11e61f64587911912521ab41818779124a019c54d856e924b249449e4b0f882e261e31b87ce9253018c47980fd0d6a2c54494892500ca3b8c39782110d960a3c8408078925323cc07e86b5162a3b2c03187d904d21cbc812806b0a921dbc2b18d29130e01ac765872f0d964134154892901aa3eaa4c3c37908b6114c0d281bd082a2294009800f21e619546f44925881a))) (q (ReplayFast.packedGroup 6 0x264c2cb8787095a27342afc35503cd0b8e3ec879b14ce136c4c9426988ee10343ec86ad04be2f7c831855f168e2ca4592421b8fb21d1c530895111a6287c5188a6f149e252480d8b571b9215fc23d86ad15da26346b281270c02193c74b864c824f1e1c3e782e3138d015e02b8af500ae018c10987d9024e18942ed8e130bb2369410d840d02b21f3c39b87350f36229210dc0630fb21e143cd8a67142228dc10d8b24824f084c031887d081a09a435a80570fb243e43cd8a671326136c31a8637114a1de409386d307a22edc4d844db8f0e1f3c4e682e38e1a2b72093c0630fb2105417d84db08a6115c66981270b1d09a602b806304261f643c286ad010e21f4206879b11b6299c5088a37164a12a438687210d321f3c3c38601139a30bc6c98ad8843b2c34508421b8e1a2c3c129405780c6084c3ec878501e2298451880570c4a384c2ec8a0d1b4a2c943868b0f0f9e1034129405781e2018c10987d914de1e145188a590af21d1c3db90f904361ad426087a9081a015c1e88b63152e313c22b87670ebe1dbc18087cf04d2175c293405794c226346b288d312a226ac5c5835f03e62edc74f88b70dda202c02b889110c611fc22f8aed0e561a5210dc06304261f640788785146229843568a0d164a1c343d4840d0f9e18047a6421384362bd403182131112087444386b4843b086c03182130c8608743c285d10d5a2f7c043879b11b628945ea8a10810f253404389348437018c1098889043a1e1407887470f6e2964530895111a6287c5188a6f1b922bb410d88871419086e2548b2508f62cfc34c82c70e5641b43778d0a8427018c10e878504261ab4171821b0f0e2bd4300879b20f611dc46d891714ce27fc5128a531326095c4e685991b7a3bac6778aed01d6205a10dc2e304261ab410e888904360c3c43e8af500c61e1c3c283950f3611dc46d891712b6299c4ff8a2514a6264c12b89cd06ca3bac6778add15da1c343e783eb1cba349223bc79b146d0b8e10986ad0982087403180f10f0e24a2109c21d00c61e140788b5715ea03c40318785043a084c5ab421d8436222443e8063043a18942ed8e13214217640ac81530d6a072c33687650eba146c3e78df900d60e8c103868484432b643c389c2843b0874031821b0f0a0b8c356878715ea43e454489630b1e1e6c11042e395ea43e48614221814e2e6210ec06304361e14078874714b229844a8890d11a627e45278a3114de43e486184c10d5a2a244c686751d8625d46b2860b0c0e06c410e85f50bee163c40580a7151a043411085950d3108760d88d651d3219542ac887310ea098440582e31be9086e031878501e21d1c35d821b0c02189423b84c10d5a08722bdc0110026226210ec21d20f62f8223bc0630d76086c31286010f0a03c43a388ca8437018c444821b110e086c35684c10d76018c3c280f10e8e267c10ec79b14ba26043cd902d11b6245c4ad8a6713fe289452989b1146e264c12b84750b623bac23b8aed016215ec05c821c933f1d1c4a88be084371aec031878501e21d1c2e886b5047e267c321821b15ea302c3cd8a1098172f7c3cd88db12b628945ead10704ae11ec36f906d0bfd086e52c8a61135625444698a1f141a28c4573847b095207d481d906d167e36fc10d85fe96af29645308a4f143e28345188f4d095211ec607864520751aee5ab86ad00c603c435d4b5780c61e140788bd50c4a17646d28b5714de26ac4fc8bf9878237625eac0630f0a03c44cf860117a9267e03188890f0a03c44cf8b578f3629743c38b56933f29645308a6f135627e45278a0d14622c941ae870d0b9a1f3c3c383eb1e9a181c4cf4be194de26ac48688d313f2287c4a4888c91973d34465855f20ea1e6c7a94bd59e9a2dbe3cd8f5895472c942548d93185e1c844facad90d31222603187d701e21e1c44484c10d5a27d4551878512522bd403186ad09821e1c3cd88db122e256c53389ff146e27344c9835104461a6425681e6925329645308951121a234c4fc8a1f131a271c4a4903b06a224a2551c6ad0f0e1d8c07e87d71512258c3c28bd50b1d27d603180f111121ab435dc78713ea2bd43cd8a67136227344c98add0d762eda4faca6f135624164fc83c120452226031876301fa1f5c078890513ea1e144448af504272f7c83a879b0426294a444c949111127d60318785218525265f08a6e920b018c3c380f10f0a2dbc52c8a6f135627e41ae85cd1545232e4658bdf14de26ac4a8890d11a627e44468a1e9197232c4a4890514ba286c4fa888d134d2f7e3cd90c697ab029c5e2c0f7174f1e6c5ccc9ff14a6273451b8ba112f503de07b8a3095471f5c3c3902b15462dbe57a8b578f36236c4ad8a671422273451b8b1589521a6459287210d762fac33b846f15b12a8e5308a31141a271c55184a90d320cc45f54af58f362972551ca6114622bb44cf4a998f0a018a4cfca5914c229bc4d58951121a234c4fc8a4f141a271c77a8b871ba608a44b049878e1a1cdc04789318022003c0098fa891e73c3c285488994b2287c5658a0c910f189486485db02e23f0243ec0f10f5119d653088d313f2293c4c689751aca3bba109ca67144a2bb452e86dd12b6245c46d8a11220e3d642548b2508f61b7c3058699058e41b440b40f793f2293c4ba8ba1138d03c6031872f01e203dc3b187670eca) (q (ReplayFast.packedGroup 6 0x17642ed84ff0aee34ac362817102ea109a2bbd039137201e2270c0111e55134e1bb8d1c851f021c3c387ed114e1fa43e783eb04261b4c5e383af1506021483c8b310be215f47d78b471b7211b43cf860717de26d20a0c0810a0a050436886c9051e1bec00c8577188a1e1425d4149827a08dc0a48253046e09a43d44305925a39d2134cd4b0bb6138426982568293018c0a48785027a015c11b8575097a176c1298cc704af053469589031d0e41020a4c13d046e01fc12941418a0a23ea09ec05700c61edc2e886b1029204f4321814104d2236c48b895b14ce0c143868785146e2bb434b869504ae12b43c389cd04522b643d485990e7622940bf8d40860b0c1452e426980c6015c3588149027a09a412b8785028213043c387670f521cec7e681c121911d9e32188891f5d09a603180570d62052409e81410c8613043e7878704d23ebc3c28889161e10547e6426980c62a6c3d441418bb640a4864818f04d104f60a4805700c604f453a88db122e256c5338a5d13ce294c0a08a25060a1c3468a86970d2a1e1c4e68ba904521e1451b84af095a2b642cc860b10fa2a32182ca2513ce256c48b88db0f0a1f3c51b8787139a2bb43d48a9b0bb219d427789ff180e11d42568460828304f44f3805714ea1acc11f86b100c60c143868787139a15e45338a5d14a6256c48b88db098243e468a86970d2a1e1451b84af095a301c56c822902820ffc5f7886506ae26c4544897a828329744ad891702820984373885d08fe19da182c13d14ba052403187cf21f20b8a09ec05700c61e1c3c28305027a1c343b38ba5112504f602b830500c605247d787a90f0e1acc3e783eb1d562a6c2ed85d90332184c27f8fcd0ece3dcc38582b705722a3c1958dc1012e40ac09e43058f52018c44883050e763f34031873b0e1a015c3598eab0bb617640ab814d09fe1b1c853806b20a6086481e48939fa624ec7d7879f0f5e370457986770d2a278c49689d113ae26d4257845f0ea610bc602430580c605243e78bcf0609224603f83048bff141448a43e5882e3f3212dc4ad15b1095e39c87a882930f945338a5d00c6096c3ed89ff029228944f3895b122e236c02b8a750c861acc11f85d10f0a28dc12b8aed0f0e27341a883ed180e397400284750afa41bc73085fe87cb3ebc031825b0fb6190c0a480570d6213043c3878511110aae55c82ab07c922263cf8dc113ba22d44f1892d13aa274449b89d7136a1eec6e4867715da0d4423a8c0507ea1ff443b85570eae0b9c2178b2d0bf624ea443c193033a04ea12dc7a900c61efc12d487d97e21b9c33c829b0ea51de600780111c4a22622c4c2a11ce9096e02b87ed0292162435980630ef2299c52e8a250cea1e1451b878704ae2bb44e68eab0bb6176427f887d208205340c781570d8a1c2c03b8ab905fa096c829487d93ce256c48b88db114a184c15e887513620d2c7308d231012202c1308f1301d6219243ac3771f891de602b87ed02921d9e216879f13ba22d44f1892d13b6275484d8b0301b237242bf893b0b930a84215c16b1ce905263d480570d6205242da85db060a063c215414980ae1ac435980630fda172452e90f90f7e176427f85db1d560c142c785872082160c2de82b7169e2d820a0ca3714a6297434a84ad095e345434b895b122e236c5d4822915b22a440a48261028220dc42e809d08fe02b40fb8f6c8ceb105420b88a48b93018c02b86b30b121fb42e486748d230bf422846758f7e0c1475585db1ada063c0ab814d09fe01dc03590410506414c17e82b904b7096c22845c98fda105420b8443087e004c007805b0022226401c801b1f0e2c0a2c4cc8b0f510f3e53a8a5d17ca29ba134c5db0b6a184c2c442399f5e299a09ec79f126e3f4c496899913aa27445c283ce818b1cdc20a87ce80af015c350869f00a2018c06287670c0218d431b86310c4a19d42e4826904721bfc38281530f0e098c20f83a71bf23a940bc817b0d220e3409e42638022098a134c69f0dea09a486c82628ceb018c31286310d3e1a8411b867504721c143b7c5870b1e03342e7476780c6015c350869f018a1e1c3b3876304711d9e39786f5155e43c4365802b051a1e143b284c9001e023c70688a91c56224a3b2cad100ed1d8e38281530bb5031603180c500ae1a7c81a46758c4a18c439786f50d96430c48940c580c619d406287cf0e5e1ea23afc2b51b651d762ed866d0eb7063c0b8901c818b1ea402b823700c61d8c347875b0fb21e143c3869f0d421b2c36490df01220aa40ed8507217a01e483e80c5014a3f5c06e88a7124a1fa233ac057046e018c33a87a88d77062c6a046b589ee01aa342c2ef0776304233ac72f0dea084a171c5db0b1e066430942139ee6049e36580910d1d015e02b80630426049c60b8f3104d343345118153157d086e60b8737083e400446c412780ae018c1098a7904362b4409387630eb63a1479c421b80ae018c1098a79083e10848698a9b1e71044628281108427015c7d841278f9e1cbc79c40f1944600aa02bc0f11f42015c03182130f0a03c410d862510fa103409382690d5a0b8a093c7d90f9e1c345308a31024e2c944c686ad141909a631287d91d521d742b58565161e1f3c2ec841511e5086e109806310fa103402b878501e2086c23b82690d6a1304171860120f61e6c46d891714ce) (ReplayFast.packedGroup 6 0x33340328ec89b0b1dfc6bbc7990e8e29a45008a5f1b36289c52a83c10be2257c48d88df147215fc6b98bdf0f6a38646bb86ed1012181c130822907e6374a6bbcb470c9a144c61480209aeb141487380f09ae3170435187969acb1e644e64d578fba17042b687971c4239926aac20b167e354613a8271059a08f26a2ca9912f1222644489e691eb23d43cf90b09a7f2b645544b37958e25ea157c3850d5e1e5a12ec5c10fba1aa43cb856d166e1df43458011055e0974107438b8f2e1e0c1c54d3d8b823802692c5c10ada210c653c04d1cc9258e1c2896310852cde3ee86a90ada2cda633c2f9194d31063ef83850606319c32081a11881343e04886ca98471dec611877498e331c47f54d0b870e171c73b4cbd801e004c65e4c718efe347a0cac5c700961abc6738641033e06546384b4f8e1e2d3a67cc00f002600444544cbd802223b2653c6ab0ee9321e820814d1a5531862e1856d18c1084e37a87d70e5e1f3c3b986c9042615b47d641b38fde20bc42e81b30a1e15542404c7f924a3ec2634cceb18aa31664058d111ae131563738e148043008462a49b9809626e21ffc15707fd1c463a38710965b0cd407580e91e5100960128b2c98ab33c46db4c458dde3ae2607c013202d258e3f1896281f703ec03549b98b7a41421ffc3ff1371196e32f865a860b22d418241dd881207724a9c6c512a5253e3ef894e800f0a34003477980261de2147c627051d2e762048b9c867b01a419e4c0b86ba20123e2c7db0f891db639d876c980740045684bfb83424032062c7d901892a161878a8497eb02045fd47cd8f9a3bb25f8c46518052fbe4058809151a08943f74be187061cf20d9cb450c9a195430581b28c93365c240408b85360a8c5b686490ead0226044808b086d2f7e30581a90c9d089638c822497ab1c64005869690db202443687ef095a13ca393c717151913ce23085970c0e13ca1fcc3f90e4e1ef2391c723174b08a434b4b99888e21ba5c1c79f13fd00ae37a802a938b29a45388a771936284a4cfc5c70bb2238c4cf497392e627125abca2714ee297c51c8a6914aa24a45094b4f8daa2da25a4cb3f041609d413882f704792cfe1028e388887110c1394b318fbe210c18184d50ef92bd62e28af4965317141c08796961b1bd4344868b1f5a35d257ac3890f2d2bce82a80910d9d2bbe2e08980955f1f842e28cf895330d3c5c1499f87c6138c233853b097d26063ee856d0ccd258e181827304ea076471d821508b60adc63f4663860609cc13a81d9047a0b6c16c877b0cc6116206ac0a102e603524a6c3cb0b2d20fe41f8a66926f37ac52949359ebe3d62495c51f0bb124a6254892a924b1dfc7df4899801e226248fca11146e240c592491385b208f2481ca750e2a29f246cca5d1e4a19e2388c7110e1e29c2465c5b70b0d224e0088f8e912311ec50948898efe32a2442ca1108f63f7a2bdc00f0af520fe3cc8a68824f049c3bf883f1f3d04ee0e485c5027639e40ce845491030c940f08ae690fb076401e483f824e20c63bf8f708ecf06c4089475f94c21a0e3cd8a668aeb0b8c3e745319e122c3a270c0e706a60cda26dc83f03ed049e0938fb0884f28c45668974804f082c013430d93f20d444e3426993b627444da89d7174225a212bc57f13a9078e4ef89e31306274417482568283153c298864c827b145448f41278f52018c0a0813d00ae078c6458237024e1cec13488a5051e1a3c76a87870f7e1f241cc875f1fad09a603181270e1a078c134428f9a561b04147412780c6050409e805703c61adc6458237024e0c343c384271fae1bec37e87db2205049e11b807d024e1bf41cc430d80c6050409e805703c61adc64582370f0e1e1421386831a561bf475585d90bb61b14309817102ea054473490c906561f6c3e1830d1f92221426782bd05be074c3cf8aef0432277c4968983133227444da833716ce03a41e58b7e884f1b2409384ff0a0e15dc2ed43ff8e7231a21cccbf70bb10a3e0a685dc83c7050409e823703c63aac84185d90bb613fc5fb806b02a23f2403c81ff051241820a0c1410f5105262e58eb2828304f40a486a70282018c1478a6713261efc3e484da851f04f40a486a70282018c38682698f0e429212bc9831c5e26d20a4c13d02821c3454c8e71046e018c39c873b00ae1adc386879f029205fc60841e38412346a0a4c79f1bd622d447889df13c624b44e985550eaa1d4434a8697057e35545a441418f5204f411b805702821adc12b814900c61e1c4e6814113260d54533822313ce294c4ad891711b6289454c8fd7159228dc21683ff07fa0cdc0748aed0d323c4c1e5839904d2075c0f18d1084d3088c1aa833701d20ff41ff8b7f07320f2c2ca81e51061095e13482528283052403180570f0e273409e82370d4e05042ba8a99097a095c5088a67146e12a4529895b11b628942cd80eb01d23f7c7a9846d0c0e2a4434c42578bb6095c129414980c604f402b878702920a3c3538a9909c22e9421690a50f3e37ac21388f113be278c49689d71a8a31d2270c057051e04f435380630f0e1fb43e783eb084f1e7c4ef89830a222202147c7a9027a08dc031805702822a6425e890102920a3c2138417082a1382213c063027a08dc02b8a9902920a3c213807d024e2fd46954427846e015c35b806302822a6425e890109c2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x25f2476cb471b7e342c3cc906891731aac6208eab1aea3b242ed86f907a605643cc912688873d7c8218d0b126906563bf883f0f0603c42218c33156a0dec3c68c7f07a20c9c0538de301e2110c1c08c330f1a31fc1e88c9914ba29f47af89cd1206221459b819521ee38e41d244438efe0e0455a8c33088617c43cc89b31ace2d5c0ca8fe488870e045338a7d1ebe240c5a38a110f063594563897b15ba264c0cac19511710e06078878d18fe110c64c83d1040a0834476869d0f061f7c3bf8b9d07024304700815b0dfe2cf43448773091601ec3a24381841a08140158dab0dea0e04598879911ca39a48934b3191ba39a445248ed8efe03c43c68c7f08863264106837b07a20c9c24d83d11bea3ddc2c1840b08123c8c473c5050bbd110e3bf80f108861e3463f849b0d3a00ac6d586f5219a1a2c5988b0d11ee342c61e84871d4a3a8464988e71ad232f45ec88ec91cf3ed45ec88e69ad317c43cc8fe69927229446e8bd9881635a2598c7df0d3a0c0c5988d030ef9110e3bf849b0efe110c41f4bcb82a634aa221ce310f1a31fc07887830f32273c221899504461e644d98783139e26541a38df51d4a3ddc1f5833288871a94078878d18fe110c14681ff21b6324c6958ea51795110e3c68c7f01e21e0c3cc89cf1bea3a947bb840b08122bac11e8505088618042ec4443870a1a947a88ac712fa2f6402584429c631e0c4e6890315ba264c0788f5f14fa1e3463f86a51c6234ac37d83d51eee38e61f587bc9c631a2c1048df51d4a01ac7bb844f02a6102c452850500521782656cccd195a1322078c77f01e1374623b8a3081e303c47f9438189163f6c79b40f18efe03c20cdcad121ae231a078c49b0f1a31fc0cd83811a2e1dfc0784d17851a398478e8731002205641d591311bf11bde3cc8dd081e3066c1c08d170f1a31fc3c18e610dee03c40ad8c2d1c62398c7378e39158539be71f84ff1d1d1bde3c68c7f03360e04730878306fe3d5c0788c2d1cd23d8c71f86f709fe4272734c15b1cc639a41918aab1d9139a60ad80a519862b42731c0c101da0292078c78d18fe066c1c08e610f0603c46b54e618e660a2c78e40f18a0e066c1c0878d18fe35b40784dd193fe37444e640f1802610a407880671e6d0e063bf8380999b1db40088f85199938e60ad8df9063e13fc0528cc30bc138c687b8211056a3a821c0cd170f1a31fc0cd8381051a38c40ef8e390f0608ec16c82db187138e63c68c7f1ec60f5c1ec8ab919623b22718c78d18fe066c68b8381156a0a340fe82010f0644b471a86d30a3e2b8c65885dd02b2329463583af198a1e64717c7b50be2289a662d0b114f90e063c68c7f03361e0c7178cc5064a0cac1c080d507560e9c1458bd3085133166fc83d709fe33146b5815b15be17840148fe09c5f1e3463f8e2f042243dc15b82b51fea0e92717c78d18fe081c6628d6b02b62b7c76480290c823f8455584ff1bf12b7e56f870a998b141c717870b0a4a3aac6b68cc50c8138be2838bb49a2f1dfc68b47658c6e1d9261ec6ff187938860338e209c5b2734712c79b138d388603287069c2b01941068ae49c0337e40358153218137a674788e49a2f126c3c68c7f03361e0c68b869d1b561bd4866868b040a37a479b8df91fb610a455587649bd313fc24590ac9a2f066c3c68c7f1bde1e0c6788df51e6e0fac68b8ab71bd228043cc89fe9bd337a453b897d1d7e265268bc3811a2d37d637d84ff176937be352837f1bfd37a63048dcb958e36363cc897a9a2f37e471f8327041a032c0354bd98d462f62678ce1b1399314e37d8e3495832b042144b918d1e03f4345419b8efe3fcc0cd877f107d066e3c68c7f156e36343bf819a951733c4326852f092f38c439541ef87821c6404488bf0e961d2437586e9086219344058db91ab1066e629819b03de372c24b8799136629dc34e85f1172222fa24bc78d18fe066c0f7870d120629f47af869d1a2e2b846d586f5005643343458a8b0d96229424b88f70f0639ac4e68195166d372e3a387190e2e1c5448189b30be2257c48d88df17be22fc54686eb0dd231620f7c1ef1b1b27fc3cc877f140107be0f78dca933f37ec14841ef8efe267c5928c53033636346e881ef0be222fc50986d30d4637a26c6cd8d1b35267e4d986090f7a0fdc4cf4de98d1211ac0164dd58aaa179c3aa4dd194fa3d7c6c74dcb8f1a2adc63f4dbf8f32284a6dbc7ef10ba19226d9c4ad0d2936ae34e8d789b33054c1d6499f8f06265a45cc6af133d222e445880a87f30b943a9419b833626c43cc877f1365066e0cd877f156a22e451b8a67144a27fc46d891712b6240c52e8a7514fa3d7c6de83f89b1b1e0c6b24d85914a35de2108ccc91332264666857b0edb1db40ad8abe999b056444e8cac9133107c7c2842100262262656c07d0c6e23243b24c25883e108403a48c98a0e42d23b6c73b05161db428386d09167107c45948c3964a1a5468a84ad08fd0fe62cb84af11860fe44648261184a202245cc799156a289c5008a5f14ee17c41e08e8083371dfc4ab819b0efe1e3463f8d8514fa3d0c28285df02a603c20cdc77f12ae1e3463f877f199a19040cd819f034235dc53e8f43113a35b42838cad155637ec45c80a4999b1dfc4ab877f0f1a31fc6c28a7d13fe3d7c7a18ccd0f062732666c3f715a23aac46e87bd0e1a) (ReplayFast.packedGroup 6 0x188c56881bb07e207fc71083870d1a31f42488fff00d50fc660e81ba870f388410841bb952a121c03d413b8c4e05640dd40db81fe359c31180da81ff189c464405181e2001c3518051176204ec0408387016e005c0ad89351bf60eb41f480670a1603fa05bc3f1050e0e941d680b702a60844345438781020a2c59a82db070e2c5c1f84387870e31aa1f8cd05090e01e21c3c0b71f1104ee3518783176208ec791862315a2035c8418f2281b714142ee40d781b604ec19e848709221a1c06b807a867b2344346413b91a21a2a06dc0db0d1a1a2471090b881b7121c248807b016e1a2c06bcfff0e0d02de47b8d99217101463c186a301e217040258af50712014403e8e790cc22b440818f7e80a33b8411e81ff18fa2d0413a4007924a03c400387dd067a02dc64c83d106f60c9c06b840701b6014402780d5075643dc355865680a32abc09d86ab00a1036e3ee837b01ae101c20583d119320e1c102820d01aa43042ef8fad1b55035e1e88a9708aa072406a40b7867a001c07887dd01ae102c2038409016e036c588866309361cc488483f1069102de07887dd0d3a0e1c0278657016e188c56d8348816f02dc65e43498aca188c3bd84410cd902de6f084c919f20bbc70686f301ce02dc1a48ed681af001c06b8dbf000e233406b40ff8742177a06bc00701e20cf406b80ff01b6198c5728b110e62126a07fc0f10f061a74557804f0cae2c343a2862315b5035e00380f1067a035c07f849a87e315943ee8fbb01fa435c33684bb038e1d6403540ff87e243fa06bc0f101ae036c3ee8aaf0f06198c568876901fe313458885650ef61dcc180870921ae13dc5a847698cc62324588856522121dca331c6230c4e2c4206dc7dd0d56258c57a804e81af03c43ee87830d3a2abc027865701ae15ac75280db11a233ea06dc56b1d4a1c143b481c702a6235c0be40d78ee61bfc3828ea5038e054c0be866d0ce2115472180d71b52188c06d46578fba0e143318842867b001c19e86571cc2126a5d6c3a7074a054c0ad90f721552cd61458c38919b126c14588cd0d952ca67078b28919b366451148b982a6084232bc0f1000e0cf43c18b350cae15ac2b28bb10852003c009801115d63cdc46646578fba319a221c2b721190cf619e86570f0622e43cc8a0114be273c4d989950782110c5d64c679c6217143334b518976401259ac6230c4e3c8a588c6f30af633e465e8b5105dd2b9603f88c90e89195e00380f10fba1aac57a804f1622188c3138f2305f22b941bf879704e6195c16d877a95cb001c07887dd0f061aac57a8b110c02188c3138f23009e0cf459a83eb15ca41aa59ac7dd05f21aac59a8c6718ca35946fe83ad0516383a588c0f1000e1f743558af5009e2c4417c8d6906fe09cc13a822f040e2b446f14d69800e2c4417c807d01e21f743558af5009e1e0c19e8d69194a3c646338c6504de0adc76487089ad3001c58880f10fba1aac57a804f1ad136fe399849a9ad30be43558b3518ce31942ed8d6582a601ac1088e08966b01f404082d70d7a0eb41d2826f02a642e2588c0f1000e1f743558af50f062c446b385651c612ca610883a496232ec40784ae59aca1e64380ca371ff626c20ddcad101fe068c0dd8dfc867b03c400387dd0d3a1e0c6b486230c4e38e45948dbf15ca0cf465282cf05aa2c443ba87011c690cf6731815301aa1c1419e806b0ad62cd45884e63874e0eb46fc82cb16212b96313869d0fba0e2c32b8ae5194a392e167877a965338e40788d690c4e188c3008783000e1a743ee8b29161a098c5728ca5059e2c443ba870502a6177c7d6850b00323412572ce4b02a62b9485c88d09c970eb414385df1f5a341271cc00701e21e0c6b486270c461f7434e8af51ace126c37a90cc9c6319b487a85da9ad335a40034e1d95a20a1c13e8de3a1ae01e26dfc4c919f2023c7068d7597da37826b4c69d0bb6054c38286891f5a17626b3c07509922bac7068e4b1bc1001e00389249a2f0bcc70e4387955e0e1c0e485c51cf21a94028413b8fc20e1c09d491f850a34ac3674007800e180448f87991ea1325e61b897c98832f64344851f00d52f2e1c381c90b8a04da2eeceab15a242dc5e585dc800f03c4735849b15a217648418ec918820044003844f056a436a649c6fd1d9131067558d6a97b31a3415b868897630564721491f923e299a464c8c902b22b4444e8076919301f403f88c896b7019c032870a81b7056c00780a5126a05ec06d4b5791a624344a88816968b2c0c52f4b3d936227344bd8b3786922ec2598c23304e525fe0a98935a21e0eaa476ca67136227fc4c98b5b139922e65128a5d142211ec7b04215842a3542440c8770ab115ce27584e90a4215ca221c345069a25fa1c0c345066903c63c080f0842f0ad410b421185720fa20cacbb51796177a078c77f1fe61dfc619844301e20dec3c68c7f07a20c9c0ca87df173a32641c082110c120eac06a8d0b11da3d244408dbe8c13325c87b421186f60f4464c8d170c1223b445c82110df21e643ca48ed94ba22b64408a108c130dec1e883271932342c06a83ab0c1243da221c77f088620fa304c7df06061aac1c28c411aea3b242ed806900ca1be41e98159219a1df422d805b0ade1bc40e6444398661e3463f8ab7032a1e0c1c080f1088617c47a488ed0c1226cc4568b451a16)) (q (ReplayFast.packedGroup 6 0xbfc13a82b70eed0856034823b0e4208543b2479394c228c45068e2b13191c8600882871f0a0e921a0ca6711b6256c51b8a1114de22942548c2f083e1a5434c87210432364c1a08ad9139906ee0dd87a887cf0df46ff42cd88aa0f9c22c41bb910e18dc31a86310efe1e4c16682371a26123424a8f111d1e054c03584fb040600441438f8521aa1a2c1d281bb042113ee463801b11de22a464d889a859b1dfc318862521861e1c3e587c10b1e161c2e780c3025e04a431a84bd0c6e22e422a8459075e0b34008889e859b099c86184fb05960b340ef81e111aa267245cca81135a267479a89ea913f18dc31a86310cde023c44f84c889f7163c2c385cf018613ec03c4887910e18c47c043b187623762443c77f117218c431287c10f0e23342358886919b430c2c78587014e173c094812f0f26099c4d6899d06963a6c5f38db513d522e631b86350c622fec20f8f85011e1324007889f99a233e2443cca31e8219dc52b8a5b1412326c52c4793941e28d45368a73193629923b7c67714ae296c5548a5889f711a42eb84fb1e4e09f43b7806a893f331c24f8a5c8ed71e7c3b5478f8daa1d4210fc21f0ecb1d944a5421f91b6256c48b8a53139a28dc5088a5d13fe26c44c98dd31e4a19ec6058b67043e11e440b42f387a60bcc22847699d3a161a3b2c79b12091d660de8bfe8e8b15bc3bb470194ba3df482e465b8cb627fa32eca750cba27ea351c3591cf11a7623185728cdf18d431b80128ccb18d439c81108cc7003c009803886b30d640e7438b8eda1d9444f82ef02b60e2a330c00f0026006a178c27f05e20b7a32fcb8313a1196e4f389cd07da196a32ec9771392294439489e28caf18d432b465b93ce27fc529897b1a6e26c232bc6371f9117763cf88bf133113d66d286d089bf0dfc89044bb801e110e0088f9a888341fc2c743f191ae034a1c5c63515f90cf619989c8863b27fc1fb89cc85db267c1d642d9934e099651689c3186e25c212ec2850df21b2a11dc067191d0656040807f1e1e176209dcad10bb23edc01f803911c6139a05bc77f016d03fe3ee86ab15e903560348ec8816f1e040034051a0be0e941d682b10f1d001e49280f1000e014405b8d0b0d523494311894e816f03c402887e1000e170415780b719320f441bd8b9d1daa35c422d832721ee072406a83aa816f03c402887e1000e170405b840b08123c8c06dc6230ac2199a05bc0f100a21f8400385c1055e02dc07f870301b6188c3138f230276064c07e879303ba3a942938671013e196a0c9c7e10b820abc5578ca68277159c32f8ea51a2e25fc035413185960e9206dc05101e21f8400385c1016e03fc38184f515a20c7475285db074a05640a988ff00d6435426f8d6b01b63c8a07fc05101e21e0c67880ff026218043118f2305162c5c08183ad19062f2c8358dcb1fe104c6078800700a217043f0831d21fd02de07880510fc2001c2e082af0d462abc02680b70262188c3138e650ace197c7528457074a0b2c15390ea826317043f086a3055e0c7475285db067a0e940a9848711ee01ac8248d82816f37d487f405181e2001c2e080510fba1aa42b68783026202dc6ab8623130104c609d8627032619ba05bc0b701e2001c2e080510d521f743c187970ada065457786230c4e399409886a9186a09946b3877b0efa0b5c59441958fba2bbc311862704ba1c140a98d3d02f20e9a05bc0f1000e014435487dd0f0615b405b8aef0c4e04ee6528e4b085102de07880070b82014435487dd0f061e5c2b680ff15de188c73280b702630e2c0988d3c816f1aa461a82651ace1ccc3bd405180a21e0c05b849b01e2065409d823b1bf21c2c0328619088508ee27f90bf194a10a416a86d0832b37d409d86fd1c6a0a2c36290bf085102de3c180b700a203c40ca8bad1bf2126c6628cf109fe3a3c3cc8a69132a2b743868ce511ca3aac59a8ea6832b01440ca849a837737e454e8706832b37d479b40b780a203c400386af0f060dfc6f780b7093604ec0dd82dd059e0b6416a826d0da2081c27f870a82773dcc7fa84290c4e3b2205bc051000e1e0c24d80f10b821abc05b8f3700d2159c27f8ec921063f84300852509c612843cc8597147102de24d8a7d1e6e01a4877405181e2001c02887830276065411d80b682771e0c02883eb02761e64176423b8f0601441f5823b07e21e645348a01139e26cc5a5899487e323b453e423b8476126a176ca39139e325c4d9423b81e201443c18007032a04ec11d8f731a56054c2ed86010f3241aa11dc0f100a21e0c0ddcbb1085104ee53e813b139906562e0804b0712221c21480810329035e0098011001e3372028c78300a230cc67880d7140229f44d9897d07820bb206bc0510f0633c43cc813a80a3035c03e80810f06014400380f1016e06562e086af00962bd41c48e650cca39e206bc0d7093504ee4ff83f70e01036e2b084b51e1e406206bc0f101fe3c8c311850515a2035c6b58c6b113a22e472040d781e2188c75540b79c523312028c0f1000e17043518051032a01341c580d70102399432e8ad1016d035e0ca805101e2001c35180db0f0608ec09d8d670c462b4406b40db80a203c43c180da832b06ec0ca849a870f27bc4b589b6832b0a2c1c38195162e01e20cac50703290e1e5eb8ce48377001c078878300a21a8c06d813b1ace) (q (ReplayFast.packedGroup 6 0x14cc41b82610e320b2419e4217837600ac0968a9b0bb213fc2b885db0122063c33485b9204e0d7a048c1bb025a00ac28c8a9b012242842ba876d0636023c67c8d75099102460dd80910ae904be3b588d881231dfc358802b0a3204b40dd8eab15363b243b68217180633341c5889906360a1402d808f19f2198c264877910b6214c00d834b00ba19e437981e104de303c59282b108de1c5c1d283eb165900ae0dd812d0efe04bc397805709f618642e786f5005635e4570868b0d963ecc2ed85770121186675585d90bb613fc0a68a232081173e09784fb037615d681382528adf343c345456b8f0e273227dc12d03760d6e39782d184ba3b22131c20d1a35085e096876d0cca3612097c785025e1dfc10b82d106b6098c88644d781ce0d5c6ef87d486b7085c7d782d18efe04bc25e8fde842f04bc16881bb025a1dfc764806907ae3ddc30c840d08421fb41ad8665199a004c00d8785025a06ec76483d700d23ddc210866519f23ed42aa877f099212a410b44bd88d6430a097c785025d0d7e6d085da825f0d7c097870d097a38cc886879f0e1a368a25ec35f047104be1af84fb0efe135c0dd82d1025a1e1c11c8fc9082e15ac886879f097a276c4eb89e3133226d425485550696131c235812e8ad73f2425e89b11fbe2734235834b025f240409742cd8d322b645f5412f8bb2176c5f3858f0b0e0b3427f875b029a0ebc2c180d3025e4104159845089f72a6c09644d78f0a0d7c453835f09ae08e438684fb0f3e368a27dc35f09ae08e43868b25146d135e1af877f0fda0b440dd87870f9e2f3c212435f837604b4764806906be10341e98f7686bf04b4168877f0fda0d6c1af870d0e7235dc3c28930899f2c94264435f8efe04b40dd8ec90fda019449e87cf042234ac15982b70842044439086b10cc6016c1378a0286b704b41ad87391aee023a1adc12d03761f3c2108111011d0b463c2812d0eda229c0dd812d05a21db41ad904f025a1db403e81bb04a611ac83c8555098e12a4267435b80fa3f7c235825285a30b4409642638f3e276c4eb826313c5042648b8a53142228dc53a8b25095230bc6b785550e2e132c329818102120d8a168c76d047106ee168812d0c0218c41ad8cb903764432168c6310c0204b41ad8cb903760b421adca67025a06ec7d743498cee3ef218dc7871c190b465a384ce859b1da42c742638952155410bcc57218506ee31b86350c6218043b68262825b1e14096831b0fb606ec2ec85db0efe0b4402b80c5042e0d2439a90470eb61d74129856b0ec2053420b806b08ae0f6c16643498fb617642ba87cf0692305210bc0c50fb610340ad81590f9e3c3c10b42d1825a06ec18d8f810fb617642ed840d02b61f3c838853f0e82161c2c78e1d05a216e41d283d107e10c6e3bf8f310f5206ec096835b135a3b6c0dd812d06b60c6c1af8a61025a42844ba8a3117da1e1c133435f837604b41ad879b13590d6e2ed81590bb21f5c1ad856b0aca142c787841f212d0d6e3eb85db177619b42dc90f4863704b43c38a810636099c1af8a6111a625445188a0d14d626ac4fc83c1062e029c5b3858b0b7225d459280e706b61c5c6ee84d686bf1e6c18dc77f0376176c0a985d9135a015c1af878718820c6a096c77f025a3cc225dc2ff040e09d21d1c8970e550c6e53388db12b628dc5088a6f139a2c5452e412d8f0a04b2166c7d90bb61f3c39a875b04a6163c2c3814d16c204bc166412d825a1ea2179c9ff13620ec44f3412d8efe0c6c02b82f30376176c2ec8ad102a60564787835f025a1f6420682170f9d0d7e6d28fb71f061c1410fc2030d1504b60dd85d90bb6054c3bf831b00ae31043bf831b218606ec2ec82f30bb60564787815315a2015c10b8787025a0fac221852909ee14dc0358297043e0bfc3e1877a842f1cd4221412d8efe06ec2ec85db02b23c3c0a98ad100ae163c2c38b61025e04b422184f70a6e14040358281110e0e9410b8eac86371e140dd85d90bb60bcc18d87a9081a2b440a981591e1e13ec00884f718f50c6e3d4877f0fda0bcc0dd85d90bb62b440a981591e1e13ec008853f09ee1e1c3e7806b07d60e7c1d1831b1b4a080c54181df04320ccc133431ba18622e2179c7850f5206ec2ec8081182a1dfc86184bb082a03142ed8ad102a6387418d858f0b0e31045b086b7025e04a417b82f321ae13ec5eb8ff8863706ec25d80c50bb2020460a877f218626744d680871946176c0a98ad1082a10b415e807d0b1e161c0538b61025e04a417990d700d613ec2868721075e1ed455b879b17ce0c6c2fb88d3141a29ac52c835f03ea1fd45c644bb8f0a12ec3bf8057037617640408c150bb6430c3d487370102107c0a98e1d074a08441f4823b05ea1d1225dc7850efe06ec2ec8081182a430c4f589ad17f22672220c1a90bcd0856067832c83771ea40dd877f00ae189431b86350f821f1c6118441042a0bec33784ba88831f1c3e081bb0c4a18d468187730dfe1c140a983418eca110210ac1bb0c6a18943bf80570f821f1c61187870c62180410a846b0ade0be480f42158f0e06ec3bf80570c62189431b86350c02430c2c785870b9e04bc77d80cd025a08541a0456f810e15bc3cd879319ad1d9631a815302f6177c49a866f0a1515be53388db146e28445378aa31399085610a806b042a15bc4c38765110f) (ReplayFast.packedGroup 6 0x22921d8c6651aee003a1afca7511b6256c5298a5d13ce28dc4bd89b1139a135c68a836107710a4e149879f13ae25a44da861d16d50a4e51b897b136227341b08b6a84c70e3c136412d825a04ec0158a9b1d5617642ed84ff11c6098c8998d351d8e36242c7806b014e09fc1af825300ee08041418127097e3ab40ef84e70432096471b82930e1a0e1e34b823886bf04ec3bf81591e6e434c20686be84ff01f43b6815c84c704b412ac255005504b61af8631027600ac09691331a6a3b1c2c7902f0a0e13fc471857100d6098c31b8635027600ac3bf856f1f9201e413f8f9085e7019c03289150e16141c82b412d86be18dc31a802b0efe161c2de812d182e22941778de10d0a1962096c35f0b1e40bc09d84ff0a0e00ac3bf87c10f0e1f2c1c382f3018e04b403542f38b1e029c2c385bd1832357403c817707620e4422a8991120e0bcc5a6879f1d3627421d8c6a71d810e1e3e587870f8204ec39d863106be163c817857111c613fc28380a70056161c2de86370c6a18043bf856f070e072c06382f719a601ac22b82b920990e1e2c385bd0b1e2d8460c807900ca2b7c81c435f8c6e18d4318860102761db4264813b0eda0c6c185c02b0b0e16f428c42698f0e072e0e589e513fa272c6a28a3483972a0413481cb07620e1a0e5c9a512ca265c4d0833d133504ee015813b0c4a16d42ed8db10bb21c0c1858c1501fa01fc2b0853b0cce19a427587db02e2072c092858a861704ec87d802a827704ec3d442d18706323212ac24d06bd04ee1688255088a00ac249878715a217642ed858f02b204ec03483d70eca1d6c479413b82b2160c27b851f02760814347413ba1ae066c47480791136006c09d870f0d4e2b7437942bb87d62b3212ac44505a21c14381802b091e37e47db8f830eba0a0410083a5057638fc206825506151d9620f8e088e0b1c0c3bf82d1088a00ac54485d90bb63b1c47181590e0a01a41eb875d1e1e447c2858281040214ec71f82bb0ade095612a90528ebb38745ba47058bb605642ec88e30b1e00ac6c48ec715121dfc2c184f7013e15bc3828011045e07f470e81de8e0b435c46e879b03351116168802b088a124c382475b810200ac2498a9517b2080c14086a71d591d163538bd88e0b176c568815318311bfe4d888d51399111616885db02a61764568802b183211ac7db8f83182a0a040408ca3088a414c10c876e888b328c75681e10cfa3e8219ec1b1069e21e2168c77f1e621ea4168833d0c6e00ac6a585bd092634d40e68ec70c6a111420683d118be1c841d286ff0cde0c6c04786f300363de446346ff85961f0422b444585a218c40158d4b0b7a124c2c780a708891afe7da84c91bc201d418d868786ae2e8207bc0f71d8a2e9a19ec33d0f5119661b08be6867b0b4401584930b1e352c2de8b610bbe19640538935075e1e1c19e46598c6e18d4015866f001e13ec2854217902a0e9a020ca810d4e09b413981e10082085c18c89a112ca039c08742d18efe0b44536877f1e5d0b463e382d08b9f37e439045778d2a299a2bac66f08850b4616887a88ae3119c66045158a2a143c326426593861964132456f8d66013427344fb80ce123c60c42d18c6e18d4318860100560b44337800f002213242bd831b0036231c36a8cb509f6149e8998519958e378227dc46b0c6e18d4007802b0b1e3064033876485a318dc31a841f05a213ec6fc8721074a09f470044fb8c6200ac8998ca30e06107c31b8067091e07342c780a7088a2a5c3c383d10bae0e9429382cb0a9211441a1837709f629ac5188a5912ea271c537898d16061d5c07388b089f71e6c267ca7514ce2974387878e888b1e1c1a0cec517890b4620f82d10f0e1114752834102b60e9a222c02b00ce123c60c858f02b62aec05383a7075e0cf619e8f3c868300ac31a86371d4a1c8403c84851946107c31886010b0e30642de81530bbe3c5479384ef04ee0d046708a3086831afc744879b20850cf67a5831685a3328c20f802b05a20cf41a08dfc867b056c0a9806b04fa0e9415882df04323064235876e85a3019c2478dfd02b6306210bc9c112ce1d9c4db41bb8e1e2aa43a9829b1745055e20a873b0f9d04b6695904c80571dfc0158fb1005604b43bf876d01231994043cd7721a500ae0dd812d0efe176c54d8eab0bb213fc015872f00ae186416885750dea15dc2b7402b825a06ec0158eab0bb6021c0488217024e055c10b812d0376176427f8eab1536176c12984450e760cf2222c12d153606ec755800f0022429a19ec5771a561a1c0a88790842f04b40dd85d909fe3b2479b86fd08890246043812d037600ac75585db0122049c10b81578732055c37e821f00ed085e0dd8091024e04b4043802b0bb22a6c2ed86130b1616e410b873b0d82229460882ef1bc21a2c1b081e115d1085e01581bb0bb202442ed86130b1616e40438e17025a2a6c27f85711d56085c11c879f13a6275c4b4878717da26d210bc9e7146e25ec45285771a561f144ff8a990ad502460dd812d010e2a6c2ed8ec90eda056414286fd011e33e436587850e1a133a043c12d00562a6c0dd85d909fe15c475585db0a32024403e817f1aee0e640ab818f0eba0a5c03b86690fb6074c14185b9010e085c18782010f0e1efc0ef8ead04723b143658219047e1b4c10e8fd30cf21a5c34c8dc103ee)))) (q (q (ReplayFast.packedGroup 6 0x214c017885b14fe0f0433b831711aa1bb43778d911aa607b443640d382a2358a04fc0d3013e18c4300877f0b1e029c13440d3849a00aa04fc6370c6a18043bf802b006a015c020876d199a0ec43378fb500ea198c01f84e709d215242de8b5d1bc1010601a802b0efe015c02080f7013e124c24781cd0bb1027e020803501ee1f6401580d315121e1469a877f00ae17642ed8c4f02ba0b8c04f8ecb1b99027e2b4851f013e1df42738303009905760158a89006a1f64062840d07a2056458f87cf08ae3c3c02687350ec2091207bc0d300821dfc015803500ae17642ed9133039603dc857858b09ba42bc60a807f0056123c24980350efe1e1c0ae8393064e243c550415d982a020403f815d02a23e640fe879082bb01ac0ae820705fe005474640f78efe034c01591330082072c3c2848f1f6e3e0c3c38df904020cac19280a701ed072e069802b226601042ed80350b1e362405381cb0e6e1cd43d4877f02b20c6c6f0807521a63ed434384c883971ea4020878701a6163c053802b1b1234d489985d90efe00d402b81cb0ac613dc29d84e700d637e4026904b01ef0d0c07b41cb8f0e176c0ac858f014e00ac6c491330efe073c20f81ca839f1e1c2ed81590b1e029c0158d891d8e44cc2ec80350efe072c3ae812d1bf201342b4809f09cd072e6f0807521a63ed426486871c1904b670e875d05f23fe479d8df881a70104069812d03961ea20e6c7d9208e30542b18b3b0ee60c0438441cb806a1f64062802b092611ac20687cf20e21cd42f081591f3905ce0258c12825b1ea401580d3090a010401a812d208e1cdc39a85e115a20564221413b8f0e2b443c28102825b01043c3802b01a6124c235877f006a015c2ec85db182a14ec0ac81530ac61e1478b812d16c204ec1f58173135e28d44bc89cb150a2b320b9ca8105b23ff466b8cb7084d04ee7c18fb7050200d401583a505720ac466f858a825b16f409684eb014e012c7b08f3117161c02096c1cf0b7a04ea069c255008300ac01a86350c6e0104007873702e6344c096848f1e223a3c859815100d60bd40698cde831f012c137417380823b1c096c635008218dc00787a9002e00d4015815b1d1e107c1d3850b0ad2147c4ac823a808318dc31a802b025a11ac2498f9d025a010431a86370056123c24280790b9e42bc6898493006a1dfc78891330f0e32ec55090b30f22383c19384d503fa25641c9412d8c6e18d42ba80411a6a18dc0158a89039a00d42c7812d0fb20bec20a8459063e115a096c0410b1e00ac54486310efe029c3c383411e61010631b86350056010423584931f3a00d439b80411a2600ac24784930efe04b43ec82fb082a015c3bd877509aa1c2482490b2825b0104015848500f21ea43bf80350e6e00ac249846b0c6e18d420f8721050e0ebc0288235045e400a020c6370c6a15d431a8035005604b434f8d4b0d1a30f45ec85bd0b1e2d846ae85df0a16006410782f900821f6420a83f08083163c3d4803505f22d84053877f0c6200ac20f8b0907520e3c16980411e6104ee4dc838d026d04b601a86350c621804015877f0b0e306427d858f0b7a01940538d5d02e6177c2858019025a0a5409d87d905f6105446b413b8e6e072c211849f05f21262096c41f074d03de07b8f30806b00d4312802b0bb616d409680a10b1504b609d80350c4a176427f802b1b62176c7558a9b0b6a43ec235812d1aee063c33587bf06924102096cc0f00fa1cec179827e806b00ac0968493091e00d412c813b05260a24069870a84b300ac0968293006a123c242813b19160964386835f1aee01dc22282830402077c10c838686bf04b401a829306be00ac249813b191611ac6074259825a00d4149835f027600ac242848f1916124c2358c0f1aee01dc2228785024e0194141820115720c9419581df1d5a161412c869c86bf04ec0158485091e322c249807d0eda1cec03c90390e160adc3c885da85bf0cac19381fd07250a4e01a802b025a123c09d86310c6a18dc1eb80c9001e1cec3c38abb198602942eb815100d633a4069c2b9056e2ef201ac12d08d600ac24980d3027600d4601848f06be0a2436986771f710a261ff85da81a71e1c096846b0056124c09d8635006a18dc007876d0efe18c40698fb106be1cec00a8289082a3ee42358493051243e423586770cf607845cf81f307220bdc16f821905250b7e247848505e20b7c13790370add0e464c986e3131d0d7e4f189e717ba2772144c65d09ae0994371865a81a700ac55d803582760f5c645877f005604b41eb848f090a04ec1448d7700ee1e1c22280651f620d7c069878500690d7e09d802b025a0a246bb83d70f0a0ee201ac48f088a0a5c093817f092611ac11c83910e1a1a5c10c803506be251c28c856f89ba162a28cc1fb04de09c417e838e888b32842ed43b9824e124c23585bd0d3a012c7de867b127e1e7c7924391869234a2144c785088a1dfc015812d0926123c242846b02760ee486280110f0e0a2439d82f30d962ae403581cd0da60acc15b81df09ae2a3c038839108a111163c2802b025a123c433806b0b7a124c1eb848508d604ec1dc81270889135e33b826584ca269a1ebc13b025a11ac0158493090a0f5c31b86350cae1cec03c83492071111634e8039002241341a4c6d306910f5e31b863507731db466688991eba) (q (ReplayFast.packedGroup 6 0x72c1e582610aa60994187821b0b2e12b457685990442034a132c9cd11b6256c4d8834b1ae60ccc404839703d21bfa12dc0350eda0966015887e84ab00ac3008631006a1db463f81070f0e073643f87e90cbe1d1c15e81cd047203dc01b84af095a2be483d8254839b276c478892d13be279c84d80f7095e12a40168bdf0c9a1ff428a8880820f0af43c38239020e03dc01b87e9095e12b432f8af920f6073412acc0704a71e7c4e641cd95f2276c4f189e7213636f40168bdf0c9a145467181cd0dd62f1a083ca15020e2752125c037149a270425784ad180d09161f6835107de3a5469787170d29041e4f68939117a26ec832835106660cd411380e901d6253201ac02b016e18c46e8802b006a0af430081070e6e1f6417d80570f0e1dec2a48c49048a293c4a4864c848b10b42cc8db90b2e1e6c0e5ca6714a62734257864d0ca62b1c07585f306c5041e0158035057a18040e79011085a072c4868a4f14c225242bf85990b2e193c08384af03023bfa0aecaf902b907be53381ef1399086e2f98bab0afd073e0158c48806b00ac05b8034839b17c46de8bdf04c20f0c40440358f5218c46e8802b006a073c26080570e8e18040e6824518920af457c85970b3236e483d821b0f36293c4fc8a59129236f46e48e191ded086e15e8a6f13fe299c5298a5d1b7a1b742b584af01d203ac54683cb10161b7c10d42458c6e18d461e8e150b9e38020e6c02b0c0200d43a38c49039e130415e85970b3236e483d8ab7039a17c4016864d0c9e1454295855903022a7a0e6c02b0c02312457c85971b7241ec55b8599057a29bc4d889ff14ce36f425784ad0f0e273407480eb15b207320e7c6010c623d34318860116dd03de2cb87e8806b00ac05b803480830ba44c940358c62374407b80410ce60c3c01582bd0c0200d450f890d12a2293c4fc8a610b32165c5a38dbd095e12b4069822e806b010433980f7061e00ac15e8601006a28844aa891114a227ec5318aed0b32165c5a38dbd095a034c3c389c881a72b1c07580e9151a206c42f80bb0b02145424040358f0e18c4069860120f62be402080f7057a00d40e782358f3615aa0e7c5970b322be40f784c1061e29344fb89731b7a073c2a7871319fa1d544c582e104161a9c1be873c839f166407480eb158e36e42cb8a8d1032206c43480bb096635242c040359b72165c2cc89eb006a099c07581cf03df2bb412d8aa8839f36f45058551094a073c36c88ce81a700ac3008a1d0e1e1a5425784ad127222f40698aa8808318c4015860120f6010451788c1142a28ac5188a331d1227bc5168f41169e36f45e1878f1a2a1b5423a854f0ea612c41738ef2808300ac300907b01ee0c3c15e81ef15f2165c2cc8db9008229ac52789f914c229646de8aed19d60884117c787138d088625680eb01d22fbc1e586e7043707ac33c404183a200ac30080f7061e07bc2cc859715f241ec10d804114ad086e015860101ee0c3c0f7859915f241ec5bb84750f36299c2b58aed1a7d07be50c8a1f13da288450e8a1b0daa2f945bb870f1552230c5ca87531d6e218c17384da839f15542528b8d0882194a07bcf3101ee40420e6c1cf07962a3413c81cc83a31e6c53a41cf895e36f45b380e907962a340eb81e9039b34444058e5f0c9903de318860120f603dc4578927135226846d986950d2e12bc2cc8ad90f0e265a07bc02b0c0218c415e80f7143e293c51889f914c235cc1ae8a4f121a234c4a48a6f0c9a2f7c0f7862919c503de318847701ee18040e5c5990b2e2be483d815d8f361a0c55484af095a2b642b540f78056180483d8631117a285450e870f15522f0c2578db301a7166456c8afe80832aa425784ad044100d65268a07168e28aa015c02b006a010431287d71c25027e2068fcc8083010454d80d3013e00d43978619114a3f34020809f06b600d2069c09f006a01043978787018a1db403e802b0f721dfc75585db0c2603dc89982530b16034c0a8817505be01e207bc0410eda01f404f85db0c2600ac07b812f8b52162a07bc02b01ee00d404f85db00823aac3978787018a1db4249846b00fa184c3dc815d0b16034c0a8807904ca2ecc88c40f780821db403e8253013f1dfc01a80570082180431886350c6e027c07b84c9006a1dfc015805701ee1cbc3c38e0d025e149c177412f806a1e1c706877f0056015c3ec830b08d6124c2bd86770cf61b4c0f9824b0de503de01a87d900561ee439782fb082a072c3bd88d70b1e13542c5409f8c6e18d431886010efe00ac01a805700821cbc04f80f7182e19bc0048fb5114a004403a8663198204bc6f080cf0b7a0d6409a412f8022198c1b38b970362194c2a484e71cca11ac249857b0cee1b4c3d98cdf05c210da07bc0410eda027c3bf802b006a015c3dc872f22661f043c381cb01a234d42c5846b092613543b98c1b0da60e4c7eb8e3703c21e7c33e89dc81a7288c03582f519bd027e04f80f70cad027e01a802b0efe015c02087b90e5e1f040e58867006a0104397802b0f721dfc02b87c103961e1c07b83e1013e1214249863703a20e3c069807922321b4c0978c1b05f208bc26c82728397288c03582f50ee9057655d8867225601e207bc02b013e1214249846b0c6e18d431886010efe00d402086b90ba2086c3b68ccd076222641c5831b1f6a2294264808f00ea) (ReplayFast.packedGroup 6 0x176414b82f182a61ad2171c08b006a0b7e73588a484cf33ac70c87fb104e0cd456680e90175096e3d48dd100561d1c3f68c490ebe00cc57c825b12a2293c4a48a6f13f2271c186810b17be099c1f58e5d17260b6438c8b5708e2301216ccdb31809099e04580350f9e2b6c3a0425b956e06ee3cd81bb1399091656d87ce821712bc08541cd84520fcc19941bb8e1e34345768db31552326c57c828304522b645468599103a09a436a8be518d206ea0e5cd0d15f21d4c3a88e5f0bcd00de13087ef01d222ea019c0370066166c47e40c588423e14330408b805602dc062808b0f0a1fa2096c3e311c6096c58384e2820f3aac03c40f793b627041f689f2818b1db404587851ba1022e0458c7f0eda3cc2045c02b006a17440458127025a21fc08380c50f0e08e407b8deb0f3e00b4235879b1af2278207bc593057a256c46d891714a6279c4e689ff06a20fb454c8c21066a0a0c72e822701d20f2c07b860704c2203c0e5882d1012026e04d821a820f00ac01a808b10fe04b40938239039a1cec3c38ae1020e0af46dc8deb0be200b42bf879f08d6029c576892d136a1a345ec8689050601ac369806f0f6a21641d7824506860d2c1938998848b1ed41d789b5057a1edc0f189d1080610545668fe912d2260c0e182f717fd078e0f0842d0bba082c0f141078e7619cc2c982bd14ea256c46d891714a6279c4e68283020e27fc06984150c0e2a3413382a5048a36cc5928268854b0d541a58357132626c41f3897a848b181c4e6891711b6256c15e82890b2a039c34c8b7f12f608644c982f107ce01ac4d886ff02c60912144c59b0d260cda133c1e10d1a1a2c23586d30afa19145b88d10848b0e5c1db8333044e34ba083c59314ea279c4e68a53122e236c4ad82bd085a2a641a883ed020e3f5c33f897b066a397411383e70b2a09144d841cd81161ea2096c0350116164c01582bd0f6e174409682890e8e03143c387a90d72073411c8267053337ac7e98933005a11f423d85f10afe36e4305860715f21e7c70c892d136a39143fe8351015e21c413cc2790c19099e4ad88db122e294c4f389cd13fe181c305849704cd0a2609680350116049c01582bd0ba22be411c87a90d721e1c49088e102ca37ac2f8893b1cb63f4c2f88db91b922bb4144904f052b372458180d905421e7c1824289876a38645ef892d102d05962c98db904722be453a895b14a6279c52e8885139a24a4675828315da1ff4546887102ca034c13c859b094212b427384e30b96012c2af899282cb2be41a88164825b0964045c0350eda0a240458057025a0a4e04085db0bb2054c60a8c40825b1db401a80c50e8e0af4015875f1b822bb40968951149e406c4a48a6f14b227e423d847d17be38643fe8b5710ee06bc30b412d806a0314096879b13fd04b63b6875f0f362bb46e08af9083e00d439b807d02761e1c3a38ad10eda0af44ad8a53139a297414187fd151a098443b81d113620a0468885d919de04b44c9428194ba1b744ad8af90afa15fc23d80a71dba156432a81a5035e06c4404897b19de264c1be8c6e83a31b742d88c5882bb2be472d8809054a0a8433c408b805600d43b68289011619cc15e875f05022adc0ae8a6b13f21db4537802b129200d4576876d057a1e1c4e382830eba0ebc75283d10f6a14344d586eb1ae62d5a0aec75f03a22bb43878c9b178636cc0ae428180561db4144875f1b722be401a841f011619cc15e842d0fda1f3c3c3870d1b662adc140895114d6271c5768b250d2e1a54134825485031d7c6d98b2515da1a540e8815d9b722be4686826902ba1662045c395057a328c57c875f156e022c216828112a2406c4a48a6f14d6296423e87b50cf2036472d85888503074457c870f15521e6c1408a5c8117107c3f687cf0e1a0b5c1d283af011608d67f689fe81170af414982350d2a1a5c5768db915f20d441418ba915ba02240378a8d04aa20f43cd8a7501162972149c94914de29ac7408a5885131db40e742838c1639ea13cc60b0b2a03a434c827915210a066868be50daa1b740ea875304820a6c17587f5109e35cc13fc81d03ed09e623a84f2849736e457c8a4d128a276c12585970b362bb435d416587da0592134c60b0ffa2a3443186490afa191482c8d1081172f94634808b03ed099e6d98c0684cb176412dc8e31df9095625684af1c9105966758e5d02c9086e1d9843105320e6a0e5c80f104e01542f7857f1a7602ec0ea8b5482cb39442f3880b076610c201ac02b016e18dc31a8035002219bc0078fb50c6213240158601114a43cc18d8039811e00ac65e8011001e00fc42d8853005e00e40e581090036015c5a3857d19f211ac68484e682132ebc2be8d490a2a15fc2cc8597158e354c32780eb095e059c1b18109044a05920e5c08f0022003c01f885b10a600bc01c857f005a16645a385971aa636f43268bdf08d6352428a8cf9095e15242738057003604240b28481044a341a084c0e9095e12b40758a9119d6088438c8696806b00ac05b8787006a1db431887e904b600d43b6863118fe0954216873b057a180449b81090fb20bec02b877b0a92165c2cc8db90c9a17c40e54109885a0af406985f10f3e23c44ef89b50afe165c2cc8ac70c9e12bc0758efe81a729d44ad8a6711b6245c4f389cd021213042cb859915da12b456c80e901d6))) (q (ReplayFast.packedGroup 6 0x8140cd40399b662ea431487510f6a397c2fd8aed180a0fd401b40358f5200cc0108625083e1f3c3c287870e6e3dec53c823f14de008453389cd146e1cdc53a89170056289438682bd0c8626b464d8695095e00e4651803514ba0f3c2678753085a1b7414d855705d6212443b4039804218945688bd700f2435c243874480671e143c38f310f521efc019403595f2256c5378a6713fe29d452e84cf0aee2d4c57683510dba07bc01a40339ba2014401c80331c49014620f80210c4a2b443eb805105a60e940458b91057224ac383408b8042189443e809b21ad014620f80210c4a2b443ed80810116026c86b80791c3a0814028409b856a1d92019c039005600843eb87db189218945688ca300662be43e8841f057a19e46e481e10116086416983a5075e1ed43cd85fb12a229ac1868a610d320cdc57682208117107c010862500fa02047c4807921ae1d9413e8fdc807300ac01086430fae1f6c624862512b6236c53789cd14ce27fc53a8f7b135a326c3878695095e07bc01c86a7052500e65378351122e256c52e84cf0dba00d62ab8df310e5008601580b70f0a00e463f8021006a322c3c380390fd2022c01080390136031406983e50056008401c80c50136034c01a808b10fe08e46f5879f0be2048c093842d005623c449689b51822278c0bf857d08d6095c05380f70e1a31d43448ae11a563fa40a681b91306068c43a80dd10ca266207bc5f10afa11ac47888b50ce62ea46d9813b13321a341058caa81a700d40458127005621fc11c842d0ce62734452867502460a9407b870d15c2034a07bca530216273446d895b1b6603dc59640d38472294c53a810b139a236c4ad842d0e320a2406980dd01ce16544bd8699037a2b640d1845d190d03de53a8db314a6042c4e689e7122e236c4ad83fd164a09a4069409b804203140158039006a17443f4887f024e08e407b8a5313fe279c4e68351013503de3cf89db213627444da8351005a11ac3448d790d1a1b4c0f140c58f0e00ac01c80210d72022c3db85d1018a03dc20b8fcd0ce903de01c87e9005600d401085d10f6e022c35c8039018a048c12c842d126e03dc3cf802b007208e401a812700421ae42e88a75139a051c470892102c9051e38c8ba481ef279c84d80f70afd048e3ec812281ef277449d89e302d60a52062c7e9047221fc062865f10fe03dc04d835104a5026e57c82530066042c14183ed1842394472e83350452089c54680e91056026c69c40c5818a270207bc9db116a23c449689e7213626d460889dd02fe15fc2be847d1c32042c0a380f707e62a34130880b02ba36f47408298828f03645cc40f793b622d449689e7213626d44ee835104f215fa062ca4d13e603dc125835105c5024619a80e90ff200dc4168147043500e6010808b01220084045878700722a6c6564039804200d40a487c90072141456b86d080730524210840d07d600ac045802111662294706800f002600447da808f184a43cc01c8853005e216c0dd8607018a15fc16c871903a106ee21088a5005622cc2068c25005a11ac1a883eb1cba15fc00780110026216c01788530e8e015c5cc82671af222620a4c021153600d45688021119200ac0458cbd114a383400980111f6a023c25f8853005e43cc42d80390c16181c0e7870d0e5e248400d857d08d615fc6d98ba9014e06ec339823500ea04ec87f82ef0df6134c1e883270d121adc1bc8148846b2ea46d9857f0afa08d40578b251b6d08d66d98d970c0e182c6ea82d907e609a20ddc02b197a15f46cb857f114a22643bc81bb1d020f140e541cf98720a1476441bb805632f4452839511321de458180d90b921ed2010cf310f0e00843d441b397c202360ec823c804337440158035004231242068ad1011606cc0dd81cf201e015c3ec87cf0e6a26f404687630d11023620687d90f9e1c34015808d07a22a5c1d281530c123aba046c5f115f600b479f810b011a1e6c4e38a5913560a0c34b8475157a2a420e7c40d011600d452887d90f9e1cd47358fb4837700ac0108035189206cc2068ad1085a022c55b81bb039e0f4454b83a502a63abc102820d0521073e2f8879b15f615fc3af894b0066042c04689c7017202c4084834b050618342ca86950d321c641138d390dd60f1c3da41bb8be21d1c65190130afe1e6c79f87b50216271c52c816b05061eec581847d05422d5a0d9c40d011600d448b8a5314de299c0dd8a750fb21f3c39a82de806f203440487f7006e03a46ef413b9ae62af40d9857c80433cc43c387a91ba238b412d901100ae073c11a802120221edc019813b156e17c40168283011a1e6c530810b06a215fc0538af9111a26ac0e6828085c708a4199428186a219cc54688190ffa217c44b872b1b662ea43fb80e9164a0cdc24082230a1a26341058918827729bc09d8a6683a30d4472e828302162be4546881b180a2b34001800501763a5469c413b94a60a0c085895b00662be401a8723151a1d8c344846b0afa344414b8f82804308d4716875f0ba200cc09d835115f22bb455b85f1005a15fc3cd895114b222346758e1908f600840e882799cba099a0e8c3510be2386467589510afe0a0c1f98d5916ae20e40578278827700cc57c875f006a256c5298a6f14ba042c1418723151a09840e889b105c601fc4398a6f12b604ec1408d110bb6) (q (ReplayFast.packedGroup 6 0x24ea062c383023216cc2e180dd018a0cb41e880d481af009c3538b4881ab2ad46548058818b082c0f085b30232170c06e80c50d5a016a062cff3156a166402c8c3f168a3d6a04fc9230bc6291a04dc09304e6114419d823c8127020403e82f704e601c4228408f9d963c1403540878b363fca02fc03b020607f4118827080b70e0c0258327065221d41e881fd00b609cc17b84390896112461a8133186216cc047800900be1e2c077803b096a3c2a02fc04b07060c9c02d8273089204cc17b887507a20ca40fe8439089630d4618808f001216cc3c38103002e021c660805e811f16cc07980ed033e1e2c01d801b0f9e3c2c38684a1193a15da02dc05b07060ca40fe809a80b70e0c194825103fa0c9c1ee83db07a221d46ff804b039206f421d844d186a027c09c89b90b66016c040823305b61e2c00d863d0f9d016e049823d00b61e1c2ae80c509ce150c04740c587c61494664849a813f012c08e833f047a020416d8c650ae6168c25f80170205026e1c1832707b60f4404983dd009604cc19f823d05b6023e55c87a8810f0e0c043832707b60f446ff804b06060bdc2258449001e30d42098133186215742d085c309ce04b42928cc90f51021e07681bd18dd01d62dd8d4a80a3012c3538d5480731c4453440358306060419a403380363d12017c67708d63622015c1a9163a2d92010ca271122297a00dc02b016e00cc00d80210cca3ec2010c01b14f23f5400d80330eda021a00dc033004218946458033007200bc01086250036055c01a80510e5e048c587809e80a30084312803502ae01446bb904e806b29d433a8122803700cc01c802f0f0e00d401086250036049c015904f0e5e1f3c1098075073242f403884250bb60b547b981510da6041c0ef81e10cf23f4a03ac6f9190a1dd201ac0210c4a00cc00d8127005e1e1432187b70ba229d44ad89170f0e299c4f38a3713fe27347eb83511d5612fc54c8b7b0cfe25ec075822915da31846a08f5880370084312878706b6006a017c0330072023c3cf80210c4a1744015874700ea049c3c28787006a055c04789d5116a23c449689d713be26d4608817f082e070458783990e1a0a5c6d98ba9013600bc1a1851105fa1162017c02f006d026e2fd8e5b20da24ec235828f0d11023e01086250f0a023c03a802b144a1e1c53389e7146e27fc4e686750f9e1c3439d8c73114a05fc0e0839901360d0c847409b852e2ea46d9891711b6256c01780371a4626c4765845705fa024656e8992811f01d421680210c4a049c01585d10f0e00d203ac747004218943c3801b01aa201a01cc033153600e2028c013112500e63c38038805f397c0178750807300843ed87d70066006c799802b00421f5c3ed801b0ba218940938785006b190c3db803511d624cc3cf83510c861edc45a88f1125a275c4ef8aed00720ccc19a8b2d045203ac2568d410b2d00e64ef808506a2275c49688b511e22bb432187b707ea0fcc54682611a821ffc2cc8b470b2e40c47d18ac7008e03a419884a10b860f2c0288fd31736260c6eb83e708d626640d583c1062a1b8445f81e9007101465818dc902ba3a040f585fb101100d64e68a67146e27fc512895b11b6245c4f383ed06a2397433f83350452089c07580e90796165c6a08be30a5a36cc048802f8a2e128a00dc02b0eda33346bb88a5197a004c007808f00ea383442d8853005e006c1a8878509922bb402886e30dd206ac3d78bd501160fac1fa8035151a1c3442f8b2501ed022e59684310e9636ca028caed06a200843218e5700a20fac1fa803504c21c344398751164a397c2ab4051970a0ccc5c98335044e03ac0748a8d1a7600e62fc880a806b008431281ce80673cc43d4878500a239b401980210c4a022c085803513f210341224035811601440198e6d021629845188787138e00d41a8813b14d6026c375803881372984535802b143e28c41a8842d0a52052406286e90f5a1ebc04d857f17aa0fd406b8b56813739741998229013505265308a6b06a2328c01c413b8042189402b85650e6a1dcc3bd82b30cda17642ed81710d6901463c280510f51042e009800f0022231a028c0210fb600d401980510116298408587870619042e0158a1f146200843eb8a6b0fb627e429480c519461bac37487ad0f5e15fc5ea80d7013608ba07bcdb30901035e05389f9016a1b840b389751356309c069c37d1b750316518822f007300ac50f8951121a234c294807f1cae03142fd85f90f6230b4280809b0072074c5c9828907ea03a419883cb0d31031672b895111a61ed41e283c30136397c2388757085e2cb204dc951121a234c4048b5701d637ca045c79b0069014601080350066189473580d6806b1e143d4803300a20084312803500ae39b445285650e6a1dec3b982b30bb20bc42ed40358042189401a840d0a621f3c56d88a480a300843eb87db0f0a00d653a8a6f14ce1c3c4ff8a370d2a245c46d895b0042190c2e8856b0d2e12b4257872304aa30141fa881e806700d466380351e7200cc0108625083e1f3c16b83a5075e1e1401a802b00a23a941e885d90a36434462585c30f363532028c0330042189420f87cf0e6e00d480780210c4a107c3e782d7075a0e940ba83af0e6e1c343c3878500563cfc3cd8a1f11a624344a889c713f228c418680390da6328c5c8809b2172) (ReplayFast.packedGroup 6 0x3b7c2c58d4703b3031c03b41d19d562b4403b41cf816e34c20ddc28d075506e620b8415026506ce3458689041a1254035419d8bd628a203dcbfd05aa01e6205813280ef01dc03c406386ee336c765806280f301ec03c8132829b05342ef419b8392170c168408d8d5616fc3c1804f011a09ca0cbc18f04c5060e153830680a30df402841718d4e36b20b4c37b0fc21e5a0b3c79d137d0596242858682c31ef43d1871514850576068858a82af093c6968d18825b1c64096414985660c22099cf2115d6006c0998942828b184425482cc82771dfc79141398b821aa470141338f3a2292096c64d0c9e2a2c5468553105620e40a284f10ba904a61fb83350f7a0374300869509421692093c5bf009630d41c486a300fe01f473287710de202360468274818b031451b411d8a4219b208cca270be229f208ace6519ce199a083c7e10b820aba081c1211bd103ce00d80f18f0e26fa077c9410036257a076c2371195035e2db858a818b25ec06289cc8197179453e40c59cfa29f204ac3ab074a06646524093993e28a2047c9bf07ee27c2042ca0113663a6c53e4063a09601aa02fc9011782444202dc6e51b8500f633c87531d6e0a6c1208ee48027248c5238a530bc62892008c48f0b21003e0cf80d480130e0c00780a70026171c2e180090b7a16cc0498c6f034a06f402d80f7126e00f40088161007f0f44193403d944a28dc52385e3165d0046491864f0c0a1e7457b8c94801f00240258383001e069409980c1002616f42d985c30022128401f803d18662ad441f857f1cfe17c43238a7d120601643078b0a807b024c1c183030d5a1bc401e8be1003221f201fc0130b7a170c00d8937007e027c512403f926e027c12f80848023003c00985bd0b66170c008801b126e027c50a855b142d00462d985bd0b8630cc7f98ab50afe191c2cb400f802616cc2de85c3001e128402f801b18663fcc55a857f0b2e17c47af400f8026025409480c10126023c00780810b6616f42e185c70706012c031803f04e600445f081d90f0e0c8c01e87e51711025600985b30b7a170c2e3806300b5024e00483830196070c637408f8012012c1c181bd026601f400985b30b7a170c2e38063007e2f84008832308221d6201fc06305c20c0c02f801b18662ad441f858108d615fc2738e7f0be21524481875480230e0c02581b304e5003e00985b30b7a170c2e3838300960044060800f01ae023c17b803f00c703dc02f403f81aa09cc35e803f0ad21ddc29284e6807f099402f40118026171c008803f003603dc791800900960e0c09982f701260c8c5f0403f802616cc2de85c300bd00f61c1804b097600f4035401180960e0c00880130b6616f42e1812901ae023c01f805f926e018c04f8984807f170c2d980d50b7a171c02580f704ca00f61c1804b060615a437884e7090600f2009c0090706012c09c8b3900be0b4405380cf018206940de8013018a0044076803f012a03c407b8e6509d215cc29084bb00d500fe004804b070604e4060801305a206f4062801101da069406780a7167200fc23385d9012903b62d284b71ecd031600980091da2012c1c180090272033c053805f167203b400d80f101ee03bc17e806b0aba13b423580c481df00240258b39070604e406780f101ee030402f827317c2076401e8207096a3c2c03540ed80120b440d2804b070604e406780a716720256077893700c6027c50a8a170b2a156a009c00905a2069402583830272033c0538b390c02004c67386af01ee24dc031c09f0c9e248c512401380120b440de804b070604e40608b3901aa0044867804b0706002416881bd00222ce406a805f0026018a008c1fd02d20042031c04b0706002409c80c1019e23743c480630d5e03dc723406396921f4a009c0d50032004c04a87850f0218fc0318d511e16020a06ac63d0036190202fc3830196070c61840098012017c35780f7010f1e146984009870603540799133020e029c065811502060024043846b0f0e03162c08c32801315842b38009081e03b2043c04b018a035406e84e509421e1c043410381aa017c35780f701ba1e1c0814107a266017c35780f7018a03741c1804b020e30c2085cc5114490356899805f0d5e03dc06280dd0706012c06a8e79020f06940e480ef926e03bc49b81071d4628da083c59b17d212845238923005a310c32a41039fe618142cc40f78036018a06ac05f018a0e0c025807f037a30c405380cb01aa134425f8467033a067c78b8669213224dc54b809f10fd0356053819d01da067c35386ad01ba026c06a84e511c6426449b809f01df28545f48a16813f027c2bf40d5833a3c5c06e846b07c6426407783af07a20352077c3a70b0221fa04dc5670cd1017e06283830096017c03f80f501e606f45a48413013600643f8409b818a0e0c02f81bd1862032c07a80f3009601fc7328197033a419c04d8d5109d2081c191846700d6148c1d38af30f51017e02d80c50706012c06780c10196045402f9067013613a425a84b70012040c17b8b3080bf00640fe8b3f1666004402f84b90fa5026e83384831d9601ac17e809a81db3b2c348806a818b04641c18327018a006c02583830232035c08e85b30b7a170c06e83af07a203b406a83030fb22cec3788b01082e01c2076c01b0d5a035606a8a3714a62fa452340d59246))))) (q (q (q (ReplayFast.packedGroup 6 0xb6e5098a690f0228e4254878319650b463398a13051613d43868f94859f1b2c367853f0a1106666678742825701d40e740958e061c2c03282b7055a0ae419582cf074a02540cc83ab1f1623ec03e80a112a6005a08ac2d1022a170435487dd0f2e15b416d858d0256382a16dc7dd0d521e0408a85c10f2e15b416d813902563b4a16dc4630102150c77341158ada1f7435485c1009a1e0408a42d994ee2da452a42d78182097a16aca3909c2273a0f4c1e914250b4e16989350bb6177c29e813285a70564561429b8ea21d5c14d82c30fe90b463bf81ce859f23d444442cd8e321c9a15dc7dd0b6e1e5a07ec0fd119507be31c81ee855f18cc3178132854b126c00d8270838309143e740f9838203e214ec64d0c9e144c4b042898e2e1d2444587a083971c9457841c78d16083410281e28367279c0d98fbe82531c5409441c58a6a0b0c13041b9993a279a0d9c01b193905be33c867703da08ba045cd2b03650226261857c80ab0224045403d80aa00f2093cd0b024d027e2bc809e82bf1edc37b415b803605ba081c01b0205055600d8794829f006c5da40c98be21ed2003c01b000d01de0648076826b053c03b412d82aa01da05fc0bf00ed030e06180768183030403b410982b601da050c0a100ed025e04b8076802f005c0af4015802a057a066c0cd0082021a066c109146e03ec53c80cd12f6010452386f514ea299c69586d30f4629f4308812d139a0d5c56380e717d6180430a859b142204d44ff87db03721c3415d87ce8373071c3698b270ea104d64bd80e7122e058c6d88337144a1a4c0e5412d80820714523410980820a9c51b80cd12f634c4563856a819b28dc37a8a7514ce01046958135054e06e4096842d021203347ac410994a6256c48b88db144a004c08440cd819a094e2de8d80825b06e407d8a79026a01041538a530dea291c51b8a7514ce256c48b88db1a56058c36986b913fe1e8c2ad861117d23d6414184ad180e32045298a470ab612b4308895b122e2894009812d039506e64e68041028b1e1c6984135946e01045238a6701f629e437a8d2b0df61b4c09a8289037216e42e18145139a07163d1878714f905165128a3714ce28444ad88db028a3d6423685d30af906e606e842d038a29d44ad8917053a066c4c981b9026e0d0c1b989cd01d6088c56e83330f5631d20dcca750f4629f43ed82530a9215843ab81b905c2235a14ec2a50fb63952144ca37053a170c144429d9a56071451b8041148e1e8c2cc8a7d0c021f6c335428997d6284209ac1c502c61b4c84889ff14ea1e8c53e856b146e299c3088a250c8604144ad891711b60d4415781cb0e3220641308803105e06d409a82890c2203a42ca89f5000a1a6419885d3086610d414e8d3a826b0d445338a25020a28dc4ad88db0b322d1c7ac859701ba011c2e184a104aa2e6c4c9804b1bae371409a42af8c2a39ea153ca4714a6180c51b42a5838e14e20a8c77f1a61046618e8a7c81f71dfc0208d30818f046452a40a582a201da020c0290057006c7df40298dfa34ac0a98029005602dc07d909101ae078c0638d5d037500ae6498601005234ac0a9801b00561884313862302660a2c2ef85070d8224d461c82211e5a0ebc038804114f626cc51c89cf054a01dc5e880a4854b3e24134c1e111a90106649802b0c4e188c69581530266177c283828b0d8230e403886fb126a3a941d78f2d0442188401486f50c021e6453a89b1139a27fc54282a5014a01dc7c481ff008209a2152cbd1146d00ae07d802b0036324c69586d3054a1e647178a54854b054c1d78e830342239c49a8132838722747748ae281f7324c695815301f500ae01486f5192634ac0a98a7514a629e40158a2501f7177c6f386c5075a3cb40d0858b0b3e0352015c95b122e006c53e89b111b618040b180fb054a27341a5871d054e17bc0e183f7077a363c38d8d1100562a320e1c95b11b60e540b189ff03860a841e641c3936227341a58b3d03860c62153c64f0c9a00d42a78ce3077a0a8459b8362854b054c15240fb8c02054c07d89cd054b239c15240fb92b6245c00d8a7d11b6058c1a580fb162627fc4bd83170387029c0e142a582a60884099841b075a1b140a640fb86ba0fdc5b9871d1ba61c6c2198e9503aa06a469740299a56054c37e80fb0d8a178437e8d2b02a61bec6fc8935155600a409940fb98a63c6a014c0290df603ea14fc40111f21ef20e1c1c31c3d0a4e53a829319a90a666d2891d195e1b2214bc347177d0a5620684548527006c49742918d560e1442187df060616ec046808118450a3e2df8e6685031e644e2427983f609d2062c0c514a509ce5008a5519ea2652138ccbf0f4e29ba134c3f70861099e6c6897c84cb1e6452442638e721cec099425f814a01da07cc41708ad00ee07c803a84b703dc344413188a204c415383a4826304c418342578036095a12cc79d1311095e3cc899484a707242e1867084a3068406a42458c560912127c6f519f5092e22a845b059e0c1a122c62d026509066b084c684731cc43998132846b2fdc6b642338e2e0a7c3a84231868e2b22117c7f308e6202a110c4191cb1086e05b8cfe84270f7c500415785d230243698156807b3154373803c83330eac1d281990851081e5028a29168e28fa0f7c63b026507a652a8a0114ee155471341e38b6e) (ReplayFast.packedGroup 6 0x40e0e7810302a104ee09d868a8207040c52f81ad008240520d6c12b009e2e4409dc1ff0412078a081c04f119616dc33990151b4a420c8598d6d214604ec1688a3881f73904081404f839e013c80a8a7714aa04ac5348781147206b452f86a501f601d43448a1308d62fca0d6c04f14ee29f437181cf035a373a06fc6af0712424c02580c304f201aa027c21b093634c409581ad1086280452a858b038a27a485984ff0a0e074c4be81b101be26cc068804f00d5037e3c18b59139d013e1bf878301be013a0e9c843051e424c06183e1144601ac17f9112838b06b42c581c512fa424c5118121158a4334061813b051a05645e983ac838b1e0c4e781ad0b16029c0958843140229543c0833d147106b60e785bf0f0629a44be89cf0af216ec2d58bed1425056e39c8132824f12842cd402f957a00bc2be40df803604ac2dd88431402295453e86ab139e1e0451c812712fa039c1a7872913d2137c19a83eb1bfa2d842c68485021207ec63c8ffe809f1aac147804f0975010e08483aa80730564567402f9ae6388a001c003085a29dc52a895f11be29f401c86e3005e289c06380c90cf21e7c25582a10afe0364215402f94ee000c01c8a7d0dc610b452a895f11be00bc5098555008626cc0ab8b03176e2e1c14d404394fa29dc01c86e3000629ec0178a1314aa2e340218a7714fa1b8c3ce8a49160619dc5c3846b08de39cc4be802b03c2257c48d83d116420cac1a1837706d6029c4ca89cf048e3b6408980df035a008a021ca7d14ee00e4371802f097a19da017ca7d14ee00e40018043005e1b8c581867708d62a244be80e583c228e465483d116420cac1a1837706d6029c4ca89cf05aa039c121402f94fa1b8c0174043800600e452a8a7d14ee1b8c4d981570cf207cc4ca804301ca28e20abc3c90bee1ed2072c95f0dc619e40fa823f085a246c33b80e50a1e345428a87570c1607141618f0281cb08fc2608579085a257c46f891b101a0a6c430847f1a92182c67187bb14d1010e53e8a770dc629ec24d867914fa1b8c3cf89e90f3a29240f0867708d6056c0728a688073297c01c804303d200e40638a5f0da6402423581d30d1104462049055019713fc87f4043807229f43d7804281170b8c5c8404394ee00e453e8fa7019611ac52f86d31a622e4402181ab144d010e0f08a7d00723e9c52a8a7714f6284c6988a5f0006032c11b855508d61334369848d092a022c0f08043132a37dc10481ff136601ac1b08ae911aa02944f48f15139d022e0018a7b12fa022c4d98f9f11aa44944e7408b86f2022c1ee8e108197297c369811104b6032a088ca551426297c5d7860114fa32a46988ec917220ad41018154807329f467f8a5f022200e412d41118082126a02ecd6d01aa176201cc7e5000629dc52a805d0196031c24684950926284c16c870d00722e34170804117221b2c56281db055201ec03588d7014a176c3008b1b034a387c7df405d88d6402453e8a770006381452a879d149201043da83af195212542498f771426113c2058baf05b204cc300870d0221000e0ab8a130006297c109805d09263d5202eca5f00ba29f2109ca5f14fa11ac02ec79d1492381407b80410d11000e53b81571426084c53e8a0114f629543cf879d13d2292433b80030cf222fc3da8e0503c226cc1d783c500ba21ac513405d88d6257c46f891b15120c944be832b068606c45cb80a70caa1804296810d0a1e3b240c580690bce369a001c46b1402284c53e8a5512be237c48d80c70be217dc2fa82411366422c1e0805d18aa203474d8803104a2184053804908fe164400185a9017a28e40d88c91185610dc6ad85e6848317d42fb85f108d6284c4af88df151225f46c4858f06ce06c451c80a7188a044c406880310c2012423f8c090c8a3522109c15714ee29f43718a5f0da6284c1098a27018e34c407b8b8e842729f43718a5f03d31b4c6d681d381ee34c20abca0114f629dc0e98a5f03d21b4c13a89b304e629f437586d70dd229542aa8a0112be237c48d81e1041626541b282e90426055c12482c712fa09040638baf0caa0a240c285351d690906067858f1e0e11ac1208a3884eb29ec53e835d0782318c139cb911a6107a60e98a5f14f629f4500879d149207a44d9908b07821e6c18a8a7103c201045c841e983a6297c53b84c104e629f43ce8a4901ee0f9c0e98a5f14f6295453b84c104e6082c53e879d149203dc5c682e11402257c46f891b009e25f41378275036207a410c836d05be17dc2fa89cf0a5a179c0c5818d1685074e53d8a5514ee130453e8a010ce61e74371879f14922e3416c827319e627a41738bdd08d60084237847916060bcc0e98e0485e70b9c3718cf30aaa257c46f891b06ba0f0445f8e9b03da17dc0538809101a16443f788031bb602644be80450b5a132c51c85330b32182c2f341d383c213045008a5512be237c4d98b7912fa06c40f482df0bee180477281d303a105360bd814d0a0e097a178c2b502f601aa171c1ff041201ac05285da85b71e6452342979a561a2a095c2db02560b6c0e785bb14be265417189b3052e366a171c78105b60b8c69882efa26602da171ca3905c628044ca8783139e29a44be80e7069a2f32171c78105c629f46548b63039d0b8e51c8a69132a25f43c189cf06a6381a10dc21b14f90b7e52a8b1b14ed)) (q (ReplayFast.packedGroup 6 0x10e017804117221dfc1548203056a2a940218c70805f1e04045901501821cc402e808b202a030411c870d0efe013c3c087830d8e2494017815e81834054045877f18e2015e3c0800704ba3c7c0a985df05a605ec02b408b8efe1e047f9808b050226b2045c77f156a1e047f9804f000e019404585bf013739f4133408d9f7e01a63c080070efe023403484ff0bbe3b240a7805d196215042928ae30b1e2a4c050408d8efe1e0487f8409081604cc2ff85052109022e3c080070efe161c14c8da5210901963c189cd0efe1e6402740598522210c1c283030e6616ec04640578b1e162c2dd8da48073022c10481ff001e175c03581d904bd00ce16786cb0472019410f8234802f005c11c402b81fe342c08a40178b8a1f743bf81bf0cd6189c698401186f2004400b81c90b6644cc3c6802b0c4203dc04d8ecb02aa00cc71e8327022e13a41f190a2802f005c015c0870021005e3c680f7002216cc00d801700563b2c019805906f200e402b80c1018e04ca060c62f032900e600885b30036005c0158ecb006644cc1bc8019167e127427180391f7d016607a86330b4900e601c81ad055e04cc2b189208067006c0088fbf007200ca015c0170f1a006c004837900d200ac3f2824b07a23efa02bc0c1114204da015c069002216cc1bc878d00ae15a401583d1007206b401982af1f06138a00bc01700221e3402b802b037a00cc08d82af0266158c02c411b87a20de42048935074a09f414582871c020c9c08481251e1500ce1e884b7097204cc2048935074a0a1c0844017837a004400d83790f1a1f94019892100b212e40158017026501662d985a501ee046c275403380220abc00d878d0fca0de4015801787a20772008c0330022006c004837902ee064c07d80158fb2006c1bc83d115ee103402c8b19037a005c00a80c1064d064e00d8013032606cc0dc83d1081a0e940c18451034a193c55941838596060a0d9c01b054e3a8c00d8013037600fe2bf80a7007e06ca0ddca170c0628620c9c39501f505de00d837903921f6c07d805987a20a52008c5bd019e3da40088eca806744cc6988033032605440048379020a05dc02c83d12129016661d812b00ce1304216830f037641d457c8799155a42547af899300b217bc2f98283053e03a40e280bb0b0235240e7826106c6217443988090ca612040f88c0d0ab1073e01c8529185604cc0d281ac838b04ac0338821104a09844198d4283772f242bf4177804229f2019cd31039200cc2e18177013606ec09985610cd106ee76580391f7d05de01983790392170c04d8ecb018f06b47df40338c46189c0998177006629f43d289e707a2031a0d6c409074a0b2c228419382ce27320bbc7990041059e3ce89bf0036386a0aac5c303920de4192820d01363b3a0a8c15106aa273470d815106aa273400d816682a300244c9800904ae0962095cdc11211036e55c828d055502de3ee80b701ae16dc2b68d3d01b605dc0c98df0820f029412f40fb8366327445540ef8f3a1a5451f40e5851a0a14096814b09fa01aa00fc067003e3674024403180ce007c0188816816704d4035407b8d4e37fa033c95b00ce1e644af40678f6e1e740774065a08a390a030c0610c9d00be2058159075900866548e051a62019c0328ca91c0a00840338d31005e01ec0208a5f016631ac204908315d502ce14686d31572420c35e8bdb1f1101ee6988e05008232a40108067144600bc03d8ea507a6149456f9083073e04240998901166a12843868d9480f734c47028041195200840338a2300f602cc7648ea7018f0a2c20483a48167141c88890490f9a1762042c04122522b7a03dc10907560ab456f4067816634c2017c62708162322010c085144e347c6988e05195210b40278a550006031c01780211a62019607d84ff1d4a01ac088803918da0552010c42d1c0a34c468f8085144e29540278003018e00bc2be846b04b602140638a27009e29ec52a857f014e15f47028ca91a62019c89289cf07aa054c0dd8065085a347c001802f0e8e246c4af8a5f004203944d98e351e6e00e403d82390ac610f419340e5888e19e43d788d4805f237c48d895f0da601045118a5f02c619e42be80c908fa0a8473a81ed005d02166988e051952013c08380850006288c059c15307aa0b4a042cca91a622ec470290830266102414582bd0c8603944ca80851426013c53d81070082297c3698579085a237c48d895f0cf219dc5c381e108d6040c4d9812b12fa02cc53b90bb1446054c793412b8b72161a059c79d06c202cc2e6887b10160a6c3da854d098a0c4c546810f0302044a081c377164103960278d311c0a32a4083804114be1b4c5db89b316c60f444be867903c20cac33b80e501a211ac51185a7000502166548e051a62041c369804f010a26540818a5f176e26cc33b846b21f634d45118002820f044407d84ff0a0a3a9401c81328207010407b8dac810b34c4702808514be1a9c0208dac810b34c47028ca9009e021400186ad06061ee475291250206102c20482390266158c28287770ef62b8c369843f1226316c33c41038f723dda042cd311c0a32a45d8908315d6102487f85b51609013e0e7812b0206013c0838a0102a21e0c4e78345061e17042c580a7010905460958103009e17044d9837f039e05740a891211f7d0546035848f1195) (q (ReplayFast.packedGroup 6 0x72109c79f148d083e3aa87530546144c01c4001800202b40fc808500b61d42106c787149107ee0fd8c9c820b17e42be8517117d02ee082830f0542069452288c50dc630045028dc9042626fc008820d13e20f140198039111e200402380bb172a30245cd879b0f3214bc6d782230e5902ee6e482a1009a209c08880010176083a109c3af03c20dbc19680a7041d02d605a89a30626083e3d8857e816b27c415081a5148a3004502832f118a0c3c008896f016a37243cf80c6841b0cbc0d28a4506960d5c1a889a312de27c40088c1e83072f8c2968c290ea1056e0d28a4506a215e41058329064a029c1d7857f030e28fa07cc40d0fb6317c1e88d270516060c0e080f902b5082651e801b14bd06360c685988407100c02c885683b3161c2c5848f03b201aa100c0571e0106d64c4801b1329067601c879d1189064e0c985ed0bd622f401c4193918a285c2fc8038830f1eb40c98a170bf617e446281870f3234c401a81ff007218a41738717086e019407e882f036a2b1c3c2819c83ff04e403787510a5603ba01ac3f5006a10ca0fdcd31197e1f5c39781b283e306945228829142d06760ce8a1483d30f1484f41e786ca0ba43d8843083c706d421b413183920dbc1e8840708aa1f8c09841dd80ae21420e3c1c70d99076e04c833483a704b41d341cf88fa17a20e3c5050265071620e8ce481731a5c3148ba280eb02c405c8074837b0de410a41bb8072035a0dcc223147d00fe5238a1700261e7c01f41b39a6209c406981ad966a07020d2c78d000e291207fcb811345034e6988271193a108420f81330e7214a43ce841d137e10344f883eb118a1e6c66c80070f0a1f0c5228a3f14520d447f48989034a28f40d6829301a6042c19a8333018a2e4c72e80e901d6089c11484ad01fe03f42cb41ad8dea1a8436485370ee5034e3ce8cd90f3623141f58d31193a10344f8841d137e108420f81330a52001c5228a3f0f0a28a40d28a3d1fd226241a8833506662e4c04980eb044e08a4069806f134620741e081f9062906961a883350666031407480eb045236cc037805d103a225c39586e30cf22e4c5c281371745065664e83a7075e1ed2034c069108a08aa031c4d3092a018a069c0cf01a5053634f8d4e80f70db403d407d82b201f46fd83a705da05341f441938e320fe200bc219002e0fec04b41778212177a0b7cba9012a1a52003c77f000e34c20b4ca3f168e281203ac0750065057e23d8ae70cee0a8c088415d80ca00ca0aacba30cf5019e0338cec829f019c14d412b80ce04ac144413b8256019c14e41398256019c166413780ce04ac0b7403d80ce00f202dc06700b50496033812b045d046e033812b1a41045e033812b1d69045603389f48223019c772410780ce095201bc12b00ce00da07fc12b00ce34e207ec12b00ce350207ac067165903b603387f481bf04ac03385e681af04ac03387a0818f019c73a40c58256019c60240c180ce04ac30d40b78256019c0f3402580ce04ac01240a58256019c22340238256019c011409b80ce04ac6f9409580ce0f2a046c12b06c5022e09580671a7502160958ce2810704ac3f9407582561fba037c12b00ce2a32034c12b00ce2062032c0670256098202ec12b00ce1ff202cc12b00ce203a02bc12b00ce01ba026c0670ff5010e03388108083019c406403980ce202a019c067101100be095806718e900ae0338ad8802f019c5484007a02a00bc3bf804f0072010400380331061001e015802f002e1e0484180070b6e232c3bf85250e160ae402187430d820b747bb90b2808700bc00b802b0f02001c46585250e160acc15c877f0072010406b85b7009e0a6448e80df16c20b4c84a40418f02001c2db88cb02ba0dfc0208525010638da020c37f0f02001c2db815d002e420c06b877f01fa04840a7816900ee13fc0fe8ebb1c7e06641554039805600bc00b87812106001c2db88cb01ae1dfc01c815d008204840a7807709fe01ac10081991a5101063bf87830a4a01ac15c82b7064a0dec04a4039805600bc00b87812106001c46580d70efe013c3d28889176204cc1458f2d0066149403582b9010a3ddc4a982dd122900ce3c09083000e2ec4099828b002e035c3bf8121029e3dcc22781110d9613fc10b82f103320282015c02f002e1e0484180071196035c3bf804101da125409d8b91038e23dc17886cb0e86113c7df40178f02001c2db88cb002e01040768d47092a093c09d81c711ee00ca00bc781000e16dc00b80ff0d560aec05b837f1215005e3c080070b6e232c01c90930056005c78640398f02001c465908308c616dc0268139121636940ae8d6d0472332a017c781005e00e43bf804f0f060bbc02c403980ae00e43c0802f00ca1dfc0278043156a1fac7f98c35013501663cc80c480af1dfc02787831496010e3c08007005e16ec2c58039202a01d43bf8d1f1112015c11c815917a6085a01cd0150f02001c01785bb160a00e43bf80431a3e22247528f7707d6019402789570f32299c118899280871dfc3c08007005e01d480a8059011900e63bf802f202a3efc3c080070b760dec73b807500d100be80a802f0f02001c0208b9100860484562805d09fe01ac01c80d1040a041c052800f0bb500e63c08007005e01040218ac500ba13fc0908b91007201ac3bf820f18e23b240a982511139) (ReplayFast.packedGroup 6 0x27c40a289bf00da01ec4c482e903ce34042bf83af014e0cac0f081b9049101ee00e8073001201344f88a29028a26fc03d8a3d00da056c1be8acd12dd01b6039804d13e2291c0368085947a01ee0a28023137d01b6339801d145201344f88073010a291c321807b00da0b9416482c50eaa1d4c72f87ad0afa28fc6d9869b0112120462e8556810b06240c6407b810a291c039807b0e8e069402687e70f3e1edc00e89f1145203842bc8643118a1eb42fc818300de019407e8201105e2b1c2fd80df03260f0c0f1408580e60134523801d13e223142be8a3f010a1b4c3da81ff07860282042ca4700e601ec3a381a5009a1f9c52289f1003a03842be846b010a268c51f868f03c2082c4c482e90492088c0784085917e1a04437407b948e01344f88a290c8623143cd8a41193a34c43cc81b30f0e1c3413189bf147e1a540bf83f30d2e2bb407e8106803b291c09482db14921e145148a3f034a29140898a05009a27c404289a3148e0f0450b807b01f226fc01a8e9b11aa0b6c32188c501ca073407e854d0e2e00743aa40d1892a37e2042c085147a291c09482db149201344f88a47004603c2042ca17148e03ec13881fb148604dc69583d901a202141954137942e04c4042868f0656125424680d1018d02160898a05142e01344f881e1041626245958084826337e424a868f0646163a03dc04d13e20694522835d00f504a60fd8a428227285c07c8073022626fa08ac5b519ca30e4142810c822701344f885b5148e008c6a58a3c82231e14514410f834a29144f889bf06a2023c38a8d8f0d2a0cd40948595145104360b281d881f30b6c10640e59b2612a434a859d0e2e045203dc07b1345038e66c8a4881c3002452340a38f36291a026c04d134606945228cd91492028c1a580f0814728fc66c8a4901461c3421688c5148e1e7c3c28787145226fc6d982710e721cec099817f01de1a5c2578229040603d2063d101059d02ee16e81a10a8a04ca059c7e30f9e25740e040a3948e34c465f80a30fb6070459a8c9481570a2c14280e5026613e45fa80b28147028c6984079881201e2051c40d04262762026c04d00e7290c0fd8a46809b34c43a38a47009a28f464e80f9197d0136523842d147e2c0c0f08c9d07a237940634027809a20d2004c0ab004e002450b807304c901ee0d28a4506ce0212039c1a5148a1e1c4df83570109002600480fa807f01cc3474009804e02ac1a181a5148a00fc0048a3d0416317c19489f1014e0d444df878900f628a45028dff0d4216045218a3f08d6326c68e8a4080130694522800912de0d5c05440098156009c01f81a5148a02ec4df83510012028c4f840bb8f0e0992051c1c907a2281488b847b17ba290a01fc1a5148a26241b4836506aa25bc4f88131137d009e0558343034a2914013898906d20d944f880bb007d009e0d280ab148a028c51e8027137e0d444f88c5f1939009e05580a3147a038450b801315aa009a004c1a5148a0d441ab89f1001225ba051c1a5148a028c1a880a8814728ec0708a17002602ac18789f101c6032433c857d0542028a071c0ab06861b8c5218303193a34c41e8840d0fb2114a070c1a5015629140a289bf06a20d5c05dc9f112de2d8c07d40b98e7e28f2055c9a3034a29141a580a9828a26fa018c0e90129008e0d28a4506a223143718a3f0046001411386770cf22ea434c81eb06660fd409c885f01423a040c3813d006215e4261847e81430f1421780390a1e1d5a018c6e3034a291460489890eae19e475b8031134607843cc8a490f0e26fc1a88337066610bc0c38b7901510216850896e80631b8c0f686788047069452286e3147e19e411986770f760d44462808518121d5c1738031027a3a0445f801f085e268c0fb8023066a20dc4b780e300c900c637186790f760d4405087b1006a07fc018827e81431b8c74088bf078a0442042c1a5148a1b8c51f8679046619dc3dd8351118a143c0428e811c3222fc1e2811100722b241fa806e810b1b8c0d28a45147e19dc28786790f760d443d8803503fe207442080310172061c3a68579086e07a432585fc80631b8c119835118aa3a6c0b68024804702ec8508a16803f19e40f0801f0782268c1da89d907860f143cc8a491476069452283af118a1eec1198031142e004c600847d017611d42bf803912de02ac400806f06ce008c0704031918a0c941958343014e033c4b781b102260434018817f01c637b458489be80630214018813d0ca9007e3cc8a49075e27c400f89a3160607840508c95018f25bc0d28a4513e23dd44df8357020626245e680a98f0a024a051c8c5142e004c23e879f0afe05ac06340a183c20ebc05d81bd142d007e33c8799149227c41dd89d9081a28ec06c8a17176e26241e383c9075e231418881ed06261eec11980a90e1e290463581370eae2e342878085140a007c019804102fe1ec44098861032a11fc22e845f014604d40508699137208ac4b780e3021d04de5db82eb01da1d34426884f027a019409b8195027e02740c0818b0ca102a63a98d9701d9026e37180a7177219da041c20f0eaa1a54295806e803b0ba417281e1118a007404c80ad01522fac4b78a0505d2262402582e1118a1a5c34a8219095e063c13586a706ea28f44df80350136037c02d8d330ea100766d986970d2a075404a808316ce)))) (q (q (ReplayFast.packedGroup 6 0x58c14b402f80ca21cc037800513e2007451d8acb1c3233ac03081af0339002e005801d005e004c00289f10782002451d8317014e28fc5768033145214bc29a86530362361c4b74033947e002c00e802f002600144f883c100120c5c0538aed01de28a4253812f1409002e004800513e20f0469880390066002c21b8ef50582019401a80f08017231400e8a3b005e17d42fb80390086010441280330be200144f883c100120c5c69881a90362019405e800b01320cdc0784043803a00bc009800513e20f040048a3b062e029c18a85cd16da28f40d8832112de361c1034033803a28ec01785f50bee17c4009800513e20f040048317014e0c54462882100662db40d8896f017a361c6a98a288073007451d802f0bea17dc004800513e20f0418a8d31118a191c3c384371dea2db44df8c4707ea0572017c009003a28ec00289f107820c54698879b0f32231445f82a3007200bc5028043008a1e1c4df8035147e073402c80571106225430f8b250e561ba40954045807200144f8801d1476002445f802f140a010c1e08315054634c4462813b147e07340784043803a28ec698854b0c9a1e143038a28807300144f883c10012007451d8315117e0a8c6988cbf0f3e1e64462870d0e5e098c51f8a4302fe1b8c3748bd501de1a5c006814100ca016441b803310ae07e44028223080900be00289f10782002400e8a3b062a22fc15186d3062e34c464e88c5005e00e41f5841d08423bd44028431192226fc4a181a9188e374c0ed8529001a022c0328cf6807334c40888cbf193a00144f881a5003a28ec00488bf0da6215418786cb0d9202ac1e083150546078469888c517be1e1c6fe8a3f137e058c0e680390c02181c3e780650fda00cc08286ed142e053451e40398c9a165c295813a805f32fc7278c9c805b26fc00281a5064e0cac1058989072638ac1298a04802f1bb45234005947e0014523401581da020a002cc951a620014079832f14861e14514840d002a285c3cd8a41002e048c397860102d2166412e8093003f16f40864015800a290c00e8009002a268c2168a3b118a17c46b9801f1a6209c4726857f01e61e142068123014a28a430083150506193c1e38066803f007451d85f1000a290c69882710afa103409186010a29001600e8015134610b451d801f142e004c6b980050aa601cc32686550e2e1c640c28e4d0119001600e8a3b002a268c00f8a17008a0024009879b1ae60e54462800500862624425802d0afe15f418988b704f6079403a845f01de2dfc026402d918a007451d8045001235cc01c8abd005a032418a802f0236117c0774045878e1bac0644005802a268c004801d1476007c50b879b1482036451e8d31081a004c2be857f1c9a08fc6b9842d118a0104401883b008a001403a81f908ba117c18a80ef075e0e9c1d2870d18d602ac09a8d2b0d910016020886100720014112848101da367c6be80d7171900be38b80d6803f00544d1801d005e08fc031806d0e321c5c2168a3b00f60f1c3d787b1003e28f402485530eae195432682eb030a0772024c23f003a002451d88c5008200e4076880303fe2e340248a05034e352c2de896e803f007400f407b802a268c004801d005e08fc031806d0af210b451d88c5062e0c54053807b0f6a17d40a785550c8a28141908a3d18aa19dc04d80410b52218438f8a2880f71c5c00e8a3b118a1ba437587ad037501b600e80091476055c2fb83c90e920212031c02f047e00544d18009003a10b451d806300e601ec03681570bee0f243a7808599120c5a03dc3c712d901ce2a98d7e80db231407682bf0d2d018e00e8a3b0ea635f436986e3140a05c451e402f872a262401780a8809b26fc38a820c805f0024216822306660cdc0c4802f15b900565238009028a28fc07d804d16c600544c48087137e088c4b78b6b145100560268015148603ec52380a31482018c05c8102809b005452180fb072a28fc5238009028a26fc216801d1476285c0368a3d18be26241118d310f0a28a40268add193e0a0c0178338802b03ec0a289bf014629046988785081a28a409180150c022b1c4b7401f803e19da036c01d14761b8c58180b5019101361e8801d06f22d8c1938a1700262b52013c0a7019e0cf44b740179a62005c51f8a470012069452283eb01f6107420689bf13e23fa4199898904320fec0f081fd01fd005e6988027147a28fc5238019118a1e143c38a29137e03ec672870d04c61cbc34b86951b6605fc52184af0e7e005a013c0fb01c600640d28a4518d622741d781751a56031c24a81310d1e268c0f088d501e1007603d801d00da26fa00eca49034a291402689f100e600744d1835d004e164c3a38643065e0fdc19a8a3f021e07340b085af031628140e580c0803b0694522804d13e200744c4836500da26fc51f807b1492023c564407b8f0a009a036c789004d007602689f100e6291c042801d148e082c0368a050d4e1e7c4ec8a8708d612445be891880db082c00e8a4700da1b4c347846b035501b651f806d003a01cc5238a3f0ea201ec02689f1003a01cc52380090af234c43d88787030e26fa03dc08901dd01b601380730e2a1e145244027948e01b400e804d13e201cc2bc8643118a002472e8b93028a26fc03d89a3070204140f88ef5004e1b6a03dc1a5148a00740398009009a) (q (ReplayFast.packedGroup 6 0x3ec3c389cd06a20044365800b0d9202ac533868f074e07841d788d5136237e4105832309fa264c6af825e8027001c00180050f3a34c407d80110d921b2c00580ab0f0e273457b89b1081a29e41d383af1d4a235428e8ad28023000c002879d019a000c6988787000e000c002879d14f2004c1498a5d0da603ec4e68011005a00bc099801700360d0c1a58357136225ec5b1815107a222b4085401b8cee000c002879d02fe299c003842d000a1e7451b8a7911b61eac66c87bb0466016442b840306660cd45668fe90036037400e897b1326066c5084017800e0044017813302fe000c002879d0da6004c4e6802d146e005c53c8b5b0526297400588db01f627fc0a4835114ce08f433c87bb18720a1433b823300d611ac02e80650042143443b883700520cdc5f580331746009437083bf17ce2892019c05305ce00f43ab86930ab6155a017c003000a1e743698013139a005c59a80fa805b000c0434011800634c43c286d3000600143ce8a5d0cf202043698013000600143ce89cd002e34c401680110fb60702008c003000a1e7451b89cd0526297407d8ab71d16156c1418be912f6299c0038a37139a29e446d814721d200c400881ed136100b60038003000a1e7451b852901021b4c00989cd002e29e45ad829314ba002c07d89ff02920d4472b8a67047a00840148c39050a1b140358523005a008e0118ab6805b02040018d31048a049c2a3402983c228dc52e88db01d6039c4bd83310d32087425684a9006202dc0f689931362012c1be826a802f001c00180050f3a29e41498a5d001603ec6988cd90d720fac20f8421081a04cc4ff852906a219e400b81d51cae0cd40438a3701d6008402b8117108e2e541164021800e29e47f4899306a20cd406e86791046395c33b801711b62b3406280eb003625ec22e847508e601945088a25004a20dc0618ba302e60efc758401b8cee11bc07a4013800634c43c38007000600143ce89cd0e8e297453c8cd90d72299c009801b06aa088c34c86970a660b243958895066e062402b401b800600143ce8a230e8e03ec6988cd90d72264c00d89ff07e60fd401086990d2e14cc395805d112d008600180fb1a620fac0108ab7000a1e7419880278f0a008e5f48a368027001c00180050f3a29e453389cd1446058c36988db01f634c47f48993003627fc1a880170452089c33c8677066a208c011841f084204cc2948785146e03ac07480128047000c07d8d3100421e1400ec0050f3a28dc1538d49003900863eb81ac803b236c51b8aed0055006e3ec840d07aa0c0c0599073074d005e1a883328017000c002879d01f634c40e289cd19ca21540668007000634c407d840d000a1e7453c89ff06a20fac3698a5d0cf20ccc0f0821907f5000e00d8fbf001605640018109051a005c3688c3910aa254c282807921ba10a200bc00b00363efc001810902b2054c00b80290039005e005801b1f7e056411c80030212054c2e88017003a1b4c36085d90a8a2f6c0cc401da1fa2b140358133154e333a001c5070bb2001c00d801d0ba23efc0058023002e141c0a981211446000c753828b0da229a438686d30a0e009c03586950a4a35ea00ec5d100363efc0058023002e141c0a9879902421b4c51182930cee11ac00e8468802f29743cc8208801700b400d8fbf05a600bc00d8fbf002e1e64010804300363efc01780170f32008400583af136600cc01c804102cd00ce00d8fbf002e1e64010823b00660744473803b044204cc0d0819f00f900ee47381d100361e644d98a0102ce00ec035817b04be03740cf813305160eb41f583808077001c0b388e700361e644d98a01001617446fd82b1056a0fac5e9807101ee29a47f481b51d3609b413780a7071e047c12f402180360082019c01b002e1e6400580330042422a019c01b005e3efc1e88042802f001c017801b1f7e29e400b89ff00660d9c1ae835112f626c44e6803900760b5a019c01b002e00bc7df8033008737e41ec84ff01b605da019c02f00363efc0198221007200ec12f817b042e08441ce841b038d00ee00d8fbf005e00e4110803b11ce04ca01ccae3113a141486e4033800e27fc4d88a79075e006c08c89cd006600e4020c26900363efc44e8f8b158100e612f80dd070100ce63b89b0805f006c7df802f0d8e0eb405d85da805f178400d8fbf038605da016c5070bbd009e33b846b00bd008e0ac81530a0e00a448f905500d60dc4099401d8942371a00bc01b1f7e239c2ef80790195004e092806e8017013c53d400986ba394a002ca47003a3274698800b134628fc3c387851452002400987ad000a163c2358677147a03440164005803a00240098a3b000a27c4698878514521e1c4df800b004e268a004c0230e8e34c43c389bf0f0a28a400e8a3b001200144f88283147e073400589a30f3632fc3cc8aed00ca015c41b885d112a1cac56e8ba90d2e36cc5928989164628f470c802f03ee055433c801708fd008e0198d310f0e26fc3c28a29003a28ec0d28009000a27c41418a3f039a034c00589a3118a290c3f680230f9e2bb451e860100ca2e5c5d781690b2e041c3ff896f008e01445cd8988806734c43c389bf0f0a28a400e8a3b001200144f88283147e002c4d18cbf118a1c343978add14862624011862900e62ea46d98b25147a00dc502820b0d4e) (ReplayFast.packedGroup 6 0xc07d8d310016098c2108009113a025c1d380050f3a299c0bf870d11b61e143c38a37139a009400680dd0d2a2ea46ef8094801b000c07d80050f3a34c40058263084200241d38787139a00941d7889d00022974066825f014e0c5c4d88077064600fc0854009800603ec002879d1a62002c1318421000229740668739025a31ac72083af17e21e1c34789cd03c20814012801e8003000c002879d1a62002c07d82630842000436183a5075a0ebc3c389cd004a0024010812c8013000c07d8d310016098c21080010d860e94397867316b60ae403586c1003a1e140074001800603ec698800b04c610840008c6b03a600040018d310016007407d826308420e9414286c70025000600e800d0002001c0018d3100161cbc1318191033e037433986b10016000c002879d01f634c43c287bf2192008a000c007003a003400b80031a62002c39786730d621304002879d14ce0a4c131817f0e1a236c07d8785146e00544ff86970d2a089c1148031095e05bc0328001136237e42868be9002100060038837004e000c698800b0e5e0a4c002879d14f2005c533870d0d2e08a41d786730d6608fc358826302fe236c07d8b7300120c5c0148001156d00560038003000a1e7469887850016009c00b83af0e5e19cc359823f0526299c131817f0e1a29e446d80fb085a3a941e8850d1362006c34b831711aa08a405681f5002900461148227002200c425784ad00ba01944318877106e155c3a8905900b605540a1847f015e0272014c0a71bb602c44bd8a25037e05ca013c0031a6203ec002879d0ad60096003802514f10076001800b000a1e7438684a10aed00360018d3101f6002c1318421001a007463581d2803b001c00180fb000a1e746988a79003a1e1c4e6802586a20d2c4ff83d1136100761d7800d000603ec698800b04c6005c00e812d07420086001800b000a1e74533870d15ba1a5c4c9821903be07840fe801f862a26c200ec00301f634c400582630842227404b87850037000c002879d1a62002c533872f0526098c0bf870d11b628dc008c14702dd003600180050f3a34c407d800d0d9e402c00983a1002e004406e801b004e2ada00dc007000600143ce8d310016299c386872f01f6098c006819f03222b744c9873b00320cbc11e867300362d0400e8df911fe065c136826f023e416a00ec003000a1e7469880fb0016098c0cf81910036299c3868697044e2b7411d830f08d2143400180050f3a236c23584890906042c508906d02bd006e75287db023a11a2008c45d000634c407d800b04c610843c2801b034605e4008401b800600143ce8a370016299c38688db0c02165c34b84af0056166200bc0031a6200143ce856a8027000c698800b01f6098c21083a702961e14008c06b001f000c002879d14ce003c874848308d1003e00180050f3a002c3868576801b000c698800b01f6098c21086c7074a001c27e800b003219cc00180050f3a34c45338a790e5e0a4c131817f0e761c3407d83af1d4a37e44ff8b41136238ec1ae869704320c54006857717aa3c940f98785146e43a42578197065e01a2005c007000634c407d80170022002c365828b03de0914364853d01aa10840bf80050f3a28dc53c8ab7050a13f4035801b0c02004c52e88db0ab616643c390e11556273453389b1075e0f5453f831513fe07b40e680308017004436480031a6203ec00b801b157e07bc1228601001614f45f8800f000a1e746988787139a097c05380050f3a28dc07d8ab7013e3d645638a25049a25ea00dc0030022002c07d86cb01561b2200bc007000600143ce8d3101f61e1c4e68011001629e436586c90156005c1a8834b13fe2bdc4d84017800e000c07d80110d96002c36480ab002e34c41d383af000a1e7453c801314ba299c3c28a3705161e1c11e87cf139a006c00e89ff15ee048c3ed844b13620a4c15388d5028e00a42cc401d800e000c002879d1a62005c3c287cf01f60044365800b0d9202ac1d383af14ce28dc3c389cd11b6336435c842d006a073400e8ab7054e1fb42ad8aed0e8e041c02e83a30d2d007600180050f3a34c400b8a67002629743c287cf01f61e1c4e681cd00221b2c00586c901560e9c1d78035085a28dc00d828b047a09dc46d87d70526228c00e8beb066e284411381150216073c2cc859b0ba6025425686930afe02bc01e8036803b28dc46d80e900520cc434c81d70129006e002879d11b634c41998335044e08a407580e9006205bc2ad8ab10fae1f6c14989ff0e2e01540104017800e0044365800301f6002c36480ab051600143ce8d310f0e273453c83eb0842103409989ff0a0613e41a880c70f0a28dc19a8acd01ba006c4bd4013800634c43c28003000a1e7469880fb0f0e0044365800b0d9202ac1428a37002e11ac5f884650a3a01fc0638013074e299c0bd825f01ba04045f58a11003e042c2be85d30b31004e003800300221b2400b851d01f611940638bf10a5211ac002879d146e004c4ff8a791a621e1c4e686cb001602ac27788db07d60074533868b1fd2264c35380c521d2118200bc00300221b2407d86cb051634c400b8421026613e428180c70f0e004c00580ab0d1e007600383eb000a1e744ff8a79139a0d445338fe91326082c19a8ffd01ba006e05f825e802f001c00180050f3a004c4ff8a791a62))) (q (ReplayFast.packedGroup 3 0x24698800b01f6098c0008a5d019a1ce44d8800708d62fc4246848b2016042c0358b5f029625ec0db8581014e05f2003c003000a1e744e68d310002297406687850d1e000c002879d1362002400c8d31001603ec1318421204207840038003000a1e7451b8a79069634c40058263000229740668a6702fe1c3446d83190d2a003487480b102e22892007c00301f600143ce89cd004a003c1d78009000600143ce800b1a62000452e8a670e1a1e1400884871c65004600180050f3a26c40008a5d019a362a007c009000600143ce80fb0016000452e8a670e1a37e424584fd1af61a52006c6970d2a2ea411480948013) (q (ReplayFast.packedGroup 1 0x1e1c0048003000a1e74698800b01f6098c210800114ba0334533870d139a003c00383a7074a052c142806b09161a3c1058090800f003c00180050f3a) (ReplayFast.packedGroup 0 0x15280031a62)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok1846902 : (runProg 6 (evenMask 217) (s1846902,get4 s1846902 0) p1846902).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1.H1 := by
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
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z425 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z427 := (m.upC 9 0 [8, 13, 25] (by decide))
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
  have Z471 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z473 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z510 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z512 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z532 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z538 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z558 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z561 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z562 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z568 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z570 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z586 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z587 := (m.upC 12 0 [13, 8, 44] (by decide))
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
  have Z630 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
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
  have Z691 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z695 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z697 := (m.upC 14 0 [12, 10, 6] (by decide))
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
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z766 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z768 := (m.upC 15 1 [14, 13, 31] (by decide))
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
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z846 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z847 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z849 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z850 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z852 := (m.upC 17 0 [16, 21, 49] (by decide))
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
  have Z911 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z925 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z926 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z929 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z935 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z954 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z957 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z963 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z985 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z989 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z994 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z996 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1011 := (m.upC 20 0 [21, 16, 52] (by decide))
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
  have Z1055 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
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
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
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
  have Z1214 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1215 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1280 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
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
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1366 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1368 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1369 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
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
  have Z1428 := (m.sepC 28 (by decide))
  have Z1432 := (m.upC 28 0 [29, 30, 60] (by decide))
  have Z1443 := (m.upC 28 0 [30, 20, 60] (by decide))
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
  have Z1512 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1513 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1518 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1519 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1528 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1529 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1530 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1531 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1532 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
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
  have Z1552 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1558 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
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
  have Z1581 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1615 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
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
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1757 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1773 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1774 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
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
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1876 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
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
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1976 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1977 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1978 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1993 := (m.upC 38 1 [39, 46, 6] (by decide))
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
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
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
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2202 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2206 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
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
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2279 := (m.upC 44 0 [45, 46, 60] (by decide))
  have Z2298 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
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
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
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
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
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
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2702 := (m.upC 52 0 [53, 54, 60] (by decide))
  have Z2715 := (m.upC 52 0 [54, 60, 20] (by decide))
  have Z2723 := (m.lowC 52 0 [53, 54, 48, 36, 20] (by decide))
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
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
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
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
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
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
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
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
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
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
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
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3621 := (m.bitC 32 0 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 1 0 2 1 (by decide))
  have Z3897 := (m.pairC 1 1 2 0 (by decide))
  have Z3898 := (m.pairC 1 1 2 1 (by decide))
  have Z3900 := (m.pairC 1 0 7 1 (by decide))
  have Z3901 := (m.pairC 1 1 7 0 (by decide))
  have Z3902 := (m.pairC 1 1 7 1 (by decide))
  have Z3904 := (m.pairC 1 1 11 0 (by decide))
  have Z3906 := (m.pairC 1 1 19 0 (by decide))
  have Z3907 := (m.pairC 1 0 25 0 (by decide))
  have Z3908 := (m.pairC 1 1 25 0 (by decide))
  have Z3910 := (m.pairC 1 1 26 0 (by decide))
  have Z3911 := (m.pairC 1 0 28 0 (by decide))
  have Z3912 := (m.pairC 1 1 28 0 (by decide))
  have Z3914 := (m.pairC 1 1 31 0 (by decide))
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
  have Z3932 := (m.pairC 1 1 55 0 (by decide))
  have Z3934 := (m.pairC 1 1 59 0 (by decide))
  have Z3935 := (m.pairC 1 0 61 0 (by decide))
  have Z3936 := (m.pairC 1 1 61 0 (by decide))
  have Z3937 := (m.pairC 1 0 62 0 (by decide))
  have Z3938 := (m.pairC 1 1 62 0 (by decide))
  have Z3940 := (m.pairC 2 0 7 1 (by decide))
  have Z3941 := (m.pairC 2 1 7 0 (by decide))
  have Z3942 := (m.pairC 2 1 7 1 (by decide))
  have Z3944 := (m.pairC 2 1 11 0 (by decide))
  have Z3946 := (m.pairC 2 1 19 0 (by decide))
  have Z3948 := (m.pairC 2 1 25 0 (by decide))
  have Z3950 := (m.pairC 2 1 26 0 (by decide))
  have Z3951 := (m.pairC 2 0 28 0 (by decide))
  have Z3952 := (m.pairC 2 1 28 0 (by decide))
  have Z3954 := (m.pairC 2 1 31 0 (by decide))
  have Z3956 := (m.pairC 2 1 35 0 (by decide))
  have Z3957 := (m.pairC 2 0 41 0 (by decide))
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
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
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
  have Z4035 := (m.pairC 19 0 31 0 (by decide))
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
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4064 := (m.pairC 26 0 31 0 (by decide))
  have Z4065 := (m.pairC 26 0 35 0 (by decide))
  have Z4066 := (m.pairC 26 0 41 0 (by decide))
  have Z4067 := (m.pairC 26 0 42 0 (by decide))
  have Z4068 := (m.pairC 26 0 44 0 (by decide))
  have Z4069 := (m.pairC 26 0 47 0 (by decide))
  have Z4070 := (m.pairC 26 0 49 0 (by decide))
  have Z4071 := (m.pairC 26 0 50 0 (by decide))
  have Z4072 := (m.pairC 26 0 52 0 (by decide))
  have Z4073 := (m.pairC 26 0 55 0 (by decide))
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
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
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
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
  have Z4145 := (m.pairC 47 0 61 0 (by decide))
  have Z4146 := (m.pairC 47 0 62 0 (by decide))
  have Z4147 := (m.pairC 49 0 50 0 (by decide))
  have Z4148 := (m.pairC 49 0 52 0 (by decide))
  have Z4149 := (m.pairC 49 0 55 0 (by decide))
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
  intro h44 h52 h58 h59 h61 h64 h110 h115 h122 h123 h126 h188
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := posOk (f:=f) (i:=61) ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mpr h61)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u57 := Z2912
  have u121 := Z2913
  have u49 := (R u61 (R u57 Z2923 57) 61)
  have u41 := (R u61 (R u57 Z2924 57) 61)
  have u25 := (R u61 (R u57 Z2925 57) 61)
  have u125 := (R u123 (R u121 Z2935 121) 123)
  have u113 := (R u123 (R u121 Z2936 121) 123)
  have u105 := (R u123 (R u121 Z2937 121) 123)
  have u89 := (R u123 (R u121 Z2938 121) 123)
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
  have u145 := (R Z3477 u205 205)
  have u148 := (R Z3512 u211 211)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u161 := (R Z3621 u205 205)
  have u164 := (R Z3656 u211 211)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have u184 := (R Z3828 u210 210)
  have good : Claims4 f s1846902 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),Z3352,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z876,Z4101,Z876,Z876⟩,Z1552,Z2382⟩,⟨⟨(R u71 Z313 71),Z3752,(R u71 Z313 71),(R u71 Z313 71)⟩,Z1035,Z1716,Z2579⟩,⟨⟨Z525,Z3962,Z525,Z525⟩,Z1204,Z1889,Z2792⟩,⟨⟨(R u7 Z691 7),Z4033,(R u7 Z691 7),(R u7 Z691 7)⟩,Z1417,(R (R (R (R Z2141 u41 41) u44 44) u58 58) u170 170),(R u123 (R u121 Z3028 121) 123)⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3412,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z905,Z4119,Z905,Z905⟩,Z1576,Z2409⟩,⟨⟨(R u65 Z399 65),Z3897,(R u65 Z399 65),(R u65 Z399 65)⟩,(R u6 Z1074 6),Z1746,Z2686⟩,⟨⟨Z562,Z3980,Z562,Z562⟩,Z1309,(R u70 Z1944 70),Z2818⟩,⟨⟨(R u71 Z732 71),Z4053,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1462,(R u123 Z2206 123),(R u61 (R u57 Z3116 57) 61)⟩⟩,⟨⟨⟨Z141,Z3498,Z141,Z141⟩,⟨Z952,Z4135,Z952,Z952⟩,Z1621,Z2433⟩,⟨⟨Z450,Z3919,Z450,Z450⟩,(R u7 Z1118 7),Z1799,Z2729⟩,⟨⟨Z586,Z3997,Z586,Z586⟩,(R Z1369 u89 89),(R u71 Z2002 71),(R Z2855 u115 115)⟩,⟨⟨Z775,Z4069,Z775,Z775⟩,Z1494,Z2266,(R u123 Z3243 123)⟩⟩,⟨⟨⟨(R u70 Z275 70),Z3635,(R u70 Z275 70),(R u70 Z275 70)⟩,⟨Z990,(R Z4153 u115 115),Z990,Z990⟩,(R (R (R Z1661 u41 41) u49 49) u161 161),Z2471⟩,⟨⟨Z478,Z3938,Z478,Z478⟩,Z1163,Z1842,Z2761⟩,⟨⟨(R Z630 u69 69),Z4014,(R Z630 u69 69),(R Z630 u69 69)⟩,Z1391,Z2042,Z2895⟩,⟨⟨Z845,Z4085,Z845,Z845⟩,(R Z1529 u126 126),(R (R Z2328 u105 105) u125 125),Z3309⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3372,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z884,Z4106,Z884,Z884⟩,Z1562,Z2388⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3810,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,Z1043,Z1724,(R (R Z2588 u113 113) u122 122)⟩,⟨⟨Z532,(R Z3967 u115 115),Z532,Z532⟩,Z1213,(R Z1900 u69 69),(R Z2804 u126 126)⟩,⟨⟨(R u7 Z703 7),Z4039,(R u7 Z703 7),(R u7 Z703 7)⟩,Z1421,(R (R Z2165 u105 105) u110 110),(R u123 (R u121 Z3041 121) 123)⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3441,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z916,Z4123,Z916,Z916⟩,Z1585,Z2414⟩,⟨⟨Z424,Z3902,Z424,Z424⟩,(R u70 Z1089 70),Z1754,Z2690⟩,⟨⟨Z566,Z3985,Z566,Z566⟩,(R (R Z1319 u89 89) u122 122),Z1958,Z2829⟩,⟨⟨Z749,(R Z4057 u115 115),Z749,Z749⟩,(R Z1478 u125 125),Z2251,(R u61 (R u57 Z3123 57) 61)⟩⟩,⟨⟨⟨Z164,Z3519,Z164,Z164⟩,⟨(R (R Z973 u52 52) u148 148),Z4139,(R (R Z973 u52 52) u148 148),(R (R Z973 u52 52) u148 148)⟩,Z1627,Z2444⟩,⟨⟨Z457,Z3924,Z457,Z457⟩,(R u7 Z1130 7),(R (R (R Z1823 u44 44) u52 52) u164 164),(R (R Z2747 u113 113) u125 125)⟩,⟨⟨(R Z604 u5 5),Z4001,(R Z604 u5 5),(R Z604 u5 5)⟩,Z1378,Z2011,Z2862⟩,⟨⟨Z784,Z4073,Z784,Z784⟩,Z1500,Z2270,(R u123 Z3255 123)⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3645,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨Z997,(R Z4157 u115 115),Z997,Z997⟩,(R (R Z1687 u105 105) u113 113),(R Z2483 u110 110)⟩,⟨⟨Z490,Z3944,Z490,Z490⟩,Z1181,Z1849,Z2767⟩,⟨⟨(R u6 Z648 6),Z4018,(R u6 Z648 6),(R u6 Z648 6)⟩,Z1395,Z2049,Z2901⟩,⟨⟨Z850,Z4089,Z850,Z850⟩,(R Z1533 u126 126),Z2334,(R Z3313 u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3378,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z894,(R Z4111 u126 126),Z894,Z894⟩,Z1566,Z2393⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3820,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,(R Z1053 u69 69),Z1731,(R Z2593 u122 122)⟩,⟨⟨(R (R Z552 u44 44) u140 140),Z3971,(R (R Z552 u44 44) u140 140),(R (R Z552 u44 44) u140 140)⟩,Z1280,(R u6 Z1920 6),Z2808⟩,⟨⟨(R u71 Z717 71),Z4045,(R u71 Z717 71),(R u71 Z717 71)⟩,Z1425,(R (R Z2169 u110 110) u122 122),(R u123 Z3086 123)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3470,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z926,Z4127,Z926,Z926⟩,(R (R Z1609 u64 64) u160 160),Z2420⟩,⟨⟨Z431,Z3908,Z431,Z431⟩,(R u70 Z1097 70),Z1768,(R Z2694 u115 115)⟩,⟨⟨Z570,Z3989,Z570,Z570⟩,Z1339,(R u7 Z1976 7),Z2835⟩,⟨⟨Z758,(R Z4061 u126 126),Z758,Z758⟩,Z1482,Z2256,(R u61 Z3168 61)⟩⟩,⟨⟨⟨Z190,Z3550,Z190,Z190⟩,⟨Z978,Z4143,Z978,Z978⟩,Z1634,(R (R Z2459 u64 64) u176 176)⟩,⟨⟨Z466,(R Z3928 u115 115),Z466,Z466⟩,(R u71 Z1146 71),Z1831,(R (R Z2752 u113 113) u125 125)⟩,⟨⟨Z613,Z4005,Z613,Z613⟩,Z1382,Z2022,(R (R (R Z2880 u52 52) u64 64) u184 184)⟩,⟨⟨Z790,Z4077,Z790,Z790⟩,Z1508,Z2276,Z3295⟩⟩,⟨⟨⟨(R u71 Z301 71),Z3670,(R u71 Z301 71),(R u71 Z301 71)⟩,⟨Z1001,Z4161,Z1001,Z1001⟩,Z1698,(R Z2487 u110 110)⟩,⟨⟨Z504,Z3951,Z504,Z504⟩,Z1190,(R Z1875 u5 5),Z2776⟩,⟨⟨(R u70 Z661 70),Z4025,(R u70 Z661 70),(R u70 Z661 70)⟩,Z1406,Z2060,Z2905⟩,⟨⟨Z858,Z4093,Z858,Z858⟩,Z1538,Z2341,Z3318⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3385,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z898,Z4115,Z898,Z898⟩,Z1571,Z2401⟩,⟨⟨(R u1 Z370 1),Z3854,(R u1 Z370 1),(R u1 Z370 1)⟩,(R u6 Z1060 6),Z1742,(R (R (R (R Z2618 u49 49) u52 52) u59 59) u179 179)⟩,⟨⟨Z557,(R Z3976 u126 126),Z557,Z557⟩,(R (R (R Z1293 u25 25) u58 58) u154 154),(R u6 Z1925 6),Z2813⟩,⟨⟨(R u71 Z726 71),Z4049,(R u71 Z726 71),(R u71 Z726 71)⟩,(R u61 Z1443 61),(R (R (R (R Z2193 u41 41) u44 44) u59 59) u171 171),(R u61 (R u57 Z3106 57) 61)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3489,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R Z948 u115 115),Z4131,(R Z948 u115 115),(R Z948 u115 115)⟩,Z1615,Z2425⟩,⟨⟨Z440,Z3914,Z440,Z440⟩,(R u70 Z1103 70),Z1777,Z2700⟩,⟨⟨Z577,Z3993,Z577,Z577⟩,(R (R Z1347 u59 59) u155 155),(R u71 Z1993 71),Z2846⟩,⟨⟨Z768,Z4065,Z768,Z768⟩,Z1487,Z2262,(R u61 Z3225 61)⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3611,(R u70 Z271 70),(R u70 Z271 70)⟩,⟨Z985,Z4148,Z985,Z985⟩,Z1638,Z2467⟩,⟨⟨Z472,Z3934,Z472,Z472⟩,(R u71 Z1153 71),Z1838,Z2757⟩,⟨⟨Z622,Z4010,Z622,Z622⟩,Z1386,Z2034,Z2886⟩,⟨⟨(R u65 Z821 65),Z4081,(R u65 Z821 65),(R u65 Z821 65)⟩,Z1513,(R (R (R Z2323 u105 105) u110 110) u125 125),Z3299⟩⟩,⟨⟨⟨(R u71 Z309 71),Z3743,(R u71 Z309 71),(R u71 Z309 71)⟩,⟨Z1011,(R Z4165 u126 126),Z1011,Z1011⟩,Z1705,(R (R (R (R Z2563 u49 49) u52 52) u58 58) u178 178)⟩,⟨⟨Z512,Z3957,Z512,Z512⟩,Z1196,Z1881,Z2783⟩,⟨⟨(R u70 Z673 70),Z4029,(R u70 Z673 70),(R u70 Z673 70)⟩,Z1413,Z2117,Z2909⟩,⟨⟨Z868,Z4097,Z868,Z868⟩,Z1543,Z2346,Z3323⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z3353,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z878,Z4102,Z878,Z878⟩,Z1558,Z2383⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3754,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,Z1037,Z1720,Z2580⟩,⟨⟨Z526,Z3964,Z526,Z526⟩,Z1207,Z1890,(R Z2800 u126 126)⟩,⟨⟨(R u7 Z694 7),Z4034,(R u7 Z694 7),(R u7 Z694 7)⟩,Z1418,(R (R (R Z2143 u44 44) u58 58) u170 170),(R u123 (R u121 Z3029 121) 123)⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3413,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z907,Z4120,Z907,Z907⟩,Z1578,Z2410⟩,⟨⟨(R u65 Z405 65),Z3898,(R u65 Z405 65),(R u65 Z405 65)⟩,(R u6 Z1076 6),Z1748,Z2687⟩,⟨⟨Z563,Z3982,Z563,Z563⟩,Z1312,(R u70 Z1947 70),Z2819⟩,⟨⟨Z735,Z4054,Z735,Z735⟩,Z1468,(R u123 Z2216 123),(R u61 (R u57 Z3117 57) 61)⟩⟩,⟨⟨⟨Z161,Z3500,Z161,Z161⟩,⟨Z954,Z4136,Z954,Z954⟩,Z1622,Z2435⟩,⟨⟨Z451,Z3920,Z451,Z451⟩,(R u7 Z1120 7),Z1800,Z2730⟩,⟨⟨Z587,Z3998,Z587,Z587⟩,Z1375,(R u71 Z2003 71),(R Z2857 u115 115)⟩,⟨⟨Z777,Z4070,Z777,Z777⟩,Z1496,Z2267,(R u123 Z3244 123)⟩⟩,⟨⟨⟨(R u70 Z276 70),Z3641,(R u70 Z276 70),(R u70 Z276 70)⟩,⟨Z992,(R Z4154 u115 115),Z992,Z992⟩,(R u65 Z1670 65),Z2479⟩,⟨⟨Z480,Z3940,Z480,Z480⟩,Z1168,Z1846,Z2764⟩,⟨⟨Z633,Z4015,Z633,Z633⟩,Z1392,Z2043,Z2896⟩,⟨⟨Z846,Z4086,Z846,Z846⟩,(R Z1530 u126 126),Z2330,Z3310⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3373,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z886,(R Z4107 u115 115),Z886,Z886⟩,Z1563,Z2389⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3816,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,Z1045,Z1725,(R (R Z2589 u113 113) u122 122)⟩,⟨⟨Z538,(R Z3968 u115 115),Z538,Z538⟩,Z1214,(R Z1901 u69 69),(R Z2805 u126 126)⟩,⟨⟨(R u7 Z704 7),(R Z4042 u115 115),(R u7 Z704 7),(R u7 Z704 7)⟩,Z1422,(R (R (R Z2166 u105 105) u110 110) u122 122),(R u123 (R Z3050 u115 115) 123)⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3443,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z919,Z4124,Z919,Z919⟩,Z1586,Z2416⟩,⟨⟨Z425,Z3904,Z425,Z425⟩,(R u70 Z1091 70),Z1757,Z2691⟩,⟨⟨Z567,Z3986,Z567,Z567⟩,(R (R Z1320 u89 89) u122 122),(R u7 Z1965 7),Z2830⟩,⟨⟨Z751,Z4058,Z751,Z751⟩,(R (R Z1479 u89 89) u125 125),Z2252,(R u61 (R u57 Z3124 57) 61)⟩⟩,⟨⟨⟨Z187,Z3524,Z187,Z187⟩,⟨(R (R Z975 u52 52) u148 148),Z4140,(R (R Z975 u52 52) u148 148),(R (R Z975 u52 52) u148 148)⟩,Z1628,Z2450⟩,⟨⟨Z459,Z3925,Z459,Z459⟩,(R u71 Z1139 71),(R (R (R Z1824 u44 44) u52 52) u164 164),(R (R Z2748 u113 113) u125 125)⟩,⟨⟨Z609,Z4002,Z609,Z609⟩,Z1379,Z2016,Z2863⟩,⟨⟨Z786,Z4074,Z786,Z786⟩,Z1502,Z2272,(R u123 Z3256 123)⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3651,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨Z998,Z4158,Z998,Z998⟩,Z1693,(R Z2484 u110 110)⟩,⟨⟨Z493,Z3946,Z493,Z493⟩,Z1184,Z1850,Z2768⟩,⟨⟨(R u6 Z650 6),Z4019,(R u6 Z650 6),(R u6 Z650 6)⟩,Z1402,Z2051,Z2902⟩,⟨⟨Z852,Z4090,Z852,Z852⟩,Z1534,Z2335,(R Z3314 u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3380,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z895,Z4112,Z895,Z895⟩,Z1567,Z2394⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3823,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,(R Z1054 u69 69),Z1733,Z2613⟩,⟨⟨(R (R Z553 u44 44) u140 140),Z3972,(R (R Z553 u44 44) u140 140),(R (R Z553 u44 44) u140 140)⟩,Z1286,(R u6 Z1921 6),Z2809⟩,⟨⟨(R u71 Z720 71),(R Z4046 u126 126),(R u71 Z720 71),(R u71 Z720 71)⟩,Z1426,Z2170,(R u123 Z3087 123)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3471,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z929,Z4128,Z929,Z929⟩,(R (R Z1610 u64 64) u160 160),Z2421⟩,⟨⟨Z433,Z3910,Z433,Z433⟩,(R u70 Z1099 70),Z1769,(R Z2695 u115 115)⟩,⟨⟨Z574,Z3990,Z574,Z574⟩,(R (R (R Z1344 u25 25) u59 59) u155 155),(R u7 Z1977 7),Z2836⟩,⟨⟨Z760,Z4062,Z760,Z760⟩,Z1483,Z2258,Z3178⟩⟩,⟨⟨⟨(R u6 Z261 6),Z3551,(R u6 Z261 6),(R u6 Z261 6)⟩,⟨Z981,(R Z4145 u126 126),Z981,Z981⟩,Z1635,(R (R (R Z2460 u44 44) u64 64) u176 176)⟩,⟨⟨Z468,Z3929,Z468,Z468⟩,(R u71 Z1148 71),Z1833,Z2753⟩,⟨⟨Z616,Z4006,Z616,Z616⟩,Z1383,Z2025,(R (R (R Z2881 u52 52) u64 64) u184 184)⟩,⟨⟨Z792,Z4078,Z792,Z792⟩,Z1509,(R u61 Z2279 61),Z3296⟩⟩,⟨⟨⟨(R u71 Z302 71),Z3689,(R u71 Z302 71),(R u71 Z302 71)⟩,⟨Z1002,Z4162,Z1002,Z1002⟩,Z1699,Z2541⟩,⟨⟨Z506,Z3952,Z506,Z506⟩,Z1191,(R Z1876 u5 5),Z2777⟩,⟨⟨(R u70 Z664 70),(R Z4026 u115 115),(R u70 Z664 70),(R u70 Z664 70)⟩,Z1407,Z2061,Z2906⟩,⟨⟨Z860,Z4094,Z860,Z860⟩,Z1539,Z2342,Z3319⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3386,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z900,Z4116,Z900,Z900⟩,Z1572,Z2404⟩,⟨⟨(R u1 Z379 1),Z3866,(R u1 Z379 1),(R u1 Z379 1)⟩,(R u6 Z1069 6),Z1743,(R (R (R Z2619 u52 52) u59 59) u179 179)⟩,⟨⟨Z558,Z3977,Z558,Z558⟩,(R (R (R Z1294 u25 25) u58 58) u154 154),(R u70 Z1935 70),Z2814⟩,⟨⟨(R u71 Z727 71),Z4050,(R u71 Z727 71),(R u71 Z727 71)⟩,(R (R Z1449 u25 25) u157 157),(R (R (R (R Z2194 u41 41) u44 44) u59 59) u171 171),(R u61 (R u57 Z3110 57) 61)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3491,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R Z949 u115 115),Z4132,(R Z949 u115 115),(R Z949 u115 115)⟩,Z1616,Z2427⟩,⟨⟨Z442,Z3916,Z442,Z442⟩,Z1105,(R Z1796 u115 115),(R u61 Z2702 61)⟩,⟨⟨Z578,Z3994,Z578,Z578⟩,Z1365,(R u71 Z1997 71),Z2847⟩,⟨⟨Z769,Z4066,Z769,Z769⟩,Z1488,Z2263,(R u61 Z3227 61)⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3613,(R u70 Z272 70),(R u70 Z272 70)⟩,⟨Z986,Z4149,Z986,Z986⟩,Z1639,Z2468⟩,⟨⟨Z473,(R Z3935 u126 126),Z473,Z473⟩,(R u71 Z1155 71),Z1839,Z2758⟩,⟨⟨Z625,(R Z4011 u126 126),Z625,Z625⟩,Z1387,Z2035,Z2890⟩,⟨⟨(R u65 Z824 65),Z4082,(R u65 Z824 65),(R u65 Z824 65)⟩,Z1518,(R (R (R Z2325 u105 105) u110 110) u125 125),Z3300⟩⟩,⟨⟨⟨(R u71 Z310 71),Z3746,(R u71 Z310 71),(R u71 Z310 71)⟩,⟨(R Z1028 u5 5),Z4166,(R Z1028 u5 5),(R Z1028 u5 5)⟩,Z1707,(R (R (R (R Z2565 u49 49) u52 52) u58 58) u178 178)⟩,⟨⟨Z521,Z3958,Z521,Z521⟩,Z1198,Z1883,Z2785⟩,⟨⟨(R u70 Z676 70),(R Z4030 u126 126),(R u70 Z676 70),(R u70 Z676 70)⟩,Z1414,Z2135,Z2910⟩,⟨⟨Z872,Z4098,Z872,Z872⟩,Z1544,Z2348,Z3327⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),Z3355,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z880,Z4104,Z880,Z880⟩,Z1560,Z2385⟩,⟨⟨Z315,Z3756,Z315,Z315⟩,Z1039,Z1721,Z2583⟩,⟨⟨Z527,Z3965,Z527,Z527⟩,Z1210,Z1892,(R Z2801 u126 126)⟩,⟨⟨(R u7 Z695 7),Z4035,(R u7 Z695 7),(R u7 Z695 7)⟩,Z1419,Z2158,(R u123 (R u121 Z3037 121) 123)⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3415,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z911,(R Z4121 u126 126),Z911,Z911⟩,Z1581,Z2411⟩,⟨⟨(R (R Z417 u89 89) u105 105),Z3900,(R (R Z417 u89 89) u105 105),(R (R Z417 u89 89) u105 105)⟩,(R u6 Z1077 6),Z1751,Z2688⟩,⟨⟨Z564,Z3983,Z564,Z564⟩,(R (R Z1317 u89 89) u122 122),(R u70 Z1950 70),Z2823⟩,⟨⟨Z739,Z4055,Z739,Z739⟩,(R (R Z1476 u89 89) u125 125),(R Z2218 u105 105),(R u61 (R u57 Z3118 57) 61)⟩⟩,⟨⟨⟨Z162,Z3501,Z162,Z162⟩,⟨Z957,Z4137,Z957,Z957⟩,Z1623,Z2437⟩,⟨⟨Z453,Z3921,Z453,Z453⟩,(R u7 Z1127 7),Z1812,Z2736⟩,⟨⟨(R Z601 u5 5),Z3999,(R Z601 u5 5),(R Z601 u5 5)⟩,Z1376,(R u71 Z2004 71),(R Z2858 u115 115)⟩,⟨⟨Z778,(R Z4071 u115 115),Z778,Z778⟩,Z1497,Z2268,Z3247⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3642,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z994,(R Z4155 u115 115),Z994,Z994⟩,(R u65 Z1673 65),Z2481⟩,⟨⟨Z481,Z3941,Z481,Z481⟩,Z1172,Z1847,Z2765⟩,⟨⟨(R u6 Z635 6),Z4016,(R u6 Z635 6),(R u6 Z635 6)⟩,Z1393,Z2045,Z2897⟩,⟨⟨Z847,Z4087,Z847,Z847⟩,(R Z1531 u126 126),Z2332,(R Z3311 u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3375,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z889,Z4108,Z889,Z889⟩,Z1564,Z2390⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3817,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,Z1048,Z1727,(R (R Z2591 u113 113) u122 122)⟩,⟨⟨(R (R Z550 u44 44) u140 140),Z3969,(R (R Z550 u44 44) u140 140),(R (R Z550 u44 44) u140 140)⟩,Z1215,Z1905,Z2806⟩,⟨⟨(R u7 Z706 7),Z4043,(R u7 Z706 7),(R u7 Z706 7)⟩,Z1423,(R (R Z2167 u105 105) u122 122),Z3052⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3446,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z921,Z4125,Z921,Z921⟩,Z1587,Z2418⟩,⟨⟨Z427,Z3906,Z427,Z427⟩,(R u70 Z1093 70),Z1760,Z2692⟩,⟨⟨Z568,Z3987,Z568,Z568⟩,(R Z1321 u122 122),(R u7 Z1967 7),Z2832⟩,⟨⟨Z752,Z4059,Z752,Z752⟩,(R (R Z1480 u89 89) u125 125),Z2253,(R u61 Z3166 61)⟩⟩,⟨⟨⟨Z188,Z3545,Z188,Z188⟩,⟨(R (R Z976 u52 52) u148 148),(R Z4141 u115 115),(R (R Z976 u52 52) u148 148),(R (R Z976 u52 52) u148 148)⟩,Z1629,(R (R (R Z2456 u44 44) u64 64) u176 176)⟩,⟨⟨Z460,Z3926,Z460,Z460⟩,(R u71 Z1142 71),(R (R (R Z1825 u44 44) u52 52) u164 164),(R Z2750 u125 125)⟩,⟨⟨Z610,(R Z4003 u115 115),Z610,Z610⟩,Z1380,Z2017,Z2869⟩,⟨⟨Z787,(R Z4075 u126 126),Z787,Z787⟩,Z1505,Z2273,Z3257⟩⟩,⟨⟨⟨(R u7 Z297 7),Z3661,(R u7 Z297 7),(R u7 Z297 7)⟩,⟨Z999,Z4159,Z999,Z999⟩,Z1695,(R Z2485 u110 110)⟩,⟨⟨Z501,Z3948,Z501,Z501⟩,Z1186,Z1851,Z2770⟩,⟨⟨(R u6 Z651 6),Z4021,(R u6 Z651 6),(R u6 Z651 6)⟩,Z1403,Z2054,Z2903⟩,⟨⟨Z854,Z4091,Z854,Z854⟩,Z1535,Z2337,(R Z3316 u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3382,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z896,Z4113,Z896,Z896⟩,Z1569,Z2395⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3824,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,(R Z1055 u69 69),Z1736,(R (R (R (R Z2615 u49 49) u52 52) u59 59) u179 179)⟩,⟨⟨Z554,Z3974,Z554,Z554⟩,(R (R (R Z1291 u25 25) u58 58) u154 154),(R u6 Z1923 6),Z2811⟩,⟨⟨(R u71 Z721 71),Z4047,(R u71 Z721 71),(R u71 Z721 71)⟩,Z1428,Z2188,(R u123 Z3088 123)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3472,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z935,Z4129,Z935,Z935⟩,(R (R Z1612 u64 64) u160 160),Z2422⟩,⟨⟨Z434,Z3911,Z434,Z434⟩,(R u70 Z1100 70),Z1773,(R Z2697 u115 115)⟩,⟨⟨Z575,Z3991,Z575,Z575⟩,(R (R (R Z1345 u25 25) u59 59) u155 155),(R u7 Z1978 7),Z2840⟩,⟨⟨Z761,Z4063,Z761,Z761⟩,Z1485,Z2260,(R (R (R Z3184 u58 58) u64 64) u190 190)⟩⟩,⟨⟨⟨(R u6 Z263 6),Z3602,(R u6 Z263 6),(R u6 Z263 6)⟩,⟨Z982,Z4146,Z982,Z982⟩,Z1636,(R (R (R Z2461 u44 44) u64 64) u176 176)⟩,⟨⟨Z469,Z3930,Z469,Z469⟩,(R u71 Z1150 71),Z1836,Z2754⟩,⟨⟨Z618,Z4007,Z618,Z618⟩,Z1384,Z2028,(R (R (R Z2884 u52 52) u64 64) u184 184)⟩,⟨⟨(R u1 Z795 1),Z4079,(R u1 Z795 1),(R u1 Z795 1)⟩,Z1510,(R (R Z2298 u41 41) u173 173),Z3297⟩⟩,⟨⟨⟨(R u71 Z303 71),Z3690,(R u71 Z303 71),(R u71 Z303 71)⟩,⟨Z1003,(R Z4163 u126 126),Z1003,Z1003⟩,Z1701,Z2560⟩,⟨⟨Z507,Z3954,Z507,Z507⟩,Z1193,Z1879,Z2780⟩,⟨⟨(R u70 Z667 70),Z4027,(R u70 Z667 70),(R u70 Z667 70)⟩,Z1409,Z2062,Z2907⟩,⟨⟨Z863,Z4095,Z863,Z863⟩,Z1540,Z2343,Z3320⟩⟩⟩,⟨⟨⟨⟨Z35,Z3388,Z35,Z35⟩,⟨Z902,(R Z4117 u115 115),Z902,Z902⟩,Z1573,Z2406⟩,⟨⟨(R (R (R Z391 u25 25) u41 41) u137 137),Z3868,(R (R (R Z391 u25 25) u41 41) u137 137),(R (R (R Z391 u25 25) u41 41) u137 137)⟩,(R u6 Z1071 6),Z1744,Z2684⟩,⟨⟨Z560,Z3978,Z560,Z560⟩,Z1306,(R u70 Z1938 70),Z2815⟩,⟨⟨(R u71 Z729 71),Z4051,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1456,(R (R (R Z2195 u44 44) u59 59) u171 171),(R u61 (R u57 Z3111 57) 61)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3495,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R Z950 u115 115),Z4133,(R Z950 u115 115),(R Z950 u115 115)⟩,Z1618,Z2430⟩,⟨⟨Z443,Z3917,Z443,Z443⟩,Z1110,(R Z1797 u115 115),(R u61 Z2715 61)⟩,⟨⟨Z579,Z3995,Z579,Z579⟩,(R u123 Z1366 123),(R u71 Z1999 71),(R Z2853 u115 115)⟩,⟨⟨Z771,Z4067,Z771,Z771⟩,Z1492,Z2264,(R (R (R Z3236 u59 59) u64 64) u191 191)⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3632,(R u70 Z273 70),(R u70 Z273 70)⟩,⟨Z988,(R Z4151 u126 126),Z988,Z988⟩,Z1640,Z2469⟩,⟨⟨Z474,(R Z3936 u126 126),Z474,Z474⟩,(R u71 Z1156 71),Z1840,Z2759⟩,⟨⟨(R Z627 u69 69),(R Z4012 u126 126),(R Z627 u69 69),(R Z627 u69 69)⟩,Z1388,Z2038,Z2891⟩,⟨⟨(R u65 Z830 65),Z4083,(R u65 Z830 65),(R u65 Z830 65)⟩,Z1519,(R (R Z2326 u110 110) u125 125),Z3307⟩⟩,⟨⟨⟨(R u71 Z311 71),Z3749,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨Z1032,(R Z4167 u126 126),Z1032,Z1032⟩,Z1710,(R (R (R Z2566 u49 49) u58 58) u178 178)⟩,⟨⟨Z522,Z3959,Z522,Z522⟩,Z1200,Z1884,Z2786⟩,⟨⟨(R Z682 u110 110),Z4031,(R Z682 u110 110),(R Z682 u110 110)⟩,Z1415,(R (R (R (R Z2138 u41 41) u44 44) u58 58) u170 170),Z2911⟩,⟨⟨Z873,Z4099,Z873,Z873⟩,Z1545,Z2351,Z3328⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3359,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z882,Z4105,Z882,Z882⟩,Z1561,Z2387⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3757,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,Z1041,Z1722,Z2586⟩,⟨⟨Z528,Z3966,Z528,Z528⟩,Z1212,Z1895,(R Z2803 u126 126)⟩,⟨⟨(R u7 Z697 7),Z4037,(R u7 Z697 7),(R u7 Z697 7)⟩,Z1420,(R (R (R Z2164 u105 105) u110 110) u122 122),(R u123 (R u121 Z3038 121) 123)⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3417,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z913,Z4122,Z913,Z913⟩,Z1584,Z2412⟩,⟨⟨Z421,Z3901,Z421,Z421⟩,(R u70 Z1086 70),Z1752,Z2689⟩,⟨⟨Z565,Z3984,Z565,Z565⟩,(R (R Z1318 u89 89) u122 122),(R Z1952 u110 110),Z2824⟩,⟨⟨Z746,Z4056,Z746,Z746⟩,(R (R Z1477 u89 89) u125 125),Z2250,(R u61 (R u57 Z3122 57) 61)⟩⟩,⟨⟨⟨Z163,Z3505,Z163,Z163⟩,⟨Z963,(R Z4138 u126 126),Z963,Z963⟩,Z1626,Z2439⟩,⟨⟨Z454,Z3922,Z454,Z454⟩,(R u7 Z1129 7),(R (R (R Z1820 u44 44) u52 52) u164 164),Z2742⟩,⟨⟨(R Z602 u5 5),Z4000,(R Z602 u5 5),(R Z602 u5 5)⟩,Z1377,Z2005,Z2859⟩,⟨⟨Z781,Z4072,Z781,Z781⟩,Z1499,Z2269,(R u123 Z3254 123)⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3644,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨Z996,(R (R Z4156 u115 115) u126 126),Z996,Z996⟩,(R u65 Z1679 65),(R Z2482 u110 110)⟩,⟨⟨Z484,Z3942,Z484,Z484⟩,Z1178,Z1848,Z2766⟩,⟨⟨(R u6 Z644 6),Z4017,(R u6 Z644 6),(R u6 Z644 6)⟩,Z1394,Z2048,Z2898⟩,⟨⟨Z849,(R Z4088 u126 126),Z849,Z849⟩,(R Z1532 u126 126),Z2333,(R Z3312 u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3376,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z892,Z4110,Z892,Z892⟩,Z1565,Z2392⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3818,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,(R Z1051 u69 69),Z1730,(R (R Z2592 u113 113) u122 122)⟩,⟨⟨(R (R Z551 u44 44) u140 140),Z3970,(R (R Z551 u44 44) u140 140),(R (R Z551 u44 44) u140 140)⟩,Z1269,(R u6 Z1918 6),Z2807⟩,⟨⟨(R u71 Z714 71),Z4044,(R u71 Z714 71),(R u71 Z714 71)⟩,Z1424,(R (R (R Z2168 u105 105) u110 110) u122 122),(R u123 Z3083 123)⟩⟩,⟨⟨⟨Z88,Z3469,Z88,Z88⟩,⟨Z925,(R Z4126 u115 115),Z925,Z925⟩,Z1589,Z2419⟩,⟨⟨Z428,Z3907,Z428,Z428⟩,(R u70 Z1095 70),Z1763,Z2693⟩,⟨⟨Z569,Z3988,Z569,Z569⟩,Z1322,(R u7 Z1968 7),Z2834⟩,⟨⟨Z755,Z4060,Z755,Z755⟩,Z1481,Z2254,(R u61 Z3167 61)⟩⟩,⟨⟨⟨Z189,Z3546,Z189,Z189⟩,⟨(R (R Z977 u52 52) u148 148),Z4142,(R (R Z977 u52 52) u148 148),(R (R Z977 u52 52) u148 148)⟩,Z1633,(R (R (R Z2458 u44 44) u64 64) u176 176)⟩,⟨⟨Z463,(R Z3927 u115 115),Z463,Z463⟩,(R u71 Z1144 71),Z1828,(R (R Z2751 u113 113) u125 125)⟩,⟨⟨Z612,(R Z4004 u115 115),Z612,Z612⟩,Z1381,Z2019,Z2875⟩,⟨⟨Z789,Z4076,Z789,Z789⟩,Z1506,Z2274,(R Z3261 u125 125)⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z3663,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨Z1000,(R Z4160 u126 126),Z1000,Z1000⟩,Z1696,Z2486⟩,⟨⟨Z503,Z3950,Z503,Z503⟩,Z1187,Z1852,Z2771⟩,⟨⟨(R u6 Z653 6),Z4023,(R u6 Z653 6),(R u6 Z653 6)⟩,Z1404,Z2059,Z2904⟩,⟨⟨Z856,Z4092,Z856,Z856⟩,Z1537,Z2340,Z3317⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3384,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z897,Z4114,Z897,Z897⟩,Z1570,Z2399⟩,⟨⟨Z368,Z3825,Z368,Z368⟩,Z1057,Z1741,(R (R (R (R Z2616 u49 49) u52 52) u59 59) u179 179)⟩,⟨⟨Z555,(R Z3975 u126 126),Z555,Z555⟩,(R (R (R Z1292 u25 25) u58 58) u154 154),(R u6 Z1924 6),Z2812⟩,⟨⟨(R u71 Z723 71),Z4048,(R u71 Z723 71),(R u71 Z723 71)⟩,(R u61 Z1432 61),(R (R (R (R Z2191 u41 41) u44 44) u59 59) u171 171),(R Z3104 u122 122)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3488,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R Z947 u115 115),(R Z4130 u126 126),(R Z947 u115 115),(R Z947 u115 115)⟩,(R (R Z1613 u64 64) u160 160),Z2424⟩,⟨⟨Z437,Z3912,Z437,Z437⟩,(R u70 Z1102 70),Z1774,(R Z2698 u115 115)⟩,⟨⟨Z576,Z3992,Z576,Z576⟩,(R (R (R Z1346 u25 25) u59 59) u155 155),(R u71 Z1988 71),Z2841⟩,⟨⟨Z766,Z4064,Z766,Z766⟩,Z1486,Z2261,Z3211⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3610,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨Z984,(R Z4147 u115 115),Z984,Z984⟩,Z1637,Z2466⟩,⟨⟨Z471,Z3932,Z471,Z471⟩,(R u71 Z1152 71),Z1837,Z2755⟩,⟨⟨Z619,Z4008,Z619,Z619⟩,Z1385,Z2033,(R (R (R Z2885 u52 52) u64 64) u184 184)⟩,⟨⟨(R (R (R Z814 u25 25) u49 49) u145 145),Z4080,(R (R (R Z814 u25 25) u49 49) u145 145),(R (R (R Z814 u25 25) u49 49) u145 145)⟩,Z1512,Z2317,Z3298⟩⟩,⟨⟨⟨(R u71 Z308 71),Z3696,(R u71 Z308 71),(R u71 Z308 71)⟩,⟨Z1004,Z4164,Z1004,Z1004⟩,Z1704,(R (R (R (R Z2562 u49 49) u52 52) u58 58) u178 178)⟩,⟨⟨Z510,Z3956,Z510,Z510⟩,Z1194,Z1880,Z2782⟩,⟨⟨(R u70 Z670 70),Z4028,(R u70 Z670 70),(R u70 Z670 70)⟩,Z1412,Z2063,Z2908⟩,⟨⟨Z866,(R Z4096 u115 115),Z866,Z866⟩,Z1541,Z2345,Z3321⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3390,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z903,Z4118,Z903,Z903⟩,Z1575,Z2408⟩,⟨⟨(R u65 Z396 65),Z3896,(R u65 Z396 65),(R u65 Z396 65)⟩,(R u6 Z1073 6),Z1745,Z2685⟩,⟨⟨Z561,Z3979,Z561,Z561⟩,Z1307,(R u70 Z1941 70),Z2817⟩,⟨⟨(R u71 Z730 71),Z4052,(R u71 Z730 71),(R u71 Z730 71)⟩,Z1457,(R u123 Z2202 123),(R u61 (R u57 Z3112 57) 61)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3496,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z951,(R Z4134 u115 115),Z951,Z951⟩,Z1620,Z2432⟩,⟨⟨Z448,Z3918,Z448,Z448⟩,(R u7 Z1116 7),(R Z1798 u115 115),(R (R Z2723 u49 49) u181 181)⟩,⟨⟨Z580,Z3996,Z580,Z580⟩,(R u123 Z1368 123),(R u71 Z2000 71),(R Z2854 u115 115)⟩,⟨⟨Z772,Z4068,Z772,Z772⟩,Z1493,Z2265,(R u123 Z3242 123)⟩⟩,⟨⟨⟨(R u70 Z274 70),Z3633,(R u70 Z274 70),(R u70 Z274 70)⟩,⟨Z989,Z4152,Z989,Z989⟩,(R u1 Z1644 1),Z2470⟩,⟨⟨Z477,Z3937,Z477,Z477⟩,Z1158,Z1841,Z2760⟩,⟨⟨(R Z628 u69 69),Z4013,(R Z628 u69 69),(R Z628 u69 69)⟩,Z1390,Z2040,Z2892⟩,⟨⟨(R (R Z840 u89 89) u113 113),(R Z4084 u115 115),(R (R Z840 u89 89) u113 113),(R (R Z840 u89 89) u113 113)⟩,Z1528,(R (R (R Z2327 u105 105) u110 110) u125 125),Z3308⟩⟩,⟨⟨⟨(R u71 Z312 71),Z3750,(R u71 Z312 71),(R u71 Z312 71)⟩,Z1034,Z1715,(R (R (R Z2567 u52 52) u58 58) u178 178)⟩,⟨⟨Z524,Z3960,Z524,Z524⟩,Z1202,Z1886,Z2791⟩,⟨⟨Z686,Z4032,Z686,Z686⟩,Z1416,(R (R (R (R Z2140 u41 41) u44 44) u58 58) u170 170),(R u123 (R u121 Z3026 121) 123)⟩,⟨⟨Z875,(R Z4100 u126 126),Z875,Z875⟩,Z1546,Z2353,Z3351⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p1846902 ok1846902)
