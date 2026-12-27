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
private def s2161839 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 141303956054201) (lf 155653) (lf 155653)) (node (lf 1335331) (lf 14228267092) (lf 1335331) (lf 1335331)) (lf 106115557187765) (lf 6308945942)) (node (node (lf 647185) (lf 3293449) (lf 647185) (lf 647185)) (node (lf 252227970163572744) (lf 102266795671606) (lf 252227970163572744) (lf 252227970163572744)) (lf 292768064398032928) (lf 52232909938767)) (node (node (lf 30238650327059) (lf 3211591) (lf 30238650327059) (lf 30238650327059)) (node (lf 11879702699) (lf 125358956118106) (lf 11879702699) (lf 11879702699)) (lf 56630687883331) (lf 7382818886)) (node (node (lf 981871590655615122) (lf 15033171973) (lf 981871590655615122) (lf 981871590655615122)) (lf 31339772813337) (lf 14027432139) (lf 62129856929839))) (node (node (node (lf 1089541) (lf 2089087) (lf 1089541) (lf 1089541)) (node (lf 55528357437477) (lf 16644186232) (lf 55528357437477) (lf 55528357437477)) (lf 7084401006900703232156) (lf 136903762043081)) (node (node (lf 139273) (lf 3227925) (lf 139273) (lf 139273)) (node (lf 8560118009301034107016) (lf 117660227125306) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 9445602264933595545760) (lf 140202833862815)) (node (node (lf 7896026202252887867526) (lf 3277149) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 62125695672361) (lf 139653278580836) (lf 62125695672361) (lf 62125695672361)) (lf 360328107062231048) (lf 1117024664621449384)) (node (node (lf 10805813397) (lf 1187975) (lf 10805813397) (lf 10805813397)) (lf 66524816023577) (lf 14027448523) (lf 140203907735787))) (node (node (node (lf 1368199) (lf 17249067249) (lf 1368199) (lf 1368199)) (node (lf 8412490009117514285188) (lf 131951596797976) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 96111964126363120197550110) (lf 9150593986187843141784)) (node (node (lf 84672462880915) (lf 3195173) (lf 84672462880915) (lf 84672462880915)) (node (lf 1053937981860438178) (lf 128655746220096) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 46734412128323) (lf 436900847076114464)) (node (node (lf 88520954912905) (lf 3187075) (lf 88520954912905) (lf 88520954912905)) (lf 31339638464533) (lf 8560262138234951729288) (lf 130857655943338)) (node (node (lf 12819112095) (lf 14362001415) (lf 12819112095) (lf 12819112095)) (lf 136902151184553) (lf 62127843418185) (lf 62129789829168))) (node (node (node (lf 368669) (lf 9482770504547611443392) (lf 368669) (lf 368669)) (node (lf 96218610196643) (lf 136350717116456) (lf 96218610196643) (lf 96218610196643)) (lf 140200551866527) (lf 51133398294557)) (node (node (lf 99516339626131) (lf 3260721) (lf 99516339626131) (lf 99516339626131)) (node (lf 11879686309) (lf 123159530176596) (lf 11879686309) (lf 11879686309)) (lf 125907840344261) (lf 1876069)) (node (node (lf 50029725442067) (lf 12080021509) (lf 50029725442067) (lf 50029725442067)) (lf 34638307581975) (lf 129207314800843) (lf 130307900350669)) (node (node (lf 53330676293661) (lf 17046757502) (lf 53330676293661) (lf 53330676293661)) (lf 105015911211163) (lf 8855446076609906966672) (lf 9445818464106941382832)))) (node (node (node (node (lf 548899) (lf 1040443) (lf 548899) (lf 548899)) (node (lf 23092294615075) (lf 14630920282) (lf 23092294615075) (lf 23092294615075)) (lf 103916399665325) (lf 122610110881943)) (node (node (lf 9961593105864873607174) (lf 3244301) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 128104984289447) (lf 117659958689846) (lf 128104984289447) (lf 128104984289447)) (lf 141300197744829) (lf 69825364418591)) (node (node (lf 84022336846697872777953286) (lf 3342663) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 11745452199) (lf 136354072559706) (lf 11745452199) (lf 11745452199)) (lf 98531217821735768159698950) (lf 60480052314150)) (node (node (lf 1286173) (lf 835589) (lf 1286173) (lf 1286173)) (lf 66524816023607) (lf 15906513101) (lf 69826572574799))) (node (node (node (lf 565253) (lf 69826438225983) (lf 565253) (lf 565253)) (node (lf 88255274378863047984037892) (lf 98966247473176) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 35738356244511) (lf 136904298930389)) (node (node (lf 1187977) (lf 3211543) (lf 1187977) (lf 1187977)) (node (lf 10994736874783114616866) (lf 12483084346) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 1597507) (lf 140202699612367)) (node (node (lf 13745439023113) (lf 3318163) (lf 13745439023113) (lf 13745439023113)) (node (lf 91882494582086001678942224) (lf 17046683750) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (lf 128106595147973) (lf 1925227)) (node (node (lf 1302559) (lf 12080021511) (lf 1302559) (lf 1302559)) (lf 101717107974297) (lf 13893198023) (lf 140203907735727))) (node (node (node (lf 79790579942186610048679940) (lf 141304358904001) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 25841275035683) (lf 100066832859176) (lf 25841275035683) (lf 25841275035683)) (lf 106115691405487) (lf 6241869851)) (node (node (lf 46731190509587) (lf 3162407) (lf 46731190509587) (lf 46731190509587)) (node (lf 3288703019) (lf 116561655005256) (lf 3288703019) (lf 3288703019)) (lf 55530505183301) (lf 123710025179297)) (node (node (lf 119309428007061) (lf 3309947) (lf 119309428007061) (lf 119309428007061)) (lf 30789882642452) (lf 12175256455500821782594) (lf 62129722712109)) (node (node (lf 14966579355) (lf 15033491552) (lf 14966579355) (lf 14966579355)) (lf 9150449853405433594008) (lf 101553901283135817486237712) (lf 141303419363561))) (node (node (node (lf 1286289) (lf 3219847) (lf 1286289) (lf 1286289)) (node (lf 783718705347707014) (lf 105565196386356) (lf 783718705347707014) (lf 783718705347707014)) (lf 9371810785588751548590) (lf 12839366271999406604316)) (node (node (lf 117108525703317) (lf 3277117) (lf 117108525703317) (lf 117108525703317)) (node (lf 15906218149) (lf 131955623329876) (lf 15906218149) (lf 15906218149)) (lf 8412634141899923931268) (lf 6778552356)) (node (node (lf 10404369013426501156891) (lf 12482723845) (lf 10404369013426501156891) (lf 10404369013426501156891)) (lf 279253966913847318) (lf 1053962173398221003) (lf 16175177957)) (node (node (lf 106113677910169) (lf 11275477032) (lf 106113677910169) (lf 106113677910169)) (lf 103366643761306) (lf 6174711828) (lf 2039991)))) (node (node (node (node (lf 1597573) (lf 1702429935492874298) (lf 1597573) (lf 1597573)) (node (lf 93469629776035) (lf 15302008932) (lf 93469629776035) (lf 93469629776035)) (lf 12685107357) (lf 999917878962077846)) (node (node (lf 1302663) (lf 3162383) (lf 1302663) (lf 1302663)) (node (lf 128104984289445) (lf 12214648886) (lf 128104984289445) (lf 128104984289445)) (lf 141300197744801) (lf 123710025195735)) (node (node (lf 100615582834835) (lf 3342667) (lf 100615582834835) (lf 100615582834835)) (node (lf 16040452263) (lf 128657893703776) (lf 16040452263) (lf 16040452263)) (lf 927851487757353094) (lf 136904835899593)) (node (node (lf 4093911069) (lf 16107044869) (lf 4093911069) (lf 4093911069)) (lf 35737953542185) (lf 5436465223) (lf 61030076833839))) (node (node (node (lf 1613957) (lf 17249067199) (lf 1613957) (lf 1613957)) (node (lf 99517413499043) (lf 109961363914776) (lf 99517413499043) (lf 99517413499043)) (lf 69823350956087) (lf 136903762026649)) (node (node (lf 1204243) (lf 3195163) (lf 1204243) (lf 1204243)) (node (lf 102815948431523) (lf 139650460008506) (lf 102815948431523) (lf 102815948431523)) (lf 40686628405315) (lf 9371950412022486253726)) (node (node (lf 252215324504653832) (lf 3309933) (lf 252215324504653832) (lf 252215324504653832)) (node (lf 106114751766697) (lf 136355548954736) (lf 106114751766697) (lf 106114751766697)) (lf 128107132035269) (lf 7449960491)) (node (node (lf 6375612447) (lf 12482723847) (lf 6375612447) (lf 6375612447)) (lf 101717107875993) (lf 16040714439) (lf 1144046262788374702))) (node (node (node (lf 6198790635083801870468) (lf 17249018049) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 56628003282983) (lf 116559507521576) (lf 56628003282983) (lf 56628003282983)) (lf 106115691372703) (lf 14899962010)) (node (node (lf 46732801155093) (lf 3162411) (lf 46732801155093) (lf 46732801155093)) (node (lf 7315267629) (lf 125357748158536) (lf 7315267629) (lf 7315267629)) (lf 97926681079912863791333380) (lf 141302345441489)) (node (node (lf 7969714099905612644488) (lf 1106053) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 103915996881045) (lf 113813212455107) (lf 62129722662957)) (node (node (lf 8191210140627843104918) (lf 1106022) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 1531963) (lf 132505178595529) (lf 141303419347153))) (node (node (node (lf 1417349) (lf 3285391) (lf 1417349) (lf 1417349)) (node (lf 1384489) (lf 119858847760436) (lf 1384489) (lf 1384489)) (lf 9371806279240076607646) (lf 53332690034767)) (node (node (lf 7822122132367603810436) (lf 3309887) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 3288719403) (lf 123159664394326) (lf 3288719403) (lf 3288719403)) (lf 1630279) (lf 128108474179749)) (node (node (lf 102814874558611) (lf 13422362629) (lf 102814874558611) (lf 102814874558611)) (lf 105015642742935) (lf 7315497035) (lf 16175177901)) (node (node (lf 123705863938201) (lf 12215001142) (lf 123705863938201) (lf 123705863938201)) (lf 35738222026797) (lf 14497259716) (lf 139654621479094)))) (node (node (node (node (lf 1335443) (lf 2097340) (lf 1335443) (lf 1335443)) (node (lf 29140078338083) (lf 15704662122) (lf 29140078338083) (lf 29140078338083)) (lf 12953559213) (lf 119311441764505)) (node (node (lf 1695903) (lf 3293455) (lf 1695903) (lf 1695903)) (node (lf 8560118009301034123428) (lf 139650191573046) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 141300197728417) (lf 123710025162959)) (node (node (lf 118209782161559) (lf 3260753) (lf 118209782161559) (lf 118209782161559)) (node (lf 35737416622121) (lf 15301656676) (lf 35737416622121) (lf 35737416622121)) (lf 40136939708425) (lf 136905372803241)) (node (node (lf 6241624093) (lf 17046683653) (lf 6241624093) (lf 6241624093)) (lf 66524279119913) (lf 6375989323) (lf 69826438291503))) (node (node (node (lf 319495) (lf 17114718431) (lf 319495) (lf 319495)) (node (lf 125905692598437) (lf 123155503644696) (lf 125905692598437) (lf 125905692598437)) (lf 34638576148511) (lf 136903761928345)) (node (node (lf 14295127719955) (lf 3178785) (lf 14295127719955) (lf 14295127719955)) (node (lf 129204361715875) (lf 119859653066816) (lf 129204361715875) (lf 129204361715875)) (lf 111063963566275) (lf 53332689952801)) (node (node (lf 101715094462613) (lf 3309935) (lf 101715094462613) (lf 101715094462613)) (lf 8855234388183685070992) (lf 128107668971721) (lf 130857723322570)) (node (node (lf 6375858207) (lf 13422362631) (lf 6375858207) (lf 6375858207)) (lf 101716973658265) (lf 53331750412361) (lf 62129856946225))) (node (node (node (lf 368657) (lf 141303956250849) (lf 368657) (lf 368657)) (node (lf 56628540137507) (lf 125355600674856) (lf 56628540137507) (lf 56628540137507)) (lf 105015911309487) (lf 53332555817045)) (node (node (lf 83418980840616371454885892) (lf 3326251) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 11879686315) (lf 136352864600136) (lf 11879686315) (lf 11879686315)) (lf 117111747289283) (lf 1153045214564909216)) (node (node (lf 7969822190145161560200) (lf 10200743941) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 101167217803412) (lf 129206375243971) (lf 16175177963)) (node (node (lf 53328528793625) (lf 16107233392) (lf 53328528793625) (lf 53328528793625)) (lf 279256166205571098) (lf 132506252353741) (lf 9445818464107210014928))) (node (node (node (lf 1679533) (lf 3178761) (lf 1679533) (lf 1679533)) (node (lf 26940786647049) (lf 128654940913716) (lf 26940786647049) (lf 26940786647049)) (lf 35738356162593) (lf 69825498701911)) (node (node (lf 47830433718291) (lf 3227973) (lf 47830433718291) (lf 47830433718291)) (node (lf 3154468903) (lf 131955757547606) (lf 3154468903) (lf 3154468903)) (lf 56630151028807) (lf 127558718357668)) (node (node (lf 120407194820755) (lf 14362001413) (lf 120407194820755) (lf 120407194820755)) (lf 855785096552431766) (lf 6241755205) (lf 1957999)) (node (node (lf 8264866511433774596240) (lf 12886089792) (lf 8264866511433774596240) (lf 8264866511433774596240)) (lf 35738221977645) (lf 118761551593620) (lf 17249018041))))) (node (node (node (node (node (lf 286725) (lf 1153058409375531192) (lf 286725) (lf 286725)) (node (lf 2617548835) (lf 14362001425) (lf 2617548835) (lf 2617548835)) (lf 106115557187757) (lf 5839044630)) (node (node (lf 385055) (lf 3326217) (lf 385055) (lf 385055)) (node (lf 97318121824421) (lf 105565330604086) (lf 97318121824421) (lf 97318121824421)) (lf 292766964886405152) (lf 69825364451415)) (node (node (lf 47830836371475) (lf 3227975) (lf 47830836371475) (lf 47830836371475)) (node (lf 11879702695) (lf 14630568026) (lf 11879702695) (lf 11879702695)) (lf 56630687948871) (lf 7382818854)) (node (node (lf 981886983952629915) (lf 15033475168) (lf 981886983952629915) (lf 981886983952629915)) (lf 66524279136309) (lf 13758980293) (lf 69826572574823))) (node (node (node (lf 73733) (lf 8523735135) (lf 73733) (lf 73733)) (node (lf 55528894308389) (lf 17046683665) (lf 55528894308389) (lf 55528894308389)) (lf 1564735) (lf 119311441666201)) (node (node (lf 270353) (lf 3277077) (lf 270353) (lf 270353)) (node (lf 1400875) (lf 119859250413626) (lf 1400875) (lf 1400875)) (lf 9445602264933595480224) (lf 122610245099727)) (node (node (lf 7896026205551422750854) (lf 3342685) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 62126769446957) (lf 15704342630) (lf 62126769446957) (lf 62126769446957)) (lf 40136872591368) (lf 1080992018976014504)) (node (node (lf 12684894365) (lf 10201653272) (lf 12684894365) (lf 12684894365)) (lf 66524279021593) (lf 14027448519) (lf 132507192090831))) (node (node (node (lf 1630343) (lf 17249067233) (lf 1630343) (lf 1630343)) (node (lf 8412526040113556504708) (lf 136349643374616) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 96114251527134608856825886) (lf 9150593986187708924056)) (node (node (lf 1220629) (lf 3227941) (lf 1220629) (lf 1220629)) (node (lf 1053944579064430763) (lf 131954281152576) (lf 1053944579064430763) (lf 1053944579064430763)) (lf 55530505150531) (lf 53332622835744)) (node (node (lf 101715631349909) (lf 3195259) (lf 101715631349909) (lf 101715631349909)) (lf 33538661720085) (lf 8560262142083443769480) (lf 1941613)) (node (node (lf 14966595743) (lf 14362402902) (lf 14966595743) (lf 14966595743)) (lf 136902151184537) (lf 62128917192781) (lf 508967238280806448))) (node (node (node (lf 630813) (lf 3162371) (lf 630813) (lf 630813)) (node (lf 100616656707747) (lf 139649252048936) (lf 100616656707747) (lf 100616656707747)) (lf 140200551833775) (lf 53332555767885)) (node (node (lf 117108525670547) (lf 3309873) (lf 117108525670547) (lf 117108525670547)) (node (lf 12685025453) (lf 125358553464916) (lf 12685025453) (lf 12685025453)) (lf 125908377215173) (lf 59930162274341)) (node (node (lf 32437673615379) (lf 12080685108) (lf 32437673615379) (lf 32437673615379)) (lf 34088619008038) (lf 129207314768067) (lf 130307900350637)) (node (node (lf 53330676293657) (lf 10200743953) (lf 53330676293657) (lf 53330676293657)) (lf 104466222637226) (lf 1744981) (lf 9445818463007429755056)))) (node (node (node (node (lf 9518817198302440767492) (lf 876635) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 11208532131) (lf 15033171985) (lf 11208532131) (lf 11208532131)) (lf 103916399665309) (lf 122609976533143)) (node (node (lf 1302673) (lf 3260685) (lf 1302673) (lf 1302673)) (node (lf 101716168335497) (lf 119858981978166) (lf 101716168335497) (lf 101716168335497)) (lf 141300197744825) (lf 105784551419033653416149022)) (node (node (lf 84023517438318590189256710) (lf 3162443) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 12819226795) (lf 139652607492186) (lf 12819226795) (lf 12819226795)) (lf 113812943986883) (lf 136905372803301)) (node (node (lf 2214830107) (lf 1089638) (lf 2214830107) (lf 2214830107)) (lf 31339772715033) (lf 15906480325) (lf 69826572574767))) (node (node (node (lf 1122437) (lf 69826371108926) (lf 1122437) (lf 1122437)) (node (lf 95119098552483) (lf 100065759117336) (lf 95119098552483) (lf 95119098552483)) (lf 69823350956091) (lf 123709622493337)) (node (node (lf 1319057) (lf 3227927) (lf 1319057) (lf 1319057)) (node (lf 10994736881380318609451) (lf 128655343566906) (lf 10994736881380318609451) (lf 10994736881380318609451)) (lf 4765294659) (lf 140202699612319)) (node (node (lf 18143619768329) (lf 3342687) (lf 18143619768329) (lf 18143619768329)) (node (lf 97318524526761) (lf 131957099724906) (lf 97318524526761) (lf 97318524526761)) (lf 110514274869385) (lf 7449976939)) (node (node (lf 2214846491) (lf 12080701492) (lf 2214846491) (lf 2214846491)) (lf 136901614297269) (lf 14966972619) (lf 140203773485263))) (node (node (node (lf 79791760533807327459983364) (lf 141304358772929) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 30239321546787) (lf 102265856147496) (lf 30239321546787) (lf 30239321546787)) (lf 106115691405471) (lf 423388948615217178)) (node (node (lf 46732801122323) (lf 3211559) (lf 46732801122323) (lf 46732801122323)) (node (lf 3020251173) (lf 117661166649416) (lf 3020251173) (lf 3020251173)) (lf 55531042054213) (lf 141302345490641)) (node (node (lf 119309428072601) (lf 3342715) (lf 119309428072601) (lf 119309428072601)) (lf 32988905898004) (lf 12175328513094859710530) (lf 59930565189709)) (node (node (lf 12819095703) (lf 15301640199) (lf 12819095703) (lf 12819095703)) (lf 9150418326558640242840) (lf 101553901350691461298487312) (lf 132507192074449))) (node (node (node (lf 1417361) (lf 3227907) (lf 1417361) (lf 1417361)) (node (lf 819747502366670982) (lf 109963242962996) (lf 819747502366670982) (lf 819747502366670982)) (lf 9371810785588751548574) (lf 12839352759550854397980)) (node (node (lf 117110136316053) (lf 3309885) (lf 117110136316053) (lf 117110136316053)) (node (lf 15906349229) (lf 136353669906516) (lf 15906349229) (lf 15906349229)) (lf 8412670170696942895236) (lf 59380406452260)) (node (node (lf 87421711769747) (lf 12483338298) (lf 87421711769747) (lf 87421711769747)) (lf 105015777091751) (lf 1053962173398212802) (lf 132507057823949)) (node (node (lf 123705863954585) (lf 12080021521) (lf 123705863954585) (lf 123705863954585)) (lf 104466155389082) (lf 5704810516) (lf 2089175)))) (node (node (node (node (lf 1204359) (lf 17248919741) (lf 1204359) (lf 1204359)) (node (lf 1351717) (lf 835601) (lf 1351717) (lf 1351717)) (lf 106115557138605) (lf 123709622509781)) (node (node (lf 1433735) (lf 3211535) (lf 1433735) (lf 1433735)) (node (lf 128105521160357) (lf 128655075131446) (lf 128105521160357) (lf 128105521160357)) (lf 106115557171361) (lf 123710025195727)) (node (node (lf 118207768879251) (lf 3178833) (lf 118207768879251) (lf 118207768879251)) (node (lf 16040583343) (lf 131956428636256) (lf 16040583343) (lf 16040583343)) (lf 963883583311200390) (lf 136904835899561)) (node (node (lf 6241394717) (lf 16107217008) (lf 6241394717) (lf 6241394717)) (lf 35737953542169) (lf 6376005711) (lf 69826438324303))) (node (node (node (lf 1105927) (lf 141304358887647) (lf 1105927) (lf 1105927)) (node (lf 125905692565667) (lf 116558433779736) (lf 125905692565667) (lf 125905692565667)) (lf 69823350956079) (lf 136904298930377)) (node (node (lf 1543675923) (lf 3244315) (lf 1543675923) (lf 1543675923)) (node (lf 129204227498147) (lf 109964048269376) (lf 129204227498147) (lf 129204227498147)) (lf 13356277955) (lf 1843297)) (node (node (lf 252219172996694024) (lf 3342701) (lf 252219172996694024) (lf 252219172996694024)) (node (lf 132503030833321) (lf 139654083887216) (lf 132503030833321) (lf 132503030833321)) (lf 128107668906181) (lf 495455339819909162)) (node (node (lf 6375596059) (lf 12483354682) (lf 6375596059) (lf 6375596059)) (lf 106115288703145) (lf 16040845519) (lf 1144046262788145326))) (node (node (node (lf 7379382255801213173892) (lf 17248952545) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 56628540153895) (lf 117659019165736) (lf 56628540153895) (lf 56628540153895)) (lf 140200686117047) (lf 122060489179290)) (node (node (lf 46732801187861) (lf 3195179) (lf 46732801187861) (lf 46732801187861)) (node (lf 4094009381) (lf 13422608456) (lf 4094009381) (lf 4094009381)) (lf 112713432342723) (lf 141302345441441)) (node (node (lf 7969822190145161576596) (lf 1187845) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 846777897163456660) (lf 120410416455883) (lf 13429734148749316948012)) (node (node (lf 1318945) (lf 15704342535) (lf 1318945) (lf 1318945)) (lf 4228358203) (lf 132506252353743) (lf 141303419314385))) (node (node (node (lf 1679493) (lf 3318163) (lf 1679493) (lf 1679493)) (node (lf 26940786663461) (lf 123157382692916) (lf 26940786663461) (lf 26940786663461)) (lf 1581121) (lf 69825498701915)) (node (node (lf 7822230220957683957892) (lf 3350935) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 3288719399) (lf 125358687682646) (lf 3288719399) (lf 3288719399)) (lf 47833655337027) (lf 130307497435301)) (node (node (lf 120407060603027) (lf 13422862408) (lf 120407060603027) (lf 120407060603027)) (lf 12819292327) (lf 5436448837) (lf 15906676941)) (node (node (lf 123708011454621) (lf 12482723857) (lf 123708011454621) (lf 123708011454621)) (lf 35738222026781) (lf 14497259668) (lf 2039929)))) (node (node (node (node (lf 1597587) (lf 17181802684) (lf 1597587) (lf 1597587)) (node (lf 55528357404707) (lf 16107044881) (lf 55528357404707) (lf 55528357404707)) (lf 12953559197) (lf 123709622509769)) (node (node (lf 1695919) (lf 3326223) (lf 1695919) (lf 1695919)) (node (lf 8560081976655523119240) (lf 105565599039546) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 141300197630113) (lf 140202833862871)) (node (node (lf 100615985488019) (lf 3342673) (lf 100615985488019) (lf 100615985488019)) (node (lf 62125695688745) (lf 128658162139236) (lf 62125695688745) (lf 62125695688745)) (lf 44535120453641) (lf 132506789159081)) (node (node (lf 10805813403) (lf 17046741118) (lf 10805813403) (lf 10805813403)) (lf 66524279119897) (lf 6375989319) (lf 110620845065368920025317422))) (node (node (node (lf 581639) (lf 17114587327) (lf 581639) (lf 581639)) (node (lf 125906229469349) (lf 125354526933016) (lf 125906229469349) (lf 125906229469349)) (lf 69823216705591) (lf 9150593986187843240136)) (node (node (lf 10134659219) (lf 3211553) (lf 10134659219) (lf 10134659219)) (node (lf 129205167055019) (lf 123158187999296) (lf 129205167055019) (lf 129205167055019)) (lf 1613893) (lf 53332555735073)) (node (node (lf 119307280507029) (lf 3342703) (lf 119307280507029) (lf 119307280507029)) (lf 8855301943827497320592) (lf 8560262142083443769540) (lf 130857723322538)) (node (node (lf 3468267126628559306774) (lf 13422878792) (lf 3468267126628559306774) (lf 3468267126628559306774)) (lf 136901614280873) (lf 62127843434569) (lf 62129856716849))) (node (node (node (lf 630801) (lf 141303956250817) (lf 630801) (lf 630801)) (node (lf 56628540203047) (lf 11275124776) (lf 56628540203047) (lf 56628540203047)) (lf 105015911309471) (lf 53332555817037)) (node (node (lf 86321931657363) (lf 3178801) (lf 86321931657363) (lf 86321931657363)) (node (lf 11611234469) (lf 139651399532616) (lf 11611234469) (lf 11611234469)) (lf 125907840311491) (lf 1153045214564843680)) (node (node (lf 1269787) (lf 10201636888) (lf 1269787) (lf 1269787)) (lf 103366241058964) (lf 129207314784459) (lf 132507057873101)) (node (node (lf 53330676293663) (lf 16643981319) (lf 53330676293663) (lf 53330676293663)) (lf 105016045559979) (lf 132506252353737) (lf 9445818464107210014896))) (node (node (node (lf 918828892453732484) (lf 3211529) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 252227970163589156) (lf 131953475846196) (lf 252227970163589156) (lf 252227970163589156)) (lf 35738221944865) (lf 53332690001951)) (node (node (lf 30238650343447) (lf 3293509) (lf 30238650343447) (lf 30238650343447)) (node (lf 4228243495) (lf 136353804124246) (lf 4228243495) (lf 4228243495)) (lf 56630687899719) (lf 129757741613220)) (node (node (lf 120409073901723) (lf 14362386518) (lf 120409073901723) (lf 120409073901723)) (lf 1515577) (lf 7315497029) (lf 62129856929895)) (node (node (lf 8265006124671624773776) (lf 13422362641) (lf 8265006124671624773776) (lf 8265006124671624773776)) (lf 35738221977629) (lf 1761367) (lf 16712016057))))) (node (node (node (node (node (lf 286739) (lf 1040491) (lf 286739) (lf 286739)) (node (lf 2885984291) (lf 14362484822) (lf 2885984291) (lf 2885984291)) (lf 106115557187741) (lf 51682885550102)) (node (node (lf 647199) (lf 3178765) (lf 647199) (lf 647199)) (node (lf 92919941079177) (lf 109963377180726) (lf 92919941079177) (lf 92919941079177)) (lf 106115691421873) (lf 52232909938719)) (node (node (lf 47832446984211) (lf 3260743) (lf 47832446984211) (lf 47832446984211)) (node (lf 12819243183) (lf 128657491050586) (lf 12819243183) (lf 12819243183)) (lf 98530627489893313900199942) (lf 60480052314150)) (node (node (lf 981886983818403986) (lf 15301640197) (lf 981886983818403986) (lf 981886983818403986)) (lf 35737953558569) (lf 15906480331) (lf 62129856897103))) (node (node (node (lf 172037) (lf 8523735103) (lf 172037) (lf 172037)) (node (lf 55528894341157) (lf 17046839422) (lf 55528894341157) (lf 55528894341157)) (lf 35738356244535) (lf 136903762043033)) (node (node (lf 401425) (lf 3326229) (lf 401425) (lf 401425)) (node (lf 32438747488291) (lf 123157785346106) (lf 32438747488291) (lf 32438747488291)) (lf 9445602264933327044768) (lf 140202699612375)) (node (node (lf 1253401) (lf 3162463) (lf 1253401) (lf 1253401)) (node (lf 62126769446953) (lf 16107044966) (lf 62126769446953) (lf 62126769446953)) (lf 43985364631560) (lf 1117020815994978472)) (node (node (lf 12684861589) (lf 11274616839) (lf 12684861589) (lf 12684861589)) (lf 106115288719541) (lf 14966989007) (lf 132507192090799))) (node (node (node (lf 1122313) (lf 17249067201) (lf 1122313) (lf 1122313)) (node (lf 8412526040113757855876) (lf 139648178307096) (lf 8412526040113757855876) (lf 8412526040113757855876)) (lf 96114251522628260181950494) (lf 1794139)) (node (node (lf 29138736029715) (lf 3309861) (lf 29138736029715) (lf 29138736029715)) (node (lf 1053944578930204834) (lf 136352327729216) (lf 1053944578930204834) (lf 1053944578930204834)) (lf 55531042021443) (lf 53332488618016)) (node (node (lf 119307817394325) (lf 3219847) (lf 119307817394325) (lf 119307817394325)) (lf 32989107363876) (lf 8560262142083443753096) (lf 62129722712165)) (node (node (lf 10671579287) (lf 14630838362) (lf 10671579287) (lf 10671579287)) (lf 136901614182553) (lf 62128917192777) (lf 62129789599792))) (node (node (node (lf 630829) (lf 3187075) (lf 630829) (lf 630829)) (node (lf 100617059377319) (lf 100067638165556) (lf 100617059377319) (lf 100617059377319)) (lf 140200551833759) (lf 53332555767837)) (node (node (lf 117110136283283) (lf 3326257) (lf 117110136283283) (lf 117110136283283)) (node (lf 15906250925) (lf 14227914836) (lf 15906250925) (lf 15906250925)) (lf 125908377247941) (lf 7248584772)) (node (node (lf 10404224882845128286226) (lf 12214255621) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 34088619008022) (lf 981897982156300482) (lf 15906726093)) (node (node (lf 87045020344130017658339344) (lf 10201735192) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (lf 104466222637210) (lf 51132995510293) (lf 2089209)))) (node (node (node (node (lf 1204357) (lf 876603) (lf 1204357) (lf 1204357)) (node (lf 11476967587) (lf 15033573472) (lf 11476967587) (lf 11476967587)) (lf 12685107381) (lf 14967038103)) (node (node (lf 1433745) (lf 3293453) (lf 1433745) (lf 1433745)) (node (lf 128105521160359) (lf 123157516910646) (lf 128105521160359) (lf 128105521160359)) (lf 106115691323553) (lf 105785658228184424664121374)) (node (node (lf 84023517546408279781031942) (lf 3195211) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 16040452267) (lf 125359358771296) (lf 16040452267) (lf 16040452267)) (lf 118210990497987) (lf 132506789388489)) (node (node (lf 1946378261) (lf 15704342533) (lf 1946378261) (lf 1946378261)) (lf 66524279136297) (lf 1062963875027697860) (lf 69826438324327))) (node (node (node (lf 1220741) (lf 17249067247) (lf 1220741) (lf 1220741)) (node (lf 99517145063587) (lf 102264782405656) (lf 99517145063587) (lf 99517145063587)) (lf 35738356211759) (lf 136903762026697)) (node (node (lf 1450129) (lf 3277079) (lf 1450129) (lf 1450129)) (node (lf 102816082665643) (lf 131953878499386) (lf 102816082665643) (lf 102816082665643)) (lf 5033730115) (lf 8265145767599913156766)) (node (node (lf 18143619751945) (lf 3178861) (lf 18143619751945) (lf 18143619751945)) (node (lf 106114751783081) (lf 136355146301546) (lf 106114751783081) (lf 106114751783081)) (lf 128107132035271) (lf 61030211084363)) (node (node (lf 2214846487) (lf 12214255623) (lf 2214846487) (lf 2214846487)) (lf 106115288719529) (lf 16040714443) (lf 140203773485231))) (node (node (node (lf 79791760605864921497911300) (lf 17249018097) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 56627600613411) (lf 105564391079976) (lf 56627600613411) (lf 56627600613411)) (lf 140200686117051) (lf 122610245001371)) (node (node (lf 29139004497941) (lf 3227943) (lf 29139004497941) (lf 29139004497941)) (node (lf 3288703013) (lf 119860189937736) (lf 3288703013) (lf 3288703013)) (lf 55531042086981) (lf 123710025113761)) (node (node (lf 119309428007049) (lf 1105925) (lf 119309428007049) (lf 119309428007049)) (lf 270246767524872212) (lf 12175328519692063703115) (lf 59930565189677)) (node (node (lf 14966579351) (lf 15301927012) (lf 14966579351) (lf 14966579351)) (lf 9150449853405433495704) (lf 114912858317001) (lf 141303419347177))) (node (node (node (lf 1679505) (lf 3252619) (lf 1679505) (lf 1679505)) (node (lf 819750800968704134) (lf 116560312827956) (lf 819750800968704134) (lf 819750800968704134)) (lf 9371810785588751483038) (lf 1826911)) (node (node (lf 117110136348821) (lf 3211583) (lf 117110136348821) (lf 117110136348821)) (node (lf 8707709976289488486564) (lf 139652204838996) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 8412670172895966150788) (lf 130307766132933)) (node (node (lf 102815008792731) (lf 12885426181) (lf 102815008792731) (lf 102815008792731)) (lf 12819308727) (lf 1679437) (lf 132507057823917)) (node (node (lf 123708011454623) (lf 12080783412) (lf 123708011454623) (lf 123708011454623)) (lf 1548349) (lf 50583239688212) (lf 2089143)))) (node (node (node (node (lf 1335431) (lf 2097388) (lf 1335431) (lf 1335431)) (node (lf 29139809902627) (lf 1187942) (lf 29139809902627) (lf 29139809902627)) (lf 106115557138589) (lf 119311441764553)) (node (node (lf 1695879) (lf 3244303) (lf 1695879) (lf 1695879)) (node (lf 128104447385737) (lf 131953610063926) (lf 128104447385737) (lf 128104447385737)) (lf 141300197728441) (lf 140202833862875)) (node (node (lf 100615985504407) (lf 3211601) (lf 100615985504407) (lf 100615985504407)) (node (lf 8781505959783715651750) (lf 136354475212896) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 1646665) (lf 128108474212521)) (node (node (lf 4093878293) (lf 16643981317) (lf 4093878293) (lf 4093878293)) (lf 66524816023605) (lf 7449747535) (lf 69826438324271))) (node (node (node (lf 73735) (lf 141304358887615) (lf 73735) (lf 73735)) (node (lf 125906229436579) (lf 117657945423896) (lf 125906229436579) (lf 125906229436579)) (lf 69823350956063) (lf 123709622395033)) (node (node (lf 1812111379) (lf 3277083) (lf 1812111379) (lf 1812111379)) (node (lf 129205167038635) (lf 116561118134336) (lf 129205167038635) (lf 129205167038635)) (lf 13624713411) (lf 53332690051153)) (node (node (lf 252219172996677640) (lf 3211631) (lf 252219172996677640) (lf 252219172996677640)) (node (lf 132504104607913) (lf 139654620758136) (lf 132504104607913) (lf 132504104607913)) (lf 119310502109321) (lf 131407546245323)) (node (node (lf 4228112407) (lf 12885426183) (lf 4228112407) (lf 4228112407)) (lf 106115288703129) (lf 1712209) (lf 1974385))) (node (node (node (lf 7379454313395251101828) (lf 17248952513) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 30239724199971) (lf 119858042454056) (lf 30239724199971) (lf 30239724199971)) (lf 140200686117039) (lf 14698496154)) (node (node (lf 83417800140907063963435012) (lf 3244331) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 7315234853) (lf 128656283091016) (lf 7315234853) (lf 7315234853)) (lf 117111478853827) (lf 1153045214564909264)) (node (node (lf 7969822186296669536392) (lf 1089553) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 103366442524836) (lf 129206509478091) (lf 13429720636300764741676)) (node (node (lf 53328528793629) (lf 15704580202) (lf 53328528793629) (lf 53328528793629)) (lf 4094124075) (lf 123709085556937) (lf 141303419314353))) (node (node (node (lf 1417373) (lf 3326211) (lf 1417373) (lf 1417373)) (node (lf 22542605918217) (lf 125356405981236) (lf 22542605918217) (lf 22542605918217)) (lf 35738356260913) (lf 53332690034719)) (node (node (lf 1237015) (lf 3178821) (lf 1237015) (lf 1237015)) (node (lf 4228259887) (lf 14362132566) (lf 4228259887) (lf 4228259887)) (lf 56629748359235) (lf 129757943210180)) (node (node (lf 120409073885339) (lf 14227767301) (lf 120409073885339) (lf 120409073885339)) (lf 12819292311) (lf 6241787981) (lf 15906676909)) (node (node (lf 123708011454617) (lf 12483436602) (lf 123708011454617) (lf 123708011454617)) (lf 33539064504365) (lf 118761551593620) (lf 17249018089)))) (node (node (node (node (lf 1597603) (lf 1933500) (lf 1597603) (lf 1597603)) (node (lf 55528894275619) (lf 16107315312) (lf 55528894275619) (lf 55528894275619)) (lf 12685058221) (lf 136904298930391)) (node (node (lf 927837191354318982) (lf 3178773) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 8560118005452542083208) (lf 109963645616186) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 7121298999747529801888) (lf 123710025162911)) (node (node (lf 6715326495144419672198) (lf 3195229) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 62126769446959) (lf 131956697071716) (lf 62126769446959) (lf 62126769446959)) (lf 44535120437257) (lf 136904835670185)) (node (node (lf 10537361557) (lf 1187847) (lf 10537361557) (lf 10537361557)) (lf 35737953443865) (lf 7449731143) (lf 110621361578709332567638062))) (node (node (node (lf 1122439) (lf 1153061708313116862) (lf 1122439) (lf 1122439)) (node (lf 125906229502117) (lf 10201382936) (lf 125906229502117) (lf 125906229502117)) (lf 69823216672815) (lf 9150593986187843240088)) (node (node (lf 10403094675) (lf 3277089) (lf 10403094675) (lf 10403094675)) (node (lf 129205167022243) (lf 125357211287616) (lf 129205167022243) (lf 129205167022243)) (lf 46734143692867) (lf 53332622934096)) (node (node (lf 88520954929289) (lf 3252619) (lf 88520954929289) (lf 88520954929289)) (lf 8855301943827363070096) (lf 7969930299079227113608) (lf 1071986469458493610)) (node (node (lf 10805829787) (lf 14227767303) (lf 10805829787) (lf 10805829787)) (lf 136901614280857) (lf 62128917192783) (lf 62129722499121))) (node (node (node (lf 237573) (lf 141303956119745) (lf 237573) (lf 237573)) (node (lf 88858040197222780681601030) (lf 128654135607336) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 140200551866551) (lf 53332555816989)) (node (node (lf 99516071190675) (lf 3211569) (lf 99516071190675) (lf 99516071190675)) (node (lf 12684992683) (lf 117661971955796) (lf 12684992683) (lf 12684992683)) (lf 125908377182403) (lf 9445746397715736690848)) (node (node (lf 17044376608787) (lf 11274616837) (lf 17044376608787) (lf 17044376608787)) (lf 846777897163456660) (lf 120410416439491) (lf 132507057873069)) (node (node (lf 35736342732825) (lf 16644104312) (lf 35736342732825) (lf 35736342732825)) (lf 105016045559963) (lf 8265082710607389065360) (lf 8892402629997261095088))) (node (node (node (lf 253969) (lf 3227913) (lf 253969) (lf 253969)) (node (lf 252224121671548936) (lf 136351522422836) (lf 252224121671548936) (lf 252224121671548936)) (lf 292768064666533936) (lf 69825498701903)) (node (node (lf 47830836387863) (lf 3342661) (lf 47830836387863) (lf 47830836387863)) (node (lf 7449468967) (lf 139652339056726) (lf 7449468967) (lf 7449468967)) (lf 47834057990211) (lf 1062977070777794724)) (node (node (lf 120409073868947) (lf 14630469637) (lf 120409073868947) (lf 120409073868947)) (lf 35737953558581) (lf 7315628109) (lf 69826572574827)) (node (node (lf 8265006124671624741008) (lf 13422960712) (lf 8265006124671624741008) (lf 8265006124671624741008)) (lf 11658630518499585654812) (lf 52232641372183) (lf 16711884985))))) (node (node (node (node (node (lf 548883) (lf 1040475) (lf 548883) (lf 548883)) (node (lf 2886000675) (lf 14630469649) (lf 2886000675) (lf 2886000675)) (lf 12953559227) (lf 14967054551)) (node (node (lf 647215) (lf 3195149) (lf 647215) (lf 647215)) (node (lf 128104447402149) (lf 116560447045686) (lf 128104447402149) (lf 128104447402149)) (lf 106115691421857) (lf 69825364418639)) (node (node (lf 47832447049751) (lf 3293511) (lf 47832447049751) (lf 47832447049751)) (node (lf 16040468655) (lf 131956025983066) (lf 16040468655) (lf 16040468655)) (lf 98531217785703672605851654) (lf 6912786470)) (node (node (lf 981886983952621714) (lf 15301910628) (lf 981886983952621714) (lf 981886983952621714)) (lf 35737953558553) (lf 14027432133) (lf 62129856897071))) (node (node (node (lf 303109) (lf 8523604031) (lf 303109) (lf 303109)) (node (lf 88253503491431971867082756) (lf 92369177608216) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 35738356244527) (lf 123709622493385)) (node (node (lf 663569) (lf 3162391) (lf 663569) (lf 663569)) (node (lf 10994520702001000833058) (lf 125356808634426) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 9445602263833815416992) (lf 122610245099679)) (node (node (lf 18143619768341) (lf 3277151) (lf 18143619768341) (lf 18143619768341)) (node (lf 91880723694654925561987088) (lf 16643981414) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (lf 43985364615176) (lf 1117024664621220008)) (node (node (lf 846764701413228692) (lf 11275395112) (lf 846764701413228692) (lf 846764701413228692)) (lf 101717107974313) (lf 16040730831) (lf 140203907735759))) (node (node (node (lf 40134926082057) (lf 141304358904033) (lf 40134926082057) (lf 40134926082057)) (node (lf 1368103) (lf 98967321215016) (lf 1368103) (lf 1368103)) (lf 106115691405495) (lf 6376104027)) (node (node (lf 46730922074131) (lf 3326245) (lf 46730922074131) (lf 46730922074131)) (node (lf 1417261) (lf 139650862661696) (lf 1417261) (lf 1417261)) (lf 46734412161093) (lf 141302345490649)) (node (node (lf 119307280490633) (lf 3277179) (lf 119307280490633) (lf 119307280490633)) (lf 32989107363860) (lf 1663051) (lf 62129722712141)) (node (node (lf 12819095707) (lf 15033171975) (lf 12819095707) (lf 12819095707)) (lf 9150449853405433594024) (lf 101553310987325458780586000) (lf 62129655382064))) (node (node (node (lf 9887797121271134814212) (lf 3195139) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 100617059360931) (lf 102266661453876) (lf 100617059360931) (lf 100617059360931)) (lf 7084410014100092207262) (lf 12839366271999406669852)) (node (node (lf 99516339658901) (lf 3195197) (lf 99516339658901) (lf 99516339658901)) (node (lf 12684992677) (lf 128657088397396) (lf 12684992677) (lf 12684992677)) (lf 7822338331541218279556) (lf 7248584740)) (node (node (lf 10404368998033204142098) (lf 12214902838) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 30790016876566) (lf 1053955576194228418) (lf 15906726061)) (node (node (lf 87046200935750735069642768) (lf 11274616849) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (lf 855787295844155546) (lf 6174711876) (lf 2040023)))) (node (node (node (node (lf 1335429) (lf 745531) (lf 1335429) (lf 1335429)) (node (lf 11476983971) (lf 15301640209) (lf 11476983971) (lf 11476983971)) (lf 12685107373) (lf 14430036119)) (node (node (lf 1695889) (lf 3326221) (lf 1695889) (lf 1695889)) (node (lf 101716705222821) (lf 125356540198966) (lf 101716705222821) (lf 101716705222821)) (lf 141300197744817) (lf 105785658223678075989245982)) (node (node (lf 87421443301523) (lf 3244363) (lf 87421443301523) (lf 87421443301523)) (node (lf 12819226791) (lf 15033221216) (lf 12819226791) (lf 12819226791)) (lf 118211393167559) (lf 132506789388457)) (node (node (lf 2214830101) (lf 15704563818) (lf 2214830101) (lf 2214830101)) (lf 66524279136281) (lf 1695823) (lf 61030076833871))) (node (node (node (lf 1351813) (lf 17249067231) (lf 1351813) (lf 1351813)) (node (lf 125905424130211) (lf 105563317338136) (lf 125905424130211) (lf 125905424130211)) (lf 35738356211743) (lf 119311307448473)) (node (node (lf 1712273) (lf 3162395) (lf 1712273) (lf 1712273)) (node (lf 129204361732267) (lf 136351925076026) (lf 129204361732267) (lf 129204361732267)) (lf 5033746499) (lf 9371954918370892693662)) (node (node (lf 252219172996694036) (lf 3195245) (lf 252219172996694036) (lf 252219172996694036)) (node (lf 132503030849705) (lf 139653681234026) (lf 132503030849705) (lf 132503030849705)) (lf 128107668906183) (lf 7449960523)) (node (node (lf 4228128799) (lf 12214919222) (lf 4228128799) (lf 4228128799)) (lf 106115288719513) (lf 14966972615) (lf 1144046262788374734))) (node (node (node (lf 110512261243017) (lf 17249018081) (lf 110512261243017) (lf 110512261243017)) (node (lf 30239724216359) (lf 109962437656616) (lf 30239724216359) (lf 30239724216359)) (lf 106115691372719) (lf 14899962058)) (node (node (lf 46731190542357) (lf 3309863) (lf 46731190542357) (lf 46731190542357)) (node (lf 4094042157) (lf 123158724870216) (lf 4094042157) (lf 4094042157)) (lf 97926090784102505085681668) (lf 141302345490593)) (node (node (lf 6789122479188201341064) (lf 1089543) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 103916265447573) (lf 12175328519692063694914) (lf 62129722662989)) (node (node (lf 14966841503) (lf 835591) (lf 14966841503) (lf 14966841503)) (lf 9150449853405299277976) (lf 123709085573321) (lf 132507057856721))) (node (node (node (lf 1286277) (lf 3260675) (lf 1286277) (lf 1286277)) (node (lf 819750800901554310) (lf 117659824472116) (lf 819750800901554310) (lf 819750800901554310)) (lf 9371810785588483047582) (lf 53332690034775)) (node (node (lf 6641530511650192507012) (lf 3277119) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 1433647) (lf 119861129461846) (lf 1433647) (lf 1433647)) (lf 8412670172896167501956) (lf 130307766132901)) (node (node (lf 120407194837147) (lf 12885991488) (lf 120407194837147) (lf 120407194837147)) (lf 12416639143) (lf 5167996997) (lf 16175177933)) (node (node (lf 106113677893785) (lf 12214255633) (lf 106113677893785) (lf 106113677893785)) (lf 35738222026805) (lf 119311307415701) (lf 1761463)))) (node (node (node (node (lf 1597575) (lf 17181802684) (lf 1597575) (lf 1597575)) (node (lf 55528088969251) (lf 15704342545) (lf 55528088969251) (lf 55528088969251)) (lf 12953559221) (lf 136903762043093)) (node (node (lf 1433759) (lf 3260687) (lf 1433759) (lf 1433759)) (node (lf 6789194545579406164104) (lf 136351656640566) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 141300197728433) (lf 123710025195679)) (node (node (lf 118208171548823) (lf 3244369) (lf 118208171548823) (lf 118208171548823)) (node (lf 1450033) (lf 139653010145376) (lf 1450033) (lf 1450033)) (lf 44535120453701) (lf 136905372803273)) (node (node (lf 6241361941) (lf 16644087928) (lf 6241361941) (lf 6241361941)) (lf 31339638497305) (lf 5302214727) (lf 69826438291535))) (node (node (node (lf 188423) (lf 141304358756543) (lf 188423) (lf 188423)) (node (lf 99517413531813) (lf 119856968712216) (lf 99517413531813) (lf 99517413531813)) (lf 34638576148527) (lf 136904298930329)) (node (node (lf 1812127763) (lf 3326235) (lf 1812127763) (lf 1812127763)) (node (lf 102816082649251) (lf 117660629778496) (lf 102816082649251) (lf 102816082649251)) (lf 13624729795) (lf 53332690051105)) (node (node (lf 88520954929301) (lf 3285391) (lf 88520954929301) (lf 88520954929301)) (lf 7084346957107568115856) (lf 128106595131529) (lf 130307900137643)) (node (node (lf 6375596055) (lf 12886007872) (lf 6375596055) (lf 6375596055)) (lf 136902151184565) (lf 53331750412365) (lf 62129856946257))) (node (node (node (lf 237585) (lf 17248821441) (lf 237585) (lf 237585)) (node (lf 56628003266595) (lf 123156577386536) (lf 56628003266595) (lf 56628003266595)) (lf 140200686117023) (lf 122060489179290)) (node (node (lf 83418980732527781374738436) (lf 3309867) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 7315365933) (lf 131954818023496) (lf 7315365933) (lf 7315365933)) (lf 125907571876035) (lf 1013431976446263456)) (node (node (lf 7969822190145161576584) (lf 1187973) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 103366442524820) (lf 120410282221763) (lf 132507057873125)) (node (node (lf 35736342749209) (lf 16107044871) (lf 35736342749209) (lf 35736342749209)) (lf 4228341803) (lf 132505178579145) (lf 141303419117745))) (node (node (node (lf 1679517) (lf 3350935) (lf 1679517) (lf 1679517)) (node (lf 26940786663433) (lf 12080431156) (lf 26940786663433) (lf 26940786663433)) (lf 35738356260897) (lf 53332690001999)) (node (node (lf 30238247673875) (lf 3195205) (lf 30238247673875) (lf 30238247673875)) (node (lf 7449485359) (lf 128657222615126) (lf 7449485359) (lf 7449485359)) (lf 47834058006599) (lf 129757943210148)) (node (node (lf 102815008776339) (lf 14228168788) (lf 102815008776339) (lf 102815008776339)) (lf 12282290327) (lf 7315529805) (lf 8855504637150434525356)) (node (node (lf 7084274890716363292816) (lf 12885426193) (lf 7084274890716363292816) (lf 7084274890716363292816)) (lf 33539064504349) (lf 14295793812) (lf 17249018073)))) (node (node (node (node (lf 873787397950718084) (lf 17181802684) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 29140078370853) (lf 16643981329) (lf 29140078370853) (lf 29140078370853)) (lf 12685058205) (lf 123709622509721)) (node (node (lf 1187857) (lf 3195157) (lf 1187857) (lf 1187857)) (node (lf 8560118009301034123400) (lf 116560715481146) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 9445602264933595545776) (lf 140202833862863)) (node (node (lf 7895918115861830975622) (lf 3244381) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 35737416605737) (lf 136354743648356) (lf 35737416605737) (lf 35737416605737)) (lf 43985364631620) (lf 1117024664621449416)) (node (node (lf 12684861595) (lf 1105937) (lf 12684861595) (lf 12684861595)) (lf 66524816023593) (lf 7449862223) (lf 110621361574202983892762670))) (node (node (node (lf 1237127) (lf 17249067257) (lf 1237127) (lf 1237127)) (node (lf 6641602578041397330052) (lf 128653061865496) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 69823216672799) (lf 9150562459341049888920)) (node (node (lf 10403111059) (lf 3178789) (lf 10403111059) (lf 10403111059)) (node (lf 837765199746654370) (lf 12885737536) (lf 837765199746654370) (lf 837765199746654370)) (lf 55530236715075) (lf 53332622934048)) (node (node (lf 119307817394327) (lf 3162491) (lf 119307817394327) (lf 119307817394327)) (lf 1482805) (lf 8560226109437932765320) (lf 129758144315562)) (node (node (lf 10805829783) (lf 14228185172) (lf 10805829783) (lf 10805829783)) (lf 106115288604825) (lf 53331750395977) (lf 62129789829200))) (node (node (node (lf 368645) (lf 141303419248833) (lf 368645) (lf 368645)) (node (lf 88859811084653856798556166) (lf 131952670539816) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 140200551866543) (lf 51133398294605)) (node (node (lf 117108257235091) (lf 3244337) (lf 117108257235091) (lf 117108257235091)) (node (lf 15906218155) (lf 119860995244116) (lf 15906218155) (lf 15906218155)) (lf 117111747322053) (lf 1153045214162190496)) (node (node (lf 32437539397651) (lf 11275378728) (lf 32437539397651) (lf 32437539397651)) (lf 1499191) (lf 129206509461699) (lf 15906726117)) (node (node (lf 53328528777241) (lf 17046683655) (lf 53328528777241) (lf 53328528777241)) (lf 103916399583387) (lf 8855378520966094717072) (lf 9445818464107209818288))) (node (node (node (lf 385041) (lf 3260681) (lf 385041) (lf 385041)) (node (lf 252227970163589128) (lf 139650057355316) (lf 252227970163589128) (lf 252227970163589128)) (lf 292768064666533920) (lf 69825498701855)) (node (node (lf 47832447000599) (lf 3162439) (lf 47832447000599) (lf 47832447000599)) (node (lf 7449600047) (lf 123159932829786) (lf 7449600047) (lf 7449600047)) (lf 56630151012419) (lf 61029808136231)) (node (node (lf 837756402579759250) (lf 14630821978) (lf 837756402579759250) (lf 837756402579759250)) (lf 31339772813353) (lf 3984911095072614334532) (lf 62129856929871)) (node (node (lf 8265006124671490523280) (lf 14227767313) (lf 8265006124671490523280) (lf 8265006124671490523280)) (lf 11658617006051033448476) (lf 6308945990) (lf 141303956185305))))))
set_option maxRecDepth 524288 in
private def p2161839 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x202c57f865110762c442088a0d1306103c03d84071576271c5d48805162e202c57f89c907ba05f441e87e51082193c58a8b0f1626155c3bd8b87003d271e41d8b1110162bfc5c98175100a2c5c5068983175a1034207807b176a101c40a8abb0fca1dbc3b98b15161e2c4c586877b170e090c4e34bb590762c44402882f162d2eb641d8b1110162bfc5c988d991b220725c9c83b1622201458b8983141a202c57f89c91726117c5d6883f108a2aec3528af1162a19b432a8bb5103a0fb4208840d081e29cc03d83950aae0d1c061860101ea0fac06082b7003d2ed62a3883b1622201458b88411626202c57f89c9141a2e4c22f874310260f9c1518bb396ea1cca5d6c3e5102a1044207807b0b0a19525d4c83b1622201458b883917512eae1298702975320ec5888805162e202c57f8a0d13922eac41a8ba90b5a194c1ee8818975720ec588880b15fe2eac2d6864e970f0fb420683df170e29ca5d5c83b1622201458b880b15fe28344c18bad1756104403d882d1763193c5d7c58510292eae41d8b1110162bfc50689c907c60f941868baa975b20ec588880b15fe28344e4840f07c60f941568bab82f602725d4c46108be02725c4c107020a2d521f0c3e10cad2dfe06185e890772dfc58b883b17522b825b2c2130df520ee5bf8b1716ca20ec39b82bb057a0ad450689c91306207440a8b8907be0f6c2038411003e01ec2aa8583013a17dc41780bb01be07fc0e84b7f90762d9415d82bd141a27244c1880716fe2bfc2b18561003e02740be8ba497532d9441d82bb057a0ad450689c913062ea41f68b8907be101c208840d003e2aec03d8a730aaa02743f28b15072a0d1c06180d10182043c51c4ba996ca20ec39b881c974f030c1a44ba587ca2e8e0e78650974305f43284b9f88960f925cec0ff06c92e6e26585e69733094c1b14b7d81fe18025adc7390b66193a41dcb6510762df415d82bd141a27244c1881d0e862d8c3af8171033a05b4586801f013a1b9425d84b90bee142c5ad8ae0972f20b440b483b96fa20ec32b8aff100e2c5c1f28831103120ee5be865515fe201c58b883b07c92e4e35586a901392df65be8b17141a260c5c68b92972b1de439c4b938e7220b440a4b8f819617a25c1c6fb0dea1c4c11f4b6b801608945b54b7d96ca0f7c403865515fd2d965b283e9139228345c18b17171e2df439d898317192e4622f83ea971f2e0c58b8b6508c20faa5c6c41116c52e2650689830ab21044207807a97072d94506898317060fa45bfc41116fd2e0e39f8b6308220fa25b2ca0d1392260c5c1819f16ca05ec5c28b7d162e2dfc5b1873e970b1cec3a082eb0b0a01ea5b2cb83033e28344c18b6316c92e0e5068983170a05c45c14b85941a260c5c2817517070f8c5c18b630e752e165c68b151306272457f8807162e2e2400f83e308462e0c22e844d0e762a3455d87430ebe0e245868363170a1b9a5c4cb8f07c62e0c5c48740971f2bfc4038b1708c20f8a5c6c983139228341f181c717061cec3a085851712007c5c681750ac201ec04e82e9061e08425c6caff100e2c5c5c5c83f10312e2650689c90ac6157c57f809d100e117c58b4b83838e28344e48983062602743d585ad162e1cfc4038aff02ea2d8a5b2caff100e2c5c39f8a0d1392260c1f6819f080e103c2068abb00f629cc2ac8555170605dc00f873b0ef22c3c5b28b87872a1c0c1a28b85848e084c1084b8395fe201c58b8a0d139202745c0c7ad0e752dfe5068983100e2bfc207855b00f52df63d687ab01392dee4a288ba96f3224c5bbc06716e721a444349c787be067c0bd817d138e28344e4898316e6007c5b38b110e8a103c03d85570dca12ec2c685b50f7e2dd63bd8b0e96e728344e4821116e62c4439d873f0b5a0c4404e4b73848e2c3c5b8c77b0e052dbe431800a96cf158c39f49c7833e28344c182eb00f616142c5856d02fa0f7c1f689c91416271c4c08407081a2aec539839516ce0d141a3801f043a089406184a90bee2b8406580d316db002c5b5c06710c62da64a0888496cf1d0c3738211130628340ba8b631622201458b817b13922364327840d0d5229cc04e822304c2295a5b2c7e5162923664028b1702ea05f40bd87430c8a28344e489831416236404e881908be21045898b650c9e19b43528af107c60a8c15682b700f6007c2b684a9161e1dec2ff87330f7e140c27d85490b8e242c4a0891296cb28344e4817b013a117c0ba89830b0a01ec5abc2df07c5236650689c91306282c2c78b650a8e15842d5855d0aa62c443288805101a2c5c552817d02ea007c03d820105620b1c20783e310322074211845d108220fc3a1877505d22a345898b15161a2d5c587877b06c61c0439986e50f7e096c15385730a2e23642e3887712352d9650689830caa193c35485b3162e20244028aa5162205d45b1881d07be1cf25b1c7670eca01ea5b0c56116bf1aa43274b5d88020f925adc4cb159d2d66285855d09712d5e1bd838306aa29ca5aac25904b62d4e005808910ce25144494b51912602225a7c80f15492d3625a873896970ec40ab4b4981d617d25a3c23b0df12cfe59f8b3a968b0e545414b3f967a2cfc11d8b4395062d061cf8a48967f2cf41c683890476293259ec37b06aa2cee59c8a83072a299259cc383071229a259bc02d017a06740bf808b00f5) (q (ReplayFast.packedGroup 6 0x286437287430e8a188450e4c9b8bd632660618358989302bc05687430e8a31221d5c51713d2088c4f682170442084c50c899d12a6027c0348957075627f431686330c72280450689e5099a131464a85e90cca019c442886510c6002c05880f1192f323c1ad4c95933a254c04f80c7019e2db2649c2531429188642688148757145c4f484cb140218c44f280470c5228343108a05044627b41098a19075632461aa8c8f881a318a1d5c3b7075632360f189f887570dec1d589f101fe04ca28bc51714291886310861713fa132c5004c8b8e8a1b92644c519026131de0ee80cd025d31c600588cb10cf25144334b7983c6120a5b4c1e1110f2de4044487380ce2da4464486985a60b342414517943231c450e87450ef609c4109899d12a602b4054809f0dca1c0c38087bf0f82091c10184ab0ae6145c2c882cd052e221c1bd89ed044e0ee41d388bf118223144f289f110ca21a44398c7710c621ec47d800b009a133c0638130912717143df488784e226744a980ad0152027c38187010f7e1f0412384ab0ae6145c2c8829706f6224c4348867110e23dc0058067099e0324643c347033217a2449c2f3133a027c44988cb11ba2404044825d064e1414642c42f1903041c1b24c71943231c44028c809907076c2178480990321045124c7198e231fe3a18814989b02b40558395070631344fc4c75819a0d1a639c0d10bd531c610980ad01521b9425d8c7113fa132c5008c73144231d41bd8297048e1c0c1bd8a19015a02ac3c68a250fda27c41c4838313f22edc4f64c759432084c25d8c7113fa02b40548c75052e091c38187070f1a13ec63f8a2498f7078c3614c759432084c25d8c7113fa132c5008c73097e31d43c68a2518f61c1c27d8c7f8fd6281263ec3ef08fd31ee3c68a250f1e1fb44f88c7d084631ec1df89e518ee0d9263ec6ff0f1a28943c78779133a254c04f883d0fd619b45028b890c0931ee046808b0846119c63d8c1113d931ee4f8899d12a6027c19f83c906ca18645c48a0498eb1c0438184fb0a3213e450286130c3228344f28c7518f31fbc4f84c7598ee04cc63a81e313da0ecc4fc4c77933a254c04f80f701f62d5263ac99d12a6027c1b28133026206bc0628b5498e702bc05680a90c2e1c6450287e1053613ec3bc8705848e1c12638c0af015a02a438d87e1053614fc3bc824709e21c12637c2470e0531b61ca8c6b87de0d12634c7430dcd319e4028a1898cb1d146214c63901a27d2630c88500cd317e1118bb498bb20145124c5b853627a262cc0ad01560dec1c18c57893a111c4f84c55889a128a629cc4313f92dbe4328b6e98a32854627c4fb0bfd313662389f0989703442f44c498fc62872623c4530949311606883469887132c372490b9282242a620c4b50b0613b23b8c8550ee12ffe2ec8bfe97ab106c5ea4c3f8b12161c37a4c3b987630f63b9881498772f6c40a4c39975e159261bc8150ee61dd461b4771902a1dc43b78c3780f6106c40c4c35872e011c09a4c3395fa185c5764c31877e07d40ab4c2f8c6a1b72616c41706ad30ae19a849e98530e0c5e44c2784c20a7260fcbd912e92f5e33786be930326544c08bd70fd21f944b28999101225a4608896106fa25b460ec40710312f5e4c0837b132a2fa44ac8953004221444b687e90fca25944cc837d101220144b08969131a10341ab80e7183926064ca8027004a26043f28999101225a45eb8c11881a20624c0c99510a225b442789810fd21f9c3f2896512f226244cc84310cf221344c8878310551f0e3a187c297d7074c0ab4be992a600846088995183e03fc4b28be907360e844b0896d0fda26645f58809100e20144b4897d131a10340ba8c1d96c620725f4cc1f01fe25945f48027004a3072612c0890882308e44b893711dd239e4a288e696f72dec48e4c19883e107460c4c2189f61c0260fcc11132a25e460f838f0fde259260fc979004e00943f58999183b2f444048805130a25a44c6875f069230244b04c1b84761c3c3ab86f698331dbc03d49259282249260bc40106a9226e4958877811221dc44d4c11982203fc3f48964982b12043dd86c2982717143614c118fce25e2607cbd11309303622384a0981717142934c09881a2072603c17d07d530163b5807a9807105c40c4c018cfa20aa5ffc76b0fc52fd63b78bf497fb1e0c3804bfb89f61c1a5fcc7830e052fde187809c97eb1dc403d4bf389c61be25f8c4df0be122be4a088ae97df0fb423f4bed839e11ba458c94511612fae5f58453088e2664404896897d72f9c4b4880917d31fb44cc4be7880e0f922a8c55109712f9619a84a497c710341f24be18d46158432b4bdf8d2219425eec4d90be12f6e3ba807a97b300a401285ea97af0d244b04bd5883201ea5e9c3b304760a625e8c029004e1ba25e7c4f90e01233649e88cc979b2f244b04bcb908a20525e4c027004a0d225e3c4e30a892f163af88169787140c2ff8bc18b3e1c025dfc895120724f44814bbd8d02140c2ff4bbb874a2eda5dcc4f10e012ede20b84a6976b132c3744bb38df21bdc2c5876d00f52eb615e8740975317ac3748b9381862e1e109835a938f158c15e801e91b3161416f807a907720ec588880b15fe2e1c46c883b1622201458b89c7170e20644208b1310162bfc32983e90a8e0a8c40e874317652e1e4e3883b1622) (ReplayFast.packedGroup 6 0x17d26bac80b163535ce17184209ae3203457b4d6f93ba02726b6c7e50fd62bea6b5c80d153d35a60cf86549acf20345544891928222426b2c80b15a9358e25a85669ac300b40d28bf49abf20345534c19930e306453a4d5d805a00c42fb4d5b8112042444b89371159311e422837b19ba311c4f84d59897634442ff4d578996147a6aac7510dcd354e62789fc9aa31c5c69a4d4f848e1c1a6a6c7431a970c943e34d11815e02a427884fb1a2134c63168d309a931f9c5024d478846342a6a2c78d1755350e1f28d41901227d268ac43b1a2a1094512884513f134fe1df849c9a7b2dfc0ac4d3b817e0f9269cc77b143134de3f58a249a6b02bc05489a1011e150c2a284d50a2534ce05780ad0ef21e343ef8759143133fe3f28a24910b02b4055888499b733fc66d89f09a631c445e3c0af01522f1a697c4fb1a5b171428f4d2b8a3a0a02694c66f189d349e3b480af015a213438587e2976f02b405583b7176d34961f783469a1f343c50c4d2386ca2e241b14cdd86f6313466e89ec912b22540444d2181fe347e27d860297770e841c7839b13f227c45dd89ec9a3b030c68dc0f5029d34663b48cb09a2f1fac3204d15815a02ac2118425094a27e2689c66f0c01344629e89fc9a1f0364686c7450dcd342e07a83649a13084c3734d078e861bda682c0f50c01340e12983669a03108c1f6849c99ff02ac054837b07060e3c4f689e50c3203ac0ac4c47815a02ac4228c4699fb1dec3804cfb8e86205a67cc4f1198133de0618cf299eb0f1c07583cc99e712ec2fa4cf184461b9a677c7e7144133b63d9873899d71d0c3724bbf977e0222674c0d10691339e38e8bab13d133962e286bc99c7088c1a24ce182320ebc0ab4cdb815602a41bd839b19b5337e3c18a1499bb02b4055837b07122edc4fc4cdb93ca336608c8156977702b40558bba99af063c35f4cd584b21c0a669c9e516fa33463f689f0999f088c3744ccd83c61afa665c0af015a1e843ac87de99930c943e04cc787da0d12662c5c5198719bc35e4cc18ef21c0265fc4f10a7d317650c80d90dce1d0c3a28a1d194a317265ec3ed103932ee3bd8a14997307643614cb798ba2862658c841102d32964208814993b1e343804c8f8996302a5d4c5c50f8d2216211843b0946101c4fa48658f1a1c0a431c3a5094d145e3bc870281b3286428b89e9191e03623a5c36304e611f206cc51713d22ea411189ed042603644f283ab81d60d6a06cc51713d2088c4f6821306b6036428b89e9193a0dec5d4822313da085c1108a19133a254c04f80c3194a03fc07c89f1074a27e41d5813503c60774506862713fa21c4005886310ca2214033874b193f13243724871897e13cc29143ab8a2e27a411189ed193a03641d58a211752030c65280ff13e20e944fc8221008e04ac4fe8627141a327c50c8953013e32c435f86c3033215d4033888b10e223a440683fe996319e4657c7ed144932961bd8131025e011c13a89fd0c4e28340f189f9074a0d9c4f84c9d8a2e27a411189ed042632741aa4c9b86ce09d40984c9781fe32b2648c85310293126075835897530eac51080d90a2e27a411189ed042628640348957140232a46488a0d1752326c1ac83550996030c1f689fd0bd218d44f280f1074602c420b8c9713f12ea650c851713d2088410b822313da28046548213133a254c04f808f00da01a44ab8c4913ca329464e835b175203c4262801b016202f4005856710c6219444280670cc219545044ca59952179c2f484c51929327650c851713d2323e1118c8f13d9325e10b8221133a254c04f84c50bca002c4318865110a019c0ee8c9c992317ec10986b30c7a3244624c149192d036628b89e9044627b450c8a0501b232bc3a18c8f10390366109851713d2088c11082170756281465280d9140227b450c806912ae3124061834f01e202c46588a0d0c3627f462187430e8a287440fc853103d32c6654899d12a6027c65584c50016218c432888500ce19942f44cab90da1b92624c3ab0a2e27a410982230442085c5028ca501b228046248cab1419312650c86e10c3627f46218745143a214c3928c48995728641d58a210a2e27a410982230442085c5028ca501b2280465489e506f627b44ce8953013e0d6c1f68417195610344fc83cd018e033c4fa81e306be019c23f8483110a10a413c88650266229c08640d993ca28144f489ed0bc6185430989fd141a03641e68613141a18544fe80471432105c1ad85ef1962322c3728a1d0e86215440f4cb1899212fc6584cb5897617da436c74310390366023837b13da26744a9809f06be0e944fc81e3026a04cc06180b306b60fb423f8483036a0c6408688a711562194436889d112a036404481970b721b12659c2530e0d32c61bd899d12a6027c2fb80c3026a32c40ef8b6c99630dec09a813103c603dc4fc83a513e132be311861913fa310c5004ca58a2e27a41d58a21044627b41098ca513ca188c30c89fd1402132c65780c30bd532be05580a9029e0d7407a8119082e10344f889f913ea0e34656c42506c9329628b89e90756288411189ed042632943098a0d06aa3264655c3ed082e327c4fc4ca5844627b41098a0106aa0fb420b89f919323292654c74b194f13343724ca5993e283430d8ca393fa328626585ea993f0e8c0f18c9d890609e409a43ab8756))) (q (q (ReplayFast.packedGroup 6 0x219c0054db39b9e128a6d8c47313fe25d46f686e70dca08943e087bf064e15cc47184cf11f724a447d4cfb8ef220f43f5866d15ba2b9407f83670dfe18124e3c13d150e237c1df8a33138e03fc67d88df06f604f454383b314da0efc51989c701fe0d941b3849507a227fc4ba89bd10962b846d983e515ca056c38085010a0603fc300867b16aa031405c49c791be125456e87eb07ca0f8c576880715be05f440289c715ce0aec6d84db78b7a1f126d9c47313fe26f4410884915d237745724b73864e019c5b988dc91f324f447c4da785ea0bcc1b14d3b85760f8a46fc13d150e28044bb8da70e2a370c5368db714660e046d9833111be0fb4202834500f6084c27086f891bf04f454388df1b6e28cc07f8da71b8629b41c08ddf0e2a36cc1988dd715d60d9c123832d140225dc25083e507c6074c0cd8d3b00f60a74270822f0dea1d841604dd79402375a6d9c13d150e369c6e18a6d1b6e28cc1c088df0e2a377c5008977093e12941f684050806074c03d84e11b6634ec57588030c661bd437c8d9503f21d8411783eb012e0b026dbc13d150e369c6e18a6d0e2a377c5008977009e37ac57583831b6e0cb41988df300f6138437a86f90ec2084c11782c1068a37d61f683e29be710140f784a09be30fb46f7c0c3068d36de24f8dc70541369e6ef88df027a2a1c6db8a3301fe37c4575838f1b4e0cd45748ded062e17ec23983d10f821fc46f78ae491ef251447b4da7827a2a1c24f84a507da10040e98da714d937c66db8ddf14021c746ebc8030c66101c6e784a09b6f2b8c6ef813d009e375c19a832d15d237b46f88ae5137e28044bb8db70ef21dec5738da30dce0af4109826f053937c646f85fb1bbe37ac6eb833515d237b418b8aeb027a2a1c23983d105222b943f88c1714da0e0c3e08def904227fc4de8779107a19b430085ff020e1bfc6ea83629bdb1d0c6f44dd79bbe37ac575804f027a2a1c46f847307a227fc4de849f07da10046eb8a6c9bd71c7431c88029bd3101c40d4da7868a0d9c69d82131b4d379e3a28ae69baf0e0c1a2821305420a5c38d824715ca2ba41b38bf906c6041c6eb4d079a0e1f026f2c0bd033a03ca6f1c20d04853786027814e9bbf04f446f88510bf621143f84ddd9baa1bfc0dc86049bb7083c1f14cfb99f62bb26e0c04f0c72055a6d9cdc5054134ee022804f146603fc1c7813299f7215c6d58ae091bf2b9456e8d3b11be33ec6d98317066a125c57487eb15da1e0c6e64db38e2a370c536813d150e1f9c57583831b6637026ecc80515cd375e3818dd58f0a1e1c6e9c0891846110a6d9c623009e05540ab80c309360d2410982a091bf2b7446f8cfb8fd62bb467d8ae9066a36ca67dc783080e127c18b8cfb0f81373e6ca83e491bf237c56e87eb15da373c6dd4dd18ab6193a6e7c7831b820c5c24b8dcd90da1f026e0ca01080e215c6e04dcb880e21b26d8c9bf140236c4403809d0d4e2b7a6e4c2bd07c537061f28d950939237e5718d3b15ba188c027815703d23704311804f02ae04f44df849b0932237c38d829f0542082c137830907c5237e311804f02ae126c09e8a8708e627fc4ba8ae90fd62bb43c1851504e236dc3a7875117f22ff4123825b09e20a5c10986e9097612ac267853d11f216d449e87c511be0c9a6e3c3ed1b8b084c1a24dc38476305a6e0c04f0c4626fc5008977080e127c250832d066207bc04e807b0a1e173429e858b103534ee6df8add1b822bb4203813d1a76201c56f89bf023a1a9c0e289c707cd370656e81131b7e2bb4306840707c6271e4df8977100a201c5738adf138e193a6dfc7eb15b936e64058ae69b6f1b9c3e08703042636be18b8da7848e0a5a6d2c4f11b6d36560de819b03f12ffe6378378827b0eb409e8379048e1fbc56e8ae517fe2fec5644bff95ca0eb409e8379048e1fb457687ef15ba28044bb8bf90e062ba43bc878d066a1c6c6d68ae715c2368c33c82b51b4a074c36185b50fc21f7424c875b07ca066c03d413d86ee0eb450089771b7236546d38ae9066a1c3c252849f053e06fc0d18403027a01ec5ff81f89b2b36e41bb80f5075a1fa43f68aed0fde2b7457289bf140225dc6d38ae9066a129424f81bf03461004201807b1b5e2b246ca866d0cf22b842ec81f50c7e1b526d7c71b053e0a6402782430032047a6d3cae50fda2bb43f78add0f0636bc6d38dbd98422b226d7cdaf038a2f9a6d7c9bf023e02fc5f34da79b720eb43f68aed0fde2b7457289770222013c6d3867915c207d431a84a11b5e05626dccdb91b7721545744db98fda2bb45728783075a1fbc56e8da70cf2215c5704db78b6a14f26dac7c104260c5c14b4db3880e127a6d8c6a3100e2b7a6d7c401080a03ca6d6c85f0bb61f826d5c6790c0136a627086f49b4f1c0c300824701ea0de26d2c8550949368e1f583e3033e2e126d0c089112221e2602c7430f8d1db63b68c049b3f0c9c044889111b5367646d88ff928223fa6cdc78315c9366603b80750eed365e40c846b8ca2193c175819f175e01ea234c46b012e11a26cac4fb0c09364e33b86c31b2316442ff4d8f80ee01e42104d8d839e11b26c5c35906aa06940784d898b1217726c3c42506c53616549880b1515360e4078b049b03203c5534d7f845e1bda6beca791af720345334bf780822fda6bcc32f0f521f826bbc02d0062) (ReplayFast.packedGroup 6 0x19bc5854e458b4a16bc2a14da3857a368a721c5c30b7a221a720c0ed082a0d5a71fc0ff0c0938f671e8a49074628aa71ec38f071a289a3b6c76d00f638ee27286fa9c730c3418882108ebb0af43ae873a9c6f1d7439c4e35813616ac3a089cd057d38ce2d785ab097138c62d785129c5f10ac21d8a829c5b07240bf4e2b8dca2c82714cc5d1421389e5318b2919662a62712c0970f65388e2d987b31c43025c3574e1f805e00b41ac4e1d812a02443574e158f921f3439c4de389be14f25f3c1cd02452dd65ba8b1080ab02a402a49e1946e03fc54549dd80ee05fa4e2c20d138927661ac835705ce09024eac39119c52746212838508f9273639c82df0e8127260f1839d0905271616d823e938710941c28b98936f0884373401f9326007a4d9c97b136d26be4bb89b2935725bc4d749a792ce26aa4d1c983134d26864cb89a2933f266c4d0497f931e267a4a6c9731299252e4b1894a9293256c4a449479316251a4a2c9871289250e4af8942928325ac4a0493d92fe24f24dfc44717cd02764ab809c926f255c49b492992aa24a201ec02b007900ce4a7803291e7008447949bb805e378a4a8c3011c290156015805480a300ac02840538056014a025c0a1009501260508048809b0284026404b806a012a024c0350091013601a804c813b254404e4017802e027200ac0150139004e009809c803f276400f49b79386007a4d9c9bf003d26be4db801e935726bc00f49a79392007a4d1c9dd003d26864f0801e933f275400f494d9376007a4a5c9ab003d25264d1801e928f274400f4945939a007a4a1c9a7003d25064d9801e927b271400f49379342007a494c99f003d024e049801e8123024400f40438086007a020c041003d00f601e801e806700cc00f48f3929a007a04ac095003d00fe01f801e80cf23cc033400b91e6002a472c8f311c9231e47988c6910723cc44148a591e6229245bc8f3116d02264948088920f24a4483488192522202445c937111521d649b887490df24dc4374919926e2462482c9371209238649b88e090ff24dc43f486b927a21aa461c93d118522ae49e88aa914324f4450487d927a21f249fc945127d24be4a2892e923b251448e490d928a2432469c94511a523064a288c0913f251444f489992822262468c94111a123264a088c8914f25044534811928e204249fc9431021226649f8810912f252c408488f92922042044c8990111222e44b808880cf223c03348899112019a43ac88b00cd002e43a800a90df21bc005486b90d6002a6eac7831ba92e2601b8b8896ab00e45aa4c198ed230626a8c62d1aa131de1c98c769c371dec6104deb878a37aa6e0c3c51b8131361bd8c4c821700dc0854329814a0ca20f2c0a303c9079e05181e681af009406b4327814a0c9a113c027044d08a60138228821b00dc0864109806e042212fc03904bd097601c825c8a0b00ec282450980761422283c03b0a0d134601484d0899f00a426745c7814e171a025c0230095012601180488b97029c2e545c9814e1722026c0230099035601280d49bc70b6c6f14e1990a237a270ac0ad1c29370e1d98dc2976f21445db4d89815e3622665c8411995144e02185128a23010c28844eb806213aa02ac03d00a9177605785dc8bc302bc2f045df815e177a077c02d01dd03c601680f081e700b40794339815a0ce219bc0ad066d0cf6056833c83ef02ac0fb41fd815607f2028c03d00a107fe05581fe80a700f402941f9815607e208ec03f0239047e01f811e824300fc090426d808209b2091c03f0245139e01884e6867702b419d4245805e09120fdc0ab03f509ae020826a84df01041374269808209a2276c03109d913a601884e889df00c42774243805e090a120c02f048108fe017823e9b2b02ac6ca4de5805a37926b1c5831ac531060188c409c2f08b411b82c09c2b0b6419d4e1383c60e4c23f4e1190aa3072706c04f02ad216e2b0864e827b04f4226885b088e2bb44df8a010892112c04e8e0d0fe1383e2e6853c9c1b20144038ae715be38262b086a30c9d216e704885b183938267048ae11c17217460e4e0995d204f42268aed08462b943c187e715ba381e33c882a9c0b1d6440b4e038ac21ce2700cd09182d37fe3af881c9bfb013c2a14dfb87022e726fcc66d0dad37de02781589be71cdc32a4ded833612826efc7610e72160c37a4ddd83920f9209ec13d18391d763ad875d00f5375e3a187c09ba72d8c40b4dcf856a0f8a448c891011136ee16f82c09b6716d43614db18eb6341e2ad873899f71bfc1b1413d827a36ea61dc2ff05fa0d8a09ec13d15922114576840710ae2b842e28d9b10da1efa446c067125222324e3c4bb0a3d237e4288c1c851f0d84097413d95ca237c1df89c7027a2ba419a871b140225dc2038dd31b6504f66e7827108e604f4543851511be0dec1df8a33076629b44e38cfb15da28042038db115c61c5414784a3187636ca147c317051e341a61dca0112ee07cc61d4db197fa2fe46f6825b0dca12ac6d84dd38bb61f8c2038bf503e6128a6e7c27108e604f4543851511be0dec1df8a33076629b44e38cfb15da2b943bc878d0f062b9c57483350e361d643ed4cfb87a227fc4ba89bd104233ec6df80ff06ce0d9417d8ae519aa1c0428185011b9e06bc6e94c23984602226e7c133025e0134062887b10cf)) (q (ReplayFast.packedGroup 6 0x1bec37b87c90e1a2d342734153962e298c59a8aed1ce63c847518399144a266c1e8886116662fac0a986591f0e2c2c409841917aa2034597855b0e7e1ce43278655061a07243518015057d054e2398a45144626646728e550d7e1af456d81d30b86188c43a88bd03ca06bc1b28a99075e04645bf815297d721845998b1714c62cd45768e73148a0e64512899b15fa180407a880d165e1d7c6ff83ed17aa12541a28beb04262b6c27086fa9ce73e247b4474b9012298c59a83991d723cdc42a8ac707de338c5908c6d1e7a39cc3f78a99084a1d2a739c66d10aa2b1c1f78399068e030c63682130ed2289458b899b1c8e193c32885f7103a160c0cf807b05ba3e1442a8ac7144a266c5c287c91ce53cf64048b1714c62cd475c8f3710aa2b1c79e8a4507320fbc7c586191dfd3e2e1f78399148a178c4ef8999162e2bf46368347042a030c78685f30c5e2b6c7a880d7113a2dbc7bec4f30bfd3d460f081970d7d3cf61cc83ef1446277c4cc8ccd03c631b41a386c308fe27240628575084a109c21482791ea204cc4548b511b26043279bc80914c62cd479e8f3716413cf64048b3514c62ccc75c88611e7a3df45224f3d90122cd45998809162e298c1cc8f3d0bee030c1a38f8987da3e1e6ff8f85901a2cba7c1c4e31ef13df61cc8a2513363e0c40e87730eea01ec07485f30c323df457e4f8387da2f547c0c34709ca3dfe06185f69efb28944cd8dff103a2cbc3b9877500f603a42f9862f1ef72b6c70d8b289e6f0e64111834901863cda7bcc6150be13dde059810a9e7b12ec2718f3d15b53cde65a8f369eeb3acc25d87270de92e9e1098ba69ee718642f94f718c5e17d27b7cf2d03cd3db606181549ed7160c32a4f69872e31127b3c7ef14053d9605287c49ec7029c7214f618fd22a427afce651e5e1b0a74fc9891d3d3d760aa8157034207ea7adc24717f13d662e28f578f061efa7aac9010a093d4e2e287c49ea30e5c1fb83f516ed39e61f78e789e9f0fb41a34f4d8b52159a798cf310c9d3d2e3ab86f49e93228406b4f478df6271439f4f45938a1bda7a1c6651e83034c2f44beb8a2a171402a863b17d61b0a79fc5c30d793cf62e28eb29cab1afc35e81ad03ca170c72a4f3b8b8a33940c986c29e7317043a387be9e6f0e646718ead1e6b0fb44364f33808e148a798c1c90ca93cbe0f28f2d911622f2795c6c30aea1afa794c5790d79399e0ce80bd01dd26e601d80351cce26e2793ca8310aa2a52792cea516a13c8e25b85a90a2131d63af86fa87ef0fdc63a4f2187323af274dce431d353c7e3178f029e3b078c23f4f1b898e149a78cc9ed0026005c00a894a9e2f3a643814f158b7213dc2924f13837219dc5a84f11802a250a787c015134130a661489649cd739ac06b4f0d81661802785c5b90d853c2645e81e49e0f00940118be902613c1629389fa9e07138c2f84f01842a2db226ec4dd0be13bfe6f785f29dfb16742ff4eeb91223bac5a84eb99d723bee4048a7e9d53205440c8ea908d53be626688869def29e43be8a7a9deb033c09a4ef387da2062778ca7b0f0629da777c89116a23a942f485e7099a131463080c910cd3bb64488b511d4a17a406780c71dd7318426088669dd3202458b4ee7836e0d92772cea518953b8e4488b51112a21ac6308ea509813b8610782be9dbf034c0658c6111122dbc76ec87d049a3b6e025827c9db30fbc7094ed7958e109454c4ed5814202941404ed385ee0bf413d4ed191222d446308ea5099a17b2767c891112a2d446308ea509822e3c43544c18982179a766c365187639640854ecb819617aa764c4cb0dd53b1e5618783157d3b163e087bf0636390a761c2b30e753b061f78ebf83b611fa75ec3f71d77034c1a34eb9901220345318b2f1032205473483ed0ebe0e446718b209d6f005c00980409d6b1d8c37d4eb3808e149a758c74f0b861efa757c75f18cd3ab611186ea9d53106c5ea8baf0b16195475485f69b2f019c491866a88d7206423588149ad3206440a82eb1aba365c6b4875f0ee601ec0cf81a50caa17dc755c5ab1ac535a640c881505d635746cb8d69034a01ec5d786551d5302f47164d6985d635742f985f70c5a162c274807b096a35a2753c75f178a371c37d4ea58cca198c5bb4ea387320fd2747c6631d1d3a863a9806712653a7e50989cf110d3a761118cf78dd233dc1a44e9b83ca1b1274cc251049a2d4a74bc89111e93a5630c85f09d27084c6364e918cb63a3e2df86bc9d1b084c37e4e8b864a11f21fac3f51d13087c1a24e8791fe23d2742c32513913a0e19287c49d032cac2e28ad49cff242c6304e7d89a2035445288fc9cf71d7c40a4e79864a0e4423e4e7788760d9273ac75f0de939ce37b86f90e861da42718b3315b639c61928ba89cdf1d245bb4e6d96361e3458c4e6b91422222734c99b144a2cbc72d8ac69ccf17142924e65814e028c3614a099412005c00980151279398e268818b801623f205bc1ad016e062c0b24e618e9a26da72fc8091cbb203c5854e5b902a206420d8b629cb322ac44a4e5783ca395643a88bc9ca7198c26685e69ca329c43378a6e9c9f19642f44e4d9c9a0e7c1ca8a469c9b29341cc8a689c97392c1c6839914c9392e5238383149127561f789d49c9320244038aa29c8f391c7248aff0d062bc2724c6730cf22bba723cb1715fa) (ReplayFast.packedGroup 6 0x3c1375087801e40bc2038967005600bc14b824706c6108c1f1830904dd420681784070056003c017833518560a5c224826e985721546154e09877e40bc2038967070601c4037802b001e003401780f506ca0d9c211824707ca0f8c14b81c50602048c0c082c11c120272838d02f080e00b4015800d10ae07d47e184a1029e187c2258122a0d70a5c81e4f9f8022003c00689af0c523e7a7e1c02d00563f0a817c44320652f9e25685488887259c22190710fca265a477c9030a0d110e007800d002240bc3f5897b0cda259c2218b7d1291110e007800d002241cc4a58967205e19b441090870fd6251c718897b17ce4224840809d05de11cc4aa894f006200ac008800f004201cc00686010bfe313c083810506c2140c4a68ffd111602248358cd511de24e4221880d07ae1e7410487b5042a08742f0895f130e1c5429f5081801e00340089073129621143368955129e00b40158021035207a40a786010bfe0efc082894310320fb4203834512d608548405089908a0044007800d0d5224f440c84072049421e3368955129e00440078021001a1fac4a3897b06c60d9412d8259020e04147fe85fea05f40bc4b3802d00560044007800d005e211441e842308aa115c3f287eb134225ec0919071128e09bc1b1836504a603fc4af895b077e0a5c246814ea10b140c3805083820e180283fc7eb136540be817882d20fd420621b8ffca0ff003c008800d0132205440c840712d61cd4810907d8d56193a39ac01100e61cd42b3507b82f6194283cc04d026140be83c830d0f5a40ba83cc071001e02743d582c1205f263c8179077889a41d620383e2a0e700b4017841706b541c61bd83831c3e258a760c4291d8140d607a8119206941be1cd8c4498031e24600506d8f121a1c415506b805a00ac0fa863502a141a6240819108f9419e18e8c3b0f8941962b985750bcd418e82f847f20c3064c0c785e8a0bf06640ca85e8a0bb096c4c5505b9e6a11f282cc7c508f21b1282bc31d18761f0282ac8571031414e132844f06f140f681e8942a0a30894827c3f90689413612c898aa0970aec39d50499aba26ba823c43106c541162f28348a0870d2437185eca08320144c7503f86c640f6129898aa06f00ac0179036a077073c0e483e6a07303d40e9814ea06f0cd415050358c0225ea819d015133540c6038802b005e0a741508303067540be406896aa05b1fb44cd502b864a09ea814c25304f5409e27d8cb293a30c944e85025901e25aa811c80712794086407893ca03f078c362501d971e089410e901b81a640662669017898a2db280ac80912d5404e2d58654a023070c0fd500f8c2617ca3b1c2250dcd1d863b1876100f540361de900b81d60d5a801c3ed06b53ff6280850316a53fb620e841f00f53fa63fc8a2513363fa425d8ffd148a0f147f68b211cf62cbc40a8bdb103220342088ab09ffb3fa43fc84bb1ffa28944cd90051cbe400c558500990162cba803c58b102940166b490039032400640a840f0822162c03d4fff8cb2312a7fecc7315d93fee07f8d029ff312cc2894ff78bb61b7a7fac6771c7d3fb66678a629fd31fec3fc837b1fd2298c7f68cc7998e20627f9ccc7102d3fa63fc87fd06f60f147f44fed8426088c7f64fe9948a3fa47f8cef3068d3fbe16f83e89fdb1be45904feb87ca0b741f54fe9818603442fa8aec85f306f436b420785f2081c1534fe787ca0fa41858dba9fcb08ec37b4fe39f7a1b927f0c3651f9e10bc4484fdf838607da7eec45d07c52d3e41d8b4e9fb708ec3b1876106aa0d640d2807a9fb320ec5524fd7941a005400989a296d708745b54fd580762ddc7e84fd3876a305a08ec1c502393f462cd81b916a13f3e1b282fb06cd3f3627986029f9703141a34fc98e2a013c2a04fc78dde1bc42c64fc5802a005c01f4fc383ea05627e0c4f70bfd3efe1cc8ce29f7b12ec2f84f05814e02847824fbb817603ba7dcc69108d53ede42988189f6b081416582a89f67032c435457f8b8215fa7c3c0cb1f0d3ec61c98c449f5f0bac210489b91361a2a7d6c2231a193eae48985c69ecb029c7b24fa9815602bc36d4bdb8ee62f6a7d3ced50446283a7d2c4c70a3d3e8e3af8fa1805e00c437d4f9f805a00c42fc89769f3b02ac05786de9f3707d430f8ce09f3300ec01b86029f2f1a4436c4f958b8e019c48d4f93899a1d3c7564f918cbe179a7c7c39907222b127c6c6271e053e2e27186f49f13054c77d4f87821218027b4c39d03c612027a2c7510f813cf612687029e6f3d1439d4f218be23ae625a858309d10f5673385f682a7202475c83d502a53a6e27d851e97d71d3c3a8874b90fa22221eaca6310a22b1c1f7884d16660c9453189d104931fa454c41539012298c51189df13322c5c75c8b3507321d2c5768ea31e42054c590822319c627541a483d5158e03440658bb50dce1ba442a857b098a1794599888910ea21f443588bd0096082414082490f7a3a6c0f2c6bd03621b120a9c809166a1d2c75c81e510121d2c0a98b17166a2bb475c8beb10c13b163f78a989ce7170c2bd87be97d7298c599866d0dc23c847518a251446277c4cc899b101a397c597875f1bfe0fb45ea856d0ab6223439f87390ca624c4151877902b61d541ec81b91d89054e4048b351d72054c0f2c855158e31b4109876907a2203440e8b2f1b1e)))) (q (q (q (ReplayFast.packedGroup 6 0x17ec015802f1046417482d81db08fe120436183ed062e171440c881d05361f344c9505d8f2e262a82dc44312de259c1be8c3b086201cc4c18f9f12aa253c0108ecd16a2032c75283f9068d41061fc8ea4a07f0aec1f550238c1614f280bc74b0091241630c8d768a431fcc2fd807313063e7c4ad8967088625bc1be833f12aa00b4015802106ca0d8c24080f503b605440a78623078e25cc1388509000a032c5c785eb0692198c2658889118608a2284c955129e008408588a9115a3a945bb887f120a16fc74784c709820124433852104b2166c2844f1b8b361c02780c5fb00e6260c7cf895b12ce110c4b7837d12aa00b4015802106ca03d40a8861912ee0d141a3847f08fa06fc16680b303b63a94454810a837f01cc4c1844312de259c1be847f03b611f42fd8f9f12b60cfc016802b01ea05440a786250c4618641e3897312ee09c45c7810b11520d141b188c1059a080c5cd822880e70034008800f00e626cc0df899b1e021a448114f01888625bc4b381bf133610c47cf895b001a004400780731366187c1be8f0110a6007c1b280f50022003c006861109e22ff44a34f01888625bc4b381bf133610c47cf895b001a004400780731366187c1be802d0056251c402836512fe03d40a8861103a613c423f83ed102e1d645fe801e9d770c2439d4cc7862611ba0dfc00d0022003c83f807380e606fc84b4b9185762e420dfc073088625bc4b384310022003c0068f9f12b617ec31b81bf078a250c1be903e990b0b041f4407392ce110c4b7837d043e01cc279c42d20ba0d8a10fc37d190901ce221896f12ce0df483589771f3e256c039863518fa25cc19f8955129e00b401584f310f62d4427b85ff0c06164c07a81050a3e149426384bd009209c41e3814f0da6331c4aa894f0042087c78044f3888625bc4b3837d20d625dc7cf895b00e618d478d899b18fa25cc4aa894f004213cc43c887d112213dc2ff86030b26041428f84c7097a222443383f904320d1263ec3fb1d7513ce27983ed212913ce1a38345019625544a7802109e6219c10a8219009231f2279c955004212f427985e70a3e148c2ba909100913cb64a7802106c2080c80b4f1b9f3e256c039863512e641ac4bb89670d66110c4b7837d12aa253c218836520c6041c78d8fc11de611fc23e81e71b4e3cb27e0c6871f813c6e19f844312ce25bc1be843120d625dc008800f001a0d9407a802d1f3e256c01580730da6053c1e38271020e18d44b986b310a6007c8368f1b063a416c82b4f1ba0c625544a7802116a2224443c88b90092079c23f83f918fb2ddc8328f1a8e6b074c0a84073867e110c7cf895b0bf606fc1e3827120d625dc4b385fb1f3e256c221896f06fa25544a7802d00560084006807302a203d409190931f9e0d9c300860303520fb42cd8347068a22540658203119a3ff412f4073888625bc4b38011001e00340e9809d00e6250204ec37d084a31f2039cf9f12b607ac0e98967088625bc1be807100de003c006807307da11fc21184311336210c39a818107d6410441e830d013a1eac1605041806200ac008800f001a19b436685ff09e214f44b984fb128d1cd64218695102a193c36a883d0b4e1cd2039cf9f12b607ac0e9906b12ee259c221896f06fa01bc006909b08fe0d94831848107f2041c6d39095133601cc1f283e303022064367864f103a1cdc82040739336426c2218955129e01bc008800f004201cc006846f01360c2c1f481811032214c367864f103a007c2b3874320da37fc5a88987194e2dda84dc44312de259c218899b212b210c40c509392ce17ec221896f06fa0044007800d01ea048c0e2836503961094839c3e5128141ae7cf895b0c5635da0dfc02d005600340aa8159037e048a80bcfcd10cd3e7e0068011001e110c4b7896706fa3e7c4c1906b20e60fec1fc83ed12aa253c016802110322074421899b08620d941b180ff01ee26cc807897701a20d2410190930bd615e480b507392aa253c0168011001e00840068c45135e35dc807862712f625cc07f8fcb068a0d947e783670c063f345be820310ce3f42835cd5d189625da7cfc011001e00347cf8967067e110c09283c912de0df4015802f03c641cc1b18481048e0c5c8355073801a003c0088967088625bc218899b1aba25dc84a907e9f3f0044007800d20e63e7c4c18011001e003484a9048a13319bc5be50978fca266a84ac96701fe110c4b781e306fa0344097502f87f23f527cfc967088625bc1be8f9f01a20d1c1f6884f1031110e817844311be265a839c7e713653e8633c8b7c8887110c704d07312c5110e4b38443133640bc7048fa0a123087c5bb47938f2622427d0c011001e00344a19091130e3e84849c9870ebe4102848c3d104460e0c6788349068a0654239895500420b5c1fe88eb111a15ec374508f887e03ec1b25089806200bc38786fc9c13259c8178011001e00347048949001a003c00883d108e641241c19088a11b1b1409a85c5009942260688c4506920b4c843c0d112aa008462585eb033215e4840c3fd20e321d44744e098022003c00683bf2102007c221899b20e2260c817840712ce0e0c3f9895500e200b40158021005e38240a7815503d2421c246832d09360f8c160809d178a163c844829d128e1c7c3c18bf90e02188c4bd86790a02422e5c48600a113) (ReplayFast.packedGroup 6 0x13242bb852704ee257c1ac83b9129204ac1b249058022003c0068f9f0ffa110c4b787351d1211fc23e8b9b037e26ba3fec9670e6a3a241b141bf92aa008478a8b7711ba00b4017807312c60d6479287fd037e110c4b782f3065209c41e6862b120a076c4c14f15837e110c4b781e103ba260c315895a920b00b4017807312c60d6479287fd088625544a7802118c22ddc44888bb11ba0ca41388277079a049448281e71e2a25ea7cfc07312c600b401790029e5b1b142c985c89e4b262c0df87350022003c006844312de3c944c1896700e6258c7448365005a00bc1ac835b07da11f4192895f0772252407f89b30c2625dc23f81270c3625cc07b81dd06460d8c12c8955129e00842f485eb0af212f45b64f25888625bc74489670e6a01cc4b1802d005600bc79283ed08fa11fc18b832503a6078c4af895b0772053c14b80f5048e0da2792c07312c600b4017835a9d13003400780111d113c063de84828ffb06fc0398963005a00bc3fe8358837f0044007800d037e3a264b3844312de10944a0807312c635de016802f1a1710341ad41bf837e1cd6039896306f6387a284c955129e008438387030b3a2d445bb824b899a1b940e0c57d0bcd06fe4b38363038206fc4cb41c18fe6259c1b28363048e03d40398963088625bc016802b0022003c006802f06b20d6c1f6847f08fa074c18b815112920f3407f81e3053626cc4c1840d12d60044007800d204200c401786911f2e184436b8853102614b437d871e837f01cc4b18967005a0044007800d005e0d641dd903c80e706fc4bd8073130607044cd8679088625bc4b3843106fa0044007800d128e20ac1b186ff0bfd07063f2824b001a004400781c109e735dc4d741c18a12110c4b780731306259c0df897b06fa092c0e084f312aa253c0108c7d0e6a0d9c300860320823c4c6858f250196179c79684c7205e0d1239ac1bf12f60034008800f0a122504221896f00e6260c4b3837d0496070421184f3043e3e7c4ad8955129e01bc016802b004203d41b0815120b6074c0fd81bd1b261afc1f28b5107da3c0475241c192ce01cc7cf895b088625bc1be806f005a00ac1b280f503820542279c9671f3e256c221896f06fa00b4015842d1b4e3f3c24080f50e69092e4b381bf12f601cc4c1844312de0df47cf895b067e35744bb84f304e20f1c744824b085a093c1b1424b888625bc4b3837d037e25ec0398983127231f410f8955129e00845a88ecf1d4a2ddc125906506ce416c35e4e89805a00ac33b8d932072180249cc3f91d1113ce4b3844312de0df4279895f088625bc4b3837d037e25ec03989831aba25dc63e821f12720d941b1810520e6413483f509188be0f8a83fc955129e008476786770bfe3ff4638c4fd18e2097a839c3f9068a4176166847c927306fc0398d5d0c761454221896f12ce0df44bd8011001e00344bb821f0a1220844aa894f006200840179041020a0d8482d85ff128e3ff42818b510112234c49c870320ba007c3bd906b043a261c38a86f8a0d70d1410483f905554176018802f0f6a1c6c3ce86f90e62261c10e8208a0b717f4383898aa083110c4b7896706fa06fc4bd8073130631f410f8955129e00841b386010c0619bc7898677116222540b4890317de3c942f384ab16aa141a792c95500421adc75283f91e0321a41a24d0b92aa00841a390410bd12fbe06580b88383074c0fd81c1037a342a43fc3fb0a43078423f450992ce06fc4bd807313063e7c4ad844312de0df44aa894f0022003c006842507de14244d785210c5e25cc23f81e103b60d141a3836306ca11f405982731b4e035c44e88a3112221fc0248f148a43110c19f807100de0f44210896f07de259c21281bf12f63e7c4ad837d005a00ac23f81d321260542284c44312de259c1be83ef068a06fc4bd842506c6080c10f8c7d00e6260c4aa894f0022003c010800d08fa0b346d38ecf0cee17fc2818946837f110c4b78967037e25ac21283ef013a074c78041bf92ce0044007800d1f3e256c221896f00e6260c290890512ee14240de817b127a196482d8f9f12b62fbc312844300e6148408b890512ee259c4b7837d13062e3c19f802d0056053c1e3827118fa188c4b981a90bf60d940df83628a131484008800f001a3c940e784611336201c328893c837f06fc1fc85089e4b110c4b7896707ca0fb4792905b88621fac4cd4f2588863e7c4ad80730a4224144bb896f12ce0df44c1834701960d140d485fb12aa0084685836508fa074c08582cd037e3a944544d0b888625bc4b3837d0022003c006847f013a0fb48394bef9f3e256c2908117088600ac0168151037a07040e9896f12ce0df4008800f001a1fac4cd8431101225045f783e48a433e7c4ad8011001e00342908905135d14863f38d0b088625bc4b387eb133610c4039898300de07ec2fd8f9f12b60df419f802d00560044007800d13422e3c2f480d306ca0d8c0df80f507f205440a785210c460f1c23d897304e21afc33f85089a171fac4cd844312de259c218807300de07ec7cf895b06fa00b40158f251a160542792c44312de259c3f5899b086201cc4c1806f03f63e7c4ad837d067e25544a7802d00560084312862312e60d9407a814f078e416c415867f0d6e19f423f848107f2369c792505b92ce110c4b7843106fa0d8c12380731306)) (q (ReplayFast.packedGroup 6 0x47e0df89870022003c0068943005e25bc01684f300e635744bb811f08bb0ea44a58cf10446117208fc90512f606fc4c386450d660044007800d128600bc4b784f3129215c439687030ef2142448e811f042e1b9c13d8743062e0c944c987d710a61f7a48ec96700e514260df898709e600bc4b78011001e00344a180730d6619144a4872d12be24144bd87030ae22f0c300891d12b6077428489678f3240b24afc31f044209ea4adc90512f606fc4c38011001e00344a1802f12de13cc4aa894f004204bc09980cf018e255c240827b05fe085c7fe4957837e261c4aa894f00420c7c18c82791df21ba248ec0730d1240b2396c571120a25ec008800f001a250c5e1802f12de13cc128824d023e180439681d7037204cc13b84808e5b0944126811f037e261c4aa894f00422d447fe891d018e17a42f5812f099a0774334411f92aa253c010811e8ae324144bd81bf130e0044007800d12862f0c4aa894f0042180c383870101fa03e41288e9916a21314258890d0dca15c4396854c8fa313ec2658f3288bb1ba422e857b12b50f6e111834886a724144d9402f805e266c3f68072805f06fc4c38011001e00340168073074a252c1d6894319e2088c1d7894908e600ba08fc0fd01f23ff2017c4f30022003c0068809068a0b5c8439048805b01cc01687ed13363824016802f023e21544c9411f805e0044006800f00e6251c3f7897b0fda266c0168f2501ea0d4a017c011001a003c03989471c3e252c3f7897b0fda266c01684f3005600bc1ed895f023e007c5fc8783048e0a5c18b8c7f0f810f6e0df8987044633c43a18ff2823f00ac017811f066a255c4b9435390ae36ac4c1411f8e3640da038c26906223aea016c011001e00344b7811f005a007c818894300e600c40158011001e00343f687ef133625ec4a3878317fa13ec74184f1129a01be2da853e805b01c403783531c3e1084016435387b600b6007800d002200bc01683531296047c6ae897700e600c401587ed0fde266c4bd89470fa2260c3eb8967129a14fc27885131c6217fc2d486830c9e24f24b3cd5d12ee0044007800d00e6251c3f7897b023e00ac017845d09f6259c4af4ce3848e0a723ebc1bf130e16d42ed897309963a6a3e8c011001e003403987ef12f6251c3f6899b023e00c401586790bfe313c278894d103220743e8853e87b7047c008800f001a01cc018802b005e0fb43f687ef1c3e266c4bd89471296338c3bc878d12fe1d6439d83db0576205442989830cf236ac2ff8c4f01ea13c44a683790a7e09a43eb82a099c706fc4c384f30022003c006811f005600bc3818247053a338c4a14e898d0618024b5c1e3025d047e017802d1d1213cc008800f001a06fc4c38d5d12ee25bc4a78021023e264c4b5895f0e3625cc4a384cb0dca2ed416a821d0bd6032c06880d31d9215dc2be84c10a4e2dbc43c80489d9325544a7802116ee318443d8d4f96de012427a852292d706fc4c38011001e0034111845d128e1ba4266895b898a06fc4c3822312aa253c01083491272034476f445d837e317c4c3411f931e06fc3da87210f6a13cc008800f001a263c6ae8977037e01cc0388031005600bc4a3871f08ba3c9407a895b052e1fb43f783170676266c4bd809b012e1e0c6d58513023e1f144c185b50c6a14f24adc37700e51176008800d001e1ed44a3896f00e601c4016802b005e108c68d8297048e0dc45fc899b08ba25ac1f78c4508fe256c0e98de08c7f0c747b144f38022003c006837b131e268470f894b09e60e544b744f38022003c00689470022003c006863f135e263c4d0837b1c3e252c1cd895b0732257c015802f09e618bc30c8d4f12e625ec19a895789f6255a279c00d0022003c31f84f29a9f06fc015802f0c5e18644b9871f12f613ec4b3cd4f053918fe039863f12cd38262239014932f15843d187388c7f0dec016802f1d9218fc4c18e0912b60dec039802d0022003c006802f1e2a0d4c4a5839912be265c008800d001e01cc4a38c2b003e3c9408c903512f63e6e33c902c9e4b01cc1bc82470fda2fe44cd4f15880e25ac039880920593826008800f001a0e841cd8e09135518fe4c5837b005a00bc31f8ec992de0e54744c35912c518fe3f985e306f60044007800d0c7e25241cd8e088c7f01cc0158f9b1f8618d431f4d1b860a0cea60cc783128d265e22984472065263e3f4807292cf1fa44cb49579a9e0a5a31fc973005a00ac4bd863f0c7613ec0fa8d1b0c0524163f7807290e70e9c1ac47fd91960972221c2fb08851cd610183448b9721cc12e444385e611f20dfcfa3131e01cc402902c80e7255c016802f00e6258c7928993037e261c1ad844312be306484444438022003400789471d12259c39a8b98837f0044006800f037e253439a844312de3a244b38f9f08fa0c5c79289930ffa091c81e802b005e1c6c14d41bf8b96241464f81be920b3e7c2e58735088625bc744847d059a1b9a0dfc735088625bc7448f9f08fa172c3fe82f308fe3c944aa8021120a064c5bb88dd037e0ca44bb82731d91172e39a8e8912ce0d8c4aa8f150afa008439a844312de3a247cf847d05a211fc0c98b77122a237479282f3037e0ca44bb82770996149c29186bb0b22172a78ac735088625bc74489670022003c0068f9f08fa0b4423f807312c600b401787fd120a) (ReplayFast.packedGroup 6 0x217c36f4f258052009c3754f1d81ca03b40c04f15a02619424a4c9e5002a005c00989489df30df41b14edf8b86198c48e4ed383c2199435f4ec9834a03ba75dc77b14f13ade5238a7714ca29a44e18a669d532e6457a4e5b8742078c65e847e98bb0c8c443418b897617ec0f181250bc61acc3f9899d013e02340458953011e17dc2f880c30c8204bc09a851501fa03e40c58a090cde17fc6c98ccd1d1215e432e84cf11ea23f447f88830a0e01cc026418b83c612ec2fb80c3025e03e42fd87f3024a1acc2f886410a2a31742f1899d0116254c0478e5b0d5e2894328864f0cf202f42b18ccd1d1224dc2bc84cf0402062a72dc4bb03c6396a744c4ab0bfd396e2fb80c3025e03fc6684e378976178c7bf84ab03c626744a9812f026a17f407c8519199a15e426788f511fa2dbc4418217009938c625d85f7018604d47bc851913f9387e3a187b9183320741f6848297170dec13885151716279431183b1140a30644f84b798dc20cfc05780ad01522de450a8707048e0a6c380821313761de437387430e761f746878a1c96f3285405480af09e214fc25d86e106f602b403686e50dd21d0c10980d90536332c1238a1d0e061de43dc8b4d09da207431783ed16f22792006c00d2009387600690009c1300347f64e01801a3f125edc00d17b51d8600687609ba700346e94db3801a3ee26d2c00d1fb511ae006846a9b47003475b4d8b801a3aa23b6c00d0ed935de0068e5a8ebb00343ae4d5d801a368a049c00d012531fe0068e1c988b003471b4091801a024201fc00d007d02560068094808300340204043801a010a61bc00d1b152fd60068bf49847003461b4bd5801a2f523b8c00d0ee1236600688d8976700345d94b83801a2e0a03dc00d00f52e160068b8496c700345b14b8d801a2e3260cc21f133a027c4a9871b142a28745e18d0f0e5230642808d23085a10945a888d3127e196468985e7171e0d844d1906b1ff930665e1821f133a027c4a987010c061c1c3c3836104b241cc7774b8b813e254c5b6c0d103c6117409a8ee510f601325b5c21916ed268e80e85e89337162c274499389d217da4c7c5850acd262e31780ee930f12ec37249838c5e05424bdc5830ac925de171833a92e70e8478e496f85b60afa4adcc03108a267c20b895b1039258e1c1834492b725544abc957001a1d7c4b189a1126e2d8c20f87670e8620644ad89ab12ee00343af89450eb2007c49b8b63083e06243b38743006624a4479881912b6210c4d589a30fda269c4b987bf0f823ac42de831d064631844b78fe092af1d6400f899f1832255a4bbc37b07420d5c073894892af00344cf87430ebe1d9c49b8b63083e20644ad89571355256e422895a92e700344b189a10eb2007c3af8945126e2d8c3a189730712107c40c8189006624a447988431346251c373878504260d6c06180e701da25244d781e310d21e1c09780fb1da125ce3ac801f1832267a4b7c00d031200fc01e803311e61efc3e08cc90b8a0c8c4a1894d1ec603ec083894913660ee4073862302a9258e006893716c6107c5c5896292cf203c4a04963801a1fa44d3893716c6107c3ac87670ebe1d0c0488093133e256c23789ab0862259c1ab819d17c6258a4b3c41f003e0ef41dd894912860c9440c884f1ed2268a4adc99f12b6258e404894092b7107c4ad83b304820d6c0ce881909162f8a4adce0112890d4e006835292af003449b8809128210344aa875f0ece2d8c4ab882b100e19b449e817507d21cdc3294957801a1034020803f084610c45f189a7033a0de41ad83a704812556402897e929f1a2421a882a923b19e435e4905908620523ebc4cd098a2daa396cbc30a0215342584073805e01cc324872c8fa3180c2cd86008e5b3a645a8827b05a22dda324c2511da61c0a279c0fd0c0206c4097435390ae396a0dfc6e70442085c0df87c704f204d4098819301f22db20dfc1bf032604bc09a80f904f221ac3e08917001d06fe0338889123621ac2e380f90b22180a039c6e7005f088410b8b6c805b0e6c068802b0bd613142668c450692417c112887511122484435866901f2192405c402b843a0d22010c453075a0de2008c0ff025d0036006898a801f16542e3400d801a00440078353037e261c279802f12de003c006801100e600b401583a712960ec44a48d5d12ee034422e827112aa253c0108bc30bd6133426584c50692087439683fb20c631dc0ee8fcb090603f443382f516a11cb64aa894f004231845bb8b6f10f603e483c445d87f208941a6411f8cde17fa018cdb30a7900ae482897b0022003c0068943005e25bc0df8987006200ac08f89830e5a178c4c7845d129218f40f187d1129a1f5c2ff8da50d851f5e482897b023e260c7cd80728e5b0034008800f209115c66118444823f0044007800d023e24f482481bf130e0044007800d128615c411189631aee40922b8c6b3037e261c008800f001a250c37484c5099a1b9c3a18bb508ba2524482897b005e25bc2798955129e00845e185090e5a1c0c4af85711da617a45a8866116ed1cb6482897b0a120044007800d12862f0c017896f12aa253c01082511d32224407c89131d12180c2e3899b0dfe3a0c65289928a1303f42844571819e09f413d812912ae1426342860088bb06fc4c38011001e00344a1802f12de00b4279845d00e5))) (q (q (ReplayFast.packedGroup 6 0xc7462e4c53815602a468885e90c06030c07a815098a313ec660492b8fd211ba487c387121d1a3643b892b0d192cde07e86890c01247e2cf8efc8aff12ec37a454f8b26167c3df402d815e02ac2a7884f10a6210c5108e59144a19b436b802d140a187c30989e51402247c5088eaf0afd247e2a78853109e28844218a25015602bc72c866d0dae00b4502861f13ca186c4fe86131402199c2bfc81d07da41bc2bf46678e86310a016c0ab015e153c4278a211086214c72c866d0dae289450e8857011a022c035808f00da1a0c504909d1422343c0168a010c561944313864f0ac613a482085f70e86204c39b8e67166e4084237836d037f34241aa402d8a9e213c510884310a63964045808d011e289450e86870d12215c4fc86b3005a20741f6880913ea103478c8395037e04944138f6e837f153c4278a21011e02340458843144a00b440e880913ea103478c83ed20de2792016c1bf0a9e213c51080ab015e210c4298e590cda1b5c3598a250116023404786831412427450887431026314c31a89e5133a027c4a986e70426199c1aa802d0bd106fe2a7884f1442210c4298e59144a022c046808f0d06282484e8a110e861b9c2a7884f1442215c4fc80ab015e210c4298e590cda1b5c3598a1d144a022c046808f0d06282484e8a110e86204c629863513ca0e8428a899d013e254c10986670bd617a426684c5037e27a448789f1074e00b60168f18921f10c45ce4667818603441ad89ec8c3b158c327454f9f3a205430e8a2118a228942a78bbb13ca18d431589fd14021d0c6218eaf1421153e6288a25015e02ac36d808d0116023c333854f2135199e6288a251d5e20522a7cc51103228942a7857fa0b627b22a7ca11015e02ac36d8c51011e022c2fd86b110320fb43228a25102a1d0c3368f9d0d663ea4500862b0c4e27944fe86e71f963df43a1899d12a6036410e82250e521d644358a1d121e3f042a78347123e280404f8953018603342fb88890cce12ec2bf4fa9815e02ac36d866d1f3a180440c83ed102a1d0c621899d013e254c4fe863513ca03e40688c4b0bd60d3401584c50fae088c433819310f6354e026813499a70c942414c51942a3ea405780ab0db619b47ce8c510c6a354a628cfa9015e02ac36d866d19a518767ce861d0c6602bc05586db0cda27f46288a04a13f31444fe5041815602bc36b806d0c4e41044c9509d9cb219b4512865118ce1d7c6ff8a25011a023c40489f507be1ecc39d4f8793fa386c50a4f6f933a027c23e847f20c60c747b74e5990ae27e4512808d0116023c84f8a11214610cc218842b086a27d44028a191bfe0fb42068f19072a42a484e8a01024a267404f808d0116023c40383471412428430f8635140a27f47c38fc11cb1428605780ab21421b5a84ec0af01560234045808f0c564272854c9e520de28041a380c30be6403c5028a150c4e354a853c0d113c942963a18cc8a147289484f8a11011a022c04788051056286440488070ef21d7c4fa8a090e7637fc1ef86510d8e42863488d591409427e42b89f9143a427c4f884312141427e84f86c710ae27e44ce809f06be1fbc50290a3086610d485281250c6a18ac4fe8a011f82180426588950bd622ac7868108a14b28144f28805143218042ff80f913f210ac4fa84350866267404f808d0116254c04788071412193c3288a150ac605f47fe8201126d428e50e90a199be20aa84fc0af01560234045808f213b1b5c6ac909b940a1a4481b50979e021b0a849c0bf0ca1422642a8c02a10f0b4423e507f8e861ee440e83ed08f932463ac8c90a0f305f41f4506b922a172281cc66d0cde40e282dc40d1a8141361f6834ca09305f432a503d84de0a6a62ac0ad015631527d4ca050d363ea2818c0ab01520ea40ab502f887a1e2c4154f1782b2055c05d81229ab328544ce80af0152027c4a9902f1ab2313c4fe9031140218042ff84f10a02140c688854309761c5438685eb13d228747868783105606d478b50318bf634d438684e3143a34445fe502f8cf22834055866d015e1b5a6acca112062283433c8a11206228342fd8821011e022c35780ab0152027c04689531ab2279481e904901d63c6430080f502ae17fc28084fb0a0634444fe84bb1a6a1ba411189e9076240bc5c489f0a09302ac0548d0502a140c68188f9c9ab3284441085fb0116023c50686af207a17cc6ac8125011a022c04786e50e86201c504904180d601b440e8651166e1034733503d811a022c0478a010bfe344425d8c410bce196481cc64f141140de4038a08a06b03ac2f950318fe640c2819c5431ff21512818c85713f202bc05580a910a61b5c50e866d0f062fe45fe882b09e213ec688843113fa12ec2a186e904061b844ce80af0156027c42986d7143a1c84336878317f22ff4138882b129e140c2198089119e0972817c70709f627f45fc871b143940b619a87daa04b106c5b15021881a0f8a80ec367020a03fc1b181b50e0613ec61d8ffd1122085c43c8edaa02b0af439f500386b20d540d29002a0270d54205c409081601ea802c35906aa1bdc37c81a50b16400e175807aa00321dc49d4b8185762e027f9c3bb077a01427f6c6170be13f6e0cd81809f8b206440a841117e93f0e5b1841f10313ee62fb86f306b53e8e2ed86270da93e7e4f880150026005c4d34f9b8bb6) (ReplayFast.packedGroup 6 0x337e65e906e994700b45068a15186e1de475887010e0628040a98a25013e254c19f8ca30e861d4440a881d108a0fb44fc81e3212e110c72d84831faa1ef433286c4994728540168a0d0e0213c43818a010fe6049405780a90dce310c37287bf0f821f744fe84bb098a16f41668273044e14f445f863d11fe17ec2824c37940200b43f98153144a049405780a919be328c4f68d531a8e1fcc0a98a250dc21ed4092802d141a02bc054808d00d61d0c3a28815103a2864422840d0e761ce44fc89f5057e310472d8019041a14fc2128c370e420e9c4f84d53805a28343f986e10f6a02b4054808d00d627f438f8c6518862ed42e284cb14321d0c1098eb30e7620744f4840d1dc20a6a651ca0101a2328c0168cdf0fe6054c5128125015e02a46a98d478dca12ec6a34d53805a1fcc0a98a250dc2049405780a90e861d1450c87391882351e29e87eb0c79337e66f8cda9a8700b450680d10056267404f895319e21b9c1128ee51dda21ec0ec8d5299bf054c69b4cdb89e200b4506808d0116023c50285130bfe12dc81c4c599c5217c262bc8690dcd1f7610186e68f3f267404f81bfa0021e7a0c8c7450f81054e047808d011606fc78c802d104206440a989f513d21f744fc8dcb19e1264e203881c832320244fa8271011e023404581bf1e32337c5108c5713ca0e6c3ee89f90dc202b4055840718b227c44c98cdb0946215450e819101860344500886d1a03261c2fb4191811e023404581bf1e32337c5108c5713ca0e6c847802d141a1f744ce809f12a60d241a3822510da338468087c10f8e30ec72188950322066443e908c9a03267404f8da71b3d33862de87890f7d336e3ee89f9091620624c9c08f011a022c78c840718b227c405680ab015201ac036849d08462e741b18a05048e0a5c1098243069233a400e80c3140217cc30a899298b302b405583ad088e127262bc7dd13f202b4055880913ea101c62c89e9077e338462b4c59811e023404581bf1e32337c510880913ea1f744fc840718b2336c500809f12a6088c678834506921ba416b80d319cf15ec8404ce199be2884047808d011606fc78c83830fba27e405680ab01523384109822313d20a5c123836306ce108c07a849d1be2053a66dc02d141a336c30c8a050cf218bc84f4ce1815a02ac054896306920fb4061849d1a8e053a66dc08f011a022c0df8f1919be28843ee89f9015602a46ac8a0519c2336c4f88ce7077e3a744f44ce7815a02ac054815702b203d477e8d0106c906fe3ee89f9082e207467387dd13f2105c0df90ab00d242bc1ad80f1017a350a857c7431a1106fe3ee89f9082e42bc3a18c03091606fa857c7dd13f242b620b881ca1571f744fc8417076a42261aa82131aa321b43734ce7805a28343ee89f9082e21b42f19089143a339c50a87830dce2ff438187c10f7e3ac425582f3059a09cc19385c51a83133c47dc8fb11c5339e3ee89f9082e32aa66fcce713fa337c500802d141a28543f38a050cf213ec6a0863113ca1fa471f89f09a83339c3708cdf14021f9c0168821011e022c357808d00da17c427484b50c9e40da69ac01b01dd339e66f8a01142a350450e87830fd227c43f38a150c5a339c69a4d418fce354266fc7dd13f20234045808f176e3c6466f837b07820f0c4f489e5044633a266fc7dd13f2214405680ab094e2cde2038d408fbb337c3ee8d3314291f760168a0d1442285466f87790f1a28643c18a1d0fba1e643cb899d013e42ac50286791ab242b485886c3215e049432085150b92244c59b8890a15f00b450690ab140a19e45108a1519be1e5c3cc8783143a1de43c68a190fba356485690b10d861afc04f895313ca17fc62786ff13fa1724317871b122a28044f490af1d4942c60168a0d133a027c4a981e103b6224463085ff0dfe13ec4fe871b13d242be1cf895ea15b00b45068f2b03c627942ff84fb13fa18bc7298a00a15315f42bb86c4a1470b3c1944f0b8cfa3c2a820cb7710f6012a66fc02d141a20844ce809f011a022c4a9808f2152108c2158435086627d48568a2119be17ec33c86010d5e201c4028a090bfe2864328864f02fa158c49b904104020f8c8108a1507da3c647fe839501660d1a66fd0a319bd42b63f48cdea1571fbc66f50a999be00b4506882b0cf2428e3f78a04a1371d446304d338f0628744268d3299bf28544f88cdf13d20e147d4c4311731337e05780ad19be28747d487792136288438c884d0fc1428614f826f015a02a4150820b053d4276150829f0416090a84dc9f119be28747d48779071228543c68a190116023404789f1100e2824218882108e611bc3ac87390e76158c820880906ca27d407a82bd17c624dc78c80c11be20f92820c08b00d2410400c82bd02fd4106046806b126e05f415f47dd815e02b43ac87dc9f533ea451089f108620234410808b08e611bc047882b100a2024403866d143227d4504864f0ca2158c0be8937057a40841f18f1907da28544b1821318de08427d4ccdf143a201450c8f9d909a381e3ac881499bf27c4218802d141a337c7ce8a210fce381c5024f9d8f6a10c40168a0d08e620843f9838910c220ac40a88190e860fb43df86b908fd3dfe752887a9edf1e2c3e24efd81860d1c07589ec9d5f3dfc1a34e59815602a40348d1182b2055c05d80f29983267404f895318bb)) (q (ReplayFast.packedGroup 6 0x2ac1b280f5029e030c1a489ed0f3f10346a8424f82a6289406c884513f228841c4806d021a279405680ab015234541b18365048e03d414b814f042631b44f683511aa101b65108153144a036442289f91082287408689e5005a283405680ab01520234045808f06f601b44fa879f13e210941b18365048e03d412789e907723c6463683ef013a084c1a381e10536030c0a8895f16f22fac4fe495f81b2054c5128841021a27943708a010c5e1c7a127c9f106f627e40168a0d133a027c4a989d1064a093c1f683f107e6320c40e8e431a991e7e08689e5011a022c04783a907623c644ea89e880db054c5128cd107a20dec0a98a2501b221144fc8841143a1b8408689e5005a28344ce809f00d601b45c589ed077210344f4881d064a1d0c3bb87c70f822ea439485950b86320c4af879f1122094c43c804b04fd257e0a98a2501b221144fc8841143a0c9404f8953085a093c23e906912be2eee83883fe97170d7c1e8837b02a6289406c884513f2210450e80af01520cfc1e382711776280463e8b8b17d627f450a8c8f19b61b9466584bb0ef62ee65dc853c991f054c51280d9108a27e463e8841143a04344f2899d015602a404f89530e8a1d3c3a88ccb1112318406180cb02a203d41b38fe104b21e144358c8d89fe1c025f5c02d141a03640a98a2510822874086809f12a6132c2e2852718862fac0244b8b82a6289406c884513f20dec63e802d141a0d7c19f83c704e2210450e810d013e254c68787291996336c3a7875116ee21ec0248b79191e27f25bcc153144a036442289f9005a28345c58b789777054c51280d9108a0d7c19f83c704e20dec51089f91082287408689e5005a28344ce809f17760fb44b18efd0be618643178a0513fa087c2e29067191a1b8c28f852709ee36840244bbb903a1d0c5dd8c8d821a27940a48d00977720743a18fe2926f03ac2fb4667857a1cea06cca210cce27f4047808d011624dc78c80d913d220543a18cf081b324dc08689e517760efc1d889f1191a03645008c4d8c5e17ca06cc153144a023c046808b1e3231340168a0d01b228744fc899d013e01ac034895318fa337440d83ed0842258c1a383d1044a032c66d87d70e8a1d3c63085e70cb2226266ecc7d0dc201ac03687430eee1ca466d834707de332a66dc99d013e254c0658cdb0bce1f5c3734cdb8bca1b92665cc7d005a28340a9809f12a611742f486630cb23256446888e991b054c512808f011a022c78c8c4d01863fc25ddc153144a023c046808b126e3c646268bbb0186023c046808b1fe23c6262cc01901e52eee047808d011600b4506810d13ca02ac0548de102b203d43118a050c02344c3368a091776424c0914bbb82a632ba49bc0d9143a054c51286e100d601b462d8815103227e43bb83ed081a27d45dd89e9126e33746684937815604344f28c4914020ee44fa802d141a02b4054808d011601ac0478c59018603741a88297048e3b8450a87030ef21d042f486591412158c49b82631b0e27c262cc0ab021a27941dc8153144a378407a87ed195a27c2624c3b90c5e03ac6fb4bbb82a628944e88cd08ccf00b450680d9143a054c51285c5102a1d0c33389e919e227b462d8d4b13f1199e0a98a25144220641f688150e8604344f2808d0116023c3338a0117763c6462686e509763bf42fb4bbb8cce280440a8743021a27941dc8d091891199e333881481b328540a98a25199604344f280af01522eec4fe88150e861b9437384bb01b214f42a284f119b61c6c38389e919e2094c4f689f1023240c25ddc153144a332c37088150e861b9462184bb18b2280213ac8910a063fd20c5c47f09060bd4194410d8316043450e8153144a1b846658841102a1d0c37284bb18b1062e0168a0d1402043450e8153144a210450a818b14422eec6658a19195202bc0548d4713fa350c37386e501b212ec26285450a7a1c6c27889e90e0e33c44db821704ea27b464a813518b632326a1c1531a8628926a3ca01021a28740a98a251886350e3a18ca49947033c2f44c3784ba1c1a086c10d1442062e0a98cfe821b054c512810d0742311c4fc410d805a283450a8153144a30dc0868c5b13f2078c0c5870119461d0c40e83ed081a11fc4fa842519a1328e3738ca30dc9316e4228c02831730dc0168a0d142a1fcc37087b5015a02a40f18e1f0dce1b9410984bb19461c1c12385f70be2062c0618a05026a185413a871f18b5328e0168d47141904360168a0d02a62894046808b011e3c640868ca30e86205442289f903c6387a651c08f011a022c78c8c37005a283450a87b519e21b9c37289e9042612ec65187071a8627e46a3c1e31c6e38c45024d4382a62894422881919bf0fb47574ca38976023c046808b1e3200b450687f302a6289437080ad0152091c14d871f0bee3de40618a05031627e44228ff0821b30dc2f1802d141a28544ce809f12a61c0c3808eb1021a33c437386e50f7e1f043ee8225095617142de82f3099e23d447e88c916de2244472806704ba040463b8326821b00b45068a151d621c043818153144a267404f89530e861d4440e881507da21147e5873513f2078c84b84431c26166c0dc8fd5112a3ff463b88ab06c2043261bc08d0116023c5008c370ef2328c78c8d430e86337a6a1ca15005a28343818c430f7e1f042de82f31a85) (ReplayFast.packedGroup 6 0x1ed451283cb04e22edc0368a11011a023c3d98805143233bc79b43cb976e09c44fc806d142200b41e58a251f1227d42038d008797318c12789fd011e02340458bb71e320e6450a802d141a09c43f989f9133a02b405580a9013e254c3f689f10796094c1b3836301ea108c0da884518aa128c4fa83ed07ea10dc4b18347042a030c05981511306188c5008a0501a63b3c7fe8c798cee17fa633c4e30bed318e4fc8c6319a227e4631808f011a022c5db8f190732285405680ab04a60d8c21188450949318e0368a11049e27f43868a1d176e28540168271144a3e243c189f518c6111c6874c63815a02ac203849c976f318c5db8a2118f227a4633839f13f131e6631837b049e27f40368a11015a02a411d871505412ede63c8bb713f1318e63189f918cf316c6334d0f975627c2633cd0f1449318e0368a11049e27f463389f11a66318c502806d14221fac5128805143233bc7f289e918c6281463389f10fd628947d48a1498c7319c4f8806d142234e46a48a011aa612ec2f580c31ab21bdc1ad8cef081a318c50c4d5980da284411d86f313d220741f6840d13ea20244e88a25194a28726a9c06d14221bd437c8ccb047628746a6c9e9064a34dc50a4d499a7200b45068c6713e201b4508824f13fa138c5e385f70c5e030c4f28d4783c6004269ccc6713e201b4508824f13fa34ce38a870d13d2287450a83251a6e20741f6840d13a227d263ccc6713e21f9c502802d141a1f945128a150cf210c4699882a98cf1fb45128c7919de319a63cc7ed18f2289269bc74319de34e43e0457f8afe179a59bc37d0689093e1278ccb166e32945124b37849e332c59b8c79a0b6207259bc06d1422093c59b89f9011a022c0478f191a6e1c3c4f48a1518f228143f789f10862350e1298ef89a6f01b4508824f19961bdc1098b3713f201b4508824f1a4e28841ca8ccb1a3b32f41a24cbb87da258a127ca1d1a3a2854127802d166e32ec40a8861141a171425d8e9b1a91347650a8a1d005a28342e2824f09761fac74d8a0496d3076c5b44d1590a22052687c06d1422105c680cdff18cd2cde6808a251a1e289459b881c9a1f00b45068743199633bc50e8a190b8a1df43df4d019796332c65dcd01143a33bc65d4d01805a28343a18ccb1126287267fc0c50691093e50a806d1422093c37a8ccb143a00b450685c519de28643a18cb38ef61efa127c06d1422093c5028cb314421c2c50e8a1519fe337627d8bfc9967093c502806d142228546598a1d19ba386c50c86fb19df01b43af8a1099bb093c5028a15196628740368a110fe61454393823b1c3628641098c79144a3344047808d01163c644b183ed00da37fc5084cb3849e281450a84fb00da28443878cdd13e232cc4f44cdd849e281450a8caf18f300b450688858cf2313a127c06d1422093c50e870b0e1e28844f48885071a31e2442c24f110a31e2649c01901dd2e9e5d385f6910b01b45088a1d142a1c3c4f4825306c6324c4fc8ccb179621544428a24999701b43b48a10992701b45088a1d142a1c3c4f48253208e34da127ccef005a1fcc3da824f0e86324c3f58cbf90c22052649c24f0e861ed4046808f179632fc3d98c92997f2f2c65b424f805a28342e2824f0f7d324e0368a11011a01ac3af873b1bfe1bec1068407057d093e1278a1498a7023c046808b1e322e3c3f98c4b0bce27946298a1d197e324c5124cbf897617ec2f1806d142200b4506899d00d6254c48e8edf0cf217144028e89143213443af88f50df6332c5b78201047d324e047808d01163c6462589e518a628742f384bb192627e465f806d142227a419287c119ba1d7c65dccbb143133763bc806d14221bec4e28a150e7634e2629c02d0bce12ec2fd85e30fe601b450887690dea1c3450a863b18a5336e0168a0d013e254c1928d4b17520a048329040997f179c25d808f011a022c78c8c4b13ca17ec2f187f300da2844665875f0ed2286465f8a1c999701b4508802d0dea1bec38a82930c76396265fcccb142a00b42f384bb0bf6178c3f980af0152314c67e8cbf0c75332e0368a110e2a3e1a649c5e70976211462a89f500da28444068ea714313156422840718a9323e0688381068d2fae27d851f0d6a313a4f6c0eb12bf0ee41ac424f8f0634da0a9c23b021b0ecc1aa40d985a60b3c13d406d82a628943f28153144a33440368153144a036442289f90dc201ac127810d084610944fa895f13da1034810835517170834120495f82a6289406c884513f2210450e824f13d20c9451083890446324c13d410d849e27a40a98a2501b221144fc8a21071201b408689e5015602a4046808b011e257c78c822306ca34741a4495f82a6289406c884513f228841c48841143a093c4f4832508fa0fb4240802d141a01b408689e506ae207406180eb0e8628046a586bb0bd1093e0a98a2501b221144fc8a210712257c1238363049e27d40368b8b13da10343cf83549717054c51280d9108a27e4217842d12be091c510838900da210450e810d13ca00b4506899d015602a404f895306ce03d40a780c308ba0d1c1f683fb08ea390c5bccc051039257e12789f500da288437080ad01520234045808f052e084c4af84230f3e3c644dd8df512c51e7e109879e92bf02a4056806d052e084c12789f502a6289406c884513f228841c4810d13ca))))) (q (q (q (ReplayFast.packedGroup 6 0x5e01680169ac300b46b04bf5805a2fd2611c02d18452f560168bd48ee300b43b848d9805a23625d9c02d17650146016805080a700b4029407b805a01ea5c2c02d17092d8e0168b62971b00b45c64fd1868a0d2437481950af622227c3c2250dce0b5c1a24cd9876233627a2c7590e793cde17382429e5f0e4c7e54f1185d20d6a787c02d002e3c3a6b7c02d0d521aac6b74efd805a08ec7f286f90b16400a772cb3308622b0a205c02d08153b8607383b506ad3aee44f88ba9d4f00b45b1873a9d3700b403d85570c9d3a660168411081e0f7403d855b0ca5396e01680171e2137760e78ddc9cb317cc2fb862709d13956218882a9c8700b4009801712ad38de39f8739061a0afa71acb7f06b138c65408bab149538a61918f449c3f00b400a8013002e2502700cbc31b9710946d1c3891a45368618582be9ab300b47e188149aa700b44288d768abf00742af82c09a9b00b42ad807b02de19420afcb7710ce03240af80b8944b07145124d49834207da69cc80514fd34de0e78d309a67201c53f4d31838e1942696c17507d1349e4028a7893e31c6c4f84d0f871e2992680c80b14f133be027829699b7203c5334cd18b7a1efa665c22704ba232445f4cc1901a29e265bc25304b2089a657cc6120ae2242631c53b0a7e3156027863c98a7073c36d4c4783b63d8a5fbc5af00d92f1e4048a66976f0df46564ba7954e088c5254a25817e05fa510c4cb1a59287601680131c01286653d8ebb14ed285608980f302b128462d085810bc12836068839312d528160fd81fd03422806027815493fb144c4fcc5410a86161c27649f5809e0a824f8c04f053d27a61888069805a01a24f2c74d0ec51ec6016819d00f51ebe3d7809b0f6125be7328e54805f009c01747d7804e1f5a4a9c03b1ff924e601c8e9887eb028c79743cb872224e21e0c5b31c69093e01d8fd0823b0eb482940af8fca3fa2056c3091dc102ae106896e813f02fc08e408f8a82168c2a2408d805a00540098017128d022e01680150026005c4d5406d805a2fda034c0151b4500b61e08473176e093c4fe806d142201a438887150e1a28844f48e4d143a28541928d37005a27c4129827b04261bec25d84e30a6627e2016c02d195d01ae11f86fa805b00b41e0806d1422093c4fe80690e221c3450e8a150e2a27a419284731a6e208465f40698782023c046808b176e3c64034806b072a2892035c06b14421fa4034406b80d201ac500809f07e901ae035806d142202ac50e8ccb178e1bd2055c08f011a022c5db8f1901560d143da83c107da00b43f9806908e61fb4054c861103101ae01683c1011e02340458bb71e321fcc055806908e601b450880ad015201ac37b8743199633bc6368a1d13ea31f41a28ce907da0fe440c88611fba0b04107829b19b627a2055c06d1422084c37b8069013f33bc50c8805195d01a61e08473011e02340458bb71e32093c4fe806d142200b450680ad015602a44f8837d079601a45d38a0118fa27940928623140a087c05784bb0bd6179c0618663178e1bdc3a18ccb143a027c1a189530d6e1aec30080f5029e0f1c14d82471df2267623c87c692a70f040168a0d1b263304241409f811e02340458bb71e320f041be802d141a087c63e899d015a02a404f8953068a0fe466d8ea513d20a6c1238ef9085a11dc6c98b50978f023c046808b176e3c640368a1104261bcc68e40af811e02340458bb71e3227c41e0837d079628840168a0d00d2093c4fe8ba7140227943118a05043e31f40368a11133a02bc054809f12a61be437a853f04261d0c66584f1068a314c50e85ff07f2198c75286770d6e33045a8842d09012e9e1e0808f011a022c5db8f1913e20df412789fd00da28442718ba70df127961e08bb713ca023c046808b1e3227c41be806d1422034467482130df2183e25d85ea80d30f2c0368a11049e27f45e380af0152151425d89f913e20f04047808d01162edc78c837d0a8611cc05680ab00d23fe466883c90c1e054406180f306920064109903c93f30f04047808d01162edc78c8a0108e60f1c2f58e59214d0f2e4f883c1176e093c4fe806d142234c46938a1d0796084c37b89f913ca18e472c83c51a9927e60368a1113e20f2c10986f90976023c046808b176e3c6412789fd1a6231cc50043cb878201b4508808f011a022c5db8f19049e27f46988a0106fa0f2c67489e4879701b4508824f13fa34c45db86391cb20f144f48a1500da28446938a1d07820c94047808d01162edc78c837d20510f061e58a2113f20f044288c1d13ea1f946314a258fd228821e0c3cb14421fa41e58a2113f20f0466843cb93f2023c046808b176e3c6412789fd00da28441e589e90e2a311c50084e3178e18bc1fa86f913ca33bc109839b1432201451285f7108a030c8268818988f01b4508824f13fa0f2c4f4871513f202b40548c55143a32dc1bd8c47053e28941238bf9142932de4fc806d1422093c4fe83cb13d21c54047808d01162edc78c80ad015232dc10982a10df20efc25d8c7313c932de047808d01162edc78c806d14220d141f688191bfe211465b4cd180da284412789fd0e2a02b4054808d21410fd612789fd00da3e2c50843cb879627e462a8a1d07ea27d41388c63179633bc4068a1898c72edc0168f8898ab02bc0568ccb10aa1f8a1fac9f918aa) (q (ReplayFast.packedGroup 6 0x741b584eb0de244848c4801502f6073c3298d630ab60af4273873b0e1a1eca8c4c30f230f0adc108512188be118400a44eb86d60a2400e84bb09da310427580792242073c00a845f056e01b43369015084630241088213048a1c6c8c1917ea30b2bec54b8b7d1485460e3748e6d105545fe5908b2f19162cca8bcc80516550dae14491790de20dac6b1917b002a073c8bd8d310029459e8b38aeb18e6290a8b3ce4d068e459c8bf80d123032a1c5cc8a50a2ff289c5cc8a2aa2fb2abc54f906f145945ee189830b0e750dae1b5917d039e45ea8bec65302de45ee00a806d061608428bcc01d09da310403b836aa2ef452c59a5175906e20521b5c36b225b073c0e3865286d700640bf8654851344b41b582890a66026400c8f150be645c60ce817e85130264896809b051211c4236836b003245c437884e522c245dc35185ab0d2616cc39c91751e2a0dcc0bf8075058545d6385871322e945de42d8099013611c400c8f1502fe1fa43f7807505860dca8bacf8922e72a745508aa91556386c5565171813244b400e801909d201dc0bf8f14a2df08b4108428986d644b404d809900321aa45b0864f1e2a154c0bf8075033a067c0cd82c3051245b629985f2a2af1b945534289803a13a437891570fca1c9c10887ed10620a3414484a708cd455e387915184221fb4136436ba25a026c04c801d22a21bc48ab85530ac2139c29985370e2a1c341b5916308d90dae482836aa2d7296c5548abf1cf229da8b2cd71154142e65578bcb901a2cb21b5c019084620747048bcb08ce42e4108824706e20dac8b2916982aa055c0d080f2a2cb45948b38b71158229e452e8e791555459e5878aa9157e29dc76c8a3ca2cb2ab45618a7b16263b64520515d8ef62eaa8accae914f631cc5205157a25a026c04c8b5f08da345489691510132026c5af847108da1bc48ab915d0b661ce48ac84e122c72f5440e51618826457e1d28354a2b3007427390a122b1457604c80190ca6456e0bf819f1039456610880790585455e04c912d01362d7c3b8846ca2ab313c57b5151a25a026c04c8c4100320074276807702fe45442369153903a122440a51518d52194a64ecb1b15e62c6456884fb1939453e1118a5ca29b0ed4805514b900a2cb28a4c80510762b0453c8e13147d45168a28a7ea28f1ba4590514594c6333c590437384220dcc3f85143877642d28a0c3bb06a944a68948af2a27f2c3c33c8af4a27b2ccc57c8679162544ee27d8af6a26744cc57e5139900a2c8a89bc5ff226b2c9427d8ad6a2672b6c6278b28a263201458d512f95f619e458a512da23e3c52895c81d102a101c43051298cf22c32893c35506b60ee407851259bb22bb2891caf315f2322c57b51218ca6447e1ee881ca23b29dc5378a7b14f2386c535511b94f629e46458a74a233104403d511796aa0d8a88ac0770ab62d8c39c511380f6156c6224d2d881634b2888c1c5017e048a887c70d1f1510de21b843916a14436128910b8f221c0a884c69d0d32437e00a90dea20f161c36f501d865a113c2524bbf84a61c0c2ce901d06ce0d8c61d8505036a2efa882cf151ac61952881c819102a1d7c5ed819f034a440678a86551ac617da87fc7df0fb20c0416c870f066d30be2ed8c2ea1fb186481a50fb846e0d7280bc1e103c6405a478c87b009111164788444988f311c2404e8b873e3a2a87ccc410a7d43de42090b2a1eb07241f58ddd05ba0b02879c17b011943c61d78378a1df238c0c550ed84ca0de2875c6c70be143a60f18b16a1cf240c44450e5888e0f92871cbd5103507e60d081f8a1c320548588fb6a1bf004c00b899e863f401418f82809deb077477a40c7818e00ba86ec8c31111436e2b18e36a1b3068c0fb50d7802e004c00a89b2a1ab0fcc7b150d3912221e402650d1853e0a74170833aa19f01ec27285f0a19b0e8c0238130a1970b8419c50c98c5617ca6a6c6971a991e4e3ca87929f4b41947d250c7881a30241ab80e717e9104e20a841300f54316328864f02ea156c03d4dcf881e373a861c3a71fe1430685f8a2f071228aa85fc3a1071e2a0a85eca3f07422b027efc6df1fbe1b5285dc80d10162a8a85cc2dd058542de11786f89ed30c947b450b5845a0d52859c819102a42c63b78e089d532a247548a52a15f014429e50ab85720052853c80f154142861318726a13f2f6c40e509387d2071c0c0508d87c60fa42308180880b1014201807aa10f2074833c41120bb103c03d505b903220542088bda97e71c545f95053a0a62bba71dcbdb1c75414e4038afc9c4b0264712504190162bda81ec8411f8933d61aa8cf506b540e657c877b15e940c64298fc48d0713ec3418acca04b29dc5728a5b147a3124569501385ae421a802c2d320b9400e31785f109be17cc3d88ff509aa252c0748a67030a05fc716846b0132193c6b18b6305661cec404882d14fd34e669c8a789ffb1e8c3d280129feb037c626402d805a40927f9c02d1fe53fc601690029fd300b48094fc3805a3f0a7e2c02d1f893f96016900486a700b41a9400d805a003270ec02d1c3938260168e0897b700b45ed4761805a1d826e9c02d1ba536ce0168db29b4b00b46d2446b805a11aa6b4c02d1ad1362e0168d8a8edb00b43b64d77805a35da3aec02d0eb935760168d5c988b00b46224015805a0052009c02d0025) (ReplayFast.packedGroup 6 0x29fc1ca8ac6a4bf0e9c1aa522d928e1e0c00f51c58d6a1f128c4c6910c264622273d1b909ce471439c873f245601dc00c922d01321eca927c691231319448c48610a2fb1584349864ea2cf0be46988815103a3294482917d249e1fb491b87eb105e193c2c18e090976459c89dd13b24bb2ab48cdc80d165544ee92a913b101a466a89dcb2315aa3a0489d851ea2cf12ec299853709c61c548b352378ca219543548d62a2cf0fb475b819f09de44440fd9166a2fb2054417881d102a1944327819f0b0601ec16e882d1d4d459e0a8917d22ce44b48ee923720de28ac51389d1145d496e57a8b7d1479496657b8b7d147d495e4068aa0a4ab2a94929c80d1621485e5528abb242e2a32928c7c505a21efa669cabf19a6296a927c6ab013249366b1864ea0fb1aac04c907d0ca2160c6b187a12401492e0098173242201ea924ca85152a2a445498e1b151137b60cf8deca48f2a845448ab7084a3aa2922ca85189e2a42921cae515ba313c56452419cca282a91bca61164e2b14919c9c3152d48968be8a66a42f10941ec52158dd21b943a890dda1ba089a8eecac3084a2a52896d237150d400e2f581970bcd0be68ee912d01323cc46b1855b1d7220745ea85330a62205480188610d2e0be43285003a25a3cc46208eb90a6617cc06180991ac6156c40e83ed0a6e38243558651037a0714733900302ae0dec1a3512da3ba48cc90b9225242a207440a916d07da1b1c34985f30186480c0d2855b1d7201ec704853705c60b9c16e87211d4e27a48968296a42b48cc2768c4100ee01e432a921502fd48fe8d7880915fa48f654c923b96fa29128d7d1af1501485e91991dd0e3e485c26f881522da458c4178860a47302ec01f52179882485c3275237884a2ad291acb7d145d425e0f1909693b30f344ec5233a3ce48c488f51e1a3c22b8a918c82f102948be4028a92a45b05fc85585b30ca548ae39c830d0e7d48a61c1839b1455489e4048aa6a44b1a548f5864f0ca214cc2988c410dae06f48b65223a43e1e0c910c8091559487e4048aa8a43b0abc049921b84c2084290cc383068d485e2768c4100ee01e432a8e2d242b006471b5213930605541df81faa4231eb4157873aa3d347a4905c179012147ee11b8354a3bb47ec90591dd0e3601dc2c191eb0caa3cc47168ffd0e71482e8fd87250a66381c3b8881d0f92482c26f85f31c12069421082dd1d4d250e7c48943241f2a6c906c4311501482e6208738a41320245575207a1561cea902c2b30e7d48060b78179240201ea901c64f23ee1952900cec3012147fe2128b98a3fb2a745508c4f155147ee652911ea3f344142f991f7839213ba8fac5010bfd479e32791e7188147ce59c8b4514c947c613582c5062947be55391a30dd147b6553842b157947ae75c864ea3d3004c0bf51e78c9e45b404c8d62a3cb109455e51e3a3c61e0c3be8b22a3c72c943c68b2a990b116464251e199162b9a8efca8f070629d28eec70f0e3613a28edcaf70cf22c428e0c805238147668bd82b50e761cfc8ebc5610f6547561c68b98a3a7214461151d194fe473e6258a44a39b202454e51cb86b60d541d480f0a38f2a7c7b5c80915d934c64228c2286b30ea41ac49439f122a845408a2d155e0e3c5ce44eb8396071c060809088cf160c39f43c188160d6a144c289103a103c20883dd1ed601ea144c46709d645ec1448d3709ca34c48bd8651238e456a144c46709d645ec1448943039e0f0400b91c509c234c640a91632395250e23384eb22f60a24211861d238a1c5427087110e1a34c48e389431342007c6ff916307da3a2c4d551c790b6004a8e2d1b9238a139a275c467051213ac69b91c7103a20548b68489239720dc23651c99012437a8b6c64f0ca23ae4277916ca38f45ec233448790ba121a896c37b13ba20241a38a6693bb0d1c53f44eb988244b427589dd0782193a4eecc4113ba19528e2c0791c6d13ae189873888cf13ac23351a5974246943275153802616ac8244467a2a6119a8e1cb2f15b62ccc5948e1b15f945d656d8a6316522bf48ba8a44a3832b5452e8b2315ee45d451f51bfa1be202470f51bd955e46ee4048b349def3bdc53f51b98b0612d427351b796262c3c5888a8d22ba295a8dac41306b5119e233911ea3672024550517589f63cca783cf0712b1119e8ba8466a3632b745648ae51c362ba28d7caa116fa28b28d6cab715662afc70d8ac2a3573e2455851a987de41ba8d3c8051581119e3f686510c9e071c6b1809b08cd46966b184b50129468e5d38a66a3432a641c18a7ea33f3084594519d954e2024590519b95422aa470d8a9ca3332aac5538c8b1559465e1dc8356a32b14c42c385dca327313c57d5191900a455656a915516454636009801ea3073c148c69183105620147368ae715821b94112918f98fa3a828c6c03716422bb45978b17158e1ba44f28ed3043a31845b780b30bd52d165a28a9706fa2b125a2cb391689462e8c5880506ca2a4a8c5c3651531121642a918b090a206a4eec017002627742764487890e1b7a8c5c8550fbd46260cf8a24a23f447c8b8c80922432014555511f9f0a2ac2277c0bd22e10dae298858709dd0a261448d37002a45ec1b584eba23e44121b5c2891a6e0054185806d06d61bc4108436ba2f6025c1b5801d003244140bf917100ee45b4274436b8512))) (q (q (ReplayFast.packedGroup 6 0xfb4208896300f62a642c68553255a116c22c90de80ab1c3c13386fb1812271481887710e1a015495580190466082c40a881d0fa61f243ea83ed082201ec2c68553255a108c1ee8651039e1abc3f786070c1a0f1c2f89169229146468c8880523b54ab61f5831502f60052955c70f04ce4a9e37d8c09047e0b9c40e52a38ac612e439c85b125114a8628684b8a52f194432781750aae01ea4c5c5f7131617c25accb5901291b6636d85390db13c3e0098f0ea0971e948254d3ba2f634ea878c44721e14a3e2f885f701d61902943c215049a082291bc55d012947962ae8016a3c30f941f4830b058146b600b817b0cad46568988b20a2b720148ad4e2f9c5e3b5a8c5caab100a2ac28c3ca5315ea2eac54451858816459a8c1ca5104a62a1a8bac043007e18428adc67915ed456654e8a4f15a62a144e18ab29c5b076c5a84267a50e099a6f6c6a30d4e005a64ed1ad1581317e56a8a5d14f2317c57342899bda38b2133c267096a193c13384b500360a2432a8f3122b514468f28aa68513099c25a865502ea456479882890a221aa400b903d0e3e1c84269807b081e0cac40d88331939144613384b50caa05d48ac917509a6144438f514794da088c528505d903a136482e45118f6a099c25a865502ea456460483771e6212a425d91750ada134c26c881d07da101c28890310d5e45dc3f7866d23e6460c511899913be2cbc5768b2114fe2b1c58b91471da6279410e88891f660d1a8c1d1f3100a29e44c68ac1152610c48c1918a8a2319b4351869323222b6c5948511162d45d613384b50caa05d4955515989b64aaa83bca9708622b1264ec2ad25460bb25a1cb4307120e3452643779e622d6c915801684cf4a1c13342f9993a2c82133c81d05f20ddc133463b92c6269a1bbc36f0b06419a1b7c65507be1cfa136c4e120cd099e133863b06de0be414483770cda3aac32a8f3104da1c6c40e8e1d07be1f243ea907d002a1a8c8c89076a0fb098418a507795b62ca4667c66d189e2bf2136c63b04da4a3c25d9145100a2c6c53c8865999e29721bbc2f906de0a241bb4267903a0a2417c826d06de18ec1bb8eab1e6219543d7872107be44ac3498691002a1fc413092a104cd18ee65282f9246e05d40bd836f003209b4947828909761c7c29985370fd60ddc33686a90d2a005415b83e307da103c83b807b03f6137c07987ed2222446c0a8918522b247848378a3f191628ea1bbd2b1256d0dbe17c91a51d5641244bf92a705f209b465291a51d5641244bf89450976322c00f426d85f24a3c25d86f1255a0064959870f0e1a015483e8771206220741f6840f08221db495b9011237203cc32a8f3107be0844123886501361a8c136863b06de0ddc8b4917490cb099c35783c7252e05648c3914b22924a7c4328a7915ce41bc51f5187966a29fc576906f148941f617c907d25721aa434a882f232a461a95cc64f256e358c158809b22a14ace17c92ad0de24acc895881d081e4adc34986910d2e099c3f852b78c9e19442c1817500f54ad6549843115814ace17c92ad05124acc918864ea56748dc0ba858300f64ac6158840f07c54ab617c91a51d5641244bf92ad207a4a9a956c2f9234a3aac824897f255a4a9a957c03f00820dec1c18379134d4ab617c91a5246e1a940be81751366007c4a3897f1c36253427092ab80f64aa6207881ca54f20144cf52a585620842951c28706294a8614883149dcb3b9454a529f957e10c4548529d95aa2c8c6108af6a5274a4c00f51c195ee201457e5175a38245d294dd24515114a6615e83eaa29b10048a652978c0e193a94ac35b02920d52949ce1b12fd4a463bd8cc8a30f00548c38e3906061f7a133c01504ce461a947cc0905f14a360bd86970ca5461e8c38014a517405404a92898e7248ac3d942f985f24a1e3fa8814a50b2a9c6678a4a9c43026c7105283a40617ca940c783175549fe54a8a491cf22a0a93ed203220a358c93dc09909dd49b69158b5b19d948365588b2914c62b1c4e18a98a3132afc2128a90a2cf0d6c1aa83bd01e137e64e187ed152d2fae4068ae68c13179c55a453194962aa45d58a8085f3459c17c911e8a232bb457e8beb0bcd139e910880914962a6c54084311d150be617c9167102a207429884bb0c121c3c27384e5237a205440e8bd510c22d6c28891891c120fb46fc916b90122a745548aad19ba2a826fccb3316522b6c57e8a7f24c22b1c27d8347018617cc291851f0c56291409684830f761c02304c815103a14c41f686f105121c9c3b887c910a6385439d858323720b74704876d015a067c0d286510be63e2454e8aa515522ac45338a9b1bf2186430483cf145a0de49068e129bf319b46278aa08a630fb425d86450a6614a429884e30e2a13843868e0917aa218492791bd0d66471c6fc922116f61e0c936916a96f74884726880914962a845338a9b0bce31cc8018325129e3a0c241906503ce2dec3344df99c9a471c511899915622ccc5948a6315fa29fc5638e790bd60d141928429084e032c10a848312a6074c6fc85fea4f31a44327527790122a9293ac62b206949ce0348a1d06f149c65998b2f1652298c8ae8a98a4df202455540bf817e00fa76bced7156149b6554842b157d49ae2188a9aa4d344bc59a526790122a7a932c0e90be52d6e2b08b5aa4c72a9433c8aa0a4c3) (ReplayFast.packedGroup 6 0x396a4aec9e7134a25743ac87290f6a3b4c1ca8f87111a24c43a986e50dce1f5c0659147997a0d1a324cc910eb2099c96d87290f6a19244ff897521e629b48a392f119e20e7c1a283cb0dd20fec2bd8ea0a1e71d6497946499fb21d6439487b51ca6490432490f2a5eb164438050f38f6a4bcc97b8bd11c9a29a47c382231f6633c2324d2e725ba394c5e888090e520e7c3248ed321e6108c97a52db8eb24b6a97bc85521c54bd69798a67223334ec6e79118a5e7382440e52e999e23e1c7d952e19226172296dc55b0bae1632879c80910564b2c3cb92cc9a770f941f1817525c10b4602a8de90e4a19b496d82d1243e1d6486282b5081e265c69d90f307d10b4633682d125d24bb64048a4aa5d31d6486282b5081e41e44cb8d3b07d205ec72d42d199220b441cf838d0ee24ba2168cc9105a24bb4978c77115694bb6570867915ba19b49768b9925df1fbc54352ed884610ac54f92e59b9e4312964c1e321521b142b986e485a31d6416880a3014a1dc460c89f685a34b9c96e8c910eb214543da92c904421ba426282d125da19e433e867f112a240c28292e4a5db1dc455d42d1936e4b745e887290c92404c16892ed14e54b26648851525923f664048fd8a5db10ac6048aa4a5bf1d6c13392dea5d7172436252e995762a0c33c92d38fde2ada964d2e725ba2f4433c867d0cfe4b249698894a5cf09443cc8702a5cb208c38052e38afa1b92970c2b500f54b7e3ad92d6a5bb00ec01c8706a5b719b402a8de916322964648912925b22a9c3b88abd13861fbc54752d98eb2431415a840f16ce41e44a28dc9132e412c1f481c700294b5e2ad858ca5ab05a45f752d392064b1a6f4cde9100a42cc3e6880918122aaa968c6270be14b3e25d8ceb04cd4b365bb8bbb1d7e2d425c5c2db17154b2e80989b685a30e7c33f867d105210cc79e92c9112a26dc11082d105ae21f414089c900954b2633f8eeea58f002412685050e0d463e75290e183c21b12826c85321c116662cc8be6895f12bc2a44fd18b16099a617c85f03ea30ba6f4c0550f6a201450b89d3131a2c6c5918a7914ba33c411183990e86099c374904d0af62b9c3248ac110aa3ecc7518de915553ece1cc87531262223406983488c93088c1cc86e919e215ec3248fb30f2e3f4421a9013231d3f461cc8891125a3e1c3a94fb384460e6437484c519e23cf41e58fd11f660d22826c5f7103a030c82652c181a60fec1a652bf837a066c0fb52b38bee18bc733516b91fa133a611c6130be1139e1cf83a1144d0f1e554878d155501562738fc7078e308c42b916b0ebe015437d8b7b235608e411792c51c6d45ae88f84e7078e1dc45998b29165e1dec6118857162e01543a18bdb02ea26fc93887150f7e171456d43c789ce2cd47e38ac7078e1d7c02a86fb1562084c5bd8c6d14fd2f7e07285f6878f139c5ef871515b62ca459783c716661dec8e1911f09ce01543a18bdb0f7e05d42e286510d222c5a5efc4e7158e0f1c5998a63064a2ca4597877b0f821d0c9594b7ba58237fa273cbdf24123f1c95f875f0df60f1c5ef84e70e2a08bc11c8e370ab637fc40a916310c2156c03d819f0ca21a448b544e79f8e4afc3af86fb078e2f7c39384e716f6271439f92c58ab6458a5bdc4171bfd139e109875f0c8a20741f682e7102a21843598f8d258239344e2823f2442471c273873b0e7e08043bc85610fde1ecc5bd82ef00523d944048aa914ce2a6c550834d129e032c961c9530e014b06173875f046a38242ad8e36a57f2f7c88f52bd96562c4474087bea31720248c54bdf80aa2f6c0ba83c70ebe1d0c95e871517bd4a76402929c97bf44e48f1880516562b543df85c5107630845ef8af6a57b01545ed8175078e1d7c3a191e3257626fc40291a71656332452e52bba3c6201452e8a9325732eac59143c79f8e1da402a83c725721bec11e82351c6e37fc2ad8e08a5731da4959c055223d0f1e3b480551f8e447c3b486fb078e2052958c6910c3618425a4c62f1691369611d8da50df54aae088803ea3b7476c03d52a7a3aa2c92945ca6b07062a12939ca6d07062a1a91bc0ed0bed476e0b98650a327031449c507787320e8c5144fc78dda099a65dc40521c92d5e3c18e548807100c5ab4b5fa0ee2cd23efd23716bd1e9e3d387de80ab099c02a86fb181220541e392a3197637fc208807b0ab641249454cbb85ce37fa1e3c70f0f92271439d4055878e2cd402a82670df6084c6048a7f1f8e1c548e187ef103a32ec54c4fc7878e2cd413386fb14c6302453f83990c1b084c68e43c780aa099c37d83c7164e3f1c38a822f04722b6440a912b103a104403d860d13422e84336869123253f1e1e38b2d164e099c37d80550f5e1c9c8958a611812271440a881d10ae1044207833d00f608fc6a285d504162a5c2c68553255a18ee22d845900290f1e13386fb1812084c02a91e3078e08bc11c828705262054895881d07da104403d860d0c76108c1ee86510cda20aa31dc63b174219b434887f106f203d4300894b900a2bda31dc0950122024c4a592730c75183694b85570d963f1a1e3c2670df6302402a87af0e4e2714953823304162054895881d10ae0fb4208833d00f617542c68553255a108c40291a716563a2c52e40558e1e099c37d82131812271402a8a7f166a4aac119820b102a20743e987c90faa)) (q (ReplayFast.packedGroup 6 0x3a5c267407380aa02ec880807305da46aa039c0bb158e015459a872522022c5c531839f15da2c8459492cf1332288c3da83cf14fe45141118cf10af601cc39491131f66108c9654073966a298c1cf8d4300e5444e96d9118a203298c59091010ee22b1a880d04d14fe214c4ea8fc51561333e3488ccea10b215440d84a703de2fd2199c771066541f6203911e9ffb18bc81a4fd7873629127dfc241041a4212199c0bb00aa2c848258ffd07da2cd483e8a7f24c23efc1a38a6301864b3c2fb871b15b6266451187b515da447c3948c91162e3f5c3318332a0fb3ff4176c2ed223d3ff682580bb00aa2ca47fe904b0822103c74d80bb1742267c833876f04ce103402a86511316193c23583df07ba05ec39285530f921f5483e90de9ffb419c3b78411081e3a6c5d0899f235a2cd42069261158e3ff48188b16a15f31845bb8891122a076c9754fd795da2ac45638a7f07de3f5a825c8190f9a20727feca7f16422cbc4f289df1332288c5768ca900e619946308d430e362b6c2658bb5043a17ac065864f16de151c9854d4394fe2c84531914504464112039cb2f164232a453f89e513be266451187b500e50f3e60487cd1f8901ce5c78b9b15b61c6c5319145044644342628d43258231845bb807311fe2dbc48a83cf0cf64b1a6a1c78f0e02166c6a14fd794fe49845cd834515b6088c38d8a628f9f1f3c97c8bf48eb705d432a85ab0eb60f926f6c30b07c936c615683e29ac3206467cce07102a2fd46b0819f22011b2636481f5215d1f2e00b8fd68bbb0064078422b876608dc14b40bb8456452c02a822b01761774898911f0e361f2c3b88fc50f9a099c604881d07da20145608a790fa70e5475747cb8f6a19b4242880517a2285c5739155176a310c34882d50f9517761158055226208ac2ee911e8f972c447478753173624c4332888c8bbb015405d871b04562e842ee86510c9e11ac81881751d721f342f885f7181203bc30c91908bbb1c6c3da8485206220145e88a1716222b9c5da8c4305aa177433286631d411776242880517362b9a2ecc87b25fd12164028ad487c31314801422b84560f8490442ed8eb2099c9798d590fa64b5a115d04b0176015411582ed244e0f863ac82671cb601dc03c92d70f96444a176c71b05da2b4c90f898914261d6413387290f6a30242ec8a77161e4c5c5728771103a2afc2fb83ed072a37ba176c75904ce0bb43b8881d102a17dc1f687d3034a4b5c979807b081e2f1c4048eaf072a2a6a176c7290e3609c43da82ed101225a41f042ed8eb2099c2ec92dd2482121492186a719f20bb42ee87a51ffa37b44d742ed80ee156c1769049135d177639c8563135e454c15d906720f112162ec8fd917a21ca43da8e530666121441584230bba1f2470345dda232373c03b9112890b1de43cb87991b621d6460487b522321ce40e785610ac633e42ee848525b10cce5cd8c43176a199419952d9839e29ac988894d15663e1c63e915316ee116446e8b51150a0ca464145d98eb2214c2ec9067103508ae82580bb00aa4b6438d93190e521ed46488bd1248220247ec822b153a2a7c98bc4cb18862ed4747931684571c6c98c822aa097015405d904b0cda4b6696c9226a6370fbc1ca847ca09719b482593198eb2099c328864f103a187440a85f70ab61f243d89201081e13ba825c71b0eb2099c8259319192244fa98cc7290e361ed45e88c91262a4c4c4118fd918422b742658bb51886394c98bd00306654c565658679159d412e33687592096194432785f10bee156c30c92f31ccd412e33687290f6a2f44115880907c32a7454f89f309962ed45cd8c43200615f4199c2d51d4108ae3ac904b218a103c19982b504560f8483c89aea627029c0508a0309f61492988ca6b072a4a2c559930f888e4c362028d3aa61713d425852df8b3a16546ab45d98bb24b7a984c1eb09dd4c1e20491faa60b1cd412e5303846e449a980c0950acd33e64cb8cf90029436e00e90da99f31e9490342ed8ac612e467c8c44845708ac15982eca5ff012429352fd877e07d425352fba2ea03744af52f983461b6a8d6c55b202942168428d2ca097158c4cb904b235942162ad873e9a5b34b403d43e185da41e4109822b176a253205dc0bb07c21d648a54de99c1220621f0c0bb07c2452a6a1ced30e7b1af45bb8591122a0f3a1f0c7710176482402a87250176099c96d92f314fa0f8439e9119039e11644cb8f0e87c302ec02a872504ce4b6c9798a7d0e7a0f8488c473d94c22b145938a9716be350a1f0c45b08b23c3c2b087a307c21cf265cc06716ee246c65c4d378f2e421265ccb510b9232e24a1c26906f11d6e224844b1e1d0f3e5a885c903b61b02168c563254102ee02a87251bd20b443ad87710eb2381c133881d25e617c47bc85f710a618bc73381a5079e3b243288f1500f6006405d86af1c42103c69b826906f2250a97bca6719e2292a0d0c1a10be54bc60258280a5d3102c69d475b8eb6156c879c5d709be1632324c0a3014a1202168cde90e52015439287b505a2284c4c48a5b16322b943ac826725b619245878e5321e629dc111839925d119263ac8853209a206c53b83ed1f7d0b4616880551bd21c943ac826725b619244048aa71cb7419c4aec759103919263ac826725b632443248a5114ae394c8798a4712ba1dc452649a58026) (ReplayFast.packedGroup 6 0x2a41df80310a7218bc299862315ca44fc57a860101ea408c3a1876516c606240f78de1018606742f589cf142620243738aa90fae32ec0828a90806302a458783bf009e36d489f8af5259e180407a85ff02ae13c40e980309b6b02a41df804f19b22f863b28b6303de05640ab80e9033a2f847cb4cd9877e013c40e840717aa106c2ad8655240628940aa46cb80aa01cc3908039077e1c7c02786cb19b21d0c7ad8db499b3336401c907d103948fe4028b1099b31b2c02a80730e421c7c01c83bf009e336429c853317f2091c6da87432047207496b8bd49b6b1e0c6da86e699b30154039871f00723364365805500e61c8438f804f103a1d0c8c54f978bc219543288c4120451b2e02a80730e421c7c01c828d22f21b2c66ccbd5005a156c133858d1773173494446cb9322286c05486cb1772188c89e8af90c021c042808503101203d45568703048e2e248788a9497731b2c0548b13077e013c40e876516c607bc0ac8157033a03d496787011b5613c457c853d17c21782365c0a9162629ec4eb899114361e5c3cc86cb0c5e188c5748af91ca636ac40e874316c61b9c3728189044a1f5c5bb810316a11b2e0548b1314f60efc027881d16c607bc0ab80f51b562be466c88250faa2a52054c3bf009e215c0fa863518621b647cb86930d2e3c5c80e8a1c80731b2c8a586cb227201cc5dc886101520fb402a87210e3e0a34365917923c6013c91f874305d63664210807b175e162c8248d270dce262c013821d044a469c1ca918b0e061efc31180390886029c5fe880515ee16445888ae7129e3bba91fc073177232fa8ebc62f0be12ee6365913900aa01cc38f863501521c843659179009e475c3a28bb9101217548338aaa815301cc91f80a8a49f2c445738af70cf224744a78ed3105610cc7b1523f8d96207489c874300e61b2c8eb91789b5f098c14b46cb80aa01cc38f8daf0d9648fc4309209171a205291fd23f171a482291fc2671f66481683392089b5f1b2c91f920525821d0c5c6921f00aa01cc38f87211a121e0c027918b0a721f045fc924f1b5d4b060399205197d493e3c1804f07622ee4404862315362a945408aa1248719e472a5205a47e1b2c9218743171a4812921c05500e61c7c31a923f0d961c84027828d04ce3ecc833921f248610840f881a502b205441d880f510122a6c53391751501490e3c182e305ce2f447b28bf917fa091c2788297249e0ec44048a9b14ce2a845408d370a0210c45c487d4a47f1b2c02a80730e3e4b3c91f88612486205291fd23f24872e34910523f9f66487683392208d9701cc36580a8a2eb10c43ea46cb851a0154039871f0e4245d48a9881d0e861b2c902d21f23af0154039871f0c6a1c84027918b8f061efc2da8bb88d971d0c0f88075031201dc31a804f02ea43140d3866d0d221a4c34b80c301d220643658d3b06f60ec45dc8a91157e29dc572929f15ea40bc1a4822520da17a410f86e50af23a7a5dcc783259e2ee269dc1571e2e287422c8d3aa2eb29ec8a9881d0e861b9c3728225244207c40c4899114361acc3228175034e030c0748ae9099a33e42f4515396c62072844cabf072a29da6f9d13f1055353e6ac8861222645124afc41712bd0a36146841700aa01cc390895f87664222392c1751be634b2146c0731a9e0154039871f0e4a01540398721051a257c206911e92bf20743a18d990dce084c8c582eda24e00640be8fe6851b015417680730e421c7c4af914500ee4bcc3a18fd11a12038620f925f247e19b430e807725e6107c1aa835b051a03840ce89570ca61cdc1084fd180ee4bcc03a91191a5a431418582bd0d261a5c721495f877242247048fd11c121754206804f0c6a14f48a9858d0e863424901895ea2a7154c2ab8512a28b2d8c1339101a2022072889c6350772039c0f88df6a203356470488131f67175496b4ec3903a465c0738b6285db0154039871f0e420bb40398d4f90c23564608911e970f178429e42ed8d221944176927525a214a495887ef013d0bb6348865124f231041768b8705a21fbc04f92b1100a13c45fe8b2285a3186c348865124f20b442ad8e0925e61d9c5b187b102e60d6c1169174970f45e42ad8e0925e61d0c3b386e70f622e1a176c6910ca249e41dc82ed223e1034604817506aa161411b807a85db0ee430d86910ca249e42ad8e0905da1ec48cb4d438ab6195267cc067199f248c33447d587060d923e6c2bd04211c9696792d0879f0e545144333901228b2176c23705a24bec7f88019240a3b0c90e91d6817705d489340738ee202ec59a82ed20960fb467c87cd04ce01cc53f92611d5d01ce176904b19f21f3413385f710a61f54039871b066602ec1e7835117be4bcc94780eb069e480c35186a700a60a5c2ab90df04c20102176c0bb158e01cc38d8adb04e20ccc336805516422ca44ef899914462bb42658ccf162e2ed46218ed31d1e0b54630888910fa0bb453f821d0bd6032c0688d4e85db015405d8b21165201cc38d8adb15da0ccc6678b1718861ed43368e8f176a0b544cc8a23158e3b4c44689310ea61ca41e7911e80e71dc405d8055166a0ccc3929101162e1454531866d16422ca44ef8a23158e0e7c96780730bc617dc8258f790be2030c1f68afd0c5e29140f1897313923cac3618135025e06d417a827904ee1ba43818e890b2a)))) (q (q (q (ReplayFast.packedGroup 6 0x277c5118d5914fe498496788150e862d8c5dc86e70dca062455883ef13ba030c07085f715d9038606587d6815301540188b21165201cc5998b3513be2664511871f0e42191435980e10152215c6018a451b6629fc57e839b259e4b4457680d1189613cc01582d1165e1d143bd8cfd16e214dc3e0819905e63f2c4a942d18d66191469d874316c6062429b40e18d6601540188b21165201cc59989df14461c7c28a872104e22b1c0708b2f0e8a1dec16882ed14fe1b9c64587030f7e08742b987c119fa0c74255875a85db2cbc5998b2105da4b4425d8c8a85db447c6cc8b2116662cbc3a2840d0dce084c17642d1965e1dec3a28ac70d66277c511851504ce4b4457682d114fe1b9c64587030f7e087426684c50f8233f418e875b8b22171c48988c911fe224412e821f0a090b46604911e81c300c45638055164201cc59a89df1332288c38f86450e521d6c3a18b630312038453f92610dce089496786e525a22bb414684cd0196019c1a383ef112d038602a80730e3e00c459a875b16c61d0c59087211a9e3f44373821301c24b3c168492395620fbc4ee475b96662b1c1338fb325e629fc93092d115da1acc59089df1332288c322875b15620fbc6368ebd1f0e2774065828d0fae1d3c03389230cd2179a6f7c1ad03cd36d660e8d8a80bb206440a840d1c12162c2c292030bed00c602a803100ba44c266cc2cf059a258a02ec03100aa01cc58c8b1d0f0601743b3876519b220ac404842322322a9a66cc66d218a489a02ec05500e61c8438f8031163e0174404912b154d017602e9130999f175429e405d80ba29d46678cd9157a215c69d8bb9244d34ee42b82671f66438a66cca3b07362c6458e878310122a9c3ad874316c61d9c5c68bb90f8205d4862866d0d9e20ac0d384751bdd333e58e8b190f06013c31a80a9157a2024553875b0eca2d8c3b38b8d03e2431433686910d261a5c72a8d3b07622a3a3adc2671f66421a02ed1451fa2489a018c05d0062452a01cc5470ca900c602e8073006200e45b18767199e00b4904875b2189333e430920917732e3440c4373a2c60bd62ad9202851b1b9c3eb86e480630174593807316621e0c1468a7d0062015438f82f516c60dcc31385f325a2399c07184d50ca22684336880910562abc211929886e72d8c0c487430d66290c50f89950c8a2bac1b9835315890dce37284cd07260344625845d19f10bd602e807300aa1c7c1338fb3240a207202ec05d22720a3402e8a77006228f40398b2500aa1c7c5dc874316c606241b98b0f19c2333c5728db50f824b3c66c8f7905ea37ca6dac05d00e62ee402a871f051a00c453b8a3d164a0dcc3a18b0f19c2333c5728b6303121e2c66cca77161e33844c489cf0dce4b3c37282251ef217dc89f8e670ca23c5435781a91ec63ca474f4ccf961e1d9c5b1839b164a26244e78a1301a200ac4048aa9171a05d440c90c510c219b48728a91205e423c8378ce905a63bb21b9cb63031229dc4c489cf14261d0c32286b30a6e2b9431385f325a2399c07184bb09aa194432a921f0dd6251c348873704260dcc94c45378dce1b941128cce80bb015403987210e3e1454146803117721d0c138853723c6349c8bc8cd90bc636d402e880500c628fc3728bfd0736077c06684ab026a133c0268883910623f266cd1e304e236d402e8cd90cca3762472ce670be501767ad806100ae017403186e70dca1f043df92dd17fa2fe410e82f30b22171c25589131236232447f889111ca09742828327071210bc691453780aa01cc390871f0a2a0a345dc874304e22d8c0c485371f2a36d63c18f5b17a21b9c3728f650f821efc73992dd17fa2fe410e822505e616f4033888d095623f448488cf099e14146da825c9f2b3e5403980550e3e1c84138828d00622ee43a18b63031214dc96786e51f2e17dc7bc8e67034a194478a86550d5e1cdc81d92209f2f1d0c52086e7044a0e6c4eb899114362d8c0c48ae9244213343eb83d1171a22347e5881911d6218423983fc9f2b01cc02a871f0e4209c41468bb90e862d8c0c485370a2a1acc7ca8f5b8f062f4437386e51eca1efc5fe82250ae63d6a7cac6b30c8a286c4c889d7259e1b9c37292d1044a2ba4667c4cd0fae019c6678b8e8a6f29ec77889eb12c214dc53986e70f823ac45fc82cd0fba437229bc96113d614543598f9514da189c968853723153e5637386e50f821efc5fe84cd059a3d6e2c88f94977300c4146805500e61c7c1338039177244ac88f4bb9a5a2349c40e83ed177241bc6ec4cd99a4e2ee46258dd89773201451f403984ce0154039871f0072156c5dc92d680730154039871f051a00c4133916300723ecc65f4039997e4b4440e83ed20ce00e265dc8571b652f86533839b145900e64049224806300c401c914a8d970c24107826e807300c4039828d14fa287c4ed80550e421c7c01c80a9162a1b2c57d8be10e861d945b1818919b218bc5758809155e05d465d8a970dca36d637387d7020a36aa66cc03900621b2c5f08b6303de1d9c3a18afb00aa01cc390871f015244bc1df804f02ae20242ff8aaf0dca13c486284bb0a7a16940e686ae97c3015403987210e3e02a4404912b155d1b2e02a80730e421c7c01c80a9077e013c3118be100aa01cc38f86230e42336401c403180aa01cc390871f00720a343658a772272) (ReplayFast.packedGroup 6 0x47ce5528a9b15022a846a38a2c9c0300a458d8b23142e274c5738ac115ee2a4c2628e009fa300a455389b115522ab44f98aa5153e2aac5408aa10e8a13143bd8cd50a722dc45e18eef171219ec300434381521c8413882610e3e00c48f3846b0ca221140ad8c370fda47cc3f592c707da20743a18fd1154e299c5408aa125821b9c1a1810501714b1e8f98fd1153e299c8cc92c7259717941a34fd1901a33045608a93084a3f42960caa713622ab44f98a9f1556299c54d87452581348e57289bd13fe2b746918a86a58f2a9c4d88aad13e62a7c5558a6715361d145c792c198fa0a320c8ca751432064453d426181520984390875f1f8e1bec5bd89c50e7e4ace2ad92339bfe1944173819f00f545165548aad14962a6c192914484c300c41308fc70ebe3ad469886fb047637fc2109205833e1942130c03104c245ee421846a84c300c4130916f905a11aa61bd2b30be126b64168d5884c300c413089a3908a35da408cd0725e51cde2bc92e28c13022c2128f9e84c300c413891ef0c12194430e8b610c9e156c9798b630e6e05bc0b98957002a09848b7460980620ddc054871f0a2a1ca44108645102247cc3f5864f0ac2156c2b186510c1205bc8bd460982b61ca43048a691e3229941778425134518260ad8bcd0e5220843228609225a47741e983d71d7a0d1c90b80cb135a10942888abf136a27dc0459205186d26b654789ad13de3e7c14692058e86412a304cbcd1fa22af455f89b513ee2a0c55a8abb156e022c3048f8706ca2f0c1778ea524653f461f7931b13460bc41ec4609957a2afc4da89f71506182455a49a3979a19249029005134629d453b89a914e629b45378a651ca62f0c8318fd106c948ce0838b5093474014324931b07de11fc1a383d9031e081415488d711aa234444688c311b608a4194874f0dca13342618ae5137a2b747008a868c132adc3048bc3134548163248c6d14ea29dc4d48a6d14de29943748bc3098a368a8f7c7ed0061462e11b925e90232a9c4b489f3154a2a7c5338a9b10220e547298f8718fa21d21bbc65106ee1874327816f0ab645ee5b19200a2db22ec0f3514ba0961942701c7ab1c054516525902915013ad611c8eb48a6314c45548aad0ef62aaa825d2072496024a3b0c7612095057e0af8b50a25f14045c4415f82be1d4437382cd0f81438e0689042934713144d18383068a0f4c69150b186621272857d233164d35864208d60815302a4018908f8ed2329283ec1b70d19412e8bd873b01561bea054c031207a02a281dd023179502a605480312172408e3ac8ca481531dc40544fd794264c4c4fd4fd1820e221a7d9cb891f2b1fb45474f5b802a005c4a240a9806240f40544f299eb62b426f9cb890e0d34ee55e8b0d15e62a3c6a38a3a931f34ec57b43738fd600c2054c03106e602a434a846a815300c41b980a91f2a145438d8df30cda1a946b087b51e523ecc7269241154e25a44d88aa915562a6c5528aa1153e263c5258a6723de3b4c6548bc30e9a44341ed85e5215d3ece7d9880d16353ece4068a79158229747cbc22318d93e5601880a90fd637cc3368eed9dda45527adcb19189e2bca794cca52162412a776c80d23f937ce1b9846a9b7b2c645688c2115e536ce5728dbd15b9367e8f285669a772b045888a3f1a8e2a4a054c7590151277622f8d5d0125263e97b8aa686ef45b4168c2d10ca10dce420803085a313bc2fb415d8ac60dda054cca5006101ce3f68a8680ab044c01f403180e600c4599805516422ca439082710e3e02a458b815d08e60dcc5978d3b15da0b444ee8d991b3e322c25d85f71cce03bc78a86550036263a6cfc62f1a9f17c425d917e93bb00c41688a7f00aa01cc3908271165202a458b815d08e60dcc69d8aed166a1c7c133881d0be217dc1f6862f01863f5c4ee4d3b96662cbc3bd8b210e8a277c4cc8a231a1a14e48bf87c116e2131416683270406236c46e8b6f11823a945c7822686e70574239803101522c5c02a8b21165201cc59989df1332288c38f85150e4209c4322872905a229fc1b9874316c6062461b8aed1a221b9c1128539259e3de42fb8e670ca23c5435781a91ec61efc3e387851b3d34460748c4c986f1b9c10e82250dca0a3426684c516ee019c46588dd1202225c29c83270f821f1c3c28f6302c62fbc08181010a0a30da4b7c04f077e188c8b445398f0e1c0c17987c086e70574054807304ce14e42fb912b06e514e601882d114fe2cd45768539148a03441cd896e8a730b440ae805500e61c7c3908d77077e013c1339163103a01dc96b84990a7234424b7ccbd13b91cb63968b6e92bf0d2437185ea8eb7095c38142ed92de18020f2c7870f6e07945a842d182ba00c402a8b2100e6257c390415d806202a458b805516422ca40398b33166a277c511871f0a2a1c841388ac710c20b4459787450ef6057453f926119161b9c38187bf0976084c10e8225048e16d42e185bd0f8233f418b831d09e212ac1768aed099e3de447a8afd09e72324448821f04b90bb64ef8999144614541388eef16da291402782970a7a0ec43118a99043e2bf20aecb33165e1dec590874513be2664511833f00ba2bb4686917f19521f043df8cfd16e2131418e83230b7a080c11388bf118a232447f8b6f1122223412e850502ba0754217867b020e06ea168cac71642)) (q (ReplayFast.packedGroup 6 0xe546d585ff1da6140c9a889b113e625a43949337154e183437b5337a66e3e1c00281031d9d4d46219879910553ba63918cc120461d643da820523763dac9a993511dd14d4e4048ac6a6a33bec39483ef072a31b45e483471d7a084c06586f71012277c5119337164133063918cc112d227cc5548aaf153e26c45528aa115362aac5338395100a2ac442087ed150231f410f934f266a2a9a9a7ce531f0e2f0c630889126831e44929c25b0e0533065f59253058633045e583ef072a0d1c63e80cb1ae22f243da8f99101a447c50b9337211e2c6a5e5c72317954cde72993139f0e3a841464723a6261f9c39153118ebe1bd498886f68e474cdc3918d531f3a48843f4880915522a945508a9b15021e0c921533d87de2cda391c7e5266e3e741028723269a4cf410293370e464d347ce92c326814d363af8b7b0ded4d063f28a45266e2bf46a987e91c6f2b1c5588c9715311c8e3f293371aa63e7410291ab26824d2c391875f1c6d1c8e3f28f9d040a4cdc6a9934126961c8c594534ba5861d7c37a86f72693138491952c38c72193c50892c280df13c4037525ba4b62a429a3cadd156a28cc64b8a86a68b4d0c40e819f08414d0e2c28776a6832bb499f8ab0a67b2bb499e8b32a67f291453f9323158d4cf65908afd16522c5c99dd32715b54ce63a288929f3b3e7499bc7e5223d4cd63b48814a6673f9411d82a1053a0cb41375331951a270c52b532f8476497a7f2c2351fc94cb631b83c510054ca63a187bea6470fbc7d8531790122bf271bc6f50dee46e411c822f1c6d4c468dc92f7a45602ac39f52db945e10945154c97870e325a961cc410a7612dc2d48512a40b13c42da853a99c7084c67140f1817a0674078465392a617fa102c2050ca635a43ff85f30ca217c40ce826716c649f28f4caa9176320345914885957a2a0c5268253044609f23e7d2db15591c5e53a874514f1194e10287e5040a194c38b884f103220549028bda8e2f081432987e70e171c2c38987110e2e4bdc98b91ab0f063e2499147178fea1b6640c8c3d1c11194e10291e90e2e213c40c88150f9e0bac4428d8f08421ddc0cf81a30ca61b6c2b086d90bbd221640c8bb117a91c5e10287e7040a1c5c38e871922de1c8e99492f68e2f4b0c8f482050e461c5c4429317223e354c9884885910a2c92391c72322dd4c964288d77223d4c666108af0a62f3e245545313909e11aa442c2050e461c5c97b4723840a1c8c42688851f6e1f3c40a4885a3d246ac7c48aa1153a221455251e9840a4c9498c93130e3a47a48b782f9a62e0be2989d31322dd4cae4048b28a64b213c40c88151c12161432742f9a64a0be298bd3171ab2213c994d19d264b4c9457e8adb15da2c5c993c4fb14414c963c1880926472a846108a9ca5af4b5c97953218f062acc6108ab6a63f21446015313a626447a98ecaf71b562c4298cc205262f42cc97b5313840a42cc6a992f70fd24c4697d8ab114964a04540530b962e295c9408a8ca5f7202490650b3909a42ca97ccefb14cd4bde9108b32a5d70c3c13752e3963a1e0c59051cfa39e2bb25c3c043012a2e1a967d1e30ef62cba961c7e904094ace31485f0a31b00548c6520b90122cca8f7c4cb15b547a63f382049eb7004c7ad4c99842632628b7d21f16513ad61aa8213176939b610580409bf3078c09a49ad9cda2c82162c37f14f9081610282c521710dce593877b18422bea162c2c51f8e08145578b27006234c456283731bf229821b9c75f0df63ad411792b31c6d0b1610290b9058a268c01842c5840a42e41628031135a0dca825c61d241619421b9c205058a00c459380a916620dcc57d8aaf158a29f41f787ad0f563c3c0d48779143e265430e865102f2268410087ed152e2d1421282cb25860c7423e42c5840a2abc1628bca918f17a4377c0d301c10dde4638226858b00c44d182c4859704141b242c58062193c2ad865116c218740548721040a11ac1658b63102605cc4d082c5033a08b41ad42c5840a00c43a18ac5155e1fb41bb8aeb163e287c4ed8a7d168a0fbc16292cb0dc90b162f480cb05890b2e900904b1e1d0b162f480d305190816018916f04090b0e4068ac084d729e46368ac084c3203452e4205806202a4130917b059634c47e3846b0ca2193c10291ef058620c43778813033e107470486fb067a3a6c2a9823504d60b1418a91e88ddf20745ed86ef259d4b6e5928ac3152a270c52f51f196462b0454989c314b90b0e327865108d634c47e3883125b201dc03a819f02de05cc19e881d0dde47c42b3809b0fbe0b0c8a851f1803a47c48f252d997b6207437d82e708410816018865102b602a4130917b05960dcc2358d311f8e1b8413887150fda081411d86fb17b6204c967c19d06b54b1e549924995ee2e7451f42f19622078c51f4205993a45cc924842504090aa611d8872840b45cc88e8c9d072a0fbc636931b200a0f64406820505e208a415488d1117d479e422846aa31710748c54e019586343455e4343954e343455642cb81521c8413882610e3e00c41a1833f18b6193c3f587ed0a8e479c1658e01101a3f46560838915253806165880d16362cac5918a17131a2c445738ac11526380421290031ca60d8c12c921485972a9c5548aad15561d146458d0d0ef63f441658732a3cf479c2fb8ffd01864b06860898f101a) (ReplayFast.packedGroup 6 0x3e6471b87e50fe603841e886450a9240ec85786790f063b4c9208e29130228344ac50ed8f7e1ad462550af948a283407f82488a933e649258f650a9219e44028ed3131a38a22a4d24b1eca3ac47cc8999165e1d142a450559f8e1f9471b905514be0e44589913d1da6286c4c88b33100a404467890131d4215dc2be891ca0ab38dc3f28fc7162644f47698b33100a2cac89b8e370fca44f45928b3326a2275c4c88b130a2a40444158797207629040f18e131e560fe465c503b8e3a4dfc9a550118fd23b927e3ce370fca2b745728ae115da2ba43c186791f3a2ad27d8c43106fa445a7cece550fd22a1a7b5c31d0f812e467698e288a931f043df8323063a16f45c8867b1da617fc44680670a02235c48885490e66081c3814b919e863d8a4eec9dd02fa2e424eec7ad057627742b1874089e71c043818f570a0613cc47a4f5798421c047588501099d38a62ff85031dbe4d444a788911c52318271bc7f301c221347e24bb1a0e631823f0c6ef06891c8e31b8f1685f30be43918a6685f30be4391c7230d2a213c6ac911e85f31c8c34a8efa81c30be455791bb01c20be43f08aae81c30be455780e123752d5e3af8b7b269a18367e386fa86070a8414e830304dd038617c80e114fa2abc57d880d165a2d5c33687ed158a2abc30690af14c118365628aaf152e18341dc870b992e290a306ca97158a2abc3858c970c1a290a5abc7ed05f22bec0708a7d155e2c9c6278ad9101a2cb46ac8ac5152e2df452190af14c22d5c35486ab10662ec406e80e716c6481c0ae89a097630ee4761841f1c1240442ad8de1222219525abcb7d14860ee45be8a430e1618360738b630c1a2072385c3570c1b374470442f981c20be498f8a670fca3bea17cc0e105f22aa49958aa914ee20fc6ac8bb085f3038417c8a670fd22a6c391866d150242cc55687e516ae2ac217cc7e90fca4c5c17c87e525f50be6070860d0fca3bec17c83bb0e463884385823b1fca09bc14c897706a90be607087230c1a1f9477d920b05f24dfc4048e37148934565c48b708c1b1f948598efa81c318341448aaf01c21a548dd40e185122abc9b680e08fc321144068d77165903861448aaf0c1a46ec070880d165a1d7c91846c9843e3be42ff825912a5124e1d890ec81c30a245758b15155e2b143068645237640ec3368ed3101a03843f68b44890f2c843af8b2e878f05cc0d342898c1a3e7434a916f0c1a3e7434a866d090e2a84558849310ba474c6a98d150ee241541e382eb17aa30849a1858b0b120a2454e4493867e213c40a881905d610840d18493189e2a72249c743109e2ac43198fb10dbe2ab42da8f56890f18347ce86950d264c943f042898d2618cc36f84870926200c38e86c90caa144c00d82888fc3213c40a881905d60fb419f8d8f0842068c9be8f6b2706177c36f863710121f829c1c84f0c66202488f8ac70ebe2c844ea8a630e3a36229bec84f102a3fde3ac911e9f6318cc7fb4d89815e200a3f0cac71f622912055c75f179602ac39d47db8fc236243ed4f9d9f3a2aa43f2932a9f3b4df47ce51219562354c890537d8fca4c9299fc013002e4df27cec60d0cda3e7499f8aad15361f9455887e90f0639545405381820e4dee49f8b50a67f18349bd866d067e1f947c4933f26fe4c5c4048c4f15b54dfe31c804f0e3a391435781cd0386370299fc33f10124cfa99cc77b267125360098017002a25329bec015135d4dee3f28f6aa6f3213499a5377971e0a329bac5890bc14dce198823926d1183630687232412166459a52cf89c201ea6fec6350bb637f2306c723155e4db430652cd9ca61d8c87acb771d4a3d023b1c7510ec518363918aaf067e1832701c04f1c051b360bc86cca02f028c80b4ee1839e43d220ac4151dc1492e3da92ce987b215c82a8c3d17a9445e1b28107020a445a657cf25195d2db61c98b6ca42719249664cb99cca32e2691c9751a451c96392807a9c0718bc9094b87807a2e1a366ce0324951b2636686c8a3f347e42f850178046405a87ac09721e9390e00a8e42998719646615371872a21fa4eec7ad13b908ae198822aa03b0eb480e4e2f87a238ba2ccc69522f515be2b78598968b0cfc5a2536f874a30b2884c69b2211157e04d855e97cf15bc5f34fdb837a3f6a4bdc4b512f54db64068b2d1012268c59a536b96ee31845a8875b16dd4da61df89f4a6cf31847678b6f0cf647d29b2ce7309a13bbe3a880051e1a179433d81e51dde109c18e93638f8a1ae42405361859a0b5443486b90f8d4d7e7688895043621aa75fc4291d7d35c66368213072a3b041f7834701a6032c4e08a0312f24d546468af3179635c2646cf87051a08743a78ecf18c21e146468b6e9b8b028c052848297971d7c37b460d8c1a1c8c1028aeb162a29f456291bb17964d7c7a18dc4a6bf29f43f68b44a6bb19ec9adc1db0d7d1d6e3c3875a9b8b1ca41f7864501c21d7c6e286f681c32cc41f78aeb15f62c9c50f89db132a2c7c07080cb068d4d6629c8ed0a6ab1e1c221870281c30fbc1a38345044a087407093550e9e0a329aacc6112162dbc2809354a6af1e145a85355896217fc33b854c9dd32cc450f89db163e1d141464cc1a0e63b3a396c0cb1ca63e1c10e80e100ce3184488872c8c1b1c8c10287b51982408c3ac8ee915522abc54f8aa515422a6c5338ab10cf2))) (q (q (ReplayFast.packedGroup 6 0x419c2c48baf0db61b54946863703ed49ae4c689d3142e221a927c9851396283c443495592aa437a921c38119d137b619787e384ca0a7a3eccaa526622aea19bcded07d10c1e3f187d9060e0cda918c24704260a6a2c3c5430a82161c2f04e7786ca39dc9355223a4462024907882aa4171b9c374874309764b5a8eccb0d16262b3c6328b10a3a72ad48948a6ca37701a486851ad90122a6a8c2d19523c646144028b23175629728c7c37d070a291a8c2ca6515262a547d68a48a28345045495167903a16348335141951e2a445468a9526722a1289bc71714f544a61be8364a1db2a3c54987451529438623783e2a1672ca45908b1716662b6c99c8b2ea15f38cc83cc80525693efe3f383909ec30c1c14f4e3788b24342696cbb910291dd626d86f487230e443f988df01c11c9692c880524790e463f2877515fa252c1c887f301c242cc3e187250f8642cc7df4775872242cc3f2877498ff2e8494b897e8eeb31fc7b087f301c20e4420691430fd249c43ba8c7f07221fcc070840d22861fa48578f61003230246cc9167041a408421186791c6531fe3f980e1072210347b08c7f02fa41e48f08fe705b638dc40b4c7f8fe603841c8840d1ec21dd463f8d2d02ea459c12082e9181142be587930b162538ce8f1882a9a5b47841f4807900ea2e2c8c24c7f8fe603842069141046e34b48f08c090b1616140bd864f1c6631fa7b0c39121661f947b050019bba11ba7b0c7f301c20e443ba8f611f7f0af400c840d2042450c1f4817516c6459c8ec8fbe9ec31fcc0708725072138ce71986ae8e4b10346ac87251c6f1fe41aa47258e4a090417491d91b9d1c9611b8c090eca1c923b5c76b1b5134b6205807b02ea47824cfd049133d2e8e2eb853e8eeb1fcc0708775072125662058fe906ae08f4073807a8eeb38dc3e187e9081a30245ed87730eea05d46968be31fce0adc5d1846e8f871d7c60444878df6099c37b43918fca121c57e83910fe603844a5875f1bfe05744ac9066890f0e4424387e5157e1fcc0708b290f861de49bc91e30ebe1ce42ad90868f872c3c59492431ec1152623e848107da1aec3e1881c890f1fcc0708391090e15225c8ce650d7a1654800879c97070fe47b144878ef24de471b84871666478c3af8b82890f38dc3bc86e10ef61e0c925848717072e4439c873b23720ad415e8b828a930e443f980e10a922aec71b8ac7100a19e45608b911f8f313c5594b918ebe42ba2a4c54921c126ce7f582c08a931f944d98c210a91168e12987088a93168c5c883910fe603847e385492486298c56d8cc90e8642be3888edf8dea138484345499eca1b842a4824919920c9433c8805129e4d4476f87c50b7a3e64044893120770f2c3aa45a38fca168a808c42d063a12022d1c5a3136729fc33c882b086226ca7e3d379166644f4808882a8b4730842d14c3f8b8a30fa441c8b502d1168e1c88b9111061f942d182490cf2253c9a88e650bfe3e64281889511f23f1c2f580c30fd242bc5424fc78cf217fc28083910dc24d949bc917920762b5a2d1c35f24861c4c56d863926f2168a61fcc5d0f89220e3f28c3f189631cc33181e30726034413886e11f3a220c09a4c3f948a19e472a8fc68b47168c25d85eb018642ba2d1c04f1f9215142d18c3f0bc143863f9883b01c142be1e2804f26fe18e4328911102a9220e026888309a13f1e3f48a2a9f3b14043804b9187222b945c890af156a2b847ce8fc6a15f1e0c7e3c7e515d93e7633c8f9c9c6f20fc82d4b91a6f22ba21c8ce370fca0e444f589a912c229dc5378a6d14e629a453a8a7b14fe3bc433c8b9093671fa453243919c6e1f941c88b2116322af489492e31caa1fa454743919f8e38dc3f28391157e2adc5638abb12da26d44fb8ac31d8e19e44d98a4d1dbe20ac67887511e8619e42ff850316ee42bc9738b50a15f06d46d549b387222adc55f8e3715862aec3f28ac70cf24c844028ac1207628bc5be89b2a0ab1994506c1df0d7d26ce3f48a8287233f1c71b87e5072225e450189c115ea2bc457e8af90f0626cc2e288930e9e1d443e2831d130219fc33e8b51231e31724c0c9810d8526ce71b839115f22bd43f28afd0f063f1c5068a53175626ca4acc55b235a2562506caf115fa2b2c506866d15f22bd43c1905503c219941fd86c5215e28d41c98f0121d942be38e92c2a0ab2bc457e867d0cfe2be457a87831d622704501897918ba1f143e086b50d721d143a8924f1ec640ec2198a3507261202506caf915ea2bf43c18e5513671fa45444959a09226ca1c8cfc71c6e1f9482a8391161e256452d8223165219e476989cf13123b7c506878b0f121b9c3a887b71d3e38b60ed86c2941b0c9433c894f10561f1466484330ea23d8a4accb0f165219e476989590b8a3b7c36181db13021e2c3c48e9f06461d445d44981905611e43e24959961e2ca45698805164640ec51e8a0d01fe3d821c8c7f301c220ec82a8fc70fca1fcc0708f9912b22f641c886790f063b4c9208e288a931fa452443919f320f4432289991446298c2a48729130219dc33d83910f0e4dea60cd0e116ed0e46192839119e21f143a186b9183126067cc8ed313021e1c3c28cf11f261d8c3db8b771c5a1b0a4c0ced319e23ac43a88c9492b33f1c82a8f990fca256499d86790f063b4c627924112e238a24accfc720aa) (ReplayFast.packedGroup 6 0x343c7fe923717be3de42fb807b0186362c6a382d1012208c415982050a264544108853f05163fc49794d4788121f940bd92e91e1e11346a34d8b812e27740bf4d0f8e1622040774c7f968a2cec53e4b598e2a42da3e9d2291a1e28a2385c6a5081203bc3f285f10bee18bc5a492030ab61c2c91b8b6325e51c2e06189a30cda1fb43e98aaf158a2a5c3858afa8fa72cec8f98b590fa648d25acca7314522994537939b14d12d264178d2c9397440c9cc44098b321f9420490b901de2d2427184091396137c93e93a0969303bc4e58b490812362c8f38f790bee030c3f692c0941f4c7c55e49cb81de272c271840924fa12ec6c587e50ca2479c2f9864f2696313430a85350a66358c9a2809900ea05fc00c87ed0792446c137919925c643443e78c8b23e1272e0778d8b1101262e1df8e0c9103475c9c444099b1622044c580ef09c61fb45d0864f0ca217dc0bd8b5900f210244e58a0f1b3d2d660bd87b10aa616145ac8c37846a1bea5acd29718fe269c0498947003e382c3bd871517562692440c98b1b16220461b80ef09be1f9458a91e71ffa4adc5628a430fda3c443f58b58986f22044c58d8b0fca03bc5a48a43162a479c7bc85f70fda2b145accafb01864e6c54b4881931603bc44084df081612ec6c591e718123ff495b874305d21fb47888b3d0fd6030c3728d3a9397117c6d8498f855a4242440c7e51b16262c0778b49067e0f4428a85e30ca2479c2068c091ef217dc3f6864f02f63654860874326860b7c17480c30a8e0b1c1f18cf508be09c48f290251a76263c4e586e70402089c45f88c511a222040268df916b22be49d18a4096b31dec29c82a70e65272e604864f17be1614980498b9b1603bc4e584e31315283e04d80ef09c62d64946823305621c548a849cb9b16272c507498b8ca22e840ba898a941f1f9458f8b2d16621d140778651130e30da4e5cd8b0c9e03bc5d0865102ea262c8d28d630fda1fac2c792b7056212ec9ca91e720ce0f8c40e84230e861b948918b1b163a261450789cb151e2c6455e93a59b461dec7ce539b83c60e1c0084d478f96435c4a4808b22f60e3c6a34d8b9b164e6a9d1c0ff02614e869798f110eed4e7e0ec8f62a73b1eec241539b81de20bc9cc45978b2e2f9a9ccc05d102a20649c882eb0eed3c469798e091e214e5e2bc85730d794b8e547851125c54e5603b84df131537e65468a2b1bf22a0a9c9c77b16e21f041668cb6a04b2c3c8128af51522351c55f539189be161461b865484eb03fc1c78fcf04e905e60bc8656a71f230c65b538987aa19428f5c5c524a23d4c3818eb10e020bcc63084f9112103be9c480eea2771c1c5c48d1e81df44ec10280ef08d6194430e864f23d6156c900c16f16c620b4900538981de44ec954d0c525271d9c95451eb85a247ac2729233179546d607691b49ebf3cec7af517b8fda3e7a89dc0ef105e440c40a881916c6067c0d286550d2b3ae42fb40ef8d2a45ec6b087eb0d2a479c3f286950c9e03bc102929322764e229c2cbdb00f6207417386f6a5273ae49c240ef8d2a11ac07786510c9e2e840ba817b1bea20c48f283e320ce154c046929321ad37d61ef88d9103903be34a91e71ac2026c34a864f1ac6025c32887e50bee17c416880c3033a02f422f82ad204203bc30c845f0fda37d49bf538d9fae26244e78ad316462c3c5928b190b8a1d146728f3b26761f1c36187370efe4e2e0ed8c5c8d2b358434a53898bee17c4901864101d24b0a89dc4bb22751a5634a8d8b905e440a34ac6951b1620bc9c3c815103201747d7cd991f5d4e16947937922e644743e98c9c9b1721146c547d387de1f4a34ac7e50d4a1a5441787ed26fa4a3c2fb80c32707307440c83ed26ff4de459d834722394df670e8818a6f32b6457d8b2d1662386c5935293929a0054949536d9c9a0d1a9a5c64f0136025c6b182d0a6771d143df4d3f83d234fa96dd2db14594cc67cf90d70116252464b8e1e8343068478b532d83c628b27fccff90b0d4cae35486ab002d06860d081faa64b182470f48e591ca19428ddc9a51f3e270c70f4f61a37627a47b0432b855e0cac18a53219d721d0298fca3b151e2a9c64b8af2801b00342f8531780ba20640068ec90bed41265d79048a61717fc54452e78bfe2be24d9c9b307d54b8e5798a8f1bf628ea3bec77d15d13b7e15883e88efb1df45734e0b9742193c8d28043007a284429f48598ca205d45ed8ede85f31f9417c471990b21c6499642f98fce0a267df87f305123efc70582f88e47005c00a872286030c041f142f99f7e40c47df82f9109e30428c2cafd15324b9c53f42f9a30a3efc98582f8a30b1fa49718fbf05f2213c40a8d2d1bd61d0c8c28b2114fe33c4531530b8c66213c40c841120ce17547ef52e3a5c63efa91acab7246a2a0a899cd7f16b2135c04a42f99f7e1fcc17c8288a04f123436d4c5f95e62b4458c8a8f204e29624aacc5f16350be67df903105f10ade4d28017011a3e7c6a2897e84870ba412140af815e29fa156cba1056e0ab494b80928e47004c4aa4637900a437a17ccfbf0fe618dc144c28905f118de7df8e0b0c6d0f0e1e181f50e4518de31b866d261644cc3f490aea6173efc97dc84f1a594b9e6fd8a44a5c7213c82d52c3a51a1bd42c2807a8c6f18dc7df528d8df20ba437a4637909e206440a8c1d0822)) (q (ReplayFast.packedGroup 6 0x38b23edc7db21ee1b623edc9550db202a43d486a910821f6c197933511c9255681e86d891cb01044728b49101a25525a4caa7153a468c5da48e595d62ad454f8ae314da3e5c52846d980820be436c482f9ec6352a36cc8e5169220bc36c49839da617147478f5309f2260a44fcb7d020e04145a8889f11ee03542f5939709a127d62ff860117b2357c28a833f161e2afc92d8ed31ac216f43bf8e830f8a296c18b823b0e2a0ee44fa4d618c0204140838b7d1f3217fc5a88895113e240c06a85071d1217aa6afcbc3225e2dc2039c5030a0227fc4ba807316e12d2635280410cda49045a48af512f22b745788af715f240e455b8af32246351e99c8ed319fa4cec7588745098a16f43e085050646439a5a4c0410cda4904472833f05de0ddc5ec85ff0c023e645a48b2b16222b045918b1b1da62f0c7298b611a2b1fb45494b618a02041c082936b12a61d4410dc21b0dcd2d264728b4916c232e64068aac9693010433688e5067e0ddc30085ff17b2490465c8b49163132e6020866d11ca0cfc1bb860117b2490464584c51972343e3f6880d0e832aa43a08a80997323945b0c40d16c11d065e18d1486ef2b845738ab515d22b9457187451a1a322c3bd8b711eae33243e087dd11fa0c8c1bb45cba4821d0464e8f29271a45545e891b10bfe18047698ca9178644d428087450ef62dc466487c10fba2e2419185ca93af171427b8ba913074e2c36148e580821a944728b2d162a29f456280e107a20104575866d0d4a2bec76982ef0c8a17fc4c1859692231404281837d1fc2096410f88f512a64d94765459796622c7c3a28b270ef6287c4ca8ee913ca32a40028067111a244446b82a70b2d239635288e50a2a010433686450e5a275c595880d13062ab2655c5031da6087c082895316a2082410c8ea516ee325683286bc93af1a944eb916513ae01045f592550cda2f642ff8f99248235f4336860105de32545608b2315560e541f785030a024c8c75f83471b96032c6ad4c958cda31be3008d6716e2140c280880d17121fb45404beb97d62a7a5efc7ed14c92ec644c888f01124d740da86631761275e02086a50c8a19b4472851513061cb24d4cabf16e2140c2808b8913431fb45414983905e416a039c601171201ca396c2ef0e7a49746be924113062b9c4c689d316222bdc5608b1b16462aac1358f43072a0fbc3968346930749044d08d5f0e8a34346458fad13ca3c944c189c115422adc37783951a49260e10e8f990c02231c92a8f43101a3a943eb8aa91196041412e8b708e7b4904177845f0e2e2ba44eb899116262be45958ac314f62c7459292e71e86394c3008bc3072a279439e8cb901ea31844c18a411122297c249821f15291c5e9208bdf14da29e44d4896114e6286438b8a6914ee29d453781910e063ac47ce87011da6140c300832318ba1f74630810316dd2f7e1e8924110422f7c573898d16222c6c7a187631ca632525efd2411342283c4c28af3163217fc3008b4996e2140c2808fb2941f1d1464589e519523c9426289ab15ea2bc481c8ab719fa4cec76985bd18c223fc28249ab9a1a08743a28f251952279464583d11f3217fc30086ef10763d0c3eb8c61020623444858ed1054e1dfc2cb49a1937a2b8456e8ab515c62b943a28cf11a1a322c3bd821d09e5260e11183db0bca1ba2472c6a50cda2394776495795ae310c58e494790323ebc40a45978e66165c37248e58d4a19b4020882f0fda206440a83ed08221d0c5ed937f26f232748a0938d1fae447496e91551e52258c8d886ef0dc91d068ec8ae08e1718542f946cd98de0a6a251c4a30286127a020cd61008110260278982878f013c14d428b8762013c6f640ef93d63e9c4f340418b3203bc14584df00821c2c20486cd0032412c1e3470b81de0a2c366804109be135420480ef0fca479c9798e091ffa2d8c4ab80ed0fda0d6c1ab822d07990f1e07280ef13464bcc7048ff503fa0f1c5b146cd808210240bfc82f1ab101060bf804101de0a2c26f84090ca205cc5b186cc8a6b013c81942b9848e0ae437291de85731b941b38a8e82ff102435480410d56004c4ee86a50cda006414580ef0fca268c7fa87ed0572138c25d8b3b0e161d0c40e826707da05fc3a085351dfd1d0653d8a731452425c534417f879205fc15ccb1514fa2abc5218a97158a109476c417f96761c2c3a1881d07da3cdc1818eb705724a12020c0ef0516010426f84d5081211ac328920102fd0ae61a282b9248e088c5248a27192e29320bfc04123ce194414580ef09be138c25d840902fe05d4688819f11ca20743a186150fda1c2e37282b9a5c629d20bfc07b252605fa020c7e50d4a03bc204828b09c61aac35484bb13462d243858bdf0fda0f243a085f30a6a01043d68f61011a46ec04540418976138c3a085f30a6a0f2426f84d5057201ec5b1881d240e0b8c17389470082024c4d5829723751d067648cab141d0ae626a84e3097617bc29a83c905722c7c4d08ceb240d0ae659d82b921ae25249928b9d1f3d0ae659d81fd01260ae490387410e8619340d383ed1a1e084c6138eb70dca4b8a687c6eb068a29d25efc28b0e1603bc29985f31d922d8641788188e1703bc20484d50d561aa4352862f1a222d8c40a826710663fe4903803c85670f2414c428b8e1610240778b610c3a193c328855b1422) (ReplayFast.packedGroup 6 0x30fa0c8c191015211cc130c261105a416a130d05b08be026c5d0898f0822204c20782ad256e3a6c37d809304164ab4117833c832301cc22f89dd08e60104177864517b23e640c88779061a408413085cb178635c43f68bea9ae3285c5888b2b163629e433d8d6fa59a2d425f5c47316762f647cc85cb0e0630843808bc3107619ec6b78a1b17d535be33d847316763e645ec8f6501122d444628d6f151e4b345324d6f9eca17f47cc8bd922ba33546b0891114e9358668692cd26c2089a2e5ca1316462c6465485ca83233e645ec89dd08be0f4423982ef0152010441086450fda2e844c783ed20ce1034208840f0ca20ab42b68b3b1d36056c6e28093040209842e58bc3107619ec5a8893f03222fae54a8b1d14f61cf67a1934e83230bbc67e8b710bfa254c1238bef062a0c5c0c845cb96462c3c58c8a770cf619dc4f28f43110d09862fd82ef0b96145439e407380820bbc5708ae500e62ad44d187711a622b9c1308ae880e702a403987a9908211aa039c0410f5202a41028aeb00e62fac0208a9f269a2f2c3f68a6d04262a1c1f7896297d701045f548719f3a372a039c04115d61ea454f80a9040a11cc57080730cee27fc17789bd0cf6225443e8ae512ea17ec04d8ae30fda2a1c9a3912d0712270c64b8dcb2302012425488710a262b24027864f10b3284487c47a985de010457280a913ba117c3d4832f00822774573845f0f522ba43bd8e1b15921c0c02087ed230613ce38a8858865f2b945738ae90ef611cc57089bd13fe2b8c1bb8d0d0e8a3eb410e84f30dc901ce02082ef00e62ad44d18771065d01ce039804115ca2bac2fd82ef08e61fb43ed407380822b94054845f0f522ba44ee8ae70ef61c0422f87a900e62ba26adc5010a06422a3d4c7a9108220f2683ce531763418c4aa46ab8cee19ec1c48bd91f32418c324888b16a2224445a81670d560d8c1648c9716d63182164c3f108fa0b241ec4b6b9116228c03286630bd23bac06a820318d925563248c5d16ee0fc423e46ab955a2a9c7298b7726c23552354c32525e102a602082f901511a9667285e71d124e5c2f486010bfe2df478686bf020e140c0c783f511f61d6c73140a981521aa435587cb1ade1aa4355808d0fda010435486ab267e1a9486b80152656004c49488f3006619b47cf8955003e43dc78c83831e8618042ff8105020e140c2808b6b011634c47ad8e53269e4c4a5b5c041267e3e7c87b8f190706445c0838f43104219146e5842d211e2ec49a78f5a92ab010435486ab267e1a9486b80152656004c49488f3006619b430085ff12aa022c698895b1eb63c647a188fa92ab4cac35586a900260054020933f125223cc35290d70cda180408285ff0a0614040838b5516e225fc0198ed31b96387c47d8f5b0ebe416c40e90671066341a47dc1050a0614040838b551ca62d843c3870282ff00dc6ad40a98152268c0bf48118bfe14045e1860116c2227a3edcadd0ca62a7a0bfc0a9204605fa306c5030a02372c6be43d78ebe18345e5417f8fb61fb4020866d0152277435280e124821eb439482ef1042191447288fb007605fc55d8ab712da2b0c5418abf0c022df408281070a0614044a98b8907ae2d5c55e88111ca62d8c0c48b6087af2d44541896d167629a488b8f4307ae0fd41048f2b16d505fe47d86451042010433686a505de02a439489dd01c24904472817f13222be45928a9523ba140c2808389222d05fe01d86451042010433686a505de02a439489dd01c2490447287ad02fe2bd44bc8af115123b4c1c4842513860d8c1b2924704b21bfc4c18c8d14de2d5c57988110e862552646cacb071225e41f78b37068e3b046b880b3191a1c54579417f8076191441080410cda1a9417780a90e522774070924111ca2f6466b8d610a0614046e5817f1afb180459d8a6507de41bc1a38ec11e1a356a6b0c66d1da618045ec803b0f5a27741778a91071210941b18105020e31c453b8b5716322044729874313ae35842de8d7b8b3a1efa638c03b07de41cc73c873518e23b3a66bc03b161e2a3428185011b9523ee3228821008219b435282ef01521ca44ee80e12482239497385ff26162bd44bc89c115e22adc1c4842513860d8c769825911f629bc5ab8af30e0241fc4aac6e70dca40149cb90dc91f710941c48ec120e63b3c3c2870091cb26c45548aa1150217fc300850327011f6e05489dd0d4a010407082ef0cda2b745728a9f0fda194e55a89ff12ea2a1c896838906c60d9412c8105020e194a054c6a50fb62bdc05486d924ad1f6e054877101521b6492e80a90cda0bbc1978d310c021fb492085ff1f322f643ed8b1116462c6c5498bc31ca62d843328cd70bd11f6e05487ed0db2203455485010e811b664228c1c865f11cc0208ae115ce2ba45728d3104c31dec57187451a1a322c3e08b711eae0b3413988fb064d02a602082f90db21a9402080a90fb6255407088e500822b745508ab715ea43dc3f68a6f15120fbc212906f23aa28d4130804f18da3be4197923091cb255436c82ef0cda43dc3f688e5131a285c5608b23155629e45498601084a041436448e5808219b436c8955108243dc5f587db0a2a1ed49208d671692357c99a88e49abf203454d48e58bfe140c7cc8bd905de35ec769880d11ca2a9a5a4c80d1549239665489e500ce2ddc48d8b510b92)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x23478c89291c361dec67e8f9d16e22f0c12d891084c31ed40208ae5150e45748d884f314a100ee02087b50c8a0cbc01d8abf0b962774541403b80822cec01b86451076307c03980a90076163c4d582611eca1c5c58c8a8f14ea386c67e8f9d16e210b4488cb8912211c5e3da874518ca1f0418e8beb0e2d098617f877b04c126ae324863f16324e94547463f8c92418c1e88d0d195218fc80280830cf626ac909403ba0f63e7c7ad808d1e320b0c4f2877b1e8600ea197c7b515ca2ad4543832f13bb1dec92949b99ec61f1242cc74906421f023d4c89116de04143e8460d884a30ec48f860c8c7f343480287451e4a32a4324906300762ddc3c0891f16a100ee3a2933b0c7e1f0201bc03b006e180c4e045118a222a3a3a0c7470e922eea396c4cb176a17ac10980c31a15165e685835501860ee49cd8a3286572ce44dc86c5202217147b18f4314d501ce02082f900e635b43f580a90b2e1ea43a080730f5a0104102872d15ba2bc457c8aa113462adc3f68a8915e62bd41c4842506ca0d8c4ee8b41048e47545298bb1065514ee6208a1110b2315429d4bb1906211aa195c7ad0c9e0cac2ad91da9683187404949dd884a475452983891382280c4bc82ef012e026c85592071d4e1d0c0c486e50dce310c2669005191a4e3c44447418fd61d024dbcaa5151a109455d47418b2e01cc8b245978fda1fac05485970e822cec4db80730f522d0441d89dd05de19144bc8a0313822bdc5378ab715f22a2481c8701230e31f45078af309e62b2c2e289831e7213e49288fd51dce0ab2507c74518ca4cec1468a0f0d6a2e3a5a0c0730fd62bd24dbc04100e636fa4dac6030dfe0d9a4d4cca913ca43d24c7cbd920be318416b82d30dcd23ee38088e5861a356a408cbb3047201ea161c67b210506461c48b4080e702a43d48191102208140398d310e5a0b0c54d4073902202a43d4819100e62b0c55689a3233501ce02085fb00e6204407080a90f523e64102819105de026c47289a30fda2afc54d8abb157a4c9c5e18ab3029a2a0c4fb8bd914d22cec9668b51086e3202472c8e511f6316c56048fb9f322f641778b491ace2f0c3bd8e1b19fa2dc47b28f9d04d60c3463748e58bf601040708f9917b20bbc054925511ca285c5558b1b164629e496687ed17862d44549810708721f52472d1e71abd204605487a9032201cc177864513ba165c3a08abf157627dc4da896d158a2b0c56085cb0ef6386c3708bc319fa3e744d4830d0c011d06203898e8b972f647cc8261178620ec2e58a17163629e46b887ed1e8618042ff88fb1525172e7cc8bd90ef6386c5b88f9d1eca09ac18686010fda477c5478361222d09ae7b28d0d0e8a32a410187c104e60b341938b7311ba3d0c113c8c1044d09867cc8bd914262c8c58c8a770b9626aa0c8c0a903220814130872d04d64972396c09701361eb43af8ddf2422436c8a5426b808217ec0c880e104c21cb4054820508e647a43a0880d1022084c135823b0fda47c2408c09b0152493437c47418bf601cc7cc8bd90dc20bbc4f99173155614543bd8bc31f3a0c3430087ed0e811cb62fd804101c202a41028aa524aa4d345e58e9314e5098603985fb0082064407082ef104219145ec8f990fda0d0c1308a1b164a2ab454a83891b0e1aac6ad85fe84c301042fd819101c21fb413080a7014a3d944f789f30f8e0e24212907e84c3191417780410bf601cc0c880a9040a038413087ed10420d0c394833d0b3a3e645ec809b0e5a19ec33b8089111e1aac5479327150a0536020864f142231042b1855b0a26382442c853b0c7a051c0a683568d5719dc2128dcb000e1aaa396c64510420bbc02085fb00e6038405487ed06861ca47cc8bd9040a18042ff8ed311ca13c428085031b962a3c9228e530e5a2d4462e8b770ea21b944db87c7097629242da8c628e5b076c07e81030d8628ac2da920b042600bc52483b9009e309c181459d9f32284c5548b191522394c1c48425192e361c1b28a3d048e041c08286ab0bfe18342de84f70b3a3a0c3e28ad314b60c5c02783b9053d18365ec8bb116a10d0e7cc8bd9161e282c5528cd70bfe180c5e1907c867b2f64165833d0686183405189eb13de02744f9460d8cee19ec2398b3b1f322f640448b51111e183453a872d14c918365a88ebd18da4b349b08a8f1d9e09646c343439f3211cc2fd92410bfe1834472433d88e62cec7cc8bd914162a945868a73151a335c75e84250e0214dc3dc931a859711cc59d8a13161e2aa45488a77084a361c10f8ebd05961aac63885fe84c3064492e80410bf601cc0c880e11f3211cc177864523d22f0c1308a1716222aac58d8e53264e0cf41a1867b16a21fb45ec84731fa22a4c396c4251a0d0d0e19f8a171f322f641778ed31022345219ec5fb17863e645ec82ef1ae21cb2130c073008217ec0c880e10c8a11cc8f48bc31f320bbc3bd8b711eca4954130833f067a19ec04488c5119e203455383430e8a1f74664939304b90cf63bd8f6519fa14045ec8d0f0c0109862fd877b1eca386c5e18f9917b20bbc396867b16a2203455392cd14cd0646239807305de02a432289dd03222c54596859714fa09845988a1f13b6265458f833d0cf619dc6b7433d87a20cf42ff4597881a263a19ecf430b2d0c3633d887716a223f49b285e70d6a494475242ad9e72) (q (ReplayFast.packedGroup 6 0x4cfc00980150f960234045801f11e600cc494838920c6325c6c38365065e0b0c12d810510e22dac3064653815200ec69690c51062373a31fd369041609ba2cbca89070629ba2b8ca95070629ea279c88918c221ac3d481051f9d0ffe12d8362807702a48f387ed00750dde8348c46863f332479a8e8a84d7013c86840bb85b60b0201dc0410076038405d903d166102ee020803b01c22a5c5628073015202ec135837b168a0e1c1c28a7d14862984206919701ba0d5411687de84d702a4039803b0082038405d8a97165a163c02080e115f609ac5938b1505860c7a1b9c23b07720d5218fca7d158a01045758b15143e265418f8b1f06ee108c3bd8f9d222d0c7e3bd89db0e8a1b9c1098d0b018617a433285ca84d72bec0208aeb162a3d0c59380e107a202a432282c304d64574530837309e62b62135c7b5143e265458f8ee90ec632a408280cb10ea220c05c40bba0f63c3a01dc041007602ec573898d13a6285c5888af715822a4c5958fd1164643dc53c8f43065e40f4555908f1b0e2edc58d825b266d02ee01d80bb15f240f492b40bb807602ec18f826b1692359c1ff8bd9006e0b0c65c90f7101a27cc533908f1abe31f49a78aa6817700ec05d903d152902ee01d80bb07ff2cec1c490f7158502ee039803b07fe09ac41d8037065e0b0c5ec934101762b0c4fb90f7211e2d4453489a9157902ee19782c317b201042b887031f3a2eac81e83d10c8a286c52f8b5117122d5445883650162108c2cb8a7b081a40845f18e170175165e7a192d48ae340f450d857114f6103450d857114f60cbc1618bd9136a1cc439780ff1482165c12986ff1712297c25883b9098a0d5411d8b1c8b2f041407f8891113a2f64383850109f617f44a98ed3041203549af889e8ae30cbc1618bd91e8626d4398857104b20d84660457197b21c1c2fe8caa87ff40f4592426b80822ba481e8d6a8077010401d8ae7131a274c50b8b1115ee2b045498fd116460b0c197826b155610944388c9706c6372c61d90630c1a001c5b5432f8a0631e2135c3d116462b0458888210c8a09ac195c25b085a0d8a135c2c3142e274c9bd403b808200ec92b826b006e2d246b3830d063f2034540430d8ef63d945e18f9d16e2386c5ec82c304b62e245a8860111820c343a28d0d259a4e4a135c97513fe26f45708ae5153e2ad4543877b10e2021c33b865280771ed40208073015200ec4bc8a0313822b745788a89156e40e457a83891756294c67e8b71048e096c130831f0b1e09ac537840d065608ec685835501860ee451a81e3025e03ec5a88ea50bd10cae67e87b515e6448c3a28d0d18ca13149c98505120e2312135cab70f6a40e457a8af100822b741308cd51756294c1c489c1140625e403980a90c8a31f45078ecf04d62bca18fd07b21ad09ae0208add071227045018979035210bc64190d70faa0c5c07d81b7146a260c5658715078e2e8411787de84c30c8c3a487c0807700ec3da804104d61b8460f832b006e20ec1308abf13ee3274541877b18423e745b88bc304b60c344fa4261881a2cfc0208c1f065620ec370833f07a2208418f877b18423e745e18f6504c215c4831832f01064d543a085ca865f418c7b2830d065e076c38b432f9e5612041919212863f103459f8041183e0cac41d833f07a201cc0548a1315220cbc161858f063e0ffc83185cb0e8e1d245dd8c5d08f90ffe20684230e562f8c0c481e120be05f4669823b224d0c7e1618a13081a0cfc1e8878116a22254473887d06ee108c83185971d163da41ff82d7063e39c4025459794b608ec1aa8b9d077228f21bbcbe302ea2f6c604432b881a2b845728ab5150e2dc48c1823b0b2d09ae01d833f0f6a01041bb883b006e2f641958abf15062af43bd8b7104b609aa195c041067e1ed41bb840d0656163c31f8389167a43b46848a8e8c7f2f643da883b067e18fc70d877b16e209848768a8f0dce14e466487c10fba0c8c66542618ef63d945b88f9d19fa0b0c8ae8cd504b6356c5a88261061918fe5ec8645107610345098a9116320b0c686863f0426108c2168d0b17c62d44061819d02fa17a48938ea50442296a195cbd90c8a20ec03980a9065e41ec3bd8cfd16e22f0c7cf8f5b1eca356c1c48bab19aa096c31f8f1304c323046b0403b815200ec370826117b200dc41d832b157e27dc5418e1b0ef63e745b88bc304b623ea197d07b01190cae59d80a90076098441d803717b21b841e8807310420cbc2c7832b1eca20bc4888a7714ca386c67e8f9d16e2096c4724911a0c63d942c78bd912222a447ce89ab0b961d1c3a48c5d26d615245c749aba0c6163c5ec80830cf6076c3008f2b0902040c1918ba126ce08043ef4911a0c63d945ec82c3055a172c839874718ba019c3e284810a9223f435c85e71d124d92417cf6517b215c4161872b0cca3d0c2f48a7701923e745aa8b708ae33d945488e1b1f3a2dc417d830d0c0206d42b8472b9eca2f64161842d0e2f2d442e587471cdd172e7b28bd90f821efc8328c5c865702a4039803b0dc2098401b883b065e163c5ec87b50ef61e0450c8a131522087c7a18b510e56172c52d832b09e62b4a195cf43043e2f645d4832b18ba1f5474785fd1f49172e1e5882e89e71c545d08651226605d45ed432b8a2a2ea419184791d4a0caa197cbd920f63e7c00a8013002e) (ReplayFast.packedGroup 6 0x45c4402902f15ce26344e98b1114f2478c719843f1e8644ac3a187bf0f8233647b14039806e277c5978b1715da1aac3d78b2917561c0c1868a63048e2bf435386a321be0cb401b911f089244ac18a874317b60a8c0ba80390e651c961618afc8d57492c594459d835e06b41b243438a6e0d0c35544858b8a33943df86c3032616721a1c66d245e478c01b8fd90e4a3d944028485131a2c8c78183430c2a2bda392c5c50f7e45c43a1912a8d5714dc02e84730cda00dc58b803716522cbc54c9341006e2a645978b2924962eac51189990d561c947c18ada8e4b33942e28f531e721b0c928819316e51aae01b8a9923862bf4781862f0e4916763a387491b2d14de01b917700ba00dc29b8549006e46542ce8037006211cc33686ab23c62014573898d13a6285c5888a9309622c8c2038bab0686297457b86a70d4600ec3818e33040a091c211843f065a1cac53c83b317c6127414f8c2d02823652395ceb10ec63d0c5b989b88d5700dc59489df15322cbc58b90b315da492c5d587450a2a1c041868d0d267616f429c917f0f82131416683271b3a14122cec0370a921674898859d23c600dc3d7866d100a263450b8a9316462eac52e834315ee1a9c3518205065a1aac20b881d0e864af438bc6e509763de2355c0370e06091c88f844922560c543a182df257a4e443bb459d8cda00dc5948a99165e2c8458b859d2496288c4cc834315f914de01b854900ba194c42b8c030d6614dc42b8c1d22e114de01b86451332277c5118b2f16422bb48d08a7f22fe1d1468685370dde321a329c8571b6918369178473006e45c4402912b16222c6c57b874319c20b0c4028fe3205e496458889d3024a18bc2428e811ebd167635386a321be0bbc2ccc745006e288c4ef899919161b9c25d8f790be22b6c30c85c509922914361933b0f8e077c0ec877f059a221a2a6c0371532322c25d85f10bee15348d0838f01d629122a6cafd162e2a64239854d14fe03ac91d454d99163a249cb87451532178c4f28fad0a9a4cec3e085c51b4e3504193454da72e2a6451189991876153456d862f247915362e28f3b16e61f1a29dc03722ed017601b854900ba1534336853a8a9b00dc430905b223d017601b805d0a9345e4599405d8cda017429dc691215e19b401b8b291332288c54c8afd24960d0e3808d5b0e050176336803700ba0d0c8578a98868719b401b83430bf642bc336803716522bb44cc8a23165e2b1c5908b1722fe492c6a34343a15e2ca457689df165e2c5c1868afc80bb00dc430834300ba272c40c937d20ce17c42fb8baf018619549c186191ccd12c68b88b2e87ff2bb48f78b20868700dc8fc93870d8e218219ec38714850b2e00b918c838315ec0e0426b945a323c5334205802e004c00a897e82f329341d18a2e82bf31f429b40378b3200da020c3831f0e3d0c729832f0586221a01bc04105f200da070d1d3150d00de3f5803681531f6458740378082194c01b80e080e71f842f3403b8f0e494a01bc03b006e02a442d40378fda00dc3298aa1007602a454480731a622adc1028b57179629bc055c213267901ce01b8af3015200ec3298af100e6435c544804120462be457a8205154206a456e89c1140625e44d18ab7071210946c38ea90c3a144c0558acb0a76193a055ca2109961bfc80191ea806f1fb401d80a90ca6010410280370ebe2f2c98893490de900de01d89a3007602a481180ab00e6194c1a18037040a1de439488210c8a057c5418a8d13de2a4454a8a811f3e2a3c1978c210e0606a454282470e0213c40bc84270a721d6c179825114920b2c1bd826b21810b2e98d87511ca63e741978bd91a0e418c2a4936b242a3bbc2f44179815200ec30e8a8d151e394c0d48a9513de2f6401b8b51112a2244466898f02f20e7c16541798082292412e853b040205e404842cb864a3324241875103c22dda0afcbd9067a0b0c1ff82cb13ee2b0c55f8abd065e33547ce870304b62e24729815e85972f6419e83ff05860e242128d870c92418c3558b251632394c165808704aa153425842cb964a1674165454d97b2172c2a687511cfd0ffe16189f315522a6c1978f9d07fe368a1a1c0410ef225d44ff89bd153e2a1c57287010a0621c44d18ab4867b0d0c587414d8d721f12055c03b0152268c81186530e52010403988210c8a193c10285470ac6144c38b81a92096080439580ab006e12c43068a83151a2a545408a8f264e2a140a6853b067a2994213927e8c1b19140208653007602a481189a30c9e151c03985630e2e06a48258201040a144c39580ab006e12c46208a1110420d0c3068ac3157a4c9c559853f029a14ec0228b3b110a29a2306c64510420104329803b0152268c811864f040a158c28980730e2e06a482582010e5602ac2a3803709620d0c39483890c1a1aac21286488d570e241978bd907fe0d8c438825b0dfe1aac2ff460da046193c2b18513040a268c0208aad154e4c9c54e814d0a76468c8a243ff884a10b49bd4343957626dc1a1838907fd12c65ec8a13161e2afc5548b251522462458c838920c6394c306872f098a179c258854909fa3172397c365020a21bc27988b502ce0b22395c54712ea27fc5708ab515ca2a7c5438389084a0d8c8c0836504b604143ed89530cee348c25884bb1cea2b8c29d84bf15911c5e9928f9f1c3e))) (q (q (ReplayFast.packedGroup 6 0xecc983488382ba267a438c7ed151521be50380371445216e33c866f106b2a6401b8a8a905f201c54c47e38c5217ca178c2f115811f8655d8a8d1472325c55247df87d20f8c0e38cc68f5f3b5c717920e8f5327845774741951610c455c472f9c5e0d8a0dec1a3037a07ea357d06707c91ab65568bfd155118fe40288071609168672485819cba2ac22b4d1fb00f515463a7909a8a672a646818b288a5f34a4594450d847a01ea285c769221d12c627a84f916a5128e32e8a0c892312ac282436b8dce1f043ee82cd04e64372187cd59103a105c430430b969e2bfa141c4df0bf109be4038b32845732642f541cd839a04720a2d373259d04ee2f58aec822f01ec5ed8da8821f0dac08b862f0c720efc02784170922043c38a85330a5e04ec3d7807b01ba051411b822b0e821f8492f92ea82770efc6168417077e051409d832d093a0c3c189830b0892115414b82131d4e0a0a09dc0dd0e82256c0a28529082e0efc09d826f06aa128c04c87b304260a4424e844b05062d8c238c5590e710a0e25887a9233909be06e8741028a01e420b83bf03024a54148849d082e0efc14884a7108a11c476191e08277472c148849d08a2154400b410f882e0dac08b86230c5e18e408783bf009e04ec198832d00f61cbc06e81450e82256c13792950506128c3f8845106f1128e4228457094104ee1df8c2d06d64da411b807b045a0efc027829f082e045c06e81451cda1f6409d826e8923105c1df8371866a4212137c4d3002e142c3ef413b850604ec137436b821e0efc07381ef1bc104ee2288d3e826f0efc027863f053d047635680370d5d045e08b810f009e0efc0aa80dd01d615a43a0895b131607a42858017082e047422a84910892374c88f411d821e262c02783bf02aa037407585690e82256c0f4850b002e0474196850d082e128c42288510fe1045e02783bf021e055406e80eb0ad21d044ad84171862045c981807a822f134c2a0853d0e361734089d3751039043e1df804f02760dc438a871d0a52043c7fe81130ad2105c3a0803f0a1a30b41aa8137046e0a4403d849d09a6045c1b5853c822f043c08b811306e21c74294813b0ad2060408c83bf009e1fac2c0832d061e0a5c115822d00f600fc26985592541160650e84710a1e10041f482b5057a01ec01f84d31c1d15a61df80e706eb07bc6fb436b86d612e42c085a10ad1043e1b883bf021e04447fe87e301ce04dc20b91cb05220dd424e47e3a6de043e7fe813b077e013c0878f17026e30b2294c0370061043e1b8813b077e013c04c810f03d237dc07387e30a5214b428984b703961f84888858d18b62f8c5b1911e8fc7072c3f087412472134c29e858921591d061168417224d0dc609d83bf009e0dc404c8117022a07a49998c490e8200744fe474182760efc1b881e91bee039c08b8115009e02648198303046e0d4403d858910390dc6397813b077e013c07580dd01ce04dc3a0923906e21504285850d143a048c19687e28e8300741168fe5184e00543a0850f13f10dc691c84d3082601ec19883708fc3104c858807a8fbf173429f46a58cde1a923edc65900df19bc037413b82761cba1b8c7d9053e12741b8826e8fb3026c04b832d053e01b424e47af882643ec03d47a99a1a49723a0c03f02461cc6116826305391cbe1df8c2c8e570e6c67f406f8bce047c35e84bb00dd1c5e10986e88ca718b4781460d8d66166657e8e47189d1536427881487230eec057430d96662b1c0f186b316522a641c389df07222cd443080110a9a2bb4068830d14fe3564597454da0b634b401c4391958e078c3598a9901fe17ec1c383910c5a17cc061812e8a772a6455885fb084a461227ec3571fd203b4174807a890b097c46588cf10ce022433b84fd0bfd0d0e419883503a10c562f7819d1cce2d8c96b405d90a63e8a01cc03900b909e63a19162807300dc18a803908d6194432783430ca609e42428b111636153433c8af70a763de425d858319d6458a29dc6530c9e3ae42f886192712105c29d881c8a9b2c6c23586510c9e0d0c329803722e244ac3a1854d0e2e194c306454d88d6194432783430ca600dc895853b8e8614de8f192bc890b201413cc03908d6194432783430ca600dc4ef8a23165e2c8458b87451a1a45fc25d85f10bee030c242854f0a6e14547bc862f15fa291433d838f01fe004409886b926761f1c3c0827921a514de01b8b2f162e2b6c2e286ab2675121601b8b2122fe12ec597803908d6194432783430ca6121456d8f790a99121601b8b2f0ca62c5c51189990bc6191424287810b3215321a1c03710c214ec2a48037062a3ae42f8862b2182184c01b8343165e4ad429b453b806e189c96885f31ac6160c93e819d0132026c8338df521c114de75c85f10c5649221a1c343100a00dc35986451332277c5118ac7164245fc1c487450976153c96885f10bee2b6c3158613018613245228afd0022075c0ee868d18ba1e043e04343900a00dc563917f071212ec96885f10bee2b6c31586130186291457e80ff191238fa01cc53b0072017601b8548807314dc02e8c3d068614dc02e803700720c569178a98807300e418a9171100a370c52e91e325710c5601c803713be2cbc58b8aed062a00c45948bab0e060c34531824715fa2f4c35386a3065a437a18ac0370d5500e601c866d006e) (ReplayFast.packedGroup 6 0x8dc20e92f3030227b492f8e431fce1fac9984517891a437c00b8015002600dc504903d12cd010e24690df006e282428b86590f96210c0218f191ab2274a021c2b71e1e0084045854b0712123486f80371412145c32c87cb0cc2197c05b8271002e0054009892911e600cc77c87d520e622244618609069217ac10182290fae132c082894d0086435a304c48d21be00dc50485170cc2005c00a801311e624a432f80b70042022c15b8f0f0a960e248398b7711761f5432c87cb108603446f78ef308fd152e246917b21bd145e24690df22f6005c00980150a2e250424690df006e203c5044517802e152c78c80210116145c00a80130bd2030c2f386a5128a132c4a6840d232e25245be8ccd0c111a9678c823b1a15152e010808b056e3c3c1c48517091a437c01b8a090bc602dc00a8017002624a401e88f30066287419f880b040a152c046801f0bd22e3c2f38c4b01a612ec4a48ef920e6096c12c86c921ae40647ad875f0dea1bec38a8293129a45a4672861f0f95152e42087a1006e1d642a54517891a437c00b8015002626d428b82b71e1e00840458389016e11f423f81b10bd2063c0e980c3002a005c0098929007a23cc0198a1d06c60d946d380b3024e2524046814f04b20ee478c90730d49145e15b8f0f0042022c1c485e90186005400b8013016e24a44798033032a145c1b18365036e02cc046825b04b21a96775859b1781182686b80430f95145e1f6848d21be02dc010808b07f20b3c78c8481232e25240f190950f9502de24690df1376123486f8015002e004c01b8a090042022c49488f30066145c4a0917b085a10bc4058205011a2ef469688430f96047c6898d290cde356c280894d0e0602dc32c89a9135e142c7ad4517891a437c01087ed0c11123600a8013002e123400f8021100a0814046878306de20243368807128224f4972882108da02343c1836f0cda3a6440e87672189123624687cb002e0054009880920622502246c48d0ef200844108017002a004c4038805127a081428b835f222a26e228bc805040a004c00a8017100e24f42468821237e1de435989a709371fbc4cf811d21891236010848d06df208400b8015002646fc4158807100a108c49e8205223201dc3b2855b06de454a246c821002e0054009866d0cf219cc86b893d0fde11bc404880512824b9410240218042437c00b8015002620244a08407002e004c00a802121be12344048941127a126c28b82050042437c352882b0cda4aa2352c423223218de3b2881c8a2f008431b449b8042437c00b801500261dc4916448d93560086046848d1442253450e806900423e7c01b8a0910ba1f2c52d8a1d006e282442e87cb002e0054009803d13160efc0a7862f0186393c4d7448d9442253450e806900423e7c01b8a0910ba1f2c15b8f0f002e00540098929007a23cc51c8949021e0efc78c83830d4a030c1a487eb0426435c08e8297023e344c5de848d093614045c4851710791a9600b8015002628844a6810f1e3207bc50e806900423e7c42e87cb056e3c3c49488f300662d044a28e030d4a25bc4d7871b21ae010401d801e94733e7c01b8a0914721f2a5a0ca1d00d200847cf8037141221743e587150d4a296e4a48a39a13226ea352ca1d00d200847cf8037141221743e58473002e0054009892911e600cc087813703de380c4b78335135e435c00f86590d49288601b8a0910ba283e3e58d2913771fac86b485d90ba005c00a8013100a2024102894110ae101c5dc881a8087005400b80130086287430d92b1137618424fec5db0e36150a42ed0df006e2824405885c93eb2ef427d913a87870cd438d8dac856f27f43e5884f056e3c643f290df141e27d481a8a20856f27f43e5884f002a004c00b82b70fd2269a15bc3c30fca437c1af89fd0f9600540098017056e202451c43c3867e1f9486f80150026005c01e8a1d0fd23e7c50783c312920f148b48807001a24f21e1c7e521be0f0c04584310fce37ec86b4a39a5f625021e1c7e5078521761a9820487871f9c4fe87cb10ba00540098017007a1fa41e18a21a1be0054009801713ea201c98b893c941f27f43e5862913e927f63f287e721be1acc08e8017002a004c4038805101224f410292a9128127d617c903693bb259c50449d3901608124e5d09505d624124e0c5d51bc526f68ae82049377282440391089373005c009801521be20244a0846f100e446449e450b9f1a142a4d5c80721bd142e28580950122024c27189ab00ee01e43b981170df61c5404689a5047e256c604808b128246fc4e189b58fda269a4d5c0950122024c2718f7921ae007c3e58043125200f447985e1170e14fc316862f0e2a25240468529134a28242b2811f1a262ef428080f901fa24e45b882050ebe1bec8b392f693531f2c04687eb21ae00dc5048d1322f62ef40098015002e23cc494811f0a022e243818779058619bc41083d10e5200cc4d480b70f0e0b2c3ac88410a9730e439c40b78d7a1afc5c88b510b8622c448680b70a96192a4d4c8f3125214045c487030066197432d903d003e1e1c5b0499f80ea0ad4753498f90aa38124c1cc8320222e0c241497f88620d9441580f50cda1c042788610922318ac26e49079376254414b48fb97ea03b480748e781da3ee2472c0c301d617a4576489f961617cc93e85f0910b)) (q (ReplayFast.packedGroup 6 0x1f9c427884d12de2bb43f4862d01162fc4704496f80862ac42f1896785f2397a2c3c5e308e60be43f38afd0e3a29fc4ad89671bd621346828639009e1c748b48dc10036281404c85130b0d259e5858b170cb247424adc84f0c6636221b5c7630ea20daa4a6cfd9162d252664283e4838f0fa41f181c708dd25164028b2892830b5c581493d989e2c0a495c807158d24a64038b2e91e7366440b485d90162b02400cb070fff202c59547fb962e2b1c59985c5203d1fe64028b048feb201c52247cb8c52433c2f984dd01c7038c04844578be217cc26f8e67080a0f9222ac2bd07d100f622b845500791c8e17482408d932b3c3398ada8d4b3c944c2444b88960f8a209c44b00250a4614884a683db215c0f68c530941024e5808b051a1a2c1a048c091012502561d98e41082615a2049c0950126004a0b7c16f0ca918de42b8bd50941182630085ff0212021428345e19012203c57e803715dd0f1e5548abf1522325c51e42b3878e0aca2a5cd8f09d1145e31a804f13f9142e10e800500560d140ca8e6a89df2024407849b958e00dc55c448d877e2f92232c7151f150ede232801281171f9402185f3076e0264277808a876f17cc076848d00f240342f083b706aa47ec1748051102e1fd481943b78be603b424680790bc23fcc3fd9032811717cc076848d01ca1214045914304620d541db881d1e2a1d9c72390af24e1123603d83071039121626a85f086df026c237408d900e2bba021cc11107e213c021808d0fd20be43f390531c8e0c2c91e836f077b201c545436f9f420c7e4038a3685af20ac4038783160d0b2e31f900916150b064038b02811b3024608840d011a2f6c3b980ed09fa342c40086f30bf102360468c0905960b046088c09109a0b5c3bb83078b1617c216bcb6301da17ca160cc11109a21444a88043081a20043ff862d06aa13f4029820d17161d941608309053d0b2e608808d181220fc428884f081a40841f481c705960d5c27e8f1d0b0a162c3278fed1c4224aa165c3e9100208162f885f30b161ec2046cc091822103403c87f909f9010e2068819081a0ef41ab80e720160be406e804306aa083416d8851107e1fa4046809705822d8c045807b013221342ac8cec811b060419b846f07c9022e04a809301220ada021c40d21264082019c807157100c64078a2c80432b443a28ad4803f379c57140138026023200bc349068a065416b9080802b0d1437386e90692065416b8ce6802700cc86f8013104e0054019836f21bd00560098033104a437a009c0170026005402189a7003e1fbc86b401f8066437c00f8c4f1046308200fc015002e004c01990df008620244a08807127a201410289a7129a007c3e5867910561de424d401f80660adc0098015002e437c403893d006220244a08021007a2014102801f0eb2214c2ed881b081e0c1a00fc015002e004c01990df056e3c3c01089a5007a022c00f8783063d010e15b8f0f0042269401e808b073e00cc7d490de807b00cc86f8021134a0adc7878017002a004c4ad8f19073200f47cf8bab104a2e6201ec013002a005c01990df100e24f4021803d1282101c31b930e808700cc391403da39200ce00b8015002600cc4a282b71e1e00844d2803d1e320e641118cf1068a1d0c1f68817108a45ec04582531df211d413d403d806e282401e8e4313a500f63f68021134a004c00b801512b6022c7cf89c318122502019c037141200844d282b71e1e005c00a8013006626bc01e917b071a094c02187cb0cb217a4061848512b61034685808b042609ec1928d190595121600a8017002600cc4d780371412008402187cb0cb2179c25d880b040a1d7c05b86fb0aca01e411f40b78ebe3d1a021c03d22f6005400b80130042269442190311a5a26f400f403d802a005c009803713b900ce01089a5002e00540098033011645ec4e18941007a39ec102915d207a0b2a01ec01700260054285894d006e28244218a0e8067005c0098015004226943b889a3003e08143bd8bab13690086046848d21be1a948bd803d056e3c3c05b802101163be412c825b0faa123486f8017002a004c0198f5b006e282449488f3043e04144a9811f10161f2c10288431cf500f600a80170026010c4d780331eb6123486f8f19047600f47cf87eb13da023486b894901fe347c5f9894c807b12343f690de80670adc78786e1002a005c00980b7091a437c01b8a090042022c1388929007a23cc01980690a2e007c2a5833f072a182440e90950e861f2c121833b052e1a943378d13023e1b244a483b11f3e3be482b821f020a1f746ad84848d93123486f8037141242648bd46a5891a26ec86f433b85ca0cea304c48d21be005c00a80130a96008404582b71e1e0e5419f8517003e1b8405b8929007a23cc03483ed1e6e25dc1a3847d08fe0d1414d80c3063a087430489491f96049c0eb87eb21ae180c4a9808c8c13074c00b801500260adc02189af143a102438f454b802a004c00b848d21be00dc5048f190a9610344b3454b8a2e008478c854b0676022c00a8013002e007c24690df008626bc37080b7006e09c4494803d11e601a440e90950e86390c3e582051b7636643bb8d0d211a15b4109894113da0a5c92f894906f63e7c0f1900506c611fc3ee83f321b9152e01080150026005c24690df008626bc01b807900ea) (ReplayFast.packedGroup 6 0xc5442883d709ca48cc0d08be18d8e17ca428c81d07da20540ae835315362f949018be10ab60e544284be59cb217cc3638dd097c3030c90183470ab621469798a66862b17dc2f890eb0c561b4418a865085a31d0c3af876716c62a9c42886e5097617dc2f882d1034a1b1c40c430f9c9220244b489f31042447c3f986b317ca0c3c2fb85f10186480c2ad8a11062a19443368bd30e861d7c5b18bf3154e06240d292370dce20645338be1068e2184112847307fa4e5c838430fa23e1fcc25d8bf3061e207440a826717d6299c5f083ed10c20d145ea84970426137c27280530542468a5f2c6b31c922ab4410911f0fe62f942fb8c4d0be612ec54e86190b8a2a8433c8c130a4e18040e9804501ea053c5f58bf38e861d7c8ab4beb903a205424a886097cb03a49018b630ab62f4e8b18cbe97832a94410911f192211cc1af922297730e245dbc35315352ece2cf82f711212ec64038ab0974300dc55185e71ab219644218aa4900706542f6460d81960d22304cf930732088c6788bb50dd21d442a884c51006229c47f860882d71b9c372821d0c1900fe01f816b01812e4696e936a86d701941b54883806e220a5c3c33f26d91cbe01b92a2851300dc936418786be1cba0bec037051103966a9812281230394048417182e202420b5c16b012105de0bb809081b7036c04840df81be024206ec0dd012103ce0be8090816302c4048401b803603ca0c0c01b0301061600d8186803300640c24b8380320602090c01902412dae1ce902a96c319649ad465f8cbe131c2f34b4b8cbe15cc2f34b49809e2d2a5a0c6852105294e5298b0a959f20245514a5b815e2902529cb0716062bfc7ac8acc90b7216c53245a389f6168a527c4ef15350c162538305094105ce0b98090944f08bc90d4a2183ea18d436b48018bf61acc3378a21227910f621e8c3b10551f3e47f8506860b0c14865463995ae2c9435985fb1a522c1c01b913d189d02be4008631144e1f3c5839265015e099c5b18122815f18c43e78b0724ca00dc5138639015e048a51cc3ed22a5289e31885f0944300dc5834a1d81d60d6241fc80f155918e631c87cf160e00dc17c8d11166620240918aad16c6386231cc63910030be458387cf900e1f9459946398fd218e2005c00b22d518e631c883f1bd600343e78d2d100120fe31c883f166617c44fe84df2439283e04180850f3527f631881230be603a48a949ed83c21b0a432c6312069216e534843114fd185e546885b151106860d282e706a21082091c9ed006e447c19c82f90bc6237c4fe884f1076281409186170c5a06844028b331ef630ca0d0cb2b165e2bdc74091e30cf22602091c9ed006e447c46f804313fa213c17c83390be217cc25d910502ea05f40bd8e6703f6283c43287e7034220145958af71646337456a8dc10fd2048a432cd39143a219458d4a1d9a7220145318b3316421d147564a0f89ca2f6c8434a059582201456349fd85f2003440c863120ce412498b49ed8fca0b2a400c339100127764038acc86670ccc52247ad8f561eb4009430d861a2bb24e9c80b1645271e4028b0a937b05b46ee83e5039618424ddc80f153d26e64078a808bc31784550413f827e0de2426c80923f91dae4038a5484d709ac88f4621957210ac55140c18182024219cc621109a3f147fb884d1f8a18843ac826b806e0c2208dca8104d62a7a01fc11b007d0c2685d8d8315550c060fa885f094d0446386876a817b392c05e8a550fda26e205ec309148e0e6c5138e4d1c960dec01b8f891496111c05e80190222301c1808378817b0c2401b8e4b1c9a291c7c48a4b088e02f44dd90e502ea2fd419c89d293770c2401b8e4d1f1226f205ec309148e0e6c5138e4d1c960dec4dd80bd006e3e245258407137e05d40be89c713a700dc531880514b9271e5b183399b92057495740bd8fde295c52989bb0fda3e24525840714aa19bc52f89bf05b2074c7ed86bf182602f432c8a4f189a2942184ca4707363934725837b10ae271a180c30904d10b6624e830105b20f8a180c3010671271e51381f5137612844e387ed14c5271e40489bd880e292a4ddc453088e4bb453149b9900e298a4dac42708520fc486a49af8d7e4e7c35e49ab882e215c40d48f3883e23ca4d4ca6f1ca219e401b8a7e934f270c58149a5839e0472350d095083e2f6c482469f81ce0ea41ab43978d3e1a82099c397026604c40ec919292f716cc08e450d8a1a0d524b7d0671bfd1a86350801292cf1bd437b92f7138a256e4bd85ad0e751e963d187a5002521466a68f309007222476e90188e5703443a885eb01a20e6c01586e30e560d340cc90188e3b1e1497a87be86df02641b7460d90ce130c5bb42b38e360aca2c3c73b0b5a1cfa29dc459207d0eee04c809b08d9068658b808b15b62ca40d0839185f21832186c65916150686045863115fa2b6c59484fb16662c5c2e289c70be102be5b1926d0b064e1475c408b8e3a022c53f895b07222bb43f387e90c5a36244268851015e0c3402781a101323fe42f8430d87222bb4316871d011629fc6c48851158e21343f48a990fce2bf44ad8b17148a0eec186853a815f022c05743bb962e2bf484c8b0a87230e442f182f90bc61f9c38e808b14fe256c58b8b0b1c8e19642c38ac710a237ac8e7408b8e3a0eec0218ab10116200c31689668117)))) (q (q (q (ReplayFast.packedGroup 6 0x2b1c4308b35162e29fc93083ef0e222bb41a388eb0186206473d8d8f164217dc5e984bb19d523ae354826a8e232ac456383ef068e032c3888b211cf63e12388cac715622cd47608ebd18da0fbc5998a231332277c3b1821d0fae179c3318ea518c22dbc594935513621c0427f8ece8d531aa459786f790c234b2354c861166a1aa482d8b208d532b1c59986a9182229fa354c7451446277c1ca8c8b0dce12ec7798347018617dc3778aec8c67088c1cc8d55111a2224475887d0d520ff20b7c1a502de158c060438b85ce069403d437f845e08e403d81730ca109264ad873e8087311c124871102460dfc37b838b00862dec603438b988e0924388812306fe1bd4270865312de0be44b3437f97d609263198b2914c60e2c53f8339166609248d588df158e1fa45318325164229fc1119029153109261bf824887171f9c1c54c558086099a1c5cc47071631540218c0698c703ac80585f509be102a62acffd05f10e2e57e8b2914c629143f48a9907163fea629c5f30be203a4626cb6320b90e461c88b28989312ec63a46338c66311e56d8b290fce2bf427d87e91c4d1f7e5f287de98731b8456d82bb26421de48cf4c079cbe099a319cc070c66099c427800d1cbd309e09187e51cbe4bec0074c199c721eca603d2fb0245003600682f897e720241334beb8ebe048a5f2c3e308b611640094bc1a2ba2ca207ec0fd01f22d4a5dcc39d008e078c2e281351d66030c65a4bb78ef62c0a115c22b0dd12e963558b3297432e8419b86510caa16ac0094ba182f62e9231cc63916252da620b830506a92d5e6dd83e696931efc3e382cd05ee2dca24dc66f0cf2126a59dc4fb1565239e60488e717b516de338865b0b6e1af2035c0790ee601aa4feca47167629f44fe8b4914e2291c53b8a2914ca29a48c78b5716d229cc84c8b938fd629ba5b4ca7714d2210c5b491ff14cd2da68188d2d14312d5e5d58a6496932cec53e8a47006e27f259dca4714ca29dc1298a2914d2463c3f287e710b629bc07f836893fb216c53291d514ed26c63c3935692ff132c27d8c210a3e1edc3724731946e034456f44b3809e1cc42ed86351bfa151425980dd25560552432c70705fa1c02428c3a920151f8e1c781348d9f174c36745a98b5e16a432747a7835a11fa367c8490f4d113e2278451002517661cb883c838b17640e28b828bb302fc0e281808afb1af435f857716d115d63c287b7183207922a6c0650afa15d40b58ead0bb112965338267155e4864540448d8f2e2f3a235c1f510be12321ebc5e90bce2e3c80d43c58cfe38b2133c7e506722ac45568bb115462aa43c187e907ae35a44278aa515522a0471882670fce28b47d08aa085c72a746948aa084cf0be423584a50c6249941e2812313fa17c42f9928316c60684210826705c62f2c150804f1d71129601b912088d7219417c43d7801e3efc3f283159c922ac2187c1f5075e12920afc71b1af1003e135800f1562057c482400f86a6057c724854d155e0c3c42982d1103a0c54533800f16ae2a9a007ce4902be0d4c2a68aaf061e214c168881d062a299c979855b153e003c2f384bb099616342ea8a9c862b0cfc6c786ce861f20540afc35302be1fb45588e49061e2abc4278d6905f10c3e54d815f0fda2ac4724875f154e1d643b2874305a22a7c007830f14ce38243738b930bd10c3e1ca83d682bf2d8c0c4875f154e1d643a186b315020c545578bb9061e210c0af430f955a2a6c37286e7150227cc4d88ab10f5e0b445e08e77200a2a7c0db854f099a32ba0afc7430ebe2a9c18a8aaf15022ee43ac8a9b1ab2299c0af830f1561057e4b489f313621acc40382d102be2a7a18acb63109e20640d287e5156239243f182f8861f20641f68d59120a1d0c3af8b63034a2a9c53389f313621f943f68aaf16761b9c1a386e509761bbc2fb8a9e801f1cdc1878315154212ec265800f08d639243f58ab088d7299c01b869119761fbc5588b3b08d50c564b489f30d660c545da90030dca1d0c16a8cf9100e24145584315861e2a842f186e1062a299c6ac88431562392493c8c41001d0c56428885710862a6c5588395062a11aa428cceb10290c3e4b489f313621acc18790030bd61ba437282d519f231844038647156217fc7868ba114ce08745b7850115510c3e25d84cb0bca003c533830f072a2eda007ca9d12d227cc3598d59209a0d4c4218aad15362ac47248807001e06245b19100801f33e43348751064624843e387c11232003a187c30f068e201c1f6909515610c3e356896913e61acc5518037223e0c3c553824b07ae33e411290450dd10f5e01b911f061e2a9c55886ad13e626c42f48b8f0bce01cc3eb83ed0dce1d0c40d83151ba20f5a356c0d3190d11ae410911f1c9220241878aa708d6186c30f8a9d145a132c639446b901211ac07a8e770fde2a02235ce491012184427886ad10a611aa367c80907ae2a7a304c78312fd0f5e72488090a9a2abc9798a671042447c42b8a9b072a0c3c5538853155a31f43b186b312d227cc4d8880702be1d3c4af8cf9197a01ca18ac80910ae2a6c1ca8853155a31f43b186b312d227cc4d888071c9219b436786910d8e2f045508a810c02057c07a874f12be33e478680d1173628b43048a9d1692292a187c3d71b8e37fa168c8091042447c724830f154a0d4c168881d102a) (ReplayFast.packedGroup 6 0xe4419c812316662c5c0218b290fce2bf40728b210e261d7c32986f515b612ec69740e58fce2ca41c883390246039402186e101162b6c2cc85f11d72193c32a92831c4605d45d68c4d01e50e463f38043162e0e440458ada861b34b46b440e581ca18c43f4857281cb010c04580e515b62c5c2e981250c4a2bf417c8b0b061a331419c8a5a8ba72b6c5228b1705f20c3419c87fa8ae72ca45228a990bc618b46198d2115b510de34e801287a714a4584435d93b626545a9403d908e20f401e86cf0ba6409a187c70f205909261518248859b0e641c1839b13ce27bc4f1833508a60c3a152c4d11d0e141a0ecc4f10c05058e5c781630bcd07563c78baa837703cc1f4411982f62e7a01cc5bd0ce21af2017c6a9005e105c40e8743001500be59a8b3315da29fc01c8119144626644ef800b005e1cac522411995da1b841ff85ea807329fc5768b171666288c4cc80d10bca291400586e90ea2088c752887b009200bc6058ada805f00e400586a9166a2ccc28a802f023100e600587430d5242b4576800b166a2ccc511899913be29fc01c8a450e560e6c871403994fe2bb4599800b0ea21b8458b8a231332049401c8adb07fe17145da8527044601247bf85e680731aa40928a7f15da2ccc0058745165e1d3c3a8874308e62c5c28a802f0fde2bf40ea81bb162e2bf47a18a2313320bb4603803883ab2664599875114461d3c5768f4300ce15441d781250e8a2cbc3a1847313be113c1bc824703aa179c17683d70dc619bc33d867704122244152889683ab0c34962928880732c5c57e8d931e86288c4cc8b8f0bce1afc262867b007106ee5ad830c82332bb453f874f08e6288c4cc91a10232188c0ea8017044606ec53141d594fe3e240ddc3bf009e3db44af411994fe2a640928aed0e9e1d442398b17144626644ef8afd0e4a3d0c2a88e571b26224401d8b2880c7128c07c8b90805f2b6c0178b3300161d145978743166a1aa458b80f500c62074895841b17aa289426f8f7915fa344c6a18b0a821b1fbc57e40c79be217ca031c0f514fe2ccc3a2874f0ea211cc511899913be2bb40318645018e1ba4111821d0bce1cac3328ea5148a154444688cb0bd6032c1a08b6f111e043454c83670faa3f3c12f843708722dcc4d88db6821b03d408c8afd0c06140459440c788e62ccc3a8806315da03d453f8745165e1d3c3a18a231332277c37184c5018e04342f2872b0cca3a94522890102322bf430086770c061ad433d8ed10a0e1e1c38182f30f89043625d8aed144626644ef8b8f021a08040b1cf432031043639792ab239d031e53f8a2313322a648d089630faa0f4c00b406395da03d453f8a2313322c2c1868fff1a26179c5228afd0dc604648d08e5f002900e65c88b28805f002c3a190ad0d51002e59a8b330dc21aa458b86e70dca084c25d802f031204342da85c50b7a2b6c005806314fe105c0638a4503be1afc0dd81630072391a0b1c61502c506ee3548417018e29146518aec82c70d541d980510e421512031ca2313be231c19f8adb09762c5c57681631ef219140318b171446277c57e8e47023e3a2435f8967099e075429c8e9682c72c2c2f888810c5e19b45068a4480172ccc2e28adb0312018c25d8213166a1b844cc89df0d6a19743328b0b15da17dc2f880391ef218bc53f8d3515fa324c10e8e890162002a086c18900c22cd459986e509761b9c10986e108e6288c4ef87c70f7e0bdc08681930cba19943618b0b15da19b42f8803914fe4e241118619064e2bf446d867b176500e620b915f22a600e2086c7bf0f8e0bdc03086e7042611cc51189df0d8a1af40ef81d50a9e291404488e3064e33c453f8417018f0ed4472835c805f2ccc59a86e704261b943548473162e288c4cc89df005e01942b68579098615cc75893970d8a1f1c2a781b105ee0fd444a808911c60c9c6788217074609cc53f886b22c22a6407b8366805f2cd459986e50dce1aa42398b17144626644ef802f044608741128b4918c222245bb85c50b7a23fc43e804d018e2bb426286ef0fae17a432c86b50d7604342828b29119214e467e87071122226412e8163086e04040dd410d8bfe180408193590a0d031e2e28adb097617dc06180c723ae2912063c39b1332277c09a81d918c900be5998b350dce084c37286a9162e29fc20b80c722be00bc25583550766389a017c213082e457c54c85e3144626644ef810d06f60ecc1da8a63148a0884017888901ee23e41b384cf04e62ea2086c213082e457c54c85e308e6288c4cc89df06ba030c075810d148a222447c84cf0b8a2d2401780f72199043620b8213059a08843e08a6307661aac1ae80ed22a5031e53f86a9082e2ccc59a86e70426031c110810d14c5031e3728aed098a310c37083ff14fe1b9c5118999111221f420b8aed018e084c2398b17144626642f4835b18de298c5a4804d021e497c35d8a450fc62a62637c41715da031c2f4881d0426288c4ef802f18de29147e9841516c609aa637c30d042604941d180f10caa16148b08a9901ee326a063c2131446277c061835d07660ed453180c7148931967b185391651311e224922b0ab64c32603c87503623c221bfc37f090d2dee798811d0c9d2d860768bda92cf141c74384ce8e2319d45b046a98e221aa4430895b9ab209aa475c5bd0efe4cea388c6a91562)) (q (ReplayFast.packedGroup 6 0x5743168bf102461f940218bf3082a0dfa0ddcabb09362ada0aec12305121f9c0be875f090e06ec0ae8b5b16f6156c03d823301da08d40fc8173039a1942119c7e702fa0a243af81bb16b62dec2ad815d090e0c4403d87e5047e0c348628175134a4a620ddc2890ebe121c3f28239047a0b6c11982e716ce06ec186cf8904cd0a263f3817d0672048c18687f70be23ae414486550ece08121dec7e500862fcc3f280430fd210141de84158822022a202c7e90fca010c20283bd0672048c5b18288880b1fa43f28043077a048c2ad837fa52601ea188c37f047208bc0e6864d00f6038c06042f98b661ac2005c00b164100be62d802e821f211440c40dd81ba0d5a017cffd005e105c20a9152805f0be420b8311005e0ed4087880915563f4c616821301ce427c6a88b1a821f0be41888805005f1fcc017810f165d00be3b88417076a00bc4728c2c805f00bc6ff8b20821f1dc4599810f07872f04531438f9ab218fa1c6c80f15610c4620b8771152a0ed4616835501ce084c84f8a8f1a1a454c54942f98c6a0be2180c699086d0be60fa810f076a215c7cd8b68859b4b744e7400d85f218a4427800c83f305cc060416d88c20f8c1f2816d02ee2d8c5cb873883b326a45394177857a0ad40bb816d0ab201ea09bc09701322f940e340ef960e0ce4584402380ae008c3a5804c806b015c0118035110d015e0778a0300ae287c0ec8a07026e048c186884f1416101492041d980ae160450f413780ae287c17c86ce81df015c3f38a1e814f0c4409b40a599f620aa051c5f709ca38241ad40a1866a028202bc05701461c4c43740a380ae1892050c3bf13e1015e02b81f9014219244fb40a1983a215442283c314350206833909480fb05c403d405780ae288c43787eb140601f44828a0b0cde490203fcbaf20cd01f63a180a5014e1f1c4058a1b0eb2285a02bc05713de028c053843113ee01f450586c31052029405387c50ee2286a03ec05713de10c44fb805990ae307202bc057143618c4259405780b227dc02b89eb03f237141f789f320620c0202dc2df040901663f68a230ee2194a02bc0ef13ce020403f807d00b6015c02c83a7059a07644fb810f13f60284927838d13fe105c80540a1814203bc4f383a7059a07644fb810f13f6029c29384bb1b86369413541d981de279c1d382cd03b2282c0fc80a3014e1b0c6e283ed10a21fbc4ff8a0319860e3a180c30114151016337838f8cf221ba1c6c0a1014e132c29342cd93c603bc4f383a703f20284051813501860d5c20281f983f227dc1c489ef09660b3450580a3014e0e3c1c68a02871f07e44fb83890e5d07e60fc8a1b071e21141e1c63114450e8e11d8724871f0b3450583a3082e0e3a1d1c1f9143602940538c05102d07e61668a0b03f20e3e4f5838313de0c0673287ed144619e47b341f983f2212460141f981de279c1bd82cd0602278c1c789ef066a4dbc20b88551856129c22881f88603288c31280ef13ce043c4fd808100fe01f402d805700b2370c8a6924f074627fa166c0ef13ce0b344f78383071e0e244f589e313ee0f0c19a841706010f0e07789e7021e194c51187eb1fad0b361bd82cd13c60e6c1d089eb13ee0f0c2298f651435114e07784d313cd0f0e07789e708a6286c3bc83c313f61fb4511808100fe01f402d805700b23c1425d8e9f1fae1e3450b8da5249e132c61189fe89a7217c19a841710c607cc5fa89aa88a71fb42698a22859b0dec07789e703b227ac1ca89f703ea0b3450d8f650ef2134c511884b08a640742ec44d38f06284a166c37b03b227ac1ca89f701de279c42f846b059a111c3128a2286b31c5477e41d98fde3f5c07789e724ea076406189ff010201fc03e805b00ae01642f584bb06b21c6c50d8e9f1eca1e0c259c7ed14450d6607789e70c6a013c05280a70966151450d85d50f8e1d0c97941d981de279c3f78a03010201fc03e805b00ae0164154924f09a607641ac44d393fe27ec1d1c4cb1e09076611b822d0c6a013c889815500f603d495585d509a6076429e40ef8f96280c2e980a3014e03bc505838d8cf21b0a077c69d143e03bc1cf89f70746278c0fa838d13de0e644f5837b0fc6286c42f87fb080230323fdc6250ba51f8e2e9863180fa01fc02c808100ae016c3188e9e8f971a7450f80ef071a1cbe3f789ee81df03bc2e9865380fa01fc02c808100ae016c3298e9e81df03bc4f5840500fa01fc02c808100ae016c74f80a5014209fc12989ef1daa084c051835506b60ea4061813513c51c9620b915e81df09c419f80ef0ed21c9442a89f7197a3712392c5d31012416c4f945d394461a7450f85d3071a1c922e9c07d00fe0164040805700b63a7c05280a10fda174a392c7ed13dd1c4e40789f28d9f281c2c0c7e50b011a7634e87e514451a7603e807f00b2020402b805b1d3e0ce4329ca1b0c631e0c7b24625901227ca2e9c27f04a627ba2ccc0d1186916064038a228ae72f2c3af86f525ee160c979440587da371420b89f687233cb435f4301876a0c02198c3b3182d046662383910ab61584202811900250ade198807a81cb2fc403d408b82ea2e82021c04301160adc17c80e502464bec2c042b781ca309c15b8b2117d6010c0728487045e08e43e542b781ca4acc31486e102463ae48be92831e6249e415b8c3915f90e4680a888281cb) (ReplayFast.packedGroup 6 0xbd66ab87b7188502563728539272e133c3f388f48117022c17a875f16c61d9407691b50bee13a400e80950e450bd6856808a8233268c1a98d530ee244ac6bb875f16c61d9472080ed012a122c6858b8b2041022e3b8835302320bd4203808b1346354c8958743100e294a045c08b22a50bd608c8d530ee20b44904411985ea014c4d183531aa61dc408c8299062a1d0c3af800a862b354c4d1877106a644aa08ccd53134635dc1a987710a5227740058743103a046420c8497092a42748d542f593460d4c6a98771041e0f4c18a8b1715b62ca457e8d2f1a5212ec58585f701d22d8c08c82f517a50f4e31c8af8862b1dc4107831514d629dc7788c2114dd0c563b8820f024a354c244831507a62b4440389dd0a522b321e9cd5313622c7c40383d313b926c63c1877118420b4457984071bfd0c564d183531aa61dc45938b190ebe44ac18a448986a611cc2448989161e2b4c89f8af50b8a339460981931f8226c43c583f513bf06b430049b18c02494475889b089130d4c239878309124c5456589710c0220245e18bf91f3a20ac0be84a585f606d444b44898f060d4c98c87831346354c1a9877119ba2bec449874322560b4218acd771aa61dc43af89dd1bfe1c9c1f6841b091212545ea84e518ea084c97b822f050e15642fb80c301be3eec1bc87d306990a664d185a0841f1864107861912aa268c1a98d53225618644f389a313be0c52107c95513460d4c6a9881d0be644ac1f680c3041e1fbc7c484a4841f0efc6bb8d53103a17c42f9849717aa1364272858301be1cfc97b820f0e3e0a624f3c9e713c6454c3f28bd493cf268c1a98f8893c703a41ba49dfa4ca4a0c8a9855b17a927763af86f513b713945ea8dfe85d7069417582cc87b70e641ed430b806e0c2a1bac3bf06e90b8614e82e1053d070e72281cd023a070c0ab49d7876237da4e7c253160526d62128870936306b446349af8cda048a3f9c7f3001a2c2247dc09b012e0472466c8451ab1207e22888cd04b91eae47d881e88db019c47e41cf839e2fda1dbc46d0f560eda4d5d01306ed11b6712846c934b0c34498875493071d1455e42ad83c2076c1564967812217ca4aad26516c520064008af88edf1dbc87949538112238c19448a191420b6a0a8c05502a10ede23183b692734bdc37d48f9886e3eaa472c1a10df5237e2718465016d236e07481a6909f120416786488fd3076c3c947e7886e040c23047e589be3de23f0ca7120422a8a3b5c3a706b10f1e1e380128e3326644c4878d1319168e1168330878f116c4d943bd965a29e41c18a9286731c0c594416f9e6205ec1f28feb0ab64a640b7807a863f1e1c7b542c5962a2bec934866f006e2c22160ce4b14c20b1454b403399aa18a4380400d867200343f28043100e2c1c72487e7160600cc72383bd11be1e0c72a8ab882472c0c6278acc81df1f8457840af878e2bd2019c03306a6048a019c2c1006600341de87e500861f9c3f487f3015e2bbc3a0884f01de0c7c538928114aa37ac6fd8a36863f1f94021800d109e0e3a057c7e5100e010a046c461047d00ce057800d0fca010c04680330fca010c006831f077a1f9402184311bf600343f28043100e29c44048c54811b1f9c00687e5011a010a057c7e7001a1f94021808d0fca010c00689dd0b460b0438c80af0fca337402142c1801a1f9416080428b4700341de87e500861f9c19c85a28d0710dc11f45a3815e0b043c18683156e29342d18ab28d0702343b5878304a61c243418e5486bb32dc37442cd860e01ea02bc05706b9058e166805702c5018e02b8062918f015c72b463380ae18ca2a6c2cd00ae153207ec2cd00ae03f22bac057059a15d22bec2cd00ae15f21ebc057059a0f5a44dc2cd00ae26c20b5c057059a05aa44bc2cd00ae30921b5c05706d5225616689b48e570b3402b872a8267015c099455180ae1542448c2cd00ae4dda285c0570a15223616689ae89630b3402b84b09117015c4fa401580ae00520dfc057059a06fa444c2cd1305221e02b8df291070b3402b9018802f015c00b427580ae0b3413a487780ae437243ac0571ab513ce166805709e521be166895490d70b3402b8ee28d1b0b3402b868c80e7015c166807286ef0b341bb486780ae0b344eb4041859a015c02045cb859a172a156c2cd00ae0ab2431c057222d05fe02b817e90bf015c966484b859a015c61f484980ae2e423fdc2cd1cc51fde02b8b728fc7015c75047d7859a015c71447cb80ae3ec239ec2cd00ae1cf23c9c2cd00ae3172377c057059a1bba0f2c2cd00ae07923a5c05719f10a3602b82cd05191cbe02b82cd1b951c4e02b8b6c8d9f015c166889a8d3b0b3402b8bbe8ca70b3402b87928c9b015c1668cae8c93015c5dd463f859a015c3eb463180ae0b34463462d80ae0b347f0424f80ae093a314c05712a5189602b8fd48bb3015c75245d3859a015c767458180ae0b3476843f5859a0fd2269c2cd1ec512ce16680571d99129e16680571e25126e1668866890f0b344354461859a2dba229c2cd00ae2d42228c2cd00ae225221bc057059a224220ac2cd00ae21da202c2cd00ae222a044c2cd00ae0222188c05710e90c3602b888c80cf015c03342db80ae2222144c05716ed08fe02b8c60847b015c49c4233859a015c6ea417d80ae2e220aec05716a9003600687e702fa))) (q (q (ReplayFast.packedGroup 6 0x39220afc45f15de26bc3f68a8b0fe62c2402c8ab907120adc42383970bb6057c52a8b0304a6361c23442b788b20adc50944639efa13ec38086050f0a221a22cca8b0fe62c2402c8ab9056e2c2c583845f15de19b44be8843160617fc5e1850110ea1cbc5b88aa31a5a2c12175d095120a189c17585f2856f2c1c336805915722c0c3c18e5515160d7c581845f15de19b4583878318422b3441080591572116435982b715be1c0430085a10a0603d43819351129e1054123863712360de423180051e1a207c2f485eb1d0615e42e344638a0614041af897d02fe18a411e820314aa33a41d38a70856f116415b86270be213544028b0508c63922159c2b314e1118e6ae8dcf01c50fae62980de838b2f940e283ea88bf117c02c8ab908c629c424fc0b508d340c4551446388be214c34d838f1615117e505869b1616016455c84310cda250222cc66d0846116424f855f106e117c02c8ab9154602d44ad8a7088b3157c21187f31612116441b8463151611a456685db02be29548ea8b0288d3116434d8aef0cda24f222cc55f00b22c2c22c903108d1116622c8ace8abf108c02c83971b1a157c8188b068abf19b42af463780b22ae43f98b0906f60e7c1ca83a114aa29c451b840d06aa084c11d8ec30125157e3da849f92822c2a15bc2b710722c2a1a9c05915721a8482d82f994e202d455142b79c920adc69687f8856f20cc4298b0b0ef219b402c8ab91caa2a2c3f78e2505f105de36c826a80b301641a9826a80fb0aec15a8177002615542af807c83e7215c5ea8637093e07cc15b44138892104a459cc5b1615119e03c82cd08ce17c23fecbdd12cd0ace3f98b0907420aca1ecc1050c510ace93a8a3684e703ec21b4249885e114a0d5c7dd06c5059e67986e482473e743818701040618a424d821f0ff903161af87ef15de2c0c3c187031a6e080c40f40b587a211cc05a8621136a2c2a05ac7f3161231b4109839507de0d1c09183d120e611fc23e8e7914aa0c74406826b018a2c045e5875f18ea1c545818acd016a09241ec40b5831e06ac05a8167116a22c4202889b179d03160e9818f07de25f410e80c51f6a0f640d580b502ce22cc45a88af090e0c442a884c30dc903163f98b0901860e544be88d711aa234418685510dca133426184c915be121c56680b3018a32b451b8a8b0c5e275a091c3d10b422c1c1f783d10fe62c241ca89530fda2a2c212812313ee31b41a38d87195a41cc23e844304e602cc09382b292a7027443848e18f8a1f0416a85770511048e55183ef0fe62c241ca87b5024616843f688e115162c0c57f842513ee0cac8ea867720e6254c23e48e19546214c7038a0c8247048c57f88531c0e09aa091caa311c2048c4048a138fda2c2a470c5fb0fe62c2455183ef072a1ed4636834710123b0458587ed151610946c38cad20e611f476c8273088602cc159c10b0652238445641238fe62c241f7833f151610941c4847315de31b46c3847d0426091c139831714aa0acc0914a0d901a2c12505c7ef1515281e48f854f1b221efa501cb29006e2c0a4ffc10706ca27ee0dc860093d32a5c5438a6514562a0c8d48a80910319b44408e4693ab1cfc39d8e250b5a27a2071c5f10be6137c071807a926f028c2f786fa888b022422247578f02114a01ec03d07a700dc6c2404790162a4a01ec03d0c5618bc30c8936807b00340238d17008e2a4401e8a490c2a185c01b8a89151a28ac545800d152e2594689811f0a122ef425180f90a02268c54190bf03c63cac3ab8a8f13aa207465283ed07a62a524eac9650e861d643738a9510d221223abc75f08c90c864218fc2808f00dc54588431a5a26e201ec00d13aa2a3c19087a10eae1cec8878a8515221fac54484fb13f628ac3208047108e149494d85b50cda00f487f49fb8fd62a244ea8a8f06421d5c548910f150a00dc545862b1a522a32190c9d5151e1d7c01b8a8b13aa2a3c54a8321150a003413889fb0c56184c5158a8915221c9c27d86f509763cca4fdc037151627545478a9506422a140068271151a171449b86191eea28aa190c00d152e09c44b2862f09c6189c30a8a2b1c7a2a3454486170a12344c08f84a301f21d7c37d8a9104262ef4280823d04f609f418d83210256134c36149d584e200dc545800d12ca275454a89a3150627ec31786270c2a28ac1e68a8d1512185c74281e31ed2142425183ed0d8622548a98a81103a01dc3a184fd1992299417f876309a527ee4ea8a9513462a0c01b8a8b150a2a444fd8743120a2a346948a891772186451549fb93462a0c1928ba919e22a3453288431ab127563b890f7108234b45418a6513aa2a0249bc617253512fe25f86e489cf17cc2f880e909ca4e12236c4e5126d05e627381788003001c000846c93ef10bc2ce847e93eb1ee444d847d035e120a4f9c28922d922261c4834720e61f5470982db01663d2235dc0fb0c5916de35d84830332222217bc0650b6e3ac43a785c30cb61f1c35e86c505ee19d40f1832713e3022447149efa02627ae80286e693cf02cc1b241eb83d604540ab401b803601524eed0a514b911b623684d0831b02d40c68164936313347c8426384c61f32400c41512351f9e21b92e08d7341a431cc5c700ce246a25ac4b50de9125635c84828913200458941c5833e07121e9c79309050c5606580d30119) (ReplayFast.packedGroup 6 0xecc12041c586a61fbc1a983a506122c2c1138b05038a2c1c02e8aef1c8e2c0c234c78305ae180421180f517fd0d4e54583091616089c58281c5160e2c0c3c18353175629521a9c30916160d4c5808dc31c910d4e1d98309161639243cf8c168613089c4668b04844f089c55188091165089e6088845138d071620b898e8357084c049405d844e01720b3c39518f9017602e81ab151503163b1830880bb2c2c3f98b0900b22ae40b3805d14e20e5406285fb0f6a1acc1af843106ca2c0c0e2832b05ae186c0db8acd091a1b3a184c4cb18e617ac2f380cb0a9a1d2a02ec7f31612016455c805d14aa0e7c0d58a8b1606089c58587411731089e3f580c483571fbc062405d8c6e2c0402e8aa310122c2c4218d59061101765818271067e1fcc58480591572059c02e85e3081a1e7c685925f06aa030c5458b3d077200ec51b80f101f62f8c21189ef02be1b9c38e81ab044e114a0afc743181103ee0eb80fb025d03161a98a7102be2c043508b0b018a15b4704857882bf031402e862102cd03163f98b0900ba0d4c5388059157218ec062839f14aa0e8451b8389151616b43a18b0102be1b9c6218213159a497c86186351026162436a40c58b5a1d0c02e8059157218ec580835314e20314359897d20c61a6c52a84690dce084c802874b1c691a6e02e8aef00b22ae40b3863b0b5a1d0c50380c520c62c04359897d1a961b9c62190050c7111a657780c506a629c41d383b908d22a2a2d6c35314e224142d6463b86a629c431bc6a116162014582875f0b5918ce1f68dfe8b5b30242d04353818a1fcc584805d15de016455c816712fa0e5405a8aa320c618dc1a98b010b5a416c3b98843103a2c2c1f6906d08fe11f43c9868913bd0d4e31b83531516016455c87f316120e5402e80c502ce2bbc83180b50bc61acc4be8763047e1d2c2f385e9189618c426580c30e620d146868acd0c66226431a8a5520da0ec44eb804f02aa074c07a84810c021a243c9463780ba059c2b685ad160218863a78ca68b5b016455c80b51546419c40c8843161615e64028dff16090d4e02c8ab90fe62c241ca805d018a059c5779063016a2a8c3599129043e37ec2bc856d20ca419c1a98def117220644218b0b20da10dc18e8f6e86a71fcc58480591572059c05a8aa30af215b4833805d15de0e5406290732252041410f906320220d4c585906d100a114c5828dff12fa2c043a7816a86a701743f98b0900b22ae40b38aef072a15e40629129020a418c421835316021d3c146457980ba1fcc58480591572059c5778395018a41cc89481051bf6087c83186b312fa0a2445d81e7090240443c9891f00662c0a2afc213139e09ea234cb9d146d11760da89fa818b15e4538805908ba210c585862100ba059c23486b312fa157c1f6881320ce15b42d68b01018a1d8c24f85f98e9601ca2d6caef0dc215b453880591572059c0af8b030f063e742d683251e7a3a0c24185b503a61b5c610805d00b22ae44be8acd0c6a28dc6398f2f0ff516b60b38a5519ba2b3427087150de9157e02c845d10862c2c55c84350866157a062c57914e2016422e884316162ae421a84330e820314580457980b211744218b0b0c422ae421a8433081a157e40e8b030e8601740b38aef0d661e0c50387bf086e41944898c210b8d11a602c81670f6a210c58586370c4111763f98b0900b22ae40b387b508ba0e2454586370c42284a22ec0591572059c577842302be1acc4be845d161620f448287790e861fb43e08a0716062a2c18e87030e0210bc234445d90323bcc02e805915721acc4be8741086610d4310905b081a419c5808a710ada031424f832108ba01ce03985e8893f400c06986e3069103160b386e704460312234c68d10e9117e63e824b064211742f4863100e61b9c1fc87e288bb179422e874a8643179c37482250e95059e5838167209a29c20b3c0591572127c583405d864229c456f816700ba2c2c02c8ab9212a210c1f680b515464df4757432180ba2c2c175c905212a0c84159c40d04d5059e02c8ab90fe62c241ca82b280bb2c0c4048aa300ba2b348188b0702ce2a2c3c18c210fde2bba166c3251d5a088c6958d4a82cf2014582816714e20bac5b182cc85d7392402c8ab905d62b7c0b38a7101da403c5778805160a017422c890f146d059e02c8ab90fe62c24218816707120bac5808805160a2b7c1af805d0d6625f405a876322522a8c093915308b21ea430986091605116603b862b01d217e462984e8824f44a41f6906708fe0d1c4fb856d024e063c4f942eb8fe62c2402c8ab907122b7c1758a71016a2a8c4028b0505f31d7c6ff83ed20ce0d142728b6485d72014582875f059b3024724416788b22c1a02ecadf02be2c0c0b382cd00ba2c1a166c0590c4e07141758b0a848b1fac57741c58fe62c2455c8a8b07121d043c18e550e020d9430485fd15dd059e56f845f08d2059c0e28905059507163138167059a24140718b0b103a20245518c0920ce104415e901509be2e144ea85ad0bf2084431d87b3192609140e28492859b016455c807900ea454c979840f05f1059e1668767059a2c043a180591572189c3b28b6302ce038e24280e282cf059c3d881a501da115417c42cd8c4e366416689cb059511a67c68ade88bf057c02e8ade856f12144b3415f82be2c2c15b8459a062)) (q (ReplayFast.packedGroup 6 0x423c5834245a2ba21c20d5c09314e205f455c80b5154640f45838271160a2c0c0d5809314e21fcc584817d1572017457f897d0ef62dc4130824515be0dcc1c787470b8632ca1c7cf430dc20e5416d88c3045234721b9c25910e109160d5817d15721fcc584809314e202d45518395040f20741f68f8120cd06ae0498a7102fa2ae402e8aff016a25f43a18bdb0ed206245838cfd0ef615f46598b7104c2170c11f88d11216081c2578732812705f455c87f3161206ac0498a55073e0dcc5838325048a2a2c1c7855f1a150e3e0498a55048a2a2c0be8ab9134e2a8a1b9d0f7071d09163f6838e81270e3c3f6838f0fe62c2402e8aff048a2b7c19f817d157225f4545838901260dcc2f385eb0cc619944f385a107da1e8423f847d194a078c58380d5064622822d0ca8b01260dcc2d0881d04d61d0c3af86e51601024e1c781ab067e05f455c8423084a10b421787e115461034685821304761b3481e80928d9b2a8c410872902da0aec49f8a090b1e114a1b9c7f31612091456f817d1572017457f8a8b07120e3c0d5897d06ca03d41b983ed081a38244fb847f08fa09ac85d856d03a6078c0f08d59146e21041dc8de1029e2c1c566804506461e4c26585c50a4a26946bd4373848a2b7c1c78821151616845518373160209ac6ac8841160e1fcc584817d1572017457f838906ca0d8c0d5897d06b6465c1098a371aaa078c07b847f16060fcc12c88828b431fcc584824515be05f455c805d15fe0e240d5833f12fa0f446859197047628dc58081e31ca611fc24082cf20be19221c7c7f300ba05f41c741ab8fe601740be81ab071f2c2c2d082cb071e2184310c759181106ae06187f31612017457f824515be05f455c86210cc619943f68a8b071217ac25d86cd1602132c37987430f421b9c10981ab06aa09c41dc8a3703c604d443480228f431034704876504d51bce1228adf01861fcc584805d15fe05f455c87ed151617ac25d86cd1602132c56683891812207455183ed069e06846c384250356091c23f847d03c60c5c6778a368d9b1b34604881d04d6068463a46cd97b61d7c3b9819d04d637a44188be2851f171465942218dce21a444141ab8fe62c240be8ab900ba2bfc3f68a8b0712030c52a82210d9a20641aa81ab1082084c0738b07146e3da45b581e3051d1b360be8ab907da1034551826b13a235644208b06835720741aa915317b62fd40d5422194aa1fcc584824515be05f455c805d15fe1fb4545838901861884332897d069e0f3440e881901ce1d0c420915317b62c1c0498b01064a352c82b82211906134a310c2450bd22b7a122c7f31612017457f817d1572188457790fd146e0e840f182450bee17cc05184bb0c2a2c043798053181220742d083ed0dca1c5c87b8483160e2c0c38f83170f720c943668a54848b03b412285a1059610348a94245848a18863f98b0902fa2ae43d080eb01da28dc1d0862113c21ea420691530fda0b2a3d4c7ed0b411e8602e8aff0bee12ec05186f318124bcc2d084df21ee2b345838d2f16051bce6758b00814717dc05184e50de64bca398c28920d515f63c28cd08ad31af42ff85910af914863cb8b0286d30e54015821d0fba3e1c7a886e90af61f8a17ec2fd113a279c06a81950a410bf645384371eee0bf41b4450d9c121a7c2b444b18752382434f850c86e72c2c2588a3706e629540be8ab90dc6269c54546e38d3e427a258cd19160e1fcc584805d15fe05f455c897d0742078c3718a5504760d6c92f8dff01862a2c58284251b0e32b409a80fb2022120412380f7008a0c5c14d871516062b3412c84b119f91b8e0be8ab900ba2bfc4da8f688d37164c184468f83b6117423f404b97360e44025847b050118ee07591968c6f0c947b48e8507da22545bc462182fa2ae402e8aff018603ac4b58a368b5b4e5c267448d89ca115e66f881c86c33b4c14642d78f4221043ac8cb120ce10445d78c4482fb05f45814299844600520e2c4d3118e1b0a0bec7f316120714538805d15fe25f414c840708ae2b7c0be8423089a111c2098b0b1516163c1c1880506c62c1412c825b05ae19fc7a185d31f0e15e216bc423080e263c16b417d82fa017457f845715be0a6420381c514e225f43f787eb1c220f941f18a8b16162c1c0ad878319aa16b4402882b205e2c1421f8dc91b9e1c043818bab00fa0d8452a8bef09622b34246858f0b7a4ca4944448d80ba2bfc4be845302ba217c2548b0102e212322d6cb0b0f06017457f897d0cfe19f4165870304b6114c42f85799bfe2c02246c715022d05f614c817d0db22c2c203898f0ff105f614c817d160a201436c8b0a82fb0174583829902fa1b645858e4705ad05f622b8adf15de017457f832f0532101c1e881c514e211cc4be845d046605f45858845178a2c04381885f05f6114a0becaef00ba2bfc239845d05320f441198f9d065e25f46d5870305f605f444b445785321dc458386d916161e0c1e8847300ba25f4381870109e2115c5778e470a0234dc300817d094a0b5a22bc48d01160a6436c8b0b0ee20714538820f0c2a153416b842308ad15363f98b090cda209c30887ef01ea1f54545448d85321b641654401899617145da86e5044608942f385270e56176447843538076010214cd0bb05322c12184c68f080a249a0f2c78503c9089e200835b06ae) (ReplayFast.packedGroup 6 0x37f44298f190b5e1b520e1c37b10c2393444e87ed24c2013c38d8a730fde26a453781c325f2211c4028a790eb2187453685d7067a151404c87a309aa3d7433392aa8baf175c843461d8bc6201c2ff805d09e218744fc4847908e349a44ece4d009e1c6c31a86230c5e29cc5378a6d113a29fc01b87db032d2276693862314de18d40ec88611c9a1c6c1458bc7100e017430080f502df1d644cb801308b605ba423c7590222421a1cbc71b0516211c1cb4897a3c61c0c89c4887900a1e02438c809016921a64048042801b00344f443bd801a0ef2430c00d18fd0b0600682c0858b00341624841801a2762354c00d0d51015e0068056801700340054529801a14a241ec00d16bd20e6006928e906f00345a24833801a4892418c00d19e91fe600691bc8fe7003489547f1801a42823f4c00d1f1d0f3600683cc8fc3003453047b3801a2c523d8c00d13291ea60068ac48f3b0034430463d801a18f23c0c00d16590f2600683c88ef7003454b4741801a2cc2399c00d15b1190600686408e4f003457d4643801a190a390c00d15d51c7e0068a7c8def003452146f3801a1fc2366c00d0e4d1b060068b268c53003438f45bf801a2c7a29ac00d0e410d762f985f70c2a266a19ec71b0a6902be00690c1152e0cf456240a9a182456405480af1a52491a0b0c7030e02335412d86288173096c12c803307b2140c2808415086e23f448d88bf0b8e1efc928855106ba058426780c9017100ce01d80328b4f1cec03e87388b431e742bfc415127515e61c483628adf0e541a343978bb618d41cb86d48abf1d0c5638b2914c62cbc5fa929116651536762854d16661dc45638a4500860e2487e8a7f0abe030c074834717ea32f22afcf731489153e20688e68a9b0034522861900861ed43f7854f14fe46842a68b210abe1aa420385f301d2427a2afd00f018603a41a38bdb1979153e006914d24ea1aa22a6ca7f0dc21ed452286191ee617c406180e909760d1c51c917e8043008456b4521806e065a1a1c3430f5913f60f087e8860b00dc40781968177083405d429185220c12246cab7213228ba205cab50cb22aea1f5c5b30b4e1b5a1e3caf3198a2b42165c7ad198d09a620584fc84cf026404b83c6848b0aec134417d8f260df4241901107f21a0a05ac267155d010e0218b3481270fac2f9405d832e0b2c0498a7102fa2ae43f9805d016a2a8c1228b010ebe123489544af842631d2246c197059605f455c87f31612024c53880b515460914580875f072a12bc1f69067068a04442468213179631d48dc8e1520b512be0cb82cb0af2091602e817d15721fcc0498a71032e0b2c05a8aa30dee1fcc584817d1572024c538838f032e0b2c05a8aa30eb209142b69086871f0e5482842458f6a0914566805d15fe05f455c87f31612024c5388395032e2c2c1b9880512fa1f8c11f830d19e2238c1c784af0a4210d43a08477086e1fbc6c98aee8a43017457f817d15721fcc584809314e20e540cb8b0b06e625f411f87b5095e148439883c5086d14860cb8b0b00ba2bfc33e8521105512be0cb8b0b00ba05f455c84af15161fbc5818e4726a112be0498a710fe62c240be8ab9072a0cac581438f94aa1c6c3da809314e21fcc584817d15720e5402e8aff068a062c10981e3146e013c1c7847d062e0ca41508da707622a2a1c7c17d1572017457f81db032e2c2c3a084330fde10dc5818d3715dd0dce1fd887f068e209c7a84245832e2c2c40282cb012629c40be8ab90fe62c2402e8aff016a2a8c1ca897d03562b7c69688610eb2091425d8456848b05f40cb805d0fe60b2c4be8b0915fe2ae40498a71161620140d58adf016a2a8c69688610f6a0e5437486e5044a091439b85bf203e247435e851f146e2bbc27886190a9909163f1875310fe0784498843508663c2c04441ab9e86394c62184cb176a2e6c16a8c73044617643f1887b0b8a4bfa0cbc17d1572024c53880b51546065c81e8b06832f06ac580809314e205f455c805d15fe02d44be8763032e322c3a286e7043a0dcc122838f095e08fc4758bb7054d12be02e8aff176e3ac21c7c09314e21fcc584817d15720e5402e8aff07f63d441a342a791a2242c1538be70e65091612281ab160205f455c809314e2065c3a2854f06e61b9c10e8c8b0ec602d422988d3121a0a9c2b78bb70e650dce3c08f6a832f06ac58087f3161220840498a7102fa2ae41ca805d15fe02d44be8899127e2c0c1b9855107f621fc0f0834726aa120c4fa81970f7a1c0412786c086e72c0c4be87f31612017457f817d1572024c538839503562c0441080b5113224fc3b185390afa114c0ed824505af3cac35f823f032e0fec1a34245812629c40be8ab9036e06e43f69129151506561118cf107b60d140ca855083cb1af44f68737047d06ae410817d1572024c53880b5154606ac39482d7113224fc5838b030ebe017457f824514aa0dcc0f285c5159a119438a857f15bd0dce3af809314e205f455c87f31612017457f80b515460e544be881d07da419c1a283470ada084c0cb8bcb047e1c5416a832317522b320f2c05d15fe05f455c81e50d7a1b1418e81db08a6226c78d41e580ba2bfc3e381e50f8909160498a7102fa2ae43f98b0900ba2bfc05a8aa3072a25f41e58325103a0fb483384830ada078411f41ab960a2c0c0d58a55048a))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1e1444d843711ee16b437287510f6e079210dc11f0a021e1c7278cc30e223b4c78687b709a6226c10d849a890b148419e8a731a262e4a064ce4f0cb2179c26287110a0a11ac48488ff019210542a8853888d71414480890909361d6c20a433d8a42336c4218d2d072d0b86131833c81b3148417080d886ef110c885427f8f1e2f3a06cc0d914e61484421905b19b5076637a86fb0e2a271201ac5c51d061efc3e2831d006a13e40ec867508a221f413f84fd03c639cc97f427f8d8a42a411ec65d0f2500d62e287c5063a494474185250a3e39cc80b8c130d8a19d4338865d006907662e286c31d2213f206cc52101b229ac53b80f99a522e4a06cc2630e3e1acc0348a6914f629dc4b0852101f2011406c823d148e0c943f58a6f03b209fc140811f1a26094437f8e8319920b542b483770cba06d4269423d8a4211ac1318a69009e1c5451481e30fd61acc53781d9023e481436140d981f2011438f826314d21acc03480d9009e28a40f1813501861fac633863c81f314841318a6908d6121406c87150fd61acc53781d9023e1f6c2788a6d0a7e18bc2da8c7b1451036638f826314d229ec35980690a2a1b8453b89610a42291c19287eb14de076408f8d13177a14042bb862f1452078c7b489c90a12128c07c86c31e56225411e80d90c9115de53786b303b229b431e86591c9e330c2f38ed31696049425ccf0d1cf912163f5852104c629a453d846b090a291c3598a6f023e13c429e85b51422352c7418cc30e86286446f8a6c890b148438a8f0314da1f6c5c9446b8976138c53686590bcd0e5e01b8a78870b1f4c23582c085c3408c6804263860a1b64533419183221dec1c287e081331f042bb87c481032184969806910c2393455f8a69073628bc04080990fd22ce42fd82e115661c6c02786350bb640cc1cb8ac70bfe163c3448a2f0132098c30142e180d221847268abf14d20e6c517808101321fa459c87ed158e313c68f8fc1036e098e3838865103e00140bf409989e21fbc28b8b3b156d02064308abf01022acc56187ef156e30843c182e0810321840408098845f201c349409985c22afc5fe8ac281030264534839b145e3934027806909e2165c31a84ef153602048338ac7103a20144aa8ac0813321840348a69073628bc31a837b1c9a013c55f84f1156a02642778a9b0fda2b1c5028ec70e06091c1b584bb0bd6030c1a081550dd24aac55e822f04c50dae31a804f0a7a3f242ea85cf120e419c5f2409980d221847268a69073628bc31a84f101322af42428ab50d6625b412587ed158e28144038563097212ec801832080c319e41b5405f80c2017a358c0af1a750b6622382d88b4f199c2d346458c8a1ac200cc645003119563228b82830319140c041858c8a06122b2c6450ac915ae322856a830719140c1405d8caa0172328c65100b903ce079805c82e705cc02e455d8aba01720bac17500b905ee0bd805c8aaf155c02e46a78d4e017234bc69700b91a4e349805c8d231a4402e45618ac20172351c6a300b9154e2a9805c8ac7158c02e455b8ab60172285cbd10e790dae3c187d680bf017c1b540038006142a32bc02711c1112e3178c6282d73c940b542d9875e0b621ecc0af1bf10ede08383d8870f0c4c1db40e58c4e039218ac70f102103ee1c380fa804b009418a4137889604da07ecbe901f9051638a81448c9f00a4441461d8a42227a2ebc02710ed174601487fa8a1b0ea428645af8c5e278a2d4c71526e5165e31389c086b30ee41ac407d857a01f2294cc290f61124e2cb872688d34224360428b9fa21e020fdd28b0e6507e68ef85be838749cc390419ba342010a0cbd2610085045685e8780817b02f43f0409989ae3f2201bc0371016065a034c1c3072a2afc0e1839500d2187455b40698132070c1ca80691f8d02660e183950c3a06ea037c64f00b901a60e183951c9a21841bd87ef156e06ec03485290e362b0c23482e080d321840e183950fde16bc0fc824703860e547268861073628bc3f78ab7009e2aec1bd806901323d743178ab5022a0a2c5638037032e102c037411580d2070c72688610ba20e541cd8a2f0fde2adc027837b01323d743178ab5037613bc2ff8a9b09e214fc25d85e70bd6102c061805d029e07ec0cd81a3174101a60fc8e4d10c20994034824703860e5408a828b05c31fb4563428b9d8e1c0a08ac115038507e60e183951c9a21841cd8a2f06f6124c14581f9022a004a0fcc37b10c239340e18395073628bc2eb8493009e0b8414e87ef03762adc04c85d11eba18bc2d4822f156a17fc278853f0976135c27085e70bd601ec20580c303f201722d4c1c3072a0e6c517837b10c2393402784930ba20a741098abd0fda498440386e900ba12ec2d4853e8baf1fbc2d7c0f50376180455b4493809e0b8414f87ef03762adc8688d1b1a0a124a0e1ce4d10c20dec53483a11452187453781d90b5e175c535804f067a498484481c314f61804234880901ea14a45338e3706f1175e30e85d714dd18763f788608baf17ec0ec8c4f14ed16be12390890b5e2fec53545afa112091c53483a11452070c19e92611de21c0a19ec7ed10c105be32b805c822b0e5408a8037032e408c42e411590c20e541cd8a2f022a025c930880700ba202454d880502de2b020e1c8611c9a1c6c145804f06f622740e181eb0bb6) (ReplayFast.packedGroup 6 0x6bc42b88090fe602d20e7c6650cc60ff418888e88387198c73985ec835f006c0f9819b10c206bc2038870835f00b440b4159a456004c34b806e820f05643a040db8e72156c03d401b80360e0c06c8a7f005a2184404899314cd00b6016801b0fa61fec38f4057820e041402b402d81b614840e781af06f6218406d8521108a2d8c01681ef094211340dac80f0169036e0cd81af10c2201440488070f0202d45b1802d03de036a0d7c01b0706036469c801b070621845b1802d03de06bc0da80db14cd06d606c8efa835f036469940db82ea11540d380db0ac601720acc7830d81043e311898a8037006c0878a9510c211cc7939334821f006c3da8159021e066c40283bd0ebe20243f98a80832737fc037855b17a905664308c3d003505160ba8650822f1584036c69300dd006e3bd87d310c2006c0fa81170ae2043c0cd806d05820dec42b92fd062e0cb440d87430f8e16d40f686db045e004a089c4230289006e3bd801b03f6045c2b88a65151a043c0cd806d03f21f4c4b28861100a0ef40898617041e06ac0e14113900a201c4b28c131012074c0d58a81150e044c8a941458b8a11cc4138ce51826074c0c981af093a0c5c3e387c50ea21d3c3c581c4821f01b40878860822f1dec3e9837b00da21841b882c0822705d446d40a78ab601ba050ca81101e202441a408f8836045a00dc01b00db07cc0cd88611012101c540401b8ef602842b887d300da07cc0cd82c1009e029c3118a910f06051400d84bb0e0213c4089853c803702840f9877b0fa6029c430819b00360564543401b8ef61f4c0538a91014215c4430801b03d207bc0f9819b0f06023c0fc8a650dd20d042f54145814207cc3bd87d30582029c036819b0c46013c28781450a7a28442d2880700dd051605081f30ef61f4c0538861033605140acc20f245d0516430877b0fa6006c0f7806d151a07cc0cd80a7152202842b881e90f06023c0a2807b058e163c0fc85fb0a2a25940e184ed108e17642548f550e010516287809b0fa6188c160804f0b9a378c29e8c41100e1a8c037408f8fa6188c160804f10c20dec38a81451f92023c2788013065a1c1414f40a78ef61f4c03686170926218400d81d3014215c454681f3033611cc36185bd15221e0c5fc8809014e180200dc77b014215c43e9806d03e6066c430847315221e0c00d84930c2e18044048bf91a6e029e252882a8037029c3bd87d30582013c430837b0c46262c0ac81b518b2006a0dac77b014207cc0cd87d310c2083c40283bc814f029c0f9877b0fa601b45468861058216bc0508571033607e40c4804f14ca0e6c4b2847306f62a4441787830ec62ff45fc8eb109e2082c24986170c0220ac0da82fb0389082e31181591bca01746208a110a79029e0f9819b100a37fc1de40a18ef61f4c16080a110c21da40538855061d028643082c10ef61f4c1bd871b0142013c19a82a104163cdc14840a781421c6c19a80a68523028402783350e3615f415041f38a4221844d181cf90160ef2036c2c10ef621841bd81cf052201b42ea81f285231f4c430863503ea215c36f406d8c6a0dec160804f10c207d40ac8c3103963c5c1c285170a7a288434c830100da0cb442b91070521145e160886106f617542e78013065a01b4148c29f052e0e2c42b8290870b0b04027863506f621840fa8c3103963c5c287860b002601b4196829f0a5a215c36e41cf8fa60b044308385185e145c0e780a0908f1f4c24986230582013c28a896514ca0dec3b1884b108e1b142c985c30bd2034c1a0889100ce1ba43db8909098a141438048478fa60dec423484b8d7e211e0e98d3c8afb082c9758c2a84ef05d402e4133867e0e040998743187a09dc3a1880506371fcc8d540638cde018a13bcb2f0fe649ba099c3810c7a30f40998b2f16562bdc5918a3f162229748f186791f3a15f479e87c10c020c6c07e4133928a0e6413b813287330cfc1cc80bc84ef1e345d241339e0e201458b8a6316662bf4522857d1e7a1c0c7ce87c1221a03f413b81328df31e7440c43818702319c27187150df2084c5a380c30692211a1c0cf1f18ce1c542718b471cce3e341c087d3109601a21c0cf1f18ce1c542718b471cce1c7c37b839307021ea43bd884b937e09aa423c0d91a711b5684382d0829703cc328413f8db61b5486c814b027d204634986d68ff70e0437b44b7896e3d323ebc35706b608ec1e64037806e010a3bac0f3103a1dd483344b58e1e35fc32880f3096a01ba3d1c0f101751d5e23684b08ad31e041cb856881770fa419b80ba8e93025c05d81368e7b10348108be301e20d5c1ad83a717151a8e35386a300251a0e3328ca28c7b221c02145ad80de47dc02e45979d56358c93d86508aef18bc5f84569900a010a29fc4f908fd14964d988fb0ca1141e206885089f307840ed8682890b10341d54397806e1e0219ecac313062b02170caf70e8a2bca00fc01f15d108f632d823c855b1d243a381e1055a0a243ab42639826076c2e289ed0a423a44410811f09ee219c42581bf05fe41fa07cc50701aa229448440d9867a29cc53b852101f2121406c8521067a29cc53b89610e061c045c9866f10ea2f7a06cc521067a29cc06c866f17250366290833d14e60e5c8118a7b01b229d41318a6905c229dc4b08b93023e140410d81e5035a06d460a41e58f0e)) (q (ReplayFast.packedGroup 6 0xd6c11b8840829f19bc3398afc802300440a781dd029e425487e8839002237fc40e8743029e425487e852109760e743728ad115e634a458c41dda12a454c07687eb060d053e0088dff103a1d648a980ed00ee35643ce814f06b60d5c1d3844d0e45053e008881d1ab21d643ce915301da403c379401180221fb413580110fd6004440e8743050642540a7863b090a084c3738c5e829f1d0c18380c30d62261c41c401180221fbc40e8819002221440a7830708921e720a7d04d23864134098d1e3253901b62ae806c802309a40a78a05018220748268743014649d40fa8a99164229144cc8adb166645fc5978afd01fe13246868cad04262ac468580c3002204c407d81dd0a3a1efc3e3877f0f2507d683c81f481472d84051426984ca206440e874308962c8437284bb04d111b637391308897053c132881d10321e745fa88391d72112a183c6410be5053e0a786130f5617c425d846d22fe43f423686130f56014c40e830705720ba417288310c520a6c123889688db403c076909e829f099440c881d0f3a1d0c0a78bf509763ae4715844b84d6201c13b439d8dca2c32132c81904ca1e72134c839029f17dc2f880ed0c26053a120c269073a09021ddc0eb09d9090613483bb12ba112c40e91531bfe1d9c3b280ed06b60d5c1d38241089b007472c444b9ab21fb43ce43eb900e010a1ddc26907760fac1cec40d0739104e704840d0ee6139447285f687d7425431e41eda12a0e9c8c5925f045a0d5c0f691e10e92060424943bb85660e5c37c90f70c7909a613492750ad209a41dd8627056e0f3420e841f01c90f368a980ed06b60d5c11683cc877715a46ac82691086010c14183bb01da454c2068e09100e0f062ad85ac83ef184c2f887fd1d721ce460c8e2503ee0faa1ddc8430086201c2f985f7050b1b1c75c806e84d30a1413443519a521b02142cffd01d63dcc162873301d63dcc225872684d30a142b48d590f3a14843d9877b0dee42646b641fd881a30240b691530ece1d9413481fd01da0f340d383c1045a05c410285f70fd613543204285a1ee010c2b48759181221c2141c0a30a9e03b45ed92f3103a139447242658ed24bcc051881d00ee01e41a8876c8183104c3f680c0837b1e947a240c1818211341328077081a060e6048819029f2fd43ce40c18506030419983a1149d0306226826500ee104c1bd8a1d01d6141c42890fd08da08b42fb858309b24aac06081bd029e0a141bc87ed09d60eec0c1811d00dd11b622680eb0506104c50e846d0a0e129487b85f70976143c28b87171579145e1cf92ec8a1f2b1c1cf8a6289db137c7b844a588260a0c13285070fda0b443544265a4ea0992250c80723850996250840d050605e41328213034208ec25285f7074212ec3748abc84cb113403b807906f6104c141817901ca128482682650ee624dc867426580a618a4154829d04ca25da252c28302f212842068213034208ec2fb8a3b09761ba2250d04d089a01dc141841306f621441aa9153042604540bc823b1c020e845208d0d14751136141841306f63824428835706aa03b403d823702f111260768bf4873b0e7405a42a980a618a4150428388261ea41548282873b1fb443442a98eae1bdc1ce87e1055208ec99780ed1c763822141c7a90826112422687e1073a1bdc07588510c5e0a0c704444d8892104c1bd918b0fda010c22680ed01ca01ec40384a10f3a1dbc2ad863c894320645d7840d0b5911361ab85f709be3822224c4130fda104c22487ef0e4d11260218807008617ec3d4837b089203b407586f7073a1f8422684930b5a20143c091530ab63822249c0ed081a4c1c604881903da01ec2c284d921d601ba226c0eb0c8220e475c85ad00ba4c1c1028c08889317ec021837b06ae17cc2fb8e091d72162c02e806f102a0724363897b0e72221a209c0af21fa3ff493a844908261c9c399844b989e1b02209c0af06f6104c52780af21fa49d42248ffd07124a6a224c2c503760e2430b4413881a402a1fec19116861ea2096c0c3025a432452243e78f0a2f3a1dec1dd0f250e161c18e6700ba19442c190ea870717cc2fb86c70b0601ba1a0c74306821dc441087430fe609aa1b8c6fb04260d321aec743228d0d0642b881481af279c06b43358cea114a124c42d04910cb61ca887f11110c3e337887485731ddc117c07b0be6069440e40bf845e02fc20382d0817f201c11780bf061e0b4409c8e3283f7017446c83e6827320748a9876502ea09dc2d584130d5d02fe403881d0cda19e40378651017e06744a581fb02722f6a0fdc65100de08bc6cc8eb911b217c42fb861903f6399c81082d0833b454c6ff819d0d2902fe40e865100de02fc8a9813982ea0b4205fc585096e1d0c40282d115ee05d430a8f831ef201ec30885f30976135417487ef01ea027c05f8139254a112c15c430f900e194441582d102ea454c8f142c18cd60a461888920845f20843ce8819102a0fb43d082d100d24df46968eaf1a7107ee41082d10fe6104c2248c1d091607ec32085f3060e09a47338651041716ac02e41fb8d4601bc32885530aba05d4134814b17b6324c1ae41f98ac201ba0fac805258d07ce3738ae283db42d404841e98ab61cfa0d7c17503361d74079402d90c21dc4016419b8ac61ce2087c623009e2854087402d83e6066c00d802d10c2) (ReplayFast.packedGroup 6 0xb4076900f03fa030c11e82b7100e099211ecf831ef212ec0184135a0ce0ae47f7881c81db04d400c8627002208f407682b70be508f6403823c856f399c15b81a5081e324c07142b7a2a6115403a80e2847b04d400c8627002217cc733805d0ca2158434b8013047a07fc19b41358032189c0088135056717c4158c5f31cce08c200cc01905473244120d03104d50066008801901ff20f402180ff100e07f207fc0110e3e1dec37b8dfb0e4d006600c824101fe403c30985f1054637fc3af84dd09ca069403d82dd0e7e161c2b242a38186014c00883c905460fb40d28c931e6e18a41818b8713f90a8e00885f100a60f24016881d0e86266c00e82430c520c0c4fe8807158e2c8456d8b33050b0b3453140ff84820064008802d1e0e0a146ff83ed100e29fc5638a4515b62a6457e91851f9603fc02883671f9a092439a849a850b00440168f0700320a144038a7f158e2c845228b3315322bf407691850ec6142402880ff085a419c21b8c770ada08fa142c01104821ca400c9153103a06243a18807005a29fc5638b21148a2b6c5998a9915fa46143b18d210a120144216864d037e0a0e2e087be84cb29fc5638d251561090609a8019802207f400c824104ca37fa120c01103fa0904132c1ff0479090600c801103fa20648a9820d047b0b44076420d84ee05d475c8201a1d6194200cc011003207fc1354019803200440fe8819103a2f6c072817522e203b2072c651046243aa00cc01103fa006407281ffa0ce0e145d78e1d07aa017200cc01103fa206440e801901cb1ebc076880501ca2bda0fed00f0d2207de7338650803328148e0801914d62a145188adb01fe45d200cc1f7070a1ddc1638d990e8600b400c80e50846216c0fd8e671d5e0a142f940e581ca07de53c8a3f15262cbc07f92b50fa90066352801901cb20148c2401990b63b9423a83fb0f821f1c412877f0b822a641448248802303943f6801101ca148420680190183203c54d40198022103400c80e521fa148485380c10022382400c83bb01ca43dc93a840d04d61ca42908b4f060a07d6290866f12d22ab45408a9d08c6098a0ebcc4f157d071e9a98a9a82432b6c57e852f162d03ae58b842b154903960088e0901ca10340fa8d590f3a05743b2855b00de01740e487a50e71039693a80188063201c8bf401980321fb4008840d149e048401880111c1203943f285150ada10341f680c101d60ccc1358d59100e1e745588afd162e1ed42138ebf029e078c6c987e70d8504860088e0901ca137c20685f70b5a156c13540fd8b7219c436140e580321fbc01880111c1210341f680c10c821ff410080e5149e03ac199880715622b6c57e8b17084e19bc08f8d131efa13dc07e40eb8666201c874847e81cb04bc1e085f28063004420f841d01ca4134008840d024200c40ae8011081a03ac64e91c3085645ca090c7ef003100c60088e090ada0fb40608f07006209bc3fa805101df24ac23e847f03ae0ef2028c80715b62bf427b86810bfd00c620680eb04d500660088e09081a0fb406081c70a4243dc0fb80190fca02a401889b725b607f40f18f070906014430b8a89199a14246c9823c81532a0c2468aba806303bc23f81e300610066008840d149e004420681c721ee030412083ed1c1207dc13292db136e078c24183170fd609040fb80111c12104c0e390f703ea1d946ac841f03fe148420686410ffa048400c83431d4e1ce41068eb90bee0d3c15480a884cb15b41328a4f1e0e148423e847f169e078c27e8a3107ce28f2132cb13158625cc5204051884a01420fed1dd155907de17581c783ee004420687af07da09040fe8807038e2c5a0fec1f703ea35643ce80111c1210343d783ed048203042ad806f00ba07240ad81bd0546485c0e391ad10124cb423f41f783ea00442068e0901d607dc3f281fc83ef00440fa80eb192238243b28413083e10340fe900f034207da0fec80701db2b1c52280ed153103ae704840d0ab616b407541f5856600420e3cac712e62912097c1c70be503b65588c9715f903ae2fb8383200d0046132801080a328b484c8aa08023014440e91531bfe1d0c3ac80ed01d64254008835b06ae084c1d38b8b1fba1a943738a3b157a2c3458e8a590c6e2a9a008c0eb212a01448a980ed103a1d0c6ff8011018207f41e687eb056e17dc01e84bb06b6084c3758a3b15e614445ce40eb80a2454c076881d0eb2356400881f50f39014600880510a420a0c09780eb0c5e0eac10985f509761ba46ba412f80a21fb41588051050643dc008881d0bee137c0978776856301443f580510fda014484a83d3018614845a7848d04d3202c51f939b15ed014602882659ffa004211bc5f70976201c7154051802201440fa8265103a17dc3a184bb06b6084c2368e2a84630174755865083eb189c2f941ed85623b7c09b865480a303b402881dd8df22fd440e405180a209aa0e3c5ad0b2e17c2028c0110c4e0adc0768c092062028c0e381ed00a207743bb858b0b1214d42a241dd85623b7c09b8be5257e19542e78810838f302405190310022189c15b80ed01ca007403c82b11dbe04dc0e386550136159c2f8806f097619b4857917e82bb201c1c64135900e4022097c35b0462077207bcf070ce619d433886c9158e291454c8b2903c6407c097813501ee146c0ae870683bb))) (q (q (ReplayFast.packedGroup 6 0x197425f80f6826f202c03a413585f60ce2096c65b2591048640380758052004400c85e3011a19b435386a3024201d45978a7f13322b1c0cb854d16422c5c66681e313ca03bc7a88199068d01d600c80290022023435386a3024201d444341219a5a0aec3ce81bd0eb2156c8434075802200640348029011a19b42f18a051a7220ec402898d16360e3c1b980ef05e23dcc07480c303ba0fb403a40ef8d7e3cac16040eba6861fca046c2c70ca201bc30c8e670d2900a60468029071a201c01440d781d62aea014c08d04d6023401480190022381c3ac881d07da03bc2108d7305ba0b9c06b85f70be2030c320814702922e143e482a11f12468c05a8a6700d20d32046c029003202343ac881d20ce0394090880701cb156c02e80df835e05ec3d2408d8c7a037c597880b01be2cbc0088a7f003201a45908adb13ca2bf458b8ac71332178c04b81dd07da419c2b68347018617cc2fb86411d72049403780030cda3df47a88f0d0119037e00c91908137190473382310be1025e0ba82310bee17c40748640805300a400c879d0d52025c40c881516c6201c07740978022251a014c0190f3a1aa4696888700321e749be85f7018620641f68d2d002201d200cc0190fda0a8c00c87ef0051016e04083a1079d00a600c80290022016c3fc8011003200a402d86270be6030c0e8405b8c4e17c426a84df0be63e34833881d0126031c07480df026a0ae402d81ed05d20b942e7869300de1b5c25b81430282150c6d78534812717c426f82b71cce04d2014c02900db1c9c3a080430e663374360402980520064036862b1222432427385f101be03a437686f10fe2433c10882dd103901b6049806d013600a404b8dff07da004453f8999158e065c5998afd15b629145018eaf09f60d1c25d80cd0a46147c09681290b76170423f84830c0a06e43c9409b81260b4204bc26b012700a4049862b03f9024e00c80290022024c250875f1bfe103c833841109ca433c09b85f68127416c0ff8dff103a0394018c17517b500a6014862b002243242f880e909763ae404985ad00622d8c8a9842105ba035a049c0290c5617c475c90c9012612844aa8c530479024e014862b0be24df400c8eb92192030c00882c700ba1a4c02d83ed20ce204c26c826500eb28142b78d3880b7207402d8be480db0b441c6402980da00a40088019012601d41f68d8f030a17dc72c84a9012e1de41688a7f13322b1c0cb8b3315b62c845228ab1068a0e3c797821d07ee121c230855105060b6a04bc01d1d724c845a689cd015a368415f88130136025c2ef8645027d0616008806d00ea363c0d28d3509d2067203ac02900da024c40c9153103a01dc0c480750e861a940fb80c30bee17cc72c86d3003a069c0c2809703520afc990877905a22b1c5998adb00a21efc3e085c10f2507de036801103a30b4453f8ac7032e248a0cec06d0022074453f8ac7032e067455841d180da00a44038092833b0fbc75740938022024c077842116c60b7440a80d70bee43ac0fb40ef834a067c2fb8eb900b9024e40c80931d72067410040938b5a2f84037406d802200a403683d100320d7c077881d07da419c2b68807012504de69686d30da21b1c09b4093981e2b1c0cb8b3315fa291459480510a124d542228092826f207420890671cce17bc7dd853b22ce1554009845b03a103be0148019002201b43a18b8d01de399c11b40ef8e8634cc29d845507ca0cec12187f504de0db41cd82a9100e2b1c56d8285164101b669681ff041a454a014c01100520acc7de8030805309ac008806d102a207436881ff1a7200c401484bb0bee03bc07fc395010103be40e90670ada10441f680111cce17bc69a8c9322ce15ac04d858f1366108c049406d8e861a946cc8019002201b41f681ff1026419c9be856d0b1217dc7338c9304ce352436d86450136163c4d984230fea024c1d08080812709bc07787f480db01b403c858b0bee399c649894880db01ec16f83e917ca04dc7338e59030201b200cc2a30032241484a852101262e34076c80f001d024e00c88430126027682d826a8127006484a83ed0022036448289cb005a1ddc2c58eae803300643158093013a214c2ed86df03e22fd440a409d81da02740218093003218ac063887081db18f404ec093003218ac008802d013a29fc7c68d4f2192030c0748f4f22a5031e2bb8955210d027600c80931f1a03b4864857701d22d8c36a40938546024c00c8043110e21c431581fd0579024e00c862b002202747b98e9501d2031c8a98b630126363c21082dd01ae244439f85870aca177c34886d72612194206bceb90e7d031e1358019013a18ac09281fd0a9a201c34882c6813b00643158011005a03fc04e8dff07da031c77f8a7e818f0064315809d03fa0b4204ec0ff00320494008802d0d66178c1668a7f158e2a6406387af156244a41f7809d068e063c6f78ebb01ad031e3158459018e454a166c0ff00320af416842c79e4201ba15ec62b08b2314c696915316c6419c40382648127454c833862b01260af423342658ab60e0c11ed01501bd03fe00c862b01fe470c0fe8807025d07f62f884e709ca1bb484340ff803218ac6a780ed80220064315802d219217c406184bb2236201458d835d0dc9006600c862701da214c2ed8fdf0dbe068c7db40ed802203fc00c86270022) (ReplayFast.packedGroup 6 0x1d455f802900322aec55985211a5202563f58ab680eb004401480d910420064034800700ea0254271908f019a1d7c63a846503b2084c39d87790f5a06a45e48c6d15522a945568a4b064a3324741827b0b7a094412984451355025603a8029012a1fac290880f05c62aa2066c26b00eb004401480d9003201a400382f9019a001c01480751f06138c2908f030bee18bc06187ed04d20f4a066c007005240f403a838100322c4c5878b7514ae2eac3f68a8c80eb001c0088029003201a4066800700220064034802901b2025410385211aca2f6c0c48743207a01d43f58af515f20a3c57b40758a4219bc6948d13023e262403a8b24819b0be406c409580320c2c014c029158e03dc8d64029800e00a43b4910f01ee057407b8095000e00a40088019019a2ac48d58c6d0e1e084c5e5826a819b004400c80f7000e00a43b4881d025a03346c781370d4e1a8c13587a50e760abc303822e826f363c1f6865100de067c7918a250c221fbc30c83150f5e3e244b98a2c819b0334426412d8032253207bc095000e00a43b48011003201a41034095812a004497c4095802229fc40380f680530064003879d1cf60272003c0290a42001c0da8007005214846c080290fda0252074c0350f0e03a204ac007149e00a43f5809481d3171409f83e7004502560038011003201a401480d90a4214a4074872920462d3c41f880f0a42178c5508a8103ea2aa4337811f1a26145404a40e9800e09aa063c03b076e344a04ac5010285001e01487eb000d008e27c86c50d8619741448334800f00640148137000e1c9c1cb82c500461fb43bd402396fa04b437b4007826e00a481e801101b2148400c8069000e0c2c0118ab715e62be43b1904115ea05244bc832b007a04b451a403d808e078c01e86c30e021eec2db40478d7e1af401c85c309f100f60f184a30d860b5c26985910d75008e00c8029026e0c2c290880b00462c6c7ca9099025a28ea011c0290fda011c0148011003201a45e680e90a42001c2ff80d9026e0c2c68983d1030a008c00a8a83043a00ec1db40238022006403480290a4217fc2808bbd179a344c28a80d90bc604bc3b18143007a3a7467b821d012a1d3c2a8802308c23c3406383d8830b04b492d40478052004400c8069179a148440580e901b204dc003830b1a2617fc28a85e315822c8c28081430fda011a074c019002200a4290800701b204dc1858515207a264458e8ac310160e3c5958b25177a03a40968a40800f00640088069026e00a481e80d90a4206ec244830b0cde19d43388af31016191c57b8af5000e00ec0a4c7ed1511001e3b189790a2a10dc229845111ea065448181470dce1b9410984910e021c1c3bc82470f9a052400384c302d613e41fd939d0d89052628a85e3099e0bdc51a862f133e038a0a3c5510e9e15d443f81e107f63c0482c414187f6154209bc0290a42006409b87330f660d443934137828204dc55b81d7156504de0a08011003201a4014903d179a14845a7880b026e2b445798b1d189e098a09bc141002200640348029207a2f342908b4f01b20e3c09b8acb15f23a446728c130cba076c1448af5113600d209bd03d0a42178c08f8d13226a04dc569850102861fb45424143843e04140f280328283004400c8069005240f45e68521169e03640dd84890c8e19bc33a83c715960e3c2e286c503c22bd401a889b051204fe3a78c9e826f14840978d13023e313c03a412f83c219745eb40758a423a44609826309ee219c0d682ac805300a403a812f164200440cb8a7f15622b1c1f7834701861c2c008819714fe2ac456383ef00320d1c0618043071e1aa43da91ab04e22c5c57e880f1d820fbc4cc85e30be618bc52281e31db20fdc077818b084e19dc4f8412f80ea21c44038029026e1854008801900d201d409785f301860b444048759228e299a09bc8070022006403480750052178c13580cd25f22f241688fd910121d645508a9b154e20743008373071e0fb407a80ef068a0d1c0e981e3174e030c2048a2c819b20249314075819a01d401487e520ce3de440e84bb0e8638aa03ac0110032033459086a90f6a2c5c5638999008629fc014851515fa01d40a7880b165e2ca45de838f01d22914096c62f018d03a60f1812d09461cc436140758086006458b8ac71332004453f85e300ea03a452281e3026e108c9b8813f1c25033600c80cd011b201c04640cd910e201c01480190022023407480cd0c2a0ac47bc40cd803200a4074808d002201a42f1807501ee03347838137084620148a48a0506e60bc409fc3f901dd03a631785770be6419c07481dc826f0234008813720ce104426f85770bee399c6498524826f0774090c17507c903de00c808d002234e2046cd2d0f3a1d64046881c819b00647ec408d81ca419a03ac0110cda19440ba81dd20ce137c440402980220064014807501ee29fc0218ac7032e2ac459083ef068e0e3c4078b17133229fc2f18121011a291433681e3019a03ba07bc80700521fbc07b41219ee63a5407eceb90b5903de03a8871002201d4014808d005a09ac35382d125f21e943ac819b103a152c22b40758052004400c8075024229fc0cb854d026e1fbc0218b1715b62b1c0f180fd0d521ed4590899915320e3c594832b025a03dc16b82730c5903de092867508a624bc1448753019a)) (q (ReplayFast.packedGroup 6 0x17fc125832105b6131447740cd800e2b92036c0110e521acc003899115d22c740248a7b01fe201c22f40498022201c00fc40d1812454c3b38175027e0cdc6ee869300250046135800f0a2a1acc00380110bf601245978aed16662c843a2917f099a1aac59487bf0e021c7400f4049801e004430d806d009215a419e913701fe45e44028b230c121fbc549406d82be0126007801123c645e42fd85150d66001c4028ae716362c8c37287bf17fa1c74266801f8922171c48189168023003c359800700220124036801f165e2ccc3a28b2080db0b8457c401f8022001c359800f009215a489b80ff003e0cf428a8bd922f244c43a2874f093e2c8c8f18d37129e0692024c3d10a2a18f40248b2f15da2ccc5908afd0d562ca453f917f19661c0c3738a07099a080c11285390b8e244c40582a68093252c8bc91310092281202ac45d20c501260248dd90f821efc4a7831d20ca0152024cc1f0efa3bdc07f8763100e092c35686e70dca1d2c3184011981210340038d9900922cbc5998b210abe34341098d0b06aa0ee40084049801e001c502851522f2252c8f18d990e861acc0248423086a10cc81082df00f615b43df8055940e23e2024d1e30d6637643df87c1129e41b4832831d11f10066489818a801f012400780430032201c40480b500aa00c409b86910ca207e42b1840f056a05ec00980f307c60c4c90340558ece0662024c00f00d9009e012874b0bd1003e00c8007001e2b1c0138049025203346ff80550fde1eba02ac3ed0ebe2bb4206906714fe31cc522805518ea084c59b8ec480ab187c8dc84db0e7248ac944901500aa0c042d886108253012400c8027001e2ccc56d80cd1bfe04a4558880f0ebe001c0188691028619448dc819f25b104a6563800715da37fc1f689990d66045c801840d0cbe29fc0cb8c7308fa11fc19187ef06222a6445e8def225103360248019004e1d7c00784bb18ea1bd410986cd047629fc6ff83ed0fde258c54c4049804e001c0078aed16662b6c563899900321acc57e8b29189e347c27d81b71f4a03340b3813b2006147c29180b3025216ec6ff879307da06bc43c88b90092079c1cf8482835f229c21b842d0211059e0668423000e003c5768afd15b600640138b291a3e03d43af8999097612f463a86f50d9a0a4c14383790f5e2a644458116819b003c57e800715b600640138b290ebe03348dc8c510e7103360078afd000e2bb45998adb0032009c59484fb1f4a347c62781b70ebe2b1c4cc8c750dea084c366823b14fe065c0b38c6d1bfe2ac41f6811708fa01443c94027801e0334558800716422bb45998adb101e1acc0134143806204c62ad92f2819b001c00783ff15da2ccc0668b2116662b6c5948e2b0e021c0c3a8874f176a13d410982031942030c0128d0b14fd033600383ff16422bb456d8ac713324b7c066812d1c561d443a7900305120924762412d85fe2bb44cc8afd2006117421b8142819b2b6c00383ff025a1fbc00383ff16422bb40668ada825b001c5768b2107a22b1c4cc8a9907122ca471589ef0e9e1ee417a847d20d21bfc77c8648819b2bf45948e2b09f61edc6ab400f8032003c55980cd000e2ad456186b3035e2af2007c15d00320484007842b026200643598007025a2a7c55381af153904b6211812d1b9e066640381378d2204dc018412d886210cc2158435084620940cc81b9154e2a844b4812d153906e600386b3037225c45688acb150a2b4c5e181d114d603fc0ebcc7d03a7092c0d241d1881a1cf40dec69f22a506e66de86b3035f201c01341a9886e1e4c2a887c0825b132c7e09003086e15442e5400f8032003c066c12102b9003e00c812d001e20244158aa7100e19b40d78dbc801f0064098812d019a06a4404882b100e003c33681af806219440fc855b0ac601f40ba80f320ce2d8c3ef866683531acc40488070496003c0138971159641b44a781a50312418c5b18395181229aa0d2c5cb0f261d440cec6390f89009e12584cb1736310c5da90030cd21d440138290819b066400392671056201c33680cc8333001c6d9418b8aa206162e387930f8d04b60988783163204c40038d9b0f0604b20aec809001d04b60968ad282b305248d9412d900e1acc2658c1f0bce092c5da812d1885052634490828287154437240db96c6036a09fc06f026f156c2b1906700f6052c0ba845482634884003801902422b5c57489910d662c7426588071736092c5da8957025b400c16a874a8243201c08bc75f022e20740ac855b20cd03de4038691019b00c4328855b02ea0dfa062c57f0f35006600c826a80eb1a144ef40318d2201ba00cc63d0062001c00c8b2f018a2c6c4038074818b001c00c8ae70a922b545608b2f131a1acc0668a7902ce201c06240cd800e0064573872d15a9006601880070032202c03ac69100ea19441ee808d82ea427a03ad05b00ea2074037865120ce10441ef91b902f6154c2ab80130296289c36692c28033001c402801880eb2f6c4098120806304c48e1402980623022010c6e7176a008200cc3ff22fd00462ee80f11fcd001e03a8029000e004400c83970ebe138c07b401980ea006401487eb0d821ccc39382c5189d01d6014804310e200640148043011a18f4014c007002200a406684e300ea1d7c07bce7b03b220b439d407580ea00a442e8520819b) (ReplayFast.packedGroup 6 0x3c28a86b3000e045c604801b16522b1c5768b3315fa2a6453f8c7d13fe0cac5de8437122624b400e87790b9607043aa85c724a100763af873b03b209b46ff401b802204840044011940a09ac004801b13322cbc5998afd15321aac5948cfd0e062f0c9a0887510162a6435980110d1a087c53f401b800e478c89c894b215e307c7ce8687100a209c4318a92802310340148c0907ca0cdc7f3877317da0dbc00e856702dd0026004804d008500260078011001200ac00d8ac70fde02040578b432226015200dc0090fde00ac1c480110012003c54c801b00f201565b18807028500ae0158ac70022002440480f7153500ae00487ef005601b4558800f0012186c54c8cad01ea0154594870109e21844407869080ab003c0048007005601b45588a991b0e32b43d78b2115da266402a85150d6630ec59482590f0a203c348865102b641fc16486e50dce020c2ce89f702020fcc110408388a600644608ebd196d01b60ae802b80121fbc0158b2116520044004800715da266400780550c3614543598a99007601b419c87011756017c2788a63010629fc63e8129003210bc1b28127020221b414641298e02335438e84ff0e861d3c01291468107001c206879f1a160d541dc80f117c60cdc23789bd22a501b60158b21001e0044003805516522a6401d8aed13321454359878500da0064217859d13ee15e41b28481059e096408087b90c9e1b92036c00715da062463e812880ab2ccc026c15d0057002407b8010803f1204851847e8013004400780070012010c5638aed1642007c1bd81970a1e0e841c48a45153218d4027850d0baa1d9411584bb0b1a14f42ac8054803f002457e801f17862ca2013c5910b2617fa00fc01100122c8400f802b1562001c5998afd15da2b1c4cc800f0a2a1acc036804d010610a4831812d14c62ca419c8f9d13de04dc53f83ef101e1cd41258026826f0d7c1d3822b0976133414488cb04ba203c3ee874302824bca096ccc9064a04da026c9990a2a1acc0e98ebd2006418c05c8a7f0976109c192845114c621f40268b291dea1c0452284f10c6a14340278cce80db2b1c4cc87af1532418c4ff81d280572ac40038b3315fa2bb45638999001e1454359891f00562ca43c3806d14c60c9405c8019085212040d889de81730fcc8308482803310dc0798065003101b63598ab115da2664036842920c627bc05c8a7f07de203c12585f881731acc1d3822b099a203c3a5907f0bd21b9c061821310e501b613886b316521e1c57e8aed123e1de44cc85151136114421b887d00da013409684bb099a00640c48ebd1dea2d8c53f8a450c6a143402785d508e2163429e80558aaa144a015cac713321ebc54c906313fe30ec4f780f2803f002456380430022007c0cb850f074210347618a44803f0f44004800716422ccc57e8aed158e26640088729001e1454359801f01722ca419c8bc300be00ac531832504a2041c02a815e80572bf4576805f17862a641e889990a2a1acc138816714fe062c0af824b0d5a0a2411f88cb1132097434285090056180452280c301ea18d41d88a0083170c7422183fb020d057e222906301e502e6003800f002200245638b331642007c57e8aed133214543598b2906721c047ce803b19aa2f0c43a805f049627fc279868d0d5a02e200fc3d115fa2bb44cc87290a2a1acc48f815f15322ca43c3818b14fe007c0b389b114c60c9403a8437088a418c00c418b8f0e2bf4576891f13321d8c356824b01e608fc44c868500ea18043dc81030519059e206879f24bd01d622e80750901057e4cc86b316521e1c12589ff086e00640c486ad02532d8c6048a7e801300240ae4079815e444c0c8406da0c61544653886e80932d8c06d807925e50026004872700da012409441378ea2041a094c71f000e1c842df87410f521ec400786c102520e4c3f486f70fc234dc0078011100e0dec41b8635009e07ac09b87e9129e057a09bc2ef026e4d420afc76306fa022407988cf07f6034c1a5821d04ba2fe209bc66d03f2004a094c6c11a6e1ec428a86b3129e075a083c099033903ce22984370512154465340cd88660c749aa906901321922036c10700130f4400886b3000e00244b68ab515862af4403801f010229a43b180150d5a092c10e874b07ad0026008872900da03340948049001226145798a7501fe253c58c86ad1a6e016e2e581c1134a0fe416a83448013012409480cd00da004400785150d66016c4bc8a6f01fe201c63e8af50e021c0c00480870e3a166c2c885511caa20ac74187c5119211d498240098e061c040798083086a20ac0d981b703621f545f78481051a0c942a888c911fe0974004850481e71c0c07993510a721a2c492855081e703cc3678e5480b7003c28a86b3000e307c403894f049604dc1bd805b08d200b472687011a6e2fe427881a5048e400c25d836a826f001c60f800f0a2a1acc09b8a771a6e06940c4906320062d8c21184bb1b9e01ec0a0c5d5027f156c2c641378ec631f416d81a50e9622ac34387d118962e3c72a810882530334036800f0a2a1acc003897515c62b740248a6d01fe1d8c4a78ae50e0634dc7ce87cb01e610cc18e87c501321ae2079c437032a207c3ee81410e690336036800f0f0601240668b190f121e0c28a86b3100e208c4128af513123bc423490630ec6)))) (q (q (q (ReplayFast.packedGroup 6 0x20144c6828b15262c8c4f78bab0656394c038c08900db13e4471801e80c30cfc38c89ad0fde20a433f867d0cf201841458a9316461e6422989ef0bb201b409282fd0bd101b64f7867d0cfe105448d8089126228fc17892c907221d4c6214061905219fc33e878d0f2a194c548845307120182008cca9002101968ad805480c3244c65480610bb208fc03284f90b9211fc265880280c31d344f5405580123f62006c0550ff20034004879d1a590156004879d001a39ec00680090f3a1aa4003805512da2ad455d8ac3157a3b1c55f8d5900d229a45fc876300b62024415801505f63d0c42f821d0446232c46e832704ba1f1421f84d280b71d8c5fc867d0cfe202400a8f43043a03cc0b182f323890156006872900121e743548007010201a46078fd90106015402d8061163229d47a1806d105626049a8843500e216f422984d30f26195c827406d9e8619f433f882720e601b418e831f01322692036c45300da176473985e680e3198c2e1905880db493c3c9925107f21252030c00700121aa40068729010201a47ec879d0106015402d8c0f1d6201b42fd80751d62303c33e867f00e219fc33e8eb11012303c53b870317fa017c06680f308a6105403289090b8a1244801405b95c6018402d92ee80ab3f646078ae9163a2c9453d870300aa17ec0558ed326a220ac1b4824b08623e1c18687e3119e02be678825c81571c0433e824b03560dcc7c382890fc6240404ec4910dc90156574848915f24d4469b805481070024354800d0f3a020c3c188091a5a2aa2041c0090d5200343ce88091a5a2ab202ac48915f2313c7698e531f0e1cc402a4081801a00243ce8d5880f31d7c39d8739138a46e463a4075905626047698435086616f40d4406d801a00243ce86a91ab201a40368eb117b201d44158ed3086a10cc0d440759d622f6433f89a900e30dcc413879326c501b633e85bd130101ae294896080cb13e42ec86c480c325d456e8679129e20ac4c08d5908663ac42de806914da114c3b183730511016e4ba843107123954600867f1ab229b4758887f02fa1e4c0a6405589f21b0a006c0090d52003444340319da608fc3318f3e801b0034004879d01390036502826b00121aa4006880500621fbc145403180121aa48f18c0f22f200342fd8fd90056201458d8b230e06017c3808eb1006229e463e840110be240402a84350866209c269898080ab38cc600867f0f26124424086b70bcd00c6004879d081a23cc0c1402b800e4492006c0090d5245e4607800d247e201457b8b1b164619e47698060801b002402a86a880130034648800880530e3c3f1401d88ba111417f81348037001c933401193ca08fa007c6611e81003613590310013006c00887ef003a1ebc004815d15322ca48ea8a62801300ac00e800f00120044014875f0c36001c38a8d7f103a2f2c37a83ed1b1e068410984d7270a068c0188833001a258c77d4031809e0542015c00f0012007401485730e2a0574906402984d600760088009001e00a43af8c09003a389401587ef059500ae05581171bfe419c20884e100d6195494c402980221fbc00780110c360024015802d00520ff2015c03124e200c400780110c36478c8bc805b005500c60088009001e1c540328b2f10161a44018865102ea4b0c270938480cb28148bc800f0022186c02dd1390c1248ba015ca83157e2eac5264029881a001c38a835904761f5c0788be307d20cdc1b78bed12a21b2c009829b039618442958b591fce1bf2008c029002205740214011801e00240088029005609ac02d875f06f61dac0bc84b100ee17542708c370b1a01c42ac92ab06f20e1c3b0405b832e03fc5e340298056002400780290ebe02ac60480bd1c9a1fa438f40298c7a00ac0088009005203fc69c402986f61034036835706aa05e407380bb046a1d2406e8181005100ae015805b008500ae0088009001e1454359800700b626645638aed16662bf403c8ab101022ca40158bbd0106298c1928065017201d46648e830132041c80985c7084e2002041c7150ed62f2c53f821318d501963c38bbd064a02e403a84371172244c041806507e2061424182d503ce0a045b5812b0dfe180a041c23f010607046a5402b8ebe2ac44cc86b3103a00ac1f68e0914fe31f41a28213179631d438a84bb14c6179c751874b038241946a5408184d601e6003805b15da2bf45998ac700220024370800f0a2a1acc03c80810e521d7c6048b29003a29fc5de87790156298c1928cc91d0602642e38915125e40ea055c75f0e2a36a44b7408195da2bf480480799666266428a86b3022e2cbc5d28b2919fa2dc45e1826100f20c741928a6300da29fc356808319661d0c3a3881d0f260fb422e80810f4e1802041d0650c71020653189990d6617f434681b303622fbc23f812307da0d24674881d018629145ed863503e2275a03cc0990f8a041c2e390631226117417d843680b70574004812102ba016c502406d881a4cba02dc009002201548bc86e123c620144c68af71646253c69b806d1a7231f402d406d881a302499789dc80ab001c6ec40118012003c008802d015e0d641fe401b8086006c0ae402b8baa138409f401b80860024090863c802300240078011003600ac5638a99009a1c54906404d956215cc5e580ab14fd00ae0ae801b801200443af87290dc2) (ReplayFast.packedGroup 6 0x2ca403087af156227bc0c389c304b201d403883ef049601cc96587e30dc901c6729807080eb07841f9847e80e3175c032c7e30dcd01861c489990e520f443108a7f1e863e1c447824b061900160088729001a1ed4004800700c200143d79267149e01a40358fd910122a045538a67155200ac1b18365173227bc7298f430656096400f87e302c620ac372828d0bca1e5c0808580800b001c004806100d201ac0088729001a1ed41e88005156a2aec55e8a691f0e00541258f43043a1f8c0b186e5039e4b2a002c00700120184034806b00221ca400687b5107600144128827253e10cc218885b150e2a3c7a18f87004a1c0c14487e30fba012e46580ae800b002441d8011001a1d6406f806100d201ac39487b5009600140328a8f14ca01b672989ef1e861f8c3728891197a4b2a032c011001a1d6406f87290f6a00ac5cc83650656007c41587790336199c0a580e520ce0f9419b9000803f19f433f8405011222b4471801f03c61adc7bb85e8800b01ac58c8a9114ee394c015836306ca3d0c83982890fc622a4465893519e20194036882b087a283c002825e80db19b4328404b801220ec008800d0eb2037c003806100d201ac3da8ae3150e2b9453680e1173227bc195887f009603bc052882b03b6078c2ff87790f2e12cc0cd86670161012e336867d0cf219fc02584050ada1cdc96488ad20ce042c0b784550ac602c2030c011001a18848d6800d002218843d7800700121ed4933833f1fb220245408aa712d22aa41c491d50af2096c12589ef009620ac769879709f20202025c67d0cfe01c2008c0110c7900963318c9480230044494880b002309ac02587ef07a200240128b11000e2b9c5608b2f131a0034008876915ee19e45918c0900d229e42ff8ed30a0613ec56a9351013201b42298a5d11a60f2c15592870ba5012e1358025001200343da8b2f16224ad4549828b158200ac57b80111646012c53c808323aa2972015c679029220ac2ff891f18760294062402580c21fbc135880500562ca457e8009162e2b1c4cc800d00221da4012806914fe3d0c1978075189e2b6c0368a63221a026422983cb0bb232541444099997a1a3a036c70d0ed235fc0368ee10eea082c08e4075865e3d0c4cc866d0cf601b4531910d08a6114443e83cb0bb20a242e985e71896131c12682151db50096012800c80c300ac008800d001220145638b1700c229fc7a186f304d617ec5948a9907120cac4cc80750106298c29991d507962eac217878f08a611442e985d911563334002c0050215020e3b484b50e1e35fc3518775066e0fb459b82311d1901d65948a990cda01b45318533175606dc2cf830880db1da425a406184d6012e0068011004b1da4604401d92321722008c63d00c22cbc405800700c22bb40048b1716422cbc5638999001a1ed40368ed3003a01a453f8b2919522794186828911c600440258065148a3b1453187b526820ca464184530f1e09fc3808cd515b613c427f871b0c46013c012860f0a8101960688ca10e25004657689991da600444538ca913ca1ed457e8601189e0cbc56d87310d86076c0f184f90096142c522879114c62a64084804f0e061c6c1d88ce30c190076036800700c22bb40048b1716422cbc5638999001a1ed4041826b101a394c3968b29003a2bf403a81e3148a02643f78a63153239848868bab0f1e13e200ecb211652394c19f8ed313320cbc00e8a450132298c730910d047e19243478436803b2ca41978b211ca63b4c4cc8b7d003a0192041c00715da2c84563800d06f6143c1d08389148a2a6428687ef15fa08ac2ff84bb07fe13c438d804f174501d61e88aed164232a419f8ed313321b0c03a87ef01021cc40ea8a9880db001c0308aed00122c5c5908b2f158e266400687b5165232a4135880d010601a469c8f4313ca004418682890096238c43d806d01722bf43f78a9926820ca464184370f1e3c6a05ccf43002222bc4f28ca905b619ec05c81690f2221943818f9d0bfa095c5f784868107002458b8ac7001a001c041850f07420264522408395da2c84396880d165232a44cc87b50106291404c8a631cc2443405c8afd0fde2a6471391d50d3a0f8431240b98cf60cbc20a845309f2246c2ec839081070cfc5768b21165232a44cc81e30d06020c03a864905122bf41bb84a712e502661dc90c681070f4419f85fb15da1fbc5908b2903c601d4654899915324d040418081051209c48ea824f1c4d020e0f18665019e1b1407d869a8103192418690ee80eb1d3462b404b9ca63d0c1ed822300ce0b6c06886e9068a246c43e85e5009501b62658b9b18e61ad497f406583c6213c4b94061a34e44c4004800700c200343da80650fde00240308007001a1ed46ec923f100a2c8c9a8898d1da62bdc98e832f1ca601b453c838f0fc649ac081836080db001c004800d0f6a0184032923f1bb209ac4028b2326a24c7457b8e5301ea3b4c404806d10561c0c21182470e7a0ea41bc406d867e2c8c006882500da0dec863811480db0cbc4c689ef24d6192434740659bb209ac41d88051da6263458d828b256a2a4c5918e53105627bc21e879723aa0c340364061940a44c40038009001a1ed402a806100d2376433c8823100a263453c80ab1645018602a867d0cfe001c00480651bb200343da80610fde00343da90792262)) (q (ReplayFast.packedGroup 6 0x196401c85e70cde047c6628e89004a0a92015cc3b037d009e0048019000a036429080070fd601a46dc8bd9169e202c0138ac115262c6c57b832b0081009e5a7880b0cb226345608b1b15ee2e6c2f485e7171e19bc06984cd098a18fc2ff834507f2330c16d802711dd00a611283f9166d006600287ed000a148400c80ed108634b200cc0050fd6002400280d90d6614840038241181e36e4007880b16562a4c58d8af7164625fc5a0803b177a0064560401d897612ba004c0050fd60022006c6710669002600287ed001a00142908009036a10346ff80288013003400487b3000a148400387210ef61ea416285bf003a1f8401490230e821b0432c87b1007600ac3a8804680571b0401d872723ea2eac3c2860100ae085c373401d801a1c9c00480050a421dec1628b7d0dee00740da4029801a007e1cb8004803b00340028521000e1c843d98659081a2dfc8cb401b95ca4754528400d800a1fb400287eb000a148400e800d00361d7c35090230dc2007c2b98b4f0cb2393c2f384bb127231d42a3823b07fa1b349238515023e344c661866f17ae12ac0d680b31696192c0c784d1101e059445b88fc803f00343e1801a803b00143f58007000a003400d8ae50d422ad45438ae112ea148456e811f177a140439787c3153d006e135802b003600340028521081a346459f8e4f0186342c109823b13a6202c5958a9314ba094c13d83251581006e0028521000e36e2006c011000a148400d8d8100360024002800d067e1484003801f003a03040028521137200142909023169e1fac3888bd9005220fc4078aa10cde344c082821b006500a62f384c50bd22e6c41f80390bc2426408f8d13025e041407c401f803600240028521000e007c00ec9bb0a41006e0048005001a408c19f8521000e006c5868b1d15c62a3c3f586590bce2af472783c715e614543379099025e3a2401284b8803700143f5801b0012007455d8005001a408c2908ac31c9e00a401c8a83015206ec55b81250d7e0b0c55f818f00760fd200ec0050fd6006c0048005001a408c2908029067e00ac4d88bd90bce17a438884c50186342c109801d152a185c5448a9100723b4c7868d55109100762f384c50bd22f644d88b9b0dce013400e8af900721d4406485750e0100763379099023e330c0978bc31e1a0c3c06a870311461edc00e404d97362c9457a80390ea219bc08f87cf006100ae004830b000900a600d80050012148400fc659169d006e0038a87000e00240068ae100361fac002401b98121d0c2069153000e00142908add0cde2df451980e71a16084c0f940118fda0012006c0050a4235d400480050a42001c5a7826b10162b9c72780c30f3e342a004c00510863564002826b10863042002c00507d6007c004802b000a00340088759000e006c5768b170cb2179c25d80290dea31d4386870f138a46ac05b80790b0e1f2403f8be480532bb458b8a7f0cb2179c727800f158e266439487b5164226c437780290dcd01263f787db15f900fe694810c803f007c002402b8092004401f8005001a0024003801b158e2bb458b8a9914fe19642f384bb18ea3d2c109870d0e1e2cdc03c83ed005501260068011007e306c1fe80050e521ed4004800700362b1c5768b171532298c32c85e70e2212ec63a8f4b04262ca4386825315b609f413d85190a3a0c64384804b0d7900fe002800d00220024003803f003f203c00f403f805a1ca43da880713322b1c5768b17164229fc727865901a6032c03985e70c7e0fe42668064803f00145d8800d0c42004200dc807000b00440068009000e001400d8061009200fc7c4801f016900fe3f780610eb21c3c6bf931117961bd408892f709ae0c542b08173103a19441c5803f0239007e003800d0022001400d80610092002403487ef0eb22ac454d8aa514ce498c550809915524d4400f402b8f922f1200fca9f1e862aa44b48aa123fa0094197870d08a62f2c1448213209d006e00d87f9001a0044002801b0092007c9a9800d0022001400d80490012007c7c4870f1012013454c401f801201a43d780110e5200343da800715622a044b48a9b153e2a94533907318fa411c1b2802b1552475419582591496007c387882b26221e5c28a80250ba61cc41e240498eb235642b981311c290016002804310e2006e00680110eb203940088e5b00190016008800d000a01840e3800d0022001403087290f6a0024003801b13322bb458b8b21156201240348a7f071e31f41f7834701960a3472987e280930044024800c8097167c2d0401b801a0044002806106be1ca43da8009000e006c21580d723da10cc4b48a9f009201a45338aa91e860154412824b071e1c0c14487e306d2012a02ac679105202aa024c75925e601c42ad80490f4a072402e4049a5e601dc024401b801a004400280610eb21ca43da80090036015403a806910122a9c533896900d901d603a801b00aa00340088005001202041cf83a1101201843ac8a4b145a14342ad80710cda2e54415408180c2202419f8aa712d227bc125808126a220ac76987970c9214fa040c7ef24c501d60068011000a018490f40718eb2029c979401b801a0044002801b00c31d6406f80e50a76419c1f283e908b60ad4009807b0ac209da002c0110e5200343da8009000e00144cc8ac715da2c5c5908a990712) (ReplayFast.packedGroup 6 0x14025801723c609ac00183ad080e111c4df8d95093a0c5c6e6401382f605d40098b6300f61ce42d980a68097001401e800308e63f646078027101220cc5168a67153e312c3b181ce807b00f40259130804326fc73380208097201c00f82d0807b0b4400b8005000626fc7338d950042012c01e80108097001400b8003137e399c0108d95007a0f44023403d8006111c20383ad093a478c18b8dd70fe5008600189bf088e101c6e491530bee022c26a8170802f008491080170042489a00bc017004245c200bc003002e00f41da802f082e008400d8809153e3ad454e403d804209ac01080a1000a00840168bd1000611cc01e8f8923460054533403d800a00840168017024a2f447ec804b0e52000c23983bf1012299c54f81ab002a092c7a18a9d043a08940b181cf1aee4b2c3728743103a106c24c810f007a056421e81c480970b44010c021004e45e2010c0272262009c00b80030042012c0178fd3229a084c6868ad5176a2b9a025c3d1005a011e5e8800308e6201469c914f0029008601380170006011c0178fd3229a084c010813c808f009c00b802d245e00141e88fd900062f444038055027a049423988051a72092c7a18015044a01347a191e31646012c023405580060efc2038125000a02fc40e88050846044c6cc81fb15aa18bc2018204809b0214043867d0389011e01d80f3087e20aa01ac0051fb1005e01a8017008e2a5452f8aad08764a9a023c0350142005c01a880914964a048b74035804e005c95d402580062d746e780f1044d005e0239221000a011c012801724ee19f433f92671012303c5538a81145a2aa43c1803b0e06017c34180f2804b011c9108047000a005c93b80350006105c933833f04e220240128aa7150228b482a916f0f063354381805f103a175c6344047800600d41d98017004e00ca01ac03522e200d48bc8005002e00b401a83d1000604f47ec804700d6201469c88230097000c2398b1b00b62c8a023d179008301ac016800308e620145498a3f14f210f48378ce920aa0b4c0e7888c807b000c2398aa7155a299c554878300b500d60138017000a00b4035800308e649dc4048aa714ce2a7c516811b002a312c16981ce8067000c20b8c170f4630b2018c80924c646ba014c09f02dd007e0018407003d005e1688017000a000c20380290766046444283310b4630b4075821301761d2404880e31c821fcc0c086150e8601bc373866d151e28ec5be8af28053005c0028027005220ec40280bf1526209c92c40298c2a024c2f940278006101c403801f827205148a940178006022c00b401d8be203f42f9401b8116000a00bd171000a1fcc3a188050a6d004683b80bc801b000c004c41702a5001e54a8b2b164a351452f400580b2000e0088017000a1484003800d0e421dec013865900360014003800d0e421ea4001800901b2179c00e8b368037000c3198017803e00360068003211e0012006c005001a26840038009000a036407f80270d6614840068ab508162b0c01c8b8f157e008c00b80c08033126c00c40178a420f444b68095023e1404431823302c1003600287ed0012001406c80ff004e148400d86590bce12ec72780cb0e223ffc7a18bcd00061b8441080170e5231d4109834507f200a40188033001a1fac54440338cb200e41fc8e4f01961c4419584d30ba6330c3628cd508ee12ca018c6590072179c72780cb1ffe2a44019802b003239cc1444029800a002406c80ff004e000c290801b0cb2179c25d8bcd002e31d4109834507f20fb4636875f0e52393c06587111e86208454a8b25155a0cac5c0802919aa21ac2c7816d002500a602580250d7e1af42ca84f8802f19642f38e4f01961c447ff8f430ffe00e44e9880b15260cac4078453086e22c40c680170062134c935866f0d8a39cc2bd899d0965006e0088003000e0014290800901b2009c07f8bcd150e2b944058ae70ebe2ba44078a9f00520d141098c75179600d43bc87390b4e46e42c1871520ce0f94211801a806b1c0c01a91830e2a2b22014c003000e0014290880b0c662b9a013c0050a422d3c00180051086148482d80ec804719d42ce86be803322a4229810b1f9d000e00180050032408c1cb4019800a001c290800901b2000c3d485bf00321ecc3a087ed0d821c8432c877b005a1c847a0803b0f62202c03988910ec62e3c2f383ef0aa2193c31f88d104b20aac104400d8cb200e42f3866f1a26313c744802502fe1d6c2e84003800a1fb40048019000a001c01390230e5201a406c852100d6000c007800d157a2c345478b1d16321964727871100720cac5c785e7080a114c45a880f031a005c92785d3008e130432f82590cde11ac383401787f20d1410c9361093612b4325400d8006003c4d8800d1576102c72785e711221bbc2778016801b26c40078b4f071e1964727871100ce2e3c2f381630dde24cc26286e70ea600e44248e9f152210b412a857880072b8455a8a8715c62b94574802901d2000c19581e10cba04bc43f83fb0d8a120c01c842f0f761ef422887010dca240c2484003865600a40018039008e19d4006843709a6051c36287c702d611e423d89e7068d000e01480e906561cdc323823f007a23fc0018041009a021464180230f761ef404e8700809b0a24269889b0f8a1b0c23c847b06590106063811e8067))) (q (q (ReplayFast.packedGroup 6 0x1458b801715da000c006801114fe006c00e8adb009e002c3a1801300060ebc40a8041103900764cc8400803704944cc8473001e19643f78afd029e1d8c1764017800e2ccc5908005002a00440068007000a000c00b80130035005e0038005000600441078afd001a2c5c68980f5002e46ac2038447009a43c46e48244802f005c0014011800a001c53f8a45003a2bb41cd8b3316422664008401d800a001c5998b21002a001c53f8a450736001458b800d16422ccc001802123561fbc012801d00161d0c40e845709be2f5200ec641003900860108002804b29fc522839b133209c43f782f715fa142408f8d1316523e1c5e1850100c500360038b33164200140068015965e1d14005400d800e2c8453f8005005a26640018473001a0094531400d800a001c590800d004e2bb400a8729166629fc54c802d162e2664001801f03562b6c0158afd06a62ca2015cab11d7a2ccc5908b171332188c594800b1f0e00ec3a7895f0186013c1df812508e605541ba80f5144a1f5432884390cda0712013c015000e0014001801f003746ac00bc01b0b5e15dc5ea9152802b00140038a7f002e298c01682231f12266400184730029005e0038a7f000a00b458b8999000611cc00b8aed001e393c32c80cb0bce18fc4078014802f000c1df81250e52001c0028a99005a2c5c59984731cd2083c57e8d1301ea005c2d7862f009e055c24c9152802f2bf4161814f13322b6c02885c51a523cec6098e9100564944463400d800a001c5228b33164229fc0168999001a2bb4008c00b01a21cac821400d800e29fc5998b21000a00b4522800d003e2ac41fb8b171532266400d801115fa461421c8b29001609d42a8401180061f9413c800a801b001c002800b071a1d0c4c98002800f000c00b8011004e105c37180170022009c0028003005e0034025800700a6000c20b923f23c64734436889280a7000c1da89590ee61fca025c00d0006009c00b8dc304d500360088003004e00bc00b800d100e007c3668572804f00140138807002e014c01ac0030ebe37fc3f78bd50832106c2ad80db251238944bd81f8804f009c0259178804f009c02592ba804f012c8b888070022000c00b8027009e1c541df804b005a0014203905b0fe62f6c0f781750fb2069c061880514f20d2410982a1053a123c6ed8b56804f012c8b88003004e04f420383d1005a0014035803504e2012c4038011002e11cc3f9874317b620140c481ef02ea29e456a8e81034e224c3e380c3068e1e2c16787f7039e131c2f6404b900e007c9108017100e007c0138011000a015c7c4804a80b3000c1f68bd5068a1384257405780060efc02b85a90e2a016202bc01f0ebe205498891cd24ee01162e28057008a0a546248526804f004400b8f1f100e005c0138005002245c4018c7f303fa2f6c30c8096804f000c02a8dff17aa13942ad80b6802300440138017000a201c02392208023009c00b8005000600c400883a326de1c941d280f1046a201c3f7805d0ca216ac0e688fb089e250a008c005004e005c008880700a709ac023c003008e26fa008c0050062009c00b875f100e004c02980111f12471c5338aa5145a034402d8dff00060fb45ea84e106e1016e5258a6701a225a439486e100f22a743bc85990b8a224c0e181df24a22692029c01300060eb40298715179608e402c40538ebe205402980579bfe01060018bd50832125c0f4855b015a4bdc14b40338006276c63a40298c66323a013c02922f2009c9104029802e001401880290082201c1358003082e3044019848b07ca011e0ba8bdb0fe501060018029082e37fc00b402980b6001401880291f12011c020866d100e005c02b8530808320140208ae680b7011c0028029236d011e0148031000a3e2400b8807008d012e5258a812502487a023cdff003e0fb408d4031802e00c401ec003082e028c40e4031802e000c018803d008e04cc69c4047807a00c40028641100e026c2f9403d809600c600b800500061d7c018808b09c6076439d8e23100e064a018c047002d00a600b800d000a00a4018805b1fb2456c01e405b80620014014801707024642018c0050052201c00f803080b3023c6ff40558ebe000c232808a805300a401a8055007a19b4403801704d6015e0018407011a194201ec03d00050156014804ba3c6005c0028f83100a000c1a092bc807b45c44048041027900a601e80290426012a01ec8090079012e01680170c660d12014c017008e1d7c0028c7517961c5432191b925121ce42d985b1100e00a4308404780063e0c045403d900e007c53340259f120a6200bc02522f2009400b8809008e2ab2012c025009644c2012c017000600f4392804b004a2e2c0269226804b00f402a804b002e000c392822d004a489a02ac0170006105c0de404b802e000c025803c809b000c223907480971c9410984171aa1009600184470232009201ec04b04d6012c01e8017000a000c3f7880516464c745fc80f5048e43c2025c04b244e011c00b404b9012012c0028017006a011c001847314ce2a7c4b4835f15521e0c5fc885f11da1fbc9318aa11056117417d84408097005c1688047900e004a01ec017000a00f40238b0d147629d457180d11c9e202455391310027000c22389bf1b9e41d415d807d0025011e002804b009a00447c48046809b) (ReplayFast.packedGroup 4 0x3c0068007000a00440238ab1006a3e12008c007000a2c5c53f800d001e004456d871500262bb432c8c4b148a013c024401380aa0e02008c007000a2c5c007803f1651003e0038b331532003c59783c30026001c0078b2f1532003453f8005162e2ccc4cc800308e609c41df801115da2ca45d2934116e2091c00a8adb0e2a013c14e829f04260c5c4b18f350f8100562e28f531e7249447a187f68023004c008800f001a001c00283810062187430c91c28027001c0078b2f15322ccc1e18005000e2c5c53f8a45001e2a6400686e116662664138801315da323c068924305a62ca45d28cd5038608a44628f430619004e1388005000e2c5c53f8a45001e2cbc0168a99001a2ccc4cc800308e60e0456d85c516522e949a08cb31ea6494479c87430fee1fcc1fb8ab08023001c804800f801a001c002875f06360044092800d0ebe001c53f8a99005a001458b800308e601541df8aed001e004c02c8dfe80271d7c40a801f000a001c02a8b1716662b6c0229310801f2ccc4cc800f1c9e19642f380cb0072008c25d86f516521c5456d85c5097a34a436280190eb60fd2008c00d005a001c54c8a7f000a29140148aed00aa0be48d5400d800e00145998b21002a001c590800514fe26640018473001a298c7c48399053100360038b331642)) (q (ReplayFast.packedGroup 3 0x1b640da40059042000400240078ee2000a002c807003e1fe2000c0010006268c0bb4001800600140038b33162e003420b800b0dc2003c576800914c600449b780c30fde37fc40e8afd02762cbc5d28bdb165233f42558e1b10b2070c79e818900021742008c00716660024531800b0006003420b8a99165245746ff8b2e8013002c00180090019003e005803d0019002e0038003001a105c002881d0e86002a006c007000a003400780112356011c008800f000e00148d5804d138a29fc0018407001a2c5c0098aed0cb23ffc2f38a4509760b6437d81ef17b5004e008800f000e00148d5804d138a003401990088023) (ReplayFast.packedGroup 0 0xe00040018781006e000444380038002000c00280430a42)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2161839 : (runProg 6 (evenMask 217) (s2161839,get4 s2161839 0) p2161839).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1.H2 := by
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
  have Z255 := (m.upC 5 0 [7, 13] (by decide))
  have Z256 := (m.upC 5 0 [7, 21] (by decide))
  have Z257 := (m.upC 5 0 [7, 37] (by decide))
  have Z258 := (m.upC 5 0 [1, 13] (by decide))
  have Z259 := (m.upC 5 0 [1, 21] (by decide))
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
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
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
  have Z446 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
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
  have Z512 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z529 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z532 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z538 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z558 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z568 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z572 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z581 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z586 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z587 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z592 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z604 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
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
  have Z630 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z631 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z632 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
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
  have Z735 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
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
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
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
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z899 := (m.upC 18 0 [19, 16, 22] (by decide))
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
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z985 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z993 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1015 := (m.upC 20 0 [22, 16, 28] (by decide))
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
  have Z1054 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1055 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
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
  have Z1194 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1207 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1215 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1283 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1316 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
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
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1355 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1357 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1366 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1367 := (m.upC 26 1 [30, 10, 58] (by decide))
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
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1424 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1425 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1432 := (m.upC 28 0 [29, 30, 60] (by decide))
  have Z1437 := (m.upC 28 0 [29, 20, 60] (by decide))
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
  have Z1484 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1486 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1487 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1492 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1493 := (m.upC 29 0 [31, 25, 13] (by decide))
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
  have Z1552 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1555 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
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
  have Z1579 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1581 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1582 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1583 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1590 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1601 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1615 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1625 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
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
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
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
  have Z1749 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1757 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1758 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1772 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1773 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1774 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1806 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1821 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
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
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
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
  have Z1902 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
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
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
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
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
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
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2215 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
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
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2279 := (m.upC 44 0 [45, 46, 60] (by decide))
  have Z2286 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2298 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2352 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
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
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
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
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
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
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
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
  have Z2617 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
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
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2702 := (m.upC 52 0 [53, 54, 60] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2715 := (m.upC 52 0 [54, 60, 20] (by decide))
  have Z2723 := (m.lowC 52 0 [53, 54, 48, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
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
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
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
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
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
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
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
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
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
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3621 := (m.bitC 32 0 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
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
  have Z3865 := (m.bitC 60 0 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3867 := (m.bitC 60 1 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3875 := (m.conC 7 (by decide))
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
  have Z3917 := (m.pairC 1 0 41 0 (by decide))
  have Z3918 := (m.pairC 1 1 41 0 (by decide))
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
  have Z3959 := (m.pairC 2 0 42 0 (by decide))
  have Z3960 := (m.pairC 2 1 42 0 (by decide))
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
  have Z4013 := (m.pairC 7 0 62 0 (by decide))
  have Z4014 := (m.pairC 7 1 62 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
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
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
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
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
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
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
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
  have u62 := (R u126 Z3158 126)
  have u206 := (R u188 Z3858 188)
  have u208 := (R u188 Z3859 188)
  have u209 := (R u188 Z3860 188)
  have u210 := (R u209 Z3861 209)
  have u212 := (R u188 Z3862 188)
  have u214 := (R u188 Z3863 188)
  have u207 := (R u208 Z3875 208)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3883 u210 210)
  have u5 := Z3893
  have u69 := Z3894
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u143 := (R Z3460 u205 205)
  have u145 := (R Z3477 u205 205)
  have u148 := (R Z3512 u211 211)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u161 := (R Z3621 u205 205)
  have u164 := (R Z3656 u211 211)
  have u166 := (R Z3672 u207 207)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have u184 := (R Z3828 u210 210)
  have good : Claims4 f s2161839 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3097,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z792,Z3994,Z792,Z792⟩,Z1508,(R (R (R (R Z2193 u41 41) u44 44) u59 59) u171 171)⟩,⟨⟨(R u7 Z287 7),Z3357,(R u7 Z287 7),(R u7 Z287 7)⟩,⟨(R (R Z977 u52 52) u148 148),Z4063,(R (R Z977 u52 52) u148 148),(R (R Z977 u52 52) u148 148)⟩,(R (R Z1612 u64 64) u160 160),Z2393⟩,⟨⟨Z486,Z3644,Z486,Z486⟩,⟨(R u71 Z1139 71),Z4133,(R u71 Z1139 71),(R u71 Z1139 71)⟩,Z1760,(R (R (R (R Z2615 u49 49) u52 52) u59 59) u179 179)⟩,⟨⟨(R Z628 u69 69),Z3923,(R Z628 u69 69),(R Z628 u69 69)⟩,Z1378,(R u70 Z1935 70),Z2810⟩⟩,⟨⟨⟨Z35,Z3211,Z35,Z35⟩,⟨Z858,Z4010,Z858,Z858⟩,Z1528,Z2257⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3415,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨Z1003,Z4080,Z1003,Z1003⟩,Z1636,Z2418⟩,⟨⟨Z524,Z3746,Z524,Z524⟩,⟨Z1176,Z4152,Z1176,Z1176⟩,(R (R Z1821 u44 44) u164 164),(R Z2695 u115 115)⟩,⟨⟨(R u70 Z670 70),Z3942,(R u70 Z670 70),(R u70 Z670 70)⟩,Z1394,(R u71 Z1988 71),Z2834⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R u126 Z3292 126),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z894,Z4028,Z894,Z894⟩,Z1555,Z2274⟩,⟨⟨(R (R Z417 u89 89) u105 105),Z3489,(R (R Z417 u89 89) u105 105),(R (R Z417 u89 89) u105 105)⟩,⟨(R Z1053 u69 69),Z4097,(R Z1053 u69 69),(R Z1053 u69 69)⟩,Z1698,(R (R Z2459 u64 64) u176 176)⟩,⟨⟨Z564,Z3866,Z564,Z564⟩,Z1283,Z1849,(R (R Z2752 u113 113) u125 125)⟩,⟨⟨(R u71 Z720 71),Z3959,(R u71 Z720 71),(R u71 Z720 71)⟩,Z1419,Z2023,(R (R (R Z2881 u52 52) u64 64) u184 184)⟩⟩,⟨⟨⟨(R u6 Z261 6),Z3315,(R u6 Z261 6),(R u6 Z261 6)⟩,⟨Z925,Z4045,Z925,Z925⟩,Z1576,Z2336⟩,⟨⟨Z453,Z3548,Z453,Z453⟩,⟨(R u70 Z1095 70),Z4115,(R u70 Z1095 70),(R u70 Z1095 70)⟩,Z1731,Z2541⟩,⟨⟨Z587,Z3907,Z587,Z587⟩,Z1339,Z1892,Z2785⟩,⟨⟨Z755,Z3978,Z755,Z755⟩,Z1468,Z2061,Z2910⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R u61 (R u57 Z3118 57) 61),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R (R (R Z814 u25 25) u49 49) u145 145),Z3998,(R (R (R Z814 u25 25) u49 49) u145 145),(R (R (R Z814 u25 25) u49 49) u145 145)⟩,Z1512,Z2203⟩,⟨⟨(R u7 (R Z298 u5 5) 7),Z3375,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨Z984,Z4067,Z984,Z984⟩,Z1617,Z2401⟩,⟨⟨Z495,Z3651,Z495,Z495⟩,⟨(R u71 Z1148 71),Z4137,(R u71 Z1148 71),(R u71 Z1148 71)⟩,Z1772,(R (R (R Z2619 u52 52) u59 59) u179 179)⟩,⟨⟨Z633,(R Z3927 u115 115),Z633,Z633⟩,Z1382,(R u70 Z1947 70),Z2814⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3231,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z868,Z4016,Z868,Z868⟩,Z1537,Z2261⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3424,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨(R Z1027 u5 5),(R Z4084 u115 115),(R Z1027 u5 5),(R Z1027 u5 5)⟩,Z1640,Z2422⟩,⟨⟨Z529,Z3756,Z529,Z529⟩,⟨Z1186,(R Z4157 u115 115),Z1186,Z1186⟩,Z1828,Z2700⟩,⟨⟨Z686,Z3947,Z686,Z686⟩,Z1404,(R u71 Z1997 71),Z2841⟩⟩,⟨⟨⟨Z162,Z3299,Z162,Z162⟩,⟨Z899,Z4033,Z899,Z899⟩,Z1562,(R u61 Z2286 61)⟩,⟨⟨Z428,Z3498,Z428,Z428⟩,⟨(R u6 Z1060 6),Z4102,(R u6 Z1060 6),(R u6 Z1060 6)⟩,Z1705,Z2468⟩,⟨⟨Z569,Z3871,Z569,Z569⟩,(R (R (R Z1293 u25 25) u58 58) u154 154),(R Z1874 u5 5),Z2757⟩,⟨⟨(R u71 Z727 71),Z3964,(R u71 Z727 71),(R u71 Z727 71)⟩,Z1424,Z2034,Z2890⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3320,(R u70 Z271 70),(R u70 Z271 70)⟩,⟨(R Z947 u115 115),Z4050,(R Z947 u115 115),(R Z947 u115 115)⟩,Z1582,(R Z2353 u62 62)⟩,⟨⟨Z460,Z3602,Z460,Z460⟩,⟨(R u70 Z1102 70),Z4119,(R u70 Z1102 70),(R u70 Z1102 70)⟩,Z1742,(R (R (R (R Z2565 u49 49) u52 52) u58 58) u178 178)⟩,⟨⟨(R Z604 u5 5),Z3911,(R Z604 u5 5),(R Z604 u5 5)⟩,(R (R Z1347 u59 59) u155 155),(R Z1902 u69 69),(R u126 Z2790 126)⟩,⟨⟨Z771,Z3982,Z771,Z771⟩,(R (R Z1479 u89 89) u125 125),(R (R (R (R Z2140 u41 41) u44 44) u58 58) u170 170),(R u123 (R u121 Z3029 121) 123)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R u61 Z3129 61) u62 62),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R (R Z840 u89 89) u113 113),Z4002,(R (R Z840 u89 89) u113 113),(R (R Z840 u89 89) u113 113)⟩,(R u126 Z1517 126),(R Z2218 u105 105)⟩,⟨⟨(R u71 Z308 71),Z3382,(R u71 Z308 71),(R u71 Z308 71)⟩,⟨Z990,(R Z4071 u115 115),Z990,Z990⟩,Z1623,Z2409⟩,⟨⟨Z503,Z3670,Z503,Z503⟩,⟨(R u71 Z1155 71),Z4142,(R u71 Z1155 71),(R u71 Z1155 71)⟩,(R Z1795 u115 115),Z2687⟩,⟨⟨(R u6 Z647 6),Z3931,(R u6 Z647 6),(R u6 Z647 6)⟩,Z1386,(R u7 Z1965 7),Z2819⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),(R u123 Z3244 123),(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z876,Z4020,Z876,Z876⟩,Z1541,Z2265⟩,⟨⟨Z368,Z3443,Z368,Z368⟩,⟨Z1035,Z4089,Z1035,Z1035⟩,(R (R (R Z1661 u41 41) u49 49) u161 161),Z2434⟩,⟨⟨(R (R Z551 u44 44) u140 140),Z3816,(R (R Z551 u44 44) u140 140),(R (R Z551 u44 44) u140 140)⟩,⟨Z1200,Z4162,Z1200,Z1200⟩,Z1837,(R u61 Z2715 61)⟩,⟨⟨(R u7 Z695 7),Z3951,(R u7 Z695 7),(R u7 Z695 7)⟩,Z1409,(R u71 Z2003 71),(R Z2854 u115 115)⟩⟩,⟨⟨⟨Z188,(R u126 Z3303 126),Z188,Z188⟩,⟨Z905,Z4037,Z905,Z905⟩,Z1566,(R (R (R Z2325 u105 105) u110 110) u125 125)⟩,⟨⟨Z437,Z3517,Z437,Z437⟩,⟨(R u6 Z1073 6),Z4106,(R u6 Z1073 6),(R u6 Z1073 6)⟩,Z1716,Z2478⟩,⟨⟨Z575,Z3898,Z575,Z575⟩,Z1312,Z1879,Z2766⟩,⟨⟨Z735,(R Z3968 u115 115),Z735,Z735⟩,Z1428,Z2043,Z2899⟩⟩,⟨⟨⟨(R u70 Z275 70),Z3324,(R u70 Z275 70),(R u70 Z275 70)⟩,⟨Z951,Z4054,Z951,Z951⟩,Z1586,Z2384⟩,⟨⟨Z469,Z3611,Z469,Z469⟩,⟨(R u7 Z1113 7),Z4124,(R u7 Z1113 7),(R u7 Z1113 7)⟩,Z1746,Z2583⟩,⟨⟨Z612,Z3915,Z612,Z612⟩,Z1365,(R u6 Z1915 6),(R u126 Z2794 126)⟩,⟨⟨Z778,Z3986,Z778,Z778⟩,Z1483,(R (R (R Z2164 u105 105) u110 110) u122 122),(R u123 (R Z3050 u115 115) 123)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R u126 (R (R (R Z3207 u110 110) u122 122) u125 125) 126),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z850,Z4006,Z850,Z850⟩,(R u126 Z1522 126),Z2253⟩,⟨⟨(R u71 Z312 71),Z3388,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨Z999,Z4076,Z999,Z999⟩,Z1629,Z2413⟩,⟨⟨Z510,Z3692,Z510,Z510⟩,⟨Z1168,(R Z4147 u115 115),Z1168,Z1168⟩,Z1803,Z2691⟩,⟨⟨(R u6 Z653 6),Z3937,(R u6 Z653 6),(R u6 Z653 6)⟩,Z1390,(R u7 Z1973 7),Z2824⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R u123 Z3254 123),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z884,Z4024,Z884,Z884⟩,Z1546,Z2269⟩,⟨⟨(R (R (R Z391 u25 25) u41 41) u137 137),Z3469,(R (R (R Z391 u25 25) u41 41) u137 137),(R (R (R Z391 u25 25) u41 41) u137 137)⟩,⟨Z1043,Z4093,Z1043,Z1043⟩,(R (R Z1687 u105 105) u113 113),Z2444⟩,⟨⟨Z556,Z3824,Z556,Z556⟩,Z1212,Z1842,(R (R Z2747 u113 113) u125 125)⟩,⟨⟨(R u7 Z706 7),Z3955,(R u7 Z706 7),(R u7 Z706 7)⟩,Z1415,Z2016,Z2863⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3307,(R u6 Z256 6),(R u6 Z256 6)⟩,⟨Z913,Z4041,Z913,Z913⟩,Z1571,Z2330⟩,⟨⟨Z446,Z3525,Z446,Z446⟩,⟨(R u70 Z1086 70),Z4110,(R u70 Z1086 70),(R u70 Z1086 70)⟩,Z1724,(R Z2484 u110 110)⟩,⟨⟨Z579,Z3903,Z579,Z579⟩,(R (R Z1319 u89 89) u122 122),Z1884,(R u126 Z2781 126)⟩,⟨⟨Z746,Z3972,Z746,Z746⟩,(R (R Z1449 u25 25) u157 157),Z2051,Z2906⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3351,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨Z963,Z4058,Z963,Z963⟩,Z1595,Z2388⟩,⟨⟨Z478,Z3635,Z478,Z478⟩,⟨(R u7 Z1122 7),Z4128,(R u7 Z1122 7),(R u7 Z1122 7)⟩,Z1752,(R (R Z2591 u113 113) u122 122)⟩,⟨⟨Z619,Z3919,Z619,Z619⟩,(R Z1369 u89 89),(R u6 Z1923 6),Z2806⟩,⟨⟨Z787,Z3990,Z787,Z787⟩,Z1492,(R (R Z2169 u110 110) u122 122),(R u123 Z3085 123)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z3104 u122 122),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u1 Z795 1),Z3995,(R u1 Z795 1),(R u1 Z795 1)⟩,Z1509,(R (R (R (R Z2194 u41 41) u44 44) u59 59) u171 171)⟩,⟨⟨(R u7 Z295 7),Z3359,(R u7 Z295 7),(R u7 Z295 7)⟩,⟨Z978,Z4064,Z978,Z978⟩,(R (R Z1613 u64 64) u160 160),Z2394⟩,⟨⟨Z487,Z3645,Z487,Z487⟩,⟨(R u71 Z1142 71),(R Z4134 u115 115),(R u71 Z1142 71),(R u71 Z1142 71)⟩,Z1763,(R (R (R (R Z2616 u49 49) u52 52) u59 59) u179 179)⟩,⟨⟨(R Z630 u69 69),Z3924,(R Z630 u69 69),(R Z630 u69 69)⟩,Z1379,(R u70 Z1938 70),Z2811⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),(R u61 Z3225 61),(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z860,Z4013,Z860,Z860⟩,Z1534,Z2258⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3417,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨Z1004,Z4081,Z1004,Z1004⟩,Z1637,Z2419⟩,⟨⟨Z526,Z3749,Z526,Z526⟩,⟨Z1178,(R Z4153 u115 115),Z1178,Z1178⟩,(R (R (R Z1823 u44 44) u52 52) u164 164),(R Z2696 u115 115)⟩,⟨⟨(R u70 Z673 70),Z3944,(R u70 Z673 70),(R u70 Z673 70)⟩,Z1395,(R u71 Z1991 71),Z2835⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R u126 Z3293 126),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z896,Z4029,Z896,Z896⟩,Z1558,Z2275⟩,⟨⟨Z421,Z3491,Z421,Z421⟩,⟨(R Z1054 u69 69),Z4098,(R Z1054 u69 69),(R Z1054 u69 69)⟩,Z1699,(R (R (R Z2460 u44 44) u64 64) u176 176)⟩,⟨⟨Z565,Z3867,Z565,Z565⟩,Z1286,Z1850,Z2753⟩,⟨⟨(R u71 Z721 71),Z3960,(R u71 Z721 71),(R u71 Z721 71)⟩,Z1420,Z2025,(R (R Z2883 u64 64) u184 184)⟩⟩,⟨⟨⟨(R u6 Z262 6),Z3317,(R u6 Z262 6),(R u6 Z262 6)⟩,⟨Z926,Z4047,Z926,Z926⟩,Z1578,Z2340⟩,⟨⟨Z454,Z3550,Z454,Z454⟩,⟨(R u70 Z1097 70),Z4116,(R u70 Z1097 70),(R u70 Z1097 70)⟩,Z1733,Z2560⟩,⟨⟨Z592,Z3908,Z592,Z592⟩,(R (R (R Z1344 u25 25) u59 59) u155 155),Z1895,Z2786⟩,⟨⟨Z758,Z3979,Z758,Z758⟩,(R (R Z1476 u89 89) u125 125),Z2117,Z2911⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R u61 (R u57 Z3122 57) 61),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨(R u65 Z821 65),Z3999,(R u65 Z821 65),(R u65 Z821 65)⟩,Z1513,Z2214⟩,⟨⟨(R u71 Z301 71),Z3376,(R u71 Z301 71),(R u71 Z301 71)⟩,⟨Z985,Z4068,Z985,Z985⟩,Z1620,Z2404⟩,⟨⟨Z496,Z3661,Z496,Z496⟩,⟨(R u71 Z1150 71),Z4139,(R u71 Z1150 71),(R u71 Z1150 71)⟩,Z1773,Z2684⟩,⟨⟨(R u6 Z635 6),(R Z3928 u115 115),(R u6 Z635 6),(R u6 Z635 6)⟩,Z1383,(R u70 Z1950 70),Z2815⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),(R (R (R Z3236 u59 59) u64 64) u191 191),(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z872,Z4017,Z872,Z872⟩,Z1538,Z2262⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3425,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨(R Z1028 u5 5),Z4085,(R Z1028 u5 5),(R Z1028 u5 5)⟩,(R u1 Z1644 1),Z2424⟩,⟨⟨Z532,Z3757,Z532,Z532⟩,⟨Z1190,Z4158,Z1190,Z1190⟩,Z1829,(R u61 Z2702 61)⟩,⟨⟨(R u7 Z688 7),Z3948,(R u7 Z688 7),(R u7 Z688 7)⟩,Z1405,(R u71 Z1999 71),Z2846⟩⟩,⟨⟨⟨Z163,Z3300,Z163,Z163⟩,⟨Z900,Z4034,Z900,Z900⟩,Z1563,(R (R Z2298 u41 41) u173 173)⟩,⟨⟨Z431,Z3500,Z431,Z431⟩,⟨(R u6 Z1063 6),Z4103,(R u6 Z1063 6),(R u6 Z1063 6)⟩,Z1707,Z2469⟩,⟨⟨Z572,Z3872,Z572,Z572⟩,(R (R (R Z1294 u25 25) u58 58) u154 154),(R Z1875 u5 5),Z2759⟩,⟨⟨(R u71 Z729 71),Z3965,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1425,Z2035,Z2891⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3321,(R u70 Z272 70),(R u70 Z272 70)⟩,⟨(R Z948 u115 115),Z4051,(R Z948 u115 115),(R Z948 u115 115)⟩,Z1583,(R Z2354 u62 62)⟩,⟨⟨Z463,Z3603,Z463,Z463⟩,⟨(R u70 Z1103 70),Z4120,(R u70 Z1103 70),(R u70 Z1103 70)⟩,Z1743,(R (R (R Z2567 u52 52) u58 58) u178 178)⟩,⟨⟨Z607,Z3912,Z607,Z607⟩,Z1353,(R Z1904 u69 69),Z2791⟩,⟨⟨Z772,Z3983,Z772,Z772⟩,(R (R Z1480 u89 89) u125 125),(R (R (R (R Z2141 u41 41) u44 44) u58 58) u170 170),(R u123 (R u121 Z3037 121) 123)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u126 Z3199 126),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z845,(R Z4003 u115 115),Z845,Z845⟩,Z1518,Z2250⟩,⟨⟨(R u71 Z309 71),Z3384,(R u71 Z309 71),(R u71 Z309 71)⟩,⟨Z992,Z4072,Z992,Z992⟩,Z1625,Z2410⟩,⟨⟨Z504,Z3689,Z504,Z504⟩,⟨(R u71 Z1156 71),Z4143,(R u71 Z1156 71),(R u71 Z1156 71)⟩,(R Z1798 u115 115),Z2688⟩,⟨⟨(R u6 Z648 6),Z3932,(R u6 Z648 6),(R u6 Z648 6)⟩,Z1387,(R u7 Z1967 7),Z2820⟩⟩,⟨⟨⟨Z88,Z3245,Z88,Z88⟩,⟨Z878,Z4021,Z878,Z878⟩,Z1543,Z2266⟩,⟨⟨(R u1 Z370 1),Z3445,(R u1 Z370 1),(R u1 Z370 1)⟩,⟨Z1037,Z4090,Z1037,Z1037⟩,(R u65 Z1670 65),Z2435⟩,⟨⟨(R (R Z552 u44 44) u140 140),Z3817,(R (R Z552 u44 44) u140 140),(R (R Z552 u44 44) u140 140)⟩,⟨Z1202,Z4164,Z1202,Z1202⟩,Z1839,(R (R Z2723 u49 49) u181 181)⟩,⟨⟨(R u7 Z701 7),Z3952,(R u7 Z701 7),(R u7 Z701 7)⟩,Z1412,(R u71 Z2004 71),(R Z2857 u115 115)⟩⟩,⟨⟨⟨Z189,(R u126 Z3304 126),Z189,Z189⟩,⟨Z907,Z4038,Z907,Z907⟩,Z1567,(R (R Z2326 u110 110) u125 125)⟩,⟨⟨Z440,Z3519,Z440,Z440⟩,⟨(R u6 Z1074 6),(R Z4107 u115 115),(R u6 Z1074 6),(R u6 Z1074 6)⟩,Z1720,Z2480⟩,⟨⟨Z576,Z3900,Z576,Z576⟩,(R Z1316 u89 89),Z1880,(R Z2777 u62 62)⟩,⟨⟨Z739,Z3969,Z739,Z739⟩,(R u61 Z1432 61),Z2045,Z2902⟩⟩,⟨⟨⟨(R u70 Z276 70),Z3326,(R u70 Z276 70),(R u70 Z276 70)⟩,⟨Z952,Z4055,Z952,Z952⟩,Z1587,Z2385⟩,⟨⟨Z472,Z3613,Z472,Z472⟩,⟨(R u7 Z1116 7),Z4125,(R u7 Z1116 7),(R u7 Z1116 7)⟩,Z1748,Z2586⟩,⟨⟨Z613,Z3916,Z613,Z613⟩,(R u123 Z1366 123),(R u6 Z1918 6),(R u126 Z2796 126)⟩,⟨⟨Z781,Z3987,Z781,Z781⟩,Z1484,(R (R (R Z2166 u105 105) u110 110) u122 122),Z3052⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R u126 (R (R Z3208 u110 110) u125 125) 126),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z852,Z4007,Z852,Z852⟩,(R u126 Z1523 126),Z2254⟩,⟨⟨(R u71 Z313 71),Z3390,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨Z1000,Z4077,Z1000,Z1000⟩,Z1633,Z2414⟩,⟨⟨Z512,Z3696,Z512,Z512⟩,⟨Z1170,Z4148,Z1170,Z1170⟩,Z1806,Z2692⟩,⟨⟨(R u70 Z661 70),Z3938,(R u70 Z661 70),(R u70 Z661 70)⟩,Z1391,(R u7 Z1976 7),Z2829⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R u123 Z3256 123),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z886,Z4025,Z886,Z886⟩,Z1547,Z2270⟩,⟨⟨(R u65 Z396 65),Z3470,(R u65 Z396 65),(R u65 Z396 65)⟩,⟨Z1045,Z4094,Z1045,Z1045⟩,Z1693,Z2450⟩,⟨⟨Z557,Z3825,Z557,Z557⟩,Z1213,Z1846,(R (R Z2748 u113 113) u125 125)⟩,⟨⟨(R Z709 u143 143),Z3956,(R Z709 u143 143),(R Z709 u143 143)⟩,Z1416,Z2017,Z2869⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3308,(R u6 Z257 6),(R u6 Z257 6)⟩,⟨Z916,(R Z4042 u115 115),Z916,Z916⟩,Z1572,Z2331⟩,⟨⟨Z448,Z3545,Z448,Z448⟩,⟨(R u70 Z1089 70),Z4112,(R u70 Z1089 70),(R u70 Z1089 70)⟩,Z1725,(R Z2485 u110 110)⟩,⟨⟨Z580,Z3904,Z580,Z580⟩,(R (R Z1320 u89 89) u122 122),Z1886,Z2782⟩,⟨⟨Z749,Z3973,Z749,Z749⟩,Z1456,Z2054,Z2907⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3352,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨(R (R Z973 u52 52) u148 148),Z4059,(R (R Z973 u52 52) u148 148),(R (R Z973 u52 52) u148 148)⟩,Z1601,Z2389⟩,⟨⟨Z480,Z3639,Z480,Z480⟩,⟨(R u7 Z1127 7),Z4129,(R u7 Z1127 7),(R u7 Z1127 7)⟩,Z1754,(R (R Z2592 u113 113) u122 122)⟩,⟨⟨Z622,Z3920,Z622,Z622⟩,Z1375,(R u6 Z1924 6),Z2807⟩,⟨⟨Z789,Z3991,Z789,Z789⟩,Z1493,Z2170,(R u123 Z3087 123)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),(R u61 (R u57 Z3116 57) 61),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u1 Z798 1),Z3996,(R u1 Z798 1),(R u1 Z798 1)⟩,Z1510,(R (R (R Z2195 u44 44) u59 59) u171 171)⟩,⟨⟨(R u7 Z296 7),Z3372,(R u7 Z296 7),(R u7 Z296 7)⟩,⟨Z980,Z4065,Z980,Z980⟩,Z1615,Z2395⟩,⟨⟨Z490,Z3647,Z490,Z490⟩,⟨(R u71 Z1144 71),Z4135,(R u71 Z1144 71),(R u71 Z1144 71)⟩,Z1768,(R (R (R Z2617 u49 49) u52 52) u179 179)⟩,⟨⟨(R Z631 u69 69),Z3925,(R Z631 u69 69),(R Z631 u69 69)⟩,Z1380,(R u70 Z1941 70),Z2812⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),(R u61 Z3226 61),(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z863,Z4014,Z863,Z863⟩,Z1535,Z2259⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3420,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨Z1015,Z4082,Z1015,Z1015⟩,Z1638,Z2420⟩,⟨⟨Z527,Z3750,Z527,Z527⟩,⟨Z1181,(R Z4154 u115 115),Z1181,Z1181⟩,(R (R (R Z1824 u44 44) u52 52) u164 164),(R Z2697 u115 115)⟩,⟨⟨(R u70 Z676 70),Z3945,(R u70 Z676 70),(R u70 Z676 70)⟩,Z1402,(R u71 Z1993 71),Z2836⟩⟩,⟨⟨⟨Z141,(R u126 Z3294 126),Z141,Z141⟩,⟨Z897,Z4031,Z897,Z897⟩,Z1560,Z2276⟩,⟨⟨Z424,Z3495,Z424,Z424⟩,⟨(R Z1055 u69 69),Z4099,(R Z1055 u69 69),(R Z1055 u69 69)⟩,Z1701,(R (R (R Z2461 u44 44) u64 64) u176 176)⟩,⟨⟨Z566,Z3868,Z566,Z566⟩,(R (R (R Z1291 u25 25) u58 58) u154 154),Z1851,Z2754⟩,⟨⟨(R u71 Z723 71),Z3962,(R u71 Z723 71),(R u71 Z723 71)⟩,Z1421,Z2028,(R (R (R Z2884 u52 52) u64 64) u184 184)⟩⟩,⟨⟨⟨(R u6 Z263 6),Z3318,(R u6 Z263 6),(R u6 Z263 6)⟩,⟨Z929,Z4048,Z929,Z929⟩,Z1579,Z2342⟩,⟨⟨Z457,Z3551,Z457,Z457⟩,⟨(R u70 Z1099 70),(R Z4117 u115 115),(R u70 Z1099 70),(R u70 Z1099 70)⟩,Z1736,(R (R (R (R Z2562 u49 49) u52 52) u58 58) u178 178)⟩,⟨⟨(R Z601 u5 5),Z3909,(R Z601 u5 5),(R Z601 u5 5)⟩,(R (R (R Z1345 u25 25) u59 59) u155 155),(R Z1900 u69 69),(R u126 Z2787 126)⟩,⟨⟨Z760,Z3980,Z760,Z760⟩,(R (R Z1477 u89 89) u125 125),Z2135,(R u123 (R u121 Z3026 121) 123)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u61 (R u57 Z3123 57) 61),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u65 Z824 65),Z4000,(R u65 Z824 65),(R u65 Z824 65)⟩,(R u126 Z1514 126),(R u123 Z2215 123)⟩,⟨⟨(R u71 Z302 71),Z3378,(R u71 Z302 71),(R u71 Z302 71)⟩,⟨Z986,Z4069,Z986,Z986⟩,Z1621,Z2406⟩,⟨⟨Z500,Z3663,Z500,Z500⟩,⟨(R u71 Z1152 71),Z4140,(R u71 Z1152 71),(R u71 Z1152 71)⟩,Z1774,Z2685⟩,⟨⟨(R u6 Z638 6),Z3929,(R u6 Z638 6),(R u6 Z638 6)⟩,Z1384,(R Z1952 u110 110),Z2817⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),(R u123 Z3242 123),(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z873,Z4018,Z873,Z873⟩,Z1539,Z2263⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3427,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨Z1032,Z4086,Z1032,Z1032⟩,(R u1 Z1647 1),Z2430⟩,⟨⟨Z538,Z3810,Z538,Z538⟩,⟨Z1194,Z4159,Z1194,Z1194⟩,Z1831,Z2703⟩,⟨⟨(R u7 Z691 7),Z3949,(R u7 Z691 7),(R u7 Z691 7)⟩,Z1406,(R u71 Z2000 71),Z2847⟩⟩,⟨⟨⟨Z164,(R u126 Z3301 126),Z164,Z164⟩,⟨Z902,Z4035,Z902,Z902⟩,Z1564,Z2317⟩,⟨⟨Z433,Z3501,Z433,Z433⟩,⟨(R u6 Z1069 6),Z4104,(R u6 Z1069 6),(R u6 Z1069 6)⟩,Z1710,Z2470⟩,⟨⟨Z573,Z3896,Z573,Z573⟩,(R (R Z1295 u58 58) u154 154),(R Z1876 u5 5),Z2760⟩,⟨⟨(R u71 Z730 71),Z3966,(R u71 Z730 71),(R u71 Z730 71)⟩,Z1426,Z2038,Z2896⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3322,(R u70 Z273 70),(R u70 Z273 70)⟩,⟨(R Z949 u115 115),Z4052,(R Z949 u115 115),(R Z949 u115 115)⟩,Z1584,Z2382⟩,⟨⟨Z466,Z3608,Z466,Z466⟩,⟨Z1105,Z4122,Z1105,Z1105⟩,Z1744,Z2579⟩,⟨⟨Z609,Z3913,Z609,Z609⟩,(R u123 Z1355 123),Z1905,Z2792⟩,⟨⟨Z775,Z3984,Z775,Z775⟩,Z1481,(R (R (R Z2143 u44 44) u58 58) u170 170),(R u123 (R u121 Z3038 121) 123)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R u126 (R (R (R Z3205 u110 110) u122 122) u125 125) 126),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z847,(R Z4004 u115 115),Z847,Z847⟩,Z1519,Z2251⟩,⟨⟨(R u71 Z310 71),Z3385,(R u71 Z310 71),(R u71 Z310 71)⟩,⟨Z993,Z4073,Z993,Z993⟩,Z1626,Z2411⟩,⟨⟨Z506,Z3690,Z506,Z506⟩,⟨Z1158,Z4144,Z1158,Z1158⟩,Z1799,Z2689⟩,⟨⟨(R u6 Z650 6),Z3933,(R u6 Z650 6),(R u6 Z650 6)⟩,Z1388,(R u7 Z1968 7),Z2821⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3246,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z880,Z4022,Z880,Z880⟩,Z1544,Z2267⟩,⟨⟨(R u1 Z373 1),Z3446,(R u1 Z373 1),(R u1 Z373 1)⟩,⟨Z1039,Z4091,Z1039,Z1039⟩,(R u65 Z1673 65),Z2437⟩,⟨⟨(R (R Z553 u44 44) u140 140),Z3820,(R (R Z553 u44 44) u140 140),(R (R Z553 u44 44) u140 140)⟩,⟨Z1207,Z4166,Z1207,Z1207⟩,Z1840,Z2729⟩,⟨⟨(R u7 Z703 7),Z3953,(R u7 Z703 7),(R u7 Z703 7)⟩,Z1413,Z2011,Z2859⟩⟩,⟨⟨⟨Z190,(R u126 Z3305 126),Z190,Z190⟩,⟨Z909,Z4039,Z909,Z909⟩,Z1569,(R (R (R Z2327 u105 105) u110 110) u125 125)⟩,⟨⟨Z442,Z3521,Z442,Z442⟩,⟨(R u6 Z1076 6),Z4108,(R u6 Z1076 6),(R u6 Z1076 6)⟩,Z1721,(R Z2482 u110 110)⟩,⟨⟨Z577,Z3901,Z577,Z577⟩,(R (R Z1317 u89 89) u122 122),Z1881,(R Z2778 u62 62)⟩,⟨⟨Z743,Z3970,Z743,Z743⟩,(R u61 Z1437 61),Z2048,Z2903⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3327,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z954,Z4056,Z954,Z954⟩,Z1589,Z2386⟩,⟨⟨Z474,Z3632,Z474,Z474⟩,⟨(R u7 Z1118 7),(R Z4126 u115 115),(R u7 Z1118 7),(R u7 Z1118 7)⟩,Z1749,(R (R Z2588 u113 113) u122 122)⟩,⟨⟨Z616,Z3917,Z616,Z616⟩,(R u123 Z1367 123),(R u6 Z1920 6),(R u126 Z2797 126)⟩,⟨⟨Z784,Z3988,Z784,Z784⟩,Z1486,(R (R Z2167 u105 105) u122 122),(R u123 Z3083 123)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R u126 (R (R (R Z3209 u110 110) u122 122) u125 125) 126),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z854,Z4008,Z854,Z854⟩,(R u126 Z1525 126),Z2255⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3412,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨Z1001,Z4078,Z1001,Z1001⟩,Z1634,Z2415⟩,⟨⟨Z521,Z3743,Z521,Z521⟩,⟨Z1172,Z4149,Z1172,Z1172⟩,Z1812,Z2693⟩,⟨⟨(R u70 Z664 70),Z3940,(R u70 Z664 70),(R u70 Z664 70)⟩,Z1392,(R u7 Z1977 7),Z2830⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z3261 u125 125),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z889,(R Z4026 u115 115),Z889,Z889⟩,Z1552,Z2272⟩,⟨⟨(R u65 Z399 65),Z3472,(R u65 Z399 65),(R u65 Z399 65)⟩,⟨Z1048,Z4095,Z1048,Z1048⟩,Z1695,(R (R (R Z2456 u44 44) u64 64) u176 176)⟩,⟨⟨Z558,Z3854,Z558,Z558⟩,Z1215,Z1847,(R Z2750 u125 125)⟩,⟨⟨(R u71 Z714 71),Z3957,(R u71 Z714 71),(R u71 Z714 71)⟩,Z1417,Z2019,Z2875⟩⟩,⟨⟨⟨(R u6 Z258 6),Z3309,(R u6 Z258 6),(R u6 Z258 6)⟩,⟨Z919,Z4043,Z919,Z919⟩,Z1573,Z2333⟩,⟨⟨Z450,Z3546,Z450,Z450⟩,⟨(R u70 Z1091 70),Z4113,(R u70 Z1091 70),(R u70 Z1091 70)⟩,Z1727,Z2486⟩,⟨⟨Z581,Z3905,Z581,Z581⟩,(R Z1321 u122 122),Z1889,Z2783⟩,⟨⟨Z751,Z3974,Z751,Z751⟩,Z1457,Z2059,Z2908⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3353,(R u7 Z285 7),(R u7 Z285 7)⟩,⟨(R (R Z975 u52 52) u148 148),Z4060,(R (R Z975 u52 52) u148 148),(R (R Z975 u52 52) u148 148)⟩,(R (R Z1609 u64 64) u160 160),Z2390⟩,⟨⟨Z481,Z3641,Z481,Z481⟩,⟨(R u7 Z1129 7),Z4131,(R u7 Z1129 7),(R u7 Z1129 7)⟩,Z1757,(R Z2593 u122 122)⟩,⟨⟨Z625,Z3921,Z625,Z625⟩,Z1376,(R u6 Z1925 6),Z2808⟩,⟨⟨Z790,Z3992,Z790,Z790⟩,(R Z1505 u62 62),Z2188,(R u123 Z3088 123)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),(R u61 (R u57 Z3117 57) 61),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u1 Z804 1),Z3997,(R u1 Z804 1),(R u1 Z804 1)⟩,(R u126 Z1511 126),(R u123 Z2202 123)⟩,⟨⟨(R u7 Z297 7),Z3373,(R u7 Z297 7),(R u7 Z297 7)⟩,⟨Z981,Z4066,Z981,Z981⟩,Z1616,Z2399⟩,⟨⟨Z493,Z3649,Z493,Z493⟩,⟨(R u71 Z1146 71),Z4136,(R u71 Z1146 71),(R u71 Z1146 71)⟩,Z1769,(R (R (R (R Z2618 u49 49) u52 52) u59 59) u179 179)⟩,⟨⟨(R Z632 u69 69),Z3926,(R Z632 u69 69),(R Z632 u69 69)⟩,Z1381,(R u70 Z1944 70),Z2813⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),(R u61 Z3227 61),(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z866,Z4015,Z866,Z866⟩,Z1536,Z2260⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3422,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨(R Z1025 u5 5),Z4083,(R Z1025 u5 5),(R Z1025 u5 5)⟩,Z1639,Z2421⟩,⟨⟨Z528,Z3754,Z528,Z528⟩,⟨Z1184,(R Z4155 u115 115),Z1184,Z1184⟩,(R (R (R Z1825 u44 44) u52 52) u164 164),(R Z2698 u115 115)⟩,⟨⟨(R Z682 u110 110),Z3946,(R Z682 u110 110),(R Z682 u110 110)⟩,Z1403,(R u71 Z1994 71),Z2840⟩⟩,⟨⟨⟨Z161,Z3298,Z161,Z161⟩,⟨Z898,Z4032,Z898,Z898⟩,Z1561,(R u61 Z2279 61)⟩,⟨⟨Z425,Z3496,Z425,Z425⟩,⟨Z1057,Z4101,Z1057,Z1057⟩,Z1704,Z2467⟩,⟨⟨Z568,Z3870,Z568,Z568⟩,(R (R (R Z1292 u25 25) u58 58) u154 154),Z1852,Z2756⟩,⟨⟨(R u71 Z726 71),Z3963,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1423,Z2033,(R (R (R Z2885 u52 52) u64 64) u184 184)⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3319,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨Z935,Z4049,Z935,Z935⟩,Z1581,(R Z2352 u62 62)⟩,⟨⟨Z459,Z3599,Z459,Z459⟩,⟨(R u70 Z1100 70),Z4118,(R u70 Z1100 70),(R u70 Z1100 70)⟩,Z1741,(R (R (R (R Z2563 u49 49) u52 52) u58 58) u178 178)⟩,⟨⟨(R Z602 u5 5),Z3910,(R Z602 u5 5),(R Z602 u5 5)⟩,(R (R (R Z1346 u25 25) u59 59) u155 155),(R Z1901 u69 69),(R u126 Z2788 126)⟩,⟨⟨Z761,Z3981,Z761,Z761⟩,(R Z1478 u125 125),(R (R (R (R Z2138 u41 41) u44 44) u58 58) u170 170),(R u123 (R u121 Z3028 121) 123)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u61 (R u57 Z3124 57) 61),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u65 Z830 65),Z4001,(R u65 Z830 65),(R u65 Z830 65)⟩,(R u126 Z1516 126),(R u123 Z2216 123)⟩,⟨⟨(R u71 Z303 71),Z3380,(R u71 Z303 71),(R u71 Z303 71)⟩,⟨Z988,Z4070,Z988,Z988⟩,Z1622,Z2408⟩,⟨⟨Z501,Z3665,Z501,Z501⟩,⟨(R u71 Z1153 71),(R Z4141 u115 115),(R u71 Z1153 71),(R u71 Z1153 71)⟩,Z1777,Z2686⟩,⟨⟨(R u6 Z644 6),Z3930,(R u6 Z644 6),(R u6 Z644 6)⟩,Z1385,Z1958,Z2818⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),(R u123 Z3243 123),(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z875,Z4019,Z875,Z875⟩,Z1540,Z2264⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3441,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨Z1034,Z4087,Z1034,Z1034⟩,(R u1 Z1653 1),Z2433⟩,⟨⟨(R (R Z550 u44 44) u140 140),Z3811,(R (R Z550 u44 44) u140 140),(R (R Z550 u44 44) u140 140)⟩,⟨Z1196,Z4161,Z1196,Z1196⟩,Z1833,(R u61 Z2714 61)⟩,⟨⟨(R u7 Z694 7),Z3950,(R u7 Z694 7),(R u7 Z694 7)⟩,Z1407,(R u71 Z2002 71),(R Z2853 u115 115)⟩⟩,⟨⟨⟨Z187,(R u126 Z3302 126),Z187,Z187⟩,⟨Z903,Z4036,Z903,Z903⟩,Z1565,(R (R (R Z2323 u105 105) u110 110) u125 125)⟩,⟨⟨Z434,Z3505,Z434,Z434⟩,⟨(R u6 Z1071 6),Z4105,(R u6 Z1071 6),(R u6 Z1071 6)⟩,Z1715,Z2471⟩,⟨⟨Z574,Z3897,Z574,Z574⟩,Z1307,(R Z1878 u5 5),Z2765⟩,⟨⟨(R u71 Z732 71),(R Z3967 u115 115),(R u71 Z732 71),(R u71 Z732 71)⟩,Z1427,Z2042,Z2897⟩⟩,⟨⟨⟨(R u70 Z274 70),Z3323,(R u70 Z274 70),(R u70 Z274 70)⟩,⟨(R Z950 u115 115),Z4053,(R Z950 u115 115),(R Z950 u115 115)⟩,Z1585,Z2383⟩,⟨⟨Z468,Z3610,Z468,Z468⟩,⟨Z1110,Z4123,Z1110,Z1110⟩,Z1745,Z2580⟩,⟨⟨Z610,Z3914,Z610,Z610⟩,(R u123 Z1357 123),(R u6 Z1912 6),(R u126 Z2793 126)⟩,⟨⟨Z777,Z3985,Z777,Z777⟩,Z1482,Z2158,(R u123 (R u121 Z3041 121) 123)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R u126 (R (R Z3206 u122 122) u125 125) 126),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z849,Z4005,Z849,Z849⟩,(R u126 Z1520 126),Z2252⟩,⟨⟨(R u71 Z311 71),Z3386,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨Z998,Z4074,Z998,Z998⟩,Z1628,Z2412⟩,⟨⟨Z507,Z3691,Z507,Z507⟩,⟨Z1163,Z4146,Z1163,Z1163⟩,Z1800,Z2690⟩,⟨⟨(R u6 Z651 6),Z3934,(R u6 Z651 6),(R u6 Z651 6)⟩,Z1389,(R u7 Z1971 7),Z2823⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3247,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z882,Z4023,Z882,Z882⟩,Z1545,Z2268⟩,⟨⟨(R u1 Z379 1),Z3449,(R u1 Z379 1),(R u1 Z379 1)⟩,⟨Z1041,Z4092,Z1041,Z1041⟩,(R u65 Z1679 65),Z2439⟩,⟨⟨Z554,Z3823,Z554,Z554⟩,Z1210,Z1841,Z2736⟩,⟨⟨(R u7 Z704 7),Z3954,(R u7 Z704 7),(R u7 Z704 7)⟩,Z1414,Z2013,Z2862⟩⟩,⟨⟨⟨(R u6 Z255 6),(R u126 Z3306 126),(R u6 Z255 6),(R u6 Z255 6)⟩,⟨Z911,Z4040,Z911,Z911⟩,Z1570,(R (R Z2328 u105 105) u125 125)⟩,⟨⟨Z443,Z3524,Z443,Z443⟩,⟨(R u6 Z1077 6),Z4109,(R u6 Z1077 6),(R u6 Z1077 6)⟩,Z1722,(R Z2483 u110 110)⟩,⟨⟨Z578,Z3902,Z578,Z578⟩,(R (R Z1318 u89 89) u122 122),Z1883,Z2780⟩,⟨⟨Z745,Z3971,Z745,Z745⟩,(R u61 Z1443 61),Z2049,Z2905⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3328,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨Z957,(R Z4057 u115 115),Z957,Z957⟩,Z1590,Z2387⟩,⟨⟨Z477,Z3633,Z477,Z477⟩,⟨(R u7 Z1120 7),Z4127,(R u7 Z1120 7),(R u7 Z1120 7)⟩,Z1751,(R (R Z2589 u113 113) u122 122)⟩,⟨⟨Z618,Z3918,Z618,Z618⟩,(R u123 Z1368 123),(R u6 Z1921 6),Z2802⟩,⟨⟨Z786,Z3989,Z786,Z786⟩,Z1487,(R (R (R Z2168 u105 105) u110 110) u122 122),(R u123 Z3084 123)⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),(R u126 (R (R Z3210 u110 110) u122 122) 126),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z856,Z4009,Z856,Z856⟩,(R u126 Z1526 126),Z2256⟩,⟨⟨Z315,Z3413,Z315,Z315⟩,⟨Z1002,Z4079,Z1002,Z1002⟩,Z1635,Z2416⟩,⟨⟨Z522,Z3745,Z522,Z522⟩,⟨Z1174,Z4150,Z1174,Z1174⟩,(R (R (R Z1820 u44 44) u52 52) u164 164),(R Z2694 u115 115)⟩,⟨⟨(R u70 Z667 70),Z3941,(R u70 Z667 70),(R u70 Z667 70)⟩,Z1393,(R u7 Z1978 7),Z2832⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R u126 Z3291 126),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z892,Z4027,Z892,Z892⟩,Z1553,Z2273⟩,⟨⟨(R u65 Z405 65),Z3488,(R u65 Z405 65),(R u65 Z405 65)⟩,⟨(R Z1051 u69 69),(R Z4096 u115 115),(R Z1051 u69 69),(R Z1051 u69 69)⟩,Z1696,(R (R (R Z2458 u44 44) u64 64) u176 176)⟩,⟨⟨Z560,Z3865,Z560,Z560⟩,Z1269,Z1848,(R (R Z2751 u113 113) u125 125)⟩,⟨⟨(R u71 Z717 71),Z3958,(R u71 Z717 71),(R u71 Z717 71)⟩,Z1418,Z2022,(R (R (R Z2880 u52 52) u64 64) u184 184)⟩⟩,⟨⟨⟨(R u6 Z259 6),Z3310,(R u6 Z259 6),(R u6 Z259 6)⟩,⟨Z921,Z4044,Z921,Z921⟩,Z1575,Z2334⟩,⟨⟨Z451,Z3547,Z451,Z451⟩,⟨(R u70 Z1093 70),Z4114,(R u70 Z1093 70),(R u70 Z1093 70)⟩,Z1730,(R Z2487 u110 110)⟩,⟨⟨Z586,Z3906,Z586,Z586⟩,Z1322,Z1890,(R u126 Z2784 126)⟩,⟨⟨Z752,Z3977,Z752,Z752⟩,Z1462,Z2060,Z2909⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3355,(R u7 Z286 7),(R u7 Z286 7)⟩,⟨(R (R Z976 u52 52) u148 148),Z4062,(R (R Z976 u52 52) u148 148),(R (R Z976 u52 52) u148 148)⟩,(R (R Z1610 u64 64) u160 160),Z2392⟩,⟨⟨Z484,Z3642,Z484,Z484⟩,⟨(R u7 Z1130 7),Z4132,(R u7 Z1130 7),(R u7 Z1130 7)⟩,Z1758,Z2613⟩,⟨⟨(R Z627 u69 69),Z3922,(R Z627 u69 69),(R Z627 u69 69)⟩,Z1377,(R Z1926 u166 166),Z2809⟩,⟨⟨Z791,Z3993,Z791,Z791⟩,(R Z1506 u62 62),(R (R (R (R Z2191 u41 41) u44 44) u59 59) u171 171),Z3095⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2161839 ok2161839)
