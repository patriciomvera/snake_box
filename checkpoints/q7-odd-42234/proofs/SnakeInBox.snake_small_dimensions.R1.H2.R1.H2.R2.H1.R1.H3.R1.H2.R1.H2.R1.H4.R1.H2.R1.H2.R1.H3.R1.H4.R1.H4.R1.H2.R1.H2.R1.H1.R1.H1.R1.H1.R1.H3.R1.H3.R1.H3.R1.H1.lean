import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H3_R1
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
private def s2441140 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 3162411) (lf 286739) (lf 286739)) (lf 102816082649251) (lf 127557309087880) (lf 131407277777063)) (node (node (lf 1237015) (lf 3391845) (lf 1237015) (lf 1237015)) (lf 3959840803) (lf 132506252353743) (lf 16175177933)) (node (node (lf 12684861589) (lf 119858042454056) (lf 12684861589) (lf 12684861589)) (lf 101716973658265) (lf 121510733373595) (lf 1007715)) (node (node (lf 125905692598437) (lf 126458870415456) (lf 125905692598437) (lf 125905692598437)) (lf 140200551866543) (lf 14967070927) (lf 141304224751841))) (node (node (node (lf 1679517) (lf 3424567) (lf 1679517) (lf 1679517)) (lf 11611234469) (lf 5436448843) (lf 62129454227497)) (node (node (lf 1677893641) (lf 3482023) (lf 1677893641) (lf 1677893641)) (lf 11363464596172608782372) (lf 1794259) (lf 69826572574823)) (node (node (lf 14966595743) (lf 136351522422836) (lf 14966595743) (lf 14966595743)) (lf 94905178115550791936065562) (lf 53332555767885) (lf 17181909176)) (node (node (lf 96218610196643) (lf 139654083887216) (lf 96218610196643) (lf 96218610196643)) (lf 97322144410151951708749891) (lf 141302345474257) (lf 3326211))) (node (node (node (lf 3422773267) (lf 3342661) (lf 3422773267) (lf 3422773267)) (lf 7449468967) (lf 15906513101) (lf 16712016101)) (node (node (lf 10404224882845128286226) (lf 3391869) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 11437260579666835947542) (lf 990909030104334484) (lf 140203907735759)) (node (node (lf 1335331) (lf 119859250413626) (lf 1335331) (lf 1335331)) (lf 33539064504365) (lf 139103053766813) (lf 14020088513050138345532)) (node (lf 26940786663461) (lf 117111747289283) (lf 15369789603) (lf 3162383))) (node (node (node (lf 46732801187861) (lf 3293529) (lf 46732801187861) (lf 46732801187861)) (lf 1369155862660497452) (lf 14966989007) (lf 15235375275)) (node (node (lf 2214830107) (lf 102264782405656) (lf 2214830107) (lf 2214830107)) (lf 31339772813337) (lf 189124053827668) (lf 13577312605488510992464)) (node (node (lf 8338730055520019054755) (lf 2080894) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 851282596235411612) (lf 53332690034719) (lf 14093884496544365527102)) (node (lf 128105521160357) (lf 13893165251) (lf 130307766132901) (lf 3490077)))) (node (node (node (node (lf 1335443) (lf 3309867) (lf 1335443) (lf 1335443)) (lf 837765199746654370) (lf 50033081278531) (lf 1071984270166999206)) (node (node (lf 100615582834835) (lf 3359079) (lf 100615582834835) (lf 100615582834835)) (lf 12550840499) (lf 1080987069898670284) (lf 15906676909)) (node (node (lf 1302559) (lf 131952670539816) (lf 1302559) (lf 1302559)) (lf 833265998702641304) (lf 999920078253867210) (lf 811059)) (node (node (lf 1026915284316102818) (lf 139653010145376) (lf 1026915284316102818) (lf 1026915284316102818)) (lf 860289795624386718) (lf 140202699612319) (lf 1157564759124410592))) (node (node (node (lf 647199) (lf 3440955) (lf 647199) (lf 647199)) (lf 12685025453) (lf 5436448837) (lf 136904835916005)) (node (node (lf 101715094462613) (lf 3473779) (lf 101715094462613) (lf 101715094462613)) (lf 103916265447573) (lf 14698569875) (lf 69826572574767)) (node (node (lf 12819095703) (lf 1490998) (lf 12819095703) (lf 12819095703)) (lf 103916399648923) (lf 68725987057693) (lf 8523849851)) (node (lf 127005338443943) (lf 15235326147) (lf 1153045214564843680) (lf 3482023))) (node (node (node (lf 12013707411) (lf 3342663) (lf 12013707411) (lf 12013707411)) (lf 12819243183) (lf 8707854109071898132676) (lf 136905372803241)) (node (node (lf 102814874558611) (lf 3506557) (lf 102814874558611) (lf 102814874558611)) (lf 101717107957927) (lf 120960574849172) (lf 16040911023)) (node (node (lf 2886000675) (lf 131953878499386) (lf 2886000675) (lf 2886000675)) (lf 68723570860061) (lf 139103322218701) (lf 140754468831452)) (node (lf 57727649128485) (lf 15369609413) (lf 1859779) (lf 3293455))) (node (node (node (lf 117108257235091) (lf 3277149) (lf 117108257235091) (lf 117108257235091)) (lf 132503030833321) (lf 16040714443) (lf 129757540335786)) (node (node (lf 2214830101) (lf 123155503644696) (lf 2214830101) (lf 2214830101)) (lf 66524279136281) (lf 52233044189259) (lf 13577312604388730732592)) (node (node (lf 29140078370853) (lf 126458065109076) (lf 29140078370853) (lf 29140078370853)) (lf 1135011022027194524) (lf 69825364451359) (lf 140754603065566)) (node (lf 8560081976655523119240) (lf 14027382981) (lf 1062977070778040484) (lf 3359011)))) (node (node (node (node (lf 17716936713) (lf 3277107) (lf 17716936713) (lf 17716936713)) (lf 7315234859) (lf 13758980291) (lf 1908841)) (node (node (lf 12282175639) (lf 3309933) (lf 12282175639) (lf 12282175639)) (lf 12282388643) (lf 5704933395) (lf 132507057823949)) (node (node (lf 4228112411) (lf 100067638165556) (lf 4228112411) (lf 4228112411)) (lf 1116994424494424216) (lf 999919527894007962) (lf 1859763)) (node (node (lf 1368103) (lf 138553766936676) (lf 1368103) (lf 1368103)) (lf 1144019320927797406) (lf 1843297) (lf 3162371))) (node (node (node (lf 1695903) (lf 3309885) (lf 1695903) (lf 1695903)) (lf 8707709976289488486564) (lf 7315497029) (lf 16175145191)) (node (node (lf 720660063086346376) (lf 3424633) (lf 720660063086346376) (lf 720660063086346376)) (lf 846777897163571348) (lf 46734814781461) (lf 13503584177088541343790)) (node (node (lf 1318945) (lf 125356540198966) (lf 1318945) (lf 1318945)) (lf 105015911211163) (lf 123709890978005) (lf 8523833403)) (node (lf 127005875298467) (lf 8338874188302428700867) (lf 6778806339) (lf 3227913))) (node (node (node (lf 12013756563) (lf 3178833) (lf 12013756563) (lf 12013756563)) (lf 12819226791) (lf 7449747535) (lf 16040960227)) (node (node (lf 120407194820755) (lf 3408255) (lf 120407194820755) (lf 120407194820755)) (lf 105015642742935) (lf 14899888278) (lf 140203773452463)) (node (node (lf 11208532131) (lf 1736788) (lf 11208532131) (lf 11208532131)) (lf 11658900734477227884572) (lf 9298167940976811344076) (lf 139104060407996)) (node (lf 89464347826474012186542088) (lf 1630279) (lf 59930162520101) (lf 3227925))) (node (node (node (lf 99516339658901) (lf 3342687) (lf 99516339658901) (lf 99516339658901)) (lf 131953275011240) (lf 1712209) (lf 62129722662989)) (node (node (lf 85837127663781805736280084) (lf 136349643374616) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 66524279021593) (lf 104576584825608357357961242) (lf 132507057856721)) (node (node (lf 10773348923201055662114) (lf 139652204838996) (lf 10773348923201055662114) (lf 10773348923201055662114)) (lf 69823216705567) (lf 123710025195727) (lf 140203706269886)) (node (lf 1400875) (lf 14027382921) (lf 1892455) (lf 3211559)))) (node (node (node (node (lf 630813) (lf 3473717) (lf 630813) (lf 630813)) (lf 4094009381) (lf 14698537163) (lf 66528037642343)) (node (node (lf 12282224791) (lf 3375473) (lf 12282224791) (lf 12282224791)) (lf 6863008549520194945170) (lf 1745107) (lf 139104127590605)) (node (node (lf 6375858207) (lf 123157382692916) (lf 6375858207) (lf 6375858207)) (lf 33539064487963) (lf 53332555816989) (lf 206716307046456)) (node (node (lf 56628540137507) (lf 138553901154406) (lf 56628540137507) (lf 56628540137507)) (lf 5570601027) (lf 12986944728738600452128) (lf 3227907))) (node (node (node (lf 1543675923) (lf 3547567) (lf 1543675923) (lf 1543675923)) (lf 7449485359) (lf 14832738507) (lf 15638257833)) (node (node (lf 1269787) (lf 3539321) (lf 1269787) (lf 1269787)) (lf 1499191) (lf 12544200348022960848916) (lf 16175194287)) (node (node (lf 88521290514584) (lf 138550679928886) (lf 88521290514584) (lf 88521290514584)) (lf 855787295844155546) (lf 121510733455565) (lf 1711436586065690716)) (node (lf 1035927981128999074) (lf 1459212463857246274) (lf 13060754226330580041762) (lf 3244301))) (node (node (node (lf 29139004465171) (lf 3277139) (lf 29139004465171) (lf 29139004465171)) (lf 1450033) (lf 7449862223) (lf 15906660523)) (node (node (lf 981871590655615122) (lf 3539327) (lf 981871590655615122) (lf 981871590655615122)) (lf 855785096552431766) (lf 8120967253) (lf 62129856946257)) (node (node (lf 11476983971) (lf 1884262) (lf 11476983971) (lf 11476983971)) (lf 139100906021037) (lf 9298154428528259072156) (lf 1720444884832075870)) (node (lf 101716168335497) (lf 15503777987) (lf 13134568226422339960868) (lf 3162395))) (node (node (node (lf 810733705035423890) (lf 3195235) (lf 810733705035423890) (lf 810733705035423890)) (lf 3557187619) (lf 1513262256791076940) (lf 68726792429613)) (node (node (lf 14832345243) (lf 100066832859176) (lf 14832345243) (lf 14832345243)) (lf 136901614297269) (lf 122610379350227) (lf 8892402629997261095088)) (node (node (lf 99517413499043) (lf 136354072559706) (lf 99517413499043) (lf 99517413499043)) (lf 11732696719070832476190) (lf 17114603743) (lf 141304358969585)) (node (lf 11745468587) (lf 15637979273) (lf 13208364209916567371846) (lf 3408169))))) (node (node (node (node (node (lf 548883) (lf 3195179) (lf 548883) (lf 548883)) (lf 11745452195) (lf 127557309071496) (lf 131407143526567)) (node (node (lf 30238247673875) (lf 3424613) (lf 30238247673875) (lf 30238247673875)) (lf 3959840787) (lf 15101206733) (lf 16175177901)) (node (node (lf 14832345237) (lf 123156577386536) (lf 14832345237) (lf 14832345237)) (lf 136901614280873) (lf 122610245066955) (lf 1007699)) (node (node (lf 125906229469349) (lf 131956428636256) (lf 125906229469349) (lf 125906229469349)) (lf 140200551866527) (lf 17114587355) (lf 141304224686305))) (node (node (node (lf 1679533) (lf 3178809) (lf 1679533) (lf 1679533)) (lf 12684992683) (lf 5167996997) (lf 66527500738601)) (node (node (lf 3825410069) (lf 3359091) (lf 3825410069) (lf 3825410069)) (lf 11363464596172608782356) (lf 1728707) (lf 62129856897103)) (node (node (lf 10671579287) (lf 138550545711156) (lf 10671579287) (lf 10671579287)) (lf 94905178124557991190806554) (lf 68725987057749) (lf 16712007864)) (node (node (lf 100616656707747) (lf 138555109113976) (lf 100616656707747) (lf 100616656707747)) (lf 13356277955) (lf 1153045214564942032) (lf 3350935))) (node (node (node (lf 5570256915) (lf 3162439) (lf 5570256915) (lf 5570256915)) (lf 7449600047) (lf 14832738501) (lf 136904835899561)) (node (node (lf 10404368998033204142098) (lf 3416479) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 11437233557518980268054) (lf 120960574963860) (lf 140203907735727)) (node (node (lf 2885984291) (lf 123157785346106) (lf 2885984291) (lf 2885984291)) (lf 33539064504349) (lf 123709890928845) (lf 141304224653533)) (node (lf 31338833174565) (lf 125907840311491) (lf 1892579) (lf 3211535))) (node (node (node (lf 10182981046451145187346) (lf 3359067) (lf 10182981046451145187346) (lf 10182981046451145187346)) (lf 97318524526761) (lf 16040730831) (lf 130857723248842)) (node (node (lf 1946378261) (lf 1245208) (lf 1946378261) (lf 1946378261)) (lf 66524279136309) (lf 189124053827608) (lf 13577312605488510992432)) (node (node (lf 1351717) (lf 119860995244116) (lf 1351717) (lf 1351717)) (lf 1135011022429913260) (lf 69825498701903) (lf 141304358887647)) (node (lf 101716705222793) (lf 127007486173379) (lf 128108474179749) (lf 3178785)))) (node (node (node (node (lf 1597587) (lf 3178801) (lf 1597587) (lf 1597587)) (lf 1417261) (lf 1486230763086635074) (lf 1044962122311188646)) (node (node (lf 10268893331) (lf 3408231) (lf 10268893331) (lf 10268893331)) (lf 12148170915) (lf 1728595) (lf 16980484301)) (node (node (lf 4228128799) (lf 136350717116456) (lf 4228128799) (lf 4228128799)) (lf 1116994424628740264) (lf 999920078253867162) (lf 679987)) (node (node (lf 1026919682362613922) (lf 126459138850916) (lf 1026919682362613922) (lf 1026919682362613922)) (lf 1144019321196298414) (lf 17114587343) (lf 1157564759124345056))) (node (node (node (lf 647215) (lf 3522875) (lf 647215) (lf 647215)) (lf 12684992677) (lf 6241787981) (lf 15638257893)) (node (node (lf 101715631349911) (lf 3252619) (lf 101715631349911) (lf 101715631349911)) (lf 101716973625493) (lf 1744981) (lf 69826438291535)) (node (node (lf 14966579351) (lf 116560447045686) (lf 14966579351) (lf 14966579351)) (lf 103916399583387) (lf 68725718556749) (lf 8389615707)) (node (lf 127005875314855) (lf 13624729795) (lf 1153045214430625952) (lf 3547567))) (node (node (node (lf 14161191059) (lf 3195211) (lf 14161191059) (lf 14161191059)) (lf 11745452199) (lf 5436465227) (lf 16175145129)) (node (node (lf 120407060603027) (lf 3539325) (lf 120407060603027) (lf 120407060603027)) (lf 101717107957911) (lf 14967005335) (lf 17114718415)) (node (node (lf 6644097059) (lf 136351925076026) (lf 6644097059) (lf 6644097059)) (lf 68723570810925) (lf 139103322218653) (lf 140754468831420)) (node (lf 57728186064937) (lf 15369674949) (lf 1859747) (lf 3326223))) (node (node (node (lf 99516339626131) (lf 3211615) (lf 99516339626131) (lf 99516339626131)) (lf 97318457409704) (lf 14966972615) (lf 130857051963562)) (node (node (lf 4093878293) (lf 125354526933016) (lf 4093878293) (lf 4093878293)) (lf 31339638497305) (lf 52233044189211) (lf 132507192107217)) (node (node (lf 55528357437477) (lf 131955623329876) (lf 55528357437477) (lf 55528357437477)) (lf 1564735) (lf 12913153249393756454942) (lf 140754603065534)) (node (lf 8560118005452542083208) (lf 15637995717) (lf 1044961022799544484) (lf 3391779)))) (node (node (node (node (lf 11342651529) (lf 3375413) (lf 11342651529) (lf 11342651529)) (lf 3288703013) (lf 14698520779) (lf 62129454243941)) (node (node (lf 100615985488019) (lf 3162479) (lf 100615985488019) (lf 100615985488019)) (lf 12282388627) (lf 6107586627) (lf 132507057823917)) (node (node (lf 6375596059) (lf 102266661453876) (lf 6375596059) (lf 6375596059)) (lf 1531963) (lf 1810525) (lf 1728691)) (node (node (lf 56627600613411) (lf 139653278580836) (lf 56627600613411) (lf 56627600613411)) (lf 1597507) (lf 6510338141) (lf 3187075))) (node (node (node (lf 1695919) (lf 3211583) (lf 1695919) (lf 1695919)) (lf 1433647) (lf 7315628109) (lf 132506789404841)) (node (node (lf 828746454143238280) (lf 3449251) (lf 828746454143238280) (lf 828746454143238280)) (lf 828761849185206420) (lf 6241820741) (lf 16175194343)) (node (node (lf 1297054836638056472) (lf 126456051843126) (lf 1297054836638056472) (lf 1297054836638056472)) (lf 102816351084699) (lf 123709890977997) (lf 8255135803)) (node (lf 127005875364007) (lf 1613893) (lf 6778806307) (lf 3293449))) (node (node (node (lf 7748434236364146507923) (lf 3211601) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 16040452263) (lf 7449731147) (lf 16040960203)) (node (node (lf 120409073901723) (lf 3441023) (lf 120409073901723) (lf 120409073901723)) (lf 855785096552530086) (lf 14094483606) (lf 9372026984762097385646)) (node (node (lf 11476967587) (lf 1785946) (lf 11476967587) (lf 11476967587)) (lf 103916399665325) (lf 8265136760400524181660) (lf 1153060608667254972)) (node (lf 89464347826477860678582280) (lf 179225630400578) (lf 13134568226422340206660) (lf 3277077))) (node (node (node (lf 117108525703317) (lf 3490145) (lf 117108525703317) (lf 117108525703317)) (lf 1466419) (lf 53331750412365) (lf 68727060930637)) (node (node (lf 10805813403) (lf 138548666662936) (lf 10805813403) (lf 10805813403)) (lf 11511308765289750265880) (lf 104576584825608357357895706) (lf 141303419314385)) (node (node (lf 95119098552483) (lf 123159932829786) (lf 95119098552483) (lf 95119098552483)) (lf 69823216672815) (lf 140202833862875) (lf 141304359002361)) (node (lf 1342097980676988962) (lf 15637995657) (lf 61029942616163) (lf 3227943)))) (node (node (node (node (lf 630829) (lf 3522869) (lf 630829) (lf 630829)) (lf 7315234853) (lf 14698504387) (lf 62129454243881)) (node (node (lf 819742003801809042) (lf 3408241) (lf 819742003801809042) (lf 819742003801809042)) (lf 1482805) (lf 14698586323) (lf 139104127590573)) (node (node (lf 10805829787) (lf 125356405981236) (lf 10805829787) (lf 10805829787)) (lf 34638576115739) (lf 68725718605909) (lf 141303956185273)) (node (node (lf 56628540203047) (lf 139653412798566) (lf 56628540203047) (lf 56628540203047)) (lf 5033746499) (lf 123710025212113) (lf 3260675))) (node (node (node (lf 1812111379) (lf 3391811) (lf 1812111379) (lf 1812111379)) (lf 4228243499) (lf 15906480331) (lf 136905372803301)) (node (node (lf 50031738724379) (lf 3187075) (lf 50031738724379) (lf 50031738724379)) (lf 31339772796967) (lf 121510330785941) (lf 140203907735783)) (node (node (lf 123156108132508) (lf 139650191573046) (lf 123156108132508) (lf 123156108132508)) (lf 846779546229620890) (lf 139103053766869) (lf 1711436586065690684)) (node (lf 1035927981531660455) (lf 1459221259950268482) (lf 15504023779) (lf 3260685))) (node (node (node (lf 46732801122323) (lf 3391829) (lf 46732801122323) (lf 46732801122323)) (lf 62125695688745) (lf 100949364644900102929465414) (lf 15906463915)) (node (node (lf 981886983952629915) (lf 92369177608216) (lf 981886983952629915) (lf 981886983952629915)) (lf 855784546461073558) (lf 6510256153) (lf 62129856946225)) (node (node (lf 12013854883) (lf 1966192) (lf 12013854883) (lf 12013854883)) (lf 139100906021021) (lf 9298167940976408625308) (lf 1720444884832075838)) (node (lf 128105521160359) (lf 1695943) (lf 130307766132963) (lf 3195163))) (node (node (node (lf 954848893111279762) (lf 3309923) (lf 954848893111279762) (lf 954848893111279762)) (lf 3557187603) (lf 1513271052884099148) (lf 13429734148748914294828)) (node (node (lf 10805813397) (lf 102265856147496) (lf 10805813397) (lf 10805813397)) (lf 101717107875993) (lf 122610379350219) (lf 9445818464107209818288)) (node (node (lf 125905692565667) (lf 138553095848026) (lf 125905692565667) (lf 125905692565667)) (lf 105015911309487) (lf 15101321375) (lf 141304358969569)) (node (lf 102815948431523) (lf 127557309087940) (lf 13208364209916567371814) (lf 3424553))))) (node (node (node (node (node (lf 548899) (lf 3244331) (lf 548899) (lf 548899)) (lf 12550791339) (lf 1663051) (lf 131407143297191)) (node (node (lf 30238650343447) (lf 3457381) (lf 30238650343447) (lf 30238650343447)) (lf 92484965266054652776169490) (lf 16174948557) (lf 16980484325)) (node (node (lf 14832607389) (lf 125355600674856) (lf 14832607389) (lf 14832607389)) (lf 136901614280857) (lf 122610245001371) (lf 1007667)) (node (node (lf 125906229502117) (lf 136354475212896) (lf 125906229502117) (lf 125906229502117)) (lf 140200551833775) (lf 14967070879) (lf 141303956250849))) (node (node (node (lf 13691617436) (lf 3359035) (lf 13691617436) (lf 13691617436)) (lf 15906218155) (lf 6241755211) (lf 66528037642281)) (node (node (lf 88520954929301) (lf 3391859) (lf 88520954929301) (lf 88520954929301)) (lf 11363446580124630417428) (lf 1728659) (lf 62129856897071)) (node (node (lf 12819095707) (lf 139650057355316) (lf 12819095707) (lf 12819095707)) (lf 105016045559979) (lf 53332555767837) (lf 140754200363192)) (node (node (lf 127004935774371) (lf 139654620758136) (lf 127004935774371) (lf 127004935774371)) (lf 13624713411) (lf 1013431976714698912) (lf 3416479))) (node (node (node (lf 10134659219) (lf 3211591) (lf 10134659219) (lf 10134659219)) (lf 11879702699) (lf 15906480325) (lf 15638241449)) (node (node (lf 102815008792731) (lf 3441021) (lf 102815008792731) (lf 102815008792731)) (lf 11437260579666835849238) (lf 117112082825364) (lf 17114718439)) (node (node (lf 3422855203) (lf 125356808634426) (lf 3422855203) (lf 3422855203)) (lf 68723570860085) (lf 139103322218709) (lf 141304224653501)) (node (lf 31339370061863) (lf 125908377182403) (lf 15504007363) (lf 3244303))) (node (node (node (lf 86321931657363) (lf 3391835) (lf 86321931657363) (lf 86321931657363)) (lf 132503030849709) (lf 13893198023) (lf 130857723248810)) (node (node (lf 4093878299) (lf 116558433779736) (lf 4093878299) (lf 4093878299)) (lf 31339772715033) (lf 1549304248956256280) (lf 13577312605488510795824)) (node (node (lf 29139809902627) (lf 123159530176596) (lf 29139809902627) (lf 29139809902627)) (lf 1135011022429913244) (lf 69825498701855) (lf 141304358887615)) (node (lf 6789194545579406164104) (lf 15503777987) (lf 130307497435301) (lf 3211553)))) (node (node (node (node (lf 1597603) (lf 3211569) (lf 1597603) (lf 1597603)) (lf 3020251173) (lf 113813212455107) (lf 1071984270166769830)) (node (node (lf 100615985504407) (lf 3424615) (lf 100615985504407) (lf 100615985504407)) (lf 12148170899) (lf 6107603027) (lf 16980484269)) (node (node (lf 6375612447) (lf 138549740404776) (lf 6375612447) (lf 6375612447)) (lf 1116994424628740248) (lf 999920078253801626) (lf 1666398938913718322)) (node (node (lf 1026919682631049378) (lf 131956697071716) (lf 1026919682631049378) (lf 1026919682631049378)) (lf 1144019321196298398) (lf 17114587295) (lf 1157564758855909600))) (node (node (node (lf 148439304618014) (lf 3178813) (lf 148439304618014) (lf 148439304618014)) (lf 15906218149) (lf 7315529805) (lf 128108608659625)) (node (node (lf 101715094462601) (lf 3375481) (lf 101715094462601) (lf 101715094462601)) (lf 103915996881045) (lf 51132995625029) (lf 69826438291503)) (node (node (lf 14966841503) (lf 119858981978166) (lf 14966841503) (lf 14966841503)) (lf 105015911276715) (lf 68725718556701) (lf 8389615675)) (node (lf 100617059360931) (lf 15235342531) (lf 1859683) (lf 3383707))) (node (node (node (lf 10403111059) (lf 3342667) (lf 10403111059) (lf 10403111059)) (lf 12819226795) (lf 5436465223) (lf 16712016041)) (node (node (lf 120409073885339) (lf 3359103) (lf 120409073885339) (lf 120409073885339)) (lf 105015777091751) (lf 14966907031) (lf 17114718383)) (node (node (lf 6644129827) (lf 138550948364346) (lf 6644129827) (lf 6644129827)) (lf 68723570810909) (lf 139103053717709) (lf 140754468700348)) (node (lf 89462576903014139050622984) (lf 125908377247941) (lf 1876069) (lf 3178773))) (node (node (node (lf 117108525670547) (lf 3277151) (lf 117108525670547) (lf 117108525670547)) (lf 131953275027628) (lf 16040714439) (lf 1941613)) (node (node (lf 6241361941) (lf 126454038577176) (lf 6241361941) (lf 6241361941)) (lf 66524279119913) (lf 51133398278171) (lf 141303419363561)) (node (node (lf 55528894308389) (lf 136353669906516) (lf 55528894308389) (lf 55528894308389)) (lf 69823216705591) (lf 12913288357932668928030) (lf 140754602934462)) (node (lf 8560118009301034123400) (lf 13356277897) (lf 1062975421309026468) (lf 3227941)))) (node (node (node (node (lf 11275534473) (lf 3391797) (lf 11275534473) (lf 11275534473)) (lf 4094042157) (lf 120410416439491) (lf 66527500755045)) (node (node (lf 10671546515) (lf 3285391) (lf 10671546515) (lf 10671546515)) (lf 12550824099) (lf 6107586579) (lf 139104396091597)) (node (node (lf 4228112407) (lf 1474612) (lf 4228112407) (lf 4228112407)) (lf 34638710399019) (lf 53332555817045) (lf 15168323762)) (node (node (lf 56628003282983) (lf 131956831289446) (lf 56628003282983) (lf 56628003282983)) (lf 4765294659) (lf 53332690051153) (lf 3195139))) (node (node (node (lf 13825851550) (lf 3277119) (lf 13825851550) (lf 13825851550)) (lf 3288719399) (lf 14027432139) (lf 16712016103)) (node (node (lf 828750302635278472) (lf 3473785) (lf 828750302635278472) (lf 828750302635278472)) (lf 846776247694688404) (lf 6241820693) (lf 17114734831)) (node (node (lf 123705863954585) (lf 131953610063926) (lf 123705863954585) (lf 123705863954585)) (lf 855787295844221098) (lf 139103322218715) (lf 2072701)) (node (lf 819750800968704162) (lf 55531042021443) (lf 6913024067) (lf 3178765))) (node (node (node (lf 1220629) (lf 3342673) (lf 1220629) (lf 1220629)) (lf 16040583343) (lf 6375989319) (lf 16040960171)) (node (node (lf 120409073868947) (lf 3473791) (lf 120409073868947) (lf 120409073868947)) (lf 855785096552530070) (lf 14899789974) (lf 1974385)) (node (node (lf 12013838499) (lf 1835104) (lf 12013838499) (lf 12013838499)) (lf 103916399665309) (lf 9298167940976811344028) (lf 2089087)) (node (lf 89464347826477860678565896) (lf 179227241070663) (lf 13134568226422340206628) (lf 3211543))) (node (node (node (lf 117110136316053) (lf 3514795) (lf 117110136316053) (lf 117110136316053)) (lf 3691421747) (lf 62128917192783) (lf 68727060930605)) (node (node (lf 10537361557) (lf 139648178307096) (lf 10537361557) (lf 10537361557)) (lf 101717107974313) (lf 104576584816600607743361050) (lf 141303419314353)) (node (node (lf 99517145063587) (lf 125358956118106) (lf 99517145063587) (lf 99517145063587)) (lf 69823216672799) (lf 123710025195679) (lf 141304359002353)) (node (lf 1342104577880981547) (lf 15638077637) (lf 61029942616103) (lf 3309863)))) (node (node (node (node (lf 147339658756124) (lf 3359031) (lf 147339658756124) (lf 147339658756124)) (lf 7315365933) (lf 981897982156300482) (lf 66527500754985)) (node (node (lf 1253401) (lf 3441009) (lf 1253401) (lf 1253401)) (lf 33538661834789) (lf 14295916739) (lf 9298240007367613317292)) (node (node (lf 10805829783) (lf 126455917625396) (lf 10805829783) (lf 10805829783)) (lf 94905178124558541550665770) (lf 68725718605901) (lf 17181909224)) (node (node (lf 10846928735012546469922) (lf 136355548954736) (lf 10846928735012546469922) (lf 10846928735012546469922)) (lf 6644359235) (lf 141302345490653) (lf 3285391))) (node (node (node (lf 5570207763) (lf 3195205) (lf 5570207763) (lf 5570207763)) (lf 7449468971) (lf 14027432133) (lf 16175145189)) (node (node (lf 50031738740763) (lf 3219847) (lf 50031738740763) (lf 50031738740763)) (lf 34638307680295) (lf 121510330671253) (lf 132507192058063)) (node (node (lf 123156108132504) (lf 1523770) (lf 123156108132504) (lf 123156108132504)) (lf 855786745484361882) (lf 121510733455517) (lf 1711436586065559612)) (node (lf 1035927981531652258) (lf 14295802051) (lf 1876195) (lf 3293453))) (node (node (node (lf 29139004497941) (lf 3424597) (lf 29139004497941) (lf 29139004497941)) (lf 62125695672361) (lf 14027448523) (lf 16040878283)) (node (node (lf 981886983818403986) (lf 98966247473176) (lf 981886983818403986) (lf 981886983818403986)) (lf 1515577) (lf 8120868889) (lf 62129722695761)) (node (node (lf 15235080355) (lf 2031736) (lf 15235080355) (lf 15235080355)) (lf 139100905971885) (lf 1826911) (lf 1720444884831944766)) (node (lf 97318121808009) (lf 15503843527) (lf 128108474425541) (lf 3244315))) (node (node (node (lf 954862087519248530) (lf 3342691) (lf 954862087519248530) (lf 954862087519248530)) (lf 3959873587) (lf 15101206735) (lf 16175177957)) (node (node (lf 12684894365) (lf 1376296) (lf 12684894365) (lf 12684894365)) (lf 136901614297257) (lf 122610379350171) (lf 9445818464106941382832)) (node (node (lf 125906229436579) (lf 139652607492186) (lf 125906229436579) (lf 125906229436579)) (lf 105015911309471) (lf 140202833862863) (lf 141304358904033)) (node (lf 11611234467) (lf 114362498449544) (lf 13208337187768711561254) (lf 3457321))))) (node (node (node (node (node (lf 141841429446674) (lf 3260715) (lf 141841429446674) (lf 141841429446674)) (lf 12550758563) (lf 50032947060803) (lf 1071984270166999238)) (node (node (lf 1252017190694215698) (lf 3539301) (lf 1252017190694215698) (lf 1252017190694215698)) (lf 12282405043) (lf 16175079633) (lf 15906676941)) (node (node (lf 8117414157133615939732) (lf 126455112319016) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 136901614182553) (lf 120410684874907) (lf 811091)) (node (node (lf 810742502202319010) (lf 138553498501216) (lf 810742502202319010) (lf 810742502202319010)) (lf 140200551833759) (lf 140202699612367) (lf 1157564759124410608))) (node (node (node (lf 385055) (lf 3391803) (lf 385055) (lf 385055)) (lf 11879686309) (lf 7315497035) (lf 132506789404901)) (node (node (lf 84122774184073) (lf 3424627) (lf 84122774184073) (lf 84122774184073)) (lf 11363464594523139899412) (lf 14698569923) (lf 69826572574799)) (node (node (lf 14966579355) (lf 102266795671606) (lf 14966579355) (lf 14966579355)) (lf 105016045559963) (lf 68725987057741) (lf 140754200363192)) (node (node (lf 100617059377319) (lf 139654889193596) (lf 100617059377319) (lf 100617059377319)) (lf 14161584323) (lf 1153045214564941984) (lf 3449251))) (node (node (node (lf 10403094675) (lf 3227975) (lf 10403094675) (lf 10403094675)) (lf 11879702695) (lf 15906611405) (lf 16712081641)) (node (node (lf 120407194837147) (lf 3473789) (lf 120407194837147) (lf 120407194837147)) (lf 11437260579116744491030) (lf 990909030104334484) (lf 16040911055)) (node (node (lf 6644080675) (lf 126456320278586) (lf 6644080675) (lf 6644080675)) (lf 68723570860077) (lf 123709890928797) (lf 141304224522429)) (node (lf 31339370061861) (lf 14295867589) (lf 15504007331) (lf 3260687))) (node (node (node (lf 99516071190675) (lf 3440987) (lf 99516071190675) (lf 99516071190675)) (lf 132503030849705) (lf 14966972619) (lf 130857723052202)) (node (node (lf 6241361947) (lf 119856968712216) (lf 6241361947) (lf 6241361947)) (lf 66524279136297) (lf 1794139) (lf 13577312605488242360368)) (node (node (lf 55528894275619) (lf 125358553464916) (lf 55528894275619) (lf 55528894275619)) (lf 1135011022429847708) (lf 69825364451407) (lf 141304358756543)) (node (lf 8560118009301034123428) (lf 15503843527) (lf 1062977070778040516) (lf 3277089)))) (node (node (node (node (lf 13020446866) (lf 3309873) (lf 13020446866) (lf 13020446866)) (lf 4094009387) (lf 13893214411) (lf 1071983720075411622)) (node (node (lf 10671562903) (lf 3457383) (lf 10671562903) (lf 10671562903)) (lf 12550856883) (lf 5704933443) (lf 139104396091621)) (node (node (lf 2080595991) (lf 139649252048936) (lf 2080595991) (lf 2080595991)) (lf 1116994424628641944) (lf 990912328639266970) (lf 1859795)) (node (node (lf 1026919682631073957) (lf 136354743648356) (lf 1026919682631073957) (lf 1026919682631073957)) (lf 1144019321196232862) (lf 9371954918371161129118) (lf 1157563659344281824))) (node (node (node (lf 1433759) (lf 3277117) (lf 1433759) (lf 1433759)) (lf 15906349229) (lf 6241755205) (lf 136905372803303)) (node (node (lf 101715094446217) (lf 3408249) (lf 101715094446217) (lf 101715094446217)) (lf 846777897163571364) (lf 51132995624981) (lf 13503521126143398363182)) (node (node (lf 8191210140627843104918) (lf 123157516910646) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 105015911276699) (lf 105180088500219139439820828) (lf 8523833435)) (node (lf 127005338427555) (lf 14161633475) (lf 6913040483) (lf 3178761))) (node (node (node (lf 12013723795) (lf 3457359) (lf 12013723795) (lf 12013723795)) (lf 16040452267) (lf 6376005711) (lf 9150666052579048063144)) (node (node (lf 102815008776339) (lf 3383707) (lf 102815008776339) (lf 102815008776339)) (lf 105015642841239) (lf 14899888326) (lf 140203773452495)) (node (node (lf 87650737709102135901454371) (lf 139650460008506) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (lf 11658617006051033448476) (lf 139103053717661) (lf 1153060608667254972)) (node (lf 89464347826477860678582308) (lf 1026937276964839618) (lf 59930430972003) (lf 3195157))) (node (node (node (lf 117110136283283) (lf 3318163) (lf 117110136283283) (lf 117110136283283)) (lf 131953275027624) (lf 16040845519) (lf 68727060930661)) (node (node (lf 6241624093) (lf 131951596797976) (lf 6241624093) (lf 6241624093)) (lf 66524279119897) (lf 104576584825608357357961290) (lf 141303419347177)) (node (node (lf 55528894341157) (lf 138552693194836) (lf 55528894341157) (lf 55528894341157)) (lf 69823216705583) (lf 15101321435) (lf 1153061708313116862)) (node (lf 8560118009301034107016) (lf 15638077639) (lf 1062977070777794724) (lf 3309861)))) (node (node (node (node (lf 368669) (lf 3424565) (lf 368669) (lf 368669)) (lf 7315267629) (lf 13893198019) (lf 57731273498665)) (node (node (lf 12282159251) (lf 3342703) (lf 12282159251) (lf 12282159251)) (lf 12550824083) (lf 12470404363979179180050) (lf 139104396091565)) (node (node (lf 6375596055) (lf 116560312827956) (lf 6375596055) (lf 6375596055)) (lf 34638710399003) (lf 68725987057755) (lf 2039929)) (node (node (lf 56628540153895) (lf 136354877866086) (lf 56628540153895) (lf 56628540153895)) (lf 5033730115) (lf 6510338129) (lf 3219847))) (node (node (node (lf 1204243) (lf 3350935) (lf 1204243) (lf 1204243)) (lf 4228259887) (lf 13758980293) (lf 136904835915945)) (node (node (lf 828750302635262088) (lf 3506553) (lf 828750302635262088) (lf 828750302635262088)) (lf 846777897163456660) (lf 5704818709) (lf 16175194319)) (node (node (lf 123705863938201) (lf 136351656640566) (lf 123705863938201) (lf 123705863938201)) (lf 855787295844221082) (lf 123709890977949) (lf 68727732019261)) (node (lf 1035923583082487970) (lf 55531042086981) (lf 6913024035) (lf 3195149))) (node (node (node (lf 29138736029715) (lf 3227987) (lf 29138736029715) (lf 29138736029715)) (lf 8781505959783715651750) (lf 7449731143) (lf 15906660555)) (node (node (lf 837756402579759250) (lf 3506559) (lf 837756402579759250) (lf 837756402579759250)) (lf 828762948696850582) (lf 122059885166742) (lf 62129856946281)) (node (node (lf 15235063971) (lf 1867876) (lf 15235063971) (lf 15235063971)) (lf 139100906021045) (lf 9298167940976811278492) (lf 69826438225983)) (node (lf 128104447402149) (lf 1630403) (lf 13134550210374361710628) (lf 3227927))) (node (node (node (lf 117110136348821) (lf 3162467) (lf 117110136348821) (lf 117110136348821)) (lf 3959857203) (lf 62128917192781) (lf 68726792429645)) (node (node (lf 12684861595) (lf 98967321215016) (lf 12684861595) (lf 12684861595)) (lf 101717107974297) (lf 104576584825607806998102042) (lf 9445818464107210014896)) (node (node (lf 125905424130211) (lf 126458467762266) (lf 125905424130211) (lf 125905424130211)) (lf 11732412989545260630046) (lf 15101321423) (lf 141304359002337)) (node (lf 102816082665643) (lf 14027366537) (lf 61029808365607) (lf 3326247)))) (node (node (node (node (lf 1417373) (lf 3408183) (lf 1417373) (lf 1417373)) (lf 11879686315) (lf 1679437) (lf 66528037642341)) (node (node (lf 2214797333) (lf 3457393) (lf 2214797333) (lf 2214797333)) (lf 29140480991253) (lf 14295916691) (lf 1957999)) (node (node (lf 12819112095) (lf 131953475846196) (lf 12819112095) (lf 12819112095)) (lf 94905178124558541550665754) (lf 68725718605853) (lf 140754200363192)) (node (node (lf 10847144912193109418018) (lf 138554572243056) (lf 10847144912193109418018) (lf 10847144912193109418018)) (lf 6644392003) (lf 141302345490641) (lf 3293443))) (node (node (node (lf 1812127763) (lf 3227973) (lf 1812127763) (lf 1812127763)) (lf 4228243495) (lf 14832771277) (lf 132506789388457)) (node (node (lf 50031738707987) (lf 3375485) (lf 50031738707987) (lf 50031738707987)) (lf 11437260579666835947558) (lf 120960574963908) (lf 132507192058031)) (node (node (lf 123156108116120) (lf 116560715481146) (lf 123156108116120) (lf 123156108116120)) (lf 1548349) (lf 139103053766861) (lf 14020088513050138345532)) (node (lf 1384489) (lf 15369543875) (lf 15369789635) (lf 3326221))) (node (node (node (lf 46732801155093) (lf 3178841) (lf 46732801155093) (lf 46732801155093)) (lf 1369121227842879528) (lf 14027448519) (lf 16040878251)) (node (node (lf 1286173) (lf 100065759117336) (lf 1286173) (lf 1286173)) (lf 31339772813353) (lf 8120967193) (lf 62129722499121)) (node (node (lf 12013887651) (lf 2064508) (lf 12013887651) (lf 12013887651)) (lf 139100905971869) (lf 69825498701915) (lf 1720444884026638398)) (node (lf 101716168319113) (lf 1892551) (lf 130307766132933) (lf 3277083))) (node (node (node (lf 954862087519273109) (lf 3375461) (lf 954862087519273109) (lf 954862087519273109)) (lf 3691405331) (lf 16174948559) (lf 16980517101)) (node (node (lf 14832378013) (lf 116559507521576) (lf 14832378013) (lf 14832378013)) (lf 136901614297241) (lf 121510733439179) (lf 9445818463007429755056)) (node (node (lf 99517413531813) (lf 125359358771296) (lf 99517413531813) (lf 99517413531813)) (lf 140200551866551) (lf 140202833862815) (lf 141304224751857)) (node (lf 12550774955) (lf 127556637982856) (lf 13208364209916567142438) (lf 3522857))))))
set_option maxRecDepth 524288 in
private def p2441140 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x18f45674b898932133a5c3c5bb030618b42f547c58f8a00b25c2c68f16652e0e5a682c090e721d44394b818932273a5bfc71308362794199851096fb19bc2e947018e0217f25bdc72d068a1cf23c9c9b50cde1e4a5bcca3d117d2266467889896ef1b4c3314b7585120cda5b9caf10e792dc639c8af10eb12dbe3c9871896db191c3c54b6b81220bfc05a4a2f8b9628ba5b4c66d0e952d9e1b5876a93e301544f84b658e9619b42ec4b6380de0ad25b0c09114352d7e1858075061d2d760b68a388cbf197c19e4b5b83821b8a5acc66d0ba52d5e1e98a4f949e00b25aac3df0c6a10025a9c05f05492d460cb85fa8f4b1e944524b4f857e2d364698821916620825a5c8d3111b22cc4464b498c6a1c7225bc81310fe0a9425b85d6968f170c3314b45812202d25a1c5bb0e292d0619f82a0967f055c38a4b3d8952035a59dca1d0ba92ce60d8860e966f06c43054b358a6a1d32599c7750e952cc63ba8748938b27144414b2f8cda1d42596c9d90581282e19f82ae8f2b22f43ca47978f2e0ed450549e993d200b2595c2750581271e02e82a2916318e430347b58f6a00723c9c9c711611e463c987909653017c1514a9589422a521b2c3a5086e0f3a1b1c365003e0d8a593c49b0a1523363a6874b0a9e2aba3d6c7290e7a22fc3d688cd13a12c96027809a964706bc3054b21894212642ac4b1f944a1072585c3e716152c7600683e50c0e182c35f81b49637110c1e74b198b7617aa4fec54113f92c5e1ee8606903701cc2a384c88f57206c3d58718962b06840f54b1383460b5a588c71305a92c3e2bb8b0d87b61352585c6bd0c0d2c260c8860e960f0f2c2644b0584560092581c0b3098a0fb42694b01802602ca57fc74d15fb1d2c57dc54113a92be6182872095ef0b743904af595e21ce2579c2dd0e452bc653388be95df179c3a184be95db28f443f4aeb805a0ddc41ac7c7112a20d2574c5bd0e292b9e0c1863f0f9716f433e85e888a3113c22847ab8f5622e23d1c02d0f461f2a572c345063d2b8e3888664956712845594ae184ea0a9256fc2f90e452b761ab875095b71a4401247ff8f561ffa56cc6ab0eb11fee45987fa95af04b4128838e95ab0bf4569c64d0e452b46566873c959f0f2c2f34aaf8d2a2aba566c9c5102d2b2e3508ac98b5e17e2563c5af0bf92b162d786a10c2617ea561c28f06fe0cda560c58b0d9e1da255fc3df0c0d112e225840a957b094401a4abb8c5e1c7255cc3d10bf12ade17c872088a311443ac4ab5905a0d4240ac8c310292ace2b784d095630f7c269488191862202557c697004929ae4dc86a114d52ab6323871c95570f7c26a4aa9878e12fa3d3c7a711612a9e2fa87188fb322ec3ec4aa58c9a29ba551c75d08b21d6a3e1c02d01861f0c3edc8bd0fb52a86337861314712a7e20d850e953b0d5c19b4a9b916a223c2fd4a99879a00923fec28705f20b523d4c7a90ff92a5e3868813119e228a54ac581152710642884a918ade142a547c3c1097d2a3634d802495171eb4466875895130f9426b4a878e7a2a1645788c191862302541c7790e392a0640e88128f4b1e944454a7f8abe1d7253ec55d09a129ee24c857909a129e62c284d694eb126c53a4a778836144253ac5310a1529ce3d5881a94e322bc46188150549216e461885a94df0c0c3914a6d910a2062535c75b14d322b4533c8cf1199299651e88ac94c722c4459889c94c3160c26b4a5f8f3a030a52ec5170e791fce45587f294b70c74412c7ad104929661ef8a1a94af18f41e5840294ab18a438e4a538d0a1d2a528c3df0c15293e3e288479156211a526c02d0f861e5c40181f2943712642694807943620523cec7df0f3a201c0f94a4b850e0be416b4a498c5e291e3c2871c948b0f7c31a860b0e1e134a521c7df112a201a520c277068a0a8251fc27505be065c15285fd102628f646788889477110c0124a398b5e175251bc1050aae10e42238668944b10e45124a3589321342519c5eb0bd211143498024946311b45154a2f840e19aa516c1a50c6e182a515c255006928a63bc8768944f10ec2874a2588761d22511c7130652142a510c5c10e29287e36087750ed128764408a1b918622ba447c8a1111d28661c1858d0ee1285e0828336942b0cdc096850a9427035428548858f522212508c197057d283e2c48587006928362e1871494171e540034a098c9a1c72503c5ed0bce190c0c34a058c221c724eec00702de2772501c50f140312a44ffc4a7001d27f629f802493f70d6c4ea49f986b60d6401249f7852a27d614b800e93e71994335822f087600924f8c3b3098927be1eb84d293db104c01249eb8d9a1b2c01a49e98f86279e00e87b78f2e1eda3c8c791000d27962e4841b0cd1278e2e489e18b96003a4efc00713bb00743c888bb0f69276e15f89d9915a2076467881c93af1f0445d885093ab1a34345802493a710642c38508936f1c444db49d186da1d6a4e7c3df099d273620a83b0833706640cd89cb800e00b43ca88bd0f8527263e1802c938f1ce44e2c7a71189270e1d483a50cc5270625189bf894a003a4dec1a50c1526ee04884d29373186438c49b78356182a4dac61f0e3126ce03784c4936301d426249af92d218644b549ad92520b8c48a49ab9356263c4cb8613133926ae4d5898b0c3226324d5c6150c3e26524d4c0f50049) (ReplayFast.packedGroup 6 0x1c7265bc495092602f44e54cb58d3616f43a5822b044617b43328669078a11a458f4cb389322ef425f80550bbe0a8c19f87529963327c3ac4a258b7a1a1433187490e962894657c1050aa532b6627836d05be32ae0cb8ca9969a31d2653c63b0bd132961b68a109947030c03187d10fb932861b682c0993f256464ec6a112b5326e2dd86290c0d32661b8836f13d1325e38882d4991709f46454c958e420bfc4714c9385fe1c82648c7310e6625f2647c7d70f8932366278c8b909e2342644c1330f421f9a643c5af109d32163f28132990716c42d989ca9903212c2054c7f91fa0bb448a4c7d98fa0b9c176891098fb23dc17188f898f7314c63cc7310e5e250263bc73118a531d613e82be98e707e43334c71930a145c4bc4c6f8b1631b62c6803498d71184235840098d3081c4f94c6788ee11d44f44c6598ca23e417888de98cb0ba417388da98c7093c129816098c306bc3074c5f840e30543324c5d982a198a62dc03308ce3166335886f0411315e4708c4f11bd314e629893c98ab0db44944c53989e24a2628c12701ad313e1b6875c989b172c625c28b0e29312637686ef0cc5311e3968729129d311624e85c90e29310e1de83fc988317143034c3f8c4218944c74c3d85620adc14581889877242c4a58921114e263a58ec97f09be23aa581c00d02be2b2e20e866a94db230c2ab84be919f0f1400748c3898a040c25f48bd851a127c38a48958a72225245dc09705a922ce395872d128122ae1d283c1114921f6004828d10f922a63968b7b0e7219bc48d48a7868a1cb433788a1159a1cea452c66310de1a72431c5bd10c619942f6886582a62192451c6250e3122860b68a40912b13ec29e886f004921f6037887b85660ac4115818890f318d439148778e4612640488b11160521d620d83b090df198c112866a90cb08840c34863938616f41e6841d0cc505ae0b58a3890c3185c53648598b8a2c7241bc6131595007641b801c800f20dc00347f7906e1fda016c86f00591e7e437879e90af21bc43047b390de1eca3ddc8950f751e8644a87a08f3722543cd47c791561f1a3ccc8ab0f311fb645587ec8faf22ac3eb47d191561f423d8c8ab0f6116e645e85b8909722f44254803917a200a3e7c8bd0f9d1fa645d87e8900322ec400470d91661c32427c8c311490e8646183a0829f230c0a7483b91862192413c8c3104d204646788108f7f233c3df4839919e218a415c839105503c643a80f088b7228422d470d914e1c32408c8a30e191fae454870c8b7321e42dc47e990ee16e23f0c87d0b711f2643d85b8892f216424b47c790ae125a22dc84f08b50e8641d83a0850b2044142414f8fd6053a3dfc7e9029d03c63f080f0805b1f2401647bb8f8e00b200ec7bf00391ee63dc801c8f431eec00e40078f42001a3cfc79f000d1e6e3cd80068f331e640034b798c262de21bcc6a106f12bb62d78aec979b16bc5e64bdf85222f7a54ec28915392d7630b8b5c9647171c59149d18e622742516c5c7145930e6394875a986f19043914c35820a156c619c02306d130c620c8508985f16042844c2d87ce183a615c4190cc530a620c85c30d8e198a613c3db184b12842674c23802602da610c65b0a1d205e4598816983f0f7c1fd4c1d879217ba60dc6110e4530662dd8abe982f049c19b4c158d021a0c0124c1393aa1d2a608c1ff06691f063e0802c981f15e43b64c0d8a52302e1a6873c9813090c12082be980f15943ae405d80ba0d341514c0581da0a8a3dec01d10de1ef2601c51712c52fb65f686e09803190c3914bff8e521cea3cac795000d1ede12f801d0f6e2032571cae3066920fe455883e907b22f441e4bfd8e56145c39c49d78c721c8a41ac1990b6e17ea1bcc6a30d4a00b441a837888f711ec4eb802c97f7081c19a4bf985120cd25fbc4a109a12fd61df85e697370a5c5cd4bf387ae133a5f8c5830ee122662508714911322644444bef8dc62fb639d8beb9182226a5f4c3c90bcd27ce19e833501ee27ca56dc69315b5210e45d884297cf17542ec85b107712f960d582d297c709f41b6831e97c327444944bdf83620b6a5eec509045e2f6e07b8a2500492f661ee860a871b04a40968a3487170e34017838a966f171c59b4bd7900e0a825eac54f0a9a00925e9c5490a9600920f0c1e103be100a5e8c02100460d82588c2ff01222c4405a83f317a21c82588c0fb0276048408f8b1109a12f4626984d50e260b5416b876715ad2f3e096838e979b185438c8a650bf92f2e15982af020201ea452c8a50e192f260bb85e8978f04a42684bc58ef22ab255dc77915752f0e36183810ed51bf613386c30df92f06250850a977f09dc13a8926977b12642614bbb870e16343b64a6d82da29b45ae47a58e1a1e942fc47c191761f02536ca6d05412bb62fc8aed0ba52ee60808aae976f1e3c3b448939176224a5dac27705412ece3b9876897631ca439c4baf8c26174a5d6c2ab0bd513fe27f871490bb22cc42e48839166220a5d5c6610a212db63908b6d0e452de6394866f15962de439c4ba990420b025d3c5c3157d2e96330833c9747014406b4ba1850e1c525cfc28f0e292e7634f86649737013419b4b9982da0a925cbca690eb12e563098acb16961d72542ca850e312e4e1b582d297230a245744b8f91aa1b9c44fc8a1113d2e3614487149717)) (q (ReplayFast.packedGroup 6 0x1eec25087df099e35241ef82dd120e1c94350864712111e7646284e7068a1e7416f8d4b19bb350c494479d847a205c3ce4aff80c20a9a3cecbb5197a35240b2879c8fb7158c2b2855d19ba148c5bd88c5102e139c1a284d909b6128447889c90fb6352416f8afe9a9309dc68c82a300b6030a694c313021e311c6a4895506da353c69488f89a9f353c1758d4c9a9f148c5bd88c5102e09dc1a282a300be353664a8c549a97325446f4d499a9233744814d4986de0db41b884e70e3e24bc4c282ed1a8e1c6426e861d094223a469389809a8f0bb413b8345115e230440a882716f61cec67b8bb51a320a8c219816500b61ed43ec8801018635160f983209a871284668410f821e24526a0c91f0d42247269fc4db11b934f63a6874b0d3627f269dc4d9123134e63188abe8f2f34dc40885d705021e5a69bc5b30b621e5269ac5b3033d043e087895490e31e8c438856a821f043c4af4d3389b623ca698c48f09221e5267fc5bd0bd132a60cb8ca90eb529f60ac82088a4b207c46882c10eba020453e410f99fe1494087873112c134be030805b0f6a1ee43c887b1032600440e8410f821e2582696c81110fe1752695c2910526003a693c0911561348e2508cfd09ae34862c0803499fb0f9c01a4239847209040e7410f821e1c7a647c2c11812323c0434aff99a224da38fc4d912b9043e47e810f0def0b7c1758d22821f2bfc087855d1a4e0c4c34f874b0e9215041b0822904461bdc34f895b0d4225642e186648def191c37b410f91fa043c38f89d50a8233f4342895699fb1d3419f88fd0cda09dc4308cde8e3f0c4c3a5833f176a204c5338d2918a5043e087816d0e3e1574693816d02c61a7c189874b0e9215041b0822912ae1f5c67e85e912b616ec350895899fb18ec37b471f8626314c3eb871f05fe327626d88e28faf255c5b4863b1939043e3eb8371021d1f5e67e855d0ac61f5a67ec16d12ae1a140b6895702c609dc690892919d232b42f485bb12b12bfe57f8d2b19fa234a57fcaff1a572f84694c4db19292bfe47e8aff0ac615942ae87d791a6205c68c88d1104e05a40b2827709ce1f5c1b789c909422f7457d874b067e345415147d78fae349e57d8d2589422f723ebc8d3102e34644688827104209dc273874b067e0a8c18f805b00be030c3ee87d7010e0b04691cc951251043e0b689570d0a234441388d3104209dc3a58d21067e24a418f810f0581072637081c90dc9348646988170e960cfc151805f19292bfe47e875911a6205c13b8aff067e2ed4151816d00be33aa68fc6e30dc2096c6334d1d801e275468dc5cb03fa199268cc277068601841514d178546038c18f4d158fb6200c0f983210076030a689c5bd0d1217b2688c5bb0c4e17a2666c7190c22188c30e84df1322266466688f29a1f1c6430e8b811331343633884770dc1342e09985989a130bb44ae47ab82da188c3d58bb48bb305b42ec4d0791a6341640b8d038546340602a84c299ff14944af8cf912a11f0e11e87c297bb1d343a48bdd0a1533f640b8bb5067e2bfa651c03b194533e6189853b0e9a33e43a44cfb893614ec2614cf9845e2ef408083608a4b149448a4b658d66181a292c52512a9281619f8a528a4b14944b048f589b623d2292cb6511fa33d450245218a4a14844f34cf785da32f613b8cbc99eb13644a84cf3854a333e38384b10bad1d3e3318ccf0e9d33c638c86110c461874312896712d225ac2dd83df157e1a3c35f860b0bce17a41df8151001e06d42528a2585261c52502c95f192228146708a2499df1a844e84a25944a257263dc4d309a20f941f0858f005e06da512c31312a2136c64a8c7a940b235c43988d11076234c13b8313140a25b44bc848d0a2a157c38684db09e213bc2d680bb017e02f4202844b131e2894342874b0e9219a40828223049e154c104844302a617b2225c39f0b661e5400387e5109a04cc2cc8421089528166708a0499db123c2488790940b28144a884db19d71c7464a8ce996d232b44944b6992ae18a44ac4a0595ee05b44698817176a0cfc6738a0516d1339e2d78cde96d3234c4418b690ba9337626c890a96cb25545b28914998712543cc4b6592c2330c64888fd19ba255c670816d05da09dc3118719115e205415088ad14ce12643ae831716ca339c4bd4ccf880a333a673c815054a015441d84c313e2144c38384f096cb05b4176881505420cfc311849916c933963a5874d0a9e27525b2c815054a015444084c507662d92671c16d0b5e27c266ec95719c23374308871d12b933862af895299bb324466e895d19bf2d244ac4cdd92ba16bc2f8816d04ee126438e872105ba27c446886471961336e2e18cc499b305b44f84ccf8a2613ca4f8c881102a175c4f882a49987330c6674cd78932334604884d09987330c668855f196a25ea66ac493109d334e0ca81931395330e6618cd1996a269a667ccb5130d2e5e5cb8718998732e46488cb5124624344d182ed1986266430e8719115a299c3ac86a1133e331e2de867d1715330e64885bb0c56331c46987a70e3218944cf8b8114b22c2c6614ccd879629641ef84c5014e0ffa665cc7f0e3133262dd8cc4998f16ec3ac869f157d33165c08a59157e11bc661c12b0b1d33062f585e7045a061a65fc09105a932f61a08169054132d63428cb519772f543a44cb98c82) (ReplayFast.packedGroup 6 0x27e00c8313021e311c04f89cb12a5027e04f8a7311962dec28b8952813f1f8c1b7837104ee0d1465e82a312a6145c2af8b7b119221cc6758d01013e166463385b899d7228467547e386da1f8c13b834512a6145c5bd88c5102e1e9c15188a100aa35444c78d578796355624c84c49aa703fc05b4d518e32137c30e84990b9e353e47589311a4e262a3f1c277068a1f8c4e589630a462dec45f882514ce0c743ad875d154608f42b2879c9397145c2af8b7b15e21d723f1c9cb0fc6254260cc9690d4225aa3f1c36f06e209dc1a2852316f6231445f88c9102e20e45338873176a346465e82a31142059402f8c190abe12343ac84ef0e1a114c1cf87e30816007442647e38842166409987c10fc534a617f8c369833017c2918b7b117e20946948cea93970d144e5896312da145c2af87ab16f6259c46288bf0f4e299c38c87590c22187434f8c1912d1272e1b7837104ee0d142918b7b09b2231445f8979102e20e4533855f091a2ed4151875909de1c340b2805b08a60e7c4e540198032258252fc2a300aa2dec28984c290d316bc30b85d68fb704443e347c380760c84392c23b03e5006600c89548a5f09dc1a28b7b0e7610cc3ed820d01ce03b418f82a3102e20a2106c52f0f4221a200cc72509ce043c1898c470032297c10682dd18fe164e390890a829731f4177814b11b5083613b83451a2e164c3ae88d311a2205c4608827176a0a8c5bd831f063a08340a1803b0a4e1ef43d088090fbe353c06145939a2e09dc1a285650ac6164c46288bf102e209453382a3063e0c743ad803b0f85297e1898c4714be0b74176872112b9297e4a8849b09ce09dc1a28d1714be341e13b834516f6144c2c98d070eb9345e13b83451a2d297e46288bf102e20945338bb5197a0a8c18f831d0eb61d740b2803b047a159452f4d4f804e07ca2c9c59316f5345e60688c5117e205c4128d169a033034566805c912b158c2b28277068a225446288bf102e209453382a3063e0c743ad80570f8522562b1856504ee0d145bd873b0a4e1f6c4f387bd1392224444a875b11a6234440b88270f8e0c7a44ac277068a08f4354831d0cf620a440b88a08fb709dc3ed4019803223f23f2c143041a07ca00cc7250626043c623801905ba1c840878313188e1c9400c82eb05da0b741b6836b12da24dc478814b0fca22fc5338759112a34026a6c5bd0bd9340624d85f3126d1f263dd87c90fa6000403148958d3e335c04882d50e2222523f2c96d06da24dc478849b06d62dec28985f28f67340415345f782d20a9a2f9c09105aa286c1488293097e0e8c007414b8aba335a00cc01906de0dc42738277068a052c40b8bb5197a0a8c0b280551a9a017404f89510936130c2898b7b117e23244128a6710e634a42cc84510f91052e2738829118a234c0a58b7b1032204c2c987a90eb2139c10b86a70b732ab44ad447b82ca07ca10bc36f06e21eec4e487df16f6149c1a2873b181a0dc413b89e702d2084433c82170642030c0218001000620442dc85f30bee073a239c92b1a8623920a5c8c50f6500661a282770296231440b82a300aa2ed40b288a1197a232443988bf14ce20943d3836f06e2139c3f2871908e6189400c852901d2038c1908d4f0b32114423d4d4f8ac62932642c3cb0bdd1f964b6898f0936173e1e584c488e70d144628817176a059413b82a3197a232443988bf14ce20941b7837108e6149c2e7447389be0dbc1b8847313ce1f944e481330ac611442cc447389be0dbc1b88277068a34a43e484730b3234546424d2986de0dc413b83450ac61f2668a89c8829709dc1a28b7b181a144c293814b102e1e9c5da8cbd054622840b287bd0f4201543e98a9709be018c001803d0f921c3254bc96d0fef126c26147c98e3218743e445cf8f8e173a0a5c14b11a60d145bd8c0d06de0dc418985270a261cec26f859312da1d6425084970d3e263c61d8679133a279c4e48ad9132e1f862e18d388f6720a45bd8527181a0dbc1b88277068a2ed465e87c702ca173e3de8d4f0641125e1e584be839b0f1425f414b91a620a45bd8527068a1cec606836f06e2139c13b84970b261d640a583210422279c3de89c91012224435381f30cf6053454b88a082971d641b7836d06e209dc1a287c71032204c3d488110b9e05a433c82170296030c00080031a522b643e487e10f661fdc0cf81cc9a5300b43e287c90f6217dc0e6414b8fba1f7c3d887f30f762b640e6814b033d173e4f387bd0f421fc440689c911221f7c56c86a70186098433d800102da173c0cf81ce8f8f09dc65e82a30f4200ec3ef80c2892f234c4148b7b0a4e0d1439d8c0d06de09dc2c987c7064208443de87a1101207cc0008005092d1f1e1b7836d06e2010c06187dd0fbe1ec43f987c70f761e840028ad902d232f410b819f10321ea40e6c01103991c964b0810f0626311c694872512a9353e40481f29a9709dc46288bf102e1c34412831f063a05340f9801702d2030c6a4c05b054d296e13b83450f3a2a8c46988d1102e23044138d19197a2dec18f852b1a921f643da479d84ee0d143dd87c10fbe1e745bd873b0a5614b43da87db997a084452d88128f3b09dc46288bf102e20946a4831e8d7f1afc01a472589ce09dc1a2852316f6231445f8817104a299c18f831d0eb61d7411e855d0aca158c3ed84db0f3a))) (q (q (ReplayFast.packedGroup 6 0x27c421088d310421cc413b831312a6238c2af887718aa24a416f82c1195a020452c8958999b1a7c2e1860890ef0bfc43b4cc98d423332210c14b13e21cc4189895311c6157c3ae8c5306d60bfc21049f18032052c3bf809d19c2256c00a89f10d42332468f49f191a20bac398827719b6184431a864113e2256266dc95b11aa227c469888d11062344175873104ee33c4681866d19b6256468e89f192ae05b42d7884f091627c268ec3cb0bce0ffc2d68ab89a071b84238840307660f2c6ad4cc98efe33244ad4cf192b6186c310895912ae0f2c2dd84030bce0ffc220845f091133866708cf118a933863988ce10eb933c63bf873112a6256c2af875919931a7c350895910f20b262e1871b0c120b240d88b2f8e2a31144e3c49f001d07064af89c70936052c398827700321dfc29d8cc90eb6234c46a8883102e208444f895b19e2347447184c3097e0154681892905be0afc15282a303820cfc59786e29a070ecc17f87231a06357c153833f0ea219b42ef8d5b8bb2255a68ec27705d614ec24d84c300aa0a94151816d067e31ec4ab4cc98a7600640a5877f09361cc413b869f1ac6332468e88d3102e238c49482df098601540398d5a9a3b126c29d875d0aba142459384c3097e10dc1d288e700e601a468e89a89993256c66486a11acb0bfc6664c5198a2143a6b1c01902961dfc04e895b19921a8468fc309199b21e44ac4cc99992256a4e3c14b0032333446988d5102e227c4e3895f05d60b741b8836b093609dc3bf853b18aa238c4ad8cf10986015441185f71abe0a9c19f83430ea219b468f4d5f85ba05b46a7cc3712ad17de13b83410bed271e00c814b199a235444f88d3102e257c1b8849b04ee1dfc29d8c5512b6271c47182ff098612fc39180551a070a8c152833f02da1d442ef8956938f126c29d8cf1197a09dc04e89c71992347c3368751067e340a678c621092e255a664c53b09363322666c36b0e620c4c6788ccd0aba1d5c682c73111c6335c5f04ccd999a257c3ac877f18a6256c17f88238d42208c4ac4cf18e620c4c04e8ccd0aba357c4af4ce3977a239c5934ccd999a14ec4af4ccd8eb2126c4af8c530efe256c664c6a112b2170c38a82930522003c20d850f11ce2ef2496c92d0a11052e00c814b0e6a1e22601c67d0bcd2bbe02a8d568297052c4aa471f90ca17a20a5c14b15de300c38f896c9807300c26c896e9807234c3d38cc9180528962548a2499930bb426c8cf095df2bbc4ae45198a32338a5ccc05517312bbe666814b11a61e9c577890d05da1c6430886230c3a2644664899895df23f40a588d30f4e137c00c82ed0e321844311861d1a0a256424c861d0c461844176882104ee2bbc62a8d610581341624c801905722564577cd4f0b760f2c5774ccd8296234c3d3849b1a0a24344d182ed199934160a58d0512b935860408a589a0b23f446987a709be126c29d827705da341438c833f0c46189426184bf0ea2238c03983cb155e26320a5c14b12a9357e24d853b0a16342e47384c299c702ec278442589e2109427b414b829625724edc40b09ed052e00c8789029623f2496c1270a1d218e6338d0a829700644ed814b125a137c17687310eb21a7c627827711c624a46af84990122286c235878d1a4e256430e8719115e19fc4318ce312ad357e3988c4f1252126c29d84bf09860ef4034800f1abb0a446a8c5cb0e2932961498ca185222a9e20d800e93b306cc307492d8e62052c3ae89db09be3542480c1ad05a5239e07a804700f1052e4ae84df0aba276c0a5890d11e60bb466b8b81127226641b6861d032e1c644ec8c748297157c2ae827711ce24040a588db1aba335c5c0881314e623e4483881d11720db44e88aa7057d239e2ae873105da239c38c861d0c4a35444968b8112ed24b613b849b0a76357459384c3102602e407a881d104a0c7c19f8751155e3282473c55d04ee22bc4568815103a35744738cd7170224b465289769abb126c29d84c3164e015407a8d5b85460cfc6acc9d50ea135464718d2399ae3152602c277180932866508c751702065c4ca4ceb9252335c471447b88f60c82650c8e319ae24d24edc9db12a9320e3158abe98f71a143a84c0586863012638c6850bd9271e13b8343138d300e26c88fe93b71c7c4a848238942024416a82d917be0a4c0d9800f1a460f9453c47e3864207c43324593868e1cec108831c880f0dc41b789c882d719e40b5431b84fa328200cc01912290bce30e819713b61c62099c8c5117e20e427884ef017e0c6c2298c830e19043e2508d26803300644b0409f880e13ba00cc0190626043c623809f05ba04cc48189010a2e272c5bd836b06e20db41b788bf11f220e453382f311fe164c16e82ef0842236a179c55f0eb2123426d84ef08a613643e0882305e504ce04f8019021e0b7c17682eb0266300c1898c4713961f8c4bc4133813e0bac17682df0266300e4978985192623a2099c09f05ba1c8409947e3925a324c4734133813e0b7416f82ed05d6043c00c813306d624dc47884218932024416c82d505220a4c63d800e82670c4c623872102650e7e2918c0282670dbc1b8827712da25e4638848d0abe2dec46288bf11921c3441c8a6710e613bc278875908a60e7c05d87a30f7621343f3840b026610842cc409f91fa027c4aa47c38a262ef22dcc8270f85) (ReplayFast.packedGroup 6 0x28163c08cb312a2295439889590d42281464a8c55125232ac5f04a0584ee2812659c2770f0232cc38e4d018a6a169c3a4874d01fa08bc1b04b298e6227242038b2899bf126c29884c28faf074444a895f0f021cc418987d712ae05b466f8c9518a624a446982df102e2ed419f8ce99826152c3a64cdf92b61f5c4ab816d0f021cc413b82eb19be234c40b8bb5054a0cfc02f8ce512a1337e3c087590d42337a3ebc7810b9a1f5c3988ce90e391f5e3c085cd0fae234c40b82770e3a1c8416e8c9519662544502ca050bed32ce2a28cb28faf1cc43ac87d70e3907460e888fc99ef15ec2bb80348fd705b413b8cbd1a320a944f3805b199a34dc44287ea99e31cc41b78ceb8d521d6a546c69915191f9e2a28bbc83a3074444a895f1a121f9c4ae8d090e62256c31288a3115e22b4440881514ce33dc3ae87590d3e1a8435389590e3e255c3d5833f0686339464c8ccd12a1338629a8d2499b711e400e885495ff09dc1a18afe999b0edc33885d899930f2c2dd862b163233040a88608990716ec6414cad89ba25aa0e8c89503a21e1c68487e792b632b4664855d0e62336c34f86a1199a22b440e88e312b2170c1ef860f09aa064404887e699b71d6c46987a7199b228c4ae4cc98aba0dac3ab8c5512ba238c17686250e3222d44478cd101221c4c16d84d503220f441ef85ff12b132b64ad82eb0aba25743128719116a223c65684dd12a132b62a28b8109322e244ac849707a220dc4ab4a5f8a62297a0e8c73103a21d7446987a712ba0bb465641d183a2234c3d3895d18fe32b6451895a83a30dbc1b683710e6209dc3ac869f12be257463f895b0c4a1a84353871912b2101c3e288af116a1c7c3d887f3110220543d4895719ee05b43d58343193232b433880110baa34d40e84cad82da19c415285d500ae34da594c6a904b62ca2294c52906921cf2480c2911201328e1a38b8f8cea1cea5adcac50cde2d6c51c4b29971e1d6a566c5b7032617ea38fc5c30d0a18ac38f8664912b225448a4a8b85ba30da52fc49b092d2916439859893e314ec25f49cb88ee10c4370489580322582448c3cb10ef126425f48638b5e266a00cc01912a91f6e0a681f288f7205c151444b82da352469b42178f7a20241a2827708f5052e1a28731102629cc53388cb0eb22dec39d86a70a5614b433a8c98817b16f424d84c3097e1c540348291119d006647e80bd068a052c39882770032085c22589cb12a2148c5bd88bf104a299c18f875d15461d6c0898277117e209418e823d063e231440b802d0f76272440487df1a96124469880c302ca2bfa3d2c6410bd119ee5668b7a88970d1439a82770f16254462a852316f6231440b844b0bef0bac5944521959a0a8a23dca410fb611ea10bc0bd068a1cd40a5873104ee0064255878b042e15742af85650a4212642fb867b1a2e341c46288bf102e20941518ca3063d19ee16f8cea8bef1cc413b82eb1a02157c44a452198aa254c24d8cd7171228d44718ce3012e0bac289853d16f601e446284c5102e0e8c4508a41001e255c0b185c10c7628ca10bc3450e6209dc10b852113961d7446988d1102e23044a98b7b0936144c68384c305ba0154153816d0e4618ec4ab452198aa112e47182c985fe191c39142178e620bac10b89cb0eba234446089530936341a10bc27705d60d1410b89530a2e2dec46288170546228402a8d5712ad085e17583450e6209dc24d82170592112c3ac42c98e6209dc1758d010e460d1413b862f0fae256443086790d5619dc64c421789360d1413b871b042e0a8c52088a100aa058c4ab84c30a7a16f451942178e62204c545869f09ce31543988819102629cc3d4882514ce232c10b8ad90592256228cc001007617dc0f9448f84ba19d437140e98d5207cc3de880881c3224433d4017802e09dc07480e108f60a9a225c8d311a2205c4608a5e838318a439140bd91fa052c00c81c1017a257a0e2c2ff0e4502f63bf81c512b61cc413b895112a6157c2468515091e234c46888d70e1a20ec43984db0b5a146427784f1080a02fc05e844b12ae1a14320871f0cd1123e2af873106261d6462984db0d423594471442185fe21e20e2c8770842256c469882104ee254447181c50aba12846a184d118aa24a404082df0581071646b887311aa227c469888d102e1fec44188d10e6209dc29087a505ba332416e81c510f21c8c23a89590c82255c56285af172a064c427848f1a62208e42283d28f4b234c410882311a6205c65e88d5113e223441087fb11061cc413b87a5125232b416082bf12b202040c88a449047238c35089590c6a3334391819105fe1f9e63a89288a43238c398827706d60dc41b78c5505fe14843f381c508ea272439186410c6a255c4ac8ac50b5e064c698884e838b1c8c30886410c6a1b9c4ab8959038a2b123f3c82311c5148662a836f06e209dc65e8d190a421a9c3d2c8e305fe1c8c30886410c6a255c4ac816d0b5e343441b82a50bae0e54697452193921eec29087e710c510864ad84210aba1cc44718d430f4a2f82210c73104ee10843ae487789b625423d2c6a112b212844e744218e6231544a884210aba158c3ab840709421344267809707a20f5c1ef800f12b20504148861b1a621c542d687a488431d6434f86a112b2170c31a86090c0e06c41ec8a25001d07060e0895f0296)) (q (ReplayFast.packedGroup 6 0x3c404f88af102a0cfc1768277054a05b409987830ea633e43478974826725ec52f8990814b015405240f192de258c074c7830ade338205ec19f04c2073a05dc99919922642052c09f19be25ec050c7830e99027e2a2853112f5021e00188fc80c3201c15140598c3e2412014c4dd11b5006e2b78d42802f051c0b84003810e2254074800312b6005c00d82eb0e2e0d1439882770b2200a445f882514ce0c7c6788aa302260282014c01b05be0bac2ae84eb11c633744a9401b80360d1439882770052018400d809f1026016204fcb7b0a361b9202cc01b11962dea014c731005200ac2b38a5a80370d1439882770b22006c02c8061918a22fc40b882514ce290465e831d063e33c40b281131499016639884eb0a5d006e398856715462bc4297401780061d5c4ad87310b22006c05e809f118a231c45f8883102e227c533801702da18843378aff199a123c0e589e708a2214c23c4017868a027c4628817117e299c41288c7113e232405e836f0e2e1cc42c880a50ce619d402c81330ace101c64c880300c2005c05d80f0826702f4175855d11c63154071cd4312a501662ae8058814b0bac3ab836f06e21cc405281ca813f0d14398873b0cde027a05ec75706de1c5c1a2873104ee1644453809f118a231c45f8817113e209453385f71a32290465e80bd039219cc64c8567042d02f61b783710e62029622880a18f82217c271409f8aba2dec02cc5130a36255c62a89530b7a128438a8ca50a11006e4ad8003013e1d5c1a2873104ee006c0b686210cde1cec5f788c5118e22fc12e8883102e227c53385d50bb20a9c0e584510852101c4f380591a6d006e17587570aba238c4a8801b117e299c682401b92a20d14398859116f61cec65185130ce6006c28f895312ae02f462a409f80060dbc1b8895b0e2e0d1413b859112a2027c46288170546015466f89530ace1f0442f84e0813f25442ae83450e6216445bd873b1946144c339801b01be2ef451a80451a4601e200dc20d0ace3262001c3450e6209dc2c8895b00361d7446988d111aa205c4608827113e2dec39d8ca3063a0c7c33686730cde039c3d087bd13ce1ed404f87df1012214c050851b014a038c0f98ced004e1c3406180030fd2186c23c8b2881c7205c0b2814d054e12bc38640a5805200ac28c80c28143039c3da888d0e6209dc2c880a1041a186c3508acd0291027e40b8277068a29040b2816301ce1cc42c887bd13ce202442981f3004e00ac354825b0f8e13b438685ad013e184423c86e6813f17a44ab401b92b6038c00d8731117e299c3ac86a704ee0d14462881711060dbc1b889c9013e05b4310866f0896175204fc0e30e6222fc53387590d42028404f401b8e6222fc53387590d4e1a8404f82eb06de0dc41a280a10cde2314441862102da17542d887070bb2205c13b82a7117e20e441289c900361f3c4258133014a10bc4ed401b910618840b685d50b62176440b8277054e272441e8d3700b21f2400d83b881c7027c16e836f068a1cc413b8b7b0e76328c339866f01c6147c3eb87bd0f6a1a9c40487591836028446988d1111a209c56681f30642052605f84ed0f2216d438640e38e620d1439d866f0ce6328c5bd809f06de0dc4071852d0fc6052c3d087bd0fbe202439886a70eb2235444f88d1104e234c44682dd04ee306c0508acd03e60c84061805b054e070c0e385ff089a1b9a071c2dd0e6209dc2c8820d01da039c60d80a10d421d6446988d1102e223441382a7159a0c840718a4c81430b7405040e382ca0bac38b873104ee1644353875911a2209c19081f31012215c27240a196d21c8a04fc36f06e20d1439882770142231445f8817104a20e45338a41054632f43ac81650d4e272440181f30642038c01d89e71a2a1e5428e8cb7013d028639883450e7619cc5bd8ca306da0dbc13b814919321e843dc87bd0d4e1f4c3f988090eb2234c46888d50ff6205c4138a410546085c0b285b90a361e64031849308121c341ce85b508b6067c36e86df0142074a0a4c36f06e21cc413b8c0501ce206440987a9104a299c19087590d4e1b6c36b8a4d02ca05240e740e9810e03a40e844eb8ad2159c1a2873104ee2dec65184eb0a3a147c18f89e71056272446c8cf08dcb0d143988277104a299c18f8cf11546044c3ce41cb8dc2072c3724a058cde1b82074c95b12ba0d14398827705da228c45788ad118220544138a6716f61cec65182a119e230143398165140a0c74074875a940b301413b83450e621ed410b880109d63512465c277068a12d415141d183a2021a45cc43301c31ef407041d18e6234244ad81d112ba228c4568a670eba1d643538cbd068a1cc445188af11822dec39d8c050ce632623f1c52d0a5632623ebc51d0a3e32623eac8bf107213ba0e8c3450e6209dc189881314e6209453388cb11721d743ac8b7b0e76328c451869f0d4e19b43398c3b0b7a326407387e2814b02fc05d8062810f23f40e888950fae257c4ad87810aba1cc413b83131a022bdc043881312a61fac4ab80a512a212346738810814b1e042a287e7146a1f5405285a68fd71e0465c47d58f0215143f38a350b4e011407d8078810f1e044a985670ad228145cc8951091a09dc398895702da18843f582a50faa2724203805f00b6021c6788c9511a62ea65d48928973309dc4ab8b990fcd) (q (ReplayFast.packedGroup 6 0x30e2697c713094a01ec15a444f889e11643704d2588361422691c3a70e29347e15980451795076e16d81db05a9347606a833a910b19bc44285d29a2f163c2684d1587520f3a688c0d50a1d221644288c70e71343e16f8860850b1e6c1424d0d893a0732684c07509850f0e34383c30cc611b41d84d07850e24a25f7c62d17dd2fe61ab8bf89a0b0b5c46a82d49a07081c3344cdd85660abc0808cdc99f30a24673c2af06ab0d4c1aa802499c30a2c2e082b3055e17a42f58101088a3376117802499a7081419a82550cc908de11b8cea999f1ce439e867306921ed2666c303060a0052664c5c10bd9330e2238105004932f62498cc2996f0a2428c4cb38116171c0074cab992a152c5e98aaf194b0d643a54c958e9a1d241ad8aae98e327541af874c98b3121c2d14c3b8352182260dcb8114b204ac04d4c0785160a340074bef8c661a72584c36d13a20afc34f8b088bef126c2fb8b2697af0acc0258bca9733041407c833886f30b7c1bc4b8f886e10725bcc0f701ad2d96110820896b703e406c4b3b85c609d45eb8718829b113c0a64b2985620ad41818188960b12241fe4aff8b86183a57bc7770e9109761db83b504b908e60ca82390bf52bb604c82d495371924523467b8cf6290254cc5c30d921c7a531c6c50ed5296e3c0871c94af16142684a4d8ad21d7251dc09905b5277e2da89dd8b6e1e624edc50912c711bc331410d8d96161c3b8410b821604343ae48d98ee21bb43b648d584a206da465c72d0e75227613d884e913716f4638489786ae0ad2444c51b0e561cf242fc6b50f1d215e3bf8aac90ab081419e48518fda05c241ec4550bf120be102866a905709541c84823840a0e0419e48198c920c22409c7210e3a190c18448078a421cea401c1b50c1d1fee1ba82c1022e1d723f9c6770bb210bc39c40c1807603023f8c34b171d02161ba808505811fa624d84c68fc7157c397875d09e20dac05c83368f9f0d443d0882e8f9314ac39c434f8f4220bc1a747c78e32204445647ab832e0b9c54d88a28f471cc41b88c068f3b1ddc3b447978d4e158c3ac474f86e630243ad471f840a1992380c62302da2cec38c46e5825a049c19c46df8b6216cc3c846dd832e1c0236dc0b70166047409d46d7876e0ed44ef46af902222fa2fbc4670a1d16e609283888b2b1a2434380248a5f0c1428cc075056113ae323840289cb0d741af802489c71d2c3a4835d06be28ea270c74b0e9217a40828b0489671114012445b819a143a229c16d121d114619b822306790de613a86130b5e2d740cb887f147a20742fd82c3057e04541bc444b8dc2298c38c442582361692203c1830bd10ee64418817073b175438482a08687168c2d5812102710d061bf8334862f1a2434382af05660c56080802484bb059c4ee425b8b862d9210bc34b0cf21cea0e5c5b304f2213a0e4c7290cde16bc30986a103961d640e485f915da2de4445888d085e2204460889d14721cec37080ef04320074228859510aa11e20e4c6a10e52072c3ac86130b5e19bc22a81c9113a226c44188c10ba61ce41ca8823085e20f425983b883a30be416941c98e521a840e5875908aa1d6c0e481190c2616bc33786e10f821e8c428884903a2174c44288c70e7210ac2ca847883a311541ca83d283971a8430985af0e5219bc46988d111aa220c44688c1113e28e42e98ac516b61ce439d86e3043210bc11a80ef0f6d067e4f3819e83931a84309866f047e08dc56288890dc5071e2c586cf0ee1070e091809a833f11540a6c1191391052e26184c5020a2a620a4c01307fd051e3888c588267188c38c410f878e21da05dc56715b1027e05d813312ba0bb404f836f06e20dac62a88e3021e146c5bd88c50f4e1c6430e89590122349c5ef89c0821f0bb439889531a8e1c6430e810f12b104ce05d84dd12b903c635986088177027c1a2836b010e22546848c5512ba25443d5895701e2238c31e80bb079604cc289854716f62b6c46285ef102e058c52041338796125c2648713015e029c16a40f1868a1eac4ab80f112a1027e0438895013e02f63c28aac813f021c44a809f12ba02f44af82ed067e1eac4ab878304ee0bb439883130d1e04cc29a810512a60d842468223045634444ac861d0e3222bc42785ad1a2619a43328469074a2c7a099c68f0f061d2205ec2ed017a1eac099895e817b257c39886d506da0dbc1a0813305da09dc0b686230e3222bc45a88ad110220543d482a500b6333c3cb884f0fe220342d985af017904ce4ab87830d1e1d2a04fc09f12b902960228078813f021c44a809f12a2157417680a50f5604cc4c88d0f05da09dc457881515de0a8a052c33f0149027e0438895013e254417687ab010e2254099895e81e3027407841338f0615143a4868f12ad0296052895e81e3005405dc48714ad027e176833f013e1e9c38c861d0c46254405d80a50d66266204fc73111a61d6419f82ed013e1c6430e862312a21a7c05d409f8e62234c3ac8867062a0c5c1a0834306de0dc436a8277115e22b440a809f01e2101c64c87a3112e1094383849509261e540b287bf19a61aba078c73111a61d6434f8867062e0cfc355845309ee13cc245851301e20154261896f12d21e0c33f85c30e9d03c619f82ed04ee0a940b680bb12de25a438f8966817702ec052c78319c9027e19f80f1014a) (ReplayFast.packedGroup 6 0x3a4626288c300f13a3e0d382d8936f18e41ec89b69d1b00d41f08e5e9d170f940074e8981323982743ca3b1bfa39847348e859cfe003a51dc38714753a0e6d8860a9b2b0ecc6ca4e818c5a182a73fc3e50c1d39f652c80971cd1310e5c08461188528ae237812d145539ee04b84a509ad39e636486c700691afe35e86be8fdb1fb43dc49bf8b1a02641c3802f17be181472f89bf09ad39de20d82089ceb06c42e380350d9e30b2739c0fd027139c631289069cdf005420041ed83da07ac113826c9cdb1b2c3b84dc1850e0bd46e04e6b804a0f3425f4e698b8e17140074e6791822ff2732c6390c19398e70b84c29cc31b3c36880349cbf31bc25184d69cbb0dfc3b84dff8aea37fa72dc6b904ce1be272cc15b02aa07a272bcb0f1579395628d84f48deb1bd4377823089672ef443b8101096527b64f6850a9ca7126c59389ed8a1203344f64e518e1e19ac4378a7c9c9f0bfc17e801498230d646084e4d8eee303a725c2fd0e45337617a828719b90ba647182e9125139263a587490a9a13926adc1770bd51a563a687490d2a1392678c17d0bd91f5e39988af115a23045338cf11ab61f5c35385670eb11f5e1b88ca30e661f5c3e08cce9ab722b45338cf1115e230465187330eba2a8c2b487c11392356c6674e47840600d2722c71302f20d7415a4e438b4a1bcc2d34e418676049406c4e3f93f21d425afc2af16be0ad2655c783195538f606c8025024a0d640fd83349c770cc47044e398d6e1ae401a4a5d89ce22cc52e4e3780d2130a71ace35120a18744c54e358c2a188c4834e33843a0d3a5adc33b066a04945ad4e318b5e18542e94b4585f62d12717c67f0ccd38b629e8539004938ae389849d093e0acc714c175001d389e03a80fd01fe146438984c2831b08ac0c64e2585f632fa711c22d056938863878445088e131a203c183080e17ac70fc44519b938762bc8c0f0ed209541c48dd9023e13541f785a89c37129404d4db38456305e082836697d708bc11682b6956b27543324a7385ae182c6d9860894c32fac3704a3d88d212842888a610a12221e07c8dce90ff011404d47ff87020cd41278770847304b460b421585be065c30b85af02da175c43f8887147a20743ff8a730bf617f415f82c30472073c15082a508ae045410a80eb0f822ad270cc2530369385e2a1854700491d7e350875f1589385629c850e9c27384c4d3872b12f9384e394872f12f508263348663049e0822708c4db11c1382e3318e0b0ccd383e23786cd18d9383635a8c5d0cce1dac705c5cb1c1309341044e078a7e15042728c1298e331c43a44e058796125c2f385eb1186111c701c22d0049380623283ab083937fe20980250a6e031c2854a518c7229426fec09705b537ee14a800e9bf31b443b84dcf8246373a6fbc0fb027137d628d8bb09be7033419d4df187b6133a6f7c57702270f6c5c440c189ea13bc08980c09bdb1b043b446ff8c961bfa6f5c095001d37a6094805283c7078c00a4de791a22742163c36d04fa0b1a5b8c72916e1379636486cd0d7224744928de38392247a6f0c84f11a21d826efc91304fa2442357c6af0e7137764a4894511f6251c1bc89269bb725140b688fa9bb304a41c44dd78a22142407c80d69bab007c2ad4dd3929219bc4a24dd180be364a6e7c04d01ad37363b68db30ed1372e6e58968975f16bc5d74dcb9302136c476439f873e259428d89729b93371c288850901f210fc2ad4dc788ba10d42444dc586ca144428480f90886156a6e1c08f09a137060d382d2960304ec09e80fb160136fe08083689b7b0bf419e8159036d36de1c28db69b77162c6dcc6cb0ed136de366876a9b6b0ffc200843d079d36ce0948a309b63094c01a4d2f81321342584c4db11bd22ee13e8b08813f0a6c04f4003837e000a043c755010d006614d8018878717241e147ab893234ba2aac293117515462a880210aa9027e0df809e80071d5400145938c3a1eaa043c29b010d1036396859280331d5400c43c3881a0f0a380c2ed0e0122ae1d488aa96071c445814c77862631da5f0c73117c114a6396852899471cb465145f3893217ca62dc46f18b5361e3968d8682d7185c0b540bb8e5e02ea630c5c718c1313e3988c4e97c71cc45f14d038b96340a6d7c6c515fd0d0614783408fb708443ed4a7d849629f25b2c15316c9070e02681c29b5b2c5c01a4dab921606ac4cb4da9830e17b26d3c36d18e936961828c36979700240be8bca9b470a5438a4da189321c526cfc057054936761d7841c9b370a1c04882f705ad366600480789b2f0a1c5e58d1f001234126cac1630bd5364e3968345100d364602f82e10545363e18287229b1b190c6c14d8b8ac62b626c4c07506020aca6c3c3450e7536165de80451469360e18387229b030c1c5694d7f8756051a6bec15303112ae655c83fc9af7081c3324d7980ea2ef2530c4a114c135de0d182d29aeb002403e439d910220541ce43798cde0de26b9c275058535c63b9871c98731ab461c823f0bf535be44085d29697002c03c475f96961d7a6b6cb730eb535ae32487229ad3148c5d845fb8b5e17ea0e8c28703a1359e14788989acb129438a4d638cfe1d226afc64914dd356e28f851d13cd22ae1e288aa9a9714b439e4d49876612e26a3c4a70e29351635483731871284e2548a129a6b05f415a4d318d5a))))) (q (q (q (ReplayFast.packedGroup 6 0x192c7bf4f8d9eea130a7c1c0c701a23e0a7bfc3eb1efe24b41b284c30b0a142c07a8dcf09a93dfe71c86311f260fac6288f6d078e130c7ba84191f1a172c3308f7f006a06e4012826504ad3e4e1f58f919a563e227c7c895129625344a78c7f188e2e5a787c8951296251447d8f0f128e31fc38c8a1d10d13e363328e471f1607e401a4f8b9ef600927c1cf8300493e262698715012e27827bac5091eea143a7c3cc7d1d8e22bc44088151f0e251447d8f0f10d2251a7c3c95711fa228448a4f858a1626a40238f839a36003a7c0ced705693dfe01083cf1efb130c7bdc06d001d377e1908f3b12bd2efe5df8dde9ef30db44954f7782da23e27bac1271dad3dce7b18f6c9ee3011c67d4f6f8b0216142aa80351202003a7b6c3cf06ca143c0108dcf09a53dae4c288f109b625b27b4c94d06da24e27b3c3f50b453d960b689229ec714ec58d4f378a622c6a799c24d049208c2628cf3718a20ea41d284a70cd23b7c4e183310a2204b47994f6192620b8c48d4ee583fe19a2690c4d9120531466288ee51db63cdc1f58d2096fb264c4d08b7d134d34867168d2104aa31cc27d8b889ebf27dc38a4f5d8e22172c79c4f5b806a38e420c86669a4334841c88129025a1352690c37d1a4230927acc58318493cbe1448f2e9dcb314479b8b1b0bba0fac315863d1db63b927abcedf03fe199433484190da53b962508edf1ea23b9420c8669066214427aac12900693d4e4fe83591a793d4627d866308de1b4a62dc4a718b50bce17382f298b7002c20d8c5a9e9f26247a6c8f512e13d2e29b80249e9315bc2ad8c071e8f040c08282b49e8b0bd47884f4384aa1da27a0c161001d245e49f8971010e245a79fc2f71e213cf60948125001e0a4c0294f3b868a245279cc053001d3cde6288ecf025a13ec2c08f239e4600d279ac4d51b9e144276dc5831d9d316e28880f9024a035a628cedb0bba3b7c62d8c511e6a04b41df8f369e5f0d5415a4edb9db63bbc62d8f351e5e31441de8f379e42003a797cedb1dde126c62d8c5106f63cbc1f58e37098621fc50d437986f2268279acc5b18a23cb65278a13001d3b6e62d8c5106ca3b6c6888f2d1e5e3cc4799c46f00693cc633186670e1e0cc42874f2f84aa270c0074f2d8a12143438783310cd1316e62d85dd1dbe3cb40968d209e5b316c2ee8edf18a2293c795cf1f001e30c62548c3100693c7e092800f0952142a62dcc5118b63bbc7828f1f18a2316c7778d209e0b126c782850a9e3f314462d849b04aa270c00783eb1e3d11ee23d88d29e533c9438c88af115a2054533875d0e0a1cc4793c2a312253c964a7899b134224944dc827700c13bd64c789a513463bd44cb4c5b86ca3b6c79180351402142462d846f1a2a008c7054f2384aa31cc7054f21806a119c688c4a91a213c7e5de804509a52d8e1468b629e2f3c5c4a64f1d928e1a844a44f1b9296269404389209e3325344d38f17810e248a78ac895129d3c4e01983889e230a1c1594f0f9bb6244a786c93b05c624921f0c4d1171200d404b83e1001d3c2e17e87209e130fac1de8a1b1e0f025c0074f059dae130a781c30105613c0676b87f6900718dc4014eff935a257277ec93f1df713644a14ef981ee373a76bc0471dad3bde44a893f1c22250a77ac1c913393bce4b784d9130d3bc626c897e9dd3008401183669da30a547604c519da231447778ee900693bbe0968125164d3ba62e58ede98a33b446288ee90b82178c7758eed040e1994315863d0da53bb614a8251040308040b04eeb87020e0c01a4ee998a20d946814ee785d21c62628c00d00123b9c38785dd079e0d940108c510a113b9e76883eb1dbe00d40968ee59dbe00d409484d49dc7311c398894c9dc3252c49f84dd11c13b7e12a824d0cc93b76250850e9a4b34944b84edb825a04942864e5f870e397a76aced51db322544a78945128e07244a44ed781ea035a76ac89512992b9613b8ae49da7183c0ad871480fb02cc05a80fb00f93b462c08ecf89423b361f584ce9d97261c26f88f29d93161c2864ec798fa1c62762cead12e1085613a821486f3243c4c9899b124a0de449d4ec383760582760c5c70e293afe3c687489d7b068c0b04ebb89b2260a75cc29511313ade4a88eb589ba238a759c0cd02020cea758c66d0e713176012841318b937ce1aa8df29d5f04a4091833c92ef266428d897694cb18542fd8a650e313ab626c89889a4b13642b78988949f129c692489786ba1a5c3a542c38512225a08ac197116a223c2fd8457115a207438282c3057e30241e98115149d3aae29d8ea98d0a1d22753c28310213a9636287709d47301c38a4ea18e220aca740c5bb034a3a02316c5bb0c0e183c31681b49d3f3a6403a84c308862f542728e9d82fe0ada74dc08f00693a6603a8d549ccb0f7c7324e9781ee036a74ac25103693a366378b809d0f022c0294e85870e15fc3b84e758b7618ac7024dfd8c0a31b62c58e750ece1d8c636858d0b1637f40d98e870e220a447424e8783660b6c74384cd18c137f61498035036637f273ac6050b161634362876b1cbf0e1401a46058c0a397c74a46059cf618141c2838719f9181673d82930ee218146fe4e5f9cea1dc46fc8e8917be3a2c72f800e9ceb0e141c387651cea33f400785c51d1a0b443074e958eda1da41c38e8914621352749c1a705b5) (ReplayFast.packedGroup 6 0xa542e38201035e00d262ecf65121930be103833c8bbb177438a48f79a220fd2100c2010069178e35a8c5c87eb340c00742158cc63bd4369404998a20ecc0248edb185e0fd439a8f630e921d4438d877f0f02178c5e883cf0936193431a8f851ede245444a894511f6251c10a89268bc70fd46178f6300921d441af84e5086e178c3a4871b0c9a128438a8f751df63a821fac0490c6a012432380490c9a3b6c1fa8c2f1daa3b6c7b68c2f11ee144c4af849b076618444b08ee31f9a16b44ab888512b53cde0e4894491ef3db424d84c307d631347c343f5809218d402486471fa6012432683f51eda337c6178f371db631444b08f9b00e601b407d85ab0b4a1c6c2b88575006a003c48088f69f373b6c61780490c9a3f4c4b08f6d078e0fd466f8f37093631447948f27006a3e6c7e88fc11bb93e6e7e48f9b12021c447eacf7f1a093f4e7b68cdf00de3e3624d8fca9edb30bc76d80490c8e193431a8f6d1f1a3b5247bcbbf1fa223dc6ee4f8d985e0d9458d8f9c9edb0124617864d079e0fac58d8f8d0e1e3db27c6c365004600847748f8d0312054c3344fd1977e25344cc899f121a248c49c8f69032e1a844e882df169d23de043891f123a23dc46e8911032e1a84172836d169e27427e7c0a90e412dde77a89db16ed3f3645e8fcb989a003a7e4c71b05fe0d0a7c6c5e317460ad42548f749e93126c7c64ddd9bba244a788c28705f23c4438a8efb82ae21ea617c64100912e8e15a82af060a01ea2f1c7130a1e24b45d14049809230bc2f186450c7a3b6c77d8f491e353bee29a853b1e92245c44a8efa9e9314d43c684e28bc7012431580490c7a257476d8c2f0092178c30883eb079619147a48c250aba15bc44a8f1511f6251c4a489130d420bb47db4fc7988e3f127a4c4a108863d247664fc59f7a1cf2131c28d04c53ef679d893c9f3b12847ce4c2f80923b6c61787491f7a1d427e1c93d1f83021c48a4fbf8e6232c27dec3eb0c7a3be43c64fbb85a602a416d4fb99292021c48f4fb5809a003a7d6c895128529e62508a789f5325344a18523127d3e3e09184d0985f012431e80490c5630ba7b3c08713a22442784c0730985276e20c89da985f12847848419185d3c2676d80490792184478486451ece3ea47d685e30bba3b3c2ae8fb51e2a225478e8f8e9f6b301c15782b5061e01c40338025006a07e47924f679db61e1c7b349638832258a7c9c28705ea0aba784cedb00920fac1fa83cb0c8a3ed47c982871e113ed63c3856f0b453be62b78ef89f5b0d8c02485dd180e226277cc4a10a163be426a4fa9894200c47d485850a153d9e2b78f669f3734ac38a4f93922e225477d8f1a9e533c9c2ba8fa90a153c9e20c85710a113c963328db11e813c262508f889bbf0c7408880c28e4b0c84392831e98c31cb46ef447b818e0092212c72d1f25098e185828b001d076e065800e809312840244093806a3184007404980923d8c04981db07ea1d2476d878d0aea1094285406180c21c620edc0491ec6024c62886111e12098c7d687511e0a0cfc2ae857119be01547ba81010826009427283f9045208ac1118f9b0c9e3ed47878ab51efe1c440ed8bbf1e4a252c4d2892118ee3bfc23d4f2593c638dc1748f271e523c9462a8f1c9f6b1a7c6d881e505ba2574793cf250e322e5c45787050e6220547934fad9e1201247b183651f3b15bc2844f0980923d8c04983eb1eda1d2478285830f193796187887a809312840248f371bca15d428583f508493796024856f1bc93bd6331824f0cd137960248f370a123c141b24b7d85c60bbc46f4863928a274449842639e6e15cc284850b07ea0d942d2811b1e0901267d6858501263e7431c8fad1db6012477a41a183421a8449a8c4f129106864a38c4f1265012631c8581006a0fac7b683c70aba0fe41d986110092130c71684fb09fa07e43c48c730cd2003c784869f0b5a1c44029808b05d21c647db88af11022df2024c581006a3ed46f2801f0342098c0fc866504a6218c02484d31f0e01e4054817303c9218e7da8f890aba07e4332869f04a63eac007806905d21c6445788811f6e264c4318b7c9f6f3b8c5cb41a180de05fc01a800f051607e40d0800e9bcb3ed4012807300ee01b46f24fb58b963e1a6f2c055006a003c6f2829110fe134a6f2cf89177e003c7878c6302c60ba477388af102a0a944918de512353db658d8f6c9f671b3463941a1834205827d8c935123e0b8c1514faf9e1e003a7d6cdc507d62e227d5c17302c13ea601786d31f053e16284841909863c147c28fa7805e1b4a7d2c94916f6247a7d1c6cd03f219927d0c0d1001d3e7e3378d869f3b024c3278f9b87d6170c61484cf0b0a00d473c86650c1e07e453e49c5938a361a7ccc931039224d27cbc1c912b53dce11182b48127024c7b18f730e1e126c6b1836518913dce1f580931ec6358c3a886ed1ee60f1c67d84e502020d8468d8f86812712840494f95812a014a7c9c34506413e1e2698f7f808a003a787c5cb1c8e1992049cedb076618447bf8443163612f47168f370c960fd43188f9301261a7c7c3865d1d463c3a7c3c789001e0344288855d02563e3c14680528f13172c0fe866881273e4c3c48f831a361bec007821f044e08a433287111eba0ad4049889512be3e1c4a54f938f1238e437d821f04ca199c20c80349eff)) (q (ReplayFast.packedGroup 6 0x255243ac5c910e9352e2508c2509a235061ed83d7012e3eba69ec3ef1849045e308811719ba1c6208bcc7d022e257a0cac1950d5a17ea3abc4330ba5045e4a888ad14ce184445a888f18721ca42c884e70eae2a8c08b8cdd85ce0bc47f78928822f22b440e84e7022d27c60ff8024913b1a0420985330891211646088810cee38c42178bb0822f045c4f840058b5e22bc44082c502d622d444788c102da2d5c2eb89e70f6a1ee41da8845000a33b444e879893e324a400d8eb48eaf16bc4568a67116a223c61c875713e131f60cf8956973b104c2244b5989ba23aa5abc34d1a9527c608c85f908aa21c2489c61107662d640244829844235f2002c00503260f4c2fe42c5876e19dc2e94117832e0b1408b8c7c8f63046c2edc0f3027107563de87b9101e1ec413081d509be00422c9cf4b0b4514ae04b83d7001d0cae66e8ee91f25067e0cf8960841308242c9419f8c8a3b740cf86850b7a17b431e832b0a55164e0c289fd18f514ae3428d3d1f86082611586850b7a05f427284130411140e24d89f0891f25244e889348657067c342832a833f067c4b0444f8a5a14ac3da419f833e257218bc51101f216520cfc913062e067a215c089001d0c5e2de8ff4833f244c2ed8ee30c7a3b7430886450b26067c49486111f9a1c620d0c5e1062d067e77188ad14ce067c4cc899f19de24e20cfc8ad14ce067c0d084590eae10ac49a86a1126510ae34f88ad103a299c4578827118209f4206842b0cda16543448bb101be2e7422786a10d52241c4b482e70a561fec4f4444f92120bcc4ca442b84fa22b440e88af104e1e9c2de85030bda19943318829030a05f40f88413067e0c8c500800f004a02e4146806b00a60ac404082dd0635067e4568a67116a223c44f88af118227443ad875911f224d4499836f091e2b340cf8bff17621b842278349085632620cfc933126a16f433686730a0617b40c2817d0412003c2098037004a037c3dc819f0f3216d42fc4593929a251c4a488fb124e3e6c35085930e321c2445a88ad111e299c40e8b569363126c4d84c7d89b221c2489c5db1dc618f430885bd0c8a3c6463e89131ffa2252489c6111dc619147dc8edd128e23ec48986a105da3edc2ae88fb12260bb438c88af118231f42de8eb098fb3ee45df8c7d1d8e22d4456888f14ce20745ab80871a823d9a5abc94711f6249c3508593032e35143fd87590b6a17fc22a8b569d63128438a82910526003c5278ff70a263ac27fec4a10ade309438a83d71a553fd62508ba0973b126c03b8ff48f7f126c3df48b981da22e2414c82911a60c743ad81f117393fee1a2827706393e6e47d82e7124d3b762ef80488bb70cac2ed85e10d0e165476e8d671f353b76066828906aa3d1c19d865b1db93e6e19586890c7a19144ae866d0c223b1c4568a671ff63e6c4b04ffb9d8e22bc460851312c22ec44af4f9b9ff215747cd4ff999623fae394895e9f3712844f64f25893612fa593ce2d164d3c867908a129bdb161c6f643f587ea0cda47bc32f082a14421fac4fd11b10cae02483f50b7a17b44b18f251f36140c19589fd18f60d6c012841311ed0cae2de822b1eae0cac63d4f9b8b7a18fc3768f5390ca1992792cf530e9135361be837b006934f63a88d3d0a6a1e3268ec2971a39258e56e818513f9140e2538ff687eb16f431e83f512c6140c76f812d0069140e4b182150836140c27d84131e4a3e6a1fac5bd0c7a353425384a907ea10642838a01040e30bc3328edf0da53536024863d1a9a16f47fb8feb07ea3fe42098419040e05ec33289ed004a1b4c76f8b989fd70a5c06a8fed142614447ab8edf082610640128feb00693fe6024800f1fef106c1d8866308da085257acaf50eb53fd671684c69fe70f5c1d84ff19efe13127f7c01b11c53fb606a8a1308a20cdc2888e2d1e96041421c855a9fc321947f081869fd704a408180529fd33d2c4f6471f8d721c7a7a5c5331e951ade20c86b70cc53f9e2288e2c9fcb1f0440582609fc7126c02487bf8a6212fa0b2c16504f2064c3df4dd5804637527eccfd90e293f8611583389fb316fc2e0800e9fa7129c01a80d30a21314662a896080930124767467b91fe065c49545dd9e5e0a241108fd886573b94280832a89f3088c334432b89f21142175c909133e26344a4891f11de05b4175867a809301241d4832b09f63bd47ef44f993ea0a540fd833c80930cac62880491fa627d427e84f9067a17740ff8e2d16353f7e2c0858500693f762b8857500693f6e497852312553e065bc8f8086570cac1d283a913b53f661aa83349faf069c12b4fd192523f3617388fc9dab06d476a49e188c211bc37d49db894e24b44ed8ef5006914164fa8ae886670ccc334432b8942012462889e11fa614147e8832a8a0b314402489e11fa63f34628804913c23f4c28289f5066d3f4e6818505185d3f465d28fcd9a22003a5d2c7110a0a2e925fdc29517f53f2606a800e86570cac21b8f258656141461789f5067a07fc10280250202003c7928f209f3708542828f8593ee0cda195c50f065619a2617c295185d3c9609580529447162414b80d510463c824f0c4a100923144284850b13da10640ff89e113ee0cd24f0c1ff01a6284c511822b13c23c927b6c26b0df53d9663f8b969ec70d643a84efb801e3b6e14b87149dab11ac237860e8403) (ReplayFast.packedGroup 6 0x11d400e8395872a21241e94005889a001400d9038889b00148158ecf0036022433689d501be2454308859112ca10a438c82ef11c510a635088af116a220444f888f147238c4370883702de10a422649658b5e184447782ef0e3222bc44089130f7e32b2226c44d19b5239653288ec8bb7176c47284d911d1176e26f84dd12c90226815801b011223b42ed804910ee299626e89688bb714d47214089800a40ac044801b1d7e012425080e9207615bc794850b0bb634f42d2419f83fe3472044c611000a3b3c815853b0a6a1e3455c90430d42012425080e90036150403f89fd011215742c084fd09f61e2410a8711001e014c04b8eff172e1cc4770408981120fcc6124089833e0014327801b0092128407486111d9e40ac29d85350f1a410c3508a65207a15044fe853f15fa088c11481e505ba0c3438c80890b960a447d54a658942064453282e903463be678384d0957314fc4fc874a8113128445788b51102223c41b8ab907a2371c24484610a223f2479a401b92ba40ac8229049003619b44ea80fd12b2067c002864f00263b3c30880890e322d1477f4089802640fa00dc00500361e3404487492055006e8249041209241140448ecf20561844024903b13f2256400d88b5111e20dc1e88ef8a09300144ad5047882627e2822c08920560014822878d0e994116044902b000a256c3a890418cda25640cf80050c9e004c7678611207e006e38c801b1dfd40fe3508611115e22d4440889f111e1b842388ab98c2216bc350891315710226767902b033e001432786110a7627f429a868d207a41041ac82230452279404482dd05f61c644568a67193e40fa044c01303ca327c4ac81910026299477f81a3001e022405a8555023e2c02821c98309b225aa820c005205614d43c68afca07f2f8477e503d800a40ac29a878d13fa15041158c12984303346108df298470c040388137184540ee2418b9c9d9f40ac0cf80050c9e3b3c3c68e069f3b12841438cd11b3632fc2c085851579381e7038c709d9f3e742b78ecf0f7d3e7629a8f9d06ca12842b790250a6a142c7ce80e90826139408b868d13aa26a40658e29056940ce819896a83ab21bc0ea4beb97d638b2815d02b12c1390e7218980a073260c26f88eea06f07244c14b5996b2259a81ac4dd11d92cae1718b2aa06713744775031840e0582817c6730a4e2ec2816c5cb02c140ae002819f205325644ab8f9712bd409e07d80fd056140965f98c06a04725ac0e4896e97732ee43a45021807a018a753cced1d4e1e4280fc3d1158d3f0e0c4815702a63f0a002c00512c140760c88a64a037081468e5019852a0cea80bc24d066d405613b8810967b142459e850c83ef07dc19a5013982a1ae46394cf391022054679884ea02327f427d84fd2019403e4fc8752a01b0d640ff8ee50e220cea805c94304ee24626bbc2911aed402602a8d54a00f149c33b8bb0a00b17ec11f875a9f371a0c7cd46f18de21442801c35302fe0a2415750018cf20d1c5ff4fa98e72361c7d44fff842e1ed27fac5cb0d6e3fd273bc00d0b9239da7fec00f1feb00d435c8f0e9fe705cc0fe82309fdf172420d886e80230a3400840058c9600127f6c4131a053fae08180249fc70dac19e4de9852e3fb46f480349f8737cc20986689f6f00941aa8103056d37ce1448df300493e6e1a9826903fe05fc1184f278942035414b8fed152a0cf4729c585040a00d2634c5cb052a31a2085c10b0b31352e14b8fec943b01bc7e54005800a2572378cd031f9107567168e52800b067c002895681d3172420d8ff2800b001424d80e90a7619fc02484be81d3001436a80e91a961a0c37786f1182a38b479389591ece18442d781d5199628744894f679c5a126c7b2c07709853c9e2d580fb19bd352e6a589589c87137c4764d4b800a3f8c02480e90daa18440eac8fd1fd6352c6658c7f1eca22bc45a86ad110223043d48955122a257c0b68c0d0fe6085c0ea4d4b9362158e44e895482d705ac4a140e9800a074c074895883a71a042098485078e14e422440e9800a157424d80e90d0638b459389a9098503a67f588fd0c2203a40e9871882d7137c47040e98c2222d44478195115e22044608049000a1574074895f12aa05ac42285630aca27244f38c0d122a26c444ec4df11c51bb61aa828910ee38b40ff889d0ccd03a624d853114ea31647218f27149e1bbc37680f30236012409c8f0f098201a6034800e800b256407480049a4311342fc4cdd9d62254244ec50106751b7633f8413090a14fc224447388261214224411789ca1d42002c19f12ae23f40028950822b045436e4005800a3ac2008c0470569001666e856f002225447f586110e32257c4568a670eba0dac56c8611090e11cc08b800518a62454405c35505121f0619b8335019a27c23d7c9e5001d004607480108b27164c4b442e79a4223fa0e9c2e705e2074a074c95101d23ac2008c01112b1164e26c898088e71a04024889c8023004447e4117890e2acc04c8e391a961a0c377859280231574308811700221c6417382f10f5e13642394011822e31f400882e705e21f04239c55d08e51f062ae84d90f5f24bc6a188e883a715744948d4311c5004636a8ef3115e22040b58611116a223c0ca87a90aba3ac44b285630aca1f043d7880b04c2137c00888e503a6350c33d4eb189b2))) (q (q (ReplayFast.packedGroup 6 0x27547c141e5800a1784366896503ca16f44058a228bc300144b281e5141e178437a895e8bc316f476e802f0de617842ca86890a6e031c51c8a4f0a1a1c4c254865b1d0a3b0c00746f5800a25940f285bd141e202c76e86110ee21bd44248abd0cda178429b8a4f154e2bec38984a91f02143432d8f4095f7293c38a850b00a23f2a553cccb115e2304036893c90171b2c20c88d91e96202a51ec6cb185528e67a58dff0a1125960f28965000a1b343658a239dba16f425080e909a21c5401a8123012a003c28881550ca617b218bc41b149e0c5c73b4a0f8c8a07924b2c01112c9276e1ed8f588de716f43794965976e001246cc41910dd21262ca86f4822b04543b644c1883222920f2c1e50981045612a84a1022a28c451e803483cb257c4ac8005184e18440f286cd1092128426880350132023c77348498d3e22d444786111eb20f44564895683cb00144248c2703ca1dc21f7c11f025202d20f2c0110c9e001430884a11d9a03a408a84d11eb22af401a83f307de09241c289cb0a26236438c8ee705ba3bfc4b2817503c9236645788c111b2249e49389569397142c2d28dcf026e070a493c73911f719bc4ad48d98e5a24f2465c4a11f1e142a43ace9b09a12126008878e901711f40188ec9167a03cc2d247f78042111c59e47e98706003c3d7c4a91a95004631e80108ecf046c01a4737927e19ec63a892a8e0b1cb47fd46f58b7a3b7c379c66516ca17b234bc9fd0d2e32920eac41903a91bbe13e83451a1d1bb660a86b6802300444ae46c38d8600d236ec36b0edd178e17688a089fb13f47f344c1800a074e7ac84a10b06373426841158b062f1a086c38118d2003a036cf3b1195004600286b50dde001435a844d000a1dd4008810d06c60454024864b0bc6161c2c48ff503161b7427f803503a6126c00786ed004a01b426046ed83f21bd236ec5890b0e21d471645e3822a074c086849b0092001435a85e3149e142c7c18ed70fd1178e00288d9022a38b40028775002204341b1864b0d6a346c0c586f503f2126c62d800f0bc62f1c01a45e38936012420c8511008e1312086c115093600140868e2d13da288c27f89d30b123ff227fc5c90836276a239ca4112290456325811487eb1c3c06a8bab1a39045600880050e0a04544fe8b30822b001400883f5022a1c140248473004a39dc35a87f6822b001435a81150b961994331815f09fd0456308800500220fd438286b50bc603e40818bf10a2639dc66588af1182003c2548c7f0d6a0dac70486650e22014c04081291eb60e144af81151f8a1cdc37645e380221c141fa8f4b10910fd60088705009200141fa87750dba27f480743f580221c1400283f50de6033400285e31fea0e0c61745e3800a160c3d743f5800a1ad47a58c3507ea37b4775876a87eb001435a87670042104c7f685e30cce1c3c38889cb07e91d9e0028025019a1d9c46c87af07063fd23b3c76709f61f043888c488f5f001446c8eeb083228042884705800a1ad408687050eea37b43b4876b0b123c8c27d8b308e0b001408686b51a36062c1b187051bda1da43b585891e6600d2382c0050f5e375408683630d6a346c0c586f503f2283c5278f2b11b1043600286b503fe199433384191dd62e9446c40118022126c0868c150a7a3d92376c8ad103a22bc460873d0e0a1cb41608926821b00440e9810d1ece0092086c005002201240e986b50dda21dc08687691bda23ea086c0050d6a346c024880b021a236447dc58910eb13ec7d980349017126c002876718b626cc0074011800a1ad400886ef8dde11362c18768822b1c6445a888f115e2304440895f12b2255c39c8e310e5a24fc47d8927076a0452131c4a710e90046008801f000a1ad42268e770042098c3fbc7f71fea16247c18bc08fef076c500880a80231fdc00885da9017160c2854011800a1ad4024826308e6009468d880b0d6e19943318fa30446088420d800f0952004401a85890a15202e002870f0b922592226c263000a1ad4144844d0042007c066880b1be6208c1c18f31040e3c8455346f380921ad40128413173a3cc4379876a889b098c02480050d6a11cc01283551a361132131c00504c61dd470342b78116003a131c7f71baa001435a864b04c628e44248103020a2bf435b86650cc635f427d82b7061e397c46c48499baa00142ad88490826383251cc64b1baa00147e18a391092008407c81051f6e2b0c18748499baa001435a85e30ab61c3c2e584130cce272c5f842638c961fdc00288491baa39dc35a8afb0206041461e82f715fa19946be826305692bf638885cb03123d1a57dcdd51cee178c1b387110b96062415a8a6580ce003a51cc2891e8e375435a855b090a2f0c7b648498c961fdc6ea8fc3051200147a385e30e1e172c2e4884893971d9c71d851092cb160c007808b09a12126144800f00ce035474347f7800a1ebe3be86b50ae61da2352c0730fed08d6447889f0d4a17ec11a86e2889b07fc0cf87ae800b00144b044299eea1fa2002c00518f902264ea8541003727ec3a6400592ba0014767801b1c8623b426e896919be239c2b78a74800b18448158ecf0036022457d866d13aa037c48a844d000a10a438c82dd16fa12842ed8877077a0fac7668f6f09a60b3c7c444298d4222bc45a84291102227c4478a391c621b844e5883702de) (ReplayFast.packedGroup 6 0x3b7a665c4410911330e6518cc2994b00246524b5380122d4a65ac68d2019317e2e48c5e98b70c0462d4c4b891a312a259c27109652b067558cb4889b1b1422685c314c62b043b4858d19951a563c1889717a61a52667c6c50ef61da42b985c30afa1dac0968ccb957a183c01a824d0cd63b7c21d8e0099871cb46674c2198420092656c0d51bd1318639a8c60994b38f406e409f8eaa027a5a9c29316a508d6309823487c312641f04c7d8b8e3b4a61cc6151871000e14d8002832b185c0ca45dd8046177263ac12d1e3d317e3878f5c98870f6c6214a7f8e5e29fa62dc4991d3d312e3958e54989309dc6c94c2b8e264092352c53d0d49309e17b8f9c983b007c809410d8d9a0432074c4a701d105962db8164884b09dc2124ae58e5a2b92259c22f09652f7624f8e369673171c59c4bcb893638525d4c5cb18bd201e2b7880682f717040bd4b8f85363bfa3d2c7551dc50b2e1d28b8e84e308bc66142578d0a33fa0f1c03b0e490786002827104ae296c0f089cb094213443918767199a371c1b2840283c3001413882570942296c26884cf0e461c743b383d71b8e0b2c1b284031c9e02b418481c303c6078428589fd0e8e1d0c7f98231001e19840278898859716f434287a51132013c16581550531272e2de8685041217a2295c745183a1392248c4d10a56133a12bc2710efe095a138c27109422ea413880050e46128426884910596025c7ec4491894212442688271000a133c2de8715009e0a640aa85eb0bd20fa43448f4b13951246250827109222ea68128ae88923124416e84a104e2001438e84d1099e02041eb8bcb0f161d9c2de871504e60b2c027800f02aa17a433686530ee20dac4af893d00da2ea44624bcb8942133c1eb8271000a128426885bd0cfa1c542f4804f02aa003a5e3c1831f252eae0be8ce0947f0c1c39349199dea2d9433449018b7e179a474c107023e04f2138c27112bd229e30b8a3e84e309c44ab4807894212c626884cf0ef63732138c95904e212c412b877b12b607244b044eb8ef61c72258c2710f0a095a170c2e111c509c64af8271096212446668005094237146e48402896309c42488951000a12846e28dc909d612c447584db12fd12c6453895105ba12c44a1898320162464474866f1ba113ae1388491114e350c183890089630b742018e4f122a148c7088bbf0b5e3cec3968b7b09d6231433786130e1a201c2588884914f0b744a38995131624746e588a7060e241a138c271000a2a0a5cec27d125109c6138849112b2257c4058b7d14860c1c4ad895703923d325bec305167f32744a8480b930e25fc4c09037131113ae5df891f126a23bc7d2834505c2017c2904473a046259a138c95912aa257c248847309d62544291827089d7128417c83050a16070c2684491800a1c8a07ac04701ea01ea239c95912aa0014391851304e2001439184a1099e375460b8ccd204a0f5c58d84eb087e156c0818f47167e2ca2138c4e7127a254416e889505fa255c2d789611dc6257c62a8bbf1f8e3cec46288bf102e1c34533882509221e8c3ad831d063e245423986ad0fca34644054257800a1c7208ac8951c2100161388257000a1dcc08a8bb284e30014320827096a7025c6824271800a095c1388b530f0234025a9c0050c9a09c4511c895127919763c08ab684af2564002864104ae288c002865d0c9a257c480c957122a37744ad866f00da23144418b5d11f9197632e80050942134404b8099099e0f6c1eb8dcd006a003c38d83851201197632e82571446290e5bc8f1914862d4c4b04b799f7226825a9c1c9010e246a59ec25103792bf60188fa695f7111c34e46ef8cde1bba57bc5c11895218e431899284af00143208256954f0a2c5e54257800a19345118257000a1934250800509a2133c81283d71b9a1c5438d85cb0deb3dfc43d4271800a1934138465d8c9a0012138ca2304af128400284cf07ae0f6c81284d11d9a283c62687150ece1bd40dc8f7f0cba19841c5825704e2089e11382290569298653087389487253c79b8948947b05440074a238c8e0012507c2f9189a0a1c78887151a0a17247bf4965918a2ffa465c00b0135221e7bc893e8f3b126c29d8bdc8ecf142444385108d37293c7d0850a800b00144ae417b8d3605ec2f64757830a17b2286c951122a2d4c471441583063d12167c0311e2507961c2877080a300c4005841501ae1442002c4a103ca0044028864f0d0a16f476e85ed041221943348413000a31ec285822b01ee0092002c1e50022014432780050b7a1a1451e8edd0bda082443286650d9a27f40bd86f480a3079400280510eee14d42d3879d0d961b343b3850d0ca62bda028c4a1059e07943ab850b0a12197432987150ea201444658b788deb134437a8849812a00d2405ca4301851d5e0f2853b19b91bd6074800e8de724bc584892a859f1284167442f885e1d5a32bc91b0b5e2472167c00503ca0b3c32b8e070de61dc44e98e5e8bc30e1c01a42cf800a07942f088ad103a0b3c77f8bbf0de917862f086110e32176c6a18eff0caf381c76680e909a22fc46268dd9001e0a3402688990a16144432b89fd0e8e05fc79946f589a22fc4040836b058224a2167c005059e1dc2379c9fd0e8e05fc7c942cf9d9a03a42688097059e003c2e588988bc3126c29d850b1e0a293c28480c70826)) (q (ReplayFast.packedGroup 6 0x24ec6be893291eb229c06987af185e003a453c02f006237a243dc7810a6a2cd455c89f90882168a417c4a100a6160c0f08f5909a20f6c6e687731ced204e38d84028de300c43f446b9934219bc4c94115923a24944918de3123501fe010801f0d3901f60c78c6280a701f402986470e462df44aa405380a607842ae807d00fe215c08a8a23052719246c141159e9e257c3d2895518a6234446088131f8d01fe029807d022a0a4c77b405380fa191c250872300fe0a2466687150b7a0ea41ed83d709420a2438a82d9001e035472a8585099a00d402982a901111ade1df8cc086f317046d14089a02e0cea03fc07d0c8e1c8c03f837906121a5c250808905b21adc2ae85810b0a1ae4007829701aa022c38a84d300a616b41e880550de2266c48789251276264c0b688a68de3257c4aa88130de11ae62e4841b1fbe1ae441746f18e523c9c01a836b040a1d747428d1c8d6f12846e284d101d20ada03fc07d0c8e1c8c17c828f09420b646a38491001e01fc7ef437980fa0de44b889890c921bc21bcc07d0c9229bc2508d831ace0b64556877f12aa1adc39483790aba16042c283f51e4e0a5c06a803506d6093419d875d067e2344460873d1027148c4a843f5801e026c4f7437986f2003c5098c3507e91ade699896e87eb12842688379001e0254793829707ea1adc1268d1c8de3360c47a42d9852a354208ac2fd1ad502266f98ae9077e27da03ec96105b201f43788115002a02240f085850b0215742508a2312b6256449e873118aa255c0e48b9512be0f44269843d013621fc592800910f61c6c70346f185b2045403e80890de2190438e89cb0f1510f620083ff087a122208ac96105b201f404481e10aba204c51183050e46256c13188d3111a220c4ac84a1189a04523afc88712ce19ec3af41158942255c41b85af0229204e04481e105b219046d28cb90f1616042de868504ae226410a8155030e13ec5bb42d980fa02240f0855d094219346c0895b12c2098c4698821111a0b644ab8af314490b66044807d154a36044b0864d03c2157461b881305ba0b643c54a2592a2256441b83d109a602045138913863624f216cc26304ae058c5df88d3102e1432131cc77127904561e884d30116003c489826280fb022408a878b05b22adc03e8dcb1972290a03ec4a101220bfc03e84d307e61c9a16cc1150f163c2a149c4a101220bfc391807d07e6134a03ecc2701220bfc5a9807c822b128456a808903c2160416c8a0f1f5a254404481e10b0a3f7c56a82930942160416c8a0f02290a4e250809105fe134c1498b5307ae06b400742d98b7a1a1444c8a2519420852149c2d705b21c441488293071e093412a8dd1001d2dde1158c7a87530ffc1d48db493c706042f7407f81aa12844f1809706f6014c19b810100fd289e584892e8de30c2461b43798942133c26883ab03861442044c4a101120a246268ae90e2a351c0cf800f1e4e035472a8a950b0a353401a882b040a34741aa83530826289c333408992a21bc418980890e6a202c2918ea916ee17242e5800f1e4e035454a8d4d06f2394c1fa8c351425394e06a8a950aba161474d8035067e406a6a1c37d00692dde37880890e6a350c5bb8eb9001d3446115818e96ef3aa437880890e6a202c18984a116ee0f5c729866d099e278c6884d43852e350a755c22d031d34461bc855d1a213aa604487351d3f1e2c5044d4389423c9c06a8a951d3e16146a180349d3f035454a84a11426364c61a8c9519a600d274dc7350e522dcc7fc4e538e6a202c5bb866d192a293c2ae8d1111e935a611783689a87081476f8d1d045e289a688c7351ad222fc5338ff89627024458940898112257a4f1c28f1a860bfc65f85811a99022674d80890e22278c06a8d11152a0cec72983f49d373a6c044c089157134463a389f90826344274dc4a11d1e1c526b3c28f1ace0bf46a385cb001e155406a809706fa2a5455e82d69d1f128414a8297001e106c74789d50e86116a747c4ff20222dfa378c6f11c1b1e2c65c46f18de216f434289f91c1a1d42280c5011dc92d3e5a7875a8a43148439e4a038832280a378ce8f14021bc2747c6871fd93a1e1bf8d769cab035438783f51caa144235bc0d5072200d4790833704e21ada742c33f16e539de4118c218fd200d20cfc3571842067c0074c2193fa2b743458c2088e711cc4b44e5588260d52513c69d15f6289a5bbc4a708362ddc7fb8ef51ea23712348c69117d138f62de828902fa40c271dc3051c291bc62de868708263bd410a8b771ea20f0c3784e378c860c0c2034e1585120d5467c82b1030a01c401249638b7a1a144b18e118bda01242f44e0d93fa07fc7728f570a03140419c4dff85fa30026f9c63b180537b61c1876c9bab09d43864ab995721d223f4c3830fd1208e6ea829701aa208a3f4c0d3185e00bc2c487e91bd3106c7e94dd58d9a081408685c91ba3106c3354c959baa2bea34bc77f0d2e32526dec28f05aa36f416d4dc98eba1d641b5869f18d1351e2e48d469b2700bc069850b0a2210e461a855b0676040c656841b040e003a6becf99127111ce23989709a971cb439889a69a7b3e5c4ab4c8d8e6209f4646424783062eac0dec1ef03d6091c0de4c038b7a300a68cc3031801343e17d8e8e9a0314d43c08ea899ff032c0834a3f8c9228fa670c5bd0cfa) (q (ReplayFast.packedGroup 6 0x19bc424417382e60c340f5447b88f62c9a4e2c5cb1a3619b4718891b128a31544c849b381ae160c0e9879d9a6600d206bc583093614ec28580d70246126c26840d78936160c29d850b014e0f1c06b801f0d4a2dfa06bc0251876035a1f5c3bd09361e7475285c30d8a274c7778a3107d6024a424c99d1242252c4c789a3132e27145d740a78936029c4d98848984309c47114849814e126c0748fca814f160c7928d5b0936029c6f8884909a1029e24d80a71d2122a645788b51182223c0a385f90b5e26344a288a91321029e2c18f251ab61e7429d8539093630846b38489014d359e01884191bad308609d8c209ab714ec69ec1d31a671b345db40a7800a126c2628403014e134268ec02f1046035a689c021003e229434e841b1f5d342e3228d5a999f371c1fd4cc982fa3322538ca710e31267e4cf891f068a2522656c11709ca388a0a3c14713310f661ec83b09943247c30f891a828f265448e89471f3e262a028cd1b093600cc20c8051001e199c0a3806f16ca3dca63bca4f0a12142c20980c7182a3e0a631c1851a2504ee3658419145e04ea62acd8716f619b42898663149e142c2098f82987714ec3468f62986b0b6c0c88ac69867199c10f86f8984f0bdc16a4c2584d205fc0f74b17951a00943a8822b0bd126c6180840692472644491870112191e76362876903a614ec3c746f1933e187c4c8460d8eee1e720e9c1d30b062e020d4c1a90c191bbe1448f2f06a6088419d46bb8d7628a20e9c49b03a6160c6ae849083a71bbc0e987730b0f1bc424d882305b200d409dc49b027507564418aa08277161c365841903aa14442e48fc881f704ec07d80ff09851bbe0e987790ee6160c0028b1713621c8c183891512be28d40548d55079637744ad89591252255c37788fc962f160c00281d30ef21dcc3bd849b146a070c3b3850b0a262fac58b895e97d716f47024b179b8e1c8c16e895912b624f44ab872d0b5e19bc3098885076613142018055199a2c5a310c62111092dfe24d8b271c5a342a5b9c00b001a0a6462249b18936342403a830517d60c144d880490e452c5e49e8c4912292c2e3658eea95270c0c8014a138d9230ea260c6c7098127b64f683ab147d236631b8e4a8b131b2433540518a22142407c805087c7078410083e30b120e0c75243e38402160c1f14541860a21e21f1c20103c227bc50983e30a8223624e6d027027523660f086290b86236450981e1040227bc01a820103c21b3c500800f139a2ecc6e24a1383c208044f784a901aa2a4c01a49ef870237e21f1c3e3006a07842e382010d9e2c5a1f1c20103c2170c00783e3146237e401a43e38d9e0f8c30348d98402333c0f0420183c2170c10040ad8b761c3c1ef83a909a61c8c0568014840308042c288d891eb1ca45b9875891b312840f082010c6a11ac46c8a3e88d711ac237860691b30f947af487b8cde255a3d7c59f0e390b06125824f0c1108060f085c303c20b0410089ef08321b1c46c8a011e961422160c1e1058218bc52382008d2f07fc34186648a83128476842c189420b02280c3e90b490b065bf81e10c6a080443d81e114020b047f4850114621ebc47a800f0d12106c01a86c91149140650088a71df508060f085c303c208043178b0b0a8214041008697052a07843178a310942284a53cc021186515060f082010c5e28042a086bd13da181c28883e31f91150610086970a0207843178a310252034c5098511052e003c1d58a78840308042a0870f03c2171c2e2800f01aa144423280330062140473d839093df10644f74b7f852a3b040f049ef8d8e28ba2a0ceb90a8123de23484651671156e0fd833a8a8314041008a0113de1c5447b800e840307842e181e116fe18a431b855b0a82128414a81e1171a284c01a82011d562a625bfc54116ef1e2c38e4a13971a364a2adca130942078431485410a02156c06a8331001e293c64a89e48ab7078431485410a0214442858439083632542ad8edf020632b40074a138a8214040f08a3101a6229c00784a9142528c651f8abd14621822509cb8d0a16144461a84390836156c0078103052e27fe0448cac8a8307842e185011d7227bc4ff89ef0e2a0cbc285854116ee003a4f7c4a91db514060f085010c5e1a5c3d784a11cd22c2c768869703c21ebc47a8c15001e03345008a76939b0f8c4e6450183c227bc5098501192a30a40f0850113de284c64a88f48a03078450985c30a01284e2508a131cd21c5414a8e8b099d23d647a89fd953200d229fcc9d12a9140629f89f913fa15044ea81ff0a012df6346875096ef27545bf4a3f8c1636c430349ef83c216ec25083790e2a0a5c7458c2493db11a42328606905f0f244fc41e183c2201c41745058f0a28fa160c0230a6627b20f0c82f0ade078425084cf017a0b041448715075a0a2438a8c4d1caa003a160c82f0ade078443d84a109a2133c2828473022a0f6c1eb808109420b644f7800f1efe2624793829701aa022c65682e104ea0dac04482c1067e207c40a88f391de23b647689608a0b12842b784cf06f20f5c28248ed91da23ca5a9c0891a3a37ea59acf9712b12ae63508b4e955b0cfc521c7290eba2bc45ff4a278e5235b2512c5bd03fe165433448ef84ea3642476c8ed11de07244754a239a7a25624f7c28f1a8e0b6400780d50f5e144420c8d4c9313) (ReplayFast.packedGroup 6 0xcec19a8125105528f61b583351473314449e4a3380ee2ef24f1c8c30049276e4af89138a362542163c09511a62084163893c8f8315e42d147a5989224f22b9c4511b7e0cda136c72917621cf421380e51c650766136855d146a02042b98fc70a262ef402a8913150207622b9ca33118909b6394849904da015426185130ae50e2e09584ce84db1e9462988d3102e257c0eccbbf122a0a8c1a2893c80f328243b987810c9a1c8c6c182fd03b201e41e5864d141221dc5ea874313c501e6326872305fa29bc6c18a090ee6276c24c807910ee13142818e910a9a2f544738009001601147c38a3507a238042ae8cb5071501e63268d8314de1c8c17e8a0913b601e450d83db0ee628d43c083d104da163c093838d078e0ef43e089f91f091f0651a855d14360f441c5426d8aba0f1c3b98cfb0b0a239c136838b92c2098c469888d0f821cc41c547c19292251441b8946871731444ac8957172a256a136ce8f13f21f040d6c089072101e6326872305fa29bc6c1807919f614ec671812b10fd01e63268d8314de1c8c17e83bd05ba28244ed849914722e241f68079003e153c5de8f7f10fe00bc1368e591aa102565f0893c80f30f1c51c8b891c02044c0e183bd0ee6009403c8d85012a013c01a81ad0e8e02241c540798932003c03c84c30e861e220d6c11301021dcc6c28095009e00d43a1845112c231e4639869f122620844698cb117c206b251cc0810ee61e0424c855d025621fc04d858f098600cc3a383911736258413188d314672084489c9131251156e14a855a93b719243bf871c83b3306c52c8b81008a025467d858f18d611bc0ec8e6493a71d343468bd2938f0614012497b8e26128c51e82ae873f0e7c4bd89870a2a25ba4e2c74b0e920d645e949bf84e23922297c52f00ea1d1c27289b3878e13224cfc7110e260ec24c6c58b099d242e26c880a9153120c1fe8b1b0b49217e006817517562c5401a83db1b692126177827b1b3d201e2dd862b0bcd1fde3a484410b551fa6231846f0b511f2624e89c6816f01dc1828e27016d1d9e3c0874b0e92152427246bb89322faa2c1c289056233e403b8e028ae7314c5788fc689831c4c0e644b18e2615e4258447b9b9a133a0adc15b0e261c445ec86090d92194c496803487bb252c6248920825f1d8c3b2812e8493133c269858b0b1a013c00780350d9a2c0a0d6c53b0a8a25042af894280233494002c011100e25740088573000a36e400281ac83cf06142f441ad802215cc60781ad006a04a4559400593b60014008857303ca11ec04c8034800b00443be83dd12b624a400885730eee39dc00284a108f61d9c20d808112be24f44ac827d0c32130401a86cd17e20dac55e824905e623f40f38b2d1371079e16e89ad05d2079c0458e2889831cb425080110ae6023c09180951dce0ba4285800f115e144c4608b7b0f26245457b895688f72acc00843dd894200442b989ce85e323f417888e2861719cc3e441ad9e86303a008c0110b0606b418581e107c63a9436284c119360f7423d87f687bb00441ee81e089830c2c2c1801103c23a9435d87e907c606b426087f79bb22fda260c5c31d4a11ec1c3841918521fdc26048239e8e2e8a3f4c011061607842c186c517651e764df8a3a8d3711b4267460d8186050c190444f9946113c66145e18ee2217c3b6458782b206d223dc5e11d490fae0618320811b0a1c0468c26827701644ce813b1319016661f8059121506b62c18011061607841f18df90da209345148bb30942170c0d68edf0cd618a464a843b0d3a1344285801f1b9d079636681e4861b0eac267430b92ba3ac4008895084cb004c12342599466060401241eb8b8618dc50941d38a463f120d4c6390351014609487708023096471680510d6a14f460a8d1b1fde160c24d8011001e0254268401183a6014400881eb04b21ad4716853d182a00d423f84191865096624d89d303d6160c02886b518ee00d20f5c58303a6014400886b5093600bc0f5853d1c5a30547f782651fea1be426784d107d23fc20f5c49b0b06142c411802f1e0106b601780331d4a170c51841739c6a1c620a3c0130161035e1f486f8802318c400840d1870a06b414882da814f099c7eb405180a215cc53a80a7008e337a053c49b00a215cc2988a4f1f9601442b98a7514be183424d853113a6293c05380d1076600d40078eef02363a942d283f700a215cc306849b0a62274c3f48a7502360d8c2d2847103a6297c0f589ab024628e428484c31aba01544738bbf135a02d438c830b115e22d444088c1102a227c0a389c50d3e194c7f982590dce267c7d840d18f7e0142053c02f0d9a347400785cb1a25014624d80a707960f1c06b858307d60a3403781730b0e0c3423d805101a23e52028c03518621b2c0288e2c88f7029c1e380d707d6160c0b98d3c861b0c3434e41738012126c29d869b02e50fae05380d7077a3e32186c22f045a2d8a0b9c06f0a76045c2728bdd027a33fc4ea40d78b06035c0e9849b02e637c426880950f3905ce2c180d7093614ec7b8850a8277188c48440d78b06035c24d813b1acd035e0e980a70796160c1f589ab078e0ef41d9849b01ae26cc3f4800f000a172c6ae847b003e07ac1868079099e2edc6d084c307a20fb434f815b0a2605cc4548ec6861b126c4d985831b8507ae4ce898f1346)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x127e2da8cd4893b127c24e800f0e1e0f2c685448f877a0fea225c5c507ca133c2bb83cf89a62e6c267438b9c2e39aa04bc0510932025a04dc0770a8e130a04bc5bb168622f41c5405187be025c38784a3094a003c4ae80510c5605f45538e81190617a416e80150d3e19b420084710dd640cc22586250127236c26e88fe80a30f7c2ed8097094a128c02884d5161e024a028c3df0bb6025c38784a3094a003c43e8639002a1284265805103620564300809b006204744548aca80a3025c26583df12ba1c3c25184a5001e21f431880510c72184425087130c1e39e434f8015001e176c0188099023a04a409188a9185e0f3c20e83fd08e2319418787191a3e22d44568919113e299c33686e1091d01461ef80970e1e128c252800f10fa176c2bc8aab1b5e06c43008051013521f66da860b034a0052049c57b006a1b2404940978bb60f7c26984cf025615dc04b80351cd2026c36489d88bb7176c7b5409790fa18e41ef809691df3b5401a409789a6025c267812b00160a340048823061e1bd243ec3df099e134c09585c308d5208e2dd862b08d711ac51f438b8716208a42fc71317ad08e62e186c5047236ba247c48f1341208e389828b1d16134a409c713097d1f8635987e08c67031c28740f1835618cc078477f92da146c4bc46ed952a10642c084a10a1203e436385c3185221bc37689d515f503c62e180f08edf162c2c683df035200d2345ce0b0ee1168617b8cbe8aa706445a745038c3a23f2270c77d0af21dba25dc013183511160a881b488831314214c443020a155a1d6c3d710bd0c0e398873312c2091e0028952847329f4335422d8602004c322818313622eac1238b19051a0efc0074225802633440488b4502422c02110ce2d085108063ac82430eb907ee01a857d1b71075e3208c37079632e466684030b42125c264870f175907062de86850e92179c22184e0833f24d449886131265055e477892882730b3c3b5846f0ed901ee5ea84bb1c89013622284be808b07ec026804480cf00cc1c8404583f604e40e0807b0ee6019c144835702ae03d402580450112067c1c8823909a1067e1ab807b033e07ec0ab804b008a0a242f882f91496283c15781d714dd07ee144807b094a2ba20cfc07b03821e040338289094a1c540fd819f0b76372a0fdc28900f6129438a81c10f02019c02685c31b95055e0ab807b001207043c0828906ae2ca4011801f0aa632b2026c13900f612940ab81c10ee61e04144835700de2d8c03c838d1e2220a41c8833b0066013468b419f80f60d5c24f806f16c606145ea84c282af01ec005800903821dcc100849b033d04e603d800905120d5c54e80470bba2ca203dc1c10ee6019c144835700f62b7409c8157056203d419d808916ea1964103800f03f6128c5cf41fb872208e409484a309a1055e0e0822102720f8c03d8add0ee6019c144835706060be40ab82b5174603d4010801f06762cfc10381fa82af0a241ab822d105206245fc833b14be27340068157024a00841c8866b00661072110c07b0d0a2b720fdc00f09461c5209cc07b15ba04e45468077058617942644139827201ec56e828906ae07ec110802500ee081c59442218382019c22284410a061a2c00a881310f907ee09c807b15ba0d5c144833b093212fc2618445135104e603d868d15b901ee0e0877f0ee61e04033828906ae1d0c6098b5b00f62f542a78a930a9a08840fd8015055e0ad409c800f05f212ec61d871500620eb4582407b9046054c110800f00f6040c11282b10b7e1c6c69185e680f7003c03d802505622ca4221871b120107061ab874d12f607040028c138a7608024bdc3570e9a309c14480091826089600f8103165107061ab874b0e9a111c613828916b608945ea80251046040c0a98b2880cf0a241ab8305196e0abc15883e300e2019c4e68221004a07043a584470e9907061448357060a0ac40388cb707c6019c4e682af02a608843b9897b187600bc4ea800f0b920094018877f0822198c36989d7038220a261dc28901b202241c88b74939b0a241ab8c3a92f71e041448357060a0ac40338d8f060a27346cd809107e625ec269487d85120d5c15782b110fa20a403b8c3b9c822fe2345c35706061a2c2c14c3387be18d45c08c3198d610f2613c35714a5274e3378bfc8f9f363c4e6809107e613522ffc2a5054203ac10e87ce88ab2b6435584550bfd27164e989c497c713d42138738841f0c8c5f1820f03e5306e243864b0801274e4fd89d2981f30dc320871d0e36167c2004bf78a8a130a598c68f16612fc62a2849697bb007c0ff8ab48c9319243904baf8f162d22324c7230c921e2a1d4c4c508862ef21d3c3df1b6a0ea41d38c410c16273c1298cf690bf004c180808f0116217c0074407850e101a5cdc4cd025628fa5cac46b147e04ac269438b850e0a2c5928e8b07152736182828716d632fc08f89cc96ff38643054b3f8e220d5479789a90cb20cea596c015080516a65588d39011e1afa09cc443056a3d1c25e855281ff168c2d480ff02712a1e543871889f309c408285c909f1259613881050b9217b427cc443074a13e401243b987722592581c55d17012bde00f855695e3170c5c64a758c5e2b7c3178a6f14e92ace7ed893894eb29d43178859180e2a0624c8a0c94eb29d43178d8f167d29d6524895494bf) (ReplayFast.packedGroup 6 0x31c144815b03db0be40d08ade82b716f4063868701e70d545a282890b7a081c0be80d597f63bb41c540c7818e1654342867d01aa03a63c584990e3a177c46140d580ee151c5de40c78d0a004433e866d0c82346406387228197068439140c79c260b7417c8a3912c2257c02980c70196146c4a940cb8cf603ca063c97712d1014e64f8af4802300442de8899180e0efc0744011862e004400280c70196250c0298894819707b424d8595195e0014008867d018e014c78a80d509be3c6a029c68903da38b402980110d0e1a142de8bef0196056c0bb81a502c2196c7a440cb8d1200440f680cb1c5a126c7be859483db031c16081ed1ed60c5e34280c7000a19f4029878b14a907b616080530d0a19f4063801103da00145d780051e3507b616080530d0a1a243438bef062e07b46c189a283db00144b0866d0d0a00440028221018e19f47d488bf14ce1a1c3448bef037e17c42de86ed1296004c21e8c4f126e0bec6d58a1303d910f62ae84a11b860f7650985d2862f1bb449042c1818e004477e80c70e2e176c34386890d0a014c00280c7112a2fbc33e801319060f7c363843c80a70014342867d018e00443448053062e410c2c98ec51de6088433686a10c323ef439d8bed117e299c3ac859712a9014e002867d018e004416089a1133a252448f80530032190c63b42c18b2a0b0435281e112b90b0634482c1062f126c716849685830014342867d018e0044344866d03c225b44d189a51296265c4c28f1b124223c425086a10a46017c1a288f5144e1eb41ee855d06d624dc16e83170aaa35dc00742219a96311c4a640f3927e25ac4b88887125625a46a5827d1571031e06386891e9600142ca86850cfa12842b7850b01e61e1c2d3414b894215bc4e740d598522372065c49b08360f1411040c78d123d2c2ca80c70952032c54840c78d123d2c2de80c7001e129c527841b1fba07340f0862905821622063c0d50d123d2c00885950d0e16f44d480c719be0784314815b0e2a141c0a586c71ca22f6206ac4a101a9052e01a8e470b1103563448f4b15210046008814b07c5004606a856f12ba052c437800501aa15742ca866d0b7a004443e8a431a4921f6066833f0dd621f409689ff140600d42508a9f13e927fe096833f13fe02241e149ff89f60cb433582551fbd00462ca80d5019a0dac008887d867e0ce41028fde802319f406a855d000a21bc0a589510cda0044756872917fe22fc5338cb080231574008872917fe22fc53387590d3e320a0a5c595019a1a240a5486f8d0a16540668689130e268c26c896f0297126c716850f0836196c4fb833b1d66052a06ac595019a03543758105178103562ca80cd10fa27dc34486851e5a03540078271020612a44ff43c3952a00d206acf2d1402106428880f901aa00941e1800e8ba700d43638dac895b1c1c3818739095a174a11cc5c310de08e265bc71105ae05746824caf80e614f426147f980ea3cfa30bc2750b5e0b7c30b8cd8832b185c0cb87f9103e222c46881cf0ff6065422a8fe4969b2d345084c3d99ca0d644fd8cba86bf0d7c61e4cad84ea05b46964ca78c6a2ac460d8c95811639a2568cad10541304e31a8b49157e13ac3b98c128aa718d41ef8abf0c161a7c2a94a5787be02b459b89c118351bb66c681e114ae1bb40f5803498ef01e45bb4c6b80ea1b6a170c2e11251295e250808f14ad306e60d8abe98cb299c04a4b7f8e220a2c5bf4c55800a2582628c10104560ab41b04c4984a206ea620c035011e1352525c06714be292a61fc6b5187715e43b44c3180ce292a616c087128d27ce4e087130e1e1d6c103869f1496019c4f94c29810e238240cc71d10321c82613c53f12a12ee64e08e47149528b672f83e71671077e3218d8303be0fd6251800d00162b4c1eb82fd099e134c09583f483bf2b545dc81de85c30b8448a41df945a01e442b81e10c86360c52d8ad30b7a1a1412b85e703be24641e48e0117592ee62de8bb8941328243b989609773190c480800f02ee095a528c1a514a128b62dd83df193628b44e08c1a96ff0a1c1468e8b16fd074e4af8c4712a2074c4aa4ba38e962f445d14887910e25c2466c8cd0a8a2ee45fb4c1b8c6a0f7c4e7846f079d304e5a4863507be1e2c3b1872309aa3a24730808f06111a4631e869096ff2dfc303476798e233a41388766977736ec6db8bbb00692f5e0388d52975b30c421e84cf09aa00c470d4bab8c822d541ef8c8308c610f25d1c749195e1d2a5b1c5c1030d2d6e13586f896a701c417b82b080d701ac0074b058afa2c124e3c9c7055d2d164e08b8c967f16f433e8ca6960b15fc01a49f596a602240af89f496030b2c234866495af081c2de85e715260b2c68148cf81ee30ba14bc5bd05b22ba46608297119d1f3e14382ff197e366c56b87ce95f71e0464947d593822d0a370c7d50e711a8e30986a31a421b82033c03100cd2b2e144833a95271c3c53bc66508d219a2537c6c71859292e38784a3094228fe332866b087610724e6c70f06aa0aa41d449b18886131242ac37b10a925ee0188033071d240614b8d64917b22f44aa429f853e12e245ec9511b0232721c5c33b066a04941c841cd8716130c0e68f7a915316ec58c8e1f0bd11296252810d001e06ec818487d894e29da375c20720311806356836f0eb5132e28b87d517f9)) (q (ReplayFast.packedGroup 6 0x12222b3c72f0d4e159c5cb48b385ba12646848bbd1a1a26b4148806886bb18d455f870f194d05ee5ea835d02f5174e2e085d282f7153c5ea8a8d030a05ec15a8711180e0f142f6417b97aa06142a78a8d097a17b40bd85d290fb0f7c43e489980461a646d4487d939e16ec3158b9490472ac40478823099d06be0d78cfc90df1da43b5838118dd0e1e582838690ab22541f1893c907b126473a48259696366414647e9971a27041038c3118d11dee148855489d7170c7af447d8a3e1ee207fc2551ea902ae412877b0af21c84275803108fa2c3c3f480ab01fd13ae2bc84eb0ef61db47758e5f1c3920963bd8c3a9037170c1478b9f15321f24681820711ee353401a8eaf17bd1eb6637811310e91e961808c6a875b0f5c1ed8013075a02cc05a8a65026a05d458a8034891f0f5c24745f98af634ba120c5fd048217e239fc2f70a311c6e13a816d032a213c245861682930f5c1de8148857b0af442747179c2e3162381c51f18151bfe7e48f388dfb1df45e18b050ed11bd62bb8b808ddb2ce478382d10b8a183a2d1cb1b0b451ade35284d28d571a9426984cf011e325423546a58e1e26f44e046a38d46048c0f646a39f6a048c005467b84d21bfa32dcad90d5620f2324ca7305a518a617182750ff50a762d788811182213c550829d0e7518063c08b488bd70a1c54045e58b8618d42508c1a8bbf18ec52344898796332c2448acf0bde008c5b145d38b7e003a2dcc57914f637345c445a199ca26fc638459985fa19220ecc8570526357c17081d88b2f34ac57444a582ce12940e545938c961bf22c4c731127915564e08d9b19a2069c67b43a7954a00545a48b550c6a0f7c56f83ff175a0e9c2cf8b888a0f06045e944b18af6023c55544a9908a30e44f444a785f60892152c27b00b60a92252c7030e0e1c2c679415b8eee056c6db8b050ed91246498861f126911de1de84be88eb17142e38f7e87770eec25c4471825639e2230c7730ed509260028248858f0ae4163444b8b5e1a8a0e6c7c90399027e38b809e887b301c37a4389894610f20b0c7c902c108e6362823886c71cc4300429989462fca148c29116250a364e08f8684670a1c5a942138946112a101c9c1092107ee147885481bb0a1c2d040d98d8a2d1a037c9b71a55003e037800e8193032400740cf819e003a032c065001d013e027800e8097012c0074047808e003a01bc037001d002e00580d88013002406e41ed801203620d0c9db12a505a614381550b4202441c28c6f09a1055638981551382034463782d5161a397a0aac1550122126475b4155986e2572086c4d509a616342c58bb881d31a144af40d580e6151c58340cb93ee2ba2063c0110117190c01cc49d17d500462ca80110072151c44840538eb23efc78e40398cfa1a142ca808b01d20046342895f018e24540298039011619f44a8895912b60044342867d0cda16f4043810d01960352098cd9509710356694801501a90436245848d173e250206ac6a10c8234a470988e312a6017c28d8df514c22314238885d1a92100a029c08b12c100e633e808b0d0a031c00885950cda043409883b312b6014c4af89151c2625844ac86a112a6254447e8929030e276c6fa861b06e609d40cb82df16e21abc53088c50b6e16d40a6885d10421e5425c80391ae5014e33e8685018e022c4af8595021a19b4008805302620efc4fb85e51c2616f44808715001e05a4103833f01a904c633e8685018e022c2ca866d0022043402985bd0c8233042f5815502a604c44af8e130e2a05a419f8a4b17f505a639d88bf14ce27cc4b0413186d6233c51e405380a62de2086c3cb186e32e4184881b0f15014e4b0895f1f7a28e470989170e76014c4bb88bf0d423192045c67d12b6256404580cb8c3623f2045c28d021a190433e80c70e460c244ad80cb0d0a24544af8fbd0cda00440f6839f03420b744aa85bd177e22cc56881630bd622fc41288c7113e1e9402a83630aa216540fd82130d3e19b400881a1077e232443988bf104a2efc3d280550b2a037c34385bd006600bc119841d177219ac38a81f10406093412482990ee20fb4045893d0aba02c43828c61026204442cc88fd02d2319a109cbbf1f7a2b440b1866d0f4a01544ad80df17da24f4371847708ea084c4f387bd101207ec11987e50e0a318408889c883f706ec63781fb0ee20e242dc82c1823e041a0fdc6cb0caa00d46e1871305810436320810c830f254c2468950821b0a3406580c70b7a118408685eb077e129438a410d8d12165433e85e5030e043436583db199e28ba086c009001a043401a8eeb03f5118606385bd052a1adc4fb443d98de133a1c3cded00690a360f680cb1a52309a0fdc0c5185d07b632086ba834322cc7de873e82b736dc1c381fa81971dec65c40c7818e032c258815a82c3151c0e6415b9a323694065828b051a003c1448287018e1a1c33e801502b619041df84028273238c47e82e51251032e06386870b7a38dc38a81ed01960d5409c89c10b7a05f471e8c691dda06ea09cc6cd0d96195401a83830669032e0f685bd1c6e031c06581a10e361a1c00885bd0e2a04e46ce8161062e1dac3b4866b025a391a18bc9c10e2905862de87150d9a19540dd89c102fa0582065c0c709d616f40658da1184d0b060b089c082b7122423082cf1cd9032e18280ca818f) (ReplayFast.packedGroup 6 0x25c4001842582e2039c212823b0286214440241719182361c337872d068a1cf421987f1104e09dc3d087bd073e1f7c3f78809109e05c411d80430d851b761f588c11b0e19bc39683450e7a10cc3f88827102a09dc5ab844f0f7a1f6440087ef047618bc15182ed02e20004361c1431bbd18be460872d16ae0d1439e8d87104e09dc257805b109e030c088862e87d723043968345023a1cf42898d87086619b43f88827102a09dc14d8bb5054e0b7417780ed18fe1e843de87b90fbe1f4c40481e3095e016c427862f06d60dbc4be8f0d09fe34ac5f289df13350dbe1b783710fb60faa317c70515ca18bc3ed457d91821cb41a2806d023a1b5439e8d8708661fc4413881504ee139c444851f0efe25c43d087bd0f721f4c404800303422ed415382ef03c50686460872d068a1cf428f8d870866209c13b87b30af90476460872d068a1cd4002873d023a06822bfc7e50e09047608e895b11821cb41a2811d102a0014270857f04ee361c52082a300aa058c33786c284771cb41a28277063e109411d87e48d871d044ab457f8e5a0d1439e85131b0e1cd414d8c7f05de256c0d088e30cde22cc4ab457d873e213a270c06d12b912064b5866f12cd047608e88c10e5a0d146c3866d0dee1df44138277109e16b435a866503e2120436e831c890309dc1a2872d104e1bdc3be88c11b0e19b435a873d000a1c9c39a81a10a2615f42bf8f0f05961f2425f411d91821cb41a2873d0a261bdc3be8005104e1cd413b81a112a613b418f857914f60dac3e085a709c2120408e86c28fdb16f435a86648f6713b465e814308491bde00288c10e5a0d1439a86f712e6237439e47278cce07c45b3831c8def23041a2831314ba25521cfc21b0fda005a01bc6f7006e23041a2839f12fa22244b8439f8dee230439a80ab073d1bde01b8c548ba316f46d041d383e205645c9831c80db00dc460872d068a1cd44b08c550e7a02ac46e8954806f00dc40a88c112b6361c337866d12ae16f403682dd1802021a036c29b1482058c2f486431f8100de01b806d0bbe255a036c0370f0a205454d88fd0dee228201bc95503a600dc0368163167d01b60e980370c760d1440a8af3176900de4ab88c1068a0c4c52e895311821cb41a2873d0a2601b440a827709361ecc4608d870cda1cb41a2873d0a2613fc036849b042e10cc606831314ba209c13b81670ba21ef43d088090fbe1c9405c850b0aba1c9c4948d5d006e030c013837103e61c12393c36d191a1c1402187e50c5f009c06141d38e6a1d5474f801880db291c0f08755102a23041a2873504ee0a6c18981d312a2292c7cf895b0c5e1e1439382dd0546228402f88fd00da238a525c1e10be22054460834512ae2da42dd8d870cda17a40b18a8b1769291e460873503422dea1cfc39f16f5141602a82a702c616f4708406d8a0a256c337806c802f174400b474187961314264870f0a261d042f64a438a3e2a1a51ec9c11a4d23561438d9b11aa32fa518ce2d09fa11440e18a34942b0ef45a584c4942705fc14382b3188a003a501cfc9067527fe3898d3513810ff63e48e9910ee13144618015001e00941eb83fc93e716cc140c2811021006e00d87488c67280408281010c66106c79c49b780d213124d4c00d0b96252218ac22b0629252e5008fc90a1e411c244485589b623b2425c0f3129603cc370d02912c118865d886e1117e20e4278866f176222fc53388c510ba1d643ae82010d4e04444e4884b0c42108c1da840a8c43188425c803b1a6d0d7670983e3044103ce320835d01e630dc18485bd136e306c1ef8b37138111b632082c7802216f44d440f38c8221545bb864115be11b42de835d002a258407983df0c16326c60784d503221a7c04082c7125103ce320835d002a272c56f85bd01e5272e24183c9080511b62de80110c8217a42f3818502fa27cc1e48025077e019c236835501922dd2236c35d10aa16f400886410bd2179c0c2817d13e600544e5866508da118c20049f383c20b2c10a49cb927a0784709896114fa38240e88139138b28e447e892912b2327c654435d8c8216f41ae8541002207842f485e707920efc71d894912322d9401982ca86bb26dc42a835c937f0fb4058435d8b7a190465c878b06ba0f7c25886c71d0526de2de8641002207844d4c9b70bd1215632089a910aa26f62de82570d0a26de43285e7160219a242ac9a91a0221524d4c641008a272c022864108ff16f412b86851232179c16583c9077e00cc5b28948887f0a3c6aa840311ce11fc2b981fb1a8507560ea89d287fb10fc1fe41d583aa23124cbc61711151d063368740930b01a42614943973e0a3c62287c9040e2524549894292ef04940f64917922e24f24a5c541074d2526332866908d210724a1ca791201250605e893d0156245e7e089609203353419a40af8c820f2c39180af1aa923de00782b091e3181c1f384d10ee204a45184475957e29645c084750b3a2ef20d7c70f1382181c0d7860891bb254c28b895e816f0c1405b8c6a8bef0a3c6a3849b173e35747968fc903f6143c2fb803518ea2e92467c28f012232fc6828cb7040e35345868a2b08ce19aa465c7811389232625184cf09a615ec465406b80d63ce2244c4890112142c2878467006912260698a1488bf239c2b941e380c600040f143ff8796190420183ff08be))) (q (q (ReplayFast.packedGroup 6 0x11861b58460854305b413a82df0542218440a8679032918261478c4509321f847c88d5d07b6080c783858f005e0df4304462189320b6230bc6a71391154e2e185528c1f1264536460d86e633aa008c5bd0022250a0efc1df10ae02bc0794609824e36f2301c99f13ed0b961728a108be734e45c08a590c621af45cd418585f2061467345e39a563c1c68244618d3e1a8423089608a5f2be408e852e87ff1b942c740af80f2215c3f583ff015e00522e9ce4f07fd08263228208863f1914448820984122a3418f407b80f61f22089c58b022517160118af68b6f0a1c39f45b586023a722d4c7431e1227520fbcf3303ed02be05783fe8aff01d41808e2b1a110f662e283d8837f1c4c0df457d856e02c2282c0770ba61d5c01244fd8e1e33c43e444ed8306191464244e38c7a3212270c12b164912d65d08c970ee20b6c17a8603036d12be2df85c114c912761aa8088841b03bc106412d825a126c453841b0b9224b471681ff1dca08bc37240a98152131223fce3516dd04b6069812d164e27dc1c68450825b27dc24d812d025613f423f892c891309d47bb447f81a60cdc2288413185e18cc012447d89360f140654471840e40b2231cd2b02f205fc17b842b1a09116624d8488889f185c40f439f873e262a136c867118a234c27884ef189e09b2219c90703922412213cd03087226a2212ce1717790b4e72f82d2881b19ac2338a3e87bb18e42e183dc87d718941e9c61d1329083e35184d2807f16a41ef88591966134a016c82704fa2744627836d06361d3c3fd8459191e00b401f8809041d0e7e28d848d0e5219bc310411d980e1c4c03a811c872f0f7c31c86a5139d0e1e31c83df0d550dbe3b587691dbe31ba148c2fb05210d162df8ba08643060c27185ee863f32140c08bd485c713bc278821d084e039407042a78e1e17042df89b6854718ac2dd83df157e182c1fd8b1902a2118c4e083ce84770e5c6404225805e00c4480838a8437380445241eb8c6e170c36281eb0c1206942e186c5138231bc478421193820f7c41142098796127446141e78efa1bf45e186c1070d078e24e8496834306fc0d041d385ea1dec14889c10449072e6bf8d2a837f36240ba87c8834301d46c4817f1cc5064e69583bd1025048624c8cd716d6048407d41778d7e320a099c2ed026505c612b847f12c608220b0c22317a5050e04c8e78823b0ef426240e78b860f9430784cf08e2134a061c5bd03cd01b600784c280c72b340c98ac708ae0f4a02bc0251c2e2aa2021c5e70bd20f340bb818102c20092013c64d18ed005e20d89f6800704744b088c10e5a000c0df802716ae005a001c4e111821cb41a2873d102a0a6c63f80190006018a013c4e111821cb41a2806d0e7a144c413881504ee06fc00b80e7180a0c7c16e82ef171e0dac47185f312a1005e4608d870e5a0d1439e8433002e086c41382770f420e7c3ef884f00860dc402b802700021832021c8c10e5a0d1439e8017104e1c14572814309da009e00b88c11b0e086c39683450e7a10cc3de88090f421f7c41382770e4a010c0618027022215fa031cc050e5a09dc00b88c1068a1cf46c38433073e213c10d8591102a0a8c25780570419000e00b88c11b0e086c39683450e7a10cc00188150bc60bb460280e080af005c4608d8704361cb41a2873d0866068423e403d9f6a135a00bc81504ee0d14153800311821cb46c3873d086603b402b85cd01c2205413b8345054e2304396873d096a205413b8345054e1cb441388c11b0e084419080b9007a015c336817100aa2ed416e829b00c60b8c177884f18fe16b449489510c7e005c2f485e702ee0f146958f390856238a031c06d12da05c44608d870cda015c2de8b8a807b015c40a8277068a0a9c460872d0e7a03b42898d8700aa2ed4001806d104e12bc01e81cb04221034190811109da030c3ee87d100c60bbc54b89788397173445c40a39e0e3ce202bc81504ee0d1415388c10e5a1cf40768bb500ae12bc01e81cb0146018a0e5c8c10e5a0d1439e8d870866047441382770f9a1f4c3ec87a1042e0844206899306420dc427680c280af205413b8345054e2304396873d01da361c2198bb500da213c0e582ef00ae263c36f8ffe83971cb413b884f1182361c40a8345054e1cf4076843302e22ed4001811d00da209c14d81cb131e264c0708f610422103463f80f10642262c01d85b70b6a1e6c3cf87df0fa620241b7888900c5072e460872d068a1cf40768d870866209c13b821703961e843de87df0fa620240f187250a3618ba0b8c00312b5005e38787130f9205dc0e98ebc8007209c40a88c10e5a0d1413b8d870e7a1fc4219817109560fac28f8003176a0a9c3d087bd0fa6202405181e280070fac41388c1068a047436a872d0fe21cf46c384330a3e1ef4404823b09da1fbc13b884f002e000c4b043eb82e212ac460872d068a047439e8d8708661fc440a829b089e0fac0df82ed112a30142c8820c87d7113c1f588c11b0e19bc39683450e7a1fc44138424889f23040368d870cda19bc39683450e7a144c0b884ab102a09dc4bc898f0a0a2a5a0b8c8c100da1b0c08e86d512da113c40087d90e5a2d5c4d2857d068a1cf46c38827102a09dc0018171054e12bc02d862f109e0dbc18f46c38afa230408e86d51b0e19bc39687f1068a1cf441383eb0dba) (ReplayFast.packedGroup 6 0x107c3dc40f3808600dc4a8829b01e604c66ff85d3186d03ce494814b018e2584021813101e5052e16e82df180223f2098c03707962542079c03712a212644948275000a254c395873512aa237414d84bf098a16f430785c500aa111c503852106f23ef2063c73500861d54706902880870a6c39a80ab12c202b402180bd205237fc043893d01e60042021c0ab12c2256405687291252010c47e82df018e1b542ef89570b5e0a841a5871a818f24a402188fd05be25640cb827501562584056872905361cd48148c9f010e2d3c49e836b01e6031c2de810d0f922cbc06584c1078a151c70b85ed03fe3f843328afd001504361038bfb14f226a2021c0ad0156258439a8a9b2052190c06385bd008503ce23e87be815b00dc4a8409d840a3f8a02fc785103100de255803700be052c4a9405f8e6a00dc05580ad0bbe12ac08680f312c2360432084e70a360fd404e803701561cd4255835d015a19042ef80f3021a146c6c08915091a30dc16e88c5117e217440b815704ea2044471850d0b5a017c0984157806e02ac05685df095603cc56a8928813b3f1c5d880cb0cda0272056c037017a00dc05580ad127a25840dc8087015a06e401b84ab0296254c39a80ab021a3ef444488bf14ce231440b835d033e02ac4b08397070e23642ae815718ad06e601b84ab0e6a02ac48a810d954a212a056c037017a1cd425580370156258408680ad2051067e56a8d8111e62622056c64d015a2d241ef83870d6e0e5c46c82130d4a070c2cf85770af627dc38a8c1f006a345453c8088828b06e40dd8c4904a631a2086c735095600dc056810d0c6a0f7c2e18a570e462afc30583090d8e12c46d8410d8e6a00dc05586e0815b02ac55280bd109500de12d895b12aa136c01b88e2813b2b5c4e04037828a00dc056809d000a254c4aa89591252067c2d7810c833f0c146a74145828a02b401b8955193a36342364145815a25644aa8037000a254c04e80ad028a096c4ab872b0a4612ac2d782930c9a0b1c13a827b033e24d40ea888502c61bcc12e83070026037c0de8d750db50b1e01b800512a61cac24689550a4623ec3574293813a00dc0028953091a2554291895b0b5e1cac33781d509121aba12dcbc5006d0516056809d006e00144a989551222247432b891b021a2f1448f410d8e56123429189d30cde184c0ea88c5118e1abc4428145111a227c11a827f076a0edc0038795089621344e485610816132a056c0ad03d600da056c037013a02b400a863516920f7c3bc8bac815b00dc25585410c6a2a0c1c380ac813b027401b8c6d006e181404e40b3945a0f9c4e086ed09ad027601b8bc5006e02cc04e800512a625542558ad5021a0be46cb816302ab256c4ab81d512b1043601b800512a625544ad895712b2245447e816d03a902ce01b8c9305fe1c8c0488d81119e2c4405983f3021a1d8c26a409d9a5200dc04e8dff08d9027601b84ab154a0be45538155068a178a01bc4ab013a00dc1648c26832b157c53388390eba08046c584f102222baa04ec09d006e1cd412d81950f16324a12dc735175d06564aa8735095603cc42a409d95aa00de4aa803704b6027432384ab03c20654163895516121cd40ca8c37006e0c244aa825b013a1b544b084ab03c2254c2af835d052624f46298a3912b209f446988e311fa208417242938b9a157c246852305120a4c46888c110762ec41718888852737244e08ae8832b255401b825b0a7e027432386d512c212ac0f089530e6a0d746c7895912ae16bc2468915032a2224462870d04ea24a20cac5af069624a447e827505be05b44278194813b258425581e112a6157c39a835d0a4603cc4258989022a09d4149809d12b610cc16f839f0d42065c5b888f50eb22d3c33a8673069a235c1b983751912319c52242938e6a215212dc6350e6a0f7c12d8bae806f12ac01b83e312a6123430085f70e6a0d742f2829311a6256449489570b5e3752149c5e512aa2584255803707c6254c2af87351ff20a4c64e45e589560e1c61340378c0225544b0873509560d7449e803711a219742af89530bca078232ecc5312c118066c08955154a34fa2fbcd8d0a7d11b6002846c810302ac4b084cf09a615740408b830ec112f64af878110ae180452d86410c9a12f457c8afb12b6255c0558961122a23f43c0872105ba05b44948959032e09d4562888b102a2d0467444bd92be12f432e8a5b0c9a232c4a044bd8f021c8452d864d0ece0c22238c0cf066d068e0d18470887f0a3c3238adf0b32005424c8609087e351c2fb8d5d097a3c1c37f46df8dbe175a3bfc0150ef730cc5c08b550c6a1eba1e1cfc903f60f0a3b4c5af132e2d423abc067147d113e13a844f1421052e0a581e08e832b6c36142c79b4a0b1a39fc4151a091c9e20e86668b0f092c2c343a7874e1c8c6668baa815b02b4609472587be1de40558b891d1a30cc3b181a900291c160a881b68dfb0dfc63446f7800a0e041028b990cce10e42ab445b8b7e0e942f3428b851634d222cc0f70d45005e24d853b1ab2033422d801708b11b966488c79129d1b765c083df0b0a11aa2adc54d17aa14ec4fc8ca50ab51b0e1e582a717150bb62a68bd50a7607f44d4412385da048a35ec70f09851a9e34f8ac88c671f24261462f80260c042bf8bd70f49048e311816d14e102d608d81230169)) (q (ReplayFast.packedGroup 6 0x3dec4ea8d59064a199a0c5c24d011227ec33340c78022019c3e48f5f0b86032c4fb805f002e04b40c5838d018d062e4fb87c9002201a40c58f390b8a04a40c781ac825b257c02180bd022903ce008838d0115017e24c8289188a004416c8b8d1722287479c812900be022c07981ff064a2ca2079cacb0cce38841aa408b93d620aa02fc66115960d5421c8437098d005e0088005025a0e4400b824d15960d542098bca802f126c16c801712be04b40028011072220ac079850f0836032c7af818b0b86022c021805f0229022e24d82d9002e0014008808a81e7001424d82d9002e00442988e2d1fde3d7c4fa85c304e231cc27d8a35056e022e045830916d9004614781fb0022126c0968c451aba0f0a008c1d100220dfc14780f305fa0b540fd8e870f9202ac6228fb51efe2b0c22084c283a3004408681fa81e700440fd80f3021b1dcc61e40f383f604343e480f300220dfc055828f0b8a080c082818f03a21ff435181f70679080e1bf828f06822b0c07c86a305b607de1258a0d036d0436079801106fe02ac0fd828f068a04320c7c10506d104365fd85cb040e28da079c01106fe0a3c21580f30dfa2fec617820713d603dc75787fd1ad20432079c1fb00220a3c622842b06fe02ac3e4818b141a2ba450780f283171f244c240118022257c0c7820303f60a3c022885715aa062c0a383590d1a07fc11881f704dd080e008895f03f60114057418f83f60a3c0c784991441063e0fd801112be01e410181fb051e00444af8345008a0a846888b7d031d0a862e582a0840707ec147815d1b41073624c828f188a0b64783401183f60a3c0088735039a1e2c6498c4509323e4416c8ab707b6080c079837d0b1d07360fd80110c1106161aa858282fb0c9c79c4011802207ec03fc28f150100460fd873500fe37fc00881fb05f2061470b81cd02fa33e41e68876830b0a3c011818480ff07ec021807f12362b5424c8a0e80ff07ec4b0807f0f0a2cd418dc8d908421dfa03fc5cd03f61cd44b08721156e1c7416e82fd122a184447e804302da29244ad866f07720cfc18d87c910362fec375807f12ed0c6e1478a0c83f707ec056c0ad12bd07ee0228ad507c607ec32089bc83f7052439a84bd008a215c56a83e3063607ec5cf82d90b92080c7838f9107b61034017837d019e36f2206c735097a00d42c787731b6d07ee42b83791382081c1198d4d084e07ec21586d286371a344fd818f087e1c3c4e084a3040e0a845fd8d4d06820b441ed84d50636103221fc9fb13aa0a3c5cf82d90867172432c80c9067510ae3b9801a829318d446c8a56828f2f540ea40fb829227dc03482b7028e3ce408d80fa8853334c3348665071611a4480441f9c1e1db2119c5cb1af500b617b828709ca08cc4e34001954609f40168001191d101e2e085bb095e10ac17b873e87ef037472f80910b162c32120c2410d622b221fac0751e050f1661e874307890fa63a883c595c607fc5ea41b98d6a1dd40dc876a876f09ec3cc43b18f7621b211fc23f15d50a6614c82b6873f0dcc698403d8b961724330846708ca00f456543799382081c549435d868239741028c6e868b153c2ad431b88de2bf42c74315850e170c57889c10362081c5378900860f07fc5e942ff832228ea0a5c14b19a107563e4847703a90b0e034800f0621066e3e4847700d903d617b8a9d01ea0b0a042c9f11291020e18d80850106066a172c07513650b8e3e48a8f00d90b262d7865b095108b667b8cd0831b19140c1818d080e08b2132cb050f1d094e180864504c900e6322803883f70a3c127825303f60cd422c82da858f25d4002899285430a548184297926e24ac26e88de852729441ef828d9382135a133c95112be00dc2ed425d8932381212dc8e7062a0cea0f4c62b0b760f7c4e080991e0e0efc4f683b083c719a43328afd08d236c20eac7c9097e130c1e38f8a80db1f240364017987a14ec00b89f71295067e28e819e802f14ec00b874509fd06f61438a0c8377278450f41b987060e0401a86c10cfe287c2338667064a1d2a0cfc72b10ce23145f1418d895e3a820c0c63d0796121c0b78403030200520b7c63d0796121c70b81e31659055e4fc8c7b0a0e095a0aac4a702970a444e040f388be130c07984c4818f00d42c784d110fe070c26184c508520222045c3f513ee193438e878b0b32022c16c814b167a019c1c680351c72099c10281550c9a063425981e90df20fc41fb828d09890066021829b006e1cd44aa895100ba2f1432389610932031c00c8d8107ea07640ab851311ba21dc2618ce305b20a347bd8fdf07d2305472d4019806e254402e8043018e24a424c8bc50031055e14d803712a2031c494827509321cd45e28b6d05ba2584394830907ea07644fb82d902960dac033838d0a4a00d446082050e7a0cfc0aaca0301120ffc7da84d08297126422f84c3098a28c4079c4430aae03e450b40c7806e25445e2873516da0a6c2cc82ff112a10fc49e4019808625644b08019127a1ca447e805d0daa00dc4a8829b01e6255c150834b018d03ce31d8296818f0b7c2d7871a80bb256402189550e6a256c0638961000a254c46e872b01e6255c0aa89d30b5e19bc309888502de059c0b688c5076623f440b89530e561cd44aa88dd006e254456a8ad31b0224a416e88e304ea01743578cbd0c1e) (q (ReplayFast.packedGroup 6 0x215c4af804500322452022c04512a2011c64e804a808b2a94023805f002224f424c80ad008a24a409c80810092215c5e28961044228e405b8d47189a01b450e8e2d098a1a0c11380bd11a6208405c8958817b191c008893d18a62f842ae869f01ae2e2205cc27d142223f205bc011147208844b0893d125209f409c804b12a6157c4ac8c53169a23f2022c0ad154a0112056c64117d5012602380490103301c61583d709c2286a024c499189a066c00d8c45143a131405680b70b8a30840028049010102de0088c17165102b6008893d008e2a9409c805f0b4214ec3b986e5138a2582055c12f13d5011e182804701561c843b98075060a1c8c00d80b7002204741fc8519056636cc26440ab808e2be43b980ac808f36946c08011127a2584398801b060a017c0258af90f9e011c3c589291472256c297827d03c2254c2af8c5311a2209c41d80a913aa02e428a848d09de323420285ad042a198c334846f185602aa05cc75f12d102ae0f8882914160c72054c01f00e20d7a040c01b16ed017e00d85410c6a29d41d3404b80362552023c01b10ae2db2022c1bd141d010e00d80111745006e25e803712a202f400d803900362a94008893d097a1cb4055804315aa275c31b892914722efc16e871d09320f7c23a869f0101006e00d84bd0e6a02ac4b0804510f240a2022c045199a006c25e8735015625843bd9028808b02ac0088916808712f439a80ab0086045200dc4bd03ae20f40218914802f329c39240118022005c25e40118022257c00bc037002e2542008c01707c6254c05489610e5e004449480471382006c0228857009622f405c88d301ce1c547af827301fe2a6402f40ff87c601144a989610e5e061c4ac870d0b5e03ce0ef895681cf254c39785ad122a09d40c3870c8173270465887590b862a6434f8f5f036a39fa054c77310de2c2c20f404b8aba02a402589608153005c1f1804d12a5017e0da80e680972ecc3b98b0b0ed9006e02389fb13aa02a418b89d50096006c07c89fb10ae1c4c02f86550672095458580ff0caa005c1f186d307fe04b202fc9f70022011c4fd80170096006c45e89d501f202e4054886f1cfe017a05cc5871d2a0ce202fc857002e1a141f182730171012e02389fb13aa02a4342801701e627dc086804b0066017a086c0f304e6005c1f187730d0a27ec42b8655021a0ffc05c812d8e26273a086c71301ff11bc34d40f3808e27ec4ea831701531c44219404b8e86275434289fb008e005c0548205006a031402f89f71ebe0cdc02582c080bf1dcc42b83e30022270438a827301720f9402f40b992a6258402689530e5e32c4469895112a61cbc246870d12b216bc4ab40a9802e0f8c3b989fb147e0ffc33583af0619017e4018606808f005c1f18011001a172c103804713f627545fd86eb01f2031400d877301161d5a023c01707c6081c4a984270e921dcc4b08047009b157c4aa4047802e0f8c4a98207084e1d243b989610e5e340c20282d9152608cc24585cb10ae3724468883b09ee02e46178edf145603fc55586d2802f013400b849905b2011c02f80c901e5017e24c81d0808f062c24c82d9009a005c05480250752011c02f80f393ee197c7af405f8152009462283c10822017a023c047188a172420883328153062c24c82d9002e07fc05484bf177a043438889f7074a3b92054c0170932062c0d6835903fe008c00880f308a21c444fb8ee513ca13e41d5855709a6133c46480a90b3a1c82079c0170932062c0d6835906a607fc01182d9009a0ca46228ae901e613ac067855713d604b20d6c1ff066a0ce438889f71dca27941d5820e8317126416c804d0ca2194c5978f5f077a017e1eb8602809b005c63487c900be07fc0c5871113ee06b4026802503a30ef4461404d888e01320d6c663138610444f1418b802e31a402f81ff03aa005c0c5833718d21f2402f81ff020a009422184c500be005c63481ff17aa062c3e48c45143a15ca0c5c05f002e31a43e48c4503fe032402380251362005c6348b2f188a011c35e405f802e31a402f80f30e2237444fb40f3988a3f2419e405f802e31a402f80f3021b3114023833c81e703cc00b8c690f921c444fb866b074a12fa079c05f002e2e64086802501e608bc4ea8c150b2a0cd419c87110d46086c50d40f398d22b8c332835513f21c442e480470ae5017e079805f021b111c21c866680bf005c0798b9900bd03ce00b8c690c65017e00b8c690f92009402f8f5f156a1a5c45584c480bf005c01285dd0e22170c2de8c110d7a155c055812c802f004400b832f0662049462286211f92011c59780c901161af402f810d13aa1534033872680bf005c1988621065e31140238b2f0022049404586bd01923f2402f80670156155c2078e210ccd017e008801706620cbc62286210f923f2402380c9024a022c02f895f165e170c5748eeb018f288c4b0405f982a199c02f841d059610e4263405f80ce119c51440178c42017c00b80110f92031c62285c9065a0e34045866b074a0eac20b8877118613145c484d3104a3bac2c7859d1f9d031e4fb87c91ebe03cc330833b018e30f44fc8747086e21da063c9f70f923d7c07986610676017c00b80c714f20e046378e01099d03ce07983830702044c01a40f381e61f247af89f70022019c0638cb517aa062c01a812918be) (ReplayFast.packedGroup 6 0x2e273800a8597139c20e40db89ce036a161c50f12a50b0628489528567142c4a942b19f92254a0edc1db12a50a5e29c8952852b14f44a940cd819a254a069c0d312a50a4629d8952850716144a942738aea254a137c57112a509ae2b7895284cf14dc4a942658a6a254a12cc53312a509562988952849b10644a942498b02254a122c41b12a509062098952847728044a942318942254a113c49b12a5088e39a80431819088639a80430e79087e39a80430f25086e18083ac842b1c4c1244081823a0202107c6dd198900fe1c3803e84071e0c46641fb8a921fda05ec9230179011e4e0804683ef18fc12c41f1886208ea0f5c2f711a9078601186ee83bf3bcc05e41d999ee0f820ebcc07080d068e14a81a283a312643d641c5852215520dec5c314dd06ee76580bc831b0c040c641b98a9a043a0dac2950689030e34480c2834f171c52840d189220342067d033019d02be65080ae83171bc405e40ad963a02b205bc9af016d061e48a82ef11c631fc0aa813082bb14444a9414981220a444e08cd1137633dc0d38d0f0292093412a87111a560eac335414981220bec16b413d8b7e1704783413b8e621d72023c2b7008d004600882c28273004414b413180223bfa097c011027504b60088de480a3004402840978022025a090c0110bc101660088058821b00445db410780223b82082c01116bd03fe008830e81e700443c340e78022257206bc0110f1903460088936819f00444ce40bd8022268a05cc0110f1d02de008896c815f004449040ad8022263a053c0110c9d021600889aa80db0f6c4c6406580220192002c499189a001417a8287188a3c1c50e8f3905aa0ac40928e9680cb05542ed40638e32009e30a8e4280370044013801b12b9009e33f8b330eea358c013867f03721ad4002810506c208a411181bb156a172458f8e2e804f19fc3ba81b90d6a225c3a58c7109ca1dac21c8e0a8037019400286d50086009c042895712be237400d829b00c6256430a806d0d6a39741ae8c6f067e00dc63f8a8680db004430a85af000a254c3aa8929171e09d45438b6f0e320d341a58677115e22d445687b50f72213c447881d112632f40cc8835158e115c60486b080c7170c2f98cf50109006e042806d00ca255c01386b500c6245400d837f01ba227200dc0050086257c46e8615122a0a240538b6f00f23f4426c8951003635e2053c9150cda08cc4e084d909be2544471819b0dee1eb2042c06d12a9009e36a806500da009c031c7e112b1009e002895511ba24f44af89570086254c30a80271252029c24584950926061c0428719150e2dbc45a833f1f7a0d241a38d070cee223c62287b5143a210c3c882b105ea018c47e40a78c2a16bc49e8955000a254c3aa84d912a2021438c8a8716de22bc45a88ad06920d1c33b883b109e223c4f987b505060c64449879109ea0e6c2048240810b17c416e892912aa22740488b6119ae05541eb8c6f01a2178a013c9570c2a16bc49e89550086001415c827d004e213c45784d91dce1c640428950804f010c4ab86150572255446e895f0916061c26f88e3010a2a1c19f8fbd189a0474684862f004e17140c4408580220ae477f862f1f9901e600882e912b90196032806d8efa30fa032c5bd0d6a19f4331806500da19f435a85bd06de1dd43318065000a01e43b88ce1014e0dfc1c1823306620c941968035027a27046d0841708ca103c26b8551010a21fc08340a78d6a01e43b88ce10cfa16f40328b650c7a17a203cc67d0d6a16f433180050b160b2c31e8c0280db18f4002806d086a117422d841c80db1be4122821f04d6004c200840307b60b2a032c67d0fd9017e1478fbb08bd01264c88049133101761d98d6e809727dc238404980221a7c4d182d505b60b7480e404780ca3ce2022c01114c6099475240438086254c395895e808700144af872912c100de102837b014d009e00883f516bd006e74c844307ea362462d83551b650066008896112b2256c494895d12be40a43948a6b05ba0ba44d6818d1f99005e24c8b9f051e005c79c80cf006a0dec16a82db1d26092c4808011139a0c4200bc28f02ba353416d40118036004400c8499002e2d2200cc0471252009c47e8045122a0b7c00c895b002212644ac805d0c36257c0578957089e11843b44011804e004449e801b000a254c39980471252011448a8951030e23f401b895f0ee635c45a48cb9008618444ac89570cda16bc65640278032006c3aa8a09008a257c0f5805d1229006e022801b002224f444a80490032006c01340498022006c022893d112a3604025804901e6099a025c047008a006c008893d1252258444a8d8105c21cc451c8bbf0aa5012600c8011008a256c0238961127a1cc451c8bbf009607844a9855f12b2254435085af091a3782023c0450036004449e8ad5112a011c01b804912bd011e023805f029225a202fc04712b2006418d404792a22b5402280470be2017c008895f1f7a24f439680190096006c76c800512a6145c52e88c5111a044c72f806d12ae0bac2d784990c2622141d988c3098a285441280a51a560f4461a406d8036071409083f316c1017e00c8045003604c2023c079008e01263b98bba808f004449e801b008a225200cc0191576004449e80450036225442b895f006e254456a89610022215c0ec895e8033))))) (q (q (q (ReplayFast.packedGroup 6 0x13c52c4021941a170c362824702be31f455a866b0042119416540af82a631b40598d2b0ee20f9474484d68097126402681b9022627e47758c3d03020b643b189eb099e0f5c0254063876215b2026c9610932039c031804900d2061c057804d12ae24f44aa889501a2234c3d3871909be185406d40d192aa1cbc62981551139005652c8b8107be349c73e8099167222c416f8f07002a310a057c0630b1203440248069030e018c05788d30f4e1c644ab893d12aa137c30a889501b7238c1c38958815f029c2ae829110ee0ef4261875d18a60dac7c88193015e35742668e930021034614884c300c601241598ed71b86239a057ca0d1a5602b6122834080c712644b080e7009201a40c380af015a234c3d3871909be184403180738b86083a031c04900d2061c38c861102e601cc03188ea80e701cc0da80fa815b02b4057855f037227e43978069009229fc3ac836b0d3e0f14039811a815f01a44aa40ad80d202b2039caa9098627e40398364815b0a4461e80d70cfe1d4405089f8814b35740e587148063133c26883e500620ada019c03305bd028612082c300fb0cbc0698e3880d302840ad8499040601a424c8bf10fce028424c85f91bee01240568545097e02bc6f78193077a00d4096855d01ce2584177872f01b60294783801f00fa0214068412d8a02133a03ec3df034e171c03e8b3881b7126452c84d1010a1574068c71914d2014a057c4990a8a2fdc05780da814302843bb85b88143151405080d10f06121c2d58137155e1d22068c0a100d315145de8877077a01a403981b9004a126405789d50b9607f4334866514ee0b2c1358b8105662bf476b40af987a2aa42d48e3e814315140578783090e0d0c2d580fd014102be07380490a8a1f9c44880db147202bc469812d12c102be41087a71dce02bc06880851ac22caa096c09504c615745c08c9e82372ef406dc8e701b604041ac8d99028d036e6ac86eb003e051a056c2270a8a1f9c13588e7056501261c2804880f705640f140498b4202b403a8049048e0e0c5ea854d00f61d0c26283bd00da07441658fb2809302b408e8075056a16dc2d083830a8a0a445ea854f0a9a01ec06b8179098a0da41de82b71e72012406d84d5023626fa056c383015a01ec2d0874305da153c00b8290815b0e0c0bd8bd5015a0e0c2d0874305da003c2e4808181023682056c0810259009e01380ac86cb1d341b2875086d30a2460881ff03c20894033800b05960da2096c2b502f20ad40bf812c870b06e427243839466356200bc287188a28747c88f0707b6005c79c804909a10b8e17180248703311450e82b486df11ec26843699c7238ba1b2caaf01ad0d867e880e686bf1cbc2af8b9686972e0474686d10edd0d162c68c6f02263ecc7078f0f028d0d061de83d8845f1d243a6822f05822f6c1594339849a0b02199c7110b96172447b4331848219a2197c0cd065a2ea4158432d848a172433143298006379a193c48d093e0eea102c2050d9a19920a6c60d0eb205343ad42e99dea340c01a823b04e60b0216dc24d05d2340c16d4325805615aa18ec6a90c2d0c5e2e186c7062d0c6e3318697048200920deccf710e906962bb83e7037a133c0d289c084bf1aa412f4317849a198a16dc1c704760b5e126826f05810b4612a8227092d0a365ef828c827b191409f89c109a604f45fa8f06855333442fc8e730b4d0a662bd85a485030bdc70a424b85023a9a124c023003e0b5a0e3c25904ce0092008cd2b00223f520dbc75118a2131a0d9c3c909c9054e05981c6827f17045e44127844e2e7a086c499079621dc66488c302f60ff401182e081eb270414c84d0815708c45a1403f8c6200fa053c283049200d2046c1b1138206cc1688bcf09a1012609380da8063171c7af402f997a1ee2004c317003619b448a800900620e146e0802f00660a1c12386cd1e1e2ee438a85c91e0e178c16d824b17f2199c16580210872036c3a882a91e7100c65dd81e50af202e2004c01b062e2454004803111f6255a004c66d18de0a1c1238bbb001212646228d5d143a3c1c79c84b509ae049472f837f0eca119406d801f0d1500260ad8bbb050e091c02486cb13d61d9451d808d01320b5417a8705036e03d400685cb02b219a41658021027e0024055404998de0a1c3b88e5d1cbe01243878a931382198c5b281fd081e00947a3811680930a1c6ae87150b923be2018cc6f062e006c48a8287009200c43658e5d021a0c6c18e866d0e1e2a4c4e0866303fa054c53e836508ca11746cd885f05ea029c1fd431d9aba1c542e48f07161d0c6e24c8d5d03b101266378e5f006a1dc404c8048862f0c5c059ce5f0d9e31b40594317922a0a1c0e3cc6d038e1dc46fc879d00690c462bc86f5143227bc01a430f87be2cdc51e41818932044c0dc82d91dd627e40a3868d07d105be12381130372397c0a387710d1a31bc7d981f90596172433240d582de03543a0416f830205bc34984e2861b27041bc8eeb17f5032e26780cb1a1a0eac1748e16861319142f743058bce17b4322886486071b8c21686e684a3366c12880dc85df24540c3813118fe0bbc0a488e285fb04dc13385a485f733dc0a542f986064052175c2f5142500fe693803e83af16fc0eb42e9803e2892170c4e70aad0b7e273858e85af139c2ac400989ce00220f6c4e703d9) (ReplayFast.packedGroup 6 0x175a08dc04305de1f8438c88af116a22b446084a5111e299c40e821716ae044c4ac85af108a30e432d87bd09521fd4314819d179a0f4425d88fc822f00844af41138086188c0b68133115e22044608815094a085c5ab87f3054a1ed436b86de820f09ac11884d0807f12c4318803f0d7e06ba07ec26b0235010e010804281f7179c5b185ee81c7170c071863907be0a0c23540d384a21c146cd40a78462029c06940e98a260aca071c231034e170c14983dd038637ac122815c81a70ce415980d30069036e31c8ba6815b089c05640738c7201ca068c935123e265413a8c86805b10dc165402181ce00b4010407b893e2774427402d80f600b43bb82470af2393461d8dbb06de022c4e0811f03f633a400685a705962f4c138878881530b3c74a800d059501ee0ad802c80a71574071404d8462013412880a6809b366c0488191203e135a016c02d01cd01262c3816e805b00b4010c02119b900b6073802d009a1a5433f80530f0601ec26e80a90092255c4ac893d122a0bbc47185af0c2a09dc0a488fd02da034424682f9096d0346132823104d60aa43a9407b80422542026c67f0f061d24026826480a700b4029804d01a22582026c6950cfe1e0c65585bd14a61d2403d8bd1009a2f4a068c02d0152014c3978695026219fc3c1802112a2255c4948959122a12342d78275109e207c2438cab1472284447e864b0cf6396c5e98cf718b102a6016867f0d66170c332807b8f06358c0b08ce880a71e0c132823104d608ba026c22b14ee19a44b282ca8097034c13982b2809332ac016c0e7009a1cd4025804900a603a42de891700f600b45d089c101b606cc664407b8c56084c6958146805b00b40f5869907923322029c0490096013432281170d0a16f40688257027a04dc48c83d707b62f4416540498096013451c807b00922efc0298b79015224ec4cd82f3121d02a60988589122a29ac6164053809204c4025804d00f616f434280210c8a04fc09b82570382179c19f8bd10e8e31440b183bf162e03f40298107206604e447289b90c3222b459d8a6719de2492029c0130af90126026804b00f61a1451c802102e20124308864506c21c6445788ad14ce20744b0895b0b1202540298a6b183215a4499816b128d01ee2de8685190618ac1ef82a30d8e095c109815f07920b2c48c404b809a1a142de807b01f602a457e804b01163b7c5cf83790da5012e089804b0d0a055c63d8bfb17a6152c4e081ac82af16f44fc835b079222640f68c2e82a70a3c712837b05f5051e31583df166e1f5209bc7510a0e17a208bc645082a060c5e381010a562a3419041138b7a1a143228be902ad035e24183c9026d02a62de868517ba19945e98305105e31ea03dc04d0b7a1a1407d862b100e095c1e483bf13f2055c4fb8865085101360738021009a0b744a8896112ae0bbc06b814309ba238c0a480910152366c0f58cb713aa01ea06bc2ef0042254416e892900f23f44611838713aa256464f804901ae16bc397848d127a322c04a40d785120d5c56e8153055d01364ad815900421c6445a88ad111e299c4a8896112ae035c15c814312b2327c41b8ac507a2013449e8fbf0aba13540488eb4809b1c644568a670626013439785670eb61d6408c823e81af255c4b0802112a2056438c88ad14ce22d444788af12b624a408b89d1127a01343978567091a18343ad8759023227243e280d712b216bc15e8ac481af211c4b0804d0e5e00844a888150be2044c06b83d511fa24540b6817b028d045e494895712c200844a881590e3222b440e8a67115e20544ad869f193e045c1ef85c302de23f445d8587127a199402680d70cda1cbc48a862902da1c0418e817b854a34da0afc23104d6133a0a1c15f02861b2467b416f87be2bfa0a1c15f02862aaa0afc5c302bd05ae26e800082bf0f7c59c89d9138233dc4e741598c22021409783df0b86069435283ce82a705fc5e9406f8b8618e40d5806f0c9101a61818068828f123442d8881109e013c1da83a10bae13a414f41378482112208dc231139d045e1ef81a919ee0e5a089c3df072e069c31c857b19ee084c35b81a913ee3ed4783824f10560cf207dc28906ae2b74183842881b727043a88bd30a9605e43d540d78b860a241ab80d7171a1fa44e0820714bd012613280490482045a06bc357062903461188049048a165a059c1db056501a666d86e6809716f434282db04ca012c174824113f101361358265046201241598241019a27e46ac404b84ca1d42024c26b04ca08c4160402181ce00840348049030e013448a83cb107a02cc4ac895b1372226c0b180d1009624a2068c8af102a2bbc57040b396622e143478bd50456138a057c4650c59013601080690092013434780af07962e2c36184e30e1e06dc104889502d502be010804d0d1e01245c586c309c61c446ab81b9063e219412d404f84f20eda026c0690042035c560404b893235740b78e0f1a5e27aa010c0e712ae00840248069030e013402589590c2a1c6445a888f09323574027816f07ae1b341c4404b804201240348187009601344ac86150e3222d44478b73009f126412381b90226013c16581470d1a0d147d984d11bd600d2027c113048e06e416584990b961c540af82150cd60f443534021809a008424c80ae80430124025804d16e6170c24c8da10042)) (q (ReplayFast.packedGroup 6 0x11ca0b2c0211015058e021892682c3010c5ab415b80420caa0acc0211ff1055e0218b96829f00847b4414780423ba209cc0430f2d04ae02186ae8247010c3fd411580861fc2089c0430f8d04460218aa28217010c40840f38086213a077c021164103b6021875881d3010c3ad40d1804203ca05ec04309e102e602184f4815b010c3ae40a3804224e2050c0210171027e010896e813b00844cc40738042261a034c021134d017e010836680b3008434e404f8042264201bc0430e7100ce021873a805f00844a6401592ae008400a8033006e091c01789991302145c10f801b132900be010895f0c2a0054019804f006e245403484ab00b200bc4c140598086245412386150e3222bc46087030b5e22040248003115a207445a888f0a2e027c4e98fa50e7a1ee43de833f1012017c02c89350e1632f40b38199106a0afc0a7824303e9017e147835d0d3e27ac17f85fa809f006c01bc021002a1b8400a8959006601a44b089150042257c02784ab093200da027c6150e3222bc460822312a900de4aa80430042185438c88af118216bc4408049108a007442687bd10121ee43e888ad103a299c45a888f023618a43da800301d2196c41d88150aca2e5c3ae893d12521a7c1b5811103ea3724147804f00be027447e80cd006e0cdc228818f014d013e0218021000624f4494828f109e01cc02780cd072615cc051409f808619dc2938b6e813b010c2498517081613ca02fc70b0246017c810407d852e1a0405040738086145c0ca405f82da0594434884907321e42019c01500d212ac2c8891512b218540198117005e256a02cc04301a219bc14e4033803600842c8801500d212ac08b8033010a045402c802f14462682017c0430b5e1c6445788c1042e2204337821f053a2a8439d842f02ce03bc017820c80b3288c4cd4033822e00cc034805912c2010c30a8719115a299c457805f044e095448a8003127a012c06682b30586157413782450eba00d44fb809c80bf010c30a8719115a299c45a888f0b5e196c45788811182012440e803b122a24f438184a9021215a43148e391b9224a401b81d880b300544ac4049808619e439d82190ba900ee02186150e3222b453388b5111e22bc01d8349148500ee02188c1200218542d7865b108a12a464c8a4c8067258408b8915002a288c00a8173115e38d4456881d14ce22d444787a900d2256447e80430042126442280e90daa230410b8003110205b45ae88690cda0ecc49e807d0236279c0848629101a38e449482610466073c0ec819106f6017c262401592ae005448a824700d200cc4da88af118200ec00189d312aa1b14188893c80770054034834b004200cc30f89b5115e220400a891500d2243401d80bd0bb21c241d99009024500ee36285c30cda19946fe80488067005400d895a802b25840348015006601ca00ac0430076005404f86d5122a01a402c80870e3222bc45688c114ce1fc408580ed12fe25141118797008625fc38c88ad14ce22bc46080ad13ee2c0c100875d1b920dac1588337067e2a1c39d85270cda27a4084813881db010c0858915013e00ec02c8719115e23043f888810daa021c00a866f01da1cec1a687b9107e1c644578881118203b40348227095602b45f384eb1bb5042e01d8069002a027c48a84ab12ae164402c866f022500ee034803300e6008404f86d51e2e00540348227015a13aa019c0fd002b027c48a8069095600ec00a80730065030628b89548067010c02c8719115e230438187f10066010c38c88b710e622b453388af027e25fc4f385170abe0d7c733831d0db2042a019c9d301810056010803b013e1b5403489910316261c4da835f115a1a7c53380db0042010c2e189870abe1b5478b8dc90f922e0452c8015025600cc477413f808619cc28e8b6e8183187c060403b807618e403485c309321bd41ef83ce8077164404f891500d212ac02c803b12ae03060218719115e23043f88703116a227c44085670cde087c28e87bd13ce1ee44078853107e11e45f38a050dd205b412f403b8042010c4c8809f00b21c644578881122a243462e88ad14ce20ec41388150daa021c034813f017a17641ce87070e1216cc2d883b30246015407584c90a26385c1058351007620b421187d9018104fe01086710bfe09d40a1893882730c5c4fe411380861c645b788af1102230410b873b11fa1fcc10640ed8086401c3f98902813f1f844ad403b808603ac3de87b5101220c43c883510076027c191875b047a07ca034c0e712a201a40768ef080f7010c246807a81db03b408980690272061c010813f048e242a089c95100d23bc40348187022504fe28d821f1d75044e09c80691a76309c26c8387022504e601081df00d325444ab80ed00d204dc12382ef022e146c10f895a826f0084370406981da045c01082ef12b6087c4ed80fc8057010c015823700d1046e02182c881db039c0768cdc8227044c48140ed81da039a074c0430d5a401203ec04301be1c0c1a68c1504d608c4543807d01d103b608d895080c3010c1a68a8701da018208dc01b023503360668c1500f9046e08d8956826708c413584870b4a1ec4159411b8fc2046c30a895882371f8448a8eb5022e0bbc08d899b0b5e010c38c88af1102230400184a5058a085c5ab894f0f6a33b4427827504f624ec36b815308a6) (q (ReplayFast.packedGroup 6 0x19bc09989a080b7000c24c82551a1204cc511402b8056016c036c09d005e01a402780730146053c30a8719115e22b4533881d01d21e8c26f800080b724f4001802b12b2255c4b08563125218546bc827d0a26016c1a4817a80c30a5c087405b8e3222bc4609001115a207453388b5111e00a408d8123125d00ae0158563008b000c06987f88057000c31785628043000c17a82870932311438a8d5d143a0ccc78382eb1e7203dc02f40158536000e0738915022e0bbc00a802b0042256c001862511fa20f44a884dd070e238a001c02112b600ac17780150b761c6445788c1000624f402d8061125201b40b88181006e258433680d9040a1b140228233015e3baa036c2ef002a00ac118887c80c30bbc38c88af1182016c4a88003127a22b4533883b005600542dd806102e21374444848d006e238c19f866d00562a641478dfd12c210a43f1820712aa2704116406185de1c644578003127a0a3c00a80ab0055016e17780210e3222bc001893d12b60054030805b1252060405b896080b70bbc38c88af0006016c49e406185de005401580210e3222bc001893d12b62304456881d14ce091c0938961125206b40c881950382255202dc07f005700ac073405380da06f2015c053026200542e6802b122a091c010811712b2256c4948619137209d409f88af00c2216c46081150f7220fc05e895102e2016a05ec11712b200844ad8053026226e4457802b122a000c49e8015016f126405b8579019502de010808781420482029c0e70056008448a811705de256c4ac89b9115e000c49e837f118200541238bbb036602844a881710af2222426e80371cda079419f88e30cda0c340de402b81ce258401580530b22245408b808703a204c401089591252327c4a886190652073c05e4087805604c408b8915002a014c010895912b624a430c818105a100ae4b0811705de2454081805303a202dc0a68959004222bc4608115115a299c45a889f010e0ae42c889511d6e05840d7802b02ed02de0e8810300a600840768719137202dc0a4903481db07440818053115e000c076894702a62392076c8ad14ce1a84076855d02963ada081c2ef002a04e40ec810282730bbc0aa405381ce045c66e81b9004225840c38053122a256c0a688af115a2304533811502b22554111856502723514494405380a6309c0c3801500a606e4081c8911aae040c5a58d99002106e60c3815580720052029c155030e25840ec805282af06e4039405380420b9c1f5818712aa076c1af805302ad076e0108c9e83b3335c2ae801500420f2c153825d0c22327c0ab41d18042256a06bc2590d0e035a09dc3710275060613a871900c222bc45688c114ce207408a81ad032206020e7c7190ace22bc45688c114ce20740d781ad032227220e5c4b11cf2320a0dbc625036d07061358b80836f320c0db869f0aba055a0ddc62b0422320c1ef8b230d9e31bc62041278b76049a0dbc3df0c562cdc0f4828c832f18ac1874195822a088c09cc139139240bc4f341818ace04fc4f44177846209ac668411981f607fc0e3402b906600aa05ec1950c321a840ab8119137222bc4608115115a299c45a888f113e05ac0b0817706e621c405e8197030105de0d7817683670a3c2e841af822a05ac0b089e682ef0464419886b064a0dda015c6190d4206540ab856900560dda0a6c8a31372241a05ec6190d42351405e41358072239207dc04b05ae00d206ac039019d016e021805b00f502f64f387b7029a1b9a052c51b006e22fc41c80bc8043039c17780208053230429487a30235008600d81b30042189c0dd80290af600fc05240b186fa2bb2052c48707be0e5c737402982ee06ca010c0e7014a00a40dd81b301aa02c401088e48163045c0dd81b301aa18f424380a501f600a2047c4dd036d008606a863d090e15ec09a808f0b4a135401080b107da300a07dc57b02e2254426e88e3026a023c2d284d5004202c400983ed11fa03ec30e815d8cda0662058c9cb1fd602c2052c961037606cc06a802902ba23940528117037606cc06a8951035e137438c81b78c3a236a052c63d090e16f433e80a51c72396c33186f9006a11940ee840082bb256408b81b3037600a40ae80d512a206bc2818718835f22bc4608df50cda16f40528e391ea5057631e848709760f6c01a867d1cb5029631e87ca805306ec07e8961005206ec0d9867d019a16f41358231056605742898267038e091418d81ff13ee1a7c214833d067e0dac5138116805325840738117122a08c40dd826b036e070438c80a5127a25640d7861d11f223fc6688028814b06dc0e08719036616f40dd823104d6072c0528959035e24a2052c4870c7a19f472d85bd027a17e471c80a48397121c49f84dd0d22238417e81f6838322bc001893c8377039c0db8cdc8373136404f41b7998e06ca0dac295004904ee2b4813a824336ec4378eeb1c1e04820d9c01501cd06be001881f065217d46d3404380860c9a0a6c043029906b6021860c8357010c1254021804209220d4c02105c1069e01081ba808b0084022401980420062000c04300010696021826c833b010c23f419980862dba0cac04314d5064e021874e8323010c314418f804223b20c5c043093d0606021845482f7010c54341718042276a0b6c021156505ae021830a8243008409041678042) (ReplayFast.packedGroup 6 0x1a04198400180423adc0018001004201e417880050031008600c800105ba00840148fd102d2000a014c003031a008600c8001004201847e8402180d2045c00c82470042256c4ab866f003a00bc01488bf070e2544246893d12b216bc5ce810a805f00bc001401d803a000a010c003003201ec00ec62f19b9006600082dd00320bc47e8802100060a1c00e4021800200647e882f105ba015402240198006000400c807900422f1c20a810100be08a416e818302b6191403981ef07da04f2010c001003201e4010813705ba01ba00cc38700d228e4010801880d3074c00140658c3239c2024c4dd02cd00860108048809f01ac001402180060a1c010800105ba03c4178801d997e09446cd897b179e06c44e0809115120072010c021009328e44b08001009e3f4403c8117009201e47e88059800612ec325821a8093000c0d081bf00ea35e474c8c07084a0e8c26782690b6a15742bd859d0b360124556404f99ba000c00080790c5e3f42010c00105ba013c01082f100ab000c14380d304a203740488f3f055e33dc1c7811f07de134426a8071028e0fc407782988043000c02781c500423ada027c04f008b0004178804519b9013e0108064808718f45fa40018002045a014c171006d007600180dd1b3606c455e8a651e7900060018001005200740dd8096803b000c00080290c5620f42dd83df1906182c3648e79003a010c5bf8445115203fc2588cdc8087000c1ef862b0b762e1c35283bf1d45007600080290c5616ec1ef860b107a007402781972066024c04681b712c100a6014801d00021b142e1824707be37f422680db02de08e405085870af21994752843b015100a600180550002170c021801d07be0164014871900a21844355812e80b300041ef80550b86010c00e80fd12c224f402c812f0e3222bc45688c114ce20740b188bb02d901661c380e280ab000c00085c30102010e021801d0002013c0978719115e23040a180a28087000c02180010462349c028404f80060bd40374043800217ac0014039825e0662014c0291326268402c8970805322b440e8a67115e23040008029117601a2014c93f1ba637d200ec7e10003045c0008eb5009e2542000c0030132063401c80950b9a013c00082470af20184615895b029a22bc42d88c1127a328c4a8851b02d62224014895912520cfc00e8ae904fa27fc42080550085026602780950002027412340598a36087a027c003009e00e41e58059092e132427e80770b2901660018c631c2d013e0008247012a021438c88af1182058c28f851d0a2600ac0a0804f12ae256c49e8ca30f7225644948cbd0b5e09f4089404f807202540428719115e23040b185130002013c2bc8a7b0932026443b8bbd1bee04b2027c0030056003460387f91a1215fc172846305ee20a40a8805915260b4a01cc09f034e027c4aa8c27016602540008247010a2a1405140338072013c01940b3816e02cc45740b781061c62059c0030002091c4608bfd0cda13b4086409f822e027c057ccdd0157000c1e580750b9e13243e484fd04e20a2a04fc09f012a00041238173115e2304051c0c102c5027e00180950002091c317818d013b021438c88af1182244c0b140958036000203dc00306021df4243864b0976004c2c984030746309458287170b4501861fb80028003045c4b0800300f601840008095128e26543eb814d031a04d204ac07b00c224f44ad87d7137101ee4b0895900061b5403080010b9a2b9c04f893d12a223f40b8848d0c3a05ec0cc8719068e0d2445788ad0f4e0384533819f017604ec1b180bf063201ec3e2406180c2027451c801880c3000c00080611336253c026893b147209f41798ae7121d01864ac8003014609ac04e8a39013e00042de867d15ce025446988210f4e018438c86110c3a1374061848701ae236c17e8024812b09ac1188591012a098c088869f0d5a0cb4332866310e209041268109006a391c0fc81c701660092051c09f12b20274055861d01460b9a055c09f013a1c64456881d0146255426c80608147000c0008253184d027e6638000813b013400040838c221aea026c2310b7a013203fc0030932026c0198003079a008c34384fd00ad01ce0018183061101b61e9890880d31f5c49a406192d2221c39b403380060f2c44880331aad013e0018891088e0432026cba1000500ee00183cb1122355c03080338a0a144c0ae402f823a0682015c19b000500a62968349044100064ab896112b200cc015893d0c2a1c6445788b5115a23044478a67103a40040008029007624a2015c033005602740178069009e01b404f80a30b5e18542c8827d0e3222bc45680f3091a00ee1b6827d14ce207462781930222048c4384033822e255c4b08959009a00ac0e4893d007605dc067803b0b22185438c88af108a00cc33682310bf2057c0838e391a8101263368e390df500ce30a8719115e22042d788c1009222b40cc80331c620d2410683b50f6a12b40d5404d8056055c01580731c6a05cc4ac895712c2000c45a888f127a00ec0268c2680e70194015c02b022d016e001817f02ea385c1714001827600ec05d893110c609f41b68da70002062c041402b927a00ac4b089590076255a015c0030056126412a8d0900b604cc042405b8006126412a84bf0766342438c88af1102016c4cd82c71c62)))) (q (q (ReplayFast.packedGroup 5 0x220c463889f111a06644ad80a1003a15e407a8141007a255c4ac85af1c62112c09583b504fe0aec00383950bf900f60a0848d000a00dc4628883117e20e4463889f111a256c3aa80a10b2200041898931126616bc11a8e31089604ac1da809b0082312c052840500c604244f58a2e803b001409b4013800a021401480310016028400080550cda120428d80131fa205ec19f803d0d7215e418687ff00a5004e33680a10002017c2bc801d002603d411986cb13d63bac05a8c2e80bf001435c803d800a288a014c029014100c6050800104d608c40188005048e04da005c0a10002015402f809d00162ef46aa8499084a150c023808d00e20264414808100e6049404583bd0cca199c01e82ca8143028466e4039800a3f4401c40a1814202ae000809f8932027a050ccdd0156001405080010242031a002c01b0009000e6648002802f005c00140b18702000a00ac3330005002600a8008815f2b9c001403d807a000a054c18d0005028e50e8002813f2bc4001409d8342000a04dc015050902662db8002812f2e34001400f801e000a04ac09b00050146028800281272b2c0014091830a000a046cc21000502060f0800280f738f40014077887a000a03acf9b000501ce2ee800280e33cbc001406f820a000a035caa7000501a61aa800280cf2dd4001406180ee000a02fc07500050166157800280ab0a24001404786a6000a021c2ad000500fe1558002803f0bd4001401d8602000a002c01f007e0004002801f090e19f4001801d0c7a063414485bd0186051402a8691008638f471c8025018a011a02ac0030cfa16f438f80c316b5011647f861d12d1007e0578004803b000c0eb86910501001600281168017000c12a82271a11001600f801d000a01140058961007e3f4471a817302e222bc45687a7033a299c4ab8fd102f620ec42d8677002a0874000831312a22564494834f091a0e7c05d81a501d603942b484b9017207c44e4400b80060114002801f00ea000c0008289177a385c2a3854306a607fc19a838b044a0cec0338c1d00160b2a022c01f00530004010c00305ee0a246cd8cbf012202c472b4005803e0074010803f00063f44000828902e622bc460802904420cfc066800501122b2c11d81188053000c1448513019a0014014402182ee007e00e802119ba00040018075177a3a641e3835503523cbc00f80f90dd60622010c00119ba000c03a82271a12131414a8297077a009479781790562078200ec00300020a24010801c805f000c1448f9b019a00140e3802984760b0c07d8241093900860d08058800b000c06680048033000c0ba81a2800b081c37585cb06aa) (ReplayFast.packedGroup 4 0x37da008c011003d00a600288e4804300145ac40118002001c02a84990042004404a8c15002e05140148513177a00ac2e582a1040e1c7c021838a802f12640028d5d002d00460008021000e00440608029800e001407f82f1000201540ce817b0cda0cfc00a8cd3071620a403740118002008424c800500aa35740e68c4500223ce406480168043126402a807d019a01a40448093014e07fc0da4007800e007e0028eb6800f001c00080551b42126400280130b9201e405187c3033100760cc87190a2622bc02e84be800f21ec0038001000a015400484991b4217240518019084a29ec0e180808033006c043400792b6001c0028001002601e2003c00712b2000403a80010026126438c88ad14ce22d444788af000a01544b088e312ae24a405d8679003212a406f851f02f60cfc26f8955084a016c02c800100aa00fc05840198ad20dd405640138932015400f8019173e07342e4801505aa028c0be400792b6089c000800500aa00bc03a807d019a01a4012833700c20a544744005822e028400281cb000202840028021000e16f40a2809700f62702005c06500d9001e0548005801600c40148013000e0e1c0024013800a0284000866d153233dc25889cf06f200d2003c17100710016018800b000a00a40098171006e23144a8848d010a)) (q (ReplayFast.packedGroup 3 0x244a84003800e001400080550366000c5748687138201a4035807b059a2fea006c4ab003d002601d8006800716f40268b9f13820de40068003005a340a003c117000e00140288001013e001e00a8011048e001c002800905e2005c0b8819c802f0014067866f004100260038011000a0bc40048957000201546d084990b5a0072004c001000a01546d08019001217242e58a7b01fe01da00ac01b00230014008818f00920044003802b093200140c7800100aa137c0b2809500ae005c011804703fe03fc1c58335002a024476f402b800a00440c78049002203441188005031e000426f816504aa09ac5de85a70096) (q (ReplayFast.packedGroup 2 0x20c00140018002000c01086150051000600180850002001c0f38003000a009a003c0031c6a021400080750932004c16c849900061844000805503aa001c034802501f2230c0448067077a0e44094804e800f12641e38485098a123c0074003822e001c002800300f1001e00f8007001201fc0194009801a) (ReplayFast.packedGroup 1 0x39c000800500a202ac000c0070012000c0058001000a00a430c80d48013001c0048003008a00140478028801302bc00040078002)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2441140 : (runProg 6 (evenMask 217) (s2441140,get4 s2441140 0) p2441140).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H3_R1.H1 := by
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
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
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
  have Z377 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z385 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z386 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z402 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z403 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z408 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z411 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z427 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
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
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z473 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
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
  have Z540 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z542 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z543 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z559 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z561 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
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
  have Z633 := (m.sepC 13 (by decide))
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z641 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z642 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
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
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z778 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z800 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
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
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z847 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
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
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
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
  have Z962 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z964 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z969 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z985 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z989 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z991 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z994 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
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
  have Z1057 := (m.sepC 21 (by decide))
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
  have Z1100 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1102 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1105 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1110 := (m.sepC 22 (by decide))
  have Z1116 := (m.upC 22 0 [23, 18, 6] (by decide))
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
  have Z1190 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1193 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1214 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1215 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1216 := (m.sepC 24 (by decide))
  have Z1220 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1229 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1232 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1234 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1235 := (m.upC 24 0 [28, 8, 56] (by decide))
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
  have Z1263 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1309 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1324 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1333 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1350 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1351 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1360 := (m.upC 26 1 [24, 30, 10] (by decide))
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
  have Z1422 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1424 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1440 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1456 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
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
  have Z1512 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1513 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1514 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1516 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1517 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1525 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1526 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1528 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1529 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1530 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1531 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1533 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1552 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1555 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1558 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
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
  have Z1640 := (m.sepC 32 (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1649 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1675 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1676 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1682 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1684 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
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
  have Z1771 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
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
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1857 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1863 := (m.upC 36 0 [38, 32, 44] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1879 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1884 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1889 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1890 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1895 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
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
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1946 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1947 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1952 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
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
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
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
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2244 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2248 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2249 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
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
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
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
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2496 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2502 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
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
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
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
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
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
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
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
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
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
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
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
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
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
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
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
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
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
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3623 := (m.bitC 32 1 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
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
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4019 := (m.pairC 11 0 31 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4024 := (m.pairC 11 0 47 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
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
  have Z4040 := (m.pairC 19 0 47 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4048 := (m.pairC 25 0 26 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4050 := (m.pairC 25 0 31 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4055 := (m.pairC 25 0 47 0 (by decide))
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4064 := (m.pairC 26 0 31 0 (by decide))
  have Z4066 := (m.pairC 26 0 41 0 (by decide))
  have Z4068 := (m.pairC 26 0 44 0 (by decide))
  have Z4069 := (m.pairC 26 0 47 0 (by decide))
  have Z4070 := (m.pairC 26 0 49 0 (by decide))
  have Z4071 := (m.pairC 26 0 50 0 (by decide))
  have Z4073 := (m.pairC 26 0 55 0 (by decide))
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
  have Z4077 := (m.pairC 28 0 31 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4091 := (m.pairC 31 0 41 0 (by decide))
  have Z4093 := (m.pairC 31 0 44 0 (by decide))
  have Z4094 := (m.pairC 31 0 47 0 (by decide))
  have Z4095 := (m.pairC 31 0 49 0 (by decide))
  have Z4096 := (m.pairC 31 0 50 0 (by decide))
  have Z4097 := (m.pairC 31 0 52 0 (by decide))
  have Z4098 := (m.pairC 31 0 55 0 (by decide))
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4101 := (m.pairC 31 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4140 := (m.pairC 47 0 49 0 (by decide))
  have Z4141 := (m.pairC 47 0 50 0 (by decide))
  have Z4143 := (m.pairC 47 0 55 0 (by decide))
  have Z4144 := (m.pairC 47 0 59 0 (by decide))
  have Z4145 := (m.pairC 47 0 61 0 (by decide))
  have Z4146 := (m.pairC 47 0 62 0 (by decide))
  have Z4147 := (m.pairC 49 0 50 0 (by decide))
  have Z4149 := (m.pairC 49 0 55 0 (by decide))
  have Z4150 := (m.pairC 49 0 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 0 62 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 59 0 (by decide))
  have Z4156 := (m.pairC 50 0 61 0 (by decide))
  have Z4157 := (m.pairC 50 0 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h32 h44 h53 h58 h59 h64 h96 h100 h107 h122 h123 h125
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u53 := negOk (f:=f) (i:=53) (fun eq => h53 ((cell (p:=z) (x:=52) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u36 := (R u100 Z1799 100)
  have u43 := (R u107 Z2170 107)
  have u108 := (R u44 Z2223 44)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have u2 := (R (R Z3913 u32 32) u96 96)
  have u66 := (R (R Z3914 u32 32) u96 96)
  have u3 := (R (R Z3953 u32 32) u96 96)
  have u67 := (R (R Z3954 u32 32) u96 96)
  have u8 := (R (R Z3989 u32 32) u96 96)
  have u72 := (R (R Z3990 u32 32) u96 96)
  have u117 := (R (R (R Z4097 u32 32) u53 53) u96 96)
  have good : Claims4 f s2441140 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),Z3517,(R u1 Z15 1),(R u1 Z15 1)⟩,Z1041,(R (R u100 Z1850 100) u108 108),Z2627⟩,⟨⟨Z474,Z3776,Z474,Z474⟩,(R u57 Z1234 57),Z2045,(R u117 Z2782 117)⟩,⟨⟨(R u70 Z676 70),Z4039,(R u70 Z676 70),(R u70 Z676 70)⟩,Z1415,Z2311,(R u57 Z2923 57)⟩,⟨⟨Z884,Z4141,Z884,Z884⟩,Z1575,(R u107 Z2419 107),Z3302⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3575,(R u70 Z278 70),(R u70 Z278 70)⟩,(R u70 Z1089 70),(R u6 Z1909 6),Z2660⟩,⟨⟨(R u44 Z542 44),Z3830,(R u44 Z542 44),(R u44 Z542 44)⟩,(R Z1291 u58 58),(R u121 (R u107 Z2102 107) 121),Z2811⟩,⟨⟨(R u71 Z721 71),Z4060,(R u71 Z721 71),(R u71 Z721 71)⟩,Z1453,Z2340,(R (R (R Z3101 u108 108) u122 122) u123 123)⟩,⟨⟨Z925,Z4164,Z925,Z925⟩,Z1661,Z2475,Z3327⟩⟩,⟨⟨⟨(R u1 Z385 1),Z3641,(R u1 Z385 1),(R u1 Z385 1)⟩,(R u7 Z1129 7),(R u70 Z1947 70),(R u100 Z2687 100)⟩,⟨⟨(R Z601 u5 5),Z3874,(R Z601 u5 5),(R Z601 u5 5)⟩,(R Z1345 u59 59),(R Z2165 u108 108),Z2840⟩,⟨⟨Z792,Z4081,Z792,Z792⟩,Z1486,Z2365,(R Z3183 u58 58)⟩,⟨Z952,Z1724,(R u121 Z2523 121),Z3382⟩⟩,⟨⟨⟨Z440,Z3730,Z440,Z440⟩,(R (R Z1187 u8 8) u32 32),(R u71 Z1993 71),(R u117 Z2745 117)⟩,⟨⟨(R u6 Z635 6),Z4018,(R u6 Z635 6),(R u6 Z635 6)⟩,Z1378,(R u44 (R (R Z2244 u36 36) u43 43) 44),(R Z2880 u64 64)⟩,⟨⟨Z840,(R (R Z4101 u32 32) u96 96),Z840,Z840⟩,(R Z1528 u96 96),Z2386,(R Z3237 u59 59)⟩,⟨Z992,(R u107 Z1783 107),Z2580,Z3456⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3524,(R u65 Z31 65),(R u65 Z31 65)⟩,(R Z1051 u69 69),Z1863,(R Z2642 u123 123)⟩,⟨⟨Z503,Z3784,Z503,Z503⟩,(R u121 Z1249 121),(R Z2061 u72 72),(R u117 Z2786 117)⟩,⟨⟨Z686,Z4044,Z686,Z686⟩,(R Z1422 u96 96),(R Z2323 u125 125),(R u57 Z2927 57)⟩,⟨⟨(R Z894 u66 66),Z4146,(R Z894 u66 66),(R Z894 u66 66)⟩,(R Z1581 u96 96),Z2424,(R Z3313 u96 96)⟩⟩,⟨⟨⟨(R u7 Z296 7),Z3593,(R u7 Z296 7),(R u7 Z296 7)⟩,(R u70 Z1097 70),(R u6 Z1918 6),Z2675⟩,⟨⟨Z556,Z3839,Z556,Z556⟩,Z1307,(R u121 Z2109 121),Z2815⟩,⟨⟨(R u71 Z729 71),(R (R Z4064 u32 32) u96 96),(R u71 Z729 71),(R u71 Z729 71)⟩,Z1460,Z2345,(R u57 Z3106 57)⟩,⟨Z931,(R u65 Z1676 65),(R Z2486 u108 108),Z3335⟩⟩,⟨⟨⟨(R u65 Z402 65),Z3651,(R u65 Z402 65),(R u65 Z402 65)⟩,(R u71 Z1144 71),Z1952,Z2691⟩,⟨⟨Z612,Z3878,Z612,Z612⟩,Z1350,(R (R Z2169 u108 108) u122 122),(R u117 Z2845 117)⟩,⟨⟨(R u1 Z804 1),Z4086,(R u1 Z804 1),(R u1 Z804 1)⟩,Z1491,Z2369,(R (R Z3205 u122 122) u125 125)⟩,⟨Z964,(R u100 Z1731 100),(R u121 (R u117 Z2531 117) 121),Z3388⟩⟩,⟨⟨⟨Z451,Z3746,Z451,Z451⟩,Z1202,(R u71 Z2000 71),(R (R u117 Z2751 117) u125 125)⟩,⟨⟨(R u6 Z644 6),Z4024,(R u6 Z644 6),(R u6 Z644 6)⟩,Z1385,Z2278,(R Z2885 u64 64)⟩,⟨⟨Z856,Z4117,Z856,Z856⟩,(R Z1533 u96 96),Z2398,(R (R Z3258 u123 123) u125 125)⟩,⟨Z1000,(R u100 Z1826 100),(R Z2589 u122 122),Z3477⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R Z163 u2 2) u3 3) u8 8) u36 36),Z3559,(R (R (R (R Z163 u2 2) u3 3) u8 8) u36 36),(R (R (R (R Z163 u2 2) u3 3) u8 8) u36 36)⟩,(R u6 Z1067 6),(R u117 Z1884 117),Z2647⟩,⟨⟨(R u107 Z510 107),Z3816,(R u107 Z510 107),(R u107 Z510 107)⟩,(R u121 Z1257 121),(R u57 Z2074 57),Z2791⟩,⟨⟨(R u7 Z700 7),Z4048,(R u7 Z700 7),(R u7 Z700 7)⟩,(R Z1427 u96 96),(R Z2328 u125 125),(R u121 Z2943 121)⟩,⟨⟨Z898,Z4151,Z898,Z898⟩,(R Z1585 u96 96),Z2435,Z3317⟩⟩,⟨⟨⟨(R u71 Z312 71),Z3603,(R u71 Z312 71),(R u71 Z312 71)⟩,Z1105,(R u6 Z1924 6),(R u100 Z2679 100)⟩,⟨⟨(R Z575 u108 108),Z3860,(R Z575 u108 108),(R Z575 u108 108)⟩,(R Z1318 u122 122),Z2126,(R Z2830 u53 53)⟩,⟨⟨Z739,Z4070,Z739,Z739⟩,Z1468,Z2356,(R u57 Z3118 57)⟩,⟨Z939,Z1687,(R u57 Z2496 57),Z3353⟩⟩,⟨⟨⟨(R u65 Z411 65),Z3689,(R u65 Z411 65),(R u65 Z411 65)⟩,(R u71 Z1153 71),(R u7 Z1968 7),(R u117 Z2727 117)⟩,⟨⟨Z619,Z3882,Z619,Z619⟩,Z1365,(R (R (R u107 Z2219 107) u108 108) u123 123),Z2850⟩,⟨⟨(R u65 Z821 65),(R (R Z4091 u32 32) u96 96),(R u65 Z821 65),(R u65 Z821 65)⟩,(R Z1505 u32 32),Z2376,(R (R Z3209 u122 122) u125 125)⟩,⟨Z975,Z1746,Z2548,Z3415⟩⟩,⟨⟨⟨Z459,Z3757,Z459,Z459⟩,(R (R Z1215 u72 72) u96 96),Z2011,Z2765⟩,⟨⟨Z656,Z4029,Z656,Z656⟩,Z1395,Z2299,Z2897⟩,⟨⟨(R Z868 u2 2),Z4122,(R Z868 u2 2),(R Z868 u2 2)⟩,Z1550,Z2410,(R (R Z3263 u123 123) u125 125)⟩,⟨Z1004,(R u100 Z1832 100),Z2594,Z3500⟩⟩⟩,⟨⟨⟨⟨(R u6 Z262 6),Z3568,(R u6 Z262 6),(R u6 Z262 6)⟩,(R u6 Z1074 6),(R u117 Z1892 117),Z2652⟩,⟨⟨(R u107 Z519 107),Z3826,(R u107 Z519 107),(R u107 Z519 107)⟩,Z1263,(R u121 (R u107 Z2093 107) 121),Z2796⟩,⟨⟨(R u7 Z706 7),Z4055,(R u7 Z706 7),(R u7 Z706 7)⟩,Z1434,Z2333,(R (R (R Z3074 u58 58) u59 59) u64 64)⟩,⟨⟨Z913,Z4156,Z913,Z913⟩,(R u1 Z1649 1),(R Z2459 u64 64),Z3321⟩⟩,⟨⟨⟨(R u1 Z370 1),Z3620,(R u1 Z370 1),(R u1 Z370 1)⟩,(R u7 Z1120 7),(R u70 Z1940 70),(R u100 Z2683 100)⟩,⟨⟨Z580,Z3864,Z580,Z580⟩,Z1322,(R Z2142 u58 58),(R u117 Z2836 117)⟩,⟨⟨(R (R Z786 u72 72) u96 96),Z4075,(R (R Z786 u72 72) u96 96),(R (R Z786 u72 72) u96 96)⟩,(R Z1478 u125 125),Z2360,(R (R Z3179 u58 58) u64 64)⟩,⟨(R Z948 u67 67),(R (R Z1715 u2 2) u36 36),(R Z2511 u53 53),Z3375⟩⟩,⟨⟨⟨Z427,Z3703,Z427,Z427⟩,Z1163,(R u7 Z1978 7),(R u117 Z2733 117)⟩,⟨⟨(R Z628 u69 69),Z3886,(R Z628 u69 69),(R Z628 u69 69)⟩,(R Z1373 u123 123),(R u44 Z2235 44),Z2862⟩,⟨⟨(R u65 Z830 65),(R (R Z4096 u32 32) u96 96),(R u65 Z830 65),(R u65 Z830 65)⟩,Z1516,Z2380,(R (R Z3232 u59 59) u64 64)⟩,⟨Z985,(R u100 Z1775 100),(R Z2567 u58 58),Z3441⟩⟩,⟨⟨⟨(R Z468 u66 66),Z3767,(R Z468 u66 66),(R Z468 u66 66)⟩,(R u57 Z1225 57),(R (R Z2033 u8 8) u36 36),Z2771⟩,⟨⟨(R u70 Z668 70),Z4033,(R u70 Z668 70),(R u70 Z668 70)⟩,Z1405,Z2303,Z2908⟩,⟨⟨Z876,Z4137,Z876,Z876⟩,(R Z1558 u32 32),(R u107 Z2414 107),Z3295⟩,⟨(R u117 Z1034 117),(R u100 Z1841 100),(R Z2615 u59 59),Z3509⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z3519,(R u1 Z16 1),(R u1 Z16 1)⟩,(R u117 Z1043 117),(R (R u100 Z1851 100) u108 108),Z2633⟩,⟨⟨Z477,Z3778,Z477,Z477⟩,(R u57 Z1235 57),(R u100 Z2048 100),(R u117 Z2783 117)⟩,⟨⟨(R u70 Z677 70),Z4040,(R u70 Z677 70),(R u70 Z677 70)⟩,Z1416,Z2313,(R u57 Z2924 57)⟩,⟨⟨Z886,Z4143,Z886,Z886⟩,Z1576,(R u107 Z2420 107),Z3304⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3581,(R u70 Z279 70),(R u70 Z279 70)⟩,(R u70 Z1091 70),(R u6 Z1912 6),Z2662⟩,⟨⟨(R u44 Z543 44),Z3833,(R u44 Z543 44),(R u44 Z543 44)⟩,(R Z1292 u58 58),(R u121 (R u107 Z2104 107) 121),Z2812⟩,⟨⟨(R u71 Z723 71),Z4061,(R u71 Z723 71),(R u71 Z723 71)⟩,Z1454,Z2341,(R (R (R Z3102 u108 108) u122 122) u123 123)⟩,⟨⟨Z926,Z4165,Z926,Z926⟩,(R u65 Z1670 65),(R Z2482 u108 108),Z3328⟩⟩,⟨⟨⟨(R u1 Z386 1),Z3642,(R u1 Z386 1),(R u1 Z386 1)⟩,(R u7 Z1130 7),(R u70 Z1949 70),Z2688⟩,⟨⟨(R Z602 u5 5),Z3875,(R Z602 u5 5),(R Z602 u5 5)⟩,(R Z1346 u59 59),(R (R Z2166 u108 108) u122 122),Z2841⟩,⟨⟨(R u1 Z798 1),Z4082,(R u1 Z798 1),(R u1 Z798 1)⟩,Z1487,Z2366,Z3198⟩,⟨Z953,Z1725,(R u121 (R u117 Z2525 117) 121),Z3384⟩⟩,⟨⟨⟨(R Z443 u2 2),Z3733,(R Z443 u2 2),(R Z443 u2 2)⟩,Z1190,(R u71 Z1994 71),(R (R u117 Z2747 117) u125 125)⟩,⟨⟨(R u6 Z638 6),(R (R Z4019 u32 32) u96 96),(R u6 Z638 6),(R u6 Z638 6)⟩,Z1379,(R u44 (R (R Z2248 u36 36) u43 43) 44),(R Z2881 u64 64)⟩,⟨⟨Z845,Z4114,Z845,Z845⟩,(R Z1529 u96 96),Z2390,Z3245⟩,⟨Z994,Z1784,Z2583,Z3469⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3545,(R u65 Z32 65),(R u65 Z32 65)⟩,Z1057,(R (R Z1875 u5 5) u53 53),(R Z2644 u123 123)⟩,⟨⟨(R u107 Z504 107),Z3786,(R u107 Z504 107),(R u107 Z504 107)⟩,(R u121 Z1251 121),Z2064,(R u117 Z2787 117)⟩,⟨⟨(R u7 Z694 7),Z4045,(R u7 Z694 7),(R u7 Z694 7)⟩,(R Z1423 u96 96),(R Z2325 u125 125),(R u57 Z2928 57)⟩,⟨⟨(R Z895 u66 66),Z4147,(R Z895 u66 66),(R Z895 u66 66)⟩,(R Z1582 u96 96),(R u107 Z2425 107),(R Z3314 u96 96)⟩⟩,⟨⟨⟨(R u7 Z297 7),Z3596,(R u7 Z297 7),(R u7 Z297 7)⟩,(R u70 Z1100 70),(R u6 Z1920 6),(R u100 Z2676 100)⟩,⟨⟨Z559,Z3854,Z559,Z559⟩,Z1309,Z2117,Z2823⟩,⟨⟨(R u71 Z730 71),Z4066,(R u71 Z730 71),(R u71 Z730 71)⟩,Z1462,Z2346,(R u57 Z3111 57)⟩,⟨Z933,(R u65 Z1679 65),(R Z2487 u108 108),Z3339⟩⟩,⟨⟨⟨(R u65 Z403 65),Z3663,(R u65 Z403 65),(R u65 Z403 65)⟩,(R u71 Z1148 71),(R u7 Z1962 7),(R u100 Z2692 100)⟩,⟨⟨Z613,Z3879,Z613,Z613⟩,Z1351,(R u107 Z2209 107),(R u117 Z2846 117)⟩,⟨⟨(R u1 Z808 1),Z4087,(R u1 Z808 1),(R u1 Z808 1)⟩,Z1499,Z2371,(R (R Z3206 u122 122) u125 125)⟩,⟨Z969,(R u100 Z1733 100),(R u121 (R u117 Z2532 117) 121),Z3390⟩⟩,⟨⟨⟨Z453,Z3752,Z453,Z453⟩,(R (R Z1210 u72 72) u96 96),(R u71 Z2002 71),(R (R u117 Z2752 117) u125 125)⟩,⟨⟨(R u6 Z650 6),Z4025,(R u6 Z650 6),(R u6 Z650 6)⟩,Z1389,Z2280,Z2888⟩,⟨⟨Z858,Z4119,Z858,Z858⟩,Z1534,(R Z2404 u43 43),(R (R Z3259 u123 123) u125 125)⟩,⟨Z1001,(R u100 Z1828 100),(R Z2591 u122 122),Z3479⟩⟩⟩,⟨⟨⟨⟨(R u100 Z187 100),Z3563,(R u100 Z187 100),(R u100 Z187 100)⟩,(R u6 Z1069 6),(R u117 Z1886 117),Z2648⟩,⟨⟨Z512,Z3818,Z512,Z512⟩,(R u121 Z1258 121),(R u57 Z2081 57),Z2792⟩,⟨⟨(R u7 Z701 7),Z4049,(R u7 Z701 7),(R u7 Z701 7)⟩,Z1428,Z2329,(R u121 Z2944 121)⟩,⟨⟨Z902,Z4152,Z902,Z902⟩,Z1640,(R u44 Z2436 44),Z3318⟩⟩,⟨⟨⟨(R u71 Z313 71),Z3608,(R u71 Z313 71),(R u71 Z313 71)⟩,Z1110,(R u6 Z1925 6),Z2680⟩,⟨⟨(R Z577 u108 108),Z3861,(R Z577 u108 108),(R Z577 u108 108)⟩,(R Z1319 u122 122),(R u44 Z2128 44),(R u117 Z2833 117)⟩,⟨⟨(R (R Z760 u8 8) u32 32),Z4071,(R (R Z760 u8 8) u32 32),(R (R Z760 u8 8) u32 32)⟩,Z1471,Z2357,(R u57 Z3124 57)⟩,⟨Z942,Z1693,(R u57 Z2497 57),Z3357⟩⟩,⟨⟨⟨Z417,Z3690,Z417,Z417⟩,(R u71 Z1155 71),(R u7 Z1974 7),(R u117 Z2729 117)⟩,⟨⟨Z622,Z3883,Z622,Z622⟩,(R Z1370 u123 123),(R (R (R u107 Z2220 107) u108 108) u123 123),Z2857⟩,⟨⟨(R u65 Z824 65),(R (R Z4093 u32 32) u96 96),(R u65 Z824 65),(R u65 Z824 65)⟩,Z1512,Z2377,(R Z3210 u122 122)⟩,⟨Z976,(R (R (R Z1768 u3 3) u36 36) u43 43),(R Z2562 u58 58),Z3417⟩⟩,⟨⟨⟨Z460,Z3762,Z460,Z460⟩,Z1216,Z2013,Z2767⟩,⟨⟨(R u70 Z661 70),Z4030,(R u70 Z661 70),(R u70 Z661 70)⟩,(R Z1400 u32 32),Z2300,Z2902⟩,⟨⟨Z872,Z4132,Z872,Z872⟩,Z1552,Z2411,Z3291⟩,⟨(R (R Z1027 u5 5) u53 53),(R u100 Z1835 100),Z2595,Z3501⟩⟩⟩,⟨⟨⟨⟨(R u6 Z263 6),Z3570,(R u6 Z263 6),(R u6 Z263 6)⟩,(R u6 Z1076 6),(R u117 Z1895 117),Z2654⟩,⟨⟨(R Z521 u67 67),Z3827,(R Z521 u67 67),(R Z521 u67 67)⟩,Z1269,(R u121 Z2096 121),Z2797⟩,⟨⟨(R u71 Z714 71),Z4056,(R u71 Z714 71),(R u71 Z714 71)⟩,Z1440,Z2335,Z3096⟩,⟨⟨Z916,Z4157,Z916,Z916⟩,(R u1 Z1653 1),Z2463,Z3323⟩⟩,⟨⟨⟨(R u1 Z373 1),Z3623,(R u1 Z373 1),(R u1 Z373 1)⟩,(R u7 Z1124 7),(R u70 Z1941 70),Z2684⟩,⟨⟨Z590,Z3866,Z590,Z590⟩,Z1324,Z2150,Z2837⟩,⟨⟨(R (R Z789 u72 72) u96 96),Z4076,(R (R Z789 u72 72) u96 96),(R (R Z789 u72 72) u96 96)⟩,(R Z1479 u125 125),Z2361,(R (R Z3180 u58 58) u64 64)⟩,⟨(R Z949 u67 67),(R (R Z1716 u2 2) u36 36),(R u121 Z2516 121),Z3376⟩⟩,⟨⟨⟨Z431,Z3708,Z431,Z431⟩,Z1170,Z1979,(R u117 Z2736 117)⟩,⟨⟨(R Z630 u69 69),Z4015,(R Z630 u69 69),(R Z630 u69 69)⟩,(R Z1374 u123 123),(R u44 Z2236 44),Z2863⟩,⟨⟨(R u65 Z832 65),(R (R Z4098 u32 32) u96 96),(R u65 Z832 65),(R u65 Z832 65)⟩,Z1517,Z2381,(R (R Z3233 u59 59) u64 64)⟩,⟨Z986,(R u107 (R u100 Z1777 100) 107),Z2568,Z3443⟩⟩,⟨⟨⟨(R Z469 u66 66),Z3773,(R Z469 u66 66),(R Z469 u66 66)⟩,(R u57 Z1226 57),(R (R Z2034 u8 8) u36 36),(R Z2776 u53 53)⟩,⟨⟨(R u70 Z670 70),Z4034,(R u70 Z670 70),(R u70 Z670 70)⟩,Z1409,Z2304,Z2909⟩,⟨⟨Z878,Z4138,Z878,Z878⟩,Z1571,(R u107 Z2415 107),Z3296⟩,⟨Z1035,(R (R u100 Z1846 100) u108 108),(R Z2616 u59 59),Z3510⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),Z3521,(R u1 Z17 1),(R u1 Z17 1)⟩,(R u117 Z1045 117),Z1852,Z2639⟩,⟨⟨Z480,Z3780,Z480,Z480⟩,Z1237,(R u100 Z2049 100),(R u117 Z2784 117)⟩,⟨⟨(R u70 Z679 70),Z4041,(R u70 Z679 70),(R u70 Z679 70)⟩,Z1417,Z2317,(R u57 Z2925 57)⟩,⟨⟨Z889,Z4144,Z889,Z889⟩,Z1578,(R u107 Z2421 107),Z3307⟩⟩,⟨⟨⟨(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),Z3589,(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72)⟩,(R u70 Z1093 70),(R u6 Z1914 6),Z2665⟩,⟨⟨Z554,Z3835,Z554,Z554⟩,(R Z1293 u58 58),(R u121 (R u107 Z2106 107) 121),Z2813⟩,⟨⟨(R u71 Z726 71),Z4062,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1456,Z2342,(R (R Z3103 u108 108) u123 123)⟩,⟨⟨Z928,Z4166,Z928,Z928⟩,(R u65 Z1673 65),(R Z2483 u108 108),Z3331⟩⟩,⟨⟨⟨(R u65 Z396 65),Z3644,(R u65 Z396 65),(R u65 Z396 65)⟩,(R u71 Z1139 71),(R u70 Z1950 70),(R u100 Z2689 100)⟩,⟨⟨Z609,Z3876,Z609,Z609⟩,(R Z1347 u59 59),(R (R Z2167 u108 108) u122 122),(R u117 Z2843 117)⟩,⟨⟨(R u1 Z800 1),Z4083,(R u1 Z800 1),(R u1 Z800 1)⟩,Z1488,Z2367,Z3199⟩,⟨Z956,Z1727,(R u121 Z2528 121),Z3385⟩⟩,⟨⟨⟨Z448,Z3735,Z448,Z448⟩,Z1193,(R u71 Z1997 71),(R (R u117 Z2748 117) u125 125)⟩,⟨⟨(R u6 Z641 6),Z4021,(R u6 Z641 6),(R u6 Z641 6)⟩,Z1383,(R u44 (R Z2249 u36 36) 44),(R Z2883 u64 64)⟩,⟨⟨Z847,Z4115,Z847,Z847⟩,(R Z1530 u96 96),Z2392,Z3246⟩,⟨Z998,(R u107 Z1786 107),Z2586,Z3470⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3546,(R u65 Z33 65),(R u65 Z33 65)⟩,(R u6 Z1063 6),Z1879,(R Z2645 u123 123)⟩,⟨⟨Z506,Z3787,Z506,Z506⟩,(R u121 Z1252 121),(R u57 Z2070 57),(R u117 Z2788 117)⟩,⟨⟨(R u7 Z695 7),Z4046,(R u7 Z695 7),(R u7 Z695 7)⟩,(R Z1424 u96 96),(R Z2326 u125 125),(R (R (R u57 Z2929 57) u58 58) u59 59)⟩,⟨⟨(R Z896 u66 66),Z4149,(R Z896 u66 66),(R Z896 u66 66)⟩,(R Z1583 u96 96),(R u107 Z2427 107),(R Z3315 u96 96)⟩⟩,⟨⟨⟨(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),Z3598,(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8)⟩,(R u70 Z1102 70),(R u6 Z1921 6),Z2677⟩,⟨⟨Z561,Z3858,Z561,Z561⟩,Z1312,Z2122,Z2824⟩,⟨⟨(R u71 Z732 71),Z4068,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1465,Z2348,(R u57 Z3112 57)⟩,⟨Z935,(R u65 Z1682 65),Z2488,Z3341⟩⟩,⟨⟨⟨(R u65 Z405 65),Z3670,(R u65 Z405 65),(R u65 Z405 65)⟩,(R u71 Z1150 71),(R u7 Z1965 7),(R u100 Z2693 100)⟩,⟨⟨Z616,Z3880,Z616,Z616⟩,Z1353,(R u107 Z2214 107),(R u117 Z2847 117)⟩,⟨⟨(R u1 Z811 1),Z4088,(R u1 Z811 1),(R u1 Z811 1)⟩,Z1500,Z2372,(R (R Z3207 u122 122) u125 125)⟩,⟨Z972,Z1736,Z2541,Z3412⟩⟩,⟨⟨⟨Z454,Z3754,Z454,Z454⟩,(R (R Z1213 u72 72) u96 96),(R u71 Z2003 71),Z2753⟩,⟨⟨(R u6 Z651 6),Z4026,(R u6 Z651 6),(R u6 Z651 6)⟩,Z1390,Z2283,Z2890⟩,⟨⟨Z860,Z4120,Z860,Z860⟩,Z1547,(R Z2407 u43 43),(R (R Z3260 u123 123) u125 125)⟩,⟨Z1002,(R u100 Z1829 100),(R Z2592 u122 122),Z3491⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z188 u66 66) u67 67) u72 72),Z3564,(R (R (R Z188 u66 66) u67 67) u72 72),(R (R (R Z188 u66 66) u67 67) u72 72)⟩,(R u6 Z1071 6),Z1889,Z2649⟩,⟨⟨(R u107 Z513 107),Z3823,(R u107 Z513 107),(R u107 Z513 107)⟩,(R u121 Z1260 121),(R u57 Z2083 57),Z2793⟩,⟨⟨(R u7 Z703 7),(R (R Z4050 u32 32) u96 96),(R u7 Z703 7),(R u7 Z703 7)⟩,Z1430,Z2330,(R (R (R (R u121 Z2945 121) u122 122) u123 123) u125 125)⟩,⟨⟨Z905,Z4154,Z905,Z905⟩,(R u1 Z1644 1),Z2437,Z3319⟩⟩,⟨⟨⟨(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),Z3610,(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72)⟩,(R u7 Z1116 7),(R u70 Z1935 70),(R u100 Z2681 100)⟩,⟨⟨(R Z578 u108 108),Z3862,(R Z578 u108 108),(R Z578 u108 108)⟩,(R Z1320 u122 122),(R u44 Z2130 44),(R u117 Z2834 117)⟩,⟨⟨Z772,Z4073,Z772,Z772⟩,(R Z1476 u125 125),Z2358,Z3158⟩,⟨(R Z945 u67 67),Z1701,(R u57 Z2502 57),Z3372⟩⟩,⟨⟨⟨Z421,Z3696,Z421,Z421⟩,(R u71 Z1156 71),(R u7 Z1976 7),(R u117 Z2730 117)⟩,⟨⟨Z625,Z3884,Z625,Z625⟩,(R Z1371 u123 123),(R (R (R u107 Z2221 107) u108 108) u123 123),Z2859⟩,⟨⟨(R u65 Z826 65),(R (R Z4094 u32 32) u96 96),(R u65 Z826 65),(R u65 Z826 65)⟩,Z1513,Z2378,Z3211⟩,⟨Z977,(R (R (R Z1771 u3 3) u36 36) u43 43),(R Z2563 u58 58),Z3424⟩⟩,⟨⟨⟨Z463,Z3763,Z463,Z463⟩,(R u57 Z1220 57),Z2019,Z2768⟩,⟨⟨(R u70 Z664 70),Z4031,(R u70 Z664 70),(R u70 Z664 70)⟩,Z1403,Z2301,Z2903⟩,⟨⟨Z873,Z4133,Z873,Z873⟩,Z1553,Z2412,Z3292⟩,⟨(R (R Z1028 u5 5) u53 53),(R u100 Z1837 100),Z2601,Z3505⟩⟩⟩,⟨⟨⟨⟨(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),Z3572,(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8)⟩,(R u6 Z1077 6),(R Z1900 u69 69),Z2656⟩,⟨⟨Z527,Z3828,Z527,Z527⟩,Z1274,(R u121 Z2098 121),Z2805⟩,⟨⟨(R u71 Z717 71),Z4057,(R u71 Z717 71),(R u71 Z717 71)⟩,Z1450,Z2337,(R (R (R Z3099 u108 108) u122 122) u123 123)⟩,⟨⟨(R Z919 u3 3),Z4162,(R Z919 u3 3),(R Z919 u3 3)⟩,(R u1 Z1656 1),Z2464,Z3324⟩⟩,⟨⟨⟨(R u1 Z377 1),Z3633,(R u1 Z377 1),(R u1 Z377 1)⟩,(R u7 Z1126 7),(R u70 Z1944 70),(R u100 Z2685 100)⟩,⟨⟨Z596,Z3868,Z596,Z596⟩,Z1333,Z2161,Z2838⟩,⟨⟨(R (R Z790 u72 72) u96 96),(R (R Z4077 u32 32) u96 96),(R (R Z790 u72 72) u96 96),(R (R Z790 u72 72) u96 96)⟩,(R Z1480 u125 125),Z2362,(R (R Z3181 u58 58) u64 64)⟩,⟨(R Z950 u67 67),(R u100 Z1721 100),(R u121 (R u117 Z2519 117) 121),Z3378⟩⟩,⟨⟨⟨Z433,Z3710,Z433,Z433⟩,Z1176,(R u71 Z1988 71),(R u117 Z2738 117)⟩,⟨⟨(R Z631 u69 69),Z4016,(R Z631 u69 69),(R Z631 u69 69)⟩,Z1375,(R u44 Z2239 44),Z2871⟩,⟨⟨(R u65 Z834 65),(R (R Z4099 u32 32) u96 96),(R u65 Z834 65),(R u65 Z834 65)⟩,Z1525,Z2382,(R (R Z3234 u59 59) u64 64)⟩,⟨Z989,(R u100 Z1778 100),Z2570,Z3445⟩⟩,⟨⟨⟨(R Z472 u66 66),Z3774,(R Z472 u66 66),(R Z472 u66 66)⟩,(R u57 Z1229 57),(R u100 Z2042 100),(R u117 Z2780 117)⟩,⟨⟨(R u70 Z673 70),(R (R Z4035 u32 32) u96 96),(R u70 Z673 70),(R u70 Z673 70)⟩,Z1410,Z2306,Z2910⟩,⟨⟨Z880,Z4139,Z880,Z880⟩,Z1572,Z2416,Z3298⟩,⟨(R u117 Z1037 117),(R (R u100 Z1847 100) u108 108),(R Z2618 u59 59),Z3512⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),Z3522,(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5)⟩,(R u117 Z1048 117),Z1857,(R Z2641 u123 123)⟩,⟨⟨(R (R Z496 u3 3) u43 43),Z3783,(R (R Z496 u3 3) u43 43),(R (R Z496 u3 3) u43 43)⟩,(R u121 Z1246 121),(R u100 Z2054 100),(R u117 Z2785 117)⟩,⟨⟨Z682,Z4042,Z682,Z682⟩,Z1421,Z2320,(R u57 Z2926 57)⟩,⟨⟨(R Z892 u66 66),Z4145,(R Z892 u66 66),(R Z892 u66 66)⟩,Z1579,Z2422,(R Z3312 u96 96)⟩⟩,⟨⟨⟨(R u7 Z295 7),Z3591,(R u7 Z295 7),(R u7 Z295 7)⟩,(R u70 Z1095 70),(R u6 Z1915 6),Z2674⟩,⟨⟨Z555,Z3837,Z555,Z555⟩,(R Z1294 u58 58),(R u121 Z2107 121),Z2814⟩,⟨⟨(R u71 Z727 71),Z4063,(R u71 Z727 71),(R u71 Z727 71)⟩,Z1457,Z2343,(R (R Z3104 u108 108) u122 122)⟩,⟨⟨Z929,Z4167,Z929,Z929⟩,(R u65 Z1675 65),(R Z2484 u108 108),Z3333⟩⟩,⟨⟨⟨(R u65 Z399 65),Z3645,(R u65 Z399 65),(R u65 Z399 65)⟩,(R u71 Z1142 71),(R u70 Z1951 70),(R u100 Z2690 100)⟩,⟨⟨Z610,Z3877,Z610,Z610⟩,(R Z1348 u59 59),(R Z2168 u122 122),(R u117 Z2844 117)⟩,⟨⟨(R u1 Z802 1),Z4084,(R u1 Z802 1),(R u1 Z802 1)⟩,Z1490,Z2368,Z3200⟩,⟨Z962,(R u100 Z1730 100),(R u121 Z2529 121),Z3386⟩⟩,⟨⟨⟨Z450,Z3737,Z450,Z450⟩,Z1196,(R u71 Z1999 71),(R (R u117 Z2750 117) u125 125)⟩,⟨⟨(R u6 Z642 6),Z4023,(R u6 Z642 6),(R u6 Z642 6)⟩,Z1384,Z2276,(R Z2884 u64 64)⟩,⟨⟨Z854,Z4116,Z854,Z854⟩,(R Z1531 u96 96),Z2396,Z3247⟩,⟨Z999,(R u107 Z1789 107),(R Z2588 u122 122),Z3472⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),Z3550,(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69)⟩,(R u6 Z1065 6),(R u117 Z1881 117),(R Z2646 u123 123)⟩,⟨⟨(R u107 Z507 107),Z3789,(R u107 Z507 107),(R u107 Z507 107)⟩,(R u121 Z1255 121),(R u57 Z2072 57),Z2790⟩,⟨⟨(R u7 Z697 7),Z4047,(R u7 Z697 7),(R u7 Z697 7)⟩,(R Z1426 u96 96),(R Z2327 u125 125),(R u121 Z2942 121)⟩,⟨⟨(R Z897 u66 66),Z4150,(R Z897 u66 66),(R Z897 u66 66)⟩,(R Z1584 u96 96),Z2432,(R Z3316 u96 96)⟩⟩,⟨⟨⟨(R u71 Z311 71),Z3602,(R u71 Z311 71),(R u71 Z311 71)⟩,(R u70 Z1103 70),(R u6 Z1923 6),Z2678⟩,⟨⟨Z567,Z3859,Z567,Z567⟩,(R Z1317 u122 122),Z2124,(R Z2829 u53 53)⟩,⟨⟨Z735,Z4069,Z735,Z735⟩,Z1466,Z2351,(R u57 Z3117 57)⟩,⟨Z937,(R u65 Z1684 65),(R u57 Z2490 57),Z3351⟩⟩,⟨⟨⟨(R u65 Z408 65),Z3684,(R u65 Z408 65),(R u65 Z408 65)⟩,(R u71 Z1152 71),(R u7 Z1967 7),Z2695⟩,⟨⟨Z618,Z3881,Z618,Z618⟩,Z1360,(R (R (R u107 Z2217 107) u108 108) u123 123),Z2849⟩,⟨⟨Z814,Z4089,Z814,Z814⟩,(R Z1502 u32 32),Z2374,(R Z3208 u125 125)⟩,⟨Z973,(R Z1744 u66 66),Z2542,Z3413⟩⟩,⟨⟨⟨Z457,Z3756,Z457,Z457⟩,(R (R Z1214 u72 72) u96 96),(R u71 Z2004 71),Z2764⟩,⟨⟨(R u6 Z653 6),Z4028,(R u6 Z653 6),(R u6 Z653 6)⟩,Z1391,Z2297,Z2896⟩,⟨⟨Z863,Z4121,Z863,Z863⟩,Z1549,(R u107 Z2409 107),(R Z3261 u125 125)⟩,⟨Z1003,(R u100 Z1831 100),(R Z2593 u122 122),Z3495⟩⟩⟩,⟨⟨⟨⟨(R u6 Z261 6),Z3566,(R u6 Z261 6),(R u6 Z261 6)⟩,(R u6 Z1073 6),(R u117 Z1890 117),Z2651⟩,⟨⟨(R u107 Z516 107),Z3825,(R u107 Z516 107),(R u107 Z516 107)⟩,(R u121 Z1261 121),(R Z2086 u43 43),Z2794⟩,⟨⟨(R u7 Z704 7),Z4052,(R u7 Z704 7),(R u7 Z704 7)⟩,Z1431,Z2332,Z3052⟩,⟨⟨Z907,Z4155,Z907,Z907⟩,(R u1 Z1647 1),(R u44 Z2440 44),Z3320⟩⟩,⟨⟨⟨Z368,Z3613,Z368,Z368⟩,(R u7 Z1118 7),(R u70 Z1938 70),Z2682⟩,⟨⟨(R Z579 u108 108),Z3863,(R Z579 u108 108),(R Z579 u108 108)⟩,(R Z1321 u122 122),(R u44 Z2132 44),(R u117 Z2835 117)⟩,⟨⟨Z778,Z4074,Z778,Z778⟩,(R Z1477 u125 125),Z2359,Z3167⟩,⟨(R Z947 u67 67),Z1710,(R u57 Z2503 57),Z3373⟩⟩,⟨⟨⟨Z424,Z3701,Z424,Z424⟩,Z1158,(R u7 Z1977 7),(R u117 Z2732 117)⟩,⟨⟨(R Z627 u69 69),Z3885,(R Z627 u69 69),(R Z627 u69 69)⟩,(R Z1372 u123 123),(R (R u107 Z2222 107) u123 123),Z2860⟩,⟨⟨(R u65 Z828 65),(R (R Z4095 u32 32) u96 96),(R u65 Z828 65),(R u65 Z828 65)⟩,Z1514,Z2379,Z3231⟩,⟨Z981,(R u107 (R u100 Z1774 100) 107),(R Z2565 u58 58),Z3425⟩⟩,⟨⟨⟨Z466,Z3765,Z466,Z466⟩,(R u57 Z1223 57),Z2025,Z2770⟩,⟨⟨(R u70 Z667 70),Z4032,(R u70 Z667 70),(R u70 Z667 70)⟩,Z1404,Z2302,Z2907⟩,⟨⟨Z875,Z4134,Z875,Z875⟩,(R Z1555 u32 32),(R u107 Z2413 107),Z3293⟩,⟨Z1032,(R u100 Z1838 100),Z2607,Z3506⟩⟩⟩,⟨⟨⟨⟨(R u70 Z277 70),Z3574,(R u70 Z277 70),(R u70 Z277 70)⟩,(R u70 Z1086 70),Z1905,Z2658⟩,⟨⟨(R u44 Z540 44),Z3829,(R u44 Z540 44),(R u44 Z540 44)⟩,Z1277,(R u121 Z2100 121),Z2806⟩,⟨⟨(R u71 Z720 71),Z4059,(R u71 Z720 71),(R u71 Z720 71)⟩,Z1451,Z2339,(R (R Z3100 u122 122) u123 123)⟩,⟨⟨(R Z924 u3 3),Z4163,(R Z924 u3 3),(R Z924 u3 3)⟩,(R u1 Z1659 1),Z2469,Z3325⟩⟩,⟨⟨⟨(R u1 Z379 1),Z3635,(R u1 Z379 1),(R u1 Z379 1)⟩,(R u7 Z1127 7),(R u70 Z1946 70),Z2686⟩,⟨⟨Z599,Z3873,Z599,Z599⟩,(R Z1344 u59 59),(R (R Z2164 u108 108) u122 122),Z2839⟩,⟨⟨(R (R Z791 u72 72) u96 96),Z4079,(R (R Z791 u72 72) u96 96),(R (R Z791 u72 72) u96 96)⟩,Z1481,Z2363,(R Z3182 u64 64)⟩,⟨Z951,(R u100 Z1722 100),(R u121 Z2522 121),Z3380⟩⟩,⟨⟨⟨Z437,Z3725,Z437,Z437⟩,(R (R Z1184 u8 8) u32 32),(R u71 Z1991 71),(R u117 Z2739 117)⟩,⟨⟨Z633,Z4017,Z633,Z633⟩,Z1377,(R u44 Z2242 44),Z2875⟩,⟨⟨(R u65 Z835 65),(R (R Z4100 u32 32) u96 96),(R u65 Z835 65),(R u65 Z835 65)⟩,Z1526,Z2385,(R (R Z3236 u59 59) u64 64)⟩,⟨Z991,(R u107 (R u100 Z1780 100) 107),Z2579,Z3446⟩⟩,⟨⟨⟨(R Z473 u66 66),Z3775,(R Z473 u66 66),(R Z473 u66 66)⟩,(R u57 Z1232 57),(R u100 Z2043 100),(R u117 Z2781 117)⟩,⟨⟨(R u70 Z674 70),Z4037,(R u70 Z674 70),(R u70 Z674 70)⟩,Z1411,Z2307,Z2911⟩,⟨⟨Z882,Z4140,Z882,Z882⟩,Z1573,Z2418,Z3301⟩,⟨(R u117 Z1039 117),(R (R u100 Z1849 100) u108 108),(R Z2619 u59 59),Z3515⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2441140 ok2441140)
