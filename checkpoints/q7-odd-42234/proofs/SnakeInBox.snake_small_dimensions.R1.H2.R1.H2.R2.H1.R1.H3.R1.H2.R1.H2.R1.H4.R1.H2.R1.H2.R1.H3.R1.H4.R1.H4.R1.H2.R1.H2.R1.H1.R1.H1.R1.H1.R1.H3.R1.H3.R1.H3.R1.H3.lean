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
private def s2471401 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3359031) (lf 155653) (lf 155653)) (node (lf 127005338427555) (lf 131953475846196) (lf 127005338427555) (lf 127005338427555)) (lf 4765294659) (lf 16175145129)) (node (node (lf 1695919) (lf 3375461) (lf 1695919) (lf 1695919)) (node (lf 3154468903) (lf 136355548954736) (lf 3154468903) (lf 3154468903)) (lf 6376005711) (lf 140203773485263)) (node (node (lf 32437539397651) (lf 10200743941) (lf 32437539397651) (lf 32437539397651)) (lf 11437260579666835849238) (lf 68725718605853) (lf 141304224653533)) (node (node (lf 87046200935750735069642768) (lf 10201735192) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (lf 4094124077) (lf 59930430971941) (lf 3260685))) (node (node (node (lf 1220741) (lf 3408193) (lf 1220741) (lf 1220741)) (node (lf 89464347826474012186542088) (lf 12482986042) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (lf 1468229558850871302) (lf 68726792429645)) (node (node (lf 1220629) (lf 3211631) (lf 1220629) (lf 1220629)) (lf 8781505959783715651750) (lf 16040845519) (lf 13577312605488510992464)) (node (node (lf 2214830101) (lf 15301640197) (lf 2214830101) (lf 2214830101)) (lf 3825655833) (lf 69825498701915) (lf 14093884496544365527102)) (node (node (lf 11476967587) (lf 15302008932) (lf 11476967587) (lf 11476967587)) (lf 103916399665325) (lf 1892455) (lf 3162391))) (node (node (node (lf 237585) (lf 3244363) (lf 237585) (lf 237585)) (node (lf 129204227498147) (lf 16912449620) (lf 129204227498147) (lf 129204227498147)) (lf 50033081294923) (lf 132507057823917)) (node (node (lf 30238650327059) (lf 3252619) (lf 30238650327059) (lf 30238650327059)) (lf 3959857203) (lf 1827015) (lf 9445818464107209818288)) (node (node (lf 14832607389) (lf 1187975) (lf 14832607389) (lf 14832607389)) (lf 101717107974313) (lf 1843297) (lf 141304224751857)) (node (node (lf 99517145063587) (lf 102264782405656) (lf 99517145063587) (lf 99517145063587)) (lf 8523341883) (lf 127558852591782) (lf 3293473))) (node (node (node (lf 1679533) (lf 3277145) (lf 1679533) (lf 1679533)) (node (lf 7315365933) (lf 139653010145376) (lf 7315365933) (lf 7315365933)) (lf 7315497029) (lf 69826438291503)) (node (node (lf 3825410069) (lf 3539325) (lf 3825410069) (lf 3825410069)) (lf 11363446580124630417428) (lf 67626206978075) (lf 8523849851)) (node (node (lf 12819112095) (lf 15033491552) (lf 12819112095) (lf 12819112095)) (lf 94902964506261946789871642) (lf 1013431976714698912) (lf 3285391)) (node (node (lf 30239724216359) (lf 123156577386536) (lf 30239724216359) (lf 30239724216359)) (lf 140200551866527) (lf 15638257893) (lf 3195179)))) (node (node (node (node (lf 548883) (lf 3522871) (lf 548883) (lf 548883)) (node (lf 8486285992611741450374) (lf 102266795671606) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 11880144576919061954627) (lf 131407546245291)) (node (node (lf 401425) (lf 3506533) (lf 401425) (lf 401425)) (node (lf 7449468967) (lf 139654620758136) (lf 7449468967) (lf 7449468967)) (lf 6375989319) (lf 9372026984762366017742)) (node (node (lf 50031738740763) (lf 12080021509) (lf 50031738740763) (lf 50031738740763)) (lf 105015642742935) (lf 68725987057693) (lf 140754468831452)) (node (node (lf 1008894837821505680) (lf 12080783412) (lf 1008894837821505680) (lf 1008894837821505680)) (lf 33539064504349) (lf 13134568226422340206628) (lf 3211535))) (node (node (node (lf 73735) (lf 3547567) (lf 73735) (lf 73735)) (node (lf 97318121808009) (lf 15704997946) (lf 97318121808009) (lf 97318121808009)) (lf 15503843527) (lf 13429788191944442740780)) (node (node (lf 46731190542357) (lf 3375473) (lf 46731190542357) (lf 46731190542357)) (lf 7583703087) (lf 62128917192781) (lf 13577312605488242360368)) (node (node (lf 6241361941) (lf 1916933) (lf 6241361941) (lf 6241361941)) (lf 66524279136281) (lf 69825364451407) (lf 140203773386943)) (node (node (lf 29139809902627) (lf 1917073) (lf 29139809902627) (lf 29139809902627)) (lf 139100906021021) (lf 61029808365607) (lf 3424537))) (node (node (node (lf 368669) (lf 3178833) (lf 368669) (lf 368669)) (node (lf 129205167055019) (lf 15435874394) (lf 129205167055019) (lf 129205167055019)) (lf 129206509478091) (lf 139104127590573)) (node (node (lf 10256632915856606773254) (lf 3449251) (lf 10256632915856606773254) (lf 10256632915856606773254)) (lf 3691405347) (lf 14899789974) (lf 1007667)) (node (node (lf 2214846487) (lf 11275395112) (lf 2214846487) (lf 2214846487)) (lf 136901614297257) (lf 6510338081) (lf 1157564759124410608)) (node (node (lf 125906229436579) (lf 125354526933016) (lf 125906229436579) (lf 125906229436579)) (lf 8523341871) (lf 62129454243941) (lf 3309861))) (node (node (node (lf 647185) (lf 3490139) (lf 647185) (lf 647185)) (node (lf 15906218155) (lf 136354743648356) (lf 15906218155) (lf 15906218155)) (lf 13758980293) (lf 132507192090855)) (node (node (lf 101715631349911) (lf 3441023) (lf 101715631349911) (lf 101715631349911)) (lf 103915996881045) (lf 12765696389844770185242) (lf 8523833403)) (node (node (lf 14966579355) (lf 15436144742) (lf 14966579355) (lf 14966579355)) (lf 94905178115550791936065562) (lf 1153045214430625952) (lf 3416479)) (node (node (lf 56628540137507) (lf 131952670539816) (lf 56628540137507) (lf 56628540137507)) (lf 1144019321196298414) (lf 132506789404841) (lf 3178801)))) (node (node (node (node (lf 1335431) (lf 3440955) (lf 1335431) (lf 1335431)) (node (lf 1384489) (lf 125356540198966) (lf 1384489) (lf 1384489)) (lf 55531042086981) (lf 129758144315562)) (node (node (lf 1450129) (lf 3424615) (lf 1450129) (lf 1450129)) (lf 12819243183) (lf 14027448523) (lf 9372026984762097385646)) (node (node (lf 102815008792731) (lf 12482723845) (lf 102815008792731) (lf 102815008792731)) (lf 855785096552431766) (lf 139103322218701) (lf 1153060608667254972)) (node (node (lf 2885984291) (lf 12483436602) (lf 2885984291) (lf 2885984291)) (lf 4094074925) (lf 130307766132901) (lf 3326223))) (node (node (node (lf 1122439) (lf 3227973) (lf 1122439) (lf 1122439)) (node (lf 8560118009301034123428) (lf 139650460008506) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 15637995657) (lf 132507057873069)) (node (node (lf 83418980732527781374738436) (lf 3482023) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 7583703081) (lf 15101206733) (lf 141303419363561)) (node (node (lf 10537361557) (lf 16643981317) (lf 10537361557) (lf 10537361557)) (lf 31339638497305) (lf 15101321423) (lf 1153061708313116862)) (node (node (lf 29140078370853) (lf 16644186232) (lf 29140078370853) (lf 29140078370853)) (lf 1135011022429913260) (lf 13208364209916567371814) (lf 3277083))) (node (node (node (lf 1286289) (lf 3375445) (lf 1286289) (lf 1286289)) (node (lf 3020251173) (lf 16912449626) (lf 3020251173) (lf 3020251173)) (lf 5436448843) (lf 9298240007367613317292)) (node (node (lf 12282224791) (lf 3187075) (lf 12282224791) (lf 12282224791)) (lf 92484965266054652776169490) (lf 8120967193) (lf 206716307046456)) (node (node (lf 4228112411) (lf 12214919222) (lf 4228112411) (lf 4228112411)) (lf 136901614280857) (lf 12986944728738600452128) (lf 1157563659344281824)) (node (node (lf 125906229502117) (lf 136349643374616) (lf 125906229502117) (lf 125906229502117)) (lf 69823216705567) (lf 62129454243881) (lf 3309863))) (node (node (node (lf 1302673) (lf 3342687) (lf 1302673) (lf 1302673)) (node (lf 15906218149) (lf 131956831289446) (lf 15906218149) (lf 15906218149)) (lf 14832771277) (lf 140203907735783)) (node (node (lf 828750302635278484) (lf 57349) (lf 828750302635278484) (lf 828750302635278484)) (lf 103366241058964) (lf 53332555817045) (lf 68727731888189)) (node (node (lf 8191210140627843104918) (lf 16107233392) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 103916399583387) (lf 6913024067) (lf 3547567)) (node (node (lf 88859811120685952352403462) (lf 100067638165556) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (lf 4228358193) (lf 136905372803301) (lf 3227955)))) (node (node (node (node (lf 172037) (lf 3277119) (lf 172037) (lf 172037)) (node (lf 57727649128485) (lf 136351656640566) (lf 57727649128485) (lf 57727649128485)) (lf 125358017388676) (lf 62129722662989)) (node (node (lf 3422724115) (lf 3195245) (lf 3422724115) (lf 3422724115)) (lf 16040452267) (lf 14966972619) (lf 62129856946225)) (node (node (lf 2214830107) (lf 737285) (lf 2214830107) (lf 2214830107)) (lf 31339772813353) (lf 138553499295900) (lf 1720444884832075838)) (node (node (lf 3422871587) (lf 1187930) (lf 3422871587) (lf 3422871587)) (lf 8389107741) (lf 129757943210148) (lf 3178773))) (node (node (node (lf 1122313) (lf 3227975) (lf 1122313) (lf 1122313)) (node (lf 8560118009301034107016) (lf 15435874388) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 127556637982856) (lf 139104127639757)) (node (node (lf 98966516703364) (lf 3424627) (lf 98966516703364) (lf 98966516703364)) (lf 132503030833321) (lf 6241820741) (lf 132507057660081)) (node (node (lf 12684894365) (lf 17046683653) (lf 12684894365) (lf 12684894365)) (lf 8120639529) (lf 140202833862815) (lf 141304359002337)) (node (node (lf 88253503491431971867082756) (lf 17046839422) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 1564735) (lf 131407277777063) (lf 3178785))) (node (node (node (lf 1417349) (lf 3490133) (lf 1417349) (lf 1417349)) (node (lf 4094042157) (lf 15705309280) (lf 4094042157) (lf 4094042157)) (lf 5436448837) (lf 62129856897071)) (node (node (lf 1677910037) (lf 3416479) (lf 1677910037) (lf 1677910037)) (lf 33538661834773) (lf 52233044189259) (lf 17181909176)) (node (node (lf 6375858207) (lf 1106004) (lf 6375858207) (lf 6375858207)) (lf 1116994424628740248) (lf 123710025113761) (lf 3219847)) (node (node (lf 8412526040113757855876) (lf 100066832859176) (lf 8412526040113757855876) (lf 8412526040113757855876)) (lf 105015911309487) (lf 66527500738601) (lf 3424553))) (node (node (node (lf 1433735) (lf 3473761) (lf 1433735) (lf 1433735)) (node (lf 3288719403) (lf 16108044400) (lf 3288719403) (lf 3288719403)) (lf 15906611405) (lf 140203907735727)) (node (node (lf 1269787) (lf 139269) (lf 1269787) (lf 1269787)) (lf 34638307581975) (lf 51133398294605) (lf 1711436586065559612)) (node (node (lf 6509830175) (lf 16912539772) (lf 6509830175) (lf 6509830175)) (lf 103366643761306) (lf 57731139264549) (lf 3227913)) (node (node (lf 100617059377319) (lf 123157382692916) (lf 100617059377319) (lf 100617059377319)) (lf 1441185969646010400) (lf 136904835899561) (lf 3424565))))) (node (node (node (node (node (lf 286727) (lf 3408183) (lf 286727) (lf 286727)) (node (lf 127005875298467) (lf 136351522422836) (lf 127005875298467) (lf 127005875298467)) (lf 5033730115) (lf 16712016041)) (node (node (lf 927837191354318982) (lf 3391845) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 4228243499) (lf 138554572243056) (lf 4228243499) (lf 4228243499)) (lf 7449747535) (lf 140203773485231)) (node (node (lf 50029725442067) (lf 10201636888) (lf 50029725442067) (lf 50029725442067)) (lf 11437260579116744491030) (lf 68725987057749) (lf 141304224653501)) (node (node (lf 123705863954585) (lf 11274616849) (lf 123705863954585) (lf 123705863954585)) (lf 4094124061) (lf 57731139018789) (lf 3293453))) (node (node (node (lf 1351813) (lf 3440961) (lf 1351813) (lf 1351813)) (node (lf 89464347826477860678582280) (lf 123157785346106) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (lf 1695943) (lf 68726792429613)) (node (node (lf 29138736029715) (lf 3285391) (lf 29138736029715) (lf 29138736029715)) (lf 1450033) (lf 8781650092566125297862) (lf 13577312605488510992432)) (node (node (lf 4093911069) (lf 15301910628) (lf 4093911069) (lf 4093911069)) (lf 8120639543) (lf 53332690034719) (lf 141304358887647)) (node (node (lf 11476983971) (lf 15435874321) (lf 11476983971) (lf 11476983971)) (lf 103916399665309) (lf 61029942616163) (lf 3211543))) (node (node (node (lf 368657) (lf 3342667) (lf 368657) (lf 368657)) (node (lf 129205167038635) (lf 17046683732) (lf 129205167038635) (lf 129205167038635)) (lf 50032947060803) (lf 139104396091597)) (node (node (lf 10256524826167014998022) (lf 3375481) (lf 10256524826167014998022) (lf 10256524826167014998022)) (lf 3557187619) (lf 1826967) (lf 9445818464106941382832)) (node (node (lf 8117414157133615939732) (lf 10200743943) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 101717107974297) (lf 6510338141) (lf 141304224751841)) (node (node (lf 125905424130211) (lf 10201235480) (lf 125905424130211) (lf 125905424130211)) (lf 4228309039) (lf 1071984270166769830) (lf 3178789))) (node (node (node (lf 918828892453732484) (lf 3359067) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 11879686315) (lf 126459138850916) (lf 11879686315) (lf 11879686315)) (lf 7315628109) (lf 13503521126143398363182)) (node (node (lf 2214797321) (lf 3359103) (lf 2214797321) (lf 2214797321)) (lf 11363464594523139899412) (lf 67626341195803) (lf 8389615707)) (node (node (lf 14966595743) (lf 15301640199) (lf 14966595743) (lf 14966595743)) (lf 94905178124558541550665770) (lf 1153045214564941984) (lf 3293443)) (node (node (lf 56628003282983) (lf 125355600674856) (lf 56628003282983) (lf 56628003282983)) (lf 140200551833775) (lf 128108608659625) (lf 3244331)))) (node (node (node (node (lf 548899) (lf 3178809) (lf 548899) (lf 548899)) (node (lf 8486322021408760414342) (lf 12214501430) (lf 8486322021408760414342) (lf 8486322021408760414342)) (lf 1613893) (lf 130857723322570)) (node (node (lf 663569) (lf 3539301) (lf 663569) (lf 663569)) (node (lf 7449600047) (lf 139654889193596) (lf 7449600047) (lf 7449600047)) (lf 7449731143) (lf 9372026984762366017710)) (node (node (lf 50031738707987) (lf 12080685108) (lf 50031738707987) (lf 50031738707987)) (lf 104465954168998) (lf 68725718556749) (lf 140754468831420)) (node (node (lf 1008894837821472912) (lf 12214255633) (lf 1008894837821472912) (lf 1008894837821472912)) (lf 68723570860085) (lf 13134550210374361710628) (lf 3244303))) (node (node (node (lf 188423) (lf 3391811) (lf 188423) (lf 188423)) (node (lf 101716168319113) (lf 131953878499386) (lf 101716168319113) (lf 101716168319113)) (lf 13356277897) (lf 132507057873125)) (node (node (lf 46732801155093) (lf 3408241) (lf 46732801155093) (lf 46732801155093)) (lf 3288703017) (lf 12396644407632502292496) (lf 13577312604388730732592)) (node (node (lf 6241624093) (lf 1917061) (lf 6241624093) (lf 6241624093)) (lf 3825639465) (lf 69825364451359) (lf 140754603065566)) (node (node (lf 55528088969251) (lf 16107044881) (lf 55528088969251) (lf 55528088969251)) (lf 139100905971885) (lf 56631493189671) (lf 3162395))) (node (node (node (lf 630813) (lf 3211601) (lf 630813) (lf 630813)) (node (lf 129205167022243) (lf 1917018) (lf 129205167022243) (lf 129205167022243)) (lf 13826097355) (lf 8855504637150434525356)) (node (node (lf 100615985504407) (lf 3473785) (lf 100615985504407) (lf 100615985504407)) (lf 3691405331) (lf 8120967253) (lf 811059)) (node (node (lf 4228128799) (lf 12080021511) (lf 4228128799) (lf 4228128799)) (lf 136901614297241) (lf 6510321745) (lf 1157564759124410592)) (node (node (lf 99517413531813) (lf 126454038577176) (lf 99517413531813) (lf 99517413531813)) (lf 8523341855) (lf 66527500755045) (lf 3162407))) (node (node (node (lf 385055) (lf 3277149) (lf 385055) (lf 385055)) (node (lf 11879686309) (lf 138553766936676) (lf 11879686309) (lf 11879686309)) (lf 14832738507) (lf 140203907735787)) (node (node (lf 101715094462601) (lf 3473791) (lf 101715094462601) (lf 101715094462601)) (lf 103366442524836) (lf 12765696388745191309338) (lf 8255135803)) (node (node (lf 12819095703) (lf 1916935) (lf 12819095703) (lf 12819095703)) (lf 94905178124557991190806554) (lf 6913040483) (lf 3449251)) (node (node (lf 56628540203047) (lf 136350717116456) (lf 56628540203047) (lf 56628540203047)) (lf 1144019321196298398) (lf 16712016103) (lf 3211569)))) (node (node (node (node (lf 10872733828) (lf 3522875) (lf 10872733828) (lf 10872733828)) (node (lf 26940786663461) (lf 126456051843126) (lf 26940786663461) (lf 26940786663461)) (lf 11953868503918561476612) (lf 130857655943338)) (node (node (lf 1712273) (lf 3457383) (lf 1712273) (lf 1712273)) (lf 16040468655) (lf 14966989007) (lf 9372022478413690945710)) (node (node (lf 10604478619) (lf 12483338298) (lf 10604478619) (lf 10604478619)) (lf 104465886920854) (lf 139103322218653) (lf 2089087)) (node (node (lf 3422855203) (lf 688145) (lf 3422855203) (lf 3422855203)) (lf 4094074909) (lf 128108474179749) (lf 3391763))) (node (node (node (lf 1237127) (lf 3342661) (lf 1237127) (lf 1237127)) (node (lf 8560081976655523119240) (lf 737364) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 127557309087940) (lf 139104127639781)) (node (node (lf 99516339658901) (lf 3539313) (lf 99516339658901) (lf 99516339658901)) (lf 91882494582086001678942224) (lf 132506252353741) (lf 141303419347177)) (node (node (lf 12684861595) (lf 16644087928) (lf 12684861595) (lf 12684861595)) (lf 66524279119913) (lf 17114603743) (lf 140203706269886)) (node (node (lf 55528357437477) (lf 16912449553) (lf 55528357437477) (lf 55528357437477)) (lf 1135011022429913244) (lf 108202919607636519910162470) (lf 3490077))) (node (node (node (lf 1417361) (lf 3391829) (lf 1417361) (lf 1417361)) (node (lf 4094009387) (lf 17046683738) (lf 4094009387) (lf 4094009387)) (lf 5167996997) (lf 1957999)) (node (node (lf 819742003801809030) (lf 3219847) (lf 819742003801809030) (lf 819742003801809030)) (lf 1482805) (lf 189122443116568) (lf 141303956185273)) (node (node (lf 6375596059) (lf 12482723847) (lf 6375596059) (lf 6375596059)) (lf 136901614182553) (lf 141302345490653) (lf 3162371)) (node (node (lf 6641602578041397330052) (lf 138548666662936) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 69823216672815) (lf 66527500754985) (lf 3326247))) (node (node (node (lf 1433745) (lf 3375457) (lf 1433745) (lf 1433745)) (node (lf 15906349229) (lf 136354877866086) (lf 15906349229) (lf 15906349229)) (lf 15906513101) (lf 132507192058063)) (node (node (lf 828746454143238280) (lf 1105925) (lf 828746454143238280) (lf 828746454143238280)) (lf 1499191) (lf 53332555817037) (lf 68726792364093)) (node (node (lf 1318945) (lf 16643981319) (lf 1318945) (lf 1318945)) (lf 104466222637226) (lf 6913024035) (lf 3383707)) (node (node (lf 96218610196643) (lf 102266661453876) (lf 96218610196643) (lf 96218610196643)) (lf 4228259873) (lf 16175145189) (lf 3277107)))) (node (node (node (node (lf 303109) (lf 3326271) (lf 303109) (lf 303109)) (node (lf 89462576903014139050622984) (lf 138550679928886) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (lf 1630279) (lf 62129722662957)) (node (node (lf 1812127763) (lf 3244397) (lf 1812127763) (lf 1812127763)) (lf 12819226791) (lf 16040714443) (lf 62129856716849)) (node (node (lf 1946378261) (lf 1089626) (lf 1946378261) (lf 1946378261)) (lf 31339772813337) (lf 138553297830044) (lf 1720444884831944766)) (node (node (lf 6644097059) (lf 15033171985) (lf 6644097059) (lf 6644097059)) (lf 68723570810925) (lf 127558718357668) (lf 3195157))) (node (node (node (lf 9739988966106397196292) (lf 3342663) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 1400875) (lf 1917012) (lf 1400875) (lf 1400875)) (lf 127557309087880) (lf 139104127639725)) (node (node (lf 1237015) (lf 3473779) (lf 1237015) (lf 1237015)) (lf 797232803100295312) (lf 6241820693) (lf 9445818464107210014928)) (node (node (lf 14832378013) (lf 17046741118) (lf 14832378013) (lf 14832378013)) (lf 8120639513) (lf 17114587343) (lf 141304358969585)) (node (node (lf 88255274378863047984037892) (lf 92369177608216) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 4228341815) (lf 131407143297191) (lf 3211553))) (node (node (node (lf 1679493) (lf 3178841) (lf 1679493) (lf 1679493)) (node (lf 7315267629) (lf 131956428636256) (lf 7315267629) (lf 7315267629)) (lf 6241787981) (lf 69826572574799)) (node (node (lf 2214797335) (lf 3441021) (lf 2214797335) (lf 2214797335)) (lf 29140480991253) (lf 67626341212251) (lf 16712007864)) (node (node (lf 86441664369572614550798358) (lf 737287) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 1116994424628641944) (lf 141302345490593) (lf 3227907)) (node (node (lf 1368103) (lf 102265856147496) (lf 1368103) (lf 1368103)) (lf 105015911309471) (lf 66528037642281) (lf 3457321))) (node (node (node (lf 1695879) (lf 3490145) (lf 1695879) (lf 1695879)) (node (lf 3288719399) (lf 16644915320) (lf 3288719399) (lf 3288719399)) (lf 1695823) (lf 140203773485287)) (node (node (lf 17044376608787) (lf 1187845) (lf 17044376608787) (lf 17044376608787)) (lf 11437260579666835947558) (lf 68725718605909) (lf 14020088513050138345532)) (node (node (lf 2214830105) (lf 17046683655) (lf 2214830105) (lf 2214830105)) (lf 104466155389082) (lf 59930162520101) (lf 3178765)) (node (node (lf 127005338443943) (lf 125356405981236) (lf 127005338443943) (lf 127005338443943)) (lf 1441185969645944864) (lf 15638241449) (lf 3473717))))) (node (node (node (node (node (lf 548871) (lf 3424567) (lf 548871) (lf 548871)) (node (lf 127005875364007) (lf 138550545711156) (lf 127005875364007) (lf 127005875364007)) (lf 5033746499) (lf 9150666052579048063144)) (node (node (lf 139273) (lf 3424613) (lf 139273) (lf 139273)) (node (lf 7449468971) (lf 139654083887216) (lf 7449468971) (lf 7449468971)) (lf 5302214727) (lf 140203773452495)) (node (node (lf 50031738724379) (lf 11274616837) (lf 50031738724379) (lf 50031738724379)) (lf 105015777091751) (lf 53332555767837) (lf 141304224522429)) (node (node (lf 123705863938201) (lf 11275477032) (lf 123705863938201) (lf 123705863938201)) (lf 8389107771) (lf 59930162274341) (lf 3326221))) (node (node (node (lf 1613957) (lf 3473729) (lf 1613957) (lf 1613957)) (node (lf 89464347826477860678565896) (lf 125356808634426) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (lf 15503843527) (lf 13429734148748914294828)) (node (node (lf 46732801122323) (lf 3309935) (lf 46732801122323) (lf 46732801122323)) (lf 62125695688749) (lf 1712209) (lf 111225344864161882050265136)) (node (node (lf 6241394717) (lf 15435874309) (lf 6241394717) (lf 6241394717)) (lf 31339772715033) (lf 69825498701903) (lf 141304358887615)) (node (node (lf 93469629776035) (lf 15436226662) (lf 93469629776035) (lf 93469629776035)) (lf 139100906021045) (lf 57731273482279) (lf 3227927))) (node (node (node (lf 630801) (lf 3440973) (lf 630801) (lf 630801)) (node (lf 102816082649251) (lf 15033172058) (lf 102816082649251) (lf 102816082649251)) (lf 50033081278531) (lf 139104396091565)) (node (node (lf 10256632912558071889926) (lf 3408249) (lf 10256632912558071889926) (lf 10256632912558071889926)) (lf 3557187603) (lf 1630359) (lf 9445818463007429755056)) (node (node (lf 1302559) (lf 10201653272) (lf 1302559) (lf 1302559)) (lf 136901614297269) (lf 53332690051153) (lf 141304224686305)) (node (node (lf 99517413499043) (lf 10201284632) (lf 99517413499043) (lf 99517413499043)) (lf 4228309023) (lf 130857387475110) (lf 3195173))) (node (node (node (lf 253969) (lf 3391835) (lf 253969) (lf 253969)) (node (lf 11611234469) (lf 15705342052) (lf 11611234469) (lf 11611234469)) (lf 100344827939109294114947140) (lf 13503584177088541343790)) (node (node (lf 84626873552489231146975240) (lf 3383707) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (lf 11363464596172608667668) (lf 12765696389844770185290) (lf 8389615675)) (node (node (lf 10671579287) (lf 15301927012) (lf 10671579287) (lf 10671579287)) (lf 94905178124558541550665754) (lf 9445746397716005126304) (lf 3326211)) (node (node (lf 56628540153895) (lf 126455112319016) (lf 56628540153895) (lf 56628540153895)) (lf 140200551833759) (lf 136905372803303) (lf 3260715)))) (node (node (node (node (lf 9518817198302440767492) (lf 3359035) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 8486322024707362447494) (lf 12214550582) (lf 8486322024707362447494) (lf 8486322024707362447494)) (lf 55530505150531) (lf 130857723322538)) (node (node (lf 1187977) (lf 3359079) (lf 1187977) (lf 1187977)) (lf 11879702699) (lf 7449862223) (lf 8855513644349823500462)) (node (node (lf 10404224882845128286226) (lf 12214255621) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 104465954168982) (lf 68725718556701) (lf 140754468700348)) (node (node (lf 1335331) (lf 12215001142) (lf 1335331) (lf 1335331)) (lf 68723570860077) (lf 13134568224772871192612) (lf 3260687))) (node (node (node (lf 319495) (lf 3178821) (lf 319495) (lf 319495)) (node (lf 128105521160357) (lf 136351925076026) (lf 128105521160357) (lf 128105521160357)) (lf 15638077639) (lf 139104396091627)) (node (node (lf 46732801187861) (lf 3441009) (lf 46732801187861) (lf 46732801187861)) (lf 62125695672361) (lf 15101206735) (lf 141303419363565)) (node (node (lf 85837127663781805736280084) (lf 16107044869) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 3825639449) (lf 12913153249393756454942) (lf 140754603065534)) (node (node (lf 55528357404707) (lf 16107315312) (lf 55528357404707) (lf 55528357404707)) (lf 139100905971869) (lf 61029808136231) (lf 3195163))) (node (node (node (lf 630829) (lf 3244369) (lf 630829) (lf 630829)) (node (lf 837765199746654370) (lf 16107044954) (lf 837765199746654370) (lf 837765199746654370)) (lf 15705145547) (lf 9298240007368015970476)) (node (node (lf 10671562903) (lf 3506553) (lf 10671562903) (lf 10671562903)) (lf 3959840803) (lf 6510256153) (lf 203417839222834)) (node (node (lf 6375612447) (lf 12080701492) (lf 6375612447) (lf 6375612447)) (lf 101716973658265) (lf 6510321697) (lf 1157564759124345056)) (node (node (lf 125905692598437) (lf 15704719384) (lf 125905692598437) (lf 125905692598437)) (lf 69823216705591) (lf 57731273498665) (lf 3211559))) (node (node (node (lf 647215) (lf 3277151) (lf 647215) (lf 647215)) (node (lf 12685025453) (lf 139653278580836) (lf 12685025453) (lf 12685025453)) (lf 15906480331) (lf 132507192090831)) (node (node (lf 6789122479188201341064) (lf 3506559) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 103366442524820) (lf 12765696389844702937114) (lf 2072701)) (node (node (lf 14966579351) (lf 1917063) (lf 14966579351) (lf 14966579351)) (lf 105016045559979) (lf 6778806339) (lf 3482023)) (node (node (lf 88858040197222780681601030) (lf 138549740404776) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 1144019321196232862) (lf 136904835915945) (lf 3244337)))) (node (node (node (node (lf 1089541) (lf 3277117) (lf 1089541) (lf 1089541)) (node (lf 31338833174565) (lf 15704965174) (lf 31338833174565) (lf 31338833174565)) (lf 11953940561512599404548) (lf 1941613)) (node (node (lf 1543675923) (lf 3539303) (lf 1543675923) (lf 1543675923)) (lf 11745452199) (lf 16040730831) (lf 1974385)) (node (node (lf 12483543195) (lf 688133) (lf 12483543195) (lf 12483543195)) (lf 1515577) (lf 138553499295948) (lf 69826438225983)) (node (node (lf 6644080675) (lf 1187924) (lf 6644080675) (lf 6644080675)) (lf 8389107765) (lf 130307497435301) (lf 3490067))) (node (node (node (lf 1368199) (lf 3162439) (lf 1368199) (lf 1368199)) (node (lf 8560118005452542083208) (lf 15033172052) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 114362498449544) (lf 130307900350669)) (node (node (lf 85772108734596) (lf 3359091) (lf 85772108734596) (lf 85772108734596)) (lf 132503030849709) (lf 16175079633) (lf 141303419347153)) (node (node (lf 14832345243) (lf 16912449541) (lf 14832345243) (lf 14832345243)) (lf 66524279119897) (lf 15101321375) (lf 141304359002361)) (node (node (lf 55528894308389) (lf 16912621692) (lf 55528894308389) (lf 55528894308389)) (lf 1135011022429847708) (lf 13208337187768711561254) (lf 3522845))) (node (node (node (lf 1679505) (lf 3424597) (lf 1679505) (lf 1679505)) (node (lf 7315234859) (lf 125359358771296) (lf 7315234859) (lf 7315234859)) (lf 6241755211) (lf 69826572574823)) (node (node (lf 1253401) (lf 3375485) (lf 1253401) (lf 1253401)) (lf 31339638579237) (lf 189124053729304) (lf 17181909224)) (node (node (lf 4228112407) (lf 12483354682) (lf 4228112407) (lf 4228112407)) (lf 833265998702641304) (lf 123710025212065) (lf 3187075)) (node (node (lf 8412490009117514285188) (lf 139648178307096) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 69823216672799) (lf 66528037642341) (lf 3375401))) (node (node (node (lf 1695889) (lf 3408225) (lf 1695889) (lf 1695889)) (node (lf 8707709976289488486564) (lf 138553901154406) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 14832738501) (lf 132507192058031)) (node (node (lf 828750302635278472) (lf 1089543) (lf 828750302635278472) (lf 828750302635278472)) (lf 34638307680295) (lf 68725987057755) (lf 1711436586065690716)) (node (node (lf 2214846493) (lf 16644104312) (lf 2214846493) (lf 2214846493)) (lf 104466222637210) (lf 1876069) (lf 3178761)) (node (node (lf 100616656707747) (lf 12080283700) (lf 100616656707747) (lf 100616656707747)) (lf 4094042145) (lf 132506789388457) (lf 3375413)))) (node (node (node (node (lf 565253) (lf 3350935) (lf 565253) (lf 565253)) (node (lf 89464347826477860678582308) (lf 139650191573046) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (lf 56630151012419) (lf 68727060930637)) (node (node (lf 3422773267) (lf 3309933) (lf 3422773267) (lf 3422773267)) (lf 16040452263) (lf 14966972615) (lf 62129722695729)) (node (node (lf 4093878299) (lf 15033171973) (lf 4093878299) (lf 4093878299)) (lf 66524279136309) (lf 1826911) (lf 14093884496544365527102)) (node (node (lf 6644129827) (lf 15033573472) (lf 6644129827) (lf 6644129827)) (lf 68723570810909) (lf 129757741613220) (lf 3227925))) (node (node (node (lf 11342651529) (lf 3162443) (lf 11342651529) (lf 11342651529)) (node (lf 1342097980676988962) (lf 16107044948) (lf 1342097980676988962) (lf 1342097980676988962)) (lf 127557309071496) (lf 139104396091621)) (node (node (lf 30238247673875) (lf 3506547) (lf 30238247673875) (lf 30238247673875)) (lf 1080961229026328720) (lf 5704818709) (lf 9445818464107210014896)) (node (node (lf 12684861589) (lf 139271) (lf 12684861589) (lf 12684861589)) (lf 66524279021593) (lf 17114587295) (lf 141304358969569)) (node (node (lf 88255274414894044026257412) (lf 98966247473176) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (lf 4228341807) (lf 130857454854342) (lf 3244321))) (node (node (node (lf 1417373) (lf 3211609) (lf 1417373) (lf 1417373)) (node (lf 4094009381) (lf 136354475212896) (lf 4094009381) (lf 4094009381)) (lf 7315529805) (lf 69826572574767)) (node (node (lf 3825410071) (lf 3473789) (lf 3825410071) (lf 3825410071)) (lf 11363464596172608782372) (lf 52233044189211) (lf 140754200363192)) (node (node (lf 10805829787) (lf 1106010) (lf 10805829787) (lf 10805829787)) (lf 1116994424494424216) (lf 141302345474257) (lf 3252619)) (node (node (lf 30239321546787) (lf 11274977320) (lf 30239321546787) (lf 30239321546787)) (lf 140200551866551) (lf 132506789404901) (lf 3522857))) (node (node (node (lf 1433759) (lf 3514795) (lf 1433759) (lf 1433759)) (node (lf 4228259887) (lf 16913350780) (lf 4228259887) (lf 4228259887)) (lf 5436465227) (lf 131407411994831)) (node (node (lf 32437673631771) (lf 1089553) (lf 32437673631771) (lf 32437673631771)) (lf 11437260579666835947542) (lf 51133398294557) (lf 14020088513050138345532)) (node (node (lf 6509830173) (lf 17046757502) (lf 6509830173) (lf 6509830173)) (lf 1548349) (lf 55531981545509) (lf 3195149)) (node (node (lf 127005875314855) (lf 126455917625396) (lf 127005875314855) (lf 127005875314855)) (lf 1441185969377509408) (lf 16712081641) (lf 3506485))))) (node (node (node (node (node (lf 286739) (lf 3473719) (lf 286739) (lf 286739)) (node (lf 6715398561535624495238) (lf 139650057355316) (lf 6715398561535624495238) (lf 6715398561535624495238)) (lf 6644392003) (lf 131407546245323)) (node (node (lf 270353) (lf 3457381) (lf 270353) (lf 270353)) (node (lf 4228243495) (lf 138555109113976) (lf 4228243495) (lf 4228243495)) (lf 7449731147) (lf 140203773452463)) (node (node (lf 50029859659795) (lf 11275378728) (lf 50029859659795) (lf 50029859659795)) (lf 105015777091735) (lf 68725987057741) (lf 139104127525053)) (node (node (lf 725166411895472272) (lf 12080021521) (lf 725166411895472272) (lf 725166411895472272)) (lf 33539064504365) (lf 13134568226422340206660) (lf 3162383))) (node (node (node (lf 1105927) (lf 3522881) (lf 1105927) (lf 1105927)) (node (lf 101716168335497) (lf 126456320278586) (lf 101716168335497) (lf 101716168335497)) (lf 1892551) (lf 13429788193594314162220)) (node (node (lf 29139004497941) (lf 3342703) (lf 29139004497941) (lf 29139004497941)) (lf 3288719401) (lf 62128917192783) (lf 13577312605488510795824)) (node (node (lf 4093878293) (lf 15436128358) (lf 4093878293) (lf 4093878293)) (lf 66524279136297) (lf 69825498701855) (lf 141304358756543)) (node (node (lf 1351717) (lf 1916945) (lf 1351717) (lf 1351717)) (lf 139100906021037) (lf 61029942616103) (lf 3277079))) (node (node (node (lf 368645) (lf 3359055) (lf 368645) (lf 368645)) (node (lf 129204361715875) (lf 15301640282) (lf 129204361715875) (lf 129204361715875)) (lf 1486230763086635074) (lf 139104127590605)) (node (node (lf 10256632915856673923078) (lf 3424633) (lf 10256632915856673923078) (lf 10256632915856673923078)) (lf 3959873587) (lf 14966907031) (lf 1007715)) (node (node (lf 2214846491) (lf 11274616839) (lf 2214846491) (lf 2214846491)) (lf 101717107875993) (lf 6510338129) (lf 141303956250849)) (node (node (lf 125905692565667) (lf 123155503644696) (lf 125905692565667) (lf 125905692565667)) (lf 8523341879) (lf 1908841) (lf 3227941))) (node (node (node (lf 385041) (lf 3440987) (lf 385041) (lf 385041)) (node (lf 12684992683) (lf 131956697071716) (lf 12684992683) (lf 12684992683)) (lf 14027432139) (lf 13503584176538181550126)) (node (node (lf 101715094462613) (lf 3408255) (lf 101715094462613) (lf 101715094462613)) (lf 103916265447573) (lf 12765570287955624935450) (lf 8523833435)) (node (node (lf 12819095707) (lf 15435874311) (lf 12819095707) (lf 12819095707)) (lf 94905178124558541550600218) (lf 1153045214564843680) (lf 3350935)) (node (node (lf 56628003266595) (lf 15704850472) (lf 56628003266595) (lf 56628003266595)) (lf 860289795624386718) (lf 16175145191) (lf 3309867)))) (node (node (node (node (lf 1335429) (lf 3391803) (lf 1335429) (lf 1335429)) (node (lf 8486322024707295297670) (lf 123157516910646) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 55531042021443) (lf 1071986469458493610)) (node (node (lf 1319057) (lf 3408231) (lf 1319057) (lf 1319057)) (lf 11879702695) (lf 100949364644900102929465414) (lf 9372026984762365821102)) (node (node (lf 10404368998033204142098) (lf 12214902838) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 101167352037526) (lf 105180088500219139439820828) (lf 139104060407996)) (node (node (lf 2617548835) (lf 12482723857) (lf 2617548835) (lf 2617548835)) (lf 68723570860061) (lf 13134568226422339960868) (lf 3293455))) (node (node (node (lf 581639) (lf 3195205) (lf 581639) (lf 581639)) (node (lf 6789194545579406164104) (lf 138550948364346) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 14027382921) (lf 132507057873101)) (node (node (lf 83417800140907063963435012) (lf 3457393) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 7583703085) (lf 132506252353743) (lf 132507192107217)) (node (node (lf 10805813403) (lf 16107217008) (lf 10805813403) (lf 10805813403)) (lf 8120639541) (lf 12913288357932668928030) (lf 140754602934462)) (node (node (lf 55528894275619) (lf 16643981329) (lf 55528894275619) (lf 55528894275619)) (lf 851282596235411612) (lf 13208364209916567371846) (lf 3244315))) (node (node (node (lf 9887797121271134814212) (lf 3342673) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 1053937981860438178) (lf 16643981402) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 1679437) (lf 9298226494919463764140)) (node (node (lf 12282175639) (lf 3539321) (lf 12282175639) (lf 12282175639)) (lf 3959840787) (lf 8120868889) (lf 2039929)) (node (node (lf 2080595991) (lf 12214255623) (lf 2080595991) (lf 2080595991)) (lf 136901614280873) (lf 6510223393) (lf 1157564758855909600)) (node (node (lf 125906229469349) (lf 131951596797976) (lf 125906229469349) (lf 125906229469349)) (lf 69823216705583) (lf 66528037642343) (lf 3227943))) (node (node (node (lf 9961593105864873607174) (lf 3318163) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 12684992677) (lf 15705358438) (lf 12684992677) (lf 12684992677)) (lf 14027432133) (lf 132507192090799)) (node (node (lf 720660063086346376) (lf 3539327) (lf 720660063086346376) (lf 720660063086346376)) (lf 101167217803412) (lf 1810525) (lf 68727732019293)) (node (node (lf 14966841503) (lf 16107044871) (lf 14966841503) (lf 14966841503)) (lf 105016045559963) (lf 6778806307) (lf 3514795)) (node (node (lf 88859811084653856798556166) (lf 139649252048936) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 1144019320927797406) (lf 15638257833) (lf 3309873)))) (node (node (node (node (lf 73733) (lf 3162431) (lf 73733) (lf 73733)) (node (lf 57727649128487) (lf 131953610063926) (lf 57727649128487) (lf 57727649128487)) (lf 15369609413) (lf 68727060930661)) (node (node (lf 1812111379) (lf 3178861) (lf 1812111379) (lf 1812111379)) (lf 12819226795) (lf 13893198023) (lf 62129856946257)) (node (node (lf 1286173) (lf 1089620) (lf 1286173) (lf 1286173)) (lf 3825655861) (lf 123160135041180) (lf 1720444884832075870)) (node (node (lf 2886000675) (lf 737297) (lf 2886000675) (lf 2886000675)) (lf 8389107757) (lf 129757943210180) (lf 3522835))) (node (node (node (lf 1630343) (lf 3211591) (lf 1630343) (lf 1630343)) (node (lf 8560118009301034123400) (lf 15301640276) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 1044949476048404616) (lf 130307900350637)) (node (node (lf 98966248267908) (lf 3391859) (lf 98966248267908) (lf 98966248267908)) (lf 132503030849705) (lf 8855446076609906966672) (lf 141303419347121)) (node (node (lf 10805813397) (lf 16912523388) (lf 10805813397) (lf 10805813397)) (lf 3825541145) (lf 140202833862863) (lf 141304359002353)) (node (node (lf 55528894341157) (lf 17046683665) (lf 55528894341157) (lf 55528894341157)) (lf 1135011022027194524) (lf 13208364209916567142438) (lf 3490079))) (node (node (node (lf 1286277) (lf 3473749) (lf 1286277) (lf 1286277)) (node (lf 3288703013) (lf 126458870415456) (lf 3288703013) (lf 3288703013)) (lf 7315497035) (lf 62129856897103)) (node (node (lf 18143619768341) (lf 3391869) (lf 18143619768341) (lf 18143619768341)) (lf 33538661834789) (lf 189124053827608) (lf 140754200363192)) (node (node (lf 6375596055) (lf 688135) (lf 6375596055) (lf 6375596055)) (lf 1116994424628740264) (lf 141302345490641) (lf 3195139)) (node (node (lf 8412526037914533249156) (lf 98967321215016) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 96114251522628260181950494) (lf 62129454227497) (lf 3408169))) (node (node (node (lf 1302663) (lf 3440993) (lf 1302663) (lf 1302663)) (node (lf 1433647) (lf 139653412798566) (lf 1433647) (lf 1433647)) (lf 15906480325) (lf 140203907735759)) (node (node (lf 828750302635262088) (lf 1106053) (lf 828750302635262088) (lf 828750302635262088)) (lf 30239992635415) (lf 53332555816989) (lf 1711436586065690684)) (node (node (lf 2214846489) (lf 16912449543) (lf 2214846489) (lf 2214846489)) (lf 855787295844155546) (lf 59930430972003) (lf 3211529)) (node (node (lf 127004935774371) (lf 12080332852) (lf 127004935774371) (lf 127004935774371)) (lf 1441185969646010416) (lf 16712016101) (lf 3391797)))) (node (node (node (node (lf 1122437) (lf 3375425) (lf 1122437) (lf 1122437)) (node (lf 89464347790445215167578120) (lf 12482936890) (lf 89464347790445215167578120) (lf 89464347790445215167578120)) (lf 1468216364241534982) (lf 68727060930605)) (node (node (lf 10109040946669330530323) (lf 3342701) (lf 10109040946669330530323) (lf 10109040946669330530323)) (lf 16040583343) (lf 16040714439) (lf 62129722499121)) (node (node (lf 6241361947) (lf 15033475168) (lf 6241361947) (lf 6241361947)) (lf 3825655849) (lf 53332690034767) (lf 1720444884026638398)) (node (node (lf 11208532131) (lf 15301640209) (lf 11208532131) (lf 11208532131)) (lf 95509714816837451367415836) (lf 1062977070777794724) (lf 3277077))) (node (node (node (lf 6198790635083801870468) (lf 3195211) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 102815948431523) (lf 16643981396) (lf 102815948431523) (lf 102815948431523)) (lf 1663051) (lf 132507057823949)) (node (node (lf 30238650343447) (lf 3539315) (lf 30238650343447) (lf 30238650343447)) (lf 3691421747) (lf 1531274456545656852) (lf 8892402629997261095088)) (node (node (lf 14832345237) (lf 1105937) (lf 14832345237) (lf 14832345237)) (lf 94300641405253634983526424) (lf 1144037465621381278) (lf 141304358904033)) (node (node (lf 88255274414894044227608580) (lf 100065759117336) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (lf 4228341791) (lf 130857454854310) (lf 3277089))) (node (node (node (lf 1679517) (lf 3227993) (lf 1679517) (lf 1679517)) (node (lf 7315234853) (lf 138553498501216) (lf 7315234853) (lf 7315234853)) (lf 6241755205) (lf 69826438291535)) (node (node (lf 2214797333) (lf 3506557) (lf 2214797333) (lf 2214797333)) (lf 11363464596172608782356) (lf 67626206978123) (lf 140754200363192)) (node (node (lf 10805829783) (lf 15033171975) (lf 10805829783) (lf 10805829783)) (lf 1531963) (lf 1153045214564942032) (lf 3260675)) (node (node (lf 56627600613411) (lf 11275026472) (lf 56627600613411) (lf 56627600613411)) (lf 140200551866543) (lf 136904835916005) (lf 3162411))) (node (node (node (lf 1695903) (lf 3539297) (lf 1695903) (lf 1695903)) (node (lf 7449485359) (lf 17047568510) (lf 7449485359) (lf 7449485359)) (lf 5436465223) (lf 131407411994799)) (node (node (lf 50029859676187) (lf 1187973) (lf 50029859676187) (lf 50029859676187)) (lf 11437233557518980268054) (lf 68725718605901) (lf 1711436585126035516)) (node (node (lf 6509830169) (lf 10200743953) (lf 6509830169) (lf 6509830169)) (lf 4094124085) (lf 59930430971973) (lf 3244301)) (node (node (lf 100617059360931) (lf 15704948788) (lf 100617059360931) (lf 100617059360931)) (lf 1441184869865881632) (lf 136905372803241) (lf 3522869))))))
set_option maxRecDepth 524288 in
private def p2471401 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x2c641a286db0b8e076c479801b002e00545f4890504421f643b5882307f20df41758b63833e004a565c8fb11e62d8c5ca83b9078e2b2c49c4b9581ba036c5d48bb696c7037406d80bb16c60f1c5c2cb9f12712d965f186f896c7006c00c8b6512722ee45ca873b124a24d44968b63120a2e64484839507f22f141724b638036005c5b181e517092d965b28b8392122eb448e87430e8e24d45c1892c96cb2fa44828bad123a1d1c49682b107fa207c3b988e316c92fae35a859e97d3007400d8b470b8e17fc2fc85ed125a248449286550ad61c6447187731102162a5f3cbb917cb24e43738918965f2e6448286c90036005c0f282fb10021dcc3ea8221170e17445b186d5125a24e43a08b2e966b007400d8b34977b190c5de4be395461fe25f0c65517bf15ac2d74bdd8ad616d25edc56b0caa17242d84bd987ba0dd25ebc01d0036005c36c86d50692171c2fe85eb0bee2414496892512420ac42b582250b162f565df87d697a714ec5e8c6850e552f3e21385bc979b0a6c0414bcb8be21b525e4c5e50da92f1e1a286d8978b2f044104bc389061c5a5c3c01b002e171c3018b86978323643fb4ba5974a1c5a5dfc8d911052ef6322806297772a7432a8b4297732454266891d0a662eba5dbcb971262006c00b86d50b8e17f4301892d120a2e1611082b10fb62e141fe4bb5973a1b425d9c5fd0da92d965b2871b1763249428e8baf884e13225d6c4cd12292eae40088e5103d2ea636a8b9b83b62c4c5cd4ba78ed6231a5d2cb4115392e8e3f487ab91a21eaa5d0cb9712622e7e39e8915099a24725cec8c71192208a5cdc9250c0607944824b998c062d1a5cbc4cf12292e5639c8735123a13444984b9382de0fba5c8c71b091a1c623d6c8d30f592e3e2e3801b002e07941128925056217944964acb8e5a1cbc29e8aca971b185c2e48b0697171fd43b988e30e352e261d28374970f08844824b83803600641ca82e50fea1fdc5c187f8970b1db44124b838ee61da43b588e31042236c38c83f70d321bda5c0c1cf0bf616625bfc8cb16fb2b742d84b7b868a0c325bcc3850df12dde3b687da95972b2c4944b758d9a1fd447288b496e71ce449a4b718c92018a5b7c51d0e2d2db6338872c96d71be45b4c8c511af236446b4b6784422bb44714b658e8e1c6432a892c96c7171c2e8892d16c31cec36a4b5f95721fd25aec769111d2d6e290871a96b312d42b34b3396661f6a5abc6530b7d1ffe3b887fe96ab14d40414b538ee6238c38c4b51918a23643fb82e0969f0d041874b4d8ede2162443c7691106162a42bc8871162215a5a5c85910fa1ff25a4c8d910a52d1e1a786da968b2b643fd4b438e322d064618b3f91ca238a59ec61712412cee58588c29673231c46488ac8ec31d840874b3789ea1be259ac56b0b152cce45888ca96631d543ef823c965f1b8449a47cf91821f3a58fc5d3163e2492596c363101b1dcc4064b2b862623ec47983db07b2020a594c2c1164f006c00c82e0964b177c36a4b238c661c2a590c5350acd2c7e2e38b1d884e170258dc78b1073230441c478980de1e243acc7590fc208f23f2cae50fed1d863d887610fca08f258cc345061d2c5e2f28b158e8e1b52589c4270bd61702588c8a30fc92c3e160838b05b92c3615f831903ca0b842da87f5161723944464b0988ea018a583c56b0b112c1639e86d895d711ac5754b03857e238c47487730ed61fd440f880505be0fe406b82fc9603166c2cc84770c82018a57bc49f15ed2bfe343849f01052bf6125861295f707dc2f685c095f319a43094af7853e020a57ac73b0e550dbe1b78a5895e70c5c2e486c7056207940da85b115e30874577c88d15db23943ea4aeb88da1c22574c6770e6e1caa573c88315cb23644624ae3938e02ac4fc4ae185f616c456fc80715bb22c44494adb87c214f4399436f86de092c4b0c961123e004a56cc76d110d2b5e0f282fa95ab180c36a4ad18b8e1b5255fc00d036e2afa1b7c36f06f225844ce8acd14c22b44565860d123e2b3c52f8ad38dc62912568cacd14c20dbc1f0837a959f0ea45594ac78c1a184c139846d00c50dbe5678133133a247c522836f0dc62b1a567cad314ba247c4b086c90d8e291437386e314c2297c009837307722b441ee860d141e185431686330646296c52a85d51532230c46287730ed2200444182fb159e1622569c37302ce291408986e70dc604d45308a5f0e6a1c32568c167133a258414f80830d022b34530436f948a1b8c52f86e714c2258448f837d06de04cc1d289f9022605a4009860d0ca619ac33d8a5b14ae2b4452e87350e5d2b4636486c7065e173c36888c3118a1dcc3b4888d0fee16c416e8acf83b6069c0d24acd8dce2912565c6830d02020a564c7890efb013c3ac877c958f2acc52f4ac58eaa0294561c75300192b060068abf809e1d4c468877a957b0bec55dc8c3157323944004ab78baa162255ac06f09561e1c4688848956718ec31c806295630f3438c4aaf8c2e2ab61ca86f6955707a40f58aa9801a01bc3ab88d30f112a9e3c4806e954b1bd4551c76b11b52a861a380f4953f07dc2e04a9d8b9e1b4254dc1fd0b812a662ea86d0952f073c2cd4a9593fa173c5004a9386722762548ca390b9e28f2547c323065e27c2546ca8d14d229cc2e48a80951b2a3453185cf14cd2a362e585d514e1) (q (ReplayFast.packedGroup 6 0x2b0a5fdc3950df12fce05582de914b01bc331878f10de22925cdcb450b112e1e1e0871c96c7234441e43b388d210621d8c3b300ba0ec2595c56b14e619a453d4b1f83fa08da47dc2010b81220e33a82010b7d214e575844a8fef10a45b1464f88f2018c289864e8fb711d420c476f80a60154049864f0d891db62cd89228ed310942de475d97361fda064c91501760004265891d11060324484876f120a0ce43ae86cf003a006c00c8017163e1b445c38357118a232c49687690eda12d43fb88530fb62ca425f8221122213bc0ed8b2b0a62157a064c0c900021dbc4828339017623ec479801511062fcc4928427122a13242658013123a14c429a8b87010624b433a820117f3179c2df4bf38ede241400080bb0036005c5f986d1121a232c3b6830f0fb621660ed8220819303244808001068624343b78905067202ec47d88f311062fcc4928427122a13242658b8717f224742de885912592fce000876f120a006c00b81e504422d563ed876d15cb232c36848838ede241400080bb11f623cc2e385db0ba6245449689250996109c48e85bd0992216633a867316a91dbe05d80c9120200f43b780f501e604dc00a888301711dbe06489010002220c484801b00320c541a3890d057e0b843fa87f70ffa1dcc3b4876f11c6231442c89150996247436880bb12322b94264851d0a6624e45f6c6e717ad2b962e3875d0002109c21189250b96173c490892d11f623cc00e8019096a246425f84ef09f615a42af893502c618f404186c505261aea441c001122a220c265891c910700040648901017600f41a680f503062fcc2e385fb0bde24844928b3511061da44628bed15ca1b425f6c0c912020d3405d8bec97e72fcc21d855909912fce47d88f3002a2fca5fbc1f304692fb6479801500262f9e0fa830e95cb0c8c486475d8eba0004572833912092ec62988b7388461322572c001122a132c48e875d062a032448080bb11f623cc00a803d01ea2b942ad81830992004c2118323010624340ff8b4e8ebb00045b9875c96c719cc2de475d80022fb448480c9120202ec00a89150996247448c8bfb0eba2b9401e8905163e176c496874516c52c7e00080bb0036006400b86d1118a232c3b4876d0fee1f6c1708221057e076c5f34ae581ea03cc09b80b88ebb24645f68bb1120a1d740008bf715ca1b423aec90500021b3c2e98b1f124a1d741ab4bf78002007400c8853097e13ec5fb4bb1817624640008bed12120324480801d003600641a3890d057e0b843fa87f70ffa1dcc3b4876f11c6231442c84bf09f624d439c8745127224b45eb8a9d17612fb65f6800116e72454265891d12321b9c3718b7312712ff60ed85c497db2fb448a80010996247448c8bfb8b8e007400c86d1118a1da44298883097e13ec49a8745125a2e1c48285fb0bde2eb25fcc5c700020324480834d120a2e1c368892d118a17cc2f38769124224944418b3497eb076c17d4bef84de018a5f6cbef00022fd45f64bf7926a1d145c3892c97eb00040648901017623ec4798015122a132c48e803d01ea156c0c184c917e7004c21181c1010608e4147823497e3076c2df4bef80020324480834d17db24145c3892d122a132c48e874512322d8e5b18934970f006c00b85db05621b44599822496c70004479801d0032005427d84bf10a621543b4876b118a236c36886f5163e176430a892116c616625c2c3510db12d4e18a86d880032e144988001067e0cac30189049017087c37a433f862a1b6a10fcb3f11a9031632a8b52800324c45c2831512121b6c2e380c90176006c00b800111e22e1c48680c516321e840ed875510160cfc2fe892d0562087c3eb876911062e3e2e385f70bd62eb25c3c31f173224125c2c931170a03244808b8712121b6400d801906960d4c4868905057e0b843fb87690fae2e3c36a4af58cd62bd25f4c4b50cd21aea5c7c01b002e171c5c74be58c2a1a9a5cdc8d90fad2e164988be501761b6c5c281db17362f9e187890c97cb03244808b871212006c00c834b06a6243448282bf05c21fdc3fe87690ede208442c8be5123a1d0c3a3873d126a24b449c839505620f1c1fb4be5803a006448a84bf09e224625ebc3c70e352e3e5c7822097872c2c4404b87819224041a886db01762f0c4868b1903b62e162e385f70bd62e145c34bad975a24925e1c0c912020d4436d85c70036005c5cc8b9b0bee17ac4828221170b24945c28920975b2cd44904ba183b616da5cfc1cf0bea16625cbc1cf0bea2e563158598970712045e14791884e10ea3b3c06f0ece1e42597c38b06c923e615f82e085f30d1436d40c9819223e206ec3a50e1d032605d80c917ce249406e80d50036005c5c186d517ae2cbc2e386030bee2434482892105f208845c2cbd516692cbe36c86d517ae180c4868b2f06a92e0e5cf8be4959718fc03140c9819223e65cb89308fbb1dc43ee40c981ba2b2c48680c917ad1f6632f87168ebb23cc00a82030025055646487d881932b2c48680dd01b602ec00088f11706055406487a50eba1e2c5c283b916f6242447c88f107920f04037891108f62cac18681db069224145ca877311c62e8438b865b125a2eb43a3891c974314a448c4b958036006400b87d50fea086c1f882e497072e0c5d0893897072e545c14bb982de0a6c1f64bb786922ea630186da972b) (ReplayFast.packedGroup 6 0x343668686a09a6717e436d4d318dc21bda697c56b146d1d5e3ab800c9a5b106c2644831918220c2695c27d04f60bea694c24906e520be469882e9a4f04c405c4d2589de1c3a691c1a306e5348637184f50de9347e32987329a3b17bc36d4d1b83d215cc2d84d1984960dca68bc40b0836129421a46d78bfe1b5a68ac5f90dad344e37086170ded31d630b8d0e911b31d444646dd8c061b72688c4a50875343e3518d0d8dee342e46b88aa9a13105c2cb4d0786f60dcc0998ac69597185435546418c822b2a41ac8d1106934160fe830a9123232444885b09a07175c6134d01858e0f341b24cff84060c4a67ec05f00ba192a1f5c4250b810fa61f5807d07d1326e36486cb19361c62641c5b71127224444988c9116223a44038c830e3133ee4f08a5b14c2288c15883c107ed33e61ed8af699ef1f9416e422d8a22144c031422b845a08ac21e4cf580be01841d74cf38696033c67a80f5086233cc36c4cf5826e06240b0830c99e71324186830f0e4e2ee2678c16f07d933be2e586d1167616d2676c2ef05d604f405a4ceb870a28a2674c31f19cf0b1c672c3bb05f5338e2ff8c24916f236445b86cc99c3070c2cc4cdf8e762eca66ec73b17912f3601a8bcc99b719e41ef872c99b30adc33c86c299af0b0415f8a0899ab0f9429e872e999f06d46678c6099a715ac5374cd197aa08823c3c8d10f0d333e5a282dc978716bc5e18586999b0abc3554ccb85820b72664c3dd0625331e39a872a998b1b8437a4cc38c2a330615886aa997f13bc5bc4cbd8b92161a42ac8c910a932ee33d872a99732a8c2c44885919222123d4c8c90f51326e64d88ea996f0f1c65ac2bf17f60c5c64f4cb38be21b6a636c6d918da1b6a650c56b0b9a317a63dc6e10c2e2f8463d86f4993f236c64ec80505f92026414880899372b742d74c3389962652463c2fd0d921c62380c71d0126023c046805100aa266464d89a1132a145c28d85670e8a327465087050e0226b44dc89b10baa1b9c64f8cb30e3223a446488c7099e1b444c08315064630cc07b8c37131932ce03a8055188b112c6224cb18e6e19c43954caf96821c5a652cca50e3532b66518824988f024c0488c46995731ac4c04ca98b922f84624871a988b194c6224c9b80a2015464d851a994f2de45b486d098bb0ee41e08c5c994b2d043684c59812602342e385cf18b210ea64fc3b900e201441e0899102260dd264dcc9b193e26a2651c8b1115d32863a18566993f01d402a86330896182a64dc093011a326c4d285e10f21326e64d871d0126023c039805100ea01542d086910a2e327639c856699371c74049808f00a2015428b87450acd326631e809301221d042f886c4992f26141a68988992b0f0438c4c938d960bea3c5c78b00dd32462298446991f17742cb483d91a220f42234c478ca6311c3604c8d8c7a3072645c6530d81322662682fc90f721f443d476b8ed602843fc82de990f18542cc4c858dca0e2c37c4b798dca2de2641c6c905f5320630a86c10cd626a2552ca990c2e2a9263fc71718fb31242db4c0d8ad6303263dcb0b11a931e637c81b518ef23843ff82dc91c7238c63ac8e5115131ce10f86f898e31bd410f871698df2a943684c6d8bfa1d32635c08f011a31a6067834b01e92bb615f82dc90030afc10e8aed1001319e1be86150e1531961dc8c630d452006400888d05f616c41dc8c638ca61cb261fc08f011a0c54191833b187e2632614c737185131860da8b068e3b0154028871d0a66145a62fc1b50b1531761ba89908e3b1c7402a80510a2d316e10986a298b3109c4d24b1b883e2c6c0374c57899626c262ac9a518a7024c0468c4b884e17ac21d4c3586a213344c04c2b81560b823b9c1e50b611c764dc89950a3a13bc2a989990dce30d44d886d90daa30ec4d2871d131217dc3b9860313091dce62589a5134215ac2e386550ee6263415f8b5d83ca1b342d88b5d116d1dce32a8093011a0d2c4c080ab0e2e238c47487730ed6214444884bf185616ba628c3c717ae313e17d8c4d91d2201646488048e3b2f1c1a7898d130a1c742fb89a08e3b07941e385c70dce15ac38e8c4b8bfa26b238ec6550e3a16c4624c8e9188723244484c3b8bd61b5261ac9b9187626244cc86e7132a30d428e84ef065e310c3b9886311c613a427287170e3603e421f865307720f044c883750e0e311630589a8987726644ca84ef13721b9c61d8c451319311e31689a8988b0c8c28e8c430ee6238c5eb4c439872230c4288093011e023436885c7087610f4263840b01de310605084be9877023c0468c3b099e30fe4c08c3d819e03d261dc3431873133c4c04c3780a223fc06780b4986b0154028851a985330a44d44c33811e023418a833b01ea2602618c37d0df130be0f28c2d8562088a615c40b083610d2614c093012219ac31686c0984f0ac43514c25869e1b5a573cae70b11308e10185c49843080c2e04c1f87822d6a60ec7370e15306e39b8708904f0fe43b8c771104d306616382fc95472a8c4424c17868a0baa60ac091011a07f41174c138ca616c2608c3bb05f9303e30a870e981b07942da4c0b86fa0baa3abc8d30ead2b26564806e9813097412b83fe980f0afc17e4c0582f20f141fe4c0386fe0fe2600c32f05820dfc16e4bff8bde16f2561c1fd06251dee3bd804e954b2a9446347558eaa))) (q (ReplayFast.packedGroup 6 0xb726f5c2250446063c0f84de98562246a6f3c5f70da937966e18a1c9bc718cc6f0c60b0e121c2c5758dda9bbf102c0d3859a9bbb18cc384870b0b2e11d46edc1410a2d37663af87a69baf1dc44774dd58be216626e9c2b106560fda6e8c79d0f5d373e1e682fc9b9b22dc47387169b97177c2de4dc987a20f3c5644dc786961b626e2c10b158126664cc801110bd370e1bf883d856223ca419c415001a20ca416c415107a20b26e0c80905f536fe2b58a490cf6292a6dec2c1116d36ee3ad87ae908321042234db98dd21bac5294db78f4a1e2a6dacd831b6722dc4734db1888e1d6c4204b7d83ca2df25c5c3c1171625126d7c339065e275a4a2c37f128936b637486e7144136ae3748d849b530b1c17d4da794ba13d45274da58926127421d4da387760e141fb4da18496341a6cfc4a9094e2b22194c32913b20cf44df432986520c9c4dd4d9d82d2044a6cdca6109ea294a6ccca6d0bb227ba6cbc299053a06926cac2010b89364e1258d4d0c1936466a6860a9b1f1b945144d8d82fe15426c5c6e31495362652c84f5149536166c28d8787821c6a6c2cbd71411333e6678a789b070f3438d4d81944e284c16383cd06c5303653689ef14ee303450e4d7f804600841774d7d8dca1b845184d7b8bae176c5344d719ade276419089ba9adf0cdc18f89be999f185c5324be194aa13d4523497d8dc61b94510497990be13d44b0497587161b9430b895917c61bda4b8c037006a17124b6c60b126e19424b4ca191172068c18548f7834223da4b2c5db0da125764de834b13e125660da8b0e92ab17244f2495194220d2c4e4494d85de0bb413781d4929317ac36d494585820cac4a0c1b505b924fe1dd831f07ed24de30582690c25246e0bf833707fd23de13281d291e70b1c1dd831f03ca0bec472cbab07ed23660d98b06915f154445786aa91a70afc6b848d18b9a333a464c5c917c1004e4978012917f245c45f48bd921e22f245dc937117522e649988b8916b24ec45a48a39256228a44cc90b113121f6481887c90df249c4374869924621a2432c90710c9218e489886290bf246c42f408391fe020a423c8ff108d211647e88448063007c018402791ea009a40ec015103923061468d6e807f007c01f403b810a00a401d408391ee020a008c0110105004e4b88012917f256400948bd92a2004a45dc979002522e64ba8012916b25f400948a392da004a44cc94d002521f64a2801290df25a4009486992ca004a432c9490025218e4aa801290bf257400948479282004a422c93f002501e603c801280ef01dc0094037806e004a01ac035002500c60188012804f009c009481d91e6004a03dc07b002500ce0198012809f2074027400d903a003240dc81d10351f4e40e87d280df21bc037476390de1d8a3e0c86f0f811e0645187808ecb228c3b2475f91461d7a3c9c8c10f251d6e460875a907f230442f47c791821f1a3d2c8c10f491e76460879c8ef323043bc482b91a62262414c8d3107d1f8646987e08f8b234c3e2479b91a61e6a40bc8d1102d1f7e46887de8f9723443e547a191a21e823d9c8c90f65102646c8408813f236404f481391b22192407c8d9101d1e5e4728796891f239424747f391ca218a096c82902591e36414878c8fe320a4409415b90fa056a3c7c87d0f1d1e1643e87848f6f21f443446cd917e1b323dac8bd0d991ece45c86cc8f2f22d4366479591761b32247c847091d11964228464881320ac20442d18fe60b423c9c7f105a1056e3db815a825b1ed4096478f8f6604b204fc793013d1e363cb809e8f0b1e5404f406f8f1e01ba3c0c78d00dd013e3c2804e8eff1dfc02747658f02013a006c76500191d8e3b1800c8ebf1d7c006475b8eb6003263dc5c918f52c0e18d8b02978715ac5e14aab805a2aaa3a9c01b0ea533be2b58cee970f1ba45c3476f81221dba6bcc3530db933e601b8cf898c317346304aff806e2bfa061c02b01850ace04482b28303021c0c040b1803202c2558c6e9156106f600d81bc8373006c0dc41bf803606fa0ddc01b0375031e01580c683df00b40f741ed805a07b20f8c02d03e1107e017841e884300bc2104415803a1052209c01d082512ae04584aa8077005c01d40af803202ba6bbc6e1155935d637087189ae717dc36d4d6f812235ba3edc0250fb512de04984b6816f008405b40b5804202d205cc02101710aee04882ba830f023c0c3418b811e062a01fc031007d2bde01b8af681a700cc069420d806a0832103c035040d0af604882bc83b3008c0ec4189811e0622105c0350415083e01a820e841300d41044419804a10620eac02303a9075e01181d683a7008c0e94d278042349a1d9c02507651d4e2b585710ae600340dd875311a21f0a6b8c6cb059206e42c44d6f84c60af26b6c17f065a0fe26b5c4290b8935a647187189acf00f421d4d65817613226b1c51d0ac1358601e80f69abf18242cc4d5d8b32105c3264d5b85ba1fe646487f89ab3109c2194d578c6a355620b859e9aa718d430584690b2d35462e386da9a9f05a41ba4d4d8c5e18c40314d4b95661c2a6a4c42909451e1e3c3806e9a8f09a41274d458a661cba6a1c5ad05f535062848d3f873a1be269ec28b05120bea69dc3d51a73149c38d4d37814e0e7416f4d3582520b7a3c1c04f10de1e0a458c4f5146522be45788b110f1) (q (ReplayFast.packedGroup 6 0x3a3a74bc38d0dee09541b14e958c4623626e7c2c71b9d3a4e2e981e51d232af43684e8f9d1e27dc60f89f89d1f239c46b8b789d170e140bf83f89bcb262400888989b8713cc6e189ef148637945304dc386be13cc6be8dc31d153a366e389c69b870cac6e148b18a0622c26e1c4f306be35f46e18e8b93c23a1e4ef83c11d09370e2798e8707823a2c51a8a4505820e2c27d8c851b86236a745ca4506be35f452e8a3509f6321446d88d5174e2cfc36887190b8e174c3298bcf14ad3a1e1af84f31afa3a1a744c5c70b313a1e160838b07823a1448c895b132e28cc2818c8511aa203459f83630e321c6c5c882850a4e397a742c4f50a42321410f871a9d0728e432a8a3c927b111c421804f127a0032740c34b1ae539fe2b585cd0b1539f60a88e649cf70a0c11e4e798f5a043a435c2c10716321437b8463165a143c08f812906ca0b7c3fc88108a1f143c3b2886a9cef00444324e75802222e2596c2c1165939ce0c88251047939c655186f69cdf06a411e4e6d819e03ca715ce2b154d39ae26889729cd3332c1c38e6783522b02732c2c1070e0b7c3b280970f62043a6f2c32b0a06321446d87f905820e2c26582df12b22a240558a6d1bca27526e1c7f905be25646e14e6385820e2c32e8661050a296c52b83630bca20443f887f911c2332c4ac86f7034e321c52a4e618582236c46a87f90f6620341b28363033a08f402481b1021e02941714e5d85820e2c72f8b9111d2239c3fc88d7101e38cc1c38c8506ca142c72e87ab0ef5397e160838b0f021e1c3d88e5f190a1bdc285850d0ef62cb61c38255165a1fd272fc2c111b623543fc880d06ca39761608e3305be02940874e5b847a0da272cca010caa27f2644c0bb1911395e26689bc9cab132c4fc4e538bce2f3a728c56f0ada1d5a6e1ca550156370c4e34e4f86fe0f0437482c10fea203459f836506c61c6438d8153050a1234726c76710e214b2725c4cd13a539260d1824c9c8f1de40ef803b044138de1bf8e369c8b0eec50e4e438f2e22042c44e41810a02241124e3f84fe0a2410e4db785fa34f46db80c29c7b0df43864cab9956263271dc4a90aa138e64918633125538de0558d6d1c6b2f1416f4e3385820e24717c0ad05bd38ae3d687e1047a0da404b810e9c471f845534e158c56378e2ee85989bbb186425486a096df06d42c744f39b7213cc50389f513ae27e45b784cb14052dbe4fc89f70a4227d45a984cd0daa1b644ae85eb058e27f40f28c5089e736e42798a3514c2297c4f08e2314ba0ccc7148a551bba1fd43ff8b3f119e1b442e385d3099e295c4e38bcf1c5a194c5b74ddd9b7228d44f08e2914aa0ccc53082c11c563854522852b0a52147451a89e11c522954199899b123a257c16080a50156271c71788e91c5a1b4446288b714b2378c6ee86530bc21c6452b83cf1c6315c42b98aa89c5b38b44f04e2f93c22e9c3688e2d8b8e174c2ed8a5714b6109c5e7863d0cea17042648599033e033c1034e2b9b7228d44f08e2914aa29846c3833311d22e9c36885c71bba2962714c333133624744af82c1036a176436888c5177e2f0445b8e1b05c215b42b7856b015a029452b8a590eaa1dec208858f0c32296c713c4270bce389633485bc9c4713cc6dc8e231bce29526e1c6d50db2177c2f8834b14ae296c6e18a0e9c47278416089450fea1e5c2b58c3b14ad388652b865514b5385616f837d16462962279cdb909e6290c70a84cb1511385652189ef1c2a29b46f28e19899a27526f2c6d50db2177c2f8834b14ee37945424e15858213344ea86d50db20c541a58a1d077625141bf87f517821e5c410856b07ee29dc15885e5150913ce6dc8e1509e6386429084cb1465386e199838785820e1a70cc4cb1c2a0ccc5208dfd11862cfc6c34dfd8da2171c2ec85d30bb628dc51c8a3d084e18f42e08599033e22fa279cdb909e6294454385211b0e14844778771171629ac36a86d90be20c541e0837f07ee0ac454144f39b7213cc6fe85211466293c70c8e1b148d387e26689c49c3b19545584e1b8daa177c2f88a49149a195464a4e198a42265c4ad89190a4a149c16084cd138a1b6418a834b141a32541e0894506fe1fd455c880d0f2e0bf469e83650ada15bc553809b0ead2d7e5af894489e7239c409835f09e628fc52784f10a42139421f8b8b14d229ec6f186330e161c24308814104ce0a6428b824d08ea06842ce44f389e6148470c8de7148d386647487f9128913ce2798b8b148e292c70bc5f71bb913ce5c588ef0ee2239c409880f11d21fe416083c106fe0cac1b28ccb07f20d8c1fb8b27020a042c0d481b1010e0ac4153823d0fce1f8c3c184f309ca1ecc203875b12c625ac4b785f11bb938564ee8e15099627aa70ac9df13ba13c42908947120a0b041e0837f0e3623a447388ef100a1ecc40788130ee20d941b184e51ada042c084819d080e26ec3ab87a30db2030c709c31506960bf44ec4e1187820ce46524e07866617647034e0f8c4e013c44f4e0d842636a2705c9a312ce2b22704c91b127e27541a58a1c9c0f1b444628bc11289381670085989c07078c0ef8aa89c03069c6004caf995e1b426ffcdaf0da137f66dc8d869bf7300410c83f69bf3194c5e74df78b36165c13881d29beb18f435d4df393d6374c5404df185620fda6f7c0cf06190e1e1c38ded8362) (ReplayFast.packedGroup 6 0x230c4678bc1101e2cfc3b882df06ca0d8c5c8871907f204840a982851d51327654083330782147437482c10b8e174c5388bcf084e194c26487190176033c4748c9d142d3b8e54084cf147938263b88dfa9be70dfc6f94dfb9bf62a024aeca8715060ccc4b241019c12281c4fc810112ba0f0437489f91dc61c6a774c5e50db53b9e2a683f89dc7239c46b8b7909ea27da76dc509071e1be275cc38d1b3f187c37b4c5b97b6185c62d8b069aa309fc14482229953097c37b44f3914e198a080ce09140e27e42798a051dc61d04500810112bb14844fb410193ae27e44ae831513f20f0415886e90e3623bc3b888eb1946239c40788e9188622144c3894b121225246b98d5113fa27ec32a8edd195215ac6ee8bdb1a061aa410a861b1cfe1004080817907f60e0c3bd8755059e1eca080c4a703c6367c701838302020b3c1b2495d87821ba438d88ef0ee2275c15883fd02f20fdc1c083831dca23ac65188e902aa261c4a589091db63b9c37485d113fa25244ae82c71d723142773c6a90952367c3be87770076088c0f081e312ba25244fe4edb930e252c48489d70cba196c76d8aa71d8a27ec3be85d70c321aaa772c33702fe0ff2771ce0913f2280c770c4cb13e93b7e20d8ba09dbb15cc0ef85b09db7194c32a89ff13fa383631985e11d361832704c0c713de38241958e0c9d6b0c546b94e0d93de38345368eb512b138367068eb58ffe23846cd8c849c1b27bc67d8a89071629841608b0f1486140c7688c8513aa236c47088050ee235cc1a58a1d1db60eec7064e638efa05e41538aa699f733ec5304e09818e13cc5458e631c122982732c1db163938264f78741150a0ac4195837f1cca29b40da89450bae1fec5e08b771042089449f891b07fe382401c8a1d1d6a2752732c9ef0e822a14158837f1cca290c4f78741150a0ac4195837f05823b444ea8edb104635cc402834b143a0eec17d88f303b62c4c53b4e65978220847324edb93de39967048d7290ff1dc443f4e63818e393e5308a8919f7132c5214b8b812a030a063c2c109e61ba40638b8b12be24744cd89e119f6297c1c58edd07820cac51a8e650e362e4438c8e631db6393c46d88d511c21fe440687711c660d941fc81531d533aa40c04e4f8dd2266c195838b12be321437b84fb0c2a393c4a28b0f14aa069c6ea4e6586560e2c16088e911ce23bc3fc88d7101e1dc47198c8506ca0fe427d850b028e399276ecb8b09e6031c67d874c9db70e2c16083311da21fd43ff880d11c20d94642815309f6397a76cc7b10fce3b540d382e3014a043c3d9806b1daf067411e4e878ff20b7a742c6530caa38ac52b478d8f061f9c1c582c10f1933ee4f0899b12be1ba4160835f0e820f041bf832b19f6208c410881f0ff2203c59f838719960d941b1871b1cc32e4438c81a902a60a143c44b8b8dd22e2c7438b8b07161ba416083c11d0a3b5c2818c8511aa203459f83650e362e4438c815312b6265c7304ed78dd23a145194e61858223544068363050a01bc3c087e70f62398276ac5f70b313b4e5f18c849da30cc45f94ecf97c60b7a73ec4cd13251e365878e7d0f193b361a58ecb8bfa1b6a156c2ad0c3e1a8a764c01900360b8a763c23b0ca6197411e87e70f0618344d34ec58116367a758c89d0c49384e2ef86da9717031c5c589ed13ba384c29089de9c6f0cb471b4e1386fe0f044a389050dd20b0438d88e911ce23bc402880f10261dc41b283631d6208ec4dd89df09e2042c08487b309ca067421f840713ce1d5c3d186110c66278c2b589e50186384c4a44c1f81e603d409b81889717031c2798c1f14821d345c58ec38a4229425c5c32b078238dc4e9837f0dd22e2c38d8a6b11d223bc2f887f9100a1dc466583f7042636a4760ca1b1d7f0d2c36d4e2b8bd62f3a60fc6e905821d0460f83c106fe0cac15883f71046208440f87f9101e2cfc16f8ccb070e0d9438d87191722046c0d481530a4219744ad89971c553af61a58948983f1ba41608a3d149a307c29084f107820dfc4738b8b101e204c533836309ca08ec53c843f0c66184275dc837083d3ae60ed8b129d6f0f046e9c37f1ba5307e3748c1f149920d641a841e9d6b05cc61e40c789e6031c376874a9c0b18ac2cb4dfd8f3a02c2063c0c711d21fe45d38dfd14be278452e83330da2171c2ec85db14aa296c31e8e049d4b167447b86109d3723dc2cc4dfd89e6031c6fe8a3f150e27ac47388130dd23a9452784f109ca10fc5c58a7b14d218cc308860b11ee1664358874e9bfb37f42658a409bfb23a45d38e9b0666132c6fe4eb38bba18f42cc4ead89ee3ab2758c3c11d5f0dfc6b64dfb86fe37ea756c10509d11156274845509d93aa63c087be9cdf10fc3054e2d83fe0c2a714c5d303ca1b4455d8da89b0f0dfc1b2438985820e223c6ce6f06d1031e3748ea914be29746c38a35099e147451a8a450a5214ac37489e11c5229544e38333133624744af82c11c5a1b4446288c3119e22dc55c83c10e32194c7558a570cc215cc2d48571154e1e2c17d87570f4a042c05280c70f193aae2f08bce9d533a94753c6e91b0d3a962908ea394663a862658a4e9a6b18cc3874389871234d274fc4630ef93a76319859c9c6f0b0471b4e9b8996277274cc8cb15ba16da747c23b0c19370e001823c89e70d7c2798d7d1b86281c4fc89f709ea)))) (q (q (ReplayFast.packedGroup 6 0xa1c17f4ed181460b1416f4ec98bb21b42763c01100653a6e29487d89cbf19a42df4e5d8ba61b426e1c74717651fc646286d0818b03141c389e907821fc26b4ce7306c51fc64a3890513060e2c37482c113ba1fc44f58d690e36384438c8b910ca619544f389e51b86236c46a87f9101a0d8c1b2815300de2a9c3f38e73161e0b8c18a80a50f66394470989e29b870e2c37486f70c2a185c4f1860d0bbe3a6a6b4c90513060e2c16088e911ce1fe446b880f190a1bdc75c836306ca13ec285850d0c2a185c3b287831db2278a3f8c94713060e2c37482c11b861fc446d88d50ff22e9c4068b3f06c60d947088b9102a62a9c3e28daf1ad11fc64a3890513061fc44ef47e58fca0b7a6e1c9dd0dd21c6c47388d7190a13ec4ef4d6995320b740c88251037521ae2ea89e28f1b133c4dd4789832a06ea1c3c0c502021e243c6838707820cac6b48e5f10d63b1c6e187f51d91370e642850d0dd23ae428587830fce0e2c27d82c1101a2cfc72e83631c22370a764c86b1e0e3212435cec71ad221aa763c2c11dd62c9a6b4c97507161ba44cf8d691346177c768882310421fe446b8b0f0dee39860d38c869ad3174432a8d691ddd21ae2a0886b1cbf23843b88ed090d71ba443589570fe12cb63c3885b09ad0e1e3c683c1135624b44b78a3d06560e2c37482c1070e0e2c37482c1190a1bdc285850d165a1e0c3be889d0c4a25643fa880d167e0d8c1b287191722054c1428aa6870f236c46a87f9101a2cfc58783871cc11e3677a878c9c13185c3554dfb8ae21eca3c6c38b0dd20b0449689ab07821c6c47488e711ae203c64286f71d2e0d94195811f08c61e0c44e87f912b218923c4c0c50202382419583c11bf61e344d7897312620e2c37482c11cbe14a429587f111b623543fc880d167e2c3c1c383631c2206a43c447f18a5614a41c586e90582321475c84dd09fe14041b2877d0fe22a9c4778e109cbf37ec3c68a4e9cbb0e2c37482c1101a2cfc1b28e111722054c72f4e5b8c2e1a823c6c38b0dd20b0419985db12ca231446588c311ae2f044078ca3167e321437b8eb91d920b7470883890c2a18740d4878d06c63b1c38c478d87120b041c58ec90dd21c54777877b0f1a1f7c26e8e5a9bf72a0419989ab125a25bc1c586e9058215041e08dfb0fea1ffc4068b3f11c20d8c1b28719190a0a140a984dd1cba21aa6fdca8107820ccc51e8a4d09f6321446d88e1174e1dc46fd86d09e0f0b041c58f0589760b7a5f9c46316a71e0c75847c189fe14046e447a191aa1fcc27247598bb625945998222833b042c08280b0818b04043e080c513da27a43d08743128e260c37482c10a820f041bf8b5313be14a429589dd17e61fd45e0880d167e1e5c41083631c2206741fb8aa7055e1d625f9c37f0782251c4c186e905820b7c71980ab014a26ec6e389d917e620146db82fd0e32030c47787a70ee21e04778c2a907ed2fce1e0882311d20fe47088ea892bb0cb45f947a186fe0f0437482c10e36239c407836511de1dc447488050ff21d0c2a08b5305be0fe408d8097028e277405589bb0302371c3dc89d90f42030c17e40c58f821ba4160810112ba03144bb89b315060f041bf832b1de10316782874316a60314775cbc110423b461e08eec9c471d0c6f340c58e861ba416080c50a5214ac7118eeb07820dfc4a28eed05be3b444b1899f1046207c05289c9100a2cfc6e387191b6e2842711c52b0a520e1c3a186e905822c941e0837f1dda332c410881f0352203c59f83631c221c6432a823d12ce268c71140c58dd23b8c1e08eed164a207c0628a489e0b0cac1bf83c1135625bc37482c1149a14a42958f050fea2f044068b3f10420d8c38c83f7050a0aac3cb8aa7033a1d62782c74306560dfc4d5892d12de0b044a28ccb05be299c0d48b2514e228f476880a5139e371c50b88f303ca0a9c6d48aa710061d5c781c571116d3bde13983ae92bb1f04080895d1dea2a0a4aec95d1deb0cac77a495d8e861ba416083c106fe0cac38d88e911de1fe4402877119960b7c1fb82131b52285c6e389cf015628f23e0c6e9020215044ae89ed1306251c4f589e91b5e0f043e0871b1c221c645c886530caa279c4f28ef71c1a278a77bc37f05822a644628bc1101e30041b18365035e06dc77b47c186fe0b0447488e711de1fe45d3880f0ee2300416f8a9906c60d941fc819104a2046c0a380df037606043e087c89e0321242554ef19de23bb277fcad90f293bce014802d12c606d41104eef811602243544e118dd20f3c32e871896e3191c5b84df39c8206d44cf4c9d8c66008c012859c8e3b3bfc04780930e3a15a24aec10106563274541895d07823bba64ec32b1c12327477983c11be538261958e091dea2a02704c32b1dea0cac37483c11c221c6c47488ef0ff238223c2c2c1014a042c3c24eff811e024c2b34efd8eea00ea77dc4ab009e213a562cac50ef53be6208861916dd3bde0a987889deb1ba41e08eed1bae1c6a6f9c7ff1782233c4108df29de732741e086e91dea194c32a8eef1de53bd638c88e911de2e9c3b88df392ca37ca779c96514f629cc4a28e0d14d13bc64118821103e1fe44078b3f070e332c730c3651cc20d8a777c8cf0ee23bb61bf8df09dd7251451b4ee3928a291a64ec6e905821504540896f13560ccc1e0837f1dc6273c64e86d1118a) (q (ReplayFast.packedGroup 6 0x240c15f83170042007c5eb88e911de20143b882fd017603bc0b985551c7a0fe2041c90f01da24ec1e38f3f1206003c15f831705a6008400f80830e861d1445c80130eda1b4446188cf15721dc417e80bb01de03cc0b9835707fa08446958faf11ff1b9c42f4083921e0afc076893b062e0f1c04180bb05fa2024467880311fe003c262885f0dce22dc71c856b124e16f42e386d11c5624ca7b1c2950c1938e601280231c71020e47f8f3f1206008400f80ef01e613240c18f630846020a7b1c0ed1276003c42f86e7121e0f1c79f8903057e0c5c169805b010209dc2258f6311720d5c1088faf1f861b427d7c8fd11ea231446188b7167e2ae438c8b9105f60f542d4878b03363e0e3e781ee9ec724ec169800f06a621945d9838710c6228c124861291ff243c076893b078e3cfc48180570042007c3298f8301de132447f81730306044c24f808305323d8c1bd88ef12261dc46014f8381da243c15f893b062e0f1c05d82fd100a23a43298f63801e3d3e42f86e70e312b8614f83ee81db3cfc481800f121e0afc29987390e561cbc7ca829f15c222e407688ff01d203347d7856691ff23fc010801f01de13240c18af681db243c14f8f3f1206003c15f83170042007c07980ed0176020c7b182fd0d0a004c404886f119e2a72570c00f00462c141a9886515c23e0c4918f4f11453e564878057001e0ee41dd872f0e5a218c29b85391f75367602b800f0a6e14e46ce808310be1bac451886304920f7c1bd4ae18e7a1b542e3872b0ca62b847ca4fcd872a0f1c15f831711d223bc3fc88050ee20b7417d8fcb84263f261ca83f69ccf06c47334e2f872638ba601c3170776300a7e3c29901061a041274fc586ea218a7e1c76d125e3da6012801f0c023da27e0c8db0df13efe38d8b911c993cfe0078f3f1f3a22e27d7c49501053cfe7d78f3f123d3ef64878057001e0ee41dd83c710c624ec39a872d0e5e14ec29e8fbb9b3a020c14c837a9f7305cc2b14fb78db21b542fc83549f63003c1be839511761d0c3864faf922e3ebc06a82d3001e217c27d8fb111753ebe0078fb311760e5406a890f057e0c5c05582df0ff2236c7d7873d1ede24ea7b8cfb5125e17f47b84fb58c2e1bfa7d7c2d31f5d3ece06a82d31f631d0c7d7c6d90daa180c1aa4fad9d9e1bda7d5c2070b7d3ea62f0859a9f4f009401185c70b350f561ea82fd02ae1c6a7d2c62116de117c37a4fa3812e04326cfc39b1b3d3e861ea80bf05f925e600789789f3f009401185f50b3d20563b288149f3b133c48b4f9b8996245a7ccc2fd017603ba7cbc00f117d3e5661d89269f27142c37a4f9189a221f23b6c5c7004a008c2ea876c9f1f30c41784f8d8da23e2e3cb88c296ff07941938b7f12c92b860f28ae1062a0c647c4cd7f12153e1e37483d11a713dd67ba83f882470ff409183f69f0b1ce43954f83801e15ac451867b124d38e64918e390b393e0632d85250e2d34f61548d3d0d453dfe1c286f69efb0ee46a283c712753d1601280231e893dee2e38f71896a3dc27bcc3d31a7a1c627bbc2490c193dd60b980bb0042007c06d80ef12053dce1e382fa992b1ba464a4f71804a007c21e4f6f8dc22fea7b6c77700753dae265891e9ed312d421e4f678bb206d4573cae70da103b6010801f030605ac0764f658c5616727b1c6790cee020a7b0c6031eb53d7e02b8021003e3d427aec56d0ade1d527adc059003e008c11a8239051e0af27acc5c7001e1cf43a3893b00261b842a28617155a249c46d85ed1e3e21927abc6e10caa343a7aac315065a240c7368317121d39b6010801f1cd93d4e0b98560927f0ac449f4f5181ee03cc0af81889e9f18cc76a4f4d8c2e004a7a5c0ad1e9310442078ac09e8f0ac44324f458c2a185c2ce89229e871e5c46a4f4182ce0f9a79fc4cd122d3cf639a86d882c7058c0c44f3b8c460e5c37f4f398c6e18d40314f378bfa10f279ac3ab075a018a584c70b0e120eac1d68b0897df1c2c384859902822fba799c8090d993cc61378133076d3cbe0da89ee9e5b0dd4133837a9e570afc1ca88d09e530e1441e4f278d422ce43684f25822636740ae85609a8f0dd41bc82971a8d3c8e0e785989e430ac42ed86a89e3f0e5419581b51e25327e1e382bf193e35da78ecd031e372efc4554f19873205ec1ff4f1785fa3b641e287869e2b1bdc37a8399072e116c77d4f13910a1fe42c48f118d960b72787cb8711c6340a786c55f0ad2058c0c34f0987ba0dca1b7c36f0dd6288a77fceff0b0d31ee4ce801112c12f0e2b782c30f652afe0d78abe966b0e6c31186f6905f15bc16188b68a8b1b8430b856b0b92195459a8717105e16bc5e18c7b111e310c00e845f177e235c4568b070dee3bbc350812b04ba013c5c18545109e12aa417c6550dc22cd438b85c90ad6185c2448f09115a22ac44288d70b0e1bd42008ebb08be20bc25c84129e170d141854ef5805e3bd2784c6e10caa2cd438b8489005e1c6478481590b9215ac30b8eef0d421e1c3b3884910763c2c2c38ad911ba1bd422d854509553c2e2448c5b8802107a59ac6550b9215ac370861711d2239c47588851886235c6518b070b0e2cd45ed8c5b0dea1bdc777825d031e117c09587830f9235dc0dc4ef58efa3bd2784c6550b92185c143827d17b622343514f0782ca034a77ac4891dd705645534ed985fa) (ReplayFast.packedGroup 6 0x15c49785f10b35015e02c83b900ad016635c89330d2a009401180590b39244e15883951a1d016e041802100460d1417740599eb6177c489808300b2016c3268f7506160c4c36984c30e5d3dd6007805b0412020414e82951ecb112c3094f5b804a008c2cd49139eb6020a02bc00f11763d1434a86b91266020c02c80570042008c1ee83b512260bc43728899155a23843b88dd3120e3d6e1a485f91eb53c161fb86f7193b235c41046b98d72249c01180251f5120660ed83128d7300940118f05001e1ae44328fa71eea1b4446787711196328c46288d710be004c158808305e623f447a8f650d460ffc1fb86550cae19640a588a30f02327440c88bb07ae1b9437b4f65801e00840118f649257033c1ae485f90be24aa7bac31506663e226bfc00f0dc235fa35cc00f01061ae41a38f988d73009400f80231eea3e7c2fa82390d7210f27bac5fb1eb53d961be82f111320e546bf4f058c2a16726cec2871b3938e60cc818f05b9367613d83f69aff22ec4bccc9d1255245e16588b6921f0254560485f804a008c7b2476d897e133c0574083801e020c485890f0eda0b1c4318d7f117625e448b84fb10bd35fe0108023196b0e941784979801e22fc3b686c90106242c010802312f23e3c48f8d7f0106242c48780210046236c4708805174e1dc47ce89331ef60bc471c837d1eea0c024bcc00f1afe020c4858021004625e446d8ba71f3a24cc6ce82ee92f31db43648083121600840118f8e8edb020c485890f0042003c0118f050776218c3b682f1074a22ec4bc8cb50eda020c485800f0042008c48b891f05de35fc46d8ba71f3a24cc6cec351099a21f265ac37d001e32d437c476d921e3c141e3893b001e3df439c873f1176004c7a2800f1ef622e46bf8f9d118a235c4658add0106242c010802305e20df43b68ca3121e0f1c49d83c507860ee447e88f5002a1bdc37f86c71b3a1ccc45186530cf6245c79386a310de143428582af0b5e1df423f8aa69efb3c147be890e9ef7243c1e3893b0e7a3e52782cf051aff020c48583151afd3c16041890b0042003c0118f051006201c4028809177e2d2456e8823119e3e7449982ef05e20d3c1a8837d10ca21f41fc83f7054e0ac4155817702fe05ec497891f1c721d1c7bd8bc910de2f2c491856b117e23f447a80150b6a16c42458aa70efa10442c3846301be12fa7cccf9b10f93c160078f0510462e9c7cc88b91f3b020c4858021001e008c1778f9d12060d3443286d10bb23e9c4914f9b899e22fa7ccc90f05f6076c041890b0042003c01182ef069e21940f28b13124d3dae27d86e30df13cfe3a08bc89e0b243c17e80831216008401182f106fa3dd271cc0831216243c010800f00460bbc178834f06fa21941fb81e50562249c58b892e9bdb0e446f64dbb87220b7457ac25707ed058e2818c8481db19ac3a840839e7e240c04180ed019a01f4487831705a6016402b80250042007c007802301de05cc0b1816102ba132420d8dbb12761cbc399865315ea300c782886306f60dd471c824f0c120edc465866b0cf616747de8add10de248c5468bde95eb03b479f8903019a007c01080ef02c2015c04181631b7624ec3978733122e247c007885f09e2057403e890f062e0b4c4118821174e235c71c8913190a22ec39a8af49c73016402b800f06f60dd412783b70cd619ec39a80131c7221ba782c90f062e003c1fc8c0306fa3f126ddcf3f1206020c07680cd122e247c007801f004203bc42f84f102e6051448782bf062e23d400a83c70dce14845eb88e911ce23bc3fc88050f66204c3b88e2f05fa0bec0cd84e509d2300c203809b1b76043247fc5031edd03b6076893b001e23fc7824f5f8e822eca7a3c5e90b7d3c16007890f01da24ec1e38083123e015c0c48f3f12060afc18b8021003e03bc05d82fd100a23a438d852110bd2bd626588b881db3cfc481808300ae062457a80ec9c7b09241bd4e39953a22e257ac021003e130c07740ed81da020c02b805b15ea0df471c89330e6a145c3864e39922e020c7b54dc18f8e06ea57ac0ed0106015c0c4891f001e2bd47de8f9b1171322624485ae95eb020c79f8903121e0afc18b8021003e3e6448f800f100a208c1fb8af5001e337c7af801306a63d1a076c08300ae06241698059001e22ec1db8e390106247c79f89030042007c0078f5f01de02ec0768af59172132c45f40ed872a3cfc481890f057e0c5c007835310ca0bf4451880515ea208c6f880128107016402b82d301060edc076893b0a663cfc4818dc1191238e64878059001e0ee41dd886306e63f1c3994dc18042007c0c180cd01dd322600780831176322465ac6e310bd322648782bf062e003c04188bb072a3cfc4818c8901760bf465a880317823c1448b4c89872a008400f800f01de05cc48b885f07f213ec2adc8210aab235c5fd40ed801e020c45d83951e7e240c48782bf062e23f447a8021003e0f1c37080ed05fa02ec077817307f2208c40f87f9167e0b7c38c8b9107aa02546db40ed8dc20e5447e88f5002a200c40288d71782208c4748d771ede0b747e483f90e361c645c8825f08c6049413f814d1591020e79f8903001e243c15f83170042007c076893b078e020c28e885f0dce15542ad8bd7191203ba695c6cd03ca37022aac0ed1276003c041885f0dce147448783c71e7e))) (q (q (ReplayFast.packedGroup 6 0xfda584c2b107fd08be4dc807500aa3c944d0822f0782264458489a90c6630546228716982b01cc03880751fb12c2638089ad00e601c403a88e9174e26a469a83a51bca0cbc62c49898bb6309a117c9b91e4a26844d68091011a01cc02980751fb623a45d38c59062a0c8c19c832f131a26144c481cf182a0bac11786910e060e947248b089fb701cc03880750e363f66373899898b331643684f259e4a26b2607c3a5181d3c9638085d50126023c039807100ea15844cc86e7187e1b4446588c316ee2cfc5eb871b0e2e26341dc83c10caa26444d284c30626076c0fe89850562087479281b51bc93c9604980511e4a2e227ebc4cb13393f5612d83f69fa705dc1fc4fd18c2e26b27e2c6171f8a161a7e7cc9d07f13f1e62487189903024c0488c809f8b2b6446e86f49f870ee45fa42d18ebe0b427dec58b0d960b827ddc38514113ec61d283729f3b1dc41fb4f99861e015c1864f97849618427b8c2ef05d604f47b84f9185d63e261d083a300c53df617782eb0b32166c09e84771ee309cc0314f698ece229a7b0c24906e60a7c3064f598bda2d1a7aac6f50df218741c7877a9e9f0d3c1a8803e8c4b15ec31248ed8f6e23b279cc4790282018a79ac5c3051e1afa485cf350a2608b448583a70e153cd638687090752242a795c8fd075a1c3278bc8850ff23c442c54eeb896a157a763c98d002222f2736c71917221ac413f8aa69b4328bc6728a1a9b27007400d858e9b2324044bf87829a9b245c164875a9a9715ec7884d07879a2ac417d865317f921f64c0801110f933de15f831705f533b64eb89fd13e2280441e89f297df1bac45b4bbd855e2b22584c60d1351003e0078b0896e3003c79a4b4f801e3b1a580c00f16e12b3e0078f38958f003c6a54abf801e2fba559c00f1b2525c60078da080f3003c03c4961801e364203bc00f00ed00ce007803280f7003c03d4035801e00d201bc00f006d24ee00789708c83003c320422d801e08b2493c00f1a0d248e0078d4c923f003c676464f801e193a485c00f1779241e0078b0080c7003c0314903801e2b1a47ec00f156522e60078ace90cb0c64795446988d2112a422c2650499207600789068daf04d408946b9863a0afc67b86d0857b12047754027801e211c319863b15660eb415e88b9004e1b5c116813f12c20bb417884d103aa0d3443e4027801e18cc43482bd1172211c55983ad0c5a004c48f8a99001e0af445c88470c7623f400788cf0ee2230c55c88cb194623145df863310d218b400982bd117217544238ab3075a045c30a8027108a2074386873912c2219445e86b91e4e1a8c6818ddd094e0aa4157877b0f06240c3e488d31e2d2196007803500662d3c189830f10ca0ee41a182b11dca21f236bc00f108e2acc1d682bd117218cc3168013123e21a401a8037116a2a6436b890a923f0c5419d82ed016621f2485c00f121622f430a86330c5a004c43480350066232c6518d03169e2192485c2bd117222d4319862d002621a419186b9078e2a644618b3f1e9d1ae600782bd117218b4009863310d2211c55986150d72003c1918a99118a2efc32983ad0e1a175401a80370e7225842e2886f160e069c17880b31f211ae6007862d0026194c01a80370d7222d2483c6530caa25c44374903801e0c8c54c88cb1946175408b80330062009c40e8f270d46340c15788651d8a02fc43e834d016603ca47ec22d117e132c4b048f585da0bc41a781d4857b003c01a884715660eb431686390c7618cc03c8031057a23d417581d50c0608da47ac00f075a00dc018807b069e0754178813f08321c343a184b708691b5e32986b98caa171443745598e721c22041c3950dfd0096208840f157d008e58388d903562b02010c1af05860b8200fc0d1061900561a486d6801f020c00780151216007c1a283431f3222e200fcf89002b3d5404180250042007c0078f97002a22e426784cb1206247c06780ef0046249c21384c90ab210d2011c0231246003c00a88b91f2e133c48180831cda0d1c43285d9036a1b444628bbf1efa12f473f40159f2e020c35c891f002a241c1a48f691ec11ae604184cd12060d2c35c4015802a008c491800f0db61b643a18f59117500560118923036a3e5c041800f069621f40558f9d10de3df42e687d7104200546308e7f0c2a12e449d87f911b623d47b888bb0e862ecc00982b1044a038c1ff48f5801e0df41ca88bb0e861c2a00ac023124623f447a80151112222c5a687ff05c20b947ca82c505860e4c7d884ef1e9212fa7d7c5ff16293b4e7698b0e9f5319fc7bb4fa78cf61cb27cfc48309553e762f58025003e109c21c4f9b8e861b5249dc02312463e5458382e512760b827cac391036e0b927c7c2ab036608727bec023124606d45df8bc118c239fc17282e104c224ee1c9893a9ef705ec054812c9eeb0e6428086f89277008c49188fd002a1184207893b0ef53d8e295871a9eb7034418940a7873a029c1724f458a8a004a6bfc209053a3d8a4bcc2a30d7d24ee47a8015058a0b0c3aa493383b633ba497c41b19dd22661e58ac890bf1cdc39746b99cda020a358c14b029a1c6a02dc2910579016639986b10e5d008e4bc802280af0a6c1044023801e1ae4499805b113222ec011893b1afe217c0098f5b1e8a171c2fc85df10ca21bc32a891280471ae449980250046) (ReplayFast.packedGroup 6 0x23662e688d8932b1b94622498d8b9a3a5215ec08b057926163738e9a93031ba46c1486f8dd23402422c67b0b89095612a8ed68ed30a5472440f783422112049c051002221ba048c769011f0144008893a811b05b4189407380a22f32038c01100690146028899d0122268403885f700e501d60e9859c80e3325c028899d00e201ce61989b080e32634028899d0122268404789b5193226b44ca807500e601c47f08de5062e024c04684cd0876260420d84271ae626946f383530e6a26144dc85d103ca0f1c6238c82811f01d403980711fc2379404889a100a2267404783950c2a16642cb8995034e102c2818c5d192e263418b82bf15da1fd43fe8ab9169a132c4d884bf014203da80ec3b90e313fc61e68da89fc302444d08051133a3fc44d88995099a26047ebc3511ae532ae0e4891e99030e54576c31715d9315e27a8b7898ab0f1c0f28cf698a7067c2e0484787ba0c2a173c0cf06860c3a047c99500a2267462b80911342023c17381c9108d30d62f88b6085cf2654028899d18a60b9c61a82ee85cf02444d082e71ae5314e4ca8051133a30d4175408f811e3f5c18a807500e601c46f2899518a6263418d8c8098a70bcc028899d099a32aa047c07500e601c46f2899500a2267428184cd011e236c041408f900a1fe47f889b100ea01cc0388de5011e02344c08cab057e3f841a98985072a0b7c05080ef01760bfc0f28c5481ef2604047808d01de03dc65580bb06a6314c17f898503ca269280dc0ab06360b7a80cc385127d405e1a886da9fff17e46144fd18a4a1f62635c39518ed31161c586f698530d4c36d4b57878e33da432c25d04b208723a5c5e10b7d1c060ed8b568d870d4c5d440919fae1d2c4dc80910e6a26d4028899d132a140c432807300e201d43808ad911ba1b0a380c7011fae31ac4c083510db6171c047808d01ea219404985eb134a15ac2c3840b098a10d2380c74b13723f5c0488735136a01444ce89950a061cec4d6886518d62604039807100ea37946148fe081233f5c62287010bfa0242622c701136a26b47eb807500e601c47e88de510ca31ac4c08051133a26547f0850318530c541a98985072a020c0da85d71e26236a380c74b137230a403a807300e226b47e88de50e9626e4380870d06fa21947ff8985036a175c80b83151e26208c4568c44a02f1b647eb4fff9fae31ac6bc89809fa33f5c6358b851301219638086151fa221947ff4fd19fae1d2c4dc87350e763f444da5015993a24fa809c1a103a9205605080ee873f20541cf501184961832807c4271c492b9656c8ae4a01b07d41854c819fc2260260cc3bb183121963a589b90c2e32044d6476f8c2e2192361c6f50dc6266213ec3f907fe09f415940918e9626e42ba809301221b0c335876ea0170e1447946dd869e1b72804c19f123d401e15f82fea00b1cd436a50038ade063c2c450019ed2199a7ffc70913692fe63388bf89ffb19846ba82871fd13fee624871e9ff331cc38c4ff78bfe1b6a7fac50319891d2e3a58c97992e3f5a7f9c25b04c20ffa7f8c051186626727f7c25905653fb61a182ea9fd315ac2d84c9785e631ac65549a986723b223a5c98d192e261418f874b1126269462989b11d92230c59f89a89fcf186c3bd4893863e0f1c2b585cd03ca224c2d8474b8e96263464b8985063e3f9c4748ba71d9226c46238fe91349311e32a89ad0e82311a7f4c98d192e261418f8fe711d22e9c7648c5313613f9e4c689a980e201cc03a8051133a2fb44cc474b931a325c4c283c700a21c4c0498091136a1b847f38fe90c2e26b43a589a89fd301c4039807500a226747f4898c8e973fb435f86c10bfa1d2a7f3c9b5131a01c4039807500a2267430a8fe69fdb194c3348719134a23a42b585cd1fd707944484fe9936a3f9e4cc8fe589ea2fb410f8cc497db14845f64fe38c5a1c227edc5ff168d325e64b8fd7932a26c40288fd6992f31ac4c0835317323f82635c99518bb0144266899c80a301444ca4c3f824a0fe261bc0db07f126461ca8791857e0b7a117c50109fe1df202ac39900a7143437c40519fb626e411789b50dc20154049808f011a01cc038805300a201d438085611332147427d8c370f222f5c38d898d019e0d0c07783b71a4e31723c8c22f136a01547ed89b90dc226444d8808f01261c042b0807100e601d44cc84fb186e30fc47488e7174e235c3c886d117f626942e98c96986f1474049808f011a03dc07a80a1186e131c4c68bd711d210d442a840b097d26467ed89b900aa26441e38c6b13192646047822f136a3f6c4dc87010126158428e86e10e36239c40988d713213f86047808d00a202e407b4991811e1c0404980550ac214747ed89b9045e26d4370807300e201d463583ef133213ec7b58b7909d20df44c880f906e91e46049808d187e1b442e387909fbf0c8c1804bbd85522ef27eec61f055e1a8a7edc093011e1c047ecc5330ac1358e27286f5087e358a7bfc65d07a635d2792c0ab05c930e60e482f08e3b19846ba4055845e26d4049808f00e601c403a80550e0230e44d8871d0ac21cf43a3851d137226b44cc86e109f6314c4d286910caa1c5c22588e711ae1bd44d48d638c2a182a438c04f10e131963728f7e98b302d4178422f8126023c380871d0e861d1439c89b11ac608ba54dc5e3153531161588c1598ca)) (q (ReplayFast.packedGroup 6 0x443428d6aa1a704e40c350a78bb62792745c3851d16429c41050d1807e10ea867cb4f07c6340439950cd8d021cca74bc3411d2d075648f80b500ba0752048c5bf040a0242865c20507c60c2a864c6850d0e2d3a863c3dd0e65431633782b70d7d3a7e0c7828104a23a7a861ccdb0e5a19dc5a750c181660bb285fcbb100e542f627d84eaa177076c0f282e7142140fe1ca8d9d07ee0b746dd82131d3f07bc81f81ba921f1b841e385a90ae2243a12dc3950dc2208c46d88e91f920fe46bb8bfb04b639b40928e9ea173184c49b8768978b0fdc5e282dca16f0d2c1a4803ea16b1ce46a250b386921b6a858c3411ee142be19d8323137d42b619d89cc921f0e5418b82bf0e3223a447388ef0ff2201446b877105f60bf45fd8aad1b760b7c71c812908c6243a855cc051d8942a60e1859aa14f235c59b50a585623b92851c37d03820baa850c70d0e12190c5b847c1928a15ac5ba422f8dd6231446188d7167e384411787c10cb614a438b47c187a2268437587c10f0e3d52117c8c3167e384446288d713421bac38d8b910a561e1c553822f1ea941be1dd906e848f091c008509f8d0e1cb284ec3792137059c089509986e6425e1bc83e1022542562f08090a1270ea41d38062a12311b4328490b8e8a242a847c6850e6612742e248a58e322e444524fd584c23f5257ac25d15e9423618f82c903ba3dca845c6d11682325259bc97d166d3ce679c89e30ba6298a79cc5cb0bb22792028c0511e713d3e0288f4e9ee301447b84f9180a23e42485c05112153df60288f7c801f01440074b7180a22dc2580c05116012b3e0288ace958f01445634abf80a22afa559c051156525c6028897092c301444b0401180a20042679c05119e51906028864099f3014467c422d80a208b2493c051124d248e02889228c9f01443274aff80a22bfa483c051120d00fe028803e95ef014457b406380a2018a481c051120523f602888fc9173014445c46d786f20dcc0b386d6a113179c33985c3884a170a843c56b0b96161a61ec347187942161978a9c9f170b041978f8b1539420e1bd90818266044a83fc3471bdd41f639f8d449ceb014473a507b8e5a3404189507980a2073c791859b08ee3dc283bc3c7150941d636582fea0e7283c0f28a56a0e30f1c17e506f86462cc4368442d8a663514395829f07ce3bb40b084c9085a159a836c0510a66351439583e115ee034c2644f8980a23e22835cc9d18c941a63cd87baa0cf014447e860c9cef014473b506580a22dc431e8d089a9b014418785c11a9a16fa831cd0b0d4141861ef837305321cca6a7c16f1a9d417e18c81e50b9a15ac0da858b1102222c55c87dd0ffe0bec10e83f105b9417614e820698bb0ac477289d306a2175c1fb837d024626cc4bb89350ad6079417581a7043a1f5c3ea8bbf16162ae4583858b0b6a0bec30c861b08021dfc3648c5ca0b731247f44ffb8caa3fec5ed5059878e1c7a82bcea115161b8c5294ea18dc21b9c528470795061b84542402780a23cac82b870711fa04d475083790496009a829ca4f0dce2a22573c5d515cd3a860288f2b20ae23f42898ea120a5415e0288ea11e561c2c1d583a5045a414e50f905314450936308860b05320932829c4cb099a28b45c289c0a0a313344e0486380a200444314ea180a23cac3759053075608b45198a4520a23a8282ac79b0f4541460288f2b06be36e43759053075605043838b7108d6415c82890550e5e1cb425086830a7a266282ac05106fa0d7c308860b05324154340867b002229241f28a0d107a1b744ef505780a219ac4b05055852e0932829c0510dd63cac5638513148a28cc2658a4f0db21bac1a88e1ea0a328ac3758a4c9e5701447958708a09f014431e8d09157d413624b844aa09717b42df4b1d8bde2c72824c1c31b2d411e2ee85bea08b13ec66250438b9627f2820c4cf13e9341e3008d06a07f1f2c3e1503d83ca07a40dc503b872e0abc1fb50398ef61dfc3c387c711a634f2598c8cf0ee2230c55c88c5101e235c3728385058e2de463289a11b520d941b18463023e1dec6ce819716613e8e27584e502a63e8a81bc537206b19dc39550338c021b12818c3531ac131c63708c70a05f1b84662821f17ad40b62a28a0084c7098c15d502b813a0432814cc95043e3192813cb3f192940961e69023916e239c390502198ca407e10f8ea69fc327cc16389f098230c5c6084f679e861bd277cca25036a276a676c9f3070a33b2776c16b07cd3b6e515861714492d3e0288b4e9daf3ae451c4cbd8ad632f275cca571d5b13344e54e9b916228d427d8a448923124423384b69d2f07e41854e9586920dec0d182089c9325145e28eec9bdb0f8c6f64e0b8a76380e340872a9bdb1a0c3964dab853e1a3245dc051002222ea6c1c439087611bc20c4d4d82d62bda683c03d046d340614e8070993f13344df407180a201c264cc0510a7a00447638035192f00cc1894c8391621bd2345c2c71a0d0e1e1088386818b1c4c06240c785a6031a344c0510262018a28cc68901021a2a28ac51500be146262ec6cb1a990e1e3898386804b006c0124b7f8ba62dfa062c2d30189311e3728e96818f1c4c0634c45805a380a619c317193d2f361998f669373249470549b586be36aa4d8c32b1bd926b63728eda934b175c77c49a18dca3ae24cec6eb1d59) (ReplayFast.packedGroup 6 0x49be20886210b0d04be0ae812f030d49b64f18773142142c6858915123cd49ae19c833b1375490e4618b3f248549a664a8a1ea4cf32544f95265858e361c608814f01362aaa931ca2b1562285a930cc2713cd497e286850b0ef5435e1c290d68b23164431a8f70a4bb0b1c7494bf382522fca92dc38b05820d8a92cc17b15911c1e92b87070dc229d450d865520b1495e38d8717243e195490e5255a2f61c62916d22d1511494e4028cf6a4a319dc398524f91ee1832926c3db07b20042405c80b0e313cc6798837a86ef23dc1bb81d2a4970dd41bc8297049d49264ff89a712d624a412d8a7ca48f29d44f68a8714364494502437784de0dda922c3951405490e64a8a28a4830f0472251ffa3fe2a2291fd17b14fd48f64ee81e5141548ee53f8f6f13fd48e678f88daa46f08fc1bd523589421a3a919ca411c96297a5b7c9ff16de279a918c3bb144948be4fa81b513b948b61e38a18a4572f5c5084a9386462a4a914c73b19b5489e8a582010021489611f81a4a44729b44f78a0720be2872910cd970d1946ae8d589eca43f41dc50b521d878e284a902d20514792c2653c8b0913cd486e125837aa4330f1c50a521797ae28528d1d1a314f5452e8a58010a42b29d45358a8313da286c909c655112548462a28a249e533ca4545520f840a0c2a906c6550b6d482e50a8a6f107a279a794ca3114ee2a144f78f29143931761dd831f100a208c62e52098776284a903c2b118e94816541850314b5473e8e78a74a4070bc417583510169407e80f8b78a40335f437c51ff945a47f65bc821f192947ee32a8c94a3f335f437c838514623dbc4f94ce983ca33a28fbc6f9070a2fec4f951f5870a0e544f94dd79bae32528f9c12507fd47c651580c5140139167228a30a3df28bc5118503143d47b61e08a26a3d7091c0d251e9865e281a8f3c34105d547961b491e386c6054408751e193c22c2452d51df938637a44ee51dd9612279273dc3691cf60d927f0c6e51fc146fe37291be9663264c48a8a1f147a282c8e98b30a3b707fc18951d9945a27ac5398a811e5228628ebd0df037147561dd8a16a3a70eec50551d18562278a6cac2c7143124ee0478d9512751f963f286d0a39f140c52b51cd8c160a6430851cb944a2ac45084f459e8a195450b898114553d165138981142522d645d809300223d1445a51c983e606928e3c07d0d2147165088545142d470e50584cb141d47061e38a08a37f0e2c1b4424184821842624cc4919293f861b4836b070a0eec50d4cd799ae3f828dec30d061600cc0ff8b4ea3770f3450551b9836a2762390cc490e4146de8d6871aa36b29744e884cd147d46ce51783cd143546c61e08a24a35f0f0451751ad878228a28d5c1b5140938a65178a8713da286c19383bb1c5146a651d91a7899e27328d2c4cb13c1468e4d489e6a34305ac5a7519f94b246762658a3aa3372eac8524ced99da2812749c3271d25466653091979c32290a8cac13f02820bc28c9c34105dd464614f872aa31f287c52180c513e946361a182eea3170dfc8c34e29945e286c53a8a871c5227b28c4cb791449439e14f90e6a30f28bc50d8a75150620f44f648a38022228a8c2cceb0df1460e7c482f0a30300cc01b84c8a2ff0c8c368515994d22a24543915914e545f671c903ea2f729bc32a8a78a2f345b453f516fa2de28ba8bbca270caa28aa8baca2d151203145015173945a280c1608364a2e328bc545916f818a28126c3c2c11b0d45b64ff80c5145145ae0808a3096532ca4488516981020f9a8b3cef913e545961a486d8a2c70d341765161865e0c5c50c515f943e132c511515d9b1e29f28adcccf0ded45662a28a80a2af29048aac4cb14bd454e2658a54a2a3017c03083b4a29f0e544fd514d8536452e12281a4a2930f7c1f08010a28f333c53e5145a15e1b428a1c7490abd45064d489eea27f287c89ec4cf138144ee14f82970c1944e61f283e3002144de0e28062a26b04045174b2f85822cba899c0f301ea04dc05c513194ae289c4fe8eaf139544be5158a0114b638dc4e75073a0e62782896c34f05d544ae5358a7513da286c502905f857e417a669ccd314c944a626689c8a24f132c52d5125865e0afc7494f459e8a21a2891c16b02ca0dea890ca7509f6292288fc1b50656088288ec5cb1fd2446e59d86d0a23314d429888b5802222d2322c3ab0c8a1c2a88bc5f520f144561678796a22719ec39950e983ee43a2888c5bd0b8a178c103510f8cf62f3a886c5e30b7d37160828dc4a2170ce46f851098a7a14ec038510787ca14e4399510593c2176c52d4c99a1fe14ec88287270e463264263c2050626325c2638d94a20b43fc29d853d22021cb41f1808ea20343fc29e86870cf6435445150ffa1fe440439990f1220733fc01a8312a2030f8c1f2872521aa01ec04750ff8e5e1cac1f290f115ee132287ec0cf0992351439583e515ed43ee1dc8dd3144d43e60fc8312a1ef07e418850f3868e43ca87ac5371f09170e34285c2a1e70f9406583109e8f19c47a350f181a243227adc3e51eb543be1ca83f8a1db10a467c83d907b6023a875cd010b8143a62f185c0a1cf0a4436050e5894205bc14f8010a1c710a40088036a1c319fc33e8b4ea1bf1f1c3bf50dd81a20f9467f8076a1b70ac47cecf9d11c143661a08d04a1af0ac468750d58406))))) (q (q (q (ReplayFast.packedGroup 6 0x21a274ac30d1d2a0c4a9d1c71b0e2e0ee43298970a6ab1b8415f83c7062e4d528e2d1c514354e869ab8a42a73f17e4791539d8dca1ba4545539b8d5218642554db58dd20b1c6da53998bf641e2107c1cf26e208e411a828f041d4e5e1a78d32a7270f8c9c9488d8b922234681490f921e3dca36fc5ff0dbd4e564ae89c8a7271cec33c872ca7230cb44df538f8c5644ea9c6c37f058225744a289baa71711cc25b5389882e018a9c3c6ab0b461a9a6b3c4b51acd4e163bd877f0eaa1f1c05282df05c60cac0dd5383877e361a9a9c61b036e2c1a91fc39526a5461630b9184804717340114f5593423d52745c35f1d15433e06890ce898f0f8c263504f8be6413a832c5f320c9428634a923e811f19ec7d38bd30e5614f404746458e8a191411690a0a66f19ec39e872b0a6e1cb40b7808f80e6171404782970c2644ec236904ca073364c81c51858bae4cda44cc6e11131008e6c980229e2b022c78a4f558dca3d52487c02d121d39b60448e6c91cb0c5c47250d78dca435a7f0c6ed1fc1363e6c7918491a7364c46953298b924ca213dc5c904f5131e34384c69ffb172c7fe438785a60e1a0f3c57303cd078e2e681e296b71b9c5ad50bd8dc642f2608c2bf18214bc634192f0a47f168491f51bf858246fa597c6e5165d43f629990fca4830d7c92051198a664462028c27300a14e063be877b154e079c3aa537f810e02241ff537d8c6616620f3c65903ce16c29bdc6591b3a16c29bcc657154d39ee04b8e7aa25f3d0c8fb4e9fa25e28aa6c0ce9f1b014dde3818d5516e144be1e0912ea6374c6c4745375899a27329b9c1cf23cd4dc60e48f7ca6df13345114c938ba2079418f8c930ee51b7e1a986dea6bb0f049ae536d862e0c844de536b84d61b129b4c80716ee08729b3c7dd116547368e680f70c214d961a28d72a6c70eec4df536195162a0c99f8c4911914d7e80b8a00a6bb0e141609352a6b71cf436a4975946e27d451e897513b94cd699a90a4a6b30b1c7998ce8a593297c52a8a57259229829abd2b7146d4d563d9825aa6a70cb40558e879d0e096a9a8c6c505261a4a9a7c13101694c6e402931aa63b06d45e24b5f93d228ac5388a6714022d7c98e534d93f6340c4eb512fa25e28f271bca2513f629b451b8a5513920f0471b534b8e862f1a9a4ca2513b6484c504534794aa29844f09213141d4d162528f5291cb239467b5265877649928c5d18b145d4d0e1f18e2ca68347c4542533f95061954545533d94ce195453651c780fe471a99dc4790ca14c864029320a397472c53653398022004a446c88d0ee5418e83186f4a42348445185337863e0ac441188ad11b630146818cc11f6a3cec32c83991d8948469088a2aa66b2eac6745333989a0c02998c19f00694cbe46d8d30a37746ec50f532d877638da974c0ad25d14cae4088364a6530aa432c8c74a64f28ac61389daa64b30044ff5315a62a28a2991c8c315724c8698d8a28a63f29c498eca1719d227a298dca6f142a33a44f3531994b205fc4e65193839e464a98bc32314294c561dd8a14a2d301fc8b4476187ee0fe413c81470ec149fe5078c9f1415117e22f927ea62727ec2b589fca62329e479089e6a61f01fc03e868ca61b1eec0c0530ba2fe3b1a984c90304ce0ed2983c921133e299c512906f14214c160b0816b01e94c0e37a86f9070a3b6a980c4010b5d3d360088f4d10d1430e8618a72a39f28e48e792a0a5ff140c51c52fda3a64bee50f923d1b52282a92dc6e524b5430e6748a1892b30ccc4ac507b87ba430c83d52f9802221a217bc5b505ee1e5a97bc94513b94bd603f80810cee0f9c39852f387c61cb28aed15d1b124612978c3df25df25c403c4ba3821e2e8c15952ed95720c02975cb79144509ee56e8ca30cb23fa413d86a2a5d3029401252e7899e290a972c14903014b862b592e0a5c722e438652e1960e00942c348358956100441a8848a5b34b644e552dfa5b6270c26589c6a5bb133c51d52db89a2133c51a52d9899e28e296bc2950346083a6dec6e91b794b5628e8ea6a5a70cbc4fe52d1899628f2967c34d016606146b052cd874a03748b180b311f94b069608a3ca5971f1c0dc52c98a8a296a963d271146d4b1626789caa5870c7460352c1899e273a95fc24b03494af630e850719894aee19789bca3f72a0c8fd8a2e826f04dc09c82eca57327045bc89d2a56f28f42a28a40a56b290c959c4cf13a9445688a8754a563076c88e51e5800e0b340c891e4a55f0a5c1ba4d2b858e34aa956c37f065e0fda955ca23058227e2954c12504f94a9e283862119890a1e7f482870e314a96311838d1a614a8e6328a28a5432de4513529f827e018a94ec6531ae94a6e37088db04b622661e48898a5333fa40ed830a9feb26343118ff4a52f0f6c1ec8e74a52b18849378ff595463fd2942c98d15464a12949c8d715594a4601d8224a51f13444bf528d810e02241fe528b88fe16ba943d287147146968d289dca5130acc09152878996295a942c623072e34c2941c9930996266a292c6e10a4a149c553877d250314241cc86f883c7078c3308fe8a4ff118c2c3527d899e274a61fc8cf0ee2231446b8399187e1be293dc8d7177e1884843845f198949e6017802d0b6949de26789bca4eb1984939c3c90e3149c626789c880a70e74029501384ca404a44cc0551131) (q (ReplayFast.packedGroup 6 0x531623c8516a98712c421a94c18fb61582a5fc1c126e22fdc00884231b0552f60e081f5046952ee2f085968ad31c242398568852312542508566851b0aec146829106e52bc618f81e515e21dcaa5cc7430e161c24a5bc51116e152d61a98d1ca9670d3c5038a43069228741a989d50156294c8cb8a611f362a2c82b839509f64f8210fcd85043e47e22adc3950562156c1fb4fcb872a0f1c7b7825b11c21fe4402877105ba3f2c7b954b1900a096a126cacf0b3a07440e4824d08d6018aa57c14b02920bf2a56d17f16824162a55c32113a152a609e9308a94f07442cc54a59e46261aa51c2af04be1a8aa50c5e31e453aa662082ee8233051c08c8ea8a93f1294660549d9382406c4f9549b87ba1cba8f2d1e503753e4e30e8f92a9333c5466054978562078475483fc97e32fc417d5191a3223512a4ac2c303760b92a49c9151326287c5058a9120dd2cee2d78b3b22fd524648a8993143e282c51e8a370baa41baa47c67925e525d64ba8a1ea91b290450f8a0b147a27741c29019193a1beaa45d195240537466e880aea91317742de53c9a792282a7a3c1f71e8d44c69049130a7b34f6452b525f869a08c264cc2f319313d564d0925f1ea903b639980ed0e5d43ce32c90f2a90f068c103548583ca088aa41c2c714515206087836884cb0994127545f869a0baa879c1eb1fd12bfe54d81fd221a43cc57f510d83fa443215cc0cb057148c69188a109af7069c0508cb490d721ac540945f14cd21ae6bd886b13d551f6a3f84cb14ae283ca3e8a54a8ff28e45058a3728fb172c8bf547b9c0227f2a3cca230776283aa3bc03d041d51d62e58a64a8e7295c2e78a5aa8e31f140dc546f87021df2a36c84514f54a461589290a02b0e1480a50f7862a43dc6d7546b98ca287a703ce0713b951a636189cca87f50fc5114ef78e1a3bdc384546782d61cca35bc6b7051a1832a32cf390da14b2e96587e28b8707f42e15463807a08caa30c3e323b507e61a3803d03f137ce4c38df31305517e2ec89e8a8bb185c500545b94ce29544e489e323a2246aa2cca6b1cfe27b2a2bca6b17be29d21acc359046151568b08a8f140542a62fd90a8a8a712442195451a61e059c399544f839216725a8cb510da1513650286b9143510de302803f086d512e30a8f2285730d0c18642398572072c11c41c7838e1662a24c011048a45241b95447869a41e277bccfd1ded51165358a05179a27b2a21ca830baa29aaa20ca83184e27b2a1fcce7141d50f61ca87e4a877283c76789f8a87305f41fc4ecf857e0e547674e4993da29ac5178e49140950de1608bc4a86b0cac4dd5433872a4f82a18c88517193b3e7678082a85f064404b8760a85b175c7e24bab85fa2eac87750b38bda42ca0eac1d5129950ae1a88948826f04dc0c45429946a477c51e5427900a301a441c883002131ce3708c730e2d50961e38a1a893b127425085bca8471be430b914e9e5b3cb41bd54218aae1b52a0fc295053216faa0eca8513de340c536541b910a163416d87b2a833090c318860ca82f283c67b89f8a82b3f3438c5413847e0de2a08c74d0da9503e6f889eea81b50040398af70b7d502e14f868e806b00d401b85c0a8134db4a0148e585622392a03c9fb057e2842a02c5c10b7a0a743475403878e313aa00c5c11a0216f297cc41721253da61f083df22923da497c8093117639dc009856b0c2e223265cd14719a632e437f5391a6da4e429ffc351160932e665c8a64a7fb1d1c36f53e5a7ca274a9fdc9e714f24fe62e88c2698ab29d45458a831436281462a89ed267e4f1415f88070ba2079456e85b10d8e313a9fbc5d112254fd653a8a6b1506281478e89eca7e70afc6d953f183ca4fbe32a8c4ea7db1b8438d821f1a613fe63708ff8a7d728945138a311456151451753e98fea2bb29f3c6e11015406e15f901aa7cb272c4e7854513914f8e35883f8a38b28748e28a12a7c30afc18b93bea7bf2a1430b8a6ca05b27f45038a05205a27ea9eec05f00ba19429edc92912d6269c56453c19242258c4cf8ac88c9b11e43264c2b940a286c15f8a051436274c18dc31b18550ade067834b278237ba0fcc2b703f208da8e7d1cf14e94f665118a0f19d227829ebca2f13da33a450d53d58bfe30a2957d2af06f1315653a8a0513da315450d53d38d8a1aec14982baa7a328ec9bad37514b14f3e0688b4e9c97392c520523f938629044fa8395160511be15f923e887310ec21c846f096d4c7e98f8a2a9ff746ec51b923d1ff54f365088ce913c53d165118a35138e27e41bf895c936b3d144da91c10e3d4f2e4e1832114154f2660389f4a78f2c640398b7a9a2b0d2468a53c5862e0c7c4eb4c07862e301a9e1c6ed0dc231cc3834be7819e2f9a9e0c073061d313e6278718a77f3b3c37c53bda0260dca9ddc1cf225934ee1e386e11a762f5c55385250efa23840be8399104d4c6698c8b08a7730b2c3ad53a1a74228e231fc63f1a114ede02f805d0c994ed60e492bea6cf4d9c10e53b380ba074448353b186a23e247c882ed03a202cc0314f6980e22d3c6648ec68ccb3da43324f2d9e5a093a9d7c3c305520ff29d6ce8114394eae3ba877b007606c41124d33869234ca487c2bf062e243c9aa53a987c21cba656c6a3195a0ffa685c61d0952141c3508d0b01053c7678e8c60a74f0aa435153a5a292) (ReplayFast.packedGroup 6 0x1724509524b8d320ffa901c3e5002146063868513158d4466169837f05ba44649c6922e9dc73b8c4ef5119a72a28da84ecfe3045a18b438582671cef19ac306418ba2d21cb4250872e822b04540c58142962702041f748f5868a0bb236bc8f50e823b1c1d286d701ba2c4c73b82ed213a02d273bc8f516261b5c06e87410e6a3b1c1d2834f068a39dc1789203213b4d3c67e8feb86f23d3612580789cef0e948098fb106f253ec73b816700be33f41f786130102112a589cf4d0dae03743248633074a4eec30a88f50e821cd43a18ec7269e0de41ba924b0772068c5898ed714fe53848bd871911d6328c9fd4f4d996a3a960e480788daf0e9436b8ea5291523d61d2870b0e1a11e46f286d704d2018ca45813f034223d2763c3a506a20bb40598e7705d63a960d0807880f7044c95783ef06e901e603d807900ee004273bc3a5213a3ec273acda5087137961d2870b0e1a2c8c5808649026a46540e4924a98f7185c6904137a02e04dc06784310991319e2908ea6983f004460f9448988b14cc8c84c1f848a0f7c5a7c3a902260dea4ccc7d90cbe12242db49618d960b0c162875b188a1e2c33085b0917f1ce42ac94b70e1522f63198ea4906720cca6848bb89d6115c37a48b5865e096a451c3a526e5094e1b5886f04a608f243ec4b50c0210ea434cc6705b920ce45c94de903b079438c8c4f100323a43658fea8f830b043e042b79ae617dc45e86d481271e5c46a8bfa80e3114c4194037878e0c5c15f8e868063201441183fc8023004445f801300624ce46e180110026460466f853e8063228c00880132302508401b803100e21a5445d881d18f614fc266887d08722c4c36185f7056e0d4436980931cee21a47638de503ca0ac42b581b51001214e1dc8cf6903b22ec00880131332460488c86e7103a14cc34a851d006e00c40388b1301261a4438b88eb194622f436a85f70c0622d473b885327f21854a9648bd8da6155c21d48bb8d2a0044009899923022d3c03886d9061e3b1c45e91190e86207437388bb078e13ec4058d731e9922f60088031169e31ec2668c1f10f9228e0098b4f00e20c541878ec717520c7c73b4013a84200445a780711cea228c00991810a3a22fc4cc84cb18f6446440e86e70e2e32bc4748315174e0c3c98548a39cea50840088037006254ac45f84cb18f646042f9860112c2266428e911908320ecc73b86e700be2d3c0088071114632bc18a8327061e22f24b0c4b50869228e3298961114554b630588a2aa5739d40088037006254aaa10c011006e00c42e3952f0126508473a85cf2a5950862e38011006e00c4a988439087650848c05531802200dc2e38031087612d45a78b610a7e1322a97c5c7002200dc03885c0aa5b4ce4a95c43b096a22fc2658c7a983718f460d552980ba090c83355278696371c393830c8bff17fc36c5525869e3ba2696c3c7118e1c6438f80bb0d8e14746968b3aaa471d3461d45ff8db617fc3a65521884e360aa5fc03d069a0334a5f8036aa3f290c2818a8a9b43368451782c714352b1619582b1036a0f1c5eb82bf18a223a45e281dd110a1fe43d9839107262694170856d1589547667e94c4aa370df47b54c699dd20d1479f413786a231a46f78161026d54662138c4b1c561254a02506ba0d6368aa8bcdcb20bb41742e05515839e165401f843c806b07f42f183eb221a00d467f9049279d544e23a91950a2d54462af85672a1f04ec0c34b6b96d61b42a86c17d023a0ffaa85ca13143a195429086e70e2d4cbe789932ea01f1bb466ecee9069e0d1466e900eaa13129462555018a42407aa37c38328dd3b0e7618a8aa9ff41343054d9b9b362a2a8cbcb3f17d93cfe79f900f8bca405ca8090571c96465c58b94d50bca405c80789bf138a14845f68fe511ce185440994ff1399403e2f284cd201e28eaa83c4cd1481540658b8a610bca2c5c50783c714be2b34a6a950111aa2cfca82c7192a07194c7295501a5d61bd430a8a590cd23ea42df94870c1953fe27286691cdd53f627d8a4a9f773eec50d54fb86f20dcc0b38ae0a3830ee41b98e459c8a49048e054f989f6202aa7ac4fb1475378e1e38a0c97932f24a7a81c91bc61ab475554f7a48236a2a7ac5e5006953ce1c286faa9e3538c474880529df0f1c1804e358a66157a140c2bf1c69085e82b8a8b267e1c5a06dca0501422a1c8ab8a87065e28bc160837f05be1fd455c8a1b1b4225dc49a854114a20cbc160837f05be1fd440683bb0dd60d8c14081971b0e04140848ab91822026c5e088210ffe1f9460192ad01b6060410b87b90f961d540f785710d9953b61ca8faca9d712b42af4189827205740c4542797ae0f1ca1388e8a9d3539c15f9070a9cf283c2908a0c9c6b0dfc71a8c02a9cb28ac51288c9144d538e64a91c10e3153863738a4a9fcf18647f354df8e1a18ec11654dd83a2018aa6dc1fd163953660da85d70c2e3c4aa6bc7f910aa0cb4521901b0156287417281a714a613345308bb713de06d453685f71f362a2c27d84bf0816166a109cb070d46400c12b821323ad535674d8a5114be13c452054d38e8653463858709074e08b2a67c343074a037438582e705d6154c0cf9180a99b2f0445b882f05ca0b14a65c75507261dea743c3951d0d238e61388e3192949661fb83f9054e4962a64c06316023422a63c5451499))) (q (q (ReplayFast.packedGroup 6 0x9f2ac1cc9d07fd56062cb8599239a23dc234849b0c1955fe12585972ace55f62348f96aaf70e5430a862b159e2a1455688e10ee2503c1dc95799a3255de099921aaaeb4cc42dc8598aae719b43378010aae33e54170802105ca0b141c98f489c8f17343bf8e471e91533619581b50b9a15ac5df8bc118c2162c7ca82e108c2103c36494cc97730d2c6f782e7177204daab7c7431b8d1e863d086f4a517172432b928b0d4150762ba8695283a27bc24185d71981344e38c8ff911ce13ec46b8a4d1a26291a589c07f162555b63ab840d0ef955ae1638f331b5155a647388d71aed559e306849b0c2135ae33e8d6a82cf059c040824906e60a7c783c60d0c2611b4225416782ce0bac1769013269e0de20b3c3451e9a0dcc1bc94c302ce3c1c008853b0d02132424b8612a7e74fcc5eb55658e561cb466d956382de00425eacb8d17aa5582792c3951e4938f61ec8e3caac30ac42eb821ca9d301fc04083eca4c713c45294e858c0652cc5d44db18ad6103c208801d18861b9c5ed865511921ecc93c87170332239c40984e909ca02742428db085ab06642e4856b09f213f4109877f1e921f3c2c591d705ae0b52109c5c926a6186c10942d58332475c15f82d526f607b26eccf2b296e4602038c5150dae01c44fa89f90e831b0c72b40718a2a2b5439a821124c637644af8a4506de298403886c3138e0cb43a088e911de1fe44028771176e539ca7482bf078e0c6c7b980bd0f6636ec3a981db163a295a3a0cdd90a2a2b543a0873500e2298452d8a4506de2edca7383c71d0a1c62038c6c300e1524616d84be80e3498c6ec8a450a2a2b5439a8a610e82296c1b7891d12be13bc4e380ab176e283c15f942717ae47fc05e88e911ce21443fa87b3102612fc18d819509ca100c2be80709bb3498c361931109de145456a92630d861cd470c9491099a250c48086e717522edc18a927f2ac20afca1388e911ce31443d98813033613942748407029e026c6ec80c2aac32f5c64f54918a42387a931c6c3146a28cc28a8ad50e6a290c29086e70e8228f4277926310e62cfc5f6871714161954a48526393860cb451a817f0a421b9c48a899312ae363425484a7176e282c1e38bed284e23bc05f87711ada498c1fe54c386f20dcc0b383eea92342cc51c546d88d64132a33ccfd0e154c4670f8a4497a72f4c988940b87c20f7c008531197a61cbc84f853d00214b7e3419420a4c70e4c5de51ff878e2cfc55c871919ee194c32a81db2096295a638c52118e10c6e15f831a842f085c53a519194ee28744f78ce91461450e9788079041a4afa829c24b06f140de33083cf0e3124ee27a87a11a41214e39f90368acb14cc4e284ef09f6274c39c8f8523221c34008849521a61592357c1a506e6076c429464ba3fe2a1a2aec427236a01e42ae864b0bc2072465590e91d56166418a803f0ca6185421d84a50d5e4b0479385db0d1f26ec26789dc8c97109c8da855d00f2192c2e385ef20a61a3c2648bb10a3a14d4008893b1a0219fc14f865306260ca496f468f884e46d42ae80790c9617bc01f84c30d1e080c0d185b901a601fc0af94c30896184c8d4468f8986109c8da855d00f2192c2f390530bde171c2e2868f01a64384329803f2286129424a92630022502c18a920ea28710d43ed95652285498e36888cb19464c42347c653007e01e48da807f00fa03440af816b02ca1a3ca61921b0832112c21a84a506520d6c368891f1196230c8e68ca3167e18543509262a0a7109c03c864b0bde00fc2f385c7236a15742998baf28ce21142e28653219243c40af816b06520d6ca6190b5123e10648a381a1086a448c25294911e4e273a2aec0792ac22ebc2ae90530c9651b4a33c2030b72519c069455d80f21574829c5e1195643a4610835a8abb01e42ae864b9b0617040fb803e8abb01e42f7855d0b8a308c0cf835b123d15762f385ef13d600fc54085c71512414cab08baf00f2194cab18a870562559421a84a5096212545b8855d0d52192c4548b3f2acd1576385855d0e1d559e068816b02ca2e24a71464ba1c2004432582711b2d559620c87db08ee530c387815f21a5558e5348a89149e28fc30b904511ba328c6134473845a157c795870908e6192aab0c5310a6a004449d867f14f54b7e96e89d5138a1b9c65751b5a5be46d2a48c4cf29222902aafc5e320f1537e33d94df1089498e9318a84aa935524523460788da4134303465184e21942aaec6f51515556e2908a34aab329b452a8521148d555e6c98920aaab25f437b55538cfa554633f8010aa9f16fc1f5868eaa9b28342788a0eaa9736b438b55498baa2932aa3c1ef05f5181e30385bcaa8b13ec52155438c5e12cc35d554183fa17a472f553f948613ec529553d947e13ec52746738cea19cc00846638dc2235c2ec8aa70ece1df4453862124f6198c37a953b88b63302a9cca8718e62a22a9bca470bae277aa9aca6b0bae27b2a99ca370baa28f21acd46306b154c61a18deeaa5f076c627552d8ce2394aa95c73f0a661cc243ec03d10f9543ea87855e840f067c10345c387c60f942e18010a9bf1da4309548b8bf6511aa24c2972276184c31a904ca84314f429d8010a7f700ac0169007129d4e5638b828b0e35380e00885371c054e36a688b010a260ea438653398c661c242cb8abf88ea2afa985ca171422) (ReplayFast.packedGroup 6 0x1ec2fb935f165b52c467b407b8a6e487c56386ed150a27a4afc8a71142e2c3436780d5135625bc4968a671126197c330853914020d445268c6d0a824adc596837d05d65644809807b00fa530a596c4fb278614ac5964539863e0afcafe4537961a27a45638e8119e22804707834b0a6e3d2c5264537908e0f7439e872f0e5a14e429b8d009e971b8c53381b506560e54afc8a710b9a1bb44d5896f125a2a1494292b71ed613ec46d8b650ff22f0c78b82c51d8f3d2c1724e0f99e228045638e8114ce0d2c58689e92bf229c452d8a4d036a0cac1ca85cd135625bc49686e309ea2fec5b288db11aa0b0c16288850ff23c7c78b87f3131a0b943108ac10a4257cc5424ac189d2139408d8403158133c65868ac70dda57e45b3c34b019e54c47cc83dd249a2ec46364b0d961a2a145b3834b19e2280458280cf2a4e04da678c9e914562d9c7408a67158e1b94afc8cd18f8229c25b3d5f9161a2a145b38a5b27fe4d6c2fb8b5e96cf57e498f880311ae29345638a2b070a2cda586cac71456031450083510e260e1437286ed2bf2035480b8c6d0a822c3406782e7061a2ec47cc81ff19e24f1c264843126092c3651583c113d229c44d5896f142e4c7c163831f03ca313c40188050cbe1984407882306ca04641fc4ac7abf22a0c36189e9158e28045c28ec70e6a1d0c5158bb9150a296c3748a17058e0c7c586852114992b1e5418ac70e86296c39a8a850d8627a419582d3149a1b9c2908cd1057e285c067834b1d020c3418791330db6299c1dc81db0072171c0da8b670e3533465418ac70e86296c39a8a852bf2293429086e70d8627a41958a71161a033c1a58e81061a299c1dc856b116e239c38d4b0d950a29c450b921f24ae313456b4ac795061b0c4f482d32bf229c406a8dc70daa379c50b85c714ce2d7caf682bf03ca1d7482f840b150606d42b5832b147a104466881171c5e02b456388fd0ff62c34849870916ee106c238959f223d33464d5892d0efe383c3bc8b07007633423aec32b13621d747c756018dce4fcaaffc3ad05d957f60da95fca7d30afc0da879727d1390e15f81b51c8531e61ca82bf18f12d965b282dcabfb096c1ca8d5aabf33af4a5a8949062a0d44afc55fb8dc631ae6358bfaabf3285cafc8f9d8bd630ec5e7935b0e6a3e72afcca01057e293454290770dce54be2f58427179e1704329952ea81b05bca0655f78bd630862138c2100f157d630186db06a6273c2668a3cabe70f746f7536da6da26fc19689f0abe30f1c5035391967e538a63bcaad072a4e4463b4e9f9d3e2a120c3d0f12bde307cade8186a6eb0f840084c1f9b1629f20c3d5ef2b4e57bc5378f5f21e21cd43468a150dae27fc53c8a65169e279c9ba94d30d8633f460f83e107be061c008829121e94dd6af78735147635e49ba4b4f856207942e883170d922d3a60fd0f11ebe57bc39a872f0e5a12849878c1f00f12d3e0da8af3043a194c3ea872d15720ee456b468d87ba526c39684a1261e1a3414c8b4f1e1157bea708a7eabdb3d7c53c55eb85360832af4c011019a1322af3c73d1a89579634a9403018a07944ed54038caa500a40ec5a113ae281c72c83c71039578e58994fb1e0d57861dc872eabbf19acaeec5330e55576e15f8fcb86563f2aaecc2bf078e2f12aebcb131e0d575612594c2aba70cac557839529b2236a840c37b21020dcaae8c0792b8a439490d90811a31573e03c92550e32092c3298f071626249a8fdd1fb14e9543e14884952a1d4f969f289d49eaf187c1cb8f56a86b5734a1a89bcab9b0cb419b89d6a06b14ec81a51f792fa47daae5c9c52b931334519532d93a6286c5028a5f14824cb451755c7872a2fec46d87f915da49faae2c079048e3c1aae1c6810d060042a83d50714bd547689c842918453bde77b951d2b71498e9318a42ab832b5439a8e84ab7f17e46148f9b00f2070c9be93d0ab7b1cd45e94afb884e2bec03c55bba0a2287aadcc70b19ea376aab5c3bb2ad5556eaad8a32a37746ec52155b799a643c445b55b5940e56ce5368a3113de29dc6dc87c0ab6301fc03e8692ab5f0f04510549d9412527450f55ad826a0dd2a65ca310582281a878ca290dd6292a219c419086525064f88a111282276255fcabf0e110a3e14e828f0d793e7661d85eb084e1d3439186db099243c486480cd06a93e561be8f9d1ed518fe2f9863e804300847ca94cb05c937963198de51d39417682e85bc9df711f477d55ab8ca6240aa62c70d298a1c2aa33c3ad28cd52e6795918100a252e266ace0b1bda335400855a9811e27faad3c7351bcd39d673a84390992569603f80d2989717dc62584271d56125421c48ed91da13a2990d32111d1568e6748a48ab431d0ca5c9599075a2c02612c5f91849376e3848ddb0e15567615d86be875756741d583ad1602566aacfc0390869567639c9598aa2702cca89559b845a1562a89c34305d93796a89870e849b37943198f2b1646003c0a0824cab331c2c38686490459565e32494a6ab1714dcac555959d56109c3428438ab270d4470954dda9ba0baaac8c351218137563158dd484df18cc59187090282018c1378ed480e35644849844b1a6a126c038924eab2318448e688f7212601c469a48bd95d611d445e558f868a0bbc679891eab1b17dca64558b8a720042ac4c16d0021561e3c395858fd2)) (q (ReplayFast.packedGroup 6 0x37de52489e52266272c82280ab0662343646d88550ff212fc205859b034e3c92676c5f71d022b3c08b86330c2a35cc18a8ced0ba2277c90289bb09f6236c055839510aa1fe41728ddf097d33b632a8e8120ae35dc1ca891311b623546878d0d130624144a389df1376215459f84fb015612fc4c2871908b20f2c5de4ce5901618cc00190570c56185451e8a3913ba19549fb4c5580f6273a405c0b7000605bc5038a530c66415c30a8e8113aa2a2c52184fb0dea0e5437dd4d711b516564ef93f11491074e4fb8e5929f227d205bc62b000618cc0b7861508de02dc0e98257a84a2a2a0e9c51520ae074c12b921c8a2b57c44f844b7812a401a12bc655078e4fdc4ec41d392f624e44db8a77140e294c4f78a1d148613ec2e882bf28660f1448983c31ece029432b8e30816f18ac319816f000631542378615016e095c2ca85f720ae1b6c18a807903a6092c1be91c888df24b44b789ab15062a1403d8a01139e285c83b846e84af1854315863302de000c56780b70bee37dc2cd81a10286315412b892d12de26ac542807b1402273c50b846f88de28f212bc62b0c6605bc0018acf0c2a02dc2fb8df70b3606840a18c5520ae1b6c18a81d306fa578c68c41d38dee23544708b3f0ee2573ca074143877255dc8e040b7a6823ca488891f51c8a415c8c786f71016448446a86552721000e0b786330c56185486694d5016e074c66b85f70db60c546768355231601ec4be91f50df6236c47088050ee212dc00185d113b6276467285a5225d000e05b81d30bee18ac0b786db06aa43343198ced231647d430a94d50df60c5446d88050b224f6466b897d16ca069c46a87f3101a237465194ed014a02841d88515159e050c12b8002896f284c4f2893f144d095e3298005810201f4ae2400399ae47d45b281a70c2a53b4050801900f6045c68693271dde1a8c25484a70a8e095c3be87650f061ec43f3814304ee39cc92d8fe102a2043c55384e50006001449e4143841a508425b873307ce3d040b08142896f182425b41d38bee074a8a1c9f9138e02aca1d41d3816e43340b781d3228542e60418d2113ed074e31b8acf0c5616540e990b90d02108ca298afca1734bc4008914922993b5e52089f51466282c15f95fa854309241504cada84204569d48010816f43340b78acf0c6a18cc31580791d0217dc05b83dd2af102de05b803f29aa145430a83b1022a01fc7ad938b089642e421e8653081632b48f0897d23ea1bec46d88e110aa1dc476b9429097e037c4de89cf27ee26ea8f0ca5f02fe274a656d43529aa47845418a0514ea27b451782b10ba20dfc65651e1a86a47d437d88dd11c2328c3b88ed72852478426689cf27f226ea8c3c8db02aa30b28a6c11124351bee4be91f50df5380e6f683e51c05433639e8de691c70eec7454591948225f4a4642479506296c51589cf23aa3a2c526416f91c618d49cb935f02de3e241238079092707249da8971229a0832123c6830d02182400883e106e505be9af939711c6124c2c886d30c6a062c22590cd00f21cb4395861302de091a866c6830c12083403c8e0f839206926d2c73d0e5e1cb4341958a8927238c9ad86db062a4e5c707935f11c618d4319862b092636941dc803f0c2a545421e840b29aa43348e784bf01420bc41be91872aaa236c47088050ee24f6426689c1137e273c80c89baa39f29045198a1f13863a2c51a50cda9aa214442a8ab911b6473c9eb897d0de93696315863511c64d7c24993971c1e00fc86686d51b4a1c8c29e95c4a19b4e5c707935f11c61ccc34186092a2a083425bc1a500f1124e25b849322d24332707c3511c1d238e471935f868a164417c48e391c618d495bcf8923de01e2902c9ed13ba41144ef51fb8ba233028f7c24b0392472668c914d2985238e319862b0c2a17dc9cb88e30db5383e2c886da91c7415c18a83451c8a3ca4888880b2266383c27d8a4d13be17444714e0fa47a383a471ca4d13be288432a88e2a267448451c480b8dea202c46d88e1100a1dc498f8655144e284c80c89e4a22329d49eb8c4d23f543a663291eea13319f421c505fa01a01e27c7c47f0b6d3d2e9ce8d7d145d383e50f8a3d148646ec5058a39273a0b1c9f74c7183864722586c6531d5524de49b94de958f43a4888466595061b8c526453789ea31c203dc6c3158e01ec5268e0f077214dc27a95e714b514de4f495f914e23d2c53385cd158e14dc50b8e0f07860f141dc807b149a1b8c58681e518f228041a88a3d0cca3dac1be93bd05d5199638989ab12de236c6218fe917ba122c3324c79863e31e27a5c537142e383c1e183c5158e01ec52686e313d20c7c586835f2bf229c44d5896f125a15d42fb8fd726b6280452d8395057e13d49f08bfb16ca236c46a81b103521fe43f98a3d1c5e02943d98571270a1d6c3d7878b1cc711047d14e0f958e01ec52686e313d257e45388537142e07943768e0f14020e5467b880311ae2f0457681b514ce17dc9ad920517f5383e563807b149a1b8c29b8a17161a27a4afc8a71135625bc49683511fae4ffc36d8a6714b6171c27a8e631f123e44ac88e0e9cc7017c2278cf106fa0bac707d013213133c62b581e5063e1be446d88e1110a310c3b8898d0ee62f741fc83f7091605f4731407b93d257e45388537142e079418f8ac7135625bc4968a85243e) (ReplayFast.packedGroup 6 0x34dc7a09131154d2b5639e8ad48e5348e455645598c023362137c35904de43c21acc97d145d09be1ac8dad14621ce484e914d004e28ac50489f30ab228b438493372bba1444513865304de28947d98af3138235e44ed45599b5a28c439c83590ab208b42888729144a2c8caee886384ce1a0422586108e53287c6d68a310e724274515802713e6453450483170d921b1c488898f12a62fa454c88c51196233c5df8bc115ba1dc471791812bba0df4329867b0d061a0435c87e5144e218c0d780a50b5e4b849bd81451fce1e1c20e87548ab336b4518855906b30d648a6928a86b31b245048729145a0c8c3198a250c5a28ac54c88c31572185494587391a8a0ee417d81db0c76016c3638ae7004e459c0d3842d06b135166d68d4514611ca647e863b045a1d0c8c081390e523694945cdad14611ca61f495dd0e52158a5f4c5c70baa172c5158a270e8a18b45f44d2d8caa34b2939c48d04fe1e1a92cca290ca62884512873d0e6a288c5178c7b12fa236cae9888513e62e341a281a7182e52a417750ab99461dc46608f19215548165cc803f0bd6548207dca2b13e6150426689c10d862e141a89017285635cc2e38a27144a28842b584f1240a1cd4517897d1f8a104420780faa4af484451740fb9442289480b85c713b62e1451585411222263c4a992050e6a28bc76d897d18f624ec46d88dd11aa221465187f3171a263499384e90356195c32c84471086013c00680fb0ecd48165188bb9269147268e491ff9b86288a8e4c52119be28c20e6c1cd0459470629a80cd175d46f60929584959349ec7fe8ac8a353186c1c881b71e222ada8cac65d24e545de1978a9916d22aba8b8cc7b145524ce4998312a2bb0b1405282e0a29b1ce47018ded2287562c39751319ca216242c381af2ad944be50885d5142d444639a872ca1ef0c7ca4b50f3a4f24e02560c019158143a619b9258842701341094cb98dda32e26becacd23fd344e3708d12843f35f410f4b2d862e2cb286ac7132785433637690e8a1730bcca785083a262289a5d5c2bf175540de376915c9fc31c4c92b4f45862e57627a0c56b251522362b5888c8ab70cac2ad4281862e0a0279fc2f329ed3c96a928f3e9daf05a4a284ecfa5563d1249bc67b126d38c634194489bef1ba481b4d0d865a3c92676c6e529e52a3e87b8a8e8d6f0a4c35b4c778b924d4a634d52518d125a62e490f2904f19ec3054593938627147b589d28acb1594187807928c244241868b732271159603c80d10aca0f7442381a32106348a2b2c59300f2033c6558d73227e034406784c30aca1ccc8de86812351159603c83b907c644e486a8827138626f44e589c50dd60dfc19791b510a625a42b289cf13a6173c5b549698e72543c7c24827a36a133c8208853147a28e4548832f05822a741bf87e5119e037c413459380f2033c6558d73098a130c0688a4f13a228fc5018969015628b437582c1236a0cb41bf82df0fea203463b83b9061244e41b184ad047606940e1803f0876164c21a4c778e66343453d496985e60f744b4908098d753a41f6829f2b8930f696c8a728463070c2fd82308a7b132429e853b2b892b3e19080ab1d9d124e54e86d10ba627a206dc1430c6e2b3c31a86330c5618545418a8714ea173c5208c6b0da2132c26788cb1186233c52f89d319462cfc55c877101b627b4a2082b123f6194c99f84a50d5e0ee48858c770926491a06dc185259e00f45028c3d1436036c5508d0d0a6633b2686c6830d02004a676c7330772301c05d8bb12b892a8682b8a8b267e095c38c40db830a00f461e92cf019a03bc09e86891fd6036a357d33f0ca6347c39685330ea1124e3298633159e050c5438c6b14a218ac5418a750b9e2a8403c89710d5e124a550ca75154238a263bc62b0c662a1c5678c6b07fa05cc66a87510a6615848638a2f255a2814752919498d70ce419d8323065e27b44e98a1b140a02cc8c94c09a76a01e2357c37d11862ae43198a510c6e18d455083dd143601e40e1905304961a2435782f114092a864618ab911962b7451786eb06fe28140e790b11436368460c85ad0b520bda3a0c03d1541085e5298a1d148613ec15f831718d505be58187188287000c2fc86331852050c9198d3302dd074e761821682df18cc0a194d5000617e4614816f0c5618549b681d322861d049b69143042257d475c90b911ba23846518771099a250c4e289bf0dc6571c15f8ecf1ece02943a98c09055e153c9c341d3800617e461486150c6605bc0a1936d29aa084451c89f51466255c50589c31dae28d469086e3057e05fc76788d511c2028c3b88c090ea61e5a0a1c0030bf230a4108816f159e18cc31586150aea4d6c82b86db1a660c54a598079031a070c67681d318ee092c0a195692b9d31de82b81d319ae39148fa955518ee236c46a88e10ff2201459f87711b764fec1fc83f703761f147364ced940a29d450d933f13a6095c15f94090e32076c58181a506fe092c51741d38a2a074a672c9f7018a2882198c7171d4e45da001c80b0c66000c82b816f159e18ac30a8331150629d44f6933f22e21744a2088a9167e1c641dc957900f10cc6405816f0c5618541988a0113ee27f472c89d713ea411446e8ca327f10cc640580b7000618cc31586151d0217dc6728df719da27a44e78a4d01560cc427d8d0d2089)))) (q (q (ReplayFast.packedGroup 6 0x495c7ea877d0f761dec3e588e9174e45fc2e38805233a29642d08615096a1afc1518bb307fa368c1fb92e5295e28a41be8fdf0592076c0f790890422004415a828c9e6b472450a887124ae23a45d3917f0b8e467452c8ccf0c2a414423d8d59896a109c6ac92f10a6a19cc79a8010a5e312d47298baf0ce6057ca60525985660ff2438d1c9243235d4329852d9ca6333a064c157019221c429648838fee220a92bc62114c948e67b58a3aa42314c429a8010a3ff308c03c51f78fb6157a8e4cccf22cf179c6105099820203ea54fca9f00f14146532862327b53ede5328623134e2b245374fb393ce0c548a383391d9629ea398d58b0e613be60b281129913282c8228a0c8fb31f6432f8c889a9b35341854da5863a0afc1ea4b47878e22d256ac52b07961c6a400c3951ed505be07d8323145903ee6d28a2f02de0d6456a8b471db61bd446d87f901f620045048ebd138217ac50f8bb705f227cc8b38d0c9b4b03ec6d28ed18e8630ea6d2ca23143e03ec4008a091d7a414256ac8011412287c74089c11b4a2b543a1936e9b4b03ec7688a311b4a1cf461d4da5900228247408da513813b463898a2f1002282474089c101f617ac50f816f05f227cc8fc80ab11b621543fc8e47897e377c6864d378e86376268ec5eb1d7a109c715803f2131200607d85eb10012b3e30a853690032004179816f01f634745178d371462391456784271d56170432993e70c2a55d2567c9c1168e287c0b780fb1db62b3c90289f29a6f20044e08a1f26b64dba68ec6db10020bcc5a380fb1f36109c73a803f044e2c72400c801062e347451782bf05e603ec36a8735146239146d6952e9a3b2d1c51586ed06b234dc51295d313b60d4c68e80fa9a6f05bc5a382d301f624444c789531ffe276caed8f9d14612d1e0b780fb1222263c4a985e51ebe28bc5a38bc916fa27cc5b08da5146227047238fff2bb6276a5a3cf5f145e03ec5a3900f13e52d1e07d8d371382391c5128f5f06b228bc0b78c79168d391e07d85e51d7e28226d2ca23099a287a6a2c65327cd2ece1e2817707f905be0b78a1e968f52d44ed4ad5987603ea0b7c16f09e228820b7c0fb144617ac7cd8a2f09f6288207dcad5143e28842fb80fb09f613c45178a230e864ce451440fb943e03ec4e0936f01f627045d98ad50bee289c137935b146219540b782f914123914a71832111d220146218b4f168e276a5a7c5d115e72b5c365877282df2b542fb935b1462289c5d9865504de03ec4e08a1f1222263c4f980ab065a35cc7cd816f145e0d248fa8bfb13b631cc7fc93bf11b623842e882b112260f243658c430ee23c647ab861d1dea16ba07dcbb30d86276c56a8e81141217dc51380fb26b628c458d8801a02e27ca07dc0fb17661b0c4ed82b115aa3a04504831f0bee28845138a230a42152480b8a3113e62d3c51791f723ea560a07dcad51d0228245d986950d86276c18f85f7143e2004511901701f6335c5798a2f06b247d45b281a71452000c2cc480195aa3a045048bb30d86276c18f8a2703ca17442fb826f26b628c432a8bd71002500a5d9cad50bee288450f8a2b1ebe472451784fb17663a0466f8a31202e087a5d9ca1f176627020b7cad516fa28ac4e0826f144e27cc7db87430e7a05bc8fa8a2e96fb17c458a4b1b8caa17445be416f941228c4722865502dd17fe1a485fe960b0d146364ad59636282458289c115aa287c51384cd144635149a58dc324ad351658289c1143e27cc05584cd1636282456a8a311b5a289c5108a251222263c4a98bb713b61734a66888f1156239c0f189851a6e28ac19886550562340c29586a90c322ad269bca1f176713348ff4b1b960a270456a8a311b5a289c50f8a250ad60bcc9b78b1b13e6335c3cb87f5063652748b3860323ea3e6c5174b1b9732370c4ed921314552c1656a8a311b5a28845138a250ad62c1458d8a230a421b0c9f989db13e6484c80b85fd14552c6e513856b1222263c4a98d3713b6484c5158f5f0e8e28bc5c2935513e52c1656a8a2714120d2c5828a2f1d964842582cf5f2ade288c5dc8af313e52b565108a1f1a8a28bc27d8359144e28942b5898f12a62b545828a231c8e1b6439d8a2b1db64c0c2e48fc511b62374470840f1886328c3b88b9913b64c9c92c82b10cb2195c504831f03ca301458d8bdc95ab35145128da514461cf436a8bb315aa27cc1a2842c9b4b351450f8a251b4a391e4f98cdf15a936961a890509a8b28946d289f3144e35145118f5f15e656ea6d2ca1f144e28946a28a230e6a2e148284d458e6a15ac1378a29229a1b548c08a090c060df44ed93e913e652dc7954d37944e34dc51787431af134de37693fd145e0d4c5828fff242116ae36585ab05fd2fa62fd820e96fb0cac15f83c703ca2b5c62788070d8e2df2579ca2b0a820b4c5138a21169e28c46d68be911d22bcc3618a2513b63a041958a0919ae57925a7c2d30e6a371cadc8a090c2a569c5128d7913b617442b58b4f1c852fa66d6852106612bce50f80d5144e28ac2e4856b0aea24444c78953110a05543fc8c770d86276c77c832b134a45742c58e47015a55c256aca27145615d451783591db648441ca8aaf2ba64ca446d88dd11c2276c44287f91886328c3b88ad514461b0c63b839505a61724488898f12a627041968d6d1da22edc5048cd7078a) (q (ReplayFast.packedGroup 6 0x4d4e1bf89fea69317ac5374eb98bd629fc48d86530e6a42ac07d92f31d7201ec6bc920b970a27fc1bf920a9d7317ac6698a7f1236194c39a90ab01f64bcc21681870c061b641aa94671d714cd652c89e7139a4cd450a4eb99ae228eca62837d1d72482c4f485bb142d4bce53f891b0ca6331c39a92f328414cfe39a8bc6a66f0dfc5e250a1a14229da48dca790bee451c2f58a7d19a645ec30185c714fe299453789e7085a292c52c8c7b11b6238444287710b1231840d389ff267e0d141778c1706fa180c4f385eb0562246c99b89cca67f17ac537860313ce17dc5328a4b18f6236c46e8ca3188605542168d8919a6061c2e38fc5081628540f285b508360c7c8fd82b104461294acf533796ce33ca551caa319894c9e99f8a748a73259c4d189251426487429c52f1819e37bc7cc824b249a2dcc87284990c254b963a18832a5bb29c45db89e5056255bc7cd8743269617dc4fe943514c606d4537918110660df407d91ed286d4a06334860ca4b3103c2c55257810207cc8a54ca9873632a47884b1f8bde2c7a73dc0b1000e39ea924c6e70cb614a46575229a83e098c35f51c98bbe56528dec61b156d01d6030864700e9438e10090e2a1571cac39683df2841410641989fe822b562c08a4b098e7256a20d9c1b31612280a0d9c355129206ca5eac6e7103906ce4eb89f113fa0d544de93c51ae627ec2e681e51212252c36d86d90bfa28041589213140e10b439a89f713f2281463d8bd50c2e237447081b304f642aa685d33317d92c2682089bc903b27f44eb87131402174440e4ab5899a31520d4c695072a1bb460f8a3b1496279c4d3896b29fa3dac195855b0562174446e88d511c2328c59f87711612052c0d490a114fe4fe4354919518e6261430e8521156906a63768c1f0d2a28eca7e89e70ab60cac1ca8a4b1ed623843b88b09029617445b58a7b11b61fe4ae98a6511aa25ac4d38929085a4f4452c817d1d02285415f9433190226c43cb80a5035215c41ca93850eae3ecc68551a18a8a574c4f2519d951629b454295d313dd465e6498a7ea27353d45254c93942a48648bd925511d220146218a6f1926279a844d5d500f1414603c824b2bae25c25f3cbe700f140ce0988ef8903b27f44f893c510393f3e58d8a6e9f6f05cc2b34fb38cb24de27baca49111a293239ec29f234110b67ba873d0a661b64216807f095a2ec414880e92a2110b6299935b0e7a01e43979149227210b27bac73d2bb934fe30b8c6499a333444f44d398e5a1cac1ef958a999f1cac979958a97ef0cdc6f84bf189f62de23f5c9c5015628ca2ddc1e52ad51316667828d14f613144e687eb051a29ec2dd8a7f098a273453289a712d624a466783c717e227fc29c8d3e97e30a3453d84c5139a333c2fe90168fd717f475f8a148b770a342dd44c594760a3453d8ccf099a370c52c428d851a29fc6678a3b0996296439f8533188a40d426280108ce30a8c36044c5851a29fc667873f096a133c2b3818313990a36338828d19a61b8426288c51196230c46b8add167e1fac2e387d914962b547ba8bf08fd7333c5fb8a59096a1314467877111862cfc4658add118a1b84338828d19a6185437687eb1f663ce469c87d917e20f2c3588d7507fa194c4bc4d39898a231446b86e100aa28ea3f5c7eb06763f3c4e64bf78ce21b8426288c3167e49d446288d724ae3f4445a928120a122d61e58d388fd719c4a3a82110ce21b8426288c3167e49d4467877111962b741468cd324ae333c34a92790fb21fac1e588b520a227340248041073205ecac347eb8ce21b8426288c3167e49d446787711252495c6678695251a30fc7ea877d20a21fac3589258916b2fdc10888b513fe3edc90c48b5898a230c59f88cb15ba1b841468cd30ce21f6493c9275119e1dc446288d7174e24a492b8ccf0d2a0e545fd937f116a0f2c8288787009246f25fbc4c5174e1bb41a3834d24324922262c28d199e1bb45fb860109892fde7d99464898b28ec26789cd0ce20a3466989291f9e1b442e58963133e13141a3834d142a4d544ff44c5999e28ec2658a59096a133c4e6803d087a359c20c805f0d9e004c26280b901e5004e211803d297e03d403c818303822fdc0094fcf862a0c8c1978a1513fe3ede01e94bd00f10a262da82890b5d3cd61e593e29b1f3f3c37c4d598e7648a481a8cac9a7f4f544f345bb8b7629ea5f8c28d19a619c493c89291f6d2ece25a903290e3140469f4671851a29ba2ddccdf199d14b615f8b7520350a368e48a15199e14b43388a7f0ca60a3453d8187078e1c642dd89ff072a3f3458189e7296a27322ddcccf051a403c53d42a7a32e2352146d1c9142a333c8ce8a59051a29fc33882b514520eec667919d14b20a3453f8671056a28a48e48a15058e0c8c1538823100a2e9c8bf85c717e10a9e6678a5914960ad419182a70b8e1b4446288d729ea363a15ac73f19b6562c39542a7999e1cfc30a86bd0d760a8c2578da32aca28a2146d19d14b2472450a8323199e18543709219051a30fc8bf85c70fee3562146d1c92432285443888e911de2e9c3b8917f0b8e0a3496e806b233a296466784b51252472450a8323251a495c7ea877d0f7618544e6818107fa43bc15182a713fe1afc4f3834d1ace16ec683428d999e3cd40a286731252472490c8a15064621c44778771251a) (ReplayFast.packedGroup 6 0x324c53c4d898602036425f4c898bee546215bc5f7042e50442fb821705f236246768d71007e008c70c8f4b1c8a388c0e485990c2a109c2e08dcb056e13240ed8653017642e450b8a1b13b23eec86d8c889c4717dc17c8e611b1138662fb8ced007e12c417c92b6896312c420b843c9b13000c2fb8d1d9d4a1662676c2170bee3abc676942b000616642cb8417276237c48e680f7010211a2676cced042e3abc2fb8de70e9a38ac21391c10cfa43aa676c2171d5e2e6e2fb898d80060eb61d68598842f17dc01182171016061c4c68e81173620744f38b9b00f63a047e78a14973735cc2fb8d88931b17dc71193d110174df431983ad91ee263211ed20b01f61ba498d94e2842f17dcacb958d075a3a9460b86d7004601c490580fb0dd23f5c01f95a118964c84a714071a6fa18cc8e6859708d2105c04080f71be1008e0118a61042e290c0388fd71c3101c610b85f714fe08f440585990b2e105c01180712b0108f610b85f71016166411e88f714fe17dc4c6c597082e37c211ec217047a17dc4058597082e2634740942b27623ca2405c023042e08f453f880b0c66548a11ec217047a281c2fb9017131b008c8cc423d9ebe2a2c10b8023072a366c82b8bfb11b6535c4ea93ad057e465a10bc23d004629845218a6d14ee27bc10b8a07131a2a2c7af8a8514fe0cac8b58e19173631e61a592f0973727bc1588a6d0b9a281c0da89b7127225ec50e922303ca08743eb84bd299926365309263148629dc2e689b7127225ec37690570df503f607e8c7a8df706d4195839517f61ca45b288db0c460b1416187f91d8e3c5a11ec9ef14da085c503802314c208f47af8a8b1486366c82b8c79143a3af470c423d94fe2a1410b8a0713de0cac2f58a6d036a008c2138d1d179e170482e867d2332076c6809561019a1f5c2648bc1281a05a44a2921b01f5085e7d5802314da29dc2b58217143a27bc0f2831f23320d4463686d701f636e4ab54217868a008c63686d714fe2ee403c900916323c2c0688c6a81fb50c446d402380461d0c82b80230e8e2a1410b8a6d0e862a2c30b8b9b14ee27bc2e68541127203f456c8bbf11ba22aca0e949881fb2e6c53b821700461d1c3a186fb140e25ec49c89b713de15045368a8b150a29fc07e86170b9a15ac5c6898d0b0e069c11e86f706fa0bac1b3c35102cd08f64f78a8505622a2c30b8a7f14ee17344db893912f623744708ca30ee233b4355941d0ca6196422c84ab1092212c3c3877d02ea0e641fd83b9035725c403c40fd8562185c2e6856b01f63d2c1c28c6521ae4ca446d88dd11aa195c4428ca3101a2e344c685870d5606ac22c84ab1092212c3ef87870efa08f41df80fd06cd008e36a85fd042e41ac5038a7f29722e6c4f78a77178e28745368a85170a2754521831f05622a2c30b85cd0ad626dc4bd905714a613ecaae8fc51ece236c4708411081e0b2c44287711e32008a835cb9b14ee085c36a85fd0df629fc97295b28df727bc1958a8514da2a2c8ce8617072a1b2446842178bee1b542fb8b9b0e862a2c53f880b0b32290c0d3905714a613ec37d82171d4a281a37dc5f705f23a0450389d5072a1bec5fd4b9b97362c5c2f58f9b20d6415c8ce506b940e3eaea159204973727bc58b8a85056229fc2f58f9b1516384c18a8b9b140e0be450e92dd0c2a18d483580fb1f1247bc9a48609283e3eaa96ec5eb0b320724730c4272a2d2e6e2f58f9b15160e545cd8e8113aa535c52188db1ed6294a5cdc5eb1f362a2c1ca8e13062a27bc58b8a85056228745cd82bf01f639148358e6117892e6e58b8a7f0bd63e6c54589ef143a0c645cd9057042e069c2cc957b00f12e6e5428a8b13de29b48ce81b50c2e175c3638b9b190137c630686110936112a668cdc30daa17dc2f580fb085a36e4668831525e637c496e4cd194ce33445004df18caa4d4c1e08c95018a23bc4eb87711be14d4e1be918126a54bce6dc92f32b694d7e6cb8690a6ab17040d1905ca6930dcca7d94c3053616fa99ac373262b0f6c1ec8010a5e7031440e521980c211e49e9519796fa17dc5b09197202e281a8cbc5f716c229847af8317072a29fc6ea81a72a3e415c5b24eaf94763abc5288a7f00f6246c74081871ffe465ca159218a32f061c8cb5219942a48644ff941513cd3abe53f891b1d0229f427d92191ff20e547eb89fe9b13109ca8c940501d612745b94ced984e2a122e1c5c321b1246e676891b0db533b66768a792416246c0c38a7f085a3abc75e835306a2279c4ff900514fa36249a493150ab53abe53c920b14fe10b452c8ced0ca6061c4e6935513fe4cd453e91112b7a4bcc1dc8eaf01f54cd64e68a591b124cd29aad20b14fe33b47a791c924094bce9058a7f085a29645258ced14f2194c41088d725e629f463d8eab14c94bce9058a7f12364012676d20b14f24284676891b200a29f2676ca6f030e482c53c90a1085a29646c48ced13fe4cd44e686c3035133b648d8ced202e2732676d20b14f2428421692f314b1327680c8c9d19d94d263298adb1236438e03c85bd21c616fa99ac9ff17f60cb446f88e110f61dc4329839502fe43bc1ff83b90d361ccc28e8550a39310b48e452f3899a28ea905d17b1d73194c715491b923617ac8bd491b8bd64bcc48d865314fe44441dc8735085a42ac07d8eb92b7e4d2453c920b2669))) (q (q (ReplayFast.packedGroup 6 0x67637c86f5073218843c1415182861662011ce850045047e26e819d023e2a241418bc107160b0483582df04aa27bc70d8959003605443c488d70dca26545f986f885070b8c108828285c7067408f84dd15122f0446b86e507160b4c37c91e90711047e46b89950dca0e2c37c846304aa097c00d81510f12203c16083c1165e047c3c1889d116e097c31242838dca0b043c482550036235c1c586f9132a118c6a5425597820b041c582e311ae1b9437c84bb1782300426e8a3e82a3235c3c484dd050624c40ce8695147e3d543ef87ab0dca014c5448b27071626544078bc105820e1c2c982e3014a054445b825506c90a0e59388d7033a1a544ca86170dca367c1c586f9101e0cd41e78a43070e164c08f91bf050606446e087e28b27006c46b89950dca0e2c58786f8879f0cd400d88d7132a185c372838b0df2118c6cf8789101e2f0416080531eaa1e0c3d587df0f920a0c0a882df066606ec003819123c5054646b86e500a6265440782c1014a22dc08781510b250cd646b86e50716067437c899508c6367c3c4880f17820b0466582e3066a006409487650f061ec43cf87e71cf6029445b859314a609561e783d104aa52022c9d25b165e164c12a4b2791ae1b941c584dd033a1a5437c899508c6367c3c4880f17820b047b585012a7a290c48a87650f061e7c3f38387164e332c17183351cf52c9e46b86e507161be42808995161f118c3c482c11a95067626e8789101e2f0446b86e507160b041af8c47132a1be42318d77065e2c9c58782df0712097c3b287830f621e7c3e487e71d8e0a0c04b8ff7021e3dac0ce8957116e03542bd89651cd22cc42b88c9918793fde03583bf1ce6496a763ca4d1ed628f2141c6e507160b041b291bf050639ca6bbc4dd11ae1b941c5953d0df1352e65988b6999f28f430b8a3699533dac4ab4c4789ba32a453d8ca911ae265430a8c470e7e19ac6678d769953235c372838b0df2265423186950f122f04160832f116e2c9c1c48ca91a962d4a758ca371d1f13ec5234aa992e624c45544d7789ba203c50c83bb1d1e496a623c38b11ae311a659c25f21be15ea26ec16311ae0e2c26e8a531ed6290a26ec8d70dda10b426e449d893a5032623c6e51d361be22c9c06b021d1376a6a8c8482c7203c46b86e5058235dc1e0861524b608ec26e8c470aea13140b19281147215ac45b41639782235c1c582c102c625747b58bc111ae0e2c3768ee3148a4ff42c94c4789ba1a5446b8f6f101e0f04597811f1aee118c1608c470f122f046598b2716a532ce26e831506563ac465989e29d63137418a8ff69b23364475844dd91ae3dbc40783c1165e047c6bb846324b60b04623878917821b941c58ec70032025c3c1877f0ef61f243f3879d0f56465c55784dd19960cb40588bf1021e01ac12a88b689bb064426e81baa32f28f44ae8c5489bb3dbc08f83c105a60d7c10891f11ba639cc40f806b0cba2cfc08784dd170d3b1e16f82e306560cb400d819118aa1e0c5578ec68f131e244c9516b9baa4f6a890c62b27b51e2646b8c8509f6265a2bdc57b0f1143ae2808b6aa1b71dd43bb87ab0efa115c23090d59f4612fa85cc38516d541ae01189ef06662a227e7c33b13a93f1e61c80789f57100c2234f4b96721aaa20ac4030829122620f848509121392794c56f1df70b343cb4ec78f9206ea757c5fb2671398697187089c3306d42ed833319da46f412c8f5d275533b63bf877925212d9e0679102888315b40858dc51ca211045534451991211443a68c3b170a4e8496487a1899a4f92228cc891f56150482b8c8900464e842288b670f421c5c47488e711d6310c46b8813194633b449a8977136627b45358a5114ea54d4a2b82b1184e344c35486190c3611fc255884910961e1c3be84fd01fe13a2676c0551f2638644cf8a4714c6278c49091d109f617447ab86a91df613923d0d3a1264e195489089e5149224944d1896714c6185c3d08e1896cf4e84011807b149a2a0c27d901f01f62d9c329920b02ce0df41d190d5068a247c809890296cf2a0c011901f01f601ec639837d02ce29e2228cc892742008c82b845112de24b44d589e914ce31545268a8314e21734942856b066e14ac29484fb1546344c3c3877b19da487c38a8b669a27078c33083c91f8d2a8e3108aa324dd33b60bd83991b1d114628e8c892742008c2a090571cc2344c89089e5149224944d1896714c6175c29585290c2e386446d88dd11aa215465187f3184e330432e8787154e2124255841108a233b485e4d1399124e8401190570caa151452389e309f617445b391c5078e0c7c0f28719280623a43658c4324d92d9e8fe80fb068a01e45b390091e160ee468993e706fa059c8a34e619912008c53a9215068a01e473080fb16ce00fc48f900920263c2c9268a7d095a108c0b384352ace11dc7c44e61868a29ac1af936114fa106c26480cf01a2388e8048c6b1e1538662a28617224233126e5ccc50f431e8446a87f309d2185c66288d5167e236c42a87170e364e5432d8151154e20a46768453081e111a676d42d097e025c7284c93a592556464985211d8615145244c93949a148452d4c898bee33b415b8d7306aa32246108b9a9913085c15b8ced007e32244ff8a7d192629e20d4c1a91491324e0d48a6e856f008c15b81870bee0be4676803f1912) (ReplayFast.packedGroup 6 0x3d7c4d586550ba23bbc4548b3f115a310c0aa82110aea15ac5ed877303b6262c2458987065637ca245c6d71e16263c1dc86e90e310cfe07289b300d2019c03280450082010c19f89871a6e4f6a19fc0e513661d0c10886d9085a26dc16984dd026f4b9466840e581ca26ac0328067008601a4020804503ae26e409b8155067e122c21687a8891704dc0aa833f01ca26ac0328067008601a4020804503ae26e424587a9936e15146b9899e8917266c4cb84f50dc604dc0aa833f01ca26ac0328067008601a4020804503ae26e42e8808b1ae64f0430b848b20c50cfe19f898700ca019c0218069008201140eb89b901ca26ac2e88089010a0c541a282230d4f07944c5448b932e266c19f898701ca26ac0328067008601a4020804503ae26e42e88653091621d443c88d7194631ec4cf813702aa03944d5806500ce010c0348041008a075c4dc85d11ae617dc18a86a7034e3902245c99b132e13d404480870116154428e87330772122c35588ab1166235c3b88c7b07fa3ad44cf448b8c2e267c7eb8e7d12fd04de19f898701ca26ac0328067008601a4020804503ae26e42e88089010e022c4118877115a1aa43298655136e265c216899b09ea154428e8733077242941fe897f063e04dc4c5433f81ca26ac245899f0bee0194033804300d2010402281d71372174419f81a70d4e22cc3b88d73062a1e261ca937e8d4f26ac044808b190e1aaa19fc0e51356122c4cf85f705a60194033804300d2010402281d713721744108808901160cfc0aa88ad0d561aa430a83ad12350cfe19f8e4089170194033804300d2010402281d713721744044808b036a185c5c68f1b0d55086e0328067008601a4020804503ae26e4044808506325212072c0e5062a3b2a072c6a7130e075c10880e526fe4a341be83850772263c10d898b078e35644db421b982e3c2c0cf820901020a5499a40e58d4e261c0328067008601a4020804503ae26e404480851046055407285c70b9a267c24582f9034e262c0f2821a89170194033804300d20104022916a81cb05543d4898700ca019c0218069008201140eb89b9011202140438e410446069c0ed81e513160d1458c82ef01760284072848a8d4f0194033804300d2010402281d713720844169832b072a4dfc41181550d4e4f042e68df28d4f269c1ca832b26fe208446b88230ff21bb46ea81a705ba1b245fd8dc329a9075e034806700ca0114020804303ae4f6a26ec04300d20114033804100ca4f6a1f5d1c10ce63aaa1c3c37d26fd0ade05995972991075e1c381d7135e0ce415b899f07d6389c4d543eb8112022c2ed889d12ca069c465859919462b2a15bc1d7135e1e244d98089011626a42ec88cb19460adc70489aa856f02240eb89af067202142ec83870fe226a20ebc78903ae26cc044806900ce019402280410116010c15b899b201e26ac26e83eb2782185c35588ab11ae31ec4cb43eb856e1e244d981d70422403c1f544dd8f1226cc0eb900f135608442eb899f07d750ac01f8c4a856f075c1c38211085a2c5c4d5833f07d6175c15b899e87d7075c58b89ab085a26dc1c38789136621fc9bf928d06fa0e141dc83c7131e262c47a8ebf269e0dd20ebc78913660224034806700ca0114020808b00860fac4d581d72782185c2eb86ab0f1226cc4c383eb1356010c022806500ce01a402081d72782175c30b84dc83af26541f589ab03ae1e244d98987070e02240458b2f0b32194c33d861520ae1a9c94988aa8eb3022404283330eb12cbe0eb83870b32181c3094995870e26542df8b27834601e24cac1d7070e357a1f5c1d707d638544cf43eb930e1e244d983871cbe076c1f5839516ee2094195937e8d4b0ccc76443eb836a0224042832b0435075e4c3821100d2019c03280450082010c47b83eb2782075c0ec819f04e21a9494089aa8d4b1e244d983870112022c30b85d70b7e194c35284dd9e3e22b21f5c21111ee069c3c489b3130e0e1c0448085010e0e541958b0f135626541ff89af104620840aa87f909ba086c640898f03b6262c2df83eb0b824cd467c8f30961f18ac9404995866622762ed889d12c92566368889d966639023c4c789133e0e1c3198597113a565c03883a501ba11d41168517027e3f1a44ec211070e1e24405899e8f130e1c4ca89af067e26544d7889d1356175c5878d37133621fc9bf837d0f12265a43fc38701120214411882502aa328c4ac47898dae263c0448087011621fc30a86ab115a22cc0aa87711c820ff40d383bb0f1121fe36b898f010e022c387870b09de1cd401185210782154443f928c961f0e1c44e89ab0bae15d41088089011637cc5bb8155104a22b49bf86ab1dde0df430a86530e1e16f4a36860a932b22744d585d7070e022404283391532232c6518b7712b33bbc3808222913b3d7c4d785d906720e1c04480850da21fc64658b770446076c72f4387870e0ce43f84387870e1fc62f589ae8f13305c4c5462584ce08b21e7c74323010e1e1e788cb16ee0e1a2c9c0d121c1122e173897e879f010c022806500ce01a402085e11d924f021c4ca99173a4dfa1c3c5c71c82069c04480850446076c2f082111be635ac36789930aba132c4cd91c123d601e219ac9d500464b9c54442e3823e0ccc3f842839dba077c5ee848b083d09561a692b2833b067428084ff0f05)) (q (ReplayFast.packedGroup 6 0x4f0404485cb1346109c2e38085153e260a044c043008a0194033806900824f6c07282b503b6022417192d70da2233c3b888c31572262c673937f0712263c1be83b906e5022604489ab01ca1b4446787710cd21372044c0e500860114032806700d2010414793c10da2233c3b888cb1946022404584790d56194c30a89a70d4e268c26ec7a909ba26da3d4c2b5010a260c0fd80e50112021c3d483b907f91ea615a91090e651a9e021804500ca019c0348041051e4f0423c8653056a0b8c2d087f0851f0ad417180e500d2019c03280450082010c14789ab0d4e1ea44dc85cf134e2a744658ca31dde194c3f8d2d70c191ea6042898303ee0ad2353c2b5010a260c35389a303ef07dc03c46a78c2a0a3c4d580e50112022c2e78f4b15390a3e034806700ca0114020804322424a0c04289830bea0ad40ed82e31316039404480870f5226dc14783b907fa208c4028ce70d4d1ea604289830bea1ea4a52428f8e7e0a3c8a147a9856a076c171898b09ba0f1c92988228eb301e40cf85988d4f04544c7455f8e361c7c3648d4289bb0b8c4c580e50112021c1e383fc89171ce455f94ba856b02144c182b5163a268a23cc0e50baa2a6459c8eee87af02ec5d742b5a50602144c184790c020b8c4c584b5056a26cc3a283d7136e0f1c1c485cb133e4ce44d343d788f202144c18601096a0ad44d9874500d2019c03280450082010c1eb42b581ca02144c1848b1046208440f8805174e235c59f86d1056a26dc39f8cd9022a562c4c78cbf0abd0ad62e5899f05c6262c0428983078e35d44d385a70c5633dca5241158e7e0ad466d86770229122e171898b01ca022404383fd1b460ee41e3898f136e1cfc66d914288f3039404289830112022c4d585cf2506122c4d98a9d1196233c65187710d561e2430a861708f2261a245c5cf05c6262c072808901160e2454e83bb078e232c4c789b719461ce435486531a7111e65c0899e87af42749ed438985c6262c072917f173a4a32171c2e3010a260c1c3c34717cd0cfe0dc858a8383247c0e0807885c70e244bf421b86822f9a0ebc4ef08f2322c7fc40e5862a02144c1833b064625fc5f3898a810b03944d7833900ca019c0218069008201140eb89b901ca26bc2e982e3043626cc3688089010a232c5bb822303ca262c0ed88cf0ee2264c19f84cf12fd0cfe1738789130d0b8e171806500ce010c0348041008a075c4dc80e5135e174c10889ab0caa3bbc4568ba70925086e10d8987067e19144cd433f80ca019c0218069008201140eb89b901ca26bc2e98b5501ca26bc10d898700ca019c0218069008201140eb89b90ba60cfc5da8386867f0194033804300d2010402281d71372022404280e5135e174c11181e5131639040d3848a84370194033804300d2010402281d7137203944d785d304220b4c19f88cb16ee39046f9821b034e262c1eb874525050f5e07289af250603944d7838912fe0b8c38981d7019e18f425a85f3176237d49be93508713133c4c9433f81ca26bc0328067008601a4020804503ae39744dc42e381ca26bc19c806500ce010c0348041008a075c4dc85d30da20e2407289af067226dc17189ab067e26cc0328067008601a4020804503ae26e42e982111196233c5bb87711be618f41c38c1c871303944d782e313560cfc4d9864525050cfe07289af00ca019c0218069008201140eb89b90ba60cfc19c86d0867f03944d78339067e261c467877111962ddc17189ab136e0194033804300d2010402281d7137203944d785d301120214043822303b607944c583fd07720c2c1a1897f20fa13444cd433f919e1dc407289af06661e22171c9b700ca019c0218069008201140eb89b901ca26bc2e9808901160cfc4d98389130e0ccc3ac82e3153a076c0f2898f134e232c4c583dd19461aa435583130ca61854306860b218e092424c958887130b4c07289af067e26cc0328067008601a4020804503ae26e42e98089010a021c0458339153a256446588cf19462ddc3b88cc104464dfc1fe861703be07941c281bd07ae205c3e1433f936e0194033804300d2010402281d7137203944d785d30116137439c833f07564f0419c89a90712232c1be8ca319861c2a19fc9870dda0cfa26ec0e5135e1bb40328067008601a4020804503ae26e42e98089010a0ce419f87a90446137435347a981ca26bc19c869500ca019c0218069008201140eb89b904222ddc465849289bb261c07289af0672266c376806500ce010c0348041008a075c4dc85d30112021404582231c82077c0d384dd037a1f1c44d87a9070e2094651862919811ea64cd84dd133e0194033804300d201040228de527b5137607289af06720e241be848b85d60d0c947433f81ca26bc19c806500ce010c0348041008a075c4dc85d30112021c04590851196233c4ac8ca316ee1dc40da8cc104364dfc1fe837f0c520f5c40d889e81cb03944d9848b136e1cd44cb833f13360194033804300d2010402281d713723d7c4d585d10112021c04584dd0ca6246c663851d132613c445786151bc1137607289b3091626dc39a806500ce010c0348041008a075c4dc8f5f135617441088eef115a05546218de7278215ac3b9898b1b8e25fc5e395cd1be5122e07289b31ebe0844389848b1912267a245c06500ce010c0348041008a075c4dc80e51366) (ReplayFast.packedGroup 6 0x86e4b98877095e250c4b98303043625ec045853321fa04544a78953077619b2257c97309a2257c4b9821b12f60c0c83e89730116086c4bd8303067603544ad83b90f52253c1f283dd07c6254ca10801115d225dc745895f095e54423d4c9730f5213444af47a992e6022c10d897b06060cec299811512a619b63368977213a25aa336c02b005a0c0440288231006235c5bc838509de3ee41fc44398a764942181c21b12f625bc2e783030872250c23cc33b153910e610d897b12de173c1818439128e0ce42494303811600b4015802f1196230c56e8ab90b6a16dc4b586cb0ca63354396894f07720c0a21cc21b12f625bc2e7808b005a00bc01e847911962b745ee85b712d6258c3298e0b0bf61cac39695dd087238c4a104479a2fe0e1c4a7421b88f2253c10d896f0646205a10dc21b10ee11e44a7808b0b4200b401584b50cda171c2e985cb128e258c01e87a9078e0c0440288e912d618ac99c86bb253a25da3d4c94f062a0c745f4894a8cdb19b4465917e8cdb022c0168029005e2ddc56e8bdd0b6e25ac4b186530c561b0435d82a30bea251c193822288f321dc10d80cf01162ec423c866d0022060c29a874116b21ea44a3466d843619b423c80cf0fe21b444658add00f221e48ed896f271e25aa3f8c5c70b9e174c4b781f9128d19b6457896288f30c54067808b176211e40c1853501ea159c21784c888f3033c00884792a622a3a23cc07305ce11e210dc943099e255a045c08b12e6206c4bb821b0b9e25bc3a288768437022c4b9821b129e0c8c44e421b8cda086c4a3808b103625dc44d87390e8a25ec3d4c7a912dd086e47889630fe2252c40d8977011625cc0e791e7074a254c10d895f0e721d144bd896f0caa312443c421b8fe2252c10d8943011639aa44dc89b12e523c60458973115f00b40178cef11370c5419d833912862f9c4a3487790ee257a40dc08b12e600b4017881b113633ba40dc08b12e6206c44dc31506760ce41918943128e2f9c4a7481b92c6255c0458973005a00bc457894f1036226c4ad86d10dc613ec4658b6b15ba0e142db89530ca6431c56d896b0a76574240dc0410fe2252c4b188af129e255c04589730dda00b401488f112f61d24370881b12fe1b4446288cb1692235c5bb805512d618ac5cf895b128e13ec7b59045044221941be8b53034e0bc42308c4092ff1fc44a5808b12e6174c4a38959839e22ce1a08be7123d22be4ab808b12e61fc44a5889d0b8e174c4a384cf288e250a44ec08b12e600b401586d11196230c56e8ab920ea49e244dc08b12e6173c4b7873f10fd1fc604589730fe225ec44d85cf12de1cfc336c66d12bd226e3f8897b12b6022c4b9832f0da2231446b8957100225dc39c887f8996257a43cc02d005e173c90648778996255a3f8c713011625cc197866d12be206c4b787450fe225aa40dc08b12e6205e016802f0b9e195474c8a9c8fe3022c4b9832f12ee1d241ca87f1118a235c654895a8fe300bc016808b12e633bc4b1862b0da2171c2e98599128e1e260e180788cdb255c04584cb12e5022e01680290cda258c3c4897b0fe2022c4b785c917b622543ee8809223e2d5c4a38bb7129d022e3f887890cda258c7af874712be25dc4bd802d005200bc0458bdd112a1f74404911f16ae251c2ff894e811700ac2e385cd128e1b6c36183491286253c0bf83c701151fc63c4866d12c600b4017894b0fe225bc3a3895f12d6205c5ee85cd1732251a40bc97b15ba23ac40b895318ce256a40bcf5f12ee1b8403c93a30a42256a3f8c78912f619b44b1802d0a8a19545ed897715ba1b5c4758c9512a51e263368963005a00bc39a842d0e76256c4bb895f12de172463d88db18862f72353c90304964c22336c02d00521a9c4a38789129619b44bd8735085a1cec4ad897712be25bc37184f50ba20cac8c38bfa8cdb1e24353894b128e168419587a912de17c44b581431c0a375447b860d0c2219b423447a9805a00a401786550ba216dc5778c2c8f131a9c4a3802d005e1e244bb8f5f0e6a1b5c4b7897b12a619542e88c7d19291e263538947005a00a4015878912f61cec4b785d11fae250c19b8c2d0faa17dc5858ab905f249e483a894e8f131a9c4a3802d005200bc370878912be1d1c4b786550ba216dc44a8add0fba23ac6168719066e0c7c1dc89432a62253a3c4c95b0dc200b401585210f121b6c17c8315129e0f1c6854789805a00bc2e385f112de195463f46a78d4e2e644a546a7ab7e25dc353897b12ae256c27d95bf12ee1b840158cb71a66253a353c5f91852250c9ad895f099a255a007c1cf001e167a26ec0410dc613d469086f909ca13a41308457023a2d4a23cc32f12950e2688f894685c7178421385c12662166a15ac2c927710a3e9888a32850325f43758a5081cb1b1c37185af1491022652d89e120e630b2043c3e1010b346403c406980fa01fc99a94c280cf29347af8a4e80cb01945578eb080cb508c66240458bda19ec0fb85be8087185c52a404180ca019c02180690082011404489af010a260c04380e5069e0d4c1a4898712fe262c14789b3132602ac1408e7d131e266c97293da851f02144c18089135e03941a789870692262c15f835312fe0c541ca878910461fe44ae899281cb02244d780851752260a045c31717550226021804500ca019c0348041051e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xf8c9014c4782320fe2620c341099e2f9c4e64c3d8256143a1abcf3918dd089e26286f481e303c4077822706ad30ce5448a6d223a29da5f9c2bf23710676187830d03b606725f4c659274d2f567c290b50d061a049ba4bcb868600cc7cc4bbd8dba1e5a5dac75b0f152eae56b8752973f0e4ca1c4b9d9a5e28e20cec3b903392e0610d8a6295e72c2c55c8af296ab0c5c12d8b53900a243a5a3c7550ef52ce65338f5f14d52cce3c3877a96632f544fb489194c6278c58d89fa90373ac440d45398a72298a390c8e90d96224215ac9e50a8a278a0cec7211fd100a601482b4808301040ce4aa980822aa2597c04119652cb60208b52964b010486d4b19808200a470c4aef808233b2220c02900821102568c02900822d1a565c02900823efa37dc04100521bea064c04101912b2601480411f652b16020802922612b06020802924e52aae020802915912a9e014804115812a3e0148041165926e601480412bb526de020802919e1084e020821293670104a3742d58052010416a49af80823f9a4d5c041005255b2010c041005200824d3c0410052399a4d1c029008253324cfc041005255c2331c0290082198a4b0c041005225824cdc041005240024cbc02900823d2201bc029008200da4cac02900823a1a4c9c029008243a24c7c04100522b1208cc029008204624c5c04123ad261e020802921ed260e0208f5492ff0104879497b8052010469d490f805201044874977805201045de4973805201049ae496f805244524b5c0292309259e020802925d1258e020802925c1257e020926492b700a4020929a92af01040148e4c913300a402088988a4b01040148524914b010401488a492a700a40208dc484b70104014825a929f00a47ae494b808241ba117c041005208ba4a3c041005240e21cfc041073d250e0148e6c804b00a40208024857b00a415e48f180823bd2457c0291ca1227602080291cd1226e02080291b91143e020850e912b00a4762487f805201046db476380521d8a006c02900191d7e014875e8eaf00a43ab475b80521d6a3aac0290ea921e60148041154d1e2e01480410f151e1e02080290f0d1d9e01480410ecd1e0601480410f0101be014804100dd1d9602087648f0701043c1404f8082013a3bfc0410efd1df6020877c8ef701043bd475380521d4a43bc0411555206e020802913f62844a03892113c63f2c535453993fa279429c8a74902f433437a42d180520b42395c72b14d1202654990b88fe33e5c2358df08e5729cc2b5872b14e51cc63358ded1c061cc23d4cab927b11cae51689eb26b2286236ecd95145919b630984991e0d0d666b5955085030a041ac433d8bb60c9e2e98a70851b43040314253808200a440782c7156226041e68dcf1ef20f542468db700de026c3f382528443293427d8a3c8437010401484fb0dc2185c6e5408b851a3482017c5350ce500a6017896700520c044a34029811625cc01485db12de00bc4b38e2712d50246aba85c0805b19cc0484029811625cc017896700520c9c19e8333129e250c4a5802b85ce080c03c4029811625cc3688957005e259c0168029118a232c46b8b770442069c015894b1de630b44b78eb312ee20044ad402b843625ec01589530dd200a401688cb16ee230c59f802f12ce30b41e0950512dd00ae015894f11962ddc045802f12ce19b4a98855c8cdb00bc4b3802d00520f641ed8011185a10a44b7867323fd00ae01688c31572086c4bd802b29dd086e04589730436251c336894f064e00bc4b3952d12de176c368808b12e6176c193802d0052232c5bb8c2c8cdb255c0458973005e259c1c4887e895f109c75585e10d0a4374a0043898a6643fa180c5ef095d086e01789670bde443c4b5408b805e259c61d895b07121cd44bd821b12be022c017896700561b9c29085eb060248144a594271842253a180c3890e6a25ec10d895f0a421b9c017896700563af4a158301129d0e264bb802f12ce0e244b7873b201e25ec4a5895b0dc2086c4af802f12ce00ac27a85211ede509c46f894f10f63af48598943007e54246c64389805e259c1c48afb128d12be2138a9e8713022c4b185d712ee185c10d895f005e259c4ad8d2111ba328c75c8c268437022c4b1802f12ce10b43a3874312f625bc4bb86170712251c2eb85eb04350e260178967005642cc7ac894f1866252a10dc6e10116258c01680290056574c4a5901705f235bc4a78c2d078e4bb43ea408b805e259c2ef8c21005e259c592808b12ee256c4a7873512f61b9c10d4301a84e252a045c95b129e022c18a86e30602252c9fd880311ae20044ab4301811600bc4b38bc91e9e086c8e4897a8437022c0178967062a00b401583c7060220144748b0d0e31022e0178e1312cd00be10d808b15a2086c04585a1005a00bc1c4856b12d6258c0a184af0b6e194c336897b0caa2f2c4b7466d8e5a1cac89d9420871300b40149279112a1f7425789630cda0e243369279112a202410d86dd062a0d249fd46dd8436022c36c466d8436022c4a586dd0436252c93c88950116251c3368bc7129d19b6045821b170a250c40487dd005a00a4015832505fe0c0416380fb185a0f1c4b78d5912f512be44a87dd0436022c01680290daa1b642f885f9062a25bc61689468607523ca10421b895e250c4b9821b06460ce44a78387128d) (q (ReplayFast.packedGroup 6 0xba41bf80fb115a309c1d0c65321550a3e15d8a4d0352277c158806700be294439a81d7016e291c1be828f0c2a18e45b889f7036a0cac174cf13104622b460a428f86fa0aec52681a913be0ac4033842d00be294439a8ddb15d6209c524828f13ee1b5c07d88f319aa2832147c0b7148e019c02f8a510e6a10b46ed8aeb104e29242b5837d057629340eb81a913be06d41748a0d1b8e0a3a174c32b05620afc5788bc5077232a202fc05f138a1fac033405f8dda0e8414082bb149a06a44ef8a4b016e291c30b81d700ce10b4a6a82e900be3c7c32986830cf61a044fb8f751ed2004415c8a0c80bf019c21686ed29aa017c174c6ed07420a0415d8a4d016e291c30b8067085a29140d489df1232236c04186ff13ee0df41a8942b05d62924809896b1e12283202fc6ed07420a043638a4b0576293405b8a470c2e075c0d489df110a3c7c2c489f7034e0d447c882eb00be0ba21d0c067085a291451984cd138a019c2168a450576293405b8a470c2e320c46d88850352277cae989f706a225245248b8d034e0bac033842d148a0aec52680b7148e185c64188db110a06a44ef95d313ee0d44376894914922e340d381d711ba328c613865314960bbc05982e98d4e01e215dccdf00cd075e05b81a92a6e293403389df148e1cec2e682ba80cf165452283a10762271403381d701f6165452289b7004606a44ef80b7148e56bc19b8a4b079e0ba21d8c69500ce075c2ca8a45004606a405b8a4714960f3c528854519ca50ac52442e994a20e14687406786fa075c07d8595148a06a44ef80b7148e1b3c1748a0d0762019c49f882314961fe469b894513ed0ec60d489df05d2283418f81d7004656bc1be8595148a26dc05b8a4714a2343c1d0cdc314990ba61be81d705d2075c01195af01f6165452281a913be02dc52386cf00ce1d0cab782b1138a0cdc1fb88230ff225144fb94b914950ba61d8802314a2075cad78595148a26dc0d489df016e291c65b8a4d1a1e0cdc69d89c483af16545228dc30b2a29140d489df19e2294405b8a47136e075c4fb95d314990aee61d8a4883af292c05b81a905d20d440b3802305d20d1450680b7035216545228a4b1bc60d4418a8cf114a2291c4db89df06fa0e841d18f891a1e29343a38b17124612cc5248f0d1126075c2358653057609243074d0f8c2e0ac4782494d86fa0e8cad58d0e85d302dc0d48595148a292c6788a51136e277c5238d2f06fa0e8c174894d0496240c32986d90db61d1c2e3920714990ba605b81a91a5e33c4174891f1a77165452281a9170a1d1c2284d2f85da0bac809837900d204c40894cf18b2a29149728a4a936f008c0c3905725ca36b22cac595146525ee32d88788b2b008c367897b00ce02dc0d48d2f141a291c4ef8595030e36b436b89f7036a0ac49098f4514920df4715867f211116566978a0d0352277c18f8d2f141a008c4bd85950dae03ec1e682c70d9e019c0d4952f19e1165601186cf12f6019c0d48d2f141a277c4fb82bf0632378ca97859492f7008c52890570a8253546978a0d016e291c0d489df1232378c4dc831f13ee34ec7928a490ad617347fa8d1311264a5432f89b7149625ec1be8385073223a447380fb0efe2154402891702ce1e74846899701aa02bc25f4d3b83521142697cd2f14a2387c01180b7148e3af41a586db149215142fe8a4c9a5f150469786d71772387a697ce1f1ebe008c0d48ebd069633949788a4a97931c4cae043ad8ef21e2a0d4ca3303521b0c4e241a9875a06a2390d05b0e310eb605b8a47123202ac2668a450c0610b47cd802314a200dc506916521661d1ca638a48816f17c4011842d148a02dc4fb8fd72b9506a65cc89f6816f17c4011842d148a28cc70f8fff1bce17c401180b7030e0b4c39d85f7075a3e7400140b78be2008c6f387350e760b4c5e489c50e4228345288a4d062e3ffc0d48395057e2d940d38ed51f3a02da0d4c42d29a902de05b81a8979317c401187eb885a572452247218be2008c2168a451d02572a2f8c9190e2634bc82b8a510fd6277c3908d4b149a17c46af8d3b179227dc6b78ebf141935be7e68a8f0e32076c32990469a77352c52685f10e421fac4ef8d2f14a2292480b86db13ee0d2c69d4d5f9d7e378a6a5cd5f1d6a352a6afcd2f0e42294448c86530caa29242ef95930b7e3afc4fb81db141a378c5474d4b9a5e1c4c39087eb20ae352c74085949a971c843f589df1a5e294438990570bbe564c75f89f7141a378ca0a4d438efa0af2390c7eb1bce1c4c147874719111656524865513be17445068de303ca165439087189a7724645068de303ca2a3a3f5cd2f14a22464361939713ee34cc50687eb006d34be3898af3ab7e3d7c6444321864242942e88af3103d342e1ee872d09424e4c83d816d02d23a52678c2c7079a1652676d0570502307c34a801119da1a0450686cf06461d446788a9d212a2922678ca0d06461b244618ab905fa02ec5d84ced8d0242aa668c5330e65331e3c587cf03d90c961928ad695832b043bd46438c861c42661d0cf1e1532de3a38bc699670f64716415f82be0ec409c83b70226489418492369953194c32a91110045322e0f28c4c990f26cc1b24955990e175c4aa4c8793d217345384c7f9faa2cb263ec653221931365f68c4d1ee5312636a8747246500ce01980ee87c7) (ReplayFast.packedGroup 6 0x8c7af80c501f64b94a69891b14de185478e4137885a26dc01189d913c627941e382bf0ad619546d9871880cf00c47cd8603026e279c0188f5f00ce04dc53c40679ebe04dc48d806726963e6c30185f71da210b40118a6f14ca27fc8b68f1d0c2a534a09bc06726963e6c30187430db210b409b802280cf10b476887430db23e6c30180231ebe0d5436b94b9047900c603380311c4e29f2018c0671b86297c5208031099a1b0c4e9403186420b4c0188a5f1d8629041d08a6b14ea15ac82b8a8b226a074c3d984cd11d2274c53e871b18f2095a0e9c1d30643019c2fe8a05202e31220e9c0670bfa48cc15f8ec080cf29041d08a6b00622a2c541832114be548c53a81d3192621442e4806729aa23a44f68451235622146d88e7e90a32e645028bb714360afc018832114be415c1d08a6b14ea074c2b58db2864321445db8851173228140189057074229ac5458a1b04ae0afc18b83210ad636cc550485180622a0c82b83a114d627b42289535140a214450d8319057e223453a93270ad62d72446ca1b0062415c54582572a5d2146afb803108a228141d08a6b23562a0ca9a89ed1482019c2a09057151624d453a932703c62efc417945918ee269420786391345078e2b5888f1156239c3ec81e30e2e14ac3c38d03056221249cd47eb9cfe12f44d1475d95aa4e5443c45f18be206020f0c65d03c2313a328c94f0b1517c63c087be809f12ac027884e8983025c27443a180620e842fb86db062a15d454589351482415c64482111ffe0d241a78a1b04ae281415f85f10ca213f427c84c1103e1fd46dd8c2b0efe1f1c0dd818d00f119462fb86db074200c46448349069e28145208fff13a602ac82b84c110a21fd425f8ddf185513065458257167e2a8438c8df914e90e862fb8b1514be1fac2fb8b150062286c12b8c491fae281415f86c313da00c45458a5f0bee1b6c18a90570be2322c190d52f14e900c601886c3074100c6328875d064200c47eb898d14f900c63288de70e762a0c4f682b1111a286c3ae8a7503ca10b419086db062a478401f8355006239d421184c10ca21d746f3873b064223d603c81c92292054491087328fd73a04725465199be29ac3ae8a7515061724190842d111a1fac4e986c30db60d44328488d864210b436d834b246520962e4888f11562f7c68d8f410fab1d5c75d475d87420c8475e86c314fa1c9633d85bf0b7a109478386d3852a521a2d9d2050db63d3c625432194fa0c8430189ed0bfa2a0c15885b3143617ac53a85f714d615ac2e3842d14be194436981a529aa29043298773111a2bc44478585034e2d2475446d394360c7c0f280fb18ba36820d2c079049625c457e8f070c1a57ac22493dd226e0692328c9ed14360c7c54182b114ea0794535856b14be24d450291ab057e2bc4ab0875d0cae1f5c3ea8b7722562efc5e08b0b157220946308aed05c216d48038c050c320e4c200809512fd0e8621692328063286c07d8da1077600c2190c60313da16cc50d831f0bfa2a0c15885eb14ea07942fb8a6b0b8e10b452f86d307422e144e991e10ca2194c341832128425782328c72d21560ee40188da0874327b454182b1143629d42b58a052356462c1d08af085df194460b82ef104e04f41ee884716f6082477c921a8ca3404c4638f0b0e4a184c306846d0ca1231e0cf8208904f305c177813d22a24c241da8f7110c516ce53e88270da616cc03c88c70e461c943408cc30619231e30185f70bfa10b4441958f2026071430990910c19220e1ee89708b6717f454185eb14ea180c2fb85c7085a297c2d986530cae19644418a2f07ba06aa441c9ed140a0cac53591ab05620d7c1bf89451c921fec5e083bf16ee20843c382251bd23bf22d9c60313da281419585f714d646ac41386d30bfa2a0c15885eb14ea171c2168a5f126a4fd430d85b301f639241bf8945077e0ef43fd8bc11946208435483ff02fa22522d9c2b10ad64bc4423803f03b655843eb87d502aa2efc58588ad0b1616cc68b86a8904f335453e47eb885a541a3a0c1331df11bfe1be838511ea03ec1ee8bd920662dea31cc0a5015a2d1a2cac323142d0cce6dc928a84d70ccc13543cf8f061fba135c5d9036a2d4211bc15d02ca03d211ac23504d608da15dc3471ac1032652983c700be293c19c854105761d1452682b112ca232c46188cf19462cfc55c877107fa0534064865d0cb6255a064c33905620f1c09185db184e3c844638fd508ba120406443b18caa2d3a15dc54114a60f1c02f8a4f067229443a49057057629240f285d30da2230c59f8ab9172249d47ef815712ad0aee52983c700be293c19c82bb11d23f345d389f70da215742e380792382220a15dca532a0635d202bc0cf2a620d0c17384c921da0bac02b81c91a5d0a3e06786011ace07e43a08183084600420ebca33099629120d4ca452302292a05bcd3920ad017e52582bb149a06a44ef82b100ce10b4522805f14a21cd4147870d298a04fc05b89f70dae23d417680fb141a0d441dd89c51dca208c402808f2b4502de02f8a5100ce1cd4147870d085a531409a81170e16185451982bb149a06a44ef82b103ae02dc5238919036a0cac174837f072203ec5ec8a0d076222140aa87f9134a0c6c57743b180be29440338735051e02dc52381d7057629340d489df05621c2c30a81b50656))) (q (ReplayFast.packedGroup 6 0x1b8c00185031426249415f8bfb072a0c5ca1984cd11ba23845b280ad1396328c3b881a7186a3ffc03d89e523ba156c15881b102f20f0c44a85f71736166448d8be48697000c02f8227095e14e42aa834b0dc6140c3018a13124a29c415f8c7b0c2e0e54ae983172866133435688db11be2d944f280a1015a02944e5856f0ada2214402887b0af206dc8188ac50c7205cc3538e3a8c07000c02f8227095e14e42aa834b0dc6140c2b586030d5a0afc162930b142e03f47e2927f004a0d4c01e811701723d42356c05f0dc6000c28184cd1ece185c62a434b8dc6140c53189211422501c1a583172866133446d88d511c2029440287b30fe61dc42b885730eae1d6c3d187af0d4e13a435694af078a43ba356c0c318220c62353c7a30a3e148c43c80c31db1180e113805f0006140c55a856b0dc6185c07e8bf31ecd155666f811c8a7312bc113811d00be000c4f889fd12124c4c4fd853719be280229bc6e30a0631ec30b85c901fa236c46e8f671f8a064c6218ca304f60b2c2078411001a1d5c7a0884310f2148c223893a89bb2e6c4ff44af95f6047411384af007e131e2f58c3b084e1cec73a44af823a50ac2f58b6106023e721d1c73b16d9089e113811d07460fbe26394208747047487f8226874319ec88982f9aa3a01e2177c4031059089e08e8cdf023a089c1d080030a061bb45db83a3068a0be45e3891f0b8e069c37f8cb905de4d0c03c43a3a86a017c00185030696236c4708771156a395c1ca84cd28b653644dd434b8dc6348437c8bfb28ba453a113c11d1b8e1cec03d834b0db6033c1d086c3044e4bc467980f3086214f439184c8844f047439d85c700be1b8c00185031236089c26288dd194649821d0ce8100060e842668d33173627321d0c11d068a1592190c73b1a16526a08ec11d0dda2c140018321023a0e842668ecd13790e8600185030046017c290901f0dda415c29085031ede0e5446d88d518e6215459f87f3272a2b5427284e9090e21e43d68829063212fc2018c9086430c8408e86ed07460e843a68dc687471bb4a9143a180061bb464487a086432edc08e4319812e046c08642a7821e1eb443c41d386a234ba08ec003054e0c8418c85fd0d2a008c02f85210dda415c0e98575023a405c1d0898d242d0e8647388d710263dac29083951212137208ec6ed03a60a9c001832106321a54011805f0a42415c281811d203e03ea08ec5750a42140c1d088e711ae204c6628f6b09ca13a4266826108ae04746c843a1a42e087e9d1807883a7000c1538321043e44a400182a70642087c7568003054e0c8410f802300be14842b581d3074236d407d8bed1fca239c26288d72a36059a1d0c003054e0c8410f8c9e83a7000c011805f03a6395a10fc3190bfa008c02f85210dda415c28190170a72206c10f83a10cc2197c1d18019121a50cc48443a38ad6140c290821f07461c6c28a83951ed6236c3d982bf13b2173437d43a38a42140c47388d7102633147b592a709d209841be80f9023a0dd4957877d07de051443c43a18a421c5c47388d71026331411384e50c2a10fc192cf9700f10c66011805f0a421bb46448451238a40b415f832500f60ad418c8c8b124a2e02192c6ed0f410c861538321191217ac6f384271d5617043569574864317ac00180230dda109ca918e2b1c4a017c32984c50a6d0a9e00182a70dda415c28183210aaa239a190c3010006008c02f8521054e1bb4383802327aa074a153c6c300062e6472b41d38a063dbc1538c9e800724740e98321000627e4192802319123ffc57183a1006e283a1d0c32103a60c9464486ed0e9a3452192c00313f20c845698e9b064a3ffc5719433176e283a192c00306420c945cd8a58864b0c842fb8325095e0c82001c3210bee0e841d18325064217dc00145ff9d4a05421d1c32103a61bb4228874d18490e869b2832183a6296c56986ed14aa185c19085c70c0617ac4f08a5725923a6c1d085ff141e0d1437f82b10dea31d446d865314b222145c681a7182e209c1d1894d0d4e211c14a82088bff0c842f58a5514ae3a6c36a43a1864217ac52a8a570ad6074c30189e10b8e296c30b8ad313f20e847218a0e864329541908a571d3617fc50786d583a6296c2e4856b0c2e2b4c48e86f51f8a3d9c46d88dd081e104416482cb005222146218ca30eaa21347a087c3095647ec35582af11a517fe17c83a183a6296c30b8ad313f20e8446d8aae874327e44428c61176e2782190ce9b06422952192ca59008a1c92190c1d314b6185c56986ed2a46443c37a891b11ba328c681830113c1074e2fe8b610dda074c2ff89e10db60d144fc834b15c6271c85b86d500be3a6c40088db10aa1fe425f8d0d0816069c0da8f3717d629520e9ca0f06420b1c07d85fd0db6074c4fc834f13c22d846348a57202e008c1928a5514b2059c44983a30ca62acc03c43258bfa2d840e989f918d2000e36d834f1a3a000c52c43218bfa2d840e989f918d2017c74d86db069e278452b9017138e008c50783c715a60c9452c880311ae22dc97590450ad6185452a823daafe01e20e9c5fd16c2008c50783c70db60c54569891d05a600dc15f8a8f15c61b0ca979072826f38445654067885a008c01887431ebe3b447cd86d90bee180c03380d5170a55bc03d81371122254209bcf5f085a008c5988137085a) (q (ReplayFast.packedGroup 6 0x5c00d822485170a2c1dc833912ca232c65185db1162180c3b38787109e1dec30f84ab1981180e37694d50cae196c899953f227214cc88945ff8efa4c322fcc69709061bdc3c383970ef515560c083fe8a9f187c43286f68a930c8c15f88c517820b7c467877111862ae46dd92c31ada1dfc04a8dfc8a870c8c1e385470a862f5a2a3c8ef0ee23b9a29cc22100cd14de51c800314ea1cd406a853714c629c45c28d791b8e1b644fe89e512aa284c18a8539104622b42a3865318c642ac87d4547856228e40018a750e6a10b45378d030c2a1c2c6ed837d19ea0fdc85592df2bc114e64fe82bf13ca298c0da8925110a05543fc89a5136238bc5774537ab4e29d40018a3889bb02cc4834415a12634d40e6937c83bb230c55c8b3f118a3fc40ee825288073dbc46a87f30dc21c6c1e583950eba1eb42748319277e0b140864221800628e42018221082912be505923d08df0f1c54742218442000c2378b7d147911be216869519110886001842d004617e45be82210caa11bc6998a0a88df000c37082d30dda0f1c38c8c29247d105600186ed085a1052228cad5130a1e1a201c42d00061bb42018575082b370c9d04403885a008c7b788d5167e000c51c86e1146e2df451e8c890caa34cc38c83ad878e282a177c2af1ead0ad604a82fc847b00442989510834b183413186c08007017c3768003085a06945be8227004617dc27d82b523f2331430a823d24750ad6001842d00461bb482b81a50bee2df46448bb7044e13ec36182b508de0bbc1e38003085a06945be8c890d86008c3769057176e089c2fb84fb056a236c3fc8855137e0e360558e4685df235459f88db0ff21c6432a83011426272c1ca901a856b145415a88d5167e1c641808e58856b47e466289ff0c2a08f2113cb9908a106960018dc30dda000c057805f09f610b401181a515f640b47b7839511b61fe45db86c3238a406c9f2420b84160834af5829d12e106963768003015e017c27d842d20ae008c2a08227056a1bb481684c514ca06944aa872913d10ad621685eb084e308436d940506aa360c0758bb0844f1bb400180af044e17ac2138c210db62f3c2e083550cfa470468042278dda000c057805f09f610b482b80230a8240b47b788db0ff2069403d89cf14ce27a40da8d0c834b3dbc46a8b3f11ba328c15a82b12342156c531933d07960f242e893f9130a1e1c354861d1e0102be2168b991b861142001c0030aaa02bc55a4151973204760a1807904964ed4306829d041902be0a88b990006017c2aa84af044e1b8c281811d0df223843b880af1fae17dc6b885ff263102be001850300be1b8c08e86f911b621541528151015e2e642aa84af044e0692152c01d003212fa0d2c5030dc61be4470877111ba328c2a48547034a28448e889e3063e0ffa0d2c61712aa330420a411d82a202bc28e8b990006047402f8555095e089c376838501f60a941778c7b12aa23746518547034a396a177c11d044e12bc0a88555015e14741c280fb06fa0a945cc80030dda28444f1831f0a3a0a945088a631732278c0f285d123a213342a389c9034a0d4417586a9034e4d9a152cb991fae17dc01f8e75084623d2057c003099a02ba111d34f20a502be1c684af02a2089c001805f120226fc4e582a513922e644dd80af1ae217dc1118615047a2732111c1e5056217443718503190624ec46d88dd11c20bbc0aa8ca30ee2088c5f48c05075a00ea1c6c151015e000c2aa84af044e017c3769017071a100c63d861711b623744428ca3171e1b0c0d28d03082b276415289e4834b194c0d2891a88070e340a890170b8e0d445c280af023a1554257822700be000c361840306fa5644175901306e60de439393a51df22dca201ca1114c6278c0f2831f23a224841af86e30a061bb437c8a6511b6237446a88e1034a21540aa8ca30fe61dc4329822309d21a8c7ee803b2a1a2c921c6cfd702a10a962b58536815f000c2aa815105a612bc113805f0dc6140c07d84cd054a185c30f861d071a405c0578fd7260502be46d88d5110a21543f98b8f09ca13a44ce810b0eca1dfc3cf8831015e105425f438d937e272c5cc8385107a26ea152c1510006133407d82270a060a944df8b99193a26ea152c05f01f61b8c0018503190623543f984e90212042c4ce88dd1946236c42a8885127613340a882d3202e171c5c782ef08060a941c6845392ee1aaa201c50305de114c25484bf20c61aac057827f0f3a1e2a177c47d090e418a152c15106a2017c37180031906236c42a82d3095e089c28182ef097e02bc3cc879f0f0e1d9415284dc871b000c2a7805f0dc624ec23e84a901f6140c64188d50fe613a4084810b133a236c44284cd1b260e343bd8b63129e3eac7e2438d80be1b8c0018c8311b622146c988e10ee221540a882d3095e089c281838d0a721e6405784bf0806180c583897724120fea301c1ad0eb6210229ccd93129e3f142c48403035a1d5226ecd730d86298c508900b13c50d2e47189ba82a312bc0a8834b0a723ffc26e45398006395c0a8c34b023a30d429c834b095e089c02f86e30006140c2fb8d73062a180c93f815111b62fea0a8c4af00061fe42668c81034e05444e646038bee017c371807b1ffe2e6c48d8a15057e2fec1ca88dd16ca328c0d3859913ce18549fc4539869612bc113811d00be) (ReplayFast.packedGroup 6 0x1ac43ee811910420fdc13f8aca82330dfc1608bc1101e0b7c1b18d8701be0a1408c421986fe0b0419788e911ce23bc3fc8ba7101e1dc460082df0da20d8c6c383f91b760fdc10c812104f2051c04b8ba287d70fac3ee8533148921362e98a4887d729341f581730fba291439f8b5887d7017c52783eb1466133c26589c5148a1cfc87e43eb80be293c19783eb0da228346018821023e294439b8cb11492172c8278a4687d72314467811f0ee2294460183eb1419212e34a805f149e173caa48a4915fe183c519481b812e39e23eec05f1d450c0e1f5873706050fae42f8ae907c502de05b897c83f31bb402f8a4f12321b442e3803d060229242e785cb149a291c25a8d670962108c1f58a530fba00440fc8a0d0ff72d4c56847dd8a6a03340c1856101de04fc28d43eb896a1cfc299855916b2060c008420f80be293c3d086d10b8e01cc1f589df007a0c041a68a49041e172c52343eb80be293c36889a912ca174c5238a4d07d62922039c05f149e033c173953106862f9c5d889df00e6174c8e08a488f43017c527831506720c8c4ef8be714191b961be81a700be293c26789c50dca3fb450646e580be293c169825d0baa185c48c832322fe0e644628bbf11ae1b947c98aa50972005c2c3856f13151b9602f8a4f0baa133c4e2917f1196328c4628bbf12320e64265825d0c2e1b1c937877d10961b946818f9f19811b961be81a728be277a307c4cf1389175e02f8a4f0da245fc18a833b141a2f9c4e24487870a1b9402f8a4f0bb60ce400b8b6a86a74db48e7932d000646d2174d09f2b150a262b58bdd0512331a10ac4ff0f41077e505800300ce283c64f81df0db20ba45088a0b0006286c7af8a1700ce283c4868735143a0d4c509930b0caa15ac506954d29ce1b9ca8586c311d2239c47588ef13b2221442a8c431b62204c651877105623b7465e858b097e2f6c46484e909ca3774354861b012e085423f84052a1a24f21a9c1df12910ba66b981df9416000c50d84870e6a077c6f38a1083bf282c0018a1b090e1cd47af8a1706a62764158806706a227c418a81b50bae077c504837f05d21854adc41df9416000c50d8f5f142e0d4c4ec85d706a227c40da84870e6a019caa682b1062a283c06a890d1876284c2b581df0c1e162c444888b177e2d343ee88ab215612fc1128653015a00ec3518ddd0eee186c3be460f8bae06d4158840f082212643eb8821044a00ec3ba87790eaa457405287fb0ffa2b6463b877f2a1a05f41c9878e893310442078bbf134631dc31c41df8ad6175c0da82c303be55843eb8bbf178221a42c444879416283400180672a9a286c7af8a1706a62764158835113e20c544868a1d29ce085c50881b50bae1264243860f07220e4c40d82e1097a282c0018a1b1ebe0d4c033831506a22874a7382171422213c2b78a0d2a9a285c4ec82b113e206d424c84870c1e0df450a85d7109a162a427c31506a227c450e835313b2282c0018a1b1ebe019ca738217142206d4243890d2a9a283450b85d70562126430783910726206c170837d22ba28544cb884d134a162c2b68638909b283450e86e71416000c03394e72a9a22043f9884189d220b607c8fea9037457416182d9132e12fc42b8fbc8c1f27c44ec8a0b0006286c7af8217142206d48ae8a1d142a1b9c50b8067141e250417282c30c1e542c9d185eb084e4172307c5d7036a23a447388851e2e3c4c40989a50c362a9a243ca0b0006019c1a989d9062a286c3fa8b3f090d12664f88a091c8a335c99b4487941a283c3898f5f142e542c3fd8b770bd6084410b8a111cca5582201c6e717f62f8c1ca8ed305ca13a42728c730236121c201436d87c20f7c00886770c5a2ba424c860f06da1c2a3ddd03519b632b23d0c6e310ce236c45d479f83d60f0c17d479d8f3a13fc27d89150ef91e7648c8a330e53142c3be41bf837e017c5278a9d118a235c2e788cb19462fa4467877115ba28cc286850b123222c437b86c90dde03943be8fdd055e195c1ff87870f72133c0c040e58b422b2443c86a108fe0392377c8cf0ee2230c55c83c5295e0fe20dfc05f149e005c519850d0a16246437686150de6187c30b81bf0efe44cc3e38729153906fe0df8a330a1a2464285861f0efe1f1c3be87bb0c2e185402f8a4f002e277c45886ef0da21ca64628bc10e511bbe30b8a470c2a178c79189f700be293c34e94db141a0afc64084cf178a2f041e288210aa906fe519850d1232142c30f877f0f8e185c52386ef0c2a017c5278017034e06fc59781bb05863a247c647438d32052c5644729948e277c25d85fb1e4627dca4a82de82970fdc0a583fe831f3f742d8877f031e370205bc6ed20ae362c39f866b016d1bee02f8a4f099e28ca36acb0f0cd248a2156c78b05961e94061428b8672174c0f286d115763f7a00bc3391162176c4b282b11196233c6518b770ee2005c35386ad05160fdc81d86f30efa309c660884b1f3d0a2e19c82b112ca233c3b886ad0bb6232c65186a716ee005c458828b055a3c843be86d51096120425546d586720ac44b288cf0ee2232c65185db0d5a0a2c61386f307fe05cc3778f210dda32bca9f84a529aa13bc7ec46ad873247ca145c3b90bb60ce44b288cb19461a9c1588b77002e0a2c1e586ad2a7d1b06a9889f48d5b194c3768cd129a91a9e30e953a802f)))) (q (q (ReplayFast.packedGroup 6 0x17c527872314a6147438b88e9174e484414e866722fe32bc506831506760c4406789c48d570a7cab14667949a017c52785db0b9e277c58e8a488c07562c3418a4a8433176c2e782188bf3373c7d080bd10ed149615f8f7887e312d42f986ba87d71bec4e241fb949207ec4ef43738b962922153c6210ef906fe166896e835b38443c389828257017c527833b0f422712072c56b0fb22aaa041c11514a501b602f8a4f064624642ea861701ca01b40418a9915b2328c56e81e9059223144619087160e346c46b8ab9035a0bec1e28ac9025606fc7da412b87320fc43be84590d55039602f8a4f0baa232c4d485d713bd020e02f8a4f0baa185c8bf88c5177e01b458388cb194615142b588d712320fac2fc837319821aac15780e508be3ed404182a681cb175430b917f118a2efc58388cb04f62b7465188d70646149437886ef01ca04aca3845258c2e3ed4041839913150dce1f5805f149e175430b917f118a2efc0368b071196328c56e8f41210e09ec4618ab911ae0c8c48c845906e63ed479d80830732262c3be8ad708b70f1443c437380be293c03685450bf20c8c37881be825717548bf88cb1946185c56e8f4111862ae44628bc1177e0c8c3b791a9287a04a44a3406d80be293c2ea917f1196328c46288d7177e2464191861700da3f743518e5b05520fac09586c70b12161c292845913ee0e54a1e80830dde259c09488950a1d04ae34a805f149e175430b891912962884524917f1196328c03683731cb60c8c552845b0255149634a805f149e175430b891912962884524917f1196328c03686a306e60fac1548e5b1fba14944618ab9118a2efc19186ed0b12161c22c812b1b16415c33d86e486e7017c527917f11862ae44628bbf06461bb480182c90d0e3dcc1dc8a53149619ec333406d80be293c2ea917f11862ae44658ca3118a235c5df83230c2e0dcc24186ab00da1a1c1dc83f10c063ed2036c05f149e17548bf88cb1946185c1b984830d560abc48c894b0cb6294c525806d0ca6149452488c31572231446b8bbf14420c8c376869507d617e436385890b0e1b944fb8395287a020c4b3812908be143c2a4854107721d447d346e585a606e43e187cb03de0bec1dc86678e66249c7d382490cc7562c3a845f980be293c2ea8a5322fe23145df83230c2e1bb42ba8695154a04ac227845f08b615ac6df8f2714960dcc4b6847b089504ae48c805f149e17548bf88c511ae185c55686f7072e0c8c552812b1196328c4618ab907d634f45df877d0f9a1b94583852503de0bec1f883c50d4617e4355452580be293c2ea917f1196328c30b8d031982120c1b943eb80be293c2ea917f118a235c5df83230c2e1b243658aa50dee16240958c8307d50dce02f8a4f0baa45fc4618ab9167e232c65188c511ae2efc48c832305e6185c1b98399072e199c37091951bc62f5c66286870cc61b2c2c4845f0a4a0faa331c6e106460bec1ea86630d4f3e0c3c54687a0060b2417d46678baa45fc467877111862ae44658ca3118a2efc19186170d4e2a943648d3d0cce266c45394af078a1f4c1fe82fb05621a1a353c5d5064645fc1b9839707320e544618ab91196328c4628bbf0c2e1a9c36582c90b12117c372c01713151a9e30b8d3d0cce266c45088a7078a1df43e982fb0d4e1a1e80181ee87d7017c5278a99118a2efc12e86170baa246436486cb03260b2c5528587132e117c61e437391862ae44658ca3118a235c30b86f71a621b2469e86ef13350da62e78d2c86c30d342fd947685771f7452242a793ee1b94519429985320a7471e83730e820c4a142c6530d2a147425087172bde075c34882991c7a43e413cc74106e5075e25081fd0cfe5624189410f8e72453469c868d0e5e1a1cac540a386be09e4462811f14a2028cad783bb14a628340878119a29a292a087c11901460eec506828502320d7c05195af14a60eec506810f00be293c2ed884b13bd043e13c88c503ae291408780a3077628341af95af14a60ef41df805f149e2f04600832f05820dfc16f88cf0ee2232c651880f023224641ff812102fe0a9c4ef89b1112a1aa466082bb1932292215dc2c113620cbc1bf82df0e861e6c3f084cb1cf50a9e1ff817f138a04842ba891904222bfc52482a704be0944351836910362b22153c8950d521aac3a187ad0f8a47920ebc0a30776283413c88c51782075c77142858562277c0ebca4500be293c26883871389043e051805f149e09e4462811f14a20d7cad78a5307762834878914d03ad028e02f8a4f04f223145e08c01034e047c528832f05820dfc16f88cf0ee2230c55c880f177e04641af8dbb07f20fdc6e989df050a0aa436390f10146291c2fd937c814705cc090837f0582017c5278919035e17540518e7306c2051c04b810f0f5e1ec43d5875b0eca26bc20685868147017c52785d501420cbc48c87e70fc61f7c3c189af0b0e10343ad8095014630644e282bb14190a161bf805f149e0cbc13c88cf0ee20fe416088c517820b7c0908dbb1802203c1b1942f1b0d09e608c805f149e0cbc84289650433292418089de8233017c52783eb14a60d7c19995af043232541bf832f1d4e2e4413c811907f109e61bf82c1104620843fc880f05be0d8c6c3828502a6025c08d82a68233017c52783eb14a60d7cad7833304322e4464a837f065e) (q (ReplayFast.packedGroup 6 0x230c59f8e1d117e294a121c07300be293c1c3914d138a294c199833b2b5e2eea10cc3011492291c2b5805f149e01cc10c8a0d070e271419d8243034e2b9a121c341123d0866523820f14420c04524856b025602dc02f8a4f00e645fc16388c511862cfc70e8a530e7222dc01395b6841f0c04524856b025602dc02f8a4f00e628cc1d285d7118a2efc09882eb069a183a0fcc61501ba292c0d5c243045904c60d381cb156e08b4607412b8602292405b805f149e01cc0178a5102561b4446288d70262291c0368d3f0a8a28345108a530682431c4238653256104c602f8a4f146617eca23860e816f01cc02f8219149d02363c582cf0eb5020e0988cb480e729340418a0d00e602345294073949614c452384f30256017c5268083141a293c5198557149202dc46d8ba7099e1b444e285d300e607e44ef40b7949a020c506805f1466293c05b828f0c1d02de0418a0d00be293c279812b149a14c452385571492277c2e986d1041e02dc4618b3f24ea232c56e85410cce0ee41e581ab0ca655cc38b895701a220644cc466780be293c279812b149a020c5068531148e155c52485d30da2083c05b88c3167e18ac38c86038ca617fe7a6860c841f233c3b888c3167e293427980b7146601540958a212b5e0e1410745578c5619a42ee954129121b5425994fe8aa7131463245318a6227dc095805f149a020c5068a33005e293c26789c505ce033c8b381db099224bc52445318256017c5268083141a28cc0178a4f0146288426789c5019e459c03c8bb109922924926841b126513ce2798a508a3312d4a8844f389e62932041ca4d0a32020c4fb420f87f234c41fb86f91faa1e744a1408380be293c51984cf138a12d410788c511ae1914528853114a6020c39f8e35197e2882298c64514a202dc519805f149e133c4e2820f119e1dc44618ab9167e0c8c2a083c71aea2f5c3298e53149249d456586b102ae0ff41458fdf0546277c0ed834d1a0d146652680a3144214644858a508a33028c510805f149e2934017891901060f1c56887fb100a29241ebc3d7180d04864618ab9180e0afc4678771118a2f041be909307f20b7c377844f01ae04842ff44f3921628840518518850b172c637420580be293c5068323153a230c55c8b3f06d107ee71c8cc683af1d9c279408d8e7e1cc4525402f8a3a484429a85330a62294c017808d11862cfc7538a212ba2292a046ca4d0256017c52786d112ca2a740fd8666805f0a14528812b00be293c2998a531d4200bc28e808d0b8e08145068de317ae23a447388ef174e235c3b88553072a075a2a9c6f707ee185415183118d7a155c35f4205850a2944095805f149e14cc52983110a3a150448c8205144256bc75380a3070a407c81088ef13ee118c3b8953107f23f544e284cf02f6143a102c08d24220c442a9805f149e43e418989df040a21322a9c53124220c441b9c603048a01e2046c285025614cc529853124220c4428e808d1bc656bc2a983730c074cd42dcc74106f5154e2998a53050a04ac18892110a3a02346f1831303fe01e228cc64513ed0a16142851913ee028c4858a208a331914142c05f149e14cc529921106221474526828514423a9c05188e913ee20145d38519141a0c8c67381db0cce1b4228cc05f149e3a5ca9889df24d62592142c531242200bc14283738492292a188c02f2422020414b82859e0e292a0ebca3313ee133c10789c4811b017c5278ea1194900be25086ab005e180c529402f850a194c28e808d13be00bc0eb8a4d00be293c2ed83390e2632bc199883329c1075e4ef802f00be293c19c87130ca614740eb8caf12160cca0ebc9df00be293c2e385d90ba6291c52484b50c7a3acc9b593d2805f017c52783390ca614747508caf0bb6174c526802f1491023602f8a4f050a194c28e808d1442552cad788e911de2e9c3b881d714a204ac368838520520fdc30a82a30d3a2ecc52641d78ca6017c527851d011a552c4748ba7100a288405189f70e260a140eb81cf049a0c44506832319ce076c3228519246a178c149925f0cce45120ebc65300be293c28e808d2a9623a45d38c431442028c4fb8a4703ae283486c83411492172c94c41d780be293c05189f722fe1914aa4408d80be293c14286530a3a02345068de306461c7c4748ba703ae171c525855314a24ce433a8a470cd20dca2a9c5c70a3a194c02f8a4f0e3e23bc3b888e9174e1fe42dc8a490cd2552402f8a4f0b420c8c48c857506ee27dca23855c86ef0e5454782bf22f9075e02f917f149d023602f8a4f0e261284329851d0aa63a840958717195e23a45d381d706ee023452486930b96291c8248078811b07f4046867283af16e40eb8a488b7304ac02f8a4f153a293433792108aa70a144198a4a86ef017c5278519006a5522188c64521b21462142c05f149e1c8c2a98a5306220ccc82b94e1050a0ce4197833b13be27dc96689c4850b1c8c18890570e8a293452994e106661b2425086530a3a19d446288c317822cfc82c8a0d05320a14348801113be05a40b68d4f1712486c1bb831306fa1c0c4fb85b905ba16640da8a468ceb293402f8a4f0da225942e3954913be10543198d0886231c8c52986530a3a1c5c4748ba70622017c527874514a204ac36892110cea29242e989df1466133c4e2820f03f307e44fb43118ca6) (ReplayFast.packedGroup 6 0x15ac2d281e51fba06ea115c4c104d608ac6c6817f0952129c16e422b845602c2135c11b09d108ae3cd885d09a9074e4fa831727922e7c04c8d6d01624154061411da95e0f146c74045808a19ec9178eab146d044607c80310006535400b86e300ae077c011955b17ae239c46b8bfb13ea1be41be8111201e04747ed816783a6059a08ec05727760472088c031000628d43a68a3d18f6379c51b40f981f201e2000c6e7057e0c5c5eb94272c02314447488e70002066c3fc881309d2139404d814f080e1d6c3d7831904d6043207cc057049603e445c88fd1a32414c09a81111cc21cd41db95d681f3092c36b8f5f002e015c0ef8df10fe23e5c80895670e1211a423386530e6a008c37380f90a4227e415f83c7062e54bc627935f20e608ac5d440f9802e092c3f887090e6a008c3738f97087e559c8088f5f2746239c40984ed01f2486c89d90e50e7a2ebc3484403894212542b043b7ab862b821d8c141076d05b6987816d218d0e8e0d185b91a4507661258611257e18ec0ec432180623d7c4aa8b3914c617444f1405780ae00c40018321015e27d4afb85388643015c018832100460ec45db800313ba005c37194d52ab60e8c4fa832b1ede23544708b3f0fe61dc42018431034e48bc51e8dd5146d0e8e02b8b050643015c0188003002e1b8c5db842d07ba53541908a3d074623843b8843113ea1b0437f94288863000c51a89dd2ba60e5451b8e8123bd0e8e00180170dc62fec37c86ff13e90c861ee83a306410fae11089f48763015c187c0310533000c51d40578dae2edc02b82990bee202a14cc2992b7a0c3a14ccaf300af1bb40338f5f176e005cafb8057030e246c669830f004629642908079031a28ec2788a6f0e2e23a4473885518861ecc40982a509d2139404e8a6512aa2f7c24284050fa9015eafb86ed00ce1b5c7af8bb700ae3d7c03980790496404492687f105320ec434840578c7622e40ec807904964afc68c924d1e120c2421184c900ae19b21d8c7351cc20c3a1d0c9850eb90db616081090f664caa199c01900360b92187cf5f0e6a1a3216ec977062e0ffc9d7839116650aee07d8a2c856f008c54442b59ec2184430694c309364cd2135c39305bd049e0da8bcd04d60b7409389ae84a710c40774243861e40247cc42198e32151c7fc409981320ad2102c34316e2544ca6e41f997220b1c129800710fd0746a9883e3019e14ec5b941a98bc20adc7e3413781763062095c66b0e6e0db4396410f858a1d6a078c5b10b6e15c420f40c98f0221b205bc877200d028e1e9871c80e701e4036c24b2acd017e78490c70492508202bc4a1238e14fa017c4251089005e15d805700da326400b89f70146288402b802f00da01e402f8a510e7242d45e8914880bf01b402b805f149e005c4fb80a3144200bc03c8a0d057e02dc19786d111862ae44628bc11902292c0d391131f864afa036c05f149e01cc00b89f70146288402b80b7065e1b444618ab9118a2f0434a802f0192283437d89c5021e29444c88c81149602840d3806d0e66570c066818301e2046695f807880db28cc00b89f70192283402f8a4f065e02dc03986d1118a2f040178695014628844618ab900ae043c5288991014a01b45238c81057e2924467877107720f7c1f0903b175633b47c6410f97aa42d47c2930f07722bdc6b28c068193015c039801713ee028c510869507ba043c5288119070e0faa02bc0570192292202bc057141a017c5278a33005e2ebc067860e8193017c527802f016e01cc00b89f701462884519832f0da2232c56e8057141a294c32a860f019e01e45d884c9249a106c5d0831280af294c03982f300ae277c18082051491015e017805f149e005c4fb832f14a60f1c05b80730da2230c55c82bf05fa02ec58d8baf1491005e02f8a4f00e604ac4ef833912ca232c4618add1572005c50680c900ae292409b8a531bc60ec209bc0c900ae04ac00b8073141a292c10581a914a201b46048a468193005c506805f149e04ac4ef833900e6259446787710a82288409b8487127e29441be80c880af015c52541a98a820e94064c7390351015e00b8a0d0256277c05b805f149e00bc02b8a51074a2f544198a53019201e4a56824b1a32194caeb4057802e2834039802f00da291c03c824b175e3aac89190e0802f017c527812b13be0ce40398965118a235c017805714a2121c00b8a21149604641d0820f20ae30c208cc05f149e28cc03989df0672259400b8a4b090e28844658add016e00bc48c8a490232294c86386532b863d6c0e881db06fa16c43638b6a83a30f7478486091a3235fa08cc33912ca230c59f88cb1946231446b86e105de19547c980550e321c5c8ca8d431e41015e02f8a4f0256277c19c807312ca232c651802f0232294c09b83a500ae07e45238219149219549fc861501ba144c11681d118b1086608c812b13be04dc1d2821883f304ac4ef8119026e0e940fc8a490433292c107c0790406092c6b5933483f304ac4ef8119026e0e94529805f149e0ce403989651196328c32a8d030c2a07e45259567266904de510805f149e0ce40398965119e1dc44618b3f0562150452983332b5e04dc35883fc8257083c0e788b300e60c04524812b041e0eac1028a52841f04ac1808a49016e017c5278073148e083c51082190c2a292c1218a0d22fe))) (q (q (ReplayFast.packedGroup 6 0x334c3768f5f12360c843b9407b8112019400380fb00f603f406b8f5f02ce050c51c89c3147a474c5cc89dd23364bea0a1c167011201ec07e80d70286077c00380fb002e1bac03284cd1732272c4e49363137615ac695416780f603f418a8ba91ae1058e40287b30ad64f3206bc03101ae000c9e54143800e17dc03840fd80f602241a280fd000e2ea46b9933f0486034471181d481fb019c00380fb00625354001838516f223843b88ba90db617f4a14407b8286005c1a8808900ca019c0038ecb1ae61b0c03d8b850e6a14dc01894d5000628dc30b80fd0b22069c41341439fae1b0c00380fb00461ba40338351011201945c28bb904421d340ef8e4500f60b1c00b85211b0a239c4078813022223f40b184f109ca10fc0a1861082c73fec51c41438476404c6058362822302ccaff40e38062019427a8d7103be019c00380fb048e0d2c80a8b7881af00c40018067000e03ec8e991ce8113019ca1585eb02ce16ca032c00701f6019c04489f90286278406b8a5b01c6005c37580650062574c52c8b9b14a9019607181630286044406a808906aa019c06b8a5b13c21b3c00380fb13f2295c03282b70e6a335452c40e38286044406a808900ce27e44f080d714b6001c07d80e300463adc41187f91d9d038e0b1814302220354044835500ce0fbc88082f922262962044c00702c60d1403394790286278406b8a5b0562044419b817714ae4f642e88807100a2ddc411808901c60ff20bbc6cf02ee0adc0b18067022203540a1803f068a131a0bbc00701f6058c1a281df058e019ca3c814313c2035c52d8111066e1ba40bb800701f61ba416389e1066e54ba0bbca5720e6500a06bc0671ebe035a0b3cf5f19b9058e6b9800701f6019c0b1802307821ba4088814313c20cdc48e8a5502ce295c2e68d130442296c71082b1192a23a447588ef1886328c3b888c927f21aa41fe8123135e11fc0bb87868443019c7af8c6c82cf019c52a800701f6058c01183c10222050c4f0833702ce4aac4fc837f036a2f141588ee914b5059e08880d52409058e0338a350006058a0a1cba9028600c45e4811101aa0d3c0038067028600c476787f51ebe296c4fc834903be35f401141639e7a00c2088c163022105465dc81de82230544033800701f6278408892ab13f20dfc19582210e6a02bc30a822728f2059c52b8a5911a2385c52a422782a2088439a80671d1908860338111000e4262088c067138e50ac0884217904623a409183fd17222b542f8411182a20444033800702a23d7c62a8a57138e2e1439a8bb9268d01960328eb682cf019c4f081511ebe315400380fb02ce29542ef90050201059e03389f90656001c07d837f25560ac498e416380ce1b0c4e3415180ce035e06b80308287019c06bc003146902be03380072b71019e0338003015e035c4fa8f5900ce000c376842d1f5e4e5c9d040d7815e019c00189150a72035ca5a89c281af019c00380fb085a008c0b1882110060e141e0832d07f2035c85981de81af0cb46e780d7006d02be0338003000e03ec4ee80af13ea10b4011816310423adc51e8b170a7102be03386ed015d019632a8dd680af07fc908404583420992003c007008a3d7c1874045800e0544003804500ae019451d800300621b5c1aa8a590db21cd40b34065800e0c3c022805700ca001c0c386d714b2050c37683211236334c0ef81670a6e27fc15f8b5d13cd059e00b8065008a050c36b800719a6061c02b81df004620742909600808b0114003800300ce296426694688287059c0a1800727a1059e00381518532019a0a1cfff000e0c3c088cf5f012b569c10b406580ca011400195bd0061019602280030062015c0ef8023000e1b5c00b835f0d9e01942788521000227fa032c0450006019c0038a58808b28ec003c007008a01946e18067000610b401189b725ca015c0ef83c71c260c5411389f5057e54ba032c065000e01142168b7d191101960228143000e019c001939f07d50116003806700064b94216804500ca4e84110874719c627d2032c05703be001c216802300ce000c02283c7122a26dc2f68f5913ea2a3c0ed904b0ca6397c38c8a3d11ce235c0324045800e019c0018a37085a008c4db805703be277404a8a39008a28f41e395d3063e343c4fa837d02cd011633487470bca550c2de80450b7d03e63698612812b001c033800325ca10b40118dc326ad0116369904d0c25001e07c80310006044400380951471001e022837d000e03e401880030222356451e8a35002e015c2d08151146e03f40d382eb225a0d9a022c0f90062000c02b81df008a0c7c9e586c313b9011607c80310006001c08880570456054451b8a3903be005c37194d50df223746518d59147a236c62186171e82221465e8a3501fa17244b48915008a0b24165826b078a0bd43c58bdd080200a2135c6f911c21dc46c78af502f205f44d588788457044404ac67b1c55011600b80f900621b8c00194d50df2236c00380570b42054451b856b0f65001e07c8031000604446ac8a3d146a245400b86e329aa015c0ef835f0d9e27d415f8bfb072a0c5ca1988db11ba235446f88e116ca201465187f310f61dc40228a390f3e04740e983b90456147428f87330f1621e432987c70f5a0c6400387b309d60654203875a800f201418b82bf0dc6001c04a87b3200e) (ReplayFast.packedGroup 6 0x194335860d164e2fe2032c63101fa019404786b30c0e397c3b48af880cb000c07e86310c5e1854074808b0102007c3358017025e04cc5438a6914e604ac2b588d500ca2ef2099c133019e14f482686130ed2050e21183e3062504ce00f947d118a235c40b9156825f022c03b412b98ca348451140fd8c5e02043dd86b30d6a03f408ec423086503f63358adb2816004439982490cd903dea1087271a5103a63168c1d0e6e3f8c074812b0cd605041d7826720cd03a631687370cd61c2c7958b7108d6182a071ccbb2b160a5c78340af800642bca558a1881171cfcaef40818c5619ac2ff866b01161ccc9c7862b010203dc2f98598811718ac335860b0a7611a42f98e04810318ac73b40658cd6033c29e842307c61ccc1899421052a19b202cc05901fa016404083dd06e501661ee806501160e8c42380af00b2038c1a184c3218e4f3c001803f211e19dc24f84950c0a10ea071c00307ba019404583a3108e24ac057c0af17b203a477c40af87ba4034261949b218e0d041d180af034208fc0af83b101a2000c07140e980060f7480683470986526c86383a3015e06840b2812f026a038e8a5867708061d42045cf2d01c609e2032c3dd062603a400183dd061a0c5418981db00b2005c0328209034642041bd8ed702d20454863865314f6334ca328f39118a232c46b8add0b6229d40458a5680cb0f74881405987ba019418980591a4601e202cc3dd00ca0c4c02c81a3052a0dc4796405980b20f741bd908121ba3b5a02cc3dd06f604cc03283130c820474a1080590eb1047603280fda8c201e207dc31301d307d403c406580ca01e2071cf2d049e017477c406587ba02bc1228064815f448c840406580060f741d18847015e0454032834301c615740b640e387ba0e8c4238065068602bcac590c7022a068411f801101c6434c7c4840308ea19342ce40e397b24d3c61c4065815e562c863823f07ba0e8c42380e3019603a4032801081c7000c0578115034208fc1ee83a3108e0d742fd8d5d215102be0678077800646d2032c403076256b40898bd8803f307c82b80650502570c1f080e320ae0194ae1816500f2000c82b80650d020a0400b86e30cf6570c1f0801f14d6036c7cb84691a320df453a8a870cd619942e7859d034e067c0e483132899007e03b801f0006005c371905700ca19ec53a8a870cd619942e785750ca6106c057407780ee415c03295c301f605a426440fb8502415c03295c307c2038e90d807880ef0a0482b80652b86448c1258076803f005c371905700ca0a04ae183e1062a038c00f8a1a81c7000c1918a8681af000c3298a87061a0c4c18a92b0815f446ca2b409587ba4bbc044c0030e5a198c399407b80063e9c331911280cb019403c40678d920c8c74840658006005c3718a870502415c36486c70496220c57e901112e2286c30a846d07720c8c032905306fa240c7c48a0500ce29ac9ee94451e8e29d42e5917f0d72230c0d38ab917ea4afa033c28104963c1c57e905712e2019482980170dc640442368f89140a0df424b83df0772220c50d862b01b61994563884513da076c47240658006005c371828120ae220c50d8a8712e20c8c57e824b1e0e125c1ef83b920221b24032862b01b61994563884513da076c55e896480cb000c140909b002e1b8c54383230772185436486c714d64f7403286b30c0e29d42e5917f118a230c5df8ab90b120bec0d381db257d019681a9056806354ac21c86790021008e0018a7a802b0b1c7998c18800f15bc220400380ce008c00b808900f6000c0188735200a30ec6f386d90b8e0d5400b8003006201ec39a80af0c2a02240ef93c5000e03ec3758cd7002a2d7c29b806513ae4c4c2dd406586fe20f448289dd13c615ac77f8163116e55ac2078811115a200c4478f4112bd000e04481df000e03ec1dd86eb002a01ec032800309ea28f44fa855b13b9019e00380fb0046005c375871300f6022466b81df00ca5704018800323ea13d459b88db11c21fe4402877123a627d418b82df023a074a011c089000e3914033807b01f604043618023012a0d4c5798e368047022403d8067000e03ec0ef802302021b0c9b686e91c8a335ca974095802a001c033807b1d3e022401180fb0dd2391466b8065002e14844da88ef0ee2420c32a856b2045022603d8067000e03ec5db81010112000c018801500f6019c00387351bce335477b4089811257dc51c40898b42005403d8007176e463c044873519aa28ea044c07b13ea27741958015000e00c451d8b9b12e900567af8031000601ec0328067000e03ec36789f529aa2de4160801711b61fe4a8082b70e76022406b89c3065a30d400a911881131cec7af80310006001c07d8c350dbe4bdc51b407b812a02241a88d73170a01ec669806500ce001c07d80170286000c0188735004614846da8150812b03f45cc9365012a3d7c06b409581fa0254071801681fb022403d8a6f011201ec669818700ca001c07d80170286000c27880311ebe246c07e8345176e090c19081d5031a402478583b902d64cfc36d83ed004609dc2908331204623a447382cf193622144098b8f09d213940848405090a2ed207ecb9901fa005a0a1c07b147503f603d89e703be001c07d83bb1ae2001c07d81df058e01ec044806515ae200c40388d715ba03f462b803081fb)) (q (ReplayFast.packedGroup 6 0x31c411d4637812e12fa318c4cd044118be20b8b7085e30bb417881cf0485183e1a193711795165e2f18ce1221a07f434283e3192d04d62cc859711ee2afc23a87050a2e04d41bc460983fa553a048c5e11d56109c048436180060d8418f455b8d9214844768716808b0de4957804480fb01f402280688a0b1414056855b097d181e1d28fb117124d3c17682f10682404a302c1670bdb0e1c11345e582d2075400187908b8705f40bc8b3286d70d8c1b589b30b8517260828b328b87042443c42e98912254c643883681c71ce407140958b8617b404a40e385d21cba04ac5e50c2a275c0b48daf01c627ec34a85c913f2032c00b8965118a235c2f089f5091628144ff8bf10cf61c9404a89f28917178424545e593ae05a46d7896516d2038c4fd89d7056205a42ed8daf0b9227e400b89650bca007c50286f509f627d22f2c8cf0ee2232c65187392b320df460a40e382d217244fc80cb0aea175407185e51532231446588d7194617b44eb934d1982120c5848909003e3c5450245ed8602032a071c5c913f2032c4ff8617140a19ec39c90f501c63e9a2f5c0bb019a0bfc8648bfc83cf17842138c5300f1032e06585d682bf107c41b883b0eae079c3b340cb93fe001450080cb13f605a42f28a99118a057c9898017229a17ac4f98cd717dd17ae0af87392081057e0b4815f019627ec4ff80051402281430b801f02d227f42e593131212005c54c859515ce231446584f509f613fc2808bbf11ae328c56e85870dee3d041cb877f10625264209800b09d9032e2df89ff0bda27cc2f58a05003e05a4500837313fa005c0658003153a231446b89f509f63dac637837d0c2a17f603c807328163462065c5ed13e617ac5028169140227f404a80cb153a231446b89f507ba005c7b585f786fa02122f6c5eb140a05a41b9801713ea13ec0af8ca68bd717244fc8a0113fa27fc39c959906fa4e344f9914d13e220f475789d68bcb057c0b445df89f6235c4098d628b3b165c2ce85fb11ed175e4fc85c99dc205a22e1ca010b7f00144ff45bb9e863daa18fca9303aa0c7c11344998bce353222ec6a308ba1aa214dc2e7053654c200ec01d0931011e0248046800f042400342838b9a0a0a020c6e3008111ce32284728b731bb400f8aae8b671bb400f8d408b631bb400f86f88b2b1bb400f8aa48b231bb400f8bfa831f006c0c742138b9236c2023c047042515ee199889c84331b8410c4525878e2d52141c00b0505004e1a6801285ef2c2c17b40658d92019218ec31d0a4907861e981e08ad31b2c5d5455d9b262b122adc01d133d155e87891b68117022c15d43a18dce0e82228c6e708a1151e19791a88a2314442b44545a8fe05b229fd307025514ee1d18c0c8a73006431c447188e2486229bc6e715a914c600d89a689e700744cb44ed8036262a26ad3250045131e8ab81a08987450415b44c18bde170a18bc317132112a600d8b2e893f01f492b449b868241e2243c59503a5097e12f857a88ff18dca534467a25e0752220d2c103a510e6a99816c886f51cc1104433a2be0aea218d2d3025d10b6a2181a088034c5c01143efa3d20ada1f5d10504410ebe85680228747366415b437b952205b21b9ca9502d1009e013801e80b700f42f7805a846b0cbc0af405b83fa2c7c11a805b1a09057e0018daf0676057a065c9ff067626f400183152b860f94065830c86e3281419781a086cf173c2d8435d8dd21c6a0cbc1970ec1000e001945486b7000c4354355800630ca1a9c0031c9d0d4600186dc869f000c55440138006004a1a5c0030d5d0d26001864a868b000ca9c432180061572076c00301d90c3e001843685f3000c94b42f58006430a159c003248d0a66001922c852f000c922429580064582140c00322b109e6001917284ef000c714426b8006468a132c00323b1093e0019174848f000c595424380060d6a11dc00306b908ae0018748844f000c4f5422180062972104c0031261077e001874e83ab000c50c41d380062a020d0c003150d061e001875082db000c51f41698006280a0b3c00313a104be0018a728257000c53440fd80061812074c0031519022e5138cef14490206001800514ba2a1c51f82b70a0602045169501002d02060018a3f14ba0014543801f002e0adc290821f056e148428188e711ae204c37c84e906fa20b2032c4e509d6054c81540058cd601942ff86950102022c07480fd000a04bc0a88211003e005c0b3947d118a230c4678bbf11ae2ae43b881690b962eb40c3812b02da188c5119479141e01041c282c706461fbc1fb879f0565061e045808101d203f4002812f02a2005c0b3947d118a235c0b4856b003e28bc50d8177858e22da0b6c08b010203f4002812f02a2005ca3e88c511ae13d45bc915e82d3295c53a84f52541059e5358a2517c22de40b2c8db02c72e9ca3e4151800605420afc387137904be001808b01d20204534800501fa04bc0018a871b4e007c0018a2d16f22354539856b177a05461c391b4825f019433585fe800b19ac002812e82673ce46ff412f800603f4074808b0102007c33594210e6604bc211940b07c638a409985c729aa0544404915e82a3000c39541338cd604bc0328133209a0184233959c826719ac032860a825f000c3358065011601e4808812f0a7a033c8da412fa8421ccc776853c81fb) (ReplayFast.packedGroup 6 0x892157c7150caa492436888c3167e1b9c8ca85370f161f3c43c87c5157223145df8ba70422133c10b8699055e1a1c469954682ef00e400b86e701ce1b444618b3f041e05dc0eb8653203a198a0ebc42723fd05de01c820f002e1b9c07386d111862ae459f8177245627ec508851d078e0f5a0bbc0390602083c213805701ce1b444618b3f002e1b9c8ca92490a6e1e1c42488790f5a0d7c4658b77194623144098b49177e15040bb86530e2e1c641e385151416243426c41778b8a076c369860d20ce184c30a8117087e555c229823f082213e486a405782ee121c19c833b00ad05de5338a8501ce1b440eb88c304de1b0459f8b91145609bc36888c511862cfc55c87190ca60c74538856b02ee18242b586d111862cfc38c8661119e1dc44628bbf147a24b43768879105636f479488b714020b3c3ab840f210e162c7ea81a70c4e113c5b88fed088105de5158177142d0c76213868b00f2308c50b41d78072005c37380e70da2075c4618529167e087a0ebc1d70072005c3738a670da232bc46288cb118614ac5df8add167e1c641dc9077243e0f24303878b14021f3c41c831d14e215ac5ef8fe9116e316c650826a863b109c33191fe83af299c51e892d0072194c28986d1063a231446588c3177e2ddc59f860903ae29c4220838713d24bc41a18a010e0b06d43f541d78072194c2898a670b42083c18081d7140227a40da8e3e8a27171c5e780e8863b285c90f8a67147a150436888cb1186233c56e8b3f15721dc4304831d14e2198403787870fde1ee428984cf0e06060402492888e070ff47f783f88a270a2c74981e501761b245ee8fe108361474264431d8072168400b820f03ae1b9c18e8a00809b1e1c2c7804d0a25072e0e5822c8dcb0aa46ce8393009d1b7e1d2813123cd1b5e2f781fd1a991a8619b81668cb702bc967831e8afb09ac02586de852b0cb414a832b0afa059a027c45d009d163e43c87870efa26bc2088cbc8afb016c11344558dce197432d86770f0e1eb4289841109f2115418c84be8adf08245df8bc1105e45744579259069d07c619581b5118a232c4178b7703e2558226ccbbf1782151c5a485d50b42005c92488790ece1e2c41d842108121b2c4578e2f22ba02943be857d09f212fa204cb49177e22dc087840f0812162c26c949084d706640f64127953223145e08bbf0f0e049c66390030dae38e211fc9dd245e5582112c5d5153223144658bbf1692328caab8513082213e42c78d7b097d00e601c802300fb29fc03e80e7047e27fc1128a28847f45ec180916c844b0cbc845407d94ca01f4073c0e9016b0c041ad407da1e228a48d6807d11862cfc55c8c9524aa194c213830100f2279c61183390d16285202bc9cf070e27a2022c8c30ca6409a01cca7f008a00e40748023147627fc19786d11196230c56e8b3f157229e45328a6f11920da420d8a15099e273406780791762493402b4039884e0c041ad80b5004628ec4ff8dff1b5e23144658bbf1782328c5bb8a7914ca279c30d8619056206d4ab0822503b600e42e286531e42129421a840b0b163ef42b7856d0a7102d61ad8a79004637fc6d78a3b118a2efc5e08a6513fe279c5b78547179a06d44d2840f0d9615bc29c82e0808b0e940228615047d0116022917b01d229e40118cd30a8228ec5328a6f00fa23144658bbf19462b742c386a111923d04208883480fb28ec368826b18821002022c3a50dca33f40228cb505d602d407391c11762489c03c40458dca33f41d2804500fa044a372c3a5047f08fc03c451390921b920d5c3a501ba06ac15a41c580f21c3c1168513038a3162214c42923fd1a9e3738b3f15722e448ca85370d4e2d5a107c3a5041e414403c824b29f51bfe1918ce6841f0e9410746638cfe19f4331801116ce08ec0688ac28df71c6437cc6e7002d013e02786a88de30ce419d832313c627241c38a1084df1ba413746e5935e114e25584528dc727741c389c28c1314dc00b429f8bc6443401a829f0c111b8603c803504060c2c67f423f8e1e08b4289823e8dbf12ac7904607aa62181a185c30b019e08ea36ed40b0d0a34e236dcdbb0ad11b660d3937c821f0b0c08746a38dd604249c143bd877a3bc2314c1950ea600343ab82b1113e2b24351845d0c5114be4b48adf0f3d0326064852e8daf0e4c4d746d5944a3b242e589db0602289a367c41b05111b1e5eb8a0e8d870cec95d405b868e016a260c35b098203a2360ca85078228aa35ed1d514551ad604395c32a51163e572858e847f08fca098069022513ae36484ea83bb298452a8a0f13c2288c0ee89a88d670ce44f746af8dce1484657445b8a4621e21e1c3c308b5152619788cf0ee22e7c2a4446b83aa0aec1a89024889b11ac22646aba2aa068234ec2470c191a4e27d8f6687a70f4c33081eb0e411a0e12486830c191a36a1092df1eed19e66fd875a8cef19744bd4675800a008a0fbc1f71ad519be2b586551b9919b63c5883f09ad19ae3aa89ae8ba317442e782268ccf42845424665803e068453a8a8306e22e92331d20f0cc5015e18984c900ae01e2331d3cf061918e62fd83e399c201e2122c3e3216907fe03c824523b607fc71680cf0c71193639f8853291e0f8c8a1464b8a6a158231dc07f1762033c28c41bf9df625ba030c8db11aa06fc3d9405d80c2017428d46399c1e))))) (q (q (q (ReplayFast.packedGroup 6 0x33c183807904460bb208bc0570256074c15b80390532075408b826f05760d44090812f0ad636cc70e412186a20aec15b826f03aa048438c8c4f11d2076c4028137055d0486213835105760adc13781d503a61504329865d04b20c040ed86d3044e314467380170562147440284c9042e3c1c06a95a4822f015c0ea8299025605b40e982b7041200e407380170dce045c38c88e911ce23ac47788851886204c6518771024204bc2b5921307a623245ed8d1b0f66245c16a8047057e0524098852b09ca13a4109840501fe19ac2c341318ad61e1c0af87c3081e0cfa090c05705320adc01c80170dce039c0e9812b03aa045c38c88ef0ee223a440287f902da08242a08301041e089c0b481b5131e0afc7178b57063614a42958986822f0adc3298655025e0c041078259044e05a40ed82b1036a4da45ab4057822e015c01c86f106720cec19181cb044a005c09086b3070e2752090c6e304d607c42b580e70a821954090826f04aa325447488e711d623bc4428c430f66204c6518771175a04c212ac9db070e2702090c26b002e1b9c09042258d860e1c6d741218c0e04841dc8cf907b21c6490888e909922214184825483e307c44e541cb822e0c8c19c80390de20c5402b80e70a822874001831f1416243432d830111fa284c00b86550ad61b9c06e94e3141223a447388eb11de221462187b31026328c3b8813191922f6c16782d5008e04260a481310a56042427441498dce14a424284e482630b3c1668cc702be0aa4202804f020a13aa06ec3a501ba072c17541178072039c36881170292290c536830f04d629dc0988355002e076c462856b14621bac45b94cb05ce4aca098c14900720c3c1358a77022e28c45368a4300ae039c00b86eb0cb215ac51889390da2230c462854102623ca445b8a07059e08940a284cf13aa54c414d83ec84d7075c13a826a861f045c0a48a3114da00e407386d111862ae44628a1d058e306467380bb03b60abc53b856b17de005a157cbaf04b209d633f921084b3109c2e24149822e00e402b814901ce1b444618b3f04de232c56e8259192a1c5c934851d04d6539420d84c9019e44f2135c1d70b262eba12cc0e70da2230c59f826f232a2e9c2a086530caa075c74191ed002e133c10b89cb056207c61c389e4829309bc07386d111862cfc7228d8529c614741378bbb01ce1b444618b3f157223145d38149144e3a0c50982c707aa05de26781f88293194c13791950a82109c1808baf0b8a02ec00b81db1fbe282c4ec82b1099e085a08bc05702ee290c0f8811702920d540ed92b3019e2ec498a831284ab181c36f812105ce0f6407e803f0d220926256843a829329dc5368a431272005c07386d1119e1dc44658b77194623145e08bbf0a82194c32b86590242281c09886c91c5e01340a489ef0562268c4d2814b014a02ac58c4149870e4aca098c6590ad624e436888cf0ee223142a088b7105e0b1411284cf13aa0e1c4f782b113460b640a541218c0e0c3c1ec9210822f05dc53681f114ee15ac01c8a431272039c36888c31572232c56e8ca3118a2f045df80570a8228744b4811706aa1dcc68d804713de04c43648149140e38bc12a804f009a0a8c0a283c505fa048405d80c1176213cc4b180110b16185412481a704ea08b438742558da2232c56e8bdf1a36328c4628bc116923d0420e86150c3214e447c82df0b0a0df469284be8293290c5df83a504a904c64f788c5177e15ac45b82bf099e281c4ea83a50262517a08bc17714da00e407386d111962b7402b81f114ee28744b48a431272005c467877111862ae465188c5177e1504329865702921b2408b804d078a52bc377806705fa0ff412c81e901821a642799086822f045c47e85fe82931b444658add12d215ac49c88cf0ee223142a088b7122e0afc1648a07044a0f1413589ef05620a2c0a483fc84d70e944628bbf04ab04c412a82ea844b195c4658ca3118a204c5a48bbf15920324026875709fa103c274811b097d07c60bb8a6d148600e407386d111962ddc02b8427041e0c0450389ef036a55840ed85c506b247049594177802e039c36888c3167e232c56e80570a821b9c9248537232a1e2c41c8177044a07c451b8a63267a2eec07883b903b60c4c067927083e30bcc36888c5177e2eb44618b3f0dce465492485370f0e21243c587cf11962b74651854107ae1c641dc860704d60abc17987cf03e21b42135c6d1118a2efc5d6878b10721f3c4658add173a28e44fa83671192049c62d8c5f04d50f5e36888c5177e2eb492488c3167e1b9c8ca85370f1621e4414835f1196328c4098b490a82194c32a8e8307ae115402584fd09d2139408d84470813103c25f43d785e61b443e7851d061e07c64fe81f113ca0c761c392c4861f181c1ed83d900222ec42568423019e0c1c25181c107660c3a112c6d111862ae459f822514220da453142258da2230c59f86e71fc223145df8bad232a492429b878710921e2c3e788cb15ba328c1128719078e487450582af8ad62f6c026857d116d089636888c5177e2eb492488c3167e1b9c8ca85370f1620e443c88cf0ee22ae45e086551d061c542108a13044a27f415f882f081238bc6038b570d4e22bc05e8986844b1c5432a86d1118a2efc5d688c3167e1b9c8ca92490a6e1e1c4678771055e27941588123135e) (q (ReplayFast.packedGroup 6 0x6963738b3f15720214a71907105f616b42d485a705ed05ae007804d024318b4334860d01e71d147f186252301021659f8ab90a6e0212026c04d14fd0376521800f0e8a133c25a860113aa21f401e8013087a10643ed80dc809b285400780f3009a18f4090801d21e239143a2803919ae05ac36885c702ee313ca7188e90ff21ecc2d2859928f6289a0bbc65307e105ae4629323178217d42cc8a291c0227fa079ca150242005c00e803919ae000c66990f11c8a03cc2a286d1099e031436a88b70f2e4fcc1bf880311ce1fd4294852b05be538c052887e81e743c407988c482430074722800f14fe1d14090863d0bba056655f8c8e8243191450a8cd7000643c409086d10b8e05ac5e086d10b8e43c40ac84cf116e1fdc0bb89c9084e4704a0041778af21354514416b99ae000c40188e705f61c04a714159946e26a418089dc8243335c00185a121e21a544618b3f15720f5404240f3a90622da06eccf50c85031682189fa810b3de4452407f8cd218b43a28fa9283208b438890930966550c2f481a4809b191400140398c8a003a00ec90b001f007401c807f03c6008c319800f02ee093c02691c700f201cc9268084801f003c0e2407f8072074c15b801d0532075403f812f0caa03140b48003057e2c6c11385fb004618cc37d937d039a23a40d3837d1ab5031601c81d3056e01fc09786550532007406286330df606ac47482bb00e2201417a85fb044d031601c802280ff00740e5816b00fd00e600e86ed0072056407981e30242036c00b81c5231e36bc9a080c5127229dc4f78a312996281c84285cf05620dfc37587e51f16231446580ad014a15cc2b88bc1101e328c2bd87570d462b2422e40c59b5e150413782330b9e19542498bbb2492232c4618ca3167e499c06289db079211441588f2110920372119ca27018a27f20e2c1e3040a01e40e2862f289d0486079803922f203cc0ac8039003a078c119820524d629fc0908274840b08145e58647082e513a13ad0f123da279492a833916822592119ca85145627a4538917b192a0ce45a0849281e7056401c801d001e03cc0bbc6330c7103ce14f8a7f044605dc0794223870e1b0a0bbca79024343c48d68bba81e745ec87891ed144e27f42188c9502420dfc16088e9019e0d1c01e876b01e500ce01e803282b3007401c815902d6391403880170b8e17ec18f86d1118a230c59f8ab923224c7c13794e306622eec741852b142605dc513416b8c663aac2f082e30cfa4df420b844b2399056601c8e45003a15d403f816b0422056453f800319ae43c48bd871911d2239c3fc8ba7101e1b441b98a791776284c5138c4f18020dfc6c0416b9c8a29fc18f90f122f61c644748805174e4c7c249816a82b3007403f803921e23914a4580af14fe04868bd871911d22e9c368837b099e11045dd89ca80ff3aac2f084270b8250143ac807f1762034c3248b01045a06142014039803a05643198039035601348e38085227601cc34840858242021484983a9082e01d4089921a82d7279490e8b4312c9057e90f8a1713d244945384159803a088c0ac815f1b5d0566111801d02d6005c0f1823314fe45ec3738a7914de2a742e78bbb119632bc92483b902b22b7413a81db06160c4a13ac0f110760f243b34233844600740b5801703c608cc5218a8514ee27bc3338a9d1196328c9fc8615299e4aca119c3a50dce29e45378bbb077254c45c4934f1f8d088e00e816b002e078c45183870d8629fc10882f322f629e43738a6f153a173c5dd88cb24920f2c1e48add0ece20ec0788cc70016066c20f85ae83c71784610416b803a072c0f1800302d60c7a0f1ca7f14f2072c5378a9d11862cfc55c83691429073638781cd0b31072e00e82e3082e424c0e5416b874a17eca4581cf05e24d3c5c48379255e2c4c5c988c125ae0044119816b099210ac8548d470b3d072e2f0842706024d549a4400f8bf6464c0e79373027a4ddc580800e82bf0c541d28ea505d5048631985fb1a12105208bc5fb0db1037622e84aa80af0aec038948b0bc20bd4113404d8c6654a4306822d0b3a4be469a4039803a18cc0d585e129764df420b9093082a23dc15a401d8a8200e4073805704120adc0e9816d0256007406e82f304d604bc32a856b021205a400b81210dce0aec64a88e911d6221462187b319462f6c0ed804705ce1a840264109865a0cac30240dd803a0c5402b812b03a60adc01c8003063e196c18088fd025e005c06e86550ad61b9c1a88db329c5007602b812b02da074c15b82090072039c2a0811705e609ac09786550ad6007413782bb192a23a447388eb110a310c65188c917b6106c0ed8047002e36f43d9816905ce013410882b101fa00fc68886a8809b0b3c32a8c9511d2310c5ed88c911de1dc44758ca311ce204c44282d502110076095826b025e15ac0b681d30412039c2a080170dce04840b4801d0f6619bc3cb88ad11d214a429588810fea4654717804c803b1b9c2b586550a820b0c0af81e3003a06d4443415f858a0b0c37382f304121504113838702ce02ac0af8bdb111e2b746218bbf169223ac4568537130a4654026834f09fa10220afc2c50586195409b88e911ce23ac477888510aa310c4098ca30ee231dc46482d5029212fc3728cc70a56084a09bc6e70a6e26148ca8cc682430e9430382f91762) (ReplayFast.packedGroup 6 0x694461415582aa088415b816d025607540b48bed0a4213c437388e727e6058e40982471cde13920aaccfb0dce05548e18e2717ae23a45d3811b0a89055600186950a4228d452a8a0f13f20afc0aa8e27023505561e386e7118a230c45b856b010901d600b8015001e01d411082b702da075415d852109e21b9c5f683a511ce204c4204075801e10cc0078cfb00ea005400b800f041e03cc0b188e8823745fc2658a550b96295a079c6e7004e132c3634075801e33ec00a82d3002e003c37385210a5214ac48e8a3514aa283c19183c7041e295c2e5856b0da20f4c46288c3119e21e43c58bbf122e22dc55c87710f8a1e94014840f25b6421c2c580c31faa40f47ef40478be601c201cc32b0bd9001e51a8a0b147215141e38323118a230c4678b3f15721dc450f92690dd226046748df71f0e12340fc8787000d009e51a8bed1415001e0bf87e90e050006007835303be005401c822102da001c319824d16461c240b484ef004e0d7c00b90930a42133457584750002059c7cb8075070e0752013c015001e077c003824d00723abc12740078072001c09780f302da074c007822104120d4c09580e9004e005c37384f10e2e19bc47488e711d6156c04e888510aa310c109881319462f6c46484bf09ca377402381990292046c202893c800f005400381218c660242003c00f06a61be4013812111ce204c47487f902aa00e40038169025605b40e9800f0442005400b84f109ca10fc14a830106b6089c15881b5128a087415d807903b6076207cc6f90e2d009e0078039044201fc1a9400781e600e4095816d03a6003c1108209002a077c1a98f2b004e005c277852101f2239c40984e909ca18c40b3820f06020aec113802b1e1e07541a8846b0c36001c18f81e081f3003c01c822106a6005400b8521170e083c15d40f38072074c00783530ca61954079812111ce204c0078353002a00e409786f902da088400b84f109ca10fc213825917fe075c07c4121801e0d4c01c86f901e6005401c800f06a604841e0821f05750486007871b06a503ce110807f8a42005a02dc6d304b100e600781df002a016c06e86532672171c12682350da2230c59f8633164600e41a980c700fd0376319870916460504306860b04ce2bac031407f9c423254511909315d60c9202dc03901d2003c1a9805b046a01fc06e800f06a600e402d823500fe132c741407f81d21b444628bbf175a230c59f88cb15ba28d452d8acd14ae388452a89f9232a20bc2b5911d17761f6438b8c7707960f1c4ab858f026e02b44d1405b807203a400a800f03be0d4c013801700b6148426884cb1d0628dc51c89c3295a1abc5058315019e067202dc00f03be0054013803906a6388400e88c3167e325438c8a2307720f1c3038a0e8073005400781df0072178499c40398072016c03f88e9174e132c51b8439153226a48bf831513ba1b5c505407f8072132c01c8015001e0d4c21c807f24d2083c06ec235018f1abc00b407f887228dc02d807f1416194c0eb407f8ca60c8c8bf88cb11862ddc55c8015001e0d4c21382590d162ffc0ed8a1f041e08fa02dd2d10073005400781df06a600e4319824d16464ce438489f90bc6031c51188bd212500e60078353159a28d402d88c3167e00e438c83b9078e283c2678b67138d016e52d8a550baa28d426789a922fe271c4f0805b141d00e632981d7001e296c1a9865314aa175400a8a0f078e45fc19188c3157200e4026c1db04b100e6007943f041e505a00ac0150045007652b843722fe0564507815113c100568cf800f801e005401c82b702da01340798645025605a4090812f0ad6007415d826f05820dfc3e086cd044e1ffc1c3895d02cd01360118039802a003c01c864501e601345368a43140e133c8b3801d13aa29dc5188017070e1bac3e089ee809b003c00a8039009a01fc26780f30c8a05dc09980dd04220cbc36881f1070e172c4e44177801e005401c804d00fe007400b826f099e03cc322862d0e8a1a5446288cb1186233c5d38bc1101e2b7459f87710a6e042c93a898510f21f840d5832f03960f040bb41cb97822ca45df826f099e28942e5856b04aa22dc0da81c5a4b225820d5c26f0a8227cc93383c1044a12d43298671042d037606280dc82ef0b041bf8d691801042e8f68a2713fa229438c827f255901fe007812100710136079864513ea0cbc51b804d14722e742e586d1118a242c6de8a1e809b03cc51b864513ea01fcaa08e07143d00e653f800f0e8a013431e80150216242c01c81770356171c25a83f10d8a56c41498011242218ea0d5d2430da2088c6ff415986723972085c5dd0e8a18f40ac404d803a013400a800f007228ec0858f39099e05ac2e5828f139105ae14789ca8217334c06e88c513fe36f451440dd8266088c368404d802a459c0074015801e013415b829901ba03cc0ea864502d20afc001816d02560484097856b12160aec137837f002e1ecc366956b002a14b41b688110ffe07ac13c83631996042c0618e7316221e9a06ec023009b003c026864502d6005c07981ab14ee281c536890b14621bac3e080dd13dd03ce322862d0e8a242c59180f319ea37c20d5c00f02d6005c373804d0c8a000c31687450d2a242c7228cd7035606945088a130ad61e5a0d5c003103e230ca3286d1018a1b5495682a31765))) (q (q (ReplayFast.packedGroup 6 0x20c2c7847b0a3e502c2fb82df014a258c30c89af0f560afc57682df035e0c6429c844509cd020e5e082bf1c5e005c0a295c3010618542ff4083857e2efc5838cbd12c6259c0608107013d019e0e9812b0412326414a8301084e0754113835b057e06d415880670fae08740ed88450045019e0da8bbf16922f044d2850513620b848ae877b097a1942022cc77168a0112007c0090002001c04a8235001e01dc0a88303019e326479c86d1118a232c5df8bc116ee2eb404d84cb146e48bc4ee8a3d1802558421981db1991015e0028a3a801f001c00482350002025400b8057000a01dc8e182bf001e132c1b78a5514b62a6446288c3116e2ae42b5808714ad003e002843922fe230c55c8235012a0afc03b808714721e7c5ce88c5178228f451b88cd10f628d448a92db002e003c45b806701ee020c0be83930d720b7c0d380f50a3e129c2a840f58f161e945c580f5200d03de8bf88cf0ee2233443d88c31572005c0a2852302f20f1460295c30aa2301c34d80bb1676106c29e4083a2fe230c55c82bf0f3e23145e08a3d177e151c4658add194628d448a80830c322b9c7a09087034e1e2c2068839083e16d407ac1db0231020e44a88cd10f6232c651877d023a2b242a880830d51019e8bf88c517822efc2a388cf0ee2232c56e88cd1186005c22f84e109be136c2a6854b09ee1df43bf80f5028a0f14602815b2b86019c15180bb03b614f4211940b0542004207ac83105ba2b242478fe9083a076c209858b034e0462043c67b084e17ac29e408387e60fd42a440578012467a022c1b707222bb2004c07100021ce40048533216a577470583b700f2058428891810ac6112c11680510481002600480010e72011429990b52bba31140c58dab07ce05845ac404580021ce448590b52bba0554836940b00f2125414894d11c6a061411680510226504a007cb9d17de287a004c0010e72038c0bb91690a66577439e8bae800f000400b82d3000e00242ba83ab00ee0354a458083044e04bc10281d506c2079407b80050c66074c02285d105620aec02b88f30dd6201c1c0935916ee15cc616821d007606f43e287768013000407a80070256000400b816d04120b4c0ea80f7000a04040e9822109e2003c09780e90ad6021c15d83510dd60eec9ac87970f6a1e543d9888110e6207c3db8add102225a408886190c3605fc68d8bdf0322002420e84050262148c27241918dd60ba20bfc6570d321a5c2e1855107f626cc08e41118ad61bac3d988110f2a2b743cb88a911023bfc2c48f4108220dac739825103224b2a043c00f0002021c07b400f800203dc0808077000a003c33d84270602096449b853d0da612441d99067086a03ac08841778e721b7407141638e6e1eea0aad30f15b504d68b4844a823b147c22d40f78046001e000800701eb01c40e8807680e3000439c90b521fa091462283e5095a08f2003c001000e040403b91c301ea522c0418633008a10cc03883bb058e171c099917f09961ea446140f58002001c08091c30646001403b813501d245fc46188cf15721dc407b843307760b1c60c80bb01ea4f64265813281eb0d3401e80f502e601e485183f881ef04d40008007010f040403b8005074a021cae190ab01ee418403c801120a62bf422486b50d1212448b180fd023904d60008007000a04048e1867b001e0964289843303b645fc55d86fe82031ce46ec40078202001a099ca391d262772080c0010756467a041c2e3082e2dc40d44007a33e000439c8645117e14cc85a95dd188a519c239800704e609c40c583e718b247046d5404786821592022c3a50bf9005633d94a10c1a1b4c3a5400f874a021cae190ab01ee4184008800f11fa17f2007c3a51ad601e40cf808320a5001e45f8739074a1c341168269212e3ec2000c00f000200543168017000e01140998221056e05b40b48521099a059c0678e27070e04bc080822705760cac09a8047025504d610481b5026a23a447388850fd504d62e681b50dce344c29b871b130a0e8422883b90ade1dd418987d700762162099c045000e005c00080150c5a003c67d81511c4e04042198133008f17cc09a804682671b9c03b80cf02a24b6c11a8f390266231446588c3177e2ddc59f8bad0a6e026c2908b5b09961abc9ca83b913ea28dc4ee8a390cbe1e2c189877903b600ec88f409b977e28d44fc8a5513c21c1452b40479a6a18fc8494045800e005c00080150c5a003c0228221056e1484373807705ce54c40ed83b91c4e0e1c0978bcb044e081438d81a3025623a434e860d0b9a310c6094045801e33ec003800f008a0ce40a891a4808b001c00a8001001e01dc0a88343019e54c4173916725e23e64a7482050866068ca3280451e0d001e00b800f008e000c003820904420adc0b681d502d214842788bed0dce0afc266942727e6239c626819b1026139427484070136053c3af80758f4e030a003c00f19f6011c0018015000e005c000862d001e470c2eb80910be60f1c15f80750996295c74983e313c101d615f8a35147231341f1923c808f01d40008015000e0d7c0234075802a001c000862d001e10cc8328f4d0569001e00b8001002a18b4007815500ea1bac0038221056e05b409581d50a4213c46338db502c6239a003d24119f6001c08dc3232385001e1af86952386389c16380070236) (ReplayFast.packedGroup 6 0x26940f74083800209ac53e4025846a00040124045803e0392012ca050042280404d85948043000401280210102008a018ce270045009611a8001003e00840128a3513ea28dc52080311486005c002952d09ea13141428a388063000400f8a41146a24540228a390b961b4446288cb1186235c56e8b3f166a16cc7e888b51555009601091530002007c0108e550996297c1ca802514c2005ca9684fb14ae172c5b540258002132c48e8a5f01062784180815114ae470c2b582bf004a00da010c021000600c40b4832b065a089c147816680cf000400f81a11ce21632010c0310cea019c018812b025e15ac0b680210002007c0b481a1052e00945ba82de804b007c25d80928043000400f8067006205b40b4812b034208241628025014e103c20884bd0afe160c14b86f717c60082053c03100ce04bc09580250b9a089c0b482bf03aa029c1c38001003e05b40b481a102ce02ac14b86f711b6215408340a7825e173411382bf03aa16041c3800102da06840b3809b015634345a584be804b05a416282c302da08242a08101081e1d5442d802501aa135a012c01f000204bc15b8103041205b4207810f0fda12e425e82c503421a540b380a7036a06dc16b80250dfa23840bd877104f9029e16282c3160e222c3ff82e5014e0e6c279410380020b0c162816d097212f40d086230b0a13cc1ce82e50ff2040a083c09b097d04060b4816d02020adc000816d0342026c25f88550207236c7b74101803e00040d084bb05b60b6478b8fc081eb142c55140e3803e0e7428680ad277d026e27d801680af007c3308286806300c44fa806701c628dc51c809b00ae290a04dc5cb0da2230c59f88cb15ba231400b8001003e29047fe891511ae2cd493d88710135038e19789f4810f007c1ce8b6b02521f92018c001010e001425a873f099e14cc3dd8eeb0ace017432789cd21fa060c97a803121ce0042060c00514f9021e00080c114d629b40338a631242021c07a8f39099e27240718803051e243c50840f791ae037207ac32f0da22314071c8d7000229ac06ec801002d030600f808700ce12d406080d501ba03d42e38f390b96176401e816b14ee2494071843d14261fe42058c81062e16042bc941a81eb019c04380c101ba0cbc07a8a770ad6007c36888c5177e235c4178b3500a622dc15f82c5143a13cc1c38f2f0b1503d600f832f00ce1b4446288cb11862e9c5df88d715ba2cfc5d68b35010602e4071c0d513ca05ac5688a1281bb00045458a75003e15ac2e5832f0da2231446588c3177e20bc56e8b3f116e007c2b587d90c120afc06282110d9e21f2062c0010ad624d44f691ab038903060438067256602dc06085cb25890306361801f0da2231446588c3174e2efc46b8add167e2eb459a84cf139602e62b587d924f6256a05bc00124f9021e000801f13f6281c03380c513fa28144848087000627c436883d3118a230c46b927b167e005c7b5904504c2015404dc4510ef5021e00089fd018a4c4c50389fb1212281493b8017070e089400f84fb0da20d5c46288cb1186188c46b8add167e1f6429b80551555020e00f85d9036a1a944628bbf11ae2f044178b3500a63e948ae877b09e61942033c06700e347042f3867321c5019e7138023008a389c8d34051800229f200fc001003d01167138a3a801f0a6c46382e6801305bc50440078bde2f3a000c009001e00040228c8d18360504003851702c633d2022c00f0002011402880771932033c1c380670c66020a033c023008a003c0008071229a18cc033807702a2033c041c09f0286108c6bf81a3033e18442348e9c80e3467c028c071008b003c0008007012a01440e981d50106021c15d837f004618cc022812f107a18e41134087800201dc003800f0136008a041c00f000e000439c9599010e33d4041802300a3001c001800f0002025400b80b719ae01448e1843307760dfc8cf80450172132c1bd8133022e1ae205cc37f0dd60eec52d8a35086e007452b87e50d72231446188cf1f1602945e08ab90ee21b6a028c0b7001e001c00087392b3233d404180b700a2000439c90b52bba062c6d54051801e000439c959901c6122c58080510272158c2f0849c816f001c0078001010e01dc8cf809b8c661a0ca108079202201cc2fe95c328160e9c1d480cd2436532405c84c90312094a043c00f00021ce49c640838c660374431959a80cf003c00380010c6619ec2cb8e0c808b0484007c001000e00240078675044205b42668077025602540e9806701d2020c3eb8045070e033c113832b036a0ac410e802303b6050c04f404590ea2084097856b002e13c4104809503aa000c15f804502fa02b41c98e2f07fe1fd43fe8797169a1e3c25f84e30206103c2a8869f0d362092022c045057e14bc455888f10ea200c00b84f10412026c44a80870a3e195c2a88bdf0d52008c1f9841b05fa02ec04fc53d25be132204dc2bf111e21d4410880309e2148c0bc83c5180a154417e869b0d3e053c0608bdf104a258c20288810fe6139a043c4f10b1e225443c87870f162224442877d135e1e945a6841108ca12fc22180a5171602da041c12f044205b403b8209012a2efc04183870e0a089a041c12f012a15ac0b680170412075400182bf116e008c37582bb002e15ac04a82bf116e1bac5e08e2f0a5e2efc63b881309e2)) (q (ReplayFast.packedGroup 6 0x19842f842fd944e05644ed42b385fa008415980230c56024217ec2b300420c0c18082fd14b10c0e17b82b30042005c67d8eab0122194c56742fd961e23dc70a42b381020acc01085750d2a0bf41818a5713f204cc4f083950ba6026c12e43038d2a00842ba82b309960bf2109c25704250bf64fa8141122a28d451c89dd072a05642e988c5119e097446b87710a12141c2a6819d1fe62cb2159c2b30103020401142b399f6086452b89f9123a04cc0a88525141d0866265815113ea050448a8a39072a282c1e3846f056608642d3825c85f3050408f8a1e85ef132c0a042ed8a560d72085c15302e903b670590ab28164b7c076401f803e042a042c01f0109018600f806085d3007c1e942e5803e1a4a0dfc01f037d0006000866485c3007c33c405d8002017216ec0010d55077600f81dc85b7007c43842d9803e16ea16bc01f0bbd0b560008370858b00049f540818002020202cc00100b10226000808880f7000403d4217803e085a15ac001076107e600f81f88567007c2a142af803e153a155c00127b90aa600f8356854f007c68742a1803e3ca214fc01f18dd0a5600f84888527007c5dd4291803e363a143c01f15950a1600f87d88503007c689427f803e49d213ec001264d09e60008d9a84ef007c5b24275803e4652139c00127c909c6000834a84af000412b426f803e3c0a134c0010691099e000834484c7007c4cc425d803e2daa12ac0011f75094e00f94e284a3007c7c940ed800203b2127c01f277d09360009440848f007ca194245803e313a120c001085908fe00091c4847b00049db423380024cea116c00122dd08ae00093a0844b0004964422380024ae210fc01f2605087600f8c3e842700041594053803e014a107c00121610816000870683e3000414041ef8002451a0f6c00104ed078600f8cae83bf00048d941d9803e456a0ebc001235d073600091508397007c45241c5803e3e8a0dec01f1f0106de00f8f8a836b007c7b34055803e01520d8c01f1f8906be00f89428357007c48941a9803e245a0d1c01f07a9068600f8d9e833f007c78a419d803e2ab20cdc01f1721066600f87b28323007c3cb418b803e22da0c4c0010a35061e00f8bd682ff007c5c1417d800224d20bcc001045505de00f84e882eb007c272416f803e0d920b1c0011435056e00081a0829f0004502414b8002061a0a1c00113a505060008a40827300045414137800229d2099c00114bd04c60008a8a824f007c1b1412180020ed208ec00114d5046600f86f4822f007c37b4111800227b2083c001145d040e31182a68203052c2aa40ff932a037c87740c18002030202bc01f0b961b444618b3f11962b7402b88c524f615ac5df88d701ee233c3b880ff0d620f2c61f83cf0e0503fe00f85cb0ad61f6402b804500de0e643f792a916d503de00f86230dee09742c440e7803e172c36888c3167e232c56e88c501ce0e3c87540e7803e235c95285cb0ad61f6493d8aab11363d8a06bc01f0da2230c59f84510ef60e6487540c5803e187427f8c6e8173283c1e3825a81632cfc00f83c717ae1c645c8815710fd020e1e38376804b131430a86690c1a179c25a80250d7e1adc1314049809206c415589b105ca0ffc162818120d202c2012c4b50bce1aea010c021004a04ac0b481d3010603a406280030002007c0d0816d002e13ec095812f0c2e1bd446d888518c202e2062c1d30002007c0d0816d002e13ec097856b0c2e05a47e286f5081e236c46e88e1110a310c6518b8d035e259c14b8be91f5a0b147a08963069e05d407f812c8107020c0018025021205a205cc32d0c09020e01080b50002007c01281a1025605a401081d30c2e05b4041801709f61bd446d80c511aa1fcc46e8ca3100a1fe442a88850b4208245e180d70f9a0a5cae98c9903aa179415f8d3d015a029434981ef129e15b46738cf70ef61d6c1e187af1cc5020e01080e70002009415b812b034200840e9861702da05a41048083104222ac47382970b724cbc46d81af036e221442a80d7003e465407280b881af035c28680ad01c612fc162840f0ead035e39480d681cb007c79a40d78efa157420880a5097d03161cd81b71e2502e600f88790cee2e0c72d40838002009409581a10042074c0b488d70b71009600f80010042020c01291530042009405c8235002e13ec2ca91268173000426380258002007c0108025010727d451b8a4122ee28f2012c001003e00840128a6b13f6453c197808301d23a3c5b540a78ae63c840f64083816a000400f8a6b01362daa012c0210a8200940748083002e025419786d1118a235c400801f00021b444618a8314ea15ac7c58797145e0afc2678a1b13a614cc1ee80cf01ae431a041c01f000203a4816832f0da2231446588c3174e2efc56e8b3f175a020c8bb801f11ae2cd454280b914e1020e000801f01d240b419786d1118a2efc5d688c3167e232c56e882f264e2a0c5458a750cca447438c856b24ea1f641e383cb12ae049c09b8211018900960108025012a0cbc0538001085a1b444618ab9099e274c299842707122ebc50d82bf0bd5009601080250106029e05a832f0da2024e07b88c48107000400f8025065e16840108935085a2a0c54586d1118a230c5df8bc1105e2cfc55c8547232a020c50d8257057e2d5c6d28b911c5e1e1c037877b0fa2) (ReplayFast.packedGroup 6 0xe1c1a980c702670bdc09940c7846a007c11e837313f23964063423d803e469419e8235003e1b4446288cb174e235c651819d049e068430e823d123a388451a8f2103c212044ad423d8da2231446b80c7003e08f2127c01f14b623fc51e423d91fe3a0a11dc2c10716093a118c3d105d908a68e085e11d56109c17180912aa6500420b823d0312100a109cd21023213ec51a41f58bc201e4755842711f61a14a1095e8837b06f443c92bd0ef907ce92480c51665006e26781408033006400d88f91219014e0d0825100a61df20f4c965153a27920e3c0511a3e036c34641c383d2346c17f80bf159106ce09b81af852604e2034c4fb023223543f98176807328948b88a22803f007c0348169035e01a40b4801f0072000a0d7c32d02cd03060fa8230816f235c4d68f87008901a611a801f80d219d400f403391ae3dac0194069803e030400f80b70e7e14cc0348183896a1464590816120f901a600f80b70e7e1eec8fa85330b7e008487e8cd70be63bac5ac84ef00ba061413b81a700d1047e27a8a34816f007c002919e80d319046aa806280670be44fa401f8042007c2ee82b300e212d4213830121a1007e010801f0066008c024c62b0c7e01e4039844b1f2d00ce00b82b3004200cc0248a770262281c1ca8131096a17cc52184fb04ba133c2e989d5023e27ba024c033003e0acc01084b50be6012496c811f00d1012615980210be612d4019801f009202dc03481af042502de0a0811f016d012615980210be612d4019801f0092060c03481b3035f08ec07f418393ea047c93b404985660084019801f002e0e540248069047603fc0e184fb04ba05c626781c681ff03441ed830c80d317cc25a8535030603342b084c900ba0ad407f8069085623dc2cd40498be612d408f80fb009205c426789010a4a26fa0b8c39513862454505846f078e169c5818d7480930e54368825d09f6012207dc0d107b603ea08fc5350306033401e856100ba03fe258929f01dd00ce0198a770262281c1ca80170566008452184fb04ba174c4f7811f14fd00ce00f835f002e00cc484814f13fa27d427d80ff13ae174c0ac825d053e2314461839707322d244098b3f04fe261429b80d710f2118422b87ad038a12fa07fc2b3004200cc08f89fe80670acc01085f3096a007c00b803325b205c411d803f0876108c00881af042600840e180ff099e1b440e3c5d31375070e48a84ae835f32cc03c4171823e469c51d811f8be612d431583112ae6431430586bf0022125c114843a8093245446288c3119e235c59f877105b616440ce827f08a213bc27f86150ef628ec7f990c502e648442b040338566008400f80170066012449281371472279427d89b91426033c5d8801107b207fa024c021056600cc00f80490426033c5d8801107b20c4c14e92ef00a1012601082b3002e00cc06a801f0a82012407f86d10ba6241429289d9019e2ec400883d906260a7497789e681ff13ec46288d7208a185491d83112ae6493a024c91513ba0e542e9815904ba231446188cf09fe2f0459f877104fe14dc02480d6806717cc25a828f10fa108c008803314de0c2402840338c56431200fc2b30a82007c0b48303056d007e01980170566007c53b8131140e28c4a6591f5023e23140ac89ef14860cd427d8183019a00f440a824e803f007c0a781c306fe0b040eb813702fa00cc1598141099e0c640a1853507ee0fe40c180cd035e174c0888387007a0fa40778d2702e1007e0e18017056647d400f83c1004212d42f989f509f63dac8fe88e10ca627fc3b8862b12f20fda00fc1c30066051400b82b323ea150434a80ff038e047c4738821003d071e08f88e7058237dc4c2878110c2134c27d8f6b049e236c46f80190635070e00b82b3061e27ca019c03305760acc0b4812f056e1504071816c827f386c08840338042071c27780330262281c5188ed3034e0c4453f4033856600842f981c7065605f40a78137020e050416081d706fe0c641fc83f7099e05cc1518143035e174c088887d007a108c2588011031204fc01981f30386518a0d7c2c10da21f9446288c3014a36f41378b3f0ae61d5c0d7432b8566071c2778017065627f44f989f523ea47e412e91fd11b6174c2d1819913ae133c66b828f13790cae0108541061e0b0408f838b190a3b4c12788e711b6237c0d3801b0622155c29580ff0a5229bc18dc11f11ce37dc18d878a81ff035426780fe863720fc3d2838b05822e2c269878505b215cc17043118be62e52187c30f227d0c2e46b877118fe31920e3c2b3096a005c0e38a07029e27cc4fa91f509f60f0480f830b0521071e1598017038e0cd4010913f05820c448fa811f25b2231436880ff09f60b642d191fc81ff047c41082c1122a270c1e080fe838f0acc00b81c714ee04c451894cb148647d408f84fb05b2329c40185a50ba63cfc4f7828f1439071e01082b3002e0c3c0e38311858217cc25a813703ae0dfc18c92ad07f20a8c0b9856100a218acab983108633208c40f8ba703322cfc36885a31929071e159801700420c3c08f88e725aa17cc25a8561030a190403c81c70c7e018a187c107144e244450f91f509f6097429285d314120a3c4ed430b8a3a3d4a184c9290a4a2852181c12f02da0aec071c15b023e239c410838b0582082407189730782325407283f90336)))) (q (q (ReplayFast.packedGroup 6 0x2a140fa92c081271c4c0448395065e00842ba80010b42007c496921f142e096c15f803708de1fe44028e39207e301c04c881f01b202c2044c02103c6000201ad10d153633e401a407f872a0cbc368825d118a230c467850111ae2f0459f877103420ccc072803384ea07ca00cd4db0003007c000801701960064001803302b6082414b81d3025e075415f802102da15d440084fb05b2236c46e88e1048e09dc2b88573100a328c3b880a501561d543ab87c30f4601fc04985a505f6022480340938ae6027c0dd8569012606aa04fd03b1fba024e32b83c280ff187430f85388067000400c8003004200cc09b801f02720504065908500a2036c2ba8163057e2314137818b013e15cc84288cb19460afc2e7817d0d721bbc3f280a50eae18a456494a28067006400180010196005c00f839500fe29c451c8a1325b2200427d82bf11b609741238277100a2e9c2e380a10996069c0f4801d007a01e40498a27093e00cc0aa801108460922019c00101960afc00c8003257e076c17d9007077202ec019921b01de0574ae140938032000c00080cb00fe284c15f8395002e28e427d827705b2065440088e10ee2236c40287f9004215d4904903f0dfd01fe00080cb072a006400180210aea005c04985cf210a031412e88c51196230c46784fb0a02235c5e08ca315ba2ae43b88915141606840ce8c81062e0afc029807f04de14c40f284b68127000406583950032000c00b801f125a28f450b880109f6133c15f88db04ba091c16c8805014a15c42b985a50eae0bec80387a301130f14061407f8952063a019c01f25de022200cc019025e007c0e9815b0002032c00b802102da200446d88550ff201fc01983150ac901fe00b815b09f6171c2e88387071a059a019c0190046000404985330032056c065801702da200446d8c43025e00cc15d90c70ca601fa019c0930a82007c00c815b0002032c00b816d100223843b888d5101a236c3fc84fb025e074c14b8209058238cc11d86a305b22574052857302ce0b841c387bd0066089a049c019003e00040a58cd50045006600080190196014401080db0126027e1be837f0bfa041a049c001003e006409c81370b9e032c842805119aa052c29988cb15ba0084049810707ba431c0e3807e8127007c0008019027204dc2e780cb210a005c0a088cb194623144078bc102fa0cbc0108575058206dc60086a304de133c16f8143014a0e1c09f862880670ac42aa40198002032c1978017003200cc51c92d91002236c5d3838703d100ce00c800101960e5419780170b9e4214062825d118a232c46784f509f6235c0198add0ee228d448a81a1033a0f7402c853300a61ccc03fd5c31eb603440ed85b70836027a00cc00101960cbc04940018002056c1048169025e0adc03f800102d2042400082b7003e04bc0f88169003215040bc816d01c60aec0b6801f03a619540ad8297010e236c46a88e110aa1fe46218b3f0ee203e437d80e50a3a0ee405385d120fe03eca8884ad03fe0042053c01f03a6195413a82f302b60a5c0b4820905de005c27d898510f21e2c053877d1c5e02b4365810f260212fa053c78b107218740d581fb01e1021e0b6815b01ba05a2000c01f0002000c0108575014e04c45038a77150a24e450e85cf210a0e5415f88c51196230c46786ef04ba1ae404388d719462b7455c8771034206743cf861d00a61dfc3be8d1b0f8e21e40dd81e51f1e3c82053c0b90002000c0af823d004215d400c8541014e249451c8a13243a0afc5688037099e1fe440280a50106301c058881e814f0e5400186550b9e42141778293014e078412e88c511960f1c1e4850b0a1a235c5e08ca315ba24343bf877d11e206743e382bd0b5e3c8412f8f1081730004001815f047a007c538892d0a4a285a053c3950006173c84282ef0526097446288cb1186233c1e388d715ba2cfc3b8890d017218740ce4001803e000409883ef140e29dc54285cf072a54fc12e4053a4961d0c092877c8003007c029813704fa050400082d5003e04e4149814f210a232c56e851d0772173c2678143019e0c4c76f84c880a708d41798053003e24241b989fd140239644fa86d105de0a4c1e488c51196230c46b8ca315ba2cfc128805511321dfc0bf828504c61f3c05340538032024c0d981e9118a232c46188cf174e235c6518b3f0ee2068406389251472279412d839501ca094402982b10bb6226433b817f0d51031e46288d70342233c3b888c3167e232c56e8ca317820bcc2a086550b9e0a4c1ca8591033a0ccc23180b9113201540bf82851e42031a0d9c093003e06cc3688a9d063a0dea0d9c093003206cc1c392d88367231446b81a1119e1dc44618b3f11962b745e0821105e615042e78293072a16440ce833308c602e444c8055050a031e2548f108127007c538809308820e1c2494093803e024c51e40b9872a039413a86550b9e035c05c850f05621ab205cc0d70a1e021c36582c306ce0a14663407f8a4a075200cc01f06a600640e9812f0caa08840ad829702da140c03f82668033007c1a98235018e08f40af8019123a00745d380b880330d4c11a80c702be086400c415f803e095c0d94019803e0d4c11a80c7047a057c0f488c511862e9c46b8bc1167e068400c8205017216cc2938275037908f600f89fd0a2a0a4c50040c780ee) (q (ReplayFast.packedGroup 6 0x1400092872916020a046c08d0032022c00c86d1118a235c0029036813f277450591d324b9026e62b8a348133445c000409580020d0c2b2408d8002007c00c85f329160234049c4b50e7e14cc71a8b5908e204ec0c4408d8002007ca458019000a005c36888c51186235c55c808d27b233ac59b408d800217cc1a1863f27660a341be8f6b166e28d2043c4cb25fa10ca00fc019000a131400f873f010e171c79c84b519b2562c04685cb144e31941c288e10ee2159c0b983f90c9a4822046c4b50e7e00142628a2518ca0e1447087710ace05cc1fc864d2461022e299873f0305021e04394650032001426288c511ae4a8a043c019000a131400f873f096a1564ac58eeb09de0a7a00fc017003e021c2e59286810f29542658a36803f1314368829f118a13d446b85531445006600f81370262075c0d7801f0032014406d8085800200862f98d1c803f005c00f802114ee28c454285cf2a8a329a01bc95900010086000801f002e00640108925144e29c411781e929164b62010c001003e005c00c857500420f04149892d006e174c4f4948b088100864888a2b0b9e0a4c06282ef0792035a00fc001002e006400f8a771462022c52184fb194e171c2e9809913dd007e34a80170126391400f8a2714260e141638a391ed6021446a401f8126391400b8019011a0e14010801f0da2021c46a9238804300041c286950aea2e5c010815913b227741638f6b034a2352046c001003202345cb8a288127000400b80190126289c51c84fb194e171c26780990c1e272a049c0170032024c04a801f0da205642e389e70133126c00040958002006450f808d039e464c2fa84dd2279007e1e088c51186233c00f88d7167e1dc46328b79130a08c46fb8fd508c64f6a049c0010d2a005c00c85750c562e5c04680210da205642e389dd0b32133c00789ba80430f041c288c5119e007c46b87711ed631945bc89150041023600b8911143e0bf44ed84fb118a230c5d385d304ba0a7c5a48b3f072e0e644c2853704fe035c3c0821508c21ec431b810c8117287472282c71d2627bc5cb8a7e81130efc7e94087967e2ae412985a714521bfc50a4037878200da041c5d313cd01fe19389e8809724341178a16806f0a4c3688ca7118a233c00f88d70ee23194010cfd508c62cb200fc3c10439006601b804b1c8a00645318a6d144a248451b82930106299c2e38f39099629540008a37099e01fc4e44019806e012c722801914ee290c5188a1d0ad6172c1c282c705b21b4446288c3119e08745df88d7101e06a455c877101ee049c0b781971b51006600080370096391400c801f124a28e404385c701d23ce4943802100ff004c43e401f806e012c00c8e450b961b4446288cb11862efc46b8add167e2ae45d692a51ffa007c05b808700fd00667228a27122228242e580190da24a140f2828b118a232c461821d01162b7459f8ab9008a055c2af407f941646ec16381a3050d00de01b804b823a04dc2e5856b028204c4083817d0da2231446588c3177e2b7459f8df7050a075c0259087081e005c11882a1011a062a025c003023a04dc2e586d111862cfc149856b11962b741428df7119e1dc44628b49177e05040be8fd5002e08c422882a1031621e43cc8897059e1d5c313840f0096117c3b64037806e298c5368a25124246c451b808300fe3ce2041c2930da2329c46288cf043a142c1854037806e29dc5218a310b96026c6534037806e020c4928a2723da28e404380e91e72133c0b54087870a1b4465388c51186233c10e850b11ae2cfc3b892a51d4e32540728ac107ed020e2b585cb0da2232c56e88c3167e3ff44628bbf11ae03dc5d6927b01ae005a03fc38724e100de09981511e7251944628bbf11ae2eb401b807f010610cc0738016810728c413c8ca680ff2f848c4403794ae4bfc9504035844a132c1154021870a172c50989cb058e00844018821186e373a010c8d718ca15dc0c5401f8462039c4c28a1123960b1c1e68ff103f209bc2fc4019858a289c4888a31144a1a5402b400385a6000601a8169000204240014001806a05b40b4801903aa056c00f82b7002e13ec12380ab02ce00840fa8000803f1c4c00f803503a605a4104815b0002168400c81d50532008415f803704b615d43fc88050106208440f88d7167e06742c881a104ea066c0d1861d02522cca00cc01f006a074c0ad81690042006411382b100fe20847e483b90dc2000203fc03511ae021a01ac235006a000400f8a0100fe176c18089d680ff007c01a8a01012a281c36888c3167e09d446288d7029e24244fa8055002e14dc7b5839703e500d603f80350262000401085e1221e014201ac01f00fe04e400080350bb60c04088403580fe00d40b183c700020cbc01086d111862cfc58686fa806b01fc00f81390002022401a8c99026102262ed94db022100d6179807f0282007c09c832f004200042d086d11196230c5bb8b3f04ea022401a81110562005c92485370f0e1e2c3ba87cf1bd6133c01d40898002007c083822d18fa325203fc07f0126000419780210bc2109c0448965153e27bc4ee81f50f19022600085e1084e170446288d7033a18543ac407f81260004044832f0042178475584270ca617040ed807f0bb6026418089d881330afc1e3824480ff024c03f801681270084000801f0126) (ReplayFast.packedGroup 6 0x14dc0518985078e3dcc1568fde811f2a4c12e826101aa14dc1cc8103008a1ddc90e89e5039600ec6a886fa811b00b4045c00700c300041a182e71bde033c07f90be809b3ce427d84ff122a277451b80b714724a1414080d6805b33ec01c8017005a01f402685e72386109c71383c7098a35142de404d80fa2a4c79c94650552097446288cb118609845df8add167e2eb401380f322a6132c2958a5707320112016c001000e01342f3802c809b00041a1800725e2467a016c02d07b60ae201cc001000e013401c834d007a180425a92cf047210f40318051076611dc192404d826600e6009838719f61a5410880390236132c48e8a550602015c52b40398422245451b8a0b0646015c1808a388013023c49640078002001c18a800924d602bc01c919326e604f4090826d018201e201cc00100060134003800924d6084400b80ad00724b042ea8617011a01dc19088db11ba23542a0833b015622146218ca3120227044e1856b24de2e3465e8f41081e0a84030808a809b0024003833b028500e601c8005000e0ebc004c039000e0c54004804d0aca2a4a026c0012916002601c80070012020c5494009800e0e1c05c8211002e013406384870a7e185c0588541011a236c46e88d5110a310c5d38ca32aae0c042a28079031a002406183231425030e0018617171a15ac65e8f4124de103c0df808b8f8621240dc84ab1999013600383870072022c08d4039800e01349358a93007200ae01580008073001c02680a5152649ac18a80b5007101360008007018602bc02681cf041e18e2026c007018602bc02680cb062a1b5a065c33b04e5031e191846681870c040008007070e0134191948b047d02ee2e790a6810f133c115404d817600040268007010e00ac935404d809a02ee00380b1015e2a4c009c00110fa180400940b98646058a058c11b000d01360038315009a02c405a926a816f0ce44ee40b58002003c14d9531019e4634175921107da058498284c90166073421781890c9502c600380b106760e1c0a140b1800e0c5404c8007070e02ac0588007070e02ac00b80071f9e08441798315067627044e489c307820e142b584fb1ff2480416c901f0cbe236c166851d0a560ebc6218289083613240688c6b20bd02c62e580ad86762722055c33b139501360038151009a029619c8110809b054401cc0070d66005c03e80070866407c19c852113c100660e08000800f00e40528019009a001c028404d807204c40838019009a1784055816303be0b1c2138eab0b82194c0ed8244815700640f1804d8072029409c8131020e006408e8a9911862cfc55c80ab02c62ac40268ff0815700e400c8051028209ac16e404d8ca60132052c0390032389c028408d811a046204fc53703e5005600a8000812753d414f408f967a555a03ec4fb023d011e50b8595142100e600080190072011c0fa8320809700042f0867b08fe354c3a585bd0ed210947b240478002012c00c80390bc2011c2138eab280a125425081e300f22a7c9b8824316e603ac21d404b8002006401c85e1084e3aac2e086530cfe554c025807d040e3df4aba82430c2a47041a99029086501f621385e1153d012e00c81e30073011c00c80b5007201f42628017008e024c14f825509f6245402540398002011c03e80390982027a03ec039008e001c00c404b943e252c51e40078cf6109c64c808f000e096449b814b0da614cc306911308da04d201cc0190072011c213801700961b442e38a9f06b500e6023807d002e011c00c94db06b61b4446288d704d600e204fcceb012502561ad829e8097012c5368a85012a290a025c8c315722cfc46288d70032027c345804a813f287c76d9044808f000400c80470641026e9d98000808f011c0388018811b13eca354087800207f41a08498808f0064a968001008e391400c85e7084e389c0438321000218fc2f393b300c6109c3fb94010b820334059875909923f1c30a851d06fa4fb467d4087803240dc46a8b3f002e33ec21992db153e319c0ee4047a2ce006602380190037006c0a1401f820a13f41c18f7a8033000400c801f008e04dc08381390106058c1638a9d03da2314a45818b0ad60472023c0010032005c00f809f2582026c04380470bf6524c27d808d11b62e9c54e92c4811b0004a258118810f021c00c8533002e1a3c04681e9118a232c46788d719461dc405284fb099e088a052c08d002e176c06280871472245450f8c65070a0ac465389a100a60ffc27793451e41023600f801714e228f42e984fb0119027e000809b2916035400f8019002e020c05281e9118a235c0558bf1013e28e2055c01f014a07a44658b77118a235c5138911143e28244ed85cf00aa094461781e5055e029e3be8f6c814b29c451586bd13d2497450b409b803e005c07486d1118a235c10f84fb143e28dc69f8a3c812b13ec2ca40938da22da40ec4087810e01da046cca71455021e099801f0126023400c92870926230c55c8095010e4f62049c08d003e005ca3288c511ae00e610f803909ea296c69f8a548087010c52d408d8002007c00b948b01d210cc36888c511ae087c27d809a803f0064002801f00a1022e39f84b50c0200f42ac843d2b1647da041c1d10001007e041801f01160062041c077003f000400c801f011a020c2e3948b0125020e046801f0032))) (q (q (ReplayFast.packedGroup 6 0x17403c844d046601b2013c00f000204e446c8cbd08b2009a01cc1630262095c13a8bed042d00d600080250222003c00e80b90da2233c3b888cb15ba04740b18139000e18540f786190c36009c1dc8257007200d409b40399f5201ea01ac56b04e21dca013c001001e04e4158817d000e0d7c8858123019500960128211001e000400e80b90da2233c3b888cb15ba328c46188c5023a058c09c817d000e05040138035026e2f4c028814b0cf614cc0fb940b0e6500d65df856b1e822c1c65e81910352103c16487630eae1f241e18af5016d009e000800f003a02e409c813104ae0a4c1808136804b185400781ef003a000405c86d1002e008401e80068043230c59f8ba70002058c05c800f02720354098825704ea2fb437d8699042d00760008007001e007409880ab027237bc1dc8387014a0a4c0158136803b02acaf94003801e009407440018002003c0018035003a171c8e08eab05c607d421380790452079caa98d97246a105c0bc9405030a0624a75401d800200d401580170042003c00e8a93053e1b4427784fb09fe140446288cb1186233c48a8a3d1416277446b8ca3167e1dc415889891982045c2528483072e1df401383c30a663d4c1fe40358006003c01a802581de009201ac0070002000c0308021003a2a4c14f801709f628ec019c20b01a201e2010c0030c2a02440104027922a282c0138a428043003c00e8021004b02ec03f4021800e000400180610c2a005c00e8021152609741be80250a66418403c820d01ca02c407c922501664e22012c007001e0004030801701aa0074549802104ba1b444658b77004a23145a482a5119e1dc440982610a8200d430e803307321dfc3b287790f7e00ec03a93af007229dc61789ee80731b444618b3f013d00ce36888c3167e28741cc8537006500d600780030aea00e4542402584c2245451e8a0b13ba28e41cc861d014e30ba010ca930002150400780d509f613fc28086f3122a28f450589dd06f645fc30f82b1119e1d943b887bf020100760778003800215040078017004a0074001835b1526008436884fb118a232c48a8a3d146e277446b8ca31982340c241819e80070c04001401d8006000400780070c2a07bc7d491c100e60042001c025002e00042a0800f01d200d40018a9300421b4427d8043118a232c48a8a3d146e28e446b8ca315ba00266608f41033d000e00b800f004a00d410880430232236c5d3854501d20a7c00e80790646063400780e90232236c442800911aa1fcc46e8ca318860a7c243871300021504003835f1422284c2b5827b210e3d040da840f0006027485e8069087e03240a284012b862bf2021c00f01d213ec27f8501122a28f45058a370a8a2e7451c8323118a232c4618ae7177e235c6518add157203dc7a0877d01ba0f0c343401d801e03a4115823f09f6007201ac00f01d2009400b80070c2a07bc66784fb006a2a4c023825d06fa098402185fd27bd010e00780e915261b444628bbf0012230c59f808f004f14dc1cc8026806b003c0f78615000e00d401ec0a3007a01e480886812b86502c11b921a806b003c9ef800f004a08fc00381ef0c2a03a41e3917f11862cfc30186fa804f3dfc0f940258116000200ec323053d00060008025002e0074007814b000e2f4c1a98035011a084c2e388d501b62cfc1f584cb004d00d600080250c2a0242012c01700fa00740008025002e0074000800f0296001c30a81ef008603b41a9830115260d6c357865300b61832016c0a301cd00961808021801e2a4c04a401d80560006007814b000e00041a980ed233d000601280011526003c01688e9174e07a4968801c8003005c03e80250042003c00380ab0aca37bc000835307720304978837d22f63fe2016c00f23860f1c37d8e8309963882012c0ef0043003c0a58007002e00840768059012d008601a800f804a00140288025000e0454012809903ea0264031802100e2132c0164001801e000207cd44f000103ce178800081e32e5c00040efa9160002075ca970001039eaaf800081cb3f1c000400380060b42071c3210001037600184ec81b7511c00040d7a7320002068d3b50001033e8c18000819b32ac00040cb80060e7a063cf890001030e0018792816702cc00040c185d6000205bc003037102c60e48000815b0d0400040ab86860002051c34d000100860128017000e026403e800500b2018c549829f0c2a0004010809881371314a7a82a8813300940038115004a001402880992a5a009204cc025000a001c02c8017012f13140b28212811b084c46d8ba702361b42031c001069a0262012c025000e00042f9809b0c7e3e2403180b31f8d01d60c0814d028e05da038c9dd0ba628e201cc0030da2231440988d716922e9c06a800706be13ec15290451ed6098402a8b2d042a118422b84bf038a025c6e8402d93c2174c52b4025804a047401c80a502223b244618b3f118a04c406a802d0116095c0b1819b002e14dc038813704fe15ac1458781035201d2016c133004b00b401c800706be005c0468a93014624e453683a30986290c46288cb09f6235c4098add1e760a7c02a80250c42040c53b853b0eca20dc2b587b1052a062c202806481471a54038808f80022a4c06a8f3928ca013446288cb11860aa45df8b7715ba2cfc55c8bad011e278c5318a112176) (ReplayFast.packedGroup 6 0x104446d88dd11aa00346218ca304f61fcc4218f41069e111c00184fb021642f200ccbf70025005600080230006004c000801b0032005c0b684fb003a046446e8ca3002a04bc01b822727f2194c88385330aca571439983071761007600080150c2a008c00e802d0575007600180130002006c2a08015004600dc11382b1025e174400c861d0c3e185400b816d09f62fc446e88d511c2328c3f98771003a0004001800700261aa41c280170aca020c18a81671e320ef41fb877d009e0af423e8174803b004c001800709f6194c32b86590c1610fc85e817502a6172200dc00b0002008c00c814b19a900660008013002a04bc15b865502da006401b822727f222ac46b8003208a005a00cc001002605b409782b70caa005400180010046185400b802d09f609a200ac00b0002000c0098015044e03f40f88017025e04ac2b5861701d2020c01f816d09f604640d888dd0816328ca4f843c802b002c00081f1015a020c00c4013801600040e9400b800200c40008675001600243158084801700040018007003a0d7c097812b0ad60adc0098167002e005411385cd250a0a0419b816d09f603d400f800b078e079400d877d0ef621e422880bf2665002e00380030ad6173427d801f01ea0cdc14092850042006c3be877b0efe21e43d58b6308a214ac47488e70332204c0bb8065013a030c00584468043001c00192850ad60f2c44c88790f16236c470877d1072310c0cc839902f602a4096809d0506030a00fc9850cbe23a44738c43102605242d740158002005c009801d025e1a5400080030422059c1af812b0ad60adc0b684fb002a07540578299003e14ac294802105d219840f593e70df615fc4748855100a3622010c003000e13ec00d878b00de21e43f7810305ca411401488db11c2103c42a8771097e037c381401b80060e6400d401f8006001c27d8187205e23a447388ef0c46188442a819911ae204c0d487710592010402a81770fde13cc3b284bf0f62037c086806b0e05005605680188027000400e812f02560adc00a85410026089c140816d002e01840ea88930ca6008c32f800101aa007c295866c803f000c0c382d711cd004e0098014803b00040018007003e059c09582b7025e007411392850b9a0aec1e083850ad605b407a801709f63dac134901f11c2197c29587711325007e000801d002a150415d812b056e035400f8003000204bc113828107820e140ea831f05ea224c40188050cbe203c4118c4710dd007e05580b4803b000400e812f025608440b380170006001c000816d056e0aec1e083850ad60b6427d8f6b059e0b34134901f11b6238432f86610a5621543b8801f0f1621e41a787c70206103c03384bf016e038457a401d8002000c0b682bb070a04bc095856b070e0d4416c8016803705ec148401580020202004c0010045001e00082088007056c000c0070012000c00080210b9e1102004c009000601c400081710041002600480f1003600240788a3a8013000c00e85cb0041000e00180078002038a002c67b000a003a001c009000e005400b80030002009402c9145118a235c91c837d01e64d3c1ba83e12816034c5d88076804b001c0018001004a009c079934f1fd5009e00a8005000200948a288cf0ee2231446b80af0006005c003837d018e3dac2d88117089e18d451c8915147a140430f877f00a618e401c4015802a000405783af004b009c00140158002038c00a8035004a1b444618ab9167e00ec01e8001099e00841b489be807b0004220403b947a28e41d6829280732774505800113861b444618ab911962b7491e8b7f1a3616dc2b8875b017a16aa01ac0350006009c00d4035800628ec013c001000e00b431a8079018e033406883051a3100960138003004a006a013c027147500b603c80732afa03e2013c003004b0124003401b899e00044e6400fa5de01ea001c0030013000400d40038002038c0078017000600049359465118a232c5df88d719462b745d680250552348427d8a3d146e28e400489dc804b000422086170039003e007801700060004003800500b20ca404d401580024ad2007c01700060004935801504ba0aa41309465118a2efc5d688c3167e232c56e8399003a008400792b48043000496c401d80024b1a00ac04d2a89003e29b8044800700040038003002e003c2628059015e024a007c003002e001400a84fb0002003c22084cf015e16544e440158006001400b82110002001c48a89c3147a333c51b8b9d147211e419d80c50b2a2b9c46288cb118614045df88d719462b7413d8ab9022e03dc7a0837d0ef61df406e8787032605140e195c300be282a001c0010006021c13940038422000434a800f015e45144628bbf175a000c00084cf13aa272402b89ca800700044e18a43146e000c51c400f815a000400c40038676015a000c00f000204e400a82410006176c0168110802b00540128001003a02e400786d11196328c010802d161a0932010c007004a00740008027006900560008615004e005c012801d0172001c3688021006a0054028403580660142013c0ef004b000400e80b9001e04e436888c51196230c4678ba7177e328c59f8771004a044401a824d1982194c2528001001e04e4158811d017203540038017007242ac0a585330e660ee4a0583fd02e6158401381371a92)) (q (ReplayFast.packedGroup 4 0x1e006800b0096004c001800700020aec00d8227056e003c0ea8351079a0c7c80c88231042207c40288d7167e066c0d181ad02d9003e0018001001a0adc15d801b044e0f041c2801702da2fc44708771003200ac0b3400b801a0074008800f281600bc0018013001a0004005812b003a006c113800f077200441ee831f054e0df41f0867b0da618341bc82ab0225003e005800d003a004433d800e8023002c00180010026005415d801d0e2604ac30b801b06b6089c00f8d3f070a435c46e88e119461dc46609019090607540088167066e02241de899a8023003433d91070156432c2148010803f004c0018001003a04ac30b8017044213d415d801b044e007c64e81d4803f3264006401d8016004c006800100060adc095861700360d6c1138017003a08840b684fb208a23744708ca30ee205e41588cc1094a09ac0ea8299063e40bc1fe851d1f6d007600080130006001c15b812b0036089c290821b02d9006e180800c802b1684006c0010046002c0008003001a005400d803304c9006e0018001001a05b400a81d50f12035c2fd863901de0c540758d570c2a059c205801709f6046446d8855100a12fc05080d9019e306415d400d8016001c0008003002600540ea812f025603a430b856b002e05b427d82e50362046416582c9081e) (ReplayFast.packedGroup 1 0x4800d0016001c000867b000a0f7c1f090948003004c00680010006006c11382b1000e002c00b807901a2092c0b682030402530c14c831f1f29)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2471401 : (runProg 6 (evenMask 217) (s2471401,get4 s2471401 0) p2471401).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H3_R1.H3 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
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
  have Z316 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z317 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z318 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z319 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z342 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z343 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z344 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z345 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z370 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z376 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z385 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z442 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z471 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z486 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z498 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z499 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z500 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z510 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z531 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z534 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z537 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z540 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z543 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z545 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z548 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z559 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z561 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z581 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z583 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z584 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z586 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z587 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z593 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z609 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z632 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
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
  have Z742 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z745 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z778 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z800 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z808 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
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
  have Z868 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z870 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z871 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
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
  have Z958 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z964 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z985 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z989 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z991 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1035 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1037 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1039 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1041 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1043 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1045 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1048 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1051 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1053 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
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
  have Z1167 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1168 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1193 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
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
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1333 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1336 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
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
  have Z1399 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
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
  have Z1449 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1456 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1462 := (m.upC 28 1 [29, 20, 12] (by decide))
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
  have Z1506 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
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
  have Z1535 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1536 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1537 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1539 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1540 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1541 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1543 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1544 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1552 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1560 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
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
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1601 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1699 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1731 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1758 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1771 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1835 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1857 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1863 := (m.upC 36 0 [38, 32, 44] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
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
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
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
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2104 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2245 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2248 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2279 := (m.upC 44 0 [45, 46, 60] (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2286 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2292 := (m.upC 44 0 [46, 60, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2298 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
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
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2496 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2502 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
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
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2617 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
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
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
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
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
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
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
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
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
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
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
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
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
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
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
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
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3623 := (m.bitC 32 1 (by decide))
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
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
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
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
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
  intro h32 h44 h53 h58 h59 h64 h96 h100 h105 h107 h122 h123 h125
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u53 := negOk (f:=f) (i:=53) (fun eq => h53 ((cell (p:=z) (x:=52) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u105 := posOk (f:=f) (i:=105) ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mpr h105)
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
  have u41 := (R u105 Z2064 105)
  have u43 := (R u107 Z2170 107)
  have u108 := (R u44 Z2223 44)
  have u57 := Z2912
  have u121 := Z2913
  have u113 := (R u121 (R u105 Z2942 105) 121)
  have u89 := (R u121 (R u105 Z2944 105) 121)
  have u5 := Z3893
  have u69 := Z3894
  have u106 := (R u121 (R u107 (R u105 Z2093 105) 107) 121)
  have u109 := (R u121 (R u107 (R u105 Z2102 105) 107) 121)
  have u97 := (R u121 (R u107 (R u105 Z2104 105) 107) 121)
  have u73 := (R u121 (R u107 (R u105 Z2106 105) 107) 121)
  have good : Claims4 f s2471401 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3572,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z937,Z4059,Z937,Z937⟩,(R u1 Z1644 1),(R u100 Z2692 100)⟩,⟨⟨(R u71 Z313 71),Z3775,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨(R u7 Z1122 7),Z4162,(R u7 Z1122 7),(R u7 Z1122 7)⟩,(R u7 Z1967 7),Z2846⟩,⟨⟨Z586,Z3903,Z586,Z586⟩,(R Z1347 u59 59),Z2339,Z3198⟩,⟨⟨Z761,Z3980,Z761,Z761⟩,(R u32 Z1483 32),Z2554,Z3376⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3615,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z975,(R Z4081 u109 109),Z975,Z975⟩,(R (R Z1771 u36 36) u43 43),Z2770⟩,⟨⟨Z421,Z3820,Z421,Z421⟩,Z1158,(R u71 Z2004 71),(R Z2880 u64 64)⟩,⟨⟨(R u6 Z644 6),Z3925,(R u6 Z644 6),(R u6 Z644 6)⟩,(R u32 Z1381 32),Z2385,(R Z3237 u59 59)⟩,⟨⟨(R u65 Z824 65),Z4002,(R u65 Z824 65),(R u65 Z824 65)⟩,Z1512,Z2594,Z3422⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3665,(R u6 Z255 6),(R u6 Z255 6)⟩,⟨Z1037,(R Z4121 u106 106),Z1037,Z1037⟩,Z1854,Z2792⟩,⟨⟨Z486,Z3854,Z486,Z486⟩,(R u57 Z1223 57),(R u107 (R u105 Z2207 105) 107),Z2909⟩,⟨⟨(R u70 Z679 70),Z3942,(R u70 Z679 70),(R u70 Z679 70)⟩,Z1403,Z2435,Z3301⟩,⟨⟨Z873,Z4018,Z873,Z873⟩,(R u32 Z1538 32),(R (R Z2644 u113 113) u123 123),Z3473⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3729,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨(R u6 Z1077 6),Z4146,(R u6 Z1077 6),(R u6 Z1077 6)⟩,(R u6 Z1924 6),Z2824⟩,⟨⟨(R u44 Z543 44),Z3879,(R u44 Z543 44),(R u44 Z543 44)⟩,(R Z1293 u58 58),Z2286,(R u57 Z3106 57)⟩,⟨⟨(R u71 Z720 71),Z3964,(R u71 Z720 71),(R u71 Z720 71)⟩,Z1449,(R Z2483 u108 108),Z3324⟩,⟨⟨Z903,Z4040,Z903,Z903⟩,Z1576,(R u100 Z2676 100),Z3519⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3579,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z947,Z4063,Z947,Z947⟩,(R Z1661 u41 41),Z2730⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3782,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨(R u7 Z1129 7),Z4166,(R u7 Z1129 7),(R u7 Z1129 7)⟩,(R u7 Z1976 7),Z2853⟩,⟨⟨Z596,Z3907,Z596,Z596⟩,Z1365,Z2345,(R (R Z3205 u122 122) u125 125)⟩,⟨⟨(R Z789 u96 96),Z3984,(R Z789 u96 96),(R Z789 u96 96)⟩,Z1487,(R Z2563 u58 58),Z3384⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3620,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z989,(R Z4085 u53 53),Z989,Z989⟩,(R u107 Z1789 107),(R Z2778 u53 53)⟩,⟨⟨Z434,Z3826,Z434,Z434⟩,(R u32 Z1172 32),Z2025,(R Z2884 u64 64)⟩,⟨⟨(R u6 Z651 6),(R Z3929 u53 53),(R u6 Z651 6),(R u6 Z651 6)⟩,Z1385,Z2396,Z3257⟩,⟨⟨Z847,(R Z4006 u53 53),Z847,Z847⟩,Z1517,Z2607,Z3434⟩⟩,⟨⟨⟨(R u6 Z261 6),Z3689,(R u6 Z261 6),(R u6 Z261 6)⟩,⟨Z1045,(R Z4134 u109 109),Z1045,Z1045⟩,Z1881,Z2797⟩,⟨⟨(R Z500 u43 43),Z3861,(R Z500 u43 43),(R Z500 u43 43)⟩,(R u57 Z1231 57),(R (R (R u107 Z2221 107) u108 108) u123 123),(R u57 Z2925 57)⟩,⟨⟨(R u7 Z691 7),Z3946,(R u7 Z691 7),(R u7 Z691 7)⟩,Z1410,(R u44 Z2442 44),(R Z3312 u96 96)⟩,⟨⟨Z880,Z4025,Z880,Z880⟩,(R u32 Z1543 32),Z2648,Z3495⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3739,(R u7 Z287 7),(R u7 Z287 7)⟩,⟨(R u70 Z1093 70),Z4150,(R u70 Z1093 70),(R u70 Z1093 70)⟩,(R u70 Z1938 70),Z2833⟩,⟨⟨Z559,Z3883,Z559,Z559⟩,Z1312,(R Z2299 u41 41),(R u57 Z3118 57)⟩,⟨⟨(R u71 Z727 71),Z3968,(R u71 Z727 71),(R u71 Z727 71)⟩,Z1453,(R Z2487 u108 108),Z3331⟩,⟨⟨Z913,Z4044,Z913,Z913⟩,(R Z1582 u96 96),Z2680,Z3545⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3593,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z951,Z4070,Z951,Z951⟩,Z1710,(R (R Z2751 u113 113) u125 125)⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3787,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,(R u71 Z1144 71),(R u71 Z1988 71),Z2857⟩,⟨⟨Z609,Z3911,Z609,Z609⟩,(R Z1373 u123 123),Z2369,(R Z3210 u122 122)⟩,⟨⟨(R u1 Z798 1),Z3988,(R u1 Z798 1),(R u1 Z798 1)⟩,(R u32 Z1492 32),Z2580,Z3390⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3635,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z999,Z4089,Z999,Z999⟩,(R u100 Z1835 100),Z2783⟩,⟨⟨Z443,Z3830,Z443,Z443⟩,(R u32 Z1181 32),(R u100 Z2048 100),Z2890⟩,⟨⟨(R u70 Z664 70),Z3933,(R u70 Z664 70),(R u70 Z664 70)⟩,Z1389,(R u107 Z2413 107),(R Z3261 u125 125)⟩,⟨⟨Z856,Z4010,Z856,Z856⟩,(R Z1529 u96 96),(R Z2616 u59 59),Z3446⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3707,(R u70 Z271 70),(R u70 Z271 70)⟩,⟨(R u6 Z1063 6),(R Z4138 u109 109),(R u6 Z1063 6),(R u6 Z1063 6)⟩,(R u6 Z1909 6),Z2805⟩,⟨⟨(R u107 Z519 107),Z3866,(R u107 Z519 107),(R u107 Z519 107)⟩,Z1237,(R u44 Z2242 44),(R (R (R Z3074 u58 58) u59 59) u64 64)⟩,⟨⟨(R u7 Z700 7),Z3950,(R u7 Z700 7),(R u7 Z700 7)⟩,Z1417,(R Z2459 u64 64),(R Z3316 u96 96)⟩,⟨⟨Z889,Z4029,Z889,Z889⟩,Z1550,Z2654,Z3505⟩⟩,⟨⟨⟨(R u71 Z301 71),Z3757,(R u71 Z301 71),(R u71 Z301 71)⟩,⟨(R u70 Z1102 70),Z4154,(R u70 Z1102 70),(R u70 Z1102 70)⟩,(R u70 Z1946 70),Z2837⟩,⟨⟨(R Z576 u108 108),Z3895,(R Z576 u108 108),(R Z576 u108 108)⟩,(R (R Z1320 u89 89) u122 122),Z2330,Z3168⟩,⟨⟨Z735,Z3972,Z735,Z735⟩,Z1462,(R u57 Z2502 57),Z3339⟩,⟨⟨Z924,Z4048,Z924,Z924⟩,(R u32 Z1589 32),Z2684,Z3557⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3610,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z964,Z4074,Z964,Z964⟩,(R (R Z1744 u97 97) u106 106),Z2765⟩,⟨⟨(R u1 Z376 1),Z3811,(R u1 Z376 1),(R u1 Z376 1)⟩,(R u71 Z1152 71),(R u71 Z1999 71),Z2863⟩,⟨⟨(R u6 Z635 6),(R Z3921 u109 109),(R u6 Z635 6),(R u6 Z635 6)⟩,Z1377,(R (R Z2378 u106 106) u109 109),(R (R Z3233 u59 59) u64 64)⟩,⟨⟨(R u1 Z806 1),(R Z3998 u109 109),(R u1 Z806 1),(R u1 Z806 1)⟩,(R u32 Z1497 32),(R (R Z2589 u113 113) u122 122),Z3412⟩⟩,⟨⟨⟨Z141,Z3645,Z141,Z141⟩,⟨Z1003,(R Z4117 u106 106),Z1003,Z1003⟩,(R (R u100 Z1849 100) u108 108),Z2787⟩,⟨⟨(R (R Z472 u73 73) u106 106),Z3837,(R (R Z472 u73 73) u106 106),(R (R Z472 u73 73) u106 106)⟩,Z1202,(R u44 Z2128 44),Z2901⟩,⟨⟨(R u70 Z673 70),Z3937,(R u70 Z673 70),(R u70 Z673 70)⟩,(R u32 Z1393 32),Z2418,Z3293⟩,⟨⟨Z866,Z4014,Z866,Z866⟩,Z1534,Z2627,Z3469⟩⟩,⟨⟨⟨(R u70 Z275 70),Z3713,(R u70 Z275 70),(R u70 Z275 70)⟩,⟨(R u6 Z1071 6),(R Z4142 u53 53),(R u6 Z1071 6),(R u6 Z1071 6)⟩,(R u6 Z1918 6),Z2813⟩,⟨⟨(R u44 Z531 44),Z3875,(R u44 Z531 44),(R u44 Z531 44)⟩,Z1275,Z2278,(R (R (R Z3101 u108 108) u122 122) u123 123)⟩,⟨⟨(R u7 Z706 7),(R Z3958 u106 106),(R u7 Z706 7),(R u7 Z706 7)⟩,(R Z1424 u96 96),Z2470,Z3320⟩,⟨⟨Z897,Z4033,Z897,Z897⟩,Z1571,Z2662,Z3510⟩⟩,⟨⟨⟨(R u71 Z309 71),Z3761,(R u71 Z309 71),(R u71 Z309 71)⟩,⟨(R u7 Z1113 7),(R Z4158 u53 53),(R u7 Z1113 7),(R u7 Z1113 7)⟩,(R u70 Z1951 70),Z2841⟩,⟨⟨Z580,Z3899,Z580,Z580⟩,Z1339,Z2334,(R (R Z3181 u58 58) u64 64)⟩,⟨⟨(R u32 Z749 32),Z3976,(R u32 Z749 32),(R u32 Z749 32)⟩,(R (R Z1479 u89 89) u125 125),Z2545,Z3353⟩,⟨⟨Z929,Z4055,Z929,Z929⟩,(R (R u32 Z1610 32) u64 64),Z2688,Z3566⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3574,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z939,Z4060,Z939,Z939⟩,(R u1 Z1647 1),(R u100 Z2693 100)⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3776,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨(R u7 Z1124 7),Z4163,(R u7 Z1124 7),(R u7 Z1124 7)⟩,(R u7 Z1968 7),Z2847⟩,⟨⟨Z587,Z3904,Z587,Z587⟩,(R Z1348 u59 59),Z2341,Z3199⟩,⟨⟨Z772,Z3981,Z772,Z772⟩,(R u32 Z1484 32),Z2557,Z3378⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3616,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z976,Z4082,Z976,Z976⟩,(R u107 (R u100 Z1777 100) 107),Z2771⟩,⟨⟨Z424,Z3823,Z424,Z424⟩,Z1163,Z2005,(R Z2881 u64 64)⟩,⟨⟨(R u6 Z647 6),Z3926,(R u6 Z647 6),(R u6 Z647 6)⟩,(R u32 Z1382 32),Z2386,Z3245⟩,⟨⟨(R u65 Z830 65),Z4003,(R u65 Z830 65),(R u65 Z830 65)⟩,Z1513,Z2595,Z3424⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3670,(R u6 Z256 6),(R u6 Z256 6)⟩,⟨Z1039,(R Z4122 u106 106),Z1039,Z1039⟩,Z1857,Z2793⟩,⟨⟨(R Z496 u43 43),Z3858,(R Z496 u43 43),(R Z496 u43 43)⟩,(R u57 Z1225 57),(R u107 (R u105 Z2209 105) 107),Z2910⟩,⟨⟨Z682,Z3943,Z682,Z682⟩,Z1404,(R u44 Z2436 44),Z3302⟩,⟨⟨Z875,(R Z4021 u106 106),Z875,Z875⟩,(R u32 Z1539 32),(R Z2645 u123 123),Z3488⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3733,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨(R u70 Z1086 70),Z4147,(R u70 Z1086 70),(R u70 Z1086 70)⟩,(R u6 Z1925 6),(R Z2829 u53 53)⟩,⟨⟨(R u44 Z545 44),Z3880,(R u44 Z545 44),(R u44 Z545 44)⟩,(R Z1294 u58 58),Z2292,(R u57 Z3111 57)⟩,⟨⟨(R u71 Z721 71),Z3965,(R u71 Z721 71),(R u71 Z721 71)⟩,Z1450,(R Z2484 u108 108),Z3325⟩,⟨⟨Z905,Z4041,Z905,Z905⟩,Z1578,Z2677,Z3521⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3581,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z948,(R Z4066 u106 106),Z948,Z948⟩,Z1693,(R (R Z2747 u113 113) u125 125)⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3783,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨(R u7 Z1130 7),Z4167,(R u7 Z1130 7),(R u7 Z1130 7)⟩,(R u7 Z1977 7),Z2854⟩,⟨⟨Z599,Z3908,Z599,Z599⟩,(R (R Z1370 u89 89) u123 123),Z2346,(R (R Z3206 u122 122) u125 125)⟩,⟨⟨(R Z790 u96 96),Z3985,(R Z790 u96 96),(R Z790 u96 96)⟩,Z1488,(R Z2565 u58 58),Z3385⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3623,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z991,Z4086,Z991,Z991⟩,(R u100 Z1829 100),Z2780⟩,⟨⟨Z437,Z3827,Z437,Z437⟩,(R u32 Z1174 32),(R Z2033 u36 36),(R Z2885 u64 64)⟩,⟨⟨(R u6 Z653 6),(R Z3930 u53 53),(R u6 Z653 6),(R u6 Z653 6)⟩,(R u32 Z1386 32),Z2398,(R (R Z3258 u123 123) u125 125)⟩,⟨⟨Z849,Z4007,Z849,Z849⟩,Z1525,Z2610,Z3441⟩⟩,⟨⟨⟨(R u6 Z262 6),Z3690,(R u6 Z262 6),(R u6 Z262 6)⟩,⟨Z1048,(R (R Z4135 u53 53) u109 109),Z1048,Z1048⟩,(R (R (R Z1900 u69 69) u97 97) u109 109),Z2802⟩,⟨⟨Z506,Z3862,Z506,Z506⟩,(R u57 Z1232 57),(R u44 Z2235 44),(R u57 Z2927 57)⟩,⟨⟨(R u7 Z694 7),Z3947,(R u7 Z694 7),(R u7 Z694 7)⟩,Z1411,(R u44 Z2446 44),(R Z3313 u96 96)⟩,⟨⟨Z882,Z4026,Z882,Z882⟩,(R u32 Z1544 32),Z2649,Z3498⟩⟩,⟨⟨⟨(R u7 Z295 7),Z3746,(R u7 Z295 7),(R u7 Z295 7)⟩,⟨(R u70 Z1095 70),Z4151,(R u70 Z1095 70),(R u70 Z1095 70)⟩,(R u70 Z1940 70),Z2834⟩,⟨⟨Z561,Z3884,Z561,Z561⟩,(R (R Z1317 u89 89) u122 122),(R Z2301 u41 41),(R u57 Z3124 57)⟩,⟨⟨(R u71 Z729 71),(R Z3969 u53 53),(R u71 Z729 71),(R u71 Z729 71)⟩,Z1454,(R u57 Z2490 57),Z3333⟩,⟨⟨Z916,Z4045,Z916,Z916⟩,(R Z1583 u96 96),(R u100 Z2681 100),Z3546⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u73 73) u97 97),Z3596,(R (R (R (R u65 Z34 65) u69 69) u73 73) u97 97),(R (R (R (R u65 Z34 65) u69 69) u73 73) u97 97)⟩,⟨Z952,Z4071,Z952,Z952⟩,(R Z1715 u36 36),(R (R Z2752 u113 113) u125 125)⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3789,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,(R u71 Z1146 71),(R u71 Z1993 71),Z2858⟩,⟨⟨(R (R (R Z628 u69 69) u73 73) u109 109),Z3912,(R (R (R Z628 u69 69) u73 73) u109 109),(R (R (R Z628 u69 69) u73 73) u109 109)⟩,(R (R Z1374 u89 89) u123 123),Z2371,Z3211⟩,⟨⟨(R u1 Z800 1),(R Z3993 u106 106),(R u1 Z800 1),(R u1 Z800 1)⟩,(R u32 Z1493 32),Z2583,Z3403⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3641,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1000,(R (R Z4114 u106 106) u109 109),Z1000,Z1000⟩,(R (R u100 Z1846 100) u108 108),Z2784⟩,⟨⟨Z459,Z3832,Z459,Z459⟩,Z1186,Z2051,Z2896⟩,⟨⟨(R u70 Z667 70),Z3934,(R u70 Z667 70),(R u70 Z667 70)⟩,Z1390,(R u107 Z2414 107),(R (R Z3263 u123 123) u125 125)⟩,⟨⟨Z858,Z4011,Z858,Z858⟩,(R Z1530 u96 96),Z2617,Z3456⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3708,(R u70 Z272 70),(R u70 Z272 70)⟩,⟨(R u6 Z1065 6),(R Z4139 u109 109),(R u6 Z1065 6),(R u6 Z1065 6)⟩,(R u6 Z1912 6),Z2806⟩,⟨⟨(R Z521 u73 73),Z3868,(R Z521 u73 73),(R Z521 u73 73)⟩,Z1269,(R u44 (R (R Z2245 u36 36) u43 43) 44),Z3096⟩,⟨⟨(R u7 Z701 7),Z3951,(R u7 Z701 7),(R u7 Z701 7)⟩,Z1421,Z2464,Z3317⟩,⟨⟨Z892,Z4030,Z892,Z892⟩,Z1552,Z2656,Z3506⟩⟩,⟨⟨⟨(R u71 Z302 71),Z3758,(R u71 Z302 71),(R u71 Z302 71)⟩,⟨(R u70 Z1103 70),Z4155,(R u70 Z1103 70),(R u70 Z1103 70)⟩,(R u70 Z1947 70),Z2838⟩,⟨⟨(R Z577 u108 108),Z3896,(R Z577 u108 108),(R Z577 u108 108)⟩,Z1322,Z2331,Z3178⟩,⟨⟨Z739,Z3973,Z739,Z739⟩,(R (R Z1476 u89 89) u125 125),(R u57 Z2503 57),Z3341⟩,⟨⟨Z925,Z4049,Z925,Z925⟩,(R u32 Z1595 32),(R u100 Z2685 100),Z3559⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3612,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z972,Z4075,Z972,Z972⟩,Z1746,Z2766⟩,⟨⟨(R u1 Z379 1),Z3813,(R u1 Z379 1),(R u1 Z379 1)⟩,(R u71 Z1153 71),(R u71 Z2000 71),Z2869⟩,⟨⟨(R u6 Z638 6),(R Z3922 u109 109),(R u6 Z638 6),(R u6 Z638 6)⟩,Z1378,(R (R Z2380 u106 106) u109 109),(R (R Z3234 u59 59) u64 64)⟩,⟨⟨(R u1 Z808 1),Z3999,(R u1 Z808 1),(R u1 Z808 1)⟩,Z1499,(R (R Z2591 u113 113) u122 122),Z3413⟩⟩,⟨⟨⟨(R Z163 u36 36),Z3651,(R Z163 u36 36),(R Z163 u36 36)⟩,⟨Z1004,(R (R Z4118 u53 53) u106 106),Z1004,Z1004⟩,(R (R u100 Z1850 100) u108 108),Z2788⟩,⟨⟨Z474,Z3839,Z474,Z474⟩,(R Z1210 u96 96),(R u44 Z2130 44),Z2906⟩,⟨⟨(R u70 Z674 70),Z3938,(R u70 Z674 70),(R u70 Z674 70)⟩,(R u32 Z1394 32),(R u107 Z2425 107),Z3295⟩,⟨⟨Z868,Z4015,Z868,Z868⟩,(R u32 Z1535 32),Z2639,Z3470⟩⟩,⟨⟨⟨(R u70 Z276 70),Z3725,(R u70 Z276 70),(R u70 Z276 70)⟩,⟨(R u6 Z1073 6),Z4143,(R u6 Z1073 6),(R u6 Z1073 6)⟩,(R u6 Z1920 6),Z2814⟩,⟨⟨(R u44 Z534 44),Z3876,(R u44 Z534 44),(R u44 Z534 44)⟩,Z1277,Z2279,(R (R (R Z3102 u108 108) u122 122) u123 123)⟩,⟨⟨Z709,(R Z3961 u109 109),Z709,Z709⟩,(R Z1426 u96 96),Z2471,Z3321⟩,⟨⟨Z898,Z4034,Z898,Z898⟩,Z1572,Z2665,Z3512⟩⟩,⟨⟨⟨(R u71 Z310 71),Z3762,(R u71 Z310 71),(R u71 Z310 71)⟩,⟨(R u7 Z1116 7),(R Z4159 u53 53),(R u7 Z1116 7),(R u7 Z1116 7)⟩,Z1958,Z2843⟩,⟨⟨Z581,Z3900,Z581,Z581⟩,(R Z1344 u59 59),Z2335,(R Z3182 u64 64)⟩,⟨⟨(R u32 Z751 32),Z3977,(R u32 Z751 32),(R u32 Z751 32)⟩,(R (R Z1480 u89 89) u125 125),Z2548,Z3372⟩,⟨⟨Z931,Z4056,Z931,Z931⟩,(R (R u32 Z1611 32) u64 64),(R u100 Z2689 100),Z3568⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3575,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z942,Z4061,Z942,Z942⟩,(R u1 Z1653 1),Z2695⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3778,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨(R u7 Z1126 7),Z4164,(R u7 Z1126 7),(R u7 Z1126 7)⟩,(R u7 Z1971 7),Z2849⟩,⟨⟨Z590,Z3905,Z590,Z590⟩,Z1353,Z2342,Z3200⟩,⟨⟨Z778,Z3982,Z778,Z778⟩,(R u32 Z1485 32),Z2560,Z3380⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3617,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z977,Z4083,Z977,Z977⟩,(R u100 Z1778 100),(R Z2776 u53 53)⟩,⟨⟨Z431,Z3824,Z431,Z431⟩,Z1167,Z2011,Z2882⟩,⟨⟨(R u6 Z648 6),Z3927,(R u6 Z648 6),(R u6 Z648 6)⟩,Z1383,Z2390,Z3246⟩,⟨⟨(R (R Z840 u89 89) u113 113),Z4004,(R (R Z840 u89 89) u113 113),(R (R Z840 u89 89) u113 113)⟩,Z1514,Z2598,Z3425⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3674,(R u6 Z257 6),(R u6 Z257 6)⟩,⟨Z1041,(R Z4132 u109 109),Z1041,Z1041⟩,Z1863,Z2794⟩,⟨⟨(R Z498 u43 43),Z3859,(R Z498 u43 43),(R Z498 u43 43)⟩,(R u57 Z1226 57),(R u107 (R u105 Z2211 105) 107),Z2911⟩,⟨⟨Z686,Z3944,Z686,Z686⟩,Z1405,Z2437,Z3304⟩,⟨⟨Z876,(R Z4023 u109 109),Z876,Z876⟩,(R u32 Z1540 32),(R (R Z2646 u113 113) u123 123),Z3489⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3735,(R u7 Z285 7),(R u7 Z285 7)⟩,⟨(R u70 Z1089 70),(R Z4148 u53 53),(R u70 Z1089 70),(R u70 Z1089 70)⟩,Z1926,(R Z2830 u53 53)⟩,⟨⟨Z548,Z3881,Z548,Z548⟩,(R Z1295 u58 58),(R Z2297 u41 41),(R u57 Z3112 57)⟩,⟨⟨(R u71 Z723 71),Z3966,(R u71 Z723 71),(R u71 Z723 71)⟩,Z1451,Z2485,Z3327⟩,⟨⟨Z907,Z4042,Z907,Z907⟩,Z1579,Z2678,Z3522⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3589,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z949,(R Z4068 u109 109),Z949,Z949⟩,Z1699,(R (R Z2748 u113 113) u125 125)⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3784,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,(R u71 Z1139 71),(R u7 Z1978 7),Z2855⟩,⟨⟨(R Z601 u5 5),Z3909,(R Z601 u5 5),(R Z601 u5 5)⟩,(R (R Z1371 u89 89) u123 123),Z2348,(R (R Z3207 u122 122) u125 125)⟩,⟨⟨Z792,Z3986,Z792,Z792⟩,Z1490,(R Z2566 u58 58),Z3386⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3632,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z992,Z4087,Z992,Z992⟩,(R u100 Z1831 100),Z2781⟩,⟨⟨Z440,Z3828,Z440,Z440⟩,Z1176,(R u100 Z2042 100),Z2887⟩,⟨⟨Z656,Z3931,Z656,Z656⟩,(R u32 Z1387 32),(R Z2404 u43 43),(R (R Z3259 u123 123) u125 125)⟩,⟨⟨Z852,Z4008,Z852,Z852⟩,Z1526,Z2613,Z3443⟩⟩,⟨⟨⟨(R u6 Z263 6),Z3691,(R u6 Z263 6),(R u6 Z263 6)⟩,⟨(R Z1051 u69 69),(R Z4136 u109 109),(R Z1051 u69 69),(R Z1051 u69 69)⟩,(R (R (R Z1903 u69 69) u97 97) u109 109),Z2803⟩,⟨⟨(R u107 Z507 107),Z3863,(R u107 Z507 107),(R u107 Z507 107)⟩,(R u57 Z1234 57),(R u44 Z2236 44),(R (R (R u57 (R Z2929 u41 41) 57) u58 58) u59 59)⟩,⟨⟨(R u7 Z695 7),Z3948,(R u7 Z695 7),(R u7 Z695 7)⟩,Z1415,(R u44 Z2448 44),(R Z3314 u96 96)⟩,⟨⟨Z884,(R Z4027 u53 53),Z884,Z884⟩,Z1547,Z2651,Z3500⟩⟩,⟨⟨⟨(R u7 Z297 7),Z3754,(R u7 Z297 7),(R u7 Z297 7)⟩,⟨(R u70 Z1097 70),Z4152,(R u70 Z1097 70),(R u70 Z1097 70)⟩,(R u70 Z1941 70),Z2835⟩,⟨⟨Z574,Z3885,Z574,Z574⟩,(R (R Z1318 u89 89) u122 122),(R Z2302 u41 41),Z3158⟩,⟨⟨(R u71 Z730 71),(R Z3970 u53 53),(R u71 Z730 71),(R u71 Z730 71)⟩,Z1456,(R u57 Z2496 57),Z3335⟩,⟨⟨Z919,Z4046,Z919,Z919⟩,(R Z1584 u96 96),Z2682,Z3547⟩⟩⟩,⟨⟨⟨⟨Z35,Z3602,Z35,Z35⟩,⟨Z953,(R Z4072 u53 53),Z953,Z953⟩,(R Z1716 u36 36),Z2753⟩,⟨⟨(R u1 Z370 1),Z3792,(R u1 Z370 1),(R u1 Z370 1)⟩,(R u71 Z1148 71),(R u71 Z1994 71),Z2859⟩,⟨⟨(R (R (R Z632 u69 69) u73 73) u109 109),(R Z3917 u106 106),(R (R (R Z632 u69 69) u73 73) u109 109),(R (R (R Z632 u69 69) u73 73) u109 109)⟩,Z1375,(R (R Z2376 u106 106) u109 109),Z3231⟩,⟨⟨(R u1 Z802 1),(R Z3994 u106 106),(R u1 Z802 1),(R u1 Z802 1)⟩,(R u32 Z1494 32),Z2586,Z3408⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3642,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1001,(R Z4115 u106 106),Z1001,Z1001⟩,(R (R u100 Z1847 100) u108 108),Z2785⟩,⟨⟨(R (R Z469 u73 73) u106 106),Z3833,(R (R Z469 u73 73) u106 106),(R (R Z469 u73 73) u106 106)⟩,Z1193,(R u100 Z2054 100),Z2899⟩,⟨⟨(R u70 Z668 70),Z3935,(R u70 Z668 70),(R u70 Z668 70)⟩,Z1391,(R u107 Z2415 107),Z3291⟩,⟨⟨Z860,Z4012,Z860,Z860⟩,(R Z1531 u96 96),(R Z2618 u59 59),Z3458⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3710,(R u70 Z273 70),(R u70 Z273 70)⟩,⟨(R u6 Z1067 6),Z4140,(R u6 Z1067 6),(R u6 Z1067 6)⟩,(R u6 Z1914 6),Z2811⟩,⟨⟨Z527,Z3873,Z527,Z527⟩,Z1271,(R u44 (R (R Z2247 u36 36) u43 43) 44),(R (R (R Z3099 u108 108) u122 122) u123 123)⟩,⟨⟨(R u7 Z703 7),Z3952,(R u7 Z703 7),(R u7 Z703 7)⟩,(R Z1422 u96 96),Z2465,Z3318⟩,⟨⟨Z894,Z4031,Z894,Z894⟩,Z1553,Z2658,Z3508⟩⟩,⟨⟨⟨(R u71 Z303 71),Z3759,(R u71 Z303 71),(R u71 Z303 71)⟩,⟨Z1105,Z4156,Z1105,Z1105⟩,(R u70 Z1949 70),Z2839⟩,⟨⟨(R Z578 u108 108),Z3897,(R Z578 u108 108),(R Z578 u108 108)⟩,Z1333,Z2332,(R (R Z3179 u58 58) u64 64)⟩,⟨⟨(R u32 Z742 32),Z3974,(R u32 Z742 32),(R u32 Z742 32)⟩,(R (R Z1477 u89 89) u125 125),Z2541,Z3351⟩,⟨⟨Z926,(R Z4052 u106 106),Z926,Z926⟩,(R u32 Z1601 32),Z2686,Z3563⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3613,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z973,Z4076,Z973,Z973⟩,Z1758,Z2767⟩,⟨⟨(R u1 Z385 1),Z3816,(R u1 Z385 1),(R u1 Z385 1)⟩,(R u71 Z1155 71),(R u71 Z2002 71),Z2872⟩,⟨⟨(R u6 Z641 6),Z3923,(R u6 Z641 6),(R u6 Z641 6)⟩,Z1379,Z2382,(R Z3235 u64 64)⟩,⟨⟨(R u1 Z811 1),Z4000,(R u1 Z811 1),(R u1 Z811 1)⟩,Z1500,(R (R Z2592 u113 113) u122 122),Z3415⟩⟩,⟨⟨⟨(R u100 Z187 100),Z3661,(R u100 Z187 100),(R u100 Z187 100)⟩,⟨(R (R Z1027 u5 5) u53 53),(R Z4119 u106 106),(R (R Z1027 u5 5) u53 53),(R (R Z1027 u5 5) u53 53)⟩,(R (R u100 Z1851 100) u108 108),Z2790⟩,⟨⟨Z477,Z3840,Z477,Z477⟩,(R Z1213 u96 96),(R u44 Z2132 44),Z2907⟩,⟨⟨(R u70 Z676 70),Z3939,(R u70 Z676 70),(R u70 Z676 70)⟩,Z1395,(R u107 Z2427 107),Z3296⟩,⟨⟨Z870,Z4016,Z870,Z870⟩,(R u32 Z1536 32),(R (R Z2641 u113 113) u123 123),Z3471⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3726,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨(R u6 Z1074 6),Z4144,(R u6 Z1074 6),(R u6 Z1074 6)⟩,(R u6 Z1921 6),Z2815⟩,⟨⟨(R u44 Z537 44),Z3877,(R u44 Z537 44),(R u44 Z537 44)⟩,(R Z1291 u58 58),Z2280,(R (R Z3103 u108 108) u123 123)⟩,⟨⟨(R u71 Z714 71),(R Z3962 u109 109),(R u71 Z714 71),(R u71 Z714 71)⟩,(R Z1427 u96 96),Z2475,Z3322⟩,⟨⟨Z900,(R Z4037 u106 106),Z900,Z900⟩,Z1573,Z2674,Z3515⟩⟩,⟨⟨⟨(R u71 Z311 71),Z3763,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨(R u7 Z1118 7),(R Z4160 u53 53),(R u7 Z1118 7),(R u7 Z1118 7)⟩,(R u7 Z1962 7),Z2844⟩,⟨⟨Z583,Z3901,Z583,Z583⟩,(R Z1345 u59 59),Z2336,(R Z3183 u58 58)⟩,⟨⟨(R u32 Z755 32),Z3978,(R u32 Z755 32),(R u32 Z755 32)⟩,Z1481,Z2551,Z3373⟩,⟨⟨Z933,Z4057,Z933,Z933⟩,(R (R u32 Z1612 32) u64 64),(R u100 Z2690 100),Z3569⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3577,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z945,Z4062,Z945,Z945⟩,(R u1 Z1659 1),Z2729⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3780,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨(R u7 Z1127 7),Z4165,(R u7 Z1127 7),(R u7 Z1127 7)⟩,(R u7 Z1974 7),Z2850⟩,⟨⟨Z593,Z3906,Z593,Z593⟩,Z1354,Z2343,Z3204⟩,⟨⟨(R Z786 u96 96),Z3983,(R Z786 u96 96),(R Z786 u96 96)⟩,Z1486,(R Z2562 u58 58),Z3382⟩⟩,⟨⟨⟨Z88,Z3619,Z88,Z88⟩,⟨Z985,Z4084,Z985,Z985⟩,(R u107 (R u100 Z1780 100) 107),(R Z2777 u53 53)⟩,⟨⟨Z433,Z3825,Z433,Z433⟩,(R u32 Z1168 32),Z2019,(R Z2883 u64 64)⟩,⟨⟨(R u6 Z650 6),Z3928,(R u6 Z650 6),(R u6 Z650 6)⟩,Z1384,Z2392,Z3247⟩,⟨⟨Z845,(R Z4005 u53 53),Z845,Z845⟩,Z1516,Z2601,Z3427⟩⟩,⟨⟨⟨(R u6 Z259 6),Z3680,(R u6 Z259 6),(R u6 Z259 6)⟩,⟨Z1043,(R Z4133 u109 109),Z1043,Z1043⟩,(R (R Z1875 u5 5) u53 53),Z2796⟩,⟨⟨(R Z499 u43 43),Z3860,(R Z499 u43 43),(R Z499 u43 43)⟩,(R u57 Z1229 57),(R u107 Z2214 107),(R u57 Z2923 57)⟩,⟨⟨(R u7 Z688 7),Z3945,(R u7 Z688 7),(R u7 Z688 7)⟩,Z1409,(R u44 Z2440 44),Z3307⟩,⟨⟨Z878,Z4024,Z878,Z878⟩,(R u32 Z1541 32),Z2647,Z3491⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3737,(R u7 Z286 7),(R u7 Z286 7)⟩,⟨(R u70 Z1091 70),Z4149,(R u70 Z1091 70),(R u70 Z1091 70)⟩,(R u70 Z1935 70),(R Z2832 u53 53)⟩,⟨⟨Z556,Z3882,Z556,Z556⟩,Z1307,(R Z2298 u41 41),(R u57 Z3117 57)⟩,⟨⟨(R u71 Z726 71),Z3967,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1452,(R Z2486 u108 108),Z3328⟩,⟨⟨Z911,(R Z4043 u53 53),Z911,Z911⟩,(R Z1581 u96 96),(R u100 Z2679 100),Z3524⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3591,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z950,Z4069,Z950,Z950⟩,Z1701,(R Z2750 u125 125)⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3786,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,(R u71 Z1142 71),Z1979,Z2856⟩,⟨⟨(R Z602 u5 5),Z3910,(R Z602 u5 5),(R Z602 u5 5)⟩,(R (R Z1372 u89 89) u123 123),Z2351,(R (R Z3209 u122 122) u125 125)⟩,⟨⟨(R u1 Z795 1),Z3987,(R u1 Z795 1),(R u1 Z795 1)⟩,Z1491,(R Z2567 u58 58),Z3388⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3633,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z998,Z4088,Z998,Z998⟩,(R u100 Z1832 100),Z2782⟩,⟨⟨Z442,Z3829,Z442,Z442⟩,(R u32 Z1178 32),Z2045,Z2888⟩,⟨⟨(R u70 Z661 70),Z3932,(R u70 Z661 70),(R u70 Z661 70)⟩,(R u32 Z1388 32),(R Z2407 u43 43),(R (R Z3260 u123 123) u125 125)⟩,⟨⟨Z854,Z4009,Z854,Z854⟩,(R Z1528 u96 96),(R Z2615 u59 59),Z3445⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3696,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨(R Z1053 u69 69),(R Z4137 u109 109),(R Z1053 u69 69),(R Z1053 u69 69)⟩,Z1905,Z2804⟩,⟨⟨(R u107 Z510 107),Z3864,(R u107 Z510 107),(R u107 Z510 107)⟩,(R u57 Z1235 57),(R u44 Z2239 44),Z3052⟩,⟨⟨(R u7 Z697 7),Z3949,(R u7 Z697 7),(R u7 Z697 7)⟩,Z1416,(R u44 Z2453 44),(R Z3315 u96 96)⟩,⟨⟨Z886,Z4028,Z886,Z886⟩,Z1549,Z2652,Z3501⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z3756,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨(R u70 Z1100 70),(R Z4153 u53 53),(R u70 Z1100 70),(R u70 Z1100 70)⟩,(R u70 Z1944 70),Z2836⟩,⟨⟨(R Z575 u108 108),Z3886,(R Z575 u108 108),(R Z575 u108 108)⟩,(R (R Z1319 u89 89) u122 122),Z2329,Z3166⟩,⟨⟨(R u71 Z732 71),Z3971,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1457,(R u57 Z2497 57),Z3337⟩,⟨⟨Z921,Z4047,Z921,Z921⟩,(R Z1585 u96 96),(R u100 Z2683 100),Z3550⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3606,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z958,Z4073,Z958,Z958⟩,(R u100 Z1731 100),Z2764⟩,⟨⟨(R u1 Z373 1),Z3810,(R u1 Z373 1),(R u1 Z373 1)⟩,(R u71 Z1150 71),(R u71 Z1997 71),Z2862⟩,⟨⟨Z633,(R Z3918 u106 106),Z633,Z633⟩,(R u32 Z1376 32),(R (R Z2377 u106 106) u109 109),(R (R Z3232 u59 59) u64 64)⟩,⟨⟨(R u1 Z804 1),(R Z3997 u109 109),(R u1 Z804 1),(R u1 Z804 1)⟩,(R u32 Z1496 32),(R (R Z2588 u113 113) u122 122),Z3410⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3644,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1002,(R Z4116 u106 106),Z1002,Z1002⟩,(R u100 Z1848 100),Z2786⟩,⟨⟨(R (R Z471 u73 73) u106 106),Z3835,(R (R Z471 u73 73) u106 106),(R (R Z471 u73 73) u106 106)⟩,Z1196,Z2061,Z2900⟩,⟨⟨(R u70 Z670 70),Z3936,(R u70 Z670 70),(R u70 Z670 70)⟩,(R u32 Z1392 32),Z2416,Z3292⟩,⟨⟨Z863,Z4013,Z863,Z863⟩,(R Z1533 u96 96),(R Z2619 u59 59),Z3465⟩⟩,⟨⟨⟨(R u70 Z274 70),Z3712,(R u70 Z274 70),(R u70 Z274 70)⟩,⟨(R u6 Z1069 6),Z4141,(R u6 Z1069 6),(R u6 Z1069 6)⟩,(R u6 Z1915 6),Z2812⟩,⟨⟨Z528,Z3874,Z528,Z528⟩,Z1274,(R u44 (R (R Z2248 u36 36) u43 43) 44),(R (R Z3100 u122 122) u123 123)⟩,⟨⟨(R u7 Z704 7),(R Z3957 u106 106),(R u7 Z704 7),(R u7 Z704 7)⟩,(R Z1423 u96 96),Z2469,Z3319⟩,⟨⟨Z895,Z4032,Z895,Z895⟩,Z1560,Z2660,Z3509⟩⟩,⟨⟨⟨(R u71 Z308 71),Z3760,(R u71 Z308 71),(R u71 Z308 71)⟩,⟨Z1110,Z4157,Z1110,Z1110⟩,(R u70 Z1950 70),Z2840⟩,⟨⟨(R Z579 u108 108),Z3898,(R Z579 u108 108),(R Z579 u108 108)⟩,Z1336,Z2333,(R (R Z3180 u58 58) u64 64)⟩,⟨⟨(R u32 Z745 32),Z3975,(R u32 Z745 32),(R u32 Z745 32)⟩,(R Z1478 u125 125),Z2542,Z3352⟩,⟨⟨Z928,(R Z4054 u109 109),Z928,Z928⟩,(R (R u32 Z1609 32) u64 64),(R u100 Z2687 100),Z3564⟩⟩⟩,⟨⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3614,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z974,(R Z4079 u106 106),Z974,Z974⟩,(R (R Z1768 u36 36) u43 43),Z2768⟩,⟨⟨(R Z391 u41 41),Z3817,(R Z391 u41 41),(R Z391 u41 41)⟩,(R u71 Z1156 71),(R u71 Z2003 71),Z2875⟩,⟨⟨(R u6 Z642 6),Z3924,(R u6 Z642 6),(R u6 Z642 6)⟩,(R u32 Z1380 32),Z2384,(R (R Z3236 u59 59) u64 64)⟩,⟨⟨(R u65 Z821 65),Z4001,(R u65 Z821 65),(R u65 Z821 65)⟩,Z1506,(R Z2593 u122 122),Z3417⟩⟩,⟨⟨⟨Z188,Z3663,Z188,Z188⟩,⟨Z1035,(R Z4120 u106 106),Z1035,Z1035⟩,Z1852,Z2791⟩,⟨⟨Z480,Z3841,Z480,Z480⟩,(R u57 Z1220 57),(R (R Z2142 u41 41) u58 58),Z2908⟩,⟨⟨(R u70 Z677 70),Z3941,(R u70 Z677 70),(R u70 Z677 70)⟩,Z1399,(R Z2432 u109 109),Z3298⟩,⟨⟨Z871,Z4017,Z871,Z871⟩,(R u32 Z1537 32),(R (R Z2642 u113 113) u123 123),Z3472⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3727,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨(R u6 Z1076 6),Z4145,(R u6 Z1076 6),(R u6 Z1076 6)⟩,(R u6 Z1923 6),Z2823⟩,⟨⟨(R u44 Z540 44),Z3878,(R u44 Z540 44),(R u44 Z540 44)⟩,(R Z1292 u58 58),Z2284,(R (R Z3104 u108 108) u122 122)⟩,⟨⟨(R u71 Z717 71),Z3963,(R u71 Z717 71),(R u71 Z717 71)⟩,Z1428,(R Z2482 u108 108),Z3323⟩,⟨⟨Z902,(R Z4039 u109 109),Z902,Z902⟩,Z1575,Z2675,Z3517⟩⟩,⟨⟨⟨(R u71 Z312 71),Z3764,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨(R u7 Z1120 7),(R Z4161 u53 53),(R u7 Z1120 7),(R u7 Z1120 7)⟩,(R u7 Z1965 7),Z2845⟩,⟨⟨Z584,Z3902,Z584,Z584⟩,(R Z1346 u59 59),Z2337,(R (R Z3184 u58 58) u64 64)⟩,⟨⟨(R u32 Z758 32),Z3979,(R u32 Z758 32),(R u32 Z758 32)⟩,(R u32 Z1482 32),Z2553,Z3375⟩,⟨⟨Z935,(R Z4058 u53 53),Z935,Z935⟩,(R (R u32 Z1613 32) u64 64),Z2691,Z3570⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2471401 ok2471401)
