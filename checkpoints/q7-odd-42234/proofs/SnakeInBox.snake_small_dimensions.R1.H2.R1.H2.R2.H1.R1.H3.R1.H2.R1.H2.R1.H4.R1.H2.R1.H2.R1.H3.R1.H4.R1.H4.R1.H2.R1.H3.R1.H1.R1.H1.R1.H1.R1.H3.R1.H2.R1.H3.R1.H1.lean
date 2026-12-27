import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1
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
private def s2458208 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 69826438324303) (lf 286725) (lf 286725)) (node (lf 95119098552483) (lf 3309923) (lf 95119098552483) (lf 95119098552483)) (node (lf 106115557138605) (lf 16644784248) (lf 106115557138605) (lf 106115557138605)) (lf 990910679573217428)) (node (node (lf 9961593105864873607174) (lf 14020088513050138345532) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 102815948431523) (lf 12080685108) (lf 102815948431523) (lf 102815948431523)) (lf 9445602264933595480224) (lf 999920078253801626)) (node (node (lf 100615985488019) (lf 3293449) (lf 100615985488019) (lf 100615985488019)) (node (lf 3691405347) (lf 11274616849) (lf 3691405347) (lf 3691405347)) (lf 127007486173379) (lf 9371954918370892693662)) (node (node (lf 14832607389) (lf 3473719) (lf 14832607389) (lf 14832607389)) (node (lf 66524279136297) (lf 116560447045686) (lf 66524279136297) (lf 66524279136297)) (lf 7449747535) (lf 125909249589412))) (node (node (node (lf 873787397950718084) (lf 131407411994831) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 56627600613411) (lf 3457387) (lf 56627600613411) (lf 56627600613411)) (node (lf 69823216705591) (lf 138553901154406) (lf 69823216705591) (lf 69823216705591)) (lf 122609976631495)) (node (node (lf 1187977) (lf 141304358887647) (lf 1187977) (lf 1187977)) (node (lf 7315267629) (lf 15301640197) (lf 7315267629) (lf 7315267629)) (lf 14161600707) (lf 123709890977949)) (node (node (lf 12416360585) (lf 3277077) (lf 12416360585) (lf 12416360585)) (node (lf 33538661834789) (lf 1785873) (lf 33538661834789) (lf 33538661834789)) (lf 114912455614661) (lf 123710025113761)) (node (node (lf 14966595743) (lf 3547567) (lf 14966595743) (lf 14966595743)) (node (lf 136902151184565) (lf 125356808634426) (lf 136902151184565) (lf 136902151184565)) (lf 8781650092566125297862) (lf 130857387704486))) (node (node (node (lf 1237127) (lf 17181573296) (lf 1237127) (lf 1237127)) (node (lf 100617059360931) (lf 3408249) (lf 100617059360931) (lf 100617059360931)) (lf 140200686117023) (lf 66526963769429)) (node (node (lf 12013723795) (lf 17249067201) (lf 12013723795) (lf 12013723795)) (node (lf 4228243495) (lf 11274616839) (lf 4228243495) (lf 4228243495)) (lf 112713432342723) (lf 9298167940976811278492)) (node (node (lf 120407194837147) (lf 3359011) (lf 120407194837147) (lf 120407194837147)) (node (lf 846777897163571364) (lf 98967321215016) (lf 846777897163571364) (lf 846777897163571364)) (lf 120410282221763) (lf 7181475939)) (node (node (lf 15100813469) (lf 3490125) (lf 15100813469) (lf 15100813469)) (node (lf 105016045559987) (lf 17047224446) (lf 105016045559987) (lf 105016045559987)) (lf 1728595) (lf 1621361843262521384))) (node (node (node (lf 1286289) (lf 17181909208) (lf 1286289) (lf 1286289)) (node (lf 6789194545579406164104) (lf 3383707) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 141300197744829) (lf 136903762026697)) (node (node (lf 12147990677) (lf 3219847) (lf 12147990677) (lf 12147990677)) (node (lf 106114751783085) (lf 1785863) (lf 106114751783085) (lf 106114751783085)) (lf 56629748359235) (lf 123710025162959)) (node (node (lf 2214830101) (lf 3195179) (lf 2214830101) (lf 2214830101)) (node (lf 11437233557518980268054) (lf 102266661453876) (lf 11437233557518980268054) (lf 11437233557518980268054)) (lf 6241787981) (lf 15772442819)) (node (node (lf 15235063971) (lf 3408215) (lf 15235063971) (lf 15235063971)) (node (lf 33539064504349) (lf 128657088397396) (lf 33539064504349) (lf 33539064504349)) (lf 1744981) (lf 131407411765419)))) (node (node (node (node (lf 548883) (lf 13503516619794991923246) (lf 548883) (lf 548883)) (node (lf 125905692565667) (lf 3424613) (lf 125905692565667) (lf 125905692565667)) (node (lf 139101174472861) (lf 126458870415456) (lf 139101174472861) (lf 139101174472861)) (lf 1761367)) (node (node (lf 1302663) (lf 17181941948) (lf 1302663) (lf 1302663)) (node (lf 129204361715875) (lf 12483338298) (lf 129204361715875) (lf 129204361715875)) (lf 4765294659) (lf 53332555767885)) (node (node (lf 7896026205551422750854) (lf 3260685) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 12550840499) (lf 12214255633) (lf 12550840499) (lf 12550840499)) (lf 8486430125394151096454) (lf 53332690018385)) (node (node (lf 2214846487) (lf 3227961) (lf 2214846487) (lf 2214846487)) (node (lf 106115288719541) (lf 125356540198966) (lf 106115288719541) (lf 106115288719541)) (lf 7449862223) (lf 6913024071))) (node (node (node (lf 303109) (lf 140203773452495) (lf 303109) (lf 303109)) (node (lf 30239724199971) (lf 3285391) (lf 30239724199971) (lf 30239724199971)) (node (lf 69823216672799) (lf 139653681234026) (lf 69823216672799) (lf 69823216672799)) (lf 999917878962176150)) (node (node (lf 1204243) (lf 140754603065566) (lf 1204243) (lf 1204243)) (node (lf 11879686315) (lf 15704342533) (lf 11879686315) (lf 11879686315)) (lf 8338874188302428700867) (lf 139103053766861)) (node (node (lf 14563942537) (lf 3277079) (lf 14563942537) (lf 14563942537)) (node (lf 33538930286613) (lf 15301640209) (lf 33538930286613) (lf 33538930286613)) (lf 119311039013061) (lf 141302345474257)) (node (node (lf 12819095703) (lf 3342661) (lf 12819095703) (lf 12819095703)) (node (lf 12953526441) (lf 138550948364346) (lf 12953526441) (lf 12953526441)) (lf 53331750395977) (lf 1071983720075411622))) (node (node (node (lf 9740061023700435124228) (lf 811091) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 6715398561535624495238) (lf 3506553) (lf 6715398561535624495238) (lf 6715398561535624495238)) (lf 140200551866543) (lf 119311441764553)) (node (node (lf 1220629) (lf 141304224751809) (lf 1220629) (lf 1220629)) (node (lf 11879702695) (lf 12214255623) (lf 11879702695) (lf 11879702695)) (lf 125907840311491) (lf 53332690001999)) (node (node (lf 102815008776339) (lf 3178789) (lf 102815008776339) (lf 102815008776339)) (node (lf 846777897163456660) (lf 109962437656616) (lf 846777897163456660) (lf 846777897163456660)) (lf 129206509461699) (lf 6913024067)) (node (node (lf 1335331) (lf 3244369) (lf 1335331) (lf 1335331)) (node (lf 103916399648923) (lf 123158724870216) (lf 103916399648923) (lf 103916399648923)) (lf 5839151171) (lf 59930565173323))) (node (node (node (lf 1679493) (lf 140754200232120) (lf 1679493) (lf 1679493)) (node (lf 828759099802173576) (lf 3506559) (lf 828759099802173576) (lf 828759099802173576)) (lf 141300197744817) (lf 15101272265)) (node (node (lf 7822230220957683957892) (lf 3293443) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 12953460911) (lf 15301640199) (lf 12953460911) (lf 12953460911)) (lf 56630687883331) (lf 140202833862815)) (node (node (lf 6241361941) (lf 3178801) (lf 6241361941) (lf 6241361941)) (node (lf 101717107859607) (lf 117659824472116) (lf 101717107859607) (lf 101717107859607)) (lf 7315628109) (lf 7315693667)) (node (node (lf 12013887651) (lf 3178845) (lf 12013887651) (lf 12013887651)) (node (lf 68723570810925) (lf 14631485526) (lf 68723570810925) (lf 68723570810925)) (lf 51133264076821) (lf 130857655943338)))) (node (node (node (node (lf 1335429) (lf 16040943823) (lf 1335429) (lf 1335429)) (node (lf 125906229469349) (lf 3424615) (lf 125906229469349) (lf 125906229469349)) (node (lf 9298023808194401697964) (lf 139653010145376) (lf 9298023808194401697964) (lf 9298023808194401697964)) (lf 52232641372183)) (node (node (lf 1695903) (lf 140754468700348) (lf 1695903) (lf 1695903)) (node (lf 1053937981860438178) (lf 14227767301) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 5570617411) (lf 68725987057693)) (node (node (lf 14563860629) (lf 3211535) (lf 14563860629) (lf 14563860629)) (node (lf 12282388643) (lf 1572881) (lf 12282388643) (lf 12282388643)) (lf 48933166964805) (lf 12986944728738600452128)) (node (node (lf 4228112411) (lf 3440955) (lf 4228112411) (lf 4228112411)) (node (lf 106115288719529) (lf 138550679928886) (lf 106115288719529) (lf 106115288719529)) (lf 14966989007) (lf 61029808365607))) (node (node (node (lf 1351813) (lf 17248936113) (lf 1351813) (lf 1351813)) (node (lf 88859811120685952419553286) (lf 3359091) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (lf 106115691405495) (lf 1777753)) (node (node (lf 1812127763) (lf 140203706269886) (lf 1812127763) (lf 1812127763)) (node (lf 12685025453) (lf 16912449541) (lf 12685025453) (lf 12685025453)) (lf 46734412161093) (lf 123709890928797)) (node (node (lf 972878685320429716) (lf 3244315) (lf 972878685320429716) (lf 972878685320429716)) (node (lf 11363446580124630417428) (lf 15704342545) (lf 11363446580124630417428) (lf 11363446580124630417428)) (lf 936859236700815496) (lf 9445746397716005191888)) (node (node (lf 1318945) (lf 3342663) (lf 1318945) (lf 1318945)) (node (lf 9150449853405433594024) (lf 14362869846) (lf 9150449853405433594024) (lf 9150449853405433594024)) (lf 123709085573321) (lf 8121016393))) (node (node (node (lf 237585) (lf 1859795) (lf 237585) (lf 237585)) (node (lf 2751782949) (lf 3375485) (lf 2751782949) (lf 2751782949)) (lf 7084410014100092207262) (lf 136904298930391)) (node (node (lf 10182836931262867980292) (lf 17249018081) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 12819226795) (lf 1572871) (lf 12819226795) (lf 12819226795)) (lf 125908377215173) (lf 69825498701855)) (node (node (lf 837756402579759250) (lf 3211559) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 34638441930791) (lf 123156577386536) (lf 34638441930791) (lf 34638441930791)) (lf 1053955576194228418) (lf 106993846205060452603936802)) (node (node (lf 2886000675) (lf 3277139) (lf 2886000675) (lf 2886000675)) (node (lf 102816351084699) (lf 136352864600136) (lf 102816351084699) (lf 102816351084699)) (lf 14698586323) (lf 109412288176133265261609034))) (node (node (node (lf 918828892453732484) (lf 8523833451) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 58827026554915) (lf 1106053) (lf 58827026554915) (lf 58827026554915)) (lf 106115557105825) (lf 122610379350227)) (node (node (lf 10256632915856606773254) (lf 3449251) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 12953460905) (lf 15704342535) (lf 12953460905) (lf 12953460905)) (lf 98531217821732469624815622) (lf 140202699612367)) (node (node (lf 10537361557) (lf 3391797) (lf 10537361557) (lf 10537361557)) (node (lf 855785096552530086) (lf 126455917625396) (lf 855785096552530086) (lf 855785096552530086)) (lf 14832738507) (lf 7315693637)) (node (node (lf 29139809902627) (lf 3318163) (lf 29139809902627) (lf 29139809902627)) (node (lf 106115557187757) (lf 128657222615126) (lf 106115557187757) (lf 106115557187757)) (lf 12544182333624451366932) (lf 68726792478797)))) (node (node (node (node (lf 1597575) (lf 16040911023) (lf 1597575) (lf 1597575)) (node (lf 8412526037914533249156) (lf 3260777) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 9298023808193998979228) (lf 138553766936676) (lf 9298023808193998979228) (lf 9298023808193998979228)) (lf 12617996333166656798742)) (node (node (lf 139273) (lf 1720444884832075838) (lf 139273) (lf 139273)) (node (lf 1417261) (lf 1785861) (lf 1417261) (lf 1417261)) (lf 13624713411) (lf 12839492372788570325020)) (node (node (lf 14563860617) (lf 3326223) (lf 14563860617) (lf 14563860617)) (node (lf 6863008549520194945170) (lf 14227767313) (lf 6863008549520194945170) (lf 6863008549520194945170)) (lf 5973286983) (lf 141302345490653)) (node (node (lf 6375858207) (lf 3162431) (lf 6375858207) (lf 6375858207)) (node (lf 136901614297257) (lf 116560715481146) (lf 136901614297257) (lf 136901614297257)) (lf 16040714443) (lf 131407143526567))) (node (node (node (lf 188423) (lf 17181819056) (lf 188423) (lf 188423)) (node (lf 127004935774371) (lf 3506547) (lf 127004935774371) (lf 127004935774371)) (lf 106115691372719) (lf 53332287348809)) (node (node (lf 10403094675) (lf 17249067257) (lf 10403094675) (lf 10403094675)) (node (lf 7449485359) (lf 139271) (lf 7449485359) (lf 7449485359)) (lf 97926090784102505085681668) (lf 139103053717661)) (node (node (lf 1269787) (lf 3211553) (lf 1269787) (lf 1269787)) (node (lf 103915996995733) (lf 16912449553) (lf 103915996995733) (lf 103915996995733)) (lf 1663051) (lf 9445746397715736690848)) (node (node (lf 12953329823) (lf 3162443) (lf 12953329823) (lf 12953329823)) (node (lf 94905178124558541550665770) (lf 15436611686) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (lf 14027432137) (lf 8120999977))) (node (node (node (lf 368669) (lf 2039929) (lf 368669) (lf 368669)) (node (lf 101716168335525) (lf 3473789) (lf 101716168335525) (lf 101716168335525)) (lf 9371810785588483047582) (lf 16711885015)) (node (node (lf 14295408787) (lf 9482770506747171569856) (lf 14295408787) (lf 14295408787)) (node (lf 16040583343) (lf 14227767303) (lf 16040583343) (lf 16040583343)) (lf 8412670172895966150788) (lf 123710025195735)) (node (node (lf 2214830107) (lf 3408169) (lf 2214830107) (lf 2214830107)) (node (lf 34638307680279) (lf 136350717116456) (lf 34638307680279) (lf 34638307680279)) (lf 5167996997) (lf 15369789603)) (node (node (lf 87650737709102135901454371) (lf 3424597) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (node (lf 846779546229620890) (lf 14631469140) (lf 846779546229620890) (lf 846779546229620890)) (lf 14430134467) (lf 109412288167125515646877738))) (node (node (node (lf 253959) (lf 68726792364093) (lf 253959) (lf 253959)) (node (lf 10994736874783114616866) (lf 1187973) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 141300197630113) (lf 121510733439131)) (node (node (lf 14429642899) (lf 3383707) (lf 14429642899) (lf 14429642899)) (node (lf 3959857203) (lf 16912449543) (lf 3959857203) (lf 3959857203)) (lf 118211393167559) (lf 9371954918371161194702)) (node (node (lf 12684894365) (lf 3522869) (lf 12684894365) (lf 12684894365)) (node (lf 855784546461073558) (lf 139650057355316) (lf 855784546461073558) (lf 855784546461073558)) (lf 990906280989769924) (lf 125909316706469)) (node (node (lf 55528894308389) (lf 3490145) (lf 55528894308389) (lf 55528894308389)) (node (lf 103916399665309) (lf 15034171488) (lf 103916399665309) (lf 103916399665309)) (lf 121510599237829) (lf 13429720636300764741676))))) (node (node (node (node (node (lf 548869) (lf 69826438324271) (lf 548869) (lf 548869)) (node (lf 99517145063587) (lf 3342691) (lf 99517145063587) (lf 99517145063587)) (node (lf 106115557138589) (lf 16913219708) (lf 106115557138589) (lf 106115557138589)) (lf 972894631594852500)) (node (node (lf 1302673) (lf 1711436585126035516) (lf 1302673) (lf 1302673)) (node (lf 129204227498147) (lf 12214255621) (lf 129204227498147) (lf 129204227498147)) (lf 9445602264933327044768) (lf 990912328639266970)) (node (node (lf 118208171532435) (lf 3178765) (lf 118208171532435) (lf 118208171532435)) (node (lf 3691405331) (lf 11275477032) (lf 3691405331) (lf 3691405331)) (lf 127008023044291) (lf 9371950412022486253726)) (node (node (lf 8117414157133615939732) (lf 3506487) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 66524279119913) (lf 117659958689846) (lf 66524279119913) (lf 66524279119913)) (lf 6375989323) (lf 15369535652))) (node (node (node (lf 1089541) (lf 131407411994799) (lf 1089541) (lf 1089541)) (node (lf 30239724216359) (lf 3309933) (lf 30239724216359) (lf 30239724216359)) (node (lf 69823216705583) (lf 139653412798566) (lf 69823216705583) (lf 69823216705583)) (lf 118211661586583)) (node (node (lf 1319057) (lf 141304358887615) (lf 1319057) (lf 1319057)) (node (lf 4094009381) (lf 15301910628) (lf 4094009381) (lf 4094009381)) (lf 15235342531) (lf 121510733455565)) (node (node (lf 14563844233) (lf 3162391) (lf 14563844233) (lf 14563844233)) (node (lf 33538661834773) (lf 1786001) (lf 33538661834773) (lf 33538661834773)) (lf 110514274869385) (lf 123709890961617)) (node (node (lf 10671579287) (lf 3178821) (lf 10671579287) (lf 10671579287)) (node (lf 12416622761) (lf 126456320278586) (lf 12416622761) (lf 12416622761)) (lf 1712209) (lf 1071983720075411622))) (node (node (node (lf 1368199) (lf 1007715) (lf 1368199) (lf 1368199)) (node (lf 127005338427555) (lf 3424633) (lf 127005338427555) (lf 127005338427555)) (lf 105015911309487) (lf 66526426865737)) (node (node (lf 14161207443) (lf 141304358772929) (lf 14161207443) (lf 14161207443)) (node (lf 7449468967) (lf 11275395112) (lf 7449468967) (lf 7449468967)) (lf 117111478853827) (lf 9298154428528259072156)) (node (node (lf 102814874558611) (lf 3457315) (lf 102814874558611) (lf 102814874558611)) (node (lf 846777897163571348) (lf 100066832859176) (lf 846777897163571348) (lf 846777897163571348)) (lf 129206375243971) (lf 6778806339)) (node (node (lf 123708011454621) (lf 3490127) (lf 123708011454621) (lf 123708011454621)) (node (lf 105016045559979) (lf 116561655005256) (lf 105016045559979) (lf 105016045559979)) (lf 5839167571) (lf 1925227))) (node (node (node (lf 1417361) (lf 17181909176) (lf 1417361) (lf 1417361)) (node (lf 828759099802173604) (lf 3408255) (lf 828759099802173604) (lf 828759099802173604)) (lf 106115691389105) (lf 14564368585)) (node (node (lf 14295474325) (lf 3227907) (lf 14295474325) (lf 14295474325)) (node (lf 11879702701) (lf 1785991) (lf 11879702701) (lf 11879702701)) (lf 47834058006599) (lf 140202833862871)) (node (node (lf 4093911069) (lf 3244331) (lf 4093911069) (lf 4093911069)) (node (lf 11437260579666835849238) (lf 12886376500) (lf 11437260579666835849238) (lf 11437260579666835849238)) (lf 7315529805) (lf 15772442787)) (node (node (lf 11476983971) (lf 3424599) (lf 11476983971) (lf 11476983971)) (node (lf 68723570860085) (lf 136353669906516) (lf 68723570860085) (lf 68723570860085)) (lf 48933972369429) (lf 129207851638955)))) (node (node (node (node (lf 548899) (lf 13503584176538181550126) (lf 548899) (lf 548899)) (node (lf 125906229436579) (lf 3457381) (lf 125906229436579) (lf 125906229436579)) (node (lf 139100905971885) (lf 128657893703776) (lf 139100905971885) (lf 139100905971885)) (lf 52232775720983)) (node (node (lf 1433735) (lf 140754468700348) (lf 1433735) (lf 1433735)) (node (lf 129205167055019) (lf 1572869) (lf 129205167055019) (lf 129205167055019)) (lf 5033730115) (lf 68725987057749)) (node (node (lf 10805764245) (lf 3293453) (lf 10805764245) (lf 10805764245)) (node (lf 12148170915) (lf 12215001142) (lf 12148170915) (lf 12148170915)) (lf 8486466157489704943750) (lf 53332555800657)) (node (node (lf 4228128799) (lf 3277113) (lf 4228128799) (lf 4228128799)) (node (lf 101717107974313) (lf 126456051843126) (lf 101717107974313) (lf 101717107974313)) (lf 100949364644900102929465414) (lf 7449927751))) (node (node (node (lf 565253) (lf 140203773452463) (lf 565253) (lf 565253)) (node (lf 56628540137507) (lf 3309935) (lf 56628540137507) (lf 56628540137507)) (node (lf 11732412989545260630046) (lf 138555109113976) (lf 11732412989545260630046) (lf 11732412989545260630046)) (lf 972895731106496662)) (node (node (lf 1543675923) (lf 140754603065534) (lf 1543675923) (lf 1543675923)) (node (lf 11611234469) (lf 15704563818) (lf 11611234469) (lf 11611234469)) (lf 1613893) (lf 139103053766813)) (node (node (lf 14564139169) (lf 3293463) (lf 14564139169) (lf 14564139169)) (node (lf 33538661720085) (lf 15302008932) (lf 33538661720085) (lf 33538661720085)) (lf 114912455598217) (lf 123709890896033)) (node (node (lf 14966579351) (lf 3162439) (lf 14966579351) (lf 14966579351)) (node (lf 136902151184553) (lf 139650460008506) (lf 136902151184553) (lf 136902151184553)) (lf 12396576851988690042896) (lf 8121016421))) (node (node (node (lf 9740205138888510980100) (lf 811059) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 8486285992611741450374) (lf 3539321) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 140200551866527) (lf 136903762043093)) (node (node (lf 29139004465171) (lf 17249050849) (lf 29139004465171) (lf 29139004465171)) (node (lf 12819243183) (lf 12214919222) (lf 12819243183) (lf 12819243183)) (lf 125908377182403) (lf 69825498701911)) (node (node (lf 120407194820755) (lf 3195173) (lf 120407194820755) (lf 120407194820755)) (node (lf 1499191) (lf 116559507521576) (lf 1499191) (lf 1499191)) (lf 129207314800843) (lf 6913024035)) (node (node (lf 2617548835) (lf 3342673) (lf 2617548835) (lf 2617548835)) (node (lf 103916399583387) (lf 125357748158536) (lf 103916399583387) (lf 103916399583387)) (lf 5839151123) (lf 59930565173291))) (node (node (node (lf 1417373) (lf 8523849851) (lf 1417373) (lf 1417373)) (node (lf 828759099802157192) (lf 3539327) (lf 828759099802157192) (lf 828759099802157192)) (lf 141300197744801) (lf 16711950553)) (node (node (lf 1237015) (lf 3326211) (lf 1237015) (lf 1237015)) (node (lf 106114751766697) (lf 15301927012) (lf 106114751766697) (lf 106114751766697)) (lf 56630687948871) (lf 122610245099727)) (node (node (lf 6241624093) (lf 3211569) (lf 6241624093) (lf 6241624093)) (node (lf 105015642841255) (lf 14631206964) (lf 105015642841255) (lf 105015642841255)) (lf 100344827939109294114947140) (lf 6778806309)) (node (node (lf 15235113123) (lf 3277149) (lf 15235113123) (lf 15235113123)) (node (lf 68723570810909) (lf 123159664394326) (lf 68723570810909) (lf 68723570810909)) (lf 48933972254741) (lf 129207784521898)))) (node (node (node (node (lf 1597573) (lf 16040943791) (lf 1597573) (lf 1597573)) (node (lf 125906229502117) (lf 3457383) (lf 125906229502117) (lf 125906229502117)) (node (lf 9298023808194401697948) (lf 126459138850916) (lf 9298023808194401697948) (lf 9298023808194401697948)) (lf 12617996333166656897094)) (node (node (lf 1695919) (lf 2089087) (lf 1695919) (lf 1695919)) (node (lf 1053944579064430763) (lf 14228168788) (lf 1053944579064430763) (lf 1053944579064430763)) (lf 6644359235) (lf 68725718556749)) (node (node (lf 10805764233) (lf 3244303) (lf 10805764233) (lf 10805764233)) (node (lf 12282388627) (lf 1573009) (lf 12282388627) (lf 12282388627)) (lf 4899528773) (lf 12986944728738332016672)) (node (node (lf 6375596059) (lf 3506491) (lf 6375596059) (lf 6375596059)) (node (lf 12953526455) (lf 139650191573046) (lf 12953526455) (lf 12953526455)) (lf 16040730831) (lf 61029808136231))) (node (node (node (lf 1613957) (lf 16040730801) (lf 1613957) (lf 1613957)) (node (lf 88859811120685952352403462) (lf 3391859) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (lf 106115691405487) (lf 53332287348821)) (node (node (lf 5570224147) (lf 141304359002361) (lf 5570224147) (lf 5570224147)) (node (lf 12684992677) (lf 16912523388) (lf 12684992677) (lf 12684992677)) (lf 55530505183301) (lf 139103322218701)) (node (node (lf 972878684649324680) (lf 3277083) (lf 972878684649324680) (lf 972878684649324680)) (node (lf 11363464594523139899412) (lf 15704662122) (lf 11363464594523139899412) (lf 11363464594523139899412)) (lf 972888033719779464) (lf 8302034753247350751392)) (node (node (lf 1297054836638056464) (lf 3375433) (lf 1297054836638056464) (lf 1297054836638056464)) (node (lf 1531963) (lf 1786048) (lf 1531963) (lf 1531963)) (lf 14027448521) (lf 8121016361))) (node (node (node (lf 368657) (lf 1859763) (lf 368657) (lf 368657)) (node (lf 3825541157) (lf 3391869) (lf 3825541157) (lf 3825541157)) (lf 9371810785588751548590) (lf 15101272279)) (node (node (lf 10182981046450943836164) (lf 17249018049) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 16040452267) (lf 1572999) (lf 16040452267) (lf 16040452267)) (lf 125908377247941) (lf 69825364418639)) (node (node (lf 981871590655615122) (lf 3227943) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 34638441930775) (lf 125355600674856) (lf 34638441930775) (lf 34638441930775)) (lf 1053962173398212802) (lf 15504023779)) (node (node (lf 3422871587) (lf 3342675) (lf 3422871587) (lf 3422871587)) (node (lf 855787295844221098) (lf 138551887888456) (lf 855787295844221098) (lf 855787295844221098)) (lf 14295916739) (lf 109412288176133265261609002))) (node (node (node (lf 253969) (lf 8523833403) (lf 253969) (lf 253969)) (node (lf 58827831894059) (lf 139269) (lf 58827831894059) (lf 58827831894059)) (lf 141300197728433) (lf 122610379350219)) (node (node (lf 10256777031044682629126) (lf 3482023) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 7084346957107568115856) (lf 15704580202) (lf 7084346957107568115856) (lf 7084346957107568115856)) (lf 113812943986883) (lf 140202699612319)) (node (node (lf 12684861595) (lf 3424565) (lf 12684861595) (lf 12684861595)) (node (lf 855785096552530070) (lf 128654940913716) (lf 855785096552530070) (lf 855785096552530070)) (lf 14027432133) (lf 7315693605)) (node (node (lf 29140078338083) (lf 3375457) (lf 29140078338083) (lf 29140078338083)) (node (lf 106115557187741) (lf 136353804124246) (lf 106115557187741) (lf 106115557187741)) (lf 12544200348022960848916) (lf 68726792478765)))) (node (node (node (node (lf 1335443) (lf 17114718415) (lf 1335443) (lf 1335443)) (node (lf 8412526040113556504708) (lf 3309929) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1564735) (lf 139653278580836) (lf 1564735) (lf 1564735)) (lf 119311441748167)) (node (node (lf 270353) (lf 1720444884831944766) (lf 270353) (lf 270353)) (node (lf 3020251173) (lf 1785989) (lf 3020251173) (lf 3020251173)) (lf 14161584323) (lf 123709890978005)) (node (node (lf 14564139159) (lf 3178773) (lf 14564139159) (lf 14564139159)) (node (lf 1482805) (lf 14228267092) (lf 1482805) (lf 1482805)) (lf 5436416069) (lf 123710025179345)) (node (node (lf 10805829787) (lf 3277119) (lf 10805829787) (lf 10805829787)) (node (lf 16711622839) (lf 117660227125306) (lf 16711622839) (lf 16711622839)) (lf 14966972615) (lf 127008828350631))) (node (node (node (lf 319495) (lf 15973613744) (lf 319495) (lf 319495)) (node (lf 100617059377319) (lf 3539315) (lf 100617059377319) (lf 100617059377319)) (lf 106115691372703) (lf 66526963769431)) (node (node (lf 12013707411) (lf 141304358969569) (lf 12013707411) (lf 12013707411)) (node (lf 3154468903) (lf 1187847) (lf 3154468903) (lf 3154468903)) (lf 97926681079912863791333380) (lf 9298167940976811344076)) (node (node (lf 1270031589472165906) (lf 3244321) (lf 1270031589472165906) (lf 1270031589472165906)) (node (lf 103916265447589) (lf 16912621692) (lf 103916265447589) (lf 103916265447589)) (lf 1486230763086635074) (lf 9445746396616225063072)) (node (node (lf 15100813471) (lf 3195211) (lf 15100813471) (lf 15100813471)) (node (lf 94905178124558541550665754) (lf 15705047146) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (lf 15101206733) (lf 6778593321))) (node (node (node (lf 630813) (lf 8120901689) (lf 630813) (lf 630813)) (node (lf 92919941079177) (lf 3506557) (lf 92919941079177) (lf 92919941079177)) (lf 9371806279240076607646) (lf 123709622493385)) (node (node (lf 99516339626131) (lf 3162371) (lf 99516339626131) (lf 99516339626131)) (node (lf 8781505959783715651750) (lf 14228185172) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 8412670172896167501956) (lf 123710025195727)) (node (node (lf 1946378261) (lf 3424553) (lf 1946378261) (lf 1946378261)) (node (lf 34638307581975) (lf 138549740404776) (lf 34638307581975) (lf 34638307581975)) (lf 6241755211) (lf 15772475619)) (node (node (lf 11208532131) (lf 3473749) (lf 11208532131) (lf 11208532131)) (node (lf 855786745484361882) (lf 123159530176596) (lf 855786745484361882) (lf 855786745484361882)) (lf 14430134419) (lf 109412288176132714901618730))) (node (node (node (lf 385055) (lf 1711436586065690716) (lf 385055) (lf 385055)) (node (lf 96218878664867) (lf 11274616837) (lf 96218878664867) (lf 96218878664867)) (lf 7121298999747529801888) (lf 121510733373595)) (node (node (lf 12282224791) (lf 3178761) (lf 12282224791) (lf 12282224791)) (node (lf 3557187619) (lf 16912539772) (lf 3557187619) (lf 3557187619)) (lf 127007486189767) (lf 8265145767599913156766)) (node (node (lf 14832378013) (lf 3359031) (lf 14832378013) (lf 14832378013)) (node (lf 1515577) (lf 102266795671606) (lf 1515577) (lf 1515577)) (lf 1695823) (lf 15369781444)) (node (node (lf 55528894341157) (lf 3514795) (lf 55528894341157) (lf 55528894341157)) (node (lf 139100906021045) (lf 15302606948) (lf 139100906021045) (lf 139100906021045)) (lf 119311307415701) (lf 1957999))))) (node (node (node (node (node (lf 155655) (lf 69826438291535) (lf 155655) (lf 155655)) (node (lf 125905424130211) (lf 3375461) (lf 125905424130211) (lf 125905424130211)) (node (lf 139101174472885) (lf 17047437438) (lf 139101174472885) (lf 139101174472885)) (lf 990909030104334484)) (node (node (lf 1433745) (lf 141304224522429) (lf 1433745) (lf 1433745)) (node (lf 129205167038635) (lf 12214902838) (lf 129205167038635) (lf 129205167038635)) (lf 9445602263833815416992) (lf 999919527894007962)) (node (node (lf 118209782145171) (lf 3195149) (lf 118209782145171) (lf 118209782145171)) (node (lf 3959840787) (lf 12080021521) (lf 3959840787) (lf 3959840787)) (lf 127008023109831) (lf 1843297)) (node (node (lf 1302559) (lf 3522871) (lf 1302559) (lf 1302559)) (node (lf 1405189058262908968) (lf 14631223350) (lf 1405189058262908968) (lf 1405189058262908968)) (lf 6375989319) (lf 1892455))) (node (node (node (lf 73733) (lf 140203773485263) (lf 73733) (lf 73733)) (node (lf 56628003282983) (lf 3342701) (lf 56628003282983) (lf 56628003282983)) (node (lf 69823216705567) (lf 136355146301546) (lf 69823216705567) (lf 69823216705567)) (lf 122609976533143)) (node (node (lf 1450129) (lf 141304358756543) (lf 1450129) (lf 1450129)) (node (lf 7315234853) (lf 15435874309) (lf 7315234853) (lf 7315234853)) (lf 14161633475) (lf 139103053766869)) (node (node (lf 14564139157) (lf 3211543) (lf 14564139157) (lf 14564139157)) (node (lf 29140480991253) (lf 15033171985) (lf 29140480991253) (lf 29140480991253)) (lf 119311039013063) (lf 141302345474265)) (node (node (lf 12819095707) (lf 3195205) (lf 12819095707) (lf 12819095707)) (node (lf 136901614280873) (lf 128655343566906) (lf 136901614280873) (lf 136901614280873)) (lf 53331750412365) (lf 127008761233574))) (node (node (node (lf 1630343) (lf 1007699) (lf 1630343) (lf 1630343)) (node (lf 127005875298467) (lf 3449251) (lf 127005875298467) (lf 127005875298467)) (lf 105015911309471) (lf 66526963769417)) (node (node (lf 12013756563) (lf 17249050873) (lf 12013756563) (lf 12013756563)) (node (lf 7449600047) (lf 12080021511) (lf 7449600047) (lf 7449600047)) (lf 125907571876035) (lf 9298167940976408625308)) (node (node (lf 120407060603027) (lf 3506467) (lf 120407060603027) (lf 120407060603027)) (node (lf 828761849185206420) (lf 102265856147496) (lf 828761849185206420) (lf 828761849185206420)) (lf 129207314784459) (lf 6778806307)) (node (node (lf 15101075617) (lf 3178833) (lf 15101075617) (lf 15101075617)) (node (lf 105016045559963) (lf 117661166649416) (lf 105016045559963) (lf 105016045559963)) (lf 5704933443) (lf 61030211084387))) (node (node (node (lf 1679505) (lf 140754200232120) (lf 1679505) (lf 1679505)) (node (lf 792726454291169416) (lf 3441023) (lf 792726454291169416) (lf 792726454291169416)) (lf 141300197744825) (lf 16711885013)) (node (node (lf 14295670933) (lf 3260675) (lf 14295670933) (lf 14295670933)) (node (lf 106114751783081) (lf 15033171975) (lf 106114751783081) (lf 106114751783081)) (lf 56630687899719) (lf 123710025162911)) (node (node (lf 6241394717) (lf 3260715) (lf 6241394717) (lf 6241394717)) (node (lf 11437260579116744491030) (lf 109963242962996) (lf 11437260579116744491030) (lf 11437260579116744491030)) (lf 6241755205) (lf 8634112179769926238370)) (node (node (lf 12013854883) (lf 3473751) (lf 12013854883) (lf 12013854883)) (node (lf 68723570860077) (lf 138552693194836) (lf 68723570860077) (lf 68723570860077)) (lf 51132995624981) (lf 130857656139978)))) (node (node (node (node (lf 9518817198302440767492) (lf 16040943847) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 99517413531813) (lf 3506533) (lf 99517413531813) (lf 99517413531813)) (node (lf 139100905971869) (lf 136354475212896) (lf 139100905971869) (lf 139100905971869)) (lf 52232641470535)) (node (node (lf 1695879) (lf 140754468700348) (lf 1695879) (lf 1695879)) (node (lf 129205167022243) (lf 1572997) (lf 129205167022243) (lf 129205167022243)) (lf 5570601027) (lf 53332555767837)) (node (node (lf 10134659209) (lf 3326221) (lf 10134659209) (lf 10134659209)) (node (lf 12148170899) (lf 12482723857) (lf 12148170899) (lf 12148170899)) (lf 1646665) (lf 12986944728738600517712)) (node (node (lf 6375612447) (lf 3359035) (lf 6375612447) (lf 6375612447)) (node (lf 12416639157) (lf 128655075131446) (lf 12416639157) (lf 12416639157)) (lf 14027448523) (lf 7449927719))) (node (node (node (lf 1122437) (lf 9372022478413690945710) (lf 1122437) (lf 1122437)) (node (lf 56628540203047) (lf 3342703) (lf 56628540203047) (lf 56628540203047)) (node (lf 11732696719070832476190) (lf 139654620758136) (lf 11732696719070832476190) (lf 11732696719070832476190)) (lf 999917878962077846)) (node (node (lf 1812111379) (lf 140754602934462) (lf 1812111379) (lf 1812111379)) (node (lf 12684992683) (lf 16643981317) (lf 12684992683) (lf 12684992683)) (lf 46734412128323) (lf 123709890928845)) (node (node (lf 828750302433935496) (lf 3162395) (lf 828750302433935496) (lf 828750302433935496)) (node (lf 11363464596172608782372) (lf 15435874321) (lf 11363464596172608782372) (lf 11363464596172608782372)) (lf 972891882211819716) (lf 141302345441489)) (node (node (lf 14966841503) (lf 3211591) (lf 14966841503) (lf 14966841503)) (node (lf 16711688377) (lf 13423345736) (lf 16711688377) (lf 16711688377)) (lf 114912858317001) (lf 6913040457))) (node (node (node (lf 13490266249) (lf 679987) (lf 13490266249) (lf 13490266249)) (node (lf 8486322024707295297670) (lf 3187075) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 140200551833775) (lf 14564384981)) (node (node (lf 46732801122323) (lf 17249050817) (lf 46732801122323) (lf 46732801122323)) (node (lf 16040468655) (lf 12482723847) (lf 16040468655) (lf 16040468655)) (lf 117111747322053) (lf 53332690001951)) (node (node (lf 120409073901723) (lf 3227941) (lf 120409073901723) (lf 120409073901723)) (node (lf 34638441930803) (lf 117659019165736) (lf 34638441930803) (lf 34638441930803)) (lf 129207314768067) (lf 7181459523)) (node (node (lf 2885984291) (lf 3162451) (lf 2885984291) (lf 2885984291)) (node (lf 105015911276699) (lf 126457259802696) (lf 105015911276699) (lf 105015911276699)) (lf 12470386349580669698066) (lf 61030076801067))) (node (node (node (lf 1679517) (lf 8389615723) (lf 1679517) (lf 1679517)) (node (lf 1400875) (lf 1105925) (lf 1400875) (lf 1400875)) (lf 106115557171377) (lf 16711885001)) (node (node (lf 47832446984211) (lf 3350935) (lf 47832446984211) (lf 47832446984211)) (node (lf 11879686313) (lf 15435874311) (lf 11879686313) (lf 11879686313)) (lf 98530627489893313900199942) (lf 140202699612375)) (node (node (lf 85837127663781805736280084) (lf 3309873) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 105015642841239) (lf 123157382692916) (lf 105015642841239) (lf 105015642841239)) (lf 14027432139) (lf 59930162520133)) (node (node (lf 8338730055520019054755) (lf 3342685) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 11658617006051033448476) (lf 125358687682646) (lf 11658617006051033448476) (lf 11658617006051033448476)) (lf 12544200349672429731908) (lf 1071985919098699946)))) (node (node (node (node (lf 1204359) (lf 17114718439) (lf 1204359) (lf 1204359)) (node (lf 6641602578041397330052) (lf 3211625) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 9298023808194401632412) (lf 128658162139236) (lf 9298023808194401632412) (lf 9298023808194401632412)) (lf 12617996333166656897046)) (node (node (lf 927837191354318982) (lf 69826438225983) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 1053944578930204834) (lf 14362001413) (lf 1053944578930204834) (lf 1053944578930204834)) (lf 5570650179) (lf 68725718556701)) (node (node (lf 14563942551) (lf 3260687) (lf 14563942551) (lf 14563942551)) (node (lf 12550824099) (lf 13422362641) (lf 12550824099) (lf 12550824099)) (lf 48933703852103) (lf 12986944727638820388896)) (node (node (lf 4228112407) (lf 3522875) (lf 4228112407) (lf 4228112407)) (node (lf 136902151184567) (lf 12886425658) (lf 136902151184567) (lf 136902151184567)) (lf 13893198023) (lf 13208364209366475784230))) (node (node (node (lf 1105927) (lf 17248690353) (lf 1105927) (lf 1105927)) (node (lf 96218610196643) (lf 3424627) (lf 96218610196643) (lf 96218610196643)) (lf 106115691405471) (lf 48934106603593)) (node (node (lf 5570256915) (lf 17249067261) (lf 5570256915) (lf 5570256915)) (node (lf 846773498580123812) (lf 17046683653) (lf 846773498580123812) (lf 846773498580123812)) (lf 55531042054213) (lf 139103322218653)) (node (node (lf 972878685320429704) (lf 3440925) (lf 972878685320429704) (lf 972878685320429704)) (node (lf 11363464596172608667668) (lf 16643981329) (lf 11363464596172608667668) (lf 11363464596172608667668)) (lf 972891882211819656) (lf 9445746397716005191840)) (node (node (lf 10805829789) (lf 3408201) (lf 10805829789) (lf 10805829789)) (node (lf 34638710399019) (lf 15033958496) (lf 34638710399019) (lf 34638710399019)) (lf 15101206735) (lf 6912811049))) (node (node (node (lf 630801) (lf 1728691) (lf 630801) (lf 630801)) (node (lf 89462576903014139050622984) (lf 3416479) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (lf 9371810785588751548574) (lf 136903762043081)) (node (node (lf 10537312403) (lf 141303956119745) (lf 10537312403) (lf 10537312403)) (node (lf 12819226791) (lf 13422362631) (lf 12819226791) (lf 12819226791)) (lf 7822338331541218279556) (lf 69825364418591)) (node (node (lf 981886983818403986) (lf 3309863) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 31339772698647) (lf 126455112319016) (lf 31339772698647) (lf 31339772698647)) (lf 1679437) (lf 15772459235)) (node (node (lf 6644097059) (lf 3375445) (lf 6644097059) (lf 6644097059)) (node (lf 855787295844221082) (lf 139651399532616) (lf 855787295844221082) (lf 855787295844221082)) (lf 14295916691) (lf 109411845445267746617638954))) (node (node (node (lf 385041) (lf 8255266875) (lf 385041) (lf 385041)) (node (lf 58827831861283) (lf 1187845) (lf 58827831861283) (lf 58827831861283)) (lf 141300197728417) (lf 122610379350171)) (node (node (lf 10671546515) (lf 3514795) (lf 10671546515) (lf 10671546515)) (node (lf 1466419) (lf 16643981319) (lf 1466419) (lf 1466419)) (lf 118210990497987) (lf 140202699579599)) (node (node (lf 14832345243) (lf 3473717) (lf 14832345243) (lf 14832345243)) (node (lf 828762948696850582) (lf 136351522422836) (lf 828762948696850582) (lf 828762948696850582)) (lf 14832771277) (lf 6778560549)) (node (node (lf 55528894275619) (lf 3408225) (lf 55528894275619) (lf 55528894275619)) (node (lf 139101174472891) (lf 138552827412566) (lf 139101174472891) (lf 139101174472891)) (lf 12544200349672429617172) (lf 68726792429645)))) (node (node (node (node (lf 1597587) (lf 17114718383) (lf 1597587) (lf 1597587)) (node (lf 1368103) (lf 3391851) (lf 1368103) (lf 1368103)) (node (lf 34638576148527) (lf 128658296356966) (lf 34638576148527) (lf 34638576148527)) (lf 122610110881991)) (node (node (lf 401425) (lf 1720444884026638398) (lf 401425) (lf 401425)) (node (lf 4094009387) (lf 15033171973) (lf 4094009387) (lf 4094009387)) (lf 15235326147) (lf 123709890977997)) (node (node (lf 10805747849) (lf 3195157) (lf 10805747849) (lf 10805747849)) (node (lf 33538930286643) (lf 14362001425) (lf 33538930286643) (lf 33538930286643)) (lf 5973286921) (lf 141302345490649)) (node (node (lf 10805829783) (lf 3309887) (lf 10805829783) (lf 10805829783)) (node (lf 106115288703145) (lf 14631256122) (lf 106115288703145) (lf 106115288703145)) (lf 16040714439) (lf 131407143297191))) (node (node (node (lf 581639) (lf 140753461969072) (lf 581639) (lf 581639)) (node (lf 127005338443943) (lf 3252619) (lf 127005338443943) (lf 127005338443943)) (lf 140200686117047) (lf 66526426882121)) (node (node (lf 14161191059) (lf 141304358969537) (lf 14161191059) (lf 14161191059)) (node (lf 4228243499) (lf 1105937) (lf 4228243499) (lf 4228243499)) (lf 97926681115941660810297348) (lf 8265136760400524181660)) (node (node (lf 87421711769747) (lf 3277089) (lf 87421711769747) (lf 87421711769747)) (node (lf 103916265447573) (lf 17046683665) (lf 103916265447573) (lf 103916265447573)) (lf 120410416455883) (lf 1859683)) (node (node (lf 123708011454623) (lf 3342667) (lf 123708011454623) (lf 123708011454623)) (node (lf 94905178115550791936065562) (lf 16644571256) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (lf 15101206729) (lf 8120770601))) (node (node (node (lf 630829) (lf 206716306915384) (lf 630829) (lf 630829)) (node (lf 101716705222821) (lf 3539325) (lf 101716705222821) (lf 101716705222821)) (lf 106115691421873) (lf 136904298930389)) (node (node (lf 117108525670547) (lf 3187075) (lf 117108525670547) (lf 117108525670547)) (node (lf 1450033) (lf 14362001415) (lf 1450033) (lf 1450033)) (lf 1630279) (lf 140202833862875)) (node (node (lf 4093878299) (lf 3457321) (lf 4093878299) (lf 4093878299)) (node (lf 11437260579666835947558) (lf 139649252048936) (lf 11437260579666835947558) (lf 11437260579666835947558)) (lf 7315497035) (lf 15504007363)) (node (node (lf 11476967587) (lf 3490133) (lf 11476967587) (lf 11476967587)) (node (lf 1548349) (lf 125358553464916) (lf 1548349) (lf 1548349)) (lf 14698569923) (lf 131407411962059))) (node (node (node (lf 647199) (lf 1711436586065690684) (lf 647199) (lf 647199)) (node (lf 102816082665643) (lf 11275378728) (lf 102816082665643) (lf 102816082665643)) (lf 9445602264933595545776) (lf 999920078253867210)) (node (node (lf 14429708439) (lf 3211529) (lf 14429708439) (lf 14429708439)) (node (lf 3557187603) (lf 17046683655) (lf 3557187603) (lf 3557187603)) (lf 127008023060679) (lf 9371954918371161194654)) (node (node (lf 12684861589) (lf 3408183) (lf 12684861589) (lf 12684861589)) (node (lf 31339772813353) (lf 12886392886) (lf 31339772813353) (lf 31339772813353)) (lf 5436465223) (lf 15369781412)) (node (node (lf 88255274378863047984037892) (lf 3195235) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 139100906021037) (lf 15436824678) (lf 139100906021037) (lf 139100906021037)) (lf 121510330671253) (lf 69826438324327))))) (node (node (node (node (node (lf 286739) (lf 69826438291503) (lf 286739) (lf 286739)) (node (lf 99517413499043) (lf 3391845) (lf 99517413499043) (lf 99517413499043)) (node (lf 139101174472877) (lf 125359358771296) (lf 139101174472877) (lf 139101174472877)) (lf 990910679573102740)) (node (node (lf 1695889) (lf 17181941980) (lf 1695889) (lf 1695889)) (node (lf 102816082649251) (lf 12482723845) (lf 102816082649251) (lf 102816082649251)) (lf 1597507) (lf 1810525)) (node (node (lf 118209782210711) (lf 3244301) (lf 118209782210711) (lf 118209782210711)) (node (lf 12282405043) (lf 12080783412) (lf 12282405043) (lf 12282405043)) (lf 7896134315035445444742) (lf 53332690051161)) (node (node (lf 2214846491) (lf 3178809) (lf 2214846491) (lf 2214846491)) (node (lf 1405189058262892584) (lf 123157516910646) (lf 1405189058262892584) (lf 1405189058262892584)) (lf 7449731143) (lf 7449927779))) (node (node (node (lf 172037) (lf 140203773485231) (lf 172037) (lf 172037)) (node (lf 56628540153895) (lf 3162479) (lf 56628540153895) (lf 56628540153895)) (node (lf 69823216672815) (lf 138554169589866) (lf 69823216672815) (lf 69823216672815)) (lf 999917878962176198)) (node (node (lf 1712273) (lf 140203773386943) (lf 1712273) (lf 1712273)) (node (lf 7315365933) (lf 15436128358) (lf 7315365933) (lf 7315365933)) (lf 15235375299) (lf 121510733455517)) (node (node (lf 12416458889) (lf 3227927) (lf 12416458889) (lf 12416458889)) (node (lf 33538930286629) (lf 15033573472) (lf 33538930286629) (lf 33538930286629)) (lf 114912455614601) (lf 123709890961569)) (node (node (lf 14966579355) (lf 3227973) (lf 14966579355) (lf 14966579355)) (node (lf 16711622837) (lf 136351925076026) (lf 16711622837) (lf 16711622837)) (lf 53331750412361) (lf 130857387475110))) (node (node (node (lf 1122313) (lf 1007667) (lf 1122313) (lf 1122313)) (node (lf 127005875364007) (lf 3473785) (lf 127005875364007) (lf 127005875364007)) (lf 140200551866551) (lf 123709622509781)) (node (node (lf 7748434236364146507923) (lf 141304224751841) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 11879702699) (lf 12080701492) (lf 11879702699) (lf 11879702699)) (lf 117111747289283) (lf 1826911)) (node (node (lf 120409073885339) (lf 3522851) (lf 120409073885339) (lf 120409073885339)) (node (lf 846776247694688404) (lf 12886278184) (lf 846776247694688404) (lf 846776247694688404)) (lf 120410416439491) (lf 7181492323)) (node (node (lf 8265006124671624773776) (lf 3211601) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 103916399648939) (lf 14631370824) (lf 103916399648939) (lf 103916399648939)) (lf 5704933395) (lf 61030211084331))) (node (node (node (lf 1286277) (lf 16711876792) (lf 1286277) (lf 1286277)) (node (lf 828755251310133384) (lf 3473791) (lf 828755251310133384) (lf 828755251310133384)) (lf 106115691323553) (lf 136904298930377)) (node (node (lf 117110136348821) (lf 3285391) (lf 117110136348821) (lf 117110136348821)) (node (lf 11879702697) (lf 15033491552) (lf 11879702697) (lf 11879702697)) (lf 47834057990211) (lf 140202833862863)) (node (node (lf 4093878293) (lf 3309867) (lf 4093878293) (lf 4093878293)) (node (lf 105015777091735) (lf 116560312827956) (lf 105015777091735) (lf 105015777091735)) (lf 7315497029) (lf 1876069)) (node (node (lf 15235080355) (lf 3490135) (lf 15235080355) (lf 15235080355)) (node (lf 68723570860061) (lf 139652204838996) (lf 68723570860061) (lf 68723570860061)) (lf 46734814781461) (lf 130857656139946)))) (node (node (node (node (lf 1204357) (lf 17114718443) (lf 1204357) (lf 1204357)) (node (lf 125905692598437) (lf 3408231) (lf 125905692598437) (lf 125905692598437)) (node (lf 7084401006900703232156) (lf 138553498501216) (lf 7084401006900703232156) (lf 7084401006900703232156)) (lf 52232641470487)) (node (node (lf 1433759) (lf 16980345020) (lf 1433759) (lf 1433759)) (node (lf 837765199746654370) (lf 13422862408) (lf 837765199746654370) (lf 837765199746654370)) (lf 6644342851) (lf 68725987057741)) (node (node (lf 12416376981) (lf 3162383) (lf 12416376981) (lf 12416376981)) (node (lf 12550856883) (lf 12483436602) (lf 12550856883) (lf 12550856883)) (lf 44535120453701) (lf 12986944728738600517664)) (node (node (lf 2080595991) (lf 3391803) (lf 2080595991) (lf 2080595991)) (node (lf 136901614297269) (lf 136351656640566) (lf 136901614297269) (lf 136901614297269)) (lf 14027448519) (lf 61029808365639))) (node (node (node (lf 1220741) (lf 17248936145) (lf 1220741) (lf 1220741)) (node (lf 88859811084653856798556166) (lf 3482023) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 11732696719070564040734) (lf 139654889193596) (lf 11732696719070564040734) (lf 11732696719070564040734)) (lf 999917328870719638)) (node (node (lf 5570207763) (lf 1153061708313116862) (lf 5570207763) (lf 5570207763)) (node (lf 11879686309) (lf 16644087928) (lf 11879686309) (lf 11879686309)) (lf 55531042021443) (lf 139103322218709)) (node (node (lf 972865490509791368) (lf 3195163) (lf 972865490509791368) (lf 972865490509791368)) (node (lf 11363464596172608782356) (lf 15436226662) (lf 11363464596172608782356) (lf 11363464596172608782356)) (lf 7969930299079227113608) (lf 141302345441441)) (node (node (lf 8191210140627843104918) (lf 3227975) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 16711622825) (lf 14228652116) (lf 16711622825) (lf 16711622825)) (lf 14027448525) (lf 6913040425))) (node (node (node (lf 7379454313395251101828) (lf 1666398938913718322) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 1384489) (lf 3219847) (lf 1384489) (lf 1384489)) (lf 140200551833759) (lf 123709622509769)) (node (node (lf 46732801187861) (lf 141304224555201) (lf 46732801187861) (lf 46732801187861)) (node (lf 11745452199) (lf 12483354682) (lf 11745452199) (lf 11745452199)) (lf 125907840344261) (lf 69825498701903)) (node (node (lf 120409073868947) (lf 3309861) (lf 120409073868947) (lf 120409073868947)) (node (lf 31339772796951) (lf 14631108648) (lf 31339772796951) (lf 31339772796951)) (lf 981897982156300482) (lf 7181459491)) (node (node (lf 6644080675) (lf 3227987) (lf 6644080675) (lf 6644080675)) (node (lf 105015911211163) (lf 128656283091016) (lf 105015911211163) (lf 105015911211163)) (lf 14430150867) (lf 58830516477995))) (node (node (node (lf 1679533) (lf 8389615675) (lf 1679533) (lf 1679533)) (node (lf 58827831877675) (lf 1089543) (lf 58827831877675) (lf 58827831877675)) (lf 141300197728441) (lf 9150593986187843240136)) (node (node (lf 47832447049751) (lf 3416479) (lf 47832447049751) (lf 47832447049751)) (node (lf 12953460909) (lf 15436144742) (lf 12953460909) (lf 12953460909)) (lf 98531217785703672605851654) (lf 122610245099679)) (node (node (lf 10805813403) (lf 3375413) (lf 10805813403) (lf 10805813403)) (node (lf 105015642742935) (lf 125356405981236) (lf 105015642742935) (lf 105015642742935)) (lf 13758980293) (lf 59930162520101)) (node (node (lf 1351717) (lf 3277151) (lf 1351717) (lf 1351717)) (node (lf 106115557187765) (lf 126458199326806) (lf 106115557187765) (lf 106115557187765)) (lf 12544200349672429731860) (lf 68726792478821)))) (node (node (node (node (lf 1335431) (lf 16040911055) (lf 1335431) (lf 1335431)) (node (lf 8412490009117514285188) (lf 3228009) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 9298010295745849426076) (lf 136354743648356) (lf 9298010295745849426076) (lf 9298010295745849426076)) (lf 12617969311018801217558)) (node (node (lf 1187857) (lf 1720444884832075870) (lf 1187857) (lf 1187857)) (node (lf 1053944579064422562) (lf 14362386518) (lf 1053944579064422562) (lf 1053944579064422562)) (lf 13356277955) (lf 12839366271999003951132)) (node (node (lf 12416376969) (lf 3293455) (lf 12416376969) (lf 12416376969)) (node (lf 12550824083) (lf 13422960712) (lf 12550824083) (lf 12550824083)) (lf 5436416071) (lf 123710025212121)) (node (node (lf 6375596055) (lf 3277117) (lf 6375596055) (lf 6375596055)) (node (lf 12416639145) (lf 109963645616186) (lf 12416639145) (lf 12416639145)) (lf 14966972619) (lf 131407143526599))) (node (node (node (lf 73735) (lf 17181819088) (lf 73735) (lf 73735)) (node (lf 100616656707747) (lf 3473779) (lf 100616656707747) (lf 100616656707747)) (lf 140200686117051) (lf 66526426882133)) (node (node (lf 10134659219) (lf 141304359002305) (lf 10134659219) (lf 10134659219)) (node (lf 1433647) (lf 17046741118) (lf 1433647) (lf 1433647)) (lf 55531042086981) (lf 139103053717709)) (node (node (lf 972878685320413320) (lf 3178785) (lf 972878685320413320) (lf 972878685320413320)) (node (lf 103915996995749) (lf 16644186232) (lf 103915996995749) (lf 103915996995749)) (lf 972891882211803272) (lf 9445746397716005126304)) (node (node (lf 106113677910173) (lf 3424585) (lf 106113677910173) (lf 106113677910173)) (node (lf 34638576115755) (lf 15302393956) (lf 34638576115755) (lf 34638576115755)) (lf 123709085556937) (lf 8121000009))) (node (node (node (lf 368645) (lf 15168323762) (lf 368645) (lf 368645)) (node (lf 97318121824421) (lf 3441021) (lf 97318121824421) (lf 97318121824421)) (lf 9371810785588751483038) (lf 14564384969)) (node (node (lf 12147925139) (lf 17248821441) (lf 12147925139) (lf 12147925139)) (node (lf 16040452263) (lf 13422878792) (lf 16040452263) (lf 16040452263)) (lf 8412634141899923931268) (lf 12913153249393488019486)) (node (node (lf 1286173) (lf 3326247) (lf 1286173) (lf 1286173)) (node (lf 34638307680295) (lf 128654135607336) (lf 34638307680295) (lf 34638307680295)) (lf 5436448843) (lf 15369789635)) (node (node (lf 6644129827) (lf 3391829) (lf 6644129827) (lf 6644129827)) (node (lf 855787295844155546) (lf 117661971955796) (lf 855787295844155546) (lf 855787295844155546)) (lf 14698602707) (lf 109412288176133265261412394))) (node (node (node (lf 647185) (lf 2072701) (lf 647185) (lf 647185)) (node (lf 10994520702001000833058) (lf 1089553) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 141300197695665) (lf 121510733439179)) (node (node (lf 12282159251) (lf 3547567) (lf 12282159251) (lf 12282159251)) (node (lf 3691421747) (lf 16644104312) (lf 3691421747) (lf 3691421747)) (lf 127007083520195) (lf 140202699579551)) (node (node (lf 10805813397) (lf 3506485) (lf 10805813397) (lf 10805813397)) (node (lf 855785096552431766) (lf 138550545711156) (lf 855785096552431766) (lf 855785096552431766)) (lf 14832738501) (lf 13134568224772871192612)) (node (node (lf 29140078370853) (lf 3440993) (lf 29140078370853) (lf 29140078370853)) (node (lf 103916399665325) (lf 139652339056726) (lf 103916399665325) (lf 103916399665325)) (lf 121510330785941) (lf 68726792429613)))) (node (node (node (node (lf 1597603) (lf 140203773485287) (lf 1597603) (lf 1597603)) (node (lf 30239321546787) (lf 3441003) (lf 30239321546787) (lf 30239321546787)) (node (lf 34638576148511) (lf 136354877866086) (lf 34638576148511) (lf 34638576148511)) (lf 122610110881943)) (node (node (lf 663569) (lf 14093884496544365527102) (lf 663569) (lf 663569)) (node (lf 7315234859) (lf 15033475168) (lf 7315234859) (lf 7315234859)) (lf 13624729795) (lf 139103322218715)) (node (node (lf 14563942549) (lf 3227925) (lf 14563942549) (lf 14563942549)) (node (lf 31339638579221) (lf 14362484822) (lf 31339638579221) (lf 31339638579221)) (lf 99135164195684672269221896) (lf 141302345490641)) (node (node (lf 12819112095) (lf 3350935) (lf 12819112095) (lf 12819112095)) (node (lf 12953526453) (lf 123157785346106) (lf 12953526453) (lf 12953526453)) (lf 16040845519) (lf 130857387704518))) (node (node (node (lf 1122439) (lf 140753461969072) (lf 1122439) (lf 1122439)) (node (lf 127005875314855) (lf 3375481) (lf 127005875314855) (lf 127005875314855)) (lf 140200686117039) (lf 53332287332425)) (node (node (lf 10403111059) (lf 17249067233) (lf 10403111059) (lf 10403111059)) (node (lf 7449468971) (lf 1187975) (lf 7449468971) (lf 7449468971)) (lf 97926681115943859833552900) (lf 9298167940976811344028)) (node (node (lf 102815008792731) (lf 3293473) (lf 102815008792731) (lf 102815008792731)) (node (lf 103915996881045) (lf 17046839422) (lf 103915996881045) (lf 103915996881045)) (lf 129206509478091) (lf 6913040483)) (node (node (lf 12953329821) (lf 3457357) (lf 12953329821) (lf 12953329821)) (node (lf 94905178124557991190806554) (lf 16913006716) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (lf 8265082710607389065360) (lf 1621361843396968520))) (node (node (node (lf 9887797121271134814212) (lf 141303956054201) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 97318121808009) (lf 3359103) (lf 97318121808009) (lf 97318121808009)) (lf 106115691421857) (lf 15101272277)) (node (node (lf 117110136283283) (lf 3195139) (lf 117110136283283) (lf 117110136283283)) (node (lf 1369121227842879504) (lf 14362402902) (lf 1369121227842879504) (lf 1369121227842879504)) (lf 47833655337027) (lf 123710025195679)) (node (node (lf 6241361947) (lf 3162411) (lf 6241361947) (lf 6241361947)) (node (lf 11437260579666835947542) (lf 100067638165556) (lf 11437260579666835947542) (lf 11437260579666835947542)) (lf 5436448837) (lf 15504007331)) (node (node (lf 12013838499) (lf 3359063) (lf 12013838499) (lf 12013838499)) (node (lf 33539064504365) (lf 126458065109076) (lf 33539064504365) (lf 33539064504365)) (lf 14698569875) (lf 131407411962027))) (node (node (node (lf 647215) (lf 1711436586065559612) (lf 647215) (lf 647215)) (node (lf 129204361732267) (lf 12080021509) (lf 129204361732267) (lf 129204361732267)) (lf 9445602264933595545760) (lf 999920078253867162)) (node (node (lf 14429905047) (lf 3227913) (lf 14429905047) (lf 14429905047)) (node (lf 3959873587) (lf 17046757502) (lf 3959873587) (lf 3959873587)) (lf 118211393151171) (lf 9371954918371161129118)) (node (node (lf 14832345237) (lf 3424567) (lf 14832345237) (lf 14832345237)) (node (lf 66524279136309) (lf 109963377180726) (lf 66524279136309) (lf 66524279136309)) (lf 6376005711) (lf 125909249589412)) (node (node (lf 88255274414894044227608580) (lf 3260771) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 139100906021021) (lf 15705260138) (lf 139100906021021) (lf 139100906021021)) (lf 990910679573217476) (lf 61030076833839))))))
set_option maxRecDepth 524288 in
private def p2458208 : Prog := (q (q (q (q (q (q (ReplayFast.packedGroup 6 0x226a6acc2f10905355e18783729aa300ac0138d509aab08443be4d5389a601c26a8c5c30be12576183838f06e523ce479895c9a9f213c4b78a6114613536375854b0d09352e1d588629a931a2c2fa4d47902a22aa6a2c5030c5d350e35b88869a83290469fca5514a534f632588649a770e844314d398b9e18aa69bc65510c134d621b8c669a6722ec4304d318d8e18a2697c30707120dca696c6ef0c5d34ae17884849a531fec3d04d238ba2348a693cd1d065934962a686849a471a6c33f48f791ee25e2690c2f104d1347e1988d1d92e2346e4778d199482217268bc40700e13456183838b06e9344e47a89dc941717c44edca0b145e276a688c9dd1a1f27ec4bb4d0d94aa275a685c3a510cd34261ce8d078422098a682ca3f1a07298452f4d018dda18ba67fc65d10c133f652f88f9147e217267dca6d004633e618983110041254e51e895299ef232467ac39510c533ce1dc898d91f22632678c2f919df00a4013833099db0e544324cdd89fa3372675c4d10a6d238604088e1122133a6330886091c32384497813a99cf278c672ca4514c9338e1d08ce191a6218a66fc4fd0f4926be51e89ae99bb173c324862a99b71d4c3d24caf995e25c266cc4050909335e183838f06e933563288cd391a221824b2ca2912c9334617c83e30659333e2008070999b15c44434ccb8b9e192c3144cc9937229344d14c6b8b3a31aa662c82b0b3a0252660c28d0fd932f640b8094992b1d043f787d098d70b6404a48a3917222a2446c75f00410f164468c0b10da303c4388c11197a31ac64a88a3197a22346058871182221b46078bf9164e2b9c54f83ff07fa01c41e286810a7a330445843c5911a302c64a88a310e230441e288b0992b2234605886d181e21c46088b2717f2228c5738c95089232a2451c88d181621c46088ae7164e2fe4451881d1929228e65e888d181621c4608886d181e2fe45938ae7198a228c66085990d020f144454cc790aa0f2433f4cc5911a302c4388c1110da32fc6074cc384fa0f5a660c44b0892025265fc8b5115932f64468c0b10da303c5fc86a9164e2a7c355807107fa21c46088cbb916a222265cc5ed09ba12ac2544cb78ebe215a65ac75910ad32ce45a8cb1903622a2657ca551481284e5178a12995b08ac1168c5d98ba0032655c8b5115131fe06485ee911b31fc4468c10995322d44554ca783de1e02651c4ab0ef5322606088569907112c37b88b09903175442b4c7f9946303c63f8c8105160a341428b2715ce2a7c6418bf90a9a152c2a28c8900420254038814f062e1aac652488d964e320463f8285153e328c6078ca707fe01c42b888b51119329e6518c0f111e320463f8ca3194e303a651cc7f19020a2c1468285164e2b9c54f886b18222fe42a6854b0a8a3224010809500e2328c0a78317089606041ea4ca7850a2c9c54f857100e21aac5fc4ca587aa06b433f4ca398fe3204145828d164e2b9c54f886b18222fe42a68c95004232860a7867e993f10d41ea488d990231fc3f0828b193e303c44683c3190622ac6084c9f964e2b9c4358c1117f232544544c7f99020a345738a9f18fe32245fc4c9d91e6282a64dc22706b9326630a85ef191732344ef4c7f99020a2c1428b2715ce2a7c6458c7f182221ac6078bf9029a053c0a3809518ee01c43f286a90b3e19f263fcc8b164e2b9c54f8bf9029a053c63f8c770fc9325e2728bc89917322c3428bf899173204145828d050a2fe45938ae7153e1a0c64a8c1110d6303c64586ab00e1325637986f10129324e4778971065d32463ad8856991b23e44ea4c73801a07ec6394c8b8d521a0c644c5df0bba0082640cb27153e3204644885110a60f646458c8d182221ac6078bf907fe0ff43418c8f8d5201c2646cc8b1902322442983db10a22c9c573844b089202545fc86f10d09322e6408c8910a60f641ed8b2715ce320c608844b089202542a58bf899132b9c5938c891822323463f87ed19022a7c6458bf90a9602542248c8507b532366448c1119022b9c54f844b07b6215418a83170042322c5fc86f30d0932266408ae7153e2fe43f5854d19060f64642c315062e0082641c86b181e0ffc6424c81964e2b9c54f8c8102e62fe40a6814f18ee1f9c63f8c11190a320a640cc81153e2b9c6448315004231e45fc4c89953e2b9c63b83d319121f9a645c54d17f132260d28b2715ce0b6404a85991905321e10e81ef03d932165938a9f10d6303c5fc83fd0a8a01c2641cae7153e1fac3b08763004232060a78bf898ff209c412809498fb244463dc05f11c2241246dc8db001931e63b0854d0fd531de3b08763004131d60068c7380be236c526890298e329844bd4c6f916622a2636c90f149a2712635c8b5111531a62a586f10cf9319e18483ef07a931964298c4698c7108444c4c6189fa189a62fc5470951317604088df149e244262dc9110101316643d8c5791e2295a62ac49d09321f92629c397026931462ec85db0041313e27e8c4d84721e92625c0ff0c55312627e8c47847e1e92622c4d11791310e0728602988330c442e4c3f84221dfa61ccc3716fa30e41c08211168d30f63188c310bfe134461dcc3b17d619145e24c3b8c7618f45e44c3986f60d0461bcb7d06fe2d8a61acbed0c76301a618cc3118662f5c31d8bda9867190431b8bea98632f8c5f986331819) (ReplayFast.packedGroup 6 0x8fc59f821b161621c436580d7004213dc29884ab0be227544eb88f911de277c52f8a410c2a365c1a9885c9d7f0cd4750c3dd111d23c63a0886d0fde23c458d88f58cca198c73e8b3691e323d459b88f114172c9c3348e7c91e318c4345887b14ae23c44ec8e8f13b73a8458f48f58c62282c4ed866d164e2c7c58b868b096a23d47474ebd874a218a747c5c30bdd276e5058b270c62192c7478b1b0eee1a2c4ed4ebb8f562cba75cc2450f513ade12287a49ccf029c05087bb1ccd276e4ed85f4941719445058b1e9d6b15443424eb3916a221a758cd1d06693abe05280a10f7209ac5814e95814e02943f78e9516753aae2a886829d531b2c44b4a0b8c62199c32e8b171636170c25a8a0b0eed1dd63ba8b371d5607bc7548b030cda3a7a756c8b310c53aae3ba8b371d560e9c5834eab83f20ebc5814ea9814a02841354ea5814a02841cc826a8eeb18c43ba88ef14823a92753c41b084212041fa8b0e9d4b07bc05280a10f722c0c1358e8d86f62172473c5c911b51a662b0805f1212239c4f586988eeb3a3458187750f722cda751c8cb11213a8632b8e7c9d3717142e38c749d230c2c18680208eeb3a3458181f9160e294c51989d703de1dd474d8e91163e195474f4e918c622ccc7488b1b0cc23a7e3dd8b169d3b23144314e918e82170c74885f101920d1274dc38f16161eec58b86610caa2c6c58f85c316661d0431885f11d2203241a383dd1d262c3c1fd8b3b1d3321b43f7887c9d2f029c0528e95918a2102749c87505fe213a748c2f50612213c43a8b0e9d1f19543258b17096a2c6a672c35d19ca25fa746c1ef014a02841358e8b87522c4a46fca4f11bd3a2605380a109fa14c263ecc7d01013a1e05380a5102a20ea742c2f706bd15763ed87d30aba14ea741c3a504d539a605280a306fe39a45894e818d4a2c8a73fc6ed1645240e481805e9cfb1edc58b4e778d8e39da73dc0a501460dec1bf847b08622c2a62ccc59148539e621b84809cef19f45914e7589ba2376255853091b7237446d4e7389ca184a734ce69161539c65248d130bdd39be52b8e6d91e239ae521885c9cd310f42414e678a622c5a6a6c5d71a9939960408809122e27c45154e63816a04ea4dcca4d1371104e24c856f09b11046209806b082139860ed83690689397e2e8867e9cbb23346a1c8891a86102272dc73f0e82307c4068c249cb321ac43f8a5111f2297c6314e578b76210272ac3911a2f08fc13444098812345a729c5730ef539462eb85cf0d85393e40c82430f4139361c883709c933924725c6b3110d392644388890d6a345a723cccd0a9d380e2828e029c8b15dc26a4e438bb2140c720879f0c5e206440b81070129390600f85030f3e1e9440c82489c7f15dc26c4e3d903220fa71dc815165d38e671a8e311c6f029405388409c6b00c40198a8f0f6a1eec5538aa31c671d4c3bf4e31910e22242038c8e9c5f38bc5e687bb16a938be3d687af169138b631485250c5d323e3558c8e9c5716642c6883e9c53206c2d9883e9c4f10f44564e258752071409a4e238cd21ce2710c4050685387e27d879e9c3b0f7442983429a73193469c4cbd903232f270dc4c50efd386631b8d509c2f16f429a4e1585ca09a2709c841059a20da708c2eb04d5383e1018e0d846a099a705c1db0681382611b83749c0f21541b94c3f8ea630fa702c4fb1c07205c3cf4e01843a1ea26ffc24506e937f626886069bf720543d04df98842365a6fbcaa90fde2a826facd0d148137ce1598070941b1cf410e87a091eb27743bb88f5141937c61d388629bb31d6c3cf4977955a25dc6ec8d9c9bdf0dec4324ded91f2277c3094ddf90f6366e6818a5092ef2ab46ec8ddf14fe37a454a88630052009c1cd8a8305ee0cc44bb88f513ba218431886651b3537ae40788a29bd319644304dd99bb22ab26f3c8f914be365a6f2c6cb1b2e378e67386129bc329144f14ddf874e37644314ddd9916184a6edca6113bd37664698a8a9baf0e9c4334dd5874e374e32c88669337020421589151452266a6e8c5bd19d5373e2e888569b9b1d5442b4dcb8052009c68fc2f71a3d37261088dc78eaa1df26e2c5c10c5d35ee2bf8d7a9a570e746954d498056009c6a449ef86120fbc1a04919873a0bc423d48ed810223b448c46d7922a239c4f786d69b87106c6cb4dc187c60eea6dfc8530fcd35de2eb8d769b7b275c52a89f49b770dec4334db9892e14226dbc38f10cd36d61fd888e9b67053c1ed4db191f2297c44b8daf8ff620fa6d6c405111536ae402889692b729144ad4da98732219a6d3cc5710fd3696268877a9b4710f46974c5798ae25ca6d0c30f07a9367e62b89d89b3b0dec4314d9b9aa22a426abc4311aad366611f87a09b2f1b2c44d4d958b3a20fa6c9c6f51b2320a44544d8f8ea6363627e879e9a2b08fc68a4d8b912e362668189f29b0f0b5404a4d8591e227da6c1c9dd10fe23d452d4c8d991a297a6c0c38f10c935fe3678d7d8e2635ee2c088969af329544b84d778db218a2503ca55140d35d61d5886699cb339444c4d7389fa18b26b8c3dd07a935be3fe87949adb23c4521492d949a24b26adc6c71ab535ae31888609ad306b422c4d679136162444c4d6586120f52497ca4f125d35861878d609ac71b2c6af4d6187ea0f526afc85d1a0a226a6aec6130b0e225a6adc8f914be)) (q (ReplayFast.packedGroup 6 0x2cba4fcc9fb13f131862e78c609e3f3c7c5974f27803a053c75a4f25901e22c2791c8550a9a31e41e886849e43132c3bd4f1f8ea62caa78ec6311e370e6c4334f19814602841d386651e113c5e2e088569e2b211430a4f13917a0294051843d072a120a788c0e5073e04da6c0c86f07c621fa38bcd810e2e3c3e4608b1291df1ec458b4719814e028426886630a6d1c5e3438719163e360438b88ef16253bde33288609deb376c4f948ef814e029447788a7107d23be59d80a50146120c24083dd1dea23bc1d68b369deb029c052887f10da2ccc407883c91df0dec52988ef14822c8c42e86dd0c762c9a73fc39309051c5e38c8717010e020c35286af0df5360638c8717010e020c380869b0e051c6638c8e3694bf192c43047198e322cdc47cc8d316251c6673f808701061c6437f86750ce62c9c6c08b0b1dee2cec59f87170d8e216446c8f0b1dea119423788f910ba18c43228b1707523c3458148f990d602140318a3f11f2297c44b889b0ff6108458783d507ae214c18a87e505213c3605380a10f7214dc2688b2a9deb1c5c6c08b0b1e1639fc77b8b3b167e1b1c3438f0d10ba191477a8b169e1b21ac05280a3147e290447c88ef14be294c44d887f08360f7423d4f0b814602841bd837f160e1934784c0e5026d360673f8b3f1dee2cec43587170b9e1b1c34380a7014a028c0438085157e29e46c0837b16263c2443f83dd08f620ec2188b0f07c62c1c183834310ae037c4468c7710593c2659d886b014e029452888f914be3c0676188969b43366c43f4d819b423c0459b80a7014a21746c088409e0f1fec782c87b1e07366c44b4d818c623c0473f8ef70e32360446c4da19cfe3bdc59d8f01167e21ac3638687014e02940518087010628fc52088f911de297c5298897113621fc3fd841b07ba20f438c88d90dfe11ec33a8389160e0f8c6d08b0e9d93029c05087b71d913c0638b8eff8c96219c1ca8b129dfb1c3c43f8efb9a7e27d277cc0a3014203fc1cd81349def1c5c04380830d4a1abc37f4ef58e2e192405380a3014204d409b86250bfa14ba779c30f07a53bc620d88aa9ddf037c1a34eed81fe34e238bcecb0e2d1f7e3ef83da9dd708441354ee98ff63b8605380a510753b2e05380a5108223345894ec5814e028427e86550a693ab632a88669cd329144bf4a11948a28426c0c0a30142346e07f8393026932e63ad87e493af03fc09a47178e2e019403086c50db21b0a38bc0870106275c38b870093af019403089d70d8a1b7436149d78106021c38b86fb0ce62c6c58f8b270c663b2c76286c70d0e2afc53c8d1b10a63ab459b866f1dc232e4183830d004204244eb885d014a028c050837b025a2c4c19c88b7090932e659b88530c661b1c3438abf14f22c1c6c08b0b062600844eb885d16260dec45b8e6893af170c51f8a4111f223bc4ef89d71972184a6c0cb37160e0dfc31986c70d0e3602770c7171d962c6c59b866f163e2c9c31986c70d0e0c2c1888b0716160dfc6c0cd8110b93ab634388b31d5a214c58d8b1f164e18cc0428abf0cda37c41cd83af162e3a4c77082491dd21df45954ee98b86322c25a8b2f0bda1e944ea84dd1bd93b8658b8853163e2c6c0438abf003e0794283877d0f4a2cac6458b2e9d27018c53c81df0429346e76288570e7a020c04387170df619d458d8b1f164e18cc76585c3014a028c55f8a79162622dc7438ee10eae1d643aa802116663ba459b8eeb0906121421e8437080a2c2c5878b071d2639a468d8a329dd7049408d80c69dd30eb445b88629dc32cbc58d8b1f0e2e2c9c31986c70d0e3b82773c01b003a1d92772c9e114aa28ca771c3ad10c53b865958c8b1dc22c5a645c5c309ca12d43098c8b0bd93b8605380a11cea3b7e251849d0a6139d605380a1010e2afc0328a790a1613642984d818c66170c05380a1147e290447c88ef13be275c64cc6131cea17b2446cabf14f21d74446471796362c7c34380a301421c5c64c8d81166e18dc76b885d148223bc4eb8e8f1dbb03240974edb860e3b663a988569daf028c0508ed586f604d2769cb2f1da31eac5954ecb96362c7c6c08b370c6e326434380a3014204d4097837b019221746fa8e8e9b0b36145214e8d87ba21fa6c0cd810e3221826eecddd1d1d3606043808300ca018438086c51166218264ccb1b0d8e1a1c043808300ca01847468b270e021b1464c8b371166360264ccb1f0c6603ac2e180a70146028464c86150192277c47c89d50bda12ac589813707523b2a746c0eb16362c7c2e186c70d0e028c0508ed1166e18dc30a8c9913be032447c8a3f1d1a04da768cb1b0d0e1b1c38c8d819b02028c050806114f23b4407b839b01d204da768c0a30142020c55f8109016e04dc767c3ad1625360605180a11b023b3c59b83a7026d3b3e0758b1f0b86029c05180a10c6e18544ef88f913aa17b4255813707463b2a766c7bd16053b2e58187bd1d9314dc58b4d8181d62c7c0418abf019202dc0848d81166e18dc64cc5c319313b1e6ed8a3e9d8b19c45914ec38ff620ea760c5c30bd9282e05280a10732345a4edc7fb112d23d626e853091e30e5458547758eea2ccc06488f116763a5c59b8a0b166e276c3828b3711ea18243378b3311ea2c6c2e180c9024a1d9c31880a7014a028455f806314f21ee43d58eaf16062cbc1348e8703b6) (ReplayFast.packedGroup 6 0x404652a8a5310f93fd605b8ff4a01f19b44334c5189fa195c026826b04d214d40ed823d18a218ac31380fd0b22025223cc657009a04cc09a80c908f20cc40f7826aa01b1ff444b500b8b5631b66368080a0130a341e9500783de0cb2802cc85200713143bd5001842227ba7a5c3171e953ffe27a86269ffb1bb44584ffb8bae215a7fcc04d038a19a409a4ff791a62f8a7f4c3911fd233845f14ff587de0fcc0744ff38f622f0a7f8c8d70b7a20fa7f7cb1b152611ec7f6c3f307e201c47f5c5b910753fa61c8830f06e208fc5ef82370476355c56d8b1b15261eac3d88bdd178603dc0268fbf0042025427984c51e2b16cc29849df947e29844ef8a43148a299478a88969fcf13cc26285329fcb050c1ea4fe380e23f86267877a9fbf0dec1bf8b6707de11ea4d5ca4d13553f7611f83709fb70bfc21083ba9fb3318c5be4455848a0de2229c455011e114a7ebc85d1d8e18627eaca5713ee1a4443f81630e1d3f4e21486d511353ade3af8eb69fa3141c7e7c58f0b3a20ea7e6c44518d5349e4238d269f971ae435b80708d6b1acc35a80709f931b24389857d0c253f1e237846106e13f16036806f081d3f0e0d684569f8318cc7604fbf887603ec1b94fbd80661dfa7ddc8510ef61df4019820518a13ee617a8856946728cc42745118a22143c3864fb7840a1df27dace2f18263ece5e587b516a5361e0218d869f6320747d7c44911553eb625a8bc69f570b9c40e883e9f5300bc01986029f4f2b8c04a4fa5889e22b27d1c2b1081d3e8617c82f716f53e7e2e7864b0c013e7622786f711593e6e57b80949f3306a431744a58cfe1a0425285509f2f1cfc3a08c1c921f29344874f8d89321542772c84f1dca184a64cc02f006618124eccb2f13b23a1c59f49d9965e278c59d8725166e2cac63b8b230d0e21ac64c8b270d362c6c2e186370f6e2c5c7a1887b14ae29144ec85ed095619a47644c9993c61c9459b8b2f165631dc304806100ca1a1c382863b19321b12513ca4d144d326659d886b166e224c05280a30142020c55f87b70f722c5c5818f431c6e21ec46c8a571caa2914521885d06f6198c7c649e38e4a2cdc5958c770c122c8c38b80a701421a1c34f86a5164e30c458d85c31f2e2cbc3db8b171e923b8459f87fb101a1b2c5998871112e299452289d913c632627c8c4dd1f213e5e3928ed19da22cda7cac08101e2245451489289f270be41964f9181d6185a7c7c44706f13e3609a8137016e04227c5c8b910c13e2643687ef10f53e1e4358ea89f0b21ac43d4e9194f22afc7484f838cc223e27c0c80d0f3d3dfe05380a51ef7203441d4f638cc233aa7afcd9f0bd93d5652289d89e33207c45447258e4a23e647c88608e4b3a5c03080651c6e1c9433286c4941329145044c77963e3d7c59b865918ed3bfe7aa8f1919f131de7af8b3718ee231477f4f19893e1a1277fcf5f10c22cda63bcc771ebe2cdc58f806100ca192c32886c498ef3bfc5858b3b163e3d7c59b8b230bae1c5c03180610d0e18a40758f631e322c1c63b8f7b161e105c6c08a57148a25fc7bf8b3f1f02106c45688bd16253e0617b835f16260dec45e88649eff2c3c6c08a57148a25fc58582f7014a028c04280831126108422d835f16260dec23d4f7b96461c5c58f85d70c52189c05280a314f22afc642849f092e1a1430183c9079a043c23d8b1298ef2c8c38b8b1f0bae18a405380a5010a29e455f808701f2215c4468c771ef63df6416883a9ef73d7c59b8f0f10c13de646988609e333d8c7af8f19166d3dde3f186849ec71c5c7af8b37014e028c03080650d8a234439c4eff963e3d7c59b8eff0ca23be277fcb1f1ebe2cdc03080651dfe1b124dbca45136d3d7e58f8717014a028403080651d963d7c7b186c51ec22c4c5978e5516061ef458b8c618c9231827b1c717014e028c7b18b230bae1c5c3928f6e9eeb2c9c34d8b1a9ee71edc5954f718c623dbe07f86289ec7194c39c4f5f9c6e2c2c59d806100ca3dcc7b78f711ec62cfc59187170d362c9c7ba8f5f10b93dd643586871482290c52a8a4514a6299443d8f771eea2c3a7bbc86b014e02947618c629eeb2c8c2eb8f751e862caa7baca79157e1d4c42b877b099632127b9c06100ca3c2c7b8c6c511ae2c4a7b7cb2f1626018403288d71ec21b127b6c0df0685336605280a306f60dfc5898b07119a33624c2c9a113093d8e7b18f6b916a38da7b4c0eb0c5d3d8e7b18717014e028c45f87391152193c40a8f679e522c5a7b1c06100ca3d8c3624f65803a02fc75a4f639ec23d745974f618f561ec45958b170c923cf27afc6310c8a318458b4f5d8e2e205478788a89eb721c444c4f59810601847abc0c502a133e653c8abf19f13d560418061061e0c4c0a84f53860e215a7a8c30f10ad3d3e53c8abf1d22215a7a6c3a908f53d2e05f83d49e9322d47a3c81511513d1605380a1157e021c29a85370986142a753c31910ad23c605280a308363a9c47884829d4f02940518ea69e87029c05287ef107620345994f4184721e8279ec7b11e793cfe1848dcc9e7b33ac58b4f3b86da215a675c0a7014233aa79cc0a7014a20f279bcdf50bd93cd618688569a1f173c31349dd93ba343c1974f33814a028c1d08cd89227244c0404f3189ca185a797c0eb025938ee41f87b11c753cb628b870c9e5727dc38a4f298f62))) (q (q (ReplayFast.packedGroup 6 0x71e05181c6849b010c126424b8086092a26cc03309b1135e01984d689b700cc26d421b8062086a10bc031042d08660188218842b00c410a5023805e408a7c6c56f1f19104e0198412a0770c3c7ee503583021b14808c06f0831401602681349fef152c33e4fe98a0a1ea27f2c1c50e6d11e62a587e488df0bc423c846f15b62c6c21984351486025265ec59f0b2220fa521c8390b26210223cc47914862f7223cc46f086e2f9c4668be510d6235c5ed847911a62f8c56d8b1b086610d404a84311702106c3a990351c062f5c6188d62948711bc23c88d317c611a42378b1b15b610d465e8a431f771edc5e14a4388de2b6c58d8433086a02544bfc5b3107525ce2a5875b10421f924b8c75b0f5111e6237846508622e0421b8be715b62c6c2198435012a106c5ef88d317c63eec5ee9001206a2d9c7f988cd17ca21ac46b8bdb05ee2f8c2d9897114ca29144b9897f14860d7c42e80eb08f230c27ddc8d317c631463d58bde94a7013429a49719132365c44d87fb0ffa2f5c3638be109f22f642a585a0920b175c313446f85e20ea47f2846f178631445ef8b1b15b632f448289118372120a482c46f178631445ef8fe512e23fa45c08adb16322a4456c8b1b1f762f744698be3206a20544068cbd119a235c5f38be1030a2f945ed886b0c8a21745208a4314aa29145298a651eb6225c21386cf01022f64488814d149e319c4828b672092412c82b4ff59f0e36266c487129f771edc7fb4c518f622f8c510c3ab19c111be178846e92f328bc510446f875225e4549846f1fe925e623789791a9640145f38fbb07de2d9c7f48b8117c60dfc1fa8be512e22b6c58d8a9318a140164bc88151fc93f7e808885c88df3eec4b8897908de11cc1fa8be5200a3fa45c08be308ea3f7c81d4e6b948a18c4735503b95b62c6c54988c111ae2f9c628cc51200d40167dd846f201d3eee1d48b1b15b625e47f28cbd05e206e423d4c85809a04da4bccb1b152625e464283f307e201c41788f4b8b722102642c97905e225ea4bccfe917022f7c4b88b1b152640145f187ab1182233446b8bdd17ce2f945ed903510d632141ee83ef07e60fc45b3807105ee133c3c181ef065a25e44d08a5d149629ac43f885d0e0e225a642c971200a2f8c4668be511ae23045f38fe917022f7c3d58bdd206a401c7f28adb16362a4c7dd8c8510a61d643aa875707a600841698f4b105a167c2ce862e990b1dec3be8c85099e083c0384fe585e23f9441c500797b62f8c5eb8c311fdb33f47c34fe585e23fb2642c77b0efa13141028c851fca00827f6c9711fd22e0456d8b1b1526234c5f18fed17861edc3d88bdd17be230446688d70ea62f9c5f28bdb10d6191481a885d1486291453288971f0e1b1c5eb8bd91c061e843cf9007047a08e42818475012a00840a6903aa06b0dec1bf9034a00f2b6c58d8a931f0e2f5c5ec8e030f421e7c11e8503012a32140a683d49fdb2c6c5498fed200d40de5228972a00f401c56d8b1b152640da82dc75320b3083c3be500791a62f8c1d48bdf0f562f7458d8a93107616e48034a1d94aa2872803c47b1076401c10781bf00e1401e135852b0f0540161d5900e92e30bc44b84fef82de11fa4b8c9710ff620e24bdc3a908f925c63fd8fe917022c6c54982f111a6235c5f18bdb12f60f741f783f308de11d41f88b671fbe01c417b8fef17861edc3228bdd10ba290441d8a550ae625c48034fef8ff63fba4bdc8c117ce23345f2886b11a62f8c7f48b8111ae2f6c17887fb16322a4456c8b1b200a14343d887b70c8a2f7c5ee875320b20dec1ce885d16ce29045218a3f05ee29545228a6114a629944bd9045208e417482d8be0a0bb21ac825880101022444527890520ae412282dc7e5107616342b685bea0b3234c5f190050f6e2f7446b8bdb0c8a1ec44608be7119a2f944358fe917020bc458c8a9115b211ec80081b116ce0bdc1bf885d1482290c51f8a55148a298452989f714ca25ec82590451afe411c0408911122e293c4f889051456412440490578fe61fc402f5005978623045f382f10ff62b6c58d8a93200a2f843fe8bdf206f0ea481b883aa0ab0134134503785e216cc23d903710a60f540cd804d012a08f41345037a06e08f43d1852704d140163fd8adb16362a4c8028bdf0eb640ac1459036a00b23045f388d317c60bc43d5900517b940de3d0879f203613ec27b9036a0a7133c3c150518fca15bc3bd5011a0222902827c1a707a941362dd8736921f243c04046e38dc622b23c9c79306b9412e34883eb10fd412643e887b07d60fa4347805ea08f0b14161835ca08b10a4821c6d1113541062138c7ca00f401c3c1503f82d20cba81bc095190a40da36bc6d7010140f60ee83d2a077040c0d75037a06e0f52485c05f13e2242a81cc17f0e6540de0a48020a06b40045b350339a7e2782818c65910c940be07583609ed33da41b0502d90d621f246fc8df001940163fd8adb16362a4c3fe8be10eaa1f9c142883b051616e42d98071012a04fc80283d4a05736fc1e949a7947a269a814c28b07a53fe6064832e934b271c52789a49feb01347fa8ff8a04f0fd44444ff58cd2071409b8ff508fd409626e8618a04702e40b880e8a043077410d501f809a04b280ec1b108f5406e0f281e307a540663fd901789ba1e7a80ac04d0cda04d2809c4f70f3d) (ReplayFast.packedGroup 6 0x426a865cbd92152432c5f450e1875a2192865d0dd0b8630145fc8bfb15322b845908b4f16d6300c44d863303f2299453190c91eaa0dec44388650d0e19b47d685eca17342e445690cb1739437e1cd8862a19743748658b6aa1bb21cc60250cb97b2432c5fd50db8976268c4d588db0e9613ba86cc4231f29435e4938912a1ab41a4869c9cd14c5434617c83311f26033c06683dd07be238c44589070d0e4312867c1b3219b23ac49e50cba15230145fc8b4f17d236745d985c303f218cc5908ae115324324531906919ea2e12864c2f91a1a35e44e683311f261d0c3a280cf019a0f7c46d8903218f1a24862c4b70bd9430e3dc8b4ea183302440f8c0aa17f24e40d950b9a172300285ec937036542ee1c18b6aa1732d3c85bc7b917f542d63878d7f0d1231f2859cb4707062d8a858d0b107020e0c5af50b196820dfc5a150afa0d22e12856c873173942ae4399072a15330145fc90a78d962fa2852c2ff06b9428e13f87e8a143180c24b862aa13f16442cd8534a13b41ec251862aa137217461a90998f722d4484bc63b16994256294883aa127039c2018342a1231264341508f971a1fbc5c4508d96a219145a4508b98361ee45ae508989a61e02843c2d305ae07b2842c2430f51420e5c78ba720d230b2840cc171d32309283fc28d0fcd41f6437886d174941ee02280410c5541e62cd850aa0ef21b45ff5073a0e62e5283ac42116f941ce8348b7ca0e330a43f78c1aa0df069c0a8506d810e020c380506b8eea2caa7dec0311f7941a6210889aa0cf023c3805065806200bc1a250638ec61bf618588568df31bf404886f8a0c302340448700a04321bc4358baa9dff174c3b088569c9306ac0844e438eba1e7a720c34306920c2c10b4d618142013a645caaf166e01c2640c75515ff15343f24afb8066132c56d4af78c0605fc2ff4af3861a3202577c10506e52bae4378b9c95cf0aa43f34ae3946e18ec0104adf96da2da431d8b7495b70c64020804306ed2b5e018802f06912b4e02280430f512afe0ee8abe959f07e46684acb8ce61f92563c34506860acc10b4ac38a9a12a255fc2ab04292af6466902694f31d747214a71919e3922536c75d1c81298631a8c8a94ab215477f4021952e0082522ca93148928f65468a3c94772a1451d4a39956628e251bca9f146d28d65578a3494672adc5194a31955628c2517ca8f145d28a65408a2894332a9c50c4a179546285a501ca7d140528065448a0093ff2a6c4ff4a4f8862358204aca79012927f653c89fc93e329dc4f8403f805a00fa01aca6f0069267e011899e949b00c4810404f805a013a012c0990049012604c8048804b00dc0124049806e012204aca710129006600c8094802f005c04a4015802a0252010cadf0041291656d8020947b2b4c0104a3b9596008251ccafb004128de5738020946b2bdc0104a3395fe0082518caf3004128be56b802094532b1c0104a1995de008250bcaeb0041280e561802094032b3c01049ff95c600824fecabf004127c655e80208117022c010408981120082022c0450041010e0218020807f00fc0104035806a00824cfca6d00410236046802080830104010405f933e017a006c99f0019255e4cf8956810327c404048e993e223a249fc9f1127d24ae4f8892a920327c448049bf945226fa484ca29121123ae51488ea91cb28a447249fb945228624a0ca3d1281238e51e88e293cf28f450b4989947a26224a6ca3d1299249e51e8926923f28f448f48ff947a23fa3a8ca4f0ea126ee52789ba92c3293c4b0494b949e252a48eca4f123925165268944933329344cc495f949a257a491ca4d1245273e52289ce939b2954519498f94aa263a4d0ca6113992436530890c922b268448a4995934226522c5c9fb0b1524d64fd893493a727ec4f3456b945e15aa48bca2f122d213e51d884e93a328e442749cf946a213a4e6ca31109d270e51b884e8ea327f43a849c194061d424dfc9ff0ea1251e50087508b9b27442e64945939a17324a1c9d30b9925064e785cc8b17270c2c5456b937e15aa49ac9c10ad507664a281d8922f250c0ec4915928e0762486c94103b105b649a816c8103245c0404909922a020202fc90d00bd241e483805e91d7242402f400d91d60032474c8e900192396472800c91c7238c0064cc18ec63302721c0191c8538e64668e389c8300647204cad807632b2620cc4118193f460228fd09ecb177c7b24f278bbe3c9a82fc8cd1c6130f642c8c3ca0a31d548284e61862239826fcc8731bf135be3a38d6e9f9b01147e644558622115280ac3af20293efe1c98fbe9c9f1d7c7274dcb86fe372a662c045198903ce01c80f285bf027416f41b3813606ca069c02701a5318e4398c6283ff00a40ff41fd805207f2078c03901e108be01d822e846300ec1184233807608ca276c03d09d913c601e84f089df00f427744bb805612ea25cc02b097112fe01584be897b00ac25e404b8ebe3132012c0250095012601280488b57027c2d540d1804e034282bc86b113132564368c94a0430aac8105049874227ba800c39d20013cce4648f329df3196477c4db9808a36e2722c0331c8938fe0198e3e8a1701142854507808a141a284c0450a11013e01f804e8b7f029c2df40e9805e03a2179c0a505e531ae0228c6a8493010c12441098082042226ac03309a9)) (q (ReplayFast.packedGroup 6 0x946212889700f601e40398a65206e40648a682f919de29a44fc8a63131e39a40f8917b04a2222c1ee832f07760ee40668187031e0d7c87a870f0c6243945859172a1eb1a242f2890321ea273a128c89714ca39a43928250a2f707e4531898f14ca39a417c888922f60f745be83bb031e0d7a8bad15122ea38e48be518199ea45ca8bec89714ca40dc17c907522fa45fe7c983dd111145f60fc917b95a2299481b8cef110e1a1c8649179976245de32c90e4a2eb454444b8a6514c6263c81b914d05f233bc44483dd1f260cbc1dd80cd027624cc4968937036645dc8ba8725110d45de53489f9162223ac3448d6b0e1d38e68658e38a2eb2994734825184a233d48529173950a38c28b8c6550a6d45be2e2874d139d45b63b182830fcd45ae53e8b0320bd45a62e18614a2a329f48a851578b86273a8a6c2f907c2033c197513d8aae453489e9156a2cf06842405165803200540215163865e056c1dd515797ca2d6c615915718321ecc3de8c2117a645863a98da4a2bf24bc4b08279077a4576056813aa2b71d543c051598ea61df28abc7b918553ce642e87b90f661ef4318863b183230845e98f3917e945568a28bd6a2a71ee45ee51519606417c5a3514fa06e35b4197885d019218c4300514d8aae44f45f290db177d1a665588b390e1e1a64389513da1ba44f28a5c2bf11c145262048baea28302b4882513d95262c6c82f8baea1bb1a944434e718b2e3e322abcb6b0aae2fe2666ce7110b931be25585f08aaf155c6024aab892e18ba2abcaab18de43745a7913d0706333436886cf17b22a645708b2118061ee43208bfb10ba29045238a3f149234346bc8a1d11e6340c4fc914118b6244c487893712d2155c89391470bda17bc0678c7b0abe06cc38a51478d1a1a2463d51278706406617c90188aaf23fc5ec864116422b8454c838305f221242e285c711c607c41988f93019e17941ef81b318f61c542d185a90aae009416f8255222a20dc0e88bff0ff61f6a666cb4f07062f64320885d147e340c44b87b917f6300c3fd8ccd17fe1ff48938bfca28b1ee43d987bd17ba2f7c5e1875309fa363440c87a50ef61df426281db148a09242ed91438626215a8a0c42311321fec4018ccd17fd3a6e0f881f71d3544fe31586290a0613fc37f808f049544f66f48c00a27717142e388daa2731eec5e3513781fe04c2555caab169d44d607f8cdc95572aac63790b714be3002898cb2d15da31f2897c7bd1795391e2e7864d1edd2aae55586c71c8e31bc5a78c01044a3184896c7b317f908963de8bc6844308941108c5c95572aac60251238b461c3288fc64d0bfd2aae7238aab16a2303488f91218f66302288fc7530f7a36945e44aab9c8e31bc6018aab16d53ce62688cdd09fa180c0868532955743748908aab14ca35b460085cf1e7218c47d4911f09a233ac2ff8fcb0f060acc444511f8f66423279cc85d0f663d848598a7d1cb92aae44b87fb0ffa3ce441b883922460bbc5558fbd223d44a62d4870c95571d545558e5ca2472a346a18bbaa24344848918753226644c43228b17225e2eb2890d12914ca35b48968753224244ce6308cdd1b1a167c0d586fea2431d4c8909131966e2ef4897c7531f7a380c3bd912509a6210420482ef1f962242890cd610b9e21741bd90b10c9a03fc31481351c064482896cc1f16aa44ae1c1885ca253437444b87fb2246449e3a98d8d0f3e141441b91259ca616fa891caa7165e39745dc511f9f96394c88f512183421bfa88fc4091121447607f8372a0330f7c0fb832c9c8f297c6374d439a863f2c4434d438eaa222415982ad0f021f9c3f584cb0b32391a637cc6f1a86406460150c98c66170c5328a691eaa378486489cea22f2e4467a8bbea03330145f48b6b21ba42a488b8c31222a0be45ec8b4f18022ffc2e18383220221745fe8a3f0ea6376c68186132032225a6f6cded147d444e52489f90e1933363aa87e5110e22246669112a2372d7c88cccf516c5445e43183ad176544563aa888711121dec2bb911383021af2888c249221f076c3be510da21a2f6c31a8bc8a21b18cc31c8bc2a21739a48525109a1ca2e0a883d0db1765441609d80d3123e24c2881c42106bd44063a387fd139a43fe5318896a1fb167428350fb8ff620da87cc7530f3d43de2688bd4a1eb257c46d874d04f1405e80b8612a1e71d4c3bd50f18b1e16fa637c6f90766350c63750ef8f722d32876c425084631f2875c85306e5379e6f38a3e9a872a6c5918c031a862eca874ccf51765439e33290e587362192871c8df124a03c286dc66521c142e648f8906a137027c04d871298df42e420d909b173a31bc43a8bfb169e2ffc6f590c18f7230027d3cb231f4d31be63790c117f543264fc861309261c32860cc3117b22fa42e190c116d6170c54c8ae116422d3c60081f9070621748648a40a1832d446068b6d07060be442e8a41139a43044544c6f9ad631bc5fd50d1897600344d44493892615f42f785ed019a143c2af90da98df2f646378be8a19719b44304c6f8836170c54c8ae116422d3c5b58c0303f20be463790e31342213c4ea896f21962ecc2f6843d095e2e141be90d1043e26141ae50e38e7e1d045fe881f17fd432e3438886a1831cfc3a090c0a13742a45ce90dd2196301444d8a651ada426a85dc2f91399426e5a78c012176) (ReplayFast.packedGroup 6 0x1a2c6c08a5714a2296c7aa90371bc2340c4fc91ab1686469c8d68ac1160221642ab890f130e0e128d3cb4708422d0c5608a7b1602108c21282f91f26453419780cd234e46b631890e4a34f340c8d381f503f612b28d5d1ab21be41d28d5c421235618cc884c631221146ae3458d8114ae3d541f18d4914a2340c52d89f90aae295c6f090371eaa108417c91a703f21eec19980cd23561b2c2e18615213600e447d51aba06244243368bc4a34f469c36585c30c2a1c3430989a10072124a8bcd10922f241d2884d031221146a656e8b1d0959469e67a91a5a0622e0a77cc4230842109420d887707663be45a88b0115822d645a18b470d1619046c08a5714a2296c6b68d0313f221741bd858123471b1c3658b4d0bae03fc1b9862f0c520c44189865714062d2428187b116a93be62118421084a178477c8ae5153a2c945c38c0d0706468442e8c410c861ecc2eb8bc9232630228d0c38305f20f8c5208a3f1a7e35e44c78d8110fa449c7c9914d065e15a40f880cd0bca240c48388e3134224b44af874d0276467e13c83bc9df3108c2108425083621dc1d9868b1b02294452d8d0313f2466c1bd838315ea2cd45de8b8f1df246742c0c70f112e1c340d8858108fe120c48782b1126e105c0ab81b2a33b2abc20d86c70d962fcc2eb80ff0c520dcc317865706220c4c56d8bd10a061ed460f519b8d16360452d89f914a2340c52b8d6d206e3d542118421084a106c17c83e307663e4c8a6901919de0cbc0f880cd1c722bd459a8b8f095a43d65de83931df112b625685578d9e43d2256c90f095a316a128c55704a2466a88dc4212235466e5bb8b07150238c45b144ad920612b446f51998e8a1d0c46f42dd8d9645a2128c55704a2303c16e8bb4a32b1d4c3aa8c09227b1ff460542dd964e2a7c82f4251a27a094416e8c2ea30317142e388dea2fb1cf488bc4ab0efd43660f1828e91f7109486c42dd96b60b741c18c2b06fa445a16ecbbf16b60b747718c2a876b25f4531835f113603ac69842dd977e190442e8a411af22ac459c8af9121a3e4c5588b390c8221745208d79203221cc57c890d0572108c2128a3f1a0629244fc914d05861b3c62d9147121e240c47d915108422e441c9841b148e23cc68682f907ba0ed44e6847d03aa0b7412a85ed09620092486c64110ba29046bc9019229a29244fc8a3f1a0621cc0f8918122fa1094211889505850ed62e18bf51092190442e8a411af240648a68a4913f228fc681887315622ce457c82f90572106c212842108460ed41618b910d9e0e4c07f915106ee08744864251a27a155c1288873178221cc59f8ab71c6109461289194a32f170c5fb49dd93ba3a3a8cacb3f156e38c45e051838f66308a4b4c7bd17a90946128896923062c0c53e8b5920be42ca8c9c0ff22d5463e5a986c70d962d342eb80ff0c52195c3db8b48a30725a41288383231e2ef28bfc5d7216a091431786eb22c945ae32b84fd0c5542d6122850522c93be655785e10c6230c431f85d701fe464c5e8496984a23be48b59183231e190442e8a411af245fa161c64121690ae617c864110ba29046bc8331019a40648a68cef149227e451f8d03148e23cc4c7889911361b4436782b922a2243c62d88fb126e25a4481892f228e06cc09d8715077e16a40e8802505be095215cc2b9057e0b0c12a83bf02761ef449888ff0049464e1b9862b23230c4418984f515b5463e59b8aaf20bd46363d78c1ea317195c31351898f762f428c3c2bf18f9460e01481f103ee460c320885d148228fc5248d791a0627e48a69187231245f48c08895084a108c85a51518c8221745208d0d22a146265378abb1c614606320885d147e340c44d86cf0da222645208d79229a263c68681f100520be48c0898f1a1a07dc0f881f900520be434491471d36242c62d89cd1006201c15f8947091e0ee419585f0a30f29dc04b8e30a30345d48c085c50bda461624789cca30323944718933122604ec8c05183955e2cdc7185181857e0efa8bec64110ba29046bc914d147e340c686889711321b44367842322a3243c4898c5b1206451c256917511c53be61288b471df2454436386d10d9e1b2c5de8b1115a22ec432085d722f6225442e8a411af245344c782f91112221c1ee868707760ee48ba914aa2f7190442e8a411af240648a68a4913f22a2c5688b1111323f64211890f18b624dc4819147036603fc38a86290b52195c5d651758b8e033466644ad8b8a12b42f650d786be411c86b80f2a2e73dbc5c751519df2226c2128423177a2c445688a8b0c8221745208a491af227e48a69019216b42d40d989371272243c8a390f59af61c3277cca651ada2ef471cc64110b909466ce825091e32c2c77c8b1e84a3094471c915084a309443fd83b31112221c355840f056220e2128c2510d9643d44788a65206e45fa87ac2510d9643d4478c89918c645cc4789180a2e745e47ec50f5a2a2094436586cf0da21b1c17c8a63131e43d48b9905f0e4a2c7c44585d707ba19fc09c88f1077545ce54b8d371c6943d65329037229a298c4c781f703e200a417c90f508462c44568891318b622241ee832f019a457c8b788e2a1eb299481b914d14c6263c73482f911120f7419783bb019a04ec498892701e60d7c5d8917716f909468a8889714ca40dc80c917504a245fa818c3ad2061)))) (q (q (q (ReplayFast.packedGroup 6 0x1f9c55f877c92af31ec14f83bd0272397a47eca6513223604347904b0846109417c83e31f2640647fc81f118f6242c1de8c5b12ce1b3c13c905d112d075647e81d48543108c21282a091fb0be4365895711fa2ab4677863b1a39255e01e803915ea18ec7eb48fd94ca3e1c3fd86cb0c123604347868707c621f48258423084a41743c88631186218ec31c85d1184a2f444a08c1703f22b3c3fb897518f623cc47e896b18b6009416f8dab04aa307c10e875b0f41250626885fe920307c463a47918d962644211842505f237bc2178c7b20320a7c4b783bd1bb604ec28ec5cb016218520eacd810d1e1a1c8258423084a07545eb8bf3152a2b742e887b917da30f4150c85d148235e480c8c7b18b61b3c21741d59b021a1c210841b0766175c15081d515ea2b4456c8ac90f720e4c32680ff15d20dcc188831315f617fa150caad15222a2c54187b90c9a0e4c07f8aa106e633ec119c4cb0bfd07562eb8a651322360434783e310fa412c211842505f225047318707112e41740ea83bd053e242c4b38a2304f21fe40eb8d4f159d075644b84230842109417c83e31ff225d44b788f3134246f40fb87f70542075409d800700121e446d58947138224044ab82330a391e460408913128e23fc3c8851c83ab24c449988ff12a624246d5851d03aa08ca8dec90b14461da43fc4ff985f2406419788eb015a24cc09d4e638bae3604343842105f20f8c7fc84250846412c6f785d714ca26441f1887d1b021a3c20d82f901fe46f444b842f0ff6417463d9019053e1fdc4b788f7077a2684525813b0e7a21740548be3155e2ef46128c170c9a0e4c3f38c8120f6078c1bb49419b021a3c34383e310fa412c21082f91282398c7fccb8f170221743268a411af23fe4300494194ca26446c0868f07c621f48258423084a0be4383889720ba25041de829f121623ac4b382792387001c00585cc9283108c2108425016a04ec498893311fe254c4a0890911d6002c6d581f720320a84119897511e6147612a851d0049398e4c88423084a0be46f791bd085e31ec14f8e63077910be53289f7127210bc62d51bd8846109436386cf1c8e316c5f18c7b22fb34748934def94ca27dc499892d121224dc367842f9af606cc389418785f209441f183b3204237bc6088ab515fa2cf45ae868b1b02295c5288a5b1eaa37844c689f922fa0df41c18c2d178240c45fb86330b863f0474791b1139e123c067842f07760ee40eb88e3126204ec36681870e1d10be319842f033246be0c5870e885f18cc74780cf1f82123c8d885c305f210bc15e83bd027624c4496892711c624dc07887450366185c2498714885f10bc4ce893f010206cc7e4517d8d16360452b8d6d206e3d5417c83e30766408471c8f93159e30b40f78c1b1bd22fdc2e18fc122fa273a77cc73d0efd37be17c825107c60ecc8108ef91bde2a74592918f235e01ec5da903117d6170c36a91c7113546be8c78b51238646bc5928a9d05f20f8c8e491bd1131472617c83e31006201c15f8c0b18120ee43ad8991206e3e4c56781ef0efa301a8e1d18f23862d428e3ca6514c6273c69f898f1b0221f41dc86930d2a1f2c0eb829f1216259c13c51c395ca2a7459291c3235f2ed41be91aea38b0be452b8a51206e273c4c683bb0772075c3e6827900b207dc09d80cd0665470e17c83e32352359c8deca6514c640dc69f898f229a40646c083bb0d2646f44968902a3530be41f18909121e24cc8d48d8110fa1a4c34a890319e7406414f8cf312dd46a617c8a5714a240dc4c691bd0775463e5a882f907c630341c187b9180e31045208a3f1a7e263c681887d077222643e3826d0ff646543f38c0a988330345a88b27153e178462087b30f7a175c6048bc922131d4c8b58e032326363407e80f914da206400b80409bdf0be41f1868b1b02295c5289037131a340c1dd83b91132226c6cb82bf0d8e1b443678949231e18c48848b01158224244998def2379442652b83e323520df48848b7d238346fc5d851a9857e40dc17c8f9320320cbc8de81f10bc624cc4e78965234b1f3413c518f8d1636045288d0311361b3c368889907c60be44c683b9057e0eec52d89f914ae40dc7aa8d3f1a9246c48c78b011582242462d89330276033c19985ef039a46028c7cf5511361b3c36886c711320afc6cb903705f2463c1be91a9234a2df28dbc0cf066546a68d891a9237e2c744848c5b126646da8dfc5d70cb23dba8d4cad120622b728c7cf552362226c36886c711320afc6cb903705f23e4c8a69019237a07c44988933235225942eb865904f20ed4314916f01fe2b2447149498d9e1b44363868b1b02295c6b690371eaa0be41f1917316022b045ac890f18b6190471c8949125e46c4858813b231e01640678767066646e60e681fca2e71a2c6c08a57206e17841f191b90c6230c432085d715ea2cd462d892f237a0df48b951bd85f2453419791bb819a04ea8dcc68b1b02295c81b8f5505f20f8c6a491a707062bd459a8c5b125e46c48dbc13b019e46d619985ef236707c48c051b18b8e03342f751a78d16360452b8f551a92296c4fc8a511a0635b481b82f907c638e47c9914d20320cbc57a8b3503e203342564ef98766094481084211df2469c5da91af99ea2e1a6aec6d31ab946ae2c386129bc71b4c6f18daaa34f108c210842507c6) (ReplayFast.packedGroup 6 0x42fe0b085ab0e2116965f18c170b4a1344064833303de456c61287fd1c66307a640c383177a10845c78be3084610941d98c81217d35f631885d1171e2abc4c98bf30c722f444a08d7d182d42fe2788b3515ea2cdc5578aad0d461a9c038829918f637bc62d4c8180ba0e0c5f18421171e13c444b9037177a2cd457a8423084a0be41d98def0ad60ccc0fc8c809bdf225c4008def184915ae484856b1242001c0694c81870632042d2500b85de2102803c7fb155e391c07f8d3906ee0dcc429831106262b2c0218c250a063f5e3fe8c1e9cc718c45f18421171e13c42e88bbd166a2bd45578aad0846109420d82f907c60ecc6c0904b10fa1a1c347899317e618e45e88941182e42040fc8e990fee31ec475890318b624844af8def14ca298c81b898f0666034c00380ad233d37be44b8dab0ff6307c3ad88390f421f9c16482ef048a0a3a6a7c251076640840c3870b07062f8c2108b8f09e22ef459a8af5155a0dec211842508360be41f188770ea240dc6f087cf14a2296c68189f90b021a1c34786911a9d35f60fc8333019218023e7c3b320420dec1c18be30ea2378481b8421171e13c4211842505f20f8c6c0904b0d0e1a3c6be89f513e6263c68187cf112d35f61c18b3515ea2ab45f18d4f8f92198c5e88d4f123a31ec61e81f70665353e49c8c5b036633ee2d387128f930e0c3e48c818192094c199499381fe0dcc69c837706220c4c2ff849700851f3e1d9902107c621f46c0868f0d0e412c5f187511bc240dc2108b8f09e22ef459a8af5166e2abc5568423084a106c17c87fb20ba30943df8bf31326305c3e787550cc61f9c3f28d6104da2afc2a583bd0f0204e42fd8e5f0e0206ac0dc812c932707e43fb833318f623ac62d89210b0e034c05586188f9f2f8c2e88b37155e305c3e487551902038c06c85ff0fce28d4269828300e11efe72380ff0dde1bac1b9837710a60c443f382cf22c91d462108b8f09e2174459a8af5166e2ab4211842508360be41f1899114ae29947ea842f1b0221f444b8def0d0e1a3c3fd905d18f6309414f87f7077a305c09c813b0eaa320472f868301521f9c2cb8a3503c60a241bb80fb002d1c2e0ea8d6b08421c2c5888cf516111c2e385903707c60be419788590842264c52d89f90ea21efc34881610e1e1b1c36587cf0cca45e23dfc99314b627e45288d03131a40dc80c82f919de108c21287bf14371b3c2ab8d7b0d1e433c38947bf87c640dc7c981f1159e0be4197901919de24240408c5b124224f450d8c7b22be034c0d9868f015e1c544e785a90e8e1efa4c9c3e3206e3e4c0f882f9065e40646778423084a3604825887d0d1e3fe44818c7b11d6257c49c89210366034c00280af121e273c3678957077a264c4ca89f914d635f24abc7cb04f11e462a285be8e171c2c3a8cad121b62b62385c70b12de295c6c0868f0d0e0f8c43e904b14ca264421184251bde255c21788970f221d4486d8a8a8ea3360434783e310fa412c211842505f231ec82e829f0fee0ef409d80b5000e00244d087870ea11e465488baf0f2240c45eb49578846108421282f907c61b1c36786cb18b61f3c4ab8a8b20622a523e7cb81237e2f5a385ca571b021a3c34383e310fa412c53289910846109417c8cef1f26406419788fd1ff207c448180c915b20ef44af8f9f04f22b743e38f8683ab10840ea8a571ada1c2c59a8b191612217431d86450ba21ecc58e8b1523262cb2385c3e305f2075452b9037065e03247c981f103de2b3c80c8cef14b627e45288d03131a35b46f084230842109438585a50c76191425e87b300b61a44065816102b60ef43848ad915922b7456a8aed0ba2464a384c6450e121c446bd900a8e1318ec31886c70d9e2254040891312ce238c13c874d139e170438487cf1c8e30ec5f689ad89a21e0a3e7cb8922b22e2a384cb811ede401a2d2c63117c62e3c5de8c170ba2180c2688d6117a218e41c98bf301fe04ca25ec4210c7619143d984bd15b22b2456e8ad5226a2bb225ec3e314ae40dc7c981f1159e0be4197901919de296c4fc8a511a06263452c8423084a12f434787071ff231ec4818897077a316c4af880104f112f62118425097a31ec49c8c5b03661b3c6bd8710897b108c21282f907c612f444b856b0b4a2004388915f217d15ae4848c5b1242457c06980af015a273c3e683bc897b1914211842505f20f8c3678709121223b462d89211352457c06987f1001202bc05684bd139e0ef43e7856a8e170f8c17c832f08420ecc42e8b8f177a1c2c34881610e1e251e1c9919c8e1721745f183e31f2607c456782f9065e4064677870b0d0e1a3c67d470b88422e3c57a8423084a0be41f185570102316c50d8c7b22be13c438688970b521ff43df44f18d8e1b2c7238bf283ab108c21282f907c63604825887d0d0e1a3c57d81d5206e37846b68cef1f2640641978acf03e231ec48588eb019226b44908cfb0c621c1c38587c901a6002405789cf000a13c462d47c997c6162e2e8860089e318ec32287b309e2251c82e87c9112e162c5344cfb95f60be4677901911d624841f1832f019231ec211842510ba2f8c57a85d118b61b3c3008c3d97c6034c05780ab0c9a18545f94afb85f20f8c59a8b190f7217445948afb0c6219144a08b1495f721745208d79065e032430284d113831ef458a496b8eaa)) (q (ReplayFast.packedGroup 6 0x61e0c3870b16ba2f9c622837d07062e4c8738c2c99e7063c058813a988b061c3858c1104a22f9c5ae85d113d630b46228be699db169c271851e988b19948708bc093db199430049eb97ce0be41f187b9183627ac52b90371ada0cbc42e80c90c62191487b860293d71ee460d8be71b021a1c4f588f714962174318864512822f524f5c3e317ce1ee460d82f9065e032430284d112d11c2e0c383b304a240843858b5117b617444f588e10706303486d8bb491c32c9454e8ae505f20f8c4f68a5714a240dc4c68d03065e0eec44c889b1ace056c05691c9032623824f6c2f907c6360443e856919e61a5c0af816907760cbc81b899093d72f6c5da89eb0706436c60649eb976a10845c3842513d233d460646978d2e23ac4f549e997b60be41f187b9180e27a452b90371ada0cbc42e80c90c621ef4622860293d32f6c1f187b9180e2c9454e82f91b0221f4343914f132226fc0b4832f11ee292c42e86310f7a25045e449bf8ad20be41f1869713d227b44f5892d00be406414f87f312de0ef409d8007001202d43d989bf13411c2e0c382f904a20f8c1d990210e1633b45a58b0114f6458c69e889b14ca298c81b8d3f131e3604825887d07760ee4347829f230f241c48f894d230d467e00b8a02a30f0a7c8cf80d3066607348c3519f800e02b419991878ee607f269ec37b0d962d348af8d3d16b1457e8af90b0a2c729ec58082f907c63fe48b1889b14ca298c81b8d3f131e3e4c1978d8107760ee414d81cd015a1a3c483890b11d625344b3893303fa04ec74c807b04f1458e7fc8ac116020be41f186d10d9e458c52b8a51206e2634681832f07760ee444c80ad2295458e3658b4d0d9e1b447fc8ac114f62c041f18d8110fa1a3c383913510ba297c5ac513585f2290451f8d79131e340c7c983b911320a948c34ced85f20f8c1d9902119da458c1bd837d0706467c44d8a6514c640dc6f0898f07760ee469f82f907c60ecc8108d81209621f4343868f053e44d428ec5d1171e2ab457a8b35177a241c475891f1266472c5f9851d0c6218e45e88941182e07e419980ad01a5472e59b8aaf0ba2391c4b586ef0dd610e47cd51bd802e28d28cfd13509e313c45c7516399da174417c83e31ff22bec8e680059ff20be41f18d8110fa1a1c3478cf3000a226c5328a6314d240dc4c789f919de0cbc1dd80c9015a1804318909b217100166c0868710b20be41f186cb22c625dc0028b09163a192c7cf83b50192324a002c6d107c621f46798d810d1e3fe417c91bd11d6001401c8ac912660d7c09d897d131e0eea8b1c6cb0d8e467c8b191c79c8e2c728b1c6cb0d8e3fe48de8e4715b93fe617c83e322c52bee17c83e3238e473417c83e31b0221f4343868f19e62bec8e58d811ff21c1c5568a839b962a0a8e3c2f907c6471c8e6ca5714a240dc4c68d03065e0eec44d80ad0da244128e3c2f907c6360443e86870d1e33cc57d91c72397226c5328a63206e263c677832f077623ac056892101a5471e36386cb1ff2467e7238a949ff336043838d9d237a217457a4ceda21233b41be91c71701147628e80d302760ccc0c781f10c32185424888e299db0be41f18ced17023fe48b1d04b14ae294481b898d22c53fe658c8a9105f20f8c8cf889b14ca298c81b8e691a7e263c1af8d810776063c3478ff8a33f2b6458c8a9105f21b2c8de8bd71a7e175c32c83b499db467c3188ced175d471e67a8baea37b1b3c36882f907c6360443e868f19e631ec4858c5b144646f444c8a6514c640dc4c78ff9077546f617c83e310060afc1dc87f9132240dc5674cf385f233ca8cfcb1915220be41f1919f0d96365c5328a63206e378469f9019065e36048258def0d1e42e685c80d2a33f2f5c8188baea2132c645488a9316362f8c1c187b917ba367442e864518621ecc5e185d722122f7a6cec2f907c6290451f8d3f1af2263c6818d8120960eec44d868f0da23fe2385c1870766094481084210e162d0c5a38d9d19ea2d62894ca5b13f21c3a731c68f225136762108b4314fa2d2c20d83b319020dec6ce8b4b08422d0c8af85d1168e2b0453e8b010846109420d887707661efc52b8a5114b6378468189f9112e1604343868f0d2225ac5a68d4f9a9e35fc2c381b30c32184c49b85cb124603c26a7c4230842109448488ed127a272c0d987130b56145c30c8613016623ea3dfcb4b1686457c2e88ac114fa29ec58082f907c63604825887d0d0e1a3c3df889714ca29a481b8de113f225ac5a68d4f123a31ec1528e629a9f249449c8c5b0366353a4b5c64d13251efe8258b4322be2b0453e8a7b16062c043fd905d16ae1efc5a6842f18f61fdc4b58b52885f24942178c5b1bc246462c391798c32184c05980f0a2bf1b1c3658e47169932062108b430846109420d8b47158229f453d8b0107660e4c6408d9da11a18ec5a680ff1a7246441b94c8187c621745208a3f149234fc6bc8d0313f23604825887d1f261a3c1528a1a8e17061c1d9825120421c2c6ce8c80a26b19944344e638666034c6f7c0ab0b96185250dcc7b1436316a6a7c7131f9215f42e580f10c31320612883b32042061c385838306f6108c210842508360be41f18be315ea2cd45c78bbd09e2353c7318a5714a2296c81b898d1a0627e444b8d7d0d0e401c6408bf300b618e45e88def11da272c2d281f90666) (ReplayFast.packedGroup 6 0x195c15c490d883644fc5688a6f15ba0e4c2eb80ff0cfa0dcc31783110626127c022405790e6061c1d980571b0a41a48418b4317022c24320890c9b0b0be436886cf0d9636145808ac116b22d2c5a18641216221742108c6322ea28fc63890d69b0b1b2c6c2915517c5361686d809f01362cd43208d84a1b7469c17c8641225628fc63890db21eb017401c803b06ca2b2202ec3830c8244ac5208d7919e2017286dc42120ea23345c84f7183e20cc202bc18700ae3cae5ad8caf919a2d1a4a3c41b168e0e4c8d14057830e015c4a38adb97ca23345d7494790e6226c20d83b304a22b6c59a894721352b6e48691a694ab175c07f837306ee1154189824715b645fc2818d2c921b21cc44d8423084a0e0c8be816d225629045248d7913f233c4161ca550585015e36386cb00ae2f8c5eb85d701fe18a432b87bd1785015e3638187195e015c486809f01362cd46c2c715128f361489540578d8e32bc1d98057128e027c04d8f2a995f18c46188c338bae3dba486c6cb121a2fcc54a8add00b9243636385d701fe18a432b91a705730e0c8958a411af233c402e87bd15a901761c18873121a0ae202bc3b3083609444a3805d00ad251e6b6912b128e2ef2128c64121e90176365816d00ba2fca0b6c38310ba32bc8a6405d8bae033c1f0841b0d8e03fc31486571ac2436c2eb80ff0c5e055c1b98311062603a409681b102da04e4342849f147a233451c405793ee1b2c439825100ae01747b88bf318662b741c182a09ee31b1c2eb8f7122fa2bd45de839322ed45f61c1917ca2ef45dc1c191a7985645ee4668bbca2ef017402b887307660a848ce42518d9609445fa9107919a2ec2128c6c70bae3dc4128802b004e2ab42fa83831a2233c2128c5d704a2436e1bd8393112a1b3c36886c710e645ec5de425184a2295657c83b5919a2b42128c42308361b3c36886c7227e243c63d893703661c542d485d701fe0dcc314862f0cae29545e98a8f20be2eb20c3c18704a20ecc8108b79076a2d9c86d9106a2c70f9443e829f077144fe212842318b5436e86d8b62a19b1c3c38681b30ac64332881c2ff2205441e0c38251076640848838b78a237226c211842510fe21ec386855707ca158c63e511986be03ac314510796ea0ed45b38b410b031ee43d987bd16de2dc48b08b64876b2dac1da8b7516da1a2c5828a7f0b022d7c5b1910714ca298c5348f551bc234fc4fc887f10f60f941f3903116d21b2c31985c31f821854387856701de433a883cb6d076a16045af8b6308422dd46cb903116d1160688c8b74876b0ed41bd8b6d0d162c1453f8b41216642c43208581223629945318a691eaa378469f89f910fe21ec3d987bd07ca0f9c5b88b6514562da436585c3220d446e5b68d9711362da436385d701fe18a432b8fe38f7a2d923c8c56d0b7d1606320868b160a2b1443b83b308361094211879114a2296c68189f90b021ecc3de86cb16e22d945b48a2b8bae464a3c8c41b0d1621fc1ee847f08fa06fc5838a810f721ecc3de8b6f16e22d943a982ef1fc50ed65b68b410f222dd488d8a2b14a234fc6818d9711362da436385d7237e19645af82ff076928ae5b68b410f2228ac5ba5133960e005400c8017145128ae5b183ad145618c44324a2b8d1621fc1f383e510f6446c5828a7f14562da436585c31b2e29945348f551bc227e4883cfc10c2a1c3c2b390e991d624f40c481b2945740c45b1479196da1a2c5828ac514fe38e43208a41147e29246868d3f1a0627e443f887b0aae0f741f283e716c643a46cb889911362da43fd86d11456201c4018b7116e61d6c3f288371c0636343c84a2b98b6020463d8a2b0fe21ecc40450e98c821a2c5828ac514fe0ecc20d84250846316c63d87f50fe2158c2b38b6f16e61c542f687550362460424081c905de0ba414787e7101a12b63d98b70830f061c2568c049a7b18ec5fb44ad830e2d3c256818704a20df41c190e91a7a2fe2870cd3f1b0134f61d99021170a300489990e111fa34f2874c18717f212b41c1837d06f6061c12890e9220e44ce8738b84a20f12b41c18187180143de2e780ff06ee0dcc1888313227e2b6a874c423084a106c1d9902110ee300447e8d8114a2296c68189f915c22c845c28bb321c246b42c050e1a2ee42a247ec68b17b112b60c38b4f030e2fe40c383b304a2408425688fd15322c846ce90bd1802441c25650bd8f7221745fd863b0c8a1ecc5f48bc717fa40663a9913291fb108447e90e9170935ae84d85570e1e264e4878161217923f606584ac91ef173c301470982f604da25ec3932239056e5c48bed1796464c60940cb8846108421285e105f20f8c54c8ae1164230043dc88f714ae294452d90371ada263468189f91f264064197885d03de07c425e87b300b61a440b080cb02b61c241de48f78f722fec5d98421170a2a6c5908ae11532106c6c0868711fa23dc525885d0c6218ec5f485cf0726264a47ecd810d0e0be41f18f9311fa07bc8a788510ef912b617c83e3095a2a645708b2117b21a2c6c08a51131a340c1dc88991136359c15f86d1235134f66c08d9b113531163458d8114ae35b471c8c00895b1c2c5ec82f907c61a2c6c08a57206e33bc7c9914d20320cbc0f880cd0d16360452d89f914a2340c52b8f55084610945708b211ad612b2385cbd9084610948d386411801))) (q (q (ReplayFast.packedGroup 6 0x7dc1998c3d0f91056e6068b5907c621cc17c815b03aa2f8c622868b1b0229444c68d0307760ee444c870b1135056e6068b5902b63002065c8df227d016602b887300b22b9454e8b2516a20e0c3dc8c0717f2032c5ed8c41231e109421191a0819717841c188730ba2238421289e880b3015c1f1887305f2032c1c18b0115821c1c5a5868b0c82360452b8a5114b640dc4c68d0313f201645a7890d11320eec1dc870b857e2522383c0cb0706015c5a785e1070629ec580837f21620dec1f1887305f21c1c5328a63206e34fc4c78d81209621f4347870b22c60eec8c383b88e17360434385d10bc229f4439841b084a108c4b590970f7d1c1e1c1915f15822c041bf90b106f60f8c3838d8114ae294452d9037131a27e442d805990e6226c211842505f2155c386870f1ad644fc4878333129624dc4e281b300b2016c0ac85ab077a1edc8dc470790e6226c21184250836225c2e885e1158229f458086870d1e1a444b58b4d0c761efc52b8a5b1bc227e46a740cb80ae0f8c43986990e0e299453190371ada34fc668885d10fa07bc3b980cb169642344d68b528e0f015c0658b4f0d322d2c5608a7b160221cc2e88c811b2e226444d8d67169a1b1c368870b10ba18c484687071ede31846c08b4316aa295c3c6910a8e1721cc7fc83e3148234fc6c0887d0d1e44d2065c0570d3221cc06581d522122f6234cc68b1c7235046c041d590e61c2c8cd81d48197015c439815b019642f454c8b211b39056e2f0887303aa3fe42f0887303aa2bea02bc1871e56015c0c3815b0d32469a657cabf0fd51a665328d6d0d322d6c5f2864122551a665328d6d0d322d2c320885d119a42ca559c5df22851a668958641228a30c20adc69902b6300252acc250e82305a0adc69900ae29946b6815b16b644ac31d86450f721ecc5fa8bd318324064610415b8d322d3c02b8a651ada061c89586310c7619143dc87b3220e29540ad88cd1771056e2e787b30f720e0c73482f9119a056c83a835f01d633748a54a558b9e3ea40c383b306963dbc07f8d390b361bfc0d690f707262ee40adc15b0ea61dec268914a8d33015c5328d6d0ba21a645ad8c2b07063ce234cc057030e45ec6578a650ba21a9417c83831d42453a02bc0572106303a1f0c31105731d8c42b405d862232d202bc05700ba30aa150c8570bfe0c4c18884c3146901768bd818680af21cc15c906900ae17840c3805d16b623645c883930542391c1f08bf4854321cc8348b9116b62acc44d841b07660a84439906917222cec55988970ff6226c20d85e1076617441f08bf501fe25ac52a83730ce6308442987e50ffa309a1f0c38316722be4439889b0846109444b90690c7621748be8a41147e29246bc8ddb13f20f8434c81b3126e248c8c8890ea3531ef45e950f58a06390a02ec05d21e90a8615086f8a2ff069c34150f5995e061a837c2470f410a8632690f680bb061c02b82b921ea0a8402e43b58366242449e42a190e641a48bb83b30ba21a9464c82a10c6218ec32285ff0c02441c8a584c301c60364375907b20de0c4434188570ec63e32150c87311360ed41c18423084a41a48958a41149235b46bc89f919e20f8484d82a122fe242449e91a383661c4c2b0870ea2ff45dc44b87fb1b5620044668bb917761d6c42b87e506260c442a68a3ca28f091c3d450f58572015c0c390f500b92b6e56d885ca1eb0e0c439889b05f243d431d885d148235e48a3866322fd0f86439889b0846109417c83e1058635ac19742b9830e0ae48d3517f8f7a452a8bbc8cd16f9452e4668bac85731b2c3638057057219148a58b5b17ea2f4c63091558f6630828a5c6450c621b2c36382f9030e452c5a7915f169a42348a38e4718c225bc5a18b5518e21084631878d06b9452e363887307061ecc87a914b21522f1c6308bfca2970be435291471cbe25bc09c898d2295451e2e886a50c020324750832e85730ae402b51199762391c83a42c385f20b0a15cc18705721b2c36382f90ba2451c5ad8bf5070644ac723864d147e2e4463884212231451e36386a51cbe04e436586c710e6451c8af8b4d10ba391c5208b43131e3a847ed5147a25629044c7887305f2451c8a5cea10775451e36586c721eb108446690db96fa391c5d84057830e015c795cf2b181d420e79581869c0f03fc7038f6ea07f0be419783bb077203340c9914a9e5723345da4057830e015c15c4adb949227e484d42b9980601764668bb280af061c02b805d1e560ae456d42c387c240fa15cc68d234e21cc44d8423084a0e0c320917d225629045248d7913f233c484d82c280bb1a1c17c86c70d9601745ac8b4b169a175c33e867f0272408c3658b4d158229f453d8b0316021c1c36786d10d8e21cc1d9890d1132251c4c88d6d10ba42cc15c90b0928f0efc1dd829d057e451c62d490d8842251c5a1405d80ba2b6a15cc5d701fe18a43178657093e16546b082b90a11017602e890d167236164668b10921b469c38386cf05f20e0c8be912b148228fc6bc8c7119e2451c87a8421159244fa02ec6cb0d8e1a1c486805d163a175c07f86290cae2702486c3b3155e2cdc5f985d701fe19f433f86290c5e408c32b849f0b2a35842848bbd057303fc1c9812d08d6295202ec7070d961b3c3638687070645f48958a411af233c48a3890d00ba2b742eb80ff0c52) (ReplayFast.packedGroup 6 0x417c60051ad8842106c1d991ad236e2cec5c88bbf11ae013e0e2839309060ac420b818102fa1cec09b85bd009d46e62dd873aa36f232c8408421236a1acc34f8bb3081200b40178a85038a0e4c09b51b59196221a8d9cbb7219a2e228d6c421083646744658888a34f1ef45d6519d97222efc8cdc8d721994646177883ca31f17244e651878c6e45a28bfc1cd053609e28bdc4ef0c2d45ce19991bb0779073e0e781fca2bf18dc8a7c5c322971854763885ca28b1c1434b5137838a44da8a1c423084a21cc8d0912a94bb265452e5137872644da8a0cd1313a144d62e18b4aa233446462d51298ba21a6c3005119a3322682869d0d31131442e24f85950a0d44263a788e291ab235477151078cce218287bc6e50dc2459286dc4ab019217c2866c1c5217b0e4c23f5081a17a420285fc02f00662a4c3578606a17b028c05387170e7542be2e78600a12f07143298d1aa107071439a50818146029c39c501d807a00e430b50198e8e27327fcc05f13953f8e1c18bbc8b03196c34d85d11281061e0c389eb0b02234c5b14f398d220f9c43f44bf897e269c4834f2b89563f02645cefb10f51606645887713d62de45b68b41030e2dd446c8f2b0b021b1c3658b6b16d2175c7f18b7516da2d043dc87b31ff22dbc5b890b10ea6363463087fb16ce415c6828e388b033cac5ba88731682226c5328a6314d235b469f89f90f7a2d945ba8b0514fe2db45a087b316e23ce440c88170b0244cc5b381850d16190443f887b07ca0f9c8664f3996822dd43d98b710f722dbc3a98a811b1a2b7c42e90b10f421e7c122824709ee13ec0218f3922653cae5ba8b6d08422d7c79586c70d962dac5b485d71ff1401e152887c9ff32c1c5a087bd0f662d945b884fd14f23adc317810514513cae5ba8b410f7a3cac5b24f3986263efa795c41b16ea21cc5b68b411e561fec41888970b0229945318a6916ce35b469f89f90d16190471c887f0e1e0dec1ee901c9e5710845af8b4116ea1ecc5b887b916de1d4c20d8873160a2b1453f8a8116da36343d0879f15be091412384f709f62b4c899831302020dcc1bd885d148228fc5248d6d1a7e340c4fc8fd522361a2c6d28b669d431a1c75049478c820bfc1af90d70b8e02ac05889471999322e4f58c8b16ed3c7611390a49e3712642b784d69917061c4668b6293d7061c02b89eb191536ee3ac82090ef927ae5ae89eb178136768948d8093d727ac4698c2c93d730441c1869917ce30142e889ea9afb04e41de4d4f8e9a238a645c057185e061c640c8cd178131165ea91611845310626f891c9247248c46d84df22f130f626889578b9e19242ff494b815603ca128c64d0c01075e2e886a50c01015e0c38057000a234c5da419383ae255a002c00500ae061c4698b46800b09441f1805710e60be40c380051296234c5d7868b1b02295c5288e69131a340c1dd889b1b2e359c44c81930d8e31045888c3c988300e401d8ae115ba0d948df8ac8987b0be4528898d07720afc1dd8a57206e2434040890918b6259c49991c50b8e460409d81f1236d2bee62b8d8092970f8c43982f9084a108c4698baf20ea2a2c5888ad10d16360452b8a5114b63d5481b8d0313f23c742ab913f236a35ac36386cb23822eca3e4cc57065d001612883e300ae21cc17c85e10f92252c36386d10d9644644f48afb1ff2001452b8a51206e2634197914107752bee1be90da93d3173c2e890a892971784439894b1136298c69f8bb30cca17446dd80049297075483a494989a2180a48ec5c90c2524360138029066523866c08efb0e191f3e43990ae8f9310bc02b47bf8cca219a3a8c133026a05dc0e3470b875a403a383c0eb22d116962e186128ad70e6c807451d86260c4451e442f8cca3de2150c6c71cbd09460c38057118a234c5df41d58cca3c6a0adc5950aa101668bf867c80af015c02c8b5902b60dec1be8b8f03aa2f8c6008c0d0d16360452d89f914a2340c4c68a57206e3d541f1887305f2094444d889907760ee46b386c70da20afc8b94251966a2bd45568c0d10e60be41d9841b084a108c8ce82511ad6155c19985ef236644fa0eac059180201645ac805702b60df460684f10bc20dec1f1887305f207545328a63206e378469f898f1b02412c343868f0542458c28e83ba8543016402b8b5902b60df41bd81d514c634fc6c08687181a0f8c53290370bc20be420d8d7d0f9d075602c8b5900ae061c43b88d902b60df460684f10bc22e3c1bd8b3515ea0f8c43982f91136225c20d8425084607546c08a5714a2296c81b898d13f20a846be86a30d4e401c6458bf3053218e45e885a503f20ccc217890f0ad6271402d90be885f0bbc44b87fb1136106c6bd8dab10021c4460f8c2503621d6c23d82ad0fcd0a86439889b0846109444b8b3515ea0be46b585570e1e0ccc89f890f03de07c40fb81f912c224dc60b81b302b20ef413c87fd22b2307a0eac05916b2015c0c3887711b2056c1be8c0d09e221cc44d841b171e0dec1f182f90d0e1a3c34891cb17e60754318863917a20a8452b90371af90a862e88941182e2cd457a8aad10e621f484087f718f644fc6d58c1f0eb60a820eac059030e015c43b88d916b2056c1be8b8f06f61a1c8e58bf3181a1a44347887309e2226c2118425112e178459a8af5155a0f8c17c8751085e40dc6f0891d18f6)) (q (ReplayFast.packedGroup 6 0x4ac7de476d9a7e1db443d412b90a600cc018888b00260044007812b146a0ea48f6c7b91405479e4068d8c8edb34344e6876d0bd93ef67de8a8ca3cb00b401891e49f7b004c008800f025628d4429802d00623ef455187b923cd47ae2de8536a3d306b40d383d6a3cf29f48f2c2f104d531d640e8c74a3c31e7c8efc7a5103209228edc7430e8a236a095c8531f7a2a8c0958033005a004c008800f23b61954299886709fa28640098011001e0ebc3d78a02a3b704ac0098011001e19648ef8866825704ac335886111a204aa1e0c66b10cd067609b8133033a071a095c12b001e004400983c11d3a28e2095c00f0022004c1e08a39118a04aa820c6a513fd34ee37989fe99ef1bc44ff4c759036025256bc5990d092a4e21b88bd11590f061e0806700d221dc42a86c50cca3ea21e0c0130022003c1e08d5314790f061e08a8c91171dfc5514865896e12bc63a412b90c2046c09591e08783234c1e08d3b15011c1e4d08a5087832a7c42a8c991526003c0088013111628e456b83dd150a2a5c18d831907920f043838ab7075a33da383c68b0c6621ac365887f14ae3784383886499ef2154017802d002601a400788ad115639242cf812d0372025437d88271d552b5e017802d002600440078ad714520c6467b8ab7086e22b44558e490b3e0eb4096847d03720b3404a4ad787422b5a67bca97150a0044007831b06320eb44328109033a10d423f48658d9621ac34586330b8629dc537802f005a008c1d68865025a19b40d88a8f0e1e27dc4fa89f31eaa378469f8d030bda184c43f887b2096365c82284b109c60a9c820488b99ee479446491db1115479667b80670026004400789ff23ca478442a8e490212068c33f51e590aa071c0cd91d70cfd33de67b8a8ca3c7165c34151e1805e00b40098011001e04bc096866d23bf0ebc8eece351405476e008800f080a0fd418c51d9825a475e0d081c6a1571b2c85551d58c8e42ba8e9c0e50685474627484eb18b9473e205840d00e137ce44488870efa06046f951cd930a213a8e5c1470d05472624b850aa38b44a460251c198461ebc5ae4c9386be324c4be51bb87aa0ab41ed51b78576074413b51b390960cb28d6c55909710f161e28b9ea3532c9c00b8015146d31ce0fa8c729f031d6c7c051a787d21fdc43e51a18e8a0bec4e65189871e0dc2840c03d18f64202688c32f1a2217ba8a9c39f13dd450e37a8829116143ee46186e2a19b1d743af8a30a10316140cc8c5a9ba30d7c16083609aa7234c67a4ccf8c02180c0c08d52937f424c667490d809a14ca090c8530fc9032e2668956809f032c0c38121009e24344df8c170cd246224dfc6310f722a845748b2922863742486c3b310ee104446b8421083624345578b37171e19a40e283931ac2120c15882e9082e06040be812d01f603dc60089230b6a1b6c7f24923802e0064020490d8ece18c41f18423084a21cc17c912b148235e448689230cd21ef458a8ad52341248e318912b148235e41c18d3f1b020b0c17c83e3121a21cc43e898f084a1c1432f8b19137d013e0c383b3019621dc090841111ae4204210841b1246013c5c74923830e0ecc06588770242104446b84210836248c6b087bd219a2dfa491c187076621dc20888d710e616f44918a511a06071439c86c721f6225a8a4c1c5026d43361c981c5090604dc158817d082d04860c381210842106c8668421083619a48a44a2b89561e0a090c4210836061c0908a2b0f724332515cbb711ae46ca090c1210842106c0c38a2b219b2ef446b90cc9457108420d8187145645263de8bad11ae4522515c0cb084610948a9907515162b44588838310e62ecc8d0885d0f6618dc5dc8a2b1761454e1c180cb07c621cc17c892314ae40dc6b68cd1065e21742f189cf0e7a07bc3be4923830e235c2de8d810d0e071439d4121830e248c0904dd1a2a6196c8d449239246197c5d749238842106c46b865f12451c9e40687a08243032c20d81870e4e3f8c83a8bbd175e1ee45db91a71ba2134409086871b02295c3c1903703de3342090c4d11282181c42a8121021a0dca393c18711ae108420d872723661ee486651a9a3522f443dd8c16a3531ee4897517d94ae36028a9d15317c51c9e0c388d70842106c491872722921ef4866d0cd171d45268668b7e99a700bc0198606924743345c047278b7a235c8408dd1005a0714420873b05de1ac4356807089bf1ecc5e640cb830e032c0b6c66b19a5032e21082f9030e46b4318872707ba05b457c8b3915622e445df8c2b070644ac5208a3f1af2376c196832f03e203248d48be5019a19a432981c5072635845e98bf5025a170c07591690c2e1b4c26f80ca82db05b48db48fb89a61dea0b6c8cb07ba18c4210842505f20e0c895917d0f72290451f8d791bb633bc196832f03e245240b680cd11f62edc5748aa316522cac20384090cd2194c0e286b50aaa16ec5e58bed0e6e240c363892291f70e0c17c83dd0c6244ac5208d79065e4524066832d03de28fc6ed842110e645648dd8b1115a22ee43348653175a2ec42e184e51bc623ec30b51bb9196101c8cec88715371a7c5918a9aa29346d435786b30d3e2c8c54991488e4f108420d8727233946a632d91a88e4f106c75187270d3e2ecc34f8b23119612041778a9b95361ad28d6d1ad030d46de5de8b37155e) (q (ReplayFast.packedGroup 6 0x22e002808aa0c300148304089800a0222020c00500810236002808c80870014021507b800a41ea022c00500892b4e0028ad2a13b001484e4fcb800a3f2a35ac0050d6939760028e5c9c6300147184a71800a29c2204c0050811417e002905e991f00146474071800a01c238bc49f0e0a1c5c041808710aa140c37d86831eb20f347878d46a40f06040ba83d6a40b13348f6c6630bfd4106331812e998f15bc2a743c7855a0f1a4ffc00501120104022808d23d641044478eb313fe331c69c8700998f215433f8cc702e605428f5c6af23694796155828ea3bb0c2422d51af83a208ba8a4c6cb0e1931ce25b84af18e543ee0028043008a1eac50c90bf8eb620343d14afb8c2e161430a4aa3872210c481d4a6f800a010c02082f505ee0be451d8f8f140100c60fa82fb066100b621e801387220dda008c43d21f5003e57d8cd0800b00b4551800500260044007803107360e5c53750658eb6208c8f7503f903e22aa80cd1a707d2349a7dec6ef0c512a36284862e9503041c1bc46d38da636aa018ca8d23ca004c008800f0062280a0fbc1f7049500c60188a8d00260044007870b150228d2557c1bd090507de16b81f680632a340188ce1155d3ea63fe8f5a9df316d441b4e358ff61f9a6b5c1b1203d23d647a86129a771a2c7604d339172218a669c5c30c2d2ade33e859f0fc92a7e41286f1116106360c5818d11352a5e1c98a8f81fe355a544c0ff0ca635da53bc2d5049500b60168aaf000a354c546402d80260044007802d14ee280a542c86d10fd074e46081d2805b004c008800f005a28f20e9c43d1155072e0e981cb065929f64368fde94df47b451a4a298606171c4e6457f8e2a15fc2d5490187f60d1a47bc86d203100160028a8c911708f43d346c1902a22c232ec68b1b01182e32688f689c70a2c1ed41f7859e1f9a095c28b0fd9025616c845880d30a2c22483da80cf19ac699403383ee2402018c88b151d00be36984e30c25008e69d889a800b003c0088013000a28e4544860b155d0016008800f00262a245578005148a21dc011866500ce00cc01780690c06334c2e886c0804700bc0098011001e197489489fe800b2a2455780050026003c00880230e1628ba011c6310c7e04ac54f400594fa2a8c008800f002600c40028a89155e41245148095156e21ac54282f714de008c71a8a9f0d163ea432c8a970b861b2c86490451b2e109c77c89d513e635ac2f74ef9806600c477c89a09f532a247bc8aae94fb2a2455783ad0e162a3c3dd91e514f938d6335812a9c671f2443e4a8980260044007802d1511379e343887e954f20044874a8994062a063dc8aa314ef00cc01887b3154d265e4668888928f10a41af81971135222e01980130022003c01887b7154638cc3d88a1881571744302402d87524792002ca85012a2a24055888b156e004c008800f146a28e49038a2906fe00144a38a9f038a00bc0168997130a292c4f580210ca604dc1d48a03006600b48f58e3493d718dc42e4997838a00440078013240e28a41bf842105fe00bc016835f01d604b490283a923b9251e439842114ee29bc011864110ba290451f898f1a0631c46cb90431132359c4a340058022003c009920714520dfc55b887308420bfc017802d148a265c54f8005075227ac1af80eb026618c4326885d1bce2a5a4f5cab710e639a44c28a6514962174834863113d23ea24cbc00f00260044522865f217d222e0078011002602ac51c860b91923b8a0c7c73f1dc904ae1d689ea81572a244458a85012a02ac0958a8081571c1455b887308420bfc53b8a6f00260044011800f07c6265c46a8a351f7a02ac197896f206e340c638898d14ae415c8348d6706be411c1dd91631b0221f40cb890f0ad2057c48140ab87c621cc21082ff14ee29bc81f8d811cb2295c5288e691a0626341af90691ace0eec055818f0c16435a81fc6310026004400786870bd2334c5224fbd87c621cc21082ff14ee29bc0118fdf10ba290451f8d3f1af2263c6818d8122c6415c8348d67058615a481f869693d700bc0169148932f00bc016837b06fe2abc33591489117025455b8a8910e62a1421080130022003c54f812b145227ac4ff888b1b0229446818d970042175c4cb8aaf0756374a4cbd065132d222e0098011001e1a2c7de85d1148904ae095802f00620e7c1a240958026004400791af012a222a906c37f0d31482e245853a99ef350471c488b9182222c4554095887e110467b8094a35f222c735c8c11151265e382886f00260044007920b132e291452b8e6b1f51326636691ae98eb03bc30a4997953e004c008800f0d323604522868713fe174464c43ed91d6265c1f6488b802600440078c75111628d4047802d0062205450c824d0f6629f41788264954f38cc553488b8882004c008800f117a222a905c12b005e00c48328e390d3229045408d3f1d1a0d1a904c9a1147d481e095802f006210141a3506582560dec1bf90651501410e439842520854816017802d038a19a409752038c6e3a3a2b0c55f0ac23b02900c16b02ce3a3a8ffc6570c510f1e1e3828ea3fb08f417282daa3f71b7445651f987c63f7a8fbc23b08720dda8fac6530c5147ce0fd832ca3e3109c8238898a3df0a2c3f34fbd8026004400786870d1632645224d3b9ace1b5a095c12b1519222e69d88ac8257) (ReplayFast.packedGroup 6 0x1e6459d88ef13c621443028b2b0bfe1dd47338b370eb63aea477c7530eaa1e6459d80a7014a02140438f6b1ef91e663cc806500c221dc4ec88ef0d8a3b4e05380a516263a2646b884093b31e143a989d891df399c59b8b2f11de1e6463b8609010e2cbc7448b2b0eae142c05380a109a214c2744ce670f562cda591c14f07b122865918c770c7618dc7ba47998f32214403288a1163617fc7448b2b1e0e3b52744ce67166e1d4c79e8b2e9143228442880850106021c0328e890f3217847338b3700ca2cac80b8ec88f33228442880850106021c03287991d131d543ab85511ee11e6643b87989d0f3e1c59f47999656399c59b80a7014a028403180650f6e1eac3dc8b17165e2c0c3af8e871c6e20ec3cc879704d20994298821b202e0e7432d88d89143399c59b8083010e01944508ee11e022cac76987b71c6e2c5c38e87010c92405c7444ed39cce2cdc4508f011da53c7e429839106e53c0605380a5010a021c7804ee19cce2cdc7708b170f621edc78f4ee19dc2228405380a5010a021c7838b2b0ea63df2783ce67166e029c05280a10f5620ec29a8797165d3b867338b370eb61d547694ed19cce3b4275fcff90b553a564e385aa9143029c052883b1142210273ac6c71ee1399e7338b2b0ea61d5405380a5010a021c41d8841117220b2733c7671d2a019473a8661162e3b543d68e67165d39d63b38e95014e028403290171cce2cbc3d68b170caa39d2733c7671d2a0294050875f1dc21e643cb8e6716063afc42f82689ceb39d425185309e031d4c3aa8f7c9d2b21443928e951636180478080d911193c0642887251d2a2c6c2ff849d10c222e430080a7014a021404380d913fa1d8c7be4e9590c21c9405380a100ca17847808b2b202e231445c88d10a6e2cec59f8b27162e1a2c7b98e950f5a2cba74acb3b10d62cac05380a50eb62ccc74a8f071075405e24e84d89ee721440428083010e0194363924f163e189c3148e7709463e9c2a8867f0ec602fc4fe4e7790a239da7b8c67d1f4d3c063aa875310c2029c0528085010e22e47be4ed7829e1a0a76ac49d09ad39e605280a31cf13afe0318ebd04364062745c483086e105a675d01b049126fe34589bf1635184605192490c2218dc31d863d16362c9c58b8ceb13b2484458949df814a028411f839704d11e8e17d8f708c233a2c58b9249165e18443a98f728c233a2c58b8f731d16492459787a301d63b5c42e8a3f1a06376c4ef8b3b10d6184492788970ff63afc76a8edd8ba608ca76ac609010e3b36283879e9d7f2c6c2e190168c23277c59d886b0f4603ac76b885d147e340c05380a51e021e8c0758ed710ba28fc5918ddb0d961844593869b1636328c76a49df9d161e8c0758ed710ba29046bc8d0d010a020c043877b0efa12ac0f78ecd22663b7458d89df019217f475f4edd814602842e18edd0be13b3658b8d551d99493610e87a493bf075c59147a39d162c5c9248b2f0c12029405180a101061e8c58d89df13d61ef41bd8b0304d204dc09a823f24a9277e92987a31636170c9248b2f1482277c686924ca4a71e8c58d8e8b162e492459786090146028404187fb24a627ac3db87bd06f62cac58187531b32495e09b813524ab02dc08452538b862cbc5208a3f1a1a376c30a924da49e1a1c4ec85ed24971d4c65147a3814e02943d18b230d362c9c36592531d86277a3d1ce8b162e4924597924f2496185430c85c1109a13749298a3f13be31c43fd86090f6e1ef45958b030ea636643d185ff16160874265924d06c1494e7458b1724922cbc30480a501460284041885d0f7a0dec9268b0304d2007411f81090269492e9248b2f014e02946f08a651efe2ccc4388f009d17492492589d9249e2cac5978609014e028403285350a6e137424b84d9249a21745208a3f1af2376c3098619109a03ac74552518f722c0a745c0a3014202140418087025e04d406480e522660cc40fc8e8b1605493e05380a30d8e1b2c3998b26a49b029405180a1010a020c043837b026a04dc05b810901ca27f4122913304d20e0c581524b814e028c0508ceb0a6a14dc58d84dd0956170c76a89e113a6343452485f110ba03241bd81369dab170c05380a30142184c30b86c70d9603ac59387330d0e17b46868a411daa2172924c6090f0a029c05080870f62490458b52479cbe3e9a922c0e50c01490e11c8264a48314d48e48536a47f0bc441c523d8732218a91dc30907a531ce4368d3f1a1a211434585ed2362033c6398882a4730dd453b8372a46f0a343f5523586120d041fcc3f707f201c2919c7590ef948c636588970c26161c277522f862a0c5c51d522d8b9e192c2ff522b89fa33746c687a71c8603e43af8042a453205c37085a0a44f0ff444452258b7a196c3985223847a1e82910c3e307d210ac4cc8902a43f1104456521d916e486e415843f115548665858017002a006451d5217919a48561788840a4270c343ad830b15a6048424f879ea42316f446b873a98e70a946398567241f017c51287f89c030d743fd8e00a3c717448f18e5e831f0bdc0c74f1d97de3c745cd5019814a028413241fb83f6406248ec489123926fe0428083010e17447d34005800a26fa8e7c005239d43de00290f6924700144914df3800a37ca667c005199d25ae002896aa16b001485a5165800a45926a1c0051a85)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2c9c3228f0b0eea3dfc599886d1d2e3d3c58349bf8eea37ea1e4c79916560294050820524850c663ba80870baa173c4fe850718990a867868b3f054217044df85cf24a10a8659f88f9010a020c043925f24ca44cc150801d003e0f244ef83188793497c4ed83c9079a23e405280a31e9a2c4a4edc79916562cfc92f8087010a020c47c926522660a842658ed31e1a276c66c8f850d0e17fc7d3867f0c9a41b266cc86b1da62c9c58b877514ae29446b68d03112e1fec589879f0a062c7c92d86391efa2cda4edced3164e021404180870d8e1b2c63b9246854333e466c8b0b05422c3c18b89da854321ac7698b27010a020c0439263084229446818fa71b2e226c63b82a0a4cb1e645958e91099630fa741c2111d05498e1f1887c9a3f0dfc68f525f8eea215a92dc665229d49467698b27163e1b2c58b863910d621ec52b8a5b1bc227e479686129e1b1e6438c8b2a91f32c0c47c8b370f7a2c5c3318f0c91f3199447c521383ca09228eec3af10c542be32c81089f07077410b4f0f8cc6180271bc0e50c091e6671b87991e1e2cfa450ced3164e18c4320863b11422c6c58f80e5215d34062eb8d009d170294051806300c23a2c2424f43846e0dc2788c01b01d13b861d1866301ca32124dfced3137e2c9a73cc3ef1cf13abe40788c11d3f10dc4554e97a3f23f7c58783dd1626230473c4dad916e36b273acb1f0b8613740428083010e2c7c28586130942127c73a4d4b803e1362505c2f706c1278e52b8e6906c1264e05280a3072210c423d47998f32264c59b8b130ece018c3dc8b0307523a7c757479993262cdc58980a301421e6458d8a0b13c629047be885d162e0dec0728663026d278e3cc8b1b0106021404389e316763e9c2e88d3f13262cdc58988930eea028c74b8b331d320f743dc8b031232352c42b4e978f322c6c0418085010e3e9c2e88993166e1dd43d58b2f101a484c42b4a0b814602843188f108f33278c59d8993166e3b4c593868b0f32298c69f87ab1f0a3d0c597479993262cdc7698b270c82278c59d868b00ca01842f086c51626028c3cc83ef141624649284a0b93262cdc7698b2710d62c4c3ba80850106021c20d90571b2e226c3fd8b1f0d8e3e9c2eb867f079e3b843ba8f890fce2cca3ccced313c62cec5938e9716161e643fd8f8714151e664c98b370f561e645974e979da62c9c4c98b37161e410c320886b0d162c4c4498775014a028c04280830696318c6fc906908b61fec58f86cf1d2e0dec23d83dd10fe3b8652b8d6d1efa1eac58b8d8d165d3a5e21082ff1da62c9c3458993166e19044358abb012e29d442e8a41147e34fc4c78c711f0a3ce48b190470fea31f26a5c08501060c1c8ee49e396261d9c4f18ee093272c4c4698993162e2c4c6a5925a9327264c7c18b1a93272c4c7698b271576025c92f8b2f1d2e2cec4358f430d163e1452b8a5114b628247aa8d0313f2498c58b8ec5163e1b2c3198d971f0e3a3c387855719320b144c952639da62c9c05280a10c7e12d42f688490eee07bc3dd8b03075609aa92fcb1324be2cec464926510c5497e92f8b131da62c9c34588d324c649961d587af1605498e43580a50146120c242841b07ba49866d08898a4bf2c4c05380a50ff6234c41f4a0b94162c7a92ec68b1f09496e3dd8b02a0671b2c2e1868b0c2640cc7c2524f8ad2158c38a4cfb8d9e33ea3ccc7750f721e62752c66d1a15282e3b3806324b6497459b8a0b165e1ebc58183991d4a3a7e927821a9417497459b8a0b1d8a3a7c581525d8eea1ee43d587b716062cbc6248b16a4b70294050925b166e1ee43d58b03165e0e2c68b525b871e219c32a8b170f5a1eec5978a0b1605462618391889ff70c3c7fd42dd8c660b7292cc1db042d49565328de122d1494e2ef85dd13f9493e05280a104d6076c134524984d609a40ed821aa357127c284514f875e219a835c0bb10ad4066105877ca02f006c0a84ff99136065430a4f7d814a02840428083010e21743d887b70f7a0dec5978b2b160639541358b0b04220dfc8994f758d2a21fa258c693096217b27b9c0a30142018409b8135016e03a271dc0a7014a38ea7b8c1e307b53dae2ee88569eb30e447ee4f3d8b1246aa6aecddb1a063572650c5df19413c1e10583469e03201c82b4ed194ca225a764ca651eaa328c2f64e7d8eea19fc42b83091eb139de18488569ccf3fec7d34cd9818a3d644edc31513f923d62a6867c8937126c42b48ef9a06276a446c0850106021c7d347999b322c0a3bac77511de2cac7338b3700ca405c7648065010e3b44597875b0eba15443cc8b3b11de278c47a8e77111923d67688b2f11de2cac0328775202e399c59b87991676029c05280a10f6e2c5c2988797119620fa446c63111de3b44597875b20d633644468b2b1cce2cdc42888f522d639f247ace67166e23bc7688b2f0eb641ac66c863110ba28fc6ed80650eea405c58d80a701422c7c33785c311e922367688b2f111a1dd458d8e67166e03ac07c914f163d33667688b2f111a1e6459d8e67166e028c050837b19b204b407b8b0a9da323bc76844a389461422770c8cd1b593aee251850a93b3035c09647759dc2019447787751daa399c59b8b2b014e02844ec8b1f0a6a13f475d49d99dc2399c59b8799167618444ec4ee180ca23bc3ba86631da927667b58b3e8eeb) (ReplayFast.packedGroup 6 0x22f47434b2f8f322cac0318b1711f22c4c1d08ead0eea1dec05380a1010e472433685348e4b1e6459588f90eea1df410587251cf1276e1c4843d06e123e659b8b131142018c58b87991656316458f89db167e3a0c26884c5163623e474885c313fa0e7c42e820b1bea3a2a4edcb370f322cac3ba877b18b22c7c58988a10f322cac0318b1709a22c6c5978dad16763a046fa89da965f1e645958063162e13442558ed300c2019459786c491f32cdc58d8b1f162622847698b270146028442e8a3f073e035c6ed88f9025931663cc8b2b00c62c5c3ba8ee9098a3a4462c4ee980c62c5c3ba80a701423ba2794c2ff11ed3c4e21090a49e1703241a14ee98a6e14c430d84f51e9d3b3e3458fc09d03018c58b879916561dd43bd8e8109a22c6a762c063162e3a5e1d3900e9143018c58b879916563b4c59388a1166e3d8c58d8633163e0e9c7564e8b8f322cac3ba877f21b60d12740c79916563b4c59387751c771a2c6518fc098ef09243d2406380c62c4a583c31510ad018e0318611814e02944698840812f173c42b4063966e025c0318b070c22265e20289968c232cfc59b8ed3164e191474180850106021c59d886b1efa28fc6818e3b1f1a18447748f87112e2c7c3638fa70bae19f2308ced300c2019463b86c50bf2184271dcb371efe3ca2031c06316672cec05380a5119a2102597ced3164e1a1c63b8e8110ba2c6c520888d9a1a3f02031cb3700c6025e4608e3a80c73b4c5938b37167e21ac3228f7d148234fc8258a3f1a0621ac0318ed3164e2aec05380a5012e29d43de87b110762c0c59787fb1efe223482b889716662c2c21386cf0da21fcc3f88c7c9d071e6459587750ef539f628387a49cf3021404180870d8e3e9c9298e7c9ccf0c3c22383709b57349c43f4d1f8c32339c6cb4cf7860e03fc1c6837491e300740a847178cae14da150c68b19ee3e12031c717163e347c59b8ed3164e0a8458d86330b862c4c031868b014e028c0508dab167e230473c8b0f10de21ec52b8f551bc235b47e085ef13b63df425580c906f623c458b4dab9da62c9c68f8b3705422c6c38b8b1f0c661a2c05380a11f0a40cc3088a5709ba19bc7aa8f2b0a61347e5898ce300c533e67648f868e2f1c5c3ba8c59810a020c0438e6693b73b4c71c8b2691070e9c1a0406380c62c4c441837b05422c6c7698b270d1621dc4ed8f85167e22f474549db94b627e452b8f5511060dec0438085010644cc1508b1b1da62c9c34588771aa62c2c1be8b031ee619b432c89db0c622c5c58f8b3f1f821b2c288903291f303ac16e488386f6021c042808322660a8458d8ed3164e1a2c05380a301422cdc3208b131ee6220c52b8f551bc235b47be8b170cae2c7c2e18e8f1f82032425588f1825a3e44298488396263b4c59382a116361a2c6c08883161e0f7473d488d814a028472a406398b22cdc44682a100c618c467c488d85422c6c7698b270d1621dc7aa888c80c7316459b82a116363b4c593868b10ee018c446ca5716263e1459f88bd075a3a2a031c8f1161e316459b871705422c6c7698b270d161dd46f08d1f163e3a3c064888d10ae2c7c58d88771da62c9c05180a100c6018492985df1d9e23e409680eb05ba2cfc78984470832406c1b84d1f98b22cdc150865919f33b3c7b948f198b22cdc0438085010644cc38b82a116363b4c593868b0eea21bc1f182f91102295c7aa90371cd20cbc06488f11e2e33e2478ced3164e028c05086310c7e18cc0978137162e2c7c47880eb075e3b141b08b03044e2cba67cccd103de3b4c593868b0f322cac3ba91170bd931660438085010644cc1508b1b1da62c9c3208c59161e336643791f898b30a8458d8ed3164e19043458c591da62c9c38b82a116361a2c3cc8b2b010a020c043886b10da38e459f8b331f4e290469f888316260f7421b83d3051a494c6e6471785422c6c7698b270d16019403088770d8a1dd40428083010e215466c8b370c8233e48998d1f161e0c5418b830f13fa2c2c1bf885d148228fc6868d3f1bb621ec7c2884510da3e9c59f85ed1666153433e84ab09521bb438b8e749a3f021c042808319b22cdc67c913305422c6c7698b270c8221dc0318061076621bc20b91f9010e02140419133014a028c050806106f60dfc5858b13062611ec074836d025933e61508b1b1da62c9c320868b0f322cac05280a106120c1c5878b0b10de21ec52b8d6d10ba0dec1c08eeb1605316662c885c99b3336400d80bb01820c343cc8b2b0eea028c0508063025a0ebc10a877c99b333647698b2705422c6c3458309161e21bc43d8a511a060c1c6718df1074e219c45c8659167e42ac58f4cd9854221dc589806101d2029405180a100c60eb409688f906da0c3c20b847a91f3018407480a30142020c47c49db93b622f41d58e8a91f33dcc857812c854323e4150925b166d277e265860493b71e6459580a501423a0a4dfc6cf1b550f26072831987460d12150c2a1165e3d8415083190cc63d1218ccf67054323e43cc8b2b1e1a0a8418c84cb0ba6496c7ae8ed3164e2c5c59b8645010e02140418799165630fc89987750efe07bc30280c913be347c585431985423c343ba80870632141c40a879e863323e478683c913fa0c643ba860918ee276c4df8b3693b741ac7cf49bf91f23c3415089bf047e2c2c18c8b171da6)) (q (ReplayFast.packedGroup 6 0x4a3e11f8374a51b100c2008070a1fb174472f867d028e15140384d0f91a634da325c64b1a1d393643a8b9c998b19847c5402d847e10f40168e4d01f6214c6328cc51b310a4e1568292a11308143bf45f78f4243f43d242898512005a206c5f70816103484445f790aa0d1c2fb888ea517173c2e88be8a5130fcc1f88070a50f223c1ffc3ff250b0ff4038508990a242240384c87990e0d72941c3971ccd4a0621883709ccb22646b38e64a4ff054c03881a507fa0a041e9527d9022204c00a527b81b23c3a93cd27716a61ecc60952778f561ee45aa523598321ee45ad406180c248d28e7c061239d43de03090f69be701846f94ccf80c2333a85ac0612169350e0308d42802f018400b401580c2005200cc06100313f2e0308fca9f9b01847e64a7980c229e272ec0611cb938c60308e3094e30184538440980c2102282fc06120bd323e0308c8e998b01846624c6b80c231aa038c06100e149d615383eca413170c90489eaa4e717142e38caca4e3205c937c4fb0f4d49b60308083002a006400b80450f4d49ae40a8dfb0f3e13ec04249d7872e275a934c0610d4e1a8c038526790aa174c2ea834504060102798c63d1e6149961c6800581ca0012931c2b30435497e1cb911ca37b018400c91bc9f37018437886f31f35494e5c3822718110fe603083f8800b01848e98345000a4946159924783021052720c0e1073e3902921c68b1f1148de3ae875f1405467e0308019233d48a60308fe1239d316603083750f4a31643d052218b3247e62eb86851a0219f48fbc1751d21413e0d6904ea3cb214c3d28e4305ae09228e8c01d00361364037821aa393018435686b100e146b631c8e72a3571a8c3415165980a458e4358c02a2631fac3f282d3051d445e3d98b449403018400b80150032280286dc7e521b61fa2880c80f0fca1fa445590db8ec60b4414750d982fe0d0a464c061119238c2866c595093e153a2a4c01f0a920a42857c10506f1421e1029086a15720ac4584e9183463a42850c5050b6a48a284ec14707b142163d58b70a0db0b2c41d506b89f2189a834c7fd16e540be46b923e9fb7113c22691329fb3071439c4f91888210fc8994f7f85de121235ac061107220dc17785bb0d6a10244484103820602227bec1a9018d3afe34586cb14c218cc2e1886b14ca298c5348f551bc234fc4fc8ec11d1e184c7c2887f229212dc0b384eb0fee3afa3c8c58d0f213dce5318c629ecf108417f83649ec703d40444f0590d63c127b0c18716c13d7615482f29e9f170c5b486ed16d53d1611c82669e731fec781c86d1e063e22799c63320653cae2cd80849e2f0acc1e94f0d85fe3b2a775cb6105fe2d7a774c5710aa13b4e2e18ecb8e0e21ea762cba103f22d12756c1a908a13a6e342867d02ea0542749c06b0d893a4605f81509247018400a89229d1723f45fc4e8788261a1433e81751d0715dc3624e8181fa18a273dc23b06e139e60e38177009a04ca73ac17d083137d62268daa9b5b1bd441288a89b57209c4554d8780c2005c00c8015147133b62858c738a6614d42b984d898b306a46354b3f809a09aa59dc2d701052cde0838628810701840414b3386562cca249c8490925013e18d804e80af0c6c02b4aef86262bba35fc06102e201c235dc6bb00da1afa50dc86b14352cce0138c72965f0fac910404f849e013a595c03d23a12c9e4379162963f00a474d40579126015a58dc8712201088601d8220876b026c1da4b178ba64282589caa522612c3e4398fd8961721bc79c496b8b9e25aa581c63919d92aee428909c94eb21bc93149fd9032488a4ecc75f2109264e439906892e321cc7ed48f98ec648da46ec81f12e122861c891f68917122c8d64193853e064a3ccc2cf21b11dd62ca91aa878f07a41e3472583ba479238cc75b21991846299858f0a6d029e0308017002a006450c40a580c2005c00a80191479028e70f80a180c2005400c801715a5021e06c80c6810b01846c34083802e4592032cbe5185e0b745fa406180c22cdc3088b1280c71a2c67c406180c62c5c3cc8b2b00c21c6458d40618eea2c0c5898b331da62c9c3208063162e021c04280830e4a44cc05280a301421a2c4508a41147e34fc6bc8c7100c2019458582f7075209ac13481ef043a0cc4064902f203d0196043808501061c948998d81161e02940508391132609ac1ee81ef1b5501867698b270d16021c04280830e4a44cc4508a411a7e36045878a3f1bb6343403280610bc221dc362864100c62c5c05380a501420dec1bf8e7b04d22c2c1ee823f1ee621fc32b88451cea23742f648a19da62c9c34586410bc21e640318b17010e0214041872522662aec05380a514ea21741bd8f730cae2c7c2e18841107623043fd8b3f1f0e21ac3658a6521923d5418f85ee8eeb3b2c59d8ed3164e228458d868b0c821c94127879916561dd43be877b1d2612ac47c8a411a1a3c5c2f648f9810e02140418725225644ca450c0631e1a2c5a392c79916561c9410588f88e4b1c940318b170f322cac4fe84c51d051c967628b370e4a2284581838116160dec05180a101ee276247cc79916561dd43be48a18e4a0dec3cc8b2b014a0284775472591421e645958063162e3b4c5938775162623e47b18f3307422c6c59d8ead163e3a042e189d51a06376c3928613165e13743cf88630ff6) (ReplayFast.packedGroup 6 0x1d8c14487e6a84305040a5942100e1509e1bc942581ee0102754cbc117622ed49c58ea8a84719f4a0c8682a84345b4044541f97ea30847398bd29dd73e84775541d871a0dc2a0dc37306e201041208922a833069c0b85417972e19145cf5415975210845c85413852a0b6aa08cc17281f2f443dd8b58a81b3c6c26b85770cf9502e00a8150a8131a6c71f5407976e3e245dd53e5893a12642ee87eb271231541e78685035a4f92a02cb8906fe2dbaa01c2850fd54f6e0d693daa803215c9ffc317062a41ea994c9232652152c3f453fd8dda241463588a8920b1bb448253d586124f529fdc1a91245297643793d714ba36029fccba71b022dd29eec5dd27b94fde42b9063061a02229eec01d0a9a4f729fac6a100e14fce5f285c317e94fc6185830d20f54fbe3fd87a8a7db2d7c8348c62a7c302449f053eb87164eda99bd28d266d4dd61839374a7d322dc71853e7871a4eda9f2c59f00314ece18393b294bb29741dc53d787c62d8a26dc57709b63c6c26b85d10d4e1a1400e93d6a7c74a341a152d985b24b629f0c09308b54f7e188831301194f769ec8684a7b702440d28f8d0d094f660ba93d7834a05429eac3f9068d4f4e2ef8ff700294ee665093b90cf94f4600a85971daf177c76b53cf97aa4f363d88c229ddf0c34777530185f24c029e5c63d0c6e2f0a9e4c56f0932135278ecb831e3a2d329e3d28d068d4f163da8b44a78704bc1b38136a783061c5d54cf199e22a1a9dfcbbb1f522ee29dec09308a14eee3fe889ea7733e3424c808ca76f0c1c1a24ec59d8a2d82834d06916e14ed65c9837f16f14ece1c48ac68e3b1c6c38e883ca763125c28353af984e1ff461053ad87460d0a9d5c3f5111d4ea6531889aa74f18fc5f553a5808248e29d1cc3717794e861838e20a73f1bc433e939d8bba177c046539ba73621cc4388ba4a7372eac43a8c2882e302e40b8507da0fa2ea443a8c26a73317742ef808aa72f2f3c3218be0a72b01b40378414a383470460d53938c3a141a9c8c28703d94e3e224844b002d4e365ee8bdf0f5e2d2a9c3d35d270d4e2e810887317514e2616c82d10fcd4e1e9b78c2ea70b235c41e48f591ea2f9a9c1c44f089a005a9c0cb450f722e820b8c17102a14dfe61d8bd117e618e46064dc185f237029bec7a903ca215a9bdc133026a05dc07453798b862fac5f98b83241a2da29bbcbe10e8e2f7a8aacc2b22aa2d6a929d25316a14dd6946937387120d029b8cb9b0b862e629a9d35317b94dbe4358871184d4db61cf91d29faf3f5c612536b982a1ff46095369917e1cc29b3c3a506814d9660c8c210f5e2d6a9b1cc2f17ea1b2c6075355a6aa2fb29b0cc090d962fba7cbcf97182a1d1c609535f98222f9c3198bf6a6b74d6c5fb535d90d621b4614535b98223b3c5f3535997e61b2c606535785d60ad261acc35182d34f66088d3d18594d563658c06a6a71a2c603535187460d029a7c2f706b94d3643d8baf26971a2c5da53498a524d1e2b984d4a68b4a2c4a05343854e31f29a0c071267f15143f2509d87f2427299ec1a903460f6a99dc1a3017e042299cc06d00de105a7ecc8d71fb123d6320863718221b645fb441f8bba23d220ec41d083e316a99bc211073a0d2296ac01725a946e646b91b8a66b15cc2bb873aa6670b94998c43909054cbe647840708620e4c23e532d88162222480c30912014cae2e891e31f1a1a0a68ec6050bfe03243188d1d065d4ca6408881312454c9e7608be8a64b1304298856d09514c8e038928d25213d161018f44a64315dc9464e238b7a388a98fc30513414c7640f88b0a637215c185830d00894c664298344a62f4a2c3269244a62b08341a4531381ca182a988c0f90c5d4c3e3a987a0a61b13f43d3530b85aa0922984c6f70dea020a983c753014527fe189831113fd4c1607d8454a607069c18783db209e0ab41484a818dee1bd498182471502214c18892a90f512a061238379150218944ec53038626005412390aea6030f8c53a8a5d07754bfe1888088a5f74bec1ed52fd81fe0e4c1bb52fb859e0de2654c81d195141ae324906aa5f311342278018a5ef13dc63252f585ca0982937c82924dd4bce07d8376a553140c0224a8195020de485792a925e34ad497280409503113c54052ef872e358409752ed8a0a3f34221844524d94b5e96992d6a5d72cec3d24c478ea6311a974c75f0f52205c40c8016a5cf041c21d8378a59b141421d843925994b9628187a8a5c70e4494752e188620f5296fc23f07224b6a96eccdd020a4ad296dcc591eb14b66165883ca5af06b42cf82d925ab005400c8a32a5a7167c0d682d9002d4b4608285db0c5d4b3e21d8085060e0e2421c892306e94b3600b92bea597208c4108922a593205c40c8922a58f253448352c5902a230445752c38a9a44c2960c30707163f7295fc5030a0a005402252bd8032005400b8020a577091c85a862ea5730c1c1c58e7aa56f01c426985fea56b1d7c3ae8040a5671e8412380a2a563163c28352af85e63f42956c65f23921802955c20b06894aa6414882b12454a9e6b0866f02654a961598414a547358409a52a184261e02397c133025a05bc0e3872f11514a7e22388b0a53b0b9c41d529b90a21e5c3155299875207140984d8b9b161c4294bc5c31dc92a9e4018aa6a52b0e4c6ab5293888222aa948c0e10685))) (q (q (ReplayFast.packedGroup 6 0x302431d8beea643195c989932109864fc2990d3132b4a4c849b652f5846a4bd2130ca4d04c13a161bf8e84ab5b05dc0bc83429fff3ffc9f855ab872210c41bb55a9815e034aad3c8cd112156963319244a63f44ec98f88daab470c541ec55a18b2215e28b3c1ad22cd567e16883d4ab3b0be44d0559b8b862e02accc407112146a600c91a8ab2f204c8515595a51210cc240500d90e24032a38c3911e862bbca385593978a1b2c5e45591813e026c38a4f4386223d0aac5d2892aa90c9619285f0aabb562caae558f8d1e1fd47c2558d8ba217faac5c7f707ca40b2ac4c08d0aa1561e3b195072b0e005a961c01f0ec24b0aac3c8132851561646b8d2aab072e7c6c08b6cab03080414182b4aaff0ea40e28484aafb1d8457f557b91ae06f469555798a8a23e2abbc54502fe01c2a8aca450d1628da7bec3172a2a3df400a55758ff6415a84ec309213a01c2ab9c3f705da0a14ab8c20d05694cbe64782ef265d55be0a6956da37654baab5c5d7029e0c5ca8a8d4d07b61bbc1458014a0ff1d8c83f5569862e545287ed26921f9546e3b0854d2a35559e18483f92aa955962a285b9099a1a8c2bc5563802a467aab0d1cf111d557e3c78612aabb2c2c876555b8e2655664e285aaaaaf514c58c8641164955561ea83d3028e55421e2c87307892b0e3b08ac2aaa72a245be5551850a01c2aa7c69d0af13dd61f58f749f070aac7c1460d8d2a480443f45858b0a183424884ecaa9b235caa5c1c51c4555262de864f0e61551e8db87daa44b1a6c912554589ea0112aa1d2cf06e555065cb8643173154fea9e82b30eaa082c8e78545226154f61098c8f111d46d634f91b4aa77198c621c5d11885445e88b8ba2994f35e46538cd0aa732d941bf8b7e9c6b2d9c1bf8b809323264453283b9113209b471a553787c60be41dc55358daa227aa99cb4507022deaa98d28925c30c3c970552fa4d2397aa96d50317a546f62258449002a46f2a95c5511dad54a60a38418aa072f0c3458bc8a37b112422591bca73f540c9cf51bd814e46f43d9919eaa4f1bc4658552597a613945fa5523903620f2a90c4450886005aa8fc31507b60b6c0a6801696470c5c591551d9b6a084c6474ddf9bbe2262a7fc309029e53fc650551b89ea12a2a8cc0b70c05545e2ee867f0cfa051c2a08070aa2b053c65091bb07aa1a1493493f5030215c436254f7957e53dc10a5513873e4c8aa88c0152379543e00b8019002a4af431e8a2ea45f0c3c917550d902647ba814d38920514fd634e93f4aa17194c7ec4f179e2e0852a84c7750c5d2a3600c89231519541e2a588110fc9537e21994deaa034b44a805505a37649a2a81c547011953562a380189d2701bc74954d1a9aa1904a685501a9ea18baa7fc6850ae20fe4a7ecd6507b20b4414854fb9aba2c4aa7cc2b30831286650c8a350f66280aa7bc2b307ad53d63ab8759008153ce2ee8019029a1a12a78c6530c4d41d683a8bc0a8ab3584a2a54ef8e56120262ac80f18a953b602280410c5953ae1779289056953a615687eaa9cf4a241eb4cc387fa330aa72c31505020f6aa71c6eb0dde0062a70cb870d162e02a4ed49d1815537e1748480a9bb1bc4a618018a9b71d0461354d985e20e4423d54d797c6170c5f954d5978619145ed547fa8fe225a942c88f098e4a12a67d4cf179d51ce1f8827d28e5534e11d82daa9a3190c5e454cf97c230745f89397299b170c7394f058d163c12a65cb7d29930e045a34ab78bba016455b94c7a88e0062a62c2e52979530e45c8fb0a0130c5480454c182fa031aa5fc68307961faaa53c315294d52f611a82daa977170c58d54b98cfa19fc2b7814700e128ee020804306f60dfc1bb8a3aa96f05341ed54b58ebe2c1aa59c59b0b3e1ea2a58c243002d52be1fe888ea95b2d743da8bd4a957235c7f254a9850201c2a53c28d07b5529618483ef26d9528e5db94a18fde2eeaa4fc4d327a952763458be0a7234e4400b549b979a18f45f753698dba4da2a4ccba1168a1ebc5d150678126419aa4bc24706e1525605b9238a9271744a11932b1f1a52460488170a76f0c1c1c793b710ae078456353a7a21a2f149d38bd6a91f51245ef548da8a22fd2a24d449184147ee1cd8372917722ec8fd548ba04221faa44d021290f21fc9ebd3d71729521607d892293ff27fc42b54838cbe4912a40cc2717e2302c69d8be0a8ff2eec3fe8bb8a8fb166c284547b817e0102696c5d71a5951e65d48b9f0d162e629acd3591859465e8cb8be6a8ef038c300547580e2038c9564ab78a962adaa39c2e1056951c60208043002551be5cf86cb173551b6183838b068151ae1588416a8d30b0c34b5467975e2efc5da8d3b176151961de83b928c7064409d5461877a0eec15e8278a85721bca15545f973651446c0545d802a0514a1ed43d00e1516e3d88b8aa8b3203c457545799de29fa7f7c1731fdd51561d8812ca8a7426c592545197d61a2c5eb544f9f1a50c437888aea89b0bfc5c74ad381422764569544b81da2caa05bc0b7008151263458c08a88f1f9416987eaa88b2e846318b88a887005405380170f56285aa20cd031bf150fe82081330752071aa1ec82704fe1f9aa1dc14b01114bfe18992fea8733064a1bc7ab184150d645894310cf950ce1068340a86316647c6542f855a0d1aa16c1bd242150ae1f183bca853) (ReplayFast.packedGroup 6 0x5b409350d9975a1ed45a34d3ba78a2e5a657c7550ef61df49e48cae878323448834127977e2ee4b4783c12c1e4e9c093967f1a762e7c5cd8bab0d9658f467395dc9a77049cb07968f2cfe0f04b33838f060e2ebc5da8bb10d1640849d394ad10a21d5c3ac90d91a7621fcb498a3c9a771a2c8108a5728123d5463f8d3b1d1e4e540b984ab0192593403854ad8b861a2c9d38d551d9258f4a565667acfe4e9c5d7966717d62e1c2e182ff2d2159fe3aa877b0efa4f24109820b2261599eb3f868b2042214c3aa87570eb2599c43f8a3d074e5a4e1ee80d706855a3eb0783c12d265a3c0935693a74e2e7ca3c8b9b175652243658a571bc25772b47d3a7175e5a3c5da5691982258f460588f714c55a3e345948914a2340cb47873d0eaa58f461491972b3a2de2b47cbb10d16522452b8f55194634eab46c7550ef61df49e4820f040a44c2b45d3c90ef50f06b4583c0a1c713942e190371bc2273c19994cd0c2e1d243a580cd032e438ab45c8b921bd0f061e09689917237c21e0d60f024e37ac45188b9103a206c456886308a20ebc0d283c110a2177c2ee912501121df410482f310815a1e9e49685a88e1c943f5568391724772b07ce972c1d5a06319967ea1b3436433f567f8d162ec45be8bc10b863b246fc566794a2502468182ff2c7a2e4ab07ce2f2c1e590e8108b9f28f22e6c5d594890d962944681856b20e5583e7178ea7030d54269a59486a813295c5288d032c7a465c6148747139d3d7e7af9486a33f4ef44584fb390ae077c3be4ea7875e403a717c66d1f150f0633f86850ae21544b2d8ea6824f0f041d681268e632d143dd8b96824f467c1e08731182619ac1d781271c5d1cc68cf83c10e6219ac1d781271f651cc68cf83c12a12049c3d68bac824f23442de8e230e62049c29b8535092e5022a84c66b233d0f061e0919ea1b31a147498571248e4364362519facce22e445188ad2a4e20744318f8b06f62a34a84964307420eacb0484411f22583c00a80191402005c4b7919f159e285aa84cbbf2cce22e443183a72cce22e44569527114620747c58a8d10c61fec6f58f9720fa59fcaeb4a8d8bae195454681a503525424342567f8736295c77584512cfe273c0d285390b821a12b3fca5714b2273c4bc967b0b862fb464a8bf0acf72f7464a8be0ab7730bc5fa93632b75599eb3d96772ccd59f60c38b94acf759dcb3d8bb8acdb59b460c567bacee219c3369664acf31a2c5d75677875a3382b3ac7fb1f0d59ce32c914eace3078442b566f96ba440c5a1566d8f5a2f4a63fc2f5109a31fc1a1566b972a0ebc0c3566994c22f4ab33cb95075e0e9c0c35665975a1eb45db566385fe1c1ab30c5751081597e811812cacbb38bc7d9565b803a177cb128684acb3061c5d150e58cda43928a0d1410bd9595e60387af16a15956462932d191e221ab29c015142d59465288880ac9f0b5412646fd8eb21bf2b26c21326321e02b25c089011a022c75a5649874e0f02b23c0b7158d591615782b1068d579e00a95e6ac8722f4713564183b6010a6f2c4e51bc944d689a8b4ca8370c1c967941aac73175cb1c8628ac7f0e3c8318307276e215c91c8761016d58f65dd87fd1d5158ee3da8b56ac73189c3ba91f6ac6f2e2417f8ba0ac6b4dac60d563397a61ed45ad5631855e0acc2405617ac2e22bab17c44f014958b62dd928cac570df45ba51f78cfa47dc3424c9381da03346495629887e1104a884ed38d163b4a8abd15717e5589e1048780ac4b16642a853eb84224faab11c0d701113a9e00f87571d4d58869048bb0a77b02449de561f889a22c2b0ec091003a151c0a88684ac37230c713561997461ec45cb56178d3657e2b0ac8c3243d584e4128478ac23050434052218b3a48827b2c0bf1eca1a142b8867ea8bb0aac63c5429a8525174045515ba4d2456c15587e6ac1f0b642208a01014e006400b92bd002a48644378a45142e0bfc2e1873f134158360cf81a90269582e1ce93e2ac1310fc2208d86ac0f0bac23d560597522f945fa8b910b860bfc4d0530190de4c02b01c81d087e22bab00c44b011255a62ef9568ab931d54a835101901e4404ae48836abff066c0b7940aabfb15c434255fb901e57daa9bc86f2a6d49961839264abf3397c05581a502e157de3aa93890fce1c943c05227a44e323aafac3172a0957be43a95ee85a30b443f48673110d57ce45a95c6abe30694ae6559d90ea5672af7c2ff139957b61c18aceabd72f9431b8bf4abd32f5c5f5924317e9579e00b8019142d57967598c8f07fa32eaa82c6752a09578e00e8550abc3527461355df9f122edaaeecba317362e5c9b88e72abb7007400f84a71d4d3ad6a0580191d69576622688aaabaf501c9a9949d175e490c5da55d583861cdaae9c3a90905574683f808aab9f00548cf87b9142d57362e8867f02e21812ae5c015003228f2ae4d5c70de216fa880c06d00de4402ae3c80f11512ade3b0854d156d3dde428814f1eee2c8aac1c70d2b0557163f3885307b5570e37688a8a203440403855c188821bcc4574ac38bba2b0aadfc44b271e006400a8a44ab7b03e402051018a8a4402addc5c321fd56e616781e3049943fe43990bb21fd56de0a7808ca17721cc85d51ed8ba247b2adac6a9110d3c3e2e88f0eab6715141ff55b181c644a2ad7c669074603840e08c84a7e3)) (q (ReplayFast.packedGroup 6 0x2e84b268ba49b6336c4871831b2813061c46983ab2d59438e6d887470e7e0c6c8718ba1174a45cc65796431751438e6d887471096210cada831b175e061c80a9665195e5024613865d18153d7e4248843063618cc34594871ebe238452b802b1eaa378424986129b631bcc37888b90e8e36c440e965d1bcf0b2c41c4db19172005400c80171bce28c2689d3892cb9325e36986c7192e2bb46048bdf154a2fbc5d186330b860be45dc8db1184621cc85d89cf13a227d45318a571a265ad482f9449223630826d8c6f10de6029cb368bb8992f1b4c64b90e29b5710fc6d54c97a0be1b1c64b8b9b17524dc45cc8b9f0c6636c4810870b2bba27846a98fa1139936c637886f32cda280264bc31b20be234c36382f928be5adc38593a71b620be464b8c2f2bee2f4ab5bd45f075a417c36386f10de659b400a8923003246a495e80171b0e00fc31985c310de4dec772866d09ca5262a2fc3ad11a6517c0c396ad85e232f438081ad1221517e37886f32cda4d226d8cbf717d62fd4a46887328be23840c38a510b460bc46d8566d887e59729a4c01500324d22b2ec8b92c67207445550158cda013484f87010356068480a5499802a006400b8a2ea693005c52250e3a1c64d245d4917317524404a4c55f789ca21cc94b54fd8eaa4e229a4d0e306364d240c39101177d4d2687188b9269245cc7c588630cda0ebcb195349a1c638bcb3691012cb920f6158883ca2e723149a48860a20323148ee50e3972a2ebc5d885c30e0e2ed264bc86f05f2170c3838c971dc9379e86591008da7049c60f90e329fa1b4c39f8c170e8e309446b831b2a9632ba369d4fd21c629c409386d318552646175820f2d5d1b4e0938be3174e0be45f985c310de213c4ca89a112de29444e796b7182e438c60f8de70eaa57dc6168a65174e0f8c43782f915ea2cd4556831b10fa4fe47ba86d313221a4c876913f084a0a9414f892f22e5379e0938be3174e0be45f985c310de273c53289a114a2307c57a8b35155a30946f38c2d07c621bc43e8f751f521b4c3f987f121d9379e87194fd024e2f8c5d382f917e6170c43789a114a20f8c60f8de7038a235cb56873717a222a42c988332c52120c3da83a916b15adea7e90e3024e5adab5cc97913855ade60f88d70f5a552c5e84a538cd216f452955f7917e203c45788370fca57dc2de93c8ad5b16f43349368a1c7049c5f18ba7183e2fcc61896b729fa169e82f873f182e303457a8b35155a30ac34583e30e961d2439f884305f2170c43f8a5714a2296c7aa8de1131a27e476796b5236212ac46d88e311be1e0c49b89a3126207bcb56855f092612ec30b90e30b4e33cc20e8dc0ad6f049c5f18ba72d6653f2b5ac0cf0d1a17bab59cc0d17e6170c38396b1a0be30aaa7ec1271779438e31a90e2a0bb200c82e527f809a49fa52ec31b14b9055600d81549503113454054438e0a015a981c1ad260539062018e40a15f0c4c8574d93903e1d6c81f8d9311521bdca21519d91964cb48ce5443a712028288dd09b223526464398990a46318ec918543f8032510a7bec14f1ef949fe331943e9d53224c7544493807a124a6f2c6391bc9297617c8a5c82ab49fc0aa404f9126013a6f1c4eb1bc5506e1c4941aa9d70c24a7e4a8190562a029bec75f26f94c0e04793029c8301ac720515b8eaa456aa49c06f29d54e462fe9492a5df0c549c851f9a5de04c28f2c01f23c9445637691f88d6b235c35a4d439a8644527ffc8551ffd56c632f95b0a643173c99054cd8c6a5332ae8c8272ba158563749614aa371774a8d550190a25402a15c2f928554f469e88ca0a7bb4f7420f4dc190de370293dc5d524f53ae63af8eb8a6670e4499953178c124c5a89bc653226d421e3ac9086810f175404351ab8ba246aa3d1c3830f4542d612390b4ab332334acc56039182580ab13c7592c4d5636352958ca7430c6c9d1539387124e82955c59b2725482e18592aa8a93024c2a445598ab2482a47dc75311f54e2e449938aa5af229c96b4cc78932331a383c2f90d1621bc3838d80ad5f0ea459f56ad8e1a1c5436681b2ad571eac5db56a998461eac60d56a78d964032b52c0ad28c15a8e38394868e5f14c426e85950c2e03ac096872f038e05ec34056a191620dcc40e881b29095886b108bbcad0f1d543bd96870ef95a7e3aa953f0ef95a767cb89ccad37414c8e756998b2a14d2b4bc5c3176158e63aa8d3aab6b2314443869f2b69049e09388c52c7259ae34f8886a69323144448d3b110e1d5c64782b305621e0c9a48840ac73049c46296392b6b432cada5639918a221aadac6a9191e22241588dd29bd3595c6044dd39082290c2df4d3bab6a37ca1d0cb8916861eec5bf4127824e33546f48f791ba637a4093963907560e8432a9659030e34eab1cc8bd151b2a344304de99bd20e9c6e94de99ba6049cb358de910be58e26f4cde9024d2a3645488ad2a4e2074546566b824e195443088b92cd55a562eb86290eaa215c3be80c103be53b2b35d66b1ba55a4e919821104d6099c172824c9ba7374c093569184ea1572b47c21128d9239e2e588e6a467082c919568d8aee1deab3fc4212ccf1ff447b8a631eb53b8e45e8ee2ac9b1c2c6574127acee049ab1eca21030d32beb468caeac1f13a46b754ad84220e949e2d233272b09ac13382e70499441e335914e824f) (q (ReplayFast.packedGroup 6 0x4ca441d83c304ae4622aeec445020225724f8cdb11466022c04489f0aabf063c42c81270612557c2ef88569bbb170c6ee55d1861256fe06b80f5018d557e42c8127031e0c24a6e551d87ba3682a6ecf6b1b62022c04480a4a65b01a400b938f265953062a283f8a95b035c08c80c69d1b063cb448e8ca8bf1bccb0053e584261df28cac3f900e2051ca7551739dae28ca746c859024e063c1d38e8d22e60c244338e97232a436686c8bb8a74b21a45315195842252b40918318a2e72164093838f246645cc3ab885106124654108955f247146568ca923327ce1e0c06b857720c24ee28b9c38f061235547a88ab3247217740204e8d90b2049c0c78e8d06121d548b995c90da654343be820b04264e94ab383f900e24f9422c904f0112177c06d8f7ca74b151426485771dae28f28cac3a700c30c241fc80610686084c0708070a2e71d541c78ab31ed648cc6aa93a49d1b0c241fd951d11052cae3aa951d0ef9063e5d88bb9031e216409394dd0ff645cc5958e8d1822530c45c88a32a4e1bcc8d44e8d8ff61ff48ca8c0b2b921df4a8687e50fce46a4155814d1d1a4d042ef83171fb6413c0d594c096572164093818f29ba45cc5d78bbf16c6517c5888a8b0c661fec2e18bc10d96201c43587fd17761d54ae486d32a1a1f943f38e3b014a12ac4f081851d1a3b3c30980a913aa1e3c59582fb134148bea938d869f1f020c00c8923243248bc7c754dd831e216409394dd14ca2ed48b98bbf1f0e2f04a2fd4c31172549c95c945f014956d68dd82908a37146c38654dd975e170c0c78f551bc22d8c5da86332b6a2d1c3da8bad22e62efca3384ab0da62eec2b5874710da53745be55b5976a56d4a6686cb2d062f02adacea71759557e07b94f4aabb58ec5e7553d8de6112c45654dd85ee273a8a7c631229d4356a6188b92a4e43549a4945f8de622b2a25cee71565489e225932c80d3489c18b814f00d14cb60a694a726595026224938f08960064b29532d811e1bcc9149600a573112422580a4a4531534a795227904e0a2cae8876121c715343f650d5889256fa0c7c859024e063c537c8c5244e221a0c7cb63177e2ec45378bc1175e2edc42c81270766063c5da4db18a9620447b58cc10119063e5dc86330d1621ac0c78a8b16223afc6cb8c99032a36c44fb4e75862e413c8dd8e75018d063e2e1886b0c66378c5458ad116223afc6cb8f87058a063c4cd50bb912e1fec83f418f8d96170c319878b031d3dae3b08f6a94df216409394c31172549c53786c70de653746c38015014e4d2400b92bd142e54545308e2f293129be45c94c3115a112c8998a6f1b0d370e9c38be71822465c6178b9320e21a2c17b8eca93e3361c00a80a72692020c4918019002e46a495e886b06f2285c4cf89f11d7e370a7edc08f029a19fc3428571206a3a4c36283d902fe3df47468551003e0a42746c54d051a0222537c8b9298622b46f5938f08963e5c00a934900324af45378a17146254542e187ef10da3b2a2d3c0ef289507de4378873185d049e2d3812717c62fcc60f8ba716ea303461885c31fb630b49ac887303ee1cf439f8747182e3094b4f8c2b0d1638ec76489e12abe225a0fbc1271fb630b45f98ba71862169c5ba8e8d26b2303485d905f10e62f8c2e18c1f185640543458b8f071248cc43489e114c60b7444d96a701d6106c61283770eaa35540fb50bb97c630c460f8c172d622fcc2e188731bc6303457a8b35155a3afc44b889b217627843c58612a177343469f90c72ab9405643982ff21a93f6e74681271e9d38ee6868e3a9e9f23047a795271f3658a4b194f4f918222b4a9396289d1b049c5de4e138efa48a4a9e4de584224f12689c8b5265a323c75946d38eaa1dea125c7e70e4a1df2093c5a70496338c0938b6128121bc4379966d2265092e5dc8b950da6169c39f873d024e344c8338fc316c659545d78bb7176237948c492331aaa092a6f2c73f176e1cf45da9681177d344e3a381270de21bccb44873d16e6344c89946d397722e542d386d3175d36c66f082dc90d3343469f89cd1d1a31fa369c1270da621a48338fc316c636c44ae9189071e403c4339665246604449f5824a9b631b1c74b90751b622fd46078c2f17a6170c4398de49b6321bc5d88e1305fe2df2369c6d310d359545b146d3824e1bcc378968916da3d3c8998b772cba21bc3458fdb1dd65a8a333d2b92c7d169e369866717c6307c5d385a70dbe1b6ca8888691b621d1c6128ee391ae0ba440988389b632fcc60f86dd185a1b7c36d95110d8e170c85d89e1299a2f4446b82e9118f16f442045a78cce2e9c60f8bf317c630c446385a710d132be4138c97918223261748838918f199c5d38be32d6621a63338bbc85a30b4465446678da6232446388d517720c6c39f87470cce2edc6578bba8ccf1b6c36f873d063636c433388d110d216f464b88410efa005c157825d042936c639f8bb6918f232446388d51771231e46488c711aa2e52463c8c91b62231cb354e138b8627444e994cd175936c636988c90dbe1b6c36388d5175e2ec42e182f9177e21bc4e889d3299a02945d68c9791a216f470948c98da6325c6d88ee311922ee2771cdb117de2f7c604863317462124363831b289230845dc8ee32cb223846c0901514ae2f347aa8de11d9e143c3094db186361cfc3a390e31b62) (ReplayFast.packedGroup 6 0x1294808c06d2021443651993ff20f7203483f4fdb8d962ec2519d3ff147228cc40b963f0f3e1a1428095b6946729bc38c93ff146e10d40d48445029a28cc9c3841b1cee2a349ed86850cfe0bd418b86870112127c3cf91e51a5a1fec5d7877b1b862ec47ed863126f644326e1cb791852306c3a08dc29fb722645d88bb714ca298c2e189cf0eda536a519ca6f2a0e4ffc51b843514653df6362829103022c8a79cc5990b2a3ae2793c28107b12b4eafe8f26951b39dc7ed4a398bba177cb344a33829a2a3404485df146528deb21808518d61e82519d3ff1cee19fc34290350ae21534362966902fe0c5ca718f7c8e334ffc53795690e32175cb2c8e03296a2b4cb40471994de55a49ff802120f6024404988172c76028c3cf85010b1e023418a823920361c64469883f08da218a38cd51d1fa100863ae875f0ea61c645198a37148a010c01080451472285c34586cb1e721e9a83dd6772d052b4e4698a6f2ad24ffc56996690bba59b4749907b00320ba4b44c81910715a0e53793ff2d02007c18a8e4f296e005c406814d23760f541ed81e30f4a141cb41806d03021292b41ce9708315a06537956927fe2b4cb3485dd2cda59ac24f94f30d0a20640a387a10d8a0b242ba883aacdb19f433f814d2c86127c022566b94de3a4c9ff87a50f3e010c40c8b3b0bba0a440a68e77206a0f5a62fc50118bd59a602180450f49599600c801722e159663ae875f22e1595e04980910bba535433e52eb96de0bdc5c44ad3aad248a48328019002e01149758ad2acab13dc8f254b78f42090c0f194b724d9594e1cc903aac9b2f745f68c1b26aa1692b21c7a516761e7ab1fc5990b2a1e7ab1dc7a10b3a1e92b19c685029e0f34acd8856ac531fec93055298b2a14b29bdc04d075e4deaa8fc3152a3e0f4c1ed82b12a5158063a387d2abef15042bc55bfa9c62c8c18a808aab3f1d5c3ac808aab371d5c3ac808c9b670c5c6d9556b90d6226c6cd902ca4c321ac930551d85e60aa415883d28e3720fc38d8860aa371d54a8653ff82da045a9c6cca1050e09f4a8b808aa6cb0b84aca53298eaa500a93ed59b1705377e4358ddea4532a340a69569294e0222546c08f012248a20c7c213068d045e0c781170dda22e45465031886e22b208bc18f022e31f6469903095532aa45788b3118f947065508ae9165231f28b8c045008218ba83dc091011e053404494f3052215c4a734de981fe0e6c93e911c8ccf0b9c32ac23b04d1045e0c78dd5031e045cb39967c8257214c1bc4117ab7e063c32a8867074e56fc0c78a6f265204ac9c3907b26ca37a48e081170d8e51fc5318d3f29824e3208bc65510ce29bc2eb8e870c52189c08b84f909ea45c42dc85510ccd41ee53786550bae4ffc37586ef2a362c1c83d875720052c1e3ac8b06aa37175c18b814f01f2005406380d529c640d4a7c8ed71f1a1e0aa71d59f07b14ffe314862701f213d4a7a8b0720f504ae0c795bf0caa4ca453785d727fe0ae4a8d86c70dd61bbc095907b23824d945da96792a3904ae3b0854d29c6204c095551d90d655ac00a841b0516226ca8e8b22aa37175c74386292a3656f2ae8c841106e0b3417955bfa6524362abcc7bb17a555ce3f78b72aacf041c491555f90fe40b4af087ef26a553761738268a9832eec9218bb685730c5415c53ff8caa1b4c6e684c527fd52b614883d69dd31a14774867ea943079c1bc449d8a6612746394e7b861e110c73d5409841e1e0a9d2d059191d4d9e2eb86270eea19f2704c0ff1c114ca6b39818ea4fb02141ba52558082010c1ba518989921dea3e4c7c910fd40ce2c28d6e991b21ac34586cb113632347474f778a964e74341418facee063a746c7fb247d298692a900c8ccf19f434281470d89063e5d88e8d1eee4e347bb8e8d10b2049c0c794c31172549ca9e80a72bce1ebcab1418f9eee3a340c796550cce2ee4b2b83a714c13dde0c790331eee2eba86ac48b0eed40ce45c8ebc9eef2ee40c796550cce0e947468bb514c34e1c2e18f970c6629845df868b10d2298c7bb8bc094c318cc5304f77a0661e2c7c34a6194c252845df4a61a70e170c7cb8c0718363064b1a868b274a3e1a517c30311c5199e7468859024e063c184965513e2199c03490d5117237ac4078f6b2a4e22ac36386f3281200546c380a72a2a29847178a2e93e30c243b1828d2a1a1f9c4088017029a0f64abc83f88ccf063c42c81270612557ca6e89f120ce2164093818f06123a34aaf88510cce58fca6e8f7724fa27c40a78459002a46ec2c8909d85e620ea7bbc14f10a257424f8c14f10a23ddca6086848ccf557c428818f10b2049c184957329ba053c333906705161a142a2909c8ccf2164093818f06123a34b2a955f0cce53740a783a510ce18c43b0885113e249f422c801527a2559cab483d50d0e38fc2d786c720f220ec5d79189295a4e528c4c8510e7a0cfc12f80c70a6203ac2e1916913c24624434886b1846306c5308bd4a3133084b348c1899af225c4358bbe93e32164093818f0612557ca6e814f10a256fa333c76110a2595442c8127061227c466b84430ccd335eaee927d074a1d8418480150a96335c9b39319016e1fa41e1895c99af577400a814f10a2152c342859124fa0e943b0830923120d0c05b883b04ae335a8c4d5dd002a053c2a586850b2249f4184833f018e))))) (q (q (q (ReplayFast.packedGroup 6 0x1ea42818ee91eae025aa11cfaf06d620547fe86ed0ba219f478d95f89f5f0dac40a86ed0ba21c6c641926d0a0a19343134ecd82963ba23eac8430fa90dae1b5881f0eb63ebca11931d27ba541c76656cd888202821b5cfaf0ba2508cb66875310ae205445488b12da61e84460836b2da95b36a118faf0ba25b3434d867d1e3657e445f88acad9b2054b6686a50d461a1ca60937f28463ebc2e888a911622304b6996d12d865b5cb6a844d1e7249b2b6ac8b12bb65b543ae8a36adaf007493296d4ad875044b6190b31a315b5645884512bb60b5428387a6ada31744a1196d31f5e5b3cb6856d3812257f2b67c8b12d9e113411f926d0b2a1e9ab68d42311623ebc2e891f70d0a4f640d280c52d9e0e5c94756cf88a2576cadb56cbad962172b66d4231f5e174433e8f1b2bf21b02b65d5392d5b1edca0255f585d611ec12c82b4a84757d440a86dd0de61bc493696ad28455afeb59885d16a60e045c454238de61bc440a926d2d8e5304adb89d91f5e508c28387a705925afc26b85731075508e6b085d1003a1d7473e8e430f42508c3418497048e054499d8e37076205bc09656c9ad862902b63c8c124355b0e69f9407177d597e3dc8b44a1bb22d486e55b7905608f43d095b70f4d57d63a990f30996597a62fc75d18be0062ab7c4492bea022a7d7c5d11f5e587478d956f0de21bcc6d093b1102a590c9368e431daa022c0a791aaac3b1d4c2658b072d86215aab7c71b281a3c6cb0e4faf8ba23ebc38d956f102a22c4225926d067a5b1c33e8ca120c15b1e93685d124d252d4046814f0d0a16342ca87a704925b16176883a867b1d7419e556f8e360d2c94f8447061e20a4ab78f8ead870c5cb345061ac7e1d7c9cf4f4d83723d327d7d4c10de21bcc36e906121e620547d7926d11825ab4b5fc0ab01b2022c3ae89fd2d7d5b066128c170fde30aab5fcbbd2d7b2edcb5dc7b9168d5ade5db96b38f6e5ac63dc8b48ad5b49a4351969f85c65a0e2df883aad0308f4987567b8f722d42b36c4f70a5959ae8fb85511dd201b4748565f8de21bcc9bd561d8eba0cf4a794faf9f5e49b21fbc30927aa0fdc15583d8abfb22c40d28ee90d0a127c72155db9052467aadbc75d0a0d562640a88a29e733a6ca6a8f392b1156d61879504ab5b1bc43798018aa57174437888250a9611e434287612b6d548600a8019007d530e0e3817702f61802a60c8b91ded52de3aa8da4a7a317449e854ad81b2180aa2fc6651bad4f46a118600a4473c6c3f448a788a2229c0d286852bb63ba2411c82324454dee2839642a3cb1df43bd821500de13521ccc23f073231647ee4e7dac7e127cb214a9390461fb245dc6850cfa05d4b0e48b3a7fe00848f280910de6112c0a6953d15264c7445d88b326be007c3af8315196e0f541ed85d7094a078c74b8e7ca6bf053422586f3011e0244a2f8f7d0bba0c2433f84a51d2652b28f2c02127fe22e4a619527213b205493649d9803e005c283882b13b141863af8315002e4e3c41594b69d4b20ac04584f71c8529bead681c68e371124855433d905214043cf4021a7fe008438d875d0ebe1d6c19e814d035a39d219ec33d1aa605b419e8a6f27fe1c6c3af875d10a6008475286eb1bd13a96380906720c2166c2c8859f27a21e9c749823f21390cf6b3b816d14de4ffc38d875b0ebe1d744298851004247940a78eab0126206483394e324fa0cf43d380851d490cf6312861d018e0cf4433527da02240d4a9551e58ebe1d7451e510d991e40d2755c4591ef93a961678db28e3759dc38d4e75811e022418b8f7c9b43393c00b4aff90d6368444b471b80421b1c9ff8a6f11061c6c00f83151c9e005c36f86ef029a06b40d5904f07b6529ca5b845507ba07740f187fb0f4a13742838aff0b823a5c73a8be717ee30449af8c2f1b8638ec4f086129ceb4e1c66b8a631a7e2efc8ac955e95ff39dc81a90111d551c6e9ff8021110629bc51c8e770e3620347c087192682051c7528e7515fe59a2824cb8324fa184a752ca371d4a49b238dd3ff147239dc53780210e36023c36f814d1cea59a4824849f00b23a4c81a829123d141269ff80210e3605340d686ef260629bc51c8e771cea1b7c44186c70f3e59ac3fd86830a7239c43bd8dc319ae298c69f8a1d177e59eca608bb48e37220c51b871b2cd200545198db28e37220c00e80192092206454688d10e35412638092a92c8539d60d581ad1ce93df6ada83da9d4b208c14587ed1b6615340224ad3802a59a2546c2cd05921e82519c2cf05a61e82441c59b0b3e1e7a010c16d00411c6614287e68677078c3d04021a7fe29bc19d88510ebe1d6c010814f19420f0c3428e93012614f47be402190a2596401043c3829e2b4c650433ba7fe1c64519801b003e0c54727833b0122205c701963b01461e7c11c824503b6078c9588d6108b2042482488d3107e119c231845d2cbe0f6219dd10d27fe28cc7278315003e29bc38c841b146e10d40a68a8d0bae47949bd85071d4a220c1e183f907ee16e4179833b29b71e7441d433b83da0cec8074883862a0f640ee8882a6f70c543cf87a50ff6076c0f183d907ba1df45e093871132298c69f955f177d479651987192a4229bc18a93ff146e10d454685d7029a44349c3841b094a0f640ee81e30f421fec3be8dc3176a22645318d3f177e53045d744a5a06a) (ReplayFast.packedGroup 6 0x14ca05cc0970172567c6d240b9903a048493482e301721f5e46088388173174404b81210ce6530437686a721ba475c3eb8bbd017249e453e942f872e01343334e33a4fe0ec40984a7d986e2edc53e87ab0c1502e605c96f28faf048493482e30ce619d4343881d0dda437404b94c10ba211243eb827d2a0a52bc72483d710a60bd4a1784a907ba20ec29285270c0604d4064837b2dea29f46128b7518565b0471956f5982a2dbc60c886d0f9129f63d58c1d18421fbc53e4e3390da38ca53ecc1d18424fc453e56f394ba37ec121808aa9a70b9ca6956f1809a4902565c6f30de21d8c00b882715955bbea959227002952b633194acaddb4e4478756eb841e098ab6dc595093e3ba2b4fc2eb2d5d40161d49004ad07112c0a691ba8faf111cada460b8c162e8a3eac7d50fad585e2e895a4abf354ec04b4cc9891633242ac556f87f23ebaa72c3092a0952be33a926929ca55baa17c0b914b950a624f9078a10715942af870ca0a3309c5d4959d16ed3bbe6138741183131563868c0e94bb13dc2544121a3da025a05cc75d0ebe022a04bc0970172203c8418c54812f02e44078eef012e1d54ae491250fce1df441d82c70e49025ea6080970172420c40785d102420244b6f86a30b7e20dc4608bbc8243530404b80b9210657cc615880f1dde2e9c828868724d21a8ca14854b02421fa45ba826d1e9e2a7c20d8a5ca8535a7ca8850518172420cb418eef812e420c05c94c121fa01a4a9594af244e544204bd0830172025c4078c55917e22a245dc71921f9025e84180b9101e585cb6d88bb012e1d54ae486d327ca41443be87e718aa54bca1487249177174404896df24d21a8c8b685bf10760aa415882af18f23bbc0444097adb6585c05c880f21065a0c9348097024345b42e880930a9622ec04687e90242037c392942e812f585c04b95f9287d5b7e20f867d0cfe1514a1056db8172203cb0b96db0eaa5724892877d0fce20ec39282e7157d57e605c880f210657e445856838ba2107ca0695ccabf317449ee82cb281a57e43519682adbb1edc6095617812e530405c9083101e43f4a95806f0b7e20ec17691bd116154ae412854b198254aa6dcc4a31b721deaa6ac8e7139952be35294aea107420ca6094d52bf63e6aa6ad083012e1bcc37896dea8cb09b4a325463a8c60ef2841d4c101721bc436e880f012e420c7cd94d5183d3ece78d84d70fd215cc7d954d597a21ed43d68b59182e0b9c3aa912510754da6b6887b10f661d546aa8b48a107025caef4c8399061fa27d9c2c71075348e1c6837286d7197c84140b99f6617441b580b90d3619f469188bf26d216d47c69617103a57fc32f87349f670dac05c8d23029a174434d867d117e4da42dd85b50aa23ecca6a53698d36197c9b440b9a98202e47a796dcadcb53047a756dd817253045de4f218eae3c82b2dc2ed041a09aa761c5a31d8502e605c80970d4649a4aef88c105de374aaefcbb9286b1ec45d6539f918222b29b3c14f0786596c342858d10760aa41588b229c5730747c48c1288cf30dc42e8a411a7e119c5dc95df179e1eb460a4467ada2308205cc36b012e02e4326936681735b942e8836b0cfe19f405c939f1182389c99d943527223e34a278e2b08c60bc423395f19ac204b2a1ac5d106d619fc71b80ababe2230486e85d10cfe22bc40d95ff2b9a02ac2ff8141024a136a9cfc0b90ba20dac33e96dd27223c6c7c6939f286a4ef47a9877927cd4e7ea6080b92dba17441b5867d1e363e342c6856f286243749bf867f027250d420d93bd00ba4e7c0a2883b00e20bb4859885d14822efc5b1898f1b822e52b74c7b116c95b7604b96dd2daf5b5ca11c7ab177102e62e8836b0cfa508c05c94b9918240c2a11c5d11e364ee46dd94b8817317441b596e50cfe0534650809728461decacd80b8a84717441b5867d2dca19fc0a681471942025ca1196e9079a029429e939f00e23ed417682012dd55b463d596d0add7174405585ff10ae079c0918264a847206ca1156e986d622c2b73c071111e0acc3be56e58ba20dac33e80931f1a023cae696e3903a11244584fb3889222b21b5c6dd0de23ecc35185bf24d25304379836b2dc654421b5c0970dba1bc47d986a30b7e49a41b596e3903a0b8c41d56e181ca0d227d9c6f30de253047d995112bf62ef27d9c0970de61bc47d996dfabf602e27d9c0970ba25b6cb6e932b0996134c37986f101721b7437885bf103a20ec1718071028a567c7d9808aadbb02ac06c877b0eae1d6451e56db812e5a52b6cc7ab18295a56b4a96d798265b463d88bcaad2b1eac3db8bccab87570c5e855fb903a325aae1cc1f0f5a305aa35d6ab1771508e40e943e9f5f0c5400b8287271e0f4a6c9c7ab1831182e5b883e31841136e23f946b09050dae37986f10173029c3d89498812f0dac3768097263a02e49ee860b09b657ec2fc96948c170dac04b8d930eb61744a8388bf0dda4c7405c93dd103e503430592690d4616fc3f38c83855220ea305d5f92639136e98e875b0ba231a433f81a5146d02e640f875b0dda1c6c23c8c8324d9025e1b586ed0ba2025c3a988151ffa380cb698a36812f0dac37685d1102a5b4c1b586ed1f5e20547fe942309b61a8cae188c10ba24b4404b875d2cb23ba405c860aa5a31bb404985052bb64b4479c40979ffa021435386ed0ba2)) (q (ReplayFast.packedGroup 6 0x278c5ba8ba7001e30aa4f1d3f110b91d967758a41147e34fc638835f17222d7c6c08b7a8173025c0558005083e023c05c45a1811e024c98e875b146d0486177883881570014055812124d219ccacb40ab812e02ac26184d129821bcc37880051f36005400b90fb2bcd054616387e68243025c05584c30de6001405cd27b2b0e022a055c6f30de25304002880f015604849348acb22b619ccabe95970fd23e6c04195210e4a0aa413295ce81571bcc3788097000a4374034932d2dde56b453e4005812e174400280ab0172580c46089e3098613340a8928d0b4219f434286a724d20bbc7148c892bfe4f6424040b98156001404b85d101721a9c93486a313c6134426185fd18aa3b341838f532c8a3ad440a943110361d948fb938329413ad604b85d12c3e22c441d93db0b663ad2766c005015602e435392690d46025c4f184c30bfa3154a6084d10ba23b3440a9431103a206c34295ff121b3b844864ecd800a02ac05c86a724d21a8c04b89e3098617f462a919f000a02ac05c86a724d21a8c04b89e3098617f462a85d11d9a4f6c4584ecd8ba2130cb3585fd0d4649a435381c71d6a4104171852b1075315604b830927aa0fdcb418207029e071c01f80412081278e04b953b01551f5e157883a8173174405595a5012d02ae00280970ba202ac05c9603118205442d0867d0d0a1a9c93482ef1c52502c9ed88ac8b432304a188f8d0a4716cc41b41519182580c04b84cd09a2174494496e5086e4b14457944f103619f43429269029a0bbcaf3897b24ed02e604b80ab09a20014a6085d101724e440a888152862207440d868523ee57fc8c6804d2081054605581510bf21a9c05c9391012e133426184d1000a53042e888b127b6071c3eb844d27863ad4291852b009a4f7c2d0918d0cf649bc79c836f010d1f5e2e893bd2cd61f5a0a8c09701565bb405cc0ab000a174405c9431103a206c342814d014902e604b80ab099a5304002929f01721a9c93485fd18aa1f5c94f90dd012e17440a88449124641ac9b3810882a34a7cab48ffd021102e6002809701561344a6085d10cfa32847c6859520c216cc3318535009a2432055c0050ba202e44f1815111823b3440d80ab0d4e1a8c90f8eb481571744055867e9d9b230404b85d12b82573435392690d460bbc7148eb499133b3475a4adf847e49ba0a8c1210d4649a435389e3000a025c2e881511b761deca5687572c95054604b866302421a8c35389e301720014a6085d102a2391c56f8eb5089e22c44568815105e5bc48c64adf8b6614dc296804d1911054604b866313c602e400294c10ba2054440a881b231a013429b882f114e22b20a8c0970cc6048435186a713c602e400294c10ba2054404896d3231a09040268adf1c67069464bd6db0d092b7e09092692982437434389e3231a0bb477580b90ba23ff4285801f0c060934064826904ca2ef41bd81ef177e501c52b90371ada0cc456f885c82a3025c33185d11d6a0544a568e9a93c7001464b94b913c5325ea6080970ba247b48b087831b4a49a4351820f04121d5c9b38a18991313ec8c649e3800a025c2e8866313c605342258c550d0a22b4b6d882f0a59278e04b94c10172278a62ac44b1161278e33180a50b6614dc296804d09f6243693c8bbc82a316cca9440b9a982001404b85d10126023c40e960302421a9c05c961f02a200747b28ee902e21f5e0e386631c65054605c81210d46023c04980050ba23a6c2a884a70ef6530404b881d01260484351808f000a174405c8e9b0aa21a9c0a896db1c864634120c663121902e6b718005812e1bc437980b9002a20741208e7113c649a400282e30fad278e266932b1dae4f440a2807105c64252002c0b91912037c18694c121ba025c12084d1099a1bc43798015103a1bb436385d10cc65694a61868724d219d47d78efb1dc20b8c0638005107603ac1bd85a30a422bcc77394c5043a315461a9099184a2e9c6158b8f1f120bfc4f14c898de21bcc05c8015103a325c6444efba4d20b8c04b84d1103a512c123961699133bec35391d721ba02e400d86f10de6005400e9269048217f42fc8687012e134440e86ed29821744a8f8765191249fa9f8cc350f564fc2a8fd6c9177a42cca8f909918695b26171823d2c2f1e9c290883aabf308f40268264aa3f5b2442e527f89a24104098927f0a460ec48a3918c9df702e493d809684f742cc42e42418172025c2e894ac81731bcc378809729823bec26884c301723e6c04180172bce01143d594c5014d02e604b8efb099a130c05c86f30de21bb440e808b061655bc9c8951f0d4e49a4171820704f64f1c120883b23ae39242959040aa3f585c04b54e584261e0aa62c8150f4d3beeafc80b898ab315442e8c0d18561c3477d940698ab29045248d3f13f2501c62a4faf8892539205cc6f30de2025ca6080b909a23ebc7cd95e70f5642740534faf812e02e426184d129821bb440e808b1f5e1a9c93485fd05c609ec120951f2d8e10fca62918da4f2305c8c68b58aa3f475ca8f4241889a090416d4faf903a325c05c932b012e130c0458e710cc63ebc9e8551f8cc63924a57c131208201341d84faf812e198c40e86f30de21bb486e94c108923ebc0a382870832475ca8f82e3048208d441d83b10a56495a05cc6f30de2025c05c95ad002e29f602295210cc6) (ReplayFast.packedGroup 6 0x292468689f91d9e3a3c38685a31046376c48e8def1462533432e4823901e20da32ec6330b8629045248d0d11ee27e4767830121064342168c0690de21bcc9f480a4810f01a437886f3213901a6043806905a259722d3c0391f2915f63ad882285a300149ff875b0de61bc451b40b98d16170c51f8a491ada376c4fc8fd50b4a461c80e870d0e1e15f466140978b86290451f89cd1bb61d2c2d285a7230d01a60438caf000a1bb4618808700d20adc36382d1024e02e432e8bb517622e545df8bb90b86025c3d58db316c63d7c3834097972a2efc4378bb50d162b445d88a3f149235b453e8ddb13f23f5427580968cbb001436386ed010e01a40938de717be1ec43d9865d1785379e5d78bb10b862ed45ca8b7d177e2ee417f920d10de2d8c6d98a4114fa1e244e64db38f5621743d9936906f62cfa05cc0b9010d32a62558ac2889306247ca42d1800a1bb46188bbd010e3e0426e875b13fa209c37686c702ee29f442e94c90f42091c5be4177800a2eba05cc827116a0b42043d5fb010d025e8c38cc30e1d021e40e80872cba22e46f340878dda2ec405c86ed000a025c093808718621b1c2248177175e32a44f5837b17721eac3d98b3f976e2d1c1738211167d341e83e8868995341f45208a3f149235b453e8ddb13f22ee48c38bbb09d600f42e182b70e8e27345da8ca90d161c3c7ea8cc383120ed2654c2f501d658142268d228cbb50bc5a54177800a112405c86ed012e049c0438c31175e170c0bb8467948228fc69f8bb908ce302c5d28b730cba309a233d07d0e8e4144233868b290d112605c86ed000a025c0938c31103a22d468995d9186e21745dd80050172025c45a8d13175e170c51f844919071d1c4f1cb952b3a2d8a452c7ab1741119e5b6959d173d112651f8a4116e22e8c17c959d10ea5a7439e8d3a812f2ef43768097176105be3d58bec812f001404b8449010e1bb405c86f302de0c2445284671596320c4f5837b24f20b9c4f18109009a4154b2d826b059e08d48ca83d300da0cfc8ec4c839596290469f94392d5631b6a248e2a95972f7c3d58bdc88cf229437986f12b3e3f849f2956f232905be00280870dda30c45d7816f02ef09ec4f5942f186d05be00286c70dda30c45d785c3010e143415b8a41147e29246868ddb13f216948c3901d2aae2ed40b7868b1d9e1c3438790830afa16ac0c48c6c82df025c5df4087800a1bb405c808708cd030660487b11791021e5de80b90dda320c0b78177061211241d980051a260c6c37680b918621bcc37886c72d2a021c4f5837b246603046d983d307b6567c04583f90cea449426495f68183112416782c71cce341c06040878b86290451f8a491ada343469f8ddb13f23544a678087283e555c3458ecf10da3f54542887b210649d20b7c005017205ba0bbc6ed017200140bb8467abbe049a0bbcbbd0dda02e464180050dda02e40b78c3102ee09ec4f589e3186d05de378846702ee001404b86c70dda02e40b78c31148228fc6ed8acb010d05de0bb959e99072fbc62ac7b117892b2e37686c70b8638eca0f44678172570c002809701721b1c376816f08ce49e44f1c23b2505119e6188467186e54b4a46944913c63b1ca6640978892025c759416f97c63fcc5ef40b9800a1bb4618881d0de61bc4363816f0ea627f4b2184dd159602e45d78a7d04f62ef2565c6f10dda1bcc0b787532c8628669d8877a82df001437686c702de344c5db8c31175e2ef440e8a192d7529f651f8ddb0b4a2ec250cc88b09ba2ec42d289e113b334fcaeb8bbe914b2074224814f1b6635941638feb07f11d963b296b3281d1d9660b83b1a25e2d4a10ccd412bd105be37886ed000a05bc7278ea5003a05dc10c83b1048e1134189942687631d9477583b1176e2ef45dd8bb1216621d43a0920887634e045d3421985ce08f4afc881d149a0b6c452883882ef00740028449029e0c5c654927d29c505be00286ed18621bcc37889d9273256dc10c876502de113465494112d8609eca468a41147e170c69f95d71dde41420b7c3b11ac21bb4002866f0de61bc492b81c702de05dc036817b254e1a0caf18e48921b2e8445dc7b7172d1d965f18bdd04871ee45a542198892086418782471ea21d74a134219876203066b0866f24ae071c0b7817702f24a9c06083d4824308441d1804d278903060608e4881731d4c98782432c864e6427b931a81571d04ace4097991e19d4661408798122f6c5e494cd17d5001604b80050dba22fc9124005800a203c05c9269010e23040904087817249a4002880f22da55f405580972aca174404387650112508418680df018e06a44584087817249a4002880f22da55f404380ab2982025c10c8765011222c40cf844f1d5a198c06c94ae8ecb001404b80870172203c93480a50b66152c6414219a4d2203c353916d21ba5304a9588bb244e0a149368853010654843f488b10cf646f41ec82ed29f2099205cc5d1000a31a4a6080870156203cb6f801724da4f4c20f80b9118248fc50c40b98ba2001463480870156203cb6f80a4810f02aca608097000a559440790dd0ba2023c03496032c3e168405c86870d4e49a40e3943d2afa565c13f82e32b0e214c3aa867b1076022c458841b0eca243420882b503de021c10c47658c92189c31485212a31021e33180d9010e3214075837b0eca))) (q (q (ReplayFast.packedGroup 6 0x5de01a814b902a39aa055cbbd1762229c252803504f605dc228800505a230c403485c3029621741bd80ab0de22ee43d58307012200d42339233273a3d4cacd833d01ee48e219ec005067a0844749924728d9119e04885c3006a00147cb95d724f25b449a98d071036295c2d9804d13c23d5423340f181e2185a378c5c317722ed45dd8b9516c61d1c3834467a4063b0406484ab0e5d02ae618885d06f641f40558467060e48cc3bf8d230de11dfe22792f9002a4952233cbb92696521c5288c83177502ae618885d06f641f47cb95d714ae29444e782f508ce02ac22796a088cf1dfc3d584672bcd1dfe0538467889e348a0a5c1770b86229c252803504f60b442288005186229042338d3f1772575c0a580910efe1a1c345833d0f662d423bfc0051a7e575c1838d0d20fa01a401a92031d8221fc5da881b019212ac1ee8e3b11624fac3bf834310a2566c1b38e93018e0bcc0a2883b0b5e1b120a5c0051a7e575c0348035176a38ec42887570eb23ba451e814b2b951dfe3bf88512b3619fc33e81450a7a5394038477f9ea61dfc105939c867b35549f58851195509ee5d8817705a2129422880051862229c9a58069102a00d4458844f24da41f419e8e49261e09149ce8edb290e350413d433d80d2205401a88b1089e49b419e93df000a575c52b8f551ada480c42e80c906f62b7c13d8b3f24d65ada59fc75f158d2b7e19e93df1162113c6cc8adf251e2144b6791f6914f0b445df482381ee4ad2252c451069600141688069006a4a7c223830f102a206c7c7935f029a229c1ed84a503ba078c0f5877d1cce0e2c93c4451800a0b44228882317762ec46188baf0b8651ac5dc8bbf20fa1d1c5da8b7d172a1a2c17f962122825a8ca6484ab04221e0a411c8231761229e0a6844b07a9208e5be800518620b44228817728d60ecc034803517722ed45df8bbb0e8e1a2c411837b186e53249198de5061235549af952100c2214429e88a6904721b45888a8b13d6588452082f71a1a34fc542887b240231b2228c00505a230c40348035167e576c5d88815116211445d78bbf1a26290441187531c762ed2689c85d2bfa214451c87a10472532a59fcbb1006a205445882d102ee2cfc3a9930f1a26087461b89eb148228fc6388bbf083634ec9a78b7c967f01a440a80351162112c9368b3f177601a440a80351162112c9368bb5176e490c3dc87b714ae2d1c5d6804d1eaa13ec2d9853109563b3a59fc035000a306491a87b7167e2f4c9ce804d09f616cc74385309a7738ec5b64d138ea639dc3be820b14710b4682f82d100d200d465f8cb32c5d22d651f8ddb0d9a3a94a6685aa914f215c4538684914b0aac14842d185a2001445295e5024d229e0a7959a914b0b440348035114a3074af288a72db122961688069006a22945f795e5114e05ba452c2d12bca00d40bb806917723b5c3a38d131dd6482443a88a5114f32cc68988b51a76214465f88a711513b5e6898c369bdf13ac6f74ecd98121d1c6c34ec784224d4275ac2f724111bc604186f09a470c1c6914ea5949227e451f8ddb0d9a461c0c487129c9308fc9874d2381f6348a669c03d0072334c56e4afb921e236c0768afa9bdf1b242d24d8797d62e7c5c385c32bdd02ae95e80150032005c50095e72266170c0558a3098eb05349828f7c920303244804b3f8ebe08e4b1d490597a212d460b4069800a01a49ff882b006a228a034c0691e9e01a45de482781fe340238dd66b23fd1bb656585a18c8214ae60487ab180d128e5cc8641173d01a603488270e3600d4b018bb11ffa53f42d0946a80d331d438d8093006a361c482881d2c06587c0348bb928d62cfc63a803500d22074002871b0dda361c7fe82cb2c06024c5d78bb9148234fc16a946b177e20ec83e87b3176a2d1c3459487042235543c182652b3e14ac2514069800a00d438d8c750dda361c40e8ffd05960b54b0f9603012624142eb808f00d259ac7748d0102e213f49878e4f146e4aa442981451bde295c6b6885d2d965afc1bd93ad254a098a6f7d5d7175a1edc60c4de787022d526c3d6031761128e25180f91a0124162eb80050c625344482862909ea59aa661c4f523151c6e01a80050c121c6c66196e3024d330e304871b000a1bb4618803518ea330c6c385c3103a580cb0f8bb9177e2ed46f38b3f148234346f78ecf1c571d546514b3f8ece21743d887b3186e21741bd8b3f175937be5dd8f2916f9379eb018b949b67170c71d8b9f18163ca45c34d87ac062eba661c71b006a580ca354caf85fe1db2655c1710cfd31d601a96e298db1fc493a4bc398da308253ec77d041e01c24cfc6cd18e91c6e00286ed0c1230c4047803521561c6c415843f089a0b54165930f0b4241f4411899f181a2f8c5d38c25182e30ac5c796c10b861d043458f0c933f21741bd96d520aa532a411d07d148228fc69f95d71dde5812376c0350dd91bc6183941c8ddb2074655465d83c2086a168c0351e9101a600e875d0f52177424f8e9a806b001437886f300d200d484e93fe810f1d4cb2140358de61bc403480172b5a00548d486ed257a00149a486c71f36021c1688d872a2a00d490c8f8f14020294a0d843d226628ec34c4035814e00149a48633002e005404180a511821eacaf3803510ba1ecc1bf956322660bc468440358c66267c01a8a41147e) (ReplayFast.packedGroup 6 0x2b7a500d05927e901a600280350dba01a443b907d18d222b464196151402020c00b80a724320bfca90874724121ecc1bd8d212ac5320e0528bb9033e388ca1a4069806a1b74b0d8069014931b695e9615176131a69a49615175d317eb688b8a95f722d457d4c37916a549c45a80350dba2a7ca9e903101492f0e3f887f3120d2c8e22388ac9463006400a801714612b7e01a86dd116a2b7c37183c30ca64ff256fca9f116a2b7c0028afb16462f0c034922e97872fd45f28c6d177d2c8e54f88b515be54f49174afb806a1b747a34adfa36a00d2506c9cd141a0d7254fc0350dba22d440e88a8947b20ac45448b5917e00d2413c75326351bce0dc95d28d8309d41dc40698de63e9201ac03500d20014ac493fe8ab308741b2425d893e141a125c9d30c2d01a603481779e9e2ef2050c14d1dd101a605085d7006a05dc3608a3d24423ff445a824b00d23404a808f3a80d300d49108ffd087a175c034800509f2165427f858f0cfa47dc9ef8e931c8a20ec3c182f304ba095c1ba424b947a00d40508177116a1b0441392211ffa10f42eb824b153e02442ca8558953f02442eb850525a214f488a48b5806a02840bb8a3d244222a446088b4947b05dc54f95c9014205dc59180a1153e1b040bb8afb0bae00d4b198b070a8e28f254fc17701422b7c412854b1a9a2a7c660814f079e31e40464adf82ee028456f8b23886e2bee40d8ffc95bf028401a85d715f62b7c8c596d695f72b7c0bb80a109f216747fe84372dad2b7e00280a10bae1b0401a8e8702ee024403491430a0a20a462f843726fa28f60348035000a02346508e93052253fc8868b22916b48849de8ffc8d8305dc01a8cb28ab3512c74d4177814200d42eb8069043205dc3608f250352489c9ee85591a021c6c284455982ee00d403480a10bae08643609227000a4c7440f875b0ab2106c9ee84411b1a53449fb88b5043a37ea38dc0fd23fd1b0601a95f302ef028401a80690bae08640558035014201a42eb8219078622b436088c102ee28f427a871a947b36e4a3546c1806a028403485d704321b041e1c5d70352069464b8d0084330054b3241778142175c0348035000a0f0c10c88ad02ee2304b32814d26be007c774421988964e3c00c917082ef00d465f41278d0a5b6c055c0fd1a59028600280ab04320284093881f0eb611e40558219006a001405081270eb601a457d8bbc81430864055817701422a7c12588512c25092e2a58825000a31a474990da814302ac01a80a115be00d403480ab014258bc79240a1815601a401a824b01422f0c95e40a1800a00d40348c31015608640bb824b01421d5457d8c37190632ac51e84411402005c8d492192a4248343d98f912ac60e746f24a3d815628f41254cab806a58244884c838eaa30246108ba3171648345b88e3b148221741c08dc916a930de9a48bc38882244257dd31d103e5b32125c0ab01421d54002817704322ebc1258bb9177e2ed45ca8b7d241a1ecc5b18d55168d092e055821901421d54034881f04952b7e21e8910814300d403480ab01421564792844f287d028603480a128d62b7c220943e95bf02ac050946b147b00d4488c8c128b102860028177043202ac6188069006a4c7440f875b0142106c22093dd1d5a067c5d78bb10b863e043d08507043a22d45da8bbf16fa2edc5ca868b10de0bfc3b6897d06ba0deca6482392c46407a45aceeb186e217451f8c7106ba2df2305c1e30491156698e881f0eb6113c0504219815600d410c88250a9633049ce95070d0a214c0a78db08433086421b92b885a34cfc3624219806a3c940554177806a57cc055c1771e9e02aa0bbc0ab006a05dc4608e2682ef05dc055800505a230c40348a3d0ab22f5c5f58bf517062fc45f78b9b241a2da410c8afb0f662d3210ccbef17da0864488455982ee28f4168907d01560014618806915be170c6368bc30ab2302c5c68c1d174a0bfc9068b7315f62d5c1c0885d2412290439e8db28ab3170c2ac885d0c161d1c3d987b1116a2e1c5a18b7b15f61c1c5af48b58c161d1c1bd85c3116a2beca998b5105fe1a2c4d0914113aa29442559203150a1dec0648e1c916b0dec858953905e2229e82a96af03b60932305cc0917162e8c906838116e22bec5aa45598b86290451f8a491a1a34fc50e8ecd1bb627e46a88ecf0d165644669920310f62a143f887f302ce31ec02f89c7137a182c3a388f71bde22d47d0855918b649d413987ff0fb5182e34585c317162e8c30588a715f6379a5e1d07d1f2e2f0c4888a41139a320c5c682ff17492446460885d06f649e417887ab2da238a4af3844112212f0e7cb907d17162e8cb318bc2990734fc6c389cd248658da636d07d184e30845c88ba90e8e0bfc904838106fe1eac5ad8b7715f6306256fc03520fa01a40028be517be4ddc5cc87ab17ba2b7c4588afb85e23424919824c95bf00145c082ff11822d9c71a83e310ba29043d98d3f1af227345a5923f10fe33442e0868703de19f4a188782947b02ac21b8035273d22c63d98b4a82ef05dc05548a785fe21749048a41147e1d343a78d3f18e2376c542887b1616267c1f287f107bd1dfe71d8a408e5f2e0c1bf8b688de3241c3a69108894b1d04233c37f1d69114610e930e87bf241c48188e315f603b46e8433d91b6238c481893104de0f7c13dc13b0779)) (q (ReplayFast.packedGroup 6 0x5e40cd81c6961f2c3c5ca4d0190e22ffa676c3151e4d337ea198070997f08745054cab842601c2644c1db0bed31b624484ec8ff3476c3a687f8986f468417d87f915f71d3c4e64adfac7e1542277c1ab0b25002647689b10b8645a43098f95001213ba37dc26904ce0bac10d450b8ea63664623843b18d51276262853081eb01341d48d41010e0bc46908e552d5e08e404181b901ea127403582ab0566083cafa84852c1a06a421a8441119a235c31886630cae04b407480bd23a2142c3ce85252d89142e00e8eeb035a106c29885a3105e1e7c7c0873d1b86322483e90a9113629945318a69139e34fc4fc810917ca3a2cac1449d809a021c17883a91a425abc11c80f500e2086c24e9641098a43ca24ec3a901aa2b7a07ac06f0b72086c26794db0a61021e1d4804d01ea30dc0438d411e8a142c03882f11a425abc37d8083037204b406b849d09ee590237dc5b9102e20ea22fc85310aa12a2043c08700850b9645b844108fd021e2028c37010e198c334905f2b4e485c2ba86bc80870ea417280c900860c34178905508be0d0a021c3a905ca032402686fb0406010c69048a789822bec00c404381ea0ea417280c9203e06e461b8c69009a010c26088a7010a2bee2798d08914f03d41d482e501921bec12b8c3718d234bc32a82d71fd5117e17280c90df6095c07a83a9203e117c23a8d2f0caa0b5c41c46fb81ea0ea480f834908e25aba172c0870cae198c334866d0c6203d41d4804d05ca137429286fb197e0bc44538da311823eac32a48a7914e2fcc0b7c16f17dd229e4538be3185630349ac868b1bb9229e565852b0b86229c4f08d0d0bde523c3458d92914f59342d287ab0d96308a37dc08705ca0ea402680d7023e1bec6808203067e011427980191a42095c453824c85cb0b9406b8c370752013417882692d5e076c24e42e5986e2bec172809301ea0ea480f82f10caa34bc183845f068530de07a83a901c206fc80f4afb81ea01341d481b9025a023c17896af0caa0cfc453c43b1e9919561d488a685cb0ea4026865501ae005463482e504d22cec7f546fb81ea01341d4812d05ca320c19f96ae8cab01341d48afb093b0ea4026965b00e20ea402682f10b72415429884c10085021e07a83a9009a04cc24e900501ae06e432a86fb15f630dc6368cab18da1bec07a9005037201341d4813301ca021c6a0801918e532ae92085330ae6596c0384c6d81ea401402683a90266035c24e86550df606e457d8c37008a13dc00c88a124824e541068c3f8b7201c261bc62d09ea53b237dc0f5009a0ea409980d70752013417885b304d25abc29a81db09e6010a32ac04d213e03d480281b9009a0ea409980d71c4a164c57d9545009a0ea407a900503722bec71285930caa1bea57dc20325ea005a37dc04d075203d409980d701ca2aec0218cdf19ee5a4c63946558b261764315462389ea13cc2c9c6fb000a1c02285c20d2d3d12761d480e1022b06fc64241098b862fa207ac0f5022a0ea40268109012203f407d81b92d263b8424e801f19d912760848115075206e4642804d01ea03ec9ca81a9067e2462084c0f5022a0ea4026810918da127449184f909e62bec00d80f7049a348224ec11518da03d41d4804d05ca5abc13482030476142c07c84f50c4618948b8410981ea04541d4804d01ca035c070810b09b202dc24e853309e613d4491810905ca195226cc01f040648cc706801715f613e4639449d816e1304946807105d632aa07ac115075201347a28d4101ea248c27d8c6d0a6a14cc07280d7016e164c262849d1b32363408440f5875201347a2811501ea06a40dc8089190a13dc07085350a6615cc946960700e104561d4804d186e3d1426c8091022a4a346838d3a89b301341d48c371a82044432b8663124613ec689928d09b20d2412b87a510a6582a26ccd41124613ec61f8e550212007426c8f149a2730dc0268d071a25350611e8e149a7703d404484f70b7214c208ac111186e0ea40268f45022a0d24641892301ea06a404492b508f613dc12b87a49a2713ec684c5ad0a61341e0888c37075201347a284c100822b7c17892c9212930fe61f93369a030bc4b574c3f899e30fa65fd3eb2d2530de08a83a9009a0bc482a96af03b632ac9468203197e0104260804d0b7230dc2984cbf8752013407b85b904060bc441d826905ae0932659ce8b180532ae641826908f60dbc1264c838126023c1728269010a11ea636c3a9009a321429a8533037e15cc634d28d262a01c261bc3a9009a30dc07c84f909ea03f40208e0f124530de1d4804d05e209a4b5781db186e142c7df80f70476248c2798afa8a170934049808f0a1530de1868307049a023c0844afb80820424573c203046e099a285c50b003a042256fc0f50372407a54fc5930b3e1ce24aaca8d107514a63bd8a43108214a4892495181f24bc210cc62901fa0862273c22f12a2255446f80810b921b242738612946307a46df4905a0e6366ca4448b5a8ba4b0a371d197133e2fda36ec18b03120d7a25fd083097d0f0e7e98845133d01a65d88637175d00d64828be2800b001403493ff006a1b74ac4417795ce20e2034c0350dba01a445a95c680d305dc45a9527116a2a7c01a86dd00d2175c37183c3043101a654f803500d228c4b0a8bba80d32a7c01a8c6d186e2bec54f88b500d2) (q (ReplayFast.packedGroup 6 0x22cc5ec50dd8dee005206ec0dd0111436e94483d499430fd41e9441f883e32840444d258bba3492866c28d2b4542be4038423113142ae46b95d499ff110421f8cfea11317542e9808910a21344844509d89ee130c29650998eba140c84ac6270dc218ac7148626a11f472495b50878efa1dec10984d300e141f63a990759106590a838d2a90a0a00541f7843502923592835c87b185d418622f8340a0a310d41e95041886a0052818cf4d0029407695487a91f3202122efc5df0bba02227fed0ad112d3e660d68f989fe71d4c6aa4fab84723e6e1018cdf85e2098a045d2cf25810226044808a811b0e74849928d19bd022e046808b002932067cd8c811f5623641788fdb1f563fae406875b10761e7c2c780f50b7d3f6e406883b0ada32e27d5cfab1f353ebe0a086829f57235c5e04f9b9f360bc45e04fa58b7620da7cdc80d10713e5660d8f918f6e2f527c7d289086a12027c5c1c50cd240127b2c23f0e4d3d7e2f08877182239dc9ad8f5522f93d3e40c881700293d2689f953518b53d1e467840908fd3cee3ad881711823c642cb87e48e4f1d6c3934f39800a300279ac8c324353ca667e89929e4f0e3488e4f2581ce01c278acbb91e1b1ecc5a34efb902a3632773c1db04913b8693495a489b313d426c4ed78f622ee273cc1f5000e00c419681672171122646f9181091217c24ebc04d1ede03fc4eb81a11cf13b367248e23047e311c63581a906ea140c97f4ead81fa337228ec7530732214c28e877b092e132c6238eac9d6b00e401d8a0b15910b1644b82c5113535661d48d589d6718ec3874df38eaa221c3bd85771be53ab69ff8bb28943113c00a449b81261162053c49b0ef5005e2fb84a10f49005651a9511002a558c3dc95e719fe029c3a980169d4b1fcc1f4902c9d3b1a4c74dc7f11f09385e84185ec99ff0054ab18a350f665442571cd2f030d005600a80a495a71fec7ad4abb8aae00fe1da870e80330bc47f8401585e2005200bc01700322b4a00ac019002e005401f8083075209a2522c6c7132528d6b3b80a4942f19847bc4a0391a233fa2f5c5eb06610116318801700320054022803f146a029c50195110f561ec470b4a0395765264318801700320054022803f148a31cc51a80a7142e1ebc92d8a02948b2aeca4c8631002e006400a8045007e14d42de91a90a6628d449184d11f164ffc52286ff0c6618b495e4abb946a029c00c8017002a1ed48a78a02946b18c400b8019002a011401f892301061e9c55d92bd15c628d443088d1105e46a429a863929312b8e00a8083002e248c00c80450c622b8c55dcabb0f49385eaf394990a6614d426885bd148a19048d44ae3802e006400a8045007e543c70b8ae29d2f17243a689cc874b0e9405f4d738c9e35ca743c5730aee1cda119c65f0465136632b804d074603f407c84d9008939de5f3868b185d354641c8d51106d39ae07e80f91b420102733c79f10a24c44b2c4e3d951a5a22714c6250356590a713c8832c8606ac31543a1817e0e3c1d04e25a2d6363407e92c89c47311c281823f0ea658ec72490af2cd20c4422a90872acd38760c087610aee1264a7480709c2b132c3c04e0f8b22595a6f3cab722e5375e0028b8517662ffc40781d29bab2c840028b3c9b7f1b2c6dbcb93000a2e126a8c5bf00de0bca699cbc11a1700145d94a399a0e22360028c76874f0e9c05fcdd5017d12d613983b8817f34ccb2480bf19c62ed47ed8bc082c343343f240bf99c602fc6ea8bb0817f3a746718bbf1a66338c5e08ce32c9202fc43386310f7e2ed443584b514ae294452d8f551bc2340c4fc85571f0e365c1628baf19321c3c3048e8f19a605841da44b599c602f4b2480bf10ce18c43df8e97176a501c7c084dd175a2edc5d785a5096a22344f0461fa4e2248a088c5011c8502fe685838f0f7e342c1c78e9d1a660c1c6db86872c9202f46718cb30cb23a5c4ae811107324a3c30f80bf2569257642885dd147209142fb4111996622cc183838f1b6e4edc088837512ba354412381a508ad354665988b3060e0e3c343837512ba091c7e1867e8c3f4a3c33f86830c3e165c2774d0b9aa20e9474e8ce31a162efa6d9c8510bba177cb3482390bed342eb248ce3176a3544685866519c659e26d8d4e1172135466a88dd69b371d746cd4cb7861632da6a8c6651aa1366e24b91e09aa359241d08687000a3acc65943a19baa0e8445980bd1d2e29ba1d0cce31aa23a5c1d04d8797d6170c5ed4d51ad2e2eba1d0d649017a338c1d38e9d17822ec49d38bb5271634ec3658d9714ca298c6f08d3f0c2613747c083a12bae3bbc80a8ba899cf1b2c6cb8ce70b4935068cb8005082934ee83a8b949a13423c5c84d07a0e230ba63bcbfb18061fbc5ff4a6f97f644e45a747318e622e8205ed2330ea602f453790f9092e1dea537cd07017910560848bd8817b02f46f8419b951a38f2061c75323be43e205ecd090ea659a41868d5527ca338c46288d110ae02f40618d3b00e21dec2678573082a066c40b88190a0e31da20ac30d071e0d0c53795dd082934ee3a9966915e601b43bd8e9709a929be1d38e9714de57c2689c09305e534263a996690bb63cd2328c6e50ca218a2683c7530ef6206440b8d5527ca125c26284c900321e946b0807104920e3c0e3c0fb036a0384096419b8f4220ec546824882f3) (ReplayFast.packedGroup 6 0x19042f7501d884e411c44e501b814e48e205cc63b147e02e468182c49bff058c0b58eb29be303949f34b2f8c6a1b2c3458ecf13aa34347aa8d0313ea295c44d82c51cc621fc64c8b2e807f1b2c4ea8d0d1eaa340c6ae89f51faa3f4c162803e9b4f437c6d34de9886e11fa6d3c86123ba1d4c86586651be247948878a1881f303e495a4c6b9b4e0cb2577c39b01fe2bbc42a8dff0bb52bbe1cd86591ede312c2828aef035a31ac4298de895df2bbc80d4c6b8cb2312c2828f6f035a37a4635831106264072883d2cd08761e9483a836f25754406201847aa0374aa43128454946f06b451b419d81ca0672807cc09227a30427e1c6651ae93ef678d8f8d0b1a0134b4c4f6d90a63db480d4e338eba19f402c92ab1b7f3d3c3d349d9970e0ebe6df8b828733496c010c3af201e28841d793ff000a00847198dc313b20e646cc845710a63f726e1c093047a1e843d3875d2ce6141a4ecc00500424ffc5109107074a117451e96731b8634ec5da89d914c6365c5d84e3394424ffc002802108ba1fec88383a510323d3c1cc8e330bae196407e8fbc9c67370c5878a631a7e575c8804399875e001411f839901f6475c8868fc31c6544067778be5175256ec5bb430d90a60c2c186501b8eba1d7c0444f7f82fa0acc19f840e947b28f4002845d270d3d1e5dd8871178128f622e8d00889722b46c88a3d08960052680d0771805186e6808c048097176c025861b10cd0e6642a8851073132c637a8cb09d7b07442ae4e4d8eb23eda186c307061a4aa48f04e4b977e4084a848bae9c1f1acc20446bd80de01ac35e95988d5f1abc4434a3b830e2e72462c091011e20b2451c75d1cf91c065a88d971699031e063808883d300542c9881d114505d60ba920707aa07a4148410197560be45bc404182020102336ce4d17fd161e21093ba88bb231444388890302218422e807105622104391866d1ba511764628863030201bcb3086b30d6e15d423695d122023af420742c985ae0b2441c4449915a110400a4407838a235c24243cb85d210fc24140f7969e101c85990b106f600140c38b45061e10c41e580f706e50f2e2038005216242cc5a08187168a10c41bd830f1c960f2c97083d3029a2afc22e8587292e11241778281002a3d3c51d8e0f1075161e5aa830f24f21ec43c18b49098a0dc480d80888893525c1b8824505210f2e725840716a200145ae90b121662d040c38b4508620dec187911d169a1b2c31d837f07ba4a241fa8b5b0892161c1e5902d14a2296c68189f91f0e1c4c3fd85a308e720ec239883687970f2c2a2856f0a822d5c04487ef16a61d643bd43cb8ba2001433e868300b21c042c8859f079615e43f484d3127f2d5c3f78b528b0f2d041bf840716a200145ae90b12166061c5a2843106f60c3c88e8b4d0c760f741fa8b5b0892174443592890aaa0fc472586cb14f62c04560858714ca298c6f08d3f209624fc48188eb127a06cc0c281890c2a239c0e48a3b0a82545c26395a10e0124fe0028b5d10d63a948d38b5716a615143aa94be8b0f21ac3658f871b2e0b140c6842b133a24ac49f80810366161c7ea8de122f111264358b4d0d962c045608b4b226a1a2c43f8a5714a2112452d4e4b880e2d440028b5d216242cc5a08187168a10c41bd830f223a2d34365863b06fe2c0456086871c962d6c4358f4707ba4a2443f86a314ae294452d8b4b226a11267aa8de11a0635744fc91b122d20b14224870e9e8f42cc2038005030e2d14858830f08624b841e98679157e3d1c2bb878324f248dc7a84f47a16642c42038b41000a061c5a28431061e0f4c55f92e1028e392c5ad868716a22d741bd911d169a1b2c31d86c500e2562c177828116ae11ec51d81b10e1e27d44f98d3f1a063e24b538b5316aa1d4c70a4e4b919a4cba22ed009156e28ea203d0b306f642c446b81c51c9611742038a9a88bb0714725845d090a0bbc7a3445d96b607149219247002a16d4725868707ba3dfc20d843d08ba2d74b1493849eff07147bf52479c96071421d847f1eff120c1588f47a7ea2d3a725c1c52486392c7a38015087603ec23f848305623dfc3348d61025a05f494a84169eff071490892a29e8f07147a34e4b838a490c72580151e8f16d47a38736880f101c7bf4f478db62d3a725c1c50876392c7a3524385d24cc2917c1c50cd21cea751c6af1d453e7646788909beb36b46fa8f9d0029489e5b48b6b0d9600145bc470981c21c22912c4c900e1029e07b94f5014e0222910d3ff1805486e185830d01114866070838d0685036e06d8088a3ff394cae846e98a424d1a373c6e70dd147963a9877b2196030c8f28501276147de2cf8592a3db32ac1a046e98dd200528efd5bf29c607a418bc3170111365628392b11b2927462cd81ab0029092e12589d0904708fc7ee8823251d476e68a92c11047208c62c51d99e9e475e1cb92f2a3a3498c7a645f7803e1d7c2fb51cd8d4e51da8dec77b062e132c04451b5ac3a1dea50cd63b14321e928d4c811102600528cfc4f51895465e2ed8ed88937024424d517d86120f628b9c2ff239a42928b8cc1b185a456e3d58c229fd320847f4514f90be18a22edc5db0bb202228a1c8a911563ec4899c1ad0029138e22184e2a25f038c0c08600a22b02440498456a21b319494751019166440435d510987b20f4c0d28458a1f7))))))) (q (q (q (q (q (ReplayFast.packedGroup 6 0x21fc1ee82f10a0a140c30e8a0d1e9e005498d883b047a27f47198d398aea16fa506c609182a21b45948ae91e9a028420d8ba1288a0bfc88187fb141a02cc9884cfb8bb612fc281887706f6062cb3996c1280a486c06b80c7287631da42dc87706f63d3c00a8da1047a27f41738dc304c6214c41c96c1280a2edc06b820d06860fbc2309412897f140c2828e6a8097012c07e8f4f21ea1e9c11c95bc80970dec43b804b2d8212fc5db8d071182205491f404b8096196431544bf86f621dc684885b280a2edc17884bf11ae101c49ed62d108112fe04384bf0d8e2fec6d9862e897f0bc460a886d097e226c44b899308361fec5d08e670f4e20ec1f78591047a40c225fcd3926a64e3c43b8a6913f231dc3868d2d0b460d967a7883a831703fc886928f0a06037a0c4c50d2da2304c3de8b53182a1fc43f98b2915422ba49c7886b10ee3ed40ec80490d22226c44b890318f6106c4008aa7227e3f4c5d0903b1a1101269c78a650f6e2a840ec86910c7a3ed453489f928a630545e188ff0fe63784620868b097e143443b96d118262ba45318a1d136e39a42b4936912fe093c5db82f1009224f40c28f4f1076168c389851f0316062426e86150f4e213410e823f06ca342249ec7f311d624f402f89bd120631044358aa703661c4c67d8517269e184c42488e704e215720ecc63d1f6a4e3c43581d914ca298c5348de11a7e27e43db887f28a6398c3868eb30a2e2a841538dff21d218620ecc87726d225fc31e8fb5271e21ac44b87fb03b21c342d187b7176e08c6178883a83b321ac9c7863d1f6a225c9c1889b058a21dc9b4897f0a1a27dc4fa89f91eaa378469f87b710fe5b4460a8ae915422ca43e387c5176e0764585904b24022e849a494a508dd07663f882a710ee25fc127886b269e2f0c48190ed07da10a47fc895311ce0c9c18e823103b14da631e8fb5271e21ac42e8a3f149235b468189f91faa398c9cc855726d14e3e9c78c06a7333ed431e885d0ad221ac51f8d03112e1a449b4938390024dde3db8c14a6d321ac31e885d147e340c162889b149227e46ed934f031a065438985170c314d3e9678c150fee2aa2967c7f30fde47027dac6090d964e624bfc37b269e3ed449f936926ee5b041c08d09060e4e0c7df8f4f12fe34bca4b8371002a04461228111284925fe9a7936927063ed449f93772d820e0468483071f7e3d3c967897f0a464e529ccd38f26a925fe9a78fb5127e4ddcb6083811a124da49c192cf060e3efc7a7846912fe24fc9cac7bd21cd4e3e3f78c0aa7074ddc93c96c0a70319a49084ff98daa3fe29becbf10fde2fb29bbd36906f602fca2f934aa6d33ed449f934f06f64d241c18ce12d814d9e5f087ef17b9439e5e787ef17953ed69a78c1916b63ed45bb83832d821c2cabc4fb596b64d3c1bd90e71a120e04b60870b017e3ed2873d34f06f6439c91a96c0a6bf10e421d8014a6a30c1caa15221a59e1752873c8d3017e439c910534fa9462efa9a5d3ff18ed4d26ab98b6ea68f235c946847f08fa070c99fc2ef00e14cde37388ae9d3f230440a8e9ea66320548ac88c1261e0b2477341a3a662068c00d5331a8f6068c0a9532f98b20dc2996c37f05ee251a98dc2f1247e20ec46b8790a623435c82b5305838a235c6ac52ffacee2e52559c75b15654be60ed8214a5ef04140838da0a5eb48cc979c75701114bc63df93fea573517c9ff47318ea61cc273fc1c51cfd19b695c866c8787376c68183c2934b12ec4d285aaa5a710f41c8847c9537395c20491591122083c54d440d881a082c0744d738dca03f46b952d193d6290469f86931e6e159c7c252c98d8e18949f78896a58b06340d952c38da2063438752bd8a163d6295cc00527354ade1cb865713ad4ad617e80cd06614aa637388aca54f1d743af80b6883b0bfc47188df1226107425a52a5a11e36ec06c52a3808204f4063529f8cbe180476e80d8a507194c7b745158a1e14542f6511b81d2215a19ec87506792416435911a812f18dc04b47f9a0422412001c0030ff149fe9b7955e99cf18cc6734d1f8d96347a6f3c0051bcd3ece4098fb28b0f21c42c3527d90b2013a6cdc01f1b35324e17b8c92a4f7486cb2350af90e642ba4aec5d712b936ce2eb8db29bdf18cc6f74151859a0542661c5d9198538261888e089ceb052473a51cd8bbe4ee284cc5d123993c9e2ec90989dc3174477043a1874a0e8247ac00511e93c8e791831689c70c3c27145d5860e3c9a189d2f701bd03a62e9831281bf0c44074408981be02220a1c143011104f609e8088829305240444105820a022206ac0d50111036606c808881af035c044414f829e0222062c0c5011102ee05d80888627175404440e986260222054c0a90111007600e80e882a700740a9401b8036054a937cb5524db1ef45e6526b8f662d3a880c4f90cae18b26fec39d220136ae07186b11bf9314e0268c52917b1c3c5fc42db85160b6a412c8bd1b5622a44568825088228d2579caf31dfe022292bce7718212ace55983e1011111463fd8450828b05140445255a466036c1a15219860e48620fbc1f720422ea2256c4ad168137b62e186371bda27aa923c17b090148dea5392d31981481e18b8dcca3cb170c31b8d5c831f17f40c792689e6f18dc2e18f3713d50c5e18a8316a2d31314b36513d838a19a439950df909a) (ReplayFast.packedGroup 6 0x3d3c43b80ab1a120c241f78c6707a6051c38e937d0e5a024c2bd81d921ce49c42d9823119d5076643b8d071f6a4d749c781d900921a442ca472d802a164c174827d271a20ec2ba80708e3b3d3c87a814f0ebe380c6d04651829a319a2cac12b208a2572227c66d1ace226c09586d1269e01445858595089d18765d285958fde2e82227caf11cc90e6e0c288c8815721dc70f850d073602aca51844f127e1c746a994a2889f366417891d10eba3f42095c7f50fe2305205fc59b0b2a19f2055c0ab0256140c06f80bf216a370c1bc40bf8256140c06f80ab020e0de43cd84550bb621dc22780bf0ca24d249c7888d25fe3fec63b444f90ee5b04095850301be02ac0838379047e40c2055c12b259a21dc28280ab002a113c222839b1c3e143430e823f048a24fc2ed872d271e354439888d88e5b041c43b86510e3b1ef4b60461d825621dc28280ab002a06940d6839b0f42214487240ab82564b3428180df073621dc0478247089a0b2c05587a11b8620e430e885106ea453c46c461d8a0a1e846e1906d107221443968628815704ac43b844d1a0e4d7422182470836140c06f8e1f0d8e189430e837506f61c749c78cd52d821ef4055471d9c3e21dc38e96c10e6302fc97f888d26911c763228d5e82570e6c3d3839b1d72176c09587310e3a18bc7cc893d10ee091c04293090b2220dc57788d88e633ae4082836f0eba1ea238ecf990c5e18ac370871d05960052095c39b1d72176c398938f214218bc09591478dc21b9400a50a1873621dc398938f1d72041c082875d228e0054850854718ed1cc61cd91d1127a3ae42ed8e1f0a1a21dc8fd96c1017e4d2487a879f0f4e223406f810521d61cc4123862b2a3a217c41c51fb873640c48e8c23f0f4d40c683a8e1e927b0e6c75c903112792576162934e927b0e6c75c85db10ee18bc49e935f0dd631da49ec39b1d72176c317887702563e5c63b412b848e04ac8a3439b92ba0e6c9be850301be24f24aecf4f07364df443b810712b924f643b88151a0e24f4b608f4f07364df408387fb1c3e1e741ba837906f6106c82b8a651ada21743de863101571edc0558b5292bb34b463b493d87362bbc9be439b873624f405f934910ee20647a78e1f0a1a4e3c44692ff061e111463b895d029a52d47be439b927a3d3c70f88d1247a14346b080fb0cd60e6c0dd8134927b21dc40a8d070c123d3c40c87fb1c3e5b0431e87b71279439664b8c769c3f439c63a8fdd26fa47448728091102e148c70f85b3107647ec9cc88c929454e6643b96c112fe4e3c31d885d147e340c51c8877112621ac6cb88d9083611dc87551fb8ad6439a872d0e723a231d49cc875d09ee390cb218815273e02fc872818725fe0c3c22291faa73f21dc27b8e43102a341c3fd875d2c863f749be8c7512fe5b047f6939f271d3fb631d8feca73f21dc27b8fdd26fa31d44bf85bd0cd214b484e84ab26ce3cdca51868728594e669cc90e6a73b111473a5399a3a2037c9ce939906e54e769af94a2a7373d3c04287a6a7330e4ca51506d9e9e41b400a50e591a243923d1c0d30f4547468e884fb09ee4e62774c8b30ba23ba29ccc0fb1b4250929c1c73710820bbc9fa8c76a3a303ec75b8f4f1c8650927eec4fd1d6e176c8c94d2388d220ea63ac3970a4f08fc93883131fba4a3c0d480151e9e0b2c333888b0a4e20ea49ec877127a21744bf823f23ae10eca51493d90d628fc6818899112e106c5fd935518ea2edc49e88d7037a35645a94c75861e31d249ec41b10b22e840278d23269106263de8b5310ba0deca0294a303120bc4abd88d7127946fe460952298670bc400288a1237e4da446b883b10ee5b041c88c332706439cb5790550b6608dc9af8015010e47429c1d37d271e21dc68380491f0e1edc9b551bf9f860082619cd5718663e5e37786eb002930ce544938f0bae21dc61991bf1c8e18bc32b883b2d824d9c2c7890d24424d247cb8877111a5b043458641241a1c1c6c092791a1217042e18a5b29464df463b89f905e203fc45093831076168c38686c71c5a4e5687396d12db94e0e002882d0b3a1bac31753699072290c416488d90ee31dc446831b0e0a00140c3531198261fbc60e488d90ee0e6463b438f90ee223205fc38f017d485690a9278a5ef00149ff83a11166008494dc18725fd444e46481bd11ae444c420873b22470bbc8e45113927e16f49ca50e990ee2354b6085bd21ce235c91f90758f7a24fa464c8d71e9e3be44644e6391ae41d428288c91cd6398c07e91f4a0eb398c73594f0a06343d40824e6b91ae1b8437288c89cc7175c62648c99e9e232400a4dc38a06141497b4c4d90ee31da57dc30115f52836506862a815721dc07c85050a0613f40c580ab2ce60dec42d96c119f6501411c8f9b176d062e1cb818a815721dc05596732d8102ae5db8877015603e427e84bf189a18a46d98c76989b03e428288770d8e31344fe80150dde31da626c0f909fa439c25f850505e20ea43af929b0f3648fc41d8cdf11ae168c2df938f00de15cc322821b262621749a9911281f32834315862701fa03e483a4a0d90a231342ed40ab85e221dc6848c1510da18c4326865326ce4d4c9c78e39148228fc5248d0318e227e463b80051a0e41142ab8a0d1b8602ac7a74dc39cce20ec3639122941b195c6d986530c9a4d4c60a886d1a7e)) (q (ReplayFast.packedGroup 6 0x426ea4b948506e541f634d814d0dbe397a731ce63175541d6159817d00e141b62ef814f0d0656cc65250318b6e401e26785369ff71d546e396850ef6331c26784c501261c942a74fb58bbe215a7d8c31710ad3e6e18396552435082610480709d5b59dc5e04dff9bfe4082740c0e5199d398e6c08b789c670364300454f8fce1fac2cc854e82c305843cf4e1f87a6111422180149c1b01bcae84dff916645926fbc0d7018d373e2cd87a69b97214c3af875d01122cfa6e1c8510bb61e7c3d08505296135d640687e69abf1d9c42c908b0f5632046114ca5994a538c33f86830b2e0052652c14d19493546049823525dd34ce1f490072365348e42a85fe825703fc0958e4711421b8400a4d1b8eb21d5c4288cfa9a13134467dc0d90c05333e59b8213199e180c1a184cb24352cde59b834499ab1b2c6994c7781a6001cb524c4d9b9e22ca577c3171db1102e7e5840b15dd30ce3de8b4695df3f2c1098aef068e2cde4298e1524352bbe7e582130bfa1e04b1392f283cb13f43a987a523c2079465a4a39a2d6195c07e907d0c4d25763d98b40927f0b649fd485b849e29ba3f7d11114311cc63ae81048e5b295c532904520b906761d1819c89b3551c6b7404589ea13e4026863109b204cc09a80d70376080c70680448c3b010ca5144eb809a2b9c2de866914a614dc24b838f81ae5094099412b8dca2cda024c38d23a5010e43b80432d820124332887700865b046ba893f0256439c3da8730825721dc021870b2d81012643b80432d8201249a540438e625b44396938f10ee0e3c68387310f56305430e8a3f1a064034368935d137e31c45208d3f009249e4275937d0256010c3609349280a4bac684904b23e24b3a30ec38f00921cc43d5963524f20bc4275937d26ba21dc683872d271e1fbc684885b0caa195cb578043009a0ea471c8093011e2934975826926ce021459d94bd043a498c67284210c3a0f5c446947b127b0364099488d89ea130c12047ef809249e4275937d0d830e4432b804d1c1250bc68d85db03723dbc84f801486af0d5c4e644eb8e5a21dc1c78d071f6a4e3c31d850d0e6201246fb812b24f21eac1788c15165258d43f9900d1fda29a41bd89f910b613ac1ee88791bfe45247598c7b0362271c23d85ab0af64d7a275c87700921cb493c87310f560e3c683938f2c6a3fb47da8c15201a216c5318d3f05e218249ae887f24fe1a1c63b85d109d620ec46291f7285e20b42cc867c89d737dc39887ab182a1fcc0958b290e5a4e3c1c7935d10ee341c7da900d14c634fc43f869118f6240c63b804924f258d47f68a6510b629a44fc898f1bc20dec574863b0b4616cc2dc871303621fbc4178c3326be536407592890c2a186430e884d11ce13ac89f86c090b7010ca0247ef85e248fc9b482d909051bd637a90dc8f37235c17888c68e630124988472d91ae012490a80490b7a4e52225c2e9089516568e4836a8897207441c41d98b6a46fa024c87700925b0462694a311a6235477b92f6831322e42258591228502ae7d8804b8dce22a2024d4a303b216549c780490c761904322937d26ce3ab487340498b2a4e3c43b8049102a341c9ae87fb03b202440558d0903122174025897f01ea439a0c4c185025621dc5208a3f1a7e340c63b8c63112e415c30e86cf0836109c328934f20964d22025c8770092205468381d901561edc42e940503120dec4bf937d009633ec3ce8f9a8b2b21dc02488151a0e4d740ec80ab1a12235c0de85950e5a0bc442085bd0b76439c398885d06f60dfc242928d26911cc6318863d0c864df49b386e525163a02396c877015634240ec8049102a341c9ae859512fe21743188e6322264df431b93668b2b06f446b87fb10ee28fc6818c63112e18743639383089f06f446b88330b763e3a024c049271e235c8748836809321dc51c870503b202ac43b889318ee113c343868b26ce17442ca861d00924df43778c6121ce41d498d80588b2b023c21a814d0ca219fc9a48f970e5a4df2227c87718ee21ac44985950e0a0764055873110ba290451f8d3f1a0621fc22783dd086a053432883d526920c5c39690f526f91cc60ec809110ee25fc178883b01ea1e442df85751b6601620ecc87703b231da2cac63b0c8219149be93672456439a0ecc8c9271e3d3c055800503b21874024937d21ea1654873864520ea0bc498d883b0e6229946b687b710ba216c282804a8e6321dc0028d0726ba439c83a85d70156342430e84211e9e226c3638e670a0a12fc00a85bf0c5227f411e85751c65113e43b80ab1a12187417f8421271e1e1442e8a41147e34fc63891f1089d165605588c9000a076430e804926fa21dc6848d0708424e3c7a7878509fa36343d3875f043a16544bf8249214a0adc4be8e691a7e299422745959e9e0bc4445883b0b660052024c8771a0e4e3c6848fb51bf218ec39680491e524d24873808712fd076600288c91e9e21dc0558d090b2a10cc00a857b0e624df40ec90e70b66348c29147319e9e175c38e8f970a0a380c34287a70ebe163411882488b2b00144648f4f015616549a4872d26fa175c87a871d062e0f5494484730b721e442ba86828e5b21dc684837f26ba341c9c7812b1f6a18ec7f68dcb10ba290451f8a491ada34fc6818c71078627e47ea82c51d6a426c82e8c150fee286a2cac0051192) (ReplayFast.packedGroup 6 0x1ef462241f390ba38e432287b3188a2f9a0c7c00516ba30b40c78ad7000a341c6478c2e831f0014616877f230505ee0a783d8808700140218d07185d010e0028ead000a07cc3ac875710a205ec6118171185a010c42e86310f622f540c78c111c7234245f3418f8c62001434d8be713d62fdcade8d76808728fc5238a411a7e0014343817102f6308c0f98755185221dc616938710a61cf45c98767156a2bf46ea887b10fe1fcc3f883dd031e4fd49348c1117ce010c3788bab05fe0f9c4e68bc3120617144a6931f04ea08ac48b87b303fd063e69f868710ee00140f98755270e21fc1ee817b184630b43ac875710a601bc0358a270d8a063c731814f23760f64a718bc12c9e0aa49b487b308ca44420c7c213031e1e0a513ca2704260d1e06b8346944f00146478bc083e700140bd8c23066e30b40f98b791aaa28020f9c005066e07cc6164337800a3ab20f9cad70636001464781f317ce08c419b93c083e7001418d8ad7191e30445c982f710ee05ec61181710ece1a1c55a8afd1baa1784320920d1c723a4c8ba8bab1482291c51f8a491a1a450c6ed89f9144e546cae48015030a10d491486c70ce63e5c386870f0fd62fdc6a0935b0ac209b46f78e731bda247486890cf195a124c0f98916944f21dc0028c111c72290469f920d1756178442c831b270e010c43d8315144e1dea647c1710d0e00149fa869b0d3a235c1778be71072210452185bd0e562f54321885d148234fc731844f2b2a005256bc005178128063d98b5c82f700145e0800502f6341c7568005185a1dfc608875302e230bc9f2926917ce38e45208d0d0efa1dec6aa820b09564d6c53691e109fa39123bfc75327ca4fd2391cc11185a38e45208d0d194617d20bdc005172605ec3a9877f27ea1a6c35088d7038a1dec177877d2c62210446481a90b7a1c8c6b08e45003a04ba3bfc00520be1d4c0b8868727820cdc7499159000a3ab46168c1117ce38e45208d7927822de417b81ef042a0cb418a83dd247a010a19bd2690ef60fc43be84cb1b760aac0a78257862e0f620bdc75302f608c682c9268808700149c38c29185e30b45f38c11241a38e45d58a41008634fc1ee8a8482f700145bc8a21000a05ec7268753274a30bc6168be71902280470189fd1822005490680fd1a5a2eac281814f062e10d47be417b800a1d4c9d28c2f185a2f9c0b88bf7140230443bf8e3882e3001419b8b79155605c49da825682e305c419b817b02fe323c1bd800521ca3c44811901b25ae2f0456b935e82e305ec0bf8005066e0dec8728f1120362f049af8337000a43945e0837b02f605fc788901b191e08c40b850e5800a0cdc5bc8aab02f649a42fe9408a0370074a128f5f81be0dca647c5d11e22177a118c005066e2de45558591046105c60bd8091086205c4002833716f22aac0bf86850ae2163403882eb1075095e6168a21178105ee002833716f22aac34382570efa083c64793f524d230bc7af8c2d02f61dea7afc0050ef622cc2558e6314ae3d54b39935a84af00141bd875304ae4bc461642578eb21d5c4298851000a0cdc5bc837b17824ed405380c706e60dd40a282570f06341c0bd4257800a0cdc5bc8aab06f6083c12b825b00e204b4235966095573ab45ae838318590cde1bd800521ca482c7af82130422323c7568b5d185a0e0455591cd17260cdc2bb877b0ea6406a872c17f24a2082c10980710aee43943bd5251a1ce1df28e6c37b000a2aac1fc928d24a23d7e98c877c95570dec1a18349060e08440f3cb9307022d720bdc57706f6001418d838317824ed45ae817b17ce134493484cb0bfa17e434d820f05d6037c131877d03ce374ca12837308d647e20bdc00502f64fd4107899105d6098c5ea823f279905ee2f085770956001461786c505e206040bd847b26be10c45d58f5f0bae03fc36086eb15563912683c00520be2f02513ca27028e48940a74a278bbe00146088b79185230bc3f887f3270e2ad46ea880b0d0e49a42bb8be70d8a19040c0815700860bd4187831717264ed424c8e390d0a28fc52486c718e227e438786dd219d202e2ef91cd1ce21a0a378c005270e22cc0218b79185e30b45f386411cee30a41d98ab51baa343469f887b10fe341c3f89275000a2f9c0b385f509561e0c3bd820b04261d5c0a794ea8087001461788b3185a2f9c3208bc10de229048a180428de30c6c3208e3922564ed45ae843115460bc41e98c230f561ec460d8bd5285e5abc4c882050521010e0028c2f116630b473b8be70c822f0418d8c29156a2bf46ea8d0d1a7e46c443d887f0fe608a437880431a820dec54793b484530c8c86f4043800a22cc6168be7185e38e451f8c71185239dc69f887b0fe62ad46ea87f11206289c4dc895f0c822f040218d0d236228743828afd0de221246a085c52276072411494e30866051c0a783d30eae09f48c480708453072464f800518520ecc7cb80150af64bac20d843117260d7411491b70456202c2ae52eb87aa0f4c0a782911d26595a64fc14d193d1bc668685ed139a159c378523dab92546c00a8435209f413c9145215843e0d828fdd5bd018d453e90595bca287343469f8f75108a5ad2889c31325794446b758b5ca1d301642c9867c86330c646aa90e7a46643963ab80d6a1bb253c0fe50a1847e098a7d7c5df030205f47d7854d018d))) (q (q (ReplayFast.packedGroup 6 0x29dc677832f05862f0c02f8a2514e62ab4570886f05f22f642f280cd155f353c4e64aad8fe615a44378c370bca2f62539c1e91a16234448f8a7314ef22fc18d837b070603dc17881d91072207400a8441155d29ce69f8a750bc21fcc1f1886f10fe15a438284871af20be4677946893db0f2c373494f8bca1a5a48fc0671e71245e45f881d255123f657a8aad18b923460028bff03d222fc407804b8096112c99b404b887e012a26bc2f1072209aa0f4c1e9000a019c2438d791a7e21bc1f1887705f229d443f8cb317f6300426b8a9917f2412c4688bc3123e23f4668832f03de45645fe88f70bc256a247ec00506360e0c1bf80f7170a2ecc178843d247e290c379881d1f4d234669f886f000a2fe4825806707c621fc60081e917f621dc6598bff11fa23443aa8a991a7e21bc1f1887f14ea15a4243898f1af20be4668832f194e0a9405784d30996240c2a7892d28c923f60f480051a7e21bc1f1887f17f2412c54c8067180229d42b484871af20be44e688d11a66483a468c37f1bad135e002833683d300140f4833791822eca0f4c0050ece34fc0338c0117f229d430e880f10de0f8c43f88fd0d0e263c17c83371156106ca9b826d0fce21443ad81e917fa36b46fa8cff198e4e8468e43378fd209b477883b880cf0cdc26b8d3f14ea18744c7891710de0f8c43f868700cd073e15292c7039d07a646888a880cf019c45c8cc51bd6203c455841b035a54dc13687e92446165c91681e8866f0cdc13c8c04922f0cdc13c8c05066e34fc43b806714e52346455841b035a54dc2c9826d0b2e1fa219bc279066d135e468800504f2135c87088770cca19ac92b48d19a7e360413c84d7180a019c43b86651965219e4418a3689af35e469f886f07c621dc17c886110ce0dec43f8cd1065e1a1c0f780c90efa21443a9860127fe234465943e187720ef40c8915c84f309e45018a7684f309e45da842f14ed09e653b8487131e34fc43783e305f2412c53a887f0ad21a1c13c876707c207bc01482a50f06371c485894f00ae093c7e181fd176607346be932a87c334fc43783e310fe1a1c53b8d7905f20ccc06483e1085e2eca1f0c5d113d909e669f886f07c621fc53a85692096121c4c782f90c3a1f0c13c8bb71542234c9078b27084233d45c442799a7e29d430e87c310de0f8c43f8569209629dc24391a704f22a645d9890b11d6259c49083e103f23f0c5a743e18bc2263c6bc886f07c60be463b833284f334fc53a861d10de0f8c43f868714ee35e417c83b30ba22adc13c8333019218147cf86010cc2135c78d8fb3281a01b403790e9235601642cf9017051e488a13ccd3f14ea21bc1f1887f0d0e2adc53b85d1234e1f0c2b4904b090e263c17c802903f207d43b7890b11d6259c4999461027219fc363891715660f84054813b00f6109413c9536922f108480a9537016a245a559cb7d1f862d0a53bd677112634fc43b831b076605b47254a7399663602513c75b1ae9245e8bf877f80f604ea243cb11090e2c643bf842f16691dfe590805500a201d403b805300e61dfc8e08487163235e469f886f07c629d443f861d0d0e2adc48b85d100ee01d4039805500a2014c1bf8b0915661eac58949178ee633423bfc487163201dc03a807300aa01440298d791a7e21bc1f182f907662c846ea85d110fe1a1c48b805712ca181451384d119a22c540f7877f0ef9289e2e88605099601dc03a807300aa0144029837f16122c447878b1501be4af4378496581920ccc0f7877d0f061d549c849179a7e21bc1f1887f0d0e121c58c8b210ba2197c11995b1254a44a23bfc7530de31ec458944879a7e36043458b25090e05b459a448796421a2c5928d7907c60be424385c30bca2c741978a8906fe2c22243c6f105f20f8c69f8a7516421a2c59286871af2343443789cd090e0334197833306fe07bc3b78b0916522a2458e87830c6e31ba243c86f05f2273469f8a75164201d40398051131e121c49889630276064ca15448790de0be44e68b01157229cc0298d7907c625340e78f9306fe2c44584848711c61d3c3a591a116622cb45948ab701be4af2243c4870e861d2406f872396524af459641cf8ede073a378cd3f1baa29d442c807500e601444c78d7910de0f8c17c8383009e0cbca9b8dc1019a179409d89cd126625940c946c389a2196c30188510f0119c60028ae0891b12348c2423185d2235c0e292d9090507ce037806b0d85063e1838cf714ee44720b8c50d1e6235847974043800a3ab40c781f327ea083c3c184ab000a1a6c5f38c2d008605c43438f3715122fda0f9c18f1a0e0014616804302e21a1c60881f324d208c410787530f06308c26881ff8f622f520f9c005185e2f9c3208e39148234fc0f98e63291608441ee946c83e734fc686800517ce30bc18781f310fe0f7437841f3800a30bc422935d1c5617b20c7cd07000a30b4617804302e21a1c5ae818f182207cc5208d0d03fe2114810935d061e1d54a8d95c925aa11140a69229294e1b1c33886732b6a3e5c47a84ef17ce2fdc9ad8ccd1bda12ac06484dd0952031a0ffc00502e2341c6178c2d16ba063c60881f3148234fc021868710fe0f740ff8be70e460c3c378c6f12a36572496a8445209d1c8e6088c2d0c824f041838bc1071248cc1a180c90e461d4c3ab949483ff00146168b5d0f66) (ReplayFast.packedGroup 6 0x1f9c13f8abf0efa422a13fc77f0eb620343f389730d862adc90d88e522da09fc2ef801528765b7c0d58df691cb1dfc3ad880d0fce1b0c55b8ead185a4d0447280db211607743be48e5901a1d6c3f28545251a2adc90d839f06851dfe5ae8ead230630b23b7c75527c91b0e7568c2d0aff010c01944dba43602321f0c75b23cd0ef62bf870e873706f439591a927090b0e1cf840683e32f9c7568c2d11ea19043218c112a9a2f520e7cc110c822f9a0c9cc1b02bf3ab46af8c2c8277280461140b590ee45949ae902100533ab4616803300865724a8d8ab700524b5418b8545086a562a019cd5f183500a647c8de680070f8c17c831b1af223440c880b51556061c19780c9000645345f3865f2389000e6bc83e305f223440c880b515560cbc0648067185a2d74af68c1b0636061c06981ef1a7e21bc001802911021a4c5f386c312d100a63f88dc71851000e46881911af2019c61680b516ba57b460d8c0507c60be4555832f0192034c0f891270636061c57e802903de121c69f886f120604ec440800317ce44a4323877d17ee1cf4a6a40038052242c511890303e244ec06689cd000600ca09dc0d3005235e44688067032230b405a8b5d224e121c47589331216259c481815f0636061c38283e305f22aac19781f115fa263c4378697227603344e6803303261d24a308c23073604ea0afc8d103222f0205ac15f049e034c0148487131e34fc43783e305f229d443f82a50ad223ac0e78933139a136c05a8007039a518a14fc65b2421057e468819100ce30b44c78d791a7e21bc1f182f9063621fc585815f058630441dd8bc1276a106c49641919a7e21bc14f824f0ede3dd40c8429f877a34fc43783e303fa21fc6bc831b288642cc02b829f07c11dbe69f886f07c6019c0fe887f0d0e29d4069898f1af20be41d9824f03221a440af82c3077650ac1bd93a11766106c0e68baf15a22ed432f896b17621dbc3bf8bb6832334fc53a886f07c621fc2b480d3054a00a4243898f05f223ac0e789330321136e069898f2a6e073405a43bd80ce07f45de427b8cbe194ca6b41fd80ce01e457a80d30052121c4c78d3f10de0f8c53a887f054a15a40fe827b2a6e07341de824f03f2483c3e580d3005234fc53a886f07c621fc2b482a5090e240c46882f9063627340c3913b22890ef669f8a7510de0f8c43f856901a600a424382f9039e02d44e6427b81a600a469f8a7510de0f8c43f8569054a121c03c81fd11d6262c49080671af20be4210804f039e0e1419789cd0bca56a20fec067131e35e443783e310ee0be418d83b302ae1a440af82c3181a0eec1bd88d7038a106c26d407981a607bc4c78d791a7e21bc1f182f9063621fc03c869102be0b0c14f83bb01ee106c1788a2511ca5abc2f480c080f334fc53a886f07c621fc2b480d3054a00a4243898f05f223ac499807900ae093c0e78191939a02d400381cd04f60ee205ac0d31a7e29d4152886f07c621fc2b484870052242c4b38907129a23ac499898f05f207f474c9461016a04ec03d8191123d01e606980291a7e29d443783e310fe15a4152848711d624cc481898f05f20c6c38288d7038a0a7c0e783bd139a03dc6ac841b2a6e37040e680b50d2e04ec03c913a8eff2594894476f854a00a44c78d3f10de3a643b79461139a259c2e585c911d117a61c890a087c30b0c1dec86f05f2121c06980291a7e0f8c43f8a750ad2073c4e682a50e0a35e44a7832e853f034c69f8a75054a21bc1f1887f0ad200a42438d7905f257b41c1832f0586483c4a783bc8327009c34985e5155e241a0b4c12d026219a46b040d39af20be41f18333004e121c4c78d3f10de29d443f856902d2034c3b38193053e23ac9078933139a1f2c1f043bd9a7e29d4033898f10de0be44e6804f0f9654da14fcd7905f20f8c1998d3f10de21fc0b48a751f262344033898f053e2c9c1de8191015a04ec49889890bd230b4210877e8bd335e417c83e3066634fc437887f02d2263c53a829f077a02b4593819114e604ec49785e90d16106c3f981931f262344243831b07060dfc07b8a25083621bc53b892d17822ecc5dd8ad12aa63d9489f8bb11bc62ee253bc68b0bc2106c343886f10ee30446598c0b15ca2adc7b2913f01be512492f8de328a1289618d838301ee0dfc5124a739af20be41f1833310de263c69f8a75053e0ef40568b27032221fc0b49104944b2e1c9828b7c925b0bc4472c8d71cfd1dfe0278384832735e417c83e3066634fc437887f02d229d4243898f0bca02bc0c9829f164e0ef40c89104832702bc2f281690ad2009c85c40d39af20be41f183331a7e21bc43f8169004e064c2f280af01a634fc43783e310fe29d42b488d1090e263c17c891b124224b447591a7053e2c9c60d827b877a109409d419390de0be44e68d3f14ea18743e18d7907c60ccc43f81690ad2009c7c988d100ce121c4c7831b04f6305c5748c1b241e0e0ca02829f164e03dc7b283bd182602b43a5874911ca23a44998967032509ee69f886f07c621fc0b48a750ad2009c243898f05f2469c8d088eb121624cc490896718ee518469f886f1eea0f8c43f8a75131e0be42f280cd139a04ec0c8877e8327108c212819304f51dfea9b8dc10efe064a48fd17f2a6d23460f48005090e35e469f886f07c60be453a887f0ad2342c46887f3123e)) (q (ReplayFast.packedGroup 6 0x2c141ad8a71167225cc06d8933061e00445868b3d00f23462499c09916023d0c2ed837306e20414083823b21ee005427f89330c4d036e4b980db131125ce04c8b0126be0bc4472c8d7148504ae03b807500e601540288053238225cc04c8b010f6e1eac58a83131659036e06f88550c62036c592863b0c8a2c748cf8b1481b7215431880991602036c1b68f8b162a18f43218b1d02562c6206dc6310622026458080db163a0e4407f8e0725fa228487b40db8c62037c42a809916020e4431b863d16322c540e2804d098623946428af723921ab406d96069313026492f8b0092e7014c02a807300ea01dc02891c101322c043d587b7165a2c5411f8f5924e24d7a1e3c8cd078d1c8e04c8b011622021c58a83070f621edc391496b8d963752499c64f0f622c52495cb1500ee01d4039805500a2014c37848f3879223ca1adc35b16211c46438889a87973e5c590435b879624cc582837f16120d6c59c88cd01322c04178837b00ee01d4039805500a2014c3888b15009a50bc68b8b130f562ca4495884126d216e420492d2925758e46a14711919a026458082f10a1a1edc3d88b29165a485c3a98e531ba50f1e7188b2086b724cc582837f16120f2c592837b078e2cf4435892b0d961c4458e8b19151e1a2c58683e306b524ae1e58b2512662c141bf8b09078e2cf44b2809b013e1c4c43583cb164a0dfc584837b01322c0403b807500e60154028805313ee27d44f98de100f2340c586889b112e2a8c547842b16262c744ce863b12561e2c8bc496581322c0431d8645163a1b0458a47118d8e1b2c8e3435b8136027c43f8a5b13f21c54388863b0c821b1c1ad493381322c040438b1501322c043db87b116523fcc596445b8f6e47021e5c37b01322c044998b0906fe2c1458881c505e2235c98282c308360f74946840507de16ec59c83cb167a256439b81ad25b2116a4acc6871b5e49821e5c5bb11ae0f2c22091bf0029253640b808a92672c4404c8b0112630bc446b891fa60a290c9af43c98792080c07448f58f6e2c52479c0e50792083495648e581be130c69140db81322c0403890751c210266039807500a601dc028805501322c4c06d87b31669218e187928088070c1c202937286b7471c58c421b949227e4ac841ff860e276a0f1c6c71c8d036e588870b162a01cc03a805300ee014402a80990f6a2c4a04ed3ff16410266588805300ee015403a805100e659dc59a88f5013a2c14b3b8b350132214c12787bd162a086c0ef877b042a1314157831701be2c3499891e1167a14847448056817b130c2ff409d874e2cd404c824f0f7a3e6c58a409980a601dc02a807500a201cc04c91c103fe078c51e805300aa01cc03a807700a202648e08aa90f762c541e0845d164a2ce4967809d1a6e33a458e8933163102661ad8b3510c624c40f783c7017a2c1406d875308060262431c37b10c602764698b1081331d4c04e809904aa087450c87d78cb23de45884403967a117459c895904f2247c586435b9382036e06d89310ea61e940ed8fb51641036e27e8b1d09ee24c43a9824f01b62cd41e0845d017a2c9459c916116320d6c3d0877b03b61ba43eb821486b71a2c31985c30ea61fec40a8cf91679036e8b081e309ee13ec3a989311fc2154427e8b1d09ba093c58c80db16721dec25586e906b62c141c1840300e20abc15988411976232c59e88e51bd9100e27e8b1d09f6137403582151b4237b479b86c70d0e5844590435b9c262c8206dc4fd163a170c31b875312623f8427b84dd03de027404c835b160a084c105807101b6100c4f58a47147e23cc6ed82550c2e0874075894c88070dec1a184031621253627b930f1e9e04f406385df16410d6e27e8b1d0b8618dc26e8753126207bc04e8099070625345238a3f11e6340c6ed82550c2e0874075930f1bf61fec59e905708360d6c1bc8b08929f028464b8da1029d25363dc8b290706270471c8b2513d62c746b98f4f1b1d24c6498821b166924c6498845d167124c65888c7d163a253c59281e3147a014c03b805500ea01440398aa912622534588494f91aa2c424a6c933085e2c62499c6330d16322cac8493180ee01d4039805500a2456496748f58f72470210dc7b9043523963658b248edf18c45928b3d28a61b2c32c8b1c83c7078c4728b3483c72c440f1875b049e1ee43de8b29162a3e6c7f0876f2a2523961d381e2878f224c6ea41e391ca078c10dd1591651078e1e38a27160a1d6c12787271466078c1248b1104362ce4393821d11ea25642438b0d061e1d6c21892e10f722cd4626839511a6355c7f781a2878f289c472875b00ee01d4039805500a2014c8ac91c1126228cc1e34931855a1c9c3cc875b0f722cd448fcc4d164123d60fc809d013209541c187bb16222cd43858b1491cb093c55f8a268437086c5948d851be51dfe6e3877f27ca1decb428ffb0ade4f247e595608eff2caca9f421b88ba07fe3dc8b348067130c30140299d5a30b40148755006500a613f8ead185a00a47db8032805300a47568c2d1abe371c60d402980525a142a2877f04fe3ab461681ff041e00ca0ffc27f1d5a320461185df00522eac5bc800314821b0c55b8c2d043601c40a280d503fe07c442e93b501be509406341ff9d5a30b4a5b81fe8eff09fc7568c2d19023554b54427f9d5a30b43bf875b101a) (q (ReplayFast.packedGroup 6 0x2ba44c089851426292c6b7885d15e21ec4320875515aa369456c436391ea2b240fe8785007600e401e845b0f621ecc3d58ad515822ba4026891712660d8c4c08e69142629946b78af11be620dcaba8af89267106c9828ad0922f2b241bd837f1bca2b1222dc5bd08b523d622d835b15ba23d41ad8add122e176c38e892b872e382248bc35b15ba195c62584f509f2037c3d98ac1072e497c9af89d691eb2a2457047d795a21c8e1ce8595842248cc3be875701ae4c620fecad103fa2b142ca8af50f621ecc3d58ad515822ba4108839d0e46414c946476f8eae3d4a0fec1fd0cd51bc61bf8ac883fb165457a835b15ba2b440fe837f07062b2456087b10d822b520fecad10b2a2bd41ad8add007600f43d58ae911ae23345728af90ede29045238a3f03fa284c6388acd1ade3ad41878af10de237323b7c59515ea1eac574835b15ba217471c86310c8a1ecc56c8ad515824a2c6d284d1111a262238ec7b315811bc62eb8ae08cd719c457e459591a62b422a1d3ff15c10d6e1ad8ae089af3ad456243c7935a083c7e5435b86b62bd41e38ae50c76001457e803d00721b2c30c89d314921eac574803b13ca284c6b78af10eaa57243d887b315aa2b046aa8ac510ba0dec1bf8ad115920134178935f09ae50bc00a81b901f63d3480f8fe120e9116e3d88ad4878f0d6c57a87b115aa1ecc56083a58f362b421adc78527fe19947bc8ad084f31d643ab8cfa84370c04517412b8022376c8c380ed1a06479444d82c506b2446204fc307047e4b041c58d1518b24a9c1a1409d95d6300a04dd3cb178a190c5eb4099a44e2db203cc28d050a052409f854300e101de04780911c3e442203ad05f00e71174600406798c6276444b405584d209ac11c926280a7276482440518d264312008c05300222cd4028809c80a702645808011166a014c1d28b0480a702645808011166a019c5848da90cd6004459a80991602019c5848da90c6201cc58e8dd500a62ce44358893164a1dbc02a89f5083609e4b298b0c80cf02645808011166a496c5888073163a014c59c8dd500222cd459088b3161a019c5318df911aa2c92039c0110fae2cd202ac09b013e25ac6c48d9680a7004422e8b3480a30264580801124b62cd2008c21b164a01e404c8b0100a60154039807500ee014400891c10f562cb411c87b7162a0f1c58e85db09fa0d6c58c864102561b1c8c5435b80a60154039807500ee014400891c10f6e2c543d58b2d04362c941e38b1d09fa0264580864901f1086e029805500e601d403b8051002247043d58b2d0f6e2c5403c809916022c4400c879d14a507662ed80b789fa28e2008cb11016e0264580807905e2235c0088b3d03b248fc59d8441122d004605b821b1632026458088d705e2395c1648b3910d6235c04c8b0105e201e410e801116120d6c91f8a4310821fec59d844f161a0bfc2108ce485931024751421b816e0264580807900220d6c10d89eb10ba2c743218b1514a613f458882f100320b5c32a421b816e02645808079043a0044584835b147e31c458882f111ae395c6ea8f13161a4a24abf40b796222c9403b807500e6015404d8051013e014c16488c1119a2cf459c886b04360f1c58c8b1d2516116c58a8649296e13446d291611282180c55487590eae2c4c34380b70ffa34c46c5445b878e2c7403c821d00222c241ad807700ea01cc02a809b00a2027c029864510ba04ac51f8a490d8e31c44fc8b210e2a1a1c7898b0d1cbe053438e86f087971924268908915ed086e1ad86410d16086c71c42c9964a026458082f108b60f1c58e8079148648fc1648dd316760f2c38d8851221e176a22dc3c7163a02645808079043a0044584835b10720b2442085b90ae62c543c18645040a084442e812b0bb609345828a3f0d8e1e7417b8c711ed101e64998b1500ee01d4039805500a2014c22d892b129e2c7447a8b250ca6026458080f90a0a01e458883a90ea64c1417888d7146e5bac2ca4079925623d45928933162a0d6c03b807500e6015402880531632190c3db885d165228fc98787531a061fec3938dfb00f22aa47ad8b3c925724cc49549c18d5a46e203cc41b013201e45804793913622744238792802f214400b494f92662c5403b807500e60154028805308b624cc58a863d11ea2c941ad8099160201dc03a807300aa0144029885d147e340c3d88b2d0ea64c3c3938dfb0ff62aa459e8f5b083601e247ac3c7163a24cc58a864500222c241ad8099160221740958a3f0d8e340c47a8b2913821ec459685050ea64c3c28187271bf61fec59e8c63161a2c846d9894e938324cc58a88f5165201dc03a807300aa01440298cdb0de123d649988f4878f18ec1e3493392662c424c4c75919f525ce844894092cb4bd4302493381322c04243c2f1090d1c8e108834110a6386c90d44878752415206dc14300e101e69828b1080232c440088b1d00f2036c59283c792d604ae1ad8ada81b704ac04c8b0101b62c543d88b2d0a1624b206dc1c5072219a47c5804d190a264407d903100e205f40bf8c83002a16c484f913c80f3004458e812b01322c0431889650c6e18f45928b19162a36ac8448991211d00460088b2512ca026458083910e462c141e38b3900f22a3c586407986b6121c68c401180e601d4029807700a20154095809916020e447668b130e46) (ReplayFast.packedGroup 6 0x30c485486f10e072334794902717391bc642c8c3121524594659885d147e29246b68d0313f2226c2148c0317f21b9e01b82c51faa2aea2dbc45b010e0e7c33180e5294a00cc23b8e2107ba4a3426686030c0e21443438fe10526422c4c98b9c869b198c23b4339999a2f62149ca631a7e522c91a41ed91ae07b20f9c0110c6e386437341ed873e1c748ce81f30b6e21bc1a686f1245e15c433481c5266a1ce403784730a5a2a7c4e88703026207b44068ebb20f2007c89841ed86720cfc14988c509ee1e5c3ce81ed01ad21be1cf86f1233a07cc2db81c50cd21ce41f7847f086a00543b4c59f106d07ce334928d08ee1c740e2839f0b7a48441a681f30612544a38ec71d2a991cc61dc83bf02ba33ca38ec39f0db61b7c37880148df710cc91d82c708f51bc62de82308dcf480493a447780664db222dc08708b62d0a05cc86b017100ee01d8381010e116e3dc87b3171219ac5c543a5918607144f6954a807700ec043835ba436214c7cd900324f10d3633481c511ae3f64118847f01a61b9c9f081ad0e0500ce90d885501ca00ca01dc087073e00ec3188039169618dc5a6864116a2034e2de8fd90462451a01dc08700762d6c82f834c807700ec04383a5168600e422d89e114c62d3c0438b4b06b60014069886b16b90b0e3af84fd1c161e92069c08716a60b0c3af800516ba034c7c28a5108ee175c7124477806e2d2c53d8b4d226a3fe409586c70d9655345a840d396a62d2c30e87710ed2034c4f89135168a0bfc8a0445b85861d7c0438b5316962d0c69f8b4f000a2d74435845b10f618748f389f1226a32bc5a2445b86b62d2a161c08724ee2d4a01dc03b073e0b0c1a1434d810e2d3a161c0d70192021c1d28b5300762d0c01c8b4b073e0d047c18217055e116c5aa8b4f000a31e45ae8b570e8221c41618a6d20be2d445a68b5b12fe3b4c1a68c8c88b71eac5a943a580760e7c1a083430416084c06b81b72a250d8e29681230a6106de3ab8fe08077021c5a1803907de2d1417f803b251a021c2028b5b07de2d1443783dd168606dc5288d03169e16e4002847316ba1fec63141b7899e2d2c43f86870d162d3c8798b51038a16dc334954f0e6614b436c94288077021c2028b5b07de2d14437928d07ba0e7c01d81b716ad0d6e343868b16a207f60e29380836f49e440685b908e5034e1f0927880772d4c74c874114ae49e44e785c1226a38948b592a7167d00e6043839f01ca4db41a282b31dc22d3a01bc35b15ea2b4401b803b01a600e45648381010e2b0201cc0d3060e00e401b8df100920acc7708ae081a700ec1bd803715a20d6c57a81fd15da2b141c1837f15822b240268313222608fc7ac86f10df500ee01c81fd15da00dc0698add18c21b1c4eb8ae909fa0d6c57a894f15f200ec51f8d0315c200147cb8afd10d6225c3fd888b1305034e0698ae5007628fc6ed835b15ea18ec1b140d3806e00e422d81b70e3a2b0201dc03b1582034c57281b7874a00da069c03b15820d6c57a891710b900ee01b835b15ea00e40fe8aed0f724584574403795aa00dc01d403dac06005201dc03b15d100de56a835b15ea07f45768037007a1d4c8ac877b095628dc5728645036e3d3c4ed80d30b46449428f8e0313662b746ed836281a70d6c57a8ae50c8a00e40fe8aed0ea61dec265915911f62b4406988371076288c178847700e2085490d9254836f2b541ad8af5146e2b943228a2f007207f457687530ef6132c8ac88fb012244940698ad10072276c3988ac1041e01c40db813c81a707f4576803922b207bc47d894f15f22b441ad8af5251a4a242398ac5159a205406981871482260442e4a3783fa2bb451780390ea61dec265915911f62b5456888c9146e01c44ed80e901ba4ab24edc20513b504f606e813d030528de56888d700720bbc159916706d528be01c81fd15da456456a8a2324d22b82511c20f13b71cc456049d7807207f48b08aec9313106c7ad491786b62bd40fe8aed0c76245a4c1c7b91581253e5688e5d0071245e56e86450a862b52398c35b0f7a2bd238ec35b15ea1ee457446f18ebe3162338c4fd072231248868eb70e61135e1788a9a80731bc45688ad903fa2bb438e8ac1147e376c48b854315aa00ec5748c7107523b3401c403b86b61edc57a4039807219c457e803b15923d9c566871d1582253c80084d68de31c745608ad906b62bd43788ad50c8621743db8ae915a226060fe8aed0ea60d6c57a896b15920dfc6aa8ac492d71d4c11f8d990a1647624a7c71d158219c457e835b15ea00ec01c8f6706fe2b348008ac48de307f4576871d15822b641ad8af50a86013456e89eb15a2021c1788ac51caa1bc238ecad103fa2bb4127835b15ea1ef456a87b915d219ac562871d0ea6253c75a88f52006037a4a7c1fd15da0d6c57a87b915d21d4c3de8ad515b2260c4e98917126713f40ec910f0f49245e1ad8af515ba18dc66948f59f7e1f5e7a792b28cd71d4c7cd866a8e3b07f4576875306b62bd41c0838315922b1456883070cd73f842c0d3e52a25150e27e865701f1116e2c08ae086c700e401e86190d9619aa1add67715a107f61b181fd06b62b743c28a5f0a850d8e57a866b11ea2b241b18ae508b60dfc1c08ac515a22b0404387232da1116e38e803b0f562ba447a8ac90072116c50587d71589116e01e803b0f56))))) (q (q (q (ReplayFast.packedGroup 6 0xabc15581a308f60d6c1ec93e082c7042c8c5801a8217006c01d80b10cae021c1cf84fd09ea13e40b181e1037e01c4314810b2b7a081c1a441e1873e07820b1c39f0dfe18940dc81ad026211ec070933e81630e7c05886f5087e058c0df807105c2230423e41638dea10fc1cf88c108fd02d66a582168163195c313871b09f200f201dc01b0cae265c00280b501624a340f6822d0bae4c8422d803b073e0a1c00a86fb03ee058c17a8fff0c561b1c07582e908f6106c1af8e69130a2994525889b03e221720b1c39f016a02c4946801b0cae265c0f6822d04fe058c14380150df6175c990808702a60ba423d82d9053a0b0e9488070853b01ac749957d11e21a0c7c684a7254249e2143c5d70cae1bac313427f803602c49468087073e0c2c91982c324f108b607e86ef0c5907b600d8657010e0e7c0f640b1816a02c20f6c4fd09ea078693c923302c7035cade81308163021c00d85d70162054e32b8e2509fa29b4315875f2b7902c62dc801b0cae021c1cf80b10262054c29684f5229e49e20a9c087099e49e2058d27900de3f8426780330f0502060088037131e0bfc63189930842440c8f889470b12435c04080b30162259c4e68971077e0a748d240b5932e006c043815309fa13d405a801b09ea486c1cf93e30372006c27c801505d213d490d839f0b720d0c23a884082a7054c2eb865702c616e429a8113822618aa0b1c1bf0bae195c990839f251a1b1403881630692081c31581131d2256f4848853282c7175c32b810b0c55054e0dc85d702c607847cb80150b66054a0f0c30907de0e7c21994e3247609f41458287232a0d0c0a785b9023a3b7c992416386120fbc27a84f9002a10cca71923b050e053a0a9c6570c5a044c29a40d1ab7a18a205ac0d7246649e201cd12116a100ce0f080d70eae085a00dc9970076116c05a8033000a021c1cf831b10b207b46188cb310ba006c13f8039083610fc2208015173a00dc008857b10b230c442e8a4913f228fc6ed8c71082a143417f90a506be087493892531e3a267c0768153121e2714068805b02c60ef2068c011006e243c48d80d10671054e111822d16a900e6002827f07ba230452489f919662164618847f08fa06c40dc82e9002a206c45786c71179006e4608005073e0fbc1848d35086e00e47f781b902a6006c180c0d7068509fe5208d3f1966300c575887e83db0e7c1d2403987de37a2019c005073e198c07294a500660d1423b8e21251a1334301860710a215c4b428d0101ca0e7c33180331c4211dc94684cd0c0603a4905860710a20d14a5285712d0a1ab434385c107ba00e410d8a411a7e07b417f83c28437216442e87b9186907b669f89cd10fe3bba05ac5b7016a198c770840108ed02d600880370b6e07b422d803b010e0e7c2868859186202d413f885d148228fc5248d0d1a0631c44fc83bb270e107ca4695e11fa6086c8f88e9706022f6c5f286cb1fda1a443478801154e1e72180c011006e340c63891f11fa6376c90491e50b8638643a7874711da244c4d8871d11c5086eaf0948d270e376c6818859186221346ae830117b6086c6074301909a1b2c6cb83590c29086e008803706060c044268fd310b230c418d8e190d161a5410d842706b2243c62d861712360344244421b802200dc181884d10b230c4043831b1132200c553900f123619ac068821b0be1107e9c388591862217452489f9147e290469f8d6d0dce123c17f856107870f741f7887f17510eee42c8c3110ba29244fc8a411a7e35b451f850d07860f7494683ef0a8a4e2c1dd86e710fe123c17f8ba887774e2c42e8a41131e1a1ca3c82ff08423ca41dd86c702721a021e1c8591862217452489f9147e340c6b6850d0de20f0c5eb8bdb17ca1b9c3658df910d6226ca3c841b0612327c85d955507aa107c0a7862309822b0a1e1c0370022143442c8c3110ba29244fc8a3f1bb631c46818561291a170c25d884710d60f149c593630d121a341e1901d0e72243c3cec3b52ab51ce61848c9f0af63f2400a81b10df512ee286885918621bc42b084bb01920d0c1a48309116a486a25dc859291a30c442e8a3f23ca340c7e98a411a1a38642e18ddb0a1a17c4255856509760bd417f9479193e1ce4369821a8e730adc21382c5002a2264363854b0ff6330420f421b802200dc18183011226316c10d8489095e593225dc011006e217451f91e51a063f4c5208d0d1c32170c6ed8c7123e24824246890f11da316c4d189b10976466439f871d81da45ea378c8591862217452489f91ada28fc34386e70ac321745208d0d18fe123c422938b199a0c24785448f806e004442e8a3f18e2340c5208d3f1a1a251c8f8848f17d6303c54e91e525a221fc43d860d2685123e008803710ba28fc6818c7123e2251c52489f91482155c487891318b6268c493848f152a2d345fa82a10ac2171c8c080f32429158668685ed0eda12342b384ba891f004401b885d147e340c63891f1128e29244fc8557121e268c5208d0d241245242e18e191d821b2c2478561025612ea373cd0317ae2f6c5f283c30d9621ac373427fa0be16da05ac0870a1a417c0088bf717ce304455a88591862495c617885d1e6e09fc05a8a41147e29246148d0d1a7e376c4fc8a8520d6183437182a70ace31ec86789c7077916de0f6845b007642a42db8c0510b2) (ReplayFast.packedGroup 6 0x24163ae8a5c920721541e448e781d2173c1228016918b57446e98d130b7d17de2fb80e89017134c3c148078eaa1f923b2cbc50f6a2fba2fbc2390bed0da606f8369018d1c0641d82af0ef919462e780e5071a193466744a199564dd2226c44d0941192e7bf87808c071ecc5a445259c063d3c8378014894f038c0c144898cc6181a20ccb6514ea2e5a10dc30f043600521ccc37f05ee20144038a5714a239a46b68d0310ba4cb43c687870c760d1450589cf124e02cc079412787f2538a087c16b091102f62e8808f029a028400f8419017a0c247be81ad0d0a129c42b40bd8142174405e86a500b2150494340bd8832043c050801f11ce053404785d1000a02f409386c7035a4c0c7be88530c060e645318d3f0a4a202c2ff4525a70e1a1c0f58bbe87330014756938728fe335c1cc85248c07199405e4525849234a2093c08f029a106405e8127021e41f447380a1003e174472f8685192e1a1c2538f51177e00149c381eb14a2340c0f080051d5a51fc1cc91e0824f17447cb8c970c9502f620c814d011e174405e8f97024d106605085d10a9a1d8402c940324d102f6050801f029a023c05e830f043711147be40bd800a4e1c087907d11ce028400f814d011e17449d18bbd08323df420d81ad27b6397c64b8687177e02f40f58a571ada217410d8d3d26fe09043804419800a41f4473810f014206142e881e1177e2ef49d19387017a2f049d1938719ae51fc5dd87fb16c60eb49bf885d148234fc5da8a8b040d0eb64299012817b29945318d6d1a7e21740f5863126fe1a1c05e410f8372043a08dcc2516e60dfc5c6410f886a05341d68e5f0d46539ca9782a9120602442e886851f1a0fc40d7847b0236043c30143ad920610d432880a1003e05342e881a1075a016440585410c0a17fc20c928929ce0aa4092847a875b0014050801f12064c0c0d08435029a023c7be885311ce41f42e886a524d21a8c33983f129ce0aa47c7847b0a4a0eb47a692128a4b4e1c34385f910be12a43b28a5d0a4a231441d47658c620dec1d4941110ba290469f81eb24690eb60d0847b03560eb446987a509ee0ea43b243ad8122001446283ad107616fc802918c920710d4050814d0ba2153402c91ab24d223f614294e683d7187443d40a1829a07aca978317237602840d485d1057223b606c80c683d7028418b85d1035a06aca8288eb00b102862e88317012202840d6814d07b639d40f5885691d330ac74c8c1691cf17444738f2111d123ae0a683d523761514a538faf00e1106600f808f0ba249a414880590c0a47a42a083ff02fa4a2420c48e9960e481c73a48e7835a174447488e7029a06b4a9781a90ba2132c18b8dbb018d23a60a681ad1cbe17442fe88e781221dec36987570141238e2ef814f0d05237e116889a915f230421e88ae91b7040c06348bd8fe61fc413f48b59e724d62445d0b116b258ac5c7486f8416454a432c28300e11e763698bfa8e730e9413f412b867209fa01bc0370255004600888fc8e5b0044907471d8022433a011c0370022008a38dc03700221cb220ec0370022107237dc0370022266a01fc037007d1bc60088b2e8dcf004473c46d7802200dc7a44009806e004400446bb806e004443244e7806e0044273433d802200dc19e40978022025a1efc03700220f7a356c0111785169e00885a68d2f00dc473468d806e43421f6c01107d918ae00880370dad189600880371cc9188e01b8011154d18860088ebe8c2f004493a45d9802249ca2dbc03700222cca2c4c0112101158601b91808aa700dc89d4533806e00448a8452f806e004489f44bb806e004458f448f802200dc876448980221a5a23bc0370022286a1dac0370769116e01b8904883f00dc00890d6878700dc474400d806e00321ddc03711bd0ec601b88e2874b00dc46d435b806e004462d4345806e00444894339802200dc4874303806e00444764301806e004448442e1802223aa14ec0111215017e008805e852700444834287802231ea13fc011120508b601b90c8844300441104207802200dc82e41f1802232b20f6d1a90fc907865da8cd5176106de77a8c988347139431a8ddc82c75acc1d841138f6e2f4a086d1c923a9034ea268ba680771d743af8102803700ec00d839f0163195c069403b81624a34043801b2642265c01d83ef021a133c35d86570b721b4c7f0852d0af21d5c27c8552821b0f74659865724f213f41f081531a02214477d8d8d05261fec7a780fd0c5a1b1c44b908a8163006c1cf8113016213d40d140b5837203f409a40b1873e044c1a480b50162006c32b862b021a058c0d1d21b0681058e260852f0ada4182089c0b100de021c1cf8113042e06dc08ed21b0601044e05a830b2ce1042e0dc80fd026102d601d801b2642021c1cf88550bb60d041a1820b016a042a01ec8c1196200f2085c1db021649e427e92e88217195c07e862d09fa49e205ac5db03b621440858113016a06b423f847b1062363493c4113abf61bd2085c6210bb2195c08e8c72816b1bfca5992788163006c1cf80b110aa176c1a082072a2502c601d801b0cae02c40858163016a06e437f8113213d02d6085801b0cae18ac0b1810b003600ec058899726421aec32b8087073e03f437f909f0b2204342968349034601c405a818324661314a3d41a3873e0d2401d808700d6)) (q (ReplayFast.packedGroup 6 0x7f40e2839317d205c45e34add97fa29046bc8d3f180a0bdc56e8ae107d20cb4152902c95c32ecc570821d078230043d98b4f17661ec42438bc695c32a641e08c01180a21dc8b287b3169e28fc6818c7105ee47c49968a411a7e3dd45058ae1137e1ec45fc879b178d2b862f0833906b60c0413f880f12524b448ba80f295bb0f046008bb317fa49ac51f8d0307823004602887722ca31c499682f723e218dc320802308364c145fc4adb8f622f1a56cc3c11802190c56bc01b178d0666077835f0332457a56ac85d147e21ac6ae92d102552b461d480d502592b1656283d6959b3d3c9834ac99e9e4c3a562ca3305212b061b78c5895771d4c27e85db020e04142628e7d0951099602682652bf208e400a80d913a12ae652489f91502155c37d49f78d4a27dc18b906c95670bc44068fdb011a0eb426d4aaf85e211f4695923f033e3d3a556d21b15e527de3528ab68c2f1f24064894888b721ac4fb8a5714ca3f54386887b10fe116c2b1861695570c1c64842418cc6090245fd3031ee20de2407ca9917b21a4c14340ab90ee459483b88bf101e02aa496c43112592aa63db8bfa954f1d643ab80d0953f0bbc7c74a9b85ee3742134c269285e0052547d2b7151324ac2ed4a81949227e451f8d03258529de1c485bb0b6a4d7c9a34a7385e255fa537c6492689288610789ac91671a3c74d466191663a9c5a38021175e19845dc87af04822eda459d0d9115b008492d8bae84bb58fc12e47f98ebe1d7406b8b3e8dc306ec07d81348a3b00542da86e12a150e8600e95bc804305b4456802080e72a0437a40218ff2354c3fc8a6f0bc201cc9ff88b307424bfc0c3851d00411fe62f08a6f00e622cc97f93ff1d5a1a2c1d0818714421fe4b3981e094df59dc5da4a3d88ba182a517c7bb168d258e1d88962944722cc1e04a1782920f52010d3ff1eca00824f8c62304fd20f66bd83392ab120960a180c68c1759dc5df4499a7d648e2167c2cf0c150e5628090f886171d5c24c877a82f70c2c783411782f6078441e8893022d05eea2f83c124b6001475685d103c227c40c392ff02f60df49aa8a170f76564a1bec753236905ee4f88099000a061c97f839513b20df417b817b0ba23ab45118a3d0d8e4d843fe822719ca106c3d79355160e20948de911a904b214c517439583c20e5467081e082f70784363882502f63ab208bd0a9022e22cc97f83a12c7905ee0bd92ff11260784671963c82f7224c85481e10d8e22cc4698a1702f51fb63ad8fb10a9a1fb454994f292c325841ad4a5f819a033c39c4a378f221fa2517c757029e55b24f8cb5113e22d32511cc0b17e227c6365883d915a3ab20bdc0bd0ba243f415c91a9050a55f479187e902f61e4441e48ad800a0f02454c8ad1152206c67f485988821bca303c39f2dc1162e06c95bd0265045607181148a570e44189823f25b50286050885913e218ec3188c3b1862090451141558d6e3f2c35283ff02aa33b2120c4d11a363692050c85913e218ec6188c3b0c62028412084cd00e242645fc441190a21802120c9f10c7618c461d885918622d44295804d0142090208ac3a90229090630380e300e2075e2dc8536833b0934adc88130fcd02864f8863b16a22fe4037852b10b230ec0268c310c62174412080a1213e3fda050c63118762164618852b00de09040eb85d1033a43a42a682ed0b16036410095812b0e5abc0508410848317444b98a2f21d215447c6849f048128be0268611213e3ef433e41d78c6230ec42c8c310a5625cc0268a2f0ba256340eb84c301b228dc7de90e9213e19f251bc763050645b444395071aea20bc9204a2f93e218ec5fc452b90b227c431d8c31145e28dc61d804d0c6214ac525ca1b01e914ae4f8863b146e30ec4c8852a94731eac6044a3793e218ec5da4a2fa4d22fe20cec9f10c7621646188c3b0c6228bc5a8804d0746021c0ce8906945f2164618863113e218ec5178c4317f128be4f8863b10b230ec61884d114471ee460349f190b230c461d863113e11c2602683a3033b1c240ce49f193e22fb487789f117da288c3d58bee9447013450d80f51761286e27d85b30a6927c694584d104f2369249ec0fb18a509a6026839713e201c430884c304d208dca12893c84d3099c157826893e313342d6853693db1b1c8538bd91c8e2e1242dc7ab17f51c2e3438f368cb32d3c1e090b7180115ae1e090c0815702ac8b243c18cb227b41e08b4f17f61eec7178bc6878315ac5fc89ed169e19645fd87bb078115ae5d9807317b2285c4f68b4f0cb2216a039c85900e627c45f486330e0a178420a8c031bfe32cc756856b170a19645fd8bb3007e1c2c7d68ece93e32ecc4f686591a1e29ba2b5c65917f627b45a7856b227127b64f691dc8cb319644f6c8d31765276e26e8d1e90c32afc78b43c187822f1a32cc9db17fa218432c8da693b7432c5e387b523ba2d3a22fc45f062d275e049808f0b2527460dd8f63025d271e3a98c890ef927162048f9c936710249ab49a39b1a318466e88171c51266e048808f0a12007c1264985835a3caa4c1c0df020a48e24c0c9b904fd25fe06f837884a3173c1284049860e01224a7c3a32629245e0728e81241603a23f6c8210fd9244e049808f26f5243e7b180c69217024c42b92132c75242630284d32519241e07283a30cc60134ad292670265) (ReplayFast.packedGroup 6 0x2e14188824518b12aa61e08aed180107a660283c1180207a44578aa9170a2b846018aeb15db0e041bf8bb3169e2dac20282030c0d2bae60281e9115e2aa45c283c120f62e746008ae510ba28fc518c04b17f21d8c6818df9251628c442b4ae58782300460287fb19fa318a570c7850f8621ac37e907b17392aa60f488af0ec6007c1888455048a03ac1b8837b15ca300c5708b9d20fe0a345544ae58782300402589ff0b824a2c4f4914a95c30dec1e08c0110ba2904001838d16d522be0258bf90782300432280a118c22f1a37ec2ff084200b41e08c0100962fe4794885d0da228fc6818c71087b47c431241e980961be4602876303d21bfc2cf859b29661f9c75c8239059d07a62e786c7078230040258bf9034e06aca53845519ba2e745c28bc70c8a1edc5fd86fd16d60a94794407380e62e7474f8bb280e70f04600804b115e01cc0508ae1180600b442e8a4103d22dac5d98307087a3d641664ae1976610f456cc8b71a8d22be40a88af17652aa699e92ca95132a2494149c58e4a4562473c75311ce3d424c0cbd915c22d3a025c04b176513ae1c584ea92d71ef45a7471f90721c7c41d493d943a1f6a414c3c118021eac3db8bfd261a2f1a152c3c118020dfc1c18b85054a2d3a3eac393061e426a2a7d5510a9d0a9611f91d681b70b64055c1ad0b3e0052025c8d700962f1caa583c1180229c460180db00962f1c3cd8b4f0f662ff440a8c050f722fec3ea8687015616f446b87fb0d8e39ac44b8d0505491f5602581fd178d012e1e08c0100962aa226bc8d7209a2712025c8d701b61fec1e08c0100962dac3de87b1169e2ff4178881509ae3d3c4208c05180606f42278b9d0006298c82b841b1ab11ad61788e568a930bdc8f8453f8b7a20da21fcff90c460d6c44b8899057a156a06dc0db0b7a2f1c21f83c118021ef49828b4e81b7235c41b407985160a1403c80150a7e152406d458385160a141e08c01030a4cb400a8b850a7e152406d95308ab71f4c3ea874d0ab6160c4c0853a887f0f04600804b16d610fc1bf8383170a2d3c9af82f10b6a4e1221fc41b00962dac38283c1180210fc60286b51806459441485b50b7a4d7c4618bc7170a2e747d0800312fa2904531932d23e2217431e80229053235c414883e918710cc820443f9052110421f8015118616d441f482983360f0460082f10b7a08961128b4e88d3000c9d4419b88d220da025c3c1180220a45a7912d0336012c602482983363014414804b17f920a63cd892c88fb0f043d88c00833711f45c28a770712235c1e08c0110522d3c3de87b30f722f1c5fe8bfb0ea63f840cd8acd08764d1a414c3c118020bc4414894d17fa1c8c42d447d92d600b41e08c01069611f45328d6d10ba2b645ec8ae1127a2d3a570c3c118021ef43d987b9178e2ff48b08bfa88fb0d2c46b896b01562b943fd889918c6106c5ce83ef15c20bc41ce847c95c30f045708c0095d3050c5624ae586960f04600882905e22b865a787bd15ad20a646b88388097230c0258f352c2a20a400a496ba33a300a2b5c56b169d253e3918b4e8cb30f04600802d10ba35b443b8a9917f232cc22d42cd859a196249ec0e511e621549568401129d24c60e2865f13823c249469585069a3582483c7b7178d00b61e08c01120e2d3c85b8907176600b4166cb4f07820b346004907805a0dec483859517f50c661088318920f00b41e08c010f6e2f1c0438bb2917f272c1de4709810e09a63318709120d00b61e08c0116d60e0c1bf8b4f005a2e145d988bf022b198c08a89310cc609a2498c1b9127922fe1e08b85176630045e3892d117e2ff2496c3c115b6300245fc7b712d62fea3cec41b260900b61e08c0106fe2e141c18b4f176600b41e08c0103162ff43d886c1178d00b65ec83c118020dfc5c28383169e2ecc5f48415117e2fe43ce8bfd15462e74001870714c61cf40168d992cea301245fc3c118020dfc5c28383169e24c45d9481b85e2101a3cec41517d22f641e08c0106fe2e141c18b4f176621dc5fc8cb30f3a2ffc68087471036295c532887f2d4e0f7460282f111824b4a3cec3c118020dfc43b87c30f3a375c8b2479d87822fe46008be9117e3d5476787ab09561e7245fc7c3078230041bf8a5714ca21fc194831d240627544d087871bae3e1c602481b9eaa273c18f9202859b1ef43d98bc70cd62ff2152c3c118022fa44208837054a20545fe87b3169e0bc45d942a5908220dc166859f002a06840d686c70ff6301457f83dd17660f0460082f108fe2d3c1bd89eb0f7a0a945ec480f8ac60a1a19bc80f0e0a0cd419b8b22901f074c5d94335888e0c3c40d91f709de069c45f42a584822f1a0b8c32d1d320bdc5ff8b85078230043dc87ab169e3d945fe40ab81562baa084ca4100062e742f083dd176610c4084919b1d1504265d98a4100062e741e08c0122ea0422078cb8502e229040018b9d1af24ad4078887902132a5c43b9165078230046028a411a7e3dd46868a3f15322fa4084932725a23a3c1498323134212343a583b081e329046bc92b5170a05c443b9165180a34fc7ba8a3f1bb6340c2f08a9910fe0cd41968e8b0d26203c06485e505f6249489b8a5f17d213a47fc80f082e329040018b9d10ee45941e08c01180a34fc51f8ddb1af217841f4902d10fe0a943438e8b066a03242f29137125a))) (q (q (ReplayFast.packedGroup 6 0x176c648409d87ea00f45fe83c118020b345b5809d0212141428180f0821340242ed837f0eb6189c317863101d6217451f8c71249a282a078d009062e0f541e9814905163e9a04ec75b11862084282879e807b00f46018abd0782300442d892d013a00f460188b7078230043d98b4f05e232ec7a58408813b027401e8c03059a2e743c2804b030e11f45e38ffb119a0bc435e923f26d23d2c16c840900e2491c448409d807a3974601403d859a2dac0258bf90782300443b802d007a2e7404e82f900060f8c34c8a4117b20cdc0f186310c8a02843d58687178e173c30b8bfa807b0f04600885b007a0f040788bd90212078c51f8d03180207c456d433585821bea195c1e90eaa1b4c26584d3062e153c0a190da86231df441d82f1042909e63f28791107507c6602804b09a21b4c4ab8bff215240320f1c3c100962fe460083370c8a028431d87ab178e29bc5fd4109807a03c45ec83c100962fe4600868702121b1c85489e903c60cdc31886450f5618a45e38bfb160e330cade41e3807a30140258bf90d0e042436786d110ee45940788bd9078230041668b6b1532290451f8d3f1a06412c43d87ab17f6078c5c28659067222f41888bfe83c703c45ec804b007a1a1c08481e32151042643b803d22ca30140788bd90766012c1668b6b17f204245c28431061e07c451f8d03113609e41628ab884f3012c1e08c01152e02820f8c3c10096300419b84bd0141042643b9165180a0f040258bf9180204242e781f1208a29943d887ab1ada2f1c5fd89ed0c9209e20f8c3c1009600b45fc8c01153207c4322832b178d09e6268827886570f04600824110b507c642e8a41147e29246b68d3f1a0627e47ea887b10fe26fc162870d07d2203c1ad410990ee459460283c1009600b46008bf915322fa4050833b1fda2174214842707322014524835b209621ec43f89f907d2203c386403d8782012c0168c01059a2dac5fc8a99007a2fa4050885d148228fc5248d3f18e227e408482f70656211482581f1066a1a1c43d887f1d661c341f486dd0ac61c720f8c5cb0b921b24366860f03e2282a19ac32b0b820f0460080f117b21ec41e08c01178e198c4a0885a86570b345b5810905ee0f040258c01005a00f4050885d148223dc7578bfe821300f4460804b170a375c0e98b230f860cd2078c3c1009600b443b8c01059a2dac5fc8a990c8238e43458a41147e29246868d3f1af2450c6ed89f90d7203c4084884522ca340443685ef1bae00f421b89110b6e2fa4363832d133e3acc1f4871c821303c41e08c0100962fe41668b6b005a38e45208d0d0d1634fc35c86410bc21e1454c887f07d21bf420a803d15ba04245c240f187823004016804b17f238e452489f9148234fc686868b0c8221dc1668b6b0e9221ec43f85670bea4c9c195803d07823004016804b17f238e43208785059a2dac56e80f08e9321148b28d010bda10dc48886c721051bf668689cd0bde1d2c3a48a5e8d73211c114887e859b0b3440f4659884e3c02166c6b917fe203416696c711823cec9498fa6859b1ae45ff875b0f0a265c60183c1180200b4166893910ba28fc6818b850636012c60291650dfa2e7418488a92152196485d8af291531ae45ff82cd170a265c6018c050f0a24e48b286fd173a0f84406875b20ca1f9c3f2828d2636092483887a8859b207c35c8bff1eca0b3235cc997103e0f04600804b115202845f487c317f2300c680802d10ba28fc68186b900e630146cb841b25820b324a7c7f307ca3f7a225c62318c500f6460803d08961bd201ec8c1243e00f2454c8a906961ae61e08c0100362f1c3de87b70d7124e60258bf9078230043228ad691a313f45e348a9970a22a4468881f071214142818245048e4afc020935091a3207c4548b850782300475b823f048e176c5a787bd0f722f1c5fd8acd15763e6469748a9970a0c1c30392e726be207c2828dbe903f0f046008bfd0f561ecc35cc94f17f5181e1c4830706e10f2620d83c118020de40098d2f061e2d3c5b5927d17390cde1e08c01005a21720e4cbb30c0e072436388c1029622a45fe41c98c0e0f04600804b0b9e028440f8c03005a217452081e91a024a2c2e08bff03922fe454c83c916d623445ce86b9066e2e1235cc85d147e376c30a8d6d1faa29244fc8c71148235e469f899f01da0bdc4d08e971a660eec1ef893923450f261e08c0110aa0f24072839f169e482c85b46078782300402585cf0142207c601802d10ba28fc6ed8d03148234fc6b681e91a024a2c2e0885117fe2fe454c8c0513d23fb4b538ff917663f5430987fb040e2ff431184dd16d622f43d4902d03b60f7430341558d7205524f6c02d00962fe41e08c0110ba19143d58bc71b4a2fea19dc02d00962fe41e08c0117d202846b141e983d22ff41e08c010676216a40fce5d17650cee0f48bfd07823004188c7b1296e2f1a0f4c1e9103e1d8c19d87e683d31e143b187c30bc2007c0258bf90782300460281e908360c446019165005a27fc42e8a3f1a06226c4f48fb1173a1bf44f6431183d21d8c18889ff90ce22ba188c1e908360f04600804b17f230143b1801f0622217451f8d0318e2376c4ff8b8515523ec45ce8ae514612aa62e0928b13d2184c6cb889d09ba211c70049ff803e27fc2e0928b13d2184c44e84dd0ff63ae2188c37b1552) (ReplayFast.packedGroup 6 0xf040258c01005a00f45fe807303e221745208003173a02748b28c050eb620343f28a3f1a0631c40b08cb303d21f9c2c1807920ca21e45fc81091a7e412c3e18a4913f235e454c8293053a0a1c3968953133a04641ad86250af635fc20d842b1f4e06c40b881af03f207d4075822f141504661668b6b0026300c1e0804b180200b401e8bfd00e607c442e8a4100062e7404e9165180a28fc68182c5023242a20b0c109007a2ff403982cd16d6004c60183c10096300401681f110ba29040018b9d013a20345fc8d3f22ca412c602875b149227e451f8c711a062a64540887b10fe155c15383dd0fca1f9c143828d06b601e497085491709042601e8bfd101a1d6c2aa8160813b10dc98e40738782012c0098c03005a00f45fe82cd16d6300404e8109180a1bdc05080728213042404e81ad0d8e012c0098c03007a2ff41668b6b11261be40d08b9d0006015c5318e230f9d068602588930df2004c8b1809d0356061436383c1180600b401e8bfd059a2dac5fc8c01153206845ff81cb066e38e411189808397290451f8d3f1a06081c44b41a1821200f45fe8753013a06b40d382cd294e0cac40683e10fca4f2498d94f70f0504265fd809d01220f0401e8bfd18021ee43db8b4f01ea2f1a04ec3c1007a2ff4600809d02120cec5fd41098096042437f803d17fa1d4c4414109807a2ff404e83c118021bd441581092d02363c1124109807a2ff404e86f510560f046008bfb0f722d3c11e8828813b0f040258013180600b401e8bfd18020b345b580a10df201ce42e8a4100063a7c5ce4013807a2ff4009807317d20424602809d078230041668b6b0342072c0d681ab054a087c7118b850e06088e0258bf907823004318864511a2283210fc0130342072c01e8bfd00e62fa408482cd0096061c5ce83f523d2078e55f9158839700f45fe8753002601cc5f481090096220c37f41a1807a2ff4009807317d204241e08c0100962fec46681a10dfe430c1788cbc8343233400981ad034235642b5411987c2241a084d21d0de901ce009803d17fa012c30486f9116e01cc20d8d4680e70f0460082cd16d6012c5fc863b007a2ff400986090df201cc5c2837f10ba28fc6388a4105ee2a64742835d01de03b410e81090446087c08c84370882164c2bd859b29660d6c46e873d077619b48c74119809600f45fe80130c122b6437c4109807a2ff402580130c121be403982cd16d62e141e08c0117f218ec1bf885d147e31c474280ed01de0bdc1ae8ddb1482263c6bc88b715322d3c1d48109115640fc8fb8bff03720b941ee83f503962e7433684b509cd042601e8bfd0096182437c8073170a0f0460082cd16d62fe431d837f10ba28fc63882f706ba087422080db1b9e164a009c09d007a2ff41e08c01059a2dac0258bf903e20424602811917d2078c1cc8383169e2a8c11f90ad0792004c285935f17f649c44834013847e3d640098c6501d6276a1e4c41514ca378401e8bfd047e106c1e48f5901d640946324415807a2ff455190ad00962fe41e08c011ffa365c3fd841b1c923d645fd8313120d0e660f1834b02322fa401e8bfd021230140f8809d078230041668b6b00962fe442e8a3f1a06376c1cc8847109a0be46cb82c51ff2357437d4399873239745ec43998782300401e8bfd03e2217451f8d0302322fa40848c05013a37b426e839917fe186c90488970e821fec87c8bfa8733078c01e8bfd02120b34025875b1eca20343f281871d721f9c5ce8079149d078e0f18b8485471c7438941e3807a2ff40848c0503e20f0460082cd16d60dfc04e8702823300f45fe8109180a07c404e83c118020a8c08c8703170904661e08c01059a00f45fe8109180a02740258119169e061c5ce8431061e328455f9159216d04661e08c01007a2ff40f882a310ba28fc6818aa3072208fc856889b03c6106c1e481191c0d027601e8bfd00961b1c08490a9013a0a8e01e8bfd059a2dac1e08c0106f60dfc1c18b85169e08fc07f8e0925fa176c966862e83c700f45fe8391047e348204ece5d059a00f45fe86c7009604248548bf9180a1b3c368809d17fe186c0f1839917f60a8c5c28e23030e2af45ce42a397b20f0460082cd16d600f45fe86c703e2217451f8c711a0629046bc8d0d00962fe436786d115320bdc8f8835b068a249c20a88490e9e1d34b5a85330776033495a82a3065d10564dd82cd16d60bdc5ec8a1d00962fe436786d10d962a6451489cd0b8a1584079835f1416225475e43998782300401e8bfd06771ee45a787b70a862f1a0f1c61b17fe0f0460082cd16d600f45fe81f110ba28fc6388d031482263c602804b083622643fd880306b60d14497895303c6141487c8bfb0e820cec5c2843123a228ea19dca3f18e2290417b8e85139a03ac6e241e3883600f41e08c01059a2dac025935f11862e147758b9d1d0a0d7402b8731049e46ba084c8b7243a3644224409d8d8e00f45fe804b013a0cec854409d8d8e00f45fe82cd16d6012c19d8c05013a04245c28b9d03c6015a19dc8b71e3102761668b6b05ee00f45fe87c30782300436381f110ba28fc6388d0300962fe4602809d0da22e748568421087907c60258bf90782300432088af17b1078e3ad823f1fd24d7c7ac801301be041c96592e4821300f45fe804b17f2429c36383f5013a2e14218830f2012)) (q (ReplayFast.packedGroup 6 0x562c5bb828b0ae21a143638f97284a2fd45c8837f22bd0b463b0854d1a4a102c0d594c680b300140fb83cd022e01641d34117a4d2045c35188fc80b300840648687000a07dc4228c2b17ca0b442f78ccd1a9a34344618a4118ce01621d3c5df000a07dc1d583cd0d0e2f9400281f70ec2153469283a7288e3e5c20a8bf4874f00140fb840b118634941d383db05163e5a20ac02118560c24187831716ee2e44692837f0d8e37b479b84dd19510e9e01083cd0bbe2fd45f2800503ee211461580c70ec2153469286c70816230c1ea8c671c3a0e9c25489d309ba292402c8dec881700141cc42d1800a07dc0bf83d10ec2349400e8c671186036c36d82d087a300845f28c2b17ea03249018d0d148257ac4228ccd01ae01660108c2b16ee44ac1bf80f700b22e421e6c5df000a07dc34185450a9a0c5c6529289177d0eae18b80c6874f177c36386730c261374561845f018d0e66617936f22ca177c2a586850b36572460c802118563e04a1b40598042210c0fb916500b246a41cc801518563d9461095c91b2501660108f6518420c3c615808f088a02f40a6922917ca0f54a5391bb0d8e1b7c0d58f970bbe02844758faf17ea016403885770aea0e9c6f685a506f627941bb90eb142608743f287fb0f290e9e2ef84dd2a4a2b0c29685310246031a1ccc28b0886534a1bec81d002902960108bbd0f662d1ca17804d083619a432b86630c6202941be8b95088e2f042d98bb503c22ec45d783a709ba1e2c298889d095629947aa839928cd0e9e5e08ce7002657247a3439989ba1e2c298889d0956133c53283ff1eaa223c3438fc086fb50bc1d9833b08ad046632b8bb10cc62ebc2e18669176a07841cb8119177216545b1809106fa106c226844517822e544398ce70f161e2487f437d872e0dbe1b784c51ebd0dbe875877a82db013408c8a8f285e05b41be823706de1d4409a90eb012206d492085b914f90dbe07d836e86fb0134133837723ae08141b7c0a51fce50920b6d42f009a583405287510b6618441b78535092e099c1029424823308fc1898753265d02563d587b116de04645b2402186fa004c0b688d5000a3ab41cc845d0c1600845b3816d19c205b404a92ff0756015a0b6c33b012a4bfc1be816d030e1174456860a8733496c0b6833b07320df61d3837c87931a9400943c190a61fe21ccc09525350626532871b1f0d025622e860b012a10bc0c44095812a198451e437da572004a1b4c1dd11490cae4b08276859f0cec15241d58eca2d320c4c02121f502fe3538012812b02540098a230ba20df204aca2300261efc0ea8a23059e0da405f80bd0ba202543ae8d9b1cfa29745db8a2f175902560ea82cf017e0cac5118ef710be02f404a81890ba252d41cc80151e9e117418b814f23be3ba467d8c4d2022419c9158ed48733024c48588530eba053c75540bf944602f47a788d31072288c67080bd0ba20b3c0ea82e905de118c2368ceb146a49a405f8dbe86d3280c511432ba8be288a167d25b1445062640a88b9031220da04ac09514450ae6167930b07ad025603e82b906560c4404a432b85720caa19dc00500250b968e58012812b0ae404a82e5066e0cae009832b18f10cde18b87df1f610b9683f82e500260cae1458285017a43f493480150b2e478c47183d11ed50b9604a907f00260b9442990e3062d0b9677f814f07b5025604a83cd05ca3bfc188c14f00250b9615c807d8ba201f204ac0130ba20ae404a81178ba2230c7bb854b0d4649a43429289050a036c1ec885308f102562e882b9017a001420d81d508b2025408b86830a9a0b9208bc0051d5a174415c89f70c1621ac343869b24d255f48ef83dd10fe428c52886731a06226c08b95bd199507560ea8a2285cb03a43328e32859b0244047821a856b4bfc5d342a59d5a30b2117c19d2c9e214c1e94225a0521fac3f391090b32387a111c2ed0569087e1438e948027004c5d941f18ff607a63aa8da503931f943c88836834303fc1878f6f0c5e140c976911d06f211540928369029242d20b8c38d060e473c90c91ec82c3359c17f8081000e107a0a5d2f50ef2527a08cc66312910426428840b09a6259204ec7590ea6439ca12838d093101f60e480e8801b00344a14073a10612e2025c88f07ba347201ec7571c2900b617e83b0802700f45fe80730026052c60240138026300c04e907717fe0b345b583c100963004016803d17fa01cc0f8885d1482000c5ce8a3f18e2340c449807d10060b142a4905721522e1420d8aa3169e1ee45fd87530a4a29e408384551ce901f60258bf90782004c6018c01005a00f45fe807303e221745208d3f059a2dac04e907720962a645ff88b31d4a017c4e5828700062e7452489f9147e340c078807d0da241140c68b850e262a8c4b585aa81e3072c367835a813b2a64084804b17f20f040098c03180200b401e8bfd00e607c442e8a411a7e0b345b58003173a02748b2904b180a046481683e9050e0f740b08cb303d220343ad87c3149227e451f8c711a0641943f287e700f2160c9708b8505ee47c41ad86250af635fc20d8fa701e206c40d7849f01d632fc3d441198096004c0b08cb303d20b345b58c0307823004016803d17fa01cc0f8885d1482000c5ce809d101a1d6c38c91651a7e1f9408c91a717f645843c8831082330b345b580131806) (q (ReplayFast.packedGroup 6 0x4a350c6a100251a7e34f80128d3b1a74009469b8d36004a2a5c54b00251bae37580128a7b14f4009454d8a9a004a2a2c5450025177e2ef80128baf175c009473190ee0014825472f90ee001443f40db9096036a378c57512b10cf617c833c883b21d420e404587460112373c86b0de1000600086e68e371d4c50c418990da06222a4c37f0a911c0e1ce8aae8dff007c4e346fd908634ca23cc4792c991be643b927e8def19b4a3f46f590da253a0a9c54302a519ae2ca866a82eb06040ba46d790e61b5a374c00520d51b8656583a68dbb0eaca40457b8bb615ea2afc55f13490db61b68ac08d9b01bc4d94027804e297a364c0df2545063e1c6818e80ef414403b452d8cd214b235dc5751c1900ae01586ba8d871d4c59f43f780de0fda346c02b0d19027690d809c8d7b4d7c3ea46b9873e24c22fbc5cf0bed1a9e3aa877e8d4b1d749724685811e3542340c38926a119ce40b85228cdf1d4c6e5438b87162b9a2e9c39d18d108ce2e982328ccf01bc9b246658eb62a4a2cac3a30b29198640a930e862b2a0c4bb40cb8d6e032a0aac31502a918ee3af8c4e897b0cec25e40c1818210f2312c72f079901a603484388947128c15a461fabd6102a30dd53907a1185ea0282ca8c2338d41d3460faa820ad2305d3b5054912769cb842e88d3526c168444da82e0ad21bbd23508150dbe84582a484cf4234220423b892e1ba207bc0f7088105fe70c897681ab013433486e101a905b61bd854f216608fc0b680fb02fd05b61bd854f216604667a785d081ab08fc026860a8107153c8598b6301062ee411f837b1eca17440c588151e9e2ec40f08bc11e8e475c06a8377177d020e0419434814b1a040094083a166153c133823b046e020c07d8923284a13cc02685b30a621314b554083810642cc2a7837b012201343a887ab176e02941b7408384ce42cc2a7823b010642cc2a7837b0f562edc08c816c86ef106c222846884cf2d8c859854f151e07845d8837b285e099c1bb841b093a113400a8bc101aa11140028bbf08d311a45ca449d86f6153c859826706ee01340488751014a5aaa133d42f009a099c07d89230b665aac0268205284a13cc24e460b86264a3c333861e8adf3e5c00941b58d0a004a06ad0b30a9e0dec07d80d5177208fc0bfcf65221a4a3c1bb8855034a06b464b801281ab0cec2a790b306f62f043d88bad0c16198c5d796ab01f618240f08bb50bc2170c06a8a651bc246b45d681190c1503565da86092d4e2eec3aa8dc70da6081406a968d0992133c2b7968711c6004a06acdc7040a1b4c3aa80fb14fa06d406a9687088e47e41ff817f111d035626280d5203d182e305816d2d55182ea17804d0dc216f452988cb002a167441b45dd84822d922e8cd990b6f214c41145ab8b3a2cec41682d906f1167e317858f1c5a14222bfc8530ebe091c3ae857e8b331d5c3ac81048b2f21cc44d4583907620dc17484148aff04141bc40bb8176031a2bdd5bd00b115ae06f921b08560e640c8c9930322298a010c0211fad046e010811a8a9f00849d145338042222a285c021116913c601088e881a7008406940118042004213dc02104f5139e0108a54897b00846404035804200d225ac0212d811266010915688fb0084a2a4479804230d2236c02122a9118e01093f888bf00849bf445d80424de222bc0211fc5013e010804e88ab008427844498042396a223c0210cdd11060108b58887b0084606443980422ef2217c021184910ae0108b8e882b008446c440b804230aa1e8c02117a10f360108bf28757008461843a780422f8a1ccc02116e90b460108c1e8597008460b425d914210e457141f7858a169a0a7c7b716fd045e12e879e817702ec42b40db8e861d141ef40bd809a19a492040299a7e07aa002c0291a0200149c340ab862e285a03cc7e700f21f9202cc0d5018d010e1818a2c8053004c00281f70052010c0a7828d0ec61f9c00281f7073200a2021c02905a22ada014c0050052045c43582a50bba15342bf86828053008400281f7062e010c01491df07aa0f6486682850bbe32949fa9269015600546a68c3100b20b2a055c5df035a06a43429577018d016600281f7062e00a486685df194a21ac3614029800a01644358029178101665df8043000a07dc1f892890a8a330447183ab00b1010e00281f7062e02ac2a2854b0fba1f841ed83d92712106c46180db07ba0fe400a80bd088a0e9c33f8021074e00140fb8bbf10d6010c3f69170874f00849d18005108e175c2ef83cd18562ddc5f28bf52bd62e441d389ea879b21ac5e043a7947e349c6388c86815700140fb80ab0d0a23e42ef40ab800a07dc18b80ab0b3e48dc2ef88e30d0e4fd493480db07b60f541458f9709de031c1e8886b0052035c81a40ab850a46ec16c87eb10a202ac3424117800a07dc2a685dd0d06045c1d383ab804230ac9fa9269181e19045f243a78ec2500a168c00503ee19ec168814f0ec21f9400281f7073305348d442d18cf600140fb814d23523302165c021000a07dc08b907f029e01641cc801505165714165883910761ca446c4117800a07dc3b0854d022e007c02c8bbe822f05340f64059800a07dc02c83a7022e0b421d3c5df1eee1a0c46185450a9a0c5cac542d197ca00140fb82d1074e0e6446143a7804200140fb831701d6177c6158c6707b6) (ReplayFast.packedGroup 6 0xe640018a63201a3ea4631850b083610ac2cc8f1e83370b44205843d1b4a1dec1e884d303360da63da844083370b4443889770e4629f41cc815700060a1c5318fa9137e14ba0a4c2d12d4e298c3da800308821c8c1cc413f856a102c21e875322c223ec790813f09b617dc1788a7d1c9a0e6406e800314c605241e68fd11bf2311c21541499c9a1d4c70189fd224a005441d86c90ff6318c215413fa2b20ad4449813f0416061a09fcf2111f61d4c15a840b112604fc285856b0b02061a09fcf210ea61dec0a485250e9204fa0a4c75301d23c848f08827030d04fe07487530a4a041406f808f018e17ec2b78628800f216c205843910be0b2c4498033087a001c3a9916111f645649448f210016380c4619125033604fc1b481490a4904fe8ac8dbb03ba3684038813f07ad0da68f084330293023c0a4836907ad10ce7a78583257d066e3a9905b14fa3934574400b9e420c5c47d928922c21d4c2178977079a002c21580c3200217dc82d82f114fa39341cc8fd1028603740c48ac5018e39a420d843501d615646df40c3a2c223ec790800b25124564061843508663d3c7738dbf2562066c7e840c39e420c5c3a9877b22b2458424893b1207a030a248c093102e3b9c3d0400ba51245643a9843112261bfc1b483d70292050c7a7937b00e243e42c78700800f216c205843910be0b2c019843d085e0b440108007079a142ca5296a714c634fc5328a111bc20b2c4bb83990e622c6c45e86ad0d2e279c00584410f82139431c8d6f0c32087411580eb2b5610aa003c2d10816182400380a98882002e3da824107a1001e16887470766178443889770e460e647908317000e39340548311007a2994531800b139d00f603e8871112e3ea4363841b0cfe0f54351928880171d1c3f887f310e234fc50e8731117a0b844af85cd092a124426c400787321fc43f985e112ee283c69f88f70e6200f445e80070016251201ec8711426299c44b86d1137e3ea45078a1d0e8e0ecc01e832b092a1f6a01ec07d0e8e0ecc4388977141e284c69f8a1d14ce225c7d489bf0d8e1b4419587db0aba14e44de867d00be00f4398839886570af419548898b9e447a434d1970a15052e1088d5502961e0a2eac311018d15a642f82410595100e3a98932806700cc21c42f586220f6a16ac5d71db107de44486a907fd05c62b185690ace45246de8fc08067217c165842f112a00cc15a80d302e2102c17c8399074e10f40fb863f07560f4416a80ff244215bc88041f786760a9421e868b05f20e641c982ff060a213442582f5108e21a445689e113ea410c407855703ee175416a85d70ade33dc7df841b25763ea416841f7909a211c1e6850b03ee18520b8c0d3056a0be41cc8393080a4e4c2018171041604742ef85410d521fb2053c6a9111d00ce053842b05ee0e6442f82cb22a6084c1cf83ef05ea0d0c800803310de04748c48060814f22541d3885f059610f42178a9707560cec1528abd08161a2c54b83cd08620e4c17a88ad2d4e0b4435e87531c0a0dcc37f80a6915b2134425884714ca298c7aa8d3f10d217bc54283230731225644a885f05960bd403e88ad056a034c17c83930732474c457c0e5121122b619d82a500fa225421e94a507320bdc17d82fd0856115454b84310f9e29945318de11a7e22b49d5840a915b0f3442f82cb087a10bc4bb8731048222f41e8845f18820e9244ac2f510be0b2c1e486a3115a52941cc889505ee10aa456c2b501a6499417c8398807b1a8c05f80710426524c14093d5007a02223b7cedb0ede260a455c5b9200d22a629c867c914b15dc3c1489588621a8c05f92892a6201c41e982ab050200f41884891902e20da33cc3110cf21d5c42b488ba2fa538c1b448838f76110243ac8cd07ea20a490b8891102e34e2436c43d0c7e054c1e8485f8ece12d442dc439108b2334415c889110e1aa42044829919a48fa411c2750456245240fc7af0881203e07580ff101d20763c48856901f0b741e648058f520f423fcc7ad07a11fb633e941900251f7e7388f8d292219fa3eec75f0eba0362065c3c900fa193406582510bfe0f4426380d90f521f563af94008f9f0c3c21e842f079a5a9c1688f510ebe1d741888f7d0f7f275c33f47a98f5a0b423c4c75f0eba0c1c1c69425251e0f023bfc2d3052d1de607683ba8ecb4c142994751834e0052260c3a9090a05f40984085810a2b221b1c4c10b720d8a1e0c7530781149e183826506ea0dc41b387530eba149c93d42658ebe0914997420194a613ec02685bd213a0bb41328201107603644e88f4e8d8708f46df42d599ee0b542ea416d8106153c859816d176213ce36c8a8882db020c859816d177218243618bad009a294c33485bd2482167427990792d8a19a402685370e9601c426796aa8e97070435087328d8705b476b436da28e2a2206dc84901b5000617d800081731b2c05c406790e6019a0a9d19302a505d6035817480f341fc03c436786ce0db20e3c38d038d1a0e42986c2813b1d5c04e40138d06004a33ec67d002519fe33f80128e9350ec0094145828a004a2a3c54700251a8e35180128d571aac009467b8cf6004a0a0c141002519d633a8012828f051c009414d829a004a33cc679002519de33b80128a83150400946a98d52004a377c6ef00251b7e36f80128db71b6c00946d98db2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xc42154c2a905c64422173d4df00290576213833882b7001c46b842f12ee1fec01088c9107220dc0c282ef0b76188c0388157117902b619d82a505ce102c25a843901a60ad433680b70856001c217815b0ada2324225874d0e9e1f143e587530842318c1d3897714ca298c7aa898f077e0ee40ae88790ef622f425583a5015a17ca225c18512ee213c4e7899514ca15dc21083bf0772057422588bc8aef273c53287c718c515b60ad82b508560a94210842f05ce102c069966705a115a60a080a482b7001c05b83a70872170c1e686d90b82056c2e183cd0db2170446b856903861a8432987348ad71ed41e8449fad1619f20adc1b50cfe1a74a78849f02b515a674891f4880b1d3c01342e7800e063e465869f110d02de21c82e7016e063c1e7cd1b0ef50b9e32f8006831f001c32f818e85930694052418f816e001c2b4818f05920b441e88369059f235c53942c989a6132c3a9915911920b2435891c90bfa29f46dd8d6113a10b2646481bd011e235c39a873b22ce39ac41982f125623b9c3d3418f800e02dc21584d30592102c946839925120ad40018a6311ae10bc19d807d0d360a94300907522b20b440b8c5870d8e0daa05bc00723d612d2019cfe127ca4c8a012ceed28fa391a00ed233031d001e167885f059600943a980b70732001c80c8404800f217c019842f000e0e9c01280b707320b9c1658171003a0f3c186850a8ab31d4c6cd877a879f0c3492583ce880b217c019842f000e0e9c01280b707320b2c0b884048a8f1bbc3a480a48a374784b2181070d01101616587530ef612ac1738869232e0f3e1e685c31d820f3c4ea42e7887a1a1c345840b111e101421c4171874e10f431f83ab08060f4205bc02510be0b2c3a9842f0066001c00e82e7056a05c405b85c109223ec2287c1b50cfe15c456f44d9862e00546d08a3305e912ee36386ef0ade1c347a785a30b0512465368a790dde149205bc2cb0ea605c405b86c714f2175c7d840b782e20e9c21e83cf13aa27cc24882cb074e10f42eb80b710da0f4428d85ec82e30e9c438843d12ee0f3428583ab0b8605c41e789d513e612447e08333045a1c3464c8897058a20f428787c51dc91246343868b08164eac21c43cf90e2340c4d087c5112d0b9e00e805684b31aac038412d837e2b4200ec85f0596009421c8007074e00cc21782e7003a0f3428583ab0b860b2c7f983990ea621c421e89770ef612ac422840b0d1608b48a087c51f0d007620d823b0ea6380c71180150856108415a83cf0efa08e411d87531c0600541788ff304b2096c73a8f4d037203f41f9801d02590f3e3a987a50a060d8c1028e7486c70ea466f42e7859608ec7f98399074e21c421e82d30d160b9c199c43d12ee0f3428588de85cf10f434582f105963fcc1cc87531c06005417387fb1076363c89242e7a4c20f741f182b505bf10d47a642d3908a102a11dc753103208f417387a7107608ec3bd4025804a10e213ec84126d220e416c82d307ae0f4c0a388531ca629f212ac5d70e8e21c40548e4d04aa1b1c2b7900d05ce298c50e828105be1aac354888500e2083c13e822285bf223c00983ff0a720c2c2b687db062e20ec13682d907b50a0633a8311111e1d5c8c483fe84ab39340e6814706221d5c185877b14fa15dc33e41cd8cfe06d435586a906161544b1280710b1a5b12012c85f059600cc003802504aa10bc168874700420e9c43882530bae07341fa888f0d561aa4038820f28e61b342b7826d05020b7c20d83cf1f5206d4531853912790b7e3be88530cf20f520e6c85f059600cc0038025085e0e9c16882530bae09548008399049e008421e840b039a10ac187843107220dcc73d8f430b32041c082856f1efa00542a3814709fe19f474184a8839b1d1c438897705be298c7d489bf208a109c181833906b626f445e8f7507d6033c52b8a59206e45bc4e78979066615840e6855c85bf1a2c3f887f310e225dc69f88f71eea22f435682870aa6279c16f8fa9137e4114213835a85bf08ac4bb8a6514d228444fc8d6f0f82146428b870d0e2a1b4438e425588720ad442f82cb000e009421782d10e8e00841d38871087a2114205868b0e460e64231870707c629642e385c515fe49844bc86d10d9e108c10dc303002226f4b484025804a10e20fbc5d7061e3d44583867929c6086c2b79501036a13e43ba40a983ee221a012c0a9056a10bc1688007074e00cc0128a9704a70f3428594ba804b217c16580a9056a0b4422087b507a20d8c21580330336109c2148227000e0e9c2178871087a25dc1298399108a102c3458025019e0fac3e440258fe21fcc43888bd0d5a0a7419c88ff12da1b3c4df802505be2c6c53284bb12b60952129c39f056a0c241f7885f04a60b2a1b1c37b0a660fbc184825380c20d0c8738fe083371104168842b044e008421788711f523394532837b0a6628441f783091ade21bc03083430f6a137406b836307a102a6220842f05a21d1c0108007074e21c4019843d12ee02a42158421044e10e4422840b0d16599c9308c6319ca0f9c5358253117a208c2a940a9885e00cc00383a710be224c1658187071a0b44183874710e2066c532900d0a16175c054419b860e12644e785c1015332d43b7400790be0b2c217843910b6102c3f987f1000e0ad409f802103360b4420580a90e46) (ReplayFast.packedGroup 6 0x399c5b8415990fe2944681904514b627e44c6842105fe39644b883b90ff60afc41d83390b4624dc38a815903651026312837f0a9e13545bb84090a9e2334299862506fe0bc490b8f4b0ae6186c3db87b10c2e43cc5b844d58c2218941bf876516da1904299833b16f2153c178837b10d61a2c43f8a5114b6340c4fc882b013213542eb861b02a60b5c32a923f012611d41d044d58a6618941bf833b16f221dc2a7850d0f6e1ec430b8b710ea61cac23a84611c061352415c8971d861c3226ac6c709a91cae178872b247e106c3798f4e8ecb18941bf853306762de42a7876511ae071420d83f5000a2ddc395887f0d0e074446193390c4a0dfc2a785fd0c36235c29987b10f6e48fc5b886171e9e1d4c8798a7d02821b7c9e480a48e572944681872a904f1edc30d4429884e10a423b4327887a0f4417b897706f60f34285845f031228244db8de1139e1ddc62085cb03de0c9c0fa826b2ad60eec023842708522c0c1ad482380de49223edc1d111851cee07c84bf0c5119962898618851300541448664802303bc076801089733b4c5038d3f139a469c43e958f0e62172402f8327135212e43bb43a18cae013439d8769026e00541d0817d19051f2e0a0867e8ed303f439dc65720091c5e02687168b6301342d88669190a427c81c47219c9a177a356c61b0f622dc233cc41b084211ec94482b48c4b18946db437d91820bc491f8a4306f9189629986ad0a9e0bc433c873b0e0a18943fd883b0ed22e2c3a9872122491da639d87050cf214cc356854f05e218943fd883b0f221ff4403811a8e4314cc356854f05e218943fd87ca8c4b19e430d842b0e761c845c885330d5a153c1788b5f06f618943b4841b20ae298c00187b116f62e2c46184351e9e1f2e41d858f21f11896215854f037206c433c861b0e761c1439088930d5a14cc312945b0edf00547a7823b0b0623ec2df46258cf2186c215873b0c8a1c143908b910a661ab42a782f10ede2e2c40b8775107618944ec85a31fe91dbe33c861b0f6210aa3b4c70508562e4400282f116be11ec3b789d90ed2516c3bac7531c051dbe1ee87050856225c57f8a6329c2000c3d88b7b171623ec94447698e0a10ac36389d928b613562eb875313fa005407e81af0c5218bc0a681410c9a140c99c807109aa502239dc42b0e422e44299854f05e22d7c1bd8b87144a235c20380b708364a245bd800314c61cae74690568e43153c8bb882a8dff01c40a3867e8d9b045c3f246b58aee177c359c54b0db619f2086d08f01c60432358c6531e4d1ab633c861b2d5a10aa26bc5450cf90fd646b840907ea383c2dd93e125b244cc26b44c185e2542c32985bb0c521cd426084091ca10e8678883a08d3f152c3f246798bfa14cc5af854f06f619e4120899105ae121c02682f104d6076c34f8b87247e20ec46685a30b6616e45c88db101ea01c4b2781bf08f605f41f98c8516f6195c4ec88e08cf3153c29982d706f6013417886170cf2492216bc48705e20b5c32a881701e919e6b6285b301ea19e45c5469f970e01342158631014219045c0888d0b1519e63d5842a86cb0bc404985b306ca195233ac1b91e9d17f6299854f0eca55345298985090d0e0e18d838301ed17ce46183d48b9b18c476e8024874b13a41d24587a92e559c1b9453f9c9a149229ac6311c651496188867e89031d4c7a78d9921f241bc05193b10a024aba225c38d00c106060038438815b1d4c29240078896001c46b80ad0302120429a87370b6a4d7c85e4535838a001a240c181000e235c05685350b0e23249af81bd0b1a120229ac181000e02b429a853f07a1163617785768a7f163429f45778d3a15da2c6c8d70b7616d4395935f09020bbc2bbc6a100e114fe16888d710820bc41b44535800e235c2de853f10820ba429a833b105914d6350858c88e314d42ce92408303112c00385770b6a11c400385770302163646b8a4305de1a740384587800e16d446b88908b0306f47a74577889602b40038577073229dc946869d08e3235c39b8471108115de22580070aee0ad494485bb11ae071434e87368aef0c6c056935f0896001c46b83b30aee07141c98e7f24860bbc00a841701f63fbc0d7457791ae10242dd86b31fc912d636f86db0029112e056800711ae112c0ad82d10dbe005417488410b7a1c841e8933306d1112e2da876882b71b7c46440b791ae1ad2056c007015a10e405b83ef08961a74350815a88970fbc46b81c5073e0744461847e816f10e400380ad016e1a74350928902b701c417788d71486210446194ee816f10e400380ad016e106c46b81c503a2112c00a86df02b61cdc2dd92888897071446b82e91cae56520e8c5b50db61cda0adc14d0dbe0f5442a867e816f001c0568439089629c4205856d08560e6417b833b054a056c21780b7074e07441ee8f5b14ca39a41af80eb11ae0cec15281c514e6066c464814d0dbe12d22b6c8d70a660bc452188c32609074617b88d714e2102c3f887f306760a9443881d1065e0714202856d0b8609ec1e686d90e6915b617b90d2880b1d3420241d186760a9443883b312ee25d44b789791a0631c444f835d06be1b1c07581d113421d1c16888c9029a06f425ac435035d07462e088490b8e171433e85390fb646dc0e88962889710e40568007096a1a7c9d54277856e09da1dfc147244a)) (q (ReplayFast.packedGroup 6 0x22040c087eb0fce4f242248783059509ee25587830069092e2a78533205e02542a7837b0a66206c0e2833b260a0fd4205839904c64a2415a800314c64f84002841b11ae1e6c30587fb05b2227c00a86c7034a1cd41b580a50c6209ec29c93c904961cf4224877b0595092e3fd80950a9e0dec299881b038a0cec98283f508160e641319289056a000c50780050f360f4409483cd0c4a0bdc4e78a1f04960b44406811b000e1f42125c4e504960bae1aa879484c7235c34e87db267104a619d83650a66153c178809506f604a403a827705d6098c9c285b506a21b642eb850929e1098e329930510360bc48d48811127e1b9421a810b0c5a4ce483a899b04c50bae04a837b0a9e14cc1b2812904ee182c1cc862505d60a721a8c54d0ec21f9214ec2f1053a20ea175c07508161fec8d488110cf606e407e82b511861bbc175429d80ea102c17883990f220a7403785af08d60ad433d87fb06a111ae17888c306a246a441786f286a31fa43f295b90eaa1974131429d8f22374c41787e92b72098c4038a4c84ef0bc414e81399f023f6c8788f7a82530d94299854f06f609dc09c812906a23d3c40c80fd086a15bc175435186f6153c299836504ee04e4094829d05e220ec87a846b11860d4473a84758ebe3d02235c5050bf90d4643a82f10ede230c6d0801508f6498c11e8cde82530a7443a82f103723d3c91f883b21ea11d42358317025216446d0831107a904a67a7883b1b86399c39d850521e204a43b7882282730dec2a7853304ee0a7404a80070c160d9431282b5027248fc33a8350827310841788399119a102c33d83e3260255ac3fd81390d8e20ec98d8e67014a15d4878435186f6153c2998277053a0d94178923f1082374c6ac8f4f0f220b262ba81ad05910a7617881c51036235c982902f11ca3d3c49f86e5098109de30580950c4a0e640108277056a19ec04a82d30a9d09de04a854f04ee2af420542778c16025401082d10a9e001c08d836507a20e64312853304ee15b421e42778f5a0b2c1d9874710e2182417b897706a2299453189cf1a7e2874752873111663e1492e87d305c20a7429f91c312ce09dc2b743518e8e21c482289bf113240341a884270d8e0d6c19c89bb126e14fc7c28a5912f21f4469f8871137e27d45078d6f0a32145c2708715258a016c29d453f8d0e1a2c29f83a686cb14cc2a782f1012a0e64312837b016216cc16b8487247e17e421e86552d5e20ecadc82352c9e230446683650b72182c20583a124c6186c00380210cf60ad41eb8311111a330c30886c71e0919ee0018f728c37176c3f4902b056a153400195bd14c629142cf43a19322090403881bf074117e60dc8768897312e4531458f90a61d8418883d889ab01c4355888e84c356e413042898bf2151489880130cfa069c14444a7850a500c461867b29cd11762a588c282b3194c0ac44078ea614fc390849e840b081411c826281a3194c8a385db0d6203421bfc54b265223e435a42eb829a06ba09ed0650eb641fc3f2854b0a9a15144618015251202aa04ac45d080e18941bf813d16c21354253809507ba14cc19d854f06f60bc417588c31e9a3d3c00a876f047a47f45268cde85d714cc2a782f1094e205c41d858f21f20baa2fec5911ccd17e63ad88210d3d11761bd854f0a6602541ee881a843308643f244078a9e14cc2d984a6827b14cc253854f0b66186cb5684a70a9e18941bf853306762de426a800516ee04f4308809507ba0dec17884070b66186c22e8b6d0c821a2c2fc87530ede3d3443381a521e639349e485db1f32140c72280a488bb2db4345864108422da422e8ce7007e144c7e045f9880e2db41d98b79102e4f8441d847b0b4616442c781b10e2a399c4f9944116d116ce07a809106c904f6299833b07661354253809507ba153c1bd813d0c2e1cac413413d85e2101c47d91610ea63c848798a7d1c9a06fc071847b27c21dbc0d4813d0bf204c226ac8450a9d129e312837f16e202541ee85330a9e0dec17887b10f56186c30b804d05ae264432a8c83107606fc61f42bf8fca1c6410cc54500e105668a38218812b0afc3fd81590a6618941bf854f05d63c8472680e901b202545b8916120b61d4c956877b09a60bc441d90f10f3d0bae312837f0a66153c30b87b70f560bc441d861b16e216cc07a42bf82b218941bf85330a9e0dec25382bf0c2e1edc2fe861a857f197c0e28f211c9a0afc07480d916ee0bac30044a782b214cc312837f0a9e13540028b770d5a34fc43f868700fa1d947908e4d01b21814128809509a62dc482d875300e21df40df81450cfe004c25389d71ce24a243928a268ecb18941bf85330a9e185c3db87ab0c362dc4395c04d0cc6292a29fc07d1e4214fa356c62506fe14cc19d8b7914c6318c44b8b610d8e02644f4864d0d5a3c8472683172b7a1abe18888ec8d5b18941bf85330c2e1eac39d8b7089ab056472e854e85d70cec5bc91c905d61a1c8e48e5924c22d8420d83f108f5102616b923e857f233c35741b39a0647947e9835a82b31844299862506fe0cec5bc854f06f60bc4204840716da1904422800516ee1a2c43f8a5114b6340c4fc855710561b1c04c815916c206cc23d8f4d03621c542d1883b05ae3d3c35641b38a6618941bf833b16f2153c178841b118610d493083650ff6186c41d87b10b1e) (ReplayFast.packedGroup 6 0x20c0658b63178201dc5ca82f900ae048c5d6807d09a20f1c025412380ee032c0918ed6805b0bec016407780ee032c08491eb01060f2403e888f07ba0ffc26986050bfe03243188eb103de202a0aad6e916e101de065810900ee2dc43d885dc80ef032c09180cb1e42456447d91610212239c1ff8317111e3f2c0aa905b055e0aac8cb886100ee3f4424d939a82473c848ac88fb0ea645841e4807d111e5b9c15983f502e60b4c513880d0cfe4aac3cc87a681970cec5e0807d0872032c128810923d6048c5db8b950f56061c2a18bb8855b2dbc3d583e116e10946091825110e62e52128c10923d6020c050885d024628fc68181e1019609448398bb72846324406f826b8a9a0b22128c3c90cc611aa091c07d01960f249029286819701f406581230792094425c8888834f301c3db8bc8824b189c31485030faa56f2065c12502460f2415b86ef0ade09ac0d382cb0792223c06583fe84d70f2414584090a8a4a1a0d3c1a710e24ddc5e741a7821247ac041812307920adc36381a704d618c430085ff0192223c1ee83ff098e03643ea802528fe299481b832f05ee317a135c123079209448f5812302120f2415b86c70106217451f8d030c9a222444783ff098e03643ea947e834f2dbc0bcc7b716c9048e09181a7024b3e541524123879205e48f5845f0212223c1ee8fc509c2103c7d182ad056610d430285ff0192048c092826b030e3b1415a8b6101063ac20d3c43923d605e41e4866d08be0424041885d147e340c20686051e3611ec33e81a70d8e164c8fb86f720e6166c8e88162881b04248f58083079211ac2fd840d0dee2d8c3ee8fb9009510361e4809928de0be40254179879205e444783ff07fb15140098011802205348d4417988723e5408491eb08be020c42e8a3f0a32223c1fe86010c0a3c6c23d92850cfa05e40a6831125561b1c8fb840d1d725a52206cd03267611f4299840d28fd0ff68f58519111e0ffc1fe88870212150478d847b250a19f40a680d913ae00548fb859b0a7e058a2a0c5ff024a048c0b19249106a20c42bc910b0a82036429fd6d70a6708e43d34519828e11ec07186048a131d4c7a844e182fa05cc3028f1b0025130622281ae89733c6c3f644359e363b543f543f580fa05f40b9847b0c09042621a91cf0d6e10e41fa810906c91226a3786f688d701f4235860088f7004c738867e88d701f43f687df0bfd10d61e4888e881b21c45dd43f581ca0fd2084d1cf07f6103426981090c961812204d1a90fd10fd6266848887371504044437188720d965db83558f6e2eb21a9d4cb08710c9e0e2865f13810bae0fe91231cfd0b4e0388fcb0c0205f4447422192ee0d1411089af0f2a1ed427642c98986241215bc07d0cfa3c6c88f42a38a9619f2125c01f062e10c4122839306e108be1e887bb059508167138626827f1a742bb928d05de0e6c24241298a8a1faa08dc17b068603a44ef921a812b0d04429885524361e043f684c5279101d6009867d034e3d5a008c35120fe0c42005c37b0a9e14cc312809512ee0e6417b82f102520f3419d860b049610f42858011001618e41d5845f048201342d984870caa5abc2048617249209841688235119a0acc002840b03220ad4117811b000e12e4b53400b812a04a4125850b087a0cec30585330a9e0bc41cc862506f6002c02685b305ae121c32a96af081220ecadc82352c9e23342d185b9000a102c03a8021033a1d5432e92632c0e40ac0d882b50e26000c4fa4075912e19ec53482b513f24a2438981b11905002e00880950252092c285833b0c160f342a7862507a2002c3fd820500ea2034002813f05a1081600587fb00220254094824b0a160cec30585330a9e0bc41cc86250236001c438820505a23d3c44b8a631a7e28743e8853905462334205867b10fa0ad41ee82de854706e417888411ba60b246ac42058676182c08d8871012a002c3fd83d1002204a4125850b079a04fc312400b812a0f4400881290496142c19d860b079a1894299854f040a046c438800b05a2008409fc4e51da2378450882eb0c31002e4388007087a0f34178839905ee20a441d840b0b463b4c1d382a30596002c09f42a3879a21c421e89770312142c1e88de1064e12cc332835301de365cab58a6907d20fac4fc82a2840b0254299854f040a0b4414ed31b19710816125833b012a153c30586250a660dec3c2829c80230254094824b0a160cec305862507320bdc299854f040a117c008420590921cf42d982d7090e0b44adc8b1b0fce10ba008c01104960cec2a7809507a2212442181290a1610f430583cd073225dc31287fb112e29945318de11a7e46b430a8c4105a203b4406811b05a61d3c75288b30e621ce2008c0950a9e14cc91f88cd0816092c178883b0f220d941aa83d110921cf4094850b087a0cec30583cd073225dc312837b0fca046c3a3874f0e9a06241688de1040a185401785df002219f400982b70b221d421b2c73d012a14cc2a7861709ce112498d87e486ab1a1c424873d10860254125843d0676182c09483cd0a66153c17886250ef61df4b4684ab041e374c03888cd017e102c308827b807e3b3a125c33b025202541e6862507320bdc299854f06f607143cd881b260a0f441ee83f5000a102c12586870aee1a6c15982ad0c2218d42e1827b1d8245047aa873d14ae))) (q (q (ReplayFast.packedGroup 6 0x175c2b781cc806f170c6819045006d07762a681b4839b0a8c33f814d002905864398609147e340c631842102c1064e03e826a831f404c18b414596ce170c5b44107a54e1042025c33b009503ceb5c87d2818b0eec492835b01e62a6a054c4dd0a5902064588bde80bb533448e868c809701740c7804b0102041c06286a70152061c0ee40a98326073406287551c9a5a1c6e3877b0bbe3f84b42820f098a29f42a586ab028a223c05490750d92164a0eec05d020e03145ca41cd8bae37320c9c0c50eaa037c2a696851b8d041e21c804b00ba020408386a70eaa063c0418b95030e3934b438dc70ef6177c7f0820f098a29f40a280a90d8e2f045be84351e5105ce513823b0e490426406930e8103020421c410780ba041c02e801107fe43342ef810902e635a4145858f271105ce1ff83d7050a1352084c01107fe02a40da82850a9a095a040c05d031e02040628bb7172a508c406875b1eca1f940c38545155619dcab040c580220314083c6a90a8a0ff447c85de818b138c18783ff219a0f541ec85df088a0a1400a80710a961aac17240a988fa096433f408180ba063c025808129a20eac1f085a1031e0174025808129a20eac1f086e0810301740c9946b0096063c040808310ba28fc6ed8c711a0601743e1878501522ebc69d80c5161e41cc1288609176a2df45ca86d102c103163e183c510e62dec5d080430f6e2e6c1f08b9681530174406875b0fca15141a8801120ca41fc15f831707fe0f546b486ab01950206a35805d101a1d6c3f283510fce151490d91cf2ac21aac10c828305560d1a02ec05d087101de3448e1680bb012c0c7843500ba2eea021c5c30d96365c157889d1bda211c79e90470f26010a02ec07700ba1d1c25c83711772212439e818f22b243cc0b981ef0956020c42e8a411a1a35e42f68687111e0f748d98b6280ef2f0403b810700ba1d1c4218371031e0204041885d147e340c83986c71772175c87982d50eea3e3406240818c121d3c3a3873d108635541a9885d148228fc6818c7109c22e2c0408ba280ef063c1b884b900ba212403b808310ba29046bc8d0d0e8e02a45dc4107978201743a384b906e2063c5dc90f30956041c084885d01063fcc1a941099a76212c4248843031e290451f8d0d131e340c2f68b0f20e61a1c3e6946f111e0f741dc41079092063c03b808310ba29046868d7901532d8c424915921e607bc25591b31d4217b203bc30907f636d461c86870d561aa403b8ccc80bb01745e04077821201c202ec1df06e2063c03b810703ba020c42e8a3f1a0602a437b86c700ba029e0c3911680bb175c1b8805d10a6037c3bd84c9061629f4355867c80bb175c1b881cd020e02a402e88570eae1664a80859f028a1d242d5883b05da3e8c05380708153175c02e830f1ea21d5c2cc83110152032c2b7844325f502a6054888503ed07761058370820f175c16a80ad01be1bbc0838d4480ef077c25c8371031e01dc0ee808310ba28fc6818211976a2ec4b538bb883bb0dc425c81df00ee2ee43d88bad04223c3203bc18f22b21d4c0b9808310ba28fc03b969713c501de87987531ea2177c1228dbb03ba3adc3d084811f9a01da0efcbc109720dc40c781df05020d3c041885d147e340c5dc93bf0ffa095469d434f86e2077c5dc87b30b2a2d1a12ac2551e190a0643881e116fa2ec45dc947f0b8629845328a63139a0d3c73641df90e212e41b8818f22b21d4c87985250106217451f8d030a66175c16a877503be3e3406286c70dde15bc43390731e9e5a0414094f6818b45640ef87530cfa06d435586a9018a29f42ac453390e22df45d8846716c5149687984ab1fe613840c7835310ba28fc681887103c241cc5d8870b1b69138618682d48973012c5d7420b8bae02747a94173841605ca1b8c371087112963dd83d086e32f041b8946a8937302c8068c0886e3063c0258baf176a2edc320852509360dc43dc885d09722d1a24dc52506962edc5dd87411e8e063c5da804b175e126c5208a3f1a061c4444b8801060a2ec427084a50316061a182cd03058a376c32085c31ff20b744e686fb060a169a292cbb717761d040c78bb500962ebc320849b16fa14cc1b887b910ba2d1c2a1837b010601345d8965b1e8a170c2929015172914ce5be8f47031e2ed40258baf151628fc681904505922ec43db87b9175a150c5a344e18bae126c4388711112e106c3fd84e10ade091c2bf86a5259225fa252c5d7094914966da83fb061253ac35486bf068512e61bd84b90105126e24d946a86af17641ab449b8936175c0a9837089c306848c988ba82c3290451f8d0318e2058225cc23f0a4d1296183881c8937063c0f0447d8d52135a235c31514fd05fe0bf8a94886b2ebc3208bb4864b281c68689cd064a1dda207c63702dd10365b787b9168110263ae8d9487eb42145b742519dd6002c51f8d0318e22c3c6b38baf176209445be43c980d221721e3c14d0dbe19fa1bccbaf1e8e2eec5db8bb116fa12945b143358c9e13f419a421184225a6cb4740a3a0de1e7c05184f727390cd62eb86d90c4d0b4e2e188991ff2119c19a42c98b8600da15bc6df00290ace0a2867e855f1b54077915e84a306648238043808620220b9c5df1ea5048e2eb867c8213084c48040cb8bbe1492025c4390676012a03bc30f267a0de2025c10923d6) (ReplayFast.packedGroup 6 0x140258047045e21745208d0d1a7e35e4156945700a2098c07a800303f6009c4e6832507c219c40f594e124ae57842f283d6804f21243a28026864b012c0028d3f241252345cd82cf83d60abe406813c84c70ab4028804710ba29046bc94570f0a1434004c543009600146078c2f10ba28fc6ed8d0326c64fcc5fa82c5006e47947fc800880a3011c13140278e860144013876b06610ab6002804710ba290469f8d0d045e212c42682f905ee0bec17e826304d607ec7ba802b0bda0c94a70834f0c3909ae0258ba915462e42131c04b04c60f8484583770f7218741508b5084c7012c42e83770f720dbc5a880b9169908be025833b16ee2db45bc82a11c72012c5bb833b16f2187405c82ad16d1034646b81c5212e490c1b68d60808f03441658047045e2012121c2f905ee0ad454b842a845f034421c80d1008e0b4416581998f5e1e6c2204125800a0cbc62b888081eb00141f58695019e1f2206dc3eb0d2a033c68840d587ba004497040d1808e5a5406a864f008e034493c85bd009a294c29b84f51c7e07f45db40d5808e034493c85bd0cd201342388019176d03460239695008e03443d587b90cd216f45aa804d14a614dc27a8e3f03fa2ee2068c6690b7a011c93c87ab009a11c400c8bb880ab012ca1b404786760344023865300aa10fc2204055866a08ba023c0d1074e0e641e685c3008e18d41e88055001610ac06a83a7079a18d41e881c300d102a600289a1140a25bc05440d58096001417b82cb0816060427389a108722814528896f11ae07f4343888107ba29cc22081f9015317ac3bb405581a20e9c1e680470c6a0f442e1834f009603441cc82cb07fe11042058181085e139c06a80da808f034415282cb015203d41e88035024a002c215822f088210e4025839905ee203420588d7038a0bc41d4930514e63e944728679107e230c02a85a3056a011c001897d136a0d7428f821d09ba42fa092c3fb07a103d605480d1038610e2054c00501a20e9c1e685c3054a0e641658181085e139c054800b01aa0f4401a832514c603d444140d5809600141bd840b01aa110422b81fd024a1a1c15a83e32b3a5942054c04b000a0344273842f03020e9c1e685c3054a0e6416580a9006a0c94531822f088203d421582f70872235c0e282f107524c1453982630cf24a2413582b481eb0e5c11f81190ba2475c3fd8988815319a4054804d143603d421c40a9800a16f41e685c3088207e40cc842b05ee270c21c8c9d2a9a1ddc36384ab01523b920ccc04b08160f342e1844101b7036c15a8439024b235c33986bc81b756744b78ace81a30cec0688bdd01b60cd47dd40db81b6034404d863117ba1ee41678b4a81b7012c0688be516ce0de45ee885d1482000c5cc83c50485034609280db0c86066419a80d12d622f2a0ccc0db0c6e0494406809b17da1ee45a6801900d1036e09280db066a058c068c80d0afa11d406840db800a110c1bc846506e2036c60d8bed17124b4423382af10ba290451f8d0d1a7e35e46818c7123ca183437e85492381036e0028371090211942218379024a2034235885d148228fc6868d3f18e2376c8d38f7509722fdc6a08b9300a20bdc233819901b512e6002885d148234fc7ba91a7147e11f446b923f02c5129e002885d147e376c6818ff915a90dc62408371024912062328443024a0d3c24081c3176d1206002837908d621745208a3f038634fc8d38f7502be11f65d880051bb631c468185c325a247947fc828706b615245be4465809630640898125101a1d6c33485bd0776013429b84130fc9110e5b7812502f2070c5b1434f901a1d6c3cf872709ee091406f85df1921049609286310c860d3c19a8bcb0f7210fc5a4434f8c6e18c404d8bed0f722d34167c04d143603d40344125869e0de41678653088618742328cd9024a2e82232c34f06f20b3c2218653087e11940b144438ca60eec21fc0f9082312fc36c85d70c51049636c85d702490de6221816c859f0014208861d069e0b3c5508c1518362fb42e192d110ba3f7c5208a3f07d20fac69f8a1d1a06376c8f2828704fe10fc0f542cf8822187423e81630902001430e8fdf07ba0b3c1bc4481800a0e5c11f833d02323f7c8eb844527ad11f62328a5309f603d41ff837888cb001442e8a411a7e07ac34381fd2d751046025834f17ea3bbc208444380160cf41c14411809630641dd8113000a012c2338b9107ff0e5c06a43bb80960dda1a7c34f0c6e190c1dd8b68869f0d3c5b7885d0f721edc1bd8b4116ca0354005434f809600145bb8a411a7e0d3c0f58b650d0e07f45b143fb9eca220a1ebc00505ee34fc6bc8a29139a3a7401885c50e710f162378bae87770cd45b243719eca058a1a9c04b02250d3e3db8b6e868f29040018b9908de090a0e1c8d7101a1d6c2de8ff11f4a05dc17480710aee070c85581d1056d0cf646b82f107220a0408c42e591ae0bc411f852b0722006414087971b7d001602580048557156472290f285471ebc3dd82d113460f42141c6cb1bda27ac26e8a3f11de1e7a025c84500950a060de843b090509ae4e19173193a08743bb81ef06c509661cf81bf01c204da12bc74f0679016e2ab870d0e1e20f402d83b482cb05941da4255a6be161a128c7fb21f108663aa84a70a964ca2105c4652dd507de9af909a83bf2d143de8b96839b)) (q (ReplayFast.packedGroup 6 0x318427e8cdd00761b0c2b74113809603d40894179845e002408c817884c31b64323873a82f3001434d88d702f24c141b58a510836356a117c04b00121a6c00c81128403012c5c8879d06b906de025800900fa02642f0820118322d4c0db81871742011c0b18153009600146038c1915422fb49aa80a110ba3f7c5208a3f07d20fac69f8d791a063e14162868f045e09fc17086970b9624843d1422f800a376c6818ff91aba4702100c00900fa08040a98162840308040c380990f0a00242f083bb045e1edc00280a110ba290469f887d1f0a05ac8d38a4913f228fc6ed8d03140e1ee453d8b4d16a201ccac7827f1356043c3bb88490e8648c2087c00503ea1dac1908697139901ce0b58565021e0a4c36589a7123a01ca117c61d101a04f4b2f4201801206de34d81fd02c505e600288d710fa0f7453941398272187208cc61d101a40ba055c0ab0029041e4d18cdd0c92041a06ac8d703fa16f480591c88133103404c8b62818b196c2de807d009a080429b84cd28e902a636f87ca81332dbc3db80f516c9006614f85810031015614581cc808f0abc30e402985d20052004c0c506760024165809905a21fe404c800905a2011c152802900160d2c1d383990596035405486c100a902a602580050e7e102c21e868b12ee142c1e685c30c42378c383889b058a1bec0db8ff8813300a40058009059602a402580050052002c0238009054a0dec20583a7087a1a2c1cc8099069e015c0f582b514ae355c6f0880e805300a4062c009087100a619d800900520f4416587a90096011c00482a5087a0e9c01483d10c7e00d4205868b07320b2c054842b05ee04640bc8609045e21242e385c5075209dc02580050596102c4bb818103d6295c5288a5b141239a468189f90eee41142ab81f5018908be02580050596102c2f691411eaa1cf42248a5708ea43d423185db1f6105e60258005081610f434583cd0b8609ea08cc3d111060b2a054c3d1110600ae1c8811880530cec025800500120e6402383a700520eac121840b087a1a2c16582a500560b4439f80d508561ebc22082f105ae013424383a90caa5abc41d8261046a593c0f792630c3606040f580a914ae178c81b833081ab0eac0fd8055952e015c15a402b80960014205843d0d1621b41f085c10302139c76540298096001402a82d1081610f4345839905961ebc22082f100560b5c026848707521954b57883b2492098411a964f03de498c2d19607001e06c415a8715205600a44fa402b8096001420582cb087a015416887af08821cfc345802b0d820f342e18ed30ee24502015c04b07220bc4205868b07320b2c42682f905f60bf415a80d50bda5ad4015804d0532492206ac0051eaa295c0f580d510fd015619d839900aa110407ac5b301330e4404c405580960014205843d0d160b2c0fc805508560bdc07a8c6b07d20144025800505ee0a94205843d0d1625dc28583cd0b8600fc3b690c713ea298c214889a80ab012c00282a50a1a102c21e868b059625dc1a7818109ce07ac52b8a5114b628247aa90371a0627e43bb84af096e001434580550662179c7654055800a213401696b51276272496283bc801301545ee80091f750156023800900aa0dec041800b02f22dbc5e5838302321ec46094179808e0154041800b06f600240bc838302325a5210fca97173d046611f81190876475a02ac04b000a011c00494d100aa2a8460c9353180e2dbc42e8699148228fc5248bb7174234fc8a18d0318e227e40f5887f10f61f0c19d83dd07d21cb460d924f1502155c00892e1076a15245c4405580120d54b4a8005008e0024a68885d148234fc0bc80550006069c3db868b059e2e5a02ac04b0012044a013c04b000a303c6178d03208a2ac49b182c917e90026023800906f6020c005802716ce2f741c1809918a1009e02580090016011c041837b004e30649a98c0716de057c1c182f10132304c36080551836230442c837c80ab00145f68c070c822a849aa822d112e1e2c3c39296804f011c00480830016009c1c181fb067601520fdc6c107550156023800906f6020c00580270706026402a915b0012011c041800b004e0e0c3608009008e009c041800b07060dec04c8a3902be1eac002868b05e22fbc9b085c30eda27d4531882a82bf0014345831f063a360c86f40998b6e14aa013c3f506762de40058099004e0c3c1898f6081333f74005402780962db43208b770d1629fc041800b01322da422d8de10f720b745a080eb25c50026023800917ba009c62883ab00a3175c0a9402780122f745d7804b17ca2d9c1a3885c8013012c0028047045e00245508c1926a6301c34c8e390c822e845208a3f149234fc8a18d0313f22edc43f81eb10f60f741f487c306761cb460d92d1249e2a042ab8bed00220f849708c13076a19645c44009808e009c21a833b004e508c0028047004e21745208d3f045e00249a6861d000a21745208d0d07c205fc69f8f7503f628fc0af834f08f900260258785008e143455880090775009e023822f0a1a009c02886411471014619d804b000a21745208a3f149234fc6bc8d0313f201540fd8f7500a2515c3d58c092892308cac78a810aae087c38e871480a30014025885d148234fc7ba81fb1a1a213417d82fd00561eaca2485ec804f011c01383ab0c82150cb3d40278676) (q (ReplayFast.packedGroup 6 0x187c15a801909ce10bc1cc802b085600ec1e882f706fa25dc0578a5714a2296c50490371cd2119468184e1001a03e414183e923e503e61be83eb0d2204942ee80c903de0ea43268363021603e411e8239257d0a0e141827f0d9e1232006c68f096616a43bb893503de07d424a800c891b188c19c842708150a0e388840d08361fec31190f508ea09fc18b83110aaa436a057c2f70c120df44bb85e109aa563c7c487310d0e09fc141815d14ca298c504903708ca1ddc19880af091a25120aec429040e103420586cf02b9187e000839905960df4001897d14ea295c81b8cd1159e07bc220802b018b10ac0628f128c370b2c1be81810eb60f841518139088108be3c287ad0f5e0f4411784408867000c4be867b0f1a3c4a04cc37d0006298c2cb8191083651c4215400d8c121784006809906c50a0e2e781ef03f211041b1823d047215bc33f867d01960534451413985e204e2002c0050505016e002805a806f001401b40f3800a03ca182c00506090d5e0028356836700140d9404b809610ca30cc0051055086e002821a8667001419942d3800a0b4a25dc04b0975160e02585828a9300142a441cb800a072a30bc005107918460028a808c1b001457d455b800a156a278c04b09e1182e0028efc83d700140f5448d800a12322fec0050c1917ee00291f08bf300149964023800a008a2f5c005137d179e0028ff88bcb012c92b45e3800a339a2eec00518d5176600291e4807f001401f45d180961ba2162c005058916de0028d1e8b67012c9f945ab809639da2d3c0051d2d168e0258db0812f001404b45a180963bba233c00508cd167e00287c88b370014b004591800a33922c7c0052175162e025861e8933001424c4581800a3b4a2aec0050ab915fe0028f748adb012c749456580964d8a2acc04b275d155e025948c8a9f012ca3c446d809611b22a0c04b282914fe02594488a67012c36e452d80963aa2295c005290d149600292968a3f00146c540658096019227dc0051d9513be002920889c300144a3418d800a063226ac005234d12e60028fde896f00143b644af800a45ba240c0051bc511de0028d6688e300142ab422d800a08b2232c005139d117600289a0889300144e64443800a41ca21fc04b206910a60029044883300147e94417800a365a20ac04b1561103600288968817001444c43ff800a1f621fdc04b184d0f5e002889a877b012c20a43b980962e421bec04b08150de60258b7686ef012c5f24371809630821b7c04b181d0db60258c2e86ab012c5e9434f80962fd21a3c04b0d890cbe0258416864b00141dc432180963062189c00510f50bae00287d285bb00143e842cf800a21f214fc005110105460258b5a81eb012c5d440198b9e0a7c00888c30dd60542000c33b00022edc07a8018859301f4008829f08ba004a163c69b11ae09ee36c836a803300045db804b000a00046038c19183600645b7800904f602849aa8bed10ba3fb45208a3f26d6000c6818ba1113642ec20d82ad81d20a7e13180112512539c1ea8285062e01c42a680bf002509ee00080191826002493c822f2da109de13180112a61000619d801928461eac00042638d460ff2130c6c7036908d600883d529c6230c0c7c56f02a3152c0da400182a2063c00c80090bc22dc4611800124f25a54117c2f10c921b041d48487111a013432a82350b1500060028aa518124d840508bef10ba290451f8d6d1a7e35e46818fd52b1e469c162827f045e000434b422f800a376c6818ff929f506de2b781b483271a1c0fe418f8f5603d400c8bb881eb03d400c879b2d2905460258019286d00a646b91a9106e20e42da8028823355340fe82eb23924d7c1778cbc81eb006493c40c5843a0d8a00cc33b003101ce5cd8aa31705006600c8c1b00e63e4204cc21d0166282a039c01900e603d45e04073a116006600c8bb7023200640a8804b00120264062841500e60d520bcc85d148205de0018b9480f319145d640738bc2143401d80a110ba29040018b9500e61d6c406818f032620343ad807d0ce60afc03c907f017e19fc06e84ef018d01ce00280a110ba290469f91a7149227e451f8ddb140e18740f58fdf07d62a2c5d88bb5177601ccac787410eee043c13f40c5801203141aa41518032053e0258bbe823300645db80192d75044e3f3817710720b1c17940f18eb620343f385bd107605447ae40198096001404c8009036e044c5508c1905e200ac5c48019180e046401d8bcb027219147ef885d19b20fa41f58a41147e2e8469f8d0318e23e1482285490d1e0abc14380f11829046602580050032301c0158b8918322a845f69355014221741178a41147e29246b68fdf1a7e340c4fc8fd507d23e146cb868f08510066004807d04c2012c00280090d3600645e58c190232235c1788bed0c7a3f7c1ee957e822706dc04c811302f2002403e82f10056098c01d8139034e053c42e87b70c622dfc39d80f90d8e15bc2818191047a27f4727844d06c6214c188926329c5053e0028009007600ac5208a3f1a7e35e46818c71234e563c398814f05ee41142a49457050e03c43db8419055e2f3a131c005005605e4050885d08d6290451f8a491a7e340c63889f9234e08bc43e83eb04c6563c07a814f208a152423b426382f203d40d3422f85e218747ed8fea8227044c0db403b9346) (ReplayFast.packedGroup 6 0xb440e4856a804b10e412782d1087a0a944bb837d0ece00941d980b3079a07c4217800700425a9c3a38a6514c6284469f8a1d0e6222cc752809905d60a1c4af8a15236e35bc27287c0816700941d982d1087a25dc1be85e10c122a5c215822f05ee10bc00380210e8e06645328a631cd2119469f8a1d0e6222cc752809905d60b7402f895f092a46dc4a180b306c106663a382f70bd610a47d4848d084e0c0404c8a5714b240dc232897923860bac195829b07d20cb204cc7311166066203cca41147e34fc68187310421009617882d1087a0df415a800314c600941e696a71f0e10bc3fd81f8804b0ad41be800314c60b44012842f0042403433d8454804b173c3aa86d31c9a3c84269809914fa1b1c05f82b28033009409d8019004a061c000911700f2028442e8a3f1a06049406ac3bd03ae03a44f4858e80f3009401c8025030e006488b800100f203540fa40798b9e0ef451f8d0303ae03540a78a3f1a06290469f81dd00f211ac5d687b104722dc20eec30f0b9e3d4458387570b321aba0ebc1e90ff6103420586c7083600440ee83368033009409d8025030e00640eb80390002445c10580a110ba28fc9378d030f662d5cb538b4c841701f41648263043202fc03841d7800200940c391170393134403e8b070ef6214c3ab878306222afc10a83f107b1006601284ad004a04ec0128187003200f61b887b302a1006600080d50182000406a81f50002445c06a8a970032072418a81d7147e340c5208d3f0472000406a820b0eae1d64188803d2ab908e63988c1d1716084675288b302ba09fa105c0010b9e1dec3be8f2109a609dc55f928900e20f646dd831083eb21740e4c64509be099a06ac4d10471009600080d5077a00940e48b7906f22db45b48fed0ff607a483441c981aa2f0406a814f004a028442e8a3f1a06290406a83bd0002000c0e4812503e30a0c0ebcf21062d072629681f10911050e1b88565201a0fea092c2111775009606a83bd000204940aa800101aa0ef4092802501bb06241b84025800203541de8125004a07d40828239024a134c26580dd0b9e374c176827700e1037618b85cf0eaa072453e8e4d2352050c06e88da820b11340bc4025800203541de8125004a2e5411c84d309960c3c2e78e4d1ba60414176807101ba2092092c4d10c9230f41e58a21135a01c40eb825f2cc1035600082f101aa2de41bc8b6d024a2da47f687fb20d207e63aa8da504f1049606a8b712dd2049400040d5800203541b6837103f21594050885d147e340c80683fb0eaa36940c441f981aa0dc4000812503131ec41aa40d5800203540c481f904f6134c265831704160a0e6e68e4d01d109ee06a81f900021b4c0c4807d160e3c8410580d90d46181213bc14704ed082e18b928905e239346e9831107b2538c1ea95b904160a4213bc0bf08f5043e05f810e807b1ff401e42398c9a0f3a117c7550da6393479084d3062e29f40a1857a83f309040004189831258640fac00314822174060864517aa2f342198b7e83333a9413f418989a21b4c09280a1062a21745208d6d00062e7c5d58b7b174a06245cd4125987a0f2c510810f8d4601c206ac00101aa03e618784311c9a3c84074942501b23c7c063877b0286134c53e40d581aa009617c83e30006290442e86310142173c07c85cd01fe00943438b170192167a07cc94912e60324343859e81ab2e8c3d88115172d0036528829e80030cec0878001054a10e400680010596002446b80f908820354252410f800210e400082d1001a0b2c3d6819907a103e6000800d00121a6c03e8399005610ac07c82b5078e232207cc2f705e20df4001842112fa0d741af821d01d60d8c32f83272afe41d494c40af88623bca051c69b04f5003619d8001001a10e201dcf65022500c6406875b03910036000800d079a142c152843d07320b2c1be89770012178401d8107056a049407c842f09ce00c45328a63141240dc69f8a1d09e21354ac7873107ba017c170827f13522484087877704720b2c00485e1005610c4187844107a61eec136848b07fd00c6000800906fa0a94006850b079a0e6401d8107056a049407c84e7085e0b2c4bb85e10e220b1420687fb100202bc52b8a59141240dc4bc80a308560bdc20c8465091a0d142e485cb12360ec40fa8031065a0facad440a38836139c21782b507320b2c00485e1005611040fc87bb04961ddc1e8830f1992028c1ff875d04da0bd2057c2a50a161034004837d087a0f3408382b50732049407c842f0e22106c16589771f12081c343807d08321f3c215403b879a142c152843d05960df44bb85e105a21cfc3d6803b030210bc01096a71e062994531868f0d22282469f8a1d09e2135464a827f00be043c4d490d4807708bc15a873f0a160a9421e837d12ee178407c87f70fea1dcc01d8a6514c640dc69f873105c22484057823988560bdc22495a9066102be05782b4845f1ebc22087ad07a20a941be8433022a10aa092c04706f9041e152839906fa06440c3802b085503e607c8f850d0e0b2207cca511a0600ee1eb841b007502be03e82768077163c156400d80020a941cc82cb06fa002411782d10c36187c15a800d088207e43dd82a307a21d7c3ae92dd19ba13f4083842b020651ec6df868705ee0ae41ee85dc801b000400482cb045e0b4421e82a50c36))))) (q (q (q (ReplayFast.packedGroup 6 0x17a040c3a7087a0df41d5863304862a5c0408a631a7e025c003925c810310ac1be868b08820b442f58429010210bc003802103361d1c92e842709f6295c2e285c714220882040c4290bd6089c345809712fa326c5058427060224a44a580810b3d025e3458d3f0e5e02061ee85d7033a00f605982e90add00e60538bc1004a00e400c8025014e02040c38097007904ee00885d709c6063c0d840978c82025c5ca40a7804a04ec0128039004a00f400c8025030e0204320885d00020a8405384ad148234fc345872f07ba0a9c05c86411a1a352452489f9147e340c3b38731008606645f78a97047106663b38199148234fc345872f07ba190468680af157e28ac2f68a970f6644d2012c019004a0a9421c83a7087a0df434582d1073200040e681cf076607a4217800700421d1c92e8ddf14ae296452889791a060bac16e85eb1f0e403415e8539079a1b1c36886fb06b6175c0da867d05ee26ec0a3856d095e01c42aa853a83d30bc421e837d0d160b444bb87670eaa017421582f7033a0f342858333045a10340eec41b0ff602aa0cec7550bae017c1ee92890bba0ff40f788a480bf175c00880b3219a1bac2b7819d1186204c16d405d8eaa10f41be868b12ee1d9c54b83cd0a16170c02f8a6514d208b47aa8de113f20bec17e8ecf00ee01720e7c43d06fa1a2c168839900020ad423182f907c6000c0078a5714b2167c53181ef12f2033482185eb1b8e10bc01087471f5212bc211821a839b0bc41d3843d0c620eac31f83d10752121cb57804d03f6076c126809311560e82012c01900021d9c0128c2317ce0db46088ab50b562de40e786991c722eac5208a3f14922f046868d3f143a450c63889f90ba21cbc15383dd0452010c6148747117a23dc4cc89b90aa617146a08a97172608ac1ae8a0b032a10b403f87ff04e21572021c7c30e5a158c2b3870d0bda1b1c2e080b2804b00945da8019004a010c21a8baf012e053a0d8c30f09c6073400a843f088a0f5204bc85d00021d9c1508b63148234fc345872f07ba0a9c51f8d03149227e423886111a1a352450e83b3228608a45dc80b9176201545dd93bf0e8e1ff40ee4055949227e45208d0d0f861cb400885d70ac6159c866870d0bea1b1c06481b50a9a0c5c8fd4043976a10d442e8a411a7e2d8c016814f0d1614aa016c37700062e62012c019000200941d9846f00aa0eac42e8a41148e28fc6868d3f1426340c6ed817f008630245b6836f17d6361c2bf92d10bb2025c5c38167201e302c3a38ea511ee0b4c149960f0059059e3aa805e812f217451f8ddb1a06179c5208d3f0afe35e432c84670dfa2b5202fc43102cd010e00c80550756217451f8d03004a11bc1d982f100021d9c02f8043028602e40cc8b6880870eac42e8a411a1a05fc52489f9147e376c6388d031a7e1f0c0d88371069e159403283b900860b141ac809683630044345872f0c320f7436390cd0bbe02ca02fc019004a11bc02a83ab10ba2904686817f149227e451f8d031a7e000421881e902861a2c15080b90e5e0a9c5b48bef17e20f741f588b329b2017c3d881b1117d07a62188a3f1a061d540b3c0ab00221feca9894a7081a15142ef826080ab0064012846f000201540b38a651ada07a442e4167804a0064237805502ce302c8078a9d06de2db460480010936415c0f4885d1482291c69f8a130afe3a74752827f152e2e1c17b865911ee16242a9822b1add07a61d982f129a2087c1d4865505ae024c2c185b90741059e237805506de2db460480010eaa059c42e8a3f1a0631c454b8b870cb217e430485d70022008c20d80ab102615bc0e681e9016502ae00894a70fce1f9415f83510516152c1f980aa82cf0ecc17894d1043e195416b91ee80ab182417880010ece190442e8a41148e28fc5098d0318e2059c20a837906e217ac02a83fb0e8e40347d486d1152e0ee417b85fb06ae11241818d6f0b8a26c43d884ec80ab29244fc8a3f1a0619043aa85d70022015436380b30cfe07a60da85712511015620686190ff61a1c02a87e682cf29244fc8a3f1a06291c5098a411a7e3434320860907660bc492e868b1a92175c308872f08e218641ee82a70d8e02cc54b819916e62d7c5b887471f5222cc32c835707da0c0c6b7816713621ec463685f48333290469f925d0d161cbc1538641147e340c52489f908e218446868d49143a450c114823903321d1c3fe8fa903bb23dc03c80990df617144dc82bd0ab906663208d490e5a2e349278659076902ce00881b50a9a152c18b85f2804b00640cc8025075621740e480b316ce0de40ebc0b916d102ce1d5885d147e376c68182f901660dc41a7856506ee1694206878f09dd07265cc80f501722e6a0cccc0916da0dbc5cf800314822174060843303f62e1a012c019004a066453f8b6706f22dc45b08b731c721a2c32082a1148228fc6b6845b0dea1fc469f8d030d9e2c2c2478fa883330664059837107f60ddc320885d147e340c7d485410f621b041aa41999732153c07a84a3150e2e8c5d28e390c221d1c5208a47147e072c6868d3f1426340c367809929163ea44d5833904521ec416090330891009600c802481671a640018bdf1482217421994d103f62e02012c0010eaa1b4c3be8e4d041e44c49e4854b0a8a0ea41d04019803210e400c8001073200940c382b50882) (ReplayFast.packedGroup 6 0x55412080310085015634d807d160e4a7a021c85d03aa11a431e8602807b00c442e4025800a1a6c000824100fa006400f802510ba290401c803d1756000c5bc403d947e340c01893ed16c100e617880b711ae4a2413e40258c62009476e908f1b7614d2018ca4100065862012c8d70c6244bc539401f816e1a6c03e8755005202a453e401985e21a6c1c881c5001f235c0e8935f090500160028439000a0df421e801f074e1a2c152800100321d4c0078187056a0abc0618007079a0eac285925d0b863ccc52b8a5114b63d546f08d0313f23b3c2f382c50a22016a007c37d087a0e9c345839912ee00043a98767012e001c92e8a5714b63d5473489f9001e2a8c053842b079a0eac17b85811e66124c8a4400f85e20e641be82b5001e07bc2f480c4803f001421c8001000a0a9400c801f030e017c05982b4803f01f4000916111f60e641be875305e229f40158039017e10ac012850b0322146415a4005803e00145da401f800a2f04002814f00320154028885d148200f400280010086007c5d780b91761007e02883bd0bae007c0f28b6308d600c4032401f8bae1d4c09d80ad0dde007a02ac03d000a000400c9161029e01544b48b5c80ab000400c803d00be01f4002875300aa028442e8a41147e34fc681967d1ea211ac5b18bbb013205745be405580fa000400c9161007a061c0028081020a3d8201ec00517820064002803d029e014442e8a4100021d4c3b3804300aa2d8c028885d1482010c000807300f211ac0b98175177501e6028885d147e376c6818a411a7e1d4c6cc830f188e04f47a78fcd0e5e05346b8407390ba290469f8731147e3d941e2846b0d1611f41f4872e80ab014470185d713fa15bc00a81a1029a19fc0da8687087e15c41a3815716c6290469f8f850e5e0a9c2358baf00aa01965be80791775010e69f852b16c61a2c016403d800a2f04002814f0002006447d875314fa02fc03e8005004a028442e8a3f1a0600f406a8518807b028442e8a4102ee2d8a012c00111f61d4c53e80bf00fa010a002c00518222a741b78b6d000200643a9802500a22f6c42e8a41147e34fc0018d0318e2376c2bf8b9f007a0abc0618c0b17d6361c75285e715aa152406f8b86803f0534166801f0a1d00f61b7805110ba29040018b9f17b634fc2bf8a3f18e2340c54e8753012e2a8c60580a7170e3a945f58d870a92129a012c00500320004012818700be02cc5cf402580fa00048b088fb06de2db43a982f114fa00e401280bf10ba29040018519173d001601e837906da105400080190ea601cc1bb805110ba290451f8d031bb600140c380f5055e030c1fd834f0aca16cc03285d9082e0b142f383450df60bdc30680ed0b4e0ec2002c05110ba28fc6ed8c711a0629041bb836d082a1d4c04b83fb000a09ac07a854905ee029c1a785b300ca169c0d9860d0ef1029e4fe856f014d001651f8d0306ee1d4c8218167000a0d3a0b3c16103160ee2039c03d06da0064000916106aa191442e8a3f1a0601cc0c3805f016603d2039c07d0002458447d875305e229f40158039017e0ee4021834f1bf2146407a40439c0627f42b787cb002900f60008019008600f415780730ea6014442e8a411a7e030c0b38be70b562de46148d41199a1cbc18987f106460a9c202844882cf014442e816703ae2d9a0b3c05110ba063c000816708d605cc0bac61102e9063e5f080b917e105d603c83af039505cea7080792939059e028885d147e376c6818a411a7e1d4c1878431027a1cbc1ee92e107a605345198f4f0496005487c8501062104f6345949d0aae2a447f686cb082e1fec10390f9032a409206fc30f0a12177c1c982648187380c24888c309b2023c37780a680a30eac02894d0807b01cc0218187000200643a993c11ec2128c543885d00be072401e8491015a037c7df40738086000400c805f00e602ce03e80c301031d4c2488aee80e7000400c8043030e45840ef405f83c6289a021c00100321d4c02f808110ba290451f8a491a1a34fc6388ddb13f2010c5f385ab16f212f46c0872f0626450c1f4822918522eac3f88aa304762e4c0398ab51a822fdc371860d0b4e0f7a039c4bb014d010e000808110ba29244fc8a3f1a060bc43a9809700860ecc551846f08d61a2c05c823b0c321b1c0538bf100e601e45b440a79c06175c4618015029a06d433f81750ae20d1a021c85d148234fc0538b6716c202e45858b690316010a053ca411af233c4001803d0316072204bc80d027a05cc8ac40818756534431d81d880bf0bc400080190ea623ec8b08a7d0bee00ac012885d1482017c5bc84bd00062eac05f851880bf055c0009161017e00e428c804390ba28fc6818a411a7e11ac01e8b6116be2dcc8218c630dea22cc4f8403d9482000c5bd8079174900e63a9880d04f100962fb8631014208141d481bf01c612fc098401980020064012818700720e641528439074e10f41be868b056a11041688081007a10bc00380210e8e49746ef8a5714b229447aa8a1112f2340c8d8859b0bd65a9c80682bd0da21bec11082f7095d00f621e837d0d160ad44bb8767007a29945318a691eaa34fc8a189f924ba1cbc1ee83e9008500f615a8755087a0df4345876702ce10ac17b803d079a0ccc0ee8f86807b175c008803d07e64a2415f8545102606da01ec5d7007a)) (q (ReplayFast.packedGroup 6 0x20441b88390b764cfa040c8d70d420fcc0e882e680bf1d4c36c85d71c06017c2488065029a0f1c28786a1101a0afa032c753010a136202fc05f0ea6380c2eb86d9066a27f400a814d078e06d42bb93c92811017e2eb869b0c8e58742ff402380320014000802306da2de45d580031482017c5fb89eb00f62f9a018c6930fe20a7a011c019000a008c0188b6316c200040148b7316d20de453f8081012e026c5b3814510ba1bd49688a41147e343469f8d031bb617642fe85e715aa123c4019056804700640028023029e017c002801900460004032807b013605e203dc8fb00fa1a6c32f860122b24a7c071820880cb4584032405f800a0064018c0010ea600be2eb86530061008e02f802300f60ddc04b83550b1616cc0178038801f071446b81d10726490c15b8393038a235c0e8800f0e6e4d7c84d883310aa045c33e402f86aa03d417c800100520fec1a7841511ae1d9c127802b14e60ee42a083dd192602644be89e10402440c017821d01de0d8c0f78f9312de2634ace874d0e9e107204cc2f91af2263c2d3860d1f260c941e1829b21b9025e2de88d72a9a07f436f85771e9e464203dc07b000101fe3a98a7d13fa00540a080a506162b7a03dc69b00fa458446b81c506d608cc94f81d10dbe456428381db1b7d017e011808100f6290402f809b10b901ee0408023000200a46868d3f000600b40bf857f174a4dc45cd8e9d1d4a18dc4f5827f094e28fc03d807f1006340c2469057081a2dec20d86c7067a235caa68e7f0e360bbc97c915881031a6c46b815b06d5008e0118001066a0d543a98e030bae1ef40a889fd02b100e63de8150804700043a980390046346201cc5d70c6200c6208909480471c1419a86d911ae028c2eb86090006183c5cb885d147e340c638928316f617e42a4802308364c143de8b448053289c77189c48033006421c801905a200a40028001006200e42208079807a15aa02ac4cf098a4a24a9880af028e52a4188401f803e15aa027cd3f143a0c4c16e8687115100660148005000200645e08c23006200e4500401980520014000801916c62dc4018803912b9006601483b30032013c02a80791772053c5d78a8b176201a45dd85c325a227ac3a387fd090229045238a3f09de34fc5098d031bb60bec17e857f1d4a0b4c13f83a51add01e60278bb9009e50d400080050052013c02a87b30c9e16f42eb86d9168e1d2c529804d0e2e13e427a90311f1a01c40da820f029a0c4400a87590d0901560278bb9000a0004014804f00aa006403c8189000a00041bf807308d901e65d78079013621747868a411a7e15fc686817f147e026c1bf87552a1a005436f80110e4219fc0408577053211f203cc0791e19020627180150dbe06ec07d84c080f30dfc039c5bd0179015600887550db2175c33f81b50d0e1a7435085770a9a0afc14283170ff608941ed83dd0836498453e846c809f00a40028001006200e40278b55007a49b2027c001000a00a40188039004a0014014803d91ae55340e281fd0db61b7c2bb8667002900c63aa801106fe230c05594a72352177c1e3869d043215da014c019000a00a46118b79175604045e082a506da1ec45ea801f00863504614874708ba1ecc4b78b5d19a20bc40f796ae80530064002803106fa25dc1cc82d1074e0ad417c800313c2283c5318439007a0f4402a83cd0b8618d4272802f01b600a4217800700421d1c6b780f308ba0aec13789d50dae12c4143402980021d541cc83a7007a235c1be800314c600a420587fb247e1f9c3f28abf27921e02014c8d70842013c215844105e20e44140802880ab175c36c860907320ad41be870500aa4a0c21540558006298c4be82f9084219ec2709047004500f61be83e305f20b4400f8043085e001c3a3849914ae064c14f4031803200c402a80dd02aa026c01e4055806200640028055029e2d8c032cb95000629041e4405580aa0dc43d9879b02a1010e46b85bd0052231c0de86df05de010a02ac8d70b7a017c6868d3f00aa29fc5b38b7116c22da40a289eb0c6e17f451f8d031bb6179c8578ad505321bd42bb8b73005206f436f873680ab000c02a405f91ae16f4531954d03fa1b1c2bb840d0ff6464202acb9b173227ac3cd8054808715dc39b40318062053c0218155000a00c40a780430bae1b64304870500ca58640018a630dee4a0c02f4065803200c40a780432d0e0002021c03116c600c42eb80050db2019400280430001017e0018a6312fa0be469d805f171611dc2fd85f90c55010e32785d70db22a9c0214065a22e2ee421987b325062d0a02fc43316f9010e2de8fe10e9629f2018c005003e0554002801f01ba001400f803111ae175c36c80190086358402a885d0c62183c24e8f6f038a0be400183e30e6a25f453186870aee167c17780c9025e03acb37804f15a620e202aca410006445a021c2f1000a235c91f936905b24c12018c01900020014b43801f91ae1b64aa4858d118d006600c8439000a000402a801e804b1ecc3d88b48803f006400280010482007c012804316c600c406e40258d36000403e8e4d253d007e002800100fa007c3238dbb0219007e34d807d253d006600280010482015401282b506fa0e6415282d107a2000c531836911ae1a6c00c801f085605c421740258002090406e8005058e0004120802500aa) (ReplayFast.packedGroup 6 0x3e28094248007175c36c857700061bfa006cd491521002e5c180b9170100261e386b30029001636a84250b2d000e2eb84d68003000c21c800102da000e000800b0006003c0008005010610e2002c33b000a0004001800b06f6002400682b5061e1af494a8265102e0e54a12400d800a0004001800b00560e6402b82a48013001415280010006002c21e834b06f6002422a8107056a1af44319295102e0442002c33b0002000c005802b07060dec0c38b61061e1af44319295102e0914a12875d0a0223d487c816280070cec0028439000a00040018017001a0b442b580f6801b000c0118019000a0f34168839906fa09040fe83a70d0e170c01482b507c6010c21781810e8e56740064029807a000a011c003000a00040058009059600a44024005804600645b880030002002c01690b3005e0014b74402f80460fd2016c02316e2000c00080170f6603da014c8d70231008e0018001070605b400bc8d705e2000448f800a8007000c21c80170032000c28583cd05a20a941cc8001001600a41e8845f00461ed407b402385a2139421e837d004610bc0c08f3302920e9c07c82b48047139421e837d00460e9c2e1868b034601742f184810652033c15a842508460ed43054029802e0064001850b087a0b44152839906fa00040058029030e0ad412083a70d160154217802104a60c7457f40298a1a1d9c1a5824f070a262c4fd87c0802f000c16882cb0ff210e416580090002002c08a87af01ed000e00c800316e25ba45bc87ab16de2db405082410a1a2da4913837914fe00041bd814516ce1204345845b0f663d546f08b411d9e480c30a8613123a157c06480eb0f1635ac28f400380521d9c00083830032020c00580650006005c9e783830696016c23780c101ba02840af868b005a2a945f78bcd26c23074373822d0a263e1c79987c50a4900b60168a63005d00b63458d0d1a7e1cbc194920318a9005e000837b0016020c1c18029000600640328447002e1d54178843104f246a407d81b923ae04d412d877c802f00a4001800100160064041838300ca5a1a001c00100160064041838300520194050807b00060db46118c1117ce17946a08c2902be1d1c232845d14ae275439783290bdd000e000800b0032020c014807b0706121c10e850d00ca1d9c05080030aca0d3c1b7837106ee050c2ac83fb0b662994534874716363d5450889f90f2a0bec18f82fd00ee13a434685f0800700041c1800b285e020c24382370052264400c807b05220874026850d00ca000c187843107a63df4944814d114e0c42001c0290ece000400c80a100062a946048bef17be4d845d1853f02be08b4162802c800700040508003141e298c00b8a9d17d62e7c6058d8717b612041f187471f525674528857f1d4a00c42474017814217ac00b90af20860d144d7807f0d965a9ca4e802c80ff2fc45eb87471ade40342c28706802f2e6cb538ba48007005c0018b9f28de2e949b8815f163501ee03d805580aa1b4a03dc7550706121c11b82f12d5e01344c8879902525a14038854d284a04b2032c34b01f2090401193cf00b7037405080c12c32000c4f089f514c6410c0178bef179a4d8460e8f87058a20041a2892722f2145c8a481650e2500be3d88bc52d4e2f3a011c24101f20bc43aa86d31e421df472684d3284a036410780e914fa228414786c9235228dc011402980020e0c041800b00120454b4a40198002002c00c802f073200a422b84f3088100a6000800b06f600a2017c0190002002c1bd816d005302c4068401980b600641cc8001001610e41528a97005e0ad4014805680b70064000800b0012391c2b78439005f03fc54b825d0569008e8d4883a8033008c0008083001603fc54b8019005e00a47b0402f8002002c0418a9701fe00640118029070500b60018a6313ea36740c6805a805324ac2ed82f101fe15bc31780291f9e4d7a014c6c11256176c07f856f0c5e51c427f8db8804700240008083001603fc7238a970ade0066041800b114209741c18b6080030cec0004017805a2d9a007c33d11ae07141c99243001e024421d80fb050211fc0b482ef02fa1af4197400f9e9e3be400a40079cde1cba002c5bd0cd201cc529804d072e167481896c500e207042d84001800a000400c801700460e641be800100321d4c00282b505f20f8c03d818500ca0f4400786870d360e9c01783cd0c6a27742e180cd019e10e41be82b507c60be44bb8029000e10bc14f8a5714a23d542578465131a12c412b400f8046001400c807b00ca10e40008753005e1b7c04780910052003ca5585bb00fe1fba03dc02300320014464843880cb025c21c40238002006400280170045017e11e94dc802f020402f875300f6019404786df029a026400b968b0369005e3908016813306ec0a686df012216f433491690e660c5c34e8577237611140548f7b0aa206d46dd85de80cb01ec7a78065013202ac00a80af014615dc17188390e5220ea057cda10bbd028e7a7801501461d4c546871e8157017c3a980930b6a1b6c00b80a30e0215da054c2b10551005e3a985df002e09143f740a38ea6127a04ccf4f013208ec00a40998b6a1b6c20396c50aed01962de866922d21d4c70280648103235c02f8753038a00f404080990d3a2a7c2bb4099829a1b7ca5580a5089e045a040c8d71e9e))) (q (q (ReplayFast.packedGroup 6 0x205c88a90f9001e0dca048c00124661e242de86690fae45a40dd80fb01ae04c2045c00100820014022837b01021e241de8089016e002c000830706f6456405b87891fc2149c70287d70586091c84d80fb033e0cfc179852902610226002804506f60104b5e808180020c1c11f91da80cb1e2462c4045808203140208065008a0004183823f25be0bc4045894d23a2027c9388fc708110196020800506f6020404880ad00c90206000830704a90196020818b02c6028c02040458146058a017c02f000101060408f1501020264a35403b826a03f428e82e9090a120c1ee928d08361bc48dc4039800201f40728b370426043c00088af02350076000951300d60152003c0010bae358401e864d248a4c4c05a86870d463c6c76a81ed03d5001619d8001003a001c01d800506aa3fcc01c403b800a053c00080070cd60072003c005029e0014003802786a60c82003c005000e03d400e8377004e070c19a85a1069e13bc17f83b905ca0eea013c37706420db4028836f10ba290451f8d03208600ec1dc8161004d00ee681836f06da0d2c02085a100760d3c2b284170bb20c1201dc001060e0e2413285df018619c401d92a70d05001e0028321000e0d4a01dc25d0ade026a003c01d0002006c000807d071200ec3378044800b022400e80c1000a001c6198bac80170ef48ff88c4800f0224002801d017602bc00080050176534400e8089246602ac42e8a411a7e001c0668312800f000400280bb29a2007404492330156217451f8c711a0629044c78d0d01521d4c3bd80c5009612ac299800b26b6020c3f987f100ca001c05e84212206318c4c983e708ee200c0cb812a817b005c5cc81f3173501960009233015602a4032854e815f1d4c3bd93c9015d02ae06087531182198405580bc819b022400e8a3f18e2340c2f2854f018a168c789845118c5012e00080c50ea61dec9e492330182380c28d8a6d055644942a3804a818b000491985df1db501963a9877b279202bc2f2949d10f201942d1842118c60bfc3e38324818700041c483071c06441c2c3406580020e2418380c11ac21d4c03281f71c06111a057c7530ef602dc46b88c90dbe06f40578e8700e103067f98000817b38f412440bb803a0224059c00111f64a3405b807101ce02fc1cf811a815302dc51387990211026e0008389060e0dd4697862f087642d2044c089000a0d92044c00502c600041ce80a90112187400280b3013602ea059c001003a0e7405480890c3a001405980bb90ba12e452083dd1a7e07ac40d80b9a6a61edca8140b38bae18c402886d90e7502a6054800502c501d6000807d01ca39049b686051e3601d2054c0a9017239bc05940b980021ae405040b380020e74054807d01121874002801d03d60b3c34383dd1eda039435c936d0c0a486c78d847b092e01d433e879f028247da054c0050032058a044c00502c6022400e880d06761d6c0028f6508a61b34000880d0eb6175c6ec90f513fa11d495f921b0ade040c3a48629035e047c0634089800a058c002806f0039008e000875b00461f9c1a88f8324364f1c0738865011101be406829c80d300042eb880d0eb627f423a8f8121ea4afc90d81030e9202ea01dc001060e022c046853d099a16b43518578804701f43ad806f0d460a22002c33b003a00ec05480b301e2008c19a8069000a02de000875327c901a601d8669003a0cd405480b301e2008c2de80050ea63f84038874b0dbe1b6c7a789550029001630e806910ba29045dd8d3f062600145e040b380760074058c0010b7a19a41d1804d14a63d1450d84f70162035c4e840238076008c00040b19e9e4a7400a40af8aee1b7c2b44005897205ac42e8a411a1a020c51f8d03143a2e541f28bb1175e00142e18ad5058a200c139855a80770cec01d40ab902a074a01dc0a9007602bc05580a9003a0f84201801d2bae295c6b6805110b902ae054803b015602be5e080a110ba28fc68181e1088502ae00e85cf02a500ee00080a9077a007405580af014221745208a3f1a1a34fc681803b2bae1d4c7f990f327ca12acae8935b0a420944296403b8eb6203401d40af9fba0072055c01d00024584183870901ca0e341328ac680172e4c0058b86813f027c000404180020c1c1c482650eb63e0470287d709ee010434040a98002007400d80a380020c1c3c488f4803b0cec00e409783fe368c00080e51cc24eca03fc07f00010076040801d177100a6000875506a2486c42b90190bbd0076040809701022ee404087b1175a1ecc00e8081168e13ac000401d81022f0404083bd00522ee4051801d012f1ecc04b8b470002048401440a38002028442e8a3f1a0614b43fd87fd17761d546e48112803b00a404c801d000102662ca8000804701f401140978102577a04ac5d70eaa0112047d0870001020e0bf8a90810300040148723004a01fe019801a80f715e41cd860480cb00041c49233013a0964250877b09920e3a019c00107120c1c04e803280bb00041c4830700fa424c25084d300b71a8c71b4025804a49ba02bc54d22610156000928d00e20d1c1098001012a0d22022cf53000100f6000839f0c9a245a018c69507ce1cba017c04514a500b600086d911ae07141cf8653027e1cd2014d27928d60004043969480471a6ca4140198002039498b80bf0d46174a00bc31b0001) (ReplayFast.packedGroup 6 0x2048ccb700010236328800081131c8c0004087869a0002042c9030001020e97a8000809301240004081861a000203fcdf1000101ce90d800080db3db40004067810e0002032c68300010186990800080bf5294000405ba766000202cd3d5000101469058000809b33dc000404ba0c60002023c9ef000100de0738000805f0394000402781c20002012c3070001006e00b8386802b0d24000401186120002007c3ef0001003620080008017084c0004009873a0002002c39f0001000e19d8001001e001418480030022009405b800b246615dc2ef90f300120efc23d400b8002000c00283090022003c0128753016e003400540138002009c2ef8f3e80230c64000400f80020014001800f002216540068f1480231d4c05b80130aee0022007c003001a001400083bd0b2a0c240078755004e004480181130bbe035c48791a8801f00041de800f0b2a0c2400988510eae1d64873831107ee031ca758f632b7a0fe475586bb0f7d004e0008fe127ca0fe4038814701c205eca75400f800202747f0844a8007000c00696bc801300041848011004e0022001c003001a053a001c003006d00262ef80130012151409340038002006c0028309002a23cc1d1804d016219a42de95af14a6596c29b8071092e15dc2098003008e01cc83c800f01964cec1018133068203241ee96a90002187402686690b7a14dc25580b1000a0c244798acb005e05bc2e185f11b3e40b2023c6d9024500be00080b1000a0c244798acb005e103a001c00107460134b2d95af00e202c40018011001e01ca00dc001002a13ac00d4015801a00541b24027800200440134037801a0d9200dc001074600141849695207608fc0324015801a2f04000801507460134b2d800d04d20ef400283090766011c025801b28d6150c02f8f45052244241ee86f914ae29440f08f551bc2340c5d88bb5176e0f5c16280830b8600dc2ec85e70df5006e00080050022009c000800500220c242ef801b22fa538c6b28d6908b206d40d487e10fc6153402c82be809700040068269175d011e02886ec804f0a34866876302520fe200ac001001a09a40268a8f18ea50bc1c585df1596011cb5483bd002a009c0f54047a6a61eac29f402794a2340c092401580020014008801b1aca111400a91a90a45006e000800507ba0fe42dc8005002215141fe8837036a1a1c3fd86c715fd0036000800507de0c240068ec700fe0e7c030834310de035c26490f30049003600681630002006c006c001010e009c000800507de0bc416f8087294a0e7c40d804b2d2a3d3c551808b034e02e4a68846f008e0c4c52b8a5114b63d546f089f9001a3e5402d806726aa2f2c796847880cf1edc5bf9593006e2f1202dc0010bbe0c2487a809101ae175200dc01b014649e2025c00105e20fbc21b88c112f5010600085d707de0c2411a40058676001201dc0970001003e34e86db0a7a0292002c001000a0104007803b29963fcc002803b001e010402594cb01620d92025c001000a003c01d8bc1299601040258ff306c9012e00080052996053c1bd85430e12165402681e100be3d14b2d8443051e298c69f8a272bad00ee000800f008200141bd804b078200ec0e2805b016e48cc03388171e9e01b42dd968d21e652ac26481ab01ae05a2036c001038a4d1c038893f01c205a2033c8d71f4a0004919934726164c3a02dc001001e012c04c403b8002012c007800500363584020837b078200ec02d844704b2058c05b923300e243cc72984c901ae047409b867508e5016e059816280970104002837b0096014e00088d705e24c1440d928d0b7620e4b308f4f035a52aa025c00f00760104060804b004e0bc402d806f0c3a3e5402987fb1e9e01b420d8f4d07ba1be45288d0300ce2432036c0b91bbd014e02080c100963e5404082f1008220ec2b98575010a012c98d800506f6022c007803b00b6111c037806d018202240dc808d0eba009c2ef84a909ba014c05c81ea80a7028452b8a511bc2340c486847900a6264c3db9592811b000406b8f630261022600a8593047a36fc95888f101490206020800f009600141bd806f0116000494682f1107616fc04993e1052e24640df957100e1016e0078041009600141bd808b05e201ec41d8f4f0002240c04480010102131c02d40818002039490d8f630101022600081b901ca4a342e98f4d034a02fc0c1407b8002240c072807b0ba616fc0df93e11bf901ee00085750ae638da025c001001e006a022c00101162acc022928d011a136c7b6870309ee0eb4261882f0f4a14c43bf825b04463c941a44045800203a42dc84cd0d4601ea01dc001001e00141bd804503ce006c6b080890096235c0e286530075012e000800f0036010404d803d0095026e000800f008a026600d8162811305441c083b8810b205c2d7883a808b0104000800506f6022c04880450bb60214429921b13fa140c0448014812303f425f95bd1e9e390a042c00506f60214045cfab0001021600082f1008a00141bd80851e9e005487a88390afa08f406b8cdf06860834230829523f902162ed80850a060226377862e810b000406b80818e92031a022c8170a0a1bac733400f80020104002837b060e011404087890116022405b923301223584007909b010a0d9c0dd81c702d201c406b84c921e5003e0009233060e)) (q (ReplayFast.packedGroup 5 0x27400883cd0a160eac2e18017007e3784747861301921374009800f002a1e940ed91e08027000c00585c30d1610ac15a80d31bf212dc53140118cae175c27e8204801b000c00683d1004a0b2c004809f25be220a006c0a30011001e0018439001202cc00184390676000c0058011001a10ac02f82b5054a1084049843d0026001c1e6850b1bf255ac53183dd1a7e021c7c2868700e9001e03e802f00120014032805f1346193408580071ac204cc0488f4f043a2542009c0030012060440680228023000c004800d00b2139c001800b001201640c0842f010a024c21e82a5000a017c02282f108560ad42108019079a142c03d8df92ad620ec53183dd0ff63d3c0368f4d10ce013a006c003012610f4002802f00120094024807f0056028c02d8fbf001a496401d804d25d2025c1ba82a5079a117c26e841b01d616da004c33b000610e40018009003a011c15282d10112110400f8013085e06040018747001e004403c843c802700740098046803f000c00e8047054a004c01040098006007402382d101421104004856a803b000c21c8003001600741e68027074e170c168801f085e0a9415a80290856034cb3f40298006011c044844105a200cc2b5402780060a9400f8021008e022422082b505a2017421580d30842089c2c8837b0071007e00180270ff6007c02387550112110400e82a505a200a4021856a8053002c00183cd074e170c21e83ab00c5009e0148046803f011c3aa807d0096026c26586d2803b000c21c8003007a011c0448441054a0b4400e800f008210bc0c080210e8e007c008c003001600441d3868b24ba377c52c841b12f201841e9401d800600f4023808908820a9416882b5003a10bc0c08021004e007e00f843c804f000c01b800b0e8e0e9c345925d1bbe296452889791a060bac2f58275076e14bc2b084fa803b000c0058037056a00f41d38047011211043b382a505a21f0c3aa80950856034c113842100de318c2c88a6306f634fc4c78031164e00b421e925d0e5a155402a801d00d6009c039805100ad01be02387fb00510076002801c807b00f4023406184da0baa023c003008e10e2003c003001600bc00282b500c219340038d610266295c0758e691ecd011e00182d10596207c00182cb05a2019c3fc4037800625da005c00306f90026268800b00fa0022005c0370106023a004c00b0c09000600780110012029c045875d008e0c440004059813201ba005c6a3017e01640058070809b01fc046804d0316091410b400191160002050c14b0001027e3c48000813b0f04000409b955a000204ccab30001025e3038000802f005c22d40938d72) (q (ReplayFast.packedGroup 3 0x240008753054a00141e6850b0756170c71d80171d9227844fa8f55058a179c2d2914900ee145430b400580120004060808105a900060018439000600041658009000a014c22084a5001b00142de954d046212d2000c003001610f400383a7001e0f4431f80350d160cec006842b054a00041e685c3007e3b3a000c003001e0f4416588830016000c304843d000e0e9c00783d10c7e1a2c19d800d08560a94004824f027201a492e842f09ce000452b8a5114b60ad40698e691a0627e42108c6309f610a423886230b8e261c00d841e801f000c00682cb000600dc0058009000e0e9c21e868b067610ac152800500ce) (ReplayFast.packedGroup 1 0x610e4003800500120004057800d000b0cec00180370016001c1d3843d0d16))))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2458208 : (runProg 6 (evenMask 217) (s2458208,get4 s2458208 0) p2458208).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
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
  have Z377 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z383 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z386 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z402 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z403 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z408 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z409 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z411 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z427 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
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
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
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
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z558 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z561 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z562 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z568 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z570 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z571 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z572 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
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
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z766 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z768 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z775 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z778 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z781 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z784 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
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
  have Z850 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z868 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z871 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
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
  have Z909 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z923 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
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
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z955 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z966 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z989 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1017 := (m.upC 20 0 [22, 16, 52] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1031 := (m.upC 20 1 [21, 22, 16] (by decide))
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
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1065 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1073 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1074 := (m.upC 21 0 [17, 29, 5] (by decide))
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
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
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
  have Z1216 := (m.sepC 24 (by decide))
  have Z1220 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1229 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1231 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1232 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1235 := (m.upC 24 0 [28, 8, 56] (by decide))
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
  have Z1270 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1272 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1280 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1281 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1300 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1301 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1306 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1323 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1325 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1327 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1328 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1330 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1333 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1334 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1356 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1359 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1360 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1373 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1374 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
  have Z1377 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1379 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1384 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1390 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1400 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1401 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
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
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1439 := (m.upC 28 0 [30, 24, 20] (by decide))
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
  have Z1545 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1546 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1552 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1555 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1558 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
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
  have Z1582 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1583 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1615 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1624 := (m.upC 31 1 [29, 27, 23] (by decide))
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
  have Z1649 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1650 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1655 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1658 := (m.upC 32 0 [36, 40, 0] (by decide))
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
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1717 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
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
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1745 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1748 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1749 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1757 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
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
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1804 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1805 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1807 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1819 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1821 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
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
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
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
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1946 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1952 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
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
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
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
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2072 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2078 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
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
  have Z2121 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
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
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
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
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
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
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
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
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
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
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2723 := (m.lowC 52 0 [53, 54, 48, 36, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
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
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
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
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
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
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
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
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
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
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3485 := (m.bitC 16 4 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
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
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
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
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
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
  have Z3896 := (m.pairC 1 0 2 1 (by decide))
  have Z3897 := (m.pairC 1 1 2 0 (by decide))
  have Z3898 := (m.pairC 1 1 2 1 (by decide))
  have Z3899 := (m.pairC 1 0 7 0 (by decide))
  have Z3900 := (m.pairC 1 0 7 1 (by decide))
  have Z3901 := (m.pairC 1 1 7 0 (by decide))
  have Z3902 := (m.pairC 1 1 7 1 (by decide))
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
  have Z3933 := (m.pairC 1 0 59 0 (by decide))
  have Z3934 := (m.pairC 1 1 59 0 (by decide))
  have Z3935 := (m.pairC 1 0 61 0 (by decide))
  have Z3936 := (m.pairC 1 1 61 0 (by decide))
  have Z3937 := (m.pairC 1 0 62 0 (by decide))
  have Z3938 := (m.pairC 1 1 62 0 (by decide))
  have Z3939 := (m.pairC 2 0 7 0 (by decide))
  have Z3940 := (m.pairC 2 0 7 1 (by decide))
  have Z3941 := (m.pairC 2 1 7 0 (by decide))
  have Z3942 := (m.pairC 2 1 7 1 (by decide))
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
  have Z3973 := (m.pairC 2 0 59 0 (by decide))
  have Z3974 := (m.pairC 2 1 59 0 (by decide))
  have Z3975 := (m.pairC 2 0 61 0 (by decide))
  have Z3976 := (m.pairC 2 1 61 0 (by decide))
  have Z3977 := (m.pairC 2 0 62 0 (by decide))
  have Z3978 := (m.pairC 2 1 62 0 (by decide))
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
  have Z4009 := (m.pairC 7 0 59 0 (by decide))
  have Z4010 := (m.pairC 7 1 59 0 (by decide))
  have Z4011 := (m.pairC 7 0 61 0 (by decide))
  have Z4012 := (m.pairC 7 1 61 0 (by decide))
  have Z4013 := (m.pairC 7 0 62 0 (by decide))
  have Z4014 := (m.pairC 7 1 62 0 (by decide))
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
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4140 := (m.pairC 47 0 49 0 (by decide))
  have Z4141 := (m.pairC 47 0 50 0 (by decide))
  have Z4142 := (m.pairC 47 0 52 0 (by decide))
  have Z4144 := (m.pairC 47 0 59 0 (by decide))
  have Z4145 := (m.pairC 47 0 61 0 (by decide))
  have Z4146 := (m.pairC 47 0 62 0 (by decide))
  have Z4147 := (m.pairC 49 0 50 0 (by decide))
  have Z4148 := (m.pairC 49 0 52 0 (by decide))
  have Z4150 := (m.pairC 49 0 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 0 62 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4155 := (m.pairC 50 0 59 0 (by decide))
  have Z4156 := (m.pairC 50 0 61 0 (by decide))
  have Z4157 := (m.pairC 50 0 62 0 (by decide))
  have Z4159 := (m.pairC 52 0 59 0 (by decide))
  have Z4160 := (m.pairC 52 0 61 0 (by decide))
  have Z4161 := (m.pairC 52 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h32 h45 h52 h58 h59 h64 h76 h118 h120 h122 h123 h125
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u45 := negOk (f:=f) (i:=45) (fun eq => h45 ((cell (p:=z) (x:=44) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u12 := (R u76 Z527 76)
  have u116 := (R u52 Z2647 52)
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2458208 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),Z2820,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z872,Z3773,Z872,Z872⟩,⟨Z1518,(R Z4137 u45 45),Z1518,Z1518⟩,(R Z2166 u122 122)⟩,⟨⟨(R u7 (R Z298 u5 5) 7),(R Z3183 u58 58),(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨Z1035,Z3908,Z1035,Z1035⟩,Z1637,(R Z2326 u125 125)⟩,⟨⟨Z512,Z3357,Z512,Z512⟩,⟨(R u57 Z1231 57),Z3981,(R u57 Z1231 57),(R u57 Z1231 57)⟩,Z1784,Z2433⟩,⟨⟨(R u70 Z679 70),Z3577,(R u70 Z679 70),(R u70 Z679 70)⟩,⟨Z1384,Z4066,Z1384,Z1384⟩,(R u7 Z1968 7),(R (R Z2592 u118 118) u122 122)⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z2844,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z902,Z3806,Z902,Z902⟩,⟨Z1547,Z4156,Z1547,Z1547⟩,Z2207⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3245,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨(R u6 Z1073 6),Z3925,(R u6 Z1073 6),(R u6 Z1073 6)⟩,(R u65 Z1681 65),Z2359⟩,⟨⟨(R u76 Z567 76),Z3417,(R u76 Z567 76),(R u76 Z567 76)⟩,⟨Z1274,(R Z3997 u45 45),Z1274,Z1274⟩,Z1826,Z2470⟩,⟨⟨(R u71 Z721 71),Z3620,(R u71 Z721 71),(R u71 Z721 71)⟩,⟨Z1414,Z4083,Z1414,Z1414⟩,Z2005,(R (R Z2642 u116 116) u123 123)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R u120 (R (R Z2911 u116 116) u118 118) 120),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z935,Z3859,Z935,Z935⟩,Z1570,Z2235⟩,⟨⟨(R u65 Z408 65),(R u120 Z3299 120),(R u65 Z408 65),(R u65 Z408 65)⟩,⟨(R u7 Z1127 7),Z3945,(R u7 Z1127 7),(R u7 Z1127 7)⟩,Z1720,Z2379⟩,⟨⟨Z610,Z3477,Z610,Z610⟩,⟨(R Z1317 u122 122),Z4032,(R Z1317 u122 122),(R Z1317 u122 122)⟩,Z1883,(R u57 Z2493 57)⟩,⟨⟨(R u76 Z778 76),Z3677,(R u76 Z778 76),(R u76 Z778 76)⟩,⟨Z1455,(R Z4101 u32 32),Z1455,Z1455⟩,Z2064,(R (R u52 Z2673 52) u56 56)⟩⟩,⟨⟨⟨(R u70 Z271 70),(R (R (R Z3099 u116 116) u122 122) u123 123),(R u70 Z271 70),(R u70 Z271 70)⟩,⟨Z998,Z3881,Z998,Z998⟩,Z1617,Z2263⟩,⟨⟨(R u76 Z459 76),Z3320,(R u76 Z459 76),(R u76 Z459 76)⟩,⟨Z1191,(R Z3961 u45 45),Z1191,Z1191⟩,Z1749,Z2413⟩,⟨⟨(R u6 Z644 6),Z3519,(R u6 Z644 6),(R u6 Z644 6)⟩,⟨(R Z1346 u59 59),Z4049,(R Z1346 u59 59),(R Z1346 u59 59)⟩,(R u6 Z1920 6),(R u121 Z2531 121)⟩,⟨⟨(R u65 Z828 65),Z3718,(R u65 Z828 65),(R u65 Z828 65)⟩,⟨Z1487,Z4118,Z1487,Z1487⟩,Z2117,Z2742⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z2829 u56 56),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z878,Z3778,Z878,Z878⟩,⟨Z1523,Z4141,Z1523,Z1523⟩,Z2170⟩,⟨⟨(R u71 Z308 71),(R (R (R Z3206 u118 118) u122 122) u125 125),(R u71 Z308 71),(R u71 Z308 71)⟩,⟨Z1043,Z3912,Z1043,Z1043⟩,(R u1 Z1644 1),Z2340⟩,⟨⟨Z526,Z3376,Z526,Z526⟩,⟨(R u121 Z1249 121),Z3985,(R u121 Z1249 121),(R u121 Z1249 121)⟩,Z1795,Z2440⟩,⟨⟨(R u7 Z691 7),Z3583,(R u7 Z691 7),(R u7 Z691 7)⟩,⟨Z1402,Z4070,Z1402,Z1402⟩,(R u7 Z1978 7),(R u52 Z2597 52)⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z2849,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z909,Z3823,Z909,Z909⟩,⟨Z1553,Z4161,Z1553,Z1553⟩,(R Z2219 u123 123)⟩,⟨⟨Z368,(R (R Z3258 u123 123) u125 125),Z368,Z368⟩,⟨(R u70 Z1086 70),Z3929,(R u70 Z1086 70),(R u70 Z1086 70)⟩,Z1687,Z2363⟩,⟨⟨(R u76 Z571 76),Z3427,(R u76 Z571 76),(R u76 Z571 76)⟩,⟨Z1281,Z4001,Z1281,Z1281⟩,Z1836,Z2475⟩,⟨⟨(R u71 Z729 71),Z3641,(R u71 Z729 71),(R u71 Z729 71)⟩,⟨(R u76 Z1418 76),Z4088,(R u76 Z1418 76),(R u76 Z1418 76)⟩,Z2022,(R Z2646 u123 123)⟩⟩,⟨⟨⟨(R Z162 u12 12),(R u57 Z2926 57),(R Z162 u12 12),(R Z162 u12 12)⟩,⟨Z945,Z3863,Z945,Z945⟩,Z1575,Z2251⟩,⟨⟨Z421,Z3303,Z421,Z421⟩,⟨(R u71 Z1142 71),Z3949,(R u71 Z1142 71),(R u71 Z1142 71)⟩,Z1725,Z2387⟩,⟨⟨Z618,Z3488,Z618,Z618⟩,⟨(R Z1321 u122 122),Z4036,(R Z1321 u122 122),(R Z1321 u122 122)⟩,Z1890,(R u57 Z2502 57)⟩,⟨⟨Z792,Z3691,Z792,Z792⟩,⟨Z1460,Z4105,Z1460,Z1460⟩,(R u57 Z2078 57),Z2706⟩⟩,⟨⟨⟨(R u70 Z276 70),(R (R Z3104 u116 116) u122 122),(R u70 Z276 70),(R u70 Z276 70)⟩,⟨(R Z1002 u116 116),Z3885,(R Z1002 u116 116),(R Z1002 u116 116)⟩,Z1622,(R u76 Z2267 76)⟩,⟨⟨Z472,Z3325,Z472,Z472⟩,⟨(R u120 Z1198 120),Z3965,(R u120 Z1198 120),(R u120 Z1198 120)⟩,Z1760,Z2418⟩,⟨⟨(R u6 Z651 6),Z3545,(R u6 Z651 6),(R u6 Z651 6)⟩,⟨Z1356,Z4053,Z1356,Z1356⟩,(R u6 Z1925 6),(R u52 Z2542 52)⟩,⟨⟨(R u65 Z835 65),Z3742,(R u65 Z835 65),(R u65 Z835 65)⟩,⟨Z1499,(R Z4123 u45 45),Z1499,Z1499⟩,Z2130,(R (R Z2750 u118 118) u125 125)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u120 Z2835 120),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z886,Z3787,Z886,Z886⟩,⟨Z1529,Z4146,Z1529,Z1529⟩,Z2188⟩,⟨⟨(R u71 Z312 71),(R (R Z3210 u118 118) u122 122),(R u71 Z312 71),(R u71 Z312 71)⟩,⟨(R Z1053 u69 69),Z3917,(R Z1053 u69 69),(R Z1053 u69 69)⟩,(R u1 Z1655 1),Z2345⟩,⟨⟨(R u76 Z557 76),Z3384,(R u76 Z557 76),(R u76 Z557 76)⟩,⟨(R u121 Z1257 121),(R Z3989 u32 32),(R u121 Z1257 121),(R u121 Z1257 121)⟩,Z1801,(R Z2459 u64 64)⟩,⟨⟨(R u7 Z700 7),Z3593,(R u7 Z700 7),(R u7 Z700 7)⟩,⟨Z1406,Z4075,Z1406,Z1406⟩,(R u71 Z1993 71),Z2607⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),(R u120 Z2894 120),(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z923,Z3833,Z923,Z923⟩,Z1561,Z2223⟩,⟨⟨(R u1 Z379 1),(R (R Z3263 u123 123) u125 125),(R u1 Z379 1),(R u1 Z379 1)⟩,⟨(R u70 Z1097 70),Z3935,(R u70 Z1097 70),(R u70 Z1097 70)⟩,Z1704,Z2368⟩,⟨⟨(R u76 Z576 76),Z3445,(R u76 Z576 76),(R u76 Z576 76)⟩,⟨(R Z1293 u58 58),Z4005,(R Z1293 u58 58),(R Z1293 u58 58)⟩,(R Z1848 u116 116),Z2482⟩,⟨⟨Z739,Z3651,Z739,Z739⟩,⟨Z1423,(R Z4092 u32 32),Z1423,Z1423⟩,Z2042,(R u52 Z2655 52)⟩⟩,⟨⟨⟨(R u6 Z255 6),(R u121 Z2942 121),(R u6 Z255 6),(R u6 Z255 6)⟩,⟨(R u52 Z955 52),Z3873,(R u52 Z955 52),(R u52 Z955 52)⟩,Z1581,Z2255⟩,⟨⟨(R Z442 u12 12),(R u120 Z3307 120),(R Z442 u12 12),(R Z442 u12 12)⟩,⟨(R u71 Z1150 71),(R Z3953 u32 32),(R u71 Z1150 71),(R u71 Z1150 71)⟩,Z1733,Z2392⟩,⟨⟨(R Z627 u69 69),Z3500,(R Z627 u69 69),(R Z627 u69 69)⟩,⟨Z1327,Z4040,Z1327,Z1327⟩,(R Z1901 u69 69),Z2511⟩,⟨⟨(R u1 Z804 1),Z3703,(R u1 Z804 1),(R u1 Z804 1)⟩,⟨Z1471,Z4110,Z1471,Z1471⟩,(R u121 Z2096 121),Z2721⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),(R u57 Z3116 57),(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨Z1017,Z3898,Z1017,Z1017⟩,Z1627,Z2303⟩,⟨⟨(R Z495 u12 12),Z3333,(R Z495 u12 12),(R Z495 u12 12)⟩,⟨(R u120 Z1207 120),Z3969,(R u120 Z1207 120),(R u120 Z1207 120)⟩,Z1770,Z2422⟩,⟨⟨(R u70 Z664 70),Z3564,(R u70 Z664 70),(R u70 Z664 70)⟩,⟨(R Z1370 u123 123),Z4057,(R Z1370 u123 123),(R Z1370 u123 123)⟩,(R u70 Z1940 70),(R u52 Z2553 52)⟩,⟨⟨Z847,Z3756,Z847,Z847⟩,⟨Z1509,Z4127,Z1509,Z1509⟩,(R Z2141 u58 58),Z2761⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R u120 Z2839 120),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z895,Z3797,Z895,Z895⟩,⟨Z1533,Z4151,Z1533,Z1533⟩,(R Z2195 u59 59)⟩,⟨⟨(R u7 (R u6 Z316 6) 7),(R (R Z3233 u59 59) u64 64),(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨Z1057,(R Z3921 u45 45),Z1057,Z1057⟩,(R u65 Z1673 65),(R Z2354 u45 45)⟩,⟨⟨(R u76 Z562 76),Z3390,(R u76 Z562 76),(R u76 Z562 76)⟩,⟨Z1263,Z3993,Z1263,Z1263⟩,(R u52 Z1807 52),Z2464⟩,⟨⟨(R u7 Z706 7),Z3606,(R u7 Z706 7),(R u7 Z706 7)⟩,⟨Z1410,Z4079,Z1410,Z1410⟩,(R u71 Z2000 71),Z2633⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R u120 (R (R Z2907 u116 116) u118 118) 120),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z928,Z3840,Z928,Z928⟩,Z1565,Z2228⟩,⟨⟨(R u65 Z399 65),(R u120 Z3295 120),(R u65 Z399 65),(R u65 Z399 65)⟩,⟨(R u7 Z1120 7),Z3939,(R u7 Z1120 7),(R u7 Z1120 7)⟩,Z1715,Z2374⟩,⟨⟨Z580,Z3470,Z580,Z580⟩,⟨Z1301,Z4011,Z1301,Z1301⟩,Z1852,Z2486⟩,⟨⟨(R u76 Z771 76),Z3661,(R u76 Z771 76),(R u76 Z771 76)⟩,⟨Z1450,(R Z4096 u32 32),Z1450,Z1450⟩,(R u120 Z2049 120),(R u52 Z2662 52)⟩⟩,⟨⟨⟨(R u6 Z261 6),Z3052,(R u6 Z261 6),(R u6 Z261 6)⟩,⟨Z979,Z3877,Z979,Z979⟩,Z1585,(R u76 Z2259 76)⟩,⟨⟨(R u76 Z451 76),Z3313,(R u76 Z451 76),(R u76 Z451 76)⟩,⟨(R u71 Z1156 71),Z3957,(R u71 Z1156 71),(R u71 Z1156 71)⟩,Z1744,Z2409⟩,⟨⟨(R u6 Z635 6),Z3509,(R u6 Z635 6),(R u6 Z635 6)⟩,⟨Z1334,Z4045,Z1334,Z1334⟩,(R u6 Z1912 6),(R u121 Z2523 121)⟩,⟨⟨Z814,Z3710,Z814,Z814⟩,⟨(R Z1479 u125 125),(R Z4114 u45 45),(R Z1479 u125 125),(R Z1479 u125 125)⟩,(R u121 Z2104 121),Z2725⟩⟩,⟨⟨⟨(R u7 Z292 7),Z3178,(R u7 Z292 7),(R u7 Z292 7)⟩,⟨(R Z1027 u5 5),Z3902,(R Z1027 u5 5),(R Z1027 u5 5)⟩,Z1633,Z2309⟩,⟨⟨(R u76 Z504 76),Z3341,(R u76 Z504 76),(R u76 Z504 76)⟩,⟨(R u57 Z1223 57),Z3975,(R u57 Z1223 57),(R u57 Z1223 57)⟩,Z1777,Z2429⟩,⟨⟨(R u70 Z673 70),Z3570,(R u70 Z673 70),(R u70 Z673 70)⟩,⟨(R Z1374 u123 123),Z4062,(R Z1374 u123 123),(R Z1374 u123 123)⟩,(R Z1952 u118 118),Z2577⟩,⟨⟨Z860,Z3762,Z860,Z860⟩,⟨Z1513,(R Z4132 u45 45),Z1513,Z1513⟩,Z2154,(R Z2776 u56 56)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z2821,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z873,Z3774,Z873,Z873⟩,⟨Z1519,(R Z4138 u45 45),Z1519,Z1519⟩,(R Z2167 u122 122)⟩,⟨⟨(R u71 Z301 71),(R (R Z3184 u58 58) u64 64),(R u71 Z301 71),(R u71 Z301 71)⟩,⟨Z1037,Z3909,Z1037,Z1037⟩,Z1638,(R Z2327 u125 125)⟩,⟨⟨Z513,Z3372,Z513,Z513⟩,⟨(R u57 Z1232 57),Z3982,(R u57 Z1232 57),(R u57 Z1232 57)⟩,Z1786,Z2434⟩,⟨⟨Z682,Z3578,Z682,Z682⟩,⟨Z1390,Z4067,Z1390,Z1390⟩,(R u7 Z1973 7),(R (R (R Z2593 u116 116) u118 118) u122 122)⟩⟩,⟨⟨⟨Z35,Z2845,Z35,Z35⟩,⟨Z903,Z3816,Z903,Z903⟩,⟨Z1549,Z4157,Z1549,Z1549⟩,Z2211⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3246,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨(R u6 Z1074 6),Z3926,(R u6 Z1074 6),(R u6 Z1074 6)⟩,(R u65 Z1682 65),Z2360⟩,⟨⟨(R u76 Z568 76),Z3422,(R u76 Z568 76),(R u76 Z568 76)⟩,⟨Z1275,(R Z3998 u45 45),Z1275,Z1275⟩,Z1829,Z2472⟩,⟨⟨(R u71 Z723 71),Z3632,(R u71 Z723 71),(R u71 Z723 71)⟩,⟨(R u76 Z1415 76),Z4084,(R u76 Z1415 76),(R u76 Z1415 76)⟩,Z2011,(R Z2643 u116 116)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R u57 Z2923 57),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z937,Z3860,Z937,Z937⟩,Z1571,Z2237⟩,⟨⟨(R u65 Z409 65),Z3300,(R u65 Z409 65),(R u65 Z409 65)⟩,⟨(R u7 Z1129 7),Z3946,(R u7 Z1129 7),(R u7 Z1129 7)⟩,Z1721,Z2380⟩,⟨⟨Z612,Z3483,Z612,Z612⟩,⟨(R Z1318 u122 122),Z4033,(R Z1318 u122 122),(R Z1318 u122 122)⟩,Z1884,(R u57 Z2496 57)⟩,⟨⟨Z781,Z3686,Z781,Z781⟩,⟨Z1456,Z4102,Z1456,Z1456⟩,(R u57 Z2067 57),Z2700⟩⟩,⟨⟨⟨(R u70 Z272 70),(R (R (R Z3100 u116 116) u122 122) u123 123),(R u70 Z272 70),(R u70 Z272 70)⟩,⟨(R Z999 u116 116),Z3882,(R Z999 u116 116),(R Z999 u116 116)⟩,Z1618,(R u76 Z2264 76)⟩,⟨⟨(R u76 Z460 76),Z3321,(R u76 Z460 76),(R u76 Z460 76)⟩,⟨(R u120 Z1193 120),(R Z3962 u45 45),(R u120 Z1193 120),(R u120 Z1193 120)⟩,Z1751,Z2414⟩,⟨⟨(R u6 Z647 6),Z3521,(R u6 Z647 6),(R u6 Z647 6)⟩,⟨(R Z1347 u59 59),(R Z4050 u32 32),(R Z1347 u59 59),(R Z1347 u59 59)⟩,(R u6 Z1921 6),(R u121 Z2532 121)⟩,⟨⟨(R u65 Z830 65),Z3719,(R u65 Z830 65),(R u65 Z830 65)⟩,⟨Z1488,Z4120,Z1488,Z1488⟩,Z2121,Z2745⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z2831 u56 56),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z880,Z3780,Z880,Z880⟩,⟨Z1525,Z4142,Z1525,Z1525⟩,Z2177⟩,⟨⟨(R u71 Z309 71),(R (R Z3207 u122 122) u125 125),(R u71 Z309 71),(R u71 Z309 71)⟩,⟨Z1045,(R Z3913 u32 32),Z1045,Z1045⟩,(R u1 Z1647 1),Z2341⟩,⟨⟨(R u76 Z554 76),Z3378,(R u76 Z554 76),(R u76 Z554 76)⟩,⟨(R u121 Z1251 121),Z3986,(R u121 Z1251 121),(R u121 Z1251 121)⟩,Z1798,Z2446⟩,⟨⟨(R u7 Z694 7),Z3585,(R u7 Z694 7),(R u7 Z694 7)⟩,⟨Z1403,Z4071,Z1403,Z1403⟩,Z1979,(R u52 Z2600 52)⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z2850,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z913,Z3824,Z913,Z913⟩,⟨(R Z1555 u32 32),Z4165,(R Z1555 u32 32),(R Z1555 u32 32)⟩,(R Z2220 u123 123)⟩,⟨⟨(R u1 Z370 1),(R (R Z3259 u123 123) u125 125),(R u1 Z370 1),(R u1 Z370 1)⟩,⟨(R u70 Z1089 70),Z3930,(R u70 Z1089 70),(R u70 Z1089 70)⟩,Z1693,Z2365⟩,⟨⟨(R u76 Z572 76),Z3428,(R u76 Z572 76),(R u76 Z572 76)⟩,⟨Z1286,Z4002,Z1286,Z1286⟩,Z1838,Z2476⟩,⟨⟨(R u71 Z730 71),Z3642,(R u71 Z730 71),(R u71 Z730 71)⟩,⟨Z1419,Z4089,Z1419,Z1419⟩,(R Z2034 u56 56),(R u52 Z2649 52)⟩⟩,⟨⟨⟨(R Z163 u12 12),(R u57 Z2927 57),(R Z163 u12 12),(R Z163 u12 12)⟩,⟨Z947,Z3864,Z947,Z947⟩,Z1576,Z2252⟩,⟨⟨Z427,(R u120 Z3304 120),Z427,Z427⟩,⟨(R u71 Z1144 71),Z3950,(R u71 Z1144 71),(R u71 Z1144 71)⟩,Z1727,Z2388⟩,⟨⟨Z619,Z3489,Z619,Z619⟩,⟨Z1322,Z4037,Z1322,Z1322⟩,Z1892,(R u57 Z2503 57)⟩,⟨⟨(R u1 Z795 1),Z3696,(R u1 Z795 1),(R u1 Z795 1)⟩,⟨Z1462,Z4106,Z1462,Z1462⟩,(R u57 Z2080 57),Z2707⟩⟩,⟨⟨⟨(R u70 Z277 70),(R u57 Z3106 57),(R u70 Z277 70),(R u70 Z277 70)⟩,⟨(R Z1003 u116 116),Z3886,(R Z1003 u116 116),(R Z1003 u116 116)⟩,Z1623,(R u76 Z2268 76)⟩,⟨⟨Z474,Z3327,Z474,Z474⟩,⟨Z1200,Z3966,Z1200,Z1200⟩,Z1763,Z2419⟩,⟨⟨(R u6 Z653 6),Z3546,(R u6 Z653 6),(R u6 Z653 6)⟩,⟨Z1359,(R Z4054 u45 45),Z1359,Z1359⟩,Z1926,(R u52 Z2545 52)⟩,⟨⟨(R u65 Z837 65),Z3746,(R u65 Z837 65),(R u65 Z837 65)⟩,⟨Z1500,Z4124,Z1500,Z1500⟩,Z2132,(R (R Z2751 u118 118) u125 125)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R u120 Z2836 120),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z889,Z3789,Z889,Z889⟩,⟨Z1530,Z4147,Z1530,Z1530⟩,(R Z2191 u59 59)⟩,⟨⟨(R u71 Z313 71),Z3211,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨(R Z1054 u69 69),Z3918,(R Z1054 u69 69),(R Z1054 u69 69)⟩,(R u1 Z1656 1),Z2346⟩,⟨⟨(R u76 Z558 76),Z3385,(R u76 Z558 76),(R u76 Z558 76)⟩,⟨(R u121 Z1258 121),(R Z3990 u32 32),(R u121 Z1258 121),(R u121 Z1258 121)⟩,(R u52 Z1802 52),(R Z2460 u64 64)⟩,⟨⟨(R u7 Z701 7),Z3595,(R u7 Z701 7),(R u7 Z701 7)⟩,⟨(R u76 Z1407 76),Z4076,(R u76 Z1407 76),(R u76 Z1407 76)⟩,(R u71 Z1994 71),Z2613⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),(R u120 Z2895 120),(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z924,Z3835,Z924,Z924⟩,Z1562,Z2224⟩,⟨⟨(R u1 Z383 1),Z3291,(R u1 Z383 1),(R u1 Z383 1)⟩,⟨(R u70 Z1100 70),Z3936,(R u70 Z1100 70),(R u70 Z1100 70)⟩,Z1705,Z2369⟩,⟨⟨(R u76 Z577 76),Z3446,(R u76 Z577 76),(R u76 Z577 76)⟩,⟨(R Z1294 u58 58),Z4006,(R Z1294 u58 58),(R Z1294 u58 58)⟩,(R Z1849 u116 116),Z2483⟩,⟨⟨(R (R Z760 u12 12) u32 32),Z3652,(R (R Z760 u12 12) u32 32),(R (R Z760 u12 12) u32 32)⟩,⟨Z1428,(R (R Z4093 u32 32) u45 45),Z1428,Z1428⟩,(R u120 Z2043 120),(R u52 Z2656 52)⟩⟩,⟨⟨⟨(R u6 Z256 6),(R u121 Z2943 121),(R u6 Z256 6),(R u6 Z256 6)⟩,⟨(R u52 Z966 52),Z3874,(R u52 Z966 52),(R u52 Z966 52)⟩,Z1582,(R u76 Z2256 76)⟩,⟨⟨(R Z443 u12 12),(R u120 Z3308 120),(R Z443 u12 12),(R Z443 u12 12)⟩,⟨(R u71 Z1152 71),(R Z3954 u32 32),(R u71 Z1152 71),(R u71 Z1152 71)⟩,Z1736,Z2399⟩,⟨⟨(R Z628 u69 69),Z3501,(R Z628 u69 69),(R Z628 u69 69)⟩,⟨Z1328,Z4041,Z1328,Z1328⟩,(R Z1904 u69 69),(R u121 Z2516 121)⟩,⟨⟨(R u1 Z806 1),Z3706,(R u1 Z806 1),(R u1 Z806 1)⟩,⟨(R Z1476 u125 125),Z4111,(R Z1476 u125 125),(R Z1476 u125 125)⟩,(R u121 Z2098 121),Z2722⟩⟩,⟨⟨⟨(R u7 Z285 7),(R u57 Z3118 57),(R u7 Z285 7),(R u7 Z285 7)⟩,⟨Z1019,Z3899,Z1019,Z1019⟩,Z1628,Z2304⟩,⟨⟨(R Z496 u12 12),Z3335,(R Z496 u12 12),(R Z496 u12 12)⟩,⟨Z1210,Z3970,Z1210,Z1210⟩,Z1773,Z2424⟩,⟨⟨(R u70 Z667 70),Z3566,(R u70 Z667 70),(R u70 Z667 70)⟩,⟨(R Z1371 u123 123),Z4058,(R Z1371 u123 123),(R Z1371 u123 123)⟩,(R u70 Z1944 70),(R u52 Z2554 52)⟩,⟨⟨Z850,Z3758,Z850,Z850⟩,⟨Z1510,Z4129,Z1510,Z1510⟩,(R Z2142 u58 58),Z2762⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R u120 Z2840 120),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z896,Z3799,Z896,Z896⟩,⟨Z1534,Z4152,Z1534,Z1534⟩,Z2198⟩,⟨⟨(R u7 (R u6 Z317 6) 7),(R (R Z3234 u59 59) u64 64),(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨(R u6 Z1063 6),(R Z3922 u45 45),(R u6 Z1063 6),(R u6 Z1063 6)⟩,(R u65 Z1675 65),Z2356⟩,⟨⟨(R u76 Z563 76),Z3412,(R u76 Z563 76),(R u76 Z563 76)⟩,⟨Z1269,Z3994,Z1269,Z1269⟩,(R u52 Z1811 52),Z2466⟩,⟨⟨(R u71 Z714 71),Z3610,(R u71 Z714 71),(R u71 Z714 71)⟩,⟨(R u76 Z1411 76),Z4080,(R u76 Z1411 76),(R u76 Z1411 76)⟩,(R u71 Z2002 71),Z2636⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R u120 (R (R Z2908 u116 116) u118 118) 120),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z929,Z3841,Z929,Z929⟩,Z1566,Z2229⟩,⟨⟨(R u65 Z402 65),Z3296,(R u65 Z402 65),(R u65 Z402 65)⟩,⟨(R u7 Z1122 7),Z3940,(R u7 Z1122 7),(R u7 Z1122 7)⟩,Z1716,Z2376⟩,⟨⟨(R (R Z602 u5 5) u45 45),Z3471,(R (R Z602 u5 5) u45 45),(R (R Z602 u5 5) u45 45)⟩,⟨Z1306,Z4012,Z1306,Z1306⟩,(R (R Z1874 u5 5) u45 45),Z2487⟩,⟨⟨(R u76 Z772 76),Z3663,(R u76 Z772 76),(R u76 Z772 76)⟩,⟨Z1451,(R Z4097 u32 32),Z1451,Z1451⟩,(R u120 Z2051 120),(R u52 Z2663 52)⟩⟩,⟨⟨⟨(R u6 Z262 6),(R u52 Z3072 52),(R u6 Z262 6),(R u6 Z262 6)⟩,⟨Z980,Z3878,Z980,Z980⟩,Z1586,Z2260⟩,⟨⟨Z453,Z3317,Z453,Z453⟩,⟨Z1158,Z3958,Z1158,Z1158⟩,Z1745,Z2410⟩,⟨⟨(R u6 Z638 6),Z3510,(R u6 Z638 6),(R u6 Z638 6)⟩,⟨Z1339,Z4046,Z1339,Z1339⟩,(R u6 Z1914 6),(R u121 Z2525 121)⟩,⟨⟨(R u65 Z821 65),Z3712,(R u65 Z821 65),(R u65 Z821 65)⟩,⟨(R Z1480 u125 125),Z4115,(R Z1480 u125 125),(R Z1480 u125 125)⟩,(R u121 Z2106 121),Z2726⟩⟩,⟨⟨⟨(R u7 Z295 7),(R (R Z3179 u58 58) u64 64),(R u7 Z295 7),(R u7 Z295 7)⟩,⟨Z1031,Z3905,Z1031,Z1031⟩,Z1634,Z2311⟩,⟨⟨(R u76 Z506 76),Z3351,(R u76 Z506 76),(R u76 Z506 76)⟩,⟨(R u57 Z1225 57),Z3976,(R u57 Z1225 57),(R u57 Z1225 57)⟩,Z1778,Z2430⟩,⟨⟨(R u70 Z674 70),Z3572,(R u70 Z674 70),(R u70 Z674 70)⟩,⟨Z1375,Z4063,Z1375,Z1375⟩,Z1958,(R (R (R Z2588 u116 116) u118 118) u122 122)⟩,⟨⟨Z863,Z3763,Z863,Z863⟩,⟨Z1514,(R Z4133 u45 45),Z1514,Z1514⟩,Z2158,Z2806⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z2823,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z875,Z3775,Z875,Z875⟩,⟨Z1520,(R Z4139 u45 45),Z1520,Z1520⟩,(R Z2168 u122 122)⟩,⟨⟨(R u71 Z302 71),Z3200,(R u71 Z302 71),(R u71 Z302 71)⟩,⟨Z1039,Z3910,Z1039,Z1039⟩,Z1639,(R Z2328 u125 125)⟩,⟨⟨Z516,Z3373,Z516,Z516⟩,⟨(R u57 Z1235 57),Z3983,(R u57 Z1235 57),(R u57 Z1235 57)⟩,Z1789,Z2435⟩,⟨⟨Z686,Z3579,Z686,Z686⟩,⟨(R (R Z1400 u12 12) u32 32),(R Z4068 u45 45),(R (R Z1400 u12 12) u32 32),(R (R Z1400 u12 12) u32 32)⟩,(R u7 Z1976 7),Z2594⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z2846,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z905,Z3817,Z905,Z905⟩,⟨Z1550,Z4159,Z1550,Z1550⟩,Z2214⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3247,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨(R u6 Z1076 6),Z3927,(R u6 Z1076 6),(R u6 Z1076 6)⟩,(R u65 Z1684 65),Z2361⟩,⟨⟨(R u76 Z569 76),Z3424,(R u76 Z569 76),(R u76 Z569 76)⟩,⟨Z1277,Z3999,Z1277,Z1277⟩,Z1830,Z2473⟩,⟨⟨(R u71 Z726 71),Z3633,(R u71 Z726 71),(R u71 Z726 71)⟩,⟨Z1416,Z4085,Z1416,Z1416⟩,Z2013,(R (R Z2644 u116 116) u123 123)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R u57 Z2924 57),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z939,Z3861,Z939,Z939⟩,Z1572,Z2240⟩,⟨⟨(R u65 Z411 65),(R u120 Z3301 120),(R u65 Z411 65),(R u65 Z411 65)⟩,⟨(R u7 Z1130 7),Z3947,(R u7 Z1130 7),(R u7 Z1130 7)⟩,Z1722,Z2381⟩,⟨⟨Z613,Z3485,Z613,Z613⟩,⟨(R Z1319 u122 122),Z4034,(R Z1319 u122 122),(R Z1319 u122 122)⟩,Z1886,(R u57 Z2497 57)⟩,⟨⟨(R u76 Z784 76),Z3689,(R u76 Z784 76),(R u76 Z784 76)⟩,⟨Z1457,Z4103,Z1457,Z1457⟩,(R u57 Z2072 57),Z2701⟩⟩,⟨⟨⟨(R u70 Z273 70),(R (R Z3101 u122 122) u123 123),(R u70 Z273 70),(R u70 Z273 70)⟩,⟨(R Z1000 u116 116),Z3883,(R Z1000 u116 116),(R Z1000 u116 116)⟩,Z1620,(R u76 Z2265 76)⟩,⟨⟨(R u76 Z463 76),Z3323,(R u76 Z463 76),(R u76 Z463 76)⟩,⟨Z1194,Z3963,Z1194,Z1194⟩,Z1754,Z2415⟩,⟨⟨(R u6 Z648 6),Z3522,(R u6 Z648 6),(R u6 Z648 6)⟩,⟨(R Z1348 u59 59),Z4051,(R Z1348 u59 59),(R Z1348 u59 59)⟩,(R u6 Z1923 6),Z2537⟩,⟨⟨(R u65 Z832 65),Z3721,(R u65 Z832 65),(R u65 Z832 65)⟩,⟨Z1490,Z4121,Z1490,Z1490⟩,Z2124,(R (R Z2747 u118 118) u125 125)⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R u120 Z2833 120),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z882,Z3782,Z882,Z882⟩,⟨Z1526,Z4144,Z1526,Z1526⟩,Z2181⟩,⟨⟨(R u71 Z310 71),(R (R Z3208 u118 118) u125 125),(R u71 Z310 71),(R u71 Z310 71)⟩,⟨Z1048,(R Z3914 u32 32),Z1048,Z1048⟩,(R u1 Z1649 1),Z2342⟩,⟨⟨(R u76 Z555 76),Z3380,(R u76 Z555 76),(R u76 Z555 76)⟩,⟨(R u121 Z1252 121),Z3987,(R u121 Z1252 121),(R u121 Z1252 121)⟩,Z1799,(R Z2456 u64 64)⟩,⟨⟨(R u7 Z695 7),Z3589,(R u7 Z695 7),(R u7 Z695 7)⟩,⟨(R u76 Z1404 76),Z4072,(R u76 Z1404 76),(R u76 Z1404 76)⟩,(R u71 Z1988 71),(R u52 Z2601 52)⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z2858,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z916,Z3825,Z916,Z916⟩,⟨(R Z1558 u32 32),Z4166,(R Z1558 u32 32),(R Z1558 u32 32)⟩,(R Z2221 u123 123)⟩,⟨⟨(R u1 Z373 1),(R (R Z3260 u123 123) u125 125),(R u1 Z373 1),(R u1 Z373 1)⟩,⟨(R u70 Z1091 70),Z3933,(R u70 Z1091 70),(R u70 Z1091 70)⟩,Z1698,Z2366⟩,⟨⟨(R u76 Z574 76),Z3441,(R u76 Z574 76),(R u76 Z574 76)⟩,⟨(R Z1291 u58 58),Z4003,(R Z1291 u58 58),(R Z1291 u58 58)⟩,(R Z1846 u116 116),Z2478⟩,⟨⟨(R u71 Z732 71),Z3644,(R u71 Z732 71),(R u71 Z732 71)⟩,⟨(R u76 Z1420 76),(R Z4090 u32 32),(R u76 Z1420 76),(R u76 Z1420 76)⟩,Z2038,(R u52 Z2650 52)⟩⟩,⟨⟨⟨(R u76 Z187 76),(R u57 Z2928 57),(R u76 Z187 76),(R u76 Z187 76)⟩,⟨Z950,Z3866,Z950,Z950⟩,Z1578,(R u76 Z2253 76)⟩,⟨⟨Z431,(R u120 Z3305 120),Z431,Z431⟩,⟨(R u71 Z1146 71),Z3951,(R u71 Z1146 71),(R u71 Z1146 71)⟩,Z1730,Z2389⟩,⟨⟨Z622,Z3491,Z622,Z622⟩,⟨Z1323,Z4038,Z1323,Z1323⟩,Z1895,(R u57 Z2505 57)⟩,⟨⟨(R u1 Z798 1),Z3697,(R u1 Z798 1),(R u1 Z798 1)⟩,⟨Z1466,Z4107,Z1466,Z1466⟩,(R Z2086 u45 45),Z2713⟩⟩,⟨⟨⟨(R u70 Z278 70),(R u57 Z3110 57),(R u70 Z278 70),(R u70 Z278 70)⟩,⟨Z1004,Z3896,Z1004,Z1004⟩,Z1624,(R u76 Z2269 76)⟩,⟨⟨Z490,Z3328,Z490,Z490⟩,⟨(R u120 Z1202 120),Z3967,(R u120 Z1202 120),(R u120 Z1202 120)⟩,Z1768,Z2420⟩,⟨⟨Z656,Z3550,Z656,Z656⟩,⟨Z1360,Z4055,Z1360,Z1360⟩,(R u70 Z1935 70),Z2547⟩,⟨⟨Z840,Z3749,Z840,Z840⟩,⟨(R Z1502 u32 32),Z4125,(R Z1502 u32 32),(R Z1502 u32 32)⟩,(R Z2138 u58 58),(R Z2752 u125 125)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u120 Z2837 120),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z892,Z3794,Z892,Z892⟩,⟨Z1531,Z4148,Z1531,Z1531⟩,(R Z2193 u59 59)⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3231,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨(R Z1055 u69 69),Z3919,(R Z1055 u69 69),(R Z1055 u69 69)⟩,(R u1 Z1658 1),Z2348⟩,⟨⟨(R u76 Z560 76),Z3386,(R u76 Z560 76),(R u76 Z560 76)⟩,⟨(R u121 Z1260 121),Z3991,(R u121 Z1260 121),(R u121 Z1260 121)⟩,Z1804,(R Z2461 u64 64)⟩,⟨⟨(R u7 Z703 7),Z3596,(R u7 Z703 7),(R u7 Z703 7)⟩,⟨Z1408,(R Z4077 u32 32),Z1408,Z1408⟩,(R u71 Z1997 71),(R Z2620 u59 59)⟩⟩,⟨⟨⟨Z88,(R u120 Z2905 120),Z88,Z88⟩,⟨Z925,Z3837,Z925,Z925⟩,Z1563,Z2225⟩,⟨⟨(R u1 Z386 1),(R u120 Z3292 120),(R u1 Z386 1),(R u1 Z386 1)⟩,⟨(R Z1105 u118 118),Z3937,(R Z1105 u118 118),(R Z1105 u118 118)⟩,Z1707,Z2371⟩,⟨⟨(R u76 Z578 76),Z3454,(R u76 Z578 76),(R u76 Z578 76)⟩,⟨(R Z1295 u58 58),Z4009,(R Z1295 u58 58),(R Z1295 u58 58)⟩,(R Z1850 u116 116),Z2484⟩,⟨⟨(R u76 Z766 76),Z3653,(R u76 Z766 76),(R u76 Z766 76)⟩,⟨Z1430,(R Z4094 u32 32),Z1430,Z1430⟩,(R u120 Z2045 120),(R u52 Z2657 52)⟩⟩,⟨⟨⟨(R u6 Z257 6),(R u121 Z2944 121),(R u6 Z257 6),(R u6 Z257 6)⟩,⟨Z972,Z3875,Z972,Z972⟩,Z1583,Z2257⟩,⟨⟨(R u76 Z448 76),Z3309,(R u76 Z448 76),(R u76 Z448 76)⟩,⟨(R u71 Z1153 71),Z3955,(R u71 Z1153 71),(R u71 Z1153 71)⟩,Z1741,Z2401⟩,⟨⟨(R Z631 u69 69),Z3505,(R Z631 u69 69),(R Z631 u69 69)⟩,⟨Z1330,Z4042,Z1330,Z1330⟩,Z1905,(R u121 Z2519 121)⟩,⟨⟨(R u1 Z808 1),Z3707,(R u1 Z808 1),(R u1 Z808 1)⟩,⟨(R Z1477 u125 125),Z4112,(R Z1477 u125 125),(R Z1477 u125 125)⟩,(R u121 Z2100 121),Z2723⟩⟩,⟨⟨⟨(R u7 Z286 7),(R u57 Z3123 57),(R u7 Z286 7),(R u7 Z286 7)⟩,⟨Z1022,Z3900,Z1022,Z1022⟩,Z1629,Z2306⟩,⟨⟨(R u76 Z501 76),Z3337,(R u76 Z501 76),(R u76 Z501 76)⟩,⟨Z1216,Z3973,Z1216,Z1216⟩,Z1774,Z2425⟩,⟨⟨(R u70 Z668 70),Z3568,(R u70 Z668 70),(R u70 Z668 70)⟩,⟨(R Z1372 u123 123),Z4060,(R Z1372 u123 123),(R Z1372 u123 123)⟩,(R u70 Z1946 70),(R u52 Z2557 52)⟩,⟨⟨Z854,Z3759,Z854,Z854⟩,⟨Z1511,Z4130,Z1511,Z1511⟩,(R Z2143 u58 58),Z2770⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R u120 Z2841 120),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z898,Z3803,Z898,Z898⟩,⟨Z1545,Z4153,Z1545,Z1545⟩,Z2201⟩,⟨⟨(R u7 (R u6 Z318 6) 7),(R (R Z3236 u59 59) u64 64),(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨(R u6 Z1065 6),Z3923,(R u6 Z1065 6),(R u6 Z1065 6)⟩,(R u65 Z1676 65),Z2357⟩,⟨⟨(R u76 Z564 76),Z3413,(R u76 Z564 76),(R u76 Z564 76)⟩,⟨Z1270,Z3995,Z1270,Z1270⟩,(R u52 Z1819 52),Z2467⟩,⟨⟨(R u71 Z717 71),Z3611,(R u71 Z717 71),(R u71 Z717 71)⟩,⟨Z1412,(R Z4081 u45 45),Z1412,Z1412⟩,(R u71 Z2003 71),Z2639⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R u120 (R Z2909 u118 118) 120),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z931,Z3854,Z931,Z931⟩,Z1567,Z2231⟩,⟨⟨(R u65 Z403 65),Z3297,(R u65 Z403 65),(R u65 Z403 65)⟩,⟨(R u7 Z1124 7),Z3941,(R u7 Z1124 7),(R u7 Z1124 7)⟩,Z1717,Z2377⟩,⟨⟨Z607,Z3472,Z607,Z607⟩,⟨Z1307,Z4013,Z1307,Z1307⟩,Z1880,Z2488⟩,⟨⟨Z775,Z3670,Z775,Z775⟩,⟨Z1453,(R Z4099 u32 32),Z1453,Z1453⟩,(R u120 Z2054 120),(R u52 Z2667 52)⟩⟩,⟨⟨⟨(R u6 Z263 6),(R (R (R Z3075 u58 58) u59 59) u64 64),(R u6 Z263 6),(R u6 Z263 6)⟩,⟨Z988,Z3879,Z988,Z988⟩,Z1615,Z2261⟩,⟨⟨Z454,Z3318,Z454,Z454⟩,⟨Z1163,Z3959,Z1163,Z1163⟩,Z1746,Z2411⟩,⟨⟨(R u6 Z641 6),Z3512,(R u6 Z641 6),(R u6 Z641 6)⟩,⟨(R Z1344 u59 59),Z4047,(R Z1344 u59 59),(R Z1344 u59 59)⟩,(R u6 Z1915 6),(R u121 Z2528 121)⟩,⟨⟨(R u65 Z824 65),Z3713,(R u65 Z824 65),(R u65 Z824 65)⟩,⟨Z1481,Z4116,Z1481,Z1481⟩,(R u121 Z2107 121),Z2738⟩⟩,⟨⟨⟨(R u7 Z296 7),(R (R Z3180 u58 58) u64 64),(R u7 Z296 7),(R u7 Z296 7)⟩,⟨Z1032,Z3906,Z1032,Z1032⟩,Z1635,(R Z2323 u125 125)⟩,⟨⟨(R u76 Z507 76),Z3352,(R u76 Z507 76),(R u76 Z507 76)⟩,⟨(R u57 Z1226 57),Z3977,(R u57 Z1226 57),(R u57 Z1226 57)⟩,Z1780,Z2431⟩,⟨⟨(R u70 Z676 70),Z3574,(R u70 Z676 70),(R u70 Z676 70)⟩,⟨Z1377,(R Z4064 u32 32),Z1377,Z1377⟩,(R u7 Z1965 7),(R (R (R Z2589 u116 116) u118 118) u122 122)⟩,⟨⟨Z868,Z3767,Z868,Z868⟩,⟨Z1516,(R Z4134 u45 45),Z1516,Z1516⟩,Z2161,Z2817⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z2824,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z876,Z3776,Z876,Z876⟩,⟨Z1522,Z4140,Z1522,Z1522⟩,(R Z2169 u122 122)⟩,⟨⟨(R u71 Z303 71),(R (R (R Z3205 u118 118) u122 122) u125 125),(R u71 Z303 71),(R u71 Z303 71)⟩,⟨Z1041,Z3911,Z1041,Z1041⟩,Z1640,Z2329⟩,⟨⟨Z519,Z3375,Z519,Z519⟩,⟨(R u121 Z1246 121),Z3984,(R u121 Z1246 121),(R u121 Z1246 121)⟩,Z1794,Z2436⟩,⟨⟨(R u7 Z688 7),Z3581,(R u7 Z688 7),(R u7 Z688 7)⟩,⟨(R (R Z1401 u12 12) u32 32),Z4069,(R (R Z1401 u12 12) u32 32),(R (R Z1401 u12 12) u32 32)⟩,(R u7 Z1977 7),(R u52 Z2595 52)⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z2847,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z907,Z3818,Z907,Z907⟩,⟨Z1552,Z4160,Z1552,Z1552⟩,(R Z2217 u123 123)⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3257,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨(R u6 Z1077 6),Z3928,(R u6 Z1077 6),(R u6 Z1077 6)⟩,(R u65 Z1685 65),Z2362⟩,⟨⟨(R u76 Z570 76),Z3425,(R u76 Z570 76),(R u76 Z570 76)⟩,⟨Z1280,Z4000,Z1280,Z1280⟩,Z1832,Z2474⟩,⟨⟨(R u71 Z727 71),Z3635,(R u71 Z727 71),(R u71 Z727 71)⟩,⟨(R u76 Z1417 76),Z4087,(R u76 Z1417 76),(R u76 Z1417 76)⟩,Z2016,(R (R Z2645 u116 116) u123 123)⟩⟩,⟨⟨⟨Z141,(R u57 Z2925 57),Z141,Z141⟩,⟨Z942,Z3862,Z942,Z942⟩,Z1573,Z2250⟩,⟨⟨Z417,Z3302,Z417,Z417⟩,⟨(R u71 Z1139 71),Z3948,(R u71 Z1139 71),(R u71 Z1139 71)⟩,Z1724,Z2382⟩,⟨⟨Z616,Z3486,Z616,Z616⟩,⟨(R Z1320 u122 122),(R Z4035 u32 32),(R Z1320 u122 122),(R Z1320 u122 122)⟩,Z1889,(R u57 Z2499 57)⟩,⟨⟨Z789,Z3690,Z789,Z789⟩,⟨Z1459,(R Z4104 u45 45),Z1459,Z1459⟩,(R u57 Z2074 57),Z2704⟩⟩,⟨⟨⟨(R u70 Z274 70),(R (R (R Z3102 u116 116) u122 122) u123 123),(R u70 Z274 70),(R u70 Z274 70)⟩,⟨(R Z1001 u116 116),Z3884,(R Z1001 u116 116),(R Z1001 u116 116)⟩,Z1621,Z2266⟩,⟨⟨Z466,Z3324,Z466,Z466⟩,⟨(R u120 Z1196 120),Z3964,(R u120 Z1196 120),(R u120 Z1196 120)⟩,Z1757,Z2416⟩,⟨⟨(R u6 Z650 6),Z3524,(R u6 Z650 6),(R u6 Z650 6)⟩,⟨Z1354,Z4052,Z1354,Z1354⟩,(R u6 Z1924 6),Z2541⟩,⟨⟨(R u65 Z834 65),Z3722,(R u65 Z834 65),(R u65 Z834 65)⟩,⟨Z1491,Z4122,Z1491,Z1491⟩,Z2126,(R (R Z2748 u118 118) u125 125)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u120 Z2834 120),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z884,Z3786,Z884,Z884⟩,⟨Z1528,Z4145,Z1528,Z1528⟩,Z2183⟩,⟨⟨(R u71 Z311 71),(R (R (R Z3209 u118 118) u122 122) u125 125),(R u71 Z311 71),(R u71 Z311 71)⟩,⟨(R Z1051 u69 69),Z3916,(R Z1051 u69 69),(R Z1051 u69 69)⟩,(R u1 Z1650 1),Z2343⟩,⟨⟨(R u76 Z556 76),Z3382,(R u76 Z556 76),(R u76 Z556 76)⟩,⟨(R u121 Z1255 121),Z3988,(R u121 Z1255 121),(R u121 Z1255 121)⟩,Z1800,(R Z2458 u64 64)⟩,⟨⟨(R u7 Z697 7),Z3591,(R u7 Z697 7),(R u7 Z697 7)⟩,⟨Z1405,Z4074,Z1405,Z1405⟩,(R u71 Z1991 71),Z2606⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),(R u120 Z2893 120),(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z921,Z3830,Z921,Z921⟩,⟨(R Z1559 u32 32),Z4167,(R Z1559 u32 32),(R Z1559 u32 32)⟩,(R Z2222 u123 123)⟩,⟨⟨(R u1 Z377 1),(R Z3262 u123 123),(R u1 Z377 1),(R u1 Z377 1)⟩,⟨(R u70 Z1095 70),Z3934,(R u70 Z1095 70),(R u70 Z1095 70)⟩,Z1701,Z2367⟩,⟨⟨(R u76 Z575 76),Z3443,(R u76 Z575 76),(R u76 Z575 76)⟩,⟨(R Z1292 u58 58),Z4004,(R Z1292 u58 58),(R Z1292 u58 58)⟩,Z1847,Z2480⟩,⟨⟨Z735,Z3645,Z735,Z735⟩,⟨(R u76 Z1421 76),(R Z4091 u32 32),(R u76 Z1421 76),(R u76 Z1421 76)⟩,(R u120 Z2040 120),(R u52 Z2651 52)⟩⟩,⟨⟨⟨Z190,(R (R (R u57 Z2929 57) u58 58) u59 59),Z190,Z190⟩,⟨Z951,Z3868,Z951,Z951⟩,Z1579,Z2254⟩,⟨⟨Z440,Z3306,Z440,Z440⟩,⟨(R u71 Z1148 71),Z3952,(R u71 Z1148 71),(R u71 Z1148 71)⟩,Z1731,Z2390⟩,⟨⟨Z625,Z3495,Z625,Z625⟩,⟨Z1325,(R Z4039 u45 45),Z1325,Z1325⟩,(R Z1900 u69 69),(R u57 Z2506 57)⟩,⟨⟨(R u1 Z802 1),Z3701,(R u1 Z802 1),(R u1 Z802 1)⟩,⟨Z1468,Z4108,Z1468,Z1468⟩,(R u121 Z2093 121),Z2719⟩⟩,⟨⟨⟨(R u70 Z279 70),(R u57 Z3112 57),(R u70 Z279 70),(R u70 Z279 70)⟩,⟨Z1013,Z3897,Z1013,Z1013⟩,Z1626,Z2270⟩,⟨⟨Z493,Z3331,Z493,Z493⟩,⟨(R u120 Z1204 120),Z3968,(R u120 Z1204 120),(R u120 Z1204 120)⟩,Z1769,Z2421⟩,⟨⟨(R u70 Z661 70),Z3563,(R u70 Z661 70),(R u70 Z661 70)⟩,⟨Z1365,Z4056,Z1365,Z1365⟩,(R u70 Z1938 70),Z2548⟩,⟨⟨Z845,Z3754,Z845,Z845⟩,⟨Z1508,Z4126,Z1508,Z1508⟩,(R Z2140 u58 58),Z2758⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R u120 Z2838 120),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z894,Z3795,Z894,Z894⟩,⟨Z1532,Z4150,Z1532,Z1532⟩,(R Z2194 u59 59)⟩,⟨⟨Z315,(R (R Z3232 u59 59) u64 64),Z315,Z315⟩,⟨(R Z1056 u69 69),Z3920,(R Z1056 u69 69),(R Z1056 u69 69)⟩,(R u65 Z1670 65),(R Z2351 u45 45)⟩,⟨⟨(R u76 Z561 76),Z3388,(R u76 Z561 76),(R u76 Z561 76)⟩,⟨(R u121 Z1261 121),Z3992,(R u121 Z1261 121),(R u121 Z1261 121)⟩,(R u52 Z1805 52),Z2462⟩,⟨⟨(R u7 Z704 7),Z3602,(R u7 Z704 7),(R u7 Z704 7)⟩,⟨(R u76 Z1409 76),Z4078,(R u76 Z1409 76),(R u76 Z1409 76)⟩,(R u71 Z1999 71),Z2632⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R u120 (R (R Z2906 u116 116) u118 118) 120),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z926,Z3839,Z926,Z926⟩,Z1564,Z2226⟩,⟨⟨(R u65 Z396 65),Z3294,(R u65 Z396 65),(R u65 Z396 65)⟩,⟨Z1110,Z3938,Z1110,Z1110⟩,Z1710,Z2372⟩,⟨⟨(R u76 Z579 76),Z3469,(R u76 Z579 76),(R u76 Z579 76)⟩,⟨Z1300,Z4010,Z1300,Z1300⟩,(R Z1851 u116 116),Z2485⟩,⟨⟨Z768,Z3654,Z768,Z768⟩,⟨Z1439,(R Z4095 u32 32),Z1439,Z1439⟩,Z2048,(R u52 Z2661 52)⟩⟩,⟨⟨⟨(R u6 Z259 6),(R (R (R (R u121 Z2945 121) u122 122) u123 123) u125 125),(R u6 Z259 6),(R u6 Z259 6)⟩,⟨Z978,Z3876,Z978,Z978⟩,Z1584,(R u76 Z2258 76)⟩,⟨⟨(R u76 Z450 76),(R u120 Z3310 120),(R u76 Z450 76),(R u76 Z450 76)⟩,⟨(R u71 Z1155 71),Z3956,(R u71 Z1155 71),(R u71 Z1155 71)⟩,Z1742,(R Z2404 u45 45)⟩,⟨⟨Z633,Z3506,Z633,Z633⟩,⟨Z1333,Z4043,Z1333,Z1333⟩,(R u6 Z1909 6),(R u121 Z2522 121)⟩,⟨⟨(R u1 Z811 1),Z3708,(R u1 Z811 1),(R u1 Z811 1)⟩,⟨(R Z1478 u125 125),Z4113,(R Z1478 u125 125),(R Z1478 u125 125)⟩,(R u121 Z2102 121),Z2724⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3158,(R u7 Z287 7),(R u7 Z287 7)⟩,⟨(R Z1025 u5 5),Z3901,(R Z1025 u5 5),(R Z1025 u5 5)⟩,Z1631,Z2307⟩,⟨⟨(R u76 Z503 76),Z3339,(R u76 Z503 76),(R u76 Z503 76)⟩,⟨(R u57 Z1220 57),Z3974,(R u57 Z1220 57),(R u57 Z1220 57)⟩,Z1775,Z2427⟩,⟨⟨(R u70 Z670 70),Z3569,(R u70 Z670 70),(R u70 Z670 70)⟩,⟨(R Z1373 u123 123),Z4061,(R Z1373 u123 123),(R Z1373 u123 123)⟩,(R u70 Z1949 70),(R Z2566 u58 58)⟩,⟨⟨Z856,Z3760,Z856,Z856⟩,⟨Z1512,Z4131,Z1512,Z1512⟩,Z2150,Z2771⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z2843,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z900,Z3805,Z900,Z900⟩,⟨Z1546,Z4155,Z1546,Z1546⟩,Z2203⟩,⟨⟨(R u7 (R u6 Z319 6) 7),(R Z3237 u59 59),(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨(R u6 Z1067 6),Z3924,(R u6 Z1067 6),(R u6 Z1067 6)⟩,(R u65 Z1679 65),Z2358⟩,⟨⟨(R u76 Z566 76),Z3415,(R u76 Z566 76),(R u76 Z566 76)⟩,⟨Z1272,Z3996,Z1272,Z1272⟩,Z1821,Z2469⟩,⟨⟨(R u71 Z720 71),Z3613,(R u71 Z720 71),(R u71 Z720 71)⟩,⟨(R u76 Z1413 76),Z4082,(R u76 Z1413 76),(R u76 Z1413 76)⟩,(R u71 Z2004 71),(R (R Z2641 u116 116) u123 123)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R u120 (R Z2910 u116 116) 120),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z933,Z3858,Z933,Z933⟩,Z1569,Z2234⟩,⟨⟨(R u65 Z405 65),(R u120 Z3298 120),(R u65 Z405 65),(R u65 Z405 65)⟩,⟨(R u7 Z1126 7),Z3942,(R u7 Z1126 7),(R u7 Z1126 7)⟩,Z1718,Z2378⟩,⟨⟨Z609,Z3473,Z609,Z609⟩,⟨Z1312,Z4014,Z1312,Z1312⟩,Z1881,(R u57 Z2490 57)⟩,⟨⟨(R u76 Z777 76),Z3675,(R u76 Z777 76),(R u76 Z777 76)⟩,⟨Z1454,(R Z4100 u32 32),Z1454,Z1454⟩,Z2059,(R (R u52 Z2668 52) u56 56)⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3097,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨Z989,Z3880,Z989,Z989⟩,Z1616,(R u76 Z2262 76)⟩,⟨⟨Z457,Z3319,Z457,Z457⟩,⟨(R (R Z1187 u32 32) u56 56),Z3960,(R (R Z1187 u32 32) u56 56),(R (R Z1187 u32 32) u56 56)⟩,Z1748,Z2412⟩,⟨⟨(R u6 Z642 6),Z3517,(R u6 Z642 6),(R u6 Z642 6)⟩,⟨(R Z1345 u59 59),Z4048,(R Z1345 u59 59),(R Z1345 u59 59)⟩,(R u6 Z1918 6),(R u121 Z2529 121)⟩,⟨⟨(R u65 Z826 65),Z3716,(R u65 Z826 65),(R u65 Z826 65)⟩,⟨Z1486,Z4117,Z1486,Z1486⟩,(R u121 Z2109 121),Z2739⟩⟩,⟨⟨⟨(R u7 Z297 7),(R (R Z3181 u58 58) u64 64),(R u7 Z297 7),(R u7 Z297 7)⟩,⟨Z1034,Z3907,Z1034,Z1034⟩,Z1636,(R Z2325 u125 125)⟩,⟨⟨(R u76 Z510 76),Z3353,(R u76 Z510 76),(R u76 Z510 76)⟩,⟨(R u57 Z1229 57),Z3978,(R u57 Z1229 57),(R u57 Z1229 57)⟩,Z1783,Z2432⟩,⟨⟨(R u70 Z677 70),Z3575,(R u70 Z677 70),(R u70 Z677 70)⟩,⟨Z1379,Z4065,Z1379,Z1379⟩,(R u7 Z1967 7),(R (R Z2591 u116 116) u122 122)⟩,⟨⟨Z871,Z3771,Z871,Z871⟩,⟨Z1517,(R Z4135 u45 45),Z1517,Z1517⟩,(R Z2164 u122 122),Z2819⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2458208 ok2458208)
