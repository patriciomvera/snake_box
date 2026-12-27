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
private def s2458208 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 1720444884832075870) (lf 286739) (lf 286739)) (node (lf 1368103) (lf 14228185172) (lf 1368103) (lf 1368103)) (lf 140200686117023) (lf 15101272265)) (node (node (lf 1433735) (lf 3195157) (lf 1433735) (lf 1433735)) (node (lf 12685025453) (lf 138549740404776) (lf 12685025453) (lf 12685025453)) (lf 117111478853827) (lf 140202699612375)) (node (node (lf 12416376981) (lf 3162443) (lf 12416376981) (lf 12416376981)) (node (lf 33538661720085) (lf 123159530176596) (lf 33538661720085) (lf 33538661720085)) (lf 5167996997) (lf 6913024071)) (node (node (lf 4228112407) (lf 3391869) (lf 4228112407) (lf 4228112407)) (lf 34638576115755) (lf 8043744303020015894674) (lf 17114718443))) (node (node (node (lf 172037) (lf 17249067257) (lf 172037) (lf 172037)) (node (lf 127005875314855) (lf 16912539772) (lf 127005875314855) (lf 127005875314855)) (lf 106115691421857) (lf 53332555767837)) (node (node (lf 1812111379) (lf 3277089) (lf 1812111379) (lf 1812111379)) (node (lf 16040468655) (lf 102266795671606) (lf 16040468655) (lf 16040468655)) (lf 47834057990211) (lf 12986944728738600517664)) (node (node (lf 828750302433935496) (lf 3359063) (lf 828750302433935496) (lf 828750302433935496)) (node (lf 34638307680295) (lf 15302606948) (lf 34638307680295) (lf 34638307680295)) (lf 5436465223) (lf 6913040425)) (node (node (lf 10805829789) (lf 1089553) (lf 10805829789) (lf 10805829789)) (lf 1548349) (lf 972894631594852500) (lf 2105583))) (node (node (node (lf 1122313) (lf 9482770506747171569856) (lf 1122313) (lf 1122313)) (node (lf 6789194545579406164104) (lf 14228267092) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 9445602264933595480224) (lf 123709890928845)) (node (node (lf 46732801122323) (lf 3178801) (lf 46732801122323) (lf 46732801122323)) (node (lf 11879686313) (lf 117660227125306) (lf 11879686313) (lf 11879686313)) (lf 8486430125394151096454) (lf 9445746396616225063072)) (node (node (lf 120409073868947) (lf 3424613) (lf 120409073868947) (lf 120409073868947)) (node (lf 855785096552431766) (lf 139653278580836) (lf 855785096552431766) (lf 855785096552431766)) (lf 16040845519) (lf 13355992209000575352874)) (node (node (lf 6644129827) (lf 14362386518) (lf 6644129827) (lf 6644129827)) (lf 139100906021021) (lf 999917878962176150) (lf 1666398938913718322))) (node (node (node (lf 1679493) (lf 3383707) (lf 1679493) (lf 1679493)) (node (lf 102816082649251) (lf 16912621692) (lf 102816082649251) (lf 102816082649251)) (lf 15235342531) (lf 53332690001951)) (node (node (lf 47832447049751) (lf 3440955) (lf 47832447049751) (lf 47832447049751)) (node (lf 12148170899) (lf 15705047146) (lf 12148170899) (lf 12148170899)) (lf 7969930299079227113608) (lf 15772475619)) (node (node (lf 12684861595) (lf 3391859) (lf 12684861595) (lf 12684861595)) (lf 12416639145) (lf 1728595) (lf 2072805)) (node (node (lf 55528894308389) (lf 17046741118) (lf 55528894308389) (lf 55528894308389)) (lf 34638576148511) (lf 119311441764553) (lf 8389615675)))) (node (node (node (node (lf 1204357) (lf 14093884496544365527102) (lf 1204357) (lf 1204357)) (node (lf 56628003282983) (lf 1785991) (lf 56628003282983) (lf 56628003282983)) (lf 140200551866543) (lf 122610379350227)) (node (node (lf 1695919) (lf 3211543) (lf 1695919) (lf 1695919)) (node (lf 1548461) (lf 12886376500) (lf 1548461) (lf 1548461)) (lf 117111747322053) (lf 140202699579599)) (node (node (lf 12416376969) (lf 3178833) (lf 12416376969) (lf 12416376969)) (node (lf 11363464594523139899412) (lf 136353669906516) (lf 11363464594523139899412) (lf 11363464594523139899412)) (lf 6241755205) (lf 13208364209366475784230)) (node (node (lf 10805829783) (lf 3506557) (lf 10805829783) (lf 10805829783)) (lf 94905178124557991190806554) (lf 46734814781461) (lf 16040911055))) (node (node (node (lf 1220741) (lf 17249067201) (lf 1220741) (lf 1220741)) (node (lf 127005875364007) (lf 11275477032) (lf 127005875364007) (lf 127005875364007)) (lf 106115691323553) (lf 68725718556701)) (node (node (lf 5570256915) (lf 3178789) (lf 5570256915) (lf 5570256915)) (node (lf 12819226791) (lf 117659958689846) (lf 12819226791) (lf 12819226791)) (lf 98531217785703672605851654) (lf 123710025212121)) (node (node (lf 972878685320429704) (lf 3490135) (lf 972878685320429704) (lf 972878685320429704)) (node (lf 11437260579666835947542) (lf 16913219708) (lf 11437260579666835947542) (lf 11437260579666835947542)) (lf 6375989319) (lf 8121000009)) (node (node (lf 123708011454623) (lf 12080021509) (lf 123708011454623) (lf 123708011454623)) (lf 68723570860077) (lf 52232775720983) (lf 17248936113))) (node (node (node (lf 237585) (lf 3219847) (lf 237585) (lf 237585)) (node (lf 828759099802173576) (lf 1786001) (lf 828759099802173576) (lf 828759099802173576)) (lf 5033730115) (lf 139103322218653)) (node (node (lf 10537312403) (lf 3506485) (lf 10537312403) (lf 10537312403)) (node (lf 1466419) (lf 126456320278586) (lf 1466419) (lf 1466419)) (lf 44535120453701) (lf 6778806339)) (node (node (lf 2214830107) (lf 3424615) (lf 2214830107) (lf 2214830107)) (node (lf 66524279136309) (lf 139653412798566) (lf 66524279136309) (lf 66524279136309)) (lf 53331750412361) (lf 15772442795)) (node (node (lf 12013838499) (lf 15033475168) (lf 12013838499) (lf 12013838499)) (lf 139101174472877) (lf 1777753) (lf 15168323762))) (node (node (node (lf 918828892453732484) (lf 3195149) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 837765199746654370) (lf 100066832859176) (lf 837765199746654370) (lf 837765199746654370)) (lf 1613893) (lf 69825364418591)) (node (node (lf 12282159251) (lf 3309887) (lf 12282159251) (lf 12282159251)) (node (lf 12550824099) (lf 116561655005256) (lf 12550824099) (lf 12550824099)) (lf 972891882211803272) (lf 15772442787)) (node (node (lf 14832378013) (lf 3539315) (lf 14832378013) (lf 14832378013)) (lf 12953526453) (lf 5839151171) (lf 2072749)) (node (node (lf 99517145063587) (lf 11275395112) (lf 99517145063587) (lf 99517145063587)) (lf 69823216672815) (lf 136904298930391) (lf 2072701)))) (node (node (node (node (lf 1335431) (lf 140754603065566) (lf 1335431) (lf 1335431)) (node (lf 56628540203047) (lf 15301927012) (lf 56628540203047) (lf 56628540203047)) (lf 7084410014100092207262) (lf 999920078253867210)) (node (node (lf 270353) (lf 3162395) (lf 270353) (lf 270353)) (node (lf 4228243499) (lf 14631206964) (lf 4228243499) (lf 4228243499)) (lf 7822338331541218279556) (lf 9371954918371161194654)) (node (node (lf 12416458901) (lf 3162451) (lf 12416458901) (lf 12416458901)) (node (lf 103915996881045) (lf 123159664394326) (lf 103915996881045) (lf 103915996881045)) (lf 14832738507) (lf 130857387704518)) (node (node (lf 12819095707) (lf 3408255) (lf 12819095707) (lf 12819095707)) (lf 103916399648923) (lf 12544200349672429731908) (lf 140203773485287))) (node (node (node (lf 73735) (lf 141304224751809) (lf 73735) (lf 73735)) (node (lf 1384489) (lf 12215001142) (lf 1384489) (lf 1384489)) (lf 141300197728441) (lf 123709890977997)) (node (node (lf 14161191059) (lf 3227943) (lf 14161191059) (lf 14161191059)) (node (lf 1450033) (lf 126456051843126) (lf 1450033) (lf 1450033)) (lf 118211393167559) (lf 141302345474265)) (node (node (lf 87421711769747) (lf 3375457) (lf 87421711769747) (lf 87421711769747)) (node (lf 105015777091735) (lf 128657893703776) (lf 105015777091735) (lf 105015777091735)) (lf 14027448519) (lf 1621361843396968520)) (node (node (lf 15101075617) (lf 12482723845) (lf 15101075617) (lf 15101075617)) (lf 106115557187765) (lf 12617969311018801217558) (lf 1712305))) (node (node (node (lf 368669) (lf 3293443) (lf 368669) (lf 368669)) (node (lf 58827026554915) (lf 15302008932) (lf 58827026554915) (lf 58827026554915)) (lf 6644359235) (lf 8265136760400524181660)) (node (node (lf 117110136283283) (lf 3424567) (lf 117110136283283) (lf 117110136283283)) (node (lf 3557187603) (lf 139650460008506) (lf 3557187603) (lf 3557187603)) (lf 5436416069) (lf 6913024035)) (node (node (lf 4093911069) (lf 3309929) (lf 4093911069) (lf 4093911069)) (node (lf 1405189058262892584) (lf 138555109113976) (lf 1405189058262892584) (lf 1405189058262892584)) (lf 123709085573321) (lf 1925349)) (node (node (lf 15235080355) (lf 15436128358) (lf 15235080355) (lf 15235080355)) (lf 7084401006900703232156) (lf 53332287348809) (lf 141303956054201))) (node (node (node (lf 385055) (lf 3326221) (lf 385055) (lf 385055)) (node (lf 3020251173) (lf 116559507521576) (lf 3020251173) (lf 3020251173)) (lf 46734412161093) (lf 140202833862875)) (node (node (lf 14429905047) (lf 3195205) (lf 14429905047) (lf 14429905047)) (node (lf 33538930286643) (lf 125357748158536) (lf 33538930286643) (lf 33538930286643)) (lf 120410282221763) (lf 6778560549)) (node (node (lf 8117414157133615939732) (lf 3424633) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 16711622837) (lf 14698586323) (lf 1957999)) (node (node (lf 99517413531813) (lf 12214919222) (lf 99517413531813) (lf 99517413531813)) (lf 106115691405495) (lf 16711885015) (lf 1711436586065559612)))) (node (node (node (node (lf 1597603) (lf 140203706269886) (lf 1597603) (lf 1597603)) (node (lf 100616656707747) (lf 15704580202) (lf 100616656707747) (lf 100616656707747)) (lf 9371810785588483047582) (lf 999919527894007962)) (node (node (lf 1319057) (lf 3440925) (lf 1319057) (lf 1319057)) (node (lf 7449600047) (lf 128654940913716) (lf 7449600047) (lf 7449600047)) (lf 1630279) (lf 1843297)) (node (node (lf 14564139157) (lf 3391829) (lf 14564139157) (lf 14564139157)) (node (lf 846776247694688404) (lf 136353804124246) (lf 846776247694688404) (lf 846776247694688404)) (lf 14832738501) (lf 130857387475110)) (node (node (lf 14966841503) (lf 3539327) (lf 14966841503) (lf 14966841503)) (lf 855787295844221082) (lf 121510599237829) (lf 140203773485231))) (node (node (node (lf 1122439) (lf 17249018081) (lf 1122439) (lf 1122439)) (node (lf 97318121824421) (lf 1573009) (lf 97318121824421) (lf 97318121824421)) (lf 141300197630113) (lf 139103053766869)) (node (node (lf 12013756563) (lf 3162411) (lf 12013756563) (lf 12013756563)) (node (lf 106114751783081) (lf 139650191573046) (lf 106114751783081) (lf 106114751783081)) (lf 127007486173379) (lf 8302034753247350751392)) (node (node (lf 120409073885339) (lf 3514795) (lf 120409073885339) (lf 120409073885339)) (node (lf 105015642742935) (lf 126459138850916) (lf 105015642742935) (lf 105015642742935)) (lf 14966972619) (lf 58830516477995)) (node (node (lf 2885984291) (lf 13422862408) (lf 2885984291) (lf 2885984291)) (lf 103916399665325) (lf 122609976631495) (lf 1007667))) (node (node (node (lf 1286289) (lf 3449251) (lf 1286289) (lf 1286289)) (node (lf 10994736874783114616866) (lf 15704662122) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 14161584323) (lf 9298167940976408625308)) (node (node (lf 117110136348821) (lf 3178809) (lf 117110136348821) (lf 117110136348821)) (node (lf 3959840787) (lf 1786048) (lf 3959840787) (lf 3959840787)) (lf 110514274869385) (lf 15504023779)) (node (node (lf 6241624093) (lf 3285391) (lf 6241624093) (lf 6241624093)) (lf 136901614297269) (lf 14027432137) (lf 16980467941)) (node (node (lf 1351717) (lf 16644087928) (lf 1351717) (lf 1351717)) (lf 9298010295745849426076) (lf 66526963769429) (lf 16711876792))) (node (node (node (lf 1302673) (lf 3260687) (lf 1302673) (lf 1302673)) (node (lf 11611234469) (lf 125355600674856) (lf 11611234469) (lf 11611234469)) (lf 97926090784102505085681668) (lf 123710025162911)) (node (node (lf 118209782210711) (lf 3227975) (lf 118209782210711) (lf 118209782210711)) (node (lf 29140480991253) (lf 138551887888456) (lf 29140480991253) (lf 29140480991253)) (lf 129207314768067) (lf 15369543845)) (node (node (lf 4228128799) (lf 3539321) (lf 4228128799) (lf 4228128799)) (lf 16711622825) (lf 14430134467) (lf 69826438291535)) (node (node (lf 6641602578041397330052) (lf 1572999) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 106115691372719) (lf 136903762026697) (lf 140754468700348))))) (node (node (node (node (node (lf 548883) (lf 1720444884832075838) (lf 548883) (lf 548883)) (node (lf 30239321546787) (lf 14362001415) (lf 30239321546787) (lf 30239321546787)) (lf 105015911309487) (lf 16711950553)) (node (node (lf 1695879) (lf 3227925) (lf 1695879) (lf 1695879)) (node (lf 1450157) (lf 139649252048936) (lf 1450157) (lf 1450157)) (lf 125907571876035) (lf 122610245099679)) (node (node (lf 14563860629) (lf 3195211) (lf 14563860629) (lf 14563860629)) (node (lf 11363464596172608782372) (lf 125358553464916) (lf 11363464596172608782372) (lf 11363464596172608782372)) (lf 6241755211) (lf 7449927751)) (node (node (lf 6375596055) (lf 3416479) (lf 6375596055) (lf 6375596055)) (lf 94905178124558541550665770) (lf 1744981) (lf 16040943823))) (node (node (node (lf 303109) (lf 141304358969569) (lf 303109) (lf 303109)) (node (lf 100617059360931) (lf 17046683655) (lf 100617059360931) (lf 100617059360931)) (lf 141300197744829) (lf 68725987057741)) (node (node (lf 5570207763) (lf 3293473) (lf 5570207763) (lf 5570207763)) (node (lf 11745452199) (lf 12886392886) (lf 11745452199) (lf 11745452199)) (lf 56630687883331) (lf 12986944728738600452128)) (node (node (lf 972865490509791368) (lf 3408215) (lf 972865490509791368) (lf 972865490509791368)) (node (lf 34638307680279) (lf 15436824678) (lf 34638307680279) (lf 34638307680279)) (lf 6376005711) (lf 8121016393)) (node (node (lf 106113677910173) (lf 1187973) (lf 106113677910173) (lf 106113677910173)) (lf 33539064504365) (lf 990909030104334484) (lf 1958097))) (node (node (node (lf 9740205138888510980100) (lf 3162371) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 828759099802173604) (lf 14362001425) (lf 828759099802173604) (lf 828759099802173604)) (lf 9445602264933327044768) (lf 139103322218709)) (node (node (lf 46732801187861) (lf 3375413) (lf 46732801187861) (lf 46732801187861)) (node (lf 12953460909) (lf 14631256122) (lf 12953460909) (lf 12953460909)) (lf 8486466154191170060422) (lf 1859683)) (node (node (lf 837756402579759250) (lf 3457381) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 855784546461073558) (lf 128658296356966) (lf 855784546461073558) (lf 855784546461073558)) (lf 8781650092566125297862) (lf 13355992207350703931434)) (node (node (lf 87650737709102135901454371) (lf 1785861) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (lf 106115557138605) (lf 972895731106496662) (lf 1859795))) (node (node (node (lf 1417373) (lf 3178761) (lf 1417373) (lf 1417373)) (node (lf 129204361715875) (lf 17046683665) (lf 129204361715875) (lf 129204361715875)) (lf 14161633475) (lf 69825498701903)) (node (node (lf 10256632915856606773254) (lf 3522875) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 12550856883) (lf 16644571256) (lf 12550856883) (lf 12550856883)) (lf 936859236700815496) (lf 15504007363)) (node (node (lf 14832345243) (lf 3424627) (lf 14832345243) (lf 14832345243)) (lf 136901614297257) (lf 5839167571) (lf 1876173)) (node (node (lf 55528894341157) (lf 1187847) (lf 55528894341157) (lf 55528894341157)) (lf 69823216705591) (lf 136903762043093) (lf 8523833451)))) (node (node (node (node (lf 1335429) (lf 141304358887615) (lf 1335429) (lf 1335429)) (node (lf 56628540153895) (lf 15033171975) (lf 56628540153895) (lf 56628540153895)) (lf 140200551866527) (lf 122610379350219)) (node (node (lf 927837191354318982) (lf 3227927) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 1433647) (lf 109963242962996) (lf 1433647) (lf 1433647)) (lf 125907840344261) (lf 140202699579551)) (node (node (lf 14563860617) (lf 3211601) (lf 14563860617) (lf 14563860617)) (node (lf 101716973740197) (lf 138552693194836) (lf 101716973740197) (lf 101716973740197)) (lf 12249052440094493458500) (lf 131407143526599)) (node (node (lf 12819112095) (lf 3539325) (lf 12819112095) (lf 12819112095)) (lf 105016045559987) (lf 51133264076821) (lf 16040911023))) (node (node (node (lf 1351813) (lf 141304358772929) (lf 1351813) (lf 1351813)) (node (lf 6715398561535624495238) (lf 12080021521) (lf 6715398561535624495238) (lf 6715398561535624495238)) (lf 141300197744817) (lf 12839366271999003951132)) (node (node (lf 10134659219) (lf 3195173) (lf 10134659219) (lf 10134659219)) (node (lf 16040452263) (lf 14631223350) (lf 16040452263) (lf 16040452263)) (lf 113812943986883) (lf 141302345490653)) (node (node (lf 972878685320413320) (lf 3277149) (lf 972878685320413320) (lf 972878685320413320)) (node (lf 11437233557518980268054) (lf 17047437438) (lf 11437233557518980268054) (lf 11437233557518980268054)) (lf 7449731143) (lf 8120999977)) (node (node (lf 12953329821) (lf 12080685108) (lf 12953329821) (lf 12953329821)) (lf 68723570860061) (lf 52232641470535) (lf 16040730801))) (node (node (node (lf 368657) (lf 3227907) (lf 368657) (lf 368657)) (node (lf 828759099802157192) (lf 15033171985) (lf 828759099802157192) (lf 828759099802157192)) (lf 5570601027) (lf 139103053717709)) (node (node (lf 12147925139) (lf 3522869) (lf 12147925139) (lf 12147925139)) (node (lf 3691421747) (lf 128655343566906) (lf 3691421747) (lf 3691421747)) (lf 48933166964805) (lf 6778806307)) (node (node (lf 1946378261) (lf 3457383) (lf 1946378261) (lf 1946378261)) (node (lf 66524279136297) (lf 136355146301546) (lf 66524279136297) (lf 66524279136297)) (lf 53331750395977) (lf 15772246187)) (node (node (lf 15235063971) (lf 15301640197) (lf 15235063971) (lf 15235063971)) (lf 139101174472861) (lf 53332287348821) (lf 2039929))) (node (node (node (lf 253969) (lf 3244301) (lf 253969) (lf 253969)) (node (lf 1053937981860438178) (lf 102265856147496) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 55530236715075) (lf 12913153249393488019486)) (node (node (lf 14429642899) (lf 3350935) (lf 14429642899) (lf 14429642899)) (node (lf 12550824083) (lf 117661166649416) (lf 12550824083) (lf 12550824083)) (lf 1663051) (lf 8634112179769926238370)) (node (node (lf 12684861589) (lf 3252619) (lf 12684861589) (lf 12684861589)) (lf 136902151184565) (lf 5839151123) (lf 16980418765)) (node (node (lf 125905424130211) (lf 12080021511) (lf 125905424130211) (lf 125905424130211)) (lf 69823216672799) (lf 15101272279) (lf 208915598884956)))) (node (node (node (node (lf 1597575) (lf 140754603065534) (lf 1597575) (lf 1597575)) (node (lf 88858040197222780681601030) (lf 15435874311) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 9371810785588751548590) (lf 999920078253867162)) (node (node (lf 401425) (lf 3195163) (lf 401425) (lf 401425)) (node (lf 7449468971) (lf 123157382692916) (lf 7449468971) (lf 7449468971)) (lf 8412634141899923931268) (lf 9371954918371161129118)) (node (node (lf 14563942549) (lf 3277139) (lf 14563942549) (lf 14563942549)) (node (lf 846777897163571364) (lf 125358687682646) (lf 846777897163571364) (lf 846777897163571364)) (lf 1679563) (lf 130857387704486)) (node (node (lf 14966579355) (lf 3441023) (lf 14966579355) (lf 14966579355)) (lf 105015911276699) (lf 12544200349672429731860) (lf 131407411994831))) (node (node (node (lf 188423) (lf 17249050849) (lf 188423) (lf 188423)) (node (lf 2751782949) (lf 12482723857) (lf 2751782949) (lf 2751782949)) (lf 106115557105825) (lf 139103322218715)) (node (node (lf 10403111059) (lf 3309863) (lf 10403111059) (lf 10403111059)) (node (lf 1369121227842879504) (lf 128655075131446) (lf 1369121227842879504) (lf 1369121227842879504)) (lf 127007486189767) (lf 123709890961569)) (node (node (lf 120407194837147) (lf 3408225) (lf 120407194837147) (lf 120407194837147)) (node (lf 101717107859607) (lf 136354475212896) (lf 101717107859607) (lf 101717107859607)) (lf 14966989007) (lf 1621361843262521384)) (node (node (lf 8265006124671624773776) (lf 12483338298) (lf 8265006124671624773776) (lf 8265006124671624773776)) (lf 106115557187757) (lf 12617996333166656798742) (lf 140753461969072))) (node (node (node (lf 630813) (lf 3326211) (lf 630813) (lf 630813)) (node (lf 58827831894059) (lf 15435874321) (lf 58827831894059) (lf 58827831894059)) (lf 5570650179) (lf 9298167940976811344028)) (node (node (lf 12147990677) (lf 3473719) (lf 12147990677) (lf 12147990677)) (node (lf 3959873587) (lf 13423345736) (lf 3959873587) (lf 3959873587)) (lf 5973286981) (lf 7181459523)) (node (node (lf 6241394717) (lf 3391851) (lf 6241394717) (lf 6241394717)) (node (lf 106115288719541) (lf 139654620758136) (lf 106115288719541) (lf 106115288719541)) (lf 14027448521) (lf 2072811)) (node (node (lf 12013887651) (lf 15704342533) (lf 12013887651) (lf 12013887651)) (lf 9298023808194401697964) (lf 66526963769431) (lf 17181909208))) (node (node (node (lf 647199) (lf 3162383) (lf 647199) (lf 647199)) (node (lf 4094009387) (lf 117659019165736) (lf 4094009387) (lf 4094009387)) (lf 55530505183301) (lf 123710025195679)) (node (node (lf 100615985488019) (lf 3227973) (lf 100615985488019) (lf 100615985488019)) (node (lf 31339638579221) (lf 126457259802696) (lf 31339638579221) (lf 31339638579221)) (lf 129207314784459) (lf 1603336999258325028)) (node (node (lf 1302559) (lf 3449251) (lf 1302559) (lf 1302559)) (lf 12953526441) (lf 14295916739) (lf 69826438324327)) (node (node (lf 125905692598437) (lf 12482723847) (lf 125905692598437) (lf 125905692598437)) (lf 106115691405487) (lf 123709622493385) (lf 208915598639164)))) (node (node (node (node (lf 873787397950718084) (lf 141304359002361) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 127004935774371) (lf 16643981319) (lf 127004935774371) (lf 127004935774371)) (lf 9371806279240076607646) (lf 1810525)) (node (node (lf 1450129) (lf 3178785) (lf 1450129) (lf 1450129)) (node (lf 11879702699) (lf 136351522422836) (lf 11879702699) (lf 11879702699)) (lf 47833655337027) (lf 53332690051161)) (node (node (lf 12416458889) (lf 3424597) (lf 12416458889) (lf 12416458889)) (node (lf 846777897163456660) (lf 138552827412566) (lf 846777897163456660) (lf 846777897163456660)) (lf 1679557) (lf 1071983720075411622)) (node (node (lf 8191210140627843104918) (lf 1105925) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 855787295844155546) (lf 121510330671253) (lf 140203773452495))) (node (node (node (lf 1237127) (lf 17249018049) (lf 1237127) (lf 1237127)) (node (lf 101716168335525) (lf 13422362641) (lf 101716168335525) (lf 101716168335525)) (lf 7121298999747529801888) (lf 121510733455517)) (node (node (lf 7748434236364146507923) (lf 3195179) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 11879702697) (lf 12886425658) (lf 11879702697) (lf 11879702697)) (lf 127008023044291) (lf 9445746397716005191840)) (node (node (lf 102815008776339) (lf 3309923) (lf 102815008776339) (lf 102815008776339)) (node (lf 855785096552530086) (lf 128658162139236) (lf 855785096552530086) (lf 855785096552530086)) (lf 16040714443) (lf 13355992209000575549514)) (node (node (lf 2886000675) (lf 14227767301) (lf 2886000675) (lf 2886000675)) (lf 103916399665309) (lf 118211661586583) (lf 811091))) (node (node (node (lf 1417361) (lf 3482023) (lf 1417361) (lf 1417361)) (node (lf 96218878664867) (lf 16643981329) (lf 96218878664867) (lf 96218878664867)) (lf 15235326147) (lf 1826911)) (node (node (lf 7822230220957683957892) (lf 3277113) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 12282405043) (lf 15033958496) (lf 12282405043) (lf 12282405043)) (lf 119311039013063) (lf 15772459235)) (node (node (lf 85837127663781805736280084) (lf 3309935) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 106115288719529) (lf 15101206733) (lf 15772459181)) (node (node (lf 29139809902627) (lf 16912449541) (lf 29139809902627) (lf 29139809902627)) (lf 9298023808193998979228) (lf 66526426865737) (lf 140754200232120))) (node (node (node (lf 1433745) (lf 3293455) (lf 1433745) (lf 1433745)) (node (lf 12684992683) (lf 126455112319016) (lf 12684992683) (lf 12684992683)) (lf 97926681079912863791333380) (lf 140202833862863)) (node (node (lf 7896026205551422750854) (lf 3342663) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 33538930286629) (lf 139651399532616) (lf 33538930286629) (lf 33538930286629)) (lf 981897982156300482) (lf 125909249589412)) (node (node (lf 6375612447) (lf 3187075) (lf 6375612447) (lf 6375612447)) (lf 9150449853405433594024) (lf 14430134419) (lf 69826438291503)) (node (node (lf 8412490009117514285188) (lf 13422362631) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 106115691372703) (lf 14564368585) (lf 2089087))))) (node (node (node (node (node (lf 548899) (lf 1720444884831944766) (lf 548899) (lf 548899)) (node (lf 56627600613411) (lf 14362402902) (lf 56627600613411) (lf 56627600613411)) (lf 105015911309471) (lf 16711885001)) (node (node (lf 1433759) (lf 3277077) (lf 1433759) (lf 1433759)) (node (lf 12684992677) (lf 100067638165556) (lf 12684992677) (lf 12684992677)) (lf 117111747289283) (lf 140202699612367)) (node (node (lf 10805764233) (lf 3457357) (lf 10805764233) (lf 10805764233)) (node (lf 11363464596172608782356) (lf 126458065109076) (lf 11363464596172608782356) (lf 11363464596172608782356)) (lf 5436448837) (lf 7449927719)) (node (node (lf 6375858207) (lf 3441021) (lf 6375858207) (lf 6375858207)) (lf 94905178124558541550665754) (lf 48933972369429) (lf 16040943791))) (node (node (node (lf 565253) (lf 141304358969537) (lf 565253) (lf 565253)) (node (lf 127005338427555) (lf 17046757502) (lf 127005338427555) (lf 127005338427555)) (lf 106115691389105) (lf 68725987057693)) (node (node (lf 1812127763) (lf 3359011) (lf 1812127763) (lf 1812127763)) (node (lf 12819226795) (lf 109963377180726) (lf 12819226795) (lf 12819226795)) (lf 56630687948871) (lf 12986944728738332016672)) (node (node (lf 972878685320429716) (lf 3424599) (lf 972878685320429716) (lf 972878685320429716)) (node (lf 34638307581975) (lf 15705260138) (lf 34638307581975) (lf 34638307581975)) (lf 7449747535) (lf 8121016361)) (node (node (lf 12953329823) (lf 11274616837) (lf 12953329823) (lf 12953329823)) (lf 33539064504349) (lf 990910679573102740) (lf 1958065))) (node (node (node (lf 13490266249) (lf 3187075) (lf 13490266249) (lf 13490266249)) (node (lf 792726454291169416) (lf 14362484822) (lf 792726454291169416) (lf 792726454291169416)) (lf 9445602263833815416992) (lf 123709890928797)) (node (node (lf 10182836931262867980292) (lf 3391797) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 12953460905) (lf 123157785346106) (lf 12953460905) (lf 12953460905)) (lf 8486466157489704943750) (lf 6913040483)) (node (node (lf 981871590655615122) (lf 3506533) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 1515577) (lf 136354877866086) (lf 1515577) (lf 1515577)) (lf 1712209) (lf 16040943819)) (node (node (lf 11208532131) (lf 1785989) (lf 11208532131) (lf 11208532131)) (lf 106115557138589) (lf 999917878962077846) (lf 1859763))) (node (node (node (lf 1679517) (lf 3227913) (lf 1679517) (lf 1679517)) (node (lf 129205167055019) (lf 17046839422) (lf 129205167055019) (lf 129205167055019)) (lf 15235375299) (lf 69825498701855)) (node (node (lf 10256777031044682629126) (lf 3162431) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 12282388643) (lf 16913006716) (lf 12282388643) (lf 12282388643)) (lf 972888033719779464) (lf 15504007331)) (node (node (lf 10805813397) (lf 3473779) (lf 10805813397) (lf 10805813397)) (lf 16711622839) (lf 5704933443) (lf 1876141)) (node (node (lf 88255274378863047984037892) (lf 1187975) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 69823216705583) (lf 14564384981) (lf 8523833403)))) (node (node (node (node (lf 1597573) (lf 141304358756543) (lf 1597573) (lf 1597573)) (node (lf 30239724199971) (lf 15033491552) (lf 30239724199971) (lf 30239724199971)) (lf 140200551833775) (lf 122610379350171)) (node (node (lf 1187857) (lf 3277079) (lf 1187857) (lf 1187857)) (node (lf 7449485359) (lf 116560312827956) (lf 7449485359) (lf 7449485359)) (lf 125908377215173) (lf 9371954918371161194702)) (node (node (lf 14564139159) (lf 3244369) (lf 14564139159) (lf 14564139159)) (node (lf 103915996995733) (lf 139652204838996) (lf 103915996995733) (lf 103915996995733)) (lf 14027432139) (lf 131407143526567)) (node (node (lf 14966595743) (lf 3359103) (lf 14966595743) (lf 14966595743)) (lf 105016045559963) (lf 48933972254741) (lf 17114718415))) (node (node (node (lf 1613957) (lf 17249050873) (lf 1613957) (lf 1613957)) (node (lf 8486285992611741450374) (lf 12080783412) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 141300197744801) (lf 12839492372788570325020)) (node (node (lf 10403094675) (lf 3309861) (lf 10403094675) (lf 10403094675)) (node (lf 16040583343) (lf 123157516910646) (lf 16040583343) (lf 16040583343)) (lf 118210990497987) (lf 123710025179345)) (node (node (lf 1269787) (lf 3277151) (lf 1269787) (lf 1269787)) (node (lf 11437260579666835849238) (lf 125359358771296) (lf 11437260579666835849238) (lf 11437260579666835849238)) (lf 7449862223) (lf 6778593321)) (node (node (lf 15100813469) (lf 12214255621) (lf 15100813469) (lf 15100813469)) (lf 68723570810925) (lf 12617996333166656897094) (lf 2105553))) (node (node (node (lf 630801) (lf 3260675) (lf 630801) (lf 630801)) (node (lf 1400875) (lf 15033573472) (lf 1400875) (lf 1400875)) (lf 6644342851) (lf 139103053717661)) (node (node (lf 14295408787) (lf 3359031) (lf 14295408787) (lf 14295408787)) (node (lf 3959857203) (lf 136351925076026) (lf 3959857203) (lf 3959857203)) (lf 4899528773) (lf 7181492323)) (node (node (lf 4093878299) (lf 3211625) (lf 4093878299) (lf 4093878299)) (node (lf 66524279119913) (lf 138554169589866) (lf 66524279119913) (lf 66524279119913)) (lf 12396576851988690042896) (lf 131407411962027)) (node (node (lf 11476983971) (lf 15301910628) (lf 11476983971) (lf 11476983971)) (lf 139100905971885) (lf 48934106603593) (lf 8120901689))) (node (node (node (lf 385041) (lf 3260685) (lf 385041) (lf 385041)) (node (lf 1053944578930204834) (lf 12886278184) (lf 1053944578930204834) (lf 1053944578930204834)) (lf 46734412128323) (lf 123710025195735)) (node (node (lf 12282224791) (lf 3547567) (lf 12282224791) (lf 12282224791)) (node (lf 6863008549520194945170) (lf 14631370824) (lf 6863008549520194945170) (lf 6863008549520194945170)) (lf 1486230763086635074) (lf 1876069)) (node (node (lf 14832345237) (lf 3375481) (lf 14832345237) (lf 14832345237)) (lf 12416622761) (lf 12470386349580669698066) (lf 16980418733)) (node (node (lf 99517413499043) (lf 12080701492) (lf 99517413499043) (lf 99517413499043)) (lf 11732412989545260630046) (lf 136903762043081) (lf 208915598884924)))) (node (node (node (node (lf 1335443) (lf 140754602934462) (lf 1335443) (lf 1335443)) (node (lf 88859811084653856798556166) (lf 15436144742) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 9371810785588751548574) (lf 999920078253801626)) (node (node (lf 663569) (lf 3244315) (lf 663569) (lf 663569)) (node (lf 4228243495) (lf 125356405981236) (lf 4228243495) (lf 4228243495)) (lf 8412670172895966150788) (lf 9371954918370892693662)) (node (node (lf 12416360585) (lf 3342675) (lf 12416360585) (lf 12416360585)) (node (lf 846777897163571348) (lf 126458199326806) (lf 846777897163571348) (lf 846777897163571348)) (lf 14027432133) (lf 1071983720075411622)) (node (node (lf 12819095703) (lf 3473791) (lf 12819095703) (lf 12819095703)) (lf 102816351084699) (lf 12544182333624451366932) (lf 131407411994799))) (node (node (node (lf 319495) (lf 17249050817) (lf 319495) (lf 319495)) (node (lf 3825541157) (lf 12483436602) (lf 3825541157) (lf 3825541157)) (lf 141300197728433) (lf 123709890977949)) (node (node (lf 12013723795) (lf 3408169) (lf 12013723795) (lf 12013723795)) (node (lf 106114751783085) (lf 136351656640566) (lf 106114751783085) (lf 106114751783085)) (lf 127008023060679) (lf 141302345441441)) (node (node (lf 102814874558611) (lf 3440993) (lf 102814874558611) (lf 102814874558611)) (node (lf 105015642841255) (lf 138553498501216) (lf 105015642841255) (lf 105015642841255)) (lf 16040730831) (lf 1925227)) (node (node (lf 1335331) (lf 1572869) (lf 1335331) (lf 1335331)) (lf 106115557187741) (lf 122610110881991) (lf 1007715))) (node (node (node (lf 630829) (lf 3350935) (lf 630829) (lf 630829)) (node (lf 58827831861283) (lf 15436226662) (lf 58827831861283) (lf 58827831861283)) (lf 13356277955) (lf 9298167940976811278492)) (node (node (lf 14295474325) (lf 3506487) (lf 14295474325) (lf 14295474325)) (node (lf 3691405347) (lf 14228652116) (lf 3691405347) (lf 3691405347)) (lf 99135164195684672269221896) (lf 7181459491)) (node (node (lf 4093878293) (lf 3441003) (lf 4093878293) (lf 4093878293)) (node (lf 101717107974313) (lf 139654889193596) (lf 101717107974313) (lf 101717107974313)) (lf 15101206735) (lf 1925325)) (node (node (lf 15235113123) (lf 15704563818) (lf 15235113123) (lf 15235113123)) (lf 9298023808194401697948) (lf 66526426882121) (lf 17181909176))) (node (node (node (lf 647215) (lf 3211535) (lf 647215) (lf 647215)) (node (lf 4094009381) (lf 14631108648) (lf 4094009381) (lf 4094009381)) (lf 55531042054213) (lf 123710025162959)) (node (node (lf 118208171532435) (lf 3342661) (lf 118208171532435) (lf 118208171532435)) (node (lf 33538661834789) (lf 128656283091016) (lf 33538661834789) (lf 33538661834789)) (lf 120410416439491) (lf 15369789637)) (node (node (lf 2214846491) (lf 3473785) (lf 2214846491) (lf 2214846491)) (lf 136902151184553) (lf 14295916691) (lf 69826438324303)) (node (node (lf 125906229469349) (lf 12483354682) (lf 125906229469349) (lf 125906229469349)) (lf 106115691405471) (lf 136904298930389) (lf 17249050845)))) (node (node (node (node (lf 1089541) (lf 17249067261) (lf 1089541) (lf 1089541)) (node (lf 100617059377319) (lf 16644104312) (lf 100617059377319) (lf 100617059377319)) (lf 106115691421881) (lf 53332555767885)) (node (node (lf 1712273) (lf 3211553) (lf 1712273) (lf 1712273)) (node (lf 11879702695) (lf 138550545711156) (lf 11879702695) (lf 11879702695)) (lf 47834058006599) (lf 53332690018385)) (node (node (lf 14563942537) (lf 3473749) (lf 14563942537) (lf 14563942537)) (node (lf 1499191) (lf 139652339056726) (lf 1499191) (lf 1499191)) (lf 1810637) (lf 8121016421)) (node (node (lf 1318945) (lf 1089543) (lf 1318945) (lf 1318945)) (lf 846779546229620890) (lf 990910679573217476) (lf 140203773452463))) (node (node (node (lf 1368199) (lf 141303956119745) (lf 1368199) (lf 1368199)) (node (lf 92919941079177) (lf 13422960712) (lf 92919941079177) (lf 92919941079177)) (lf 9445602264933595545776) (lf 139103053766861)) (node (node (lf 1220629) (lf 3260715) (lf 1220629) (lf 1220629)) (node (lf 12953460911) (lf 109963645616186) (lf 12953460911) (lf 12953460911)) (lf 127008023109831) (lf 9445746397716005126304)) (node (node (lf 120407194820755) (lf 3375461) (lf 120407194820755) (lf 120407194820755)) (node (lf 855785096552530070) (lf 136354743648356) (lf 855785096552530070) (lf 855785096552530070)) (lf 14966972615) (lf 13355992209000575549482)) (node (node (lf 3422871587) (lf 14228168788) (lf 3422871587) (lf 3422871587)) (lf 139100906021045) (lf 122609976533143) (lf 811059))) (node (node (node (lf 1679505) (lf 3514795) (lf 1679505) (lf 1679505)) (node (lf 102816082665643) (lf 16644186232) (lf 102816082665643) (lf 102816082665643)) (lf 13624729795) (lf 53332690001999)) (node (node (lf 1237015) (lf 3359035) (lf 1237015) (lf 1237015)) (node (lf 12550840499) (lf 15302393956) (lf 12550840499) (lf 12550840499)) (lf 114912455598217) (lf 15369789635)) (node (node (lf 10805813403) (lf 3482023) (lf 10805813403) (lf 10805813403)) (lf 12953526455) (lf 15101206729) (lf 16980467917)) (node (node (lf 55528894275619) (lf 16912523388) (lf 55528894275619) (lf 55528894275619)) (lf 1564735) (lf 66526963769417) (lf 8523849851))) (node (node (node (lf 1695889) (lf 3326223) (lf 1695889) (lf 1695889)) (node (lf 1417387) (lf 128654135607336) (lf 1417387) (lf 1417387)) (lf 97926681115941660810297348) (lf 140202833862815)) (node (node (lf 10805764245) (lf 3408201) (lf 10805764245) (lf 10805764245)) (node (lf 33538930286613) (lf 117661971955796) (lf 33538930286613) (lf 33538930286613)) (lf 1053955576194228418) (lf 1892455)) (node (node (lf 2080595991) (lf 3219847) (lf 2080595991) (lf 2080595991)) (lf 1531963) (lf 14698569923) (lf 13503516619794991923246)) (node (node (lf 8412526040113556504708) (lf 13422878792) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 140200686117047) (lf 16711885013) (lf 69827243663455))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 1720444884026638398) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 30239724216359) (lf 1785863) (lf 30239724216359) (lf 30239724216359)) (lf 140200551866551) (lf 9150593986187843240136)) (node (node (lf 1695903) (lf 3162391) (lf 1695903) (lf 1695903)) (node (lf 1417381) (lf 102266661453876) (lf 1417381) (lf 1417381)) (lf 125908377182403) (lf 140202699612319)) (node (node (lf 14563942551) (lf 3490125) (lf 14563942551) (lf 14563942551)) (node (lf 11363446580124630417428) (lf 128657088397396) (lf 11363446580124630417428) (lf 11363446580124630417428)) (lf 6241787981) (lf 61029808365639)) (node (node (lf 10805829787) (lf 3473789) (lf 10805829787) (lf 10805829787)) (lf 94905178115550791936065562) (lf 51132995624981) (lf 17114718439))) (node (node (node (lf 1122437) (lf 17249067233) (lf 1122437) (lf 1122437)) (node (lf 127005875298467) (lf 11274616849) (lf 127005875298467) (lf 127005875298467)) (lf 141300197744825) (lf 68725718556749)) (node (node (lf 5570224147) (lf 3424547) (lf 5570224147) (lf 5570224147)) (node (lf 16040452267) (lf 116560447045686) (lf 16040452267) (lf 16040452267)) (lf 98530627489893313900199942) (lf 12986944727638820388896)) (node (node (lf 972878684649324680) (lf 3473751) (lf 972878684649324680) (lf 972878684649324680)) (node (lf 11437260579666835947558) (lf 16644784248) (lf 11437260579666835947558) (lf 11437260579666835947558)) (lf 6375989323) (lf 6912811049)) (node (node (lf 15100813471) (lf 11275378728) (lf 15100813471) (lf 15100813471)) (lf 68723570860085) (lf 1761367) (lf 17248936145))) (node (node (node (lf 7379454313395251101828) (lf 3195139) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 828755251310133384) (lf 1785873) (lf 828755251310133384) (lf 828755251310133384)) (lf 4765294659) (lf 139103322218701)) (node (node (lf 10182981046450943836164) (lf 3424565) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 7084346957107568115856) (lf 125356808634426) (lf 7084346957107568115856) (lf 7084346957107568115856)) (lf 1646665) (lf 7181475939)) (node (node (lf 1286173) (lf 3408231) (lf 1286173) (lf 1286173)) (node (lf 31339772813353) (lf 138553901154406) (lf 31339772813353) (lf 31339772813353)) (lf 53331750412365) (lf 16040943787)) (node (node (lf 11476967587) (lf 15033171973) (lf 11476967587) (lf 11476967587)) (lf 139101174472885) (lf 999917328870719638) (lf 1728691))) (node (node (node (lf 1679533) (lf 3178765) (lf 1679533) (lf 1679533)) (node (lf 129205167022243) (lf 98967321215016) (lf 129205167022243) (lf 129205167022243)) (lf 8338874188302428700867) (lf 69825364418639)) (node (node (lf 10671546515) (lf 3277119) (lf 10671546515) (lf 10671546515)) (node (lf 12282388627) (lf 17047224446) (lf 12282388627) (lf 12282388627)) (lf 972891882211819656) (lf 15772442819)) (node (node (lf 12684894365) (lf 3506547) (lf 12684894365) (lf 12684894365)) (lf 106115288703145) (lf 5704933395) (lf 2072781)) (node (node (lf 95119098552483) (lf 11274616839) (lf 95119098552483) (lf 95119098552483)) (lf 69823216705567) (lf 123709622509769) (lf 8255266875)))) (node (node (node (node (lf 1204359) (lf 140203773386943) (lf 1204359) (lf 1204359)) (node (lf 56628540137507) (lf 15301640199) (lf 56628540137507) (lf 56628540137507)) (lf 140200551833759) (lf 121510733373595)) (node (node (lf 139273) (lf 3293463) (lf 139273) (lf 139273)) (node (lf 3154468903) (lf 117659824472116) (lf 3154468903) (lf 3154468903)) (lf 125908377247941) (lf 8265145767599913156766)) (node (node (lf 10805747849) (lf 3342673) (lf 10805747849) (lf 10805747849)) (node (lf 103916265447573) (lf 14631485526) (lf 103916265447573) (lf 103916265447573)) (lf 13758980293) (lf 131407143297191)) (node (node (lf 10671579287) (lf 3383707) (lf 10671579287) (lf 10671579287)) (lf 103916399648939) (lf 51132995510293) (lf 17114718383))) (node (node (node (lf 1105927) (lf 141304224751841) (lf 1105927) (lf 1105927)) (node (lf 8486322024707295297670) (lf 12214255633) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 106115557171377) (lf 123709890978005)) (node (node (lf 12013707411) (lf 3211559) (lf 12013707411) (lf 12013707411)) (node (lf 8781505959783715651750) (lf 125356540198966) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 127007083520195) (lf 123710025113761)) (node (node (lf 1270031589472165906) (lf 3318163) (lf 1270031589472165906) (lf 1270031589472165906)) (node (lf 11437260579116744491030) (lf 126458870415456) (lf 11437260579116744491030) (lf 11437260579116744491030)) (lf 14027448523) (lf 8120770601)) (node (node (lf 123708011454621) (lf 12214902838) (lf 123708011454621) (lf 123708011454621)) (lf 68723570810909) (lf 12617996333166656897046) (lf 2105521))) (node (node (node (lf 368645) (lf 3285391) (lf 368645) (lf 368645)) (node (lf 58827831877675) (lf 15301640209) (lf 58827831877675) (lf 58827831877675)) (lf 5570617411) (lf 9298167940976811344076)) (node (node (lf 99516339626131) (lf 3408183) (lf 99516339626131) (lf 99516339626131)) (node (lf 3557187619) (lf 138550948364346) (lf 3557187619) (lf 3557187619)) (lf 5436416071) (lf 6913024067)) (node (node (lf 2214830101) (lf 3260777) (lf 2214830101) (lf 2214830101)) (node (lf 1405189058262908968) (lf 139653681234026) (lf 1405189058262908968) (lf 1405189058262908968)) (lf 114912858317001) (lf 1071985919098699946)) (node (node (lf 12013854883) (lf 15435874309) (lf 12013854883) (lf 12013854883)) (lf 139100905971869) (lf 66526426882133) (lf 206716306915384))) (node (node (node (lf 647185) (lf 3293453) (lf 647185) (lf 647185)) (node (lf 1417261) (lf 109962437656616) (lf 1417261) (lf 1417261)) (lf 55531042021443) (lf 123710025195727)) (node (node (lf 14429708439) (lf 3178821) (lf 14429708439) (lf 14429708439)) (node (lf 1482805) (lf 123158724870216) (lf 1482805) (lf 1482805)) (lf 120410416455883) (lf 6778806309)) (node (node (lf 14832607389) (lf 3408249) (lf 14832607389) (lf 14832607389)) (lf 136901614280873) (lf 14430150867) (lf 1135035764260307116)) (node (node (lf 125906229436579) (lf 12214255623) (lf 125906229436579) (lf 125906229436579)) (lf 11732696719070564040734) (lf 14564384969) (lf 1711436586065559612)))) (node (node (node (node (lf 1597587) (lf 1153061708313116862) (lf 1597587) (lf 1597587)) (node (lf 96218610196643) (lf 15704342535) (lf 96218610196643) (lf 96218610196643)) (lf 9371810785588751483038) (lf 990912328639266970)) (node (node (lf 1187977) (lf 3277083) (lf 1187977) (lf 1187977)) (node (lf 7449468967) (lf 126455917625396) (lf 7449468967) (lf 7449468967)) (lf 8412670172896167501956) (lf 9371950412022486253726)) (node (node (lf 14563844233) (lf 3375445) (lf 14563844233) (lf 14563844233)) (node (lf 828761849185206420) (lf 128657222615126) (lf 828761849185206420) (lf 828761849185206420)) (lf 1712333) (lf 127008761233574)) (node (node (lf 14966579351) (lf 3506559) (lf 14966579351) (lf 14966579351)) (lf 855787295844221098) (lf 12544200349672429617172) (lf 140203773485263))) (node (node (node (lf 581639) (lf 141304224555201) (lf 581639) (lf 581639)) (node (lf 89462576903014139050622984) (lf 1572881) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (lf 141300197728417) (lf 121510733455565)) (node (node (lf 14161207443) (lf 3457321) (lf 14161207443) (lf 14161207443)) (node (lf 11879702701) (lf 138550679928886) (lf 11879702701) (lf 11879702701)) (lf 118211393151171) (lf 9445746397716005191888)) (node (node (lf 120407060603027) (lf 3490145) (lf 120407060603027) (lf 120407060603027)) (node (lf 105015642841239) (lf 139653010145376) (lf 105015642841239) (lf 105015642841239)) (lf 13893198023) (lf 61030076801067)) (node (node (lf 2617548835) (lf 1572997) (lf 2617548835) (lf 2617548835)) (lf 139101174472891) (lf 122610110881943) (lf 1007699))) (node (node (node (lf 9887797121271134814212) (lf 3416479) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 10994520702001000833058) (lf 15704342545) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 13624713411) (lf 9298154428528259072156)) (node (node (lf 14295670933) (lf 3522871) (lf 14295670933) (lf 14295670933)) (node (lf 3691405331) (lf 14362869846) (lf 3691405331) (lf 3691405331)) (lf 119310502125765) (lf 106993846205060452603936802)) (node (node (lf 6241361941) (lf 3457387) (lf 6241361941) (lf 6241361941)) (lf 12416639157) (lf 123709085556937) (lf 1925293)) (node (node (lf 8338730055520019054755) (lf 16643981317) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 9298023808194401632412) (lf 53332287332425) (lf 140754200232120))) (node (node (node (lf 9961593105864873607174) (lf 3244303) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 11879686315) (lf 123156577386536) (lf 11879686315) (lf 11879686315)) (lf 55531042086981) (lf 140202833862871)) (node (node (lf 118209782145171) (lf 3162439) (lf 118209782145171) (lf 118209782145171)) (node (lf 33538661834773) (lf 136352864600136) (lf 33538661834773) (lf 33538661834773)) (lf 129207314800843) (lf 15369789605)) (node (node (lf 2214846487) (lf 3506553) (lf 2214846487) (lf 2214846487)) (lf 16711688377) (lf 14698602707) (lf 69826438324271)) (node (node (lf 125906229502117) (lf 1572871) (lf 125906229502117) (lf 125906229502117)) (lf 140200686117051) (lf 15101272277) (lf 16980353213)))) (node (node (node (node (lf 73733) (lf 141304359002305) (lf 73733) (lf 73733)) (node (lf 127005338443943) (lf 16912449543) (lf 127005338443943) (lf 127005338443943)) (lf 106115691421873) (lf 68725987057749)) (node (node (lf 1543675923) (lf 3244321) (lf 1543675923) (lf 1543675923)) (node (lf 12819243183) (lf 139650057355316) (lf 12819243183) (lf 12819243183)) (lf 56630687899719) (lf 12986944728738600517712)) (node (node (lf 14564139169) (lf 3490133) (lf 14564139169) (lf 14564139169)) (node (lf 34638441930775) (lf 15034171488) (lf 34638441930775) (lf 34638441930775)) (lf 1695823) (lf 6913040457)) (node (node (lf 1297054836638056464) (lf 1106053) (lf 1297054836638056464) (lf 1297054836638056464)) (lf 855786745484361882) (lf 990910679573217428) (lf 9372022478413690945710))) (node (node (node (lf 1630343) (lf 17248821441) (lf 1630343) (lf 1630343)) (node (lf 101716705222823) (lf 14227767313) (lf 101716705222823) (lf 101716705222823)) (lf 9445602264933595545760) (lf 139103053766813)) (node (node (lf 29139004465171) (lf 3309867) (lf 29139004465171) (lf 29139004465171)) (node (lf 106114751766697) (lf 116560715481146) (lf 106114751766697) (lf 106114751766697)) (lf 7896134315035445444742) (lf 9445746397715736690848)) (node (node (lf 120409073901723) (lf 3391845) (lf 120409073901723) (lf 120409073901723)) (node (lf 828762948696850582) (lf 138553766936676) (lf 828762948696850582) (lf 828762948696850582)) (lf 16040714439) (lf 13355938164155175485482)) (node (node (lf 6644097059) (lf 14362001413) (lf 6644097059) (lf 6644097059)) (lf 139100906021037) (lf 999917878962176198) (lf 679987))) (node (node (node (lf 1286277) (lf 3547567) (lf 1286277) (lf 1286277)) (node (lf 129205167038635) (lf 16912449553) (lf 129205167038635) (lf 129205167038635)) (lf 14161600707) (lf 69825498701911)) (node (node (lf 47832446984211) (lf 3391803) (lf 47832446984211) (lf 47832446984211)) (node (lf 12148170915) (lf 15436611686) (lf 12148170915) (lf 12148170915)) (lf 972891882211819716) (lf 15369789603)) (node (node (lf 10537361557) (lf 3359091) (lf 10537361557) (lf 10537361557)) (lf 136902151184567) (lf 8265082710607389065360) (lf 16980467885)) (node (node (lf 29140078370853) (lf 17046683653) (lf 29140078370853) (lf 29140078370853)) (lf 34638576148527) (lf 123709622509781) (lf 8389615723))) (node (node (node (lf 1302663) (lf 3178773) (lf 1302663) (lf 1302663)) (node (lf 11879686309) (lf 136350717116456) (lf 11879686309) (lf 11879686309)) (lf 112713432342723) (lf 122610245099727)) (node (node (lf 10134659209) (lf 3424585) (lf 10134659209) (lf 10134659209)) (node (lf 31339638464533) (lf 14631469140) (lf 31339638464533) (lf 31339638464533)) (lf 1679437) (lf 7449927779)) (node (node (lf 6375596059) (lf 3375485) (lf 6375596059) (lf 6375596059)) (lf 34638710399019) (lf 14698569875) (lf 16040943847)) (node (node (lf 8412526040113757855876) (lf 14227767303) (lf 8412526040113757855876) (lf 8412526040113757855876)) (lf 140200686117039) (lf 136904298930377) (lf 69826438225983))))))
set_option maxRecDepth 524288 in
private def p2458208 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x30166028802991b12d42e24c8b87420e62644c7730e11321e42c8970912325ec4484c758cb631d2642c5c90fa5320e0cc841899032014296880298ff0b741cc489392fa224a63ec5f90fb131ee63a88c298f3197c3e78c25100931de2d6852b100131d6430898d100931ce162844298e30b8c19e4c6b804a00846354c6f86b21f52636c48f00d131ae2b18594916f0b6c1ac833c90b7216c45b4c698cfe13dc30c4c678eda01a2632c3750fa9318e30f859698c31e1c4094c5f8976171a62ec96f18b7260c4c04c598bc61f5a62bc36b0fa931562b785c298a717b43e94c5187ee2e22627c65b0b81313616d83530679312e34185c698930b142224c478ee21c4a465c5711195311661d8302988713e430c48cb8c5e184a42fc85f119531061628248987f1a2c3c7808a987b0c1c61dc8c51873215c61bc96f0f9d30d61e4806898670b6c1aa833e9287217448f491d8b2a250c4ae891c9863247c617c939119130b64c1891898570dbc3ec4c2986ce309e0fa8242984b25b4611c98f1319308634085c6983f17d43e94c1d931a21844b687ce98370b9c172801a916325ac4584c199062305e1af87d491bb218446e4c15859a304e0118021060d30461af87d697fb12d45fe4c0f891a13a2606c077109221d2605c5f90fa521264248893025d30262d68809180f2494602c9731325300e1b58c0190761f525ffc4b50e2d23e64b588f897fb15bc2f085c297f71b6438b4bf98f0e1eca5e6cbcd11892fde1e3844497eb17a45f9c8390fa522f64ac88bc97e30b341d3830297df0f0c0344bed920225ec4774beb8df6146c3b2806897d31bec28d8490976714fc5d94be78f3a14fc0454be584ce1d3a5f1c78901152f763bf874e97a71b1c39d4bb3855a022a5cec8211021202e372801a8ebf2e7459887df166a1f8c59b8bd30ebe2ecc4058bd3173a2cc43f18b370fbe2cd458f8a4d141a27241e083bf00d22f7430a84ef17be20625eecb9d16622ecc40587e3166e0e3440c4bb3973a2cc43ef8b350fc62cdc5268b1f101628345d98409178d202e5ce8b310fc62cdc5068a4d163e202c3c78bb290172f4c5ce8b310fc62cdc3ef8b35163e29345068bdd10162f7c29d8615071a1fe25eecb9d16621f8c59b87df17b62cd25e9cb9d16621f8c59b87df166a2c7c5268a0d139218f431f8069077e2f4c5ef8be317ba20525f1cbb30c1a2f8612e839a97bf102c204808a97bb2e7459887df166a1f8c40e8b3697a72f4c1758a0d13920ba400d87c7173a2cc458f87df166a1f8c59b868509ea18641c98bdb903a20525e9cb9d16621f7c59a8b1f0c7a29344e4863f00d20efc5e98bd984fa0e5a5ebc591093211a42334bd3973a2cc458f8a4d0fc62cdc506840b0812022c5d98bd297ab1b943e44bd38fbe2cd43f18b3717a320745e7c78d10212f364c1896e929725744a5420f841e08445bfcb7f000d2f2e40e8810979302f42c94bc7903a204a5e2c0b50f912f0e205868b10312f062ba87c8977f0e640cc8612977b05043094ba387ea0e625cecb9d0e962e741338a0d13922e8c5cf8b1e9777216c4a14bb984160c9a5dbc5af0b262e965d48920974729344e48ba3174a2e8c5ce826504be293450689c9163e04e45d980690a3a18425dac49f15dd2e8e5d18619163d2e8e5ce826504ce097c58f8a4d141a272430b8bb3166e1f7459a8ba30c7e01a25d9c6870d0a022a5d8c857118a0c125d7c6e10f912ea64308916974718f430b8b9f8afe15f400d4b9d949a27245cf8b9d0f861f141ce8ba317522cdc3ee8b35163e0f041df8617175718f40344ba997462e7c5ce87c5073e1f0c5268a0d081610240458b1f0d0a18625d1cb9f173a1f141ce839f149a28345d18b370816102404584f7163d2e765068a4d17562cdc5d78b9d0e9e2e7c4e48ba9163e13dc0458409175a0e7a5d7cbab166e2e7c50689c908160e7c3e382e905d6006c5d48b1f0d0e18625d5cb9f149a28344e487dd166a2c7c5d584f917460e745d6c2e905d6006a5d1c7dd166a0f045d14bab8eba0f0431f839d0f8e185a5cfca4d141a27245cf8161163e04fc0a08b97174e2e7459b87dd0eba2cd25d3c74f05122e862898068973f2e844e48a0d172e2e9c174801b163e293450689c9027e04e427c875d0e9e2cd43ee8b9e974f27245068b97149a0e5c0c88ba70e9e144c5d4801b163e04e427b806901160a1c15481d6975313e458f4ba78322293450689c9055a022c3cb8ba5966e1f7459a8b1f02721d725d1ca4d13921f7459a8b1f077e13cc0344ba182822c7a5cfcb37173b1e643cb808a973721d45ccc057109221a2421c843000d2e5e37386e900352e560038057108625ec4334b93931e23325c8c81b10212e365c68872971f1da40344b8d92f624223afc81d0ff11d763af875d00d12e2e27b86850c212e2616e83b107312e1e3e28b6a970b0f8c4014b83896a16fa5c0c4f508cd2dfe03b884712fa21d25bec87500ed2dee3f58b7990b226125bbc36102512dd62bc857b00352dce25a8b7184361c5a5b7c0f10b852db625a8b6b84421c5a5b4c48d15dd2d9e06b85a096cb2d643e74b6383ea1bea5b0cb61162217745754b618ba617545774b5f95460d245444b5d9626174c5964b5996b22d6c57e85d316012d6e2ec85cf16212d665848b190b962cca5abc029015a057c0a1807900d1) (q (ReplayFast.packedGroup 6 0x29142e580dd0ac6027404c8097176e16bc05e892110c2245c2c88469147204ac1b98dbe9b2303745208a450ac6196c30d8099012e370c52e85cf0b5e2edc49080bd10c225b46c8812a9b87290430d865b0d56325664a8099012e01644d18dc301d20d9406d812a9b87026404b807913ca03ec055812b1b830ddc51c4c958132025c64a8dc114ba0dc40954dc181ba29142b1809d0132025c2e785af1242218448b859108d204ac1b68dbf94521cbc6dec4e91479325606e8a4500f2279405e80ab01f6325452e85cf176f158c5db4dbb99be25b2304c609149136e630d86bc9b6f158c2c84db58136025c1b18d4a9b671dc44004d938932138a6c7c35f146124766c98a590d8e172405e8db51482363c2f88605148a247451e4d8f94ba36cc52e8d8f0d3229746da85a70c0e29646da8a410ac602f408c86ed0b92027404d809713ca016c4d1872b0e3a368c5148a55049235dc0e2822114ca07f451887e30cbe032c00d84af09c611a42ca89171232218442b8921131a25bc2d78ca9063e1f3a6dac5fd0bf635c452e4db3949a18046b84d8f9b1e29126d8c36f0fa936be2b185929b5b1c7452a4dab844e1c6a6d4c2270e2d369e04e80970e5a357a6d2c4fd0c31368e04d80970e56092c5144da189fa185a6cec65f100136662b1861f192e164a48ec56308ea24743794d939b2629746ce81d91b3228a43028d8c9b3f206c3ea4d9d9b2629746ce8371145936760f08d9b86f228a26ccc09b012e092a6cbc09b012e0d8c1254d938b921bc442b896f1b2536561ee83e308820edc51a4d9383b2026c04b872b1452092c6c8c3450f9d35fe2b488428c5b141c02b886d109e24ac31646f19afe28a4378872b14b9363e2f78d709b1315942b38b949b070b7c170801a8de335fc51481e1145a26044b0891903b21bc46c48d83148a17b46c64d838b9229646c18a410bf236363968a3c9b1720b43ea4d838d8e158c6c18595017a0c5a6c4c35914621cb451e85f90bda2904522856314b21b1c2e485951b0602f418c83a11b0a28d41de8a611b0f1f7c3f64d858fce0b4c3e04d8385920b743e087e7146936062f685e3147a11d45204c05864e30144684d7f83b2026c04b824b1afb0dcc51c484792fa211a5cdcb9b00ed35de02e805b1aee1dba6bdc2cb065135e61b7824a9ac3026c04c83491ac228e26bbc09d013620745fc4d758d0229226b9c65b0c25219e43380569ae31ca451e4d6b8cb635aa6b7c09b01320d141a4843b07e228c25bdcb7b12e135b61fb84409ad718445244845893211a42714843908a210a6b4c3dd074211026b3c49f0b5935866b08a309acb25dc4a1859290b3261442c8d6392e21f3a6b0c3fd0885357e2718a3c98d315dc6344d5d9006201429686651ab701dc3be887b125e256a480c97b12010f5622b850f09290f4e1ea806307a535660e28333062d355e2b886129aab20d46a987671869354e3fc864d196d354636286c7168a1dfc5a54d4f8fba1fbc4bf8861131a2e126a6c35b1a9708841244c35879630d26a4c78b044a1c4a6a3c35b0675319e3b58c669a0312f46804d458a3a01a4324876e9a8714642484d418af212ec69f87110b8e1e2c3c480f9011534fe00c84bb0e221c5c3c5822a9a7b146424a4d3b8f161eca69cc78714a934de01d803f0b8e2812695c05b00ba1dba3b6c76b0eda34aa69acd311a5a28f43968d338ec22942698c02b005a26e4393872d13a22734697c6d90df534b63b487671a572eac0348d2987961fe2693cd2715e61cb453d4d278e3e1c845374bab8c7e2eaa692c53b0a5e1eca691c78d0aa61eca690c3fd1029347e1b981b10251347630086be9a370f1c18a4d1989661c4262ac5e518a92f8e3c58be29a2f05a428e8b8e9a2b120c37d4c6b8b9e31aa689c2bb0f65344615c82489a1f0afc1254d0d83d2342e10b82469a13086419f4d078f8e0cf2682c6d916c5340e2598d018f121c4267fc2010e3533f624685a499f71e1c3894cf987c632a267bcc2d12dd33d61b887d499bb1b84388485d93ae217466e8cb099e70d143eb4ce390c224842d64caf8fd62326611897e90bb275c66e8ce3135233bc4df87d5004600841b289ad05960c1c464885d123e1f4c2e485fd195d33c63c08b9c99df17c43e94ced8fea167266eccdd13ad33ae430898d195133a632f8ca919cf301c2d64ce592e62492671c37119ba1f52670cba50b59337e4c7892099bb20ec4da4cdb86e21f6266cc37119af17c43ec4cd580ee0fb443c895911cd334e2ae8c0e99a315c43e44ccf8db61f22666c023004230f61658c3c999715842e34c918a463242624c3671891318e012802118c524b616e83b1062521f61b382c50875215603b885510f919ae43c884f125a19aa664c3dd1951323e2bb8c8e998f0d643ec4cc582820e7a661c76300d13306430898d10021dc43d94cbf878e1fe265ec779100132ee1b187d899732de43f74cb78ece2e3a65ac3fd18992de65bc88c699672de448d4cb1868a1f52657cc6b137532b61f88c70995708843894ca98cbe2012653c53f0f6532963cd881099471b64650c4b50e2130ce1108c32993f200464ecc23126130fe4098c3f1029326e154808a9933216449a4c97923e1fbc42e898897532ea44c64c9586b21f5a649c6630d4a32462928800918b260c4624c8f8cda170249fc983127d) (ReplayFast.packedGroup 6 0x38fe1ee8a31013602641f18a3514720edc086843a9c7b01e402c8e3b8172050a71cc45d0c3238dc3e44c1b9346279460d4e3780f2016417182e7028538d616d87c89c670b8c3e44e31934627946c187c89c5f0dcc21d4e2d86521ee44014e2b903a38a63c388109c4f027404b89e500fa139c2748481098938962608017003211846cac2ed0f9130e603d807d18721fd26c7c09b01320f746ca8d8f0885388e3b88d329b2b026c04c8d949c43086c3894e1d8e46387270fc2dd199d38766078a3c9c370cdc3e44c0f813a025c6074cf799ee164270cc2e10f9130be2b785be923f247c61783048b03005400c858090ef21dc03b4d398f661c8c69c4e17899e1a7a6e2c09d0136371270ac3dd0875384e49a86a69c231c8c52a4e0f903e348249bc939126d2e0e2b78b829c1b005c0a08da49c171e0440c4e098b92381e1b287d89c0b026404b83710bfa239a701c5610f9138063db85ae9bff0ddc2214dfd904a026c04c83fd06be110a6fdc0d706d204aa6bac7e1074e1fba304cd750c1237e64148a3890af1c8c51e46ab813a025c24685fb09d1182630d86ab148a35d43048857147137de2fe87d29beb337c4984857813a026c42b880f0f65215e530809b0132110c22083a10fe6215c1bb8a5c90af0d144c0885712de29243e786710ba629326e9c35d08851826355860900fa01e431c86430d1d35d6355860900fa01e434a862f0d2d1aae3558d751ba62984532865b0c3637ce3ee809d013637ca430c5e30fa51aae3558a5d109f20ec51c46ab9aea1aac526884f1462374c5308a650c12186c3e5884117ae21846df87cf0b92177451e8373131a28a26dfc7dd16f5263604e80970e5613a42468a5090c318244278a3117ae35d46e98a6114ca196c30d88610f9e17746df8a3c90c31f7404d809912da25bc4308857131a260440287ef07ba37961d0843a97af026404b8345069228b42f288e781ae04aa427cd7514ca374c53087dd0c1215bc32d861b1bca0d1451c8df50d562f5c52687eb14720c7453087dd13c6026c04c808d13ca017402d8059134625fc4c0886110ae26344998801100a1a7c350829907ba32440bc843b00ee21e442788e707da0df41ec82db189a1f2419d80f703a22e5c00d86dd0edd37d63ee809b0132110c22283dd074220146f6c8c90fdd37966f68d751ba629846f28a5d14ca1f7432d861b013a026c3e78bd71be71ecc3b88df18fd637be464880097af17246f28d751ba61aac5eb88409bdb35d46e98a6114ca37ae3ee8de98c362dea6f3c85713021faa6dec09d012e1ca46de4de58c12378e2f187d906be28e26f0c6a10fde377662d89329bb3026404b80f106ca04a26e9c60900fa01e431c86430d2536fe30485e1013a026404b8129025616f42cd84e08de3034418c46a981e23152304c05d00b2182435486770d021942354c6a90c12196c3a986f08e9b1d341cf4d8183ea092a378ca5914ca1f8c37888010ee21fd604e809b0fea1eca699c09d013620b43d946f1931a26444308857127a36fc52e882d1a661b1c39a87d30de236043794dbf8ec22944394871d147a36fc25a8a549b7f027404b85ef09cd367e04e8097096a17b42734d6192e623424a4c973129130e63a9879e97af026404b8bb781e20d74094491981e204a2354c60900ba016432c866d0cad182603e80790c121aa434a460980ba016430486590ce2195a304c07900fa1aa4347860b1482291452685cb1b7e182432d861b13ca268c61c87c51b3e29743038dd3176e0b6c170801b01f624643e7809b0132025c1a2812114720c3440f8444976f29743e285cb0cb6186c4f289a3145a2edc51882e7003624643e78a39068a207c6b049198ac625b44b7886110ae248448c8bd70b592ede52e8a2d0692172c32d861b176d374e3548dbf148229743038a45149a172c32d861b05be0b945168a3106922ede5db87ce9b3f186c40d8d9f1b0b1f145208a45149a172c03d89e50c0a33d41b28379147a36146e9822b1a66158c5d2847514aa164438b89170932338a6e9ca3d0f8a2914520807d13ca268c00c81cf097e2fa438b8a51174a29526c2c05b134607240fc4c398c121f24361807900fa1aa4347860d1482291452685cb1b7e158c04d809913ca268c51c881f1bb2374c36e86df0db6006c52c8ddd14ba377c221844507fa0fdc1e38a31146a28b46c28d61187225826efc119021a02ea6eec377103e1f526e9ca55148229143548a4d0b96196c30d8dd29bb7005400b86ea9bb31f245d786d91aed375e491898312c137561bb87d49ba729445d28dd314792e962b1849f08ea16b45d285909ba7027404b8dcf1ba3118422d84e29b9f027404b807d13ca01744d184c5092a138a64ac81b0e42366c3ea4bb78b96158c04e809712da25bc430885712422464422c5ad108a1642405c9e513461b8c40546a99482291430d8099012e1aa45db8c9514ba173c6e487cf12de215c48c8daf017a048a6e6c2db1b971b643e44dc98132025c6e3c345025137163d987870ec229546e1c71d14a136fe5208a45192a29742e78bb70c36026404b812902460d1405e87cf19ee36ba64ccc9912e136461d087ee992b325435587d299c333846d74c9580fa01e402e80590d2a196440d87d2976f290432d861b00fa01e402e80591b22293434a8659176e297440d8c94976f))) (q (ReplayFast.packedGroup 6 0x2ce4736caf10e4e29e269bce751c0a20842d386810aee20544088cf11a6e1e3c0458191032a184c30c85c70c7a39b273dce751c0a20843c38e2b0fa6204c34585b50e32326e01e8c9a9cf31e3c73bc409102539d63448bd09ce711d45764e7185761e3c3d94e6f805200b42d04e6d88ba13f2735ca09011539a620788149ccf1ecc3b3855e9ccb0b341658aa09cc715bc2f1859e9c0b208404d809d0ec229443d988210f0e295470287d29cc328740454e5f832a171a712ce250b8d397600b80191b29118e309861508c613f272dc6c50d8e2d0a6f9c1610c2d21ce4bd88729baf115c27e4c39805205ac65b49258f82375c2d6491b805200b42d1484594aa2114532809d01361e1c6fc87b2908b1fd453085e914ba29441968a490c361f744228a4d0c5e29042b185cf0e5228f43f5898512e6246c2c884690c0236f2422c7f50bd2297452a8a51065a169c02c805d0c361a642e9865f0cb229843ee8a5d0ff6026c04c809700f22794394872b147a28a46f987eb108226146a6897312e21f3c1a285fb18711fd62f48a5d14a20cb42d38a490c12027404b861b0c6618e45268b591482158c72d8a550e5228f471587f514ca1dc43bf865f14b21f8c400899312e6246c49288449aef12646bb4e5b8bd2370e6e18a5c9cb301dc071887912b222326cdc2cd060535de06e85b0992b101c1a14c39825204ac05580fa8bd335dc2f48a550ec2294464a8d770bd230e26bbcd770bfa366c5328e5790421f4a6cdc61b14920cb42f48d770c5e29346cd8a5514c21f743a88a590ee639566578e369b37169c6cd8a509c9b1f7c3f54e378fba36726f1c7dd0fd5366e52a871f1c4e28f26bbc609013a026402c805d0cb220e46cd45e98bd21d4c6bb4d83934627946c14d779aee17a43708a49065a182402c805d0cb215c43e48de31c6e392e2fc884e9c6f1b842d389e500fa12fc716c77f0e21378e37084f90c3238f41ca8bdc9aef182404e80991aee28f42ff8e2c9aef0cb430485e91492169c03d805b13ca01f4263877f1aed366e30186be996732cc2c84d8592e6246a6bbc6e10e2212fc00c857d09f21d3c30c8269072a1f225cfc791102117a62f4884f909e1f4a358c82d0fa517a65248609134601742f487c31bc61b8c36c8a51123a1ac431c8495173e1f547268da71b352e7e04c80970fa20482358c5e90db234aa2f4c5e900b201745cf86b10bfa19625cfc5e9173d25064b98940973f027404d87b30f0e29945cf860314992e7e1968a610c36197c6f945e994b20cb42d38a491346279402e861b0c6618e45268761105a35dc52887d514ca197c3f18d850f9215f45cf84950bd2369c5b88a288bd329243198a4d065a197c31c8a410fea1dc42b185c910021264673432d948a0cb452e85f10bd138162f6871f1479378e03e805d10161b847244b979c6e378c60d45e9865a29742f4882d172d378e22e8618972f0cb43e98a5c8bd32e5c1968a5d148a016402e85e30bd219625cbcde314622984522832d14ba29242bb860900b6016430d85c101ba392c7028a2d172e395451a83d91aea26144b988d11cae299472c83dd102a209451c4e5985960ca451c8345104a1f5a72bca351aea26144b988d114620b2c04d809900f601e43fd83e308360ca451c8345087539565248609148a15dc2e085bf013602644d189e5175a117422a86190b420e441c98101087628e25cbca490c1229142bb85c11c9616fc02d89a313ca01f402e80eb0f92202c5cb84610982303c3b74e5390761f4a702ce4b065a381452e4e4b8c120cb452e809d0132016402e86591c5b20e435f4de3948a0cb452e8de30bd237626f1ca45065a297402c805d1bc6196247fc97311fd0cb652286090136025c02c805d065a38b472586591c3a28e452a8d4d14521cbc51e8b838bc22e0a725c609013a02647258a490aee18243588e449ca329343178a409c9f1ca45284e478b92391607885c09c5b391c5328a610c12027404c805900ba186c7168e4f1c8a29546df87cf1c3a172435f86589c9f38b45188609013a026402c805d17ae1964725c5eb0d7d39165308e4714ca1f7430d87eb130a25cc4b88a490c12392c3178e451499392e7168e4714ca29843ee8609013a026402c805d0c36196435f85c91c7f2dec3e74e2d9462298402c805d1c9638b471f8e4714ca2924304862f149a37ac722ce450f9d392e02c805d17ae38fe32c8e39907e28e2716ca551472016402e883f1c3a19626aec0d106292fde04d809917ed0cb65248633149a18e452085d9148a391c53285770c12026c04c8e391462392c2df85c701ba38fc727832d17ef0d141a48a39145a20d45fb432d8dfa278c046807d00ba1f3c4b8896d12e6263c4c988cd1c5a0cb41948771052e08043dc82d31aba1c6c51a87351c1a202a727ce471871235e47688d69c97391c61c8a490aee18244d189e500fa017425d8e4d0f922eb471e86190ea613f271cca49148a15dc3048e4b0b8e170471c84bb18361f24726c70b0fe938e652485770c12279403e85ef0982118471c4e4b81e22912723ce471b8b20746e24e479c8e182404e8099104e1afc40885e70f0e38467088a3c9c8f016402e8e470cb1392600b80b31b49391e70e8e4314a9387638e872314a228f42f08e1c9c8b17242ee8b831479390e30487871bf22042720c7e31005) (q (ReplayFast.packedGroup 6 0x340457e8b5918f1231e2188427148228041fa8be310762c2421183f30116231c38884b311a1231e50089bd0f8a1b8437286e3118e006a468c72915d1231e21883f31dc63b341ce44398dc21c6a213c431084e0fc455383f7161a280452083f307ea022c1ee8b0510762c2476b8b031d522eb45468e9b106a2c2c3ee883f16020b2c58485531d3a264c4b988c711a225c419487cf01ba10e45ac4ed790762c24769c71d16093a7e02284e69d3b200c65488050ee21dcc57e865b160e12c457f8b7589ee150a4c0c5770b7d233638e8b0888630b141b988cd08622ba45ba8b05148228045f189811d2b06942214c9d993a1a925bac7231612255e1ba8c0088630b14218487592ba255a218c37310ea26f42188e9c90eb10c474f8c651da62c3476b83b1151a3a545538b0906920edc5858875140229044de8b749da73a7c3c388cc9d1f3ba43e744319dae21d474f8431086a0edc5858eef1d2a2a9c58484371d1e3b4a6b1c9730b92358a769ca01148226f4414883f161a2dd65ba8ed29ddf3b5c2188eb09ddb144c30a4edf808a04aa74fca41137a2c144c08ed7076a319474f8b089daf26041628eb693031e84466c2c513020ecc52089bd076a01a446685169da72c045848afd16b23b4660e8e3693030b1475b88cd858a21d474a8aa7140229044de883b1612233457487290e462c0c5828829106a20fc36c8b0d16162c043ee85dd175a1f3c4b889731326200471b865b15fa2bfc68087130e22260410f821b097610dc045801b027e3b5a5d6c34506923b424c0ca01148226f471b8afd15fe34043898711043e12ec0458bad027e0e62466ce95154e20ec5848a41137a20a45868981076e0ed4218843707662c2c74780690fba23347694e9792e6231a466cb09107e156474b89850a3625cc4b887cf0b9223345ac4ed3948226f45828e9f8e3a3a7a4c0ced3140229044de837313020e5c1cc843b1dd6057410f821b1dca3b8a769c83b16120dcc582871d160610ec52089bd0356330a4a9c98312a521d616288749d8b057421f487590ea1dc452089bd1d8a0ed41d9851700d13b1643a8eb786e610f24c0c7c51d6d21d674a8aa7148226f41628829107620d441f8b0d16122c2c3ee8875076a10c421b83b31d1e01a44c08ae90e523a7e6618b0293032c2452089bd1d2e15644c289731dca146c4b88b070f9e1dcc2e48b59160a233625a84de90eb20a4586883516161f7441d8b091d2a2a9c41f8b01147e26ec4ff8ec50e5217745818875068a0d9c3e78a8d12de25c44b682cb130625cc4c789811326233476d8edd1d3e21a63ee877510d121d641d8b091d8a1ca4581883f160217744148b0d106a2c2c3ee8e95154e0b1451f89bb13fe10ec754819d151a0b2c1a487cf12de25c44b6898312e6263c4c089351326233476d8c931dba21a603b887512fa21a476f4ec595d220a458682c50ee2280452089bd1d8a2c1c3b98b0506e63bac75e821f1dc60e5c3e28ed29dd701141244ec5858a1dc45008a41137a3b145828ee506e61b8421d815d073609947694ec590522c3441d8b090e3a3b145814ed38e261c4475e84b3095e3b4a774ceb312dd3b9e0c983989a2f345c3fc4ee58eaa1d5c034487390e601da771c27d04d519de33b88149dc318941d787ee9dbf1fb43f583af075a188c02b4edd85320a5c1934edb87d63b66332880482af055c1824ed381162eb4769466b8cd601da76bc0f503353b4e769839890df015c497886e9dab05b435c4ed38276006a28bc5170f653b467548a8c9d9f316c4914ecd82822bfa765c5f10fad3b260d784409d8f1f743f64847908e001a762c7731d3f1d4458348f392d623ca478c90b12fa23c274ec0451d3e18040d8812b1d3a10fa761c4990b653b06056815f01b53afe02281209d7b073c0e683969d7712643884eb9808a18140944eb7975a3ad625787109d67260c4c087ec9d3b02ac74e4eb18c0a1f625bac4b50bde0114125824909ce071410f8b750b8616fc0778533011510e62f78045024e04a405e8439060e07641254eaf8ee62002756c54d171b2e3403b4eab84ce0e5a754c1f512593a9e32d85be9d4b12b42df4ea38d022062750c5770f913a7e02281b10c0204a274ac35b1d2a30045844e9d87620ed406d4e9b8e462ba274cc83f0aba1eca74bc443087620d41d087ed16153a561ad82e3067608845828219043a32b45008a41137a1c743918b0315d203a40228e050036022c25584831c03154c271492192da263c490897112e6264c70088009d2712ac24184e49d230e7c1cb8161174d3a3e1a28349151a0ec421d4cc38eca330a47bc97b11ed3a36110833a9d170b4c1f183849d132e145514e87844e0d0a5d0c5710c721fe46ab84158c220a240b08ba08827105404284129d0b261449a86250fde05443504e8387d619a44024da98dca36a2740c405176531163dc8c449cff193432580688c8f191c32480689cf7197435285210b5939d621884230675399e0cc84169c4b172c6db4e0587f603b419e4be997d234de01686fa987f145c2af4bdf9a6e282473a8e05104230fc73a882118a638145ef878f053e204433b8e6692c325843e044cb8996132434f4bdf9c0a39d473d882118a6022c345819517be15e426085f10b892f7e410868b032a103c7028e7517be39ec6298e250ec21f541b78e7d9a4e) (ReplayFast.packedGroup 6 0xb344c989911e822b646c28905068a1b1c5928f530fae186c3028e730b213cc679888151e8a2b0a7abc3650fa93d167aa8f4515213d563f28b2a9e8b3d1457f4f538ff20f2c3ae4f459e8a2c827a8c47b11de23dc42186d108f93d3e1f28e589e9b222c43b4f4b9dde23b44c84f49859a0c1c6cd80c301820e841d1884b0ff221ac30d8f3c9e8f067c42988a09e8b3c8c5958b1f14ea2c3c6588ad90ac607842e58a47140e270c7a089911e873bbc60b8aaa9e830b3461688c511da0c1c6cd86c90d96030c06083a31086219c79fc61d1e7b11dc2c84f3b8e5629d279ccb2f0f222cc279bc89d033d3cc67988b269e6b226c0cf4f33869a2a42798ca751e5f1cac5904f2d8d42324c30e8b9a9e5729b41a68a889e533ca41a5834d15093ca6533834914d13c9e3f28ac29e4b1f9477b4f2396562c7c790c65f161d3c7e16983269e3b168422a85c29e3714cc29e84e69e333bfc23085c29d23099c7484f178f9e2d7478ac72b14ee174c5394f1381b20f1418a4f1188ae185a787ca770bba29ba786cb411e171cac5414f09854e0aac0eb4f07844a1c6a782cab5159a3bbc5a94f038e9e267c1344f018fc21f7c5654eff807e00ec2e14efd8a7a131277dc7df16493bde77b8aba9df30f8c5514ef79dde2a8a77ac19302853bce03e80790d293bc648e8a509a6f00ac69b4eef87c6201275cc0850d2936660158029062d3506374869185be1f22346c691010e1a3269fc08300fe1a525e0c7e10fba2b425d2c5730dce1f225cbc19701f52896371871094430c5418d82df03f5287604b80309433276452e8068942b00640e984fb0e9d28165008a05158528462d0816d0b3928361708bc093d3182431b89e8941303dc19e4a058fda0e9c5484a018fc22b0a4feca93151e174c54d49f985da00ec01e834093eb00ac014831a93e300fc01e871a9337071c4cd49ed83c22fc24f4c60b0c76267c03449e5862e0c5414281fa934713e4233499f84fa1d3a4cdc27903f1263e3718d409307172c6cc497d8dc634fa4bdc5cd174925ce3e38b968037270400d496b937a25ca4b4c9b712d5259e4d7896892cb27744b34963939225924b0c9d912c5257e4f0896092bb27544af4959937225724a7c9ab12b124ee4e8894e9273273449d492f934e24e2494c9b3125d24564e289288117268c04548eb9346245201cc027007100be4ce802e808f00744754031804e011a00fc08f0062007a045c99f0115004e009808a80230044045400f801e022a00dca05003525ce500801a92d727e400d496993e2006a4b3ca2100352596506801a92c7287400d4961944a006a4afca19003525764fe801a92b327b400d494f942a006a49dca11003524e64f4801a925f27d400d49299412006a48ac9e500350206040801a80ff01fc00d403f807e006a01ec03d003500e601c801a805f00bc00d48eb9336006a041c083003500ee01d801a80af23ac02b400791d6001a03bc92f00ed21464978850914724bc451488f925e223a436c95910d9214e4ac8852909b2564426491392b2253a425c96b1095222e4b5888a910725ac441486592d62192481c97d120522ee4be88ba915725f4455488192fa220244cc97b113123964bd88e4917325ec45c488792f6221a482c9731209070e4b981c291db260c4b048df9306237a453c98f114d21c64c7887091c723b44714879927221e2488c9391251142e4ae850a8f8325a43e0490792ce1f02482c9630f81229e4af87c0914b25943e046d792761b5a2b6c9130ad92266488856c90f724542b6450b920a142a43cc9070a15070e45381c290e322940e1415b9132056a03bc87b00ed21b643c807680af21c402b486b90d6015a429c86d00ad001e429800690a32144003484d909a001a425c84b000d2f963748be49a83004c6a04d35906a34d269fc0131a7d083e01a820e96cb2d945994d178132345a724c57f1c9138362bf8e0c9a5b20d46964d5985ca356267cc7e519f132263668c889d0300fc7404e8785ca3a1a702c3791d7135261ae8e04999b1b946a44be7869233325eec03f17cd039601980e48567024c1594b858dc22f720cfc091033d031e01080c689531f945c241e580460792071c03301c5085601a8214842700d410944a7806e129a23ec037095111ee012847a88f3009423c4043804a11f200fc01f0085153604a854c818b00840624ed78fba200a5e9c7df17a53b361b5892c9d530d9c7544c3f813a30fa6ecc5f11bb1350e0168d429a7b00b469e44c5807e131225fc03f097d130e01f84c2898300fc26040478072011a2afc09d0abd036e01480da858f026c1634bb3807e2eca115c03d045503ee01d80fa892300b424841ff805607fa0d9c099036508be01e822e845b00f41164495805a1252249c02d0925125e016849683fb00ac0fe41fb805607ea0fcc02b03f13b060148ec09baf143c6eb43d5805a0f5274ec2e31d192f8e0b78659119b019c1ed4431808a04a2213c431140229041f983f50116109c46682c517c61ecc2a9853115d21c4436c8c6516061ca45844c79897a1c6a4b8c1b10d7923361b982c5160a109c52089bd12e223345818cc3076a2eb60d5844492e3109c3ea48c78a8214cc3d94427884e231c581442788620fdc586883516161f7441f8b01084e20ec5848a0114820fcc1fa808b07e22a9c1ee86d9175a)))) (q (q (ReplayFast.packedGroup 6 0x388e2ec87ce8fef32c43fb4dd99462376452247f78fee34d47a947f79ea61fdc71182cd06fa3f2c7e4865b0cbe1ffc7e788e11faa1fe41d08385025a184c2bb8ad69fab18fc7ee8cb69f930df47e58f531c461dc47e480650c7e1fe40b08fd50ff20e846cd88c319be3d4c166872115be3f5c56b85cb0ac616b445384990d861c427ebc9b70aee105430b867f0ea61f4c27e85b514493f3e74b8fd89f97016402d85e907a21fe26c7c7611b1e2c4c2bb84150c7e32da711c1e11fae363c7118d2c9b1f1d844e647f79ea63f6c32d865f1fbe3f2c40184a907ba3f946c78fcf059a3f8446187f7182e26ba3fbcfe30eba1fdc20a85610aee229c7f3c6c7162d1fde3fb8bab05060ddc21e4fe19b360e843fc8377087a0a0c5d589c11fa226ba7e5c9931d2e366c1d087f90bd23f2c7f08d2c9fbf3f6c32f8f5303c23f7c40184a91fca363c7e74fe59fa63a227efcf531fb6197c32d82cd1322237c7ef8fe11a5a17a452287f90aee0e84309812d1b1e0e127f1c63f1a513f864e08c531a613f7e4db8a3915ae3f2c2bb84149fbb33bc4e04ecb86ee3b2a7edcf531a6a3f6a7e7cc171f9d3f6e40089931d2e28e47eb8fd99b360e847e587f89faf07847eac76115b93f4e56b8fd18be23d7269acb911a693f3e55789af0ed93f362f684e89f9718fc7e4c9b7196d3f1e2b286d312093f164d38a291a593eee2b185ae9ea7269c7a94ba18ac624125abc2cd074a030c18247d78b1e0df43eb87e50fce29945418b55161a2d3c5d08b530eb21cac5a047d78b1e1f5c5ab8fbb16a93f0e0c684409f7b004c007803c9f772d445408b0b1f7a196c32f8fbb16353f06182814b07093ebe39e86d31f5d3ef65858a8116a215c41a68f9712da308c40087711f7a2cfc392872f168e2be436c848d0e263e3637d81c51f193efe44988bb04b20e1c050812e9f7b1cac5a84f978f9e1cac392872f0b92174c59f8b4715f23e5c58d4fbb8e4a1cbc5a38b8315f12d5e5ab8fbb06fa3ef47df872b0ec215c431c891b14a234b27dfc5710c72246c52e8d2c9f7b18e43fc82890ae2246c51c83d1082a05840b586170b4614e43a98dd69be70f2c61a85130a36185c6f985a29f7718e42b8891b1ea728a46968a6c8faf163c3eb8b0b1eb62b92316c9db14be1a8431686a48faf0df43eb8a6517422c323ebc7d716ad35ce1498c0c882b1fe420a861298f702844414b57937a29046968ad493333d4c31f875c8faf0b341be85710c721fe41448ba100ba266473187d716ae35ca5d0c6390ff20a242b8891b174231ec3ac876b00d205840b586170b463ee629c8dd6933318e43fc828907420df402c8a451de60f446ab8d8f025a32a44cc838498f718e43fc82890ae2246c5d08c7b02d601a428986171be702b477a4c7b851215c431c891b0b3e168c2fc851b092601a422b8df28faf0a241d0891b0bc6398c2ce87d7017a05ac28d834507a201a41828d8f18f535966b287ce9f5f1b544238b7d07ca1ddc401499991c626627d3c4550b8d163e2c78faf1f4d3ede3958fb58ec22c827d9c6210c3a2e627d8c34d1f130b347c44faf94ea1cac7b58b209f5b1cac3b08b029f570b9c3e44d8983b6077c6c44fa98b86170425d84b70d2602141164fa799de2c9a7d2c72d15d93e8e0788bfc9f43294c5098b9a9f3f1cbc5784f9d8ade17947224f9b8e4a2c8a104c72f15d90816104820516fd3e663928b2e9f2f12345fe84b50b4203fc2724f958a961a7a7c9cb8317fa32842a081970d253e461a687ce9f1f1bec7c6c28703f13e2e078833c9f130e8c0ef83029e83172c2b18993132e36146728f4112093e1e55b8c1715c9338e671896c9f0b2a147c1cc1715113e061158f7f803207145f44f7d9efa2c042e68aee9efb172c2e88ae89ef7358478f4f799eba2aa27bbcf5b15b1220e09780c7110622527bac3e306513dce366877311da3dc64c888009edf14fc25f4f6d8db21c422c7c58f1ed71d845944f69891a2bea7b3c5d30f9d3d262b9848708cd3c5e75d85ac8b1f2c84346837d0b1e3c5c7a44f658e5629ca7b1c3e707ca2e6a7a1c7c5067933ae675896c9e2f3c8c58785831eaa2cac4e18a07138a29d45248a91165207841668ad91e2e2c943638f4313263a5c6b089050ad215ac7b08aab07c60d1c1938d9b060e080c1d280c7109a22127b0cc1715b13d7e2fe8f5d86ca1f5a7adc5fd1eb13d46441886a9e63025404886a49e2f3d4c326875c8b1f3cc41ee8f170b1e2b0a7a4cf3914e9163e2c787e7164229d45928cf11e731cac5934e6b949239aa2c7c58f1e722c827a0c9370b5a114434f4f3996b22bfc58785631e722a442b189c3140e291c53a8b2703c20d343e78f4112dd3ce653b8b3315260d3416687cf12de23b479c88108b1f32142c78b209e8b11ec00388f488a3114429085930b22030426485051ea1163e57f858f161d2e4630287d28b1f0f742b189c3140e291c53a8a91165207841668b911e8a229c3e0893d122e230c2c78ad90b220ff42378aab068e3d2410188d7064d3d1636286c716461e44592458f8c361fe41d086f30b1e0c2279cc6c50d8e3ce278bcf2315863d547a28b2b100a264c6438f169e670b344764f1794ea2c9c7998f169e8b2bfc7918f45161d3d661bb87d69e8b3d542b18b2b163e2c844e18a07148e271453a8a4915222ca440285cb03c2) (q (ReplayFast.packedGroup 6 0x3040974ff58c3e35d44c28e971b0a0b341d38c631fca0d3450d8a5b16fa224c7f68ff3825e030c7f8c3090b263fbe0ed8d349fdb159c06085929fcb187c6ba89851b0a318c4c4893712fe308c6438e97059a0e9c7118d9b16ae3e241828a1b14b6076c060846c909b0df400f8bc107c621347f28adb1fd7305c5564c778cce31da673c66719ce32f27f2c3e507c60f9c1d3861f1aea26144bf89891b0a3a5c6728c23126e3fac5348fe51eba279c51387cb0b1e21cc46c834e9fcb29b41f18a6913ce269451383e507ce0b346cd8b57060a03047f28f5d8b923d727f2cc231fca07740f1846c9fd73fac7ab8ef89fd70f8c7f585cb1ef317247bc4feb8c3e35d44c28d85074e318c4bf8c23131224dc2c7898519ca3a5c6c283e3059a3f940f0872d061203047f5865f0ac616bc798803305613fae7658f790c0a2baa7f2cfe50cbe158c2d7869f0b5a229c01984509fa73de47e98ef89ef33b2c7bc4fe99406290c2364fe5982e3f867658aa8909b0f941f183e707ba1fa41be884d14ee289c4f38a7f14d229b430f85d91aea26144bf8989190e308c49b87cf068a14947eec65b0cbe29cc2bb80f1067a171c2e082e505ce17bc4978a6f09761c8c53d484d87c6160c4268aad16660d347e487cf16ca176c392857715de3d4c5974fc9874e3ba2426c3e507c60f9c1ee87e906fa187c6ba897f1312308c49b8faf068a0d3450d8a5b15c62ad44268fc50a4b1a84400869f033a149421f844310e60a0444d83d9028e067a7e2c9d907ba196c32f8b190aee03c42e0833d0b8e17bc17282e713f22bdc25d872716893ebe30f8d75131224dc4bf8c23130a321c74b8d8507ca0f8c1f383dd059a0e9c1be8d9b16ae3e24609830503b603047118a1b14b62ad42368f8795c60d74426446d88da163e3318fc888db21cc2368b7c803f163c00f8f869be718e43fc85711be610527c3ca9d14ce3e1c54d8faf1f8a2a527ebc6c715313f163968b9115153ebe4d58a2d0eda2a227c2c3e31f093e1e5338a9d145a26ac544876d0e562a52236c86708da211a7a7c6cb0d92211a159c65f1f75007e2c7801f166a0acc56d47d78ee62cc2159ca4d139234b200fc7d70566007c5aa4d358aca159c42348718d86218e23486fa86ff073413442b187ce3d3a00fca81003e0d345a883471f0d007e5728a81003e37545a841bf919e2644194880501ba313a00fcae50bb21f3c4b788c513b6297c50f86d71b36276c52f85d90f9e25bc4628f890fca287c36b828d07ca0f9c4b68c2312ee24dc5ab82970cc62df47d9887310ce218c6c483e3156e0d741ee897510b630b416683a106fe23b421e81bf056208dc2c88471003d1b5e2ec87cf12de23147c48b5712ee24dc4b68c230fca076c36b8fd707ce0f943ff829686ff158c58d87bb0bb21f3c4b788c51f122d5c4bb893712da308c3f289db14be287c166828d07ba0f9c1f183e506fe0a5c55b866306ba03c46c48341040221c2159c7d70b1e0acc3f287e7169e2a0c69a8b5317222bec3968759168134d63f28ae70fca29944f0876d1e190ace1598d349b1f158c58e4d359506363c5a98d3515cd247e48f8dae9a6b34d45414d8f94ca27843958b410eda2b9a3fbc72f15f50ace3fb82b31b1e28a44d38a7f1a5a3caa7a9c0f111813cb653c865b0cbe29cc2bb80f10b8217bc3948a6e9b1f0acc3fb834d1fc22b8a4eac57710ca089c2e3867f1f7923062f784b50b85219611384bd1f7921364ec85830b922d642eb857701e23f9457b42b38fee0b346c78fc51ea63f842ec87cf12de25d44b68977118a254c42d8c23126e304c5ab8f891b360c1c1d080c10e563f74426828d07ce0f941bf82970cc6197c3ff8d8910e62df40028863113623044338fb3033e3ebc353854b003e0acc11b8201040a27544328b1293ab1d644ea876d065a1fe2432cb3b16722bc43708bfe852f1764796428d859a17643e7896f118a0c1c0608f8916ae304c4bb893712da308c4ba885b11be200c40286650cc60a346c4887316fa218c44d88c110ce224c7d9819f025e1a9c1c4854b0376007c1598236851b0a341498297046e0e24097872f112a219400f4fe5867a170c7f1c2e505ce12b44fc4fe194ba27646964fdf8e422d127edc5ef0b7d3d4e01181e103b6077c7ed85d90f9e25bc4b68977118a308c49b8b571fba21347eb86d70ffe0f9c1f28f2c9b1317643e7896f185a3d4a426c99d13c61db450746d78bb21f3c4b68c23100a198c332880312de23145ab88df185a076c01182cd109a237c61681df03b6078401182cd0c3a3ecc6c4886f16fa23b43bb877b05261b5c2268383060216527eec9a1011a1db4527484d9f9e21342b285911fb31134476484d909a212c44b8877025e3f627edc9d914ba1db459e4fd985260e227ebc5d90f9e25bc4628b5712da308c61688011006199433183e51ea721cc43b8b7d10ce3ecc2368fcf1095363e3fb8a6d1ea6196c32f8ae314721cac6c74fd58bb21f3c4b788c51f122d5c4bb8937136a27dc51b88031d120f944398b7d1136219c7d9819f01e21a9c2e0854b0bde2b4a7e7c56701823592236c56508da16427a6c3291dba3d340724fcb9c8a2ad27a9cf53100a0f9c1f28ae3146e27dc4da85d90f9e25bc4bb88c5126e2d5c7c48f2d9e5a067c44d889d10e63ecc7e4cc910d3d3d4e4c98c8715c6) (ReplayFast.packedGroup 6 0x286c52e89d907ca0f9c166863b00d24024285830903c208d2804c8010eea1d5c5a5450b90da142c4428001018d08d61a682350a8d401e3b889d91f3a03c462a8341067a1f1417282e713d200f45a584bb200b1dcc5a24fd3803e0df45e081750e620d3458483e3156a3ffc5718a5b1436275c1a283e507ce0f7416683a70fd230ec74b8ce51e6e25fc4c48c23126e149430d86230c4a3f4a801c1e1061202f42cf4fd39f6217ec57b8fd311022e647bc81df06113f4e44e8b7d033e3efe2a486a49f630d347d88235817a08d41844fa381e20cf462a834105ca0b9c2ce845500793cde1be8bc11fd53ab64c287ec8e631ce464283e30e6228dc60b8a2e8e6330ec74b83a7059a0c143e583e31fd6262449b8f370e6218940a786a10cb6197c75685fd1fa51cc67f58989126e25fc61188dd1d2e3e241668c1307ca0f9c39889518cc6163c64886231e8e1a92398c3a71d2e366c0ed89ed059a0c147c48c1310da01dc5be8885114225445cc8fbf018e067c31180a30d4e24142a586cd0e613cde4fb8f5b13fd3ab65538ffb15f930ee4c28fea8e730f8c7f58985190e1ce452d8a3f145e1f3c2e985dd0ae21c945218a3b1ea6294a39cc3a7059a3fac4c28e97060a02f46cd81db13da3e246098989126e25fc61188dd130e21d46438ce507ca0f8c1f38c3b0a8e174c2ee80430e4a014c31280bf029e052c1c3869d13fe27bc50189fb142615c47a9469d8bba1a743518c911d591a7633187ff00ee21dc45f884b04b21b4c48284530e75151e2e48b09156a2b8c59e85710b42123450e8af70ba20d7458c80f1024d010e1f185d30bba1c9402189ff13de280c4fd8fa31425010e1d389851d2e366c0ed89ed059a0c147c48c13131224dc4bf8c2311ba261c1f283e70086188c34d856d1732219c400838716fa22e43ba825880870f941f38043173222745be819f0cc63244351404387ca0f9c16683a70086200428585470eea1a8c7df8f368a1721b45be88851f7e031c05180a1120a1cdc1c340438bba0f941f382cd074e198c34e886d10aa2df444288f51f7e031c00180a30142010c48283870e72142a61dc3a7059a0c141f1837d0f9e2ad45718c3b0c4a053c350900186ba3f1261dc7cf16120e9c6cd81db13da0b341828f891826400430d8623187540061f18ab514360f941f382cd074e163c03b8b7d12a22e647df8fff0d3e20042a587730e613ffe32d865f1f3a2c627f5c3a70fd93ec658485710b3d30ee61d82cd18263e244298885074e0c1405e8b9907ca0f9c3e78b09143615c45be86630b3e3de658480c70146027c2f285af163130ee16683a714b628fc3958571149e30ec2e485dd114628ea61dc7cf12de231418280bd0b4612344efc72f147521c61f283e710e1228e246859c90e31f3c4b788c51f122e645be866303812136243859c8adb0b347c4830510a6028444b812e800b0004002856c8383264c49a889d03822df21f7cc3b1f610706648819f0d4905d6166801f074e0df45e0884d166e277c5118a631506187c6ba898512fe26246c28ce511ba24dc4388347069a2d4c5738ecb163a172c2b18e251b5e3fb4482844d01860fbc1c283830382212c44a812f0cc205d435043ef8b960fbc0c2889182f21a821f7c5cb1b5e030c712844d1fda158c16683ef05220e1c09788951122222c425889b01c61b2c0cf85b108a21a9a1f7c3ef11d2228c03b819f1cf521c630f8d75130a321c74b8d85059a0e9c1be8bc11c46366c4f68b5303b22d046778b1d0ac638944388904917b1b0c37d484d803e0e9c1be8bc1109a22f45b28f7915b63b2c58886691fc33acc4024f7996ca29dc7f08feb1496271c16683a71ffa3de44014ffd859a0e9c149838311c6262c3f64fe196ca3f8453b4eb39d6626427f0ca0b138e292c7f08feb95b60d1c7f54ff7859a26144bf8e97120a23741c2838303821cdc12c805103be04bc06083089fc30b341d38ee919023de64c989911d2e316c46f8b571f1235d41c286271fee22444334ee9874e21b444b87ed059a26144bf8e9711ba3fdc1c24b6594ee0e9c599834d0e562cb47748b3314ee29344e4858316ca1c943978577165e2bbc679c6d9118234047a98ca101de03ac4be878b002200ea45ec2cd074e187c6ba898512fe3a5c46e8c23070a0e0c401880519520a4c32d86650cc63cb47f085c9117a289c4f3886d112e33cc7fb48bd930a0e9c45e83471ef22a8c7f9cffb15ad22f61498e97059a366c7c483051fee076c2c28897120a22f47f4c73704b13f8630f8d7512fe308c40286630cca200c1d382cd11ba0e0c1498385131224dc4c28e971b0a316c6318fed1fc2289c4f3886d16fa225c09780c30612164c0dc8d349fc3361440286630cca196c401829319523a5c1668fe9068e3fcc7f08aa29ff3030c1844ff39fda3fe47fd8a4310da2df444b8ff29ff715dc2f88e449ff327dc7658a029fd336147f688050cca196c401829319523a5c1668d9b16ae3e247fb81db112a225c7f488bd0aee17c412c81bf0b823f1c07889ef10953cb633186650cb6187c6ba8985190e3a5c6c282cd074e3f2c51389e714fe21cc5be85d91c4622a44498fed1e5204bc796805101861bb41848ff5837207927e5c61f1aea261474b8583074e3fd42e48b590bb215dc50d8a5b16fa224c7fb83471f953fde1668b57060a))) (q (q (ReplayFast.packedGroup 6 0x1a6c54785e51f3a2a1479482d307c61f3c4b68b931eef0ca406e85c09eb32a44549861f195e2a4c7ac8f77150a2a241f18a9b19523b2c5474f779f062a6a7accf59068a2a4c30f8a671e563ca47bb8caf152632a44028a8f0cb615dc07885c10bde3e263978a8a9f0b14342af4f778bb2187c51589eb0fd20df41ee83e707ca3d7c4bf8989184624dc29287250e5e197c54b8a8b151e3da62bb8f529eb32a4c7ac8a9b1f0a3da44bf8c5b184632a44028a8f0cb615dc7fd85f1150a0b4c0df4f699ebe2a4a7b0ca2d001e004c008894e9ebf187c3f54f599526187c7a8cb7b1c4511b63928a96814302842368b2a96d3174c58e446d814229d423680a1003e0d1c1a68f59163e0df45e08aab164e3d7c7a88c0d16d13d660508b1f08da0d341a383450142007c7ac8f611ebf3d7c5554f6188da0d340508b269ebb15bc0788341067a0b941738fa913f13d661f283e707ba0df45e087e9164e30346ba897f1312308c49b8a07148e2aac56c8f511eba14927a8cfd11e45303630f8afe88db028453a80a1163e02841be801f178211b460689c3148e324c79a8b271eee11b279ac72b0f9e2c842e985dd0e4a2c3c5768b231dd31b647c94c0d87c630347b08aaa990b3cc42c786a118b321cc0a78f34981b010c2364a058ade168234ec1690255052e1ae8f8a817f2abc5898af11ea62ce2021c3e507ce160c16683a71386281c5238b27140a26144c3897f13123a5c643887511ba308c49b8d9b1f120c143e781db0086014c312814f017e052c34e8386940b0df4502446d859a0e9c2368a07148e2bfc30f8d7512fe237461183831006201464082930cca3ba25b4cd751192201242fc61f1aea26146438e23164d11b60ba8aff059a0e9c30f8d75130a3a5c6098d9b16ae3e2418281db0182187c6ba8989126e25fc61189851b0a0f941f38a07148e3214236417595fe0f941f38fe50bb22c9a050c17501422a0c586885f068e0d3455c8f5f16a524ae0be80a5025d217e0ba80a1166e007c5868a830ae206e45a9885f161915262a4849d09a9217e2fe8f5915cd18ae2fe859e83732c3416683a70e562d040dc89851d2e321c18287cf017a17242ee8f690b4106e63958b41161a35d430d81b910be25e43e785c90bba228c57d41b9874e2c343958b41059a0c1405e85a3091a1fda050c17506fa007c5e081b914ee2c042b8862b01420d345998f5b15b502865258a0b059a0e9c7f5898512fe3a5c46e8c23060a0e1440188051902052c0508ffd02fe3032315cb0115b618ac1a68f5b166518ae56d83e3155a08d460b8b328adb18ac429892a846b2c0416683a70e562cb47f589851d2e321c18287cf017a17243978b690b4106e60ba801f074e0df45e082350ada29c40dc8c591fc135ce008892e98b30d1432f8a7304b2316453f4259a0163ca20dcc9a5144e0b341d38be71ae620144c989911d2e316c46f8d9b060a35d41c2838304e206e4050862310de214c45f8897025e361c03882589ae72f9c4f38a27059a0e9c33286631fd626144bf8e9711ba308c18283850706200c0508d728adb0df45e0856d1ea20d141a3834d1ffe201479bc99118b63cda808ca5d13b215c47ce8fa30d0619fc1fc8e60a01300444b04fffa0123f067ff8ab49ea32f9c4414c119f3a290a5f3c2cd074e3d424d6cbe71359220e16683a71fd626144bf8e9711ba308c1828385100a028433288828adb33cc2b6834720222a9a2b6c2cd074e3044553856d1ea33b844c2897f1d2e23747e0456d947e26ec16683a71ea220144c989911d2e358462d88df065235d41c2817d0c4615b27a8c2cd0cbe3fac57e8c5b0aee17c40df4c119ea217246088ad4a023305c56a4f51947e26ec16683a72022197c654899313223a5c6728c5b1f120c146ba8ee11fa6188c7a880c6a0232bf47658ad499e728fc4dd89bd14822c241a6872b1606324c3e785dd16b21c94574857719e62c12649c2cd074e25bc4b68c5b118a237c6118d751dc20e1440286230cca15b211ac17506fa007c5e083e3046a29a45368c93182e29fa7cac989126e1a82658c6231f29324e1f18a69134e29c41ee837d1fc60d146588a7107c629a4805857114da279c4d38a2707ca0f9c1ee87e906fa3fac4c2897f1312339461189371002149430d86230c4a3e8c53982b18562324c295819f0b6616b444d856b110e038a158c3e507c60f9c43688551142243c0cf86a50a9a133c2d985ad014e0ac27d1c5e51f45070644481c116fa3394807c52b201b16cc2d680a701c5402e32d865f1f3a29ca7f1c3e314d20f7453689a706fa0d743988cb19e1e174c53980f118ab31547f1833c8e630e9c747423582ea0df400f8bc10e6232c411a50098bfa1f6a7e9c09f0ad616ba4a8cb9912a22df211ac01f06fa2f040ba8731069a0d141f283e307ce0f7416683a71612276452e8a1b14b62ad47ff8fd31fd626144bf89891d2e237461189371002400c30d86370c76401c11a80691632014c2e88af720122154487854703c20c243adc14f0a9a1a8a2a3cb09167a151c24680bd061207643ad8b4b0ee634bc5a24235869a0f8c55a8b0907ca0f9c11a900aa00717242b88ab513b23e8c58c85d115ee228c8018b3ca0173ffc52d8a1b14ba27644eb86370c7601a41378b9920122df211ac4ff00aa0d3458483e3156a3ffc4008e9714b6) (ReplayFast.packedGroup 6 0x13c5a88f83003d013e3f282971dde013c2c1801f00aa2a044208ab706ba06fc7ce8157163506fe3f28eef156e2a044ee880507ba0df40df87e51dde2adc53089dd100220141ee858306fa15c40ab8b1b1f46275431d8b471dca1dcc5a64157869a297c50f87e5100a0f941f388011dde174c3e783ef12de25b44bb88c519be24dc0ab862d033e226c443900f10e53c163978af8914312ec512405580aa22820dfc1bf0d193bd60c9861691432d6c00f43a584521c4a0dfc5e51eb9015600f804f052e0e940df805490e3067c43688a0837f1f947778f0506fa15c431c891b037e17242e985dd0b3a167c7ac8d0709020354066867f1dfe3bd417286170f921ba46eb41bf8fca20140df834d07ca0f9c7c8896f12ee321c4628937182a055c79888711eea21b44508f77833e1a9428386a09eeb20043ba88350ea62b8264cc2290e350e96027801f074a0152216c42d0f9d0e961be8c990bf63dd20abc7e5100a0f941f382cd074a055c6428304852f007c14b8f929eeb1cbc6834f05906a2a8a683c83515a50a5e32f865b009e0a5c2ee8d0715022c6c57c8b831c8f1c945a34d078bba172432d837d1a0e326453a4d078cb61c946838f2315da2e0c5914d0786fa32662b88639123616742cf8d570c22057c056814308ae143c04380790eba13f214bc297009d2e3e56b8f9d1df1055e1668156852f007c14b865f0cb60b342b88b8f15022c6c1a68f911f3a17944b68ab717260f8c7bb4b8f8ae2196c31c86111236197c64c8a2914e617942cf859d01aa143c5c74c99906a1d843958adc98ab2a8c7ce8ad6809f007c02788e191c22cd25abc8e1003d27e60788d071c89238641a8ada809f007c0278296885b25dc49b8f30852f2ca402ac83515b1013e00f804f00aa315414b8b5682af0e940ab42978c423e4c3f2880507ca0f9c1a685d907de3e444b78977118a24dc60a8f31052d015630d82cd0cb6197c02a8a7f14e229cc2bb86110c2604b4760865f14e6279c4d389a51452289c34d86630cca196c3f2837d0dae200c4b988e1190e1f3c795842d1e5125ce1c4838504e60a4c7d98b7c8daf0f8c4fc8a6880ab01545ab442d8aee03c42e085c70bde117429b8a1d085a130202ac0550dae297c41a8a368daf3e4c34d8663059a0d341f78f9112de25b44628b93182a3ecc7ba83e313de3d6a02ac65f0cb6186c36b8055148615dc07885c10bde277a36bc37d13b2297458c857701e2184430985c10b8e3b042f7845d0a6e28742608ae3085b03c41ae8121085a275202ac69b0cbe198c32d861b069a0fbc7c8896f118a30547d9897300aa280c2bb80f10b8217bc36b497387ba3d6c4fb899d14060d742bb80f10c220cf42e382e505ce117401f404f8fca007c1be804f19323bbc7828a69154e28bc2ec897299330b3433286630cbe326451389e714fe29c453485d91e521f3c1f184a91f9e25b45c98f4c993332645858fad1611326672380950122296c2ec8c989c8f3e4c16685d91f2225b45c98e471eeb01540198035065e27ba02ac34d0bb23e444b788c5182a0152723c3e31df220d455b4e1383b60c1a027c01f009e31565408b5b906a29b24fcc3dd14da0d747ee404f803e013c4fc8b57961620d456a49f98fca20141ee837d02b627e452d8b571e6127e64b98f9293ab15dc078833d06823a1c173822913f2275425d8c4a92e71f9440283e507ce0d341f780a11f2225bc4bb88c5126e305414bc973052d013e32d865f009e2c2457e857701e217042f7872f15d1013e32d801f18aa013c5ad80950122296c64cc6a716af32647c8404f8cb631541be804f16ae02540488e1298ab17245ac8bcd8aee39125adc65f16b62c644df8a0300a92d6e32d857701e217042f78f930daf0d347c8896f118a305402a828d8e5e27ea02ac34d0fca1b5c146404f86fa0f740ad8b5700aa013a5abcc871f224004571415b8bb23e1a02ac65f0142015458c40a1869a1f3c5e68b5680ab15dc06183a507ba196c07885c10bde287462a857701e2171c0a3833d05ca0b9c06d8121033a056c096861908ba25a441a8964809f24d432f87e50142013c02a8e4716322d6c501834d10e1391e32d85771c8e0fbc50d8ae306ba3dd21f7c34d07dd3dd67ba834d1f272d447c1c83515c53dd602a804f0fca0df44388fc48143197c0508b1b1eb320d456b40a18cb615dc72380a1004a00844eb8597069a30c460a40a18aee028462ac34506ba1ffc33186650cb61f947ea8ae2814302844b9ca1f037f20d44fb40a187ca0f7433186650cb63d6c4398b991136067c353854b0aee03c419e85c10b8e17bc4b98af9137234b4569401f81422a44050801f06fa2f0454f8f59151a31540df4f5b87ce0f945be4c559eb62a22292c2d31ee906fe050801f06fa2f0454f8f59151a06fc4c88c5b0fd6186c54d857114ce1cac3978f92837f028400f837d17822a7c54d8f59151a15c451589eb1526299c3f4837d1f06262462d8937037e3bbc4028a8507ba0f9c1f28a8906ba3154292872b0e5e186c7c9ca95151617ec4514c55953626ac54989fd0bba03c462a8a8a837f196c32f8a8f0bca3e745428f2905a60f8c0df4f8395363d645468571145627ac4d489ab15261fac30d86230c4a3e0c777880510022a141ee83e707ca2a241ae8fa313fa2a3c0e08b9907521fb27c1c65b0cbe)) (q (ReplayFast.packedGroup 6 0x341e22e8537097d33ce32487f899db20f46ea4c938bfe1f4a63dc6790cea3ef261dc1b106ba10fa5bccc3b16f13156014802d137a190c2d24c3b8132027430486c097cf06c42f58bb6971f06c435d4b798132027435f4b65806e00cc2d84b5b8d9a23b25abc5d5201928661a68ae2912f17cc31785711145007e00f81b9112e20ec54443ab8c4a0eac3f749dd88d238924eacddd0fd5225e44b87e903722a7c5498a67003e2a6c42089d513ba196c32f8a91151e15dc7c48a9b1526299c395872514322a5454b8f290db232845c18771151a3b5c6128e2293bb275454d87e514ce20144c98c870e5e2a2c3d08a6715361c9454b872b152a1b644d58ca113fa1f3c79487130e22089c11484af096600f44ee8f60943328b4533872f0e4a2a2c54b84b5131e36a42e380f7129d275654d8a670e5e275454549dd85ce35224eac7a107c62a145338a9b0e4a2a5c3958a950db20f743f289ab15263284389871113fa089c11484af096627c47b082e701e60cf41a287cf12de316c3f5861f151a12347c740e381c616ba4b9c5d905a60ca47a68567013e02944b98d64912f06e444b8a9c91c3082c78f48ab88ae143c2494897803e20d454441b9803e010c44b8a8303722b9a44dcf951ae906e60dc883b16a506e659b834d02ea2c3459585710371225e0218b55003e221e41a8ae69103126c36b4547910e210c24d900c852715bc2f0859c82af17942cf4043803e010c011883b15b5008e0118043003e20ec536402382ae0e9c02187e5059a007c2a3888110762b5430f8d75130a25fc6b088dd18460e144028ca91902200c0bf865b052628dc0114293806600d45038a03065e3fec4f74023859a25fc46e838305260e144c28e97004601dc4368b7d117e225c7fb85671a6a04bc0ed8ff891072de46ba4881874e1f9416683e707ca20ec56a8ef9136a28dc4fb861f1aea26144bf89891b0a3a5c61189371c12163c7ad8ff1190a196c32f8ff315b11d6e5bc83048a8f055c1d380430fca0b342c185470eb6196c332865f171e22045f38feb130a25fc74b88dd060a31ec1c24881868e315242fc56f0ae23c8a3adc7e50eb61f36402899118b63faa3adc1491df11ce624685a08daf15a42d640238042008c184462d9aea377434f45478382010a285c5fd0fb10ac6093812902ca06ca137c3771d61096606e8fba846b158c2d641df86ca3ac20e0c5fd1ca5056e32d8d5682af007c021882d10762b920a4c5fd1c0d02fe2fc88a2809f3bd43084043809e010c53f80bf068a0d1c55a814916122c9c599861f1aea262449b897f184623744c28e971b0a0e9c3f282cd02ae201440183850706320432d866505263f2a0abca5b1436275c59987e5059a0df41ee83e707ca3f140ad8c850b1e0c242c98fef1eb505260218b27009e3cdc0218a7f009e02fc1a38b331f82160c55a834514b6286c1d387e5059a201440083dd07ce0f940a48d75130a25fc4c48e9711ba24dc0ab90030c6e18ec8038a19163209bc2e88af70a8e078418481c110e6142c48480530eb507064008a5d13b21dd47728b4a82af1f9440283e507ce296c50d8a5d13b20b34642858f0d420c2443981e111362cf40cf8147198505260218a7f009e02fc1a38b331f821f9440283dd068a0e9c166861b0292055c4c28e972005055e3f287ec8293010c00f804f0fd2210453f80bf068e2ad41a2861b20222c6459986250c461f947e0880507ca0f9c400858314b6286c4eb83a7059a30ec0e08e9719ca22045cc81df06123de47d840bf966629fc1d387e5059a02fc0ab8b0910be187c6ba897f11ba308c1c283831006096440240bf966629fc05f8b2680a3211c7ad4043809e1f940218a77163e01445b28b0080a3160c1a687e50ae208d2021c04f074e1f941668043069a289c4f3814914e2187c2ec8d75130a25fc4c48e9711ba308c49b805114ea1b5c4018385070609661498f2c8293010c1a6804f14ea0e9c3f28eb3069a09644f38a2706923ca41a283a7056235d44c2897f13123a5c46e89370f9a01463f2880507ca0f9c166858f0d3e1a846428f5b10e60c24455889b1212067c0288053029215341c387291fe90ac63f2880507ce0f74400857113ce269c513861b0c4618947d18a730ba63fac4c2898919ca24dc1584043809e0e9c3f28eb3009e010c53a817514e21f942b88fe31952200c4028a730cb618b43e785c91e1e1a6c7228b831aea29a453d89850e0a3dea316c7e51f91010e02781750fca010c0ab8cf315fd05d630f8e2318ba35d20abc7e502ea3ebc39c4043809e1f9405f80431e6a270c5238c92817f160c3f2873917ce160c3f287391105013e00f88e1009e007c05f8f931326321c0ab8a81161617647c841579326321c0ab8a710bb21f3c41a8f2a852f15fc7d541579f2217647d640bf82ae02fc59341bf96961b1c59e40bf82ae013c4c98c87017e2a047c885d30bba1cac3928b1b15f22cfc7748b46817f055c53a804f1326321c00f8f910b92174c2ee872b0e4a3d640df80bf106a2b7a05fc56f0e4a1cac1a68d61059a20d405f8ef9065203745fe8d06837f15bc00f831d017f02fc676848d1a0d055e0278993190e15c40ab8a8116a20d347cb4157809e007c7c18b5b1326321c2b8863912363e442e485dd0b3e341c06a898d196d013e0278b571669015637487c8809f) (ReplayFast.packedGroup 6 0x19aa12cc259136d2e567e8881484b334dc3e2802d00562e54006800b001209644b083731feb1cac4974fe58efe328269bcd37136d3f8e013802b1fc534de006800b001209644b087c5004e00ac69b89cd0e563f927f9c55d09d13fc60cc819307353fbe33d8bd09fcb269c7f1c2c504953ec63c78fb09fbb1c447e2c7170f1608aa12cc7c51a6e273412c802d004e003400580091f8a17b427287d9096a24ec006800b00120de4390892e9f8b0964006800b001217c47e287d884b3096430187d3107209624dec6030fb106260958127031206ca12cc9bd0012002c00682591b1625924dec0090016003412c8965105a26f27eac63912293f4634389149f931a1448a4fb18f1a022a60cc3f7104a205212cc25900be01843f487c70cb217f47374259801a002c0048259131625a212cc259136d2e5637d89cc93eb11dc2378b94937b1f4c086811f1f91096641d825918ae26aa1c5c8a712fd09664e487c7123626f4004800b001a30644b289f50742270417782ed07220e2c12c89e106ee3f4212cc61f0b961f7432f87ef130a339412c8fb09fa31f1c0148027001a0184004881510262e5c2a08121034a022c34787991b4127d60148027001a002c00489f5129e0bb47e889e107ee20544098b970a820ddc090843d034a0a8404549f586d627d27e8c9c10016002417782ed06ee3ec407d818907ea10fa7d8c65f0fba187c2e58029004e0ddc090819d13aa1a8260ccc191fa220c47d887f89fa3306402f800d0016002448a8fd11f921f1c5cb80fb031e184a7e8c7c70366061c7d68612983330644db4fcb8a72185a7e4c029004e00340058009024604843028fc586f23ece698892e9f63002c00483c7076e0bb27d7c1211f5b06340d94f258cbe3c927d5c0d706293ea603280630edd3e8e1d083189f2f117c29884c49f2b128c2528b7e879b0f341e780688f83235c3e04f938272185a7c3c45509893e0e2ae86c09ef72d247bcc72115052ec61948bb1119d3dd61cc827b073d3da614781bb04ad3b8e63f839d054a3b8a7acc50108f13cde3af8ac49e0b2934008800f12c538b63708e2c9e070eb43f64df386b20cea618c3051862164a636c3691259305e344879b10312fce37186e512b92fbe19482950655262e41d8c168937167c2d0816f18d90f4e7898bee83b7011427240518f8a3c0a018c051003e076c018837d0fd20f4c41f83e307ba126c4ec8a5d156a18040d8835d143a110c14082bd07b205bc0b5812101da03a459386470aaa19bc4b846478022004c01d449b8b92262a018c01f06fa01443f481db07a620fc1f183dd16f200c439586468063126c00f837d00a21fa40ed83d3107e2de41f183dd00622aba24dc01f06fa01443f481db07a620fc5bc83e307ba126c323c0311569126e00f837d00a21fa40ed83d3107e0f8c1ee8647143a1cbc24d8aa48c8f007c1be87e907a620fc2ae81b10d8205bc3b283d88b0b06c4095449b86ba06c4221812b050205ac1ec41db803e076c1f183dd0c8e0f8c1ee86010b09076e1f183dd003e076c24d872b0c8d126e56e883f1f05076e0ed83e307ba007c24d864795c620fc5f9449b87c60f7400f849b0b0b1cbc569883f0c8d126e028849b1df20d343f28ad91f921f3c39285cf15be3da456b449b869a01441d383e307ba1f94166801f0936261474b8c87060a1f3c2c289050d8620fc5bc8d371eb2330c0b48635087e0d74555449b803e20fc2ae8d750c3606c436041db803e076c24d85f715a9126e1f183dd107e17dc24d4cd38efe1c4a0edc3dd003e076c77c89b714722b8c56a872b15ba3de46698df30c8a330a6f9c48d114616943e3811501fe0cf20edc01f107e0f8c1ee81db1f061cac5f94c3b930a35d20edc01f107e0f8c1ee849b03b6191c3978bf398762ad2323cc3b1549151e014802d0b49126e61d8aa683b7334c01381da87df1c9457941db907e2de466186451eb1014600f80510143180c5f9405187c60b3400f8f7b0b923cdc1d080a1143e297c4ed8ab715ca2d441a68f9112de25b44628cdf06060c140ed80bd1e0a2c2c06086010bd606c41ae8a1d15f22c6c090856301ba3eec2d8866709360142050cf8710660e842e483e307ce0b341a68f9107de1cac4b7896d118a337c6098303060a076c6f980a101821d8456e8a0f139a293c52883c9186a18042f581b10c8e13fc2ad8af116261af4433865b0a8d27163198a49138937ce395883306fa1d8456e8b03139a29446f98b209e6f0f8c1ee8f371ee93c162f98f049e6f0f7479b86b30c662b643198a491066110416189c5938a191a7bdc01f1ef62d447c3cae314ba27646968b269ef70f8c1ee837d1ef63e1c5308ab715ca20fc018c1b106ba110c14083d902de05ac360812b0aba00c27c3c72b07c61d844198b7915ba27341e48f870362191c7c4c55b0d813e1e61a8027005226bc0d8835d02553e0e56e8c3b155d3dee1f183dd1ef63dd27acc83f1eb2330a7bdc72b1ef53d660d78f589ef720cc5bc876115ba27346968b209ef31cbc5694f75956e2b947aec83f18753d6622087b10d813cde41987f89e6b15a44764f2d8b9e3eea77ac47d0b613ba62e78eb38ac636ee2d78dbb0f9d262e3f28fc91f21038e2b180c10b16038a471c8e31315250e4a189069c13158c5384ddd9bba2df2703c5710c5e167a6eecf4f114d))))) (q (q (q (ReplayFast.packedGroup 6 0x3f2e2b88fcb1aad06e616581b89f2f13a47cb84e491c32c544708ac0988b026c04b824483c7078c62246d7888e1b5a1e9c07b00f201f42b88e6a801300241e943cd80120f3263dc00918f5191e00486468937002424d4415801210524ccc0091331219600488649f7b00247de4e9180123a42040c009010134fe0048d3e93d300244f4407f801201fa01dc0090075020e0048082807b002401e4eff80123bfa01fc009007d27c600489f09e33002478c4d178012345a73fc0091cfd330e0048cc29dcb00247724d538012354a6a2c0091a8932de0048cb69aab00246aa476d80121db2633c00918cd30d60048c349a5b00246964bab80122eaa5f5c00917d501a60048068974f00245d3475d80121d72304c45d0d32182403c807d0f8e12ec34786171c7a0e4c6fc8c609d5b05bc0b1839a990b00243e2803d007e1d8449c8ead0e2e24ec7e885f919093f460048761007a00fc3e28717127624e438f89589f67146c2494ead801223ac65b80090f8e3f542ce851b0ec2124c2cf803f007205ac3fc87ad09cd39be2fd859c9b3317ec091438f84f60e3a6c9c161028509a613c82689a9f0b7420d4d3783760852698c65f0d3d2736370877f0e2926ae2d885290b5d220e1ad83f11d39027e004803d00760b2416582cd12ce3254494402d83ba0b3c183401d87fa00361ad83408017220c5f84009813e273400e800d00160024016836506c226aa675c7911025311678183ad188927663d186bc936f1a0c2e049a18982171a4b0c0f9068500b64db8fe3001a002c004892f005a26dc006800b001209bc4d08960805b26dc0168c0113b1323e3b98e40990b1c744b04c55833a3afa5cacd930b592d6e30f8db6940b20843ea49e18ac616c20bdc7970d0a20620bcc17902f620124e8c35d139303c465649c181e217ac6474973855208b204fc09f13b200744c589b6813f00340058009013e25cc49749b98fc21fb20dec8290379027e006800b0012027c4b441bd87fa204a0dbc1bd036e0c0a4d7c7df1d1d26ae7fa8960934f0b5c2b388ec8a471a9c291854c933b1f7c5ad494f86e20c5a00ec01d136d245610f8718917b1e1c40c46678c3e35d22d4c5e51409151e2ed87ce82fb09943a7408b855a1062030c26508120e7a02fc26b073900b62d489b88057199c24e85ac805311bc42540239a6e201200ec0090016003400e8965135609644ec401d8016002400689ab13b200744b587e9004617f402f802d005201842d085470ae21952011c029001a002c00485f51c0e245200ec9ab13b2007400680090016008c1378958804717242eb817d139100764d389cd00160024006802b004626ac4ec8ecd129e022c4f087dd135e0b2c4ce801d13a2272430f8b950be227042b1865f1e823b6c65483e9117a245c4988c850b2522f6016802b117a229a5cac9ab1ca627624d3c9ab13b20ddc13789b90e5a3f8c4d349d18c0605f24d5c00d0016002404f89aa93671dd443949ab925e268639589cd12e700b4015872513a1060e1f58329030620122d4c02d001a002c004802b0e522734697858b8e4624ea2c2c5710b45027e1b98fe2804f12cc2714023935e022c4d9809f0b0a2784006800b001225844b2900b129e0d24011858b139206c401480270b52235c4bc891b003617ac0958373125e00b40138ff31a61246e2e787ce8b5306c40058009001a402c4a7834907c60b4c014802706520374090900706e63eca2c5c7e507c626844ce801d0bb21f3c4b7896d11be308c5c98ca91db2200c64089728047002c004800d2016253c1a489e10fca0f8c1698029004e25ac2c589c900460dcc2d4832901ba049c2e485e50f9e33ac4e045a993c21f946b088d7132625e43e78eef0b92217c737458b80120034005896b0bee31522c2c0090016003404f896504b320c46ea41b98d8a24920bec3770b09027e4d981b9135e022c04f82591355027e4f087e505a600340058009074e246c6768961172a027c1828e971d59027e1d387e507c60b4c4d0899d0b1635d46a7898512fe358461188dd06523bbc6408385013e05f42d48f4c8b171724006800b0012186c2c5854712d52e561d387e51d1d161601480270b09246e0148027068a0d244ec86030b0906e604589e113661f944d783e3001a002c00489c904b2253c0dc8915172a35d44bf8c231952006c2bb891b13b20dd466b491b9b32246a5cac00d0016002430f8fd10ae225aa12cc259005200ac1b483168117003400580092022022c5ca5015869205d27e4c44909d92e564148b951025022e1ff84011f92022a808cb951ac720a4408491b8d321f84006800b0012404448d896b130a358c73748918cc222427d8c0e10b5d246e4e4800d001600240ba8d7512d6186c48a857112352e56006800b00123ec45ca8961010a009c0158787127608bc39289a7058a09124e8cd2f13a1404e33e8814972b1004006800b001220945ca501184b200a40158d991c4605d44b789ab18b6364418c500f914e25b2805c259005200ac1e383189b3309641a283491b3226aa76cc7e507ce3b62803c029004e06c43008122a007173c6d745078a0a141c6db415582b205546d750018bde17021c7c38f04d13ffe10f82b9055d3ff633888149ff708741fc83409ff3078c1814ff787d23b744014fd1801a002c004861b0c3e246c4b54d379902) (q (ReplayFast.packedGroup 6 0x295437086e309fa1bdc530879f0fea2e546b5880a972b247452a879f14a20174422904708c2297437b8a61013a026c04b8729147a138c38588330f65202e2e4879f123a29543708ef117ee202c528846114ba1f0c5ca88c11ae12e562308a5d0f3e247452a86e11de22fdc2e487cf12da337c02e8845208e290404e8097148a181c2b18b949017247452a880b108a29042308a5d01ba03ac7598a4497ef247452a880b0dee29842308a5d0132025c1a28bf7024203a4518491d8f3e311242bc835197d211648e805d0f3e2114709846114ba294404e809710ae291427384b51b59215e48e846114ba1bdc530871510ad247602e879f108a17ec70948579b8a2992422c6f714c21e7c3fa87c30b4629442ce891d08c229743708dac8f3f1bdc3b08a608def118452e809d012e01f437b861b065a169c524884514aa215c520879f0dba131469989851b0a36dc23487231abd34ce3cf86f70db629643ef8920908b1bf436c884490af118452e8a5510ae1bdc19685a700fa29546998a510dba131404e8097091a138a699c4610e3a297262bc14107392926524832d0ba6173c72846f78dee1f0c03d807900fa01743cf86db0dba13f4822479f8fd229442308a5d0e3a1e7c52a490b8cda39aa37bc7e90f3e295437b8a3d121631162308dc29217027404b86dd0dea138c27485b51df91e7e02d805d0dc21b643b746f788c21c8c52e45e992161532230c09d012e01f42f4846114a21b6436e86f7147a17b426286f509c51c3632d90448def118452886d90dee29542f4809d0136025c38687b30fa2092c6f4470d88c2294436c86db0ec2298403d807d0f3e1e8462b8a3888c31bb42f4805d08c217e451e8e130e3e1c3452a44618dda17a404e809700ba411c3868a550e3e28f42f684608e1b1bb42f4809b012e1b843728d330e1a1c2c6d38a29188a1f441244d3380b60174699876e88c3373c23084e28bd31f0c2f48ea71482167482586f514a1412e02e87c30bd23a9c520859d08b61bb43e9882d0b3e016c06688eb0dd21dba753c7d3013a025c02e85831d4e2944823882d09d228f4825871f14a9412e02d805d0dc21dba823c45b092935ae3e18d6aa08b18447354ea78db6296436c8a550dba1f4c3e1809d012e01f44168821107229845328a4d0fbe1dcc37a861f09d2378c260897f184638dc4008ea71489410e0a086169c27116c2494d6d813602646b64dc988b63eca622c05b1b6207f46224c579b92315c5164dff88860fdc1ec4de98e4e28a26e4c09b013237fc17787e90136026402d805907ee0f641bb8444981f3af411543d38c3e0f4c52047158132410c38a85cf0ba617545208a4d147a303c4228fe31471371e04d809704420d841244d7d859e384a38acd7d147a410c52a87150db2393a38acd7d147a393c6be904314aa1c5406e8dc90f9e25b46118cdf0ec229843ee8dc7208e20043b88de9208a21362b9884ca08b169c03e8f17897e1c426f4ca410ac63c5a6e3c76114c21f7438a80dd1b9237a43e749218c361faa3fec2010e2d1c566be8a3d208629542d3809b0132025c03c871514821ff448d872f068a28a4124812b025208846e347fd8ffa01ec03c807d12de248462d865f208e39ac526861b0c66378c53047fd8e2a29046be8a3d208629542d38099012e01e43b887fd12361ca4397834514a228a436c8cab1bcb04ac0948dc7815603ea3fec56300f601e403e896f12da316c66f85af0566411c3fe8e6b149a186c31987eb14c11c5638a861b149218e453087dd16f6379238acd7d147a410c52a90471b8e16bc2d985610f7e12646f2896d12422e4c3b885a70e521cbc5288a290db232ac38a859d146208042439045065537966be8a3d208629542d3809b0132025c03c87cf0e5e0d148228a290492005c11080fb0251371e6be8a3d013602644918ce51222316c4c989770e5229443a88a590fc620141ee876114c21f3c3f68a39068a37926bed0431b8e21148238a5114aa169c04e809700ba139c274849908aa125482287cf12de25b44628cdf0b5a16cc3df80dd1af941263958a289afb026404b807b00f201f40918129017a035c7b0830703c235f45145047813a026432d865f0d722932822c09b0132025c03d807900fa0d14094812b015603ec06b88eb044e3d84124834d1451371e04e8099012e303c27384e91482126423485631b8e248c4888c2d12ee16543e780bd068a04aa6e3c563013a026404b85ad0b62196c32f80dd149a1ae430d8591185a25bc6e387cea087169c37e809d012e01f43918f87147941066ab8e6aa07f035c2cf503d843609127c3c4e71f0e13a281dc3630fa940e616e8396a06f316c30f87f2a06b0cfc4b9833ca0570c5c189816b205540ce16e831320630ee41dd8068a05f0b7c36f902d862e0c4c37d816b0a3640ae14480688a57197c40085ad0a5611f2814c2e905d6259a813c3b5027205c2812c56f0bc61672811c51d02de01a2810c2dd1f55407e25a8bfd19421c6451280eb0dca00f280ed01b0c9232da80dc7f9078232da80cc55d0be61ada80bc21f0e2523961d383ad07da2394433501188022052805c81f200f1e747fac3ff10253fce5188011001e004c4b3405185c21b8416f89f105ba014422e87109fc7157441f86c09fab1c4c38884af044e00fa7e8c3e3095233fe193877119fd) (ReplayFast.packedGroup 6 0x1aac4c688eb07a611842d3832d0f3e28b452e479f8f3e398a516c84f0d56056c5fb822114620f4c51e86f7149a17745eb808d14a211843a88a590fbe31647188a2c97ef118467d498d811a294404d809703d640f21e9c46100fa15d42b788eb097e2dc20adc6ab14ca056c2b083d30ade26320adca65109e01ec03c807d1bf6360c7b0815b002e00645fb8dc705d92fde6fd8bf707220e4c427809b013238bc51c4bf7811a29445328dfb00fa01ec03c884f1b063d840ad84870dee1aac5fb8c1b1bc6186c2ce8e6b0c2617947794c1b8fba1bdc5268a3d08c226144bf8c87184620043b88a390e2212ec5228bf90ba2373c52e4bf78dee293403d807900fa196c32f832d2081056e60d8c451462056c51a82eb17ed056e3ee86f7149a01ec03c807d1fd60f8c4bf8c231cd632a4402832d02b5360e0468a511b06121c6824d7983ea35e261ec349187937ee23087c897f317f448e498d8dee2934522865f147a17443ee87eb130a262467289371c2e16b2355c08d0d562942427ca29109e29743978a3d0bf62632427c5fd109d09660e7822a811b02345328bf910422fe40468a6504b229547788bf91bf30de43ea4de98be203ea6e2c5fb0b3d36d606b85a297f32fe40468df914c92fe652e808d14ca37145fc4c218aee30826d1c09b0132016c02c8dff0889363610c833a9adb0db42fd80d71dbd0f4e37b83d31499353e1d88d6c9a571e044148c6587ee204a62cc7311d1e28d41d08a39105235b25fcc08d14ca1bb404e809b0f661e04695470d948a158c24c807b00f201f452284c50b5a117c22e870c9017006424a47f585960caa12cc82117f1023612c808d14ba28e4376805b0e5628a41b98db51b4509660468a5d1472026404b880b1482316412c896f1b9e1f3c51e834501ae17ec09542599016290403c807b00fa09645308e6b0ae2316c0468a5d14721fec230809918ca29646c383a10e5628a443e87f50f9131964058a4100f201ec03e8e6b0ae2023452e84610e3a29543bf80510f91316604c80970b9237ea405c25914c21bdc526861f1016278e6f489909017023452e86f7149a176412c8a610c3e28e404c880b0762278c43e904893c7023452e86f7149a1f7451c846107ba3b5c6548771148a31646f1480b8dee09645308a4d13c628c440587711c6e3632405c08d14ba1c744058a5493c71bdc526808d14ba28d42ec87dd0c3e28e43fd84610136026403d8079063a12a467c841b0ee229144f1834508760e843f78c59930a321c6e7871d147a328452a49e38dee293430f808d14ba215e2ec8dbf0f9d1fd603d807905b6353a12cca390dda1fd442b408d947220ec0468a3d14723194728408d811a392c520408d94721bdc52689e3011a3a9c52a825914c21f7430f8de3130a25fc4c489411b0a308c49b8ecf147a367c522865f0b9632a471b8daf0d42163c448829918b13b3e37b8a4d0136025c2eb84750b221eec37981d90e5a28a41ba824a84b3096451c4ea794723a9c53088311f7e1f52753cea714721bdc526861f10763b3c7dfc3751de31c845144ecf8fba026c04c8443088a0f741d08eb39bda200a753ca39013a026c3b8883b0f6536366c68a449d43187c6f14e518e5a28a26dec65f0ac6187c2d68ecf1bc5365e3318fbe90171184395880a9b1b1bb402d8e511d4229746c68a550e4228a41b18d971b6b36f40fe4d8d9d4229746da8d9f1b1a28a2750c4610e561c743948a2914aa2db451e4e518136025c7288a5d0e561c745148a5506aa352a728c3590fb217b451e871f0e5a29546da8a289be70b6c6f942b38b960aca727c1c503f538f630286b09c7315fc2be88ea9b7b026c04b824b038a09225bcc24b049207140fe4a4988ba130248ec3790fb11e7e05787c88def38e437b8a410bee2de237bc79f013a026403d807900fa158c37b479f8f3e28e452486030c02297451e8dcf12de30b46de861b123934e640281810b5d247648e8a6114721e7c524860314ba180451e8d3914ca373c4b68c230fba027404d8099107e25c432d880507ba110422183a1068a3a3a6e7c09b012e01ec03c807d0f9e1c8c394872f068a29545288a291a9a092c51881f506923d826decd3914ca29243018a5d0c0228f42f58a450f3e28e448e8a610136026404b807b00f201f402e8daf0b2202f423a8a511b7a39ac41f8dbf1b9e1f3a6f4cc5b1bc5373e391872f068a2954514844302421d446a6841b1c1a03ea6decd3914ca29243008a3d0bd629143cf891d14c21f7432d84cd0b5a379c4914a49947234e4532807b00f201f45bc883d1b7a29723cfca391a72299403d807900fa17245bc883d14ba29243cf46f7948a0cb42f586f69b8718a43f744718c4e11c42c84dbd8e2a0cb43cf4db38132025c02c812b025202ac06d4c71880e31c269cc82716f2180c52e8601147a027404d8d3897f3027404d8bf89b5b07341cf4da78afa1f226b8c35b1d1931de66f8c2318ed2ef62bf8bbc9ad707bc18c4d5f8ef63b5a3cfc79f1cd534ce16e87c8997f3a847354c45817238f45fbc2e911d52476419891c972b13e4308491d96f2247452e8601147a1d84727491d8c062de2485cc231b65211603d807900fa39aa3cfc09d01321e7c35c480b995628a23cfc66d0e2a291237bc90b0d711186422879f14a2118452e805d208e36f402e807d123a))) (q (ReplayFast.packedGroup 6 0x3c2607b83429e0f07ac7844ef38f3a20626c1c18f1b053bc635d87ad0d713bbe09c839c9d9f1c7454b4ea7896216fa745c77315313a26207840d1ec139460d886be9c9710041ff8f609c870b0c22240f581ea01fa71cc1950175278e30f89e29c6314bc7c24e27932212a2197c3e305a60cba712c0e700fd37c63ee8df09c3b007c5434e118ac62a3c3408a909c07086c1234dff8ee237ba6fec8ed132220226f7c7df1bde39326fdc5cb1b7937a629e88629bb30b4c6e04dcf950e0b4c5424dc98a2213f26e3c5631b830e2c3f54db3832a10426d1c6190c22058c0a14d9f80c619626c1c0b30285191e02c800f0c8d30366068b1e87ab0f5430c861102c6146432c4d81843a0cea6bcc1b302ca01140934d7782d60f6a6b7c7991025353e02c80110026003c4b24cbf898a326e27284e70a2a125262cc19517653116022824a987b0aac42b4c1b81f2170242bc05910ad0c06180903697ef0b4c7e844518f761142018c2ef0061010e177804294130b9c504465380b2057c034464f8c9e019432949518fba2542472c3af11c900c6118803097e700dc7ca40438ff6010a5ebc7e31ee5081601a820490e302444384a158f8a2852532c5731e3929864e78fa094bb1f9474443ab8fc20eaa2a4c5d10a9129663e18f1894ab1f847f54a518f16405a526c6e51e0d29263f28eee948b1f947454a418f2210e251ec35b1ff511262248f5894731b747a4437f85460dfa51ac53714911bd637a8dc8871f074c1c74269838e09a2518c6e117e528b6272853109d124ee02c8011001e004c49d4a2980b20044007801312d1277668c898d80b2003c009801113e123ae06680ba90c7016464d485780223ef2427cb0b16aa0acc58d4845876e1fe23f9c65d0b591cc61a983fd06751c56169899c8e1b0f8c78f46f7817a0c52355c61f1c4911861b88eb082b70ba43e4409d8ade1f2204dcc2d1c49026625f8716812f0b8c203833a811b16cc6038ca880fb0b6c0788357067d01660468a510ec20164530407b8bde13a203cc1c50df5017630f885680b30174522807914ba1bdc526815b1482172c2b18a3900b2187c04e8099012e01ec53288291a9e28d43f087eb130a36146728c871c4a164c3558dcf08d202f41a2809b147901ee37b8a4d00f229740ad8a4100ba29142e5861f013a025c6f18dbd0e2a261424c86071b0a277427140799472300c02c405d80ba118403d807900fa32fa355c6f71c46293202dc3710625016602c8a3900b60d140ad8a410dee293430f87e90d56378c53288251b451aae4c48937130a361402d834500fa01ec03c8f6102b6290437b8a4d0c3e1fa44c58a31068e28a46d986050be21aac2e48a3d148a2994712865f099636f202dc34500fa01ec03c8f6102b6290437b8a4d0c3e027404c809714ba176451c8db300b626146c28ce5190e373c51e85ef148a158c6d78e25017a11a404dc1211aee138a02dca390dee29340ad8a410c3e35d43f98a35074235ba02cc09b14ba016c0ad80590b921cc202dc15b14821bdc526861f0fd2361402d4059813629740ad8a410dee293430f87e900b2016e4c28a391bc6299441283771b4501663868a350136297402e815b14821bdc526861f08c233944318a451b5e02f442287c9148a29043f486f7149a026404b805b00b238e42bf8dc1109e048406e82b314ca37f420383db1d7a0cea431c09b14ba056c2f887319b8236ca386c09b14ba01f403d80791ec201740ad8a410dee293430f84610fc20e9c16687f1130a361474b8d61060a02f43988e030e191cc637b8a4d0132025c2e485d70b96048c0958a3d148a376406e83791b3e0cac514820b14a91c365f881d90dee293430f808d14a211844318590813701f403d80791ec2056c52086f7149a176404d8a350c131f84398409b82b6290437b8a4d0bb2187c71f86f7149a01740ad8a410c3e0234528807b00f201f43ee87df1c46299452c8e6b12de316c3f98a3907420fdc1cb82671c72333a02ec15b14821bdc526861f00ba01643f4865908c201ec03c807d0f8e263452e85d9145a3d8404d8a3505d20bac17188eb14620d243e7896f12da30b462d8cdf0fd6378c3db87df1cd629942c88a5909f2184423484670d021824386409b80fa01ec03c898d14ba28b47b0815b14821bdc52685d90fd2016c02c837d0fc20f64398807d00f601e47b0809b0132025c02c8345069228c451c82e70876036c19b8120945b056c52086f7149a176430f808d14a2026c04b82dd05b628d451887e10fd6261464387cf068a0d2c6c08a28931b056c4c68015002e02bc05a82e1011a29442308099012e016c090812306f218140fc8be8931b263437b8a4d02b6290430f82dd146a1f843f5897f18460b6c6018cf506e21f6441085f114ca3c94522498d82b61fa451c805901b6026c04c809700b60ddc090884f066e0b8c1ec843a909f016406d8099012e01e442746ab8d5620941ba8da2909f36cc6f4812082b7213c0ad8bf914b91e7e24385a28d570234528809b012e35e21e9c66319790cb606b836d062d056e0ad8a551c3a056c19685fb1c4d0cb6708815b909e023452886ab02b60cb4243857317f2390c37b8a4d147a29742ee807d00f601e40468a511a0a3d8423086fb03b2168c05e8dc7187a28c2196c15b0d56118403e832d097e1e1c388432d909e) (q (ReplayFast.packedGroup 6 0x1f8c565515995a21f9c5a7415f815a057a780cf01159e1f9c5a651578afa15fc040515595ea176c58343d780ca019c1eb4f7b9ef62d028a9caf90e462d1a0ebc26103ad4546204840b0021453e5818b050e4229c28a5d129229545365e087e5159d452e89c8b54972b2e5458651498332064430a514794d61cac563415f82be050a8a2cb6115ee2c642e88b32839f1c6c0e787c8a287049c094816501b545062b18b1116322aa480a8a8e9c8f2d447238a80a08b411453b513fa04a0d4c189513d9582158c55f5121a2422c0a89dc6850c2944e63ee87e3169944de1b48faaa00b40145a55135904e1ada899cb3f168e44c63908a80a25f2d5458d865f1669448e8918b12a25b2cbc32f8b149cb7396c59d86cd167144ae59b8b0d0b962c72893d127163944a63ee87df169d449e59b86ab1619449658c865f16652d765ae8b3c96d32cdc5b48b52a247197c59651218c3e2cb288fc2cb064d44763f58ad52237187c56d5119a0da228a88bc2dd0eaa3b94777d0311ddd44560ca818f073d444e0c780b301f54446032806707b1394641f8e50972b17642e78b370cda2c721f0c57d17290f7e1ef83e116f9443e0fa8367063533ce41b8cf318cd3e2641f8f88a21b0fe4221510b8ae23f2c6eb8616a21336dc587510788fe138c2868466a20b01a481290849c0707a470151038a32409268ec55d1a3944063c88818a1ff1f2416f82e1007d43f63e28316a1f71b6487cc1eb17d143de83685e5207d43d62f290f101ae167c28c8e7f079a43ce0f8831aa1e3035c2d450ef81d6171a876c6d90e2543ae25a8718a1d30aa411550e78db22772642c2e705ca3212872c6d91e31438e0c982e3073e3b9c13d826a92c31a2c34490e3045225843e282e521321c6a4b0c229068625842de8a4ca1c70b9c00782291e1143861d38a5511c60e1286fc2e500fd4376078835d06812f1e3c78bc69d4f178475350db881a103c00950d98b46040c2ce50d7895e2e1a120c2b9048141663cd9058a1ab03b41a05099897600fa4b0c96106863c2484c90d3a146432401d4961881e2582868ca1d0245433e25e8e810806101482b4b6b8db22daa866c6e50e361e243c58010a19703e41fd8342a16f12f41fd83f9216d432625d871aa18f0d6c84150c587e20e62861c22106b642fa860cbfd01ee428a85fcc591ae142f62a08199055a004285dc0f70af6171a85cc3fb10c60b6c1a983f90c8e0cfa85bc011215542d63ca87930c8d42ce3c4878b0c8d42c63d98283058d42be3c38829102d42b616d83551d1942ae25d84bd001e00fa854c013001e004400d50a7845221942e34d8185b60d546c050a580d2123c2ce50a38dca1b8c01d50a18e2608a44ee509f8a6212fa84ec5f71f7a167a84dc1ef062d42663cd879d0c8d425e50e8607024d425614283d6a1272874094509183ee40aa35ac127024205740d986b51021423e2038818a11b0dcc0d88124993f327c351508b8ac624924d9c777136542261ae8caca10f1004409508581a60c521dec3bd062a034c65b508384420cfa812c3c5078601a2731ce63204a05ac28d8068a10315c46ab8611027213cc034507f8f861d3c83ec99f06fd41ee41d8c52985f178c617507986aa0b6c81550778fce2b0a6a3c5f91cad007611083fd003a351c07687c5170e2f7465550758f8615cc2ba848d003641ce0f586faa0e31fe43b383cc9edf1c4c7b78716a02720a4838878f0f1a0044200901284c7098c00850719022204c0cc867b07fe0042835d06b20df0f3c633506ba0d6319a836c56f0ae22c3a835c7c701b20c62834c3b5076601a21e0c3c1077e01a2833c81d203541961b08096a03b20cc80e506387e20cea6adc8031902356a830c0cd1b89417e82e8a790e4a2ce282ec71d0e5629ea811cb3f0e562a0202cc059204540ae02c902aa0670164819501d80b2407280dc059203540be02c902e879b01641e64c7b80b231ea24dc0590935105602c8414933301644cc486580b22192748c0591d21004602c8010801f0164007401380b2004a73fc0591cfd330e02c8cc29d0301647404ee580b23b9261cc0591871263e02c898e9aa701646a94d4580b2351265bc059196d355602c8d548edb01643b64c6780b2319a61ac059186934b602c8d2c975701645d54bdd80b22f725f5c05917d52ece02c8bb280d301640344ba780b22e9a3aec0590eb9403e2b1900f1235083e2b28567041d416e3c4905989661c6282bc05910ae003c0098011007e1c6282ac78719f61c44259886292330d8448c505380b218ec31b8068a0a31f1c2b98575062e07a401d504f86ae002606b8008a09b0a140fe504b86c23e2a824c2870631402602c80132011398602c86850d0e3982823c51b0a3a168a816c05903ea40b2822caad04162cba818c0592061002602c8fab062e0024142904182de0f5a81ec289050e0c6a510c0d306d2288281bc61f1c9924be37186e5125d27663d089d89ae701640098d7298b3016419f871718b21c4a7fdc53b1fd715dc30c8c210c223f460b18d829dcf06647734fbf8f8a1c5c51282ab04553ef602c86410c8a01a27d0c5d11acd3e5631b86169f0b3dcc2bf857d12ca1f744af4f7396563d663ee8b289e931c94535492980b20044007801312513c960b683149e3b016441889989e33016424688a30df6284428e828700d1) (ReplayFast.packedGroup 6 0xe6295bc2cd114d4ad631c8d530ea632dc61c816122161612959c563154d3c160098f04a3ef41a41f984409d5f1f8c7574a0986b6363450491f6a5632bac32f8aeea55f025404886a69b1b0b946c652aba0d2370a17cc2f90b294a4e9559292a55b188c6f152ab87523b1a954c08309f94a9e41f8c48a54b0dcc0d88444a5471b9c27c899ea54313cc0b68068a4bb25ac30f89629c730bac92e8e39001d4a7e09c86189ddf0b747778068a53b15dc0a082eb24ba31a41cf868304ca003a748c6e905d23a4294dc2eb24b942068299080a4bf1b9c27c925ea533007c5635297801e35ca94ac7070b594a4e1d58f62a5231a94947c9090a994a367988a3f0bb2292a6e1c399072e04e46e14f378fca3cda4d1c6e71345370e12f80688b570ebc6e141558c5205543f7444f8a5216ac22784a6a51720fc944c1b11a394a1e2ae85e70d6d40663179018a50b12b401f5283a1720cf2848c06721214a062ad8068a4ff2af42ed8abea0f341e41eb91f2a4fb2b243b98acaa4f7021c3398462932b21d44ca4b678bf62d9a93cc0d306352d9e2b88b669e933d24564527782c6186293aca8b06922a92939ca8d06922a9a938c3a7059a0e0a937c669101149b6535834b154149ae3a5839c97b30ecc5ec50c585c64312934d0531aad499e9298af8a4cb13f4821525395d2187c577515da4a64572931c685179d46c6202840300211d7e611875f225a323c8d84c5785d6315a930ccaf1005494616e814124a22ef292fc4ad08cd49760a08bbd1eea0e6430c9053234a05bc2888658a4b70da48825009801e4022814c2e32051469631891a4a4b317ac7285257946a171a4d0c0130c8e268291fc3f3247d493685d924ca4ab3dd4829525389ea020a91cc4f50025367e0338d9ea46b48e42ec9234a49b49342e352518c321444818924f98fe0e74152826aa49b1b7436f803aa49715f4009813f0c313be677c8ae6a46f460416e8279246d492601f803b0b892f86834839a877f0efc5f052478cfe1a0c00952458cde19cc0095243955a187c5535219a4322cc2920caf50e5a29f291fc2bd088148f6342922d002548ee400877315c147263638b4c9b27364c8e4523995d217745805207a40e20028aad15515e948de8188396a46b176c5775155960e2d0c58b91552467158c6b35231954648be1a58a6ca4530ae4914522d904239e2755c2e91d5548ae0d78fe2a43b0ba490e5229842e0aba4b3c03b007a0d141a4834112cd489e09f839ea44b1b940ad52238a7a150438d522185d21b940eb82250021487e541872715f525c641f8970a43b099c1cf521b85ba0ec489b52198c3e2c1a0ebc1d7002144d63389134a42f2b1c535872115913ae60448eb8a42b08a419d516d8ae247048858dd7010e057a8b0c2db06b245b43e481cb13c93df67be8aeb22c22bf28f5cffd160947968f58b1a9ffb47945a3482390463ff2909cbc10fdd48465e0920f8fde48368c88abaa41703b43234c85990a1f22904c5f7207d481e570877315bd481629e84c0a407295454b5201816600ea625c577189547fe5678ac50c3e2afa892d12516a5363e6c78b0c8d5f1abc22051fd81aa167a8fdc06923f3035484e51f7807600f400651f5958a197c56051f385b60d5418951f185020f625adcad515ca2b6c5ad8ad6a3df2b048f58d74a3db1e0440b4c13982626a2762c1611d893cc67988a4aa3d72c4430f8afca3d3375c8e78685102d479e1698ab4815702ac01d51e58c3e2cba8f1c367062d478656384a9155d477e52a8a9aa3bb003c49d80110e3a24e28edcd99024e0dcc0d951d9827a01fa86fc2e721bd475e59f91d58e3a2d1a8e9c819239e18428e8c1f10625473e29d8dd6a39b0d0c8e5c0e9007536765738ad715b645346ce51c18c22470430b51c982be0c628e3cb1b168e359c57c4dcf9cca373a8e2c3570675470e19e833b0076088c32351c18326057a8dfcabd0bba2b128decacf07c62ada8ddcb3d15ee1cb453f44939156124c28c8610a373003c0a151b78c5e34f28dace4d15c1017e20182e300bd46ce5578349152946c658b865f1661461e0cc9186a35f1f2417582e91dfd3f9e7f38b12a35b1a044c08bb310212dd6342879716e926063408980a3030b748c051ab832a191a8d4cacd1aea2a6a8c4c57d2311469e3e48d4105c201fa8c4c01709f24622418c8310ed9469631a8068a3472c2c2b18b1aa3430b7c1708efea33f1dc438d519d82da05bc18c518d810e46328cdc35522d94666812910ea27f0b6c89f5197903e1db28cac35722d945a616d9168a32706540c8807f05ce02ea8c8c3a71511460e28c84971156124c2b8863b0c32005c8c1518fa04a0c528c6c0890835462e17282e7010546268c28618a30f021c0c88dd70c3146160b191838322050a8c0d031063145be5de916f0c2145fe0078539208715fc821517d95f645ee3918b488de3409417086f0a1c30b3487051798baa173c574450f8a1e115c24848e19552238453951778e4e29aa8bac123066204aa8b9c01f15a1305660a89b0a2e30224208516f9bae115c041516d85b60c5a745ce8b152d45ae55c8349153d45a61a989e4a2cf115425f5165969a1dcc5a3516386da0c523afcc2319be20143db875f0fc62bd45a18fa1162d45862eb8b10a2bf2d7c571515d8d0a18448adc57d0afe020a8acd1590fca)))) (q (q (ReplayFast.packedGroup 6 0x4d2c5a0411b82361d4c08d92eb1a5a20b420a87f9196e1d9c2be81610faa18542318379264e022429790b099af4d1c5974c93955e29a43968aa497eb490459d411b82362fd49ac8e5319ae4d6408d936b06ea0dac2f69349003e324a9b5c82524af495c3e95359a6b20dc466b535999ae046c9ac936b0fa24cba9b5ccef0235495e408881524c61e3c92b5359823617b43e9882126b2335a9aad02f03ea092c12382b9045d335e66b811aa69b095439e4d7f8ad635fa817c1ef205d4cc61f18773133a26447204dd5904a375208dd36102354c4e4ab801ea43f128c64451b7a05e45de1258247057608ba48ec6031239046e050811a9e4b2b4c3938a6c992745dc55e49bd9072324a08dcae515be26f48db8f7d02361d447928ac515822b4432f9331180e359a792c11b236e4c4c3a889bd269a0d6416d8ad515b62b5c30f8bc11efa487c3e186dd0dbe3c949b587ef26aa25a29b5c61f178226147368d85179236bc1eb8161017a40f4034521f8c3e2f048168caf2662487a9a6c75115aa4dac5888aad0ac60b4c9a6536b97824c2a9aac3a101960c52989d1b7137a4d54989811aa6ab3df456291ff15822b44908865f130a33946b3531395aa4c4c56d534d966e4cc4598899d13214c4e56b861f242225fc61185630ea24cc45a79313153d26f64de88211ead26f64de9191904233d24decabb023646443f08dcf19e22e74410878f0f1a20542088191137a15843b184630c361fc44c289050d9a2b8299ac1ef17d14c3e4108df8a36f11848db4f259e4a184a985c61f15ae2a8c5738caf19f146de69391b717822b148ff8ac115a2484432f897f1846077c77b51b79a4e35cc00f4e6d930a25fc61193311b1e2d3c3668904996732cc9074d95a2e220626b9c3791d61349e3028e56937b184c30c851109fa4d346ca411b937a0ddc6b989bd1cda2ce430183790236349a736cd73137a46dc3018379023639b28dbcd73137a4c2c08d871f15a5046e41c855d1a3a1adc08d84e909ce11548db530b8c0635ca4dec9bd1ae53c9630c8d9f0a22410479286589c9718145794d73a6aa20845ce881524c61e3c3ea8e57068a495c9b5933506d60dd498584011c964c3c0078013125200444618d7313da24e29b5cae526aa20843ea837126aa208440a9263173a1e3c72b92570faa1dc46788e5b1e024dac96f52578aee17b44d08191032a495c30c536b86ca26146e7841126d624140c884eb0ac218629b5c985130e241443a93690ac62c4c5e98b16a6d32c0c5e98b06a58f2d5458d912f258d4d9656e872114d94d569b2936126a94d9e00f8abaa6cb4d849b28adea6b74d6c59f5365a6c21f643029352a6c7187c56a536186ee30029afc7711c6d4d762f8891c8397072c3e4535b8e3e2be25e4c2c90f7e2f2418a535995760de400f53578e4229aa9aacabb06f20dc400f535395a61c7c56e535185a60e2a760cec102414d3e6938e6ca69b005c2bf93270c314d2e57d872d15054d2600f8ac89287250c2c85347965a1c8453b5345905a4d0e3b48bab20e14d060078938a67f25fc3f8533d855208ba348c6df0d2147868f08b40a67715c431785f50b394ce61b889bca66f02ac4f252ef801e4bba99ac8251a414cce0e2803c99d3127c6744e099c1229ca8e1c2db2172470a997c577265e17026a0c3591a820b6c8b087c9206a1b9c055533195c21dcc6ce532f8b7e28d47e8532d95f21c9c5405317a62e205a995c40f14510d1e1a38a9a9fa318447e886189763037c0608bb0a6530ffc20090089b8f187c6e34ba197422c62993c53b09f94c9671d918b00ca13f28cdc1f523354c8e065807e9b2b006436e8d94a2e3021c8b85321881a206298fc16100d1266640f8998a63b2a543628a96a63720ac690531995921c8c55e53178c5e49da98ac82b20214c4e36692b69ff714fc7fd4e498166392430c85110c254c4627b899ea61f0ab420089291276004c00890a9001e3fcc3f0896b12720b4c2b186c5114d4c360c581950251463e1b3918ea6170ffc2008d4ea6130afc21d5307959e2c2c58d8ab70ac60b4c45350e18fc24382982c78f07fe205a981c40b00fe4a6e2bf929aa6031d94661813924d14bfe0c3815d23714bf60fb90531b694bee2888618a4e31f84938504f85b6413a93bcd570b0a06440af4b8b89ee3b9493b8b8aa58313dc96052f58fce4bd297cc81d25a54bde0c892d4a56f1f9c95b52f585a623b2979cb0b0b9e2c6a978cafd162240dc58d52ef8022004c49c52eda0ce4bae3b48baaa5cb4b9457852558c1a4952974c01709f94b9e90c8b4ca5cb2ce458192331625359e5648ac1157a44f46b352e3802e00642328d949b4b46e40098da4a5c3103440952dfa36a486456a903715b54b760d786bca5b70dcc22152d988123a4404052d792de316c55d89b9a32226e296ac5710c26057c2d152d38f022042968c68110214b3e2008687102d268e2be89a2a59b102c8a88013001e25aa965c0eb00754b2606a8dc4a58f158c7b8c7e51e663dc2962c14101053cce3f28f329cdf15c47374dc58ae23712961c60106da034c0d68edea583267c84051a1965e174c58a51038bde43c488184812341440e87892bb220644da120c217048135ee1a48d7aa57f05940b383149d4b3a948d052bd8146031a95dc5fb207d4ae6174839c9f8706647e142a5854a) (q (ReplayFast.packedGroup 6 0x1f7c6e0411b8fc21f945aa40e382362c2458c8b45159a2ccc5ac8563120e2d4c89287e501c61b143668b3d16961d645a8861f106232bc49192951001038e08d890716a62c645668b5901c62a6c2ff91251666262c69687e51612158c5a28b5112aa187c55a8353099226449b6937a93172c245ac8b45167a4c9458c85630fca339c5998a1b14b6275c4f18801100a262c49187030b59262e6168c5b1e7e4a4a4aac7e505a63d2a483c5ff023620ba418c61f1bcd20be414882f24c63984994934e905f20a440a9263265117fe08d8ae2846707d48db422d903a4d0a08dc0e3045a300c08d8a871cda1a1434393791ec108b656f8abb0466038c36286c3023617fc75c8e6715124d1456a8add105e0d6416d8df3205e40b4116482f8f6a2b6c9858ae48bff1b348c8931d0ea22a62119cadf1576038c1198ad48ba3339415944c9985a316c4768d91179108ce08d823309923ae47338a890ba222dc6f983591d621f649a9902f0206466c11645d18cb6118477c85ff16362cd45aa8af90ac61f942e845ff8fc22b5c41882d3154508ce11984c9a68a2a22119c11b0d0e1a148c8823287a31f8488d87ea84672a4c7088f61153a4d6c3f0861f1d12373c9b542139b023502071d31507a22c245a28acd0bfe13249be867116a61f941668b19168a2e844aa89851a5a19c45a986730cde402432d8b51074e158c799892324662bdc16687e5114e230c4c889470516286c52d89d7057a3a643b8878510122d2c3f8873d07c60f9c3138629049e0954437886b1ec622cc44584a501c61c241848233042517fe1e88b4526fa0f445668b0926ea132657183d189920f446768adf0d9a17fc316c75115c117fe3628adc87a313241e88ced15bd0f4626483d119da2aea1e8d315099219c432d862d1a5a20bc31987f905de0a241e88167059a1d843a9915915aa17fc4188aeb0e3e2c4a418c563120e24449198ad28bff17fc7c1462d899233b456a8ad70ac60b341778ae50fc2229c4bf89b889934c544c58cc1099220c456f44c999822c545828b2f0b962b243dd865b05de3ff45a38adf1baa4d243168d751c0a26145798d8519ca1aac26485ac99831b143668e57198235bc1778e6d803e20ec1ba93829adf1b343628d6f1caf2b1c3a88aca9adf330436687bd0f6a35bc3b087531cb535be1778ad5003e38149a987511cda2d343338b30906320c478e8e5a99671eec3da82ef0b96187c9078cb30c5a26140128d8519ca11442d64cc18d0e1a1441086cd0d8a33043c7935b053e2e446b3cc3f0f6533060078013002225743a8893893174c544c58b05162a2b242b182cd15be33045a487e5120a26146968ffd0fd62d1a660c6850d0e24ec9bc8ade93174c544c58e56976b0ffc6b7498b9a5a196c5da8ac1159e44f455f8ac50b9633045e0826f1ace248c4c58e6511d93306342868726f224a25dac2ef1a5a20ec32d82cd23de450c1378f7d19820b345da8b5521162be28a1d1ef06ee34b432d86850d0e4de4007864700263c1485480111a9e00e42e585630fc2450c4928605093e4cb28f7c377107647bc00f9383858a231c34a81991d2947be342868726f2485a660cb1d16222c6c8f287e523de18b400f897f0a8a0b14660537987fe4d6a90bc00f0026485a9adc821269f1e3c4094e058c0a011478d8695032e0634702532d801e004c0088958a42f00444b54e57a6f2395c5678761159e4dfc90b508b893e1f948454e57a6f20bbc72b801f26fe2b9272bd37910424d3c3b08e570faa18141bc932ca69f4de4693935b269e4dfe4168df885db005c00c82eca6f32aec56a8ad70ac60e2c56d4bb58fc20b342b1838b176a249298ac11b168a4df498a937902364dfc59e876b02364e0c5a85385857e07cc9b9538382362c2456682cd1632158c3f088a712fe29529bfd31526f2046c9bf538190ea22929bfcb45107e1c7c9448af69d3f18042ae8e9ea6f3046c5a2937926fb1b1459e86cd26f71d445a5537982362c24566937526294dde06186210b254dd65998b190ac60e2c992cd2d16a14c5608d8ae290d31ddc4344d9d808a36724b0c40d12c1438e0cc90e294430f1451052fda1be4c5287ac36d21e9398e02c8e629e130b9c7844cf390661da44e290708ed733cc3b58c348a57174c29551dd802647728edc57125f938e60a08e389b3b17ec8ed4ce98ff63672228c03708a117462e88ce880631fec0184ce7894a339a8e1c3532385493e16e924e92c31e744b041cf8dca073a871c08521c50ef616e83bc9443018c5104ee385ba3b8a98ac2e326492e2e3428b8aa46f019c91b516d8b3645b20ebc2e903ad43ee00c90faa0eb15bc83a50f58ade43d27dfc0191f7d3fae3408fea9d4b1f1c75252c98c764b22881c56f220548ce2e69232a5b31e6496c53058cfa4c5292fc57d24bd49363e1924ca2ff45fc5de5189a3120f82731c2891cc541862ba90609b571b946d550f78b4e43da783c6df1e0d23ae2ba88ea9f2b15c47ca4d7d869a35f2432c22910c9426e41493049f930b7c84d45018a023f228a6c7fb22990166144805887170b3430f87e1071635d29b9c37318894dc638e8adca6df2d2438e8b40a6db197c757536b8716483a35ac4e3093214dc2d880dd02421ad40d981690c294d6640c833d0f1e1e34905534b9cb623b2993c53709cd49062b18ad6882b) (ReplayFast.packedGroup 6 0x367c373930b002612bc15e878b1acd4d160dc809f268600641748ccd244e00443bf813f1eea0e641cf81cd0e2e12fc9a2806502de118a9a2c46107b54d0e0dc929b013e27c4994857d1d9630f422e861902724d0628e86589d971844309813f2616117401f49f1a5363b2c3bf8ee5131a27c409c9157188530f60dc8d9f013e1c5c388803d0f1630f42be826b027e34cc5f1839a970312e45c05329807a00fc38b53258026004466b531d8dc61b9466b5315895e3efa913c713044a073491390569d3b0d8c74e530f96062c4c5a0912304694c2e38b8c3d0e214b6636c84bf25b22fa2981c53b0a6e1c42975c7130a7e1c5a96cd3330e2d4b3630c814107263bb43e452b3a0d210fa94fc53709bd4a7613e8c56a52b1b3439e5293854a315c1748080a4bf1b7436f80809ddb1b7436f8082998b0bac6624ec99d92330a1c6d031071a01647764fe18fba3f82759c7dd1d6548f691e87b2a4af0a1c0fe524f84fa3e0c1ce524780323e3a91ec6ad0fa5027e050809ea3ef0ad48fb4bf58fc62fd2287c50f22673d2c28980689f9b4acc5544f7b8fba49827a5c2870df53b2e6c0813f2536487403f4d81810a021c6c0409f813e3b2c340882124ad3bfe1fb88149d97027c0848b9b90763b2a4e9c9d3142e295c5cd4e6d9396283c5278b9a99af00fc01d85c68dcf021c042813f00fe492c135851117c117b607883651cda3e2a109c2bb02fb08741244109813e336404f810926ba4d9a084d23d013e17b43ec8371247a027c0dc8f4b02fa452c373913319ae3dec084865b240e264462d9117229d04262f687d9037215dc1ea85c10b7e042425884ad1f9a156427e82128dcf17b42bb86e702b63bfc36e8ded89063e3a0adc6df02b51b9e2bb82eb028203ac05d80c919850a96152839c82fb027c91e85ed1e9606e42bb875100aa493c32d867f0d0605f477f8f7b22662b6c9b18dec82fb1b9c27c92470f0a05f26f6c7dd253a003c1ee8265100a37b462b524f8aee0f542e0925f259548f67a58e88a3df1c9c545519181f2191a8a1c2bb0491445e81b8ae080ab0ba402a508b83fa45da819c26b0735372630c8dc90c25116e272845b193540a631f8c6683ff0a1c0ff4a358aee16fc51a86109f070a241ed4d0981e2342224bc51b092d3d2e9ae809e9cdb218c19f4dd5807600f419f475b8eb61fba6b7c44f19112ea63ee861f0cbe20145d48dae99e313dc8ad8616813f4d8404f42138c22186409c8658813f027c56b40299b0a24142c882d705aa00a204fce6d1ade453c6b78e6d0f96038c04f922d1042498c6f9893b25de1c8494b409f9ade39b404f934504262b7c9a3837119e135be04f8dd51ade2b52777c4490de537564108db09adf2b7c04f934504260dbc7368adb19e3452c2b18e5b0b962b9430f84c913222b9c6de87031c6d260e5968b3f13062cea4bdc2d71095084e73687cb01c6027c16e93451dde084c0308d6f104233c43c0893924c6204c32d86871baa003c6a7893b24ba25ec69389589ddf099c88b45d18eaa40c2109cf830f86027c3e580e305ba1d5c7a5814104263ae4132861909e63bba109c7cb01c6027c16e8e6d1f06084c7a581410ba210648bf890780b20e623a4c8010fba2b922e8c7cb01c6027c16e8f831e9605043e1902884271b9c3e193450f96038c16e85d10e92100c1094749920e1d2462b4907920e01648bf4907880a03cc45b45d18ba2257c040807f120d3e0e04f87cb01c60b747c1857f0f9133862b18ce0a053032c07380ba9f071f2c071809f05ba3d2a6f6c3a11bd93d2e49c85d1010201fc5144f338d0e4c0a4c1c7df13053c9603181f717d53c7681880690272493a736ce6d013d3a267928ade9cdb1f2c07187631caf0dc46d34ddb86de40b26d3c2dd206240cc18a81f701a601a204fcad715be1f2c071809f1bb6369c573862d8ee618b2708d2631a9d325642b80130c8e3fcc8148c949bb7027c3e580e31bb6264c56d876115ca38dc5738da7a45a20849318d911b4e28a2702cf7504d5376e56a8563013e33945448e0514da1c9c569876115ca1d4457081df0d9a1f7c6ed8aa29c0b2b6c70292330cbe4c3c5734e059ae62b4a6f9c687081620526edc2cb120935be916882124c635bc90b8da78d0e205214bcddb052d35de2058da680c335dc175814100c1369e09f921d1b4d375620491510816004c9a04da7810a1a1c6c093029b2310242058a289b0313e49254d778f32099496c86e71aeb13e43a74d6f88124b3204fc7cb01c6027c0dcc82d25d6406a04fca8915ca2b5c04f8ae715aa2b743e580e306fa06e456d45d189ee1e0c49c8be5010506e656f85cb0c3e1f740dc89e3195222440c085d1126935061758ee71eea35dc05d41b98ac61f742e58ce713ee28dc4f18ca91c6e0a640dc8cd49993201440083dd0ee23a420dcc65f0ac6172c38181b892731b9c6d3409f8f96038c916882124c6027c32d8687247a353c007893b242e0044854893924ba25ec693932c813f2084916881508163d8404f8d4e998313dc94f8ee49317452c5868b371b1e2d5455c861f05963702483cd4f242e215c3238f0521521f741a189e3199117fe042813f0c2618642888be31b3e19641ce816d1c7217fc27e801904d517fe27c826700fd027e410922d102a33c48a8840b1cb6003c90b80132152027c4ae925d0ac6))) (q (q (ReplayFast.packedGroup 6 0x1f3c53c834b155d48f634386850f0e415c9338dff1d8227c42f692a91f6648f2954ca1d0ae2005c371881b144a1c4c8e0861708aa08a40a191131b6a0dec0ae8120a53b49944b752679052401a932cc5b236a2b92925c81d25693b063ce821f0e263b0438c4bdd8d0a1a1c4f886d917ba121c7994ee78d0a1a1c4c64b818dc62e0400945ed8ae217b48bf88ab1dce1a14343838d22ce1e1c9859057144a384c04081411f2945fe36c848702b645fc3e44ee78372124c4558ee68bdb15c42f681b90f0e2064205905700be492c3088bbd1ced492e82b857120a6489404182892539017e371805ea2ff0bac9944e77a6061b948ae4e2f834a38ba2f6cdff0d0a1a1c2f68bdd0f0e39dc82b8829101a45fc91ec585019a02043718a5115c6489e56e92218e5629b28edcadd23931ca48d8c72b14dd45fe829860d2257097402c839a97bb1a1c34286d91e961bec799930b23b607e47068bdd222f087c87650338e5629da80bc4af09bd3efe7e884fd1b9201946c14f338d0a1a1c4114ee78dc6017c9254e779cee415a1dcc2dd23020ee413c839c9d9b20640c88dc90c3211745124ecb8f363652760c6e3097d3af637187c89c731e1c5ce453b9b4648e429d92a89c1b1a1434380129c0b003c00980389bff20846fb4dbd8db63c6269fc5711a7d368606685a09a8317f466d4d3fa382167a61ec8ab0dea1d3a407c411101e064430c92e31b9130663ca9016904712fc985449197d23e3c0fc806709210d8e110836318b23a3240dd30308ba4c2a04cc09f003630f40438687081604fc6f98c192202208c40d8cc500321b941748bd507320e7c2bb8463039a118404c4cc5827e102c3438085010e3ccc20f857d05ba184c2318d9f206530f600d809f104248b49318a4d8f0e415a4f8c019002212fc3ce8a4c8dcf118425f45ed8dca0ba400891510f3a489a187c79d010212bc512423ba57e06ca0dcc4091de5017e3cd84b90e21006e04f801b04761b8c37286e100be04fc0cc85fe80bf028418781b9013e08ec37086e50dc61f1400d805f0cfe17b202fceb91a7e05048bf841f1b3e016402f430fa6c202840dc809f04761b8437286e30f8a1f0c00d89f10282260c044878b1d720a945f1830f0e32218c373430f8b7a16d405d830f0fb12f8e4668be324c927c637286e312d126565d58be29307106420f46e78546331211dd361047517fe042807f05d6107a1c6cccd002108ee00d865b013e06e40ff823b00320ba466680110ce61a0c09f81991dce0e7c90e9227074207343b8871709320e342b0914b0bfe2c3458e8b3722562d5441889230b5917fe2ff8748871b34cc5f188cd1b4108ee04f801b03fe06e44b28d3304761dfc71684991dca04e41c686730d061b9c99484af1efa2b9c56a8ae515b636f456b495f95523f342d6438d92c60e3482b423b813e259469981b90036257c0428673027e1b9c994823b08ba013c6cf8be304d63fc211dc09f0036257c042813f03321a0c87181b912ca34cc373867303fe196c3888717187a1dc4115861709d63ee411d898b0e92264462d895315ca4da488b8ada92bf07fc4b1895f2652003c1538cc492bf07fc00b801312be1e2c14e8839247925ae278861692bf1a5484c930a8dcf065c0cc8d40883f38141cf438d8f2a09943a78cc509f200fa150c00f26510a76150829d0e250a9e15182a70e2507fe29e85410e21006e050801a80b70734389401b813e06e402d87c30dca1b8400d8141177a07fc30c8d9f011213bc4f8401b8f864c7400d41ff8282260c5de405b813e1b9c4af801500320ba4666805b010e1e2468092eb13ba1c4410d8227038a073484f8a1d083203ec766883b0f6610a4212841f1d820e7202dc09f12be1b9c4b1813f03fe0e34174839d038e016a2ffc99118b63b1c57241ff92be1b9c8d881b905d2027c4b183f50bfe15dc09f81ff22960f74231839d039a1c4c3b8896b13162b6c401899118b62b9488b8ad492d71e844b5446397c6118c466c065119907fe4af82e90372027c37383dd0efe099c77289950e2604e44b1821b0ea20e741fa81ff074215dc5738ae519833f8456d8a318cbe2b5a4afc09f12ca257c3c493030e22186425c92c492bf06e4373809f12c60fd40ca8405027e257c8a583dd1a6617fc8c386190c260b24175861b00fe11743888fbf0e2e312c3b88ad5047628c44c5ca9f169e2d04363898a9463200c56b8add132626442b189051bce472211dcd2f04761e843ea495f8372257c8ad8cc092bf027c4b183f512bd27c632c826b02de315a4cac4f70f262f9229dc53b0a6e36aa4c1d2fb1c1907fe174809f1a6617fc0ff922092d7006400a8b9125b117fe69985fe92cb15f42bf932892bf04fc6c0807f0afe257a4b1d30b10c62ecc389495f813e34cc309861917c6144427c8659265205b417582a51c71253e3f1873b132a3902373c09f03724a6c4a78577263a340491286e72685253e0dc929b013e006c4f8808701121e2497589dd0e2212e4298808326660ba4748821b039a3af41cf8139129e20ec3d9842f0fa9253e1d08cc31f061f242b0841515ca3b1c4c28d8515aa257c05e894e92bf3df44af85930b2a11d4933495f93062c4a00dc6e30dca28c44af896312d600f400d803f12ca187c32f8dff0e3127c69b093448dcf20ec0dc929b013e27c4994857d1d96) (ReplayFast.packedGroup 6 0x375c98b878f25fe17dc35d44578b160024465813f0ae218bc3088827013a156c2aa84fd0b5248e204ec62f0bee44d2004cdff001220bc04e40b99bfe20ba04ec0091bfe2b8a004c58b015a15c422b89a108ae02b42c5809d265e02e42e486f120a618e431b800922a5027622b86f105ba027405c86370b164c0470990f08de3115c2c580ad0de21bd24d0d09b10522054931840113411bc6378858b209d1bc622b858b015a1bc437ac5e5265d1bc605c90530c36162c05686f1246e4c0437a918315e6177459746f596be1f3c4b78c5b015a474a378c4071469115e86880b90c6e4b8c81286390dea3c04056858b1bfe4514829863b0c3615c484d88290586330c14386f125fa1e346d28401087a0d143e7896f18b61fac22b52fd90521ecc6b392cf0a5e368a971d0d1015a1bd46ff9145017218e431b9053246e00269718985190e002297bc2c103e2092a004c7cf068a00243e28f2522b94b8e30d91b4a46f02b405c863922a5434605c86390dea3c04056858b1bfe451431d861b204220a4690915319864b8c3f5502195be31c63918ad28deb162c82786f492d320a440a46f5817218dc829863b12d216642cd86f5246e0ee48c0840b080e444c0f881b321a11bd605c8dff228a18e4829861b0b1602b463884070de931c6056858b146a1bd24b4cdff228a02e431c863720a6186c2c580ad12d2101c63890312602451497b87cf068a408297bc96f18b6475c8e9d183238339345a14c71815a162c37ad30116be1bd43e74969815a162c2b8929b146a25a406b9236946b0c74171908f1eea1e3c3c6813f192925a65af87cf0dea3d2c0ad86dd12d11bd64b78c5b08ae2b7c7268af50e3e2cea22bd183168d02e62c580ad0172179451a40b998e215c42c586130c2202e422b88291a42444c37a916d1bae47a46928425058a10a439fca1d02411bd62b8858b0c2636d42c2d2f71052492c2b88613102e1e3497f92d50b0a167409981190e7d115e05c91c10ae2162c3088dd708ae184c8e9917125fa1bd43e452778e462a2a8e0c0ad017247048aed27703cf1c7456f40b98ae2162c30986110272079c05c904f90523bfa0f3ccc3115502e62b8858b0c2231c4309813f02722ef405681e722663bb405c41e78ae2162c3088c710c2604fc09c8bbd015a413c9a38393145213bc8ae80691cfa0b040f39348a3071c748c153498ae216142ce87c903a2045c122504f8f1a413a9a3c58b103131c62b8858b0c2202246eb808525aa20363c78409103116a620488148b17162c31d8dff015a16a457b8b45198631c22d4c0ad0ce21a1434392d1015a37fc33886850b16414c31d861b24961a048a285a90f1e0adc6b3880d00b2330c13e8287055e4a743e7905f068a087496c932d81ae0c6a2c5c6710d0e1a146ff858b201247c4571458b815a19c434386850b164b468f880b88b1702b46ff858b24961a04338914525a247048b6910b090e1a1c34280b919861be409b8081265a058416f8318a65b454c96b87cf068a3cac10b82bb048547062b885852382035406691330dba1b7c4b452d1815a4362960c71d25dd4aa638e8b3aa1b3436493bcb3923071c8c57850d98e3a1ca4579458b815a37fc2c591830d0e37fc342858b201215c40ad90d91f72121c8218080a307460c57b51f18f1e20a415e8d66a3072d14638c71f1679162e3438685015a162c4148e790171162e056857118e23ee48219183090e056c2c55183815a45469b88ade98e331c486cc58512b30354661458b8b162562827c78f23b931c62b88db5015a492c34386850b0a167486c80d50232045c638904f00d2417c85dc2c121170a1c125504f80ce2334799908b1cf93cce174801104c245441cb4f178e3a2cfa5eec36d20592f0e54b83a7168d1cfe21f91f1088516a63438685017324ec391932c815b02b43a880b9015a15c434091010b524624249873f13d318ec772473fa4ee44022d4c7910dc21a040dc92c11786415a056c0b90d0215c405686d90f0e3a8c680934312c502b605c86810ae21e1c9a180b90d021cfc3c38ea313d2460c31b92d1105215c47738bdd0dc64c746e480ad0b513b9e3408089097a3b2c85d853a97bb3a8c431863b0d0215c438d84bb1b9238ec04e49e98e7e02e43c38ea30d0215c430888ab24ed1cfe05c87870d0215c40dc8bc320ae12f42f285be827b04f46e445ed94aa2a5219ac7b50e7d02e605c87910dc217b42b88335220246245c58f16917b10044c6433581721e4437085ed1bfe1a1c77389e924ce29449548f32817317b42b88bdd01721b643e48787102220649a1871310520cd49a240b997ba17b42b880b90c5e18444559277104e205205cc787117a18e431b861b1bfe45145ee85ed0ae2204440c8829268602e4932904f268a103429d9056a68b206476593450dc6258a827c017209e4d12932d1bb24ca3cac61b53459032104476582a9097e1c6205cc57117ba4d0c2f692fb01714d0e0438ecca5f7206497d840d0442415c29b871881732f7440c85ed0ae23f4430c9185032202e497d836121054bee2088ecb1d814b8e4c28c8725b34b643e748bd97ba17b42b88611115649dc45e52d9a4ea4b1639491b2a47b1b8c372807e97bb2f7492587871bfe19c48a286870d0a415c7609267247a186c82982b7253a359c406827d055e08a48dd92b5a392)) (q (ReplayFast.packedGroup 6 0x37940d9815d02ca059c84b80b507310ee60fa836d008a46da05ac0b5172d0ade36c90ed044a4c2c8ab84af21fd088e36392b682872eac30683be81732cbc5808aef24662c42004c009017219c44139018827b2fb43e74111810a022488086e112c502e600480b925923b9205cd24b001215c408881430446426c41484d9091a120424480b9204a0adc30886190c76414c1618d23027a4bfc8c284408447050c111905309b2166c1dc82db20910ee60888143044618ec829863700121364240859b077237fc246857109ba1e1c8e7878f0f1a186497f8d6d0c1513760888143044618ec829863700121364240859b077236540888143044618ec829863700121364240859b077215c426e9187103113762b884811b92166c829863b1c7641221dcc00905ba46041dc8bc303da05040d980390076366226cc00916ce050a111c57102864aec0044143822200249258571028612342448223213620a405c82b70c22186431d90530586348c8dc918710290ade4148dd71a460b0c3b740b99052426c0048489091a15c483480b907ee42bc40b91e90f1a184430c9053027e0b0c9778eb720b9088e0048143091a04446ff8571044645b415b8787239e1e3c3c686191fa24bfc79980451b310ade0a185850b3218ec111916d00121224240848d022237fc2b88819230e06cc15b840d22ea369426c84dd008a462c2a18f330c1e416429d833911d50ade2b891711f7e0ada2c2c00902863714111c143022215c411191cf0f1e1e3430c813f1451088e00481431bfe044484782230c76414c2cd8741056e423c92580090ae2161420486471d4e444c07d82eb249d1616847929b1d4603ea111c1110012050c2468dff0ae218445de8dd70a6e39dc2a985fb09ce01143054143822215c40a186eb044620a43d3878d0b0a18ec31b90111b4916162b885850c251e9e41480090ae24b3c96a863b20a618dc1618d231b4904f609e8da48927088482c4223892618ec66180090bf6124c31b863b0dd6050c0888dff0ae2088c7ce880f1b4a103c40c88150f0e1e9c8e98f32901f154c27484df008a26ba111c0090bf61bac0a181111bfe15c411187870f1a3ccc02284e90f4e203c40a4223801217ec24986370c761bac0a181111bfe15c4111808726863ccc0ed804513fa2f160c88b8fa1a218624fec49320a637fc925861b0dd63ccc1608dcf028615c475184c50032168411780bd04920914571834503b22b948da89851d2e321c18389fd0f9d088e00485fb0ae236941118da11b451bae0889301209e1baa4d7c4b31e651bae08880090ae217ec375813f08161d0430c881521a21e9c26f46eb801237fc0a186ea8e83102c40c46eb8bf628a42a984e909be0114259860ba0be2b8a111c553253d050e6ff8111001215c404480850f1e426c249863b04464c840a180171c9237240af82b7836617ec4d741438446124c31b863b010a022408885711b4613f423291331bfe00243c78089092618dc04281110ae2088c6d184fd0c76050c8688a251e66076e2fd81da84472034088c11104460344170860a84471a143438111001e1e3c69f87410c763eb49258111002a1a14343800f002e414c111859b0b32186c004848d0f1e1a046ff8571056e1bac5e28b8e97db2d7438e91a0856f0adc5718f2b17da3c545ae42b7856e0a1c64cc21f008a09125f6d29d0f9d2e3e2468d99024a367426c837b19323cca3a0c11120c2002212dcf2b0f9d088e08880090ae23682088c6870d0a00246ff8223091a12040888e6110ae0044977803f0e3a096c49d41118012088c244848102221a1c342808105be28d48b6860b8c164124829460b97da002212dc7870e31088e5c781118d0e1a140048dff022212341118e6125de1c74526893a844700240888481091a37fc340878f0102182c31d90530b360adc12d82230e82499c1ff92291e67417c59e8fdf14fd1d067d687408447103411182ae8c171e3c3058d3f90523fd2305c1112216002424080811f7217ec3058d3e8e8317ec5cb81251b3201141bd460b8d0e1a149258f3302723e0a088c6870d0a00240888e0d002200fc70285fb09c9044600485710222497c08fc5fb1e3104462b8849320a60adc305882907fe016421e8441023e04442d0460b8ae20024249860b1bfe1a04925912b15c647c482f8741246f0d840228212935f36741bd81248e832d7c56e89af0e3a1d028f8c0ad23e144ae24990530c1a102489549af8e3a2d0c5a391a1135d47c637a8cfb044a02028e9c0451f0d412602c90489b4317ec6d05153810e13dc6d14dc5a2da371289ac1f3048543c636c8f4aa1a314dc22e8dc89cdf0afc9b9443186e610c25e1c40b027e3dd23a0cbc315910cd619a874097db15c495d4b8f96ce0022280c44917da140251ad0311e6527a628485050d3d26865a68acf256e2a72465cb4d0d8e2cfa37ac4af08cd124e7378008815b1b8c3728080801300243a88009015a15c424989e91195124e37a8009015a27a424948cb8c2604cc77244938ae20f8424992d48deb002405686f18eae42022c5c6db1e9502b62c586710d0a37fc05691f11cc102b62c58671015a1a1c34292d08b1737fc00480ad0b162d1457b871f0ea22cf22d4c7512305162e056902088af0d5c19e409d8bee2e3a004c4570ae2162c004862f0c22232c413809d0aaa) (ReplayFast.packedGroup 6 0x2a8a40ed09b1575203e2b18831158a2cc438a8aac8f4f426c56a4799837200bc84d91508dd7057c3094685805e2032340c7a7168d19865f581f300d1182e3308fb08373002425285a716b202140178ef303721e741ff840d05520a7c87681111e02182c3408b3316122b345a58b3d16a22ad42b186c70c3e3762340c7cf068a4d1477592308c173c044b7896d18b64b7c4659306894b00bc252459985b64712252c78f179504f60178e2a816b005c371871b00c315f422e8da2805f0024342868700c200bc526809e808f1b64985402f8d0e1a1403080111c1a003c78286812152002490b865b1cc202d409e8d4f24ba00bc7f98c95125228a48e183fd1ec2259c0ba402f9276002490b85cb0022003c42b8a290e3a4bbc01787cf0e4a0d2494b8f61058a30a2017c5cb008e00bc4b7896d185a1aac6d7875119be1b5c7e9895d2466172c2b1896f12ee30b44ce89370d560b544f48f44827b01843428687016a24ec73086850d0e28a48cb92c0816b018434286871499018605a8061027a4d6a0aec0331cb1050e3708c18827b002404f86e10d0e1a144b14061816a1e640a181bd016a01843408009094a038c09e8b150ea2059209ec599016a01843408009094a038c0a1899907fe2d643cc828b0cb6158c3058829057a1d4428b87b3056e15141a2813d12da25dc66f8937046a3cb45b2869f0c3e0572290c61f0ac625b44bb8c8719be24dc74282351e5a2d9434f86a10a42203a305c0b500c21a0400484a501c62cbc38e87511659166600480b500c21294582868101c61d4437544a5a4ce050e004868116b202d4030828b0cb6207407189a10b322b6c56b8abb15ca2b7c2b181430e3a26bc5448cb30715050e55d8ae50fc22b6c30f89f715ae25b44bb8c870c16337c49b8e85094a050a2ccc0090cb61a0405a806101c627c458287230e4a166457449f195aa2b5c2b18adb15762a8c5728adf05a640543f08a89135e25bc305870111d926be38e87cf0e4a16a41a282ba93431d4c05a48eb88d2268a0bbc1771cb12076004868116b22b8c05a8e2d09321b8452887990d02196c333860b0f9e48bc38982291545199e0048ad4816b02d4204c3ff0f1e20a440942b7887a110c83490250512059c1ec415d968e2cd455b84a50d3e1a94070862110e1050e796880f0d4102d634280090f1e02d404f935b10420aa414f87d30e32359c26d8d3a816b1a0456b815d0d0200240a180e3016a2d6432d82b708122b54333891b068a2b7c38e872505772b7453682bb03ea3112264cf010991199e780896f12da25dc643860b19be24dc56f8f2d15c2129401b856305161b344768adb0cce187c3508e85101f05dc438466785920374983840d08ad166691b8a708813002415b815d0d02050c07180b516b22b542b1859912de25b462d8adf08122cc45658a990cce2d32204cf010d9a2684204861f241d0ade0ae86810012050c0718b590f1e207411692e116be1f3c570800902ba050c1168ad50ac625b415b860f8d9a2aec95b8a8889bb1c74563440995264adc56242b792de2a5c56482cd0fce1d849a5414395c61a040a18ad682cb1c7458941438012050c20480b50d020574343816505ba13743078741101e246c1a2905f05760adc07d80451dd64bdc12582a3042e3c741cb806506223eba407c74112de316c8eb93710f4f3ff48e04741960a1bae38e8b028c1f1374343868524be1d8c7928a351e39059600480b50d022d6456a81650b33096c48d923716bd0596004865b0d022d6456a8563016a131c145896f12da25dc6168cdf126e08d47968b65251a2b6c0b2861f0d561a7c35089e90a4215340bb8b8c82cb050c57240b580121a040ae80b50dd502e6597872315dd02d6571815d0d02183c0b2859905ba1024004822d0d0205745ac86870cb6436405c891b068a02d41cb8763206102d620482a30536025c61380b48173158c4b7896d18b6337c8aa80b9206e471a0b2c00902ba05922ccc68102ba00242cc86eba042038a2cccae30d02057430780090d0205740b28b590b32096c48d82b716bd166600481430cb61a040ae816516b225bc4b68cdf22aa166405c460f962a18363918aea8b331a0432d8563238e1f7c41842b7843a41920a1c4090286419a0b2cb091d362c120aec0090d022d643c786870d0a196c0b286d914a24c2c24c815d056e2b54305825b15c5057634081650f1e1b6438982290d0a1a1c9858ccd22ae29448b385990f9234bc185815c8b331a14340868702ca1b649859167199a29447c7416580121a0432d8165045a2b745ac8ad515c61e3c2cc92208c1725b466f823515ad166648a849915ae08d4491858598b64b7c57244dd8812050463f903100b2144c82143bf9f3e29e2187cc5d25e10596342868100120594666830f002e0efc2c284dd0452103417391cc89bb13746e7859915ba2b8c5708ad71e561f9c363900e8b33451c5664585999a0aec92b8c98877f005c004840902820bac5e38be305490596004868116b21a1c34289f122ae3b041df84dd02ca10345e391bb24ca096c8f2896f12da158c62d92df119626820b2c37b02bb287434080090c0e1a1c3428de5036605740b2806502d2425c30b92e9172d150e563853b8e522af226ecb09160613663958a70877f10241df82e3045238cc37191cc877f0dec05aca1d0c0e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1bae02f8751005e02d402f86eb061e382c20791dc8dd702d43759151101a10048ee480d80be1bac8a8802f0f4f20a48f646eb801204f4111805f16b202d401791010f221b844c683dd080246246d9818b15aa38b438984bf04021ad456d8ae515462aec30f87e105a6379c4678327068a48bc10d93231d7d1ad66e78b5f0f9e25b45c9832715451a060e6822a8c1f364c89d45998dc21326988874f06fe1c4a187d1010f221b84207898c8447017c111879709ee2f948ad8b8a8447088c1fb8d90844700bc705805e827b00bc97c805f827a20bc02f413d80be00bc09e88291a4104f6111805f001204f45ac80b50992166457e8b1116362aa458b8b1515824054547830f0c1e1c94539430f962a0c3c37545998446132409e8f0100be00245ac80b50b32158c33386810d6a2cc45598b431596405454c860f14fa0d2c3e7880f12dd1ad62b186b50f9e1e9c36687250e4620345568a691542183c1c58a84901b1e9c366880d0c1e49b453b82d31b8d20361a28f2924ea0b143f9ceeb26e6071411747a7965e2ac4564901506962a5c3078a7a8d6b25bc62d8f5f13311a067808e5b0d021bac4b788ed0d6a2acc1698aca8dd720a43e7834520be0b1438e91831a464bbc2008e948d03396c7808ab115924d4434046b598b640dc3f946679e022d345a38ab7159e1b34169900f06960d2438e8a81153a183c59f4599816a00245858b05157e1c7458185990926183e1628367185240bc117459980122a3493986088993017c1fb802f12d1124e3928a708447088c02f446395520d2454743a38d8e0e1e1a4898084f30804876425b90d6219c425880d01be2fba097c8431096219c44a824f074604bc1c34223805e025e3c38d6280bf2b8c56b8463012e00bc02f866704f2002409e8b59016a158c24987cf068a088c3078adf0e3a0b6c043802f099240bc8ad8e351dda096c074903484b7002412d81f51b3e41048f944c9810e158c01780091cb64b7c82f9183224213243c689850aa601144918d850b31183e2b18adf15b62b8455d8a890d9a0e2a2ccd0031b6e02f423486b484472d643e783451e02088c30782db205e1bac22b85988dd7103c86d800f1ba9183e56f911b241e25fc3078ae084472d643e783451e02396c96f898512fe241416486eb0446103c9ac46eb8f4e1c7437592ee8f4f24ec375c40f08ad124e231800912de316c96f425b85b60d54816919b0f861baa02fcad70cce04f404b827900122d64231911b016a1e1c0178819081e415c780805f12ce43b4113915b1b9a483c62e825a80bf02d43c3802f1032103c82b805f2316002496f89851b0a321c80187cf017a0d14249825b094a41548ed44a58dca2792249c05f231620642078cab0926420c3e192fb1fa1118e09e8ae4882303a4851409784f20c74004813d016a00bc847840705c61e1c3c68c95198a04fc3d3839f08c60eec0e381cd03aa2fac04b835520bd09e6004813d082209e45708ad515be3c043668adb094a2aea13cc27915ad1e9e09f840b073109e65518009027a10443339151016a00bc56d8ae515c2187c3d3834516be48bc817823305ba2f746628e051b4e1f0c27782788f4f1f7c5bd891a8823002409e8b59016a00bc3d38f011d961e1c40c841115aa2b944d0896f10622b6a4d0c7cf1d9a1f0c4b28713043648c23d3cad7005e1e1c40c840b07ba04f405a866720ae017c3d390e721da26841008b5f123625bc4b68b9315ca26ac3dc87df064e2aca4d5c3dd1356447c55147a7816a1e1c01788190816415c3d38ae1016a1e1c01788190816415c56d8add206e1cac394898514da2b4c0228d850966154c27184690d551e9e0178009167e408c39487a715f2456c02284b30aa60f5427149ab90622a4a4d0c6d9001234cc5f481ef12c904f6696813d016a00bc5ed8bd1265509e63e489a10c3108b613c826a827b04f4004822d25da038a4d0c1411dd908b609e822d16861d84954422d827a08b458a876102c908b609e92ed0cce2b7c4d086cd045a373c80787e70ec213724d0c22d16bd266659786cd0fe52606165900e8b33215c2cc445785b6115a4b3c22121d9115e0768456903b00dc01989e114052036439884301be26aa3f9cb11158a2ab42b192f4844742a40078013002224a49778f610ac6088c4ae47a78dca086c97547998026208a342caf708ea2cf205ac009016a027c3ce802f173912965728aa305a6371c56b40b5816a20bc05a8ae2857703c461041b98e8217640afcb2f0e3a2cb2088cabf0bb22b1205ac0b5005e426c3a8811122a102d634281b9011200bc3d387990f1e426c99080b515be454415d8685005e0024252909b15aa2aec4b78c5b07a22b9205ac009005e06e434284a50f4e1e3c751829f05524c8484d80890f3215dc04280b51f7e3724610815f096a43b4666896321321f1409b87f3130a321c3e792d9256a0d148b1909504851fce96f8ad30e522cfa3d3d09b15ad1e662bb80090b9248d44c085c1095a3efa38ac4ad1fb506e601780090b4e06e438a880d01c500a65a88b4b0fbe1b342b1861f14b6286c4eb8b3d206e371c4c282d705aa3394014860b10ee2fcc3f947158b4e06e400484a516b200bc34287990f4e158c3c7909b26422b7c572881d057625bc3a8871485771bb43e787230e4a2d7c3e7834505762b4a38acae10e2a) (q (ReplayFast.packedGroup 6 0x199c33882410d0a1a3c28a868f0ce2039c21881a5008a0dcc09380d7008e22f40098c9a8a2b3e1c272851525ee01a2347c0e7086201141b981270196116c3338671034a0904342803f095e004c51e8f8722ee07c42ac80688d0b171425692488ce3039c0228373024e032c1b98045058a154c124937309ce0714255803c8ccf011478d80e7086206940228373024e032c68f85bb04824a14022837301ce10c40d282411a3e16ec3338670848307a412080108ce301141b980e7024e032c06b8a59007a2ffc03e93551935199e2dd85790b85194625684ab0b771a3c00486948a6b07c473744c58a3a194222dc37301a605f60d58ede820f158c58740e781ce041c1b9804502fa021c07780ed034a4d546b6845b003232fa22dc17d020e0dcc0d28edf008a039c0769177032a0c4443e417d81ce041c1b9804502fa1a1422d8647096212ac333801501d208bc620445b820e1a140738373008a0ae49b9824903d2087426280eb095a16ec2de8cd682fb039c0838373008a035c06580d301fa14d4055845b09ca12ac256864701f60ae40be4535803207a48178d0b0022199c2588c9a88b702ac23f902500d20afc35a40e7820e0dcc0228e03117a039c32384b30d0a139c27280d7019602ac29a848308b632ac65080fa81cf0dcc0228e03020e039c0ca81a500fe3b7c25780d309ce139428a9025261201a2083c373008a19c4701882f010e041c812851b116520be02283730ce222f408185ef0bf6191c2598929204a20bc18d82390e2e1f148c7482f917a191c259882f1a9a03ec00b84951c0124a63388045115f146c45748bd843e3442459c0e700fe12bc2ac84e2820f040c3388373008a380c083831b0d0e191c073819500fe428c21d84af04721c5a457c4b3112b153c271482f905e4662418c2c526e520be2458d04901f466c9aa4671820e0dcc02282c51dd64dcc0e286b5204a01142ac8671101b146c27146eb981a2ca235ac687049210ec19c822e8d0f022404282b90492218c21d468586e6011476f84e709ca06ac28a8677a04a43cc034467186e6011433880eb096212b4077803b1a1a191a338c373008a0b141249373038a19c42628d4901d2087432384ab0ccd13161178089010a1312338c2e105b608bc04280fa8ccf00ec07d865d83d2086412344c5898a18ce00b80fa80532c2455a8b45163200a4599460f832a106a2ccc0e7034a3afa277c5350a821afa264c2c705360a7c1cb44c181d6434a09ec5c101de04f2250d0751b79085610a88af1166211c03b85690cba12842d643d583a61f1450a85130e9d0aee77b88c92421088e5508a55150905ee74187b70c15017e56b85cf15a900be3428b088013002402f809f005e19c471c405f805e19c402f82bb25a5017e11182bb24c60aec1ea802f0ce2017c2bb867702f604f202fc3d5005e017c277930515c1017e1ea802f0c66166426483d505761304004802f0ce2017c3f48f010c1e205433393051252215c008893b1fe60b4c70286cd201e1c941a28c41252d199e5148adf03163474638405f805e19c498d805f145118ce854930515ad183e90b930515a9132615d84c88b330aec93182bb005e19c41ea8df31dfe28a227ac407102913be009800f00222572260c02f0ce20aec260867702f617ac8d644c187aa0aec2608009099213bc27a805f1c2113d658d8b0b0cce2b92277c3d5057613046f98e10899300bc3388e28898313241ea802f09823fbc3b091dc899300bc33888150c6606448a4851324f5130601786711c550f56017867105761e3c408430f8f3a204215dc827005d0a5e0d292da80bf1a1c734402f805e017c0048e39013d09a622e84be80bf017c111c82f15c502d609f8dc880bf017c2bb802f044602d47fd8ea3052e09a415d8c21249a386a15dc02f0aee021c29b8da30c3204dc6614269816a00bc02f8223052e0aec7fd8ea307fa15dc307830f010e14dc134430f810e15dc25e8ee709de3faa14bc02f00be088c05a8ffb102220a418740b5816a1d4402f82230992017c05a829704460f542bb802f259a056c27a84c0816b088c02f80b518d2137609c8ee4816b088c02f80b509930fdc1eac78d1d4502d602f802f0aee0f5405a8fdb22b90f5605a822300be12c429f8ea307ee457205ac00900be15dc14b802f07aa088c04380b5182e12f43cd8b8107ee073c260c0b5005e00240418bbd1b3e09ac928899518ad0c3e7fd91711d450a5e111802f17a109a614b8da28447017c0178577016a04f411182691c1606546bb9189061e308426184c0861f088c01780b500be15dc09e82691aee002488087910dc20c3c1ee91890802328491a91a70d6a080467d44c381de4002134c02f25f2088e017805f016a15dc09e817b102a1e84751417b8aee06540c88b8f184104f6007932481c7186486880ef1895017e004805f044604f407187910dc205ec27b84c882f7017c111802f001204f407186e1016a2034571413d8446017c0048b59016a00bc09e86eb0f2e13dc0bd88112312203c1fe918b0ea2166430787c320fe09a43d787ad16ea130c56f88310f9e25bc62d91d715aa0f4426e4831868a3bac795460f89ee454c30c81371dc909a627b8797010e1d3c5c58ee504d215fc8ce860e8b3313dc2cc480f8dd6017c01782230f2e2044414917102f5203688087911179) (ReplayFast.packedGroup 6 0x65419f84bb21bd278681d87a112cd26be01980350fea27ba14cc801053220124d5c37318e526862e986a0881f103c007493ba2e2204c2a088148ca716742cf851b0ca500467b7845f0e2d003e4ae9009001e4a5c39592ef130224ec36c801093330eb476349958c4e378a4c6c9e90b212606007929712ba1c948044969989a007a007c00f145125962c782a190e21a8201cc2c51d31003e162800e8023004400982a0801f004c008800f0072215c1b9824892bb4d8451449298bf2394a41cc839183d16362c683068c87190c2cf436f8ad21b4c476409b86de026a45ec5e7191922de586861f16a922ce16d902c915f03bc075838d0075225638887c321de4c72418cc3f0ccd20be2de8197261519c60ff930b032e170a1acc09b06b219c240cc8c1194203bc859480f96d612ec11086d925d6259c784932905ca3a1c7839190901b15cc24380590b451f660048aab15b22c943c081bc8f33291c0048a628d0b197c2facab900122aaa230c5f51c0d0dc6573800915b1053e1b8809b99b2026a059c2530705026e50293390136300c56d8a3115cd026e601809b19b22b5a04dcd8b18062b945028c0315ce300c99c80b30fb217242858adb0fba026c4c2897f131236146728c23126e163c71b8ca905322b5444886a10b4e36bc40e814f10e1026e6018061267202cc3ec85c90a16118456d91b51c5a12645698add15aa08d423a809b124516de82d8646815b1b9491e80ad0106415a081c4b9144902ce34283590a161a141ac8d8b140a0b6c663861b2672018460186eb0be211843cc810306c6420c2db80b321451e663e1857d12ca089c7b741038dd6026416d8359198e4584081833f116e1e641148191082d1e66375809905b60d6430d833f116e08a473386128b6f420c30986170b6e14e412046858d0a0dbc6c58c030f322b923f9c7c30afa15fc994821b1edd1e6699c8c0315b61a1461585fd18064d8a39fd243156d1a163428cda8d6b1b8c35a46e785be2f52342c5fd0d091ad622a8fdc8d0b4ce4338861b0012208483886ea8ce33364338809900c21184058467198061a1423086708d2b2c442b18b008d0b490456a4671a672018460183711b162b9c56b8f7d15b64534185865f1952264c4c88ce518b616b424c8e2d19264b7c4658955159d14d632f8ca9180e08d226dcd8f00121a3a23ec22b0e310c2e77c8aba81632c847d28a7480c314d436c80b1002e01841ac82db06c60c2c7b690ed1faa12ec25c8229143a1e642cc8cc286171e841854061816211f425d80b108fa11540308cda88fb3db426d823a80c30c2c41c80b10d0a19c43e88f7d104220b400b8c031a0a1d4411d8a1d2296330c3b187a101a6395c876822b010a3ae407d8121033a01843758f2308fa1a84499893118b6308c77b8b55161a0f44568468f820e2bfa342c483095e341411d467181621b647928763090e15cc03485fd14210c2e05886d918de36c43ea823b08aa117c697830b0f9102c60588cf48ccf0a7469d423b8db23f147b640b181621e847b640b190721b6499482e10f9202dc0588ddb1806199c1b8846104761cfa333c667010e1b9a333c6d9265215ec70c459981da068406981208a6b0dc481744db8f4236c223ecc0315b506ce0b381870365116e52e8aba88671f8c5924421a3a201a2188c1f700d10ae636a88ec852f4c0c27e4241832e16ea001c85511f6158c7dd85ad1cb2000c23e41fd8492091c15f81fc84731b646558b6b07f62eca0b2c48309c5039e0228373117a0b14620937310ae0a1c0228029058a0dcc62093730436039c0d2806903fa059499984af0906138c3d68297088a06540b5812082cb0dcc064859881cf01940338cc303f900a61b9804501ce1a1401488bd1c0614d403482c518824dcc4578857034a0484065845b095e4cca01fc7c50f8e119a014c03f0051011e40f8401087d00fe3428cb680530dcc01f80bd00520b841628eeb04820c52014c373007e02f4022816503d200a4620403d88fe011c009402981ce0dcc01f80bd1d7e06943428677008a00f423f802910c6011e2558894805300f402386050c02039c1b9803f017a3afc0d2816504720ae40ce86850cee011440785fb0bde1724626851505163ae422d845f08ba1d5428e86110052452c7918b29181a1fac4c489370d42057a15cc0470bde18040738cb50a2a022415582a90b762062120c03f017a059411c80e706e63afc3428677084210dc62685150556145a0b2c0e706e63afc18d843326e500fe02385ef0bf6180430285c901ce0dcc02282410932136c01f880f058a059465a88291ce214520b2c2b91632059458a42b985722c245a88b33224a187c67042b98e82057c2b182b9124630b42c991eb0c3e3c5a15cd30f046a1c7432f8b48807f011c1208373008a032c08982b9106207a4188803f0956004c62082390cce08ba120c24101961a141b98045058a09249b981c508b5090634286710482022407383731d7e0b1428a8c4d05b6108418a468581ce0dcc06981ab1d7d19c6073804506e606940908085058a4dcc28a83110ccf0fec717451586e61fca120c373008a090406586770ab2203215cc0e7008a0dcc09082b90d0e0c449b94241808a0dcc120845b86e6011497b806906e6011416285591dd6138c23f803c808f039c1b98045024e116c21880cb034a))) (q (ReplayFast.packedGroup 6 0xb8c7c58a730ba60d241d083b520d20edc54081770ae23b1c4bf8c231c6e1dc42898cc30c22013c82f85bb125e14f438841778fba29cc32f8a2713ce29c4704861f0fde26144bf89891b0a33946118c77126e3fb47dd829902ee1a825bacf2b0502002400f8a6b1e520b8c1f8851d00b230fa140cf2b068a3ca441f828087930f244e2428183620a04669844505862dd2669c05905012dd68d28a74850306c46638b7519a6003c1fd80ed087e110c1408cd70c022874090816b21120f6266bc1b11fc6424a669c1b119a52dd60d88cc716ea003c669c55519a61af21e4c3c91c85334e3378a7496eb06c41fd876716e9331e15e910c998b06c430086c0997f0db493c44c5898a1fe2659ca8f1522197c0048a9e8d3b034c34e467d80321b7c99a467b85be0b8403f40cf819e01fa248c67b0cf908ee36c8f8f172208ec24884b922cd329e2a085ba8cfb19f40074c95a5260a940e98c4985d601fa4dcc4bf213e329a208c2211d1a104484148c9986642b4208c41118b11f6e5c5878586c243523c1c0190dca3dba36dc63b23f917b636d8055199e3e3c175848700fd10768bf8f8e86d74bac38b8f6f22ce491a117c4ad16dd062e3a88ee50ea61e143a387830efe1e843d287450f02003c0c8818b083a23241b58b3f168e17b44dc8413185208bc92b87211502090c1bc87da93732d1c59f818b088a1c8454091d706ea2d422f6c37b08263124898437b85ba0e721b5c7810efe1d4c77287510e8a1e143c1800f083a23240c581910f4a1e843a3877106d62d045a4837b0bda104c4dc8c491ef126e6568841316922d041ee8a9f0e422a0c1ba8bc1196629522f6c7850f021e0c00783f515cd0dee5a08445082630a41ce822f05ba1f5492b8b5304863c2a1b5c7810efe1d4c77287510e8a1e143c1800f083a23240c5819903221e943d087470ee20f741b585ed082630a41ce822f0f8e0b7430c925706f61f549b88b2686f70dec3e986030bfa0464327817086f71f741bd9261048a186c08a81708bdb062c3d287a10ee20f741fa8445192a32fc4dc85ed0e3a33141ba91de998b1c8452a8a66997f2b1c38e8acd06ea4d5a64ac7dd0ee20f7464a92608f830b4c3e08f1e992b062c0cc81910c3605c48a489d901b21baa1b5c18b0f4a1e843b883dd16722b7c1fa844513723254624836b14f61cac5a24c95a4062b224dcc97f18463b5a464c7a1192a32fc4648b4913722d0265fc40507f62aea4dcc7a1192a23243908a8320761c745a948c9880a2f041fd877107ba32fc40188c9137132fe2028bc1031606640c8877107ba498430d81712292276406c8c0c992b2cfc5a387db0e4240ec54047db8e3a2d4220ec18b03321e843b88059229227641d083dd197e2ca456c841d0fb617f43758c94996725fc61188031966478265fcf7307420f7459487ed12fe308c4018b4119672d4c38e8b48992b3acc5954c798f2631e227dc74f0a2613ea649c5370e9d15ee2bd857900fd323640888131cf206640074c7381aa05bc2cf4c6f810e022420b4c5d970e420a62bc09926fe193a625c39d072e064420c4c4581322bfa621c68b001d30fe1cc8bd902c601a25ded06907310f861f08bbd00fd30ee697851b205530ae2be8c429853099c95c4c278ef60f944014c21907e4b724c0c40107fe26023cac5750ae601fc3e182af891a41ca131c4af0902137a112c00f044a098c3ca82ae983f1b8c25d8c198b7e19d42e1882f0b7d305e7de90a4980f1b645f94bff850e07ea5f9c1ff26152fb63f58b54807f00fc1894be387ea003a2bfc57f0afa01fa5eecf271001221e0cc8e5e81031b64816405180a2020c28d851d110e0d9c0408bdb843607a45e8c2c50485221e06885750b45108685c90ac8103108403fc07f0101108602885731d79020e1b38f13204a1082028c3670f8a0b7c170932900a2355444384870a363ea404148878f8e221c5e3c51d1b69221e6aa80511a0a3ea41b3808381ae19da040c0830102003a028c0d70dc2221c60c904700a1221e3e385750ae6478c0f4932880a3463c3bf805083471b845a9877f172e2f1c44387510ea61d547728b4116aa2f6c5688bc117ba2f444b78c5b14aa1fb45738a9f07420b146248367087a068c8c6896297bb45ac57381ab204a31225edc7511682221c5e38b970efe1b845a98ae717b61ca45e88bdd15f52f6e3bf82c50f6615143a987571dca2cdc4b7897718b624dc595813917b634940738e3097b72cac5f28bdb0c3622dc2b8861697b72d5459587eb1f0a185c30c90530cb62e5434f4bd196a61f3c3948bdb16d1221e4438bd097bb00a48b54bd1978e21043a88b5317861dfc3708d1901cd2f1e5e88bc697b7328457d4bd58266185a5e8c83f15cd2f2e1008b64978f2f1c1628ae6978f1dfc5a987b30ea215745e1cb4117671ca457d4431836218042184b9784422d925c6c5830fd22cdc45b91271b0a30ea5c5c78b0f12003a5c0cf5b24de2df25bac837186a10fa5b3c6e10f1220a45cf8d2b0a72488c83e8b8496cb1b846694b5f80122c9a574c82b200d297660e8a4894b30d5c7c54a4d95be1c945364a358f0e3282518c0d70bee190a50ad053257527f63918ade888f211c69a84470b2908ce1b6804503ea2f7481782331a5e0b8424193289233011472280f1123206346bc49f192ce203c1108b6b1766) (q (ReplayFast.packedGroup 6 0x63e6b1818f0029358e900818f028916060d485809abb316419d4d5386920b2c0c14d4f836220fc4d54d3fa6c22aea69dc5fd0b3934ce0e281f880ff22cc8cd902f0dba01fa692cd41013d342e0d88dd2987f342c61f417b99be308c0bd4d238cf60c62478c47b11e21532690c3fd06b610f268fcbeb078a32fa68ed06b03de036a45ec67901de22f268cc91b12de316c4ca4d138cb616f48cf8800833f05e40cf4d118cca05e43504d0d847235c2685c00922b134261b085ef123133f616880c1060d33de37186e50155238e52a88e324e133d62f08f1887bf0b4c425884710ee0f7c0594cef8bd63912097c7e7025d0aee5e082ba87a31fa41e845358b9614d2046c65f011900c63e580308d6b006435a4bb185962ec2671c67b266d105600c8414984f1f9461347f38aee1fca38ac5790e29307e1728d088bff04ec2ff4b958afe45ba36dc5710db529662bc8c1e942b15c450a435981360d622bac009172915ce16d8a5885cf435c06840db8ae60b9a068c2e501b501fe068807e826b04d403f4131826201fa09dc13b00fd03de07b807e8193032403f40cd819a01fa065c0cb00fd05060a0807e815f02bc03f42e78aea01fa06dc2e700fd02de05b807e802f005c06d4145802e051200ac015028903ee00a80fa99c329ec66dc72f15e52ed63928a74923b0d9c48e464581aa191467e4b77808a2dda412c6a1163d1e5e4128bb5102220543cb840112b928365068ba500fd0f468ff83d115a9336645b8b3699af1dc413c4137826e01fa08dc11b17822b3a236c46d14cd334e2b185cf19c6246a65cc7dd100a186c6574cb1a43a42f45f24c5785d2333a624c5630b9e31da61cc5cf0ac633dc48d42e985d23122604c483202d2fd60d886010d712f7e3df85d90b252f3e1db8845178b147421f843d02d20a0c0344bab87d23b7440341d18f8a0cfc0e890348a43174c4b6852118460a625cec0d7232926de06a85a48efb01c4039877c91cb173432f861f0d56245c6168d85184624cc4c28805053232c43f7889111c90a8632f8917185a36146118c7712663a147418299054108ee7ab823a93170fdc21f423b8fa637e436c8b910bfa33d411d8f7f06d503ae07590a292c732e4181493ba16e0fec38b8bf30672429a48ec3c508751f5e0cc89628313035c0c4478b965e1f5c59b452f9156375c2978045264d1a163e28d5d127516165c58718897f2ab41bcc68515510d8e5fc801b86f23ac44ab8379013e002400d878b097e16141b18cab082e1f1474644bf8112087c38987190dc64d7425f45858012006c04f8957123a026c056840b26ba262c1858adb0b0a26446548ad68f17255c04f8009003602b43b8891d01361e2c5c58363173a15dc2f880ef136d2e764c5845b1322316c96f8b9c86c70de4004822106c603b43c28c5d1cce2f125cec8cb16162b3c9638a9c88fb022423e42e18f8a0b7c170493b8dc61b9403f440b88160024056914a905b2b843f18ae68d672a643f18a9e881702b4358430f902a3294187840b001d1ac677d8b288c870e74152826a8c0b10cc59544c9855a003a1b1c7c70f860d8a23ac689179d06ee0dd873c882b1b7c87c43c9813e2bfa170c2db05c242647ee43779e3e2b0a1b2c6b307910bae6a98c390c8502b641687d30c0a02b2084c01f158502b641687d30faa4dfc65b80ad0ff20f2c80d87610212180c2f88365082a1d84416893b173a30243c38e7c821320b43e985f106ee20b43ea80ad0ff241c49bf87530ec20bac5fa87fb0fa632dc0b083cb20361d9c30183652532373c264810908ea2b4a084c56102121a3a264ccd90d8e010c565447591da264439682c686ef1fec4168cb7015a1fe41e5901b1eae0c2a176c6e310350bae4168df6858f29dc6548a72817702ec03f41098212185c309853909fa1b8c72e429d9716344c00740ad8ed21d4c3b0882d1a8a39fc17587a5015a2f7c409881118121f54212829f0b760b1c62b903b127502b69bf87610ea61da46a28bab19ae39fc1758cb702c6016441680ad05da334c30d829d0fa63c8c5958e5b0d1e10cc47689230b920ddc30292e486ef453c2e4894308ea0ddc3908e4a86ef1814537429d8592373c2648399084a1f52056c76905d61e9465b8163105a1f543588377058e0a743e187c50dc6377c0564cd99fae2a5266bc82d19dd0bae9bf82ea9813204c0cc8810973b003c2dd878f17391606200844088bf058c756839903a609aa175c76105d638f473e42ed905a3d5a175c82d1eae0baa079cad1059a2a7a01dc0f300750bae669882d196e05a40b187691cfe2eac3b087531a8a1f4c2e487d50be22e44086868f08be1f143e382c905da48941758fdd00fe126425c8d670ee21e1c5c58f230d1a066c1ee84150b0210cc6fe45818f6a30247f3445f8b02006437187c908be3f722c0c9b90b021f0c3728ddf00fd16063e485811fb90bb63e282ed13723dbc38882ab04b1334e4168cf4987f41dc5924bd9902a10040074b75836220fc222492f801229d2140c2bd07fe110a0bbc761144232da074ca7505023cac79483450012007c53582e307e205dc074833c82ef0a040048f291e56007c53583f1068a0b8c0bb90c5072e04e41f882e317b23b946618a79125e1c7453d492fa42a0cec113826a82ef2dd41408a7700122a0c7948f2b14ce007c53583f1068a) (ReplayFast.packedGroup 6 0x2f2c4ba896d10b6308c66f82370b62080406e90ed19f61dc45318ed707ba0c941a18a2e86bf2e1452d872b06be293a61dc0b5171e0e340a04bcb8e56293c1a68c3b13bd0d7e025806f009a01b4024806b031e274c5c28a5b06be28ac1a68bcb14be1f7c36c8beb1a5e1cbc51d848d147e30ec4b78c5b1cfa28cc3f687eb146e0e8430d861f148e292c09c855d18420e6433787d69877388c525891b148622f45c58ca297972e1452d8b9b809601bc026806d009201ac3b0838e970b2e140568a5e970b28dc5cd8a431796292c0c7840b170a28da5e5cced146d2e164ea81c1147d27562e5861f13aa4aba1afc35f029e296a1c7c72b1cd90d7e3958a4f18760da451b41cd8b92292c5318f310cbe17c4521418f839a063c52d41cd8e5607320c7c14f031d09ee3fd8798831f063c0e6c751149d063e13d8b8514561b841188b65054e07341158a371e12297c5b282011e1622d473e8a3305c61b841f890c50e56296c668835f107632b4762818e84f72e14370806f00da01ac026804900961d44736827b054e0e3a13dc27b16ca0dfc370872b14b62e9e6688a46970b1dfc5158f0914be1b84037806d00d60134024804b0ea239b45c28f15174e2f2c7854ba7916a39f45198ba7076a28da5c2c04b009a01ac036806f00921d447368f0914be38b45b28b8508ba08041748f0b146639f445a4f1580960134035806d00de01243a88e6d14563c2452f8b6504023c2c45a8e7d14660e747728139148d3c2e0f08093011e08dc1a6872d146e296c1378a3a9e133c243ac8a4e9e1302b4783c72b14b53c1624085a09e03176c2ea906d147d3b467148b5302d305a476840838cf6020a77fc6e11fc9148e29186a09df30da45ba4575961a38a45a985750bb2176c59b928b15f538467148e1116a53bce5c68b489ddb44a4773ce2916a61d44768ce1116813b36661876523f13b2e02c8ec18be63f8a72ec35b1cb93af609081250c022872759c1b116ea3ac62aa87b3118e01644ec4ea785de0d340748349155a353c5514ea3858a20fc6854e9b850212425bfd01301b5275e50d89d716fd375640983ff1ba93a564148ad89d1b07fc3eb4e7f8e462982686ca4f1a1a294a73ecc5b14a939e60048a068897112c7ec4e77857a350e02c8b748caf019c031865692e70b6c03e89731f15319e0048e28971b1c945414169801205a4573451988aa28920b4c1690eca46920b4c0091a5a2d547148b5302d2186c59b8b8d161a388c4b78c5b0ea2452c3f5416982d205b466141698012350c54f8e7702d22d4c4ab8ae682d300246a18a9f068a2b9c8b581690f861f1436e86df239602ec19e9089025a04dc1ee8ad118ce43845aa41698012350c54f8e7722d62b9c3a88b4f0a3a01641a290290a32469482981688a3300246a18a9f205214647a54169961a2d5459b8659058a05a421d83f104722b445a487230d9a2bec1c58bb709b539de7148a83069a2d4a6a1c0091cee38a46a18b529cef05b473b81f70a3a01a273bc16d068a016418987c517d539be36e86df0195350e0048059068a0c5418d82db03ea2ae41a58a828a330d1400482ef069a2b9c8b58a830a322c345c6c76520a514660048519234a07cc9c282bf04862bec110917a8a33160c28c846900122d5432c82c502de05a421d8d8f07e22b445c6857701e22edc33f8fa71a852e562bf8b951f72185a734c2f717bd2e8e09f8ba29cc330b462d85ab0f6e4dda72fc2e71a19347602785bb0c21193668e864d1b6922b645681e49cbb08841214bd58afe05bc0b58bd509f202ea72dd21524160cf272cc62f027e19cc6ab4e57850a05ac0344e4b8aae122c2744e498afe1f22721c2e90f9138f616d93150cf538a69b08ae6978338a45e04e3581ae126a715c0cd0b3d38a604c8f729c3743b42fc90e5091a036c0e28d2e9c3314f438c492f925e2a0a708c6ed0f963c3438e81a316912efe5df82a50c26185c29c800e977f04fc5df41d78112085c0eb46798f8e167233ac0f10cf23e7451e8675001d383606685a0893720340fb849b0b420c54243867a901b0c5c406831a86e3197c1b84cd199a20262705c2e91b952036406867a9a47193468e8c6701b20f3c2d186f9090e348a703c72f14d919363268c66980f23042f780ef180e16fa321c72514cd04d637d86df0dba330c3b283b5026a190a702c2ad2355380611880b09bff3e041b54dfd8dc603da6f9c98513263b6c434418986da062260dc0450cba15743008e9f09d2115406591cb024d19e633c8c1a9bcb0d5c7d54ddf819a049a621c4ad0902076a5dbc35b0bde011460f9237176e15ec0d28e451e36003a190c32111d91a263448c429bb73ef404e430f90420c3c2998c8c9bb339e46eac4911021374e5c588a102821b94680838c9b9304fc5c44dc58a7a14dc3084dbd8cea19e40074db384421c626d8c5d31da1369620285fe9b472e2c43187189afb031c6be4da1813215c46e44d9d896a36a42bd8f529b331a0c33f800e9b2b007c69f4d9385863ef215cc2d505712dc65b885c297e70d846c940eb96e2170c2df80ef01d62fca5b8c7c316e215ea457c4bb097a22ba6c9c0f118ba420c25d80d08207089c08191ca9b2318047f14d398cd234e26c7c3f907f6003a6c5c2db250535e641f9025087e10f40d78d77858601a26b1c491102d3196414878718c9)))) (q (q (ReplayFast.packedGroup 6 0x39f451981391aad0fb62f0848d0f2a28420c7c2370bb2187c0c78e22871f1b94706422f8d0e28ec037806d00d60134024804b0cf20fb43f98a43071e292c2f58061144e03ac25e822f146e0dcc36c8d4f058a20fc3eb91351bb508be1f6838f14961a1c51d823700de01b4035804d0092012c51f85db0e521f3c527896d21da1b64611877116ca33ec11789d31c82298a1f6c68707d919063208f88845f0f74030822f144d00463e180108fe71a1c51d806f00da01ac0268049009619e43438a3b0baa0e3c525823700c2289c037806d00d60134024804b0f9e25b4611872314a61b648768b6519f61dc44e98a631c820f74117438f885a290c3438a3b0bba033c517823700c2289c3e7835f12da196c611838f149e223c3918a53097a1b6487684bb16ca33ec3b88a63095228cc52387f31875223e3438a3b071e293c037806d00d60134024804b17f639fa1c7c687071d10b62e9842c8b031574738849100720b143c6800f0352160402c86bc8d0f1a1c51b476b8dbe3832351c79511451a1e0308a2704f70b1413d467583ea0c4c3e28d150cf510c63b38c3484f70dcc775422f9a9e28da067ca37019e290c13d822f149610b63b6835f846e10b2117c22f00c2289c1af8a3b0e46294c11c8ea286bf06c41ad86010862011476f938501da392c034816b02da1a1c00785511e362fd213dc0cf148608bc0308a270b9227542e785d5149628fc51d86450f2a4e1460b40cf819e292c4ea8061144e0d6c4478a2b04f6297c1af89c9146509ee0678a4b046e1f3c13d897686bf08dc30440cf80d601b4025806f009201341178061144e0d6c4f88a61111e28ac11b835f14be19d406786a305c6182451946a380c2289c6c6857b067a0cec07b80f9043a31ec00784b70d4616fa067c06b00da012c0378049009a08bc0308a2706b627c4530835f14be19d406789de8ceb08bc4478a2b07ba0fc41fe8a3314c639f44c88c8f0ea2295a1afc76b045f01bc036806b009a01240258e6d116a018451387290e3a28ec1738a52819f03443e385c9019e292c2e985dd148608bc51d40cf8f8e17240308a27019e0cdc2188a3b0baa176c5218675147d033e2e482e500c2289c0678a4306b603c44fc90dd147a31ea067c5c901a21f1c0308a2706b6173c2ea8a3f147606c4022848106be3b7c5088fbd0c82033c98449df80c2412c51348e986b6104245ac04b009a01ac036806f009239b40308a270e3a1ca45298a3b044235c482d8d8e84f724dc0488095106a09ec4ea86a4911f01845138a37005228ec16d87230e5234323b6c65f0f311a8e2f38723147501fe1aa807e87db28ec037806d00d60134024804b1cfd0dae196836a846f08dc51b42818fc6201211bc8b514560d24517823714be018451382c5068a01bc036806b009a012402583ed147601146a58a610e3a0a021f6c72905031d84527427b80de01b4035804d0092012c32d8e0f14c6197c5218a47179a1db42f7838f1cd908de45a8a2b069228bc1408a4b068a09ec53187dd07da197c3518a43147e272430f8a33074e08da1f6c281149622d45158349145e09ec53189d50122025435287dd0502292c1a48a2f068a0184513806f00da01ac0268049009624d4499893119ca39f46118a33100a200444189c907da298452188e90ba6223c381900c93ab018451385d30bba290c5db8a3a8d47196c32f8c10846f024404a87ef131224dc35386a30ba6176432d8236916b01845138029147627548128729116a293c0fa8cbe93ab018451380291476019445ac7291986293a33cc7291cd90a061a28061144e19e45178349145628dc0d882c5107e353c77c83dd074240941e3855b14be0a04531851d0d7a1f5632d8fe08503156c41f82810922147435e47318f12108233cc345146e0184513840b858a20fc6a78eb31b1d0cb619681e901b50e3e3948a3a86d7035c19681f121390d7e06884810cf1033e0308a2700d2395c687406180d601b4025806f009201340308a61019e1c9452d432585c6418a11bcc11147d063e4bb8937255d04c616d8730819f28dc1378a3b00d601b4025806f00920134030872714c1023e04f8a4680c328dc025806f009a01b4024806b26c2296c1c7808f26c2296c03087c504621cbc51d80cf03921be47c740cf811e28ac0308b9b1a5e297c241848d05d228fc5198bcb1cfa25ba049c4810b39023e0a78a5b00c208c43978e3d14750186025806f009a01b4024806b00c239b4783818f0816012c026806b00da01bc02480611cda1cb451d89bd015a292c52f809318a6302c52189d5147d01860988a5b046e0d7c0ec80611456033c36c8325011d08de1a287d5012720ec51b408f80c21b641188093011e08dc100836b10b717c47298a36864b02b452f88b51cfa2e9c519413193be033e067835f0db21c5c0e28e49148d033e25a8a4306be1b640c78231019e296c20589bd015a01845258a5f026228fc19287130df23e32192c61f0ee21e1c72a8a628263302c3d08e1a819f033c2fd90e50ae2291a067ca3f019e1d8452f40cf896a290c2b185cf06be1d8c257849903b2024c0478325145607dc0f78069019e2e1448d897512da216c66f82370b62080406e8130970b0d1418a83c5146d04c625790ed171604c405d857f148d0c9625a8a430ac6173c24c86d906be0764049808f069a) (q (ReplayFast.packedGroup 6 0x286c4fd81c90e52283c3b189f7051a279c1628799143e0dcc3ed89af119e39f44f9906916ea282c2ee87ce839327dc14689e7058a08dc50982ef085a286c1a489ef0fb6397447481c924ad0a36216828d1435225e4b7896d1cfa2e4c4f98883135d223e84d800e90fb1cbc4f34861806641b4501823714261b6467a485b87ba3902387c42d143608dc50985d30e1d1f5e39589e68f3327dc6aa80328e1f280c2ee860313f519e62168a1b0e56283a1afc6e518b100d625a835b16da31746d48dfc80671c3c4fb89ff046e284c33c89e712da337c3cc860313f600d45078b9306e627c40194035885a1ca450d4033806639e4511803513de0cbc4f9867913ce1f5c754835e8e1f19e44f389ff085a286c38789fb0bb61f3c3948a0f13ee08dc50986d9085a286c3ed89ef069227ac40ec1f51a3d1f6e36c8221195608e43ed47d78cf2279c73c8a23085a286c01a8033065e0d244f98ea913d51c3e11b8a130cf2279c4ff842d1436180c0228a03123627dc01482c513d63534387467993ee08dc5098231085a286c39789fb0e56283c31989eb0cf21b643eb89af0eda0b946f680d08faf08dc509842d14361cac507872f13f627fc46788d518b624443cc8ca3171622f4505842d14361cac5078e79144627fc3b08ea1143d1e662168a1b1406173c40e476d9a921bee5c590a08c671b6471e86328cf308dc50986d9085a286c1a5834d13de27ac4fb82db0c671d8c792925a8c0712d42f780ea8943225c5034037806600dc2d9865f0cf110b69b089f6846f10b4319823714061bf44308602885b286c33c84a113de1bf42168349069627ac4fb89e700521a1c8c1442d8df600d438e8a0f094227bc37e8033085a1fd43b689ea885b00dc01a871d141e10b446944a1894208dc5018799046e280c3eb857b0df61fce1b08c1e8faf08dc50185ef16de12b425880d10e4a279c1b0904b1b1e24623ccc9c1140d1db64fb868783ea0d9c162902f0496090c33a910f23e64cf4087887c8ceb0d9c0fa902f078a2fac36e80cb21f918ce4fb868713d618cc50d87230e4a1c744fd89e7141e0d9c33a876b8ec64092343c6870cf11c3e1a489ee8d0f18cc50d8237140627dc3438349069a27bc4f38723176e27ea343c9f70c66286c11b8a03006a00dc38e8a0f107e20d45058a1f0e1e25bc4ba896d1cfa252c5c989f3191226bc1718a170d0e333a387c63314361c74507823714061f3c71185c90bba1c944ff89fb13ce41b478c848d18861daa37dc72513cd1a1e2bb8a068cf339e45114633907627da301c09f140d08de11b8a0686bf26bc4f54237846e286c1af8a0b0ba6002451180370066197c2d9871d141e00d4216892689431c8c4fd435f846e286c0048a230b4e00d401b835f13fe173c40e871d124e283c216c94b19121d4450b435f846e286c39189fb112e1c7450742378dfa027c2fe8e5313ed08be06b8d6d06d601141b681a70cf60b6c3198126839b1b7c36e8e0c819f0b544bd409b8092337c79680df1846312440282990646377204ac2db044242b41aa8c3318b233dc18a409194022ca2047d17915d6176c57e408399662a4a037c0ad164d01b625484bf100101ae124824b04364132030c4bf12bd013637d845517d1012e3138f3c809301340248a5b0096023a026c061144e012452d804d013628aa026c061144e012452d806f145e32ec301804914b60184513806f145e32ec2e4806d14861e640268a5f0fba1fec52581cd00d624cc1ee8e7d1d3a28ca037c061144e012452d8bf9146e01b4521804d14be1e640248a5b148e02645198e7d132233e46768a4a80db012442d8a5a80d7024404a876d193a32a2026c049015a296a025c061144e01245fc8a5a8093033c525822f00c2289c025804d00d601b40378049010639b438e8a5304361ca451d842d148615ec25a8237147e17641af865b1fb508de025804d00d601b40378049010639b43948a3b0e3a294c0678a4b085a290c25a8061144e178407540cf80960134035806d00de01240418e6d0e3a294c3948a3b045e01845138a3700721c3c74f40ab8af612d46034083946e020c0678a63015628fc5bf8ecc819f020c0558a3f00c2289c41f82c50ec2297c1178201019e28bc11b87dd0eca330c7de81af1d8228ec25087cf1d1e25b41d08b93254e110451583dd223d12860558a3f01063c0476642ab92de25b462d8c231d8e35a476b418f8ee21e8c4ec86c10cb6172460e88008157020c0308a27045e033c11b80ab12361f3c52185db14763a7c25a8a37058a00e415585148157020c0308a27045e08040678a2f046e25b45c98a37058a20fc3b187990e1a28cc83492a4810728dc5258061144e01bc036806b009a024402480950096020c414883514c6297c3ee818f085a28fc521906d0cf228ec2f084a1091a33d487288a30b42274c36f86dd14c2186c0558773189e327a33cc42d148608bc10080cf145e08dc037806d00d601340488049012a012c2ee87cf06be25b44bb865b172624dc52386a70c361c345198d57027e374c73f408380c2289c1628a4b046e01bc036806b009a0124025876114be10b452187630ea2330c4e987df031e28fc1f68a3b0bba1f3c747896f12da0e8462d8c230fd6291c3cc861b01061ecc3b8880307ba3ada041c061144e0b142af8e31118e14c451c80831456) (ReplayFast.packedGroup 6 0x3b140d28145002a032c18a42d592de316c3758b2914021fba0bbc36902ed0a361d8898a851717ec06b835f204a122402c85a4825b1f2c3e7872b16b9033e14680cf0bf628541e1835e819f0124019828d062e072401b802906d2131c3e58b590cae19e43e7896f12da25dc6168c23172624dc096914b051647949738e83019e3fdc1b782d516022c2c32f8db10c4a188c3ba89b30f310b56024803318462e4c7fb8e8319be403c624856318d61b54366885510ee23ec3b5884a819f4b9c8f2914b19be308c3e58b590f7e31dc16a8b01019e2cd216ac7bf0cbe32a419185ae819f012401982d705aa1efc74187cb16b20bbc635861f0c52033c1f4832310e62df42d8887f018a111a067c04900660b5c3df87cb16b200a417788030eee26cc3c5887f0c66031406785948517452c3e58b590f9e25dc49b896d12de316c6438557089a0b4c28383a107621fbc567412d8f962d643e78977126e25bc62d8c8712da131c14583a1204a0ec4279914d025a155c3f7844d05a62b3a096d14d0f9e25bc46f861b23fe0b4c1f18a5d070a196c096861485171f2c5ac87cf12ee24dc4b68c23190e131c37b828b15fa2c0458585570cbe33e43ee880523fe0f7416e8ba31992370c1cc83e10282194423f89a2851700cc02484c70f962d643e78977126e25b466f8b931846141c8f2856305161ee43ee8f37229a44bc30e862102f62eac23d88730f3321c4948447b85ba2e8c28f8e7b001e067414d428b898e1f2c5ac86f70a0e0a2c05e831506360b7c3a88bfe85171f2c8f28b590f9e25b46248c231d0625bc6168c6b0ac6337c26385950a1211ec16482d323fe2e8c1458751019d0a2e14583e90532003c401865b09ee1dc45f283e0819f012401982d705aa21dc5be80cf088e11bc987447b809200cc3e7896d1892308c741896f185a31ac2b18cdf17263fdc807844b10e621545be88ef11f611ec7a786c50ed7037c77a46f78f962d643e78977126e321c4b6861b0aae141e3e7896f185a2f2422687b7229a359416e86f6889b1f3c4b78c5b089a1fac59a444d889a017458d444d809200cc3e7896d18462e4c7fb818312ee24dc2c7887311de25bc616900f1a62158c6358db70cbe1134283809b08f5155e6118afd16022c2c0bd865f0fba155a33ccd2d0519195e69687cb16b233645aa87cf1dda25bc62d8bec851b0c5c0e480371e460a3459587cb16b23c8c32b88350cf11c3e41a87611442131233cc67906d21f3c52e896d184620141ee8bcf158519e63a984328caf1f2c5ac8f231ee61bac3e7896d12ee321c6118937100a0fac5948b1f0aaf00cc14c8e8512c90a360e4802906d217ec06b921b051a0d7c68d83a1204a12242d2861b0ec610b47868a49158514862fd835e8943359457f442d9322316c9099022862f20fc67983170aae147466243178c0240941af842d03620da42ae8fe3062e195c16e925a885b10b4945414d87060e240a6892a885b0da43378673085a003a14dc3f320720a6c21d442d8c0206c473b8fe286bf0a3489b41c980520724534430d8fba148201bc037069600a40e4c72b0e4a2abc3198ab082ef20ac0d88e9b251100de0148037039229dc18685fb0bde29c4704835f02ee2a021afc2dd14d60b243f0861f1c7a29ec82f8dc10d9a1d4453e430d805200dc0e48a7714d224bc014828d14e20c344c88c5b02ee3a84540430d85ba29ac67c8a4914e6196c75241c98cf60b743e3802906d206c430081c9204a0f1418681251b0629d4318896a839307241af43178c0206c441f8fe31ca239dc21f8237092246340cc8696851b19ec3e380d71e09072618b867a806f00a401b8a71039217242ec8a7703623f8c01483690392172401b8a710b9e29cc2ec8a77046f15747288e771b79072601481c9150234b41af41c9839200a41468a69006e1284491899114ea00a45388237001210b43ee8a82885b00a453c842d0dca00245418de312fe19e42bb88188cf300cc53889a514e6382469c809b0cb6197c9458a76894300a462d8a7500122a0c3ee87eb046e29c2216c02920ba29e21afc02914e90c5e3008ef90aba394415e9244839300a414681c906d22ffc189428d83920da418981f7050b1d8c92d411789be045c27141c9805229a401b83b114d60b4c3b58029078e2a041d88a6b0fc240941d0836903921d5453e42378c36187c53b81fd836236420e4ca791b0e1b1c4c2905f120a15847048819118233dc252403780520da406b9137062e0a1450a8a74806710b450d89f7039200dc0fe803313de0d2c01489e6806707f416d803303922e746f28285142a281a0fec037068a07244fb842d143608dc50989eb069a0d244f389ef008a0b9c72f82211ae20d7c0fe4037806608dc50981c9006e280c5c1865b10c2283c25a842d14361e6450f828d12da308c50380091b32288c3ee88010ee224543eb40378942282c146896d19be10b450d85d3006d12860e48033094221f433c89e6851b0a344f3870f141621f60e480330be627dc11b8a13058a20fc2ae8039171606a476587659f861afa387c28d13ce10b450d870f0f9d0a360e4842d14361cac50788610eca330c1468f6714150a360e489f7006617cc7de922a839310b450d89fb046e284c4fb8033039227ac028887c83931e6450f89f7046e284c14689e70392225c11b8a13085a))) (q (q (ReplayFast.packedGroup 6 0x40472c83db016a006409f80850ae2457c5718277083e0f740cc91871aae2e3c30d8ae501261fac4c28c870f9e04b45b4914503b60b1a13bc0091cb2040405a81730ae207b45728ae322be452c0498ae722be452c3a4920715c21dc45448277228a1f3c4b78c5b15b626d410842778f8a3ad2049c9931322321c62d87cf0fd617248a2861b012504060d28100821b2d2c54c8349156504061fa813f09e2355c31b8be124d209dc2e280870ae218646eb83b3033610ec08681010b4113c62e283f51b9202d400c813f0ae20634310804f172a13c42d1859d078241a45f08277023210ea310c3f5027e414c31b827d17c117161fa80b5027e15c427c804f1f2a414c0eac25f17c102d609f81d524d20ba47ba80b5032a15c402a85c3819a02ea0eac0b505d215c40cc819724aa171402740b58ae20ba404380b5033204fc1cf85ff03aa1f222c5cd8716a10f6e2b8858b07b6170a2e2c13f07323dd4279921d17aa01a21edc751090e1b7400c858b027e021420f82dd1e9649a41e0c019010a15c4829826b009e168c7f884f1078205ac83483da8b87056c62b85fe8b1704fc0cc92690ae2162c2b88751230d162e0438f4b0b161b7405a45bd8afe050430b45b990520ff440b45b196be44921a3cf2914fe0d1c55a41ef83de34ba2bcc1ef18d915d63a88b208adb0c5c12e409b85aa0972019c0330135012602489d68aaf01247a3402380660124011452d806601246f943df806601241ef450d8066012466a42a180660a82283c04911c9139602480331701000e019804900051386019804913e908560198049042904be0248033025d096e019804904b50576024815c898700cc6bf44a180663d1223dc049006619aa23ac0490066356a226c033009226ca107c049041d111e0198d34885b00cc0248d88881300cc0248f5a87c301240198f6287a301242b643bf806601244a84389806621c21c2c03300923d321b8c03310a1001e019800686bf00cc42343238066212a18bc03310850c4e019804916f90b5e019804910ed0b56024803310e50b26019804910a90ad6019804910d90a6e02488528517012443740578092015a139c04910d509860248b9884bb0124433423780663d02102c04904090846024803310d107b656d837115ad072e6fa889083930f443f540ffa3920efa07ec72915f1033e8f38acc80cb1d3c29c84fa806f1b8c37280f4802b00dc00a8369007f06c42f782371fc500de01f8029002a440c067803707620f1466183a10dd617bc82f84b51dfe029435887c3146a32842168771171603bc2e2865b10023c3201fc01506d2072401f84ad039500fe1b481c9063603f403280150bde170c07f803f039719ec189403f88fe1384286803e83930194033802903921d8c0fd41c981fa0b7c0e54105834a03bc09240fd806e0054881802906d21f1c2bd8313062a07bc07e810482ef20a423a888e820b0714082905f096a4332082c5ef01de171425a905e81fb15ec0e287c3020a05dc07e8199087e10ec3d48ca120bd05de2048688820b16e42bc85ef021e326a07ec6932446417a032c01506d201943e3857b062607b492d4065806e00542f7806501fa07240bb81a50d26041478d417781fa00542f785c3039203f400a803700ca033c881864f0bde00a41b480ef0d263c6c29980ff09be0c6c108806902ee05c48178483240108461b4903c839303f47ed801481fb005401b80650bde00a41b484b5095a12c40e48211035601a42e080fd259607b418d421186d208420e4c3690d2616f40d28199024a10ec0698d7680cb0da4032868907fe07240d58069056a20a421e41c98d120ffc1b48829087d05de40581fa80cb17bc2df84c30962223a01bc0150bde033c004817700ca409412e82610aee440c0e4803706d209cc007829b02360a2c1648ea50b86196c06e82bd08760f741948d6111ae264c4bc88050aea1f3a145c36900ca409400a857700520294145828da10a01a2145d09120bd09ce2bb85ef0cfe16fa130c0ef0d06171212ec0150bde00a41b484b5095a084682f902f01964b2c0924065805200542bb8065014b17bc40c84b512fa170c37292ca80cb00a482f8065198501de024803311be0b4c2548a4907c614947fb81830a5a3d3403b80a7014a22fc4768a45071209cc7f44177819e00540bb8015096a06ac0148cc320bd05de0bb85770bde08442ac84e7020b04142e14211835615dc2f7910306d2409432c806904220c6c0f685c3020a360c9658f1109c908462bb85ef01fa170a0bbc1a50aee084412e8d99001e154c0bb425d85ba0ec41b483f3054a40e412e826504c23c7418a81410ab2043c6e8910684230b741d884ad0962003c1f982a5207209840a041778bde171408284e682a34b2c2e040cf9a5a0f1c00a910300521c3a062cf9914ed005601480cf00120a2c00a83c719e61c3a00ac0370392033c145800900520da417787cb02ee2d6437587cf002a0b5414683dd07fe10040078ac30066012428f87cb16b21f3c4bb893712da337c5c9868f098e0b4c78f83290402416c82288e10c16037c10888731212031402981510a450316024803310e621fc06284a08423081c1088a7a851b002416a83a1105225dc49b86eb0f962d6421f843d033a069415e800f0f1a205c32d8824802b20a4004836907620b7462883f7051a) (ReplayFast.packedGroup 6 0xb5418982b504ba1e044468d191f9e0392437c0b1164e2b645918bb512da308c0588b2716561fa47b98b931aa60b2c7fb85cf0bb2008c1ee8d4f163d21b63918aec90d702c459385db10d30054576418581c20ca40c28ee890cf1f3c4b687dd18ee346404d41ef86e60324090411f8db207bc08f48619716439a42acb8b21d907be4ac8795091a43c469781ef1a6643b43b8899b0db21d846618cfb02021f1c30d8fbd00b2058c42f801f073a2b446f88ace90a70ce462c42af8db212d42bd80f901ee120c40d846683df12340f780da848b1b7c1574123808a091464c821b001e0334091485192ee24dc387858f0a19212e6618de3044603540d5861b204e2aaa423c75b017a1ce2421c7dd130a1faa326c48f0c99209e8718dad06851e064e18aff0c4e09820efc7e91ee63bec413878103bd20963b087291641206673790fc902f1b7c36e8150902b209c15e87a51ac520461658bee8493092491b800e9017034c7378bea8fc30dcc5d647d79a121f4e3f9857a8e1f25dc49b896d1846344237fc3530ab615546c78d788bf31da44e245ed858a4a922a7c43b0f5e10fa1acc5e122310aee41f82c51d9102fe37f8d7300362b5437f85f9017e2b5c56f854f26c902fe15d801b15aa1bfc2fc8d4715be38a456d870f0fa634fc3ee82ef1ae629b405f923b1992036c2f68358817f169c00d8ad51a8e38a456f899118b61c8456e80bf0c36378a3e9ce290fba0bbc1be801f1cfa32ec4c88ef68dff3a241e4c01b17f22b5215dc83905750d663908adc8577006c1e44269a60609a204fc6e50dc6032c2524099834e03b4094401b81421bfc00d406f92c21a2200dc2bb0fa6160c037809f01320d6469f801f13c2006a15dc5830fa601bc04c8d3f013e38a430f8359003e255c15d935d03d91f4e9b08ada8f9702b43bd47a98e5a29b23ccc0990161006e04f8b9700351e5e226825c8f07324416a928e8ef74d84572454f8ade153a05fc5f9017d1a068cd903485470a8c340477989723db216fc2df1ad5107691286d908391bc60f6865b0f2e38a43788d3f0ff607b460193128de31fec791865b0de202623b5c8bb06251d3e06080c30ad91c3e32f8e290dff002405846db902a20443c689808d3b0da499646799eaa3c9c568452f819a4b2c093417d81aa05f20edc35b05ce088485f415f82be1f2c33c85d316b2076c297863b163d076e0ed87cb16b203540af86790ba614be3958cc31659076e3e5815f0cf2174c5ac8b610b921a742d2415f8f9619e42e98b5916c217240ed815f091201a436d8b1e89fb1f0c2cf415f8cf2174c2e48b610f962d6453b815f008a076c27e417d86e605f227ec5a501aa01a42ac84e888bb0d848e5833e83b719e42e98a77163e17245b087cb16b2057c03387570ae21a8c2978d1d09fa375c22e81da8a5f01145168f1b0a5e18420afc7cb0cf2174c5ac86ff0e1e2d8402285c902be1bdc073415f8cf2174c3878b61270a057a3a4c71d165d1c3e33c85d315b51bfe8298b1e8d3b12343958b2c8cf31f2c5ac8b610b9219e20c4c04506da1a740c446798cf22c4c7b2867916261bfc38e8b148dff011437b80e715ad1bde259855309cd19e6836854f891a073478c427f81da2dda124c04506c2153c0348a2d0902092410c91cb1bbd0926123827f0491153e244854f09d119ae32d8f2115fe3e7455545f18e3a2c82137ca7501623cbc593423b81623ce20efcdd91ee502c611d866b016229d4590872d1a4e2bb2058c0b1163e19ac53a823b16421cb42f840b195b201bc57f89290cd629d411d8e0080df1f2c03780b1161e172c34c85830d1e2ca45e086eb1c52077c555823b16422b64150826f1ce61aaa058cad90cd608ec83d80b083bf08ec590866b14ea077c7d2466b8cd637e211dc23b0cd720ec56c4657893202320e8c6df0db207422f8c9bd15d908ee32b8b230fa617c411d465797222bb43938df914e9194604480850b75048e0d38e250245193e6508b8317fa1e244174621833237a208ac90104b902fe2468c7d017e3e5c08a85a48b8b03441a141578ade055a0e8c6dd239607422d0c2db1bc916761b690f28937035c24d8e3489e3035c6e6835709373f2406d425981121f2412c92ea88cb168c2479024881f035c1b685fb008a4aec8288126881b1f1c19643db81ae0db40fa880c87a3036c1e0c21b0f050cce068833301750d8e2b780d706ae179424d4311862244fa163c40d081d09de6808b8b074a003a096c0d502e104062fd85a481c72a2c52a8abc816b0d2416587790ef626144bf8d61190e308c3e78d530e0a1bfc2e982d70fea241444580a701c9024e0ac83d0809f15c4042813f016a0064027809305ba107c0cc861908ca1f22049c04f016a006409f80930c72355c5ca87690781024e0278101016a00641ed813f010a15c4004809301c6196c0cc90e3083e1f1413b812d1322316c1638b950b390b1e8a5861b0fd62b92096c0091c52452c903874906c604b213bc5fd012504b61158c4681c7021409f804f0126038c0808e5907b602d400c85711aae18645c7861b08ca38cc572800922961fac4bf8c2303da0024714920706c63f72071c5711b322e3c6174093809e04fc042857101263664071404f816a15c46c084f9009e414c12f82891fe1024e05a8019027e021404982e3080a107a049c0092296)) (q (ReplayFast.packedGroup 6 0x2c3c836820118f20f543e4447581622c9c5958771183a12a221ec6fd0e6a1f741fe8ac308531dfc748426780ca10ac374801905ca3a1c11380dd06760d1423a8b29087a2b0c7488267085111d60588b27003a32142b0906d10be36ea21ec34501622c9c3e7896f1cfa0d5c548442b803a2c7c0588b270bba057c5c18aec87fb0b4c1f1827f01622c9c00e8b1f14ba1f3c332896d18462e4c0c7cff708e9019600e868d16561ba400c818f0d26150429e922300ca36ac10d82a2831f15bc32d80b1164e007458f8193032e48747438bfd15862aac57685dd0e522c843488a91031e2972037c06f1586319456c406f81622c9c00e842b00de057c21e8b2904fe1f3c4b78e7d15222b6416d83fd1ae209ba21ecad907fa10c640f8c6088571e1c2dc8ad88853445485a43ff8fa633ba1b5caff111a29d200ec01d15b10cd61aa8c1a853f1cbc53a423b81622c9c38e8729164643ac576418f81622c9c1a4834d1556063c53a41df86ba0b8c72d418f84421e1200ec01d107e1e8c19a8b29053e186c0c7823b0d79063e00e818f16561e3c248418f803a0cd4594829f0c36077c13f883f01622c9c11d818e866b1e8c3d2883f0ece32dc61a8649035e110435e82bb855a06642a0800e853f077c13f801d0f461e9441f80b1164e1fac4c28c870f9e172411d86c109de1afc02c8fc30992110211dc01d01622c9c0d781a919862e2c2ce410785963fda00ec23b10e2007419a823b057629d414f8b2903be09fc41f80b1164e0dac54889c31986051c0d78441102a2cac3978725111a2bb45918aff0db232840838b0f0b9e209c68c8e8f12de25b41d6836598b6254c6118cdf189209741308de31a721134189880110060a4408a423b84762c8219ac3650aba2bb400e80b1164e1cbc19a4365853e2ca413f883f01622c9c1b58a9100b208ec5908cc3035e0ed43608ac30b92182211dc01d04760cd66a78a74853f3ed4218883f003a02c45938cb7035e11041628f3a822b1cf419a86d30a06149c08a84ec803b02c4593836b15220a7c00e834d165229d441b84310bd90a7e1ee836b15221a640588b2706ca2cac1ff8b291ee60a7c2aa855d1b1e0ddc5768aab1586399473e88cf12de26446a98ff70f9e1754011429f907e0a7c3d943ff853e20dc3d980b1164e15744128aec86ef0fcc5f14365853e10041ff800f105615543d9429f853e02c459382c50aba08261048a74853f0a7c1ee836b15220b1453a83650cb61244595837707e22b0c33c823b16421d843e68b2886ef0d9414f8491033236f434b8b0f0cb60b1453a83dd01622c9c8c68f2f165640747b98805184a209a1b2c2c514ea10a4212842b01622c9c1b58a910d7e1af42e483650c362ca41bb8b2b1b7e3e421bbc3dd01622c9c2dc83f715562b0c7328e7d119e0ddc5dc872b04022c8c8768b2086d702c4593843d14ea0dac7cd437787ba0fdc1bb436b86d61e6c5954581907e15542ad800f204a426c1ff82bd0d5d10f61b58b2b087a1e6c591443d907e0dac59585810fb50dae1b58aab0dfe0d4c41f80b1164e10f453a872f0e4a1cac5768b2316421b643b1866710c20fec6bc443d81622c9c162887d0e622c8c34385f086d721dc13f80b1164e0c7421e8993190e1f3c4358aff111a0dac53a488d81622c9c39787250e562bb4591811f164110f618e883f10ee077c4478771100612a41ee8ac307622234162836708792236058888d164d223e18e80b1164e21f4162888d94ea1cbc434487d907e145c8128ef88f3720ac6ea8ae9260a1e6c007487799e62ca2437c23b14e9103e3438a7484df103c137459d8be22c8a1b5c0d706d61f1c84e83c30b3920760d885f70c82239c81292a70a4228722bac72915d909fe0588b2704fe29d4797827f15b20074207ca75016221bc593427f803a0d1413f8b2103ea2b6440c881c84ff00740588b270e522bb40148ad8849300a40c4c5fb0312103a00ec0b1164e2a441a6834914ea00745558ad90aea05f62fd817d04fe17ec124427f834a09fa2bac0b115562b645938aed0fb615d459147db816221b459345758e521f6c590440b87ba353a00ec0b1164e0d24555834d14ea2b6400e80b1164e2fcc5918723176e2bb200ecaff01622c9c1a48aab069a29d456c8b0f0d1e102c58f85751646220c5618e7d07162644361801d19564d7c595440b81622c9c1a48aab069a29d456c8345081521ce1628b748aeb1a3c5878aff01622c9c1a48aab069a29d456c87e9163e1bac2ba8b250d621b34439898513261fbc9b683a116560b144148d208aeb02c4593871d0ae921ce6c2890505e6400a119c1f5103222cc119482781622c9c53a8827069a2b64548886f8e5e1c9457686331645209e0588b270f9e246c2ea8aff0e4a2bb408f8b228f1b1e3434c87811d2a13d23c6c1bd15b11e0620382e30f1a329c1208193104d077e0ef8a0085ef25bc73e8ac30b060e8456c83f105ee3d7460642f795b225bc73e8ac301622c9c7e789d10fd23dcc0588b27165625bc62d85ab185a25b44e18b0f020e442468c8daf04e60bdc453844b0da20c8a294cb2312de316c595886f133214a410080b1164e1c9453a8ad90e4609ec5764529938602c45938b2b0fd23dcc4b68c2317260b2c7fb8d5312de316c2d5897512961fd43c08cbd0a521c746448b2110e31d4459247818b06) (ReplayFast.packedGroup 6 0x2bb2084c605164a02c4593805b1522024459182450f9e25b45c98c2312de237c595801d07ba200c3b8877706260b5c44988b1029a12f47b68b210d8e073455583f11b6604220e6c96d172625bc1658d7b11da0374665414d87ba02440588b2700b62a4400e8d8f06ee2aac6e78ac31af60c9c021814d046234da0c7c81f201632945ec41778cb60244591801d02ee09bc79141778cb60244591805b152200741378b2b031e05dc5558ac3039a010a137c81f173d063e02d8a9105960244591873501622c9c32d82450f9e25b45c98c23003a2c7c595814b0cca2b0c79383e3031d091600e8b1f01622c9c2ec842b15fd0736370822118f2363c6b8800d01a203e485a90c882ef0244591801d163e3c8432d83b702962aac1f882e31d5615ec5d7414b876e024459180b1164e016c548814b039a12f425d8176839b3aac2bd83490dc216fc2e385c901ba1f3c4b68b930ffa1fd20bbceab05d20e641cb813b04ca39aa0a5c6e106ee1e4c25e8710816b1da441a83b7098a21143a98d17247e117a048c0b1164e17c47b5805b1522007458f80b1164e1fa413f80b5158602441668e7d074e05d44b78aff036a052c2e485dd02be1c7430d8aed0ade211c59040b581622c9c2f881770162091457f80b5029625b46118b27039a21b20e7c2950a190736595801d091a1d441498b251e463aba0a5c0b1003a2c7c59381b50bba057c2e9871d15da0d6459040b582ee091457f80b1003a2c7c593861b016a196c791885f029606d42e485dd0e3a17045768b2102b61c54965414b82ee186c3f48f7316f502d63f481771ee62cac1228aff06fa007402d8a91163e02d455583f105c6052c4b68c23100a073414c8850839b00740588b2713a2057a0a5c0b1003a2c9c0da814b02bd02d63f48f73016a15bc058801d04fe2c7c5938e3f0b9217745768b7b039e1c74590848d039902d63f48f73165602c400e827f164e2c7c5878db1016a1faa0bbc0b1003a09fc593817702be1f3c4b78c5b04de1edc490826f0ac202c4593824515fe1c8c0588b2715da17ec45185f084df016c548826f059602c400e8b2704fe05dc0af87cf12de26746958b2484df05dc414801d15561f640de84f50e6a1e02122c0b1003a09fc3f48b2700b62a4458f89c30bb2388c30f896f12da25dc6168c5b118a398466f8937048a0b9413787b71ee61ac43ef85930fb205dc1fb87a706022c3c32d83030c1626841d6855684df0b940588b27003a2c7c02d8a9104fe388c4b78c2d0c3e316c12285d90b061bf44e187ef075a09bc34781770a520bdc55542e581622c9c13f801d163e388c4bb893712de316c616861f0bb21fa43f587b71ee61ac42c883f70f4e196c4f4426f985a23b42c986d10d9e1d3a122c7b91cd21fba02dc05b0489099e1f48d5e80b7099c592877f00b6499c4148b67210e39aa02dc267164a09bc555834b16522cac37e82e51ee60ff456182dd0dc202c4593827f0f9e25bc62d801d1bc61bac02d8a0c84df09141338b25172e09ba133c26706970d2c12283c701622c9c04a840f9f6e29d2133c24501622c9c00e826702be2c3c39a8b1f16521ac413f87cf12da308c1a5806f165632a41ee90ad04dd0f561d48e8e82ef20a40bb86890f1e3fd20bbc829202205da133c267063a0d2e0588b27002a2bb4397872914ea2c84196c675221e07d440542e5803a2c7c0588b270bba21a2157c4b515d9061e0c3844084cf2aac13382af048a0d4c25e84bb044e08a4855803b1b150abe1228267155602c45938da9044208a42bd8a750e5e1cac5768b2110c20abc4438c4c84cf2aac16d81d32196363c12284bd0b0909160588b2716461c74392840f1641074e1a982db067500c61ee80b1164e0d0c0068c4d05c629d45488031158506d60588b2704fe1f3a032cad903a6019432d8829012e1b6c591406583a602c4593801d0ade057c0328b2904fe1f3c4b7805b0d6241b42b08b25036a2c7c4e18245152239f456182670f1a2aaa133c7cf12da337c2d78c871d0a25dc49b8b9312de316c30580df05960dbc781835f04b622747bb424581622c9c3e3832d01ae0da453a8fc91e5d074e0588b27003a15bc0af8065165209fc3e7896d19be308c4b78c5b00b61ac483685610f862c9458f89c31656217c6d8936d1a722b642d6877104222c8c24c8a910e363b1c0e283a10d39073e13f801d163e02c459387cf0b92177438e8aed1e322c82032cd5515b1016e02d8b2301622c9c446871d0b5229d41228b2080b701943c886e9039e074c02d8be520fe1c4a02dc0650f221ba400c853700b613ea0e9c0650f221ba438841cf8f221ba45d781cf03a6324c1ea40658dfa1ba439a85830032007458f80b1164e2cac03283dd04ce2ca47b9827f05ca1f3c4b68c23100a217c7218ac307fa19aa133c0650dd2099c172ce8d0855099e03283dd01622c9c00e8b1f16561ba400c82670f9e25b46118b9319be0b94555834b1c862b0c23a849086971584836885f0b5a32a440384990f7233fa172c019190a1584836885f0b5a201c24c87711b55099e1a2826715560b941138c5884cf02c41a58b2680cb2cac0588b2700ca10ac1338aab087a2ca4214834b86960d2456c8a7515220f1c0f4869c88532cac032842b04ce2aac058842915862c9c23a87cf12da124600e8b1f0dd2308c5c98cf90e1a))))) (q (q (q (ReplayFast.packedGroup 6 0x4ec77241498012003209dc0b50e8a04667c9800c821702d4045810b0e8e0e6c14480591a761214034816b0c55042e174874d1c8503e62b785e3016a022c3a38e6307363b940318ead0ca502d60458e91016a0034132825f009e4204829800f0a723f2c2de8395127102d60458e91001a02d43e28d7505d102d65d28141073d022e0458393016a2e94063c141001902d602a80478ae2011a045c00d0ae2015404580b18ae20ddc67884f70c6e414c30c906904be0aec1ce87c52621022e2b88055009e00240598419011602d430b84f9016102d682992a300b23252059c1490f3102c606d85fd1c55025e0638308812334fc56640779c522d4a039c2610bd100360068ad880cb03c41718e450b8e12ec8678f8b06863a1c08c833302762192000cc8105a601dc000838480b71b7c36c8e6f23960d5c340404780ca036a003c00710f500c64f48478803b0b44191400d81222c8c018800d012e2caa006c00d1652011c77d8b2500b62a44058801d164e09fc0488b23006209143e7896f1cfa2b0c4b68b9318461fec03987770532041c76b8f2315560f744418a750e562c8436c8277131e03e474385fe80e7007458f80b1001a2ca4593827f01222c8c01882450f9e25bc62d805b1522011c77d8ee113862c94956899900ae243c1308e7d158625dc49b896d184601bc03986651db605e455586a511060a7c2a6406f8212198c189404780b62a440068b2901620074593827f01222c8c01882450f9e25bc73e8ac312ee24dc4b68c2318b62c7c4e18735008e2cac7b98ee101663b1c1d6828b12b602d41df8091164600c402d8a91001a2ca4058801d164e09fc12287cf12de39f456180470ea201bc59040b58cca1df4400406f9ee62cac4b68c23053201bc79140b381222c8c018805b1522003459480b1003a2c9c13f82450f9e25bc73e8ac3008e3dcc62d8b1f0c461faa023c3f7220100c6058801d001a2ca413f80911646016c5488b27016600c4595868b02be011a018c01d0ff61a340068f590166065c0b9865b01622ca413f80911646016c5488b1f164e270c05a8b25021206d4711803106d504264b7896d18b6308c1088800816b1d4459080b3010e02c40488b23164e1cac3948a7501ce2bb2059c0b101222c8c59380b3016a053459040b5803a02d4349809116461b640ff40b581222c8c05980b1164e1a243ce80b5222e328c10440b581222c8c05986890f3a02c45938b210e5629d410f823a816702c400e800d165209fc0488b23164e016c548815f0d1a011e3e7896f1cfa31945614031803a2c7c0588b270b9217741578b70801b1d840488b23001a00c4587804701622c9c00e8b21106a02cc3498f3b058a231a059c835001a06640c689ab10dd01be77f8574808f402c3444031801a0244591801d0b4e1a3440f803107ba3182018c0b1164e016c548801d163e174c0488b23001a169c346806f15560d243e7896d172625bc16589c31af60c9c07080df040200c41038203008e0fdc20085bb0a3e14f4911831314821b0c1af8c3f1e69011e00e8091164600342d384310d1900c60488b23003a00342d3868d00de016c5488aab01622c9c58f85d306921f3c4b68b931af6037c07082cb064e337c4b788df118a207c4e18a7506e600c44098ceb194e2c940d2804707420edc0db8ac3187e02cc10a403181222c8c00e85a70d1a01bc55580b1164e016c5488b1f0ba60d243e7896d17260b2c193820108020aec70c85ba801b04240488b2301622c9c02d8a91003a2c7c122818f1656042c58780b502960d3453a888304423c9c018800d0472363c590905b0ae900361108d71001a2e1c06e8656806305dc4c98ce501222c8c11083dd006235c406e8ec3170d05de0488b2311063c9c00e8b1f01622c9c5ee8ca90ee20f744b38d7116420b9c2ba414b816a0c740858b0f01222c8c0c78b2b048a04240588b2700b62a4400e8b1f0f9e25b46118cdf02961ee43df82cd19520a6469c8c770a19052e0a58d5515fd052e0588b2701222c8c12287cf12da308c0858b0f031e2cac0848cd309321d4c5928605201e200436387711eda2c8205ac10b161e0244591818f1656091408480b1164e016c548801d163e2aac165834914ba1f3c561896d18462e4c6aa80b515fe0f741fa8cd319520c9c5c584990866080421c40b581222c8c0c78b2b048a00740588b2700b62a441a4810914ba02d4561410b81222c8c0c78b2b048a04240588b27003a06ec3e7896d1846042c5558a5d1586052c592828107ba02d66aa80b4821702c459380911646063c5958109081e02c45938091164609140dd87cf12da308c441835b04423c9c402817707ba00c408589f882130244591801d0cb6063c791810903770244591805b152202c4593834506920d345558a75044203c460f90dd0af642dc2e3417781222c8c1ad8221188104266aa805b01222c8c32d801d031e3c8c58f8b2b0cc619940bb8b250c0a04240e68b2103762aac407801f016a2b0a0ddcaff01622c9c02d8a9101222c8c32d82450f9e25b45c98c2312de2314616801d163e198c33289c305963fdc18982d7111606ec3dd86d50da64ddc216835f018233f413a83048377016c54882cb15fe254c00e8b1f0cca197c4e189a711da111c07283290fea1ffc0dd41cd81622c9c0488b23029b1cac53a87290c06) (q (ReplayFast.packedGroup 6 0x154c9b8804503d6472c255816484270b9c84182130b6d0ab66cc800c8547186400642939e5609141a280ed05262b7c110829f972e317484183410f8e06440cc8b8f00190a4e0a482451e560d14573872315a60a4c2fd8ad526e203b42d381ed15b6158c14f899319ca3e8456980bf05250a7e56d936d0eb22b82149c29301424dc2149d237008a02642ae8e9f1066003c29e876121761adc3a98d44851732ac13fc7c5082109d624685fb0f2a09be5088cc284b71f1437282290dc6096a07bc6dd0dbe03da134c7e51009096e07b834284b3002455b92430fd502be05780ba802f4b2c00b4257949239f44c8401b80364012086c01b0219091600d915e8483006c1a3423f803616c211dc01b0b15033e00d80ce8093006c02441bf803606fa0d1c01b034500be00d802e8473006c5d0422d80362d7210ac01b1c8d082600d91a8840f006c8a24203803645020eac01b1431073600d8fc0838f006c6a841c18036181a0ddc01b14fd06de00d8b32836b006c57141a180362d2a0c7c01b1569063600d8840830f006c5a8417780362bda0b4c01b1631058e00d8b58829f006c584414d80362a6a0a5c01b1689051600d8b3c828328f41fc896882531ca4552411b84d21c42057c0af0f9102c636486cb04b5004e02286011f0d002600986b10012452a00bc0c90175004e006800902361374004801700261f7403b857d09f205a430b40178036002408d82e9002e32541cc839d1852097c2bf8bbf234a414c0a0800f18d22d640588128828315fc0cc81950c324a8405d40b18012046c1748017185215fc5df87dd1da1005e004814515ca02c4004811b076641a42798be50b7a050400b40b18e8a002408d80b10c3218542bf8059185102c6004811b05d202c42a08cb10afe16f430d91a520a60aec1cf82651b32090405d814d028b1f7477340b184be0a241ce40138012046c27c857d1856185c058814100264a8a0a0c01b16a246948298b350bb22c2a009c54104be0a241cd8ff1055a004a094c009023602c41748ee5023605bc0b182a51852050400740b18012046c26e801915ca005e004811b002e05140588128828b15fc678861706ee13cc27c82e9255504a65858009023604a40a2814106ed051600d800902360ba406e857f16a22e241cf92ab153a099428886190cb636648e58b1b156e0d2477441298012046c615814f032e0ddc0c68012802f002408d814b0162005c0a240b1a0a602c431b81d4802f006c05e861b0012046c3db8b511616005c2c98d6518d230b41bb896f171204a20a2c57f0012046c0a2814b0c362c2c004811b1856053c1bb8177031a36640c38b1a831b099428e8be0830f006c5a882dd05c60ba454e8ab718560d2432d8cd31872126447541778296002408d814f06ee241a0a7c0090281005e004811b02da0534615801717120ddc3379340829b006c5858b51163602f48018c2d12de4bcc3db8d65019604a600d8b51153a3e441a480e902522ada0a5c57f0012046c30b84f309f20ba45df906915c9051617480ba82832d5489c8f730afe13dc30c853d0ea22cfc00d8b511c5a4752094c01b16a22e5c5a387511e2d042e00d8ae30e4a29b491b804507ba18042f785fb0b9228a40858abb080e2b9c2a98adb03da2b5c56a812909321c0c271880708d2264c6c2876116b504a657385350ea220b2085d23706fa052420b40bf8bde2b5c2fd8ad50ac6180456d81ed06c2013c56f82331512021c05f83dd058e10145738abb0fca14d438187011ee102fe30085ef15ae17ec56a8361009e2b7c1198a89015b158c56d833d05c61d4455d8ae10ec21b341c58ae48143011402787d7246e028405f8219015a0ac40948f43010e06847c385590cc102b607680ac817f011412383410f0a07ac056ca291d26472a050d237008a4c3451482b10aa628b419c84e708aa091c0f591ca809f088417386d91ab9006e085800d014233b40048e29017e02b43bd801b151a028460080a1009e34fc1ba8042814305240278d3f0216028400f80ad07921dea05fcbf90142052405f810b829e042a09dc6390019027e3e2809e817f013c6ca40b3932614b471b404f815a1dec02781c10165013e09d804f017e1f2a09dc0ad0ef6006c027813b12ae300c54b8a8d14ce24a48f7413b815a1dec00d8a891a822b52085cd25001903e60e3822c816b1dac12b40b38036311202ac63b0019013e027800d021603e43cc85710839013e3cc800d0a1602cc3cc80f902760514027857100aa1b8c35a881b0dea2b743d48ad280ab02cc07c814502161e646fb87d1009e015405a8571244a052c0078b8b015a0ba40a08c951b42383466888cd1d72407c709414b811209643e286e30282260a0a2c799009e2e2c2b8922501f202cc494883b028a1ecc6b3853108f905163cc8c01009e15c407c80b3057a0b0c212842f181e25748298dc50b0902d663280b4827720e43cc410b9a821e6207ccbf90f3102d63c38e39104248b4646830f216228143d9853d047e1c6202ac0550f31022e15190e90735015602380550116031c085408b82162e941c8839501f202d43b8808b02763ab428e875d00d20a0c0a681770296118441e8187028905de0a5846115b10536045810b174a0e5409d8ead0eba147407c80b50ee2166c0a5933b0019052e3bd861b0de219546f88c668277) (ReplayFast.packedGroup 6 0x385212cc699156e212c12c42238eee1dd45428dcf1542088c1d388e321c225fc7f0873702fe229c18980a9109112fe1a282450482009c10187fb0aa615c434c8cc30ec61dc42ba8751021a1dcc55886d90eee1dd40d58147156e00241d0842302d605841da87ed154226144bf898919ca308c49b8ed907120b5c44584bf1a023db488b88af001e04942da819a897f009c163818f0ae2177434c82f7097e1a942678b568aeb0b1415b87e11ace0ed48c64571831e154c55b80090482080c12282c5150a0d145568ea7036220fc5ba876307ba41a402c8dcf154239f44c882691dae196c35d809d0bd61d447e6822311c604344c285598e6e24122a9c76104050f0608d83c1133e10a42988490886b0e8421a8db90fdd15362f58a588407009c16392c5031d009e1208045048a0d14162827b049607142ac8cc30df206ac101854f0fc24cf43d6802701cd080e2a682410ab209d41a282450ec209644c28ce5198606ac55b82b104f60114162824b038a154c0b583b51dbe3afc55085ef01ba080c17b84bf0b5d15661228241068a01141628b79008a42ea2a9caad008a063c2e4815f0bb22a9c621852e8a9b090412283d725163a7c310827a869b0bbc1a680e88a83172442684f8862f128c18b453fa42a464419e4539818e120a29bc65b092109de36c82768a6b04cc0cd4531886610e403444e789ce14fc7c3452d83522e2a294c45f08ba003a293c55508ba1af228fc3e905a9142e812855b24b1141e39381768a0b06440564503907e17b227dc7631e4a441227cc6a9240a3e721cac357205e0e5227bc2a30906144414b44f585d2003c1c682a7073d13ce4be898f08c209da0f7c1ab03dd13be1b98bd087eb0fd47174049a69a012208bc1bb0296063c105801b03421f8c6478c0513260d14120894907620b7464485791b4e0c5439384990196045c0bb447582964db44c887271cfa06ec343814c816b0a4405a446388ea118a272c0c701750e7e063839e89c710946e5446581ae1192231c46300d103e61bd82a501f1094639681ba841b06dc2eb80a502ed070e363825103ba08340e144e18e4206ea26ec0dd01e2137226fc4450f9113761598168899311fc0bb44c58e3e05da255c6e5235d122e17181b7034205a49b6814b1c661b9437180c7083e1944241447f8e3e052a222c6e50dc60b6c1ab91cb2106027a19cc3391985100e06f835e87af353c12043cf86e611140b581248663218c42a411788fe156408b409f8db2027a027c2db04c60cfc19d905b0662065436c86e319ee003c67183150806013c143c76707ad098e37282271ab9013e1aa8b97009e40f4034876f079e0252091ce9f0966157413182c1050e048a1ffc21f0b090aa603e82a90ae5059605082451e56059456b8337887a0ffa0b2c0a11e56059456f83450b4e0cdc56980451d3e18042ae8f8709563bf485d8601008a13a4252806909164dc2252c1ad08721ae219bc16513f90bae2fb804705d50c366de83fe81631eec058416f8cbe0c32036c7e500d902967a980a480c7018c0b7433186620cda1c7c6e3071d08be117824889430d5c2cc43918f8a0e4202dc6dd00b5003630b800c8923184400644838c26003223ed1d9001904de09b800c88f318dc00644758c7e0032099c133001904e609c800c827f04fc00644638c7a0032230c6830019117e339800c88bb19bc006443d8cda003221cc635001910ce318800c886318bc006442f89ee0032216c67f001910ae27c800c885315fc00644258aee003220ec7e900123b8220cc7e900121fba058c7bd016104be166812e87bf1f9c1ef44178fba141a059c7df0165041e1a48106826b1d4409a44118f6a3c0a207c7dd0a59101e0448830845b08b49874401987e481a1eac7df07a9029630180a487fb20fc75943f9846618ca0b7c16f08bd0f463f284e4879300245f642eb90660baa1e3c5cb1751005e2bd8016876f14144784337866e214a010c0210e9d0e6e068845c871f1f0c1c7422f8c0208ba1cac35712e50e4e30084de804b009427043918db212921bac0250941016e33d805a83bf363c0ef436b86d220721acc56f07a10d2e37190c883af02140eb434786a6362a1a1c3550cb90d0602c8bc4867317ec322433386ce19da187c06723ed08ce1b6823286131e1c8764305935a2172180c6e516e5068e0a481a2817302e40db42f788c605a202fc05f03690446088809085cb4bcc0c342c7a4ea05da15dd1b302890ac6939814e855f49fc048429fa2d601da149d1bf0121091e8118186843b3c3403b42139e1e06ea074c0e9037507ae635885c817f01143008099017d05961a282451e5608840b280ed053d05961a282451e56042e5c5828a817f08840228212814309147958a8901422b7c1108345172e0a2c5f9878717162b5c0f68ae7105a1e1414981eb15c902860508c70815b185400640a19e5609140b2821d043202840768647239612ac022855309c6120c9b840a181422a247958245068a021c02282b10bf62b543eb8ad70e3a2b7408580ac814305947958245043a215c7958245068a1c7456e80bf014107ae1ee8405048d05965448f2b048a1f5c0f68ad7068a48dc0b2834107ba07ac163800f15ce0a4c202800915ca091e3e68aba83d70d141228f2b02ca0d0402280870562042c9b84165a46e011412380ed0c8e))) (q (ReplayFast.packedGroup 6 0x200c0bdc3e907d60efa066c6f30e3e07640a5824301d6086c10f84bb21560334082411d836e05dc165885d068a05a411f82070166250447f8ce5120a1bcc440856b02f5016607d81b7012e0914120812d030e0d1402682c5015205dc013814d0596217400482bb0b920164414829f00ce053c2f28169047e047408681bf016624144a088ff0ad215ac379817b83b20bec0ee824b1fc20d7c02083e907d61524189411d868a1d5477281ab04b2088a033c61f1d4226144a08d850b22165c3dd82ff0de5016607d8245048204b40c382c5004e0d1403381490eaa3b9414f81ab0fc2058412c83a100b23f8432d8551047d019e1228241025a0d1402682c502f626ac15b811d00ce2de20bdc04d037e04342e480fb036e025c1228241025a061c0a6885d0576009c1ee817b029e17940b4823f02920a7c0598fe112820bec379417b8c3e40dc4c289411b0a1bcc17f859681f70914120812d068a0b1441f81b11a9e2dd415f805901f60f640b8c52706ed03ee1a282450482013415d814d012e0b14054812d1a9e2dd441f82bf01f6172402c81b1030e05dc7d483b50316024473e88fd02e21af42a28b790e3e01040a584d50dc23aea0b8c6ad0f6503ee1628b7500b220fc15f8d4f03623e2477886c100d206642aa83cf10c6090c826843d01f5025e1a28241009a091416280a908d200bc04b883f03622dd42fb82bf0c8201644db8068812f05241a282450482013416280a9005e05dc15d80970bca15bc234871f02960e3c52882ad02db03ac45785c0812f0a7c1a2824504820134013814d058a02a404b81b702ee0aec239812d030e21740048169047e05b449a89331262339462d8c2302f63c0c20e8ca90532098418f8313093a16ca0b6c23f068a0914120804d058a02a404b81b702ee05b40ce84d10d4905b6122804d057609040968009029a0d1416280a902ee061c0db8097004e0b2c14f823f02da13340b4846b08e621742a783dd1fc232a404683ad075e264c11180e101be09cc12e8ee50aae0c8c0868d9703860b520b6c23f02d20a7c1a282450482013401382c50152025c0bb812d030e0e847638fe1130a0c7c67284cd0b6504b61628cb7106a0bda04bc04d068a090412282c5012e02a6022908b16f1025e2698176810704e4614817108520324215800c809b1d440bf8241004e025c1a48149153e080c12283450d663a2c162876119862a740d580a9009a04b421d83d703ca0e840b58a87024a0f8c7f08083115e03aa096c1ab01ce0cc40ca8191033204940b683cb090501361a282450482009c1018097069205240bf86b3153e3a2c3b08a9d01520ac466181ab028e039c3b1810d0eee1dd4096800f02e60e2402682c70562176c120802706920914162834508760f5c1d08a930382187c0d2865b1bc1013607390fb0db21d8c6618761058a1dc41bb81950332373c54383c716ea070444a88a121da013411e81ee878f0f7454e877102922a7c1d084231d8e15d44c2897f0bd6237454783830ac61562096c0970482009c1a4814902fe2a7c7458771222d02a666181ab0ec22a740738763058a052454f80a906b2035454983c70bca2a3c25f899118b61fb402a83a10b46153c09691670266368a1e3ccc301aa039c1ac81ab024a31cc508854f0df206544318bd082ff09040bf82b1078e09d416343c78ea205fc1588027012e0d241018241048a0d1466180d5098e0f1c1ac80550b461be46eb848717a2086c09b800c82ff1d440138097069209040a48245068a1acc0bf8097004e0d240a48a9f068a09141ee83e3150e079666181ab076a153a0bfc149153e0b143b08a9d1dae3dec4c8861f18b62a4c3f683a116e9025e10186ed004e09041228345029a0b2c0a4829f058a1d8466187630ea200240c381ab04b2025c08640a986b23b3204bc14710ba08c42b88377012239f41d38a5521c2238c4c88fe1130a05fc127825504a639046408e9705aa0c4c39b887f115224140f284470152025a2b8c1ab058a10ec2218d4f07420ed43d08ec71fc202444bf865b047e238c61181a5049a39040078fff0035154e09984828aa3109424145359a0e12420d2c1a51c5e03bc144931f033501ee022807a857f0afc14492a4882b01142a886011dbe3c6c76a43cb882a10a217bc3cb0fc1080e1208245068a0b143b08cc30ec61d440a4820305ee0ff40db42f7848209141628027068a0d241fe8a9284070a7c0868009048209141628089004e0bdc1a48a9d0a6a080c28a83c7058d14d612281ab053e02240438027068a2a3c25f899118b6378c3f68ea10c360e84158812d087604e420d44bf995233e41ee8a8720d210ea1e3c723152d0bde0048345029a061c0d58259044610b4101814b0036323c3668f7b1322253c30d8e7d09d602b409c809084b30f741f1843b20d20242111c699047e05a44028fe113220e8417e83a718b60f1c0488de3029e04e430d812c804f009c2fa42038db23402013c571031e154c55b82410406009c1638245198606ac12c897f18461c8c55886d90aee0bdc6808a51001e03bc1118ed707ba0ab429a42238406063c2a98ab7004e0b1c122872315621b64120857705ee34043a8810d198606ac0a38009058a0d1425f843b07ba0ddc1114577848a080c2a9857104b225fc6118cc303562adc0048241058a0d1471b8ca9097e) (q (ReplayFast.packedGroup 6 0xbec4e58b3b16822c4c2b18d190f9e3a3c4b7896d075a0ebc1b242fb897e12cc07f84d700123a3c1d0850305f5135e0048361044210ec0858e8f0f0a101490644b389a63a7c25980e709560bea269c0090f9e25bc62d87eb0c3607f491044bf80ca0f5c58d88cb097d1346013843b069912fe0328b3f090203f40048065070e2adc255c361017d1206032824687af0f5c2e785db09022a3a1ebc3d7152a1f3c3958729068a299c54580bf004d0f5e0328009153a25bc62d83d70fd62a2c30d81fd151112765cb8250892700241658c5b118a269c4768995005a15942b64485884e2b52240c2eb151511ae5cb80fe88c7019407e43d78e522a521dac3b507ad116e4b78e7d157e109c26c4441907e1dfc2ae8e990eaa1d5c15e80690a6206bc6108527057d10ee41f82c506b610340854433907e0b1411081db06b600e4206870b0b0900260328008881f1c84396814b0c9e05da1f5c65f19a6246c24c896d12161c42032c3eb00c910360d483fb08850fae41a8769196e118c69443d786ee11021e7c8a50f822eec10086f303b213ba1e6c13917c10e261b481ab01a604aa097c6d5025d014e2c7869f0d421e0c029838882a7054c1c443c79b1e14fa1deca6b0e5e2af20cec425055a0672019c56318463b6c019419d833a120c09f800e80031f942d3896d184612a41f1800087473ad4174439b951a158c547439394ba2fdc32d853486bf33dc27e4065829201921a5d3810e7903961af888906260394408432189320e4a16cc4931609096e16d8355010101963a98064848b18744c6422995b62b5c9b68ade80cb1d8403241678e4a29a2032c06503690406396817680cb2b9c8a8816702022b5456d8add0bb208a403282450e561f3c1cd8a6c80cb08a418e8add15c21b1c416816715b6040456a832112de25b4611828110021dd40ae8ad700ca0e8c5f9801e82bb308c14c8cdf0bb2158c69c82b311da143416c815c84532b7457086c702ce2b6c0808ad50bb20c845518229048a1cac3e78a6d0c060d140508ad70ac60ef44aa8aba84532a8c416816715b6040456a89b512da308c76d82c715ae1ca43958ad30c0629b2032c42506421f8c140880107ba1dc403282ad0452096c1a58d130b890e8e21283a287370d141e380a086430e6c8a8420f841e0c821cdc39b084a0294122406580ca3d4c29d400192de25b46118b9300010f1e110804e87470b6c26f439b82ce07b217cc305135107ae0f589be853b2b542ec8ada82cf059c0da41c3927e30b447682f90de5059e3b09151053a20cc2fc81c302ce489a1c7ca950e56299a0b3c2211066059c2ae87a30f6232ac38c83498dc626e214ec1b5053a20cc2fc81c3884a10f40e1433b98462e4c22d8cd7064d0c7e7678a94853b1d4c14e42ff80be1f3a14ec76105fd059e41985f90ff232dc0b385270d7a117c14e4319827e117c24142ff820233cc17dcad5105a2b8456e8ad715460e8c54442eb8bce12d417542f7874a1c444ee84af1b490bae212843d0b7d073e2b188031a720e1c0e742c78ac600ca15fc45f001d0aee33480e11dd10a7e2148538803b0b3c00e413ba4ee2a5a080c7610292011c080813b0bf60a7a080c04702010ade596872915dd0ac62df85c1097612ac965429f8562167a080c10102760ac40ab41938e522a2a080c75302022f0c03b4101836a0bac14f813b187e081c08080a10f9e25b461182b10b4622ac11e84910326196c2dd8ca708023bdc29e8db301fd0ac606a8cb6853f04ec3a98cb7049704e411e80d50b45088e36c8e328367011c0b58161047a168a080c1b3079a192c0da810120de090a0d9c753027606cc1118d23036a011c3fc8cb70b3e168c3d0848109ae19ec18c823d026e07a40e2871920bd08f60068fb90905088e06c8cb6836704ec3a9814919e6348c0da8bc31a4606d40d9840d01fd06ce87b8d230ff232dc3d08207036a06cc6da8223115604643e7896d184614dc200410181ae0402111c0d70b4614647d941b38496192c14f822305b60d145ce80d70b420ac420681e90b4612148e580bb0366048411e839a8563092c32580d7020206d432680fe82031224080429f808e28c2125c223079a1682111c22321ea08bc6918245836a090e56e82418e522b4a111d231036908160d885f70c81080e0fe8d931a1507be42e82d7040a23e43848727094d070e3fc82890922120c289931e833b10bc248401980320ba41f8822706ba0cea0c8c1770e5a05120c5c6710b7d05fe16f831501b61e7c33d4171801a12440c98e3a82a34afc661413d85421aaa096c83f086605c4888411d8dca3882041c4bd010504360cc850481f739f471340cd885e0dda033c5eb00cd025e2f58dbd0af615340a840838a662252033cdbd0279016606385c2809b308c6248e830625009e1208245068a013415d82c50152009c39482c6804f052407d81b7012e0914120812d030e0d1402682c5015205dc0a682bb053e009c15885d700cd009e1228241025a03ec14f8059030e05341a2804d058a02a401380cd0eaa3b940d580d504b204347f083a1074e024402a8082821b196c42f8055092222ac2d240cd848a090409680fb053e01640db8097030e0d1402682c5015205dc0a6885d00120aec013810d037e0474066893d128a2eec4a08c23126e261c20788011e06378c956841d0d36) (ReplayFast.packedGroup 6 0x3cfc499899102f62012039c065001201dc2638187036e187c0a2885d07ae06fc3f5898512fe26244a08d851d2e308c49b86f308de11dc004861f00e60c1c2c48dc080e700243df801d26ee227c486819f0a45000e0398b0300062342039c041000601cc1a280a1004e064c54a8af1069a042c3918b388327010403980a1004e0d140018193069a042c86c41db93a22b12085c22102160fec3c2407380ca00240208003246a01cc59f91211c7d01ce0048041000648d43e7896f18b601cc7af82b680e7019400180fc804301940048b3516aa308c76d89db225e0b1c58d40038082000c1a280a1004e00845468b03069a012c769402180060104050802100e62a520e1cbb702c50086001804100420284039c0a9069901ae004861f05e60bc464b8bde809709fc0ed4021863e052454f80270096008417182e71c39012e6ce8026804301945498a9d0c3e02840138a8f1086339439582b314ce037486340038082000c58180211da6058c012c425014900860018b0315aa01945858a8d08b61f3a001c065001201040018b3f22423d4459640038082008414e81490042079c004804100421f3c4b78c5b223a019437e8041098e276c00184808043010415884c7004200942ec8748804b052403280090f9e25bc4b6897718b62314611893700d6078c2d5802518261c745978ffd16924ab4387858f00e6155c3534025801201943e7896f18b616ac0f18c2d0f7e0b3c16880250e3a3ff42c84021808200840b185d90c0640ca010c1490012019402082b10f9e25bc6168c5b118a070c609804b048e039c0f1802111da0c3401a87eb248633642c3849280431eec3658020861b01940048c5b201e47946f18b1c848f070c02580410f9e25bc4628c130dfa131c001c60300ca002459a8b550f9e25b466f8c23225e468c58d82990066312469c80028097010412340218d92012c01086ef060d070e00480410f9e25bc62d82b10f7a1efc16682cb059e0b4412382fb03c616ac01281c285f701945678883156d091e0328f0d048e1cac02e8a76856301940a48a9d1526017454f4097907e06c45f38cc7061a2872020c097028a010415884c885770b34165809113a2063a158c097036a025c020828b829609660a281918e42061605481ba825b00243ad40a9858a0dcc05440e780120ebc31480c30eb502fe1d78629018630c204bc041012e4362058c1391dc9025e05885e70082025c82f855d008a3a7c27484ad1a7a07f456e40b18082025c82f855d0c020114273803915b9025e02090d90082025c38e872b0c02157453d80451d3e13a42568d3d03fa2b7a04bc6010aba010482f871d008a139c01c8ade80d701948ea40418292025c02085eb00d612fc0dd406b85d60642020c097029e05340b48563008217340bb806b004e063c058814f02d217340bb844100bd02c60328009059605140c381bf114e06d449e897f118620fc0fe861b0fe20e842f681bb03c21634379406b812e053c0b480410b9a05dc2b183d700ca025c0a68145095606ec0c381a1037e02fc0584041812e01dc0a280e7025a05dc0178185004e063c0c881bb036a01940a682cb0efe061c41f81b1058a0dcc6a785ed0eaa0ff412c87b306ee01ac2a28091008239f446788fd064e135410084991399061624e8176825b039c04b84410369039e0048097029e05a42b18077029a05140d081bf01ce009c05f8177005e070c4c8828b04a102fe0328009068a061c05f81bb03aa07f40c2861b01220e9c95b933e81cf01940048097037e06840a781690ac601dc0a6814501ce00bc0e18991032206ec145818f059606d441f81b1058a0dcc6a785ed025a096483483cf01210a2e1b0822102160a2c3c2877110b5039e30082b1008a1bdc07381b4856300242ae81690ac606ec0f082b1031e0b2c45281b517764a2c379865b08d20c8449242b180ca061c0b48563037602c60588091036a061641f81fd06ba0fc41a040b1a56e230c4f640978292025c58180b105d62342058c0b1012e023c2e48b030e560bec53840b180ca025c5858a8d06ca2c0c3e7896f1cfa2afc24284d8812f0ac405885db030a0bac04b91b115e1061605885cf05621dfc0478b130e5629cc01c805e81630ac405882eb01fe025e3bf8143023a025a058c00909a20d9424a846b01622d045898aaf1a320e1c15d87cf12de25b46168c5b18462e4c62481550822041c73640b1801211ac26b849509a20d9417c87cf12de25b46168c5b1726337c78185ab09fa2c7426d8ab900960b2c1c38185016113f600487cf12de316c2d58f0312da134c41f80ff0bda0e8474744df80121f3c4b68cdf184634e4433446b89ae11ac15844d7892a134415883d709ae110456e44d780120d9417c87cf12de25b42208c5b1e0616ac70884d395ae002466f8b931846158c68c8c491a7209841898107154512560328b3f01fa0ac4300855d0902011474f84e9095e1d5424a44d1952a0ac40c9844115110f5e3bf86e10e222d94257822701a210a45d742b1856217242ed83d705d62bc439584bf14dd0f5e2e785c9011e2c4c3958a7305f7011437b80e700bd0ac61eb836505f617ac26884d30c120ac456344d387ae0d9417d84d10bd612fc26980fe89a317ac24084bf81d612ce457843d084a1702158c43d084a0ac21b2c4d102c90bee00484bf07ae)))) (q (q (ReplayFast.packedGroup 6 0xf4a291c0091a7114660328cd88a1300244b1450580123122150c00905410f2603283c88533002414c408d80120232281c065234513f603288b686df00241b744e780ca1cfa26ec06511951366004929489af002460244d580ca4102268c00919910b9603282e48473002411c44c38012371a25fc0090b5512ae0329078893b01946cf449580ca44ba249c06522c9122603291e488ff01948ff421580ca085223bc065237911be0328ffc88d7019467444698012483a22dc009193d10ae004911c88230194427440b801237021ffc009201d0ff60048cae830700240c14179801205e21ecc0091e050f5e0048e8e879f01947d443cd80123f1a1dfc00919cd0e8e0048c80873300242c74237801208da1c7c00912090e1e00488a687070024476436580123bda1afc0091db50d060048e8286430024654430d80ca276a17ac00910010bc6004880285cf00243a142c780ca2d32159c00910110ac60048804831b01940c6429d80ca2ada0c3c065030d0a2e0328a9c85130194585428380ca2d1a13fc065166909960328b5484bf019457c424780ca2c6a120c0650cb1085e03283d8841b00241c141e780ca1dba0f1c065167d072e00487ea838f002439e41a980121cea0cfc0090fd906760328a80830b019456740738ade06740588377085a0612018c03100e62b72066c04701620674066800c813b10f404e40db81b606763aa80b120d22f841cc825f05d201a421580550019064e0588399054a0ddc1568185885e0a8a0bdc2c50bc22edc1b9827b1886011428a82170a5d02a630d81fc80631c74039803115bd01ce03980310152436207ec1fd0eae3ef2039c03120bd01be10084ee807317cc2ae81fd1f7a0a2414187b3171606a43b24031829200c45a080391765012e10080a70fe900e6018803901522b9a01ccf0d006300e456e806f007203f4001804b00e600c412041298f9e25bc73e8aba8247177456940318012011c2c184c7006e057c3e7896f1cfa2aec01886e10efe0e8c7728e8f00aa046409c83a124d500c6004815f0f9e25bc62d8f0312ee24dc4b68cdf127e1fac74783af136a2b5c56d8ae100624ab436386f301260972085c11b023101ce0018073048103f601c80e380ca2b92037c03915ba488401cc0650012012c001812301c6272c59f80e7155e00e459680fd006e2bc42ee8e8f0f9e18241d683af12de25b45638c5b18462e4c6f18edb020e186c311818504c201bc59d40fd80ca002401c8b2d01ce2abc59f89cb1626448c0af87cf12de25b44bb8c871d1e316c61189371d0a0eb46f18ca90c4605ea01cc003008e06740328009000610c401c8af1167e20fc1628b130baa3a3c1d092a481c7048c02580fd0216000c02380e7032600dc15b80e30f9e1ca42e48aa502da03ac32d82ad0976095c10f8a51199a0a4c27787c5018e413415240e38012000c01b80e712de25b462d88c518462e4c7818de3255a107430d812905963b6c0838c1304c201bc39480e3030a2bd20c9c00901ce042c0af87cf05f225bc4b6897718b6308c5c989371e061fb41d78193255a02a40948edb020e0efa0c9c10b01520ada07ec0fd024500de3278b83096a2ff401b83ff055903f603280a901f9042e0c9810b0005067621e85df02d9042e0048431107e042c6a7809d12fe0f7463a419380ca000c218803901f904f60328ab708160c9a091c003008e012c2c1813d14f2048c07f80a500ca00245968b3f13962c4c891815f0f9e3a3c4b7896d075a0ebc62d88c51846378c14c86230326097414d84c30ad622146be41938012337c6118d3918ee39b209ec003008e04f405280fe830b06743aa8ee507e609941e6413d827a012c37e80030b061204394800902be1f3c4b78c5b0fda378c0ac8f0312ee24dc4b68cdf184624fc39589a514e629dc01892ad04ba23dc04986f30f761b2429540938012077437782f5098623b2018c1590a12024c139865f11e61b5c018413d8006048e21881fd01fd042e004883f0fda0e842f640e58c9e2ff42f0835e80970e3c0258a8880e717cc2ae8047008a048c274848923f5012e54a872901522a2a01ccec10a5a00e2020c555035e0ed2001c0e50292000c0a2804b0296131402580030296010403b8073004e0c740a7814d028a064c0858bb70309042e03280090d8a061c0db861f047e05a42b189e319ce0e2c40282990a1a072c69c404b80e6009c0018145021601940048073004e01040018077068a061c0a781b70c3e053402580430fd602444c28cad19ca1372039c07301cb000c0da40738292000c0398177028a11fc0328041000601dc0db814f00e605dc2eb802f030e187c0a681450216063c165819f027a169c0e387bb0ace15940328009028a061c42e87eb130a25fc4c489411ac2308c49b86f31db6163c0ee80e4838f01940048145030e16444a18d850d86071c4c2811d114208242bd8e42827b01940048187036e187c0b485630279067e0bb82510289042e0bb825101cf0d6c085407380060534020814f00e6058c15d814501ce06440a5419382c6070c0c2c9d100860242073c0650012061c0db861f041a3bfc2b081bf1b8101ce1458149029a01cc0c2404b86b6012a039c0650012061c0db861f028a0784039818f0596039c4b183ad004a01940048077030e06dc30f885d047e05a42b182a11bce) (q (ReplayFast.packedGroup 6 0x4ab44cc80cd038e098445c894d1ed2322424f8732800b01641be814b036e21740c385830b4e27440c787510596068400d86cd000a264c4c88d61071e316c4a9841d255a266406681c70352015c45c84531ed221ec053832a800b1b3416583d306be323c17483e9056a03344c289871d2e0e3c43a8005038e02d413883ad0605033620e92ad019901ce4b7896d18b6308c20e819080b306dc04881871cfa26440a587510342006c75780fb039900de01b8ef300e6001c02c815f0f9e25b4611815680b300dc0628037003e01cc7a4800700b201040bd40598ea20104071896d184625bc62d805902460be4569872303ba2a5a02cc2e30ade38cc0ad86dd01ee0162039c0371de600dc0398135018a001c3a8815f0f9e25b46708c230e4a29f49b68a72826b001c01b801f1e9203ae246804702b63e3c3e286dd026a031c4cd81f907660e72039c03708da00dc7798037003e01cc04dc2830e4a0672039c007008202e40038f4900e601044e8817b12de25b40758c5b18460c1420e81dd07ae072c1e98167075a188c1af82670135077620e8b43156206464cc92ad07d609720bdc7cf01d717741f78212808312340754037806e2b9c020815f0f9e25b46118037000e055e3a880a281b70a0c24a8eaf058d028e1148ae08083001c051813b000e028c02080b381660a0a020c007006e028c02080db01ca03ac3a8856f02f5039614981288083001c01b80410ade2aec3a8817b01d500de0038037153e0a2c54980e5151e36c43a88e8a81cb00dc54b92770146001a01bc007006e099414180e5092a057c3e7896d18463abc3a882c681cb00dc1418007014602ce391825e806f055c01b80e5000e45f41b9875102be1f3c4b680b30ebe0f740f2415782ae001a0bdccc30272015411e41579986035402a8156813b015404e40eb8ade179413740e584ea001a059c0b32632036e73e896f0f9e02e42ee8afb15e6012c55240cd93320972059c7510146057c18287cf12de321c73e8ac515a22a8456580b31581028e1f68cc2813b11e40344037800e00dc032c3f106b6079201bc03700830b341d38e7d12de1f3c2e4815f0ade01042a080f109f2186c53280bd0259010639c86a3017a186c096403795921c8c0be8abc806325fc20c4007829202740188077036a001c0188145000620fc0518041012200dc03240418062039c0c78007107e0102051c83f037600e4080409d806206d4018814b028a1c7c0c8817681270fc40d8820506ba4aca020c031029a001c020800280cb00c400380030862011c0a682c501ce063c020809106322e2c28b87b303ce155413e83771ffe003a020c2cb058a061c73e83e3119e0c9c194820101ba13bc2fb8205254a395c84640378efe20fc16287b300823b92016c4310139001e0a48031036a00c40038169047e01dc0db814d028a061c42e80030b06028c0458091006e06840df802d132626444a08e9718b6254c03283d9255a10741d080570536097447a888501261bcc06681450006160c07383f105c606ec1cb872d049a1124173402d8062000c0c38077000e08fc0b4814d0146022c0488037037e06840a2885d0b060a0414c82f50ee21dd406d8985130e250474b887501ca063c1658341071e0ba416b85690ad621fc19181dd005a0c0c1d792bc81cb0f740df81a1012205340a280030b06039c0dd81e10e5a0064379817705c6140417b82e70dc609341cf40db80ee08fc17a8003030e06dc0b4808b0122053401b81a105020f7442e8e4d0422186c02383410916063a051c169047e01dc0db8145030e21742c1814b0d8a1c7c05181a100364db46f789931322188c312894118b6254c03283d917a6097402b809311ea3bba051c0a3012208fc03b8037030d03360c782cb07064af418340a38e4206ec38f817700ee061c025817d031d022e03b814d030e095c00f80e7031d00de01b8de30c36033201bc97f18460ac41ee84d101b5001e0188077029a05140c3800302f6052c1768091000e06ec0f0872d081e05dc37286e321822ff425a80e5031e03d490085850c360b2c04583a10a11001e0188003028a05ec0a581b700ee0bb40488073037e06840a680e7031e00dc0bb82cb030e2174051898512fe26244a08e971ac20e3c6118183000e03ac14f83ad1ff103ae0c383af0c4a04b428480bd03b20dcc2f284ef020a03ac10f821b21550a7e14f825d0cc60ba2003c62308e6152c379887903b20774229800685d3113416a83e905e10a7e14082f507ba1dc422688a1023a097417480c709fe2ef2051c2cb0b4e061c42e858307b24ab4726841d0c36097414f83eb132626444a08e97071e1bcc18380a3089622621f5c35f04220bd417886630a3d0bb6018814d028a061c73e88cf14aa261474b8bf113da07640dd80e700df063c037870c82f71bf438f872102ee05ec0dd404b9cfa233c07d87050e19001e2d38583000e012c277429f8ade07640f081bb09de087c10d82ad0906124414f813f05d9002600483ea80a700240294033801200ca1a5c00906950576004815c841f0024107404d8012013221ac009086901260048048839f00240e741078012041a084c00902110ae6004870e8477002415c411580120452032c0650475112e004844a839300240e4415580120552296c0091fed14ae0048d528047002401143d38012) (ReplayFast.packedGroup 6 0x316c215401d803a00240038005023e038c02487f7150501260038005003a1d4402380090db201240af87cf12de25b462d8c2326ce38cc17c8a8915c203341f58aa28093011c0038005023e007400f80090156039470e401d80122b9c0028009003a038c01287cf12de001c36c8049009a2a2401287cf12de0124003805900c60be4088807315c1018e01287cf12da337c611896f18b61b6465582e316d603dc5c58e81083204fc64540598f9e25bc62d841d12da2e5c24282f90c3e134c1d68418809b34042128a51055a003c09f8deb0905012662d84691512187c02b401d8012038c00380050ec61b643308055008e002400c801d0ea2092a00ec15f25ae1f3a00cc0070ec61b643308055008e0122004c009166e271c13f8a93000e001436c8019004a2c043e7896f12da316c73e8c231726337c25f8ac5003a1d4405a8b110d2a26642918867020e0314556401d84fe00943e7896f1cfa2b145808c5b097e25b45c98c23138e1b643a8888300ba2ab44cc8b110d2a041c26f4019801200140038019003e1d440538ac48033011c003811f0ec609fc54986d90cc21d4400e80550f9e25bc73e824b1589002600c828b04ca0c3400380050db2016414480250f9e25bc4b68c2319be002400f81850ea202d41638247092a140c208850506420a6429182d70a1a0b2c11d80df06de0c8a004c0250f9e25b466f8b93184625bc1448265061a1b643a882c700120bec0c2810705960174123850308220dbc026823b0805017652882ad00c500264b68c2305121b6476c805d0012091a02ec00117e60a7202cc01904ca0014003811f04be17743e7896d1846016400f8751014e061202cc047000e1d8c36c866101ce1d4402a829d0092091c67c824b030901266808a51055a154c0074019800e001402c80490ea2026c36c80250f9e25bc62d80b500ba00943e7801901d62a3200cc0250f9e0424003801905f20444039c2b900e50426583816f162d01ce03983790211044692180732431006601287cf12da337c611896f18b61b6417183f101ee10641d090c5072e04fc1538b8b0032003c7b684b9018d03de30f9219091226ec6d8865f06421dc41088f6d03023b0a062c2e3044610a41ae8262816b3404279837709ea02142308062804b058c01292348093026c02c801f000e001436c91731c3a04444d887cf0ea202d402484f304ee03446a4409b800e1d4404d80a7808e029c66140ab8db213cc705409b800e001402c801f023e0ef202cc007000a026c05587cf12de316c02c805d89fa072a02cc00701561d4402c805d084d018e680842506ee003c09f82a30906018c288824080b31f3c4b78c5b018a2a34543816f07562a3c5f98058818b25bc4628c151cfa01245f980b48157058c91a83010155026e00380050db21d8c08f866106b2039c00e87cf12de026c54f81a31cfa2b44053c0550495026e0a3800700aa1d4412580598f9e25b4611896f18b60be40248a87150a2a6476c84a907aa4ab43cb404992de39f45508073159500761ac85c902be062c1b981ab01aa22bc0924005800e001400e801f0092053403b81b5029e06dc0c3861f012206ec0a580590ea2068400d86cd1d423dec4c2898712fe36144a4887518463fb426c83d326da3abc14886650a1a07bc16583cc80b3053c0db818702c6172c15d89d113c6063c0c3861f0376052c1e9835f0ea2068400d81170d9a3a841f4840b130a15942b3894903dd012600e8ef3003a031400e809b000a007402e82d8803b001400e8077029e06dc0c3861f02960534003804906fa1d440d0801b0d9a3a847bd8985130e25fc43a8c23038e06a41e98e371d5e0a4427581690cb619942868313084a0a8c24882cb120604e424e83cd00d213fc2764049836e061c30f814b029a001c0488209059a0e9c73e8985130e04b44c8887501823b641e987510342006c3668c8f079a0f94024401d800a00745868b3709fa388c4b78c5b0791007600e8adb000a007456a805d01c5015e1448e7d157d0076002800700ae0df4213805902c61f3c4b7897512da30b462d894b1846337c0f580a7165e2a4c13f8b110d2a12fc68c85050ea21e2c59886cd133226740e78273243e0072053c00500ae109c02c81630f9e25b461180070ea2017406d4059800a015c213837d058a001c02c80b9014e076c1f98514814f0dcc0f240598b4e001c2ec87cf12de25d44b6894b18462e4c02c830d05160a0c1e98751058e1b347578c8f0cca274414e82cb0a5a083c1c182c91912159447d8723094d01664b78c5b1d41015e00280a700b2058c3e780b500ae2a3414580eb82de2a3a02bc1630f9e25b466f8c23059a015c1418247092a0a2411a82f50e0e0ffa05acabf030a05bc56040a7965e2a4c13f8ac51cfa25bc3e780b90096070c5564059800a00dc02c8a8d00ba0a2a02cc05900ae0a0c16382890bb21f3c4b68c23191e11dc3918bb704bd016655f847f030a04444d88ac91596388c15c86cd12de25d44b68109185a316c4a58c230cc603349098c8f11ee0b547348723052a35bc1c1405782ea39f4582896f0f9e012c91a81c3154d00de3a88006800b00dc0da8037000e0534002801f012206ec0a580eb0a0d00160da8231029606dc03b885d030e1bb402c837d000a05a43a881a100364db436689931322252462d8953083a))) (q (q (ReplayFast.packedGroup 6 0x3b4206843f1d7a0b0c0b581df042d002636c8b8b001e1c4c7b682270972472c66180c91d79001e3008013008a0d8472590bb00d206b420a4005800a001c0058011003205340c3800700161b640028091059a0e9c0338173009605dc004861b0862053c01181690b9a247c2b180c10186061c04883a7059a21743a881a1083226144bf8d85079a0e3c46e8471025d002600c8007000a002c033804b036a001c36c8023034e013422f8085010e00244b8855b00e237fa033c0190122001c00280730032002c5c58187029a39f44678077000e1b640028067001e0e940c782790e19019e2aa845d12e206d2025c04b03690066003800b000a004400c4059843e450a008c0590db20134033808508be04fc03a801106320a8c21c850e80230f2c008407588be157430084a51985019e026806700ea022405380730135029e1c6842881372e2c36c80590216330a044c0590112117400880730135004636c84290022089c6ff409b8db2120c24881390a1d01d602c83cb00ea003c10f85851986341c21c811880eb117403984830272330a033c55d0c02302436c8d0300cd016636c843d084a340402c84f300ce04fc3a884f680cf1b6419884f480b31b64680842514a2003c039831880330014003801904ca2a7c5688e7d12de016458e891b009a2c32015c627083100660058005003200ac5448a87000e1d4454c8a8f051626a4003804d0096023c546839b0f9e0f5468c896f12da30b462d8c2319be14140aa852310ce0f843bb8ed68033002c002801901c60164002800b0032001c033804d011e04a2033c11f01550166002800b0057001c36c8023884a17ac011401980ce001c00c80590512012c12f82e50a0600ac01b4009836220fc293835d198e0afc1ae81b1107e149c00486bd1b1e396c3d587c702361242015c25f030a0b340038751058e091c186883f0dda08c407385ed053a11dc1d08bb100ea233c491813d0a4a00ac10080e109de07646cd88c311ba4adc36986d507bd01d616688c511be0dbc11d8d9b041a0dc413888ac80e31b643308a51001e04cc05689d90235019e00c800700b2019c4b7804b011e1f3a033c0590032001c3a88c2d18b639f402b81eb097e2b2c89e8ac1132a26642e7891b04ba137c4b6807100ea1ddc61182e91dae0bd455083dd0cb620fc0d8835d1a1610fc3d884348033006400382eb04be1b6468084250e5e06745288066806f1cbc0ce4019800e1b640168019186d00b621285c9004712cc60c40198d320bac21e883f005a10942d38e7d055e2af43e7896d18462e4c6778aa10a56041c01183dd1a9e1cbc535400b806e06d401b814b001600140038019037601ee024850680c7026c283403780160014003803715ce2d2400c8b8c806f002c0028007006e2a2454b80190c8500de005837d00c6029c01b807b15be038c56a89b515ae017c57085631a32246c3668773077e25bc4ba896d07fe316c4a58c2319be0b3c16884bf1332073c12e8317191101ee0538adf014e31c400380050016029c01b87250bce1574212843d14da129474f804500f612c42568e4b1bae01a415181f3027e031c00786df03ad004e2ae8012814f002c00280070032029c53d804919b5029e00380050016006403780050016012641f928b036207f422e845f0a620c3c007401980e60122005c063000a001c0058b49153e2b440798ae700ee09943918afb01361d4426d8b4f0d9a0e1c39288c315062fc416281d926e5002e0318005000e002c0c3885d029a052c0a78091059a39f44918947132206d400c8177014e05a42b185cd093e00ac05f80370342006c3668c8906960e1c147824f122e0f442388260814f109421e85a7029a02440c38699014e33bc0c740a79cfa264446782cd07c603ec0c18edd004500660c383a7059a052c04d875103421b3411c898501521062005c0630016029c059813b011e0062053c00b00c6001405380e3151202ae55d8e7d12de0bfa053c007009701cc0fe400b8016038c025813b000a002c071804b084a10f42d38699006e4c6473e8991080233bc055404b80162a240058425000a10f40258005014e001a055ce7d1322233c166830b01562ac41d1852d0a5611ea053c5e7084a10f440b80a680973d2456f804b0e4a33bc53440ab80962a8a053c55d0ec61294330400b800a001c04d813b000e001404d80b3000e001401b883f087a002c05387cf0b9206c403986ba814f25bc73e8f488017001441f8007058a330c21c81af1de2172400587ce813720fc21e928700e710e4661406f8e4a1c8c537401980321f3a031c00500b3001c026c0471d990126162883f198606bc29383b4803325bc73e93188017182493e82aa801320fc2938d8f0885001600481b50012061c0db8019029e187c03b8007000a1b64005801f01221d4405a801d82d2058c11f8ea10ac637ec4c2897f131236146728c23126e1aac29182990996014a005c187036e053c30f814d10ba001c36c86ed0ea23a844c289891b0a358449b800b110601740c7816902c60b2c2618dfb08a234c2005c2c5029a061c048800b03b239740374019801206d4003800900ee001400c801f0ea2029c0484019808e001c3b1814d030e1b6433080e70ea201540c78019047e095c1258090801300740048ada803b00240718005003a00943e7800912de) (ReplayFast.packedGroup 6 0x16e024805b00cb000c2ae860104660db402292f709d2146c0f3405b800601249618ee4802f012400b8002800b0f5c0ac87cf12de30b401c896d1846254c55d83a915ae2b54002856310ce0a643bb82530229015e00180190082013c16d80490aba111430083570df6098c04281a708ae03b41ee8e67024a1ae4065861b095e302451287711ef60872027c00304420d54027404982920122026c78703790126020804900a6013402080191dfe006496f8985190e00943e7404d80820124026805395ce057c3e7896d184607b41b2404d803215bc0524049808201340248d9d0031013600c8003023e0b6c12480d706ae098c4f240079572001c556404b812a000a01dc00305b60d4c13186e11c5a340c37d84af00760d1a020c0030032005401fc00305b611143b640198292006201ec131196a000c06b8d5922d10066001803d0506006410a87230466097a01ec02715be009c01f802715be009c3918ad30e4a00f40138a6d066a000a01ec027007a2b7c0248041007f1c9401f8a6d00060ee400c404982be1f3c4b7804398b60722020c0190086010401f4043872a000a020c233000500f6001803d002f011c00b403d8006006401e8b490e4a0f6c541403d804e006456f803d061600fc020815f0ea21f3c4b68c23191e2b8201fc027204100f6001801900fe009c01e815f0f9e25b4611862d08d500f600c804100dd00e60f589ba804f000c00c8687004e0054018c00306a60b6c02d84fa8057000c1a982db008e3c4c188848f178d009e0378ce08047000c1b485e50935007e11790d88033417c8a880030052436200bc4312411004e00180d721ee015423c833280230bbc001400b8972472a004cc631375001e554816f154d001633483e704d1000e00181b5000a0594001c005004e001c005843b107e0d1400481b10006331c01c85f7040a2874095809901aa003c03485550586350c360400b800a002c05081b4801705240058005000e009c1a280110026024417181df2112098c3c487792395004e0058005000e009c073814d008601da008c00b00ee00140038027036e0c741a28003039a022c04881df064a42243c48102801705240028007004e039c1a68345003e2a1c17181df064a42243c4822723961b8c25c876d1eda03fa003c149000e06d400380050016004c008814b0a0e03a2008c00b002e00440038169029605340c3833903fa053c30d8563003202441d3875103421b3495b8030803301240054017801620fc0038077029a061c00280270006051404980911cfa2644264883f04064a2c07e83dd0cb6006c1594007802e004454b800b000a009c00c8f2b0046001c93b4023802e0c7a00cc017152e002c00280130e4a03a200bc00b000a0d340b28013907e0b1400280271a9e17b40d88eb11b1d002e00581b5002600440058169029601dc0028027002e05dc00c872701d100660db81870ea2068423a80650121005e009800b000a009c1a28017003e02441f881e4802f131c376831d04620d3c46d89130e65004e005814b028a131412c81b4801700440058a9724ee2a7c38e8a9515260014050815f004e0d140098275091a07447c78e1d00f20c92009c4c7151e32cc1458005068a0e6c54683bf0c3e210c3928d8519ca299c35590030b5e16b436b83b7017a03743818c5508b5002e0098005069a00440508027007e002c00c917d069a0c740118427017202cc00b89cf162a2bcc20b84cd1bf5005e0158991002d00ae30f8c2d18b6106417e90030c1900663a8801280170014013801101420d34009803f02be1d44005826516922cdc586851909b62d3c03586cd071e0e1c4c2891708320bf42c9400b800a009c00880a100261d441a6827b0402131c01f86ed02be002c24a824704fe0a0c14480db09260b1c2818993132e1b345eb8d85129224dc38482cf05e60b4412284a306ea1652005c005069a009c91b80a104f60864009938500221d441358201008a131c01f800b05c60fc41cb841f20d204fc01e80c68017004c37680050022057c00589cf165e2c54582912d159211bc035823705320062005c00502be002c4a389910096271c5888ac516621a5458083bf074e1b3464792b712fe12fc4cc802b07c1012e0af83d30096309c76c82d711f2013432f936d24320062026cb1715fa1b346448eaf089e0e2a025cac126da2b2a005c00b1cfa2b148fa8acb227a01ac5eb403f863a019413a875122fa008e059815f01724c6473e89231266264476c8017162a2bcc8968b431c6e0a643ba82d7111640342678d3102a61a9200bc72315d64db457a4013800a0d340508027000605f486c4011800a009c0088017029a004c0ea83370375004e0028027068a004a00bc011000a009c1a28165002700fc04b4011804600440a68005004e06d403b89d10026024400b804280470044002802700063e7415681b5002703c44e881410121004600980050142009c07889d10022008c00b8e1c8047001401380a113a203c40088013002e0d3200cce7d132224cc44d817900a5005e3f9857b01e20ab42e380191b1e12dc0688cc3026e005a00cc7f30af603c415685c7058a282425b800f0ec60692009c003000a028401380f11f3a274415680118142009c51e8141069a2a1a002c1490009002e02b8a8c801310ec41f81b106ba331c004808707f6)) (q (ReplayFast.packedGroup 6 0x7c03a802d006e00041a2800b00422f0c289849700760134001804b003e00b401b8001068a002c01081c10a3a144c1628517007619ec0658051222602dc00640518006049421b9162809b1b8c003842908ce1264026805b039501360af898512fe33946118543045a018452487292561012e001801f00ea002c010802d00020d1401b81c1009600ec81283cf03ce0ccc12081f125ee032c277810f0dc6087c2a7841b02360432025c003058a3b9406981ab123a04940a1860e806f000c028801e805b000c00580148043000c010801f005a019c1708284805b000c0058021004f005407f4021803e002c00083450042000c000834500760104013857b005a1f1433d8a51097600dc007404181de22bc9658b8b144900b60008345005a00ee5ed8002805b000c1628029004e00041a2802d1716003c4508d670286087c0658bd1062a07c4211826d1ffd00b62bd802d097600de23085c6805b000c065847d0175009e3c484bd085a2252005c003003e00041a282db004e00dc016803b008228740058e5b06621284661400b800640bc16d878918de3db4005833c8083000c81784450aba180437d8c09034e03b40658124805b000c00f8001004e0d14016803715ce0b6c01d8041143a330c0a880d3025613c40e0404180060b6c1a2806701c611143b18d03051a396c1d083dd198100ee0008027068a007c913803780060b6c11088c8805b000c01382db003e00041a28f8b055201f46378e67044e15ec0788c5f0081009e018801f005a009c00182db0442430c16284210e6236cc025905b1cea0d22016c01f00020d1401b808704ee00b201bc00305b60f1a016c01f17e603fc01f801e804f00fc07f401f800600041a28027005a48c41858ae70076007c8a883b90ea207d440c8b631e4a2fac405831b17d2116401b401f800648c41ed801e8077000c00080e324620d1401d85eb22a207d440c8f2510160c6c5f583a109aa06b40298fe0807745440018001006a48c41a283b90ea207d440c867d16c63c944058beb063615ec01bc16109aa08f201ac003000248c41ed8189048500b60138a4d0006009c8a881f50955008600185eb0362353c43980210332106c8128e771f110086001850b10e50066001804701ae20340fb809d000611940bf4005800610942f2903f0c36072a000c149000a0064000802104be09940c28035053a11dc169803700760a2401685468077000c00c875100ce1b643b1804700d2036402a85a3090e01bc0d982de806f097c03a8036806b000c00c80010042001412f825b006d0086002802101c500b619d896c8043000c00083f90031000600280e3000a0004003c46303c500060028007030a0064144800108820bac26e824707fe0b4c14e84330901000614481e304ca009413f87cf12de25b46118ed9005a0a740008020805b308c13f8265063a00ec26e802d048e1254190850502b900b600182db06a6098c2148079006a00b467b8390805b0504156805e800f000c00c8051000a078c395819c800b001c002807100321b6403f802d07ae01cc002804d1c0e2b4a039c003074207d4039407f809a00140e4923510b100b6016808e80e3000c0238019000e1b6400280670ea21d8c03480d900aa168c2cf84870b921f3c4b78c5b00de0b7c1d0819e80df000c33d813701760a5c05681ff105e065c411404d800e001400c804d0006330c1e280670a6201d450e8056809b000c002806f246a0064003867d009a1f3c4b78c5b00fe072a026c00300ea1b644148309009a01c203fc007000a00644b68b931846146423f807f09ce1c3466b84a880ff000c33e84291b9901e6001835305b6340449d853e80eb0cb40014073997e330a038c22b010a101c2c0866680df0064003806b80061d8c812806700d2036402a836902fd017e001835305b60cfc62685c707f62192003c007000a090a02bc003107e0da477c81b1057a0b0c293843f001e065422f812112e2034c9404007800a03fc0018367000e001402b808f00bd015e001801906ce001c002805700bf1f3c1eb896f0742316c0e5887300b74484394925280af10942e48025087a05b2003c007000a03fa009c003008e035c51091370b4622ac0b840078026015c42c800680af000c1b5815e800f000c1b38013008e001c00280190396067c30d83a10d0a035c1b591370b4619ec455823d08aa05c424887110266329a009c005002603fa003c005000e03fa029c65b1de10106001857300fa089c43180cb2325001e00380190efe05243708005172e068c209804100ae023c02987cf12da308c1b2865b0781015e001877f0dc2109466e88a114a20474855867b055a03d423e85c10336044c05d404180061dfc0238ee50eae036402a85a31f6630f422a837f1399001e00280ff00060104002801900ae023c3708b9703461d5481287cf12de316c77281cb0006186c002808f0f9e25b45c98c23058a052400c8cbf1df207a4003847f08520e4a02bc00300922884772404980a2000a020c005003203fc00bc003084a1dfc3708a51023a38b445090ab0cf603d423e80ae800b052400180490aba010402b801700b6006471e82eb0c0200140018ee501a606b43a884130032129421c845f08ba1b043d7822517fe017c7d183d680cf000c36c8f24800b017c3e7896f15c2316c0e5800515cd) (ReplayFast.packedGroup 6 0x206d40028009000601d40338531000e2874661803d00ad001e00580058292000400a8005029e06dc30f8077003a0024001807500b2138a001c001036a000400181450012001c01b81bb0202002e003928b03fa39dc2944003800200540db8005029e00340bb85d7005e187c0a4800b031e01dc00181690ac60a843554003800200340bb814504a2005400085a7036e00140a7800d02ee175c30f81490016063c03b80090462005c75081a1037e000c4c2897f131202440678d61184624dc1f184a908160d7c1cc844d0ace23640088384801b002c0008015001200140a781b70c3e05240c78077000e00a4039800d02d208fc0b1856310860a846728daf0b5a02f424c800f004a00b438b81c51fb9003e00080150c3e063c04883fd19f100362f78425096a062a005c001001605dc0198145001201e48618250801700fc0044005800206d4004806b000206d40a48001002a0034005818f009a024403b83e300de06dc0028169047e33e47f089910742316c02f8de30c36004a002c047006a00240038051009a193c2f28105000a2874093806d17160804260400d80920022005c00100de06dc0038035001200cc02d8053009200fc0258d490042393c0058043219a01c419f807702d2081c24c83dd01ba0232004c149000206d4000800d003200ec03b814b00c206ec0078009034200043668025004e01ec0db40098032002401d400f8002006401d80770012006a006c001003200ec0a5800f037600342834019800206d40008015003e05a400c814f0ac6052c02281a100ee0244011818f019e4cc2011c031007500660008077008a006c01d8061037602440a5802b031e033c1f1820b09ae0d1400c401f800206d40008023007601840dd8077029600e4012801f0342006c366804f004f000400a8027029e187c7508f7b130e0f7443a8041072d00e60008023007601840dd80770296024402281a1003600e4027c063036d00e60008039002a1b340a7861f1d423dec4c3897f10ea308c0e383d304aa0e042048447081501163a8803a8047008c01d4041849a071a01dc001007606d2002c001002a00d40038091009e17940028a1d024e261406e8d61065d00ee000814b028a13840008145029600a426240398002217200ac001030d00362468959008e0032007c00f0ec6330c01c8044801b00542d14003804a009c006805d00761b8c02080c70005005623c8055008a0054034404380a601940218bf3044e07ea001c0f9000501e6222800280e7027c001407183a6000a037c36b000501b6373800280cb0d8c00140618d0e000a02fc5210005016e2d0800280b30b840014053973a000a014c029000501461c88002809f440c001404da436000a025d169000501168c08002808701f40014041925a000a01ec3c5000500e606c8002806b035c001403385b6000a008c01106a100b618d8002804f0b7400140258762000a010c3c3000500560fb8002801f07d4001400d86ce000a003c369000500060a480070002000c3a88cc3077604e406982df1dc50026001800f0852387a003c009000e489a004c009000e038a004c00d005a001c0048242801f000c058800e801b001c1214009800e2b9c001800d06da011497b80070312000416e837d002a008400491510c060164701826b18960e84763898512fe07b46c28ce518462b5c56d8add05620a6401c856300661414291850c8013000c00080b1001e000c00080b105ba10a4004837b054a31fc641874b05450086001800703122b5200ac0250371003e2e88c28801b000c0038189008a1f5c0279237068610a43a0801526de003400781ca802b448438e846e801f25fc61180a2801b000c00080b1001231fc1ee8405001e10bc151800d0cb632e2004c0030ba20002003c0030002001c1b487631b4d001e00380ff00060054003c0030052001c001800107620b141fa802924360da4439802121b22e2c441803b056e016c91a8427039626144bf89891b0a339449b80091786009c01a912315e2385c11640358e522a94958803315d5009e001842905ba228402080cb09c9005600a803f20bd008600182c507620fdc4148eb6803f000c21283b105ba064a000c1490001002e01e80028003000c0008345003e002c010923106162b9c0718027006a019c0408d0503ea19ec661845510160c6c0d68f6d074213547f0865b13b100d600080210016009c9188243005b000c9618ee500c9009e005802101c62b9c185801f031a00b40f68035004d00b6001802d000248c40718345006a010c0408d0503ea40bc3e3867b08aa202c18d80410b8e0e843ea404380861dc402640438006228408e867b0196010c14391628087010c3d982c1002e079a021c0830abd00b600180012462038c301824903da009e1b2804313210086005801f00020d140168021004e019c02587890ec6000c0d88d7900d238140698ebc80971d8c001902f1af243a487640278006002c01680268043000c016800b002a287400f8021009607041c48cc301fd012e03580fe805b007c0008345005a00de001883f058a353c43990250ab6145c28e8b8b033225c2016c00b0042007c03a802d000e0b1401b8bc300961dc45c5804d07ba38bc1d08ec712fe308c0368542809b016c7bd404b8096)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1.H2 := by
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
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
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
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z641 := (m.upC 13 0 [12, 5, 29] (by decide))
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
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z868 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z872 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z873 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z875 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z876 := (m.upC 17 1 [16, 21, 25] (by decide))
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
  have Z909 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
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
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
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
  have Z1039 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1041 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1043 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1045 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1048 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1051 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1053 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1055 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1065 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1074 := (m.upC 21 0 [17, 29, 5] (by decide))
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
  have Z1283 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1297 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1301 := (m.upC 25 1 [24, 29, 9] (by decide))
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
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1459 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1460 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1466 := (m.upC 28 1 [30, 24, 12] (by decide))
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
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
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
  have Z1633 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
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
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1717 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1720 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1721 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1722 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1724 := (m.upC 33 1 [32, 37, 41] (by decide))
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
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1757 := (m.upC 34 0 [32, 38, 42] (by decide))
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
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1805 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1821 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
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
  have Z1883 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1889 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1895 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1920 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1926 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1947 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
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
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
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
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2121 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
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
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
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
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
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
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2723 := (m.lowC 52 0 [53, 54, 48, 36, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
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
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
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
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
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
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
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
  have Z3481 := (m.bitC 16 2 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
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
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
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
  have Z3940 := (m.pairC 2 0 7 1 (by decide))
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
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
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
  have u54 := (R u118 Z2753 118)
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2458208 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),(R (R Z3232 u59 59) u64 64),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z898,Z3958,Z898,Z898⟩,Z1570,(R u76 Z2267 76)⟩,⟨⟨(R u71 Z309 71),Z3413,(R u71 Z309 71),(R u71 Z309 71)⟩,⟨(R u70 Z1097 70),Z4046,(R u70 Z1097 70),(R u70 Z1097 70)⟩,Z1721,Z2420⟩,⟨⟨(R u76 Z556 76),Z3661,(R u76 Z556 76),(R u76 Z556 76)⟩,⟨Z1286,Z4115,Z1286,Z1286⟩,(R u6 Z1912 6),(R u52 Z2597 52)⟩,⟨⟨(R u7 Z703 7),Z3874,(R u7 Z703 7),(R u7 Z703 7)⟩,Z1439,Z2112,(R u120 Z2834 120)⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),(R u120 Z3295 120),(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z933,Z3976,Z933,Z933⟩,Z1616,Z2342⟩,⟨⟨(R u1 Z373 1),Z3472,(R u1 Z373 1),(R u1 Z373 1)⟩,⟨(R u71 Z1146 71),Z4063,(R u71 Z1146 71),(R u71 Z1146 71)⟩,Z1757,(R Z2458 u64 64)⟩,⟨⟨(R u76 Z574 76),Z3716,(R u76 Z574 76),(R u76 Z574 76)⟩,⟨Z1333,(R Z4133 u45 45),Z1333,Z1333⟩,(R u7 Z1965 7),(R u52 Z2651 52)⟩,⟨⟨(R u76 Z766 76),Z3901,(R u76 Z766 76),(R u76 Z766 76)⟩,Z1481,(R Z2167 u122 122),(R u120 (R u118 Z2887 118) 120)⟩⟩,⟨⟨⟨Z141,Z3313,Z141,Z141⟩,⟨Z998,Z3994,Z998,Z998⟩,Z1637,Z2366⟩,⟨⟨Z431,Z3545,Z431,Z431⟩,⟨(R u120 Z1202 120),Z4080,(R u120 Z1202 120),(R u120 Z1202 120)⟩,Z1795,Z2487⟩,⟨⟨Z625,Z3778,Z625,Z625⟩,⟨(R Z1373 u123 123),Z4152,(R Z1373 u123 123),(R Z1373 u123 123)⟩,(R u71 Z2004 71),(R Z2724 u54 54)⟩,⟨⟨(R u1 Z811 1),Z3920,(R u1 Z811 1),(R u1 Z811 1)⟩,Z1517,(R Z2219 u123 123),(R (R (R u57 Z2929 57) u58 58) u59 59)⟩⟩,⟨⟨⟨(R u70 Z276 70),Z3341,(R u70 Z276 70),(R u70 Z276 70)⟩,⟨Z1041,Z4012,Z1041,Z1041⟩,(R u65 Z1682 65),Z2389⟩,⟨⟨Z493,Z3593,Z493,Z493⟩,⟨(R u121 Z1252 121),(R Z4097 u32 32),(R u121 Z1252 121),(R u121 Z1252 121)⟩,Z1847,(R u121 Z2525 121)⟩,⟨⟨(R u70 Z667 70),Z3835,(R u70 Z667 70),(R u70 Z667 70)⟩,(R u76 Z1409 76),Z2064,(R u120 (R u118 Z2790 118) 120)⟩,⟨⟨Z860,Z3938,Z860,Z860⟩,Z1546,Z2251,(R u57 Z3112 57)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z3237 u59 59),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z905,(R Z3962 u45 45),Z905,Z905⟩,Z1575,Z2303⟩,⟨⟨(R u71 Z313 71),Z3424,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨(R u118 (R u70 Z1103 70) 118),(R Z4050 u32 32),(R u118 (R u70 Z1103 70) 118),(R u118 (R u70 Z1103 70) 118)⟩,Z1730,Z2425⟩,⟨⟨(R u76 Z561 76),Z3689,(R u76 Z561 76),(R u76 Z561 76)⟩,⟨(R Z1294 u58 58),Z4120,(R Z1294 u58 58),(R Z1294 u58 58)⟩,(R u6 Z1923 6),(R Z2620 u59 59)⟩,⟨⟨(R u71 Z717 71),Z3878,(R u71 Z717 71),(R u71 Z717 71)⟩,Z1454,Z2126,(R u120 Z2838 120)⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),(R u120 Z3299 120),(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z942,Z3982,Z942,Z942⟩,Z1621,Z2348⟩,⟨⟨(R u1 Z386 1),Z3488,(R u1 Z386 1),(R u1 Z386 1)⟩,⟨(R u71 Z1153 71),Z4067,(R u71 Z1153 71),(R u71 Z1153 71)⟩,Z1769,Z2462⟩,⟨⟨(R u76 Z578 76),Z3722,(R u76 Z578 76),(R u76 Z578 76)⟩,⟨(R Z1345 u59 59),(R Z4138 u45 45),(R Z1345 u59 59),(R Z1345 u59 59)⟩,(R u7 Z1976 7),(R u52 Z2661 52)⟩,⟨⟨Z775,Z3907,Z775,Z775⟩,Z1490,Z2177,(R u120 Z2894 120)⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3320,(R u6 Z255 6),(R u6 Z255 6)⟩,⟨(R Z1002 u116 116),(R Z3998 u45 45),(R Z1002 u116 116),(R Z1002 u116 116)⟩,(R u1 Z1647 1),Z2371⟩,⟨⟨(R u76 Z448 76),Z3569,(R u76 Z448 76),(R u76 Z448 76)⟩,⟨Z1216,Z4084,Z1216,Z1216⟩,Z1800,(R u57 Z2496 57)⟩,⟨⟨(R u6 Z635 6),Z3787,(R u6 Z635 6),(R u6 Z635 6)⟩,⟨Z1379,Z4157,Z1379,Z1379⟩,Z2016,(R u118 Z2733 118)⟩,⟨⟨(R u65 Z826 65),Z3924,(R u65 Z826 65),(R u65 Z826 65)⟩,Z1522,Z2223,(R (R (R (R u121 Z2945 121) u122 122) u123 123) u125 125)⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3373,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨(R Z1051 u69 69),Z4033,(R Z1051 u69 69),(R Z1051 u69 69)⟩,Z1693,Z2401⟩,⟨⟨(R u76 Z503 76),Z3611,(R u76 Z503 76),(R u76 Z503 76)⟩,⟨(R u121 Z1260 121),Z4102,(R u121 Z1260 121),(R u121 Z1260 121)⟩,(R Z1851 u116 116),(R u121 Z2532 121)⟩,⟨⟨(R u70 Z674 70),Z3841,(R u70 Z674 70),(R u70 Z674 70)⟩,(R u76 Z1413 76),(R u57 Z2078 57),(R u120 (R u118 Z2794 118) 120)⟩,⟨⟨Z873,Z3946,Z873,Z873⟩,Z1552,Z2255,Z3158⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z3258 u123 123) u125 125),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z916,Z3966,Z916,Z916⟩,Z1581,(R Z2323 u125 125)⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3441,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨(R u7 Z1124 7),(R Z4054 u45 45),(R u7 Z1124 7),(R u7 Z1124 7)⟩,Z1741,Z2431⟩,⟨⟨(R u76 Z565 76),Z3697,(R u76 Z565 76),(R u76 Z565 76)⟩,⟨Z1312,Z4124,Z1312,Z1312⟩,(R u70 Z1940 70),(R (R Z2641 u116 116) u123 123)⟩,⟨⟨(R u71 Z726 71),Z3882,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1460,(R Z2138 u58 58),Z2843⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3303,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z951,Z3986,Z951,Z951⟩,Z1626,Z2357⟩,⟨⟨(R u65 Z403 65),Z3501,(R u65 Z403 65),(R u65 Z403 65)⟩,⟨Z1163,Z4071,Z1163,Z1163⟩,Z1777,Z2473⟩,⟨⟨Z607,Z3758,Z607,Z607⟩,⟨Z1354,Z4142,Z1354,Z1354⟩,(R u71 Z1991 71),(R (R u52 Z2668 52) u56 56)⟩,⟨⟨(R u76 Z784 76),Z3911,(R u76 Z784 76),(R u76 Z784 76)⟩,Z1508,(R Z2194 u59 59),(R u120 (R u118 Z2901 118) 120)⟩⟩,⟨⟨⟨(R u6 Z261 6),Z3325,(R u6 Z261 6),(R u6 Z261 6)⟩,⟨Z1017,Z4002,Z1017,Z1017⟩,(R u1 Z1656 1),Z2377⟩,⟨⟨Z457,Z3575,Z457,Z457⟩,⟨(R u57 Z1226 57),Z4089,(R u57 Z1226 57),(R u57 Z1226 57)⟩,(R u52 Z1811 52),(R u57 Z2503 57)⟩,⟨⟨(R u6 Z647 6),Z3799,(R u6 Z647 6),(R u6 Z647 6)⟩,⟨(R (R Z1401 u12 12) u32 32),Z4165,(R (R Z1401 u12 12) u32 32),(R (R Z1401 u12 12) u32 32)⟩,Z2042,(R u120 (R u118 Z2780 118) 120)⟩,⟨⟨(R u65 Z834 65),Z3928,(R u65 Z834 65),(R u65 Z834 65)⟩,Z1528,Z2228,Z3097⟩⟩,⟨⟨⟨(R u7 Z295 7),Z3380,(R u7 Z295 7),(R u7 Z295 7)⟩,⟨(R u6 Z1063 6),Z4037,(R u6 Z1063 6),(R u6 Z1063 6)⟩,Z1704,Z2411⟩,⟨⟨(R u76 Z510 76),Z3633,(R u76 Z510 76),(R u76 Z510 76)⟩,⟨Z1270,Z4106,Z1270,Z1270⟩,Z1883,(R u52 Z2557 52)⟩,⟨⟨Z682,Z3860,Z682,Z682⟩,(R u76 Z1417 76),(R u121 Z2096 121),Z2806⟩,⟨⟨Z882,Z3950,Z882,Z882⟩,Z1561,(R u76 Z2259 76),(R (R Z3183 u54 54) u58 58)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R (R Z3263 u123 123) u125 125),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z926,Z3970,Z926,Z926⟩,Z1585,(R Z2328 u125 125)⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3454,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨(R u7 Z1130 7),Z4058,(R u7 Z1130 7),(R u7 Z1130 7)⟩,Z1746,Z2435⟩,⟨⟨(R u76 Z569 76),Z3708,(R u76 Z569 76),(R u76 Z569 76)⟩,⟨(R Z1320 u122 122),Z4129,(R Z1320 u122 122),(R Z1320 u122 122)⟩,(R u70 Z1949 70),(R (R Z2645 u116 116) u123 123)⟩,⟨⟨(R u71 Z732 71),Z3886,(R u71 Z732 71),(R u71 Z732 71)⟩,(R Z1477 u125 125),Z2154,Z2847⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R u120 Z3307 120),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z978,(R Z3990 u32 32),Z978,Z978⟩,Z1633,Z2361⟩,⟨⟨(R u65 Z411 65),Z3517,(R u65 Z411 65),(R u65 Z411 65)⟩,⟨Z1194,Z4076,Z1194,Z1194⟩,Z1784,Z2483⟩,⟨⟨Z616,Z3763,Z616,Z616⟩,⟨Z1365,Z4147,Z1365,Z1365⟩,(R u71 Z1999 71),Z2719⟩,⟨⟨(R u1 Z798 1),Z3916,(R u1 Z798 1),(R u1 Z798 1)⟩,Z1512,Z2207,(R u57 Z2925 57)⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3333,(R u70 Z271 70),(R u70 Z271 70)⟩,⟨(R Z1027 u5 5),Z4006,(R Z1027 u5 5),(R Z1027 u5 5)⟩,(R u65 Z1675 65),Z2381⟩,⟨⟨Z466,Z3581,Z466,Z466⟩,⟨(R u57 Z1235 57),(R (R Z4093 u32 32) u45 45),(R u57 Z1235 57),(R u57 Z1235 57)⟩,Z1829,(R u121 Z2516 121)⟩,⟨⟨(R u6 Z653 6),Z3823,(R u6 Z653 6),(R u6 Z653 6)⟩,Z1405,(R u120 Z2049 120),(R u118 Z2784 118)⟩,⟨⟨Z845,Z3934,Z845,Z845⟩,Z1532,Z2235,(R (R (R Z3102 u116 116) u122 122) u123 123)⟩⟩,⟨⟨⟨(R u71 Z301 71),Z3386,(R u71 Z301 71),(R u71 Z301 71)⟩,⟨(R u70 Z1089 70),Z4041,(R u70 Z1089 70),(R u70 Z1089 70)⟩,Z1715,Z2415⟩,⟨⟨Z519,Z3645,Z519,Z519⟩,⟨Z1277,Z4111,Z1277,Z1277⟩,Z1895,(R u118 Z2586 118)⟩,⟨⟨(R u7 Z694 7),Z3864,(R u7 Z694 7),(R u7 Z694 7)⟩,(R u76 Z1421 76),(R u121 Z2104 121),Z2823⟩,⟨⟨Z892,(R Z3954 u32 32),Z892,Z892⟩,Z1565,Z2263,(R (R Z3207 u122 122) u125 125)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),(R (R Z3233 u59 59) u64 64),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z900,Z3959,Z900,Z900⟩,Z1571,(R u76 Z2268 76)⟩,⟨⟨(R u71 Z310 71),Z3415,(R u71 Z310 71),(R u71 Z310 71)⟩,⟨(R u118 (R u70 Z1099 70) 118),Z4047,(R u118 (R u70 Z1099 70) 118),(R u118 (R u70 Z1099 70) 118)⟩,Z1722,Z2421⟩,⟨⟨(R u76 Z557 76),Z3663,(R u76 Z557 76),(R u76 Z557 76)⟩,⟨(R Z1291 u58 58),Z4116,(R Z1291 u58 58),(R Z1291 u58 58)⟩,(R u6 Z1914 6),(R u52 Z2600 52)⟩,⟨⟨(R u7 Z704 7),Z3875,(R u7 Z704 7),(R u7 Z704 7)⟩,Z1450,Z2117,(R u120 Z2835 120)⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3296,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z935,Z3977,Z935,Z935⟩,Z1617,Z2343⟩,⟨⟨(R u1 Z377 1),Z3473,(R u1 Z377 1),(R u1 Z377 1)⟩,⟨(R u71 Z1148 71),(R Z4064 u32 32),(R u71 Z1148 71),(R u71 Z1148 71)⟩,Z1760,(R Z2459 u64 64)⟩,⟨⟨(R u76 Z575 76),Z3718,(R u76 Z575 76),(R u76 Z575 76)⟩,⟨Z1334,(R Z4134 u45 45),Z1334,Z1334⟩,(R u7 Z1967 7),(R u52 Z2655 52)⟩,⟨⟨Z768,Z3902,Z768,Z768⟩,Z1486,(R Z2168 u122 122),(R u120 (R u118 Z2888 118) 120)⟩⟩,⟨⟨⟨(R Z163 u12 12),Z3317,(R Z163 u12 12),(R Z163 u12 12)⟩,⟨(R Z999 u116 116),Z3995,(R Z999 u116 116),(R Z999 u116 116)⟩,Z1638,Z2367⟩,⟨⟨Z440,Z3563,Z440,Z440⟩,⟨(R u120 Z1204 120),(R Z4081 u45 45),(R u120 Z1204 120),(R u120 Z1204 120)⟩,Z1796,Z2488⟩,⟨⟨(R Z627 u69 69),Z3780,(R Z627 u69 69),(R Z627 u69 69)⟩,⟨(R Z1374 u123 123),Z4153,(R Z1374 u123 123),(R Z1374 u123 123)⟩,Z2005,(R Z2725 u54 54)⟩,⟨⟨Z814,(R Z3921 u45 45),Z814,Z814⟩,Z1518,(R Z2220 u123 123),(R u121 Z2942 121)⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3351,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z1043,Z4013,Z1043,Z1043⟩,(R u65 Z1684 65),Z2390⟩,⟨⟨(R Z495 u12 12),Z3596,(R Z495 u12 12),(R Z495 u12 12)⟩,⟨(R u121 Z1255 121),(R Z4099 u32 32),(R u121 Z1255 121),(R u121 Z1255 121)⟩,(R Z1848 u116 116),(R u121 Z2528 121)⟩,⟨⟨(R u70 Z668 70),Z3837,(R u70 Z668 70),(R u70 Z668 70)⟩,Z1410,(R u57 Z2067 57),(R u120 (R u118 Z2791 118) 120)⟩,⟨⟨Z863,Z3940,Z863,Z863⟩,Z1547,Z2252,(R u57 Z3116 57)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3246,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z907,Z3963,Z907,Z907⟩,Z1576,Z2304⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3425,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨Z1110,Z4051,Z1110,Z1110⟩,Z1731,Z2427⟩,⟨⟨(R u76 Z562 76),Z3690,(R u76 Z562 76),(R u76 Z562 76)⟩,⟨Z1297,Z4121,Z1297,Z1297⟩,(R Z1926 u54 54),Z2632⟩,⟨⟨(R u71 Z720 71),Z3879,(R u71 Z720 71),(R u71 Z720 71)⟩,Z1455,Z2130,(R u120 Z2839 120)⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3300,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z945,Z3983,Z945,Z945⟩,Z1622,(R Z2351 u45 45)⟩,⟨⟨(R u65 Z396 65),Z3489,(R u65 Z396 65),(R u65 Z396 65)⟩,⟨(R u71 Z1155 71),(R Z4068 u45 45),(R u71 Z1155 71),(R u71 Z1155 71)⟩,Z1773,Z2464⟩,⟨⟨(R u76 Z579 76),Z3746,(R u76 Z579 76),(R u76 Z579 76)⟩,⟨(R Z1346 u59 59),(R Z4139 u45 45),(R Z1346 u59 59),(R Z1346 u59 59)⟩,(R u7 Z1977 7),(R u52 Z2662 52)⟩,⟨⟨(R u76 Z777 76),Z3908,(R u76 Z777 76),(R u76 Z777 76)⟩,Z1491,Z2181,(R u120 Z2895 120)⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3321,(R u6 Z256 6),(R u6 Z256 6)⟩,⟨(R Z1003 u116 116),Z3999,(R Z1003 u116 116),(R Z1003 u116 116)⟩,(R u1 Z1649 1),Z2372⟩,⟨⟨(R u76 Z450 76),Z3570,(R u76 Z450 76),(R u76 Z450 76)⟩,⟨(R u57 Z1220 57),Z4085,(R u57 Z1220 57),(R u57 Z1220 57)⟩,Z1801,(R u57 Z2497 57)⟩,⟨⟨(R u6 Z638 6),Z3789,(R u6 Z638 6),(R u6 Z638 6)⟩,⟨Z1384,Z4159,Z1384,Z1384⟩,Z2022,(R u118 Z2736 118)⟩,⟨⟨(R u65 Z828 65),Z3925,(R u65 Z828 65),(R u65 Z828 65)⟩,Z1523,Z2224,Z3052⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3375,(R u7 Z285 7),(R u7 Z285 7)⟩,⟨(R Z1053 u69 69),Z4034,(R Z1053 u69 69),(R Z1053 u69 69)⟩,Z1696,(R Z2404 u45 45)⟩,⟨⟨(R u76 Z504 76),Z3613,(R u76 Z504 76),(R u76 Z504 76)⟩,⟨(R u121 Z1261 121),Z4103,(R u121 Z1261 121),(R u121 Z1261 121)⟩,Z1852,Z2537⟩,⟨⟨(R u70 Z676 70),Z3854,(R u70 Z676 70),(R u70 Z676 70)⟩,Z1414,(R u57 Z2080 57),(R u118 Z2796 118)⟩,⟨⟨Z875,Z3947,Z875,Z875⟩,Z1553,(R u76 Z2256 76),(R (R (R Z3179 u54 54) u58 58) u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R Z3259 u123 123) u125 125),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z919,Z3967,Z919,Z919⟩,Z1582,(R Z2325 u125 125)⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3443,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨(R u7 Z1126 7),Z4055,(R u7 Z1126 7),(R u7 Z1126 7)⟩,Z1742,Z2432⟩,⟨⟨(R u76 Z566 76),Z3703,(R u76 Z566 76),(R u76 Z566 76)⟩,⟨(R Z1317 u122 122),Z4125,(R Z1317 u122 122),(R Z1317 u122 122)⟩,(R u118 (R u70 Z1941 70) 118),(R (R Z2642 u116 116) u123 123)⟩,⟨⟨(R u71 Z727 71),Z3883,(R u71 Z727 71),(R u71 Z727 71)⟩,Z1466,(R Z2140 u58 58),Z2844⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R u120 Z3304 120),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u52 Z955 52),Z3987,(R u52 Z955 52),(R u52 Z955 52)⟩,Z1627,Z2358⟩,⟨⟨(R u65 Z405 65),Z3505,(R u65 Z405 65),(R u65 Z405 65)⟩,⟨(R (R Z1187 u32 32) u56 56),Z4072,(R (R Z1187 u32 32) u56 56),(R (R Z1187 u32 32) u56 56)⟩,Z1778,Z2474⟩,⟨⟨Z610,Z3759,Z610,Z610⟩,⟨Z1356,Z4144,Z1356,Z1356⟩,(R u71 Z1993 71),(R (R u52 Z2673 52) u56 56)⟩,⟨⟨Z789,Z3912,Z789,Z789⟩,Z1509,(R Z2195 u59 59),(R u120 (R Z2910 u116 116) 120)⟩⟩,⟨⟨⟨(R u6 Z262 6),Z3327,(R u6 Z262 6),(R u6 Z262 6)⟩,⟨Z1019,Z4003,Z1019,Z1019⟩,(R u1 Z1658 1),Z2378⟩,⟨⟨(R u76 Z459 76),Z3577,(R u76 Z459 76),(R u76 Z459 76)⟩,⟨(R u57 Z1229 57),(R Z4090 u32 32),(R u57 Z1229 57),(R u57 Z1229 57)⟩,(R u52 Z1813 52),(R u57 Z2505 57)⟩,⟨⟨(R u6 Z648 6),Z3803,(R u6 Z648 6),(R u6 Z648 6)⟩,⟨Z1402,Z4166,Z1402,Z1402⟩,(R u120 Z2043 120),(R u120 (R u118 Z2781 118) 120)⟩,⟨⟨(R u65 Z835 65),Z3929,(R u65 Z835 65),(R u65 Z835 65)⟩,Z1529,Z2229,(R (R (R Z3099 u116 116) u122 122) u123 123)⟩⟩,⟨⟨⟨(R u7 Z296 7),Z3382,(R u7 Z296 7),(R u7 Z296 7)⟩,⟨(R u6 Z1065 6),Z4038,(R u6 Z1065 6),(R u6 Z1065 6)⟩,Z1705,Z2412⟩,⟨⟨Z512,Z3635,Z512,Z512⟩,⟨Z1272,Z4107,Z1272,Z1272⟩,Z1886,(R (R Z2566 u54 54) u58 58)⟩,⟨⟨Z686,Z3861,Z686,Z686⟩,(R u76 Z1418 76),(R u121 Z2098 121),Z2817⟩,⟨⟨Z884,Z3951,Z884,Z884⟩,Z1562,Z2260,(R (R (R Z3184 u54 54) u58 58) u64 64)⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3291,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z928,Z3973,Z928,Z928⟩,Z1586,Z2329⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3469,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨(R u71 Z1139 71),Z4060,(R u71 Z1139 71),(R u71 Z1139 71)⟩,Z1748,Z2436⟩,⟨⟨(R u76 Z570 76),Z3710,(R u76 Z570 76),(R u76 Z570 76)⟩,⟨(R Z1321 u122 122),Z4130,(R Z1321 u122 122),(R Z1321 u122 122)⟩,(R u118 (R u70 Z1950 70) 118),(R Z2646 u123 123)⟩,⟨⟨Z735,Z3896,Z735,Z735⟩,(R Z1478 u125 125),Z2161,Z2849⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R u120 Z3308 120),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z979,Z3991,Z979,Z979⟩,Z1634,Z2362⟩,⟨⟨Z417,Z3519,Z417,Z417⟩,⟨(R u120 Z1196 120),(R Z4077 u32 32),(R u120 Z1196 120),(R u120 Z1196 120)⟩,Z1786,Z2484⟩,⟨⟨Z618,Z3773,Z618,Z618⟩,⟨(R Z1370 u123 123),Z4148,(R Z1370 u123 123),(R Z1370 u123 123)⟩,(R u71 Z2000 71),(R Z2721 u54 54)⟩,⟨⟨(R u1 Z804 1),Z3917,(R u1 Z804 1),(R u1 Z804 1)⟩,Z1513,Z2211,(R u57 Z2926 57)⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3335,(R u70 Z272 70),(R u70 Z272 70)⟩,⟨Z1031,Z4009,Z1031,Z1031⟩,(R u65 Z1676 65),Z2382⟩,⟨⟨Z472,Z3585,Z472,Z472⟩,⟨(R u121 Z1246 121),(R Z4094 u32 32),(R u121 Z1246 121),(R u121 Z1246 121)⟩,Z1830,(R u121 Z2519 121)⟩,⟨⟨Z656,Z3824,Z656,Z656⟩,Z1406,(R u120 Z2051 120),(R u118 Z2786 118)⟩,⟨⟨Z847,Z3935,Z847,Z847⟩,Z1533,Z2237,(R (R Z3104 u116 116) u122 122)⟩⟩,⟨⟨⟨(R u71 Z302 71),Z3388,(R u71 Z302 71),(R u71 Z302 71)⟩,⟨(R u70 Z1091 70),Z4042,(R u70 Z1091 70),(R u70 Z1091 70)⟩,Z1716,Z2416⟩,⟨⟨Z526,Z3651,Z526,Z526⟩,⟨Z1280,Z4112,Z1280,Z1280⟩,(R Z1900 u69 69),(R (R Z2591 u116 116) u122 122)⟩,⟨⟨(R u7 Z695 7),Z3866,(R u7 Z695 7),(R u7 Z695 7)⟩,Z1423,(R u121 Z2106 121),Z2824⟩,⟨⟨Z894,Z3955,Z894,Z894⟩,Z1566,(R u76 Z2264 76),Z3211⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),(R (R Z3234 u59 59) u64 64),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z902,Z3960,Z902,Z902⟩,Z1572,(R u76 Z2269 76)⟩,⟨⟨(R u71 Z311 71),Z3417,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨(R u70 Z1100 70),Z4048,(R u70 Z1100 70),(R u70 Z1100 70)⟩,Z1724,Z2422⟩,⟨⟨(R u76 Z558 76),Z3675,(R u76 Z558 76),(R u76 Z558 76)⟩,⟨(R Z1292 u58 58),Z4117,(R Z1292 u58 58),(R Z1292 u58 58)⟩,(R u6 Z1918 6),(R u52 Z2601 52)⟩,⟨⟨(R u7 Z706 7),Z3876,(R u7 Z706 7),(R u7 Z706 7)⟩,Z1451,Z2121,(R u120 Z2836 120)⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3297,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z937,Z3978,Z937,Z937⟩,Z1618,Z2345⟩,⟨⟨(R u1 Z379 1),Z3477,(R u1 Z379 1),(R u1 Z379 1)⟩,⟨(R u71 Z1150 71),Z4065,(R u71 Z1150 71),(R u71 Z1150 71)⟩,Z1763,(R Z2460 u64 64)⟩,⟨⟨(R u76 Z576 76),Z3719,(R u76 Z576 76),(R u76 Z576 76)⟩,⟨Z1339,(R Z4135 u45 45),Z1339,Z1339⟩,(R u7 Z1968 7),(R u52 Z2656 52)⟩,⟨⟨(R u76 Z771 76),Z3905,(R u76 Z771 76),(R u76 Z771 76)⟩,Z1487,(R Z2169 u122 122),(R u120 (R u118 Z2889 118) 120)⟩⟩,⟨⟨⟨(R u76 Z187 76),Z3318,(R u76 Z187 76),(R u76 Z187 76)⟩,⟨(R Z1000 u116 116),Z3996,(R Z1000 u116 116),(R Z1000 u116 116)⟩,Z1639,Z2368⟩,⟨⟨(R Z442 u12 12),Z3564,(R Z442 u12 12),(R Z442 u12 12)⟩,⟨(R u120 Z1207 120),Z4082,(R u120 Z1207 120),(R u120 Z1207 120)⟩,Z1798,(R u57 Z2490 57)⟩,⟨⟨(R Z628 u69 69),Z3782,(R Z628 u69 69),(R Z628 u69 69)⟩,⟨Z1375,Z4155,Z1375,Z1375⟩,Z2011,(R u118 Z2729 118)⟩,⟨⟨(R u65 Z821 65),(R Z3922 u45 45),(R u65 Z821 65),(R u65 Z821 65)⟩,Z1519,(R Z2221 u123 123),(R u121 Z2943 121)⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3353,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨Z1045,Z4014,Z1045,Z1045⟩,(R u65 Z1685 65),Z2392⟩,⟨⟨(R Z496 u12 12),Z3606,(R Z496 u12 12),(R Z496 u12 12)⟩,⟨(R u121 Z1257 121),(R Z4100 u32 32),(R u121 Z1257 121),(R u121 Z1257 121)⟩,(R Z1849 u116 116),(R u121 Z2529 121)⟩,⟨⟨(R u70 Z670 70),Z3839,(R u70 Z670 70),(R u70 Z670 70)⟩,(R u76 Z1411 76),(R u57 Z2072 57),(R u120 (R u118 Z2792 118) 120)⟩,⟨⟨Z868,Z3942,Z868,Z868⟩,Z1549,(R u76 Z2253 76),(R u57 Z3118 57)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3247,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z909,Z3964,Z909,Z909⟩,Z1578,Z2306⟩,⟨⟨Z315,Z3427,Z315,Z315⟩,⟨(R u7 Z1120 7),Z4052,(R u7 Z1120 7),(R u7 Z1120 7)⟩,Z1733,Z2429⟩,⟨⟨(R u76 Z563 76),Z3691,(R u76 Z563 76),(R u76 Z563 76)⟩,⟨Z1301,Z4122,Z1301,Z1301⟩,(R u70 Z1935 70),Z2633⟩,⟨⟨(R u71 Z721 71),Z3880,(R u71 Z721 71),(R u71 Z721 71)⟩,Z1457,Z2132,(R u120 Z2840 120)⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),(R u120 Z3301 120),(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z947,Z3984,Z947,Z947⟩,Z1623,(R Z2354 u45 45)⟩,⟨⟨(R u65 Z399 65),Z3495,(R u65 Z399 65),(R u65 Z399 65)⟩,⟨(R u71 Z1156 71),Z4069,(R u71 Z1156 71),(R u71 Z1156 71)⟩,Z1774,Z2466⟩,⟨⟨Z580,Z3754,Z580,Z580⟩,⟨(R Z1347 u59 59),Z4140,(R Z1347 u59 59),(R Z1347 u59 59)⟩,(R u7 Z1978 7),(R u52 Z2663 52)⟩,⟨⟨(R u76 Z778 76),Z3909,(R u76 Z778 76),(R u76 Z778 76)⟩,Z1499,(R Z2191 u59 59),(R u120 (R u118 Z2899 118) 120)⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3323,(R u6 Z257 6),(R u6 Z257 6)⟩,⟨Z1004,Z4000,Z1004,Z1004⟩,(R u1 Z1650 1),Z2374⟩,⟨⟨(R u76 Z451 76),Z3572,(R u76 Z451 76),(R u76 Z451 76)⟩,⟨(R u57 Z1223 57),Z4087,(R u57 Z1223 57),(R u57 Z1223 57)⟩,(R u52 Z1802 52),(R u57 Z2499 57)⟩,⟨⟨(R u6 Z641 6),Z3794,(R u6 Z641 6),(R u6 Z641 6)⟩,⟨Z1390,Z4160,Z1390,Z1390⟩,(R Z2034 u56 56),Z2739⟩,⟨⟨(R u65 Z830 65),Z3926,(R u65 Z830 65),(R u65 Z830 65)⟩,Z1525,Z2225,(R u52 Z3072 52)⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3376,(R u7 Z286 7),(R u7 Z286 7)⟩,⟨(R Z1055 u69 69),(R Z4035 u32 32),(R Z1055 u69 69),(R Z1055 u69 69)⟩,Z1698,Z2409⟩,⟨⟨(R u76 Z506 76),Z3620,(R u76 Z506 76),(R u76 Z506 76)⟩,⟨Z1263,(R Z4104 u45 45),Z1263,Z1263⟩,(R (R Z1874 u5 5) u45 45),Z2541⟩,⟨⟨(R u70 Z677 70),Z3858,(R u70 Z677 70),(R u70 Z677 70)⟩,(R u76 Z1415 76),(R Z2086 u45 45),(R u118 Z2797 118)⟩,⟨⟨Z876,Z3948,Z876,Z876⟩,(R Z1555 u32 32),Z2257,(R (R (R Z3180 u54 54) u58 58) u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R Z3260 u123 123) u125 125),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z921,Z3968,Z921,Z921⟩,Z1583,(R Z2326 u125 125)⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3445,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨(R u7 Z1127 7),Z4056,(R u7 Z1127 7),(R u7 Z1127 7)⟩,Z1744,Z2433⟩,⟨⟨(R u76 Z567 76),Z3706,(R u76 Z567 76),(R u76 Z567 76)⟩,⟨(R Z1318 u122 122),Z4126,(R Z1318 u122 122),(R Z1318 u122 122)⟩,(R u70 Z1944 70),(R Z2643 u116 116)⟩,⟨⟨(R u71 Z729 71),Z3884,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1471,(R Z2141 u58 58),Z2845⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R u120 Z3305 120),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u52 Z966 52),Z3988,(R u52 Z966 52),(R u52 Z966 52)⟩,Z1628,Z2359⟩,⟨⟨(R u65 Z408 65),Z3509,(R u65 Z408 65),(R u65 Z408 65)⟩,⟨Z1191,Z4074,Z1191,Z1191⟩,Z1780,Z2480⟩,⟨⟨Z612,Z3760,Z612,Z612⟩,⟨Z1359,Z4145,Z1359,Z1359⟩,(R u71 Z1994 71),Z2700⟩,⟨⟨Z792,(R Z3913 u32 32),Z792,Z792⟩,Z1510,Z2201,(R u57 Z2923 57)⟩⟩,⟨⟨⟨(R u6 Z263 6),Z3328,(R u6 Z263 6),(R u6 Z263 6)⟩,⟨Z1022,Z4004,Z1022,Z1022⟩,(R u65 Z1670 65),Z2379⟩,⟨⟨(R u76 Z460 76),Z3578,(R u76 Z460 76),(R u76 Z460 76)⟩,⟨(R u57 Z1231 57),(R Z4091 u32 32),(R u57 Z1231 57),(R u57 Z1231 57)⟩,Z1821,(R u57 Z2506 57)⟩,⟨⟨(R u6 Z650 6),Z3805,(R u6 Z650 6),(R u6 Z650 6)⟩,⟨Z1403,Z4167,Z1403,Z1403⟩,(R u120 Z2045 120),(R u120 (R u118 Z2782 118) 120)⟩,⟨⟨(R u65 Z837 65),Z3930,(R u65 Z837 65),(R u65 Z837 65)⟩,Z1530,Z2231,(R (R (R Z3100 u116 116) u122 122) u123 123)⟩⟩,⟨⟨⟨(R u7 Z297 7),Z3384,(R u7 Z297 7),(R u7 Z297 7)⟩,⟨(R u6 Z1074 6),(R Z4039 u45 45),(R u6 Z1074 6),(R u6 Z1074 6)⟩,Z1707,Z2413⟩,⟨⟨Z513,Z3641,Z513,Z513⟩,⟨Z1274,Z4108,Z1274,Z1274⟩,Z1889,(R u118 Z2573 118)⟩,⟨⟨(R u7 Z688 7),Z3862,(R u7 Z688 7),(R u7 Z688 7)⟩,Z1419,(R u121 Z2100 121),Z2820⟩,⟨⟨Z886,Z3952,Z886,Z886⟩,Z1563,Z2261,(R u118 Z3198 118)⟩⟩⟩,⟨⟨⟨⟨Z35,(R u120 Z3292 120),Z35,Z35⟩,⟨Z929,Z3974,Z929,Z929⟩,Z1614,Z2340⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3470,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨(R u71 Z1142 71),Z4061,(R u71 Z1142 71),(R u71 Z1142 71)⟩,Z1751,Z2440⟩,⟨⟨(R u76 Z571 76),Z3712,(R u76 Z571 76),(R u76 Z571 76)⟩,⟨Z1322,Z4131,Z1322,Z1322⟩,(R u118 (R u70 Z1951 70) 118),(R u52 Z2649 52)⟩,⟨⟨Z739,Z3897,Z739,Z739⟩,(R Z1479 u125 125),(R Z2164 u122 122),Z2850⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3309,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z980,Z3992,Z980,Z980⟩,Z1635,Z2363⟩,⟨⟨Z421,Z3522,Z421,Z421⟩,⟨(R u120 Z1198 120),Z4078,(R u120 Z1198 120),(R u120 Z1198 120)⟩,Z1789,Z2485⟩,⟨⟨Z619,Z3775,Z619,Z619⟩,⟨(R Z1371 u123 123),Z4150,(R Z1371 u123 123),(R Z1371 u123 123)⟩,(R u71 Z2002 71),(R Z2722 u54 54)⟩,⟨⟨(R u1 Z806 1),Z3918,(R u1 Z806 1),(R u1 Z806 1)⟩,Z1514,Z2214,(R u57 Z2927 57)⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3337,(R u70 Z273 70),(R u70 Z273 70)⟩,⟨Z1032,Z4010,Z1032,Z1032⟩,(R u65 Z1679 65),Z2387⟩,⟨⟨Z474,Z3589,Z474,Z474⟩,⟨(R u121 Z1249 121),(R Z4095 u32 32),(R u121 Z1249 121),(R u121 Z1249 121)⟩,Z1838,(R u121 Z2522 121)⟩,⟨⟨(R u70 Z661 70),Z3830,(R u70 Z661 70),(R u70 Z661 70)⟩,(R u76 Z1407 76),(R u120 Z2054 120),(R u118 Z2787 118)⟩,⟨⟨Z854,Z3936,Z854,Z854⟩,Z1534,Z2240,(R u57 Z3106 57)⟩⟩,⟨⟨⟨(R u71 Z303 71),Z3390,(R u71 Z303 71),(R u71 Z303 71)⟩,⟨(R u118 (R u70 Z1093 70) 118),Z4043,(R u118 (R u70 Z1093 70) 118),(R u118 (R u70 Z1093 70) 118)⟩,Z1717,Z2418⟩,⟨⟨(R u76 Z554 76),Z3653,(R u76 Z554 76),(R u76 Z554 76)⟩,⟨Z1281,Z4113,Z1281,Z1281⟩,(R Z1901 u69 69),Z2594⟩,⟨⟨(R u7 Z697 7),Z3868,(R u7 Z697 7),(R u7 Z697 7)⟩,Z1428,(R u121 Z2107 121),(R Z2829 u56 56)⟩,⟨⟨Z896,Z3956,Z896,Z896⟩,Z1567,(R u76 Z2265 76),Z3225⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R (R Z3236 u59 59) u64 64),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z903,(R Z3961 u45 45),Z903,Z903⟩,Z1573,Z2270⟩,⟨⟨(R u71 Z312 71),Z3422,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨(R u118 (R u70 Z1102 70) 118),Z4049,(R u118 (R u70 Z1102 70) 118),(R u118 (R u70 Z1102 70) 118)⟩,Z1727,Z2424⟩,⟨⟨(R u76 Z560 76),Z3677,(R u76 Z560 76),(R u76 Z560 76)⟩,⟨(R Z1293 u58 58),Z4118,(R Z1293 u58 58),(R Z1293 u58 58)⟩,(R u6 Z1920 6),Z2606⟩,⟨⟨(R u71 Z714 71),Z3877,(R u71 Z714 71),(R u71 Z714 71)⟩,Z1453,Z2124,(R u120 Z2837 120)⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),(R u120 Z3298 120),(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z939,Z3981,Z939,Z939⟩,Z1620,Z2346⟩,⟨⟨(R u1 Z383 1),Z3481,(R u1 Z383 1),(R u1 Z383 1)⟩,⟨(R u71 Z1152 71),Z4066,(R u71 Z1152 71),(R u71 Z1152 71)⟩,Z1768,(R Z2461 u64 64)⟩,⟨⟨(R u76 Z577 76),Z3721,(R u76 Z577 76),(R u76 Z577 76)⟩,⟨(R Z1344 u59 59),(R Z4137 u45 45),(R Z1344 u59 59),(R Z1344 u59 59)⟩,(R u7 Z1973 7),(R u52 Z2657 52)⟩,⟨⟨(R u76 Z772 76),Z3906,(R u76 Z772 76),(R u76 Z772 76)⟩,Z1488,Z2170,(R u120 Z2893 120)⟩⟩,⟨⟨⟨Z190,Z3319,Z190,Z190⟩,⟨(R Z1001 u116 116),(R Z3997 u45 45),(R Z1001 u116 116),(R Z1001 u116 116)⟩,(R u1 Z1644 1),Z2369⟩,⟨⟨(R Z443 u12 12),Z3566,(R Z443 u12 12),(R Z443 u12 12)⟩,⟨Z1210,Z4083,Z1210,Z1210⟩,Z1799,(R u57 Z2493 57)⟩,⟨⟨Z633,Z3786,Z633,Z633⟩,⟨Z1377,Z4156,Z1377,Z1377⟩,Z2013,(R u118 Z2730 118)⟩,⟨⟨(R u65 Z824 65),Z3923,(R u65 Z824 65),(R u65 Z824 65)⟩,Z1520,(R Z2222 u123 123),(R u121 Z2944 121)⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3372,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨Z1048,Z4032,Z1048,Z1048⟩,Z1687,Z2399⟩,⟨⟨(R u76 Z501 76),Z3610,(R u76 Z501 76),(R u76 Z501 76)⟩,⟨(R u121 Z1258 121),(R Z4101 u32 32),(R u121 Z1258 121),(R u121 Z1258 121)⟩,(R Z1850 u116 116),(R u121 Z2531 121)⟩,⟨⟨(R u70 Z673 70),Z3840,(R u70 Z673 70),(R u70 Z673 70)⟩,Z1412,(R u57 Z2074 57),(R u120 (R u118 Z2793 118) 120)⟩,⟨⟨Z872,Z3945,Z872,Z872⟩,Z1550,Z2254,(R u57 Z3123 57)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3257,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z913,Z3965,Z913,Z913⟩,Z1579,Z2311⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3428,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨(R u7 Z1122 7),Z4053,(R u7 Z1122 7),(R u7 Z1122 7)⟩,Z1736,Z2430⟩,⟨⟨(R u76 Z564 76),Z3696,(R u76 Z564 76),(R u76 Z564 76)⟩,⟨Z1307,(R Z4123 u45 45),Z1307,Z1307⟩,(R u70 Z1938 70),Z2639⟩,⟨⟨(R u71 Z723 71),Z3881,(R u71 Z723 71),(R u71 Z723 71)⟩,Z1459,Z2135,(R u120 Z2841 120)⟩⟩,⟨⟨⟨Z88,Z3302,Z88,Z88⟩,⟨Z950,Z3985,Z950,Z950⟩,Z1624,Z2356⟩,⟨⟨(R u65 Z402 65),Z3500,(R u65 Z402 65),(R u65 Z402 65)⟩,⟨Z1158,Z4070,Z1158,Z1158⟩,Z1775,Z2470⟩,⟨⟨(R (R Z602 u5 5) u45 45),Z3756,(R (R Z602 u5 5) u45 45),(R (R Z602 u5 5) u45 45)⟩,⟨(R Z1348 u59 59),Z4141,(R Z1348 u59 59),(R Z1348 u59 59)⟩,(R u71 Z1988 71),(R u52 Z2667 52)⟩,⟨⟨Z781,Z3910,Z781,Z781⟩,Z1500,(R Z2193 u59 59),(R u120 (R u118 Z2900 118) 120)⟩⟩,⟨⟨⟨(R u6 Z259 6),Z3324,(R u6 Z259 6),(R u6 Z259 6)⟩,⟨Z1013,Z4001,Z1013,Z1013⟩,(R u1 Z1655 1),Z2376⟩,⟨⟨Z453,Z3574,Z453,Z453⟩,⟨(R u57 Z1225 57),Z4088,(R u57 Z1225 57),(R u57 Z1225 57)⟩,(R u52 Z1805 52),(R u57 Z2502 57)⟩,⟨⟨(R u6 Z644 6),Z3797,(R u6 Z644 6),(R u6 Z644 6)⟩,⟨(R (R Z1400 u12 12) u32 32),Z4161,(R (R Z1400 u12 12) u32 32),(R (R Z1400 u12 12) u32 32)⟩,Z2038,(R Z2752 u125 125)⟩,⟨⟨(R u65 Z832 65),Z3927,(R u65 Z832 65),(R u65 Z832 65)⟩,Z1526,Z2226,(R (R (R Z3075 u58 58) u59 59) u64 64)⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3378,(R u7 Z287 7),(R u7 Z287 7)⟩,⟨Z1057,Z4036,Z1057,Z1057⟩,Z1701,Z2410⟩,⟨⟨(R u76 Z507 76),Z3632,(R u76 Z507 76),(R u76 Z507 76)⟩,⟨Z1269,Z4105,Z1269,Z1269⟩,Z1880,(R u52 Z2545 52)⟩,⟨⟨(R u70 Z679 70),Z3859,(R u70 Z679 70),(R u70 Z679 70)⟩,Z1416,(R u121 Z2093 121),(R u118 Z2804 118)⟩,⟨⟨Z880,Z3949,Z880,Z880⟩,(R Z1559 u32 32),(R u76 Z2258 76),(R (R Z3181 u58 58) u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z3262 u123 123),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z925,Z3969,Z925,Z925⟩,Z1584,(R Z2327 u125 125)⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3446,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨(R u7 Z1129 7),Z4057,(R u7 Z1129 7),(R u7 Z1129 7)⟩,Z1745,Z2434⟩,⟨⟨(R u76 Z568 76),Z3707,(R u76 Z568 76),(R u76 Z568 76)⟩,⟨(R Z1319 u122 122),Z4127,(R Z1319 u122 122),(R Z1319 u122 122)⟩,(R u118 (R u70 Z1947 70) 118),(R (R Z2644 u116 116) u123 123)⟩,⟨⟨(R u71 Z730 71),Z3885,(R u71 Z730 71),(R u71 Z730 71)⟩,(R Z1476 u125 125),(R Z2143 u58 58),Z2846⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3306,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z972,(R Z3989 u32 32),Z972,Z972⟩,Z1629,Z2360⟩,⟨⟨(R u65 Z409 65),Z3512,(R u65 Z409 65),(R u65 Z409 65)⟩,⟨(R u120 Z1193 120),Z4075,(R u120 Z1193 120),(R u120 Z1193 120)⟩,Z1783,Z2482⟩,⟨⟨Z613,Z3762,Z613,Z613⟩,⟨Z1360,Z4146,Z1360,Z1360⟩,(R u71 Z1997 71),Z2713⟩,⟨⟨(R u1 Z795 1),(R Z3914 u32 32),(R u1 Z795 1),(R u1 Z795 1)⟩,Z1511,Z2203,(R u57 Z2924 57)⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3331,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨(R Z1025 u5 5),Z4005,(R Z1025 u5 5),(R Z1025 u5 5)⟩,(R u65 Z1673 65),Z2380⟩,⟨⟨(R u76 Z463 76),Z3579,(R u76 Z463 76),(R u76 Z463 76)⟩,⟨(R u57 Z1232 57),(R Z4092 u32 32),(R u57 Z1232 57),(R u57 Z1232 57)⟩,Z1827,Z2511⟩,⟨⟨(R u6 Z651 6),Z3806,(R u6 Z651 6),(R u6 Z651 6)⟩,(R u76 Z1404 76),Z2048,(R u120 (R u118 Z2783 118) 120)⟩,⟨⟨Z840,Z3933,Z840,Z840⟩,Z1531,Z2234,(R (R Z3101 u122 122) u123 123)⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z3385,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨(R u70 Z1086 70),Z4040,(R u70 Z1086 70),(R u70 Z1086 70)⟩,Z1710,Z2414⟩,⟨⟨Z516,Z3642,Z516,Z516⟩,⟨Z1275,Z4110,Z1275,Z1275⟩,Z1892,(R u118 Z2574 118)⟩,⟨⟨(R u7 Z691 7),Z3863,(R u7 Z691 7),(R u7 Z691 7)⟩,(R u76 Z1420 76),(R u121 Z2102 121),Z2821⟩,⟨⟨Z889,(R Z3953 u32 32),Z889,Z889⟩,Z1564,(R u76 Z2262 76),(R u118 Z3204 118)⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3294,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z931,Z3975,Z931,Z931⟩,Z1615,Z2341⟩,⟨⟨(R u1 Z370 1),Z3471,(R u1 Z370 1),(R u1 Z370 1)⟩,⟨(R u71 Z1144 71),Z4062,(R u71 Z1144 71),(R u71 Z1144 71)⟩,Z1754,(R Z2456 u64 64)⟩,⟨⟨(R u76 Z572 76),Z3713,(R u76 Z572 76),(R u76 Z572 76)⟩,⟨Z1328,(R Z4132 u45 45),Z1328,Z1328⟩,Z1958,(R u52 Z2650 52)⟩,⟨⟨(R (R Z760 u12 12) u32 32),Z3898,(R (R Z760 u12 12) u32 32),(R (R Z760 u12 12) u32 32)⟩,(R Z1480 u125 125),(R Z2166 u122 122),Z2858⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R u120 Z3310 120),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z982,Z3993,Z982,Z982⟩,Z1636,Z2365⟩,⟨⟨Z427,Z3524,Z427,Z427⟩,⟨Z1200,Z4079,Z1200,Z1200⟩,Z1794,Z2486⟩,⟨⟨Z622,Z3776,Z622,Z622⟩,⟨(R Z1372 u123 123),Z4151,(R Z1372 u123 123),(R Z1372 u123 123)⟩,(R u71 Z2003 71),(R Z2723 u54 54)⟩,⟨⟨(R u1 Z808 1),Z3919,(R u1 Z808 1),(R u1 Z808 1)⟩,Z1516,(R Z2217 u123 123),(R u57 Z2928 57)⟩⟩,⟨⟨⟨(R u70 Z274 70),Z3339,(R u70 Z274 70),(R u70 Z274 70)⟩,⟨Z1039,Z4011,Z1039,Z1039⟩,(R u65 Z1681 65),Z2388⟩,⟨⟨Z490,Z3591,Z490,Z490⟩,⟨(R u121 Z1251 121),(R Z4096 u32 32),(R u121 Z1251 121),(R u121 Z1251 121)⟩,(R Z1846 u116 116),(R u121 Z2523 121)⟩,⟨⟨(R u70 Z664 70),Z3833,(R u70 Z664 70),(R u70 Z664 70)⟩,Z1408,Z2059,(R u118 Z2788 118)⟩,⟨⟨Z856,Z3937,Z856,Z856⟩,Z1545,Z2250,(R u57 Z3110 57)⟩⟩,⟨⟨⟨(R u71 Z308 71),Z3412,(R u71 Z308 71),(R u71 Z308 71)⟩,⟨(R u70 Z1095 70),Z4045,(R u70 Z1095 70),(R u70 Z1095 70)⟩,Z1720,Z2419⟩,⟨⟨(R u76 Z555 76),Z3654,(R u76 Z555 76),(R u76 Z555 76)⟩,⟨Z1283,(R Z4114 u45 45),Z1283,Z1283⟩,Z1905,(R u52 Z2595 52)⟩,⟨⟨(R u7 Z701 7),Z3873,(R u7 Z701 7),(R u7 Z701 7)⟩,Z1430,(R u121 Z2109 121),(R u120 Z2833 120)⟩,⟨⟨Z897,Z3957,Z897,Z897⟩,Z1569,Z2266,Z3231⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2458208 ok2458208)
