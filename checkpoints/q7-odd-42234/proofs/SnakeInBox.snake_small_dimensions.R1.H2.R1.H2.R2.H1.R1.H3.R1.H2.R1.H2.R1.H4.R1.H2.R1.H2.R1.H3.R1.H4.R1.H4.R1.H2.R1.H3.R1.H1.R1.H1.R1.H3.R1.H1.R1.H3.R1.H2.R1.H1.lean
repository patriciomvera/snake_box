import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H2_R1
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
private def s2461640 : Store4 := (node (node (node (node (node (node (lf 9518817198302440767492) (lf 196615) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 11879702699) (lf 1053962173398221003) (lf 1071986469458690250)) (node (node (lf 12013723795) (lf 15435874328) (lf 12013723795) (lf 12013723795)) (lf 105015642742935) (lf 121510330671253) (lf 15168323762)) (node (node (lf 14832607389) (lf 138551351017536) (lf 14832607389) (lf 14832607389)) (lf 106115557187741) (lf 121510733455517) (lf 3178773)) (node (lf 100616656707747) (lf 869299194305118384) (lf 13134568226422339960868) (lf 3424615))) (node (node (node (lf 1351813) (lf 1785991) (lf 1351813) (lf 1351813)) (lf 106114751783081) (lf 1695823) (lf 139104127639781)) (node (node (lf 117110136283283) (lf 11275206696) (lf 117110136283283) (lf 117110136283283)) (lf 35737953542185) (lf 122610110881991) (lf 8389501021)) (node (node (lf 8191210140627843104918) (lf 136353804124246) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 9298023808194401697948) (lf 17114587355) (lf 3473717)) (node (lf 22542605918217) (lf 1613893) (lf 13208364209916567371846) (lf 3539315))) (node (node (node (lf 1286277) (lf 12080021521) (lf 1286277) (lf 1286277)) (lf 12282388643) (lf 8781650092566125297862) (lf 69826572574823)) (node (node (lf 963870385950048390) (lf 139650057355316) (lf 963870385950048390) (lf 963870385950048390)) (lf 136902151184565) (lf 8120901717) (lf 17114710206)) (node (node (lf 12013887651) (lf 128658296356966) (lf 12013887651) (lf 12013887651)) (lf 106115691405471) (lf 14832836817) (lf 3547567)) (node (lf 1400875) (lf 1630279) (lf 1908841) (lf 3441023))) (node (node (node (lf 1695919) (lf 1187952) (lf 1695919) (lf 1695919)) (lf 103916265447573) (lf 14698602707) (lf 1144045712696787118)) (node (node (lf 837756402579759250) (lf 14631256122) (lf 837756402579759250) (lf 837756402579759250)) (lf 855787295844221082) (lf 120410684874907) (lf 3195139)) (node (lf 99517413531813) (lf 9371810785588751548574) (lf 15504023779) (lf 3408215)) (node (lf 4094009387) (lf 12101532535097922191368) (lf 8121098345) (lf 1785861)))) (node (node (node (node (lf 1204359) (lf 12080021511) (lf 1204359) (lf 1204359)) (lf 11745452199) (lf 6241755205) (lf 1071985919098699946)) (node (node (lf 7748434236364146507923) (lf 16912449560) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 855785096552431766) (lf 990909030104334484) (lf 16712007896)) (node (node (lf 6375596055) (lf 125358553464916) (lf 6375596055) (lf 6375596055)) (lf 139100906021045) (lf 16980353237) (lf 3522841)) (node (lf 127005875314855) (lf 869298094524989600) (lf 130307497681093) (lf 3359083))) (node (node (node (lf 319495) (lf 15436144742) (lf 319495) (lf 319495)) (lf 1466419) (lf 6375989319) (lf 139104127639725)) (node (node (lf 954862087049461892) (lf 100067638165556) (lf 954862087049461892) (lf 954862087049461892)) (lf 66524279119897) (lf 999917878962176198) (lf 139104127525053)) (node (node (lf 10625612834976808796176) (lf 15436824678) (lf 10625612834976808796176) (lf 10625612834976808796176)) (lf 1564735) (lf 14967038111) (lf 3408183)) (node (lf 89464347826477860678565896) (lf 6778626117) (lf 131407277777123) (lf 3449251))) (node (node (node (lf 1679517) (lf 12885426193) (lf 1679517) (lf 1679517)) (lf 6863008549520194945170) (lf 14027448525) (lf 69826438324303)) (node (node (lf 84628054252200188107210772) (lf 117659958689846) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (lf 1531963) (lf 136903762043093) (lf 8523849849)) (node (node (lf 55528088969251) (lf 139653412798566) (lf 55528088969251) (lf 55528088969251)) (lf 140200686117047) (lf 122060556402848) (lf 3490121)) (node (lf 96218878664867) (lf 6912925767) (lf 57731273498665) (lf 1187845))) (node (node (node (lf 270353) (lf 16912621692) (lf 270353) (lf 270353)) (lf 846776247694688404) (lf 14698569875) (lf 7584211025)) (node (node (lf 4093878293) (lf 12483166266) (lf 4093878293) (lf 4093878293)) (lf 1548349) (lf 990912328639266970) (lf 3449251)) (node (lf 6641602578041397330052) (lf 1581121) (lf 15772475619) (lf 3539287)) (node (lf 15906218155) (lf 1486230763086635074) (lf 128108608659625) (lf 15704563818)))) (node (node (node (node (lf 1597587) (lf 12483354682) (lf 1597587) (lf 1597587)) (lf 16040452263) (lf 15906480331) (lf 68726792478821)) (node (node (lf 46732801122323) (lf 102265856147496) (lf 46732801122323) (lf 46732801122323)) (lf 31339772813353) (lf 48934106488855) (lf 136904768684216)) (node (node (lf 12819112095) (lf 136353669906516) (lf 12819112095) (lf 12819112095)) (lf 106115557138589) (lf 139103053717709) (lf 3424553)) (node (lf 127005875364007) (lf 13356277955) (lf 130307497435301) (lf 3441009))) (node (node (node (lf 1368199) (lf 1106032) (lf 1368199) (lf 1368199)) (lf 3557187603) (lf 14966989007) (lf 1135037413930598572)) (node (node (lf 47830836387863) (lf 117659824472116) (lf 47830836387863) (lf 47830836387863)) (lf 66524279021593) (lf 999917328870719638) (lf 139104060407996)) (node (node (lf 12953329821) (lf 16913219708) (lf 12953329821) (lf 12953329821)) (lf 34638576148527) (lf 140202699612367) (lf 3522871)) (node (lf 128105521160359) (lf 125907840311491) (lf 131407277777063) (lf 3219847))) (node (node (node (lf 1302673) (lf 14362484822) (lf 1302673) (lf 1302673)) (lf 11363464596172608782356) (lf 5704933443) (lf 131407411994799)) (node (node (lf 1269787) (lf 128655075131446) (lf 1269787) (lf 1269787)) (lf 103916399648939) (lf 122610379350219) (lf 8523817025)) (node (node (lf 55528894308389) (lf 139653681234026) (lf 55528894308389) (lf 55528894308389)) (lf 105015911309471) (lf 1859683) (lf 3178833)) (node (lf 129204227498147) (lf 127008023109831) (lf 8121032807) (lf 11275378728))) (node (node (node (lf 1319057) (lf 12080021528) (lf 1319057) (lf 1319057)) (lf 11437260579666835947558) (lf 51133264076869) (lf 1007715)) (node (node (lf 10537361557) (lf 116561118134336) (lf 10537361557) (lf 10537361557)) (lf 33539064504349) (lf 68725718556701) (lf 3383707)) (node (lf 8412526040113757855876) (lf 96716463925156082222497824) (lf 15772442787) (lf 3375461)) (node (lf 12684992677) (lf 129206375243971) (lf 128108541542568) (lf 16644087928)))) (node (node (node (node (lf 303109) (lf 14228185172) (lf 303109) (lf 303109)) (lf 35737416622121) (lf 14832738501) (lf 62129722662989)) (node (node (lf 46732801187861) (lf 14631108648) (lf 46732801187861) (lf 46732801187861)) (lf 35737953558553) (lf 12617996333166656798742) (lf 8523833451)) (node (node (lf 14966579355) (lf 125358687682646) (lf 14966579355) (lf 14966579355)) (lf 139100905971885) (lf 69825364418591) (lf 3326257)) (node (lf 8486322024707362447494) (lf 13624729795) (lf 1062975421309026468) (lf 3391859))) (node (node (node (lf 9887797121271134814212) (lf 17046683655) (lf 9887797121271134814212) (lf 9887797121271134814212)) (lf 12550840499) (lf 16040714443) (lf 1135037413527748780)) (node (node (lf 118209782145171) (lf 128654940913716) (lf 118209782145171) (lf 118209782145171)) (lf 106115288719529) (lf 48934106603545) (lf 8523604031)) (node (node (lf 12013838499) (lf 15301738596) (lf 12013838499) (lf 12013838499)) (lf 69823216705567) (lf 9371950412022486253726) (lf 3277119)) (node (lf 8560081976655523119240) (lf 1026932878448541828) (lf 1071984270166999206) (lf 3441021))) (node (node (node (lf 1433735) (lf 15435874321) (lf 1433735) (lf 1433735)) (lf 101716973740197) (lf 14430150867) (lf 140203773452463)) (node (node (lf 120409073885339) (lf 139650191573046) (lf 120409073885339) (lf 120409073885339)) (lf 105015911276699) (lf 121510733373595) (lf 8389533761)) (node (node (lf 125905424130211) (lf 138555109113976) (lf 125905424130211) (lf 125905424130211)) (lf 140200551833775) (lf 6778806307) (lf 3473749)) (node (lf 129205167055019) (lf 1035945575865442438) (lf 62129454227497) (lf 12483338298))) (node (node (node (lf 10403094675) (lf 14227767320) (lf 10403094675) (lf 10403094675)) (lf 11437260579116744491030) (lf 12544200348022960848916) (lf 1666398938913718322)) (node (node (lf 12684894365) (lf 126456722931776) (lf 12684894365) (lf 12684894365)) (lf 68723839311925) (lf 16980353243) (lf 3162383)) (node (lf 56628540153895) (lf 106115691389105) (lf 13134568226422340206660) (lf 3506533)) (node (lf 1433647) (lf 129207314800843) (lf 109412288176133265261609002) (lf 17046741118))))) (node (node (node (node (node (lf 1204357) (lf 1105944) (lf 1204357) (lf 1204357)) (lf 11879702695) (lf 1679437) (lf 1071986469458690218)) (node (node (lf 14161207443) (lf 15704342552) (lf 14161207443) (lf 14161207443)) (lf 855785096552530086) (lf 990910679573217476) (lf 2039929)) (node (node (lf 8117414157133615939732) (lf 139650862661696) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 139101174472891) (lf 139103053766861) (lf 3375385)) (node (lf 127004935774371) (lf 869299194305118368) (lf 130307766132963) (lf 3457383))) (node (node (node (lf 1613957) (lf 15301640199) (lf 1613957) (lf 1613957)) (lf 106114751766697) (lf 5436465223) (lf 130307900350669)) (node (node (lf 117110136348821) (lf 136350717116456) (lf 117110136348821) (lf 117110136348821)) (lf 35737953542169) (lf 122609976631495) (lf 8389369917)) (node (node (lf 1318945) (lf 138552827412566) (lf 1318945) (lf 1318945)) (lf 9298023808194401632412) (lf 14967070879) (lf 3506485)) (node (lf 26940786647049) (lf 6778560579) (lf 13208364209916567371814) (lf 3375481))) (node (node (node (lf 1417349) (lf 12080783412) (lf 1417349) (lf 1417349)) (lf 12282388627) (lf 1712209) (lf 62129856897103)) (node (node (lf 963870386419851398) (lf 102266795671606) (lf 963870386419851398) (lf 963870386419851398)) (lf 136901614280873) (lf 5973385241) (lf 17114579134)) (node (node (lf 8338730055520019054755) (lf 15435956326) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 140200686117051) (lf 14832836769) (lf 3375433)) (node (lf 58827831877675) (lf 5839052867) (lf 62129454243941) (lf 1105925))) (node (node (node (lf 927837191354318982) (lf 16643981329) (lf 927837191354318982) (lf 927837191354318982)) (lf 846777897163571364) (lf 14430134467) (lf 1144045712428351662)) (node (node (lf 981871590655615122) (lf 125356808634426) (lf 981871590655615122) (lf 981871590655615122)) (lf 855787295844155546) (lf 999920078253867210) (lf 3219847)) (node (lf 125905692598437) (lf 9371810785588751483038) (lf 15772459235) (lf 3424599)) (node (lf 11879686315) (lf 12101532535098593296392) (lf 7584161833) (lf 1785989)))) (node (node (node (node (lf 1335431) (lf 12080701492) (lf 1335431) (lf 1335431)) (lf 12819226795) (lf 14027432139) (lf 1941613)) (node (node (lf 1220629) (lf 17046683672) (lf 1220629) (lf 1220629)) (lf 855784546461073558) (lf 990910679573102740) (lf 16712007864)) (node (node (lf 6375858207) (lf 126458065109076) (lf 6375858207) (lf 6375858207)) (lf 139100906021037) (lf 14832803997) (lf 3211553)) (node (lf 100617059360931) (lf 5033730115) (lf 130307766132933) (lf 3391851))) (node (node (node (lf 581639) (lf 15704342535) (lf 581639) (lf 581639)) (lf 3691421747) (lf 7449862223) (lf 139104127590605)) (node (node (lf 954862087519248516) (lf 102266661453876) (lf 954862087519248516) (lf 954862087519248516)) (lf 35737953443865) (lf 999917878962176150) (lf 16980476124)) (node (node (lf 106113677910173) (lf 15705260138) (lf 106113677910173) (lf 106113677910173)) (lf 35738356244535) (lf 17114587343) (lf 3424567)) (node (lf 97318121824421) (lf 6778691653) (lf 128108608643271) (lf 3473785))) (node (node (node (lf 1679533) (lf 12886089792) (lf 1679533) (lf 1679533)) (lf 1482805) (lf 114912791199888) (lf 69826438324271)) (node (node (lf 84628054252196339615170568) (lf 14631223350) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (lf 94905178124558541550665754) (lf 16711885015) (lf 8523849841)) (node (node (lf 55528894275619) (lf 15704391786) (lf 55528894275619) (lf 55528894275619)) (lf 140200686117039) (lf 122060556337312) (lf 3539273)) (node (lf 102816082665643) (lf 56630687948871) (lf 66528037642343) (lf 1089553))) (node (node (node (lf 401425) (lf 17046683665) (lf 401425) (lf 401425)) (lf 846777897163456660) (lf 8043744303020015894674) (lf 62129722499121)) (node (node (lf 6241361941) (lf 136351925076026) (lf 6241361941) (lf 6241361941)) (lf 35738222026805) (lf 999919527894007962) (lf 3482023)) (node (lf 8412490009117514285188) (lf 4362592317) (lf 15504007363) (lf 3277149)) (node (lf 11879686309) (lf 113813212455107) (lf 136904835915945) (lf 917509)))) (node (node (node (node (lf 1597603) (lf 12885426183) (lf 1597603) (lf 1597603)) (lf 16040583343) (lf 14027432133) (lf 59930565189709)) (node (node (lf 29139004497941) (lf 105564391079976) (lf 29139004497941) (lf 29139004497941)) (lf 31339772813337) (lf 12617996333166656897094) (lf 8523849851)) (node (node (lf 14966595743) (lf 138552693194836) (lf 14966595743) (lf 14966595743)) (lf 139101174472885) (lf 139103053717661) (lf 3457321)) (node (lf 6715398561535624495238) (lf 13624713411) (lf 1062977070778040516) (lf 3457393))) (node (node (node (lf 1630343) (lf 16643981319) (lf 1630343) (lf 1630343)) (lf 3959873587) (lf 16040730831) (lf 1067481769849749676)) (node (node (lf 47832447000599) (lf 14631206964) (lf 47832447000599) (lf 47832447000599)) (lf 106115288719541) (lf 1777753) (lf 139104060407996)) (node (node (lf 864779649745649808) (lf 17047437438) (lf 864779649745649808) (lf 864779649745649808)) (lf 34638576148511) (lf 140202699612319) (lf 3391803)) (node (lf 128104984289445) (lf 125908377182403) (lf 128108608413863) (lf 3375485))) (node (node (node (lf 1433745) (lf 1785873) (lf 1433745) (lf 1433745)) (lf 11363446580124630417428) (lf 5704933395) (lf 140203773485263)) (node (node (lf 32437673615379) (lf 12214730806) (lf 32437673615379) (lf 32437673615379)) (lf 103916399648923) (lf 122610379350171) (lf 8523751489)) (node (node (lf 55528894341157) (lf 16643981424) (lf 55528894341157) (lf 55528894341157)) (lf 140200551866551) (lf 6913040483) (lf 3375445)) (node (lf 129205167038635) (lf 963883583311200390) (lf 7047274537) (lf 12080021509))) (node (node (node (lf 1450129) (lf 12214255640) (lf 1450129) (lf 1450129)) (lf 11437260579666835947542) (lf 12544200349672429731908) (lf 811091)) (node (node (lf 12684861595) (lf 117660629778496) (lf 12684861595) (lf 12684861595)) (lf 68723570860085) (lf 1567320846287601692) (lf 3178765)) (node (lf 1368103) (lf 106115691421881) (lf 8634112179769926238370) (lf 3391845)) (node (lf 15906218149) (lf 129207314784459) (lf 136355080093864) (lf 16912449541)))) (node (node (node (node (lf 565253) (lf 14362001415) (lf 565253) (lf 565253)) (lf 62126769446953) (lf 15906480325) (lf 62129722662957)) (node (node (lf 83418980840616371454885892) (lf 125355600674856) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (lf 66524816023607) (lf 122610110882003) (lf 8523833403)) (node (node (lf 12819095703) (lf 126458199326806) (lf 12819095703) (lf 12819095703)) (lf 139100905971869) (lf 1576329145188204574) (lf 3375413)) (node (lf 8486322024707295297670) (lf 14161600707) (lf 1062977070777794724) (lf 3424627))) (node (node (node (lf 1286289) (lf 17046757502) (lf 1286289) (lf 1286289)) (lf 12148170915) (lf 14966972615) (lf 1957999)) (node (node (lf 118209782210711) (lf 12080513076) (lf 118209782210711) (lf 118209782210711)) (lf 136902151184567) (lf 8120901719) (lf 14093884496544365527102)) (node (node (lf 15235063971) (lf 136354743648356) (lf 15235063971) (lf 15235063971)) (lf 96114251527134608856825886) (lf 14967087321) (lf 3350935)) (node (lf 8560118005452542083208) (lf 1026937276495052932) (lf 1044962122311188646) (lf 3359103))) (node (node (node (lf 1695879) (lf 15436226662) (lf 1695879) (lf 1695879)) (lf 103915996995733) (lf 14698586323) (lf 1144045712696983758)) (node (node (lf 120407194820755) (lf 105565599039546) (lf 120407194820755) (lf 120407194820755)) (lf 105015911211163) (lf 122610245066955) (lf 8121098305)) (node (node (lf 99517413499043) (lf 139654620758136) (lf 99517413499043) (lf 99517413499043)) (lf 140200551833759) (lf 7181492323) (lf 3490133)) (node (lf 129205167022243) (lf 5436399685) (lf 8121032805) (lf 12885991488))) (node (node (node (lf 12013707411) (lf 14362001432) (lf 12013707411) (lf 12013707411)) (lf 105015777091763) (lf 12544200349672429617172) (lf 1859795)) (node (node (lf 14832378013) (lf 128655746220096) (lf 14832378013) (lf 14832378013)) (lf 68723570810925) (lf 14832853149) (lf 3211535)) (node (lf 56628540137507) (lf 106115691389089) (lf 13134568226422340206628) (lf 3539301)) (node (lf 4228243499) (lf 129207314768067) (lf 131407546245347) (lf 1187847))))) (node (node (node (node (node (lf 1335429) (lf 11274616839) (lf 1335429) (lf 1335429)) (lf 12819243183) (lf 5167996997) (lf 1071986469458493610)) (node (node (lf 12013756563) (lf 917528) (lf 12013756563) (lf 12013756563)) (lf 855785096552530070) (lf 990910679573217428) (lf 1693419987324829752)) (node (node (lf 2214846487) (lf 117661971955796) (lf 2214846487) (lf 2214846487)) (lf 103916399665325) (lf 139103053766813) (lf 3408153)) (node (lf 100617059377319) (lf 869299194305052832) (lf 128108474425541) (lf 3506535))) (node (node (node (lf 73735) (lf 15301927012) (lf 73735) (lf 73735)) (lf 797232803100295312) (lf 6376005711) (lf 130307900350637)) (node (node (lf 810733704834072708) (lf 138549740404776) (lf 810733704834072708) (lf 810733704834072708)) (lf 66524816023605) (lf 122609976631447) (lf 68726792364093)) (node (node (lf 35736342749209) (lf 139652339056726) (lf 35736342749209) (lf 35736342749209)) (lf 9298010295745849426076) (lf 14967038159) (lf 3522869)) (node (lf 89464347826474012186542088) (lf 55531042021443) (lf 13208337187768711561254) (lf 3408249))) (node (node (node (lf 1679493) (lf 12215001142) (lf 1679493) (lf 1679493)) (lf 12550824099) (lf 7583965263) (lf 62129856897071)) (node (node (lf 7896026205551422750854) (lf 105565330604086) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 136902151184553) (lf 66526426865689) (lf 140203706269886)) (node (node (lf 1351717) (lf 136354877866086) (lf 1351717) (lf 1351717)) (lf 106115691372719) (lf 122060556402896) (lf 3408201)) (node (lf 58827831861283) (lf 5839118407) (lf 66527500755045) (lf 1089543))) (node (node (node (lf 1187857) (lf 16644186232) (lf 1187857) (lf 1187857)) (lf 846777897163571348) (lf 14430134419) (lf 7584211053)) (node (node (lf 2214830101) (lf 126456320278586) (lf 2214830101) (lf 2214830101)) (lf 846779546229620890) (lf 999920078253867162) (lf 3350935)) (node (lf 125906229469349) (lf 9371810785588483047582) (lf 15369789635) (lf 3473751)) (node (lf 11611234469) (lf 12101532535098593280008) (lf 8121032745) (lf 15301910628)))) (node (node (node (node (lf 1597575) (lf 12214255623) (lf 1597575) (lf 1597575)) (lf 16040452267) (lf 13758980293) (lf 62129722712165)) (node (node (lf 29138736029715) (lf 98967321215016) (lf 29138736029715) (lf 29138736029715)) (lf 1515577) (lf 1761367) (lf 16711876792)) (node (node (lf 10805829787) (lf 128657088397396) (lf 10805829787) (lf 10805829787)) (lf 139100906021021) (lf 16980353229) (lf 3375401)) (node (lf 127005338427555) (lf 5570601027) (lf 130307766132901) (lf 3457387))) (node (node (node (lf 1122439) (lf 15704580202) (lf 1122439) (lf 1122439)) (lf 3959857203) (lf 14027448523) (lf 139104127590573)) (node (node (lf 1237015) (lf 105565196386356) (lf 1237015) (lf 1237015)) (lf 66524816023593) (lf 972895731106496662) (lf 16980476092)) (node (node (lf 10805829789) (lf 1785968) (lf 10805829789) (lf 10805829789)) (lf 69823350956091) (lf 17114587295) (lf 3473719)) (node (lf 101716168335525) (lf 55531042086981) (lf 128108608643239) (lf 3506553))) (node (node (node (lf 918828892453732484) (lf 14228267092) (lf 918828892453732484) (lf 918828892453732484)) (lf 29140480991253) (lf 1728595) (lf 140203773485287)) (node (node (lf 84628054252200188107210760) (lf 125356540198966) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (lf 105016045559979) (lf 16711885013) (lf 8523849793)) (node (node (lf 29140078370853) (lf 136355146301546) (lf 29140078370853) (lf 29140078370853)) (lf 140200686117023) (lf 122060287901856) (lf 3195211)) (node (lf 129204361732267) (lf 127007486173379) (lf 7584161895) (lf 1187973))) (node (node (node (lf 663569) (lf 17046839422) (lf 663569) (lf 663569)) (lf 1499191) (lf 1744981) (lf 7583965233)) (node (node (lf 6241624093) (lf 138550948364346) (lf 6241624093) (lf 6241624093)) (lf 68723839311931) (lf 1810525) (lf 3514795)) (node (lf 8412526037914533249156) (lf 35738356162593) (lf 15504007331) (lf 3342687)) (node (lf 12685025453) (lf 120410416455883) (lf 136904835899561) (lf 1089648)))) (node (node (node (node (lf 873787397950718084) (lf 12886007872) (lf 873787397950718084) (lf 873787397950718084)) (lf 8781505959783715651750) (lf 14832771277) (lf 59930565189677)) (node (node (lf 46731190542357) (lf 116559507521576) (lf 46731190542357) (lf 46731190542357)) (lf 66524279136309) (lf 12617996333166656897046) (lf 8389615723)) (node (node (lf 10671579287) (lf 139652204838996) (lf 10671579287) (lf 10671579287)) (lf 139101174472877) (lf 9298154428528259072156) (lf 3522857)) (node (lf 8486285992611741450374) (lf 14161584323) (lf 1062977070778040484) (lf 3482023))) (node (node (node (lf 2751668233) (lf 16644104312) (lf 2751668233) (lf 2751668233)) (lf 3959840787) (lf 13893198023) (lf 1135037413930401964)) (node (node (lf 47832446984211) (lf 125356405981236) (lf 47832446984211) (lf 47832446984211)) (lf 101717107974313) (lf 5973401685) (lf 2089087)) (node (node (lf 11208532131) (lf 126459138850916) (lf 11208532131) (lf 11208532131)) (lf 69823216705591) (lf 140202699579599) (lf 3440955)) (node (lf 128105521160357) (lf 125908377247941) (lf 131407143297191) (lf 3391869))) (node (node (node (lf 1695889) (lf 1786001) (lf 1695889) (lf 1695889)) (lf 11363464596172608667668) (lf 5839151171) (lf 140203773485231)) (node (node (lf 120407194837147) (lf 136351656640566) (lf 120407194837147) (lf 120407194837147)) (lf 103916399583387) (lf 121510733439179) (lf 8389599345)) (node (node (lf 95119098552483) (lf 16912449648) (lf 95119098552483) (lf 95119098552483)) (lf 140200551866543) (lf 7181475939) (lf 3391829)) (node (lf 102816082649251) (lf 1035941177349128326) (lf 66528037642341) (lf 12080685108))) (node (node (node (lf 1712273) (lf 12482723864) (lf 1712273) (lf 1712273)) (lf 11437233557518980268054) (lf 12544200349672429731860) (lf 811059)) (node (node (lf 14832345243) (lf 14631305280) (lf 14832345243) (lf 14832345243)) (lf 35738221977645) (lf 14832853205) (lf 3195149)) (node (lf 30239321546787) (lf 106115691421873) (lf 1876069) (lf 3424613)) (node (lf 15906349229) (lf 120410416439491) (lf 136355080077480) (lf 16912523388)))) (node (node (node (node (lf 1122437) (lf 14362402902) (lf 1122437) (lf 1122437)) (lf 91880723694654925561987088) (lf 15906611405) (lf 68727060930605)) (node (node (lf 99516339626131) (lf 126455112319016) (lf 99516339626131) (lf 99516339626131)) (lf 31339772715033) (lf 119311441748167) (lf 8255266875)) (node (node (lf 14966579351) (lf 128657222615126) (lf 14966579351) (lf 14966579351)) (lf 7084401006900703232156) (lf 14967070935) (lf 3391797)) (node (lf 1384489) (lf 14161633475) (lf 1892455) (lf 3473779))) (node (node (node (lf 1417361) (lf 1187864) (lf 1417361) (lf 1417361)) (lf 12148170899) (lf 16040714439) (lf 62129856929895)) (node (node (lf 819742003734659206) (lf 136351522422836) (lf 819742003734659206) (lf 819742003734659206)) (lf 136901614297257) (lf 5973401625) (lf 140203773386943)) (node (node (lf 11476983971) (lf 138553766936676) (lf 11476983971) (lf 11476983971)) (lf 106115691405495) (lf 14967087265) (lf 3408193)) (node (lf 8560118009301034123400) (lf 8412670172895966150788) (lf 1071984270166769830) (lf 3383707))) (node (node (node (lf 1433759) (lf 15704662122) (lf 1433759) (lf 1433759)) (lf 99517816152213) (lf 14295916739) (lf 1144045712696983726)) (node (node (lf 120409073901723) (lf 116560715481146) (lf 120409073901723) (lf 120409073901723)) (lf 102816351084699) (lf 122610245066907) (lf 3162371)) (node (node (lf 125905692565667) (lf 139654889193596) (lf 125905692565667) (lf 125905692565667)) (lf 7084410014100092207262) (lf 6913024067) (lf 3539285)) (node (lf 837765199746654370) (lf 4765294601) (lf 66527500738601) (lf 14228168788))) (node (node (node (lf 14161191059) (lf 1785880) (lf 14161191059) (lf 14161191059)) (lf 105015777091735) (lf 121510599237829) (lf 1859763)) (node (node (lf 12684861589) (lf 12885819456) (lf 12684861589) (lf 12684861589)) (lf 106115557187765) (lf 121510733455565) (lf 3260687)) (node (lf 56628540203047) (lf 106115557171361) (lf 13134550210374361710628) (lf 3359079)) (node (lf 4228243495) (lf 981897982156300482) (lf 131407546245323) (lf 1105937))))) (node (node (node (node (node (lf 1597573) (lf 11275395112) (lf 1597573) (lf 1597573)) (lf 16040468655) (lf 5436448837) (lf 1062978719843958954)) (node (node (lf 14161240211) (lf 16643981336) (lf 14161240211) (lf 14161240211)) (lf 828762948696850582) (lf 972894631594852500) (lf 136904835801273)) (node (node (lf 4228112407) (lf 14631469140) (lf 4228112407) (lf 4228112407)) (lf 103916399665309) (lf 14832804045) (lf 3490073)) (node (lf 127005338443943) (lf 869299194036617376) (lf 128108474425509) (lf 3539303))) (node (node (node (lf 188423) (lf 15435874311) (lf 188423) (lf 188423)) (lf 864788446912544912) (lf 5302214727) (lf 139104127639757)) (node (node (lf 954848892909928580) (lf 139649252048936) (lf 954848892909928580) (lf 954848892909928580)) (lf 31339638497305) (lf 118211661586583) (lf 14020088513050138345532)) (node (node (lf 35736342732825) (lf 15302606948) (lf 35736342732825) (lf 35736342732825)) (lf 9298023808193998979228) (lf 17114587351) (lf 3359031)) (node (lf 89464347826477860678582280) (lf 5704884293) (lf 13208364209916567142438) (lf 3424633))) (node (node (node (lf 1417373) (lf 12483436602) (lf 1417373) (lf 1417373)) (lf 12550824083) (lf 12396716465226540220432) (lf 69826438324327)) (node (node (lf 18143619768329) (lf 116560447045686) (lf 18143619768329) (lf 18143619768329)) (lf 864792845495992488) (lf 14564384981) (lf 140203706269886)) (node (node (lf 29139809902627) (lf 138553901154406) (lf 29139809902627) (lf 29139809902627)) (lf 106115691372703) (lf 999920078052524192) (lf 3457353)) (node (lf 10994520702001000833058) (lf 6912860231) (lf 7047274597) (lf 1106053))) (node (node (node (lf 139273) (lf 16912449553) (lf 139273) (lf 139273)) (lf 828761849185206420) (lf 14698569923) (lf 62129856946257)) (node (node (lf 4093911069) (lf 128655343566906) (lf 4093911069) (lf 4093911069)) (lf 855786745484361882) (lf 999920078253801626) (lf 3416479)) (node (lf 125906229502117) (lf 9371806279240076607646) (lf 15369789603) (lf 3490135)) (node (lf 12684992683) (lf 1663051) (lf 136904835916005) (lf 15436128358)))) (node (node (node (node (lf 1335443) (lf 12214919222) (lf 1335443) (lf 1335443)) (lf 12819226791) (lf 14832738507) (lf 68727060930667)) (node (node (lf 46730922074131) (lf 100066832859176) (lf 46730922074131) (lf 46730922074131)) (lf 35737953558581) (lf 48934106587207) (lf 136904768684216)) (node (node (lf 10805829783) (lf 14227996756) (lf 10805829783) (lf 10805829783)) (lf 106115557138605) (lf 16980353181) (lf 3408169)) (node (lf 127005875298467) (lf 5570617411) (lf 128108474179749) (lf 3285391))) (node (node (node (lf 1237127) (lf 917511) (lf 1237127) (lf 1237127)) (lf 3557187619) (lf 14027448519) (lf 1135037413930598604)) (node (node (lf 47830433718291) (lf 116560312827956) (lf 47830433718291) (lf 47830433718291)) (lf 66524816023577) (lf 999917878962077846) (lf 16980345020)) (node (node (lf 12953329823) (lf 16644784248) (lf 12953329823) (lf 12953329823)) (lf 69823350956087) (lf 140202699612375) (lf 3506487)) (node (lf 128104447402149) (lf 117111747289283) (lf 131407277777095) (lf 3187075))) (node (node (node (lf 9961593105864873607174) (lf 14362001425) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 11363464596172608782372) (lf 5839167571) (lf 131407411994831)) (node (node (lf 84628054252200188107194376) (lf 126456051843126) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (lf 105016045559963) (lf 136354006221012) (lf 8523817073)) (node (node (lf 55528357437477) (lf 138554169589866) (lf 55528357437477) (lf 55528357437477)) (lf 105015911309487) (lf 120960776274080) (lf 3342667)) (node (lf 102815948431523) (lf 127008023044291) (lf 62129454243881) (lf 1089560))) (node (node (node (lf 1187977) (lf 11274616856) (lf 1187977) (lf 1187977)) (lf 31339772698647) (lf 48933972369477) (lf 111225344864161882050265136)) (node (node (lf 10805813403) (lf 139650460008506) (lf 10805813403) (lf 10805813403)) (lf 33539064504365) (lf 68725718556749) (lf 3547567)) (node (lf 8412526040113556504708) (lf 4362575905) (lf 15772442819) (lf 3514795)) (node (lf 15906250925) (lf 120410282221763) (lf 136355080093924) (lf 16643981317)))) (node (node (node (node (lf 1089541) (lf 14227767303) (lf 1089541) (lf 1089541)) (lf 1450033) (lf 15906513101) (lf 68727060930661)) (node (node (lf 46732801155093) (lf 117659019165736) (lf 46732801155093) (lf 46732801155093)) (lf 35737953558569) (lf 12617969311018801217558) (lf 8389615675)) (node (node (lf 12819095707) (lf 14631485526) (lf 12819095707) (lf 12819095707)) (lf 139101174472861) (lf 1826911) (lf 3195179)) (node (lf 8486322021408760414342) (lf 15235326147) (lf 1044961022799544484) (lf 3359091))) (node (node (node (lf 79174032212100) (lf 16912539772) (lf 79174032212100) (lf 79174032212100)) (lf 12282405043) (lf 14966972619) (lf 9298226494919463764140)) (node (node (lf 47832447049751) (lf 126455917625396) (lf 47832447049751) (lf 47832447049751)) (lf 136901614297269) (lf 66526426882133) (lf 8523735135)) (node (node (lf 11476967587) (lf 128658162139236) (lf 11476967587) (lf 11476967587)) (lf 69823216705583) (lf 140202699579551) (lf 3522875)) (node (lf 6789194545579406164104) (lf 954875284410613892) (lf 1071984270166999238) (lf 3416479))) (node (node (node (lf 1302663) (lf 15302008932) (lf 1302663) (lf 1302663)) (lf 103916265447603) (lf 5839151123) (lf 140203773452495)) (node (node (lf 120407060603027) (lf 138550679928886) (lf 120407060603027) (lf 120407060603027)) (lf 105015911276715) (lf 121510733439131) (lf 8389599297)) (node (node (lf 99517145063587) (lf 17046683760) (lf 99517145063587) (lf 99517145063587)) (lf 140200551866527) (lf 6778806339) (lf 3424597)) (node (lf 129204361715875) (lf 1035945575395639430) (lf 7584161893) (lf 12214902838))) (node (node (node (lf 10134659219) (lf 12885426200) (lf 10134659219) (lf 10134659219)) (lf 11437260579666835849238) (lf 12544182333624451366932) (lf 679987)) (node (node (lf 10805813397) (lf 125357211287616) (lf 10805813397) (lf 10805813397)) (lf 35738221977629) (lf 14832853197) (lf 3260685)) (node (lf 30239724216359) (lf 106115691421857) (lf 55531981545509) (lf 3457381)) (node (lf 8707709976289488486564) (lf 129206509461699) (lf 109412288176133265261609034) (lf 17046683653)))) (node (node (node (node (lf 1220741) (lf 1785863) (lf 1220741) (lf 1220741)) (lf 106114751783085) (lf 8707854109071898132676) (lf 68726792429645)) (node (node (lf 117108525670547) (lf 128654135607336) (lf 117108525670547) (lf 117108525670547)) (lf 66524279136281) (lf 119311441748119) (lf 2072701)) (node (node (lf 14966841503) (lf 14362214486) (lf 14966841503) (lf 14966841503)) (lf 9298023808194401697964) (lf 14967070927) (lf 3424565)) (node (lf 31338833174565) (lf 8338874188302428700867) (lf 56631493189671) (lf 3506547))) (node (node (node (lf 1679505) (lf 11275477032) (lf 1679505) (lf 1679505)) (lf 12550856883) (lf 16040845519) (lf 69826572574827)) (node (node (lf 963857191810515078) (lf 138550545711156) (lf 963857191810515078) (lf 963857191810515078)) (lf 106115288703145) (lf 66526426882073) (lf 17114710238)) (node (node (lf 12013854883) (lf 139653278580836) (lf 12013854883) (lf 12013854883)) (lf 106115691405487) (lf 14967054497) (lf 3440961)) (node (lf 8560118009301034107016) (lf 1026937276964839556) (lf 1071983720075411622) (lf 3408255))) (node (node (node (lf 1695903) (lf 917521) (lf 1695903) (lf 1695903)) (lf 103916265447589) (lf 14295916691) (lf 1076488969238724782)) (node (node (lf 120409073868947) (lf 117660227125306) (lf 120409073868947) (lf 120409073868947)) (lf 855787295844221098) (lf 122610245001371) (lf 3187075)) (node (lf 125906229436579) (lf 9371810785588751548590) (lf 6913024035) (lf 3359063)) (node (lf 1053937981860438178) (lf 12101532535098593296452) (lf 7047258153) (lf 14362386518))) (node (node (node (lf 10403111059) (lf 15301640216) (lf 10403111059) (lf 10403111059)) (lf 105015642841255) (lf 119311307415701) (lf 1728691)) (node (node (lf 14832345237) (lf 136352327729216) (lf 14832345237) (lf 14832345237)) (lf 106115557187757) (lf 139103053766869) (lf 3326223)) (node (lf 96218610196643) (lf 7121298999747529801888) (lf 13134568224772871192612) (lf 3408231)) (node (lf 7449468967) (lf 1053955576194228418) (lf 131407546245291) (lf 1187975))))))
set_option maxRecDepth 524288 in
private def p2461640 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x210c0a283a108122afc04587af107908d622b82350cf12afe133867f09112af64348aaf8daa21823d7c2b102a2210c0a4814f09661fec3e480650626212c01a83a3019e000409387ae951321743aa8799012620fc0a7814902a2210c5518a990ee621942ee884d0aaa113c1c681450966015401f803b0f9a20f455784ed151209a4053801100fa01e41ff84e910a92abe55a8aaf08ea0e945524a8990ba1dcc049883f02a2210c5518865151221a4189884b09da01d403888550da2152c290886c951321342aa861115112a663b98aa315322134432885d0aaa2aac5444abb89da0e842444ab982f2169255bc45108a625ca55ac5550c260eb42bc4ab394fe152a557c5550af211ec239861315652a8e049883f0ee62a8c5574ab388a22a92558c7270f7a1c0a557c85d0aaa2aac2ef8578954f0c2443486d910c12a963fd87c900ca023c04a8972953f1a741198678871b08a411c86790d3a211a049c799028a21742aa857509661fec3e4807300de019401f803d154a216c55388650bd606e40df817303120a3416282c3108a212c421883d0296054c11588610c6618345578ab110a202cc54f8275071a115c39380010de21b7438186df01260ea45484ab189920eac4264a9f8cf21a5454f4aaf8ee6175c2bc4aad8aaa18342ea85789557183443043dd892e0f740654093824e024c0644aa98f621b82380c3c1092d026e380809a954f21842ba803f007a1b543198a9e954b1dcc42e85550aea00fc01e88610c6618342e185791546219436a8a9e95470eac550c4cd10992a7e4348a9d952e1aaa54dc07300e20a9414a8a7b1095281e04b8a069533131c4284a9789f2215254ac22d108d2a4e297885495231bcc01c4a8f8baa2182546c5170a952a2e227809708e92a262ed8a87875615e2542c9e30af12a0e03a80711503152c290885481331b7c04c4a7f8a3a215253ec3c9092529ee4228349070d29e604b825094ef1a14146838894eb0eac2bc89e108e50c861c9840d07790c7e1908047063d29ce22d84e494e3020405e41bd831206f24f3c31713cd29be20b84130b2529ae5358a6d8a1a18ac3554a6b93fa299a534c1310a1e1522533c6ab0d5a143c4f34a658d7e1b0c1a689a694c710641db4a6189962462527ca4f0bc6175c44d4a5f80e201d442884cb0a99297648c85c31235292652488071142018c2e68657113929262f185d3106229244a14a4f949e24e252bca530c5618b452b4a5b8b82008401185d30bbe1f9c3f28a598ac2165a52bc97b009a295618b86ae94a71aac356831512f529461538035019d293e2ef88a092f714144bd4a4d86921b0a525c31304c9292632b8062948f088c0df4a458f2a1d1a521c1f1009929064ec847a8ec71ea43b14a3f8f7a1d7a51ec21b03511ce63be87708dfb1bf43c787389477110c2a54a398892107a51bc3190d5928d62ad85cb14670f242d04a318ac61a02517c34914151bfe11c82fd04c51b9602786e50dfd28b617982ca942711845094a2b899628a6146868c944f19dc23b4a2587220f52511c3090d61288606f82e68e2b0c4c35746ef8dde1c52388c7a90e21273e4e987708037006c00c89ce93df0d244f74a1f8aa6168250ec5530b49282619e8a08943714d44cd4a19841e018a50bc2b70d1928461628a10942b0b04346471d8f6e1c72509c51d09552846265868c941f1d14506c7b70ee51e9e3b787068dd31ba43d34a0b8a4e1b0a504c23f0509281e2278476940b08dc15b828494071c840d28a018dd61c4a4ffc6790e361ef43cb49fd8c5a01324fdc5eb13b527e63db87b493ef132434649f58bd627ce161868a93e31b9c3bf49ef846e0acc14245d18ba21a124f4c45b13d127b61fd84ea93d7143c02649e989ea1392392c6ef0e49279e18a804c93cb1bb43ad457d8afa278e23b89e18eee1e543ac49df8eb627763b7872293b70b1434549d98f6e1d524ebc2c30d1d27564c7872093a71ef43dd49d18a5e12c24e7c5530af92736266868893970aec34549c985761a324e3c5e70d111d263768748938b1884356442b8796124c21585a093870b0434549c189961a224dfc313071126f611b82b7050d26ee18986ac937308b4179824e8efb1ef43be49b7875615f24dac5530af5268e20789a29367116426484aa9363165c2ca841b076d269e21e89a6935f196421e8062935b076c30449ab8aaa18342fc49a9830617ac2dd47898f7a1e224d3c21300c5269620884e89347104435549a18cfe0b4c272499f83960b8a4cec2d90d85266e32b86be82f7159c34040b7816e02d40bd499984e2168c4cbc72d132b1e543c1417b82f605f44b5c96b0001264e21c86be9323037c272498f8dd61dda4c6c0b304e5262e0bc82709307125423a89830ebd262620e8600930f1b9c38e8250930b15a434049838de21d4a4c0c5990b2617b40b4497f8002054c3d7497d88d2119c00a497b8a0601324bcc30d12e125de301860903ea104402646f580721b8c37a49758c7a168a04cc6dd00010246048809912e700043d7c0390dba1ebc37947518f7a1c9a37cc6f90f5e1d424b8c6290c4e01324b7c3f90a62138a4b6c3f5073d25ae02786e10f621bea4b4c6fb009d259e37487b892cb0e5c1c9860092c706242dd496182ae099a4afc95f127625142e1895292bf257c49a85cb1271257e2e285d51285) (q (ReplayFast.packedGroup 6 0x210a0a4c5c10719031629d8407018a21940a4884a8bcb08dc2b0868082931b6c43040c5909a21442038865096e031428b84ed00e601c401f803b107a1b9c37585210dbe145434285e51086025c371814901661d6c42286ed06921c8c1c282e906062a5412845e580e601c41898389057e1792375c05500a221b429c84f90dd51b9e25b844f00e601c43d187a50de21b9c3af87550dba0524422809710860acc4f7838910da0c4c375c6c910d11b7e0398071051a0a7c53d44078d1a2144426851709da20f42038843051a113c25c809702921d4c3aa86f10dce1d7c38786dd108a0aec15e884b107e1a2424985c10792216c2f3885710c200d40a88a3c880f0a342278a1705860b04422883d107e212c05984b9092a1d7c378870d0ea61a2401a86df080e215a36fc5c10bce216c43081790563086c0d340c5909a13b428b80c5108602b4428844f107a12e404b8982818b01443ff80c50562219450b80c2856302b4428844f00a21ffc25b84950ebe1bc43a987a308e6030c42884b70dd608f441e86f30756215c1338165107e0ac436f46f3851a0ad434285e58bca20fa375c0510ffe02fa062c0ad10a201443ff808b00ee031450b8865096e1b8e22789828dbf179434246dd81661252309c0b30de21d7c24a426184c209422eec4b300ea01c42a584ed080f0eac239419f833e019442e8555096601d4038886d0d32133441e884d012e113c1d589b710861dc43bb86f10dd61d7c3dd875908e613b4430863f151a125435d80ad01660ca45028844871b0e34203886d0b8b21a42bfc6cb10c1115e276854a880f21742aa8065071a21a4308857b0eee1bac3ac84b300ea01c4266884d089e0eac23984ed15010e8e290854a871b019442e8555071a2aac2bd438d8eee1bac3ac8575096600fc01e86330d5613b4266884d07560abe2278472855b01cc03782bd0379098651f871a846b11a40704219939e15ea0d1c63b0d7d067e42e84b300ca067c55041a1857a0a1a0cfc555089e0eac23b87590dd61ddc555857e8293113c23a4105831e16fa063c4f90d5d024e1ff84ea80cb21742aa814500ca1b9c382870f0e521cf43bf809310ca0524425819f020a20fc0a88843018e08e4133826301160c24265886910a220f41558219015a02cc422828506a61b3443640c78aaa0514082883f02a2210c41e884b107e211c0d0808b099621440a284b30556086456380ad0166098c42282e9137a0a140b983290d1617040d180c7034e086c43041a38556033c0d18370834305141338237108a0a5c41e8ac70469067e0a4884b0126219403286e70e520a340cf8843056e211441e81a1108e0cac1198273016608d626588508343024c43280650dce1ca40a4884b033e210c41e82b7108a0b0c41f828d0e0a051411c81a110a202cc10c808b154e09a20d0c093099621920cfc687051a0514039806f02a220fc15e81b9108a20f40b9822b04ea09c40598329065e21444368a930d850526049886502920b14160883f02a2210a0a4c85d028a155403286e70efe024c4328105107e054442186ff108e1ca4039807107120e1c189886910c20ca40a4819f108a0d24365886c833f08cc138829d10790526194819f0d9621b41a484cb108a214441e80b3024f08cc139410580e601bc0db81bf02e617042f5886112ea216a04dc6a712ce1dd2049c4b300ca1b9c3bf87a50126212c0a2809b10b6171434282af107903961e485a481372a3c342828d05360ab4422883f00e601bc0c481b68127051442e8abd012620fc2aa809b051a2a3c342409b80e601c403781b7037e05cc2e0868507120c4c421829515362114436818910b6191c2d1409380e601c40a885dd10860c4c53b406590ba15543b987990f6a024c41f815110862a8c43285dd1512041403282e904c2026c42582b306260bf44228869108e1a543088a9f0af21a9c2268aba81372a8c4328a8900ea01c436b88690da221b42848a8080cb20f4551886509662a64049883f0bba041414686850f5a1bb438387a30de21c9c544846d02a2210c0a48799028a21742aa87fb0f9201941348229046e0e34422845508ae02cc13a8001046a068436e80cd0dbe039404d4065954621942598a99012620fc2ee8105051a1a143d686ed0e0e1eac375874702a2210c0a4814f0ee621742aa87fb0f9201940458235016602bc42282b31096101c06781270746000436e86df0de600e430986e1875215e21d1c3a307860f82203c093006a20fa11ac28d043312cc01a80ca820b2a8c4328a99012620fc2ee815110860514259883d05621a143d187ad0de21bb43938707020a098c1358229046e022c42280b304ea0684065410595122a645518865012620fc3da879910ba0ba455f810510d21a5430886a6820b12cc2ee814502a2210c246883d05621a143d686ed0e0e1eac37587470e261e8c3788727029215543fd87c900ca01443ff83130612212c423869d046a00d456382670116028406780cb017e04140598845080e0f0c1e280010dc20a1c37181730df6069c10c804e880f00d42ee84b307c20f8c20387ae958f08a411b8845158b02cc561c32b04e52afe049883f02a2210c54c8a89154621942ee87990ee621742aa84b309da2af418983091096211c156869d0d0a1eb43768707046a2afc560c5790c161aaa55fc4ed02a2) (ReplayFast.packedGroup 6 0x1ef23dbc7cf0f6d1ec63f387b08f531f943d447a18fa21e823cfc7d90f3d1e6e3f1879a80c71f3403147998f9a1e623c7c7cb0f1d1cee00b873a805b007401640638f8e018a006c00d00c5002e005806280130024031401590620052408c81d0029203e40c80149017205400a4807901e0052401c83700291ffe41a80148ffb20ec00a47c3905a00523dec80b00291ede40180148f6320a400a47a9904a00523d0c80700291e7e40880148f37208400a47998ffe00523c7c7fd0029016602c801480af015c00a403380660052018c03100291cee3e1801480b7016c00a402f805e005238cc73b0e3100e63c780388e9b1ec43a647178f621c5a3cbc7a90f351dbe3db87988e671edc39947418f7a1e5a39bc7410e6d1c263a087088ecf1dbc3b346798f4219e23cec79f0cf11e6e3cd86788f2f1e5c33c46f78f3a19e201cc6f7007126b62b889ac809f190402747398aa61ce253ac5c714e902de01380b6810f02140434a658b9a2a6a049c469012528d60198a64935f18f451a473d84822b6a10ec5c90e7904a601989ae80d301a4094406b80d608724d4c56d1351111e036844695cb0b0437f4a71857e2b92512c0331449298e0118a62855b17ac156444b805e29c21e9c03307a50f5e01983d687b300cc1ec43d580660f521ddc0230775089603a844a814b007c05240a9803e02a2053c01f014d04ce0398224806f01c4099402d805a00da4d3c033134d02f601780bc817f00bc05f40c3805e030a060c02f018106660188198832700c40c943b780460eda055c01f0155089e039822682e300840b841978062065a0cdc031033506560188194877b008c1de43b980460ee21dfc023077d05be010816e82d700840b5416d804205b20b4c02102d11ed620687b48643008c1904afd87f2138a57dc3f90c0d2be60f7838895ef0fe42204af585262632579c3910b751e561628ade8f1b1e543c64af182e60f042dd471f8f521c7a3c5c7b70f152bbe077838295db07a40ef4aeb8a421b0a3afc3c90ebd2aa611580b3052609d4371849880032aa40004ae986061ab237ec13f027a0b7a321c1e505bd0cee2dd817304e9013e3218645009e1bf419d46f98df2013a573c1db05bd2b960b286fe95c714bc3634ae188c21a02090c12f01ba048256fc5ed0d1525de36589128e8f14d4361463185ce0b7c07989768c5f18bc0258630810f021c3a34add83120a0a165c233066a0b2a56dc18f05152b6602480470c652b5e22d84ff0d5e29cc1b0c4e303ea03cc4d1804c86bf0d8402e835e95ab02cc25e849695a7144c288804c93d714344f54ad18092012c18e4acf84ce098c07e80a6936326c4566c0230b2d29d62a98a7495130c4c5444acb852e08cc1958270959308a434047998f3219e230ec1790c3a168250cc03114312b1e00f8023090d2afe4108062957b0d6c3614abb8a4e1afa55cc22d0456230a557c45909921212552c1510ff61cf254cc4e509ce0e741ff49e18aa615544a0497d81e613a2379c3c90b8e19e437985a08ff7275412747b587260ffa39cc5a10e7215e2203c679080e124a3c1c01f004612223bbca9710d2019455788648eaf08b4127475586a60a2a30ec99704e1019642a84f910aa13d4032455f8b8615e2032c86914be019442d80c500ea01c4276884d089e1534259883d07921d5c42b88610b9a1ddc3c185a10ce215742af861d0f6e1d8424b86cb0ff621b230ec07300e21d543da847308ea1b641d38097154a212c421861d05820e2417486a68ff702cc42287fb0db2212a3c1c63b0c821afc4364777889e014c3ff877f0f061edc3ca87550eca11d424b808b012e02b40598843108a26f411b82b70d16099c2f6815f03291d5e1d585c708e61d643ca8777153621822e2c4d50d010196062806510aa2a8443684f90b8917763d4875680cb0194062819f80ea01c42a64149847e1a02032c0c50292158442b8a5f099a213422788610bae067c03286be8293297c0a48a97018a00f401f868b0c6a2a6435f885514be031401e87cd0ffe00fc266884d089e019442b85930b2a0edc4be8013072205a40d685ba80cb01944f085dc8eeb1ea43ba4a99807e00f454b863510c2014c02a86610b6e297c24687ff00aa0f4c1c8859310ae175c0cf497d84b2057c4be86808293179c0a4885694bf2a6443280c514bd2aae2ad86470e091cc63a0873095332a644304aa7810a0382551c63d0b412a8632686be953f08dc3404a9b8aa6185c5434a99952e1b544344a95875611ea549c4930b422a3e4ca876495130c241ae4a818b0e1a023c9c7950f2529fe11e868094f7116425449dd8ac205942f485968eb71d6c4ee825080cb1934430885d00ca175c53bc60d12cd27c605982990dba0cbc4f7c6e304e526fe0398071058226fa235c00f002611aa4e7c22d04a1260e17486ac92cf15542bd48478792125a049c01101be024a3fdc07300e20d243e4c2bb070d1eee266868c818b031427a88548f5f154c55c47ad8cc618023c0c23905c11dce31e875f8ab616823a3c6df0d011cf60a889b48e57179c33147278c1615e2389c77d0ea51c1e04b82528e0b05e42d140c594fe031237dc1790cf2168c379c9f10f311bc63e086ed8f521caa375c7a90f011b9e01e87cd027205a2371c7670ede1cba36fc00f002215ca203c7610f6e1e621c6c097056e))) (q (q (ReplayFast.packedGroup 6 0x2d043db4c21822e0d7260fc00500060c4c1818248983719fc2648ac696832c0c3ec87d70452001c0028003106e1a3418984b30fb60cac14c8b410a2e307460d880a983b1f340038005000602cc139872f0ece2d84403897d0f35306e003800500063066297879a96831f5c581883706261f6c14c87d906561a2c34682290d7e132c26687df0fba113c05982730e521cbc3b38ad507921f9c2f3864d0fca1fa434e8b40982f00dc29f81110d852f162638bc492cf054c4b34c158c4a188c02646378092011c31b4c13892e2a3c2d2436d82f202cc1e485d3006a2b543b2876914021c2439881a7019a0db413b4c11879212f401a8ad5173e0f8a607c31906360132521c6ad0d5616540808a42981b09cc605c7310cf130264be84ff0d5e1aac185830d083601325d9c44f09722eca603c44f0972025c3ad8476980b1dfc2d1498789722a2a2e4c9870e51087617081e705cd013e11585c30aa608742e481790ee20be43be87510b4609d41388107009d2bb63c082e504162bb2601c1650b2930062aa8bcf14ed208622d8bdd09ea2e3c272882109d12fa628486ab0d5e07d45f4804d082e15142a7837d0227044c01b4be981f203f45f44bff86a60b7a5fecbcf0af125fe0a5897e97f70adc1414bf9822a02f25fbc56b0ada1f0a22ac429021625a20fec27303fa09d21e1c4550786125a5fac189057a06ea4bac55b12e92ca633e8b2897e7002c006802e97e3007c011848a97df12b421d8a2490ab13344e447e389f221543f189ea97db12dc5b04beb8e121da253cc2a314f12fa6284848b0a9e1524218841304492f9e227889497cb07d418e4be389862dda5f0caaf090e141c5efc39107712f7622d84f509092f6e2ec8a7697b31abc5ebc4f90fc52f5628786ae97a715242a78431044929de0a88a7697a3277c23b480f977618844074315967a143c18a4bcf931e1bda5e6c0250052208c0a881a4979701c403a8a5f0a9527f631589fc97932eec49587e914ad2eee5dd819f8ac6188401080230b310316062819e978f007c01187dd0a12122a062c07100ea03142a74bc588b2121218acb3d15ae0c544f54bc394d2000c3f184f908c22ef4272812f01c12f060158027092d2efe2ad876e977b13e428e85489777271418b8a6a977318342bc4bb793ce1aba5dac12f07092ece04b8476976316843398492972309045c84baf82f22ce25d6c393175710341dc4ba9973e0f7a5d3c40d09d12e961db859897470a9c53c4ba1811611342434b9f947e1d0a5cec43507fd2e4e5c984e2973711a41218680973325342aa893a972f09045cac5710d012e4e08c84e8832306442df4b9183160a0a5c7c0f100f2029219cc6210d610cde19c833712d12d261198b48971b210c004800d00161ef25c5c00b0f412e2600587fc970f1c8c3d380ca970b0ecc2414b83932a1bda55bc4ff0d561abc22d8ab706c12e062aa88b896ff22ec32088b696fb22e431f88ba96f713b417486ae96f31abc356862d12f52dde1d583e096eb15642ab800096e704f40ee4b7194aa25c45294b6f889e24925b6c903065623625b5c7410ee215ea5b4c3ab0b012d9e49c863f126d2d962aa891c94ab141452a4b638ae207443014b61889e12525afc00d001200c25aec03507c92d6e0a88580956f0c5c4f389a3083613a455b848886c31abc355836109c92b5e4b886ac92fb13fc35786ab03ea116c3c18ad712fa1884315804d01e603f4274848916b310dc3da497d89fe1abc35581f508b61e0c56b897d01fa01344d184e9156f01e458c497d83ea116c27f87830912106c1dc804d072625f20a6c0cb0e121e1a0a3c147029a2ada229c9d504a511462f38a5881331144229809896af13243444b558b2e164c0f9816896a718fc4964b518742051452c4b4f83262d36009813513612d2e1e48a9296930cd41394b47887a0f4a5a2c5610bce16da5a1c5610b252d062aa876e94cf02b414245138ff221b44a889030a232cf4289851112e2299a55fc855157d2cfe2a98555125219344954b3d8d561abc18b8970903b0bac40e4b3b8d36238259cc23304e12cde0e68604966b076c3184b3381460c441324b318232038a597c20d0422050a596c18d0b7d2cae03084371653182440a81dc964f1a5c34a88e6964b10ec21b839e964700cc01784ac96431a544954b1f80be10ec05e84ac963b0cb419a88c4962f2c5c4a88611127d2c6e31e85f6963304640704b1792a224fc58ac5550af12c16582894b0c2224e2566c02115991ebe49f88a712921ebc46c4b138042007c1334b118ae208ec3404b0f8d2e1a4c4774b0d823a02fa585c6e304e92c262b585b6960f2c1c447829910dd2c1e155829710e52c163078617126d2c0e001800504912c0643e80b311952bfe24380ff09052b6e11e845f0d0120a606284fd10512a9634b88e0953704cc0f781e30c0526e61c983af106120ee02480e0906f008400f826a906b00cc01885be9063180440a8638902304dc408482d82a226e2414c4d10a022054026482584ce09940f8816a9043116c1fd83f309a20ee4241481d845a0a840a8824e90330fec1cf48158c0207a4304481183ca05a22e4c5c91549203e03286aa802b1fb400a480b8fbe2042403c7dd101d200e3ed880a8fff1f5c40347f58fea200a3fec7f10ffd1f1e3fc87fc8f871fa43e147bd8faa) (ReplayFast.packedGroup 6 0x1e8400a80e70fb6086c02787fb0bce1ec40a787f50cfa00840228c1b174a18843f4863d0ab6182c2e087dd049608a40218041028e0dac3ff823f0fb20c7417586af04a213b4390847b0f26265433783db0b410dae0bc85a30efe1e1c38e873104a20dac1384147800e001400184550fca17b43d080e70fb61fec114875d0e121c94128836f14a21f3a073c04f000e001400184550fca17b43d087fb002a179c3d8814f0fea19f4010804518362e9431087e90c7a156c2e087dd0f9e28441d389a10986025c11487cb0f8a005c3eb8c1f02f21abc2d184ed0efe1e144ec871d0f4e11d4128825314a2039c0a34a11809e306c3ee87cf0986025c0038005000611543f280150bce1ec40a787f50cfa00840228ba50c421fa431e855b0bda1e842e08a110fae307c0bc86af0b4613b4520877e9423013c4d0c4cb13911fee15387ce88ab013c515804f18361f7422a87cf0986025c1d585c100060014003814f0fea08a43fd897302a228443e84973875626dc129867317a111563ed897308aa1fb24b9c2a30f9d11560278c1b0fba0eac2e08003000a001c0a787f5045211542f587b10aa61edc04b84c30ff615e430586ab0d5a13b4174875b08f51fee11487790ef62794392825116f611ea22ac04f18361f742ba85c100060014003814f0fea08a43d085f102a211543bd8725049e0ba4352cc350d5d11561d5824b0cfa010c0208007000a01140018b5b14ee182c3e186ab0d5a0c7416886030c0e193c27c83fc829f013c60d87dd08aa1f941d589a11452053c2e08229000e0014001868d0ff60be440187cf058a025c26187a11882054435284530b011fee0278c1b0fba11543f283ab1452053c2e08229000e001400180150c2e25cc2f587a102a21fec5ad4973800e00140018015009e306c3ee84550fca0eac0a787b10be229943bc87b713ca025c4b944559342053c00380050006179c00a8455009e19fc00389c9163e12ac254844b00be0f5258fc67f000e000c58f852907aa112c2564c41800e001400183ab08f61d643ae898f0e4a094c0a887d10bd600545f5ca650f6128a64d08a28979f1b2c00a49a18996013a4b9c04f18361f7433f8007000a000c15e87b7098611ec276879b0a3a13942658bf9095507f62ab855912e5053e4e0804f829e1f9402787ec829f00140018007029e1ef40fe87dd0f6e025c3ef84b913421fd42278bcf045219f401180210b2e179c2f687b10f4200d41e48c3f17460bcc3cf823f0fae02cc56a8beb019530fe1e480350b82025c25c844f0e421c6c3918a45147e27943d383e314fa11d4528866d8886145c27681230a95013e0028003000e053c3de81fd0fba1edc5e787df045219b40018005000e26843fa8617029e1ef40fe87dd0f6e025c5e7822905f2013c40187e713f61e840a885d904a60eac390898f16b52e1e5c38252809f000c003800513421fd40a787bd05e61e7c11f87d705f2200c1748617179e1f2c3e286cb009e1fe43e88c2b06860b14296852b07020884031466d8756301a22ac6d90fb5053e3e781fd029e1f720fec67f099a2b1a0a7c2290fbe08dc3eb80b3179e08e43ec81fd05821f6c19582730e5e1d9c39489d90e62001c002800305861e844d087f50d2e113c25c8679092e0f0422a8689029e1f942f3836d0f61053e25c814e88ab001c00280030f421f5c5e787df0cfa1a1c56687e506da15543f387c30b6e16ec328819283fb000c002800713421fd411c87d90d2e08dc3eb8bcf0fbe08a4345868d0b8212cc26687dd089e11543a9870d029e1f942f385ed0f621e8400a803502f2304433681a6829f113c2e087cb0f8a001c002801700060eac61f87e70bd61e8400a861717fa155c2ac81fd0b02053c23b82af012a023c277897288ab08dc3eb80b304721f641148751147e09cc36e8329066a145c36187f883fb113c05987cb0f8a005c3b887790ea228fc4f2827303fa1b7456a847708aa023c0004c3f8aa60f2461cc79d186f1d9c56a4bcf8006001400389a10fea1f7c114804300820a3461b87d5047208dc41b87d90fae0c8c34b8a15099a1edc3ee829d089e1f4456f89fb0fca1ec45e78014986f1f3c0018005000e26843fa828d0fbe08a414982a3054e1ffc40187d1047e215456f89fb0fb21f743f287b1002a1a5c2278bcf8aa62f3c53249a18fbe08a433f80430082001c002800317ae1e0c35586af0fba182c174844f186e1a2c34685c109661edc4d087ff046e08fc3de831d012e30e415387d115be27ec3f287b10756154c5424c39812e170400380050006301c12883ab0e421f944ca85e70c421ec400a87e916830f243b949a18d1a12cc35782e9045219fc0038005000609b40598c1f0fb60a644d087d504721f645a0832b0ff23074139869b0a2e1ca43cd873309ca034416549a184da307c3ed829905d219fc3c187dd0452001c0028003049609841248517134130de0038005000630dc3cd4261889e12e404b82610db930de61c8bd70d5e000c0028c37183e1f6c00385210ff230f63698014987712e44f84c39800600145eb86af04ae30dc1248007134326843cd4c3784ae010c020823f05760c7261ac4f90f3530ce3ff82370fa930c627f879a985f14cc3cd4c2d8a621e6a615c3430d8530a61d683a512e5309e2ad8a92984b10dc2744c23800e00140018b0304ae)) (q (ReplayFast.packedGroup 6 0x30124b9c17907922aa241bc1510bbe25ca407c1930b7d1f9e21a85be8ae7116c24440e781ce15cc3f3436b900e14241b547e7800e001400187fd0ff21b3c00a47d988b22b1a2b9c7d701ce1fe40018005000e1e443fa80050006001c51487bd0fb21a6c19a82330ae61f4441b87e709961f7c3db879b0166025c063827305d217223f3c0050006001c51487bd0fa215cc3db80970fce1d0438d825105d22f623f3c7d1000a000c0038a290f7a1edc04b89990f86203c3f285530fce27ec3d08a4f02a2130c12989d512e526662aa855b0fca271c3f348378fa2001c0028003089e202c3cd84cb0a3a2f0a3e8c007000a000c40384cd178d1e46073866e8df71b243fe466f8ff2001c0028003179d039e0038005000619bc37d80e687170e2c1f440e781ce1b023c1c73104e91bee1a5834d185a018a337c0e70d7d15ce14987ce8abb0dec2a4436b8f36116c3c140b78b42169c2ae80b684f70d3413d432387922b5213dc52d0d85053e2ec8c0081cf053c0738217869a1b0a0a7c7d7029e018410686550cb2081c10882170646001c02283ff04f61134011801f000e00140018491100e2b1c29d848886471fa41b58323000e000c00287b1002a0074010866f0ae6160c0dc87a10537173c14d457386d60c8c0038003000a1ec400a80230042166c2e086fb000e001400186d50ae61fd2337c007000600143d887e906d60c8c00a804300460114010866f0046001c00280030042165c2e086fb0ae717042ad88370ede1e945088684842f1f5c0a7820d0cb2084400386550fd200142b9879106d60c8c31d821686d7013c003800500061a5434e87f5159a1e7a10bc7e5000e000c00287b1002a1f5c4cc87d1100e11643ef836b042e1fc23e8c5c30ab6001c0028003042e1dbc3fe87a5106e1f443424999809e1a023e8c4c50f6d1e46027844d0d01124600380050006113c581414f8fae010c0028063087e10f421c86570ca6066c0ef814f04f6001c0028003002a1ec42e687e90c76013c021804506461e4431a8acd0fb21a740038003000a1ec42ad86c30c76001c0028003065226643e887950ffa20dc33c876f0e621dfc3d282730b421a140568491096612bc405499982f226bc4cc4acd868629de18182de9453013c00f8021062609a2508c4b309822f1a41bc04f051a0a5441b49af809e0a34148883796261f523c8c55b004600740038005000600842cd85c10f221fd4356830306261b0c3ec87bd06520dd41b981b70f4205e414885a30ff7265c59c47918b82001c00280030d2a1b5437dc7f10f2a2842191c007000a000c119832306861e7a13dc041000609ea337c6350b31053e03186530fd2001432b819b000e000c3d88015087210fc31d87d700821f940a787f10cde09ee361827b06860382337c6c306861f64119869d042f18342e1855b003a008414d87970ede2ff43e887910efe0b142d081b7042e0f6e1ed866e829f018c21f814f0d850dae2ad876f0efe26ba191c04f000e0014001823304561e7c3ea82fd05bd053e0318653008a010c3198657000e00142b987e50fd2066c00187b1002a1f5c1a187d904661a740a78a7684f71134003800500060daa0a7c5c3009e007401086810d5a11341ba8373053606dc3e8404f8086001c00280450006013c3fe80150db61b3c40187f9029e0c8c41b827b0df618cc1a5834d0ca6018a191c007000a000c02787fd002a1b3c3fc86db10060c8c526414f800e0014001804f0ffa005436787f90db6200c56687cd17761fa45148237149a1fec295852d0c76018c32c814f0f6128a600380050006013c3fe80150db6200c5668c1f0d49284614d87a08df709ec5668005000e000c02787fd002a1b6c4018c1f0d5e1b3c3fc86c30a5614b429e8063040e0e1213dc007000a000c02787fd002a1b3c3fc86db100609ec360429b8c7a156c37d414f800e0014001804f0ffa00540a787dd09821b3c3fc86db10062b3450882290ab62f443bf89950f561a1414d87ff047e29343ec85270d3a1f7c514876e97a3156c00380050006013c3fe80150d9e1fe436d8803142219fc4d785a110160f042938a0b0962293408d844a96f7081c09947fb8ff61b0258fc2d103b920de5668c1f0d590a6e1368acd000e0014001804f0ffa0a3414d829510061f5460f883684f72b343fd8c1f04f620da581cc1910152b3600380050006005402787fd14ef1b543fa4a4186862baa0a7c007000a000c33f8023003e053a508c007000a000c00a804f0ffa19f42e085d514210a6e00380050006013c3fe82a5053630ca515c1d90c0528a633f8023003e001c0028003089e1e6c40384ff09110c8e290879a84f7001c00280030d7e1b0428b811f065209ec1a587d700c61edc29a83230fbd284656687e48ff70d0c1a48b0288ab14b4031436f87aa12c21b5c4eb0f350c8e00380050006013c3fe82290cfe008c00f80b3053e09cc397876717da201c0a7c79b09ea1222073c007000a000c617404f81ce1f540278007000a000c0a78803044f132c50a414f81ce1f5411b814f106e08e4020804306d20c8c61187f9000e00140018c3c829f039c3ea82c10fb6001c002800304ae005436c86a50fe9051e0dd81bf0406089a073c04f1382013c60d87dd028e039c26187ce828f013c60d87dd012e1f3a073c007000a000c22a87e50bda) (ReplayFast.packedGroup 6 0x8c620d83b8800f08c400384cd0ff908c6001822f0f3227f4618867f090a03f43574007986208bc3158007002908be61886aa8297079c58f40cf81e60382064c1e503b9018e18986a4809f03d407140458ad216fa021c26504d20b0c0b540238da6200a010c0030629007e1d683a512fd007624b84290929005e24a8a8d0191001e00187990daa1b6c3fa8bb7100500160a5822f04a5000e0108007000a000c1b58007000a000c06787cf000a000c003801f0f7a008c3f283ab002e113c118809708ee00743d082a70b3500763ac898f0ea61df401187e50756005c0038005000600743d885530792171c2bc85a10cca0052010c0050006001c3fa802116061f6a010c003000a001c3fa80210cdd010615380970b3500860318007000a000c00a80450fe20aec01080630692005c246804f00860104001828508460c941c1810f017d005e00380050006202c0028003000e018c00a80450fe2132c50b87bd0fb21f7411880230fca1a3434489c9051a0af43db85c10fb61e8404b8151002e111a118c2310f9d0bd636c8014846308c426187dc846308c43f887d9097a1f7a118c003000a001c3e687f500c612fc36b86c91016200c51787f8802f008c3f287cb0f8a005c3bc877b13ca1c94129825505ea19dc118822f05ee2a542768c2908f11f36259850917e11e462b4865114551cfe32686c08cd7045405f459b8bbe0eac4f1844685eb0bd40a9825488ab11540ca449184060e1a22ac211151511461a380be888f054441b8675136d108e031804f06a61b0414186c304221152010c04f16250076031801d00420f0e2f58bf486e3113c24b41a78daa00520cfc4e3087e1802011c007000a000c01180cf8ffa1fb4022c063009e001c00280030db61b3c40187f9149a0d2422a852d0a4e1b0410880bf0515008e0318041000e001400180230f620054022819f0fd2156c31e80cf057a0aec3db87a10fb6173c36987f90fa2130c01a83710996305c3ef83c9089e069a1b8c007000600143db87d1098600543d887e90c7a156c24883710a2e149c5a587de86e3018c02086bf0d86084c32f835b086600dc2a640cf800e00140018023008a067c00f87bd0d162b7c34685c1019e1e820d3caa315261e1428b874917ae28ec1f140cf8fd2001c0028003002a1ec4259863d0ab6001c00280030fa2132c3db80970fbe0a9c01a83c9089e2a8c54987850a2e1e9c3a48bd7019e0f8c0918a3a808b001c0028003002a008c031804f0fea011436c86cb0bda200c3fc82bb13920d242658283050a065402e80be82ef2a3c24b4175841e0652011c0230042114200fc063009e007c01082b704cd01160218023008a00842cd85970ac618d2031c0630fd9039e211844680c7001c002800300c61ff407386db0fb5049633583e480c7018c003800500061f345b080e70fb6001c00280030f221f54027801f0042099c16187a1002a086c3db826905d21f342598ac10fae1f2c3e2801701662ef4139872d0e5e1bb450087a70ece1cfc1b881250db21fd43e88309183a296c227803507862b540d380cb085205d40bb808f12d52ef607387db000e001400187910faa00543eb82330f3e2ef436c87f496c3132c405466d806a1ca4396872f13b229143d38767055e2d74066866d16c12a360918a8c977b013c00f802117770c241344b398d2a2efa031c7d701ce1f6c19780630ff11f3607387db000e001400187cd0fea2c0e36c87ec88ab14ac22a47cd800e000c00280e70fb6010400a86d30ff21e6c27c85210a921b0c088803689231f3400380050006113422784910f36202c25486bf0d862ef4509810f134d2b3625c86dc958f0f542574ac18f221f54027828d16251e463c887ce95170824301406381ce1f6c3eb804f0082001c002800306520cac36186c10f3e14ac296852100c528460ec835505cd1dae29586be89e71e8c51f87ab148a0f2453e83df0a2e110c2a2403980721dac27949838bd61a3a3c8c0e7000e001400187910ffa1f6c36d87ec80c72cc4031820d05cd1f6626487d88f231f5c11580e70fb60a3c3c887df0166260c3e883dd1306039c3ed8bd715290f7622784b9012e0f724c1c7d70f221f7c059822b01ce1f6c1478007000a000c3fa82f9130612cc26687dd012e113c1eecc0704a21c6c3918a3f0f4e0f724c1c0e70fb6000c00280070fea0be43eb87910fbe08ac147801f130613b43ad8a11100d1d6e04b84b90eb62a2a4c1c0e70fb60be43eb87910fbe02cc115828f0046007c24587dd012e12e413082510a2e1c8c3d380c9024615223c8c4cb0fb21f743c884ed012e1f5c11580e70fb60a3c1258a9504a2260c3f28ab18d1a1a242f682c6952b001c002800305d20be435787f49307132c3ec87dd0f2213b41258007000a000c390898f152a260c3fa4a958e42263c0738007000a000c3468689058e17042f587b10aa60eac560479181ce1f6c0018005000e1e443fa82f909961f5c115828f012e0944390898f130528a62618a949307039c1258007000a000c3468689058e17b42f5801517d61f923c8c4cb0fae08ac07387db051e092c003800500061f443468689012e0b1c2e085ed0bd61f943d883ab0986154c23d87590eba263c392857904a2182c4c140e7800e001400180e70f221fd418186a494232f743cd49af81962ac413a499982f2)))) (q (q (ReplayFast.packedGroup 6 0x60414141278656049a267c2b70d15124e1158274874f08ac57a4395890a0e3650a80a485ef154c2d140c5846e2fea038c39907a90156232868080a70ecc4dc40518cc6180a01dc77700e2213401d886900a6014402a80c5099a219436482f710d9041e0838494855b13bc1d3847280e311b4038848d018a133c01d8b2910d1097e2f3868a84b70d9409e82e684af119c34042558dca1db428d40b18162146424a414b88d2264203ac5e300e700d41558a3c80e3297c428807500e22aca037c0a704d10196197898c807f0fec271403b807621945418b60807b17a44b1403b953a182c03a8071152e152c28b80c50966132c2668851109a20f4227806f04b61abc01d803d10b629f43b28995007e215c2e38b3c807f0f24310886110ba1734551403d85d20194430814b007a215c2f380730d1500f6430884d10a2113c305806500a6014401e803f0aea0eac2eb86330af21cfc3bc838d15122794156823708ee1a04045846b1049052e4268851089e182c029805100aa2e3404b814b10ae06e61d5817b8bae2a120a5c84d00aa014c0288b8d10a201942f3868b051a052c2cb89b107420e545648c068297179c426805500a601445c6809710a2113c0a2859102960954156871b0c26211201dc2e9107a2134428860b00ca014c02880550cea00ec42b862110ba156c42d85e70d160a340398b8d180e09841d0884514b20ab40a5c06516aa1b9c235817a80e7097c12b859713620e54340403b8d6a2134227883d096615d41d585550aa6217442d873f0c9a21842eb80730ee21de41c68a3f13ca1a2c24986dd08ee17ac1e088450116011401d8237031e2092039c83d00ca014c0288581028a01cc41f8b5b10862a2415b823702961fe4340407389660194029805100aa17ac15681b90b6e2114544817307822aa45c6406f818a133442684cb10a2113c41e8a9d0c1601d40388a970a96145c259807300de014402a886d0a72031c1748bbd10ae0eac43085d713e226fc2bc85810aa6212c0a2885b107e17ac0df49bf889e014c02887710ef228fc4f284950dba11dc0568845012e210c4df830906c62812425c2e900a6014402a867510962e341538c06909726fc369884a93e3113c146838d0af219d46038843137e0adc42589f110890e3622787710ef228fc4f286dd08ee0e344224bbd90da2144032805300aa1884430866110ba18fc5de8a8710b62d142dc83d30d16119c1c886810b2e095c0d686e6950f17345434bbd8b82179c42d8a878ab62a1a5dbc26700ee166a5d8c0df05c92ebe308857a9757147455f4b4b889e2d2a5afc397077929ae2eb8a6a8bf7037c274457f872e0ee2032c0c5175e158c42b857f10d22d7c43280650d5621842b4885b0b8617ec305855117621afc28b8b3d8966133459e884d089e0f245d54bb190c2019403a807110da190426684cb0a962134428883d0a2e113c5434baf8afe21a45af886500ca1aac2a8807500e200f401f885d10c218cc2b0858310b61a2431e8baf109a132c2a58851107a145c22785cd150d2ebe5af88650afe21a403286ab007a00fc319858313992eae1d584930af22de6506876096e30e5c1184b5f96be2d8643686cf10c12d7e2bf88691507014c0288055152e0bda2bfc7770afe2a0c4364b3d90a2149c5e54b358ede1ca44c64b298afe21b4029805100aa019417b4b238dfa064a58fc6230762180421e839e962717a431c4317862e0daa581c60d0bed2b5e4b28baa82eb0a1c0ba828495a703fc5318acf8022029a560c1db0c0d2a56133826301fa2a52183c23904c60c16182830700992ade11d856704ce098c2ca859701fa106c54ac1f500992a3612282470ffd275e2f589d695171df451f8bb0950f12f45a54a6b8c1a2a1a52bc45914ad296e2b3859894af13242414a5388d2119c3ff4a43883a04040264a3b86161ab2517c36b06361aba515c1870b711b8630f86e093fb19641a586c093d721140058009001a1ffa4f3c5650ace1ffa4f1c98112021b444ae49818d921b5c48143f1847a15a411d86a5046e08e4594841107260e642df819313ba18e20a5c31b04ce08dc0a5836b00a2014c4368a890e7d052e11e823b06320c242b4814b0c9a194443687c703ba1fc41f88606829708f411d85690c02180c35283f10296014c3f8497f8142028c071497b88b63094539408381062c324bcc83d0016003400487b692e319fc1418287023602fa4b5c0fd014920de45d88b10b9a0f24549863d117109c641a827104e605e40598880906b246c5d788de807700f401d834906a60c72414c2670ff301f42cd41b980e601bc0dc8687036d000e0018c088fe3000c60747ed80062fca3f4c00313f91f960018c148fbf000c56b4511800614423eec00314851f6e0018be886c3000c1b047d980062de23ebc00316e11f560018a528fa3000c5af47cf80062ada3e6c00316791f2e0018b3480b3000c02c47c5800620a202bc00300ad00be001802e80b7000c02d4031800600c23ccc003164500ce00180328d4b000c41a466f80062b4a332c00313d518c600186308b37000c56744798006295a214c00314d5108e00189e6874b000c4bd43a380062602026c00300990dae0018970862b000c4bc42f7957e096e03a8071074508be08080f505c5001e61886af0cfe30c411780070462122407e825b0149) (q (ReplayFast.packedGroup 6 0x25a25eac165057e09aa3c5c78b0efd10a65ea8428990b002c6424cb3882610642a74aa38ab62a8a658c221068a0e1a5ddc239177532be22d897b0f6a13a2656c4ff08b61f6435586210fd203cc07e897b09d21ed42444cab8db61b54481847912b926064c088ff0d9a256a654c2af122d329e32686c6994b1a0411d823d0065328e33e8266994305644d84c9f82c209aa64ec5610bd216e264dc56d0ad61ffa64cc0310515325e1208056992b0d641ad800c9927121c57f80a4990f320c6434c918fa216ea01ec5610079323e2a785250449323619e82e098ef08942a740b9817231da645c6d512ad32262078400990f047c21f8213190b002400687c6990710fc08f82130015320605c8465096131fe1a3885d046e0acc1a287ed050d31f648186db12ad31ee07c803698cb0034004800b10150ad611b82b518c90f9607f80a681cf0f8407383e4953b08dc15a8a9c98f301341da848298ef15b42b5802e98eb166c0538c73808e05aa638c1eb026531be0af826698db059c54a859897ef148c5fb4c6b847a08ec3e34407889e101a634c41d18d20e1407d804d03d20b8c16f810d048e13e40714c69883a07bc026822f040204ca633c2c507020e0c11180fb009931960c4828698c70c44187804c98bf317c2724c6188b629cc62fc4e301b20fcc02649638cf6182440a896298bb119c23487b098b7132453d4c598a121aba089c54f0226151262bc69d11c131564b88181006120b65ed89d51059314e16087ba968f16e45a385ba83af075c0054c518cfe056c18c8268989f0f4c2df4c4d8cb21b02625c30105fe0132624c6b1188f0c34185804c988b19ec32b86c7087616fa18bc3c9080d00ee01d8316948700ec5214a9580762a52183c03b060d2ade01d8ab6804300ec01040038076000a3f8c03b0fe11fa601d87e8979300ec5e447e580761f923efc03b0fbd144601d85108fbb00ec3ee47db80761f6a1b0c03b06c11f6601d87d892fb00ec4be47d780761f5a3eac03b0fa91f3e01d87ce8f9b00ec3e647cb80761f2a005c03b0015002601d8008801b00ec006466f807619ba318c03b0c61292601d8a4888f300ec23c4429807610a251ac03b1469108e01d8422874b00ec1d24129807604a2016c03b0059269e01d89a6809b00ec026436b80760daa18ac03b0629013e17282df022e013a423c03b0cb60024006800b006616f2280c03b0a0213f402644bb8976211a5d7c555175d310e07980e2988300ec3f886ad03e609a25c4c03b001a2e2261ec6c10fa20a2a61ac41b083a1222619c03b02ca300c2cb841b152930c62a4854d082a08923b9c773132e09ca617c03b0a4e282c35f8357134e12a4257846501790c1601d8304985b07d40f9826a971700ec0068b8a92cf00ec14385bb12ce16e2614c43908c213ac2c884e3184b03d457946d78daa1b5c47e4c2380ee02f20c9c21103252ea65d48496983f00ec283850b009930763698900983713f42744c0f92661a4c49841dd8c0e180410681dc8f3f00ec0058009001a1e7a332c03b145e303c18c8664983318043028571182b082c0ee4c0f807628bc28787de981300ec28185050fe21f7a517c03b145e1aaa4f1c9e312b13016162868c980305e42e985a497ff0f2425e89f117f72a3c24c4bf9886a0e641fe4bf780760fcc02684fb01aa13925fac5eb0b712fce05c828a97e305645974bed802202fa5f5c6590d8d2bce08a8af297d303dc01b4bd981b20b925ebc29f11512f461ad835917192f2e1a6834b17192f1e08d808893df0cd411989ee97870cd41198278977f08942a24bbd8d9622ea5b9c4cb09512dc636688ac965b0eac5964b618c8e1ce2350c8bb0d962302239c3ab096a113c2a983c90b8e11cc3b0877f14fa1adc2d04473941a27642bc86a108e52d061d58b3d87922cb62e3873894eb113c25a8a74965722ac11988a89653103c1ff4ac3851e2b0a58fc11b06b92c0e27584e301ea038257ac8e90c2e238a579c07f01c12b0601d86c312ce1afa559c8bb115e299445b47ed807600243f6455f8aa6157a551cb830ee52a760c28282952f0af4173813d03292a261ac8a6a950f14d4541c6530d7d29ae32a86c094bf084c32f40178456113c059809709720a4c4c687290e5e27643d3876708ea13b400b45c98b92263252cc03b0016003400487f492cf046c4d347d18422196a32ec0bb0955196e01d87d0852f12f414b43eb8ade0faa032c29900c9098611582608c2b18544b34447807603c4026436d8cb6018432e401f8bbe111a00cc019003d0a5e14b836c947b18f454343eb87d62c7a130c29304c1014e1cb8052943315545814a03887e2caa4f8c5cd168127462aa8a6a937f15b459642cb8d360b2a4dcc571158101163268044932308fc5ff496384122dca038c43500e116262c48b70819304dc064486d80fe2fe2434c56917ed219601d800b001200343d848038076002c004800d100519ae03f866a90c300ec004800d00161a9242ec03b14311f4600587d090b71c243ae485786061aba428c00f02be166a426caf3076d212e1228680893b12743444845806a0aac0d4439d873a0ff2421c00f014920fe01a8a030e0d20f611b859b176e003c0ba47f9812e0a4c1284777827e064a3b6c7830f0d1b9e148815116b627543ab46e5826e05aa309c08b04d5164623089d08a37) (ReplayFast.packedGroup 6 0x35346aa851f190a00340048cb89aab179c2f68195057616142738d551a6a0a1c33f84a09aab11842504d5399b631226a8c66110c1353e6a4891496fb2df44604d4d881a0e4c1db4d459a76138a66dc3650362336c22d83650b0a06c46a24cdb9a56161466d8d44906b232441a889699b7119c2348d3b0a42336a364c6ab0d91352e0fb804c8d931b2466e4d49896a2492549c95112ae24944a483c9089e156c31e8a929a8f08dc5db82868d930d942c281b10d92116c6a2c52109411b2629086c89a87243448288c7121621e4684890e9a8323cc47c89f111f934ae02f87b519d91b260d886c91a56119c2348d0300ae0d72695c4e509c6045c3da8cc580c20d72364c3650b0a06c41ad84a108ce11a469d8cda89431a0427284e3010a34ea1b2c1b10942116c6828d2b195e037c16780d90d6234ec2718365067e0d0c3648395899a0e52364c51f0d9232121b2c4a108b634ac0d88caf01be34ec27182cf0d620b646828d411a860d9402c83971989350e22d852109c535061a783530a3e321452c86cd10051e6626487989a771ed41c9805a9a571aac2508d0508b634ac62484cd1a752d7611b8266941f283c5ae4d3f88b634fc27346f1929e235c45f8923128e222432383a70de21aea69fc97b09091ce61e487389a7b0af43464d3b890a25ec6574d398f6a138a69bc39107a534d603f80be9a67253c32389469a5714846954d31919a24dc49a89191a1221fa697c8bb1a5b1b644564d2b894234a622d8bad09c5203e2f5880e9a4f002400a4d2588d2347a691c02f02e9347e3fa8bcf0f8d1286250832119da0eec2338ccb00191b2652c86c91711345e00683ba99f705e44ba44a19a2e0c840d88213041e0cfc1aa8d0309d2138c06f82cf00b21acc1cb84a10742170428e85bf19f633c64a8895719e224944a487710efa27c268bc1b11a2e347a690c2371495347e1908ced1a3e20ec68d8cca9a3f0c8427484670775347629884e31a37119c234805a90770034004883b0779101e1e484068df7147c0068009190a1bec52c4d199a321a6c34c88e69a3323bc34e89509a2f017419081b11a0633be67784e89a2b113c0a7497b80f225ea688cce31a22344e36c88f09a23338c2278d0f8db223ca593cb2711da1a744a74d0d8466342e227829a9a07119c234805899171a341bd854e977324f44a78bb912a931266248c8b12b63406365895299e32c5c4ae4cef87760efc008883a998f104c1df44a187220eea0d8c1b1198e34140058d01094206c46638d0500160d5465782cf0d620cfc66eccdd19f2257266ecccf19e112860d88cc71a0a002c105821308b633bc2b3858f0c06340c3da8caf09c6337407986b1099a1282683c94f128e248c4aa88891a12235a4b9c9431142234c4428973123d128642e800b0416159c0a18213002612844df85170482180c290851d1a16341c645c6c91915342e4a98945129a235449088871a1302cc5ff4d0792ba1b3c4aa44a189420f4a682c11f022e29ca13ec27d0d19340e22d800f090a25ec6574ccd960a333449e4cef99de34062b88cf499df01746638013001e32bc07080490771331e0d8801319de331c2b3858f1a02002c06e811f09ce1ed41f983b69a0309141078cff83aa050a67ec35506ae002a67dcccf19f330744aa4ccf8d96333a666c94f0c1a25524f1cccd13c533be0d88cee99ef2c3c34d88ec99eb084c105860299e72574678c9030db2255a4f1c9e312b933be00983bb076e159c2c78049081a337666e8ced823e045c2734cdd801e002c42e80e1041613a433f814299930d6c1ac800a92f703c407041b18362332466e897b08b6017c030836719d7159c120868092f7017c0d88cdd0026003c1dc804901c225ea072c92501ca2522664ccdd08b614c46644a2d845a28b2373c2f30dcd33a645b88b113e222e2673c5bf027e1a0266ec01319ba0fb41db4ce58ab6168a671c90f089e247a66ec1b10a3e3372670cc630566098a66fc8df089e237266ec05f0026003c66dc4e701c201241db4cd98a62139a4f1c6930d32253a4c0c98113c5335e161826296c32c144ab8943129624e448f8cd116c133562b68680984f247c4ab8943129633443238c2699a72554491894f128e28f44444cd18792250a0ccc199028527864f089370ab624d2667c9570d9a23f2666c6930d2a25420d8c245199a159c662851f03623332661c9b906da11020d8cccf0b1e159c0d8824500260edc661840d1372139c1b682db0b62050a667c567048a2b82666c013199a0fb41dc4ccd998e116c665c51f09c531264aa895d0d9e25620d8c24500c2004c1a98531189206c466585670b1e179c2f686810332116c0a183b705b610342734ccb8a62331c22d8cc99326138a663c0130775312666383ed1891331e2738cc1859e1ac20d8c2451982159c0d88cc588b61a020d8ccc10a62266c2c7856706860d4c12280130b820edc2f9840d1372138c273844d08c20b6c16781430362098c6628cc712aa240436d8958998f1b5c46a8945129a254c490822b07921a545514cc5917e1b5c45e4cc38b1e159c1228013076e103420984e708820b6c1eb85b302853306298899b0bdd32fe22d83ba997b104c1db4cbb851a0a5414389ea99732f3c52c4bd9860a2f6265bc11b022a0b9a65ac60d066715545fe403f88ce00fa198c3310666))) (q (q (ReplayFast.packedGroup 6 0x10ec1ea4da1851a09aa5b6cb6d11dd03964ca80e4823b047408a84e696df2dbc48a4d9f8a46139c086854a9b3b03bc553419f87f2067a6cdc21f03ed0a9646082a51205036e06d897a9b0310dc62446c99a9a0edc36486010c0e35fc024800f1b02017c3314d9981e62a9a665c3f91995365e05f8d8a9b2b246c36e88809b1719fc145865b1b1600c26b7c6c71ade139a6c9c88511a6334456a44c5898a248448884b9110d13162628905097e21e26bcc5211af12bbe0798aee9b2326546004d8f91be2324479832b1069363653e88ce9b1719fc0c5828a9b1319fc5978d029b0f21844df86a49b0b01dc0174d83857e099a6c0c0e103ae10fc2734d7f8c0208343034d7d852a0aa44394bcf801229640058bcf190907360e6805902fe050a503c923122622fc50388889af705540a140db80ba198c06d4c978486325a69ac521189106160c28d35051535e63638d6f09c535de0b082629aeb147453d4d738d96234a6b8c44f17f935be21c87b49adb236c19788c29ad72eb45c94b638ae2074430340db81aa036c5b1804c9acf138c08c84e896c72d8c02b4b2b95722caa68bc335118d046608c897a99b723b419a88d68a8f139c2a3810d1a7d25962638a128e572eb41dc841909c510de0d88aea863f054445f42db801203820d8c1b108320c7c68b846707260e5c16d872b086e163c4b28d5d1ace003428f8cda9823250c450891f11a6338c60888849ad335a4320863f128135a64a186471295187630e88c09acf0cfc682830b19b9359616082649ac3147c220461d9292255c46c892512a2229c2ad83c90c7a08ac30e43bd883213d41de4d05841608140fb496588ce358466d42db872e0e4c233860719ea259416d84eb023e34126b0c3550a6200326adc1d30c0d28ee51d83a499b7336c275472b823e1caa5b2cb6512312bf611c8afc9aaf33d40e98a038c06181c1fc8662863f06c421b8585063e33d468b8013059a280c08f800c95af1344300843f0cc51bc627a8a62859b119c166435f8d022c4411e8056859b00441fd82cc863f10dc2c781b108320ca42e08ad70a2e047c68b83b31ab634646b085e70bda147428f84fb09f214ec006804d041608140fb835f063e0d146aa8d570d961bc21afca1718c60d7a6b1c8a711822e8c4454d619ab606c46afc4f918911b4636886cf11f9357627d804c9ab7148456b4d599226113c4914ad78362345c008846715ad354e07f810104d12d7e02f8b5e9a2f06c427a8d1699d333a445d4d4b929e248c4a389f112a92f566318bd48ee702cc3b94d1794c606c2670c23719c1131626284b710f5264e4c987b48daf1b5c68b4d459226248c46b88bf002e2222695cd0b12b2345e4a986d911fd342e36b89010db62552682c43f00192bee0e8800b0ae22bea643c2f305da22b221bc1b109ea10da5d3cc6304c92d7e030836695af0e4c16647998dbe0b32395c05f022e1ed427544a184261afa21bc1b106cb10641df433984662ff2166c4eb01ea045c07041b183620d9425087990b0a33d4166872b0766116c6828ad7067210dc02d86fb0bce198c5d3860295af116c19c86bd0c060b5c340433988b629cc16c8a30859b0ce4185830d059a013420686068e572b5c08f84a106ca1e642c28cf5190e06c46a68b5f087e1cac37d4c878f321614250836515ae1af45af860309b62e9e16b8a3095af12841b28d4d15ad2bf618282688f33128457e845b0f321ac4185830d059e2e9c02647999a562bf42508d0b1a2e0d940d885c11a0a10dc28b845b06522eb45af84e90c7610fc64382db001a296434986070df615442b488650d761f043758a330f323192695c5211a15345e250836504262eb45af4d0b9a522bf6250836503620c8467685fb15ae2bf45af843f1a2d2d7e30086050cf60b6c2744afd8426259402c4ad789c6139c33d82db0c0d128635584a115fa06c468283650b0a33d41da8ad716be2bf46828365094216141da852115af116c67a8a7315ae038407784e31a030fe460cc2250a952bf61b284a10b0a33d40d88afd023e280c00686c895fb0d942508585036200fc3644ad788d22bf4004483b8fea069c3fe46c99a9a1b241db44a18d5606c41b2883b1a5212840d883651076341456b8b5f86ce0d8c42a86fa95af06c41b2883b0a4234a2250c36504262b5c2504b3792b634044ac483b864233b4250883b1a36138c501843f16be012c60c483b864220ec00684e9077a19ec364c04b03b912861098b3718310d96355836509421614364845b195e336e16c86808d9306c41b2858f09421b246958d4d0bf6336c68f8467001a147c6454cdb8bf60d0c68e8803001a32e617a8a589917052c6a246c980c2082c1028d030f6a17ec2748059059e03641d88d4a886f002421b85fb88d217ea250c6ab0d9234ac1b28cdb09420ed46a9885506ce018411284cd1915128666d86c906ca16140d885c11972354c2f385ed164e0ca42508d590a3a342a6acc517142a12cc28e8d431a0e2a4c3658ce3184d128669583671a061282685cd551aae1b2c476894f11ae244c4918947114a342c45f4d57929623a448f88d31286228445d8cd1045a156c323861d852218726aac8ef12a224544ab88a71182252449288d91a1708b46854d0d916222ec45588a9117222bc4468d0d116d32e6364834519b634ac1b281b11aa6) (ReplayFast.packedGroup 6 0x2d64365894f12262294491893d1a2a22fa5acc94b19c60ccc49c4ac992ba2c5c4c7893f12a215544f18ac90ded2bbe16f820107011e3e2c783b10643312c190804c872b00441ca46d195de2c621c6c4670022121407b838d006d1ace23f895b0be7254c36988fe88ff1b4463e43bd85fe0c860e58d9a833f113c53e419988ce2e4c0cf8d7f001902de0d883bd016e0c84355847f0296138c65d86c30be6322c3da8bad048a33540e780610b1e06622f9c3bd0362337468f82ff15cd11fe0d88aeb077a02dc35585f316b22e4c2fd81b11a3e091466a8cdd06da147c00581d508fe17c41108cbc886f353c21b45f383622bac0d883bd19861acc2f9878e99a7133441041998b0a17b40cc4cbf91a224741308882833305240cc46b383620ef466186b30f1f17ec68f46b3975a06c41de8cc3064202dc2c285e7033e32fc51845f389be0b841238d1e864302dc1de81b106421acc2f98c5f0f1e0bfc69546b38d663552661c9b909be0ed2573c24515cd32fe12382d100a3016402843b5848a0ed265ec17f042932ee27184e5081a03640264c4581ba0b9a57ec2470d011e3e05b83bd0f1e317a511c24519a90c8605b81b11af20c823fec43b087e16fa3dec2450ada33fc0c6800a8f1f0c2c35846b9839e050a2f9c52106431aac62440b788b60eec22d80b7097611a433d83bd036235341908aeb195d0c86355832089e72524453892511b2240c14b888a864319ec05b845b0b1e2e94209846109760f5c6a685ed0cfe11341de832103620e842e084f30be60db46cf8d61001636f40ea82e709ba151425987130d72252c36589508e27352c3898a068d731a8434a89e30e761b2c669890f123e221446986b9002d1cee4ab88a711b208ac14d469592861b2c4a445f38b1e19fc33d86c30d8214c4597865e89e711a4230867f089a1ef4018802f0fea317440580150f860a2c1e4869514a608ac55144bb8bce0eea05bc0b7197d0c7e18f88a485ab016402d80571aa102de23486ab10760b5405b442592aa18fc4ae40b7877a116c2798d4d08c234fc25984690cfe113433d832103620e842e086ab0be61ff43de8031005e016439d878f0fea016c62e880b19760f24145868514a61e943d587a3045629144ca8a3f16720f7c53e84bb0f861094300863b016d17ce1de858f08b632f46a68d3f08b635341de846107ae06c42f989810a3e1b0c66144f388d21aac41d84f305ab1aac22d8d4d0b1e0ef40d889b9189219fc33d8d6f05aa1bf46228cfe85ab19fc33d82d505ce050c26e85b10d8d13ce2c7846908c2116c33f844d06420ef41d085c11a9a34fc51187fd100e1ef4018802f00b2016c62e880b096a32ec27986849447116c6a683bd1a7e0edc20985f31b56260633f867b1b85190e6c688c8876b076c1734321877a06c411c8321076a10642408501060a190c57e46f19a6224e2011c01500461f1a1dac321076a13345ee80a1014606c4575845b077a1bc45118bad07721cac5c984130a3e347c11c800b03aa0b7c17e81128de308e423fc5850d010ed6190845b0de20ef423f83b50e56288c69a43b58b1e0ed457e46fb84721a02378c32108b6121405083bd144606c43788981175a1cac5c98aeb0df6147c6e0498188b6260424246fb80b21bea4c0c5ef0de3028c22d8239076a0c1402682df0f02074c0e581cf01ba322c29086fa8643298c37883bb0b1e0ef40d883210bf608e44c086870b3526060d883bd064217ec1dd83b70092163c69d8a2315d626026e1c00b02fe33fa378c6f1077535be06e85331add370611c856d0016075417384dd0d0136fe39f8c489b7b002c0c58cfe9b6f13741734d3f81ba148c27346f1877a06c42c78db70de10b5616a81d51ade336469f4dbb87922ea26dbcae5144636da6dccd0303bd36de5758cdc9aab2bac6244cff99fe002a69fc53300151bc61de81b10642288c2c783b700921bc42fd89811a7708e417e806e995f26e402d8cad8c0235fc33146f1876e104c2908544864308e42068321060a163c16f878115fa037c22381d3039e34ea08ec11d017d1b2622d8d6709090ef637886c9099a2f7406d83bd08b62eb46b34a939b0a05d2364c3bb01b7036c65680db14c61aaa21bca931229036e36484f50d920ed422d86f10bda179c2c284371a7e355406d84cd195e121206dc4cd08b62154595819f090a022c06d8a730a2e14746dc89730d96251c4528923117e235c6db888892e7247c45d8885097a25ca6dcc9251292229c46088d9111636de0bc8035052202cc25e89ae995f116c6b38caf0f6a017c4bd4db38db2236a69fc6c9076a1bc42c78db31aa910c6112805f086234fa3d6cd7f033e1eb26aac43719b91b2637885e70b1e161421b81b1174a298c3648d549b6b30fc1798ba29aab104c0248d4d14c616145538cdd1b6a35543404d978d96338a6aac5e706da2c9c2f685c1089a118423483d71ac2367c0708d9709ce355428b8cd399a6350c365891f096a309a6dacd4d154e163c16082671ace11a405346e78c2e1b9a09dc237056e2d74340813b104936ce50a82c118c611fc1354aa78cfe13a45c98aa68de31bc46d74db184860162565c179159536be3558d809b5b118428e84e281cb23bc4a88949114e23645b7823302f2156c07286f69b57147c2a24da9889e369e25a83169b4b196c3f682889b47)) (q (ReplayFast.packedGroup 6 0x244c46b844f04663862137c91f11a621644878ce319a212dc3b0877f0f4a125c13786849bff25644a688eb164e11fc36b8953149a23546fb8e1b1bf337fc35f4df788fe17bc6a08df71bf237ec3624e1b924208cc4a285c11222113c70cc3c9154530962718c2509d5385e059829d04e938561168aa29c271bb44c649898cf613544c488309c230d2c1a68b889c1f10e41ff4acb928623f44698acb1141383627c86bf1bf6383c23480c70d86033c7068a5e9c1f13e41b04e0d8872139a2c2c46908ce346c2c24e0b9232247c50c891b0c7a247a662c05f19890fd602f801107ea03842754e0981e60132703c5fd0d5538161e088189c07200c19589ea9c0323f417588ba9bff30a452f8a0a9bfb10f421c839f00b537ee02f805d0cbd37e627a8dd09bef13d42b94df38fca17f427d8df29beb33fc5fb84e29be703542734c29887a30a26f8c67d0b0e098a6efc5631bbd37be0af80569637156c58d481587f220526f6c213069a1e7c432800d0016319400489eb0d2e201c3d48233089e154c3a04dd78d86084c6eb4deb87f220c26f4c2bf02ae09aa5d3c2bf174d2166671885911a526261f989889bcf0d2c1a68a589a5334a46e84de591da244c49188d7089e08cc3a04de38092107411a4de19226248c4c388be94e70d5c69a805681df13942a5810d01de0b6a207c40f09d525ee5c682f30f3d15ce5398573022e25ea6efc60301921662137c26f0b4931861fc8c609b5f1a746d7485984661dba033c06710b13776005800d0f51376e4858c05120937661ac86c09baf0d6c52c4cef8a5e046c08b8cef09d5375629084fb0262152a6e9c3550f9601626e8c45b09ca25ec24441998ade0fec0cc45c58ae2180c30081410b89373e1a685330d89206623388189b9b0d5c67e800d0012201a23fc47f0bdd1f3e42b87ce9b9713fc22d86af0d560c243f8841b0822359c2b940198aa60062282c36b0a0a0c543574019936a00642bc4dc98cee1c1a6e3c1d31761371606f805a9b870fec02c41ed83e207b40db4dc188c23152604cc09145d318640a8c60830b0d140c24c5588ce11a462a497792ee243a6dec91f0d96248a170c20b05c136be11687409b5736b4272886d19dd366e116875a846b138c11a84e684ef1cc413b4d8d889e231a6c0cc4b067e0e126bcc00f014d1b9615f8161036d146e22d848287c7237c11688b080db090428d406780da019c42783c907c51b8662586e487d31b8433982ac849b093423b4337866e0fa26b7c05b07fd184e0a286129a2b0fcc4dc4bc7848e34545e3800897b308e45ec804c8f9715c412287ca9abf26e457383f3189534d61238d1498c314046304cab80122e2a5d7c7f10d611b9617082df01b21b9240cc56f10311b960e9804c8c3f00ac01485a481b717041d0872701b507960f286e4875b0eb430f8578952b03bc01b45f382a22eba23fc47f12b632ac4ab447f989211e423f85f29527017c2918a989407158c1fd8d35007e13ac07a87e48e9b08dc2cc82670aca159c54944558b1a188c54a418b88aa1d340c58a029abb317453f87b09aab294c53f87fe8e9b04f422a43378e9a0cda6a0c58b01b5347615380ca991b312c11f8c8c99cb339468e4351889e0a5a1a7c351069e002a5d8c247176134ee2338d3587f60e7c300843d195934c623384e509c603641f7804c9a2b037c0a5821d19fd1ae617f86fd0d712e260048b88951b08fc5464cff89ee3572677c07109610dbe00687ed06dd33961fa805a997b0fd400647818f020b9410581de907f0a441158179107d1b462b28567005d0ebe1608824816f036c65e80b7083213d4368438d94b2069c5c441b188ce003406e84ea81b70e3405b8419077e02dc27c81b115d6036a190c05f021f043c61840db816e10641d7832101b6119c1c98cbd002206c427580f501c2013402f810d19ba30c4343838303da0e1a65ec0b709f2360258ecb1d16d9304644b891b123a23240bc8ce486430ebc0d886c306411c4e33f84d70439161602c865e8643163c2c2838d075e02dc20c83a1197a17b45d28d4d0022119c1c8814909d603d406e804d1ab6330c27c832088832dbc279432181ea0db42e089e316e63374190800d0882110c60887130d961a544a888c116de1cea661c305047201ba389c9130e2612d44914cbd9abe02da65dc89502f2231a602c55314651346019802f095d0ebe05b8419075e0e3426886d18bce0efa268c1b115d602dc20c838d077e0ebc05b8419071a06c42c2858f0bda2e9400984d109f214ec27d851f0a7a1e3c66e804d195a0db43684bfb83ce181a5acc99715952c6662582e2933f1d7c1e48bfa8da3087c4e48385032e079c10a43b1841a08242df43af816e13e469a43958616267a1c6c4f5016f02dc23383930d56138c0d88aeb072a02dc6d781b1071a1e3c1c98467075e017467743af8f1e01841c9846700220ec41128cdd09d22c6436880ef0d0e153a1c6c78f00c20ebc112805d099a0e342a74ac9887e19823c7c51f0a4600321cbcd4111f50e5605b839308ce13a406c8b93072e06646d781b115d6147c28e800d19ba0e541628221070e14fc602439599ba0e543c78397074217045ac8b6f15912d6666e8aef072a2d6263ec90f123e234c130888496b333744f18b5895df08e417e82c115dd2d663c78ccd072e0e842e086810452) (ReplayFast.packedGroup 6 0x35a42d1c5a30b8b1b2c49c45a39b7a1b2c4bb8cd1165911ce2f881851bea05061df814083a303942e081d1068e2cac2e08543123e255c48784731271150e5878e3d0aa61b2c30b891516de13561d58bfc83a311846d54185807e09bc0e884d519ba0af462a8df509ca332c11280ef00ba061226ac03f08c2138c34080710ae212c4640802e828309bc2e084ed02823334716827f05021b2c1a34281923e243c53a893884ff33c449f41ed8fe6219c4aa8281127905564e48cdc828309bc2f88cdd058a17c413f8cff04de33741118155028215c43468543005a0e241c381ed041e066a0e6c9550c8225720a0c26f19fe088c340868d0a8600b41c4838703ea07b467a81410335055667f867b0cfe11a4233898909aa347c0aa8b63039a07bc0fa866316be0e0466e45418fe6219c4aa893d122603ac4914141828204e42e2813f0c0e10e40db82070cc509fe13f8cdc868f1fcc4338955127a244c140c95d0c32248a0e8c2410486347a0c0c67b0cfe11a42338d1f030207446bd427f84de17c415e84ed01ca170467f8e2d09f6088c34685410a8600b462a80ab19620e1c1c48a8106520d1c0fa81ed07ae2f3c57d817304fe0a0457b8d1f0d02022431d855101a2168c3bf8a0d13b21ccc6358b0f1c7228b4559cab3116931ae6f088889717107431c4215843e0852588c91f121e1d6c44240e5962203946a0844104dd2d660b38ca3185a16622b9c5730d852c4607285f104de2be616187ba950320641fa83d88e9b1b0c35f8cc514bd161e6b4863d12a1160e2c385830e991ce605b844188b613d4266848281cb039413787391a8211045408aeb0d7e297c6fd8433087233147138dd505822854631804d046a37c40b3854315f21662540c44101ca09bc39c85ed1a82158c7168aeb0d7e195432983d910322a041ae8df306be16642348dee95032bac1948369042e3554005800918ca2e2c4bc88070792113c428c17904ed16162e088e9123e228466888d30b0a05e42d38b5911f9161651a86c30d7e20641a6834b0ca6112e0058d268883039413787390bda0adc11b84410d7e20f442885851501110611b8d410ac6115454f874d08d2119c0af8d2281cb2c44220826f0e7217b407289131246352c22784b507921e143b38497015a112c46b8ad51111112e15b8237089503962208b2704de1ce42f685c118d603946b486cb133323a44a5855b133131ae15b8237194a255c5b789251a9e25441e48c6b13e132963658d69046e0adc48f894b121e338c66884b50ebe31ae3c28767092e02b4225c85102e9110613787390bda350471f844b0882244c49188a512ba235c22783c9140705e466d82771111112e2b1846114060d7c3408ca5089612c2220c26f0e7238fc2f68d411bbe189467f803f1c8a110463582c108a939161378e3f0bda1b2c7224a8f91be337c44888c310ea0f240bc8ad5151e169a6aac8c51aaa39261608e4784762142722c8e9123e338c4508cd111a622140bc833504ed390e06180889bbf158c2cc8d3b02ce057c0ee83f91bbe340c53f80589bbf198c6ef4e3f8ac617b46a082b7046e2a7c22a846908ce16640c5815f005e26f239cc7391c7e33be23086c31bf21afc6778a8704260dba71fc739162309bc1138cdc8e73170458887f310ce255449e891312461ce45b0c6bf0c7603aa39cc93d12aa219c3f985c112ba186632080eb889e0eac25a8c050e721dfc30d861901d52c46588879916c238fa3ccc26f15d61afc6fd8a5f1c4e10cc21c85f105861a343cc8cc518c6375402682350446150c1c44799846e3154340879909c52d8658885c119e21b2c4bb83ab16c133c648a83ab19e12c4658889391c7e38dc720c6d911ed38fe49c8e3d8d9624fa588c26f0b82154c5888aeb0d7e18ec32a8653174e33846f68d131c77185c1d587391a1d37b6474891f19c6334444288d30d2e2b5442c876099c3085c6f6800d001600243b8801514ca201a5d3c35b0fa21fb44de4b1199ba38e413785f10b822c445878553174e185c365891516de236419cc3ab06712e9e48f895708e6243a588c2c3046e315458886810ade347c6fa8ce1174e058404e804c9beb012402583f309ee37d411a4e399c6623ba6f3c6c30d7e194c6f349999142234c42c89989c6f1b0c35f834b069a194c6eec0091bb938d6329879e96bb05140458b5c9c671b2c4744db5845a36d2718cc3f174509de56a80b3053a09dc3b44c39846630e23a9c7670f39184e25a84bd10f115f61d5857d04521d043b88753136e184c23b457d87560994131808b028a15f25f3c13500610abe5f3889681d7276407582ae9c5f004405e4d179a2e2372075c0eb08ed38b62658461142612a40388c248c8f2494323891c9c57243432389149c4f017c02484f707da08d26fbc9e1164e23944a08df7128d17be37b8995146509be1378e2709f217bc714c6210d5538463298e109c4f11fc695826f1506389c7088aea9c4f11fc1378a831c4b34ac0d38aea9c4712dc48741a786960d346f3800b001200340d34e2188b613fc1b0426f84de383423f4dff8c56140c35540eb81d600e26fbc9351216246c4678611075608cc6b8426f9bfe2c9c23f8d2b1bee37e45268e1d04de387e47486d511d938764a586d5129d09be70d85c104dd373e6fd8dce9c37250c36a894684df156c13786d51246))))) (q (q (q (ReplayFast.packedGroup 6 0x280c6a545418136150466e42f581360bd43a6ccdd01ca133c2a042f599ba026c0728aeb0d7e1a2c109854106b60af452482f511f2236c47e88f111e622b44018697089e0f241168653154623ea17ac09b01ca1a2c2a082bd15d60a343a682f518191d3636c88e885eb0d6c35f874d0ac6194c5cd8c9519920bd23a6cc8714be10cc21c818117a21bcc2768a9f1b3634b2379c54b152a139a2a0c0e515d61afc109874d06ba158c6f985930b2a35342a04585851e0a64438454782be26c22a1cd7f0a830324303436f998a1b1a04dce2d013624f4489894701ca248c227836f0a82171c0f64541927a154c35f8de71386293431d8b2716561bca1b7c09b1246337404d8947127a244c43387f30d7e18ec2e380eb12a90d1e23081d1899612ac5608b72813738b407281d1013624d44e58919079224e42e68909089e238c34b88cd0466150c5518e37126d026e04d88e50a82237204dc0e503a2272c04d81d11286175c6fb869515d61afc10b834b0ca6219204dc1d101ca272c0e885c70aa61a5c0728ded0d96185c4b88aeb0d7e0d2c31d8ce1087210cc6ea854709da270c53a809b06dd07461a3818103a223942a0caf51c72237c35f863b168107462c285410b8e337407284cf03a115060c085530d2e37b436585c30a8225c22c2c58512852b1611982991589304667186cb16dd3036687891e97a31b644424b91926a246c45b889d11022e0e22784b900812d8e072868896b302cc0bc8c1295f702cc14e8c0c90a30f24428497196de249444588d9079230e2147c28f052621da032c2330ede1ca4032459b846e11a4233897117ce166a078c07901e2029a57bc22d089e1d6c441869d0bdd29d645b88af116a29d445842818502250a54fc8a111d222ec47e8e01054208b45884a81916a183445c4999856e20f230cc1f30d590396072861909f2031c6ff86ab0c421fa44c4c0f301f22a64273842d0a95225e3ec8dff0fe11866072861909f2031c35581f50f322b4418e8633102303cc07c87fb9a02139a3ccc0c709f2295421189a3082e367c11a461981ca160e27c80c70d561fc420884171b3e378a2a3cced046909be3ea82c114aa0c4c38a83a5031707cc61687fb04c5039613780e50316350422044318bda0adc2c18a9e831709bc07284f5099a11045d680b7083610c42a340e581ca251c4a1890b0316186445b8cef12362bac19486bf04261e6452f84330db223e452688cf002e22023ccc65310ca085c2c24619831609bc0728947128618646a08cef15d61afc109879914be389c21986d911f20b046ea8c63009a37c45ac8c6d0ff701ec05347998ac6194c43283d91be620642cc815f1ab918660c580e5128e250c6778aeb0f321afc109865310ca0d342c2c6d911f1062e07281418d2a251a072c26f02823504220826f0282186467785ed1a8203942e08aeb06521afc31d818b0b0a23b44528923117e235c1e4829102f21fec2d3458584de050430c8cef01ca35042f6818b16562bac35f863b065217042c28b2713322bec6868b61112e20441798a8e912f30444cb883490232d842e08af70ee721e4463890d07921dca2c2c26f19de1afc31d85ed1a821704329858507b2206454785ed15d61afc32989890ac62cac109832905e62a041ae8df30b32204430383f3044a344c5b18897111e005c4374b6385e61b644798e3110ed2d8614882a710e52a0610b8c6500160024540897893132f2c697418b949a062c47689551226229449188bf140624041168b2705d62bda0c5ca4d0d7e18ec0c58989164e34b46d985c11a260bcc1168afb15ee343a57dc2af112e27e444f4af78b82113c71883c91546220a4c4c6bf15d60d6c4d382130ca6262440c8c6517a233244bd800912f208b4540c8071c621e82501c6bf0ca6375a4c4c6c30d7e2a241ad8e348c331864716826e8c3309bc0a08d41088209bc0a085ed01ca17044c488ed12aa244c452895d124622fc11683c919ee113c66e8aa3129e061450188d6830b22fc2f688a51a820aec44481851c6218943f282e90c3126260728989028127e62ad85ee8317062c45d498984de17b4350818b0d9623bc48a8925114e36d4445461982620e0c1c483450265062e474891f121e22846da8884830b158c2cc8d3b03162044303860307f2198c1a28b911b620a0a0aac997074d05060a0826f08b613d42208d6b1a5105060a08cef028217040aa87f310ce255449e891316c2248a0aac15501ca2cac0a085c1030a24e448488e3119a22d448c869707920bcc2278aa3126e38dc47b828f10fe11ce05983dc830b050407285c108e606146898541834638ea0c2c1a3030911ce0a080e50b821afc31d81850c2e11cc46f8b4111b911ce2e080e502821afc31d81850c2e1b0c1a6834b02aa1a5c67084390866375411a84ed06de29d4458809b85e6026c532436f8d2e22bc6ed82f30efe27e43534155828203942e08a4d02aa074657581d10d7d0d1e720893883a318ec2a0835b06b2074449c890911c622d448c8697079208b42278aa3126e194c64a8cc900121ea20e8c63b0302061431d8e3a830b154c474891f19c622ec34b8c05045a2e0a0c0cd13121d05562308df90d862a24543835b06dd05060aa81d109ee05020aac26f0b8206040c284cb02a9061630c8346830317c40c28473030233fa30ccccd04fe) (q (ReplayFast.packedGroup 6 0x166c0434697889e25c435d87bf10b225c435d87c10f2e08cc36988c48c8f24fc4ab85c3086d171634b869b12b90d161a2809a8b3f026c29089b4865b22b404d852111820cb434d88b10a2e1714323819f0b3e1aec3e086eb19d1191e45686cd117d171604d8521118222bc45b88b516e222fc27c86ab0c162d042cfcb7f11810bbe3618e110d7d066e0b282ef037e06ec101819a88e32364453888b08e205e414e80b316150c5e1198316880f0d6454e43c790fe233418ec6dd0dc62b120c2c2330ea61b7200cc0190a420c740c288e511de154c2ad88e311ce067c1c7ce3311d9067e27c8e28830b148428f85230a2e0e3c2cf81410b3e19d4338824b0ab61e641e38403080e248c4a781cd033e1d8c3e086bb19b606144e5440785e61b2c3f7819f0ec21c743ca88a117462212201c5530b8a24f21e3c24b0b3e1e642ad85530cea24944ae8c85127e2544179819f0ec21c741e387e50262222c6b18261131223621e3c6750aa2092c6bf8d4d0b2617b46b1438f8a420d1427c86ab071e0eb64a189490da623e21c7c5530ab60e3c1e3855307590f1e310894b0da623ea1d6c8f70da624e21c7c93f0c4225421a2c52119b90c7600c8521063a242c48d88e51292113c116869b0e821dc438d8345071e251c23c87d7126a25044e88942871f242c48d844f11ca252434d822d0e821c6c3ce89e505e6220404b8bb3174609441d5889d051a2b7c49a4345845a242c47c82eb14f2220218ec0190a42145c18e88df11de23740cf8765132a23a4320895e866f1b4c474431d8032148428f85230a2e08b447f84f90d561abc30581f5063a11e43eb8a550846346422b8403154e0d146d4884f124a206c48f891914ba191c48e89d107562cb43b88bfd071e0f1c4e987890d760cdc70543459a32241448a842b121e2424715890d0b860eb42598d43133e0aec1a28a66875b27244638d170d7621e43e082931c250c7627c86ab0d5e07d4174822d04962b4418e80f9136a08942a784b314d6101c34d83ad0e6d29ae4928a0391e61b4c48f4407845a101a4dac8f1122a25de369890e92bf173451948ff845a006429085170f3223fc491895d089e1a6c6d348ff8a42145c3cc822d0d2e36a43f7c9250f671b2c48f479992ee245239bc90314f2222a37ac8f714f221fa2cfc4790fae2782067c34b14d5021e2748087019d11c644586dd11b110ae004800d0016201a1d6c71b147e067a00cc09b128a23ac11688ff0032154c2ad893b179225641798c49149a23544908911089e221c26287f901660a4c38d8751147e124c2cf849684f300b40df401991fe026c00c893b0852026c47f89211222256462488eb045a113c34b87410e360bcc52688d50ff2221a00cc8ff013623ac05a801881a71e3437b40b58f321f5200cc575045a2484488844f128a20cc43187ef12b21a5c17987410cf21bdc3b787710f661cc439b89950ec2254c59b895f0c2e0eb430d85790d4e2934278847111aa1bd400c842b066202d413c817d1406034c4b448ff936a13e404d88ff12422444577893b0d56254c31086d31c1a256a577c69f128a218c3f789530da6256c41a8aed8c7603aa4dac09b1a55186e30d81531369019634d80648b9308ac2e4459b88c2166a354c6a915d129b62e38c048b9f173c67d424384862fca214c42914da108a569c64d0d7e14842b4852b0d82047c42e85bf10c2082c3048cf508222fe2336c4b90cd903ae2eb80ea8bcb037c5e344318bca10c23edc4cd0fb51e0611c87808d73091435c4ac3801a2f3a55bc56d19cd2a8e2278c3a8d531aa46344a9f8096310254ac23915d92a3e1098ba6834f069c6854a49867e2bba020c4c30081290e1158ac2833f12d40cf4a2d8caa374a372c2230dc9161e2ce8586898f131c6ba42cd859a00fa501c697145904162b6810493130ae465849878ace2fc24bdc45b183525c61648b1c8b0b0da42c243478a3a0d1a41ac5210d7d146e27f851a902319ec6c442b3856634823b9c6b5199d101611d8c6e871710141c5448189022b4a252c2d31b3104360868d9c81071294041440983ea290a04dc09b08121f5c27c8583018e1aac568881106d51d3633d846713611a866ca88ce8a8324144788879158a231a22bc4110c65102604d80e589f2160c06386ab03ea1e6456889890639026e07289c101350bd62e985cd11410bc6208859284ef23744858905122a21e44638d17112a32ec05983c9178609dc39686731b210bbe0af8ab68137039417a89c305ea03944e582f501362cac22b88ed128e1fcc4338913124622fc46b8889089e12e414980b30a82257466d8b490b921ca417782f113b2261c5038409007115062a0895488af2cac22b890511be247c46488b110f60bcc04b829304a21c6c3a886a10d962492350caeb0f2a0ca441a445788ae38e4350877316560bcc3a682f311b2222c14984728ee724543adc6cb121d1d3636588d30e9a221222bc0e516562bac10b86bf0d161e54194834b06f60a3452484570ca62f2c005800912f600344bc89eb0b92201a22bc63b0ee61a5c1948b2b14be343421984570eb51dce54788e48eb70bcc58887730eb62204441855b15ed1dce3b9890a8e9b0cd42e4c097052617222a0cde70f2a2c9c4a7829b11490bd604d874d05ea240448988ed117e08b41758541111229e4390899519ba) (ReplayFast.packedGroup 6 0x2a426e87e50262040a0d0c9c9067a0aec29f83871236080c6d2405180a213e466e405199ba00bc28b821d042a068402886ab0c1635a46a186f114062d042cd88f884f325244928b6f1a92255c49f8a7d16f229920d0ccdd043a00bc28b82151ad201444f085230a3e1abc355830d0612311c20884170bf6044c58684b303420bd4501827912ee23c213ccb4b1721068611f82bd03422174142421d8a0a3372028c05119b908564a489570b9a10da028c8410d5d00be3318051005e1e64666827f03da085427686cb05010856331802f0f3207b4028827f13c62c2c10a82f50be2272c4e1821d09210856585802f0cc61e640f6805104fe278c162868b0b820854248821d04722b9417e816104ca055c4cf421d9b7a113c4f08ccd043a24d445b822b09a908766b48ccd0b4508566e08a090cd613920cbc2c50bda088c0b1827882432bbc2c98411009900be0288b0b0cc61e5401784f702420ca419e81970582391c182419785ea01b430e8d9705b904860178cff09f613dc58587950cc6014469a871315ee1b440368c1105b903066c688c8805f2c2c3ca82f500a2198c0a5802f06820cf419f80c1089a085472482dc8183052c42584e3197a347a017c14b16161e5417a805106da198c4f1802f0182212c271819707ce15442b289e70f861fd400a87b10f8e1e8431e860f15561e2c2fb40c18296030409082f5089a19fc10a821d01e20b74160840485bb278c03682dd12920e8e4a8873b11810b766b986951ad20bd416e8ce910e222c43c283c9186d0b7611586cb123e27e44a5406d91ae22fc115806c842b119c2268c5d14a61f0c403880b0f421edc2ad83c9096a2d620cbc14b10961a0427284e31916065c11c80dd01b20b741d1804d1ade085465e43a3809610441d1406d93c6251c4ae8955129e34cc2ad83d6805f052c11f82bb0da200bc48d8a0908ce015c09e8cb680a32c2c331805100da1e640f684ed09ee33fc6258dc70c620d0419f8ac3080619ec2b8863488071e646ab8deb0c1618ec14086cb080518c667f8dc715ce1c4c31a406d8cc601443cc81ed1616052c01f8d1f048a15c403684910c620ca41a0833f15860fe465784e7135a182c167863b0866100c2a5837b01e2095c1328dbd002e22d45a088b68c63052c01f8d1f03b615c4122879903da357c318860b0c76100c2d1869489b308ac3fc42578d962212036c33d0576272c03685f080a32c2c26c89d307f20c0412b879500a2113433f86e106520d0419f8c6513d62194655885112f1274e01f814b0ac632bc4e984e689b30c042b184fb19fe1f940e98d571ab6136458c4b0b8cc6337257bc16719852bd667f8c5e8c6b347c2b783fb007e13dc1df8831103237f41ec4403929224945a0893e87af248c489844f0b9a17ba10ec4e7043a0b9c6a681d5026e002c52d83ed0c6900be23383d70cfe052c20180d909c200bc57a8d61089201341db81cf02ba0b7c0fa8a5a95eb19ac6c5402f88ce346c01744038cfe052c10e82e71b72075405f84028da3212c11f81490aca1b4464c402f805e362a028c03f0296158c66584e518be212c51882dd0c4a0142577c59703e6164a13fc94904fe171c49f41ed928e24f42e381ec8923124446c41ed83da251a56bc923128e2224452829711ad2b2e3f780dd1a6a0ed402b47ef80ba017c34b466389f2031c3f78857061a311c20b89a30a9634fc01b436786ce198a07ec0fd05c12a6e20e8634896300cc01784b08cc7198c54d8380953b0a4c38346a98d52215a425c56710950b8617082e48fdb02ec3f644ab848a2e52038c461095212ac0388a2c952f2b2c4744a8d8bda0b0c0cd4a81937a217450242f585ea250c2f1889c94e70af456f4a6b89d62ca42724999828a2662533ca811175297646688d10c1a234a52ac0351477025c4d740fd81fa02aa516c86d09d528460f88170864f07d419349a583ea2692282c5050fdd242e0178031050d1eb62b187ad13a613a2238c90b08e10fae63386a886030c041f549d381b21f921f5c5630c460fcc1f58d1b19590c063118d1484af158c19e823f0576095c5cd8a09050600bc37e8d5f06021f920b5c1e502d607c45d849a58c722e2c4d249b58092011c31a430584720c14183826502ce267e0788780931317ec3e343eb8ac6188c1f98d7f195a1eb456b83eb09d6037c657495f8bda0b0c61947558b3202dc2ca465b8cb600343f689eb151a1d520efc21d03bd246e11f8282921708ac46c48ff8a660d5c361484f8fb221066ff8c46834308fc0d047ef94761aaa3e9c3570fa5191e323824701be28423e9c0dd076a0174299869714e51d4e1aa835710051a5e1fd81b08c8f19540ec8a2d0ade0fec304459f86aa3732201c23f050a2a5c14542578ade095a18bc09b0a46147c1d6826f0a42145c0a0826f062e36f424882330f3217142018da8892335cc46b431784de17144928b6f062d0eb616089c9046e31fc141853f0922369218bc93f1a9e23642a98316868b021c04d852111820d1423c8bbd117d0d1604d8521118222bc45888b710821f4c45a88bb16fe1b2c0754087810e236c04d8521065b0cdc4774087865a021c44b8344810f026c29080870759166e3698942810f0cb404d85210a2e167c1a284f9145e278468c86471ad2021c34b8a02810f13e435787f1134628bc04d8523056e))) (q (q (ReplayFast.packedGroup 6 0x148c12d427f92ae175c49f425b8a0a006421b868105aa13e40638c47094a0fbc274420380160754173821303bf0f4c4df41cb8f2219440ec860909be0fec4d2827e832f077c173416d8ca20764304821f07f600ca0adc5230f1e002420f413d840e080c2dc40ab922a255c4a889d1127d024e104820d0b7101c6036801900c21ff421d843f0b6e17ac038868102921dda038c06100be19fc68d84dd031e096a036c663003201b42b485610ada15ac33e867b161627ec03880931a3d01c600c805f0396016c06f8d35029605ac19e84fb15ca02ac721406d803201b40388663032e004c0b6844d08c22c2c4fd813d0bce12ec3178327062e0db4572813702b62f621b6c1ed060a1b2c1b34351916a246446683a710fd0c1618288ba864f091427b8cff09ae312c0e7413d848a004c00c81670d1604d409e874d077618bc193837306f207dc1728cff01b20c5c026432782ce04d413786b919fe0eb218bc3ed147105b60b68196860b243c67182ff9272221402088a084ef0c1448741cb87a22dca0cbc01900da01c403086631a362c2c0cb85e70c5e02dc20282d501be34d4275833d0872103a0cbcd1b00c200640b3826f09c613ac27b8cff01be312c02d83cd073e0efc13b819702922c8a0d8c90906da1bd2038c50307f2193c40a8d1b19fe138a036c01900e201b400981b108c22c2c4fd82ff0bce0f4c18b800b0f7a292450881ca862f0914009800f00ba0d0433082d885ff0f4c1a841cb848a04d409b85bf09220b7a0d8c06d02db091466a801880db01c400c85710cc601c400c81b10bce18bc2f586fb012605b416a8b0b00da012c1de82ff1aa20374646809305aa17ac2f386fb02da198c31784eb09ca0e6467f83170396341417141b180e2198c00c856506a21bec0498033081a0e441cc84f719fe06c402e84b115de18bc58583bd1896319c0b6425796ce24fa038c01900e2003c0098a2308c20f4c12b800b0ca2361a12bc01900e2198c12b8acb0689095e1a08cdc80e3198c03884671a4901c600c82570bce17ac331807115ea1bec193859b0aee19442d78b73010d166e0a58dc7001210243c845778d4a0fec418432795ea011c37d805d0fde015c05585e484af198c00c856500e22bd4193825706822c2a193c4b11a6a0c9c20f862507f6003432888308127037c049814a8a070fe432789ac874b091428183a5188e073e0e782e4881f10d44074093881e024a2b8c46708d20b522b2c46708d2107a258c28510ba269c2dc449184261982238c4670a0a0b5221bc46915f9107e01880330b75103627184e501ba0a141cc8032880b0f344b6440393f61aa21d6c1670dfa312c20f8433085e16da1c7c00d001612c21b6c8b5045623321b3c9151182229c4458041127d0c9e69a8acb0f2200340058033064d0d462dd85b7042219821a2c7cb0ca2002a193cc911b0d0c5e330880e860b18fc48642f18b72063409e8c45108d0b662df8d87027a3112142c5bb0fa216da017c5eb07a626a4017415d8ac20f4c0ae89b084df10e421a85b682cf16e421e85ba82bb2f9c2dd409b89ce2a6420682f0805f0f4c01885ba80330064290809b0cc600bc35f863b15d60d5c615834702ba0d5c1aa8cfd0b3e00346ee800910ca296463280150c2e2d020aec653087210cc66686f303ba059c27686d9050100be0ae80190a42026c575835706a60d5461586bf068e00b4546802f087210cc379827709ee13ec67f846915ed057600c85210136198c575835718561afc1a382850ca610e421986f319fe09dc33f84671a36135c531815d039e296c13782e484ef13ac06f82d904ee1a02142c35706aa0ca45c6859f0ea6196c52c8c65050a25e2180c35705bb0d5467e8753001a002465c4071809613dc62f40198032147426582dd139201c216ec0190a3a2c2c04d428585f2172213fc2e11762091402c427991e6231443b844f159909de2b2856700b509be4da832684af148c565421f848e288210ec51f0a46021a10ac66b05cd07b64918913127a22fc4528b831111077647888f911e62d0447b41679246244c4a38b411279021e4bc8cab1bba31942158b83171901b667f8d3080a3004c5aa402f90063194215886513d625e41a88caa80331a0c01780190136021c28f8523068a0eb4028831704de0e3c47740518d06006404383450582026c291851f0a2e11e40168e47151a0bd413b80511a0e08543d98215089e12d43658c2680a3158c028836700da081467a838902621f92036c56307060e04098820704021f9430140518ac6318c18783f30c460772017c02f0a3e148c028806d0a7a13dc27c8cff1586087c6c0406d805e147c291805103420f6428b885700da2b0c3cc8491067e29240f682790d2636f42278257159a1d8450689d90e3a2acc5d9822b012e098414983a10ede094c17485770de2076440c8ae717621ea2036c05110ae00bc28f85230342145c0b3827f14920874036427f8a46147c28b878f0012002c632886513d625e400a8d090f8508763ca82150d9625ca0b3c0510602312c10e823915ca0b045388a4902ce31c4132804d01ee0e2210ec051005e147c29181a10a2e1e5410e8949122a24945b78d4908e2230210ec05110ae158c017851f0a46068428b879512e6087426d83fb0d02212c12386cb0fe908761808c4b0ac6147c2fd87ad195a) (ReplayFast.packedGroup 6 0x302a1c7c767092d03be230811b022e03bc2c8438d80120e3a0bec64502f90dc62a8876e86df164c5778a9a866715b441242f793360bdc361432582be159217bc35b085505f60be82f686030d6c6648c951a4d0a2e0c48c9c84b300ac01383711035083e10788fa829305244a985db127105262f0814884930eac49d420f93a223da105c561189d05ae2f385610509052e1c083871896318c0fa80f9064904a6114822b0516233a038c6af00e21aaa077c0ef09d504566be8bd710e103be21a839914d5038602483ef00ae038206ec95511760bcc47440a5929e155449e40458ad615b402c402f814a1484022802f08b637d427a8e2112de089469580ef0696195436240a581ba01140178647014a1f4c5c440dd8a423884022802f08b613d44b78e24814b194c1fc89ad0805011629084f501ba116c27180451b9e290405240dd8a4238840178d2a814b264c6e840858fd2013435881f10b2901c656c8be4808b01c4022852f154101c6022852f08b625944f484c700fe04541e883cf025200cc0528cfd15c50116038864d0d7e01c432685690a6214cc06e808507f60f4c022885d0e7d02162b481a104161cfa038c45b0a42021403884f51c42138c090c56104de1ed42c989b5024101c6290807108b613d42718bad0ae505262eb893a81fb15ac2b68056810b13d404280b70a4201c42b940b78b1602da042c4f508b6148427184e5005e0b6c04285f506da1afc36185a9022e00240b540858a423882038c08500e10376298853310c101c6017845b0a4201c406e856110961a0412380fd09fe1afc32b8149107503f622d8681133a139206ec0fd005e17d4290807108b613d44f484e30296037465e820f02d616a435f416b997a09240b581830cae1f9a124cce50719083e10786810ada16a46b786c708223302107c245000d052647f800c81fb1484038802f08b613d44f484e30296037465e814901fa0ffc00a89a317121b5452c414984de15b46724139903a27545ed402f805e14bc4d98ac118b5029661283ff14d60124579402f875a0ccc22d8149005e15a43268301027214c429980a510c234dc1d88b450776180a09cc64d0ad2329c1b782cd07a601142db8ab7041e203a052c02f06020eb422d89850c9a15a429885330f8a05ac43084891ace01ec6e1408588b6261432685690956191c12384030d4a101434b402f82920eb4199845b0f7611c42b085e70d02029409c83b304920dbc5358d3705c202142dd805d005e1dda124c5310a660b8209cc45b15de165c28082590272122403d8248814b116c1d685610d02179c511884f0df6091c20f83b315de164c2808489136a0292238c441139a000e05b80030c5d10ee1cc8b0886f30f4c2db436f8cae0dba16dc6590d7d06462b5868082db17ac345414988b60eb420787bb057a0adc0a485610bce2e6c1bc841e82930eb422d8441175a05240b685310a6634dc0c8804912f610dc16d4191877215fc2028659032105b65d6872b02da32543614149975a116c1d6840f04da05242b5857f0e5613f429885330bf6016432d443786b23132207c24119a910362d6828685430a8443744058a6214cc006440388b614c432983f918c213ac2b78dc487eb380c3cf43ed816e1a3a1d6c3ad07da0c06282833315d620d4329830087db13342908b62877b2eb430283bb975a162430443ad875a14c422d86bf087213d427143b5862e19dc14b43ad88b613d422085211a710e96001851a86f30ecc5aa868719250dce22d84ff1b961abc001896b09110db6298899a868b022c065433389ea13342908aeb0aba1eea193c317079219cc56a4317879205e414e80b30eda300210bc533042d0bc63288a2a85c30f4c14242dd93622d540b4804b076d0b660c482bd12ce2b72169c8db11d21b64476427984de0e64142420398ea20920e5c8dd19be238c47383ab066506c613c88f0834319443044197806600c402c841f0b7a15a4330416d89d6138c07a83f480db008c47f806d1482008a0b5c01300160f4c32c89be827b06c445a40fd8ada09140058cfd0cb20bc206fc355189901c61aa8bea80db008c00c852115d6266c33182dc8047006403680710ad615b42b4802301ba047c09e40238046006403885610ada19f433d806d0a2e147428f81a113f6030c0b680df02d600240448ae501f905b62b0856d0ad621a464d80151016201c3d487b7089e2b345bc89d0804701b428f801900e219f401180df00120b8466e84f9188e056e4d185fa804715b42b58022827b017402b8247032d01c6036852300e201b409e816d09ba1184233867f0032147c0ad820313f6179c681808715ca0bf40f282e482db01b4038813d00321bec3eb851d0a3e056c2f585e70396021a0adc51f09620a141a2851f02da056a09ec07100da006409e840310ae0cf419f84d31aa22b241d2843b101e096a09ec06d003204f433f846708d2118426e82d50a3e080a09ec01900da147437d813d0bce17ac18281ed0d96087e5b78366827b01b400c825b1aa212c4049813d0cfe36da09ec01914460064036825b09623544049821f027a0a14038803307320b4c1c2853f0d110b4e0388c4b09ee13a4169868084b710ec21f85b680e301b400c8071086e096c009824519aa2b8426e820300ba047c1da866107a60b6212dc01919ba10dc2388cdd00da)) (q (ReplayFast.packedGroup 6 0x18e2938402801b0034282401580c6112a006c009053e2e22004c00d0016002400a80330a06321436986cb10061fd43cd80e10031018e18a849080671414005800d001200cc0b580150d6a1b4c365819710061fd42f580211aa219ec33e80630ffe0aec48540639956003400580090f52018c5c6801500420e345ed877b0e4a0544268822b0522094c043808b099a13ea001c82100051346265800d09a114162818c84876b0ed43398296864f05e4148822b01660c9c37184928a0700bc55f44d18012002c26844fd98b214240fa86aa89f7142424244d19756134214fc6cf053d0ad650789d0817317ac11b82b501720b6227bc561168a064e0c985ba89d719dc1548250848700f41e781890bd215840b3828b0486107c120873d130e1fb225cc8d9124a2454445890311de12e418e44df8a8a153426ec0fb006d0e4e20481010ade166420c839317f601320ccc1991311135e429802f10d5134e01788ca816f02dc22044c7899a2f7225dc02f10f90de6481802f11e909be21d80fd04de0de207ec56d01fa011402d8846896f19ec2338469083e060c5a344ab96de00bc19744a59112229446b8913124624f41f4803515aa177c5cf83e089432db44b88d6c86db022c1b6892712621844495447f9602245a1f4c3ab12790db61978927120e22641b6892a87530eac542436d8aaa0eac2ef8a84865f0db448342fb83fa289402f8c22854b1a64495424b91ea0cbc46541cf848a073a105cd77009907f6264845917de26ca074c459090e324c03b80111366368c256408d91160a4c115826d04961c7c3ba88a7058e05441b48707049e094c48a808d01d2255c5ed85d902a221ac41c87f70a26257417d861716b615ec1d481fc82a70aa44454091854a029448a893f0bba1dd443588390fee255c13f820b12ba0fa430b85790b0219cc2ac855702a6024423b420b8eea245449f89d112a202940108903041611fa152c9150986222a105c6e9127e24541b482a512b60bac10544918d5e18a43f142a58496176c26082a50d0911fe38f85dd11161cdc04b84c3144d11c600c89328417082c477444b8d5a1aac18587e2886b022c412442d875628344ec8b6916ba11da1ffc26f07fd10ae33e867f073d0fe6499893107df1b2c49643b7998e0e7c205842d08010eb6017847e86db113c48b434798c6327c0264339927e2dbc48a80a51a922a12183c6ab082e153a180c433087e1532177c6ad0d5614343f842498d22085e15e82c51266008c5b689030586230446c8915111623bc17585c9124a230446c822b1206222c48a802311de0bac53c871b0ea2290c0568a12842708e41328307014607cc026420b80da24ca101c5610bce059c10541818cfe149c0e8413f805e2382077c13f0cfe19f40b385b90ca217f45c9800a81c313e43e740a5922a0eac49f409b84922442017c02f0a4203bc00c806d15a62bac07282db06da1afc04d8dd707f21b64180409b81c200bc077801906da148416d806d15a603945758c21014a179c04d40a5805e1484077801901c202941a38d1115d601b416d835d15a6039416986bf0c762c9c6668181129623f4469893905da08cc2aa83ef0f2e0f9c3dc8ced09da1a9a0c0c02f01de01b4290801915a6039407080a503020d1c68882d3164e1b6447d88c511ee08cc2aa87410ee2083a052c0ef15d61484017801905b603840368c2115a60394169836d164e0d1c489892311ae113c1198213013600bc077806d0a42006456980e5068e244c4aa894f164e029449e8de50ee22742070c0ef0a4200bc00c836d05b60d1c569806d042e28d40708009001605ac33f89fb010e0b0410142cf918a23dc43b8233075904862aa833881371584090809b09d613dc67f8467076e2bba109c9130b82179c66680a509aa24f2077c52101de2a0c109852101de0bbc35f86c30caa2e241678d2a842703bc2908a830a4203bc21a852104261b0c167829f0db6008440142cf89f220d47038cec853f003422541a78bd2300a077c0ef12a6069c1b68521053e118435f8df9087210f41eb8470853f03bc0d3829f12b214841678a4d0dad0b3e01780ef1222248422781a706da253414f8959128a235416788eb04662ce4202c77f13e10b3e07781a7053e256452086d6853f0db429082cf1c19069e0778213171210144ac827b0dad03be2908491034e03bc61486be81df03bc14f869f1c390a7e14f80ef0daa247a14fc5210856293424881a706da03bc34f8b27005e1b5470d8e1f11a6156c42c87a509420a7c44244a1805e243c25b85d081c31484006800b01c10fe62908a4d07f2200a0d3c5210d8603bc34f81a688e328b42c8442b8dae03ba1ebc3530d850e36006800900161f0a077c2130a420f5c2308a0b0d7e03bc1c689a7087230a42c884eb06a621b21ebc42b129e11c44a38491164e1484476855b005e2554695863d149a235c11983d6892310ac2908c2b1a5511c6290836d086b069c361442b842614842158e0d106a0b3c32f442b880a14841b68009001a002c00a86db100630ac05a42cf8a421b0c27c88350872336416780c6880b148436184f9022e33b44d18a928427148441a82130d85100e2508a0a87f314cc55e43ef99c623a44a583ef127101be6a9806e81c300245358b03001203841ff43ef8d3a155406985f6875b23cc47d898d0aaa) (ReplayFast.packedGroup 6 0x8f4027425d84ba0c6418d87e904cb1f8c355425d8d5a1abc31687e2848f10dc17b81bb8a5606ea111c56116aa13dc16e83cd1a6d088615b84cf05de20f42c685f0833717b4016819a842703dc105c3830712081409941018ac618844e286ab020201340f88393174906ee296800c836f091c02741b3871e1e72028c1670b762d1c69b8050831708e417241778cf6118c23086030c1210441fe416188ca118c02740e180be01841b1405b8bd617b4161805b0cca12342668019065e12cc0b080e10fc6143c18c818b146d058649c893510fe24dc46683c913e202cc0bb40e193c212342668019065e170425980e10d561c54357860b15b21fc443e8c17082e152c28b8d43075615e43b88a3f159a190a070c69f01c206ec48a40e18d3e1f84429892d1252161c075405b899a17b416184b3046e06dc0708bb7035e016a070c5eb091a17b426681b7046e00642e082c30d3e0a1c0d78cd704ce1fc4045850d145e27840dd807792ae24fc4a8860d0671016e246805b046e17ac00c832f0bda170402182c30d3e351c06289bd02c202b408d87e306c602fc517806100ee14e413280e10a96110c0d981bb9ad21f844298907125a24a40758926836725240528dba80b708dc16183130566098c0d981af0702016c4de41b7858600ec295852d080e140a01dc2ef149a1afc3618a8f0ca610cc56c8c170a961024286803a80ab091c02a41ab88d633520c3ca1b0d86313429b800c8193312c1f5409f899a03242428b85013e013a0c1c22b1539055e11b82b702ea017408d81950189052e34384c91c8e179c11b883d02ea163c24f84308207119c4f640e186ee31ea064cc1f18f10276051850b0909012e33f8828800f0c4c15f8007047a292c131809d03e6012c0264007857e001c61687e30e29001e00383e50e290286367893880b701dc228405988d2119c027403b95b2062c31940318cfa08ec11e82d4800f001c018841d0e2a00ea02bc63f12a500ee00380310836107402c89dd057e015c01d818302ae15b40a1862f0bfe2fd401681b706ea36fa02cc0a108be122201dc0070062106c4ee804f08ba00ea02bc007057e099413180a102ae013c2b5845d0d01013e02b8058807726143174031857e2ccc631820a800f0afc33e823b047a001c20f80c9006200ec1d9841b0c6e0d1c12e81ba807700c400380c913ba18ba018c007019208f411d867d083e0afc01889dd009618cc0f9803a8097107438a403b820618ca018c2bf0766106c56c863303e606ea003c2bf0bd2001c20d803100762b641a384810e2900ee027803a806317a420d83b90c5e2c4c02985b1005a1b92003c5e9047a08ec33f867d000e012c208841d0912097401687150c5e00c4215835f00b3016c02c800c806317a431782bf0b6616bc0db822107e1001e2f4823d046e08e411d82bf18c600c43178633000e088c01686e50b6616c4215814b030e0384200418796be0e020a5c67f0cfa00bc2008b250d7d00c6631823d04760afc01d80a306d6013401682230dca061c2d9803108560fdc00683890222052a064c03b04ba08ec051836b014215a415f841f037603240d541bb883606ae0268103805a291a064c56905e219fc025841107e20e7c2da802d037500ee2b4841902060bc401d8c35019104ae20d8488820719fc22f845d1b06055c20f40c9857e30b45ea86388077106415f8c2d0ad218841b5803b0c4e19bc525826b1bd2084c33f823d000e03242448391077616ec32781ab0fa204ac081811706fd1066288847d0bd20afc6168569171618e420c841b0c9e12240068adb0cfe11746c1815700ad11f62f482bf185a15a40308651030e11f45c586390836122422e8459189d11f661685690c4e19bc525867f0b7e2f7c24444198bd20afc6168569171618e41f8841b1b0612240ab845f08ba1a921a0cc4b06820e12201c313026d0fd648a88a7111623041b382a71b910f1e04b84c302a20a44115870713aa007a1cdc69b124a0e36017891686f3239447c88cf158a2202145c02f1259078e0f18132848713742a241898d360de201ec28b0486062401e89a702360a1c1e78c96862b14dc29a800c8613009c01484931019033e13d80cf053f00342958a8283d3112c3f4850f061a1aba0d8c5e3140229141588af107c106b62ca8593035a11f420c884c8353158c31086ab0b2610643ee4197804204dc1748015157206a439189e50e42263c04b846d0756130c0cb84770b82175c4e08ce2835329e426c88c4832f0eac51484c309da11dc35586730e4d04de357850f0fbd03fe35586030c0a14342b783fc81eb246447b83c711c501e666286c1087e1b0a027c0a306d5010e18486af0086013c017806f89fe008a021c3090d5a1abc20e80f50472003c02187df009a2a5403c8a9e8087011c07f8042809f0c2435686af083a03d411c804f03d219bc026806f01fe04dc02140f584720c2435686af138a1fa431680f51aa6057c3c04125858221dc47884c30586224c01a82b7118a0a340d888f30ec21d943b480b3141a280452287090196022c0cb82391776051447e85e3035206940b9817911f20a7c47b83ab024a2da214fc5e70ac21a045a3839b0b75065e0d887690e6221dc46288f3016623c422788db04662d244c6827509720ca40bc86c10d8623e432b86590a5a0fd2043c02f1251)))) (q (q (q (ReplayFast.packedGroup 6 0xc44fa84690d561abc0fa84571ace29fc199813b0aa20d8428b8dad024a019436984ab097101964ab88e9123e22144698ce300c90216022846900de0064017802308f21f543058ad90d5e1c541b082e90846268c2748aa701a22bcc3408dad0a2e27ec10f8a4f014e2cac01b80850395029e15d840d139502162a889fb006e029c4e58a4f0109029e2a880370b8216b404282bb050d021604280c1055e0cd416587350e661dd437687bf06a21aec2bd815116f902163cb87350596010602088cc808b01bc00c802f0046011405e808508f21f544fd8ad90d5e1c545538a110d02119c027868108ce2b8405a821d0a3e2cbc0ef408580de006405e8045005e008c05385e701ca1fa455380850d621654340832515a103960378019014e179c05e802f004603f412d80e481fb01bc02280a7003203f400980190bce36b40ae40fd8bce02f407e40f580de00642f380f501fb159427480f30fb103d62f3801307d5029e037802f0046029c03840bd8ad615b402740a7808a01bc00c802f004604140538aa701ea02f407e410580922b645d740f5808a01bc00c802f00462a9c07a80fd809e119c0c840f580de029c00c8045005e008c5538cd518a201342b68ae1023a1134009803701fa170417785830c16105c28b851f0a46044c1e98a81001a361c25984a10972204431d80f5028a1aec1bf821881fb01bc00c802f00462a9c2b68ae100261aac20b85831b3e147c17040bd85862582022c6ab00de00640178411008a179c31981f50d5d0116022843b01fa0ffa022c4390cc2383c02e804504f101be02a897c806f00dc01789e31a320156017806f00da1abc623815b06e500de19c80bd00aa00dc03f8105189a06ea082c339017a015401b807f01930d540dd407f8d86266c16d8357001901565908930806f0f3419c80bd00aa241c0f4807f1196010c45980c908962b6443e80370d861b04505851703762cc448b820d04c20ba4171403790fa010c459832906ae0d5401b800d0ed610cc180801701c3132c48b40c990ae2ba41a1841d01910156496892b125218f402a83cd120d015619c8929125a07a436f892700aa18345a0891680ff08fc1a983d70d8210fc6fd865f187a08344c882e7061a01fc07140bd854a24ca031c16b09961a3416289c91382119403184290be202f4082852501c104160bb81610cfe19ec006818d02860ec40e484a30fc630c41be86ae817b05c4508861880c7132c0b581770d1a0b144e089c900c602f42f3810482ef017c0978529186102f62f884610b82116423284630cf602f40bb84af07aa10bc2a685450262298c28a841d080e16620bbc4610b82116423281610cfe113433d8525001a05fc0c3840902ed061e5958c0f02820e8c1f78955114a235c14d894e82ff075419f82e718860b7a0b5c9c1030e1494294800d0996058433f867b02d617b40bf82f10d1a06d40a1898103ae07243f1807082d7132c0b585f103e20bc20b5c1870a4a14a404184a308ca118c0b0867b02d6361c641873d0209061e13e80bb099611942318187095e0c8405e42f180c6337213ec4cb0d1202ec22c84610bce17ac1a3410588b211841a340e180be106205dc4cb00c6058417880bb01c20d3c1e8827c81770584265873d094e02ec0828437882a090e18084330485038626580e10863105420fc11118610a8620f8877054221c220fc41f054e0a8c449441f915a0aac44642f18996118c34682bd030e12bc05d82f0882b30c417b803685e3132c03182f10a9231ec3578cdc85e3132c344806308b2118417880370a9a10542f881f10a290bc62878cdc830f0f54217805f09bd018e231816105e2061c20f84cb0a4e018c35f8431199210f413e44318a4e30bc58f8cc5158d09f613e84ae883f1d1c361841f05e2058433f867b093614dc00686c10d121a3459781b5058d05de0b081d702ed107e23284630d8614dc29a80831b150fde32986550019061e1fb818688330f4405e84ae87ef058450d8cc905e211841f88459058e1a2c2f3834687e305842f5849d13510bc617883f108b211840b0867f0cf60fdc24d85370a6a1a24346800d0b820b141a586c108132cbc203c14510fa24a448388b3119620fc44c43f787e2118446583f10d860d341a5800d150e1afc615863b08b21184226892906722cac1fb879513c21d043b8892b125a249c4e8890687ef0bd41fb83fd8ab624aa1fbc76f0efe1c1444c43f19392126c52641f183e218b43f4862b0fc61abc07c8c8f0a9107c633d845908c61aac356850d0fc607c45d243eb8ace3282147c585051e22b21f2c5ed13810f3626687db0d190c5e492831711150eee35686ab0a1a108a1c9c6770ce6226443e88cb062e24a21c7c9e106721dba020c8a9111e231c0208872868f0d1c465437f8ce62d942aa88d111ce227c0d3888281130224027413d86c604f42aa88fb110629e4486437583761b0a167c2cf11b50d8e5c088b486bf1b0408f86be868f241c459892710fa0f1c44c433998ae24aa18dccb317bd0c6629386bf0b5e12ba17bcc31009203ec5df42f193fa286c0c3834d00190b9601788988327064c2db42dd837600ea0dfc02f124d069e059829d13de1b720b2c02f1165051e2b082c302ca069c0df81ef02ca051a16ac0130ace151a15fc5ed13e50ace18e891e84cf0064498423d8476) (ReplayFast.packedGroup 6 0x64a0d9c67903661cc41e0833a839721f404b8906839323d4562887c837b31341ba40df89960e3203fc07f01be06ea0dbc33d123506c6294865c834f16940ff85a0833f00bc495418f845627fc26c413f83761afa08dc85d0b7902e62838aae814f02e4053403d857a00f2089c2bb0d2102162f582d9048208dc016808481ff04fc0cf80fe812715a404940bf856e08dc0c78283137a046c05f409d899a285422c8a57013a044c2098190833f23a4470802f0d9623ba0cdc23d0d0102be15580350ac228040d88b5100e9023e057808f033311dc42d80ca8283150c3aa40ff91da038c470407981fe01e4080c199067103fe476803f005e2a9203cc07901fe23bc06b86651156050447586ab0a1a142408088dd11c6065c43a41418042050207fc021066e236a03cc02111b601e406b832c80f3236c31487e311d2189c1b586d311de056c09b80ff00f21af407c8c1881ff00bc55288ed11d2199445588db01fe188447180d70db623ac43a83cd032e237207fc137005e09940f3876b01fd06660178d1881af035c5448374827f236c19b813f11dd0646112842f0a4a29ea0c6cd590949061e34e8e14825b12340964181805e066204fc07b013d030606083ac82ff118425b417d8b86186a0bbc5c302f905c60cf802282df00bc59f40e38fae008a03dc45d01c5013e03d804e81030204027407d80fa013a071c45f009d004600880e2801f003c07140bf801e02fa0b5c99512ea24aa0a0c8db0db623a206ac2430d7d01ce310803300e603540a081610c4629cc1fc80cf02b603bc1948cc511ea08946a281678db224b20b0c3e501a9050606a85ed1399035631086230fca03540a0816719b905060b5816101aa01cc01986250fca188c3108cdd0282272c4e481310576132c10582e918960fbc45f88a51226222449188ed012e0a9c61f89ce82d700cc06a893282c3058406a86210066303c03982f5028205ac4ae88bf11ae22940e6822b052205e44c5872d0dda26543e085a70d760f041e485171246018c5b9416b87de24ca0b0c17102d60ca40b080d500e600cc3f28621026205bc31286230ac6312c573838516aa04cc5bd82011a9a18220b8c32902c2035401986250fca188c310816f189604c410583850d0e04cc1008061045e31da0b7c93307de336a0b5c1610fca188c0b3c50b099a04c45e941618c42035466e415f88d633aa0aecad7120104b653e86a081ab01cc067815b01ae035416387ba81af2a241ad829e81ab01cc077815b0652033c01987e50c4618843058ab10996059c29f812d0d7e19541ae4073806618943f286230c42182c06a86b500e619fc11b82390476035c067815b03020ca40b584ab02ba04b41ae86550d7e145c08f8ad702c2184c0af416b8a16027a0aec0790d6a12ac0b3822505ee047c28b8ad702ba184c0b0c6d9123d05760b0815d0f71059e35a84ab00f212cc112811f15ae05843dc86ed0db22a5a0b0cad7154a057c28b854b09da1a9c17682d282bf2b5c36c82d3110a0acc469415d81ee1bb43b18d8f14fa0de207bcb0710ee224c14e88c480e7035403980ef82b60d5c1aa829e80e703543f2862300e6163422a86871aa6047407c80f704d101ce34582c101de158c06a868112be00cc31287e50c46188430589c10d1201e4266822505aa0e740ad8c1500e6182427686550d7a152c096850282b71b0c3608655037501ce1608079051a1a042268329182a047c56b86090caa1af4039800d028a04b46a9854a80e72a94039411f91f223cc43b889310a22312039cbd100e6239444888df052e230a039c2f505da1a9c3dc87110dda363c54b8ac500e6223a077c2b708aa133a06cc4bd0639035631080d519b9035e161819a81ab188c63182c10c4a1f944e185ed0b1a084c13540a992ba23b446b8923114a069c44440a38712047c1c1409397362e5c027403f8b8a2c3c47640338c4200bc0098c48801702a400540138c4a33fc3f285630026003c008846901ae1394665809f0a3a148c00c85e705c1004e3128cff0ac6004c0278467007e0fec3c7809f0032179c04981a080271f94019801301aa006405184c681ab057c11d85630d02179c22d874c8067189467f80d90fca188c2b1844701aa131c00c85e701de1a0427080330c9e258c0b340138c4a33fc2b1801308b6118400c85e702b6139c2fe826e82b7148c28f84db006700cc054c1d70341004e3128cff09d213946658bf70bfa14740068013003202a426340138026063410140a98fca03dc3128cff1996188c05484cd18ed03660ad80d900d9056e0178621189103663f280d90c4a116c28084e907f604ee5188125848a06da07dc33d0606215c356841d07060e0407d81ef0099001e18980070d59047e1028c70823b15242a7852b0449014e5d6805304621802082c2fd0dfe2924638838881fb0a2c4ab40f5845605445b540e584462d3402840d1823e12c2060c5f1017b01bc011862f005e33742668441058a0fb2042c5eb057a021205ac28f10e622a415188c4814f17ac15e840f005a02161e181bd03d605ba037c019005e008c4fd8cdc80cb0af44c1402389f2008a022c95111de12ac46c82330063255c13f893f014a32d2011c085008a004403780190d56008c2f38561112e37fc3f4868b17360ffc07a82c6804701bc00c802f008a0044042802300e2)) (q (ReplayFast.packedGroup 6 0x132c26684ab096600bc66280c50782034433d867d0ada15ac07b811105b6308458f836d0111044629686bd023503de33e855113ea03fc35a84ab096600bc34385a906661afc0458517124e0ea443e8185118d034601784b30996133435a84ab01020ca400b801b15a601044fa803b018a0f0466280d101ee14b408840f7998a0d7442e86590b7d031607b8037018a0b3a088c08102221a1c01d801b008227d456984cd099600bc03e812d009501f633f823d076e152c1b28c89073d012e3408825009601f46398ace825b08ec0d540d1865203dc01b86b509560b3c662802f0962017406885bb03261ddc0d540d1878203160b3818c8077006c0208ad3002e020426684cb04be179c2b0825d056e0b040e68cc50962034401d8d3702220dbc2a5404180360204020835906b606ec033c99b0019010603380171656006c569803701fe020419486b509961334255802f018a154425d812d1192231c45488cd00820eac4fd80b5059e0bac603412d965600dc1a389fb051e2cd448b40c580ce006c266802f02d6019c00b8b2b00362b4c01b80810d6a132c26684ab09660a3434380c5097604b4482891d116229845b280970c1a06e2096c4b3006e0a3434380ff0d6a12ac59580c5025a231c52e88d11152233404b83ab0aaa05ea096cb2b06521ad425580b3131a06cc394872f06c61c743b386dd092e145c1e0899b050a0d3416782eb0279031648f888511a6252c49c80b30aaa06ca033c01b002e020419484cb099a00bc12f85e70ac2019c0968cc500763514062892c825b15842f3834b13f604ca033c01b0ac2179c12f8017010210a466282c709620344088803b0a961f8c31681ac807729bc112401b899600bc48b801701fe020435a84cb099a12ac259802f00360d2406b8359006e06ec03386bf0c7604b453982bd0d1600ec2e08071120e13b40b48a6714e905a64f0822d0bde25044a189350c1a079a096c08100360d640dd80670d7e18ec06b8037002e03fc35a84cb099a12ac017822105ea021c1fe85ef023f08b445940678102006c1ac835b001a035c1a4801709961334259806701fe1ad4255802f05ea04244a389011112253c4aa8d4b114a0f240c38787043622fc3778999108904260b388f480cf108435a84ab005e29cc15e81090ec21dfc0338d4b072e1b6453e8942821333344f080ff141a0e3c116868b0b82047c084891307d22ee208fc90f127210b445d4109941a1b6410788f080cf00bc3a287610efe24a435a84ab178227841e484970212047c2e38067034e095208fc93713e224e200dc01701fe020419486b509961334255802f0036047c394876109a605a43ca812c82d31ad4255816910de0c8c44e416981fe08cc0178271053a21f208fc02f119600bc494801b002e03fc04083290d6a132c26684ab034608cc01b876f0ab605a4441876901661cc4139811f053a1e5444f41a38792132c35a84cd095612cc01781df0102006c26584cd0d6a12ac00b80cf01fe0ca401787690e6204b643e811f958a0e9c08f82bf1159006e265801701fe1ad426684ab005e006c49a88cd10fe0f241198ad50ec21da41c78731158a033c47b401b805e24a401784cb099a1ad4255801701fe24b425985c70aa607240968517119608cc0d18a0d0ede006c55286bf10a62bb448341a3805e12cc26584cd0d6a12ac49685c7039204b428b877f034629b20e4c553099a12cc3b08765141a29144ca81c9118e0eac1e48a6d07be199c2bc41c98ed21cc43b0801701fe1ad426584cd095600bc119838f019e07220f3c3ab0bae2d0454280971101005e040835300fe1ad426584cd095612cc01780170f0a1d9c48b89290792077e23f849683ab364c48f401781020d5c1aa800d03761afc31d843306a60d0c077807f06521334265839703aa247c4a1890f110a234c1da801714da228467482bf1271075603f84cb01020d540dd86bf01de18ec01789290b9a245c3af892a8103132c0ad80df010201fc36086c31bf606ec295820d033a1b0c28b81af805e021c496887d08fe2ffc495419d847e085461e408181be056c35a84cb099a12ac01780ff051602040de819d032b00dc0d788b3045a06520d7c2f50bae17345398934833b00dc35a84ab005e2cac0ca85cd125106564948e19125505ae0b6834682bf2d84438829d11510316017868702be22644fd80c482bf00bc0ce80e5033a0d1a099cb4f00a1020604081d4818b1b6447a4083825e0e0c1c3830f02650206040828b01fe037c0ad86b509961334255802f010603140b4815f080905a6441832311a1057e59c8233119503163b2899513e224aa041c0df0b3a0a2c0ad86b50996133425584b3005e031426782b7046e28140b985c1015a2edc0d78135032a08443628517092a05ac3b24081805e24c406f81d5037a0a2c0ad80370d6a132c26684ab096600bc36086c30c76145c0dd852b0a7614fc10382110d5e1aac174860b010204b46a18761010609745a0892681072cac0eb876f0ab632fa040c6af0d5607d417483d90d86145c3608dfb01fe00dc35a84ab096600bc06287c900e22b440af8a73080205a415080810d0e075c0ef822d187a02b404184950d020dc43b041df8cfa08a42cb83a110fa301c51e890c83af22e42ad883681031a2c14182890b1610ac04041d5837a021a0e6c9f505aa) (ReplayFast.packedGroup 6 0x95c666862f0b82123425e877301121ce43b8877904ee338c51f89e50e920eac05882ad0df2039a061c94b017702ec4a740a7814e24aa05dc6cb00222542053c011014d02e604583ae814f2d4c49940898be62c5445d83ab142a133448740819ad2020404e802f011102762c38948811324a4043c63d125502066b480fc80ff255c2c389490bce095c2f588a712ba25442e080410cd201cc4d0888b122a02946a782b480fb008c31785c10e7201c601780bd114e008c01b806d014a03fc0228071044e33ca039c8551891017e2f38b42807b00f4053404f8d3218fc50c40499a56010634f801a8077265c4c5401788b2132c0208b73095a14a400b803b184602e200bc45900822dcc29480111342005c2658a57178a2fa42a78cb30321010626584590022012402089a103622fa400b831b14ad012622c84cb17c101065ab804108b2017c1c88bdf05f601242d5804e80e3257449f88d911821b9c4ab405f89962d5c020845901d22bfc2d583cf009f210c0278680808311642658b570d1a027450b82c30a0e17c401d85ab079e066a01dc45909962dcc2568529184638bc1dc84868037004466e40178a123372008c017003600ec00880cf138e149c4e48517005e06bc48b403b819e005c008868d138e1afc3618a5f06f60c0200dc011002e271c00d80ef02b6035c0398563198a33d40dd84308037004400b89c70076149c00d804100fa37ec21b40418a4e005c34682b7017606c45b98415085e137a00dc017003630ba01dc0170022271c0178929005e23d400880170d1217b401788990076247c36c887b0022005c06c892303d209741e680ff07c622c448282eb1746025c261872313ca1e9c23a8a5109da048c183811c807700ec00880170d1217b42e089c7005e010407f801b00e207a41c9863b02ba28cc36c87850ece0752020c19f0022005c34485ed138e00bc0b380d90516017c0208a1704ba0572020c0170022271c5588871147a010428b80870d85017e0cf80370792005c34485c11c2a0a2a01dc0170022271c01783fd1251004601d805f0cb206ec0088017142a195c21886c2809b013460f85450826120a02fc011002e1a3416185f10d11004601d80170022196432b81bd0376003402f841e8023004436180170d1a1a2401d85f1058a10c402f82428023005c3468689010200ec28b852d03761af432a8211041a17c415e82c501860044064807f116e22c443884bd03ad01fe00b868d0d1217c416282bd13c200dc2e08081007618ec0df802f00fe350c06280ff07560224068407f802e1a3434485f1036a0af44f080370b82020401d863b037e0f3466680d10742120c33d867f00fd03462bc8bfd0ee21df406840c9805e1134197848509062fa4659811c802300ec0dd80810a5a005c34686890be20af406181b5058a19544f08037041a081c10886bd0a2e0a342e0863b037e13b40088ccd0c5e341c0648c1f03ee0ba435387b90eea1c7c375857919d20e84068879717420942068c22b025229b446440c985021b640ee40118076195401b820d010206fc017869f079a143c3f180d9018a03fc185839505be004409240c59a8627841648b2b125a1bdc4c78995041e33a417589d1197d0226305844b1999021e00b8a5f1bf60352040c0170076270429380810cb2195c18c810f0019020600b89c10d1a149c2f882c300c6074201dcabb005e005c01d8a17119600ec00b8a15005e23d40df8071002e00ec50b86890d1a0b0c064808715a600dc07f832b01a20364040887b123e248c48e83cd0c1a031404440818076034406c807101fe005c50b8a15005e01f428b808081b300bc19783cd126103460178166819316742f8407f828601ea033c72d132a173c495403b805e00ec49480170d1a1a2401d8067058a17c2033c02f116606fc00b804100ce01c4017807d0a2e149c03f832f079a0424498407f81fe00bc49688cb0aa601fc175855301920e6c43d876f031e1b643948541079a248a064c02f0103036443e407f8312231443b879d0ece0c8c479407d8d8a3314218406780e2019c59540718d82032435f4067805e006c08f80fe807701fc07f803b045a059201dc03b00831dac1af8dd9001900ee269803b002e1a242f582e4807706fc01d804100fe03fc5698abb123a247c3b5835f027200344fe88f280832aec458403b84da057c01788b3091a01fc07f8ad3006e06fc01786b500761afc0dd89fd00e20a2c27685090956053c48688fb075612d440e89df195100ee03f80ff15a606fc0178931125a20b4495401b86a60f5c3608a0b0a5a06ec295820d0339005e01786b50966132c26684ab01020ca400b80ff00362b4c01b804113ea00ec096806701a22984466887f113600d411980b3053a09cc59a872f0aa21e9c3b380cd15aa1b7409183c10a2e064c4cd807d0d0e012a033c0670076010404084cd06b20adc16e40d1899613340408329002e03fc00d8ad3006e01044fa803b00ce0224177860b0d6a12ac25d80c5805e245c527802f119608cc05984d50aaa227c1d5829d0cda2632044c6b509562434123890510f2231c44a89090aaa08cc57d406780360204044834b03760d340334089803601044fa803b15a6132c26684b3005e022415b8237017e0db441240898076006c5698041199a037c4fa8a4f006e005c04083290d6a))) (q (q (ReplayFast.packedGroup 6 0x1674014802b0b82011441980011046154c50e877f0f0a28343b38077102e207c06d844080030114419882f0bda1704014802b0022000432085a70f0a1d9c03b8817016e207a03bc48d096a096203ac805179a0a9c40040458b3a1a0c1d6881e801f003c431807710ce217c03a804480ef01dc007c00f09ad01de03b886280eb1b4c03a40459092038c429401380221b4c004400f8d9e217a004c0130012003c12f8470801f004c0078a7311b217b44458009010e132c49280b3008a257448a828d05860b14460890304560be41ee4045801e17b40d480448027002448a800f014a004c14682c3042e0b1415e88c11116132c48188d90456249460382f905d6257403f88ee8027003c0b68012810f0924007401388e200264998009127e021c0098044810f003c27a8089010e0112044c15902c6027a004c44108b613d4266800f0aea02f45d68ccb0d922e4c6d68009124a026430589b90301021e2b18754810b1b041a5813e80f7243c53c888480ef217c3658075802221aa039c569010901c6017881e80c30af40b68018807f303c036803e80a701dc496404b80b21a02007c9570003000449f8071000224fc02584cb001d012e48a888b09860114000893f0ac6229c49284ab0096240c02988d909e602cc2f3825f015e0b1c3b287010399014e49289151116130c0228563114e11c42f384cf00a202bc46080a70eb20e845d9404b800224fc02580611395012e25589151116130c0228001127e158c45385e3009625242f389c300a204cc05382091a9a0682025c92511b202cc1e4817915aa304c3b486750e620272007c9c708e1000602288a70002257400a80210cca03fc48188c102a220743908a0100ea222a000c575114e178c30b80410002089c00b88a7118205442ba891507ea27545b44001808215d4000800f04720b0457282fd1aca04140f2818b025e03c44bf80530881003e0228001124a222c25e88a7006a01042f1861701221a7c2ba88c1043e054415384cd00e6014c41088d9045602cc346808d0f72012c1748b870116122c2438c1f0a1619fc03d81d3039e003c16f404b849e1a9c39184ed0f4e0d1424540018aea011407f8001043e13344108932800315d44538001129217c42a984cf11b208cc18b40018082222c45385e30c2e02442ba80450ad2314c04389150956012c49284bd006a178c43587f710722364119829d01662ff4047866d04e6155c2ac800106620f142228ba880970adc11b80bf0095014e1d08045114e178c30b869f0aea133400b8925013202e402989490be2157c1e487710efa02243d74053808a076c03d81e30ad2014c340864f05ae0b440068bb519e502e60228575002e249404c8bad07420ef431d8b3d129215a43278607001a106c31c81ef19e604bc1a04099874215d40ec83bd0c76194459e894881231a7c2ba80450ce22c3c607806d08b613d46658441002e0e845d689250af234fc3b8800d0efa07641de863b0ca229b44a4400f822e003a044c11319e501fe00a804480ef1b4c47a4049874a0062022c07f00ee230402287b90dd61c7c2ee895112ae257402489250112245404889f1129202643ca890305f229cc46c822b0e6d02662f38561124a230402880a707422ecc4454089899a01244928077118201143dc86eb12a2255c4f8894919ba272434689c713f62364046893e8093254402287b90dd600c4044801719ba132c4e08795138e170445380491291022603b80450f7224cc4608019012202062f389c080ef01143dc877512ae01dc4538081127e176403f895d19ba2c5c043cc53014902060188951008a1ee43758077114e01fc4ab85e319ba270c02485e7129101de15f80ba808b01dc040862f008a245426686890e7224ca040c045079a245203bc045122a01c62668689016e24ca030c5e708e10116061846d12a2255c01b860f008201843538045126501262ad875f0e0a24944d088d8808b00dc00c806d01fe0bcc46089fb1386089c2f3804900890186020846d0d4624cc00c806d00c2179c12f89c11396270c146892511b22cac44584731181018649984ef09e225444ab860f12ae02f4453893f0bb225442aa846d00da03fc00c886b0fee20e4018803700e227443b887890bf2070c0e28a9101320d9c024c957114e24fc2ec89510aaa089c11b80bf017201da018c0c5009202240408011019209b44a8808700fa18ec01b89cd13862df411584ab006215845a287950b72029c09980611a6d0326008808100fa23644e580c500931a7c02440c581020044061c933005e008c4ae40bb817a24ca053c597026a2d5204ec9251c2e2362044c07d1381021e0448081013a00bc4948089010202740178086811303f4040c089014e02044aa40a781121ad403e80a701762df43b986b713961ad434f83f900da03744e08c7c817701f4058c9c30ee5029e03e89cc811318fc05d808180460224496407d80fa008c495808100fa008c5a940898c7e24aa040c01100fa01fe011893280fb02042f380a7005e022403f807c811302042f380a7005e095c061862f199a170431f8089162a0eac39c890e81131de43a480a7018618fc044891f08c202042f588a1110a00d42f3802f04ae18bc2e087390a3a2dcc13b83c117c5022604085eb018618fc4508885006a217c41786490c96029c01784250bce) (ReplayFast.packedGroup 6 0x1965c3808b098e0052028c0510035016e008805680a3004400a805100a702dc4e6405180a6248c489801900da12d42f385610f2a270c452868b139622fc0288889051a235c595817301662952029c4cb138e0044029805780320052029c011139a02dc00a40438066050201ec23d059a040c0868382804f1c5c013403780220056021892d00a600dc004802d124e1b4c1fc88f5026e24ac2aa8015044e285462982c10966241c197857c802b014c09b892b002a03fc01b803d113200b449388b3045a2f6c0a7877b089a1c9402b84cd09960cba02bc03d113200b449381510d1a0a34129808b09f6072a029c3f900a60ba400a80ff007a22640168927125a0c4c01088b3125605445ed877b0e4a1d5c153887c80a7014c0044015802a0fe2022c6cd0011010e01e8899005a177c4934015801200f444c802d124e24b402183cd002a22cc483892b02a22f6c3bd87250da623d4354833d1196060c43e4037801200dc6078015167500f601e88f5002624b201ec045125a015c483803d09da00b449382c50d1a1a2c3e6816d125601f4494860d1682038202bc0110012133434682c500a500f60168927007a241c02b88b310fa24b402d85eb12520044266801700121a3448b8641058a0af453688cb0496055202dc03d139a241a02bc03d15f2241a01ec87d007a22cc161805712621a2c346805b01c1015e34f804580220fe201ec097005a249c51487590eba263c392803d11ea0a8c0b38931125a27444958015026e03fc17489ce807b00b4493809714521d644c7892d008a24c401e8a650bd624a2022c02d124e025c5148759131e24b44e88021125500f634f89db003500b6008800900a60044016403b949a232a016c92d0d0600b462988b30f2a00f4494800911320114465822b0522015c07f83350075015e4598795113221f4153803d1252011446581790d0600b419384cd122e03a403181fd076602b409d8067092501163418855005900f63ca803c805b24bc3ca802d125200f62f3825f138e270c4e5828d096600f2016c92f0f2a011411382c11c8e21f42ce8899065e245c01688cb046e055c0ba8bed1b0a292c1fc4045916624bc3ca88990ba61674483800910fa072c153803509860114197891707920c9c46582bb125a190402b81b7141205cc056814d0b4d015e49680ff032a00841fc4045916624bc3ca889910fa0a9c02288b301fe08b400488991342232c19a892d007700ec5e483f8808b07a41fc403d9166232c115887d0bce158444c89cd1382072c23f8051006a05cc4d7403b8076173a01cc427163500c60188057129900b62e9802c801f1f840078926805b0f240bc80b3097a0a7456a8c130ed219d43c1402b91421b2c452400f801e03aa014c00f007100060008b74804f00040078968804b388c48f4001808a00f440d8001097a2002000c801005a009401580270a2e207c22084f508b6131c1d0802907c21d2c3778001171e1392014c02d0b822732013c03d1036009c01584990eca28040328809000320bc0168001104e00a40128c53099a204c4eb8805055601c2032c02b007a206c01384990eca2804417802d0002209c01480251552203442a84cd10260194151880500e3178c158402d90020004413802d051a097c0388822805b00f440d8817096a113c012802b005a204c03b8823075620bc2eb83e100ea1d0a03bc817007a206c00088270bce01dc4e18808805b00b401e881b102e12d42278001104e0da403888230bce01dc4048147105e20140578765178101de2278025004e025c065870300eb28fc5e04071807a206c40b84b5004a00ac1d5882f0bae0f843a18a3f00ed00f60148025005601c4411880100ea204c01e88050bbe0aac040881709860eac1f0874b0dde0232040c071002d00f603a88010002209c0148025004e27d42f583f1007a20245ab880d016a205c11584c3147501d6000882713f6201426580711046177c4008a1510120a9c5e6870f141a01d440682bb13ee205c03fc4c3012e007a03ac0711046177c40082a7179a1c343a88029004e124a038c0010102209a000c0450002206c2ce80710b822d5c03f40718002206c022859d005200ac03a85510ab6154c415882302c201c42d3863b010e20e4320882e810f1b0435f8cf5062901d630f87870dde01c40438075010e187c03888230f0e1cc43c28749008a022414682bd06110226000881b008a00940158088810f187c03888230f0a1d24000881b008a00940158809010e0b0c044c9f70d1a205c2598b76810f0114404861f00e2208c3bf8a0d0f0e000440d859d100a021c40682b7011227dc0a289b7102d021e02288010e621bbc0148025004e0a7413a81a50466051404840718f0e1cc43778001103601142ce8029004a009c0388809057e201404381a5028a022440682750466024607f8ae510260236158882e81130adc4fb883c810f000440d804510020afc402828d053a1a2c346814b101901c63c387310f0a1e9c0228071102e021c4068309051a0a4456f8804810f0114012802714e62004402809709863472038c7310dde0114000881b005200945ab89f70bda0a34417880506120ac415d8812808b20cc0228071107101fe00c881e8003207c0008833005e20e4022c6cf105d0006000859d0089012600c84cd009101164e680188003)) (q (ReplayFast.packedGroup 6 0x1060218041008a011a02bc041008a12a202aca0d13b21dbc12689b680a71a6c03c4049808a010c020804880a3042c08340478d561abc0fa8049008e268c704404d80a20454026801080a30454017404d8526002a025c399173900ae028804d009610a4015405180a2182c02186aa80a3007c66e402783f6009a006c04902320032026c033005a1834001404b8066183c016400d89d20032024c4e30019011e272800c808b1474006404389f20032020c4610019000600086b2807f00045cc403d8002052201dc001013500e60008c48806f000426240358002228a019c001129900be00088d4805b00044a9402b8002256200dc0011241006600089108023000445e400b8002221a004c0011289000e49d80018056000c62980090001000e00080030013002c008875b0011000e0068019139a13340018440803300ac00d802d001a00640298cd2805b003400c805301822732015c0110012000436588fd002201140004027804e071a011c00f003f00bc006401788b6003200ac0ff11d5003e004895a801b00dc497800d11ea1b6c496400d806e24bc496800f003e145c496800d0c7600dc497802311661ad435e85270376245c0fc82070cb21954494892b0b96005c43e84bf0d0a1e943d587a3141a2a2c1e58015070a14f4357802c802b00dc49783690daa24c400a8303124e315c5ed803c803f008c4598037125e00ac499801f052a00ea00fc01f005624cc496800d006e24bc36a893100660fdc01a800d005624cc00f8037125e24b436a893100660fdc4958429124e05bc01188b3149a232c11589290b9618ec1b480390efe2654506876f0f562ab4226868508de12cc4838a6909fa013201cc60d045600dc49785cb02ee287c382803f0f1a00e401e403f878200dc49787ab0dee1a1422684b3091e12a448b403d8c1a172c4c787930f1a05f45568b1b07161d3c38c806b07b500d66158100806700846fd401f805600a449940178046007a006c92d001a00dc49786cf0d8224ca007c6cf12650036006802b126500361a6834b001a005c34f84290042249c55d80291256245c494892d0c1a18f401984490846003c62c8906806700a44948abb122e10a449380330a122d044834033869606ec2a583770d5d005e00b8930805b1b54498402b805624b200bc0171259008e4968017004500a604289fd04f6195c0064023806e24bc4988403062624ac2148927005224b42ea871518b213b4483802313a20eac3bc898f13ca1eac23d868501163682015c0370d9e24ba014c9310e2a26ec0f987e2804700dc260892e803f22cc01b892f055221f200bc0370daa24ba00ac015005e23d42148930802b240c214895c802703b4014400b8082002c00880090d9611b4009806f1259004e00a801100121b2c2368ce3002e12cc00a800b00262c1400880090d961a7c236803f006e11b400c801f0576272c2e08939060a252c1d58555046e02fc21a8a84803f11b403680ff1272293c4a5812111a5005e34f801100121b2c0098a15003d0056009800b00220024365869f044e00dc05e801e80270104236805b0bce004c00d400b88da002c00b8036802700440588008801711b40098041002a15a400580368027004c00880090d961a7c00fc8bb110a24e401582ff012e130c0a882a70cee114c00f40138022002400a89fb0ee5002e00c89fb00da2854160800b0026028c098853f007a35946bc804a80170c3c631831119fe0fcc5538681001608d402e8ced0105004e1358263002608f200dc5610bce27044e58034802f00642b0806d0066010c6a6805e802b11b402d4013959e011c10940018002005c00d8013079a00440168871115e130c02888b1089e005443880ff06d213e40248023018e1aac568836b01e603e402a87fb001701642b4851f0a46136c005405586c213a428b83fb063a024c45440518022018c00a84f90a3a0d82016c0110cca0142009c001002605c40164013802e004c00b801b01fe0bac1168001127222141518055079a243c03d83ab032e1c84603898f123e01fc2658d3d1141015600880518046005200dc0010022006a00bc0010022005c00dc0550029005e00080110036005a01ac7950bce2734072401b81c6005200bc0ff10ee00dc0b88049004625f406388f7181223c417488ad012e08b40cb80730542224c12889d500fd000600880150022257467c8051002e0004030801b134207b200dc01700320004028801b00e601ba00dc9550022257400d82271839006e00b80190002255415b823700a2244c1f4893d1246356425a80bf104a022c23b8759131e27444a78569009500060088015002e244c44488d700ae229414e806509963564259805107d200d449180b303320254008895d011e24f401f87f300da006c07f8cdb01520da41198b49166a146439780010f4e1c2c03480cc80af015c2f580650966235c028801700222574265893100de01b40bf856901fe1a0403389fb1201019e1198889124602cc6ac891307d20a640938aa30e521cbc28b89d90ece37d45038ad5077e381411e406591ae222400d806700c9015e008801700ad019e16280171306099a032c051127a005c4898a15114a0f1c45f40179112014449e801119ba133442a8c530d1a235c45f828d058a08ac452831f002e248c0598035097a019200bc051002d) (ReplayFast.packedGroup 4 0x1f007200042148017001a01640098003003200440028a4f007e008c009802d000a00d40198bdb0ee21e2401586990062013c4d583e70382001c22780490035001e002803517b61dc40a780f51b5e08a40178021002900160008429001a004c020801b00b200ac001802d000a0024019863d16820062002c013007a001c0088001000a0ae407d8015045a00a400780530082006c02c802b007e00340018019007635c2002c013005e001c02680010052003c0088003008201640158033007e00c400686990036002c059822b003200dc04b844f0ede19e459a80470ec21c940288335003a001412881e1004d001e00380008027007c009402180020cf453b40138042004c00684c1122900860008021002612cc006804300261b3c01240438086012402280570a8a102c0254013800210a402c8013127e255c2ea800d002e23040a986850f4a2834055401381421b3c006894b121e1fac34f80171176016c02a8885007a025c34287a5141a276438e8ab50c2a28a400984ea80b70aa44424055921e22ec4a586990aaa00f434283ab00aa1e9202cc0210001005e021871500010036000850910ae144400b83bb085231640fa8457084600340954001803e0002023c0d30bf1))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2461640 : (runProg 6 (evenMask 217) (s2461640,get4 s2461640 0) p2461640).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H2_R1.H1 := by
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
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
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
  have Z425 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z446 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z453 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z454 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z457 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z466 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z471 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z473 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z532 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z592 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z610 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z613 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z616 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z619 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z622 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z625 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z647 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z650 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z651 := (m.upC 13 0 [9, 5, 45] (by decide))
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
  have Z682 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z691 := (m.upC 14 0 [15, 10, 6] (by decide))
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
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z763 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z768 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z769 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z775 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z781 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z826 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z828 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z832 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z835 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z847 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z849 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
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
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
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
  have Z953 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z954 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z963 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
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
  have Z1065 := (m.upC 21 0 [20, 29, 5] (by decide))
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
  have Z1124 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1127 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1129 := (m.upC 22 0 [18, 6, 54] (by decide))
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
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1191 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1194 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1216 := (m.sepC 24 (by decide))
  have Z1220 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1229 := (m.upC 24 0 [26, 28, 56] (by decide))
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
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1296 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1297 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1301 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1303 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1306 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1330 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1349 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1359 := (m.upC 26 1 [24, 30, 18] (by decide))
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
  have Z1385 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1386 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1387 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1388 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1389 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1391 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1392 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1393 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1394 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1395 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1402 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1403 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1405 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1406 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1408 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1410 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1412 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1414 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1416 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1419 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1422 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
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
  have Z1482 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1485 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1486 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1487 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1488 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1492 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1493 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1494 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1499 := (m.upC 29 0 [25, 21, 61] (by decide))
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
  have Z1535 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1541 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1545 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1546 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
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
  have Z1591 := (m.upC 31 0 [30, 29, 63] (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1603 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1608 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1615 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1619 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1625 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1649 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1655 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1675 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1676 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1681 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1684 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1724 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1725 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1727 := (m.upC 33 1 [32, 41, 49] (by decide))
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
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1879 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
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
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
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
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1976 := (m.upC 38 0 [34, 46, 6] (by decide))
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
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2072 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2078 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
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
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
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
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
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
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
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
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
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
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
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
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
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
  have Z2861 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2867 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2879 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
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
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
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
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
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
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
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
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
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
  have Z3912 := (m.pairC 1 1 28 0 (by decide))
  have Z3914 := (m.pairC 1 1 31 0 (by decide))
  have Z3918 := (m.pairC 1 1 41 0 (by decide))
  have Z3920 := (m.pairC 1 1 42 0 (by decide))
  have Z3921 := (m.pairC 1 0 44 0 (by decide))
  have Z3922 := (m.pairC 1 1 44 0 (by decide))
  have Z3926 := (m.pairC 1 1 49 0 (by decide))
  have Z3928 := (m.pairC 1 1 50 0 (by decide))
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
  have Z3942 := (m.pairC 2 1 7 1 (by decide))
  have Z3943 := (m.pairC 2 0 11 0 (by decide))
  have Z3944 := (m.pairC 2 1 11 0 (by decide))
  have Z3945 := (m.pairC 2 0 19 0 (by decide))
  have Z3946 := (m.pairC 2 1 19 0 (by decide))
  have Z3947 := (m.pairC 2 0 25 0 (by decide))
  have Z3948 := (m.pairC 2 1 25 0 (by decide))
  have Z3949 := (m.pairC 2 0 26 0 (by decide))
  have Z3950 := (m.pairC 2 1 26 0 (by decide))
  have Z3952 := (m.pairC 2 1 28 0 (by decide))
  have Z3953 := (m.pairC 2 0 31 0 (by decide))
  have Z3954 := (m.pairC 2 1 31 0 (by decide))
  have Z3957 := (m.pairC 2 0 41 0 (by decide))
  have Z3958 := (m.pairC 2 1 41 0 (by decide))
  have Z3959 := (m.pairC 2 0 42 0 (by decide))
  have Z3960 := (m.pairC 2 1 42 0 (by decide))
  have Z3961 := (m.pairC 2 0 44 0 (by decide))
  have Z3962 := (m.pairC 2 1 44 0 (by decide))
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
  have Z3976 := (m.pairC 2 1 61 0 (by decide))
  have Z3977 := (m.pairC 2 0 62 0 (by decide))
  have Z3978 := (m.pairC 2 1 62 0 (by decide))
  have Z3980 := (m.pairC 7 1 11 0 (by decide))
  have Z3982 := (m.pairC 7 1 19 0 (by decide))
  have Z3983 := (m.pairC 7 0 25 0 (by decide))
  have Z3984 := (m.pairC 7 1 25 0 (by decide))
  have Z3986 := (m.pairC 7 1 26 0 (by decide))
  have Z3988 := (m.pairC 7 1 28 0 (by decide))
  have Z3989 := (m.pairC 7 0 31 0 (by decide))
  have Z3990 := (m.pairC 7 1 31 0 (by decide))
  have Z3994 := (m.pairC 7 1 41 0 (by decide))
  have Z3995 := (m.pairC 7 0 42 0 (by decide))
  have Z3996 := (m.pairC 7 1 42 0 (by decide))
  have Z3997 := (m.pairC 7 0 44 0 (by decide))
  have Z3998 := (m.pairC 7 1 44 0 (by decide))
  have Z4002 := (m.pairC 7 1 49 0 (by decide))
  have Z4003 := (m.pairC 7 0 50 0 (by decide))
  have Z4004 := (m.pairC 7 1 50 0 (by decide))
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
  have Z4019 := (m.pairC 11 0 31 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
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
  have Z4038 := (m.pairC 19 0 42 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4048 := (m.pairC 25 0 26 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4050 := (m.pairC 25 0 31 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4053 := (m.pairC 25 0 42 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4064 := (m.pairC 26 0 31 0 (by decide))
  have Z4066 := (m.pairC 26 0 41 0 (by decide))
  have Z4067 := (m.pairC 26 0 42 0 (by decide))
  have Z4068 := (m.pairC 26 0 44 0 (by decide))
  have Z4070 := (m.pairC 26 0 49 0 (by decide))
  have Z4071 := (m.pairC 26 0 50 0 (by decide))
  have Z4072 := (m.pairC 26 0 52 0 (by decide))
  have Z4073 := (m.pairC 26 0 55 0 (by decide))
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
  have Z4077 := (m.pairC 28 0 31 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4091 := (m.pairC 31 0 41 0 (by decide))
  have Z4092 := (m.pairC 31 0 42 0 (by decide))
  have Z4093 := (m.pairC 31 0 44 0 (by decide))
  have Z4095 := (m.pairC 31 0 49 0 (by decide))
  have Z4096 := (m.pairC 31 0 50 0 (by decide))
  have Z4097 := (m.pairC 31 0 52 0 (by decide))
  have Z4098 := (m.pairC 31 0 55 0 (by decide))
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4101 := (m.pairC 31 0 62 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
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
  intro h36 h45 h58 h59 h64 h76 h100 h112 h120 h122 h123 h125
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u45 := negOk (f:=f) (i:=45) (fun eq => h45 ((cell (p:=z) (x:=44) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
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
  have u48 := (R u112 Z2435 112)
  have u57 := Z2912
  have u121 := Z2913
  have u128 := (R u64 Z3264 64)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2461640 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R Z3943 u76 76),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u71 Z1139 71),(R Z1902 u69 69),(R Z2747 u125 125)⟩,⟨⟨(R u65 Z408 65),(R Z4026 u76 76),(R u65 Z408 65),(R u65 Z408 65)⟩,Z1365,Z2161,(R (R (R (R u121 Z2945 121) u122 122) u123 123) u125 125)⟩,⟨⟨(R u70 Z679 70),Z4100,(R u70 Z679 70),(R u70 Z679 70)⟩,Z1510,Z2362,Z3412⟩,⟨Z926,(R Z1635 u128 128),(R Z2567 u58 58),Z3787⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),(R Z3962 u45 45),(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,Z1194,Z1958,Z2784⟩,⟨⟨Z457,(R Z4044 u120 120),Z457,Z457⟩,Z1386,Z2201,(R u64 Z3172 64)⟩,⟨⟨Z735,Z4129,Z735,Z735⟩,Z1530,(R u112 Z2411 112),Z3568⟩,⟨Z954,Z1693,(R Z2615 u59 59),Z3841⟩⟩,⟨⟨⟨(R u70 Z274 70),Z3983,(R u70 Z274 70),(R u70 Z274 70)⟩,(R u121 Z1257 121),Z2005,Z2811⟩,⟨⟨(R Z524 u76 76),Z4062,(R Z524 u76 76),(R Z524 u76 76)⟩,Z1414,(R u36 Z2237 36),(R (R (R Z3259 u123 123) u125 125) u128 128)⟩,⟨⟨(R u65 Z835 65),Z4153,(R u65 Z835 65),(R u65 Z835 65)⟩,Z1563,(R u112 Z2472 112),Z3620⟩,⟨Z1004,Z1746,Z2647,Z3883⟩⟩,⟨⟨⟨(R u71 Z313 71),(R Z4008 u120 120),(R u71 Z313 71),(R u71 Z313 71)⟩,Z1307,(R u121 Z2102 121),(R Z2856 u120 120)⟩,⟨⟨(R Z627 u69 69),(R Z4081 u45 45),(R Z627 u69 69),(R Z627 u69 69)⟩,(R Z1477 u125 125),Z2320,Z3319⟩,⟨Z882,Z1583,(R u121 Z2516 121),Z3718⟩,⟨(R u6 Z1065 6),(R u36 Z1823 36),(R u36 Z2664 36),(R Z3921 u45 45)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3947,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u71 Z1148 71),(R u6 Z1923 6),(R Z2752 u125 125)⟩,⟨⟨Z417,(R Z4030 u76 76),Z417,Z417⟩,(R Z1373 u123 123),(R Z2168 u122 122),(R (R (R Z3099 u122 122) u123 123) u128 128)⟩,⟨⟨(R u7 Z704 7),Z4116,(R u7 Z704 7),(R u7 Z704 7)⟩,Z1514,(R u112 Z2367 112),Z3439⟩,⟨Z933,(R Z1639 u128 128),Z2573,Z3801⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3968,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z1216,(R u7 Z1976 7),Z2788⟩,⟨⟨(R Z471 u76 76),Z4048,(R Z471 u76 76),(R Z471 u76 76)⟩,Z1391,(R Z2217 u123 123),Z3204⟩,⟨⟨(R Z763 u48 48),(R Z4134 u45 45),(R Z763 u48 48),(R Z763 u48 48)⟩,Z1534,(R u112 Z2415 112),Z3574⟩,⟨Z977,(R u36 Z1705 36),Z2621,Z3861⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3989,(R u70 Z278 70),(R u70 Z278 70)⟩,Z1263,(R u112 Z2039 112),Z2820⟩,⟨⟨Z550,Z4067,Z550,Z550⟩,Z1428,Z2252,(R u64 Z3265 64)⟩,⟨⟨Z849,Z4157,Z849,Z849⟩,Z1567,(R (R u112 Z2484 112) u128 128),Z3658⟩,⟨Z1031,(R u36 Z1754 36),Z2651,Z3900⟩⟩,⟨⟨⟨(R u7 (R u6 Z317 6) 7),Z4012,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,(R Z1320 u122 122),(R u121 Z2109 121),(R u64 Z2867 64)⟩,⟨⟨(R u6 Z650 6),(R Z4086 u120 120),(R u6 Z650 6),(R u6 Z650 6)⟩,Z1481,(R Z2327 u125 125),Z3333⟩,⟨Z892,Z1587,(R u121 Z2525 121),Z3724⟩,⟨(R u70 Z1093 70),(R (R Z1874 u5 5) u45 45),Z2677,Z3930⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3952,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u71 Z1155 71),(R u70 Z1941 70),Z2758⟩,⟨⟨Z431,Z4034,Z431,Z431⟩,Z1377,Z2179,(R (R Z3104 u122 122) u128 128)⟩,⟨⟨(R u71 Z720 71),Z4120,(R u71 Z720 71),(R u71 Z720 71)⟩,Z1519,Z2372,Z3510⟩,⟨Z942,(R u65 Z1670 65),Z2586,Z3828⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z3972 u120 120),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R u57 Z1226 57),(R u71 Z1993 71),(R Z2801 u120 120)⟩,⟨⟨Z481,Z4053,Z481,Z481⟩,Z1395,(R Z2222 u123 123),(R (R Z3209 u122 122) u125 125)⟩,⟨⟨(R u112 Z781 112),(R Z4138 u45 45),(R u112 Z781 112),(R u112 Z781 112)⟩,Z1545,Z2422,Z3579⟩,⟨Z986,Z1725,Z2627,Z3868⟩⟩,⟨⟨⟨(R u71 Z301 71),Z3996,(R u71 Z301 71),(R u71 Z301 71)⟩,(R Z1292 u58 58),(R u57 Z2072 57),Z2845⟩,⟨⟨Z580,Z4072,Z580,Z580⟩,Z1459,Z2304,(R u64 Z3271 64)⟩,⟨⟨Z860,Z4161,Z860,Z860⟩,Z1572,Z2488,Z3689⟩,⟨Z1037,Z1789,(R u36 Z2655 36),Z3906⟩⟩,⟨⟨⟨(R u71 (R u70 Z343 70) 71),(R Z4016 u76 76),(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,(R Z1344 u59 59),Z2128,(R u57 Z2923 57)⟩,⟨⟨(R u70 Z664 70),Z4091,(R u70 Z664 70),(R u70 Z664 70)⟩,Z1487,Z2348,Z3341⟩,⟨Z897,Z1608,(R u121 Z2532 121),Z3775⟩,⟨(R u70 Z1100 70),Z1884,(R (R Z2696 u100 100) u120 120),Z3934⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3958,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,Z1168,(R u70 Z1949 70),Z2765⟩,⟨⟨Z440,(R Z4039 u45 45),Z440,Z440⟩,Z1381,(R Z2195 u59 59),(R u57 Z3116 57)⟩,⟨⟨(R u71 Z727 71),Z4125,(R u71 Z727 71),(R u71 Z727 71)⟩,Z1525,Z2401,Z3551⟩,⟨Z949,(R u65 Z1679 65),(R Z2592 u122 122),Z3835⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3977,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,(R u121 Z1249 121),(R u71 Z2000 71),(R Z2805 u120 120)⟩,⟨⟨Z516,Z4058,Z516,Z516⟩,Z1406,Z2227,(R u64 Z3221 64)⟩,⟨⟨(R u65 Z826 65),(R Z4149 u120 120),(R u65 Z826 65),(R u65 Z826 65)⟩,Z1550,Z2434,Z3610⟩,⟨Z1000,(R Z1742 u100 100),(R Z2642 u123 123),Z3876⟩⟩,⟨⟨⟨(R u71 Z309 71),Z4003,(R u71 Z309 71),(R u71 Z309 71)⟩,Z1297,(R u121 Z2093 121),Z2850⟩,⟨⟨Z616,Z4076,Z616,Z616⟩,Z1466,Z2311,(R u64 Z3279 64)⟩,⟨⟨Z875,Z4165,Z875,Z875⟩,Z1578,(R u57 Z2497 57),Z3712⟩,⟨Z1045,(R Z1797 u100 100),Z2660,Z3912⟩⟩,⟨⟨⟨(R u65 Z399 65),(R Z4021 u76 76),(R u65 Z399 65),(R u65 Z399 65)⟩,(R Z1348 u59 59),(R Z2142 u58 58),(R (R (R u57 Z2929 57) u58 58) u59 59)⟩,⟨⟨(R u70 Z673 70),Z4096,(R u70 Z673 70),(R u70 Z673 70)⟩,Z1494,(R u112 Z2358 112),Z3382⟩,⟨Z907,Z1618,(R Z2562 u58 58),Z3782⟩,⟨Z1110,Z1892,Z2722,Z3938⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),(R Z3944 u76 76),(R u65 Z21 65),(R u65 Z21 65)⟩,(R u71 Z1142 71),Z1905,(R Z2748 u125 125)⟩,⟨⟨(R u65 Z409 65),(R Z4027 u76 76),(R u65 Z409 65),(R u65 Z409 65)⟩,(R Z1370 u123 123),(R Z2164 u122 122),Z3052⟩,⟨⟨Z682,Z4101,Z682,Z682⟩,Z1511,Z2363,Z3432⟩,⟨Z928,(R Z1636 u128 128),Z2568,Z3789⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3965,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,Z1200,(R u7 Z1965 7),Z2785⟩,⟨⟨Z466,Z4045,Z466,Z466⟩,Z1387,Z2207,(R u64 Z3174 64)⟩,⟨⟨Z739,Z4130,Z739,Z739⟩,Z1531,(R u112 Z2412 112),Z3569⟩,⟨Z963,(R u36 Z1696 36),(R Z2616 u59 59),Z3858⟩⟩,⟨⟨⟨(R u70 Z275 70),Z3984,(R u70 Z275 70),(R u70 Z275 70)⟩,(R u121 Z1258 121),Z2011,Z2812⟩,⟨⟨(R Z525 u76 76),Z4063,(R Z525 u76 76),(R Z525 u76 76)⟩,Z1416,(R u36 Z2238 36),(R (R (R Z3260 u123 123) u125 125) u128 128)⟩,⟨⟨Z840,(R Z4154 u120 120),Z840,Z840⟩,Z1564,(R u112 Z2474 112),Z3652⟩,⟨Z1013,(R u36 Z1748 36),Z2648,Z3896⟩⟩,⟨⟨⟨(R u71 (R Z314 u69 69) 71),Z4009,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,(R Z1317 u122 122),(R u121 Z2104 121),(R Z2857 u120 120)⟩,⟨⟨(R Z628 u69 69),Z4083,(R Z628 u69 69),(R Z628 u69 69)⟩,(R Z1478 u125 125),(R Z2323 u125 125),Z3320⟩,⟨Z884,Z1584,(R u121 Z2519 121),Z3719⟩,⟨(R u70 Z1086 70),(R u36 Z1824 36),(R u36 Z2666 36),(R Z3922 u45 45)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3948,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u71 Z1150 71),(R u70 Z1935 70),Z2753⟩,⟨⟨Z421,(R Z4031 u76 76),Z421,Z421⟩,(R Z1374 u123 123),(R Z2169 u122 122),(R (R (R Z3100 u122 122) u123 123) u128 128)⟩,⟨⟨(R u7 Z706 7),Z4117,(R u7 Z706 7),(R u7 Z706 7)⟩,Z1516,(R u112 Z2368 112),Z3470⟩,⟨Z935,(R u1 Z1647 1),Z2579,Z3803⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3969,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R u57 Z1220 57),(R u7 Z1978 7),Z2796⟩,⟨⟨(R Z473 u76 76),Z4049,(R Z473 u76 76),(R Z473 u76 76)⟩,Z1392,(R Z2219 u123 123),(R (R (R Z3205 u122 122) u125 125) u128 128)⟩,⟨⟨Z768,(R Z4135 u45 45),Z768,Z768⟩,Z1535,(R u112 Z2416 112),Z3575⟩,⟨Z978,(R u36 Z1707 36),Z2623,Z3862⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3990,(R u70 Z279 70),(R u70 Z279 70)⟩,Z1269,(R (R Z2060 u100 100) u120 120),Z2821⟩,⟨⟨Z551,(R Z4068 u45 45),Z551,Z551⟩,Z1451,(R u112 Z2255 112),(R u64 Z3266 64)⟩,⟨⟨Z854,(R Z4158 u120 120),Z854,Z854⟩,Z1569,(R (R u112 Z2485 112) u128 128),Z3660⟩,⟨Z1032,Z1763,Z2652,Z3901⟩⟩,⟨⟨⟨(R u7 (R u6 Z318 6) 7),Z4013,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,(R Z1321 u122 122),Z2112,Z2875⟩,⟨⟨(R u6 Z651 6),Z4087,(R u6 Z651 6),(R u6 Z651 6)⟩,Z1482,(R Z2328 u125 125),Z3335⟩,⟨Z894,(R u64 Z1591 64),(R u121 Z2528 121),Z3746⟩,⟨(R u70 Z1095 70),Z1879,Z2682,(R Z3931 u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3953,(R u65 Z33 65),(R u65 Z33 65)⟩,(R u71 Z1156 71),(R u70 Z1944 70),Z2759⟩,⟨⟨Z433,Z4035,Z433,Z433⟩,Z1378,(R Z2191 u59 59),(R u57 Z3106 57)⟩,⟨⟨(R u71 Z721 71),Z4121,(R u71 Z721 71),(R u71 Z721 71)⟩,Z1520,Z2374,Z3512⟩,⟨Z945,(R u65 Z1673 65),(R Z2588 u122 122),Z3829⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3973,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R u57 Z1229 57),(R u71 Z1994 71),(R Z2802 u120 120)⟩,⟨⟨Z484,(R Z4054 u45 45),Z484,Z484⟩,Z1402,Z2223,(R (R Z3210 u122 122) u128 128)⟩,⟨⟨(R Z786 u76 76),(R Z4139 u45 45),(R Z786 u76 76),(R Z786 u76 76)⟩,Z1546,Z2424,Z3591⟩,⟨Z990,Z1727,Z2630,Z3873⟩⟩,⟨⟨⟨(R u71 Z302 71),(R Z3997 u45 45),(R u71 Z302 71),(R u71 Z302 71)⟩,(R Z1293 u58 58),(R u57 Z2074 57),Z2846⟩,⟨⟨Z592,(R Z4073 u120 120),Z592,Z592⟩,Z1460,Z2306,(R u64 Z3273 64)⟩,⟨⟨Z863,(R Z4162 u120 120),Z863,Z863⟩,Z1573,(R u57 Z2490 57),Z3707⟩,⟨Z1039,(R Z1794 u100 100),(R u36 Z2657 36),Z3907⟩⟩,⟨⟨⟨(R u71 (R u70 Z344 70) 71),(R Z4017 u76 76),(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,(R Z1345 u59 59),(R Z2138 u58 58),(R u57 Z2926 57)⟩,⟨⟨(R u70 Z667 70),Z4092,(R u70 Z667 70),(R u70 Z667 70)⟩,Z1488,(R (R Z2353 u45 45) u48 48),Z3372⟩,⟨Z898,Z1614,Z2537,Z3776⟩,⟨(R u70 Z1102 70),Z1886,(R (R Z2698 u100 100) u120 120),Z3935⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3959,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,Z1181,(R u70 Z1950 70),Z2766⟩,⟨⟨Z446,Z4041,Z446,Z446⟩,Z1382,Z2197,(R u57 Z3118 57)⟩,⟨⟨(R u71 Z729 71),Z4126,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1526,(R (R Z2406 u45 45) u48 48),Z3563⟩,⟨Z950,(R u65 Z1681 65),(R Z2593 u122 122),Z3837⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3978,(R u70 Z271 70),(R u70 Z271 70)⟩,(R u121 Z1251 121),(R u71 Z2002 71),Z2806⟩,⟨⟨Z519,(R Z4059 u120 120),Z519,Z519⟩,Z1408,(R u36 Z2231 36),(R Z3237 u59 59)⟩,⟨⟨(R u65 Z828 65),Z4150,(R u65 Z828 65),(R u65 Z828 65)⟩,Z1558,(R u112 Z2462 112),Z3613⟩,⟨Z1001,(R Z1743 u100 100),(R Z2644 u123 123),Z3880⟩⟩,⟨⟨⟨(R u71 Z310 71),Z4004,(R u71 Z310 71),(R u71 Z310 71)⟩,Z1301,(R u121 Z2096 121),(R Z2853 u120 120)⟩,⟨⟨Z619,Z4077,Z619,Z619⟩,Z1468,Z2313,(R u64 Z3282 64)⟩,⟨⟨Z876,Z4166,Z876,Z876⟩,Z1579,(R u57 Z2499 57),Z3713⟩,⟨Z1048,(R u36 Z1800 36),(R u36 Z2661 36),Z3914⟩⟩,⟨⟨⟨(R u65 Z402 65),(R Z4022 u76 76),(R u65 Z402 65),(R u65 Z402 65)⟩,Z1349,(R Z2143 u58 58),(R u121 Z2942 121)⟩,⟨⟨(R u70 Z674 70),Z4097,(R u70 Z674 70),(R u70 Z674 70)⟩,Z1499,(R u112 Z2359 112),Z3384⟩,⟨Z913,Z1619,(R Z2563 u58 58),Z3783⟩,⟨(R u7 Z1124 7),Z1895,Z2727,Z3940⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),Z3945,(R u65 Z22 65),(R u65 Z22 65)⟩,(R u71 Z1144 71),(R u6 Z1912 6),(R Z2750 u125 125)⟩,⟨⟨(R u65 Z411 65),(R (R Z4028 u76 76) u120 120),(R u65 Z411 65),(R u65 Z411 65)⟩,(R Z1371 u123 123),(R Z2166 u122 122),(R (R Z3076 u58 58) u59 59)⟩,⟨⟨(R u7 Z691 7),Z4113,(R u7 Z691 7),(R u7 Z691 7)⟩,Z1512,Z2365,Z3433⟩,⟨Z929,(R Z1637 u128 128),Z2570,Z3791⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3966,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R Z1212 u120 120),(R u7 Z1967 7),Z2786⟩,⟨⟨(R Z468 u76 76),Z4046,(R Z468 u76 76),(R Z468 u76 76)⟩,Z1388,Z2209,Z3178⟩,⟨⟨Z745,Z4131,Z745,Z745⟩,Z1532,(R u112 Z2413 112),Z3570⟩,⟨Z975,Z1701,(R Z2618 u59 59),Z3859⟩⟩,⟨⟨⟨(R u70 Z276 70),Z3986,(R u70 Z276 70),(R u70 Z276 70)⟩,(R u121 Z1260 121),(R u36 Z2017 36),Z2813⟩,⟨⟨Z526,Z4064,Z526,Z526⟩,Z1419,Z2239,(R (R Z3262 u123 123) u128 128)⟩,⟨⟨Z845,Z4155,Z845,Z845⟩,Z1565,(R (R u112 Z2482 112) u128 128),Z3653⟩,⟨Z1022,(R u36 Z1751 36),Z2649,Z3897⟩⟩,⟨⟨⟨Z315,Z4010,Z315,Z315⟩,(R Z1318 u122 122),(R u121 Z2106 121),(R u64 Z2861 64)⟩,⟨⟨(R u6 Z644 6),Z4084,(R u6 Z644 6),(R u6 Z644 6)⟩,(R Z1479 u125 125),(R Z2325 u125 125),Z3328⟩,⟨Z886,Z1585,(R u121 Z2522 121),Z3721⟩,⟨(R u70 Z1089 70),(R u36 Z1825 36),(R u36 Z2667 36),Z3926⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3949,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u71 Z1152 71),(R u70 Z1938 70),Z2754⟩,⟨⟨Z424,Z4032,Z424,Z424⟩,Z1375,Z2170,(R (R (R Z3101 u122 122) u123 123) u128 128)⟩,⟨⟨(R u71 Z714 71),Z4118,(R u71 Z714 71),(R u71 Z714 71)⟩,Z1517,(R u112 Z2369 112),Z3508⟩,⟨Z937,(R u1 Z1649 1),Z2580,Z3806⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3970,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R u57 Z1223 57),(R u71 Z1988 71),Z2797⟩,⟨⟨Z474,Z4050,Z474,Z474⟩,Z1393,(R Z2220 u123 123),(R (R (R Z3206 u122 122) u125 125) u128 128)⟩,⟨⟨(R u112 Z769 112),(R (R Z4136 u45 45) u120 120),(R u112 Z769 112),(R u112 Z769 112)⟩,Z1538,(R u112 Z2418 112),Z3577⟩,⟨Z979,Z1710,Z2624,Z3863⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3994,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,Z1277,Z2064,Z2843⟩,⟨⟨Z552,Z4070,Z552,Z552⟩,Z1456,(R u112 Z2261 112),(R u64 Z3268 64)⟩,⟨⟨Z856,Z4159,Z856,Z856⟩,Z1570,(R (R u112 Z2486 112) u128 128),Z3663⟩,⟨Z1034,Z1784,(R u36 Z2653 36),Z3902⟩⟩,⟨⟨⟨(R u7 (R u6 Z319 6) 7),Z4014,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,Z1322,Z2117,(R u64 Z2879 64)⟩,⟨⟨(R u6 Z653 6),Z4088,(R u6 Z653 6),(R u6 Z653 6)⟩,Z1485,Z2329,Z3337⟩,⟨Z895,Z1595,(R u121 Z2529 121),Z3757⟩,⟨(R u70 Z1097 70),Z1880,Z2688,(R Z3932 u120 120)⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3954,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z1158,(R u70 Z1946 70),Z2760⟩,⟨⟨Z434,Z4037,Z434,Z434⟩,Z1379,(R Z2193 u59 59),(R u57 Z3110 57)⟩,⟨⟨(R u71 Z723 71),Z4122,(R u71 Z723 71),(R u71 Z723 71)⟩,Z1522,Z2380,Z3515⟩,⟨Z947,(R u65 Z1675 65),(R Z2589 u122 122),Z3830⟩⟩,⟨⟨⟨(R u36 Z161 36),Z3974,(R u36 Z161 36),(R u36 Z161 36)⟩,(R u57 Z1235 57),(R u71 Z1997 71),(R Z2803 u120 120)⟩,⟨⟨Z490,Z4056,Z490,Z490⟩,Z1403,(R u36 Z2225 36),Z3211⟩,⟨⟨(R u65 Z821 65),Z4147,(R u65 Z821 65),(R u65 Z821 65)⟩,Z1547,Z2425,Z3593⟩,⟨Z992,Z1736,Z2639,Z3874⟩⟩,⟨⟨⟨(R u71 Z303 71),(R Z3998 u45 45),(R u71 Z303 71),(R u71 Z303 71)⟩,(R Z1295 u58 58),(R u57 Z2078 57),Z2847⟩,⟨⟨Z610,Z4074,Z610,Z610⟩,Z1462,Z2307,(R u64 Z3275 64)⟩,⟨⟨Z872,(R Z4163 u120 120),Z872,Z872⟩,Z1575,(R u57 Z2493 57),Z3708⟩,⟨Z1041,(R Z1795 u100 100),Z2658,Z3908⟩⟩,⟨⟨⟨(R u71 (R u70 Z345 70) 71),(R Z4018 u76 76),(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,(R Z1346 u59 59),(R Z2140 u58 58),(R u57 Z2927 57)⟩,⟨⟨(R u70 Z668 70),(R Z4093 u45 45),(R u70 Z668 70),(R u70 Z668 70)⟩,Z1492,(R u112 Z2356 112),Z3373⟩,⟨Z900,Z1615,Z2541,Z3778⟩,⟨(R u70 Z1103 70),Z1889,(R (R Z2699 u100 100) u120 120),Z3936⟩⟩⟩,⟨⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3960,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,Z1184,(R u70 Z1951 70),Z2768⟩,⟨⟨Z453,Z4042,Z453,Z453⟩,Z1383,Z2198,(R u57 Z3123 57)⟩,⟨⟨(R u71 Z730 71),Z4127,(R u71 Z730 71),(R u71 Z730 71)⟩,Z1528,(R u112 Z2409 112),Z3564⟩,⟨Z951,(R u65 Z1684 65),Z2594,Z3839⟩⟩,⟨⟨⟨(R u70 Z272 70),(R Z3980 u76 76),(R u70 Z272 70),(R u70 Z272 70)⟩,(R u121 Z1252 121),(R u71 Z2003 71),Z2807⟩,⟨⟨(R Z521 u76 76),Z4060,(R Z521 u76 76),(R Z521 u76 76)⟩,Z1410,(R u36 Z2232 36),Z3257⟩,⟨⟨(R u65 Z830 65),Z4151,(R u65 Z830 65),(R u65 Z830 65)⟩,Z1561,(R u112 Z2465 112),Z3615⟩,⟨Z1002,Z1744,(R Z2645 u123 123),Z3881⟩⟩,⟨⟨⟨(R u71 Z311 71),Z4006,(R u71 Z311 71),(R u71 Z311 71)⟩,Z1303,(R u121 Z2098 121),(R Z2854 u120 120)⟩,⟨⟨Z622,Z4079,Z622,Z622⟩,Z1471,Z2315,Z3317⟩,⟨⟨Z878,Z4167,Z878,Z878⟩,Z1581,(R u57 Z2502 57),Z3715⟩,⟨(R Z1051 u69 69),(R u36 Z1803 36),Z2662,Z3918⟩⟩,⟨⟨⟨(R u65 Z403 65),(R (R Z4023 u45 45) u76 76),(R u65 Z403 65),(R u65 Z403 65)⟩,Z1354,Z2154,(R u121 Z2943 121)⟩,⟨⟨(R u70 Z676 70),(R Z4098 u120 120),(R u70 Z676 70),(R u70 Z676 70)⟩,Z1508,Z2360,Z3386⟩,⟨Z916,Z1625,(R Z2565 u58 58),Z3784⟩,⟨(R u7 Z1127 7),(R Z1900 u69 69),Z2729,Z3941⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z23 65),Z3946,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u71 Z1146 71),(R u6 Z1918 6),(R Z2751 u125 125)⟩,⟨⟨(R u65 Z412 65),(R Z4029 u76 76),(R u65 Z412 65),(R u65 Z412 65)⟩,(R Z1372 u123 123),(R Z2167 u122 122),Z3098⟩,⟨⟨(R u7 Z703 7),(R Z4114 u45 45),(R u7 Z703 7),(R u7 Z703 7)⟩,Z1513,(R u112 Z2366 112),Z3437⟩,⟨Z931,(R Z1638 u128 128),Z2571,Z3792⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3967,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R Z1213 u120 120),(R u7 Z1971 7),Z2787⟩,⟨⟨(R Z469 u76 76),Z4047,(R Z469 u76 76),(R Z469 u76 76)⟩,Z1389,Z2211,(R Z3183 u58 58)⟩,⟨⟨Z751,(R Z4133 u45 45),Z751,Z751⟩,Z1533,(R u112 Z2414 112),Z3572⟩,⟨Z976,(R u36 Z1704 36),(R Z2619 u59 59),Z3860⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3988,(R u70 Z277 70),(R u70 Z277 70)⟩,(R u121 Z1261 121),(R Z2035 u48 48),Z2817⟩,⟨⟨Z532,Z4066,Z532,Z532⟩,(R Z1422 u76 76),(R u112 Z2250 112),(R (R Z3263 u123 123) u125 125)⟩,⟨⟨Z847,Z4156,Z847,Z847⟩,Z1566,(R u112 Z2483 112),Z3656⟩,⟨(R Z1025 u5 5),(R u36 Z1752 36),(R u36 Z2650 36),Z3898⟩⟩,⟨⟨⟨(R u7 (R u6 Z316 6) 7),Z4011,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,(R Z1319 u122 122),(R u121 Z2107 121),Z2862⟩,⟨⟨(R u6 Z647 6),Z4085,(R u6 Z647 6),(R u6 Z647 6)⟩,(R Z1480 u125 125),(R Z2326 u125 125),Z3331⟩,⟨Z889,Z1586,(R u121 Z2523 121),Z3722⟩,⟨(R u70 Z1091 70),Z1852,Z2675,Z3928⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3950,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u71 Z1153 71),(R u70 Z1940 70),Z2755⟩,⟨⟨Z425,Z4033,Z425,Z425⟩,Z1376,Z2172,(R (R Z3102 u122 122) u123 123)⟩,⟨⟨(R u71 Z717 71),(R Z4119 u120 120),(R u71 Z717 71),(R u71 Z717 71)⟩,Z1518,(R u112 Z2371 112),Z3509⟩,⟨Z939,(R u1 Z1655 1),Z2583,Z3823⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z3971 u120 120),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R u57 Z1225 57),(R u71 Z1991 71),(R Z2800 u120 120)⟩,⟨⟨Z478,Z4052,Z478,Z478⟩,Z1394,(R Z2221 u123 123),(R (R (R Z3207 u122 122) u125 125) u128 128)⟩,⟨⟨(R u112 Z775 112),(R Z4137 u45 45),(R u112 Z775 112),(R u112 Z775 112)⟩,Z1541,Z2420,Z3578⟩,⟨Z981,Z1724,Z2626,Z3866⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z3995,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,(R Z1291 u58 58),(R u57 Z2067 57),Z2844⟩,⟨⟨Z553,Z4071,Z553,Z553⟩,Z1457,(R (R Z2273 u76 76) u100 100),(R u64 Z3269 64)⟩,⟨⟨Z858,Z4160,Z858,Z858⟩,Z1571,(R (R u112 Z2487 112) u128 128),Z3670⟩,⟨Z1035,Z1786,Z2654,(R Z3904 u76 76)⟩⟩,⟨⟨⟨(R u71 (R u70 Z342 70) 71),(R Z4015 u76 76),(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,Z1330,Z2119,Z2882⟩,⟨⟨(R u70 Z661 70),Z4089,(R u70 Z661 70),(R u70 Z661 70)⟩,Z1486,Z2346,Z3339⟩,⟨Z896,(R u64 Z1603 64),(R u121 Z2531 121),Z3763⟩,⟨(R u70 Z1099 70),Z1883,(R (R Z2694 u100 100) u120 120),Z3933⟩⟩⟩,⟨⟨⟨⟨Z35,Z3957,Z35,Z35⟩,Z1163,(R u70 Z1947 70),Z2764⟩,⟨⟨Z437,Z4038,Z437,Z437⟩,Z1380,(R Z2194 u59 59),(R u57 Z3112 57)⟩,⟨⟨(R u71 Z726 71),(R Z4123 u45 45),(R u71 Z726 71),(R u71 Z726 71)⟩,Z1523,Z2382,Z3519⟩,⟨Z948,(R u65 Z1676 65),(R Z2591 u122 122),Z3833⟩⟩,⟨⟨⟨(R (R Z189 u76 76) u100 100),Z3976,(R (R Z189 u76 76) u100 100),(R (R Z189 u76 76) u100 100)⟩,(R u121 Z1246 121),(R u71 Z1999 71),Z2804⟩,⟨⟨Z493,Z4057,Z493,Z493⟩,Z1405,Z2226,(R u64 Z3219 64)⟩,⟨⟨(R u65 Z824 65),Z4148,(R u65 Z824 65),(R u65 Z824 65)⟩,Z1549,Z2427,Z3596⟩,⟨Z998,(R Z1741 u100 100),(R Z2641 u123 123),Z3875⟩⟩,⟨⟨⟨(R u71 Z308 71),Z4002,(R u71 Z308 71),(R u71 Z308 71)⟩,Z1296,(R u57 Z2080 57),Z2849⟩,⟨⟨Z613,Z4075,Z613,Z613⟩,Z1465,Z2309,(R u64 Z3277 64)⟩,⟨⟨Z873,(R Z4164 u120 120),Z873,Z873⟩,Z1576,(R u57 Z2496 57),Z3710⟩,⟨Z1043,(R Z1796 u100 100),(R u36 Z2659 36),Z3910⟩⟩,⟨⟨⟨(R u65 Z396 65),(R Z4019 u76 76),(R u65 Z396 65),(R u65 Z396 65)⟩,(R Z1347 u59 59),(R Z2141 u58 58),(R u57 Z2928 57)⟩,⟨⟨(R u70 Z670 70),Z4095,(R u70 Z670 70),(R u70 Z670 70)⟩,Z1493,(R u112 Z2357 112),Z3376⟩,⟨Z903,Z1616,Z2551,Z3780⟩,⟨Z1105,Z1890,Z2721,Z3937⟩⟩⟩,⟨⟨⟨⟨(R u70 (R u65 Z66 65) 70),(R Z3961 u45 45),(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,Z1191,Z1952,Z2770⟩,⟨⟨Z454,Z4043,Z454,Z454⟩,Z1385,Z2200,Z3158⟩,⟨⟨(R u71 Z732 71),(R Z4128 u120 120),(R u71 Z732 71),(R u71 Z732 71)⟩,Z1529,(R u112 Z2410 112),Z3566⟩,⟨Z953,Z1687,Z2610,Z3840⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3982,(R u70 Z273 70),(R u70 Z273 70)⟩,(R u121 Z1255 121),(R u71 Z2004 71),Z2808⟩,⟨⟨(R Z522 u76 76),Z4061,(R Z522 u76 76),(R Z522 u76 76)⟩,Z1412,Z2233,(R (R (R Z3258 u123 123) u125 125) u128 128)⟩,⟨⟨(R u65 Z832 65),Z4152,(R u65 Z832 65),(R u65 Z832 65)⟩,Z1562,(R u112 Z2468 112),Z3616⟩,⟨Z1003,(R Z1745 u100 100),(R Z2646 u123 123),Z3882⟩⟩,⟨⟨⟨(R u71 Z312 71),(R Z4007 u120 120),(R u71 Z312 71),(R u71 Z312 71)⟩,Z1306,(R u121 Z2100 121),(R Z2855 u120 120)⟩,⟨⟨Z625,Z4080,Z625,Z625⟩,(R Z1476 u125 125),Z2317,Z3318⟩,⟨Z880,Z1582,(R u57 Z2503 57),Z3716⟩,⟨(R Z1053 u69 69),(R u36 Z1820 36),(R u36 Z2663 36),Z3920⟩⟩,⟨⟨⟨(R u65 Z405 65),(R Z4025 u76 76),(R u65 Z405 65),(R u65 Z405 65)⟩,Z1359,Z2158,(R u121 Z2944 121)⟩,⟨⟨(R u70 Z677 70),Z4099,(R u70 Z677 70),(R u70 Z677 70)⟩,Z1509,Z2361,Z3390⟩,⟨Z925,Z1634,(R Z2566 u58 58),Z3786⟩,⟨(R u7 Z1129 7),(R Z1901 u69 69),Z2730,Z3942⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2461640 ok2461640)
