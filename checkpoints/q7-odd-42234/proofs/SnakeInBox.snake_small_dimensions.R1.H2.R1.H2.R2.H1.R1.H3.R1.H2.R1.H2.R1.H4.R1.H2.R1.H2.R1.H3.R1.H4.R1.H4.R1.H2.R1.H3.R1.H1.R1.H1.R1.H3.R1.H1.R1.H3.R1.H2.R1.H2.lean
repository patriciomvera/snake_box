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
private def s2458773 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 1007699) (lf 155653) (lf 155653)) (node (lf 127005338443943) (lf 15301910628) (lf 127005338443943) (lf 127005338443943)) (lf 139100906021021) (lf 5973385241)) (node (node (lf 1433759) (lf 3449251) (lf 1433759) (lf 1433759)) (node (lf 11611234469) (lf 15435874321) (lf 11611234469) (lf 11611234469)) (lf 869299194305118384) (lf 140202699612319)) (node (node (lf 31338296188951) (lf 3359031) (lf 31338296188951) (lf 31338296188951)) (node (lf 1482805) (lf 125356808634426) (lf 1482805) (lf 1482805)) (lf 12101460473105837752328) (lf 57731273252903)) (node (node (lf 35736342732825) (lf 3539303) (lf 35736342732825) (lf 35736342732825)) (lf 66524279119913) (lf 5704933443) (lf 68726792429645))) (node (node (node (lf 172037) (lf 16711876792) (lf 172037) (lf 172037)) (node (lf 89464347790445215167578120) (lf 11274616839) (lf 89464347790445215167578120) (lf 89464347790445215167578120)) (lf 34638576148527) (lf 122610245001371)) (node (node (lf 1812127763) (lf 3260687) (lf 1812127763) (lf 1812127763)) (node (lf 7449468971) (lf 14362001432) (lf 7449468971) (lf 7449468971)) (lf 13624729795) (lf 122060556337312)) (node (node (lf 102815008776339) (lf 3547567) (lf 102815008776339) (lf 102815008776339)) (node (lf 103916265447589) (lf 14631469140) (lf 103916265447589) (lf 103916265447589)) (lf 5436448843) (lf 1071984270166769830)) (node (node (lf 15235063971) (lf 3506547) (lf 15235063971) (lf 15235063971)) (lf 864792845495992488) (lf 48933972369429) (lf 16980484301))) (node (node (node (lf 79790579942186610048679940) (lf 16980476092) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 8560118009301034123400) (lf 15301640199) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 105015911309487) (lf 14832853149)) (node (node (lf 46731190542357) (lf 3277083) (lf 46731190542357) (lf 46731190542357)) (node (lf 35737416622121) (lf 126455112319016) (lf 35737416622121) (lf 35737416622121)) (lf 125907840311491) (lf 15369789603)) (node (node (lf 10537361557) (lf 3178833) (lf 10537361557) (lf 10537361557)) (node (lf 11437260579666835947542) (lf 15705260138) (lf 11437260579666835947542) (lf 11437260579666835947542)) (lf 14832738501) (lf 16712016103)) (node (node (lf 88255274378863047984037892) (lf 3473789) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 103916399648939) (lf 972894631594852500) (lf 16040943823))) (node (node (node (lf 1417373) (lf 140203706269886) (lf 1417373) (lf 1417373)) (node (lf 129205167055019) (lf 12080021521) (lf 129205167055019) (lf 129205167055019)) (lf 4362592289) (lf 69825364418591)) (node (node (lf 30238650343447) (lf 3522857) (lf 30238650343447) (lf 30238650343447)) (node (lf 3557187603) (lf 139650057355316) (lf 3557187603) (lf 3557187603)) (lf 98531217821735768159698950) (lf 128108474425541)) (node (node (lf 6375596059) (lf 3277149) (lf 6375596059) (lf 6375596059)) (node (lf 855784546461073558) (lf 138555109113976) (lf 855784546461073558) (lf 855784546461073558)) (lf 14966989007) (lf 131407546245291)) (node (node (lf 1368103) (lf 11275378728) (lf 1368103) (lf 1368103)) (lf 33539064504349) (lf 119311441649815) (lf 16040960209)))) (node (node (node (node (lf 1204357) (lf 679987) (lf 1204357) (lf 1204357)) (node (lf 127005875298467) (lf 15704563818) (lf 127005875298467) (lf 127005875298467)) (lf 139101174472877) (lf 136903762043093)) (node (node (lf 1187857) (lf 3383707) (lf 1187857) (lf 1187857)) (node (lf 12685025453) (lf 16643981329) (lf 12685025453) (lf 12685025453)) (lf 869298094524989600) (lf 14967087321)) (node (node (lf 84628054252196339615170568) (lf 3506487) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 31339638464533) (lf 138550948364346) (lf 31339638464533) (lf 31339638464533)) (lf 1663051) (lf 108202919607636519910162470)) (node (node (lf 864779649745649808) (lf 3457387) (lf 864779649745649808) (lf 864779649745649808)) (lf 66524816023577) (lf 14430150867) (lf 15906726117))) (node (node (node (lf 1220741) (lf 8389615723) (lf 1220741) (lf 1220741)) (node (lf 97318121824421) (lf 12214255623) (lf 97318121824421) (lf 97318121824421)) (lf 69823216705567) (lf 999920078253867162)) (node (node (lf 12013707411) (lf 3227925) (lf 12013707411) (lf 12013707411)) (node (lf 11879702699) (lf 15704342552) (lf 11879702699) (lf 11879702699)) (lf 15235375299) (lf 6913040483)) (node (node (lf 837756402579759250) (lf 3227975) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 846777897163571364) (lf 136353669906516) (lf 846777897163571364) (lf 846777897163571364)) (lf 5436448837) (lf 7047274597)) (node (node (lf 12013887651) (lf 3408249) (lf 12013887651) (lf 12013887651)) (lf 1531963) (lf 12544200349672429731860) (lf 9298226494919463764140))) (node (node (node (lf 630801) (lf 139104060407996) (lf 630801) (lf 630801)) (node (lf 58827831894059) (lf 15704342535) (lf 58827831894059) (lf 58827831894059)) (lf 140200551866527) (lf 139103053766861)) (node (node (lf 83418980840616371454885892) (lf 3391779) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 106114751783081) (lf 139649252048936) (lf 106114751783081) (lf 106114751783081)) (lf 1026932878448541828) (lf 15772442819)) (node (node (lf 12684894365) (lf 3391829) (lf 12684894365) (lf 12684894365)) (node (lf 105015777091763) (lf 126459138850916) (lf 105015777091763) (lf 105015777091763)) (lf 1695823) (lf 15638241449)) (node (node (lf 99517413499043) (lf 3441023) (lf 99517413499043) (lf 99517413499043)) (lf 105015911276699) (lf 52232641470487) (lf 16040911023))) (node (node (node (lf 253969) (lf 8389599297) (lf 253969) (lf 253969)) (node (lf 1053944579064430763) (lf 12482723857) (lf 1053944579064430763) (lf 1053944579064430763)) (lf 4362477601) (lf 14967070927)) (node (node (lf 47832447049751) (lf 3309867) (lf 47832447049751) (lf 47832447049751)) (node (lf 3959840803) (lf 117659958689846) (lf 3959840803) (lf 3959840803)) (lf 127008023109831) (lf 130307766132933)) (node (node (lf 10805829787) (lf 3514795) (lf 10805829787) (lf 10805829787)) (lf 31339772813337) (lf 16040714443) (lf 129207851638955)) (node (node (lf 56628003282983) (lf 12214902838) (lf 56628003282983) (lf 56628003282983)) (lf 68723839311925) (lf 999917878962176150) (lf 16040730801)))) (node (node (node (node (lf 1335431) (lf 1728691) (lf 1335431) (lf 1335431)) (node (lf 8486322021408760414342) (lf 16912523388) (lf 8486322021408760414342) (lf 8486322021408760414342)) (lf 7084401006900703232156) (lf 122610379350227)) (node (node (lf 663569) (lf 3195149) (lf 663569) (lf 663569)) (node (lf 15906349229) (lf 17046683665) (lf 15906349229) (lf 15906349229)) (lf 5570601027) (lf 14967054497)) (node (node (lf 32437673631771) (lf 3440955) (lf 32437673631771) (lf 32437673631771)) (node (lf 11363446580124630417428) (lf 14631305280) (lf 11363446580124630417428) (lf 11363446580124630417428)) (lf 120410282221763) (lf 128108608643239)) (node (node (lf 6644080675) (lf 3285391) (lf 6644080675) (lf 6644080675)) (lf 136901614297269) (lf 14698602707) (lf 139104127639781))) (node (node (node (lf 188423) (lf 8255266875) (lf 188423) (lf 188423)) (node (lf 128104984289447) (lf 12885426183) (lf 128104984289447) (lf 128104984289447)) (lf 106115691405487) (lf 1810525)) (node (node (lf 14161207443) (lf 3375385) (lf 14161207443) (lf 14161207443)) (node (lf 11745452199) (lf 98967321215016) (lf 11745452199) (lf 11745452199)) (lf 6778560579) (lf 7181492323)) (node (node (lf 1946378261) (lf 3457353) (lf 1946378261) (lf 1946378261)) (node (lf 846777897163456660) (lf 125358687682646) (lf 846777897163456660) (lf 846777897163456660)) (lf 7315628109) (lf 7047274537)) (node (node (lf 55528088969251) (lf 3506553) (lf 55528088969251) (lf 55528088969251)) (lf 32439015923739) (lf 121510599237843) (lf 61030076833839))) (node (node (node (lf 630829) (lf 8523604031) (lf 630829) (lf 630829)) (node (lf 96218878664867) (lf 16912449543) (lf 96218878664867) (lf 96218878664867)) (lf 9371810785588751548590) (lf 14832803997)) (node (node (lf 117110136348821) (lf 3260709) (lf 117110136348821) (lf 117110136348821)) (node (lf 11879686313) (lf 116560312827956) (lf 11879686313) (lf 11879686313)) (lf 1630279) (lf 57731139018789)) (node (node (lf 14832607389) (lf 3539285) (lf 14832607389) (lf 14832607389)) (node (lf 105015777091735) (lf 139653278580836) (lf 105015777091735) (lf 105015777091735)) (lf 7449747535) (lf 1925227)) (node (node (lf 125905692598437) (lf 1089543) (lf 125905692598437) (lf 125905692598437)) (lf 855787295844221082) (lf 12617996333166656897046) (lf 131407411994831))) (node (node (node (lf 647215) (lf 3219847) (lf 647215) (lf 647215)) (node (lf 3020251173) (lf 14227767313) (lf 3020251173) (lf 3020251173)) (lf 106115691421857) (lf 17114587351)) (node (node (lf 118209782145171) (lf 3260721) (lf 118209782145171) (lf 118209782145171)) (node (lf 12148170915) (lf 128655075131446) (lf 12148170915) (lf 12148170915)) (lf 1035945575865442438) (lf 1062977070778040516)) (node (node (lf 10671579287) (lf 3457381) (lf 10671579287) (lf 10671579287)) (lf 66524816023607) (lf 8781650092566125297862) (lf 1062978719843958954)) (node (node (lf 88858040197222780681601030) (lf 12885991488) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 106115557187765) (lf 1777753) (lf 15638077617)))) (node (node (node (node (lf 1597603) (lf 1693419987324829752) (lf 1597603) (lf 1597603)) (node (lf 22542605918217) (lf 1105937) (lf 22542605918217) (lf 22542605918217)) (lf 1564735) (lf 121510733439131)) (node (node (lf 1712273) (lf 3326221) (lf 1712273) (lf 1712273)) (node (lf 3288719399) (lf 12214255640) (lf 3288719399) (lf 3288719399)) (lf 13356277955) (lf 14832771233)) (node (node (lf 120407194837147) (lf 3277117) (lf 120407194837147) (lf 120407194837147)) (node (lf 101716973740197) (lf 136352327729216) (lf 101716973740197) (lf 101716973740197)) (lf 129207314768067) (lf 131407143297191)) (node (node (lf 87650737709102135901454371) (lf 3359091) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (lf 106115288703145) (lf 14698569875) (lf 139104127639725))) (node (node (node (lf 1237127) (lf 8389369917) (lf 1237127) (lf 1237127)) (node (lf 6789194545579406164104) (lf 14362001415) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 106115691372703) (lf 1567320846287601692)) (node (node (lf 29138736029715) (lf 3522841) (lf 29138736029715) (lf 29138736029715)) (node (lf 16040452263) (lf 116559507521576) (lf 16040452263) (lf 16040452263)) (lf 6778691653) (lf 7181459491)) (node (node (lf 4093878293) (lf 3195211) (lf 4093878293) (lf 4093878293)) (node (lf 34638307680279) (lf 138552827412566) (lf 34638307680279) (lf 34638307680279)) (lf 15906480331) (lf 8121032745)) (node (node (lf 55528357437477) (lf 3375485) (lf 55528357437477) (lf 55528357437477)) (lf 94905178124557991190806554) (lf 121510330671253) (lf 69826438291503))) (node (node (node (lf 1679505) (lf 17114710238) (lf 1679505) (lf 1679505)) (node (lf 129204227498147) (lf 196625) (lf 129204227498147) (lf 129204227498147)) (lf 9371806279240076607646) (lf 139103053717661)) (node (node (lf 954862087519248516) (lf 3375401) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 1466419) (lf 126455917625396) (lf 1466419) (lf 1466419)) (lf 6912860231) (lf 13134550210374361710628)) (node (node (lf 2214846487) (lf 3473751) (lf 2214846487) (lf 2214846487)) (node (lf 855785096552530086) (lf 139653412798566) (lf 855785096552530086) (lf 855785096552530086)) (lf 7449731143) (lf 109412288176133265261609002)) (node (node (lf 8412490009117514285188) (lf 1089553) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 1548349) (lf 119311441748167) (lf 140203773452495))) (node (node (node (lf 1695889) (lf 3293443) (lf 1695889) (lf 1695889)) (node (lf 7315267629) (lf 1785873) (lf 7315267629) (lf 7315267629)) (lf 106115557171377) (lf 122610245099727)) (node (node (lf 963870385950048390) (lf 3424565) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 12282388627) (lf 105565599039546) (lf 12282388627) (lf 12282388627)) (lf 5436399625) (lf 1062977070777794724)) (node (node (lf 14966579351) (lf 3408231) (lf 14966579351) (lf 14966579351)) (lf 35737953542185) (lf 1712335) (lf 59930565189709)) (node (node (lf 96218610196643) (lf 14362386518) (lf 96218610196643) (lf 96218610196643)) (lf 103916399665325) (lf 8120901719) (lf 130857723101360))))) (node (node (node (node (node (lf 286725) (lf 1007667) (lf 286725) (lf 286725)) (node (lf 127005875314855) (lf 15435874309) (lf 127005875314855) (lf 127005875314855)) (lf 106115557138605) (lf 66526426865689)) (node (node (lf 1695903) (lf 3482023) (lf 1695903) (lf 1695903)) (node (lf 12684992683) (lf 15436226662) (lf 12684992683) (lf 12684992683)) (lf 869299194305118368) (lf 140202699579599)) (node (node (lf 48930482233367) (lf 3408183) (lf 48930482233367) (lf 48930482233367)) (node (lf 31339638579237) (lf 126456320278586) (lf 31339638579237) (lf 31339638579237)) (lf 12101532535097922191368) (lf 61029808365607)) (node (node (lf 10625612834976808796176) (lf 3359083) (lf 10625612834976808796176) (lf 10625612834976808796176)) (lf 66524279119897) (lf 5704933395) (lf 68726792429613))) (node (node (node (lf 303109) (lf 136904768684216) (lf 303109) (lf 303109)) (node (lf 89464347826474012186542088) (lf 11275395112) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (lf 34638576148511) (lf 120410684874907)) (node (node (lf 5570224147) (lf 3293455) (lf 5570224147) (lf 5570224147)) (node (lf 4228243495) (lf 1785880) (lf 4228243495) (lf 4228243495)) (lf 14161600707) (lf 122060287901856)) (node (node (lf 120407194820755) (lf 3457347) (lf 120407194820755) (lf 120407194820755)) (node (lf 103916265447573) (lf 125358553464916) (lf 103916265447573) (lf 103916265447573)) (lf 5167996997) (lf 1071983720075411622)) (node (node (lf 11476983971) (lf 3539315) (lf 11476983971) (lf 11476983971)) (lf 1116998273120780468) (lf 51132995624981) (lf 16980484269))) (node (node (node (lf 79174032212100) (lf 16980345020) (lf 79174032212100) (lf 79174032212100)) (node (lf 8560118009301034107016) (lf 15301927012) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 105015911309471) (lf 121510733455565)) (node (node (lf 46732801155093) (lf 3178785) (lf 46732801155093) (lf 46732801155093)) (node (lf 11215908654132681342992) (lf 128654135607336) (lf 11215908654132681342992) (lf 11215908654132681342992)) (lf 125908377182403) (lf 15772475619)) (node (node (lf 12684861595) (lf 3244369) (lf 12684861595) (lf 12684861595)) (node (lf 11437233557518980268054) (lf 16644784248) (lf 11437233557518980268054) (lf 11437233557518980268054)) (lf 15906480325) (lf 15638257833)) (node (node (lf 95119098552483) (lf 3359103) (lf 95119098552483) (lf 95119098552483)) (lf 103916399648923) (lf 990909030104334484) (lf 16040943791))) (node (node (node (lf 1679517) (lf 8523849849) (lf 1679517) (lf 1679517)) (node (lf 129205167022243) (lf 12080783412) (lf 129205167022243) (lf 129205167022243)) (lf 35738221944865) (lf 1576312102153994270)) (node (node (lf 47830836387863) (lf 3195179) (lf 47830836387863) (lf 47830836387863)) (node (lf 3959873587) (lf 102266795671606) (lf 3959873587) (lf 3959873587)) (lf 118211393151171) (lf 128108474425509)) (node (node (lf 4228112407) (lf 3277151) (lf 4228112407) (lf 4228112407)) (node (lf 1515577) (lf 139654620758136) (lf 1515577) (lf 1515577)) (lf 16040730831) (lf 130307900137643)) (node (node (lf 30239321546787) (lf 12080021509) (lf 30239321546787) (lf 30239321546787)) (lf 68723570860085) (lf 122609976631447) (lf 16040960177)))) (node (node (node (node (lf 1335429) (lf 1666398938913718322) (lf 1335429) (lf 1335429)) (node (lf 127005875364007) (lf 16643981317) (lf 127005875364007) (lf 127005875364007)) (lf 139101174472861) (lf 16711885015)) (node (node (lf 139273) (lf 3178761) (lf 139273) (lf 139273)) (node (lf 15906250925) (lf 16644186232) (lf 15906250925) (lf 15906250925)) (lf 1597507) (lf 14967087313)) (node (node (lf 84628054252200188107210760) (lf 3522871) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 93089501971846011145191444) (lf 139650460008506) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (lf 58829174317131) (lf 13208337187768711561254)) (node (node (lf 1335331) (lf 3178861) (lf 1335331) (lf 1335331)) (lf 66524279021593) (lf 14698586323) (lf 16980484331))) (node (node (node (lf 1351813) (lf 8389615675) (lf 1351813) (lf 1351813)) (node (lf 101716168335525) (lf 12214919222) (lf 101716168335525) (lf 101716168335525)) (lf 69823216672815) (lf 999920078253801626)) (node (node (lf 14161191059) (lf 3277077) (lf 14161191059) (lf 14161191059)) (node (lf 11879702695) (lf 16643981336) (lf 11879702695) (lf 11879702695)) (lf 8338874188302428700867) (lf 7181475939)) (node (node (lf 981871590655615122) (lf 3375433) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 846777897163571348) (lf 138552693194836) (lf 846777897163571348) (lf 846777897163571348)) (lf 6241787981) (lf 57731273498665)) (node (node (lf 8338730055520019054755) (lf 3424633) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 33539064487963) (lf 12544182333624451366932) (lf 1957999))) (node (node (node (lf 237573) (lf 2089087) (lf 237573) (lf 237573)) (node (lf 58827831861283) (lf 15704580202) (lf 58827831861283) (lf 58827831861283)) (lf 140200551833775) (lf 139103053766813)) (node (node (lf 99516339626131) (lf 3178789) (lf 99516339626131) (lf 99516339626131)) (node (lf 11879702697) (lf 100067638165556) (lf 11879702697) (lf 11879702697)) (lf 1026937276495052932) (lf 15772442787)) (node (node (lf 14832378013) (lf 3424597) (lf 14832378013) (lf 14832378013)) (node (lf 101717107957927) (lf 128658162139236) (lf 101717107957927) (lf 101717107957927)) (lf 5436465227) (lf 136904835899561)) (node (node (lf 125905692565667) (lf 3473791) (lf 125905692565667) (lf 125905692565667)) (lf 105015911211163) (lf 47834326425623) (lf 17114718415))) (node (node (node (lf 385041) (lf 3162371) (lf 385041) (lf 385041)) (node (lf 1053944579064422562) (lf 12483436602) (lf 1053944579064422562) (lf 1053944579064422562)) (lf 96716463925156082222497824) (lf 17114587355)) (node (node (lf 84023517546408279781031942) (lf 3178801) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 3959840787) (lf 14631223350) (lf 3959840787) (lf 3959840787)) (lf 963883583311200390) (lf 130307766132901)) (node (node (lf 10805829783) (lf 3375461) (lf 10805829783) (lf 10805829783)) (lf 66524279136309) (lf 14966972615) (lf 1071986469458690250)) (node (node (lf 56628540153895) (lf 12482723845) (lf 56628540153895) (lf 56628540153895)) (lf 68723570810925) (lf 972895731106496662) (lf 15906709713)))) (node (node (node (node (lf 1597575) (lf 15168323762) (lf 1597575) (lf 1597575)) (node (lf 8486322024707362447494) (lf 17046683653) (lf 8486322024707362447494) (lf 8486322024707362447494)) (lf 9298023808194401632412) (lf 122610379350219)) (node (node (lf 1187977) (lf 3244301) (lf 1187977) (lf 1187977)) (node (lf 8707709976289488486564) (lf 17046839422) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 6644342851) (lf 14966988961)) (node (node (lf 10404224882845128286226) (lf 3522875) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 11363464594523139899412) (lf 125357211287616) (lf 11363464594523139899412) (lf 11363464594523139899412)) (lf 129207314784459) (lf 131407277777063)) (node (node (lf 2886000675) (lf 3309935) (lf 2886000675) (lf 2886000675)) (lf 106115288719529) (lf 14430134467) (lf 130307900350669))) (node (node (node (lf 319495) (lf 2072701) (lf 319495) (lf 319495)) (node (lf 128105521160359) (lf 12886007872) (lf 128105521160359) (lf 128105521160359)) (lf 106115691405471) (lf 68725718556749)) (node (node (lf 12013756563) (lf 3408153) (lf 12013756563) (lf 12013756563)) (node (lf 12819226795) (lf 100066832859176) (lf 12819226795) (lf 12819226795)) (lf 55531042021443) (lf 6913024067)) (node (node (lf 2214830101) (lf 3490121) (lf 2214830101) (lf 2214830101)) (node (lf 1499191) (lf 126458199326806) (lf 1499191) (lf 1499191)) (lf 14027432139) (lf 8121032805)) (node (node (lf 29140078338083) (lf 3539321) (lf 29140078338083) (lf 29140078338083)) (lf 94905178124558541550665770) (lf 121510599237829) (lf 69826438324303))) (node (node (node (lf 9887797121271134814212) (lf 69826438225983) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 102816082665643) (lf 16912539772) (lf 102816082665643) (lf 102816082665643)) (lf 9371810785588751548574) (lf 16980353229)) (node (node (lf 810733704834072708) (lf 3211559) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 12953460909) (lf 117659824472116) (lf 12953460909) (lf 12953460909)) (lf 5839052867) (lf 59930162274341)) (node (node (lf 8117414157133615939732) (lf 3359063) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 101717107859607) (lf 128658296356966) (lf 101717107859607) (lf 101717107859607)) (lf 5302214727) (lf 59930565173291)) (node (node (lf 125906229469349) (lf 1106053) (lf 125906229469349) (lf 125906229469349)) (lf 855787295844155546) (lf 12617969311018801217558) (lf 131407411994799))) (node (node (node (lf 9961593105864873607174) (lf 3227907) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 4094009387) (lf 14228267092) (lf 4094009387) (lf 4094009387)) (lf 106115691389105) (lf 14967038111)) (node (node (lf 118209782210711) (lf 3309873) (lf 118209782210711) (lf 118209782210711)) (node (lf 12148170899) (lf 136351656640566) (lf 12148170899) (lf 12148170899)) (lf 5973270597) (lf 1062977070778040484)) (node (node (lf 12819095707) (lf 3506533) (lf 12819095707) (lf 12819095707)) (lf 31339772715033) (lf 1712209) (lf 1071985919098699946)) (node (node (lf 88859811084653856798556166) (lf 14227767301) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 106115557187757) (lf 5973401685) (lf 130857723298000)))) (node (node (node (node (lf 873787397950718084) (lf 136904835801273) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 31338833174537) (lf 1187975) (lf 31338833174537) (lf 31338833174537)) (lf 35738356244535) (lf 121510733373595)) (node (node (lf 1204243) (lf 3162383) (lf 1204243) (lf 1204243)) (node (lf 7449485359) (lf 12482723864) (lf 7449485359) (lf 7449485359)) (lf 13624713411) (lf 14564335777)) (node (node (lf 102814874558611) (lf 3350935) (lf 102814874558611) (lf 102814874558611)) (node (lf 101716973740181) (lf 138551351017536) (lf 101716973740181) (lf 101716973740181)) (lf 981897982156300482) (lf 1071984270166999238)) (node (node (lf 11208532131) (lf 3391859) (lf 11208532131) (lf 11208532131)) (lf 136902151184565) (lf 8043744303020015894674) (lf 16980484325))) (node (node (node (lf 1368199) (lf 68726792364093) (lf 1368199) (lf 1368199)) (node (lf 8560118009301034123428) (lf 14362402902) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 140200686117047) (lf 14832853205)) (node (node (lf 46730922074131) (lf 3162395) (lf 46730922074131) (lf 46730922074131)) (node (lf 16040583343) (lf 117659019165736) (lf 16040583343) (lf 16040583343)) (lf 55531042086981) (lf 15504023779)) (node (node (lf 6241361941) (lf 3244363) (lf 6241361941) (lf 6241361941)) (node (lf 30239992635415) (lf 139652339056726) (lf 30239992635415) (lf 30239992635415)) (lf 14027432133) (lf 15638257893)) (node (node (lf 55528894308389) (lf 3391869) (lf 55528894308389) (lf 55528894308389)) (lf 105016045559987) (lf 990910679573217476) (lf 13503584176538449985582))) (node (node (node (lf 1286277) (lf 17114710206) (lf 1286277) (lf 1286277)) (node (lf 129205167038635) (lf 1187864) (lf 129205167038635) (lf 129205167038635)) (lf 1581121) (lf 9298154428528259072156)) (node (node (lf 1237015) (lf 3408169) (lf 1237015) (lf 1237015)) (node (lf 3691421747) (lf 128654940913716) (lf 3691421747) (lf 3691421747)) (lf 6912925767) (lf 13134568224772871192612)) (node (node (lf 4228128799) (lf 3490135) (lf 4228128799) (lf 4228128799)) (node (lf 855785096552530070) (lf 136355146301546) (lf 855785096552530070) (lf 855785096552530070)) (lf 7449862223) (lf 109412288167125515646877738)) (node (node (lf 8412526037914533249156) (lf 1187973) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 35738222026805) (lf 119311441748119) (lf 140203773452463))) (node (node (node (lf 1302663) (lf 3326211) (lf 1302663) (lf 1302663)) (node (lf 7315234853) (lf 1786001) (lf 7315234853) (lf 7315234853)) (lf 106115557171361) (lf 140202699612375)) (node (node (lf 963870386419851398) (lf 3473717) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 12550824099) (lf 116560715481146) (lf 12550824099) (lf 12550824099)) (lf 7047159877) (lf 1892455)) (node (node (lf 14966841503) (lf 3424615) (lf 14966841503) (lf 14966841503)) (lf 35737953542169) (lf 1712333) (lf 59930565189677)) (node (node (lf 100616656707747) (lf 1785861) (lf 100616656707747) (lf 100616656707747)) (lf 103916399665309) (lf 5973401625) (lf 130857454665904))))) (node (node (node (node (node (lf 548869) (lf 811091) (lf 548869) (lf 548869)) (node (lf 100617059360931) (lf 15436128358) (lf 100617059360931) (lf 100617059360931)) (lf 106115557138589) (lf 8120901657)) (node (node (lf 1695919) (lf 3514795) (lf 1695919) (lf 1695919)) (node (lf 15906218155) (lf 15704342545) (lf 15906218155) (lf 15906218155)) (lf 869299194305052832) (lf 140202699579551)) (node (node (lf 48932092846103) (lf 3424567) (lf 48932092846103) (lf 48932092846103)) (node (lf 31339638579221) (lf 128655343566906) (lf 31339638579221) (lf 31339638579221)) (lf 12101532535098593296392) (lf 13208364209916567371846)) (node (node (lf 12953329823) (lf 3391851) (lf 12953329823) (lf 12953329823)) (lf 35737953443865) (lf 5839151171) (lf 13429720636300764741676))) (node (node (node (lf 565253) (lf 136904768684216) (lf 565253) (lf 565253)) (node (lf 89464347826477860678582280) (lf 12080021511) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (lf 69823216705591) (lf 999920078253867210)) (node (node (lf 10134659219) (lf 3326223) (lf 10134659219) (lf 10134659219)) (node (lf 7449468967) (lf 15301640216) (lf 7449468967) (lf 7449468967)) (lf 15235342531) (lf 120960776274080)) (node (node (lf 120409073901723) (lf 3195205) (lf 120409073901723) (lf 120409073901723)) (node (lf 101716973625493) (lf 126458065109076) (lf 101716973625493) (lf 101716973625493)) (lf 6241755211) (lf 1908841)) (node (node (lf 12013854883) (lf 3252619) (lf 12013854883) (lf 12013854883)) (lf 1116994424628740264) (lf 46734814781461) (lf 139104127590605))) (node (node (node (lf 237585) (lf 139104060407996) (lf 237585) (lf 237585)) (node (lf 1400875) (lf 15435874311) (lf 1400875) (lf 1400875)) (lf 140200551866551) (lf 139103053766869)) (node (node (lf 46732801187861) (lf 3211553) (lf 46732801187861) (lf 46732801187861)) (node (lf 106114751783085) (lf 136350717116456) (lf 106114751783085) (lf 106114751783085)) (lf 125908377247941) (lf 15504007363)) (node (node (lf 14832345243) (lf 3342673) (lf 14832345243) (lf 14832345243)) (node (lf 11437260579666835849238) (lf 16913219708) (lf 11437260579666835849238) (lf 11437260579666835849238)) (lf 15906611405) (lf 136904835915945)) (node (node (lf 99517145063587) (lf 3383707) (lf 99517145063587) (lf 99517145063587)) (lf 103916399583387) (lf 990910679573102740) (lf 17114718439))) (node (node (node (lf 1679533) (lf 8523849793) (lf 1679533) (lf 1679533)) (node (lf 837765199746654370) (lf 12214255633) (lf 837765199746654370) (lf 837765199746654370)) (lf 4362575921) (lf 1576329145188204574)) (node (node (lf 47832447000599) (lf 3244331) (lf 47832447000599) (lf 47832447000599)) (node (lf 3691405347) (lf 105565330604086) (lf 3691405347) (lf 3691405347)) (lf 127007486173379) (lf 130307497681093)) (node (node (lf 6375596055) (lf 3318163) (lf 6375596055) (lf 6375596055)) (node (lf 35737953558581) (lf 139654889193596) (lf 35737953558581) (lf 35737953558581)) (lf 13893198023) (lf 131407411962027)) (node (node (lf 56627600613411) (lf 12080685108) (lf 56627600613411) (lf 56627600613411)) (lf 35738221977645) (lf 122609976533143) (lf 16040927441)))) (node (node (node (node (lf 1597573) (lf 1859795) (lf 1597573) (lf 1597573)) (node (lf 6715398561535624495238) (lf 16644087928) (lf 6715398561535624495238) (lf 6715398561535624495238)) (lf 139100905971885) (lf 16711885013)) (node (node (lf 270353) (lf 3211529) (lf 270353) (lf 270353)) (node (lf 12684992677) (lf 16912449553) (lf 12684992677) (lf 12684992677)) (lf 4765294659) (lf 14967087265)) (node (node (lf 84628054252200188107194376) (lf 3359035) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 11363464596172608782372) (lf 116561118134336) (lf 11363464596172608782372) (lf 11363464596172608782372)) (lf 1486230763086635074) (lf 13208364209916567142438)) (node (node (lf 2617548835) (lf 3309933) (lf 2617548835) (lf 2617548835)) (lf 106115288719541) (lf 14295916739) (lf 15906726093))) (node (node (node (lf 1613957) (lf 8523833451) (lf 1613957) (lf 1613957)) (node (lf 128104447402149) (lf 12482723847) (lf 128104447402149) (lf 128104447402149)) (lf 69823216672799) (lf 990912328639266970)) (node (node (lf 10403111059) (lf 3162391) (lf 10403111059) (lf 10403111059)) (node (lf 12819243183) (lf 16912449560) (lf 12819243183) (lf 12819243183)) (lf 1613893) (lf 6778806339)) (node (node (lf 1286173) (lf 3408201) (lf 1286173) (lf 1286173)) (node (lf 828761849185206420) (lf 139652204838996) (lf 828761849185206420) (lf 828761849185206420)) (lf 6241755205) (lf 8121032807)) (node (node (lf 1351717) (lf 3449251) (lf 1351717) (lf 1351717)) (lf 33539064422427) (lf 12544200348022960848916) (lf 69826438324327))) (node (node (node (lf 368645) (lf 8523735135) (lf 368645) (lf 368645)) (node (lf 10994520702001000833058) (lf 16643981319) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 140200551833759) (lf 14832804045)) (node (node (lf 117108525670547) (lf 3195173) (lf 117108525670547) (lf 117108525670547)) (node (lf 12953460911) (lf 102266661453876) (lf 12953460911) (lf 12953460911)) (lf 8412670172895966150788) (lf 8634112179769926238370)) (node (node (lf 12684861589) (lf 3473749) (lf 12684861589) (lf 12684861589)) (node (lf 101717107957911) (lf 136354743648356) (lf 101717107957911) (lf 101717107957911)) (lf 5436465223) (lf 16712016041)) (node (node (lf 125906229436579) (lf 57349) (lf 125906229436579) (lf 125906229436579)) (lf 102816351084699) (lf 52232641372183) (lf 17114718383))) (node (node (node (lf 647185) (lf 3187075) (lf 647185) (lf 647185)) (node (lf 1417261) (lf 12885426193) (lf 1417261) (lf 1417261)) (lf 106115691421881) (lf 14967070879)) (node (node (lf 100615985488019) (lf 3211569) (lf 100615985488019) (lf 100615985488019)) (node (lf 12282405043) (lf 125356540198966) (lf 12282405043) (lf 12282405043)) (lf 1035941177349128326) (lf 128108474179749)) (node (node (lf 12819112095) (lf 3391845) (lf 12819112095) (lf 12819112095)) (lf 35737953558569) (lf 16040714439) (lf 1071986469458690218)) (node (node (lf 56628540137507) (lf 12483338298) (lf 56628540137507) (lf 56628540137507)) (lf 68723570810909) (lf 999917878962077846) (lf 15906709681)))) (node (node (node (node (lf 1335443) (lf 2039929) (lf 1335443) (lf 1335443)) (node (lf 8486322024707295297670) (lf 17046741118) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 9298010295745849426076) (lf 122610379350171)) (node (node (lf 1319057) (lf 3260685) (lf 1319057) (lf 1319057)) (node (lf 1433647) (lf 11274616856) (lf 1433647) (lf 1433647)) (lf 5570617411) (lf 14832836817)) (node (node (lf 1270031589472165906) (lf 3178813) (lf 1270031589472165906) (lf 1270031589472165906)) (node (lf 11363464596172608667668) (lf 126456722931776) (lf 11363464596172608667668) (lf 11363464596172608667668)) (lf 120410416439491) (lf 128108608413863)) (node (node (lf 3422871587) (lf 3342703) (lf 3422871587) (lf 3422871587)) (lf 136902151184567) (lf 14430134419) (lf 130307900350637))) (node (node (node (lf 581639) (lf 8389501021) (lf 581639) (lf 581639)) (node (lf 101716705222821) (lf 14227767303) (lf 101716705222821) (lf 101716705222821)) (lf 140200686117051) (lf 68725718556701)) (node (node (lf 7748434236364146507923) (lf 3473689) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 16040452267) (lf 102265856147496) (lf 16040452267) (lf 16040452267)) (lf 5704884293) (lf 6913024035)) (node (node (lf 4093911069) (lf 3539273) (lf 4093911069) (lf 4093911069)) (node (lf 34638441930775) (lf 128657222615126) (lf 34638441930775) (lf 34638441930775)) (lf 13758980293) (lf 66527500738601)) (node (node (lf 55528894275619) (lf 3187075) (lf 55528894275619) (lf 55528894275619)) (lf 94905178124558541550665754) (lf 121510599237781) (lf 69826438324271))) (node (node (node (lf 1286289) (lf 14093884496544365527102) (lf 1286289) (lf 1286289)) (node (lf 129204361732267) (lf 17046683655) (lf 129204361732267) (lf 129204361732267)) (lf 9371810785588751483038) (lf 16980353181)) (node (node (lf 954848892909928580) (lf 3227943) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 12953460905) (lf 14631206964) (lf 12953460905) (lf 12953460905)) (lf 6912794691) (lf 13134568226422340206660)) (node (node (lf 1302559) (lf 3408215) (lf 1302559) (lf 1302559)) (node (lf 105015642841239) (lf 136354877866086) (lf 105015642841239) (lf 105015642841239)) (lf 6375989323) (lf 59930564976683)) (node (node (lf 125906229502117) (lf 139269) (lf 125906229502117) (lf 125906229502117)) (lf 846779546229620890) (lf 12617996333166656798742) (lf 140203773485263))) (node (node (node (lf 1302673) (lf 3260675) (lf 1302673) (lf 1302673)) (node (lf 3288703013) (lf 14362001425) (lf 3288703013) (lf 3288703013)) (lf 106115691389089) (lf 17114587343)) (node (node (lf 819742003734659206) (lf 3375413) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 12550856883) (lf 138550679928886) (lf 12550856883) (lf 12550856883)) (lf 4765294601) (lf 1044961022799544484)) (node (node (lf 14966579355) (lf 3539301) (lf 14966579355) (lf 14966579355)) (lf 66524279136297) (lf 1513254010252525584) (lf 1941613)) (node (node (lf 88859811120682653817520134) (lf 14228168788) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (lf 106115557187741) (lf 66526426882133) (lf 130857723297968)))) (node (node (node (node (lf 1089541) (lf 16712007896) (lf 1089541) (lf 1089541)) (node (lf 89462576903014139050622984) (lf 196615) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (lf 69823350956091) (lf 122610245066955)) (node (node (lf 1812111379) (lf 3211535) (lf 1812111379) (lf 1812111379)) (node (lf 3154468903) (lf 12885426200) (lf 3154468903) (lf 3154468903)) (lf 14161584323) (lf 122060556402896)) (node (node (lf 120407060603027) (lf 3440961) (lf 120407060603027) (lf 120407060603027)) (node (lf 103915996995733) (lf 139650862661696) (lf 103915996995733) (lf 103915996995733)) (lf 1053955576194228418) (lf 1071984270166999206)) (node (node (lf 11476967587) (lf 3424627) (lf 11476967587) (lf 11476967587)) (lf 136901614280873) (lf 1744981) (lf 15906676941))) (node (node (node (lf 1630343) (lf 14020088513050138345532) (lf 1630343) (lf 1630343)) (node (lf 8560081976655523119240) (lf 1785863) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 140200686117039) (lf 14832853197)) (node (node (lf 46732801122323) (lf 3195163) (lf 46732801122323) (lf 46732801122323)) (node (lf 8781505959783715651750) (lf 14631108648) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 97926681115943859833552900) (lf 15772459235)) (node (node (lf 6241624093) (lf 3260747) (lf 6241624093) (lf 6241624093)) (node (lf 34638307581975) (lf 15302606948) (lf 34638307581975) (lf 34638307581975)) (lf 14832771277) (lf 136904835916005)) (node (node (lf 55528894341157) (lf 3416479) (lf 55528894341157) (lf 55528894341157)) (lf 105016045559979) (lf 8117540287063797563540) (lf 16040943847))) (node (node (node (lf 1417349) (lf 17114579134) (lf 1417349) (lf 1417349)) (node (lf 102816082649251) (lf 11274616849) (lf 102816082649251) (lf 102816082649251)) (lf 35738356260913) (lf 1826911)) (node (node (lf 30238247673875) (lf 3457321) (lf 30238247673875) (lf 30238247673875)) (node (lf 3959857203) (lf 136351522422836) (lf 3959857203) (lf 3959857203)) (lf 56630687883331) (lf 13134568226422339960868)) (node (node (lf 6375612447) (lf 3539287) (lf 6375612447) (lf 6375612447)) (node (lf 828762948696850582) (lf 138554169589866) (lf 828762948696850582) (lf 828762948696850582)) (lf 14027448523) (lf 109412288176132714901618730)) (node (node (lf 8412526040113556504708) (lf 1089560) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 68723839311931) (lf 122610110881991) (lf 9372022478413690945710))) (node (node (node (lf 1433735) (lf 3350935) (lf 1433735) (lf 1433735)) (node (lf 7315365933) (lf 15301640209) (lf 7315365933) (lf 7315365933)) (lf 106115557105825) (lf 122610245099679)) (node (node (lf 7896026205551422750854) (lf 3506485) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 12550824083) (lf 117660227125306) (lf 12550824083) (lf 12550824083)) (lf 7046995977) (lf 57731273482279)) (node (node (lf 8191210140627843104918) (lf 3457383) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 66524816023605) (lf 1728595) (lf 68726792478797)) (node (node (lf 127004935774371) (lf 1785989) (lf 127004935774371) (lf 127004935774371)) (lf 139100906021045) (lf 66526426882073) (lf 129757943038128))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 811059) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 127005338427555) (lf 15704342533) (lf 127005338427555) (lf 127005338427555)) (lf 139101174472885) (lf 14564384981)) (node (node (lf 927837191354318982) (lf 3547567) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 11879686309) (lf 15704662122) (lf 11879686309) (lf 11879686309)) (lf 869299194036617376) (lf 9371950412022486253726)) (node (node (lf 84628054252200188107210772) (lf 3473719) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 29140480991253) (lf 136351925076026) (lf 29140480991253) (lf 29140480991253)) (lf 12101532535098593280008) (lf 13208364209916567371814)) (node (node (lf 12953329821) (lf 3441003) (lf 12953329821) (lf 12953329821)) (lf 66524816023593) (lf 5839151123) (lf 13429788191944845393964))) (node (node (node (lf 1122437) (lf 8523849851) (lf 1122437) (lf 1122437)) (node (lf 89464347826477860678565896) (lf 12080701492) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (lf 69823216705583) (lf 8191345281055680184474)) (node (node (lf 10403094675) (lf 3178773) (lf 10403094675) (lf 10403094675)) (node (lf 7449600047) (lf 15435874328) (lf 7449600047) (lf 7449600047)) (lf 14161633475) (lf 1859683)) (node (node (lf 120409073868947) (lf 3162439) (lf 120409073868947) (lf 120409073868947)) (node (lf 103915996881045) (lf 128657088397396) (lf 103915996881045) (lf 103915996881045)) (lf 7315497035) (lf 66527500755045)) (node (node (lf 15235080355) (lf 3375481) (lf 15235080355) (lf 15235080355)) (lf 1116998273120780456) (lf 12544200349672429731908) (lf 139104127590573))) (node (node (node (lf 368657) (lf 139104060407996) (lf 368657) (lf 368657)) (node (lf 58827831877675) (lf 15436144742) (lf 58827831877675) (lf 58827831877675)) (lf 140200551866543) (lf 121510733455517)) (node (node (lf 83418980732527781374738436) (lf 3277089) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 11879702701) (lf 138549740404776) (lf 11879702701) (lf 11879702701)) (lf 954875284410613892) (lf 15504007331)) (node (node (lf 10805813397) (lf 3375445) (lf 10805813397) (lf 10805813397)) (node (lf 11437260579116744491030) (lf 17047437438) (lf 11437260579116744491030) (lf 11437260579116744491030)) (lf 8707854109071898132676) (lf 16712016101)) (node (node (lf 125905424130211) (lf 3408255) (lf 125905424130211) (lf 125905424130211)) (lf 105015911276715) (lf 1761367) (lf 16040911055))) (node (node (node (lf 918828892453732484) (lf 8523817025) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 1053937981860438178) (lf 12215001142) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 4362575905) (lf 14967070935)) (node (node (lf 47832446984211) (lf 3260715) (lf 47832446984211) (lf 47832446984211)) (node (lf 3691405331) (lf 116560447045686) (lf 3691405331) (lf 3691405331)) (lf 127008023044291) (lf 125909316706469)) (node (node (lf 6375858207) (lf 3342687) (lf 6375858207) (lf 6375858207)) (lf 31339772813353) (lf 14966972619) (lf 131407411765419)) (node (node (lf 30239724216359) (lf 12214255621) (lf 30239724216359) (lf 30239724216359)) (lf 35738221977629) (lf 999917878962176198) (lf 16040927409)))) (node (node (node (node (lf 1204359) (lf 1859763) (lf 1204359) (lf 1204359)) (node (lf 8486285992611741450374) (lf 16912449541) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 139100905971869) (lf 136354006221012)) (node (node (lf 401425) (lf 3178765) (lf 401425) (lf 401425)) (node (lf 15906218149) (lf 16912621692) (lf 15906218149) (lf 15906218149)) (lf 5033730115) (lf 14967054545)) (node (node (lf 1269787) (lf 3391803) (lf 1269787) (lf 1269787)) (node (lf 11363464596172608782356) (lf 117660629778496) (lf 11363464596172608782356) (lf 11363464596172608782356)) (lf 120410416455883) (lf 13208364209366475784230)) (node (node (lf 2885984291) (lf 3342701) (lf 2885984291) (lf 2885984291)) (lf 101717107974313) (lf 14295916691) (lf 15906726061))) (node (node (node (lf 73735) (lf 8523833403) (lf 73735) (lf 73735)) (node (lf 101716705222823) (lf 12483354682) (lf 101716705222823) (lf 101716705222823)) (lf 106115691405495) (lf 999919527894007962)) (node (node (lf 12013723795) (lf 3211543) (lf 12013723795) (lf 12013723795)) (node (lf 16040468655) (lf 17046683672) (lf 16040468655) (lf 16040468655)) (lf 5704818755) (lf 6778806307)) (node (node (lf 2214830107) (lf 3424585) (lf 2214830107) (lf 2214830107)) (node (lf 846776247694688404) (lf 14631485526) (lf 846776247694688404) (lf 846776247694688404)) (lf 7315497029) (lf 66527500754985)) (node (node (lf 29139809902627) (lf 3473785) (lf 29139809902627) (lf 29139809902627)) (lf 67624193450011) (lf 12544200349672429617172) (lf 61030076833871))) (node (node (node (lf 630789) (lf 8523735103) (lf 630789) (lf 630789)) (node (lf 10994736874783114616866) (lf 16644104312) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 7084410014100092207262) (lf 16980353237)) (node (node (lf 117110136283283) (lf 3227941) (lf 117110136283283) (lf 117110136283283)) (node (lf 106114751766697) (lf 105565196386356) (lf 106114751766697) (lf 106114751766697)) (lf 1026937276964839556) (lf 1876069)) (node (node (lf 14832345237) (lf 3490133) (lf 14832345237) (lf 14832345237)) (node (lf 105015777091751) (lf 138553766936676) (lf 105015777091751) (lf 105015777091751)) (lf 6376005711) (lf 1117020816129425576)) (node (node (lf 99517413531813) (lf 1105925) (lf 99517413531813) (lf 99517413531813)) (lf 855787295844221098) (lf 12617996333166656897094) (lf 140203773485287))) (node (node (node (lf 385055) (lf 3195139) (lf 385055) (lf 385055)) (node (lf 3288703019) (lf 12886089792) (lf 3288703019) (lf 3288703019)) (lf 106115691421873) (lf 14967038159)) (node (node (lf 118208171532435) (lf 3244337) (lf 118208171532435) (lf 118208171532435)) (node (lf 12550840499) (lf 126456051843126) (lf 12550840499) (lf 12550840499)) (lf 1035945575395639430) (lf 130307497435301)) (node (node (lf 14966595743) (lf 3424613) (lf 14966595743) (lf 14966595743)) (lf 35737953558553) (lf 16040845519) (lf 1071986469458493610)) (node (node (lf 56628540203047) (lf 12885426181) (lf 56628540203047) (lf 56628540203047)) (lf 95509714830349899919622172) (lf 999917328870719638) (lf 15906513073)))) (node (node (node (node (lf 1597587) (lf 8121032761) (lf 1597587) (lf 1597587)) (node (lf 1384489) (lf 1187847) (lf 1384489) (lf 1384489)) (lf 9298023808193998979228) (lf 121510733439179)) (node (node (lf 1450129) (lf 3293453) (lf 1450129) (lf 1450129)) (node (lf 3288719403) (lf 12080021528) (lf 3288719403) (lf 3288719403)) (lf 97322144410151951708749891) (lf 14832836769)) (node (node (lf 87421711769747) (lf 3195197) (lf 87421711769747) (lf 87421711769747)) (node (lf 103916265447603) (lf 128655746220096) (lf 103916265447603) (lf 103916265447603)) (lf 129207314800843) (lf 131407143526567)) (node (node (lf 3422904355) (lf 3482023) (lf 3422904355) (lf 3422904355)) (lf 136901614297257) (lf 14698569923) (lf 139104127639757))) (node (node (node (lf 1122439) (lf 8389500989) (lf 1122439) (lf 1122439)) (node (lf 128105521160357) (lf 14228185172) (lf 128105521160357) (lf 128105521160357)) (lf 106115691372719) (lf 1567303803253391388)) (node (node (lf 1220629) (lf 3490073) (lf 1220629) (lf 1220629)) (node (lf 12819226791) (lf 105564391079976) (lf 12819226791) (lf 12819226791)) (lf 6778626117) (lf 7181459523)) (node (node (lf 6241394717) (lf 3162443) (lf 6241394717) (lf 6241394717)) (node (lf 31339772698647) (lf 136353804124246) (lf 31339772698647) (lf 31339772698647)) (lf 14832738507) (lf 7047258153)) (node (node (lf 29140078370853) (lf 3219847) (lf 29140078370853) (lf 29140078370853)) (lf 94905178115550791936065562) (lf 119311307415701) (lf 69826438291535))) (node (node (node (lf 1417361) (lf 140203773386943) (lf 1417361) (lf 1417361)) (node (lf 102815948431523) (lf 17046757502) (lf 102815948431523) (lf 102815948431523)) (lf 9371810785588483047582) (lf 139103053717709)) (node (node (lf 954862087049461892) (lf 3309863) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 7084346957107568115856) (lf 125356405981236) (lf 7084346957107568115856) (lf 7084346957107568115856)) (lf 5839118407) (lf 13134568226422340206628)) (node (node (lf 2214846491) (lf 3424599) (lf 2214846491) (lf 2214846491)) (node (lf 105015642742935) (lf 138553901154406) (lf 105015642742935) (lf 105015642742935)) (lf 6375989319) (lf 109412288176133265261609034)) (node (node (lf 6641602578041397330052) (lf 1187845) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 855786745484361882) (lf 122610110882003) (lf 140203773485231))) (node (node (node (lf 1433745) (lf 3285391) (lf 1433745) (lf 1433745)) (node (lf 4094042157) (lf 14362484822) (lf 4094042157) (lf 4094042157)) (lf 106115691323553) (lf 17114587295)) (node (node (lf 963857191810515078) (lf 3391797) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 12282388643) (lf 139650191573046) (lf 12282388643) (lf 12282388643)) (lf 5973352519) (lf 1062975421309026468)) (node (node (lf 12819095703) (lf 3359079) (lf 12819095703) (lf 12819095703)) (lf 66524279136281) (lf 14027448525) (lf 68726792478821)) (node (node (lf 88859811120685952352403462) (lf 14362001413) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (lf 139101174472891) (lf 48934106603545) (lf 1071986469257216176)))) (node (node (node (node (lf 73733) (lf 16712007864) (lf 73733) (lf 73733)) (node (lf 89464347826477860678582308) (lf 1105944) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (lf 69823350956087) (lf 122610245066907)) (node (node (lf 5570207763) (lf 3244303) (lf 5570207763) (lf 5570207763)) (node (lf 4228243499) (lf 14227767320) (lf 4228243499) (lf 4228243499)) (lf 15235326147) (lf 122060556402848)) (node (node (lf 120409073885339) (lf 3473729) (lf 120409073885339) (lf 120409073885339)) (node (lf 99517816152213) (lf 117661971955796) (lf 99517816152213) (lf 99517816152213)) (lf 1679437) (lf 1044962122311188646)) (node (node (lf 12013838499) (lf 3473779) (lf 12013838499) (lf 12013838499)) (lf 136902151184553) (lf 51133264076883) (lf 15906676909))) (node (node (node (lf 2751668233) (lf 16980476124) (lf 2751668233) (lf 2751668233)) (node (lf 8560118005452542083208) (lf 1785991) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 140200686117023) (lf 16980353243)) (node (node (lf 29139004497941) (lf 3244315) (lf 29139004497941) (lf 29139004497941)) (node (lf 1450033) (lf 125355600674856) (lf 1450033) (lf 1450033)) (lf 117111747289283) (lf 15369789635)) (node (node (lf 10805813403) (lf 3342667) (lf 10805813403) (lf 10805813403)) (node (lf 11437260579666835947558) (lf 15436824678) (lf 11437260579666835947558) (lf 11437260579666835947558)) (lf 15906513101) (lf 128108608659625)) (node (node (lf 88253503491431971867082756) (lf 3441021) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 105016045559963) (lf 990910679573217428) (lf 17114718443))) (node (node (node (lf 1679493) (lf 140203706269886) (lf 1679493) (lf 1679493)) (node (lf 129204361715875) (lf 11275477032) (lf 129204361715875) (lf 129204361715875)) (lf 35738356162593) (lf 69825364418639)) (node (node (lf 47830433718291) (lf 3506473) (lf 47830433718291) (lf 47830433718291)) (node (lf 3557187619) (lf 138550545711156) (lf 3557187619) (lf 3557187619)) (lf 56630687948871) (lf 130307766132963)) (node (node (lf 2080595991) (lf 3195229) (lf 2080595991) (lf 2080595991)) (node (lf 855785096552431766) (lf 139653681234026) (lf 855785096552431766) (lf 855785096552431766)) (lf 14027448519) (lf 131407546245323)) (node (node (lf 8412526040113757855876) (lf 11274616837) (lf 8412526040113757855876) (lf 8412526040113757855876)) (lf 33539064504365) (lf 122610110881943) (lf 16040960233))) (node (node (node (lf 1695879) (lf 3416479) (lf 1695879) (lf 1695879)) (node (lf 11879686315) (lf 15302008932) (lf 11879686315) (lf 11879686315)) (lf 106115288670369) (lf 140202699612367)) (node (node (lf 31337759301653) (lf 3522869) (lf 31337759301653) (lf 31337759301653)) (node (lf 6863008549520194945170) (lf 14631256122) (lf 6863008549520194945170) (lf 6863008549520194945170)) (lf 12101532535098593296452) (lf 61029942616103)) (node (node (lf 1318945) (lf 3506535) (lf 1318945) (lf 1318945)) (lf 31339638497305) (lf 5839167571) (lf 68726792478765)) (node (node (lf 100617059377319) (lf 15301640197) (lf 100617059377319) (lf 100617059377319)) (lf 139100906021037) (lf 8120901717) (lf 1007715))))))
set_option maxRecDepth 524288 in
private def p2458773 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x40c080815f01b60094011802106762ddc5058c0f0e961d144ff8a030d5232044008c1918f93216442894e990725b436c4c818c1631fe0128023003e1b644b5896d111221fc4cc892d1016140c2be84d10bd531f64f98c7b8db231e62d58c7792e2265c4a64c75929e31ce4b488fc98e30e7c40f4c6f937a2522636c39d104531ae5d188fa98bb26a443f89490b5630f660c89f2983720bc5094c198b12181c2f4866713f52dde4ef89f7183631740f089d5139a30f450181ef103226bc441893118322fdc5bb4c198096000460c4c6990ce284a633c5e90ce2284a61ecc3d18cb1c7443387c51425317662e8a0318c21d244ff4c638732074c11d4c5f938a270a60dc9ef13ee277c0f089d7139e008c010801d1836317c5018819135221fc47b831113c60e6463089ff03a6010c11f4c618d52316262fc025003e20644d788831262140c268871f187b1a9c35d8c5913fd306e4ef804b13aa00044e68c3d18ba280c0f78c1a98bb0094010801f0e7e27fc62c8819100a26a44d7887f1106252449885ab0a0627cc26885890c0e17aa62dcbf1134d316601280230db2315e5dd881898a719ec2f74c4589b21c12620c6a90db130f65fb8c15903224a64988997135d0c2e0f081030202057c06d80250046008418589290e4a305407289e70e72282c5ff89e3187a31044008803062223f4442894f18ad31062a481e117fe278c0bf810f13ae012c4ea80230042007400089cd188227ac08982f5117a0d741b08871072a1064222889d13de284c03982a5188a270c44488f5062a0f641f48a0f179b210c1ea88410caa15145e64c4590aa197443289fb141e18fc2bc86a098832ffc4f18c4505ba23d4444890d189627bc1ed8c53076530f65ff89e3004a00846208c3d13de27ac1ed8c4505ba23d447e8889110a24344a78c530766200462bc5ab13e63156306881c98a7106420e8a1318a3217433589fa989f273c00e8c4d85f20bdc00d41f793aa000c4e6807303ee227c46ac9a511a930564948c1513ed312e1ca881e9893282c605c725181d2fe6615881e92530c2c0f081030202057c06d80230042007c49480e513ce2fe45058bff13c6302c11388db10fe23dc62289eb05ea0d741ca8c4793de119e2338314988b2ffc61a89e298870b741884c0b93ce078402589d5000600044e68299188607dc6058c1a985f22244864c0b97fe278c2a48c4113de118c61e89eb05ba30bc60587ff100222244a98977184530f617a8c3d06c130be2a48c4113de118c22f8bff13c60b7460589c5185d310e0258001183931064eb89cf072a0d7c21c8437010d2fe608181010046007c5fc8227187f23744418c24987b275c4e784430882021a61dc04b13aa000408a8c39917630de43688c3030524a60af804b000227344948c20986b0b74619c02300420c42618c395104130b615f817f185930be15f817f121a0ecc616c3d908c627bc1ca8488983701cc60d889c98570e6c614c31113c5309e39e881c9253057c080810303ce07ac5fc8928984b26bc40c4c1f9362239e28183b1910a24ca1d6c79110810c2e0f0829d17f2307c0f5873113ce057c47383ad0762040c08080db0046008400f822711b6237443f888311ee26bc1854c2389be173c2ad8704984303ac60d88ae983f2fe40af829d0096000c00089cd182e07dc60ec8d3183721c460cc8bd0229305e081810101ca27dc4948c158e4a1ce46078a0a982701cc44d886d128215d2608c39b103d303e305881c925327540128023003e00144e6822711be22144998bf70a0601cc270889f134a24a25fcc15f009600045fc8114981b136c2814c0b8046008447a89a706170c2c4f18bff1032282a604c38d1801301e3e287fa980b2064601cbb911ed2fde012801f17ed3006203848897f322ec4368bf897ff0bb41c8835c97fb182c5fdc74110392fe6461804b13aa11a40c14bf78a06153428348e7809a012c001800102260934460899111cd2fd616e83e306192fce47a8bf1938a25da5f7c4b90db12fb635486d697d713142db832f080a100c0334bc98a6e2f225f4c5890c1217a25f3c29704992f9637a86f30a861e7c0334be38dea1bcc2a184c697a715b45e94be184c61dca5efc1fd0e8a1c7a5eec2bb17b71f1c0434bd98f7a1dca5ebc6ab0eee1d5a5eac9c513052f4e15d808697a31464131801a979f14e45e6c28500cd2f2e223885a979314e441f4bc790220f0c3144bc584a60f4a5e1c449088e021a5e0c7d910b12efe3608812977b1f2c42c4bbb92da2ee64de89a8976f03a40738bae976b0cfc3838bb3920e2ec64cb897c975f07b40f78b7996f2001a5d6c56910b12eae0d686f697530f440bd8628974f049c3144ba589661b525d1c88312e12e860728340973f07ac19f4b9d8ba216a45cacb9512a52e6e340867f010d2e6643f88f7061d2e5e3618812972b22244a34b938c92019a5c8c4010f2d2e3e3b68773052214e40334b8d856e06aa5c5c7d70faa021a5c4c89d1123014c4388890970f21ac0034b858d9214643b84b83800e2e06029886b136a223a5bfc9c512012df644484db12ee1c123cbc7990f2e019a5bdc2ef07e20f425bcc07310de26dc44e4b7790e22dd644e807296e726644e289a696e3127c24d876a96df164c2ca801a96db080c38f4b6b86fa2b925b4c5f915d12d9e1b58371159d) (q (ReplayFast.packedGroup 6 0x1c9465fc22313bd32f60128021193911a606d8023004211a465d89e306220c5416c82dd07b227ac5e6c9d7003a2f3265dc0250046008400f8bff0722208440f860d0e4a27cc2bf85ab129221fc46d892d1973088c28189df09b6080c5014c5198a20ebc07289e713ae273c4338a13089632de2268caf010d32d63e58cb38af21fe2657c675177931461d7810f0202040c00180e513ce314450988671416036c5e889e300460084234831506220f641ed82d907a227aa234c025004223f4442894f08d2277c1cb88210c1a27cc64ec57f0b5511a647b887f11b6008c00f846904392f46176839106b522f647d8223115f220c46e4701901623d44e28998875f05fc0af810f01b6275c4e7804b13aa007400089cd13ee1c046578419075e27ac08988bd10e2227445780eb196627bc64e8a13104e20b42158a0f13f6281c03983f70b2215241e883d305fa09845e880870cfa18ba659c461195f1c040018103020232ba658c6790a2e18ba5c5c9d7139e10d421e843f13d6021c4188683140e2e2c42c4caf900620044fb815f021e036c0258025004200044e68caf142631244f985ab128e2224480833f184132be4138a0f13f6164431f86670c5132ae25f85ba994f275c00e88431082195c32c8c398f4e019a380c70113ee057c0258001139a329c6558c210832057c08780db187132b63a28c709873012c4ea8001195a284c2128c39022532b60bf8c9c995727dc0bf80db139e32ac5098bfd18c932ae0af804b0002273420e841f022603ac45e89b7115d329e38089f70006040c080815f0096275400089cd08c2329c61bc0eb186e22b2653ca0b01b6329c4ef8ca98e72313a653ca0b13de10640bf810f193a284c212886313d6283c1fb8ca585aa1212651c7c510b5328616a8486993f195c41f4c9d93f6275c4e785910cf618a431785ef02fa218425085370aca2e2c28e4c9b937a26ea64cc8551817317c47a470193ee1c045058003020604040af80db009600044e68c0b184131fe30488209817302c4ef8c7f17fa280a64ac725103d31fe39880250046008400f822311b2236c444887f120225dc4a4833f100e202438585ab09a227cc30485890bd5302e63f89e31816280c644c74518d931fe011802105b60c4419f8b7f11e931b61ce881e98d310d45bd4c0b8c16302c16d89e30e9a31b2633c87f12f1302e0118021067e240444488f50622278c6368c0b0e9627fc3548c7e98cb182c33886a30bd217b42af859309d91c064fb8003020604040af80db009600044e6870118413166176838d06b531262c486070ce217a24c1c72f189d1c064c189df009627540008c491112240419f82e3022622ec43688c3189e1cbc3804c4f8046007c61fcc3f04453126011801f11b21ce41114c478cfa17ba4c1c04b13aa00044c182d9100e202416d82e313c627ac08988bb10da230c60e870194061c040c14c1d983a27bc1cc83f1188e27fc0e98328988f1c9c62c4c1d80e22064393886913fe283c5bbc79b07fa2102038c025004226a443f89490b5627cc2c4860700e1260e0bf833f1202222447a89a713060c2c501870113de00744e781fd16de080401180210622278c1cc8b771426218c507840717370b542444b7793ae273c5bb86830d0a021a5bbc9d7139e17bc2748719010e10fc42f498390320c2c5018c890e0331a437ec671191d0c2e396881880e3219c6334003820604040af80db06162ddc0728c470dfa000c03841f5872e207a001c80310021c944f389df03c2012c01280230042000c00089cd1832278c18888f511fa22244428953129e16ac4f989830b9e134438081f51406234c38f88710d8622f450388310225260e087865d13f624f62c58c648dfb279c4ef81e108320d7c1c9846113dd01c606d815f02020c2c5bb80e513ce277c0f0817f00e2282c1cb8bff06ba278c16c82f513d63254624407181b60c2c5bb80e513ce277c03882d903c230641b0835d13c60e4c16e89ef13d61114634407181b6057c080810306162ddc0728c4713ce277c0f0815f01b6012c0118021000600044e68c1913c60c4447a8889130626644e18071183a07d2038c15f13ae273c027804b000a000c00089cd0dfa1bfc40585c913f6045442a88bd1182284c438887711a624f40f88071052a0a742868b9b0eba21643df8a06988f279c4ef81e102fe043c4eb89cf188e282c1cb8bff06ba0d7c4f182d910220bd4627841913d63254624882f1062284c50389fb08962e6c64bc5190c5d32564eb801d07b20f8c1ed8a0f13de210442184890a8a0b3c640c65500cd312602580230042000c00089cd062a23d4444890d07660a7460e81f0988f279c4ef81e1189220644d4887f11ee311a632c63b0c51311e16c8023004230641ae89e30726311a47fc88711fd31266408c1913c52dde0af804b000227346108b7713ee0c2c0818101067631946244c93873e324616a8240991f1f1442c4c8d8d0a322e3e6808698cb277c0f0872d14063194644c9ef1912318e39280250046008400f86bb0e3e1c7426882d50f8a318c50989e3062223dc43f892d10c6140450785730f361ff2632ca0318ca1aec644c73313fd3196501872503c23192643c40900cd2dde0af804b000227345bb8c209903008c0108819135231f64de88f706213066176838f06b92dde4fb830b13be) (ReplayFast.packedGroup 6 0x8c010801f104220741cb872513be118c11388db11be21fc44288f7129224cc18a850707d215cc50786a50c62193c620c5af13e5118e39280230042118c18a88fb0e821d1c4418a0313fe25c462041f793ce07dc677cc3113dd07de00f8021021a22d4441893111ba279c0128023104220741cb872513be2fdc2818223044e0b0426d81f699db203c3b64ceb81b627dc30589fb18d316446344ce98c160d8c4104ce5910625c436d4cd9893213b265bc4d10bdd040e2fd8102991b0ff44234c3d824e0f5a470c79d00cd221e20388428463221c470411394262e2c663410381b627dc3008c3c8007000c0af80db020603944f385fb0462044c5054c41804a008c6204113996e27bc089836307160e0c4ef89e318330bb44eb89cf003a316460c8437087610e4509808710c6283c16a8407045215e41948187045a073c03387a10ff92f763ce87fc822732dc4f7810f0042007c08688b3116a21fc44188f711ba337c4ef821d13c630d464689eb07b2044c66c8863142508761c682ed13ae273c011801f18b20d7421b843903c2021c111821d0e4a1cbc15f8a030af22f743fd4cdf803e008408688b7110a26c4459887f11ee0e4c66f89e3186a04044f54cd38f42334a66fcc191032080c66dc72d1405335621d8c58996f043c0118021003e0e2408688b3116e21fc44288f71362219c50988190e72277c65b89e310d230d46468311141e27ac1ec82d9179932de17689d7139e30641c781ff196e0d6a661c363004a007c1bd838513c6277c5ff8203103e280c3928ce509b6239e473897e8463036c001810301ca279c2fd823106c6336c4f78cdf111225dc66189e306fe3352673c6a90e09330e06d82ed17fe2f440828437103e339466189cf003a1bec107801503360ca419684050c1a0352672c72503c2080c3a58a0313fe136c671c6a90e15337e1b18cde99c30ebc40f4cdf9256207c3928c0d9986009400f8c0c875f1c94012801f075d336e1b1838519ab277c1d5c74d103d08c60118021003e043445a888311ba24c465c89e3191a0f641d58a1319b627bc1ca843b09020d7c15f81e10462207a1d5c01f0042043445a888311ba24c465c89e3191a22cc43f88f7004633544f78395020227ac1d58310820310bc0804cdd84061c7265cc0250046007c5ff839103c2207c3928cb899b7043c1ec8cd913d60f6c65d89e299b30bd422283d099ab043c4328a0f19aa27ac65d89e307b6323265dcbff03c232ea66ac2f5179a0f641fe8c8d13c5308666888da8207057c0258001139a040c1998c20999315b43fd4cbf8d062f02646c0230042007c0868315185622ca5fcc85b191a217245dc2b7010d04161c88820820727dc001810f0042007c4f3810313de041420c8335067a0ce445d8a0b0c0a0434459887f11ee332420c842513d6008c010831116f6278a45dc9ef0046008400f88bb021a22cc45a887f110623dc46e8bf90e4a088c4ef8c7d873e336245dc9ef004600842f88c3b13c632fc63e88da822701340258001022622ec4368915922a0fba65fc5f10046007c60788210e4a0e7c65f4c3b87362082615c9bd11ed04160018021003e041419b833b1876043445988b710fe221447b89b118552fe6011802117f130ae6158a0b18c7078440c87390e5a1ccc4ef8a0318c627fa634c6670bd130ae3058023004230ac4104c3b99aa17c461d881c820b000c087810518d20d8c1bb8a0b19b3182c4104cd7925a33464de896c98d30094010801f021a22c4459888910fe24044a4833f10120b6c17185ab13c627ac4f983f119a2282c66b8c691425335e00f8021021a22c44448901067e0b8c4f582d910c62f345074cd18c123342082c5f1020a334466ac6051415334e3d1806699a3008c00f8821103a0e6c1cf872513c6277c16d8223067e333e5bf88d8999726c4614c969116d040e4fb80db020627dc6658c291425332e6658ccd90ce282a665c5f1199618044f94ccb939e2fa42c4881d0bd615ac4328a0f0e82193c27684990b7533163d6870e985318046144c3b8e821d3450181eb13bd30a662489f28207279c1b7800301b6008400f810d116222cc444887f120225240818c29198a283c4348a0b1876106419f89d7139e0094010880905c6332a662c41908b6279c0878025004233145098867067e282c16c880905b60b8c2d589e313d627cc1fe83d517d20acc0bd8456999716ac4f589f317861a0c5f44c2981b60cec0878c29116621fc4a48cc5804a00843388c4913e616ac2d789fb0afa18c43144103916222244808cc50206332a61dc8651425040e0878c3b1426107c19f82d905b60b8c4f1810313d5331619d8cc49997283c4328cc99426331e338885c998b30ec614ca1310ce282c30588b310fe23dc01180211042207466289df073a30a2662c1eb19871d045014c3b90ba19ec4fd400382be000c61d4cc1942620bc4f54c51804a008c00f881f0e4a088c4ef83af8a06136c6568a02846308c41d744698e82083a114c9d7139e10dc21c8087003a101c176838d09120ca41ae8287033608a40ec820f0f3615e439d8bdd0fe50ebe10e89de82070ff41e8410185ea0d6a001c3af01ca279c00181030202043c06d8023004231445058469141e32ec4f18cc107d20c52660c023003e23dc47e887f110a236c4a78cbd13e61834410881d072e))) (q (q (ReplayFast.packedGroup 6 0x31762c984e718ba1c6c2f787c90f8e03cc0434c5d8032139c38d871f0f920832628c60b1661313e2a084cc98871f243fd4c41812a026453b860b0d4530de01c803d0bde28ea61ac05700b202643d487fc983330343d287a7183130b6392802b005a1cc439b8a051402307635d86f4983730343d187a118332dbc0338c178816210a606c83f108210245b74bdb86fe2ee601f810c97271ca439b8ac0971705ac0bb848496df192c5c949ef8ad215743fd49eb887621724f3cbb91031277e337869c93ab1f245ed49cd85961fea4c1c2af0fe5257e167824292af265c49849178f8e1c6a486cc6f135123c6146806691cf239c382487d98de16ba43bc88912ee1c2a37ec7bf10b1119e4e2896a845326b44ab421d972a173a0fbc9c512a5012e5f8896a8003036c0fb8a0b000203944f3804b07160e0c1c489df13c627bc1b18c18820715cc350404d83a61d24379404b800203944f381f71416038c08180db13ae273c23389ef0096284c21d885d10b619dc33a8c8a809727bc026804b13aa008c010801f10c6283c10e89e3045227cc65e8949129e21fc44288b311fa043418a8c3503060fbc46289b7122d08a643b8a0e843b008400f8c59045205fc08688b519be220c4ef88dd0439119e00081f71416040c0118021003e21a450786fd13c621dc4f98cbd1292253c43f8885116623f4233810c90ef1bf44f18025004600843278843107e0f643ba879b0f160c544ff8a0711f61aac67246fd93ae007437e86530caa019c3ecc7a3081a210237ec9d7003a210c41f8501881e1034621411389b61c12027c6bd102500060fb8a0b01b627dc000804f06c60e0c1bb838913c6279c4f7810118b227ac5c58c1a809f000406d810303ee282c4fb804f13de044c4178827105a27ac50789fb140e0fdc3c580718c7e2112027c04f10ce3074509404f900200940108c5c800710ec663400181b6040c0fb8a0b13ee000c02789e700e227bc1c1804b13aa008400f8001139a140443f88b3021a056461b45018046008447b8c35062227ac16c8101085e0e4c1b089df03c232a2038c3830042007c43387d8809f07dc50583830206008c010801f05b60c4447a88f711fa222443f8885120222cc49689a9129e043440c810303ee282c07080db00e227bc0278a13198e1064631833e809f05fc027804b13aa00940108863141e060c462887112be140443e89f28a03009400f85890c0e193c2f585010d4901c6433872d0dfa284a001c1f71416000c4f3807113de036c4f189f718b210ec50989d7139e10e421b808705da0e341ae801d10ee0e2c4ef81fb16de218c507857905aa101c33783290bde08b45e987fa914b074c3a486bd0f121bca43bc1f71416000c4f3807113de036c4f189f718b210ec50981030042007c4318c51141e04340bf822880e307dc505838913ee040c06d8021003e01c43ecca13185a04340bf8983183901c60fb8ccc8007036c08181f71416278c070807113de0ddc4fb800313ae273c43b8a13114a283c20388430c6223c4501867110b2217415d87d9087e021a478c407004a0084396881918c226a44ff887f194e252462048a580e227bc1bb89f700962754010801f11e204340bf81830ce2230c436889b191e280c452890d13be10645fbc3991941260e62489f30ce20094010801f135226bc43f8883129224c4606490d86ee260c185837713aa27344d389af1112220c4808931067e1cb40f78bf700e523c60128021116222cc444887f121a25246638419086a31244f589f305c60ed441c85ae90ef036c08181f71416278c070807113de0ddc4fb804d00962754010801f18a204340bf8863141e060c20388c710ee23c45cd89df114a1ce462781e70586305a5cdc399173531460128021116621fc4a48863141e101c62889f30b5e18c44214c5193ae00742c486070c9e16fc42480d119a5310e3d0806680e327dc4338a130ce221643d580710dfb1bf4501407186ee0c2c4d38071111215f440289770bde13443968704985b22dc44289b1183b206437e8cda981b16ac2d7857d0c6217bc350850189a215cc2804bcd85de0fc4194498386ee22944ef82d9100e20241718c1d13d522960f5898290fb18e42d7446380e621f445243af914221dc4b1866283ef040c06d8ceb01ca038c4f38463179a278c0fb836306f60dfc1d789ee83ef279c5e689e31006008c010831103ee23f4442894f197a18344f94bcd97a20e4465d8cc313de040421d8cc0875f277c0128023103e0ebc65687250e9624b450189ff10fe1aa4641446399d6118c1b18103104218344f9881f0e4a32f44a4887f125a3032499c3e30769237e4bb89c51255118e00f80210206036c67580e513ce000c07181f708c627bc1ca810113d62f3408688df13c60e5408089eb05ba207c39280230042007c18888f511ee222443f890d11b624b46288ce103c2277c1af8227083230b41da48df99d603944f380db0206038c0fb846313de0e5440f8725003e008c5ff81e10756277c11188df110a24cc6064bcd8046008445988b510fe220c47b88dd126232e462189e288c7008c010860d13e632ec4f18cbd129a253c441888512e223f418a831107b20fa41ed82d9100e283c4f589d7004a008c00e8bcd1082210c0a287750a8a019c36d87a713fd07de4f381f719de05fc08289e3004a) (ReplayFast.packedGroup 6 0x222448081b10d56285c4eb808900ea286c20383fd14de29ac4188d61007e35a419680b7019e043408480f702b203945338b8109a6135c003886f06ba21c40f0889d044a0b040394b81807e1cd42f885030a0a14a45c04d6985b20bb45338d6781ca359620d83409abf07c452f81bb14c61c4c6968cfb15161cd44cd896d150e1aac2f886311a6a101c1fe8a6f14d60e1c41888191362221445b8d611abe358e36a8775107d357e31881bb14c606b4256852d1abe02dc5c08a5a9ac3161c175880a9abf0cb440885c29a6b1b3c04c8097012a016402b8a8f0f5221a44318a6f15261a8424388570ff12e061c581bb14c606c40dc85f1142e275c044840714de00fc258810d000e06045c04d2d950e25244cd81f114be06e40d881bb14c633ec389896d15161cd453986ab0afe1b4c0d685f100f2016402a89db14b634d43188d2d065e035400b80ab014e14746aec62d14f534d66aa8d350b5212cc6a34d2d950e25b40f88a5f0376298c67d8a8b1a5a2a3c2038a6f0c62026404a8a7b10ce1a843358a929a5b29cc3558d4c8e2733ec545896d150e1aac6968a730e262a3c6a6c7771a211c4e4b68cfb03e2297c0dd81b9036229dc6a68d2d14e6298c4a48a5b14be2a2c39a8a870d561b3c2f88099012e025403b80751a2212e43ba8d350c621a844218d390ff2177c3388317080e0ff43a78455074e1c4c1b04d5b8c6212b42e14d5983d61c2a6a6cd4d14b5355e2c08583170535360f88a5f19f62a2c4b68949150e181c39a81bb14c606c40dc81ad14e635546a68a1b13b602dc6a3832d09160bc4179801a9aab1aac3bc84bb0da935362f88099012a12e42d786311a9734143504d358d561b542d785a70ef2353267dc1f114be06ec53181b10372266c4b68949035a2a1c35585f11a6a352c67d8a770c12296c53987370daa1dd43bb8779151e20fc31885af0b4e35362c08d4699f717c45438d4d14e61cdc67d4d538e82207a6a8c10b1a9f24044e288b099f72a1c35586d50eea1ddc5478cfb107d3536355857f0da616ac05b832c9a972a1c355881b1a721cdc36a4d4987fa30d26a3ca1713ae022405d80c1170535160d3820e9a871d046034d3d90620b8c40546d385b20bbc405883114d507c60d68097012607c454186d315161d1411e824303c2080c1b1839f073a299c5378a6305b634f26a0c609097229ca69fc63f107d34f64cd8985150e1aac3678099012e301c61a87fb0ffa2a4c3d58775105a107c3ab880b067e14242be89051102272442a865d14f618fc31246d383e22a0c4b68a870d561b4c3a18d390e661b5269cc099012e1dd43fe46d383e22a0c0d686d10da634e269dc5d309ea04225c4c9b710dd229e5c480728193229c0644d3992da2a1c35585f1012e024c3a1823d0486301c0f0820306c62a4c5338867103229bc68889a7073229cc4448a6314b6181c48082db14ee34de07283429a6b12e4699c60d14e534c616d83408a4f1d743ac85270a1907c6543872903e21dd43bb8a8f1a5f34a441f4d2b812e02541be836b19ea29ba67dc64514f5327616c82db05ba299c535844506c2177c42e48d3817e0c3a384c0c3193907c64b681ad150e1aac36a84b914e61c2454581f111a633ec5318d238706296a67dc363012e0254176832914b60e245378487080e10ec67d8a8e91a7299c1bb8a5a83e32a1c35581ad097229cc3848a8b0be2025c0498819134e22244bb81f10472078446941f18be22a1c35581ad097229cc3848a8b1032269c4448977120212c43678099012e016402b8d310f561fe43d481f111a734bc38541f18f5a2a4c3d787b10f5606b40c681f114ce348c20c88d30732298c52d82db1a560d02691c7ad1a462a4a469c07700ea113c4698a6307fa0bbc42185b5065d234e18083a283e3085c48788f7142e275c199838f072607c442d8a6314de234c20c844510e229ac437883105ba0f6c1da8007013a0c3a698c7051a5f136c696c60714ed34ae50b89d7011203740708bae8e13026404b80930c121d3453b8a5b0ff608f412184db0f5607841b18397073a1c245338a6312fa0b6c0728883120e0d0a694c63f14f5349e1be82dd07b60c32692c2dd14d5348e3d5885a9a43219c5374d1f8e4a347c603c099012e301a68fc8671525347633d8a7a9a37223c0294d198132025c39287fc9a2f19743504d158cba2152689c57f018616a2688c7331a1f12e436a4d0d98f21b52685c099012a34263508d078cd629ea5c3c86d170d34163338a7a9a07136c2e74cf9812e025440c886910c60d8c1bb8cf899eb33d45334cfd99fa26c2680c72519ff025c61a4cfd990a16a267dc863152533e65378cf794ce2a4c67ac43b090d33ce061830e99e320a404b80950d561ddc25c86d512da25bc43f8881135226fc41e886907b229bc677c81906c61222675c4b90daa31dc2d34cb18b2232c2672cc6b0dad24de4da893699c3126c29a84cc99bf066c1a9832c99b7162c3144c9f999a321c3d08c9e999b210c420865919a5330e35486ab16aa1ef45ad4bdd8af62f72057c0af01e933061c98cbb84060902643c40b190d32e629f853b0de132a62c885890cb5081e3e482070e39329e1c983589907320c650c6530f4a20fa641cc391905322e0c386550d3d320e41f88410caa321a48bc4e9122d318e2a280670caa1ea2630c541098d)) (q (ReplayFast.packedGroup 6 0xce406d8cfb97a2299a2d8c5b11526032454386ab0c1a29cc5f7896b111225dc43645b1950e1aac06485b1151e1ddc36b8971110625342f88099012a1834539857f0972169c3188d08926319ac35045b181922a1c35589310dae1dd441f8bef14e616c467d49318be225ac4448741150624c42be857f14e633ee67d8a7a9a6715fc2d34d2d8f561c12695c09701260e5c65d4d1f83ee23d268ec599025133ee52d813301921b3c2f88a8700ea016402b805513b633ec3d486450b86210c264849b093e005c3168813078604a267dc6ab0132025c3fe87f90e9a1d043d58a5f150600fc26d870512ee2224495896b0a061b5c25687770b861914547493189b62a1c355895312ee173c382865d0f56216247bc39514cd11a654385f1019211a4699486f872e0d72234c6ab08d104ce0998a5a88d315fc25c85ab129a220c4b886db12622fba099c0b701922a1c35585f108d221bc47b8cfb02662a2a68cc57f0b5134063d58113150533ee54786cf150e1aac04b809510d2340453786d7091225b41b189e699ef26a440c488f80a6143449b888e99df2eec36b4b7390162dcc40c486d8e4a1d044368a82992b08243914b8184121c7a47bc46914f622de31f88428267182c0998a7691031474317486f88d21dd4543877710822a3a234c0b7150e1aac2f88099012e01544ed8469151622043ba8777151e23dc1938323080e21bc53788b7134e26a4444887f12ee25244338a93107e1fe431885b50f561f1453980d5150616a405580a50e0a15fc2688a7718a629ea47bc88108d22a2c1ec80b7019217c45318383062a23dc43f89a9103224c63928d38910311a454583d9016e032454386ab0be222045318383062a23ec441897111bb1ccc36b488187b22a1c3558327064621bc36b896d12de21fc44089a9137e22dc69a8a8f0c6220a441e48b7880e29bc1c4881890df025c04987250e6a090c52f4469816e032454386ab0be201e402c805513b611a453b86091a8229cc06c80d5063a005400b80ab014e147443786db12e2220c4a685af0c623572437c6cf0132025c3ba87fd0e8222da234c6cf0132025c02a89db08d221bc3ba87fd107e1d042da80d901aa0c7400a8017015622de366881290df02dc0648a870d5604ca436c4db10d71eb43824469816e032454386ab151e1ddc099c5f10c1a29cc2bf84b918f21b6a064c1ad019221fc459890302662a2c4368a6f116e21ac52f81bb14c611a4177832d065202dc1fe860b151e29dc52d838510de036c0728a6706b611144328a9288d306b44358a5f0376298c52d8a6f14be29ac46e80b70c1629dc03b8a1b00aa276c1c2886f01b603945338bff103e183406a801508d123760d6832d05da299c1b68a5b1ad224c245bc86d14de04cc54580c910fe240c1b188b714c60e445338a5b11ba29ac20d82e306820394498c60b14ed23760998a8b019221fc481886d14de22dc5318a5b0722299c1ce8a5f10360d8c45981ad05de237453b80e510de02dc19786cf012e352246ec1330c162a2a45bc81b06c606b404b80930376297c1cb823d14ce296c0f082db06860cfc0728419083e29dc5498d1d10b921b60998a8b10da0e7c1cd8a5f0376298a436c133151632540998a8b103e06b40998a8b10d6297c0dd8a630d9e025c04a805900ae122424384070f521d04436487185c60d02436ca5f019221fc4bc8a870d56026404b807900ee2a0c3fc87ab0fba1c1c21d81eb14cd21ae04b80930e9a090a0f8c39105da0ca2099c5f1019221fc4818979135204cc53781ad03e22a0c39388190e270e2452d46d389b61c2a0f8cd1f10320d8c1b8838714ce297c04b8093040608e2099c1ad150e04cc0f88a5f0d56025c04a80930da60d8c1cc83931032298c53387250e4e0b6c11e8a8303c2301c19f8a930832109424283f714d51b4e04b8095012608e412181e10e4a2064244840714c60dac6958a671526080c54182c18f5a1c1a0f8c097012a06ec39a8a63080e33ba0c0c38d091104ce0d68a870d561b3c02c8057151e1ea40998a5f1a32026404b809310320d8c11c824303c21d0c3fc8a830f561c1a099c097012a1cd440c836306ea218c67b40c9950e1aac4b6899b137607c452f81bb14c633ec54587351a5a0b0406483d9064604cc537838d080e0fc45338a8f14d620a43bb8d3d0daa20f42be8d5a826733ec5458d2d013202544348a8f10ce2a4c3278d088193296c67d8a8b0be21c4c0f88a5f0e6a0b041b188191362221445b89a711122404696859d0376298c0d8899b035a2a1c3558a1713ae060419782d905da1b4c53385850b0e03941a1800710e20864435810b10da04cc064418199f62a2c2f8871303e2297c39a82c106c620644d88885116e26bc44189310376298c0d881b912da2a1c3558a1713ae022405b887101ca037c533838d14de237408681811702001c435886d111e014c3bc8d5f896e1b525c0c4b109a6140a46ec1f1007e297a44ec585170d21c61b1886f8be200fc08442c199f62a2c38981f114be1cd40dd8a63035a17c452d838b1032269c4d88889110a240445b82c106520cc416c82ed016e299c072834304320422160cd2d0e2633ec54581f114be26ec4cd8a8707b2357c1608a8f10521ddc41e42c18be21cd40d681bb14c6171c52d838b103226c444288b7135e220c49888dd134e) (ReplayFast.packedGroup 6 0x3646610822298cf136c394880b18ce1c1244dc9b5113535f6635830c9ac3126c28e4d478e0a33e602586d499e300a40a68cd290ff202c43f85ce8a0328042808ad6989b00a401685c2973b03f45418b9d191e2a4a5cecd29151e065c5ce49bb85ba0c324bbc5a718ee1b624a4c44506c118465d9833e843b1844603419794f618fc53d863b151e016410e80fd013202543188a730d4617c452d8a830afe136c4bb8a7f0132025c3a387fd0ff61dd43c487ab150e1ac440f8197137a25544bc85d30e0a03943988a67072e297a0cbc829129226ec4c2899b0b4e16a441e8759101612d4257819704e6351a4bbc099012e1aa425c87290b4e251c4a489c5137a25dc49687050a061eac01f8a5f0e9a1fea620c2f506c1087602c80fd043a29ec3a085c700ee015c50d80790f7a31024a5c9ad12953106361871b09d600642cb85190ee618bc13283cd1025087610e80fd186b026404a86a28b630bd4409421d80b216c4694821c92df26b44b7421d903e2a1c54788290be2016453d8099012e18c461a87fb0f8a2a4c31d8a7314b608741b1886510a229bc1ca839b14ce36a4531421d8afe08745318865073629ba2d8c73d0b6229fa02cc059151603f462047698ed218ba4bec6a90e5635f2497c9ad125d016653b8059152634a46b0490b8d621eb468248819242242a02cca7b0c7e01621aac4d101b617ba02cca8f14f6164407e8099012a01d450d807900b218c431d8a730d46217442c85f10f561f146c887bf14b62a0c543872d19e233e453f89af132e25f438284d10bde22041aa80f510261afc4ed8a1b003631345df4881802e02b44404dc58ed20f5a6e1c0b3025131364ed8a1b1899370600b84e701ea17ba6dfc2ed102536f625c85ae9b7702b41e84db98b9e1c146dbcbb112b136d617f881291ef23dc2434db38132025c3d587f91af61e2c54187ad150d36c60fe871c9b5f07ac01f82229b33026404b8d989b5b0bcc4094cfb8f36026404b87470ff931ce2c485e693cf1aec0e9873f0de9253e4a78c73061d270e4f3894888d317c43d58cfb14c6030c3de846892a703941b78d39083e11864448340843b030c68c821d128e25244e289bd12a6270c4598d390b9e299c26884db1506207c35d8d2b072a1c6c52f8a6f0f562f6c23088549803025c04a839b180136ae00a80190b3536a607280c305b634641a08b7f128d369e1ec88409b4b1aac36b433d867a1c326d1c341176e0cfa44fc89f00e5368626d85d298131cec378438987120ddc1c18a6f14ce30245314d9f8f8a367621d885e9b371eac3fc4d998f361fe21aac07514360d540574d97802e049c4404d95812e025421d8d93872a121a6c8c7c50f7e2a0c3588a869b1f183441040fd81fa363631d8a7a9ab31aa46ac4d8b85de0f426c4c42f14d5361e35887049b0b0b6c1864d8385ea0f3a696c4d11a5935fe05b8d7e9b03033c1974d7f895a1702480c1bb17d9119e23389009afb06ec36c47658eca0f5a6bdc099012e1d043fd4d798eea1b526bbc1ad1aeb030c1884d0583d61c1a07ecd0501f935ce0f5880b0e0e319e633899a9ae327246b7c9ad120935b64e4897b935a25ea6b5c1bb061a31ac5f74cfd8c06030c67e88189ab71b0c3b54c09812e02546044b9d90c62a2a5cac05713b6067c0eb488992b625a44844885802a005c366487f92aa26f44cd45b18e4a16c2389c57f09b612e42e78b950b4d1846392872b103e297c680839d08d2296c0618a6281fb18445398a770afe19743188689173a03f45458a6f0bea1c4c44289a71352222443f89531292173c68c85a714b634e406184db0972299c5318a8314fe34961768cd58d76204a442c86710d22a4c5478099012e206439287fb0ffa1f143cd8a830e4e29fa07eca7314ee2e7454585f501fa19743188097012a016402a8a5b19aa35ac3358cf50cb620646b68a630186356c68c80e5129e299c442843b11fa12141ec83f71a4a0c3a6b6c7250132025c04a8407090a215c3fd4d6b80f201d454986870c7e358266ac5f50afe025c04a89a71352222443f8953129234e468c8a670186298c1c68cd509122a4c2038d6190c62a3a67ac097012a0d8c1bb8cf49a1326a469e4b9d94ee29cc32e8631173a296a10ec57f0e7a2a0c2f984db043a34625cecb9d14c615fc2fb80c31a32251c4448953103a34242e74d5d83760c52684c4db0e822a0a5cec57f020a299c52d80e50bee17444a98889128e20743a38d0914fd03f653986310cba03f453180db14ee15fc52d85f701862e7207ec075143603f46ae8a8b020a03ea6aec0db14ee15fc03a8a1b0bea17444a98889128e269c2d380fb14ee17d46ae82f314b6358425c8a7f065a074c52f8d69871634f26b0c363071e206439c8a5e9abb01d450d80f681fb036c53b8075143602dc05280fd020a2a2c2fa8d5b8afe2e726a4c1f7134d34f639c88188c23184453d4d3981ca174268fcd1f061d34d6410846d00ee01d41fe8105089d340604c80970f7e1e2c3fc4c07950e1aac06485b11a721b5c4b5888912ee220c04c8097180e34043fd4d098972169a441c5b108d2032454386ab0be22a4c416860d14b629cc061857f09722fbc531896b12e2222444189531332270c4a6880b0b4e18c46844cfb8ba2215406d80e5083233ea684c099012e02543fd86a10f56197442a85d10832)))) (q (q (ReplayFast.packedGroup 6 0x233a454c9a5115124e64db893891c726dc47148cd936e2332456c9b51159228e4d688a2924326f44cd4199937a0662487c9bd121d22864e288a09227248448948b9924222e2491c96912b5125e4cb84969017268c40548c99342202a451c99d101522864cc880a9133267c40544979246125a0ccc8c9033101ce4518072912b228403940539132014a449c89300a521ee44a8052800f21ec003487990f2001a43ac875000d21ce439800697c31b2c5f044698afe11a25f5c02d17d535ae39b8d6a9a8f1aa46a34c378e5230da62ec01318b92ede0188bb6975f00cc5d74cfd870633f26e0c0131b81365e2cc8d968a031e6c2804cdf85ee337a662c6b11989376601e8dd897bf0bdc6ef49018e562402103c6c7040d0b0e04782c297b31b0c5ec4183811a060a063c021018d06fe01181be8383008c0e040eb806203aa0f9c03303e5138601a84e0897b009425e40418d8e2f7a00fc01f008115d6048857497af20a45eb4e2587362f326fac3991be9336601e8cd898c300b46304d2b8e8a34aa627c02d189d02be01c80ae89d700f427544ef807a13ba278c03d09e113b601e84ec899700b426540d38052034a06bc02901ad035601480d485af025c16b4189812a0622021c03700852f9e1378be697a700f45e940f5807203d207bc03901ed03ee01c80fa81f300e407c42138076084a106c03b0419131e01684c681b300a406c41df8056077a108c03b0421085601d8214841f00ec10744cd805a1332264c02d0991133e01684ce83bb00ac0ee41d9805607620edc02b03b5075e01581d69ac314d46b04ce1805a33824eac2f51bc5241628b862480e301c451b8a73086210cc043890505aa27543a185790ff526ae307869c920b01c42178ae7086a2cb451b8a73086210cc0438419164a0b5471b8363073e11d41cc846d16522a7c568886305b62cac2bc8e25135a24144d5834101ca2c7c33786a10d4619542f88e39103138964318b2b1c7629cc4fa89c91c4a334c3c58655164e1a844168d149c4b218c7128b2a9c771eac3d687f90f162c9a71bc2d500e210d45968a7313ea31c471b8b2910c62cac1fb8cd31c4938e653989f50e4a1c9c71888e1164538de1fa8187091138d63c588409c6715bc2b087fa9c631fd42b187fc9c5f0da45d04e2d873e37b24c4c997131138ae0e8824291f326b447c4985937a2612714c13f0905389e12982bc9c1705d41e8407194e627d46388b2900e2382a712c8450c7e2c82711c57b0d4138863c6878f00cd226e44d80729c17382c5964e1f850a099a70ec66b10b937a626d8de89b0f136c6c342a7854e0a9419f4e1b817e0fb41874e1982760c3a1d7c3af00e5385e0ce83ce912f014c4b288969c2b201436a4e1390220f42708c69b0ff9383e3fa853f0ff531c63a68c709c1b05bc2434e0b90ba19ac5904e0985b603941b4834311121752038cb2105aa218c59583f700e20fdc6698e07830e12125c4cb89000d33b667683ce9c0b02dc1874925936e2492701c3f7108137ce0d68df29c0306940d183ce9bff039454f4dfd85020f3a6fdc71f03c20d0a6fcc1ed0d6a1c1a6fbc263079d37d60e98bcc9b770bf46dd4df383c208e26f8c591102537be0c2812502f937a66f487049bdb1d2c40f4deb8d0621726f4c8050ba5379e0f080db06bd37961eb83cf02862e3a2e6c5cd068523863cf88e0924f26d44934de384060d626f0c2e3084a0ed26efc20906c137762c586451086336c229c6250522050c5e4806688a3114c040845097031b1c5c04ddb81ca17ec2e94dd988862f4a32cc6590cae019a640c6531901375e0318065082137561968329029a03525f1cbe319d700b437a4c378d5233aa4b6cc37147e25b26e9c36d18cb0b8c20d833e97f31d34636496d9b5e25b45fc8c651b9b1f345e1499b9336202a632c96d1b5e373463280869ba307ac6a0c6b11769239e01f88e699af335c281461183d618443824c379b5e25b42e3867b0b22217442c86fd186e1f34043817302ee18a431785ef0c9235026e7c747181d37366d7896d0f8a323c5fd874110b61a142ee8721117700ec45d4bcb8f9a2f2a6d7c6831779365616587cd0ff53516014802d0b813506250851c98cb05b40bb8c649a6b28fc0434cf98e8e1be264ec44d10b930062c88628978719c442c4a1b85ba0b6c57149718b1218242df496d8b8e015402b80970132016467d8d01107e210c53f877507b22f0c535896d10b2216c6bd87fb15061c943a68a5f12e2298c20882dd1b2a35f41b38a6692e3171c02c884300ee01d450d8c011a6a113c40d85df0bae0bb41ae8d45102525b63ba8a870d561f143ef8a83103e20741b18d410192296c39486db12da25c44de899711b623ec4dd8a63073a0e4452f8daf14cd2f0e2e3805910860f6441f877519f629fc6808a870d560fdc1fe8a6f14c632743ef881f103a0d8c3048d41019229cc52d86db01862f0c4ba88ff061d327667d8a7f0132025c42d8d7b0ff6111454187250e9a299c52f82db06ca35f25e1c2db05ba201c16c87ab0f8a1f2c3e68bc300b220fc67d8c9d15061dd453f81e109721ca467c87069787373c5e18039007625245154bc3810e2f0c6e64dcf945e2b8c043844d1b9b1a1442e4d7d837635f44804dcb949e021a6e4c1770bdd129e314862b094e14726e3c6a90d562d4a6d4c1430c59) (q (ReplayFast.packedGroup 6 0x3dd601a80310ba53dce113822305320b0a7b8c6b112413dbe31f86670d3d0eb61d6840b19053cb647480a11e593db61c0837916313dae5138b3c9ed3030c2d54f678e0a20142e74f65844a088c13a82c29ec707ac73b4f618d6a07943834f5f89363d7629a84c89eb7136c27f4f599e9e13fa7abc6b710e53d462698f509eab14d43164f5386fe33ca7a8c5850b9d3d3e0fb892a9e9b15fc2e74f4b86fe234c75288909e93159428e4f399e7218927a3c7890de13d1650c87709e871cec35d879b0de53d065ad86ab16993cfe17b8f3d8d96204a79dc03f0a053ce60ba862c9e6f082c3914f358282029c0694f3395d63a7459f4e1985ba3862798c791108d38661f08e189e5f13442824f2d849e0ee2795c1af0621234e16e83e111a53ca600f85049e4f10a42138b749d370b8c74d4f2594c6003c009801113393c8e0af80a102293c860b1815b02153c7e354872b0db13c7647c89108c6f18dc43d89609e3700444c84f198022268a78bc74718953c563d68b549e272ca42c585be9e2323f461481089e1f06bc5c14f0d898616ea785c8c102293c262c180bd0b513c1e5d888989e0b1aa46b54ec18f022e0a229c645107e210c2c58ec108a53c0e3558ada9e0318c41ec88428f4f210c42087a716dd3bfe25c85029dfb143449c8b749df716042c18b8881d702840754ef98d7a1bca77bc1a304c91e5e325879718193bd62bf8b3a9de72c7420d8af69de3253c68c4eef914225ac36b4eed97461b5a775c2f705f22682774c20909d23b42773c08b011e089a772c4b90e6e169c4028bee85370a6c152821e8927124c4904845908a18a41ec810f07693b8e2be88a09dc31aac59a464b8c96305a76fc5810d6e228a76ec6cb04b21db276dc57f0ba13b662bf88a29daf0b741f08ed5818a0c3a769c16f09093b46009800f00753b3e01f82249d8f1aec3c48ec69d9b1af43ca86f69d9700fc2834ec98d763b1e39d86f29d8b06ec36e4ec18816321c5e485430c5a3b042e14453908620fc22986289bbb1e5c4204da98c8a210c41f82910b1631346ee8da90f221e940338143029a18b42e18ec38ace35826d4c645108620fc148858b189a37746d4814d00ce2f243168ec1814e39226d4c2910b16191462685c30a861324033849b1b513afe3de871a9d7b0e04752c2dd1d493aee18885a5900a169436c4eb998d60c4275bc73d18393ad62c08583170d3ace0618a949d63036c5f447878f0e014c4c7419984960662757c60910393ab65408a45114d35fe0dd8cd118561b646bf83109d5702dc2e04ea983d207945bc4ea78dea1bc414781d69d4b0f7c0db830c9d470834750c01903362f8a74fc4db1b713a762128b9e9d3710941a04e998ada13aa74bc6bb0e7a1c6a74ac58d098612aa749c6bb0de13a462148427114d3a3e35589209157031c43a88aa9d1b20841ca8a9c9d170b64744c0db06b53a1e2988d1a9a6b29ec69a4e8585ba2482741c82f168d3a0641f884308161e5a73fc2f7041d39f673e838706fa2ac273ecab707022b3a73dce7b06ea0e045654e7b95620dac5594a2787b6289a73cc82f15fd39de171833e9ceb09543b74e739ca612942f54e7184c63792737c0d1080a0caa736c0e50ba939ae7358ab307162a62735c37706ea2a52734caf10eee2bb2733c175025539961c5803f044d398e5a88735159139864708067098a1bda72fc2b5057206aa72ec2631c421db272dce210ed5396604285671caf1dcc50f82649cab20ac4148b049ca700f401c85ea81f705e407d4e5190522d02160c6b10581393e041856b01ea17aa726c41d084a2b92723ce471c972d7c3bb8b509c9305d40944e4796be38fc5a84133826629fa722cdc71c871ddc36a4e41933e265c71fc6ab0da933ae0158cea9ab32d445648b591ab22bda71ec02b00520cb271dc6cb05e2204a71cc82b104e2c2a71bc58d0d92204a6efc17901ed3706362871a9afb002400582fe98bb2bb45198aca94af2a8c0728aea94a717040a785ba949f0bcc2c78812949703c41ad4a4790562bfa521c27f0ed928fe0318128947700ac0148330946f00f401d87228b97248438585cb068528660ce8a18946706ec5fa4a2f865a0cac14681d89457162c28c85130c2613242dd4a2785ba0de40dd830c944714642554a1f8ed60a143b94a198502075a508c1b917d9274e3958d7c939f1b1462e49c58b263702389c5f30e2526f60cb883e803727e400d49b793ea26da4dac9f1136926b64f489ac934b28444d249a3941a268a4d0ca151341267e504899e933b27944ce499b93ba266a4ccca051331265e5008996932327844c8496993da25a24b2c9fd12c9021e4ed808692b727644ad4037804e00da48dc01d1235010e0138042803f022c017801e810f274c04340138026021a008c011010d003e0078086803728ec00d49b7946e006a4daca33003526b6515801a934b294c00d49a3949e006a4d0ca570035267e525801a933b289c00d499b943e006a4ccca470035265e521801a9323288c00d4969945e006a4b2ca3f0035256e50c801a80fb01f400d407b80f6006a01ec03d003500ee01d801a806f00dc00d491b939e006a03fc07f003500e601c801a80a7246c02940079236001a039c96500e521e64b28878912b264444a487b932221ea43ac99110e923464c888d090e7269443948cf934a) (ReplayFast.packedGroup 6 0x1d043a68a1507b20f6c4cc8991108225a435481bb0f160bd478f8a0913d225ac3d681eb1fbd3e861bd89dc9e03253c2d74e4f85b225cc4ba8c8511fe0c3c78085ae9b530f6441dd01b10851b7617f8ffd13ea393c50084b9203236a47d0872505b200340058009104240241f489b513ba0e7c06186011322407c0dd883b1d721b72804c2ff1ffa27d47278a011b523e8416c90089c9f1d1c7d040af9c9e17a42f380af010613b2727c811001a0024727867309da02bc2f5501f897216bc4a888ff062206ec3a689e0a033182c17f4fa1981e0bfe16c800d001600244fc82ff134a36a481089f50afe407c4ce899b0bee030c7d08a012056207c25c8feb0b560fa44a889b511fe0e7c80c8310a057030c006800b00121d043a68999132206ec81483109f43002c004800d203e267481089f51336030c4fc85f705fe26942bf8da905b2203c016802b0dea1cf43a58999132200fc26d90291ea60f8c4b482f513d203946ed8fa1021140a626d803f0e4a030c2fb857f11f623d447e895703ee321461485051a0616a45ed90278ae61974318817f0d413c467888310a04b12e47f550238e8e4024500501f93ba408480f89f4a04320443068d44a03f0b644fc82ed13d203946d482ef13da40841cd89f108360d044848923110200340058009073a264417f89a5105615fc2fb880b0ba61344811881d203e280439e845f1331408e006800b001226444f48da913f2203c40d8ceb1402117c3558a05133e1c6c38f87d304194086004800b001a0bfc4d282ef13da20ac17689e913f20b6440f88210c1a27d4199901f8afe407c3a08a04a03f1aa426d901d91923a3e4918dda9b530024005800d1b52279417689e913360dcc5fc89e09b532774004800b001a0da41bd837f135a26d44f0874d18950bfe4fc82d91022017402d800d001600247c68c4d107e210c4fa877507b215fc80e881f10421c942f8899b05fe26b417682f5133a10440618da906fe27846f68cad1402266425c86a91a1936a67f584b906671d1c50042ff904217c442183d905b22044006800b00120ccc0728fff13e20dbc17f89e505de27b4747841b142a36a41a0882f0cba240c4b2890f0c52043c6f042ff86663ffc4f8836f07b2204462689f505b2003400580090602347c17f865d203d4076006800b001240744b24d1f8afe17dc0618d1f1a7140768108f8d108600240058317203a0bfc1e18811001a20fc02f862d0cd21e2c28e49538bee254a810c00900163e344218317203a0bfc006901f978e259280ec31700ba016c17a83950821406e31f8964a03306ec4c84977897206ec4bb50178c8a259280ac68112c9404e0f58990a02319fc4b2500f89b61842806c43510b9402e38580e31d514026006800b00121d043a689991e0a2642803c4bb09662e0a802c6b11b71400e2b3862ca003279417789689fff002c004840707ee0bfa7fec8110c123512747cd7d13da27a416c800d0016002451d8821080e17c44f8841b06de3a3c32e8da91ffa006a6d4c9db001a002c00480e5068224244918edb136e36a44b24ffd801a002c0048f798cf62592747c9e91afa28ec20389f106de27b420d881f10420b6442c860b0c1a27e44fa857f01ca0d0448189091246376c26d8a050e7a1f3c5008a0910623a3a6d2c6071ef11e560de8da48f271e543c980669ff7018c03087a89ff3174c6db870a9fef136c398803f0e16237e46f850488bf07ac07284db0e6200fc6ed895912ba22bc45c8881044a042c22f83449feb137426f8b78881f1034207806691e3210441f86f302a223c27f8c3ff08023fc27f9c88110153fc632c80670a8620fa7f7cda90c8a210c41f83ff0802150c0334f698afe17dc7b44fed823e18b27f5c57f0bee030c4a785aa9fd325e43834fe78bee344a7f2c3411fc72e644814fe187a20a0c1eb4fdf97e21c1a7eec29d032609327edcd8b07aa0acc70f4fd983a61bca7ebc807061928ae2c58f910c763cd43148a2b0c593f560b781889fa73e1436a4ebf8d863afa7e8c6af05be24827e7c39106b131d61878c750b513f360b880f485470d04151834289a7161426985d29f97080c1cb823e9f9302e4170830e8dd71bac37685469caf203c72b4fc78022004c01c4fc5898e1be27e1c7bd0e393f06014802d0b89277e2bc89de9f7f17ac2b58cd89f7b18142fd8b369f7718346184fb9862231ac78f4a7b898a30224fec63f14f627f27dbc0910116141a7dac64f0ca618fc53d89f5190e2c326ccc07900ee1f746cc49fd93fa32027d9c57b0d493ec616984849f5f02940694fad85a61fe27d5cc03061d3ea62fa8eda9f4f063c138824e9f4b332c0834fa3818604227d0c8b912b93e7e0c9821e9f3b16ac7cdcc8511913e661bd8cf29f2f15fc55c4f9592e217043268f93893213227c8c58b0c7616fa7c7c8431f1b18fc4fe4f8b894215942754f898caa210a7c3c37f1ae93dde63a85aa937b0eb43c889bc9d033a0432a8f769f0b2e8c44c4c8b8c0e16246458f7b0bd203c40694f83805e00cc52081bb04453e0604a809900b21a8261cc7a518713dfe77381bb14f930d625a84fe875b0eb435e8791005600b437b40fd81fa30d27bec029005a27d432785c481fb025404c80fd0d493dee3278f798b1216fa7bbce811bba10246404f6f991600244fe863f0b223dbc31481850251))) (q (q (ReplayFast.packedGroup 6 0x2084006800b00120e7c4c8905105c620741f1802d0052003400580090e8e408c3a08a01136e266451985c10d523b8c47a5011801a002c00490532022407a82bc32d08da0cba247c48f0a19407e80f885aa0ab22041a15011887a10fc8088086a0a7407c42c505186d22772747ce8f121131364b2858b189941364f082d50479412e60e8a04a0931a0442e50478e0a1c343598bb6a08710fc81b503d89b6376a81bc67710b9400605780290056400280fd021203e40c621f885ca03322844d34efd801a002c004857f1df92ed60f59019176940be0578029005640b6203832ea03717c42ff8f7ca03302bc1b18367202b38f44f2500187360cb27ffc3f1079d34662fa8d189f5314a42958d329ef3003400580090d561aa44cf87cf14090f061e082649dfb3de400d4ec184020b2415e4e0d886a38726bec1ff086e0d7a675c2610ed90eee32285c2815f02bc1dd8a1510b228ee006800b001219ac4b244f390d226921ddca3b205905be20f833e815f28ec4f8800d0016002405789a3208e05bc1b184f3147627c40b7800d0016002405789a300ba016c43489a51082410418b83bb082113ce3e687cb010e05543df8a09001a002400587c513321ac405789a30f56203c013802b0eea1f7c3f18ceb14021c9c6be8819135226bc6688bb11c822fb438381e1047a264427981bb10624002279c00d0016002405789a3101e33ac50087270d6235f440c89af17621c1c4d48705130a27644e884f30eb21d5c248829d0aa6148c77e4d7d801a002c00480af1346204401680290be217042ff89f489e700340058009015e268c4078ceb14021c9c16c889911423f4c5d889a70e0a13cc40c4a3b82de00340058009147628546be87cd0f96021c21f901510b935f6006800b0012216442d865d02f610641a4843d13d2021c4cd86831f5227e251dc00d0016002405789a3205e20446be8c4d13ea28ec006800b001202bc4d1816f05b2221c41f8843133a1dd43cd878b1ffe2804504839313221cd48254d7d801a002c00480af1346218c80d89a4947700340058009105a209c417899f134a25a43c58e0282df00340058009015e268c51d8a15205e002c006800902de26dc0168029102240c251dca3b208240f4821416f947640648248a1502de35f442d885d0f9a1f2c3f18e0d010d35f621a843b1af905be80c9049142a3b040b750358876328a760c8411ffe10ec820416f82de203c016802b0dee28048248a15206e40640058009001a28ec4ce80af1346017402d89a51d820e041b589e1135a0b5417a843b082a1202760d035001a002c00480af13460b644ec89d1004e00740158819135226bc6688c2b17620c3418781bb036a06f405e80c513c20b548228743047226640f084b90d521c2c36a84d51d8105be8248a152032002c004800d147626741ec8841134a0f8c4b484351796216c42e84830f9605bc0435049a03240d4006800b001202bc4d18a3b133a218c4d2904913224134827d01b107d4136006800b001202bc4d182d90eea1e2c504882d20961e6c500504b870206ec35586d712d625d45d188a111fe26bc18885a110314126006800b001202bc4d18863134a406481a8a3b133a203c02e802700560b54822874304721d244cc81e1140217fc25c86a9209220644d489af19a22ec436a82c10e0e1dd44cf87ab0eda380c1588264a09300340058009015e268c1c189dca08b009c0159032a06b00340058009015e268c407802700561c946758a010e6a40d280cc00d0016002405789a3147626744f8901907b20fa41ed89a512d24114823c867142940ee0bd903aa08b21043c5805d00162f2c1338caf010e112442e903b82ea0f4a80cc00d0016002405789a3147626744f8837d20322854820903b13b9410e65780871796112c6be504190b621743e687cb207f19dc043503b80160024006899d05b240ec42c8bbd0f9a021c81ec449089a35f281dc00d0016002432e86710cea19dc4fc80871a3e112c4d65039a042216281bc00d0016002405785ff13454066006800b001202bc43389a29477406450a8a3b205940c680b85c29477406450a800d0016002405789a3206228ea81ac9e120670b541215031880e40be43189a4a05b00340058009015e268c43389f0a03340643389019001a204442e88590f8a1f343e5808702ee40ae27685eea033003400580091022017c80c885d10b21f343e587bf010e14740b9862f12c940664fc901905da27a432e8fa913b940863e687cb010d3ea6006800b001202bc4d182d9102200b401480e506ee0d0448489231f5226dc4b2863b0b85407e006800b0012405280cc2ed13d20bbc4f6800d0016002420c8425142a216c42e87cd0f96405404342ff8c1630ea057c2ff0c1602ba804c71b1b371c7c3e4820c86671aa40f58e771206241c66888af12ae2ec436a82250a0e1c1c3ba82bf0ae6366a057c81d0666279417682ff102200343a080ae9ffb1ab43578b8686670bfc1998c0e9fbf18044ee46dd81862772199c6dd0665393e43e897899d3182c61846dd85fe33a417f8ffd13ea3f7c4ee8601018612e439280090016003436e89a505b2393c7bb81bb18fa27827bbc4b917de0c444028f7692fb003400580090e821d344cc897d13213f7e17f8ffd13ea12e439280090016003436e89a505b227c47d0896d2046) (ReplayFast.packedGroup 6 0x369c4fc80e5207e18344fa8c2d0972409c1a281e11cce1c82813c03f1206241c4848c6f12ae30a44918d331d96042c8138eda9a2f05fc68b503f8832328a6d3c60b147720ec4f2805f13e227a4006800b001228ec17189691ee226944328da714293dc6057802900560ff41974a3b9a8a28ea77ec8291ee135164f4805f13e2107c6a28a14947720ec4f2805f13e227a4057805d00b600a4006800b001200ac196832f147628341ce89911dfa26942098865142a2fec82f8c2d1796266450086a9176a1eac42c8f7d8cea40fa77eca3b141a400441d89e5015e00a40159061001a0024005832d13360e744c889e917f6417c6168999140207ac354833f176a241c48487ab1762248c77e8a150582267c3c5904e9dfb25b442c89f90cba3bf42fb8d38947720ec4f280af005200ac830832f00be27c44ed802d001a002c0048869134a3df48318a3b10321c943998a010a021be251dd06100be27c4004800b001a219c50a89e9134e2dfc1a080db1476266c072801b0ce232bc832c4ed0bd928ee51d8c8ea0c7180c4ee50619076279405783631c79417e3a3881ca0bb1d0c38e503784c20f5a808c893119e070241dc83b13b93fa646a81f29fbf0aec22b4d4580be27c44f480af00b6003400580090832106c42e885b12d219d433b866b1a893e3e318869e9edf21944d24f0f836e3c3a76ac3e71da9399e2758e098cea21626dec65f09ae173a4b0c9a703ee26bc4ab84db1a0613fc32e85730d3918e643d89610c7120ee02f800d0016002441d89a3060227c402e805b001a002c004886710d228544d28f8f0822369e6578bcb010e112481b4d459cce021c15a83d6937b18246a2483b93d20b6c02f89f106ca20ec4fc80e5137a400469d89bd00be27c47c68d629a7715fc2fb80c31a7526f64f4883b13f2039416d805f13e20d94006800b001226941f489bd0be218344fa80c30afe34ee7f5830f11ea23f40fb8c291a7526f602f89f10012002c00689a507d227a441d89f905b60d9401489bd0c62253c502ca05136d344e3a683a0929f030c2fb894f1a2526f602f89f107d227a441d89f901ca0b6c1b2802d005217144fa80c30bee347c187865d11fa30a4083817f0d3d20ee3058d4513ea20ec31880c313d20b6c02f89f106ca0c046b1830f137a2804410881d0e960e826b1c00d001600241ec83e9108626924dec60b1a8a27d441d86310602003400580091ac626f44d24d6391f62e8c02f800d00160024410881d07421c943a289990d5212e46b1483b8012002c006883b134a182c4de4ca98c0236f24dec05f13e20fa44f482db06ca408c40e483b8c1627a416d805f13e20d94180800d001600248008821103a030c1d087250e961d1450089990972180435485af129a25445d188ff0daa0c3c3ba8da680bf00340058009137a017c4d283f71075017e0058009001a3dbc506805f136e00a4006800b00121834502cf9112c9017e7ef800b0012003401589bd1ede2834712899d20222854413883313d20b6c5028a0113360da40618e090cba3fa43a5873d1322266401f81eb20b6036c072801b0c16016c006805f0bd217b465484ed0abe1a7282dc1091a9e0d0a7f4c59d005a00340058009005630745f18c0f13321a9c35e89f91c5a28242bf89910f5a248461681eb1fd13826016800d001600240158e2d13221d1c60e8c0f133227e40f584db1c1141462b285ee940b002c004800d005626f47b78a0d1c4a26744f482db140a25d447f905b13220d9c0dd86dd062128164ee89e900160024006802b137a3dbc5068e25133a0b6c8088a1506d2030c8288a0520ba26447bbc1bb0e6e3dda82ec39f0e8a4112828d05113c2416e1cf90598e9a4112828c6a901860da416d81bb03d61cac18888fb11ea2ec45bf8707109e0cfa826c7b31135412e016802b0e4a1cbc8254f6fa02228544318f6ea02710b407083409fcb00b401587490df13dbe4de800d001600244d283f71f1d1b46464880b1242321447f89a90b560c4436888189b53162c2e149198186180c4ec801d19fa16ac09e852d07df0fbc43d8918937b27a480889ed1fca26f46d44e87910226cc40c4da993ba00340058009134a36a4626c9b70c9e31326d4ca150012002c00689a513460ddc817899d084a0b8c016802b0c06030c6d4833f1d0e28043cd8ec90df226643a490129b5300340058009120630ac6d4830e9d0f009c01581e11d0e0c4461589a910321c9439a904c9d0f07844ec89d1004e0034005801d001200ac0c681bd0376278416a823d0e4a1d0c40c8999135212e43548cd118de30ac2d585af0daa3b5c75a8e869a8b16246a249bd93d2404450a8009001600347f289a500160024006902f133a27b4417842505c641448008f6f137a182c4fc899b12ca039406188b706820f647f149bd80160024006902f133a4004828899b018626f445088f5061e0f647c749bd801600240069059133e26f450086a917f6281282cc6ab0d6228046138a04a0a7003400580090c1627e4812899a9edf4004006800b001215fc00d89650c16199c7b75001801a002c00489b70c1a3df27f2c9ed202227a47f289e520a640045065053a022218c50a4fe5942a003400580091fca407e43189a29fcb41441f18a15084a0b8c006800b0012407c305860d13f227d44cd80e501863f9280fca15105e)) (q (ReplayFast.packedGroup 6 0x17602f8029872e0eaa013c00d001600244d2802713e221a450680290c1a01744fa4029801600240068029140a0176006800b0012017c4d2802713e221a4506805d072e26441c8899d13360d8c00e8003005a28042bf802a80bb0024005800d004e27c4616899d1f42002c004800d134a009c4f88869141a30b44ce8865142a38f44f682dd07d2363c4fa802d1402408c8298824804f0024005800d134a0074001802d1402017c0138a1510c628347dd839520b227d46168991133615fc4ce805b86fe00ae0618c78804f017c21d8009001600344d28003005a28044ed899d004e268c01583630726264439a81bb103226a46158bf512d22f2c7be885c8057017c21d801d0b8e02bc02e805b00120d6c71e8415090605ac07b4027803a171c02f80af072a312c82c83591eee0d6a00ec00d0016002400d8003005a280402f8027001a002c004802b003a26d44cd86dd13c20e4c16a9059208a08e44d187250e8607fc4cc86a91232021c337897d083210bc21d89ed142a20bc43189a5205e322c4ce89f50706206416e89a912423344487857d1a223e344b28775108925f6005800d001200744da805f0dba27841c98919004e00ac16a823903fe41644d1897d134a218c50a90211b4d25f6005800d001200744da805f0dba27841c982d5090e05fc057835b01b6009c015823903fe2464043866f20b2268c82287251336000c8178c8b133a27d41c1881901863e9248cc05f015e10e4079835a8dbb0034004800b003a26d44cd8003005a280410b86dd13461cd41c5897d142a218c48c89a51032181c81789a913ea267466880c31ee125f6005800d001200744da805f0ce210ec4be8fe52042217a48cc00d0012002c4da899b071600b45008735000600a443189a5103240bc7bd89a9133a27d46688c6f185606ec0618311062a201c40482dd0dae09f448c497d80160034004801d136a017c3388d9e8dbb0034004800b00be00744da899b0006182c1ca82ff104a26741bf8a3a803b017c0168a01001a002c004801d134a21a44328a0d142a26f4305867113ea041437e899d14120fa435589d913220de436e897c93b3017c1cb89d18e9a20924bec003005a280463c88091ad5007602f802d1402003400580091336274450a8867141a182c8008105104220744ce84b906c60e5c061897d132206ec00e49d1998e32bc771400393ba000c30089f48007000c50689bd0bf627e2001c009001600347e089a500be17f44348863003626d40018a14803b00b450089d913a200744b98975190a23fc18883152072202417082df07ce358c31890070b593f062f8864f1f8141a636187d319d5419e3e7885aa0c700fc7658e410a0541860b880f6a09f1f84350504b8e86337263cc737097231e47b8503987ca06f418a501b8e56136c25c8f3aa02b0f6c16e89d29fcb017c057800b010203cc4f24fcb87da02fc18a4fb58556121a7bbc00b001203dc0408741041d28ee0168a01001600240068c2d133a017c4cd8fbb13ea12e40618f7712e625d464288ff0b5e16ac318857d101215fc1888965003606ec333860b13c2179c34e8a3b1ef3157c2764f77801a00240058c2d133a017c7dd89f5005a280425c897c9ee306ec7bb880717dd1ab625886ad0db13b8e771805e9d6f15e43f94e3d80be02bc222885b06b2217415c8f7c985b02bc71e4a3b80be009c01589e98e8a3f2a41dc57f124114062bf85d289e718942b7876a805b00b40158a3b001a002c0048c2d134613cc4d28869136a140402f8863142a10ec4f444f3801a002c0048c2d134600ac279879b13223b24825883f1082406c75b883b13693ade02f88671d6d3b8e225844d010d20ee1ec800d0012002c4c8883b08b6276c1fb899d13da266c40c82dd135230ac7a98fb482070434282817f020530b6616805f005a0034005800900563c5c67c874713e21e6c40f89a5072e219475bca1513d2112c2268f7d2071351615b820e985b00b40158eb6976b017c057802900560e4419649e980be02bc005885b10ba40843e6817913cb083c1b049db80be02bc014802b071a0cb241dc0af06c60e0480a450180be0e4c3a4904489e71e6c7f24195832a0634186405f815e276c014800d00160024015805f13e220ec4f28c2d13463b8c500832f13d227847f2850109e528ee39d8c1c93d300340058009185a268c41d89e51dc628048258d451476017c4f889e9005a00ac4348867134a28547b8879b13da1bdc764883f05c61a9c4cc868910b21eac5da4ee393ba27a441d89e50012002c0068c2d1346017c4f88869134a3dc44f682e310ce28546a28a3b0be241843998819134e2dfc1a080db01ca006c3388c8f10b232bc3df8f7909da28242f788311dc540fe44485d29ccf0b9c2c189209c8315342ba4da79efa217a616c00d0012002c41d89e5015e00a4015832d13360e744c8832f20c2017c4f889e913b6399c50a841f207e26941fe89ed05c6369c4fc80e50682240c800896519a230b431f883f0eea14043c5879b0972390281fc05f10ca27c2733c00d0012002c51d8e670c16006a733c00d0012002c733899910762794057802900560cb44cd839d132228ec2f8906100be27c44f4860d13ea15fc22f4e67801a0024005883b13ca02bc014802b065a266c1ce89911476206c2f8906113d200b460e87c51402) (ReplayFast.packedGroup 6 0x2a2c54980c914c6101c69040c980aa2a2c6948cf510860f645498d2f01fa03241fb8d20819317c453f8733103226a46158a6b13761e2c06440578e7e2db202acd2f0eea026404a8d290d42197407e860b0c1a3664498884300aa350c5418cfb14fe1ca402b405587b2296c5398a7700aa01dc03a8079100e340453f8791150e1ac4541873d103e0d8c18b8f251fd6347c2568a67183a34ac02a8ea7172a36ac5df431786420c5c37a8be3093a204a680c6ab1a022a1a6ccc0fd0c1a29cc3058a7714b634bc04c80951a521a8432e8cfb0f1611a2441c37f1fd511a653f84b915261dd404c8097150e0324441882d0d561b6c392872912d61fec5418c5f03ee11a26c4c32d014a2e426bdc4a509d9348e09383d49a2f1ddc36b4d0b8cce34d2603c5f91d3d27762bf8e9e91ef127c26648dd824e18b2436c65d03ee340a38bc49f0991015602a88f7151e23745458197043b1e2c41f413386ce274a02bc5f10c1a3e04539857f09b61c5a02ac8f7151e23745458197107e203467d80551526015c3ef881d0266087453980930b8508766a18a8312da29dc67d821d14fd015e02b80fc8e2f12e42e786d519a22552049c49f13b9015e46e8a8b11ee2a3c02a8a9312da29dc04b80990ff61c9467d8c0714fd015647b8a8f11ba2a2c67d8a7f109601543638bfb1af61c5c02b8a5f0e6e220c6858a7680af015c5fc81dd0125015647b8a8f11ba2a2c6d98a87105a212c67d8a7f032e20fc3ba8843101a1a9c04c809700ee01d402a8079150622143ee87fb0e9a297c6858a7710da25e4668898512021d5c531850907fa04a468b4d0b8c1603f246ec8f7151e342c46e86bb0d7a366246ecd0b1526219c53780fd11ee2a3c03b807500f229fc6948843107e221c1ec83f70eea1e2c7928a6b0192348c35388dc9a4725d447f8d231375342e47b8a8f19eb01dc03a80791a52276a5cecbbb1a2123de67a86fb173a23dc6858a9299eb2a0c47b8a931b122a2c4348a6f1f0233d452d4f8194ee19c47c04cf581fa17c467a50539242240c5d04cf599ea1a9c39684db103226bc4d38bb103ee1c143d5885910b6197421d8e6d14cd362647b8a9300ee01d403c819713b533fe4aa8d3891ef20cc3538099012e025403b807500f2209c4318865151629bc0cb80fd0d4218342f8860b0cba29cc53b8a5b0afe414c7928cff1506136c43f82db1b1223da67fc6c30d7633fa6c4c2db05ba362453350538afe0e6c5fc881f14be1d1c3a08a7f1506340c7a7901a99ff1d0467f50459c020832795c2df1e554106217903902822dea81cc38d065540be16a87f499cb1cdc0dd8ce5144d3d765b88f5ca0472b8c585890b160935161ae8d4506b5408600b80d4a02f098c3b85001865a0ca40a69000a0170fe41fd8066a0070bc4360832d06521bcc37a814d0a8640061488066971b1b2c3af828f171a2f3a7f8c2fb05fa26b27f7cbf103ee3d9c2e785d50f6e20142c2858720153d9e5f881f71ecd3f962fd8e9e9f8316247e04fc78d821bda7e0c6090b753e962cc859713593e862a2815100cd3e363e3866f0ae13df67b1865517ca2dbc7bbc3ff10813d8e421883f08022dba774c96f11f23f5c36c4ee384921d72768c7431d03080438e4d5f8f02357a739c2d3090139c63ed843d10b539865338011001e004c4d64e5d85aa1ff272dc63b1b49394e71e8b1b10ce2d9271ec86310d22c72710c2f30d860bc451b82ed05de395c250871b0e461d0c106498f80a6263c3c24de58b16400c66d40b18162377a4cdca5b0022004c007899a9bbb0b6c1b2833e9bab20441ac835d02ee03da055c0ab01ad369e0a680d29b3f358c19f834103d603945534d6396663d8c57e4d178c5a34d2669c32d01562e42049c097012608f440d82388007000c7f74ccd80063fc2207c003081d327e0018fc69873000c61c479380061e4a645c0031bb923c600188f08f4f000c3d3479780061e5a606c0031819321e0018ee89907000c76844538006114a640c0031cc1318e0018e5c989b000c738407d800601f2616c0031cb501ee001807a8073000c01c407f800601fa01dc0030075306e0018e52807b000c01e4a37800628da60cc0031ce51966001865891c3000c4704be5800632025e7c0031bc92ed60018e209723000c6ea4b8f800633325c1c00318c52dbe0018cd29477000c64f4a1580063062506c003190528260018c86940b000c60d4a0180062dba4fcc003179d27d60018be480cf000c03349f180062e3a4f6c0031721276e69a89318132025449849d982a205141e9431da02e210c408901713b2276c4ee85c3029a0c7406949e18992170a4eec5430991276e3cd89d9a02e20fa1e0c283078127560a18128937b193c41f497d8502099248cc147090921160a2812a8dbb0cac197839d03b10eae0018e808537062435040af8ba6155c2e8408783d20a6c383405d8ba2345c083402d837206c45c14027872610bc4ea401d800600ec01c82d905b60b744d6894912d100360da82df0621002e1c9835e801303940834003804e00340058009189a0034005800900ba268c00189f110ce28546578ee32081000e006800b001201744d1802d14021ccc00e84b90afe009c001902f133a266c1c180c3103224342d5405d93ba002c004800d176a26740168a01003a15fc00180c300ba264402fc37f18f1))))) (q (q (q (ReplayFast.packedGroup 6 0x21161ea83cf02e6211288dc727037a2fb413e830ca2330154641800f0026004401e8720a22f1aa439386d4a22b0154323864300cd444e2fc8da09a2f1aac68b5111851a0772887c1430255443635f86c11345442e02a840f10820a3c1974f1980aa004c78c4dcb80aa19fc3408dcaa213216c8378360a20f150c2a285c2a00301540e98fd90dea150c80051058bca03ea881cbf116fe43944038342a20301543388cc710b211245e985e70bda165407a500b80aa402a87fc291051e0cc278dc05500263c6a838c05506ba1c7c838871ca1fb15a42c8862f18a61894705c1452109364648a85e90b12165406a4915814a03d222ec17b1c1509de6c88f1e82c70d9c0f5872b0d5206ec36c896b12ea2fc45bf823111fe276c385833f0686021c10f830d062215640b1827708ba04e444d89149eb33d642e950fb80aa19343288066a1f30be400a8bff0722029451750f78c8618b287acb47104e2d12879c7710ed60ad413250f180aa0044007801312d143be3b5876f0d9643b61598264a1d72c5c4338b5aa1d3394c5b050e795f2219c58343ab80aa218c1d58adea1cb07ac398870a93a30e7c4e84db79b6e1752871c5650942146a870c0550a26019c32081190c51437e0788360a1bb071c72f50db85fa0bec4ce50d98102021427590d7802e03da842c17121093e3627485791f1943564318adea1a71cec38e50d18bfe1ccc25c84fea19f047c1ea50cd8f5a2b6a865c37715954326226844b1e49431e0f581ed037d43163558b72a18710fc21e8f24a1830b4c2444be580aa1fd43f982d30af62f94504884881df03bc03d50bf82ee02d285ec7750ae61fca230c42505c6118285dc42505c60d1a85cc1850d3d42de4328ae0a16b1fd413f82d6a16701543498187176a1fe2858c1ff194d42be0fe823ea15b182c2f350ab90ca2b3a848c4b9212142a6105871ca14f24844e38854a14b14245eb50a38ad622ea850c4db0f5a351a5c6c0550a32144c08f812700ce2e3403e509f897217cc2bf86a91a0642644aa4e438d56390a84ec5170a3213aa84dc4b90be615fc35484db0e5242644aa89791a062134382509999a231bc36a88350b4d425e3bb8d46a12b12e4849c4db21231ca46a34c378afe17cc61b508f959a0b8c565508d8a6e14726b2c3651ac9422e58081bb1569317662e8ab2a11305dc22750878c5e18940a28128a10b02b4094508380aa21748388858993f01540078c9ea10307fc1ac507f829a105a83ec39720f70f5c0d1820ea0f31a0c83bc7d510b141d63eb885a80bb0b6c2bf80e5018617dc1b48ba1120624246378c29124616a4318805c9fc73f8c5d0507380aa0044009800f134941c60bb8bd2a0df0ae4641506d81e617a2641c0551905406e3bb87bf1669117e2fd845e92631624498431786de0c5a68fc2db1a3d39163a88e448f2b1dec3ca4a4b85f2292a80bc0550282019a7b8c7371ee100b6011802c88bf0db422f4ff5806a3fd2754c0331d51301e3968c069fef17dc80d4ead8bf63fda68fc3691a3d280e5018eaca02b0de480a4a7b8f3a29ea508c72b142139662b78e589ccb1ce4732486b8d6221aa60cc80d18313b463e48ed09bc320bc6f04f7b8d96405a6bec3931af93bde3038f7a81d7057c0754e958d7e3a521e0c2b11ded01de2b2807681271b9404941a983520f024bec19d12f93f360568fcca0d70154008800f00262662830c0550022003c00989b4a0b302b48304a3780aa003c0098011146d22ee02a88ba9907004464148b9917225427e7c3f710853e060d684ad0df13ca64d48c2b13753a7e17183429cff109473b4e2f802a07345c84d8586ca361270ac2fb102536ce05c83108bb3176440e4dab83361c7a6ccc19b1a89363600a80d2917b00fc45e8d749b130bb45c88d89002a35126a5c0170251350e0618369061d34be3a38c109a57107c6ee4d29a0aa2602690c1a50429343e0ce81d89a0f02dc1984d0184c61db2629c59118a52e566378cd1172933ee0fd835890e3106c4384cf58e9a2072667c43510b52e9e00a819b17212e5670a85a695270e4440f4a8f85b60d0a545c6af031a1b5a541c01909d529fe1a18ccf044529ce16d8e2e94df16fc533cc3b01a5297e00b80d294b730c407a4a1798560c524edc6a90e0d11a61768fce832f16442d840fd8336076203cc2430482066c0ee4077894213b203ac8891cd9016600a812880ab065c02c8a7300aa2a3c03b807500f203f43068a8b10c6276c549419780b23634539409982c6174204bc633096a169a04ac35b1cfe0d7a044c88b1e5101662ce80590b8e03f430780fd00b215fc52d85f700aa2a3c04c8097012a01dc03c81970d4219746838a9310ca29bc04487fd0ff61dd42348a830fba340c3c4895514fe334435487291a1d11a604b80990ff61ff42bf85f700ee01d403c87bd08d23c5c716881f14ce297c1b1839b01ca34e401f8f2512ba030c45c810893af1cf440f40898e4a016452d85f7142e02244eb87470e9a1d0453f8a5f1506406c26d8fef12552db62cb881292cf0dbc06183e905b63f8c18b466588c6259c3324a8781c619842e84a778726378a535c599174d298e0e6832e80b3016453b8099012a352a498c8110b2a0e2606a832e862f107c5d040c98a32189202ac055151603241c48a5a819303243cd8d2e819334a467a884300aa) (q (ReplayFast.packedGroup 6 0x2c2c4188b5ea40348043164bad814e2eb290ac9131015395672a8b0910622d72909c5970b3201f2908cb51165a2d6484f8b3aa41f17fc593520d9c8e2d92900c4cb099e005c51f51fd8a76133a8f6c2ad0576450c29d87f8a38f018c03284128e2b1c548e39207002247b490086c10dda47f2900c715238e481c00882ad05760064900520b83920a4a900c7f90a7613228f6c715238e481c00882b30576162c8f686c10eda48046b0862500220aec15692098d1e1fe22eec5dd09d5481e0bd817319b548161a88820a407061c03352018b1600542df8bad233947fe15682bb0ff147b68f686cb23e947b604091c7003200548ce812900c613228e3c715003247b48e386c10dda47f4008812502f618ac6b08513098d47f617d82b723f709740d551f9888e112400851f396ca2d445968e4b1a1920a641491f2a3db1c548f651f79c7220bc58451f585760acc3b651f3a3ae2d928d5d1ab165947b600c84cb098e1b0437680630a6a47b48f7c17b02e618aa8f6c015002222ec09482b30c5a20440d551cb889a112c0084bad828204a238ac715175a472c8f791ec84d3018413451ef8b16020c04284590d8247ba8f8c5690ff147be17b8812a3db020c38a91cb003200542648063025237928f5cb3b0da62d625d6d1cb0b1619fc5d6493385ba24ca8e5c0192396143c26351e98d621c1a8f3c5910bcd472e38a8669239547968a191e3871a0ca28f0cafd0afe2bea8e5c083003200545dfcbbf0c55189e00c80150b22189c5dfc12900c6131a38ac2fb0e2a162c5df87150032132429a91caa2072b245af8b6516a22cec5ac8af7155e136c72281eb01ca0dcc881896aa3bf25bc4bd91db23bb47348ec51db96962cc45a484db10d5476636c8e4515b606ec56151d7904e20b45ae51d588e61fe28e9cfad1be1449e5dd8e469e2b3c545ad50e996961eb45a4471580321c543a384ca8e2b19a48e387150032131c29a873b0e921bb436082fb010a449c31583cb0356084c2178df1a33643a238ac67f0f9637c438a51d196b639145a64163969e29445468b57158e2bd456f82db02c5473e3638812a00b1eb480251cd9b8e2d2c3588b489053209c4148b5e9be31b0417d8df0a397162c8e4c6690c492eb65d68624a38f00642655127a38e143c89351c78c560efc42351c58b16204a38ac6ed0d820bec00c84c70a6a14ec3158571079613bc38a81aaa387162c26551c18a76131a8dfc36306d60d7473051bd8a4a18da8ddcbaf067d46e6177876d0f1a2ed4867d00b219d46de15b8456a36b1aac7e951b389b615fc27f83b1119146c60318065082946be0dd8379044546b617e83d6a35717d43338b3aa3530d8c40c8603155d03262cb80c89f1326144bc4a0d9f1228328d3c3830615469640686bb0bd617a42b58d7aa34707a43d88706a2e300448b851a1859210dc243519f85aa1d0c120519d8b1637946b0862ca33738f48cccb1910ca2d8a8cbcd33165d4656382919398b620628c8c2eb1141463e40982f105e600f28c6c80f0659462e0e38be2a313073c19851878d761cfc38e518580760d828c1c7cd10b546060218238a2ff112c2268012a2fb170452980d2a0bb1f1482e517b89ce00f28b9d16f22e5015e35d8056a2d313a421c843722d145e62738722a2ef10bc1e84a7784060e4c3a18a76a2eb28244244a77a0e229da8b9c17b0ade0aec8b8c00f002626828b7c56f02f60aec008516d81e216542f7516b887222ec176838d086e327c1ae51698022456a8b3c7d30fa2327a8b2c7c70f92327a8b1c7fb0fe60a2c16b51618c0e2cb28afc7c510bd4576176838f1bc5456e27384e9001e00f28acc1490311455e009800f0022006a8aac86916ad454e1058c870bdd39060a780d48a0f140c7208506a2a30bb41c79080a29f019c26285baa29b1b1c3628038a2972e4406a806103b1332e6658108a1c3157c27546ff8cda4382150c2a103261bfc0f9514985e60bc44d0504d8afe21fa7d4c7b5209930d67d48c349cbb1d0c72e51478f5a1ac4603514584060d728a1c4050806019a89fd13f0c5145062c58cdb227f189408f851300cd44f62cb8599133144ee3048c729fab1a947ea869ca27320c457f5133971e44cc420883f0cae103a89bc39b1b1d44d6421883f22671e842075131944e1aa43804e998e3a3a6438f512f839a1bda12fc25f00211f6e3ed885aa25b16242c58b2ea2570fd41f98066a2530b6c77e5127908e449620083ff00cd448e26d887ea2430d8c1968e7aa23f1f043e1800ea23b447455f872f16914476393873515813e865a78735158d015602a8fa09efb01547be4f6380aa3d8a801c0552005000e02a8002999b0154666440f80aa103a61cc05518711e4e02a87929917015464543ad80aa0eb2478c05511e11e9e02a87a68f2f01543cb4c0d80aa3032643c055190d114e02a8452990301546404c6380aa318a626c055189930b602a8c2c80230154008400f80aa003a009c0550025196602a865891c301544704dd980aa37625e7c055179d2ed602a8bb499e3015467849cf80aa273a5c7c055171d2e0e02a8b8296df01545b74a3b80aa28ea50ac0551429283602a8a0c941301545044a0580aa2812500c05514012fae02a8bea93f301544fc49f580aa27d2021c05500852f4e02a8bd280cf015403349f180aa27c24f6c05513d9) (ReplayFast.packedGroup 6 0x396679883ff08020ef403385350ee1187672c817b01662efc37091f50c3a1c547aec747243518765df86e111ee02cc72c88571f561db430e83c7009d396647b80b324ee39627aad00b065d2efe47b8f5d0b162efc42383ff08020efc7aa8066977f489c7ae88f72446489405987150e4a481c5df865d0b1610647af8fab0c5a1eac2b791730796004c83988270ee2486c35386c320d621544e4897b0226495c8ab52278cd6488a912c8f701660aec7af8faaa44748cc7aec8f701661c5467091ef11ba39647ae8fab0ade48927d5c76b0ede20341e5862c9ebb0aec5b8807c9cb31894315880d07961dc247bc83f11ee39642618715240e02cc37091f51eba3eac72c9207016623dc3708715098619ac7aed1f519b624140948061028643b4423876d134a1efc4d088630e8e268a72cc0b311ee1b848fa87151eba05ec72c801314dd3d7605988f70dc21c540648a6e920b1664482800e96d705cc03d85990c5129be93b8b6b098d23de41f8715016623dc9198a6f0e2a02cc47b92071eba3eae22c84551f76486a7aec715016623dc335923294df02cc15d8f5d14dd28fe16e8faa91ef33848f78a6f147e48843128e590ade23dc03290ee947f338451f80130c5a13344068b6b80ca43ca537c2bb1cea43ba059c83f14de1d1c38a8a6f0dda02cc911925d16d6486c5359227247f29ac9334b6b886a2daa911c08505660ab49098d6111ba18b403e83bf023e13049364bbf801e159c46ec59911b92dae92e844716d619fc6e5906110d241ca5b5c44724ba29ac92a922320c241cc4348f18816720fc537874714de02cc262858b09862efc5b5925d0dda1c5425687250e921cec934845905760ab403e923f0cba360433392090ff216fc2b98693016e498c1d2848907b2491c60fcb3b0bf2307a6c0d14305e6360291fd25d247e1162934cbbf16d6497438a8437243649a2939cfad00cd49a653780b30b1649ca473cb5b16aa2b1459b8aab0d621eb426d88e6983f2d8c5648ae116b22cec55784db234e00fc60f522d95862d4c59a9269155102ce53787470165487e5ae8af516ae242c56351a986ce184280fcfcd0bdd02ce5df901f24ba116415682bb14de1c5425680b32352197472a87250e76199c3fc857323aa47b45948b370be6487a8f6c86324fa2d728ead279245946a638a8a6f177e407c059873b0cba2efc92e901f08b202146b0871524260aec5b58a6f0dda12b4392874923da49d48ea85730d1e199c93191a916ba2d9493ecb2b16722d5c93dc57f228d498e5ad8b55158a2bcc59b8aab0d62498a8d4c863165a2d6459d92790afe25848d4527586622eb431640b3a4ba116490980b2a43f2ca45838b5b16aa2cdc90f8adca45b2c2c5af8b2d15c22d6459d921f85ba1ac48d950239606408c55a501f94de1d1c5378b6b177e407c38a86670cba10dc3a4873b041e487c2be85970b3244f400d89a11346451c4cf521fa4ee10dc92e921f05f218b40948063245a131a90fc4370cd2004c8e0921ea03f2efc38a92750b2e166480f5279a4d62cb293bc5350936131a271c5e909c6479a93aca6f24e71c54059c6e10165499e92a8624977f29bc38a8bbf0b1629bc370871524cd2efe92e86e1177e499a6b1cae91ac62aea938d143065d2efe2cb859924aa19ac5df4b6b907e2daa937cb0715ba0b741da526d8526019a5b5ca6f0e8e2daa935c5f316752dae5b58df0a4d3136c79d4b6b94de1b8438a8b6b0b16499e33580b296d719ac5b55265a3c22be457e8ae316062ad492fc45f153549760418d6123dd48ae16e83db07692dae38a8b6b2456165c2cc921300f6113a915c6290c4a05cc6b09229810a113a5b5ca6f0dc21c5422680b30b2e166492a8bbe8167204c314862501664952537c71516d6162c903922b233a049c1df811f108e4954312925d086210d4914860d14dd48a6334922922e149765b5858b24561c548ce812724aa18941df88470792481c92e925f08ae01f424f91c4a4c707ac75652618f5a215292fc58b0cd6189292ec441088a19a492dd17120e649664329060a4af182460d52559ac2126c03f522b907e48aa929c2ed0659422e8458acca483181c925523792de25ec36a91daa46b162c91a862aa19b433456c522b96d6481c91b922b24821162924cb4d16b62d8459b8b5521431ddc850524790c62c245ae8af515be2ce45ab82e306d61eb42fc84db248e0c3a6b8cb5d15ea2b7c59c8b57155a1eb45398d7110a948d65d685bea457492491b8b6b240e10dc7dd922b246949465a88b651676392c5ac924f89b6351a926c38d145d492e2f48c73193e138e07884e3007949265b59207246e1154920d241055a0aec2c592090b7e2eb48ce52479ece23d2922cb1310ca2d42921cb170f5a2c52920cb6b247f162c0428d610c4948f624c84eaa47702b407b51d190c6474291ccb5d0f5a2d5a91bc66b246b2dac919c58b1ebe1892918c1db052548be2bf8db8a45b19a40094b6b96d633848f784cb0b2e4724009522b8cd245c40079229a0e6218c78c52278b2e407e4d2901f1341489600984ca96d70aec156922496cf2d9c579836516312d9e5b38b6aa44b47f43fc52238cfe1894910c5970b3201fa51fc013001e28fc266521f993e1f748ea835ca43b136c826521b8cd2004c0079219a2e2407c8395217a42e20bc4168b04a42f))) (q (q (ReplayFast.packedGroup 6 0x1c4439d87492546189c60f8c4f160e2d6c5628b5516522bcc59b82e312161ac42bf8f06989f131c29d91ed0cba26aa60fcb0b16be2d645648af714de0b8c0f586b126022262313c7110e761d2497f82550166307c91a8667098e018c93b85910c4e18ac8428dc30bde0d842768085041d307e951871104aa313c262873b0e921bb4256872524fa307c5b188e7232b3ef45554c1f983e218c5ab8b39158e2b7c5ae87ad0d6217e41c084db23294ae67de92b8989f1c44263853b24ee4a8c39d874925fe095472a86ed0dc202cc6278d09135619748f68b0716b62d545948b3715ba0b74988c6b1261f15fc986c5f3224534265858b6316be2d945ac8ac924f229bc57082dd07023bf46844c4f989e2eb431586691be20bb41c6930b059a1fe48378e5f25aa0d7a985cc83193e0d7a627c2ed0c1e313a984c5e9260f15ac276492992523b2a91ac6670c0e48d46b0856518e54c162cc92daa60702b401c52ff84aa020c6b0930325fd3bce7798b0aa607162c79c5301976247aa97fc0831ac2131c29d92fa988f16446234ef582f23bd2959c9af155e255c7654ef582e218aa537cef51659095638886e114de131495186ed01664bfc2c584f31be248643b692bd04aa336c9598fad05060b4c96cc69309094ace13292b3059a48242df52198f86447c90c4255a5b2320412a9294a5ff1c4453784c525fb19b466d8edd02d21f943504a6f8e221b8493b84c714de1dac3b8853b0f82097c97dc66d0c5605a435044f38a2e13ca97cc25525ef0b1414952f595c20df458e52f385da0e3c19442c98726003c0ff82c92301472628b91c8a5e32ccc69c8aa6a5b720441b08c8325b600ea977d263166e2ca42fb8aaaa4c7498c58f85fd153d093e1db83b5053e093a976c76704b218ac08c8066a58320ac96052eb81662172430c66b10c14ba61f48af8a5cf1efc42f4f0b90f63c2a619cc3313c54b967b389a69c53050c71452e3935e4b865d890e4a5bf136c87252dd9a062bba7adcf5b15dd4b6e408820506c124660a68918a5b3018408e807d04c94b4e9698ae6a5af0b8c57952d5814a00e2969c41b16194b461cc832ca59f1dac15a8770a59b0dac1c18a98a5972ce45958adf0e122ab2964c12300f521864308d5b0c494b1e0e78328a58b199c63952c38afe3f4a955d233233a2df42df4d5b8ad23582627c32d065e471c23d86a48e231c446ad8c4f04394a4e57c841f15c5356e8e184cd1ab63d7c79c4d5ba5561c446ad929305aa018c29a84cb255218b494f8e490b7e447c90452c187c60eda90cc0112431356e6ad8710a57f17ac0528c1aa57b1b2c12f876ca56f1b2c12c87709dbb04640918edd00cd4ace0338265019a01f294fc62516fa18b26adcf5f0e9e1ef46ad4edd9dba01ea948cb391a062d5a847ca1b211d1c468e18710a4db10945734b7d82ea2eb2388d29f16f908b6388874f071e49b4116835e8e23204c388836096fb4a8c95486670cd219b4266865d242e02cc25687250992018c29d92b3256e1d0c8e692911be20b543fc87ab2576218c8e88b55166e2df44b552bb96ae2ce495781131adb35b442a52b98bf22a82948d25122e21eac94852b78cd219b43a78df125364ad6008921aa5371f2494d52b38cd2358433692b30e9e18b484292951afa37c2959c62d210a370c94a820b06c14abe584842515e9390e95784251c854ac65848b5716c22bd459c8aad05c61094089837717662e82735cb0916c22bd459c8aad05c610947358e87174130965b18af7241a2abc5d183771849390e7218b00a55f4abc5764e439c862c12957caf11cd238fa956cb01083a2c4a955d2a31be14aa67af84c90a821892953cb09083a2c6a952cb05083a2c5a951c0b31c394a860dd8adea53f20fc627c645189d4a763e6929b859a1fe294ac00f02514a4616587f8a50f106c58952678cd215c28d4c2db235113362a0863b0999493617792909f571d1c2644f3185660ab414940b39e621bb47d592670b2e49347ae8499093602cc2a0864100ce4a1c2cb862f07960efc14987f12529493624f849b0b2e1dc48fa8b71079618bc0bd924ca533096c3b84f779eee280294bcb2d1676498c92e5295852647fc3f3857100254a4e3a484c89ebb05ec7ae4ee19dc22cc2948c2fb03b53d561778f54a51f0e94244528d87fe1e9a945c63b18c10f1e2cb80170a320f1a944cac915c23d4c5574faba4ce3eac059817b250f19a434591ff00254a163208066a5072cac2bf8b389f5702cc93380170b2e3eaa940c5f31a6549fe5948b370be62ca45838b5b166e2d5456e857f1a661ac416e8f9a947f218c5858b59155e2b8459680c3070628fc8d3527da3ca37c293ac14f02a20cba903c083240d49b61c79252a4cf02cc31d9266a4d32bf40728a9aa4cf318405951e585da4792931c6030bea2a8292ec9c31a65495e59583dd161949362b78012a48f0bb4926522782ee05cc03d82f9016948961f183dd159d1c562a08715099d3cc6059863b1e61488e8a1832a8e2b162c7af87150991481e04284589f57126c1e34f5d810605cc6b0862e9e6302cc72cc541099d2efe1718fd291ef05b43514715802e0f1e1e3862e8c3b1a8c23a8820878f05140b9812881671c5405988f7177e1b848fa8e590c3a481c1e38f5d1e610f1e2c58f3110ae1db41e388129e63162c66d83c9009d) (ReplayFast.packedGroup 6 0x389a724c01b0936165c312801b0936165c00b90471c9218b479c89d510914a866f887250dda130c260873b0e9247b468491e5183d47b68f68b5b16aa2ca459b86b125371eb49174e49a08e006c24d8597002e02cc3168f391c922754335813f247e37c2943c0b724e149ee0d691e49a6f2b9c69b8a9ea4ab4a1c580523f8cd212141668012846708cc15e5047907e411a917c4db0be648ba90dd0eb10ce2c34587927b1629428656881bb1571411e00d849b093e034c2cb862d023e3ce400c80b30cd637c490d82cd208e4a6c29d869322561212823d0470cd6199c00c921b1be20b3432e84ad0e4a42848fe87f90f5649448f69248a143411c00c866b243637c416680b3097e1d3c033912b1f5608dc24050478cd6006437684c100ce3eae6f8921b225622326fbc0e5151d3716155829299c3402c1e74ccda49a0f3a446c25325ed13ce579841f163109565958b1f21422c92116c57f1a05062e0dd8ac481a7165c79c84f3259e004a00dc01b0316034c31285351f55034e12a801b031608b44468ec311ba18b408f874701a6132a4b0c669002122360c5822d0e8e132c3068a2a8c432bc459a8d1f1551034e069860d0b7d062e0c5801b04aa02cc310888d227e25841f992e71be1223605982550036062c3108dc5111a333446e862d1e7201f41e2876f107e1efc90d4ccd8a6a3384666912b0cd637c2446c0b304aa006c0c586210dc220fc335888d1be214d48954621933a21243108a6b1346269443192e7134118864ce862111ba3ce403e93168c43267431083d107a60bf4130876700f6216c90d4dc59ef618844304c8d901e18846e2499d85f637da446c62d078a1dc2430c2fb1919062e41f825500364954761862d023e3ce432e899d10c2411c17d818b247e08b405984ad0e4a37c433486670022097416683cf07e6019c29d87f90f561d3c10b92512492218c5078a5116ae2ce456f8b5d228e17e46c384db0b0e16144bf8bb117120ec44d7888d0a06469c00f5255a47e006c954523f8dc248fc82345618ac215bc3fc523f84aa006c70a51c395e2107c58b4861803602cc43050478036095491f8ec311ba3ce403e866b107e486a6fec2fd1025258600d825512c244fa4cec01b04aa02cc39d84cb1ebe4aa446e8f391946267417d91ce94ff0d9c01f80e514fd267603e921b199a21224b0c3ff108d006e2c584cb0e8e006a4adcb5915922cec57b8b1d08be2aba00dc01b2385246e9508ac680371cec12a858b12c249dc2c893210be21664408857d101a08b405984ad0e4a20fc6fe89a3133a00ec01c807d1236256c4d2807f227a006c8df84db06c220647d289a9135e269c16d8957176207dc77e84ff1a06444c4cf854f0ed61eac8234dfd84aa1bb46fe49618e761bb42cc85910b1620442be822d04aa12b43929277264249544d189b7133a00ec01c807d00fe44f400d85f3237e258440c525584aa37f62c592772642131c29d85911022203499289aa991b098c1eb422d84aa02cc1779255045a15042dc9115201637f47aa422da4aa08b43068f9101a202cc2c582550c3e3d7c26492a91e72019429d8669191a1d340ec8e251fa93236177801104ba0f3c1f88fd48c3f0bbc3708812845b49542c5861f04aa16dc99692a9099214ec0328f5f1e72237464682ef0166181c77a822d26561d0c99881d9145e0cbc1f883a6a66319ac3348011253637c2997cb130eee2c5a995c0b324aa162c12a861f0b6e4cb41778f5f11ba4aa479c8c8d0e9e387499581c525a237c2996c6ed265313147aa532785de204a30fd2550b1616fc0678255191a02cc99393291ebe4aa479c8e1d265619a430f53298b1616fc99380cf1ebe1d3c02192a91e7238743349329265701f490d532985de0714008825d03f20b2c1e7832304714c9e068858b05de13148058067079e362c12d825304ae049491f93178cd6486a92acc61262e132c37682550166495446e82ef264e206c5c853278166095492a88dd0996131c03186ed2632323470e8df0a64b19a49925317a62e132a30fc2ef0d8e004412e83d70c3e204a992c01123f6397c15587f8a647004410291faa643049498fc66d0c554c5e3a39316a63b484c13351fba3f6004298bc2550166495464686ed098e018c98b88dd263237c298dc5f916654c6617783f107114c5e263853b0cd61a7292ac2ef0a6a338480586ed079e362c7aa8127202e096c12b92549deb3bd407b52e98b164a7c2df44cd84160d6212ac25525d218347c892a3099a162c98acf5f253d4bfe96a8d44a5d3132c951c74704a940a681483e31ea539ae176839124a6204c0d08a2e9ba723d45bf871084ab4a2c12a4d819b0249c417889a2989f179c268886a8e2307ac6e94627a44a4ba45664255907e0952308c5910cce189212ad2a30e221c9412a92ff0e761d243138c4f246a49f47358b0716b62b145aa8af3166e136c308531386e62aaa735d27d10c64ae473552e381ca3a6a93ecb6316be2d645648af716761ac41ba85f92243136c93e4c4f8c4e1c443a4873b25fe095495186ed0e4a49dc2638063189e1644333862b175a42146e18c690bde17c426892e322422c1c5ad8ac516aa2bcc308caab0f5a1ac421282e306e61842890d121103226bc5d8930190c6487a971cb6316be2d645648af722421ac493ed2e31031313e39282551caa)) (q (ReplayFast.packedGroup 6 0x4a1453593258192269298cc04f0b2e166403d531782061af467588eb0e9237c443183ab20e604942198185127a05f459580db0bfe332a97bc57f22254bae40883d69fe30bd47f84ceb8f8633aa942c63d2509443603b85ee92b3004c64f902a91d7145c3e0876a82071d2472c8725020619744758b5916be2d8c56486b11be219a4333866d22e249f422082cd05ea25642be8a6f0c7616ec2e186912412121415a83f1180f3cd41eb495996b22cec26d85f91a06301c4ac89230f56255c5d889b10ff247ac40c857304361412475c1030cba20a472c872511d644349758b5516b62cdc3d68d871762272c42a8df123da106431d86690cda0fc42c58b7b0b76049c3488c411e314bae32e8df123da218c31d86690cda0fc42c585bb20e61a44972c4311881443647581030cba20a43a48e590e4a47b42c5910d16aa2b145b08b5b15ba2cdc3d686b109b6361c4bc8c2b130a18ec2dd85c30be202dc6dc8f3515562024316837f061e142441b8756a21b1c9432e91ed1cb244344318b5716ba2b1c56f8b390f5a0e0426d92e5103144362c585f1182718ec2dd48eb8cce040a1e5c89b11d60b0a081c3cb0b161d2472c87250c7624f453586250b76170c2f88607016e3cd48868103152229545ac8b5f15922cec55786b109b60e2c01f8819135e26c44ab8bb1185214142818705234604242a8852901c6304a081c0b70e921c944318b5716ba2b1c59c8aad0f5a136c1c5803f1b0e25fc61483b10205443688686f703aa073480b851113454a5e28a80128c27362c1ea82b304cd0f2e3a48725079629ac6f892eb135615ec2bc84a7023e019c94b8612a5d70f2c53585910c2218a403b85ef2546065c7e64ccb90c62cac5ab8ac7155a0e0401f91a70186332a94bc1d526314a3e5aa8b29158a2b745798aab23530d9c16d81eb117941464328b5ca01f0a3420b43cb8e923964392863d0c82019c6f890510c26075498c83cb024e2dea309cdf10c261064217927d23da213480790d515b9403e8d488631cf62d5c5ae8ac715ea2ce435882db201d46a65aa8ac516b62cdc57986b109b646a21e5d2110dee0f2c40686bf0c5e14742b485791f59414631e864100ce1644828461385a644ac94b848505ea06147f083cf2476095c140861306c1414694782ef03aa49c498c81271b2e0294828862ea51f164431e864100ce1d2494785e718d201dc31781272546065c40983c9252d4a3e31e864100ce0b4c8958b710d2e10bc94752e7851a0f4a951c6bf0d8200e293fcb5510d62d6a8eac39b145d411e2cb8013024a18ba72cd04723aa396400d51d58e7602ce823801b0a8202cc26751d38f9a217a309c613041d02ce00d8541208e3eac00d863f01653ec67268ef296e3190434b82559f62019a059c25525d602ca30fcabb16662cd457481eb23d102ce30f92a30936165c12a862f002e006c0a2812902d2411c2a080670932006437680b30e4a474c5b88b850fce0a0c2428df0a3a718bc0a2812902d20204041854100ce18c4256921704d61f748e98df105a61fe424382930ae60d8c8a191d524fe4bbc40c89a918de218c96551d38a82051403390850bda1a548e952dd902218647f0495b94de256a946d00b05de0e22900c6990909187e12a80b30e8e217482382550036150493b84c70b2e18bc0a280670c3e4a34823801b0a8249dc12a84c70b2e18bc0a286e100ce4a643a48631016612b43928df105a644ac94b8481032e0d8c977920111ce218c595925d16714aae55c81eb15cd4a865af929b90ca2c5a94bc2d322564a2e1d28480a4cf136c38652518af2499a91fcf5505de0a0467052378d52044a916c6b10e15487601e80390bd94846169912b0525095612a801b0a82411c7d5c747099d371689583d29b6f361c26d8db68c270ac46e24255803618fc00d8541208e133c12a86130cd620a4333865d2542006c2a0864100ce0954376866b0cda00647d550478c76006a309c255093e006c30992cf208d480694b8b6284ab4a2c00dc01b0b2e126c12a8624a3bf183434f51d981aa28ba881d1cd246d411e334866d002539261e782a90901389e5618b3515b62c9c554857f0be600aa446d12b111a019a620c2cd0909095641f801b0936127c336866900264b3c72487470b2e095490087470b2e18349554a6796ba2d5c59c92a707871eb46b68d8684ab006c24d849f0cda19a400992cf0cce02cc7248e1d0e821d343a3865d0b2e006400b84ad0e4a18b408f83c30d22299c267806503b209542cfc59f24222d922cfd1cd06722d745958b5725362ce219cc86516262c34587909f1629095634983a9105219741668e250ff2377c3d5906f24a231048e6816323be272442a859f1012389c8ec825512d625cc5f881f707620ce42f9860115410ce6916904710120ce2713cb3116923f94552459fa39a389c88191d912d625cc4508c8504aa15fc2cf85a119522a8212ac255164d440e59186011549389e8e68e2723b225ac4b98bf111420ec491682550afe411e55d8b3312162ba2713cb23166248745a44a67802e16fc53381888787126c2cb862d023e0ea433686690026199c70e87410e9a1d1c24f84ad0e4a389c2d8881322060bbc1e18163247e3b6e4328b13161a2c3c84d8b1486733b6c19c92dc9c4f1d043a6849f0032183425f85b10d4a019c10887f10fca) (ReplayFast.packedGroup 6 0x1c941ba81eb1cee218c44089b32665266689e8dad133126b67d28dad1359239e2c88863250a199c4d2811d0c51198e4318b088773040c8fb801b0f121af43a48ccb0e4a0ee45aa8b61158a2b7458383e31be2198c4738c4718263b8c5d54c1395ba2c1c16e88eb1222272493783b3021e09143b687ab0fca1f0c42a8f190cba061449e860f0d45239e56e8b0716c22b143c486bd10a2213c7528b371826239c771c37f1555304e2f885f31652162c60948e789b63d9c47a88e69d4b1e24623c5910d7a1bdc4098a19033e0be45c289a292c7118c4a28ee28cc72c1c56e82dd16c20f8c5628b55149a282c8fb88eb15e607ac21283671cee240c4838d6f1856243c5d889c917ea0c3c93783b3035e02741228b850eda1eac90c870d10aa055426d84d909aa198c43a8962975723e4473cbab17e90ee608191f700361e2435e88eb0ea21d243928df10756219c4318a0f14a22a345ab8b09158e0b741c09331103226a44d789a71856243c5d88b7f03ee3a9478488e71672136c62387ab109e21343db876d252217547a88245100a161c1dc870b02be3aa2623c4db03ee3d9c7b081131bd21c3442886610cbe1acc0f480731e5a3aa2473c381103226a46158ea516ae2a345288a0f0b22199c55688d3188e1eac3db87b90ed64c0428c807702aa17bc8b688e6988f00fc2e38381103226c461489a718be26bc5d88957151a29445078f4b10aa311c98983af09b24cd62a78504a627059499a4c47852a07a4839870d01e613446234f4b870220644d78bb11ec226a461588d3007e3a944d88c2912ae109c214930109b2140c28287050a521acc7a5889310e6231405c818302194c0601f8381103226c461489af115e118c039889b128a23cc46193010586060c26a822517b602e47544f0995ea4abc5cf4e8987c60b741d948e7a57a00e225ec38107162a5a00dc74902061c9400d8df1097a2d645b18b0b16be2b24473838d1e122cec26d8e890f5e1ec49898aaf0bf20e2c01f80e31032269c4d881f71852175499ac15d02154c4e59d85f916b2136c52a8a9108c625145579301871600fc40c89af12ae3b8e28185050a5215d2744cb3b0bf2361c5d889af103224de1c58aae91cf2d645af86b115922d8c52a8a9108b62bdc1ba81eb155e181401f8819135e269c4578bb116fe088c11291a321ca47a473b82750ab2108c1e544bd8e921c9425e8b61158e239c1c68f0916ae2d743d68b391b0e2ec44d78b610bf220641c58aac91cf2b1c5848b5726022bd4957898106ea07ac4408e76897b1d2466586cf0e4a218c989838d1e1212f48ca8b5516b61eb459b8d871762272c1c682ed1caa197c42a8db708323a2225ec863232a2d545ad87ad166e361c5d889cb160e395425e88e7124b198442a48e796aa2d6c3d68b371b0e25fc1d88979130a136c3588ac51512293455588e7007e14142948575128224dc44d848f1dc512f64318b5516b61eb459b8d8712fe248c4bc89850d622c1c5448a4d1caa214479391ed124a16742c5863b0b8616ec94f85f10a12239c7a887570efa12f2989cb07158a2d6c5aa8af305c6242c0f5842513022204989833ea31b147c0334f0985da16446df86bf0d821b8c97f918c9bcf10646f34d09956a0dd45714ccb8dd202ca00dc74902061c947848ccb0dd2006a665c72502061d247848ccb16c62b2457083811a124a2e4d49289903245863028aae9a132d8c5708ac907022d9458583e305ba2d7c5ac8c2b1dfa0c3c2be80b722c2170c68451618cce184403b928922c2479a665ce5525162d845848b5d158e2b7c16e838119964cce40c93318c0a2ab2665cb570d621eb44d489af12422ec42be886b1b0e134459c86670bde179c06d85f10c0e332a945c86325162d545ad8ac515ba2c1c2c585bb0f5a0b741f185c30c0e2aac05b8b3706fe361c5f9830e9e1318c431d8f0916c62c2c5b28a3f95c22cb41f185ff147d3c2672a928b141e29445468b5716c22c245ae8ac715be2cac16e87ad0d620e042ff8d3d135226bc4d38c6f12422ec462f8f090b0221ac8d18f61171213647938b7510aa0594665528b90c62d545ad8ac515ba2c1c59487ad07c60b7494588b312f249fc6c384d1166e164433385e70bde2aac2f880db007e030c996c37f02114a2e6158f53155549f6895917692c344fc31588110ec60f5222ec3f3050a0f3a081c1030f121d243cf879d11c21fb43f5811f1be244ac996917724fa0bbc5bd861308ba10c44b0517785ea45da93ed12b023e4a2c0bd843124fa162c88a862d1bca004c28e527d8cba1c9433391ed24f94cb608f932d250a18a42c889aa89e713cc5b1532da22a336a995c4ab00f919fe33f8bbca63315fc22f531789b62ce2081cd3f02054b9e22184410021348e17e8d22a56b165c947c6290c4a047c28880668397049c5358fe12509040e72c87490206072c35e88eb19d645c494786bd11d633ac8b8812525ce218495a86f6a5cf10cc6f852b594324b9c0eb41cb8396040c35e88eb19d619b495a41cb82061af467588eb0e92396439293171e32072c947c2ef0dee073498c41cb8d7a23ac6758f190dee049435e81ad14322e143b881cb0a26075c99588612282110c947532b9432072c0eb806705f605441ea41cb851a072c1ea82fd13453c660078f18a62f040c35e8e59262e1bdc0ea81cd10c6)))) (q (q (q (ReplayFast.packedGroup 6 0x2e6a22cc75717aa25aa091c1230e26116441f87eb18022dba22cc7a3107d048e389801b10c637c45ab8b4f16561aa44cc91f71612048c22c8b5d2472393c6d688e7142e018c8d8857b13561a842c8818508e2010c5568d570eea14e4848862b09a23b7684285ee9aaf0e642bd82d50e4a39642a387f90a1e14448378239035a07145f789a51746292c4d78af506ee206250bca8d14a2283c392914315be285c55648e79b5a2d745848b2b00362d3c5ab8a8d14a2283c3928aad11ce061c033857b13562e6456f8a17942e469c5dd87949733164416a83990902241429c8624920b15ec72c85470ff247fc28787dc91cf0b545568b09151a2944507848917360d8c1c98adf1032423c50b80c313520f7c5cc44598246218c4cc8b0923ee006c5a78b570d522cac6f887130e4a4ce406480670e9e36b40c38c0109721a7c2b987eb0fca1164202814315be18a416e8591120911666f882d5030e121430790ef0b22239c37f92bc8247218c4cc8b0923ee006c5a78b5716562a345288a0f1be21c4c392826d00ca048c5ae8e4f266211648a18adf142e2ab222ccb5d05a609b458491f716562d5c5468a51141e010c5568a1715be4d3c9b9845903c21dd4160804b2699285e35482dd0186469c1c186d1135233446158d551dae00346ab445985a601949b281cf26e63cc422c829303f609aa091c0651612006c5a78b570d522cac392878f01921d3c9aa933109722b7c16e81230506285c0c286a10fca1db476e880d0c51285e064878f00c22d5c95e89a50b32447c8e486291f5a13b484285730bde24168d98b3882471e3c16986a9264a2ab42cc91a7070618a44d481231d7624140d692f89333218c5958b571be21c4c5358e4f05aa4cc44cc935b26f615ec4d586a10b2218440c2928f0a72143c4d287f920e60bec12e82bb20de0f3c1ec83f108f6010c5568adf0472030c8d38383035a285c4d4537b80ce047c60084a70aba18aa9adca6b2672032489f806722562694408811f04c60f524cccdf110c6393c99882d50e2629ac00d8b4f16ae1aa439283f3264a20a45ae923926b61dd43f5934d135625ac3088bd513314d6e53582d507e64c945ae8aad00ca2cac25c86a926b62b7c8d389a919a231bc4c28bef259606b430892110a1209143ae532580c22ed49ab93249c9f006c3a747138c7e393c32e86310036218c5ab8b4f1656199c3898b38a6f32ed43e18e74a6ef44ac21884849c9f18fc00d874f26ee18c443187251be22d5c5a78b2b0c7a4a1416a933109724de45ae8e4f22864dea727c043155a21f456f8399039e4dcc19881e1016e393c1605379a6622d5c318937926f72b7c43e8aaca6f319045da82d5250a18f49b2914317360f1c9ab935313493aee6688c2b1d7624829bbc8630c7e006c3a786311be22d5c5a78b2b0c8218f494282d5266244ac25c8043155a21f456f93650732073c9b9842f08620cc410a9375802a035243ed1a7018621f44d453738732073c11c4dfd910a37f29b8c58b0b754dbe57e82dd15a533ee17b8cfaa6db18ec3088f5f0c76162c796536b8122022c53a84db0a094c068959300a1a315642a890d0a6d3357c4028096860f0c1c2d55367a6724d929b1c2d126c54d9616a83992286120299cc57b26714d8e1cc840309014d862d785a7018a355a9a1c78f26854bf631d92ff1b522eb40688bb525f94d7e12d8d2326ae268a9aec3f9039e0bbc194535b94d6018417783f9039e0e22600d2850d3a1a8409f8c010c1d4af636588eb1a5b34b40084d07835a341a696c7c3257930b63648519095634b461653598b16019431d893d01924bf45d689e0a6af070c12c8292a6ab073c03080650732450c9a792f90662241406a5353830a1a6488f87f8a6a31b2428c8a1ea69f06145cd534d96ae2cac25c9116a697047c94289612693052435050bf8a263dea0e5c2fd039642fc00753478d9214644758ceb208d4d1608f862ea19f0bbc86780668c2f203430b9298a5ff15ec97f534387f20b4412d81cf0525313636582fb18994d0617e81caa67f1edc26f8704a28344548a0520b84b2482a99ec2ef20164c0278dc00f1e354cee8fb8827163641cc89587c3059a10c48598484a6030f441e7811f26014ce63c68e5925fd288e3648a22a66f07a43dc89daa603096c03352ff8f1a144c945c63d0a8d35e601a80330e1502ce39284ad1af202ca687c2811a1d12ee25d87810da9486631f9134a2db1554247514987ee212289ec1691f4b04fc0c44f4b8376345a796c6070b753c2606d810a9d4b17fc3028a9e9bd345ac1ad4dad8be24a1434f869d030e15ec0334d3f8bfe2bea623cb030f5a2c12609c0cf1b51006e4c8801a97570b8c9158d6502be02845d749ad810619b425349998a121d5a4c8c79b1a7d198e53a8a39075d0ee617686f7065a1afc36092fe867b1acc38241038bf2136c19e8de88037040c665801b0d7a1e241dc86630dee07540e690f30a3245244d085991025198e5b28b0b0e921e2435e8ccb15c20b741f186f716c62b2457083810e4a06b41868c2b25150ee600d87890d7a040c66583b90dee07540e690f30a32198c60989a28cc7332c1dc801b0f121af437b81d502060734879851300ce14643a4866305da37c4431838d22862694065832a8cc743cc28c8663135a26645d58991182716646d64bab884a) (ReplayFast.packedGroup 6 0x27061f9878f04b64d1c6919211138226840e1924d07a9355e6f88d57116e37c24e0c61b024e4adc4d043c394d603244d0826305f626741ea8173023e2ed495e412385f60f5203ac12316aa01d44e08a05078536b62148854878719743928b190c7e199c59b8a4b160e20bc20e821d078643aa4e0c9c100ea355e31f8d1d907e33c63f5934916dd292e31f8f62942f1b646358d84938322dc03a499982f63b4a22cc2db105a1aa40dd836712160cd675d897884670acc1e840758036048c5a68b550d521c946f88b61104e0cd422c865d0cce19a43368b371e320a543a7909f09b62ca403a8b5b249249fc3bb87ad096225e45d88cd1130a272c68b875910aa06b4138818f04662c1c2128af30592377c6be4233949a282c1d483f1049a2b7447488790b0e0b8444c40758c76162c33686691e320b343338b370cba4ce43e18c0522862b745558fbd13322ed40a1862d0ec601d4119848680eb106421b8074933318ec2c58e59241216ea447c2dd1141116619a83d902462d844138df100362d345aa86a91512282c392899916b61ddc3d68a17030a1164583888f165218ec9b68b372492361c25689791b5226145d689c088b32d545ad87ad169a1ddc41386a907e644ac61692850af62ca44d584b90c2247442848458942f048c5aa899916b61eb400d8b4d16c21ddc6f8833507b2209c3548a8914161c944d18b07111e2ca431d936d0d422cdc924857b1b0e12b48a189791b52261479a89c18eae1424315488f8f5a1ddc41386a9097242448e884d909aa25ac5d18bd513821d5c3ac883d048e18d4319888e93470fcc89592851c4526666f8801b02462d3419a874f05aa2d845aa933913322ca484d8b370b22285c0c3818508f611c45da8067257a0a0c5c289a326a6292c30886291f9a443250bc12316aa006c5a68df1066a2d844cc8b2921362cdc2c893392256285c308862900ee050c76e4a1782462d5400d8b4d1be20cd45b089991652426c59b933922562c1c8a18add05ba1d443a782d507b2209c3548a4d14161c94318928504da0a340218aab018632a44a3894d12a230bc4508ba311fe160c2c08bef061e06d41b1836910f2121c11c8af311d210e445d824f021e32c24eac50f142e151a19acdf10036048c5aa8725066a197433386690cda2cdc78c874f09b6010c5558fbd13aa2d6c3d68db701b603946be8af293ab19b43348f19059a2aac3338b370cba27546028add091212141c9841900eb2bcc03a8a72980b0b343e190b2866b0cd40918b61104e37c400d8b4d16aa1c943a78c0516b61ddc3d68c2d8c76162c5a68b550d5218949b68509166e1d5c7c48d86980b010c31d858b239203244ea86292552239a19ac725066a301432e866723d930160918b55066a2d6c3d6801b169a2d845948df10e4a1d3c16a84b900862aac8e892490c0225ac4b9859117e22f5464282c117ae078428486250c624a142d7937301862b72600c6251a3a18aa50bc7df0ae124164408344866b048c5948b6100362d345aa8725066a1974333909f166d0cd699c812316522d844138df100362d345aa86a90e9e133c16a84b92136010c5558b370c02164419a8b07120a18448e4862900ee043c4ea8add0186285c0c38edc942f0b741f18489090a0d8c20c830f1e3a24ca4eac2d526724d9c5cd934f1176061c9b98066920b0b5419a8b0715561c943188641250a2ed49ab83c715ba0f8c06182dd0b5e251c4a88bf111fe30b418789a306c64d4c24443c7a50a0b543208bb526ae4d9c5cd9373078e4d4c01d4335866a032489f878f26bd0cd63209285176a4d1c9af412382460cd41d5c645171e087441f8b6f19e2050c8ce8da8866b218c00d87251be22d5c3a793310756275432e86670cd219b459c907309b624144148b5d2472361c6db8f671762036c4d389cb1afa206442a833515e92416336866920e6199c59c865d26620b5439293390f86450c8598adf155a136c8d38905134e121c8d08b7f083229cc57a49d5875637c4431812300362d3c9988b570e4a26645ae92391802285c5ab86a90c761c948a1857b0d421a740c286071672361c4bc8cd10166304c4ea893c98032d5c1f88a17a6da2b7c59c8d8717622ab44d791a693334ce449e912b2286050c20a8bb526b10eae6f8886300362d3c998874f05aa2d5c3548725155a0eac32e86670cd219b459c907309b624142448481086210dc15d91f7257642cc91c490586c60e4c40c8af5134e07dc73643ab90c637c400d8123169e1d3c556933116ae1aa431d858b0e4a0eac91c890513322b7c8d389a9135e33445d880b302263cb459c4999a4722d7416a8b570d5218ec392839917364d3c240818713322ce49588d8725e610dc4bc81ad039e41cc6688bed00ce15e405987750a1e151a4ccc63b0b16181c91a85ba920b2d7441482d5155a4cc45a78b570d5218ec2c5872526da189459c85091b0e25e45d88985135e1d5c3ae8819234e1dd4122836315be12049ae8905219d0eae431863b0b16032449e92a907564bf4473cf351b510eae16a8a6b264a4d6a091c3ab140a048a389cc051375048e091866707561974389821d24350eae091865d0e4a199c8f68df1024619a4431866d20e60b345958667167215fc2fa801b169e2d5c354865d10ce4ce499d87c321664ddc584874f09b621fc16e83ab2286)) (q (ReplayFast.packedGroup 6 0x405a5dbcb2313e629c42fc8bb70b0a4d9c40c89af134e2ec47de87ab16fe27cc42f8ca708324adc2a48da2a6cf0ddc54f53638af618f44d54bb789b617e43bb8efd1fa625544bc84b12226308c5db8ce2a357136c8d59112a49315ec8a14c2d9caa2d6c61692490e9e006c9afcccb246721643f29232a6b70d9c56e5249985a2b1400d867b166e2d543588b290afe006c33d8b3716aa2c1c26d867f24922bcc947c2e3233b3c1c8724c2d803619ec59b8b550d622d8458387250e922d343bb928f1652162c31d893d185a18943d58f5f23394a3e26d857f097242447e987ab05c64a3c5794e0b8c4a382c317535981ca0dcc1a15357887a10fc78c4ed99db22cda9aac1d50ded4d4e5868acf1aea2a729a7c5690a394d3659a8ba1155136d600c86bf1b69368e5928a3514e22c7c6d18ae6a453020c91453498286019a99dc4d114454c96830841b1cc14bf631d91eaa5e74a1437f8624a57b1ac444750fd8ada43f295dc517143d09ae76686f704d60a4a95bd0f120d6004c0089157001e398441589b7132e0b8c2bf86a911414ac61cc922290770b8c41d52a9887a10fc839529f96122cac59c8af50afe0b8c450529596562ce47f38adea51f454442d5191a3222d5293fc7cd087a217a926c4db2469492691d885d089a3c6291dc44b10b948d63888bb321c905a631486a1027f05a409f9294a46718ec49e8da90d42486e0b48baca41b1f943e686a102da113a8f9c44d089647ca904c5370c5d47ce33f885922ae003c835801100261eac6c3899ea3db3c941f190f09d1320ac74451eb99b636a40b98bac84d71b0413551d18d7a47d43b6897d0ded46ae19b870a82670b8c1f181328e2b1c5491948eb976a23aa8cec85f02e637ca8c8c71115e54546226844b0cfe3c62447c831111d447e21e9182a02f1c9442e8859087e405a2e5c9a716fe26bc5d889a906ea07ac17185caa237329c6f9510d870228ca877cb2b0bea2ce2540d36b150142fe0088013132d28463bd8a1092b318fc4ac50178f561f348358011001e004c8ab9237132d3ef65929237163d3a1604180850f96113c42f495990b21f7c41f467b8b2219ec6a4867f10ba1f3474289589e3b19fc78e4f8985c60ed26a6cb01160a353457d4f678896216a78ec8591dbb21743e6844d20e53a1633d817702e644343174e4f830e1a826f9c58b0c522eb42e140d38d9214640694769901a049c3b48d229aaf1db440783d69a9319ec42c4ca7887e1a0442f4a238b2e288a612c44923f2004c00789b688a73f3c2294c138c8a162c421883f07fa103c2a18539253e36a25cccf35233928fe5668383153516f612d8d2289c70ac40d1821486d720bc74242c986d634c203ac2630355006e00d8a0500360eac03a801b05922d645b1872523562cb432e92190cce4bd459d88191a9208b21e1c393085e0d7a063c09f018d006e03a8e4f16ca0b2432e801b16a22d8c5ac87250cce2cec2fc909f165a138c71c8b0b1be20f0c40c85bd0c7619a433691710cce2abc1bb8af7086e35f49b38ddf2476467460943c38c76162c334866d22e20b2c5ac86671676136c2fc865d0d521c944d489a719a207dc7b380b30baa1eac1e185bc89c7393c03a82c90cd219b48b882cb16c6199c59d85f90cba006c5a88b590d521c946f8843109c620641b1848107e22abc1c18ae089c710c45ac8b3b09b6284c54889af134e2ec40fb8f6723d63d442ea87ab03c2036c15e800b04c22bdc5af87af176d0f0e59d85bb155e010c90480e50eea2bdc1c78b988593355c50282c900ea0f0c5858b651c72355c00d8b5116c61d3c27185bd95c22abc16e83e30c76162c5ac86a914aa284c54887250706181440c89a919a230ac49080b31abe446c7e488d317ea0c3c68d81b5016e2e1c2de85850c0e2cea271c63b0b1628fc8a184050af61a840c284e3002e4aa46094b9996b21aa44d489af19a22ec436b8df323d528fe557860507320b5431d8725269e2e6c2408187147e2e8c4d7881906ee2bdc1768437258e0cac8b88067175a143c3154a3f8c762d445ac86a90166304c271c12912790b2603a83c316ca2d8c1648a3f16150b2603a8b2d00362d446ab82c90e9e12e45b185ff16b21aa439284e3174626bc40c8b9922864ce42bd86a1135606142388591184a0bb43128ca722a2143c6414b999aae0e6416a807516c64d3c5cd8481030e2abc1bb8af7086e45c42bc89ab0b2247245cc89c180ce073c8f244e3965a2d4425c87251a2248343ba933926aa450c033818717350b2603a8b2d00362d445ac8b630c620b2457085ff097221f455743c79d6a46445c342c980ea2cb41e18d5700362d445ac86a916c61c94320863d250a450c727934f07322e6c0e786970662010c75284b9016e03541e38c2523e600542cc82c909c629ba1e1c0751aae006c4e083c30b16336c312874f1ebe0b54473812507e20e642408da926ba10c480b850f22e10f0e03a8b650036355c4e083c31c962d445ac86a916c62cb476e8ae10bfe34445d189af234e2aba76ec075165a006c6ab89c107862d445b1872507e2393c16a83991dba12024e0c07500362d445b18b590c6218ec59689c115c22abc75284b910f9270603a801b1aae18f494289c10c762cb45a88b630e4a393c9b18edd885e3a9425c8c24878729ac1e180c922562684769c78d217d) (ReplayFast.packedGroup 6 0x12e43bb857f0be60e547e98d0d05b20b7405b835b06b22b6466f91d49a13162c31d893d0c1a477c90d85be92b3473472a8347072a25645848b6516ba2cac91c8d870afe17cc26d897910760dac06d8bd115bd307e2018e7292b30e548e684db12b2044c4bc897f19a2248c60f857f0be6248474585d2983f0e545938b231a2e06b46c490a092b3136c8e689c3184615fc2f984b91076036c5e8835b23ba0b647c2483b9ff2174c0f0895506b20b644904347a39a39541a38c1f1e3a4abc08989791762334472187150afe12e47ad88988e2b49b457d46638c92059480b8e550e9a1d1c39284190e2a20ec0418549240e34243d5895916762bf455d8b3316722cd458f8b310eee12e4722910312d624444e48bf110aa4cdc160866303c205844998ad317fe43e407b495982ca192439287470e9a405c38a883b240e0e544ac91cd1caa366439281650e8e1d3432490170e2a20ec68487ab12b2481c68c8b5d141e2a345958b4f1b0e15fc2f984b912f2493c63787790ef6169c09dc13b0b5534660b287470e9a1c9469f91cd1a3120ee8e6883b16662ce459a8b1f1662368c3bb84b90daa25ac5f8861f086e10e48ab50178c16164463485e700ee382a41dc419239a171c41d834716d120ee72a8437087245ac87890730022003c0098f25136e265c4cf82dd0afe12e43bb8fd28e2b1d1c31d871523d50d1e2e391cd1caa307c78e8113068e25e45848b2b10762bd21a3c11312f226045d88881139621541a3857f213624847adcaed05c62c021a3cafb15ce4aac17183470b92226278ec9c3188e1eb42bf84db15864a3c5784d098c9205943a38725240e15e47dd8d091e3a2cec59c8b35163e2cc43bb84b92206261c5998b350eee368c84884d1214a15c278ec60b0b2231a48f385651c15368e59d87ad166934264ac81650e8e19249038fbb072a473472a87251a1236665818b4916a62c945ab87770afe17cc25c8fd31a1a0b6416e80b724462b62684c64912b205943a392071f7647343928d0916122d945ae8b2b169e48e46c3857f12f20dac6688adf24f62fba684c95902ca481c7dd8747239a1d343928d091a3234fe2e38395239a2d445918b4b1602476c26d857f0be625e44bf8efd06d6248c16c8ad70ba6479406d8d9917fd34667dd8113185a25e45938cd11a2e06b48f290a09a1305949038fbb0e8e47343a68725138630b46114ca7a19a2b82616c57f0be612e484d9099159224b47fb8aae984743a45a849c3964e1eb459649598106018c31e850f180119ee5848ac71636493457a464990b21f7c72c923302ca21643e687ab0cfe19ec42e87470e4a19244ac8f1d089a472c8bf906b22ae003c4cb899f136e136c25c909692b31d1c3f287cd0f56473472a874d0e4a4834227863102da1a8c2f889c316d2256440487a5156a2b8c92f8af88f4b1e941718af515da39a425c924e96d3473472a8b0316a6329c5ab49c38f562ce458f8b310c3e406c25c8b9512f1256643f857f0f4a478243fc8991762044a3d2cb0d15ce493455c4649887e4aa483591570022003c0098997133e26dc2e5c4db0eee424219dc791107d0cde143828d090905960b286fd003509ae2fa89c31a31086e3d28649107d059600d895902ca006c616833b066e4d7c3a74165985a1c9400d867b06760cdc0b28e5516122ce45ab8b5d21de2bd456386b106ea172c40c4165803630b419d83370e9e332c33d8e5510d205945818ac1164a2ccc5778b1526360dd42bf82e324fe216469e87e70fca1f2c3ef89a9135641ac4909285087e06143538485051a1bda0b2cc2d00360cec19b867b0e4a059459a920f15e22b0c1ba81eb10b220643d589af1762499a0b2c01b185a0cec19b867b0e4a1ac40b28afd156a342469f912115c50596616886900360cec19b867b1caa1c940b28b0f1b462b920b2c01b185a0cec19b874f199619ec72a872524fe4d8c42c87ab0fce1f943ef89ab250a086c73d908f02ca187c58f85ff232505966d18b6915ce29945148ab30afe059210dd14303aa09aa0b2c4db0d6222644508efd10fe255c5d889a712aa468c38588191846444c10d816512c5368e35882e31b4615fc2fa889911423bf45d889a712aa46ac40c4da395720dd42e58d4d8bf2206219dcf1d10d2368a19bc3370e92006c2c5863b0c4a3d7c19d8e85176e1f343f28168976f4bf442f433b8c76162c93f911b0fca1f2c0b44337985a1d248e6801b0cf639543928337176e2bf45818b0923c23534580886912d6136c6d18bf103ee22845718ce30676444a19bc749239a19ec3928b2716a62d7459a920f169615fc43484db0972368c84c8af112aa25e44d4911319c60cdc40c4bb7985a1d248e6801b0cf639543928bb7169e2ce45078a8d1e3a2cac8778af5253e12e42bf82e312d6251c36c85a70b563f4c6aa827b027704ec31c4bb7985a1d248e6801b0cf6395439288691b462edc653cb49164a2ccc6538aee9b4727ac91d885d0cfe11348304bb7985a21a43a491cd003619ec72a8725176e2c4c5878ae5161a329e3bb84b905c64b0a5dbcc2d0e92473400d867b1caa1c945db8b691cd22b9c5748aed1a2230dc25c89730c620ec44d585731eb52ede00d867b0e921c941718bb7163e2cc42ff87771a222e8c4d7881906ee2a825dbc01b0cf649fc3a48725176e15fc77e867f12f2))) (q (q (ReplayFast.packedGroup 6 0x1c268f38495072248944158397249a1c245898aa516622b5c55f857f05ba3d4c47a8d3711411c2635491e7092a0e449128397249a44848f38495072e0e4492683630afe1c2491990b7159d1c265c98e1d0dfa19fc225844d239647cc713917f2192003c4bc801d1df912568f3924d092a2c048f08ae315f22bf45818a9b0bee12e426d845f1bb62ad44aa839d18de1c245664495a3ce49341b1849516922c545778b3308360b8c2bf8bab17422a9a5d5c82b120624846e386fd217912568f3924d092a2c4c576841b05c62eaa69bc865239a1bf45a84bab86c62cc42bf8aa50bee03945d08909124636824fbcaa509b63a3c5d04495a4da1aa441591e7249a300469b8b0f092a219480e449595d2106c1718729097229d44fb86a910560d8c37e8859166a1eac80d8e45235642447e9896b073a125426c8bf116fe30bc5698bab0e0d34de2f8882b0f4a3c1c847839d1a6d1e9635486fd10b21eac783908f073a1ca43d2524d964a2c8c926839507360e7c847872914fe405c58f524d95f64934936cc011039493658683dd16462c941b1860b249a0e441cb8ad122362ae416e89d3165a1ddc37e8b26a49b2c949268b22a4cf2194585525385ba20ac2f887291f2e3c1c87cd0f916753c1e3548f069f2f1ca458f8f971659341e412860b0086493c6838d37a4a620ac35487291a6e407292fc2d50482090c0cd911103ba12241478e109a0f2b045928b4915de2d6439b84250972341a929cb2318a22bb45528b51157e15fc212902989b640a2927c2d50482090c0cd821505720adc3fd869b090d40765378b3b155e2bdc26d901ca49b2c3454f92d315ce2c7c432836f05c61ca45968ba10dfa21644838b270f562ec46c3523b962a42f64328b589e0f15fc78390bca4670b749129233161e409454e52338d520b74415922301860c3c47a88a110ca29ba911c865155d486e1b2836915393a2e171892112060c5a6eac28d00cd2e4617685990b2e37547458b90a17b15fc3548899174612e4394923723661b543d590bca41f029c0a080d4a41b1cac68b51eb8d5212e47cd51e79802207a8efc3e31ad547763988abe986f2b645688ad7186e2b4a8eac0170b324d3c31750ff851e21022aec1430292129c315855d0d4134763d3821b081d300609d863f1a3a22da325c8b70c7e192c5048bc90a7e4bec6004f9b9f36169a4bbcae1159229bc4bb4887981a0e6c3258407110e280414790ff23aa0ca21dcc74b07220ee46df51d5815203528d5c61f1766358a889c36706fe2a625d5c41b175542fe0728d3a8dc74a5455646df965a2cec4a78aae87731b8c36f83b8a14b162c31d860d0b75425e26d857f205307ac48248df91be1c12717c2f11c5d3d6e1438289065d342625c8bbe9107018c03285130c7a4bcc60047d590ba21643ea92a88c93003c85f4165835a02dc929413b82ca34243248b5702ca04ec80b8b0315b20f8c16e81650e8e2d2459284b90e9a2b045998883154d04ee0b287470c922d2459284b902761bf45ac874d15822c0c39290171e3a2bbc2128d0796060b8c59985f3154e0dcc07290271b3d19260b28d0902ca1d1c09d86fd1eb62d443548b651c722c2c3a68ac90e4a2cb499c901724f229bc32490a515c1192659d84db14de2cb45a886a915923c7468386489eb7059468481650e8e3d6c5a786a9161204ec37e91f70e9a1c945959339202e2ce42bf85f320523c74683867aa0532b7c48d82dd212d3d6e0b28d0902ca04ec3a3901710ca3d6c5898b0d21362c3a7adc165202e4ce43a6874722262c8c5808abf166215fc8d58f5b15ae2a9416e9028a3571d1c59884db0e9a2afc576842503d62414552511382ca405c8898afd21362bea889d3390e9a1d1c39291131eb643e635490f91f2f136c84d8f9713e629c451a8ab915a22a7c1bf8a3311f623d45d88fef109a48da889c74d0e4a34de88986a909b6426c55c8ae725562a7c17190e506e62ecc69b49059bb603941b9890512b9464e47a8a26a2432aec5878ad306f20b746b5511b90ca2c3280ec2e320393c761c886630b32165c78e8d889a0f0e6c8a18d06a2272aec58f8ae9154212e4300833294ff2ae457392ab15a2428453f8a9ea1f32aec58f8aa115a60b741f190cd86fe35aa852c2dd0376425e450896b17dd3e5e2f985fb153d3e1625c83329a0f12e47c282d9114225ac4a38bef1a0e16aa7c2c4b906560ca405b81ad18f53d6e1cd866323ca16642cb8f1d9baa3a2e0cd803a9cd73e5c55d4663872238ec1768e6b1026351436492d48c932c7491a8af6866700fc2128373066504ee0b2813b0b1618ec306869d0b761fac72c413b8cc6192409d8e7396b22d5c721c865162904ee0b287470cc619243a68725202e04ea6a3c2dd185b0f6c6b5413ba39a36646168b3916ca2d745078a8d169e15fc2f984db247212e46a387050ef21dec4bc8c6f027634ca616d2451b3230b4705cb0f10ca2cea616d1cd185936665958b0d1a7f21945964cdf90ca2c4a1a3c34719bd346625c91dc99bf2ce459a8b1f1662368c25c861f00963912290c521128215d24acc01701e9198e32481650e9a1d1c39290170cc634244ac8b3b16662ce459a8b1f1662368c3bb84b91c8a440c4b5898717e22f5c30f82c10a120e540f0835f06b220447054959a39a39544ac8b0316922d4c5928b5716d2) (ReplayFast.packedGroup 6 0x1a1451b47d98fb227f489a4a0d941a328450451bb8f9e216433586c30cea216c0bd8a3791761c8c51b82b30ee647d429c90e2a3670d0407480e72375409e2fb902694ff1ca453f4d258be646ca0e5c12703950ee669283b8a48301849a54c358be630d28dfcc83237d22f61bf88bc84ef1cac13b4cf180aa33c21e5c08f079539262188e488c270bbc3094b718c7a2dc291fc5f524b948ee2c4924aa467162492049538afe254a5c6c7631719442e032910a9fb70bbc7ed521180ca4842912c065247d2dae0bd8b6aa3f7165c98251f785ee4c8a8f9c2fb23f5016e300805a9a7b17fc69e51a38d62468a8d3c605234d359616d8d64a3cf01849bc422d8be608b28efc2cf26e547563d18faca3570b7496051a18c0e4b12499c82b126532563638c94a2ff0e4c8d051738e4e206286ec6c121b943de2c590f69e570e04795504185da4102643c20b190d318e3658c629f630ea47d8501788b6405a80dc667203545b63358858a2a319149b845238a4645b25b3c30116cd448640a92b88bbb15ac2ee448f8a46123a53dc6bb14f5436e42591f690af215c8b945e385de436a058c5e3016101561488054a19320c44178b5b0dfa2d8a861d15110b942fe3cd883e9817302c7cc47d58faa1bca85bc80d0b2e2f8a84bd2f115dd280658f8b0d153e2eac57347a796762c2c5578b1d14de2bdc1718ff317551b7e36f8ae0803b00743d3863f04391e9e00e855d940a486431f88b7107e375c2ae8b6e84371e9c3cd821b107e1afc500828d051233e48e087fca1070c3c44788f48437086c3cd88f0a0072d2c6b58ac29bff37fc58f401d9802303c00e4fa597661c32742c24b0a4d358e29c86f08e2b2bec5928b1f165a2a7c573871515724aac07284db21762414483880525c122762c3889c892b0734801401d9802007460884948f4b15043784495803a3004625801d092a423c6b18b09141e2a345958b3915be2bd455685f706d203943d28b65255e3a6c7f1890307be0f846378fe71c174b2c29686389b433e945964d639802423c7428db51b422c7c57e8ae915a62cec550842507c6030c1b4830f11ea2dfc7168d629b43423c7058b0315f647845718b051b422a6a705cc011d0a382c8478fa521062b645778aa707c610947f1508398023a147058fa50afe38e4847908315962b6c54b8da19dfa17dc07289551b41420e2bf83e321062a6457886b1101623fc7a98e2d1565420e1f1857f084a3f8c55486b11dfa25e426d8e2d20a3439454a4fe381860da47f14fa59c72423c59289f314e228d45688ae70e2a2c9c4e18a9f07c629cc1b489031ade30ac4878efd13923f245fa8e890b0a21540c782490cbe19845bc4e0b9c72382c5854e85a11e3874818927f103e19fc008800f23da004c1b190c31cc2455c4cd90bf136d1e9642e867f2551117e57b8d67155d084e4818a72803b1254600801d16562ce42bf821316362ce45ab8a9300862bd45568f5d08be2b1a109c01d16362c2456f83db05ba2cac59c857f16ae1254600821300522b1c5568f531e8a23d472a8b5d0d622282109c01d15be2ce45958b57092a300410987a51b6b36d47a247a596ca47dc58d8b0907b615fc8288aac8427387442c86fd1d0a207c15d87a4803b125400e821318022a4c0218f5d24ca393654980431eba256c7268fa5203b2c545868b0f15ca2a7484b8ab69f4b2a4c0218f5d10ca256a7aec1d3073a400c121823f05960852705cb5916be1ac480e42139802387442c8a930576084c2274d3f8d423e94315401d892a300400e8f5d00523d14705923b1c7234fc57c8b0d159e2c7458b8ab70afe1cc416e86b10f5a21fa69fd267210634fa7a2c6bd0f121bc437992771e89420e2bf92251c72488c85b905185ba3e6447a88a10d6241445af4f5d980200747058f5d2475405e90d836f152d3d76847881f06c60e846da8f5d15f22c3454e8ae5159e489485f4f5da11e3d7457d8b0b159a2b8c4b38a9a9ebb489469f8f5d10ca2bda7aec57f24462eac4818c2b1dfa3e6456d401d9802387437e8859103e19fc3e687a5089a472c864917f23da266c878915720c2003c4db801d133e3e642bf88f5257a41aa3d2c44f074205cc3d2880d0b32165c8c5807a9dbb1af43c486f10de649dc0ea81cd21e536d635e87890de21bcc93b81d1038e43ca633c1cd17c51f5693b8269a59e25f43b8421390ba300440f88590f961f3437e8bf904261f5440688110b32165c03d81cd13ea09a40d547d582e63d74314862f0a6e147435f881306321bd23d2c6290c5e14dc28e91d51b69125680b8495169e2cac5ab8b0918022ce42bf87a50faa2d948fb870905c6312c57a47d5969e1aa442c87d5182227ac3d58e55211e319a3d2c49516562ce45848c010f4a2d948fb8b39169e2d5c38482e305ba2bd45498ade8f4b12545ab8b4f16562c246008859103e20742f886fd0cfe395476e87a4a037164430585e9210642b26b3c2e307c60da47f54bab85c60dbc6b344959802479c1b1924d092a0e541cd839f181e423c5d58b0115da2cc456b8aa501ca0f8c69d4baba11e371c5d58e8f8d523a3c56991df15753a3e41587098be63c1a24acc01181e479c926849507220e5c3848b0117572bf48f08acd156a2eac54d4709a3ce12541cb8391249a1c245a48dc796662b645608aa71a6f15fc5d5c5f700b5)) (q (ReplayFast.packedGroup 6 0x3ddc41f4b6d888e11248304b698a32411a599c5190ee528562238c2491570bd41ad907d06c1221e3648b6c8e2b145c9a288ea8e071464131807a868f221c00e866d0cd21c0c335839b068e41ac5ab87b916d21c946834347803a19b43348703110e19ac1a387148e070e6c61882ed22d60d643488fb526150d1e00e8669110e19ac1cd866d0e062ce459891570e521ee41a3874d1a0d1ee616687c3180a12248a193391c1d1c0e00e88870cd6299c32e857f115608b42f9895512ba08a46378881139232f450a82e3084a248442a86a90d661ad438187b70f7229f452090bb01d2039c5bc4a1595ea419c57648ab96a249e457b86a916651c561cd8d85059a1c54618916b0d22121a38acb2b1a0e1d3438a47a7803a19ac570882f0f4e19ec5688ad315b2007432e8f17142a423c9888ada8f4f007433d865d15ae2b445698ad9140a419c56f467b8cf62b3457c801d0cd648644558b0a8cf700743358da10cf6347473987a70d62007433587471dba39345ae47a7803a19ac3a38a931c9a010c7ae84108cf7368433d8b150f4e48645ab47a7803a19ac85e467b9b42486400e866b251e00743358a670f4e1aa433d4a67905620bc5b247a79b460074335865d0f4e2a4c01487251e3a372c19c8a669b972d946dad06716a11e9e3d38db516362bd41718953155936d643290671625368e90c801d0cd636626d0c01d0cd62b845698da113222b3c4328ade9b4300743358ae115a22b6456b90ab15be18fc41f8775212a08746534c99993219fc6e593572305326642e867f26ad303635e8f4696670b8c891467ba48a2d3a325c44b2305104633d8b388677192c10d8b2916aa2c1c33686690cd63c6400d833b08221aa43588b4d16b620ee16687890f861fd2208cb3716aa19ac5b1865d0afe499a19dc21b0c9619ac5838b29166e15fc5aa865d08221aa43588b4d16b60cec6f8441196c62c6420e882f06d6271c42a8df10f5a18fc10e8b5a8437192c180841104362c0c35486b116022854582479796122c2c4328af8867718fc19d421b8cd619a4336865d043647d43cb8b5707c641ac5998b250cba0b345538d1f15de0e5478b8437239a30142434797a3ea201c18086a90d62368418087971e2e1d1c6da92368f2f010c1808b4f16622a941f1822d12aa30ac7a99295157d086e3cb863f043608748e647978cd639cc33583010d521ac460687970e8e36d441d4c0d96a22d7c50ac7471b6920ee94d8b5c8f2f337c5a744118c9619ac2088b2516662c0c5ac857f05ba20bc45088f50f2e20ec5028b5690772c94599857f16062d6441782dd114223d44648c8507c62a9c0618f691ea60c3c25c8ac106c637b45a4479785ba2c9458a83db1f322a9a208c64b0cd619a4336865d08222bf457d8b0b193220ec50a8797181a2c046238775212920ee57d90f123c22bf418090db09b617cc82682d9211e0e5421b835b06b2036c0ff883b0e622ad264ccb0b13e618fc41f877515f6086c3c58b01188e42524f9caf91157219458444118c9619ac32e8c99140a18fc4218301107e0a44208812d07b21dd416e821b0f16485c455930f16762c3c5988da3083a12e4394885522062722455c2dd161a2c7c4f98a35165a2c8c4e19015083a2ae442a802913922b9c47c8d6f11460d945d085850b0e22aa64cc2dd0c9619ac32e830124da368464c8b3916ca15fc417930c993319ac32e882b060249b46d082dd19321c943a3874d1d1e4c3c5984e8f8602419c87c4c9990560f8c16e83011d1e4c3c59d8aa116623c5c6da8ae91b46109464c8d429d1f010c16e83010d9e497c929882506c63a3a6d0cb1f165636843678043252a3e5a6d0cb231e2e1d1c6da8da0a52b1d3492fc39f24be2742936cd9924da4a3e59d927b961e219459c526d8afe49b42bf82dd10564c32936cb6524cf0dac4aa822ca4cb2c747cc8aaea4bb49648b8524d96263e64552501185964042925c865165548de5ae83e30c4147d650a8797239941d621e9074a3a32abc69c8af69b0b003c0098d849ba7374c5134d85802226da455c3651b0a0c3c0da88aaa3231af43c491f4a1bf1c24576421b8e8e086a861c865161d40463a687f48c97300400e8b550c961aa43588b5b169a0c046da4ddd85aa234602182428c97234400e864b169a283400e8b61003a192c5a68c01060236d46ee4f8181863da47c083129bbb00745948b0705ba2cdc2bf882b1146261c45088f5128e192c5aa8a8914162d6c6ee8b630f5a2aac1f1882b05ba030c7f38f53062620d431986350eb209c412590109bbb00745948b0705ba2cdc2bf882b114223d41f190c315e6350c555464b91a200745838c010c963772864c9891131192e3258c0c9bbb0b745aa8b6110562ca43848b3691a3234400e8b37165230046ee8991169937765838b5505ba432438448d1803a2d5446886a70d521ac45a68b5b1be21e243df885f0ed649dc8e848d1803a2c1c59b8c0116520b745b0882b0afe202c4898881114223d458c83db16aa37c486f90c315e62d9c8c8841b1b0a35946ee81ed1d1224cc13881c111a23b5c8dfc8c11e45437e59482dd0e1135c68eb8d709d1720bc74541038e5a040a43ec5ff10f9427e64f91bea0cf1ca484f4fe385b63f8a5c8c5911721410639492369a930be486f4ca187f6410251bc7cf1a921b0c8338cbf10b2) (ReplayFast.packedGroup 6 0x2f1e57490df15dd2f165e38d71250a01545e24d71a5a64bac3144bc785961d3480887fd056a348434a8bc707a534860408085056a41bc1eb83cf047a047c807441797f21d3402180291efa105c22b8da10af2129c320928505a238c4142828f202a08f469083ce882f1d340418125082e05b46b887dd19ea36ec35087f30ff60a2c9424dbb8af61a544d64d71882e05b420c81250e9a00a414d8f7d1b761e3c5da928525e6490434f89610afa15cc1ec881f06c635c26ddc41716d21d34014829b1efa207440f83631b760b4411a822f250a4bcc535932116d620344088703035536ee5b484cb25fe106409287f50ffa15cc34a862916d64bb42be881107aa0f646b8cceb165a2cec57b92ab15c133ae34489832236430c2f889f705b62a5c56c8ad701ca136c25c87291eb127de4138e430be23c1c4fb498396722cac56f8fe315591a266758af4882f0494041874d00524d0460280f90fba05f440e86970d364bec4d685390fe50a6e3a38417053619a43368689257a40144c18fdf055a0acc5ee87f50f3e433a4c1cd71023e483c470922500ce15ec4c18bdc9ae30bbc6c583d720160aa45ee4d1f855a1fea45bc0191d4d1a2614d866d0cd2105c3a38f7d00863d746d082cb17ba36ec320811f0d120f6411982fd103a035c34881528d133df420b829b0cda19a43a380431eba3684344882905962f746dd811f0c82197468f88b71c263f7c8db9011047a1dd40e38d71242618b428490aa9c273df420b829b0e8e010c7ae866d0cd2368434482cb17ba36ec08f8e12a157446c403910505b642aa882cae915de2bc411687ad0eae26144aa4e138cba347c7be8da10596207434787fb056a0f5c16c8d709a3f2cb459d8af715c2347c5574d71916e446c67590c31ae22a7468f8ace9ae3254c9114ceb90ca2b9245bcb1b15ea107c6b846898f121af4675429b882e1d1c344829b010a15e422b9341116e129c31e8641250a4a8c77a48b78af21d1c2538641250a23841688e30894f1a8489e81890c520524709429b8d1222dc20b8f7d094e401495e829b0c7a19049428d9725450a6e535829b220a07340ea92c4a5a729ac12e8253258b4ad403e429ba0160fec2bd829aa57b41848ab8d8520d639844cd93191e3540163a38ef58742207a253c8b70e8e010c7ae8da105962f746dd8641023e129a6ddc2cb0e8e2384033901103a241bc11e4da1a0c241cc8ab8d8522e239844cd89671e4922de6d0878924ee4d1c63084c70af634fa344c7470106020440e8689116e1f74320869511c21fca344cda116d2301493b8c6123dd105e3a38f7d22062a4c40e8f450be24af432e86690cda1a24802844125823bd420b8dbb140d4b0605891fa882f0bd42d88ef50d7e049c20b88dca00b36148029170a57b440c3a38f7d11564af4042857922c615a469f863d0c824a1447087fd050e33e44fa849f893e131a95ecf7d11561d1c40e85f122062a4c7a292bd088245c492e854ea57b4d0477a80f723f54016009800f0022455c8358f1b133e15fc26d87312009153e59c8b2b16ae2a345288b5d247241cc5638aad0afe136c35882950e6200fc43588df1b7225fc2a786610762258a3d3c7a715990b161629376a573061c0a95003986210bc1ca8691090e368c155930a8f271af412d87930ee1200e401882d164e400c56d52b785ea0e5c43788bb06b54aae7f18aae882f14747f084169a870b6c6a152a383aa4a328c2d285227d3f3e5ac8b3b212a2d4277ace1505ea16c435f92a32309358e37a828f0de130165b481252682218403d4b698102020c5b448b7824a4c8431489ad24ee20346b148ab824a020417a844311560f5c7f0934107a24a1495a8ef500f61c0c0d189ad08d2105e03184168a7f18fc45b8c051f9e1004892853f17921a849908188910b28bc4098885229541f66c290f11cc245c478d899b20d63e143244a8593862c92503c2fd024e003c05a907d04650cd65648af716a235641b381bb05b60cd2453ca0714922a1445349ff93fe290453e88a6a55300f401c85eea5372b7c57a82db15be2bd4556929586d235d2947c455261549b616581ff048148865ab8b4f0d524882882c2ef0712047c11947698b220bbc4098f3d007a049c3b4867d220a003c05a8323046538563608e14846708cc1ea52678ffa1fcc15782d6a4a7202402d416396562d3c25c8162a48b1ddc56d523781e6327a910c72917dd47d616582409e7b0bec79e51b9969e2d743948bef0097012c16050678b22179c2f4807720cd16862d0830ea247232c0e04f5d8e963d72881c3971bd94236317908d0c513c2678485eea1030bd42209080a1f32c545678ab708b22c5a1b2c36506da2ac2698c3651a61436e0e886f8a17b00fc061905aa0fb053406c50679f9a18ba826c28d03bd41262c885e700ee189280ac291082d40062a184ce9fe300e401d835c9f6b343c1e74f978a2e48843164f47979619fc683915685cf0b9c4394ed385de1b2c1318f7723721f04008812507aa3b4c8054769824e20343b48f470c5d3dde3e1826123713d1e289900a9dbb01840ea89f49d1f23744d04e738e960e748004e4d8dee396437949499906004c64f8e611fe225226e5cfe104cd368e17a8358867b137419e4da18e8e3032683c681197b112442e4c25979619fc50a90491b0921be17a886e980b)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x21427880810b7a1fec3f9865d05520b1c3668ffb250a3f542f888ab0a9d08168ee8b48839703640fc8f7d05360ea40e587c3056a0aec15c868902c60d9488d84591726337a0e5c0d903f23df414d83a9040a072c220816306ca0ea47be81630cba22ae4328339162a1cc455b41cb840a197406c808509e207e47be829b0752072c2b9868f103a1c9430b89610536473432e80d9010202140fc8f7d05ea34dc9608dfd1bbe0d840f0833916b22cec5648ead155d072e102865d01b2021427881f91efa0a6c1d488ab0e4a185c0e5896182c60ce41b241cb810202147be82f5258237f46ef836105620aac1e783d703961fe230bc26126721b347d58d57024e185a455c7fb0fe60aa416386cd1ff61ea480a85390a860f3c691880f10220bec99546cd8f1a2ed4267811f235a185a344c2f506c2132e82c83d6840b03640fc8f7d05360ea42658725040a1104159816306ca1b343f5868912c215cc3b686a72236209c66f84b910ca2c545878d25159d1b36220836523fe403c366420589961c9406c808509e207e47be829b07524d0410891fd0c2e08140b183650d9b446c22cccdf10ca2c5455b8acf162e116457242059efa20a414d91cd26820364040808503f20bd469b80f723f60d842d882b1040a1b3425483cf0c4a0f6431888ab165a49ac4bb48ab915626fc4bd870323b62c944e18fbc91574a8441e877719bd1c0e4b7897b1a32476a108c081094e4a1412982c70ff20af402a8e01079e0bd410844cb81b2021427881f91efa0a6c1d484cb02c60d942de857b099e1c0c15682b70fea1a24455896192c2446a455cbb50f1e22ac3208599227d258666f8b9310ca43e2455c081010a288c3c7807d03be1b2c8f947038b7a15ec2658f7d0e06221634a881c8e074b4c6b8811f00ce0b1c3fa82bd202a38041084617989a288c03e45bd81021fec15682c7250a129a265c0811efa0bd4220934101ee0d8415882ab079e0f5c3fa81cb823e405206cc1f905363df44b084cb01b20bbc0d381cb0fca16f422b9341094e18f4320900b1f6a4a322dec7df1cb21f9404189f709e21f740b68ed32672288c350900b00f616f494241cb853607e406c81a71efa258426581cb0af615e43f5925b20160bbc092870307aa19049428d0f04b6365c1c441cb85de072c30b8457268233ac25387f90c7a19049428619851e4a3230bc2ef0106185c0b686a10d4618f432092851036365c94681c923b1185e09282ef19d6362c7f083d70ff20fec94289f92641072e7699339201e402c99e87f9268e115c16b85bd00f5069e1778f1d07222e446c485b10342221206ccf7d12c2132c0d386190fca1f7c4558457010605b43ee86a116d2190494280d90c2e3cf40e5807a91573df414d81f912c2132c30c87e50e4a22ac69b8d210ad21f0469f91cd0c6219040c486a30be23b6c596897792ee2d4230cc3a903f20a6c7be89610c32058c1b281a708323bd2381c12514d64c844d686290e0620343b64ef590ca407230ccf7d05ea22ac69085791dea1fe416b828900c209fc30c4ef58af23df445582f5201e3fec70f90150c3306241ea86a10c36186492885b1094a13ba0d3cf7d053607e44b084cb0e4a0ea49a08ef50f561f944fb84a70c624a1496e81a702c60d9492e87c12236337c25c8d1912d625cc5f88c852502187a0d3c2f50b6203dc1b081a7041d3bd67be829b03f225841d48ef502c640141b2cb59165a2c745a88af715c22b241f4836505b63c12692c2db1a49387e70f89f900320044808c4ef24a1403e9208bb4a00b0ea476d81629eb315fc43f4ef59efa4d0417a88ab19d6348407b857906c2129c3fc820f00aa38024b0c6690cda496a265c1f905363df477a8a931eb2115c041812512c21f745b48ed309962dac03d92ff250a402c2de496185de458c2bd900b07aa42d4142928512c21ea27accef515260bbc0fc829b1efa4d046758f5913ee4af42bc8e310f82129c7fd928501aa48927acc2ef1c1e1fd4805933d0f523fec14783889deb07e477a8f7d053607e469b88ab1a4215e48b187ab0f823b6c7098b2c9a6f2ce45958b4f15be2b1c69b8aac9e0f2ce45958b57212a2d3a690c99b1e3619248ab8d851a6e3c92675c2d704fe0a241e749f7810630143ee41f99efa1d3402181f90cd219b492d82cb13ee0e7441282410d1e0ae43fd49f79efa00a43a681f90cd219b492d82cb00860a6c4fb8fdf178f1fec5e2c68f103927de165866d0cd21d347be881d0d1e1fec3fe906f1a4208f417d8417851e07720fcc74d008600a420b8081059627dc1ce8241048646dc0fc81cf268201f450bd285256927de20b82cb01021d34021802905363df44fb84191fbe46dc80887fb1c1e08f41208573035a0a3c1b1928500ce1ea408f913f12c215f41ec881d19d62d645968b1d16a22bdc57084b90e521aa450b49f7882e0b2c04080850e9a010c014829b1efa207440f8363178a047c89e89f7176a40545e3906f209e08f41479284978f1fec2b9869525a60f3c15e82d903c2366441491cd178e3c1c5ac8b3b16a212e43948d249e0f20a48e6927b1c8715fc490890302de0d0c0728a9c93ef0b2c04080850e9a010c80887ab0f8641bc6908829047a0b640d689f7165a2d94709ce4b1f9d27de8e6927b13ee36869258b0c93ef2f1c2bf88a111ea4a6c9a9841f13ed) (q (ReplayFast.packedGroup 6 0x96c3c7876c8b3f45ec85640d996ca2bd458d841f01b1158e0938a6b2412365a2a7c5970b3200ea277c3bf11762f4c38e403b807600f438f44a78c4a18a409283bf094200f222cc01300224aa21f3cad705b62bb21f2cb2d15c22b24557805b16a10f163ff8802877f1c7c837871a81571d14275804101550d962b485650e35058e38e856d0e3d02ae275803b0e3d0076025866b003a14fc42c87ab1c3a1124223901b0156309433f86fd1e8e47e40098649001e41ac83985cb133d02ae025866b003a14fc8068e1d203602ac33f81628157012c335801d1c3a11242228447201a216480d80431eba4af42b485631a7e02ac31e8641250a166495140ab8c5e049c1e480ab1025058e224844708323c9450a8b6d129241cc8ab81631335065e0cb8c9f256d065e1cb90808097012c333860b032e30c483341978096199c00e86670c16419c3338591215a01dc317860b032e35ec89e83478af21a8a19cd20f07a90cd67ef8d1f08ad086e3588758834f2cb459d8b1d15ee2b84557816387d23f8a06ccb391656283c5b28a8d16362bd456f8aad01b229cc2fb83e707ca240c6378e0b0dc5036658d841f130502ae35f86c100fd017617e8c3c80972054025821b003a19ec3d3865d0cd219b41cd8d2f068e2bf45818afb161643c458085f30e521aa43dc8c4713b9012e06c804b05de38941f8839b065601742178d2f0086483c1ea8d0f0e9a069a02ed20f16f5012e06c8f7d0752012c20c8433085e10c405580d702c634840e584590af201743e0900f06ca0a6a02ec205239a20a419a8339194e167c59a8af100ba2aa2055c7470086069c05585790cd20a6c0fc8e310f3e23849428187209d02ae0558d84853715e433487fb05a611dc94286a08157266c8ab906b1e4a398478d80e50bee030c1b4803f05b607ac82d404b9efa0364055808501020a6c06b8d37077e116402587ab0f8620a419c82059726081219cd1cd094e371c68c896b17e2044c30f404b81b202ac14d80d7010a02047be83bf08b234dc27882cd06721c9430b91cd1052153c3ba87eb066a0f142408363093e167c02584ef03c2091415e459fa1d21eb46e343c5a39a0cd43ba83d922560fcc02a8539078a0af40f085bd0cba012c8748621194d012e8e6859f094e371c0258d18894f2cc42bf84a68b7b473419a869d0c4a17c42be85bc866b2d6459d8ae109b60cd22dec5bd21d2329c42686219b8e1eb431045bda39a167c2538dc7097242644bc82c0894f2cc45a48ad7094e2bb22cfcb53166a42545a543c584ba0f1498e862c8a9f0b343fc857b22564ddc0c386930d32019c969859e877f0e548018101268203da19cc2cd1c1e1fec9bb869b10390a6e166874717ba4ddc0c388e11c222072055cf7d01b20ea405587ab0672035c14d8163039627dc69085790ad21f0441483bf0e4a1f7c3f38e59251644ac2428481030e0d8c033849f0b3e091422c84ef1c2511665738ad105b61162277d1cd09de261c2a787588b3f3334908454fa39a39a43bb8b3116922b5c2bf84a785b621fa1dfcf7d0156036419c80d70536072c4fb8d210f8220a48e685690af20ea40b187ab03f238c43ba83bf09020d8c24f84a7130e1d6412283cf102218945b8881c894f47344bd84a717263ef47e784efa39a25ec2538b930e05129e5988b4915da4b7c55f449f9c4e2d2a1dfc9a308f6207a19ccf170e8e010c0d38f450fba15e433481f917ba38c489582119c0e23820fcc2d3250a1a8423f881e81573df406c80ab01ae07e4392829b0672473441481cb268203e46f78d210af20d943ba87ed1ff6387c108912b079e120416c82fb06c6206c03f869d252e18c49288c3709a211641df833488b32c7c5928a7f16450efe8e683bf16622d246118f58877f371c71387ad21210846032863d04210d962bc8fad1cb24a1495a86a109de061c4ea80668673035c99c9301101e20440e58715180a348214dc2f5072a04041ac905920f507e605580d71efa312c0e5934103f203e46f78d210af21fec3f982d3250a1ea4108d2b50a1e40420fcc1cb180a34842bc900f0fe5072e334866d1a41035e3a6804324bd02ae78b87470086069c7a280ab0af644ac0e587f501ae0b4c50c81d705f60f3a0e5c57b22561e7c47087ef250a061c08f891902a5035e3a38cf9093e1bca055c7fb0fe60b4c3ce88e1250a44ac0c3811f02a61a844d680d7122a02ac3348a06834f0e7c92789d081b33df414d81f901b202040e582ef034e08443e182b505760abc8e683cf201615ec31e84a70cba0ce4392854e86731ff44ad87751156167a108c29b03f2072c0d380d91efa084415682b306ca1c9422c83bf0af61fac80590cf1e6206b42de895b239a337c88d8bef12d62fc419c8865109a2c540898b0e8b7b47345958b5716ca2bd456381eb23710efe7be80d903960a6c0fc81a704220acc156836508b21c948ff87751ff6167c1df865d0b790efe15982ef077e348c1198389051e4a1430cd13d0d410efe80583bf00aa14e4315459f96ca48e478344599eee3b4c99c86c92016348c03e43659c1e1fd480590cf1a46018430c4211810a13c422c900b0af6084432e83650e4a185c2cf454f8a9e16f619c8b59165a36d459d454f96722cac5ab8b65247248ba1b2c459201615ec1b2445985de362c1e7811f024e343c1c4436592b6) (ReplayFast.packedGroup 6 0x2cdc2bf8b5b13062d5435888a312222d8477e890306762b743358c0102aa2a245268a0b08360f7438883b5158a043c2f98709169a074c42c90b70f5630120b4c67f1a7e19ac0b48591198e30dc22c41698c9234fc0b48991208621a458b41699a7e314c6b18d570cd6260c6008d3f18a635c4324813f02d10c2e54d8d43159905a64198e5510b2356c3d5857f0bea05a482190f1190600448358e6105c622ac77e89a906160d8c1ba8c9082d305a457c8ae50d620b8c490897913520c2c40b8d86980b0b8c2bf88a3130e2444450894712422554335908d0c5e18a424585090c624a143ab875d0b5209b441b877d0492092c1da8c050262346a648cc911e3535c633589eb0d0241826b1d15720862c3a6adcd8520862c326abcd3f18a619fc6838e0d20c1314e4348648933f111442e49918026003c008899e8c9334fc33586490b22331c42c8c3708b22f4c2b490fd18a618bc2228fcc8c9319fc32489911caa34fc09f898316ba2d5c35890ef20e61a0457a929f134e292c8218b1a94970dc418549918c9234fc683867f20e5192669f866b22da18fc42e89ad17a6192462986110ad2327a324c9ad1a7e19ac09f8983149632bc4c8921920d636148ab8013002219245118f250bea04a439389a71022427c40c49ad8cd6217431f817323de2f244d64d3f8cd645b415d885c9a4b1aec8c74c9d8d562c4a340c6811939348e93a83889a3f12842754129801e4234843800f0252147268ccb0f162e2e843558ff299d72c7c57d8ae71bfe40fc5004cdf9246174a666c79f0fed311e35d873b0e3530f60fe905c986f16440bb81730aca314a22cc00f08b130960d1820c984707ac11243b7970e21cc68d88bf048e0f7c08a83b685030a041334c138406461a280c0350062140451c4c0591362e1c07380ae9447455c0078013002243c43248f250afe288c4cf4bc789722d325dbc6bb21a5264e4c987ba972327d40e8806696db1cf435d83be96d31204243912b22860a440a4841494ff1cb43998b4894471aac4474a158e4e08f412181e106c61c1c62d91728acb15943174a0794c23dfc52e41c3838608f411f82cf07450b1e1638ad693f32d3c6738b5693ef2ce45568adf15ea0e0c6fb49dda59a432c54b45658aca1284846412980c6144403d812893ab07347e3493d96ba1aac5a742c795da4954163413f90de04fa473c1d51d99186644e8920827f19ac4c186190b1618ec312893d24fe3834600813e8c33162c335863b0c4a24f430c89d50af615e428e8d61176e1f3494b817310b905a68aa8b14827f27743e58d5b027e05a46f9857b0fd2046421f8067090a100c47349dd8b1618ec3128bb710be0a6c6b049d5927a04942c5863b0c4a18642bd85790a3a4a5c22391d28c3324f431d861889f3134427c8f0893870b3c71542d185a2073c12149b5808608f2473c58b11ce18a24d1c2d104860a3c3fb46e98dd239624c1c7c522d925de35d84c31c2a204c17e803a92c32d6c5a6877716c1256e3068bfa92930804390491985de3d541fc828107a923763a2881e9157003c0098036910b4c9487840939ebe024c3b7486f8cd61bf2049cf5f01261dca401cb15153a2c3c55b871515c910462088b568fff024c72c4003800645423f5c58b0c8a304c42180031b4e170a3dcc0b702111e9e38a84db100a376a38ac4db03d60dcc0728d2921c91c0e3e98e808d9b13ac1df468997c63a9c0eb8065098d19ee101839720e2378a310cbab1559158e1b284a1077d0cd68a58a2e84171f4c3b9419780ba341c02e801d0e822f2c33f87c52231036606c8ad680bb0074055846d0d8a1b1c361805d024a05ec2e5405d80ba00743a0846d0d761b1405586670cd2065c54981cb09d61f24105872080bb00743a0846d0d7602ac333805d18e230442b181ca80bb00740558741178a19a419a8621001e01741548c428c4300742368a4b0d8e1b144d08f6f1369187e22b82ae8c2f2f2446e45cb810201ec17e82ae8b3f081c00845638f920b346218e0f0d264dda13fc27f04cd14fe53783e488db02ac00e874106a211b4103866d0021129e58d841f15e911b600e80ab0cda1d041a884ef08da00ec00781f900b911b63a0835100261f241458bc686a315ac2b7871a855f372c1eb428b855e0aac38e41f985620ad438e40ab803a02ac40686c50d8e1b0c35d8741103a182c0fc8c7118220a2c2b1807d00f63482145c07f0f8e0a6c9a041f98e82207c29f86c30d8e1b1440681f90ac601f403d925d134907e63a08083010a01fc3e385792682458c22b834f06a221ba055c01d01561d043e3857906ca1fec3f9828b250a1a8431581f922790b1e5988aed14e62a920d3cb3b15c22bdc5398aae81b32c8c1f3924c815700743a085cb01b2005400c82fb040e0044092908d0b22207c40e8dbb015613ac38f8b8103460f541eb846d02da0e84350863d2015036600e85cb0e82153c2b1803b094e285c31e80d922560b4c0d3801308662e2c6f740d9803a1d042e5854f0ac600ec50b84a7034e411c25080d8834f1d0416388851885036600e87410a9e172c2b184a70076285c2cf853f264e20a438d83bf0e3e1f2409281e1208e35846b1881305b20bd440f881d06c61a5c06c80f902fa10640d3927b10ca2c345898b1715ca1aac72145cb8e821ef475f85bd230a285c2c884ea8b7b))) (q (q (ReplayFast.packedGroup 6 0xec0fe8e98805b1f640164147816e390a055cb3115762ba477087371a1100b63a08a9318da02ac00c86c52012128401687bd0e3a08340fc8772805b1d046078a9318da02ac00c86c5028e4024251881d0c1a38340168af7264e104a0a3c7410f8a1c7410682b71c162f1442f40d594de04fc713402d9c1a1d0440e860d103e0d8c5498c0f1822212c8eb802d032e384406a9283223647844258ead064103563a0881d0c1a30445498c6d01560064362900909a200b40cb85f1181e33ac706844f10963ab422891d7081e1394250801701f2207c1b183250f9210340098e73021e046406a83d9028e0e245808a9b15fa49a457c8ab505b20c5c25c8737204d0c964258ead2012134438e81e106422412016c741181e2a4c8eb8e0d103a183463680ab00321b1480484d1103e0d8c2f88c111c4e113c1928e0d0e82303c5498c6d103a183405580190d8a4024268884b0916304470885f11c4e113c5908b3d23ae00b44aa927b1bb62a8a016c4b919a231bc7338097232e18d451e8a79157a396401686da889f2ab45638af516562ce45a78e55007e376c39b8f4f0a05103e0558741152631b400c86c52012128c70f881e881b24f4192c32515da0f763558af0864b201c1ee886506490f768e1841f19390c9654e8d1916250c86432859a863315fc745414787ba166a055c74118da303c608840f0156051c3638daa828f1d047068a9318da3044607881d081e02ac22787c5103e0c9418c83211a1e3afc1b1860d03b240240328f5b051e1a9c406934f0ffa1f645e286950c4a11b40a38b21081a2bfa236c3d5079e05cc7ef444f8e361c84363820d01fa0aac14787f4881f13ac87080851c5502ae3a0881d0c1a17c46368a93181e38346088ebf01564024406880f0fb2113c0cb846d0c421f1c3e4840f055e187c0bb807b1ca602d2207d20f227a0cbc2078055209e05d434346218e42083415582b70562383c670446d8e821f145e5820d0e41113e3a08a930fb2304423687c510b2216c3908677056e113a236c741152631b40559009101e1a9c75f881f06c6207430685f1181e3834608814707b20cbc05b846d24ae103675692170b360f7457a8b65167215fc206459b961e15fc324446d96022bec55a8b09160a47843bb846c828f1d0460887971c1a1d046078c6d103a183475f8a9318223844209881f06c6051c0879009101a1a9c206859b0e42083404282ab18862f148468e268b371f1c3e48da10afe290c8ab866d2119103675692170cfe0b8c4058881081a49ea209d2170cd62b245378b5f16162d44725873705c646d20a3ce111d5a485c0a381e10e3e1a9c06a866b159229bc5858b511c961cdc5df40d5a42e0354481927b13e628046f082e30afe4852206c8650c4103564878de10f2d02ae3a08ebf103e0d8c40e860d18da2a4c6078c11002a0bc436380f90e361c7c3e287c720de0784209840d0b3619b4055845101aa0cbc1ec91c7186e39cc0878e811d5b3bcc7d892929d03051c708cae51c222bda0a3c829028e240c4878f890f2d39ce336862b0d2e05f2734ce6915e9051e73b92690689035690780d5028e05f22cdc741103a183400a82f1181e166a729c0b71cb2394a725ce4b16c9396659e8b450eee2d0252bca57165d395625c8b4e9ca7389c721cb3d16422af47218b409a1b12e4686440f865e3d541fc8e54881b394c197840d081e39562bd92669ca70c8c06a814f1091104e3e28741103a18346078e0d18221f642094e438d5611b625c87371a19104e36382f1002a3fec1c48291082611b42cdc59b239d38363a086bb1c1a00640e6881d0c1a2f8a715c7c722c5389e5218b209c1b1aec706874118da2a4c6ff84a3103e126460e8e1f8632204a70ecb451c2721945884e1190ca2bd2482ca9b15fa2ad48f089049c1b1aec3a0803b05e639cc5fe8a931bfe43842758e0b041a058a705c28b188537fe35d8d9b188d2db662387c716d937f6339860b0bd137de45c810c9be719c434e4def9b76336404189149bbf3f8483f83d09b6b36d448a4db38c12369c6d98dba9b9720b45a04dc7a58e019a6ddc6090b123efc5f44db38c1216246d98db5810605e466c913a9b67245407a85bf002e195c2644da78b1217048be80a5002e365e5f493070bd536161c18aae9ae30d8c6a9479990861e644fe4d63803a2d1a6adc0c30c0216aa6abc1d500cd34fe0cd8e989a0f135426c8b7887ff210441f83ff13f932667fe86b70f09324635c892082cb05942d54c69898e13ac2db8da498a7128461bc3650a3930165968a6f0b550b3e120823f059e0772600d1df00cd006e09f801a978f101c4234a438afe2cba4d6d1432312019a4d0c38305c236ca4c8c1ad04d21a9c36c49838fb2394a455c58d0b1e2682437c825102f0e5c1cf8b4700ba3bcc58e839d15c22bdc5968aaf16160f6c7f18b3b15c22bdc16d8b1d155e2cb402e8b0b07b63e6447a8b7f1aca036c6344711803a2bfa384c13f15fd056e0ad81590681114e31f84528d032c3c2fa8b0c8cd72cb425c8b5082d32f1c594413f827e19ac0b48c8f003919fe5728ab7153a0dcc324cae516262a741718d1882d321bc0b444598f1e290c3fa433b8e7e3f620b4c67f02d234fc3358f19067630dc663433b82d20cec64c8b18867705a469f8f191a0e2c1c3408af305c626b472a813f1652) (ReplayFast.packedGroup 6 0x51403340cd819a01ea691c2db252929ae0648a6b00f50ee640d86091c5e1cf41768d891a8a1bb42ed83b8992f165c64b412384c6048a690c43f087a004268cc47122b134268cc8b6099c31b1427385e70cde17ac2f285e699a744848ca4cb1a1f6453a64fc6f30de2075426280669927034432885be99170a3c0ec4c839022334a627cea5155618045944c2d88660f3a4f3d0ed0566257e21980108b332abc1bb8af6864f16642cb807a80fb05ec6e4403b807601fc2a18545064e0e6403e823b83fa07143a182d504750c9e067858f0b8501f603e803b073201ec2c68c83064e010c3a19032918745ac8ae407d80760e641958329019e071403d86c50b1a204a03dc07b00f91c66461818280ff0e6473791431b8d00ee1cc880f05e20bcc3a1803b0e3228ec03f84c30a863fec4d6831f189d01fe3a1881107320b5403f85450b860c7c468407f94761d0c38c89e71ff60e64033804305a101f603f807d00211c66616831f05e2034406786c3073200ec627871912bd313e2a1895f80ce010c4af47198d861c0c40885391c4212ac38c8043047d30b63618743189e1c0c8838c2c99070e6419592b100aa150c2e14c4f9022163c2c692d1038a00ea616d2b10f7a388237fc78d0af61fca2a7c6c30f7a1d0c38e8c2d1be21ef43a1902f176a07f43c782d51c1e061c3fd85790402004461c83c10d861c6c5ec86c321c6153c37f4c39a25610cc24246ff8dfe438a616c6c30f7a1d0c22c89fd0439306e101874316ed3066061860103760d9c16d8d7518d63dc2605c863168d2eee3e487c700212ece307869e924b3c9c4928b748f671d64215824c854f0a9c3d9889e91d732c428b86790b2218940a286c311d52dde3618fc296db20bc59d8aa7827e2cba511c6ab0d522aa48dd8aa693db2a8455d8b1f00b62cc24dbc13f16852696338885e9337066c106499792162ecc08149698d0a1a0c0084965806200cc5478a289113410c83a80110cea41da200c1bb0c9e34242dd80b7095a3ee21ffc3ff1872195420088428f231af43c8883f0de222162a088f0908b007458847999f32350c572476f8742208236ec44d002119665888f6b157912a63b789f10ff212a42bc851a8bc7150c2dd43398656343c19c43fd87fa210c32c85e3027e1916322805c8cb30ff442088430a8a2ddc17780150cb2322c0338fdb014e442a32cc061029e1b722f1c3fd1082210c2a28b7705de2114142865900ce348c0a7819d0db90fbe177812b0466115c6c5436d9d32128c38f4335827e2cfa18ec7351e9509f6188830d027209f41f7410386ea07ac73f403d934e2dfc0f58375135e2ec43978707100e0cfc0fb81028023004401e412982520ffa008c037189e3c62007c03d1a6a00dc78c80130022003c4318a05134904a64f6879880970b74898403d9a9245c201bc03d002600440078d9b1a9245c401b9258807b00f43a08d18807b012c69a80110026003c4db803720c20c74730803d190604fc00e805d22e21c8475f871f12d2221490b8bf90f5620341718f2502520f6c32e899b18162152025c0130022003c0258997136e00dc830831d1cc200f478d836d12ca04fc00e805d005a40244b48f25211e1a9c616404b8022004c007803d16da346201bcd491906004c008800f006e288c78d831d1cc233844448f250736354c02587250e8e265c5dd9157183641f42f18334977741ac354872503d6136c671897f1246266c38a88091bb5012e64180130022003c01b8a2311123c941cd8d53104a34d4306804a94471d34649488994462eec02e8d348f4f07ac1b382db01ca1e9c4448a8e97773c6c18e8e6105b6004c008800f1836455c4cd860d103a2fec3a3906b132e1aa438a4a23863a398478d836705b60c048b880110026003c4b484251446306c8ab899b14e6240c6158965140a41cc8f6830f016e104a511c0110026003c4db831d1cc23c6c1b382db060200f45dd8b6d0e823afc4cb81bb133630646ba8a2311e90c7664f8c83063a0e541af843b18961d047dd8bbb809634d218ed0611a4235248b8831d1efa2eea18ed17120c2004c008800f193e320c22a8361063a2eea6cdc9a5075634d260dc6091835348669091571a3230660088013001e00f464f8c830e82182c60c4d218022004c0078d491b360e5c64f8c8317fe00f42e38d1916da3482670cce113353686327821c99c3003c00880130be2338460d85fb22ad366e0098011001e3fc417a928e9837162460d4d49827e34d2670c0110026003c4db8ce10be6455a68cc01d1a69338600985f1001e00446704d0b971e193c148883e9a13193c2df4ce19a16487260ccc190e3d32761cd8824989f003c009801110ce218c83089a5140a34d25dfc5850d6e24825ddc86520e52c1606d85e88ad715ac8334a9382a2196a537c53b0a821a82482cb6f01a23bda2f2c5e502f20efa3cbc6bb1b363a5a374cbb1189d0d3e4048383061d0d261a78349121e30ac20c8d2707b60b740d683b3061e091405b92270d8e06aa343c05709ce080c39f86bb02c6304c6a4803b05ee2f7c86e92368cff1a74351814b0311188639a88191776345a30fc39926b9166e0698e8e8a0729e409f8a9088db2bdc228c13f15d5113e37490a4882718347c8440f827e2a8a206ce4b071304fc72c432583360c8651780a506690c5e40685970b32)) (q (ReplayFast.packedGroup 6 0x2dbc5c18843081644d40e582350742182c06a83e5054f32bc710864b0db9072e40e860b0616207c1b18b8310860f6489a80a10a7a1e2c11a8c55078a20742f88b6f08163d8c3ba849f03962cf41b18e270ac61ed41ee41cb98aa02845c19135103e14f45b7884308160e847b1878b046a157400e82a703962f141568c428f6b1aac1638ad51ad6339457d45638d564dbc2b187371b92298451289e315a22b3454b8c0909720ba417586d512d6317c0fb8855150e36f47a887b516f10c2e4258c55103e0d8c40e80a10a7a2dbc5c1884308160f6489a8f630f1608d420c8ead254a4ab4355860b054e389c1858563058e10746e38acc8ac72ad416e8ab086170c2c1eeca9515722aec8128ab086170b1c20e8acd1ad62bea163ca9d159e016c58642a7903a182c62a80a10a7a2dbc5c18843028644d47b187a10f1608d42ae866d003a072c5e286692582382c31686c50a390a863628562816b02d403d40a1814220745c18f630a7a1e2c305860d1c4e1574336801d0cd22f1406ccbbb139a0042050c53d16de2e0c421840b1ec600a46ca8ead0f16485c40e85f1103e0d8c89a908f02920f6409682350c16183405088f516fe22846cd83dd058d028690b8ead0c92423c3ba8c3301b20c2c71e88a31016232444c89111102248c5d183b3034e28042808e2b035a063c13880a115961e6454c40a1914624441d983b51016220448e82170eea15ac1a0934d03c2057c05089b5057e1fbc23586a1011a197480390a71fa60a9c46a82a09b37423c5bf88a11b360b1a71ece1101b21aac58b8aa91f322c9a715c4b90db536565c1853d16de210c0a48d95209e21626cac2fd178a3652710d1831c3f0bf442e430b95c60c2c57d46498c922be25c1c53d0f461e2c11a8b829c233c0c56b4de390b605ec42c4dd9887e12126e4c2dd1b8f2bec02d8a9a81db2c2c16e8ae0807303b401c4dab96422b5459e8aa318322af26cdc6ab269935ee89c8b4099f31094930453d907e21040a8881d0ca6019c14486950ff908d63a3879b1af6207c41f884102a20a2423c80670a8214f467c823524cd2216442883e9af71e6c3a387fd103a1a5441f42ab85720aac3fa4d399ce232fc22e843f0021349e2a2828f176a23843d44c678c96319a692c13f1579337e5618777157d05162a280550289102620489fc99932ac41c18a94881310248604309914225ac4a38bef061216aa633c9eb2086319a645c4b9153d31b63278848908f1bcc37c86bf18c2211a633c675002130b609f8b3c88c303941b984611a71302632e855d15a9268e2738d24915700643608c6690af1d2c6364797803a2d12052ce41002e029498492be8acb1aec60442f385e20bcc03d40cb819601ea17ec67505f90e3e1c78b2c89471aec75387970d12139491e445583c222da1ddc4990f2d0e3e09f8b2085fb19dc00842cf85fa01ea0b1c4eb21c23322056c74316a2306c1018b5f0d560b3c775838f15c208fc1cb839316c62abc0b1836101b60eec8a680f101da2cec8b285fd0e4213440568b0b242e0b746f8834901aa0eac5a340ad84061d0c1678eeb02c60d8460d83bb229a03b48b2872101e202b436390d9055d0eee77583610e3a2eec0798e988693337c4644163859e3bac1c7823f07260e5c5b18b5115c2306c5af86ab04061d0c20c83490e3e1c740b184ef1bb2215c0b98b0b242e0eec2b28b4687772c741ed82dd0afa228c450891111ea0ecc6939265048a06b459681ab11550d2640682cf1dd60e3c11f8393163a2abc1cb8b6306c62d445708c1b0c0a1ccc40c89a90776110c585921706910eee1c782cf1dd608fc1cb8b63072638f45b280430d8e080c3a18bbb077608f41658f7d08a90eee3a18417046a1fd211fc2030e86378c8a2817720e245948a686c70e4203c487080431346077411f438f84060e3c6a98b631306010c8cf42cf84061d0c36282cf071e0bb4838915c859f1d0c10186c50e3e139c59d871d177612642518ed10032306c5a88ae1059e2c740148b630bf22d8c39983ba859f080c3a1839300860b3a1ddcb5f0d56116c1be8e3d10322d944d489a7185630b458582dd111e0f6c06a830f168e02dc1dd4c2d85ea37641b08171055d2fa600c86c71d3122de0b1871f1d3248f445b48eb8f821f0c00847db9b163352233c36705b624042338b9e8ed30bbc1ea466387c6274a2b5c2e31fe639da0a0c055209d029e2b582ef014e198c36188130b12362c0918263241e0cac1c887da814f15ac177808504c208cc1e7844105763f34053832f06560fbc79e88130282076464586c90c12019473a81970a350fbe40685930b221db43b985390a35050604282ef1e7a204c2f581d919161b243b480650a3639d2053c2ef046609841e784411f9a111c04080a70282483c1f7866717d1198e17788eb06520cac68783cf07aa05cc331801091d715ac17783910fb6343c131832f1b16204c364807b014e0f4447580111af601f2475c08320f2115a3edc3cf07aa1f6c0b990790021198e0538141241e04ac2c486090cf2198c6c8456b85de38941f8839b1a1e0cac1e78c2d07aa10bc2188011014e05049078fcd0256162430485eb11d615aa6c5c5950b2601ea6a4d00b064616fc2a085c09a6b110481b4657a24a195c7b147db87aa0f3c0b9845688bb32fc42e87db0d0a00420a2c3d108ba) (ReplayFast.packedGroup 6 0x2966c580a4800b001464c449d825612724f4c5c713d1166e09f859a89eb1cdc27a4a5b905a33e21a3c3472159265e3978996949f04fc43743178b220c5a2e5c1210b95164e6c592be83570bc40d5458f8b2633822c6c2f51a690be62c68f0c8257163417c40cf85ee04aa03dc0cf00f5046e08d807a822f045c03d4121824201ea078c0f100f5049e093807a815302a403d42f98b1e01ea095c2f900f5026e04d807a802f005c09540f9802e03e200ac015025503de00a80f68d134a6c59544a7894e2d9224ec689093a3a9a15ec261057927b64b48cbd006d27ae079809493d3340c84b41ab839a06aa3ebc85d10b61f5c17e49e3962a2c3c54e8ab720522b9246aca4f1c6e01ea08ec11d00f51fae24a80cb06551dbe5338e3916111a16430916f17c10b3e17d82ce8d071cd4862467f85b61aa41b3872b1afd196616d81bb1ddd128e2518ea1116d13be0bd84ee8c8b017430bc60d19e917b602e860d0ad917665dd872086331d141cb83188baf028454c8acb06f62b922b6c745103914f6852863b17310176638801d00ba1d14607431993d215b465d405d8a7a00743a2813f00ba012c02183190b2b0e5c10189e919762fa42b6c28703b90c666cc856d159e2b845668a971c222b4c18c8aca8adb3ab42b68b0b155e2d943358b3b1ace2bda2b6c56d13e649ec43283e3161a2a747f18ae48adb15b4556422f8e3a08bc3fd456d927a2c249418b3916363a2c57a453d9912007222ec53d15d908d600c823487df139c6e043e587ca04fc41483ef242d100658b882d16390fbe09f8645032e210c89286170fd50f96025814a869b111c17e414b9ca22d1207ac3d50466099a058cdcb168d010602085890b2216542c98d8b102215f430580b1181e30c4392882106c60e7c02587410e8e43d41f2818901ea13b41a3865d0ce600440a5908f069a06b40ef80650a36479c8e685631016240c4bc88ff20462fd462e8ad91d3a2ac21a6d08f002216446c588110afa203472f83ef0ac647344bc89c71146202c811891111fe3174212856b10aa078465381ab048a3a221a3c04b181e182c2c485910b2a17b452d816b0d3e1a8c2bd87f115262e2a07ac5890b221654041866f0af203d42f686a30d3a15b423f81870cb615143fc423783be413487f4189955a1174595414b84ba10c41eb910f079d02c6607874d029619bc33980110162182c02085890b2216542c98d8b0afa012c3a0874721ea0eac96d92e705760d1a0a5c60b02961dbc3a68c0e82972ff4025857d008216243058821072e20742c982370bda03cc0a58747002216446c58811101a43d40c4806103be397c8fb834787de2c448e6840116420d341a3845d95be2b1c02d8b4e869b15f46048a9a8313062434f86a30af6196a0a5c60b029615e434e434790ca2d1a0a5c60b029606241a3414b82960d1a11bc4ed0abe020c33f40418b26362c1a68041046e182c3388dcd10b2175c8e5856d08b9175e3389101211248a4832445da40a17b2200c8d516490eae40e8d13104108de6f5885d07560d346c58811101a175c342801110b620744108e5f046e0e821f7cd8b04be0fba1d5c5950b262174342868301624b6a020c45d1b1632fc8e5834d0b2201042c483a1103e1cf424f40419b161d142ec8040869b34e41a685890b22362c408880d0756175c3428683103a20840088725073e10f442d8e5f035a0ff65518b3f16422b5457591a915790eae42e843f087a2ef4008434d9862175c4f542358d82462a050d01724362b3a025c04b14762c0a025c9e308020eac02580a1020a182459040a187fa278c0258401075602843a08235164218242c48821069a369a1fec401075627b2025c401075627b41d58aff08020eac59083fd075602843a0874d046a44cc59e8abd167e2c4456a8b2f154619642fd88f5009607dc7418d7b1a06197437e4c3385ba2322604caa5152a3a340258a9693c7278c8998b02970739dc57f4b0388020eac59049e388020eac4f189ed88162c824f1c3ab01421d0459f840107562c841d58aeb01420eac3a68abd01421d0411a8db313c61aa484789ed152e280638a8ad293db02843a082351b66278c354908f07fa0eac39281bb06ce2a8c0f5803f0e2a088c57e8b6d0462202a4f1c40101421d043a6823515ae2afc5a48b2315da2a946d987a71661273654a84b91ab5102634b8408908321044b6c83f123b194c50448d595b22d2458a8ac116060de46a346dd883615aa200c7d907fa0eac050874d046a2cf455e8ad500b62a8a1fec6dd11aa02841d584011c4e25b43a0874d046a127c55183fd0c020f7246ac3ab0802389c46a8ad50c16041246ac3ab1546028411a8b3d0e9a2af440488050e4a0dfc0dd86dd17de1ed66358d748dbb0eac2008b20833307940cc434d9b760d345c788131bae1c5a200d1330c1a20242be83ab01421d043a6823510420d8c59e8abd15aa100459f46579012201455e8aa315d61c5459f464b91d61fe22b1d1cd1af624822aec283051212a227ac907176222bc4818cd10d5207ac87281bb235e13d478f43ab81421d041d5801c8a7b2b2c5598ae700b62a6224fcdab15d5102e32b8b8e87bb08145a38b3d157a2a8c57f8b2115d63e1459f43c593da2b4a185c88f232500ae5668afb160200ac55a41cb810602043ee40a198aa207440f80a10a7a)))) (q (q (q (ReplayFast.packedGroup 6 0x1124223866380220bf45de41898cc60622265c2f509964422577d113152e0dcc5654aa79d4622da464caa9207a2bc22e6c80b069222042688dfa83131f5c09f8b41194604fc59f802b0b2a1f5c1f2884b0c16183406a813f0d6217340c4836307220e545888ad505ba223c1ed88f5061e0c9655180c31641062637d85950c1618343eb83e50b9a232410b804b0056212c06a813f103e1c943a3818915aa11a41768bd1064a36220c4c6b1042e0c04447818912d63d2c59e48c9827e00a455e45cd8d62212c06a85f1027e173455388c91016248c4408aeb15de40f454a4aef805631c456bcb1117562a8a553c02b211e0b8c5fc8ab28b9b1ac437d802b1096035409f85cd15d607ac17188c91132248c5d889e90cba217c3d5881f0e4a47a22e6c6b10df600ac42580d5027e0d8c553839b211e232444c880b12462ec444089e90cba217c3d58aeb03d617343874aa7842e1ac437d8aa715ca0b8c4014aa78d622bac36ec1eb0db9198e5e58e1e8b2b182c553446d83421652137c42f1b4507c61f2834715da2bc423681f104de2bda0f8c60d13a22acc4ad8aef226e07c43318d8e84df2a6430689d1156600fc4ad8aef0e56116c3d68ad715d20c344108acb1b4e0d8c0dd8f4b095a25ac4ba827717aa08c447f81e90436089c519826f1fba0b0c57ec8e311d92b5e4ad8aef0f5a424c25690a515d5198e015908f15960d8c33149ed99a23d2a236cae510ca11b23bbc60d10491c06339906c854b1c2c1528704881b2f2c6d789ec87cf018c2bd85411fa90d1e41980fd07cd0c363048c3a83e32f2c17e900c81fb20cc07e840d12c103f607e870082ef1cac16d81bb061a23ec47a8bb116fe34144278b9e81fb18344e88cdf10663eec734834702ee1ddc5a981eb01fa2bf489b81f1007e1e9c0dd8ad7197e09da380c347192116d616d87011a850d1e4198b4912c20d1c015895b16690d1e4198c9d1cd20d1c725842515fa20cc5a48961005a07c41f1895b0b6a1d0464e8e691fc6303c56b4d2985fa2162689c1850fd215ec61c4cf98cee33e264ec833068e392c6898c9d199f1d046254c9d90660f9e1a383e686af325407883570d8a1c8a5a5c66f0ce600425a4c833081b218c2064b318e86080c39043e79c96219499743898fea38c43ee434790660e220d0c3911aa505de0d0874102ed068641981a115fa2d248e688331f76183473489d119be07ac1a382ff193a2b5c39280e50e2a17ec26d88091ff10d1e41983471c9618344e88cdf01fa3eec7348afd16922d2c0f883e716621e9c56b4b3183d618347578da70e4a36ec48580db1a510d1e30689d119be20cc7dd8e6915fa2d2489b81f10f4e2cc433883471b4e37bc7c9864d12e120c601f8830992320cc0d045e197763adc667417782ee315457e85b5005a07c441980d70bc200ac59ac1971cb1178641980fd15ae0f8c16e8835129d05de419877519ca05dc2748ccf192234d42f08b35103a258259ac77502ee13a46678ce5106633e459a4d35906633e47258dfd1a27218c4b04cf9887e457a0bbcc9110661dd4672834712c205dc2f74ce58cde19cc66741778eea33940bb4c918b223242672c1790cde333a0bbc77502ee1f1c75b41778eea05dc667cbbb002232be16687f482ef20cc0bb915f166932464198e58983f0b946484b3590c6392a56bcb350eee2cc22dacb270eee2c8a2bbc437087200421c2c2ed1bd1068600e8e5881fb068466f8afd070a4cbc6678e6903422bf466f837f03e20e2c4b0836319ca068466f8afd071625841bf8ccf1cd20d8c6a981f10eea03f465741f1a48a2b5a07ec437087200446a98c3105da03f20d0cccf1cd20d8c3ba8ac7155a0dfc1c2838b15be2c6c4b082ed1aa6041460f916b087203f667280fd03e2415c8f28d8908de15dc2da85b723e2151a07ec2ed03b203f40d08bff01ee176c4094ce59aa60bb403291e5039235147dd8320983f2ab4563838516360dfc56f8363183e333c7348ac7155a0e2c4b0837f15be0e1458d83631aa632ba667cccf158e0dcc5564ccf99be0dcc57e4caf9f7611a407e8d8895fb2aa43bb8aa495f7450c2418481030e2b8e169806685570bf442f41718f8a333a00bc7c50e763b245db82ab1335005600b81710029005e9818171002d2b360c28dd88f6f1edc622467b8e8640ba18cc7450cf60bdc1768043063122e60bb80f68e2338ec03d402b8e2200ac4ad8afa80571c44016802a8177037c05d87098b5622e4084402b8e221d040158c0f15f911560c3908480571c2457c8c4b159a2a6c06185f30afe171c2ce8ae3211e039456683690e2232b455a802b007e1aec22a905a8e231c44657860d103a113c57f4ce18d7e01ea65fc4ad1b4d32be388860d15fe162c7c890a50c764c52653c2691c9932660da88011fa131ae2f98973190a34ca604cc091af5157609f878b0f7e087432a89fd0ca6157471a4c5d82d62452007ce4f030e15bc4cc84850576003a621cbdd0f362824764884903a227f2604c13f242d27ce25c8f6891af0b8405e83109003200440288091d751c2646b87091615235e22d89f30096439a0f9c8d703e52e660b0816724dd2db687d85ba960706143504a9391f23e62533c17922cd045e01c811701690b1632690fb0d1a0b12418cdf70b510ede41883b686671ca419940ab96da02aa50ac6a91429) (ReplayFast.packedGroup 6 0xb742d28b21167a2a8c3248f5315d6440c55e45a5967e219441583e305ba1aa44908e2716222c842d28c7d157916966158cd103761cac2d2831296d700745904b49904616fc1b18e04966b2cd453688650a052cd659a8a710dbe2a24045808d18562d245fa81ad16d629740dd8a7d0e8e3c5c7578a6514ea296428180e525c617ec6a84b6b8e9a0e7c6ee4b5381422a425a4cc7114b20dfc52e48df89b61eb446f4b35966a1b7c5444b3594f230ac59a80c314b12cd61f182dd061e29642ce801d07c60b741bf86491f3229745328a6d1c5a191418cc6c306311b7e43185028a5b04fc51e44938922124a0fac52f0a5a20f207ec13f01fa2bdc318863b003a00b409f8ae100962d940cb8b0b07c603b413b874d149e2abc1b4860b0dbd03f609f827703ea1d1407e4af19c6e01ea574c39711ba00720fac13f03ea09da56bd37700212aee13b8ac907022d8a54ccaf706ea2b22539c73b003529ae3a1801a948f0bb48f14a238d5e0ba445041398c7604943368cda826b04d409c810c8a370064365851a94030a340a68066934b43d40cb876e88930f8c224499f819a16fa37ec2cf1025029e2c48d49014d19fe5d3832088cb1ef43b644118e621bf21a5c8c9116d0cd63048bfb061a369a191c67f12f109de564804b16ca0d2c4ad860d16b21cc413b810515ee07ac557803f0dfa0dcc18685890456417c4108b1d19262d44354899f069a134420883351ab248d4191863112f2260401580a7193608c41a3822508ca20f24cfc57b133d09de564834b15c209dc557895b16b22cec26d8c550e8e2d440dd803f0bf6269424ec73119ae3c7a13bcac915c20d2c62a874716a206ec0258b6512b62d64306858910420d8c5578da7007e12b413b8f1f03d625d457b88ff1f7628cc1f3802b0e2e16c21a5c34b17f6358a1a5cd6315922abc01f860b01aa2cec2f88b2d0e8200b4570853f01860dfc35d89d7116e2324256870901ca2bdc104834b093a204a37ecaf7167617ec37e880513d3202438a46fd96762bdc07284db03d6376c7fc895d100e220437e49e3830a30e23e9c4ad0d9e098404987ab0fa6424c5ac49a5968e12b4852499f8c9a3f5248ac2f50a75146e3b687710ad2146a001c003003923de1e7844308820042071c0e301be2de236ec6010db9232637a819b1d4d222603d832a8faf349456446fd96764d6457b46dd8186343233bc6c50d8e01ea33ac10120b245da0b2ccd118de059436c46638dc217022c6c2f5110e162c2d88f3f14d6049c2c6862d1bca00445b58c8c8c930f8c6a1461d8e7a3a4a2e6c577099a0042065c0cb016916562a78b588b27164c11986290c5a159c0084593824a2ea22b5cf351bbd158e1c58605007e30fa29dd1c5032d132e26d85fb1cd911763608ce0889b130c37b4449832e00aa222ca5f1b1a164a208c5890c163e52054c0a910250d362c4860b215a17ac339891512b213242e043359f8237bc6d2422b8c16028487a8667209203f631d801c814303f4050905e8313019c87d869d0a7616ea07ec0fd014220740c4885d05761f2c3f288f70021062607e81338f9a0bf207ecbc3027e028407e810515d630b41a680a101fa30ec0828821073a04fc1b18133005a0cd2099c02b05c61bec35488030096104455e8a470d521bec36e8657165d03f609f8445167e02844108449031211141a6802b185a04fc354844d073e012c11587d7134a0f942288aeb08ba2aec59c80fd026511763548657186622644918bb109b6376c828445195962a5c5008ab0889b04fc56a80a1103a1d346168449069a00ac09f8aeb157a374c5884189869a0624847434d90b60d3442c4189827e06242b1802a889338246f18f67002111160508bfa881f0614008422b887a10fc00882fd014215e430e4189888a267c42d8cc70cee0bf433a82b509950286228802d08a20624050844b089a0bf45e08010814308ac224908f08a246ec1f2802b03121064425860b0c1a035409f856b0d4e103c0508ae915ce2b2c576845d097232b42eb864907b63faa050d08f07ca127c65680a120a62cba2b5c22b08a246ec1f284490056062420c884b0c16183406a87c50e82354c38e836303c2165454c8aa5144615aa2cac13f15d6062422887410f8a1c6c2688d5306c608ac224908f23760f9401584191096182c30680d50be204fc24f8cad162233ac2e683db1fc616522e6cad31c2203942e6422b88a211240c4860b0c1a275c331922907421aec39e87c520ba3a5c115923d1839198e35d873d087a32b455344518c1604fc2288b2e8ac70b7456a445183121144225844d0cc51146224802b03121064425860b0c1a035409f85630dfa240c4aa8451111238b44f14889909603544448a95207a2b02444c02b05c604fc6cf837315451bf609f8aeb027e2cfc2b184490056062420c884b0c16183406a888905c60f9449086b111922aa44ae80e511020d0437e83731c5a2b0a444c4db0c16212c30680d50be204fc57881890ac6182c306884b01aa1124444802b083204fc4ae888113c72a8c37ecbab14e6278c42b8ace8ac704fc57585f10c161834224802b066a27a442580d5027e0b8c56b86fd0ac527a642580d5027e255459a46fd8dfa19744f44ad792ba22044aa84490056212c305860d01aa04fc171856311122b5a59ac4db15e3295c2e944498312)) (q (ReplayFast.packedGroup 6 0x5542a78b5f0c0a242449184d3013a062c52a8023166a243c2ca8051076d0386559806f155e0b744158b3501fa2acc189806f031606d461583e3061e147c04e81bd193a326c0d68b630e660b5401180c30c0a010c5968819048608f44d3839303c22dfc57b8a8f067e07040708421167644b40ab86070dca20f40c286731f1d147e61583e305ba0c3c559806f01fa2d8c1898b35121e20ac1da91ab083209140c7829f04e22abc7e480c3165a147c64e87188f3f12b42e24719830e061455782d5004606b40218605048608f41c9847b15ee108c0e08b3b225a181c3728b511962238414946e583c229543998819135e269c5d88b7f151e036c3728b5903fa08048ad85ea8dcb341c671451f98560c3c55780c3165a3f2416a848707262bdc28f8b468b2b0b545b181ad0b2a070459d459585aa05045578b630086181411e8da50c62194402a883d205e1eac837859516a227d476486bd039516565b186cf142a16541a3451f85aa2d8c535863b03822cec33386070d3d070655780e50bfa085c52a8023035a010c11e81e1151e242444089231366134c40c8b870e66448a0c5cab300de30ac0c581b791a62aba0c5cab300de03f46c28b6280df2acc07e806f2335055e3c088d080df116c18980fd166a20ac1f182dd0f3e062c4318aab00de055c5558c9b035a06ec5a68c2b1ea62ca41bf830f016e00fc7e48e1b130a06dc28f81c1107a18c429585251b4a2d0c59b8cd31e2636a42618c6909162d6c28e871911c21b944678b551702047498f86cc919f1cc435888de8e331bcc76486a716aa1eb43ab448b8f1232320abc0fd07c60c4c61582dd1ea60dfc18780b7007e3f2470d81af0046243c5798de102ae2d0a0e0c7750efa30b20abcb29149a18ec7898e5b0be22cdc97180e5121230a4491810b09a6055c5c38718836f2ca40dd81b7149a008c64d8f0f168618dc72d883d166e2efc4c7406f81fa218c555818b0f3e2b140e08af306d201ba0e0c39319ad01be43180fd155630ac1f182dd061e030c7e48e1b03161e7c1898023166a243c64d882b15e637842128e8904e231f441e863719360f8c41582dd166a03f4189879f0316218c6158aab1c363f2418780c31652243c5798de1084a3a240c7827118fa20f431880b7158a0b540d683010752147c5a181c1117e239408a815500de2e6480980111f4e35bc4e48a5b16aa08044da41c18b16293401188cf10e6070424586cf13c131f656282d5035a1dd48178043047a41bc0aa88d10f021df45a68c2d9df22d6a468c0231e15062e431831301fa062a3cfc31301fa1e7c431818b968629cc535818b16991e7e4318313035a03f461583e305ba2aac3cf8b2901863d4c1878ac506c637723cfc0fd155615e418981ad121e30ac64d882b07c623445798de106d2043c661879f169a28cc56282d513de1ff43ba883d0c6218ac5a148d1835a234456281bb169a330c3cfc5790f3e38c437c82d3098a43ec727806691a30b541c988d086272acc07e8c2b07c60b744dd831306c6466c65f8c2d15560da4061837f15e62ca456282d50e92335c7188e330af21e7e3cf88e121f6393a2d1c0210c66168c63e8892985b2acc07e83e3185626ec65f8c2d15e60da45554c2d81fa2acc1f18c2b137632fc5a68c2d1dc62b12661c669168530b655980fd05ba20ac1f18c2b13760c4c65f8833233600841b18b35121e326c668830107520b5455580c3017e331c66b85791c621fec3ba8c2d0f82330c41e86db08322d6c0fa8e89048e18da66bc2d50aee121c0c28011008649b2663ca6b168532fe1c18863155d32765358b46828315e471887fb1c660502648c8eb0ed9323635e8e4c8f9f1f3c22f4c7d9eae24825e1cbc30c0e1f846f94c2d890246c45b44bbda4fe1f2c207904e956704fc07e8b4315661f2c3e68011027e21a45de843f16212ef65598b798f9a387a541ca4d14162de2527ca4f16850a2e3f987f50e3a1c6c2bc828b150608325a4c0fd18562d0c55e910d16792ace07e845f027e2d0c09f8a4f90d22c422f6ccf90bc1117e42d843d1a510eee3a4902e86331d2416a8393048503f65598bbd077604fc13b8c2d0e8a17b407e8a4f165a09dc3058319167619ac22f40fd877604fc13b8c2d0e8a03f461583e305ba162c3068b48985b2ef41dd813f16a203f46688b59003a1aa42c5860d0b7602cc40e4bc18c1a00725dec3bb156604fc13b905f18560f8c16e860d003a2cb4656926489df0d442774ab3877602845a34663901a198a2ebcb9f03d63e921ddc3bb10ca2acc2eb8ba91625175e1dd88651566183461583e305ba175c55b8a3306fe0d9c7468ae48baf183418080290bae0c3c05b8f9116212ace1dd860d18560f8c16e8fbb13a22acc18780b71f222af45198b3d1753183482f4ab386022bbc5598369152916965888f1715d50eee5d485a5003a0c041dd8bbd164632b439e86bb1896303c2514bbd87762ea461583010d9e035c54f8bbd06fe2ae21ddcba90b4a00746158d5307c60b741b1839f072a2fd41878bbd035a030c552873d0d760eec60e4ba98b4a21945d449f38c162c3c4f98a9c97532c3400e8c2b07c60b746a9836319e62a722d2cba90b490eee5f1801907752ef61f182dd061e2fd41808a331d6642825d4cc2b16420f8c16e8aa3064a3d4c1878abd06c623722d2cc2b07c6) (ReplayFast.packedGroup 6 0x8dc3cd81b7151908de39d81a903ea2a240b8880f042e3b240cf81d700ca06dc4788a8c811b06a404641f58352012c19b41b790c606da0d4c02d03522a24434886314da06de54881b38f8a117a0b8c1f5151a06dc0b88217046e07d45468047009201a4035806d008a06dc4ff846b15121cd404888a70d5605c40d6824f14da101c0d98ee711b622bc66889af0dae0ef43ba88490c9e313a295ca6d0443281453c41f5808e0124034806b00da01140db89ff08d62a2439a8171035a0244453808f0116345c4ba82311dce08841b18375070e07845328a6d06b210ec0fa446b8122011c024806900d601b402281b713fe05c40d68d710e6e011c036804900d6011403488a71dce236c6688d17063106de0db8a890096383419bc08d151906de0d9873902e206b477388af135e06da141c64f0f3645d20dbc6bb036e20620e0c33703ad05c6023806d009201ac02280690122229c0e08a6105062a242358a8d091605c453e448b870206ec39a831d18423b9a0b8c28315121ce41418a89038229841c0846b151a1cec35d808f0116218c4348a9114da1f140b8871d14d2078400288db044911ae1418a89038229841f4c381008e01b4024806b008a01a40488f4313fe06ec39a8ee711b6236445789af077a17c47be804700da0124035804500d2229c3558cd10db212b46158a6918120b744478ebb062215f47558a7085070a0c18cc04b15190a0e0e0808d94c235c4045808d12b6296453880c30c0204344598b3514d2065c53c427790ca2d4a0e0c28303821b7c54641c184ee02dc0e0808b011a0c6452c810d185226c41de8a7d1a3a29e21dec73510310c661b183870652101c5364277849e29b436f902d1519093e43481a98fb22a32048c09104ee06a4546824f14da21a4141c02d1511093e608824f151106a618c81a91d8e29f20d4c1a9091629843de8277151a0244361821716ee07e40f081a3041a147c1de8a6d07d20a0a1dec277151a02445bb81e10a3e236c59a8a6905ea1b0c0b8842f22ee2a444318a890a760e5408080159c520052141c8af123e023c046837908d6219420c885b152106a624580910d860a0c0fc81a885070a0c0488b7707820ef42958ca3152114ae13b8a8d0d86218c544853b14f1122e3de8a6104ee2a3404886c300da01ac0348049008a011c18989ff0a56122c299851f03c22dda299c3d9011e023446d88af166a247c5348bcf13e210641fa8a6d06f211aa295c047009201a4035806d008a024418989ff04ee2a3475f8b7717b212840f082cf0a3e29a400288da8917011c024806900d601b4022831313fe1ef45308277151a1b0c24581e10a3e236c59a8a6907aa1db45da811f14f1147e0dd808f01161cdc110448b81222dda18cc6c3042e286418c81df051e1192189c78906250c6610b8a190122303437783138d86119213bc091042e1b0c3de878b0eda1dac3fa87f308b20aa429982d7141238d2048c09104ee2a22048c1b3012109de0258a8d01221d04544838714da093e3e781f590c62a42048c0910e822a22048c1f5135e22bc04841f58e4a20642fc85ff14ea29c451b8da1152206be4318a8c81231cec3928217011e022c503822503c206bc40c89af12ae1c94361808b01221ef47978722835f07d40d78b9683eb17c440882f303ea17e453a41f58d86139c39185e714ce17aa0e0c60514b106de0d7881283670e2c52c41af8bfe17e48968a7083232d9491c89f8831f170c256899083170bb481c4157830a1a64325406f84b60f52028c399179900de028803700de275c6b1406f80a209dc8818af70e962abc01b806f0c162cec072804b16ca2cb41b1839d073e2b8458e82db07d234ea028c037165a09dc335805106c60e7440b839f072e2b84557860b163a2bdc16d8b3b1fd60fa40258b6480a309dc46e805080df21bc13b40519ac600de5a3803717522d4201bd0a50b1618ec30682770d9e19147af91c925d23ce4308803716761f4c3ba8f7b0b3500166158ab300de014455d81b70009038630289291ad1001661583e305ba2acc037805115760c3c05b80fd16c62b248868b51062606b464d882b168e00140fa80e1107a18cc2958b2d1f2217c439c92b3103103863be848b16bd0016559806f185603f45b18051159244345a88b4714e60f8c16e8abb061e02dc18981af1d7a295401181ad166a326c4158d1b01c220f43ba8005165a3e4430386f316761a9c30c40058046225c4c68d1b035e3ad405e8921000a3c3a070c313004630ac55980fd00de2d8c0288ac91d7a2cd443d88c1112e23a468d910d16a22d1c53980e107c60b7455d830f035e2954487882b0c6e3ad405e89211e1e168c3598b5f049e2d643c4811502aa1782070c0fd1566466a028cab301fa466c559806f01fa2d8c6c28ab300de30ac1f182dd061e02dc55780c3165a01447c88b4680a32acc03780e116a230ac1f182dd061e2abc0618b2d062606b44158c9b01fa2d8c021831915ee1d2416a823d03c2062c0118b35130a181c59d80e5151e22044d991a716b2153c7648b5f0eea20f402881b30322063c8de875a80a30c4c0d68ab300de03845a8874905aa0f8c4158c9b01fa2d8c61582dd061e010c11e8aaf03c20c6457b80c3165a181c59d80e5151e22044d991a716b2080435d89f5030e147c0878c1d0b6602dc0a981410022))) (q (q (ReplayFast.packedGroup 6 0x132c8208aa4846f1cc408942218e661ce455f41f59a2e2d3c595893d1caa1b620edc35d11720d620cfc19f0b7506de00e90a50c1a067e1f384c882e34b5c583413b962a2c4c55b920d162d02ce81092d4806336bc0184047967209ac59540339656218c596401b8276293400d8a5110c6067a018d27f002100be17987ea8037006c0ed8a3108a628f200dc13b149a14b452a8033146a04ec5268a1d0c0600c4510852d14aa006c522886314a21d0c16a8043198228a41bb803514821ccc60a802e806b0b543a18c42805f04ec52685ff005e00d40b8403390ce28c2018c03102761ce4526403182762934018838b143900c651a813b149a34f451a89b1185200cc5128a1d0276293401780310c063e8a019c1b7145200bc01989af115e088c0d6852d14aa04ec52681db1462011c05941db8a5a295409d8867149906de0178033135e22bc11189b11852269c5bf852d14aa04ec01890bb151e0d0c1a28a2505b2107c62781ad145a28c41f8802f00620cbc05b8109143905c63998efe827704ec00d895b148904ee50e813b06c6006c6a98a44827704ec51c8a350be6006c5228171148206dc7068a24836f15fc01780310186042445881f71ee905c609d8a39146a17cc2bf802f006212e438480c3144a006c0168a448277006c5fe8a44808318040618f708037010400d8a390df604ec3928eaf02e104ee00d8a39008204ec3548dcf148104ee6bc8981046206dc0ed813b03b635e40db8a41130222044bf83b1008207d41b1839712c907d600d8a39008200bc01a81f483b735e40db8a4112fe0ec400d8a39008200bc01a8a2503b60e740facc7f104228d42f88efe83b701045128d79036e29044bc8cd11302006c51c86fb1442076c514839103ea31fc0d68bef1469076e00d8a39008228744408231006600bc018837306860d1411182e3035a08820dbc981110208c400d8a3900821bec019802f006206dc51288571442076c11181ad03ea28a41a1834505c608860158e251462107c2068a5483eb0e4463f8d8883b7006c51c8041143a215c510836306e6207c41083b9145106de4c0888112fe30a402081b7146a076c514896506c60d9c6f68a2083b7010401780312206287451080c30c024cb20dbc041003628e43a38eae808329340cf8041145228741bb81b7144218140ed41b786ee08845208749044229040198035036e07d2110c033006a1c9c67181b7930222040db41f5998a29243c880b2836f00c40198863151e29443ec8a248083006c51c8a1d008228841c581b7144a076c3018a3510c6219c5288a310c9e24145e341db8e5e00cc0178035103226bc4578957176208946628ce30e1a0afc52481db148106de50e838b0e5e00cc0178035036e206461f89af037622bc4ab8bb114820894662870d057e29240edc7ab0f121fe42b98504836f181450e4041943a01045128033006a218c4338a5114621cb48d389af176233146718a49075a2902020c86310ce29440208a30835f0e643a481a983a637720cfc52d14a905c600e8a3c8037006c51e40b390c6294200dc01b149a04fc52a80b314a2219c5028a308167006c526813f10c6295200dc01b0df6315400e401b8df600cc01a8725003629340cf8a410d52338c4bc897f19a2248c0b88a35147a02cc852419f80361d1c52641718b8e17cc280413b94423e0c1bf8a1c80371bec40a801b1479024617282e6811f012c5a1406d8dea12645f1400380da2a2418c806d1512000c52e827714da1d341cf808f0eee0242047c06d03ea2a22036c06d0a0502363268fb2811720341b6406d90ce218c5368221151901ae399881880d31f1c46140498e922f72020c2d5008e101c0e7818113fa061c5b78bc68007140c0018a89008206ba023c2ed080e478a020c0031512140c433852a800702340488041151a0234306800314f10116061860117b5010613b8a6d00d201ac023806d008a01240468a0302760104398808b1f6e2a0425683350121022e034806b008e01b40228049011a280c13b8a6d02762984398892d126a00141188a69011629941ca8f17085e368c4ff81e10a3d022e034806b008e01b40228049011a280c047808b06ce308a020c06900d6011c03680450092023450185f1186229940f58a6105b60d9c047808b0e62089446c8bf116fe0d0c06d817114ea01042f5881d09a21d1c67189fe82e32994034806b008e01b40228049011a280c3d38a58827709dc536813b0be230ea09dc27714da34bc034806b008e01b40228049011a280c4ff86a90e5604ec53281eb04ee29b40d48170827709dc536883300d201ac023806d008a01240468a0318963c5c618872513fe17c4354819f085e06a453a936b02e2136c49581e103ee2ffc06d8a790baa197409d41a9861a02420cfc06900d6011c0368045009202345018f1713fe1aa46258c310be21c94176839b042e11a45e881e102e20c3433f417194ea4dac26d88771255024600e8a78811b02445448319012202345444091835229840db8a6d01220fa40b84091836e29b4048817190d22a32048c1a9042e05c40cf80910e76203c75386ef110902460d48a6102e2011c036804900d601140348091114e085c0ed41b7835229840b8804700da0124035804500d20244453821703ea2a240db81db93fe122c54683e9033e076a0dbc1f51512) (ReplayFast.packedGroup 6 0x2c2227ac05312890c8e35483231a09127e87d85c488db2c6c5638af516ae07ac0508b6506962d3c56f84f51a550d2e5d4849f0d7611b40508b6506964a9c253891500290d2e24f89d706c62ab40168adf16561aec39e846d1636373c59c808d032e00ac1ed82dd1fc63fac57a84ad22060d2a24fcba90f2d126e05082b088db028400a846d089f113c62a446d9b9e2ce4595801d032e17cc39e86bb1c5a3044563881f18962b7c45b8aad06c62bd484781e101ca42f2158c01d0029083e1588c248337066c107446b8d7e126c37842f185e2298a1fec79d0f490f763c48ca68673238c1f441f3817a031438c416588d607ca0a3c0b70f3d04a610a84e30f861db2047cb431622219c1538b46811b028400a404186fe010200ac5a5167a02340479137164212e461d85f105fe389c5978c110e4a2a8c1cd801508da2af40168b3f07ba1aa47fb81651259023e0478b45011a0054015846d157a169459e8ad516920b74481812911f62e8c551837f028e01045904147802a00ac01b846d157a3eec4ad8f328253023c5a28015005611b455e85a5167a06ec5fa837f154502360478814802b00dc0478b451c2600541fa912b07b20ce456a8147006e11b455e85a5167a04a4046847907fa1bfc6318741167e05dc166820f04de2baa0bbc6a906ce05da1fec46d157a169459e87e718aa20945518b210c16290c02d408d8f1a15ec478846d157a169459e8ad503761fe448287fd11d606146c98487103602341fe4129a2561e34219843108de23ac492401586722b542368abd0b4a2cf400a8aeb093e1dd4094841908ce2cfc4ad8daa825300dc0478b45002a384c0a3849f176a061c972878f08da411424282bf0fda04a45bb8b3e893f00dc0478b450672384c0a3846d0b4a146c494849f086209846764929806e023c5a28e13028e23ac3de8433030a2cfc24282bf0251127e2d2846d028e0ce401b808f168a0054709851b124a0afc0948b3f12b6127a094c33915aa11b455e801515d60d9c16d88f10b4a2cf40dd81290d5207ac10f88db19a23aec4908f1f164215f4256860d16d924963fc85790af6278c008451b80ca0b4c12d851b246100560478b45006e005470949058e821ef43fa4015872a0404217801522ed0ce62d2808f168a00dc2368e1305de0e6c1f88e25226e0ce20a3c08f08da169472c890515aa0bbc4928b1107360fc489b82ff18760cac71385f1028d24960478b45123f219401b4905811e2d045a280371c26169459e808f168a11b455e88f11e9625d447f896b17e200dc4828b3f12160b0457581e1072a09ba482c46d157a169459e81bb12b62c84551837f24a635d2478c46d157a169439b8b3c825300dc1f290f5025239e224fc46d0b4a127a236c04b11e22cfc3a28617014200dc5a28b210b4a322456a8aa3120a182c597804308da035c5758967162124160508037120a2d12478c0a1006e2d144788b2f0c1624164e88e1291e3185c59080a1006e2d142d2909b167922e67e088b912e1205670e8036811f205404745a5902a16940478b448b4b028401b85a51c2523a620f87908b4b20545a18e2d0b4a2cfc39e89d7184e304462583630be223a22d2cb431a5e2b545a18e2d157a116c55188f1165e1e9c2d248f19b9e2d0a474cad515d60b6c551873d0d762af462a8c0f064a295c45b803f03c2416a46fc2ef1ffd236635d8d3f0de523461b98b9e91871e8442448c1a1ae01ea45ccdb51b750bde0bd90a2820b183408241db85ee076a458c0cf01e235122a0c5411f260d32454c2f1239d229e03d85be913f1b0c3e88772913b021404086cc913704ac2c482090115225e2a9812a90571314415455383fa2fa21a9c0cf06a602d2143c061199a0a1c4fa454b8aa6152c282489591520c32449cd5723c922462688c72910b0344938487b81a211749aa806690f32034897812a90ef036c74d4875922e2eec854801090e713142a3416b8d3e05ac6c8486f8d961dc242bc607167120ae3ce86f8902f071402847eba01608ca3e9c327024e18b23e7c17111411e463bf877d04ed1e1e73d8ac526b62bca12cc25900cd1dde22983b88eb7340c59f474b95a61bd454b4719883e09da384cab9153e2c7c37ac7310de9195e32b84db0e121e9c8ce86b115511c2626d8a95158603942fd86b106911bd626d81eb01ca17ec1b98ddb1ff225744039054873b1d341ce87768dcb35b44ed46dfa256120233fc0e506e60d12048d23910ca490a00dc01b0121000e0018a828ce7000c4c740e38036000c07146658006006c49246458006006c78746398036000c68346378036000c803427d800609f21dbc00300360eda30cc01b00061992308c0032365180600d889c8bd7000c3c343c780360f1a2d1c0030c710f2e00d83ca875f000c00d83ae8b37000c00d89628b2b000c00d93608a77006c7fe45338036000c7d4452d8006006c7f7452b80063fd228fc01b1df5140e00d8eb48a03006c0018f268917000c00d8e9088d7006c43c40078036001a234c01b10e9118e00d8b8888a7006c439441f80362e1a1f4c01b00062dd21dcc01b0006227a1cbc0030036226a1b6c01b0006118a1a1c01b00062252039c01b000601ca19bc00310f50c66001889680a7000c029430d8006224a173c003112109de0018d1a84d7000c754424f80062eba114c97b0452)) (q (ReplayFast.packedGroup 6 0x8ac18a81f10c1a20841a283ab15d6104c0db831b110d0d16191822b0c1a07c489b8a2b15d50cd619a88b8864708ac2278aea862b0c5c016895b15cd0b1e17080df01723c42144c4b10da908ae573802d062d051e0a3831484230bb45cb42059b5e2f2c0088969197906864db919a833f15e42bd936522862e6c0b68187117630020bbc2d515460e0c1928b210bfe15e42bd8a09027a45d43188699090a15dc575819f05b605dc4d4419f870620648d38733167e00d459e4177964231bc6158ca91aea2cf40d68749108d04f62ff87750f161e6c5a08b3d0e661aac5ce881882770e2c76740fd827a168a06bc2db054503261c6857b0af215dc57d40aba3aa27f202ec74905aa0844817402981ae028401b80ab162a01743068827175200a45898ab7040a06ec06480fd162e04ec3d6896b18be2fc442a904110d619744488b0e81fb18345d4830114560232064c0c90b160232064c0a1006e03244278176819300a455b860d1d1a00fc410836317522c4c0dd86a9014200dc18083470f06032401580fd084e10a446d8979044e1edc1e5417780522adc5d48b130d5224044b58bf120821c1458784d12342023206bc0a1006e02ac58a805d0c1a209c57280d7156e2ea458982050d5205dc41b84670cb2213c2be832281af185c02e40c985ea38dc064860d0b62067c326865121f61c5c5da825b0b823cd41eb83d508860a2447584a8819318ec85284130b16163498a40ab8142247a02ecb6b005b167424d802d014200dc43281a100ba0b1c5678b1301922c5c1a38ab7053625cc64289f312ea23fc2ce8741104a0d8c519836e80bb028401b8865005a0684064859d00ba2c42016c1a1005a2fe406b402d869608ac016857f06ca2b4a016c22b069603240d08347014220cc2ce89a5011a167400e8ccf0b3a065c015801d014200dc055802d1c222ac454b8acb211e2bbc212905284570d141a580c903420d1c0508037106616744d2830107ce0f141bc8839011a00740cb87411aa600ac625836301fa08ac4818aa525c62bb21bcc59d06960d140d0830107ce02841bc43e7834216744048e2708920f9a1bcc0c9068e20cc4d28379137e20f41f1836e84570b742ce822b18662284642896b11ea27340dd8f5319161b6a1f3c59d100a15fc7358c51219a2a821bcc94b0b3a0f141bc8fe715490d16046859d06890d2e2ce860b011a0d165fd801c84571aac554805b158506862ce81a10c16309c24d41a18b3a041411580a1006e2194419927b153a0d140168acf0e8e0d2c35d88b7119212b47b4895111fe00ac31382dd03410d2e050803710ca08ac54e883324f60d140168acf0e8e207c1b1859d22062b9416d80e51a76189c0cb83e68457167424d802d045503262ce80c906960232232c45312750f9e7168b10819303241b2c02d06890b1e050803710ca167401688448517006c4a140c98b3a126c0648d52845f0d9468f40c9845e03242ce8833011a1ef43618395032e0a2a117c0c9014200dc432859d159e2c4c55b874116ee06ec39b81e1058e2a7440488bc8193028401b83450d861d1446e8cad103a182c3de8ebf045e2f1434a90e10192384a0a7c14f0d490de64b7894b11f20de44e681bb07ce030c1bf85ad001a0c5446b8fcb07d618da1f3c1bb06f2167464587371d8a16b45f786ad0f061e0435781f2853712e439b8e3e85171d045fd860b07ce354c38d871d05163fec14d8019094208340408e0b1a962f1434a862a8537182c2ee84eb21c2058c14d847908fe2dc435043e78d861ef45bb8ebf08b20f0484e8bd884571aec39e8c0f189608aa1eec1bb1a450de601280210b590d2e00e86bb032e0d2a1b7c10500550d2e3c483dd24ee18721a2c59d09350c5e025801485630d046a78108845738b439e8c55094506863cc8f5322062ada0b7c45311c904160cb808c814f04841e840158142005408280a716560d2c5a78197005605bc56f82dd15d22b1c48d873703422d740fa897511fe3e1c55641a186962d3c05080a7020a2ba4563873702de246c0cb802b15be0b7400e8b2b1caa26945b286c303422c6c953837907b6289c77488fb12222e8c1d98ec5048a1dd423241a18696029c0828ae902de33a469b416f814e00740d08105814e2cac5568af5020a2b1c0b7860b25060d2c59c86f516ae2d3c60c822a820b04143a2816f0be22bd41a580a701422d943058b4500ba065c18b86c30056204c1588cad16350ac61718aad167203949418b2b1caa0dbc43889531206242432e8c6f1246220c9658ddb099e4cec179416f814e0284158816f045700b456f416f95ea2ab40538b2b06962d3c60c856d158d041605082b1014f256c053822b07cd029e1f38609103a1d341a583e70c120284082895b11720cd4326834d09a220842538b57169e1ca457a86a9155a2d94563837303d605bc23682e31612029c872923913021b94440865d1d620d1219ac541066905be0828af512b62d5c0f58aad06e60f9c45c834b169e1aa40508b65163605bc3268907069a2ec426890e487cf041457a834b169e256c5ab86a9155a2ce430b8ac713d21bd2082c34b169e256c5ab80a1155a0414014891b158e00fc1f38b39262e17ec24e84ad214a00521f3c029158e0d2c5a7895b1f762c6c082891b15be18345ab85891b4e12b41f38f1f0e2e25d447f8a270b62) (ReplayFast.packedGroup 6 0xbb41ae8ba71a8904563658d0081d30bd42d88b970d8e1b142e580f122a60d82073c45d0dce4ca2058c6c71879023e35f844c811b1194286407985c2114a027c2ef009d00d61f882ef065e0cac1cc81d8806300c488f8968806340c4018401f871a0bb41ac400f811a003c00f808f15d5007e00f8ad5001e2c440468b4310d2113a00fc08d1686003c5888371006a007c4fd886910ce2d145a38c8f167e3df457f855d1682302435880790bfe007c6478b3f011a2d0c0078a4b162101e620d83db05b626a44d38c2b121e2dfc76a8d6518ca0c3c0ca83b5017a057c08a8921117e16042294035801e02341a28b21006a2d1c5c78d0b137a193c04680b115aa007c0078f63054e323c85f822b1b422dbc5e18cf115d62cfc6048149165e1a8402183a30cae1fbc03c40b19642003c588808d168621a48998b44811318145dc401f801e2c440468b430266007c058885a803f02345a180b1027a0c943388b2f056e2cf42238aff08962bac171800f16220dc41568295083219744fd87330bf220644d489af134e33444ab8bb116fe07dc6328bab10e23d4407480e7003e086455e8743167e1d6c82084db0c2207b43008551011108660078b11011a2bfc4d48c2b144e2b543ec8344803f3d443fa87fb0eea15cc172841f08a6222c1dc84d70b9e1414402801f04321b5a15bc08d001e2c442258aeb088e2bfc15b82ad176e464459f8b410d62136c91a8abd0e921fd43cd8345949e2d12192c00f162202340998b42827b003c588808d16860bf4099c867168d02c601a8133168d00d60078b11011a219c5a1400f827a00d400780b11689003e3f087e30f422dbc5048655001d081615d817b82f615bc00840b1827a00d43f1808d1686218c5a387cd0f960bf40088bbd00aa2b3201ac035040a2d141a28b3d01622cfc354808d16861ccc09e87ab094e2b541bc884907b20fdc57f82dd1546469c4d489af18562ec41878113016e0c9477b8b2e86f3129c56a808d168618c43278b21154612e443e4345894e0f12058c4a715aa02345a18379027a1ef45a08bbb030a1f140588035040a2d140468b43167a1ccc2538ad5068a21248ba83d907ee15ec7d98aff1cba17c455e881903763ca21a2c08d16861ccc4fd86310c9e27f4590826d0bfe12e440c89a919a231bc64c8d550b290b267119174840b02345a18b3d0e66302c09e87c50f7e2cfc1028b40806b04f40468b43068a1ce43968abd167e1f1401a82c8868b0e041a2404985aa01221c0c381168204f40468b43040a2cfc3e28c0a840b0f9c09e808d1686081440c88630bf22d1c59786710f96348442e4205827a1eac0468b43094e2b544d489af000a2ec457f8d87165e218c1024381827a02345a183ad0f7e0b266058b44827b04f45a2808d08be2d0a09ec13d141a2cf209ec13d02ee0e0421e82c90d261fbc242443d870204f40468b43094e2b5405588490eea1e2c5b78b41030e1aac24184850d4a0d8c16a85f1157a10261de8735037633ba1c0c08d1686129c56a83d907ee282457f86530af61e843f987f90e4a0b5423e8abd0d4a0e040dd85f10e2505de0bb8a090ca615ec3d086a108fa1fe20bbc17705922dbc3f78e06859315ec5f291750fe248020bbc0ab1092393c5b7413d811a2d0c2538ad506f202345a182c9168e11cc1648b47081210640468b43027a1fe43fd80ab0f161e6c3d08b6f0e4a2d040588b3d1412061c72786a50cba17c42518819157a269c3a18c5f24c22cfa09ec4190af215dc575813d0af6282209eca3b1642129c56a82db011a2d0c09e85ff17ca21243928631103226a44d38cd118de2dfc21e8b3f173e05dc55e443d811a2d0c2ff873b0e862cf455e81bb1dc910d6218895e8593102420c843b086a10fc21e82fd15fe00441648579196a1fec0558cf110850b26575808d1686129c56a8b451566240c4d482c901b615e465a87fb0e4a20642f886a30d3a061c52b85451892196a204c2ad081212a421f8579002112a65a38409011a2d0c3f887ef17ca11ca204c47708de0ab40468b4305aa2af420482fd168e128c59e847301561e6c42444a3811a2d0c2538ad503761cd44318b450156212435287750f1617c45a083bd0d5633ba239c8631689102616a8abd08ee11cc0468b43094e2b5435186a10be210245a28c0b083202345a18d9d086a2bac57f8a1b000a240c4d484a3173e0ef40f08b3f176e2cf2253c08d1686113c4318b47094e06cc59f44a7811a2d0c2278863168e319c57583e7094e1eac3e687bf0f960bf45a08d2100221ac40c28bf7157a1cbc6828bb1135e20642f886a30af61fa48a18acc894f02345a1844f08bf218c22f8b468947106421a8b82893b15e42bd8011228649fc21e82cd25b111fe16a8399090111b63c082e688d3483c8bb446782b6060a227c7d91689102e176807f0c9a03247d9869d081611c467d8449825632ac191440b85da01fc16a8481065215dc0e285610256178a1f3c08d1686218c5278b4718ce2bac1bb8aa2878b2b540468b4306f30e0c5514205840a2d1a172ca8b05ca0cfa1b7c469118d0d165068b4485f707f40e3834508e608f203ac2fb00e90d965dd8bb6869710dc24241a9873206a21a2c1c70e7e42ba191c12b114d0c6e16a8481173640bc0b68bba862b1cb46c3422ba266102c84741f185e623520dbc3170646))))) (q (q (q (ReplayFast.packedGroup 6 0x12fe287800e8973146400744a98a26003a193c327001d129e2c8800e894b1b1400c84e720110ede16e83b6894713dc27c41f58d9e07d224dc6bb116d0c6e1cc831a88e7006446c440b8732102a023c047029502ee2c180ba88bf20bc33241f393ee052a09dc7491721045e39c813a81130e2c0444021804207ca071c0cf022d038639c80e08003000407144578e72158a011c0230c890096012863688a3019448c444f969648ca226c4372161112e2c48896888f1b148bc443f85ea23da21ec6051ad10e161c6838488370e644d644138d861c0a105c6c3041510363e28bb683571b040d543f796de349a1b3c2a706cd0cee35d833a87cf1a040ee43e5947e057a1ead0ef02950f3697a813c87933e840a543c59cc604f21d6c499238105b60b68d188757332410c43a7977608fa1d2c62b001d0e8e317800e87432b3c434839e847f1d0c1018b31230e3374252880f047d0e7e56f814b06fa2c6a0d0cf790bdd005600a81a0873b005478a439b802a1e1a1cac0150f9d05c600a8170800700540014391802a3d021c0c01517310de600a8d0886e300545d94367802a153a1acc01519a50d3600a8c4e838700540e14169802a05a21a2c01512c10ce600a8ed8866b00549ab4325802a13ca18fc01513550c5e00a8b6685ff00546c042e5802a49ba170c01525dd0a5e00a8df085030054875424d802a3db2117c015074d086600a8ac483c7005450541dd802a2c620dbc01516b5065e00a83a482f70054579414b802a2d8209fc015166d04e600a860e824f005459440d3802a2b72053c0151555024600a8b5480ab00545a6404b802a1d3a01bc22f0e3500b622988ee8027004c0a5813f105100ae16780a680531eec1b689948027003c09f876f0026049401582cf024e098c36580290ee62f3c08a8b8d0a2e10d49738456805304fc3b78029002500ae09f876f0026049401586c9142e23ac2de402b827e1dbc009811f0c2a2ed40694013827e1dbc015802d192e1464009402d8056165c28c92850c5900ae09f876f059e00ac1ea812304b60c9c94285928057005409f876f005637c4895851317c218f43e9402b802a04fc3b782cf0056145c3b383d7086a37c2015c13f0ede00ac317862b064e098c4378055024500ae09f876f059e00ac34292850fa500ae12d8fe107aa0aec1488771101a05ec3174013a6a215bc364825b25320a441e9903b0576004a014c12511d5007630185a70b52030431b40158052005489b801500520e6c6a9849a802b003c0148c710272012c00a802d005200743a08a9f027e00dc048802b15a200144818ab906fe065c58f92e3189606da0cbcbfd003904e64ad801d801e00745d4800f003a065c31d8138832f2f040074139801e00742c580910b7e4c542dd40a1863e2bc2014c0910056028418b802d049a2c344ad8ba90c2e18340148b1516262adc4108acf0d520d8c1c881b71d5a0b8c5cf8803120e22e45d8864d21ca13441a640d786ce0b6c547901301ae078c3bb40918502077418b8029005a0244038839f1b1d0246140830102720244306800f0a7a3e42048c317005a077410c81b70122065c14b428183ba08640488139036e0a041708adb15b21ac46388451156220243a542e1862e00b40ee8219012206dc89b819700e20a5e713870916490a0618b802d049a077410c8091027206dc5878b17162a2b3c58686b1073a2adc54e880310121bd20cec19d05010936050891f062d081619c824c820b0a9c09e4091809600540168105040a077404882e1164a2ae4591872b052d0b86048804b002a103401b8865040a3abc1708725052e2c4a048c04b002a00b4206803703ba04e404882e115090a5e0258015081a00dc432802d020a077409c8219036e0a5c5938b2515722c3448582ff12f227b4568429780960054206803710ca04e41028347020a07748e683e5043206dc1d48c7f06c60b8458b8b15156e242c0f5897913022a746688985046200fc36b8a110eb208940d8829705862bf45f342e1840a077410c8334820b04143048cf4840b041430482050b12130c2e08a530d7e4c9c52f42058b12385410242158c8e003a102c00f040a162496a86090b8207746658eae840b18242c48d9703bb256c0824139820a0a5479e8139055a077209cc2051e7a04e2102c1dd1c6e0f34102821513b22ed210ac2150c1a16fc71b82ef14bd0a9e09f800e842b0a9c3af8fed001d077679e82a7040a08641708e3705de0b943b0875f07a60a4402a8325097e130c6e281dd17b21f0c3f187df042a207c4da83a0864b170c0a68a5e85cb3cf410282a705c204e6007813917090b8616787650df90a9e1028c4d054e04e400742b78a8a178a09cc26104b604e48a091150022159c6f287d3079a221a153c205189a003c153880f16660b3a153ce37024e0f5a102c20507920a9c71b82ad824e003a153cf3d052b162c0074205840a003a115c5350b85081610c813f0b1604e479e820508ae08ac15987692016144c87b42058b1610d47cb85170c864454317912b04b608141ea880f257508ae10c860d07550866007804b05ea041410c8395072208ac2b58412845708641c8800f020a04e4220801104563cd4209422b8c76379210cc105001e0bd42c588130c1a42943ff882280eb1b2c03a41d985ea2e5a0afc02b160d04f601b8b628267) (q (ReplayFast.packedGroup 6 0x450c033850f0232054a1dac1270b5a12b42b2409d9016244c04e8131884a20dc1d9409d9016244c4508947024e078c1258837106a37841a68f9b0b5212bc098809d11d10586090815f02f604f421281b70506052c3be877f068a0bfc0b88c090046049c048839d0d623bf485388a11132202c41b883512f2271c4a389131bc20ecc0b08755049609241da85c7075e155c387886b03d608640d780d3092e12bc27d80210b51125e2d6849700410ed609381e3027e197c22f82e7026217cc2d4434982320e92090c023024e05ec09e828302960d1417f81710eea0ed42bf813f0a2615f409083a30aba13dc287806706920b4c2f785e717161a544ac934f1f5904862bf813f0a2615f40b8817b0242018c2878563066b0d2480f412182be10940db8335210a034c2f789a3035e02441ce8219014e0dcc3988120876b049c2bf813f0a2615f40af8425029630241ec849f021e050c84283b5122235bc2f7833501a6268c0d780a70122234410c449f8a26057c212814b0746157427b91430692034c002890307350eee2c9821887370e6c2f7436986d2029a1cdc0db014e0da41a0434989423d2219ac15f021e24cc48888f90c92029a17fc04d05071dd4109c4f9107d01361538296805f1d2402640238eea008c4de8015802a052a011c5370426008c0318065052a32c2011c213036e1dd429b802f0aca0244358817b0506052c3be8023225605c417f808f0dee1be436087490cc64b540538219234a1c5409f42ff851a280424f402382f6029c2b28091036e008c09f85890b82294c05b887b1f5e034c62491a505b60da409e86f70de204ec0d6872504320c445f9890a80470a0c2b281b70bf6008c17e42138eea14dc017856502f606dc2f88607027e029c1098c6d02961df417e82ff00450bf604884db02961bd46ed821912aa06bc89480d2843f1ac426d8348804731b40a5857d101216142c382a709e6170c05b802310f6034a011c0e506d2008c47a88fd16fe30a45d081090012106401f817f194a0862011ce1b062206b40118ec9043e0862109c0a70c0e04fc17e82a7108204f40a582ff2256450c0af80d3084a001410942ff901220140538607027e29ec048871505fd0bf60538607027e0bf453d80910dea0bfe024821885fb029c303813f050644ac8a1814b02be034c0028369120625549718ddb027a136c2af8090805f14dc0bd8775098a0a0c0a582fd0c0e04fc053802f2256450c0af80d3000a0da448192e3020900be0bd80a70c0e04fc2db84c5098600bc76482ff0122034c3d38219054e087a017c5b30b6e1314376833505a6019c0c38153020a1bb401781190bc10cd671887f50ffa3584347869b090a0aec008817307490bf629b84c50eea16941cd813d066a0b4c16690fb00ce0bf40c3869e866b32d4566833500222de4242885f0d264a721cdc4c5050616fc0488013098605ec0db884b073a00bc10f82190e6207ac4858981176222044e583bb0dc2178c2fb8067052617b42dc82ff01a60e6c16d8b9f0c171064304c197090117b62f68185014e0dcc73f815f04a6249400887e50ac21a722fbc1870ca217b6242869f083234522f1c2d30fe243ec64081870d490eee26284c30de6203436083bb05a643ec4cf806687771fd41c482bb056a12141499202843f1d2416a83bb00860e2415c823c805f212c26286ed0dce00bc16a83bb02760e2415d8e06805f1b9c37681ad1096024426284c302f606dc10c873103d6242c4c08231005e1fd41c482bb090a12040c38c9f032d00be15f82d3043e019c1b1802f073516fe26284c30d761cec76485e1030a16fc32890fb0276327c1698197091116fe2f0818501021a7c352899919ca1fa416a90e113361c822d2c53702f61dd426282830296450c069912b02be00144e381b7054e0a54279813d0b7e2804764809114b6197434e85791e6a35841d2455f8e7617b229bc775137a0d121dfd009077e03cc1c2451b8746157429b8c3683f30b3c008859f03f216921e9c4a5139e146c43a43ad85aa26d21b6c6bb0e7e1c7c27380ef0086071c11e42cb8e7e1aec3e4820105961c843fb83ad0de10a7e3a487fd07121fd415d82b507a60f3c08f880f197204ea0cec36d000624fc7424121884a374208dca7b0e76177408d912b1d92048421984311776266c2ec90e10fe5048639d85dd059e1aec3788ec9024248f470b8dfe824302143e3899b0e39046e8958ec90e761aec217889d08e606741e9812102362eec3668067188e157c1434205853e08122eec6bf09861bc22e5c2950b6101360e9804d01ce1be22d2c2ad07ad165e2538cd48b271c9439d859284ff10bc1e7826f1c921204700827e8b2b1da4119819c8b27242c048431786fe029a126c56316fa003a11fc0d306c60c5c126823f04310d5e1ab85ee8b231ac43d78c448b1b1f2c6ce436591760d922c5c2dd210515b615389828ad72b3c1c18a9c83eb1d440fa431b8e860c6a05dc5f70175159e0308792801f18b400745638c4a003a2aec629001d153e964800e823b047400745158a2a003a2a0c643001d14f630d800e82330464007411f823e003a092c125001d14d6311800e8a231444007451b8cfa003a28cc66d001d145e334800e8a27199c007450f8c82003a27cc63f001d13de31e800e89e718ec00744eb8a2e003a267c679001d) (ReplayFast.packedGroup 6 0xb74061837f1ea623f46148239808a04240ac803184320b747a988fb13122ec40db80910d6208e42c18581006216448d1813d073a06720b6c0d3071a03246c4801f056a066a04ac0850af2393c350816d08f611f404a87f9210a15a41d2423981860dfc2c5417780460a3405c8775068a101c50482c90af606140b6847b08fa05dc3fe8bbb0096010c67d91111b1608e4133906e851b167405c828d0af20c7c3ba80b9051a020c16580230b1a04f409f8151015602441ce83fd077624741a243fd9c620b4c1e7c4f700cd0eee2bf8749043208dc4bc84f72256450c0af836b01a502ae2bc87750f8e02ac3f9873b06890b2e0db83910d62068c048428d8b3a02e40db877504821a9c1c886b101220a34155c1510e763b241fe8dd4851b1cec2f08255830a0dc2120c13f048215fc12a42418172008c3ba812704820a3420380c922860d1432684c50d4221e40c285c3175a1572146c1270482057c3ba813f054e04f406982ab0c9e43ec1a28113051a3b22155c0d3024e09040af8775004604fc153813d055645d41a281130e7615947648473247a0a3402b81d6855726f48d84241a256193404e4113873a024401181b7029600144bc84db022608dc6628725043207841c982d50086090212ac59d0172008c12a80d30192450c27b831e84ab09540af912b09ee027212ac13f07b202e40db877505ba223c4a388f504aa0d140538f811ea6095e3a4821884ab1674504857b0ca60c7a05cc0230eea02e41a2896d109227f4346868b01560b4c2b78577090902e63ba8841054e052c05c87250e7602443a481e90432144c09e812d004610dc053803f036e1ac432e8775027e0d6411b922f119e36dc4bc81270ae6036c27982b5013a0d7c0af838d000a034a0f4c5190a2e004205cc023036e1dd405c809103d215dc12a87ab0f5a1fd409e82cd05550956011877503d206dc0a580b901221ac428c8011059a1ff4064868b0d26034c04e917f02be08640028979046e144c09f41e98af215bc3f940b98a32178202cc8490296057c60481b703c6016420c843b0aee04f42bc8e4f0d421a74449806702fe11dc2f880d31f5a38c400287c70e4a1d244598979138e02448f4886b043221547b081e906fe00fc5ed9313017218e202cc059074a0584008851d030a121435087f108d505862bc85691c9e49ca02cc059030a046412a4059802215e47278067210a01641698fad09021f1c1c989e4813b008c3ba82f5085e45241a2809d059645dc1e7811f02c2019c169825304ae249400883270ade099e2b4856282c310bc17a809d079e45dc16580650af604c413380111c02145c25f83610d3a158c2ed9058813b0a9c21782f5225615ec04e83d7024a058482c8513094e09bc2b182b5075312fc00841618af60d6c1b0847908f60ad40b086a0856b0b3415c87f884df44ac2bd842f05ea09bc1b0847b1f66177c35041a38e7617820b0c57b17ba1fe42b0873b0fb90276895857b07e610bc17a813104ce02740d181db06c211ec07b81790d4104c616682b50ff102761f982671696068c350847b04dd008e3ba817b00460274153813d07fe125c506814b025a04c41f883a902c205be27b850f15c605ba0b0c0a707520a9c1cb85e11bea086404881eb036e1cc48f4897f130230a41188225057e2f740b043a99bea08641f882ef054e04f40db87250e760eec048898103d608c41d4806300ca029c01f8373044606b4197920f26ea184a112c03f06e608921d4c73b075206dc153813d077625fc614816105a60b340338397030e0d0400841619bea08641778161014e0d340bf8187007e0dcc033810d03aa4a1a1d4c2ef054e13dc287806705a60754938888d241e40849ba8925269e0c9c3ee8561074504c61ff809d092e28340a582a7027a04b40bd81b70eea034c16d849f026213dc287912b00ce0b4c0b787250e761d24048821903d6182c6a0416f9c621ff421a9200826305ec06982a7027a0ffc04e8497141a052c09681b70efe20b41d48023024e078c3ba8131014e350c47d8bb113120e5c1dd85e101221ac42da857d0afe04fc289855d02de3f3465b8cc487771d241dd4397824a14640c2855d094e0dc21a0c5790a2e1a82098c2a7027a05ec1a0842d0856106406983ff013a125c506814b004606dc0f1877507b20fb43c883970a9204c2165c1250a320f44408855c82630b2c0088131030a065c24142cb854e0b34240819705960a7a1a0c09d07fe125c506814b093e05ec06982a7027a04b40db8023024e20dc1a0449f81a60da40bd434185b628340a5877f0eea0d046a180a686830a9c09e882d0752078c47d88f51312317c5bf8855067e0d0432e80db02de228435880910e7617840928185086605f20b7c57d100a160c2c085630a121d747ee819302dd125e1ff809d0eea380c1a243ff813a0ffc7be834487ff0a9c09e809d076a0ffc0a543b590ca077217fd2e500210a0e0538127069a20c20b0d37718720e2449280110fca1584350412d868e06dc0f187750f560e7439d85e10fea1fcc0aa82d30af614cc033812d0f2104c63a482d5030a2f7461c41219fce034a04ec2a7027a0a0c0a5834505fe05c40af8c09004605ec0db812102c2027435b86b90ea61aec3ba873b0bc214640c2877d0efe049c0988911106a252c1da80b70042034c76e86f114de))) (q (q (ReplayFast.packedGroup 6 0x362200c1250a321572140c14d10661f6409092630502284c58e8b2d16a219ac59d8af716be2b84399923f05b620644d48cd118561e546aa8ed50b450a06090886705022c342008b13161e2b94567857f0e661aac16d8b72895f1344250c4a70a26179a183ccd118de24841838bee888700842d18ef08883144c27c82df894e158a16cd375241e3f6a05cc327017105366d089bd16de193c0a68b8e80e70ee4039899305b101e616f807881d316c436380e8851329fc14440e98b6203a43628441088603c48ad85ee893f12a4007835b86b6049447544978d7616c223dc5c31ebe003a1bec37d0ad5053614a814d028611de23b85c288f31c9c5a84477801e3b0c2ae416d8a2a05b2224c44900cd11d671b8711065d0e1e58e83871591076e2c4812b03f6076a239c51100f5097e32f825e88df0e74820809088cb218c40c8adf07062ab221dc13d155e2d445708b5f1c961ccc1c18c571c7d10b609e89a71a9902660b38098885708240ed440780061cc47b043ff80aa1ca441687ad0ea20054358887f1fa604fc25681690b123cb2148c83f10860a442b1855d17924d221fec4eb0ac50f3e00c82cf085e082407b8360877700540db8055024e05a4635829a829f019c1958139029d055e27b815122860b4c3c7815709110ebe40786cb0d9222221c4c269049a0cc21b4c4a90ee105d6007856302ea370a1adc11f0696318c156434b89721b243b543298d8e36c211cc55504920eba105c239095243cc007856302ea082a185c25b253210d429e8dc485f313ac21a42d99bf207bc359845283df37e4383870503de18e2165cdf90c721c32164c4eb0ace3dec0cd42aba0d21b0c08a876b09d612e42548435002244ac01542398d861f4411c428d8ed616f4254806684bf135c2ea4121824227741b480d28417004412f820a8507119424742418232157211ac235064d08e6275876a83571aec48b419b82a20c9c0bbc4eb02db145c2b1412d87e60fd4658412193ba05ea089c43507a1033e03d8c9303560944658404d899a48dc1ad40158eea008c026883f002902e6156855c815720fc14b40a58a320dc204ec01117763cda04ac30b03b9016639b8f3a80af006436284e71b1612aa026c4f900460132018c6bb0e7621d2011c031024e13cc01881270172008c3ba80a7013a015c0c28095086e15dc23884770af231b43fc83450f562f4c2b48e95019e21cc02c40958eea210402b81850062049c05c8775068a068c04a860718e61a7417c8f78812b02540db8775068a015c0c281a301221ac404e815f004604fc0528011054e0b3409e848102260e3406940a5827e02540db8775068a015c0c281a301221ac40188127017202740af8023010a163409e811301a60e34523847f0316066c0e688c106bd02560db8775068a015c0c281a301221ac40188127017211f404a869d0ff2181c1208569052a158a04ac1b70eea0d1402b8185034602443588031024e02e42bc869b04820be42768c7280af00c409380b9013a008c0db87750d421a7c16480c90af2181c1a2814b0aee0a9c09e812d012a090435880910e7615947648473247a015c0e040958d4215e42bb857b014e121416687f100b2177406740318172008c2ce8031012a0294350857b0af215dc24282d3059a019c008837101e604640be40a580621dd404a8849068a167405c8023030e0614053809d02be068c052843b086e15dc23b8475071215e43fc87250e921a742b4834d0272048406982ed06521bac44940a58b3a0294069847f02d90296053818702fe21240a580051166099c0228218812b13e401880230eea0d1404a80ab0e7617842bb818502ee121204ac14b068a004c01880b900461dd404a8c67014a05dc3fe83890d320d2a052c13d014a05de1698150814b1d2410c80a7007e16741a68725012218c40db80a501860dfc090815f085e12140bf8697050604342be86e91169048610c837f018600fc0a58013000a0f8c4598238814b034c1c682ed03020ca40e6818b0d2e029204ac1b701221ac4318813f02ee02543a48219051a1eac3f3823712f231bc090842f02be001427b850f1126034a090c481014e0e34090428d9f5a054627b815082ef15ec2bc86990aee121416981518a1e019a04ac091027e136c2f9857f036e1ac431887fd0fe60b5416687ab04321cc411b887f12f225fc16c8c6f124634cc2e984ad01b61be40cd80950aee0d8204ac50f07f900c6011828d012a24741a2817702a2099c10c8c67027a0e74048891d0026052c1ec859d0e62029c1a6803f05560fcc201815f01a60014018837f1166271c214931310a90aae0a883ce84cf0e4c3a480490397010c4e1806682ef24741a287750d760aaa04ac023051a167405c877502ee099c04a86bb10ea10e40c280f30d0e1a8462c8bdf139e15ec0e08fc4812b099c011877518ce072c04a839305aa0ae6021926d0711072e21b846f071102561338023051a1dd404a87f30fea15e4166847913d6004204ac77500461674146817702da0c0410c8c67027a0e740db882d0122099c1ec81cb012a0b3415c8bdd04de029c8ba815f01860dfc0a582dd061e1cc400288f50062271c61783811b59025605c80230eea004404e809484cf05dc14683d90b3a02e401187750e4a1cec3a48219014e02741a6803f1812057c04a857702da) (ReplayFast.packedGroup 6 0x1ef4020812102f6306410c874306522ddc1f78d8b03c21bf40af80e9120639fa020c09501a601540a58c1b00ea08640af837f00b60b741f188051ad500361a68095002600cc09e81e3024e034c05380c302960054020817b10ca077416d8121072206dc02a805f02d2306410c874300ae160c2c0857d0a2603a448181d902be02643188151195209b41f9894712a205bc5ea88ff051e00341d6845303c2239419f884f0f6507663a186491cfe13e447d40e9818631bc6158ca91072350a04cc2d50e86158c2ae839713de0a842cf82ac80af004c7ce40418066029c09380d300820dec1bf81dd074e0862020c09501a6015414b83a7043206ec02d804110121ed2019c095006602542b0805f01d20d343de86c3096e026409081d903be2abc03589a9000a219454d84a7153a0aac37e90010972015a0efc86306ce2b2460c8af683b302543de8af5155a39540618c1900d62b1c4d4874308260ca46378ebf07de2d2c6c585af22b6153c1b740e9812a158425b8099069a0254074866b087503a60908863012a283c57a8b5d155a030c399853300d5026604a805f069a12dc01980991836084c1108819135201d404a80e9160200145a740e999a203a4002908b156a2a6c400805a80eb1ef43618c1b03b216f46c581df041201d2074c095155a01045634099812a03a404c852481d3361429b409990c6004c04a8a0f16ba2ab472a838301861ccc035827313522c2463785ab0afa144c074405f812a017c0908205029601540698127014e04f409f817b12ce077404c87bd1832086416a87430cf61fec5da81690af2061c1708d6702bd0b861fa851c8133004c16d8127027e15fc053805505c200540db839101322484829885319fd081604a8033012a08142b0cb4f07bb218c5a84205896e017c102812105c21584557836715922bdc1ee83bc8ac3017c4318121012a0b8472a92cb121a01aa1eecc0307b9081604a84b7040a00ca2afc8631655081600981210abe218c5a88b5f01aa2abc57b86ab0409157e04a801315ea2d3c49e8aad2506081616d82048ab7218c570405f812a017c14b4537815a14da29fc095052d017e29f80d300be0e9e16a83930a7a0e9a02fc127027e15fc05380c300aa0b8402f82188aaf04941cb8fe102a114fe04a80430aaa34dc431853e8aab0b543a18cc08a6f02545b28b5115922d7c0dd86208a4b218c5a744b795c20e1e04a90d48027025400942738d5620644d48cd1185632641c3836a840b180c06186d0832710d400881850905031e0dd86ab19a230ac05586d913760c4425b83e1112a031a04ac537012902be02a812702d24b0a04cc82d027e029c07282db024e0b84061857f1242202c82981b912aa23fc04c8425015e00341878273040902368e681e300aa034c0938169004606dc0538091073a1ca471f86dd105a030c848896b12e6160c2c084d917e22f5464282c10eb21d5c65481930a4a02322a4ccb3002114f60c28439090d14de42087a316de27f460b4533935233446378c2b1aaa1e5465480fd1a85147621a848489af1d0c4a3895116fe23fc73f8d2303c2135a27dc393008632ea27ccba303c21b6c26bc1ad0759133608f8dc48883130c08e441d8d720eda1ffc3831f450ff62bb804c86171af418584eb0acd0f9e36282ac87b702dc20d4335894e2d2c19a43cd8b1219dc409436f8c62157219ac3fd0aba049400843259f9a0e8a140c0770ac508762ff8b2c842712f41d540df807e0224084818301be0dba04ac2a7012906e68648758829b1ef45db40298ab600a20a4c1e1176d036626e852b08a609243d8893b0a4d02ae355877b03721b5a04ac149042604f40a6812703ba3df40af8095036e0244358839d105a13e400a87d901a60b741ed80ab088214243ab80a71526261a055c2dd01221ac420e882d027e0ce42bf8911130e429c91587570cba043c28483a4812b3df4109815f09f20a0410981b709f242fc02a83910fb2034c0a68127015604fc06c857f012a0862109c149042608745af814d165a2c745a886ab064a3df46048b0b0fb20f340768ae107b60f9c4d4833487cf30ac2d08920864b08745a8832516b22d7c0a68b2d1efa30243ec8b0b0e4e1aac50983cd01da2b848b989a919a230ac4908c99070f35543ca8ed70a0609da192c21d16a205345968b1d015602b41e28387159217fc40c89a918563df45858a270fb22b8210ec21d04271e6c109421d89f20a043ec821d239a05347be8c0910ce2c345898b15159e2be42b58b0f07ce1c9c16e88190afe4062148c5170fb9087605584f905023df43ec8c09029a036473e8867156e2c3458b8b13159e2be458783e705ba15fc34140d984061d0c27c883f01b21f843f7904b02c71c8436281628157052405541958a323242055c4f9217e02ac0db814d024e04f40ca80911efa08740b884f90afe0ffa10ec291027d06560558055072204f40db8325029a049c0ee86fb1efa065410e813e832b05c40af882d02f615fc49088a11016240c47a89130fb2034c09083db1a6234ac76b8a2724560ecc0ca8f2304923fa445f40ab852202aa19ac14d165a01ac5a8429189f20a062538513052101ae2ff806a843b1f6427c84a70a2611042ae83351bae230a055c0ab029313e410e40ab85021e6c27c80aa81b313e4421883f16de05241a086a10a32)) (q (ReplayFast.packedGroup 6 0x3459c80530bf245cc4d789a717622dfc0fb89f9267e338c426884f03c20a5427985d50b9e036c40485850c222bd400581770aed027e04a802d16ae2b7c04f8bb1135e028a04fc095005a2d5c393800d03221344029805f8c0e1282029c095005a4c5c5ab404b805a0034029805f013e218c5ac804b1352469c557404b812a218c5648b59052e33444808775000a2c2c14a84f30802012c02dc8eb0fe61fd42bc805a813f156c029405f80a6156c4318b5f159209cc18e4053812a00b40068adf16ae246c5b2829710ce014c04f805f015a0254303858916122b1c5ab8a0f19a230ac4808f1f0eea14bc13e82db15ea1c044758115089e012c657405f812a2d5c59c805f00eb26a403a405f812a2ce45ab809f10ce2b1c5078cd11856240478f852f04fa20242fc9173135e269c5d881f700be2134948409f812a1d44563809f015b26a4051c095234e2ab204fc095141e334461589011e3e3af44dd852f07c217aa029c09500262d944338297123600b45ab8adf223a003491c80531612027c30380a312f2271c0c8921f13b613440f08c7316960b14166826f0bee11146d240a3812a014c5ae8ac716ae283c88e8cd1185624043bc827d155a028c4d7843c814702545ab89011e3e22bc5d88191091a068204fc09516ca48e45638b571672017c5d889af00eb17e48b9405f8d5208da029c09516ba2d945ab8ac7141e447403a860700a625e402f405385ba1aa46688c2b06d6240478f8a1113760c44248877907c2027c0294075812a2d745b28b57141e2ce403a8979262e064203ac01305ba1aa46688c2b177e0dac4808a111376161c3bc83e100a70c340cc8452805b02540168b4f10c621a45a881b3162500b603a836700ea0a9c3de86c3001a0884029886315c22b240518b0b0b7a43ec0568b3b22c2025430381bb10c6284c14b845b077a26a44d78cd1185622bc356802d077a26a46158cd10376102436c8837028d02b604a82a710c606ec509829708b617e41de89a9135e334461588af0d5a02b4016c6af1fae0fac0168aae815b02542fc886316160a5c046840881470a9c4318005135207ca029c09500ea0a9c0068adf123602541e48ac70d860a5c5b287bd00a6028c58485bd21f606f2051c0952662025422d8a0f077a26a44d78cd1185622bc3568ebd01461abc556802d807e26840168f7280a702543de86c3167217e41de89a9185602b458485bd21f6014c4038fd706220f6405b8025176a047c95c40538bf2014c20440ad812a2ce42fc83bd134e07dc4d788af135230ac22d8ebd0146201455685f91b7a115c7328a8705320f2a051c3bd1352334420486d90a5e02fa03ac2a7012a0a5c063886315c21ccc13c9289002602b457b82db0e862d7c3558a131352269c6688c2b12422dfc3ca8e471a2e357c24981ad036a0eb40f08a8f0146114c03a8aae84f32d7c56483c51e9609ce5d189af03e710f455740c7812a24f45ae80c70e66025414b83a716ca2b7c00682730eea4ccc04a801315be2bd416d87431352269c668892116fe1b5c2be81ad075a078410081f3151e181c5a58b0484e7025457a82db05aa1d0c81787fd0f562eec2258d1316124abc9998013012a26a44d3892118be2dfc42a8e9b0cba036c2e48b3910ae17a2063c09515be0a5c0068ac712360f2406393310811031e04a8ac70ef21dec05f843d155902fe04a8a0f08b626a44d789a7136230ac4578c29018e4cc405f42418eda11643fa82a905ad084e25c877283e702540f941bd804a0cd43c68bb50862098426641a1812a283c22d807911de2ab401f8e6504f23dca09ac69d0d3e139c2bd818709923ebc2e240bf812a02fc5568d5d007e04d20cdc7430eea0d1c3de902e805700ac00840bf812a02fc55640c7802630ac668859d0bd60c6418686ab11e63dcc356803f00f209f406388a0820b146412040fd8af203a60c382e0811b1dd4012834680b70b3400840578a9e05f2029c775004b1ef4155400d869a025407e8055001a0244354812701a605a4394805b054e04f401283630242014c2be857f027e029c1bf837b0432077404682d50a7a3cfc47580570f1e1e340cd857716d1015e28987f9069603c40d0405380260c22012c09501221ca4354814b03c604f402985830b02084c02b81b508a603a40de80250c660c32074c3ed0c6a3c0202bceb917dd014e00987290d5203a48f5820511423f4c02b892d12f218cc4b58783017a1edc5f781b500a5016e39486a9024e09cc02d810484e72024181830518f5016e04a87290d52049c40482db02f6052c1398c791a1a31ec10c8775002a06b4432805b03b909ce09382138186029a012c5830a06009413b85af18ee12ea102c3ed0c6a031463a405380a609dc4a2841f0aea12c426a84fe81fb03f41c781df812a157a07ec2a7012a03f42b041d9823e2ed41ad40fd896e003453f80fd01321aa4431866b0bfe07644d48d8522e507662ff8cd118de03a425d8d1117de16043c18835036a00842d740fd812a29fc5b28e550bfe119404a8b570d5217fc4d48cd1185603a49108d11037a2ab404a8a0f018621f41a7853101f903a600983068133218c5ac40759c360c3202fc4af0321016e16a83930a7a460447581ff0a91010604a83788067144c25385e8801b0a9c04a805f0066052c02a80d3024e029c09e800d0d86) (ReplayFast.packedGroup 6 0x6d404f84090e5a17e440c89a9135e269c6158957176221ac1408105022a3af4137803f0a5a234c79d85050cbe14a427a857481d3000c05f805f10c62d645708b3b16161cb42fc800519ed02fe27980bf022213cc14a84010226004416680e9086a23840988e15032e121c240812d22561a6c34884c50a8e144405c4131822613cc14a840100220b34074842f05ea238409a857b098a04c460385c2826b44ac0338253087d044e27982950af2145c727856311c212fc0b0411185aa0124895829f11c2061c1a082e0820b1d2402484f3052a1af402d8105027503f616a8749009213cc1c980af030e072a057c3410aee121a02dc78900b5021e3de8240810b1ef43c482aa805b129c0ec808507ea44ac14684a90f8600b2042c4a7010a002c1668b4a810b129c0ec800b0246133c5a58129086a1f0c15e402b83b221843b6876b051a0d2c13084eb07ea00aa005c1d9074612e427582cf0225000e1538003001604f402a80af0a7e035c042815f01fa0442042c00b074e05ec0438085027d035e39b8218815f000c00580550e520242001c53f0016000c09e4087801602bc06940858016052c06980051206003430385890e860e9c0bd8e9b1cfe036c0f085e9075a2d2c6728207082d012e04287c11249000e00580d300aa052c0f1800d000600540db8391009604fc0438111043206ec7a5896b12ea2dfc0fb823111fe2fd40af813502f60fac2c28587014e0d64072825f01ad04d62798295080210bc17a83cf014e00fc11181e106c241641eb800f24fa0abc2bd853902610446005804b027e0034279829501a60b543a183a702f602bc0af84011776178470787fb034215e414284351d820042057c2db0296001421289031742029a043c00b009604fc001801501a601540488087043224044b58bf108dd021e001800b073a0244025813f036e034c02a81e3010e057c053809d02f60b6c07280af0b0a0d642378db71302214432f88810c2102be0058091027e0e441ad409d801a13cc14a840105aa012c2178393090202741e1843b2301027617a840103fe07ec00882af02da0ab2043c00b027e034c02a814b000a25e4237404b815e0032001c00d09e60a5400580d300aa052c025813502ee04fc0af800511b625540438091013a044410c81bb146623ec5d186d70d5a2014357813f014e0d6401f8dbd150e088c11382c70532000a088c00b0296034c0028903074e031e0bd92e3014d02763de86c302ee01540a5877503361db43b58219048a3e2c51988f5185e3a248d58425021e05ec2ae85190139021e005814b01a6057c1f182dd00aa021c4e984450431021e00580550d52052c069815f000a25e409f933f11b60b7422d81e3088a08640dd8a33010e23d461782a10b0a161c063811108c6079436941118296034c0af83e30a020fa408882e4818f28cc47a8c2f03761e043c1800511b6031c245827711da3a2430082c31f3d111600580550d52052c069800512f204fc4aa84db20821c2c42681e106be05ec26580a686bf0b541c9857723020d7c240853d087703dc88842fd885e360a162ceed058903f63de82d50e8619ec3fd80fd176904d627980be815f017c006860709e6144c25081350065012e303858909e6144c025869f0aba11542f44013802602ba0dcc0130371036600980d8843f004c10f4095812a0bf20cec01303390e7e04a839e874302541d0442d8026307a20fc0131ae50e560098394882b025442b44138026288a204c095262d064604a8190808f025402341f5812a07d21f6c01320a50e06009838087d7004c32c43d5812a1a221e8c013214d0f2604a8e54878f025494143b380262efa1cbc09516d10e3e04a893c8437004c10d4379812a48821a2c09506890dbe04a86e286b7004c43f434f80260f1a19fc09507a90ce60098338866b004c293431d812a48e2172c01305c90c6604a92908623025490f430d812a4aba184c09525950c1e04a83c8860b004c733430380263f4a17cc0951ff50b5e0098ede858b004c44c42a98026228a150c01311410a5e0098920851f02545074281812a2d7213ec01310a909e604a8af4829702540a54273812a2b7a137c0951559096e04a8b2a83e702545ab41bd812a2d920dac095167106ce04a8414834f004c1d941a1812a1ea20ccc095169d059e0098758828f004c3ab411f802620f208ac095158d027e04a8b088097162404f81d9086a133c02540c78f0611b2005c2a7012a002c2b040bf852a076404f82f9001d017e279860700be144c34f869d030e15e466c84ed14be171204fc07503b244ac6e283d104b60b3c03384b9042a003a03ac5410f1a127a029c1d907a208cc21a8b4b009713ac1d1402d96960e8a005c2a7012a0a5c005804b005a003416a8053013e02fc570829509e6028c59d85f922e626a44d7800517622c2c820840103b21eac03a40bf90c6002a056c7f9124a15ec130912b19d9027e005802d013101d62ae800f2166145c2548ad680a700b4006829500a600b4005886316b21c9c0258b3b085a2fc45bf81f700ea2cec5ac872716be2b841a391cd19a22fb40d681b5062a136c2fc82890b221ec467181e116760b54557918100020e4c2ea81a702ce1862005c09500962d9414b809f001a00b400580a38b12014e27985130502017a005c095005a2d5c3548727141e)))) (q (q (q (ReplayFast.packedGroup 6 0x245c02b83d300b60494200851b0a1e1ef43c4828c80b71cec35d836503f1015e39d80570d76245c25385131da2004409284010746143c0a8927711c2436a02bc4a709e6181c4bb85ba805b14fc02b802d167606f45708b0b000a26a44aa890307c603b400180210e7600ac55785fd087a2b241d38af701ca34ec74f8b2d03c201b432e85191cda13442ec402d80ae06f45708b0b000a26a448183e301da284c00180210e761aec37d8513094e245c0218aaf0c0a10f4564853f00920b541d383671da200b457b8b5f00222cb40c280c31a8623d4617805b0bde139c629807908320bec0b981a71cee026c1d2824904960594318858118e901e6242817d0286153c0d981fd0385016e39d86bb122e3b4400880db06da078474f4057870e008429f800308b600ac02b8863051e06d404f828100b6096c1e3833f04de01e408a83a704f20c3426b8fe306de0c241f083df096a168a03cc0c305ba10f439c89a9134e26c467e8c2b076607dc6148e191e562a1c06f405b836a000c39d86bb14f613cc2fc826f00b610f408a83a7027609e40c392e306822424491806d0cba14647368bbb002213444a4406d89e629ec35d813b030e0d0435d813b0e763b440088119074a30dc01b904f08d5016e001826f09e60a540da873b0d7626bc4d388af16fe4b8c13c83a7093604540f0820908ae045c75381ad057e130c4fa8187019a04741a980ae80af000c015873b0d76144c253802d10c6096c04f804504f20c3402b88f518562dfc4d48e9b1cfe34f406d81e1022a17bc5db8049075a139c6298bbb03a2071c2a781510749015e001804504f21cec016825b0d760d3448b84a700ae34f408a82d51da200440c2826f07aa350c0d683d9090a01b403e405785ba129c28989af134e255c62f8b7f1d3639fc06d81e10bde2edc07e84d10f562eec08a826f04fa055439c803f03ce4cd42cd40458e761aec48b8513074e00c42bb83d3030a03cc5ef8056805b144c27986071b4a163c019869f25aa061c6c6402b8e760c4c3c4883b12fa3b22010c53f017e00b40938091027a034c0108003005606dc011839d00b61ac410c8045027e15fc26d85f3046e1cc46dc897906b619744c282db043605ec12282fd07e644ac09c81510af61a72022c02b004606dc0938513094e0d340538731018600fc02288b312f2042448582c101b605ec0f082f5085e0d82022c0c30d6231bc61589850436051c12285090ac618c428781510b52238490888091aed00b601080bf000600b4570853f16b200ac02d8ac90e5e00ac5af8a13037a2cb41a68aaf008e030c01f89a9135e26c46158957176230a479591a30b22011408481590b360fa41dc84d50a3e01e477e402d870e14fc016886303e500b60018021005602fc01681df10c6031c62d804681e3393c470402b8d7a1e240ec82c9086a00ac43088eb064e100427b830b02a100b601080bf0006144c25381df005a0d3402d8863050209bc08a91a7007e1cbc4d789b1176230a4435835507fd016e0248749022244ac28788e102dd00b625385130d7a1e240ec802d24fa13dc2ae4021817e00845ac8ae116162cb409e81bd000a26a4023c72d0bfe2062010c0bf0042052c0f180d30122049c0af82dd000a25544bc89c70a7e011c09f857f0be6136c6de820500b606dc011839d0d6233140dc82a1053a091c4a3845f012e0b9a02dc127027e052c069800512aa000c048822d0cba22cc1f182dd014e04e44a786310d3e05fc0c2804504ae016a075c74905aa14f402d40478296034c0af8005138e0f8c16e81270122171c02381b700460e7435880eb04fa029c061830f11f623d44c48c2f02ce051c1c0823881d7052c1f182dd03c6109c21480a701860c3c2c588fb11ea23e42c08583131230bc4df819d02ce051c08f850b049618d41db4047824e129c28985c70006034c0af814b000a25e445983e305ba02440f186cf0ea21af43c4834d008e029c061830f11ea23f447c8c2f190a26fc1728e89021e09142ae876d0c6205443d58c750b5e047c13688050b0212d43398785025e262c0868107115a0d3c27e8df901d5011e3c4814b000a25e41f182dd0122109c4278425085205ec03b80a70c62143c061826718ea086440285810b061cc43db8406804302fc078926310c60a3c13981f304b606d41e3809f08121cb440c89a9135e269c6378c2b121e0dac4ab81f7186a3b5c35986b5045a214408283df0b46008402341059dae0b7414789bb088609c40d340f18a7e0e1c00180f1017e218c14781f304b6027c18e82810d621cb42ff82dd103226a44d789a7136230ac1b58bb118be30a42c085830e0e1edc0f080fd022a09ac214826f04fa057402240fd8e920b54021826f1aee08f2078c0fd070d01de253851302ee158c03b84b90bde03cc69680f081fb000c22d84a70a2602fc431828f03e6096c04f872d0bfe20644d489af136230ac4ab8c291dae03f408a8ebd04de011401f83ff01b605642f7818309a2231479d84b505cd03f63a480e98f121af43ea8c0c817f02fc29f40c783e606d418e8315050102fe001805f017e03a40af814b01a604f4048813f000a136c481892d12f2031c10c873110d606dc3c486bd043213cc14a80a706b23cec25685c30dee3cd450c81950ab9031e07e80c681d3000c05f805f01d20a3c0de827303e6) (ReplayFast.packedGroup 6 0x203c360845d0646170c3738bea801b000c27982950d7a38ec0bb81f109e20032067c003071a018c0c3850f15f60d042bb40cd800603241c682ed052a39bc27988e1112613144ea854708e6170a062c72d0e722b02061c0030f12450c03381d505a6239c97c920b126249dc2638499169640849388e570bde2e2c47540bf8aba12e408e40bd800606bc289838d019204cc6c48e2f116207540a88e4f11264214056c511074902760018019039a0bc41799275241e1572047c00300ca129c35e84a9259e43cc5a5801913aa31842b1405b800616243038c9319620194449840303aa2384169808f05260bcc2719271019e21ec5a585b913be103c34f402985e601ec93840018a7e016c00081f3013e06f40cc81b50e4e00a404dc279012f09bc2fe8e8725c500a60018001033207cc39386a900b606d40de809f071a00a412d83c7067e20644d489af134e261414b8bb118be07dc20982eb0192025c00181f3036a1aa499f828f08c6001c49f833f078e026c0ab80990631026e18e828108be092419a409789ba0cf44268f4c805300040cc81f30e4e016c0da81bd04de17f440c89a9135e33445d881f30e4e025c063400180b6218c5ac8a1316762c2c5a886a90e4e000457b8aaf05c617f40728819135226bc4d3829717622dfc0fb85870b0a2e8474f82a3084607b4127852b0e0a39b43d780288003218c5a88b590e4e1aa402d8b3b0002035459685f5103226a433590988003218c5a88b590e4e016c59d8aaf0bfa20644d88c29134e07dc4d78bb113523344354829509e6025c1a38b5f1c8e2fb425685c3016e136c144859119c60a940c68001020e17540ae86188133197418f409780060a5427981770aee0e341768e6f176a2bec039c003052a1504254824d031e0cb202dc0a300b601cc0f9809f04b6011c015827905c606640f986a904b606f414789a9134e334414b8b7f1cfe07b428188cb06f2344413d90c680e7028c4318b59165a011c01588631616016c57b82e316a22d6439386a91426028c59689a9134e334414b8b7f00e639dc0f68503119634445f78783218d01ce4d78bb112ae2d445ac86a9165a26a41828cd10e4e284c21184210cd607bc72290d100e5016e051805b03e6027c0cc825b0e4e14fc1378603103226a466880970792445a04bc9af1762255c4d48cd1134e01de015877504de06640f986a9037a0a3c1e4837904f6015c18e81910502276c26a8779031a0d3c465894120c606fa02bc003071a015a036c50f1769016e29f83dd0132028c53f8863165a2abc30188191352334402d866b222d017e00180c9071a14f43ba864b068d016e001838d0eea0d1c02bc15700ed007e00185890c0e324c380801f0aee10dc33789df2476062432681c923c9007e00180c9071a16243038c93003e2bec03282b703120ad45a540498006073c0e290fb0891011623c8b58806f000c1cc83af05aa204c71d82f3025212e41349180805b000c1768f3f1c6e01ec923402b8602000a011c6bb0b95003625c8e94800b10040bb80108007000c002800d073e008c0ee823f0f8a219409e40238006008c006c005000604841d383ab097a0c5c0694005854e000c09083630056034c053837f06f608640ee82d5000a03ac0248749057223841cb81870aee050424440058056034c00180a706f607741bf8219005a04fc048813d0296048402a800d08de25e404e800507c9003602a800306c6048416a853d027e034c0a588eb001a00140af842f006e1e34056400d89b61ca40068003024225e4671829509e607840bb835e806f10bc36f402d800600ac069802d03ba0dec053402d81a6000c0908363014e0dfc10c82d50a7a00b402f800c805700ac25b402d8e920124021926d13862d2c00880670af2143c727402b800636141c1886304dd008e1be83a080070a9c0014021994613bc42c400380060084016814b027a008c02b83b4804700b409e80d30296000c010873b02be0b741f1803702aa011431884f30a1e049c470805b027e17cc778857f017a031429f814b02be0f8c16e81e30056008c0db811f137e26e44a582d7055230bc04b841c80b705440a58005120602fc34a88650ffa0b4c0ee4045806e1464016813d02960084053804501360084016814b01a6057c0028903027a029c01b8045027e4b8c0bd80030a7e016c28c873b0d7600ac03681850872126c34f82091d4e070426185b701c627d2022c5190296034c0af800512060f8c16e80030e761aec25380bf0c0e049c0618865061e077447a802b008a061461786a102f637842bd8425021e0e6c62983a4817f129c380803310ee05ea04dc86504aa077201bc02d02be000c010873b006e143c47085e10a7d00de0108bbb005a052c0698005120604f4001873b0d76029c04d817b215200440a580d3000a240c001873b0d7615e448b8517027e4b8c0bd871d182600dc38d8209074a139408e828703ae27d204dc1491cfd00b60018021005a015c29f405b8e760c9c14a820700b5022e10091f480b708d435d832701160824553405780ae016c03e81850a3210cc092855702fa0b3c17a80f880fb1cec5dd809b030e01f204dc73b177601e403ec8e10fe61fd42bd8ae280f3143c1fa805d86820bfa02dca7b052a13cc08984972256100421a8bbb00220174166860880af1cec35d8513094e)) (q (ReplayFast.packedGroup 6 0x255497b406380061c9c354800106c60b5429e80c905da13cc0ed840b00fe02bc34884db022625ac5f887050f561fe42a1853900c6170a089c00106c6076c393911717da12b40d685c323022eb40ff83a9074903c607881038002218c07ec937159103c607880f98002218c2cc40f1800606bc16a800106c6007c02f8a7f10c62d645a88b2d0cd62abc35480df8daa25cc642809780060bb4226804d1696007c06780970c6213dc1ed8ca8812f000c06782d5015e025c25f83a5241e421404dc18b08e2316204bc9c100050226001815702ed020600182f30972203c16a8e5704261dac159878d072d0136001923707090006153800080430a8c0ad81028003008404f80010a7e06f40268081011209e408281150e72025c0da40898002008404f853f037a01340898081836a0664399809b000601a408a838d05da06d42fc81990e6620644d88c29135231bc04084f304de10ac01f8a2f016e022407e8108810306d412d80f9079218c4699406980060bb43a1820314ee0b540348162809b008429f809f0002013413c81170e7604142528003020a045439c873b01d61aec04080290a2605444558be304de206406f81ad007e26bc26888af12ae14141138573057e03c43fe4117810206f40cc8733103226bc4d3895716fe39fc74d81e101b6000c0cc85c70a26129c01985ef082a134412d826f00860f2402c81150732467a040c60504dd013600182ed003e0e3412d80430aaa045469e89af12ae013439d81ab07f901360218555022a007c1a6826f04b606641e4805909a2000c02684a109ee054434b914305a6060200bc0030e7610340828081002e22ac0e681a511c21e7444241138e7603ac0148151020d03f606d817f06820e12035c74305aa13ea010c00100d61aec07e853f0e761f140104111866e46fa05ac00305e6047405a8c37074a0d442f281790d99043600184a70a26165c4d182f30bde12e419241038686231c23340fd80060004035810501fa1cec08188ab0102218c5648b2d1a7a17fc4d381f700061cec455808101d6054408380ef1676035407188e1030e0dc432e91d081c71cec35d86f124ee038a040c003020a1cec35d840d206a020201cc003071a00e421c848281df041439d86bb0a26129407780e3074a04744704107809a03e201cc0030e761aec3789143197213043f987c700722eea071c73b0d761bc407581a30a3206140718a6f00cd0416001873b035102061068081093a382a081c00100d600a60018a7b22861cec075806701a20bc401440fd8e7603ac18983c1029901ae153806a81c3000c1c682ed06ba31642f78439190d02a66df800280d714fc05480e110c62d44596866b0e66449c03540f980060bb41c680c9063e146428b85cc81e719ac72340ef894a30dc2bd85390d4206142f0404d8006144c25382ed071a03243508185177603bc0268afb097e3e32077d16906ad038600180a9052a03841ac80ef044220644d489b119a230a44318b3b0fae391c27984ad155e170c01f80b7011204240bf80db01ca0d041c28af681df000c000874305aa00ec3fe9249063503860018295003e144c27986071b4a324c0b5803281a7000c17984b901a610140ba40a9800615b415380010152006407080f3176a04e443181870a1e1a94564866b01de2aba079c0030152000400c926301c2088440c89a918de1ef415386c30ed61db41a584a91a1e0bcc8a1832f016e218c3358c0481c30d9c00040938f7a19ea00cc0030f7a0a5407080650f1a2ed43c7914301a208540bb85c313c2061c049801904ca279c620406580061b0c032876d0696343c179927101a2096403d40e180061ef401d867a81530a9c00086fb0b8e129c07980a90442218c2898b51165a2b243358aaf069a34f401f80e1135226bc4d8857319a231bc4ab8c2926d23cec283854d094625040bf89270d42138431885810b4d03be2b980e08153000c25387bd0d861d0c76883291d7e0fbc8ad82f301de153c05480b481e7000c25387bd0d8603cc71d81f1088e0fbc25c8743041e2f62079c211000503b60018327038a320a032c2950d8601942a0820a81d7000c35d8edc81c7054428c8348814b0614052403980720e1206fc0030d7606ac1df4001854e000429f40dd80061e2435e834b0ed60bcc409832724ee2752000c00301ba06f404f81f3000206bc08a80e304b6037c13c8103110226cc02340df8006000406e809f01c6096c0f980c9019e02f44499263036a0f1c06f40e3800607cc0d78115037a0a540668279132e0a0471d802881bb000c4318b0b16b200040d780e315ee00345968ac903d60b8c3978a1308b6011c2ff89af134e22bc4ab8bb116fe2e7c74f842108462abc22b811701ba00fc13a83cb059615642a88504801b016c00640e38006218c0008b59019a2cb405e80c9019e2cec06a92791126037e02384f7134e21b418f40d3800612e41c44063975a0e92030c00300c601840c38405029d003600184f3001a037c4708029003227540e686c105e613146408beb22860b4c149825101a615e400885192171034e7d682910d3900a6001829509e6037c06988e10052170c22e80e28053000c26284c30dda00a2071c00309e60a5437b85c310f601ec2bd85110dd5037e00184f3052a061c20280d102a6170c178844081a7000c4708c9f0bba) (ReplayFast.packedGroup 6 0x3344637830512ae30a46aa80ab001200441e481f50c6200fc28381b10b4e140c4a0400998de09bc12d8603051e06d41e3842d003a168c09b80c10011009600080f9004e0462002c6c30092044c0798025000a05140a8804d0869011e001805d006a07cc03a8281037a0c74001825b0332025c02389a9135e33445d889db0622078407082d5230206b40fa405d800203e408c842f033d00f608981d900de032a001c1a7006a09bc01e8003036a17f414a8001033203e404580d9022a017c13c83bd01ca26c461484f3080200fc085817f00b900f6153853f006a01c415381bd063a00040f9819904de028c0da85fd00a2045402f804b077a00f413c405181f20a542798123032e067c156816d086900d6153812d10c62d4429f803501720d3409a80511591054e2198556826b000407c81130e86066c07082d505f206bc724819302ba1f1c70740b990c604b45af80010a7e03e45578b51006a044c279800301160d6405c8b3b159203f440c803f15ee039431089b1035a30a43dc811c825b000401a86c30f7a16f40654123822608cc0f4855c823300048bb82fd024a483c687811881e703e419382630246267429a889f0869036600080f9024a19d2001c003000102e614a80a9031e064436282ad08ed01c600080d900e1004600084a70142144c2ae89c51f9a02e42f784e9086a004412e818a8143049400f40038b12044c0d98003031e1b14156815a8117000407c803b033500d6153803501160284079886315922d44028c0fd00a20ef2079c8630439028629f8001006a012c4318ac916b22abc0518410811714fc03ac00101160c9c07c804903d2002a038c113052a01d40ec814102ca343c0d4404b81f20bf4687817c806b0a9c29f8001006a01c407c804b10c6067c557842f0c06166440c805193523344079404b81c2000407c8049025a0b540c98187176a012a024c43104c2062a01ac2a70a7e0a9c05091cd0002065c01a80b700a206b407c804902a6218c0cf812d16a22abc59d842f02fe1b5c2fe8af70b3225cc614800880930a9c00081130a7e038402881350091054e15381530a7d00d60b080348093181c0244153868e02860008153032e0144050803481b3036400040f78a8208540a680f700cd056e0ad90fb052a11ea0d9c113052a204a001c3cd000506be16c800283571654001402f805e000a0abc157000506a623a8002834f15b400141a583e2000a050c0a100050686452800281cf039c001419f88fe000a0cec19f000500d601a800283370c6c00140c98192000a0cbc817000506564738002832319dc001418f9152000a0c6c8930005062e46f80028313062c001418385e2000a0c0c1af00050146028800282fb291c001417788ba000a0bacafb000501ee03d800282e7324c001416f993e000a0b5c8ab000505963b48002807700ec00141638676000a03fc07f0005058630f800282bb106c001415b88a2000a0acc2d1000505568ef800282a74d0c001414fa48e000a0a6cf55000505268a18002828738bc0014141a016000a09dcca1000504e624a8002826b39bc00141339c76000a098cdf5000504be5e68002825b2e6c001412998b2000a092c38d00050346068800282432dec001411f85da000a015c02b037d0476197800282330cc400141178656000a089c2ef0005040e1fc800281ff0fec00140f987e2000a07bc1d5000503c60e9800281c30e64001404f8006022c193804e8197054400182ef03b2022c06540d980060bbc9a181d901160544065c327001e001425487ea813f144c16f408b8006076413181230d96402c3c6836880a7000c25383f105de014a000c2a7000101363e884eb143d00c62c486071961000629f804d0062027c000404d8006022c018804d0e860b54021819f0ff61ff45dd8063007615140c281391f65031e0528bba815f032c001408b80620004045809f9532218c08a837504f1022e001804d00020d8c3a1810505aa010c0cf808b04861fec3fe8b4b0f7a2eec17c83f71605025e13c837704dd020e11d8002806314fc026800106c6007c03480fd009a00041b1801f00d2218c02f401f80060bb400f806b012e020c3e384e90cde00c464a8d8b0642038204bc00305da0ff202fc115071609ba026c53f000600041b1805f03e6027c0de826f07160ddc08a8279035e066439386050136013400183c7036a096c16a853d019209bc30281f3035e06643548727051e033c03b8281063a031c06c914706b625e43bd865d05d60ba4637831f0c62007203bc8eb176a1fe2026c003035e026c12d83c900060bb4226804d0136096c0d7819904de027c07680970112251c4a6828117e22e8c4ab80771c7d026e00182ed00fe193420581db003e0b5429e80af0d2203c46be8011097e0e945d6809a81e303dc82c90d725aa08ac1d240d98d5203e432f866101e225e467389db03c246040d682c517da0bac174896b17aa0362078ccd1174a03c207cc6a91b72137c26e80f112aa25e44e385d113b6379c13e40f199a2261414b86d5028e0bac174828280bf017c08140d58006033c17682cd05a607a40a8806706e2029423e8011097e0e94907832a80bf017c07c40638006450c9b28b9b240e0aec207405f800606bc16a805f01e200044318b5916762d4455786a90e4e17f403180d5165a19ac686909901fe))) (q (q (ReplayFast.packedGroup 6 0x15400380d7007e00440bd8171084a0dcc00d813f06b203945d082b112060a5400684f3003202dc66881b70b8612b471f401b8022181c28984f30066369462e869e8023003c0038125003e10ac0a7807b0192001c2798011086e15dc0f487c709ca14542b84011800e049400f812902ea416486b81790159003e29f80070e860b54035803b205e1ff42bd8062801b00040038775068a1ef40324007854e14fc000800f027e0044093857f001a001c00d81b7004a05ec04a80a6803700340278006802300340088006801b14fc000800f027e001c09e80910302086400d81b7073a1ac400681270afe00740bd81710e62107a00ec001001e04fc093857f000e060410c8091019e0324053818d09ee1cc404c8fe4801b0034003401b8002001c0c0821902be003c09f813d0122007401187ab11d6006c28c80e902f605c439884db0fca10942eb831f06c6055a011c01d01ba001a00ec0070f121af414a8133034a130c25c819521e5003e29f8001000e04f404881810432028c398800f0226014c01281b7002a0e740bd80a702a61ac448581eb06e600fc0228979130223844c2823102ce051c11182450a1206b49088026801f000404880070302086409e87310146057c05e817b02e207ac212800f036e0e746a08373014d003e28984a70f12023c0a480c30a1e027405f809e800f000402080010006002c04880550d5204f40078127003a00240db8015073a00940bd802304321cac4858979176233444c2830513964834722814702ce06c42598245000e062c49f84190a4609f2011c00100120e7400a81b7024e015404880230002000c04880550d5205a402187291c8a25ac5f88bd50582051c0f0850902aa009e0a8809e804b002407c8113024a09fa00ec001001e04f40af801d02f6009410c80010122000402a80a702d20d341994025800204f40af801d02f610940b8800f024e024402a86a9042e00940db8015073a009c09f83390afe261c4e4839503720f440a3896b048e092c124865f08be233449c802b091e1b6a013c0010006002c09e8025073a00540db801d02e205ec007812701220154354851302d2010c3949091033a0c0c72284d909aa160c4b58bf117aa0b046fc814703c2114c0aa893b02a21434727918c804b000400e800f024e024402a813d004a04fc84d8002804b03840ab84a70a26027c044855d09723f34815401d8002057c0078091027a006c0db8015073a007410c80010006002c02a872b014e049c3548169069a424414d84d909aa25ac4b98bf117aa0ec47b08bd71d960d3c290401d8002049c02a801d0047425409f401d80020494053812700aa1aa40b4872901bd006e09280c9019e055c5da8057014a035403b400f8002015409e80910146029c09f800f001201440db8015073a0864025872b02f607ac485897913022614440821b0cfe091420c818a801f0004051813f027a02440af801b02f605c400781b7073a007452d822913910076000800b036e029c09f80e500aa04f4048865f0cc20d64237821f130216142c38881049e42ea007c001014604f400d817102f604fc05384f3052a024402a86a902661ca438a821901c2003c407808101a61e34031401b8002000c0af80a3027e029c02a8091024a026c1ac8219172600fc00d81b7002a0e74237909312f225fc5d889850762086c5eb82490a96123c49c89cb08bd006e092809b052a00b2007c00101c20a540bd815f00aa01fc2a084a90f1a003c01b8073021e0f644b58c2f1bc1002e00081e28007052c000c2a70a7e006c0008035003900060008003060e01240054001854e14fc000801b003a009a000c027004a006c00187250002044c53d803d0282045c0118035045d008e000801b0046009e15380250006218c1e240258036000c39280010226009c35d80eb01e2058c01281a113ea1e7407f814d241e011c05880f4808f00040238027854e14fc026800b81c2016c07080ed0002006c021919f0106009c07c81130d86014c0ec8093001604840b28bb520021d8c07d82f7095602ba02dc00101f2044c0978117241e06aa026c53f0093022c00dc2a70035011e098853e803714fc001801b000204c40624045830e01e201ec0d102ee23840b7401b854e006c43180450005006e00181990e4e07ca001c2a70006011c00d801d0a7d006e29f801b04de011c12d8603007a025c40c89af176206f400180010262013c188403d808e000c01e853e806b000409880f902261cec53d808501d6019c01a80d10236060c08e86ef025619442e1404780060044000401b8006218c29f804700362d6400ec0010226054c03e401b90c6000c000853f026203f4023821d103226c461489a716fe26bc5d888af15922abc5098869001200745af8af70d62468c0f58d05245a1ebc01f8457044a13547b2827511de0f2c00d8f2111a1011e000813115922abc01480cd16b2016c208403d800203e4092813b0312050c0598100806b03e439d80eb14f6019c068818302261f6a018c6bb0e7606843c48086805f16243038173006100960788749005e20ac47080d10299007600080f908d20622008c2950366039c0bb80f70b85000e15380030a7d002606581030079000e03a8047006a0e3c140826f0006096c3018199051e00040898153004a04d413c8097022a20644d489af1362) (ReplayFast.packedGroup 4 0x54004808d036e0e441dd829b002618cc4b5897303ee0ec4269828b20c50056000800b00060034093817b06e600fc05d87370afe057c0b8842525c60fb448189070a763344637895712824da48314011801a001c3a180e105aa06740ac87fb02a2031a002c001001e05ec22d8055001a049c28984a702d2029c1a6801104320dcc39b803f000a06dc00a829b12d625cc5bf8c8518520ec402c8ecb09a215cc2a684a30bde05fc06d86a1021218c406085a710120082002c0010006002c003801104321cdc0bd80a706e600341a68513054e04f4093800502be006400d84d100b224b44958cd118de243c5ca8b7f26d232a43c188371d3603040888de08037001c3de86c3094e144c2f787231f9a083c2ae806d0ed900660008003014e129c0bd82a7027a18c441c855d021e3f346f085ef1222134449780588023001c02185130e86038416a819d02b21ff43fd815117760614827400f800200340038125019e007c064813f00d2035410c853d00ee0eec3188106801b0034003873b01d643ec017800f14f6019c01e86bb052a004400c85c3098602d409c8553045d0066007800700620032008c007001a1aec39d889b0151003e0038029001b0a9c29f8007001a03e414a84f302460a540d9818f07cd003629f8001001e08640af813d014e)) (q (ReplayFast.packedGroup 2 0xdc405380a50cba118403e815e80170004002813f001a17cc0934009800a001c001873b001a047c09280c902d6018447081a3030a00e2002c00d000e000c39d816b014203ac0a8810d01dd000e153853f0002000c00582a7027a01540068127000e003c0bd8005027e029c1a680e502d2010c00882190e6e) (ReplayFast.packedGroup 1 0x153853f000e000c0048017000204f4000800b001205ec0068127000a04fc2bf80070006041410c873b01d6054407188e1030e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2458773 : (runProg 6 (evenMask 217) (s2458773,get4 s2458773 0) p2458773).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H2_R1.H2 := by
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z255 := (m.upC 5 0 [7, 13] (by decide))
  have Z256 := (m.upC 5 0 [7, 21] (by decide))
  have Z257 := (m.upC 5 0 [7, 37] (by decide))
  have Z258 := (m.upC 5 0 [1, 13] (by decide))
  have Z259 := (m.upC 5 0 [1, 21] (by decide))
  have Z260 := (m.upC 5 0 [1, 37] (by decide))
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
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z377 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z383 := (m.upC 8 0 [10, 0, 40] (by decide))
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
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z425 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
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
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z500 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z512 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z513 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z530 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z533 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z534 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z537 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z583 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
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
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z647 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z648 := (m.upC 13 0 [15, 5, 45] (by decide))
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
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z763 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z775 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z781 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z809 := (m.upC 16 0 [20, 24, 0] (by decide))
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
  have Z849 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z850 := (m.upC 17 0 [16, 21, 25] (by decide))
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
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z922 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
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
  have Z954 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z959 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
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
  have Z1056 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1065 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1071 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1073 := (m.upC 21 0 [23, 5, 53] (by decide))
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
  have Z1168 := (m.upC 23 0 [22, 19, 31] (by decide))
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
  have Z1234 := (m.upC 24 0 [28, 16, 56] (by decide))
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
  have Z1271 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1272 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1283 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1290 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1296 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1297 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1298 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1301 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1303 := (m.upC 25 1 [24, 17, 9] (by decide))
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
  have Z1328 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1330 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1334 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1336 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1349 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1350 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1351 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1356 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1360 := (m.upC 26 1 [24, 30, 10] (by decide))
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
  have Z1424 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1425 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1436 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1444 := (m.upC 28 0 [30, 12, 60] (by decide))
  have Z1445 := (m.upC 28 0 [24, 20, 12] (by decide))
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
  have Z1500 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1505 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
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
  have Z1552 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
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
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1597 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1601 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1602 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1603 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1607 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1608 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1615 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1619 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1624 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1625 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1630 := (m.upC 31 1 [27, 23, 15] (by decide))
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
  have Z1695 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1718 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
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
  have Z1749 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1772 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1783 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1804 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1806 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1815 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1821 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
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
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1920 := (m.upC 37 0 [39, 45, 5] (by decide))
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
  have Z1958 := (m.sepC 38 (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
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
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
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
  have Z2118 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2121 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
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
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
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
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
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
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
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
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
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
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2617 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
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
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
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
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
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
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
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
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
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
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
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
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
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
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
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
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3627 := (m.bitC 32 3 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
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
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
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
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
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
  have Z3917 := (m.pairC 1 0 41 0 (by decide))
  have Z3918 := (m.pairC 1 1 41 0 (by decide))
  have Z3919 := (m.pairC 1 0 42 0 (by decide))
  have Z3920 := (m.pairC 1 1 42 0 (by decide))
  have Z3921 := (m.pairC 1 0 44 0 (by decide))
  have Z3922 := (m.pairC 1 1 44 0 (by decide))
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
  have Z3989 := (m.pairC 7 0 31 0 (by decide))
  have Z3990 := (m.pairC 7 1 31 0 (by decide))
  have Z3993 := (m.pairC 7 0 41 0 (by decide))
  have Z3994 := (m.pairC 7 1 41 0 (by decide))
  have Z3995 := (m.pairC 7 0 42 0 (by decide))
  have Z3996 := (m.pairC 7 1 42 0 (by decide))
  have Z3997 := (m.pairC 7 0 44 0 (by decide))
  have Z3998 := (m.pairC 7 1 44 0 (by decide))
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
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4091 := (m.pairC 31 0 41 0 (by decide))
  have Z4092 := (m.pairC 31 0 42 0 (by decide))
  have Z4093 := (m.pairC 31 0 44 0 (by decide))
  have Z4095 := (m.pairC 31 0 49 0 (by decide))
  have Z4096 := (m.pairC 31 0 50 0 (by decide))
  have Z4097 := (m.pairC 31 0 52 0 (by decide))
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4101 := (m.pairC 31 0 62 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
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
  intro h36 h45 h58 h59 h64 h76 h100 h112 h120 h122 h123 h125
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u45 := negOk (f:=f) (i:=45) (fun eq => h45 ((cell (p:=z) (x:=44) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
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
  have u48 := (R u112 Z2435 112)
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u128 := (R u64 Z3264 64)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2458773 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R u57 Z2924 57),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z931,Z3926,Z931,Z931⟩,Z1517,(R u36 Z2238 36)⟩,⟨⟨(R u71 Z311 71),Z3333,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨(R u70 Z1089 70),Z4003,(R u70 Z1089 70),(R u70 Z1089 70)⟩,(R Z1635 u128 128),Z2424⟩,⟨⟨Z533,Z3572,Z533,Z533⟩,⟨Z1269,Z4083,Z1269,Z1269⟩,(R u36 Z1821 36),Z2604⟩,⟨⟨Z751,Z3792,Z751,Z751⟩,Z1390,(R u57 Z2072 57),Z2770⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),(R (R (R Z3101 u122 122) u123 123) u128 128),(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z974,Z3945,Z974,Z974⟩,Z1545,Z2317⟩,⟨⟨(R u1 Z379 1),Z3386,(R u1 Z379 1),(R u1 Z379 1)⟩,⟨(R u7 Z1126 7),(R Z4022 u76 76),(R u7 Z1126 7),(R u7 Z1126 7)⟩,(R u65 Z1679 65),(R (R u112 Z2485 112) u128 128)⟩,⟨⟨Z618,Z3620,Z618,Z618⟩,⟨Z1306,(R Z4114 u45 45),Z1306,Z1306⟩,(R u6 Z1909 6),(R Z2645 u123 123)⟩,⟨⟨(R u65 Z828 65),Z3840,(R u65 Z828 65),(R u65 Z828 65)⟩,(R Z1422 u76 76),Z2121,(R u120 Z2793 120)⟩⟩,⟨⟨⟨Z162,(R (R (R Z3206 u122 122) u125 125) u128 128),Z162,Z162⟩,⟨Z1002,Z3965,Z1002,Z1002⟩,Z1571,(R u112 Z2359 112)⟩,⟨⟨Z434,Z3446,Z434,Z434⟩,⟨Z1168,Z4042,Z1168,Z1168⟩,Z1725,(R u121 Z2523 121)⟩,⟨⟨(R u70 Z664 70),Z3689,(R u70 Z664 70),(R u70 Z664 70)⟩,⟨(R Z1345 u59 59),(R Z4135 u45 45),(R Z1345 u59 59),(R Z1345 u59 59)⟩,(R u70 Z1949 70),(R u120 Z2678 120)⟩,⟨⟨Z868,Z3877,Z868,Z868⟩,Z1459,(R Z2167 u122 122),(R u120 Z2835 120)⟩⟩,⟨⟨⟨(R u70 Z277 70),(R (R Z3263 u123 123) u125 125),(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z1045,Z3983,Z1045,Z1045⟩,(R u64 Z1597 64),Z2401⟩,⟨⟨Z480,Z3515,Z480,Z480⟩,⟨(R u57 Z1226 57),Z4062,(R u57 Z1226 57),(R u57 Z1226 57)⟩,Z1772,Z2570⟩,⟨⟨(R u7 Z701 7),Z3746,(R u7 Z701 7),(R u7 Z701 7)⟩,⟨(R Z1374 u123 123),Z4165,(R Z1374 u123 123),(R Z1374 u123 123)⟩,(R u71 Z1993 71),Z2730⟩,⟨⟨Z898,Z3906,Z898,Z898⟩,Z1487,Z2205,(R u120 Z2888 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u57 Z2928 57),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z939,Z3930,Z939,Z939⟩,Z1522,Z2252⟩,⟨⟨Z315,Z3341,Z315,Z315⟩,⟨(R u70 Z1097 70),Z4009,(R u70 Z1097 70),(R u70 Z1097 70)⟩,(R Z1639 u128 128),(R u112 Z2462 112)⟩,⟨⟨Z551,Z3578,Z551,Z551⟩,⟨Z1283,Z4088,Z1283,Z1283⟩,Z1852,Z2617⟩,⟨⟨(R Z786 u76 76),Z3806,(R Z786 u76 76),(R Z786 u76 76)⟩,Z1394,(R u121 Z2093 121),(R u120 Z2780 120)⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),(R u57 Z3110 57),(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z978,Z3949,Z978,Z978⟩,Z1550,(R Z2325 u125 125)⟩,⟨⟨(R u65 Z402 65),Z3415,(R u65 Z402 65),(R u65 Z402 65)⟩,⟨(R u71 Z1139 71),(R Z4027 u76 76),(R u71 Z1139 71),(R u71 Z1139 71)⟩,(R u65 Z1685 65),(R u57 Z2490 57)⟩,⟨⟨(R Z627 u69 69),Z3645,(R Z627 u69 69),(R Z627 u69 69)⟩,⟨(R Z1317 u122 122),Z4120,(R Z1317 u122 122),(R Z1317 u122 122)⟩,(R u6 Z1918 6),(R u36 Z2650 36)⟩,⟨⟨(R u65 Z835 65),Z3859,(R u65 Z835 65),(R u65 Z835 65)⟩,Z1428,(R Z2140 u58 58),Z2804⟩⟩,⟨⟨⟨(R u6 Z257 6),(R (R Z3210 u122 122) u128 128),(R u6 Z257 6),(R u6 Z257 6)⟩,⟨Z1019,Z3969,Z1019,Z1019⟩,Z1576,Z2363⟩,⟨⟨Z446,Z3479,Z446,Z446⟩,⟨Z1194,Z4047,Z1194,Z1194⟩,(R Z1742 u100 100),(R u121 Z2531 121)⟩,⟨⟨(R u70 Z673 70),Z3708,(R u70 Z673 70),(R u70 Z673 70)⟩,⟨Z1349,Z4147,Z1349,Z1349⟩,Z1958,(R u120 Z2686 120)⟩,⟨⟨Z876,Z3883,Z876,Z876⟩,Z1466,Z2183,(R u120 Z2839 120)⟩⟩,⟨⟨⟨(R u7 Z285 7),(R u64 Z3277 64),(R u7 Z285 7),(R u7 Z285 7)⟩,⟨(R Z1054 u69 69),Z3987,(R Z1054 u69 69),(R Z1054 u69 69)⟩,(R u64 Z1607 64),(R u112 Z2410 112)⟩,⟨⟨Z493,Z3524,Z493,Z493⟩,⟨(R u57 Z1234 57),Z4067,(R u57 Z1234 57),(R u57 Z1234 57)⟩,Z1789,Z2579⟩,⟨⟨(R u71 Z714 71),Z3763,(R u71 Z714 71),(R u71 Z714 71)⟩,Z1378,(R u71 Z2000 71),Z2745⟩,⟨⟨Z905,Z3910,Z905,Z905⟩,Z1494,(R Z2219 u123 123),(R u120 Z2895 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R u121 Z2944 121),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z948,Z3936,Z948,Z948⟩,Z1528,Z2303⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3373,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨(R u70 Z1103 70),Z4013,(R u70 Z1103 70),(R u70 Z1103 70)⟩,(R u1 Z1649 1),(R u112 Z2468 112)⟩,⟨⟨Z583,Z3593,Z583,Z583⟩,⟨(R Z1293 u58 58),(R Z4093 u45 45),(R Z1293 u58 58),(R Z1293 u58 58)⟩,Z1883,Z2624⟩,⟨⟨(R u1 Z802 1),Z3823,(R u1 Z802 1),(R u1 Z802 1)⟩,Z1405,(R u121 Z2102 121),Z2784⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R u57 Z3123 57),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z984,Z3953,Z984,Z984⟩,Z1562,Z2329⟩,⟨⟨(R u65 Z409 65),Z3432,(R u65 Z409 65),(R u65 Z409 65)⟩,⟨(R u71 Z1148 71),Z4032,(R u71 Z1148 71),(R u71 Z1148 71)⟩,(R u36 Z1696 36),(R u57 Z2499 57)⟩,⟨⟨(R u6 Z638 6),Z3656,(R u6 Z638 6),(R u6 Z638 6)⟩,⟨(R Z1321 u122 122),Z4125,(R Z1321 u122 122),(R Z1321 u122 122)⟩,(R u6 Z1925 6),(R u36 Z2657 36)⟩,⟨⟨Z849,Z3863,Z849,Z849⟩,Z1445,Z2144,Z2819⟩⟩,⟨⟨⟨(R u6 Z263 6),(R u64 Z3221 64),(R u6 Z263 6),(R u6 Z263 6)⟩,⟨Z1031,Z3975,Z1031,Z1031⟩,Z1582,(R u112 Z2368 112)⟩,⟨⟨Z466,Z3493,Z466,Z466⟩,⟨(R u120 Z1202 120),Z4052,(R u120 Z1202 120),(R u120 Z1202 120)⟩,Z1746,Z2557⟩,⟨⟨(R u70 Z679 70),Z3715,(R u70 Z679 70),(R u70 Z679 70)⟩,⟨Z1354,Z4152,Z1354,Z1354⟩,(R u7 Z1968 7),Z2700⟩,⟨⟨Z884,Z3897,Z884,Z884⟩,(R Z1477 u125 125),(R Z2193 u59 59),Z2844⟩⟩,⟨⟨⟨(R u7 Z297 7),Z3320,(R u7 Z297 7),(R u7 Z297 7)⟩,⟨(R u6 Z1063 6),Z3993,(R u6 Z1063 6),(R u6 Z1063 6)⟩,Z1616,(R u112 Z2414 112)⟩,⟨⟨Z516,Z3548,Z516,Z516⟩,⟨(R u121 Z1251 121),Z4072,(R u121 Z1251 121),(R u121 Z1251 121)⟩,(R Z1797 u100 100),(R Z2588 u122 122)⟩,⟨⟨(R u71 Z723 71),Z3780,(R u71 Z723 71),(R u71 Z723 71)⟩,Z1382,Z2005,(R Z2751 u125 125)⟩,⟨⟨Z919,Z3914,Z919,Z919⟩,Z1508,Z2223,(R u120 Z2904 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R (R Z3076 u58 58) u59 59),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z954,Z3941,Z954,Z954⟩,Z1534,Z2309⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3380,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨(R u7 Z1116 7),(R Z4017 u76 76),(R u7 Z1116 7),(R u7 Z1116 7)⟩,(R u65 Z1670 65),(R u112 Z2476 112)⟩,⟨⟨Z610,Z3602,Z610,Z610⟩,⟨Z1297,Z4099,Z1297,Z1297⟩,Z1895,Z2639⟩,⟨⟨Z814,Z3833,Z814,Z814⟩,Z1412,(R u121 Z2109 121),Z2788⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R u64 Z3174 64),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z998,Z3959,Z998,Z998⟩,Z1566,(R (R Z2353 u45 45) u48 48)⟩,⟨⟨Z424,Z3439,Z424,Z424⟩,⟨(R u71 Z1155 71),Z4037,(R u71 Z1155 71),(R u71 Z1155 71)⟩,(R u36 Z1707 36),(R u57 Z2506 57)⟩,⟨⟨(R u6 Z650 6),Z3663,(R u6 Z650 6),(R u6 Z650 6)⟩,⟨Z1334,Z4130,Z1334,Z1334⟩,(R u70 Z1941 70),(R u36 Z2667 36)⟩,⟨⟨Z858,Z3873,Z858,Z858⟩,Z1454,Z2161,Z2824⟩⟩,⟨⟨⟨(R u70 Z273 70),(R (R (R Z3258 u123 123) u125 125) u128 128),(R u70 Z273 70),(R u70 Z273 70)⟩,⟨Z1037,(R Z3979 u76 76),Z1037,Z1037⟩,Z1586,Z2374⟩,⟨⟨(R Z473 u76 76),Z3508,(R Z473 u76 76),(R Z473 u76 76)⟩,⟨Z1216,Z4057,Z1216,Z1216⟩,(R u36 Z1752 36),(R Z2565 u58 58)⟩,⟨⟨(R u7 Z691 7),Z3721,(R u7 Z691 7),(R u7 Z691 7)⟩,⟨(R Z1370 u123 123),Z4157,(R Z1370 u123 123),(R Z1370 u123 123)⟩,(R u7 Z1977 7),Z2722⟩,⟨⟨Z894,Z3901,Z894,Z894⟩,Z1481,Z2198,Z2849⟩⟩,⟨⟨⟨(R u71 Z303 71),Z3325,(R u71 Z303 71),(R u71 Z303 71)⟩,⟨(R u6 Z1073 6),(R Z3997 u45 45),(R u6 Z1073 6),(R u6 Z1073 6)⟩,Z1624,Z2419⟩,⟨⟨(R Z524 u76 76),Z3566,(R Z524 u76 76),(R Z524 u76 76)⟩,⟨(R u121 Z1258 121),Z4077,(R u121 Z1258 121),(R u121 Z1258 121)⟩,(R u36 Z1806 36),(R Z2593 u122 122)⟩,⟨⟨(R u71 Z730 71),Z3786,(R u71 Z730 71),(R u71 Z730 71)⟩,Z1386,(R u120 (R u112 Z2045 112) 120),Z2759⟩,⟨⟨Z925,Z3920,Z925,Z925⟩,Z1512,(R u36 Z2231 36),(R (R u120 Z2909 120) u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R u57 Z2925 57),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z933,Z3927,Z933,Z933⟩,Z1518,Z2239⟩,⟨⟨(R u71 Z312 71),Z3335,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨(R u70 Z1091 70),Z4004,(R u70 Z1091 70),(R u70 Z1091 70)⟩,(R Z1636 u128 128),Z2425⟩,⟨⟨Z534,Z3574,Z534,Z534⟩,⟨Z1271,Z4084,Z1271,Z1271⟩,(R u36 Z1823 36),Z2607⟩,⟨⟨(R Z763 u48 48),Z3801,(R Z763 u48 48),(R Z763 u48 48)⟩,Z1391,(R u57 Z2074 57),Z2771⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),(R (R Z3102 u122 122) u123 123),(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z975,Z3946,Z975,Z975⟩,Z1546,Z2320⟩,⟨⟨(R u1 Z383 1),Z3388,(R u1 Z383 1),(R u1 Z383 1)⟩,⟨(R u7 Z1127 7),(R (R Z4023 u45 45) u76 76),(R u7 Z1127 7),(R u7 Z1127 7)⟩,(R u65 Z1681 65),(R (R u112 Z2486 112) u128 128)⟩,⟨⟨Z619,Z3627,Z619,Z619⟩,⟨Z1307,Z4116,Z1307,Z1307⟩,(R u6 Z1912 6),(R Z2646 u123 123)⟩,⟨⟨(R u65 Z830 65),Z3841,(R u65 Z830 65),(R u65 Z830 65)⟩,(R Z1424 u76 76),Z2124,(R u120 Z2794 120)⟩⟩,⟨⟨⟨(R (R Z189 u76 76) u100 100),(R (R (R Z3207 u122 122) u125 125) u128 128),(R (R Z189 u76 76) u100 100),(R (R Z189 u76 76) u100 100)⟩,⟨Z1003,Z3966,Z1003,Z1003⟩,Z1572,Z2360⟩,⟨⟨Z437,Z3469,Z437,Z437⟩,⟨(R Z1187 u56 56),Z4043,(R Z1187 u56 56),(R Z1187 u56 56)⟩,Z1727,(R u121 Z2525 121)⟩,⟨⟨(R u70 Z667 70),Z3691,(R u70 Z667 70),(R u70 Z667 70)⟩,⟨(R Z1346 u59 59),(R Z4137 u45 45),(R Z1346 u59 59),(R Z1346 u59 59)⟩,(R u70 Z1950 70),(R u120 Z2680 120)⟩,⟨⟨Z872,Z3880,Z872,Z872⟩,Z1460,(R Z2168 u122 122),(R u120 Z2836 120)⟩⟩,⟨⟨⟨(R u70 Z278 70),(R u64 Z3265 64),(R u70 Z278 70),(R u70 Z278 70)⟩,⟨Z1048,Z3984,Z1048,Z1048⟩,Z1601,(R (R Z2404 u45 45) u48 48)⟩,⟨⟨Z481,Z3519,Z481,Z481⟩,⟨(R u57 Z1229 57),Z4063,(R u57 Z1229 57),(R u57 Z1229 57)⟩,Z1783,Z2571⟩,⟨⟨(R u7 Z703 7),Z3754,(R u7 Z703 7),(R u7 Z703 7)⟩,⟨Z1375,Z4166,Z1375,Z1375⟩,(R u71 Z1994 71),Z2736⟩,⟨⟨Z900,Z3907,Z900,Z900⟩,Z1488,Z2209,(R u120 Z2889 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R (R u57 Z2929 57) u58 58) u59 59),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z942,Z3933,Z942,Z942⟩,Z1523,(R u112 Z2255 112)⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3351,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨(R u70 Z1099 70),Z4010,(R u70 Z1099 70),(R u70 Z1099 70)⟩,Z1640,(R u112 Z2463 112)⟩,⟨⟨Z552,Z3579,Z552,Z552⟩,⟨Z1290,Z4089,Z1290,Z1290⟩,Z1855,(R Z2618 u59 59)⟩,⟨⟨Z792,Z3810,Z792,Z792⟩,Z1395,(R u121 Z2096 121),(R u120 Z2781 120)⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),(R u57 Z3112 57),(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z979,Z3950,Z979,Z979⟩,Z1552,(R Z2326 u125 125)⟩,⟨⟨(R u65 Z403 65),Z3417,(R u65 Z403 65),(R u65 Z403 65)⟩,⟨(R u71 Z1142 71),(R Z4029 u76 76),(R u71 Z1142 71),(R u71 Z1142 71)⟩,Z1687,(R u57 Z2493 57)⟩,⟨⟨(R Z628 u69 69),Z3652,(R Z628 u69 69),(R Z628 u69 69)⟩,⟨(R Z1318 u122 122),Z4121,(R Z1318 u122 122),(R Z1318 u122 122)⟩,(R u6 Z1920 6),Z2651⟩,⟨⟨Z840,Z3860,Z840,Z840⟩,Z1434,(R Z2141 u58 58),Z2806⟩⟩,⟨⟨⟨(R u6 Z258 6),Z3211,(R u6 Z258 6),(R u6 Z258 6)⟩,⟨Z1022,Z3970,Z1022,Z1022⟩,Z1578,Z2365⟩,⟨⟨Z453,Z3488,Z453,Z453⟩,⟨(R u120 Z1196 120),Z4048,(R u120 Z1196 120),(R u120 Z1196 120)⟩,(R Z1743 u100 100),(R u121 Z2532 121)⟩,⟨⟨(R u70 Z674 70),Z3710,(R u70 Z674 70),(R u70 Z674 70)⟩,⟨Z1350,Z4148,Z1350,Z1350⟩,(R u7 Z1962 7),Z2688⟩,⟨⟨Z878,Z3884,Z878,Z878⟩,Z1468,Z2185,(R u120 Z2840 120)⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3317,(R u7 Z286 7),(R u7 Z286 7)⟩,⟨(R Z1056 u69 69),Z3988,(R Z1056 u69 69),(R Z1056 u69 69)⟩,Z1608,(R u112 Z2411 112)⟩,⟨⟨Z500,Z3545,Z500,Z500⟩,⟨(R u57 Z1235 57),(R Z4068 u45 45),(R u57 Z1235 57),(R u57 Z1235 57)⟩,(R Z1794 u100 100),Z2580⟩,⟨⟨(R u71 Z717 71),Z3775,(R u71 Z717 71),(R u71 Z717 71)⟩,Z1379,(R u71 Z2002 71),(R Z2747 u125 125)⟩,⟨⟨Z907,Z3911,Z907,Z907⟩,Z1499,(R Z2220 u123 123),(R u120 Z2897 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R (R (R u121 Z2945 121) u122 122) u123 123) u125 125),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z949,Z3937,Z949,Z949⟩,Z1531,Z2304⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3375,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨Z1105,Z4014,Z1105,Z1105⟩,(R u1 Z1650 1),(R u112 Z2470 112)⟩,⟨⟨(R Z601 u5 5),Z3596,(R Z601 u5 5),(R Z601 u5 5)⟩,⟨(R Z1294 u58 58),Z4095,(R Z1294 u58 58),(R Z1294 u58 58)⟩,Z1886,Z2627⟩,⟨⟨(R u1 Z804 1),Z3824,(R u1 Z804 1),(R u1 Z804 1)⟩,Z1406,(R u121 Z2104 121),Z2785⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3158,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z986,Z3954,Z986,Z986⟩,Z1563,Z2346⟩,⟨⟨(R u65 Z411 65),Z3433,(R u65 Z411 65),(R u65 Z411 65)⟩,⟨(R u71 Z1150 71),Z4033,(R u71 Z1150 71),(R u71 Z1150 71)⟩,Z1701,(R u57 Z2502 57)⟩,⟨⟨(R u6 Z644 6),Z3658,(R u6 Z644 6),(R u6 Z644 6)⟩,⟨Z1322,Z4126,Z1322,Z1322⟩,(R u70 Z1935 70),(R u36 Z2661 36)⟩,⟨⟨Z850,Z3864,Z850,Z850⟩,Z1450,Z2154,Z2820⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3231,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨Z1032,Z3976,Z1032,Z1032⟩,Z1583,(R u112 Z2369 112)⟩,⟨⟨(R Z468 u76 76),Z3500,(R Z468 u76 76),(R Z468 u76 76)⟩,⟨(R u120 Z1204 120),Z4053,(R u120 Z1204 120),(R u120 Z1204 120)⟩,(R u36 Z1748 36),Z2560⟩,⟨⟨Z682,Z3716,Z682,Z682⟩,⟨Z1356,Z4153,Z1356,Z1356⟩,(R u7 Z1971 7),Z2707⟩,⟨⟨Z886,Z3898,Z886,Z886⟩,(R Z1478 u125 125),(R Z2194 u59 59),Z2845⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z3321,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨(R u6 Z1065 6),Z3994,(R u6 Z1065 6),(R u6 Z1065 6)⟩,Z1618,(R u112 Z2415 112)⟩,⟨⟨Z519,Z3550,Z519,Z519⟩,⟨(R u121 Z1252 121),Z4074,(R u121 Z1252 121),(R u121 Z1252 121)⟩,(R u36 Z1801 36),(R Z2589 u122 122)⟩,⟨⟨(R u71 Z726 71),Z3782,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1383,Z2011,(R Z2752 u125 125)⟩,⟨⟨Z921,Z3917,Z921,Z921⟩,Z1509,(R u36 Z2225 36),(R (R u120 Z2906 120) u128 128)⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3098,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z959,Z3942,Z959,Z959⟩,Z1535,Z2311⟩,⟨⟨Z368,Z3382,Z368,Z368⟩,⟨(R u7 Z1120 7),(R Z4018 u76 76),(R u7 Z1120 7),(R u7 Z1120 7)⟩,(R u65 Z1673 65),(R u112 Z2479 112)⟩,⟨⟨Z612,Z3613,Z612,Z612⟩,⟨Z1298,Z4100,Z1298,Z1298⟩,(R Z1900 u69 69),(R Z2641 u123 123)⟩,⟨⟨(R u65 Z821 65),Z3835,(R u65 Z821 65),(R u65 Z821 65)⟩,Z1414,Z2112,(R u120 Z2790 120)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3178,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z999,Z3960,Z999,Z999⟩,Z1567,(R u112 Z2356 112)⟩,⟨⟨Z425,Z3441,Z425,Z425⟩,⟨(R u71 Z1156 71),Z4038,(R u71 Z1156 71),(R u71 Z1156 71)⟩,Z1710,(R u121 Z2516 121)⟩,⟨⟨(R u6 Z651 6),Z3665,(R u6 Z651 6),(R u6 Z651 6)⟩,⟨Z1336,Z4131,Z1336,Z1336⟩,(R u70 Z1944 70),(R u120 Z2674 120)⟩,⟨⟨Z860,Z3874,Z860,Z860⟩,Z1455,(R Z2164 u122 122),(R Z2830 u56 56)⟩⟩,⟨⟨⟨(R u70 Z274 70),(R (R (R Z3259 u123 123) u125 125) u128 128),(R u70 Z274 70),(R u70 Z274 70)⟩,⟨Z1039,(R Z3980 u76 76),Z1039,Z1039⟩,Z1587,Z2380⟩,⟨⟨Z474,Z3509,Z474,Z474⟩,⟨(R u57 Z1220 57),Z4058,(R u57 Z1220 57),(R u57 Z1220 57)⟩,(R u36 Z1754 36),(R Z2566 u58 58)⟩,⟨⟨(R u7 Z694 7),Z3722,(R u7 Z694 7),(R u7 Z694 7)⟩,⟨(R Z1371 u123 123),Z4159,(R Z1371 u123 123),(R Z1371 u123 123)⟩,(R u7 Z1978 7),Z2725⟩,⟨⟨Z895,Z3902,Z895,Z895⟩,Z1482,Z2200,Z2850⟩⟩,⟨⟨⟨(R u71 Z308 71),Z3327,(R u71 Z308 71),(R u71 Z308 71)⟩,⟨(R u6 Z1076 6),(R Z3998 u45 45),(R u6 Z1076 6),(R u6 Z1076 6)⟩,Z1625,Z2420⟩,⟨⟨(R Z525 u76 76),Z3568,(R Z525 u76 76),(R Z525 u76 76)⟩,⟨(R u121 Z1260 121),Z4079,(R u121 Z1260 121),(R u121 Z1260 121)⟩,(R u36 Z1813 36),Z2594⟩,⟨⟨(R u71 Z732 71),Z3787,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1387,(R u120 (R u112 Z2051 112) 120),Z2760⟩,⟨⟨Z926,(R Z3921 u45 45),Z926,Z926⟩,Z1513,(R u36 Z2232 36),(R (R u120 Z2910 120) u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R u57 Z2926 57),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z935,Z3928,Z935,Z935⟩,Z1519,(R u36 Z2243 36)⟩,⟨⟨(R u71 Z313 71),Z3337,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨(R u70 Z1093 70),Z4005,(R u70 Z1093 70),(R u70 Z1093 70)⟩,(R Z1637 u128 128),Z2427⟩,⟨⟨Z537,Z3575,Z537,Z537⟩,⟨Z1272,Z4085,Z1272,Z1272⟩,(R u36 Z1824 36),(R Z2615 u59 59)⟩,⟨⟨(R u112 Z775 112),Z3803,(R u112 Z775 112),(R u112 Z775 112)⟩,Z1392,(R u57 Z2078 57),(R Z2776 u56 56)⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),(R (R Z3104 u122 122) u128 128),(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z976,Z3947,Z976,Z976⟩,Z1547,(R Z2323 u125 125)⟩,⟨⟨(R u65 Z396 65),Z3390,(R u65 Z396 65),(R u65 Z396 65)⟩,⟨(R u7 Z1129 7),(R Z4025 u76 76),(R u7 Z1129 7),(R u7 Z1129 7)⟩,(R u65 Z1682 65),(R (R u112 Z2487 112) u128 128)⟩,⟨⟨Z622,Z3633,Z622,Z622⟩,⟨Z1309,Z4117,Z1309,Z1309⟩,(R u6 Z1914 6),Z2647⟩,⟨⟨(R u65 Z832 65),Z3854,(R u65 Z832 65),(R u65 Z832 65)⟩,(R Z1425 u76 76),Z2126,Z2796⟩⟩,⟨⟨⟨(R u6 Z255 6),(R (R Z3208 u125 125) u128 128),(R u6 Z255 6),(R u6 Z255 6)⟩,⟨Z1004,Z3967,Z1004,Z1004⟩,Z1573,Z2361⟩,⟨⟨Z440,Z3470,Z440,Z440⟩,⟨Z1191,Z4045,Z1191,Z1191⟩,Z1736,(R u121 Z2528 121)⟩,⟨⟨(R u70 Z668 70),Z3696,(R u70 Z668 70),(R u70 Z668 70)⟩,⟨(R Z1347 u59 59),(R Z4138 u45 45),(R Z1347 u59 59),(R Z1347 u59 59)⟩,(R u70 Z1951 70),Z2682⟩,⟨⟨Z873,Z3881,Z873,Z873⟩,Z1462,(R Z2169 u122 122),(R u120 Z2837 120)⟩⟩,⟨⟨⟨(R u70 Z279 70),(R u64 Z3268 64),(R u70 Z279 70),(R u70 Z279 70)⟩,⟨(R Z1051 u69 69),Z3985,(R Z1051 u69 69),(R Z1051 u69 69)⟩,(R u64 Z1602 64),(R (R Z2406 u45 45) u48 48)⟩,⟨⟨Z484,Z3521,Z484,Z484⟩,⟨(R u57 Z1231 57),Z4064,(R u57 Z1231 57),(R u57 Z1231 57)⟩,Z1784,Z2573⟩,⟨⟨(R u7 Z704 7),Z3756,(R u7 Z704 7),(R u7 Z704 7)⟩,⟨Z1376,Z4167,Z1376,Z1376⟩,(R u71 Z1997 71),Z2739⟩,⟨⟨Z902,Z3908,Z902,Z902⟩,Z1492,Z2214,(R u120 Z2891 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R u121 Z2942 121),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z945,Z3934,Z945,Z945⟩,Z1525,(R u112 Z2261 112)⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3352,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨(R u70 Z1100 70),Z4011,(R u70 Z1100 70),(R u70 Z1100 70)⟩,(R u1 Z1644 1),(R u112 Z2465 112)⟩,⟨⟨Z553,Z3589,Z553,Z553⟩,⟨(R Z1291 u58 58),Z4091,(R Z1291 u58 58),(R Z1291 u58 58)⟩,(R (R Z1874 u5 5) u45 45),(R Z2619 u59 59)⟩,⟨⟨(R u1 Z795 1),Z3816,(R u1 Z795 1),(R u1 Z795 1)⟩,Z1402,(R u121 Z2098 121),(R u120 Z2782 120)⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),(R u57 Z3116 57),(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z981,Z3951,Z981,Z981⟩,Z1553,(R Z2327 u125 125)⟩,⟨⟨(R u65 Z405 65),Z3422,(R u65 Z405 65),(R u65 Z405 65)⟩,⟨(R u71 Z1144 71),(R Z4030 u76 76),(R u71 Z1144 71),(R u71 Z1144 71)⟩,Z1693,(R u57 Z2496 57)⟩,⟨⟨Z633,Z3653,Z633,Z633⟩,⟨(R Z1319 u122 122),Z4122,(R Z1319 u122 122),(R Z1319 u122 122)⟩,(R u6 Z1923 6),(R u36 Z2655 36)⟩,⟨⟨Z845,Z3861,Z845,Z845⟩,Z1436,(R Z2142 u58 58),Z2817⟩⟩,⟨⟨⟨(R u6 Z259 6),(R u64 Z3219 64),(R u6 Z259 6),(R u6 Z259 6)⟩,⟨(R Z1025 u5 5),Z3973,(R Z1025 u5 5),(R Z1025 u5 5)⟩,Z1579,(R u112 Z2366 112)⟩,⟨⟨Z454,Z3489,Z454,Z454⟩,⟨(R u120 Z1198 120),Z4049,(R u120 Z1198 120),(R u120 Z1198 120)⟩,Z1744,Z2537⟩,⟨⟨(R u70 Z676 70),Z3712,(R u70 Z676 70),(R u70 Z676 70)⟩,⟨Z1351,Z4150,Z1351,Z1351⟩,(R u7 Z1965 7),(R u120 Z2691 120)⟩,⟨⟨Z880,Z3895,Z880,Z880⟩,Z1471,Z2188,(R u120 Z2841 120)⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3318,(R u7 Z287 7),(R u7 Z287 7)⟩,⟨Z1057,Z3989,Z1057,Z1057⟩,Z1614,(R u112 Z2412 112)⟩,⟨⟨Z512,Z3546,Z512,Z512⟩,⟨(R u121 Z1246 121),Z4070,(R u121 Z1246 121),(R u121 Z1246 121)⟩,(R Z1795 u100 100),Z2583⟩,⟨⟨(R u71 Z720 71),Z3776,(R u71 Z720 71),(R u71 Z720 71)⟩,Z1380,(R u71 Z2003 71),(R Z2748 u125 125)⟩,⟨⟨Z913,Z3912,Z913,Z913⟩,Z1500,(R Z2221 u123 123),(R u120 Z2898 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3052,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z950,Z3938,Z950,Z950⟩,Z1532,Z2306⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3376,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨Z1110,(R Z4015 u76 76),Z1110,Z1110⟩,(R u1 Z1655 1),(R u112 Z2472 112)⟩,⟨⟨(R (R Z602 u5 5) u45 45),Z3598,(R (R Z602 u5 5) u45 45),(R (R Z602 u5 5) u45 45)⟩,⟨(R Z1295 u58 58),Z4096,(R Z1295 u58 58),(R Z1295 u58 58)⟩,Z1889,Z2630⟩,⟨⟨(R u1 Z806 1),Z3825,(R u1 Z806 1),(R u1 Z806 1)⟩,Z1408,(R u121 Z2106 121),Z2786⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R u64 Z3172 64),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z988,Z3957,Z988,Z988⟩,Z1564,Z2348⟩,⟨⟨Z417,Z3436,Z417,Z417⟩,⟨(R u71 Z1152 71),Z4034,(R u71 Z1152 71),(R u71 Z1152 71)⟩,(R u36 Z1704 36),(R u57 Z2503 57)⟩,⟨⟨(R u6 Z647 6),Z3660,(R u6 Z647 6),(R u6 Z647 6)⟩,⟨Z1328,Z4127,Z1328,Z1328⟩,(R u70 Z1938 70),Z2662⟩,⟨⟨Z854,Z3866,Z854,Z854⟩,Z1451,Z2156,Z2821⟩⟩,⟨⟨⟨(R u70 Z271 70),(R Z3237 u59 59),(R u70 Z271 70),(R u70 Z271 70)⟩,⟨Z1034,Z3977,Z1034,Z1034⟩,Z1584,(R u112 Z2371 112)⟩,⟨⟨(R Z469 u76 76),Z3501,(R Z469 u76 76),(R Z469 u76 76)⟩,⟨(R u120 Z1207 120),(R Z4054 u45 45),(R u120 Z1207 120),(R u120 Z1207 120)⟩,(R u36 Z1749 36),(R Z2562 u58 58)⟩,⟨⟨Z686,Z3718,Z686,Z686⟩,⟨Z1360,Z4155,Z1360,Z1360⟩,(R u7 Z1973 7),Z2710⟩,⟨⟨Z889,Z3899,Z889,Z889⟩,(R Z1479 u125 125),(R Z2195 u59 59),Z2846⟩⟩,⟨⟨⟨(R u71 Z301 71),Z3323,(R u71 Z301 71),(R u71 Z301 71)⟩,⟨(R u6 Z1069 6),Z3995,(R u6 Z1069 6),(R u6 Z1069 6)⟩,Z1619,(R u112 Z2416 112)⟩,⟨⟨(R Z521 u76 76),Z3563,(R Z521 u76 76),(R Z521 u76 76)⟩,⟨(R u121 Z1255 121),Z4075,(R u121 Z1255 121),(R u121 Z1255 121)⟩,(R u36 Z1803 36),(R Z2591 u122 122)⟩,⟨⟨(R u71 Z727 71),Z3783,(R u71 Z727 71),(R u71 Z727 71)⟩,Z1384,(R (R Z2035 u48 48) u56 56),Z2753⟩,⟨⟨Z922,Z3918,Z922,Z922⟩,Z1510,Z2226,(R (R u120 Z2907 120) u128 128)⟩⟩⟩,⟨⟨⟨⟨Z35,(R (R (R Z3099 u122 122) u123 123) u128 128),Z35,Z35⟩,⟨Z972,(R Z3943 u76 76),Z972,Z972⟩,Z1538,Z2313⟩,⟨⟨(R u1 Z373 1),Z3384,(R u1 Z373 1),(R u1 Z373 1)⟩,⟨(R u7 Z1122 7),(R Z4019 u76 76),(R u7 Z1122 7),(R u7 Z1122 7)⟩,(R u65 Z1675 65),(R (R u112 Z2482 112) u128 128)⟩,⟨⟨Z613,Z3616,Z613,Z613⟩,⟨Z1301,Z4101,Z1301,Z1301⟩,(R Z1901 u69 69),(R Z2642 u123 123)⟩,⟨⟨(R u65 Z824 65),Z3837,(R u65 Z824 65),(R u65 Z824 65)⟩,Z1416,Z2117,(R u120 Z2791 120)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z3183 u58 58),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1000,(R Z3961 u45 45),Z1000,Z1000⟩,Z1569,(R u112 Z2357 112)⟩,⟨⟨Z431,Z3443,Z431,Z431⟩,⟨Z1158,(R Z4039 u45 45),Z1158,Z1158⟩,Z1718,(R u121 Z2519 121)⟩,⟨⟨(R u6 Z653 6),Z3666,(R u6 Z653 6),(R u6 Z653 6)⟩,⟨Z1339,(R Z4133 u45 45),Z1339,Z1339⟩,(R u70 Z1946 70),Z2675⟩,⟨⟨Z863,Z3875,Z863,Z863⟩,Z1456,Z2165,(R u120 Z2833 120)⟩⟩,⟨⟨⟨(R u70 Z275 70),(R (R (R Z3260 u123 123) u125 125) u128 128),(R u70 Z275 70),(R u70 Z275 70)⟩,⟨Z1041,Z3981,Z1041,Z1041⟩,Z1589,Z2382⟩,⟨⟨Z477,Z3512,Z477,Z477⟩,⟨(R u57 Z1223 57),Z4060,(R u57 Z1223 57),(R u57 Z1223 57)⟩,Z1760,(R Z2567 u58 58)⟩,⟨⟨(R u7 Z695 7),Z3724,(R u7 Z695 7),(R u7 Z695 7)⟩,⟨(R Z1372 u123 123),Z4160,(R Z1372 u123 123),(R Z1372 u123 123)⟩,(R u71 Z1988 71),Z2726⟩,⟨⟨Z896,(R Z3904 u76 76),Z896,Z896⟩,Z1485,Z2201,Z2858⟩⟩,⟨⟨⟨(R u71 Z309 71),Z3328,(R u71 Z309 71),(R u71 Z309 71)⟩,⟨(R u6 Z1077 6),Z4001,(R u6 Z1077 6),(R u6 Z1077 6)⟩,Z1627,Z2421⟩,⟨⟨Z526,Z3569,Z526,Z526⟩,⟨(R u121 Z1261 121),Z4080,(R u121 Z1261 121),(R u121 Z1261 121)⟩,(R u36 Z1815 36),Z2598⟩,⟨⟨Z735,Z3789,Z735,Z735⟩,Z1388,Z2064,Z2761⟩,⟨⟨Z928,(R Z3922 u45 45),Z928,Z928⟩,Z1514,Z2233,(R (R u120 Z2911 120) u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R u57 Z2927 57),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z937,Z3929,Z937,Z937⟩,Z1520,(R u112 Z2250 112)⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3339,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨(R u70 Z1095 70),Z4006,(R u70 Z1095 70),(R u70 Z1095 70)⟩,(R Z1638 u128 128),Z2434⟩,⟨⟨Z550,Z3577,Z550,Z550⟩,⟨Z1277,Z4087,Z1277,Z1277⟩,(R u36 Z1825 36),(R Z2616 u59 59)⟩,⟨⟨(R u112 Z781 112),Z3805,(R u112 Z781 112),(R u112 Z781 112)⟩,Z1393,(R u57 Z2080 57),(R Z2777 u56 56)⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),(R u57 Z3106 57),(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z977,Z3948,Z977,Z977⟩,Z1549,Z2324⟩,⟨⟨(R u65 Z399 65),Z3412,(R u65 Z399 65),(R u65 Z399 65)⟩,⟨(R u7 Z1130 7),(R Z4026 u76 76),(R u7 Z1130 7),(R u7 Z1130 7)⟩,(R u65 Z1684 65),Z2488⟩,⟨⟨Z625,Z3642,Z625,Z625⟩,⟨Z1312,Z4118,Z1312,Z1312⟩,(R u6 Z1915 6),Z2649⟩,⟨⟨(R u65 Z834 65),Z3858,(R u65 Z834 65),(R u65 Z834 65)⟩,(R Z1426 u76 76),(R Z2138 u58 58),Z2797⟩⟩,⟨⟨⟨(R u6 Z256 6),(R (R Z3209 u122 122) u125 125),(R u6 Z256 6),(R u6 Z256 6)⟩,⟨Z1013,Z3968,Z1013,Z1013⟩,Z1575,Z2362⟩,⟨⟨Z443,Z3472,Z443,Z443⟩,⟨(R u120 Z1193 120),Z4046,(R u120 Z1193 120),(R u120 Z1193 120)⟩,(R Z1741 u100 100),(R u121 Z2529 121)⟩,⟨⟨(R u70 Z670 70),Z3707,(R u70 Z670 70),(R u70 Z670 70)⟩,⟨(R Z1348 u59 59),(R Z4139 u45 45),(R Z1348 u59 59),(R Z1348 u59 59)⟩,Z1952,(R u120 Z2684 120)⟩,⟨⟨Z875,Z3882,Z875,Z875⟩,Z1465,Z2170,(R u120 Z2838 120)⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),(R u64 Z3271 64),(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨(R Z1053 u69 69),Z3986,(R Z1053 u69 69),(R Z1053 u69 69)⟩,(R u64 Z1603 64),(R u112 Z2409 112)⟩,⟨⟨Z490,Z3522,Z490,Z490⟩,⟨(R u57 Z1232 57),Z4066,(R u57 Z1232 57),(R u57 Z1232 57)⟩,Z1786,Z2577⟩,⟨⟨(R u7 Z706 7),Z3757,(R u7 Z706 7),(R u7 Z706 7)⟩,Z1377,(R u71 Z1999 71),Z2742⟩,⟨⟨Z903,Z3909,Z903,Z903⟩,Z1493,(R Z2217 u123 123),(R u120 Z2892 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u121 Z2943 121),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z947,Z3935,Z947,Z947⟩,Z1526,(R (R Z2273 u76 76) u100 100)⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3372,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨(R u70 Z1102 70),Z4012,(R u70 Z1102 70),(R u70 Z1102 70)⟩,(R u1 Z1647 1),(R u112 Z2466 112)⟩,⟨⟨Z580,Z3591,Z580,Z580⟩,⟨(R Z1292 u58 58),Z4092,(R Z1292 u58 58),(R Z1292 u58 58)⟩,Z1880,(R Z2620 u59 59)⟩,⟨⟨(R u1 Z798 1),Z3817,(R u1 Z798 1),(R u1 Z798 1)⟩,Z1403,(R u121 Z2100 121),(R u120 Z2783 120)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R u57 Z3118 57),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z982,Z3952,Z982,Z982⟩,Z1561,(R Z2328 u125 125)⟩,⟨⟨(R u65 Z408 65),Z3424,(R u65 Z408 65),(R u65 Z408 65)⟩,⟨(R u71 Z1146 71),(R Z4031 u76 76),(R u71 Z1146 71),(R u71 Z1146 71)⟩,(R u36 Z1695 36),(R u57 Z2497 57)⟩,⟨⟨(R u6 Z635 6),Z3654,(R u6 Z635 6),(R u6 Z635 6)⟩,⟨(R Z1320 u122 122),(R Z4123 u45 45),(R Z1320 u122 122),(R Z1320 u122 122)⟩,(R u6 Z1924 6),Z2656⟩,⟨⟨Z847,Z3862,Z847,Z847⟩,Z1444,(R Z2143 u58 58),Z2818⟩⟩,⟨⟨⟨(R u6 Z260 6),(R u64 Z3220 64),(R u6 Z260 6),(R u6 Z260 6)⟩,⟨(R Z1027 u5 5),Z3974,(R Z1027 u5 5),(R Z1027 u5 5)⟩,Z1581,(R u112 Z2367 112)⟩,⟨⟨Z457,Z3491,Z457,Z457⟩,⟨Z1200,Z4050,Z1200,Z1200⟩,(R Z1745 u100 100),Z2541⟩,⟨⟨(R u70 Z677 70),Z3713,(R u70 Z677 70),(R u70 Z677 70)⟩,⟨Z1353,Z4151,Z1353,Z1353⟩,(R u7 Z1967 7),(R Z2697 u100 100)⟩,⟨⟨Z882,Z3896,Z882,Z882⟩,(R Z1476 u125 125),(R Z2191 u59 59),Z2843⟩⟩,⟨⟨⟨(R u7 Z295 7),Z3319,(R u7 Z295 7),(R u7 Z295 7)⟩,⟨(R u6 Z1060 6),Z3990,(R u6 Z1060 6),(R u6 Z1060 6)⟩,Z1615,(R u112 Z2413 112)⟩,⟨⟨Z513,Z3547,Z513,Z513⟩,⟨(R u121 Z1249 121),Z4071,(R u121 Z1249 121),(R u121 Z1249 121)⟩,(R Z1796 u100 100),Z2586⟩,⟨⟨(R u71 Z721 71),Z3778,(R u71 Z721 71),(R u71 Z721 71)⟩,Z1381,(R u71 Z2004 71),(R Z2750 u125 125)⟩,⟨⟨Z916,Z3913,Z916,Z916⟩,Z1505,(R Z2222 u123 123),(R u120 Z2901 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R u64 Z3070 64),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z951,Z3940,Z951,Z951⟩,Z1533,Z2307⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3378,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨(R u7 Z1113 7),(R Z4016 u76 76),(R u7 Z1113 7),(R u7 Z1113 7)⟩,Z1661,(R u112 Z2474 112)⟩,⟨⟨Z607,Z3599,Z607,Z607⟩,⟨Z1296,Z4097,Z1296,Z1296⟩,Z1892,Z2633⟩,⟨⟨(R u1 Z809 1),Z3830,(R u1 Z809 1),(R u1 Z809 1)⟩,Z1410,(R u121 Z2107 121),Z2787⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R u64 Z3173 64),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z992,Z3958,Z992,Z992⟩,Z1565,(R (R Z2351 u45 45) u48 48)⟩,⟨⟨Z421,Z3437,Z421,Z421⟩,⟨(R u71 Z1153 71),Z4035,(R u71 Z1153 71),(R u71 Z1153 71)⟩,(R u36 Z1705 36),(R u57 Z2505 57)⟩,⟨⟨(R u6 Z648 6),Z3661,(R u6 Z648 6),(R u6 Z648 6)⟩,⟨Z1330,Z4129,Z1330,Z1330⟩,(R u70 Z1940 70),(R u36 Z2663 36)⟩,⟨⟨Z856,Z3868,Z856,Z856⟩,Z1453,Z2158,Z2823⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3257,(R u70 Z272 70),(R u70 Z272 70)⟩,⟨Z1035,Z3978,Z1035,Z1035⟩,Z1585,Z2372⟩,⟨⟨(R Z471 u76 76),Z3505,(R Z471 u76 76),(R Z471 u76 76)⟩,⟨Z1210,Z4056,Z1210,Z1210⟩,(R u36 Z1751 36),(R Z2563 u58 58)⟩,⟨⟨(R u7 Z688 7),Z3719,(R u7 Z688 7),(R u7 Z688 7)⟩,⟨Z1365,Z4156,Z1365,Z1365⟩,(R u7 Z1976 7),Z2721⟩,⟨⟨Z892,Z3900,Z892,Z892⟩,(R Z1480 u125 125),Z2197,Z2847⟩⟩,⟨⟨⟨(R u71 Z302 71),Z3324,(R u71 Z302 71),(R u71 Z302 71)⟩,⟨(R u6 Z1071 6),Z3996,(R u6 Z1071 6),(R u6 Z1071 6)⟩,Z1621,(R u112 Z2418 112)⟩,⟨⟨(R Z522 u76 76),Z3564,(R Z522 u76 76),(R Z522 u76 76)⟩,⟨(R u121 Z1257 121),Z4076,(R u121 Z1257 121),(R u121 Z1257 121)⟩,(R u36 Z1804 36),(R Z2592 u122 122)⟩,⟨⟨(R u71 Z729 71),Z3784,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1385,(R u120 Z2040 120),Z2758⟩,⟨⟨Z924,Z3919,Z924,Z924⟩,Z1511,Z2227,(R u120 Z2908 120)⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),(R (R (R Z3100 u122 122) u123 123) u128 128),(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z973,(R Z3944 u76 76),Z973,Z973⟩,Z1541,Z2315⟩,⟨⟨(R u1 Z377 1),Z3385,(R u1 Z377 1),(R u1 Z377 1)⟩,⟨(R u7 Z1124 7),(R Z4021 u76 76),(R u7 Z1124 7),(R u7 Z1124 7)⟩,(R u65 Z1676 65),(R (R u112 Z2484 112) u128 128)⟩,⟨⟨Z616,Z3617,Z616,Z616⟩,⟨Z1303,Z4113,Z1303,Z1303⟩,Z1905,(R Z2644 u123 123)⟩,⟨⟨(R u65 Z826 65),Z3839,(R u65 Z826 65),(R u65 Z826 65)⟩,Z1419,Z2118,(R u120 Z2792 120)⟩⟩,⟨⟨⟨(R u36 Z161 36),(R (R (R Z3205 u122 122) u125 125) u128 128),(R u36 Z161 36),(R u36 Z161 36)⟩,⟨Z1001,(R Z3962 u45 45),Z1001,Z1001⟩,Z1570,(R u112 Z2358 112)⟩,⟨⟨Z433,Z3445,Z433,Z433⟩,⟨Z1163,Z4041,Z1163,Z1163⟩,Z1724,(R u121 Z2522 121)⟩,⟨⟨(R u70 Z661 70),Z3670,(R u70 Z661 70),(R u70 Z661 70)⟩,⟨(R Z1344 u59 59),(R Z4134 u45 45),(R Z1344 u59 59),(R Z1344 u59 59)⟩,(R u70 Z1947 70),Z2677⟩,⟨⟨Z866,Z3876,Z866,Z866⟩,Z1457,(R Z2166 u122 122),(R u120 Z2834 120)⟩⟩,⟨⟨⟨(R u70 Z276 70),(R (R Z3262 u123 123) u128 128),(R u70 Z276 70),(R u70 Z276 70)⟩,⟨Z1043,Z3982,Z1043,Z1043⟩,Z1595,Z2399⟩,⟨⟨Z478,Z3514,Z478,Z478⟩,⟨(R u57 Z1225 57),Z4061,(R u57 Z1225 57),(R u57 Z1225 57)⟩,Z1763,Z2568⟩,⟨⟨(R u7 Z697 7),Z3743,(R u7 Z697 7),(R u7 Z697 7)⟩,⟨(R Z1373 u123 123),Z4161,(R Z1373 u123 123),(R Z1373 u123 123)⟩,(R u71 Z1991 71),Z2729⟩,⟨⟨Z897,Z3905,Z897,Z897⟩,Z1486,Z2203,(R u120 Z2886 120)⟩⟩,⟨⟨⟨(R u71 Z310 71),Z3331,(R u71 Z310 71),(R u71 Z310 71)⟩,⟨(R u70 Z1086 70),Z4002,(R u70 Z1086 70),(R u70 Z1086 70)⟩,Z1630,Z2422⟩,⟨⟨Z530,Z3570,Z530,Z530⟩,⟨Z1263,(R Z4081 u45 45),Z1263,Z1263⟩,(R u36 Z1820 36),Z2601⟩,⟨⟨Z739,Z3791,Z739,Z739⟩,Z1389,(R u57 Z2067 57),Z2762⟩,⟨⟨Z929,Z3925,Z929,Z929⟩,Z1516,(R u36 Z2237 36),(R u57 Z2923 57)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2458773 ok2458773)
