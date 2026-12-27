import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1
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
private def s2441063 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 3244301) (lf 286739) (lf 286739)) (node (lf 828759099802173604) (lf 138555109113976) (lf 828759099802173604) (lf 828759099802173604)) (lf 140200551833775) (lf 68725718605853)) (node (node (lf 810733705035423890) (lf 3178833) (lf 810733705035423890) (lf 810733705035423890)) (lf 16040452267) (lf 127008023109831) (lf 61029808365607)) (node (node (lf 981886983818403986) (lf 98966247473176) (lf 981886983818403986) (lf 981886983818403986)) (lf 11437260579666835849238) (lf 6375989319) (lf 132507057873125)) (node (node (lf 11476983971) (lf 131953878499386) (lf 11476983971) (lf 11476983971)) (lf 105016045559963) (lf 1761367) (lf 16175194289))) (node (node (node (lf 1417373) (lf 3490073) (lf 1417373) (lf 1417373)) (lf 129204227498147) (lf 6644392003) (lf 1135028616360984732)) (node (node (lf 118208171548823) (lf 3277149) (lf 118208171548823) (lf 118208171548823)) (lf 131953275027628) (lf 119311039013001) (lf 8121016361)) (node (node (lf 14832345243) (lf 100066832859176) (lf 14832345243) (lf 14832345243)) (lf 3825655861) (lf 1513254010252525640) (lf 9298240007368016167116)) (node (node (lf 125905692565667) (lf 125358553464916) (lf 125905692565667) (lf 125905692565667)) (lf 4094124061) (lf 999917878962176150) (lf 208915598770268))) (node (node (node (lf 1812127763) (lf 3244331) (lf 1812127763) (lf 1812127763)) (lf 4094042157) (lf 11953940561512800755778) (lf 140202699612319)) (node (node (lf 119307280507029) (lf 3309935) (lf 119307280507029) (lf 119307280507029)) (lf 12550856883) (lf 120410416439491) (lf 59930565173291)) (node (node (lf 4228112407) (lf 109963242962996) (lf 4228112407) (lf 4228112407)) (lf 3825541145) (lf 6107586579) (lf 69826438324303)) (node (node (lf 56628540203047) (lf 1785946) (lf 56628540203047) (lf 56628540203047)) (lf 139100906021045) (lf 1117012018962530456) (lf 1720444884026638398))) (node (node (node (lf 29139004497941) (lf 3391803) (lf 29139004497941) (lf 29139004497941)) (lf 1433647) (lf 47833655337027) (lf 7181459491)) (node (node (lf 50031738740763) (lf 3187075) (lf 50031738740763) (lf 50031738740763)) (lf 103915996995733) (lf 7315628109) (lf 129758144315562)) (node (node (lf 1297054836638056472) (lf 119858981978166) (lf 1297054836638056472) (lf 1297054836638056472)) (lf 1116994424628740248) (lf 12544200348022960848916) (lf 131407411994799)) (node (node (lf 1035927981531652258) (lf 131956697071716) (lf 1035927981531652258) (lf 1035927981531652258)) (lf 4228309023) (lf 121510733439179) (lf 3162371)))) (node (node (node (node (lf 1597587) (lf 3162383) (lf 1597587) (lf 1597587)) (lf 828759099802157192) (lf 1144019321196298398) (lf 12839492372788972978204)) (node (node (lf 1237015) (lf 3391829) (lf 1237015) (lf 1237015)) (lf 8781505959783715651750) (lf 1035945575865450695) (lf 15973802150)) (node (node (lf 1946378261) (lf 116558433779736) (lf 1946378261) (lf 1946378261)) (lf 105015777091751) (lf 14027448523) (lf 139104127639781)) (node (node (lf 1351717) (lf 116561655005256) (lf 1351717) (lf 1351717)) (lf 105015911276715) (lf 1540282755446358038) (lf 811091))) (node (node (node (lf 385055) (lf 3244315) (lf 385055) (lf 385055)) (lf 129205167055019) (lf 14161584323) (lf 52232909938719)) (node (node (lf 118209782145171) (lf 3514795) (lf 118209782145171) (lf 118209782145171)) (lf 3959857203) (lf 972891882211819656) (lf 7584129065)) (node (node (lf 12684861589) (lf 117659019165736) (lf 12684861589) (lf 12684861589)) (lf 3825655849) (lf 114912791199944) (lf 9298226494919463764140)) (node (node (lf 125906229469349) (lf 136353669906516) (lf 125906229469349) (lf 125906229469349)) (lf 68723570860085) (lf 119311441764553) (lf 1711436585126035516))) (node (node (node (lf 10403094675) (lf 3178801) (lf 10403094675) (lf 10403094675)) (lf 90673421238059478307651620) (lf 125907840311491) (lf 1004422578034032798)) (node (node (lf 101715094446217) (lf 3391859) (lf 101715094446217) (lf 101715094446217)) (lf 12550824083) (lf 981897982156300482) (lf 13355938164705535475786)) (node (node (lf 10805829783) (lf 1474612) (lf 10805829783) (lf 10805829783)) (lf 101717107974313) (lf 14295916691) (lf 110620845065368920025317422)) (node (node (lf 127004935774371) (lf 136354072559706) (lf 127004935774371) (lf 127004935774371)) (lf 139100905971869) (lf 52233044189259) (lf 17114587327))) (node (node (node (lf 10182981046451145187346) (lf 3375425) (lf 10182981046451145187346) (lf 10182981046451145187346)) (lf 3154468903) (lf 56630687948871) (lf 59930162520101)) (node (node (lf 87421711769747) (lf 3416479) (lf 87421711769747) (lf 87421711769747)) (lf 101716973625493) (lf 14832738507) (lf 68727060930667)) (node (node (lf 10805805208) (lf 128655075131446) (lf 10805805208) (lf 10805805208)) (lf 34638710399003) (lf 121510330785941) (lf 140203773452463)) (node (node (lf 3288670245) (lf 128658296356966) (lf 3288670245) (lf 3288670245)) (lf 34638576148527) (lf 122610245001371) (lf 3227907)))) (node (node (node (node (lf 40134926082057) (lf 3293455) (lf 40134926082057) (lf 40134926082057)) (lf 58827831894059) (lf 1441185969646010400) (lf 139103053766861)) (node (node (lf 47832447000599) (lf 3408215) (lf 47832447000599) (lf 47832447000599)) (lf 3288703017) (lf 119310502125765) (lf 7584145509)) (node (node (lf 4093911069) (lf 125354526933016) (lf 4093911069) (lf 4093911069)) (lf 105015642841239) (lf 13893198023) (lf 139104127639725)) (node (node (lf 55528894308389) (lf 126457259802696) (lf 55528894308389) (lf 55528894308389)) (lf 855787295844221098) (lf 119311441748167) (lf 1728691))) (node (node (node (lf 1695903) (lf 3178789) (lf 1695903) (lf 1695903)) (lf 1053944579064430763) (lf 945866985711370435) (lf 69825364418591)) (node (node (lf 963870386017198226) (lf 3424615) (lf 963870386017198226) (lf 963870386017198226)) (lf 3691405347) (lf 58829979639883) (lf 8121098313)) (node (node (lf 1302559) (lf 126455112319016) (lf 1302559) (lf 1302559)) (lf 66524279136297) (lf 5839167571) (lf 69826572574827)) (node (node (lf 1026919682362613922) (lf 1753174) (lf 1026919682362613922) (lf 1026919682362613922)) (lf 4094074909) (lf 119311441666201) (lf 16980353213))) (node (node (node (lf 12013723795) (lf 3506485) (lf 12013723795) (lf 12013723795)) (lf 15906218155) (lf 125908377215173) (lf 6913040483)) (node (node (lf 6789122479188201341064) (lf 3252619) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 11363464596172608782372) (lf 1679437) (lf 13355938164155175485482)) (node (node (lf 12819095707) (lf 131953475846196) (lf 12819095707) (lf 12819095707)) (lf 136901614297257) (lf 14698569923) (lf 132507192090799)) (node (node (lf 100617059360931) (lf 1884262) (lf 100617059360931) (lf 100617059360931)) (lf 1135011022429847708) (lf 52232909840411) (lf 17114800369))) (node (node (node (lf 117108257235091) (lf 3547567) (lf 117108257235091) (lf 117108257235091)) (lf 7449468967) (lf 118210990497987) (lf 15839568036)) (node (node (lf 120407060603027) (lf 3359103) (lf 120407060603027) (lf 120407060603027)) (lf 828761849185206420) (lf 15906513101) (lf 68726792478797)) (node (node (lf 6644080675) (lf 139650191573046) (lf 6644080675) (lf 6644080675)) (lf 94902964506261946789871642) (lf 119311307415701) (lf 9372026984762365821102)) (node (node (lf 101716705222823) (lf 139653412798566) (lf 101716705222823) (lf 101716705222823)) (lf 69823216705567) (lf 999920078253801626) (lf 3350935)))) (node (node (node (node (lf 13423149193) (lf 3277077) (lf 13423149193) (lf 13423149193)) (lf 96218878664867) (lf 4765294659) (lf 1135028616763703500)) (node (node (lf 10256632915856673923090) (lf 3359067) (lf 10256632915856673923090) (lf 10256632915856673923090)) (lf 132503030849709) (lf 119310502125705) (lf 8121098343)) (node (node (lf 6241624093) (lf 136349643374616) (lf 6241624093) (lf 6241624093)) (lf 828762948696850582) (lf 16040714439) (lf 139104396091597)) (node (node (lf 95119098552483) (lf 139651399532616) (lf 95119098552483) (lf 95119098552483)) (lf 855786745484361882) (lf 122609976631447) (lf 16711884985))) (node (node (node (lf 1543675923) (lf 3211559) (lf 1543675923) (lf 1543675923)) (lf 3288703019) (lf 55531042021443) (lf 122610245099727)) (node (node (lf 18143619768341) (lf 3457387) (lf 18143619768341) (lf 18143619768341)) (lf 12282405043) (lf 129206509478091) (lf 1925227)) (node (node (lf 6375612447) (lf 138549740404776) (lf 6375612447) (lf 6375612447)) (lf 8120639541) (lf 6107619411) (lf 62129856897103)) (node (node (lf 30239321546787) (lf 131955757547606) (lf 30239321546787) (lf 30239321546787)) (lf 68723570810925) (lf 136903762026649) (lf 210015244632158))) (node (node (node (lf 7748434236364146507923) (lf 3424567) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 12684992677) (lf 1026937276696404162) (lf 7181492323)) (node (node (lf 7969822190145161576584) (lf 3449251) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 11363464596172608667668) (lf 5436448837) (lf 131407411765419)) (node (node (lf 14966841503) (lf 102266795671606) (lf 14966841503) (lf 14966841503)) (lf 136901614280857) (lf 51132995624981) (lf 140203907735759)) (node (node (lf 819750800968704162) (lf 2064508) (lf 819750800968704162) (lf 819750800968704162)) (lf 4228341807) (lf 12765561280206010400794) (lf 17047716088))) (node (node (node (lf 99516339658901) (lf 3227975) (lf 99516339658901) (lf 99516339658901)) (lf 12819243183) (lf 127008023060679) (lf 1892455)) (node (node (lf 120409073901723) (lf 3473791) (lf 120409073901723) (lf 120409073901723)) (lf 93694038668630720082395158) (lf 8707854109071898132676) (lf 68727060930605)) (node (node (lf 6644129827) (lf 1523770) (lf 6644129827) (lf 6644129827)) (lf 11584825526706189451290) (lf 990910679573217428) (lf 16175194349)) (node (node (lf 97318121808009) (lf 139653681234026) (lf 97318121808009) (lf 97318121808009)) (lf 105015911309471) (lf 51133398294605) (lf 3547567))))) (node (node (node (node (node (lf 548883) (lf 3260685) (lf 548883) (lf 548883)) (node (lf 792726454291169416) (lf 139654620758136) (lf 792726454291169416) (lf 792726454291169416)) (lf 140200551833759) (lf 68725718556749)) (node (node (lf 954848893111279762) (lf 3211601) (lf 954848893111279762) (lf 954848893111279762)) (lf 12819226791) (lf 963883583378350274) (lf 13208364209366475784230)) (node (node (lf 981886983952621714) (lf 100065759117336) (lf 981886983952621714) (lf 981886983952621714)) (lf 11437260579116744491030) (lf 7449731143) (lf 139104396091627)) (node (node (lf 12013854883) (lf 136351925076026) (lf 12013854883) (lf 12013854883)) (lf 103916399648939) (lf 52232641470487) (lf 16175177937))) (node (node (node (lf 1679517) (lf 3522841) (lf 1679517) (lf 1679517)) (lf 129205167038635) (lf 97322144410151951708749891) (lf 1826911)) (node (node (lf 118209782161559) (lf 3211615) (lf 118209782161559) (lf 118209782161559)) (lf 131953275027624) (lf 972891882211819716) (lf 6912811049)) (node (node (lf 10805813397) (lf 102265856147496) (lf 10805813397) (lf 10805813397)) (lf 31339772813353) (lf 114912858317001) (lf 9298240007368016167084)) (node (node (lf 125906229436579) (lf 126458065109076) (lf 125906229436579) (lf 125906229436579)) (lf 8389107771) (lf 972895731106496662) (lf 208915598770236))) (node (node (node (lf 3422740499) (lf 3260715) (lf 3422740499) (lf 3422740499)) (lf 7315267629) (lf 117111478853827) (lf 140202699579599)) (node (node (lf 101715094462601) (lf 3457393) (lf 101715094462601) (lf 101715094462601)) (lf 12282388643) (lf 129206509461699) (lf 61030076801099)) (node (node (lf 6375596055) (lf 116560312827956) (lf 6375596055) (lf 6375596055)) (lf 8120639529) (lf 14430150867) (lf 69826438324271)) (node (node (lf 10847144907794660253730) (lf 125358956118106) (lf 10847144907794660253730) (lf 10847144907794660253730)) (lf 139100906021037) (lf 1117012018962432152) (lf 1720444884026638398))) (node (node (node (lf 46732801155093) (lf 3440955) (lf 46732801155093) (lf 46732801155093)) (lf 3288719403) (lf 47834058006599) (lf 106993846205060452603936802)) (node (node (lf 50031738707987) (lf 3219847) (lf 50031738707987) (lf 50031738707987)) (lf 99517816152213) (lf 100344827939109294114947140) (lf 130857655943338)) (node (node (lf 88521357631641) (lf 1490998) (lf 88521357631641) (lf 88521357631641)) (lf 1116994424628641944) (lf 119311307530437) (lf 140203773485263)) (node (node (lf 1384489) (lf 136354743648356) (lf 1384489) (lf 1384489)) (lf 8523341879) (lf 121510733439131) (lf 3187075)))) (node (node (node (node (lf 1597603) (lf 3211535) (lf 1597603) (lf 1597603)) (lf 1400875) (lf 1144019321196232862) (lf 121510733455565)) (node (node (lf 47830433718291) (lf 3424597) (lf 47830433718291) (lf 47830433718291)) (lf 1450033) (lf 1035945575865442498) (lf 15503769766)) (node (node (lf 4093878299) (lf 117657945423896) (lf 4093878299) (lf 4093878299)) (lf 105015777091735) (lf 14027448519) (lf 130307900350669)) (node (node (lf 29139809902627) (lf 117661166649416) (lf 29139809902627) (lf 29139809902627)) (lf 105015911276699) (lf 1540278906820018198) (lf 811059))) (node (node (node (lf 647199) (lf 3277083) (lf 647199) (lf 647199)) (lf 129205167022243) (lf 13624729795) (lf 69825364451407)) (node (node (lf 118209782210711) (lf 3342691) (lf 118209782210711) (lf 118209782210711)) (lf 3557187619) (lf 972891882211803272) (lf 8121000009)) (node (node (lf 14832345237) (lf 119858042454056) (lf 14832345237) (lf 14832345237)) (lf 3825655833) (lf 131955422773452) (lf 9298240007367613317292)) (node (node (lf 125906229502117) (lf 138552693194836) (lf 125906229502117) (lf 125906229502117)) (lf 68723570860077) (lf 136903762043093) (lf 1711436585126035516))) (node (node (node (lf 12013707411) (lf 3375413) (lf 12013707411) (lf 12013707411)) (lf 11879686315) (lf 125908377182403) (lf 1144036915530088606)) (node (node (lf 119307280490633) (lf 3424627) (lf 119307280490633) (lf 119307280490633)) (lf 6863008549520194945170) (lf 1053955576194228418) (lf 13355938164705535475754)) (node (node (lf 12819112095) (lf 125356405981236) (lf 12819112095) (lf 12819112095)) (lf 101717107974297) (lf 14698602707) (lf 132507192090855)) (node (node (lf 100617059377319) (lf 138553095848026) (lf 100617059377319) (lf 100617059377319)) (lf 851282596235411612) (lf 52233044189211) (lf 140203706269886))) (node (node (node (lf 10182981059645553156114) (lf 3408193) (lf 10182981059645553156114) (lf 10182981059645553156114)) (lf 4228243499) (lf 12027736546106405347394) (lf 13134568224772871192612)) (node (node (lf 102815008792731) (lf 3441021) (lf 102815008792731) (lf 102815008792731)) (lf 103915996881045) (lf 15906480331) (lf 62129722712141)) (node (node (lf 1335331) (lf 131953610063926) (lf 1335331) (lf 1335331)) (lf 33539064422427) (lf 117112149942421) (lf 9372026984762366017742)) (node (node (lf 97318121824421) (lf 131956831289446) (lf 97318121824421) (lf 97318121824421)) (lf 34638576148511) (lf 120410684874907) (lf 3260675)))) (node (node (node (node (lf 110512261243017) (lf 3326223) (lf 110512261243017) (lf 110512261243017)) (lf 58827831861283) (lf 1441185969377509408) (lf 139103053766813)) (node (node (lf 30238650327059) (lf 3424599) (lf 30238650327059) (lf 30238650327059)) (lf 7583703085) (lf 110514274869385) (lf 8121016421)) (node (node (lf 6241394717) (lf 126454038577176) (lf 6241394717) (lf 6241394717)) (lf 105015642742935) (lf 14966972619) (lf 139104396091621)) (node (node (lf 55528894341157) (lf 131954818023496) (lf 55528894341157) (lf 55528894341157)) (lf 855787295844221082) (lf 119311441748119) (lf 1720498))) (node (node (node (lf 1695919) (lf 3227941) (lf 1695919) (lf 1695919)) (lf 1053944578930204834) (lf 1613893) (lf 12913148743045081579550)) (node (node (lf 963870386419859607) (lf 3359083) (lf 963870386419859607) (lf 963870386419859607)) (lf 3691405331) (lf 58829979607107) (lf 8121098281)) (node (node (lf 2214846491) (lf 128654135607336) (lf 2214846491) (lf 2214846491)) (lf 66524279136281) (lf 6107603027) (lf 62129856929871)) (node (node (lf 1026919682631049378) (lf 125358687682646) (lf 1026919682631049378) (lf 1026919682631049378)) (lf 8389107765) (lf 136903762043033) (lf 139104060407996))) (node (node (node (lf 14161207443) (lf 3522869) (lf 14161207443) (lf 14161207443)) (lf 11879686309) (lf 125908377247941) (lf 7181475939)) (node (node (lf 7969714099905612644488) (lf 3375481) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 11363464596172608782356) (lf 5167996997) (lf 131407546245323)) (node (node (lf 14966579355) (lf 136351522422836) (lf 14966579355) (lf 14966579355)) (lf 136901614297241) (lf 14698569875) (lf 140203907735783)) (node (node (lf 127005338427555) (lf 1917034) (lf 127005338427555) (lf 127005338427555)) (lf 1135011022027194524) (lf 12765570287955625001034) (lf 16980582641))) (node (node (node (lf 99516339626131) (lf 3490115) (lf 99516339626131) (lf 99516339626131)) (lf 7449600047) (lf 127007083520195) (lf 15369535652)) (node (node (lf 120409073885339) (lf 3383707) (lf 120409073885339) (lf 120409073885339)) (lf 846776247694688404) (lf 14832738501) (lf 68726792478765)) (node (node (lf 2886000675) (lf 109963645616186) (lf 2886000675) (lf 2886000675)) (lf 11584834534455804051498) (lf 121510330671253) (lf 9372026984762097385646)) (node (node (lf 97318121824393) (lf 131957099724906) (lf 97318121824393) (lf 97318121824393)) (lf 69823216672815) (lf 990912328639266970) (lf 3416479)))) (node (node (node (node (lf 368669) (lf 3211543) (lf 368669) (lf 368669)) (lf 102816082665643) (lf 5033730115) (lf 995415378645057692)) (node (node (lf 100615582834835) (lf 3391835) (lf 100615582834835) (lf 100615582834835)) (lf 132503030849705) (lf 119311039013061) (lf 7584145481)) (node (node (lf 10805813403) (lf 138548666662936) (lf 10805813403) (lf 10805813403)) (lf 855785096552431766) (lf 16040845519) (lf 139104396091565)) (node (node (lf 99517145063587) (lf 117661971955796) (lf 99517145063587) (lf 99517145063587)) (lf 1548349) (lf 118211661586583) (lf 16711876792))) (node (node (node (lf 1812111379) (lf 3309863) (lf 1812111379) (lf 1812111379)) (lf 3020251173) (lf 46734412161093) (lf 140202699612375)) (node (node (lf 10330428900450345598996) (lf 3309933) (lf 10330428900450345598996) (lf 10330428900450345598996)) (lf 12550840499) (lf 120410282221763) (lf 61030211084363)) (node (node (lf 2080595991) (lf 139649252048936) (lf 2080595991) (lf 2080595991)) (lf 31339638497305) (lf 5839151171) (lf 62129856897071)) (node (node (lf 30239724216359) (lf 136353804124246) (lf 30239724216359) (lf 30239724216359)) (lf 68723570810909) (lf 136903761928345) (lf 210015244632126))) (node (node (node (lf 1220629) (lf 3506487) (lf 1220629) (lf 1220629)) (lf 15906218149) (lf 1026937276964839618) (lf 6913024067)) (node (node (lf 7969822190145161560200) (lf 3473785) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 103916265447603) (lf 6241787981) (lf 130857723322570)) (node (node (lf 8191210140627843104918) (lf 109963377180726) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 136901614182553) (lf 1531274456545771588) (lf 140203907735727)) (node (node (lf 1035923583082487970) (lf 2080894) (lf 1035923583082487970) (lf 1035923583082487970)) (lf 4228341791) (lf 12765570287405265141786) (lf 17047716080))) (node (node (node (lf 117108525703317) (lf 3342663) (lf 117108525703317) (lf 117108525703317)) (lf 16040468655) (lf 118211393151171) (lf 6913024071)) (node (node (lf 120409073868947) (lf 3506559) (lf 120409073868947) (lf 120409073868947)) (lf 11437260579666835947558) (lf 5436465223) (lf 68726792429645)) (node (node (lf 11208532131) (lf 125356808634426) (lf 11208532131) (lf 11208532131)) (lf 11584834533905444192282) (lf 972894631594852500) (lf 132507192107217)) (node (node (lf 101716168319113) (lf 136355548954736) (lf 101716168319113) (lf 101716168319113)) (lf 140200551866551) (lf 68725718605909) (lf 3383707))))) (node (node (node (node (node (lf 141841429446674) (lf 3293453) (lf 141841429446674) (lf 141841429446674)) (node (lf 828755251310133384) (lf 139654889193596) (lf 828755251310133384) (lf 828755251310133384)) (lf 860289795624386718) (lf 68725718556701)) (node (node (lf 954862087250813074) (lf 3244369) (lf 954862087250813074) (lf 954862087250813074)) (lf 16040452263) (lf 1035941177416278210) (lf 131407143297191)) (node (node (lf 1286173) (lf 102264782405656) (lf 1286173) (lf 1286173)) (lf 101717107957927) (lf 7449862223) (lf 132507057873101)) (node (node (lf 12013887651) (lf 138550948364346) (lf 12013887651) (lf 12013887651)) (lf 103916399648923) (lf 47834326425623) (lf 16175177905))) (node (node (node (lf 1679533) (lf 3162395) (lf 1679533) (lf 1679533)) (lf 102816082649251) (lf 13356277955) (lf 52232909938767)) (node (node (lf 100615985488019) (lf 3318163) (lf 100615985488019) (lf 100615985488019)) (lf 1466419) (lf 936859236700815496) (lf 8121098341)) (node (node (lf 12684894365) (lf 109962437656616) (lf 12684894365) (lf 12684894365)) (lf 31339772813337) (lf 132505178595529) (lf 8855504637150434525356)) (node (node (lf 99517413531813) (lf 128657088397396) (lf 99517413531813) (lf 99517413531813)) (lf 33539064504365) (lf 999917878962077846) (lf 208915598639164))) (node (node (node (lf 5570256915) (lf 3309867) (lf 5570256915) (lf 5570256915)) (lf 7315234853) (lf 125907571876035) (lf 140202699579551)) (node (node (lf 119307280507017) (lf 3482023) (lf 119307280507017) (lf 119307280507017)) (lf 12282388627) (lf 129207314800843) (lf 61030076801067)) (node (node (lf 6375858207) (lf 117659824472116) (lf 6375858207) (lf 6375858207)) (lf 8120639513) (lf 14698586323) (lf 69826438291535)) (node (node (lf 96218610196643) (lf 126458467762266) (lf 96218610196643) (lf 96218610196643)) (lf 139100906021021) (lf 1117012018828214424) (lf 17114718431))) (node (node (node (lf 46732801187861) (lf 3522875) (lf 46732801187861) (lf 46732801187861)) (lf 3288719399) (lf 56630687899719) (lf 1876069)) (node (node (lf 10404224882845128286226) (lf 3375485) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 103916265447589) (lf 14027432139) (lf 1941613)) (node (node (lf 10805821596) (lf 125356540198966) (lf 10805821596) (lf 10805821596)) (lf 1116994424494424216) (lf 119311307530389) (lf 140203773485231)) (node (node (lf 26940786663461) (lf 138553766936676) (lf 26940786663461) (lf 26940786663461)) (lf 8523341871) (lf 121510733373595) (lf 3195139)))) (node (node (node (node (lf 13020446866) (lf 3244303) (lf 13020446866) (lf 13020446866)) (lf 58827026571307) (lf 1144019320927797406) (lf 139103053766869)) (node (node (lf 30238650343447) (lf 3490133) (lf 30238650343447) (lf 30238650343447)) (lf 3288719401) (lf 1646665) (lf 130857387475110)) (node (node (lf 6241361947) (lf 119856968712216) (lf 6241361947) (lf 6241361947)) (lf 101717107859607) (lf 14966989007) (lf 130307900350637)) (node (node (lf 55528894275619) (lf 1638472) (lf 55528894275619) (lf 55528894275619)) (lf 105015911211163) (lf 1540282755446259734) (lf 679987))) (node (node (node (lf 148439304618014) (lf 3178785) (lf 148439304618014) (lf 148439304618014)) (lf 837765199746654370) (lf 14161600707) (lf 69825364451359)) (node (node (lf 819742003801809042) (lf 3391845) (lf 819742003801809042) (lf 819742003801809042)) (lf 3557187603) (lf 1663051) (lf 8120999977)) (node (node (lf 14832607389) (lf 1376296) (lf 14832607389) (lf 14832607389)) (lf 8120639543) (lf 131955422757064) (lf 1957999)) (node (node (lf 810742502202319010) (lf 139652204838996) (lf 810742502202319010) (lf 810742502202319010)) (lf 68723570860061) (lf 119311441764505) (lf 16980484317))) (node (node (node (lf 14161191059) (lf 3391797) (lf 14161191059) (lf 14161191059)) (lf 11611234469) (lf 117111747322053) (lf 1144036915530023070)) (node (node (lf 119309428007061) (lf 3506547) (lf 119309428007061) (lf 119309428007061)) (lf 1482805) (lf 1053962173398221003) (lf 13355938164705535279146)) (node (node (lf 14966595743) (lf 126455917625396) (lf 14966595743) (lf 14966595743)) (lf 136901614297269) (lf 14430134467) (lf 140203907735787)) (node (node (lf 127005338443943) (lf 139652607492186) (lf 127005338443943) (lf 127005338443943)) (lf 1135011022429913260) (lf 51133398278171) (lf 17114833145))) (node (node (node (lf 86321931657363) (lf 3440961) (lf 86321931657363) (lf 86321931657363)) (lf 7449468971) (lf 12027736550504854519879) (lf 130307497435301)) (node (node (lf 120407194837147) (lf 3473789) (lf 120407194837147) (lf 120407194837147)) (lf 846777897163571364) (lf 14027432133) (lf 62129722712109)) (node (node (lf 2617548835) (lf 136351656640566) (lf 2617548835) (lf 2617548835)) (lf 34638576115739) (lf 121510599237829) (lf 9372026984762366017710)) (node (node (lf 101716168335525) (lf 136354877866086) (lf 101716168335525) (lf 101716168335525)) (lf 69823216705591) (lf 999920078253867210) (lf 3293443)))) (node (node (node (node (lf 11275534473) (lf 3178773) (lf 11275534473) (lf 11275534473)) (lf 10994520702001000833058) (lf 1441184869865881632) (lf 139103053717709)) (node (node (lf 47832446984211) (lf 3490135) (lf 47832446984211) (lf 47832446984211)) (lf 7583703081) (lf 119311039013063) (lf 6913040457)) (node (node (lf 4093878293) (lf 128653061865496) (lf 4093878293) (lf 4093878293)) (lf 855785096552530086) (lf 16040714443) (lf 132507057823949)) (node (node (lf 10773132750418941878306) (lf 136352864600136) (lf 10773132750418941878306) (lf 10773132750418941878306)) (lf 855787295844155546) (lf 122610110881991) (lf 2039929))) (node (node (node (lf 13825851550) (lf 3309861) (lf 13825851550) (lf 13825851550)) (lf 1053944579064422562) (lf 46734143692867) (lf 12913288357382577569822)) (node (node (lf 963870386419851410) (lf 3391851) (lf 963870386419851410) (lf 963870386419851410)) (lf 3959840803) (lf 113813212455107) (lf 7583899689)) (node (node (lf 2214846487) (lf 131952670539816) (lf 2214846487) (lf 2214846487)) (lf 3825639465) (lf 5704933443) (lf 62129856929839)) (node (node (lf 1026919682631073957) (lf 126458199326806) (lf 1026919682631073957) (lf 1026919682631073957)) (lf 8389107757) (lf 136903762026697) (lf 2089087))) (node (node (node (lf 12013756563) (lf 3359031) (lf 12013756563) (lf 12013756563)) (lf 12685025453) (lf 954875284611965122) (lf 6778806339)) (node (node (lf 7969822190145161576596) (lf 3408249) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 11363446580124630417428) (lf 6241755211) (lf 131407546245291)) (node (node (lf 12819095703) (lf 138550545711156) (lf 12819095703) (lf 12819095703)) (lf 101716973658265) (lf 8043744303020015894674) (lf 132507192058063)) (node (node (lf 127005875298467) (lf 1966192) (lf 127005875298467) (lf 127005875298467)) (lf 1564735) (lf 12765570287955625000986) (lf 139654890193136))) (node (node (node (lf 117108525670547) (lf 3178821) (lf 117108525670547) (lf 117108525670547)) (lf 11879702699) (lf 118211393167559) (lf 129757741613220)) (node (node (lf 102815008776339) (lf 3408255) (lf 102815008776339) (lf 102815008776339)) (lf 846777897163456660) (lf 15906480325) (lf 68727060930661)) (node (node (lf 3422871587) (lf 116560715481146) (lf 3422871587) (lf 3422871587)) (lf 11584834534455804051482) (lf 990910679573217476) (lf 1974385)) (node (node (lf 101716168335497) (lf 136355146301546) (lf 101716168335497) (lf 101716168335497)) (lf 69823216672799) (lf 999919527894007962) (lf 3449251)))) (node (node (node (node (lf 630829) (lf 3277079) (lf 630829) (lf 630829)) (lf 129204361732267) (lf 5033746499) (lf 1135028616763703452)) (node (node (lf 118207768879251) (lf 3440987) (lf 118207768879251) (lf 118207768879251)) (lf 132503030833321) (lf 114912455598217) (lf 7584145449)) (node (node (lf 10537361557) (lf 139648178307096) (lf 10537361557) (lf 10537361557)) (lf 855784546461073558) (lf 8781650092566125297862) (lf 139104127590605)) (node (node (lf 125905424130211) (lf 119860995244116) (lf 125905424130211) (lf 125905424130211)) (lf 4094124085) (lf 122609976533143) (lf 2072701))) (node (node (node (lf 3422724115) (lf 3162411) (lf 3422724115) (lf 3422724115)) (lf 7315234859) (lf 55531042054213) (lf 122610245099679)) (node (node (lf 10330428896601853558792) (lf 3342701) (lf 10330428896601853558792) (lf 10330428896601853558792)) (lf 12148170915) (lf 129206375243971) (lf 61030211084331)) (node (node (lf 4228112411) (lf 100067638165556) (lf 4228112411) (lf 4228112411)) (lf 66524279119913) (lf 5839151123) (lf 69826572574767)) (node (node (lf 56628540153895) (lf 138552827412566) (lf 56628540153895) (lf 56628540153895)) (lf 103916399665325) (lf 1117012018962530504) (lf 210015244501054))) (node (node (node (lf 29138736029715) (lf 3522871) (lf 29138736029715) (lf 29138736029715)) (lf 15906349229) (lf 1026937276964864197) (lf 6913024035)) (node (node (lf 1269787) (lf 3506553) (lf 1269787) (lf 1269787)) (lf 101716973740197) (lf 6241755205) (lf 130857723322538)) (node (node (lf 2214846489) (lf 116560447045686) (lf 2214846489) (lf 2214846489)) (lf 833265998702641304) (lf 1531274456545771540) (lf 140203773485287)) (node (node (lf 1035927981128999074) (lf 126459138850916) (lf 1035927981128999074) (lf 1035927981128999074)) (lf 8523341883) (lf 122610379350219) (lf 17047683312))) (node (node (node (lf 117110136316053) (lf 3391821) (lf 117110136316053) (lf 117110136316053)) (lf 11745452199) (lf 127007486173379) (lf 7449927751)) (node (node (lf 837756402579759250) (lf 3539327) (lf 837756402579759250) (lf 837756402579759250)) (lf 11437260579666835947542) (lf 6376005711) (lf 68726792429613)) (node (node (lf 11476967587) (lf 126456320278586) (lf 11476967587) (lf 11476967587)) (lf 105016045559987) (lf 990909030104334484) (lf 132507192107185)) (node (node (lf 101716705222793) (lf 138554572243056) (lf 101716705222793) (lf 101716705222793)) (lf 140200551866543) (lf 51133398294557) (lf 3178765))))) (node (node (node (node (node (lf 1335443) (lf 3326221) (lf 1335443) (lf 1335443)) (lf 828759099802173576) (lf 1144019321196298414) (lf 12839352759550854397980)) (node (node (lf 954862087519248530) (lf 3375445) (lf 954862087519248530) (lf 954862087519248530)) (lf 16040583343) (lf 1035945575462789314) (lf 15973802182)) (node (node (lf 2214830107) (lf 109961363914776) (lf 2214830107) (lf 2214830107)) (lf 101717107957911) (lf 100949364644900102929465414) (lf 132507057873069)) (node (node (lf 801734203301724323) (lf 139650460008506) (lf 801734203301724323) (lf 801734203301724323)) (lf 103916399583387) (lf 1540282755446358086) (lf 1085498367919390896))) (node (node (node (lf 13691617436) (lf 3195163) (lf 13691617436) (lf 13691617436)) (lf 129204361715875) (lf 13624713411) (lf 69825364451415)) (node (node (lf 118208171532435) (lf 3342687) (lf 118208171532435) (lf 118208171532435)) (lf 3691421747) (lf 972888033719779464) (lf 7584129097)) (node (node (lf 14832378013) (lf 116559507521576) (lf 14832378013) (lf 14832378013)) (lf 66524279136309) (lf 132505178579145) (lf 9298240007368015970476)) (node (node (lf 125905692598437) (lf 131955623329876) (lf 125905692598437) (lf 125905692598437)) (lf 33539064504349) (lf 999917328870719638) (lf 1711436585126035516))) (node (node (node (lf 10134659219) (lf 3457325) (lf 10134659219) (lf 10134659219)) (lf 7315365933) (lf 117111747289283) (lf 1144036915530088654)) (node (node (lf 119309428007063) (lf 3359091) (lf 119309428007063) (lf 119309428007063)) (lf 12550824099) (lf 129207314768067) (lf 58830516477995)) (node (node (lf 10805829787) (lf 119858847760436) (lf 10805829787) (lf 10805829787)) (lf 66524279021593) (lf 14295916739) (lf 69826438291503)) (node (node (lf 100616656707747) (lf 131956025983066) (lf 100616656707747) (lf 100616656707747)) (lf 139100905971885) (lf 1794139) (lf 17114718399))) (node (node (node (lf 10182836931263069331474) (lf 3350935) (lf 10182836931263069331474) (lf 10182836931263069331474)) (lf 7449485359) (lf 56630687883331) (lf 59930162520133)) (node (node (lf 10404368998033204142098) (lf 3391869) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 103916265447573) (lf 13758980293) (lf 62129722712165)) (node (node (lf 10805821592) (lf 126456051843126) (lf 10805821592) (lf 10805821592)) (lf 1531963) (lf 121510330785989) (lf 140203773452495)) (node (node (lf 2751782949) (lf 139653278580836) (lf 2751782949) (lf 2751782949)) (lf 8523341855) (lf 122610245066907) (lf 3219847)))) (node (node (node (node (lf 1122313) (lf 3260687) (lf 1122313) (lf 1122313)) (lf 58827831877675) (lf 1441185969646010416) (lf 121510733455517)) (node (node (lf 47830836387863) (lf 3359063) (lf 47830836387863) (lf 47830836387863)) (lf 7583703087) (lf 114912455614661) (lf 130857387475110)) (node (node (lf 2214830101) (lf 1245208) (lf 2214830101) (lf 2214830101)) (lf 105015642841255) (lf 16040730831) (lf 139104127639757)) (node (node (lf 29140078370853) (lf 125357748158536) (lf 29140078370853) (lf 29140078370853)) (lf 102816351084699) (lf 12617996332616565440534) (lf 203416228479026))) (node (node (node (lf 1433759) (lf 3277089) (lf 1433759) (lf 1433759)) (lf 1053937981860438178) (lf 14161633475) (lf 69825364418639)) (node (node (lf 963857191877664914) (lf 3424613) (lf 963857191877664914) (lf 963857191877664914)) (lf 3959873587) (lf 58829979623499) (lf 6778593321)) (node (node (lf 8117414157133615939732) (lf 125355600674856) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 31339772715033) (lf 1728595) (lf 62129856929895)) (node (node (lf 1026915284316102818) (lf 119861129461846) (lf 1026915284316102818) (lf 1026915284316102818)) (lf 4094074925) (lf 136903762043081) (lf 16980484285))) (node (node (node (lf 10403111059) (lf 3424565) (lf 10403111059) (lf 10403111059)) (lf 12684992683) (lf 125907840344261) (lf 1144036915261587614)) (node (node (lf 119307817394313) (lf 3539315) (lf 119307817394313) (lf 119307817394313)) (lf 33538661834773) (lf 1053962173263995074) (lf 13355929156955920744490)) (node (node (lf 10671579287) (lf 128654940913716) (lf 10671579287) (lf 10671579287)) (lf 101717107875993) (lf 14430134419) (lf 132507192090831)) (node (node (lf 127005875314855) (lf 1867876) (lf 127005875314855) (lf 127005875314855)) (lf 1135011022429913244) (lf 52232909905995) (lf 17114833137))) (node (node (node (lf 99516071190675) (lf 3522881) (lf 99516071190675) (lf 99516071190675)) (lf 4228243495) (lf 113812943986883) (lf 15839568068)) (node (node (lf 102814874558611) (lf 3539325) (lf 102814874558611) (lf 102814874558611)) (lf 846777897163571348) (lf 14832771277) (lf 68726792478821)) (node (node (lf 2885984291) (lf 138550679928886) (lf 2885984291) (lf 2885984291)) (lf 34638576050203) (lf 121510599237781) (lf 8855513644349823500462)) (node (node (lf 92919941079177) (lf 138553901154406) (lf 92919941079177) (lf 92919941079177)) (lf 69823216705583) (lf 999920078253867162) (lf 3326211)))) (node (node (node (node (lf 13423018121) (lf 3227925) (lf 13423018121) (lf 13423018121)) (lf 10994736874783114616866) (lf 1597507) (lf 139103053717661)) (node (node (lf 47832447049751) (lf 3539287) (lf 47832447049751) (lf 47832447049751)) (lf 11216124826914795126824) (lf 114912455614601) (lf 6913040425)) (node (node (lf 6241361941) (lf 131951596797976) (lf 6241361941) (lf 6241361941)) (lf 855785096552530070) (lf 14966972615) (lf 132507057823917)) (node (node (lf 10773348923201055662114) (lf 138551887888456) (lf 10773348923201055662114) (lf 10773348923201055662114)) (lf 846779546229620890) (lf 122610110881943) (lf 25233924152))) (node (node (node (lf 1204243) (lf 3162407) (lf 1204243) (lf 1204243)) (lf 1417261) (lf 46734412128323) (lf 12913288357382309134366)) (node (node (lf 1253401) (lf 3441003) (lf 1253401) (lf 1253401)) (lf 3959840787) (lf 120410416455883) (lf 8120770601)) (node (node (lf 4228128799) (lf 136350717116456) (lf 4228128799) (lf 4228128799)) (lf 3825639449) (lf 5704933395) (lf 69826572574823)) (node (node (lf 1368103) (lf 128657222615126) (lf 1368103) (lf 1368103)) (lf 8389107741) (lf 119311307448473) (lf 69826438225983))) (node (node (node (lf 14161240211) (lf 3408183) (lf 14161240211) (lf 14161240211)) (lf 15906250925) (lf 1026932878649893058) (lf 6778806307)) (node (node (lf 7969822186296669536392) (lf 3424633) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 11363464594523139899412) (lf 7315497035) (lf 130307900137643)) (node (node (lf 14966579351) (lf 139650057355316) (lf 14966579351) (lf 14966579351)) (lf 136901614280873) (lf 1744981) (lf 132507192058031)) (node (node (lf 127005875364007) (lf 2031736) (lf 127005875364007) (lf 127005875364007)) (lf 4228341815) (lf 12765570287955624935450) (lf 139654890193136))) (node (node (node (lf 117110136283283) (lf 3342661) (lf 117110136283283) (lf 117110136283283)) (lf 11879702695) (lf 127007486189767) (lf 129757741613220)) (node (node (lf 120407194820755) (lf 3441023) (lf 120407194820755) (lf 120407194820755)) (lf 1499191) (lf 15906611405) (lf 68727060930637)) (node (node (lf 6644097059) (lf 117660227125306) (lf 6644097059) (lf 6644097059)) (lf 11584834534455803985946) (lf 8117540287063797563540) (lf 13577312605488510795824)) (node (node (lf 101716705222821) (lf 138554169589866) (lf 101716705222821) (lf 101716705222821)) (lf 105015911309487) (lf 1810525) (lf 3514795)))) (node (node (node (node (lf 147339658756124) (lf 3375385) (lf 147339658756124) (lf 147339658756124)) (lf 102815948431523) (lf 6644359235) (lf 1135028616763637916)) (node (node (lf 100615985504407) (lf 3490139) (lf 100615985504407) (lf 100615985504407)) (lf 97318457409704) (lf 119310502109321) (lf 8121016393)) (node (node (lf 12684861595) (lf 98967321215016) (lf 12684861595) (lf 12684861595)) (lf 1515577) (lf 62127843418185) (lf 139104127590573)) (node (node (lf 99517413499043) (lf 1736788) (lf 99517413499043) (lf 99517413499043)) (lf 4094124077) (lf 999917878962176198) (lf 68726792364093))) (node (node (node (lf 5570207763) (lf 3195179) (lf 5570207763) (lf 5570207763)) (lf 3288703013) (lf 55531042086981) (lf 140202699612367)) (node (node (lf 101715094462613) (lf 3285391) (lf 101715094462613) (lf 101715094462613)) (lf 12148170899) (lf 129207314784459) (lf 59930565173323)) (node (node (lf 6375596059) (lf 102266661453876) (lf 6375596059) (lf 6375596059)) (lf 66524279119897) (lf 6107586627) (lf 69826438324327)) (node (node (lf 56628540137507) (lf 139652339056726) (lf 56628540137507) (lf 56628540137507)) (lf 103916399665309) (lf 977398781112287384) (lf 1720444884026638398))) (node (node (node (lf 46732801122323) (lf 3359035) (lf 46732801122323) (lf 46732801122323)) (lf 8707709976289488486564) (lf 1630279) (lf 7181459523)) (node (node (lf 50031738724379) (lf 3539321) (lf 50031738724379) (lf 50031738724379)) (lf 103915996995749) (lf 7315497029) (lf 1071986469458493610)) (node (node (lf 2214830105) (lf 117659958689846) (lf 2214830105) (lf 2214830105)) (lf 1116994424628740264) (lf 1531270608053633044) (lf 131407411994831)) (node (node (lf 1035927981531660455) (lf 128658162139236) (lf 1035927981531660455) (lf 1035927981531660455)) (lf 4228309039) (lf 122610379350171) (lf 16913465584))) (node (node (node (lf 117110136348821) (lf 3359055) (lf 117110136348821) (lf 117110136348821)) (lf 12819226795) (lf 127008023044291) (lf 61029808365639)) (node (node (lf 981871590655615122) (lf 92369177608216) (lf 981871590655615122) (lf 981871590655615122)) (lf 11437233557518980268054) (lf 7449731147) (lf 110016382146554406048989228)) (node (node (lf 12013838499) (lf 128655343566906) (lf 12013838499) (lf 12013838499)) (lf 105016045559979) (lf 990910679573102740) (lf 16175194321)) (node (node (lf 6789194545579406164104) (lf 139654083887216) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 140200551866527) (lf 68725718605901) (lf 3195149))))))
set_option maxRecDepth 524288 in
private def p2441063 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1e825f2c00901f62e525f1c1890ce52f8653986ca97bf1e442638a49071e17d25eec44b0cdd2f6e29c8ba896132c241684bd98dca19c25ebc3830dc12f561d487a497a7151c3c94bd187361e92521c005148620b25e7c8ef10a60b425e6c7730db52f2e03e80da97932c9c3d24bc7964e1ee25e2c35301b12f0e15382d0978301dc1794ac181462b025dfc35f00fa0d8a478c7370f711fee3fd88f116492ef623c85af09512eee2d7879a9773018c16a4bb787c62c9417d8bb591ee216646c8858916323644584bb3814603625d8c39d06e92ebe44a88a910b52eb644888e91191295652a8b9c97572c7c4694ba9812216225d3c5310ab52e9639887b89747154c07e4ba186a20c625cfc39b0f652e76298855c973707543474b9983aa1a2a5cbc3450f2d2e5626585f490df2ac416c47f98ff221ba5c9cb030f512e461a682b905d92e3e29d87e0971b02445c5c3d705f92e2637787a2970f2154479881e970b0abc3c74b8387360bb25c0c72d0d0d1f9647187e48fff1ffc016423f847e103a5bfc45f0b152df6048858a96f70a9c17e4b798dde28d2596c73f16592b5e0318ad696ef0e742084b7586720aa41ce82d08ffb1ff400f4b7387660ce43d28b7195961e5a3f9c7f311ce2d9a5b7c53116db018c2ae47e3867e1e5a3f0c7e30fc12dae232858696d323743fb855c96cf0ecc3d24ad180c60b4a460c54b15a11d2601687491022229446047bf87ba1efa1e7c42709ce116a1e6c3cf00420f325b2c5450bdd2d8e02880ac96c3073c1034b5f89e213b43374b5d8eae2d6e0e98688966b120459a4b5989e611525aac54d08fe2d5434385a70eae1d545abc0ab00692d56005847f16a71a1c345875703b12d464c68b4f8b5e26c25a6c4f308b52d1e5a38b4d124a1aa44c74b4d8d6a1a9c4974b4b93661a444da4b47968e27825a4c9bf0b5626b25a3c9930d5e24d25a2cb4513221abc4984b458d2a1a5c4924b438a9617d42f685a7009e184c07e4b418b4212542d34a518c262942459c7a911ca1fec45988c70d92173c3c74b3f88ee1a1a560c5ad15812cf6222867296770ce43cb4b39838e0c6259bc477166b1d543434b338dca19ba598c1d506312cbe1eb81b705f52cb61f187ba96571fec447858696531e84593ca9d11c92ace39b8ab2964b0f8c3de4b239526161a590c8d91125295652a8586963f23cc4474b1d86b22c6e2d9879a963315143c94b1783522c5638086709027229c3f8c02d0fe2204a589c3a906e92c462128484961f1d143dc4b0d81f60e62585c715004d2c2651387a4960f1b943d14b0588a219ba57ac71915e9289e513884e9607289c4454b01839e1a2257fc2c107f60e4a57ec4790d0d2aa60e78aa895f70a0c01a4a5394a623c257cc84d10d52bde46e8796909b23a442648ad91d222b257ac71b004d2086454882095e711443394af18e7e1a0a577c44d0ae92bb642a88f310d11fd63fa88d6904b23844124aeb91ae23644364ae982b21032573c7bd0a0a1eea572c2bb0725202e01680e71016209e471882695c7131c2f94ae18b0e140c3dc4adf87820e4a56ec2eb0ce92b6e0d4867095b3114c0134ad78a62157a56ac2b9069a0c5a569c3a30f492b4631c84c50be92b3e38f8026959b11fc2d34acb91aa2b2647488e6958f2a744254ac58b561e6a561c34d0f352b062a185a2957f28fc4254abd8c46168255dc63d0b4d2ae63968688956f2ac41684ab5953e1eea557c4c70be9214e3fc885291132abc4444ab38ff623c43dd4ab1909a2abe3f98aad91aa1e5a54fca9f0f2d2aae46a88e9109a0b52554c2b906920c623fbc7f711192a9e4548850954b23a44444aa386ae1e6a550c1a904012a7e4698a9d91e623c254dc63b0b4d2a661ce8372952f0dcc42fc7fb10bd2a5623c8a909527224c46c88f690f3234443c4a918a8616a42d14a6794ce2132547c2b9069a0c62546c4790d15210e41588bf10852a2e15483a905a12a26096861f09d213dc3704a878a8616ac2d04a85854e23c447b87fb0fea212c434885905a6104405c82fc950719cc33884f50e2e009a540c6730ce213d422a4a718a3229c253fc7690a3200d253ec22b0dc529ee32986e70d9529e63a586e294ef194c37786c894eb194c3778a350d9229ce47288f3116529c6143803494df08941cc4a6d8e5e2742535c791070a17ba534c21b0729299e47488d48383025c04a81c094cb243c031894894c7016c2ae4a6187fe19143e54a5f825a0e4a52ec0fb0bdd296e04882fc94b310f42ad4a57837a0bea52ac88f14a71fec4434a45800a064c5224a518c22009a527c3c51479293636e86e304ba292e27580268fff202c3f3c01f0fce1ffa3f0c7e10009292626386e0948f0014522c01f0fc223843fe4a4391c21f82520c8d3147f23cc42a4a3d8e221c3c0134a3b898a18fc2f64a3987da1eea51bc6f5146b0ecc3d14a3388f2167a518c46f145f130421841c1837e0704516c005005a1f94471880a9457202c0164a298f42289e3fa88ea944b109c36d4a2383921a2a510c0a30b45287e0e7868a943b112c2bd4a1b83360bc250cc07d0af5285e1968796942b06a43394a13929a1a644a84a119412282c19681a9141f0d0c4904a0d93461a644d34a0b863e0bb4504c32d067224f2503ca0713c627b434889fa940f281c4ee869913c1281e34986a513d5) (ReplayFast.packedGroup 6 0x34ee0ec800b02f62a0269cca930f7134de14a8335081d34d61f682fc9a6714642414d3180f615fa697c547089610c2696c65310fd34ae0718a469a531f9440d80989a4f0a5444d4d258882001443b4d23855221fa68acd1501c934863f488289a3f336c68ec87f11e9346e21f855a9a33194443f4d1787ba231456387bc9a2b209c5154d138a721622688c3430672247a687cd0f06620cf449e4d0f923e0c9c49048c5873a2312686c9db1382189c4d84d0b855e0bea684c21d0dbd341e2bd84250b45341632186450069340e2868517095134061eb83a3081d31661158c588937126c3c34cff812216321a3ccff12420d1c4814cff86660cc447f4cfd8e46009c67dc4530ce933e61408285030d33de0e9868e99eb08ac64b86dc99e7325c36d4cf18dc622941164cef8a2e144c2184ced82ae02ca675c5170915337666e8ce987ba1ef2673c9f90dde279a672ccdb12d62e944b44ce38e5e1b22670c15301f9337e1d18b8899bb2c944ac4ccd999a27cc37789e099b70fb43de4cd992fa259c15783ed06e5192e017864e8c8f192c018864699af055c0574cd582ae02d2536ca6d13a5334e35486b313c5334615e8792999f333c490832b11fd333e1a083291205333637486f513bd330e486809112c1238e4718978980b2bb430f857495db15ec095857491e70afc2a487929197182c46548e981520c5a471c7a307522522470c07d01a923662138447119d232600382bf1191234651387a28b0b161417f48cf8db62294395489f82fa227a466c1911515232e2ee860f114a009a464c077118f0bc41778259035d2316154833503220b4245fc3d70652103a455c4c7086122a62da879a914b1b6c12886e2913f09340d6489b855e0f5c19481bd05f62266576840e912b1534602486784ea330a00fc867003d00164338004805b229401647ed914a1fb2401c8bf10051fbe45f87ee8fd722fc3f547e991a21fa2419c8d11065205e4688816907f238c41f483d91c220f241bc8e1106d203e46c880e90ff23a446444e391d2138a43ec8e9113521864748860900f23cc403450791e6141a438c8f3113121964388864904721c441144239152108a439c8a9113d211e454889484932314124478f919e1e3a408c8cd0f1d203e465878e900f231c3c746639156198a283c87f0a0d138e43e84e2884721cc2114249908e0922016c8110059200e407802c803f201c00f48019002007a3f7c803003d00163f780048fdb1fb400247eb8fd600123f4c7e9000921561998854950b0c945424ccb8f2e275a63fc05518ad2e562a98b9497cb154c5f24af18cb22bc2628c2c318a131d61ad8c7495bf0aec56f4c21849a31fa447c4e718412156048879711a623cc42a888f19930c0417e81b70f1a331e5bf868c998b066c0d2822e9987092c1504cc18582315265fc70b0ce132f60968621197700941e94cb989021a3a65bc4c50db532d634581b719670bec5da87ba996313143af86da995f131428e48b9918a22e2656c1ef094932ae00980da99531b5c2f94ca785a2213e46c884e994b189c4ce4ca391aa22d647488b491af236446b87969943113c33b4c9f8e161b6c64ec4e70cdd326e3cb88e711a932660a98392992f1c143838026992b088c1c84809901200b2649c251045d09c6139827105f5324608b82d2900b007c4528804991f189c646c5390b0d322e37487a299132b2444847e58fca0012643c2290721321602d82d299071e345d44c81809204740434c7f82fa06ca63ec01301a131ee0c18181072131e6117839098ef117c3434c75802616ec06c4c7381222422638ca93175131be59387a291cf23a447387a298db1cfc3dc4c6b84560e42634c4710b45319e0c482d098cb11143374c6388e2167a630c63b0f95317e2a5879298bb14e44ce4c5b889e19ba62cc3990722047c5264b0b8e121b72391c71716151c8639080250e45315e02b879298ab073c18a4c53855e0fb41ba4c5183aa0c72627c02300421c92626c4770d1510260aa8159150d101e204802f080d312e1fa8c498c621ef2623c92d13aa276c4bc829507ba103a622c0bd125a00444c64c438906142c28c878698830fe45384c3f8c2e185401341fb83f612aa61ec023004a0f2a61dc159081530e617882ed0252020a61bc3a312fd30d61948c33855e0f5c17d4c31854a1e4a464c8c90f1d30be0ce8670985b0aa415389589857150c2d58578985305542d34c27801230960058bfc984717bc2f8842f09952eb6328865313d12e165c28bad1751202647088089843109c2654c1f8f1e2eb42c34c1d805a026440788bf1039306e15482d0983302242c54c17854e296a60ac6ef0f41304e2fb8ad2981f1bd46074c119606156a445c8d91115303e21e8c0d8ab628a6514888a915f23644574c0b86ba1e6a604c2a716ce0c846044be98b522fa2604c8eb10b20bf242ec87110b92ad61f1832d15692e56004804f1729301e02a80fc980b002423f80ad0b4d300e15c879298031bd43d04bff8e5a1b725fec2cb0f25224e44988ea97f707243444bf985821e4a449c8d91126161a461c8c511852fde15d879297eb0afc3c94aa78a86167a446c88d154e0b4a5f9c3dd0f752fc639b846516461ee25f7c09106562ea41f18baf05f92fb6003800b0aa92fae17e81c105f52036406802c97d3150c5194be78dd2)) (q (ReplayFast.packedGroup 6 0x38ce31389b29c6314cc2ea4e2f80c61f8c53382d29c5b0cdc0344e2b82de08ec10b4e298d4a24ba713c171032d3896298858917561e5a711cb210b1538860c48bd89c3f017c3f44e1d90c623dc1b986bd0f75386e47b8b211aed386647288710ba5219643288ee8fef1fdc4084e17851e103a568c33715a1385629889268c67204c3194e139a3a1eea706c05b0abd37c61f7873d0f752b3e38e8ace8cc7196443f4005800a198a6efc8c51385373e3ce87da9b8f1bdc3d04dbf8586373a1d5c3ab1b6f1be43d14dab88662e9a466c8cd12912e7e2fb8b9e9b4706f46854d4b8e1237c436e4d17884e139c22b4c479b0215f2466c18b13b5214e299855a907f197c3f4480b8a8616a42ba43698b5a15e20f4c5450c1a15e20c5c2a906d224b40c589d907520f7419a81e9133e202c3de8ae70f762334429883f11d62394477884f10be1fe46b98375082204fc428cddf02c120fe19a83a917aa1e8c2fd86e510a223145458d4b139d202e19a83a9055223dc47a88fd109e2b2443087f91ae62f541ba84110bf6180c0998daa83d30cd41ee83a90aae311c40585c71a1a20fc5ea88eb11de213c3fc81e91515311e19a83dd0f7a345c47b88f5139e213c5648a8b0312371a429c3a905520cec706884b10a6217c477837517aa04fc2fd8da282f305e46db483f855217dc2e58c2b06ea016c6df43a5909e0b4a0c5c92d05520d9c3e989d507ba0e7419a8c4710da21ac434884f10c22a741d28c1b06ea0dcc3de8ae70f76062c09f826d14561cc441f4e119592215a707ca2717a9383619d8ad09c17289c1694e098a8615146864e0788a215ea702c53b0b0d380e5648abc9c0314c42c34dff8b761e6a5e2c0a30b662f1220fc41f08d537f63d685ec946716bc5194dfb87ba34de1ce8d369bf3142c2954df78b6a36ca6f0cde10bd90da61b4879d0fb137d62288d4d8e0219ba1b4c36911ee213c4ec892d13ae1ab43598d4d139d37ce44f86e09be3227c3384def8aa60b143c94ded907a085a6aec7130ce10da61b4892d13ae33a43118d5d1a1a37b46f54d5d925a151431189d90c1a17bc06e82a91a9223544308d5c9bdb2fa46f44deb8d4227426a6c9d50e2635326f4c6b71319379e16187929bcb21f42ed4de39b0217ca6f0c1530be5377e401882e9bbb075c3474dd3895a1b6a6e7c1d10629360608e80490101359e08e857c9abb0f745d843a785520e9a1b4c9d913ae33a44cf892d055237744e0862b0c5a1ab44e78dd31aba35241b488d50bf2172c43087e71b9e28ac6c087ba86d314cc496833d0552352429a88d5154a213443e887f0ab6359c21989d30e1219d40c4889f18361b8436e84ad0e5a17641b487ba9bbb24b419e899f0b8e374c6a488d5109a21841ee87bb15ce0e746b5c2a905a60dd41b9805f027e35aa6edc06316d1324638487b2874f0e9c6484dd99a221e5a6ebc4e10fcd20fe41f82169a9f0cfc3f1806311aa21346a74dd584161b726e9c33d0f2e299c6b94d5d867a35726e8c3ab0f4608f41b94dcf87e20fbc5154d35855e34d26e6c075025d372e27285289b932b245ea4dc786ce2f644714dc58a8615ea6e1c12701b5370659387bc952f04ec02080e690170aa41d48a9711d62394427885f153a0b4c1ba87bb0f7a2b9c084803b119a04fc4054a9785520ea45ea87a309c22a5c6de810d022e0dd46dfc2d3109e218a6dec6070fde2282558cab105a52a5e1548a969b7710940064db98b5616e44854db78d82085a6dac4510ced36ce22885749b63062c5234daf8a7a01042c44dad889615d26d5c2a9074a0b4c3f7803b1056039a6aecab11ab9233615483a904da0dcc4318865109e23bc60d88cd0f4606246d4cbd9139d369e41287fc9b470aa41d48803101220ac6d18bd50f46180c30287fd152f0e9411e8a971095368e15488eb11ca213c42f8da306e936962a585b31aa5368e1548d7305a6017c0734da18a6e017c2ae4ae18c5e2b82281c5030b0d367e3178b23161d10de404843714553676329894e886f1ff421b87e49b37195c32a87e49b3327446cbc73f13a5214619a839d07ba0aa44258851109a217c54e87f710d60dd41b987bb0f7a1044207813f04da14140838291101228ac3f8882d0ffa209c453816101ce18cc031853d173a13742af4d9593aa1cc44e94d938d0e11fc5404d91830208b255ec85711ea0bf43de80891579363e29889be9b1b0f5c4b84d8b85860b140064d898a9636142d386390069361e2d884790b45361624080349b0703742f74d8184da0dea29ac53700be2da221bc535086e156a6bfc7f510c5210e0738843042d35f62d784aa9af714d432f880e9af3088436e4d778a6216226bac531101d35ce15483a71ae301941694d6f8d96135c3684d458ce619bc0bd8d449adb1c3433a4d6b84da202a6b4c513111d2da65b487969acf18b43158d510cc21f9451583ef0e861eea68dc5f91a3535963a586869ac7219447e4d6193a21cdc4ea4d5f911610cc2af4d5d867a0e9615483a49ab714d429b87e09ab3188c0448a868a8315043f44d578d6e263a6a6cd4d0ce135562a185ad1aa7028c2d04d518cbe14fc43f4d4f873a0b4a6a6c18916e9352e0c4867083d307a42074d49867a1e5a6a3c6730cde351612d81ac9a872d7c2944d4181460c5a1d2c3a51a7f063c1684b2b9656234a69ec43317c5) (q (ReplayFast.packedGroup 6 0x90414b4fd387ce1ef27e8c2b91c9d3f3e2a58bf89f9b05ec0d74fcb8412081c0bd81b29f9310ac2424fc78a9e1e4a7e2ca9f19d13f0e08984109f830d443cd4fbf8a862fe27dec3b3054e0b4a7ddc5390c4e2daa7dcc1171b79236622588d89f6f1ef40a085889f6b0edc7d9c6050f493ec6301843b0ab53ebe7638b249f5b0d4c3cd4fab81ba2b927d4c32d060138161478e049f4f15443c94fa580c60b62281c5050a052b8658f8a9d15c129762a98a5c9f47068c1794fa187ca1d1c3dd4f9f91ee23d44458ac91666156a7cec0631f372d9c5818ed89f3317ec4294f6f9ede156a7cbc3b5081d3e561f18a5a9f27131c2f64f91845a1b8a16dc2e505b619cc5408f8f88521e4a7c6c5990f253e2e178804718713e2607d83969f0f0ea41694f858bfe1e8235dc5d30d761ee2606c6e918193e0e2fd87a09f031e641034f7f81f617ca7bec5391a3a3bd27bdcc7b03b13de60298f7780a21e4a7bac05b16d13dce15881b91d3536b62a38dac9ee3120c3434f6f886619ba7b6c0db01b2011c05a4b3388662ccc3d04f6b8dca1e1a7b4c07d0af13d9e2548e6709553d9638584490db614642184f6387820aec1c84f618dce1b222c2c78d0b093b9618c8ee5062d3d7e11586e09eaf0bc417681291ead3d7615d82ed1eb70ef41df80269eb30af417882ed0ce219cc09484f51eaf09740134f55858e1bde164800c875b1e843d286f7075a1ff27a9c35706b2005247dc0f3025d21ce43988fa9e9f150c7a74f518aa618f407b85ee9e9f16ac2ba4f4d8aa63d2e2a8800c8a8313dc09680268a7f14fc2a04d9b90fa174c71887bd09fe04f401d810904e6200c4068a2b10561fa46cd80e5056a21fa68ac5db0ba604f40868d149e9307343444f4797d22a540ab80ac9dd71eec5738eeb04ce28aa7a1c6891e861a1a7a2c74b1aca1a247a1c47303aa00327a0c01f117a1bfa79fc6691cb13cf603b807f01fd3a062a28e8116c93cee0298cd69e730a9c79bc32105f53cd63c88315063205540574e71895639c42534f33809a0212798c12901013cbe48f894d127a2544693893e9b4726d46d189769c0b0a4c3ff441988323812796c12d02420e52795c4f508ad3ca631387b89e4f16dc0404f258b6e034a791c4e709913a8e1278ea29e4309541504f1f823e03f246bc8f7065a235a78ec24d04593c6e09080fe9e331d743474f1785de0bcc1ab81ae9e2b18c41f387c0948b0ecc3d5443f887e10e452245018b1614042c44f13812202ea707ce0f15153c463b08e9c9e1f1bf4786c3b50f453c2e0a780ae83270ebc0c982d89e1318f42d04f0781120c72782c08f0c5235da781c3dd1dfd3c06055831c80c30eec03082d8961f18bc5874ecd83b60a147664efb8a723bea77fc73f0f753bf6145840e9df7189c2c44ef98eba281a77bc3e70ffd3bd631387bc9de714c443f4ef18cb619743f44eef8bda146c36d4eed8ec618fc3e54eeb826e04e43de4ee98626169a773c27905413b9614181da84df2b24435426584de09920bac17502da0b42132c265081d3b8e5d7858a9dc300e45234edf812235da664c8591642332276ec3c105e53b6e2fd87a49db314cc2fd855c9daf1e640684d3f875e34fa11fc3af047e0b4276ac1cd0d193b4e3a687de9b8b16b46e24ed184520e62767c833032d1fce3f9886a9d9b09f436e4ecb850e1032764c22907fa0e62763c3b307c60a9c19088f711fa213c42c87f905a20bec762c1e51d813b0e2fd86271b822d9a760c3b3081d3afe153832107c2025c17e4db1831e36c26b8c3b11ae12bae3cb8aeb0821118e31784630b0d2dde19083d716ed3af639887ba9d77052405a4eb98f7a2b9c3194eb785a6213c4758b66970f02f45c382fe94f71cc453d4eb58e8220221fac3f505fa050c3de4db7807603921dcc3b91b6d02361fa808d05f93ace3cb8bab0b153ac63068eaf8a8a15f2756cabf05a53aae51f82fe9d53201c46944db87aa188c3e541118826044420744d989b2136c5d34ea79d4e1044089810f17393a9e08c811517393a962d885a09d470e0c1164ea187461e8a74fc193075e0b421f9c3f304e21eea74ec2290db93a6e1f182fa8ccf2b2433387a09d331d2c57e4667954a21fc333855a9d2f05640a98394832b356c41881949d2b036c06b80a102c93a4e32a86570fc13a46102820904ee0a82747c3b305a5234646882d29d1b23ac3d148bf852a22fa745c0db01ae05240b24e898e061b6a743c4a71bf212aa742c43f0872291a741c80711c93a0628985f29cff05442024e7d829a059273dc6fd076a1eaa73cc70d0e16009a73bc3591ceb01f41774e73804600843944e71885a142c2454a2d88ce11a45164e6f878e0f240134e6d87ae0bf4735c85d0f1d39a607985f2911b14c4031888d0abd399e212848a9ccb024448e4e638726093c1cc4e618746349a10ac26902e6085272fcae5072e09fc6494e5d876e057c20a4e5b85fa39241f088089cb31e2c1684e57869a2a3c18a804707f202ba72ac3fb072129160c68a449ca70ee437e87a29ca3195c155887e9c9f0d3418a4e4d8c861d9c3e54e4b829e02b2724c2fd04de0bfa230c53b08c2162a723c1cf06a20812722c05d055a0b4a721c5790af604b456c4e418026129a71fc44d101538f63158b0e9c771d2c3444e398b46145c5884e3788a619ba71ac62b0f71) (ReplayFast.packedGroup 6 0x4ac0415161840e081412982a0a2bf1d8c3e5515d85720d2481e515b8d12075c81551598a16120a8abc29f188545560d182f0a2a7075c2008314a2a31d9c8a7c7690069453600c85bd01ad452e682854d0b4d20de1fd87ca84d30a6c3c3416d82da09a411d8836a293060c0bf8202a28f0afc15e800c9d6b1d0c75a514580f20bba8a1c3c11fe60bbc03c8af4a283073c18c4eeb8bf61762770cc2b1e9e04a427a802684cb09942f74dd78a8a2d94132c5ed01e612fc01341e58766099420782d1047e079441bc1c3106e065a121c3e30d02196c7704113876621b447588f71d82104451a8b6704863bac0898dd6a27f1b8c4528d90a27b154c0064af9881e2be4168513b86a60d4400a51398b562a9a64ac3c3192944de2da8fc0a26b0d141968902a2673cd40e3800ca2630e6c1ce8aff12f93b861d98321054e1eec47b88f511fa213c42c8ac90ff20bec17e8b67146a08fc1698175022e1384770512f849e08c2896c401213944ae0ce8672a2531c2c3438689214e0604371512783360bb2892c6891a661a2a891c1a30ce941c683888e48ad715ac1794227844e00d2890c6490f95447e3c8819f078e0bca88ec8d5109a2dd288dccf90d1133ee88d83c7079233ea88dc79105e6445c2b48acf0f6544661cb815101fd445e3c8807f05e5159e33a84530ace44563d99113878a44461e18026a21f0f14567510d895e1ffa67dc027159e33ea885c3e312bd44262a189b0a20f0fec80887cb063a0d3c66b4bbf85da2efc17951058ca62e243778be0a207067457951018ece1f2c28b868ea1ff1eec57387489ee70ca47b950fd90c2314a87dc0ff004e05441e1821f072143e60388feea1ef43dc49786a113b943de34986ad126143d64f286ad12713c6e1cb839102a23c6a879c5311d521e5a878c75521df11dc34649cb93963bd45024bb3869e2eca147c28f04da1dda876c60f0c16009a875c7910a8e1524178819b001943a603e8125024e39d43c88578a1cf0d2c867c07d219d43961cc811f01fd438e12d82f2a1c318fc3208034a1bf190c01a50dd8fca1f9c1558d3ea1b730fc39350d983522b6c33984f51ead435e1f189fea1ab258c0de89d0a1a70f8c17e50d18a9e02b2867ce7505e20964866c12d07a1432e12e825b05e943261378ea0a18f129425185bb002937b650b83d71bd9431651e86dca187167c2d385b1015943061e283c30702009c52884bf0be140ce18c868b20661a2285fc515217b152c2fa8a9b0bda42ee090904ca1731a644b550b7808e02b264cc159193142d63458687050a0762859c6e10db60a0411650b187ae0cb45f550af84fe08b2856c12b05dd42ae2288db30cde19cc57684f72153096c01350a78a2210ac26450a58016130c11750a381520c72850c19d19f1427e00480aea13b1da43e5504d829e413284dc6e9129d42660ac81510bdd425e0798396a12b11d42cf50938e7e253a848c3331279423e4a9832d127942361d18eda906f20dc418508b876a0a4c2074ded91be1fe44698a3f11aa218456483a3055e2b4c75083ab1a160dd41b984e1021a1ba43fe826502e637b2844c0130b8136de2ec85d3027e36da843c20b04bd42164458ba6a107055402c41fd83fa0052655c35b195542062848dcaa0ff03dc628800c978f2f1c3d0507d919a24fa801d0030f4141ee3488950a0f3092c14f50778b5e3f2283acbf3164e3a82839c1c9040941c654e8bf2a0df075c344506d978e3052835c433181941a612c8390a0cf3a84832cb2719d1418e54e88710f7a1ee42e9827309fe1d22830c93f055e24f282fc4e9099541761908b8aa0b73a0c3d0505986420cd44905057927e0e8c797505582aa1012829c5f50bda048407e505180421882827c9810dea25ea826c04f01f9412e34a86911325412634b86911269411e4cf85fb138141161458200a08741042fa85ed024213bc31050418a121394295503f879e17d42f6812109e6188281ec1cb062940ee0b281670246004c06b503982520f4a81bc351073206040ed4ead9d5a296a81ac279040d40ce0aa8a70a063004c103502f850a00d27cac1e31ec938be19f8e2e83170b340c54c1786563e52474c325182d1db616288e88ed70474013461d8ed600cc3b646198c32008c30e4f658f6a23320c5c7b5031512d625a8f649caf0b0472b4d9395fa364a683c5471a0d3d863298f609a7f0cd469f4e378e2a38da816c7571e9139561608e5482f308f40bc4d9184fa36427e4c5111f913a8e0c28ea29e3b05f478e4e4b809e392a815cb3f00693c2e0278f0aa05324dc0e789eca04f01c402c502586a637fa811c4510af92226444855aa0430abc331501f800e068c61c501d87662f0e1908bc2a03707643455019858e1e4a80bc5430f2540565528ba6a0270d643cd501185820fec18a500f8572028c1a58318a01b0ea4468500b80c60c941695009874622fa803c07d200b0d5417850038ff62392800c3a90f453ffe1d18c9a9ffb16e47fdc35b0f353fe61f18f389fef060c0ec45858b0a2ea27fac17d035d3fce1e087b29fe31dd43ef4fef8b6e15e27f6c22b0db93fae03e82f29537152c54d4fe9838e0c527f3c3550b6e01f46554fe5885a122a7f1c32b0f2d3f8615382fe9fbf1d4c3444fdd8df61ffa7edc57f0af2151c22b4fd9801202027ebc5b90f353f5664487a08483)))) (q (q (ReplayFast.packedGroup 6 0x4afc3dc52f197e625e2777c4c51ddd4bbe1ee8978a5db0ae41a482ec874f0e9c6de52eb8bde17cc31f888ea5d30dcc09e80e6a5cf26d45d48912a5cb2744971c69913a94b864cf89b112922b5c487421786f20dd41358216a5bf25241d48978a5bb4adc01352db92b61a7c4b352d986be03426d1c97712be0f5c6d152d792b62dac4b352d58122243a969c9a313362dac4c452d187ae25aa967c3d712b94b3614a892ea5970abc43f52c9806a33dc0064bef855e2fba914d22912b14b1e023800ca58b0d8c46352c38db60a0437052c1864e0cfc48152bfa57e1cdc4b58cdb13014afe4be8cdb12cd4af64b2894b064e0b4a95dc1651e494ae60178772a56f1d9410e86dca56b03dc00652b3806a484e0e58315063a0d3c90952b18f964ab42f652af834a0bb2956c515111d4aae1f18958a5530ea41bc52a7844e1b72952c2210dc14a8607680f72542009a951c5ed252e17ca950cd7900194a7e8f182f2a0c330b4830529d8f220c7418a834b1e754a6e18a800d03a200d294cc3ed12b94a5e0a991e2a52b075c18e4ebb81b6232475d80d6a527278c4ca86af126d4a461ee897aa51f0f744be528d9a2e115c27985eca5170f744bf52898062223a929d2530f4a305461b5287a50e1cdc39889e8a50f27ac39f89f2a50b09fc13c825ea5071e844ec5259884e154437091ed144a0e342fa815924b14a064b28327129549fe11186e0a4fb2fe4206527b881a492e0ac924aa4f33d543c95277937a25544b788e9123532be31f8763195d49d63a686dc9813024460451d18c764742920c2bb248149ce8f6822324e31b7437084c50ee549be0aa8034a4db25a4374896aa4d7177436d851b0ee5415e82b8954a48f154400484c7248d49a64d585311379499e57d868ea4cb0bcc176834b010538be1548e2ea4c704ac09682f2a4c30d2490d525f92ee0244482525d980e17d292dc34b2435496628d8034a4af05540a8800d058a016292ac39d24a1494e569897aa4a326144b789ef13fa349c49c524f8d1e277a926cc7f01f9492e0188151111e17d2924cd8b0f252ff67378bfca3e724c48f989dca48f17d4922c12102a203f2921cc9107860f141bf802709ce1b82920cf5b05e548fe0a8800d0aa617ba199c9650666244291ec2870db548ee52e921f0bd948e601a85131eff154c7bf417582ea07928cdc98313ea28044fd919b12a52f0615f8bc0a46f254448f869d129948d62d3859f0b66392a916c987245a2812919c52d0a3948c6273842708a948be4c18a030316254a916c9f913fe466c4ab4da392be368c494522b80ee01d41e6825f004d48a68e78977175224125d8c2a91761489e32c8d1d1dfd4896069830b01b5488e46689869a9f0aa46a752218066101290fc427001948768c385a2a4370ae417852178a8a485c2f85093a126253290cc971064e255a90bd1e30af148562128482a427013c057521186aa0bba907c1b104bd483619c832112d9482e196895ca41318fc903cf4d0bd9478e02491e2a40b275434889d0999b33343d15203930a25544628938a403008c01283d0a3ff0ecc4a545958b2a120a8facccd23ea27928fec2c7050647ee1128186a3f30ff48fbc3ff006947d64fb86e713f947ce35489eaa3e335843dd51ef8e6e27428f6c28704fe1b728f5c3a3191547a60ac81510be1479e2008034a3cb00c4019840aa3c7047407e51e1919a25e28efc8cd13092c4e1548b12a3bb1a3c0c18792a3b7035c06c8123010d47664d385311371475e4d286591345475650089390d4227ba8e9d0d5125947462a5859ea39f25dc2988974a39b18fc2f8512786ae449a8e5c9dd23931a6c4c751c786ae0bb28e2c9e513de1a5c49c4bad9276279c34b89f093bf2eb44ef865913b9470e49a89e10d5a27ea8e0c2a705f546fe4a991bd92a21a944a551bb878a009a8dcc4ed08a946de8848db2a36b009c25f8cf2a3670aec36e8705192e425e7ad9096a36305540a78398a35f0a0c2064f93829e013c05a43eb8aa23e4a1f4c3e907d628aa76ec2bb1db9161644888570b0946b62a28e81111e17ca558c57d00b62ac28d5cba70ab614cc4d75073833641ca8d4c75d0f95469e8a38792a34b153c05385a6a34706745404d2b80fa371206fc0df1a55468623c868ca31b0f3c25251839a0a2fa2127c15305820e6464c824f045d460649686b313a9452e8a591678c8a190c3e487c5006a1914321916703ae460c1619180a307075c18e91830b3a33da8b3c2c5006a075c851514ba29645dc8b38401080636128b3d177058a1f2c34290a2a297459c3e5909d230a31448c3914b0019459e20084030f8e459c6c2800d231a467e189868e90cb21941ba519d858600328cdc3a9191542562d49094a333072c18e5197880246562018034a32715ec5768080a32311cc50f518b869e462a86fd1770c8a437a8c7c2c3038e3c028c6c03508f6452a877c76721dd462e2019189813e0c6a8c3c47f001946160559150a1bf437c8bb51839e02428c8a89181a2f20032780c4031e0145fe240917d87ee0fe401a517ba2e61a3a8bcc47f0d1d45de054854f0b4d45d62a7854d001945ce3aa91718eae00d28b7c833100145b632280ab080600bc62886852296169c2a7800ca2d7131c859516985720d2462a516783aa00d43b38cb8a2cb1acc4984d8395a60dd42fb8d82a2c7) (q (ReplayFast.packedGroup 6 0x25ea9add35b139d517e56489d928bb25e44e7935b1d41516e4c2895515630e7419c82a9156151661fe945798b20032a2ad1e31d5d3bbe2638eeea78700849e148ab8aa222aaa29c55f28a3263421e89cea89f190491f544d813a0032a25cad312f1512603d8fee887f017c21f5447826a0582a22d2a31d5d510e820852b0a1e1b6aa20c2231f1150fe13e818103c150f607d800ca87716dc2ba5439898e00327f7c5451fdd50de51e87b2a86b0ce44a6543387ba0e741548bfea267152c8994ca981e632a484b543180f228f2807c54b0572354c8078d410c7218f457d542f914a375a899c5510aa644caa16c32716f550ae1158186a853048c09282ee98c7318c8a35427920a2b4c48d54258d2226e27b4c5b71ed1508e38293bca7fb06bc0be93fca68f0b1c9a35421992e5012a0fc2c7072d09fe13f8392a83b0aa44034ba38bda2e8c2f8541b90ba0c02a0cc21b0721505e298895c9a13325c3a88d08842b20f410a5415873a0ce4207541392f20aa44a4541181ba2ec27f4c2c31fd1503e2328cfea81b15142ba540b91ea33a2a04c35512314fe638393f8a80f394c3fe5405a76e501401a516b801645aaa02c751254d500e29785ee84bf0664110825ea8031d4401a53ff898e22929dec4bf1ebd420e16493bd210600d29fed097097e1b829fdc0f30be9425e15d9097004d4fe61de829d0446069412f53f781f2398c9e94c59858e31629fac2c927793bde1f28ef69baf43b46eb53c1898e4f029f7c2bb1eb64fba9f9c705097e149c226860b09f146ee9f78c9523754fc673787b2a7df0e4c1c880f327db088c0134fc391be1fe446a8ac9076e3f0c3d2426594a209927d9c3e50f753e5e1488f9687770eec7d94ff5849a3fd277bcfb51ded4fae75785b71b012de64a68b7913b94fa61a1834511fd4f9e03b8eaea7cb4f940d58a5119214f9612c8709034639bc25f90b2a7c729443d9533d916a274c99e86c891f322e447c53e18c0a180c3fe53df8bea048473c4a198b6e28629eec09b00194f5e03c82f49433151450c52719d9a4f5c0e89270a7b704842fa4c47a7a643b462353c38a8a4f0a9eccf4d17ea00329e1c07f27852ffe43188f706e61eec1058bfea7af060476647ff87520aa41b9415f82be1ffa9eac54b1805435e3de87b921ae1cdc99d53d3a1da2d929e8c4cb1efd4f3e232898ca47348e452e53cda75e48229c7c25924e64e3c64853cb953a274477f89d2a7930b1c1cc8289278f03e401a4f8985923e229e2cff303562942594cb290f754f0e876857ca7570aec07d93ab14b94f062388430a77f15442f785ed01e612ec01353bd81f6297473183930bea43b409684e90c414eee2a290ed0afa3c9c2ba4a319462003274ec7511d39321e8f68c86a77332f41ca5069a0d206b29dbc4c50e9e1b6a9dac6f3148d4ece2ba857d00fa170a9d8ce6321d94ebe260800ca75b130401a5051804a41429d5c5f509d23d6c9d4cae5072e09fc11753a7822627da9d2c25907a54e8e2a893a1806a03e42fa539f8766254a9cec3dd1b194b6600c92d8a7371e442f18e62a7333d6c15d9310a72f249c0de895ca72b2d9c4a75393909e40729b6d241057609349b653918c1a1f7a9c7d27f0bca4dfc37b8e62911b26c44a4888d121d4e3649a89fd13c226044a8891703220cec7075329a652488a9c5c9d9271341944bc536b85024daa534c3c314d14e1e5f389d2a70b23549c1cac92703494c4ec531591aa2b2498a537f858e087c1cc537da40a273a9bdc353264d4de63d985f31bc21e4c1c28f1ea5f74bec4e953778c7218f401a53758a361dc29b9c8eb11164b829b8c65313ed4a7e78f929ea6df0f5c4bd528ba5161ee2888c7b3088e44429b6cf5b07212e963de9361174a435a9b5c27d0d1d4da60e58288a6cf14c45b55365865a283a9b1c1d926954d8659289689ddf15446f08eef258600d2635c2c718d54d7e0948058a6bb0e1c3705335858e4cd29adc6ef13a54d6694387b8a6af03cc1e953558bda17bc27380f3004d4d4e1f18968a6a303e41cc534f87861eca9a6c2c90f254d2e28b851b0d1d4d2616391fb03a600d29a3c21f030d4d16153934392d64d063548920a67f27c449d86a313312f863748be119154cf632c89d0907f20fc40650d7a1ae25aa99dc3e312cd4ce645a86caa66f0ecc64553318f224cc299ac22b07314cce15d819b039247ea998c035038a47ea997c65313a547ee8fd8034a65b3d7c006532b8db64b0c3b95329919a4be44bd86a912454c9e97980ae8c9700cc32553258a8a4a8c2bc532383ae0c52990c96b1a6e248298fc545254646b4447803123c52f369618eef17994c7629889b0a637277449888c512994c662ad899ea62f23ac98ad30b13b14c4e4968e6112c54c4617982ed06b2020a987c7910be637846035265878e4992832d06515a54c3646a8ac9261541c68388ad2986b06f461a530b8f4a0e8c5b3893e9d573aac4435309813e00d2983c7a50f4230dc3748ad31301499615c8c030aa64992781cf0312f14c164e99303a51e4bc2980c315017e0c7297fc3dd12e536666cc87b8a51f1cfc4e8528b8f7a4a2c39f928ea5fb1eec4b183ed12f14bee64589d4a5f326040c58950a5ef013c006509ba13625426c6cd8d130d2aee2a58abaa5e7055c97952f5829e169a979c14f0be1363e6c789aca57f) (ReplayFast.packedGroup 6 0x154480f800caa533344a9493df27b154a666895232a5e529c15f8c070046008409087272a5217b2a97c5ef0bea41442748621219a1c9c09582ef057e54a690f866eaa4752743e58151249617bc2fa905109d21c9c3374b6d87462db429785530aa202c4a91952907aa4b443e58eed0eca00d400695310ce239e436980ed0be2049c0ad552987462db429795231e6615442a9952920c20f341b9837504160374a9787cb1dda1d9401a90612a520e8c1ba80dd13aa02c40ad800d02d2049c2f886d30ce254c60ce9312aa5f1f1c37186dd0bc239e4a96c12f0296059aa91d06125f623ac427880f0cb22524568891496db0e8c5b683d50f96548ca96952f2a623bb4a99c765006954c683092fb11d6213c5688948aa5f0f5c481552da93a03b407b93df1cf200343c9952b82fe19c2a91c3d50f9617bc2fa84e90c42145409395230eca1e4c01a815b00a202c25b6d52920c20e8c4ea837501ba2db2a94c86310b226c4a93c96321172e344874b6da0c20e8c2e385ef0bea17dc27486212616041447588e511de222c42f87f906e60dd44a489b11b4214c44078b6d0cb21974190908b108554961ad8dfeaa4717bc2fa84e9099653ec6125513855e0c84a8955218d4e2642a8fc34d2a2d54761d182a91fb92e36157832b1719542e1ee8fdca7174c4c4ea4747939e1d1c90250fd8d222752856c5f520a213a486690ad0c411d1e3e887469aeb35d447b4747a7161d1ca85854b13a227644cf897913b60f741d190fd1292504c4668fdd06b6243a87ec9db069a0d5c4b1892d186a215c87e85eeaa3716bc72585a0aa171d1c18f89d113b2273c4cf897913b626c432883dd0a62542c4a494132a33203c089550b869a0d644b19515121d1d1e9c589d9133e25e44ed83a307ba1d1c2a5950b1292504c7ee890f1b4a16cc4b185a106420224a89c11310b241727eec33700c60e961d281128e8f27444ed89cf0ca227644bc899f136214c4a8989492826348c40788f511d64bc45878ce9146a3ed478787470c623f72a89c9db13a2273c32895192a261e6aa8cc99f136214c44bc890f2a2a258ca8bd50918055456157887f10ae305aa89c9cf13a216eca88c6951319543e2988ce91a4623d2a53d50705de0bc490094a6aa1b0964013550b8f3616bc2a58c0329c9542615c85530aa23cd4a688c38aa0f012408e8082a717414486685f70b8e27444ec89cf133e25e44ed938b289619441d183dd20e2141447588e50e8e222c42f950528260abc4b1834d14c554161ba880f027e14c431955038b663fea531c2a50f1a298c17755018d4624baa7fc9b30d5224a2a7ec6a9123d53ee0048553297a17d2a7cc0a91dc953de1ce8a84a9eb23344be47f78fee156aa79c6a7131953c63e989d4a9df273c34b892ca9db0abc0de94eb86522eda205c7d30572300c2a98551081600343878a3d0f5e3d5c177817b00f23cd219dc3230676240a44cc8991e7143f606e90fca4ab49544c254e98a62504c40754e7887a264aa72c54b0bde17b47e49234a9c74be44ff54e18bea229402a80fd257300c495c54df89ee1caaa6ed49d0f95536e943872f13f153660908c06a9af0af480f52718e6e41d2727d2c7118d102e15c9271151e393c0aa91ed08153aee03e83590b723aeaa6acbb50601534e1578962a8372df4048832f2836225aa68c17b0019385670a8928a99b152ca6685a09e073c0c4e954cf801202b294cd29912e953362cf8fc92175424e8498956a997269439f89aca9930c8c4a950bb8bda42ec2fa481b807214c41d187a511d6222c47282a916de0194403865d0fd21f9441488011036039c37c886501314a9652885e10e224a9221fc065087d531e4b68865855e0e8c75083d710c9531638f81a10ce9530e52887ad298306ac33a54bf92f22dd44a454bd8a2a132a56eceaf27862b3c56e87b2a97725ac61a8934a97327a44b48c35126552de56787b30cea09641e5526183524982a5ac06f001952ce3069454a9630cb44b454af989e1eca910c031244152b620087caa95700c400484c101fa17d2a54cc910bde529e12c811f004d369e6d38a96a7d74faca064843881e1044131813310852db64ae893d16da240aa52c4bf0db5505652885e11149421e4bc894905522dd41ce941503120dcc1459086a94729443d894a1834a4bb2a4fc5190a2a10c4006549d806200bc3b74cb78ec632daa4dc659283942fe28c90be972b013c5ca85f509d217ba9efc3eb20a24f7aa4cc24d14914f7e26383eb27be45aaa4bc9d5292b2634a49c69b13a1338e32c8ce29adb183c8768e791ada093436e5491898a2292a39ce7928e5523e26288cea1630abc858548d8dea3a82827c7a10f4a0e8c8274ef3855e3bca965d1d9259625aaa45c985135626f44b78531055e201aa44c02309ee2e8aa37d46f13d9521e1ff800d27eb154c9fa54858e2e1c8c07993d2a907234c58f9481931a26c44e89367133d51fe0a38034a8fb06ac87693b2a8f713a42fa54798e9a1c04a3954778bee512a873c2b921cd51d65b28eaf02a2478aa2ad45516c951ce8f686dd1e3a19d29edc4c528e24f6c51d542f898a50baa38cc97276d51be61a896ca8db0e8c56488611d420dcc3728dd4a8d7170c2bd53b18bbe4ec2a34c0090995519e75788c705e2067c8765465946a2522a31c9d313b230544e754619d42))) (q (ReplayFast.packedGroup 6 0x415c4ea840b12f246768ce89d08817026466c8bff069a0ae4a84840b294617bc2f69507097e39bc177519d93621cdcaa65077aaaa2ffc04c8cd920ae41dc92a8b0b8e1219bc227944313aa25e48f787090cde19c40c484450866549c6f794d1233a1e4c79a913b06a21e6444f84a9161614647335527933e2fcc47b89b11116213c4a48ad7120654761ce8bc2a4ab54948f05077aaaa415c4e889d5139e25e439b8651133e35d44a44ee78e124f943384cd9a0ae2ffc83b8cd90a9616cc58d85a10b3e53341ad835908e211d4773932899b341dc92a905719b20d4c3cd85bb2a765474a8fd1c913a1547615c8f592a3a06a4772809b001a154460151c9a39227526b1c3dd17e6358c5d854038aa61544a8d819d001933664e8907719b20d646ff940320ae336492a951d03524f7aa8ed51b0bda48c4339551b8aa22a02a01d05720ee547466c52cba59623d297fc69d127533664bc905717fe276c9439549273a2fcc33288f711ea213c42c886125fe25344b3839d1f2a3ce45e1816d19b14bfe82b8bff13b64a1c5f988f510c24e74830925525fe26dc4a28659176221fc06e9402a5ff2ffc82b89db250e2fcc47b9061133e14c4a9e5077a4aa02645ff90572a3e152c2f785ed2a3612b483b904d023e1ecc62f86e5060e2eec4ed89d5250e274497f87bb11ea22d467189d2a5ff1a6c97f50778b4241dc2d3551faa4e547ca9dc9791362415caaa899f2ab654ec4e8555b87ba47c4a7488f6aaab2ffc4ed552792f226c45ff9057273a5554a9391f0aab31ebc6508e6eaaab26fc4f8891d13f2363c4b886592aa9546e2a5951b29c94b9e9738966aaaf266c4848b8d12b955561578e6b1719554eaa987b3023e0f2aaa9c4eb0e4954761ac89d51bfe472634891c8a4ab547404c87ad14a24954aa8c1ab0ce1553e34889ceaa9b2fcca93c8f710b2549aa8ed25501321eb45288bff12f22334a7ac1a70ce135d61548bf31aea26c2a71d4e3119a5474a7a5549a50e277c8308bf311ee203ca94d31d133d49564e7920520af1f4c04c4c73a9de27425ffc7cd01311d1e639899a81332ffc04c854b0e8e1e64a668c630f253b9ea9490ba8e8f2ffc04c87470f3253326d2d4dd133d1d1e5ff831f0132152c3a385af0b42167c044847508e236943ed90bb2a521e4c152830700a200340bf81830ce619c424986e50e1a1b4c3e583d51dce080c82b925520ae2744aa4898112b2248c1d981bd052a2262aa4cea111d623bc42c87f905fa4c82a94c88f2a8e132a6d2c0990b5e1f446d289d8a533152c2d087010f2619c4028817f001936965ff80990a96168404492991b4a0d44a89c9db20fa062ca6e8974a5334a641ad91e0a533276ca6e89751286257494c9512a7bf4f7c351869b12694f7e4c9869d124942ce4b78c3512712ffe3a3809917764f7ca9487db21661e6c2d980170a9625e44ed89d3260623dc42c954905722ffaaa4c9d12a2e54d64b18c35125954a69ef80990e8e1e6c2d9854b0fa254a29efc0990f3616cc4cf93df13b25376a6e8978a7bf276404c87d1133e1e6c2d9954927be54d44bc53df8e8e02642a593deaa9737bc8ce8792aa9302644cf879b0b662eeca7285f712f241841d1930b11d6213ca988948aa8f13ac3374b8f83524bb229ec53d171d3d660d18f58aa8b13cc337554397aa55065818b6e9d5b018c1928eac995716ec65555379472258a781d5371e05547634e8922aa2f06a41ab8f590412081414d81e0a867018c445884f15ae34f416c4f038e0219bc3388b6da46237ca40ec3dd2a39206e190832b120102664ec89d12a821f6c4bc874716da206c859954128660bdc1a6879b0b7e02dc4cf89b113b626344e985311e06119439f954311ee41d483882b716421bc4379860526ce162c3f78631103a0262a19d0b3133e26c44b18531055e550a859c7010cde19c491881ab034642ca40dd5410fb62db4aa089790e8e545c17b83a32a1602dc4cf89b1282625244ed898d0a62550c38086712866062440d554393b63c0c4e9866311e9545e4bc88cd133e545ca9bc7010cde19c491881a7033a42ca694d2310cdd206e2328531109e2c8440782d726ce162c32d865d00be050c694443b88ca14c4985953711d610ec21a888b16422e749b3858b0286206aaa0cb6d0fa254fe4c6869b13a954f6407953b8cb2274aa9cc1a31501545691890ada5863c743704b6d92f254e497d953916da0d3415c950917ff529c85685ee96db1d1c5b6899f0fb6243c4d889db12c614c41d183d72a2a2e34157865910b2274c3808bfeaa7325e45b688cd2a4a542aa8bd0610746545c3d189b112c6274c29889db07ae19644078e1caa2f23ac4728a9d1e06363c4fc8659101d542e4cf94dd921e504c1d189492a16276a97dc3591bfd2db64bc87d10e8e2db4a8b83a3133e4094a9c85530aa24beca6e94d11e6a44ec3cc8e71089e19b4a218cb7091612a2a6ec6730ce210cc37293730f454bee97d88eb11164b8421986730cde096c39384eb09ee52248f494dcaa7354d49efd3df249154d61d192fb11d6213c4a483a3055254c6568890eaa2f0d346ff9516a03f50744724b6d8fa21d1c4cf901f0f3654d4a988f5316da0d6c9c5553798224c2aa9acb5f0a56143ca975531895212ac73385192a5f48843e5501f8e8e1f444cf85bb0f322db4a9487910aa6) (q (ReplayFast.packedGroup 6 0x274c6368b27171146762fb89d30bda1cfc2568a74a2bb13149fd9470a1170a9c82d4f03805e03e42f785f509d232f48288621072e04ac8418e1b0996002c1174e1b898e08ac0064d75a84a26ca68fc2af1a3d030606089d6969706a44fccf5907b70824102827703c10a4e445855c818327444bc80c10cb2194414983db13f225243ed89cf1dce274a4fcc3db12921f3404c86410c7e188c4d8899f13f20d3415c8c031bde15448f3929a93f319643c5896313a600d44ec83d70eca51b46ba885721150f6e32880990c461f443258c3b12921f4c4e783db069a0ae47e88f5921b2076a1edc651139e19641ed8adb13b6258ca76892c87b71b9438089f720ce27e2060c9d112f20264149899f01823c0c3258c3b07b6386c4a289b9069a2b5434889b30d361a747ac898b12521f6c7a68b4a9c373c0c04c864b1876188c4a48ad50112276c70d8ce89697055c32580350a2651f4a518f0b0be50f6e149899f01823c0c04c862307b625144df89b912be435c47b8859186a24a48e48b4a87b70a4c4cf8f030132188c1ed89db12c624b48e982af29d50f6e1498099133e0304781862322ba276c4b1919d055e51f41ed51c986ae026432581a91eb2078410082a104ae2b6a8aec9ff2596435a781c7cd1e053e2e200915c975f2ea45d78b8c9e07026431180c11e060264320863f129200d44ea840122ba3dae34e892c97a32a94564887f17a2298a781c9d91e0626c429894d3279e307a781d38b1362252455185bb12c614c45c2890e818302643e887d30c9630ec31189491e062b540ab80350a1a146c4ec8ad51fa20ae41a689b11ed6263434a879b139e16fc7ac80c103b606a492d4f6b8a6202243cd85bb0b123e2c448817b1592076c75081eb1ed53c0e3118f0325f626c4a6983da9e07243c4d88531170a258a149c29313ad2c2e4f3870913f120461218e9a87b714c4408887f108e23d49b38ce913310a4ea2483db13a225e414989b0914f1c24205843b9e3a1b72149c293059a10ec46687890cb2194431187db114e51f48e4907713a5229e16689db139e27545f8898d1616274a302c9db17e2263221dc2930cb219443e982cd119a10eca3e89cf1e06274a21dc2cd2a162762149c7cd0fa2267c320863f0c4625e44d885c7114e00d44ec86590f160b342e389d513a61d946ba9025131a0a4c302843a9aeb4e2c4b1835b07ae37fca36898d11224d9a453c9d91362275448782930c0a550a1edc9d112f2229c4cf83db1ae951f62dd80131a06193c0ab814d18e935d64ed89d50e6e35d298ec55905a50f6ea2483db26271f344ec5271866e240a453d44907b6229c3e9898495a71c048f648a7a892229c1ed86230fa21f4c4de950f1409229e1ed87d313550f6e4bc88a70c46267c1ed89b1055214c443f89d511224d9c4c690251bfe0d6c9894ab38012002c1654a9789e214aa453c9790c460aa43e8899f136214c440788f70c6b33a44ed43dba63a0e8c1548807109654c2149c65d0cb61964328853107b61be414983ab11d623b44728b211186217c33d858b0b0e228c93886349147141427e87768c6b050c31a88a3114e209c3f88a9707b22ec21edc39d05522b4c301883307b6212c1ee8ab295a70e74154853116ce23ac472888b1642217c6d087e91052210410b8a9701ce04fc2c443db873a0aa429888330fde1ff4425884f105620f43f0885f163e23ac10b8a971b5e14041ed48338ffa20043f0883300be0b4c16b8335032d0f6e1ce87a315a61384154947d027e0f6c5d8547d8c6a228c45387e70fe20f646e8545980ca1572a24c09913ad366e2998d9a9fbb0ecc7ee43ad87560eb295dc0132575490e3849242a1f7001c87d4ead854e3ab2a21c54b2a114fae00393ea95bb530c56e424f82b2093a775c5331dd5491e3ba92469dc3150477050a3858a428a6b5c5051ad52ff68898bfca4cb00849324ca99952009aa06c54528f92e963da8ba4a10703ec84148998642226287dd0fb020137b61968dec9b3f11a46cf53eb858a53e29edc60d27d54ea615d93a8a42700bc909424f805e093a8a1c2bb2285397e15d8e5e9f2b0b347ca53d58c7e4f6a518cf4d14614db6012936ca63f15cc98f523f82b248fa8fdc2c723f54f0600591a2a76f002c85a50bd8c7642f2806c2a920194176153905c9b13075c6c44c638f22318a9cec60f2891403e1a5900e9a13008468452a98eca5162923c67929b547be2a893c0a2ab0aa49545127a48e0faa87cc2bd224d3b8612e8ee0a1b7152487c50a589ee436a813c549204d415e0eb8d849e770d9c9ce4f238c1a50322cac5170b29336615e915497ff00cc85245998b323cea563c4271e45150612e854088171c2433843078e024eda12fc03b042d07f6741930a813302645ff905719b2102c2a581fd1dce334418394cd0f324f54a728a510f621eb412f89d129de00340d282bf05d90c1e2a585af0b421e6c85d8f5320820f3c25541fd92f2274482b809919b2102c0fe94cd0b6655544ea8737133e2524a09890f073a2fcc5638ad084bf152c1f584c722d6317c30994e083fb152c2d785a10b3e1e6c85d847120820c1c1e78d7d2276030c1ae8e4b03fa17bc52887b10f5a097c006805118bd0c1e384867118be0144183817f0595102e82b809919b2102ca8f90778e1219bca8a8670881741dc97d90772aaa) (ReplayFast.packedGroup 6 0x5124a72863d02ce51f456783c511f551f633787b30892444aa24c61314a22b3ca7a54338f324582a12c54b0f260b241638bf90f3600341ad8085284618f40b380ad0b4610943378acf0f5e1eb447d54238a96167c2d0842b2807392c2fa53fd84b206d29e7c27b040d4ef612e83d29673028c59c513389ea117225ac4b526f93dae3d89113097e3dfa39dcafb063112d63ed84b50e12444c39d87b298331ce493f44b598323d3425a4c198e164ef22f5c5eb13611cfe0d491c68bd717ac60c8c728bd74f3c3e8899f13a217ac9e787d31ed644cc2988c1913be1e5406089cf13b6274c4b189d907c61cfc37787bb244e23d415982b1159222d43d087a31f6a3c3c36485f70c060e6c40084ad1efe43e43f48417001944ce4e885eb18320d5c4e7879501821a544c68dff22654fbe4e789d30dde276289ed13d13b94f8e1fd8fe8a79f30649be53c585661fa29ccce9d13e14e3e4e789d526bf1aa4496532d8d225482939c9dd13c244f634e892e9ed71e5406085eb227a3dac8d9c2bb045649cc8d9874f006a03e41cb94231eb54cae14f8786a5ff0fe40528ad494ab14c452a52738ea208a48d9513d98321e54060913d1d921f348ce940299530f046549441001932a65288ff30e1e32a289ecc190f2a03042f58f6b0fb608ac00382bb07823d8c87c839701e628f4988927327f93dae3ca80c10bd60aec3c98fa72279306660c87d11ed5491e3209486a3cf1c5462d4f6b8f2a03042f58c191ed62c3c15d87930aa63d340d191e6a12f008c84b51e78ce219cc27a9399212f00843934f6b85763b243c98fa71c36154c8f381df001a387e15d81a3285530663ca80c10bd6306470f9247057649ec7b5800b03462a0c0119263077e03cc84b8ae5044a103401884cb23d13dae93d8f6b24d549ee01081ab150549ae7ad802701e64ea27b5c7151ed549664e8892d0d4626327b5c66f09ce3daa923c7950182479e1a68f5917f237bc7a54e9da5fe27fa60cc795018217ac58782bb1832387c1838d4d0e023a7433881a30356479c9f78f5b004e49642068c99001a154c0399082a3cf12fc7b5c44909e63c567bf800c9c3f17ac3ca80c1161e1f6a5e6c3591a5112d638584bf25864cac5e6926b096a17d407d932c9c370d5c86c4d2985763d6c7ae82ef035601e40134c19869a37bc7d38f5900192c3e15d83c10f9a29645878c190f5a184c52893c52622154c07d8f8915be086c93d867698330f047f98acf0e3a1c7c079909715be397c112840d02b200c46114b0f94b20f0415d834d1eb20bb49e28acf01e6397a52cc709278a19c22f5c5eb13611cee528822324fe49cc39cc5e5072917ae2f589d08d0710641558d248bd7267c52c8795018217ac3418949161e276c9c589d907661cb4a12873b0e7229b451a88eb11ca213c42c8c1912c60b041fd8def1f4e515a60cc531054e0c8475f880705a6203432d865d1c3d2c3e39687370e7e27544e98701060e19c474e86db0dba00d412680f91c3646d42a982c91e0632640ab935e961702542c546838e5a1f4c3e68b0b13fe4a1c384868296171f343e9872d0cca1cbc39b924716161a0e3418d290db51a0e38487cd081619bc222844f271e444c9f145eb8d0623dc475899f14b225243ca80c10bd6276c3e689d9146a50949c545eb8f2a030478a87b90f762c3c31183d507c60f944b18a2b058230644ec93f516ce28d47da85f709c21b943f382370de64efc4e9800d0f263d7c2f5933498331e5406087bb07c6258c3e989d523ce3daa5f5ce63045d2e8616083148d0725249e7943311622c844cf85310f2a030434e869b125a2fac233865b0d06203c0db82a712c630645d04beb93b61e5406088590a6251244b18d9f17d551264c69025226550ce4a487cd13b24f3c52c899f07661a7434d892d131a549448783372865509637286e913a63b2465b9403a47200d29e7c9492716267c52c93cf2806216429883b313b624b440883350d46258c4c690252866243a9e7d38b133e29643ca80c1279e500e4ea93fb8fa627629e7c8590a62276c408896323cf0d443cd91330b76500c5fc4811854e0c8440891e6a7171f444ea52cb8eea1f6a899cbf906a244ca5d0c2c117412fae15383e306422faa91cc3ff2409296652c89ce9d9348e416480fb1d91481607c93352551296652c9204a55300bc32094872537131c9d152398eca08a495491c9898e1b8a8cec63f1dda13143b18a7d1e9a48242fa905129be0e3436f4caba0a2537a52cc7d3129227644d887d113b64a6c4cf89cf0a6200cc01887950182274432891e712c60b0452c85f724724b2c8e489d30e7e29d434a84ad131a1a5c496862306a217dc8ce85f1190203cc0b28cab22654b2e262874f1f4e29f4006529b92921e5406087d12536192c327815302ae056431192cb13b14d9e1648c991cc640e402c503785820c5c81b831ca597276c4d8899f139e2744298865123924cd48f3896305820c5c18e835103b54a6e4a489d91362267c3e889db139e1e5406089d10a6219441d991e712c60b0494d89d31f4e29642fb8a5d001a08ac8be839918b203e4a0052b38f7a1ee41ea872d18b129662988b6711d6222c5b7890f06a637fc52c898ca5370b0439f8b89220a23941058a9d0d2e1eec49683d5073203e495951e7854e0f8c19095189b83370451a51c98766))))) (q (q (q (ReplayFast.packedGroup 6 0x444c63d54e3a89207249035331806655747bd9330a8bf145428886869ef71844528911327362fe47bd533194ba17b42a894d12a35443e34485190d152db6a2f910f0cdd1ce65b6933129c6296439c54e3a8fa2944859939b29c551f6aaf80f3159e19bca3e87b28e731c2420595630f62227c39c86e0a6635124ab1955f01f203cc01a8acf266219bc80c923aaac71c24648866f28fb113c8894b6d80da5574ab1947d14b22db2ab1c06d0c2229449cd8bf92166115490a93b6a8fb2974aaf80f3159e19c4337947d242a5586a68868aaabf17c461184e72a8d2db6384840b16da19baaaed3c12892297400693bf0e3e51f2938c81b24e1556e2fa838b0f2555561fe8034aa9b0d6c818503d86a240f29e4c51109454d5e16393c907220e6412a9356aa8355043d0554984a23e22aa1c9eb2a4627caa9ac69d1265548e32c86caaa1354244f25519897613e2a8bc1bd19654cc601780331e9a06749985513854e3472a80d0972779539651894cb888a0032586c2c91619517e3398d47113e517aa01d16103c2067463d8f2104112d165a29403131d517e1638390a8673d6c1c0854109d617c2a0bc2bb15ca0e4407980fb1fea4c42a01d50113b931be63787bca6770a7c125825507214afe12d81b2936f26dc4a289b314ea26f2954c251277a0e5a911c00b1a8d481652e822504364efc0064a4ba166292c33751d1a82e257a6bacd751369402e153900aa16719cc12d866e9f5f0a9c1908eb69f03154c9a645eb813203e49fa9335001902660178031253501b62f5854b00da18ec04c8f810b5e474423a84710f9a1f44859803507fa4fd47d74f8180da1f447c050b3806229841ff920529393e06a8f85eb00da18ec04c854b0f9a40647e794e520a23e0491190b3257e4aa401a50b38bd601b431d80990f9a539482890b2a57f152c3c98eed07162302911c7cd1d9242ce5dc90b29f0317ac036863b01323f3c2a590190f9a540c7e4801724463e0401981e128653e0601a83fd18c240bc13d8f80a447406401892a92a4541ee4a6907b129547be01180210e55477e14286e2a38b532c4d150b38a9640643c982bb035a19c25dcc4f70e4d2eb64aa896f054e25544b7891b064a2ee239dc0a306a61cec6a044b58536072c103406d80da02643118bad096a27444ed8cdd11ee216483ed53512f13f768598984896b2eb425a85eb1546540c1ab85af1fb9403ea2f88f49fbb005c5a58da5a67627425d6c4b50bd601b404c863d0c720d34a8c85970f3512d62f5806d0132188c25a8bad0fa63694a8191df2446233483e892312b23b1c66e4da59fba276a5d6c5eb00da12d43e98bad23be369481295129b4b01b48ef85eb003236942d9900e975b540c6d289d880db17ac2a58bf72a86500c25a85eb0b5e1e6c95f835d175a31cc3e985af0a96471431c863d00da406400684451a8d01b62a582c901f6027401a805900da1c8c13f8cbd274a3dfc447867684ff09fc1cb51c58b42167c04e84711f5f40640064bad8bd6500c2d784b50f36550c95f835d0fa6152ca8b901923de188c5d68faf238947be2a5903f0b4247bca2655439f9e17aaa9ec9d10d4624b2a01d2bf24b13ebe4b1892d1f5e252295fc9db0bd612d495f85af1546540c7e0940298d300340568c68aa774d6c3d155278dde273aa85c54b246a17d298ec2a707660f8c1908abd1592213443f931d0f494afe4e892bf267754444e752bf93b617ac25a95030fa63f3c95f85af15463f7281ad03526761ef2a11c54b0b3e1684a1184752a15545e6a694e38f2611147aa4fc98a963f22a01c7d31fb93f262cf85a11f92500a95fc4b50fa617ac7e79503002e545c7eec99f13b2258c487894907c60a9c7ee503598da4d82672c7230cdd12d66728c7319ca4e6467294e3002a40d42f584b5013218e431192bf11ee216445891e113a2549c2d787db1dce25e4a5c953108be474c57855318952129c276852aa9c712d4a938ce525f6538aa93cb0f19cb40d425a80990c4617ac67285af15464184a8189db257e536e47b884f15a325e44cf890f12920e745684ce58fb640d425a80990c46536ca8f801720ee3394a7bc357169533964bc89db12c6243c4a48ce507ba53daa90c353163540d681a85eb096a026431e86392a42165c8f09519aa322a3aa90d035096a2b0c8f0500fa01e028c1a993eb23b540d62f590350b5e3f0281ac3510bd612d404c863d0c723f042d98597002e40d2a8ccafb15a940d601a81cb206a0c6a25ac4b50fb554564ea89d913a64cdc4a4550f845e0e52a85ce4b20bf17d482f85eeaa1327f43548938a9f3273ca7989d4a9db17b428e86110a5912d625a937ca0934124a76503d85820fdc81e54ed93d653ae3548930a9c30c84194891ea9b7540c2f554d390b2528e4b183e32945530e3d984f92225528e4a48b7b86422dea9bcc61314a22d645678bfd834e19da47dc2a7129112d62f588fb096a16bc587d3df13a112d62f584b511f62c3c2a58793058e0b24a51863917fa152c3c982c9058e00345879379159e03cc2f9888f1a8d2ff647d85eb0a961e4c16482c7161e2fe4a519377054a12d43088a5117fa177c10d83950f360f5418f89d513b629b44b191d319654de69bc87b30976444aa51c54b001a167ca12c4251a8d23ee2f5854b0f260b245fc8b0f284a16cc2d780851eaa) (q (ReplayFast.packedGroup 6 0x1c1ab819b14d54ce616386870d161cb40bd8181072e0e6c1df8a83136f276c3dd88f5159254ec4ec477d8dce11648be85eb0fa60b1c0368f7b1e06152c07c937b00160f549d28397041605f40c0868b0d12120c396877d136e276a3bec6890e5a1df44ed89cf0f76274c4ec88f50dde194c99c477d8d121a2c339867109261df410153a5997a308c65dc02319754dee37382c70bd61f4c036845907aa46cc3a5822b19ea420c34486dd01e645f40db86e5072e0e6c9bd5371a6e2258a9bdc9d90f46258c475885926e33ce44a449b792c624b44ec89491d8e1eea373c06d0bd63d34373875528be1a1c2fa847d28791b9e2f587d308b201b47bd815501f21b9c1ea8bf71e06492c2fa85ef054a0b2425685f7001a10ac3438abb0e5a267c8ae89db0f7626dc4e788f711ea14c4407866726e145763bc866e8dcf1f4c3738f4d22b91b9e03686e71ef54d0e8288621045e04b47c45083898a4d0a2f5d0830bd600cc018845900da4dae206935383aa443a9a1c75f14f949f693e85f0a54b14542888b9aa4fb0b1c3088a512226430610f8396a10711642f58f4d006600c493e4be5a8f62f922f5c5eb0fb53c0e5fb8f028dcf03e404c800d0aa61b9a7bdd4e515f629c434446e797ee17bc2fa8cbd09d2131c310800d02560b2413f90828bd7116403685eb058e1e4c7bd87310d122bec07c86e68e630a1c3b846e780da11642f582c70f263dec8be83d5036e07240c0839707360f0488986112abe17c425686e713fe255c4b885e312751b9e4e789d513a61cc4373865311f31b2447c87ba9ef70b1c86092a504561ecc1cb80f3147917ae7c0800d0aa21e4c518838b0c2617d4ab0842b2a99116603684591ef6152c59a90190bd53dee22c87d327ea01b47bd803100661d54887902b0d0e11f400694d1058e31640e481d5030231ec1cc80f30736117c99d8c430e464ef43c9852f13b254ec475888b1642267ca29805b05e20d644d8896322b32df44874f7b8fa64fd403685eb00160b1c5ae9205006a1d2c07c8e6307260e640be81810d16120c7bd8023025a308a7bdc3d31fa229ac1ac8eab81622d360b4815a94d737fc61c45eb8fa64fd403685eb001a1544518873908564e8c2fa875701e61a24310827709ee13bc3c34a318bda17bc07c94e5145f10ac00645eba7ea17ac64b800d01e63d3455747398fa64144036868b0d0e00343ab902f0aa208bc07c8bf72771116e23e8a2e88b301b439c84590a96116c51893f5195640fc5a68cb114d52d3603684590a9628c49fa8739207e116c65585eb14d74064828800d230e10c427486211e5a4dac1174a3180da116422d854b0e7228c4240859f0b5e4e92518c6111832317c5f282c7230e553222dc54b14ba17bc3c98bf9058e461c91a445994d600cc018873900da116423b902b0a1e116c75593f51462002c5118b4d218d28c67a6903f14613aae22d85f700da29ac019803108b240ac396910f036e517c23b861314a23dec0b2939b1982288c3c985f51f260a9416482bb18ea28c42199159135a26fc4b8891d174e206c0488eaaa2b3258c44cc81b2665116e535806d006600c422c902b0a1e1d7c88781b728be11dc39c8a5d2ada17b47aa800d0a5e4dec63d8a230736431c22d84f511323fcc3ed4899913255944ff4899939e4d0c44c865322b20a9ca7e8950a2b321fc42b94e11d3522664a789f326a624cc2f1c29511311166535873900da11642fb9159274a47d44ed89d90f42273c47688b9282e11f47aa87930a5e178c1cc820b13aa26346078a7b1349505e39c93a500da45644ec93f5006600c4a0b8551275a40fc21854179eaa00343c985e307260e641cd820b03021a3c396910513a54e96036803300621844528845d27361e4c16382c91eaa527c23e93ad29d945666588c1919551166535873900da2974a2b956d001a1164ab38721274a55bc8ac851109f23d6ca0b53a58e7201b453594570e4255b422c8a5d001a3d54ab791590a2213e42f880f3004e087c1c893a5268e07245a3556f80da288c5a3556d806600c42a893ad0bd9559e0368a6b14ba1ce400684592ace4564288956d2985505e87c9416aadb443c3d78c7aaad70a9c4b1537b83aa2e6c62883150a2a4deaab3c06d14ba29ac006873908b2443ca2f868718f6143c3d794c2aacb24ec35489e6a8af29743af83eb28ad17ae2f58f11006929ae53587daaa9b1a2c34382850ee1542e0e6868aa6bb11cc9db4a6b8e7229ac9c753519b2a276a999c3e31965481634481d303024d4401a51bb925a3ab635489ce94d7559c0368a6b14a24e6c3c98c191eaa11ccab2868b039a4e8a60cc611222629443098a3d04463062535c06d1982559c52e8a6b23761e442a8800d03921a243b8802f240a09ec99983912a9a0e6c4cf89db136225244b1890f07c63ab28ddc7930bda17bca858f5494d729ac3c891bb0e1e12fc3d9935d0be129ae3c9826514d655a638887b299830d4466055678e7253e2ab2ca51085617943438a690ee153cea7989ceaac727544e786e713a5558651e8bdeaa1710ac07c94e58d1640bc34354e38906288c006473980da1ce42a58fcf20321e4c164800d230e1a2c343950b276e073428a84c70ee11ce639c87daa663120cab08a808e7301b439c80310066443ca2f933108ee40ac28794e31ef6431c52e844f29ca) (ReplayFast.packedGroup 6 0xb1402382350c7e190401a8401252908d6004854520be00cc3e8823505461c849155599869a0d4c1fd82c10f321514791857523264ec49fa558b8a8a379c7eb80172b32300c6f7800d0896351cac2958aab331514aba8de72b32345c3cd856d1bc24824aced21529c956662a295751fae2fe400b95990c7e19043e2959ba0de00d2accc5452aea379c89687cd0fa21c84acb82a318060f34623920f846a483aacad59520a5565e0e79160ab2b4eb4952800cab2724e44f2898512aa0a540c8839d05522be2733ce672a615646785831cab1f0b049d8558d866a23faac5cc47034e082412b8676988f151462355898a8a2fe2ac3c5b91f59561631f86410f9200d40e5831b062a0b1466b55838a8a300aac0c0bf0f353ebe1d98fae9c17258c4a48a458766291415383211c1555fe212928caaeb1514abf95612ae955fe3e8937caa9f553c4ea557d8c7e1d8ca17557b82ca048c0938578aaf3382c5225577a4423bb2abac7d1292d54ae07680f71cf254ac16553cf806a40bc9e7557380e215eaab8c5b9202533fe4ec956f2acd16164758ac91642161467f556f93aa1bd44e755679362258c4bc890f171a55961d188e710ad55862da90aaaa771ba44e955159362258c4bc890f2a2a546e7088b8caa1f16d4551547ba0c223ac427947b12913b067608948a9db539c83088eb109e3a3e7478948915722ac9f3800ca9cf3a84522893ea91f345c371531ba63625f2a3dc3b305a1514e7988394a867112c6a353d18ec23d229dcc75f291d4d9e24194e4a68b2a046a381ad004a11529a1c1cf06a240cc62a5247a8be10aca7252058aa2131c82951b58dca19bc8fa4cf78ec21b8a65ec9811a1625aa1c0c06d08b20e04018864107fe03e48d487cd27ea302c00582c70f260e4c1cc854b274a06041df8fd11d564bec241868a981703e41ff8641005e00c49238beb0aa20aec2f793a520a2543a1c0c4590fa21164036838105820fec67b8c0b001203ec65e83930c7e00d43e691531d920d346444cf783aa45443444c0b8702116403691b50c7e00d43b4906e974b002c01a84830ed233da1c0c459070218fc0368ed7181600d41fe8ba4a3a32e744d84ed7858e00d48fc8769240932060e68d46981711643e68459070218ec9a180b50c7e01b401a876907fa3d34006868708561a249b58bf7039a006476b8c8118153b5e9dc85f2990303cc64091d11cfa3b5a9a1c459070218fc0368035259b1da400684730d0d0e0622c806d0f5632f41c05083a852059265ec06d08b21eac003855301f6297401a85f5098a12dc3e693428f570ff484e438180da46d422c80350ece443ca2f87cb205605ec1c0951b2ab50e068da803500da11643b3902b0f960f54887818102f607243e6908328be0b1c65e87930a5e0e042f883970bee0e6c966835905e2016c4e7899f23ea2754a29888b11d61eac3538996a59b47d461c831f13b21eac47588ef11161fe44cf855b268a2784966840ea68b539c99ccc0f13190e060798381262132f68da803500da11643b38687090202d488781c9205600640c087cd28be0b1c6058cbd01e632048e881651dad32f62f88cbd072d47460798c8102ca034a605c5bf181546d622c806d22bb00347c08f7b213a00d27c0c76708fa1a1a173c2e70f35322665d8cbd27a1306642c8b7a97b3294465e4bc9a68a0b4a53dc02f001a0b245f54a7596ba00d239ccbc90f711176279845c88b31164311806d14f61f4c7818739058e2d7401a80f902b232641cc9335240a0e6c0be872d13b61ee447a8ac913b254ec5ec87a28e7301b422c8a7b1e061f4c3118f4d17ee1ce43a58d65119e1a2422f91b5036e03cc53a863d26ce00342638de10db617dc65e86e519320b0460c89bf1b1e255c50285871912291260ccf4b11ee23d442c8b2115922b8c3d08c189e972c944b14ae392be47442c34a759ef650cc01a473980da29ec7a68bf70fa61164571802f01f24d9c0068739085637848288cbd045e3a5a39cc06d08b229ec57180f902b2093c3e98f4d17ee4d9c78186230d0e1a2c39c872d036e17cc2568d6922ba276c3dc88f711ea21645648963183254ec8ff894914ea274a60ccff912a92b8e7818f7b15c6003401a8ba5a6d62c32571cf030012515a53dc45900da4ce453d82c70f26179ca3d802f02b24cd43b8920494f73e047a587db1f024ce422c94ed01f205640068a7b18322b8a53dc7db17f2116499c94ed0c7a01b47c0800d005e188c3b8954d0d12117c21581d91bc2512430891131d2e082c4ed8ba5139e23dc47a8b21116a53f453d89d2a9fb26e48ec8586a9db01b47c0945708b1527e3b88688a8f700d41128f7b0731515e327918729c94d9e0ab815926cd2fae5f58398a8671d8411486e3161a50e29bdc27b04ee1a224ffc9ff13ce1a9c4cc536b84fa0a04344533988b201b4781c5170a361a1a5f2c94b11d326cc4b288e9122129ae4df895712e223a448e49b7a9fe26e2467c2230e0e1b723bec6a712811b9e00684c7119d17ae07d8be514b9116603685eb08b21b9c5ae877d00624daa3bed37b00da17ac3738b5d058e002c3e9845907aa3dec07c8f030a961df499c848314d6505ca2b8f5b077a50cc293829f136e1a143c349b787361a2439689b6a8af0b1c003839702fa4c4401192631845505e8f3955f03461884095924094d7))) (q (ReplayFast.packedGroup 6 0x5682a35c7cb2b7a10040e780350a221a32922c3310f964e340d88545217617d4922815123c60154ade9141069e51aaaded5b108094ece198938d0a8a17b468b94750f961d4c9c68331036215142f68d17276656f43ef55bf8d4e278aadec5450bda345c2f787cf1d6252ccaa9804900620094265800b08561e4c16595bb943e2d1aadcc60d2af956de4de8b8d12dd55d6005817f297a13ac33a54b78a8a17bc9d9945501da52daa30c5450bda00cc017888f28a9439e873807728d530de8fa8ac9116a55d46668c3714ee5182abac9fd13ee3d844f25433a8ea1f2a198d40d28661f3c3a981b10c8218fc9c680352b6255d42fb90ed0c160a6429493850f0e1f24128828903ae4a4ca768797125e0cc44b25575a866190431f8753006a06c43e795b1271a56d4241868d04ee075caba84571e5613b43c355b58032151400492470d0e1a2495185f3084a075c2bb80fd1f264ecc1af85c302360342901c84d1592494c90189e4ab673a844bd86ad124550cea069432ab631da47a4540d8c7e19045d2940d089656a2ad7c95b117e2492ad5cc3312c556765648861146a562e5d889848b2b15142ca842508564a8c758445b88b600d29d1c3fd2b1600329c6c545271a569cace93a2ab4f112c93c53a38f564a3468b93a2ab3b56749c6c545271a1eac9fb95a70ea61f2c1ff80351f0256acad6d45f0bd956ae01a854521da4064aa4c00d01f617d428485110d1a076414e878704ba55229fbc7ab106e0fec160876727ee00d237bc545203219bc8598793214a4efc37b55a7a71a1eac2a2957d0c1a17bc2f680f92b47517c01a557d83621f7a9c6c63f0c823b5ca06938caaeb15149d98eaf00b61e4c81682a52afa55d4ac9c9f513c61bbc500557da87255d6504879711aa2134a7692bd93ca47fc95e54ed8d561ab4492543992da28044a994e1273e2342a06c6410c7e06c4859867329ca50340d690e114fe3d229c6c63f0c8206c43e280350d1207348aec9cf13ae33fe356892c836355d40d88cff0c762fa267fc1b10b6a55d43e68545215622a43e8915d271a1d743c986870d1211cc23b83050306003402580510af615e424988cb23522bec0a580d319fd4e368ae9575036222a49c694390ece566487783090f9550e69c681b12aea15142da90ab0f9a1f448fa915d115250e4221931f20be4134a7680f7006a55ec3b4912d213a2bec346849301a6521aa76c5b50a8a22a485591f528724c7c221905f209a223cabe90530f26379c0c18147057a1a2c24980d32a294e360d895750a8a16d485587cd0fa247d48ae88a90c7e19043e2943908864e34006879303061a229c6c5b50a8a22a485591f528724c7c2bc85f72af653b489b8ac306a646ec9c654ed915200d43c994e50d1223cc0288493039a3c941ae5439863e16d42a285750af617dc305805b0a5612ac7a9913b29da27628aec1b10b6a55d43e8854520324574a1c87ab2b2600c43b3902aab2715142f5957daafa110c006557d8a8a15d4305800d0a5611cc2515439a2ba1514aba9019036216d431f86410f9200d496682c901f64ec47fbd1ad0ae906c6aba8545036218ec5439139090211fc7fb904d235210247bd529b92de5384ac9504da176132c82f802320993fdeaba863b227211fc2408545203245742f5800c836355d40d88ff70eba4574a1c863f253655e690a8686a8731d748d49599224e3dc294dcff722ba55d42a287930eba18fc32088cb174a15f4951804b287145762a2879320323b24164957d001a438494d4ff7836255d42a2915d2af21e4cad195a7089656a4acc905f242a4d9c02a868b005e538c7fb55a98c7e19049b355a78a8a42cc33990ed05ba05fc2be95a580960b2aad1c5452aea1e4c80c87cd17ee0b24006844b216619cc3378d4721da07b47fe857d1fbe425c0405579ab4a55e48ae81b12aea1514ad1957f251a00240058793276e0d5c16555a5aaf2345caba85452b461eac94693a39f024e8aad1d5792aea567631f86412b3955e63e8915d2b4e568c79195790fa24574ad295a786b62d1aad2c5452b4615d42bd805b0bee3c8c8fa915d063e06c4ad2835713b248ae9158962ab4b2fdc1ae55a38f324572ac5c2c92761559e15d9241077a09341cb515daaea15148ae95670f36112c3c9856d235a01540068183221e4854345556783621e6c2dc958b0fa2559aac5c54522ba345c3cd856d203248ec90492152aea43843b48686a2bb1f442a2915d2b1642cc33790ed0f9a15f439384eb254556863e5815120be17d4acfc42b0d0d562e3e8958aaacf1f34ab355998ece54baac5cfd722ba1f34abcc1b12acf47d4a43d56713b14576aba8545203245743cd879317ee42cc2dc82c91a8e43b462387c50d124f3432081cd006945763e8915d2aea50ce31f8641168e1f147a48034a2bb1f440d88fd7002e1e6c5a395750f5615143e687d122c20724059800d22ba3e043078a308167151400482c901f6521c0598a5d0ade01628aed15d252b0ffc755c0f91d5548ae4a48235854e0eccabc41b1aaea15146f381b10eba37bc5fc800d098e22943e890ed0f9a2364a2241b18a8a379cac58351069a06c46f79433001906c6ac595750a8a06c411a863f242a43843b48ddc846b55fc3c983050d1506c61a6835106a656643cc85452aea379c0d88f230aea15ec8c9860b1b02) (q (ReplayFast.packedGroup 6 0x6c43ef830f2876114465180bd0a8a18342f785ed111e554c0188021249935fe6bf8954ab831444215905ea87756e4a1d558fa93a572aa1dc30f0a8a02f49edc5ef03624f6c3ef53918a8a50ecae44ca399460aec58c40b3861e16a42db80070165328e18780bd19461144adc85450bde29740798bc8999b0ffc07c8e62994756e46514a738d9229cc6664ca3817a06c42a285ed061e29742f780f317924ab491d888f0a22574a05ec1b113ae06c49c880bc94d30fecac740bd94d202f4abe830f08a22b7205ec54514d20c3c22886410f8a02f464095c10d3225445588980990319cc344817b190102f64ea89d3061e29a43e4845128a6082c2a28eaf1b6616dc6c085f30c821f1480c8c81095a328a007d3b311ba208446a884d141208041038189001e258c16a89451202024405e4ca393a225244878a6d0cb21f8c65186d0a8a72c34a294c818d12320481555d9a7e2313c3928c072bb129a60d889d70f8a29a2aeecf5b21cd576e15d93b0abaf177c876937f2745514e2a285751d5e16dc6c0945294d356e4320863f006a0c3c0d88a692bae0afc9f38077089a46b407880270fbe57669f88e6f21c5575e2a281b1061e29a45038cd125994eee2158ceaa6df27dc32989e4a42711cc2184a6994d20c3c2a293bb21b6575c98f91ad0af20154248863b1e1606c49b78401062e484c1b2536fa76646fc4698a3f11d2281c352868d039a470a474c96526de23a2aebc1b1001218fc2a28eaf2546132c27587df2bab30f43d953bb94d20c3c0d885452776110c98f800d0af21244ae9d1dd140d4eee18781b11d5e2f240948c4f0f661f7a793c023089a2f22534c6410c7e29a401a457780e216dc2bb4a69836229a43ef4bc98a8a15d47938eae94d3574c1fe830f03623fcc3d9839b22260f0c1e2844d277629a475880070592436c586805b258e06cc433827d063a44d41b093b311aa21344e7820117922522ae9c5450e42313c5fb83fd0c8218fc1878a692ba6132c8898f7f21ce0032ae9c545089a13ac9ed85f294d3002422193bb27b629a2187c1b1061e275aae8c8cf1bad573e4fe869913dd57361f585ed0bde12fc0768c972541572e0a887caab9315142f78d811d5d571e29e887ea69f1834388934eab8b1e341ba4a3194621a7c350870115b62492ae1c9ef12fa21944b34f519ea21b7aae0c94d156225f2adacec900690c3e18795a3931a1a7c4e8559d9d92438237bc6990ded51be34c89f2a81325b4a378b8d281224daac5c1b113ad55261fd9548aaff0a740d28208aaf343b42fb927b24a555d61a2890ea9f703ec2f594fb0bea14243c3824b04aa3e22aa4c2c1106e398c3ad8759278d52ce00c80d0a8c356743cf840ea85f562c4aa538d92de25544c283d71aff562c6bf8b3a834306843384a318d264e322cac5951461503656780270f66096433853f78eb60ff43e552f5a5ea273a9c6c69f131d4bd634986ab13212de65bc89e8a53303cc094827f21c145de14e820904b61e1a873c2c7006a08948fc83909adb1a4c4f24ce186aa4362518c9eb0def1a7c4c945958d321ac44c8433198fe3c7ca578ce0861f0c3c31d8331235216548938a311ada1bdca3c856d253135b61878331146215149ea863b23521654893875d251a35b430790ed0c16325c29486dd1ea3092c3c34d6da8ea46a2518c30f066218ec465d5b90def46a42a28a3b0bde05447bd45958eba18ec3d5942f14c200d2198c30f0c761514198875318c22cd4ade8f7a86631654187863b0a8a0cc437b88cb21da1834a5b90b3217615b42d048cb8a8a1e4c2f685ef255a55d402a9455230e4bd237bc5450f2618ec80c82c9001a112c37b4331861e0cc4adc8c610a8a18ec2f685ef28c20544ad14595861e18ec2a285950ea656f418788cb0b2a1d4c51885451ada392e31d8033090256648bb95949adb318457d860f0c761514347847f20be301c80b4a318b2a232c187875318c218ec2a285ed1a2e51d2465c595061e1d4c31d85450f564fdc53080350902169c2cf85ad112a392c05693d3000e5522373c0f720bd1656adc86e70b2a0c3c31d85450bda17bc68b94551ea2053c55d85a108fe00342d694bd004a15143c982bd188d1b9e2ca830f0c761514ade86e71f024a34a59957c8dcf151431d95bd036200d43ef860d28c11656187863b0362151419887670bd64e442f78a3101f23b5a198c63b0f5606c42a28a610fbe00d430695ac861f0c3c3ae83310b2a183c6b695b928e255e22cac30f271a50348d491270eba151451d8f7086630c3c3ae938d0a8a0cc48d49127251a16549ea8f708b2b46a4adc947486630c3c3ae938d0362190487088cb066240b4ada95a8866318fc3208ba5061e1d74465938d0a8a539424183310012131c37385f300463382198c483084a1654791430fa71a1514198879321ce1d4c3e595bd0d120c3cae050e7a1ce55f2a5bd45f111e19bc84b8a4aa1cf439c198938d0362151430685ed296e517c44753b3a26a1e5a873c331036215149d9860d21ce55fc34392938ea61f7a873d3b30c1a439c3a9957ca48b1ac44c750e7a76618342fb81b106624e342a287cb2b7a491494990e72b821004aca8034ab831f2cacc8f7aa1cf002487395c0a5274a4c9018d11155957063e584052b320a0c241868ca48b151419895bd271a51ac92255bd8062) (ReplayFast.packedGroup 6 0x80250cc5450bda17bc07c8035119714949e44235836202f43e7800f061e1514019802f0eb607442fb860f21da08d4a568a1900122e5482f80dd23c612545ad90b311964a625adc30f0b52508a24ac1650b6e125250cc23503a2183c017800f0a8a414c52581b1061e02f43ad81d1005e003c2a2823520a6183c07e95c10d0e52b42fb87cf04d215dc0568a9b1849232e9d988d511a62b2451f942724a6554a2bbc5b71c8108d605e800f27ed08064a98a012b2625b4906823483a3003c9c8830e801f06c418780bd001e18fc320803503a21d6c6b48201119637bc66f85f708a218ec3e785771849232e22691ad1efe4c9407880270532232c24d4577801e080415f81b1017a1f3c18781d108a218fc32080350a8a3da42fb8cdf1996433a100c1b1061e02f4007863f0c8200d40e882011bde001c00493a30bee114431d87cf184a08043078e7d017a003c31f8641006a07442b9856d061e1d6c0d885451eee15da34bc013040515de2288f2501aa4aec249835f1bba09a687b821993c627b434b89368403003c0e88c7f23590746007820103a20afc9f3807721da438ca6041d18362003c10080bd0c7e190401a8009000e1f3c0e885f70c1e43b49d187230cee069c4eb93151bb1074605e830f0eb60024003854503a23abc03a92a30e46132c33b80250a4e09a40d64201801e18ec187854504020afc9f380771432177c02c8def19d9080605e863f0c82003c01a8201000e00249d185f70c761f3c18781b10a8a51d46f78c24840318fc0078641006a07440d88545061e003c2bb80bd0f9e37bc10041d1801202f43e780fb1efe0b241fe83931976132a007d0e1061e2d6c226844308a2003c320863f0c7602f43e781b10eb6003415e95dd263e4af42fb860f21da0a6410c90e303a21e1c73e8cd5093a3c9461252bd8c7e1904187844d08860034aee931f057a18ec0d88545235a3da466b924f1e3e55f494f4b5b801e4f0c05e830f16b6439e3918b0499970c7c9c28cca984b30944c18a01137625b448c951b24a53c9e61289d699bf0ff4aed4b5b801e2b761878a19036202f43e7854517ee0a266018201939e275c9d988d51592274c4ec8cdf12f107164eb8199939e036634989d0801f4384187800f088611440d880bd0f9e18ec3ad800d01b217dc30790ed0bbe15cc14c821903a20a2473e8add06c20664901885711aa4ecc4c189bb28a625b20ccc299038a0664100428987fa4dfa0e8c40103a20a2206cc00f235a03741878443001a02f43ad845103621f3c31d80d919ae3c9c5ad924f21ce4a664c18a012b26531a927c40103a20b0c18e50e7a71a4ecc46a88d3159228fc5bc869311d13c9e8d68d81017a1d6c18786410c7e1f3c2a290e701e64ef41e982991793126c2bc40d9801e46b41878443001a35a42db80d926492b762db8cd504670354792801306bd036618785b7017a1d6c320863f0c761f3c0d883fd21ce03cc11293bd07a639f49ab829903a207143c3835f093a3db2007c6410c7e00d431f80bd061e151406c90ab160a19cc8f390b30b6e1b9439190ed1d5e360479885f30996002c0d6863f21da15147578d810be6132c005805b036202f43e7800f04663c9c8308add1792516a793c75b08024af25e4ca090437326c1d18978801f02f414d8d8100b606c43e7863b07fa2bfc94c839506c20a9413e800f15b903662a2830f017a2f242ee81b10c7643b430787cf1cfa03644eb8f2705321d6c87b821b0802072c95e8c2104320944101800d0f0e125c218421b8bee086c612d385276529a61a780130969125695d835f01a9086e2db90f70026129c6128cea81b302f45e490ed053217742ef85f70eb618ec3e7830f036215141fe8a6904364ec4aeb8cd5072a0a949098431073615043c38495092e464c2bd80d900b60c7cadc924f12a62804ac988d0ab73252c75b89e4a49f1a4c4f489ef0dde493aa29cb8d12314da61008c210511493e64d89ee9e4f484c7ef81d300192f2631f830f036215142ba8bc91e4e3abc2db80211e6204742f984cb001610ac0d9924f15614af614d9368a49f15142f984ad1d5e016c18785750b6e02f43ad81b10f9e0ff413f945315fe0a94105827504fa493c1b08201257a564ca1c52bda766235442688b5257a27644e986ef0d9d55f6177819b06c5232e12e825b178102f6abe80bd1196151430685ef2b6f01543c9528980263d9a05ec1b10fbe232c31f8641006a06c405e92890eca56dc1878451140d56de18785450f26012c0f484910d0d232e0d8830f25121144adb88cb140d23a6474894a9197232c05e55b783620c3c9448451017a110c503959d8eba43845ad800caaa756dc4c250e38a82438aa3ac5b72ae54a26adc9288a7b700c42629052a5134a2405e854507d64f6c9f3943b99a200329edc30f0a8a4a249ed508fa41a423a944d2892af946662009198a1234b0484889009f0f4184504894912f23e1c4ec5289817a06c42a2860d1d62567495184bf15624f0c51e93f095632ac44eb4ca380960032558c9791562252256ec95314024e7c90688d0817b06c44eb8add017a328ca1d81b1061e114422687df263e151430685ef0bda4a24aec4addaafa50ec65180bd0a8a18342f684ad1d620c3ca3a8a190f962b743c9872d05720b8489a87b30dca1e5c46a88b5139e274c32986c8a877)))) (q (q (ReplayFast.packedGroup 6 0x6c418787cf0aee17a400689d70f96052c201905500e208ce4ec930d276501c62db8071046517a6007830f017a08d414c874d21da183c64b80350a4a13147a84577817a1d34ae842998a8a003c05980bd0e9a573411a8a3b006908d618780bd001e4fcc11a860f0bd108d605980bd001e1d34764802f061e4fcc2a283eb0bde478c11a94550af20a64078943a846b003c764802f0a8a02cc2f791e3061e562c11a85a90af108d61878235017a1f3c2a280b30bde003c1f5874d295a0a247648451005e478c06e93f30a8a15dc2bc93b30532234c0788a3f001a23a4a0286e50d26570a144c02f00663dec8d44235801e3b240178545016617bc8f1857c8167190431f8035001e02f411a854501660c3c0078cd10512110c24ac8f300190a6664b80270532126a144c54519a23b2431d830f0afa4f9c45592a3259a4eea059c00f017a43840598235a1da177468441d18f0a09d436e40b38362275c320830f017a003c0e884430aee059c3e780b3079a12543e4845103621d342a2860b046a56740068de70511182e18780bd001e4fcc2f4cc9725b915de86d939d2842003224ad3f30f0a0a64a028027001a4e740b3823483a302f400781d121da177468490e085130d841e687e311aa2b244268f8700b604bc2f486e3258609f437293692b66475211ac0f11b99074605981b10a8a2ac2059c6410c7e56d4007c0b30a8a300c00780b303a243b4305830f0512110c2b98495036202f43e784510bee08d400780b303a243b4305830f0512110c2b98495036202f43e784510ada15142bb8753255a1d6c3ac85f5217651fc4708f251fce0c7c24991d5217a55e447588591b4643dca0489828aef003c05981d121da182c1878289088615cc24a952f001e02cc0e890ed0c160c3c14484430ae6125405e85450aee492c3e545778a8a110c826905f0ae643b43078165180e00d479290e3053212743c34495a482559c0cf943c85130744876860f016602f4144872329810a2656e80b2846b2d6c6124201a766275a0e8c1b10a8a0c3c00785ed03a2223c228820083a31514059830f1ed2003c2f785ed036202f43e793c303a21d6c3ac93c714960a220e8c00f286602cc9e18545001e17b4525800f0a8a06c40e88201ab5a07120e8c5450bde03e4aaa87ca81670c3c059844308a2003c05e81b10a8a074498f82350ea64ab43ad87590bda17d485d947f0bee00d413482012496003424a85771b16071c18e449580263c9211ac1d1061e02cc22881b1017a1f3c0078545046a17dc24a8577295a1f2c9258cec892b02cc11a856d0c1e074498f830f0886114400781b10a8a1f2c9258165092a10049128035092612740098d8b0a3a09a42f290ef2b2a0c4c81344958a8a48848268494846b02cc0e8931f017a1f3c187844308a206c400785450bda17bc44780dd006200cc2929095046a3c2c5e48d8b25620f545f289d718121f8c46a88df270a2b243fc8b79249a008473980f10f0e0034145829f038e0c6418f946119bd302622888cb0af234446ec88d511be4e1456487f92b661b943cf8efd09352f966bf8a009793003c2a280b30bda223c0e89221256108d618780b303a24c7c7f741d18166003c05e854503a24ab43ad87592741074618780b3089a11440d880bd0f9e003c41b81d10bee183c876857318fe08d424a8b5b0f960f541fe8be5179230244a94be5a0560c3a11ac837017a1f3c1878545046a0ff401a90951f2602d416492a929f508d641b93f518c202d20e8c00f106e0c3c0598451036202f43e785450bda17bc447851128be03e40798525212a3e4c0e88d81046a0f544eb8bc9a76623544698ac9147e2f9493b869316f108d62a293552476087c16380bd061e0e4412e8255179107462db84950952016c00990f712a6564c4b682a7287102ce0e890ed216602ca100c6e7006902ce10081d10bee02cc00780bd0f9e06c411a87cb0ea6275c6aad3850fc71f8c3cb4235816607442fb82010aee08d40d880bd0f9e0c3c2018ced806a4e144eb87971bb2232c3f1d4350fc6337e349894a9197073c8774577817a1f3c0d88f268403074487690b3061e16dc11a800f036202f41008d550aee00d420187cb0ea61dfc94482688aef149425584a3002633b2100c30f0b6e06c405e82010ea609a4009877f0955080618785b7016608d400781b10a8a232c01895bd04d215dc0098201172b054450cd5c10be9080605e81d121da06c43e785f7016609a414e8235001e1514630848b001610ac2bd81e10bea016c10380dd04020c7c9c68b7124a5232e18785b7017a151401a88cb28ea414a3f1c6930fc62442059c00f016602f41879485160902ce11a800f017a28640e8860f21da55245ad80b3172a1d6494a8034972b06c418780bd001e074487695490166286411a87cf18fe337a059c0bd0f9e0c3c2a280b31729337e1b090ed0c1e151401a85251c82337c8c94e41802a1294676c47704d1337e292829d22ee1e1c24c93bd04a214742f293ad283e0032665c22f1ca9302650089bb123230244b64a19801e0c3c05e85450b6e2e5450c80f918fe17d4ae0877f09452e562f580fb119617d250cc00f017a0c3c0d882350b6e286487695490c1e17dc3e78545172931fe1ff87ca972b16dc0b280350a4a12ac251801308ee2e5484a835f00b602d406a4b95a1ee) (q (ReplayFast.packedGroup 6 0x27ac35886b31322182c4984641856a281a31fc0bd0f9518ee820918c8c175124a3e4371873e103c11c837088d30e7c3f342b5817a427414cc02f00663dea0b9c5510856414a05ec63f0c8200d405e8173056a0a62100c20113a90ad6007806d0eca41ba14cc299017a3b240b987d112f22754007806d27a21d94100c963125a0abc1eb820120110a669898172840351b443541738c7626c4007863b04020a6431180bd1d9203043ef85c702e60bdc4e882b50f2e1a7c350833908d228c44a04469972e182a15ac00f0c4618ec05e8ec90402030414c87df0b8e05cc0d889d10a62235446989f9163e35dc04486a10cf624b443f82a5233105ce35c8173136225e44e88a0f08d2119c15a87970d4228244b38a30856b234c51f82b4941f27e4421c7970bcf0cb44b14173933626ac4ba895d07464b3c1968a17055e3f0c46a88d311be2b244308a3f163e1fe46e8837306ea342c0b98daf10850ad6858896285331f3c05e8ec90c76003c10080c10eca190431f8a070e123b9c20592a7256e45ac50981891e9a29440068793192237bc152839b14122ada100c20113ae02f46b2845f205a1d9431d8623053227e43cb832d0d12075c50742998f9e40b43b28ec9001e26ac4ba892707460d0c64d86e50dba09f47ef42359d4225d2100c9d7017a1d9410093d126d61a246ec86e303a6131c9ec4201817a003c31d87651d92188c4698a3f163e08044c094fd08be3c646ee81b725a225ac1968cbc8403234c58f80bd001e18ec320863f0c461acca7293d11c2a117c2c3892883970cb468540bd817a1f4431d89b1040218ec00782350182072c05e86230532267c15a87970bce1a844b3c797172e0cb4305c92d121e29a44b145e7972e0cb41a1891312ce29a449842b591aa234c4fc8b1f13a235dc4e98467159214c432c887f008625e44ec944b1d420ad47da86032769178e46989d113a619642dec949283a25e211ac9d70c7626c405e81cb040208d40cc86410c7e479c93d95dd24d508d605e81cb0c7608d46ec8797063e28245349584846b003c31180bd04021f3c4cf88d511a62c7c7008ac90a6227444e9894913b2119c51a866307761bcc37882ad0556291a0e5c00f0c7608040e595a30181072e4eb81cb05760ff400780bd0c760804320863f0c464bd4a418797063e3d6411a8b0d07220e640068f5b0bbe350c38a84492a3108d61fe827d04ea40449d98aa10469072e31d8201001e188c0e5899f136226344e989d10a62119432c9413183d0a663e780bc8397275c05e863f0c1602f431d875b053237643cb81cb14110a6600786230c760804a4141cb8582072c8834201801e18ec05e875b0c8218fc3118b5d205a5394344845f036e075c10085e3259a182c14c85bd13f237644eb45bd9352250c4ae92cf1bb2290479c42018c7602f42f3875b0d12075c007863f0c82539422f8b5d1e9a40b43119215145a1e4c33982dd0b7a267c4fc8200945b18fc31d8641017a179ca72921516ba40b46a349f991a62c7c70089b092ef1e5c196896e91d3355c49748ab8ca643ca14cc983239e25dc49f82990b0d182e004800f01f60b243e78c8904fd179ead8915c8b7b006431d800f0b7a190431f8f6d02ca046c0918023024e45342f9946919a908d600c85bd1eda059408d8123024a45342f38392817b18ec311800f017a01b41c088ab046a27e48ec89b913e627844c086530c1627cc4f08653130247644a882a911d224d4462884f11d61f34a2e89fc93f3003c05e88ab00da56c48dd460b8c164bec4b58b85122d23a64dc87690c463b5422f8c1e9157003c03687690c7e18ec34388ab0d12075c0e681d30f9a351c7a69215092612443c992cd089e1e6c028805500960d7497580d3024e1882470d34112c922ae007806d0ed20e04320863f0c76178c34395a9242a1544923866f21661f343c9909717724c3a305c34d0572454a05ec9d70c7626c4455863b0c1602f400782610c46283429888e113d61bdc350893503523e2c4f5853112d6285c4698b1f0b1238045d48097012a245c5168355002605ac1ed48e18d321ac4359899112623e2c0d48967065a1e5c4698b1f25ce0d5400989f89157281c305c9d7017a1da4320863f0c16178c4c995b10d6e24d2305c7690c8218fc35886b30bc656c449245e9ab5625e22f3c05119a9178e34481d329ca3d3423991a6817b275c05e92e486bf1a644e841b1801e267a05ec769036202f44fd895313060e7434481b703ae07344b6893707ae178a05ec1b10ed202f4007863b0c8218fc31185e70d1206dc0eb81cd03a653948308a0906be37647a692cd08be234c51f8b1f19021e4c57184930922012c02882fb01ae0f5c91445e78ed246f42f391d913e627844c08b3b0ca6507446945e78d4a1acc7a4892e836306c405e457787362f0a0d8c3fd0362190431f8ed7269a4b3214ccbab167502f6007863b017a0a642ca80c0861f264c35589e085331da431f863b0c822e94ad882350d0e48546a34235ab622d1a05ec7c5017a16544eb41b18f22179c5378f4c817b18fc31d95b107fa1f7c343921516da2d1a059c98b0d4e26ca038d1d1133d003e14c90ed017a003c3a6860f192e35e49ff80b3061e4fcc2a280710bd2003495082bf00ee01640aa87ca80e30a6487680bd001e1d343078c971af24ffc2fb82350166) (ReplayFast.packedGroup 6 0x1ff43f48a41012a3922187c0e706f106c60d889d684634a4c3e541b1936208c418781b10f2e0c7c2f589d10d26273c7ac8f4d180517ae3cb85e3867225220d8c1b10a622b8c2f58231061e23542f18ac913a251745658b338d4224b2565c2b906924362118c2310bd60c3c02780bd15c61f7c3a987cb07aa100c01a8f81159617dc4bc867b125a0e8c1a187971936237c37287f9081e40ac1458c430d0d2b2e3a98b010d1207547a68c0326162b2c6ec4ae38462276233dc7cb08061a5ca3592088bd70c3c0078231009e02f441b83fb05821f7c3a98759006a302c07c8ae307324e941df817d03022a0c808834921ed0c3e00782310b8e19ec18789d3136217ac5864b2f835219da2f5c5eb12c52c364ba92cf16190c3e18789b095c703e41ff8392861f258c1188b3b0cf606c40cc89d5065a27643cb88d515922a9429880bd001e274c1878ae3165e17dc52e956d279a068c540867323ce10cc7069240965f2ccc5d34ae3809e02f40078035181603e400581a3282e2a0233dcb3b001e08c402780bd15c656644ea87530f96101473f8b2f16b6235433d8ac928ee557a5adc7972b423d3434481c926c92cbe4c2896f065a0abc3cb88d3147e2cbc3444ae3936202f457187530f960ffc118804f006a3e045ae902b0d122d6c0db8a090f2e234c51f83d5129247044b14b5d809e1d4c05e87cb07fe00d45ae89d30ea6258c02780bd0f960ffc01a8a1711aa2b2405e89cf182a1ab42fb892d14ba1a5c9e64b5d817a1d4c3e583d5001e25bc4f290f510aa1aac34b891b132e3d3400984770a4a40fc2524b5b801e2fdc5408b4183463d3259dc2311fe128b651689d895c708c43ef4a6983525564976463b849a08ba118c23113ad17ae4e889790cb20abc19690f2846308c43e789d484631dd411892e4861f27444b189490cb2182a118c7cf13aa275c2f5863b046229a41a283391a222b7448042318bd637bc187804f1806154400682b9001e07540d1818724ca08c256eca1f039e2c048c58a7e94d318ec2f5830f017a013c534803111561acc4964a69806a1d9c3e583d5160225243cb88df0ff224b469b897893e71a944d0463b8d4a273a2f5c7cf13aa275c05e804f061e56642f5803513e6282431d9364948320243f080950a0127ce18785eb017a013c3e79599006a27cc55b8a410c764602520c79711be1fe445589491a6e24b24f9c30f12f118eea248adb0c76557a455d4492abe03b456795d5281918ee0768ace8bd70c3c3e7800f0bd6269c4dc89fb130227cc4b589e1055e0cb445545eb93ae003c187899f13a617ac19686a512c917ae4e7879711aa194c4d889791de6258a1e7d5bd17f63d32187c0bd0f9e003c027830f106e0fec1608767006a03e46668adf15fe0e645f58a5122261ebc0be818118a249f42f784e72022022404f852f0cea0c7c1b289d50c760f3c22f89d70f2e234c58f858b13610c3e05e87cf009e003c2f583ff061e1f1c815955d13ae284e4ea89958d621acc492430f8bd60ffc027875b0bd60ffc187804f20550c3e3e7830e88bb1e44163845d0019259e02d8edc8d2f0724887460b854e43ca22ec00f2ada117422d45eb817a1f2c3b385eb0c161a5ca3e939b14a11a5e30585eb0aa615443c880bd0f961f3c027875b01f229ec666839907260a840be8181078a3aac34b8641a386334c71489368c1702f43e587670bd615442418791009e00d407c8a7b0732060434545eb817a1f2c3b385eb0c82259c80c8bf70c1600342228b6c92cf190405e87cb0ece1f3c007804f0eb603e42fa905f2b820f3c9db475b8ece00d2320c0bd0f961d9c3e7804f061e406401a80f914f617bc2fa89f9084e1eb43d88675049a0e52187c63b061e27ea31dca692b7e265215ad451133d013e007804f056a01b21afd05f053303740b9cae312f1013e4eb81730c761d9432080bd295a26c46308ad30512274450988d5159202f44b3835f02e61d9431d86411362152c630828913a209e4017803312f235b475086e5280a48f43c38add1b962d040278c130bdd05ce1af8967017a18ec3ad94ad0532274459d8a41017a18ec3ad94ad12c618ec4b380bd05321d6c320835f1362318413c94ad07aa25e446a8ac905062cec4698a3f02e621842a582af09330e8c6c141738a9600bc019896f23aa0abc19682fd01122a6c2d08173090a12642d88207040606a41b04b3b93a2284c4e888d5159251746b64b0d935625d44d2895d0746285c157832d11aa234c7e18c9b10c228fc37886f306ea369c17e42998c8226c431d875b05323182571c9d912c6274c4e786ef10c918ee1af87de879f0f3c820863b2112128a56ec02f240a00321afc7cf13aa0ad41af4173801205ca55bc97915630f5c4b14aa185061a22537c30f14d31a949224a0f92e61a9c4bd4967817a0ff44b387df0f9e02f43d592e493f329449df464193ae0ad40078641017a283c4cf89f90eb652b44e88a3113b129063cb93b30d3e0c7c5048a1726ca256c51dc013169528c6298897912c60abc50b83d711aa198ca3689d2945b25e46f6896294271a4c3cb832d12c9283e05e83fd12ce27e632087de92cf1d6c3e546f79506069c013467b91aa234c564945d26de522a320c7cf056a19044e88581001e4b8c060464193ae3b2415a8033017a190433d86f70d321a8430589348cf7))) (q (ReplayFast.packedGroup 6 0x130441b41cb813a03dc2e281cb060e1f7a0e5c1b1013a03dc0e58c6109831d643ef41cb8a9602f4aad90190982072a2e2c09d01ee06c400785c50ec613144608eed233a29f407980fb071a003464b8a488b8b06c405e854b0e2203dc01885c5269a430c97a47118b8a03dc0d8847525e9171600781b10a96027405e903f01ee00c402784810ece116c8ee81cb809e02f4007800d14ba414411793ab17b23e2204ec0bd036203dc04e8fcf0a96379c018804f03962d0c86f93ae839702f40d880f7039602747e7845d0a961f3c00784750a2211ec2f69379161d1176018854b1c95027607b81b1017a0274119d0bf2442318204ec0f7036202f4018854b0b8a2a6c2cf809d0b622d8c62f409d836202f42a580f7039617142cf8a9b009e406422e87cf04660314063809d001a1304aad9403161d17162a585190a22556c630445d89021d9c34341cb8f9e072c50342659bde414a119c00f0b8a3f220e5c0f70362393424087671536467c0d880bd0a9603dc2408a9b0062013cacc81cb16c61e4a0e5c54b0902167c54d8031013a16c422e879281ef013c05e803501ee072c119840316b908ce07b8265017a013c0d8854b006a072c91c8b5d224e05540a88a9b0bde12148d385f70e2208ca3b7c00f0b8a5332132c0f7017a013c0d8854b006a072c91c91a9114e0f5489387df234e09921d6c1c91fbd09965d581b71fbd072e07b80bd009e06c42a5803504ca072c1d6912702aa426454d85a114a2121424890b30edd0eb605e804f036203dc132854b006a003c63083ad0ede102c77390770cde317c3888445089e05fc6c594a9001a54ac30980a716991dbe0e588548e23028475243ad8da637f2118d07d13a1072e05e804f036203dc132854b006a46a445383d5224e426452887b10f5a469c504879711aa237c42688610ff2421a07bc0bd009e06c42a580350c7e3184118876f0ef2072c0558a9b0b420eb438884710922417c6c5867701ee534418e43ad836202f4027854b006a072c0558a9b04624bd4238905f01ee00348c790f6839706c405e804f0a9600d431f8c6104621dbc3bf877903960eb400785c7161a1e1485e8abb0b3e4ab4050814f0b8a4ecc2f784a511aa17dc00a8ac9109a4e0433b8adb03124c2c5d64785801e02f40d8804f0a9600d431f8c6104621dbc0e587790f0a11c4826905f0b4203dc2d8800d2766334446a906111572134568478583321c46588866e846306c405e804f006a18fc1d682308c7f152c0aa815114322a6a1d6c04f036200d463087cf0ede0eb421dd18522da2a6c62890a3230d0eb602781b118c202f43e7876f0396152c01a800f075a413482f8a9b0b420374a3f80f701da11e48c385c508762824043879725b2235443088ab12f246fc5588bb088770af462f43ad809e06c463080bd0f9e1dbc39681cb006a11fc85e8abb095a4ab425d80890142053c61191352766294485988d511a6317c45a8a3f054a25e45c5896912ca3d844b542658a960994388822307863e2452491f718d600320e5c1b10a96013c05e800f23ee072c01a80f91816002c82f41cb8362152c02780bd006a03e42fa95c1157602ac05e804f036200d407c854b0bea570455d80a12766235445a804f0362318405e87cf0e5a152c4e9803513aa03e482f85f513f212b49568f612166273a0d8c9d7167606c402780bd0c7e072c3b184c51dda449c1d687df1b1610ec5188553227e32dc51686e50f0a1e0c657848716da1e5c46a8ac913b22e16750897896db0c7c68890311e6928c6262876327b617d40788cf2945b13143b180310dc64f54a388f1d0aa6498c5c2443b898a29e4a488b6c875b072c0d88b3b2aed072e05e804f03622f940e543ab87564f841d641cb8362003c31f8b3b1362267c0e589d113b228b4518874d13a9072e0d88b3b0c7e072c027875d0fbe1c0421d8670839702f402781b103962f9631f919516b9072e0cc863f167606c402780bd23521d7401a83d5224e41540a587df1aca1a2424181b7175625e40e5879727660c7c9b281c9179352d463e41cb91a628fc0e58962975728243cb88d3174b28fc9b84b798302076231fc1b10c7e2de43848cb696f31f3c5bc8a06970b4a7c8e64b79836218fc3b18b3b098a52443718b6d9b221a22482c1892a3918fe4d881b1017a1f3c59d800f009e18fc45389050e123b9c20590771bde19bc0c4844516da1a64350800d033a24d25b6c97d286a25345add11d0f2d24160d880bd0f9e013c31f8a07114f46548d4463f836202f43e78b3b001e18fc3ae88a70e123b9c20590770cde4184504818908661114227879711aa2a94426899f174e17dc64894a90736154c168800d033a3cba453c1b10f9e3be431fcb3b0362013c31f88a710ab1f3c503463f836202f431f804f1676101473f8b5b097e449c1ea8963065a1e5c4698a3f0d1221540db8f391a160bec49f8905054a39bc8d38553282a53443d9943105e52d6e8f494150be92cee59d81b116b61d8c26287df14fa3d349ea4b5b96da0ffc5ad4b6d967602f40d88b5d9da61f2a59dc1b116761d8c02791f7017a013c01a809901f24cd4006855304ca3daca204b3b817a31fc0d88b5b098a29f47a68b3a96b7013c01a4b3ba41209943d682230dbd2b8e33794b70ce642cc5dc81a3240d290656e892c8c170c9c30545eb9002) (q (ReplayFast.packedGroup 6 0x11cc22284a48cf7009c5678c5a8c931e44218463f8c92003c32746218a6614c44d745c5834612de2a38549001911ee7fe801901b701fc1ac85b921d2036a22ec2bb05de3d7403f90a888771de43d9440599ba2c9c98543cf87660a543f9840e85a30ecc1f18b67022623bc42788590ff20b447628e9a86bf0cdc1f18c1706232164089430b930640344a943078f8a1f1c0ad4303801e1b8c0c28cf1215e00cc0179120846752648b542018cbe21fa0fbc00f0fb90796195891883971d94a564133a352100445341078266041c42840bd8d3226e204ed02b1329013e4f989a6801f003c05e804f013a01b41c081f7039646a43ae912703ca1a1c64f8233114e4154100854b1466364c8d385a108aa06242d9866f0dca27644bc8ea1054751ec137d271129108ce007806d08ee0c2a100c09d001e01b40e5875d070208cc3e881f713b208044bc4233801e027403681cb0eba1a1c1c080bd2352449c1198483009e101434481b707aa07dca9281c9001a48fc7a68bf50bee41446c886dd0dca2764830896310360bec42b8ac929cd0796007809d0702013c05e806d039646a43ae81f70fa207942028e7f224e0f5434481b704de47a42f7944f097e1e442a981c9030205ec36e872b00420974988838120c2275494d897912c651b4183426fa0a232ac6c886dc83cb46a44538403098a32c4a4493b8839702f404e800f00da1f440fb8381039652dc0f2854b0f2617b42fa82a329b10796007809d00da07dc0e587d1296e0e04027830303ca40946f78f430ece0c4415184031e9a31440ea92f31fa217dc8288bb90cde10cc4ec937326150796007809d03960e040fb80bd0fa208cc0f285f713a6557c06e89d512f227644b186e910c90796007809d00da07dc05e87d103960c0c027823306220a8c7a6838103ca1b94338818903462764936930b21364e4c47541e5801e027403681f7017a1f440e58303009e08cc18882a30f223d341af816b0a5e19941c0867904de27643d088eb11de213c42c87f912f2079457189d520d6274a0f2d061079e25ac968895129c207921e7c96307ae5384804891f03cb079479c426f935625d44ae89a7124e0e8c804826f0f4d0d7e0e4819d225619c40c384f504a21c9a188d14f20550c0e0e580bd013a1f44181830b801e01b47c0910f04662a046f794d08607003c04e806d0396013c01a82a30aa2154c99842a3801e027403681f7039652dc05e85ed0bea41445dc80ed2a8a009a119c00f0702566403641cb801e027403680bd0466072c2a5863f054610ec007809d00da02f411981cb0a960a8c3a981f70e5a258c1c0897902e60f5c15780dd143217d454d84ad011230dc3458857036e0c0a0e5c09d03ee003c1c0806d0fa20c2c3e383110a5e1e447a681cb26862e64628845f011226dca84945d1c4623aa0e5c1cb03ee02743e891f5001e0e041af89d52a2a54948dd435fa5f6521a188c30b0f8e072c0fb809d0fa208cc007838100da02f481f9043062200c41af83cf209a41fc82f43cf88e64d0c863435f9b16464423990c6862302743e880bd001e07dc821903f039608cc018838100da0d7c3e891f508e6128c2dd948686170274007806d03961f44119803103ee0e0405e87cb05460f3c1ea840302a214bc3c885510aa61a240db94d113aa0c2c2fb89791846008c90093112a122384a2e8e1108b90c2e8fa830b06224bec00a8c3913b21e6498388eb1116156c2ae843300b612ac17992010a550c46901885710d60c4422e932112791176a708d0a8623256479c893e861726ac4d2897512ba2684157865320b5072e04e87d1046600c4007806d039615442a994e3168d0c1ea7088571a150996931931083970c1c3e3809d0fa209940e542998856120a132c00f013a01b4add809d0466003c03680bd0d0a28640a7831b06a22d1a0e5c1f7013a003c1c080bd039617dc14c85ee8397003c0fb809d0fa20e044cf81cb04c90c1e04e82330062003c03680bd054615447b842a38062003cad0806c8467003c04e838100da013c119845d006908ce119809d001e01b402787c72056003c04e8381009e08cc202806d054615442a9803526a60032151c00f013a0e040278233080a1f1c3e881f700da02f481f845b060e17dc2f682a3254a465a183c00f133e02740fb87d113aa26c44ec85312672273a151c721001e0e042f785ed006a003425b80f1004e0c1c60183cd05450c1e00783810cf601b2151c2a3241d09968e7898112f62614607897284670274007806d009e02f43ad87ca83ef1f3404e41cb92c60abc4d889d3139e0ad429886530fed06c64d8896313a6243c4e782af171a194c73540fd933625d44ae87471dc6555a04ec09d13ad03de8b68f00813b06c42a580bd01ee02740e590bf18c208cc3ef80fd03ee2a6c188879283f31c5c3c341f7817a42fc2a58031009e003c23a851108f6142c82985ed0bea42ec6c5905116b203c439187870cee0a7c0fb81eb063103f60e580bd036203dc85f8c61046602742a587df146211741ea800f0062013c81f8265153642f486f80a3061612dc284876f094a005407e85ef0bee414486686210e5204ac3c381f905ea355207ec01501ba478c78f80fd1ce61e1c0fc82f50fc62354564886128ba50ba132c54b006214441324233817a06c407b82330397027407b80bd0396) (ReplayFast.packedGroup 6 0x26c44b0892d131a258c4ec899f139e0ad44bc83a306520abc0dd886310da23dc1b9837508224bc4573826d020d06ee4b18979055e0ca444588591642203c2af85e91ee634d42318655007206ec3f480971019296e0f385bf002128166c7800f0c4127e61cb839102a23b2a3a3c95d133626b43a3899d1df62a4c3dd462193f218844cd49619b1a3cec95548d19a16497c18043d199ce2812130c3e312c1079e0f381a30ce21c543898f5906b20d3418f8a83057a498c3e887990ef21a240db82611b2601fc6154261a4c6098403f89db0af249047048cdd11ee21642f442619c3624b44b18ab113b1079e1e8800911a2079c561834d05724d0c13086870d123d0c23f842508fa075c2df80190cde00d4593872284c30f443bc8aba83cf0f44130847f07a20984212866f0ef21a240f3896284c31a1c1308b5293f3188462e48d18fa20f4493d8e370896151c013866f15da01fc9e189db0ef216ac3cc85b90afa3434343854108be117417782b919ba23dc59089b10b0e163429c8cc28f4f3cec68543d1961a003415f8e1b24f61f4c3c988f3009a014c3d38723004e19bc22784ed07a223443aa87570906406a1e8c2bf15860d342df82ef16924bfc1e847a7961a296c3e9800d11e60afc3c9855310a2186458687d11a1a015c029804d0a5e386c3d38b3b0d0a2d240b3812f077e2d0c178834d13f12d261ac92fb210652ca5a1c8510c3234340b3812f05ca1e6c2df902b03ae27e64cf89db13b23e7c66e47a788be1f4c00688f3057e1e4c2a98851161a1f446868053009a14bc70d8031005e120c4fc81d915860d3456a849105de0f54337839b0dca276c3de88f711ea2c8456485870f4e26f24fcc6890ef219bc24889f896771a248879170961b00342a78bf495c70e8c3d34abb8cde1d5c3aa8adb24f610942228449006a1a2c00c802703b22b0c1a682b928522b8c55d8b550156056456a4ae3813e2c3252dc6870eaa1a2c81782610ea61cb46b2927b1362276c4fc8a5b12c60d340ea87d30ef219bc9568ae3088a112455d8019004e2c9e04f8163161b01e40684ae3886627644d8800d014a4bfc56a92f111ee222c571899f174e17dc8f4904695c7158c2b8925695772f7422285be94b71a1c3a989db04c224b434581b70eae1cb417b83e3065207647ac8359121e0244a6a87ba84c31de456d41e7836e26c417b800b084a11cc50a866f125a076438987230e2a0ca413089d90fa2276c1f181e7060217a40488bcd121d079e4ed83e3020a0ca44c689b110ae2164552886d11ee3e5c5928ae71896343451593c30fce267c2988fb0802327e456189630f360d6448789b101221f444ed83e30fa62764551892d063e079c3438ab10d12117c2128473085a06dc4c6857b0022506c02d878d170d27e656189630f360d6448789b101221f444ed83e3063e1cb43dd88f710b22c8452d83010f1a06dc5bf868a83cf1f4c4ec8ac312c61e6c1ac890f136202443e889db07c62a8c496831f139e27e4396874b03ce1eec4e988f711ea1bbc329885915922ca447c8f7314b63c3c5c4811909ba106c1598a4693f31f4c4ec879b154624b456189630fa20d6418f89f91563243c4d8809113b60f8c4cf8cc910da23ac47b8f97164a2b9c6258d0d070225e4a2583a30c06057a4fcc963121e26c404889db07c61a240db830110b223dc5928e09234d079e396874b0f76274c47b86ef0ca622bc42c866b03ce0c02468c6890f0e4dec0ec4405876623420a3ce6320720e4a056c125028e0592053cb2507c6306447b4051814e188c5438089015a4c2c2fb8c2b00b6528c55f8050815b534c47540a78b56150c053805b0af217dc20240478b56150c02385790af613cc22b8009084a341c05689b782ae167a023c5ab0a8626dc3119139150e011c8c98081084a008c22b49b7936e212c54e8f4b13b526de02585ab0f360c7c02d8949136e0ecc4ec49b7aad60b4a053ccdd11ee213c4ec8051a0c23a3a025c5ab0f9a1e6ca818aa306a22ac405389f9136e185430685ab0a861e4c0288f030c9a055c2d1847f08ae15ec025919280a316ac2a19139150e11fc028845723252a6e4348a9d10da216466e8d5921a526de4fc95030f9a16ac3cd83511562029c55185431e9e30ac4db842508ae008c0408a3180961e4a4dbc5430b46167c0ab89b693f3540c3e685ab0f360d4455880a7002e2a8c3e985431462114c2258a9b18562aec54385a30a2e27e40d3819d004e01d603a800c93f3112c2a1840b0ce235a4567871f13f201d43c9864d001a452401782a095774b1c85b819d0d2e0724017840b293d2ac62d5879b06a2540c5168a3108a227cc54d8c2b137326e485b4a9b987e1eb4a7a4a319e9e30fc3d68bfc945b1f4c9be4a09858e43024fcc1e90c1a378a4f9c5ab0a8638e454349b98062055c5889138936f42dc05685790012185422b40a79e8e2a545f48047014e07a43268d030a3607d48d049af8b721524ab949958146476a4acc1ab004d23c60bd912491c311442da857f00b619cc0c482d8914f155c2dc8e65169121564ea89d111e2276a428d04713b11fce749865f0dfd1f8e72882ab0dfe1e16330887e874b0ecc1d2476f8f36073c8a080c522c11d6e215828da8be132a0afc40f08220a340af47299b22477a390c1570c7d1c5e46a88f50f82280c90c87968e23)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xf403382cf0b2e1fcc43f403d800600f43338440886b2a94299855b09be21f421e84350dfe165c033803d007621fc35f8eea8b2f2a942ad84df1b421f8c3f042e38d0e11fc57e8d9302f607b49a24011802209c63e889da811b008430f401184da0d5c1a6879d0f6a023413885b505c6079c4e789630022296c5f488e50c461fea138c26d06ae079c4e782711259135e42c8a7684db0b8c0f3879b0fa21f4c2cb84d70caa09b23cfc21106e511a61d0846884db188c4ed89d9133e512c4bc88eb11ca0e8c4458859153a217c58185c704da26c40388ba700b62fcc15a872d25f629dc15c921b2886529c1778259219a1e7c2f888c7000e28ba136c88b07ba267c2d78ab10f121e345f98ae706e609b4a824b03933e34344e085af0a662ac232ac4d70b2e1f4c3e8879b070234342d789d90caa267a26bc597133e135c3e9879b0fa20b8c4ec89db13622d3c9c4865583ce273c2cb879b05c60e0432a89c113a614cc60a8b03156119566b2859117ed135e3e989d903ce0b8c3e885970caa4bec26b48c9a02a224226bc581139e276c4cf9529056a41945d38979110e222c1c08a9d10e22b8447589c10f7a174c3d08e7b09ae3bda32ac58103ce1f4c2cb879b0fa20b8c2df865513b2258c4ed899f057241944bc88c9161a23ac4458b2100e235dc02d80891552231a586c1e7139e0b8c3d08c150dca274c788874b1e8a4bfc81548c983aa40cc5d046558b02276c487952918e22c922cbc79b0fa61f4417181e71fae16ac2cb8963139e276c48789d913620f8c048832b0caa400c59286ef11ee274c3a58cc88cab27644d8890f13b6258c6868b0d16862d24708944a8b2f2d743cd85ab0fa61f4417181e70b2e343432a89db13b226c44e0853920ca25e4464889116422b2443e88f70f4a175477a839b01ba0f5457248c98a720ae44648efb0b0e022422f8ad517320fe400688c70a8e491c2b884308cab276c6868963139e27644d889c10a7219525c5c85916db26c453bc963121e2e344bc45978f363f5c3e987d105c6079c2cb8a770e5a1d2c58c82bb057225844ed87bb270623d253bc545119250ec2a285ab00161a1c344842508fa4f0c53b863f16320aec92e4a77919216ac01781d905722db42b794668b2f1e6c2d588a90b2e207eacf945f1ee1165e0f384ad0fa61f44396874b0a8a2fdc53b42e385c60ae42cb8b19103d29de53b89da945f1a2434381d5145d29de97888f5116a274c4ec8a77139d2db699391e915a9207e171834d03ce165c5b688c9158616ac4548fd70fa20ae468689b113b6207c81981d5170f2f4c006481f85720d347e88ad503aa0224463805b170e207c54e8b1f0f7216343968c76970f24b4487834118892db61718b5d85724d0a2cbc2e30fa62b0c42885970b664bec6018b4d8aa23d340ea91248b2f0b8c1a687d310a20e043e882b9158617dc0f394a728861e7c5ae8b4d0b2e18f46c4831896bb17dc171834d05721f4c4288381294e510c2f74b4d85720d343258c3b1fa22b540ea8e4f0012335a3cfd1410bde17cc2cb85130e410b8e0f382e306ae1f4455187d30f3e540c2d585af10a2258c00b854b070241cc4bc93fb169a2d74a2e8d6508fe469a5aec8e5153a336c4ed4b4d90a20e042a585f70c4617bca539235057e461a3cfc2e30fa62a8c3cf92fb0b7221445a98b4d13b12d4e2a88553001a07248924b4d85c62a8c3cf85b903ce273c3e98851070225e44b182af0fa2276ca9491a712f20e8c42885f7169a419c3d1862311d60fac997880e969b1b943778eef13a51e7e3e887d303ce258c4ed890f13622c344b1890f136202444ed8efb13820f8c4ec89cf1692215c42c886111ee1eec592872d1686521c4bc86e50f3e1bbc15783731baa274a5a1c2bb16852d2604889db1df627045c68c17167625e41528b43870238243c94b0d81220cac1f188971642217447b830115771eec357c1b715710b8e3e885f70d5e0b8c3cd835903ce24b44e78011185601dc7a3827085c71abc3e981e70b7216ac55d82e3178227644b189cf13b6243c4d883e3161a0a9415d82bd182e521c4bc8b53001a215c3cf86ef085621841b989d3041629e2586cb0d05e52cee6418c1685c71abc2d585b50bee079c59d800b0a8e2d4c212857d05c61e4a59dd1251f9a05ec129825b18862d4a55dc6af0b6a16ac0f3879915760bac16f8259118e3f34593c00b22492aee2fb86af0f32079c4648abb05c22c362b2879295770bc43c882bd0afa36ec5a946af8fa206ea0d8c1b112f106ee3e9808d83ce06ec58e858113b624b44878963133e273c4ec832b07c62aec2e3838112f20abc1d1808d0c061abc431886d11ee0dd47cb8cdd15ce04fc0af46af92c6243c19589cf10b217a40db8a8d04e31abc4c6408d92c60abc1958a5b20ca41c4475850510b2023413886329577258c1f189d903ce273c4cf8851138214cc52d88eb11ca222c54e87bb0e5a2bf4558c99f056a156a52dd44b0f42305437289d30e963c443448b790db91956592900311ea1b94377887d13a6174c3a58dd28377079c0dd83811a1a1f4c42886551362276c4878963133e4bec59282b5210a23da32ac1bb0702188468689b113b6258c4e083e308c72ea459088f71de906ee3e981e72a5206ec97d892d12c627644bc81b1199e1d2c55841bb83ce296c05b87d313b6) (ReplayFast.packedGroup 6 0x348265bc2c717da1e4a65ac3e3153a28fc3dd8f390e5a1cdc0db868913a132c61f58a5d001932be1a68f59035232ac15c8ee5158602bc2c98c0299570ae41a68ee5005e05540ed8fd0955f15445574ca98456507a644d161005e4f3a2a4c5490a8e440c0064c8388e6320622184a298ff074c88d4c7d8b46296c2cf4ad98ce219bc0d58ad8917b1e4c47988bc98f34d8c01a41af84b606ba614cf0329c922f645e8c2898131d746048f1898e300cc3af8f9098bb13ac8538c5c97273b642fd8b9298c3461c3478bef15f530a63c882bd24392fbe0ac8c2886670ccc3cb4b238a722c8a4c1ca03123227244b689831376189c29c8bee939723544698ac9153a1e844e589bc98bb1b4c3434c5b8afe15f42a185c298af1d2c01187050f0e139467947a7aaca1e9a49fc1cf1c7523064d485fb1391160e49e893f20c2160c40346399182131431c854b0bda04843af8cb1114a51c451e94de9897190c32284791daa00d2622c72d19691aee4698a9d11aa21f435d4583953a28fc66d85831a6930e60049192984b1c4c56d4c1f82f6076260ccef515263bea591c62716463bd2465c4010806232c01a4c099b221b8a5e0c355035233847ac8673057e532a5d9c0131aa6028c5d9814d2075165e5808597039e287c538815506322ea623f8d8a955317b46f09456925743b4a2242738f7209cc3de473f9bbe24aa2b4cc3f0ad2447a278c10302ce04ba132c4f50ae90946019840c80df1f4c132806f2a9d020e21e890680df099433c85550106001c3e987cd00de0aec1e0873f09e200545548ba904fe2b941288c910e121e4c003873f03b60024026805305de2a3c3cc840d0cde00c47338b5897530aec62b808295530aec7e3808284a30aec1e0839727520084128426581060aec7e3826484a30094128861b1fe5099613289b088c70d34177426584ca118c278c08305760f042a4807717820bbc0d58799187e15e2231c3c10576020c23182ef009a1e4a231c06f0f9a020c2aa8d0d13b600241a6846307aa469c02b8ade84cb1f342aa80830fa601bc1e084f107aa09944ed45558106002400387cd08b2151460c8a5d1efe4f9c6548d6889e3020c00382bb07822b7c024936d1e2d099668684f104c9118e31089c1121e118c4b144f1857601dc1778357271d099631089c1121e27544e789d11dea23dc5908589175202244b18aa926bd020e3e987cd00de0aec1e082651fe613c42aa8c0905da0bbc0419507189e0e5c36a822b1fea003460f8bf90a9a395c0e7937c983f0e043c9854d085a1a1c4d88d0d0c42243c4b18c7110a930262aa84f1070209947f987d30f9a01bc15d83c106ae0d347a9879918120bcc9889507189e0e5c13f86d5045607643c98689001a15342148e71267e343486b8c1791ee2c84a404c0985760f0412d8ff5035e3d8c1cb89f91816002c0a88023189e103437180330991155615d83c10aaa0bbc3cc8c088aab09947f9871f0e120f0415d873f09e20e0437287d30f9a01bca83839715ca4ea410583d50016068c0c08a810f26155454689d11d3a4a1c3dd88f5116a548ca9a9542981301bc1e082bb0e7e00541328ff30fa60bbc76e834d034619b40068793085a42d42538b0e89e309947f983c109e22b3c38e807f08ba3b743cc866d0afd13c660b82651fe61f4c15d83c1183e309461c8c4509e2009c392807f04563c5a278c06f09ea13c47918c090ccd31167f987d3188a1c9427a8f4f1e4615d46048547224a31ca622ca3d0e1e01fc7ed4c3985760f0413e818119263c5c61bc07f147930963e9886700de0aec1e087990b6a0bb422e801702fa3fd4387822f04fa081a60fcc1704ca3fcc3e987cd05760f047b1839702a2307c177845d1e7a1c3c27584f50a8a17b47a78f230c96193c2da93750a2e1a1ca8f4c1f85760e5c0a8834d1ea61e644fc840d235e00cc54b876b0a8e150c2a286891ece3cf4795857e8ed715d42bc84f50ed5305e1328ff3057600841288b19181509963e6806f05760f043d68c191e36099461f824d05e615a43c9426584ca05f4126800d183e305c611cf8f0cdd307e04180272a8a3c5a60cc60d08b1305e010812b1e2d302e15d83c11815304e3e689da80df0d641e082bb05da0bbc0378079182634a40d18acf001a11243374c138fa627544e794f90d5254944964293852623da605d1191ec5302615d83c106ae43e495782ef08ba01dc03f870f1cbe03fc0178151045e3d8a603c5ab08f22fa45fecd032a612fc68928be5885a1a2a301c6030de21e825ecc025035906360c6853f10fd2f1612b82a097732b3c38f8709078a31e25d6c70f29492eae32c8ea897433bec3138d38971b14e43138bf096af188c66d435f854e0d7a1d2c3e306420a9c1d24b498c4e2eda29dc02104464312100c53b04012d0e1ab826c961b15ec2798c2a96070ae486c4a5b8b3a055ca724a2f9b361ee24dbc39b1db506ee136834d037522f615c82bd16c6461c4db485f8b560d6406d807d1d291fee1ac82b9178a35040a590828fe711e45de8afd0a1e55323f1d0c91a011afe0d4866d0ccf005425546559b0e2bf405091728b2f287c23f81cf221e2c04851800d058631448508b56886b25c44df891d175e261a08ac547089615f42a08674807b2b2455285331db61e842ad8247022a137c3fe87ef003e206443b88bd086a)) (q (ReplayFast.packedGroup 6 0x30a2727c00f13b529762298acf22290b262a2800f01f60b2452e8e810c96193c84c8bea9b7f0e5c13f822e92ff21644078659297225fa141c28303bd319e6df950318ce53c47278c670a86152c4a489d510a2276449682d104e1393e4b189959b7e45d43c88353132a2ce400c4d898e6e4cca633cc6722ea15342a187751b11319e6df950315f126562d985430a9e0d4c4ca42d1854e0cd41684af99b7e150c2a5854d1292274449683351c9e0d4c4b182a715f221444ec8c6713aa1f4416889da98cf0ecc19a86a916ce273c475884f18ce2a0257ccdbf125a393c1a9896312920cd42a1854f0a9a45d43c887d313aa0a5472b82dd15021f340c494d102fa276c344910f15f21cc4466839b072225e272bce57139d2be615383e315f1395e3e986a913a933561288cd49c9f2c6c6df4e49a2ea288c2c8c5910f3536fe4a48dbf131a27547248e4b8d6a24b2724c54b0a8636fc4cf89c1121e018c6f989d913aa263424e86a7139d37ce8238f9a9b7f150c2a587d310a22524487899f13823e744ec4d8d8f224d0a48fc91f2b1a240248fc3370682247a041c55d0ab6018c219808328e624426c4c69b27be412c8d1898e9af32744634c92d157f1a744ea4227a2ea089c66a49518ec654ca455d19709022e6a3bec9510efa252a16ec709093a102c4558a930b56150c3cd879305ba05fc6518f5503d235e2549c7090cde102c83b923100de37ca455c7090cde102c2258449084e41dc0378d8c893b540c24e88ab0a9a002c0048bbb0b5e11c41a8859f0b46055c63448ab8fa613e4a4b4899a9ee21561ab8b02893b1f4c27c858113aa274424e8fc10d362d4224ec04b0fa613e424e81b72a06219c4b18949054e206c42a87cd29a2276c20592871131206e4b18949054e206c5688abf0bd1127602587d309f2540c24e88ab10ce41844ea8ad11292258c4258cb5182522aea8187d306a22eec00b820722c209e46df90a30019219ea8194f706ae2a4a24ec04b0fa613e40368855001a0b1c0ce8187268e102c3398a810ce2082c43382250b5e19ec22786e50f5e080c3e689db099e124c24e861d250e22ac01a851d0c464d6447a88b513a2548c4e948ab81d632641c981550b4913e602588ab10aa13e400693c1112b072454644f991561f3402582932a061f4c2a6847f0d0e38645fc950b112a3624384844916be551c27c48959c921dc401888949157540c02587d31c961a2c343950b143e288c0db91751c32005c83b8dfd1c924184613800d234a45444554e4b9c961204344950308f2005c3e98c8906a21cb4025847f150206a4830897915a2258c4258a9d0f9a28e44ed4e4b88f2012c23f8a8103524f048ba800d2a0606dc0e787cd0f26215415288ab9156215c4b1881b1d36276a724cd0526e9390615c82bf230e42d271cc4b12219339e1eb8ce69c67271429989a280b301640064e298be617bc2898c27099536766ce894a814b02940064e23936a189c4e249c39c66270a468c8d112c538662d784791466146c63e4e158b5e11e43ed87c50f3616948c2915101420d72041c083121138461aa93d68397300c0e59175253938360488ba09bfb0d5c0d48adb0412095c6fe4dc380f2370a6fec1a91d212ff65fe95310b3e169401890d08a1f16bc5de847915fa143ca984ded801654e26f1c4490ce9308e43985d28137026c611800c9bbf42b4a2f8ac69bbb06a456d8acf0f5e4f5a6eccbed19a137561e48ace9ba701e41a582ee9b9b003c30d4073857e01cc1794dcb80e600326ddc71f2aa136be24791b89b4f02245d04da3a2ea2fda6d0c71108e614ac28786869b37363c03980ef2a5a2b926c7c35922892d2e5a5879b0ce6127c00b4d8d8dc242b444f9113052632426c4d07708161c2403791130cde1ecc91882931be5361e28b81570069360e0e78349206645a26bfc34f231135e63378671215a227c6b6cac70a2a1b726acc22b0cde335c5638f5e9aaf4064ad38d469aab443c3459125242a488a69cc00b000e5344338474f8e9e5002685c00717323d0c28c87709a1345d43c94d079c321e82128c03104a133b615d839699cf0abc7358d0a99bf23ac4728859153a1f0c5354cd78dba14543704cb98ebe32e266ac54d0a96334e36e86e309d61322666d5131649330e1d98fa4997b0fdc76840d78b720d6403e80d696931204781913893270d34a218c02932316ec00991db18ea002481d8031091654c215bc2ad056e2524037897890ab0b247e346059326263c348899085270e0430c806f129218141c085f7133e27042999503121e018c149885495272eec00b4855870218643e987cd0c0a21544ed89d50b0226345a88fc112c60f8c3dd872d0e6e2bf44e84855933e17dc1c086190fa61f3430289c10a66540c487806313b627542ae8887196a258c1a889d510aa273c2cb949290ab1a9c4ea4605870218643e687d300de17dc31086051292267c686836713622d2448782c116de221c54e934310a918161c0861900de18144a4440d872e0e440a8840c8edf2a4c7dd46058702188430c87cd0fa632f4160903d2a4a1dbc302838129e218623b7c35b0edd181668689d10c0a26c265ec99f070218643e686210fa617dc1b38b499a1a27044b189d51362276c05382a706422d2465a83e31efa2c9404b809502ee212c47a8d7110fa38c42e980e50842) (q (ReplayFast.packedGroup 6 0x27e007845900da027c12d854b0596258402a801707960a2c0f5831f13b2517447787f91d810f2e00b82e1013e01b412d854b0596081c18f800f08b22584830854b00aa276c4ec945d12c62b243cc8abc85c3003c22c806d013e096c2a582cb12c2418402a82e083d7003c22c806d013e096c2a582cb12c2418402a81eb040a0b860db89d928ba23ac42c89631e6e25220f5c20300da07ac3c0868885970d445dd8de7002e0a367238b6104a606ca12dc055013e003c22c89cf13b2517447589d30ca6267ca7489b0840701540c1c00f0fb503b62a9800900621b9a059ca35076649c45e7409f80aa003c036808196861f6a02ac081013e2944059805501da0f1c0c181a506ae471c17a82bf22c5060e02a80fd8fa64e3a078c2bd1c810156059809f0c22184c52887d3010201b400784590e3e19bc0d094491e9a00543c980551e0603c4aa6850f084a2d6202acf4d001e015421294ab2a9901567a6828d001a01542fa40f18c963c0c9ba954d0d1210946c581d881db0204036800f08b2096c72780ed054a4d0c83040ed801e020422c89790166003c3e9808108b227541ee94db036102ce3e9809f14a202cc6dd82ca8167027c07e861314a217dc3e9808100da003c22c80b32a4203b438f866f169a2d64212954d1e0652aa076c99f13a6273c4c68653087a54a4a0987f68167027c07e87d3010201b433c800f08b247840f19503289227fc00789d313aa41843be8a0f12c2258c75e88f710b23ce447a8861109e267c1ce80b317860dcc170816c813f03c404080ed01fa080ca9083530fa601b400784590f2215442a9800d03aa0c6418a809f23ca120c39892c881e3080c3c982b9040602040368de7001e11646f780f10bda3c0c55440f18fa6060c078420381da03f4040800f08b2080c2a5950307961e4c58e8ab3150205fc9a243cb81da1f4c165c0fd29f1080e07680fd0fa6020410182cb23b2267c059c53101650b2e3e9808101da03f4101800f08b227fc4e982cb139e0b864b089d50ca634740d842cb92c60abc4bc420381da1f4c040806d05c203f45a9835b001e11646ee82030f260b2c02a85f3030638a2170c00f01da03f43e9808100da11645a38979119a37b47a690b517ea469c215847d155103f6040800f08b24bec92a40ed81da154c5fa80fc83633af44e940fd81da154c07e95b70be503f6007808108b203f407680090fa601b40c194bd09961444994868d039e0204036800f08b21a340db881a830713acaea40fd81da154c040800f08b237bc5fa879300aa17cc2f78e291ad2551a076c08105c2003c22c81b101da2b3c987940d0f6619c43c98b41187903b6040806d05c2003c22c84f9001603b4781910f0be206dc0c181d529a2047408f82f3103503b63e9808100da0b840d884f900160f2c00a80230a5603b462f8bbd02fe2a02076c00f01020b840d8806d09f20f2c22c80fd0bda557c3c880ed006a31fc0d191e081fb0b843e9808100da06c427c800b26621554007954d08be1164311863f0c9637840a680ed26ea342c297812f0d12258421a80fd00b653443de86731abe23da2aac7d3010201b4007811f0f5e17c4338864b02f64dd434444f9801a3d346f085ed18523c0c23f863e87971f4c040806d001e13e41018f4d1bc217b4781863e8407002c8d1819d0d2e0724511912b0d12124c3b8937b040506c63e9808100da0b84007845903620f2c62787b3023e17c42f9854b0aa2192c006937517f64ca21e5c00f010211643e981b105c24ca43e9808100da003c22c930f18be1e4c1e58f4d0d2e0724a4f41b18fa606c40118c4f27e106c617081b08797003c017864b174506c6040800f08b24c3c0d842e18fa60204036800f01e2008c2738a4b05c10cc61ab8a1a85c31f4c007808100da03c425d82e10f66116461e91470363317c3c9852f132606c2170c7d3010201b400784eb01e1096e3e98081001e116499440f181e2567c146425788fe1a1a078c5150ee252f4017924681031f4c00785450c1a02040788f231e9e3ac42dc85b5254612b417087b30dca095c567871f00fe311c311864b26ea207c4ed928726b24cf447a42578fa603c479185b50b72005c040860d05c21ecc2a28eb1254613ac392825b0f32095c1048b4685c303c479185b90a8a020475887d30f5e095433b833105c21e4a198c60d0a8a4a8c6c08c75187a3a04a3442558252096417583ca81e3020430687d3001e4c7c8d681e9185603742dc87990b6a005c19884530aaa03c4737811f12920f2c12c82550412193a078c00f0c1a46b42aa844b002e037498f85450f662b3c336879301e20bd4006894903060814327d39912f24a1c6b1433181024c7c0f485b50c1a46b42a287d31a2e378419885ec8aab18342a2844b08a64494a06879303060b26078800c81030204a7840fb8122029a040c5550c1a151400780fb0b5616e452e8eb12b9236043258e810c9e426416480811e6200841ca9019045d0b263068007059131d60408f31295d297607d85b50b5618342a287d3001e46b407980f914ba345c2f6864b0c7e4dd428b86871cc903ee30685550a8a1f4c2ba81e9235a03cc07c8d8102ca297407d8e571cbe31d4732d32d2395397e939869123e5395e0f485550c1a15142ba91ad2b02360207dc60d0a8a15d48d680f901f6406491d800d084a) (ReplayFast.packedGroup 6 0x29942ae46e78e761afc03985f10e121b944ec86e71f8216bc428950313b226545fc87a111d6213c3c982a515a11b9e35f95030dca1c242f880730e76267c13788510dcd1cee35f873b0e02525a39dc5492ac105ce0b9893c8e531a744904725829604ba373c949121e018c91546bf8e0235e2342d3450852351a2cecd050b3d14ae5f68de688f723ac445931887fb3de405843039122072e564946481a701ec2dc80d2819f4b9c96b858916d60244483407380e60aec15c859d0e1a39e40e5835729ee06a45a5879b2a4a219c06780c501960bd47fe8673023e48c4181822d8eca1d8c183803483971c2403982bb05721c040e589d4844f25e44b1890f175e26c20e5c96312f227644e88e61125901ce2ce85f11cf21c2c38486e51c361e4c0e5847b002a01cc7ad8227045a0ff48ba86970c3221446cd800d085239c43cc82ef00b62764514807087fb068c70f8c5923fa077a116c0730b3a1c2c7ad82270f2614bc2f887090dca08b463587cb22ea1a5c311885113b226344e889b11faa2daa116c70b0e021674039852d1eb6089c0e587931c3617c473c870905060ffc1fe87c91c3e00d434b86191b360034216842f0a39089e3b287630daa00d41ff839080e7072c3c98e1b0be239e438487010dca01cc11381a31bda445c1cd9251045a3a32252d5af12e5089e34b88510d0a27620c3c1a3030d01ce70d847b002a072c2ce87930a5e17c473c870b0e121c04372852b044e488435f85af0b6a37644cf885100e619b47f284a48d7f00543728f670956405c219885126322144443888b147e23ac4e887a11fb9089e380870b0b3a072c373852b1c3611ec00a87930d7e1e64681822680e719cc219844523560034445807311d60e6c3d19250844f1e643e28f670c8a089a35fce1b08f600540e5859d0f26457c3e587990eca1b547b386bf03be061c8ba46e79c3611ec00a81cb0b3a1e4c38587011eae1e6c7ac866d22ea1a5c2df852b094a10b42458ceb0dcd14ae295850d0dcf48848af469791e62e1a23dc1cb1c3617c473c870b0e121c043728bcd25f6363c23d839b10a24944342c7a111d608b642c8230839716743c98e1b0e1a1c2c1a68f571eb232ac7728053195e00345e6842f045a100439481ca845b08b401a87630dc5193e313910a8b3b1c242ce4493a7a2124a2f8c709001e167638087da8b0b0cb44b545839a224b7c64d45558a8a131c225892a8a6314c459587968aa717cc263927889f314c457044eb8a622222249c0350ebe40aa22cc12b187e183403b824d1815106616a855f083236c215fc0a306a600649f587fb23b505260448fe081b701ec307857881af01f41ac85b90032036c5e580d70292116442f80b51d760afc2298e752a1a0bc222cc0d706b216e45e58149135e34ac05a443d80fa496a21acd1711b23cac36d431186223ce21e8c329054e0f42202c7ad1a622b3a1e8c1910797044c1d98ca685c311645a4927908fe31f2162c00b051b11fc85a428b95fa1f3470a425b88f2311457e415986a6028c0ac8791166245d20acc3530b66354c51081590eda096a0acc5b3144212046a981590e7629c416182c518c1096e8c3859d18a1081e23c8b9922ea07aa102c07d1d15080e4e881f59b2e276a0d9c081251d03b62d58aa2813f0f8c6e0408180aa003c040809f1ffa03b42da80170b56015400781f50f3206cc3ed41fd86a20a320fac0ed013e3ff40db81cf129201544ec826f12c6015400781f510ae216456483b305c21e8c1f19527274d07d61538fe11d36229a0d9c207040a2c9c14e81b282e70f8c4ab40ed82e61cb404f879b06a20c7c5518ffd0a8a015400789d90fb61d548b981f5040603b434581fd224903b60078545036e03b431181530516096c2fb8ff685c3255c1e88a348517239454e87b9123a26fc2c2897084b71e843d2939507a241b48ff40ed8392096c2a280ed0bea487c8c9425b81f20a2a0fac17300aa003c3cd87db0efe096c0fa86850951096e04f817300aa003c3ed877f1906151470c878122e63ff4551868b04b615143c980ed001a464c249914884b7027c0b98055001e1e6c3ed877f190645cc1a88ffd13b21cb455185450c4605640a9825b0bee0b8480c8a7a85c3258466f930a84b715147fb4173813e1e6c1a8831f15463ff42a281731e9207ac3448687036e07240f88473001a003c02a89d90fb6096c24787870dca39cc9de8c931f12238c4b088eb10b2234212dc00d0a8a28c42bd4173813e080c7a4817284071e6c1a88aa31ffa003c0234173813e1e6c1a8805515463ff400789d90fb60c7c2a286890d0e07240f881730062120c0fed215187105ce0078545006a46bc781945f08fa003462193f50dca3cac83092170af617dc02d930b080a23944ab8d9d0b06251204fc09f06b637fc036825b1e922c04170806d006a3c0c007845900da027c170803504062d0c34b8f4d00aa540c0b980dd03fa17ba170c00f00da027c170845900aa080c5a189db0516188c66e88f5159251744b1936f130a49a468f41fd8bee41844e989cf0ca62764a9481fc85172d4c01880ed184e538a12dc09f00da003c22c80550e5a080c3ab917304b60a2a170c54b0b660284784428b93b6403c97e425b801e073c6c68d7f143e30ec5ca41eb9c322bf204fc20300da096c2a582e1013e28cc8d0863d22e5)))) (q (q (ReplayFast.packedGroup 6 0x29b43e689d900d6136c428938680d7155c9a8800f13820b8c4ea935105f21cb4536898d09b6309c4a4801713a6258c48787350e66164444888971046217415984e3139e2e241db83b500d5138e6fe8e4a85671ba4257851f0bfe138c35386b50866273c50a892c80d7024419588010ffa205c4048e5b02ba0acc0358f128b2331dc5be44db91d62c844b1890f06560244252c58909b6332217cc08726a2003c4d8853913810b8e4c6872d14da2c04151ce4b13a9021e61489d914da1cb412b82e305f216443ed927912f22b1400788510d12364c0bd818916362bf400b89d5260e274c1519345228e021c25242a3960237f415144a585464364252459185c61e6c2d794f882ab1a1c24085a10f9605547bd42f98b221a1a171ca6d0e5a30a461c800f05f22144171852f22ea1a2457e817b1b2647d457c8ab085c70be4536872d0c8a2b8c171868895c730e4536872d271e2b8ca7c4af9911623ac9414ae3989628ca322ca6d0e5a095c8d342f998722be4536872d04ae1a1c34482f9150e1914682901720ae07348a3835c85f3150c536872d04ae49e44bc8689036e30a44ea831f01120c3457192c7039224b44b1829507ae0abc17c885910da34044ec4ae38b5630e42a18a6d0e5a095c93c897915fa1a24614800f13a62754615857b0bee13cc30f8457212e19c40f684a593b21ba41d18ae311de1fe472584a4987330a43ed4af995f230a63e6935095f327641ac835b0e5a29b457e815913a60c7c12b867913aa1ba44b18af9125a0a543f1927912f1309e99b89d294db29b44ea4c0b92c6276c9a88a3897eb213c2ce4bdf95a21f6a528c74b0db90b2e52882ca979f1e442ba4bcd94e6202475a8e3497971e740c141479b02051a5dec1150356390c2bd82ef0896451a08ac2f1022a0bd212fc0690002097a5d9c4510b6a12ac253850b0e6d2c6658c8380975f4dac83c87869753351c339866f02f61de434444638572118a08ac115228d0f1e61f83c70c2e30fc56781ab17520bcc8a3844b0ce92ea661f81ab0c2e2b3c2b9867497470aec2e28792972b23341c08978970f42dca6784570af52d765fb91750456335462c4b53823a29ea5a6c2a707c6380c51a4b4b82520e524f4c50513d124f602b879292030a1c937433b86762404197893c83a735545a58033005e074c9b3942529c92d2e69d8d54921b2434031899c96930b045fc8f11096e3d7c11592a522fa00d48d88c50811f14e4314808f0b1108161aa8204968711c464040ed869639d2023c0ed2a06011a5a0c75314c12ce60e7868c892f45cc9334279839e43c403b8c552282055401a917304f212d476a84970f0d2cc62d58fc100a12cae3e888cc95a30d341364ab38bf600f2554c481015629d4042478585621e1254dc34f0146287c5d49140951f18c47db4a7b94f6053c0034a7ba5ee053c07f43f5a0660c52193c327054e0fd2539c62d1fa529c61d98eda94bb018c6f942cb96ba0b2a528c3510b2d28c61a682b9062a2a3c0aa909e94530d3415c81d5062a2a3c511c155015d2886668800c943716e47ec42dd85ba3552507c17b035927fe2a581ea93d701dc9a142bf8b660afa4d7c44b24911cde54b8b048a0b1cdc28240518b561f4ca818aa304de0142282c335054e0f8ca8b42678a0a099c4044993a28e0bca2e2c5c519f525ce02d805892d71ddc35885208c073ed430187fd1dee3ad43dd492b87ce312201ecaa5007a3b6248ec34f0b622eca479c2ad00be0b52468c83b038520fe73c8ad88f3f16a485546cf8d9a1b3c39a8733107d0fa615787e90fca20341f4879e914f029407480589113338c2e487a090cf075440dc4b70f25057e1a0815e8ff735cc6b547f785ee2a6a15fc159057d0c46190831081670b3405947c98d7229ca3bfc7b521ad1a1625b8684819f160406743cf866a0f3a2dec1532b1d1676a098ad08a9b15342ce45a5866e330a13dc75d2055074613d81d08b270b0c59c45519e9a48ea0c3c2bd030d036e2a280da86630af4198454f8572374a278c74b19e506ee5a181ba88b7154422d416597be3d52081c2c1197903d63ae86da80ef46446c5400d80ee0032077c0ef001903a6074800c815303d400640858152003202bc05700190136026800c80930124006405380a6003201bc0370019002600480848203002408040ff801203fa058c0090161001e00380fe815f001c05740b5800e02d2043cc0322ea3d6404340d588ea16c42d24087a2ea1e442c9831903020c5c8cb84f10fee100c2a7800f07f6040c0e381d50a8614bc3e4808702ca16f406880d50b6200622dec9d313ae247c3bf87970cb216f446947f79cf2335a278c7910b260c5c201854f001e0fec081831922ea493c68291970a9a53440ea85430fee0bb43e48a8108ea16942d88f3309e218643e789d50efe1a644eb47f78f22164c18c9175062e0fec2a7854d29a2071c0ea812905e20f343e7877d13ae1f265dd89948efb1f243be89ea8f931a648b24593a2ea153c3c8800f0156164c1fd90110302439463d45938b2645d42a180a329ae25e40518543121e267c6a789488b27164c3cd89d68eff25344f689a3122644c4717897c8efb1a8449a476d8dce1c0438487de812f18a404b8d768dcf1b9438087090be201cc35f873b0dce267c4ea885113b21e84475888b0eda5494a4a476d8c42) (q (ReplayFast.packedGroup 6 0x40043d286e510a219bc2b1c44b0ac64922481c84d15921e6c18f90011c422a2a434c18920390cee166833b12420c9447f47bf8052039a39fc85117a91cf64308ac9055228d41ee8b670dca1ffc589820b0e7a1efc332935b10d2294439f89a300da1944571899c8e7f0f744308ac9146a1efc332935b0e7e0aa42a28b670bee1b943ff820b0e7a294442683a9120616d448449038f3615e418f8c848e7f2b245b38a350dca21841ee87ff04161cf43df866526b6294458989030cca213415482cd06ce1cfc98d85cd1a31240e39e836716621cf45648a350dca21841ee87ff04161efc332935b14a21ed468689b1120644dc484d51113a1240e3df8ac916ce21841ee8b13021a28d427087ff0552374442683a912060c7c5458f3f0ffa05bcae3490399d223dc42c83671fae29da434cac90752155c76d89c114a201b23dfc73d0eea2b245b3886107ba2c4c0868a3509c21b941548dd1109a1efc5458805031222ec37f86b90ce24d6a303cac916ce21841ee8b13021a28d427082a910fe173430347bf959228d43728b67059a0c7c19a87bf10d2249c7eb891e90d32b245b38a350dca1cf43df833706420c7c3ba886107ba2c4c08684e10ffe0aa46e883a90f3a240c4348fd712b921a658d95251fae2684428886900d9240e481880512123f0445d87fd1b721bfc1098e1d0d8214f440747bf866e0c8418f879d0aae1efc4878851139e258c03690250b2e21a650f8b010cde109469947bf866a24b239ecac916ce21841ee8b13021a28d427087ff0552374442683a912fe00ec40288010ffa20d44228817104a275451b873d18360cdc034908d0ab2039c014817910fd1cf60b7819716ce04341ee82cd06ce078c97c93371a6e38ac43480290e7a2a7407385cb0f7d25fe16982d7066a05bc4ea8805146e25fa571c5cd10fd2b5e3348e26956355c400b957e954317dc5b94a6d95021de43398a53884a1a1a526cf55072d15467a685511ad217ca4f4c7911f4645d24e1cde10c7e17b24d9c66f21661c9a4bfc835032d25a69919309062d192e005859084b309640948026835b19c400781ad0fb618340f482550f6508ce2a2800f0f2605fc65181e90fb506b62d58b050b72005c33890ad097e13141198545001e1f6c3cc860d27ca52a43c9940d0f66192c1528d8b02fe3a8c01086dd035a1cb464481b713b609bc4b08cb312c509863dc82610f75193e4e186911c45030e35f80c284c3193c1304729994a266a341cf1d00662b1a06ac08b0fb5030e338866f113e113c22285908117276c394897f1486022c34180c3246e24b406189d5204a12344d980d513d225a2061c0c3177526ce5dd831f128625741f182a70a0a096c4d14683802a143c6bc44198d3a2742045c9db0e5225fc5218d950cca12343108d0d149a247c4d989c1125a267c48789b1129229947948ba10bf217f447b808b1116213c59084190d062b5a526c97f0e52290c24689d513a624b44cf80d51291290e2058709113e19bc6b686e0936727044cf890f136225247948a5316dd25fe5ca872980de1ca477380548e5336ec33d83c913662e440378673088a451c1798dcb13b6232c6ca897925f600543c98dd90a5e143c4e892fd11ee21644bf94bb055e1ca24d9cdbb0cf6008c97d80150346290c6d089b305722b0c1a68cab1dca16bc84f49b380de4bec00a89b30b5e11c45fe4a439b76068c33d83c925f6451c6e58463034601bc68489b38c42343411348cb88161c24856866f158e113c22280331e3a1642464c7db0e122c120f5c54303d5208e15c935d228d1fce2a385790aea01ec51e91108fc710cc6a28d548f5701f45de477380b6118a399c5430b5644e42d18157170d138e5fc82c117a612dc115859119ae138a361c151000d1aa615d86970456293465445918dba1b8428a84c889c732ec0dc44d799f21dca159c39113f22a8420641b9a2fa0e4206ac0550371030e23c87f32a9a030c78180d48373078c05b89db00d626348128295066a31a44b189d1054e0f8c65987bb04b606e447b88fd1a1a26c44278d7b0ff2029c6b88413288e0254521408788a22b140648dc480d701ac04389b080d7135c271806b14da27549a882b3094b232c1a8807718a90ace007872d2a4a243c4e0853913a6258c195809105662524a87904717ce129447542b3938214e415989d289af24b427189d500d6021c536872d052a16449a8800f09ae4bec4a489d312c6416435486e90fc6273c4bc868905f2191465b81d889af1cb4536806b09ae4e3c17cc2f90d11129659084a489af16449a8800f09c627540438a6d1b2a1cb4502904709ae19144e98963121e0acc5f38091129223ac6ec8b2103b2331a322c033005e18fc3d544d7a60e135c475459189c61e740c184e30f3a1f6c0358a6d0e5a1644200840320551646536806b0e5a138c3e590250e5a1a1c344906f205611cc6c381d51b162b541278793096e411c9858bf511d5147e465916889c730a44ec44db9192380217cc5b52156114425b817b0ce50b8e4c589bd1336303c4d9406b810e26c49a887cd13b227545369351001e0b8c3e682f900d6274c4b1898d056625241ac8fd710a2267c6068433056a285472542b38dd21cb461382a711d623b44078859164222e433086c30d8a3afc34386cf08be2c2a035c9d505f24d4400782e30e5a) (ReplayFast.packedGroup 6 0x1d74343800f0f9a095c57e91751a0a36148d4815514c239fc0a584090b6625e408b91a70c32214413789d9054a328c1d18949262e0f340978eb7133e222c0418533121903ee9e882bb1eaa252407d89db001e1d747c089c10d0e095c3e6803508be10ac4d889d907fe03d429c91a90dca188c4498a3481f70aec4a48f55054a03ec4d8950304ae11fc487872d0d160c940db933281f70d7c07d43ab85824d0a07dc0fb13820bdc1f18b2511ee21645908c1925aa1ed47fe8c8f08be1a2c0db937100de017207dc38116323ff415d82c1121e252407d896286bf16043da86231a1a0e0458c8ffd1bae0aec160890f269e25244b1835f13b10ea604883e318310e9e2d484510a922bb21bccd3922e90cf61e3857d08a6112c7378992861f15246d942f983520bb459e914685bb03bc01342d797561e5a13cc1cf1fbd09ae803819b096d097e2218574848b0be43bc8b0484670be43ae88c8842f1c045284179881605e46dd87090cde42b446584e7246230fc9f8417994b24f920b7c70908161f4c3e681791486227c0b78a490466035454941798e1219bc205806f1dce377a0b7c7090816290c44f86dd14921d840b7817b183e3d34aa5416f8e1219bc345849105b904f6221857a822f1e4c8ba842d090614444528c7081cf50949db40b38be22c12034d0ed138501760dd87da808b569c33786730dca0624059403fa4921de4212866e800306344ed8ac920020ea43d284e1007e0914000886105520f743ff8b1302de043440287ef0ffa22ec450804510fe356c3034045848a19a436086fe807f213415483a905ae306c0008861159240043d284e1022e0174332803f00d21fbc7a0882b1032011419f887f0d820dcc1bc813d0076097c073404580022b241d487a52002138442682a905ae0174332811700d23d0401f818d000a2184501804512da21fc1f68178808b06340028a0300022b241d487a52002138442682a905ae0174332811700d23d043fe803f0dca011460d831f10c20f7419a87ff1626489c49b8213007627b481487e104f2165c20b912482f31b043ff4069909a2dd41548861159237440c6800507ba280a01fc05d109a0aa41d482d715921e9408b90011836001443083670a5e156401f8179046e1bcc11e8dd106f204f42e680e71052205c034833f064a27d44d489c912da1554aa54179807e156408b84e10fde2064716405d909a0aa41d482d715921e9408b8c1b00ba156401f8e2d15920ea43d2900109c2063443082a9102a206441287ef1ca608f46e889e706f20fc42e680e680bb213415483a905ae2b243d281172002138460d800510fe05e419f805d13c63a4ca034179855221fc564900126b61ae442683a905ae1e9408b84e1008a306c000818d000a2184166821713c6279c7a09281047a3744688893f06f2277401d865d0cb61fac3f6882b103221140bc825f9db601a210bcac907521e9408b900109c221841548e531ca21fbc402882b1032211412f82170bf60fba022c001109a00145ba89fa80030014430884d15920ea415490010f4a322c1dc84e10002155c022860104d6306c16b87ef100a2064422825f067e275a135c04510c22b241d48005031a322c1dc87a5200213843008805108a09ac2e6883505520b341b3887f15ae078c359922e808b00042ab8ac907521e9480084e107722134022830f067a0e9a187c045061e2b2480086f507521e941dc8c8b10c21cf2022cac9000a400437286f507521e94000855709c20ee442682a913c619c40c48fb905ad00065648005000206344d483ab107a20941dd8a0307d20ea43d2900110c221341548f95008a0b5c2ac805f07de21fc0bc837480030fa4564818d20021bd41dc83a919161e94430830f000226b47ca873d808a04348aa826b02de3b3c42040459592400437a83a90f4a13841dc8c8b10c20aa43f788050e7a20ac41a884510fe065c13580450e7d00061878ac920021bd41d487a509c20ee46458861109a0aa41dd83ab100a209441e883504d60fbc169833d032e000439fc16f25d10fbe56483bb07521e9480088610552156402f887f01ce04f439f430f95920ea40c6879d0eea1e942fb900109c21b941dc8c8b10c2213415482cd06ce306c16b831f067e045c68887ef100a20044158819108a097c2ac805f10fe1cfc1ea8179245a273490c8eef1b16315477889f082f30fbc1f88179061d1cfe3ff8b130f7e05e21f4cac9075200140c687a5200213841dc8c8b10c2213415485c71db6180446089ad0fde20144008819108a3e541f48c1b05ae0cfc12f43e995920ea43d286012002138443082a907d21cfa135c3a905520dd48aa826b1c551cfe39e887e87d3173429f816f22a906365649001109a0fa45458189031a36a21f4c0050672275a0c6c00f1382001456483a920021e9472984e113ae1804400884d07520aa419c8b751e7e0632002c3e9000a2b2480087d12add1cf6122916f15ad11862308ac90f3a1cfa002c00508c3003c1f4c73d13b500164e08903121221343ce82a91b9221442d585b50b72258c4d8890f131a14e4192887f1516062400289d102e319644e9808f8dce19c2002c539055221fc4268325151605c40c483a91c8a024448185b50b56199443086790ce6112c89281b71fc2216c4238501011e11841f480049213240c56483a90f3a))) (q (ReplayFast.packedGroup 6 0x25243ce87db13b624b41e895a717510f461f183d1139d1bce00789db12c60f8c3ce87db070205944e985451dfe2fdc4b1894910ca3b1c7eb835b125905962a280990c46375c3a79019004a1c1c11193ff1962059436f86f3287a17dc26289491cc62d9c01a83d511d6040c42c896316f63ebc044897290cb23dc3f6c859118117c63f688d08ba30e8c4e7865310ca17443e441ad8be206b2118c23106b629da4e4c61715e9271e30a8c3f0c1a444c87d8a08938b185461f860d0442192a3a8c6a513a91c9e29384aa86330d3c9ee831883c30784a1f87510db9081600983551b86081218acf4f062a30aa0fecd8d1bce07f2385c5430b563d3c576861e85eb1f3468640cba16619bc25580cb16be1c9a065c66f0956129c3858df880e70d5c0d48aa31bfa005c06580fb200a0bd48a38adb0ce6097422480730e4d0676041873b0ce219bc0ce844b13873d5440d41858b56150c1d987a5184e28d42fb86e50aea30ac6d6901708a616440c28ca293733b1c55d8310935b1ed496549a1913e41a24c9c49d0fa6021c06a49918c923d524c7c033005e18fa4c5c12b07920bba478c8f10ce10cbe1978a568eab2bf45f48a950eaa296a18ac9b913e50b0e161831492ff114473890aa92bf0aec115881a8f5716e41ac87aa908311444548df71ce215fc2a48840928f3a5c326408780961f4c5d98087002924be25b857c8ad315a425b43698a860da2486c0330eb24caa046c025011903b615c80ec92130fecac88afe917b00342bc47ab80fa22f43d5490380fa300c1a588bd99b212da42fc85f0a8616ac45e48e9806600bc9b341fd83fa44dc00b48cb91264922270c7ad09c1232694294189183243c4d889630122528a45dc57f0af630fca6284b6810f021c5d9489780fa0d548758f6884d71e441354893896e150c0ea8bf0822b01f41aa81a90229223e40c84b6817f114c05f4845906a2632351c98b0d4626d2420c0c900290a8e151898c907b1ad44ea48358d462742277c45109ee13bc0fd8db490571e04580481983922c9a186cd8b061a016240bc1a915460d5c50a85710229201689184b684ab095433a47ff966a45ccacd460f80f604ba2a8c15716c507de2db857e818f152481140bf8e2a19da04cc54517ee026440b800b01f2151405f860d00aa37845b28551097607dc40291130e361eca05fc099102e002c3ff80f9005e151406380bf0c46093c307881911ea2b2441585510ae920ae2fb94629033003c4ed9361206a1ee40d988348c1f205c005809901f200bc05f800f018e20ac127862313b61ffc01885450b6a16e44ec860f1bc217dc2b68819086223942448a9d01021ee441ac1d91571183e04c8817006215142ee888f0afa20140108fd8817f00bc07c8099018e20ac00789db0ffe205c018854516ca17d450c85f70c1e223c5fc80bf13b24d6c40c88e5106a16e40b4815b07aa2ca45c093ca906b4d6c2a2857b00b6382a05fc0b10b7202fc3cd482b8a8a4ddc50c9138818f003c3ec4099902e151404c84c71bc243b4111927f04ba3a5a05fc0c7017e15ea40cd35b0f41205e2a29278900b002c017854521da08bc6f0857d1d2e12ec88990388fff03e4017854520321ffc87693d31bc220142be92790976131c013822f02523a5a402c5452b4d1ffe2a295a721651bce8d98f5b044650f467646f18de61bc43fe47eb9a1e24dca64896c8f7f0ea44e0433b93b634343bf88f7164218844d885890112203ca4089d513b61efc06a833b0ca253aa3dfc35b13211e3e4a28539128d044e190811310b2204239fc9e10fa6279219dc9dd125e14144a541bd867606f448386a311fd06f615380910e7e19443c7887f10ba224417f940f037a249239fc92f0d46263a39ec9bd074a251237fc9b5138a3834489464f9aea189c32789c686030244197830083d318349f88c3703d1027e04f907a8d8323dc590940f0d2a244233ec72315b1136e31385fb1e5219f452a8e0109b6224421c8a2e8cd3251449489bd05a2257a32ed4ed11d1196e7af84e90c950c5618c8a230629181e371851319a5173653d85a28b2f249c35989a6827b451c3c885b700fa04f22c9c5391d6503ee1ac879b03ce33846fe8a1515b606a46ee82bb019648c427a90cb01f61f6c60487268ab30d3c2c945558b52381a270cdb5034e30fa1f8c2b127890fbe15c8d82879b0ffc1c88223072603ac01383bb193246a451e86db0e9a1f341f784f307990fbe075943687d31f344eb43cd8cde281a1ddc22b044602a407584bd004d0d7e017803103721032171c26107024bf20aacc21257e1b72041c0830eba1a240e493d102a9020e3e6808313b103ee33984251501020e007875d16024f4434481c901060d7c7fe87cd10a20d6c6ff87d113aa0b8c64f8d290d0e429c07a86e50f4223ac427896301f6252480e8793031210b454042e38f6a2814007885105c6267c3ae8689039206dc343845f0776188c8d483d507fe00d4a2f8f810dc63d5493c837f009a484415a8ba7174a221a1ddc2b509b50d7e3e689d9001e27043ae8b0112c6243c3ae8b010d124f440e48083065626c429c93d10eba2c0434481c9010626c448780910d0e117c0db87cd001e162c448889710ba29dc17f8fe101f61e2c4a4881b06ae21445e8899e82ab1d743448687001e33c462e90a70dba045e0128d908107) (q (ReplayFast.packedGroup 6 0xfae3ba879d07d612640c1c18313810fae4a487750aae01b44e083eb14e223ac59084b50b663fec6bc44b5800a520224cc4b513b601cc4a48a7111d653cc427888b07d617ec2e38499125a0f3c2b18c672a420b1493c8ab68ac71f8c8d54499aa062b748d5896308662f8c80e40738bf614cc4c684990eea1e742ab8073054514860d18da287d712d41f589da896b1e744d64499981e273a231c98d171a26c21f5c98d121e392c00789c10a66155c823898d181e273c3ce87750d62275c0398a5d12910f4609181688773381420743b781520e4a19ac8f510fa23dc44585fd0aba04242ea431b94e609cc515430184a2334a15ec5b510810a26007875d0d121a1c23b847319a608ee13e8b78846f11e43e891392306301c3e28ed5002908ce1fd8c5882e328044fa89fb13da19643978be082cb4d943cb410f805e0ffc5f54107884e19ba047c2bd1f4500e638a9544800b001468687d1007227548dd8107000a2704087879d1362189431490470c0217fc04788eb10da00e44968d0d0fa2275414a894907660cd461383b9146a103c3fe86e510120f7c1ec896309c625e2083c005021e1e740839046821f0014087898d1a1a1f444ea808f11d6059401c892d0c462f9c4e9820d1069043e00289c11a1a1f444ea808f11d6059401c892d16ce25244d88dc70c4a18a431192fb021e1e843d28be7121e221c37c83b702da274c51f87fd12c6083440490d507be0c020b2cc01139d043e04788eb0f421b94582866f1b56267a047c0051a1a00e4047810f0fa205940b89046841b1d748d482890d0e1a2464f90a70db622943719129215e20dc0ec417193aa24b434e82a3046627420b2c005011e043c68687d113aa00e4496862302ca1a7415189d104661d748d482890d123764815840303b10596002808f007224b468687d113aa188c4a483cf07aa46a420c410f807224b40028d0d0fa23ab44ea408f800a34343e889d5007224b475680051a1a1f444278039125a023c2fb9047021e25241d9833511c20a8a087c79d000a041e68687d100721eac00a81650545023e4e986e9007224b414a80051a1a1f440358be711da230c3bb8039125a1ad43748be711da230c14a88a311de1fe44728871109e222c00289c11a1a1f444d882a30a7218a404780b725f640946ff894912c60c7c1d983cf054e3ebc20a83df1a7e043c0838e390bb1023e00289c1136218a401c892d0dd22f9c47688c3052a228c47787f91a1a1f443ce8015121e0d0472e808f02cb11442da80ca811f26c44cf8ba709b210cc29086731102220c0c488090fce0ed41068248807300144e08d0d0fa200e44e88165139e26c429c89d502e225241ab81a9011e274c32c81b31116203c34d82a5131a0bc4454805b208e01c20d9c6e9116e23ac4444171800a34343e889c113622754312862902ca273c0b8886311d6309c53883b916ce267c2e585ff0c0206743fe897910120f645894171876600e44e889b1000a270429c8165139e222c42781b312c60a9c5e1880f031205c20d9c3b3059a001468687d1138226c44ea803913a214e40b289cf06a23f040d9806b13a6309c32c8be111ca201c10582a528260fec72a8399062e078e08f8a7a83671b9c33784330ac6411c5d3899e82db0e6c1d1846312f20fec57f8b5315a9059601c89d1000a34343e890fc8073001468687d10f3a00e40228165139d01160d4804482cb0014686808313a61bbc4e086530fa201ac0b285c9182a23b445c86cb1186188c01f896311ca12cc2e784af096226c431489d5100e1a9c1f88885101a148414741658072188c0028d0d007e258c04189d30fa201ac4e0879d02ca066c0d281a9139e47d42e8865312f21f2432282bb0736331478b8dbf0722047402483ff01fd059601c83570c460014686803f12c6020c4e987d100d627043ce8045139e47d42e8865312f21f2415d8b82808b2a8c6fe8673102e127c03940398c460014686803f12c6020c4e987d100d619e40f189d512921ba41d98c2711d623b4427885911720c8480e8fbd054e01147b086c90d9a05b432f866104760bfc0cb80390fc220c2022c18913a6001468687d100d627043ce84b10b9212cc45986530cc2273c3398671212e13d40138237032e20c43f080391cb500fe3e88351225a073c7e084a52b2e005c0628b010f8e0c6a002c79d001e1f6c4ed804512f200fc4b1816500222524002885711ea3fe4357953682cb003c0b2803f008a25e44ed806d1ffa06cc4a4800510ae23020d9c1650f3a003c3ed806d1ffa151401f804512f2188c1ab950f1562005c87694f7036633441f593d3251a4ad4a2a41b3801e276c4e9935b036641d20b2c04512f200fc4b182af001e276c3ce87db125a2334008806d13a230d442b8ac910c215141ee8623093100fe00789db008a25e43ce87db007e059400788cd2b0601b20b2cad11ec900fe007879d0fb605940368d8d127e073c0408689007e1a2a0b2c3510f3a003c3ed89db008a25e41ee83a30a8a3ff489b8017096a05946f38979001e276c311879324920ae455784c712920374678872d1ac505967fe9137002e003c4ed89d307a2274477f88f5159200045c4816487a30d444158b6082cb252442a89ce808b0e042a28bf90f3a003c3ed838102ca15144b186f313a200444a482a707a23ff4022808087a3) (ReplayFast.packedGroup 6 0x15040908e09119a0e5c4c38bc71309032e2a48451216619cc1f38a0f0d122c143bc879107d603242a483e7050e005406585b506c9032e22888bb01950a1e064854908a242cc33983e7141e1a2458295870b6e22ec2bf90a50eba1f52064c54908a242cc33983e7141e1a246268791160a159414380c9060e01ec9808e79232e1cc2183cb050a921144859867307ce283c3448565050e313400a873709550a1e22887230ef601ec33340c98aca15242288b050192101438e80151d0d03262b2805b0a92114433983e7113e1e440c48b050dca032c00a80c91bfe0a1c3f5830713ae1e5c64d88d507362b241c888e2860f1fac4b78a0112aa24e41538aab1a910a1e2b2805b0a921144859867307ce283c3448c4d0fd6062458286e51ef60a1c18384ab002a101403d90e71cf21dc41ff830b140225544c2839d10dd0c2e2c1830a860f052c0a88901113e2d7c12c8397060e101a1f5c3f508a242cc33981cf03aa283c25b8c0287cf114425b81a30ce50f3e37086dd257214548174171a73e05c21d2c4b711790dbe04c8eef1eaa50f41cc8e81045200d216cc5030e6a28aa0fac015115216d4228897f094e0d742a18471234d04265b38a2707662c2470782d90f1a0aac2ea85d30e72042427f81f486b328044b78fe312350cbe2998c110f510b460d48acf1cde3842165c31f226a2c0c9f442bf842e1d2c5d74299a89a169a145c7651a090a260a68e7d02ce008c09181270b723f6a141c4af0bf2174a124c91d0ab245d211cc5a9236d07d65b388e510e21ef41f3827307660c6c40688270a7e175401d81f48377051c2bc81bb0af507d675b82ad01c9079e3f688ea83bf21943de41dd834e36d20ddc4f30c3e048452f418f84721ff20b6c22b18d632ec3254159943a49e2089c3e3074a044c02d852f0af104dea2f82988187055436d8bc5041101ce0ee81df05060a1462c40718d860e5a036c75d0f2646a44559174808b36340ac82ca807700ec08480e4803f01b46e7801f129201cc2ab800f13820114a928a5d121d011603689d5125a011420c405d801e030a022c07300ba258c0f3804513a5017600789c1003e25240398557204a29946f9404580da2754374892d001e27042998557208e007c4a48073054e0c8c1458a4507660f3c002806516120f7c1f08d07031e38e200fc07300da27542ab92fb003e258c038800f208e011400a805d0a1e079c09b89b080bb0114496806d08322752022c05d00da1e740224137aa760a22038c06d1b9d007e036879d0fb6155c039805d069a2eeca94800515862d3c03692fb121e19944ea848d001e2704823816d1db623ac47688e511de222c43887f9174e01c42e985d50836134c02d803b0212110490d926110ea21dc0c4892d104a007c14a83410df23e5c1248415026e0dbc072405d80da4df403689d5139e1bd403985570376411c0fa8b4f0b76243c02e95411291017603689d5139e1bd42ab81bb208e01cc0fa85af169e16ec14489630f3a0ae41a68a290f4223ac445807100b6231c252805c8513243c0028fd51dbd07d6036879d0fb6273c03689d500e607d4252935e83eb273c2ab81bb208e2704299806d13aa1bd4039896303ce274c32991bb1546422c4a441e781060a220ddcbcb00db01cc2ab81e7037627fc03641bb80e6079c2d781bb1f8224b45dd834d12920d4c532890f2276155c4e090470a6629c4475888b109e15842d284330312064425589cf0f0619da0ddc07303ce2eec15f894906ae1f442ab81bb13a253bc4b181f5055e25e42ab807303ce1f4415f8949037601b48238bbb06ae276c1f182d10dca1afc1018b2885a3148433841f58aae01cc0f387d1057e25240dd806d138214cc8238bbb06ae474c49689d1163a243c4ed896307c60c7c659832f03ea215c564887f28963e0c32886e5139e35646d142bf80e6079c3e889db12c60f8c5dd831f059a0e94153831114ca549412d91d283cf079c13842439a4203920f3c55703ce01b48238073048640946ff952512c60d6449682d11291090e3da81e713a2090c0fa89b10aae01b482389c12a520014487906514ba25e44a482bb057e0d341f584db1dea4acc4e783d50e02386c7668fd087d723dc47a8b2117a219fc70042bf8f7e258a121c1e70aae01b40398243121e155c82389c1000a26c452e87391e522e844a4839b11ee024444589630ee601c2121c005204a37fca9289630f720d644968ec71291079e13881e71382155ca94800513621dd43da81bb1292297424c41e78aae0014007838113b606ec4bc84611291060e6f88eb880e7155c039894907d627540f3890f14ca1f444ed82430702060a121c5571be627020f3c07307d627543e880b70aae276c25a85b303ce258c7e082be83cf01cc633894907c64c74188824313a201cc1f589d51292079c05b87d113b612d4a90950312c624b41f189b8896b01cc1f589490aae26c4002952909320e044bc846188c2502a24cc3b30aae27048238df31d862acc39c805f07ce0f8c1f288910a06307477d41e780e60fac4ea87d1121e25242ab94dd070229744e04183903a25e2039c79d093212d40f389d500e6060a25ac4990aae01b44e08073096a215492c44b5896a005ca7b9258896b155c0369047138202dc58e84b5007a224224ccda50932003c4e08073271512662ab879d00b9))))) (q (q (q (ReplayFast.packedGroup 6 0x81c8088fd106a6051c15b8c2b015d0adea4e8157106d081e0c081e318f507f603087d107f6026c1608c5103aa405c8088fd122020d4c1ac890902fa5404338938e837314e44d841b581360316160881a80c3026c160881b00c2276404d82c10016105406281b50f26150c0fe82bd037227643e98b0e83fb01a446541b5818a026c03089d9036a012c0dcc3512b0e0b0a0dac06109b5042606493fd2ad206d2062c06103aa071c06280fd93b21f4c824913d0e7d0316030809b058227643c985430c8e06040bd81d5082a002c3e980c5057a159c30e84870f5e1c740dc852d099e1472062c09b05821cec40d822b079d01863ce87db018a018404d80fd021216ac7e08c7282134d6c08488f515923694a32834d1151042600289db04061ee207ec79d013603f427180fd01361b94a3288e5153a3efc04d82c113b60014959881a81fb026c1a680fd0e0a3d6c22e40fd8136257c66b917d06b22b52062c0610f3a026c16080c50e76138c40d80fd03462c52062c79d0fb61e744ed80611382026c06289d3131a274408485ab000a26c43b78c6c82133f0492c40c588a222a42da913b12fe35f4293870a80c3018404d806907cd018604d82c11b9e01844338e3a80c327044ed80c5040e1e74a3288e510e22a74475884f115e026c6e7958703fa247c1b382b7000a1ee44a489cf125a243c4d889d30766064472285391dea1d043298743021219ac030831b1a2a17fc20d90dc86270ecc4a442b78136561c16085430b5606ec04d8ac507f20fdc18484410069081e3ce8bde81fb026c160873b12be206c1e78186818b026c3728b4926b5026e253809b070227043e980c529e2267c07e87cd13a2276c23180d5271d03f607e83810f9a081c4ed40fd8fa6026c9c7806f01360e0452140c58f9a03140378993132a2fe2062c0fd01370e041a8903d094e1f4c037829307561f3415b809b093a2eeca818017018a50dc3d98021178a3f2a062c3c31e423f2a04dc4a707560e043e682b70582026c06283130f2632dc3b68c6500a50c4e253809b2a4a0314785808905260eac1c087cd056e3f0403787d3207a0d444e082c109a60f547f48c9507260a847e59113149e127c2508313298600d425e80a489a7276c60c89b0818b129c14983ab0f9a0e0415b87d306a20b0418b89d1018a553a189c7b30786444c7908fcb0a4612e424f94c28137129c1d587cd0702343415b8fc113b601bc3e9903d06a20b042df809b09a503163b692430cdd026e16080c522c2071c1898c9505423f2c3b6809a89a70d4418b83d5182e47c2253c9d908cf007c4cf42b79382276c0378a2d0cca127468686210fa64d6447a887d11ee2c8444589d5129227444e9899f08c626c43318283091a549470082b705564b842338d24840f007c4ec87d300d60b044e08557094e134c10384dd06a245040448ba11361137600f84db81fa2762269c557003e2764253801f13b212d63e994f8894f0b0403787d30f264d0c0458995196e1a12038c071072110362ba8a1b0af90ec625984af148d0cf664386e10dba103428a81b8861b0ce474f40cd87620b4a054c57d067a114c33693f08147028c054917518a245fc5cd40a981460b046a985a708fe45fc6a0831d18a2033418680a920ad0b7e8a382df1bc5129603e921088f31eb423c44998f6611e636e8223187d0ab615687e888c314f44184441890245ea20ac617138d101608f8006821f054c087428785722fdc8ba81d5045632e40dc4145850e511a0a0c141028a35da0c9cb9d0326157c26e84390ffa1fa41568d7087d73d6c229867503460bac49743e791262fe212fc4b704be0e921ddc34b15be541c76e4359858206e40f1c1e307310c460b08aea82eb0ecc18882a702e90c2e9f6859085ff12dc01184530afa3f646c08ca307250b761148223077600d425c8bff05b90a1e3f7882e840b16dc1028896848b0f84515417f86aa28ea065c1e307210326163942a816711e48ba85a680d32c1403487010e12032485585b50faa2c140348701019202cc0bf91030eba31747a482ff24f233c203bc287072901a6064807724f211440bf80690ce611cc12281ef0d1501de0bf8451142a440c58290b300d24294063807701950bfe0bf84510ce611cc12281ef0d1901de03b95a481d323ac4728859153a1ef45354069960a05fc39180c9215616d42288a150e2638dc88185b70f3e42cc3728793205a0f9c15280770616117c23b84730eb60ff403a80e91eaa01a406385f7024e0bfc3a986471306056c848879707aa272a17fc689036e0bfc1ea908f06b20bec4b142ff82b6188c847896305fe497c1ac8c3285ff0bfc42d88470b1a26c21acc85710ba2b2446f94e706b10f9e0bf84510ce62c14343868b0ef632b2185d17320550c1e3118d0d21da4e42143d36b045d05fe064817f10461e4a122c0c908a22c1438892130a122a5a0bfc4510ce6351c0bf80cb8f26032622890b30ce62c142a483e70a8a283c44f86890e5a032412280cb117615fc85284f70c3e1d7414340cb8b6a275c2da84510ce615241f390b3141e1a2c06587eb0b6e117c4b1852f22121e5c4698b1f22b10916065854908a242cc33983e7141e1a243968c4d113e12dc3c88b050dca1c4c39182451fbe29d470488cd12f203ac1cb839907360f544ec88e70e2d0a1e3c886e50bee) (q (ReplayFast.packedGroup 6 0x2c404680f51b490236396879b13b60d6c5d086688093020c0308543011a012493c85430b562bb401184430896109c21287332586168c2cf80db0a9a028428d864c8093150c93c8543011a0124013816d17a6111c25e82bb132219bc7ec847108fe540c5a24049811a150c80c85ab0136088c073857518560124084cf55084e49fa073c09b0a8616ac04680e70786088c01281091cc63d54524861e8213026c2a185ab011a039c1c28bd324f1039e1118391072a3d5493f8a4908561732046c543203216ac041809b00c2258c07386d50da63b8440d8bf724f20e5407e8027147a325c73c89d9021217dc04689910af611fc02d81519f5e41ea046c5ab0a8610942cf85df011904262d585430aea10942cf828b0fb503f60108f2d0ed5020e04d806118b212dc0848223045205447aa80830b56030c073802715da110c22584250b46167c39981572a0631e45a240e789ee0992061c6db144a12f45768026810704240a8838f07063d5415d809b18b204b41148223096e018404186db144a19bc25e842b09860554013803515da16d42dc83fd0932276400280c30c8e056c09381230af9030e4e0801700c2258c3e88799054227541048687013f53fc4a48539037a2742041c10902a20e3c7aa809b18b204b411484b700c2027c01a80c3084a020c3e68479147a191c2be81b502460ff40ad408382a23d540618425021208a404f8035071e0aec04d8c59025a088c25b806101fa15f42ba85b50b7212241fe8fd907a2056c01186470fa2020c073872a81fb05447aa80c3084a0424114809f006a0e3c15d809b18b204b411184b700c213dc0ce80270b6a16e4093848907fa056c32387d10106039ca6f40c3821208a404f80350dae1b940a8838f07063d5415d809b18b204b411184b700c234bc3248443088e009c06189d9086a03f42fb8127000a058c1fe815b0fa2191a0b1c9631ffa006406981570f96400c4ed40fd81fa058c30740fd87fa03f42bc87d10246072e323815a81fb15c409782890f96276c0f39464818705447aa81090dae34bc1118649088e009c2218229013e00d41c782bb0136316409684b700c21e743e987cd08f2191c0da83fd002e056c09185790f32030c9db80fc836b16e43f9409f813e1b940a88f550212088c04d8c59096e01844b181b5084a145c2be87cb0bee30fc4ed89d9000a400a0dac1090dae05447aa809b18b204b469786490886111c0da879d039610d20dac9d90fa61f343239232813f042436b81511eaa0aec04d8c59025a08a411184b700c2027c3ce87d30f9a11e43848a3d0e1e0a84323815500f606d4324851d088614b20dac46f084a11f400b8575287e1e640ff80fc813f042436b86e502a23d5415d809b18b204b425b806112c627640da88d919de26443e5847d13b61b9c327809e836b276402d86e51382258c0e58517036a1f2c39e89be83971f443c186470a3906d622f85170f96276c1818c8e833b15d460284f709d21b6a0a8c09b18b2206a096c229044602646eb90ed006a144c7408f15071e3e9a084c09b18b2042409691c91ea904b65e9943d0731042604d8c59021204b4024cbd300920e62096c12d0212026c62c84b705763d5437184270aea16e47ec8d81169504b604d8f2d02a21b7451e861e821304b4084815189ee13a436f4109813604b47968108825b026c62c84b70af215f42da95a7291d042604d8c59096e009c93c90c5119e236430f857c8137026c1c5881b01360e3480c854507162f4c36180230b22054403080af19a6181c12887d10f9a067204dc3d5013604b40da9019045632a42a181b90396192c7af8fed19ae139c39691f91976276c68687c30cde23dc42c90190a86018446093711ffa06dc08441cb836a32a452786e5073640642a1822b001604b404d83d5277a072c8fc87630c0e1f440ced1ef0dce067410641cb93b2001463789da837308ac2a0865a836b026c03089c317a60e240da8409015e1b8c21584c3227247e432641b593862f4c1c4837d096e04b404d89c107aa06d43e68d0d13b61ef447a887d0396077c2fb87ad0dc212b40dc85d283bf1f344ed80610f7a23dc42c94370c1e23020e5c14b2af616e40b341b593862f4c1c4812d013601844ec81b50dc61b8439680af0dca0ffc4ed8261039623d20dac9d913862f4c25b812d01360f540308963084e130c8fc89db036a2f3c2bd85f700b612b44e08faf128a1e3c3138c231de906d603089db13b216e400281de82db16ac586412d813601bc4ec82bb17a60f540308bf7096e150c4af8ca907363d6c1df86a90e5a02bc01883ff13b61eec47a8ac9025a196c7af83eb09ce13944e787a30dea2754008848b1b4a16d4251412d960e2762057c9511d95026e2a28099001e018476585530a8a43b49ff927880c3026cac482c100c20fec0578351207a4f8c18b812d17d629ec010811f199504b603087d107f602bc04d8cc1033a4df2062cd13136102be04d80c5015e01843e883fb01360b0420a808d02da07f40da812d15fe16f40908006825b04b41e941b580c20fec1608fd1040e2b520b6cc6b04562a22057c06107f60b043e680af036a08cc63593350456254408f91b115aa051e9de816c815f026c160881b00c21f343e883fb058207f4057831d249e31ec81b811f0b7a001a057c0610f9a1f441fd809b0582) (ReplayFast.packedGroup 6 0x1c4cf4009800e01cc3e689db00c20234024917500121f4c05380c90f660a4c05788f724f20a341c087d300de21644ed806112c60d9c91b89c100823fe429993971c650326039804922ea002493c9113097a2f5c3c940afa2ea1dfc3dc8f110e5a49e40ec9178814f304c024807322ea002403787d3000e01844b189d51292029c3d98293125a14144e8828d24f1029e0308963000e0e044e083e300de252419082a70c5a18ac3e989d5133e0e6c88984d1014e1eec47b88fd109e1fe46b883b8814f0f14024807322ea029a046c04900e645d4004806f000e0e044e0806112c617dc3d9839b078a444c3e684d113b60f8c04687bb014f1cb43c98383218902361f188f711fa213c42c87f9133e2524a51900b0bfa0a9c190823f028a1042039c00900de1f4c030896300e602342fb87b307361f344ed83e3164a275447e87f9013e538420782951259027e4ed8963164a23f43fc88f710b2213c1f1894911824dc45e1832106b606dc0c49045081d026e1c08621138201844b1836700822522046c7cd010601cc00383810c422704030896306ce276c020c2a706422c940538ccd176e23dc47a8177109e21f42ea85d3008204ec21087e9105200ec06680e4810701bc4a44073800e0e0417a400980921c2400380831eaa02bc0418f55082e0a9400383810f9a01843848a4f00de1f4c36986d500e6251c004809f0f2211fc51991330c910026030800707021f4c03787cd01063d5420b80730daa1b4c39682a51382276c3d68049149e28f4384808d05c61d8447b8035164203ac1ca814b025e002404d845f01cd026e32491332a4a42d2039c2a50f2200c428d85190ebe01cc04640838f9a293c03080830daa27e2041c049149e28f43c991750f9a01bc3e98007070201840418251013603bc1c940838f5a28f43848a4f0092001c0418229006a03ac0578f5524f20e4c0268724815f1f3403787d30702018404d91750f260a9412b809f9382276c4b18d61133e273c4e8853307c61944709409b882e276c4e08963013623ec046409b92c61a1c22f89b107c62c8a046cd0d0c42276c4b1833b0efe09bc47b8859164227444d88e9b0b12367c0e04083800e0e044e087cd13b601844b187ad147a293c03787d319a6251c37184ad085e10ac3c98083072a037491a86211a1a176c43e88f51649020e152838100c2258c1c5808302962fbc09780090d0e0cea041c2a512c62bec34780730676059c004812e80e7167c2d385b316c50126003838100c2002c1158049149e28f46358ca901d61f3405783008093001c1c0901917da08ac163806f0fa601844b1864b1ebe3fb466b8ac709ca1cb43e689db1292319c15383e3064216bc12d8cb309ae474c0fd8bba800f018404d80830e5a0124046852f0a8a270425b8c6b266a047c06e80070f9a28f44ed8e091ebe09842568de511e9001e04d808d096e151404f809b011a12dc6358f5b0a8a4cd40dc811f010601840038c971cf213d43ed875d01b615fc17580c9154601ca06dc4b70b6a15941988b46800f026c04684b718d60ef402489d9000a15144e09335023e001c01880dd0372151c3c8852f00c23d7c1f584ad0bb6227459080db0b6a16e42b2879909060cc41788fcd0d16033c4d840db8136023425b93350a8a3d7c635811f000e00c456381b905ce15fa04fd33518d6047c0a3408da4f2023404d8bd3071e027c370842701b63cb46b340db811a2f4c1c7809f0dc2109c25e84ad2032048c15d80dd081a270402480830e5a17dc30f87cd13b634342eb88730f71027e04d808d17a60e3c04f8f2d147a13dc372804901061cb44ec85f7000a187c5e38e4e813f2f4c15d808d013e15f42ba811d1435027e5e984430896027c51e8c9701061f6c3ae8da4813f020c369808d071e0aec024872d0136018473480fd01d616e44a880a0811b020c04d927917a60aec04686d5072a09742a08a4f013e111c22587790e55027e2be85750252286a046c09b24f22f4c80c808d01b604242bd857d013e042a084c4470212009a085c5b5024627044ec8049000a2f4c041872d0ada187c25e899108be1464244875d13b61ee447b8b2101cf323c4d840dba032026c0419279024627040468bd305760a9420b804900c2258c02d8fd90b72036c4ec800501ce04b411186d9004e134422389910aea19bc2fb810b0e9a1d740a8410b88be1cb44ed89630a7227643dc88f711ea2f1c39c8b21101e21f412391ff0b1e175432b80950216291a096c3950dc22a242138574824704b452440e7809226c206dc7f3013f1ec461f82230729023604d808324f240640248061011a04a4095807b02460e541b787b307fa08a436c809f0886112c11689d9000a1cb44b189db0c8e056c3a780350ebe1ee437f8d750d82181204fc09b010649e45e9804913222bb428c85b5091200d43ae81ca811b026c0419279011a109c36c8f2d0af90236010808324f22f4c15d9019009201844b186e1258604b44e0808d0b6a16e400b80db0f9a03d43a6876313b212240028d2f1842275415087990412027a06dc04900c2020c93c808d0b724064370812d17a60aec39680a193b6343443287b8811b406404d808324f21b8409692c300420124576857902b2110c2fb8c3f024e0234116864702b61d3c01a875f26f902365e982bb1382012404180610112))) (q (ReplayFast.packedGroup 6 0x2dc04589eb0926101c53b83fd10b223dc77a8bf319d227043968b810c461a2423981c9256a3d340ad85ef024e05a2045d3d10fa626c44ed8073016e001c4bc80171032023453b885911ee022c5f9408d86a2565a045c0070e5a2e0409b8cf080e701cc487808b2a4a12d40468073121e022c04c87cd13b6001c4bc83dd2a4a3ff4a94899f0fa62754332907701f601544e981b1282625244e08d0d11ee23d419a839d1a46213c6bd886110fa0dcc3308283041e20ca04cc073121e022ca92898d0fa6524c4ea408d8116540c487408b80e61f34045800723c1022e03987d3121e4bec1514073921e276400f899f0b72022c039886b011a02647d68962813324b4003897920122cac4ea408da5f6561c06b408b921e276400f8ffd133d01ce487801f133e16e400389790002404c4a44061936227444c6894900c2119400789c10a72001c4bc858711220004989406f87464c4a035c7d313b2119c00389790fa22b14466834d12c60bdc003897900d601bc667406b800e25e44ed82f700d601be06b88cc80d7001c4bc82af0a8616ac1f68abd15920bdc18a85f70fa62764003944a80c3001498940479292000442b40418b6a035200cc17d0c75001e0398019000e274a00cc047003e276402080190cca01aa023c99f008300640398695008e01bc138804700821f4c4ec8005000e0064332935b00c2258c1f1898d18de543c189406f80321994a778072808f006487e8072803300644e8804713b61f4402389db001e022c3e689cf00de54fc02080190b6a0af445484510a9213bc602408b808e020e4ed8081933e007c9894047808226c4023807380322742023c06112c6001c02389d900aa270400c83e30fa647c447a853901060a9c038c66313a5011e030896307c601c447b88f511fa213c42c8b2115921fe4039804712920a9c5b3832107663b1c79c901d047e05d42fb8a85037e20440cb811308c236e2023c06100e223dc42c8b21008e01cc003935b00321eac040950f03e902060308007008e4d6c00c807111ee216459080730f56005ca7b898d003254f2039c01f00c2258c1f187b5008200641c089a30c421ca4408894325a6001c00c91c50702010403092fb0e8d011e0238071803201840208007000a40d2023c8f51592007c030896307c61ed400c8041000e1e843d18119076a011c1c091c5133a26944cd91d711f217fc2598f7d07e22002023c8f515921e8c1da87a102320e6c2fb8a35116a23dc458879d00c2258c1f187b5008201cc15d8e7700e216d4002808105de1f6c02389ce8103010400c806112c60c7c1ab80810d4624a2040cb2110b20f8c0678b3b0f1a23fc52b891280e301c43cd40738bee1ed400c8041000e0d9c849894d129e252c4a286592a460af447c894109aa11943fe821515e101c6020801906ae273c15e8dad161e0e94047804780fe19f2020c047003231cc0208019008e4df2020c04700e2001c02589d926b616ac0308ffd15461f44137804080e3267c00389d30032274400f89d9008e01ae3e6806112c6001c1c089c10a6600644ef89db00d60a9c43f88f5165901ae00f808313b1011e035804700de1f4c253406f803235e2035c047093a129a023c0730016112c02387ab1ffa351a023c5ab00e6150c225857b15da2fdc7ec404180c2276c2d5854312c62d344a44019808e01ac00c86e500de010403080690cde112c03880739eaa405a038c8f11aaa23a40ec401980de010403580471aae01a42a18bf11a8a114c030823b0a8e12dc478879100e6006400380810f9a425ca80807081030acc88987da80e701ac02380410a8a355a00cc047008201bc0358ba908963d5480b804100de011c03580611752112c3e989d90fa201a400c8d5511d206dc11d81d9183e23c454187790d0e120c0188251016a01cc069811b024a0e52039c00501165192037c06f0fa62764035804700c2258c4e78949125a0a9c0c883230fa2276c1f183ca80df011c9c7406b80de276403580110fb501ae3e88047008227541518069237501260028bdb1361011e020804705762a8ca8785ab111e1e4a023c041009201cc03581eb008216ac2a180610fb6011c71b82e12b4e3012035c04100e6150c02489d91ffa0184137800712c61f4411b901900d64d6ca3288eb109e2524040805b1f7902062d5854302da15ec22b84250e6501ce0248041000e01cc0078545013202043ed95a7205a2c6422d8f5480e701cc030896300823ff402489d9000e27049ad9465013606dc4758b21000a26c429c868b08be02342c7409b800e01844b189d926b65194475826f129221647f0808da5aa26c2045c8eb10b20184137896313b603a474d82a702e501ce4e080411ffa01844b180691032223c03587d113b626c41d4890e80d701240208ffd000e1f6c93c95a71f0219bc4d991f909ee540417f404980823ff403080070fa60154025806b0f9a0282020c99f003e27643e6899f003e27643e9806f13aa010403091bb0116074c63382c524f10106030896313b6001c4cf801f13b21f4c035806f070227042998041093a0b8c68688f711ea026c42c809f0bf217f44d889d31292528c04a8785054e0ebc6bd8a468083267c00f89d900c2258c00387d300d601bc1f187bb11ee2164a7c93712a4a06dc54688c0801308a47888c5d19ed001e00489d9003e) (q (ReplayFast.packedGroup 6 0xfec1039011063e02243118d0513ae003c4e0879711a62c7c062405d872210141cc40559eaa0eda028c0050d262802025c6dd05ba1b6a024c0050fbd011e2db897e808b00144eb4041800a1f7201fc0050fad007e1578e6c8023003c4e04007a28e318c238855115210016003897900e602dc01f892d008200144ea80111362007c1a6896314ee2164436900913b21f34020801f069a258c00289d5000e25e401f892d00e602dc00889b114ee2164436900913b223dc42d884701222adc4ed8cdb147206c48f88d0d0e5a2eb43cc81e9170254a45bf401f807e001c4bc88cd000e25e44a4839d008200fc03980b706ba004400289d5125a0d0400a8ead008a007c5d9804711260c143c9401f801e001ca09899f111a10cc00f4045807e24b4039800513aa00444d88ead000e25e400789c10a7202dc4a4801513a201845d9805d0b3a274ca4d884a803f14ac6a34011807e24b400289d5083200fc03980b700222524496800513aa001c4bc801f13b637ec436886b109e0004462859d13b2273c04382a2803f010401f8073016e00448a5835c8023001c4bc8041069a258c01f892d000a275400889db003e27440378d26803f01cc05b803f002a217c041801180820d3401f8073125a0d0400289d512c6001c4bc82af00222adc12d82a2802327448e98d88800b0104039803f125a0d0405b800712f21f4c4ec801f0746267c00287d113b60f7400889d100d623341a6896303ea474c157889b0fee273c659829108221e9c3a2815d0df6057a008c00712f200fc3e989d9003e267c00287d113b60f740208073016e00444a4835d000223d402287c10c462d5489c8aa9150d01163e989d9003e267c2a1872d04ae4922008c7d300222762002c7d313b2001402288f70fa2001c31a8978808b26c43e989d9003e267c0038979008201cc01f892d068202dc427885914ee0d344a488c51516273c0c48af3008a19cc44989ae808b276400f899f00e600fc4968341109e001c4bc8041016e26c442c8a77069a25245458189118a273c579800111ea00140308634808300fc0038979008a01244ed804b136201044ea87d313b2233400f80050022267c02889d08083010401f91ba808300fc496804113a22afc02089d10092276c02589b1008a001c4bc87d313b2007c002899f00a333a445488f7131a2c845b54041809200fc00389790082275413688cc80831e6c024803f125a1dd402086b51319012e01f892d17762634562899f003e27643e9883c8093020401f87d10091011e8928a311aa9011602289d1007e24b455f87d313b2007c4cf8045007e24b44548844808b00fc0038979008a09b45954045807e24b44ea879b008a011c4ec801f133e012645482a2808f01544e085390d6a2d42022c03f0a5e01cc05b800712f2011c4b18045036e1a24345872d0eba276c4668bf3234e23dc23f8b8a808f00fc3cd804713b21f6c00f800f1382267c29c85ab1361011e297800712f21f3460188cc808b2754039803f125a0d04003897905ee30cc42c886d11ee40244ec87cd181605bc8dd403f80e602dc0038979007e160402480470096276c1ee8ac5133e007c4ec87d31776275400b8051008a258c157832b011a022c29989c100aa4f4431c9161006a06dc0988e9b176a060a046c073007e02dc024804b13b6011c562899f003e27645dd8051008a258c195800712f20abc72480170fa60f744e7865313a64f448b081b71d3632cc42b872d109a095c8d3859c811700fc024804b00e602dc0238ac5133e007c4ec8bbb00a201144b1832b000e25e415780170fa6339c43f81b711ea45849e88c0a80a3267c00f8a2d13b1012e3e68047007e276400f8ac5133d011e02389d900961ed4609404b80e602dc1ab8007007e011c4ec804b0b3a212c3e989d512920d444b18cb513b5011e1a8803f000e007c4cf80470fa201444ed4047800e25e41ab8949000221ac42b835112c60c7c02489cf00e6275437a8b77008e4032024c03f00e6001c4bc849d13b2007c1d1899f0a8616ac5628fc115460c7c4b18ab728262524000885710d62af45bb89db001e1f444ea818511d6213c16980478172417201fc073016e001c4bc803f00921f4c4ec801f000a267c02388a901161f4400b889913b62524674800111e9011e02487d313b200fc4d8800712f20d441ab80470461022e4e780490fa6276400f899f000a001c4bc83a3136200fc4e888a90fa226344ed846507ba31bc674906516461bec37e88f711ea36f45908861021a57145b54049936200fc4e889d50092022c00789c10a724c4c1a889b1000e25e400f8005133e44dc4c68b6b11222b24000948d12922c0c4e7408b8fb600fc00380490f2a022c4e080c100aa06b489b8da4811700fc003897913b60f748f888f7109e01241a889d513a226c403980b7171a263489b859d0d22273c17c81a92ab1012601f89b100e602dc0038ab714ee216447b804923e2276a024c073016e001c4d88a7710b6211c4b1800f13820124989403f81161f344ec8005011626c400789c10a7201cc05b8007044e00fc3e28b00811726c403980b7000e25e44ed808b13b2001467488f711ea21640008a7717be2522045c9b113b6001c4bc83dd00e602dc3e989d5011601540d889c111ee216453b8b2308be287a045c9b113b6001c4bc83dd00e6) (ReplayFast.packedGroup 6 0x3cc4e040f981f227020a3c5e11381051630689c0826f12ec4e0412d8c222702094c63d1381049e26289c0824b131c4e04123897e270208fcf4d138104762a589c0823715144e041198e020afa003c13d000d00f6199803c81530f1c05441138a660a0a036d16700d9043e6c58318821b362c453410b86aa3772084c581047103fe2a1879e81fb16a45a140fb8a861552074c585013d039e30a8e3e81cb0b1c20a40dd8e1a554206dd5a30089035e972804481ab52c405740d3a3020112043ca0d010d033e2128dae819b17d44e04005800a423a065c00518b5032600292c4818b00148cd40c3800a2efa060c00506c502e60028364816b001449b40af800a27d2053c00506c10286002896c813f00144fd409b800a1f6204cc0051401023600285c2811700144dd4087800a26a2030c00512a50176002891880ab00144f6403d800a278a007c0831559002601e800903320112004c74d001e021c02a8a6100110156045800500c2021c788874d1fda03d43e7800f167e3f7c343827b08e647e456390a71eaa01543e58c571976139402e8d87029a07cc0f886970e4e2f242e0408b80c21d3440f80f4810f018407a874d0dba003c71d8d91004a429c6b2408392f206344a4406f9a0a45d477487ca80c3003c383806100de317471d8d9114f101be002803d0389018601e874d001e01140308a6100120662030c045007a01840cc406b8f9e2762030c0450dca1f3c01e874d001e2704322868718ba117c53e806123f200d43e5815302ae188c03582c115fe24fc18b839b063e326c87a406b80d601bc03acc8d136101be4488847159223743d0897680d7001442889b1096e14e42c38bf7108e423c57b40618e9a003c62e8a7d0d0e117c0228c970dca1f3c4e085171f0220dc7aa80ef13b2018442889b1096e01d44b18059065a02242c940618f4223ac3fa88428013002459a803480a3001489a81e512d900f60358061016e1f3c02882290e9a1c047f680450db6003c4e0877500de0fec1ff837f0712284401a84c324f212dc428879711aa276401e899e80df35343a687010db6003c563851322bd0186002874d0e0201ac7f688cf00c201bc58284b70b86030c93c406f8e9a1c0436d806b0f9e01447f682dd0452003c30c806f0f960ffc1bf8389006a059c3c984c309720134097830a80df003c3a687010db6144c037406b8e9a1c0436d800f00a21c0433886831a9901863a687010db60144041806b210201840e8878680c31d3438080510db601840078d050f96021c5639478810f1d343e5870100a21b6c030806b0a224884560923128f101865308fed045200d48ba8d0500c1020e380874d0f9e1b6c028800f01061f2c569808707f60ffc7f6838d06fe0e2401a816722ea405c26185110972169c30c830b216e04ba043c74d01061f2c569870100a23c7433840838e021d3436d800f0c8601be5638d4c80d7003c03584e50a12041c264406b8b621e1c13a824b053e004c25484ab08ea2b1a030c4c30a220a62028c70124e900ce9ad9464805f0fec160800f006600bc030831d249e09f41c88399127a047c07f4033800a0b041fd808b07260e6c019800f00a201ac3c9806f0416081c018808701061cb441b8d050e424d2c10c40878582003c1fd803300a2081c808808b07260e6c18f879300de00c404390f481170014160800f07f600cc028820700d61e4c037820b02fa087c018814f14f647ec0118e73023a4404920808b106e143448687de81170014018875921ee05c4500406f811601bc57f408b87f63fa41a78599106e1cb418f82c1001e01ac10580310736020c4ec8087a6b6326a041c005140227d488289e280df00141fd8fe9069e166441b82c1001e081c035817d029e13048fd405197d601bc065403380660b041fd831706920c740e7831f006201449ad946511d61fd4040c797008901464f2805113dd00ce16080330f25017699d8786806700140188269000a0b041fd8031001e31445f58057006608bc1c8811f01fe043c41b87530c8100ce1fd8c51058200c4007802101fe043c41b8753271d00c61fd82c100c20c740188c7b1caa2bfc13e8c9300321e4c33a842900ad00c616083fb00c20c74018818104fa0e1c5f5403180920b041fd8399023e018418e89d9001e1c8c04080870066020c682800b18a205ec02e867700620de42d385a109221212019c9d900c2020408f872305820fec18b831d0066493c142827722ea02343c3867709da022c294848f0b45023617289a0811713b424d8528810f0b041fd831d010e020c142898f106d021e16083fb1a720c72041c1db0ea61a1c41b8517049e00d2040c005023e1c8c1cd82c107f60c5c18e800f2332073c1a4834f038e07b433b83d30866020404184b703ba170c0dd4083801e1ed48238a0508f61e92040cd0522ea168441b85a709221d64588406187f60b04007806103c60e42030c00f05820fec030806f050220dc7c6898e80e710a433a406f97d608bc0108a7a80c30fec160800f00d60894030406ba3620172030c20b000a018441b806b0156130401a406b93b2018441b82c1001e0fec1039011063e01143cb88d511a62b2445a8b1f13621cb4044800f1382344c4e9806b0b921b4436686590dd227443a989d480d71e945f3839b13aa2bfc3ac814f0069018600282c1001e)))) (q (q (ReplayFast.packedGroup 6 0x1fd401e8693172e244a07ec9c900fe039c01385a90576039422c88c9001a11c407e8525006a326455340bd808a02b40f7814513b60764022808d004607bc0a281eb187e528430a85690ade0104072800d017a43da0f8c8d511a621f454e89b10a72032c31383d51f5617520f7c07f03db010457a87b283d701149d988d3147e2db40f68145008215bc2b48615011a039400680bd03d507b64698a3f00fe03445b641eb91a62a744b189d313b62cb44e840bd990602f4292816c81a303447f94163a2fa3142061c14502c630fc30b804103d605a41e380c30162101c080815a83d71d3c67990c50986087401a41e991a6079e51f8b6c83cb33fc4e741c98392276a064c2f3033e0322046c08d078e078e0ef80448193032417941a585764904064c1a50191023604687cf004a53e20ecca9f03934bbc065cef5136102360ec80230f66010457a807f011a0114065826b0cb9032e0ec80230f66010457a807f011a1de402281c90331023604680ca83bf273c355898c83b7080c97e41d9808a008c3d9804103b21c643bc845704ae0662011c023008107662a1857d00fe03420e5c07d0395075e37192a502cd074e73783c10b8a1c7422982550af9032e065857908523caa0e8c2f3039b0bbc0cd80c081871c0c4e287b1187e0aec9fc80c308b203220e4c07d0afa294c7954025878e02a45d1807f159e4fc43d9845304a9008e38983c727e202a43d98023004a0bac67e41c1868a2442087c345120d034657a8040815b0114aba81c90c2a06fc15c831f087a01f407681cd0382066c2be844727ba016405680d103de043a0e6c045068624b20e5c44d03ed072602281bf05720c7c73780ed05de0bb403f8027034a4fa20e2c7cf29f107062a184b704d6071c16141bf8bce01120d9c3df0489031e3a889ce818b2fa48c18769189502f62219212815f03cc04f8cf502ad027e09286da813308a43b286dc80ab1d7c02a405d80ba1b6a045c6db119e0176091802680ab049c36d40478246057201fc0f302bd004e0228013007e138406384510ce6062450a805b0a9225243cb88d5109a30c416a401388a228542f180ff0026114450a8061066e017201fc055008e00fa02ac4511429011e00880ff00aa022c02385390179022e03489d0808f01540238949011642e4017946f037e0b5a045c2a705ae51ba02ac06901fe25240098099002202bc02a809f00ba022c32c8539018a00bc05082a70122198c40788910366344a062c06901fe022c29c8055015e1964062404780d203fc4a48013013200440238539038202bc02a805d0cb20c944b1802f018b25e480f80c48383252419f92c11226245448b802f0cb21ba44bc901f2001011e045833f1215004e0348013008d06fe1548978837b25bc01789848133573c04c41bb97f210a45ac84551fe62f620dcc15702b106d68b98b010d0e41bc815921508fa455a0d8c34b1a51002e005847f22ea10c20d6d2311495048617782f303520302052cc2f1602073c50f866f0ece109453f91971b16029418e404b95b619c47ef87530cde068c0ec868700964dec3c3848f1a8500e615d83c11fe603dc01c812102e5067668487931732166c62841978eae073414d868d03231e1c067866e831b30bc0c680f302ae041c33786f709e605720c6c159019a053c0968107099652f40138509053a07e20c3c11d17f105fe33881a102fa29d401380eb072904be268812f1add05c65d183c105de0bb4a8380f6829b00140bf80b4826704743c9412f8416444c1c841178dda1bac3fe40f799da09fc00c409d87823d8c56f950705de0bcc1a48ff480df04745fb406d82ba4a5c0af40538b6e2bba026c5f70f62298a025c7670d0e142c08b402180961f3c4ea8021232e1d9c580804b00420fa48cb87670802100c04e40218096008402687cf2ac5013602589490dca0ae40368c030b8a00440b7852f00a619bc227843308524fc4737804d0bee0bbc18f80450f2e2354552931880a7012c4a486e5057201b460185c5002205bc2e282b90cde10a45ac80530f660b6c18b404b8042252402587c700de100c2009197005e1b949f78c0320561a1c216850b01ee045e56d927b121903de892842d05720c240ea84b7009a46d422a920105dd01be2009197090222ac037868e8097252415c804b00db459c72687cb213a03dc01a404b92920084372801100da075c0ea80490ea61f2c025867127dd012e31182b90d0e3c0c22f8d87006a0c5c0a9814d063e0ba41728793096e10b40b8804b090604bc9ad91e712b101b601786e5057201b43c9929d096e1f2c84e875323ea061c0d18677225e15aa036c01100da05bc601406d85720c746018be500a500860108948809726f404c853113550086372875d001200841fd804b15be0122010c75d0dba03d400482b9002201243c9806d085e00848cb813302ce045c94e40218eba1b7407a82b90a26457c25c92a5215e4fc434b80211b9906161d885da830714cc7418eda816b4d9405083290169060615c83f4800f16a4003404b9fda012a054c5c5015105de2e3861e82eb171c32641738b8e186a080c5c7020105c62e3861882df171c5f6416d8b8e13320b3c5c70991058e2e3864682bf17cc4e0415d8bda27020acc5ef1381055ea1e89c082ab0b244e041518bba27020a7c6131381052e2f289c081e7) (q (ReplayFast.packedGroup 6 0x13446a88df154a1fe47534065868606fc580892c809b000c02087750102237c3fc8134803726c4318862f000654a44e78653133e1e7400d804d0bc6252404090f311aa234c15282ab154a213445a8a9d0f760f541f2812f1006203440488a1015a064c21c80650c1213aa026c0032a52273c4cf82bb0782044446a88d3154a21fc54e87bb07aa0f8c572896301e60274068834b0099006e4d886310c5e000ca948653133e1d0c75a87b7005a2034416883b0036178c4a4808121e6235446f82ab154a21343fc81931d4e018c16783108037006c43681618fea04463568797125a0fbc0df401b9092000c0208775026a006c356892d052e0fbc0df8110826b212441686791362194c4cf86ad125a0fbc4b181bf010243cc09a88d30562058451f81c301223ea2023c12d008d05ee567871d0792153c168892082eb14cc2fe945882db3bfc4da416b9602073c3968da7063905a654e8a3f14e60fcc87f4167953a28fc97e86af05f5058e1ce87fa82bf0cb44ad86ab12c9054ea2f8166828b0f045c7413d930e05e4205890512ad044e35981c2812b044c25886250a02176c04a824282270f7c09e81b2817b1e5c46a884d054e35c43c288d3163e025c46f87f9147e236c46188b510fa2a94a1680bd047e025437584af022617e426c86cd0c4a10dc131877682831cd428182d9027b20343f28879012a107c2c541379a7a157a09ac4130482104208dc4fb09fa14c2072c14101ca104a080c2bb078204045fb8b5d22ea08ac4fc410187820a1a07ec5331a35017651e805c81cf2fe47f6917481cb18a409a8e248193047c60140c79a124f0404781a300f2030417640c38902166c0b140bd8f2e237c3fc88d3163e28fc46a884d054e025c3c28d51047e17aa058c1ab12cd02be08f81b88007000c0224007858246c418e40038006001c3e780af00d2035a057c0070f9e2754358898c800f000c0208713160a001a056c2ab0559001e06d80070bc6000c0208d5d031202b40578b5b12f102be001871317ba357471b8069000e0f9c8898f550f6630fc07294f504a6093468489a106be310c1288496815b001c4a4405387b2385a006c00d07c2050ca16400d902618da001c045004a276c00681e3091a001c02980450236382425b87910bc644240018797119a234c54e8b1f0f7a337468983d5038e3c1a029c045000e078c0068053015a178c7e28978815b188c5f4819880a7001c2f1800d0f2e234c54e80ad000e178c3cb88d5001a234c54e8861028a001c029803d0f79014e311894912f205641ee9410801b276c0068e0906ce078c2468007008a000e08d84b702d614bc2f191090f2e2354469887d153a2c7c57082730f7a1ee45478c8f1a2628ac40680030fca21e4021846b0cfe21fa006c9db008a00340f189cf0d4a1a4c4ea875513a1003600680070bc61e5c4698a9d00a6032a001c003083a3452029ca9d03d61edc05e400d83c6001c0a280b100a602bc2d4880b001a15e2057c1e3000e178c057879711a62a7405e40538b6e014c2bc911300f607b2058c14500821c0c05887b2817b2fe47a540b180da444a057c145000e188c0ac80f303da0f0c889844d060d02b601e80ca815312f436d406d8246057c011c0af01f21d3a006cd810179001e0038e6f0c2a074c00681cb038a01b2006c007004601b43e78e6f0c2a074c006808da71e147c9be406d80da001c737800d07820114056879711a62a7407381c880db001c737800d089a18541e0811b0afa01b409b8a20807b4bbc4ed40258f9e031a011c007078239bc02280ad001a039c0f4400d800e39bc30a81d303c5001e003807d0152023409e84a5001a1f3c9c7400d800e023409e84a5004601f405482f31fea011400687ad0082294487b400d811a001c09e807d094a008c05487b30e064e3a003c025000e0ae42b48792800f008c01287ad138a185c0b483c70c2a30fc0a2808d001a06940649147000e040406180b10f9e08b436d842b0d0e4df2006c023004a30fc0468045001a021401e8007202d00f60f3803c810b0aec1e689510a75003601180250f5a271400683c7011a011402080c30eaa0662012c023008a1ecca1b8c910e1e01fc012808505720bcc1778bd306923fd40d7819900221d740eb40ed82ce1b8a042c023286e01fc04680850399009601187b30e060102011c04500461f3c01280c680b3016400840858f22074425b405982da144c28a952e807b234c9d94023811a0114056803d00fa03b42db813d094a3fac0118ff500b2051461f8569033e15ec221808501fa513454a90f681fb276c54f80ca810b0f547b1896080b300f4046813d1fd6008c25285b7008a010412f817b0876076201ec08d007a008c07e8145187e15a40f785a90af6110c8a382f30192067c0428a910b42016423a815302e907be07e81450bee008c02280ad13b61e5c4698a9d019607c44e992910ca62354469887d153a032c0f589b10f6e14e42ea880706da25e20f4c1e90f2d07ae79489b081fb023401e8041004601143d981ed08761c6c07e82b905e60bbc1a48fcd03b31a2487b40fd81fa07362be8443234d03f63c884b7039a445a05ec15f1ad2056201ec045011a008c03f80bd01ce009c01e94a103de15cc00a80fd0eaa43da07ec5a91d0d00f60468023017a07bc020804501fa276c3aa930511ee) (ReplayFast.packedGroup 6 0x8c01f8179007223340214039807204cc01f8703185e41dc205866f023e479c85681a7088a1bdc093814f02aa1ecc01d8259021a18fa021c041000e008c01f8978807300fc3818d8b024a42b42054023800e006c02087030006008c0bc803900c200144ed80a112f20e740c58c2f20ee102c337811f23ce06240d384450dee306c0aa884b00762a745ab40398006010400387030036008c0bc8979119a102c01c8c2f023e069c83b866f088a479c37b81550076188c0218971027a299c03740438bc63f1201cc217032e3c7200dc01b0089008e02080070e06010c00380410e06008c8898ca9023e011c01c91ed15d100e68898395044600e43d940478e06008c889803b019a088c0928a4c8037006c4e78041000e00fc4bc80d90e061d2c49f86db119a048c601814727e100fe3818023007e010e096812300da3d7c08f403f82060b048898ca907260e5c08f83f9044600d40138127029e00fa01dc04702b200e60a780268037276c01c80030036178c3cb88d3147e2a744cf89cf12c627444a4865107c63e84193860b1d7100e600d85e30f2e23544308041000e1c0c3a586dd041600e44b0906112f22a644a44039800e0104381874b0db6048c04f80231e223fb40458f5522260e4c574814f015d006e0cc8041000e1c0c3a580551d12027c36e8123228e39bc9f8814f02a2052c02e808b0442093410e840705e600d4a5a92c707a2056a003c04513b6006c01d80070f2e178c1a18acb1259001e01c803d12f2001c01d88d3153a4c145f980cb0e5a2c0457e8de9125900e601c89da805b14cc552802c807300e400f803b000e006c4e9820313a2010c47b87f50f2e1a842f181451259010e32c853305823bfc5398e3d1f420f544068a2b0086178c4a4879711aa2a9445a866302ea04bc05687e709661b2411e86d0808705145994039800e007c299803b0582010400d8713000635743378bf9007210cc2f1879711aa234c5528a9d0ab6157c2fb8a650f660f0c1e2867b00860f540ce89b102de05ac0dd40438f7a1eec06586230e5a028a01dc03b13b6258402181db11ee1fd43cb804d01a9010e4b18979065a0abc3cb816711a500ee003801b007623544268aa50006267c299804100361c4c0018d5d0cde062401c84330ab617dc3d989630aee252201dc0410e261e5c9d9831f0bc602d48a18d2909e62cba003c9d30086001c00f801b0f1201043898d5d0cde00ec0c484330bc61e5c46a8aa5109a156c2fb87b3073639644a4404393b6001c00f804100361c4c3378433008602043cb93b30bc6042c05a408192c21e2c3c480410e2623544698aa510c22a742ad92fd0bee1b144bc87b307360dca021c78900821c4c02185e30f2e2354552884d12921e243898d5d0cde06242198e59173e156a021c2bb07823fcc50885f7029e04b40218b68800f001c4ed40438162009a003c0430082001c04080890bc61e5c4698a9d030e4a2c31191e1023a010400d87130266362c3378449020e1bdc0a7815c811304746014081823a04cc3ff8d8b025202ac56640078086006c02080070112178c3cb88d3153a4c0c3cb88d3153a366431189d101022cca044c0430036001c044930311ee1fd43cb834313a21a7c4c68a691259022615c801f0082006c3898003028a3fcc2fb814f025a06c4013817127d206ac3cb8edd07762354469805b07aa2a9454e8b9d02d9001e02087131aba00ec0c485e30f2e235442694bf0cde2fe408f81d5034205f45cc8689036a310400340438086276a040c713031a30bc08f404380860132037c797142e4ecc0a692da809b258c4e8832d153e2cb2021c01f00360104389866f0866000c4b183e3065a1e5c46a88d3153a28fc7a587bb15ce1d0c02189490c160c9c319404395b6010ca9480f10265010e552855b10fe17dc1578ff312f100ee0d180c88037011400d89da805b21f42ae803b1c61007e001899e8037066400d89cf005a010c3dc88f70fea007a021c01b005a273c4e986530e5a1d043a1806f139e000ca9489b10086007e3568081125a0c7c00f85e280870bdc001899f11aa234c43f8a9d163e0a94674892b0f7a35dc700897907aa0224021845f062e307459c80b7013a02e2016c96311ae3d2a00dc9cf01b2006c31389b1139e000c4e98041009a2ad44b180bb11a62a745f987bb12f20f54016917503aa030c62880ab22f502ee5cb86ad0176243a026c9cf0c4e26c4316862b0e5a1d0c3f8880d10f601bc026896281772a6c496406f939e1ab40ef892d039e4682026c679133e0cb43cb85330ca6235446e887f07e210e425984230d5611b2016cbf912f1007e0e781808037273c06c801b0006267c4e98041003e178c4a4879711aa234c4268861153a00b44bc803d02c62fca016c8d3153a178c08e802d0f760f8c5fc8962805b1604311872d0e821d0c31981390286267c46988dd147e2084a5180a3121e299405d401f823a16044e7899f13a60b3403789791806258c00f8bf311ee077c3fa8655172e243a00fc2af065a194c3a087430f6e18cc09f8143003e34d429b885710b222b4430886d18a60dec1b886ad07421af41098e85032a19aa00dc9d3139e03644d889cf0ca6000c4cf801b005a178ca0990f2805b006c01e89cf005a1eec0b088f6805b26c4318862f0006267c39687431d6a00b441d80650102))) (q (ReplayFast.packedGroup 6 0x112001c00302ed00be001802e8063000c0184053800626ca026c003197501260019200808f000c4fb4043800625ba01fc00313f900f600189ee8077000c4cb4039800626f201bc003127100b601689ce8067000c024402d8d4a00b2015c003005500b601689d500522dc40048032805b000c014806b13f900ae46a88d310fe507415381bc8053000c04d40258a7234b2011c8d30a72189c35d9062803f29cc75a8fb3179900760318ab28037000c4ec400d8f2e2acc46a400b80e22742002c6b31245000e02280050f9e000a003c69f1311000e06b80050f9e0034003800313a5001e0058007000a1c243ae80a51a95000e002800b000e252419c879711a62c7c46f87f9003e00344ea914b1362008c00886b9003a000c00d402380223c14072890f052a290200ec533163e046c31285030962141c359845f143e24b200dc79711aa14cc43f866104022a940ba88db118622d400d801d0dd612bc2fc84d90a6a10dc14786ce80371e5c4698b1f11b6230c46a884d154a381400d88f300be04da00dc7e50fc2220c16c811712d5000e002914b0016001c0088003054a504c3c983fb0c8a05bc5dc8beb014a015c4d08072801b0014008800b12c600344e987090eba03d464f810702a50036002800712920a9c00883390f2e2354552801f02ea14cc46f87f911a62c7c51f887d109a1ed43c2801b005200ac1f08097001a0bf411f813b0126061200dc9d5000a004400f800712920ce43cb88d3147e19e400d89b101a61ac4ad8898d1a0a225454680b3036e052200dc5330f2e23543c282a71aa221fc552817511a62c7c43e86b1028202f41eb80948017008c0224007808a001c0118acb0036034a003c023000e05e40028011003e14cc01180070e120b341b383c105763fcc04c8085079a284420585f712a200d43cb81a316d21b6c26184b911aa00dc02d84ad004e21f40908105016e019c40a88251b6d001e003802300161e5c9d980b5178230942ca400b8016001c0028011003e14cc46a801993a6258c4e8902112f1002e0028011003e14cc016802307820aec3e78a1116d2016c76e81a901a5001e003801f005a008c0058aa511aa0064011400b804a001400885330ab61574219805b007234248a3800b00b21c7427482df0f6500e60478dd52245001e00380050f9e035a00cc7972766285c0b2834302f62b6a003c0050046258c19689b113a619e4008801f0a6600b43cb8b6911aa234c46f805b154a28fc3fc801912f22adc2f487cf1d4e001c4ea401987820aec32287931dba023c07b801900ae00e47b14007855e354445a887d10c21e1443f8007073e00ec07180e101be0dac1d886eb0d9d00ee2ec86c706f50096002800307820aec3c980251a1227a43d6812b224613cc6e6402d800a008c00885f70f9e007c29985f913a6258c196879711aa234c46f8a3f0ff200ec06b800512c60cb43e789d50cf20094016403b804600142fb87cf0022007c4b1832d0f2e237c3fc88d3147e23542fc853301ae00144b1832d13a61f3c4ea8679007600b64bc8ab7005a17a201dc0050022000c1e082bb1fe619143c9871f159e05bc9d48bb901de00e67c091f8805b001400882af1aa221841968785000e0e7c23480df10720dec1088112804b000c1e082bb1fe61e4c6848acf0e3a27a40d180c71eba01e444a80c080470094002401b8f9e0012003c2af00a622fc1ba80e30be1001602289db000e000c020870300360014011802d0bc61e5c46a8aa5133e14cc7b7800711a62a7446a886100821c0c2fb8c9100721ee43de872d007a3a2464e9112807317dc01189490036001400380410006189c2e589b1007225e401e8bb0807332443818bf9078a444c8ba91e7035a3d7a016c5e30f2e234c54e88d5109a2a944cf8949139e29cc2998e5102ea00ec29a855d0ab63a1421f8439061a2dd43f49413105200e4016403b9292178c3cb88d3153a2354430803b07ba2ec42e58ce88077267c2f1879711a62a745398979007203644698a9d0f7209cc35c87750cf21d2427c86ab13623a644c640398c4e26c406c874b01cd008e02289db00460d0c0038041125a2c5c0208007000a008c1a1892d139e24fc06c40238006001c4cf802302f2001c00d85330f2e0014020870307823fcc2fb8b6900b607c44f48bf88047000c00d879711aa2a9402080070e06267c29988d3153a29cc46f87f910c2273c07e802312f200f43de8bf3019600e42ad82b51d32036201cc5f70bfa172c3d9839b081e0ddc133818e8047006c299800505720104003870307823fcc2fb8b6900b60bbc76e83491fea0cf2002c04513b6008c003801b00821ae43ba8003000a1e5c46a88d3133e14cc51f8a9d000a258c4a483e3054e3fe43dd887f0d0205a2011c04513b600e4003802306ce05e201cc963003601040038023162e02d43cb88d3153a0f8c0658979125a04046f540238036010400380030076008c02289db0bce1ae43ba8797133e14cc4e78963055e00e201dc04513b6001435c8775133e273c4b189490a660a9c3cb803987c62354469887f0ca205a2011c04512f2276c15d8041000e1c0c7f983c10036000c011831f016a014450582ef1316066c0b994b509d202a427881e10f0240c497a402380462a7c7a5402393b6001c00d8627139e26c408080d88037001c02080030036) (q (ReplayFast.packedGroup 6 0x2003cf750085000e0028029001200bc0cc802d001a0064020800712ba00dc50b804311aa541c564804f23f21d6429280030f421b946178787053a36fa001c00300210126006888b0fea3b649d9805b00c9011e0068005197e01d47ba8056800326dc0004007800e268a01bc005006e0094039401580921c8c00a402183320034002804100de00940248001006a1df46fa805c803f01043ff83f90339005e00b80471349005e00f80590de23c32007c041001e047c01081d500ce2e6454180170d120094620839280bf00d43a581191a9a033c34340478bf63b6c7c1805f10a500b600c8031017e1c8c0248056802f03e4878917b269211cc0ab400d8066006c0028029001200bc020800d002e4d940088775016e1e5c46a802d1566267a016c07b000a01040068017005200240178047005a3f7c3228e37183e015a016c00d005a0014020801700b901ee0028029001200bc020800d002e4d94008901700f6012e025801c80f700140068041002e00e2000c121000101e658b800080eb0b2c0004071811e0002037c83f000101b66e5800080cf37b40004065a4c2000202bd2410001014e7ad8000809f2b94000404d942a0002024c07f0001011e03e800080870bcc00040418576000201bc3bd000100961df80008043068c000401983520002006c01b000a00a4004802f00224d6c00681bf00390036014800926b6001401781e50002001415d8205094a0e6c006401799c20002006c15f1935001600c800527d2014401a8019000a070400686ab021d00360008019000a00a402893e90a3e1a4c01b4005801a0004014801100320c7c033804126ca009415c8043008e17ec02b806d000a005c010804d074623ac5c9888b00b60bbc0248a13009e214c219805280af0064020802900ae01743a9806480af0064020936500520c7c02b8001057201ba02bc01900822ccc02b40438002006402093651206019a020c0010082019c5e08019008603a4358832d12b5010e0008acb00cd01060008067022a006418f81a9005200440208adb00862a0c50a86e51c2210cc1cd80710bf60cba038d20b0031019e033938f00ce1974000801900ce00a49b282b9063e43dc037c063166e100c4b4406780ce01bc537806f005209e497a406f800200a428f819880db0d0c49a4017802e4592021c32d0085019e2f3801880af0d0c49840478686249a020cb03000100de1a28912804b0d0c01b401980362dc45c280010032010401280468033006402080290436012e00680010dca0084025404d809a1e82023c6e515b6284a015c6e50055008e011899a8083011c01294f9001200a201dc0110051009600c803b004a01a40208011009e1e5c46a8ac9260e17ec4d2897523d6269a027c00100221d7406e8c9f0d121a1c6c8847708e603b2012c03b00820044027803b271e015c0128040809f1e5c46a8ac9209e17ec0274057800200ec046804180760102012c01900ae0314008879711aa258c4bc89cf055e274c01289b080af00043ae868717f611cc24a4005800a260202ad27b000101362fd82348077000400c80290022002401d804d003a1b94025935a809b00a4004801900d2011e9ad821a803b00743cb403b801a00640148021043500c656d800080330064019402d8002114403e85b71c0e15fc25b88050a82023a015c5331edd006600d80db0052002401d80190056004407f802d0062274200cc02900221e5c00c88d4805b03fc3cb88d5154a2b245c286e5005900ee015803500732ccc4e8403595960002018c6a1124624cc49083a3055e01e2016c00100222cbc2198f99133d00664d88539003100ae014800926b600ac3498fff12f900ae7ff897a803b2354564800a802f00043508699159624d200acad90001003e6018000801b0b34000c0010065002e3d080038bf6267a000c0010bc60112000c04500522524004802d00021d4c7ef8687036e117c001801b0f2e234c58f8a3f11aa0044041803112c60a9c17d83d50f96188c03a400380021e5c46a801b159200b4014875304ae2cd4343808328ca2d047aa86e5006a405c9bd8190800300a44a48009002200b4001879711aa0034000803112c60a9c4d88539001500360088039008e00f429c86590055000e00d8029129200443ba80030f2e235400e899e800700340148011005a003c00a805d0b5203ec2288109025612ac2938002801f00340148009001e029c2a189490076005c3cb88d5109a020c4b1901910d20f6a01dc02d0a8600a44a48009002216a407d8109074e0ecc6c08723000601540ee804d00dd003602b8071007602dc0148949001200443ba806d001a258c15383b300f2019c4d140798cb201e2036c057005a01b402ec05d13a1015e00d89d1007602dc0148949001200443ba8057001a19644b182a7076601e60c1899e80cf14cc03340738e463284013400d801a269202bc02d1292015c22986f700f62a841b4406f854a30b480c8dbe807700ec0378071807a1a8401b406f80520024007c02f001d01b62288056807700a4004802f04921e5c46a808300762742033c5fb1bb60032000c8d5000225e2031d17322b501864cc86b71275017e26f83b51e810076552801d1db10176350869f124900ee34f803a80b31bc47c287fc80af150c2d68aed19c90156703830f00b617dc75b402d805a) (ReplayFast.packedGroup 4 0x4500360034001800700024fa43cb88d5154a2b2401d85fb00561e82000c0010012000c2cb40018012001c0018001001a00141a3802900960042002c007000201543ba8009001a000c33c800500be003c9f4802f0f2e23545528ac90016018400f80130f421b9433781b5086604c442980228027003400193e9000e1e5c4698a9d11aa2b2455280090cca180400b400b80060034003800100124fa4002805f0f2e2354564800f00aa479c0318b3700a6009c1fc80eb00ee05fc372800a801300140208001000e000c0348a131c6e014c00a80711035001e0f280038066000400680050082001c02a8019006200b403c8a830e2a009402b950700060eb46df4003800e000400c8005006200b45368005000e000401886e5006a006438a80571506013403c802d088a01b444a8002800f00340028029002200249ad802f00a20074002800100520eb4020881a8007003402893b311a62c7c54e88d51592326c4ed896313a6243c4d8892b01220ed44cf95290a02180a000c029000200f434c806b007d000601c8029002206640068005008200640008003010e14cc2fd8049008e23ac0178edb00a20e6c00340038b2a06640108012800300a400880030bf614cc0cc8005001a00240178051008201245b488eb00b6)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2441063 : (runProg 6 (evenMask 217) (s2441063,get4 s2441063 0) p2441063).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1.H1 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z261 := (m.upC 5 0 [13, 21] (by decide))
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
  have Z298 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z311 := (m.upC 6 1 [14, 22] (by decide))
  have Z312 := (m.upC 6 1 [14, 38] (by decide))
  have Z313 := (m.upC 6 1 [22, 38] (by decide))
  have Z314 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z368 := (m.sepC 8 (by decide))
  have Z370 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z376 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z377 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z382 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z386 := (m.upC 8 0 [12, 0, 40] (by decide))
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
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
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
  have Z471 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z486 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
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
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z561 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z562 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z568 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z571 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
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
  have Z745 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z766 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z808 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z826 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z832 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z835 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z847 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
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
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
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
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z955 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z964 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z983 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z985 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z989 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z991 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z994 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1008 := (m.upC 20 0 [21, 22, 52] (by decide))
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
  have Z1055 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1056 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1071 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1073 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1076 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1077 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1079 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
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
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1193 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1214 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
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
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1296 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1297 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1300 := (m.upC 25 1 [24, 29, 17] (by decide))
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
  have Z1343 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1350 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1351 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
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
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1436 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1440 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1442 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1449 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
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
  have Z1545 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1546 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1552 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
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
  have Z1587 := (m.sepC 31 (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1675 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1681 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1684 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1695 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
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
  have Z1741 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1743 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1745 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1748 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1771 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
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
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1834 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1843 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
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
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1920 := (m.upC 37 0 [39, 45, 5] (by decide))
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
  have Z1952 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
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
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2072 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2078 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2081 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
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
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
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
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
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
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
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
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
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
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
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
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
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
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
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
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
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
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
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
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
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
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3629 := (m.bitC 32 4 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3923 := (m.pairC 1 0 47 0 (by decide))
  have Z3924 := (m.pairC 1 1 47 0 (by decide))
  have Z3963 := (m.pairC 2 0 47 0 (by decide))
  have Z3964 := (m.pairC 2 1 47 0 (by decide))
  have Z3999 := (m.pairC 7 0 47 0 (by decide))
  have Z4000 := (m.pairC 7 1 47 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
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
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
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
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4048 := (m.pairC 25 0 26 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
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
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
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
  intro h32 h44 h48 h52 h58 h59 h61 h112 h113 h122 h123 h125 h128
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u113 := negOk (f:=f) (i:=113) (fun eq => h113 ((cell (p:=z) (x:=48) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u96 := (R u32 Z1587 32)
  have u116 := (R u52 Z2647 52)
  have u57 := Z2912
  have u121 := Z2913
  have u64 := (R u128 Z3264 128)
  have u5 := Z3893
  have u69 := Z3894
  have u2 := (R (R Z3923 u48 48) u112 112)
  have u66 := (R (R Z3924 u48 48) u112 112)
  have u3 := (R (R Z3963 u48 48) u112 112)
  have u67 := (R (R Z3964 u48 48) u112 112)
  have u8 := (R (R Z3999 u48 48) u112 112)
  have u72 := (R (R Z4000 u48 48) u112 112)
  have good : Claims4 f s2441063 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),Z3375,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R Z999 u116 116),Z4165,(R Z999 u116 116),(R Z999 u116 116)⟩,Z1578,Z2339⟩,⟨⟨(R Z468 u66 66),Z3689,(R Z468 u66 66),(R Z468 u66 66)⟩,(R u71 Z1152 71),Z1789,Z2607⟩,⟨⟨(R Z631 u69 69),Z4016,(R Z631 u69 69),(R Z631 u69 69)⟩,(R Z1347 u59 59),(R u7 Z1976 7),Z2780⟩,⟨⟨(R u65 Z830 65),Z4086,(R u65 Z830 65),(R u65 Z830 65)⟩,Z1457,Z2170,(R u128 Z2894 128)⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3437,(R u70 Z277 70),(R u70 Z277 70)⟩,Z1037,(R u1 Z1659 1),(R Z2381 u112 112)⟩,⟨⟨Z507,Z3746,Z507,Z507⟩,(R (R Z1213 u72 72) u96 96),Z1843,(R u52 Z2656 52)⟩,⟨⟨(R u70 Z668 70),Z4033,(R u70 Z668 70),(R u70 Z668 70)⟩,(R u32 Z1376 32),(R (R Z2033 u8 8) u48 48),Z2800⟩,⟨⟨Z878,Z4116,Z878,Z878⟩,(R u32 Z1484 32),(R Z2219 u123 123),(R (R (R Z3179 u58 58) u61 61) u64 64)⟩⟩,⟨⟨⟨(R u1 Z379 1),Z3521,(R u1 Z379 1),(R u1 Z379 1)⟩,(R u6 Z1071 6),(R Z1716 u2 2),Z2424⟩,⟨⟨Z557,Z3824,Z557,Z557⟩,(R u121 Z1255 121),Z1889,Z2707⟩,⟨⟨(R u7 Z703 7),Z4051,(R u7 Z703 7),(R u7 Z703 7)⟩,(R u32 Z1392 32),(R u57 Z2083 57),Z2820⟩,⟨⟨Z916,(R (R Z4132 u48 48) u112 112),Z916,Z916⟩,Z1514,(R Z2272 u112 112),(R (R Z3236 u59 59) u64 64)⟩⟩,⟨⟨⟨Z433,Z3591,Z433,Z433⟩,Z1110,Z1748,(R u57 Z2506 57)⟩,⟨⟨Z596,Z3866,Z596,Z596⟩,Z1301,(R u6 Z1925 6),(R (R Z2751 u113 113) u125 125)⟩,⟨⟨(R (R Z761 u8 8) u48 48),Z4068,(R (R Z761 u8 8) u48 48),(R (R Z761 u8 8) u48 48)⟩,(R Z1424 u96 96),(R Z2142 u58 58),Z2845⟩,⟨⟨(R Z950 u67 67),Z4149,(R Z950 u67 67),(R Z950 u67 67)⟩,(R u32 Z1540 32),Z2307,Z3317⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3382,(R u65 Z32 65),(R u65 Z32 65)⟩,(R Z1003 u116 116),(R Z1583 u96 96),(R Z2353 u48 48)⟩,⟨⟨Z474,Z3708,Z474,Z474⟩,Z1158,(R Z1797 u67 67),(R (R (R Z2642 u113 113) u116 116) u123 123)⟩,⟨⟨(R u6 Z638 6),Z4021,(R u6 Z638 6),(R u6 Z638 6)⟩,Z1353,(R u71 Z1988 71),Z2784⟩,⟨⟨Z845,Z4102,Z845,Z845⟩,Z1465,(R (R Z2193 u44 44) u59 59),(R u57 Z2926 57)⟩⟩,⟨⟨⟨(R u7 Z295 7),Z3445,(R u7 Z295 7),(R u7 Z295 7)⟩,Z1045,(R u65 Z1675 65),Z2395⟩,⟨⟨Z516,Z3763,Z516,Z516⟩,(R u57 Z1223 57),(R Z1850 u116 116),(R u52 Z2660 52)⟩,⟨⟨(R u70 Z676 70),Z4038,(R u70 Z676 70),(R u70 Z676 70)⟩,(R u32 Z1380 32),(R (R Z2059 u72 72) u112 112),Z2804⟩,⟨⟨Z886,Z4120,Z886,Z886⟩,Z1488,Z2251,(R (R Z3183 u58 58) u61 61)⟩⟩,⟨⟨⟨(R u65 Z399 65),Z3545,(R u65 Z399 65),(R u65 Z399 65)⟩,Z1079,Z1725,(R Z2430 u112 112)⟩,⟨⟨Z567,Z3835,Z567,Z567⟩,(R u121 Z1261 121),(R Z1900 u69 69),(R Z2721 u61 61)⟩,⟨⟨(R u71 Z717 71),(R (R Z4055 u48 48) u112 112),(R u71 Z717 71),(R u71 Z717 71)⟩,Z1403,(R u121 Z2100 121),Z2829⟩,⟨⟨Z928,Z4137,Z928,Z928⟩,Z1526,Z2278,(R u128 Z3247 128)⟩⟩,⟨⟨⟨(R Z443 u2 2),Z3614,(R Z443 u2 2),(R Z443 u2 2)⟩,(R u7 Z1122 7),Z1763,Z2548⟩,⟨⟨Z607,Z3875,Z607,Z607⟩,Z1309,(R u70 Z1940 70),Z2755⟩,⟨⟨(R (R (R Z791 u72 72) u96 96) u112 112),Z4072,(R (R (R Z791 u72 72) u96 96) u112 112),(R (R (R Z791 u72 72) u96 96) u112 112)⟩,Z1431,Z2150,Z2850⟩,⟨⟨(R u52 Z964 52),Z4153,(R u52 Z964 52),(R u52 Z964 52)⟩,Z1545,Z2317,Z3321⟩⟩⟩,⟨⟨⟨⟨Z161,Z3388,Z161,Z161⟩,Z1019,(R (R u32 Z1610 32) u64 64),Z2363⟩,⟨⟨Z484,Z3718,Z484,Z484⟩,(R u32 Z1174 32),Z1827,(R u52 Z2648 52)⟩,⟨⟨(R u6 Z647 6),Z4025,(R u6 Z647 6),(R u6 Z647 6)⟩,Z1360,(R u71 Z1997 71),Z2788⟩,⟨⟨Z860,Z4107,Z860,Z860⟩,(R Z1476 u125 125),Z2198,(R u121 Z2944 121)⟩⟩,⟨⟨⟨(R u71 Z312 71),Z3488,(R u71 Z312 71),(R u71 Z312 71)⟩,(R Z1054 u69 69),(R Z1687 u113 113),Z2401⟩,⟨⟨(R Z524 u67 67),Z3787,(R Z524 u67 67),(R Z524 u67 67)⟩,(R u57 Z1231 57),Z1866,(R u52 Z2664 52)⟩,⟨⟨Z686,Z4042,Z686,Z686⟩,Z1384,(R u57 Z2067 57),Z2808⟩,⟨⟨(R Z895 u66 66),(R (R Z4124 u48 48) u112 112),(R Z895 u66 66),(R Z895 u66 66)⟩,(R u32 Z1493 32),Z2258,(R u128 Z3200 128)⟩⟩,⟨⟨⟨(R u65 Z408 65),Z3569,(R u65 Z408 65),(R u65 Z408 65)⟩,(R u70 Z1093 70),Z1733,(R u57 Z2490 57)⟩,⟨⟨Z574,Z3854,Z574,Z574⟩,(R Z1291 u58 58),Z1905,(R Z2726 u61 61)⟩,⟨⟨(R u71 Z726 71),Z4059,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1410,(R u121 Z2107 121),Z2836⟩,⟨⟨Z935,(R (R Z4141 u48 48) u112 112),Z935,Z935⟩,(R Z1531 u96 96),Z2291,(R u128 Z3295 128)⟩⟩,⟨⟨⟨Z451,Z3620,Z451,Z451⟩,(R u7 Z1129 7),Z1774,(R (R (R Z2589 u113 113) u116 116) u122 122)⟩,⟨⟨Z613,Z3880,Z613,Z613⟩,(R Z1319 u122 122),(R u70 Z1947 70),Z2761⟩,⟨⟨(R u1 Z802 1),Z4076,(R u1 Z802 1),(R u1 Z802 1)⟩,Z1449,Z2158,Z2856⟩,⟨⟨Z982,Z4157,Z982,Z982⟩,Z1550,(R Z2326 u125 125),Z3328⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z190 u66 66) u67 67) u72 72),Z3417,(R (R (R Z190 u66 66) u67 67) u72 72),(R (R (R Z190 u66 66) u67 67) u72 72)⟩,Z1031,(R u1 Z1644 1),(R Z2376 u112 112)⟩,⟨⟨(R Z495 u3 3),Z3733,(R Z495 u3 3),(R Z495 u3 3)⟩,Z1193,Z1834,(R u52 Z2652 52)⟩,⟨⟨(R u6 Z653 6),Z4029,(R u6 Z653 6),(R u6 Z653 6)⟩,(R Z1372 u123 123),(R u71 Z2003 71),Z2793⟩,⟨⟨Z872,Z4112,Z872,Z872⟩,(R Z1480 u125 125),Z2209,(R u128 Z3097 128)⟩⟩,⟨⟨⟨(R u1 Z370 1),Z3500,(R u1 Z370 1),(R u1 Z370 1)⟩,(R u6 Z1060 6),Z1701,Z2419⟩,⟨⟨Z528,Z3806,Z528,Z528⟩,(R u121 Z1246 121),Z1881,Z2700⟩,⟨⟨(R u7 Z695 7),Z4046,(R u7 Z695 7),(R u7 Z695 7)⟩,(R u32 Z1388 32),(R u57 Z2076 57),Z2812⟩,⟨⟨Z900,Z4128,Z900,Z900⟩,Z1499,Z2265,(R (R (R Z3232 u59 59) u61 61) u64 64)⟩⟩,⟨⟨⟨Z417,Z3575,Z417,Z417⟩,(R u70 Z1100 70),(R Z1743 u66 66),(R u57 Z2499 57)⟩,⟨⟨Z578,Z3861,Z578,Z578⟩,(R Z1295 u58 58),(R u6 Z1918 6),Z2742⟩,⟨⟨(R u71 Z732 71),Z4063,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1417,Z2124,Z2840⟩,⟨⟨(R Z945 u67 67),(R (R Z4145 u48 48) u112 112),(R Z945 u67 67),(R Z945 u67 67)⟩,(R u32 Z1536 32),(R Z2301 u61 61),(R u128 (R (R Z3313 u96 96) u112 112) 128)⟩⟩,⟨⟨⟨Z459,Z3645,Z459,Z459⟩,(R u71 Z1144 71),Z1780,Z2594⟩,⟨⟨Z622,Z3884,Z622,Z622⟩,Z1343,Z1952,Z2768⟩,⟨⟨(R u1 Z811 1),(R (R Z4082 u48 48) u112 112),(R u1 Z811 1),(R u1 Z811 1)⟩,(R Z1453 u61 61),(R Z2166 u122 122),(R u128 Z2887 128)⟩,⟨⟨Z989,Z4161,Z989,Z989⟩,Z1572,Z2334,Z3339⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z3376,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R Z1000 u116 116),Z4166,(R Z1000 u116 116),(R Z1000 u116 116)⟩,Z1579,Z2346⟩,⟨⟨(R Z469 u66 66),Z3690,(R Z469 u66 66),(R Z469 u66 66)⟩,(R u71 Z1153 71),(R Z1794 u67 67),(R Z2620 u59 59)⟩,⟨⟨(R Z632 u69 69),Z4017,(R Z632 u69 69),(R Z632 u69 69)⟩,(R Z1348 u59 59),(R u7 Z1977 7),Z2781⟩,⟨⟨(R u65 Z832 65),Z4087,(R u65 Z832 65),(R u65 Z832 65)⟩,Z1459,Z2183,(R u128 Z2899 128)⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3439,(R u70 Z278 70),(R u70 Z278 70)⟩,Z1039,Z1661,Z2382⟩,⟨⟨Z510,Z3752,Z510,Z510⟩,(R (R Z1214 u72 72) u96 96),(R Z1846 u116 116),(R u52 Z2657 52)⟩,⟨⟨(R u70 Z670 70),Z4034,(R u70 Z670 70),(R u70 Z670 70)⟩,Z1377,Z2038,Z2801⟩,⟨⟨Z880,Z4117,Z880,Z880⟩,(R u32 Z1485 32),(R Z2220 u123 123),(R (R (R Z3180 u58 58) u61 61) u64 64)⟩⟩,⟨⟨⟨(R u1 Z382 1),Z3522,(R u1 Z382 1),(R u1 Z382 1)⟩,(R u6 Z1073 6),Z1721,Z2425⟩,⟨⟨Z561,Z3829,Z561,Z561⟩,(R u121 Z1257 121),Z1890,Z2712⟩,⟨⟨(R u7 Z704 7),Z4052,(R u7 Z704 7),(R u7 Z704 7)⟩,(R u32 Z1393 32),(R u121 Z2093 121),Z2821⟩,⟨⟨(R Z921 u3 3),Z4133,(R Z921 u3 3),(R Z921 u3 3)⟩,Z1516,(R Z2274 u112 112),(R (R Z3237 u59 59) u61 61)⟩⟩,⟨⟨⟨Z437,Z3593,Z437,Z437⟩,(R u7 Z1113 7),Z1751,Z2511⟩,⟨⟨Z599,Z3868,Z599,Z599⟩,Z1303,Z1926,(R (R Z2752 u113 113) u125 125)⟩,⟨⟨Z766,(R (R Z4069 u48 48) u112 112),Z766,Z766⟩,(R Z1426 u96 96),Z2145,Z2846⟩,⟨⟨Z951,Z4150,Z951,Z951⟩,(R u32 Z1541 32),Z2309,Z3318⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3384,(R u65 Z33 65),(R u65 Z33 65)⟩,Z1004,(R Z1584 u96 96),Z2360⟩,⟨⟨Z478,Z3710,Z478,Z478⟩,Z1163,(R Z1798 u67 67),(R (R (R Z2644 u113 113) u116 116) u123 123)⟩,⟨⟨(R u6 Z641 6),Z4022,(R u6 Z641 6),(R u6 Z641 6)⟩,Z1354,(R u71 Z1991 71),Z2785⟩,⟨⟨Z847,Z4103,Z847,Z847⟩,Z1466,(R (R Z2194 u44 44) u59 59),(R u57 Z2927 57)⟩⟩,⟨⟨⟨(R u7 Z296 7),Z3446,(R u7 Z296 7),(R u7 Z296 7)⟩,Z1048,(R u65 Z1679 65),Z2396⟩,⟨⟨Z519,Z3774,Z519,Z519⟩,(R u57 Z1225 57),(R Z1851 u116 116),(R u52 Z2661 52)⟩,⟨⟨(R u70 Z677 70),Z4039,(R u70 Z677 70),(R u70 Z677 70)⟩,(R u32 Z1381 32),(R (R Z2061 u72 72) u112 112),Z2805⟩,⟨⟨Z889,Z4121,Z889,Z889⟩,Z1490,Z2252,(R (R Z3184 u58 58) u64 64)⟩⟩,⟨⟨⟨(R u65 Z402 65),Z3563,(R u65 Z402 65),(R u65 Z402 65)⟩,(R u70 Z1086 70),Z1727,(R Z2431 u112 112)⟩,⟨⟨Z568,Z3837,Z568,Z568⟩,Z1263,(R Z1901 u69 69),(R Z2722 u61 61)⟩,⟨⟨(R u71 Z720 71),Z4056,(R u71 Z720 71),(R u71 Z720 71)⟩,Z1404,(R u121 Z2102 121),Z2833⟩,⟨⟨Z929,Z4138,Z929,Z929⟩,(R Z1528 u96 96),Z2280,(R (R Z3263 u123 123) u125 125)⟩⟩,⟨⟨⟨(R Z446 u2 2),Z3615,(R Z446 u2 2),(R Z446 u2 2)⟩,(R u7 Z1124 7),(R Z1769 u3 3),(R Z2566 u58 58)⟩,⟨⟨Z609,Z3876,Z609,Z609⟩,Z1312,(R u70 Z1941 70),Z2756⟩,⟨⟨Z792,Z4073,Z792,Z792⟩,Z1436,Z2152,Z2853⟩,⟨⟨Z978,Z4154,Z978,Z978⟩,Z1546,Z2320,Z3323⟩⟩⟩,⟨⟨⟨⟨Z187,Z3390,Z187,Z187⟩,Z1022,(R (R u32 Z1612 32) u64 64),Z2365⟩,⟨⟨Z486,Z3719,Z486,Z486⟩,(R u32 Z1178 32),Z1829,(R u52 Z2649 52)⟩,⟨⟨(R u6 Z648 6),Z4026,(R u6 Z648 6),(R u6 Z648 6)⟩,Z1365,(R u71 Z1999 71),Z2790⟩,⟨⟨Z863,Z4109,Z863,Z863⟩,(R Z1477 u125 125),Z2200,(R (R (R (R u121 (R Z2945 u113 113) 121) u122 122) u123 123) u125 125)⟩⟩,⟨⟨⟨(R u71 Z313 71),Z3491,(R u71 Z313 71),(R u71 Z313 71)⟩,(R Z1055 u69 69),Z1693,(R Z2404 u48 48)⟩,⟨⟨(R Z525 u67 67),Z3801,(R Z525 u67 67),(R Z525 u67 67)⟩,(R u57 Z1232 57),Z1869,(R u52 Z2665 52)⟩,⟨⟨(R u7 Z688 7),Z4043,(R u7 Z688 7),(R u7 Z688 7)⟩,Z1385,(R u57 Z2070 57),Z2809⟩,⟨⟨(R Z896 u66 66),Z4125,(R Z896 u66 66),(R Z896 u66 66)⟩,(R u32 Z1494 32),Z2259,(R (R Z3209 u122 122) u125 125)⟩⟩,⟨⟨⟨(R u65 Z409 65),Z3570,(R u65 Z409 65),(R u65 Z409 65)⟩,(R u70 Z1095 70),Z1736,(R u57 Z2493 57)⟩,⟨⟨Z575,Z3858,Z575,Z575⟩,(R Z1292 u58 58),(R u6 Z1912 6),Z2729⟩,⟨⟨(R u71 Z727 71),Z4060,(R u71 Z727 71),(R u71 Z727 71)⟩,Z1411,(R u121 Z2109 121),Z2837⟩,⟨⟨Z937,(R (R Z4142 u48 48) u112 112),Z937,Z937⟩,(R Z1533 u96 96),(R Z2297 u61 61),(R u128 Z3301 128)⟩⟩,⟨⟨⟨Z453,Z3629,Z453,Z453⟩,(R u7 Z1130 7),Z1775,(R (R (R Z2591 u113 113) u116 116) u122 122)⟩,⟨⟨Z616,Z3881,Z616,Z616⟩,(R Z1320 u122 122),(R u70 Z1949 70),Z2762⟩,⟨⟨(R u1 Z804 1),Z4078,(R u1 Z804 1),(R u1 Z804 1)⟩,(R Z1450 u61 61),Z2161,Z2857⟩,⟨⟨Z983,Z4158,Z983,Z983⟩,Z1552,(R Z2327 u125 125),Z3331⟩⟩⟩,⟨⟨⟨⟨(R u6 Z261 6),Z3424,(R u6 Z261 6),(R u6 Z261 6)⟩,Z1032,(R u1 Z1647 1),(R Z2377 u112 112)⟩,⟨⟨Z503,Z3735,Z503,Z503⟩,Z1196,Z1836,(R u52 Z2653 52)⟩,⟨⟨(R u70 Z661 70),Z4030,(R u70 Z661 70),(R u70 Z661 70)⟩,(R Z1373 u123 123),(R u71 Z2004 71),Z2794⟩,⟨⟨Z873,Z4113,Z873,Z873⟩,Z1481,Z2211,(R (R (R Z3102 u116 116) u122 122) u123 123)⟩⟩,⟨⟨⟨(R u1 Z373 1),Z3505,(R u1 Z373 1),(R u1 Z373 1)⟩,(R u6 Z1063 6),Z1704,Z2420⟩,⟨⟨(R Z550 u44 44),Z3816,(R Z550 u44 44),(R Z550 u44 44)⟩,(R u121 Z1249 121),Z1883,Z2703⟩,⟨⟨(R u7 Z697 7),Z4047,(R u7 Z697 7),(R u7 Z697 7)⟩,Z1389,(R u57 Z2078 57),Z2813⟩,⟨⟨Z903,Z4129,Z903,Z903⟩,Z1500,Z2269,(R (R (R Z3233 u59 59) u61 61) u64 64)⟩⟩,⟨⟨⟨Z421,Z3578,Z421,Z421⟩,(R u70 Z1102 70),(R Z1744 u66 66),(R u57 Z2502 57)⟩,⟨⟨Z579,Z3862,Z579,Z579⟩,Z1296,(R u6 Z1920 6),(R (R Z2747 u113 113) u125 125)⟩,⟨⟨Z735,Z4065,Z735,Z735⟩,Z1421,(R (R Z2138 u44 44) u58 58),Z2841⟩,⟨⟨(R Z947 u67 67),(R (R Z4146 u48 48) u112 112),(R Z947 u67 67),(R Z947 u67 67)⟩,(R u32 Z1537 32),(R Z2302 u61 61),(R u128 (R (R Z3314 u96 96) u112 112) 128)⟩⟩,⟨⟨⟨Z460,Z3651,Z460,Z460⟩,(R u71 Z1146 71),Z1783,(R u52 Z2597 52)⟩,⟨⟨Z625,Z3885,Z625,Z625⟩,(R Z1344 u59 59),(R u7 Z1965 7),Z2770⟩,⟨⟨(R u65 Z821 65),Z4083,(R u65 Z821 65),(R u65 Z821 65)⟩,(R Z1454 u61 61),(R Z2167 u122 122),Z2888⟩,⟨⟨Z991,Z4162,Z991,Z991⟩,Z1573,Z2335,Z3341⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),Z3378,(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5)⟩,⟨(R Z1001 u116 116),Z4167,(R Z1001 u116 116),(R Z1001 u116 116)⟩,(R Z1581 u96 96),Z2348⟩,⟨⟨(R Z471 u66 66),Z3691,(R Z471 u66 66),(R Z471 u66 66)⟩,(R u71 Z1155 71),(R Z1795 u67 67),Z2639⟩,⟨⟨Z633,Z4018,Z633,Z633⟩,Z1350,(R u7 Z1978 7),Z2782⟩,⟨⟨(R u65 Z835 65),Z4088,(R u65 Z835 65),(R u65 Z835 65)⟩,Z1460,Z2185,(R u128 Z2900 128)⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3441,(R u70 Z279 70),(R u70 Z279 70)⟩,Z1041,(R u65 Z1670 65),Z2393⟩,⟨⟨Z512,Z3756,Z512,Z512⟩,Z1216,(R Z1848 u116 116),(R u52 Z2658 52)⟩,⟨⟨(R u70 Z673 70),Z4036,(R u70 Z673 70),(R u70 Z673 70)⟩,Z1378,Z2043,Z2802⟩,⟨⟨Z882,Z4118,Z882,Z882⟩,Z1486,(R Z2221 u123 123),(R (R (R Z3181 u58 58) u61 61) u64 64)⟩⟩,⟨⟨⟨(R u1 Z386 1),Z3524,(R u1 Z386 1),(R u1 Z386 1)⟩,(R u6 Z1076 6),Z1722,Z2427⟩,⟨⟨Z562,Z3830,Z562,Z562⟩,(R u121 Z1258 121),Z1892,Z2713⟩,⟨⟨(R u7 Z706 7),Z4053,(R u7 Z706 7),(R u7 Z706 7)⟩,(R u32 Z1394 32),(R u121 Z2096 121),Z2823⟩,⟨⟨Z925,Z4134,Z925,Z925⟩,Z1517,(R Z2275 u112 112),(R u128 Z3245 128)⟩⟩,⟨⟨⟨Z440,Z3596,Z440,Z440⟩,(R u7 Z1116 7),Z1754,Z2541⟩,⟨⟨(R Z601 u5 5),Z3873,(R Z601 u5 5),(R Z601 u5 5)⟩,Z1306,(R u70 Z1935 70),Z2753⟩,⟨⟨(R (R (R Z789 u72 72) u96 96) u112 112),Z4070,(R (R (R Z789 u72 72) u96 96) u112 112),(R (R (R Z789 u72 72) u96 96) u112 112)⟩,(R Z1427 u96 96),Z2147,Z2847⟩,⟨⟨Z952,Z4151,Z952,Z952⟩,(R u32 Z1543 32),Z2311,Z3319⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),Z3385,(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69)⟩,Z1008,(R Z1585 u96 96),Z2361⟩,⟨⟨Z480,Z3713,Z480,Z480⟩,(R u32 Z1168 32),Z1799,(R (R Z2645 u116 116) u123 123)⟩,⟨⟨(R u6 Z642 6),Z4023,(R u6 Z642 6),(R u6 Z642 6)⟩,Z1356,(R u71 Z1993 71),Z2786⟩,⟨⟨Z854,(R (R Z4105 u48 48) u112 112),Z854,Z854⟩,Z1468,(R (R Z2195 u44 44) u59 59),(R u57 Z2928 57)⟩⟩,⟨⟨⟨(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),Z3469,(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8)⟩,(R Z1051 u69 69),(R u65 Z1681 65),Z2398⟩,⟨⟨(R Z521 u67 67),Z3776,(R Z521 u67 67),(R Z521 u67 67)⟩,(R u57 Z1226 57),Z1852,(R u52 Z2662 52)⟩,⟨⟨(R u70 Z679 70),(R (R Z4040 u48 48) u112 112),(R u70 Z679 70),(R u70 Z679 70)⟩,(R u32 Z1382 32),(R (R Z2063 u72 72) u112 112),Z2806⟩,⟨⟨(R Z892 u66 66),Z4122,(R Z892 u66 66),(R Z892 u66 66)⟩,Z1491,Z2253,(R u128 Z3198 128)⟩⟩,⟨⟨⟨(R u65 Z403 65),Z3564,(R u65 Z403 65),(R u65 Z403 65)⟩,(R u70 Z1089 70),Z1730,(R Z2432 u112 112)⟩,⟨⟨Z569,Z3840,Z569,Z569⟩,Z1269,(R Z1902 u69 69),(R Z2724 u61 61)⟩,⟨⟨(R u71 Z721 71),Z4057,(R u71 Z721 71),(R u71 Z721 71)⟩,Z1405,(R u121 Z2104 121),Z2834⟩,⟨⟨Z931,Z4139,Z931,Z931⟩,(R Z1529 u96 96),Z2283,(R u128 Z3291 128)⟩⟩,⟨⟨⟨Z448,Z3616,Z448,Z448⟩,(R u7 Z1126 7),(R Z1771 u3 3),Z2586⟩,⟨⟨Z610,Z3877,Z610,Z610⟩,(R Z1317 u122 122),(R u70 Z1944 70),Z2757⟩,⟨⟨(R u1 Z795 1),Z4074,(R u1 Z795 1),(R u1 Z795 1)⟩,Z1440,Z2154,Z2854⟩,⟨⟨Z979,Z4155,Z979,Z979⟩,Z1547,(R Z2323 u125 125),Z3325⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z188 u66 66) u67 67) u72 72),Z3412,(R (R (R Z188 u66 66) u67 67) u72 72),(R (R (R Z188 u66 66) u67 67) u72 72)⟩,(R Z1025 u5 5),(R (R u32 Z1613 32) u64 64),Z2372⟩,⟨⟨Z490,Z3722,Z490,Z490⟩,(R u32 Z1181 32),Z1830,(R u52 Z2650 52)⟩,⟨⟨(R u6 Z650 6),Z4027,(R u6 Z650 6),(R u6 Z650 6)⟩,(R Z1370 u123 123),(R u71 Z2000 71),Z2791⟩,⟨⟨(R Z866 u2 2),Z4110,(R Z866 u2 2),(R Z866 u2 2)⟩,(R Z1478 u125 125),Z2201,Z3052⟩⟩,⟨⟨⟨(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),Z3495,(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72)⟩,(R Z1056 u69 69),Z1695,(R Z2406 u48 48)⟩,⟨⟨(R Z526 u67 67),Z3803,(R Z526 u67 67),(R Z526 u67 67)⟩,(R u57 Z1234 57),Z1879,(R u52 Z2666 52)⟩,⟨⟨(R u7 Z691 7),Z4044,(R u7 Z691 7),(R u7 Z691 7)⟩,(R u32 Z1386 32),(R u57 Z2072 57),Z2810⟩,⟨⟨(R Z897 u66 66),Z4126,(R Z897 u66 66),(R Z897 u66 66)⟩,(R u32 Z1496 32),Z2263,Z3211⟩⟩,⟨⟨⟨(R u65 Z411 65),Z3572,(R u65 Z411 65),(R u65 Z411 65)⟩,(R u70 Z1097 70),(R Z1741 u66 66),(R u57 Z2496 57)⟩,⟨⟨Z576,Z3859,Z576,Z576⟩,(R Z1293 u58 58),(R u6 Z1914 6),Z2730⟩,⟨⟨(R u71 Z729 71),Z4061,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1415,Z2112,Z2838⟩,⟨⟨Z939,(R (R Z4143 u48 48) u112 112),Z939,Z939⟩,Z1534,(R Z2299 u61 61),(R u128 (R Z3311 u112 112) 128)⟩⟩,⟨⟨⟨Z454,Z3632,Z454,Z454⟩,(R u71 Z1139 71),Z1777,(R (R Z2592 u113 113) u122 122)⟩,⟨⟨Z618,Z3882,Z618,Z618⟩,(R Z1321 u122 122),(R u70 Z1950 70),Z2764⟩,⟨⟨(R u1 Z806 1),Z4079,(R u1 Z806 1),(R u1 Z806 1)⟩,(R Z1451 u61 61),(R Z2164 u122 122),Z2859⟩,⟨⟨Z985,Z4159,Z985,Z985⟩,Z1553,(R Z2328 u125 125),Z3333⟩⟩⟩,⟨⟨⟨⟨(R u6 Z263 6),Z3427,(R u6 Z263 6),(R u6 Z263 6)⟩,Z1034,(R u1 Z1653 1),(R Z2378 u112 112)⟩,⟨⟨Z504,Z3737,Z504,Z504⟩,Z1202,Z1838,(R u52 Z2654 52)⟩,⟨⟨(R u70 Z664 70),Z4031,(R u70 Z664 70),(R u70 Z664 70)⟩,(R Z1374 u123 123),Z2005,Z2796⟩,⟨⟨Z875,Z4114,Z875,Z875⟩,(R u32 Z1482 32),Z2214,Z3158⟩⟩,⟨⟨⟨(R u1 Z376 1),Z3517,(R u1 Z376 1),(R u1 Z376 1)⟩,(R u6 Z1067 6),Z1707,Z2421⟩,⟨⟨(R Z551 u44 44),Z3817,(R Z551 u44 44),(R Z551 u44 44)⟩,(R u121 Z1251 121),Z1884,Z2704⟩,⟨⟨(R u7 Z700 7),Z4048,(R u7 Z700 7),(R u7 Z700 7)⟩,Z1390,(R u57 Z2080 57),Z2815⟩,⟨⟨Z907,Z4130,Z907,Z907⟩,Z1512,(R Z2270 u112 112),(R (R (R Z3234 u59 59) u61 61) u64 64)⟩⟩,⟨⟨⟨Z424,Z3579,Z424,Z424⟩,(R u70 Z1103 70),(R Z1745 u66 66),(R u57 Z2503 57)⟩,⟨⟨Z580,Z3863,Z580,Z580⟩,Z1297,(R u6 Z1923 6),(R (R Z2748 u113 113) u125 125)⟩,⟨⟨(R u32 Z745 32),Z4066,(R u32 Z745 32),(R u32 Z745 32)⟩,(R Z1422 u96 96),(R (R Z2140 u44 44) u58 58),Z2843⟩,⟨⟨(R Z948 u67 67),Z4147,(R Z948 u67 67),(R Z948 u67 67)⟩,(R u32 Z1538 32),Z2304,(R u128 (R (R Z3315 u96 96) u112 112) 128)⟩⟩,⟨⟨⟨Z463,Z3672,Z463,Z463⟩,(R u71 Z1148 71),Z1784,(R u52 Z2600 52)⟩,⟨⟨(R Z627 u69 69),Z3886,(R Z627 u69 69),(R Z627 u69 69)⟩,(R Z1345 u59 59),(R u7 Z1967 7),Z2771⟩,⟨⟨(R u65 Z824 65),Z4084,(R u65 Z824 65),(R u65 Z824 65)⟩,Z1455,(R Z2168 u122 122),Z2889⟩,⟨⟨Z994,Z4163,Z994,Z994⟩,Z1575,Z2336,Z3372⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z31 65),Z3380,(R u65 Z31 65),(R u65 Z31 65)⟩,(R Z1002 u116 116),(R Z1582 u96 96),(R Z2351 u48 48)⟩,⟨⟨(R Z472 u66 66),Z3707,(R Z472 u66 66),(R Z472 u66 66)⟩,(R u71 Z1156 71),(R Z1796 u67 67),(R (R (R Z2641 u113 113) u116 116) u123 123)⟩,⟨⟨(R u6 Z635 6),Z4020,(R u6 Z635 6),(R u6 Z635 6)⟩,Z1351,Z1979,Z2783⟩,⟨⟨(R Z840 u113 113),Z4089,(R Z840 u113 113),(R Z840 u113 113)⟩,Z1462,(R (R Z2191 u44 44) u59 59),(R Z2908 u116 116)⟩⟩,⟨⟨⟨(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),Z3443,(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72)⟩,Z1043,(R u65 Z1673 65),Z2394⟩,⟨⟨Z513,Z3757,Z513,Z513⟩,(R u57 Z1220 57),(R Z1849 u116 116),(R u52 Z2659 52)⟩,⟨⟨(R u70 Z674 70),Z4037,(R u70 Z674 70),(R u70 Z674 70)⟩,Z1379,Z2049,Z2803⟩,⟨⟨Z884,Z4119,Z884,Z884⟩,Z1487,(R Z2222 u123 123),(R (R Z3182 u61 61) u64 64)⟩⟩,⟨⟨⟨(R u65 Z396 65),Z3531,(R u65 Z396 65),(R u65 Z396 65)⟩,(R u6 Z1077 6),Z1724,(R Z2429 u112 112)⟩,⟨⟨Z563,Z3833,Z563,Z563⟩,(R u121 Z1260 121),Z1895,Z2719⟩,⟨⟨(R u71 Z714 71),Z4054,(R u71 Z714 71),(R u71 Z714 71)⟩,Z1395,(R u121 Z2098 121),Z2824⟩,⟨⟨Z926,Z4136,Z926,Z926⟩,Z1525,Z2276,(R u128 Z3246 128)⟩⟩,⟨⟨⟨(R Z442 u2 2),Z3613,(R Z442 u2 2),(R Z442 u2 2)⟩,(R u7 Z1120 7),Z1760,Z2547⟩,⟨⟨(R Z602 u5 5),Z3874,(R Z602 u5 5),(R Z602 u5 5)⟩,Z1307,(R u70 Z1938 70),Z2754⟩,⟨⟨(R (R (R Z790 u72 72) u96 96) u112 112),Z4071,(R (R (R Z790 u72 72) u96 96) u112 112),(R (R (R Z790 u72 72) u96 96) u112 112)⟩,Z1428,Z2148,Z2849⟩,⟨⟨(R u52 Z955 52),Z4152,(R u52 Z955 52),(R u52 Z955 52)⟩,(R u32 Z1544 32),Z2315,Z3320⟩⟩⟩,⟨⟨⟨⟨Z141,Z3386,Z141,Z141⟩,Z1013,(R (R u32 Z1609 32) u64 64),Z2362⟩,⟨⟨Z481,Z3716,Z481,Z481⟩,(R u32 Z1172 32),Z1826,(R (R Z2646 u113 113) u123 123)⟩,⟨⟨(R u6 Z644 6),(R (R Z4024 u48 48) u112 112),(R u6 Z644 6),(R u6 Z644 6)⟩,Z1359,(R u71 Z1994 71),Z2787⟩,⟨⟨Z856,Z4106,Z856,Z856⟩,Z1471,(R Z2196 u59 59),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61)⟩⟩,⟨⟨⟨(R u71 Z311 71),Z3472,(R u71 Z311 71),(R u71 Z311 71)⟩,(R Z1053 u69 69),(R u65 Z1684 65),Z2399⟩,⟨⟨(R Z522 u67 67),Z3778,(R Z522 u67 67),(R Z522 u67 67)⟩,(R u57 Z1229 57),Z1860,(R u52 Z2663 52)⟩,⟨⟨Z682,Z4041,Z682,Z682⟩,Z1383,Z2064,Z2807⟩,⟨⟨(R Z894 u66 66),Z4123,(R Z894 u66 66),(R Z894 u66 66)⟩,(R u32 Z1492 32),Z2257,(R u128 Z3199 128)⟩⟩,⟨⟨⟨(R u65 Z405 65),Z3566,(R u65 Z405 65),(R u65 Z405 65)⟩,(R u70 Z1091 70),Z1731,(R Z2433 u112 112)⟩,⟨⟨Z571,Z3841,Z571,Z571⟩,Z1275,(R Z1903 u69 69),(R Z2725 u61 61)⟩,⟨⟨(R u71 Z723 71),Z4058,(R u71 Z723 71),(R u71 Z723 71)⟩,Z1409,(R u121 Z2106 121),Z2835⟩,⟨⟨Z933,(R (R Z4140 u48 48) u112 112),Z933,Z933⟩,(R Z1530 u96 96),Z2287,(R u128 Z3292 128)⟩⟩,⟨⟨⟨Z450,Z3619,Z450,Z450⟩,(R u7 Z1127 7),Z1773,(R (R (R Z2588 u113 113) u116 116) u122 122)⟩,⟨⟨Z612,Z3879,Z612,Z612⟩,(R Z1318 u122 122),(R u70 Z1946 70),Z2758⟩,⟨⟨(R u1 Z798 1),Z4075,(R u1 Z798 1),(R u1 Z798 1)⟩,Z1442,Z2156,Z2855⟩,⟨⟨Z980,Z4156,Z980,Z980⟩,Z1549,(R Z2325 u125 125),Z3327⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z189 u66 66) u67 67) u72 72),Z3415,(R (R (R Z189 u66 66) u67 67) u72 72),(R (R (R Z189 u66 66) u67 67) u72 72)⟩,(R Z1027 u5 5),Z1640,Z2374⟩,⟨⟨Z493,Z3724,Z493,Z493⟩,(R Z1186 u8 8),Z1832,(R u52 Z2651 52)⟩,⟨⟨(R u6 Z651 6),Z4028,(R u6 Z651 6),(R u6 Z651 6)⟩,(R Z1371 u123 123),(R u71 Z2002 71),Z2792⟩,⟨⟨(R Z868 u2 2),Z4111,(R Z868 u2 2),(R Z868 u2 2)⟩,(R Z1479 u125 125),Z2203,(R (R (R (R Z3075 u44 44) u58 58) u59 59) u64 64)⟩⟩,⟨⟨⟨Z368,Z3498,Z368,Z368⟩,Z1057,Z1698,(R Z2407 u48 48)⟩,⟨⟨Z527,Z3805,Z527,Z527⟩,(R u57 Z1235 57),Z1880,(R u52 Z2667 52)⟩,⟨⟨(R u7 Z694 7),Z4045,(R u7 Z694 7),(R u7 Z694 7)⟩,(R u32 Z1387 32),(R u57 Z2074 57),Z2811⟩,⟨⟨Z898,Z4127,Z898,Z898⟩,(R u32 Z1497 32),Z2264,Z3231⟩⟩,⟨⟨⟨(R u65 Z412 65),Z3574,(R u65 Z412 65),(R u65 Z412 65)⟩,(R u70 Z1099 70),(R Z1742 u66 66),(R u57 Z2497 57)⟩,⟨⟨Z577,Z3860,Z577,Z577⟩,(R Z1294 u58 58),(R u6 Z1915 6),Z2736⟩,⟨⟨(R u71 Z730 71),Z4062,(R u71 Z730 71),(R u71 Z730 71)⟩,Z1416,Z2117,Z2839⟩,⟨⟨Z942,(R (R Z4144 u48 48) u112 112),Z942,Z942⟩,(R u32 Z1535 32),(R Z2300 u61 61),(R u128 (R Z3312 u96 96) 128)⟩⟩,⟨⟨⟨Z457,Z3641,Z457,Z457⟩,(R u71 Z1142 71),Z1778,(R (R Z2593 u116 116) u122 122)⟩,⟨⟨Z619,Z3883,Z619,Z619⟩,Z1322,(R u70 Z1951 70),Z2767⟩,⟨⟨(R u1 Z808 1),Z4080,(R u1 Z808 1),(R u1 Z808 1)⟩,(R Z1452 u61 61),Z2165,(R Z2883 u64 64)⟩,⟨⟨Z988,Z4160,Z988,Z988⟩,Z1571,Z2329,Z3337⟩⟩⟩,⟨⟨⟨⟨(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),Z3432,(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8)⟩,Z1035,(R u1 Z1656 1),(R Z2379 u112 112)⟩,⟨⟨Z506,Z3739,Z506,Z506⟩,(R (R Z1210 u72 72) u96 96),Z1840,(R u52 Z2655 52)⟩,⟨⟨(R u70 Z667 70),Z4032,(R u70 Z667 70),(R u70 Z667 70)⟩,Z1375,Z2023,Z2797⟩,⟨⟨Z876,(R (R Z4115 u48 48) u112 112),Z876,Z876⟩,(R u32 Z1483 32),(R Z2217 u123 123),Z3178⟩⟩,⟨⟨⟨(R u1 Z377 1),Z3519,(R u1 Z377 1),(R u1 Z377 1)⟩,(R u6 Z1069 6),Z1710,Z2422⟩,⟨⟨Z556,Z3823,Z556,Z556⟩,(R u121 Z1252 121),Z1886,Z2706⟩,⟨⟨(R u7 Z701 7),Z4049,(R u7 Z701 7),(R u7 Z701 7)⟩,Z1391,(R u57 Z2081 57),Z2817⟩,⟨⟨Z913,Z4131,Z913,Z913⟩,Z1513,(R Z2271 u112 112),(R (R Z3235 u61 61) u64 64)⟩⟩,⟨⟨⟨Z431,Z3589,Z431,Z431⟩,Z1105,Z1746,(R u57 Z2505 57)⟩,⟨⟨Z590,Z3864,Z590,Z590⟩,Z1300,(R u6 Z1924 6),(R Z2750 u125 125)⟩,⟨⟨(R u32 Z751 32),Z4067,(R u32 Z751 32),(R u32 Z751 32)⟩,(R Z1423 u96 96),(R (R Z2141 u44 44) u58 58),Z2844⟩,⟨⟨(R Z949 u67 67),Z4148,(R Z949 u67 67),(R Z949 u67 67)⟩,(R u32 Z1539 32),Z2306,(R u128 (R (R Z3316 u96 96) u112 112) 128)⟩⟩,⟨⟨⟨Z466,Z3680,Z466,Z466⟩,(R u71 Z1150 71),Z1786,Z2606⟩,⟨⟨(R Z628 u69 69),Z4015,(R Z628 u69 69),(R Z628 u69 69)⟩,(R Z1346 u59 59),(R u7 Z1974 7),Z2776⟩,⟨⟨(R u65 Z826 65),Z4085,(R u65 Z826 65),(R u65 Z826 65)⟩,Z1456,(R Z2169 u122 122),(R u128 Z2893 128)⟩,⟨⟨Z998,Z4164,Z998,Z998⟩,Z1576,Z2337,Z3373⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2441063 ok2441063)
