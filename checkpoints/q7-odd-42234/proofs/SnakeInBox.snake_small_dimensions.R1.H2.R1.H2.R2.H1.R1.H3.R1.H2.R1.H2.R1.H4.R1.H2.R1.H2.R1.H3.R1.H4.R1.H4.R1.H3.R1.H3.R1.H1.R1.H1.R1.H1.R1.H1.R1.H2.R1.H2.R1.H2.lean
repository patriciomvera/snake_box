import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1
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
private def s2474100 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 3211543) (lf 155655) (lf 155655)) (lf 31339370061861) (lf 1153024871049330848) (lf 15772475619)) (node (node (lf 139273) (lf 17046741118) (lf 139273) (lf 139273)) (lf 11879702699) (lf 129206509461699) (lf 130307900334251)) (node (node (lf 7896026205551422750854) (lf 100065759117336) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 105015642841255) (lf 121510599237781) (lf 60480387940400)) (node (node (lf 14966595743) (lf 16643981384) (lf 14966595743) (lf 14966595743)) (lf 68723570860077) (lf 6241869909) (lf 8255266907))) (node (node (node (lf 303109) (lf 3178821) (lf 303109) (lf 303109)) (lf 128104447385737) (lf 46734412161093) (lf 4353900032388126785574)) (node (node (lf 12013723795) (lf 14362001415) (lf 12013723795) (lf 12013723795)) (lf 11879702701) (lf 15906480331) (lf 68726792478821)) (node (node (lf 119309428007061) (lf 116559507521576) (lf 119309428007061) (lf 119309428007061)) (lf 31339638497305) (lf 119311441649815) (lf 811059)) (node (node (lf 1335331) (lf 138552827412566) (lf 1335331) (lf 1335331)) (lf 16980091053) (lf 139103053717661) (lf 139104060407996))) (node (node (node (lf 684626317392527492) (lf 1187845) (lf 684626317392527492) (lf 684626317392527492)) (lf 102816082649251) (lf 47834058006599) (lf 7047274597)) (node (node (lf 117110136283283) (lf 10200743953) (lf 117110136283283) (lf 117110136283283)) (lf 12550824083) (lf 14966989007) (lf 130307833036972)) (node (node (lf 102815008776339) (lf 126455917625396) (lf 102815008776339) (lf 102815008776339)) (lf 12416622745) (lf 48934106505241) (lf 8121147495)) (node (node (lf 55528894275619) (lf 139653412798566) (lf 55528894275619) (lf 55528894275619)) (lf 17114325179) (lf 69825364418591) (lf 140754603065534))) (node (node (node (lf 253969) (lf 14228168788) (lf 253969) (lf 253969)) (lf 12684992683) (lf 44535120453701) (lf 8121032777)) (node (node (lf 47832447049751) (lf 14630469649) (lf 47832447049751) (lf 47832447049751)) (lf 101716973625493) (lf 14027423888) (lf 140203773485263)) (node (node (lf 10805813397) (lf 12482838586) (lf 10805813397) (lf 10805813397)) (lf 103916399648939) (lf 136354006221012) (lf 141303956185305)) (node (lf 56628540203047) (lf 17248542909) (lf 6376071249) (lf 3178761)))) (node (node (node (node (lf 1335429) (lf 3277083) (lf 1335429) (lf 1335429)) (lf 3837138962656239321096) (lf 13356277955) (lf 15772442787)) (node (node (lf 1187977) (lf 10201653272) (lf 1187977) (lf 1187977)) (lf 11745452199) (lf 1053955576194228418) (lf 131407411765419)) (node (node (lf 3246879176145877778452) (lf 117657945423896) (lf 3246879176145877778452) (lf 3246879176145877778452)) (lf 855785096552530086) (lf 120960776315028) (lf 1007733)) (node (node (lf 12819095703) (lf 119860995244116) (lf 12819095703) (lf 12819095703)) (lf 12685107381) (lf 68725718605909) (lf 563017031416119388))) (node (node (node (lf 1351813) (lf 3227975) (lf 1351813) (lf 1351813)) (lf 8560118009301034123428) (lf 97926090784102505085681668) (lf 128108608643239)) (node (node (lf 29138736029715) (lf 819207) (lf 29138736029715) (lf 29138736029715)) (lf 1466419) (lf 15906480325) (lf 8389501029)) (node (node (lf 7969822190145161576596) (lf 126455112319016) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 11511308765289750265880) (lf 118761685827734) (lf 1851570)) (node (node (lf 11476967587) (lf 128657491050586) (lf 11476967587) (lf 11476967587)) (lf 9298010295745849426076) (lf 1135028616763637916) (lf 69826438225983))) (node (node (node (lf 630801) (lf 10201636888) (lf 630801) (lf 630801)) (lf 837765199746654370) (lf 56630687948871) (lf 8121032807)) (node (node (lf 117110136348821) (lf 12080021521) (lf 117110136348821) (lf 117110136348821)) (lf 33538930286613) (lf 16040714443) (lf 8523735147)) (node (node (lf 837756402579759250) (lf 139650057355316) (lf 837756402579759250) (lf 837756402579759250)) (lf 136901614280857) (lf 5973385241) (lf 8523800663)) (node (node (lf 55528894341157) (lf 138555109113976) (lf 55528894341157) (lf 55528894341157)) (lf 17114325167) (lf 140202699612367) (lf 141304359002361))) (node (node (node (lf 9961593105864873607174) (lf 14630821978) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 15906250925) (lf 3246987285079943315464) (lf 136904835915945)) (node (node (lf 100615582834835) (lf 15435874321) (lf 100615582834835) (lf 100615582834835)) (lf 828761849185206420) (lf 5704933395) (lf 1144045712696983758)) (node (node (lf 14832345237) (lf 12483067962) (lf 14832345237) (lf 14832345237)) (lf 105015911276699) (lf 1794139) (lf 140754200363224)) (node (lf 100617059377319) (lf 17248542881) (lf 51682952740896) (lf 3195149)))) (node (node (node (node (lf 1597575) (lf 3227943) (lf 1597575) (lf 1597575)) (lf 97318121824421) (lf 15235342531) (lf 4280131071041755430948)) (node (node (lf 1543675923) (lf 12080701492) (lf 1543675923) (lf 1543675923)) (lf 16040452263) (lf 5436448837) (lf 1071986469458493610)) (node (node (lf 88520954929301) (lf 128653061865496) (lf 88520954929301) (lf 88520954929301)) (lf 855784546461073558) (lf 4353854988144777773126) (lf 1007735)) (node (node (lf 1318945) (lf 136353669906516) (lf 1318945) (lf 1318945)) (lf 103916399665325) (lf 8389369933) (lf 563013732344234044))) (node (node (node (lf 319495) (lf 3309933) (lf 319495) (lf 319495)) (lf 8560118009301034107016) (lf 112163408068740) (lf 127008828350631)) (node (node (lf 46732801155093) (lf 15704342535) (lf 46732801155093) (lf 46732801155093)) (lf 12282405043) (lf 5436465223) (lf 8389500973)) (node (node (lf 1269787) (lf 139649252048936) (lf 1269787) (lf 1269787)) (lf 136901614297269) (lf 5973401685) (lf 8121131061)) (node (node (lf 12013854883) (lf 15435874404) (lf 12013854883) (lf 12013854883)) (lf 69823216705591) (lf 8523604059) (lf 572024230268092478))) (node (node (node (lf 1679505) (lf 12080685108) (lf 1679505) (lf 1679505)) (lf 1053944579064422562) (lf 118211393151171) (lf 66527500754985)) (node (node (lf 7822230220957683957892) (lf 12482723857) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 4279914871868140961812) (lf 8781650092566125297862) (lf 7449927727)) (node (node (lf 1286173) (lf 117659958689846) (lf 1286173) (lf 1286173)) (lf 136901614182553) (lf 8120901705) (lf 7986667575)) (node (lf 99517413531813) (lf 140200551866551) (lf 1144036915530088654) (lf 141304291885304))) (node (node (node (lf 1302663) (lf 15436128358) (lf 1302663) (lf 1302663)) (lf 8707709976289488486564) (lf 1663051) (lf 136355080093864)) (node (node (lf 118209782161559) (lf 16643981329) (lf 118209782161559) (lf 118209782161559)) (lf 34638441930775) (lf 1744981) (lf 1144045712428351662)) (node (node (lf 2214846487) (lf 138550948364346) (lf 2214846487) (lf 2214846487)) (lf 855787295844221082) (lf 122610245001371) (lf 1153058409375531192)) (node (lf 127005338427555) (lf 17248526497) (lf 7181475939) (lf 3162383)))) (node (node (node (node (lf 873787397950718084) (lf 3178801) (lf 873787397950718084) (lf 873787397950718084)) (lf 128105521160359) (lf 46734143692867) (lf 4280131071041755185188)) (node (node (lf 10134659219) (lf 589831) (lf 10134659219) (lf 10134659219)) (lf 3288719401) (lf 7315628109) (lf 7315742821)) (node (node (lf 119309428007063) (lf 98967321215016) (lf 119309428007063) (lf 119309428007063)) (lf 66524279136309) (lf 4353854988144777674774) (lf 1007715)) (node (node (lf 10805829789) (lf 14362116182) (lf 10805829789) (lf 10805829789)) (lf 139100906021021) (lf 121510733455517) (lf 139104127525053))) (node (node (node (lf 1368199) (lf 3219847) (lf 1368199) (lf 1368199)) (lf 129204361732267) (lf 1630279) (lf 1044962122311188646)) (node (node (lf 99516071190675) (lf 16912449543) (lf 99516071190675) (lf 99516071190675)) (lf 12550856883) (lf 7449731143) (lf 139104127639757)) (node (node (lf 120407194837147) (lf 116560312827956) (lf 120407194837147) (lf 120407194837147)) (lf 101717107875993) (lf 5973401673) (lf 7852564565)) (node (node (lf 8338730055520019054755) (lf 17046683748) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 69823216672799) (lf 8523604047) (lf 141304358887615))) (node (node (node (lf 1417373) (lf 12483338298) (lf 1417373) (lf 1417373)) (lf 7315267629) (lf 963883583311200390) (lf 7047258153)) (node (node (lf 30238650343447) (lf 14227767313) (lf 30238650343447) (lf 30238650343447)) (lf 101716973740197) (lf 663629) (lf 69826438324303)) (node (node (lf 10805813403) (lf 128655075131446) (lf 10805813403) (lf 10805813403)) (lf 4501275802401721630746) (lf 136903762043093) (lf 545000433883217976)) (node (lf 1368103) (lf 140200551833759) (lf 1144036915261587614) (lf 3219847))) (node (node (node (lf 1695903) (lf 16644087928) (lf 1695903) (lf 1695903)) (lf 7449468971) (lf 120410282221763) (lf 4501501009324950700106)) (node (node (lf 6715326495144419672198) (lf 17046683665) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 4353710854812276670486) (lf 4280059004650550607892) (lf 7315529777)) (node (node (lf 6375858207) (lf 14630469704) (lf 6375858207) (lf 6375858207)) (lf 1548349) (lf 999920078253801626) (lf 8389615675)) (node (lf 8486285992611741450374) (lf 1153025970829459632) (lf 6913024067) (lf 3326223))))) (node (node (node (node (node (lf 548883) (lf 3227927) (lf 548883) (lf 548883)) (lf 31338833158153) (lf 4765294659) (lf 15504007363)) (node (node (lf 270353) (lf 1187847) (lf 270353) (lf 270353)) (lf 11879702695) (lf 129207314800843) (lf 130307900137643)) (node (node (lf 1253401) (lf 102264782405656) (lf 1253401) (lf 1253401)) (lf 105015642841239) (lf 119311307415701) (lf 60480119504944)) (node (node (lf 10671579287) (lf 16912449608) (lf 10671579287) (lf 10671579287)) (lf 68723570860061) (lf 6241869901) (lf 8255266875))) (node (node (node (lf 565253) (lf 3195205) (lf 565253) (lf 565253)) (lf 128105521225897) (lf 55530505183301) (lf 4353927054535982366758)) (node (node (lf 12013756563) (lf 14362402902) (lf 12013756563) (lf 12013756563)) (lf 11879702697) (lf 14027432133) (lf 59930565189677)) (node (node (lf 119307817394313) (lf 117659019165736) (lf 119307817394313) (lf 119307817394313)) (lf 66524279119913) (lf 122609976533143) (lf 679987)) (node (node (lf 2617548835) (lf 139652339056726) (lf 2617548835) (lf 2617548835)) (lf 16980091037) (lf 1135028616763703500) (lf 1153060608667254972))) (node (node (node (lf 756683911430455428) (lf 1089553) (lf 756683911430455428) (lf 756683911430455428)) (lf 129204361715875) (lf 56630151028807) (lf 66527500755045)) (node (node (lf 99516339658901) (lf 10201735192) (lf 99516339658901) (lf 99516339658901)) (lf 6863008549520194945170) (lf 16040730831) (lf 138554371571884)) (node (node (lf 120407194820755) (lf 128654940913716) (lf 120407194820755) (lf 120407194820755)) (lf 16711622837) (lf 66526426882073) (lf 8121147479)) (node (node (lf 29140078370853) (lf 136355146301546) (lf 29140078370853) (lf 29140078370853)) (lf 12819292335) (lf 122610245099727) (lf 140754602934462))) (node (node (node (lf 385041) (lf 14362001413) (lf 385041) (lf 385041)) (lf 15906218155) (lf 48933166964805) (lf 8121032745)) (node (node (lf 84022336846697872777953286) (lf 14630920282) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 6936804533563976614036) (lf 5839167571) (lf 140203773485231)) (node (node (lf 12684894365) (lf 116560715481146) (lf 12684894365) (lf 12684894365)) (lf 103916399648923) (lf 119311374647448) (lf 141303956185273)) (node (lf 88859811084653856798556166) (lf 17248542905) (lf 51683221241936) (lf 3211529)))) (node (node (node (node (lf 1597573) (lf 3178785) (lf 1597573) (lf 1597573)) (lf 3837174991453258285064) (lf 13624713411) (lf 1053968771877191842)) (node (node (lf 1319057) (lf 11274616839) (lf 1319057) (lf 1319057)) (lf 12819226795) (lf 1053962173398221003) (lf 129207851638955)) (node (node (lf 3246879172297385738248) (lf 119856968712216) (lf 3246879172297385738248) (lf 3246879172297385738248)) (lf 855785096552530070) (lf 118761551593620) (lf 958563)) (node (node (lf 14966579351) (lf 14227898452) (lf 14966579351) (lf 14966579351)) (lf 12685107373) (lf 6241820749) (lf 563017031416119356))) (node (node (node (lf 1613957) (lf 3342663) (lf 1613957) (lf 1613957)) (lf 8560081976655523119240) (lf 97926681079912863791333380) (lf 131407277777095)) (node (node (lf 46730922074131) (lf 1106020) (lf 46730922074131) (lf 46730922074131)) (lf 3691421747) (lf 15906611405) (lf 7315693645)) (node (node (lf 7969822186296669536392) (lf 128654135607336) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 12416639157) (lf 999917878962077846) (lf 8389599349)) (node (node (lf 12013838499) (lf 136354072559706) (lf 12013838499) (lf 12013838499)) (lf 1564735) (lf 1135028616360984732) (lf 572024230805094494))) (node (node (node (lf 9887797121271134814212) (lf 11274616837) (lf 9887797121271134814212) (lf 9887797121271134814212)) (lf 1053937981860438178) (lf 98530627489893313900199942) (lf 7047274569)) (node (node (lf 6641530511650192507012) (lf 12080783412) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 31339638464533) (lf 14966972615) (lf 7449960495)) (node (node (lf 981871590655615122) (lf 102266795671606) (lf 981871590655615122) (lf 981871590655615122)) (lf 12416524441) (lf 66526426865737) (lf 8523800631)) (node (node (lf 95119098552483) (lf 139654620758136) (lf 95119098552483) (lf 95119098552483)) (lf 17114325151) (lf 140202699612319) (lf 17249067261))) (node (node (node (lf 1302673) (lf 819205) (lf 1302673) (lf 1302673)) (lf 12684992677) (lf 3837319124235667931144) (lf 16644907238)) (node (node (lf 118207768879251) (lf 15436226662) (lf 118207768879251) (lf 118207768879251)) (lf 846776247694688404) (lf 6107619411) (lf 1144045712696983726)) (node (node (lf 14832607389) (lf 126456320278586) (lf 14832607389) (lf 14832607389)) (lf 105015911211163) (lf 122610379350219) (lf 140754200363192)) (node (lf 127005338443943) (lf 12685090977) (lf 50583441113120) (lf 3244301)))) (node (node (node (node (lf 1335443) (lf 3162411) (lf 1335443) (lf 1335443)) (lf 101716168335525) (lf 15235375299) (lf 3984965149814424109092)) (node (node (lf 1812111379) (lf 12214255623) (lf 1812111379) (lf 1812111379)) (lf 16040583343) (lf 7315529805) (lf 1062978719843958954)) (node (node (lf 101715094462613) (lf 136349643374616) (lf 101715094462613) (lf 101715094462613)) (lf 1515577) (lf 3468384250458863616022) (lf 974947)) (node (node (lf 2214846489) (lf 138552693194836) (lf 2214846489) (lf 2214846489)) (lf 103916399665309) (lf 8389369885) (lf 141304224653533))) (node (node (node (lf 581639) (lf 3285391) (lf 581639) (lf 581639)) (lf 1400875) (lf 116561454579844) (lf 131407143297191)) (node (node (lf 46732801187861) (lf 15704580202) (lf 46732801187861) (lf 46732801187861)) (lf 12550840499) (lf 6376005711) (lf 68726792429645)) (node (node (lf 50031738724379) (lf 100067638165556) (lf 50031738724379) (lf 50031738724379)) (lf 12416639145) (lf 48934106603593) (lf 8389566565)) (node (node (lf 15235080355) (lf 15704342628) (lf 15235080355) (lf 15235080355)) (lf 69823216705583) (lf 6376054863) (lf 572022031244836926))) (node (node (node (lf 1286277) (lf 12214255621) (lf 1286277) (lf 1286277)) (lf 1417261) (lf 127007486173379) (lf 57731273269289)) (node (node (lf 7822230220957885309060) (lf 12483436602) (lf 7822230220957885309060) (lf 7822230220957885309060)) (lf 4279896855820162596884) (lf 5436465225) (lf 8523735119)) (node (node (lf 2214830101) (lf 119858981978166) (lf 2214830101) (lf 2214830101)) (lf 1531963) (lf 5973286937) (lf 2039929)) (node (lf 774711505958748292) (lf 140200551866543) (lf 1004422578034032798) (lf 3162371))) (node (node (node (lf 1433735) (lf 15704342533) (lf 1433735) (lf 1433735)) (lf 1433647) (lf 113813212455107) (lf 16644907176)) (node (node (lf 118208171532435) (lf 16644186232) (lf 118208171532435) (lf 118208171532435)) (lf 4353710855362368127014) (lf 51132995510293) (lf 7449976913)) (node (node (lf 4228128799) (lf 139650460008506) (lf 4228128799) (lf 4228128799)) (lf 855787295844155546) (lf 122060556427466) (lf 8523849851)) (node (lf 127005875298467) (lf 17248493729) (lf 6778806339) (lf 3211535)))) (node (node (node (node (lf 1089541) (lf 3211569) (lf 1089541) (lf 1089541)) (lf 128104447402121) (lf 55530236715075) (lf 1892455)) (node (node (lf 10403094675) (lf 1105992) (lf 10403094675) (lf 10403094675)) (lf 3288703017) (lf 14027432139) (lf 8389501035)) (node (node (lf 88520954912905) (lf 100066832859176) (lf 88520954912905) (lf 88520954912905)) (lf 31339772715033) (lf 4353854987594686316566) (lf 1007699)) (node (node (lf 10805829785) (lf 126458199326806) (lf 10805829785) (lf 10805829785)) (lf 12685058221) (lf 139103053766861) (lf 140754468831452))) (node (node (node (lf 1630343) (lf 1105925) (lf 1630343) (lf 1630343)) (lf 102815948431523) (lf 43435608825923) (lf 1071984270166769830)) (node (node (lf 117108257235091) (lf 16912539772) (lf 117108257235091) (lf 117108257235091)) (lf 12282388643) (lf 7449862223) (lf 139104127639725)) (node (node (lf 102814874558611) (lf 117659824472116) (lf 102814874558611) (lf 102814874558611)) (lf 136901614297257) (lf 8120901719) (lf 7852564533)) (node (node (lf 1351717) (lf 128658296356966) (lf 1351717) (lf 1351717)) (lf 12819325111) (lf 8523603999) (lf 141304358756543))) (node (node (node (lf 1679517) (lf 589829) (lf 1679517) (lf 1679517)) (lf 7315365933) (lf 1035941177349128326) (lf 66527500738633)) (node (node (lf 47830836387863) (lf 14228267092) (lf 47830836387863) (lf 47830836387863)) (lf 101716973740181) (lf 663625) (lf 140203773485287)) (node (node (lf 10537361557) (lf 136351656640566) (lf 10537361557) (lf 10537361557)) (lf 4501284809600976371738) (lf 119311441764505) (lf 4464643554372395663416)) (node (lf 30239321546787) (lf 9371806279240076607646) (lf 6376104025) (lf 3227907))) (node (node (node (lf 1695919) (lf 16912449541) (lf 1695919) (lf 1695919)) (lf 4228243495) (lf 129206375243971) (lf 131407546245347)) (node (node (lf 7895918115861830975622) (lf 17046839422) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 105015777091751) (lf 4280040988602572242964) (lf 60480388137040)) (node (node (lf 10805829787) (lf 819272) (lf 10805829787) (lf 10805829787)) (lf 33539064504365) (lf 120960977551514) (lf 8523833451)) (node (lf 8486322024707295297670) (lf 1153025970829459616) (lf 6913024035) (lf 3195157))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 3277079) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 57728185999397) (lf 5033730115) (lf 15504007331)) (node (node (lf 401425) (lf 1187975) (lf 401425) (lf 401425)) (lf 12819243183) (lf 129207314768067) (lf 131407411962059)) (node (node (lf 18143619768329) (lf 10201137176) (lf 18143619768329) (lf 18143619768329)) (lf 100617327796375) (lf 121510330671253) (lf 59380607877168)) (node (node (lf 12819095707) (lf 17046683720) (lf 12819095707) (lf 12819095707)) (lf 68723570810925) (lf 8389369947) (lf 8255135803))) (node (node (node (lf 1122437) (lf 3227973) (lf 1122437) (lf 1122437)) (lf 128104984289417) (lf 55531042054213) (lf 131407277777123)) (node (node (lf 801725406134829203) (lf 14630469639) (lf 801725406134829203) (lf 801725406134829203)) (lf 11879686313) (lf 14832771277) (lf 68726792478797)) (node (node (lf 6789122479188201341064) (lf 119858042454056) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 66524279119897) (lf 122060287959238) (lf 4501537042519412064306)) (node (node (lf 6644080675) (lf 14630551642) (lf 6644080675) (lf 6644080675)) (lf 139100905971885) (lf 995415378645057692) (lf 2089087))) (node (node (node (lf 237585) (lf 1187973) (lf 237585) (lf 237585)) (lf 129205167055019) (lf 56630687899719) (lf 57731273498697)) (node (node (lf 117108525703317) (lf 11274616849) (lf 117108525703317) (lf 117108525703317)) (lf 1482805) (lf 13893198023) (lf 1957999)) (node (node (lf 120409073901723) (lf 136351522422836) (lf 120409073901723) (lf 120409073901723)) (lf 101716973658265) (lf 5973385289) (lf 8121147447)) (node (node (lf 55528357437477) (lf 138554169589866) (lf 55528357437477) (lf 55528357437477)) (lf 12819292319) (lf 140202699612375) (lf 1153061708313116862))) (node (node (node (lf 647185) (lf 14362386518) (lf 647185) (lf 647185)) (lf 11879686309) (lf 40136939708425) (lf 7047028777)) (node (node (lf 84023517438318590189256710) (lf 819217) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 846777897163571364) (lf 6107603027) (lf 140203773452495)) (node (node (lf 14832378013) (lf 117660227125306) (lf 14832378013) (lf 14832378013)) (lf 103916399583387) (lf 136354006220952) (lf 141303956054201)) (node (lf 100616656707747) (lf 12819243169) (lf 51683221241888) (lf 3227913)))) (node (node (node (node (lf 1204359) (lf 3211553) (lf 1204359) (lf 1204359)) (lf 3837174995301750325256) (lf 15235326147) (lf 59930162274341)) (node (node (lf 1450129) (lf 11275395112) (lf 1450129) (lf 1450129)) (lf 16040452267) (lf 1679437) (lf 1071986469458690250)) (node (node (lf 3246879176145877778440) (lf 10201366552) (lf 3246879176145877778440) (lf 3246879176145877778440)) (lf 828762948696850582) (lf 120960574849172) (lf 958547)) (node (node (lf 14966841503) (lf 126458065109076) (lf 14966841503) (lf 14966841503)) (lf 12685107357) (lf 8389369941) (lf 563017031415988284))) (node (node (node (lf 73735) (lf 3318163) (lf 73735) (lf 73735)) (lf 8560118005452542083208) (lf 97926681115943859833552900) (lf 131407277777063)) (node (node (lf 46732801122323) (lf 15435874311) (lf 46732801122323) (lf 46732801122323)) (lf 3959857203) (lf 8707854109071898132676) (lf 7315693613)) (node (node (lf 7969822190145161576584) (lf 136350717116456) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 101717107974313) (lf 122060220711062) (lf 8121131109)) (node (node (lf 15235063971) (lf 138553095848026) (lf 15235063971) (lf 15235063971)) (lf 34638576148527) (lf 1826911) (lf 572024230805094462))) (node (node (node (lf 1286289) (lf 11275378728) (lf 1286289) (lf 1286289)) (lf 1053944579064430763) (lf 98531217785703672605851654) (lf 7047274537)) (node (node (lf 7822122132367603810436) (lf 12214255633) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 2213861519564692815892) (lf 16040714439) (lf 8523735143)) (node (node (lf 981886983952629915) (lf 12214403126) (lf 981886983952629915) (lf 981886983952629915)) (lf 16711622825) (lf 48933972287513) (lf 7986798679)) (node (node (lf 99517145063587) (lf 139654889193596) (lf 99517145063587) (lf 99517145063587)) (lf 105015911309487) (lf 140202699579599) (lf 17249067257))) (node (node (node (lf 1433745) (lf 1089636) (lf 1433745) (lf 1433745)) (lf 15906218149) (lf 3837319128084159971336) (lf 136355080093864)) (node (node (lf 100615985504407) (lf 15704342545) (lf 100615985504407) (lf 100615985504407)) (lf 846777897163456660) (lf 5839151171) (lf 1076488969238724782)) (node (node (lf 8117414157133615939732) (lf 128655343566906) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 102816351084699) (lf 122610379350171) (lf 140754200232120)) (node (lf 127005875314855) (lf 17248526521) (lf 1859683) (lf 3260685)))) (node (node (node (node (lf 1597587) (lf 3195179) (lf 1597587) (lf 1597587)) (lf 128104447402149) (lf 1017924579749298371) (lf 4280113054993776934948)) (node (node (lf 5570207763) (lf 12214919222) (lf 5570207763) (lf 5570207763)) (lf 8781505959783715651750) (lf 6241755205) (lf 1071985919098699946)) (node (node (lf 119307280507029) (lf 138548666662936) (lf 119307280507029) (lf 119307280507029)) (lf 31339772813353) (lf 4353854988144777773078) (lf 974931)) (node (node (lf 2214830105) (lf 139652204838996) (lf 2214830105) (lf 2214830105)) (lf 139100906021045) (lf 121510733455565) (lf 141304224653501))) (node (node (node (lf 1122439) (lf 3252619) (lf 1122439) (lf 1122439)) (lf 10994736874783114616866) (lf 954875284410613892) (lf 1071984270166999238)) (node (node (lf 83418980732527781374738436) (lf 16643981319) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 12148170915) (lf 7449747535) (lf 68726792429613)) (node (node (lf 10404368998033204142098) (lf 102266661453876) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 12416639129) (lf 66526426882133) (lf 8389566549)) (node (node (lf 12013887651) (lf 16643981412) (lf 12013887651) (lf 12013887651)) (lf 69823216705567) (lf 8523604055) (lf 4686022498755334094910))) (node (node (node (lf 1417349) (lf 12214902838) (lf 1417349) (lf 1417349)) (lf 4094009387) (lf 127008023044291) (lf 8121032805)) (node (node (lf 1237015) (lf 589841) (lf 1237015) (lf 1237015)) (lf 4279914870218672078868) (lf 663631) (lf 8523735087)) (node (node (lf 4093911069) (lf 12214632502) (lf 4093911069) (lf 4093911069)) (lf 4501284810151336230954) (lf 8120901657) (lf 545000433883349080)) (node (lf 810740302977712260) (lf 140200551866527) (lf 1144036915530088606) (lf 3187075))) (node (node (node (lf 1695879) (lf 15704563818) (lf 1695879) (lf 1695879)) (lf 7449485359) (lf 120410416455883) (lf 1925227)) (node (node (lf 118209782145171) (lf 16912449553) (lf 118209782145171) (lf 118209782145171)) (lf 4353710855362368126998) (lf 4280059004650550607940) (lf 7449944145)) (node (node (lf 4228112411) (lf 14227767368) (lf 4228112411) (lf 4228112411)) (lf 846779546229620890) (lf 999920078253801626) (lf 8389615723)) (node (lf 127005875364007) (lf 17248428193) (lf 6778806307) (lf 3244303)))) (node (node (node (node (lf 73733) (lf 3211577) (lf 73733) (lf 73733)) (lf 97318121808009) (lf 46734412128323) (lf 4353927054535982596166)) (node (node (lf 12013707411) (lf 14227767303) (lf 12013707411) (lf 12013707411)) (lf 11215841098488869093392) (lf 13758980293) (lf 7315742797)) (node (node (lf 119307817394325) (lf 102265856147496) (lf 119307817394325) (lf 119307817394325)) (lf 66524279136297) (lf 122610110881991) (lf 1007667)) (node (node (lf 10805813401) (lf 128657222615126) (lf 10805813401) (lf 10805813401)) (lf 12685058205) (lf 139103053766813) (lf 140754468831420))) (node (node (node (lf 40134926082057) (lf 1089543) (lf 40134926082057) (lf 40134926082057)) (lf 129204227498147) (lf 47833655337027) (lf 1071983720075411622)) (node (node (lf 99516339626131) (lf 17046683655) (lf 99516339626131) (lf 99516339626131)) (lf 12282388627) (lf 14027448523) (lf 138554371817676)) (node (node (lf 120407060603027) (lf 119858847760436) (lf 120407060603027) (lf 120407060603027)) (lf 136901614297241) (lf 5973401625) (lf 7852433461)) (node (node (lf 29139809902627) (lf 136354877866086) (lf 29139809902627) (lf 29139809902627)) (lf 12819325103) (lf 69825364451415) (lf 140203773386943))) (node (node (node (lf 1679533) (lf 1089608) (lf 1679533) (lf 1679533)) (lf 11879686315) (lf 1035945575395639430) (lf 66527500738601)) (node (node (lf 47832447000599) (lf 14362001425) (lf 47832447000599) (lf 47832447000599)) (lf 103915996995733) (lf 114912791199888) (lf 131407411994831)) (node (node (lf 12684861595) (lf 138550679928886) (lf 12684861595) (lf 12684861595)) (lf 105016045559987) (lf 136903762043033) (lf 545000433077911608)) (node (lf 56628540153895) (lf 12819341497) (lf 6376104017) (lf 3326211))) (node (node (node (lf 927837191354318982) (lf 16912523388) (lf 927837191354318982) (lf 927837191354318982)) (lf 7449468967) (lf 129207314784459) (lf 131407546245323)) (node (node (lf 7896026202252887867526) (lf 92369177608216) (lf 7896026202252887867526) (lf 7896026202252887867526)) (lf 105015777091735) (lf 4280059004650550493204) (lf 60480388137008)) (node (node (lf 10805829783) (lf 15435874376) (lf 10805829783) (lf 10805829783)) (lf 33539064504349) (lf 122060489179290) (lf 8523833435)) (node (lf 1384489) (lf 1153025970829394080) (lf 7181459491) (lf 3227925))))) (node (node (node (node (node (lf 1204357) (lf 3195163) (lf 1204357) (lf 1204357)) (lf 3837174995301750325284) (lf 6644359235) (lf 15772442819)) (node (node (lf 663569) (lf 10200743943) (lf 663569) (lf 663569)) (lf 16040468655) (lf 981897982156300482) (lf 131407411962027)) (node (node (lf 18143619751945) (lf 116558433779736) (lf 18143619751945) (lf 18143619751945)) (lf 105015642742935) (lf 120960776315076) (lf 974965)) (node (node (lf 14966579355) (lf 117661971955796) (lf 14966579355) (lf 14966579355)) (lf 68723570810909) (lf 6241869853) (lf 2072701))) (node (node (node (lf 1220741) (lf 3162439) (lf 1220741) (lf 1220741)) (lf 6789194545579406164104) (lf 55531042086981) (lf 128108608643271)) (node (node (lf 1220629) (lf 14630838362) (lf 1220629) (lf 1220629)) (lf 797232803100295312) (lf 14832738501) (lf 68726792478765)) (node (node (lf 7969714099905612644488) (lf 11275108392) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 66524279021593) (lf 122060287959190) (lf 1859763)) (node (node (lf 11208532131) (lf 126458467762266) (lf 11208532131) (lf 11208532131)) (lf 139100905971869) (lf 1135028616763703452) (lf 69826975227999))) (node (node (node (lf 368657) (lf 10200743941) (lf 368657) (lf 368657)) (lf 129205167022243) (lf 56630687883331) (lf 57731273498665)) (node (node (lf 117110136316053) (lf 11275477032) (lf 117110136316053) (lf 117110136316053)) (lf 33538930286629) (lf 14966972619) (lf 7449960551)) (node (node (lf 120409073868947) (lf 138550545711156) (lf 120409073868947) (lf 120409073868947)) (lf 136901614280873) (lf 8120901717) (lf 8523800679)) (node (node (lf 55528894308389) (lf 139653681234026) (lf 55528894308389) (lf 55528894308389)) (lf 17114325175) (lf 122610245099679) (lf 140203706269886))) (node (node (node (lf 385055) (lf 14630469637) (lf 385055) (lf 385055)) (lf 12685025453) (lf 3837319128084159971396) (lf 66527500509225)) (node (node (lf 87421443301523) (lf 1187940) (lf 87421443301523) (lf 87421443301523)) (lf 846777897163571348) (lf 5704933443) (lf 140203773452463)) (node (node (lf 12684861589) (lf 119859250413626) (lf 12684861589) (lf 12684861589)) (lf 105015911276715) (lf 136354006204568) (lf 136904835801273)) (node (lf 127004935774371) (lf 17248542897) (lf 51683221176352) (lf 3178765)))) (node (node (node (node (lf 1335431) (lf 3277089) (lf 1335431) (lf 1335431)) (lf 3837174995301750308872) (lf 13624729795) (lf 4280131071041755430980)) (node (node (lf 1712273) (lf 12080021511) (lf 1712273) (lf 1712273)) (lf 12819226791) (lf 5167996997) (lf 1071986469458690218)) (node (node (lf 3246879176145877762056) (lf 126454038577176) (lf 3246879176145877762056) (lf 3246879176145877762056)) (lf 855785096552431766) (lf 1761367) (lf 958515)) (node (node (lf 8191210140627843104918) (lf 128657088397396) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 16980091067) (lf 6241820701) (lf 4612235521360850026556))) (node (node (node (lf 188423) (lf 3309923) (lf 188423) (lf 188423)) (lf 8560118009301034123400) (lf 117111747289283) (lf 128108608413863)) (node (node (lf 29139004497941) (lf 15436144742) (lf 29139004497941) (lf 29139004497941)) (lf 3959873587) (lf 1695823) (lf 8389501005)) (node (node (lf 7969822190145161560200) (lf 138549740404776) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 101717107974297) (lf 1777753) (lf 8121131093)) (node (node (lf 11476983971) (lf 139652607492186) (lf 11476983971) (lf 11476983971)) (lf 34638576148511) (lf 6376087639) (lf 572024230804963390))) (node (node (node (lf 1417361) (lf 12080021509) (lf 1417361) (lf 1417361)) (lf 1053944578930204834) (lf 98531217821735768159698950) (lf 66527500755017)) (node (node (lf 7822230218758660702340) (lf 12215001142) (lf 7822230218758660702340) (lf 7822230218758660702340)) (lf 4279914871868140961828) (lf 16040845519) (lf 7449927759)) (node (node (lf 981886983952621714) (lf 116560447045686) (lf 981886983952621714) (lf 981886983952621714)) (lf 16711622809) (lf 66526426865689) (lf 7986798647)) (node (lf 99517413499043) (lf 105015911309471) (lf 140202699579551) (lf 17249050873))) (node (node (node (lf 1695889) (lf 15435874309) (lf 1695889) (lf 1695889)) (lf 15906349229) (lf 3837319128084159954952) (lf 15638249640)) (node (node (lf 118208171548823) (lf 15704662122) (lf 118208171548823) (lf 118208171548823)) (lf 1499191) (lf 5839151123) (lf 1144045712696787118)) (node (node (lf 1302559) (lf 136351925076026) (lf 1302559) (lf 1302559)) (lf 855787295844221098) (lf 121510733373595) (lf 136904768684216)) (node (lf 100617059360931) (lf 17248526513) (lf 6913040483) (lf 3293453)))) (node (node (node (node (lf 1597603) (lf 3309867) (lf 1597603) (lf 1597603)) (lf 128104984289447) (lf 1613893) (lf 4280131069392286416932)) (node (node (lf 5570224147) (lf 12483354682) (lf 5570224147) (lf 5570224147)) (lf 1450033) (lf 7315497029) (lf 1941613)) (node (node (lf 119307817394327) (lf 139648178307096) (lf 119307817394327) (lf 119307817394327)) (lf 31339772813337) (lf 4353827965996922093590) (lf 974899)) (node (node (lf 10625473221738958618640) (lf 119861129461846) (lf 10625473221738958618640) (lf 10625473221738958618640)) (lf 139100906021037) (lf 139103053766869) (lf 141304224522429))) (node (node (node (lf 1237127) (lf 3187075) (lf 1237127) (lf 1237127)) (lf 102816082665643) (lf 116561924366468) (lf 1071984270166999206)) (node (node (lf 86321931657363) (lf 16644104312) (lf 86321931657363) (lf 86321931657363)) (lf 12148170899) (lf 6375989319) (lf 110016824868412175078228012)) (node (node (lf 102815008792731) (lf 12080185396) (lf 102815008792731) (lf 102815008792731)) (lf 16711622839) (lf 48934106603545) (lf 8389566517)) (node (node (lf 15235113123) (lf 16912449636) (lf 15235113123) (lf 15235113123)) (lf 69823216672815) (lf 6376054815) (lf 141304358887647))) (node (node (node (lf 1679493) (lf 12482723845) (lf 1679493) (lf 1679493)) (lf 3288703013) (lf 127008023109831) (lf 7047258185)) (node (node (lf 30238247673875) (lf 1187912) (lf 30238247673875) (lf 30238247673875)) (lf 4279914871868140847124) (lf 5436448841) (lf 69826438324327)) (node (node (lf 6241394717) (lf 126456051843126) (lf 6241394717) (lf 6241394717)) (lf 4501284810151336230938) (lf 66526426767385) (lf 545000433883349048)) (node (lf 810742502000967812) (lf 140200551833775) (lf 1144036915530023070) (lf 3195139))) (node (node (node (lf 1433759) (lf 16643981317) (lf 1433759) (lf 1433759)) (lf 4228243499) (lf 129206509478091) (lf 59930565173291)) (node (node (lf 118209782210711) (lf 16912621692) (lf 118209782210711) (lf 118209782210711)) (lf 4353683833214512447510) (lf 3394597273064513765396) (lf 7449747505)) (node (node (lf 4228112407) (lf 14362001480) (lf 4228112407) (lf 4228112407)) (lf 855786745484361882) (lf 122060556427418) (lf 8389615707)) (node (lf 6715398561535624495238) (lf 855787295642878112) (lf 7181492323) (lf 3260687)))) (node (node (node (node (lf 172037) (lf 3350935) (lf 172037) (lf 172037)) (lf 128104984289445) (lf 55531042021443) (lf 4353927054535982596134)) (node (node (lf 10403111059) (lf 14228185172) (lf 10403111059) (lf 10403111059)) (lf 97318524526761) (lf 14832738507) (lf 7315742765)) (node (node (lf 119307280490633) (lf 11274879016) (lf 119307280490633) (lf 119307280490633)) (lf 66524279136281) (lf 122610110881943) (lf 811091)) (node (node (lf 725166411895472272) (lf 136353804124246) (lf 725166411895472272) (lf 725166411895472272)) (lf 16980091061) (lf 139103053717709) (lf 140754468700348))) (node (node (node (lf 79790579942186610048679940) (lf 1106053) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 129205167038635) (lf 56629748359235) (lf 1908841)) (node (node (lf 117108525670547) (lf 17046757502) (lf 117108525670547) (lf 117108525670547)) (lf 12550824099) (lf 14027448519) (lf 138554371817644)) (node (node (lf 120409073885339) (lf 12080414772) (lf 120409073885339) (lf 120409073885339)) (lf 12416622761) (lf 66526426882121) (lf 8523817079)) (node (node (lf 55528088969251) (lf 138553901154406) (lf 55528088969251) (lf 55528088969251)) (lf 12819325087) (lf 69825364418639) (lf 140754603065566))) (node (node (node (lf 918828892453732484) (lf 14227767301) (lf 918828892453732484) (lf 918828892453732484)) (lf 11611234469) (lf 1035945575865442438) (lf 57731139051561)) (node (node (lf 47832446984211) (lf 14362484822) (lf 47832446984211) (lf 47832446984211)) (lf 99517816152213) (lf 14027440272) (lf 131407411994799)) (node (node (lf 14832345243) (lf 139650191573046) (lf 14832345243) (lf 14832345243)) (lf 105016045559963) (lf 136903762026649) (lf 544999333566283832)) (node (lf 56628540137507) (lf 12819341473) (lf 6376103969) (lf 3350935))) (node (node (node (lf 1187857) (lf 17046683653) (lf 1187857) (lf 1187857)) (lf 7449600047) (lf 120410416439491) (lf 131407546245291)) (node (node (lf 7896026205551489900678) (lf 98966247473176) (lf 7896026205551489900678) (lf 7896026205551489900678)) (lf 101717107859607) (lf 121510599237829) (lf 495455339618631728)) (node (node (lf 12819112095) (lf 15704342600) (lf 12819112095) (lf 12819112095)) (lf 68723570860085) (lf 1810525) (lf 8523833403)) (node (lf 26940786663461) (lf 1153025970560958624) (lf 106993846205060452603936802) (lf 3277077))))))
set_option maxRecDepth 524288 in
private def p2474100 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x2b864318619108e0d242ae8af30ede2a3c5938619108e0d242ae80d5108220ec00d80c715c12b165478ac495e718644238af3163a21ea593c85f1647151442d4b1d8692157454e4af38e6621aa570c04302552a3e31f8669151d2b661d2879c950f1d0c2fb86490ebb111430e46198c3221dc570875d064a1cc45528021003e2a1a552c32515b51d7630c8877154a186443b875d10a603544278aa7078e21fc158832b061a2b8456c8327109607b44378af315bb1cfc3aa4ad98c3221dc3ae885301aa213c55383c710fe2b8425ac73f0eb112ce25984b48ebb186443b8ae1063e1d143ae866110b52a5615183f6951b0acc1c482e48ff319843af47df8e8a1d6237cc0690fbe1fe230ccae101aa2b7406e88530c322a3456c884f152a0c4c37c4a9590a62a5456ccac106622b2c1e38ad88c332b7406e885315c2035458e8b230c312c961bf835696470c4c010801f1646213c3e78acb10f6215c39b8b01855a2c02591cac107561f3456a887e963b2b8406a8add01ba214c58e83370ed618fc011801d15352c861d58ad4963b214c3e787cd066e21ec43f8acb0e9216d442b8b21163a213a590c02114db1cdc5364b1f8e4e1a3a58ec7cd10fe2a9c58bc3ab0f5d2b764318ae101aa2b7458b8b1d0ab2217c189876b0c7e2c7c42783210e7a212c55d8a8f90de2a3c4354b1f963a156442f8023003e13dc2bf858d161e21ea58ec3130ed92c5e58b85591637217c572c023003e2b9258bc31300460074294876f087218fc235885a95bb218c5708b1715ba1564166c85f0046007c27b8021003e15fc2c6887b0f3e0de41cf82cc95bb2c5c575884f14fe214c1558adc9633102422d4b1790c62b84011801f162e156442f8ae58f9e2b9443d4b1790c62b8458ac0d500460074294843910b6136c2344b13872a1e82588c14706ed2c3e1cf879e961b1cfc3d74b0b8e8e2c2636687aa952b213c38e80210e122a52583c5b90f652a3e0118021151d2c163a1875496070f1c5534b0186fe0b5257fc6cd15fb17bc30e4ac38bde188230cc3130c32213c37cc3210df2212a53ccac310bd1be653c876a8c33008c010801d14ea07643b5863f14f2212c104885b10d611bc37c86138c261c2c30c4a798c7e008c00e8abb14f221ba565c3bb15952bee0f6863695f30ae41e8837095ef173457ac6e50f7d2bce327885a953f07b454f4af1851e01f2577c4390c392bb6198876c896b12d43d54aeb86861db2574c5ad0f552b76010801f0eda0d0c56e884e95cf0d0c5594ae58b1a13da557caaf109d2b8e15782f295c3154c42d4adf803e007408744fd8e8a2b4a25dc7af09761eb227bc4f70e1a13f2403c839100d2b76435873b05a52b6e398875895b321fc3bf885695af0ae41c7837095ab16d43a487ae95a71cac3ac4ad18da61eaa567c39f06560fea566c39506e10b36166884e95970ae41854ac98e861d62563c5bd0f5d2b16105884a9587008c00f84e309f52b06158833106152afe2e18abd890615f255dc66915730d343b54ab785520b4a55ac5590edd2ace2ac876c95630d0c3b54aaf8042007c556c2ab05a52aae1e089fe955316b42934aa785620cac1854aa58e5a21aa551c5c70a592a861d0805e953f0ac4196830c953b1f3c3b64a8d8f9a1f3c5464a9b90b62a6626d846e952f008454ac01f05a52a4e1a3876e952317142964a8f8bde1852546c87f0ee621ea545c2bd05760062408c83510212a263e7870f866e1daa16bc73d05a50b36166870f05ad2a1e38b82d2879f210441d83cf079a01f2542c7cb0f352a0e1568021003e0b4c39e873710be21ec2ac8a818f9e29fe19b876c94fb10e42884a7b8fea20a641a882894f3216c222846a94ef0e7c2004a7585620cc41864a738f9629c61cf879c94df1cc43ad4a6d855a0dfc1674a6b85560c541694a698e72109430a4a678bde1842532c39b00bd298e3c08a6189ca1c92523c49f148d297e2ac852694a313345284a5d8dce133403e4a5b848e1a5252cc72f0ea9295e0f386690c71295639f87ac94a717c4350867894a30a4c03e4a4f8c0a0062526c4a104c6017a525c4a10af529260ee861e948f12843cd4a4586c615da521c23706e529063028728947f038406f8a3d83be07844fbc9f7000928ee05384f8947302843944a3787aa173c3e34a35814e0b4a519c371031a15da518c1470aed28be21286570c1d28b606e82f4945707741794a2981ba1452513c4ab0d19289633f87b70f39288e3008728941700140e48a0a9443166c02f4a1f8732281250ec2bf0582006250dc68f0d2a09bc250805e94331fcc50bc04b0fb31f643f44a158d8e187a3e9c7d30009284e30384850d25284634a8a0f8c0e182400c4a0d800a282e02587d3106e1f9a504c6550c21281e3e487be940b1aec35c805e9407120c500c5c90ae527fe159838906e1279e39389e693fb1d2c1d887ac93f71d3430e49f988fe10524fbc0690fae20e43f949f58fe601a24f9c2af0e4927c6206840b0d1927be32487548ebf1d7c383875c93db079c31c49eb81e214a24f4c6490e821d5a4f3c1ed0c71279639686550ead278e0e682e893c3031c28549df8c9226324eec53b0aa225da4edc9d9136a19044de49d98caa19244d849d78a7626624eac9d50a8e14ec4c349d5932214c44cf49d38eaa2746396872f1315273e0a4800700bd) (q (ReplayFast.packedGroup 6 0x6dc3944be5884a13d25f1c379059d2f86350861097bf138c27a4bdd8d8a18725edc08d01120cec5a44bd98afe2ee25ebc6c90f552f562cb857297a72f3446b4bd191de07fc5e7c5f117952f3647781ff0be2195c5e5c6990c212f2636287be978f0cdc4674bb186760c32504c52f014e28244618bb111b61ce45e38b8b8aba2e2c46f4bc791e623bc0ff8a0911862ec446d85f111ae196c5344bb18a5e157c2ad88f311be235c39687430cb61d525d4c58d0f1128265d88a0917362ea25e2c3470ed52f0e39987889773138c27c4ba991de17c40ff88f70e6618425b4c08d01120c4c18f8b68941328243e58103175228245dc879f0a02159a5e0c4e30e492ee6028804f0f921b043ce4a0997522ee45048bb50f3d2efe0f9863c977b07cc31c4bb580a201345da4a0991de17c40ff810317522ec45dc806f00d6014402688450f3e140446d80cd0e72005404d84890afa176450488f316fa185a5ddc58109f12ee650487cf11e528263968bb103fe23bc2f88a08976f12242be4bb58a0216925d9c08d011218fc32e8231118d2d8e3968b6297631a644774ba991de1a645d44bad8c161ca25d4c37917522eb439d839f11952ebe244857a975b07fc47785f1173618425d5c6d70c392ea64778b8511ed2e8e2da87aa970b1ccc5c24b8b91ae138c5bfc42509f52a6601e8a9883ff2e2c47981ff069a0d0c46381c7119507fe5bf8b8b11e606ec47785f11746231c32c88ef171623cc0ff876b0f9a23ec34c86c9174b1bec100c4db11ad07fe47781bb0be22e2c4798b7f1746231c0e388cb151a234c3c1808d01161d8420083ff073e0eac47b86a111ae080436488fb078e233c1578ba505e607fc5cf4ba58a5e080c18d88c30abe236c2128a9884030eac5d28201119e0f1c3d688fa84030abc17982010df92e9e15782f4974b07fc37e4ba3811a0224113823103b218fc3348a1511d52dfe5c588f3037623bc046808b01122e6c5bf88cb038e231c1a682310ec219a41ff88eb0e8e1d3c47d83c7119d2dfe38385f106862e8c46f855d0ab22df45bf839f16a223da5d1c08d01161d443a488cf11f60f1c3e683fe97430cc415882e4973f136c3824b9d811a022419d82309737195c46b4b998e5a1d045cc4b8b8a5e2e2a5ccc6430ea92e5e32a875e972b023404481ed044d2e461d583b107fa0e3c4694b8d8dae187a5c5c1bb171a237c5c888c7038e19745c588cb0e7e1d1447d88cf160603c44618b93864e1d7a5c8c08d01122e443a0874511d6233c0f68333044d2e46396808d01121d5431f8231171f0c4c3ac4b8d8e5a023404487431716231c3aa863f16da08c25c5c72d171319743aa4b858eea2e125c3c4ed0fa52e16350878a970707743104b81856a0adc00c4b7f809a211417282ed056e03324f9c78313e52df62ac88d7084a236a5bdc72d0be21a6432a860e8faf20e43eb4a19943201a25bcc0dd0a2d2dde26d86fa96bb0234045831916b92dd605782d096e7160427a47e78fce012a5b8c3790f192dbe1bf878c96db0c4c5644b6b87820ff25b4c22f03da233a5b3c4e316cb02c427c4b638cb62d5a5b0c3ab06dd1f5619287588fa71f543e94b5f888a14425aec8cf078e0ffa5adc0b105a12d6634d8788945f28bc46b4b57884a183a5aac7170e0e2d4e05881c706420b4a5a8c6a10c1d2d3e205849d08690bfe0d382ff05d12d363b9878c9697028407c4b4983da08ba550c3a315412d1e1998308968b26d432b89809687291c2434b418f7e1f0c1e58a50967f129c21a4b3d967a247c32c897a967b199432b892696772664320899a96732ce4446891f00fa192c37289289673199444d807d0c9a1b944be4b37930a197c4dc4b3587461e7a599c79b0f3a0e845104b31864200f40874b2f934615644ca4b2d8afa15cc296809f0b3a0522510c59d14412cae1e387c296530e7c1734b278ab614a2591c1d904152c6e29f8b0496031df43d74af3854a08c2572c77f0f5d1f7e39887de95c314bc3af4ac583b218f255bc1f306192abe3a28756955b07641794a9b87622b52547c52d0c6318c43944a838a5e1d6253cc65d0ead215e33187568c330d243b543cf8c0218d2166c877059a0f3c1898023003a1dac3b6863f0a5e2a6a1e7c87715c20b3443b861906260354010801f079e1f3c43d8a7910a62b2c580885694f30c54547884a879f0c4c1e7483b8aba1dba30cc877059a0c4c42783cf0ec20c4c30c884701aa210441d801b151e216c021812b018e217c2a28ae4879f1864423876f0a5e157453c8862859b21dc166884f079e1cec43543cf90ee0f3c30c8847164e29e4541885315e60b344278021003e1dbc55b863f01aa008400e830d03b22b12541c2cd155d0f3e43b8619108e218c2ae8af3079e008c00e876f0c7e2a6a1e7cb2310ee2bcc166884f0042007c556886301aa21dc42f8a5f0c32211c2ae85290996214c010801f05a62a0c1548857079e0c2a579c619108e0b344278021003e0cf45568852859b186442382cd16362c542af8af2963b14bc3b64b1b859a2b8643587330f9e21ea166c619108e2b8458e8aeb0c32211c2af82cc95c32b8430c884706920354420883b00362ca453c876f151e010c09580c7163529e62af8a7896532b84593c53910b52c762978b1586921db2579c85f0e7221aa570cae110c61864423855d1629) (ReplayFast.packedGroup 6 0x1eb43668cd311d611545c04cc591be2a3c4798201009a01442d5855914be149407a8cc499a3283c2088bb6998b156461c804d108a22140378cc508aa293c5458728998b116c58c84110a16322c0654cc380da013c422888519a132c606082e6951f2a3c46f4c9f973223aa640c7290d1a1a3c24281b5193d2e5600a809f176d2a3e5da857f151e165c47b872b19622ed45478b9511ae19842cb88f70e5614bc6628c8111d62ed45ca8a8f11ae19842cb88f70e5614bc10086db0f8e0f1c6614c81976a2a3c5ca88d70cc2165c47b872b1901336e6698cd98ef61eb266bc68b06e93356345837699a71b3436488eb0c0223ba667c727176a01b40278845110a0eac66788fb0762234c1c7837106de051c668c1b7141e092a667c3ab040233363e587c2951f2a3c467874511b6327446b4ccb80d60134663c0a302912a3e46d8a8f11d627be3a089ee951f2ed4100806f00a2331c078852d08aa2a2c54787290afa18042444a8b908a22145454a8f81e23324547833506193326035804d05720af40a44cc7972a1d4c2b34b2d8a5a03d415c82bb165a121400c430380da01bc3948305060618f43e186ee998b2b7447d4cc3919e1d143aa4cbf802a115407c852c996f1b6c3df4c818a5e31563a08754989317bc619c6a916ad2e561008c55186623dc624852701e2230c5ca88eb0e821cac2aa8754972b3124100852701e2230c07a852518aa2114442845511ae00642ab8b950ebd2fd636286fa972b0c4c5fa83271196231c0e68b94970321144428b810e5131264678745186623dc3958c550eae01340288c490b5531fe1a583f6986731545da82010b2e236c60b873f18fe23ea5dac04d00a216944738bb511e61cb432a8c3311be1d0c29d8754986732dc2bf820111c6239c5da88f3186623ec32a8c8111ae32f62a8875e978f15443aa4bb5996e2ed41008cbd178e23ec3df87c30eda1b146618697197d330e3b48cc18c7e2e9265fc3dd0f392f1e65b8cbd176a32fa5c8c08d01160eac5c88bc707fd32fe47185b10efa1db419b88cf0e961ebc5c8c08d01162e4265ec7cf196d32ee320874715fd32e629c8c0a960316c45804cb7809a01442d44cb59822232a659cc4917ea233a658cc6911dd32be36287ac995b0eac1844cab8aae1d7a654c7471929323629c8c8c994f14e4652c4451947136c2334ca185661ca264fca1d04913276330854b14b1326e3be8c9499330adc3944c978efa1eaa64ac5b10f55324e39c8be499231d34222864115f929de046808b068629da647c5f10c212fde1898b5d17ee232a3fac7f500d132163308754986b0eac3da4bb58a5e238c0458089009a01442d285a9176a30d464281250abe0c4c46b87f911e53216297857f190a23cc2ac88d711be32362d78c0a98ff1d1463f4c85991a23ec10087530a5e235c6428564991b15fc619c5b1186531ee2758514986b31ec47d85b101aa14bc61a88df09d61d2428a4c358afe156461a4c8b85621ca2644c6d70f55321e1d887ae98f714bc1008c7b0ab2235c4798c8599021fe2641c72d0c2132066248c7f98fa233a5b4c32716d2231a63dc06b110a237c27585af18f631fc3a1874d11e623ac2af87c901f61f0c3df80a105fa1ca4312876a98ff237c06a852f0a2931f63e58b2a98f7237c2d784eb01aa14bc46787510a2931e63a88c7789d616bc28a4c7580d6221406380c101f131ce00a8147176d31c634d8c6f8eea2f0a636c1b50e5131ae3958c698eea2d62633c5470eb131962428a1306da15f2608c08b01120d242af8c46840330442d6857f0401318e2758a28840308042f14c119822237c29c88d698c31ddc3c44c5f8f9a023404583c718bb0cdc1ff4c5b9186031c1a0812e96df1de45b74c598a7e235a62bc1c70415315633088d698a71aa43c44c2980d62214089809901f130466148c1111ee15fc629873311cd314e47d88f70ee631463c48c4f8d52239a626c6f10d19312e15983709893022c044831306320c7c46588c30ab6311e063812e988b1ccc5e74c438776234a620c3610e5130fe39b878c987b154c6054c3b866e1dba61cc08b011203c461bc33d02593046608806f00d6165c2eb4c29809a01442e285a9182216b42bf8c29186b23cc619cc2f11ad30c636385f70c3930be26d85510bc530a60378885009a21143e485590eda1da461488c706a20d1c19d8669185a14a458c845b0a1600540654c2d80d62214028884501f2005404c84310a1530a63e485590ed218fc3b6804d108a2bac46b84db069e230c2a9803d185130ae21c8bdc985311bc23684170872142c29480990195309e36287c0984b03041754c2381e22c9a610cbef0e51307e39d81c714cd3076208845a98371a1c1bb4c198aba2c5260bc54714b1304646d85ad0afe30425ebc77b17ad305636687470ef61eaa609c6970c1d29ee53d80689823303446b49ef8e5e151c4f74c0f81620b4a606c5451817136c2f14c098162301e2a68c05884a13da601c2ab0e49300639c81c7059d2ffe0e3861297fb17bc3924bfb81e20cd40964bf581160224189832517e92fe6300868c97ef0234045831314ed2fd646180f102592fce028804d0b552fc646b8b5f8e9a2d7a5f7c013002a182a5f6c1dd118d2fae3a684e316bd293e44288450c06293a5f4c1c705a528a63a88a2896cf14dc39e8b6697cf))) (q (q (ReplayFast.packedGroup 6 0x1e726b4c699131d359e04d815b01a135960d481d69ac706c40d7836e9ac30aac6afc31705ed35763bb8d5b8b0a1e226acc3790f15355e12f836e9aab1b143e343cf8d8a1b241e7898e9aa71d3c0ef85fb0c3d3546123836e9a9f0acc1b74d4d87120fea6a5c5ad0a49352620b86149a8f0c644f24d458b8a1f1a6a1c17b02b2067a69ec6a90f1534e619982b9061207b44c689750c96227c46d833315960ae418481d903da263469c899103d234f44ca8d2f1315350610b83fe9a7b1f3469e4d3986662b2c3a98d3913aa03c42aa89069a7f120420a4d3d8f821f0c267818b00f934ee27589889a730ccc69982b9061207b469bc98d1a6b192462a4d338e5a262a698c0d5061d1afe1bb836f02ba286a35ec6bd00ba1afa413c837104d34be2f787470d9a187a696c1ed061134ae695874b0ea2268a695c9510e92257a694c7430e8a2542693c9c10e92266a692c1f30621348e02d80590d8134862cb879f1a3f15dc2b9826f02ba291c02f45c1877217043d74bbd8c0a2ef268ec5a10b3e017a68dc3ed07c20c2268cc4db0d8e192c34d86fa9a2f0ba41728167019934561e280ed0615344e3a785f70e4934462f78b569a1f17dc30f446388c611842f14d0d884a1604685c73909e928ae157874f14552bc601c8af09a13009c015850a9a0f258c4b089671a0b1514681c4e517c93406058810e99ff0ab4155894a99fb1cf439d898a99f715642844cf987b2173c3e14cf7916e01f267ac1890a5933ce275872499e317bc2f889ba99df05742bd49f38ea227ca676c1c70c211fc641b87f099d70ab43924ce988161222673c44519cb16bc60e4ce3814e042a66dc02700561432668c3c10f8d333e3968754999301fc47988e70e5a0bf43a1853b0eaa330e32a88f297ef1d0c60b4bf180d2038c3fb883310092f4e15682ce976b1f2c5fb430387a20c4203fc30311d60bf45da807f0b2e080447386410bde236c3a68bf111f61f245e98cc90c392fc627185310b6a2fc260ec74d0a212fce3208c1c947f1f3c53b88ca90830aac51646858eea33422d9c7731745145e3b9878880ff080418188eb00fe2f4c36687cd11f501fe18188eb05fa235c222857f17e601fc475864b11ad01fe3a688830116022403f88410c46187438f85f911ae14e426d8cb91986145c2d988c301aa28fc342812c9993111446b4c518c82183a5f9c8f70afe2fcc38d870d18a12fce18188eb17e6235c32582fd088a136c2af88c30a5e1d342bf8cc388da145c08285ea97a71b1436687bf11f50c0e5da83030b2e0bf42bf88e711b61ce429884e317ca235a181cbd3060618045da82fd040215fc3948cc90c02143c442806f11ae116431a86db198623ea664c04f00a212142be8ccb0d863192661c5b51971320639a8c5298df0db43944bd391ce2f3447b86a9009e014436188d70c7e0c0c3008bb500da211444284db17ea32025e6c8d711ce0bf45da857f0b2e236c545c53909c6324a181cbb511de0c0c31f88e711ae17c434c8a8b0b2e236c5cac73916ad2a2e34c857f18de23da181c30315161da25c0c2b90e512a2e47782fd0f9a2a2a596c5b517ad2a3e39a878886070c0c47b88d711ce1ccc5e64a8b91f6283e2da86c90ef61d243d54303976a165c46d830311cd1a1619e88ce86071ce45e942fd976a08040358845110a237c54788f30d0a0bf42ae8a8b0a5a283c3948b4b060a2cb45c088eb0c721d841814b81976a1a142cb88db11be2a3c47982fd0aba283c394888504022a2c296806b16960ac4465873d108a2cb447785f711ce07fc46b8b7d0c8a1852507c8df04022a3c4798bb515160bf43428597172a08045da88df0d0a2a3c4798a8b0a5a2e0447587270bda035417e88d70aba230c2cb88db108a221450780f50132239c4678645199e1d3c53481bb1986232c155831705e9330e3428c2d873e0baa5cac52d170223ac2f688d711b6239c39c8b7d0c8a07fc30a4b8180de0144527860117292a2e46f8a8f11e610e417e88d70a5e136c4738b7d0cae119a535c77f13f90bf654788f30d0a2ed446f820100d6221403780510a4e0bf43e487c30f7e2e043b642fd976a237c1008a8f11e6149421c8527108a221447d8a6b01ea2a2c39485ed141e23bc52782fd11d61da43a386d70c7e187217ec845110a237c1008a8f11e62ed42938a6b01ea1a142928a8b0e52283c47788fb0f2e30b41d582fd0ede189c475874719b52a2e6648ce3151530b6035804d108a221403780510e4e330c616836f029129ae5da8a8f11e61a142cb8a6b11b5338e207857c998b136c2a28c1d884a119a535c8cf0f9e29dc3b688cb069e0d3439e88c3118e02c447381c714d52e0617e834f07ba03e45a5879d172a19ec39446858d0a2a3c47988df009a01442ac85aa8d0b331447b857f17e61a144658737170230745b788d299c31f343b64c1d976a080446f85270a4a02340458845110a287420784090afa142c1b1836918520fda5c0ccc50402237c2938bf30a4a22140378b8101d61ca45278c1c99a31a843c44c2d99a21ca25c0cc2d0a4d1a165da8bf3151e23cc10088df0a4e3314035888500de014460880f91696027c5c088fb0e522e542be868519bf1f343df4b818a4e027c467806f00a22e041d583b119be234a5c0c5251702233a66fcc7306ee1ca466ec68b0af92e063a588f70ee6) (ReplayFast.packedGroup 6 0x9ac0e94c49890a11f42b58ad78862141a45bc8b718c2259a531c94d05760af441c48bf890a105245dc68d04c61a5245bc58512cd22ce29e8a28915f1ce453148ab8e723442453c7351891228e2998bea913f1cac692401990ca006244bc861112d225642a8894912321f4448488d90f22232444c8811111221643a88849073217441c483790a220da41ac849106920ce4388832905f21b4417481f909a207a40ac8591029204e434881291370eec56b407d908a01f2401c845100500d60128034907f00a46b24043804a010a020c02500810076040802d003901f641f807c8023004403e400f801e01f2006c00d00f900664518018912f227c00c4895912a0062448c8bb0031223645b8018911322fc00c48859166006241cc89b003120de4488018906b222400c4833915e0062417c8ab0031207e4468018902b225c00c4813914e0062401c885003101ce039801880e301c400c403b8076006201cc039003100d601a801880eb01d400c4037806e0062002c81f000901a641980688fbb20cc3ee47db906a1f6a3fec83510051fee41a87fc8fcb20d43f247f7907220523f6c8390ff51fae41b88128bff20bc2ff40698fee01a2025c7eb00951f763f6804a800b1f7400247db8fb6001252dc60914b5298e2f88a629b3f1aa45e14d118c8a344251ec031147930860518c209893192c6244cbf802232fa5a0c03b168102be39b80ae87731d2c1dc45c18e961702697c7371af516ce3a485b285ff0aec17f4a9b8efe2a6a543c6c7150d349639f87569a2b19046974c1f857634925b7c3351a292d7639b8b6e959b0acc5664a5d8c8e307a52bc31316b91f7e18c87de889f00ec52e40e5805e03920cbc083032d02d600f80b4853b021414e40e3805e038a0f1c03103c5112e019844a889b00cc227442b80661132011c023085510a60118428885b008c216403f8c0a295a00ec01d007d294e3ba8a529acb097c6b24d9d8f9e35aa61cc343151929de3e78a7697b7157461c4b1980762c625a5c66917b52cfe0158b3e89bf00dc5a5408f811e137a22cc03b08b1117601d845c88bf00ec22f445b8076116a219c02b0865010e01a804289c3023c27044dd811e1372065c0270195033e01380ce819b009c06640d1804e0342153c08d054d010601a8040833f022c0cf4a518076294207cc03701f103ee01b80fa81ff00dc07f40fd806e03f20fbc03903ed040601b810081a7009c06941fb807207ea0fcc03903f110d60158434886300ac2184437805610da0ebc02903ad074e01481d283ab00a40ea4d438116350a6b3c0271acd33a624e8ce8969f00ac5a74d9b839a07441254d99857234b26cac7731641364e24185729adb19543aa4a1b87561eb2508c4570c790f3e1e78d6d14360eec4a783c1132a1d2c44f88db077a0efc03e8d93132628441d588db10c21eb466c877d131e262430086dd1b29365e0e8805e94231d2c46d88610d8a1b244c786011b2a26243be8a109b2b120c3468695140a0dac2ce857a9b27264450d83c1132a0eac3b98a5514360f044ca87730776253c3a5889f11b60ef41df807d0d8a1b246c943cf9ada0f3c55d4d93931e28461d5889f10c22b543d789870b6228426c8c5550ebd35b64c68975079e262c50d8d6d0c820f044ca8bdd8d9a2dda1e7c98b079e264432a8a1b1a660eec4a783c1132a1d2c5ee4d8b8906180436e868c879f286c1e089950f9e264c1dd894f0e961dcc6c58669113e236c1de83bf00fa0eac4ba87ad0d8a1b241e7898f0872131422b84cb0c02261c34a868d0a7216d41b5823f0d86144425584eb0af226226c7cad5130d362e6c5898a942326242418abf06d6051c5084d8b931a362c4c88a1b1a660eec4a783c1132a25d4321874b178d36363b98a549b17263450d83bb129e0f044ca874b07561f3c4c986cd1b131dcc3d64d8782ca16926bcc1d918811fce341857a8fd3155455246d98b7a2622353c15907f51a963b98d7b0db201a43f988390fd235e435386a5009536162aa87589437286c4ba86571315360e0c383709aff08fc1b747f18fe201a269cc2630495286e50d89911a6634e26bdc593070e1e326bcc78b0f120e1c1c28591009520b613f827d05e50ee61dc85bb0f5d02be057838705a11fbe025882d0fdd357e2de84eb0a2134e669c894f0e8a2f765e3897495ff16144c44a1d882e119a50dca1d14362ae250eca1b1a72253c6bc89870ea225d4334898b131a111450e8aff1329287622285ef0ea22f743e04a1b9a72253c6bc89870ea21f343e78995132616cc3e689951af2261c4ba8d39129e0d3436286cd0d9226344c786690c0218d431b81d903d6328449c8c41120e286c50e4c4185561d4406e8d5e9437236c430838d1882286a50ec60109b6227c46d8861143a1804229840f00fa1a340cd869707ee0a5c3824d7991b621844ba8d791afe0d346bd838f0f3a1e7c1fc83fb04d212ac0b2805e9b0315743b64d7f9af225d43e78d7b9af6264a6bec5b117ad35ee26d898b0d521bea6bccd790d8a1f044ca86cd157626326bcc6c5113e21843e689950d9a1b244c6898f0cd2180431a8455143b28743944d778ee61e2a6bac5ef13151f5e3eb80049ae716b42964d718b0a31a23ecc29d00961f6440d4b1f963e0dba412c835104935be05382d0904720e44114d6d8d2e1aa44c98d6b871e)) (q (ReplayFast.packedGroup 6 0x1b841e5802391c60044006800f1025001601189d5000a26d44938e49127d00164ea8005124224e4248ce4913210016002899f1246392449d4005800a24647268944800b0014203c925059b39244d54005855a138c3928005059a1efa002ce490009008e011852f1cea209c4c34023896a262c49f8999134a138c15685110e4a16042f188a910d6101c25884f909ea02b42308491004512d625a8989130e24e44c984eb055a281c39285ef0be2263436d898e896b12d4279c99709ca39ba25ac3ab09c612d443388a511c2249449e89ad038e0ab40edca071cba13cc27a83c7083e076c4a94e5d8bde17c44d386db135112d625a858109c6185e27a8425126d0b362f785f112521b6c49541db862a0bcc0ed82cc89e715fc3cd879f0d2e0de430b84f305a9341e7228e6d0bf6341c3d78e5c9cdb39144b98e470f5d341e72285fb1a0e1ebc4ca4d078bf6391468387af1345341e2fd8d070f5e26ba683cd070f5e26e2683c531096a1ebc4a444b58ea60012082c4b50f8604144b4896312ce16046834105820a39c47398e6d1cef26543a489869cdb39b473ac5310a8a25da739c9af0e92265a738c9b90e922662736c7151cda39be2c084f5084a25da736c7150e92160427a8e59884a26126c3c33d0ed504162fd8e45020a252449e8939127614c427285811192223c28a85e50f5e37dc0b883b31cda24ca2fdc77f0f0a26ba082ce45020a26544c389930bf614bc413c53d1cd2241a410c79b0f3e0e8c50245fb931213ac43088db0a2214546fb843901aa361c4a741059c8a396449389b9133204144d240238046208441387d30bf610aa5f8c3b317e11ff63fe87f4820b14c4275858111ca22a428a85e50f5e37dc06a819102e20ecc4aa8e57066e0ffc19081050ed60c3c14b863f1ccb07641064e599c8a399472c8931124614c42c0888b118a139428a85e50f5e37dc0b883b3123639b672b83370206158c3b64e6b857607e272cce590a5e14c42a489091cd30d3c3b64e599c8a1d4c0028e589b0f0cdc185872705760af46d68e6315421e7c6c383fa9cc7291c20a84a9094e1e6a166c2ad05a62f4c05980ad06f20dec3ed879f009615fc731400589ca160428885150bc60b3425884e51cd217d42f985ef006613d45dc8425015a0012734c4e519d5399e0cb87dd101d00162158005105539660e389a311ba22842c08df70f5e25441da83b3066e3962732ce45135e22944708925132e14c42718e65064225e428887af08820ed41d98069101e136c60685e90b1e065a732c4e3038e14c428a8df70f5603544a983370ed60c3c31f81d9040e0a5c1ff81910dee17a2731c42709e912d63e184b49cc324f42d7893a9cb726242d78986896b27547228e5d1c8e12d44c8892d136a26ac4cf894512de0ab40e388f1116a388472d8313066a303c48944b59cba1cfc72289d5171e12d272fc8871182395c4854e5d9396268c7138bf7132912d64ea8e47096a264449688b511e226d44d5896f133e251472dc7490b02071c3d783b50766396672a83211caf13942c085e30bca12cc034880f032e054e0a984f89cab17940c883fb1ca30de45e944b5896a39444938e538e7e35b2728c73f064624e4727c93f1c9b197460b4e4b9c960c7419189329c97246418c891a9c930c8c3ac4e478efe1df44b34e459c8a16c42da89969c8b268c2d789ae9c8708e43484e418a1610242944e3f8b0a26aa71ec5cd0b9e004235fc2470d7d38ee3ac875713ae197429d89229c7321dc45a88f1122617942f18195032638de26c84d5143138d6064839d05cd38ce06e85189c63385448b4e2f92b21a844aa4e2d8aa2247a715c7550e7e1d144af4e298b0a26ba713c9b90cba24c2712c181033d388e0f8863c9c43256c4b78df71395387e03d84c71c3b1a5445d82489c371de43ba896c9c33132c26384149c2f00ec01b85289c2b240c709cdf7120138464b68df712b1383e260808e9c1b15045144e0b8eee1dd44d44b8d8bee1d1c5c64e098b0a26a26ffcdff1c0f271c35089b89c0b37dc701cbd712b138060c381489bff271c6fc89b89bfb28244734b5199e22d426fdc885105e37e62f8860e9bef1d2c6434df58aa637ce26d803d08d92e0e4dc89311382257c2f7874f170537c626786f11bdf01dc2ec4ded8052009c17445d58c120ad439445d18baa01e42e84deb80ea01c42ec4de98ef21dcc4b94de78c0e1ca26f2c18b01f5378e6f185510aaa24126f1c9130aa626026d8cdbd1b6137860c581009bbf180c31a4ddd8cb2198c4da4ddb856a1ca40d682e49bb30b9c17682b503a5010e04480429baf142c28484a70b520594021812e9bab0abc0ed82f69ba71a6c35489b29ba321e4479805e9b9f03142844dcd800e00241614dcb8aaa24326e0cdb51b821aa46e4c5851349371e48580dd12a522de6df8dc1116d37166b285a90a0d359628581690a0d080610085951ac9370e07a830a9b8336d43c5837f0b0a24f26dfc7770ef2259a6dec53b0aaa24226ddc53b003136e62c288129b6f102c2178da29a23004c15b8d109b6b1de45ae87890d5224fa6d9c6730c6d36c64cf853d122536be49d853b128936b6161803700720c3a6d5c57b1b4636a602d81489b4f00a401382ec9b4b00ec01c863c9b471a3445d86c29b43071c5364d658ad6166445d805e9a230304630c2e905ce) (ReplayFast.packedGroup 6 0xf42374e1188aa1592690c7570cce260a0bbc177126226544e5859706461e7c1bc8e83137105de0bb89911d5624820bbc1771a420c8c71d89b5038e37745e74d2182ee165c3cf879b06f2336c70885ad1a423a0c4734e1182ee165c3cf83791d06165c66d8e109d07071c5e94cef87462a8452384a90af633bc28641778b2e336c4638d1f0b5a05da718c2d10eb2029c297850888c700142318993125e273471885ad0b6a26842ac8a5f01aa1db474182ad066e39e44ae4e31936e264c4978e311d070c54190895d1cba2452718c92f132638c44d08a9b12ba29ec48a8337130600f4741863f15aa0eac0e38e5107f20a5c107446386a6118c47d86171329118e2318eb112413ace19b83f89a3f1e7c68f879a9d63262c43088db038e19645e7898f020b20842cd859d0209341e502879c88c70ab41a985970f3e185c2318d069d5b131c6744d0791be2e4456a46178b2e1e7c3cd826f19b6348430b816700be291c2bd8cef8136380230bc26f0b2e336c28684a90862017c2058cee88c70de42ac8cfb0eda029c18982d0800b118c00289391232185c72789448c2f24e46838939127a185c49f4d078a5e15243b6834f11fd185e2c084e50c2d2d4e3648a6a800b118c0028b53126226544d78d071d5e272a683c9950b0213945b28e53122d2d4e23180051a0e3ab45a9458b8b1e162c50b4ead9a0e0c8c6338eac9d5f0c8c6334ead9a0e3aae19187571d53199c4ba4d81857a1ca25a9c5fb16a6264c4d689c90b6237dc734895d122a35f619b8d8096a735f42d8898913562d4c4d24ea78d9a29aa74ec2ad1d392d4e2d882ad16a6394c4854e9d8642303a6bec2ad0bf637dc6be89891356254c19b876d0aba242c5a989a49cbf02c45f44d7d8bf61ebc1d983b507560d4c6be899110f222d44788e211cd2244c078833506160c3c15d82bd007239542978e569cab14a4293845508a2175c03b81f89afb17ec3d783b3076a39547348d7d0a5e157472f4e698b0213945b24e559bee236c430894f066e1db4297855d120e0c845eb898f104215fc4c587af0756071c72a4e6389ce13a43e94e538aba39a2709c65f14d135f63b68a7f069e384a683c9211a0e24b449385471ca5341e49289210b021394683876d069e23f45b2c54916c9341e297855d09f202c447e4a358b5a035452f4463946a118c42888cb128e24f46be81db128521a62a8893688c728d40028e631a0e118c43489b711ce21b40ed89b290d30c8c53c446388c616c443488e3135a076c4d444638bf63a9c71d85fb0ab21db43d7833708c520a62a9803d0fea11b4237882908061132683ce631a0e24ba731ca351cc635f44924e63946a00142fd8e63135a26dc2d88e9d0c7e197475189c89d3b3a74753c9c91c6315643b683371c61398e7138e630b6226944d58ea30c7e25e434c8ea589b61b2437d4e639c4e398c31f8ea3136a197c4c04ea38ab21da2731ce631d43071c5e74e9f91d222b450c4e279d3a1974333897a946b00144a489cd126226e471389cb09e615643b4863f0eda0c4c0e382ad0be2185420b8a350a15389e4988e271d3b0c8c3ab4e9b8ab63a6607885269d2f065c2f54e958646261433387569d27160c748c4d70bc53a3e078830a9d1b16c45844e8b83ba2e32744c57f0bc53a1e19b894c9d0b136c4bf4e839bee1c3c4ae4e81981a25da73fc4e30a2139f6298853912e939ee2c08c0c9cf30ec417a4e75899a1162739c97f10ba235c0ed417783b62f5c49540059c8a17441a9800502ee26dc73189b89cdb0a643814e6390da384647381db17132f5c4d941778ba20d4c00281771712251c4e48e11125d2e265c4899f1246384449d4b899cc624644a28daf1711398e2fd8e631cda249470889aa9cdf0ed41d98a189cdb0ab46794e638be2398c683c8c7109a341a731c5f11c2238ee43c88f303b6270a708c3231c7505de722817710ca268c4d088df03b62f5c4ce417782ee26bc43488e3135a076c5eb89a882ef38440bb4e319bee2572708c52f0a7a29fc2fd835314f638c20bbc5fb02ee0eac70883ab1cc62b544a44e6389d60ab439285f1164213ca72ec55f067a1db20bbc1771292251c465885103b62f5c4a14e4d81aa0c2a0bbc4eb0bf60ab40bb892f0e4a213446385f11a0f076c49541778bf605dc15684eb0e4a341c708cad51399341e2f88ad509e529ee2af8e6882ef0ab427585fb0e4a071c0bb89cd0762257419b876d0ed6157c31f8983122a136c190803d041e17a414b882783220ffa258c4db08d9118e1d8882712b105de2f885f30bde13ac2fd85110a2a05dc25a8463096213ce44088fb03b6271a258ccb909e5118e27585150a2217c42fd857f08c612c41a983b11c22209e42a88cf03b513ce01983b30f5612e453d842a896b021c04185e888c715fc21c85f108c612c644088fb1042271a231c5ef0bda1eac362846310e223ac0ed8cf088c7035460f8b91066e0c2c15e8cdb0f3e36947318aa0880f17c439241db904216842cf8105940a2a843ce4005820a0eac683800512d2259c4b285af12c614c427285810a2225842318d0a800b001472d82cd03b6275473084070b5e267c7248922859b26642d789a483b7398473a84f3055a0eac27185af10ce22944708925135a071c0ed4005800a1e143c18989124a24f44d68997135214c41668a070526)))) (q (q (ReplayFast.packedGroup 6 0xab405786fd17a62a5c1d983b516ba16440498359152e02bc2c887e70fe216e43f581bd08d208d204ac56901291ffe2ac855f121112ce2dc8ccb0966164473385e8812b0dfc5e981bd055a0b4437e8a9707660ed45ae8d2f0f16164404987e70fba1fac3ff80b5012a1c941ac86778cee08d2771c89d14f6221a770c94f120e3b544c3462381e204aa2ffc3350c4510ee1d983b5055a0dfc5ae8d2f0afe164476e8a9717a61bf41688da1037a1fbc3ee80a70ffe10ec29785db113e155405a8003012a1c9400085fe913f14244c845ff913e19442ff84698d4a1eaa21dcedd055a2a5c37e87dd0ffe0dfc16880a7142e0ecc1da8ad3132222d44fa85b90a12143420b898109a63b7c054803d1db210ec2344edf932202d448980950122156c28a899e9dbb23c45698edb8aa2235276ccbd30dfa06f45064093855a1bf416887dd0126202409a4ed78f5a0ab41bf827906a93b562ae8e9889cf06f427344e989d202b427c4ebd99de001274ec5ad0b6a248c078830b0a5a0aec15e881f123e115432789288c4721e41d585ad0b6a1ea44cf80f106160c3c29682bb057a36b40ec8439130211544de86530c4533be2c68b5c999716e466542078fe2081c4fa40e58a8e2b4a002c353000a03944a488511196251c74e89390b2e1e6c3cf8cef1a3d3a764a38e4f128a3a743bf8ebc9da71b344a04ecd8d92250a765c6c514d53af64658851020a250c36487ac9d3b1dfc465885107560ec44998337020a1db44a186c90f5621444658b330b5a16d475e8d1e9c9f393c48c4c67884a11aa103c7e7083a1f5a0bbc5f50be61f5a072c17701ca24bc4e6820718ce2452273c4e709d21f5a633cc671d393b0e21084f697e3152455242c9835e0922103c92f040e0c4c18a832313920b24081877f11ea22e41568e530eda268429785b509c6260c4db81c705aa02b4288851508822b545bfc3b517e10b2649782070646272418982c91ca61db44d0852f09c6260c5bf89b6840f24bc1038c67838e26da103cbd3125e319c10389c895530bd43d780d51551081e1bc877f1ca626842da87af069e0eac1d883f907f6257414b8a7f0e1e045c31f830f03b2081a072c177000a03943bf8783138e23ec440810481cb03947614ec989c6268a761c93111f6220459a8b3313721a5c50281c7167a323c4e342cb85760af444440e58596039413e892c89e716d4403427d924e151c278865513a50396072831305960c54191832109e6256c48989b5038e09f43d74e518bba07cc29685c31a4109f64da85ad0b6a267c078852d0a4e10e4297827d130117760f984571a4109f632f842504fa177423344f3875613cc72887aa9d7f201c4cf4e5191e621e459a8b33140a374636489c289e723cc43c85ad1a3e3b0c59940e5859613cc63380e4905b0204042820e81cb03941d583b507620ecc4168e510f561b4c41688f1116a1fc46e8895a9ca3256c47888b50b721fc46e8c8f111e621e443b82ad08c61bf45e982d30fce0de4058848d12260cd41fd83f9033a37441348b3281cb039426bc5451301039641687af0f5a2b542d685b90b76039213ec4250cbe13d438f8a6881cb267c4da88f1116a21dc15684630dfa0b4c05680b1122603944ad80f10a5a10e44c084250cbe119c26b8a1713ea09d413e8206905b071c63389b4883b139c20e84f48ffb0ab416880ad116a23c4072c2f5105a1ff40724ccb8966178a279cc6712590b2e2798ccb062a0c847288ec90b6a2f6c75c8eb305963afc5994ec99d9a13cc728832105963b2c75f8ec89d971e743cd83a10afe288442e8eb910da138c2a28be485970c840e382cb1d923acc3cd853117b1394619083151ca21eac2da8bdb1d66071c75f4ec38f32288413483f897b7233c4618bdb11bd3afe34b8b35167a184c30884250be22174502897e9d6f267472989109ca31e743cd83a100fe28840038009001621247298ba30031332e27983531d7e3b2c76185ad0b6a3b4c728807f19a615dc66587289ca30ab41a98e511d6e21947298c0f10913ade59a8c0f140a1b14364899d0b3628845028eb712213b4e1568eba9d873b0c766cb910f5d3b0e7618e519ca21e7a761cecd0f5e0eac6fb857f0f323b0c29884e316ca3b041fd8ed183221792761c7af075637dc7614ecf8c021a3a766ce510f393b2e0e38ec90f3a1e6c1d0807f10da2882764c86d11ce2cd45028ec78d9226ca75fc7ab0b6a3afc3d68a6b07562e441568ec31d753b162f8899c9d870ab45e982d306f202c43cf8ec107f209a4510886510aa35f44244ec1869e0cdc4804ebf8f5616d427982ad038e1eb453583ab1722255419b876d1d763af43cf837916b63aca75ecb350f320fec1fc8269054e288403b88650aba067a59ac59d16693aee3ce879b06f20e8403f82d1144202c475cc8651ca62122759c90d1ca6266237ec37b03862f4a14cc6fd0df60a6471b44f389e63aca75bc55d0a4e149407780eb029215f4262840f0912385c5028eb58c1208f43474eb3918e213475a85ad1a3e28842cd8aa10f3a09a43d68a6b07563acc48d4eb58f5613ce42688c70d9213ca403c4e30a2913ce082892a88c70ab41be80b305a105de0bb877f0f062734279899482ef00142318177100d3ac60c083fc9a4300440068038900f24bc4e483231a411fde40387f7046a0d6404981349d07) (q (ReplayFast.packedGroup 6 0x11545514067900216b43bf82030bfe1eb40338205810e020c2f542038a5e151c4ea8e991225019e2da85ad055a3924489899f01e214b421c898100ce0df4059846305aa081410184b080cf16e42dd8e49116a260436a84db0fe2019a2ffc35310d239242ff891290d3151c26b406790163a5a002c353000a37a40338dc089671b547364095876a0ecc4fa406780ce00141a98de9129212cc49c80951192223c4278db50afe16442c988691bee1ebc49983ab076a0ecc72e83370eda24fc2ac8d3d06f20e041fd8a171a8627d42bb84af03021762434c57f0b5a16d42ef85db1276156452f8cfb0eda035405383130226042447f47dd855e39e204ac067128a00141a98de91292246404a83271639038e4348944812b23fc4a284b312722324447884f10a202542bf85910b261f746fb87af0f5624cc1d583b507660cd47338daf1276038c50b8ccb87022bfe358878a8fbb16b42da85db12763a6c249ce4b0eb1025647f8945096624e4464888f1196213c428878d0f120de41c083830fba37dc3d7893307560ed41d98335092636bc078809505760c2a3eec8ff0b5a16d449d8e9b1c9621a43ac44b39c9e251425987dd0f5d205e465800d0022003c41b47dd8b7216ec2c687890f1a0e0c1c088c9111e213c3578a1713ea19de36a87ac89670ec4499833707660ed41d5858d1192223c427878d0f120de41c0838307f6064425985490d5e285c4fa85b90bc912ce2c688ff1ca624ec2da85310bc9124e66587f10966202c2498e96812b03c419a83fb07f20c3c0cd82831ca207e2033c00500ce02547148b5c826b14ec4d1409580ce00140ba813506420c540338005012a19dc04989531cba242a33bc13506460014033823486ab03c4187830b05760af472a8dac84ef163457f42359c7e2d7209ac067000a04d40bac093124904d60338353000a37a409a809311c222944338eaa826b025409a80930762229447089531cba08d44854135812a024c4d58b5d0afe0ab41bf8e30812b33bc4c480938b0a2d72033cebd012a24c44ca8067062a0c8c190895f1396397448b40679d7a02544988569000a05d44ca813513960dfc15682d1014e0d4c6f48d2f11f222f443f8b5d0f1615fc2c88cfb0a12268c2af891701523b6427686fd0fde205c5e981bd055a0d5c1aa809300ce19da0bacebd012a00144ca8931026a272c2b4837f06a637a45ae8d2f0f1616442bf88f9117a21fc1568bd30dfa0b440de87ef014e205c67d85091346157c48b80a91db213b413b835902ea024a13bc2770cef19dc392413596ba15fc1bf8995055a38c204acebd000a0d4c6f48095026a24843ee8d8f0f5d3b76007881e9b1f0c4c2da89231ade2acc4964d6f9c960c9476f88fc8fbb1ebc2da8923055a0dfc5ae857f0bb61d644968d6f19f504d61a98de91b1e04d4189831506460c843ee87ae952f23cc43c8e9b1cce171c2e183c319ed2026007888c8fbb16d423487ff0ed911a64ad8469122504d66c785691a5e1f7c3d78001855a16d40008a97026a233446e8559155104d669782ad1c5a00bc17a889280032d742ef85db0b6a16b477780010102237474d8a5f11820354086400196ba16ec1bf86fd0b2234bc1568e2d0fba0004404813506ad1f7e77a8edd0f5e2d7477285db10ee1f7c4294ef59dba1ebc5ae85ad0b6a176c2ef8ee51ddf2b7c4318e9b108d3b965ae85db1c5a1d6445a4d8f90023b5c19089071ca6363a76bc89d11b2217c755cd2f0f5e38b62dc85bb16ba164437e8a171dae27d2400ceab1321025675e8353000a37a41da83b107660254490891b1c5a24b419b876d0ab2248c697888b118a3b8c40089f49d2316447484801909623141bf8b5d0f1616444004ee38b6a2b42716c80d06260c9471683b107660ed41d586a59242246c47e8edf06fe2d743c585910d4a1eaa733c55b1dc91a9634b8d2f123623f476f888b109a212c46388c50d8a1a944958e671246038c400c6b1142d038e40089f50972025e28c8511012e038a76fc5ad0b6a3a6c4914b1d8aaa2b4a406ce2d15a5025675e8353000a37a404a83131dbe3bbc58e83b10642203453d8900901b3b8c53f855f0ffe20344824ef185aa3bc405a480d8b6a211c46083b3076a0dfc5ae8d2f0f1616443588a1710193bbe04a8321120e394c77789869de71aa45334ef1812213bc28a44b3942e12cc4fa4eef8b6a236442f8ee307660ed41bf8b5d1a5e1e2c2c886b1142e2b444fa4edf800a0d4c6f48ebd012a0c8419183131dbe14bc4c883b112b6244c43c83ab16ba15fc7728eed933e3bae29c89809dbf00141a98de91d7a025444fc3531bd20c8c19089910762256c489846907660ed4156837f16ba34bc2bf859106420c8c47888b510ee227c4c0880d0fda285c76f8ee983860b52406c80d13ea065c773c4d30bd1227e191899111e222d443b889f014e141c4c082d5082e08140e18203142e11bc26989f49dcb03c41858b27061e0aec15e8507081200e2733ce9b01e2171c2e1830b061e1c9c15d868f05123482234c5ad0b6a3a6c4cf4095876210ec234852f012a29fc4664095887611a429782ad06fe0b4405380950aa625d428487eb8afe2d72234c3b108d2236446683370eda156446e85b5096911a61d883ab0ad2025411a802f005a00c4449810d066e06441ff876b052e18fc106423586fe) (ReplayFast.packedGroup 6 0x25741d583551342260c29c81330385124e2d8887b11ea22e43bf87af0f561b4c04a89830926139e19084e70dfa285a249c5531d2512460c98a1886b3019c1ac84690efe0ab43d78ad50b5a268452f80d50922245474d895d062a0bd2248c77f15aa26842ac87af0b5a149421c89830aa600f426d866508d91236700857a88d300143e7806686b3019c1ac8004887716b42da843a88570ab41bd8ee886b30ec43bf835308560d642d685b50f9e257448a843b9daa2682215c3b10efe0d4c1ac85ad0b6a1f3c0ba89a10ab214943b784390c7e37d44c1437d99f609e42bb43598f561b141ac859500fe16642cb887d12ba017c5eb86cd138a26fc300872911760af415d848511210d663d586c50f9e25745eb86cd138a26fc3008729057a0aec4488255890a36ac11ac4910ae505d619b80e58f9e2572033c06701ca09540728067046a019c5ae80e5125a019c0ba83150642256c48983130afe2a5c4cf8eeb01ca019c4968175062a0c843bf84690f5e13c444f417582ea0956677899082eb095449640e580ce03941918175060b33bc490417581ca0c8c0338175064635bc19283191c960c4c5ae877f0f5e0ecc1da83ab09e223f4426857f1cce248c29d86a481cb019c406806701ca200403382558efe34bc278877f08761f7a119c9c30be226d20abc5390267136c65c81570bd1043e15d80918c121ca2033c06709e21dfc1a9810f0f5e1eac1d586c50b1e24b44e4887710f223cc45a88f11c422f5c36689c3137a18041828913066a12344d58355133e04cc77581c2800702d400180910856146a0e1c77f0f5e1eac36980950fda0ab412a837b03863bc2099c2ad02a20df40998a050d1e08cc1ac4255876a0ecc034880f04a91236300859704061bd439482bd0576124c6d2430586a61dfc71087ab0d9a26f45eb89c30c0221e449686c5091a1bd44d585830e520af415d83051b49160e19084e70dfa040c6d8877f0f5e22d447887ab0da6025443b83b3142e160c71c47d58cca3a0a37ac6010b2e1ca42b982bd057612146d2448d8c021bd42e88729057a0aec2468da48deb180439482bd057636942428695117609240fa8db28b1f00143e8877f021e1eac36287af075637dc03383531c4e246c5eb86cd125624a43f488fd066a163c74d89230a761d542ffc661123d163e426858f06aa17422c7c601109a231c2cb82030e520af415d881f0927387c24285d90923061c2bd430588aa14b4182863c891b1154339863486ab156c1aa435b832e01a4407435783ea18f214cc1ef061109e60ad809b0195043e033877f0b5a16c4087892d139226ac43c88f30b2e15cc2bb82790f5a1b244e1847d090a2a843d08a05086209f60ad850c84f316c44d588f1116a16e42dd83b10f52025423483210dfa0c842cb88f1116a23cc43c887709ce285c2468981154219943d086970531081e019802d09622262087c067021e15444c185510a5e16c42d682ad06a609e44928d6f040d09e62d6832312f20ab41a982078b2e336c28385090aee15cc053815b01360524205849d05a201e40358379091228143d0410f80ce39246b7875880cf1dfc033810f0f5e0ed41d98207118a222c492892d1242151c3ea8e56840f081c5ba8e6917e226aa103cb1d0efe1ebc1d983b51d5e26ac45a88f109ae395a087c5b1124a262475789aa80cf0014033810f040e24b449085470b1e2a943bf87ab118a1ebc1d983b511161b4c034880f0a8e065c52c86f50bd1081e1038b7506421dfc3d783b3076a1eac5f88877116a23c43698492840f081c58e4255832e38dc2f442078efe1eac3d783b3076a37dc1568eaf10ee22d4478895b122621a436986cd13ea26f42c5820706f6070c4cf84e305aa02b45bf410f8afe0ab42d685db021e24b449085770262095455288fc84ab222c42588c50b7216ec3bf827d0f5a0d6c1ab825504f2162c4fa427d876217fc48d410f8bb609f424883210bb6177c0588d670102043a6b3c3210b7216ec3bf8bf110ee22d46b387ad0daa124e24989f49acf2fc445a8877064216e404a84938dfa162a13ec5db0922176c13e84931c9223c23fec43908d9124e2da85b90b76124c43b88b512b60ec418a8a6b0ffa0dec2c586d513e9124e2ed8e4884fb176c2da85ad0afe39241a9887911e6244c4cf80f10ae615dc2968d67081e1314021845b01e20cd409283e90405081e479887906a60eac19a820280cf1dfc1a98067040e37dc710891b1d5e253a103c207125a24842a38492840f081c5ba83210b7216ec1568549016208145f88877116a256c53586d504fa27d2103c801040e021c04188f10a8e17aa103c5b50b7216ec7578877116a256c1d8831514d61ff41be837b0daa1fc471b880b032e135c2f5406780ce081c6c78b7506421dfc3d783b317e21bf42a481031c71081e1038d8f925a2fc44904207840e2dd63f4899089cf0ab41be8b74840f0c842dc85bb0efe0ab42a480b1040a139c3d68bf110ee22d436a84e90dfa118c16981bd040d139e05883210b720ab45f88877116a025413ecb6509ce0b4a033c067125a09f44904b7f96fe14522ffc3ab066a3a7460b406780ce17fc58ec9910646198c69245ff90d212d43bf87ab0f5e0eac17783531c9221e447988b512260cd436986cd137a13a45bf8ebf040703c4185830f183e0af40fa8dad1ca2))) (q (q (ReplayFast.packedGroup 6 0x1e7c45bc009000e0e7c1c782c2913f156468448838ea228b243ec6c713f507260e48c8e90f70d24434c0c705cd213e3a6884e874b0e941d3805e909f111432986209097185c2cb879f0f360e5c1cc84a900bd20ae09f857a9023037448b480f97c61e72406c37104c20dda405c50b132920166258375051634e2400c5ed09cf139c30747f78e763a8237cc611096f1c84167448f87a20dba214c48f085111860e08a0a88971d1c68a87ad03b232b2201c733070a1ad43c541798bde19043a386cd02f2187213dc331061105e63b986cd0e8e1eac25b846100661eb413d81790c8217bc354873308561be4415860f096e100c2da844a88c31b3432085ef0d521ccc37d84610c1d09ee13d8d148fdb2d0429247eb86822a323efc5cd0dca1f1a38ec7cd1ca51bf60c180f88deb180c30288848d5707b419d822c815f34bc38e80ae8d4b38d453245df8bee28522edc7271c39163e0078011006d162e29484cb1631160e2a68b3089cf105c28344d9810e020423788d489771b34215449784ce0a9a249c4090861124620784c508b1038e2a080e288d31dfc6fb8954889b1eac5eb86cd137510f634c86fa887700b40188c57115110ae04380850e05108641681c711c910665eb89c2876b17dc5d543b3884e1aac5ff40e3888a187438f8510800b00140ba89490efe2324447884f01c616ec2dc83b30cee0ed21d9c5b90b761dfc464888f109e0ecc1dac7f106b3332c18287e70b221abc3c443058b260e0c3c6429985760a62071c17512921dfc07187ae85f3136c2a98c3d1d2217a42c9849081c705d44a4877f0f5605d44a48005111e2324369877f109e332c6da85910b2639ba002c175000a251c3e780e285ab141c12ac40b0407127421840e382ea251407181751232198c3aa41e384f214320bac353000205d46f4837f1a7a26e20bac001000a27343e781748387136424b86fa837b139427a4175800224c474a89ca800710f400141338ab61422034c5970a11019e20b846a800305d400083050002019c0348132834312742bd41338efe222c46282ad0f5e2b5425d87ad0b5a16ec49186d50d921b342ac852514be1fd4495892908aa035440886010e52028440f81a10576078c17c891a80d3019c00081750762246c19b813311fa3b7c03441338002019c0ba8103026616b42d885b5124a070c49141338762246c19b806996ba0ec448d83ab0f0e1dfc1a9857f0b0a249442687ab17ae1b14366892b1252180439482bd057609546d6400182ea019c000806919de04cc57285b50b5a1dfc77083151dad04ce3bf837f055a1ebc04a832102661dfc697885f113a38b204ac32116b501a61d880690b5a16d404a8b5d0b1a3b8204ac133012a33bc44e413391b216342a48204812b2d742dc85910b1a217c16a40698efe34bc1bf8b5d0f1616442c6885f11b222743588ad11cdd000e27685108003019c0ba837f0f0e0ab400185ad0b62000472288e30ab201a4099890b1d36375c4a980a7062a0b42034c5b111c2229443385b90efe0c8469781bd1c5900062d8877f040601a404a8315000102565ae85b50b5a02541ac85b90b761dfc2c885930f5a0dfc3bf86d513ea1e2c35886a910d6285a034c5b50ffe16b41d88ec1012a01a45ae437d8c7e1dba04ac88711263a6c450406987620eac2da85930b5a0d642dc806901290d6646088cd1d362372101c5b10efe0c840008b5d0642040c2da85b90b5a15fc2c885db0bbe2b7c10182d506fa228216ac4e70129080e1be88dc83871fac1be400382ea000c0e180931149070e3bf87ab0da61ebc0ba8003037b1dfc1a98b5d1a5e22dc2c885850d62219c4708e6e82670d3c049890a8007019c0028175037a000a04bc0871c6d000e3bf83530f5e37dc3d583ab1d82000c019883d110600b444388930abe1b343b788ad0c7e080c44c88a109b614e423640038efe37dc76087af0756000c04b40699a1215fc2c8850900d2029c2158a16812f1ffc684837f16ba1e2c2bf86a9121a2554733899880d3214c4318e67108d000e3bf8df71d821ebc5eb87ab0da61b3436283b3076a000c297855f0ec22304488890f00d2180440286350872025a001c77f026634bc001413391aa14e425a40038ede18fc1d983b509e20dfc15680950fe21be43f6880b105604cc29c897b038e1aa416a86110e3e000a099c4f10266071c7784133826625ea0dec32102ea06f46d088a8837b05d42b483210efe1ebc3d58da117ae1b4c472832114da06f437e837f055a0b441d983b50efe34bc3fb809482eb019c00281750f9e24ba0bac067000a070c3e7899302ea26b42d888f511721dfc3d783b5076639a420c8e5682eb21ec47a88b902ea16ec2dc8359122a10ec4ae831514d61b5437e846313ea38dc2c5835b0bd610662a2898286b316d42dc85bb11ea22e43bf854906b21eb436a86cd0df220ac4c184db0cca00f420c43598a9216e443d88f5117202544c184db0cca0d620bac8f710f621f447a88b90efe0d4c3d78df70f560eac1da83b312ba05d436986cd00d226fc40789830a8a108448a8203026626820cbc0f10aba30da099c4db0bd204cc0cb44199d0611b420c844c8843199426d85490efe1eac369809506b3139c2108e8286ab17b439241c380ce0d6423489ad092624541a785b110f621f447a88b909e21dfc1a98df70f5e) (ReplayFast.packedGroup 6 0xba41f682ea9c7321540058009000e1fb417188b3111a1d1418c87311c6f1d5c718c65510d922ce1e5800b0012001c3e687c30b5a173c0c5818110ca363c45988349b4f19643fb4d8f804e00941a78124939f0d7401380291b1d0b8e42a87ed139e1c3438d83cb00ee01e40058009000e1f0c3e588911b4e20cc0fd82e310d9369e00580570db621d4244869b1b4d273e0058009000e172c2e789ce85c71c54386800b0012001c3e6888d1c5a21341718d47106d0b8e1ae8027004a00a419f82e307de089a3f6c7ed0dce002c37180090c160d743944e2d8e9e0c7442b4e27871e0dba6e6c35d004e00a46164dab86ba0c4c18c8daa9b830d7418983151b5737b44284d8f86860ba26b5c3c10f85273e40984eb10c91fb603e86e110ea0024372800b000e20cc26484cd099e215402a805300ae21b436089cf10f21f346b587c30fda0f040a44d6b8f9a002c00480070f860f0442c82af0f06344c399873b112229c442849cf80fa1b8443a800b0012001c43686990dca20cc02b80550d82215412584c9099e273c6d58dcd10aa002c00480071b82363c3ba8783112235ac40a4dc186ba002c00480071b8137361ae800b0012001c3e588910eea363c6e0c2af055620544288db987120dba6d5c72d00160024003871b0f861f2c4488da78f12002c00480070afe15cc6dc49cf80fa1b8402b80550dca002c004886d10ea001c41984c9099a133c42a884500a60f043dc8859139e0abc3c18d8f0fdb21140058009000e15f440984eb09ca006444b87ed0a5a156c07c4d8f8e5a344a1aecdc106b922de14382a686bb002c004800706ba223445b8895056220dc3988d8f0ebe36ac3aa48b780160024003835d111a1d1445b8dcc96831f2c5a04b078da62c1a505c361049122de1778a0b00160024003835d111a0c4c18c8851116e369a505c00b0012001c1ae888d1122282c40a82b3057220dc42a874506323732710c1eb1c3b0a8c14a4a0b8ef2282c0058009000e0d74446872b1b5e1e226fac6e700f936ae004800700160ac441b835d111a0c8c426832510920c4c39f87410e86220443880191b5607b4078830e9baf07a41e1830e9b9b002c004800706ba22344f2886c9b83002c004800706ba223401580270a5e151c28588969b6709143474daf80160024003857f0b1a336c44b4dab87820f1c6e64c8f831a061c1b94b318312049227bc45b0a590d7627b8851191e369c1bc82b310b20d7444f886100160024003839f11221cd43bc8b30991f13dc1a1885097e31d3c1794aa98e962aa227bc00b0012001c5f888910f9e13da1d9c1c7108620f400d83b3191e29a25f4cbe910d9363e0058009000e21b432b883889ef0d7427b87690016001c004855d106a1dac44f886110da0c4c0588d8f069a21326c7c2a905af071c16b44f789ee21b26b7c37905a1359e0ee880f8e9e187a27bc85d0c7e001c004800b17e222441ae889f10c21cf428784251d7202c44078321109a19a441985ef09ed203e42e835d113e2184212863f000e00240058bf111221cf44078669106617bc69e8835016213de2a6860f0d2e1e6c2bf84f69a7b1574656c3510ed9203e42e835d113e218431f80070012002c5f88891103e071c212873d05522ffc34b880e97e3002c004800710720d7444f886110da10945f8863f0016002400386a9195a19a45ff881e995b002c004800706ba227c4308cad10d934be3e085cf0b9a0f2403e4623804e00943114cad914e20ca5f8cbf110b9323e2f985f514192fc61ae889f10c22fc405888490aba30de1a7876e97e321b41ae889f10c210942c6854509ed2fa65f4881e975f1d445fe4b4d81621cf4168487d888a17dc43e4a978a6e28a21aec865000e00240058b4d11220d7454b8bab8afe32e442e4a978b5a16d444087c90f860f041e38dcd116e2a5a5a6c35d0afe21944368733169a16b42da888118a6002c00480070ef220545bfc3c116eb1f343e14b4d86ba15fc5a649fb888a27ea5adc6c50b652d3642e8cb910c9238e2228df286bb002c004800719b6218447188910b1a0d7415882b9106e2d7442c4b318b1a1e3258ec58d19010d7666d8861000e002400588e311221cd42c6835d0f9a22043b9878914171aa4436435d99b6218400380090016238c4488a0b06f20d74428858d0e6a0acc42c8adf8ef21e321aeccdb10c2001c004800b11c62244505837910aa219416282c306c60d7458e88810f862b7c2d6834f14ca20d258ec7350b1a2d3256fc85519b621844328027004a002c02b80070f861f042d68de1099e29944248125033601f42e986e3175d282e42a8865004e00940058009000e2a5c41b82c3141622041e087c30f8216b46f084cf14ca21241a7812507f2066c143807c952f0d0c6d34a0b90ca16d442a8009000e0b141618a6510920d3c505810102fa0efc1fd4a658a62138c5144a0b8b6a16342988027004a0d3c768812491c7282c3e788e29417336c3e78a7f0ac60cdc50582b919b62184004800700160ac441b873d10ca14c4271884500aa014c02b885d142a273c53285771026160454b4ad18dba176a54bcbe510d929962e885d9145b131c2bd4a15804e00940cd80ed0249282e66d87c9141631f419b83c714fe1f042678563142a03b408b807d050e0ffa50ac027004a0c3c0928291033601f2505c7c911c7)) (q (ReplayFast.packedGroup 6 0x24003844b112e1b5c446886d00fa2e64419407d8626002c00480070896225c36b888d005220dc191884d1c620c94424886d0e5a006c1ae8d2d078e01f236bc313001600240038029106e16fc41a8321109a0f9601288330c46227c4328009000e002c42e84450dae22441f2881309d6339236bc86d003605e46d7888119720f1c43a462390da002c00480070f9e1f344488179110116fe2af8d0888970c4c436801b06ba002c00480070dae21e401488370b7e220431188350642213401288331a2a1b340ec844b06121dfc1dd88148c4716fc44086d710f20c4c00d800b0012001c50a83ab077621643bf8ad500321574311407d9102006c1dd88590efe0024003800b106e01f40ba4a158626006c1ae830b01aa03c427988648b7f0c4c36b887900360d741e387cd061603546f68a1501e2219443a88070e9a21c42df87c09bdb006c189835d078e0c2418587cd0012001c0058029106e014c41a8321109a37b410b83ff1c7f05f40cf4e398b1a2f7a71bc7cf0ed537b61898c058f9a1daa43ac5ad0f8513ce3a484f280530d746f640258036009401486ab8cd21aaa36bc31310da006c0128029173221c436b884d03da08b431f8e3114b11b5e36b886d0036197452c873f18091b5e00d886d173221c4189835d001600240038d2d0616207c32e832714b221243a180f1003101f600d8a1506ba014c0058009000e0eac1e383bb078622040a4807d0f5e2b543d685b10032204c0788abf061a21d40f686d7106538c600d835d0e821cfc4388881078e34b26fac5731bc3133c3464dcd8dc217243e34dc18c6614b26d5c37f0f15363e19a8d8581e22b2a564c535159135be3a380049a5f0a3c0fc4cdb822e067a63dc7790f1530161e3888097d338c43af4bd9872a0baa57fc4db0e05273e2ad850a90c309141bb48558f021c922dfc6e51be9118e313872886f709141e9837686ab16fc220851085c71b2466c402b825e05f408040278cd21dba00dc01b000e002400589cf11220d5443c87cf005230e441b82e311022154015802708c60dec41a850b062e0aac0058009000e218439e80b10eda0d345f44463871e1f3c3cf857f0012001c0058029187220dc297846300323ae42ac886110ba02c457f4bab81620b5a57fcc0510d9118e297838f0f9e2bfc424855f10c2118c42e4aff8b6a1d2c0058009000e0374541889707ca31ec40949cf8012001c005835510f20b8c44089cf112e336c684855910ca16d45d54a8b8a8a20e24e7c9cf10d92a0e2da8a64939f0024003800b0052006c1aa8879187220dc17188810e6e21463b988458d522ea21aac01b06ba009c014835510a20e24175484383ee18f241ec38515fd0f96015802707bf165c286435590aa0c6439882e3110238c4692401b90aa0b8c42c835500360f7c424800b0012001c44688910012001c0058dcd106e0c64398888107620abc3a58027004a00041a582f501aa2a0c09543df80160024003888d112222043a5800b0012001c6e687e9106d006e003800900160d5444882e3110221546e6883700360f9418b83df00321fb444f88968fdb1cf473443e5800e002400583551122006c3e788491d720dec2af885d10c216041f2401b90aa0b8c44080070012002c1aa88911b9a20dc3e788590efe0abc3a588451026185c430873d00360c5c18a8eb9109a138c55d88330e4a17bc436401b800e0024005835511221f3c42a82e311022114409861710c2373441b88590efe0ec400d80b115aa3ae2231c79f0afe0f96545886c87bf21641d882af11050dee0138025000e0d3c729812f034704ac0cd810080371f3c440801b1d720024003800b1b9a20dc39e82af1ade1f3c71c8009000e002c6e688370e7a2f643cf401b8f9e38e400480070016373441b873d07620abc3a582d106f21e7c2bf8b65055e1cf4168837b05a6118c42e82af108620f400d82f30346398c76187e686ab21640058009000e0d5441b8daf16b90d56171888110aa1d2c1ae8027001600240038029139e0ba4446831306821cac6c2883485c721541ae802700160024003802905c61fb41ef889107ca0eac3dd83c107920f2c03e835510a20ba41ee82ea86ab001c00580090b92204c2e6886509d61d4426588590ef20abc39b8e3f1a5e22141aa8e1e9a5f0abc39282f30bda17dc0ec863d10e10f96003800900160f7c44882e310aa0f9444687451b561cac71b43e58f9a1f021efc2e30f961f043f6800705c634bc6f0885507be36ac43c80090016373441b83171092363c3e58dc1109a2aec189802500520f240fd83e5044d0f7e42a82e30fda34bc0038de1001600241ef8e4911190f7e00480070016373441b82ab1a5e21943e5805300ae1f041d583c9079601f42e48883109229ec6c785a507be1e7a697c7cb1a5d392642a87ed05c60024003800b1b9a20dc398874505561f2c1ae87290f8217b41e083c90796216403e85cd0b922194409878519e51fb617187ed10a938fe18c831710f2212453d8861163a21b23f6c7ed0f7d38e629885491d711fb6004800700161fb441b87cb0f9a224444687370e8a36ac71b48b381c214523f6c35d004e00a417482eb1c7e0f743e242e390aa1fb41718e3910a2002c0048007116622347248dbb0e8a002c00480071b56373456988909c9321441e585cf0f8638fe1ae80270052) (ReplayFast.packedGroup 6 0x317c40788ce9b5f1d8402780510d8219a403687c1078e07ec0d8809090970234044822b0ece089a003c00710951a9600386a4874b001c1d2458f800e163a683c0071a0d076e00381da9a3f001c68f4dad800e399a082c00702092cce0038b328bbb001c2ee4d21800e34826d2c0071ca1208600388208d7f001c35f4073800e01ca6ccc0071bd50806003820080e3001c0384037800e00da6cbc0071b5901d600380748073001c01c4d91800e385a01dc007007534760038da49a2f001c68e4aa1800e345a545c007154128860038a20949b001c526405f800e017a502c0071409287e0038a1e90db05ac0af83729093143453d80ca85bb001c01c803b0e4e21b431c8833105e2a2c41c82dd0f3e21244468ac70f9200644448cdb888a32ea424c007007200ec393886d0c7220cc4178d910a5e2e6216ec00715162124684850d107200e401d872710da18e44198d91006e200c0b382dd140a032c4428b270abe0064543888c90db3644545884910da157c3b08d090f3e14340b38cda90db223431f886d1b232a2c42485071a1312a42184ce789d6339a43ec64b10f921b6297886c99cb12842444cdb85ba032a545c8390b2e204c2bf8a8b191a0062545c007006e00ec2968ac70b5a30bc446484995162234577884910d92a2e5638a8b00312b1e0038ac6951720e45458597102616bc5f4c57f19712a2e3cd8a8b0f412d0e3be85b10f61282e1308a0a95df001c3938039007618fc3248b42958f156470b4a8b800e0e7c1f083ed071e36b250ac15d029121b63af831310da1d54395873111221ab441b486d800e1c9c01c803700761d1439f87410e862254444883300320c3c31e87bd0a592126003884890bb195441746ad800e00e401b8a15158e001c50a886d0f9622243e7839f00e62254356881510ba2bbc5b08a8b0f4222245f48ecb0d1d2fa6003888d00e601d440187270c020b9c41788330de205a439686911c5a127c6cb881e96c3097c1244875800e21d2577c86d0f961f3c446889511120e7c50a873f05ca0bb43938007007200ec5778897182e27bc31f8b438c7220ca577c0c7106a20bc18f89e495172d4c442485d90da1f2c44487cf111a216442e882e8d5b285443687cb11121f3c446839f05662a34173800705661cfc03888030d5a1e840b48b43110a2bbc1d58a8b0f5a1b3451188329517001c39f88030e121df44098a210b2e074444b881f0a8e2a2a577c00705662b341b78aef02952d0e00388030d922f5c66c85b10756204c1b78aef84be2882356c2b310b21ab43648884942b21b43e7888d06260cfc1a0881f106a198c6c8486d90da0e7c587879d10b209a425586c090bb1cb442e486d873e1e7c0038039006e28544368ac785620c32436c007073e2854200880310da341c0388039006a22543ce84ab0d8209b411382ed103e067c08e80c715d6385c44b888d13aa1cbc3a28a8b863a1d6250ac31306860cac4468895105e1d144f2486d800e0e7c4018059141a10041a1833f0656223440f88950e8a198c5878d1d10d928361cf81650f3d227e0b2819e9103057c0a5487986322aba42ec6550d7a349400388850ef61b2452a83ab0e7e00e401b8313061e22541d88319102a20dc159838f0d5921660038803140a0e9c42e885890e3180436d863c90bb001c438882f10ba223432a8803140a0e9c2d08169112e0b9c2a383130ebd21c6003885d111a200c50283a7056222543a2887110b31e7c3e5885890eb1b143668da5106521c6003882f0caa200c50285a110db225c2a389d290bb001c4018a05074e20bc35d869700e601d442e87c90f3e16845108169112e2d0c43282b30bb61b6c41985ef0c822e5441c486585ce0bac1a381d290bb001c4018a0510b3001c1d3888900e200e401b807310b2223453a83430f9e1e7c0b2816907f60b9c15983da90b320bc3968655000e1cfc3aa88498a5e385c6dd46ad800e01cc4428d3916c23362311c5b50bc51186213841f08c106fe0e281bf14190b5e19983bb1b3104261e3801b86660c3a005c0dd0211002605882d6800f006c0058009000e2a2c00d800b0012001c44b852f1a1116fe30086df1b6501f636d87c0804b060c07d401b800e002c004886d0036009403e83370666223440f865d0ebd0b5e32f82d68897171c29343e595de14b21d9c7410eb10d7607b831080ab0a443e0402580fa002c0048007089618fc012875f1119014e3e883fa805313ac42440258896217403e886d00360d740058009000e00a441b873b004a225c44f85bf1a1221943b0805307660154565830b10b20f1c0ba87491101015600d8055000e03ec183807702fa0a9c1ff43b380360d740038309061a015e1e280fa80a7002c004800707c900960048007001600a441b863f004a207c43684250c7e0b5c5ff80b3015a1ab41d9402590da10942788009000e002c01488370e76014c02b8025106617bc31184db114e183c44886971b3a2164156879b0b4a3aec2228bf285af071c16b872114d1112e2258879000e00240058e371122006c014883710da285440f807d1b42205456583bb00aa21d4438835d061207d41538ac70f9a22043b98daf1b3d2b1e029877107fe05f466d4a15801600240038025106621d6311876a8837106c2f98614909b076411648498b7a145236bc77d158d112e5f4807d8016))))) (q (q (q (ReplayFast.packedGroup 6 0x205c065850d0862005c20581d717da0cdc56583ff11a60524777877f0aea1c94275802297db23ac03688cf03f631044258bec9e23214446d8bdb00fe01340288ad70a123b8653d8aeb01952b5e00a8ad69cbf01fc026805119f615647488e5315d610c4600c01501952f6e3e78ee0972329fc72980f890a31ce45c8885111ed2e465c888eb0f9e2aec463806f00da01ac53b88170e721e94046808b1cbe0ffc2008eef06f20e3c46983db000a0bbc3a48c0106422f6a72fc1c70e720c4c19b834f119e230c1558c0e97231ce4036806b00de05e447b8a77102e2e441898337069a0d3c72f4b9182f223dc3e78b910d9a1d1c046808b08020e3c469877f0f59397e46788c711860aac72f4f0f8ee62c72773c7490b6a39fa5cec5b91dcd2d2e31f804f1e1e19544798b4b11d6191c463833b173a3c0678081d6969719544798b4b0cb2231a787c63f011a022478788f30cba190c46388eb065a2d22787c8d70c8a197c4758b4b118d3c362f7861e9e17049c3944f09856209ea279c53109e53c1e39d80049e0b1d2c2f78647149132d639c873b196a236a53cc72d14f13c0e03f8127009a005424285730d2a15ec6378e009e0302340448231034e08ba77ec231045e069c0eb4c75881e116a614c07f011a0224036804f00a23a442ac8cfb0862005c2048529185231d43b781d70cd207ec1134e6b813a1ca264fc6f10d1d2f1e5e38754990b1dcc3d74c59861639ac1874c438e6a2f7a5f0c0a7024929563628a5497971e94046808b16960cdc0028c4307fd2db61998d2c96c712142b94adf8e7e3212517c1271701200e3308caa824f28bc479812711b6239c46b880311d6180447785ed0d322d8a527c72d0eb128260c985e49007049c46d8a2f11e6151c4738a2f173223ca1d9c41108b5049e0288efb024e23dc5e6850d11ce141c5048a2f11e614bc5f041279992049a17ec14706e907fe62c82fc824f07fc5e581ff00a23bf42c68127014e28bc479872b11ce195427884f90e2a274a093c1ff145e23cc39587270a12236c2c6812711860ecc189832511960b9c1c4837915be234a1d9c1ff0a12236c51788f30e560ecc56488de876728bc479880303fe142446d85470a4e2b4c27e8741119e23ac07a8a4e824f022c0ff850911b628bc47985470e560224097812706262db452783b311d52db60ff8a2f11e603ac0748b6d11bd07fe2978a2f11e6239c0ff8be18c02327a0ffcf0111ce28bc479872b0bda23bc0ff8be09e03239c5178cc29bfb1c9c199830a900728bc47988d710062f1e32d88e69007235c4018bc711f52f2e46b8a2f11e601442a58efc978f28bc479873f0e562f1a582c0bb0ac9200e5e58b050a0e236c2c68802960b28bc479872b0a5e235c33088031bfa2c1446f4dfd80da01ac03785c5189f16140114803945e23cc3958c6911de313c4014cd78e5635b2401c6070c12200c51788f30e561c9c036806b00de1e243c887770ef20de401188d3028e335c2bd4bcb881a01442184a8f8d362a3a517ca2f11cd2e6e39a8ba8945f2e6c517807f00a22f2c4658efb1e02236c2868dfd0182182430388029e033c0478188f70d5223ac45588d69e072f2c51f4f01945e01fc02886011bfa3c0446d873917a12f2e517807f0bda0234044804f058a1cec5e586010c123c0c47581d70ab22df446b88db0c1e18544538697038e23dc463879b0eca1d841184bcb91de07fc5e54f0391be23ac3a682c5145e17b4027860903ae235c2228f051e0e23dc3548f029e0f01fc3cd87c9197623ea782c8eb088a182402782c503ae1d3451785ed0d2e3c0e52e88c7109607643104f019df61432517c07f00a228bc77e4ba58d52183a5a8c73316a128be47387390bda2e945174eff8e72195c74e4ba591ce2e9435487cf11ed3be63258b769def163428b4cd3828e15ea660c58d18d12e963b4807f174a23dc3cd86971dee23ec6698cc0974b3bdc47d8cd311ce1da431f86a917493bde3b68ef70686232a77bc8e71dee23dc3b687690c7e3be41a688c69dfb236c2838efb881a10c277cc6a90e6617b46764b6b811a022c5b54ef780fe1e7c3b6879b009e0144360867b07ba1f0277ac40d1a113bc61ff83c107513bbe15582ad1886233a775cd6303ed2db6395853b0a1e2db4774c08b011201ac097812d01320402772c0c70a113b860bc88f69dbf0eec76c815b13fd3b6619582e69daf0e8c5024d4f872a353a768c6990cf1080e4f882029a5f0c34697830a9d9705a459f8ec3802a0332760c2470d253afe15982e51d7b0e441c9805e9c5719547154ebb857e0b0444a4eb98cd22a4a757c3431d822d9c4994eab85260f6c03c86ee9d4315045af4e9d8d322d5a74bc6011d2b25540bc89569d27171c0a185769d2315642834e79895605ac02f4e6d856621a2734ca05074e1e7a269c1eb0c6d055674885e30bca134c0aa8a189ccf1f2c57b8e551c92398e2e78e5787961f0a72ac7cb1ca31b9c1e487c09c9f1f3455d4e49919e003c0068011112938c615a82b30bb612843614ac5876229ac17986c51589385e06080c9029528b651685769bdb230c0078011001a20d26f5c2ab0ea21cec5fe4dbb82ce032a25bc70b096d36ce49b8b5f127536be3638942945728ac3a882f305ea077406e890e9457266c5158964901f0764473866911d617bc31f8daf0d8a) (q (ReplayFast.packedGroup 6 0xc22463c2b101e20cbc18648c38026032a425c73d181d203e39a8ef68aeb199475240898ef202220ffc0b1062e0b420bac7790f1102360638564811711644f640898e6e36aa03fc33f05c901be2af83510edd01b60d881f680a31b342d9404f8f9a29ea026cf0b009a05d447d808d00a2230c02787cd1629013e026804f014e0144461808d1822236c425852f171501ae20785da809f0144461808d009a0d2415b81ff011602240358125025e1574080404d82ea23ec046807f00a2230c036806b009e01bc40b804d0f921e6c34b8a7b069e236c3b5863f11ae10945ff88c70aea203a026c08d02ea23ec3e6808d00a2230c0ba88fb069e01320ffc08d02ea317c47d408d82ea23ec04687cb03fd21460d481d283ff23cc02888c310a20cd4467874503fd214647980511186234c0ff87450e86233c6c288de83ff01bc036806b03fe205c66188f310961d544f28c1710a1234e037806d00d607fc40b88f70d52212c46988eb8ef236aa0ffccc311e6212c02888c303fe1d5402888c302ea23ec3a28743119e237c465c0f1160513f605382ec811b23cc32a88f310960144461817511f6023404588cb11ee1aa447584fd06822b5a0ffc52f0a8e07fc77288da91d705d447d806f00da01ac40b8a5710960144461804d066a23aa026c08d0116013c0268ef10801232e46588d6955f079418448eb955e233a465c8f3179a23ac58788ca91d715440ba88fb14ae2e5a425c05111861cb465a88f289fb0e245b5412787821f02028c05109fa23ac42588f70c821ccc0ba88fb0f9a049a028c4fd11d6212c47b86410e660144093c8f30aaa3152028c4fd11d617bc42588f70d521904399860f1de606ec081806d00d601bc03f8b21102e2974463805103b2049c3b68b7d11ae237c222874d0c412c8627e88eb109623dc35486410e663bcc0dd8733011a022c1a18c3915af1004469837918f5212e27e88eb0c8205d447d8bcd164223cc3e4879b16961a5c27e88eb0bde040c0ba88fb00da01ac03788170e762974533860f118e06ec4078051024f0cec0934051809a014442588d7084a236c2848ad70195049e27e812700da07ec0d88728901f0234044876b0eda203c1134a77802629da5a5c7cb161d2c8627e88eb0aaa2e6227ec4fd11ad29de0d38aa0947f0374477c2ab05ed1fa63998c3289fb13f4479865702ea23ec47783c10fd2234c3548a7711ed23be59088c702ea23ec3e6808d011601b4035806f00fa0ffc47783430fee205a3f4c4fd11e62c84463817511f6317c46787e90f9a3324046808b0782234c53b88f70e661de451f88cb068635642004b2182ea393c47d4a7782ea23ec27e88f318be233c3f48cc900da01ac0378a771c9e205c463873b147d13f632b817511f613f45da8caa89fb1d4c590867302ea23ec0468089009e13f446781ed078e0ccc5b6822705620aec0eb44fd91ee154c0ba88fb0fd213f2590c65716d232aa527c4db087912c621c84b0947f071c0ba88fb1b422f4c47b83790f961e7a517c3c7168d1fa618d831f118e393c47946858caa1cb45e745758356075a0bac06f00da01ac2ba881702ea23cc39f872d0fd2230c3428755182e1d5c428c52f0a76236c65988de8d0b15d40ba88f3009e18fc32e88c706963c045d9457582ea23cc39f872d0aea236c3428bc711ad1a1604580890a5e155462d457582ea23cc2a3872d0e7e15d447b858d00a2013427885ab011a022c517838910a205d4479873f0ee601b4035806f075636343d786c50b5a16c4011857706d605d4479872d024e145c34286970d1e23ba517c57511ee05d447985470e7e1cb451788cf16961d52517c17511e61cb43b9858d0f4a0234045806d00d60bbc1ed8a2f06262dc41fb4a2f82ea23cc2a3873f149d21465c783f68aeb05d4479885111b6151c2ba4851873e1e94046808b00da01ac428834110d239b41fb82b107b521460ba88f3118615542bac73f0e5a35b20bac1750e661cec51f88f682eb235c42888db00fe0134028857516b62b5c2848ee10f9e2c8447b80cb0d52195c5e8850f0e9201bc036806b102e1e941a7876f1dd219a40ba8a2f11a52f46037806d00d6205c028807f15ae022c044804d11be33ec74880cb082e2fec6148bff118d2c8646b865709b615d43e788f70d5201fc42888db16b60d0c608876f118619a42a988c71642237c5e5ce91082e3a0a590c3430f9e23dc3b9808d01162f2c59083f697971f3c47b87731ab12d6e46b885111b6156446f8bcb14ee0d0c47b8bd10cae2d6a5e8c773011a022c59083fe96b7214446d855911be2f442ba8bcb14ee23dc2da88d700da01ac0378b5b08b216cc3628cb91e06313a5e5c85111b6156446f87490abe230c2ba8127011a022c036806b00de205c5ed843916b62aec46381c706422f2c46780dd05560bdc0ec86390ece2f8c2004b5b90a2236c2ac88df024e1f3c3b088f716b618d25edc85111b6156446f85b50aea235c093806d00d601bc5ed87cf0ec223dc65c86570b6616145e886c5004618d4781845897b7214446d855f118614bc2ba88d71576231c32f8df28aeb214446d807f024e014447585ef17b63c442ba8015086239ac28645759cbe237c2ba808d011629dc1a188f71b2a0ffa2bac55f1cbe01ac07d88eb0e8e237c46187a500de176403f808d011601b4027804d00a2) (ReplayFast.packedGroup 6 0x3e9419782b10e821cfc3a189a313823a3c46380f103ea07b40f98b73007202e40528043030a3e9e0928da5033a05325b9c73f0e8227040fa8743134603c438a87070c06115459385290a5a2654297818d14ae369470c8b73135d3e963a0873f0e863e947d389a296e7105c5b94fa7865e0ac41dd8e8e9f4b0cbc15883d1119e0c2c74780ed01d2266c0fa8d2d03e627b43728fa30b920e241978af90296016406181d305d93e8e1e887c6845706c40d5822a9f43138c3a487249f3f0a0c1534f9d89561f3c7ce83fd07f205941a7805f04c6350c1b94f9d895609a402f886d05020a9a7cdc34d07f20fec152816500bd3e6619a8aca9f2f0f2c3e04f9581860b9a7c9c1ed06193e461ce839b00bd3e3e67d8e9102ce12a402f4f8d8aee15cc09f8f8b88fa017a7c4c66f0c313e1e2ac85249aff0e5c6bf4f858e821d144ab4f838f061e044b34f818f3a1e6c2cf83a49baf16046eb4f7f83da0f1c0848b4701da1c9c4f3844f15f53df61eb8f109ef71f3c0ed4f798e661e2a7bbc1cd05c9090e121800e9eeb1b9c3e04f7393ba1d7a7b8c375030a052a7b7c38d0716017a7b6c3991ed70e5c02f4e758c6e39d431c4f6987760c227b3c23b06dd3d963998737127d3d8e1b58f208ca33d8c493865113613d8e321865d12513b5e2c089aa809b013476b4e79809a39e275fc04d1d7d2d060268b40800f013400346a5809a1a921d2c04d0749163e026858e9a0f013468341db809a076a68fc04d1a3d041602681049667013459945dd809a17726d2c04d1b49185e02686169043013441046bf809a1afa007c04d001d0036026800c802301340084e3d809a38f268bc04d1a2d2ce60268b38951701345454a21809a2882227c04d089d29360268a4c808301340204a51809a294202fc04d00bd28160268a04943f013450f488186ea0dbc0c288809ec301344f6800d0022003c01d863a9ebf1d3c695845513813d7602685990b2a017a7adc0c702ca1422792c04d1e493d6619c8e8e9eaf01341d2879d04da0baa404c04d0022202267bc04d0b92172c67b4f55809a3d542e785cd00193d5602685cf0b9a003c71e888c9ea71f045f683109ea312a4255850c9e9f1cdc0004f4d8e9e30c275ec04d1d793d2e137826d05d93d2606183411bb13d1e3018605103d3d160268a050d1d3b7602680111db9303e026830d0c72303c31b4f4389923d062be8a910ae63cfe0af8d8c9e7b026407c4d83831a360a79dc7270c72377c79cc29103ed3cde15e801314ea0cc404c8c609e6b14e45af4f338e8e1eca798c5950af53cbe2da8a289e5b3cb44e68777135d3cb63b9877d13593cae4d5877d13951c6e38d8a289e531a4c346828d04913c9e026800f001a004440a4f238d1a3c8c3484f258082089a791c6091e430a2c1244f1f809a166c2ce83a51a0d39a60268e690f353c760b482e69e3701343e781049e33131420784869e2f005c240824a9e2b03d41884f13802a03ea788c6e70f8d36360c18d8c9e1706340c285769e0704fc1ba4f01927e05e44a34eff863e24ca77bcdf912853bce0c480a49de315fc28b40e781ce01c2777c74b0f553ba60f48b469dc3151427a4ed183ce08b2760c0f30286029274fc58d18e139b62c485169cd707d419b83089cbf1dcc3d54e33890a1162711c44515f9387e3228afc9c0b31a44a14df7926a0abc4994deb893e12226ebc5311b8716bc2f14db792d2071c48e4daf8afa15cc0af81489b5701642d54d958d5225a26c6c09f0291361602687c3181e1efa662c657198935b6026800d0b1d31462f78c509a4336bc4a044dd8872119a25ec24106dd126e24d857d0ae6057c25285aa893712f424d84dc999714c4651c641088a10946514cc9969e15f42b9815f094e16aa661c1e9061132d6514891499671e146f54c7b83162fb263ac1d91e19317e1eb8c4e98b7173462ac6e10f7d313e37187c098670a4c3764c29809a003c008800d1121304668c89b2981f06245284bfb8b022d925f6c29113db01344f64be3809a173c71e800f001a392401c803706212f6e13b8788958b0abc5624bd18d5229721acc77906b12eae0fe8bd097330c845d54001858a00025a8c67516a1210618b88408d4719045cc41c98d4607221dac74707691bae15e8dc28dd301340ad805e8b4f1ba403d86ea8b47168c02d85a6958b1d2c5624bd38cae2dda5e8c7a500092e963ba8a8e8fd31ccc5d241bf8cae1fa2010c021037d1186010846080031e940004bcf8efe381237cc73b0df1038e3a680e286b7020c1ad4bcd881a36da5e3c86f1d3d2ed639f87aa976717c476848418ea221021aac74906a920f639b883c90f31cc443c4b998e663bca182c77906092e5e3bc8cca83931cec0e44b658e7a2d9204ac73d01292e3e2678e1e97171d447194b7d8be23bfa36bc7490dad00a63a4802895931cbc56444e98e7a13a25b8c6051c452dae3bf8df696d3182476044298666375a202c4050851123e15c848e85930a241644b61898a31d2505c1b514152d6e0d48b608dfb027c37e46f58c021bd2590c04d001e00340088832804b027c0124af1809a0034008800f1a392b5e49681ed1379295e0268af093db003c69048fb871e1e7a473c32b078e0c22026c04d11cd23de15f872891e716b461748df8b62236e2c285e291af1a5c5bb48d385be1ca2467c2b907a2))) (q (q (ReplayFast.packedGroup 6 0x3f0c31e4a6383722adc3a280cf0e8624ec3a08941057a0aec41b845514c52ade06781b90e8a1d0c55b8313064a3d640f68b4712120f1c0848fd91f623df25a3c1ed119e0f1c5a386eb0576298c22a8d969eb32adc1928313019e06e43a087430e26266c48783c701e23e643758f5908520aec6cb8e3d12fa31f44df81bf136132f67e985cf19792ade3a08ab70ff225f27eec01108a23eaa7edc2bd07ae07a478a4bbb87b20f5c7e08fc3197a1c9c5dd4ab7956e1d0c4bb87f98a961fe27ecc3d91faf03b41874fd58d3602227bec7110f821f2c4cc8b1d13412ade55b80cf0e8a3df415e8a631f9f115401d4a63857a1c9c0f688710c7a1b143738fa71f56298c4178fbf910a3ebe34c8bd29f4f03dc7d84f7d83da13c406787530e261c1c1ae8b7307ae3f0c4388cbd177618e431e863f0dca004441c882f1d3a221265ecfd30b9a00325ddc60303da3ed46c8830d0672159a5b9c35d06223c547d88b279f6a3f3401b4ab783da033c15d860506ba3f041eb8f590dce18dc31f875f0a9e202e2a5890486bb0f641ae48038cce32f22abcfd710150b2e5f68638849b115c1e283c31f9d033e0dc873f12921d044e087431346033c126801301ea0af47be8dc1130a24c433083230aae3f0c5b782ca8aaf06e439f894912620c8c3a189a301ea26143308b27059732ac48b424d83721cfc4a4874313461d044e080cf049a245c1928803130909360788b27066a2ada067c73f037225243a089c10e86268c4ca80cf16e6093416584550aae245c07885290a5a26142978bbb0cc23f522abc73f132a06e44a483250a9e155c7df89308aaf06e439f8949064a1d0c4d1874113820b2c22a89e7130a18fc655424d8e7e1d044e087431346093407880f71f6a245c7d3893103da2db41e189850b1e115c4dc85570c793e9e3318fa6849b1cfc3a089c10e86268c6e089310cc63e9c48b8335061a09347474fa783721cfc4a483231f5d2dce39f81b912921d044e08743134603d415e8dc112620c8c3318b731f5e245a5b9c0f5057a37047be80a5002a004c19a8f9916de010c7d38b72819f1cfc4ca81b912921d044e087431346151c06780f5057a370449883231f7d033e39f89950e8227043a189a30372033c0788335130a19847ec852d156f11541658ab711113f6639f87431346151c0dc89490e8227045dd8fd592620c8c3af4bbb866a03c40f68f9300362eec15d82cb10163f3622a863c9efb0af40fa83c31e2937061998f929b4b0eec1b84b7385962dca5ddc7270c0a180c5b9c30d01ea2222465c0f51f69155e07b8fa516fa271a126cb731f9906e63a0873f0e86232c6e089171346270412681b90a462a7c2ab893085f70bec49841b99b821cfc3a089c103723f1449888cb05f7155c48b41b98e7e232c6e089170e86268c126818d1faa15541838741138207d46d289af03da0bec0dc880b05621c543838f7d1bbe22246308d11014e2eec4ca4f7d8e7e245c2aa8f7d12613f5639f8dc1049a06e4405874113821d0c4d188cb122e0ac431e863b0c0618fc44480f5061a0c4c7ea480b831a133c1498631801a004444441b9849a1cfc3a08dc113821d0c4d181f30c0a06e454f8fc50a463f5c31e41b98e7e1d046e089c10c0a07cc126874313460ac43a989310c6226147ec84570a3a148c188830d031a003c14581b903760b844dc87130e0e1854534841710153f663398bbc9faf133c0c68293001d18c63338984849b1cfc6e086310e86268c3a089c1049a115c7e84fd599562612126c73f1b82232c48b824d0aaf198c4c2855717253f4e07a852c849b370439f82b10e86268c3a089c10c620cac1e283bb1fa20f0c465893103da2a7c07a8fb50c7a3e9426489c71fa601d40e68f2503720a941264fd38e7e26e420a841716f53f461e28a5705620cac1e18d6d06193f3e0078fc29f9b07cc44446318e7e1d046e089c10e86268c15886311f9214b2318c2b11f9618c41884fcb85623f2607a8fb50e513e9636f86dd1ad93df631f8b929b833df47d288cb0e8237027d7c54f0ebd370615883d901ee0c2c19683130622173c3e38faf0b9e03dc6e04fc7890a3ca27e2c2b1065a34b27e1c45508ae003401d4fc183e6181400786e514213df67be8b029f7b0044006800f00313eee7b08af10c4e14b27dbc1f50bba14b27d7c90f0aaa3f027bec8cb1f4a0f1c7be80f505620cac4ff83890612350c1b78d6307ee0a2412e80370b1e092c71e8fb69efb1d047be83c71196243c7d280f505623eec1898327061224a47de8faf137e163c2e68fc288e711cc26884a308293f0e38387c717da13342648fb71e8226ec6b889a69f8324a47dfc6630ebd3ef61cf8b4b0f96227c1fd4fbb8e823df4465890f0aaa27643af4fb982d203327dbc6e10f8d3ebe158832d19853df67d280f51f623ebc7da863d08ae148c7be8d6c9f6b181430180369f5f3e9407a830703ea1f7c2c74aa19542033402c81d29f5b34242864fa984ca0a9a7d2c8cb0e861d044cd890905621d4c7d483c716da248c1938fa49f5325dc32d89989f4b36c43af48cb85620cbc7d28fa911963ebc0768fb30b1e3eb452080749f6707d41eb83089f631b943738d6c9f5b0ac47d688ca9f5f232c7d4832f05620c340f980391f5b180c3944fab9c7a14b2465c7410e86266c4658fa49f533e940748b029f4b) (ReplayFast.packedGroup 6 0x4166827895f0e9e27027fdd0591ff63c2c834c3bd001d41667fd8f0b20b2003a832d0650e561cdc4a250678a3a1162832c9c90e62251a831c9b9139a1ccc6ff4d47819e26e46a3895ea0c31cec30a502d9ba640b44db49fd8c2625a44aa89b30d9227f282fc9b9138e31144e6505d8f5e416e067874b12b5416682c860920a5416603b801700261cfc0a4805b0861415e1e983d5001d40b634c89c49bff37fc4e65011a02240b282acde90efe25c2829c29305161a3a828c72b0e6a2642816d02d1399413e3a3874b12ad3fe67fc89b70e72264a826c18d030a15e2825d0491e0f25c44db8f07128d41267b2800512e625a40bc896aa08f056c0a44eed93ba3bb2822c7310009410e06787549ff701e47fd8017002610c402d8149145941064de8981138621f44cf503f9276250c43e893681a304ac096816101a140e60679039133d40f67c8903b86560b9281cc0cf0e9a26f281bc58d131540d64e389cd16a226e2819c9b3133226c44bd84450769402e8058d27134540c63aa902f8e561cb44db502d8ee61dec4e25009868221a2667c0cf199d3fee15f8a41145a0d7c3d08ffb082e40242d685c3098e2da431f902ba046405a814c3471eed408e8089023204f349c2265025868e0b92811c9b90e6637fa804c017201215ca810c9cd0b6a268280fd01b02f240762da8998a03716d44cd5019926226e44e08bd11291405e4c189a1138a21f44df4d278e8e349a678ccf1136617dc4d85015938a26dc4c986990e89404e4e689c5171a26fa808c7730eea271a807c95d14ca2452806c9c31fea2642805c74d1a4d402623a8430a00f16d44cf4135826a272a802c6c90b65400e1c787a08d0b271434289b6a0030b94175834501993ffe30288f69ffb27244e28b7b136d3fee2e482bf0ae61ca423a8efa9ff31ccc39a898a9fef3fdc298853d120d3fde4c3854912113fd62c68ba49fe73fcc3a8874f13353fce4a8874d12ad3fc61af87a09fdf033c4ad8751133d21d643a86cd0d921bd44194fed86260c641868e489fd70acc13c4a3d947a0bca7f4c179105d3c0e75e8f029fcf060c04f81009fcb166467d4fe380b601741d446438e6e00121d7c0cf0c863c321d6c3ad075e27d2318c00f0c613e5615183c307fd3e1651083a10b3a226c1dd81451e2b0fe41fe8335033d2f661598bd88e8b1ce4307473f945a33a42bd40cf819e1d1439f4ed197be13d427289969aab017c7c88f949a53073476848f3893e2da239fc8f30e7e3e14694895f1fca3c547f1895d07963f844ac869b1aa93f8636d87c69aab3c5439f895f1a5223cc7f2894d0cc2136c1e58d550df53c56694873f12be3e144798fe51fc2253c72484571cce257429685250ab625543548f3d09be24044a686610e261c1c78a861106260c940dd82e912653f962e685cf1c913f8e39f895f1a52399c7c24fe19a521cfc4af8f851cce25743898955037e2532079c0f30a593f7e15b82b51f9d3f762ad8ee49fb7156c7d580c70a12129c68b83a51f67074417648f38e7e1d14067895f1f0a34a4733895d129a033c3a2873f12be34a47c286e71f6635144a9858511e61f1a7e0c6a91ab93ece06787450e7e0f244af4fab818e273a7b9cc7112a93d6614781f69e2b033c694875f0a5e14923a0c5cf0e8137ce31e8fb515211d0e07580a48e8317344f6435d8e261c1c67641b9857a0aec16e40cf819e1d0c1ae89230cc606e43a0893a9b2f369c4cc4d83830e0ae41bb8d8304c2092a3a0c3231ee5033e3a0835d019e06e43a28ae097c737cc48a4ae18b1e173c2e68ae10f761edc5b98be30e4e2bc25b9c5cf0b9a365c0fa8b730e4e0aec7e7863c96e707d41888b730a462dc26cbc2bd001a07d478a4ae18b1e17342e78ae101ea0af400683d71ea52b8657083c70f812b862c785cd0b9e1b9c3de8e3d17c63f0440b8edd15de0c8c5708d908b1f365c2c78b2a9b2f004c7e98d9707ae0f647e14d979fa60af43e386331e29163e2c787c71f4e307c7e7852c8b1f0f5c1ec87b91f823f0c2c780750c063f74183863c8b1f163c7dd4803857601c23fcc0f1066a0c3a3a0c741037225041ae89290646200c4be435d819e1d043a1835d13363d643fc85cf0b9a2c840f48fdb10660aec51747f98e820d744be835d0e8206e44a0874313361fe44c68e9b1b2d3d6606783c71eb13df61eb83d900213d663a0835d0e86266c3fc898d0372033c5a38941197b243c65e897c8197142c6b280ca9b2f32f44874b4781e23a6c19c8e3d14c707a4187435d8ff2033c3a181ed14c60d744c38b47057a0aec15c801912ca25dc7ac84530812365c7de83d71e2232f44848339061e174c08a857f0b2e2d744d041158a1a04542834cbd8cc232f26cbc0cf14c60d743a181ed12ee19846cb4f59819e298c1ae874303da2d1c39389770cc218f437286e71f7a365e5dd8909197b0c946554bbb86723f625a3c0cf156f07b4517435d83da2adc1ae8b470c0a3f041eb86e7183e18f42918f10968f07b455b83c716e52ade15e82bb1f9e1c9c0f6863d1f4e0422531c1ed019e06e43a1893b14c61c9c15e82bb106e115431e86e71f4e3eaa531c1b9019e1d0c49d81ed0e520d74302860316e620dc1eb8fc319791fe63a980cf09e21d0c0dc8ab712761d044a08a63168e0c4c3fc8936968f07b41ae8f931a5a3ecc7d38bbb1f82)) (q (ReplayFast.packedGroup 6 0x42262e485cb21c243b282fc00d029113863d683018d9a1b244dd41a18602439c85390dd081a10242058017002a44940d084a70afe436427f859709c240b48449011077a004488e91270b4e405c268878920be0acc7b251279702210c39484cf224d44a61a182e6a23b3e1c88e8528a24f0da42be511985664462844d1232111449618090e7214e4374204840b0342129c2bf841721b2165c270866b224a43ca853c40d08161a4c82989f106d615f40c690a6a24b0f4c00885c90dca134286dc9b5138617c486d512387a61724008512192aa0c6449f511f847e1a4a844d0890af944762e18d6ca1bb063486e511b8e520b0415f8d909d8b3b144cc50f3a02243ca88cc2bf03a9428600790a0a22f171429242038566080a88ac017220a2e3c0c68010a22715ac3469111899e1bc2887c4ff167d44363e68aeaa21725bc5ae8944a2130b9417682b70199441e39485d5056e01c2882c015090a0d7a837c973132a41bc4a4510392ee267468c899aa203264c27189a09c0b2d7470250ff85d60b9419780cca1fb05a40b582eaa1f72d744a450ef80f243ba87cc32d216143d6634896ca1d3259406e8902a19f11147a6503d85261efa2a7c2b1207914d62a7853512112f7e3978bde8603068418090e9031a15ac86790e713e2429e2678010a093001482489709b2b25cc6ca8516a0570ac48534ad38bde1fa24ebc4a715a50c060d084a7092618fc86c859713ae43a42d6818d21ea176403d84cf07b6105c77d8729060218f481550f5a1ea43a40c681a121b23d7427f8505094e124c2e18a570a5235b414983c309263bec218863d0e52005400b866f05860d3487bc1d11f220bb287ac1a121b2165c70d857f082e43ce870902d0f123ff2569c25515a610c2878c1ed0c7943be03d83da93af068486c859709fe129c20b863f21d206343dd87bd0b8a172484c8a5721d6275c8778011086143be3b683d70862005400b840d0e5218f416183470cdd275e2e485c5031a43844eb90ed98524216008800f001a42124ebc3d71fde275a875c5ed0c7a33c2874c1a121ce0054205835ea1cf0684872c4a70861438e15d82bd00e9275e81690e121b61d5430789d6a1c340bc4da87331391437e4da89c316a2272286ec079030a33a42be50db936a1fa44e450d98342434625384369ff71f3c7294ad3802a0d7e1af857c8aaf40b43c4435f82be06140a442039d7a0baa0d0c2030aae1e841cb839906be068402f4557a1a2080c84890d915a63c2c2d683ab04aa3fec2bd86c5099e155c1b58c290ee61a4c3008b210e8e1ed2868c20321222b4c3de90d0a1b3080c569829321a309547fdc69106d615ea6c9cd930019080e86c8ad31e1642447fd8015001a133c1014ffb9ff62b4c78582550af6052402d80591df63ca2101c20321a210c286ccad30526080c86750d78e621cb449f50d5936a272c4e481791379434e4aa831f1219434602e8f22a19f0a4c7218f22a1031d3c84050cd801a131c66950cb946236a42b94fd592de270c7ea89c8984b0adc61246a585620cac35282e4a193271c4e689851a322702863d0c713261cf44a350c78e6e1cd449c50c58a5a14942ae86fca15f270c85789c8a187033c82d89caa183138426850bf8dde2bc285ec96f13962eac49650bb92e200044a34ecd9d9a25227eacfd5128942e67c882ea988714c42c68c42a16f25947a7893aa15f260468c89bca137033c3ab50978e5e1cac4c9506f8e7a001282ec9cd0e8e26fa569cffb07563c2c569873f028e0d7c1b487a11b5215cc1de83bb0782417482fd06f1b31417680885ad0b8618c4724874b0f5d213e4ae8983137e24bc0ee884e9b5333a4205807495a72b4c3d083e10f352b4e6d48f0b1ff6425c56983db21363c2c569905d07b601ec2ec85ad1c360eac20b863f20be4164857505f8ab240b470d863f0cd242d482f89fd1b6e42b483bc7070e261d2c3078954a0bf26e4498905f038e252282ec5ad15a6105c70d83ab20ba41da85acee50a123cf406090b39f9e14a2858c2b105d12b4e8488f0b15a616b420b8e1b075618fc85590af8f5e418a856c00521473d948514db79b6e24d2855c7071bfe1d244cc89a1133a374c6fc4ad387862b4c8504b7b92da25a45bd896ea153257c18c8948a14f0cac63050a586423682851c9b70e76251a569c52f0786170c2ac855b001a30a47e888171bda202419280cf15a542862e1909f802200346c8509d8a4a35b407a84510075426e03d8ce90ae542662048458a12f3fec20b863f0e7e061484885c9079200440068c29110a20bc35087331bf142566e98cf121261ccc307509392f626cc4d8887d1331424612a8572a11f0754138508d8af6051c845cd911b31210e33488429b5336a45a78433081a15ec844c3690e51421e446888516f620ba842c885210720bc3508dfaa10307742ef504d85622ca26d4cb4f209a36a280ac9b7138a17c480a507f937226544e38985139a17c40df507d942a1e8283dc7390e5e26d283cd0790efe1dec4b6507992e61e0c4e350779372271c5bd89caa0e3033c83889caa0eb033c4de8747139536a65a78da90af541ce4e2892f1b4e251a6a3c9cb1a8e2522823c09b208d41c63a4899ea0df10343944e1b9c3625c43c189c4a01b40344e4506d813e03ec823812ea0d70de46e9878a9b5310cc21b80151b51) (ReplayFast.packedGroup 6 0x1ca48e9c2bf1aad459615590d99b4e246a842c21505293fb64468837007200dc039882f00ea01c47f689e48eaf3fb43ab4dfba1b224ba6dcc92d136a25146d389c29aaf01cc03a8071217d2c4e36489cc900345b44a84671848e0dda0f7cb4f03420acc21981ef094e14147ae8ebd1aae080a0f7c433169e0acc0d0863f0ce207bc28185590ec21d9c12a843121ba0ba43948cd3046a01740d681d3107201cc4178075003236643348b210e9a1f0422286c515f907be5a7843316260acc20b863f0a1203040f787291482180441788910d521ccc6fd41ef886614240608ee5169e19c415981a104aa10c486e8f31100207bc6dc8d9883df170c22d81ef0dfa14a26dcc671169e19bc1a381cd151920062d6850901823b9415991970b921ca40f78801107220cc41a8019112a2e2e2a9844517152006589863f16d2405c81690930e662002338cb4f08660acc0d090850a0609542188cd300ba19c451191d300e6092c6dc50b585660e2480446718a5e0acc31f8671216a07344468ccf105d42d68b28670a10b10cc28481a1169e2c4c335863f0182437412a823521c2105c3398fc523a600ec039889100ea42d42ec912b2109474e1598a40950f2a1c44251d18b1a263a8e7c9d5201a41c48184c17819e305a8e6d0172192471e18085b2a33b26344dd919d174907be5608331230607ba8e1d0110f553f8e34691630de12d3e5a78fe3214e1f3c3cd4fe3969e068421991c30cd20954218805b00ba129c8e38fe323821d842af876707f20fec1538077033d472e48d89551266369c4ac51c9800a46244b4891d1b4e24d28e3c2550862016c25391990cd247042818767148231828e2c575136541de83b8bce9bdf01ec6f751c3969e10cc6db82550862016c02e84a72385408e08883f6a03f418c80b901f2045470e8e085590ae615ec11a8df11c021764009915b184109261248690a38344d428451bf80e601d40388fe89e0b1b3478251bd82f225a28ddc9b71bf227128dcc1f5061146ae4dc89cd126246ac4a451b79372273456989c0a36b25c44df8ea712b946ce7a789411d4e24ca321c6431399292648c8a491265190e4b98643129146c658489cca35f44d439f8ce9235b01e48234c4da2c637d4626409586fe02528d4c44d219136de5a781a123520954218843300b6129c8cc91350e5214243128db6a35306845a791a9086546ae3548bfea353095421890dd00b6129c79885cb0b9244d4700905f0a1230843718db78ec21f02351c9691b6e1a8c4b551a785620cc48588729035a31828d2cbd11271468e8cc87289c7346844b889631c7225928d0ce7d12ee15144c3519fa33a26328b5d16b134146762c689bea3370bac1728349019946662bd8235198d31ae6358884a32f445c6a284cd08b546567769042994b26fc4d08ca51305464e0768d6ca08b25cc8228948a32331b434941b983721ca28c7ca8b0f4146364f68d6d061d462e265845a979f2f3c5eb896c9c5b24c4716895ea31325b40008942813f027c01b518792e216344b151838316460a803d007139546160c1852ca307060c2bc4ec99d9226528aed15d0f5546064e5872b1399088e0ac8cc680a7014c11183fc9beb120c6fa517f847245f61508270a2f700dc01c801a9bc3120c6f051798b6a25928bbc2b1065a0b928bac15d198d455e03c91570b8e15da8b9cbed061d1c0e2bb857b0b9233a22a1c99b1452243a29bca291221096638182590df514d629a899f132214dc48945358a6a261c2a189068d4f05743535171842e0fda8b7c7b707f92b6e0678adaa2db25345af8956a2d326344c38f3512e9425e8b48962a0a3414484b89c8a2d716344c3516986fe24e28b3c3f907fa0d2c6a1513d855e256a872caf116e234725a7d0e5214e44f45a74d478e760b425a7cb4f0cd52dee04c8036969f2d3c33590e5214e42442d681a1082e459c3d0873f02ba331c339839f16da351c82d8b7aa2cf43948538a84a2cb0cfc17451638d1a0a34349516186320c94480515f92d229ac4aa50e5a1ca2d3c335515d8d9a25ac5b589569fd300346148b21001e3fa4318515b8d22456603d82489c871b8c721515780ee1bc475a515580ee1bc28a5c14300e1200e15e8802a25b1aa40444b4f9b1618045a78255086243743468f3100b61b7c0c3905ea2573f843008d8b00fa172c3db88710d1e0a245784b4f8c02362c59f8435169e0174349823504863ca2873c6e703d618f2872c1a10ce643948a584170c7e10cc848873f228e16b40c3852f086219ac02d8d8d198e44b489590e6a2a707441725151936a37e44e1514f82f22552895c63f218640c4895514d85460fe28a5d0e50866105c31f9091228617248339089086219ac37381eb00ba2dc41278e1ca2930ad45205147a1221cfc8978508a28b13246744b7b979e2dea8a1d0910e7e14242e59046a28326e439689caa27f26d439d8944a27b095411a513b92de256c5b589caa27314a404c8d90a26f0adc0524eb58272050c75a805e875f07741d751358ae644bc2bd4eb59d6a01c2899c9a1137e37de5af898299ff33fc6fb41ef86160c2401b81ef1ad944c639f8069225f061c823512d8e5218a4188512b92de2dac4ad5127922615244c8512592e20ec44ae41a3825e34440d150e7a1c237fa86ec2550862129c2b950d9838e251a853c597167d)))) (q (q (ReplayFast.packedGroup 6 0x6dc20b863f0a0a3d747928017081a3f943348de120c6210c88191a723e137860298f5d1e4a06dc20681a114263784130825d0bb206047fec3fd0ec60fda7f2c0531eba15fc31f900b1be23f94678901703de31c41cc4f2580a615b40d08f249fcb014c2b589f10d2208fc5a74f25969e2d4440682c11b3106de02981b721a139ae14691e28a8f046c1fb424f8a8e093a59fc5c90b963dd40084a43872e290a0dbcb3f036e1024029857f082e18fc27f859721b6033c7358eed1ff939ae88b90f29a6727244e18c7113692cfe02984a7167e10da5efd07b1a66264259fc1b700a615ac20691631bc200442e58181142606847ae8597086b098412e87d107f906de02981a1169e06dc85384a7086a15b48878f5d16a2203416084170c7e2cfa5a8c2bf04760dda59fc0732112422a0dbc05303422d3c887856b0afe105c8f381b70e4e0b04349888d1b2208fc00c8f5d112e27545ef41b78ada0ddc11f8f5d167d014e0db8015081610345a880530ae5356631f866f216e2b044214b518f4215ec11a872906c62852029c1b7081610343ab8053002a06845a88d590b92172c00887031c02016c2e284170c7e10dc8a1852f0ec23dd484a8ca49ab32d442d681b7081610343ab8053002e00540d08d591fca105c21b805b233239ac33491511c363c9483f4e6b80ba016c31f866f03a6386c83f90771ff239ac80a906b233541de816908ca02b40b483b91aa9ab3386c2d690631fca47cc6ac8669204e41fa6acc63f002e00548d48ff9082e40548168e1b086e42dc02d805d0562074c6ac90fea3e7170c2e380109fcb102c00a8fe4a3e3428c85b91ef92e227344d0919d8e92001285bd0a3205a467432190b7200a46228cec7130c1e39c28b7c5c7223b156488e5063899e1bba7f2c4170c7e15ec11a9135228e380450a8fe50ece01648f990631bb242ac85191c8a2a30cec6615103881a102400b84170c7e2e048f84b51836e102c2bd82350b5a10343ab80530342105c31f91510b9217143e680111eea45bc33783cf2342329488184e3233a3074222897b16a225fa8b7c7cd0f820a34217804f0cde3dbc6a1916ea2a306dc20585ad081a1d5c02984170c7e47bc8a88ff9205a103420b863f0e520acc83f91f5211947de2c6894ea11b27144c1908d136d47d677b90370a2d47ce334901ea35310342048017108646a28f7c1b7081615ec09f82350b5a10343ab80530812005c20b863f23de2e0400884cf0b8647c6421901ea0fb0acc1c4834305013bde83e8ef6a3df103420484170c7e10bc02f9151210708dc337872906c644641388287210545463349034a0fb37e45ff892a85030dbc14083f8891b016c2464053836e102c02985729ffb40b4870903122a1014e0db840b002a3ff4029857b046a41f2336d0e10cd9479618e894e849f15444ba40539ffa06dc206840b03421d5c029840b046a17240088017002a15ec7008059049e056450a867322df47bc151916e80a706dc205857b1ffa08d40d080528cdb41c4776875523c9014e00a8e0102b2016450a840d0812014c8f8866c80a71f4402951f18fa20ff445b8f9f0c7947be15183f704320a528f5c699211b1b245e94ffd9ffa06dc206840b0af642343d051e99272071c49051e5938626d434c91509ed71e842178f6a9ffb06dc205840d046a10247fe85c9002219ac8e7d0e70ce53ff60db840b081a1d5c2bd82351ff9459e75e836e9ffb1034846863f1ffa473c00881a10ce60a8c8b34ffd882e3ff4870902d2022356409f842f00be19cc0d082a522cf1f448b3517d871608dc8be51e3851218f28f0c1c71889421611b908504e142361b18728a1070a0c31e503383ee47623abc2351bea458c00841b7a1ba1d5c5a78d9d036d3c9682c844c873340cc4dc41ef9376271c4bf899d06021d720dbcb4f036e0e64756857b06c608d43ab81ef211a290484185c9001e1ca40d681b3086619bc02782a3069a3c92841cb4f036e0e64756857b06c607bc8468a410b5a105c31f9035a02240d418087ab20ba1d1c4dd8b5113613d9e4ac899d097b299448841b787322d3c0f781a10f4206dc86591e1057e3d9a0dbc4171d5a334c11a81b70b92420c15f84bd001d06de75682350b5a423415f8d6306de09040db800f0996133c2e1863d2353402c895d011235142367568cd3082e420e31f8885106e224439b9082873342448f18757169e06848f3912b07320e5c3cd805f0f921d8424e908ca25706845a791e723c644ac0d08b4f23ce095466991e50c0246fa8f1c7a1212206845a78d5123d244ae89585c523c620cc8f58018a3db0db434951eb882e18fc6538838a3d306845a78d5104aa334c2bd91bf0c0231be6378692a3cf2da42b8867099ab1c9c2b88cd49aa30afc6a84c9f85820d840398c9ea3cb15ec1b286928ce30afc33851e38b960b040a3837b2199473e2e191ce8eaf1d5c33551e18ae615dc24e813f00bd421e01b803906260c6418788948eaf2d3c0d090871b1616fc3ab82bf048e003c8efc14506ed1d5e8438601169e1d5c8ed843323bb0b743944757a10e2d3c2df86011b1607bc31f90a3086609542188f3119a608d4349888d106e00e401b836d019e1d5a8edc2c10e5144ae6c581a122561b6c6a28458a10f2d3c39f81471ffe421a8ecc4cb099e18f2843c417210d475e1cb87a0a3ab) (q (ReplayFast.packedGroup 6 0x26c44c58beb1331388e4c689871c4625d25dbd05f00222eda924c3d70f81491e2e28189030a2d3c2be524586960ffa921c3d30d7e01ca848d091248315dc823850ca47f24d491ec87912951d5e30384850ead33760a38cdd05f931b63048c6d0d1d356602c8d58a4730d1491c812aa4770d14097923984420bb291bc3cb0b961f1291ac3d520ae00440068896a46703ac01b47bb8f763d8c2be5225847e48945098888a463165c3cf879b072a0e9425484a1245f44d428644618bde1182916ca050b3a48ae50f879e88c3299c230860ea453142428382790e7d489e2aa88fea44b08fc17e52238b363db43ce522194421e4c15283f8a43f1dfc3d54cbb887232ea90ec14700e91e463c88506a43728143d04f0389921bc22a7c33f073e166c51081d1054a47fc2a782e5056a07ec147828907f21e4c13847f3873e0b9417682b5073e1e8435c8a050d761fcc05e9135090a1ab23f9c13f0fe63c0a884c33f073e165c510859d03a2442278fcf1f1cd1486645d8f8c8d6b051c16086b4a42f3d2c7ae52158aaa2452909cf9107ed48463758aaf237d483e0b0816305cd48360bc8992a41705e44d05209857e0dd2758c18d1d61481e1458370a40b138c4a75203837629a2900c013019947fe19f81d1044d47f65f791daa3f70ccc55786eb22f547e62da8976991332244bf4aaf85762aba8b3c08701022374222846c87030ae41dd8f6f22cd0c161c083048e870ac418446b581761d0a359c5910d66145a1c0c6b5070235da8fac075091113f60dd84fc9f8f005c3038fc68397072c11e8270a3e3007423751e78c0e121445d51e388fa2da2779c58d112d327e1608c9f1de60032781c2b31e06017a8e2c145101a420a8e1c1470582327c55f83770b8e091400646bf8c120afc35f51bb8582327a7c6cf5d1f1946ae6ac805ea353363c49a4edd801a3b728b7c3a50f410c161828e6ea2cf0dc41b7813f22cd22fe30388be893312643075167847e017a310c033006218828a8ca211f19304e23e84ac8f2318fc20b8c130f21214612f8850a2873f44185511781821432887cb771301440e0748036a1ff030c17641e3a1063d740f150f3926e0c644a650ed92720c644a742f786360bda6acc0c91ab104f609e85768eab27743aa50cd86460c9c47f44198832272a855c4ab0ae5369615c8da4a1073d742bb506f930616344ba4feda19a28c2783c36908fe15f217ec2c105f93aee24284150d1a13347f14dab8afe1e226accf5d0a1935562bb8573027e11e402f4c9f828e28c440683710afa3d740b5849f0b5531be1a08d54901300344044b7585723aea5a7cb610a5913de0088d6d09ed10d63aa875f0e5624bc1938914811b141c046850c84c320347ae41b788fe00420d0c05d1b5504265c080f880a704240db81a116ea1e440848053094e10dc2cc8255036e15f421a8d8d0a0a10c400a814902f601dc03c8efb002e124c7c385971eba068420b8b4f1426098412e8ffc969f19a431f86ef2156210c6ac91a71e0d10d63c8810900a6129c21b8efb04aa06dc2be8431002e165c7ae8505092619a42bf81a1082e18fc6378b812106327c81688430cda428c37290110f1246ea084c053094e41bc0d08791036e10d47f087c7228a189431686e51e22014c2538fed169e005400b801104a215f409c818300be1ca433982a502120b0c86dc1d11f2209c27f6d0e1082e18fc2be814521d92e466148c6b101119b600881450af910d602984350b2e434221ac1b700a6129c0d08b91169e0054205857d02be052402f817b0cda10d4509466d894e124c205857d02be363400a81491546105c31f866c9723095486d8791036e014c253849309fe149483881a11eba141464f84170afa051c5c88727081a18147f64b918c7e447c336479197221e4286dc1b7199142de4c3875d12e9429e491899b133a25440ee8d0ea12b3634296508d819e26f43a7895aa117136c4ba5035924207744a74b91836e06843358b751721407e0e882e8972319ac0db8053094e124c7c385970b32105c31f8b91169e0054205840d0afa052403c8fe3203d2e4633581b700a6129c2498f870b2e068420b863f203e3d745c8823f1425327e10182b304be459a5c8c5971eba2e443938609101a051c8df4b91a23e08fc2b7848316a2203464f837293fb15444bf41b7836e1e468688052836f014c2cb8f5d0a0a166427f81b70f22171c2e2856d0ad6129c0d084170c7e124c2188efb22de14a400a80170e52458c808902d206a19a47358b910ec641ec84590a3234e3e4417681bb0c2627f44dc508b854239ac81690110b5a37fc8458f9105860d5c36291c30e261bec84687e909b6260a846c927238a25ea845d02d07ee09c471281bb01e227f283dcf6f06e540d631f85ad20691e4602984a720de1e42721c9211bc3263c4c58da7127136de4bf89bb17d6263a3c8c053094e10dc6f081a1036e014c253879108621f3459f47919bc2014c7ae850509fe06dc2e585c9034215b42b584a70afe41ec6db8015002e103400887290cde390c845834703a20bb41bc901721261ccc3c8508b85860cec670507b901a1c9c88f880d0566428c2188011046e0dcc1bc8791a05a1e4480b4de180a6129c6f0906f8b2e10da80ad06f23923f9667e89390e7224fa792c7cf1665378602984a7086e37bc02984a70926) (ReplayFast.packedGroup 6 0x2c22853cbd3130938e679287cf06862cd41cf8b0f14423e2413dc26d1e96429c17240a1814226fc33589b104f618fc4be84db0d521f345fa87be84f702844df896b136209ec896894084f702844df89b10d52270471c863f0cde09ec4be830116ed405e4df901712d5429e04e80cca02f467c5ae4e39814235be4df898d0e6a05d2534c91f2552248a524cff3214d23ae48d884111f9212618a8321120107be49a8d6f1291028633580a114d207ba401cff3149107be0f7866b10064a7480b41ef8142200c0f790a311d621225e1c0530a0d21264b488490cd523ae33580a1100607bc85186a9178638e44b288eb127538e631f88491296258422292991e9a25b2424c7cd0f860f2c4249090978719ac94b88039006229e4db8983139a336c4d048038cd602840f791bd2146200c424c57f1b69200e2bb9091046a04e40a182550a0e1d8442440a181424a9c71c40a190062f0c0f790a31a860284453480383de428c6a18803219d350e6a190c920ee05e481b48a78cd618fc45390e38aee15cc5b090c4a19f2d8c31f90e3114e41be5b185730e522d84304852d1fa600da453d0cf253e41bc9479037114e26528aac3151b41200e2bf880322a9456e7a7893ea2ab07bc8518d43a05a4324636c51720ed200e5e1880301412d3e36689cc87671b344dc40f380f24552050c66b0afe07bc31f81a1219e4a243b3876101e602820dac6091e7e14b41d984cd22b503ce9508fc70c1246fc944855d036a120c5b0849f01e6017c44f8fe902d60a8c20041b5a512157479f857d0a5a057c6a183b3075243bc1fd40a1a512157402092a11f8e1ca40da91bf1e5202845a741b5836a06ac63681b10d26132411382870de1200e3358bc30c7e0cec40150e385760af48df48038afe068486792a11f8e48444018609237e3f4c5b083b3099a3c8a401c72920a6200c87184f6a54312ac36150cfa53e37a49478995191332044dc4bc383de428c5e18c11a0b241225e1c1ef214619ac8248747201626544dc893112923b545aa891683df3044335866f068e322495581ef0a0e49543b087c283df30440f7866f191219ac1a392ab254240b470d92a70c7e15fc8678bc3202d433e4bd89551332433c4d952ad8a020bb2950c66b0baa0d1c9538d59203e4a84038889100ea01cc41788152482498c39987791b553226335866f03de304431f905904f6386c5348cf107324ab41808c890eba482a956c98513463df43ae427b8cd60d1c13d92ab84aa43740298573085e1b0c2828f4a84f719ac53483471ab24a8413d901fa22e0adc060901f1eb94a8645f814908bd4a468af89b89efb0c0436389c684f717548df41ef856219ac1988c1103de4a9c39492910d7a2fbc0298d591efa182c0d981ad14ea09ec85883d9018e03ea7bec2b10e5205242098f7d1e7e2b02948c2b10baa379c86e92910ec2142c0608b7b007229d2948c7c30f7e317c37092a083df4a4435e80530c7e19bc0f792ab202d07be0f792ab9d221a962ca8f5d03a21a920f7ccf120160e640f78179130a268c363875ca5230ac419885d52522379c86e91bf222e03047ae81d121614aa643e892aa547263c4ba887d130d304671c92a7182227343379077254e27343668971254646de535895c982338e495391b713721b344bd8c110cde4a9c4dc92a322bd4a9e33592890ec2491e3e192830f7e491c62d829309ed4a965bd8c60a36f18fc0bc91b71cb22652951c66b0baa0ac43948607237e3f4c07a8b6108b629d42be8079042a411c87c52a187b22fb46b68a74a37b46f44b94e398c7e38e494fc9b7132632964d0853113061094652529d8f9a1f0c3df86e124bd42de4e6902120aa2c2271cce39216e25b44b18e9f12d14a6e608897aa16f19ac94788451c7240b46788e1b1ff218fc3e692970f7e3fcc3628ba9216d38e69478ff90cd64a6c4b1896112d2109471c529b908a4a6c3e687c30f7e0f241e586e1249f0034927529b8f9a1f0c3df83c907961b84006800f0022498c41c88ab112d21167fc884513714a663e687c30f7e0f241e586e11e4d4a5e3e68b2a908b1de44228994a51f46840bc897b251e262a94ac9b3141e2662949c77f0e49068e06383490abe068a534c55925110256156809489fb33fc39244fb884a29a427e84faa407480c1725289a512149a948c3310baa0ac48d387291a5e181c5bd4c898e8e47e4644528f933240745f5528d876a26ca945c01501f14a262928b611e7d4a1e2cb8d1ea5071efc94187c2a46f49b491b5285862a2512941cf4318653cfe2b98f3f0af94a065b1914ba29615da93fc3c90796202293ec4c90911220e4ce8883122149ee2cb9240a4f327545ef9042a4ef348c3d0527587ae1f1a0a4c079002a11fc0a4857c93a7033c4e95273929e24cc5b2890089331f2c0824495892a1262938c1d122ed49be26684c9082a01d2936c07900ee1bb27a1c4cd1e8543d60d085769c0b381487a526b890622ea934c3c70f8d499e2418da2a4cb05fc0c4812ca4c7003400786a9105d498619f81cd05d905d64d8896b233e1aa40ba4a2788fa289a92fc3c9079630a292ec2a507ed496e1ea91bb00e149660bd815920bd495e24f857ca4ab15dc2868185208d48662419218a4a72974496525191d2459c46a524f801e0044417524ba49625ea130c56d04c149368e889c4a497))) (q (q (ReplayFast.packedGroup 6 0xffc15e81171bc9048e2e585c90b5a388c091928312c92cee4b68e1b12e2461c5ac41238b92172c711873d0f9a16b46988103069e048c7de83c90f820a1c37183f906f22f047928eb316761a5c5ab8976978326743c1873d134245ac34d878e82470d3c39e84e3178238dc3378df7069e33842978e370c7e3c9434b87cd07924adc15187c102462fb41138c1d03761114533897a9bef228c9584bc189c614c45e08df6a4bf0f246274d318f9a172c2e485ad1a623c6c59a8e25256e1bb43e083c724be3ef295bcf251e361f341e487c1050e0ff4545861909424ad62bd8c211429497e6f68a651c9134c67fb8d31134245ac5ae4d318e7a1f342718cef1852497c3e08bed0dc627144f9895d100e0cdc6984e238f9a4abc1e487c10d8a388a7d0c2ad17823e844e652b3922e28a44af52af801a004495752b1801a00440078838a55f003c44b52ab8c821b1c21e52a78d8e263a7d0c77f1f414a7683c8724a51f005400b82c2a507228c4b04bc18ef20ab439b8bc0a4c713b43925247a4fe1f0a921c175226326f44cf8981088a264466289b4860b1ccc1825045858244c25b9c59720890f5e1eb8b729b0706346c147998f3236727a4c39d1e91420632690809fb7033c5804f8f868a3f6a7afc6191f1d3b7e1778f5e87270e4c76f4a3d8e9a0bd407080df1479055625a8154a443349c27044618e7611828a3d1470a0d46ce82791b2993f051c64f52118e922c228ffc7cf254d409e3d29026a3a71d2477151b78c32488221ac0cf086944c639391d285030ef4140506d830641b2822d13120cd3fa606790449f7700447f44b738dce2dca7cecd6d1f75360e03b8d828f331e647ce4f5780ba3d5a7a4c0591e9138ae3968e2a9d5f0cdc7574805856620125d5c2c5175536d67b28db4993b033c64e51af8022498a83ec3bd20f945d628291aea22b181c88a5157819e40c2736c7351cd93cee00b8f3a9e8317147a04cd7819e335a42bc0cf10ad448e3719242a20b0a948ff4f7d8c363df2867d10516c542de0c69122a0530ad48144f8f84de3e3a5dfc605177d3e561998f9499cf14e46734f5f8e963d7a3eec74b0fb93b7e1588ede94f3033c53c4a0d87d228322eec1f50bb92a960678aa48eb7033c3ad4759819e1d6252cc0cf14b1279606789e4a0cf165c283504d8656413282ac4cb20cd3c5e03d8f169d9714147654e7986c645d2111c7a520a905ee0bd82229a4f1e94693461984de39e20bac1751e361862837c9b1202b26ec7d7897c9a3f27044e3887d1309150e2a18956982325ac608896499fb1284360461982ea1f3c30c4ca3937227044e38f7d0d32429a609ca0f131d213665189948c33028438781751a3e304c0508cfd0c3241644269014994726e44d189c119462612711c98b0c82388a67ec175014233f45e28e3899fb15fc609905902ea02847f28cfd0ed214bc0f75049a55e26e267eca211e4a09a4136859b15160d349108cfd0451304e0ba80a10f921da49238c130ed53c763e692469dab192c326891e994b116c5484b8789de2e1a17bc1dd05ed3046608896c820b1f340824c13869e158a524c99b124619345244c118b6a30523b8c3510ee12d3618b8b4c9437458c5ad8692909b0d443b5420d83ba0832401c165031d1a8e198876a80130c840044399837621320bac0a102ea1f3494b87bf0d8a0e644b889bf132626dc94e895d0bde19043b58769036a4a0c157831306860d3448a88031bf6212a1ccc39906260d0c1a686a31ff2126c2c68db50d45126e4c589391b4224821ccc1750f9a0e620dac9bf0c82157465241759ff205d41a1834d066e30420bacff9036a05d44df41b589361c54805905d20b21d1c0da8ed5132a252448b858d16c9126e7fc8f1d209241bc4b889cd169e46dc4b890b7139a26dc83b898317a6332424d869714362d8c2b98c132422120c8ab83c31851286e82a81a11f8e286c90850b7939a408490f506f9e3a46f483789b9225a2522837d0ab0b1a46f47fc8db49e3b06d486790b6836b3fe46a181b521c60ac483741b58baa06849508fc7237e0adc39481b5093e16ac7c88f1ca41b16cc4cc50cfa37a21169478844a15748344c54c338136056c066475da042228c4c1439981421daa082c76b069e158c3b440a18cd6028408286170b2e1d8428485770a0e056c0298a05235d0d7e4b2875d12c10416335839901421f243e18a071e4a041461984c90ae642ac867835ea53f24fc34c8942a19f308458ac01524fa15f21ccd2ab014219ac1cc8b1521c64a243b387610aba0104510859b1e4a2a2c152826d2442089c67ec40121de05fc52b4ce59e4a1f3c0828ce4962b19ac1cc92ab20b22c5487192890afe14bc2ae8cfd219e07be94f81ef19f94abe4a489311732245a955c66b0cde02841cc8ed525121d8468f92a7944216742cd833b1e4a2a2c152922108020f140cf43998cd6028431f92a71e360e62953c66b01424a9c4e0897d25533c943e781050d2e0c045e952a78cd6028431f85ef20163c943e781050d2e3df495389a30eba2612953cbd312c247e490f529f800a25aa94cc931233f369c4e347238afe301a0f7d0cf000a07bc4b1891d12c2240c2128b990e46342a67ec969127e26e467e8000a19f1cec39c8938962b0284335866f0a9f0d1c79287cf161e44242a78a21162a047c7a550c98efe) (ReplayFast.packedGroup 6 0x37a43c542999e3606d41da81750b8e170c19b829897334abc76e8ded102e2e6492742999f760f0c3758299237e379c30384852226344c8cc8e1f80b6330e02c86c299470a4434a4bb187da104a50cc55d0a491d7643988b111da2862208c86b1152239450c43b5876a10446a14037807600dc29645a7912e207c4178895106a488c41b4411876a3fe40da88450822170c2e390a088232ec41dac5a7036a1f3c72984110f320efc78d91fd01f20ef476a83b5087214b42e191f3001e39243188edd16423a2c44243b588223b542d38f1b20b2328c18090d920de387c1da897e882306d43ae8cc3071240a47fc8d43214e1042661c1b50eba431c2d39059198616b4853912a9097251c4ae82ab128e257448a83171095429e0da85c70b861d741e790a181223eec1de8245238646fc303848514261a5434b86c52142163428b90a7137142864db8bd31305330e0da875d1986350a75dc07900ee0514038866d0496127c83d4cc3836a1d745d8c091082306d466485a721c6344c20891bf2386051c1df83bd157e13da208c4111d751d761a687cf1e4a0e3c47d8e53144246dc152875c8d430de435045a78776169c3cc82b9066e06d48b486eb170206cc5d28de71a851e663e7879911f5169e0da8337159603dc1dd86eb22d20ae47478bb119862abc4f6917b08fe11442be8573027e47fc2d584a5094e134445f85a697d703c419e8beb1d1d104e90383748823104c20890a0a4470aac5cc5037932624544a389b7125e00244c146a19ff21e346bb924d0d4240da850d0c50af9024615f809097630cec66190a10676330c5d8520ba41625d42a48904a41715142a989069d5f14942938b611d5d453e1a8883a958329d452b8ac0a2631dfc5854ed59daa24a4332897c9bd715f46f585769a873fe46a1507da0fa26e280acda71291350e83f92831a860c0480a4bb18b86171c28f89ed176142862e185c72141330e15c83cd1985436694689b0a0fb4a644a45035926643644ac500f8f4212b47b64f8592aa1a644ac4eaf8dfa15f26fbc52516c215ca525c26f149536de25484369b3748b48984d318f2e3db423e8cd297d7295c1864ba5806e00e41864775a446447a0dac75300aa06d44c387750f9a0f043e18b8d229e17248b589a1174a34c2467c163033d1dd60da89991346266c90592a912ed1d7620083bf113d12f66cd8850871b22ac4c241b58ea601540da8c3907120d0c3ae87cd0782301483e83f9043e3ea20dac75300aa36dc3ae87cd07821f0c91b87c10b922fb437688cf050e2e340da898d079e24e44c5899317a224820dad02d0f9a0f043e185ad036a26ec3ba89be836b3f940da834f201e0e3466084bc871b163475741b58a6240b43e683c119c20fe41ff838d033e2fac0da877512fd2e361e087cd071e23ec2cd884d9f361e623aecdb7109a40b4422875d20222e6a426c75300aa1f3c47d8f25144209a47c28db7109a26341e7898b131e265481a8641171921363a980550f9e23ec7928a2104d236dc298884d0f9e23ec8058df7069a496c3cc4df78f9e0e3c805925b07f136de3a980551e364a743e683c10f8636dc1bd914f16ea16b46fb92aea53b3c6c422875d0a6221340288f0f13611d76422875d137d4a6e241857a919f0cdc4675293981a25f23bac77517354a0e4d8929b136d496e1d585b506021eca921c85103a609ac17e4845908a26320dac1b5136d292e36192a11495444e2428c4d1d76458c8898cc8a46b334c44452238ade0dca57fc64b15fd2dd61bd8dcd21922c82181c9ed002235b47248b7506051eee3dd8694a31b2034125516985720c228a7c5cb07aa1f0a899c1950bc92ec615c8bb0a263488c3cd5123985238e61ea90c886f738e4160814706f543260a2867100ee172c92d90ab890a19b271cc6e3048a448c3038e23890a1a526dbc5c91b9a120c3708a010afa06849508db386d61a426b7c3d32469344e0d092a0989f1ebc3d583ab0d8a1afa5e0d011132a27347038ba89677482c4cc4a8fa29e2572422d0ab1329048e3bc877f13990156898812300aa25042a78d6e80ab36cc2a78055108a2f044b248458a9e015480581750b5a2a3c2a78844951f27345a7921e80ab153c0ba85ad0b92172c3e690c900aa388c4b886750e6a2cea2a7c54f1c71015602a87cd221a43246278d31134245ac3c18a8e989f14bc3e684e322661cd427187791146253495882af1a260f246278db680ab1f341a183c71e1201548c650c98f9a4abc1e487c10dc64a8a6d9c175127636cc49c45378a6e25626d9c4e30b5a14c46d95017857a03ea759c98f1316422c9554a638672298a091c1231322267c92189bd0b5a228c4c04b598c9627ea091d24302463acc5ac4fa18d2e1c125accb59202d3ace78d8cf09c4725b492f8f269a63267492f8fbc96b317bc2d68b59133217bc451897a96b31c7c2d691688247490c091898d133625ac39e84e3055a2d644e0900b25252d662e485cb16421f341e487c10dc626ec4c68b59136130464be8faf13612d665be897c8247490c2d6812320162d644b290c913452d660918b5912e62f0478d8c10978325cc36685b312e12d665ac84e30e7a048c80582ad17821cf47d04bc19e364a725acc123201616b44b190c91329048e2e485cb0f9a048c7f9874d066e0f1c53f8fbd0f822fb41438309061e)) (q (ReplayFast.packedGroup 6 0x5d46b185c70ae21ca41608d131b3115c6084823b0b8e2e04695836b02ea06346b1814513fe06040c580790b5a1a8421c8459081e08d42bf81a125421a3436285bf0ae11a86084823b0b8e46845c08d2b031a05141b5867102ea358c4ff90c7031601dc2d686350c721b140fb83cf0d4201c41608b11014a1a2405382350afe210c72f8bb91345210e5dc89a08d43121490384148ae3010c8d090c70ae2397c4c989a1206e2ee41a78be08b7f0f3c16b8d2b0ae2397c4db8cc5130515c64d18cb913090dae084823b0b8e05d41b58079002e1164787436b82ea042411d818d1ac6060403b836b23aa323c7fe825d04950dae084823b0b8e05d403b818d028a46348228d6300f227fc9028439081e468411a857f1f760daa11dc23b1e3604240ba85bf0ae223dc007457182ea042411d8f1b0ae216fc65090c70d424abc3188c290b1a46bc28b46a19e3616fc334906923b115c692b912b1496176211dc10902ea15c46b192b507760ef42b690bf20c608ec265884324ad15c60ba8fff02ea476c35e80530cd24044084907f20ee15c48228d57028e44642e190bf0d42104a88cd07f202217646f7911923b236940fb4571802a27e400885711f9e17622b8c3bd1cd610542b8847920f5476e0ba8fff02ea042492b91bb217e476c588922c970b2e144e652578996133c31a506f9372195c4c24d13890a08d4689868d00a618ac45f4a4b8a3a115488d45bf8b7e1b7c12286950ae21214525906ea45b17647e7912aa40f434411a518da31a0dda8fec287050618da8efc9b916fa26128edc289051a18da8e1c24b05f945ee49f899912aa21044865069970207da787c2bf002e004c03b83bf0dde45ea783c6c912fd3b1e76389b898cb369c48f4bc19a3a12146d145ab828e3194518436ba18e2f02084c17506d601ec08486030c0a180403a8147146215f424f8f07034216ac125816b05f93c1e1b5810902ea18143018075028e15f4518849f0c0201ec7b682fd1a72367247bc48311ed3bae8169011218e41fc3c4907691ef1b7452d410991ee0422639c4c9098a2efa11dc2bf0b3628847b6823b06e904260848c7306d5327e229841498e7476c3948f0700e90dae0ba836b0c023bac8ef814718cb495c639436b82120dac1df906886d704240ba83bf077a42fc0ba8c650212327c0a2814706d63c3c5b18d131425327e0ba8c65021215f42bb849f090a344c2d5905302d2327c0388f0f806e3c3a8ddd12b14ae294431b4c6582ea47f408481751ffe31928bec2930ddd31968ed8c650e522e041b4857d1e36355c20791c305260a3c31e4c6598da1ca425f83690b3a15f4632840f240931b601c803b0c7112fe2b98577028a44ac207803a821305d46b191bb1dd612fc636807908ae1494296855d021131b60ba8fff02ea358c25f91bb1dd631b466492ab253215da636d1bb02ea4aa4689857316c619f435f8036897f05d46b191bb1dd612fc636928311ee45f28ead011223241fa8beceeb02ea355c66489f988a627e2775c88902e931b677581751ac612fc8168ff90afe31b27ddcee720ee31c494a4eeb897e05d46b191bb03de344c9034d638f32130e3e78aba897f05d451891df1f7648b492d8d571dd615e409f92b50d7a4114808907f086644646b1836f0476017c25684c3097e18f288cc6a120ed43964bb8a0f12fd3bae03d84c921c611d42628bbf0cd23dbc775863c9dcf3b9c4c74fbb946205d42b98577028a439485f8fbb23a93b9e773899c9f773eec95a8d55081e0e2c8ff836f22321af48be50e58aee051495a8a3121ca05d295ac7cf11f54aae0d08d571f9e105424f85ab10da39ac12552a9a37607bc2df92a38022003c01b529d8c06181401b52998e522e0415f8fcf21894a367fa89cca507362c3ba8d12a4b701ec03c81b70ae548de49f82ab12a9429e4ca8985214e2522916ca310dba2d8c35f807498db31b483f52078b7e004478752058c7218d414886eea3ff19a40f58638a1cb2d8c78742cb85964392787c45921ca1b7c957863118523c3c92751fd8c02477c2cd8c731111477e0ba8a311111470e3778842a37f1b244c751b792fe33144d941f18c6e07c40d791df1ec145ee31e90e5035e477a3bac59b1eda28842ce8a05047e1dd28a6ca0f12b129163949151148a1aec3d048898c0a180c37a8889105e47ac41c4e7f931626644dc901d1cfd31965028c64a25718e45f68634807f19a422c803f2191444e00b8b632195438e26484c50c69436631b84cd0c71432622c80390c71429e4dc89310012245a569c64115a5153e2a78914a14311e4256506f88260bf415f807296230b04588505f84da075a7ddca31048208dc6aa80729dab0d348a64d439f7a4ac4590887d110933960208230969b48144a84b3b9676266a547c2ab1699153e487817912190ed64af8a8f12ad07be0da8145237619c403841b580ee01e48554175836a07bc2e28b7f02e90a6603c8a3707aa432493641ef853206d41da81750b8e350c3e78f250a9e2cd47298fe51c4a339482c8ed50afe288430c826908020d3490581ee9dab1e7c1d08cfd256933963e78e53166a171c2e18a7f0e1e147c337842923fe47cc82f8ce50af50a6678d8ff9053241641da81750b5a211476a8de90b1a1e248ae86a913713b5682c8ed513993c064a08f0112913b56111915c9d17) (ReplayFast.packedGroup 6 0x420c1598f6f054a4112098c5c90606006433981312132014c3818d0921ce2e32098c30300323bb42e585c90c7e04c467b8237999e493a098c0190b96172444483d3046e0a54039814702622c14283429580320f4c11b808d060619cc0f586e71dda383c31f860321ce103c2bd813f07221ca4807836d0d2e0a5414b8e791e3b435c8214e79973e26021c8c6bd095a3dbc151908500bd08de7ae85950ada08dc83d430386060e44669c57121ba095478e43918606105c00c85c90b963ab40f890992256180c77a839119a601cc417888d1ec219543db879b21112e463ac8d328477180c11d43039cf22e442b882ef1f460f4415c86e5238a0c0a529d24f14a630a25c8ce79172241a63e592869723006473c857119a21b942d583c120d202344ff857f028a2e42834ce790032334437286c5205a15c48348577028a4ac4404924f0cb62dda834c3c11cf2006466886e50b5615c42bf8f5d0b2a0e2c5c8814520f637ac2be880d04ba103c79d904598fe15940654c7f833631fa5c8c1f100222e4281fcc6b185139e681f8e790f9623ea73cd03f078217242e581f1205a2fd600c85cb0b92143428385650242047405d8e7919ee4ac47b0924f0cb6136c5fa4e7980e6180c689872923fa15ec73c83f6a07f0f042e485cb03e23d742ca856d04c241ec39382c1046e2e348644fed936a3eee617897a9e4f3cfc2448deb00b6363268eca230db61804048837b05822ce468e8b8d215537e62e485cb1bf13c76301823b0cd90e462ca85971df61af4029912a84070acc101839104be0dd2787c7c7030a37ac2be8ed5881e377a6f2c60308b136ee15d8a409a87094484743118c520c32012c0250621315615c826097df15dc5d3c57f1c092e362e485cb00212dfe20490dc967317243708483243215f4303921c964b005400b82c31bcd29a62838a4984aa470214fc239053e0a524f0c55f1dca031c1a492170abe0d244f080530edd213e399899881c7192c071483984aa1a4441bc2551dea1a5241ac55f19591c0e77a8052800f001c833435f8b2e48c43cf80071b761432098c7030a1900663e68e570032394417b8011001a27b40078131007621c217bc5c915e904c63e680191ca2393c41a8e57009e0044006800f1bda3b7401d8de5223a39247de875101ba0c6c09887c107560f045d38f268263003400780111852221434d86c5026231b431f8b77256104c6007800d002218949278ab11b4e20da00cc8351cae1f3400c85ed05ee01ec2e48b7f16561f0c3df8f1d01420eac36286e109922ac46028e1b0afa0d340988a491672213c67f835f12d62c944a0435f99fe40fc7f98b2506bd0bde17b80191cae1f34006925f17dd20ce34d8b7685ef395c3e682f70b922dfc62a42f780321f340278e5705ee20cc1e487c30b8a3b5441a866f156229a2419c00f106520d63e68b8d0c2d20ce008860a85ef006472b804f0f9a1824303925f007601d441a8833223a37947de889505ee1efc2d68b8b10710bde3038609105e19043e681db11221aa43628b771071006672b87cd0e52006400982bf05ee003c2e48c558f7e13246d742f78f9a395c00c82f70e520afc30b82b5009e0f246a187c285ef497c00785c918a900663948e570f9a006405182f71e1e172451687bf0b2a2c52787c7cd1cae006439480a305ee0b0430b8c99002a013c0068deb1a87171476a8a68957b1af402942f7a4be00342e48abc8033395c00c85c900ea11fc5bf8dae80331ca472b804f0f9a37946a1925f00222c84563801905ee27b401a881f069a3014927863f0bde4ac44fd86c50f820f0416185db220a11f412a91aa85ef39240278ded00222b1c00c80dd0e9e0aa417b48e38a7a19344714de59cae1f3494b83c7066e17143e08de522e5350e72b804f1e1e0d3467085591daa00446a14ed5869a1f341e48ed505461f0c1ff81631c493c3e3948e570f9a3c3c1e487c30b8a19bc55882c3171a29a6849902d1f7629a44944fbb9f76297481f4fbb9376369c4a04f0f9dba00445908e492102221272bc7cd0b96395a269c6df09a53bae36e92669bf311648954d9983da0cec6078d2c9a732584332891c9a27438c207912a987336dc0294a1988aa286465f4aa1954231825f0c96312c225a44b684251bf12ec636f8694967f00ec01c807318da18ec30086ee829315f42b9815f0291292e0848a4b0b962dfa525c10902ea1f341e08b8d16fe3dd459f807d0b924abc007800d110a3fd46144889802e003c22c86e716e107c630282bf001e415c37381f0908700447b0924f256231b43628faf0de915c61e98f1084771b942298634821305d4084823b0c0618143008571028a06341b5457182ea08ec30086050c061c9c2b883bb066e46e45d28147231915c60ba823b0c021c9c08485710b8622240a3800d077a104c6b191d48ae305d42b88669047618043028603021237bc6cc8fed248615fc61c8eeb1e4a0e3c69c82fc8ae305d411d86010c0a180c39381091086170c2b8803b0a3a3f0c0a3876917621dba421c1750476180430286030e4e04242ec8def1b32132c26781471fda18ec8c681f7069a2aec71b83e10342470a350c1bf12a916fe5238cd28ae315c452b917d0c7515c62b88f610c7601cc1448b108ae3418c1468b1100e50dae03b80710582463211dc109047606340a2836b0ce2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1cb44bd8f351331084e4be89b10e5a07c633090428263022c00c81f11302270c4de81311a322722098c1f10262022c00c85970aee15cc5b090411bee14b42ad86fd030609c42cb85730aee04fc1208fa307a2353c8a2827907bd07c6098808b0032084c2cb81f1051a4a2429781e2851b0064109859703e23d74098808b07820e2c6a2829903c614bc6f185250a4e465c266840909ee0a8428582378226408a109c237011604c42b98b610aee084c6fb852d0ab6060c6b686fd099249a2138c25524f5084e00c81310ae6022c109425193b2410a109c255042509061b28a4d0f4108de04581310ae62d842bb807b00ee33a41e481f11bee14b42ad8d450f861bf45f6828d24820ae468d848e83e30064776813120d2022c0f1c9db22ad06de06382ec826317142d6808b0032276c5b981310b961714045801904a21cfc0db89db1dda078a0dbcc21142a49dc70041318032022c4ed85c50b5a2dcc00c808b13b617147768251082e04c4870904321bd04c600c808b03e206dc11b8251081a182c12089db0b8a3bb46a7813084a3022c00c85c50427084c82042378b9617245c6800f0c15084e04689db1dda3c720f8c5cb0b92171485b83d320ae33dc5908fbd001a2a1c95841e3a2ae41020dbc0190116276c2e28eed0e520acc098cf1d2081022e098808b0b8a3f8410986db0c0217142b89219146e3e72098c08b0b8a06dc09886e50dce078c2cc8595176e08dc0f88603253a08ee0a18dea846f06140c48b151bd62a8c00b8fce83e306dc0f185971c360064045902d21c204c437385c50dca16642ca8bb71eba15fc11b852d0a4a3e9c29785011bf207c459e833f21ed08de2cb857f08aa37ac79381430a4e00ec2978c1f0e520ad40f841e3826206dc04585c50ae615dc12a92411d26060c94e8aa30a4e115401d855b24fa01740f141f1a1c22c1469941e38e520ad40f14131836e022c09885c51a8a1a140f8823b21ba495493d857f04e23d720f8c5c50d0a37947ce41b7811604c42e280190ae2334c0a486e50b564a740db857f1eba16542cb8d3321c207c41ea814516a23dbc83d8fcf04ba14b4292817d0a5e0fdc189875883e31b9414a844f059506de2bb84bf028a07c20a4c5c519a104c631f808b0b8a0064098857f0b2e438481681491c3606dc31585250a5e37e20dbc5971c36006404585c51bca15fc6a283cb1f3a115c292852f22ae3dfa0a4c0190262165c04585c50afe18fc668862b1a66149429791568263022c2e285730aee095409881490c56461484841498b8a2fd2098c5c50aee15cc2b88a31028a06dc01b800f0dca3342045c08b026205247f08213a19e43747f092550db63f843008f5d24d63794100c3cb15e105262e485cb1112022c30086db04020c0c0988019042611640a48015090a12345e04213a39e44aa0a4c45908121894833408b94a608dc09880191dda0b0c2bf8f5d0b2a165c870808b04aa2dfc86e89d71df615f431c801702923c4492c82511a66347435e81ed04263e44582408b80320b0c2cb90e1026216547ae85990afe3bb452982371a221b943738d33176e0f2c68e86bd054a022c93e80170c06103c128863903da436c582408b9e7e15f492c81431c1e022c20a863300362c1419f9212960b2c148ab4d438cc225ea688c2c30b2e3d742bf8a53046e04c4138468580f23c3a138c7c70f7e006435e8de507960f841f183e7052a3d8413886851b5e01d430290e28d0b004c6888d4284e31af48708e1b1c0a438c393860522a6094413881bb0d0a3dfe4da8d9f1391381635e90e11b5e004c80f825104e206ec7ea86859c0a1a12582cf7f0eb10b0e00c8eed046e04c42b9825520d249543e386c5160a2cf4098823714a600642b98255011a15dc92081431c1e0b0a045ce0f011601c27bfd0f30cb6448273cc655136d084e15283f7042609c2161c50d0a0e1ca413c81211efe047c1614e0f8c06181403842c3858606ac0d8822c9bf3410c3c489c894a7006452985970c7e15fc77690e1208634ca6f2c3c91e21294e11b857304aa006431f81311dda294c58286c517eb49543e34b05a1c240b4821910e94a741a411bc0191dda17242d68a5317ea15fc2cb8b05167a08dc6dcc6e703d618dc6f2863a97eb294c00c8eed0b92172c44481311b72180c22c82370dce01cc72a863b205a295c0f581f5167a3fbc5fa91750a1215946fc9031136a2724496896f12b645544a24df98682344211bc5cb0b92006467b92b1249e196c11b4db994a6006477685cb0b9204c46fc912b171a344c204844f226a023431b83df03d636e468ecb3d22ad294e00c85ad0c7e294c5b9c57f0b2e2c167769157130232e44cf4a538c7e00647768a53046f006467b85c90b9608da529c5c90b962224098801914a6180c381914700e62c142864a538262294c00c85c90ce61af4873805308b2103c9174a53826200645b991cf0c4b4154204840f226a0f7a098cd1d02610c0e2e485cb15e10a5630189f9002104c60988303052a014c12a8bd50d790a5618180190ce604c42b882950c4a15fc2cb8cd10dca34cc2d58deb028a222481f4625826215c418185730aee28c423881450c4a334436286e51112294c442462587221ca4302862523ea1f1c2508ff087230afc16e4295826215c400c8015002e180c4fc866d002211e41ea8145231a) (q (ReplayFast.packedGroup 6 0x2a42100c153199906d600692a2806f1bb402a8153091e16ac01b8d45003206d40a28deb0aee005c0d08eba806f0f5482b8011006d06d66b6844f1521015600c8625036a27bc02a86db0c020804241926b0d2a0b24412863c840318940da8153003227bc02a848f0c023f8436d820083df1b4455141af835e07da0dac625091e054c00c81ef036a0b2c370848314b628042be81a1027e051c02f872f111906d647b8809036a0f543ba85f88e5f181c51345c58dc233420f7c3c10e5e054c31281ef0032123c3dd8b751b9a1712397c6250f8e1cbc57848f78dc223dc3df4775828a19c43ba80710d0e2c423bac77514892bc60a986250032275424787bb026123de2418a0122a21e4c11f86908f8f123c0a980190f8e1b846b792af036a05143388d9b00e228c46988cdd0ee91f1e0a9848f003217e43e387bf255e120c500857d0f2636ca3ddcfe10db618041ea87bf15e2120c47b926b0f7507c600c81f0960b18146304aef8f9635aa551c1e11e192a1e324875e8cc71984331891e8d0b00343424625803218944f7c649003249e24efc60503ce43622ffcddd0bfe24b2459c9c313023ebc4da46498c922d12444c981084a26d243cc991199e262a342c011001e4ac47df924e891f006434281530032123c4c8887920a227241e487c70dc633044e1487982a60f2466645cb88723312247c153091e006443c905102a637943c18d371a6a172a43cc7831caa1ef64ef88888f07006412746498caa350a2e5c9bf198226ea2e4c5b71165101e3c18406827b18043478f450f2604f21bdc40f1b5d054e00c85c90b96054c9578b8d13da0034007803b06f605d44388885249e1ce43248c291de631a2324c5cb0b92054c0078b8d001a00ec1bd801902ea493c4f68871110a1ab472788171b4e3b721bdc1530b92172c67b837b164200642e2c9ef255d0dee0a98cf7003217242e5800f171a003401d89ed10e20dec6148ef3001a003c635437b99ee0dec5c685cb0b9200340078019255e17147de85311ada19243db87bd1ea62bbc52c46498b96172400c92af0b8a3ef42988f610c7e29621bdcb8d0b96172467b85c51f7a3924007800d00324abc356881706322b220a9c64902a600640ba837b0f9a01f2373c6010cd2134a1bdc01902ea180437185c90b8a21e20a9c6e70c920dec2e2801902a601544ea89df93b62962373c64906f6171400c815300aa126482889d51a6d054e00c8649093241442e289d506f61b9c4c889c90b1a054c88584d58562288a0a9c019132216342e2899f09c622d413985ad1fde256c4038a290bc6179407084d502a60d6a43cc28f051621c47198694904b10e400c8991136a33144c0464980321924342c1750f9a3942324c5c50032209434280550c924032342c0190b8a21e44c388250d09058e1fc83ff1ede3e441378163075119263e583c9071e19243cf48898032277c4e94879904a00642e289d50b5a21e43978d35193a25f243cc98d12ea111443c48258032171472a9051104a22244ce4825803239548068a87104a2fda543ce55003241442e289d5132207c60f8897494a717c44f94a43855e28da4ebc9d712c128de3a88724942b31944bd49d796fa25a2444d16b18d2268243ccc1d0e1a34d2373c6e7104b18fc2e485c50cc2198c6dc891e8dcf00642e289d5208600645ef468593de266a324ca210ada290a312c981138626d45be899086cb0d942be45f987aa1f1a2b8c651213513de4648421118912fe354892e891f1b8c1e487c6891b458477f88fe88b70adc173442d83f608a21b2c4c5081e37aa150d26d05410c0e5c38358858727142f889b6851b195449f42718e5a084e32a90428263276c821408b8c0618140394019803209c4161896f011615fc2cb89c90ef23dfa045c08b003209c44de89b5051a01e44c082130262116c4cf83030d8a3242181c2130aee0a860c287c6851b006413889b5058625bc1098131051a0a844e4857f0ef21aa48708788858709c4109813100323e341bd836505860b2e71c880885432d8c86e924084e3084c09882710e560a8416585d5085a40ba165c27100320b2c83242a1842604c47c6837b06ca0b0c89142718426022c18182a104e24a242978d350262084c04585d5085a4a2429789bf19ae26c2216c59725020a321b2c6e10906296c59c43038426022c15082cb06ca4a2429783030d8a34d4216445b96c615dc22d818315210c0e1b2808b0542084c944852f06050d9600c8eed1a6a022c16583650d8a10b64be89bf0cc2136c37d86a913610d9600c8eed0116084c181d2691a6a25f44a089570cc221e2165c21320d10a8609882131f1a0b0c150808b00320c0c32482cb0dc238e46b68011194a4652181c13104263e34161808b05961b8471c8b208597084c66842c38b2e1aec8eb42a184e204c437183c91a8909c600c8eed1a6a09c2146c59724f62d8c86e427180320a32109c0190426260404589bd0b8a267c77685ad04e20064109898109b6022c4de864b026233dc1bd896f0b8a267c2228299139223c443b8eed207216b427884670542105c4a28be901190a863bc82ad0542136c5ae85930b22192c2228467172e022402586a9104a10b2150c5f924c50a663e581da851b3bb404581f112f909c63868b5e84831cac69a421380321714776808b0b5a276c10990430e1a) (ReplayFast.packedGroup 6 0x16411f8f449caf15448214e398a0e15ac20a4e339f4a388a6a6c5250a52171c2e186fd1ada137c2094be58a162c9e2538cfa90b726542c689cc837b334c0de89ac8bcb2d2c41281c59a462c9a04bc5811832080404b897b137224340c9c5b11879025e2c0873909ca30649058be5167a160460c920b120a261442d8899123e1df42d885e50bc6161c0c983431a9a253470d83ab0e721ebc3d887130daa1bcc04b81c50c21386e15883431e122a9c707c1f31a3935360c885b10efa1d2c5b587af12c20eac6a64e058b623032652c2b1056a137c7e78ca49c071f3c4594df9868e19a43b785591bf238dc700c989135a2f047968c809bf319a41a3876b12f21dbc2ac89891bf226a430087c9194237da6fccfaf1d3e1b244d687c9135d232e33482b1153e232c6cc4df7931226b45e08dbf190137ce79c8638911322244d74de58eae48d26eec8e1003223e26e3c7771b8d37362da85af1b8f257c00c89529b73255c4af905919371b3464d4db38b7a48426d7c4eb1d4122ce2af88b313c23eac77284a70b51366e02c85a89adf18d43628e5e9a8b18046504d43939a16c44d64d3b8e66357269bc7490a3134ce3028e0f011601d47b04d319c52273268ecc6101322a8268cc9cd20422daa688d1f712b933de8108a2899bf266439c8986999f3b2400c8b11999e2c444c34cdd9b8e265a669c983084a26da668c4250cbe1d12667cb111a75333672287aa99831d2c3d64a2f9e5a46c20f4c1e9145d32ae2d88952994b062c2924ca38ab20d343b74c418f9e3102615c5290a4a062c6154c6b96323cf21c8cf6d07220dc2634c77b0efa26a2632d15300bd162e2ac858a98831564751876d106a19a41a3833b184231042c5c58b14bd31062ac8c2b163301e40c58b191f0d30ae79e80f90a1200542cf84309843142c0658099002a297c8c58528983b03743a8853d18ed305e6ae89ae97ef22fc61591e697eb339c4d748119fd2272a1c8c2c10721110e278855f10222cba21fc43f088627da2c3c58722652fa64c5858113492f0613b89ad0b02264a5dcc6191f012ede334876a976b18043348d98972f40b46ae44fb8e7213ea5c6c965129624d46208902970f438c2444b7f8592328a5bac18b0ba500de5ef8991136a267c4b7803713852dce7158e7e96c308bc11682a503ad2d5e393841496a31f2c1e583fa8d5b02e43564b45a0a226ac4e48fc113692cee4c8899f1dae2ee22e9c5d30032176259cc79d164f12ac2d245df937a177c4e14b158696030c0888aee96231394271899695e3073415a839f20012bbe7c8925d00bd2a8e0f582a3045d2a4603d8077054608bc52b83f694b33e447d9805e948b2cec4d14a03939229644c94101802a0402500c2770aad27be34b8c8290fb261443e89c091ef0d0c71a48b381920d242af8f5b025d22364d18e451145222667389a2910b15cc11a922c904b0e7c3e7879c901703ac59347df869a009c0ba47c7935e252448b87ed13291ef66eb89ae8f770acc1738ebf019209b402f47b98e4e43c23c1c55914923a423bcc967011224f23bac94b011224ca397c1b10e4e436431b86df0cfa08d400744998f6e1ee40c744198b2e16c44b341538032430c20c89cd138a40b473c86c902a612645eb45e1863e279224cc5e10df5106609a80190932106471589548933165c2b9852f04aa419a20cc019083238ac4d94419883204d400c90c30c921262312d01d17ad12665eb85970ae6006412a90671c5640744bd855b121a0c7c6554419803238ac4dc41738032170c28e920482e305cc0b882f4826b16b400c90c3083216b400c90c3093204d42d6801921861cbc3ba80190b5a430c5eb86248eeb006460b8994826b16b400c90c3026a1cbe32a872e826b16b409a80192186380c00c90c30eea0c7c18c8bcf17ae244485a89428eeb006484d87090e5a3b1c5da41358b2e00644af89b9228204d44f290a9063e3f7448b4135803204d4821472f971226e2342cec7252118964c78c17138517164ca8e591371126e4448990893327345eb89c4891f264c31f8ff9205a0b0c4db8b571305113e134826f07f9101e1e887c285ef0044006800f1109054e73c915680ab066c922403789c6101a00cc03702a600640ba80550db6337a165c49b12c508063348bc483e307cc5de87630611078e87e919a8263103c22c4055806e395c01b87cd006e00640ba848f02a62bd43df86c50d0900de0988019132201544e4858d006e25bc3bc905118a626d202ac499006e01540a981e31e861f2c3df41e38262054c02a848f1012113c6a286c5116500de098848f02a6078c01b85c5059500de0f1813102a6334401b86e5215d00de0a98cd1091e00da0f1c15315dd05260a28dea8263054c02a81f102923d0c6a28201003204c42418a0303424a84791413182a6015400c820120a2078c292852f026207c402a814902a63d0c0f18f4108fe11d42928a910032159c075929d1be647d431a81e70ce5078e10081f100aa006422b824f03c5052602a81530292149429782f70f7905260f88055099a052217bc05503e20f043ef4201840207c43e582f68bf3155440589068b5706849508fc683e307c4100c9db00322f7c127904283e3054c247805503e206d41e58fe083e3054c02a8783091e06d42278201003241440f8864914b1113e0c4818506ca))) (q (q (ReplayFast.packedGroup 6 0x498482682b3056e2164568819902da061409c83f718da084431c843916e531960398075011a18042698a050f9641c43c9833f02b602f40b08c83056a0acc15882df10b203f43f985d11c8a31b46328e4715a22c5c0c74c9fa1a61d62568c6010022344c5684c839446023241bc64913a50236046839f00e60cfc41b4c65922e257c4d18995063e2b2241bcd2304f61b02046c7cb0952128435c8837011a1c9c64f8c28811b017441b807b0d72277c12584a100b601cc03a87930f960cfc34b8b29019a02646e0808c906f01cc35c84a100ba1f2c3c98697106d30a639382b5056e355a41bc2dd00ea41c429a833f008234a4551824b0022023439382b3240a08d421c8b7318d902361cf8b2905ca30cc0dd83750e5244d42f68e4518da19246418be91fd901d63348bec80e70cfc03a8159095212842559117106e0e7c17281cd00e2180c20a85071f9e01cc0468bed8f9e2ac2039c33f073e21a4039483780ea288c35e42dd9fa23f12039c6690ac901c6038807282c739144c28d311972268a0acc33f1c6a3e44632407582b201d441b86bc82b301d441b833f1c6e056469182dd0d82296413680c702c50b7625084ab05b9058e57986c082b30cfc2548d230d82296413680c7185101d615882b3067e18fc33480750952124c0b181591a4629648ba80c71d96140c5a58c2b18da2fb439691411d8e457a0acc6f502b1058e25484310d7a1b0c5e681590c5a031c020910480eb19a415b82b50e4e058c02e84a10956143406382df00820b7435e848b16ae441c039c07500e60042245c6bd067e18bc3158227054638c216ec2b7056a1c9c16e84151f9e02320b1c669056e0ac415982b5067e3e440b186bd1a461b043c382dd14b20a940638041220a18bc3168b571ad235b424581352212023484a85769adb01e4877819f07ed35a639380190f96122c70c87be82c73e4433482b7056a0cfc0ac80c9018e281402f8041054a44140f5862f00722d5c240801102c61f441e58fe11c4a0fda0b1c40102fe058a636c9cb1356256c4b7899f0b7a2daa5f6cdbd208520de0ac82df056a032450280c70182180419f8c6d185220dc5f64c4b8cfa18d2614c4a917db017c579c04115e520de30084d300ba128471884150c66010411641598c020564269883718512e9619f8f4b0d8520de0ac833f1e961804502804d0d72345c59482ed24c21eec15b82dd16b6143420488370c721b741088bed03322c860b6818507ed056619f8f4b164205646148299140a013435c8d17209a0bb40b687bb043e0fdc0c283da96430cfc7a586df03d62c847a586010d72345c31e84930a1905665d2833f00221b746148a05009a2834594815924c2312c15b82dd0902176a614c33f1e962c869508b210d852e9619f8f4b0332281452c92a1164312a42864ac7827215ea1fecf6f077e0ff2560c9af0b02139427889850b8a3b824f6c9910b1226aa44bcabf0906170c2b9815f0dba18046c588bb140a4a8244ac019132d22463e6870e9103269432c892490eb26dc32c892e881b103400b805d09523ca242ec2550ae608d42e98df509523baa421d1351fd615ea417c32f1d1d207e395909a82ab16c41dc827f02a90b2616486948cb7196c72b45cd8b9e173400848179eba48ba13fc7ab04fe1eba40ac6690001204e1a18a9c901310c428547b38d9a169a388c4a90a0d1bd60648a0483c7141c28484a90dd106a63e783950f3e078c0d480190c63165c08441e3872a1e743cf84ab0566004c0f18d0700be201404d8f5683c701640b4886483530e543ce879f09560acc44082631a2e017c0f181690352219221ec2b3072a10f22d3c7b30e221ec221ecf711a9d0bde2c08c3c836b1f241a18825073e2d2c0da87c91f1106d60da83fb0f86059471241b587960f2444f840104d20a9a01fc7cd24be316c731800c80771ccc7e0403592f61a644bf40239ad2262a008d24f001a20243968d9110b9003e3be8db2801b4ac40da8fbd001a2c84325800f0c6216d436689fb0e324842007c00d164206d47de801919ce008a006c00f001a004426d81b5007627b44178657006a207c334803f0c761bd4362843c806b003c0068011007620bc4f680350b4e18c443882f70032008c0da8fbd001e00340088d6d1b4e307440b8b031129169e007800d002206d47de88750e9216d43d587b30b661dfc1d588911ac6205201ac00f002200342d388971bda00d44098630806b07f401a88170022003c006803b105e27b44388e7e806b06d4008800f001a00d46b68ac10345204e0078011001a169c44b81b51f7a21d450785b30dea477444845a7801e003400884db036a3ef42788dd7102600640848631102a16d43a48875243d06d6007800d0022364456388971d3e15749588ded09b606d431f85a70cd220bc76e84251d05169e007800d00224ac456388971b2205d401184e50b02324c41741b58b4e06d4724800f002200345638843164205d43a780231c6e30a43bb8c050c6221d464a4843801a003c42145a79d3e06d42ae800d001e0044563834d0686169a5ccc337167f0f1c18741b59ada27b453a8e9f0aba003c008800d158e0cdc5d2830f055206d41e385d702ea2cfc3348b989d3f003c84f4e938b5e228a6c8d2b10a5e0044007800d1b2214e47de4e7f9b4e0bda42ed0430022003c006885c9cb3) (ReplayFast.packedGroup 6 0x15e3348ab10f9a1b9c300802b00e6042464c872900e22b44242823509563ee45d24039806e180401580730d2e0e747c88619071212848d18ff90cd22ac41f08fc507120de419f876f0a5e1f345e080390a1e015c08f8df902c602342d88b2e82c716c44c2411f937216c44d2408d9a0637e202bcf2d00ae245c4d7899505ee261202bcff91c2a015c4c189ad05ee264a01ccb111c8a015c48a899313422a5c4ae4037805601cc34b8e1f1ff200dc1bc8f910c320e2425080390cd22ac48a787cd07c23f14695808d1c8a3cb40b187af00ae4492046c601234500e601b838906f201cc01586970072023408f824f1321047e12784d6811b023441b89c8811b1a5c00c8ff91d1500e61c483791ff200e44c489930eee1e2a01cc0391ff2023402b89c8811b3fe42a5898300af36fc3c540398c9200e4324805680731c646df89b71326334c3a24037867e00dc05c803900e20ad47bb407f9c02269202bc057140500e601b808d0071015e2b08837132100e601c845305ba103c22a8037005601cc19f807f0d8a1b6c36f862b0c6634ac008822d0452047c1528a93254208d47228f2d00ad01fe19f8039006e180403f863705ca103c22980170c0200ac19f82b30d2a22ec2ed828b09160a8c2a3407f8072103c00b81eb00fe0acc2ed4039806e02e40398db70c020cfc25e86dd042a18f40f3803909022d5c17244bd806e02e4039802b1b6e180419f84bd0c6a18f431f866903d6079c10d80390ace004493288bf079614bc43c8a031e5a274c29a44bd806e01cc6db867d0dbe0044300833f011a0b945ab9106811b180446940378c020cfc17680370336023410a845b8dba053636f8010811b00dc0cd833f0056387c52c84a11e964a849308073011a01ec36e845308ae132c71880712342364c432883716890236930833f0c02004425e86df054607ac3738bb1048a0fe43e880191fc205342e98fcf101644da01bc33f0056387c52c84a105da3d2c95080731b6e180404682a3043e084410e86370c724364092812f0d8a1b6c16e80112306148401b408d867e116c0464561906e14d210ac635042a18f229ac9b513da320225ec60105162ec4008408d867e0fdc930808d05cd0a2e790828b017b0efc008408d80e2180415982b123322d5c7908fcf0d2a1b1436d80379a5600da02bc7ab1396265464e8984806f3cb4666816280570cfc1cf8057017a00ac35c8a050d7606740618c6f05da498482682b3056e01c401b87cb0f2605b404683f71ec606141ed814f090a2ec2046c2a3043e08745688183024900de20083fb0546087c10e8b3115a100ae19f8057017a01d41cf8073011a1f2c25e8f4b05da0b9c930904d19fa36dc15b8c2916ae00dc7e782210ac200ac91c44bd811a1f2c19f8057017a01d403980c301722bc464585351b6e00da154c077097900de3f991a121861ca415482b3106e00da3f9cfcf0d5b18d493792048a6b01cc02b80c31b6e02e45788071011a1f2c19f80bd00ea0e7c29a86ad1f9e10542508aef162a047429446ad80ae0cfc05e872900ae01cc03a833f017a02343e582b30552468431f8c8b2186274c01b456783d6085c63f80108a6b02e4645833f11a62a341728eab21de07142b091a10a6a18f410d926514ad14d615490c308722dcc01b41c59f9e18f45908a568237272c4cf80291355023619f8057017a0e7c039811b011a0ac40f68a9f1f8a41348bb8111181e04e610f8400823700640e28b4a811b015c1cf833f1a4602341598b0f0956296402f82a508020fe408d819b21de295c882408d867e0e7c04682e4817b1c9c30186050d5a2ca2046c26d011a1b0202bc39f067e015c05e8138827b18dc86c86ee827301d4039813900ae0e7c19f813d05da0b9c930904d0e4e0acc58780710956442452c81650802348c151821f04222b4431c8b51087231b47f7853516e504f602b80731f722c3a09cc073027207b454f8fc5209a093416e80f51f6a033431e86dd1a4504e603a807302721fcc2b3813c8fe7015c1cf8073067e2c3c2558fb905da0b9c9308a590e4e3f3c0b286390422100209cc057073e0cfc05ec2b716520b9405e826d00be02362558b0e80af01d4039833f011a159c02b8139027a004c00a82b716521ca43139138827b0e7c19f813d0fe60b940e690b28fe70ad4859413d873e0cfc07c818902fa0fdc10f8ca505c904e61588fc9153d015e09c8a9f1f8a413404c805682731f2c03a8073073e0cfc09e87f317be378c17382b3027231b23f9c0a7167504f604687930f9601d41cf878700e60cfc09e82ed186615dc3f98134827b09b40e682150f261e1c641857319fa1214341867d027a2162641cdef026a180439491d9056e0044038848504692cee5ef853502722cea2f0c58112a504e67158c82811b1f2c1cf833f011a04e46ed85e10e4e0ac415b8c291f9e481403c9257197d17861cf833f1bb61f2c03a807316521ca46198603100a2dec6e084370b5a1782641cdcb193d17868618685179e272c48b85e112bd10de2b38526827318043948a050f2604e405e86010d7201cc15a88591f9e18d433e84370829319672387aa9643063467a41398c02134c502839f067e0bb4173926105660adc42c8fcf15a218e40cc8211164102363c987cb00ea0e7c039833f0a6a41c40468601140a134c63282ed05ce)) (q (ReplayFast.packedGroup 6 0x21f459740e3938e24444ce89bb12fe0c042da80e286bf31a400c901120f218c40d48a4b0a0e01a420b873f04f20d7c6208351004e202c3bd89b3133a26ec66d897e86bf0d7c38c870907be26cc49581c70cb218521efc7090ef624c44dc86990cb23bda1afc9430ef62522160cc69003241e452590110c6206a49148c69003241e452590111ffe001c31885590ec20b0403886030e520d7c2048da9222608d402b435f80e2180c00c83df0d5a103c42142c18032051c1608a31145a37bc2ec8f0b2319001e00c86311496001c3cf855f1eda16fc1af4c69994a31a47188df29c9b0d445db4e0b927a369c4d24df39c1637cc4e24e499d262672718c7c911f636741e084ab0acd31a663489c70f0226ba70cccab18191a86389874b129a1a844ae4c899912273270ac7ed120937e62d882f68a9f153c48b4df580461bea6f9c7811359356e34d8d5a9bdb1b84371801097bf2f7c49f484d909a26526edc5811c0932fe3a086ef00f232fa3a0c74120c52c1e15882b71f9e2cd2414c66509b62c1c414445988b2103c00b85db1bcd110622084669b7b154c4814db39c8a3a82675c73b19d503b600880ed078a3162682c4f104f616046824d9392f213944ba4d91920e13944854c2b8a4a14a4615818b1e7a142a573c99715ce24f26b6c95109d6254a6b4c9a309d626ba6abc4e51a1710942a28d0a9a0724cc48d894f120200244a64cf992a633d64d28925127a242c911898899bf16c45b54ccd84f60012052c0a500e113f667884fc998741244ca4ca59f0625b43c289a8990709ec39249e78cd2279a093c7cd024d302e159839517b20dd404d815b08792f7e49b8b7d12712b863e183cb00212b3e158830b159e05f426b453b8626392c48c8319064a23f457080191262033c3988bdf000a247415c8e8f124616d429d87531a6a24a48dc8b6f1f320c2400880e903e63d1c8438ca50afe496c339925695c3033c48c873117be249460580f10ff23e6448e800515c2316414892750f8216b43e58cc29817249406789190e62248c2d78c83057224740028c0b198724bc2c28ca5985e247a605c0cf0e622f7c3e58c7d0f82133c2e9819b1815320e4928923019e24643988bdf1905327e59887c0990714ec0678e4d18ed302e1ff83fb019e1cc45ef8267116e3e7c60587c11261302e067873117be00048b4891c97bf0f1c1dd8931000224725a8c6c51b112ce6158903a966b37cc31a4b33868a43fa13dc27b17bd27463268d6690032ce43cf45f9874e17e213dc9d10e7225ec4e8827b19be14cc39c8801137200641668be9181520064e8827b19be1ce47f28ff90f9e20044d2800f136201d457589d10e723fe47f2839f19be158c7a48a0f1a0e26ca400cf1b141e26ca13dcfe51ff2274439c8b5106860e7c3e78e531002025c4d28b33166a1e7c13d8a20900305d408f8be9100131be62d8c5f19f200425a8c03f16a131b649d8e610b6a00644a44a418e1248420d8c1b114812f8e21c8be298972f046a18c0c986f16b42f14c0f983a24525fac2b5056e01c2560c7070e122c224e8c9d115812e9661982e696e72f046464b158b622622560c9911582263c5b98995162a3fe47f2802300ea24842ba897496e726445608b5180323fe42f28fe4968b03540144b15962a26425a1c7c916771f0c3e0926d1663133c2e94b1595823acc4c64b018b623052560cac11ff10a9e1fd8401050a0a9a560cac10f9e3f941d28e691a0e2c043e78ac11fca39a41d28d0702ca05a43ce86bb06863764200821f17892c060b4834305d92bc6334914e95df16c46324ac19ff21ae44128fe4952f0b040384a8d86723f5a517c0170c0a39d2512cc1713992876159837494232f043c44a038b621ed24f6c68f09921a4a469c6dd1421128634786950942121a446c4a70a1521861e6886090f3157c61b4859979a479c7ae8e90901726144e0880b132a05d4446484d8b0226ba405c9a3130a270432584db0abe202c4e084450a722872405c9a320ce2fd2400cc0d12f507be3a781ee8f6700ec4bd47b1981a1d164c1897b02f225f239ec8ff183a24f2319ca25191d17e6691879c8b9f2bdc3e18f750b9e00422d1ca4b0b460e3c6ce87cf0d2e12ac7cd8abb07560eec1e090590bf218cc4d786cd0f6625e45e9811e8c67292c2d181a9079e1f3c6ce84ab071e3e6c1e086330b62252439e8ac08c670f3c3198a4b0b4606a43e78abb1b3a12ac1c78f9b07560f043f689491da61df43d846339496168c3e78abb1b3a12ac1c78f9b07560f041dd90590bf218cc48b86cd168518ce1e78a4b0b461f3c55d8d9d09560e3c7cd83ab07820eec82c85f91ca6468472284e520b206a452588010c661d1449b88a312751d1627282ab0e7a1c943be8ac08c6717bc92545f9934e2c044e045679ede1f3c42640bf817e01c22b0cb63146201c22a3cde700e114d651789be811b2654046898889af483c0cf44bd848e4822245c3cb07920042164c9170d922442145c5f9224d08b68198010845309b40e94057a4ae44aa01cc6010db60b244384037806e19a401c902900ae08a430084a11e32312a114c037007240a419f86690ede18040398229095208b415b8071082a11542b1422d80ba016c814860110ca32640664229806e00e40158073067e2e9411482e504da1b0a114c2b719860332046d08b11bd) (ReplayFast.packedGroup 6 0x15c1838fb68a430e741fb420b8642082a244cfcf0a46307a225c18d23750f9e10a866e856f213c4d042158422034c0688019205a1af415b863f00a608541ed830116ee1d121edc9b90e66273210ac01901a240b4071821506f629146d58e9086f7471c68f42b781a6084465182b6842b034410a42b780320344132d1cd148908564db80d10032273482e80e3089a408406889bf003227342d68cbb1f0d084606980d10032038c334814302e615640208265178a0d1c694902d0d7a2a8c1798211046208541bc8389056e0dec4e2895d16a625c21bdcd2b1ef240744aa89690762321215bc9c7170a26e210ac215056e32c210ac2fd03a23d7400c807107b60dec28684090ae6418c10a437b9eba0324281805f13f2023c850421180320a941f78f5d05fa04f410882e5184a0bb461483db10850bf63938cb10b7d0bce5a483e71f890996069814302e601042ac8669069a08ec0f6866901a605cc2ac814300820d3411d81d901a20064132823103760bcc4e389b9139a41bc62242f38ab2006469580d101c6112c1bd82f305fa195c87242fd9a563b1c80e87aa85e7156417986c9188a4832179c5591a5624444ce895905fa28fa132c0d302e6156400c8d2b0cd2050c020834d0476079c0ec80d1205a2aec5518297054a0fbc125826505e6112e4e2902117ad0bce00c80d1205a09942ac837b05e60bf62ac82fd062e244480287fe86f73b342d9893a85e73d742ac80191a560bf41798911165a1ffa17ec959200a2542179c2ab05e623bc1d880dd21d2267417e8bd700e216b46aa4265930a41bc5cf423b945e2d8204cc669067602620ebcdcd12a105ce1a68026819708ec2be8da90195050e2af810986a2009a074c55d01de112a069c08b02ea2bc4068808b02ea006408480e30286034c39385bf01d23702069c1750cd2038c00c80d10212050c0f68a2f01a6185486c922d02e5050e83f9077205a050a0b9c66903da185431c837b1ce9050e5cd86ac81a701dc03c86ef20fe41dc8d0902d15f6481431884391dce034c5a9918681a709ec3c440cd8cd20cec6dd804101331aac5a4826503ad022e04c81750cd20d3406685d9028633941a680150026022c0ba86690032042406881d700ba01640d0848901a646640208aa31d8200420a1c0cd069a0264009808b02ea19a406885c308ae3f4c8628041046243d40eb40cd869a0264009808b02ea0064084827b01a2038c15187f307ea0f9c0a187271a5a0334405907f20ee00447e185c3218a2fba0a1c099011605d43348019021203440718615019a009c0b98579240a00442908143031d15e600c80d120fe41dc0ba810904f6115c87190c5174e15e2405c5c70475185633482bd1b3103367fb80cd122a18544ae47f3957605d211dc01500f208ea39fc18107f502660ba80190132176400b85bf0cd23f3c1af91ff0c7207b465f45d981a200640ba808b0212038c83f856320ee1cfc066c5d9205a2e6c84b409982ea16fc038801902ea19a44ef81e70c6e1bbc1438041069a08ba045c1750cd23ae404c85bf011605cc2b1408b8132022c3f9857c811705d4334801901160f6c02d80cd10151fce00c8175013230cc40580170b7e3ae433480d119921fcc2b1480b98520f7c03843db803211e4045409981a240b400c80e3013226545cd89cc813305d41ed8013056e21f44328099153e006408480d1110a202c4b6896912e2461c638488581a225746888f7312b1202e0ba83db00260adc43e886501322a7c4058eb88c2b408430a480b8ac6006408483b10e961a145e78a6b0b5a46fc2968439101521f60688019205a09ec071837920fe1e2c83b45d9a05a09ec2ec89cd10b61e222eccd2b205a17645e74615a20228a44d045d984f61e2c81043db868e01740e883db056e3e4481243db80b201740668a5886230cc41588dbb15421ca43148f3685831c9c08bc2b5160d034608b80d10b36288416081750032042413d8f250f9e2a2c1348abb023a0cdc1a1861482f7472483e411d88020fe40bf889e822f03442cd8a21058205d400c8109069e3c943e78ffb1c6e2a7454590d10d2e09a4726863f08020fe408e811703363d2c188872902f617641ed90ef251e37bc6f545d98786360415d829500e10c4613d8727062234ac2ec463193ae2562068c631058205d400c887d1b7603444f180431b021ca433481ed00e2279c86c840f1109034643e8631058205d44f18729056203424f1c33d0e4e16fc074830d0c5238da068c87d0c620cf471b887d058205d46dd8d8100e21ca43188ffb067a00640848c3913f203443b0879f15160e8c523919881a303445ba857702f641b243ec6311ff621f2356c6ad12c521f6160863102ea21f43e78e4c93af25548f5894c90fb006469582c1021209ec79287cf167a1a5c58785d8901746dc66282e30e96253238cc71913291cfe19d80268e33477c4e346ad932a253c8df8a6a8c630b040ba8019021209ec79287cf1576348c3cf8b0f1516291c2bd91991b1a1ca4188861599fe330c30a800512da275c4b146158e961852188c33706221c3a30acd0312a917666668be08b7f180c302807087bf0d1c4f1408b81163b546998b8686bf11546ef408b89921bbc93e80770116344a160c2c10f9e185a160c5972569038e634801920f2292c278835f0ab2157c16080e30ef6)))) (q (q (ReplayFast.packedGroup 6 0x295c31d4b078b8e170c0084a69869e3012518c749215925b6166924a92cb00644e6493587860f1400849038562450a0c1c7591391004e48181830025240e04f8183002920ee49a8459247a25ba27ac48b0b9a1f0a22cc83b188e25844b6896309ea11642a685331206394c4b244f592da258c4b08969084a18fc38f84e50fd229a222cc96d12c625844b4842504f6116427a483b92d220ec481896d12c611644b08a31181224d2518c96d12c611645f68971199a320241dc96d12c611641a78961180a20ec2a284db1a2528663008a3092db286449a8b07164e1f3c0ed8abb12d9344e6898972964f25a450c893512e21aa439b8ccd08b21e2250ccb07164e2864654c14310c928661a189031432311c593894b0eda15644b28ca912c2136c22c862312e5311e3e687cf188d344e3118964988f25a422c89710e663652593cb071a262c9c2818eb91a72247443d8903082e258450c8a98964f2c1c198887b0082240c6898b270a5e311c33482f30401311e4b084db082e247469c8e82964f0cc485882b105ce09ac75c81d3002e33b4593843090f70cc415881430abe397443d804307e2311a689cb071a26347c688850c99db0cc415881f319d9347e198896109b615644b2852f0562116428082e7216209ac7ae8dc312cd344e583850b1a230ac46dd87290c0601c2676c30914ea06260c480fa99c717540384bcba332102c5c6c50d0a0e152e2af8c0088b3152c22c897294d333b44b8454b8a96258c2bf8b070032259c2c289711696393c14c893512db24744b68da712d111662a5896314d225c43e78a7b120615fc410896d08b224744b08d391432136c74184171d22283c4b24a698a96258c2bf858512ce2e342af8a68971b240c2a5896308b224742bf89611a72286401e8b8d12960c6c5e5896521d2283c4b68d1119c61432688cb070b0a259c30087870afe21725e5c4db0afe2f2a5c6c54b12c616144b3857f0f0616144b3857f160e2594507896d0c0228c40878b63090a2e3c11a85d288b3152c4b18b07069a19a455d8143194638dc02089710b0a259c22c82f303da08ea22ccb070cd20d340a18041154638dc4b88ca312ca2e3403985b30d8a1b244b686011b16116431a4b8d92ca16cc58386c50d9225b4300863703b22e322a5c5810b1a152a664cbf50e5132d607a858a9953006460e8966960f25ac4b48b07195200644b38d111a2633244b0833b0032259c3b685591969344e4a58d11195200644b38b07009e0d344818ce10ab230744b24bb99b0a3e1a318c631177239a2688c96112d62c1c654804f12061f3448e88e30cde3a8c4b24d03882e3082654c96b237a25c46548ced8296259a654c9730efa25ac3668ca8960f05d44b3896312d225846768581160e258a676c54512c12c1e21284e5160d33963668c64996b339c4b24a498abe165c5249066994b32d46524ccd92e2048c00c8dbe947f391c111877f0f4a41e46668709147d33362cb852f0aaa4704034890308fa0314502918e8a97259c4b8854b029625ba2a5c4f112c2152c41b4cc98f9200ec4b84cc38cba410a65fc3c706660fe2504c5bb141132d600c90789963180c3028b7a9933062c7d24c698d363a9262bc5590ba531363e487c08c5318a439445578e56155a04bc4f1012d311639d8cec8a2b143c28a4c298a7a17a2568c01715a130962da8d36983f00646f24bf9a09e45725f7c01924492fae00c8c4c906f1d4c41b42a1830e0a820f8c2bb03e12f865fa92a497b709ec5ed40398db600e21f3c3e70cd517263a885c886d705041b543df856a0f7a2b3c5672569196e396865a83df19040f7486185722182417c2b1105d0af636d8bf882973c6c06840c18576052a038c0c100e104ee09d80708283050403840f581ea01c205bc0b700e102ee05d8070817302e40384147828e01c2051c0a300e1027604e80708137026c038414b857a01c200ac0150295053e00a814e81fb005407e40138026052a07cc01301f103ee00980fa978b07145d3c8cb0199148619f8520973726b42d789a08a6b41746a18534970f26bc4d38051132d2e162c28c8c965b38f42924b0784f613d257dc7cd24be1efc3e186e10796003251cc7cd14fd150e51c80fc8a2b3fcc2a1916d0a2a2d7c06e890495bf0d0c3e682a68a8f32642a34aa19b7e1e22508c27b14212a5e2d889a694a3257465a89a0850b100414283fa948f39ac5d84a3f95be2582518cd81021e01c2510c089101e24e250ccdbd12c1048e0918de912e10afe15f8a96887b05a468b85970182097c21e49f98f3a279e25583fb07f20594134805e8073180445d803893c70e7c015879c93bf2d2c255879c93af1c9c18681b31a5d23be061904c850b0a147d44885818e2d2c1a08f811e96345a43ec0c50b321422432c0430346213e7018c18901703c42c547f38abe1dba375c2550dd51bbe2c285168dd72f34684868c8d6b077418a864718ad1ab6071844c8d5718c41cb8a1f1a2e1e6a318c79f0b42341a30ac55f01a2165c03480c5243517662af876c8b7f1f243b445798aba0d3c3b780eb153a071407486b51ffe446c7e78a190a52447471c8e6b00a638cc35e40eb8b7e189c0758528838b0cf42ae8e9913d6115c244818d038a1c9c5f544898dd612220e2c55d13d6115c74c818d17d6294415d82bd0389148e12683c50c72) (q (ReplayFast.packedGroup 6 0x3b1c212810b0c7e1b14237846b0dee1bcc21c8b950bda43ac6aa81d9063608244ac81bb073e2e82365c6c9060512be18186c9021603444d481030f9e12bc75b417b84f6042c162817b0f9e1b2a0bdc303060219a43d2817a8d97042c0688d9d071e17f66918800895f3a146eb43038fee2b9c589899b021627cc4ab83030d8a1f247cb8a070ba612bc7f985ad1c62179467f80d1134e13ac4dd86cb115a23a443780e3183a243c53d8bbd1cfa09ec63b85c90006037c4fa87d70bfa1c922f2c7c901a206d41a385e51696209441a8a329627042c3fb86c715ce267406889a919ce2ef2573c30302161b146268a0715bf0f242e64acfa54e26323fbc10b0d8a0c0c50387f7155b39542e6484988aa189c66447f78cd227cc08586c50606281c31f88490fee00d64bf891f12f600d45738936909303444248ace8fef0c0c085866913e6034456f87f7109321942f247f78c7e042c33480d1109226a449289a50fee24f2424c9f30cd2472c08583030d8a31343e48f97140e27cc33485d3034613ac0718adf09960eac3a88849124e48dc49f8315155a29ec6414aad8d8a2ab2424c63f02160c0c3628c4d0f923e5c50389f30cd2174c0d1875109d6038c56f84cb07562c4c4958943062a0aac4248aad955a43aa424c73b0ea227cc071884896271d4427585f11626246439d8c02962717c434c8cd1188a013c49c4ae78be2311256fc10b06061b1450389f30cd2068c56788eb8d8a31341d5888311d645ea441c9431256256418a82ab110523ae3628c4d07562b7c475891895bf03446d3893d11fe30744994a339a2e18645194acf8f9217e41cf8e250f3e1e7456f83431465068e02187c912ee26744918ec513321a6466889870346369c49d8b4b1f020e7c1a18d17146709a408e41a39332248c0d18da7127527ce362830302160f1c62644438d8e4a9c72489a886070c0c4e38c391d8e17c434c89850cd224c40858cd1132a27cc221891693e7157c54044439262040c3e78337202a09d61588acf04ea0f1426b4303938e30e476385f10d32261433489310216034431f8cd1132a0c0c72289a31ad214e46228ecd10ca4aca181c931202a15644c284db1262010c427891718560b0e01e85530ff9042e161801902161b241618019138e1b4c36a8a331d8e2714399866912fe23b443988b10d7a014c8168e85060615fc8e88e91133a141c2da85390ece1d842af82c91aee0de42f482f90322094c15343038e662d3a161d02d058627144d9873301c638243c442c3946640b433486c5060626b44db82c3125e260c5898cd11326013c48a892f136e369c4a3910d0ab2268466a8c1d12b90c0e5198669195e40b4181870b0be235744d2430398e2110c519902d01c60c0c0dfc1bf007624340278bda837f269448581bf009e2622181c6c5024e11643e68669020634444708867114a26943998da71bee24f4573850f19aa254c66e831b0ea2375418189f299ab0d0c3e68cd49a2335c413d87331eca44342c2855913320b3465c4cd5878e2c0c67687c503163c4c5f044438d92110c7634caf924a00ec4934c718f6625e261ccf7d13812e9e5ae8d2094671f541f38ba7146626c25d3c6c7174d2ef64be86c712fd2e9e4d9803b13512d3e0718788946700ec4d347d5937e1b1c4e2410b938e3b1c4e6810b088738a4638410b821618fc00c89c71d8e085449880d107b6273481680e320d617c430891e103762e84766410b8faa00644c282151262034435e805312be22fc2868507014e14bc221855f122e00f418d810a917f0064068907e8fab0064763857f0032271c0688c7113991cbe68891a684932864087801904aa10c486e8cb500ba37c46f782488bbb0ae46f385dc8c6f2d3c4df45dd9702043c2b0814710c215ec51680111e163352188c92b1d0a25fc3ea891084ef1a6c2ba408b8f0e156442d808b23a21b241888277149611643c3885b14d647da045c7870ab215740458277149611640ba885b0afe09ec2ee91f70e96148c00245dd8ab205d431b85dd0dbe2c1c5b18a188c6f15640ba8c391432115445f45dd8c0218dc1af863503e614748a585dc81171e1c2bf82770116292c22c885b02ea2e9c8fb83b10e961cbc17191d08e5f09dc525845923ee0ec43a581750cd21dcc2bf86010dce1ca458385770ae64a3c241847d014600443978caf1d69022e0ba866900820d1c5518b0701162d8c3008cc88a4718043948bf5022e121422a8c3916ad0c462ac827702ea15fc2ae8ba71a6e0c44198817505622e9c70d824d0a4624d45de8603160a170c5194d378b1a2484483893906421e1c5e08a4b059528ce04d8576882728cc20985770af6131c0084a33828a28ca13ac39f050a0b9212bc6fb0e0a095c13a87d894833a0c23684170872359469b850a8a7f192c29f8a412085355636286f71cca18f269cca4b08b134de60088c32271202679e928b101128860b38372802b005415f48498e4a459415589588f07212447f831b126502564c7891112860254495435386a61e0c3d28945019e42b23c1c93f0d5211646da857f0b0a28843c1893c9a67428c22c87a523de34b48968a31127534b63d28e7122b534a63008b809a3f16b47c34d13894e3bea623c32f10d130262ad8524964f05144ff44c5899613142b94a578e92357a183cbbf01ea0c1c301863c8c77) (ReplayFast.packedGroup 6 0x21f450c8b811bce2f2c091857f1b3d019e03384b1132a17140e286538cde0e122e2c0670b8a3fec4e645c58086019c2588995109e2524498895f062a1cdc2e289b90d52368422c8579182d171602180670962265442789491262257c4c289c10ca626e40e385ef0d6912c64dc84f10962216c4c285c502ea20a22e2c931166e13c4258885b04f617146ff89b9139a26143fb88299aae26ba3fbca4b0a4643ec22c44b19ff6019a1abc14b135e21346ab89b880cf019c4988917130a154c33284db0b8a3a0a033c91700ce12c47c385ad0ab214a407b89850aa629fc19b87cf156a041426d866f1f4a18045df835701ea47cc69885e28963019c25884550182288c08244b1922e261449889c10ca612c2033c5590fee019c7c3852903163cf45f240678fee24c459b89b9122e261401e80671d22167c2ca88098e1e2732033c439130a245c2a980668fef1fdc3fec5591f0e14a40c588088fef24c459b8917130a12c601e855309611ad683086b508ca2e0a3eac0bb0a111f1e34786930992121a38cca4b1e590e3669587aa820b271c082838d139a02544dc803b135e085449889850cb220ca387c03b135d0e361c6870f138203447fd89a31ad2391479a89848e1f271c1c689c101a2265448b87c712621c3c06889170f8e1c6449847c7988226144d18d691b651c6647189848e1f27045978a812102257a1c6c0d1135e26544e3838d0cd21c3c4dc417f8f9e0d0c1cf83f9080205fc506819e8e1f26543e78a7b122e24c46d389490686204c13a8b2f183a257a1c6c0d10f9e1c3c43c8ea30ed2268c6b48e450a5e4aca082c9c7071a1c6494684f1130a04147fd87cf15621f1a082c4f102091c664e38ff50e310e364e389b90be21a643ea89c713721a64334838d13811f564988cd113091ea64d2890d0f4f30744aa4719803203444e646f985fa328237bc9990e7624ea2dfc63b0e51110e2d785e8870b0cf43f941a3934639146144105934626bc4268c8c812b05ec08580950346041438c41a3870a05ec08581a31c9e0d3471b89cd1c0e08541ed8a248347042c43c81a2837f01c417341a38dee05ec08580e30886245c488890d00320c4444881a30be21a640df891488871bdc04a817b0216110c4958931124e1a6400c8311112216fc0d189250e76357449746f7967a05ec0858985062200d2221cb3d012a0e140bd810b0d8a00f422185bf1292136c2a983430c761ff431a463b8e4e18143018071160916fe00c87cd062222443b4893b127a24cc636852f18c516f64dc8311127d110e0bd810b058a110c4dc89b3003222440d189a5214635c44db4443821616f454484428b7b0b140bd844320fa068e04a88eb0345110e162817b01c6110c83985851b3d110e22189651359110e19086c51b421164093919e812b05ec08585bd06260cdc1a78343069a2cf404a8ea30ab21f343e783ed138e3b1c4c289cd122e0f6c4a489310aa6368426d803d1ae211644d7846d0872353204ac3850b7a0d3c0858337069a0d0c0bd86c504f622fc38c8cf90886049c81b84591ae202522dec10b156a38dc0bd8c0520fd14de15f8728895f156467d8d130a15110e2df87c9140e31347cb8af70a3a18ea1c2c17b0d8a30e41c287d5140e313456f8443095e1b1c0bd8c390d8a0e143ea8c4d0756042c3e4876b17da2a241a68882888712bc0bd8c39070a042c3ea87c90ed200642ae855f08862ef2257c17b18721b141c287d5140e16b408587c90ed200644d384af0abe2b3c73d8bbc895f05ec61c838502161f543e486c50ed60c4c62683ab140e2fb40938a8907920d344ab8cff0b9a28ac494438582f630e400c838502161b140938311174e1162235c27b1ae10e1670485850d8e269a188c34318090b260388c6082f7042c164817b10f246fa0bdc6c909e205ec4e287a501c649346408ec68607180c302807085931b240bd89c50f4a0c0c76682c90da61b540718311237e49342a48a09187e11ac1c383850d5e1d72235ce6d011234e44d443118f4a0c0c76682c90d9205ec4e283010c360c444958321205a3b1c32c81c70df20e144bf86c911da21cc45886d30daa0be42dd87a90f4e16d441443118f4a0c0c76682c90d9205ec4e288ed10e622c436986d50216038c651899d1e0e16d441e82f886071b240bd89c502160d0c3b7852f1d0a0c0c49588df042a26a2181c1fd0f4a0b247838665007a0c0a14dc66505361ac45cf43038d923a14783810b06021e941a1876f0a5e1b14188846d087218d46ef87270c0a2c147638071084a46fa0bdc0d105ee1b243d2810b1c6e2fb41a78ecd059205ec3f691be82f7042c3e7870f0f4a1da42978e37069e034417b8ea31c8a267427585368217042c18187a502f61f3c53d82c906060c04257817b02161f3c53d80d105ee3c1c3d28ec70cd21b24235899d0e9216f42a086f7066e1b2c13a8ecd0e76462237bc99d0f9e29ec29b446b82160c0c0bd87a506023b1c2ac8a8110262564766874b0e7611aa365c3bb1ac512be08580d106060bdc180870d0e2a139427591bf0d962674235c5590cd23fec54088131856462422a862722350bde36489a882f70c0c8df817b06061e94180810b01a21d2c3d387490d9226744d4897f12b2071417b82c882f70c0c8df87a502f63b343658303060219a4495897f095e244401e854d0f4a))) (q (q (ReplayFast.packedGroup 6 0x21404381d50c7e025434c86fe83ab011c024806100c60194022841108360c4c20981bb03fa0214040820903b2112c302860303aa31845f080b914ea230418d88cc88970c4c3b7852f0102021c31c843908da2352215c0950cca10aa209c44b1192171447887310825134e04280870c7e1bfa085c2e9062a0c8446688c1038a237426988d910f2013c08585b311f1134e29884d28897112c47885c585d2011c032804900c60114030875d012a021404387010d322392225c047009201840318065008a104422588f50e563b6c661444b88960c4c1cf82e48b6f374c3c444b59db6410a045c52f11f212d410285b501162372273c66711a9134e2c6820485d30ba447a808500ca018c0308049008a021c02384110d52196438244678d4e004a20dc65f11a9104e191885685d32394174841311e238dc7bd814b17da0d3c46c88e111921fb446044138cb21cb4209909b064e0c7419188c1119a2324477839f1a0d104e3008413063a0c8c4668c8b1191104e3e588f90e5a196469242e985d2134c47842e985d2119c189860103fa0c9c18e832311822334464839f209a3d2415882e5140a2dbc4288413083618ac7a244d385d2119c30084d31192139c64588cc89cf07f418d88c11e92281441244d385d2119c04383150642233446081c51ef6052c46e88d91bae2382174c047009201840318065008a104431f808511ea0ba446a446783fa112c47888d50086119c26984e709ef15142a9853911b2230445988dc89cf14bc40944d383fa18fc27b44678c7e02140408e65008e0124030806300ca0114208863f105a235430080850102021c26c846d0c1a10e431e86c50dfd112e023804900c2018c032804514f21042216c60108aa18f42928c990a51106e300863d1f4a0c32209c6010c5a07cc0fa80b90022120434643db935a295c4d0435785623b62083c1071371068e0e5917f0859041e0338967139504165fa815880cf019c083817313720d5c4e081a3020a041c1ed89851112048c83382550ae615ec8e08df1027e296c321814687b7273438789cd0d520f6c4e086410bde068c083812309cd0d5e4e081a3020e019c6518c4107b626e42f7835702461e421abc067034626e4620880884931aac30b410784920a5c0838067069a19a471b89cd130a26e483782e98d522e7a124c1070346019c1a686690abe010448b84f1165e15645a4822f12be34ac0ec80dd049235844a44249820e068c2ac841a820f068c2788b2f130a27042af891700ce04147bd89cd0492257c083894907b626e43548a2502460ba42d68b8a85d32d8c2b98bf508fa0562124c1a3020a3dec4e6806705d22524158815900ba0f6c4dc86a9144a048c2ee8de708fa175403888171ea20922174c9b9034604147bd89cd0e6e1aa451281230bba02244b941a3930a26541ab86b4820f270429784f10ab22cbc4c2895f088a245c18b82ab058a041408384db0c963dec23389cd082e1cdc168837906fe25cc0d181230a1a09e42bd826b8826121415f41a3935e34c46464107814e136c325846708da105c08381a302461432129c8b510ee27da115d2570895048e00c8067042a134c115855f0b2e0f6c4dc8143138227343548c51082e190417490590bde3d745fb885d0122048a115c0191372134c2cb89cd0d523d74129806703fa15fc45e85691bba08ac4e085ef0c8209ac4d1898516b21b443678cb90b6e1fc440c829d173d09ae00c857f05d2134c11589170ab22614757855309b630da115c01900ce085430084d30e5219a465189170b2e27347ae82e912be0d3415280410b8a08c41158949037609b4135831714da2fbc4b944d3803226e42bf827b029627343908c5287033d74130880d0dfa297a091c1231b550ba600c806706760854269866902ea3d7408782e91292165c4e685950afe0e045ae897285d3074415882e90fbf379c03844d38032019c10a89f30032019c0ba8a4b0fbe180426981ed0fee18e48688455052a4454546856293e700640338215137215fc2cb8595139a0e040918d9e938f432c756857a82a71e1c1cf8b392436054a4b3c65b1309259611a85d30ae524a68c088ed93962614475c6611cad23a64c2865b137109c613889ca917f48ac3cd489182d6059c5638485014921fe8dc9193061521ce492893d1756259a42ec0bb0a15216e00b86090f8d21362cb87a0905346cc8da47f781821ca23dec11f0b62350c0bc89a68f6b17e440047219e5a292c09146d98756386a258c6d9130d02be7228d2b0f6902a61c085950bb9019e05489491262261403384b1122e02bc2e2c5c50837041430089b91ef627341ed86a9144a1ca46508bf5024612146d5885d1ab24662057c9a311c62702054c4b1058a429c08289310962245c4c289b9166e3dec4e688f910fe22f4025c6a9038e1cec190841b0c222ffc14d80af0e4217d4211804b05a602a43ed47198a12141c0628643940a3daa258c10509621c6443289490abe019c6958f7b139a190c39b89b920321aa43008a250e523ffc15f84850f7a1fdc2ca8f5d0c32368c11f86dd0dbe19b464780108fef180442e85068f7b307c88f8f5c8d6b1ad44ca471980ce1712258c067096217164ca89a3130a136c2e286b5939a216c64486538e3237a22e2c14b0f7912c62af8a81020a2734329860113720f6c3548a2513c2) (ReplayFast.packedGroup 6 0x62418443d9830e2cc207dca751e120f6407d4421a27a25ba138c27113710ebe210896f129625cc4b58969123a1b341d7442193b61d7c4de89cb12b61b341d88f3286fb0df473581ae86fb1a5426385d7094201dc00b81f686a300641cf87cb0f690bde4a78963162a2daa174cbcf0b620bda043c087199904a60cd80ef02510a06009852880630e7c153803115b108363a985ff0eb5081e1cf8f492435053613d814d10ae248a0a6c27b1592426c754892080671dcc6e34031880209a4153402d805a22d444c85510cc2081a017c7cb13c500b644c802d114200bc0198539006222f400c88a509d616bc2894031805a228429c802f00663092016c031115a053455d8899115200b4019888b0cbe0834297855918ce2272106c14d113222a432f820d110e2bac44783210875083601888ad029a226445481c50aba3064449888f0502222c18a820c850319a43b8420d8cbe10ea0a6c7cf115222e40a68559113a16341068019114a1ddc640420d91722274102c58d0e4232020a6c031115a05340b9888a829b22e44548031115a19643e688bd113208144438281114a03a4174820d112e0532174c8a90d5215d44584281807622a2106c7cd117a00c4456860111721dcc45486a90e661e24407857f113a1bac74842059132154c1034031850200c43a7889311520ba44458647040a0c4c198843b111d081614080310e8e22f400c88a5040a22841068ab3113a16046ab889885d30a04018820d040a22843a788931afa00cc19d8ab32416226426d8bf311390a0645a80cf05021c2c44c864f0c410a0645a88eb113109261c482b31ad60a042e6420d8492083445a88990aa2081a124c20d116a193c44c420d841a22f43a38031915200c40198ac30c8a2262106c8a900321f24452803b1171081610288a509d61d3401780330b5e146a102c019117a16d43a6802f0066146429c8898811716044c340879b7e1e144d64083933224345bc89548103091c11f8141026e11ec02f40658c0218d493381311b45018e53581d70f55018641f905f0d1d01262d78978808f154c4bb4045884223740308063008e0194022804901162f1c0408ce711a902066ee8443040a23c4215808111c203442cb82490106230430a855f14923db43ca80690e32478c05d40818842237404088c10a7a0832040c42b040a23c404088c506a2157c17488f906fa021a174c20511e210ac2af8081118a1f24656408780c2018c0238065008a012404584bb178d020e21088dd0106021c174442b8116081447888d902ea23842c0842b11a910860308063008e0194022804901162f1c10288f1010223141a6842111f21f3420888d50c8a2acc46c84250a8a1362210c421088723d40308063008e0194022804901162f1c0bc88e488430204462820511e231040a58ffb11b223844608df911a9022e22188f508421e9404088c5040a23c41a6808b004d110e10288f10886020446286691c6d110e04088c5040a0d3447842e985d230a2215c083010e15142f5442191f2081447880811c9e231220dc34d18090816102872d11c9104e09d805e85d316bc2da8ddc841b020c043844284131dec3d742059db60814821406b80d60302102c66111a90206040820883ab0ae47b4419785620e7c81d410b8562239a040c10b11aa020446c817511c215142c08204810323540308063008e0194022804902162f1c04088f503fa065c0ea88c111c623742ac881283ab157c43287cf15d9065e0cb88d5010223d40ea85391ff623720eac06100c6011c03280450092042c5e3864d24a202047fd88f4832f23540308063008e0194022804902162f1c32688c10aa6238c46e855905d102162d8844c81030184031804700ca0114024810b178e193404084bb11f1020604088c90f0e07f43d28ddd0b0a081446a804309ed02060fe804311aa0184031804700ca0114024810b178e193404288cd0102083420988d902ea075474c819713d6132c0c08a390bad104e0308063008e0194022804902162f1c32688d50826237429c916688270184031804700ca0114024810b178e193404288cd041a0204041808710163a6428385ad0afe179a106c06100c6011c03280450092042c5e3864d0102235416280831182083446c855305d313646819250841b02c42c1408182160204041852f24a215742ac88c111b20c84680408580c2018c0238065008a01240858bc7010a020418a820c83ab237429991668217235433281d51192042c21041d585d20754478842b11a9075620d834109ce075415888cd0566234402380650092018c022806105d21d7420988f5073e112c1d583b111f22d2c3e589f88897033c0428087073e112c7d0879c88971f2c17188f888371714478841b09ce042c3af441b91e2155446044138e56139c84d810b83aa042c46482b1119a104c18d88c08827075408588c90562104c47882e9008e01940248063008a01843ae81fd11aa219413d88d90cca10442f88e9c8217075420988f108361f3c08588f48837075420988f10626011c032804900c6011403082e90eba1dac20880950d32134a209c323063a232415888cc83ab0754104c8f1008e0124030806300ca0114208865d0e5a12d20eac047009201840318065008a104420981bb03aa106c41641d5808e01940248063008a0184174875d0822)) (q (ReplayFast.packedGroup 6 0x2d5c21787fc85b709ec397910d056b019c15b870d056a1ccc48a89832042150452842b5921a25544bd901d1c19018e16d84e700c60d0c3b7406385b60dac27383430ed609ec2af80410ab20adc297870d00c6140c18882b507f2245467b895c87f31ccc48683f912a90ad66dd82f32055018e16d84e70622139c13d806302930e2437c406385b609ec2ac847109ce018c18c855f00821dac1b58aa300e6052472282f300ce0adc2978707056a18045e742b58e1a1c1c3948bf514fa2d5a0a4c27b042a356430086931942151c8cc8b5b14164ab2031c36b09ce0b6c13d85590a5e01a423887070e121cbc31d85550e52328415a8459166a10e418880670a22205c4b2839b0a020bb47a588510292018a288c2b70e1a1c1c722851089cf0dac85144798dba1a521b5c2db04f6139c29984790b8a17ac37b814b06d517c6493873b123117ae3e78ea28b8b09ec43c82da8b7b1e4c6e78a048b0724f439d89a48aab01ec394806d21b114ce5f682da8a63165c4b244e795120b6a26cc6f7096f0dac23cc9550e7624ca1b5c7a90e761cf216dc2db00d244fa16dc27b21c20b6c393860505d3180c300807100d209ec1cf8c2d209a2ca419f81d310a208a47ab884d05520f8c4d589cb1a9e0ba216dd0e100d209ec394847905b60dac4cf811703a2345c015916e86d74384394847905b60ad41b5916f005608a21b5d0e104f61ca415884790a1e0b6c16f82d917ea168452c8f3b08720daa23ccbf508e209ec2cf842f0a1a141c5ab80c71c210dae034899f0e1a1c1c0d28eed0a210b6e87083a505b60bb439480690e1a0d0419f836a85b709ec064805f0e520b6c06380690e1a2bcc1b5c9130562256c08b8db106d511a604a87aa8717174c008903d0f850d561aa8069071644fc59e846912f6192c26189b088d31cec32b893687170e2c1aa43fd8b5a16c45ea89aa8717192431f8bec86ab18fc13d83550e664384851838b12aa2cf41a38a93156a1fcc29782b7121a0fe639990e10e6e1c3479785bc871743848518b3d0e6609ec31f897b070a010435183310c960bcc4d8436b933e0d960d28a2886ab26dc32b89828633079c517406980d240ba174c5690e0e1c242d882e90f550aa613d82658f960986542879d02a7167c5454135818a05b2034c72d026a054c0348569059a26642bf8cb912f5054e396827b026a15fc86b80690ad2054c7dd425d8316137a0a9cd170b5a047c63e87cb168229c444287c30a5a1494590826d09be1404616413580d215a40a981350e5a435c5a5827b1fba047c6e5872d21ae2d2c4dc827b0e0e09844aa825d2099098639690d704f63f74486831f0ea62a1a09ac0690ad21cb4166872d1332054c86b80690ad209ec09a82b3072a402448687a7072a0e4c8268da507762ce45028e170552353a09ad0d70ea604d45a59140826b1cb40a990d7026a1cb486b827b0e0e09760648a051711054e86b839f0f4101a613d902f00d2054c426839f21ad054e39689a480d340bc39689a504f61cb400c89b908e2165c2b985ad0e0e01a435c8b8880d31cb413d90d724621e5400c89b908e2165c2bd85730b5a1cac034826d00be1ba409f8135a09a11a44b440698b5a165c00c8753032e054c09a80c91ab204fc0348c2d05da14bc5fa8313067e0ebc20486731e75060e0a389c682931b14767813d812a3742090c07b066624d454a41198afe16da065c149002e051403b8019077e2c9c130918d0e4e048415c857721060d942bf85970b2a0e2c851907b04ba04640cd817d019614b409e83f90306159211ac9c312860c644ac418380321d8410a8182827b14bc189813d069a1d9c0c1cb3504c904f6808818282330efc5938145024215dc2ca907b2106097413080190b2e404485180790afa33a41c5857f0292005c0c783fd07ee0c4c08980cb0a5e1d940c141138232044c285412184c20efc5938149002e05140c0813d046a271c23c850d0a0e0d547b7907b00b20974600812107ed04f600c85c70292005c1308d8303020efc0a28077231a1c9c593857f0b2e3d742ca90a320220e2c83d825d07ee0c4c09e806d069a31fc6d881838b6e060a09ec18107ee00642e3807706d604f418990a31dda2e4209ecffd02790dae00c826484c30efc0a48145090a08d47988f5d047e41ea0a4c14502920afc84183bf101905260a482bf031a062c13084b70469052615f8079029206340a2837717ce0daa25bc14506e2203423e86711122017a1aac01700ee3d741258235191e11e47b742f18e8e31d4186427f828e15ea0d2c99f200e16bc00c89aa816b392c496928512b5000e278855f120a211c15587370a7233cc275800306aa31dc2e480df0e6e0aac56a827f05e212ec3fd84e7034a12dc16983870169112e6ba898c84af1364225425389d6300a022c04504a5012e0228256805b00b4022804a82ab00b40aa443f805a011421f451b808a28f228cc0450fb10c16022802d06091186022802d08c10eb6022802d07590086016804500410d66022835885f300b402282f882ef00b40bb4513808a00b4737435b805a0d6a27bc02d0fad139e01687da89b300b43e944d3805a01144fa44bb805a01143fa44b5808a00b43f844a1808a1fba226c045142d112e02287e6888720a422c40698b2e45bc37a806888772dac22c442b96d2127c42d4189861a) (ReplayFast.packedGroup 6 0x267c27581a5089e22144898db104e9113e4da878119d6251220fcaf5248d0d5e57b8f55248d0a2e01087cb0f3e1e7400c828b07920d5c20f8f551682348c6048800883f1f2c3cf879d00420a2c4e189bd0bee0f0400c89ab133e13ac1ab83c7084242343c08d231002221489f872486af1f2c3cf879d00420a2c1e3895b003226ac4898357034a267c6d88c6286af1f2c3ce879f00420a2c1e583c707923d545a0852d09be0a8607c928b17590a2e3e589e7138626f436385f705162514195833f12b62744496428b8f96279c25589b5137a1a5c69186c104d2113c145819f0696494a145d26d1d621f1200ac01920f60dbc150801480431f2c3cf857f0f3a1a5c0ed8d07136a05440b28021128a0a2c4ed89bd1322107c2458c5b06ad107e00c89ab09ca0fec4de85ef188a2d94496834b12250d5e4ea84e908c10a2e3e580ab996e01f41e0927f0073131c2658038804300644d587cb03b62644272879f1a0e05a40a889b50afe1e7434b835724be00844de860113c61b6c65b8f970baa08b2010c99104f617bc320860f083e109c53381bb05da0d0419f828b122624b427c80ab00410e9e0b483a705cd09d6514895a843f1ccc67389a482ff0cc40cb87cf02fe087c13a45118f9e29ea1fcc3f90a2a128629c890488c731ac2c5435593061ccc4bd408596d628d43ee408393061cdc49b4063a05a02545bb4025810a0d544c18463122a154c851808305760ac40318331004a128400c8511010a0d5401280632146020c15d8331056214cc250c471214609ec4538559156a1ca433781590a6a09ec38185950a0d0d5604290a301060aec1588063004a0d54399897b2146128400c89a51b9214cc64682b68a6709ec2ac910c89431ccc23890a304f6019c02882b70e5212bc25085d50fbd0aee4aa873312b9062615d81888a231c344df898313422e6c5af40838106021485144d99632162a25bc4a70767124c3fe408385de118c0428063004a09ec1a18471010624544c183b3114e156425b8eaf0b8e16b461e857f19f63a4479e858a896f0094042853487670214231891500c609ec00c87cd135a2acc60e82b6810711c438687070e6624344bd855307660adc222808287671ccc4bd827b121a1c1c3848559221a019c1d984b715d23aba25bc733023e372461e44a192f631a44d9447193621ccc4df4463810a018c012827b0abe428c1a480c70fe6118c284850b094e3e4452c81652475118e13d90a3069219bc3f9408584f6018c7bd808487f314f428a4365894220c435b4085804a018c04283651686034413d82a9009e0f441e384d886cb018c04287c9004a09ec620866f1d450216031827b06ca1564409806300ce034401287070e1202142c143d18f9e29ec1e8436580c60344722802500ce1c2481342b5991e175a0d6cc8d133501a65dc8a5e80c701a489f81ad21c20aa4031411b818e345c3cb811a835b018c0d690e104f60cfc0eecb4b0f960772031c069004a26f44e586cd00c626ac3838709192907764428a32835b01a449690e1004a26f413d83650e4e0e7c80481ad03ba272c3e582a91c7628cc195908112b5077603490e104f600944de84710e0e1c2436682b4835b01a4870839f06ca24b45a587a1139607744ad8197035a08a21b2cc8b04f643841b28d1700d224b44ad81dd1696272a0eec069004a26f40ee8d1513690d96034895b125a01a401289bd03ba0d54238870b0e0e359c2ef86c511750ba602e8d9a80c7438413d859708e201a42b985ad0032272c0128ac113790096034802500c644fa15ac3fd0f55060e4bd873b126d054e4a1873b136501b677d859f0a11018e0128063214609ec3e78a7b02a6060c540806d0dee118c615418382a6018c012827b2146052c2c187670ab2060c37b862906120eac1e386d700cd054e0318025214609ec7bd87cf02a6348c53d86690e4e0ad43b3818303723004519850d0f3e10bc54542b584f6428c3e78a7b1ef62a0415a928f05d1054e13d879d02a61e6a174c27b1a12348c28588c301390ad613d90a30f9e29ec7bd82bf1b3a1e647188d2307560efc0338c0109be390437b8a0f1105060e13d85590dee01b6851814b04f61f3c53d84b6804b018c238827b004a060c17487670ec219a42ac872f06ca01b415a8f8107a305fc58782691a2d01b65fa87670cd218ec2ac87611ca201b41e8863d1f2e1efc2298c5687a32fd431586e516ae0e2c21783cb1f221cfc3e143658b7e09ea174c02500c611c413d836510920ba45fa8b5721c213fc217916f005619ca174c27b22921ca417490e086cb060c2b280248307009413d855f21c2009413d855f00c6060c3398345873e00ac3d0418384f6031c0c142db8562311a012c06304f60b6c1fc8025018e3b940c1c59f1a2e0e94339811b868a3eca012c2db00c601a4012899f109214a47e5806305b601a4012899f04f6212461583f8804b0b6c2878db10a22143c1fc82db00c601a429982b3072a0d94314818302360f440128af886cb01a416d895b0a1e244c38683648a6701a416d847107f214cc4d585110e0e31da299c27b0b2e4702288c06905b6244c03180d501ba256c54f867289cf180423c418384f6165c8338b8114461814301818287f3438416dc06308e209ec334834310260b6c1b5c87b10c90b6e13d863b05b61cbc3948bf508aa))))) (q (q (q (ReplayFast.packedGroup 6 0x1cc469a44bb9ef6119c39d84bb208626f225dc4671ef612ec821898089773dec66d9043133d122e7bd8de300da3bb220cc2991ef623b21a5c731127a3b4c57742b58d9a2a5a088c5fb1c8e25ca036c1db05323dec2ad85bd00da0d2c68b859f0b2e1e5c15a811109721064861848b0fed1066408857f000a42f44b08419185d0ad611f911f0f8e3c6424082b50a4912e67bd84948917430c83a845513d50d2e0ed85bd05323dec3d0900307c20fb423381111b5a20ec86184950009044603681110f42141c2848a8b085e12748c880ba82230d2c036848b0532076c68b859f047a1e5c15284b90a0a02ec22884bb0022175c829916324ba3c64088852a897731fc1e28b2488a3114469f44b98696273c09484b9081227ac59244b9a4661f1c11c8011171e149a036c6070c1202ec036885c892b435c89f448b8b2e21f48e0921b08fa2a2a233cf7b0c9108f62cf8d170b2e08f442d433b93422664522803b11290cc6304885c801701d400589ad0f92269419d8299104200fc4c4857f16220cc2222c5fd0f39021e41283d100620d42005c075134a1e1c39986a909162f04005893d04922a82005c78709162f044c489a50016021c640400b888a01d4005892508ce2692245c44500ea1f340058925134a29ec4858461127a0c846d0845908cf049c36d8bd1134d118657d87cd06224434124866f00fa0f2c01c8c56888b002c28a424986861f345558d6b04920f6409342f9866e2b2c1dd84671b4903ee39986b280eb269403a89ad0d520be43bc800b124a269417c893d00ce01d44d68179134e2204433897901f618045c08537088a00b4485444580ce26944d68179134e18044bc800b00fe26242af88790836265c22a842d1f0e1096316837c8837136c2da85b30a721b143758e890a0d0be64bc84db0016010c03389a500ea26b40bc89a7110201fc4c4892510ce106c4cb8e450b6612cc369829b06d60be4485441b934a1aa40058881124a219c427834712150d5e36984d2868f154c01e84db08da2ddc14d84b3087212e468f82f881f7002c230892480eb01fc4c480670f9e3dec4d480fb15d6156403a40fb8016382c492407f81f613c4005807f067600c63e78343073e00c4734816510010cee4d289a9012a3ebc4bc43319a1625e20b9c5cb158901fe03380fb001601fc4a9874b134a1ce443987530f9e0d5a07dc9ad09e2194c5e08c81134901fe278807f01f605cc7fd8195866205fc71b417381f624f44bc800b124a26940048ffb121503ee4d2873900ce002c4cb8e450e9225e407d8cdb17ae269c4d481730d9621ca0b9c9a5132e336c26a89a681f726942128c43135901d65078996801703ec005898900ea15fc4d287cf104226a45be897881f7002c5e080748017002c4858143134e25e44d280fb00ce336c0bc8997188226b207dc00b12161f3441a404b803a1f9425d400b81f625e40b989a700160d1c55989970836019c02586c5184e1efc2d683c71716254a025cc911349002e4d28173134e03ec4bc800b06762acc4cb841b00ce0f1c6138c908017160c49e89a512f205cc4d386450bde154c08180750afe07f4433895309b6118c4cb8495194e105c00580a70a19002e18b82ab00160b4c0ca860d009505ce55d80fb820605cc49e83470082111407d866905e503ee2228173127a25e403a857f134a269c2f786450a82265c24589ad0e6603ec87c81bb1a92143207dc9a702e624f40818979088a15044cb848b135a26942f782b1170e2d6404a8de700e2079407d4541934a269c03a857f18823a444d6841715a5111608180750afe11142a0899708c73a442318cfa8a8311144d3848b135a1f342878b8689171f2420d8066888b040c0b9893d068e25e43348ab5132e33742c586690aa61f3403385b30d8a0254300848b0c6905ce08182c5088a269c06689530cd205cc4cb834d008208ee6bc823a888b05cc4cb85bf0837269466d897882e701d42bf8c410ab23a444d6841702e6269c4d2873b0d52314203ac5550cd2269c03a8989083625e44d28657069a2acc4cb844519b6150403389ad03b626a420f8f4d12a5155655c841b8b1615542c18567134e19a420d45678b8a26922aac075131226941a385550ace31042ac89ad004e269c2e2c1790b7f1f3403345678ace265a2c5c7cf1359159e4bc84db0a7215543e6862300cd155603a898912f20d1c4d28ab3176e265c4d38541135a18c44d480950d323be22a0c9a519b6019c3548cb91df216b45e4407580ea242c4d2873912f215142128541134e2bc47684541934a332c4cb855d198a303421c8d4a80eb150449e8555135a01d44d38555135a26942a0893d0e7225e42128c510d2e20922aac979134a1aa43c384f11156269c7278e008a8302c44d28c0712f1106e4d286a90a2e106c033451f876e19da227c40f089d1456492846112f1122e21c8c2488c326a404a86651065113e2288fe2883f0f1c63e8a7f189a2cec2e6851f05222e621abc9ab1c62367495a80670956159c1d583bb12a61d2c1ab82e313510d5e95a8d9d0956159c1dd895303520e3c7bd8d070d76168c0b282a7069e33d2145cb57057d09d603d80770ba500863e5828b083e39541ab802113861e7c3ce84ab0032348c11986c1100209a47588b310f820f044b787cb1caa0d5c20f8b310f820f1c7f780191356) (q (ReplayFast.packedGroup 6 0x76400885d703ea38e42168abc83b3180c497803d23b20764105423b87860c1c49a86dd20c503e6074806f1306136c43a892f0ab2245411d834305861494294818b01f108ee497806f12ba018c4e6874b01d2260c43a8559214642ec11d80cb052a1ff429485951e7a33ea14ac9150aa62f8a11dc9470556428c4db8dfb125e01bc48a831b01d201bc48a806313060b4c6a180a719f6088e2bf8c3c8293452403840e9934202a4037891501d224bc3348abb069a010418c809912ba04840a4823b128d067e17e87288243257403189cd1536116204cc34d0cd20bcc04c40e983fa018c81089a1015201bc48a89cd0ea603a4362813d0c0204840cf895d063603743ee8971019614dc2428bcd0d2a091414a419f97021cbc699412181521d4c03189cd13424084074813d0c021b140fe806f122a14f43a480750ba204844ae833707b631dc21c80d5177e2b2c699902b120601c42408473218104864d0806300ea01bc60740e981d2257403789150a7a018c4e687490e361eaa074c063139a1d240548a0f0f56271469482228153018c29a89bf00de018c45385590152014c3378c3a80a70854651810f01d232d402984d9085e124c7af8e1f033e048488e40e98ab23a443528c208153018c4df88a700de26dc4e684630b2a32ec3fe406f8abe02a4037814301d20bc410a8de70e521c0c19842f180c614d2074c0a90286018c29a80a900de260c0a1863f00c626fc4538727136e18dc82e855f042a03a457e84390a4a447462488d722c503ae5748e98815303ac19e838500c6273405481c506d634cc0fdc2b90c520752054c0eb070a18fc72e833d136e018c4e6905d137e18dc054904b0562031c4348c611a360bfc17840a9937e0e1431f833d00c627340ea8d8f03b226840079013015226b2075c92f136e018c4e6895d01d63c144df417186b617a2075c8652146018c4e6895d0e9600144b888791306136c4a382ab125e0c5431f855f02061d4c259817101d615e47968d430f561b1409e911b03f611541be852482e327343a589a12042055c29c8cb90bd215fc0b8850706b6105c22042e1922a25744a3831710960e64571428980c6264c0ba8c4a83f3312c4c941bd8e9e2ff20d7c289035d069e0d381f881f303e49458be080c7260c4db80630c361f340de803f205a0b64455899285b32acc7518271869a19ba0dec27100c6260c48a801900162e6c6d789a080c726fc4c189b70cae06f403142cd892e0fea0dec1bd04e224544c18e4f125e00f44db86570aa6136c236843910e20764230820b925e251c6fd820a837b260c13889150aa6006413d8bc1037a264a138c9830032013c13d8bc1132615140de41fb9f9a446a0a7c14f00ce05e40fd414f82f2053c34d8019001634ec16641fb83f640720bcc5ad15f6019c0bc85ad15f6019c7228a4b08b209c4636912d203909c62d68afb1c8a019c80e86a904e10ad6525825682f3407415a84590f4a39143c385ad02f2180439482d917ea0ac42428b6303ae34ac2ca83b116a2368a16cd01d056a1aa422c808918d90ad63d28e450b5a292c7c6823f056a05e60bc901a856b180429b848508f22ec433641fb82f2406c3d28e45042207ec0a786a9056909c63c385ad04e20064033901d02f2406c0a7821103f60ad62ba91f884e305d412fca4b0c02332412bc5ab16c506860d08fc6815b02b40598256847b3c4c5bd422f826a266a0fdc1351245053e4ce81358b6a16bc03380190015044615b8d5c80ab0f2c02a40f39ef6076c14c834b073e09ac0798793140a1ae435d80c9209a04441038b3306823e3c0ce8135020a3f9c28681250816087429090ef030a14c40a74111819219ac02081110a1a3bd421884090816005c1148509067e05642b2823d07ea08bc5bf81fa847b05b454886fd0bb6444429641119bc6032485c82ed0a1a14245fa8313067e0fcc204856502da0ebc37e8d7281e70d2c135839f08ce0a647bd884d0f42044468b80f304be065c0db823d17f20ad41f7423d9bc609c20dbc341036d03ce1a5839f0f42345c426826b05323dec83a823d0e4e2fd434786930d8a03cc20584c90022414c8bf828705be0b6428583f70a5e227c2ad8e4518ca09c211ec34b073e1e842cf8d170b420a64135884d022208f42338f7b201205641f682e1209a106417d82b517f10bee17d89ca88330fbc4e589c1228238b21f7cde30afe0fbc4c08913032626aa1f7d0430e5a4a42170c0710c0e1a3c34980f30992067c008917f050e0b841fb43ed873e1e8411e829903b60f8c59480710c0e1a3c34990531e0509ae1cf81db056609ac1f690031a2e08fc6bf8c0b07c610f459443ed8566076c50286b91c6a03240ac83e317b221446a7434b85323dec83a841906960e3c13583ed1e560fba1f6c4b90916119c821426b8b2e486c09f826b10550d2e20c848b05323dec83a846707da12ec1a58adc8977391c83a83ef937a3a344d543ed883212ec020848b1ef6119c2cb83ed0f42125434b904313022f744de43ed83b61e5c0268a8b07da0e8c14c8f7b20ea19ac23e8f3107422fac6c68495000a42f44eb923e87430e841f783ed1df9106614c8f7b1396252439884188977119c14c8f7b00da12ec4e589851292268c3988b1a897701b47bd84bb128a24dc4a0893b18da14fa25dc06d091612ec4d88f7b136a) (ReplayFast.packedGroup 6 0x1784144802724e50ad6098895d12be05be4a887cf03b64532098c95f12a200cc3c3895505761aa403f894f02de214c2d986ef0da61b5400584b501960d644a54033804e2404019894f00fe25740a585e10a9204c4733894d12be136c16141318066253c03f895d004e04c449982898ac6204a098c9510066253c03f8027120225740a585e116cd00ce4a6803301ca019448d802712662554332890110a600b2072c93300ca246c4ae87cf03b625646d389548067019403a8951006625743e781db029625640438a0f12bd00ce019878700ea25441a18065004e255415d863b0d520394230895f0dde002c650872922921e245fa857f090a210c14440e592aa1aa43c382bb12b2283c6ae82b480eb0d0c032891b0cca009c48088530ab2338454e895512be2574354834680cb01d407282f112a201d4334878712aa0aec3548e4f12be1bbc2d9800b0d8a025474b863500ca04c451384c512c90bc603a86691946253c03f80e58986257203ac95705e203940eb895105e625740a58d6d00e90bce2c28051056b0ad400542f185e2009c07281d707f2254215ac01912bd039615a855901c90bc6178895d0e1a00cc629895485e30ad462082f1029635b2178c2b51882075c03ac2b5188225440138074856b253c013807f12ba255c1a68a9d12aa0ad44a68563115600fc7c242b5929a25544ab895f056a336c620895081cb0d3467082fa804f03942af82f105e61d8c54e804f05f2009c1da42f985e20be407282f30ec6157c54e895d12aa1aa418483070ee90c264aa82f920690c1e17882f30ec603942af8a9d12ba0c1c4a6804f12be3a5c184841b12a10c26027855f223615e422a842d084a1492183c0e505e2013c17987630abe0bee54e83b485f3039443280e512aa031c17882f30ec618fc2af802712ae17bc772850b0236105c3f4895c85e721e407242f194f603964a7834f01ca1db42ae894d03ae254445189571c9a0a564a7807f12ba136c4a88dd70016034414a8f1f12650b860ba82d39b72254a161ccab0bc503964a7807f01c90ad64af894f02ea178470c429584f60064525895f1a5600044a54289890a18045b1850d171e1024523801084cf327c595425f924a0064498425b8dc61732098d0e30261095e302860301722c12090cd3300cd01fe12b807f007e048212bc07f029e0064005858d181a1eca11dc03b136108ae6ab8976840b1ea44cc41f9967a07e20fdc34f07fe0fec13388b683f32ddc01a41b183623d620f9cdd31ab905ee0e2833d0f6e2cc46c3862d1fb105561eb85cc824301fc00c800b0eee163439a85b680ff01fc0a7812100ce1e1c1028a44824307cc2c6806702aa01fc090817b0f0e0eec69941f383e605543c3807f0b1a019c090817b1a660cdc0fd41f389e216343c387210e6a07cc30085b683e705543c384f100ce01fc090858d029e05ec19b81f903e61dbc39a85630456001422c82b91f3221fc88184531add07e603391691a6505ee16b81f8824301fc278878702420554158814f00ce1c8411587ab144605ea115c0670b1a1d2474042058b1a1e1c3a288a3252501fe033878709e2163403f8175001616c43d8407f82aa081403384f10b1a232c0e2920b00fe08ac00585e31c360eac2d386f31cd908ae0aa84f10f0e232c390858d0e6a08aa03fc15509e21e1c10288cb00ce1c842c687350b6201fc115c5230b6d082e49b80b11209081609081550f0e13c4390858d0e6a16dc3008b8103f336d422c412189e205d4005812100cd05560fc800b00ce1e1c350803b00ce163439a878709e21c843c6851704b625ec43589550a8a05520d0c1750a4600de0ba8601149600dc3948bf503421d5a0fcc1f90f0e13c410241f989e2292c22c878703f233bc49f41f980ce292c22c895516d616b40ba825f0d0907c601d895483ab049c3e68337080e075456584cf18f507661c18512824316242d892930b621ddc5854109926e24e4682893e81a7482c4828907121a36446864007800e0e3c17c407592022534750895680df2f7c4a1406380c601bc4c1807503f102a67618bac80eb01bc0ba806300ea034c0548a4b08b2273481b81c514622682069ca4b02ea034c50c81ed0cd22ed430086e704ae2b440c5822b003502a603a82b100de05d403189cd144641da03ac06f00c6257405480750aba07c45258d1908b101d64db806f1326257403a892f122a488c4a380a900c627342b181f102ea148c83b4075930601bc03181f900de0424054856300ea010406986e7160e01bc06986010e52018c4e68a4b224a1164334895d0e96264c1a682b517ea0b82084c0a90aba01bc4d089931306136c6eb89ad14960482054c0a900ea0764084892e83b301bc0ec8a4b03e3018c4c1806f03f107660ec81fd00c627344ae874b00de09ec22c82c50009076603a80a912ba251c1a4876f03b226b40378a4b08b2018c0fe848f0a4634620ecc06300de260c2b481f880eb01bc4c989830a8a01bc4c9806302ea01d427289b713062f0464940e98daa3302054c915130602a41a6806f004e0a22054c983136e195c03789930a9a334c54c892e80df02a4074806f01f319a4651406f81d202a407c8337156a01bc22a824d0c5e0304184406f80c601bc05480e901f21cbc19b8ab50ab229fc48a898310ea26dc2928529031608ec0f880f50c06))) (q (q (ReplayFast.packedGroup 6 0x328429b83730176017c5028269026606cc285827905d215b452f8113204506ce2ac84090a4a15b417441338ab2141c67d840904f208dc29440bb80b221b40f140a5817e001c35f81b3047e09fc00580a50e4e0acc15f80bb0ab2075434b825300be359420487fd018a04cc68b806321463572129c4ab0e21075634689f108f6359402f416b80c6357400541278ba2063a05dc1b3014a0db415f82b30e4e02fc35f827f048a001c7bd81270ba202ec2af854302d6300402d8161031e00442408da282d7001c0528727017e1afc0d9823f04fe0afc05d855f0a86049c2e8836d048a05ac28681d50d1a11ec240805f100600320eac16b0a1a06cc11f8f7b254105ae05282bf1ef62f3205dcf7b179a141c6e284ab093e1a32052c0bf0d7e06cc13f8245000e379c39486010d160d2c1b880a5019a02ec28385091df6128c5bd846308ba049c18685d109a2063c00640bb9ef602fc35f81b304fe1ca4300834b0bda049c05d40038eee037400188fe8177156405d40a5817e0d2c1b883790d7e1ca430081b304fe002c11f857f02d6345c02f80630eee029415b81d48177018c0038ff3001602fc00489ff21461ddc52282531e0102960d98245014a003405f86bf04fe08fc1a5837102d6017c25387290c02379c6718b7b01761404093830d031e30842e8430d87d60fc43b640a5817e1afc0d9827f001608fc68b80630eee0d2c1b8816b00be15fc1bc87290c02379c0038079014a338c0938c3f1e01029618680a4869706cc05f86bf0e5218043458de704fe091411f813b0136050402f8011056e0d54252834a86ab02fc35f87290c02379c04d81b3047e04ec02f82b7048a0504008868b04fe1434251834b88ba134409385d084ff091411f80cb1f1a3d7400884c7145a09fc1b68de6836702fc35f81b3043e1c9c71182be843f379c0a38376836702fc35f81b3043e0d266f3809b06ed087e10f81b3017e1c9c15982bf0d2a102c283855f180209e4510421f817e21b41a4821f140a16a210fcf6f163d06ce0d9821f069312ac24f8690843f02fc0d9886d043e14dc7a28bcd0b52143210fc0bf00be1c9c6bf85a9036720e428640bf817e0da404887290c02379c0a3800b0276026c1d58f7b078206cc03386d7148906ce67d82b70b5102fe04880be82330f541e9800c81ff1f2435540bf836604641d5800700123dec1df83c1069214dc05f860107c20f742ec8ab301fe174410f43498782019c7bd8063017a06cc08c800b1bce181c24083670d261a5c7b286ee817f001c00483c102323dec1df80bd03660afc29b83750c0208fc340868b017e02941868349095e03fa1a4c55f08623712186c2b701fe157c44680cc856f15645f240bf875602fc5bd80bb00be087c26084cb061a140415b430d895a140c15bd1390ba1087e52f8f010a9e210452241b38566379c1c48ce32251046605e929b090616547ae857d1ede08fc0c683750e4e49aa003c2b9061a001c00c80cb00ce04646f385dd1432043c2cb8f5d028e018c40688610ee60eac0088abf15aa291208cc3370572001c186872902322ad43818e910366189c1f341b3861a001c065911d1f0e0f3462a4119800e0344031821f01c60ae41868729019606cc30286030e5e051c7b282b7079a003408c8a2c856f0ae48dc918c8367087c00382b9061a1ca406589d7056e0eac8b481b30c163c4c1f38384856f001c06880630032402c0a78c8500cd087e10a800683ab1e3415b8471043e0d52003c1d5000d03362af87d4813f050c0664013a04e019a003c013000e018a009c0131eca002c2c2833715960eec033877d057216dc6f3878d06f2354404f8da4868f3af43dd433d801e019a115c07f131e11ac005408b9332261c045822a8663181c340813b06e90c36003830980c601fc4c586a91496002c3bb8a10860f160494940078f9e001a17dc45912dd0be603389ca85e70ac41868a771a5d086622a863d06be08648b842f18f96395457a8ae085c318040f688d3126a2db400d80c101ee3e947e64263871e1f2c1e08d6b0f8218cc5984015871e0a643e583c111f61e7468b859f0b42098c00a42d38f960b0e62d925f09e904c61c482b305d60b9c19f81d2801725e4005813113550aee158832b105e2a9c1fb80f709ad0ad61958742852b47645ba4289878e1f2c59f818b04cd07c67ef8524803b007427b87e2836b0cd415c887e831b0a4c0c684cf00210206122823f0102004423b8f17082502f61de80bc80270eec5538393002627fa0bec32b056224d41fb84d702fa240a0b7c9dd208504c632d89a481cb269400c89b880eb01fc031406593ba1d62019c0cb0eae0afc0a38377145a0914008402d92661cc4475402797ea151a004c00912ba00cc4af801903e2254a004c03312be1f24016800912ae019448d80271202253433788e31d462542019c0090f4a0b4c019895d005a165c019895d005a0024013846302dd00ce0048e94805b0024170800900ca253c03f895d004e05d42f0895309ca06d4939400992aa00cc4a68065001201d44a7807f16fa25744ac814b006100264a680651236009c48089330012253c3328853005a0392019c13100661f340328295129900ce3e680330796309c03e806512362534332828912ba38bc5bb4289803201943c3808701c904c6098895d056a009c4a78b4d0296) (ReplayFast.packedGroup 6 0x4e0888062801b2674431800308b21d3c1578bf105ea001e0ef81e10c961d3c06b80d9087e30c2001c079000e018c0a7800d0006038c009400780ea001c00680791fe6000c07180d11c621e6404a80671c8a30d203ac09b0b460f3c95a80748137003400380791fe6032c04d80af00cd032e065855f069a1f3c95a8a331b39032e0658063069a2a72065c079001a000c3c3834d19c20dec52240138136004a062c1390509026e03c800d00061f341e08b3a80f3000c071809b0ab209ec52580791402018a04dc00d0006026c068838f0f9e0b64222409b81360034031807f018a21144c68921131609248d240c581fa019c001902d0d7a018c066800b019642d406290a31de1032e06580ff001a001c2318eaf0702170c05e40ff801a001c15982bf09be14a42048c2081fb003405fc7cd05b1026e05f8c410006085400580cd013614cc851409b817e31040318003042a026a066c003012a0034071800700ce416464a40bf817e262c006898d12ea19140018095211637d205fca4b001609ec006800319e2038c003800909ca01fc03181a9017e26ec4a1874f180502fe0018095001a304403f80630b4606a4525800b000e002405f87c91a7a1e7c1bc810900162a3c06940bf9496002c05dcb0100cd003600680bb0d2e000c07180070012374c03180d10f3a025400587c900ce16c4777400d800602ec6e980630d2e00347b6859f0f36001c00487c900ce1d2c071809501a2325400540bb817e02ec001809503f103162af8bc310f102fe00682b307120d0c0cf40af8006038c05740bb801a19a41a68ab5000e393c69580670006038c26180af80c6053c23440a58ab20adc1d9850a813707cc00540919a162662006c00d00fe018c03cca4b00061f3c1c78444801b01e4048800d00cd02461e087cd0b9d003600180951496038c00380090e96003203cc0070012261c3a88a4b0006263c03c824900ce12c45eb4079879e24840018de0801b2c543d5400380060c246ce800d143e28140488729140a1f3c45f815f143e001c052867f06e60a4c05d80af013601e426784cd0065026e33e82bf0006026c37840af8006292c00580a5140a1f3c45f815f143e19fc1b980bb00ce1df41d586c5000e02ba05dc6e10231029650287cf117e000c2d1800d143e024415f879906ce02f42408694813711546db8b5681231c9c19840338a4a14b42ae84de801b003450f8a05097a057c95a400d8006292c123800b08561e6c3e480670b62000c525800b048e10ac3cd87c900ce1df400380090e96313a001c0bb014a1b1405f8091001a031415f85370276051c0a086010d0e37b41b7800300ce001c7f98e450136167c019409b9eda16a2001c091001a031404d850d086201740988091018a0334006809b0a6e142405d8147014a05046f68e450016001c3008ff300123dec29780670006018a062c00d017e379c303836d01fa1a4c20580c510da09f2062c00d1bce0db430380fd0d26102c23d809102020acc5c6800b0176029436280070b5203fc06240fd801a379c1b682b3017e1a5c07e886d0956281485180630afe16a428b812281fb1a5c07e8a051bce0acc8518091017602940b580cb1662158207ec0a50cfa003405d86c5000e20ac09b800b1bda03160338d2b1c8a325a006c0a5017e078c6f382b3001a19fc1b9826f0c32287c062842f0d850316286850702ce152a006c0bf014a078c6f38091001a0314093850b0a1a044c07e86aa824f10bc099805e8227040400580630eee02ec0bc80071bce029436284ff0b5211ec14584cd08be1b6c08940c5812202fc05281e3020200346f382b3018a3002080c27f1425031605f855f0202013c06241018d561c6407ec7971a2e08fc1b940c580ce02ec72280071a56029436280339cbe018a006c0bf014a078c30380910176001c006816702d203140b0837300661e842a182450d1203f4281810100c605e400587770d8a044a07ec0bf014a078c6f380bb0516133422f80110db6049a006c0bf014a078c006840b0d1221b4286400d817e02940f18de70c0e02ec349836101fa003415e8ded0dc2117c5ab84ff033205b2006c0bb000e02fc05281e30c0e03f42af854301221a4c13f800b1bce0d848b182b3001234ac2e88e4503161e840b6819900c6019c2af852f001a1b74001ca45000600a20c5c4ff02ca0a2c0c784cd001903f604880bf014a078c303869304fe002c02c80bb0d8a001c2848d1702ca018c0bc877701fa0404089c38d00cd040615e8ded09321db4138876881fb181c05d8007020203f403c818b15f60d3c3b7812f008619a47f140bb814a02fc00380910176044c0d9813b03c506ce2ac8d6500b6181c20584090ffa458c294852510fa2cb407784cf0bad044e05d8091014a02fc089805f056e06cc0ea81e3857e306c29b41d5812202ec089805f056e06cc05286c5000e00246f38607085e11ec1598e91051611448b18f311802345c008800b00c603bc3bb8a5f0b5a096c0338edf0f5506ce04d8de70c0e11ec8f64113817602442ac80bf047e044c2838cfb069204ce39382bf0816447a089c0bf0ab202ec0898397047e0174099880d057e284c2d44133817e156405d8113072e08fc02e809106c6087c2d44113847e0dbc1b98727057e447c509840f050102ee2ac80a5017e19ec129867f1ebe)) (q (ReplayFast.packedGroup 6 0xce2ac803300c62a0400480070072019c3a5800308b20ec47bd80950296002c0918a0280732ab417840339eca00cc00c800b007e07ca019c00700ce3d94001845900021e1c07c80050e9600240e28353167a136c019912d121a154c2ac8001007a2902019c00308b21e1c49384bf0111008e0a7813680270bc403140078072001c001801900ce05d401180a1160e00cc0a5812300262fe402980f1085100e6003814b00c6053c00c900b0296018c03380010246000c22c87af148a32e40288ee310de26c42c883048047001c00c8067029605d400180228067001c00c80670296018c0ba80030b5a053c0508023956a328c19b8442800f1d4c005803900aa034c01180070b5a16c417c87cd007e04045a0841f140e1c749368033054214b2011c0550a5e482c1a78a9d1782018c01c893901a6008c01f88448047000c22c837f04f6048c08840078072015449c80d304f6048c0018459000e018c5e0837f004600fc0884023807201540468062800f034c00087cf1ff6241c00382231041001e4c6800b131e02ec0118095131e034c7fd89070002422c3e7898d13161914225885f04f6107c004874f14ba24841a680071862000432284650c1d001e18b874f000219140018459055a343c37f8007052e0bd408683ab104d034e4c6810900010156000875302320be43e680d31ef6107c04a8cf1001201545ac800c80ab1d4c08c82f90f9a034c7bd841f001201540278047001608bc4cd8c63121d034e00580630b0a0154000800308b2034c67380fc8233046402a8f7b1a4e002c2d886ac82330154031800b0b0a000c22c80d300a203f65ae893a81a7002c2c281ad0001015600580010ab2015403385b101a60cdc5408ab500c6161407e84db187a179c487819101e2308c74d812d0996010c10d8935151a175a07ec05500ce1d1c00581231d19034e00180090016015403385b1087501562ac804f1472308425b8462807301fc03180390f9e13c413d81190e2e015401f871d083e111400483790e9e034c0ff894080ab01fc03187cf09e23fcc19b83c7151231f420f80fd0512099c337821700a9046601c8119007e00042a2800b0b0213c46ab896c823300e4005807f00c61f3c278827b09ca048c001841f09f900e60058581000238140334035981a00060018459000225d403f80630296002c01a806702c600e4898897c8073000c22c8039126e00044ba807f00c600d4033814b00161f3c13d84c3000a1d244bb8e531c2900e6000897500fe018c0a587cf17da0e7c01c897d0cd201260188444807300044ba807f00c600d4033814b0016058c001874719c900d6000897500fe018c01c803f06a200e401f800112ea01fc01a89050006116408c82af00c6052c3e7827b126e082c18b82d106f2111201cc035120a0464000897500fe018c0a589770092299201ac00112ea01fc03187cf0296000c38e8a690c7e04941e5838b028619a41788087007200d20a1c00112ea01fc031871d029625dc001845902320abc6c9827b024625f45d7897a824b00044ba807f00c61c748d0834f14d2052c00585811b261f3c13d8c4d0f86133c5988b7503360ffc0fd82251476049208cc00112ea01fc03187cf00123a1c1e38a8918fa313426781190e3a05ec1338b7504ea0a240cd8d4118b10466000897500fe018c0048a81078e3a1c3e780fd0ac6173c20f41138006018c03f82ca817f0bbc7b3811314ca0552042c337061638fc62e408381261162034c06300fe2112009d0a31e02018c033800308b200143a3912d1361000605f89770ab2000401f897f0f9a443400c800b002601a455682d88027048c03180831ab5000605f89770ab2019c00088130e8a021405f897700ce00041a18ab50ab2204c091800308b219a408c891f0e5e2414004831b0025021605f897700ce00043a58747001225f4465872e800302fc4bb800308b224dc00087cf00c6020c0428ab5028600240af874712fa07145e2897b120a429448f415f8006116440a87448287000c22c874b1d4e20544be40858006116405f89770626021474340018006116449b80bf12ee156453f8ab300120d343a58183000102fe05f850f02863dec3e785111ce62a240bf815f083e4394033415f926e130c50a4143817e018c0af816700ce050c3a4816082870cdc28781430cd22edc18c80410131059e00c8c7082c3057c03180bf000611647a7872f126d04660018459009e032c08c415f80c61d4c4bd874505f2050600c803b001502fe09a8123000611640048751017e013c0a0415591fa369c48640bf80121d440018459026a048c05f890501ba31e400580190283321c033413b9ef6179209cc009026f000c21d413395362662091c00308b21d4c3c2877f0245049e3df92490b99048e005801905f104660418004822f16146da41139246365c4ce4047817e011c48441119ba61e3a084d1a11622261c72d8b5e820309ec5cb806281ff006400540d381a6002a07ec76d18de158a071c2df0fbd035e06b800881b3149412e852881af29ac03340d18c02045c51140cd8e4e095a065c87b195102fe29e84a0815f05542c7409b86061ca2049cb6b001101e68ce806680eb024c0314013855e0ec4554400d801a00fc7bd833a801b02fc4bb899d0032002c027890913321a640098b430bca0eac49d83170019) (ReplayFast.packedGroup 6 0xdec2d986c50baa00dc7ae803104aa20e48ac8964806f008c003834300ba479c0828bf5059100c601180071ab2000c7c58816804b001c0118343000611642ac8ab5221a204c0338025006227841f3866f00a6175400480a500e229ac3628858806300340128007004615644098063002600040058585007e00dc7d58030807f009400380230ab2204c1a18ab507360ba4772846324e219ba01bc025001a001c01185591026018c000910d00ce0d0c55a863f18d226ec00180370a0a19bc12a84af07be4a847944037800e008c2ac881300c600340128585002600047728031987a243a012c0070046156488680670026000c22c8eb90e5e024a009c023000e0d0c00185ad0026156455a8f87221a019c2d8800b10920282009c5ad001a053c1178013029e00c4722400d8c3600340fe866f000e008c5f6806306862ad40a783110c36402c03381231611003630d800700460d0c0068025006e1ffc57588130ede29142a780c71c060adc02182211f2206da01bc00d004a019c027800d067a0096000800700460064005910d19ce1ffa006c023000e0d0c0068025006e006400587cd09d62acc4914037801a1c5430d812300ce00dc5844025801a040c30d8001004a019c01b8051007e012403180470046019c30d81230006014c5fc40518c36009403384eb009f002c0a5805100c50126033803f1489009600380230686006400587cd006613ac559833a801b040c30d800700460d0c01280490f9a0c440068ab30012248c08582b1078e085c47b808480930094081861b000e008c1a18067007e291455a866f0046186c012810300ce00fc5228063006e000409c8053008f002c2c28c3c807f001c01183430246000c22c8f7b0f9e00d455980090762488201bc00700460d0c01b814b0f9e2acc72240378b5a019c00380230686000c031814f156a02843de4035832a001a019c0070276008a018c14b00c5009600081351e69008e011800706860004012814b17da204c1cf8ffb00162c4431f852f006600c472280370cd200d427d85ef060d00d6012814b00463fec0198e4500622fa401a4037800e00941cf87cf02960122018c03300ce008c00380251ff6052c000898b130e336c4c684c30062304a019c007004a0e7c5f687cf0296008c1a18087100206740628b32804b00043a9806300fe00944c3803305f200645b9800a8067018c03f8025130e00044c586a910be09ec0038123000611642d980950da600cc01b8921053635dc07d81d915a900ce031807f13161aa40918bda804b008c031807f13161aa400381230006116438e806700d207140048a6b012a06845ed4023800e008c03f80631026158c012803f06a10096011807f00c6052c0128be9023e00d2012c007004601fc0318bed00ce052c00584e50002204c2b1863f073e1f3c905834309f617bc2d88581012e4a4a011c27b000e1d4c01182f90032002c8868563007e263c6b8806300721792011c0070006008c031814b17da05fc17b40238f4a482c04681750f0e00040038023034208444c782771241008e3d280070246000c22c814f1cee158c5b587af1d721b640044007804609ec00380010006116401280670066052c3e784c30016011c7fd80050e96002419b8a890c7e376c49c89211316241c8f48321007a1c5c1ae820f059e1a5c14b837900e9011e01980070046052c012800b098609ec03c808a8067008c031807f1272000c22c912d1315009601180071c9e0094004803300c601fc49c8921062a044a019c0250012001c727802300720bc42d68033069e011c72180bf00dd011e00382f10072009472787cd0c021b6c03e8f97036247641c54033800e0bc472a8039004a393c3e6802319c2158c01983cb03620e2c2658871000e0bc43e680391c9e3954011800119c2158c01983cb0716132c0c68025003206c4588800319fe0024005827b024643ac7218581146e0242019c7cd189a02240cd8b30804b1f3400c8007066e0f1c03e802500c600e406940258456008e0198007004a393c04f84c300ce00240118062804b009418980010066001c26d804f02961f3c288804700aa1e0c0698e450bd2064405d83ab011201dc0fa91b9202e0c3a05dcf7b00ce02542d34089859a0ffa027c033000611643a9804e804b00cc00184590ea60094027c0631a660be400c81170015009602780550abe14bc0008b3d0066048c0a58f7b00160254044870b004a1bdc0a984db026a02ec39d890d0b0e039434b869f0d3a0aa4033802923a612cc06d841081cb048c33c40bb80024a7c5bb40899ef6025402a8b3d01760222069ca89078e0bc4626862d051102ee3e780330002034c05d899881a71f3c7bd80330002369c4ce80bb80f2235c1304079800601e422c4075823a1e8a02ac001167a246449380551ef60254527892a80ab00cc001845900c604845ae80190b0a002a027c04f0be2249c01989231232000c02a800b04be052c6994055800611642758075000611647bd8a811256294c004404f8066013c02a814b1ef61444540800b001202246d3899d183a2442044c095253e07e202ac04f0066000400184590ea6018c6d0893b1a660be400c8b850015013e019800300aa26cc7bd81210032013c51c820480ab00cc001845900aa3d94696869b1aba039202ac03300c6052c2888a810409)))) (q (q (q (ReplayFast.packedGroup 6 0x20f422640ef8006037e28f83b906ae1eaa03dc05102be0144081807b0b7616e41ad86d5076e362203dc0030206147c1dc87ab0da60d6a03bc6010dba083a029d04300da2772026c00d009700b4246812d006d003634b8117009e025c0068109009604f45bb404b8096054400680910212025c08b804f02261a5c01680b503fa037c01b806709b61514382803f00da000c028840301f6057c28c404b82a200340488109012e045c0278113005a02d4189804d000601440258b1d0ab600fa026c117009e02d4016800d021202440a884db012e040c34b81fd009a07045bb83b90da604f425a806d0fc202648f8404b89b6040c0fe800300a21af404380530c0201dc03d801101de09cc0f586df032218f421c846d173a0ee4025407b80f6115c10a852481df0044151815c80ef01dc0778527042b237c0bc40e18022090c08f40df8382000c28f404581c2037c0224151822e003408480b503fa00b40658113006e02440238215009a07048e985c102a10706026851e82a3045c0068109016a07f401680cb022600dc0488047042a013404b82ab00ce1a5c269821702a21c9427684ef09ee070430841518206027c502815106b6031400385e8842f045c26d804e842b025c02780670d2e000c02884030f160b1c1c38613084611342d98b9f10361b5414e40ab80a2000c3c4400d822e03fc10a800d00a2013c062800709b6236a006c0ff022e085402384eb00fe00b401b82ab01961f2c006829900de027c42a400d8f96085403f80ff022e00b401b82ab02261a5c08888af00c602ac0068032842b03fc08b802d006e0aac08982150222085c01c8095115e0b4c031421780062c7402842158ab608440a08050842300841298a8a809b1dec3bf877d00c60bec502804d016f06740c5813f097a05b405b81630015045e06588eb022d0576001840107fe186413783ab017a1ebc1d485ad0b6205740cf4171808e001c2e48170841f05d4346420b82c20682016c117005a0152102c13f0015080e162832301f9080603180c517ad07fe0a3819e83f70e3c67582fa803707b400d412d862e00d2093c7cb18fa0f1c093812d0ff107e60488085066a308c74d824d091107de580817e83e7062c0f941f5818a30520f9c17b00bd029615880a482f305e40b5801083c70ac41d58fc5105e0cac5538e0f0569077e0e38e13009d03d63f68034819b0c8401a40a58b5a031439491490c06033407a80a483b324d478a41498ab614b413c8455029107560d0912f001507167568ce9235a067a0dac545009d02a619682b10f4245dc17383a7039a074468b80a88367482c4e941b1967a410a0d7c0630d3200920d2c9dd167a274a066c6050c060ac419791031f26033200bc1af03ee1a3c34a80170d72131c0d240f981f200da07bc5cd01ee42720d6c8c7051e20ba09bc7cb026d06a62b485a4834b15a4243400b8af6002a0d0c5730015067e2bb800a828f051c00541998ad6002a0cac47f0015063e2ca800a831b1664005418b8b3a002a0c1c56f001504fe09f800a828b0514005417f8b2e002a0bdc59b001505e62e3800a82eb120c005416b8b86002a0b3c4750015058e242800a82c311f4005415f8e6e1e1c0018d7a82ab180c00b84551669054e3c38556829f180c10c40e9876e03a2076c3c704cd02b619a80ec8127024c5e7401f803e02b20a5ccbd0065050e02e820282770f0c7744139926a06d209bc39f13bd04d630c89e6825b0a443a041258f962212091c49d0819048619f8a58823f18045d840e58672039208ed21500a1020612380808233489c01b4117a1e6013a089d12100490446876803e821b27f40314109a1520be2080cdcb004903f629d806881cb03c407240f9926e435c47540e583da3e4c1878727018211547e6818d0a59036e0788a6281af093c41b40d396d60152000c001046902d600080b48197000424a40c58002069205fc00107f9008600080208157000405540bb80021082052c001086d011600080448143000489d409f800208ca04cc0010935025e0008648812b000484640938002416a048c0012185023600090e08117000483a408780024352042c00120e1020e00090bc80ff00047f74079800240e203ac00115ad01c60008de280df000471d4069800224b2033c00110ed018e00089c280ab00044ad405380021f42028c0011391013e0008980809300042b240478002267a01fc001132100de0008944806b00044894033800226f2018c0010cd5009600089b48047000433940198002276a009c42907862a9c002400d800226044c888ab1369001e0008eec80070004003800b0eee000a003c001003224a43b980068013105422a844e800f0004001c9c91cf2455c00089c90aa2260a000c753000e008c006800100060be47278460800700940048003002610ea012c0310003001c011800d019601040128035001a001c01982010066000404a8b3d006e40b45bb4037800e008c1e88a7080670254019800b004a048c3e680671a56325201acced006a026455d4035800e008c397800c8067001c01a82b1006200cc3944035800600640338013010500ce0068023000e0d0c10a863a8063001c26a800d801a00c4005400d8046000c22c800d00c63dec2888033006a025406b400d801a08ea018c00d0032052c031802300ce00944cd80070006) (ReplayFast.packedGroup 6 0x65c0e680e3036501961dd8e2680a73f1454f82e1078a08f2002c00d019e032c059805301d626cc08a8969000a019400c818320850196065809700c904560678d8f0c4903ae02980b3019600340678655022a1dfc0028065060205bc06782130a5e03aa08ac0cb022a23ac4b041158caa02cc065811b0019019606780e50ea9014e00680b30196033c029811512d2001406b89690efe032c03689dd133234d44d880c10756019208ac0b301960034099801905ae2cf2029c053049e04b206ac1ed0efe2b943d583ab0d8a006c31e80d50872201c662897680a7032c02980b281832db40f6801b01822a347d2806b0f720a7c2048d17022904ce6c789dd15b9014e32a80528237363c0b74081871e0eec44d82b91aa235fc71382450102046a096c0cb0425046e0a2813f028e0044502805f0c0e1a3426781c0816702cc080890d154a24fa059c65501960266038904280d7180403540939a5203ca006c17b001a1a1400681d7012625ec04c8551106d024e006895502f625a40eb813300da035a006c0d70166075c0bd80930b620032059c1d70166035c04cc341073e402406381b7013203cc08d8bf51bb221440118f3b0d761a4c16084908237076c079811b06890036006817f0ab604b20bdc1d702ea05ec06588eb12f505ee0eb80b302eb42d406b40b38002279203bca050c02400c03b817b0166017a05bc38f016d00ae0bc802a82db18043948023058103861c78d5101c104c61c782b3037e02f40c5817b00be08fc6bf8a1d07c62e92070c2b313fe35fc6198130814705fc05e402b81c2067c0a2801080131804015834521a21ca40048bf4813b20841d087a08013058c004400b8d76028c04e81c3001605b40bc86830cfa0fa4710404b817a0e3c0c5817b140a017c11f82a50396012a05ec38f0f42486c102816302ea1a0c15f80bd1c4d075e03881e4801b024c0eb9179076200320b0c50702c214220f2c0971c56434c3af40fda19a03f20f0c2fb0f0a290a0e2c5ad0381070e0e0819f0316017a0e0c17b041506fe734818b02f60e9468341a1872a1e720cccea7006506569008c331009064e06789dd14dd062609e85a6830f07d4031418593ba2b6a035c06b0f71060e2a8897a82d721c436d81e7004618d2035c10f00d61ca20b0c25503a9044e0d78112821305840cf81a10ab609e408441678a1a0954005416185aa06820aecadb051a1d7a096c12d0a11056e63984e6829319443af85710e5a0402096c1d5038a141a091c2f9010a2f5a08bc1af05f2044e09e804f012e2dda088c1e50311043604e8bac80b7017402d921b140a18041c7801c81df13ac3c08bd705f207ec01040658b6a2c32006c0cf1fb605fc0068a8b071e0e8c51f87af0f5a2b542d681a1033e12740b08d8d0a0e143418081490221003606780ef0f5e28fc0328fdb02fe1e84006810d24361ae409f820502c60e42086c0cf0f5e1c242d388eb1e0d03be7ed817f0f42033c2d685b50342067c086811102fe067c0d080cf1a46095452685070a1a156c07782791a9e28fc6c6814909c10446171899c821b05fc90d815b021101967ed817f033e1e9406787af0b4e08243848a3f027e486c7638655021a410a006c3ab1fb603bc0bf80cf0b5a1ebc3848a3f20060eec05e90b5001a05ac03240ef82fe0eac06780ef147e1ebc2d681a1033e0614823810984aa1432077c17f200602f41de88fb07c603bc024850904a60d1c13c819f098e002a077c17f02f206840cf8167032a04fc1a381ff11863eb2073c57f032605fa070c1750341026639386090c0e06fa047ca1b03aa0bb203dc00b0342061c663404d82c6181c346404b809627b4059404b8e4e181c0a38374805b2a6c17d401d80ee0584794800b0342061c0704001803a044c084807b022e0134025802d000200fc047900301321e8454580b500c601b430081610d1a002c1ec81a0816b2d4c17d40998226042408b807b009a023c80182fb19be00b2047c07b022e000401f804f09b6044c0848091009615fc0bf85b117ae018c0368047000e188a000c1130212045c00e807b009e376c0478001022e0134016804f1bb605ec0c5805f0c0201dc05982fb013229aa059c23f223e02f40c1907a813300b408b804f1bb602d40bd8a8b0316017c02682a5039601dc300854509e2136c02586c50d1a1a3c72c8163033208e417d801116d6039c04b8099018a1374296408f803a01ec026808f0226042408b804f0003000409e8faf0049023e278900300ee023c3d08a8b02c212b40918432803b044c048810900f6045c027804d0066057417d838f038209ec08890030f0e045c01b80670096040c01680b503fa15fc0f086cd0c96136c12c8aff03de151407784e91aa602cc09681c3083a007423741ef8d9a3be20f0c6cd0c9619d40d78b768383045c019804d01e61e840fb800081df1514366864b09d213e438f8c0d0b7603ba0aec11700663a9c016412d8a3207bc1b2411381fe045c03d804d04ca04442c0804f0a8a1394649802480f7045c0288113028201ea077cd530c3e18740f0843e80f702440848117000600b401b804b00f603bc2dd85b9025a147c269412d822e00dc028800300ce05742c985910259057608b803700a2428c00180670f121abc358815182be1132077c04f09b60144001806702be179c2c880ef025b)) (q (ReplayFast.packedGroup 6 0x2e002800b006600240c38009000a011c00580330d9a0314007804b243e0bea00ac005004a002c01985ef00320024023806700aa00c40d780630d8e00f417c80ff0f02011401b80010556007c0658c3113f6183c27880150892111c17d851b17660eb44118404803f001402a8045006e0aac00080330d8e17bc13d803f1862183c22384271aa6072400f8d4706f20082022c005073e008201ec005001600cc0188063001207d2018c00500aa009400580330bde0024023803105f203fc14c826309d609ec0f040318f4a001400580330012011c062800f00960282017c0050066011c02780f3007e0314451400b800a002400580db05f2080400580db000a0be416b8009008e00bc06080090666001c16b81ed008204440248a2309aa2d845a282d70852016c315806a805f002400580070c02001406d82f905ae0bec062802501aa00fa016c00500ce1df4392877d02ee037a005c0050012031401280470016018c04f812301fe00bc07780f88017001402a8009008e04bc17c800b006200f4051802c807b0014081804f09b60024062804709d61df48e9803d02ae05c2014c045005100f63be80e8806300140278009008e00fc6ed804b0059002e097800505f2013c02a8009008e00d406e80310016039c1a2400b800a015417c8009008e00d406e803103b6001c63b800a80630014004804709e600fa004c009019e00c4045809105f20b8408940318012036c01c8094804f0014009cb77009d0026002800900260e7c01081168013004c00480f31f1e0b840134009800a004c01f8009000a009401985ef073e008417c86cd00320cfc027803117a61a5c01e82b1240500f61cf87a1067e376c0f982a503a2068a004c005007e004c1cf802105f2013c6ed800880270014009803900661f2c161806301fe1e042fb803701b6015415580cb007a298401f403d80261f2c1618039000a099401082111a462a2c30c855b0219004e00282f9022600360068005006e032c009803d007e01643898005007e01a40ef802480b3001401b80831b1e03d4040403d8026032c0068005006e01b40498083011618040dc845500d200d41908025038e2cf40278023007a2c8c31c4013800a0034034802505f20154008800505f200340658091010604cc01f8059020100467828032801b001417c801105c200cc366808b001a09ec01280190bde326c04082fb013a03c4009817907c90276002800d007e00dc01a80b105f200441708033004a1b34027803100822f4c34b872301390046002809100aa004400282f90066326c0258ea705f50046000800d002101666ed804e802318040028055007e0be4012804f1bb6012c0b982fa801b03cc002806d001a0154048867500de0be4027800b00e2136c3be85b10c0217a43d587af16d6064436283ab05f60e3c0a78536800b00440028109026e0e7c5a587cb01fe04940d4805902ca0a9c189814d021200143e5812505860d42092c011000a0424092813b0626052409d832b14e62d2c68b826d04d20e7c3e58e5505e24524758822d0e4e0c0c1754011800a042409b8b4b01fe0cfc09d81a9000a04245a587cb14e60cfc09a83c9079600441e0839f074e05a439392611a462e3c6f687be827707745394109827600143e5815b02120f1c3e0926d18fa055406580f91662049c0ae8203241608320aec7cb078e1f049368c7d1662049c26786ed050e099469181d915161864086c4a90a1a230c600810c827703e40aa8203167a04ea0adc00501f2055410180cb00722774106401785e239543e580ff0db618047cb801723b200420aac0050212036e63e87cb078e1f04267814502aa49b43768b3101b60a8c7ca88cf197d05563e58333078e31f43e084cf18de317c6f6882116ea060409a830b1bfa0fec5058693093e2a2a0a2c33318fa00e40f682888277001407c87cb0586064a097c2f1007239543e586db0c02098c7cb8011099605ac5c741098212045600c80010196426a084c001000a03e401c818481870d040ce80c3025d03ae19582b101d6045206cc1b7201206ac1144027873e0cfc17e85d5068a1ca4013859f0b421154090850101b1001600288e88183030451183c50786116c035404982fe01240b0405b9b821ee400d83c508b5002e0bf804b01e60584300805b00922a2c08487a1243605e428e8729164a002c36f8b708267008c07981550c0214da08dc6632135040605e818b00ed02a64ee815c80a7025c821400d85c203ca002c005073e003408d8053167a02a408081451219038e1418fa8815301c4029872d0361014e029800d000a065c82681cd0266040407189b11366065c0e6839f24e24134158813b04960194128827b1a2e02a467e8b0103a904ce029800d000a41340cb81cd0caa038c0cb8cf1073e06ec4f780a881c70b5c7e28a9f05ba07b465283ab19622dec2298a550c79014e002813301c604044868053167a05165c9892680a7001409980e3020200340cb904d073e49c40e68053136234d413d80c91a2e486a05cc8510172074c303805d0d2606a40b1413f835a069c46340eb81d624d443f4133873e003408dc2db01ad038e32a800d000a065c1cf80e3022a046a096c39f019205fc90d411b81e606ca08ac32b056203ac49a817d23723ea2075c60110a227b40ad822881c719540068005209a) (ReplayFast.packedGroup 6 0x4606b80290022198c0388034802300a43318011005f27740164011800200a400683130086031c2ad8fdd1f5604ac2bf8255094e03c47c88efb002203640db8a1b007100a6019802913ba014a015c001018e000e00080730c02002c0ac8121031a000a014c033012e0264015800d0626035c00080c70ab63f747d5801b0252129c3938bf503e23e44090845500ae067491d40278aa200b2008c011063a009a00bc027063e005a00ec011064e005a00dc0010ab6056477284a71f55000e0008bf502c6000c1ce807a802b1354000400b8c0201740c7801c800f042c5818001018e0bfc81540038002058c0474001802a00840128141002a008401286a90006000400d861b06260be40058085000e00a403480750222013c04b820100822ddc5cf86010d8a0a5c0308226800f00540058047010a0be401080250006000400d8313006e032c08182010b66180436280070046020c31a83bb159604e435f84532205001e1778067004207f400383288017005417c8021004a1aa4004801b00060004027809709b600bc014806905c2002a017c01b0006000400a80cb03f203946c7808280370054010801b003f001407f401b8062005605980150002003200ac015003e03e41e380af005e080c0f68b6d00362eec3938fb1052a49a2017c015003e02bc054401f803e27740658052803f033c00f802f0076000410191a901f900ee00f80cb0235007e00a80cb001a0004072807100a50056065801f007600540248d348077007c065803b1282046469a403b803e00ec192890f00e2090201dc01f00a2052a00fc0cb007600f400f8015040627a2028c0cb13d100f601d80f9040600f201dc03b022900f64ec881e807700ac01e803a80970064016403d878e47ec5a380088077277406582508057041c00c802d0aa200f2014d0cd019a00da003c0071039004e0c6818f00bd000e00180ff001a003e012803b0041000e04b8002800b009435480330b0a0012003c02901f60542001c00d001e00dc0128031010a031417c80210052019c07d815f089a000c0038054801f025c0068025006200dc019801300d2003c01082f90d52012c17d86011aba00ac122811f02c614da009c033004a00c402582fb00421aa417c8051027a004a028c0210d520be4028802b8a2e35742bf802a80a307ac36f83bd048a3872025d12d0041000e00180de800b00140554049800a0472022c003163900f600287448073000c0a94035800a10d2019c005011900c60028086805f0014856402d800a455a014c0030805009e002895c80430014028401f800a251a00bc0051229005600289be80230014497400d800a023404b909a8013001400180d7004a0144354803f011a2ea2003c00500a244b417d800500a20b5c694806923c2018a001c003000b001c002804501224134158808b013600140038045012200240cb80850116078c1cf800d01d600140678007008a062417c400d800a033c003804501220294045400b827a1bea003c005019e00dc003803500160014067808b012a01e400f8126801700140678007006a002400587cb0072395403f8335078e03b40cd8088801700140678025006e002403480150109001e00280cf000e00fc01b8025001201a40058085167a00340d7835c8017002400280cf00d21f2c6d3806e800f00140678037001201a45aa8024800b001c0088045002e001417c800b0b62071405f812d02fe45bc0b18fac8017001c0088045002e001417c826b05f6002c0694017800e01140048005167a06bc03182f90d92009a008c005007e002c02a827b000e0e7c012801100420be400b80bb05f61dfc01681bd006600a4062800b000e00141cf8021002e0282016c39f00420be402a84e3008e0664014c00902d9005e008800700120acc00b81bf017a04c43c981f303160d043f581cf01722ca200bc007000a004401f827b001216042728017014e13e490582071e921fac50281a911e602e200bc39f00420be42d8877d05662ca41a08b1701c100460038045000a027c03181af004a002c02a800705f202d40048b3d04f60e7c159861103761fac17282eb18662b341f185f9032a0682003c009021201a401b8011000e1f2c017806e800f042417c8011006e002c02a800901960094018800d0106011c051877d09d603a400b80070be617d4023877d23a600a200bc0a30efa300a008c109007e06d4084803f006e00240058055004a004407f87cb09ca00c400b82c304c600cc0238cb305f500460848025007e09ec01b800900d2002c02a82f90062003402380c501062a0c01a802d016e01dc008402d89c60aac2c084e9005900c608480370012018c034802f9b4e0092005c005001201a459e8025001601140658037038e007c0d7809f0c21007e63e87cb078e1f0426780ff0f4a002462f829900fa0b0c0568ccf007e2fec01a400b800a002417c800b073e065c00f813d00c6283c66c804707560aec07182b4803f001417c800b056200240cb885100ca0bec3bf832b073e03ac01986cd1746011c079813f05e6043c68e400b800a00940048069006e002c0238015801a003a005c005006e009400480690016003e6d380628017143c06580050012020c15c8081009e00bc26d86011bae00fc6f381b880130024005807f010a051403c400b800a005400580db05f1))) (q (q (ReplayFast.packedGroup 3 0x2014c0730001009e0ac8000803b050c000401ba20a000200cc0c90001005e16f800080230acc000400d867e0002003c00102ea005c0068007003a1cac03881b0800f001c00b800d005200040088007002e2c0c07881a4800f005c00880070cc600340138032800f001c000401781ae003400c801b21a6005c0388cd68037006c04b802e803700040638011001a0c4c2ad8fdd1f56006c2538bf51f22048420481b7033a030c596821d07920fda00cc019002200d40004019800200441588ab70032003418983c7155e07a458180f70a5e00b201ac9dd05622adc025402980523274019c91f063a2532014d1e51241) (ReplayFast.packedGroup 2 0x74006802b0052000c020800b0032009c019805f002e0134152801b0c5a08c2010c045007d00760038013003e001c01840138042001e04b800700390046008802f007200d4301814700250076038802c8027007400981668003034400040398136000201bcd45000100d68a4800080670414000402f9942)) (q (ReplayFast.packedGroup 1 0x45a000c0070026007c00e8037000e000c01182f900020074003804705f6005454d8054800300740008003800e003c0038013004a008400e80110012) (ReplayFast.packedGroup 0 0x70026001407f8001000e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2474100 : (runProg 6 (evenMask 217) (s2474100,get4 s2474100 0) p2474100).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z255 := (m.upC 5 0 [7, 13] (by decide))
  have Z256 := (m.upC 5 0 [7, 21] (by decide))
  have Z257 := (m.upC 5 0 [7, 37] (by decide))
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
  have Z383 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z402 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z408 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z411 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z425 := (m.upC 9 0 [8, 11, 41] (by decide))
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
  have Z471 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z473 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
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
  have Z513 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z532 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z538 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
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
  have Z632 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z647 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z648 := (m.upC 13 0 [15, 5, 45] (by decide))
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
  have Z691 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z700 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z703 := (m.upC 14 0 [10, 6, 30] (by decide))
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
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z768 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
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
  have Z849 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z872 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z873 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z876 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z882 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z895 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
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
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z962 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z965 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z966 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z987 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z989 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z993 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z995 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z996 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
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
  have Z1065 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1073 := (m.upC 21 0 [23, 5, 53] (by decide))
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
  have Z1120 := (m.upC 22 0 [23, 6, 54] (by decide))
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
  have Z1170 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1190 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1191 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1194 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1216 := (m.sepC 24 (by decide))
  have Z1220 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1229 := (m.upC 24 0 [26, 28, 56] (by decide))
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
  have Z1280 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1281 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1283 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1290 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1297 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1298 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1301 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1303 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1309 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1316 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1328 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1356 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1359 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1360 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1362 := (m.upC 26 1 [24, 18, 10] (by decide))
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
  have Z1428 := (m.sepC 28 (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1455 := (m.upC 28 1 [29, 30, 24] (by decide))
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
  have Z1532 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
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
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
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
  have Z1632 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1676 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1682 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1685 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1695 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1718 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1724 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1743 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1745 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1747 := (m.upC 34 0 [35, 32, 38] (by decide))
  have Z1748 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1749 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1772 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1783 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1821 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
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
  have Z1905 := (m.sepC 37 (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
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
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1952 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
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
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2072 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2078 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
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
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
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
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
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
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2496 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2502 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2506 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2528 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2531 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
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
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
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
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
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
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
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
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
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
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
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
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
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
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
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
  have Z3915 := (m.pairC 1 0 35 0 (by decide))
  have Z3916 := (m.pairC 1 1 35 0 (by decide))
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
  have Z3955 := (m.pairC 2 0 35 0 (by decide))
  have Z3956 := (m.pairC 2 1 35 0 (by decide))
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
  have Z3991 := (m.pairC 7 0 35 0 (by decide))
  have Z3992 := (m.pairC 7 1 35 0 (by decide))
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
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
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
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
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
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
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
  have Z4065 := (m.pairC 26 0 35 0 (by decide))
  have Z4066 := (m.pairC 26 0 41 0 (by decide))
  have Z4067 := (m.pairC 26 0 42 0 (by decide))
  have Z4068 := (m.pairC 26 0 44 0 (by decide))
  have Z4070 := (m.pairC 26 0 49 0 (by decide))
  have Z4071 := (m.pairC 26 0 50 0 (by decide))
  have Z4072 := (m.pairC 26 0 52 0 (by decide))
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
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
  intro h48 h56 h64 h96 h100 h105 h112 h114 h120 h122 h123 h125 h173
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u105 := negOk (f:=f) (i:=105) (fun eq => h105 ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u173 := posOk (f:=f) (i:=173) ((endpointIff z 44 (by decide)).mpr h173)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u32 := (R u96 Z1587 96)
  have u57 := Z2912
  have u121 := Z2913
  have u205 := (R u173 Z3733 173)
  have u207 := (R u173 Z3735 173)
  have u213 := (R u173 Z3739 173)
  have u214 := (R u213 Z3763 213)
  have u178 := (R Z3782 u214 214)
  have u179 := (R Z3791 u214 214)
  have u181 := (R Z3808 u214 214)
  have u184 := (R Z3831 u214 214)
  have u185 := (R Z3840 u214 214)
  have u188 := (R Z3863 u214 214)
  have u208 := (R u207 Z3875 207)
  have u190 := (R Z3878 u214 214)
  have u206 := (R u205 Z3881 205)
  have u191 := (R Z3882 u208 208)
  have u5 := Z3893
  have u69 := Z3894
  have u140 := (R Z3432 u206 206)
  have u148 := (R Z3508 u206 206)
  have u154 := (R Z3563 u206 206)
  have u155 := (R Z3574 u208 208)
  have u157 := (R Z3595 u214 214)
  have u164 := (R Z3652 u206 206)
  have u170 := (R Z3707 u206 206)
  have u171 := (R Z3718 u208 208)
  have u176 := (R Z3758 u206 206)
  have good : Claims4 f s2474100 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),Z3424,(R u1 Z9 1),(R u1 Z9 1)⟩,Z962,(R u96 Z1639 96),(R u121 Z2525 121)⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3938,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,(R u71 Z1139 71),Z1890,Z2733⟩,⟨⟨Z526,Z4017,Z526,Z526⟩,Z1359,Z2156,(R (R (R u56 Z2883 56) u64 64) u184 184)⟩,⟨⟨(R u71 Z721 71),(R Z4110 u100 100),(R u71 Z721 71),(R u71 Z721 71)⟩,Z1490,(R u48 Z2330 48),(R u57 Z3122 57)⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3632,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,Z993,Z1704,(R Z2618 u179 179)⟩,⟨⟨(R u65 Z408 65),Z3959,(R u65 Z408 65),(R u65 Z408 65)⟩,(R u96 Z1191 96),(R u70 Z1941 70),Z2758⟩,⟨⟨Z569,Z4037,Z569,Z569⟩,Z1389,Z2205,(R u57 Z2927 57)⟩,⟨⟨Z792,Z4130,Z792,Z792⟩,(R u96 Z1522 96),Z2374,(R (R Z3209 u122 122) u125 125)⟩⟩,⟨⟨⟨(R Z189 u100 100),Z3900,(R Z189 u100 100),(R Z189 u100 100)⟩,Z1041,Z1751,(R u56 Z2648 56)⟩,⟨⟨Z457,Z3979,Z457,Z457⟩,(R u121 Z1261 121),(R u71 Z1993 71),(R (R Z2802 u114 114) u120 120)⟩,⟨⟨Z618,Z4057,Z618,Z618⟩,(R u96 Z1413 96),Z2232,(R u57 Z3001 57)⟩,⟨⟨Z854,Z4157,Z854,Z854⟩,(R u96 Z1564 96),Z2401,(R (R Z3259 u123 123) u125 125)⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3918,(R u7 Z285 7),(R u7 Z285 7)⟩,(R u70 Z1091 70),Z1800,(R u56 Z2664 56)⟩,⟨⟨Z493,Z3997,Z493,Z493⟩,Z1309,(R (R (R Z2063 u100 100) u112 112) u120 120),Z2846⟩,⟨⟨(R u70 Z670 70),(R Z4078 u100 100),(R u70 Z670 70),(R u70 Z670 70)⟩,Z1459,(R (R Z2270 u100 100) u112 112),Z3095⟩,⟨Z916,(R u96 Z1617 96),(R u48 Z2440 48),Z3351⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3446,(R u65 Z22 65),(R u65 Z22 65)⟩,(R Z974 u148 148),(R u65 Z1670 65),(R u121 Z2532 121)⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3944,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,(R u71 Z1148 71),(R Z1901 u69 69),Z2742⟩,⟨⟨(R Z550 u140 140),Z4022,(R Z550 u140 140),(R Z550 u140 140)⟩,(R Z1370 u123 123),(R (R Z2166 u105 105) u122 122),(R u57 Z2915 57)⟩,⟨⟨(R u71 Z729 71),Z4114,(R u71 Z729 71),(R u71 Z729 71)⟩,(R u96 Z1508 96),Z2335,(R (R Z3179 u64 64) u190 190)⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3645,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,Z999,Z1715,Z2624⟩,⟨⟨Z424,(R Z3965 u114 114),Z424,Z424⟩,Z1216,(R u70 Z1950 70),(R u56 Z2764 56)⟩,⟨⟨Z576,Z4042,Z576,Z576⟩,(R Z1400 u32 32),(R (R Z2220 u105 105) u123 123),(R (R (R (R u121 (R Z2945 u105 105) 121) u122 122) u123 123) u125 125)⟩,⟨⟨(R u65 Z824 65),Z4135,(R u65 Z824 65),(R u65 Z824 65)⟩,Z1532,(R Z2379 u112 112),Z3231⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3904,(R u6 Z257 6),(R u6 Z257 6)⟩,(R Z1051 u69 69),Z1763,(R u56 Z2652 56)⟩,⟨⟨Z466,Z3983,Z466,Z466⟩,Z1281,(R u71 Z2000 71),(R u56 Z2808 56)⟩,⟨⟨(R Z627 u69 69),Z4062,(R Z627 u69 69),(R Z627 u69 69)⟩,Z1417,(R u48 Z2236 48),(R u57 Z3011 57)⟩,⟨⟨Z863,Z4165,Z863,Z863⟩,(R u96 Z1569 96),Z2422,Z3291⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z3922,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,(R u70 Z1099 70),(R Z1821 u164 164),Z2682⟩,⟨⟨Z503,Z4003,Z503,Z503⟩,(R Z1319 u122 122),(R u57 Z2074 57),(R Z2853 u120 120)⟩,⟨⟨(R u70 Z677 70),(R Z4083 u114 114),(R u70 Z677 70),(R u70 Z677 70)⟩,Z1466,Z2276,(R (R Z3099 u122 122) u123 123)⟩,⟨Z929,(R u96 Z1623 96),(R (R (R u48 Z2460 48) u64 64) u176 176),Z3373⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3501,(R u65 Z27 65),(R u65 Z27 65)⟩,Z978,(R u65 Z1682 65),(R Z2563 u178 178)⟩,⟨⟨(R u1 Z370 1),Z3948,(R u1 Z370 1),(R u1 Z370 1)⟩,(R u71 Z1155 71),(R u6 Z1918 6),(R Z2750 u125 125)⟩,⟨⟨Z554,Z4027,Z554,Z554⟩,(R Z1374 u123 123),(R Z2191 u171 171),(R u57 Z2919 57)⟩,⟨⟨Z739,Z4120,Z739,Z739⟩,Z1512,(R u48 Z2343 48),(R (R Z3184 u64 64) u190 190)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3816,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z1003,(R (R Z1742 u100 100) u114 114),Z2636⟩,⟨⟨Z437,Z3969,Z437,Z437⟩,(R u121 Z1246 121),(R u7 Z1965 7),(R u56 Z2768 56)⟩,⟨⟨Z580,Z4047,Z580,Z580⟩,Z1405,(R u48 Z2224 48),(R u57 Z2950 57)⟩,⟨⟨(R u65 Z832 65),(R Z4147 u114 114),(R u65 Z832 65),(R u65 Z832 65)⟩,Z1547,(R u48 Z2385 48),(R (R Z3235 u64 64) u191 191)⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3908,(R u70 Z273 70),(R u70 Z273 70)⟩,(R Z1056 u69 69),Z1783,Z2656⟩,⟨⟨Z472,Z3987,Z472,Z472⟩,(R Z1292 u154 154),Z2005,(R u56 Z2813 56)⟩,⟨⟨Z633,Z4067,Z633,Z633⟩,Z1421,(R u48 Z2240 48),(R u57 Z3015 57)⟩,⟨Z882,Z1573,(R Z2429 u112 112),(R (R Z3311 u112 112) u120 120)⟩⟩,⟨⟨⟨(R u71 Z308 71),Z3928,(R u71 Z308 71),(R u71 Z308 71)⟩,Z1105,Z1852,(R (R Z2697 u100 100) u114 114)⟩,⟨⟨Z510,Z4009,Z510,Z510⟩,Z1328,Z2117,(R Z2857 u120 120)⟩,⟨⟨(R u7 Z691 7),Z4088,(R u7 Z691 7),(R u7 Z691 7)⟩,(R Z1477 u125 125),Z2317,(R Z3104 u122 122)⟩,⟨Z937,(R u96 Z1629 96),(R u57 Z2493 57),Z3382⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3545,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z986,Z1695,(R Z2567 u178 178)⟩,⟨⟨(R u65 Z396 65),(R Z3955 u100 100),(R u65 Z396 65),(R u65 Z396 65)⟩,(R u56 Z1170 56),(R u6 Z1925 6),(R u56 Z2754 56)⟩,⟨⟨Z563,Z4032,Z563,Z563⟩,Z1379,(R Z2195 u171 171),(R u57 Z2923 57)⟩,⟨⟨(R u96 Z768 96),(R Z4125 u114 114),(R u96 Z768 96),(R u96 Z768 96)⟩,Z1517,Z2362,Z3204⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3868,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z1034,Z1746,(R Z2644 u123 123)⟩,⟨⟨Z450,Z3975,Z450,Z450⟩,(R u121 Z1255 121),(R u7 Z1977 7),Z2787⟩,⟨⟨Z610,Z4052,Z610,Z610⟩,Z1409,(R u48 Z2228 48),(R u57 Z2954 57)⟩,⟨⟨Z840,(R Z4152 u114 114),Z840,Z840⟩,Z1553,(R u48 Z2390 48),Z3246⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3912,(R u70 Z277 70),(R u70 Z277 70)⟩,(R u6 Z1073 6),(R Z1794 u100 100),(R u56 Z2660 56)⟩,⟨⟨Z480,Z3993,Z480,Z480⟩,Z1297,(R u56 (R u48 Z2025 48) 56),Z2820⟩,⟨⟨(R u70 Z661 70),Z4072,(R u70 Z661 70),(R u70 Z661 70)⟩,(R Z1453 u157 157),Z2252,(R (R Z3075 u64 64) u188 188)⟩,⟨Z898,Z1579,(R Z2433 u112 112),Z3320⟩⟩,⟨⟨⟨(R u71 Z312 71),Z3934,(R u71 Z312 71),(R u71 Z312 71)⟩,(R u7 Z1126 7),Z1883,(R Z2721 u181 181)⟩,⟨⟨Z521,Z4013,Z521,Z521⟩,(R Z1348 u155 155),(R Z2140 u170 170),(R u56 Z2875 56)⟩,⟨⟨(R u7 Z706 7),(R Z4104 u100 100),(R u7 Z706 7),(R u7 Z706 7)⟩,Z1481,(R Z2326 u125 125),(R u57 Z3112 57)⟩,⟨Z947,(R u96 Z1635 96),(R u57 Z2502 57),Z3390⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z3425,(R u1 Z16 1),(R u1 Z16 1)⟩,Z965,(R u1 Z1644 1),(R u121 Z2528 121)⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3940,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,(R u71 Z1142 71),Z1892,Z2736⟩,⟨⟨Z527,Z4018,Z527,Z527⟩,Z1360,Z2158,(R (R (R u56 Z2884 56) u64 64) u184 184)⟩,⟨⟨(R u71 Z723 71),(R Z4111 u100 100),(R u71 Z723 71),(R u71 Z723 71)⟩,Z1491,(R u48 Z2331 48),(R u57 Z3123 57)⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3633,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,Z995,Z1705,(R Z2619 u179 179)⟩,⟨⟨(R u65 Z411 65),Z3960,(R u65 Z411 65),(R u65 Z411 65)⟩,(R u96 Z1194 96),(R u70 Z1944 70),Z2760⟩,⟨⟨Z571,Z4038,Z571,Z571⟩,Z1390,Z2214,(R u57 Z2928 57)⟩,⟨⟨(R u1 Z795 1),Z4131,(R u1 Z795 1),(R u1 Z795 1)⟩,(R u96 Z1523 96),(R Z2376 u112 112),(R Z3210 u122 122)⟩⟩,⟨⟨⟨(R Z190 u100 100),Z3901,(R Z190 u100 100),(R Z190 u100 100)⟩,Z1043,Z1752,Z2649⟩,⟨⟨Z459,Z3980,Z459,Z459⟩,Z1263,(R u71 Z1994 71),(R (R Z2805 u114 114) u120 120)⟩,⟨⟨Z619,Z4058,Z619,Z619⟩,(R u96 Z1414 96),Z2233,(R u57 Z3002 57)⟩,⟨⟨Z856,Z4159,Z856,Z856⟩,(R u96 Z1565 96),Z2419,(R (R Z3260 u123 123) u125 125)⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3919,(R u7 Z286 7),(R u7 Z286 7)⟩,(R u70 Z1093 70),Z1801,(R u56 Z2665 56)⟩,⟨⟨Z495,Z3998,Z495,Z495⟩,Z1316,(R u57 Z2067 57),Z2847⟩,⟨⟨(R u70 Z673 70),Z4079,(R u70 Z673 70),(R u70 Z673 70)⟩,Z1460,(R (R Z2271 u100 100) u112 112),Z3096⟩,⟨Z921,(R u96 Z1620 96),(R (R (R u48 Z2456 48) u64 64) u176 176),Z3352⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3469,(R u65 Z23 65),(R u65 Z23 65)⟩,(R Z975 u148 148),(R u65 Z1673 65),(R Z2537 u114 114)⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3945,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,(R u71 Z1150 71),(R Z1902 u69 69),Z2745⟩,⟨⟨(R Z551 u140 140),Z4023,(R Z551 u140 140),(R Z551 u140 140)⟩,(R Z1371 u123 123),(R (R Z2167 u105 105) u122 122),(R u57 Z2916 57)⟩,⟨⟨(R u71 Z730 71),(R Z4116 u114 114),(R u71 Z730 71),(R u71 Z730 71)⟩,(R u96 Z1509 96),(R u48 Z2340 48),(R (R Z3180 u64 64) u190 190)⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3651,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,Z1000,Z1716,Z2626⟩,⟨⟨Z425,(R Z3966 u114 114),Z425,Z425⟩,(R u57 Z1220 57),(R u70 Z1951 70),(R u56 Z2765 56)⟩,⟨⟨Z577,Z4043,Z577,Z577⟩,(R u96 Z1402 96),(R Z2221 u123 123),(R u57 Z2947 57)⟩,⟨⟨(R u65 Z826 65),Z4137,(R u65 Z826 65),(R u65 Z826 65)⟩,Z1534,(R Z2381 u112 112),(R (R Z3232 u64 64) u191 191)⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3905,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,(R Z1053 u69 69),Z1768,(R u56 Z2653 56)⟩,⟨⟨Z468,Z3984,Z468,Z468⟩,Z1283,(R u71 Z2002 71),(R u56 Z2810 56)⟩,⟨⟨(R Z628 u69 69),Z4063,(R Z628 u69 69),(R Z628 u69 69)⟩,(R u96 Z1418 96),Z2237,(R u57 Z3012 57)⟩,⟨⟨Z872,Z4166,Z872,Z872⟩,(R u96 Z1570 96),Z2424,(R u96 Z3294 96)⟩⟩,⟨⟨⟨(R u71 Z301 71),(R Z3925 u114 114),(R u71 Z301 71),(R u71 Z301 71)⟩,(R u70 Z1100 70),(R Z1823 u164 164),(R (R (R Z2694 u100 100) u114 114) u120 120)⟩,⟨⟨Z504,Z4004,Z504,Z504⟩,(R Z1320 u122 122),(R u57 Z2076 57),(R Z2854 u120 120)⟩,⟨⟨(R u70 Z679 70),Z4084,(R u70 Z679 70),(R u70 Z679 70)⟩,Z1468,Z2304,(R (R Z3100 u122 122) u123 123)⟩,⟨Z931,(R u96 Z1625 96),(R (R (R u48 Z2461 48) u64 64) u176 176),Z3375⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3517,(R u65 Z31 65),(R u65 Z31 65)⟩,Z979,(R u65 Z1685 65),(R Z2564 u178 178)⟩,⟨⟨(R u1 Z373 1),Z3949,(R u1 Z373 1),(R u1 Z373 1)⟩,(R u71 Z1156 71),(R u6 Z1921 6),(R Z2751 u125 125)⟩,⟨⟨Z556,Z4029,Z556,Z556⟩,Z1375,(R Z2192 u171 171),(R u57 Z2920 57)⟩,⟨⟨(R u48 Z746 48),Z4121,(R u48 Z746 48),(R u48 Z746 48)⟩,Z1513,(R u48 Z2345 48),Z3198⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3823,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z1004,(R (R Z1743 u100 100) u114 114),Z2639⟩,⟨⟨Z440,Z3970,Z440,Z440⟩,(R u121 Z1249 121),(R u7 Z1967 7),Z2770⟩,⟨⟨Z590,Z4048,Z590,Z590⟩,(R u96 Z1406 96),Z2225,(R u57 Z2951 57)⟩,⟨⟨(R u65 Z834 65),(R Z4148 u114 114),(R u65 Z834 65),(R u65 Z834 65)⟩,Z1549,(R u48 Z2387 48),(R (R Z3236 u64 64) u191 191)⟩⟩,⟨⟨⟨(R u70 Z274 70),Z3909,(R u70 Z274 70),(R u70 Z274 70)⟩,Z1057,Z1784,Z2657⟩,⟨⟨Z473,Z3988,Z473,Z473⟩,(R Z1293 u154 154),(R u48 Z2016 48),(R u56 Z2814 56)⟩,⟨⟨(R u6 Z644 6),Z4068,(R u6 Z644 6),(R u6 Z644 6)⟩,Z1428,(R u48 Z2241 48),Z3052⟩,⟨(R Z894 u114 114),Z1575,(R Z2430 u112 112),Z3317⟩⟩,⟨⟨⟨(R u71 Z309 71),Z3929,(R u71 Z309 71),(R u71 Z309 71)⟩,Z1110,Z1879,(R (R (R Z2699 u100 100) u114 114) u120 120)⟩,⟨⟨Z513,Z4010,Z513,Z513⟩,(R Z1344 u155 155),Z2135,(R u56 Z2862 56)⟩,⟨⟨(R u7 Z694 7),Z4089,(R u7 Z694 7),(R u7 Z694 7)⟩,(R Z1478 u125 125),(R (R Z2323 u105 105) u125 125),(R u57 Z3106 57)⟩,⟨Z939,(R u96 Z1632 96),(R u57 Z2496 57),Z3384⟩⟩⟩,⟨⟨⟨⟨Z35,Z3546,Z35,Z35⟩,Z987,Z1696,Z2594⟩,⟨⟨(R u65 Z399 65),(R Z3956 u100 100),(R u65 Z399 65),(R u65 Z399 65)⟩,(R u56 Z1176 56),(R u70 Z1935 70),(R u56 Z2755 56)⟩,⟨⟨Z564,Z4033,Z564,Z564⟩,Z1383,(R Z2196 u171 171),(R u57 Z2924 57)⟩,⟨⟨(R u96 Z771 96),Z4126,(R u96 Z771 96),(R u96 Z771 96)⟩,(R u96 Z1518 96),Z2363,(R (R Z3205 u122 122) u125 125)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3896,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z1035,Z1747,(R Z2645 u123 123)⟩,⟨⟨Z451,Z3976,Z451,Z451⟩,(R u121 Z1257 121),(R u7 Z1978 7),Z2788⟩,⟨⟨Z612,Z4053,Z612,Z612⟩,Z1410,(R u48 Z2229 48),(R u57 Z2955 57)⟩,⟨⟨Z845,Z4153,Z845,Z845⟩,(R u96 Z1561 96),(R u48 Z2392 48),Z3247⟩⟩,⟨⟨⟨(R u70 Z278 70),(R Z3915 u100 100),(R u70 Z278 70),(R u70 Z278 70)⟩,(R u6 Z1077 6),(R Z1795 u100 100),Z2661⟩,⟨⟨Z481,Z3994,Z481,Z481⟩,Z1298,(R u56 (R u48 Z2028 48) 56),Z2843⟩,⟨⟨(R u70 Z664 70),Z4074,(R u70 Z664 70),(R u70 Z664 70)⟩,(R Z1454 u157 157),Z2253,(R Z3076 u188 188)⟩,⟨Z900,Z1586,(R u48 Z2436 48),Z3321⟩⟩,⟨⟨⟨(R u71 Z313 71),Z3935,(R u71 Z313 71),(R u71 Z313 71)⟩,(R u7 Z1127 7),Z1884,Z2727⟩,⟨⟨Z522,Z4014,Z522,Z522⟩,Z1353,(R Z2141 u170 170),(R (R (R u56 Z2880 56) u64 64) u184 184)⟩,⟨⟨(R u71 Z714 71),(R (R Z4106 u100 100) u114 114),(R u71 Z714 71),(R u71 Z714 71)⟩,Z1486,(R (R Z2327 u105 105) u125 125),(R u57 Z3116 57)⟩,⟨Z950,(R u96 Z1636 96),(R u57 Z2503 57),Z3413⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3427,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z966,(R u1 Z1647 1),(R u121 Z2529 121)⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3942,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,(R u71 Z1144 71),Z1895,Z2738⟩,⟨⟨Z532,(R Z4020 u100 100),Z532,Z532⟩,Z1362,Z2161,(R (R (R u56 Z2885 56) u64 64) u184 184)⟩,⟨⟨(R u71 Z726 71),(R Z4112 u100 100),(R u71 Z726 71),(R u71 Z726 71)⟩,Z1499,(R u48 Z2332 48),(R u57 Z3124 57)⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3635,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,Z996,Z1707,Z2621⟩,⟨⟨(R Z417 u105 105),Z3961,(R Z417 u105 105),(R Z417 u105 105)⟩,(R u96 Z1200 96),(R u70 Z1946 70),Z2761⟩,⟨⟨Z574,Z4039,Z574,Z574⟩,Z1391,(R (R Z2217 u105 105) u123 123),(R (R u57 Z2929 57) u185 185)⟩,⟨⟨(R u1 Z802 1),(R Z4133 u114 114),(R u1 Z802 1),(R u1 Z802 1)⟩,Z1525,(R Z2377 u112 112),Z3211⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3902,(R u6 Z255 6),(R u6 Z255 6)⟩,Z1045,Z1754,Z2650⟩,⟨⟨Z460,Z3981,Z460,Z460⟩,Z1269,(R u71 Z1997 71),Z2806⟩,⟨⟨Z622,Z4060,Z622,Z622⟩,Z1415,(R u48 Z2234 48),(R u57 Z3003 57)⟩,⟨⟨Z858,Z4160,Z858,Z858⟩,(R u96 Z1566 96),Z2420,(R Z3262 u123 123)⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3920,(R u7 Z287 7),(R u7 Z287 7)⟩,(R u70 Z1095 70),Z1803,(R u56 Z2666 56)⟩,⟨⟨Z496,(R Z4001 u114 114),Z496,Z496⟩,(R Z1317 u122 122),(R u57 Z2070 57),Z2849⟩,⟨⟨(R u70 Z674 70),Z4080,(R u70 Z674 70),(R u70 Z674 70)⟩,Z1462,(R (R Z2274 u100 100) u112 112),Z3097⟩,⟨Z926,(R u96 Z1621 96),(R (R (R u48 Z2458 48) u64 64) u176 176),Z3353⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3470,(R u65 Z25 65),(R u65 Z25 65)⟩,(R Z976 u148 148),(R u65 Z1676 65),Z2560⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3946,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,(R u71 Z1152 71),Z1905,(R Z2747 u125 125)⟩,⟨⟨(R Z552 u140 140),(R Z4025 u114 114),(R Z552 u140 140),(R Z552 u140 140)⟩,(R Z1372 u123 123),(R (R Z2168 u105 105) u122 122),(R u57 Z2917 57)⟩,⟨⟨(R u71 Z732 71),Z4117,(R u71 Z732 71),(R u71 Z732 71)⟩,(R u96 Z1510 96),(R u48 Z2341 48),(R (R Z3181 u64 64) u190 190)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3756,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z1001,Z1718,Z2627⟩,⟨⟨Z431,Z3967,Z431,Z431⟩,(R u57 Z1223 57),Z1952,(R u56 Z2766 56)⟩,⟨⟨Z578,Z4045,Z578,Z578⟩,Z1403,(R (R Z2222 u105 105) u123 123),(R u57 Z2948 57)⟩,⟨⟨(R u65 Z828 65),Z4138,(R u65 Z828 65),(R u65 Z828 65)⟩,Z1545,Z2382,(R (R Z3233 u64 64) u191 191)⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3906,(R u70 Z271 70),(R u70 Z271 70)⟩,(R Z1054 u69 69),Z1769,(R u56 Z2654 56)⟩,⟨⟨Z469,Z3985,Z469,Z469⟩,(R Z1290 u154 154),(R u71 Z2003 71),(R u56 Z2811 56)⟩,⟨⟨(R Z630 u69 69),(R Z4065 u100 100),(R Z630 u69 69),(R Z630 u69 69)⟩,(R u96 Z1419 96),Z2238,(R u57 Z3013 57)⟩,⟨⟨Z873,Z4167,Z873,Z873⟩,Z1571,Z2425,(R u96 Z3297 96)⟩⟩,⟨⟨⟨(R u71 Z302 71),(R Z3926 u114 114),(R u71 Z302 71),(R u71 Z302 71)⟩,(R u70 Z1102 70),(R Z1824 u164 164),(R (R Z2695 u114 114) u120 120)⟩,⟨⟨Z506,Z4005,Z506,Z506⟩,(R Z1321 u122 122),(R u57 Z2078 57),(R Z2855 u120 120)⟩,⟨⟨Z682,Z4085,Z682,Z682⟩,Z1471,Z2306,(R (R Z3101 u122 122) u123 123)⟩,⟨Z933,(R u96 Z1626 96),Z2488,Z3376⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3519,(R u65 Z32 65),(R u65 Z32 65)⟩,Z981,(R Z1687 u105 105),(R Z2565 u178 178)⟩,⟨⟨(R u1 Z377 1),Z3950,(R u1 Z377 1),(R u1 Z377 1)⟩,Z1158,(R u6 Z1923 6),(R Z2752 u125 125)⟩,⟨⟨Z557,Z4030,Z557,Z557⟩,Z1377,(R Z2193 u171 171),(R u57 Z2921 57)⟩,⟨⟨(R u48 Z752 48),Z4122,(R u48 Z752 48),(R u48 Z752 48)⟩,Z1514,Z2360,Z3199⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3854,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R Z1027 u5 5),(R Z1744 u114 114),(R Z2641 u123 123)⟩,⟨⟨Z443,Z3973,Z443,Z443⟩,(R u121 Z1251 121),(R u7 Z1968 7),Z2771⟩,⟨⟨(R Z602 u5 5),Z4049,(R Z602 u5 5),(R Z602 u5 5)⟩,(R u96 Z1407 96),Z2226,(R u57 Z2952 57)⟩,⟨⟨(R u65 Z835 65),(R Z4150 u114 114),(R u65 Z835 65),(R u65 Z835 65)⟩,Z1550,(R u48 Z2388 48),(R Z3237 u191 191)⟩⟩,⟨⟨⟨(R u70 Z275 70),Z3910,(R u70 Z275 70),(R u70 Z275 70)⟩,(R u6 Z1065 6),Z1786,(R u56 Z2658 56)⟩,⟨⟨Z474,(R Z3991 u100 100),Z474,Z474⟩,(R Z1294 u154 154),(R u56 (R u48 Z2019 48) 56),(R u56 Z2815 56)⟩,⟨⟨(R u6 Z647 6),(R Z4070 u114 114),(R u6 Z647 6),(R u6 Z647 6)⟩,(R Z1450 u157 157),(R u48 Z2242 48),(R (R Z3073 u64 64) u188 188)⟩,⟨(R Z895 u114 114),Z1576,(R Z2431 u112 112),Z3318⟩⟩,⟨⟨⟨(R u71 Z310 71),Z3930,(R u71 Z310 71),(R u71 Z310 71)⟩,(R u7 Z1120 7),Z1880,Z2700⟩,⟨⟨Z516,Z4011,Z516,Z516⟩,(R Z1345 u155 155),(R Z2138 u170 170),(R u56 Z2865 56)⟩,⟨⟨(R u7 Z700 7),(R Z4102 u100 100),(R u7 Z700 7),(R u7 Z700 7)⟩,(R Z1479 u125 125),(R Z2324 u105 105),(R u57 Z3110 57)⟩,⟨Z942,(R u96 Z1633 96),(R u57 Z2497 57),Z3385⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3582,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,Z989,Z1698,(R Z2615 u179 179)⟩,⟨⟨(R u65 Z402 65),Z3957,(R u65 Z402 65),(R u65 Z402 65)⟩,(R Z1184 u32 32),(R u70 Z1938 70),(R u56 Z2756 56)⟩,⟨⟨Z566,Z4034,Z566,Z566⟩,Z1384,Z2201,(R u57 Z2925 57)⟩,⟨⟨(R u96 Z777 96),Z4127,(R u96 Z777 96),(R u96 Z777 96)⟩,(R u96 Z1519 96),Z2365,(R (R Z3206 u122 122) u125 125)⟩⟩,⟨⟨⟨Z161,Z3897,Z161,Z161⟩,Z1037,Z1748,(R Z2646 u123 123)⟩,⟨⟨Z453,Z3977,Z453,Z453⟩,(R u121 Z1258 121),(R u71 Z1988 71),(R (R Z2800 u114 114) u120 120)⟩,⟨⟨Z613,Z4054,Z613,Z613⟩,Z1411,(R u48 Z2230 48),(R u57 Z2956 57)⟩,⟨⟨Z847,Z4155,Z847,Z847⟩,(R u96 Z1562 96),Z2394,Z3257⟩⟩,⟨⟨⟨(R u70 Z279 70),(R Z3916 u100 100),(R u70 Z279 70),(R u70 Z279 70)⟩,(R u70 Z1086 70),(R Z1796 u100 100),Z2662⟩,⟨⟨Z484,Z3995,Z484,Z484⟩,Z1301,(R (R Z2061 u112 112) u120 120),Z2844⟩,⟨⟨(R u70 Z667 70),Z4075,(R u70 Z667 70),(R u70 Z667 70)⟩,Z1455,Z2259,(R (R Z3077 u64 64) u188 188)⟩,⟨Z907,(R u96 Z1614 96),(R u48 Z2437 48),Z3327⟩⟩,⟨⟨⟨(R u71 (R Z314 u69 69) 71),Z3936,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,(R u7 Z1129 7),Z1886,Z2729⟩,⟨⟨Z524,Z4015,Z524,Z524⟩,Z1354,(R Z2143 u170 170),(R (R (R u56 Z2881 56) u64 64) u184 184)⟩,⟨⟨(R u71 Z717 71),(R Z4107 u100 100),(R u71 Z717 71),(R u71 Z717 71)⟩,Z1487,(R (R Z2328 u105 105) u125 125),(R u57 Z3117 57)⟩,⟨Z951,(R u96 Z1637 96),(R u57 Z2506 57),Z3415⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3443,(R u65 Z21 65),(R u65 Z21 65)⟩,(R Z973 u148 148),(R u1 Z1656 1),(R u121 Z2531 121)⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3943,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,(R u71 Z1146 71),(R Z1900 u69 69),Z2739⟩,⟨⟨Z538,Z4021,Z538,Z538⟩,Z1365,(R (R Z2164 u105 105) u122 122),(R u57 Z2914 57)⟩,⟨⟨(R u71 Z727 71),Z4113,(R u71 Z727 71),(R u71 Z727 71)⟩,Z1500,(R u48 Z2333 48),Z3158⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3642,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,Z998,Z1710,Z2623⟩,⟨⟨Z421,Z3962,Z421,Z421⟩,(R Z1212 u120 120),(R u70 Z1949 70),Z2762⟩,⟨⟨Z575,(R Z4041 u114 114),Z575,Z575⟩,Z1395,(R (R Z2219 u105 105) u123 123),(R u121 Z2943 121)⟩,⟨⟨(R u65 Z821 65),Z4134,(R u65 Z821 65),(R u65 Z821 65)⟩,Z1526,(R Z2378 u112 112),Z3228⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3903,(R u6 Z256 6),(R u6 Z256 6)⟩,Z1048,Z1760,Z2651⟩,⟨⟨Z463,Z3982,Z463,Z463⟩,Z1280,(R u71 Z1999 71),(R u56 Z2807 56)⟩,⟨⟨Z625,Z4061,Z625,Z625⟩,Z1416,(R u48 Z2235 48),(R u57 Z3010 57)⟩,⟨⟨Z860,Z4161,Z860,Z860⟩,(R u96 Z1567 96),Z2421,(R (R Z3263 u123 123) u125 125)⟩⟩,⟨⟨⟨(R u7 Z295 7),Z3921,(R u7 Z295 7),(R u7 Z295 7)⟩,(R u70 Z1097 70),(R Z1820 u164 164),Z2667⟩,⟨⟨Z501,(R Z4002 u114 114),Z501,Z501⟩,(R Z1318 u122 122),(R u57 Z2072 57),Z2850⟩,⟨⟨(R u70 Z676 70),Z4081,(R u70 Z676 70),(R u70 Z676 70)⟩,Z1465,(R (R Z2275 u100 100) u112 112),Z3098⟩,⟨Z928,(R u96 Z1622 96),(R (R (R u48 Z2459 48) u64 64) u176 176),Z3372⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3472,(R u65 Z26 65),(R u65 Z26 65)⟩,(R Z977 u148 148),(R u65 Z1679 65),(R Z2562 u178 178)⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3947,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,(R u71 Z1153 71),(R u6 Z1912 6),(R Z2748 u125 125)⟩,⟨⟨(R Z553 u140 140),Z4026,(R Z553 u140 140),(R Z553 u140 140)⟩,(R Z1373 u123 123),Z2170,(R u57 Z2918 57)⟩,⟨⟨Z735,Z4118,Z735,Z735⟩,(R u96 Z1511 96),(R u48 Z2342 48),(R Z3183 u190 190)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3773,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z1002,Z1724,Z2630⟩,⟨⟨Z433,Z3968,Z433,Z433⟩,(R u57 Z1229 57),Z1958,(R u56 Z2767 56)⟩,⟨⟨Z579,Z4046,Z579,Z579⟩,Z1404,Z2223,(R u57 Z2949 57)⟩,⟨⟨(R u65 Z830 65),Z4139,(R u65 Z830 65),(R u65 Z830 65)⟩,Z1546,(R u48 Z2383 48),(R (R Z3234 u64 64) u191 191)⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3907,(R u70 Z272 70),(R u70 Z272 70)⟩,(R Z1055 u69 69),Z1772,Z2655⟩,⟨⟨Z471,Z3986,Z471,Z471⟩,(R Z1291 u154 154),(R u71 Z2004 71),(R u56 Z2812 56)⟩,⟨⟨(R Z632 u69 69),Z4066,(R Z632 u69 69),(R Z632 u69 69)⟩,(R u96 Z1420 96),Z2239,(R u57 Z3014 57)⟩,⟨Z876,Z1572,Z2427,(R u96 Z3303 96)⟩⟩,⟨⟨⟨(R u71 Z303 71),Z3927,(R u71 Z303 71),(R u71 Z303 71)⟩,(R u70 Z1103 70),(R Z1825 u164 164),(R (R (R Z2696 u100 100) u114 114) u120 120)⟩,⟨⟨Z507,Z4006,Z507,Z507⟩,Z1322,(R u57 Z2080 57),(R Z2856 u120 120)⟩,⟨⟨Z686,Z4087,Z686,Z686⟩,(R Z1476 u125 125),Z2311,(R (R Z3102 u122 122) u123 123)⟩,⟨Z935,(R u96 Z1628 96),(R u57 Z2490 57),Z3378⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3524,(R u65 Z33 65),(R u65 Z33 65)⟩,Z984,Z1693,(R Z2566 u178 178)⟩,⟨⟨(R u1 Z383 1),Z3952,(R u1 Z383 1),(R u1 Z383 1)⟩,Z1163,(R u6 Z1924 6),Z2753⟩,⟨⟨Z560,Z4031,Z560,Z560⟩,Z1378,(R Z2194 u171 171),(R u57 Z2922 57)⟩,⟨⟨(R Z760 u32 32),Z4123,(R Z760 u32 32),(R Z760 u32 32)⟩,Z1516,Z2361,Z3200⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3866,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z1032,(R (R Z1745 u100 100) u114 114),(R Z2642 u123 123)⟩,⟨⟨Z448,Z3974,Z448,Z448⟩,(R u121 Z1252 121),(R u7 Z1976 7),Z2778⟩,⟨⟨Z609,(R Z4051 u100 100),Z609,Z609⟩,(R u96 Z1408 96),Z2227,(R u57 Z2953 57)⟩,⟨⟨(R u65 Z837 65),(R Z4151 u114 114),(R u65 Z837 65),(R u65 Z837 65)⟩,Z1552,(R u48 Z2389 48),Z3245⟩⟩,⟨⟨⟨(R u70 Z276 70),Z3911,(R u70 Z276 70),(R u70 Z276 70)⟩,(R u6 Z1069 6),Z1789,(R u56 Z2659 56)⟩,⟨⟨Z477,(R Z3992 u100 100),Z477,Z477⟩,(R Z1295 u154 154),(R u48 Z2022 48),Z2817⟩,⟨⟨(R u6 Z648 6),Z4071,(R u6 Z648 6),(R u6 Z648 6)⟩,(R Z1451 u157 157),Z2243,(R (R Z3074 u64 64) u188 188)⟩,⟨(R Z896 u114 114),Z1578,(R Z2432 u112 112),Z3319⟩⟩,⟨⟨⟨(R u71 Z311 71),Z3933,(R u71 Z311 71),(R u71 Z311 71)⟩,(R u7 Z1124 7),Z1881,Z2707⟩,⟨⟨Z519,Z4012,Z519,Z519⟩,(R Z1346 u155 155),(R Z2139 u170 170),(R u56 Z2869 56)⟩,⟨⟨(R u7 Z703 7),(R Z4103 u100 100),(R u7 Z703 7),(R u7 Z703 7)⟩,(R Z1480 u125 125),(R (R Z2325 u105 105) u125 125),(R u57 Z3111 57)⟩,⟨Z945,(R u96 Z1634 96),(R u57 Z2499 57),Z3386⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3613,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,Z990,Z1701,(R Z2616 u179 179)⟩,⟨⟨(R u65 Z405 65),Z3958,(R u65 Z405 65),(R u65 Z405 65)⟩,Z1190,(R u70 Z1940 70),(R u56 Z2757 56)⟩,⟨⟨Z568,(R Z4036 u100 100),Z568,Z568⟩,Z1385,Z2203,(R u57 Z2926 57)⟩,⟨⟨(R Z787 u112 112),Z4129,(R Z787 u112 112),(R Z787 u112 112)⟩,(R u96 Z1520 96),Z2372,(R (R Z3207 u122 122) u125 125)⟩⟩,⟨⟨⟨Z162,Z3898,Z162,Z162⟩,Z1039,Z1749,Z2647⟩,⟨⟨Z454,Z3978,Z454,Z454⟩,(R u121 Z1260 121),(R u71 Z1991 71),(R (R Z2801 u114 114) u120 120)⟩,⟨⟨Z616,(R Z4056 u114 114),Z616,Z616⟩,(R u96 Z1412 96),Z2231,(R u57 Z3000 57)⟩,⟨⟨Z849,Z4156,Z849,Z849⟩,(R u96 Z1563 96),Z2399,(R (R Z3258 u123 123) u125 125)⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3917,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,(R u70 Z1089 70),(R Z1797 u100 100),Z2663⟩,⟨⟨Z490,Z3996,Z490,Z490⟩,Z1303,(R (R (R Z2062 u100 100) u112 112) u120 120),Z2845⟩,⟨⟨(R u70 Z668 70),Z4076,(R u70 Z668 70),(R u70 Z668 70)⟩,Z1457,Z2265,(R (R Z3078 u64 64) u188 188)⟩,⟨Z913,(R u96 Z1616 96),(R u48 Z2439 48),Z3328⟩⟩,⟨⟨⟨Z315,Z3937,Z315,Z315⟩,(R u7 Z1130 7),Z1889,Z2730⟩,⟨⟨Z525,Z4016,Z525,Z525⟩,Z1356,Z2154,(R (R u56 Z2882 56) u184 184)⟩,⟨⟨(R u71 Z720 71),(R Z4108 u100 100),(R u71 Z720 71),(R u71 Z720 71)⟩,Z1488,Z2329,(R u57 Z3118 57)⟩,⟨Z952,(R u96 Z1638 96),Z2511,Z3417⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2474100 ok2474100)
