import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1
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
private def s2312359 : Store4 := (node (node (node (node (node (lf 286739) (lf 132504104607919) (lf 120960776175764) (lf 3293455)) (node (lf 1253401) (lf 4094124077) (lf 1153045214430691488) (lf 1753174)) (node (lf 106113677893785) (lf 13356277955) (lf 486447590205374506) (lf 106113677893785)) (node (lf 10994736874783114616866) (lf 5436448843) (lf 508966138500743216) (lf 10994736874783114616866))) (node (node (lf 630829) (lf 30239992635415) (lf 6510288969) (lf 3244331)) (node (lf 102815008792731) (lf 69823350956079) (lf 57181181870116) (lf 128655746220096)) (node (lf 1315075283132653602) (lf 56630687948871) (lf 925805) (lf 1315075283132653602)) (node (lf 7315267629) (lf 15906611405) (lf 9445818463007429755056) (lf 7315267629))) (node (node (lf 10134659219) (lf 35737953558553) (lf 1802442) (lf 3293515)) (node (lf 6241624093) (lf 140200686117023) (lf 1908841) (lf 6241624093)) (node (lf 100616656707747) (lf 1646665) (lf 69826572574823) (lf 100616656707747)) (node (lf 4228259887) (lf 1712209) (lf 140754603065534) (lf 4228259887))) (node (node (lf 47832446984211) (lf 34638710399019) (lf 69825498701911) (lf 3187075)) (node (lf 10805829787) (lf 141300197744801) (lf 7584161865) (lf 10805829787)) (node (lf 3837174995301750308872) (lf 8560262138234951729288) (lf 132507192058031) (lf 3837174995301750308872)) (node (lf 8781505959783715651750) (lf 132506252353741) (lf 3227907) (lf 8781505959783715651750)))) (node (node (node (lf 1597587) (lf 132504104607913) (lf 423386749323591702) (lf 3162395)) (node (lf 3246879176145877778440) (lf 11658630518499585654812) (lf 843875) (lf 1966192)) (node (lf 864779649745649816) (lf 1613893) (lf 130857723322570) (lf 864779649745649816)) (node (lf 129204361715875) (lf 6241787981) (lf 141303419363537) (lf 129204361715875))) (node (node (lf 1679533) (lf 252231819058266134) (lf 15101272279) (lf 3309873)) (node (lf 12550643867) (lf 69823216705567) (lf 61029808136231) (lf 131954818023496)) (node (lf 1368103) (lf 118210990497987) (lf 7584194605) (lf 1368103)) (node (lf 11611234469) (lf 7449747535) (lf 6577340466) (lf 11611234469))) (node (node (lf 151734483853330) (lf 35737953443865) (lf 1654938) (lf 3342673)) (node (lf 14832345243) (lf 140200551866543) (lf 7047274537) (lf 14832345243)) (node (lf 127005875314855) (lf 3837283095438648967176) (lf 69826438324303) (lf 127005875314855)) (node (lf 4228243495) (lf 62127843418185) (lf 141304358904033) (lf 4228243495))) (node (node (lf 100615582834835) (lf 270248416591036442) (lf 69825364418591) (lf 123155503644696)) (node (lf 12819095703) (lf 141300197695649) (lf 132506789404873) (lf 12819095703)) (node (lf 128104984289447) (lf 1486230763086635074) (lf 131407411994831) (lf 128104984289447)) (node (lf 62126769446959) (lf 1080987069898670284) (lf 3178761) (lf 62126769446959)))) (node (node (node (lf 40134926082057) (lf 3959873587) (lf 14497276054) (lf 3277089)) (node (lf 6789122479188201341064) (lf 105565801365660) (lf 7181492323) (lf 109963645616186)) (node (lf 2885984291) (lf 13490495683) (lf 130857655943338) (lf 2885984291)) (node (lf 1053937981860438178) (lf 14027432139) (lf 141303419347121) (lf 1053937981860438178))) (node (node (lf 1695903) (lf 105015642742935) (lf 123709622509721) (lf 3309887)) (node (lf 12550627475) (lf 106115691405495) (lf 495453140528185382) (lf 126458870415456)) (node (lf 56628003282983) (lf 127008023060679) (lf 132507057873069) (lf 56628003282983)) (node (lf 12685025453) (lf 7449862223) (lf 753724) (lf 12685025453))) (node (node (lf 10537345173) (lf 106115288719529) (lf 1567305453124812828) (lf 3277151)) (node (lf 8117414157133615939732) (lf 7084410014100092207262) (lf 7047274537) (lf 8117414157133615939732)) (node (lf 127005875364007) (lf 128106595147973) (lf 110620845065368920025317422) (lf 127005875364007)) (node (lf 11879702695) (lf 12396716465226540220488) (lf 141304291786976) (lf 11879702695))) (node (node (lf 118209782161559) (lf 105015911211163) (lf 436900847076180048) (lf 109962437656616)) (node (lf 53330676293661) (lf 9445602264933595545760) (lf 131957033582792) (lf 53330676293661)) (node (lf 128104984289417) (lf 129206375243971) (lf 140203773452495) (lf 128104984289417)) (node (lf 62126769446953) (lf 1522263958621798418) (lf 3244301) (lf 62126769446953)))) (node (node (node (lf 11275534473) (lf 1499191) (lf 53332287348809) (lf 3211559)) (node (lf 7969822190145161560200) (lf 35738356244535) (lf 6644342821) (lf 128655343566906)) (node (lf 93469629776035) (lf 47833655337027) (lf 893035) (lf 93469629776035)) (node (lf 4094009387) (lf 14027432133) (lf 9445818464107210014896) (lf 4094009387))) (node (node (lf 1543675923) (lf 855785096552431766) (lf 14564270233) (lf 3227973)) (node (lf 6241361947) (lf 106115691372719) (lf 1071984270166769830) (lf 131957099724906)) (node (lf 10846928735012546469922) (lf 963883583378350274) (lf 131957301805228) (lf 10846928735012546469922)) (node (lf 15906349229) (lf 13893198023) (lf 8523726942) (lf 15906349229))) (node (node (lf 47830433718291) (lf 105565532897448) (lf 1810637) (lf 3285391)) (node (lf 2080595991) (lf 292768064398032928) (lf 7584161833) (lf 2080595991)) (node (lf 26940786647049) (lf 128106595131529) (lf 132507192090831) (lf 26940786647049)) (node (lf 16040452267) (lf 132505178595529) (lf 3162371) (lf 16040452267))) (node (node (lf 118209782210711) (lf 103366643761306) (lf 436899747296051232) (lf 1490998)) (node (lf 106113677910173) (lf 4765294659) (lf 1925227) (lf 106113677910173)) (node (lf 8560118009301034123400) (lf 15772278987) (lf 1974385) (lf 8560118009301034123400)) (node (lf 11216124835161333661736) (lf 1810629) (lf 3162383) (lf 11216124835161333661736))))) (node (node (node (node (lf 548899) (lf 106114751766697) (lf 1761367) (lf 3326223)) (node (lf 18143619768329) (lf 4094124061) (lf 1153045214430625952) (lf 1835104)) (node (lf 123705863938201) (lf 13624713411) (lf 131407546245323) (lf 123705863938201)) (node (lf 129204361732267) (lf 5167996997) (lf 141303419363565) (lf 129204361732267))) (node (node (lf 147339658756124) (lf 34638307581975) (lf 53332287234073) (lf 3309867)) (node (lf 10671595675) (lf 69823350956063) (lf 59380205125668) (lf 131954281152576)) (node (lf 95119098552483) (lf 12027664488512367419458) (lf 7584194637) (lf 95119098552483)) (node (lf 4094009381) (lf 8707854109071898132676) (lf 811091) (lf 4094009381))) (node (node (lf 10403094675) (lf 4362543159) (lf 14765605018) (lf 3342667)) (node (lf 10805813403) (lf 105015911309487) (lf 7584161895) (lf 10805813403)) (node (lf 127004935774371) (lf 44535120453701) (lf 69826572574799) (lf 127004935774371)) (node (lf 7449485359) (lf 53331750412361) (lf 17181958334) (lf 7449485359))) (node (node (lf 47832447049751) (lf 279256166205636650) (lf 69825498701903) (lf 3219847)) (node (lf 12819112095) (lf 141300197728441) (lf 7584161833) (lf 12819112095)) (node (lf 101716168335525) (lf 8560262142083443769480) (lf 140203907735759) (lf 101716168335525)) (node (lf 1450033) (lf 132506252353737) (lf 3285391) (lf 1450033)))) (node (node (node (lf 1597603) (lf 1080961229026328744) (lf 396364601467912214) (lf 3195163)) (node (lf 3246879176145877762056) (lf 106115557187757) (lf 876643) (lf 2080894)) (node (lf 1008894837821505688) (lf 4899512387) (lf 130857723322538) (lf 1008894837821505688)) (node (lf 129205167055019) (lf 7315529805) (lf 141303419363505) (lf 129205167055019))) (node (node (lf 13691617436) (lf 279253966913847318) (lf 14564384969) (lf 3195197)) (node (lf 102815008776339) (lf 69823216672815) (lf 495453140528414790) (lf 123159664394326)) (node (lf 30239321546787) (lf 127007083520195) (lf 893005) (lf 30239321546787)) (node (lf 12684992683) (lf 6375989323) (lf 7315628093) (lf 12684992683))) (node (node (lf 86321931657363) (lf 4362543145) (lf 1810525) (lf 3227987)) (node (lf 10805813397) (lf 140200551866527) (lf 7584161895) (lf 10805813397)) (node (lf 100617059360931) (lf 3837319124235667931144) (lf 69826438324271) (lf 100617059360931)) (node (lf 7449468967) (lf 62128917192781) (lf 141304358904001) (lf 7449468967))) (node (node (lf 118207768879251) (lf 279255615845777434) (lf 12913153249393488019486) (lf 1376296)) (node (lf 855771900802187414) (lf 141300197630113) (lf 132506789404841) (lf 855771900802187414)) (node (lf 128105521160359) (lf 13893214411) (lf 131407411994799) (lf 128105521160359)) (node (lf 35737416605737) (lf 1080987069898653896) (lf 3227913) (lf 35737416605737)))) (node (node (node (lf 145138219417609) (lf 3691405347) (lf 118761685827734) (lf 3195173)) (node (lf 7969714099905612644488) (lf 103916332482716) (lf 6913024067) (lf 117660227125306)) (node (lf 2886000675) (lf 13758963909) (lf 1941613) (lf 2886000675)) (node (lf 1053944579064422562) (lf 13758980293) (lf 141303419314385) (lf 1053944579064422562))) (node (node (lf 1695919) (lf 104465954168998) (lf 119311441666201) (lf 3350935)) (node (lf 837756402579759250) (lf 106115691405487) (lf 131407277777095) (lf 128657893703776)) (node (lf 56628540153895) (lf 127007486173379) (lf 131957302051020) (lf 56628540153895)) (node (lf 15906250925) (lf 14027448523) (lf 7248511036) (lf 15906250925))) (node (node (lf 85772108734610) (lf 106115288719513) (lf 1843421) (lf 3318163)) (node (lf 1302559) (lf 1581121) (lf 57731273269289) (lf 1302559)) (node (lf 819750800968704162) (lf 128107132035269) (lf 110621361578709332299202606) (lf 819750800968704162)) (node (lf 12819243183) (lf 12396716473473078771788) (lf 141304291786944) (lf 12819243183))) (node (node (lf 100615985488019) (lf 104466222637226) (lf 436900847076180000) (lf 123156577386536)) (node (lf 53330676293657) (lf 9445602264933595480224) (lf 131957033582760) (lf 53330676293657)) (node (lf 6789194545579406164104) (lf 15772262603) (lf 140203773452463) (lf 6789194545579406164104)) (node (lf 11215908654132681343016) (lf 1810649) (lf 3260685) (lf 11215908654132681343016)))) (node (node (node (lf 13423018121) (lf 34638441930791) (lf 6510288983) (lf 3227943)) (node (lf 1269787) (lf 69823350956091) (lf 7315431461) (lf 131953878499386)) (node (lf 1351717) (lf 56629748359235) (lf 7315742765) (lf 1351717)) (node (lf 7315234859) (lf 15906513101) (lf 8892402629997261095088) (lf 7315234859))) (node (node (lf 5570207763) (lf 104465886920854) (lf 123709622395033) (lf 3227975)) (node (lf 4093911069) (lf 106115691372703) (lf 127558852591782) (lf 4093911069)) (node (lf 10847144907794660253730) (lf 1035941177416278210) (lf 1957999) (lf 10847144907794660253730)) (node (lf 8707709976289488486564) (lf 16040714443) (lf 8523726910) (lf 8707709976289488486564))) (node (node (lf 30238650343447) (lf 105565532897432) (lf 1810589) (lf 3309935)) (node (lf 4228112407) (lf 292766964886405152) (lf 860233) (lf 4228112407)) (node (lf 3837174995301750325284) (lf 8560262142083443769540) (lf 132507192090799) (lf 3837174995301750325284)) (node (lf 12819226791) (lf 132506252353743) (lf 3187075) (lf 12819226791))) (node (node (lf 819742003801809042) (lf 104466155389082) (lf 141302345474257) (lf 1523770)) (node (lf 106113677910169) (lf 5033730115) (lf 495455339820105802) (lf 106113677910169)) (node (lf 8560118009301034107016) (lf 15772246211) (lf 508967238281003088) (lf 8560118009301034107016)) (node (lf 97318524526761) (lf 14832672917) (lf 3211535) (lf 97318524526761))))) (node (node (node (node (lf 141841429446674) (lf 132503030833321) (lf 52232641470535) (lf 3227925)) (node (lf 31337759301641) (lf 4362575917) (lf 1153045214162190496) (lf 1884262)) (node (lf 123708011454621) (lf 13624729795) (lf 130307900137643) (lf 123708011454621)) (node (lf 129204227498147) (lf 6241755211) (lf 141303419363561) (lf 129204227498147))) (node (node (lf 1417373) (lf 279253966913945638) (lf 6510288921) (lf 3178801)) (node (lf 102814874558611) (lf 69823216705591) (lf 59380607778852) (lf 126457259802696)) (node (lf 11275640994) (lf 12027736550504854511682) (lf 7584194605) (lf 11275640994)) (node (lf 7315365933) (lf 1695823) (lf 811059) (lf 7315365933))) (node (node (lf 10403111059) (lf 3825655849) (lf 1802394) (lf 3178833)) (node (lf 10537361557) (lf 105015911309471) (lf 860263) (lf 10537361557)) (node (lf 100617059377319) (lf 44535120437257) (lf 69826572574767) (lf 100617059377319)) (node (lf 3154468903) (lf 62128917192783) (lf 140754603065534) (lf 3154468903))) (node (node (lf 10256632915856673923090) (lf 279256166205636634) (lf 69825498701855) (lf 1245208)) (node (lf 10671579287) (lf 141300197728433) (lf 62129453998121) (lf 10671579287)) (node (lf 128104447402149) (lf 8560262142083443753096) (lf 140203907735727) (lf 128104447402149)) (node (lf 35737416622121) (lf 1008921229322191048) (lf 3293443) (lf 35737416622121)))) (node (node (node (lf 13020446866) (lf 1080969475564880044) (lf 423386749323493398) (lf 3178785)) (node (lf 88520954912905) (lf 106115557187741) (lf 811075) (lf 128655075131446)) (node (lf 1008911880453079196) (lf 5167980613) (lf 1071986469458493610) (lf 1008911880453079196)) (node (lf 129205167022243) (lf 6241755205) (lf 141303419347177) (lf 129205167022243))) (node (node (lf 148439304618014) (lf 279253416822489110) (lf 14564384921) (lf 3277117)) (node (lf 10671579283) (lf 69823216672799) (lf 495453140528414758) (lf 128657222615126)) (node (lf 56627600613411) (lf 118211393167559) (lf 892973) (lf 56627600613411)) (node (lf 15906218155) (lf 6375989319) (lf 884828) (lf 15906218155))) (node (node (lf 10268876947) (lf 4362543129) (lf 6510321741) (lf 3195229)) (node (lf 12684861589) (lf 140200551833775) (lf 62129454243913) (lf 12684861589)) (node (lf 127005338427555) (lf 3837319128084159971336) (lf 69826438291535) (lf 127005338427555)) (node (lf 7449600047) (lf 62128917192777) (lf 141304358772929) (lf 7449600047))) (node (node (lf 100615985504407) (lf 105016045559963) (lf 1843297) (lf 102265856147496)) (node (lf 1318945) (lf 7121298999747529801888) (lf 128108608430249) (lf 1318945)) (node (lf 128104447402121) (lf 129206509478091) (lf 140203773485263) (lf 128104447402121)) (node (lf 62125695672361) (lf 5839151171) (lf 3178765) (lf 62125695672361)))) (node (node (node (lf 145140366901257) (lf 3691405331) (lf 14430027926) (lf 3227941)) (node (lf 7969822186296669536392) (lf 105565801250972) (lf 6913024035) (lf 123157785346106)) (node (lf 11208532131) (lf 112163609419970) (lf 7584194667) (lf 11208532131)) (node (lf 1417261) (lf 14832738507) (lf 141303419314353) (lf 1417261))) (node (node (lf 13825851550) (lf 104465954168982) (lf 15101272265) (lf 3178821)) (node (lf 1286173) (lf 106115691405471) (lf 130857454854342) (lf 128658296356966)) (node (lf 56628540137507) (lf 127008023044291) (lf 131957302050988) (lf 56628540137507)) (node (lf 12684992677) (lf 14027448519) (lf 2089087) (lf 12684992677))) (node (node (lf 1237015) (lf 101717107875993) (lf 15101305037) (lf 3162479)) (node (lf 4228128799) (lf 292768064666533936) (lf 925801) (lf 4228128799)) (node (lf 1035927981531652258) (lf 114912455598217) (lf 132507192090855) (lf 1035927981531652258)) (node (lf 16040468655) (lf 114912858317001) (lf 141304291655872) (lf 16040468655))) (node (node (lf 118208171532435) (lf 104466222637210) (lf 436900847076114464) (lf 126455112319016)) (node (lf 10625612834976808796184) (lf 9445602264933327044768) (lf 128108541313192) (lf 10625612834976808796184)) (node (lf 8560118009301034123428) (lf 13893198019) (lf 8855513644349823500462) (lf 8560118009301034123428)) (node (lf 11216124826914795126824) (lf 1777861) (lf 3293453) (lf 11216124826914795126824)))) (node (node (node (lf 13423149193) (lf 34638441930775) (lf 5973401673) (lf 3162411)) (node (lf 1270031589472165906) (lf 35738356211743) (lf 59380608024644) (lf 139650460008506)) (node (lf 2751766563) (lf 56630687899719) (lf 7315742797) (lf 2751766563)) (node (lf 3288703013) (lf 14832738501) (lf 9445818464107209818288) (lf 3288703013))) (node (node (lf 1812127763) (lf 1515577) (lf 1008925627905540248) (lf 3342663)) (node (lf 6241394717) (lf 140200686117047) (lf 1071984270166769830) (lf 6241394717)) (node (lf 10847144912193109418018) (lf 1035945575462789314) (lf 62129856929895) (lf 10847144912193109418018)) (node (lf 1433647) (lf 16040714439) (lf 8523595838) (lf 1433647))) (node (node (lf 47830836387863) (lf 105565532782744) (lf 15101305037) (lf 3342703)) (node (lf 6375596055) (lf 141300197744825) (lf 860201) (lf 6375596055)) (node (lf 3837174991453258285064) (lf 7969930299079227113608) (lf 140203907735783) (lf 3837174991453258285064)) (node (lf 16040452263) (lf 123709085556937) (lf 3195139) (lf 16040452263))) (node (node (lf 963857191877664914) (lf 1548349) (lf 1153045214430691536) (lf 1572928)) (node (lf 123705863954585) (lf 5570601027) (lf 495455339820105770) (lf 123705863954585)) (node (lf 1400875) (lf 1053955576194228418) (lf 508967238281003056) (lf 1400875)) (node (lf 106114751783081) (lf 1810581) (lf 3244303) (lf 106114751783081))))) (node (node (node (node (lf 1335443) (lf 132504104607917) (lf 423386749323591750) (lf 3227927)) (node (lf 3246879172297385738248) (lf 4362575901) (lf 9445746396616225063072) (lf 1917034)) (node (lf 123708011454617) (lf 111063963566275) (lf 131407411765419) (lf 123708011454617)) (node (lf 129205167038635) (lf 5436448837) (lf 132507192074449) (lf 129205167038635))) (node (node (lf 1679517) (lf 279253966913945622) (lf 5973286937) (lf 3211569)) (node (lf 10537361555) (lf 69823216705583) (lf 1892455) (lf 128656283091016)) (node (lf 11544076450) (lf 113812943986883) (lf 7584194637) (lf 11544076450)) (node (lf 11879686315) (lf 6376005711) (lf 679987) (lf 11879686315))) (node (node (lf 84672462880915) (lf 3825655833) (lf 14765605018) (lf 3211601)) (node (lf 12684861595) (lf 140200551866551) (lf 7047274569) (lf 12684861595)) (node (lf 127005338443943) (lf 3837319128084159971396) (lf 69826438324327) (lf 127005338443943)) (node (lf 7449468971) (lf 53331750395977) (lf 17114710206) (lf 7449468971))) (node (node (lf 87421443301523) (lf 279256166205571098) (lf 69825364418639) (lf 117657945423896)) (node (lf 12819095707) (lf 141300197728417) (lf 7047028777) (lf 12819095707)) (node (lf 97318121824393) (lf 1663051) (lf 140203773485287) (lf 97318121824393)) (node (lf 62125695688745) (lf 1080978823360118984) (lf 3350935) (lf 62125695688745)))) (node (node (node (lf 1122313) (lf 1080969475564880040) (lf 14497276102) (lf 3211553)) (node (lf 101715094446217) (lf 105565801365676) (lf 811043) (lf 131953610063926)) (node (lf 2617548835) (lf 1459208065542299714) (lf 129758144315562) (lf 2617548835)) (node (lf 837765199746654370) (lf 7315628109) (lf 132507057856721) (lf 837765199746654370))) (node (node (lf 1433759) (lf 105015777091735) (lf 123709622509769) (lf 3277119)) (node (lf 12550660251) (lf 96111964126363120197550110) (lf 468430992672604198) (lf 131955757547606)) (node (lf 30239724216359) (lf 127007486189767) (lf 132507057873101) (lf 30239724216359)) (node (lf 11879686309) (lf 7449731143) (lf 884796) (lf 11879686309))) (node (node (lf 10537312403) (lf 3825541145) (lf 6510321693) (lf 3277149)) (node (lf 14832607389) (lf 140200551833759) (lf 7047274569) (lf 14832607389)) (node (lf 127005875298467) (lf 3837319128084159954952) (lf 69826438291503) (lf 127005875298467)) (node (lf 11879702699) (lf 12396644407632502292552) (lf 141303419248833) (lf 11879702699))) (node (node (lf 118208171548823) (lf 103916399583387) (lf 53332690051153) (lf 105564391079976)) (node (lf 35736342749209) (lf 9445602264933595545776) (lf 132506789159081) (lf 35736342749209)) (node (lf 128105521225897) (lf 13758980291) (lf 140203773485231) (lf 128105521225897)) (node (lf 62126769446957) (lf 5839151123) (lf 3195149) (lf 62126769446957)))) (node (node (node (lf 110512261243017) (lf 3959840787) (lf 1777753) (lf 3309861)) (node (lf 7969822190145161576584) (lf 1564735) (lf 7181459491) (lf 126456320278586)) (node (lf 11476967587) (lf 1630279) (lf 7584194667) (lf 11476967587)) (node (lf 3020251173) (lf 15906480331) (lf 9445818464107210014928) (lf 3020251173))) (node (node (lf 1204243) (lf 101167352037526) (lf 15101272217) (lf 3195205)) (node (lf 4093878299) (lf 140200686117051) (lf 130857454854310) (lf 131956831289446)) (node (lf 56628540203047) (lf 127008023109831) (lf 130307833036972) (lf 56628540203047)) (node (lf 15906218149) (lf 16040730831) (lf 69826438225983) (lf 15906218149))) (node (node (lf 30238247673875) (lf 106115288604825) (lf 15101304989) (lf 3211631)) (node (lf 6375612447) (lf 292768064666533920) (lf 7584161865) (lf 6375612447)) (node (lf 1384489) (lf 128107668906181) (lf 140203907735787) (lf 1384489)) (node (lf 12819226795) (lf 123709085573321) (lf 141303352131776) (lf 12819226795))) (node (node (lf 118209782145171) (lf 855787295844155546) (lf 436900846807679008) (lf 131952670539816)) (node (lf 10625756967207516225564) (lf 9445602263833815416992) (lf 131957033337000) (lf 10625756967207516225564)) (node (lf 8560118005452542083208) (lf 129206509461699) (lf 9372026984762097385646) (lf 8560118005452542083208)) (node (lf 11216124835161333678124) (lf 1777813) (lf 3326221) (lf 11216124835161333678124)))) (node (node (node (lf 368669) (lf 34638307680295) (lf 5973401625) (lf 3195179)) (node (lf 87421711769747) (lf 69823350956087) (lf 59380608024612) (lf 126456722931776)) (node (lf 3020234789) (lf 56630687883331) (lf 7315742765) (lf 3020234789)) (node (lf 4094042157) (lf 15906480325) (lf 9445818464106941382832) (lf 4094042157))) (node (node (lf 5570224147) (lf 35737953558569) (lf 14832722075) (lf 3162443)) (node (lf 4093878293) (lf 140200686117039) (lf 130857387475110) (lf 4093878293)) (node (lf 96218610196643) (lf 1035945575865442498) (lf 69826572574827) (lf 96218610196643)) (node (lf 3288719399) (lf 1071971074416656582) (lf 17181958382) (lf 3288719399))) (node (node (lf 47832447000599) (lf 1531963) (lf 15101304989) (lf 3252619)) (node (lf 6375858207) (lf 106115691323553) (lf 7047028777) (lf 6375858207)) (node (lf 3837174995301750325256) (lf 8560226109437932765320) (lf 132507192058063) (lf 3837174995301750325256)) (node (lf 16040583343) (lf 132505178579145) (lf 3219847) (lf 16040583343))) (node (node (lf 963870386419851410) (lf 4362575931) (lf 1013430876934635680) (lf 1638472)) (node (lf 123708011454623) (lf 5570617411) (lf 495455339819909162) (lf 123708011454623)) (node (lf 10994520702001000833058) (lf 1679437) (lf 508967238012370992) (lf 10994520702001000833058)) (node (lf 132503030849705) (lf 1613973) (lf 3260687) (lf 132503030849705))))))
set_option maxRecDepth 524288 in
private def p2312359 : Prog := (q (q (q (ReplayFast.packedGroup 6 0xa5c15482a704a60364408c7df0c81203e332866b08ca118434087ed0cf21f4410882a50d92203c210867f0ed21b5c342480f8f5a03623f4c39107c91836360852b0bdd03663fa85f9101218341c587e8807b036401e809c901b11442f2864e8fcb11343f24065881a101c01f8064901317bc40486c09017081c2d043c3878611da404c4630fea0ea422688078faa11da402c60f0d820ea407a84768dfb119c37e4803875e101a3fac4630fe9200624586868fff1a1c29f86888ffb13a438547fb866212fa209c43308251fe604d84448fef070c0e5815a8feb0ea423847f3830a142a3f8c011069d1fbe14d85bc864b0be419247ed885a1fae03884108fd303d423c47e7826204b436147e5878e11c23f1c1f105a91f8612987df80e208d209ec16102be043c09e47dd8d720f3435347db854a089a0f3c1e70afd1f6615482a70bf51f5e2ef81f68fab03d42f286108fa719f4125866a8fa319ac12286788797063429a43c587960f142fd47cf849e00440b047cd83b2077408c47cb829a12fa3c1c18d0f62142a3a0c7b10a1119a627484b48ccf12443a046638a7a13ea330c7710a32127232fc48b0939196629085190d71194e15285bc8837106c355841f0cd1193603b82348c97069c285441b8836109433346418d06106c34046338a1214e40d6c509035a144214cc211053208fc36b461f823e1b8a011c633004500b6329802c800b194c002461d8ca619022f9c6590be5179632c85e487e3197c1f845e18cbe178230ac65f0c29181e32f86068c0b197c30245eb8cbe17aa309c6630c991806331861e8bff198c30945f78cc218721f8c64b07e100b6300802c8be717fc01640238bee008a2f8c5f1004517962f98022800b179400245e18bc2001225ec24709791de620e87828eef12243bc476f84a61dda2e2c5cb0b89045e0d481168e6f0e4c3b744bd883e017c11582270252169c39b84bc8f9316941098121093d1f1e00b80968f8b0cdc25f47c386f214223e0c599076e16823dfc3790ad214223dec3790f411eee00b8362877f0de41df47b9855616ea3dbc01701311ed605782748f670ed425a47b18a5e14c401545f98bf200b23d7c31d0f1d1d5e18e87568f5b07340e582248f570ab43d4c4650b7911ae235802c8beb008c32985f48f4f0c5c20747a58a4215ea3d1c10505e517762ee80048f43112c220479f83e6177e01185df0c4d18e632f86388c6f198c31b4117822e049a3cec31709691e6e2b385c68f330cc4219840e8f2f151c2dc4795831a09ca3c7c78f09551e4e13e85ae8f2314842d7478f8b46102a3c6c5cf07c6167a3c5c1290da71224256453584f609cc06386d28a6714cc01485348f13127c252848d061d1e1e0a482328ea3052439444d989b21d423c2c14f04751e0e18e840c8f03017c206477f889e16c405d84728efb0ab43bdc4690b791de626284ae8eef0aec03682348eeb12442d447738d3209fc35045c18aca0b242e047718912122c35a45f98cc217e23b7c30306f91db62e385bf056e175a32ac6610ca91dae0f885808ed310ac3634767852e16ea3b2c5670b7d1d8e12b82ec8ebb1d742084761853616ea3afc223096117f62fe802c8e93002405887488ebb0154113475b8a4216b23acc53d0eaf12442554755879a1084238475380e2094c04b475183e215f23a7c53f0b711d360a784be8e97053c25d474986fa11223a3c54709551d1623085b88e870f342c047418a8e12b239fc30d09391cf609984ae8e7714642d747398916145426a849c8bbb198c2ee45fb8bf600b239bc31708151cd602f82288e670f342bd45ed8bda008a398c5170b59176e28c85ac8bb3176c2ec472f852e09f4179465b863a101a31fc02d0aa21804329865a8523198431f428f85220094147472d829205e2395c561029a12da394c2510465137e19a84df096a10542b0855f00f200d226fc00b066a12d425d856102a5135e26f84d709b219c226fc6a909be19da2e2c2bf0aca1712393c56307b2167a392c43b09091c8e19784b48e4313a425b46ff854a1bfa328c5410b7118be14f85bc8c5700b415785ff0cb218ba301c6630c55179e18e84aa87530e9c1d445e3805a179c301446b8bfe178c328846a8e3f0a5c37f471d879a11da38dc30106751c662a685b88e2f12242554715891212ba389c4890a82130c2564711856208d2387c149096d1c362b885be8e170cc425a470983b600d2383c46308ee0ea61d485b888270cc4209470584220892304c6610c111c0e2de83b10b75182e331860a8e03148426186e28dff11842de46fd880e0ebc2dc46fb8a8616e237cc20905e91bde24884ac8deb09fc2d846f3829208da378c42908211bbe22984448ddb0c5c20a46eb8a8216ea30dc65f0c3518ee32f863a8dc7122424f43bd877a1b8a374c573077a00d2373c5550a211b96245851909f51b8e0ef80348dc304cc25646df86120c1a09bc135026e1b0e36180048dbb02c422246db862e0efa36cc05f044d1b5e09982248dab0b2413d46d38a1614440dc839700551b460ed81188bf717ec2f7c0230bbf177c2f745d98bb20012367c0050046176433085ec8d9b135424f46cb86f21102364c2a50b751b1e198840e864f0c9c362c375060d1b0e01685dd0cc617ea360c5fb00591afe0a184ba8d7b19e4121c2430cf91aee26284d50d6d) (q (ReplayFast.packedGroup 6 0x1b4429a413d838204f2067c3a1019e00aa422c3e3086a11f2421c4eb028e12da39fc52b0e7d210616085c2907f0f8c2e78486907b14f434340938872024a41dc193037520e612882b10f0d1d4e2b58752906f14b414285ae906b1554284483381ca01f2387c4eb0e1d20c61f98444905f0bc417685950ba120b62a385ba8bd317a4009482b86f21564284482981aa035c2de420d83a60832413c5c70b0a170a412c25300e21c42411c253020e0bb2410c1c9037e0b5240dc5c90aae16fa0cec19d05a9206640c801290270eb425546d583161b523a5c74b0b79204622585b08fdf15242fc47ed877212fa3f3c2ad044e03742de47e5871a16b23f0c2fb06d11ea62f2862d05110aa615487a881770b6405d82d48fb7150c3ebc4630b7107a60f487ad0af91bee23386fa8ebb141413b475985561eb42dd47538316142a3a5c70308d51c4e14f82248e1715543fe4707863a1d62363c0e705a1191e0998493045201842f04625863e0c8436144478152111a180c301067d06ae13a81ab04f51826070847e838b0714089817e879f0f3c40d864689870e2440640238b5e16b414382850712008a187c383061d0fb62228449019e0e5401543438912130c2a084ab0a8216e41d683430b760fb406f84c3091214842bd85f90bc6191431e849d075a0be41c3832308c20f3a1a1c54109861224290857b068612721f6c1c90e2501ee072807a86330fb418c840a89bf005c1b044a98aaa12da24dc3e1090d10c608382530131108e0208052881b081c2ce41978222065c0c044078c1200f2198c10709010c961a8830106290c6e18283b906710a9e153813c842f041c218875283ef14fc2dd40158bd20052011c3cf004619220f0c4310fd5019620e8064838710bc363415f8fde19f20aec4ab0b46101a0a5c423064904f62a285ba813b17e4043c057010617b422685270b59020e22782830b6101de3bf87e50bd9015e140803b8a5216ba00fc68b0d0619ac04e85d50ba215e400f803b08ca118c230868100ee19fc21085bb010619e43e88211044e1c143d6805502561b042088415062e015c216866480af139c008805706960c2c2ee408388c21a04231846505a6020c2a785f90c4a07dc04387ed0cc9021e2738421049e00443e7815f09520d2c1a6846f093616b2041c21905a61a1404188210cc9020e273824f0022020c0e181cb02bd020e2fc85fd0c4a186c0fb813c80ef19ac2dd80770cf21f4438281330ed21a1203bc53b01061a142a386870856103c2088329065a01dc03c800d006a052c10082b90312078201dc5bd003f15e416986830cd60aa415282a70cf2007c23184610b6e17e42fe86810c4a186c0ae87e10cca093c21283310cfe00440fb813d02be122400884ab062e0c6c20a87e700aa085c043803b0b5107de0fb81a1050216ba198c15d01061a14215840f062e1c5a041c4e90105057633584c109ce134433f868501070cc426f874b082a01dc006401f854e0aa416986830cd6007c210877f0fca020c210877f0fca16e4154875d1025007e33588230b720a9433c82a705520a5c1698683003e08f4127866510221dfc133844d0107203c404401f8cfe0a9433c82a705520a5c2bc82d30d06020c3328253003e15342fc85fd0bd218943038015081a057c0ae819d03ed10363328679025212a411c80710c820194340401f8cca19fc1528679054e0aa42bc82d30d0a10342fc85fd0bd2189430d8015027a07dc00f8021104d1036274853b074a1f6c25b4083884a1dfc133844d0106153440787d8810710943bf8267089a14ec15385790d0a13a44138707075e209438584b70d0204a4206808302ba06743eb4827854e0aa42f187d90cba0a042a8851f0b5d2096212853b0e0e0ebc38584b70d0204a4206808302bd208e26e866a8493092407982d8904301c441083370829208612987df01b30aec06c47e1852e0a943f08678886710cc3f5481f892a04b4256481d86060e4c18a481b8c6e17bc08f8788903317ac2f848178382057a40ac1ed0a5215f2402c3b906f91f6e0a8876f006918462fb818081eb03d42f9c5f30c211d7627380110eb91e160a884be869f03140218052864b00441a68325069d066e14085af0336098a0f3c54503cd1d761d483af06991b9e296861e852708443ed40d9857200d204ec25f0d161a0c06c8425013a194c2de877f0cf20aa4153829b0cfa099c225844d0eba1a2c2dc853b0b7a0a5c34183a50e0e1c641d785490a8603b434286870d121b9c13e85af0a26142c0d58293018e1112373c2f30402081c01a88050d02103402a8785031e142c37387b106f6028c006804f01a1201603c8441088a1e141bd860d815a0032133c5bd054e0aa42d885ad08e21fd4140838b0bf50276335846508c61184340860d089a113c40985bb100a1b0430585ef050216bc0cd826304ce085c04e4805849e153c402868509ce1da433f4813854e1d7640986c08c1b1184340846308ca19ac12785b10b5a0a0414184dd0eba16ec30688058386153c0e5868502be1da4008867e8ebb118c23282a70c190366332868301b21134227875d0ca616f433c829705520a9c14d867d04a61f7c3208805102717bc407c2810a5a16ba3aec4610d0210b43f686790fa20844152875c81b3199434185b10b5a1bd414082830cfa203c32985bd0cf2) (ReplayFast.packedGroup 6 0x1c8434440cb80261a2c14b80570d02021c3418453088a039c01a81bd0e0616f423486c10c261804220809b0196144c2d785ad01821144010838d025e13e4446867b04fe19f415c8679042209ac0c08197091e128a097c3970a661cdc1be83e3108a0c142c6835a8197015c3408087086a1a0a05cc0130ece1a2a043c0130e3e1a2a02bc42b010e015c01a408780261a2c14b81bd03be076c0eb87fb0d0a20b404386870d06142c28984c50dc616bc2d687030b7a03040d1844d08ca17ea043c1d703be004c3458297105a1a1c28584c50a26004c3458297105a1a1c244849d068616b41848689089610041f187b1019611fa02bc0e90821013e2a38686807f13bc429403b848e19e2011c0e70889004e01f868900260b1c16782bd059a19ec01a867d10aa1bd428b804e802700fc34482970cf2066c00986850d7600ec011867b0eda0b2c16482b7006a19f40f784890a421c0424e838100ae0e342f88615010e08942578213042a0be42f04087826604d409040578d121cc422986cb0d0d008e01d80130cf2066c2df803f0d120a5c05c867d0b9a0b0415f8683004600d201dc0130cf2066c2df803f0486173416082b7057e1a0c01a867b00471a240438291074a1aec342875b0912148422687bd093a1f84343883d0a29004e33c819b0b7e00fc34482970046173416082b7057e0b741708683006a19ec196808701060714108805700261f4412282470cca00ec097842d081d00ee18b832f0cfe0f3401d412f896a12fc094816d045a010402a83f7012100ee17e88190699004e10881c5074a1c141138129097e0c5c19b832f0d0219fc36c8063079a0bf42fc834d0be204bc2f58012804719e40cd85bf007e1a2414b85d70cfa090c23680b90cf60b2c1648035074a0714011834100760c5c19b83b90d0210740f782fd05aa07a40ab81f104b2007416c80ed09ee12f4332843700810b56438838083d314840f441ef850a07bc16a4381850e216c2d941e983d217c403186150f92089a17ec3c9061a0d1a0f4c5ed0be217e430a87c903d100ee34484b5097e04a411285a50426085401d83410d1213dc290849d093e055c1858121000a185a011c1c5074a19fc19784b509da19ac29080230ed5071626084e1096a0cbc33f419b807e1a240ef819b058200d42b683bb0d0e1e84398419b807e090c33e81df0a761a2414b80b90cf60b2c01a856d0ae21a1c34286bb0a2e1cc424884ad100616bc2bd84fd09f603041c081c50bee17b205cc27f04221bd442a80570e0a0994131838f0172145c2f688210226184201fc297007e077c2b1803505820b2c167867d0cf619e413f821104861bd442a819b04ca089c1c780b9080e17b201fc2970b7e172c33e803f05960b3c17e403f8b7e172c2a9803f00690cb63418417084a190421084110cca103c33f806f065a00d22a9c67d052e0b3416482fd8cf219ec108827f0dea099422587f8807f00fc17e855309b619fa2a9c32f038d0bf626084b5038f1314342403f8b7e172c33e803f0cf20b1c33d827f0dea1cec027c7bd0d0d00fe1d280330b7e172c33e85c90d0615e42da821905a200fc253804f0eea1a1a027c48b0a32176c39d844b089a113c14284410bde0d9c32b86e50a02071c2a9403f8b7e172c121867d0b921a0c14b86850bea169c1128227026a015401f804f0d0e19842ed873b071a0bf422782850d9d013e39e85130a1614241388187031a0db41bb802b001a013c02345f58d0a16fc2e5867d0b921a0c2fa868706f21b2c22d87408eeb225c39ec7bd0b5917d624485190cc21dd42ed873b071a084c10a844f050a17d42f686170bb21f2417c873c913b158c2df45a189de168232fc65f0d0d226e0748046913319ec3298678912f144c3e1489590aa19f23f4c3b30fd1019e033800c9127007c33d489186861a22447c62f0cf101d603a80ad008d223605880a9015e0de41b9837b006a00ac00681891116142c0ef87cd036a09ca445c37b06e602a4058802b0da200320a6c14d0231131e18e84c70e2d222633d82110cf1221e1ca837c910b112422080c90165220e1ad8305067d22062d6887f8a421a2243ec5210d3521ee02280b2907b1a2441e868490f30ecc1c883e890ef05141194295831614d2066c0cd052921d60ef857490e70cb420748718a26142432c486f81d20ef2436c01702f5214e00b817883bb077401a407980f21042120c24110a5198627c86608c3f0314015451589161452264c4c90c3d1f3e27387ce8e8f12443a346e789921b9a421c56110850c3e2b384be85f70bec187485d8772217203dc04500f50ed61b083b506c91c8e3918034906701144194707854a1c12266c4cd0e0d21ae23187188d7f0ce435f4869831a142a433c79305ed0b6e0a0823283eb0b5c16d81c103e917fe2ff8120821f123c08748658a9e16ec0e486d280a700240294863833e07d21e1c4630785218623282a30b79149629285ec90bf05ec0bc8115024d2176182833a821f043c24f485b817a0b5a42cc5bd01b610223b3c53b0ecd200e29481ef0af91ee62a287b880770a1401d43b18762200a42bc27f0f21215613f85ae874f0e9c1d8857a90a70a7c36c485186f61102427c3670881213605882789097146424f40418132025c020807e90930d8c1808364908f08242cc45158a2a13ea368c503036e))) (q (ReplayFast.packedGroup 6 0x2bc22443598a5616b205fc0bf0bd90d4e35384210d650c0e1468276800b0fe400242f384020bca002c0050606110213dc40708fd07be25785a303dd001613d80050a1e061c22280af08820de409782730dba06d400683cb0f9a00d213dc27b06121304330427b800a04bc1a987bf0ea60d640c68035015e09ea1acc00506af1b74006435386a613a41ce435386121b3a1a8c18d04f50c7e2a38744846721942fd415182a208ca175c66b0dc219e2174c5b105cf1d0433d426980da00d2132c7610cf9096e2f3867e8447039420a41fb888a032c07085850b0e120a0b7c82f02de0bca0d0c211048a1a520c4c01b04b605ca0c1c57f034215ea09fc0a30055044e01a80a7022504e609c80a7001904862f58120824b00d43e5800c800b00142298125073a11141ab83530c11049609282e9000a04fc229830909820e741d98441088a0d5c1a985d306f20dcc23f80c305ce0bac01580350306142c0dd856b094104fe22986cb073a1104222835706a60dcc23f80e1018604e601a8113900600aa01bc5610019001609282e90d321dd4278835106b20d5c18484c106261ffc1fc83ff081e11042228379006e04fc015814d000a011420d410d82460462022c093012a095c0864005825e04941748309098212840024037805e15dc06540058982065404d815709f2011401a80b3111206f40fd8183006e142c0dd853b04fa1fbc2d7887d0d0209a413281130302188c31080050c3604e409d8223063e1e3a09fc0a3014e00d40068189027e0464250c11b09411ffe1fc87fe900715bc3f1c1830a15128625084a509121f8a3ffc2e90d321dd409284f106a20d4c1df8313025e130422084450b8e14ec2b78507006a028c056802b001a1fee09187f9823204a43f7c6d30d091f8e29086b68eeb13b41ce469985d20494279812f0f36224a174c12507f21a641744045808a00d234cc30909820e742768774808b0514119823b04aa0112174c125025e1f2422284f706a60d441ab84f30612110434c87370dae0ecc23f8031006612fc2e9810505d205340598235000e054a3e4c5c708821b5e1dd87368d3b03fc41f4695854a1b5a2b0c1890a1504961fc812509de0e72092c7bd024a158434e87c90a7616141a88357081e0ecc34a47c988820dcc22280cb814602b4065802a8d3b0e5c284850b06f20dcc0c48035001a060c01580a708891a5600f86930d2a1d1434e4561903a20d427a45178ac2080438041258f7a04941ce84ef1126173c22983b386ae0d4c23e41258f92114c2208445073a1cdc1c983b306ae13bc0188033108a11fc061828f005602cc00381250326145a3efc0ad00691f261ce84ef11261ef60978826873b207418a839d08811e862d885db0ee51dd63b8871e877f15b41df4767848a1b5a398c00906f61cc2266c4cd0d111d0613f867c83a7077c0e947318e62112239ec6590b591cc606480e701651c9636580348e471ffc345404f809e1a12022c04500f91c8609281ba8d33007c34c87390d35031602180c48e3f196424e47138cb216ba388c2c90e0b0b2c01a41d783be075c28547018b9e1672062c0c50165133634286810d0e133433f46f5857a1652330c6610d0d1b662e4847c8d9f1a2439c868680ff0394022807e8ceb1314369449b8b9e126a15cc2b905e919a610484eb02f1042e17782f304a6042a32dc3e30e49195e03780348c9f092c3f14617885621ca30ac2cf00da08e2308c2b104e907ae0a4825109d608dc3a841d383a616720cec19d03d605822fac55f0ac200d22f5c6150be1063e1bd818e8bc315942b180348b6712dc0a887228b2b175c2df45938ab607fc2cd45598a961fba2a9c2530e21145e2ca858d0375143e22284410152134e1b9802a897b117c3d8441983e209220c4c1890069101e2c98480851b0a34145802a87ef0ac411943a58b761c0c31f419d83460672095c23f042604ac38943978ab2156c01a4381898a137433a41a5834a1ea21bbc27304ea061c054802a865b13a42af832f09710bf624484c509390b5622d845900550b36245884a858f06d4093425984aa1f7a123c1e90b4a08a211bc237097621bc25b4243819205320ecc2c904e607642e3422d88ba117c01541ef8832196a0c7c50f0a1207640c741e98266134c257419180160ddc0c841c586e600ac22b819b814611120cbc5730b8d0536072887a826b1424343412f80ae04d428985ad089604bc1dc8440825f004c34582970b760534343853f0d1220b4342853b0b7a015c1d2812e829b04d428985ad08961b2c02b413580261a2c14b85bb0a76015c09a87c30d0d04d6009868b052e16ec29f8689105a1a142de853b00ae0e942ed844b08820ee4097c669096a19fc26080b881971fcc006405780ae19fc065803500261a2c14b87030b7a136c2dd80b90d0e075c29d850b0a22144c2d785ad025e112c06081bd088a0dec445809b0cf60a04406873f061a16942468489091e12941358685023606040a68623001a00dc002412f889603040de8465089a1b04222888b0bde0a0433d40cb80261a2c14b85bd01d2039c065868308c21a0441884108197039c37740b989161cec28c85db0a96127c39f80c1034617942f7864f0d821194228405780261a2c14b80570d02021c34180b908a611142dd80e7006a1c240eb80cb0a161a1c416853f0d0a) (q (ReplayFast.packedGroup 6 0x19f21a1c68906861a2a1d0c3a10a7112ae208840f10ba090a23bc04f0d1511d6229844084871104121844888ab0eec1be42998d461a3c14c8676887f21d42e14425806200241ba80b30891026e0be809a88370e3423a43cb89121a121d1c5cd10810dde2b687c2838b08b40e2844084ff040c23f416985d205a42e1409b813609aa09cc5610271077e2488662835b0de40d6410d8dea171a009c04d03ea004c2e185bf03be09fc01a82c1021909fe2b683a281c7038c0748096821b04340b4c44b004504362d685b110fa148413f86a28027004c0fa84f1009a0434299800502d21bbc1bb802f01ce15d42e3416983ea043432c877102d214ec1ca844106ce19220e9c2c10b8d05a60fa8013009a0f2c2e34119857e171a086c1f509e213cc026810d0b9a0f94229844110a21bbc2818507000a0ddc0e280ad001a0a3c091811902d2074a1f2c12f0b8d043602681f509e6004c1e5810d0d090f7e10182ec821b13042e3853b0ade00d41ef8851088a110405680a306e6141c006802b0f1604321efc44b11010f2e2eb82bf075b0b0401a43ab8b5e1a7c13f869686b316bc3b984fb0a7a1a6c42a86a2802707d41ac804d0026171c1d1c3bb08820e56225873c86ef114c377843506d70314200435983ea01342b6837906b218cc1d0844086b30de4026856d0a110d4e16585e700190d0622284830643038401a40a7814e00d41b5802a85ff0e5422442db86f20b6c31086ca831f0de40c742db8f6220aa145c89d0069088625782210b5108ce2ed8686838307040fdc5190d0d07d63de804c83af0b241e5800c8383225433d41b18b9616fa078c06b0019034e34184250cc902e60da81b102e50136026868a80ef0dfc1bb404d809a2244342404d8d16130407884ef0172013403b877101a61a9435a873f02d6176c1d6873a81a7034c0e0841d063a013c0ae40bd817a07d20e0c7970d59034e3cb86a680ef013405c80f109de13040c4877100ee1a9435a86b108421dfc39f816b07561cea03bc4c103121dc42dc85bd0e3214ec2a3854f052e1a9c359835302d601dc2fc80d3055a20a4151868d08ee1a84128864d07821ca416d8129028a003438a803509421b6a0b5c52d093e068c2d7404d82d6013405c86850e3216f41e8868302de19ea0b5c04d017203c42de82970b7214ec0af816b1131057e0af867a831f06b410f418988a610a4065416b84a20824277816b0b9e0bd4177810501fe041c01581c1003606d41ed8173028a00d20b7c80f083505ae1f08454818f11341ac40b9818e03c427784c10d0e17ac2a3854901721a92065c44110ba103a063c0cb0f6214c42c7858d0a26013407882d50c12110406380c306f2120c2d7867b0e82015c0b740cb819601340c482d50c1211041b9802b0146029c006882b02d600d20c4c00b031d05ae2ad85608197013407881d7088a06242228851040a009401480b3001a032c07380e1024606140e98585051e0bd40b5811883af01340eb81950982112c2d885ad0a561a0c23184650cf60a0c119868483af00a4229885103f60e5c3f1872483a7048c0c281ba83131b2c0568035072e1f8a026c04d0a62087a026c0f109de0bfc342821f030e01343f983210219013610f8205030e00a40eb800d0162179c4268449051606d41bc85d507ca16740e9839706820b14026815503110bfe22986ef0d9602bc17f43418bce226c01a41d786f620ac0eb83b2864314ec094867485ff075c01a427b8a9a0c84255421f85aa143a078c68509ea1a5410f827b01e10abe412867a81e3007c2bc80f10b7a0a5c33d82af051a0dda078c66b068216e42a6854f0cfa16f415186c10bf219141e886e701e21a0a13dc27b09e9087e27a8695055e087c34242af8a5e0dcc1ef831308b20e8a10fc4f50d2a09ec10f853105aa143c449421f89ea1a5413d84c10a1a19cc2f2846508c6219401685fd0c6218ec10f801f0cd9087e16984890682097c21f853b0da616ec25582af05fe087c2d445e58cde0f4441b88650d9d143627a869504f61434449828d087e14ec2f285ba887f0a3421f850f040e061c3f98720887f0a3421f450d8a1a19f22f2c29706ed143626085e509ea1a5413d86e707a21b3c341443f85aa061c21f850c84f710d422986ef108a09ec36588510b1a16142e780c301c20014084856108021b86026800c887f10fc13c441b81061f620e0c7b10835056e3fb85bb038207240ad44558a5e001422a46cf88c6119436085ef0c5b113c14385b08bcb04c42a786d288eb0e3c24e44558a5e0dcc22a83a2880b0a1c42d85b087a314ac3f282fc81e317bc1e8844f01e211d21d6c0c10757179431685ed0b7216f42a485590fb20a8c144432387561f8217fc3ad080a0bfc191465b8b9e041c32d46b981c2030c084469987c610bc23e46958d0e1a142a385eb8bb617ac372457b8d721acc3ee857a84cb099433d464989f61a1a034c0690019191e1bc88848c430324224434b883a0c743af87ae81bb178c324834a81af037406b4495892a191a127c24f0cc90e1e098881681af035c044434b86960d341c383d28c370a34308460985aa11122f5c44b109d179e05886dd03560b522e9c0af07db06ac1f68274864f0c9c0064587845a143a0ebc1d70aef156c14a42f385660bca250c3750069106e206802a880f02bc01a43b3806a) (ReplayFast.packedGroup 6 0x11141658441001602b4053400b81221da422282cb08820a2c15b800b0592187c1be845508020ee429f859d097e10e427681da85930a2c220844506ce009c05980e70b8e14ec37286868583095c3e342b7864e0adc01580a300690ade1b7800c85170e542208445015e1db432c83bb051615d40ecc79303b10a2e16480348487196432442238ee21aec38f41db82521f4444486810cca1cd433c418f89aa1a2208cc4f300320d7a064c56f02321652048c18f0192206c064818f08a61b2c220837307ce1bbc0ed809103120d4c01783410b9a039c2e3853b0d0a088c43f889484471a44263869283b70324229818f0d96076c1f240c9831e032410fc55707c9074e2ed821e82d3171c2df82c10bad0326121818f01220a2c06484ab02d215b401a83f310a2111419d822282d30324048828b095605a4121818f0b8e0b0401a83f30d95032606482cf0cfe0adc29d82db03a6131c35742db898e1aaa167c091019214ec35286b10d6e13840e9c3cd0f49032614580c902d2090c0e980348193063c04886cb06f2032422c833d07d60efa0b4c28b0bae05a40c785950ada076a145c18f0eda15b429e4243831e15bc08c818f0ade16520edc56f0069063e048818f08a6110442e8503031e0a2c0ed85c5059e158c01a82c104850b3e2e685be857b10dc19842b78996133c354428b831e114c22086ef056e172414583e107b60df42df85650942039c2e142b7831e0adc229844106ce02443438685092219641ac42b7831e076c37780af08a611042e4828b07c20f6c1be85c109410a2e2e486ef08a61b6424184370d71063e0c781dd889608ca0e0c4c50ead063e0ee818f0382172c222824301ce0a2a121c5cb0b8507060e081dd088a02bc2f083e483bb063c048844110ba11140ed80cb082a10b4072803500f60eec08641db812213320c7c18f057e171422083670122171c35d853b09f5063e0c781978aca0f920c7c0330122175c21f85be827308140bd81b70b3503a614682748123065c3b280910b96063c074844b05d103a616d879b0706159c220844505ba0dcc073858d027102460cb80910f36063c1c1839d0326114c37886ef085203a41b54197856e0e540cb853b0122076c220836709f617ac26d86a6832f02440ed819703ba0cdc25a41dd86420ef42e341db8de21bbc28180e5066e0cd437482430e22171a0cbc39509ee02442208445103a076c16581970ae212cc1118034832f11142e3819701ce0af4062803508020cdc216807b0829076e22282c9015e00d42b8876c812302440ed84530dde1b2c428879b01ce0ce4384830e83b702442b381dd0f3616fc1c1819305b60ce418784b50e12076c275858d01ce0b3c2858609030a054a0c9c1930733159c2df879b05aa06b416583ad0bad064e3cd86cb088a0b2c25b4091812207740c9845308820d9c16e85c30b8e17242e682d08327064c22583990aba1cf21ccc193089607742df873d0b961e82190c0310bc9064e048844106ce0b742e3853b0aba13ec0c984d685bb11042ce8398832707740488441059614cc32c844505ba15c419083990b86175c01a80a3015a10f43c98192887b1afc006419380160c141b78193097600ac101c20305da058c0dd4399888a039c1de42dd8882171c0cb82c10b3a00d2048c7bd012105b6003828f073102461ca84f703ba11042228367012205b428785cd032e0b4629d87130dca1dca0cbc4450882171c07382d102921fb401a416d8066015c0cb4091888220741b3844509ee13040ee82cb0a1e175c27d853b0b8e043416082dd05c201fc0628401006a10f41dc809102da12fa27dc6590af6122c27d450f8e1a170c25bc0e700690b2e2b981970b7e0afc2eb41dd83ba063e2b381d7031e1c143cd41dd85961ef40ee42ff8baa00d2165c1dd059614cc00242cb83ba13dc16482cb08a61bbc22086dd015e128400684b7028615c43f642cb85961db42b882ff0ab602bc25b800c85970b242ea82cb006907760ee82b78aba0f920eec2b70592114c3778441015e12842ce81dc856f0adc2874407880e111215bc2b70eda15c416485d30069188607d87628a1f1db42b882c90bae143c01a45e789b61374338424384860df42ad8027029917962e380e70ab6112418284b48733064c390430186020e62212c56d031d077619c81dc8193112422080c908490b2e16585d2896f002c01a83390ae61f2a164c2c9032d0756395803483a307540e884b68bb7061c298850a85ff02c417f86dc8a7f0eec1dc874c860f0ccc18342ff85fe1d221dec1dd0e120ef425b45158a7e14522eac3330d89077625d81dd096916761dd83b90969163e1dc835a8b0b124427e457790520b5a1d9c3b3015e179c1a8800c876700bc01883b286870d0c34241ff83fe05140bc4561858615da1ccc36306c20e641f4455b8892221c2224547858621da11fc23f0cd514f60eb851186a600d2287c2cb0b850d4e165835283af075c05886d486a702bc1a8802f06a60ece1bd83b283af15bc0c581d706f614421bbc43b07c61eea1a5c4cf0695011600b8044822702b4089404588720112089c3770225091e09982468a1b06343684507898a21920ebc56f03ad140e214840e87071cc4428432387060c8a0c8c033032106e61c187e0819f06e406744f184ae21b214cc69b05321ada26cc66b09b2)))) (q (q (ReplayFast.packedGroup 6 0x1a240f8849d0176024202dc6790cfa08fc002814d0d0204bc02d841100aa01ec11383ed1111016e335867d000a1a2c09786810cf208fc0ec853b029a129c3328417011613e405f867f0022139c0ce807701ae03cc12480890786079402d863e81af1a04214868280ef19f4002868b03e210642a185450c9e02ec077846b0bf209f42f6807702bd02fe3fe842f0d121064341408b882e1a0429d80050d16129c33c823f0cd61a1c391854b0a921ff433f801109ce16f40ce80d70ab2178c235863d01e6052c04582d7078e02fa0ecc5b5029a16ea0ebc2a30aed02563708094804b0ca4188802483ab173c10483e30b410736206822c838b17d425a83370375023e109808e836309540d841bb908600d2035c335066e01aa0dac5f50b3506c603886f2835b10ec41f41a988d221620d3c429066e103a0cbc7190a9a204a0c9c82901ed06162758209108e166c2e787e88167041c2e780b282db03fc24240db81b616f20b4c1490ea2094411b40ef853a03bc16c4163820e094c17a415587a2141c2fd415385461dea058c545054216ea04fc465105211ca023c073013e011a052c4210e390036052800c813f027c00640ab81560032025c04b001901f6058800c800f001c03e414d829a19e2031c107087611fa00ac245002a091c0f480630b46169424a83b10f5a17f20a6c67d053e1a2a023c047001901ce039800c828f05fc311861d064504fe08385cf05ed012610082b8806f1a0423080368073022404580390091049e2b487c4824b0a5c3c3409d88ca0272091c18d04f1046e195831106b504662b4856b0069044e15a8034821b1554297859b07221422084c52f07c2165a073c10708760b02072c14909d612a2070c6790cd604cc3bb40cd89ba1b042f185ef0cba14ac1e885510b5a03261c4876a818b069c10540c38b7207342de40b384ae1be2030c01101b90056099824509a212b42d28229044a036c24984b1103e0d2c02f80610c4a176400a838680df0824277878c80d701bc03581d5001902b620987fd00de17d2053c4dd0599028e1968034812706ac06682748123148c292408f892e16a203ac01704ae01d4104866909e200d407d808f036e06a40da82030872038a047c0170412095c33484f10286049a011c257002e008c0bc408d82021eda026c005009901d60a381fd02f1010e32b8410806f001434540298a62192c2cc402389e204540aa40058046087c0024027840e1662011c091000a004c0118313004e00a41fc84408053172c36b873707b21c9c2cb82070a6d009e014809100460c24002801308821cdc2ce8685098a1982011c0050046009c2e580370ac6210401a403783620012013c0270053112c01487a0804f00a4002828f004602440098441088a009c1a78401085620cc01b83e50ac600d405680e70b8608ec11a85830b1609740a0816310760ada01bc4450052008c36380a6804f10e4200802700a203140a680e70822170c2e385890aba220a014c1dd0046110422280af07ca0eec01a402787b2163a012c43909bd008e0cb8004802713a40fa400984aa005c0ff4005800a0024229844106e6024437786cb086a004c36e8043015a100401a83090ade01d42e38513057e00dc17e83aa8027001400486ef0122114c3658851004a10d4009803506a60714006802301c203940c2879b08fe120435d83c106aa17341ff85c7012614ec3fd825d004d004e00280090dde024422986cb10a2009421a8401069e00d41a980fd0746039c072847f0f36171c37883c10d76004c29d833f06c2005c0478027846a1e9414c4025805e15bc012802880130024002802707f2032436587df088901d608988030c1100ee00b8848806f1c241de8325097d009e048800906260c4400280270d7600ec1fc83f50192111401a8353001a00dc01180e101ca004c0c285c70b86104429d85d7060201d43fd801880eb1dbc160868507960baa01dc425014500de09f8608804f02441898311000a0e643cd85670d96008c1de83250249002600280270732116416a8091006e0fcc1fe808d001200ec00980b30ada0fa401a835b00ea0cfa059c0050b2a171c0d683ac811b0014013839907e600dc22c8091011a004c05183e906b60c5c01a81690a761aec38b8684814700c4323408d800a00ee2128510806f03240024029805e075c0594027888a00140648027015a1c92013c091088a009c1a7840108560014064844110f20dcc42886cb03261aec19f8119001a00d405180e70056171c09181850a761fe2013c091088a110443c800510a21b2c21c840100a214f40a681930822004c19f835a804b009c01286330a720dec01b400b80761992002c0910016114c21a86ef088214cc01483130e6e0014018803307ae0ee423e847f06c6173406181090056005c107859d0f9202340b680b2811b1dc432c86890a6609c413681bb02361b32014c00b08a611041b380910dde10d42008029018a0e8c07382d10b8d00a6048800b08a610d422084010dde0d3c01480af0cb2076401a402987ae0ee423f808d06b9002e00583f900160c24111844100161cdc1dc86d70a66001425a400b872a11041b3800b0ee220f4121400b81221114220828b0596002c014802503b60bfc01a80b308aa0ee42ce8007021a12fc276815283b7111407380a78b8e14ec2f586868017) (q (ReplayFast.packedGroup 6 0x19403a403f8982002c077842d031e13140358684805f002c01784370d7a041c002868b0b76204414b847f01660f043d28688805f19e43e880050d161a0c364867b0002055c35e82d30b5e16c42dd85b90f56112c22782ab08c611bc2fc813d02a211143448687004b02bc1cb80a080471f4435e820900161a0c32084210cfe13bc01f8071015a00942788023022a00bc07886e10089023e35e812f0165000600587d10d7a08f428980d1041200043418793027d00063e88679000a1a2c35e800b01a208f410480d70cfe136c289815705a616b42d780c7089e09f4091830b02f61ec434382cd034604843d485f10002023c37f83f082f7040409781dc82471274252848f03460482035c40f00d6104206bc01709de217c0db817a81a3020428986790d7a0b4c3e8823d0d12001434581d306861e6434080d10d061904077875b0b7a113c226821d05560ab410584090b5e068c2d186cc81a31e6400b81070876010407180d1019e0f7c1d040d189da120423f80d707ba0f7c29c404b8152048c068804b06f6110a0e9c67f0fa20014345818f0d12144c0ab86bd05a604cc3418437047a1af43e886890cf2001434582d302ae144c0c7867f02661a0c08381d303b616ec36482970cf611fc1cd8539051a0f7a0edc0cf074216ec14b83de83a719fc34487d1000a1a2c2a2818f0a26055c35e82d30b5a16bc060808b0b02144c3e880050d161a242d6844b0d7a0b4c0ab818f02661a0c08383c1086e11fa045c19f0f3e022c39f830d0c4e123c2ff84a482670f3409985810a8a1d6c227844d0f3e067c2d741c1863611020dfc3cd09c211b42e8858103c6219a0dac035030708b4365413d88ca118c2db857f030604f40ef808a8087069c021403389de082401983d9036a008a033c43b020e005c3cc81430656019c02041af8876005c03183fb06b90646005865b0d79063601a85f50f0905e607f85f482df0f6c2414169860a20120afc5bb0a96057643087030d8105062a487d68217036408540b3801602cc3e841038206115c23f40db88d2036c3bc408b811607e200ac31d0029028643480a0827308bc0f440d785c6035a00ac41d00290496063816e81f70a040ed409588720252051c4e901f5023626286e280eb13b403a408781b20642038c43901190196274814080b713b40b4400d831a003202ac5f50e1d00263e986bd047a19f41268665010e1a04077807100ca015433f8017000a1a2c02d868500121944344405b89da016c0ff80a280ab021c340807100a9021e3e986bd0cfa0934332812f04b1015634186bd047a100c07780550d0a1f4c35e823d000a1a2c09285bc80ab1de402a8087047101c6341840301de1f4c35e812902921a14038867f099e0c740f740718fa61af40a486850cfa0934332840301de002434480050ca21a2a032c6bd049a1994036823d0c2a08e435e82c502bd0136267831d02ba01942a6854f035d002621c8009009a001434586bd00e21a0c21986810e8a14ec0e94071809a1f4c2778017047a0f8c03881390b0d002600286bd0fa613bc0048017047a057c3f580ef01fa0ddc01a83b908e9016e0a4805b02f208343c34071800a14ec33e804d0d1616ec3b082970cf60ecc1cb8342809b1a1c3428005009a1a2c3448659037d0136343867d049a199434287d30d7a0014345847700e21a04111804d038219fa026c04d002e0f8c21d8365061207ec17e42238d020c7c341407180e210cc33f84cf0dda1d1a110c861018617e201dc4ef0075087e277801708762122062c41d063a031210ac77109fa1a1a050c0a10a150276231809c84270edc23f417f8bee0a440bf81b909fd05862718160841f0a5c3a8420b878a201a093c149024e03643a841c9839218aa101c1fb10a907d62fc85e901b90646129807681431424006c18b030e028401a836d03220032089c2b3022507ce244819702a907c6104813e821f043c109822483d308c411b41e58aaa166a04fc09f0fea18aa042c08501b906963bf84710b5a16c4133838b0349032629380c883bf00b431441dd85da1644178413787de04da07ec0fd00da025a0edc2830fb102ae055827481ef17cc07b408d80a2095c04641af8c0e17f20a0c32f07b20d8a04ac01704aa076c01583b5062205e40a08069012905e60bb81af02f1076e18983d506c9073e22785fa8397150c360415f82be1a2a0dfc4cb037e15041d385b8837f1d3c26581bf0dd6037c360854103be16142d785ad018206641c285ee837f15042be81bf0ccd06b60d1819d818220320a8c51f0a3a17b2062c221081502de0e780c4807b098c13580b70079052e08381ac8267138439940fb8ede17d42d940f387820d32077c0370d0502860c68187015602841b8802a80cf03ec03382c081af0b940bc817b02860b1a05fc5af0e5e16ea05dc3db0069024622e849a807f082412b803e801b0034015408b827a07ca03dc435107d01de0a882690469017613982c5058600d202cc05d00b21b0a02fc4e503da14a43a1405b89da1cb2009c0130d0a19e433e823f0cd600140a684d10cf204cc33287670b4a12bc115831700aa017c20a8680802719e433e823f0cd6016c33c866500be107c002868b03b214ec33e814d048204ac11585a50b4e085409481cb0dfa1df420586c10bf20c5c2ee84b905f20c64260867f0026) (ReplayFast.packedGroup 6 0xb4c3ad80c104fa148426a819d09860e340f38581094a078c0ac88230cca107c02c81a901ee0222017c4d5034607b4252858102c20d141e740038d161a24039867d0006137426d866b0cfe03940a4832d0d0e20040fd802f0d0620dc10182330e76031c33d80c104fa17b4020817d00b9010627e88610ab100be07281fb10021a1c0a4832d0cfa11b42d7827d050a0b9c119805d033a05f41c28500800701cc33e86890d1620dc017815701ca1a1c40081fb04660b3439d841b018217b4090829100060444020402f80e619f4344868b01d6007c3418893005e16bc13e8057025e045c13a40578cd61a1c023811d014d011e41b80c70b5a113c2f685ef10c21a1c32f814102be1564150817e805f144c0fd87530f7e00942aa8057006a0d44049803f005e011a075c0730d1211b407585ad0b5e09f417380651002155409782950bb61ed40da40eb88da1a2c039867d106e1a2428981fb0a5615543df805701d620342d882e904fa009413a40eb816a101401f829b0cf501ce34481eb0cd6137416986890cd601cc00f86831126031c15880750b5a16bc227827d0f5209d406f80a902061a1a03ac513023e07ea039c66b0d1211b403985ad0b5e112c06080190cfe007403280f30cca01d407584a50f9e0c340cf880c81e7173c1298107086e01240b780fd006903ae06081a30932130c3f840658182127c20d81a310190066274843502961a7400c85f500ca1e3406bc201006901ce34485cf0cd6144c0fd855501ae00740798403005e1efc02b83390e9a063407f80730c1a03aa079c67f0d0210a40d3821700f206343328075006a0c5c00880f30a2d00e62f785f10c1e18140c9803881af0f8c274859680171b0400583a90f4900ce02d80d70065047e2aa801681af082412b80d6822f02a4081c7b1004902ee2e7820904a2045400d8397028a02ec38040f98cf2000421783e308061a2c236865b020605343d885bb0e9614ec3f3803f111102fe2e781d5041201bc28987b10a760e5c07c80be80ab173c104825100aa045607f82bb05e901de06c807681eb083c2de40f18d96101a073c24f0cd5038e4278514806f19f43418037111d037e245851b023e127a068c73903721452059c6810d0a11dc12d406d847a01c43e986f300da0152056c759074902ae0f080708137037c0e4409185b2218c16b408f87920e3c2c0408d86e60094221407f89d6050c25c40758cfe109c33240718cfa0934332406b8e460762033c2fb0a01011608384370121010e158810702c610dc2188091040e187c30d40418a0213f42a48368803705cc0ba84ef003500c6183807c805f0dec284402386e6110a00bc75310d214241bc837b06e6044c01a828d0155002e2a281ca8003002c04086790d7a0b4c002868b002e19fc018868300021a04077806b0d121d5405285bd089e0aac15686fb01e90006022867b00461f4435e802f056a044c19b800109d617d425a40018082011433d86bd005e044c00b867f00621a0c0028023000208f434481bf0f7e1962020c0450cf61af401781130046005c33f80310d061f44002868b0002055c16982e105be010434484e10159010627587c0805f00c43e88005004600bc13e800b0d7a08f402082ef0c42174427581c48083005c33f80310d0610843e88005005e09f435e823d03c6082434485d109c20f34178858101da16ac23c4031808a19ec011802f04fa1f44002800b0d7a08f408381f1086e019c17681fd0062010c3404031847a1af43e8800b005e09f40f88107000a008c022867b002e019c1ef822d05da07f43da8035080610dc0188213008205c40b381c10971019e34582970226114c2dd844106f21c8a00bc0450cf61f44011802f04fa002c35e823d002e13b43cc80710d06041c21d80e70f6e01d403f82f104ee045c0bb8067035e11ec22240718d7a1f440058001004600cc3cc84ed002e011433d80050d1611b401b8071087203c42dc4075802e1e6421d80e3008101ae01186bd00161f44017827d04120004275806b037604bc310406b8abe1ecc2cd403380ea00c401940458cf2001434582a5008a00bc13e823d00161af43e88209027e008c27580050d1616f4077842d00d5011633c8211000a1a2c1528001008a1a0c2dd853b0e46114c222809b0a1501163448679000a1a2c3dc809d0ca5008e00283430d0a131433c80050d161a14011868708ee023c37b40238fa219e4002868b005e09f411e800b0d7a082409f868300020204169802307a2141c43587ab0bf20234022853b0da6023e10d85ba811b16b4046844f03462022022c52d0bda02d4141867b007f14242ed84d2805f19e4002868b005e023c341803f0d0a153c2a683d10b5e16c43d5852d039d00fe04780d1007e00bc3e88679000a1a2c000800b02ae1af4022867f022a02cc34441158cf2023c3e886bd0016000401780d1008a14ec0c2873b02690116002868b0d06005c03884390f321a0437f867b008a03c629d87230a1614240c3887900560e4c1b240d1805e19e43e880050d16034427586850a9a03c4047868281e316bc2d887ab0a5a113c0aa408f811e03463c8868881670b4c34180ad8a4204ca01fc02f0a761304000800b0fa21af40c784db098a08242cd867f0d0a0f6403a402f805e00fc0c784db032219fa01fc02f000a1a2c01f85b8808b))) (q (q (ReplayFast.packedGroup 6 0x560ea84bd0029003e22985cf0852140c240847d057a211408283db0e360cec029840080070014001834300061a1400c800f0d16131424486830cfa05ac430862d03e5008e08b80e908b214bc0464019801e1a0c00c800305a6008c041844f0cf608cc2d8827d022e09d4012c11306f21122011c6830d161314244816b03e6119415485b90cf611dc1e88683098a07cc3d487ab0b6219e4225856101e100461698219013e112c011861a801f001400183430022003c00c868b0af2055c33e84c510ca0f44244816b004a20a415184050bbe0242012c4c50912065c43281f3005a0a1c31480bd0b61003e3458019004a004400180bf03121314244816b032e21941e880bf0412173c2bc846d0cfe1a0418e841d098e1ddc06d853b025217e40f980dd0c8a02d400783d30f620d1c380830b07c20f6c01580270cf204dc062402784a2036405c82ee804b07ec001877108da006426285ad0dc6106c0d685ae8033000c3424015886a01bc34e83968027173c1cb85970b320f6c06b40118052000c1c083430d160f2c342866b07a21b9c00c867b002a1a0421480110026114c06540138d16141c01280f90025009621480790c2e158401a40118852000c34280110f4e038200ac67b0d16065c283866b0dce005433e815302aa02d414384050f6216c414b844b004a02340d5802a802b19ec0cb85790cd611b42e7802f003a19fc00a831d083a19e406d804300c2199200cc68b00060f2c1c08685032e141c33586e707a20d0c01484f904be068433c8033002219f417382650536075c20280cc802310a403c83970cd611b400182d30b9e006427a801d0cfe042410b8665002202d43d88027005500662e780188067097c00186850cd60e0434586e707a20f2c1a1846d0d0200cc33e82e905ce0a6c42d880c806719ac0d08679032e141c2bc846d005e007433f831d083a036c229806101e61992017c5cf08a62112014c1fb00061a2c34286870cd6013c33a85b9042a04c409682fd099216bc37285bb04c2051a00cc699097a0f8c0e68698801710d427483e30032002c11681b30b3e05b42fa4003800a000a010c11f0a5e1ec4146845b0202012a00bc40f082211f415e8481066a0f84082831508461002005c5cf09d200641f1880b0459000e253868b000619e401c8157002e15e4290875b089616bc00582d3053e01ac17385bb0a76110422280f106e60dec054807d01421434015400b8eb614842d780c10f7213540108133089a1eac01e800b034618dc3c440178072055c001868b0d12005c0a6802909b619fc01780330ed200da019c4eb08da114c1f18435023616b433e8405106e22542dd880d0cf614ec1bf83570882111403f80a90f0605a2017c51303f61c2c01b85550a120dcc3df84eb08a60f8c0f28593040a00d40cd802a805319f43448679080a20dc2dd87030a7600fc2d6810f112a112c33d84450152010420d8121093d005e34484eb02ae19e4104801709b600bc2d686890cfe00cc33282d3094e112c023868301a6113422785af0f5600a427c870b0d0203bc3c0874501860ebc31f40298d0e200401485590c6a17b40d1819900ce128a014c6c909fa06643d4401785a61a2433c84a7005e16b42d7844b018200a4341844d0f5600f40ca81a3101e0b3424f867b0d0e16942aa810d0eb2005c01583a50152111c14b8505060500a62d7827d0b5a1a24253846d0b9e01942d2880109161f9c3ac8555021a0e94014802b052e1e8a023c07b02f201ba01ec5ef0f52186410882a50e0e1d64087813a8073000c33c868b0cd6137401c85210eb616bc060803d106e1dac317846f098500f63ad866b0a4216bc060868b0f721374010846d089a1f6c3d5801f0bfa1ea431c81a300be1e22010c0c10a4201942d2848b091e1f9c005860b0c02180c30984510042060414482a5007a0a4a01cc66b09ba000c33c868b0d1200e433e814d106e04ac2dd8703080a14ec01f85ad0b5e225422582e7088a02a4020841b00ca17bc0ae8047037a03c2020c8010f62028201fc53b094e144c0fd85190a5617b432a8551037a1d64444803f08b603c201cc6890cd6137400186790d16129c169802f0b5a16bc225827d018200e400f86830cf611343d587a90346037c0ad8687074a155414b80170f6202a43ae8446807316bc13e84dd0b5a1a24253846d0b9e01942d2880109161f9c3ac8555074a0a5c152867b002e176c3da87b1030600d408282f2805f1a2433c84a70a2607ec28c8555002e19ec44482a50fce02b2008c427002200e2001c68b000614843ad844b0b5e09f4017803105ce038c343812f04e6062c07840318a4216bc26a88390cf60a9c018809d0fb604942de4031907219ec153828105a6055c06085210986160402d808b0cfd00be001875b0a4216bc06084d50d1619ac017867d09b220dc3b580c90a8617b4261846f044100be34580030eb614842d780c104fa112c2bc82d3005e174400f868311261134158861104e61ea407180af015202dc0ca8687023200ac08580170f2a00341cf8030805f19ac3ad85210b5e030426a857908da010433f84f700ae008440a8543005d015e3ad80c10a4213540ce84c3071a023c3d284a502b214ec3ce83488083135429085af0eb611b4032848d091e168c06081c30d021bec0978041004200ba020c6fb08da) (ReplayFast.packedGroup 4 0x44137800c801f003c00f800300020abc073400f800e1a2c0058003000220e4093867b0d0e19642d687130d061a2422687db01f607da005c0050686001e001800b000201b4003400b801e001c001800100aa19ac12780030002001c00780550b9e08f40838049001610dc022801d013203f402885f5006a00ac1ed8207081a121c067813e801f000c00480050006001c00081eb01ce08f400f867b010e0fdc2a9814f00d20ccc05185e700420dd403a86df0cbd001e0028003047a006400b80710b9e00040738209022a003c34086650d161a141e581c702d6141c13d801508d2114c0aa8845016a02cc3d886cb002602ec0b28006802b107c23680030af21e5c34380150cfe0c7406d80850ef1005e00180250cfa092c3e980810d16003c3408685003211b400082190af2071c00b867f063a107406d801b08ce141c0fa4017886e008c277809508be005a012c0190b9e114c15e401b883a036c026400f8032000c00780ab00010066001800905a6000410c868b0796071c341868502d621ac012867b00360064343402581060aa40f9402387c6087a00dc82d0f2e026c333401787c613bc01d827f0129001e104825101b2058c00d823905de045400382c6801f003c2e7842908a6070c00b400d85621844139800d0881006601181170049)) (q (ReplayFast.packedGroup 3 0xc11e800100121f4c03881b10d021bec05881530bc6190c229885701a219ec343854701e10036002868b00060004007800d01ce10dc00386890cd6138c083800b000208f423685210022007427b80fd012e04e43ad844b0b5e09f4032882310020744392401181ce002c006823d0002114c03b83d700c5003e00580070d1200c43ad400d800a1a2c0078003000203bc00680e701ea002a006c00f01de001c3448683000608f434582d30102003433f8755014a16f4226844f01da03543ea8529037d0036007868101de1a0c00180010c82001c345800b05a606943a285bd0186112c29d8723052e016c00f88930a6a) (ReplayFast.packedGroup 0 0x58007001a001433e86890d16)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2312359 : (runProg 6 (evenMask 217) (s2312359,get4 s2312359 0) p2312359).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1.H3 := by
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
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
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
  have Z298 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z311 := (m.upC 6 1 [14, 22] (by decide))
  have Z312 := (m.upC 6 1 [14, 38] (by decide))
  have Z313 := (m.upC 6 1 [22, 38] (by decide))
  have Z314 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z368 := (m.sepC 8 (by decide))
  have Z370 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z377 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z383 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z446 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z448 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z451 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z454 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z460 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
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
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z532 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z535 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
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
  have Z633 := (m.sepC 13 (by decide))
  have Z641 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z642 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z647 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z648 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z650 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z653 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z661 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z664 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z667 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z668 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z670 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z676 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z679 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z682 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z686 := (m.sepC 14 (by decide))
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z695 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z697 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z703 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z704 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z706 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z714 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z720 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z723 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z726 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z729 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z735 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z739 := (m.sepC 15 (by decide))
  have Z745 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z763 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z768 := (m.upC 15 1 [14, 13, 31] (by decide))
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
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z849 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z866 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z872 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z895 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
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
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z963 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z983 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z987 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z995 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z996 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1034 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1037 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1039 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1043 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1045 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1048 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1051 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1053 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1056 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1065 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1071 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1073 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1074 := (m.upC 21 0 [17, 29, 5] (by decide))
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
  have Z1122 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1126 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1127 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1129 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1130 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1139 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1142 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1144 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1146 := (m.upC 22 1 [23, 6, 54] (by decide))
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
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1189 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1190 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1194 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1198 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1204 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1207 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1214 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1229 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1231 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1232 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1235 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1327 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1328 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1333 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1336 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1373 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1374 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
  have Z1380 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1381 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1382 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1384 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1385 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1392 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1393 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1394 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1395 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1406 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1407 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1409 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1418 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1424 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1462 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1468 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1476 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1477 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1478 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1479 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1480 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1481 := (m.sepC 29 (by decide))
  have Z1485 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1490 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1491 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1496 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1497 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1502 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1509 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1510 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1529 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1530 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1532 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1533 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1535 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1540 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1541 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1543 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1544 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1552 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1555 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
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
  have Z1587 := (m.sepC 31 (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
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
  have Z1649 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1655 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1721 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1730 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1748 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1749 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1772 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1773 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1774 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1775 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1822 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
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
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1920 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1921 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1925 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1947 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1952 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1976 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1977 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1978 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1994 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2003 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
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
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2078 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2155 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2159 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2162 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2496 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2502 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2506 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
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
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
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
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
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
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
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
  have Z3907 := (m.pairC 1 0 25 0 (by decide))
  have Z3908 := (m.pairC 1 1 25 0 (by decide))
  have Z3947 := (m.pairC 2 0 25 0 (by decide))
  have Z3948 := (m.pairC 2 1 25 0 (by decide))
  have Z3983 := (m.pairC 7 0 25 0 (by decide))
  have Z3984 := (m.pairC 7 1 25 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4024 := (m.pairC 11 0 47 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4035 := (m.pairC 19 0 31 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4040 := (m.pairC 19 0 47 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4048 := (m.pairC 25 0 26 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4050 := (m.pairC 25 0 31 0 (by decide))
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
  have Z4053 := (m.pairC 25 0 42 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4055 := (m.pairC 25 0 47 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4072 := (m.pairC 26 0 52 0 (by decide))
  have Z4073 := (m.pairC 26 0 55 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4096 := (m.pairC 31 0 50 0 (by decide))
  have Z4097 := (m.pairC 31 0 52 0 (by decide))
  have Z4098 := (m.pairC 31 0 55 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4141 := (m.pairC 47 0 50 0 (by decide))
  have Z4142 := (m.pairC 47 0 52 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  intro h26 h45 h50 h58 h59 h61 h64 h106 h111 h122 h188
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u45 := negOk (f:=f) (i:=45) (fun eq => h45 ((cell (p:=z) (x:=44) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u42 := (R u106 Z2117 106)
  have u114 := (R u50 Z2541 50)
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u122 (R u121 Z2930 121) 122)
  have u125 := (R u122 (R u121 Z2931 121) 122)
  have u113 := (R u122 (R u121 Z2932 121) 122)
  have u105 := (R u122 (R u121 Z2933 121) 122)
  have u89 := (R u122 (R u121 Z2934 121) 122)
  have u124 := (R u122 (R u121 (R u106 Z2975 106) 121) 122)
  have u126 := (R u122 (R u121 (R u106 Z2978 106) 121) 122)
  have u90 := (R u122 (R u121 (R u106 Z2982 106) 121) 122)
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
  have u2 := (R (R Z3907 u26 26) u90 90)
  have u66 := (R (R Z3908 u26 26) u90 90)
  have u3 := (R (R Z3947 u26 26) u90 90)
  have u67 := (R (R Z3948 u26 26) u90 90)
  have u8 := (R (R Z3983 u26 26) u90 90)
  have u72 := (R (R Z3984 u26 26) u90 90)
  have u109 := (R (R (R Z4054 u26 26) u45 45) u90 90)
  have u60 := (R (R (R Z4060 u26 26) u90 90) u124 124)
  have u62 := (R (R (R Z4061 u26 26) u90 90) u126 126)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u140 := (R Z3437 u213 213)
  have u148 := (R Z3512 u211 211)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u171 := (R Z3716 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2312359 := ⟨⟨⟨⟨⟨(R u1 Z15 1),Z1198,(R u106 (R Z2165 u105 105) 106),Z3388⟩,⟨Z527,(R u62 Z1490 62),(R Z2484 u111 111),(R (R Z4053 u26 26) u90 90)⟩,⟨Z777,(R u65 Z1670 65),(R (R Z2725 u61 61) u181 181),Z777⟩,⟨(R Z1027 u5 5),(R u6 Z1909 6),(R (R Z2885 u64 64) u184 184),(R Z1027 u5 5)⟩⟩,⟨⟨(R u6 Z263 6),Z1336,(R u60 Z2240 60),Z3521⟩,⟨Z609,Z1543,(R (R (R u50 Z2565 50) u58 58) u178 178),Z4097⟩,⟨(R (R Z866 u2 2) u26 26),Z1763,(R u62 (R u50 Z2764 50) 62),(R (R Z866 u2 2) u26 26)⟩,⟨(R u6 Z1073 6),(R u70 Z1951 70),Z2911,(R u6 Z1073 6)⟩⟩,⟨⟨(R u65 Z396 65),Z1381,(R (R (R u109 (R Z2323 u105 105) 109) u111 111) u125 125),Z3668⟩,⟨(R u6 Z653 6),Z1570,Z2647,(R u6 Z653 6)⟩,⟨Z926,Z1799,Z2811,Z926⟩,⟨(R u7 Z1118 7),Z2011,(R (R Z3259 u123 123) u125 125),(R u7 Z1118 7)⟩⟩,⟨⟨Z490,Z1430,Z2388,Z3866⟩,⟨(R u71 Z714 71),Z1623,(R u60 Z2664 60),(R u71 Z714 71)⟩,⟨(R Z977 u148 148),Z1849,Z2839,(R Z977 u148 148)⟩,⟨Z1158,Z2051,Z3321,Z1158⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z1207,(R (R Z2193 u59 59) u171 171),Z3441⟩,⟨(R Z552 u140 140),(R Z1502 u26 26),(R u57 (R u50 Z2490 50) 57),(R (R Z4059 u26 26) u90 90)⟩,⟨(R Z786 u72 72),Z1693,(R (R Z2747 u113 113) u125 125),(R Z786 u72 72)⟩,⟨Z1043,(R u6 Z1920 6),Z2893,Z1043⟩⟩,⟨⟨(R u70 Z279 70),(R (R Z1346 u59 59) u155 155),(R u106 Z2250 106),Z3550⟩,⟨(R u109 Z616 109),Z1550,Z2613,Z4109⟩,⟨Z898,Z1774,(R u62 Z2768 62),Z898⟩,⟨(R u70 Z1089 70),(R u7 Z1968 7),(R (R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61) u185 185),(R u70 Z1089 70)⟩⟩,⟨⟨(R (R (R Z446 u2 2) u26 26) u42 42),Z1392,(R (R (R u109 (R Z2328 u105 105) 109) u111 111) u125 125),Z3696⟩,⟨(R u70 Z668 70),Z1575,(R u50 Z2651 50),(R u70 Z668 70)⟩,⟨Z933,(R Z1822 u164 164),Z2820,Z933⟩,⟨(R u7 Z1127 7),Z2023,Z3298,(R u7 Z1127 7)⟩⟩,⟨⟨Z503,(R (R Z1453 u61 61) u157 157),Z2401,Z4024⟩,⟨(R u71 Z729 71),Z1632,Z2679,(R u71 Z729 71)⟩,⟨Z984,(R (R Z1874 u5 5) u45 45),Z2844,Z984⟩,⟨Z1172,(R Z2061 u72 72),Z3351,Z1172⟩⟩⟩,⟨⟨⟨Z161,(R u57 Z1229 57),(R (R (R Z2219 u105 105) u111 111) u123 123),Z3472⟩,⟨Z574,(R (R Z1530 u90 90) u126 126),(R u57 Z2499 57),Z4078⟩,⟨(R u1 Z798 1),(R u106 Z1721 106),(R (R Z2752 u113 113) u125 125),(R u1 Z798 1)⟩,⟨(R Z1053 u69 69),(R u70 Z1935 70),Z2900,(R Z1053 u69 69)⟩⟩,⟨⟨(R u71 Z312 71),Z1365,Z2256,Z3611⟩,⟨(R u109 Z625 109),Z1561,(R (R Z2619 u59 59) u179 179),Z4141⟩,⟨Z905,Z1780,Z2783,Z905⟩,⟨(R u70 Z1097 70),(R u7 Z1978 7),(R (R (R u62 (R (R Z3181 u58 58) u61 61) 62) u64 64) u190 190),(R u70 Z1097 70)⟩⟩,⟨⟨(R u106 Z460 106),Z1406,(R (R Z2351 u42 42) u45 45),Z3754⟩,⟨Z682,Z1581,(R u60 Z2656 60),Z682⟩,⟨Z942,Z1828,Z2829,Z942⟩,⟨(R u71 Z1142 71),(R Z2034 u8 8),(R (R Z3311 u124 124) u126 126),(R u71 Z1142 71)⟩⟩,⟨⟨Z510,Z1468,(R (R Z2456 u64 64) u176 176),Z4036⟩,⟨Z755,Z1636,(R (R Z2694 u114 114) u124 124),Z755⟩,⟨Z996,Z1884,Z2849,Z996⟩,⟨Z1181,(R (R Z2086 u42 42) u45 45),Z3375,Z1181⟩⟩⟩,⟨⟨⟨(R (R (R Z188 u66 66) u67 67) u72 72),Z1322,Z2228,Z3500⟩,⟨Z579,Z1535,(R u50 Z2551 50),Z4085⟩,⟨(R (R Z840 u89 89) u113 113),Z1748,(R u62 (R u50 Z2758 50) 62),(R (R Z840 u89 89) u113 113)⟩,⟨(R u6 Z1065 6),(R u70 Z1944 70),Z2907,(R u6 Z1065 6)⟩⟩,⟨⟨(R u1 Z370 1),(R Z1373 u123 123),(R u106 Z2264 106),Z3635⟩,⟨(R u6 Z642 6),Z1565,(R Z2643 u113 113),Z4158⟩,⟨(R Z919 u3 3),(R Z1794 u67 67),(R (R Z2805 u114 114) u126 126),(R Z919 u3 3)⟩,⟨(R u70 Z1103 70),(R u71 Z1997 71),(R (R (R (R Z3232 u59 59) u61 61) u64 64) u191 191),(R u70 Z1103 70)⟩⟩,⟨⟨Z478,(R (R Z1423 u90 90) u124 124),(R u109 (R u106 Z2360 106) 109),Z3823⟩,⟨(R u7 Z697 7),(R (R Z1612 u64 64) u160 160),(R u50 Z2660 50),(R u7 Z697 7)⟩,⟨Z963,Z1841,Z2835,Z963⟩,⟨(R u71 Z1152 71),Z2043,Z3317,(R u71 Z1152 71)⟩⟩,⟨⟨Z519,(R (R Z1479 u89 89) u125 125),(R (R Z2461 u64 64) u176 176),(R (R Z4048 u26 26) u90 90)⟩,⟨Z768,(R u1 Z1644 1),Z2700,Z768⟩,⟨Z1002,(R u109 Z1892 109),Z2859,Z1002⟩,⟨(R Z1189 u8 8),(R u122 (R u106 Z2160 106) 122),Z3382,(R Z1189 u8 8)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z1200,Z2170,Z3390⟩,⟨Z532,(R u62 Z1491 62),(R Z2485 u111 111),(R (R Z4055 u26 26) u90 90)⟩,⟨Z778,(R u65 Z1673 65),Z2729,Z778⟩,⟨Z1034,(R u6 Z1912 6),Z2887,Z1034⟩⟩,⟨⟨(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),Z1339,Z2241,Z3524⟩,⟨(R u109 Z610 109),Z1544,(R (R (R u50 Z2566 50) u58 58) u178 178),Z4098⟩,⟨Z872,(R Z1768 u3 3),(R u50 Z2765 50),Z872⟩,⟨(R u6 Z1074 6),Z1952,(R u57 Z2926 57),(R u6 Z1074 6)⟩⟩,⟨⟨(R u65 Z399 65),(R u60 Z1382 60),(R (R u109 (R Z2324 u105 105) 109) u111 111),Z3670⟩,⟨(R u70 Z661 70),Z1571,(R u50 Z2648 50),(R u70 Z661 70)⟩,⟨Z928,Z1800,Z2814,Z928⟩,⟨(R u7 Z1120 7),Z2016,(R (R (R Z3260 u111 111) u123 123) u125 125),(R u7 Z1120 7)⟩⟩,⟨⟨Z493,(R (R Z1450 u61 61) u157 157),Z2390,Z3868⟩,⟨(R u71 Z720 71),Z1626,(R u60 Z2665 60),(R u71 Z720 71)⟩,⟨Z979,Z1850,Z2840,Z979⟩,⟨Z1163,Z2054,Z3324,Z1163⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z1212 u72 72),(R (R Z2194 u59 59) u171 171),Z3443⟩,⟨(R Z553 u140 140),Z1509,(R u57 (R u50 Z2493 50) 57),(R (R Z4062 u26 26) u90 90)⟩,⟨(R Z787 u72 72),(R u50 Z1696 50),(R (R Z2748 u113 113) u125 125),(R Z787 u72 72)⟩,⟨Z1045,(R u6 Z1921 6),Z2894,Z1045⟩⟩,⟨⟨(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),(R (R Z1347 u59 59) u155 155),(R u106 Z2251 106),Z3599⟩,⟨Z618,Z1552,(R (R Z2615 u59 59) u179 179),Z4124⟩,⟨Z900,Z1775,(R u62 (R u50 Z2770 50) 62),Z900⟩,⟨(R u70 Z1091 70),(R u7 Z1973 7),(R u62 Z3178 62),(R u70 Z1091 70)⟩⟩,⟨⟨Z448,(R u60 Z1393 60),Z2329,Z3701⟩,⟨(R u70 Z670 70),Z1576,(R u60 Z2652 60),(R u70 Z670 70)⟩,⟨Z935,(R Z1823 u164 164),Z2821,Z935⟩,⟨(R u7 Z1129 7),Z2025,Z3299,(R u7 Z1129 7)⟩⟩,⟨⟨Z504,(R (R Z1454 u61 61) u157 157),(R Z2404 u45 45),(R (R Z4032 u26 26) u90 90)⟩,⟨(R Z735 u111 111),Z1633,Z2680,(R Z735 u111 111)⟩,⟨Z986,(R u109 Z1880 109),Z2845,Z986⟩,⟨Z1174,(R Z2063 u72 72),Z3353,Z1174⟩⟩⟩,⟨⟨⟨(R (R (R Z162 u2 2) u3 3) u8 8),(R u57 Z1231 57),(R (R Z2221 u111 111) u123 123),Z3489⟩,⟨Z575,(R (R Z1532 u90 90) u126 126),(R u57 Z2502 57),Z4080⟩,⟨(R u1 Z804 1),(R u106 Z1730 106),Z2753,(R u1 Z804 1)⟩,⟨(R Z1056 u69 69),(R u70 Z1938 70),Z2902,(R Z1056 u69 69)⟩⟩,⟨⟨(R u71 Z313 71),(R (R Z1370 u89 89) u123 123),Z2258,Z3613⟩,⟨(R Z627 u69 69),Z1562,Z2626,Z4142⟩,⟨Z907,Z1784,(R (R Z2800 u114 114) u126 126),Z907⟩,⟨(R u70 Z1099 70),(R u71 Z1988 71),(R (R (R u62 (R Z3184 u58 58) 62) u64 64) u190 190),(R u70 Z1099 70)⟩⟩,⟨⟨(R (R Z468 u66 66) u90 90),Z1407,(R u109 (R u106 Z2356 106) 109),Z3756⟩,⟨Z686,Z1587,Z2657,Z686⟩,⟨(R Z945 u67 67),Z1837,Z2831,(R Z945 u67 67)⟩,⟨(R u71 Z1144 71),(R Z2035 u8 8),(R (R Z3312 u124 124) u126 126),(R u71 Z1144 71)⟩⟩,⟨⟨Z512,(R (R Z1476 u89 89) u125 125),(R (R Z2458 u64 64) u176 176),Z4040⟩,⟨Z758,Z1637,(R (R Z2695 u114 114) u124 124),Z758⟩,⟨Z998,(R u109 Z1886 109),Z2850,Z998⟩,⟨(R Z1184 u8 8),(R u122 (R u106 Z2155 106) 122),Z3376,(R Z1184 u8 8)⟩⟩⟩,⟨⟨⟨(R (R (R Z189 u66 66) u67 67) u72 72),Z1327,(R u60 Z2229 60),Z3501⟩,⟨Z580,Z1538,(R u50 Z2560 50),Z4086⟩,⟨Z845,Z1749,(R u50 Z2760 50),Z845⟩,⟨(R u6 Z1067 6),(R u70 Z1947 70),Z2908,(R u6 Z1067 6)⟩⟩,⟨⟨(R u1 Z377 1),(R (R Z1374 u89 89) u123 123),Z2267,Z3645⟩,⟨(R u6 Z647 6),Z1566,(R (R Z2644 u113 113) u123 123),(R u6 Z647 6)⟩,⟨(R Z921 u3 3),(R Z1795 u67 67),Z2806,(R Z921 u3 3)⟩,⟨Z1105,(R u71 Z2000 71),(R (R (R (R Z3233 u59 59) u61 61) u64 64) u191 191),Z1105⟩⟩,⟨⟨Z480,(R (R Z1424 u90 90) u124 124),(R u109 (R u106 Z2362 106) 109),Z3824⟩,⟨(R u7 Z703 7),(R (R Z1613 u64 64) u160 160),(R u60 (R u50 Z2661 50) 60),(R u7 Z703 7)⟩,⟨(R Z973 u148 148),Z1846,Z2836,(R Z973 u148 148)⟩,⟨(R u71 Z1153 71),Z2045,Z3318,(R u71 Z1153 71)⟩⟩,⟨⟨(R Z521 u67 67),(R (R Z1480 u89 89) u125 125),Z2475,(R (R Z4049 u26 26) u90 90)⟩,⟨Z771,(R u1 Z1647 1),(R (R Z2721 u61 61) u181 181),Z771⟩,⟨Z1003,(R u109 Z1895 109),(R (R Z2880 u64 64) u184 184),Z1003⟩,⟨Z1190,(R u106 Z2161 106),Z3384,Z1190⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),Z1202,Z2181,Z3415⟩,⟨Z535,(R u62 Z1496 62),(R Z2486 u111 111),(R (R Z4057 u26 26) u90 90)⟩,⟨Z781,(R u65 Z1679 65),Z2736,Z781⟩,⟨Z1037,(R u6 Z1914 6),Z2890,Z1037⟩⟩,⟨⟨(R u70 Z277 70),(R (R Z1344 u59 59) u155 155),(R u60 Z2242 60),Z3545⟩,⟨Z612,Z1547,(R (R (R u50 Z2567 50) u58 58) u178 178),Z4107⟩,⟨(R (R (R Z895 u66 66) u90 90) u114 114),(R Z1772 u3 3),(R u50 Z2766 50),(R (R (R Z895 u66 66) u90 90) u114 114)⟩,⟨(R u6 Z1077 6),Z1958,(R u57 Z2927 57),(R u6 Z1077 6)⟩⟩,⟨⟨(R u65 Z405 65),(R u60 Z1384 60),(R (R (R u109 (R Z2325 u105 105) 109) u111 111) u125 125),Z3689⟩,⟨(R u70 Z664 70),Z1572,(R u60 (R u50 Z2649 50) 60),(R u70 Z664 70)⟩,⟨Z929,Z1812,Z2815,Z929⟩,⟨(R u7 Z1122 7),Z2019,(R (R Z3262 u111 111) u123 123),(R u7 Z1122 7)⟩⟩,⟨⟨(R Z495 u3 3),(R (R Z1451 u61 61) u157 157),Z2392,(R (R Z4016 u26 26) u90 90)⟩,⟨(R u71 Z723 71),Z1628,Z2666,(R u71 Z723 71)⟩,⟨Z981,Z1851,Z2841,Z981⟩,⟨Z1168,(R Z2059 u72 72),Z3325,Z1168⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),(R Z1213 u72 72),(R (R Z2195 u59 59) u171 171),Z3469⟩,⟨Z564,Z1510,(R u57 (R u50 Z2496 50) 57),Z4072⟩,⟨(R Z789 u72 72),(R u50 Z1705 50),(R Z2750 u125 125),(R Z789 u72 72)⟩,⟨Z1048,(R u6 Z1923 6),Z2896,Z1048⟩⟩,⟨⟨(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),(R (R Z1348 u59 59) u155 155),(R u106 Z2253 106),Z3602⟩,⟨(R u109 Z619 109),Z1553,(R (R Z2616 u59 59) u179 179),Z4127⟩,⟨Z902,Z1777,(R u62 (R u50 Z2771 50) 62),Z902⟩,⟨(R u70 Z1093 70),(R u7 Z1976 7),(R (R (R u62 (R (R Z3179 u58 58) u61 61) 62) u64 64) u190 190),(R u70 Z1093 70)⟩⟩,⟨⟨(R u106 Z451 106),(R u60 Z1394 60),(R u62 Z2343 62),Z3743⟩,⟨(R u70 Z676 70),Z1578,Z2653,(R u70 Z676 70)⟩,⟨Z937,(R Z1824 u164 164),Z2823,Z937⟩,⟨(R u7 Z1130 7),Z2028,Z3300,(R u7 Z1130 7)⟩⟩,⟨⟨Z506,Z1457,Z2435,Z4034⟩,⟨Z739,Z1634,Z2683,Z739⟩,⟨Z987,Z1881,Z2846,Z987⟩,⟨Z1176,(R u57 Z2078 57),Z3372,Z1176⟩⟩⟩,⟨⟨⟨(R (R (R Z163 u2 2) u3 3) u8 8),(R u57 Z1232 57),(R (R (R Z2222 u105 105) u111 111) u123 123),Z3491⟩,⟨Z577,(R (R Z1533 u90 90) u126 126),(R u57 Z2503 57),Z4082⟩,⟨(R u65 Z821 65),(R (R Z1742 u66 66) u114 114),(R u50 Z2754 50),(R u65 Z821 65)⟩,⟨Z1057,(R u70 Z1940 70),Z2903,Z1057⟩⟩,⟨⟨(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),(R (R Z1371 u89 89) u123 123),(R u106 Z2260 106),Z3632⟩,⟨Z633,Z1563,(R (R Z2641 u113 113) u123 123),Z4153⟩,⟨Z913,Z1786,(R (R Z2801 u114 114) u126 126),Z913⟩,⟨(R u70 Z1100 70),(R u71 Z1991 71),Z3211,(R u70 Z1100 70)⟩⟩,⟨⟨Z474,Z1409,(R u109 Z2357 109),Z3818⟩,⟨(R u7 Z694 7),(R (R Z1609 u64 64) u160 160),(R u60 (R u50 Z2658 50) 60),(R u7 Z694 7)⟩,⟨(R Z950 u67 67),Z1838,Z2833,(R Z950 u67 67)⟩,⟨(R u71 Z1146 71),Z2038,(R (R Z3313 u124 124) u126 126),(R u71 Z1146 71)⟩⟩,⟨⟨Z513,(R (R Z1477 u89 89) u125 125),(R (R Z2459 u64 64) u176 176),Z4042⟩,⟨(R Z760 u8 8),Z1638,(R (R Z2697 u114 114) u124 124),(R Z760 u8 8)⟩,⟨Z999,(R u109 Z1889 109),Z2855,Z999⟩,⟨(R Z1186 u8 8),(R u122 (R u106 Z2157 106) 122),Z3378,(R Z1186 u8 8)⟩⟩⟩,⟨⟨⟨(R (R (R Z190 u66 66) u67 67) u72 72),Z1328,(R u60 Z2231 60),Z3517⟩,⟨(R (R Z602 u5 5) u45 45),Z1540,(R (R (R u50 Z2562 50) u58 58) u178 178),Z4089⟩,⟨(R u50 Z849 50),Z1754,(R u62 Z2761 62),(R u50 Z849 50)⟩,⟨(R u6 Z1069 6),(R u70 Z1949 70),Z2909,(R u6 Z1069 6)⟩⟩,⟨⟨(R u1 Z379 1),Z1375,(R Z2274 u124 124),Z3651⟩,⟨(R u6 Z648 6),Z1567,(R Z2645 u123 123),(R u6 Z648 6)⟩,⟨(R Z924 u3 3),(R Z1796 u67 67),Z2807,(R Z924 u3 3)⟩,⟨Z1110,(R u71 Z2003 71),(R (R (R (R Z3234 u59 59) u61 61) u64 64) u191 191),Z1110⟩⟩,⟨⟨Z481,(R (R Z1427 u90 90) u124 124),(R u106 Z2366 106),Z3825⟩,⟨(R u7 Z704 7),Z1620,(R u60 (R u50 Z2662 50) 60),(R u7 Z704 7)⟩,⟨(R Z975 u148 148),Z1847,Z2837,(R Z975 u148 148)⟩,⟨(R u71 Z1155 71),Z2048,Z3319,(R u71 Z1155 71)⟩⟩,⟨⟨(R Z522 u67 67),Z1481,(R Z2482 u111 111),(R (R Z4050 u26 26) u90 90)⟩,⟨Z772,(R u1 Z1649 1),(R (R Z2722 u61 61) u181 181),Z772⟩,⟨Z1004,(R Z1901 u69 69),(R (R Z2881 u64 64) u184 184),Z1004⟩,⟨Z1194,(R u122 (R u106 Z2162 106) 122),Z3385,Z1194⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z1204,(R (R Z2191 u59 59) u171 171),Z3425⟩,⟨(R Z551 u140 140),(R u62 Z1497 62),Z2487,(R (R Z4058 u26 26) u90 90)⟩,⟨Z784,(R (R Z1687 u105 105) u113 113),Z2742,Z784⟩,⟨Z1039,(R u6 Z1918 6),Z2891,Z1039⟩⟩,⟨⟨(R u70 Z278 70),(R (R Z1345 u59 59) u155 155),(R u60 Z2243 60),Z3546⟩,⟨(R u109 Z613 109),Z1549,Z2594,Z4108⟩,⟨(R (R (R Z896 u66 66) u90 90) u114 114),Z1773,(R u62 Z2767 62),(R (R (R Z896 u66 66) u90 90) u114 114)⟩,⟨(R u70 Z1086 70),(R u7 Z1967 7),(R u57 Z2928 57),(R u70 Z1086 70)⟩⟩,⟨⟨(R (R Z417 u89 89) u105 105),(R u60 Z1385 60),(R (R u109 (R Z2327 u105 105) 109) u125 125),Z3690⟩,⟨(R u70 Z667 70),Z1573,(R u50 Z2650 50),(R u70 Z667 70)⟩,⟨Z931,(R Z1820 u164 164),Z2817,Z931⟩,⟨(R u7 Z1126 7),Z2022,(R (R (R Z3263 u111 111) u123 123) u125 125),(R u7 Z1126 7)⟩⟩,⟨⟨Z501,(R (R Z1452 u61 61) u157 157),Z2399,Z4022⟩,⟨(R u71 Z726 71),Z1629,(R u60 Z2667 60),(R u71 Z726 71)⟩,⟨Z983,Z1852,Z2843,Z983⟩,⟨Z1170,(R Z2060 u72 72),Z3328,Z1170⟩⟩⟩,⟨⟨⟨Z141,(R Z1214 u72 72),(R (R (R Z2217 u105 105) u111 111) u123 123),Z3470⟩,⟨Z567,(R (R Z1529 u90 90) u126 126),(R u57 (R u50 Z2497 50) 57),Z4073⟩,⟨(R u1 Z795 1),(R (R Z1715 u2 2) u42 42),(R (R Z2751 u113 113) u125 125),(R u1 Z795 1)⟩,⟨(R Z1051 u69 69),(R u6 Z1925 6),Z2897,(R Z1051 u69 69)⟩⟩,⟨⟨(R u71 Z311 71),Z1354,Z2254,Z3610⟩,⟨(R u109 Z622 109),Z1555,(R (R Z2618 u59 59) u179 179),Z4128⟩,⟨Z903,Z1778,Z2782,Z903⟩,⟨(R u70 Z1095 70),(R u7 Z1977 7),(R (R (R u62 (R (R Z3180 u58 58) u61 61) 62) u64 64) u190 190),(R u70 Z1095 70)⟩⟩,⟨⟨(R u106 Z454 106),(R u60 Z1395 60),(R u62 Z2345 62),Z3746⟩,⟨(R u70 Z679 70),Z1579,(R u60 Z2655 60),(R u70 Z679 70)⟩,⟨Z939,(R Z1825 u164 164),Z2824,Z939⟩,⟨(R u71 Z1139 71),(R Z2033 u8 8),Z3310,(R u71 Z1139 71)⟩⟩,⟨⟨Z507,Z1462,Z2437,Z4035⟩,⟨Z745,Z1635,Z2692,Z745⟩,⟨Z995,(R u109 Z1883 109),Z2847,Z995⟩,⟨Z1178,(R u57 Z2080 57),Z3373,Z1178⟩⟩⟩,⟨⟨⟨Z187,(R u57 Z1235 57),Z2223,Z3495⟩,⟨Z578,Z1534,(R u57 Z2506 57),Z4084⟩,⟨(R u65 Z824 65),Z1746,(R u62 Z2755 62),(R u65 Z824 65)⟩,⟨(R u6 Z1063 6),(R u70 Z1941 70),Z2906,(R u6 Z1063 6)⟩⟩,⟨⟨Z368,(R (R Z1372 u89 89) u123 123),(R u106 Z2262 106),Z3633⟩,⟨(R u6 Z641 6),Z1564,(R (R Z2642 u113 113) u123 123),Z4154⟩,⟨Z916,Z1789,(R (R Z2804 u114 114) u126 126),Z916⟩,⟨(R u70 Z1102 70),(R u71 Z1994 71),Z3231,(R u70 Z1102 70)⟩⟩,⟨⟨Z477,Z1418,(R u109 Z2359 109),Z3820⟩,⟨(R u7 Z695 7),(R (R Z1610 u64 64) u160 160),(R u50 Z2659 50),(R u7 Z695 7)⟩,⟨Z951,Z1839,Z2834,Z951⟩,⟨(R u71 Z1150 71),Z2042,(R (R Z3316 u124 124) u126 126),(R u71 Z1150 71)⟩⟩,⟨⟨Z516,(R Z1478 u125 125),(R (R Z2460 u64 64) u176 176),Z4044⟩,⟨(R Z763 u8 8),Z1639,(R (R Z2699 u114 114) u124 124),(R Z763 u8 8)⟩,⟨Z1001,Z1890,Z2857,Z1001⟩,⟨(R Z1187 u8 8),(R u122 (R u106 Z2159 106) 122),Z3380,(R Z1187 u8 8)⟩⟩⟩,⟨⟨⟨(R u6 Z261 6),Z1333,(R u60 Z2233 60),Z3519⟩,⟨Z607,Z1541,(R (R (R u50 Z2563 50) u58 58) u178 178),Z4096⟩,⟨(R u50 Z858 50),Z1760,(R u62 Z2762 62),(R u50 Z858 50)⟩,⟨(R u6 Z1071 6),(R u70 Z1950 70),Z2910,(R u6 Z1071 6)⟩⟩,⟨⟨(R u1 Z383 1),Z1380,(R u109 Z2311 109),Z3661⟩,⟨(R u6 Z650 6),Z1569,(R (R Z2646 u113 113) u123 123),(R u6 Z650 6)⟩,⟨Z925,(R Z1798 u67 67),Z2808,Z925⟩,⟨(R u7 Z1116 7),(R Z2005 u111 111),(R (R (R Z3258 u111 111) u123 123) u125 125),(R u7 Z1116 7)⟩⟩,⟨⟨Z484,Z1428,(R u106 Z2368 106),Z3854⟩,⟨(R u7 Z706 7),Z1621,(R u50 Z2663 50),(R u7 Z706 7)⟩,⟨(R Z976 u148 148),Z1848,Z2838,(R Z976 u148 148)⟩,⟨(R u71 Z1156 71),Z2049,Z3320,(R u71 Z1156 71)⟩⟩,⟨⟨(R Z526 u67 67),(R u62 Z1485 62),(R Z2483 u111 111),(R (R Z4051 u26 26) u90 90)⟩,⟨Z775,(R u1 Z1655 1),(R (R Z2724 u61 61) u181 181),Z775⟩,⟨(R Z1025 u5 5),Z1905,(R (R Z2884 u64 64) u184 184),(R Z1025 u5 5)⟩,⟨Z1196,(R u122 (R u106 Z2163 106) 122),Z3386,Z1196⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2312359 ok2312359)
