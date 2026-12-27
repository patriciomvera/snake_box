import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H3_R1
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
private def s2466228 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 141304224522429) (lf 155655) (lf 155655)) (node (lf 1368103) (lf 123159932829786) (lf 1368103) (lf 1368103)) (lf 4362592315) (lf 8389402717)) (node (node (lf 1695889) (lf 3244331) (lf 1695889) (lf 1695889)) (lf 1053937981860438178) (lf 125907840344261) (lf 811043)) (node (node (lf 88520954912905) (lf 139271) (lf 88520954912905) (lf 88520954912905)) (lf 8855234388183685070992) (lf 6241755211) (lf 1117020815994978472)) (node (node (lf 10671579287) (lf 119856968712216) (lf 10671579287) (lf 10671579287)) (lf 136902151184553) (lf 680005) (lf 7584210991))) (node (node (node (lf 1089541) (lf 141303956119745) (lf 1089541) (lf 1089541)) (node (lf 31338833174565) (lf 136355146301546) (lf 31338833174565) (lf 31338833174565)) (lf 1581121) (lf 1135028616763637916)) (node (node (lf 1204243) (lf 3195211) (lf 1204243) (lf 1204243)) (lf 12684992683) (lf 118211393151171) (lf 130307497435301)) (node (node (lf 50031738707987) (lf 14362402902) (lf 50031738707987) (lf 50031738707987)) (lf 33538930286613) (lf 8707854109071898132676) (lf 130857655943338)) (node (node (lf 123708011454623) (lf 131952670539816) (lf 123708011454623) (lf 123708011454623)) (lf 104466222637226) (lf 122060220711062) (lf 508967238012370992))) (node (node (node (lf 1630343) (lf 3211529) (lf 1630343) (lf 1630343)) (lf 101716705222821) (lf 141300197728441) (lf 123710025162911)) (node (node (lf 83417800140907063963435012) (lf 3219847) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 11879702695) (lf 128107132035209) (lf 7047258185)) (node (node (lf 1946378261) (lf 10201735192) (lf 1946378261) (lf 1946378261)) (lf 34088618967078) (lf 16040845519) (lf 68726792429645)) (node (node (lf 6644129827) (lf 117660227125306) (lf 6644129827) (lf 6644129827)) (lf 35738221977629) (lf 991257) (lf 141303419314385))) (node (node (node (lf 1417361) (lf 3277079) (lf 1417361) (lf 1417361)) (lf 58827026554915) (lf 5570617411) (lf 141302345474257)) (node (node (lf 87421443301523) (lf 14362001413) (lf 87421443301523) (lf 87421443301523)) (lf 62126769446957) (lf 113813212455107) (lf 62129453998121)) (node (node (lf 14832378013) (lf 15301640209) (lf 14832378013) (lf 14832378013)) (lf 35737953542185) (lf 123709085556937) (lf 139104396091597)) (node (node (lf 88255274414894044026257412) (lf 138551351017536) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (lf 139100906021037) (lf 122060556427466) (lf 2039929)))) (node (node (node (node (lf 548899) (lf 140754468700348) (lf 548899) (lf 548899)) (node (lf 3154452519) (lf 136354072559706) (lf 3154452519) (lf 3154452519)) (lf 532543) (lf 8389369933)) (node (node (lf 1433759) (lf 3178801) (lf 1433759) (lf 1433759)) (lf 3020251173) (lf 1026932878448541828) (lf 59930162520101)) (node (node (lf 6789122479188201341064) (lf 10201653272) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 434227) (lf 7315628109) (lf 59930565173291)) (node (node (lf 14966579351) (lf 131951596797976) (lf 14966579351) (lf 14966579351)) (lf 1116994424494424216) (lf 565269) (lf 909359))) (node (node (node (lf 565253) (lf 1157563659344150720) (lf 565253) (lf 565253)) (node (lf 57727649128485) (lf 138555109113976) (lf 57727649128485) (lf 57727649128485)) (lf 292768064666468384) (lf 6510338135)) (node (node (lf 1812127763) (lf 3178833) (lf 1812127763) (lf 1812127763)) (lf 15906250925) (lf 963883583311200390) (lf 127558718357668)) (node (node (lf 120407194837147) (lf 15033491552) (lf 120407194837147) (lf 120407194837147)) (lf 252230719546621972) (lf 5302214727) (lf 62129722712141)) (node (node (lf 123708011454617) (lf 105565196386356) (lf 123708011454617) (lf 123708011454617)) (lf 104466155389082) (lf 712729) (lf 132507192107185))) (node (node (node (lf 6198790635083801870468) (lf 3244301) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 128104447385737) (lf 106115288670369) (lf 1008928926440472734)) (node (node (lf 99516339658901) (lf 10200743941) (lf 99516339658901) (lf 99516339658901)) (lf 12819226795) (lf 1044945627757707400) (lf 7584161833)) (node (node (lf 4093911069) (lf 12080783412) (lf 4093911069) (lf 4093911069)) (lf 34088216215574) (lf 62128917192783) (lf 132507057873125)) (node (node (lf 11476983971) (lf 128655343566906) (lf 11476983971) (lf 11476983971)) (lf 68723570810925) (lf 8120770585) (lf 9445818464107210014928))) (node (node (node (lf 1679517) (lf 3277083) (lf 1679517) (lf 1679517)) (lf 10994736874783114616866) (lf 13356277955) (lf 1153045214564942032)) (node (node (lf 7895918115861830975622) (lf 15033171973) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 91882494649641645491191824) (lf 129206375243971) (lf 132506789388489)) (node (node (lf 8117414157133615939732) (lf 16107044881) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 66524279119913) (lf 8265082710607389065360) (lf 9298240007368016167116)) (node (node (lf 99517413499043) (lf 125357748158536) (lf 99517413499043) (lf 99517413499043)) (lf 139101174472885) (lf 120960977551514) (lf 17249018041)))) (node (node (node (node (lf 1597573) (lf 141304224751857) (lf 1597573) (lf 1597573)) (node (lf 385063) (lf 131956428636256) (lf 385063) (lf 385063)) (lf 516143) (lf 123709890977949)) (node (node (lf 139273) (lf 3326257) (lf 139273) (lf 139273)) (lf 4094042157) (lf 5302198343) (lf 486445941139456068)) (node (node (lf 828750302635278472) (lf 12080701492) (lf 828750302635278472) (lf 828750302635278472)) (lf 483379) (lf 14832738507) (lf 495454789460115498)) (node (node (lf 53330676293663) (lf 102265856147496) (lf 53330676293663) (lf 53330676293663)) (lf 279256166205636650) (lf 5839151127) (lf 131957436268718))) (node (node (node (lf 1613957) (lf 3187075) (lf 1613957) (lf 1613957)) (lf 3837174991453258285064) (lf 141300197744829) (lf 6376087631)) (node (node (lf 10134659219) (lf 3318163) (lf 10134659219) (lf 10134659219)) (lf 8707709976289488486564) (lf 5436416069) (lf 60480119652422)) (node (node (lf 102815008776339) (lf 15704580202) (lf 102815008776339) (lf 102815008776339)) (lf 103915996881045) (lf 14027448519) (lf 59930565189677)) (node (node (lf 8265006124671624741008) (lf 123157382692916) (lf 8265006124671624741008) (lf 8265006124671624741008)) (lf 35738222026781) (lf 8120885321) (lf 141303419363537))) (node (node (node (lf 368657) (lf 3162383) (lf 368657) (lf 368657)) (lf 6789194545579406164104) (lf 9445602264933595545760) (lf 6510321697)) (node (node (lf 1237015) (lf 12080021509) (lf 1237015) (lf 1237015)) (lf 16040583343) (lf 43435877294147) (lf 66528037642341)) (node (node (lf 6241624093) (lf 13422362641) (lf 6241624093) (lf 6241624093)) (lf 3825639449) (lf 101553310987325458780586000) (lf 139104127639781)) (node (node (lf 55528088969251) (lf 109964048269376) (lf 55528088969251) (lf 55528088969251)) (lf 95509714816837451367415836) (lf 51133398278171) (lf 9445818464106941382832))) (node (node (node (lf 385041) (lf 3293473) (lf 385041) (lf 385041)) (lf 102815948431523) (lf 1613893) (lf 1153045214564843680)) (node (node (lf 1253401) (lf 15704342533) (lf 1253401) (lf 1253401)) (lf 106114751783081) (lf 129207314800843) (lf 128108474212521)) (node (node (lf 4228128799) (lf 16912449553) (lf 4228128799) (lf 4228128799)) (lf 66524816023577) (lf 712787) (lf 9298226494919463764140)) (node (node (lf 125905692598437) (lf 138551887888456) (lf 125905692598437) (lf 125905692598437)) (lf 139100905971869) (lf 68725987057755) (lf 2072701)))) (node (node (node (node (lf 1335443) (lf 141304224686273) (lf 1335443) (lf 1335443)) (node (lf 95668787273862) (lf 131956697071716) (lf 95668787273862) (lf 95668787273862)) (lf 105565935583406) (lf 139103322218653)) (node (node (lf 1187977) (lf 3162439) (lf 1187977) (lf 1187977)) (lf 7315365933) (lf 98530627489893313900199942) (lf 486445941139210276)) (node (node (lf 50029859676187) (lf 12886007872) (lf 50029859676187) (lf 50029859676187)) (lf 1482805) (lf 15906513101) (lf 130857723322570)) (node (node (lf 87046200935750735069642768) (lf 119858042454056) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (lf 105016045559979) (lf 14967038151) (lf 62129722695761))) (node (node (node (lf 581639) (lf 3260675) (lf 581639) (lf 581639)) (lf 128104447402149) (lf 106115691323553) (lf 123710025195735)) (node (node (lf 1220629) (lf 3342701) (lf 1220629) (lf 1220629)) (lf 3154468903) (lf 114912455614601) (lf 60479716769830)) (node (node (lf 837756402579759250) (lf 16644104312) (lf 837756402579759250) (lf 837756402579759250)) (lf 103366241058964) (lf 14966972619) (lf 62129722662989)) (node (node (lf 6644080675) (lf 136351522422836) (lf 6644080675) (lf 6644080675)) (lf 68723570860085) (lf 991329) (lf 132507057856689))) (node (node (node (lf 630813) (lf 3326223) (lf 630813) (lf 630813)) (lf 8560118009301034123400) (lf 1597507) (lf 123710025212065)) (node (node (lf 2080563219) (lf 12885426181) (lf 2080563219) (lf 2080563219)) (lf 35737416622121) (lf 58829979607107) (lf 66527500738601)) (node (node (lf 12684861595) (lf 14630469649) (lf 12684861595) (lf 12684861595)) (lf 8120705081) (lf 132505178595533) (lf 139104127639725)) (node (node (lf 55528894308389) (lf 125357211287616) (lf 55528894308389) (lf 55528894308389)) (lf 139101174472891) (lf 122610379350219) (lf 679987))) (node (node (node (lf 647215) (lf 3309861) (lf 647215) (lf 647215)) (lf 129204361715875) (lf 97926681079912863791333380) (lf 6778806339)) (node (node (lf 88520954929301) (lf 16643981317) (lf 88520954929301) (lf 88520954929301)) (lf 132503030833321) (lf 1053962173398221003) (lf 136904835670185)) (node (node (lf 10805829787) (lf 102264782405656) (lf 10805829787) (lf 10805829787)) (lf 101716973658265) (lf 6107619411) (lf 7584211051)) (node (node (lf 8412490009117514285188) (lf 128657222615126) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 9298023808194401632412) (lf 6241869853) (lf 8389361724))))) (node (node (node (node (node (lf 286727) (lf 139104127525053) (lf 286727) (lf 286727)) (node (lf 2751782947) (lf 125358956118106) (lf 2751782947) (lf 2751782947)) (lf 35738356244511) (lf 6510321693)) (node (node (lf 1302663) (lf 3260715) (lf 1302663) (lf 1302663)) (lf 1053944578930204834) (lf 918844288368394372) (lf 7181459523)) (node (node (lf 101715631349909) (lf 1105937) (lf 101715631349909) (lf 101715631349909)) (lf 8855301943827497320592) (lf 7315497035) (lf 1117024664621220008)) (node (node (lf 12819095707) (lf 123155503644696) (lf 12819095707) (lf 12819095707)) (lf 136902151184537) (lf 679957) (lf 909419))) (node (node (node (lf 73733) (lf 141303419248833) (lf 73733) (lf 73733)) (node (lf 57727112241189) (lf 138554169589866) (lf 57727112241189) (lf 57727112241189)) (lf 35738222010417) (lf 1135030266232406172)) (node (node (lf 1543675923) (lf 3244363) (lf 1543675923) (lf 1543675923)) (lf 15906218155) (lf 927851487757353094) (lf 129757943210180)) (node (node (lf 10404224882845128286226) (lf 14630469639) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 31339638464533) (lf 1695823) (lf 1941613)) (node (node (lf 106113677893785) (lf 136350717116456) (lf 106113677893785) (lf 106113677893785)) (lf 104466222637210) (lf 794711) (lf 132507192107241))) (node (node (node (lf 1122313) (lf 3227913) (lf 1122313) (lf 1122313)) (lf 97318121808009) (lf 106115557105825) (lf 122610245099727)) (node (node (lf 86321931657363) (lf 1105925) (lf 86321931657363) (lf 86321931657363)) (lf 12819243183) (lf 1044949476249747652) (lf 7047258153)) (node (node (lf 4093878299) (lf 11274616849) (lf 4093878299) (lf 4093878299)) (lf 34088618967062) (lf 8781650092566125297862) (lf 68726792429613)) (node (node (lf 3615787041520735256611) (lf 119859250413626) (lf 3615787041520735256611) (lf 3615787041520735256611)) (lf 68723839311925) (lf 8120967241) (lf 141303419314353))) (node (node (node (lf 1679505) (lf 3162395) (lf 1679505) (lf 1679505)) (lf 58827831894059) (lf 6644359235) (lf 123709890896033)) (node (node (lf 118207768879251) (lf 14362386518) (lf 118207768879251) (lf 118207768879251)) (lf 62126769446953) (lf 120410416455883) (lf 66527500509225)) (node (node (lf 12684861589) (lf 15302008932) (lf 12684861589) (lf 12684861589)) (lf 35737953542169) (lf 132505178579145) (lf 139104396091565)) (node (node (lf 95119098552483) (lf 117661166649416) (lf 95119098552483) (lf 95119098552483)) (lf 139100906021021) (lf 999920078253801626) (lf 8121032761)))) (node (node (node (node (lf 9518817198302440767492) (lf 1153060608667254972) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 335911) (lf 138553095848026) (lf 335911) (lf 335911)) (lf 516155) (lf 8389369885)) (node (node (lf 1695903) (lf 3211569) (lf 1695903) (lf 1695903)) (lf 4094009387) (lf 1026932878649892996) (lf 55531981545509)) (node (node (lf 720660063086346376) (lf 11274616839) (lf 720660063086346376) (lf 720660063086346376)) (lf 3959857203) (lf 3984911095072614334532) (lf 495455339820105802)) (node (node (lf 14966841503) (lf 136349643374616) (lf 14966841503) (lf 14966841503)) (lf 1116998273120665752) (lf 6241689621) (lf 132507192090831))) (node (node (node (lf 1122437) (lf 1157563658807279808) (lf 1122437) (lf 1122437)) (lf 57728185999397) (lf 292768064398032928) (lf 6510338127)) (node (node (lf 3422773267) (lf 3211601) (lf 3422773267) (lf 3422773267)) (lf 12684992677) (lf 1646665) (lf 129757741613220)) (node (node (lf 102814874558611) (lf 15301640199) (lf 102814874558611) (lf 102814874558611)) (lf 270245118056103956) (lf 6375989323) (lf 62129722712109)) (node (node (lf 7084274890716363292816) (lf 109963242962996) (lf 7084274890716363292816) (lf 7084274890716363292816)) (lf 1548349) (lf 6510272585) (lf 141303419363561))) (node (node (node (lf 7379382255801213173892) (lf 3260685) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 101716705222793) (lf 141300197630113) (lf 1004422578034032798)) (node (node (lf 702645114753925252) (lf 10201636888) (lf 702645114753925252) (lf 702645114753925252)) (lf 16040452267) (lf 1044949476249747592) (lf 8121032777)) (node (node (lf 6241394717) (lf 12482723857) (lf 6241394717) (lf 6241394717)) (lf 1515577) (lf 62127843418185) (lf 139104396091627)) (node (node (lf 93469629776035) (lf 131953878499386) (lf 93469629776035) (lf 93469629776035)) (lf 68723570810909) (lf 12691900407449786056728) (lf 9445818464107210014896))) (node (node (node (lf 1679533) (lf 3178785) (lf 1679533) (lf 1679533)) (lf 10994736881380318609451) (lf 13624713411) (lf 1013431976714698912)) (node (node (lf 963853893275631750) (lf 15033475168) (lf 963853893275631750) (lf 963853893275631750)) (lf 97318524526761) (lf 129207314784459) (lf 132506789388457)) (node (node (lf 1302559) (lf 16107315312) (lf 1302559) (lf 1302559)) (lf 66524279119897) (lf 8855378520966094717072) (lf 9298240007368016167084)) (node (node (lf 125905692565667) (lf 128656283091016) (lf 125905692565667) (lf 125905692565667)) (lf 139101174472877) (lf 122060489179290) (lf 16712016057)))) (node (node (node (node (lf 1204359) (lf 141304224751841) (lf 1204359) (lf 1204359)) (node (lf 96218610196643) (lf 136354475212896) (lf 96218610196643) (lf 96218610196643)) (lf 516127) (lf 139103053766861)) (node (node (lf 270353) (lf 3277117) (lf 270353) (lf 270353)) (lf 7315267629) (lf 5839069255) (lf 486445941139456036)) (node (node (lf 828750302635262088) (lf 12482723847) (lf 828750302635262088) (lf 828750302635262088)) (lf 417827) (lf 15906480331) (lf 131407546245323)) (node (node (lf 53330676293661) (lf 105564391079976) (lf 53330676293661) (lf 53330676293661)) (lf 279256166205636634) (lf 5839052823) (lf 131957436039342))) (node (node (node (lf 73735) (lf 3195139) (lf 73735) (lf 73735)) (lf 3837174995301750325256) (lf 106115691389105) (lf 6376087583)) (node (node (lf 10403094675) (lf 3228009) (lf 10403094675) (lf 10403094675)) (lf 1433647) (lf 128106595147973) (lf 60480119652390)) (node (node (lf 120407194820755) (lf 16107044871) (lf 120407194820755) (lf 120407194820755)) (lf 103366442524836) (lf 14966989007) (lf 68726792478797)) (node (node (lf 1335331) (lf 125356405981236) (lf 1335331) (lf 1335331)) (lf 68723839311931) (lf 5839069209) (lf 132507191877809))) (node (node (node (lf 630801) (lf 3211535) (lf 630801) (lf 630801)) (lf 8560118009301034123428) (lf 9445602264933595480224) (lf 436900847076114464)) (node (node (lf 1677910035) (lf 12080685108) (lf 1677910035) (lf 1677910035)) (lf 8781505959783715651750) (lf 58829979623499) (lf 62129454227529)) (node (node (lf 3394471143134332141588) (lf 13422960712) (lf 3394471143134332141588) (lf 3394471143134332141588)) (lf 8120639541) (lf 101553901283135817486237712) (lf 130307900350669)) (node (node (lf 55528894275619) (lf 117660629778496) (lf 55528894275619) (lf 55528894275619)) (lf 106115557187765) (lf 423388948615282762) (lf 9445818463007429755056))) (node (node (node (lf 647185) (lf 3178789) (lf 647185) (lf 647185)) (lf 129204227498147) (lf 6778560579) (lf 1153045214430625952)) (node (node (lf 1677910037) (lf 15704563818) (lf 1677910037) (lf 1677910037)) (lf 132503030849705) (lf 129207314768067) (lf 136905372803273)) (node (node (lf 2080595991) (lf 16912621692) (lf 2080595991) (lf 2080595991)) (lf 106115288703145) (lf 745555) (lf 9298240007367613317292)) (node (node (lf 125906229469349) (lf 119861129461846) (lf 125906229469349) (lf 125906229469349)) (lf 7084401006900703232156) (lf 53332555816989) (lf 68726792364093)))) (node (node (node (node (lf 1597587) (lf 141304224555201) (lf 1597587) (lf 1597587)) (node (lf 95668720124038) (lf 136354743648356) (lf 95668720124038) (lf 95668720124038)) (lf 105565935583390) (lf 1135030266232520908)) (node (node (lf 1319057) (lf 3211591) (lf 1319057) (lf 1319057)) (lf 3984766962290204688420) (lf 113812943986883) (lf 130307766132933)) (node (node (lf 50031738724379) (lf 13422362631) (lf 50031738724379) (lf 50031738724379)) (lf 33538661834773) (lf 14832738501) (lf 130857723322538)) (node (node (lf 123705863954589) (lf 123156577386536) (lf 123705863954589) (lf 123705863954589)) (lf 105016045559963) (lf 122609976533143) (lf 508967238281003088))) (node (node (node (lf 1122439) (lf 3293443) (lf 1122439) (lf 1122439)) (lf 101716168335497) (lf 141300197744817) (lf 123710025195727)) (node (node (lf 3556941843) (lf 3285391) (lf 3556941843) (lf 3556941843)) (lf 4228243499) (lf 128107132035269) (lf 1908841)) (node (node (lf 981871590655615122) (lf 16912449543) (lf 981871590655615122) (lf 981871590655615122)) (lf 846777897163456660) (lf 16040714443) (lf 62129722662957)) (node (node (lf 2886000675) (lf 138550545711156) (lf 2886000675) (lf 2886000675)) (lf 68723570860077) (lf 794649) (lf 141303419347153))) (node (node (node (lf 630829) (lf 3227925) (lf 630829) (lf 630829)) (lf 8560118009301034107016) (lf 4765294659) (lf 141302345490641)) (node (node (lf 5838659603) (lf 12885991488) (lf 5838659603) (lf 5838659603)) (lf 62125695688745) (lf 12175256455500821782594) (lf 57731139051561)) (node (node (lf 14832345243) (lf 14630920282) (lf 14832345243) (lf 14832345243)) (lf 3825541145) (lf 123709085573321) (lf 139104396091621)) (node (node (lf 55528894341157) (lf 128655746220096) (lf 55528894341157) (lf 55528894341157)) (lf 103916399665325) (lf 122610379350171) (lf 6577340466))) (node (node (node (lf 9961593105864873607174) (lf 3326245) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 129205167055019) (lf 112713432342723) (lf 6778806307)) (node (node (lf 101715094462613) (lf 16644087928) (lf 101715094462613) (lf 101715094462613)) (lf 132504104607917) (lf 1679437) (lf 1117024664621449416)) (node (node (lf 10805829783) (lf 105563317338136) (lf 10805829783) (lf 10805829783)) (lf 136901614280873) (lf 6107586627) (lf 925807)) (node (node (lf 8412526037914533249156) (lf 131955757547606) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 9298010295745849426076) (lf 68725718605901) (lf 68726725247036))))) (node (node (node (node (node (lf 286739) (lf 140754468831452) (lf 286739) (lf 286739)) (node (lf 2751782947) (lf 128657491050586) (lf 2751782947) (lf 2751782947)) (lf 4362592315) (lf 68725987057741)) (node (node (lf 1433735) (lf 3309867) (lf 1433735) (lf 1433735)) (lf 1417261) (lf 8412634141899923931268) (lf 7181459491)) (node (node (lf 101715094446217) (lf 1187975) (lf 101715094446217) (lf 101715094446217)) (lf 8855301943827497287824) (lf 5436448837) (lf 1925227)) (node (node (lf 14966579355) (lf 125354526933016) (lf 14966579355) (lf 14966579355)) (lf 136901614182553) (lf 6241804309) (lf 7449960495))) (node (node (node (lf 172037) (lf 1157563659344281824) (lf 172037) (lf 172037)) (node (lf 31339370061863) (lf 136355548954736) (lf 31339370061863) (lf 31339370061863)) (lf 292768064666533936) (lf 1826911)) (node (node (lf 1812111379) (lf 3293515) (lf 1812111379) (lf 1812111379)) (lf 11879686309) (lf 963880284776317062) (lf 129757943210148)) (node (node (lf 10404368998033204142098) (lf 14630838362) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 270246767524986916) (lf 5436465227) (lf 62129722712165)) (node (node (lf 123705863938201) (lf 138549740404776) (lf 123705863938201) (lf 123705863938201)) (lf 855787295844155546) (lf 712777) (lf 141303419363565))) (node (node (node (lf 79791760533807327459983364) (lf 3178765) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 128104984289445) (lf 141300197728433) (lf 122610245099679)) (node (node (lf 99516071190675) (lf 1089553) (lf 99516071190675) (lf 99516071190675)) (lf 16040468655) (lf 936859236700815496) (lf 8121098345)) (node (node (lf 6241361947) (lf 11275477032) (lf 6241361947) (lf 6241361947)) (lf 30789681332246) (lf 1712209) (lf 110016382146554406048989228)) (node (node (lf 11208532131) (lf 123157785346106) (lf 11208532131) (lf 11208532131)) (lf 68723839311917) (lf 6510157849) (lf 132506789224625))) (node (node (node (lf 1286277) (lf 3195163) (lf 1286277) (lf 1286277)) (lf 58827831861283) (lf 6644392003) (lf 141302345474209)) (node (node (lf 118208171548823) (lf 14630469637) (lf 118208171548823) (lf 118208171548823)) (lf 91880723694654925561987088) (lf 129206509478091) (lf 108807751488355205353373736)) (node (node (lf 14832345237) (lf 15704342545) (lf 14832345237) (lf 14832345237)) (lf 66524816023605) (lf 132506252353741) (lf 139104127590605)) (node (node (lf 99517145063587) (lf 119860189937736) (lf 99517145063587) (lf 99517145063587)) (lf 106115557138605) (lf 122060556427418) (lf 8121024568)))) (node (node (node (node (lf 1204357) (lf 139104060407996) (lf 1204357) (lf 1204357)) (node (lf 3154436131) (lf 125359358771296) (lf 3154436131) (lf 3154436131)) (lf 4228341807) (lf 123709890977997)) (node (node (lf 1695919) (lf 3260721) (lf 1695919) (lf 1695919)) (lf 7315234859) (lf 1630279) (lf 59930430971973)) (node (node (lf 828750302635278484) (lf 11275395112) (lf 828750302635278484) (lf 828750302635278484)) (lf 3557187619) (lf 14027432139) (lf 495455339820105770)) (node (node (lf 8191210140627843104918) (lf 138548666662936) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 1531963) (lf 50583038361620) (lf 132507192090799))) (node (node (node (lf 1220741) (lf 1157561459784024256) (lf 1220741) (lf 1220741)) (lf 2066251531580122365960) (lf 106115691421881) (lf 6510338079)) (node (node (lf 5570256915) (lf 3342673) (lf 5570256915) (lf 5570256915)) (lf 15906218149) (lf 5436416071) (lf 7047241767)) (node (node (lf 120407060603027) (lf 15301927012) (lf 120407060603027) (lf 120407060603027)) (lf 270246767524872212) (lf 6375989319) (lf 68726792478821)) (node (node (lf 8264866511433774596240) (lf 117659824472116) (lf 8264866511433774596240) (lf 8264866511433774596240)) (lf 35738222026805) (lf 8120967255) (lf 132507192074449))) (node (node (node (lf 7379454313395251101828) (lf 3293453) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 128105521225897) (lf 7121298999747529801888) (lf 1843297)) (node (node (lf 810733704834072708) (lf 11274616837) (lf 810733704834072708) (lf 810733704834072708)) (lf 12819226791) (lf 1044949476249731208) (lf 8121032745)) (node (node (lf 4093878293) (lf 12885426193) (lf 4093878293) (lf 4093878293)) (lf 4362543157) (lf 62128917192781) (lf 132507057873101)) (node (node (lf 1351717) (lf 136351925076026) (lf 1351717) (lf 1351717)) (lf 95507501207548606221221916) (lf 1794139) (lf 8892402629997261095088))) (node (node (node (lf 918828892453732484) (lf 3211553) (lf 918828892453732484) (lf 918828892453732484)) (lf 102816082665643) (lf 13624729795) (lf 1153045214564941984)) (node (node (lf 963857191877664902) (lf 15301640197) (lf 963857191877664902) (lf 963857191877664902)) (lf 106114751783085) (lf 120410416439491) (lf 136904835899593)) (node (node (lf 2214846491) (lf 16643981329) (lf 2214846491) (lf 2214846491)) (lf 35737953443865) (lf 8855446076609906966672) (lf 8855504637150434525356)) (node (node (lf 125906229436579) (lf 131954818023496) (lf 125906229436579) (lf 125906229436579)) (lf 139101174472861) (lf 1810525) (lf 141303956185273)))) (node (node (node (node (lf 1335431) (lf 141304224751809) (lf 1335431) (lf 1335431)) (node (lf 783718705347707014) (lf 138553498501216) (lf 783718705347707014) (lf 783718705347707014)) (lf 106115691405487) (lf 139103053766813)) (node (node (lf 401425) (lf 3350935) (lf 401425) (lf 401425)) (lf 4094009381) (lf 5839052867) (lf 468429893160960036)) (node (node (lf 1269787) (lf 12483354682) (lf 1269787) (lf 1269787)) (lf 417811) (lf 14027432133) (lf 130307900137643)) (node (node (lf 53330676293657) (lf 109962437656616) (lf 53330676293657) (lf 53330676293657)) (lf 270248416591036442) (lf 52232641470535) (lf 131407344681134))) (node (node (node (lf 188423) (lf 3219847) (lf 188423) (lf 188423)) (lf 3837174995301750308872) (lf 106115691389089) (lf 6376054863)) (node (node (lf 10403111059) (lf 3178861) (lf 10403111059) (lf 10403111059)) (lf 3288719403) (lf 110514274869385) (lf 57181181886502)) (node (node (lf 120409073901723) (lf 16107233392) (lf 120409073901723) (lf 120409073901723)) (lf 103366442524820) (lf 16040730831) (lf 68726792478765)) (node (node (lf 2617548835) (lf 128654940913716) (lf 2617548835) (lf 2617548835)) (lf 33539064504365) (lf 8120885273) (lf 141303419347177))) (node (node (node (lf 368645) (lf 3244303) (lf 368645) (lf 368645)) (lf 8560081976655523119240) (lf 9445602264933327044768) (lf 123710025212113)) (node (node (lf 2080579607) (lf 12482723845) (lf 2080579607) (lf 2080579607)) (lf 1450033) (lf 58829174300739) (lf 62129454227497)) (node (node (lf 10805813403) (lf 14362001425) (lf 10805813403) (lf 10805813403)) (lf 4362543145) (lf 114912858317001) (lf 130307900350637)) (node (node (lf 29140078370853) (lf 119859653066816) (lf 29140078370853) (lf 29140078370853)) (lf 106115557187757) (lf 423388948615282714) (lf 811091))) (node (node (node (lf 253959) (lf 3195173) (lf 253959) (lf 253959)) (lf 129205167038635) (lf 6778593349) (lf 827491)) (node (node (lf 2214797335) (lf 16107044869) (lf 2214797335) (lf 2214797335)) (lf 132504104607919) (lf 981897982156300482) (lf 136905372803241)) (node (node (lf 4228112411) (lf 92369177608216) (lf 4228112411) (lf 4228112411)) (lf 106115288703129) (lf 680003) (lf 1957999)) (node (node (lf 125906229502117) (lf 123159664394326) (lf 125906229502117) (lf 125906229502117)) (lf 9298023808194401697964) (lf 6241869901) (lf 8389492828)))) (node (node (node (node (lf 1597603) (lf 141303956250849) (lf 1597603) (lf 1597603)) (node (lf 1384489) (lf 138553766936676) (lf 1384489) (lf 1384489)) (lf 105565935485086) (lf 1008927827197264028)) (node (node (lf 1450129) (lf 3342663) (lf 1450129) (lf 1450129)) (lf 11879686315) (lf 118210990497987) (lf 130307766132901)) (node (node (lf 32437673615379) (lf 13422878792) (lf 32437673615379) (lf 32437673615379)) (lf 29140480991253) (lf 15906480325) (lf 1071986469458493610)) (node (node (lf 106113677910169) (lf 125355600674856) (lf 106113677910169) (lf 106113677910169)) (lf 103916399583387) (lf 14967038103) (lf 508967238281003056))) (node (node (node (lf 1237127) (lf 3326211) (lf 1237127) (lf 1237127)) (lf 128105521160359) (lf 106115557171377) (lf 123710025195679)) (node (node (lf 3556974613) (lf 3252619) (lf 3556974613) (lf 3556974613)) (lf 4058562945784431853606) (lf 114912455598217) (lf 7584161893)) (node (node (lf 1286173) (lf 16912539772) (lf 1286173) (lf 1286173)) (lf 3825623079) (lf 14966972615) (lf 68727060930637)) (node (node (lf 3422871587) (lf 105565599039546) (lf 3422871587) (lf 3422871587)) (lf 68723570860061) (lf 991305) (lf 141303419347121))) (node (node (node (lf 9887797121271134814212) (lf 3211543) (lf 9887797121271134814212) (lf 9887797121271134814212)) (lf 1400875) (lf 5033730115) (lf 123710025113761)) (node (node (lf 5838725143) (lf 13422362629) (lf 5838725143) (lf 5838725143)) (lf 62126769446959) (lf 12175328513094859710530) (lf 66528037642313)) (node (node (lf 10805813397) (lf 15033171985) (lf 10805813397) (lf 10805813397)) (lf 8120639529) (lf 132505178595529) (lf 132507057823949)) (node (node (lf 88253503491431971867082756) (lf 131954281152576) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 103916399665309) (lf 121510733373595) (lf 2040023))) (node (node (node (lf 1302673) (lf 3162411) (lf 1302673) (lf 1302673)) (lf 129205167022243) (lf 125907571876035) (lf 876643)) (node (node (lf 101715631349911) (lf 16912449541) (lf 101715631349911) (lf 101715631349911)) (lf 132504104607913) (lf 5436448843) (lf 1117024664621449384)) (node (node (lf 12819112095) (lf 109961363914776) (lf 12819112095) (lf 12819112095)) (lf 136901614280857) (lf 6107586579) (lf 7584211023)) (node (node (lf 8412526040113556504708) (lf 136353804124246) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 9298023808193998979228) (lf 68725718605853) (lf 141304224653533))))) (node (node (node (node (node (lf 548883) (lf 140754468831420) (lf 548883) (lf 548883)) (node (lf 3154452519) (lf 131956025983066) (lf 3154452519) (lf 3154452519)) (lf 4362592303) (lf 68725987057693)) (node (node (lf 1695879) (lf 3326251) (lf 1695879) (lf 1695879)) (lf 3288703019) (lf 1026930679425286276) (lf 1876069)) (node (node (lf 101715631349897) (lf 10200743943) (lf 101715631349897) (lf 101715631349897)) (lf 8855301943827363070096) (lf 6241755205) (lf 59930565173323)) (node (node (lf 12819095703) (lf 128653061865496) (lf 12819095703) (lf 12819095703)) (lf 864792845361676440) (lf 761877) (lf 909391))) (node (node (node (lf 303109) (lf 1157563659344281792) (lf 303109) (lf 303109)) (node (lf 31339370061861) (lf 138554572243056) (lf 31339370061861) (lf 31339370061861)) (lf 292768064666533920) (lf 6510338139)) (node (node (lf 3422724115) (lf 3342667) (lf 3422724115) (lf 3422724115)) (lf 12685025453) (lf 963883583378350214) (lf 1062977070777794724)) (node (node (lf 102815008792731) (lf 15033171975) (lf 102815008792731) (lf 102815008792731)) (lf 270246767524986900) (lf 5436465223) (lf 68727060930667)) (node (node (lf 123708011454621) (lf 102266661453876) (lf 123708011454621) (lf 123708011454621)) (lf 103366643761306) (lf 991319) (lf 132507192107217))) (node (node (node (lf 110512261243017) (lf 3195149) (lf 110512261243017) (lf 110512261243017)) (lf 128105521160357) (lf 141300197728417) (lf 1008928926708908190)) (node (node (lf 99516339626131) (lf 1187973) (lf 99516339626131) (lf 99516339626131)) (lf 11745452199) (lf 8560226109437932765320) (lf 7584161865)) (node (node (lf 2214830101) (lf 12080021521) (lf 2214830101) (lf 2214830101)) (lf 34088618868758) (lf 62127843434569) (lf 110016824881924623227781164)) (node (node (lf 11476967587) (lf 125356808634426) (lf 11476967587) (lf 11476967587)) (lf 68723839311901) (lf 8120967193) (lf 141303419117745))) (node (node (node (lf 1417373) (lf 3244315) (lf 1417373) (lf 1417373)) (lf 10994520702001000833058) (lf 3615931174303144902723) (lf 141302345375905)) (node (node (lf 711652314142883974) (lf 14630821978) (lf 711652314142883974) (lf 711652314142883974)) (lf 91882494582086001678942224) (lf 120410282221763) (lf 136905372803301)) (node (node (lf 14832607389) (lf 15704662122) (lf 14832607389) (lf 14832607389)) (lf 31339638497305) (lf 132506252353737) (lf 139104127590573)) (node (node (lf 125905424130211) (lf 123158724870216) (lf 125905424130211) (lf 125905424130211)) (lf 106115557138589) (lf 999920078253801626) (lf 17249018089)))) (node (node (node (node (lf 1335429) (lf 1153060608667254972) (lf 1335429) (lf 1335429)) (node (lf 319523) (lf 128657893703776) (lf 319523) (lf 319523)) (lf 4228341791) (lf 139103322218715)) (node (node (lf 927837191354318982) (lf 3309873) (lf 927837191354318982) (lf 927837191354318982)) (lf 3288703013) (lf 4899528771) (lf 59930430971941)) (node (node (lf 828746454143238280) (lf 12080021511) (lf 828746454143238280) (lf 828746454143238280)) (lf 3557187603) (lf 13758980293) (lf 495455339819909162)) (node (node (lf 1318945) (lf 98967321215016) (lf 1318945) (lf 1318945)) (lf 33539064487963) (lf 1761367) (lf 131957436268750))) (node (node (node (lf 1351813) (lf 3162371) (lf 1351813) (lf 1351813)) (lf 3837138962656239321096) (lf 106115691421857) (lf 6376087639)) (node (node (lf 3025491222364862709779) (lf 3277145) (lf 3025491222364862709779) (lf 3025491222364862709779)) (lf 15906349229) (lf 7047028807) (lf 6644359207)) (node (node (lf 120409073885339) (lf 15704342535) (lf 120409073885339) (lf 120409073885339)) (lf 101716973625493) (lf 14027448523) (lf 59930565189709)) (node (node (lf 8265006124671624773776) (lf 119858847760436) (lf 8265006124671624773776) (lf 8265006124671624773776)) (lf 35738222026797) (lf 6510272537) (lf 132507192074417))) (node (node (node (lf 237585) (lf 3326221) (lf 237585) (lf 237585)) (lf 128104984289417) (lf 9445602264933595545776) (lf 6510321745)) (node (node (lf 810733705035423876) (lf 11275378728) (lf 810733705035423876) (lf 810733705035423876)) (lf 16040452263) (lf 1663051) (lf 7047028777)) (node (node (lf 6241361941) (lf 12886089792) (lf 6241361941) (lf 6241361941)) (lf 3825639465) (lf 62128917192777) (lf 132507057873069)) (node (node (lf 29139809902627) (lf 138550948364346) (lf 29139809902627) (lf 29139809902627)) (lf 95509714830349899919622172) (lf 51133398278219) (lf 9445818464107209818288))) (node (node (node (lf 253969) (lf 3277089) (lf 253969) (lf 253969)) (lf 129204361732267) (lf 111063963566275) (lf 9445746397716005126304)) (node (node (lf 963857191810515078) (lf 15301910628) (lf 963857191810515078) (lf 963857191810515078)) (lf 132503030849709) (lf 129206509461699) (lf 136904835899561)) (node (node (lf 2214846487) (lf 16644186232) (lf 2214846487) (lf 2214846487)) (lf 66524816023593) (lf 8855446076609772716176) (lf 9298240007368015970476)) (node (node (lf 99517413531813) (lf 136352864600136) (lf 99517413531813) (lf 99517413531813)) (lf 139100905971885) (lf 6510321755) (lf 140754200363192)))) (node (node (node (node (lf 1597575) (lf 141304224686305) (lf 1597575) (lf 1597575)) (node (lf 92370185240710) (lf 128658162139236) (lf 92370185240710) (lf 92370185240710)) (lf 106115691405471) (lf 139103322218701)) (node (node (lf 663569) (lf 3227973) (lf 663569) (lf 663569)) (lf 7315234853) (lf 5839118407) (lf 486444291670442020)) (node (node (lf 32437673631771) (lf 12885426183) (lf 32437673631771) (lf 32437673631771)) (lf 3959840803) (lf 14832771277) (lf 131407411765419)) (node (node (lf 87045020344130017658339344) (lf 117659019165736) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (lf 279255615845777434) (lf 423386199232135190) (lf 1974385))) (node (node (node (lf 319495) (lf 3227907) (lf 319495) (lf 319495)) (lf 97318121824421) (lf 141300197744825) (lf 6376054815)) (node (node (lf 84672462880915) (lf 3309933) (lf 84672462880915) (lf 84672462880915)) (lf 3288719399) (lf 128107132035271) (lf 60480119423014)) (node (node (lf 120409073868947) (lf 16643981319) (lf 120409073868947) (lf 120409073868947)) (lf 101167217803412) (lf 13893198023) (lf 68727060930661)) (node (node (lf 2885984291) (lf 131953475846196) (lf 2885984291) (lf 2885984291)) (lf 33539064504349) (lf 794697) (lf 132507057856721))) (node (node (node (lf 368669) (lf 3260687) (lf 368669) (lf 368669)) (lf 8560118005452542083208) (lf 9445602263833815416992) (lf 141302345490653)) (node (node (lf 5838675991) (lf 12483338298) (lf 5838675991) (lf 5838675991)) (lf 26941189365801) (lf 58829979639883) (lf 66527500738633)) (node (node (lf 10537361557) (lf 14362484822) (lf 10537361557) (lf 10537361557)) (lf 4362543129) (lf 123709085573325) (lf 139104127639757)) (node (node (lf 55528357437477) (lf 123158187999296) (lf 55528357437477) (lf 55528357437477)) (lf 106115557187741) (lf 414381199000682522) (lf 811059))) (node (node (node (lf 385055) (lf 3227941) (lf 385055) (lf 385055)) (lf 102816082649251) (lf 6778626117) (lf 7181475939)) (node (node (lf 2214797333) (lf 16107217008) (lf 2214797333) (lf 2214797333)) (lf 106114751766697) (lf 1053955576194228418) (lf 132506789159081)) (node (node (lf 6375596059) (lf 98966247473176) (lf 6375596059) (lf 6375596059)) (lf 136902151184565) (lf 679955) (lf 7584211051)) (node (node (lf 6641602578041397330052) (lf 125358687682646) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 9298023808194401697948) (lf 8389369947) (lf 8389492796)))) (node (node (node (node (lf 873787397950718084) (lf 141303956250817) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 26940786663461) (lf 131957099724906) (lf 26940786663461) (lf 26940786663461)) (lf 105015844126878) (lf 1135030266232520860)) (node (node (lf 1712273) (lf 3162443) (lf 1712273) (lf 1712273)) (lf 11611234469) (lf 118211393167559) (lf 128108474179749)) (node (node (lf 50031738740763) (lf 14362001415) (lf 50031738740763) (lf 50031738740763)) (lf 33538930286629) (lf 15906611405) (lf 129758144315562)) (node (node (lf 123705863954585) (lf 128654135607336) (lf 123705863954585) (lf 123705863954585)) (lf 105015911211163) (lf 14430036119) (lf 508967238280806448))) (node (node (node (lf 1368199) (lf 3350935) (lf 1368199) (lf 1368199)) (lf 128104447402121) (lf 106115557171361) (lf 123710025162959)) (node (node (lf 3557007381) (lf 3187075) (lf 3557007381) (lf 3557007381)) (lf 11879702699) (lf 128106595131529) (lf 8121032805)) (node (node (lf 2214830107) (lf 10200743953) (lf 2214830107) (lf 2214830107)) (lf 3422871575) (lf 16040714439) (lf 68727060930605)) (node (node (lf 6644097059) (lf 109963645616186) (lf 6644097059) (lf 6644097059)) (lf 35738221977645) (lf 598041) (lf 132507057660081))) (node (node (node (lf 1286289) (lf 3227927) (lf 1286289) (lf 1286289)) (lf 58827831877675) (lf 5033746499) (lf 141302345490593)) (node (node (lf 84023517438318590189256710) (lf 13422862408) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 62125695672361) (lf 12175328519692063703115) (lf 66528037642281)) (node (node (lf 12684894365) (lf 15033573472) (lf 12684894365) (lf 12684894365)) (lf 8120639513) (lf 132506252353743) (lf 132507057823917)) (node (node (lf 88255274378863047984037892) (lf 136352327729216) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 139100906021045) (lf 122610245001371) (lf 2031830))) (node (node (node (lf 1433745) (lf 3195179) (lf 1433745) (lf 1433745)) (lf 837765199746654370) (lf 125907840311491) (lf 811075)) (node (node (lf 101715094462601) (lf 16912523388) (lf 101715094462601) (lf 101715094462601)) (lf 7084346957107568115856) (lf 5167996997) (lf 1080992018976014504)) (node (node (lf 14966595743) (lf 117657945423896) (lf 14966595743) (lf 14966595743)) (lf 106115288604825) (lf 761939) (lf 7584210991)) (node (node (lf 8412526040113757855876) (lf 138552827412566) (lf 8412526040113757855876) (lf 8412526040113757855876)) (lf 1564735) (lf 6510321741) (lf 141304224653501))))))
set_option maxRecDepth 524288 in
private def p2466228 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1f5c3594b818f261c625bfc77716fb19f43584b7b86120c925acc48d16b12de60ec8a9496ef076434a4b73813e02743e887fd0f992a865508b5d16e6257a5bac21f0f392dce2dc8b6a96e31c8c3484b6f817a0ca25b6c20b0d652a865ae8aa116d71f744b74b6988120d025b2c1d906492a865ae8aa112922d944a783530b8225042de89530fca027c04c86bb0996166c58686cd12892d965ae863912b615cc2f6836516d12a865ae863912b6195c5b285ed0ae62a845b4cb6916cd2a8604e809b06960d64550894e96d3027c04d80990fca1aec2de8953099613342cd8471021602e42c64b678b8225025b2cb5d00c6017c31186390c412d7e088894096bb255c5ae809916be026c5b28111128216a44ab4b6596be255c04f809b01320204482805f118e2d942d489410216033400d8b690952132c5b34b6992ae027c04c8081120a018c4638b69091216944a984a909892da63768b678b4a254a5b2c37d16c716a44a04b5f92ae2d745af807d120a03b44a480d10136026403e890501de0c24058811306960e144a2820b06892d7e04d809900fa24145af8b6112de03b41be811296c3169c4ab4b5f80fa241405880ee96bb169c4b74b5b85c61e725acc7750d612d5e33b87250d252d56307880896a713dc2f54b518f061ac25a7c31106852d362a7879a96971e0c3594b4981ae2d1e2008342968b1cb43fb4b438aea15dc5294b418cee1cbc23b8690967f1fdc1d58332910f19dc39286d10d2120ce460883290a7214c03d483f910e136c41f88a6967b035c1a24b3b86120d0a59cc7110e1a140c26d4b37875a109a59ac36506160eb41924845908a017252cc4750d2120c64188a5896670f0c3fc4b31817a0c9a597c25f04ca17542e9811b024213642698a52965b19dc3968690913f22fc44f43f788d6143c24443f587ee019c1fa4ae58aca2b92556c3ed15592cae28c85150d452c965928b298c2e1d944024b2595762c92593c1a70c3219b2592c805100e18645564b238a3e01b430c87709643146c2414b1f8a36122258ec6bd13ed2c5e58987650ece2c5a58dc6a911dd2c6658987630ec22c5e533806d162b0fb44044b13900a201c1f58a6696231b04361899494cf18545334b0f8a7614bc3e84b0d86fe06a40884b0987d20cd256bc1610a3e2b5a583c7d315db0b143e44acf8426095a562c2ab00d9199640488070c2a292a118c8f90462199455c87dd11c216942c888dc95730d2c3f74ab78c021fd2332c23111f21f743f388e1158a23842b8834b15da232406888c3005200941aa85a50b46233446e88e9008e204c08888fd0cca2c3c2c645918d761bb4583423191f208c455b88d084632ae457688c90b222ae41188ac591b220842d188e884632ae457688c9046216461be87ef0b4a237437c8acf158908c655c80270046164435d8b09119a082c11845918b22163c57688c906fa03444618029004a16942d1858d11ba23a42f6881d11ea2c3440988cd11fa011c587c5f7161e2392586c02700461b245864b0f8222197c33385e109961334235853709512c36171823496171aec3738b0696131aec3778b07955223b2582c1f30dd61a92581c76316030fbc4034aff89261ac257ec1f30dd62bee3a486a495f30dcc5594af787a60cca57ac37305fa113242cc07b107e2162579c3b907252bb606b8aec95e30f7c4064aef826e0ea2576cab90b8223e2575c3d910112ba63ae806c95cf0fa41994aa98052009c5544ae58eba1f4a571c76115ad2b863bd8adf8cea1ac256ec6750d692b6e166808e95b312343584ac5804e008c35d86f915892b5e3b1806c95ab0eac1d14ad38f061ae2568c88910c722fc4314acf84162332566c18b08392196460886495970fa44044ac985fa1152563c3df07452b1611888cc958707cc37886a495830ecc3fc4abf8c8613c42f54abd8c72179255dc76700d92ae63ee88e0956f009c012830906512ad62b3867095670bf422b4ab186e60cca557c4f30bd52ab61f5806c955717c43fc4aa98cea1a52553c751100d2a963ad88049547205c4024aa187d2115a54fc3e9100d2a7643488839176220a54dc30b07720c9254cc51b00d92a5e23a8694952b19d43494a938ae61f6a53ec51114f92a4615a8266951f1aa4352851d0ebe01b2546c6a90d4a14742414a8b84fa1c82544c6770e4a1c32543c6770e5a1c2a542c6770e212a0e28982a300d92a0628985e894ff178453ec513100929ee238846e94f3037406d8a77841e0844520ca41001529d61cf85ea94e7062c2f24a71826e1792537c0d7068529b6105834094d7147c38c4a698d561a8c37781f694a3002c0ed8a5094cf184c0364a6587c6292a531c71b0e420abc289806c94c30b340e54a5f839a072a429c853108f017441ac835108d29763bb86b294b720c405d8a59905e002a52bc4f30e3d295605f8a538016294602e882f117e2112527c6d10d25293615183a094971d643ab806c94930f4c1d14a478e6e29161e187f69487126c276846e948301ec41988c110a528fe429807a947b11ac38c4a3b8d8a1f9251cc6d10fc928de0f28336946b1b144db4a33946228cc1ae835903e6264a2d6c5ad13ea170c4f145ad8b5a16c44f34a3386960ccc518c35306b226a2517ca2f14361af45124a2f8d7e1b1450c4a2b945628b62dc85a713e928ae4fe85a31425) (q (ReplayFast.packedGroup 6 0x20ea446c8b1114921c6458887080f722ec03d483d917620f241cc8bb107121fe45d888c906f22f441b487d917a22ca43bc8bd10ed217e45e885e90b722f442d4843917a210a43ac8c11141215e460887e909f230443a484b917e21f203dc85700f50176427805c9093212402e483d90960172005c83d001520ee41d800a907320e40054837906e002a631c51f00d9318633b8a9294ef00dc53b4ad781362b5a4b3c6c712cd2c6640c8b18905f009c4174ad38cfa2b4a62fc38517f12f2635e8bc896f30e145f74b278d862de22a8c81b164d037e01a80de85d3025417442e7812a0b9a0cbc093032d0666049819885cb025417241e1804e07820eec02703b9077e01381de893300e424c4479805211e2022c0970aa1008e01180448aa7025c2a940c1804a03025fac29f17e9317640a8bfc98b70ddc57b409d813a316a5e6c37317992c860188b20963f00c458f44a9808212a2252c0410949129e02084a68947010425144878062121a026c03b009915be04f856e8ad3027c2b4456d813e15b22b5c09f0ad5032e01680ca819b00b40664301813a0c0217fc09d05fd0c1604e8304860f027418341ab813606aa0d8c09b0361012601d8048809700ec0254a91850e2a420d6c09b0359039e01e80e681d300f407440ed807a03b2075c03d01d5086601f8218842b00fc10a40ef807a03ba241c0310905033e01680ce8607027418141ff805e07fa0d7c09b035d085e01f8216843700fc10d448980621222242c0310909122e018848a83fb00bc0fe41f9805e07e20fdc02f03f507de01781f697b7026c5ed4bf7805a2fda5d3c50f174d0fde01883f6905f19d433f86810016077c41788bf10e5316e14e830298b31d4c3524c57832a0d8c2134c5582ce188c03583fc989720646254c5389e21782628c5550989313e32185e0989b207c37a87ee98970f6456b845698930f645aa4c478dde1fba622c1a90ce5310e3a588069883068c22b4c3f8a8214cc3e84c3d8f9614d43e94c3b808e132a61cc4f10a8530de1a88a6e986b04bc2f24c33808e044a618c6bb0fdd30be38a85e8985b07c43524c2b82aa1142614c26d05a5309e23e846e984b1d4c38c850f0d45308e0ad83a2984306141d14c1f8aca19ba56bc80715ae202260ec74d0e9e01b260dca4b100d306613a83a090a3214403d4c1785460a025bec49316f930563038c1387961fe2608c14f064d303e29f85370e31213602e88b1109930360b2866a98171c8c3554c098e4e1fda603c3810fdd30163e585190fa1300e0bf84549803069c22948339066002a41ac2e500ba20d44454897917a225a5ffc3ab07412ff61ec880697f706a45154bf98df21fba5fbc0b302ae03325fac1c703f92fce24684ca97e307241d04bef808e04425f6c5f10fe92fae1d587f697d30a7c1d04be7841e1a043594be589021a9a5f1c27d07412f8623e86a297bf0b54100825897bb1a4c3ce86b3039a0b54100825097b705e40aa81ac97b3068409a818c97af011c5864bd582aa0e8a5e9c5ed17112f46277846e979f208c2b387d0979b07cc57b4bcb89021a8a574c3a907420564531476b8ebe2ba23b4c76900d61daa44cc8bf11312f2633a877b0d652f1e36a8b5a978b0c442058392978701a4033876c883717942f082af02b229f403644198836022420c4bc1933628444e282e3080a10925dfc2cb05012ef630b861900d92eee034806b07e52ee62a787770d8e1c9c3cd4bb78d7e1f925dac3370666058c0654bb38cfa1f6a5d8c9c90766276a546ca8d175f00c43544bad86aa0c4420083409757079c3524adb807e2b6a428c8bf10a12e9e23584f69743169c0304b7386160c92031cb7300c6018430785a312bd2e7e39687f492c71af4348406392e62a8404f809b00be018c311867100c2163c04f8099120a02042f6881d12d62e7c4a98ba112c62e9639b87f497431bb426684cb08fa12a25cfc5a500c3255c0308b6a96ef19d43618b7680c3255c5cf80611542027c04d805f00c619c4311406180c22e825d1c67d0f062db2030c06112d6017c03183590c46208c4a74ba192e601844b5805f00c6188c411894f0bda1fd4599872312921f9435f86cd12c62c144a24b5f83e61aaa4b3c6750e6e2962030cb5f173e25cc3628797013e026403f8061118e0204031859f0f261f941ae89450b7a254c26284cb08e21bc44b184890ee628f4596896696bf1b1404d80990fca0d2c1af8b5e973f2dcc3078b9d8b72257a5b9caa1013e026c02f806316e6258c30e86210ce2205c5d0881b12d625bc4a786d1172f0d643f24b918cea1f6a570c6bd15c12dce02f80630c422a8404f809b172e2e744b78b9f12d62dcc5ca86e91722257a5cfcb9f173a25bc4ad85ed1746254c5d2881b129e15cc3628ba70de225145d4c36f0fc92e9e04f809b0132133423885c11282163451d80b90696044a5d2c05f00c618725d1cb9d0b7a25ba5cfcaa1013e026c02f8063173d2e864098670973b2a8404f809b00be018c5ce8b9f8ce218725cec05f00c6204c30e4b9b8fce201a5cbcb9700fe02043c94b9989ea1c7a5cbcaa1013e026c02f80630c3a2e5640b8670972725141bc89489723170c4a94b8f8dd21f4a5c6c6770d252e2e3eb834094f30d0c53c834090ab215403d4b898e4e1fd25a9c01b026e2d4a5c3c3ab0ff12e161dc87f89707) (ReplayFast.packedGroup 6 0x267c65389928ccb233c4a28665069a264c58b8b19133a268435e8945119e17fc2078665069a264c58c89a1162e267403b88cd12860c2c6828ab907260e4408b81730d1621145ab884b04d206ec1a44ab9919e25141d5831f1012201c5ab86151496267a332c5ff081e233c4a2887f13262c5c58c899d13421af44a288cf1632268458b899d1a220c2c3458b7316ae0eac332899e90ff0eb40c884268bff233c4a2830b0bfe0a141da8a67100a21945b9834b18e630c4391828704be1e744cf874b134121961da88cf128a0c2c0ed8289133a0e4458b8405132517fe68686bb1572242c46788cd128a250c2e684d113262c5c58c899d0a171af44d044d19a220c2c20283ad10ca10941c9839116e60c9c03c80a5036e0494433886910ee20dc43f883d03be11cc17385ff09a21ce42a6850a9a1b233c4a2830b1a1a0d344c98b17133a1f7433a89971a2b15c43ed4d13996a267a686c8cf128a34446868b7307560eb44048807132618545258ae3162e267c4d08b571339344618583b71a1f02fc1934d0d921623344a1830b0b9a1a2c4c98405075a21941938393072201e405d81b7024a219c4348877110620f40ef8b4104d11a2e48588cf119a25144a18b17163226744d081d31a0a21144248d030fb619e433b868b106e267c05d8ca70bda1632432c30b080a0eb41c98391064e10940528125056a2192685c17f08a500fe00b8013007d342638685030e21341e3aa86aa9a0b1ce42a6879a99ff076434c4cf98ef6289a20dc8090836201265acca70c26185465a4c9d8a722e9a0cbcc9d032e26c43ee85b9137133861058b68832f065c6708ce59426266c1b48b4299a71b344cd4b4393361c1e36687e485af0da436c87e4832f327467f85b9032d0a6e30185ff108d07561858ce4832f065c67c41cf839e07545a1419786160e343ee88f9126e25b450485730bde189c3ed85bb0baa174c08d8121023e133c0cb8a1b053628846698751100e201438f816705420b2c30e827f0a36071c355429b88ca2cbc34284d309ae1c1c4198831108a28fc1da81d505ae0a6a0cbc465192a19dc33d8833001621b445381970ca613f429284dc9a0715d42bb88309a031b6c54b4cff8fba33f62dc89a28afb15f441b4cef99de1f9267dcc970fc933e63ee8a2899e71a9467989d699ef1a0c67ac57b0fb533ce0e68b3499e32cd4677c229084933b60e686a699d71aa435182ad03ed33a64d18cc51449339e171842499cb0ed4671c1d5064933863ee8c9c99bf227c4224ccf804a009c1944c9d993a333c66eca1519b7168c4ff4ccf999e28aa669c7510e3220144038a7d19a1333e66789f3135a27d42b9830b19b6334c5d989f899b71bb466bc5b713c5333e6678cd719b3168c4d84cd799a60c2c66ac5710b462ecc5074cd38ea2201440386a30a3633460b3861c999f1bb4666c5a30b4a279a665c40b069e33261058c90998f102c5364cc585c60d842124cc387061fba660c34f14d932fe2058342997b1d6c65dc6e70d4932e618887da996f04845294cb594962ab4403495b92b6005c0098015114132ce18587da9963168c5064caf938a32b62d189c0993b3274655c9b11953168c4d64ca7900a20241f68a4a993b3274652ca0d0b4627da64ecc9d0ae6328e1858b90994329f4237851d0a36201264fc197107a21ba64eca011937168c4f9486590ca28fa64ccc9906de0d944c74c9993260da44d44c9786ba0d4c4c74c95875a2462649cc93140218bc4fa4c938c4e18a44f94c9186220d02647c5330a7a132a646c27d15d1322e2a6854910a532261af835d12e9321e16582cf0395321613e8c1d0e35320e60e87189903023429c8721121a09fa63fc53d0a7211ba63ec18901d931ee29e84a8969719f45a54c798eee1c2a63bc185027131d633b8690964b2c9450f872d14312ebe0178bae98e7102c1c84c718a821e4c637c0890c9131b6017802d066d31ae04380830c9131a63d587b50e3117162e28c690b8617244c14c6993ce171c4be45c59426262c2e289ee98cf06240774c658daa1b7c50d404d813201325fac35506ae25d2592c7270e6e285a49ec301055224e614e871a926b2e143fa8737136524c60348138925b1c64486877292531aac484c1c71211249636f87e49243076454d491d866e0cd415581f892330c2c1b08b64922b10041aa8424922313cc237490d8e320a8c3904909853e07da482c31108020d54536490383ae2a5247bc81b1649007e47b801e91ff238c48a48df91b62442463c8ff121923164758908918723ec48248c191e6240a45fc8df118522f646988c09177232c45f48b391de22f2458c8cf1175229646b88b29143239c4584895918e229204ec8c5114100ee015803a8043008444a4091805e2fd2047c2bf01390136015804c809300ac024404b8056012a011c0910066008a00bc017011d005600a808e8027004c047401f926a007a48ac921003d244648c801e921b24f400f49099252007a482c939003d240e498801e9187247400f48c19222007a45fc909003d22f6496801e9177243400f48b3922a007a458c925003d2296482801e9143240c00f4085810a007a041c083003d0106020801e807f00fc00f403b8076007a44ac8c3003d021e043801e807b00f400f405d912a0172005c8950015224644a889090f7225443d483b9162))) (q (ReplayFast.packedGroup 6 0x34944d14d2b8cee1f6a692c9a106160654692899d0da233ea473cca70c32239a692c81b119e25146af8b17133e35c44cc4097812e02543d04d178b7a27aa55dc765157523ce5508a0511e62c5a674c6850fb52a866af8751005e00c435541e183c2026c04f8aa10ce5322e2de89ec832f065c6b48c8b144a359c4ef4c8b9ad224946b489dd080a322c5d448e7994e306c1f58bbc83c3026c04f867083ab154400688e70c1e35cc2f281a10271065e6748d2503c20c2c0ca8d17032e23ec4b7898b035234ac4fe8d73141215cc0ea4d738c1e18e43364d2b832a065c185857112de23ec0eac7db03aa357c5d98a208cf3011402e88ac83ab25b449b88f9143631940ec86790cf633fc1a781d494b70c2c1db8d2a83ab0c2c0ea8d110652296c4224cff88ee1ce467f4d5f954e0fb447b4d1786160d9c2e080bd1abe0ca41d581d91436345c5538a09144235c62b98bb29adf1c943484d6d8342114a6b5c6e30fc9359e2028d6699d333a40ca4d6986d20d844ef4d67875a339a6b2cc951405349651283690fca1b345124cf18f420eac16a844c99d3102c0f0881b19d20da43f283690dbe322a674c9df075a33a2645ca2519e227720f0ca29144e065e1b48924832b065c26881951aca078464589b099cb0db46724c8b903e26a45c6c60115812dd6303868b877a1fe20f0c19509a226dc6b289b1131e07842d58b8c88c70eec117c73f0fed07864a3890f11a2102c3bd86c90d160c446b1820b0dc21adc3598c910692118c1ad87dd135a037406d8497107620cc43c8841147e078401182db045d1b865e4873716ea2a521d7c3bb0fed065626881971376359440a8811136e263c4d489b11a4a263c17181950dc2153c3bd87a0832b10144c782e30856064421283af076206544a3890f11a21dec36487a10a9a322c423884100460824119419586da06542154d6589a20b644dc4d638d0208143594d2788d6143c2424cc78b8626aa5e0c269072113460cb8cc709a223a44ae899b178228546b1881f13ae1014693407b80f60662693c36107720c2c6888b850726109c2fb860902da349a6b1c4d1032e331c5e08a151422102c1dc895d11d20c2c5c287f707260e446a185f70c12182c39187270e6e0974500883d109a283c5068d3190d2221452b871f09d635840e6832b0176161409287db00ee07060e08d309783266c1c688151022275c1d683611781134669684d09ac31a9435586ed0905357e1b38b309abb1e1c24886b08d170b7c39f879c89a3331c0cb8ccb134a1a2c40a8993075a101448588cd12860c2c1c8825d09a226642b985ef0fb6174c59784cf133e1c7c3a88675133913464c9890b119a250c2e6834d09a1356e087811102ba06ba268c30b075a10141c88b7310fe0a242684d598a9e1dec3cd4d57913612626aac5b713a134be2d189d2998b0eb46624cf38a6e13da437c86f0bc1331e6638cf31a5d354e3a486a29a5f34b45094cf38b7234bc4cd4cc7832e331c50a899b14260da43f286bb0db21b7c5068a110eb620646794cc78b72268c1a78cc69aa31aac6a5c9090e3d331e2dc89a30616331a2f9c5f31a95353e5108677143533c61d68cf09a9b152c394879a9a97046c2ea486f830a17a203dc07b10dd30461858c109a931d444064c11876e30426a3c7510d55351612e871a9a870eec3fb828d072134fe207840d147d240e3a18902997f0c4465f4ce5880a33920cbc197195133961d98195084d25264a48013002e005445e419799ca065c69f8a011a8317dc5c24d3f9a5a065a480c1610225002e26e88a700ba24040054d3d82e602a40924d3b8d761aa269cc6750d861a5269bc015116134d600a88c29a671f744aa4d318e1209a2693c30b03aa0c9c41e80a510d20492672c30b032e0ee42058d2d11d225746728d2700ee1f744fa85711a61349e4cd85cd1a4d34c63ed8b850fee0e44304860b0e120704146884d110a09a2693c8e912ba0d3c18583b91a2207545c283930c12349c43188449a5f0da45a18a129a5b18045c24d2b817e0caa694c7dd123d349e1858d11064e02ec0924197832e32a64d882d9195226e2692c3551351348e3bd89b6997b03441a14ca98fba32a262bc809100e1d9c5334b8d8fba26b216cc5b91361065e0cb82d9142a266c1c68b8d13ae0eb41b08c57192a2dcc50681cd197a2f02677c783141d315e4cd8b8d13ae0d841d68405142633bc59a4b8d92be23ac58b8a0d03b22c645898cb514221c8c50786d517190b6616c8c569a4315d42bb883299fb072413f4c579996269216cc2d9032d0ed61d68c5685b30ed467e834f076a0b6467e85b91a2e348418583290b062e42690c1d90b72345e47d896f162e286a405cd171015347e1d58d1d822a0e4a16cc3b505b233f268dc4710d550b662e682d90b72277a16cc1d51a220c2c6678405075a21fc212839307222dcc19382d9036e02ec2dc8125126e219c4348837110621941344d198d5623ba68bc3ab1a270e4c08a85e4876b332c1da4a9d824a2a741344d0d8fba27ea639c77b13b930c64ed877913b92ae630a8b1490cb15d434187da8d1718a4332c7dd132d17fe139871a876b0ed42ff8993069a0eb4202890b119a250c2e68b7310fe219426845ff919e251458c89a10ef2344a1dac8cf128a0c2c2ff840f0cca0a141da886514ce0e445b9825f069a) (q (ReplayFast.packedGroup 6 0xbf417d88070eb607e41994a51801a20641f48ad708ad23ee0b288e7866a0ce41bd81f891c7059419a48db8b722312450c00d1141235e23b847314a1234e0d5866e9143206c47341d783ae074452940f58f4e19ba032c6e1003d00c6228844d0f862092017c5e1005b150438c402b837a06d41924011862a15dc3ed400f8146294a006c00d001e004401588d301ea0c444528dff118e00b401780310672235c5c34031801a003c008802b11a603d418888a51bfe231c016802f06720eac018801f1a321fda018c02b11a600b4017833907560034007801101ea0c444528dff118e1fe401588d3005a00bc19b803111b61024006800f002203d418888a51bfe231c63685ed0bee228458d88fb06f60df440e88b11176082c032863911c637ce06b834680cb0044006800f0622229401880650cda37cc0d54b1b98da2c6a6ffc02d005e37ee1ef833881eb03d4018840911b503d607a8c6d8056234c1a58c6c9bf317dc3fc40f5868600ac469803111b600b40178339075603d42134ce38a9e1e821dfc3bf19c537de1df83251be30a3c2124deb8b72230a6f4c59b098900ae01888db001a0044007802b11fe0d343ee88c316372c6c3f24b3784f61c82477c2d10839232e1e1840906120d341928341043e2cda0cbc5f7166500ae477803111b61024008800f001a065c465858f00560e144588d3b86120d345364d0f840e0d0259bc3c3084923be008800f001a37c20eac3c11a1d05ee1a68401166d00ae016802b001a043c089817b01dd065e0cb81d491d70b2c1d441978fba16a44714031806223ec3ee88e30b4616a44758de91195018e40f86f30fdd00c6031802d005e00c446983d3067100c6008800f001a065c45882d711de00c40178d3b1af1377640c88069af30d4c3f2422f879208ba46bc60111d5065e008800f001a065c6f343cf879e224e41e8892832f0dfc6fd85b911d5018e46b8d7900c607544658011001e003446188c71bd622f42dc88eb0352206c016802b0b4e23fc089810b06fe065c018802b0022003c00685bd117e159c6ee84c483ab003400780110b82230a031c00d001e00446bc88c700c623ac2dd88cb005a00ac00683830fba044c087819d01dd018e46b831103aa1f6c007800d002219f446080630cea23ba6f4c3831bf5075640a8011001e00342b8857311fe228431c81d49af3235c6fb8d7911a637e46f488fa9bf335e46fc88d29bfb18243fa4df9805a0044007800d005e0cdc1ba8de69af30c441dc8df91af137ee016802b1b2d37e6016802b06960d446cb88ca9bef235c008800f001a23ac6fb8d2d117937de0168011001e00340178de9066e230c1ba85c7117510b619b842d0671117622e84da9beb10d433643cd907a224c1e64df3826a17926f8c5a711852c6e018802f0d761afc58d4def870604226f4c02d005e37a2492c35d124937b61ec83a09bd700b401783e9067137a61bb83369bcf170445d4de587a60e826f1c2c5060121fe201887e829310ac0a484249bc3074c6904d19806200bc68c4ddf84f61c6a07ac18f01a200b401580f50216232a6eec59b0ce1376e0c5818507493766681887303b9375e0ec83289bab1dec3ce4dd389262dfa6e8c74b0e31373e23b8dcd88e6294a68cc7230e6e34626e5c17f035d318e19a8333100e202406482ad18c537263aa875300d9371e03480670ee1371637984cc9b87125424b8a409b830fbc1f8806c9533201c40283ef07e22a62562c807100a1a940b38ac49b7f159c2654dbd88d212a26ddc5670ce536e60ad83a69b6f0e8c1d482a107f936d61d182a1075136ce0bc866a9b630ae40dd82669b5f0e8c1d382c9182d36b60f986a49b571a4c6d4c7d70649369e0bf81aa9b4b07cc3aa875306660cdc0b1806c92bf257c00a801311890c3633d830d0fb529460e98a5095530f243a187f68dc31dec35e86750e6e2a543488aa917921b843fa87f7012e1e7414a81b50a0e0adc0a88847109a222c43c82e5148a07726d1c7dd12d936861ba8af69b3f06040734d9d8de2011c2644a5d8cfa29726cdc69d0d3e14826ccc015002e00f26cbc1a9022536562df89ee9b2717242d989fc8b6b16d44f14d918c5e27da6c7c5650ce5363617d84529b1715cc2ea4d8785f61f3a698c817101119963328d7b1342102c6c389a3119a250c1dc830b170a1fdc2318391072617dc304860b0e461cdc393825d133220f4426899d1a62267a6c3c8cd12860ee41858b8508c60e44304860b109a21e464b8d869b1306dc14482689b0f28e419281b70512077a6c2c6d1133906e60dc81de9b07169c4cb4d818d9235fe3bd809682a7046c0a94d75904235d26bec5a713f535ee332834f07720c2c6bcc3270b0e2e126bbc5a7126d088e1b48a9b0816324411187e48ccb06540cb8ccb0cca26926bac1a90cd9233e1b18b308ccb233c4c9834d0cca233c4c983ad080a0c2c1c9839112160c9c5b980a5051215c441787da919f0c2c3328813119e25144738871133d359e259846909092a8636a8aa09a4b18644044b578cda19cc299856a954307645ab406390422a843a8806310092ebe41081e10dda2ebc47b8619162921c62b88bb2832f06543268197134626846928993193210141d6830b166a0c9c51c83910726109c0db8289028205b407b81df033221c443c4d5f8b7a2652692c197134a) (ReplayFast.packedGroup 6 0x6544d34ebb8dc226da75cc7cb053a0bfa75bc05f0cba069c60e87ce9d6b02ac0914eb384ba1c32758c53d15b53abe2498ead8f062b7a755c05f09e613ac097813700da29840424ea98c762522753c78312ad3a9602f86f30ace018c334838307020124751cdc51d43132c2348b1e9d3f124c3608ade9d3b1bcc2614e9b8622269a5a3c34d168d396e4e589c71cb6264274cc0670c453a5e4e58737138d3a5605a81389d271b0435e89ec92cf26dc4b389aa9b33017c0098d9892c719d44b14e918c0217dc5004e8f81c6033408944b9896a12e42904e8d9d1617ac2f0815b0a2e188a745c52f0a1a15b2744c3f70bd617840ad851b0c453a1e0c78b78836306bc0d8815d008e043a742c6f909853a0e02f8015002e004c4634e81895239fe26484cb0a2a122273ec04704b539ee02382589cf30b3c01f4e778b7625fa01fc05f007d396e39b8b269af708746bd44d1863213423c8c3571cb51e3e02f815700d9187e3c7808d0f21186e30d80690c3d38163eb8e049c731b4c5a641d7804e075a46bc02711ad370e01c8dc28ccb0c6433241cf804e073a270c4e11c7138c633b8e30877f0d841df4cff8daa33fa640c54119012d4633e8b5092071b0c4814dd38d8e374a52cc67714b1070614681c099fb0b1c67e409f8a6e027a44ac1c71129367e05a8d9e9ceb017c00a8013002e237a56dc05f15b500fe00a803e9ce707dc3554e7188163242737c01903da2ed25bdc34d16f539b61a5833296d70fa46ee4b5d92120e8202fcb5d00be2daa735c0bd06a20c9a734c379066d399e1dc87f6956307cc5584e55881238025d0c81f1985224e0e381f887a3224c1e84ad995b213125cec27d0e352e4e00c80cc969f10045a74b6386120d1233dc67b036a1a4a02fc05f17392d861848c36953337146de84ca85230a4417349738cea1aca4b7c1ff039525ae3968677168a1a4c1d581cd0665256e39d884492af19d43618b6c92a71d2c406494f8ef22f1a0f0c25b04b207140fe409f88da128a04dc74b1009026610d825081030f0c03fc309064d01f600c813880bf017c4a78e5512e62d8c04f809b00fe01f404081e11042208c4b7896b0b4e2e842de89570cd62d844a9895b0d8a17dc2b980990f030d2c3f24099813e026c04c8113022202e42cd8780928b0f1c030c60b0ff1017e72a897316c6017c4b7809b013e169c030866b00fa01fc0408b6112b617dc2b9894506b21f9459986cd172525162d38957013e026c04c8113022202e42cd85bd12a61e0626284710b19017e5b18e5512e6017c1be87dd0f01017e03f807d0102252402f83851196251202fc09b0132017c08981110162033216ec2dd15312d9e2e987f5099e1c8c38c4b6396c62d9a732c3570612396a731c1ed06712d9e4ab8b6716d539861d987f69cbf032c19c4e5583c2204c40b8e5512dd39760e68a949cb710245374e5989e6178272bc4cf0bc12d8604f809b16c219aa72ac81b129e25ac729c35914752d8631c8b609ca30cdc0588bb49c9f0a4c2124e4d826e0e9a725c72d0d25392639b86909c8f17dc3fa4e458c022e2252cc6d314b1390e09b85e89c8315e43ed4e3f97e208523c0c09b013201f471e42bd88221e0416d8207057938f60898111016203ba71dc4cb1b7a133271cc75308fe1c6429f846e9c6f0bf43e54e3587da292a719c3df074138c6392870a9c5f2e8c4e44e2d82ca2c84715c01b019538a613e871e9c430cdc19981631c41389e1998e2587b60f740364e23866e0ccc35286a902c61474710c2af00d9298638982ad14c22ba270fc27b07420b4438d4e1d874e177c38f4e1b8fea1fe439e83bd108938661d183a902ce0a840364e1786f60df40244a598e4a29622bec51f02ce01b22bdc57b0af938560aa81389c27383c30c8bbd15c638461f088069c1f202440283e315c5383652583f1101136a66d486949c17159c3344e0985fa1f4a703c567104619ca702c011062620da701c05d11721d124a0c941002a005c00988ba9c030c241a683409bff33244e04a9985c2214a006c00d153137060068dc09b3300346cc4abb801a2aea6e4c00d1b91306e0068c1a9b4b00346d24ac5801a2b1220dc00d0835315e0068c56996b003465a4b13801a2c4a01fc00d007d329e0068ca6990b00346424c8d801a3232042c00d010931ae0068c6a990700346414083801a020a01ec00d0079021e0068086808300340204c4b801a312a3b5c00d0ed52ef60068bbc95d300345744c1d801a30725dac00d17692c8e0068b2295c700345714b17801a2c5a47bc00d11ed2ab60068aac9633003458c4a67801a299a541c00d15052a3e0068a8e94d30034534406d801a01b2531c00d14c5292e0068a4a94cb00345324de78a1e13d268cc2a70605318e0ac813894a316843ef4895853e09fa2e3c5c7102a230c40d88da8b8f003452883e9010a171c44a837306020aa4403489587d22b2c0068895066a059463180ca8b8f0fa4404800d07d2346444a85c7183629444038abb0a3e1db415683329a330ddc1ba8de71185171e00683e9112a019c68c845706ee0dd446188bb15962ef42e388c49a330fa40b0880894a30fa440c8a510ec6201a528c81907d229444044c6d82ba114a528c00d14a20dcc44a881907d2201c571875b02ca07e419c4b1b82c206b256bc15b0275294640c83e914a2)))) (q (q (ReplayFast.packedGroup 6 0x3f1e50e89a516ee26ea7decf9d011a00747de86ed0d3e1bbc241850f1f8d3f3e4ff85ab14293f365a58a1e9f9727c44ff85b313193f2624989ec9f8f17a41cf8fb69f7b3e7400e84710d7612241fb848700d61be47de4fc5944e288c6b78a1c9f8719d433e8a169f7b38a42f4839f1f7607340ff8af11f7a3f065138a1d134a3efe1058bc89f7b2c9434c8fb89f7702347db4fb9942e2e8c4ce4fb78432072a7d8c2f70e053e767d78fb10d3e3e72314c9fd0c52284a7dac2f705613ec61fb8fb09f67203440283d910593ec62f08faf8c863eb631d8a2a9f5718045064fa986660ce41bc80ca9f4f289c5148a23110e28727d2c9fd1f4727dc4fd888713f13e7e7cf85a31f4316a44c14f9f9cee27d27cec08d1f3a1bc410c81cb073e17927cec01d0906143c2f04cc79362331c4dc4f9b937226dc4d98f99946228e27cbc16102ca3e5a59ec20b16793e5e00b80130076366408585c112813e5653b83409f2704bc3ee85e50c7219147c8c01312be16e469a4f8f84ea3e3c036812f157e09ec13e87190bd617a439186390c8a299c00b80131d062adc4624f8f84ea09ec13e806909d63e3c7c687190ea6147c52585e9026a04dc00b8e8300cb01944594f8f89d609d43218f8f14d63ce27c7c4eb04ea09f455f86430a7e04dc79c80870a3611ba7c6c06d09d6320a7c5c71b0e9a30747c4ce251dbd3e1e0c3818107513e16166841c9f07060405a80ee9f0301a403583fa9da3208c7684d258d7e25ca47bc81b1a4a23da6c7c8231b1d3dfe28a851b0ce53df63c5878d1b313dee3e787c9057e0a7437582fe9ef311ec2638f778a1a11ba7bac06d1e763d127b9c5111c513dc60f7833a996f046c65b4f6f90120fb455d4f6d877230227b5c2f104a13da62e085bd12f93d9e2b586729e530b0c3e74d31900a3ca46984f658a82062c16880149ec71f443e482a905fd3d8643b88489ebf13cc7784f5d82be06aa7adc0170026005447f4f598092132a181c25904ae0a941814f5793d227c45a289ea9eab0a941804f53809a04427a8c1f51c421aaa7a7c49f0b413b9e31e8ee69e9b1e3417987cc9e9706a40864f4985820c02611c51f102a308c2298161149a01b2611c51f0552308c0364f478702113c22882f702c201b27a2c0c906693d0e1ef8af1066a03245714f418fca169c2dc85bd13ee28344f48f4106ba26727a0c34b1e820d644ec4f41808e2c340d480e5186603247a082f105ee3664036849f0c7e156c262851b0cd53d060238b0d01c606a461980c91e86034412882011e8211341e98ec1138d3d0e0f781e500da22cc2b0849d08f613127a0c047161a039456d82cd093e156c20f84cb0472368279fc5f70bad3cf63e187b505613cee1f383e500d93ce62f285e1025e13ac036400f881219fc0074a798fb619fc53c4f3787c2306279ac35f06b225ea6d3c6731b4e19a2007c3c3069a0c241a08343166629146fb83270056053c284800e9e671b7c3cd4f3187d20ccc4038acb055a147c3b64f2f83ce1aa2796c1e506653cae40488051e531d846e04f2780921312792c27900293c8e55d880c9e431f043364f1f874e060c09d4f1d87ae0f540364f1b87c60f840364f19901220141f18aba9e2f134c4294e13902e384a727c2991c9d37c614a8df084070d54189820316d13c5613883a09e270d2c19b8c969e231c6438f82cb0f1634da71ac6bf0d9a267202fc05f1c69298602f8a608afb017c2be4e1780be385a70cc05f1c31388602f8e209c4f017c7134e1380be384a707c05f1c1d388e02f8e229143017c450400d80be00326e0c05f1b812aee02f8aba91e7017c4794dc980be372260dc05f1835369602f8da4958b017c562441b80be106a62bc05f18ad32d602f8cb49627017c5894ca780be329a642c05f1909323602f8c8c9907017c641401580be0052009c05f0025005e02f80169897017c625476b80be1daa5dec05f17792ba602f8ae8983b017c60e4b2380be2c8a571c05f15c52c5e02f8b1691ef017c47b4aad80be2ab258cc05f1631299e02f8a669507017c5414a8f80be2a3a024c05f0091012e02f804a80db017c0364a6380be298a525c05f1495299602f8a649e1f0a641e64ad7874e0e840c18ad69e1b15d42bb8a769e1719d435f86909e130d9451d48559092045c42a4e4b8cee392a783c2ab03f93c1602f8dc1100e3c0e15683389a6b017c00b8d349e03017c0f98dad0d5214747104eff8812277277ec66d0ce2145c2b54e2580be389277dc16707f13be6064837506693bde3008b9e8f4b017c525871a81eb1e9407a4d3780be005c69b4ef580be37043ad8bca9de7056c74a4c2183163082778c71f0e320b2c13f48a580be0054009801711493bbe164827e9ddb017c30986151b82306a706c05f1c1a2012775c05f102a32d2774c20b0d9e1ad2626c381189913be00e84ef05013b9e02f84eb00da184409485e49d2b060474a47bb8cda1eec3354ee58e4e26d2771c18b1dc3060c2f24edf825e0e9a76ec2750e353b6e3c189b49db31bdc73d4ed7808e38f2754c18b1d513b5633e870a9da70f1417084249da306a43384ecf8dee1f4a766c2fb08ad3b2e0c5866e9d93017c3e587c905f615945de8aad101d3b1e0c380b695332a64762c05f04960122761c38518653b062058311069138560c080b51c293afe2b586689d7b) (q (ReplayFast.packedGroup 6 0x3eb6460801f203a22c27c8c24701d21a7c218907920da3e44834909d1f5a428e46190a18b4e23fa7c8d0690c72190c00b8f90a13f236c4615079811a0b241618ba71c8617a4042839b025e11fc83c509d802614e47214fad9f5a005a84dc8ff0b6222fa834ca7120ce1782218c41920d210c44024f6d939a28845148a251eda26e2834c41920da03a434f841f011a2e9c83486e70dde1f742f49051085b10b484a50759ff615c483a509994462e8c4d250978c021fe284ad0951fba26b284ac3090cca424e4e48fef17653f764d38fdd136941a6836841f011a2e9c20c80e90d3e17842f49051085a41a43ef8639211d424667d9026a11f1aec81286f1198e35e4839ca2120e628a2834c6bb0dd6409431c9068a11b27bc845c5a513f941a667d90689c5f38bc4c850898ade150a843ca2b0c7642162d38f5aa04f273481389a29beb10dc6fa50838a1e11ac2415081939e26946bd89ba9bff37fc4cb507f9422283c80e899aa0fb3cec19c507b939a26e41858392a0f30ac40365077938219944d650758e4e27e2839c9ef14262ee45125071944227bc7f089fca0df274c4e88dd313b941b60458ba7203141ae18583ad072541a64e68a2113fa26e41858870a0cf2e9c23580869d5f286c51089ef1d5e27f2830c9bb13fe2d844c6505393d227dc2d98984a09b0de419a4fe9897614542b440e981d20fdc7f485e9073620327f4cfe907ee406412384710d76414c8309033209a005c31d904aa09b11c435d904d090d4196009801ea0c716dc4fa5061848e03a47f4905307ee406481d84710d761bcc37a84870916005c03585e10c8615040fc87e70f9e0bfc62d8fe71f8d414e1fb901908e2414c23886bb20663ebc00b80131a6a121c82e86f706ba34da829c5e11f5e005c0098d35118222cc443801ea0670fdc2f0501d841629727f4c0e907ee091c168841505920b0c2f485e1026e0e6c0978085101a3fa280bca31069a277a7f4d03b08e21aec7f4847b00da0ac40e6901d209a3e9680b8fa4a03b1bcc37b901c9fd31aec83090631f4a1aec37f90331f9207347f44fa5a0a63e942d38d4ea0c718e482550618d761f3c3f388290c723f6c82fc5a70b7a278a82ec7e51fb503a607483f72032107a498c9310bd1416e2dc89c49263005c0098931091141664f385a513e903a6074841908622c4a82bc42f0ce510c6218880ca0ab20643e750539f4a169c50d8a211ade289280dc1591d2903a604483f7048e17a481e85e108e21aec07484192036413637c8f64a037022481e84bf05860b34046903b08e21aec80b8649209a1bf480d81cd04a1413621b904ca0a302cc80850179f4e2c9431c8fc31fb61a448104fdd862221c2074c089207a12fc16182d1207611c435d87cf0dee1bcc7ed80e9203e10c47ee8195202e269a827c0b5209e367a074c6bb1fb64104414901d0c72197c0e687e5069603a4088891d01662ed2074c0b501d2413e8088112a09b10d4339504b9f863f145928feca0932c943fb50478dc22892822c5b91429410e2d389fea0833f6c81fcc990fc940f6243848b003624c281dc4bb0a2a122a810c5b914193f767e184710d761c0425d8fdd0666073481050398a2a1f3a1fcc06900d60fe281bc4b308d2121a819cfc30d7640cc37a8fc5164a1a443fb903593b20f0c4d950339f8e3f947dc4feb93e216c44ff4f9d85c6276252fcb2514be2872123cf9d003a3fac123869f2062005409a818b0bc62e9c275827d09061c6c3748792a0630b344b7c2770395091e7f58f9d003a11c435d848907ee121c034806b0a2a38a425f85e10316005456d8277048e1be43798f6515e225ba7b2cfc31f721a445928a5f94461c94513424783160054161841504ee2b6c00c86bb14be2bc406681cb03fe091c37b8f6501de043c815902f93fa40b62d4898aa0573cd43f24f658c7217a4416839b101d297e7148fc30d763f6c52f86f70fca16e42d3834b1f4a094431c81cd0d2a283252fce291eca297c80e50299f86408634a8fb89fd73e74810869f1fd62e9c81180150316408c7708014a04b065467d89cca0470b44164871a9fd73fac812818b2045409e6bd89b8a04b178c0949023802a2b6c16481caa043007424483f700d23faa80dcfc32035407e41187cea03b3f0c35d86fd0f9e20a431c901b8d2a27dc2d38fda9fd73fac80cc18b0306178a7f5c0191fd5405e268899105ae271a80ad015032a273a80ac1952027271c37089caa023055c09c45ad8b5a27bc4fe85ab1425403e0f281caa01b2d2c5114af386162bca805c9ad136a374c4d55009a00240242d3899713fe27e480389d2a013268c4ef8a211452401e17190058eee400e393879ca00335f45124fff821e04440ae80cc9ffb19f43594ffb8ae227ea7fcca29144e24944d24ff78416266a7cecf9d1feb0234045841e9fe726fc4e085b312f13fc6556880c9fdf15c44e04fed8d223eac3fa4feb827217a27f4cfc30d2a3f8a7f3cfe31fcb3f0c7ef4fe3942e27dc4f48fe189262d427efc695165a26d40ec899e9fbb10dc21987ce9fb7288450d8b2d14513f663c18a209f7b1e0c50b4f9d9f7a00747ce8fd78de61b9c2434fd5969628827e9c2ff10521f3a7e8c6ef1f6d3cb61bd8f2c9f9f3f3c4f84ead9f862c947568691142e27dc6e989e89f930dec1994ead943e28644fd8fc91d59) (ReplayFast.packedGroup 6 0x44743d74fb198a6088423e869f085a42ac857846b01d2146c35d8fe921e218440368fb10fbd448616482c305613ec631c85eb073e0e6c15882c31f62107288fc72713b943c63118165215a331c6bc90f49fd3088434f842d18a642ac857846908d603a428d8fe90c2201b487887af8bd60e7c1cd82b10f8a1eba7f4c22101d2146c2168c5308d642ac857847d0c4604bc2f58fe9082a005c88ec6430b5908862168c53044242ae235871f204628f41cf85eb031642aa110c0e920760884629846908d610b4857911d0c1e187c515911f082a005c3218542a23f299c1f0860f105a201a88ec0e9044217b423886bb214d392650d8a210cee392288dc9f70b4e286a88cc695216144061a989b29fd320a47f4841c8443314c235842d01d208845339101222f09d438f5101844210b40748a670c1e146c24586f718a611a42388b1907c21aec88b91011455445e16482c30562073481451159436288475389a2a22316e44cd422181d2146c245842d18a611ac234903b0dee11c435d82211d1217ac308839f00da295c88847af9e7a0ac479487af2227150c00b511187360e7c8888ed122161f7a888c7df1f8644047dc82c30562073434a422198a640ec074851b091612fc238818b0442408c51e878b002d08860c58faf0442005a887c6eb0dee1212886c41d215f062c8574fe9811a3fa4794510b9b3e1682880c41d030e062c2d04c5381d210b428d86bb163e2c8434f84b309761bc437491010c2201b46299107a04609d438d871f21f313c43c94c5398a6440a876d0f91451314e3078e251c4e43b419c8435104e314c1c55101a202441a884c0870f25441e881902321f6441c2788a7594ea1c7a883d0230fbe1684882c1871b31440e67d901d9442268c80e8a24a203146c86a8e270c46003421b882ca1ff299c1f08c56a1f328844d18a25200e277a629c1030ce110b6074851b18a61a7c216902321fe358487c50ff803a24c4640818b002d43e6074842d18a6408c59086e921f643e287ec5a720ed43ee2ec87190a821e4a87ccb210966107c0c38a50a1df27345c289b8a1cf3d6c2d48940a16f16e44af4d6b86ba1c1a498c01b09e624c2216cc530d3e03a428d842d031643bc23e8d6b0dce1bbc3ee90b70c76184400b806d05920b0c15890e71e76106285bc18b216d43de40a8b169ad7314c877847d1ad61aec87550f18c76195c32a8f29002d35ae629842d031603a434f851b21e235aa87ac9ef211f16dc5094d6b885a18e462990ef08fa43d46b586eb211d43d60748c530a3610b431c86230d3e4352879c61100d943be216818b01d2314c34f851b1642358437886e921de43c65338419083e2c5c556843b05920ac2877c6bb212243b63ef90b98c724354311442d81d242e421650eba0be41c2874c9b7171226d2873d0e120ee1994872c5a51355438e1ba8332a1c326fc2d289c0a1bf27c486ec5a513fd43560b290d49ad706544e68991134e26fc1b48d6aa017402c4db50b5944627c44ff8dd3144d10b6629869f01d2146c5908d61096612ec37886e9085a183c30a90b5145510b628d8419085a059431190b5086a425486dcf3b066510d621a84370ce110b620c90db0c2242d421650db8a36188c0ad8a2b0b42061c2f5841f011a2e9a86cc1cb0109435e2e085a712fd43560b38338a1a727fc2d38a28a1a327fc867c5a9131943362e08988a1970c445d950ab8a82005a629d0ab01d2314c2ec8f9103162c7c00e8c81002d4326150871ea18f0ee41d989a8a18b28a438389a4a187271c56089d8a1831f944e68cc913453ca61688f28a17f3cec19a50bd903e361a85ad0bb0b422e9c0c390b4a177168474a85eaa173006c2358930a15f022c0c18ba70bd5392650d8a291c922892855c0e90a3611c41fb903b163e006c12390ab0c1e17ac0c590af0fba42de32490b5811a107a857c18b215e107a859c2fb20a942be53386bb05a20b0c85786fd1f860b0c1648419155a0ac40e681ef0d2a286c858cd79136542be82a8418a15703a428d848b097e2c7c81d85ed08e21aec629818b215e005c8558faea15f17b435d822121571bcc853cfc31dc342847e242218d763b8450e8a231f4e19dc37b89a51696417411086949dc30b0c168808d031617b477086490cae1f3c850ca5f0fe93b862f686bb0c72188c0b281610fea3f6c82e8b2506961bdc0898c8898a703a41fb8b1f003624c62f5824782b6060c09c40e981d2429c8118931048e3b840c5909d18a61204376847d2156428a629cee1031624c407490a72046427412390830e32150400b88bf18a610c2770c0e9214e408c34f8931048e396453885e11dc2021c01e804109d6358469a85a1214142b67128338a1574274043841d1f2601b413a83d51c3942a64d089dd119626da853c93101d20fdc38f839f0bd1429637987928863004c2184c538dce1e4a498c0e9204624c40c5841e926303a44989023048e396483684b30dda3b84629803d20f316848514c5398a6004a836d08320da120a498c247126203a282bc82120ad411e50d9047145124c61fb90191f2224c464085e092630fdc498506d80d63bc27c8c2d10e3110c604388c30b62170c7ad863912bd03a612380e90d3e10c483c906d0d763e4437386ef0dda01348418e43083a316c7d6801720d217a431d864318ce2fdc3f5810f1f3d))) (q (ReplayFast.packedGroup 6 0x402489786eb0bcd44be402880d20121c0c8418c68a0131aec37884810dd23704556903f204d28b62d389c0816b314c51686eb0dd202d435d87df2012426e51090979746268a804d0832312364e6c98b4b0b723fda6c9cd6b133d331e3e284548b6b44bc6c985b4989f004c84d4a2d989e02d46299009145a1a7c35d9083090645fc381918920e6425c6bc8cc6a12f0dcc19983ab208a345c84b8c091421462631c85e0a2ff145434f86bb07f244948bed0731d061e063c08332a24b209c31c8668a01328b4804908ca1230d2c19d5009a0be28b634f86bb0de24074516900920fe45f43f2834b0666325a83fc4bb096618e433585a1034e3a542f250098d761bc48488a2d104e4024378869f0d7645fc1a5907f0665402631c9124945b1aec378901d09021a7c80490951e7628b487180ec945b1bc45169095097e3554896c1a92259402637886bb201145fe3f290eca2d71f941b2913f8b4e274a89dc9cb0cca26da836c9c90cca26d2772cee5136d3c964e786011389313e05a808b174e21ba218c01304ff10c445f40b598a602d4374908320da1c6438f878b10de3c9205ac0b50bcd0936018824d08a502d605a802f89e200ba05ac0e918a61a7c13f86f1189e44ec4128481227e02d4324859d22fe004c8b485df016e461c036916b018605741c48030a30f09bc8c0c2ed056145fe8c39173918635ac458513f8116022489f8793127a114c0bf85e4a27745548bd80b598a602d43ef4c4fa2fe28ac89d84f1189d44ee62984810d761bc48bf8a2b230209fc34f913b06660ce41c580c9018a01b48b9826f21b102d6240918109661a7c2f285a1016a00f48c3cf2521b145fe413917ea30b3c940e5402d89e200b28c1c2a707f509fe13f85e7a106120c83687190e3e45a403480190bce022c3c9427f84fe314c259917d0fbe406e31c901a84ff0fe424183f9104e314c34f86bb09661bc48bf8a2b2302406c89e864307ea09fc2ce801322d2177c05b80c52255406e2f2901b0b414606045913f0c8a17928bfd155224945f637884811e76065482d9026a2f713c431d85e084ff436479282a104fd436638d8e7921b21e4a8bcc39102ea0492149c7a105261e6a8bbc39507260aec1345175878626f28b9cd35172e39d28b8cccf11a130ae0ac8c2aa2df124c774516d9382274c2008dfe98db058c636516b818e41f213fc08504fd44f64e689a3120a277a89cc60113e944de227845306fe2f6a83fc6bb07560fe424186f11ff2425c83f51239ec207727cecf9d1339314e58f913d18a540ce06d8dc29aab435c8174c539aaa314a6d9c0b10079355658f913898a72c7c819915518a524761c5891c98a736cc58f903318a603a435d848907ee01a403585e9027200641418a2b0c3e3f0c3218d55100a203441684451f4b0b4c1008def0d65179e09c8f250a82179a6d9d137163e3e9431e84850bca12ec6d94fa598a63e9489b91230c7601941fb91698e320b2c38f4e8394621f92032c0131d060054032516784de459404251379f4a44dc74451658426072a8b1c9b722c30d4c1934f0b80263a0c00a88b3003e1cdc7855137963e12241fb806900d644da89fc0890f2644fa8afc0890f253e966298b1f1f4945760f78332a2b71b844ee515985e2113a7cdd0171f35455e73389b09f4b11c435d83f71f4a17828aac6390fbd454e7d38fdb0b72454650686e11421453e31e863b0029453620489bca297102c860514986d21f928a3c3b907294516792871a98a72c7c6295143831202da8a0c2730e3d44d643784eb011244fc2f281890c7a02dc89a8fd2a27f04a4099913500d944f61fb886e9a4b082c692513b832a40fc4e64c53a272314a899c5e1226617a289cc48907ee01a403585e1226f17a463b80191de144d62ff80829d370c2474d512d86ea0442629d12d163e40cc243848900d60fdc2f4806918ee006414186f701d2085c3ef81850c86355440287ab18a544ce0c29050a26341741a5833b193144be4bf85b112f944b689186bb090e12fc37b8471225a2c7c24483f700d217a47ed8c771d2a1f94059834b021d44b67ed912b99121f92894ca130b76262a893c40b139d449625d8668a2472c7c819442d885a271a242cd27090a146c2f050c5939e10144f050af83b226ea7d8c2f50f9d3556009813898ab28a44d2835d2189314e3e182d296fb16e4507442d88022762110d0c30ff22e7c5d840e98d7603a428d842d0442314c00d846b08d242ac8578fb10d3e11f437386ef0c3e35540338c55002e107462e83d50c4618ec2f58543073e151415882d50fba2df288ec9ed13f616cc4c44b7d96fa37be3bd8dee96fb1e844f689fb16fa287a6f7c783143d315602685ed082a44841d5839b1c4a0f842f58c550fba1fac32c80ef02221fe47e54d55809a006c2f68a6700da04bc0b281610c2217ac856907f213243a45998d55082a005c32180ef1bde3e7a878c37706693ec62168c5321560884074851b08e2122c37986f90d763ec42f68b9b214d3fa631d854297370f845cd4fb194ce3d92629c0e90a360884629869f1ac1314e58f80e88f5f1b9c3798484844310b40748c5308d642ac85782210d3e11f47d88a670c1e0f8462b9121002e1ebc416843b05620e7c88e85ea8f5f314c21690ab215e088434f80e91f62299c1f09121002e183c23e846908d6) (q (ReplayFast.packedGroup 6 0x466c00a45ad9faa465c887851500d63c4c37b823f016243b464e85e9025e21bc8d18fc301d211c435d839d07fa0bf47ed85ad0c86005410982d30f5644640e691988b5b16b42dac8230fca0d2c22a81a90b69465e789823f016243b464e886f234603a435d919707422fc44848faf12dd465e2389041193a17a41ce83d503fe072c1008b4b232d43b67ea80b123463c4c11f80e908e21aec24291ab0dee09c41d083e11f723f1c59691969fab03a4058823f1e26468c7ea8c9d10de43b48aa8fb2a1db11c47d3904907560e8413b8faf00293f5635d91ab04e20e841f083d51f37411c7cd87e49e271a7c8d190ed0dd61ba4058823f0d7646a464e85e910de466c4b782011faa2fdc78987e4a35317848d58ba704e23eea876c0b1234608fc07490ed1f6620341f09155235543b634f90ed0de246a48d58c9d10de46b48cd896ea35b084c3ef8643007d46ae2f085e50a1e04bc03651a98d7609c41d083ab07aa469674191a4a34f10244ed50ed8d3e1aec3818481234e32742f4812f00da09c41d083d5207e43b28d3c5e10bca2e9c097808d00da086485751a5944228946048a28a34702c411f86bb20d232748d0ce43233f230c8cecd791179446e88d806ca337190c31d85aca32f28846bc89b4a32b1de43ce511b87c22032857c2710395427e1848bb2847308e41695079a15e2692825c3c318113f4e13e83a897d338945f490ac9f4b276439689da847f02c4074823f0a362c7c5908e250d3e12cc37683a107460ce419990d5026e176c3c780cb01f609c483c43f9802a084c4b7423f816203a41fc8e4315e211c435d823f0912121c81d903700d63f4c37986f91f4a401c714904aa0ff23142d188fe9f4b390c5789191200e38a47e1861f1fd2019413b83a107a60c1c7d24fd3847e02c4578903b090e03a41fc8e4308e21aec83f91950dee427c7148fd30bc221bc321801504ee0e841e9911b232e2cb45d4ca29134a2ea44f0519796fa288288dca1b133a2ea44ec4fd388e2390c244909f1c5201ac034911b1cbe2bc47149197105246640468fd30a823a228ccc01512de321c16087cea32f022c04487951fa5465683f823f01622bc407483f91c861bf480381e5145617844378643231d446e7e181cd0d2a446a8c9c9971d4e27e28c8c1350c7a178a8c7c96f042601925dac5a713ed08fe05880e907f2390c34f823f0dce1bbc3768d6118b6013403480b5231e178443787dd0fd6372c71e8bb4a31f390c8c490950bd20e7435d918f0402072c7d6518f8d7644966f78b4b13d627e4833c4930d6d25be4b78014847f1a7c05880e907f2390c57886bb047e1ba4375848300d201ac28a8e5f20fe44942d685e10c86419c3ca8c870109419e4148f7b1fa61f3c8338084a24b390c71488c311be2ea4458507f816203a41fc91890fbd397e1e98da11cbd419e16081ca847f02c4578869f01d20fe472186bb20ce1c0c2418bcd00d214547d483ab20fe42548398a2b0bc217a42ce8dcb073a1f941a58f35022208fc0e5803aa12b38a404390b8a0ff209c89286690c7642e485a9095181241fa85cc71922d21e4a84ac9ed144a16c44fd507f9a2e2882833c69f0de2120471290ad07420e8c3c78271118640a64588925003d0fe628783f71c4a1a7c1d083a3215a04dc3c7827504e2419a058c0b10bce0fe458f918c9f9f0654836913b138e264455089a698df02346374ead9d5a3f3a803c085010e020c03243f98bce02c424386f30df20fe480a83f90162179c24386f90de60fdc58f900720fe438c84a4e5b9d3642048c58e5aa00f0fe405885e7090e1be437983f7163e438c35d900721310fe605885e7090e1be43798489163e1aec23883f707f20ddc8149133066940a61d590e314be1fdc84c43f980d60fe485c81cd03f2071c38f90288bcf179c05886ed164246363f38804a31719944c78977230f082c1ad917f88160d0289cc77b0d6d401e80390fd8cca263c48289a8a00f26444e589bd200e2722871d169005e2e022f3c0b10dda1b9c34f8d611642179c376908316421bbc373869f21c6430437690830d3e0ddc8998336a1c71bbc37383f9217243063ee9094a17344cc19c4e5b9cb6269a831c99d18a724144ec4781999a418c4f143efa27227fa07eca270c02284205ac33906660df406540b18d76314c34f80b501622c8425986f10dd203f48138a250ef6268c4e6860f14ce00341f7882d203a082c2058311230e43ec1a486b701a2164c2d089fc81fb183c07e819520b503f653383ef0f0102c605a8c5301621ba459040b1816a146c2f68c5301622c8451489cd0d3e1aec37890271582277c79d840b1cda4302058c0b518a62c8428d869f0d7612cc37890e301fa33ec85c8f3b21fa16840b280b1066603ec06550fd8a3641f207ec4bb0966146c35d8827207e42e407e85a102ca02c431180cb01f219c207ec4bb0966146c85c85a121aa0cdc311838b01fa19c2871d0fd22ea44fc79d90e321ad45d63f2836f1b0544be3fc90c7134e2ccc4de5009a18e45d44d34bb1a16a17163fc87f517621c9c4e58ac113b902d68978c53016a203480486bb0b8a43d48389083231117168978c53016a2014406917f20121aec841848300d217143758d928b8b20b422084470bd244cc74a810d0b8945fe62980b5101a4024841918920bd44be62980b5101a) (ReplayFast.packedGroup 6 0x3c862d289d098c7121431e863b002e00c423591690dce18e437a86f308e21aec7dc91930b4a27ac59689f08063121423580310bc116d6790866a80631214235801b0b6a00c42f4886f18c62032126c7831a2d00c6242846b0bd216d400d8c7702aa00bc43780e908e21aec7eb8031049a209c37d84bb0ce6454a126c01b18ee055463184710dfa1aec7ef882504993f7e31d801705e23f7c226403181d212142da846b005e3f5c2f4801b18ee0554033886f18c644cc00e84710d7600c481c86f703f244c47ed503981d212142da846b005e17a400d8c771fae01a42454031a01a00c435d8fdea01b208c31d845305ea005a7efc34b20b93f5e00e801b08d617a463b806705060554034886f18c61a7c23e8fd70d76187c381919b002e15ac11e917d104e19ca11ec2f1089a08f41694fd788fa1a7c00e801b08d617a463b8067050605544378c6322661aec375919b002e3f1487591891fa33f444e68a2913be2e345094fd1867240fa7e2c6eb05ea114c3d58f568b6b16d4242846b1fa217a40978fc508f63f5c37d4f119442286c51287251e213f5e24285b515e21aec7e8847b1fae0f647098e8321e93f5e40685b49fa3121423585e9025e446c2da4fc588fe446a7d7cf1d07413cf61e18b649e23288463a8a1a9d5f0f543e1c26d230116d62da848508d600bc2f4812f10de03a423886bb0f861bec23d8fc500da0eac79e83a08f871214235802f0b6a187c2f4812f10de03a435d847d08fe1c0c8cd806d002e0bac11c83ab1c4a3c748d245b5890a11ac017886f0bd21f0c2da4ba98812277a3e1c7c30f5604bc07484710d763c441ce8faf1fb62ea471283d308f620a48cd8639002e345c1698fd104022cb48064ba98d7611c45d48f1d08f63aba7d7c7c30f56007423e86eb2336005c7abc21705a53c460748f1108e21aec7ed83a11eae11ec7d788291fab18e482f4fd193d216c44fb4faf90463eae2dc85bd13cd3d5e036826d002e190c8434eaf9eae20a431c8eaf1a2e3eac8b58b2d13753eae8b589b29eaf208c87a87e522020d4c4da89b11dee26ea11cc26d04720ac279ec26d1f5e005a788c69f08fa11fc8cd806d002e09b479e4d2786b20d744c947af857e0e822dac48508d617a4437802f0f5e04bc07485b51a4e11ec0368e25074209b414e8f15002d349e07484710d761c048cd801705e6349c1d083ab1fb616f47ab45b5890a11ac2f4886f005e1ebc09780e908e21aec2da847b0dee01b4788801d03f63eac00b826d05de0ac27d5cf15053a0e822dac5b5090a11ac2f4886f005e1ebc23886bb1fa20eac7ed90451a2e1fe45968faa9fa31aec23887af0e0203a48cd801705e644dc5d44fb784da0e8278ac5330a821f3a2dac48508d617a4437802f0f5e04bc00e84710d7618ec31c80170b6a11ec37b806d03f609b417782b11e233c7482045b5890a11ac01780e908e21aec38082f31fb616d45d44d2784da0b2c81c806c97533a0c7ed47af825e1aec34f847d0dd611fc036919b002e09b417782b11c4a0f542d6d03f175226e44d188cb13bd00be437802f22d2005a242c5ad0162349c78a87af0bc2179483491ab174e0e74155808d1fa2121437c8fb68f5f16b48c680b10b5a3c546938c9d0bd20eac788839d08e21aec3d78fd51f8b3f0c8248fc49fab1aec34f86ed03961f7410091249f7727e42d489868f5f349c058823f0b5a3c547888c9d0bd20e74097886f0dce1bd43d7806b0a2a0ff40ff8fbb103e4662788cc9d1faa3c4278acd270b5a02c411f80e9101a3f5c8348f1523553f5e64e886f08e21aec7eb8f11074209dc00a86430c76436452f8ead1f861be47e287f51fbe3eaa86cc6ed0f013c4664e8e431182401c72186bb0dde3c427eac6f51c861aec4608f11974622c2693cd270162465c78883f69e27058c6db4f11816216b437691a29a4f02c40748d2718323ce2693cd2701d202c48d490e29a4f03a40588be30b5a1b9c05886f31a4e390c45986f5116211c411f8b77117916b62d680b1047e03a435d8fd5233e3c448d785ac9e2302c42d68f111e26443c28791969e273c4407480b10b5a3f5489a90d9047e1aec38084bb1e2544d671485df1fa53c4e8cb850f1e36465c2ef83a904ea09ec38b806d07ae058c789913521393c462d680b1047e03a435d8be31e22443c28791a09e233f542d680b1047e03a435d8f10a363069c70350d99faa16b411f80b101d21aec01790d90dd646b48cfd1970a1e450e8cb85df1fa60ea413a827b00da058c8cf91432139436634f8fd50b5a02c411f80e90d7643648d88f1104fa2fc40e54f11a352390c4378f111186452445e51b18b5a43648d7c02f1faa02c407491ada17246a62ef83a2a1b316b405890d90dd2468e84191978bd20e7438f50d99faa16b405880e90e0612ec2408f1b005e42e42ef8fd3005e0ea413a827b00da0f5c7c9815f02c6209c3398c6b228619227eac5ad016203a42f085e51e72143c27882751faa443c1d08275026a29c415590d89fab08fc2d680b11e7209d42f281350bc213c407486bb074229c41ea82ab1e26323464380149e2740fc46145ad9faa3c4c2d686f7090d446610982d28b5b16b40588f13047e1aec406847107560f6481f89b91346286c0ec8d691b5143b63c1899e8b5b02c48768c9d10de3f548d180e9232e1bdc2d683a104ee))))) (q (q (q (ReplayFast.packedGroup 6 0x11c435d8e890c2201b488b90a68bcf07bc7d444bf8062146c07d848901623a2430883f70bd6006c24584bf2076359c23885e71d2a04e485d808b02f219c43e18c6921711f0e3e186fd104e2c346aa47c38d761bdc41187c31fb5179e2f387de8d3f277c1e189b88bcf00c428d80fb07ee12240588e890c2201b488b8fc30916359c2f680e908e21aec2d08ee10bd6367c00e86bb0dee085c7ed8c290f562ad407c8be919f503ee0188fa70c1e03ec2f3847d221e1a7a7d3c0310a3602c407d85e708d611f434f8bb10dde006c2f686bb0bd6056c09c8623011605e485c8fa710423bf27d3c5c5213138fe3f38efc98c7417c8464a51932e27e41058ffc8d3f03ec2f3846b016200c423485eb0d3e1f7a3e1d175227d1a7e0ad8e950b4115be7d383a0847f0a7422740fb94a21a7c05880310a3603a407d86ef0dda3584841801b08d217ac0ad813500da445c242823f07c21f9c62b423f82b6006c066861f00da013435d86230fba3e0c11f8f1d0f86005c2a185450cc6042c7ab911d05aa37bc3d044bb93d616944fc44859c4a02d211fc61f003a085c00d80cd047e150c8be8016847f01342f68663021641747e540fb94a21a7c05880310a3603a407d8a670c2a183c1f08c57105a1f0c11f84b309763f1430f8c6308fa2d4c24286f108fa1a7c7d18e3f215d08fe84184830ade445c234861f0bd6150c09a801681f700c428d80e901f601b40978e1881f72944058803101d203ec25984bb1f8a187c11f8c6398c6150a11fc0e90062294407d847d1f8a08fc033869f0162146c2f68b5321d2434c82e87c3090b421409a8485010542168428d34a1d31bc423e8fa31ff209c45c383a081f703a401880b10a36019c31190830906294438191170c3e36d409a9113003611a407d85ed21d1444e23480670a363c7489882f7002e150c33090f58cc6114a874d05d145242462de89f0a0bb1fe43fa90e91fda0f0c88f4a518dce02c4018851b0dd2420c241801b08d217ac0ad905d01f71a7c8568e27019603ec528505d8062146c3749083016217ac0ad806d222e1bac35d903d99f6426a7f6c9b51666276a614c5eb026a3fb48068c29002d409641182fb1e3a114c22781a9071140362af8fe89fdb1f1417791129fa316ac45f4fc598c6445a7d3c26d22253e8e020803d0b41318e2ee8db497631b9c63140b181621f745d84f119342082c7e64ead9e3a0e925d8cead016200c42ed851b01d22ec4533860f18de3c4424586f921f636d47b2cfcf0fce0032589c81516253c460188bb10c1e43640584bb19d5a02c4018851b17623c44637848909161be487d8fec9eaf114c3f6844c9e232ec475680310bb217b423886bb163e465c8b490a697633ab405880310bb2146c37786ed176231c438c8fed09052ec605886ed0dde3ab401885d90a3617b407486110c7618f432b8659090601b485c8017003a187c7888bb105da114c10b82a105a53c4637791809d5b00c405886e70a36318e379848a910f26fc4ca890513a10a0e50a823d938a2b044eb40b198c600c411e80b10506183c23886bb1d5a3c442dc8a0d1422221c5074ead88fa39267d590f49b27176c70c428398c600c411e851b0d760a0c24586f71632445463bcd270fc90a0e018823d0162183c23e90f5047a1bac63180310c1e1aec6c9423d98c602c401885db0a3617b4074847118ee188c033816102ce392451591a5047a297c3fa8fa6847b007423e83a30506187c8398703047a17148224e498062146c63b862302ce05940338c63016200742ed80e908e21aec724848b0dee07e470c902521224172724cc771c92318c05891a50062146c311816702c20594033801d0bb603a435d869f0dd60e8c1418fc51fa139265158c7798c611c435d86391d5a31dc72485a71f4531de01885ed0c723ab4869851b0c2201b432c86570162465c074847d211a31dc35d8a2d0e061f9456082eb0696115489f4ead806219640588c630bda03a47568c770c7218f486982210ff20eac8064ead8162465c01886570caa146c308806d05de1f3c16586390bda1a7c1588b8721a531de018851b0c2201b42ed80e91b69318e05880310bb245a48cb91a5145502c601885db0a3603a470c80b0890b09c41d44031890a11ac018918d0bc23ab4631848508d600bc01880e92356023404491a3235611ac2388c771eae1be435d8f649eaf022481e4c77a35611ac00e801b08fa11fc046856b0dde46bc30f85e918ee019c14183071ead46be8d785e8a3670ddc19951af904231dc0aa8672a357465c8d28fed23531be43c051a58c86191400b51978c7618f400b506fa0de276a756d197090a11ac4378c63005e00c4756808d23471f7432451a18c02283a756c4710d76005c3218fed0df21bbc7564fed88e21aec84c91a114be3f0c7f651a188fa1e028cfc9fb0b5226228cdc3d306ee454a8cbc48508d600bc07480310c72318c23886bb232e1be43778a5f23333f0c3488fe2a32f11ac437863b002e17a409784710d763d948c0c01d08fe187c10b806d22fb09b4169916b854e0e828a9c3a1057e113a89ad04113f144c634f847f0f873c743e1806ca24b0bd42294c2b985631da631cc630062446e379910f8fba1e02631c031103a2014631503da07a17a2790cf2113a5421e7ef90418b4a40e62d4897c9fbf278c7ebc5bf12fd) (q (ReplayFast.packedGroup 6 0x1dbc03485130a3e390c72f4ff987a60a8c81f8e4d082e105410c90af1f5a290c00b4a338e463fe43f28beb146541ce2d686bb1daa1bc4881503f87aa293276ac5ad21e63b52814c5130a3e178276ac5ad01ce1c8c35d8ed5144219f45128777145241cc5c485ed20e24624267870a9dab424407385ad0e4639246f785e1099e3b5468b4e498bda1fd2631d0b50f7341bc522900a8f6b1aec74145ad81ce1a7435d87490dd61ba43ae876b0f6a1ee42d690291c9218e463150299e3a04bc2f2816108ae0d2c3f2909a8b5b1aec2d690ad1c4e03241c54fdb89ee390a7e2d09d14e109fe00a828081cf00c4073827f0d5612fc41f88db0b3a366c5338d4907c601b42758e432129366e15591071f8a352246dc6eb0f56242438d483fa1fe201213fc83f01ce00c4355827f1b361bc40f381f113de299c4028fb3101a0f8c03688db118629c47cbc6392115366e13f8c4f94421aec84b427f81ce00c435584bf107e1aec13f81e703e2299c4028fb3101a0f8c03688db233a455453848dba1d6139c32d8d9a84ff039c01886ab097e20fc35d870304fe07ac53388051f66206c81f427f8d5612fc48481f70556203462b8e4d0c1e20b4814890903ee0aac7268a4304fe105c20a8016907f1bac35d909b01ce384c5d844bf95e207d4533427f83ee0aac5ae40e780621aec07384bf11b609fc41f802d217213ac2ef8f7d189e3e4e71283a29efb408c0c58fca91b738a413e84fd09d613c438d81eb00da1e4c09790231fa520fe2ce883f118509fe25f80e7006209fc35581f503da167446d802d217213ac2ec8e2500da387c6108f93213a428a46dc59d107e3ce484a80870106021474c84eb1f2e188a13fc4bf01ce1aec46d802d217217642798c4f2046062c84e80151fb61bc413f4c4f805a42e427985d909d6450c8d648db81ce1aec3f284bf0062167441f909509e21aac46d81e719f5236e45e8083010a3e8c1b48c4f0de222c241fc137214e29c42f59107204613ac278806d1efa004a2cec4f308de1c6429f90b889fb38a413e81cb09e21c6c1678792897f42140738def071a00c435d85cd0d5607cc25f859d134628945148a2101f6358c393867d232a1c2c386879b1522149427e845f107d167607380310d5607cc38181ed03ea444c46d813701d20cc405b859d0fbd236e01888db01d217a488e8e2491b700c409785df00da148425b856108de236a889c5ed0bb63a640748b87208912fe84280310d56039c0f9870303da07d48898137097e29c2889d1130bca1784097806d223b139c286804100761312889c4bf0bba3a645158fa321d312742375085a10a1bc40738def006243cc8748a251452288433e87271712395c38550e9a1d21aac0f38fa714e217942f0812f026a01b427384e31f46021462750f39faa27bc5128a291442374c5dc89fd0c72284a7eacfd51f5543ae2f285e1025e139c03650e983e21aaa72bc5ed1cad429e09b8a711b6a0e8c2f58e9902ce144431150858d76039c88150259d3219b2770c6bb19f5290e5218086925300c4355443187aa2fc485740e781ce377c6cf8ee1086240947e544319dc2039c37486eb00621aec49486ab03da10c4812c6450fbd10c66ef8d9f002e10c27f6c3751ee924a66ef8d9f1252295c38f85df1fb6062c1d44fdb802a004c4a4914911613b860738ddf1b3e1bac0188ee11f9604d47ed86ab03ea07b42f285eb1dce13ac2798e190c46230c7bec1871ef93f6e6cf8ddf1f9604d42f285eb09d61aac4848fdb00da059c1d34fdb85560e9a7e5c0131a693b8607386e900623b8435581f51e723e9e74c8faa9efb059405b4ee181ce1ba4770905e989f005400b8c4e9ecb3a6479c4ee18dd21bac01889291b3e295c38d84a30b423e1c7be4ddf8f1a377a74cc60d21e5367e278878b0e31039e37486bb01ce43aa6b3c4152249039e07386e90c723922614c1f50d55039e07386e91c912ec63748faa973713b400b47c380d63a6225fc5eb0a223894074c3a3074e0b2414040e78fbe12fc07486e90f86179409a9189013e29c407385a08f8706a42da44bf81d21ba437580310d7612fc53886ab0bc2179409787c303ea07b403684e711be45d446147c3a07e41c225fc0e914e200c48c485e5025e12fc35581f503da01b42738fa2897f1bac35d85ac86df269451489e104730dbc383422185560ff2074c0e90fbe1bac018860d1e3a184403686ab03d607d44849025074e105409b85dd22e6088423740e98d7600c4375860d0c2203a40364221894202c2074c5ed0d5607ac0fa890905560e9c1d081370bba060c074903f145103a620e808508de123407440fb96a22882074cb511fd902c600b81350bd500c611080e9016200c428d80fb0916122437c8bb107ee17ac3078615003608e409c808b21723d9211cc03101d208845cd8a6681d303ec1fb80310a3602c4110860f0c2a359c07490bb145503a607d83f70062146c24480b1044217ac533903b1ace03a41f09117026a12fc37e861f0a86005c1758238897f03ec1fb80310a36122405882210bd604d453383e12076359c07484bf100d15be4d18a1b16ee26e225fc7ab0add08863e180310a3603ec24584bf0df22ec4244801b20760fdc05885ed0d763a242f586110272022c0bc90b90ce2208411090988f8700c428d80fb097e2ec41fb80b10bda) (ReplayFast.packedGroup 6 0x34d62b3909d0d76361c3ba8b6c8c53268c4ef8629224a268c51489df120619d425587970d7634d45098cdf0c0225b449b88f90412251402e8847115a154c3c389568aa728fc2a981910ca534d62b3909d220634d431d8f7ca26339344614629945200c4312913109d6158c290909d0bda18a483985eb223e44f67148137118544c6514867512da24dc47c86bb2262284c66f890304124072898c6251a6a449648289cca23f2b044e64d359c4a447c5388e590bc2230c278827d1bbe0e9c09a8d34a23f3a6413a8a571c9a0e9c46185dd1c5141ce27990e89f4f04bc83940959e3a43ca049c093012a10aa4a9cf1b12a534de0098d369b071d2c27585630c261482283cdc110190a5607382950e02141c88886bb0ace427488f89931b06170431c8fa6a23f108463b468b8c161a2a88ec5b913ad444e3c682f5082a3adc22951039c4a43ce1d183a1025e3dd284ec74d00623d42838c6bb0fc940f63a183c50fed40962dc895ca03b18ac3168a3f108e181c7f8c3c70ff13e9e2b388231b0e3b44338878b0f1a06844a0420984121e244b94d878ace208c7cb874f1b0d3e5e03681a720493dd613a806c9ea31d34275860d0a413b8601c80370d693a0e5338f388a0f1aec2834e4b89d61482030c3cb00c134c635d847116e200c2449c29f11250a5614a86bb0a0e267a692c48d040b03442d040098012081424c86b499bf11dc3a08690950f183c40b8d308a0f0d743f242958d7617343c18e831a4a23344a187e516a205444d28b191a4d05465cf8e4b165a2d145438507052a05442948cdf08b934963c18d248b2b14b42ca846109313a0e073899d1caf1aec5d14da58a3a00c26a6c1a9156933ee1ec880e999702fc1e0832c998b05e40aa81aa9923208c2b386391b0e30a674c86689817159c7684b5f973e395c5434a77893a010246dc06b1ea11a764118fa70cda19a40d3856500d90cee3c189c884d32d7c60540e784d21a6c46d80e714ee1d44355833b0d3a1bc40f381f113de3bc453384eb1a9220147f8806d105a05647cb85e48d3b27344d1869d114230a40ca469d939a28943a889df0d3a10145af8cc5137130a61f48c0b83ea299c6a44b5f85561d440f68dc109d63bc258bc1f5157b299c4064a7791b637bc07382690d361aec19d8a25139a4074510840b043a1bc433e89ef20e203ec3598be71a9a123c2488a7716be1c8c55d879b0e1618542a784cf2312284a53bc211139a25b449b88f9137229dc4ef8b171036284c2a787a105260b94444888b10a220c4423811d076e41ea53bc31120d62d1c0b980a914ed0cee134869b0d762af419d81f316be2aec3b283f118520dcc710469d901a315c307882c86772af4134869b0d76302c55d869d07e21f941a5833b191130a63f2902b06960cea605cc0b101a0fa463b4c0b9852299a55ec2690d763b843788e83162e206c7d540e791b609a4073875115761d9434e812f0c2a0f8c62b8abd1c4e2b1c6d78437206220b420e8bd38c7a179255ec26901ce2aec1f18615025e236c3a887230d762f4c3788c571bde425c51289ef157a23dc5a68a12957b20b455e907097a709a40738abb07c604bc46d87511bde1c8c35d8cfb144219f475983a691b709a434d875b01ce236c5e986ab03ea07b45338ef11a9213ac6e04bd397a609a43ad80e716321bac89e4bd384d21d6c0738b190dd61aec7178d272295236e13486eb0d361aec81e875b0d56236c4028c570556299a551c75b0c1e2a8a5dcce1b0c1618244224b3f8c7216822d6c5eb02b63722134cb3f199628943bd85ad139a28a434d86bb08162f9c64886f104d207cc5dc86ab0e4639844ef837318152ee64f7877b145228848388bb90cfa1c9c509870b099e2f4c8c44269939a28a4512896d11f23db44dc90ef08c61c147338af321361424391814504ba1c6c38f884d09e222143c982b304d1324659f8ccb0d7616b44e6840b203a268c332913d041626e4648834b06b6262c34d8f74981707cc6d286aa967f42742d68ccb0d762cfc3788c0b0fca322434d86bb0fca0d2c6938f759eea1a743a98e209eeb1aac7ba81f503da13c4778433b81920cea7bac6ab217207d42758f74a13319fc3584c0ba132302c3f290f30fea0c441ae899f21ff15fc5d950f386ba2684393899e9817272c4928990967f4274665869b0d761c0c0f98b3f03e61aac3f2834b1b492cfe6058def167e288c4f88a270f3612b45a84b3f8fca0d2c59f50a38b7a26fa84ecee10d761bc484bc7e51ff316f46afc3531355332e84b87490dd616b434d8ccb0d5607d40f68ef109d613cc0368d5f13462734461812d018e02dc06887df0622082c071898b06b60d126afc5ad0dd21bac6af48bb91be3dd445d4d5f8d76357c1ae914b1ff21f92665c5ad0dd642744e689b91996268a84ec6eb1dc1426e1dc830b0721425e37486eb0d76426c845c7e5210b0d746af4ff986ba264234dc69b0061376e2de89aa8b5b039c34e85ad0ea637246ed812f1c4a435472f4ddb81ce16b46e4812f0eaa1d4c3918ddb0de23b8451489b91ff23924839cf1d1cbd3b5620489e09bb704bc3918ed5145226e47248ff91e3a3ce42f4871509e23ab46ed84151f953fe652289de9dab04bc35d8e831e3a3e9c72fc5e914671c541d345ada0e616b4073869d0d361aec76a86f11cbe28cc80e4e5f9ff2))) (q (ReplayFast.packedGroup 6 0xc32643c09104a10cf637086750b8a002407390470df61bf435d87e51afa17041a589890352011c089811101a203941a989b7067a032431c8da8867b34c44b589730d62287c19e848d20e61f6c2628db3202216042ad81e5190e3c2a6d4c0e501a21dd46f7901120e613cc6d48f8f0e4140461b981a9008e2c3408980e31b6607948a589cb20223b0455f82012309452e54584f1231d44f613e81ca8b8b171487cc00901ce42ee8238f9ba04241143708bb58b7228422e2c00901ce411c2e28639167f42ec5da45c58b8a1aec07380091f351716004882701ce411c37d913d0b8a28744ec89c71582169c2f68b3f13ed171600480e7208e171485dc5a7226138560ae815f06691716004913d104e039c82386fb167e17042e24b3f8cda19a425b8b3f1c2a17922e2c0e700121bec41391370cea411c2e286fc9b5312cc1fb90ba8b8b1aec3f2834b1d3217b4698914b0bfe17145cb89e08bff07bc8398da91c4200648a085ff22ce43e28a5c97912f62b044c651438b82261289ec0e70012411c37e86fb104e1aec3f2834b226e389c0f781e51d3243ac5389006a26f18342b08668a26327ec37089fea12f0f6420a91370745423e40c880f08ae068c5714feb8e9a34ea7f1c1f9038e29527eac81716a9100e0028317036e0e441ca840302493ade13a83a69b0f183c40287b71b0e2b8a685c18b1a15378616483a29a7f138c69f85209b070bd43c68eb69abb0ab47104d3f8f46150a5afc78d0e352d662c08694967306a47934a878ec60fac407495f82b217924a9c01712bd202e78e841508a51a7600c80ca861b0dcc0f7825082a317044c640098d3a0c34510878300121bdc4f780e71f861aec0a88aff1fc5054635d80e700121bdc0a8869d061a360c4f78a1b1f86254c4e6908f13de11d4510896d126e23e440b8a8713720c2c5af8c7501f61c8c2488d3f1015254e00486f7061a27bc8478e1302a10c36004830d0dee3f52186c0090dee05446f0830d1f551f066d88b388d3b054400486f701ce1a7450d89ef0cea2d644a989cd1aba1f047f589b88f831d2c01885071c1a1f047254feb86161f6c2b88fe393fa18e48474b5980121bdc34e89ef02a21d2c5ac89cd1aba17942f0811509d6141c04d89b91032277c7c4c40520d52d665ac8e8292a71d2c0188f8912a601a40358e4b0f5a3e327c4ca670bb2445a6f0c60f1f55360e4f78d5d8c1e423a5afc7db1bc21a525acc2f90e9630e41f08f8895530eb41b2842489bf271418589b0861b205c20d415181ce1aec2e684df02a2286c1868a2882a3173435d80090dee137c0738aa91fd63f8c5ac85b113f223844aa815096b323744a889eb02a31e0c0a88b509553137c00486f701ce35a48488fab1a2e18e43c18b5e8aff0d4c4d844df8e0a039c00486f70d76173434e88f9126e25b450d89ef145219d46ae857f137211d433a8a9719be2aa403081d3108a212444f8d0309be1f6c1878837091e119a2bfca290cea2d644e686f713de16fc2db898b14260c443ed857f15822e1c4ef81a915f12d6619686f713de16dc2d28a1313fa18e47b2469d80121bdc35d909701ce00246c185bd0cea039c00486f70d763eac5ac905f0c721a72892c2fd06e6208c79d844ea13b159484e4b5980d6122c17c874f00ce417c7b48b590c7207bc6d48b971cbe0f944e851158c0a1d043fa4fb19a061f6a7d3c1dd0d290cb63a7832c9f1309d47268e5f11850ebe3a183ae8d3b3eac34e8f5f972e3d462de89d09d8f00747af4af990462be25acc4f308de2d646414e5f83c609cc1584dcd86fe06a422b490d89e624326d4cfa3018a39a26c3c15f0cdd360e37b8d698b7a27a269dc4eb1c5134d62758c9182ca01b2627d0a71d8e004a61cc4f31b3e377c0584b7591c601b252ac7ab09d61c7a3d5cf8900d91c062b28f50865b0f6c17c827503de0ac214acdc11011002619680090e960a540739114865b0a546278295065a28a407380090e461c043a78c1d0ade273473089df1d3246c2196c295189e0a54004874f183a1d3451487230ade039c50d89a3025e1aec74c8f650c721eac7d389b903b228a4481869f1ad20cb23d5ce251cbd15be55b8a128aa722ac2a9400981ce0a5488a800916320a544d189df224a0a5400480e70e0200c46c1856f1372268c4ef8ba91a7516262c483288adf3704283880714ce1eac13a85ff14ae44c2004c2950012313a186ca210f0625b447c815101f5002614a800901ce00c43808a55061a06544e68d871efa28ac83988c3026e429c55f83a90c8a09ec009430d8012039c380829514aa28a450d867513461aec5ba89fd0ae2240c66f89b9143619d44b6893711f20c343ed856f061e01846e64b759046159c31c8c91187234d252ac0e7052a268c5ba8a1a865b28a433a896d126e23e44fe857119be19d46d4830d0fb60cb4239830f14a93df67148be309d63c7269ac78d1f9606843384b7593720764514869f16f6277a314c787092e1ac2004c2951452039c50d867513461c0435d86291a6a3df44e68a130012168c4fe40098cea12ac2c780090f0e2db2004ca13120619d466f896d11f22dd402e8845113a24dc47c80091a0632e27bec3d31b0e440c52483a109d644f409a827b1b3e005a6c3cd9f082a105c7e54c398f16157424f8c389a6b159c4118d350c7a18ec7e5878d1f61) (q (ReplayFast.packedGroup 6 0x4443388e3d030e331a1b3c36716c9471640e804d06ee3cec8e18fd712fa26544f180d704163b027ebc5a51fad470e0d481111c7a061c22851c180121bcc8dfd1b70f0146f62d289bea3771bcc3c051b98ae2265a8dbc7dd00113f9623a8fe4a36b002437a86e70de61aec3ee91b1a35e278c4ff89f913ee11d459651af8b4a46b64ca8ba313d546ae3c189eaa347273c4d2890513c146763a88804a31f0a94155845297bb1d945ee518d869e26e2779c5e11de617aa8c2c1f10561460606d8342a2eb34544fe514b8a7613da899c9dd120a2682861c9db120a267a537c9f914de261a0d7c155035d42fe045801b09da04e42f550739a921794155901b82b201b254ec425084e0ad40b68a9ca02319d44d9500f8426403a7b5c53f0a7611bc0434e978eaa3a5a7a0ce990bc13a5e74c8ee70bc111e633f84788b5b39643e184f31cb216b47634c798cfa31e2741cb97227d392e0be81870221384686187f50ff23a5c39b83b313b937c61b990be9b4b3fec65c4a6b89d629aa6bcc2f70899351638d88950d552b4653387631c2122ce60e8d9e90770ecc73083910e46351237ec0dd1b851bee00a80171165162e2c5869486e3069c337436ba18e1fda19ec12515a20b9a017c4f3005d03ee4ff83ef13a62b044e040e781c600f2004c0e700121bf437d833d01f6286c8108a190d7620ec4c2837106d626ca1b8c37107d236921b8c9d906e21f9241dc83b13b235e478489b29af31aec7a045058c1e106a07dc0091af2289407d850513160cf4808860f14421dec6aa9189099e38c22a8ca4b0c2a1186532880881f714146bc898b202235e40048a2501f6141419e8df114961d646aa8705137218e47418551139a277c1d684609be30cf43078d790012289407d80e70df600c47258705101a22841d58f1b08c2277a6bcc6bb01f614146bc8de98b8225da6b9c5c10b72260a698ce8b0ada14d438c4ae784ea393256cc6131e36201a3daca670ffa0bdc227457f8e4a2d2c8ca820105aa2b62282c0090afe28943da850495b3397412848c3858e072410d47b58f6a230c07380090dfa1bec573833c9187039c00486fd0df60cf43da883b06fe011c56c80e700121bec2bf86fd067a1ed441d837f008e03ec0188d3120e628941bf80470c26299c55682f71cbe230c071810f17ee2afc2b684c5091a2b8256cc757149618540d181130222055c56c4d31901a0f6455683ed09d617a48998e95021d2b9e41d8a2a95b32afc2b685e90bca0fdc6f4457f81ce002437e86fb067a1ed441d80fb0d761f942dc857e90770dfc023860f103606a43368d730c7a38f23dac0090f6a289441d850594421c946f780e70df61bf402386bb0a0920ee07d833d01ce002437d87050f6a28944dc89df15b20eac573882d08c2299469844618cea26e449b88f9139a101418587db17922b84230907b072202b40dd82b9107622146c48b7a9a633c6c5eec61310092b9e3bd86bb0c1e2b9c39187ff149606947b5867295cf183c33a80311c963c6c4e6830b0fb62b842b8848d203627f256cc0090f6a0cf456c882d15ce292c30a880895cf201c19e4ad9801228943bd80e70df61bf402386bb15b21c8c2824ad9867a183c40647b581f61ed22ffc5a7135914163cd85450d7619d43bd8d3115b10bae525880c84931d6404782eb0f4a1c7c29d879281f70cf407380090dfa1aec07d83e906e62b9a07dc2490bfe262c0048a250632039c37e821d0d7617345ee8a210e4a277c3bd867517520d5c348869301f62f9c385879b0a0a37c429381dd08ba223443c50118b76284a5eec5ff001219d419e80e70df61bf4776882d1a6240446aa45ff80120cf407386fd0d760de42ff83e915cf45d440683330e4639722ffc0e700121bec37e804706f20924512877b0cea0cf435d85ff14421c945ee45ff9dda20b48aa914a84930cf407380090df61bf42ff83e91b4a2b9c8ba880d178628ac1b98333049207bc03685190a3a144c26285990bc12b9e19e85ff01ce002437e837315ce45d41b981e516120fa4406875714961d6461780c7226613cc2e34c2f825e30bc3d5517586e60fa48ae8a669b4b206c5aa45ff8bfe28ac19e85ff01ce002437d86fd1aaa1aec1bc915522963f0c8ba8dc11b4a37042b083df008e183c262917d0a421c8c8b991331cd145f627184e7095145d6307880d0e460ccc8b9c1cd0d25452e3078a4b0062452c406515586f203240d28c32a297183c7068dc10ffe392e2b08e4aa163203482680c9149517fe19e80e700121bec37e85ff0d7640ac19e8009105a039c37d86fd06f2011c8588eed08362014404864517860f7c6e081af14fa44cc08950b186f2184c5338dc122b93bb67768e0c8bff1aec307918907ee17fc86690b1202318e430785e5231241cc2758dc10a0e1d64525878f025a0ce40f28fa28bff183c8c485ff2162404287cc1ef00d942c66f784cf1c622e5c4ed5011972e27722ffc3790c72183c2f2918909d637042ff878f20990cf619e90f89f1f4574036433d867a039c00490470d763e3c858436b86d61f927c7c6bb1e82450a7b5c5450f3536a62a2866a8b8b15f479c433d80120cf4513877b0cea171407390470df61bf435d87e50b8226341a989bb1a622b845e4848d040236a2785c2131ed536a61b981a9008e044c26280c90a8a15843d0806d05aa) (ReplayFast.packedGroup 6 0x16a44bc4919a2a224644ec91dd070a24144ce51dd93ee16a44c24919850645448ee89d30766478c1be83851231478e099897f153216fc4f151dd8cea15c48ee837d1d473a6c3ed4ab5903a159c55a8669020e3a8a8eec13320822a6640e85670ce219a40b08e990356022c0448a990fa61f443a78794a2a30a0c40e91dc9df720743f7436786ce265a779c34d06a225ea471c5eb0f86144477d88e30c4524868a88a1485071f748df91c105063bcc4e28a151242275c1d982470bc93bce3ee8ef3237f273c50e89ff0cea46de2b88cb89de718044908cad158234ba490cce51de60d2c1c08383237e285450689c5136224844cd4ef3903e4772672c81f236d055e059815701950a0e672881f0bda0a0c3ee8f9f195a3bcc1be838503293bce672881f0f8604cc7448ef3032a1e040238dc5099215743e384a904b600740fe4ef38f863bec099833506660594311851f0a22145c77985eb20a2022c0448179112a044438f87950f9a090c17f4fa193762b044d44ce58bda04cc7d087ef0fba32bc8f18ce50505478e1c28f9e99cb06541be8cdb0b4633927d0cfa123ba0ddc1c08383237e4786506899b1d4e283a8efd1db23be188a8edc51f23b5477609987ee9f4304cc7d082fd070247748efc16702c2115a8eecc1d0c46476e28b87d29f431f747d04b6587722d927d0c133236e1fbc1c18fa1237f06542dd8978a36f04cc8d4c3770fdd45061f388e2a2671b3c4ce43b5938227d44e983b512fd439687289ac9f433e844fa4fd5a266272a6c3c9b30e4a26d211fc9b3131e2f1c4d44133801204cc11f8d871026183c5aa880512be2aea6c3c009047e1f7486c4c5798ae2f746e0423f801204cc8db823f1026183c53fcb55100a0abc53f83f302be19b253fcb550c1e29fc556423f80121f7400491a9236e04cc0048d870de63f5411f91bf1dd645028ecc9d9138e26cc5068985080a0ed265ac7971626205465a87231bde38e211fc797047e271a8ebc195195d47562d189c4a37f1e5c75e819520da2a844c84fd5a36e04cc0048d870de6272c50c89b713422c9c64a8723162627726c3c13300121bfc40887811b0e3f528dbc133001240a48db86f9237d40a6409860f16aa20148148dc0a3a3204c3c04505902614128dbc00902661a6c8db91d123a61f748a051d38d3620541bb8f30a3a33f0c4e587dd1b49473e4e38991139226f41718725232946de00481330d3646dc77590a5228345048e5c9c71f7e26428e3ca0d1f7e266a8a0c6bb228224144ce91b922cf19d465c515f86aa2da28a0c9d9132631cc860c20b12e542964e58a190cea369234dc8111606299c795458b9b32004c7ff4133a36e1a6c00481330dde1bb42c586bb227641dc3bd90e50cca26444df820b20cd3e5e74d918b134d24c641081a907063bf40458e3c84e7074c54e4247822a2f12099c00902661be4852413384e6471c004858b0d3624c441086ff226e3e5c0338133163e0fdc018801b0bd60aa412350bf8ae232ca852c58b00121f7483cd0df239e1b8480ac9e90b4a27da139c69b0b1600244989015104219b40d48e5a8267162c00485ed0266297c13986f90fba1fd486f42738d36162c8608008847f19944d941338bda1a6c00482730df21f7411f838104e641e434d85ed00121be43ee823f0c2242fc0995081859a086a137c77b14310266048826f011e026211fd12f21bd078e045915e8267184400486f90fba3a642c5882105ee04cc27885dd1c7e06840d4806501da033c05b900703c6459a099c6110c1a3a642f58133047e091e1578246a0f3002437c910e92cf259c4d94d6d8a3e1dca139c0090fd609ca123c2471ada04e2793ca1d20f22a52139c58b0dfe1a6c00490151d3224c4410827303f6024415682a505561c6c8a0844f0a760b448524931a2764204370906484e7184474c80090b1620843ee82731e4e24c42ce82a9055e113a793c0091042183474c858b0dfe401c09984f109523c9c8e582a9055e115a8e5c82123960bb481184549e4f06a43318f26a397208437f90a5127a019438d81a10542115a099c5eb125a04cc11f82a9055e113c168841e847f42e438f8ff5054208fa139c2730396086416082cf059a298c22751c78d36162c80a50bf922242fc2535065a0c6271a629c01520c91a6e00487dd0012314c376869b0b161e0446dc6ed0fd61f9c46d8e99238b1784334852f0a1a15aa629c0090fba314c4ff80090b4a27c437c858b1f81314e0048c53238a27dc8e386bb1f7147162c5901318a63f0c8e44c53a38a472c4fb800918a6471e37c85a513d1314e2c589c700121bfc4ce91c718a5473e4fd85a513d94736275860d0bc1472e2c590130cea47263708da4a38f20841bb91371f2e3cec19981e9053e0ab41528a570e361c7c2278457200e0b4427881a1002547168e28cdc8df7004c37d51c58b16470665291310dc246d62d18a108b1700242c586f321bb27c43ee90dc99cb27d44cb89d319ca25fa2c5c00923821f74373858b138e1b9c4fb86f313d21bd44ce85b3130a331c6294919932e274c48c89ac8b17002437987dd21c2002437a91b523821bcc3ee858b110e16947ebc997120a274a2c5c0090de61f74870867500121bcc3ee909d0dea1aec8e28fd7132a26ac18583b903b22e142c5832a9faf3f5c663c81d0de61bd402683830352)))) (q (q (ReplayFast.packedGroup 6 0x106c409857f0f0236962f08e8b1e792d1e4e58a1f0cfa36920bdce9b2126106c07d881510263a6c53f878119aa274c4d68905168e05ec4cb80d11d0d3fce0f98fc892bf144c3b6457f81f6106c409881501fe04cc53388010ffa15fc53f87dd185a0df47f9915d12bd3fce1be833303de418c8c98fcf8b46478211dc23b142130b60fa86a48aff03ec533841b0ffa204c07f813314fe15fc616913b20da065471cc991197b1b245d1457f8fba32bc7e783851f863a6c3ed857f008e1e022bfcfc31b4a15c458e89f90afe27da53fc0fb0836204c8c0441b81f6106c307902914fd106e07d841b01f604cc3098615197a2aec5624cbd81fe04cc8c090c7239a3f3a4afc9c713961af48e7423b8b4627ea082c7251c7103fe07d81331022257c7ac874b1022201c04d8a670542295c30791510fba0a9c61e84a90f961e341558b1f0476317c10c87ef099203fc082871f0396177405b803a8477204404d874b100e299c1508a57163e1a6c74d860f22a21f741538c3d09520aac30a80cf23ca102c38f85dd032a295c3f7834b099208ec0e5803b197a02da4afc0fb10223fcc3078b55100a257c571518ba3ee274a7f9c0fb0d36204409991811fe645447ac87dd18be47848c58caca2a3184c30a8a6715c6201c1539150a317317c0ca51818fba3e7a8a8c7d3187a15a27f9c81108350ed61da89ac9eb32f743ad8ac49c5f218c09240fb8fba03ea61bcc370d9e1b1c4d04c3793da1b244ca4b0f99ca07cc12d825705e2086a141d15113221b3c71740fb826603ec5878377050616b641087ee85073374099828301f62c3c1bb8c3719ca16b41f789fb11771dec48f895511c227043fc83bb077a2e243fa89f90e461cf46d686a51092265c0fa86c916da358c763867f11fe028441b45ada3aa04cc14180fb161e0ddc61b91b51f3e03c42b88ce508421dec23185a311d2249c4ae831117661f6c507867f0d023d642d688bb118a182c30480a114a53d6609989e71e021b1c2498ff70d6d388e3648b6c99cb07b471148bb8ff21fd41d58723066a0ccc35180c503ea07b424088ba986f03ec6728b0f81f60a0c0998b0f1232434409989191d363fcc61b81331232478c099891910423a6c603918a986f04cc48c8e9b1eb230dc7f9c9c1135a25fc1dc8e6a9eb324643a48d2f1b3e1a8c2b38dbd189a3d6261bc1331232478c09989191d3630dc2d48976986f15c40998919081630dc8df4b0f99ba32bc58783ef170a26b2587cb0f0b9a15c42d188e912ba28444d88bdb88160ee48f74b0f81f604cc5d08c4d032a25e42dd89c48273207c17e838123be17842f28b0f17b62e9c22b86a302b21daa07dc283026604e44e789ff13c203ec639cb49120a26344d2837d1e0103ee09c89ff01f627844e789bb075a0c2c2b8893b08020d348c08d7b0fb62dcc6fb882e81f703ec40e8139137604cc6394d2f9a5e352a639c9e1139e0eb48f3898d239a468a09cc28301f604e47f9813318e626f44e5877b081245444c88d138d92082c1aa8b8b97162db2639c133050603ec09c8ff31a2627744e98c7322a2264c364820b1d82164c35b4d138622102c1d98d12a3f7398439183111b5a330a7f9c133103a46848638ff323e347c44e9897b0b6627428f8d15117ea45b45a4890512e9431e1be87ee827304e474d90c711aa252c4898fef137a47c44d350c78b9a431c8fd89dd11b225344e989a90ae2102c8f7c7f90c16182411791ef1ccd47f60e68b7aa3f7431c74d84051a272b042f68d12a3f32324483893f23e3003c3ed413981f604e41414d4b8e921a8c35290831a9504e609991a1103a04e46ffce9b1382274c4d690c70802233c1a6897f1bfe47361c287ee827347348fa8bf71f0604e48f891f78b5225ea09cc81d0fde0e14026810b034a067c3b581390d46006c8418b210bc147d62f285eb1d32420c3af86a2a39b1d2469791cd0d461a94241890914ad47ce779835712ed47c674d91f1134e39944bc51f18ae22d248dfcbb3130d468640e85670fde19c43348a99034a3a64547876b054a1f4a07dccdd01f61e028a8c37b1e013c963a486a30d4a420c0fa81ed1de1396e06283349a5f1d2435186a5210607c40f38ef099fb420c3514cc38fb619f486148e383da2a323e3d0830f6345a444a871e81f732bc07d8f9f06fa1ec408a87c713ae0ecc5e247c7971a34ba3d8c8e30bc903ee3d8819501f620ac62f8cc31d3616ec72d47b19e4a44ba07dc283026606547cf8385008e317c07d87490b5a367c35284a903e2132c3d887c70e3633f476c40fb9d3644bc07d88712341396e86389d7119e26c2661c983171a25ea141c7dd050646fa55ac81d0fde2ad454c42838fba0a0a48cc82119850a0e14191511042246409987ef06ee0e041c18e5aa2a345444fb8571138e27641d989191432258447685cd085a3984560873d0e7e182c8f7c83d109a21a444291ed86222f143ed83911a7a07041088ec0a2a324648a890129d43198475084cca3d717842f283f71f06011c5bc8667099947a61d991e78616233a5a4c31106ae2d228e4c6e11ff5454633a891923913cf61fb84c308da14dc2544b658ae23a8a48cc283103a45441a589191d4a0ddc1c083830fba477474d8ff3208226b45b2899692331f748a8834b1232271c4de91e506fa0e144d38e9b1e7a26428f2c9c123c7) (q (ReplayFast.packedGroup 6 0x1fbc4c8897906962cf2489c9c713922fe44e7894b11aa244c18c89bd097624d44e54bf98c1e204c8ce4935878629144a28b33045e14245f944bb9d8612ea1b5c63b0c7a0dac82786750cfa24d45fc8d2f21be0ee433286ef12323eec3fb872319fa42e2697c67520292fe618c9097202a1b9c6978fba926b208460386650caf0e045fc436b8c760c641b5860f10262d5440283ab055e2eec1f9815f126a204c3eb86750cfa195c7b349359e0a026c7e14657902636ec32b87510cca317c7dd46578cca317c83943f5909a22140e0436b8fae0c6433a867d07ea12ec33290150dde437c18c83b9170a0dac39186a5039a161c19544bba02a1b9c69784ba885b16944f543f586320fd43eb87d50c7618f482b86650df237fc32f86570cb610b449a89e1075a233c4c683851dad24d618c83b906d61c8c35186a5090236f423e81cd03e2079c265832b00da00ec05c812d02d110b6340867f0cea1f5c18c8a1d085a27644b0892b11da286449a83b900c2350c3048bf29bff1be418c8c5f212637fc4ff5093a19e16a48fc897aa0af19f418c881d0de61fbc82b82410e461d245118e6113b5090640e86f30fde159c58387d30d4a0054152824103ed415e1a586750fae28744ec896111da3fbe0078b689d871d245834d158dea47321b3c3671fde30ae18487da86cf04cc817863b06160d9c3078813100a20241578ec321ee3bac58c8aad12be147428c8c2b1a2a278c4fd89f714b227e2615c63b0ce6415c21f87ef0df22ce42f484a9003630aa761c8130c1e201440482af07560c645dd83f302be058c8498f67061632cc2b889d30cca3b0c467897ea17f0e1c3f750939026183c4048319100a0abc1f9815f0e460c2c782874b1b7634544f189f708ea1b048cc4367861604cc81783671a2a27fa603d0970de6430a1b3c3190c7a18ec84983672212301c85f89f70dde41da603c821180e1992884c30b23921f6a1b3c3b92126425c1b391090b4a451c37386f313d1451e8619040a2130c2c735897ea187159c62690b3809238ea84bc91903520e0c7ca909686cf0ee418590bf12fe31341b350978dea013471e5093861642fc4aa88e1123e274c4ff8ac1080a0eb4304860b0fb615dc2ba85851a860e441958849036e20da583c81d0de6159c583507393b2233c4c2428585e60a12817c133205e32ba836cf951f3d300e40f838105fa30fc324818b18053d667ac8f9ea09f43dc7758fc2a05f3e7c18c8f59032940a67cf90178f023e561c180629eb31e040bfc0470df2323c324818902fe2de279fc013002e005445f4f0590221b9c7ac4ef98a3215b2201c7f107de2b044e942858dea1f2a099c04302663be414284031e0a28944e685cd0cea286c33e88f3145227f42b8896d11f22f6a782c675143619f4510831910463c148174f3d85ee07c420d4f059a9a34ba142cef9008604cc18c82850c1e100c33a867d143628841da8d49177641ca201c043139a0efe85f89fc850b010c20186750d0219fc4e68a2913be0a145128463128a0efa763c48100d90efe51483bf0c122cca1dfc3ad061624dc4b688f917e50a1602184030cfa288433a8a1b0d0219fc51489cd13be0eb4185893712da23e41428ac10c12182c5f942858e92010c4e681331df247a44c580fb06160c6414283bf1d8e268c2548d2f1877159c61d4bf3908a2124418887701760c9c195836103bd100e02189cd1452277c1d68ef9061627f44b688f902661734467898b0fee2b044a285090b0e1694193832b13de0d2c1b081cd052e268c41e8849008e21a443b8257080608040ef87370d1e289435a856717e53be60218a2a83b71cec0ed8a949deb28a407f8a1a9d93102c8f64ebd8786233a70dc4631c35253e392894e98bb1934268480390063172755c6e91de90f9e1f38ef8965315cc79f4b03902e2c0c5de8f2a91ef206c47b8b2915593a961a180dd01b63e52617cc2f00d9313e09b8c4e801f00dc0074e9d85e2425a743c0671ec92ce632e8b38998f331c48c47b58a0a1ed26ecc0271bb139f620a9152984706048274065802e0192401c8031845397e38a8eaa9c73207c7524de780d63c12530c27d14c135ee18c8d7a841b1a041064d838cbe360a698c41523350826361820897d301ac5f44b4790463b22186c2f706192a1e3b190b294ff0c2c8a34a578ace3a72479c81b11e51f1e21091f28aff206454344ff8632405a277c08d09dd117627f845c8afb11ac6f34505855e15f220dc37f1cf90ed63a886a4841b1dfc10686b282f71df451f40fb8e92367a021c0fb0a0a1f74021878081ff1d4435187c70d49010e0bd80ff01f604cc0218eed04923e7c1be8da514ce20043fe83350666031414f81e914ae1c6c0429108808703ec0bd8eeb01fe04cc1da87510d461a9424081cd1a623e7c04c913b12121c6c38f853b1b7a132c0218195137a26441718ebd06c21b2411a43b581f605ec07f8133076a02648eb43b581f605ec77591d91d36479420583b50ae22e42124c75104d21a9204cc0990ea21a8c352848103e2299c8394099870a011c62f8eeb1b4a184c30a8a6710021ff41248e5f1a62026426683f70e3d05ee3ee80ff026603ec20d881514fe05ec1be857f168e3a1c8148f011e7a38e44e4502981f6474420d4f3d86fa178478084cf218631e43918bcb0a0d3a1e09980fb01fe) (ReplayFast.packedGroup 6 0x27fa11ac099046a26b44e9891f12aa23843f08249071a3c1455e840906120d3412b89f90cfa219400881d51c0237dc108820f106e220442482671a11095e3a88257107e20045338275222e441c2ee83a484af1d446a4802f04ae3c6a568c6c719c52af63ba8f051bde1d4455e87190e36420c13a827d14d12af63a886ed076a1a8c2408d9b1e362af204ccb6501323362298c0471b3a13342988b2b0ad9026665287970b4602644cd83611fee2b4204cc5a512ba23a42b889e706122f743c88a151306026466a4ccb892a4262661c6e71aa532ae09783a8994b336411a85710b4623a44ae8a111e0a28545eec309069a3fbc6154ad186122da2420cbdd1e3508d66558ca5046a2d944e94235998627d42db8ad1198608d466d425789d634ec72188fe846b27ec3bd86bd123e255447081db04ae265c1b081d905c633fc6b18d39046a11cc6658847108a21044188023061e2dba12bc9fb179208044f186f91f3e011c1c2817f04ae09646d282a514cd388e2b88c2a81331be40bf80989c370c24204834d1d492b6656c880499b72b4466d8d4593663aec4dd4cdb95a2248466d89211a8a180459989d89bff13cc0584d458b4644c2568c7e1049235144088ad11c1d35166558cdd1a8a0fbc59989d29a8b32c4661c57118e719d46154c6f89e609f40414c078dda1fba41dc377104224d2137c0430c7a18ec1b5862510760194159836b06ee09bc5d6d13113ed09be2b8826f1a5e32e2137c5711042195c3f786bb197219d4340896111da2674137820b1bfe1adc06e90329077010c31d84bb06d60ddc410863d107627dc7ad89e30d822eb48d886f51df52eb617a878d1b06115c79d909d180920ee021863b097616941bb8821008618ec31e8f3f1df60bd435d86f5235e360c84e8f3b08ad0fd61418821135a20ec1fa85a513561bb432b89191f2d0fd614189ad008618ec31e83f49077010c4d682830c7618f44d9883b136e1b844dd8eeb1fb920ee4d683f5a12e301c8204283808618f41fa89a7137a20ec14189c1137a272c3bd85a5137e1bb42d4897906fa431c32f8e3d175a011c3eb89910416457a5d6cf011c462642141c043107618ec37384bb137e3c94141483b8086270431d89c710761a6c3078813100a272c40487230ef637045e38e9f0a3a14645708991137e1234742483b9382273c80991bd09771bcc61243f589762eb41fa881318ad0fd66618c6f00861f5c31d863d081620ec4aa88e113a627fc7ad8ac11cc20ecc4a28d43056618241fa8390907719f43ea863b0b4a3514761883b18e6278241dc40b0c4a1f5c6a1883b1c353b0e37686ef110d386e340867f11b2245c4a689dd1bfe036c41888371c36182430588489bff1f546ff483b8fae1f543128ac11cc20ecc41d85ed0e460e4c3c9802f21721a9408a84eb03ea07b40368085018e02dc0688dff8b2e1abc7604d4593d6276c51186ed23f5330e8db89d313fe39844828723132e1bbc6d64c6f808618ec40e86e7218e47c4612c81d0ace1fbc70b8e3a97830dec3778f00975b12ec5d6869b0c1e204c4028e0d0e463f0c6f791b7123e274c4fb89fb13f21af45e383111766465454a8be705c237625d6c0430c7618f45d689d313fe27dc7ad8e6122621c8c396881d13f21e341428905132d2eb62e68571236e1f5c33a89d9143a258447683b31582398420286090c16350c422886310963b225c6d15b13b112ee021863b0c7a23444a389a912920acc2028b8d0fae19d433e8681202226d45fc84bb137626dc1d98ac11cc21cfc304860b108a212c5e04b8da36e26b2124c24914552a8e1b98f00947b1bc478043bf83e633941ddc25b04ae0b0410d4249849204cc1dd904f19ba04cc12483bb19560efc0218c71209e31bc33e91c115460fbc4fc87f50e4600b485c8d45147a1c6c27588951ac12a8e0218c7106ee168c50785a513ce1bb47cf8c2511773cec452c33303ea3fb21dfc13304920eec655881f0cea0ddc49a8ca487770efc657836b19ba010c4528c7106d631bc8db895511c2247c4fd83ef22621fe43fa831113ee0eec1de87230e7a1c9c42289f90fb6340c6a281b3006222ea49ac6e70fdd22968dd881f2351100e2d18a1486d743dc77591d2849332bc551867d0cea1f5c3ea8133126a0dac2018ca521b209244528cc28807010c638840316ca19f43eb840b0b46283c41d8a1486d7010c1b58195202226d486c80ff167b05fc7cf4935967a1a6c49a8403880627fa49ac93516cb168c4eb49358cea2d94373867d171a36b42d18934971b1c8c3a48e6114452d9650e89d9171a283259ec36b1e0a4042551ccaf008646dc4e989051eb2265a4e4c9d7126b266c7fb8bac91e732f44c948a586f6010c63790d903e6339410d82531a320cca1dfcb6513590dae4d889bb0c023e82099c5cd02660d9c4fe88f912da27342b8836b0c7a18ec7e58009114a0efc33a867d143628844798a29126a2f6c512493590460bd43a4878d0f95244e7188b4109b522961b3813306d600244e689fd0ae232cc33a867d0cfe1a0450d8a21114a1fc43078aa30ea23bd4017880518f6196c33284cb008e40b2452c9df080a0eb4185893712da23e45148e61158214243058d4317e50dae5158367826640bc31e863b06ce1f5c1b589c1114a19d433e867f0d02271c48988210b4a26fc37686571232))) (q (q (ReplayFast.packedGroup 6 0x29cc1ff897f06b620aa016c0b1013243dc4ff83ef0fc209244d6802d0dce0c242ce8139132e0d3c10587f907560d041ff83a1074624240978a8e8b3b1b9c07d8749189a377c3528d4b1eb624246528417026a3ab2016d0f713fe27ec01684bf971227e2016d0f713fe20fc4fa8095082e10547ad84f1156e1c8c0168a74865b224c1d040b1816240a404c41ad90062baa058c32d097e02c404c87e10492205458983d915d62ae453382a90b4647842d283810f6a279c22b841718be06b225fc0991dd60cb663880b1813202c41bb832d103e24d2196c0990fc209240588bcd18b607d419685a31422283c65e899a865b20fc7f68f9e8163026405887e1049212fc1964531a13e283a09cc0990dce43dc6018ba1027112fe37380fb19861d246ef86a5189a352c4848ca508fa3c7472685a312a6231420b8f7c816302c4196c5a31362283c101c571213d02c604c87e1049220fc78e90f30fc2092404c8415082e0ffc05885710b4626c4474892712ba266c4a98309069e148c53c417f907e0252070c12f1b9102c63f08249013202c42d1817e816309f40f380e1016213f20bfc09907021bbc87b85a50b52279c4c1804702fe14c41dd8e8d0d42132c6078dbc81c31d4c69d40b19b923c7476f4099816227d407089f9065a27fc04c8ef713ed0266058832d13fe0fbc07089f90cfa274c4fa891f12aa238404c831900222adc3fc89450e661cd41d58849108a216c7f989970416080c56988371a06116c2c685bb01810cb605880e113f219f43f0824901321a6c1ef84bf13f627dc58e8725232645cc7e440e18162274c4fa891f12aa238404c87e1049216741f789ff01c227dc89886750dc221bc19689970d86240c4ab8cdf0f0e1e244a2901d108e16dc2a9432d93ee1c144fa891f12aa23841c6837b065a2adc33a87410e8600443fc89450756212442288e70666212c05c81cd10be16343ed84731c09217e42f84090fb215d441b820f06922da40e1835704d601dc06f40e181621f8412480990b3a274c5e0899706aa102441586e701f6330c3a4886f151631bc3528f5b026a30bc47f8b7501c20cbc59e4c2f88fe42ac881482b841627ec3bd86c917060d022cec69b046a30bc11a869b19b502c62ce882b01623f3a2cec0990b3a1a6c058857110563f0c3f082490b4623a4493895d13ae28345078a150f061cb45d9831506261fd43fb8945207a1c2c2f68609075621242678e431e5a20dc22c907e98d73814451459d905631c4415859d01321f8412483df1e5a31aa2cec82b0b3a31c62d189208b3b1f84124809907be02c42ce81371c9a03a46d7829f19aa201a2cec099016220ac2ce8c6b8b46471c50848b3943226743648fb88b3b1f8412483df1f9207bc5338c5701d22bc428e8513026a178463f8c6a81631f8412480990b3a02c4437c27d15163e2c3c58015026a0e9c7f58e24816302642ce87e1049202c45458c70816302c43f0824901321674545869b105641fc27988b310de1f0c0fc90d51f1a1dd42d18a0d12ae266a058c7e1049202642ce8a8b016231c609b8c7101c23e7a638c137083a004c7e283a30a0a367a5bac1370116038459e83311c9a30845ba4b3d826e02dc63e8c4e81c3031407080b681631f8412480990b3a2a2c058907e95171e3413d8f8a816313cc04c859d0fc20924459808b10de02c46108e250a36244459e84a69167005c20e88b300d2440a531c37b0df20c0a2cec82b0fc2092404c859d04fa2a2c27e81cb14c6086416682cf15d1298e3f082491f920f6c1ee850518e2298a545c7e104920264415859d19b609f40f281e91fc61eac6b68513151631c66388f3899b709f400c83df1c663cb41d3812f149602d48838fe28b3b1f841248099185e338c66d833306720df40ab83a7074609d413d841d0b3a022c0418ee30f26031c535ca6b00d9336e71283db09d61674803813719b617ac01690b899c71f841248ce303f2224c15682ab220e0e82671c7e104920dec0f7859d200e04dc66d8a5516ea00b432490b9184213ac7124cdb8ee635b45404b75826e3ce485385eb073213ac5ba459d89e616743b98d6d0a3a39644378c7f98fe19222cec4f321c616748b490fb1d1130be1ef8eed185e33563f48332985f30bc0fc82ad220e3cda617c1ef14ce2bc43ab8c2e994b1d745e54b2b80d2019c3b74abd83da44f2415c7e10492026455e882b0dce31bc595801d03da2a3c03490d507ba04bc3d583a304ee107404584f720312cae6378b2b18ad31be03381f5151d315e712806d025e03a25b2ce251c4e0cd40fa815701d12cae3ae86a309021e02415c7e10492026425f8f9f10560df46038780957b1f841248099097e2af437380fb19861d246ef86a503da07d459591031c4a01b4855841d1842020c0638c4e96571204275847f0a36390c7e888c4957b02643f08249178220fc88183ff14e62af41a585a31fee37cc4c14abd9c4a440c713833503ea055c3d5806d04f60594063841d18de17a2539c37d0fd920fe3a984eb22d242e487190fb09c217ac09b90948fdb3894713833503ea032403644bf98ae0f7c11a883f0ffa184c30a8a67097e02d471381371c9a1fb4563826d221a1a9a41fc3df15e22aec3b28767025e1eac5638daf04ee29cc20e42358ea212fc35580310d49026604c89ad13a608d41f782579666) (ReplayFast.packedGroup 6 0x37221f2c451089e069c16282bf1b921c6a176c41f0f2624f422740999e760f9427587531de1003e016800f0c7618f4216882101321964306860f0c223a64127806500263d6c27e87b9013a15c446d424f85da202a04cc02d001e18ec31e842d10422bac04c8065082a437c5d6824f0bbf16a445f424f904224641c181a91c7a1bfc1278454813300b4216882115d6003c31e80990f72210469884150f7237bc41090b50bbe223461b88ffa0822942446c38122b1210631e863b0fe73d6c79f85b312811ee648c8383035238f4377804c8bbf0eac2ef86ef12321fdc7dd8727233d177e026815d11b641d43fb415d870606a471e4099805a10b4410883f1e3a026462d8377179a34c40fa8f55066a01b40ae8456813310b4007883f1e3a00b431e863b0132025484185df082a0e9c00a827514d113b64108383238510b6016800f0c7a18ec21685ed0bb6183c276806521be1fe42ecc3ab163913b6016842d0c1e3a6400786110c1a17642ed863d0c761a1c34d87f309da389458e80128d3709d46e4871e885b00b4007863b094e18f41c685cd11fe259c7e18def17fe019452f90b5175a0acc3dc88410fea15c41d586090fb62c7418985a9085a41bc09781370bbe22fc385870d078a02d41be8267039a2214446869b200e079461b896b11651a6e7e1845908de136c23885290d2e1a6a5ffc00f12ce23fc016863b094e18f44098809100a0f8c1ef8f1b0a26390c63380cd17fe32842f4839b073a187c66a801518c630dc2854c63870a44643f7824f021d2ffe8298fbb233e296452ad03913c5259e47f802d001e18f431d893100ca09ec86f8bad12ce16a445f837d14aa38943d58e27055a387252ac06b09d62954390872311de2ffc4204967975a15c44b383091a5e1f6a498c813016123fe0168687004223fc85a8def0fe62f0461b8f1120de2944216872716b624b62d289948fe742d467187b90a123b943f9830919b610244658e01069a2dec0da84270126333c72781df02963d8247fc02d0042003c31e883f0132420c2ef8cb5083a408c58e8723075621063fb90de8043204c4208808801f00b456c802111fe297c86f8e49005a2b6447f800f1aea41045d648ff804200b4007882115b247143068e9918c60134498892d0bda23fa631c3810dde0bdc0f889190096096a5b2cc2f0d46144c0364a6187063d2a496c3771cde2d9247fd0b511b641d43fa48db917a26ac4bb85b3135922f61848bb31f750086007802d15b222f446d85e5026a008246dd0df0bda183474c8f1d11b6441c46fc7230fe9236e74c8ae717c6354a463c3091cd522fe4c486e1130922f6016800f104220fc27e80e109e23afa070ce5914e2425407085e289fb20fc3088e991b9209d488391170bba3ab2007c02d15b231fc00790df09fa297c7e18def0fea17b42f084cf0e16287c3708a1689fb00843068e9904ea13f4477841d220e31f472f892c89fb43cc70c85050bba1c7a010ca710bc245ec79c8d53002a298470f82ab09f9003e63f802d15b2003c010801b026e429c53885eb083a183404684f6804300b456c8c7f001e13b42f09083004222f400e81ed11b62a3245ed083216a338c63187230fe61aac66d81cd16f6402a010c02d15b231fc00784ed01de008466a44ed805a17b430686111d32338c04ec1f5090900862f285e120d243ac09784ed185e1bbc71f88db0fd601340d58bf7021d003e016800f083a408c3aa8f64801f20fc01690a721e6440c6c3800f1fa604bc6e482211ac1003e45e88c7117e007c01088ff11be0274363877b092615c4615800f0d6d361e2798e591d32141488b4cff9dfe102467f4d53a00e13cc72c860d091624b44888f6b094d33fe37089d899c741bc85a8b332015336e4ee8c0913b5335646088bf003e374c47f4cb59fa6440c6da83a914d31c545344c7f805a2b6404581350bca17ac2f6860d1d323864841817d1c7e30bc86f90a118fb441c13a8505074d30be35482ad0d452f4e09a8bd2981f300c09a90a71fa6020a601c089011637fa5aacdb51d322f4a56cc8130c1e2d5456c8f1b0a3219a25d0cebb1365214e476892b12c2214a5bac51f0edd2dbe1a88b6e967b086c12c41ad902a06b2016c7dd005927264e489c4967702d459bc12f163b37841d34b1b89e646943c68b3696271f4c3e482c505fd2ae64f491ab12ae265253cca1d13e211d47e34a758e5a26d20fec1fd077524d62db85bb12f9235e1848ebc90bf132c26485150ad920ae2c1832690071bbc1bd83be8d3728644f486c716a2285a285c34f0b3a22cc6f7869b12ae142a3dac725178d1a6e4598def1f861a6c008840901263c44392823f178e1a4c63a830903aa242c46b469b92ae267a2cec34d06aa263a2a8cd87136d12fe1a68b3a819f058c067434f93262e8c4ed4249855e0ff209cc51d091502c62a88ad88133438c07085e8805b02c44fa8099005a16dc4f18f951ced00b6058802d13ee27d404c87e1049227ec8988b1d102a3bac58983d915d632d44fc861314ce278c1548ba3132e0e047a38c5f08ae105c58d402d816202643f0824921ee00b462d83d306ee07b40fa81390dce207c698834f01d2315c09b875d11fe0fbe23f86a2869f07d40f680fb19861d247ad8c2f16ea020a09cc0b101321f84124802d21ee27fc1f789fb097e2f344cb883f2206)) (q (ReplayFast.packedGroup 6 0x42c5fb80cd02c62c72488c27b15d11ede0658285001e00b47098099103a1edc3d1c6bb0f46230613d84850e351ede3e887c9057e12142eccdc712cd12166558c1c87cb032c142800f005a384c04c881d07ca1aec24282c914f217643db88418e362cea2eccf290b6a2cea242c3e50d76032c04684a7050a003c0168e130132429c2ec903b090a1e8e59d8a788bb320743348e9904da0bbc3e7850507410f960658285009a003c0168e130132207453c83e505861f2c2da8ab91f86121e4208b11127907fe044808d12221d3c04281ff12dd0f9601683e50aca0224709881d214e03bc24386110cc6033408590be890f23fc2f2812f00da0bbc3e582d304922fc410b4485991a244404243e5903a1f441778c28865b04bc12440cb850a0264007802d1c26207424380cb07ca17643d687a3083a429c334860d0c22389419684848f471e8c01887ad011629a4253879502fa21bc84e89110cd638940418ae71d311766016800f01320a141f2848701961aec2ec85650abe2d4c20e8013002e00547ad8f3f22063f844604b539c4a04d45e983a70c223a64449827516a602d22ecce13103a176420e90a711a619a43e7860d0c223a64541c2ad0909176640e8c35026a234c1d18db507521f3c1ee8e99150646421f2c02d001e121c065881d07ca17643d6841d186b05f433845d987ca00b40078487083a05f42ec82850132003c0168e13090e032c53c83e5083a1aec3db8bd31d323b7459dcab91f7224f623a8fe6908327dc71189b28bb300b440e867087cb00b40078e1301320a1424380cb0d760f943ba8a6914f22cec3c58ab91fca3ee21f2c02d001e384c04c828507ca234c01688410abe1762420c02d090e20743e785b51b8e092438083a08fe734dc00b88408e03305c541801d002a1bfe252900c8b6b3a1c60e43e5801e00b47098487214e032c09a83e5005a04d40cf85b50c1a3862243c63b0c7a1762065c2850132003c0168e13103a24f4065841d011604d437f8795180621bc2438ee301061c0474c8e2515cd1bfe7b185651c4a0e9c75c82a31869032e016800f103a24f486382850132384c85388d318c629a43f9855f187a1e2c37f8dc71d32032c5f44c63980a1f2c71291030ee2371c15680b4927b0a14007802d103a24f485f4c3993e216fc4c64bff928216fc79f493d850a0134007802d1c26026440e8a79127a10740458135033e061c2f2810b0bda18343088e99019a2d4c5c38ae6927b24f4469c8d305fd24f6853893d0eea29a459d855f187a19a474c850514992cee69b89570df529a60458c0f0f2924f67b18c050f96157c5768135025e34dc00b80150df63074361884197462302142c00f005a207437a896b001e00b4709881d0dea4734420863b0c7a1fcc0258099050a0ffc49e42859c26207417986f514d20a146028b3b1b6e0ea413d8dc6908300b4007881d0dea47340258e13108202241798bff06f6096412d8f85042607bc85380851d3243aa5ffc00f10820bcc044802d103a1bd48e6804b0132384c5ff88ef1f0a0a146028255055a30d674c8f390ee12ffe0078841005a207437a91cd0096384c17986f514d20a146028aed167704bc03682491f6d2bb670c85e494d3022404682cb1cf20ea41d08255025e0882420c02d001e207437a884112d70dec3f74841805a003c40e86f5239a384c420841d085a157c37f86111d320be461e82a312cf09241d04841805a003c42083ff103a1bd48e68e13127b418482089d3135a235c4bf4841826a207437a91cd1c26196685383e581d606340cd8db6813300b4007881d0dce026431d863d07ca19643f98841127a23bc16182c915ca1f2c3af87aa927b24f409781570ed62fa4036856515da2b9249ec3a30752389415f8ae4911b0b0c3e8465987ca00b404c863d0c76003c373881d218e352c2ec865911de0b0c3e88ae50f9619543b5812f0bd2420c27b801d19d519667098659025e2a3c1108b5c8cb336dc1d4861104ee17a48418cea8bb33d6c2d28f3e87cb00b404c863d0c76003c373881d239a012c401842d05e62b9432c812f0bb2003c0168e13013218f431d881d0dce47340258803085a0f94477888d05090f96007802d1c26026440e86e7239a012c401863d0c7610b41798ae50cb204bc1f2888d8e462232475c97711b716a44d6488d8fee1e4e4f0840920c10f9640e88eb0509026600786e7005a207404c83e5011a157c20e888d0f261bfc3088e990ed630f4469c29d22d522362af86e7103a473437f86111d321dac17c8c3c8dff19bc66285e487cb00b4007809907ca1bfc3c9888d0fe6234c30686111d322d4c04e48d3903a29c44698b3b03da07d446d48ff94e209dc13688dba1d60212469ce2507ba1594469488d8f262106373881d217d1e4e02686e71c26207486391f5025e3e0c5fb876b151e042c35182211212420c1d085e111de107416186630fa11bfe01686e7103a47340258803085a0bcc57286590c2230d232cc2f30dce1dac036828503e239e412a442d9cea3d6c4a08e6512910f9640e8cc30e9230e459084830aca19a204cc6e7005a04d48fa400f805a1f84007836705060fd404c826f06d60bb64e389cb0dc2273a04cc02d0fc20d9c14183f506ee2084021863d0c761ee40258e6f100630dc04c8def11fd026604c82ed07ca0b0c8118457034e) (ReplayFast.packedGroup 6 0x4bc03685610902130a196cee50e4e41d4478896517ba276a182c3e5060903b64f089bb134a16740ff40cf805a008400786ed013208fc868832d20ba17b45e9841d01da0b242da81371c9a033c05b432d805a0264010800f047e434419683e5a0461c8c6e4812f17d62c72196c02d01320c1620e863d1d2e441c74c8bd2847f011c1c28e4b083a023411040b194be37bc05887f7206a456c1e1823f136d02c650e89bb164e269204cc02d001e02c4070809903f72eb43c988bf19fe2d845d040b183f602240468099001e00b4058822104932eb42b88fc121521b844ec88ed12c22f744d942218df2011c8e683851c76199c71e40b183f6023404c802d001e204c3078809100a02c462f83e11e36187c4af83070ac2147438082d3042e007425484c30d76142a0fdc02d001e07ec07080990442187c12480650c76156c8538277200e0c141d183a1198a09c474c866a860b0eac7ae866b0bda1fe43c942778ab6126c5cd8fe8849303841f24221805a003c0fd80e1013203ac032863b09e2429c110900717c63f4c1968e28844300b431d8e591b0e183487941fb8132003c0168221049208647e08bad0ae207ec7e18a5f1bde42a43ed8309047d07ee18280eb00ca18ec85381fb17c609f424281ca83f718ec80381fb1cb2361c2f68e9904ea237c1584249805a1be402391cd070a3a8418191eb229e086a110c81315b202c462f863b0c7a005400986fb1a6e1b0c3f940e19026183c40483e31e3615846d34099805a003c37680210132092402490bf01c2023471d86610cb629c413b40e1849202640168021001e1bb40708219094a10b431d90a70441038604c802d00420382124c099005a008400786ed0492022407685b5026e02dc0678b1c8b6b022404685b5010a084c0f3896e8b6b11f435187230f26462c52288ea8493003c016809900421bb407084a5085a18ec85385b50caa079c59582490d522fc424090af00d919565d585b484932cac12445b5948611f404344a580420f9631e81350cb10386075842d0c760382075c63d181d02660168021001e1bb404c80eb07ca02342528277003604dc58e8db507520ff40348e9909ee1c0213bc4a704ee0e841d48485025e092435244a5811a09ec48882cf094a2bbc25344a5894a2f8a253cceb08fa0212252c48512dd0f96376802101d608641f2863b214e129411040218c1e0082252cbf9107e0f94879863b09e245ec6c38505214e4252070c4f101c2184434d8e988443088425384ed08fa120435084a5010d13b65ae86a8894f2d743524221894e1aa43518b2b0441129e23e8481010e121435284a5a15e1dba242c909195608821f2c9491a6e39d4142c34d081207fe1848a6c81d704d45aa40998dda00b402391cd070a204c04c80891c7a197c85380ef1ffd0266181821b03ce2fc468c825a801f00b43f0800f01320d9c14183f5107609bc8704099805a003c04c80eb18b60f4c1bb833503fe0a140ab83a7189a224a142c91909da1bd402641ff903a0ddc0ff841707a6316c3dc81ed03ea055c74c80e90bd2420c66141ff87a6292422881a902ad03ae04c800f005a384c40e80eb082e10541f28c4d009a29e432a8bff050a12143c585b5094a07fa242c7b70f450f96016881d0dce1ee4873863b03fe14ec2428c3d0ebe1dac74c81a701e907fe2af863b0fa20bec21c8e990cdd03ae007802d1c2602640758089212e07fc6268c39094e1dd43c683e50f6f2c4489989e8894f003c04c80eb03fe00b46268089212e384c61c84a70d7623043d1d1350f060f968d68fc31fca0f92380c39d0bd1129e17a881d180a1f4478e880b0cba198c47f83a083ff0bd4016881d0dce07fc57282cb1f5d0f9657f89f681d7003c0168e1301d602642538c4d009a19541428a6917fe1e2c1f246ff93ee27a48b7899c894f00b440e86e7189a352c3ca863b0a7612145728c3d1e3a122e600876a890b0bec7a040eb801e00b4709809903fe31340268485094e195414290a701d62f645ff84a51b8e1c047d7806b0c1a122a252c55f103a42f40188e9921d619bc25281a71a7e01b232accc70c7a0572253d09d0129121601681ff1c26207448c8285214e12140758bd917fe157c3e887c905f63a643b8848ba1d6138c37f4485850a303c5ff855f0b6a1f22142c63b0c7a2ffa0ffc02d103a1b9c62681ff0aca3c741428b5d19750a162b28f1d0ebe1dac3df8e99034e04bc636816883ff1f443e482fb0ed63a64065c1a70ce50266007802d1c26026414280cb03fe12143c682cb05a20e8471283dd0aca183424586bb2361122e40e90c71b4d1216016800f103a026414281ff0196384c24282c30592122c35d8a8b1f722ae42d29192891730143e58e250f5639340338a82890b121435d88c12361121601684871c4a159440e90c70909121e1d183a1025e04dc44980b4890b00b440e87d10f920afc17784851b8e3a646d341ff81960a14007802d1c2602640ff878d07cb3f0c53c8487157107fe0658285001e00b4709809907ca195416182cd059229e43d186bb10821aec04684a70e461fdc1d590351c9a07fc7f28ab883ff427424581fe8f4700b47098a79009a20743e887cb0cba1c8c85f893d17d6393232ac3e501960a14026800f005a384c04c881d0f6e19742b286550f46023485f8911127a006c7ed493d98ce)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x314a498c12522ed24a6399873510911f0639e8dfc8333066421542079102228c3e0407b85c6081c03d842a92270114448c2e5112222b2488c6e90ad102d686a80b491ff1d7c3e648f1824a06dc1ca421588c62ee20e4c1c9042923ae20d81c5043523061a989ac91670d4c4db488d824a0e52420c29f05011b7e0f9837906650b86170872b0f39196636e86df13290c1e1838a250cb22862183cc651b0a268a176c2ed144a286436b89ec85db0c1c17689ee907f27bc23a8a1a907716e43f9c9d7141a1ee635f8b96860f1b4418347b78d8a28423d5ca8f0f4707c403647938ea224a41da43fb889e115478e8f3b055e057c1fd47738d96279a380c89909311b4e2298103089d199e71a87e48cc3011c12a465f808e38ea32cc6d9134119564d28737134117661c4844c8b6b1414781456d95be2872289c4ff146226e2285c6f11e5d13f61a9835f12ed13b61bf8bee897707b435544a7944e26dc1dc89ca894b3c4c1d144418882111c71e4487937e271c74f89c0890b07d468344358fb20e4a218c3e50d961b343a48dad132910b636286cb13d90fd6025825487cb1afc36589e886d72aec036880d05561a921b3c3791e010d3e228918308a90cfe78e83a2860f1b744f442ed8da6286a141ca27134a2d6c4f0427fa2ae271213bca2114361cb4514426f8326109a125c7230d46297a0d6c1ad1365090628b856c8443224c1d341ff820e01220f5c47514a906b604a907282ff09d43a7871a81f709c41d340cf963a313a04ec7791c61026640a8aea812b0c244d9409189023c6a021c6f9070a39ea018c81d1a2900be02383851ffd00863ee800f805a1f84007802106ce010c14183f50c7620841bb836b0976301c13782ec804300b400780210062018c7ca86f30ace0ddc861863b1c7210d40174031805a0084410800f0cae00c462d83d306ee34c47aa8c0708ae0cd444980658352055c1d34031805a00844108c49001e195c0188417082a0244032863b0ab619a433884351d3206a43f786bb013a1c8c8838a5e8123105420b83ff1042195c603834b012218ec75481ff1a6d024620a8417086a37d42ad84fd002e00540098d37003e1b247d64031805a0084410800f0cae06b404c80950ed2024431d863d00ca033c07580310fd639f478e860d0a4219cc8be8b3881d7208432b89192165033e2b0865d1e3a093c59b806c812300840168821001e06b404c80950ed2187c85391371e3a2bb41d08135025e024403684311d5e401c13b8064812b008401681ad013203ac04a863b00ca09ec57780ef07522fdc53081fa816322fc4c64095805a003c0108821226e025204ec1eb1e4d026601680211042003c32b86ed123201240bf802f0c7618f471d85610cba3c7422983a1057e0a7413f402f90421bb432b91371e3a2bb427683a1025e11f4484806d207e3582010c02d001e008440e86f30ace1fbc04c802f184a431c31d8a98813302c431e8c34805f00bc016800f00421bcc40e87ef1c26159c04c8ab50c7618f471d809d0de6317c125842d0fa21f4c16585d881331bcc40e91a10c7618f4120875f0ed63a640978dbb02be0e8a017c02d001e0084379881d0ace02640178ab50c7a02c6477888d083900be37991a10c7a00ba04cc02d001e0084379881d0fde384c2b380eb005e2ad431d8e3b0132027685f81071b7618346c940998de6317c125842d0f1a1f42017c0fb0e920902010c02d013202c401780cf0042027412488b31bde1b844ab89a0813b204c30783df1011008604c802f019e003c0168021060e2cac1108e250ede02741518e4c844300b40078099016200bc06783070e461bb430685610902144c261848d0bc2189411043078dda0f92110cdef0442082c1838ad3143d0c1e3648305069d08864cb91b9133e165c569833f1765033e01689310442033c1838e250ee6019c5738a82860f1834275919111de10741648720844320fc06787551d321eac13d871523221072017c0b1013200b4110848707560f7c7128fc1209218347e0802f0e461fda017c4eb1c8634ec0179006844302c404c802d001e1bb401082210c3e0f942428561090213341838048890b3894526876e87cb1a9435181ed03ea120462b43079bde1bb40168a7306fa01a4035860d0ac21204672830716ca1a8c26182170bc21c8c63d919705a609741f2832d143d0f966f7832d13b60c144cf432d8cfa1c32182c6c916b50926513823f934a32f45114221907e440a058c099005a003c37c837b0fde2f0440980b1047e07ee86881eb8bbe2eb2070c1570669033e8119107083a3a6431e8f3881630264016800f0162033c37c837b0fde204c5e0876914be41243fa83ab0bda3f241d18f2d03de04dc8038c5708f615842738520819f00b437c837b0fde204c058910301d61834275917b217217a4110872302ae2fac19a40b197821be41bd87ef102617344ff88fd12762874513857119f219d435e80b114462d4424a84970fb631ac48940b18df20dec3f7881313fe440c075860d22f608848674099801e00b404c80cf01c208fc0f580b11026183c40488051e360e6c54041eb805a003c04c80e1047e033c498824881c3033c007802d01c207ea067c09907fe00b400786ed0042033c076830520ba17b48548bd3083a0234164832d0fee0eac72684a7003a40c42548b1d03d6) (q (ReplayFast.packedGroup 6 0x21404180128df70f7c78f8e32879f0f7c4038809154e2aec3b3815b21aa07b4074414d86520c940a68299079d162e3a88d50807f00fc1dd45438ace1bdc265404185fa1bdc5e7403f94ca150a01dc20b1715007e3eb8b6c802f0d340404013805e005400b8013008200ec6cc803f0df63d6c2d185a50b52254c79f89411006007c45881110b16063c0d48a631cea34dc1718355081210aa458c02f0df63d6c2d4894106fa252418483851a6e0e0c73a834b19c1200e3798dbe8df71f74017cfcb0df600bc3f246fb8df60d6473a46fb802a005c009803b1b320d74458835f06a625044a48b0d007a3eaa323c567098900be00a80170026010401d86bb005e3f2c36586c5127900be00a8017002600ec6cc8647003e1af436386c90df63cfc4588803005e25042d487dd1eb5191e5888f3f002a005c00980410d7600ec265856712a6366401086470b462bba588c017002a004c36788b10fba3d6c2d585b312a600c44a0493d927a3cfc2658567216d1e9603382750f492c3e40c8c4295eb1d5476e4aef8b423d6a576c9ff0b5e2632573c1670c412ad628a851b0cdd038e023837901ca038c55a804095730fa43ad8ddc9533146c86a861c952b1f7448c81a9198e05740458e3e95170c4454585a919c225d2545cce1132d06ae71d808b191e19a43388161035529de3ee86ed0ace20746128c07011a0ddc70b8f630a7e132a32bc8210cad14ae28281670d56146c23590c900d9001e00380a51652362c29584dc92b70624088493593ea27fc2f889f291d70e9c1d0818311dd23161ff83a10efb102c8a646d39406282c3968a048cf717dc4f04491841612443be86b68c933c6c1d145e79362275c2e3c409097d155639c895a8a8720243ac8bbc89f3123c2488a4088b7116c24c428f952a1e7433d828f043e448a25bce91141617bc50a444b926a279c2df8982888318fc7a743bb900e20141f08bbc861b0f0c19342599e7a3b1a11bc06d15762f2a07cc37f008e23ac12c403d807a011c1bf810f018a08dc276819d08820c342258b0d15ce00f4276804706fe043c0628b0d153203e411b8441033a0c342258e3b07762c3c0f7806d0ac62482225c5a1093a3e8a220c237007a3d3c046803d09da06741bf8047096e1be462f844108963cb459e44b7807a011c5868a2a846f03e401e8047161a08dc64786f10dee1be485d42458dc2281a11bc03d09da0674023837f021e03145868649061a29dc023837f007a13b40ce830d161a2a6411b8244861b07947858014848b011c1bf803d021e031458688c5048a1be46f54245961e39fa11bc649003a1f74323800907763de487c40f981f200f4023837f021e031454c8a8b0b8e13b40ce849b002e0bc424e823715b6010c3ef4237807a13b4023837f021e031454c8a8b0b8e067424d801705e212741f486d3102a1f7a07cc04706fe00f408780c515322a2c2e383e9161a03e42f3806c81f311ec26484c50dee155477c8517101900f61bf8047046e1bc437c8009096e038c54c854307d22a2c01e849d16120ccc07c81ef048a01b4226847b061a13e42624a378a3e18722a1ca370a860c3625b80e501c608dc37c8009153204ec1bf804715720bc41668251061a0794036803d08f613a48744ab99b32107c24f83d3074e09d413e806d007a11ec6284543946e08dc37c84b70de2039407186f706fe011c3b48aed007a2ae40f2903b206e0fdc7858d99208e187c2a1863f1f352bb654c84b7046e1be400486f1008e007424e84f9098a11ec79d806d03de0c34890821a95330dfc06481a3186513e681d846f0a1a14bc27c4a37896e0394071837f008e28dc55c849d098a3ddc54c4ae9944a29745104a9986fe2a6461981a315012a661bf80c901f22a6255cc03d03ca3c2c6cc849f098a155486d4a37896e0394071837f008e2ae407c81a3146e3664540847b007a07947854a37811a28dc00e847b04360c340364a37946e00f255cc4b7046e1bc481b86f901ca1bdc1bf80471866032454c847b1b6607947858d99208e3e6c31f8ab895cf1be451544b7846e1be41bf8047096e2fec71e44b7846e1be437886f706fe011c0c3819d1866032454c806b15ce12dc5748a2b177a2cfc8234ae9831219ac5154ae7830e2a6437c8ae71b6611ec262856114552b9e0c38a9903121be4378801d157228aa56cc5730ae227ca55cc561098a2c7c3354a8b83ca0fa47d4423786fe011c11b808b01ca2c3c545801d1d012a2e1bf8237033a30cc06480e5008e2c3c0458e3b030e0eec0f7833100da2bd42b085170a322034490c9210b462eb211bc23706fe011c06280c901f22ad46d98a8b099212740774ab5803a07946728acf002a03bc24f8e7e951736cc23d8f3b00da0bdc5454a999e7635e40364a8b967a2a0e046808905e2096456d844c95033cec7b8806c846f0dfc0238335046e09642218c32846f0dfc619837f066e08dc0f283351be2011c0d4819d088e043c023821b011a0b3c602885f0b3e12a453cc01b01dd294e29a85410ce1029e053814d14a529a61f48815100d29864098807100a295630b8dc0949b0f0c67341719b921aac0fa81ed1de21444036416f82e205bc1a14a438b721eda4b3c2e3029206624b2c379147922b61ac913e90f701140ee887b1159257e33b8d6e86af0d5c4c549398e9e24e43e5493d802e) (ReplayFast.packedGroup 6 0x26dc3ee89fb1c820c443fa87f920261c8c59283ab1c3e3cb4531c21b14c534de6978cf516662772697cd070bee33d268ac9a1041627747ea8cf51dfe34543768e01136e29cc24080210d46281c68cc7231c8d345647a896913ba268477f8a1912ae1e24361820b06aa1f744fd86fd1a0f008450346fd8cea39041898315068e1bf456e4cf59a1a33d451340858b1e319404290a499eb341c4db8cf5010a317c7ea4d078b1e3fec2d18a1110260c2462f8bb3143e00fc7ea43f187e20cd267fc197144e33d640991b499cf07643494aed95da2852671c40913510cc60b182ab06620fca670c81315ad336e4d48cd186123342166c2cd0431335632681950b6e26fa668cbb313b5331e4d4898f1a46102401d4cbb8ff232562fb8998887f3e0421f8ae71ecd2e365c689e094d326d44d489b7129e26ca4a9c73f1ba9204633289788f8f2a4c4c046f58f8e3bcc4d4437b89ae3c5a09cc1390de60dec3ee908686f7254c1bd81390de61bd402688110fba06a41c1815d198e1e4c0c48cba94cf185c5564953a23604e21bdc37b02721bcc3ee8b030f0115762b98a02897b15cc4cc437b8fba12f409c86f306f512f64a981390dea157437985a5097915764fb89c1135a274c64a8996897b27a44d589bf132a32544e843f58b56221a1bdce130f010b0604580890f2906be4ea8405138504e60d7881102723cac707874b12a63a6c3ee8fc3001e2b643ed40b7816e020a09cc1af15c605943b189530e962c8c28287610fba04e416080b518c60dec3c0801d009212246e242c1835e1d8c53389530e962b8c0ad85050e460fd209cc1af0ec6299c3ee89530e962c8c5718761102204e43c081af0ec6299c3ee89530e962c8c571815b0a0a1c8c408855d05820fd405a8c63003a012425484c887eb1f7456c8387074e09747e187db061226d476d870c870f3f0c75142c198be3e7a09cc7dd15b22c8c0b2816102b6141409c8b1f097a006c00e87ef016a41b41608d151f3d0b061c3810b01de061c70c88b0835f20444028807058201ac8ed86170a2e06bc534896b162506be40881af087a1fba0d7c167162606bc1f942c18fba2044402880702ce254c0368dc1155a3c6c15082ab054e1f4c3e58c3d19a2183c2b38ad905820fd44584b999b22280a458ce9b11610fd601883f485830b0410d8795003a2e62668c02d0c39254e3ad86e71022254a4a4c94910090b0616782c10f9532960d4882308ad1dc63748ca48a3f147c1568c1d0ed61dc2662c99f0e5a26723d7c7af06011e4e3c98bbc997706a47038f528f270fac76641718ea2351c3c98170996b1de43cd4cab86b629b2653c3e91943206c40746798a4a19e251bc809146e201a602c3f11809314640a83e9194e314460d4c9b9c1a24f42828a60989f204c8e647578eae313a480c0c91201238e00e88e298ff1a8c23f806c98cb1bb46328c2907e2318a545cbf5151531f64098a6118d60fc455d4c6d900a33444034a9985fe1f320b8ca99101900361e787511c1a2a9c006816702e131ae40388090ece2ef2633c0c7010531963b38c2c98c70df47a24c578e9232ea629c45108ae0b0c180437b86f60cd2628c3772281313e3a88aa7100a059c03682ab0a5635823abc757100a312653e858b8a36162a621c6a30d4a1ec44848c398afa14ec38d4c358f161e340094c298dda08da37dc08b0df5309672389ae95231c6c29d871e90bf062c00941b1808e1be47ff8b79003606c404584a910bd025e33a847308ee00a42b98bc90ef62b843ed8ee1037a362c2e98097015614a441b888111461374392919515122cbc5484bff8d7a257c4b1873909b92fee0de86bd0cea17d42fc828f1b9e2fec34a428f8d7a076c39d828e97f706f41849122848327b44f886e113d106be3ee8f9f0042186c5ff880110222fec0d7878083070e9c1d08183083906be1c286f9008e0904045808d083a38f40d783a28483090471d4c059786201a5ffd10f18be46025fdc02117f628043ee8c9a97f7008430d8087102a0f642b98bfb13620c243ed8bb30cea283c5538a0c97f716ec2b980210c36021c40a83d917f625dc1848bb3130e1f6c553867513092fee010861b102a317c8874b6f86122dba538ce5914e2020a5fccbf709492fbe13e83a686e3208c1b84bd98cfe33d25e9ca29223e277a5dccd7322512e8615681f897373da46ca898a9717105c1d04b5d9dde0b245aac41700252d4e40d81a11d96114259fcf1d082e114a59ec62f14152cee40d8aad08a12ce63fc8a288dab287436a89a4966f0a741804b298faa00e401a859696230c444e04b0d8d9a264a2a1c0470a85038e24e80e295df00d401b8b6295930dfc5644ad787762aec30c83e3101116b61bb85ac94cb1d444a9c8050d46252628d8ac4928324fc4a1896d18be254249ec8090c32306a47dc9d51aca2662473c7dd15b122c63ed867520c91bee046841c810f021c4098085230102ce74986b2810f02cc010808681670f7c40388090a3e0f3c00c80b5183601b46d780b31bcd02d603388fa810f0f7c40388090a3e0f3c56b82a300da02d40b281c711cd02161ef837d06660cd401080c9018a1bec14f806d010a201c28f8808810b0f7c1be83350192008406286fb0666071c14f8815010a02241408a4b010601b4045881109d22e02042c13b163a10741d14083810e))) (q (ReplayFast.packedGroup 6 0x1f745e089c1134e15e45ee43458fae1abc1a246358de20efa2ecc7dd1959164e3ee89c08adf0bf42b386f700821f4c3a5875b0ec62b8c5918371034e1504299cd0b08a60b44009449b83e22ef2147c30f01760ca203dc35500f5016e02d828e889704e462840a7804a029a218c361149902ce33a80b283b71b345d14137886210b2095c6bd03b5020e0958082826304c404140c38186020a062c0c50105033609b808281430284041401b8036033209dc01b0275006600c813a81df0064077443f930237e44c643fb8cf627520cdc18f0cd504ce51d87e5002b1b344d04009801237243a88723002a02bc3ee8133033626ec4ff85a513e2195c4f085c721a203440d28b7883371bbc0cd8919184a29141fd419ba10e195c6128a45231504ce25b87f519b9047611d8988815f1c8c00480150ea2066c057811d087e04cc4108c07069630941848e4714da266208ec0af03361d4400a8dc90ea61d24391811d087e20843fa85ed094d04760578751002a047421fc9bb0936269208ec749186e02bc00480150e4604744d8849b133504765f68a071ab22792057c56f023a112c057811d0ade0ffc0cd80151b921d2441087dd034e164c3aa87530e923c745f1845319d60c046f182bf21061c82057c11d0ade0ffc0cd801500121d546e487530ea21d2439180af1e3a1ebc5ea8f56815f0ffc3c7843f0c6e069c7ab8301011a15ac33985ed0fea02ba21fc78f07562b9c0af85d908aa10fc25b87f9015d10fe21f86730a6619b22eccc3705aa375489d411d8e9215bc61b83ff033600543aa8dc90ea61d44391823b03460e0c2ec8635023a1e3e4108637832a33544e2463587063c743f38c528bb3066c2b78919221d15be1ff819b002a1bb42b785d912321f748eb45d98dda0ffc0cd80150e921f742b78593902216a483b456f9b921d4c78e8be3074633ac0958cf4894f069c5ab449b861233021fdc9d50cf61fd20cdc7490ea2005417280090e46066a172ca27047626dc4c488d713b90b6e364899685a709ec169428397ea25ec1ad899283973f5c4e040c783da072a00ac0c7002a2f043a98a7300121d443a487230fba09fe8cf819b8ef6066c36483050506391c4ea419b934a391c4cc40c7802a2f043a98a731c4a1d546e4874906ee316c70a8e6f066a1a840aa80c70f1e208404183a707461c545ae87dd08de126c3c040af939e26944c69127062232aa00ac7511b921c8c5e080150bda14140b2833506ee1fd48d140158eaa37243a987510e921c8c00a8e211c2a2f043ee80af1e763fb40aa88211f3d055622b8a9508a104ce25b87f4815f02bc8d140fd8fba033e11d919e815f1f743fb83ab18c64794730918a802b2f043ee8751001237243a4872306fa0ddc70b87eb0fd200548cf91a3015e15140d586690ce6238c640819b0c9502be3bd879b1c8e00b63648998802b1d443918aed156e2722004c015005a02bc3a88749002a1d543a98723019e00242b787f5177203f41b38fed1a4e28ea067c751002a341a057c751002a033c05790450e4616e413f412da0121fda08ec3fb05aa3752057c751002a033c0108a29139a284c69689b8802b00540108749200204b41a58015004200243a880cf1b9204f43918155145224dc47c896d139a27f4099877b0ae226e41728f0113460b6c231879d044a1f043fa88490d6e1acc2c38ccb1ac6211c41b84970b261f5c51f811d015d0b6e16d879c85cb1b2436389a3147a27ba0aac0150ea2033c3aa8753208628b43918e611cce169c4e989ad1fda435a096c01500421d24800812d147627f2096c7230e921d446e4813d019e008400a812d006e400432685710b4e28a447c896d139a04cc3bd89b91cc2277c0d3821102aa16943e08463108e222c45582e5008a125c2cb8d5501a203241ba810c85cb1e6c3cf86c905c905564b688f90c6e18d44288214825b00843a88749019e1d543a9872302aa289c51289cb0fee398425385d913b900563aa8e991b92462431c80150bca13cc09680828bb33fb48664155819e00840aa415999ca319c19a41559ce228ec4e6401580421d5474c80cf1b921d4c3a887490e46462431c917b1dce1c542f280150f1e05640aa866d104e343469785d903da36a456a45d9839641f41668f490bb134be0f391649a1b19b44138fed0cd615142b58ad506fe30ca56ad02722762b544c8877b1e652b563328d6b131d20464088976819f00840678ad51b9204bc3aa8e990bd218e43a88d2f21a52b5668680cf1b921c8c3fb812f15aa062c1d58b1d00262afc5154d2f8e461c545f583a69a1b1d44683ca150b7228a2067cdc9025e033c5f781670bc9033e6e4812f155e1d543a88a711a0e020c2828165019d341e53884f10bd6056c09b806d09c2020a67fc1a90cd533d623e8082952b0b0c7aa423b847627b42d28d0c92b71f741c181a902ba256c54a423b9a0e33d41c18cff061208ec60387dd143227ec33a8e40847733d441087dd047531466288f309a2b0f4c57b8d311eaa115a67fccf50fba33fc3768919047533fe67a8383136e00f44d0820b143219d43618fcd18a2289c67f901307a60f9c2e68d151126396c1e983a7171604ea68acda1139633fe2b98cb899eb345437c804718be0e144ee8021140e33d41df87dd136e33fc4fd4cf58042281c68a804719ea286433a8d2f1a6e) (q (ReplayFast.packedGroup 6 0xf0c4658cba816b1d3405a90c70e4606ac0ff80ed1a8a29145c641ff8fba008439688f31f86167456c8c2a83571d34057823f0b3a33843328084816b1c8c08385610e9a02d485f87dd052a008413f40b58a0a0124083855b0e9a42fc3ee81ab099212a405a8c2f015e31ac5ba40b5803a141405a41ab8356141400e847d016b02d45d08e2b067106ae0d58c7d163d06ae2b08b1f015e00845958620820f29d43a6823b218e06ac08380ed03fe00246a28b8d0dc21024218899c83ff08fc3b441078fde041c334867303fe2942083c7ef218e1f740d58505177a183c63582a315b222c40c1808d0112234c32581070ce106ae3f7874d14ae29dc33486710bda07fc26684cb08d2234c3ee85370a7e06ac863823b15662b1458f4ab3956603b253bc7ef14a2012470b81070ce61d3453b83bb0e5929de3a685ed047603b453b853914a62ace38c875694ef03b42f6912f0ff21d5c1d58e1f1842004a52bc7ef0e9a295c26680491c2e041c11d86730bda185c288872d01da01ac3fc87570b3a0f0c7148b8d03ee316252bc0690fde146c7bf86691b4e041c528cc8f11a71f7471d474d8de620742b3874d11a601ac28e8b1291a71d3453b86f3103a1fbc2b388d31b7619a4083819f034a323c401801308d22c1c3b5848891a71d34379881d14ee431c2b381390fba0084573862100ce0694589867111a61d2454a8f6314a61e52469c067162612246e38a51003a32040468c3f0df6234a528cad90c963084458474d94ae20742b386f30fde29dc6e281070ce214f433990c70fba008463d8ad90c960074044818b030a33ac7b18795116229443a68e18952b0234044864a94ef159c40e86f314eb01243ee81aa94a3159c40e8b0711a61f4a507cce314da263a11fc23f141e08fc53a86ed123200847488a51140129d611d823f14ea00b6010802d0efd29d65e08021135e281482589d4941f0084505423f8ae6283c2f7823f14a2427c5114a5184761fd43ee872714a1283e11d8a0f149a29d45078573213e26ea53aca0f04762f041248a4d8bee2e22507c23b0dda283c51189190bee276c3fc83c3136a2f043ab423f949a1f7411f8a518b4627e2526c9bb1dca2fb211fc23b1782391411f45318042293450085730a61293610e8def0fba28f62d182db14a127060438084930f031405b48f3902600fa46dc3b9118d207e1f4815506651fa626e85d28fcf01ac3b28e728f1f1e3c6f489b88f1f25dc3ee88da8b3b263c4db86c90b391bf6361820b04121bf23bfcdef0eae32541fd82e30bee400c50247578eae102447991a68eaf37bc3fa872713b6344c4cf459d9352167466340ed9daa03b2396d0fd01091c862fe884882f71dfc0bd46d387560ee41d080848cf70b4488245d98342004a2d7c5f71581167e006875683fb008461240e38fe2038c13b81fd0cf6207c3f38b250de63f0c01086d30ae630ac390837d0fba1fbc3c7881d0b461cb20fec7f101c609dc3ee87f101c609dc592859f103a07f22cfc7f101c609dc592881f0fce03c43f487230fba07940fec78f0b5e1cb20f2c6f30ace1f4c3f78ec50355038e40f87e7164a1fc40f286f701c507962ec866681c71fa47d285c10cf63f0c07183790e4230ac087c583002d038e40f87e7164a16e439685670b8219ec02384cd0b4e1e3c61d849d091201ac03487e1005e038c0878b9303f9038e2d3859f0f1d00be24e849f008e038c0878111018a067c0f28acf005d209e29f8794903f1fc440f85bd04ed207e41384931f86207c7748cc4903f16ac3968b25006216cc33d47e98fe21fa413b8b25130e1cb440f86f30b6e1f9a40fc7f10fd209dc592881f0b761fbc1c1867a930f1fc43f48277164a2704626898693831fc43f482770c6e2c924c3c7f10fd209dc592881f0e4619ec02485bf0fce1bcc2b38b071c721f2464787948fd31fa42dc872c9023208c17e88108fd31fa44c348118ace3b3a3f4c1a9164a208c39187e90d7638d44088ac91c6e14d416887948fd327040d48b2510461fc43f486d31bf21f941d5834b156617623f4c6390fd1270659288231a9a16f43f349878b8219ea0a5c3c70ff2052c21347b38342208c3d98565167d235e3e58c3d0f29209e3ee878e90231aec7048e348f5f0c4c67445698a2e15a2396c72d141917663d78cc50bb20d7413b472d8e5a283a3f4c5a70f1f27e439689f68bb31e3c2ec8a5f1f2a1f74026895b0f011f9e4f5872d13d11ebe4d2878f0bb2297c1ae82771f2a43723c7c78f134a0d544f0478f998a1e3c1aa89d88f1f3314396835513b51c8653a89b28bb31764662835b0cf7261c39689848bb326941ad898c8b270bec03644878352208c564403b8d9200ea042c593010a19ec376848712321762357c0af1885121e4de86af090e26441aa820b0d921dec00fc01f16d11abe042867b0042270c4e58139139e17dc2c98f950fea44bc39187dd160a29dc6574637989a3e54026895a810b02142c9c9790b52164a042c7dd1382271c01089c30b4a26fc31b85730cea30ac4d3837d0d5e273c09c848723960212357d0130b461bcc77d89c48c6f270c2b986370cf726fc2d285928c6f271c33a83831f2a404c4e7881508963a8a243c4870bb317644e244878042270c01889cb0ef618dc4e78813189e1f7462f86ef090d18de3f88031139e26f446a894b2026) (ReplayFast.packedGroup 6 0x1f6c0008215000600140db8391072a103c09240038382399c14b83b90ff214242308027109a22144248877107a21a418581df168a45dc056812500ee05d42c84001800201d4001892703be2aac5a28930857707040138e6707721fe4284829708c220f4434884506460d841858319104606a411181b905761f6c64b8ac907fe426c57981b7015a174409280751a050c8e1dc81c1029e0c2c18c8d7b00c20aec191916286c309fc1b0898b06a20ee4185827f06c22cc44c5436187721fe411183530657304415dc30b08c2070401383b90ff2399c28481b90a6a1f6a10ac1c11cce0a5c1dc87f90a12009c23083630e4103d60d48ca50abe30f43e88c3f0a0a03d20e0c30b07721574195414f88c209fc0a788f90f2e0854425886300c235041dc87f91cce0c2c6bd82bb03820caa0a7cd41029d0aee0138e670e6e0ee43fc8509045e3024230830b107a21340dc886910f222143ed81df057602b4206414f829e009c733873707721fe4284822f181211841858061042a2134431884b10f20aec1b0832706d2077c002840d836e45e21b0c06107721fe4733830b0b0a02ec3ed812502ea0d820a7c3b90ff2399c284822f08c20c2c1958025029e20f44268869110a07062c280bb0fb60d84206840f038222321b0d09b15e60d840e0436387721fe42fe8e670a12118418583630ad916466c4909a85770ee4185839314fe0aec6c4456d83721f6a2aec5870ff114d62c283268a6317dc501452d8cea27da293c93711f2290221fc6eb1c6d0d8e2e8857b036e29fa0dcc2971ec206e21b0c077024909fe010827f08c20d846a08a0313aa0d8c21f88db130110fe47289190fba1b9c56c8bdb140d0d8e3f884b717090d86185867511ce1f6a13fc27f06c21a1c21083b9061634b44678df900420ee43f888fb140200c421f436184fe1e5c599840515e6051452285090616350c23083b9069a333c193884d116e1d142c28bb284ff2ccc2028af3028a2914284909b0616350c23083b904fe0094052884d108a221443185af0b0a049403b81c10fb509fe193832b06c20d8c01381b7023a2134523827e88c311845c244a98b522552230c5f712b21184010896c88c30ee418584610b0a4582230c46106160ee42fb84a901764582254c30b0fb6399c038806f009e12a44338881024a070453f44a986161f6c02883b910ee06e41a98b7283731a240dc44618bee399c038806f009e0ee4185836908160c9c84d8af30176161409287db10d2220c0e0444b85ea208c0d48ca508aa1414794443180d6019c31042db81ce02da14ac499050714a429685d284ff21e40ef424b8ea22a9c5328d47100a14ac3788b208493118440242458556058c03641ab8fba06ac01d892083571934032803b095600845c681ab01fa1dec12288fd127625c44d28a1d14161b542b682e316b608243d087390e76149c02288a91156214442385f90232362a122c9450f821b844b08a03133a23b47ce855d0bee1b244a987a10cf2174a0d5c03b00ca2e3401081ab126623d44b489a11432281c51386c3120619d431986310bee337c10488511fe221120d5c03b00421f745d68b990c5e1b84505406580760ddc0d587dd104216b4010844b15b201945d6808504922e643178245141509261888bad0492092c5c88a1c84970c4435d8cb90b222ca43708961140608542fb85d50ef62f9c5ec8121106109262d4811c83ff025c4af41ab8fba00ec4908377102a112a01dc6ed007600b4057823f03561f742d68f9e8357008401d80af047e1f7486881ab135e3b9472341ab95b222f2057c021005a07fc376837719ca02bc35286a303ea120423e8f3b035601b20ffc6ed03fd00b612486ed004200b40ffc00903fd00b601d827f0dda092c016424980421f7414a402d849200b4503424b84920a0c2b985f70eae26844c48eff0fea082c125847101e70d1c079858c852b00ec13f90d104fe467c14a827f23160b6c2188c951bde1c9c18244318bee281216dd19f17123eea151c5610902133214ac0af0dda1a9435181f503da0a8c240806d08fa1bec14a8e2501060e8a14ac27f00760a52153c53f0a6a132a151c0210afa42e214ac08500420a0c8d1877d05460a547ea42a39992264a14ac3b3052a3254560429585c6245213fc03b0dda08fc13f80af00421a94351848108fa29cc05a87b1112a02342be427f807608fc37680af004207fe35286a31212120423e80b480771f7401d8f9f00761bb40ff8021052a08ec6f7827f133614c44d84295876a1d4448486a318721c7a13fca3d047500ee3768813175e00ea0ffcc7d18ca46020e5c3b50ea21ec4351857d090211f40468895016906ae63390f0820f204c2cf40ed83422cfa032c37718b60f4c68a889300ca43c206bc919070606a422a84511f020a9c036816702c619cc6cb84c1009902d638d871f0a7613d201dc74d016a00ec1dd8a610e5900ee010874d0fba1fbc1a5803b023a3bfc4d089fb01ae082c1a3403b8ef6041c2a2803b13c2269417186c90f4100ee3a687dd016a041c2ad85610fde00ec2ce80ed175a072c16d86a31c4a1dfc2be8e1f170103b61be874d0fba462c1be87dd1516021471285df0d4a1a8c0f681f5065e11f403680831f262c7488280b680771d3405a87ef06960c640768b8d07f6264c35287f9007624241d588c481db)))) (q (q (ReplayFast.packedGroup 6 0x1abc74f906282ab067c40e811102aa1fba1aec19f103a0df4863811102ab1eb40c4867082030c444e64093939a459c50d4075835201d4703403786ba024c01b81010fca3cec0d4803d06ea1aec71a8ce504d211f461783628203024c1ae81a9006e00f41ba85610fca38d424086bb1c6a3394261849d04d1024e01b87e501263cec01e80370cce1dc4521409386ea0ccc29a806b01260d7401e83750fc215740fc8481097a127423787710a1a131419a8101104a0552086c19d01ca04322aec1ed006e00f43334535806e00f41ba83331fda07d433343639e8a01b2134c0c501ce0432049c09306ea2c2401b83e906ea0ccc01e80c904d2199a049c3e906c6024c01e8375006e2c240648abb0ccd024e1f48375101a2c24064861d0a3600dc3f080930fc912f6062833489530afc59b446187d20f9c175436390320f9c51b435d8fc21f7a14bc391072e050c69e426995762c5a01bc35d006d08ce22b82a918a5088e0c5864a806f00f41ba85a70b72265c4cd81a9006e26941198e071342088c31c866b0dc2158445d899c844700f42dc899b035208cc703803706ea088c33585611e7609a4452899c84d3268437089a4844700f44cc85b9133600dc4d28223007a16e44cd8037134a06a41198e071342169c4cb8999097a325431286410c7e004c13487e306ea113416a82c5057e0a5c802899e852f237c38e84cf0ba509a616882c917121fd42e9899f0e46133c38e4233807a0dd42d389970b72266c03a89a1006e2694119860d1d323cec370899d03ea0cca119c03d0b72266c01b89a506ea169c4cb80750bda266421882230fea19544ce8333066a3fb40f6851b0a2243a40624223875637e203ac5671da2112c01cc63f00e900de0d4803d06ea206c14b881e806b06a470340338446247c3ee8937006612a449940338066170448340338a6a00dc01a836300661b2c36686bf1236242c495804700720d1c1ff8409090e245a01cc34b06a618d4487403384d200dc019803915a62b7435b892f12561dd43a487cf0f920b54375890b06ba08ca1b1c5670b7a246a134c269126e12a41b184608a6b16e44934461922e09a449b87b9122e09a449b8359125609a449b8461121e14d435d86cd121617041b389068a6b09a43f2893688c309a449b835308c112a601b80390d8a44e2230c461122e12a41b1c93310460d8c49344a984d228ec49b446184d224dc1b28aee86c709a42dc893684d334a4111c0390446248c2bc80350c5e165a11ac04f0be22fb43fc85d30baa0a6428181431c05088e0108d76842b1e0c5a8845f0e15024e35d86a3145d01ce13e82750262049c274806c80e302240c1405380a61d2c40c8a9f0272286c4028aa714ca2ab437585110b15014e3a58819100e04e41ec89cd0f2e2c6402988190ae61d2c54f8ca3137101be37b8e3680a7281c09c8a0880a32cf44ff404f80a601bc4b8804f12da09a44a1893f004225642fb805112ba00c44b486e11afe25843fc86bb17822464111405180a2168c4aa406f80a22554029806f0b462572037c04f12da01444aa8269102616944a04053895201466d1804f80a2014c037807100e6013c04988530d7e08543f2409381260d8c4b44093a04a09a44a186eb012616f42e08951127e118411a894c88c30bf40208395859e03e211ac21504690d8636887250f350d3e17e836081270d3c4a582150816024c2de895106c625a4134894305fa17041ca440f8dd62a8a206c8110ade1d84556434f869e0ffc10a8269128616e42d385bd0b8225744aa8951127e0d8c4b486f70ace30ec2cc8ed10127024c4a64395927e0d861bf8ed8869f0d84134894306c625a410a87e50d7e25842dc85c112ba24fc7098965069e25c44a3894d078615740404363842a28ea1b0c95106c2170c4ae436192a2172449f86cb069e2e5c4a6434f842a09a44a18487147625a2195c08300d90c8e2f687f885771bac5724215842a0d644a64215842a09a44a1835306be251c01e893e852f1e4c703426984d225b41ae82690e0e25b2134c2691b0225a2134c269129a0a5c7ca87dd095224fa14bc9511a6616cc2d5893f0c6e2572134c355046b10240494223929a0f0c4a342158b7a25420e5d18f03ed07061f491b282eb0ed40ba87510d461ec40e5908282eb08d4134414f85422ef20a2c813127902b60d08663186a407a002c0050bfa17ec42640058ff21fd41e387411099000e17b806c8003000410e80610005000605683b900021fe418c8c9904460caa001c0011cce0ee43fc850903820a5c0138461061620f40dc88690fb605142078405122e0854001800511e105161dc87f90382426c57981b70ba2000a056c27f0002399c1dc87f90a12070414b8027029e1184185893713be101484d8af3036e05144268845116e3ec414b86890e121d1203ac6410025000613f814f000224dc1b081c1004e11841dc8e670ff20a5c28480750816426c0db80ad03b2380c38481c1004e399c1dc87f90a120a5c230884506163ec2056ce6707721fe428481c1052e009c230884904fe24dc18581b906c6000c3ed407584fe053c51283b90fe20c2c18c838d027a181c0a28c1114260e4c1a5882303520ffc1a7400187721fe400083531821000673383b90ff214240e08297004e1184185883d109221344348877110a0aec268821d0372) (q (ReplayFast.packedGroup 6 0x115425483a8807700c410e800f0fba0124021803b03f5010e41086f30ace018c40187eb01d614f422486708063003c41087dd0062195c4cb89a50b5225d41c18f95180e013c0674031801e20843ee8031132e0e046238c4d175900c600785a5132a16a44be891900621bbc120401f801e010c028804d016a4104007804300a2013400f80b592b6003a028cbc1001e010c3ee8c4d20f1010e1bb865700c606aa007c00f00421f7402189d513e6014440980b5135e0c24142899918be1e444c040b58042014440987dd0259014601089d511ca003c3ee8ad914161c844d780b5140e06ac3708bc11405010e00780210fba010c1ff84090efa274c07e8ed507f601444d485a912f60d745c687f90fea1bb401d823f07561b4c3918047070a387c461830281fb102456c808711e6336a021c00f0fba008456c804301fa204c0bd89a906121f6c5d986752316276c4ec8c5f020d03f63ee804313a62364007802115b227841fd805113520c242d4897b06ba0b945c687f90fea1f6c376803b07960f24391873d0d0219fc35186a50afa177c23e81e70141014600780b5171a2f040d54043801e00843ee8145008602d40d58bc100a203f42fb86e11c221fd43fc872314be0eac8ee8f2d1c3e011c531405180a2287205ac81d0de625ac3a640518cea23f402889ff15b2289c67c81ab1f7e2f245708e4121a21be4023848d092a125c18a84c90cf21ec42e9847111462ffa021c14500421f7402180b50fc627fa05ac043028a003c3ee85f70fea1fe439183c31a8a20741ae81e48087051400787dd008620741ae81e51a324342021c6ed0fba00ec02183091d3626b44dd81fd1bf21c8c77285a907561a944bb8e1f03ce0e14023821b0605010e172803b0dda1f740108ad90fb62ecc5ec86810312002435186a5090211f40f881e7014202d403688c3011e04f402186f520c23b4c8b887c1035b177c2be41899446065c4da4145801e1f740108ad90272204c0bd80cf028a1bb401d8ce1180e299462f8e9b06962ecc537414582f6204c09c800f0fba008456c8189007e051474d88b107561f6c62f8675035906263bd8ad91f861f6c0088309012a26b4468855114d22f2435e89630c5e1ec404b417b90261f74010812d95b231f40438c9b010a3f0c65c400f825a003c820412d801e007e3ee8fde801f1f740108ad9001e00c411d801f13c604b45d689f71026296433a89f90fb600fc588412d8fba007c4e9800f0042238456c86ef1782313c4d6872121bd007e00780310fba008456c85a513a2279400f86ef1782313c4d5819721bd007e12089e90cea30ac65c89c11355003e3ee800f06fa007c40e87ef0fba06243ee813921be3c843ee812d04161b9c35d817b13c627dc33a8cdf15ba123c0088a97128a075a0bdc7dd004204b41aa817b0b4a27920bdc6e7161629b40bd87d70dfd007e11d8c371e4210243bd81f7132e082c1aa801e83ef24b43bd8d1282ab063c215400f8fba003c2ce8309031205546608992831310247904155850a04b6496899681df27644ce82851365003e3ee802115b204e400790df025a19d40778c2b135503be07785a5135904b629884a481df2b64639400f903a04e402680210dce1fbc1a5800f151a2a3c62b86a50e4604b43be80ef1d360622096c1a5027200843ee812d021605945fc87bb0df6088a096c01d0fba29e40448c171f0d03be612827f0109003e40e86e70fde0d2c09c8909001e1c8c3ae80ef048a2fdc46283a71d3604b40c4400f8dce2074351800f054a2c4c0fb8565003a120a077c909039a207437387ef069604e402687dd0ed61d7c0d281f7021603bc7c380851d361df40aa8188801f20743738ae512121fbc1a581390d461f2c241800f003a07dc1558535118a3a6c12b81888fd71bcc2b38803179e14fc46947e3943a282c4dd86750af230aa3f0ce1f0305013e370899c800b013c0024527809e149a0dcc04f03711ee60278e028dfb013c64f417b809e1bf2019c033009e05ea1bdc04f00660dea02dc04f00b51ec6019804f17f51556027855489f300cc02784f8814f00cc02780a68f2700cc0278dce829b013c0a6477f809e448a03dc04f006601ea3abc04f12511d16019804f17e51cee02788348e73013c70d472d809e2f6a390c04f17b90b76019804f05b90f3602783cc8e3b00cc6ec45538066013c2a946d58066013c65b46d1809e00cc42a46af809e3c3a344c04f1e190f4602783d08af700cc2bd4679806638120ebc033009e075a332c04f1b85198e0198d208cab00cc681429b809e0a6a0e7c033009e073a31bc033107118d601988328bf700cc41b45df806620c22e8c033009e28fa2d9c04f006621422d6c033009e21622cfc04f10791666027884c80bb013c02e4591809e21222c5c04f108d15f602788448adf00cc417456d8066013c597455d80d6357229ac2ab054a23ac1d0841511ad003e0078c3486bb00c47ca874c84af3a6c3be808514da09fc4c7418994da26920aac34b1536283a007c04d12b620743ee81390eea022c160819f06ba05541a587eb031219c43d3800f04ae315c35189090afa1c7a12bc139103a19b42f684a50fba095c29a87751d3d095e4d6825713a514d64d589f116662742252c9b313b22ccc50e41898fbe01344ad819f0c7a062c0c4818502161294042916d110e) (ReplayFast.packedGroup 6 0x28241b08aad0aca1584161436186c20e1c50343998c2e14644074387801228242b385bd13c90df620a8b5486c30024504854506fa1de41b088f714050df640d837c8587281c4f286dd0fc906be0048a09035e0b0c1c2ca3b140d0b0e16182c9135e157c3e287bf00262d1c20b8a0b070700044e1437d927a28120d7c37d058600e40d743819c26282a1bec439087619c21bdc2fd06e6113a1bbc7410b150d962e489e486bb1584622433d85ca0024504835905922752172c2e5135d0cee3498303863e1fda172c00906a62822114c2fd194906be4f980090b4e28220b6c0db0cc9051e0a380091e1228220a3c00914120e3421081af014b0eb41858365166a0c9c3f2839120d6109c6fb84250452051c15a816d014a0cf216bc6810bf5020604085830e410b360048a09059a1f9435d82d71332011c1bc83bf05bb1afc50142d780121c1c50442cd80120d6450442c9801228242de85c113ca00dc4c0410986fe030c08442c78422101c1a042a98ca2109a153c0c9151d0a964378a7084af3c6c6a4849b0769093626985f50ba508fe1bf8c40827337bc09c824d047e3772126c23f1bde1dd41f48aad07b23b6c28b86170676415467782fd18b904e63c1824d1bde04e47ec8cef10321dd415290ed05fa0dfc8478aad0ec201bc12b42a59bde04e47ec8819043a0a943b0880f07d20f6476d84d106750a962bf8819155a01b4407875b1f7a0b5c1f389b4849b37bc09c8fd90eea06a412685671c0e0a7e5438bbc84ff0bf46e6426f889a1ef422842578b8646aa11fcdef15c6186467781390b723f6211ec8230dd60bf42458e36847717ec451423382ca19ca112c0130abe18fc768401b8036039a111c4750db631d210bc21704320b341678c8c83fb00a4012858c83f702940a0812283ef0c2c54941eb8bf62202098c1310745079631a8d5683930b1c0e441d788d61a8a05dc0bb017e06b20e0c4a117a106c637b85630999060610d88c316bd05e60bc8181022106ae35f89f6831316e450040eda03e157c2b280ed002505f623684a1217105ee0b283f082bb383452a8c1a828b2ab4650412d955a3ed208ec26304be0dea083c08b0112128c00e821a81fb062c75840ef8e4a2762075c3791ee1035e8908fb6819f1b3c4f140b5801228a2057c0e70215028636689948133064416e409590362b2a043c67d0ef61ac42948c7880cb1b14032867d0ef61fd45a88a3b0e1614042948b4b0fee0cb43ce879b0c9e0a2c2118225095a244a032c77b0f3a0adc5a540639c4a2c72028ca2106a626d2027c0e30fe9010e39a87330af900ee45383bd00b900b664b918d134500860098adb0592031a00fc1ed1b41003e0c981911c5e15f2004c7dd001e002466e87dd0042003c6498009003e010c4eb802d140215e4474803b096e186c82c87f50e4208f43fc85d50ba61c8c4d883ab022a133c1be8c6307462c741d383350666107414f81c7018a392c036847b097211ba021c5a3005900ee0079180805b003c3ee8f9f0fba00244ff8021003e274c007893519262ccc4d6837d13e62b6456087f50ff217542e980850e460eac08a84cf07462c741d3833506661bec20e80b9053e071c0c3817d0f0216340748b7908e242e46618892803f008400487dd001e324c01689f513e624d44ff801f01e200ec08e8bad15b22adc5c485d30b6e1c8c4fc84cf13c602bc38c90b90dda011c153403b803e1f740079016803f00b43ee897f001e007a016c00f0012100c0078ccd001e1f74836800f001200b43438c70805b00b401087dd019e003c00484b7007615e41848c9317661fd43fc87230e7e1cf41d583b907961f6c5ec80850d0217542e98cb1022a1bb435183a3074e2c74352847d082e071c2d180a1002623a4291800a8077008400785a3140100b60168009001e00ec3ee87811f3e00f40d5403b86ee018c3ee800f0f0100260048311010a021c18487dd135a00b60078cd8801304e43ee8021001e002456c87db00763e7c56c804f00a203443ed8781008600b433a80ee80a3168c2f3404f93ea274c4d685bb081212fc142897f19ae03444cb8043870a06c201dc7dd001e021c01d804313ea14b46328cd68087021c01d800f0cea32c45e08c6507ea272201dc0850fba462c545867517824772018c3c104dd00263ee802115b21f7400787db001216a400fc5bb13e9002640a87dd001e007c018800913ea25fc2db8383180e278a018cf6f1009002640a87dd0042003c0048c6d00d201ac61485a320b1002609c8815157600243b3816100620e0c8df40318a0a311c629401f8fba003c29686751961003e01087dd15b2003c00f88a111ee3f0c3ed801f0272003c018865700ca22846f788f7061202544c789b70d7a4302018c00f003e23dc4508fc3027220843ee802115b200c42f68bbd07d6201c15682a903824394184803b23ba1f1c0f580bd0b1900ee4108383035237341194031801e007c47b88a110421f740108ad901322b2c1c3401f8fba00c400f821d009a02d401d904112fd00ee3ee85a91fbd007e018820b043a007c010800f10421f7456c803b01e20e0c48c81a91f2a301c08e86bb1a8a1dec1848bb300861304622867108622a5462983011ada2b9c22a8f810a220e644b9871f142d010e007803b1f2a06a41c18031043a007c41087dd02ba365c7258bf701ae))) (q (ReplayFast.packedGroup 6 0x1bce1fe83fb0e4a0cf2377c3fd0e4e0fea376c4990dcf226c44e8635041a16b20bbc7af17660c5416681768d7b17dc2b98b668d371a8c35586f11211192e27e848700590d561ac8355087511ee5d983fc834b11ec2b184c280af0694308866a80ab015c02a41778fb205da039cb9d00e5019639380648c43019c34d45cd8b9a192a30ec5cd0c4117a62e6861c8033173400c413b8b9a04ea27ac5cd09e902062f480808bcb179404040cd819a020230ac615010117762ee8080825304a404045db8bb60202097c12f010104d609a808089cf139c04046138c260202322c645010118f631e80808c7718ec04046398c720202308c6110101183e30780808c1b183404044f189e20202321c6430101138e271808089e713cc04044eb89d6020204bc79705c9016e35e809680ab015402d402f86f200ba36ec4111a1d001e2fb800682db03740b640f5904603d2253c069094d093637587aa825b15cc12640bb80d604b2012c025017501c65c5807084b31bc412c44918d921242014c0290f25009e013877e8373009c0dc440d9036103236dc6f11e791b5e1b98a80849f01ac12741378d7604da369c75518591a7e86683fa8a3f2b8c28f46658ee610c232fc7b70861197646083b88cb744fc2034657a0b60212327cd5f077d186e880833c8bd7428c04245e79a2e0ff22f1ca35070d178664b843a8b9311f46ce45c58bc202022cec5e3010115fe2f580808aa33d9404045358dee1bc46a245338d8a1aca24bc3fb08761b2426042879d36144c0428431070e101c1d685c716d2125c1c88031084a02a414381bb153914c63e687c905ea0fc205bc0e7016d14b610786548a4f0eb41c8400980123f62028c00900a1144e0048512805b0024016430780120c1a28bc0091239040600481008a03002429340938012024a27fc0091a9d00be004802e89df00245e944d380122ce2176c00905d913260048b9a898f00245dc44c180122ba225cc009107d09de0048276896f00248ba436f80120dba254c00917511296004869e8947002427f44a18012411a24bc00920f5122e0048f6c8907002462a447580123552235c00921dd11260049026888700247d9438b80120e2a21dc009134510c60048a128847002447c44078012277a201c00910590ff60048a20871300241c443fb801228921fac00910490fc60048828877f00244f743b9801227f21c3c00913710e16004898a870700243ef438180121c0a19ec00914350b960048a2e854b00242108a13145218045e9800906e2284c5dc8a2908421e5c15280810012189c2b9838d0c0223e421087050ff2251411a85d507560f1488a8675022a0e8c2be87db163a218c05582db824605ac20e42a58012284c5148601054a1a7c3fc42a590de0a9458d80cd018a0b6a152c86f05ca0a9461a87c307010b961c1838514e20cf417287c305ba0e8a1c2cb9d190a09f40bf812f0b8a0e9a172ca71067a1f0c16e82e487070a9443787c3067a17ac27591031c4a0b9219ec12f067a0332172cabf163a2abc17280128703303c09a8c0305c90dc60048a2a82ef174c2eb81771d690d9637b865e86af002479a835713bd0d86004908c869b1584263407380e61c6a05bc0c3016d0cf64868a6a85cb062c0c385eb1a6a02da15dc00921a508c600489dd13be2e3451d8f351462349c4b28f508133064c04c411d8e1a047438541c7838e2102067c0cf132d07ee184834d0b8e30ac5b48231037e17542e980a902e611942fd886703f60aec09142dd82ce0ff2042c08513990b3626c84d303590b2617c82b0858734142be42bb87820c9a154c2a90ff1062611d84da8103002450480810311032e1f48b0e8103032c15d808081d702e407541478de21a8a040c081135e002450485bd13ca032c4ea85c1059a2602040c0cb13aa281c0a389c30702032c4ea800914120d644728080857700245048e5313a90a7e3e5865b0f99032e06582c3140d032e19e80cb053e1e9c3d48823001228243f282bb0ce6294c33885050a650aee14f80091412069c3b582dc853f0024504829f13ca20444cc86cd0012282416489af053e2794408914913310a7e00485bd141108f64118c1f028906be17e82ba819706bc1618a0701960a7c11e89990012282436682e48657159c37487c8853f280c14f82e480e701cc38c429f8586281c0048a090dae1b644f280411331032e14f8a0b0586281c16489af0196159478e838285cb0cf400487e51411032e1d582c3140e208c17287230a0a0cac50180cb0ed50cae1618a07035e0024504832b1332121c020836513010cae19e800914120b244d786d903b236aa172c2c3140e0cf44118009141241c43e4429f835e0b0c50382e510460d8414f832b0cba1efc229429f86c20b0c5038823053e0e1c40743618586281c4118aad0c2e15943b087cf088619ca172c82305ca2ab430b85650ec219bc22187ce85cb208c172832b15c61efc600432b8aca208c5a381450f8a43d2172c823053e203c1b88ae280e709ec13a807300261394277832a85870cf41b0400390362ab459d844f034e000a0d7c2c905ca0b244d782c3141606bc1b08a070abe0df41c141af8772002450481af07090ee60048a0910460e120d7c009141206bc83887d0858706bc40d82c306c2281c80f829f070f032c5714361801228ec50442c38012) (q (ReplayFast.packedGroup 6 0x16ec21840838b760e1203fc335067207cc1c540598d4a1a8c48489490a3620046dc85e88047068c084400f810601fc19e843107fa1c8c0048023045a003c02c81c704da02d41f886ef0c020a041798b8705190a06218800907fa071c19e822d04da02d414b86eb0c020fc446b82f905022e1c0c14297867a1bac5d5428d8dd6235c3e582d105960e82136c67d039e100c3758bab027e1bd41798191051a1854309880100da07c413682c8851b20340408f1b099e143438887cd04ba0b441d441918bb6033440683ef1e3504fe3758bab027e04bc06681d70d46093428d85c4827f1bac2f2857f0c2a184c0eb84f7229601b4297812585f223fa02cc72300fe0cf40418023045a003c1fe867d0012071c02c83d9065e203430f86150c2601b40f88eaf01761bd412e8271024a0e7c2bf84cf0e21049670c86a50d5604d406685dd0de211a4844801280b301fc19e808300460ff40078bcd070e087400480b50e4e108c5d9806100861d5c32a887d041e2f9c56984af0dc9003e03f833d0106008c116800908620ff4042800f00b202d43778601081e11aa02cc67d0e4600443ed8865081610c4211852710320fec395872900b22f141c8826304ca19542fd87310da2180c09f812480b3102c39183ab101a1854309806d03e202ec12e839702861cc44318655052e083c760400f810a102c10e867d067a10c42118723080e0ba43f888650fb6004424b800f07560eb414c83b1101a201c1c386150c26100c0f9806d0f2e0b24397825d1a11003e2058bc507220164131828d04ca1ca42fd800f0da2049631585490ca501662bb83910726098c14682650caa17ec44488b510ce0b9c3a3842900b2064409244978fe21c8c2f685090c062014406840307561e5c1c8828d0e5d0ba605a860109dd08b66b883fc8047020c011822b887612a41058780839f3c6440386131e35071e43883b8804710ec1fe820b169601fc19e822b010a10ec36783bf0d920fec37c86bb0106069420883ff041610841fe843108461c8c0e38387065e02d430085bb18261ccc39a87570b32210c447802305d22ecc0e7822c865f35c42f941c7884202141fe807f067a108c391831907a6125c1978e63067207d46f283a31572071c5df80b50a621ccc2b1806d027a04bc3578df8865f0cbc3524497810a0f4c03f833d15ee0cd424b85c88df310ec1a5835b005a0e1424bc7710fd9069621d820b07fa0d041a5835b005a0e141e98ba3092e2b4c00f87ed066a1aec367848d018a06941df422b88760ff433e80830862108c3918d710816082c3c08791016a18045d987f917460d041de822b00861be432a47918a4e20643c1cba30d920fea3c0c40706aa0d023bfc3fb07fa32f421d477987560f0c40680b48107020c26347738c2a064a3b3c3df066a0ccc2e4c1570d1116ae2d583be81071c8c03f833d06e210c42db83bf00121f5c0808309070e259421d85c916da082c35d84970d4a31bc3b881ed00da020c05b4761960a10ea2e4c47d093a1724351843b0d762db23a6c51312ca0d52398c72b0e5215f2397c05d11721d1a2d6c3b90b4610c2294c5b7077d09862d483b8840f1a74731417b899e1712053c7d90c4e175203fc7230d0e09dc379807f010a029c40c8bfc814f081c184872307fa1cbc398868704ee01fc10384a9010a0e1c578817b014e131c6fd80b90e462bc42f687d906f214a2053c34b010a0e1c1ef83fd0cee098434485ad02b604542f68431014e01b430987258c4e362a053c40703de029a2d6c15b003207a40c9c61300d9029e189843b02b607342f687d90d0e10c421181f900d617a42ee80cd08b219e42c881931a02109c1df80a706e2163424e8a7a82f701fc042868704ee1c8c57885ed07be0ff41038333066a05ec130868902ae16b40368613027600640624689874e2c740e345ad866a02e419987d903de14a621d858d0d1a2e8a130c089038e01c2103c68704ee0ff437987231ae2081c2f984a8840f1c942b883b9001201fc04283fd0d0e1bcc13b87310e5e1c8c103852912e60d241a08ad30d761b0436180d1069612341df843b04c20d5c289804702222bc44808dcb0b4114a6218862b0aea15dc004808507fa108c105820f087619542fd857d1102180c6d88a850a5214945a886bb04c2101c0c9865284c3206417e8e9d11ad081e2ba85770e4619dc6b88731084609842d6820f0bf6081a2d6c16b12e60d241a086c10d86034406a834b077e10ec1c280470be6356a130cd7108461a242b885750e5e2b4c5a586c10932226c44e88750cc616b426d826115091c9669583fc8e07206467d46ff88461744280858b03a6296a37ac6450c86004a2f9c8190a4f201c402861315590ede1db857c822f102c293840680ff1c8c1fe87250e5e1cc434382770de61bd433b84310846002420587db00fe0c645b5840712ae045c37c86630caa222c2be83b1032617cc1c846f984ca1be208bc68f17ce1c7203fc6770022219420587db0e621cbc21183871d4e10ec37f8655004a15f41db8a5b178a231c1c8868f022e0e14131897315be080427c83bf069e01fa37fc67704ca074c37cc20f03851bd61c681008dc7168c1dc407f870e144c03f45f38852098c17344358be6046c21a4317862e13642e943178fb6362c18b86d481df277407789da8cb319644d086e313d9) (ReplayFast.packedGroup 6 0x6be03580670c39012e306861100d9010e2d283b88057208c0d74021801e1c8c140804b004200ac47b80b50dde002402183d3038e075c069c60d0c22164c06941d7838e208c0da81d70ace0cac3e982c5002618ec29d85c483af2f3421d820b07fa0efc3678ffc838f06ec1fe41b386fa1142021c021001e0a04025802b11ee02d437788230e460e1c1848199008618343088f1d00da0bec06986eb0876082c0e3834081a7208c61e87d306fa43d2021c387009600840078281005623dc05a86ef01a60ffc02181b3118e0e120ddc6eb07dd06d609a863d0bc906ce41181a9020606cc009863d034a19bc2b28f1c836706a441182f51b1e202a081c55f0c7619ba021c04b01a6104c20883ff070e00840078281005623dc05a86ef10460ff4211872307560f2c02185b30a46040c0d48d670026069609a83a28207208c0818013080206841c4845082070bd4227828d0711034e391800f05020084015804b11ee02d43778199070e0c241fe842302060eac1e58341008621941a181a5070a2dbc06981b50bbd0696411827f034906661c38823005a0d4437582fd070a30f41be848682070c2441188f7016a1ccc39a88c7064e0e140d48103185615c41dc86390cd9040e34182f2818f1f542bb85750b8a133c3888db1037607aa015c02100960a04007872304ee1bcc307870280430a04007802104ee384c379402180420e1c1848513009612a420383fd0502003c21187230d0e00ac05a860f1c261de41fd872b0e520d0443281d505d100ae1c38309080e108c39a8733094a395400b8865005602fc3a24021809612a420383fd0502003c211872301b209dc05a80210bda18343088e2500da07d419c833301720d2c3fc829d078e1f64021852d06810086391800f0502012c06c8277016a101c1fe8423004215c41dc86390bca17140048945008619540d98be7019a1aec0eb40218e46003c140804b01b202d43778277018e008405c83391cc607d41588688818f0ff4391800f0502012c06c80b50e6a1bbc13b838d08460eac71285650332031c25d85210206139c5d987f9019a0c4c30583a90bca010c566826790960acc13340c787fa1204287847f0102033406388e304021aec5a541999c4a159412e839d0206143c040410387fa148400484cf0cfa1c42010c723001e0a0402580d9016a1bbc13b83fd08460664305875700420974004867d176619e422c81030e22133c0404103873e04bc066813503da398c34e8bf104e225bc199810300da156431d866a8043108c1d08071074e1bec01080cd08b219e45d941998e46003c140804b01b202d43778277053a06641d08071074e1bec01082b1825e033403684e70aca11fc29041998e46003c140804b01b2097402580b5080e0ff42118198853b1c8c00782810096036405a86ef04ee101c1fe8423053a07d4158825d0333002433e8bb30ff20c4c18a83c700861634388889f0bbe135422e40d98c1e2bc2025c281001e19341fe84230e4615cc02580b5069a101c17786f307f612a406c838715e217b45de861703ea42b405c8d1b0b1903662b987af0e521cac18484a31caa12fc3ed8cf703aa0094398858b0652177c43681b9043e0364069819885df0a0402580b51c26003a14ec29d05de060a1a6c281009602d4007872307b2206c40341779ace004a025c04b07fa108c39a82810086218c1fe838d0ae617dc211817680970e5c377800f1046012c1fe80e30fe215cc1408723027a19f4214806d0aca0d3423686e90fb60efc18485a5070e0ee42df83d3070a359c01c8ed088db159441187d30f920bd416080130a8214fc55a84c3077e3b44235c5bf07090d362b28823034206a402484c90dd2120419587d3069a0bd429f8012885304f4411806b05f6187421481a9099210fe2b38b8e8853208c4058b3f11ae03b400987ad1e2a19ba1cbc3fd05020e342fb8573072d1006375882305fa06845728b3e80971bbc07186eb0bee15cc140838d001e0ff4391839710460bf44088ae511ae3c746b3804b034e1e8a1cbc7350846101c3fc83c7065f010c431817685cf16941df428187fa0cbc05a87330e6a0404042842308160b9c140839387fa04045d942979e7615947684281801e15c41dc8639010a102c19780b504ee0a0414b810107fa108c3918401085217142f28115087e0e4c09e80430caa09941cb43939d2a0e4a21fc5650a1e3b4435183850dd6461c21d439387261682214c40b0c1a1844036824d05f610ec5368cab069632941c244018ae20ee4042840b0756347431c8085016a17943068f3b00020e1a1f7ce5708750ec61a88384872711b4679432f852e003c140882302021c8c19784ff1526149a197c00f11ee0a5a140c297001e0a0437942f38d0a0092173c57310ca1f6c34287090daa0e5a14bc101010a0ff4211840708020a5c1c38513075a0b9c37983fb0d0e1cac394834110ca3444174c02b0e890b9e14b8387010a0b9c00080b485cf003c3918817059e183c40242cf820208b2165c085080e0a66482843a852f003c14b827716061bca14bc0850e460a6414b8760859304542f24299810a101c2008101001e0ff439186ef016a19f46b884b70c1e18e44068d1f0bc90a5e482840685031bbc47b80b4838f0ffc229844f03520e22025c82304fe1bac17e843f0096235c16782548213))))) (q (q (q (ReplayFast.packedGroup 6 0x229c39d82b7069208345ec857b0bf6137405485d6873f0bdc1ea8275230905a60d4835106fa05a41ea8d7882d306a4025835309d63c740b4806c86a745a4009863d0b890d462788621073d0cfe00d80b5077e0fec1c383090006144c1a584310b560ee41a883530c4a18b4315833f08b2174420886c704220d2469286b688b3006c05a84310c02006c1c380b508620fec21187f50e7a1cfc60a858a87633c74098433f8c5a189c31283fb0eea37bc019871909e213ac1d88b85010a01cc1be833e8763108c2f686070c0a17942c580730e7e399c042435387f60efc218854f016a1804329435187ea10c41df83fb031e19443bd84d30756115c16a8ad085d30ba438c43439036373440782f717790c0e38c817f05d313ac0364145826a30d4039405f862e01ba00dc02d06a6000c0d985130696017c4dd85bd0c9e16e42d389b10cba06a45eb8c3300360594034814485b3184c221405f8366144c1a985b9136206a401687f100be0d2c2de864f17ae30cc2d3865d0036351429a82c988b2058a02fc35300be0b6212dc2c91789017e1748ff8800706cc01685130696000c02f82fd04763fe412d8513005a06cc02f834b0006186c17e823b077e1c8c33a82ad8d821a4212dc34b005a06cc001805f0a260bf411d84b8847f0bf45718819047d08ee02386f703c20ab412d41b389fa0ec41c3406786061a6202fc00300be06cc1df802d0a2616dc21881a901ea12843ac806680bf00b40d980030a26017c07a88a1094103d60d480f50ed1017e0d983fb070e000c30d835100be014427f8c2b0ae61c8c0e9c4230aee15d404389630d2602740e9823b08b9017e289802d0006186c0d984a1070e0d2c525805f08da18541a1446d861211362b98b908687068c023816906e213b41a18c230b3617921a8c1b307f6000c04b41b380060d4c6a2800306a600b428981b30b7226c40d480f5903603d43b6851905dd06ce1a9851311420b620b4c12f17de05a406184f30101019e5de881b05de129c28c806c8007000c1a9806703661d2469141b380ce000c1a98eda80cf000c1a9802d09fa019c289834b036637240d185bd0c9e1bc40b185fe84df1dac0d183d704dd06ce016800306a6014427e87230a260d2c0d9867d005a22cc1a985bd0c9e1bc427e80470696178c2998bdf0f39058e02384ed095a044c009801b02c62a0a0d9c72305fa1d6c4dd87f50c0226c43fb83ab1949000e033802d0a260d2c1c3835100061d6c3b580b5070a11b40d182fd0e462fac2264003870e0d441c280670e4600b4289834b0006125c1fa81b3033a068c0098dc905e202d43fb848b07560df422741b38006125c1fa80b5070e019c3918513069600043fb8085075606ca24bc003016a0e1c1a8838500ce1c8c0168513069606a424b801305e200043fb8085075610542264497800602d43918beb0a260e1c0338003016a11b439181a5870e00040428e47034911b61be83ed80020212001c38706a20e14033802d0a260d2c55d876507da000c236881b0c323734178801316a6061c5eb856a88db1d440338513070e0d441c28abb034637bc1f683fb0e4610c424b846d077d125e1c38351070a0c2401685130696011c3788a83002612b41dc857108f5000e3a88513070e0d441c28abb034637bc1f6876507f6019c016834b0006113421882d505e2004c24b854f077e1b8c256c0e509d9125e391879e8853011c37884cc81eb0bdc1578dcc80cf03d4391802d0a26019c326842907f60e1c1a88385092e0efc37884ad0ea237bc1b8834d808e023424f80f909960b541a644af82ca30ca256c723156e02d224bc429070e019c39184971b921d4405a8bed0fea13c42f6800104b2021224bc06701ea10a46f783fb0e4611b63638b4c885316e4033c34b0a2600b40338353136213f40d4842900a237247fc8459808e1bc42ad8c33191e3032214c06706a6144c4d888f7137613f40d480f511661c14595842908da13f401685130db63fe2033c0f507f610c40338abb1b9202d40288def08521162236c06d16ea155c33544598cfa1c8c3fa870b0bda17dc0bd4429949a18ea033c4310a260e1c1a88385035203d41fd808b0e4600b41a5806705aa10a471e82d5008e0efc3bd86c70f3910a6289843111ee02d41c38351070a06a431f877b0fea17b4335834d8a8a1e7a033c38706a20e14016851300ce206c11fc3ed047d019e034806701ea1c8c3b780b500ce0d321f7c4f10b890d36723839e81eb1c8c016851306960bf4375875b0ed61d241a683ef070e10c41a880f507090fbe016851305fa0d2c27e835301ea26c21a6c051005a1bac28982fd011a0fbc27e80f906990fbe1c380b517da1b8c32180090cfa1fd438585ed0002133c2ce812f01090ea609785e4873f012c1cbc4f10c7617121cac4ad0d6d0e2627585c4847b208c55683ed07b22b8c53385651fea3ca442f823c86d3177c2aa434d8b86193a0bcc0e5033a392c0bc86450319006e5c9801a8687044c5fb808107ee3a2c2624317869e1bdc17e839485e71bdc17e808d01f10bbe40d8bbd0ce50ba627e802d0a26192c605854301fa0d3a12cc12f0101008e023847d00460962159c6c90d8a10ea158c31906d2178214ec37d07450a0630785c484ef03342f241eb95fe0ee20ebc3a10109071e2b98423062e362c0428115074d) (q (ReplayFast.packedGroup 6 0xc2c0f581a90cda35c431c4073886202b43138072815b10c438281390042108c196825d00e615cc2f7856d0baa021408a83d9074d01ce1fd87050042184c33e8073070e0fa44068765067a0b944b186931792465425c821f007a10ea039c61307f61c140108c79099e020408a8139065a19f427d8073010a110c3b2833d05ca258c59386931792465425c843b039a080416a804706fe0942039c42304be09946598655076e2f12037c80510120abc2e285e514fa406a021c3d306720cd41b98220806701b41198334805b18340258f3b05f61d3c0568456803701cc524400380a20dc400d8513006600b40018811077e010c028c06f005a144c01982fd0036000c0d9834b00a2014c05a81990452041c80f85651e3a04361f68386820f121c11482fd186a1e2c33d8641082e04342d08ed11f02091408387ad04a5066600d8431003601bc294416989e61c6204bc789042225ca028c01b00de0e1c04b8085000200cc00d8003036600b428980b500a206a40b1c343023b08f424340518066144c00d80b51032021401682fd000606cc1a5805108ae113c0ce816280a3006c21880330a2602d440c80510012008421180030756149c205867d0c4e10d45e2811f0239058e40c842f1fea107c40785691e51025e00d80330a2600b417e834b012e312c05a4097803600cc289802100a201bc1df83870006025c19e8ab7033210c204bc67d0d820cea037c02d0a2600cc17e801b070e000c0d9834b0dee0c5c1a7806f01f2106c3e688c30426420440c82f30ac602d403c8f070002075a03cc6f70db601b40d181628067006c04b84a1003601e46f7802100a2025c05a83fb036600b401980470a260d2c3788b890c0210c40d482a302d2122c71e8f1d082e06920b4c1a901770d340b140798036025c05a81b3005a00cc02380030a260d2c03c8625017617b40e186010bee10c40b481a917ae308c2f241c38036025c25040bb8036025c2508079012e00cc00d8687016a0fec255838708461dec05d414789d642e205dc309045e01843e087f90afa16441908899112e05e42ca87d50caa083c35c40798e0a006c04b80b507f600cc25583870612108c0d980bb0b1e1284343877b000208bc03087c10afa167c2c8884b113222bc44b8147086218042698321063e05e43ea85750caa083c0e186b904d601e424c41798fb611e42c6414781e219342e540bb8036025c1dc8371017612840d9801b012e02d41fd83870846000c0168513069615c42fb872d02d2021205dc03303660dc401680470696144c0d48e3d0036025c05a83fb070e000c05d8737067a078c5c280850d7a05a205dc01b012e1fd405a40978006144c0a38aad101a144c0a3802d0366000c01982b706960e5401681470c2a01b40018513069606cc019804705ee0bc422283490176073430d801b0cea0fec04b817916b2000c289801b03c2024c1f58a9100251116289802d028e185403682f705e206cc0018033008e006c1a583b90ae20784049834907ff2a4412343eb8c2a01b40468246872b17a40d184ae85e3144c0a38aad005a06cc001803306961b6c03681a3095e20320f0c01b070e0c2427f87da828f006c0a3851305e206cc016803300060d2c0f086f1056e0e541dc85710886024a1cac069067e111c40643499186321a19fc0471d1e13b20f0c06b00d200cc11b851305e2051c035802d0366000c019804706960784222880c828f006c016800300660e1c18486130a3615cc5c8814706790bc617886130ae6146c034833f0692006c01680030066051c04943498a260f6460d433f8036184c1c383091ae20142178c00310090ade40d834314ce31142b08aac848f09d488b837d0bba3ab2033c247010100ce033801b077e144c019881b056b16dc218429389e20df2019c01b00ce0efc1c38309000606cc016851306960ad41d58aad07d60f64042803307f60efc36382930a1a155c15b83b909262dfc85c83fc856f06a477e80390c720bc42b984551f2211ea149c1a905dd00ce27d83fb0ef61b1c21184310a9e2f1414980330a4d0ad6001880700cd0836294843082372f9c35986b1042213e2019c6c7023e046c090858b0b2200cc5f385fb0cfe123c358406780360fec3bd833f003602d410685ed00ce1aec17685f70006006c1df82b50c72010a15accfd0b89019e106833f003602d41df83fb070e019c11781b30a26006c05a8387000600b41a58001010a0ad43cd80210bee05a215ac01b016a0e1c00080850366144c001802d0696151c2a582b70bee006c211805d114e02d41c38309000606cc016821d0a2610841a5816900a20084432900309b61cec15a870e856f0f2c2fe87f702d20082033c01b016a0fec1c3861b0e6e1e6c05a8737077e12c4033420d867e006c05a83bf07f6083415b8ba50c350ade00d83fb0d8e006c1fd82b70a96151c05a83870612108c1a48b8909a60f241e5859100ba2f9c5ec88a70af61fa21a4c01b07f60adc2a58547070e02d42118633072a08443fa87f90ba21cfc1e5858a856f006c1c380b5170a02140d98513000600b41a5816917120142106c01b070e02d40d98513067e0efc1fd8003005a0d2c3638b85010a06a410e87f500421cdc19e8169041a33c43fc420d8fea2e1404287270e7e1cf4184842308420ffc1be87f90a460f2c2c8805d0f42) (ReplayFast.packedGroup 6 0x2440f188ef008a094c00c80fb1a91006678d83e309021f9c00c8fd280a302cc00e803f00fe014403d819880ff28ec03f408f901a126c352407f9bde01fc1c6801d13ba23d450f8eff136e19f418483410fb637dc2b9860f0c72031a03fc0b3003a00fc03d807f13ba24944c9407f947608e44d0407b87be1bc44b281f300fe055c56383a7163a1bec566808f1186004c12a81870b4212d42858daf0d4d01163a886f11796095a00ec03f01660074001835712ca066200ec03f01661934022840707f60ee4254801d010a040403d83fd01ba39042d48385169e036c0758387075a35ec6fb856f16e503ae04289650531037601f8751080e02cc30781eb01b237041c3844916c21bc41c283b506d6011c198815f021603442e340d98ac21204077407b8ae2108c101838710ca1ebc5a78b4901ba036c1c285df12ca21ac4b3843a803b15c42548407084600fc1c6801d0ea2094c110862f070e171c0fd8c2b0d0219fc18480db0bf217d46fb81ac803b0e3425483fb080e108c01f80b30c9a1fc401083fd1bde080c1c3801d0c5e04b42d4838512ca10ec1718149084a10ac1e8828b0e1a1c3c3eb84d716d205bc03d40918ea21e9438d8bbd0d3602446a44045947635f200ec60f07be06cc06c83a3163a36bc3b28acd0df6007427b859c807f04641a580eb067a101c01f8045016601441aa80ff14960abc131867506410466075833d07f6101c01f8119010a040433a87db169e2b842b980d1091a18e42d0411981d60cf41fd84230166011401f82e50b1e12ac11985730ef619d47df809715c22f245f387db00221ec402a8309050608f431985d31b16016c22f811906d21a4211ec6750b661bb443984731f4d03ae0598045007e08f407589d90a260d2c1ab8d2722aa292c15782630cea15cc65c89bc84c70f7c57881ef83de0cca11ec2e50fc9089e2158291084d07be0f78bbc81f73cdc5de403f81f600fc10fc3b90ae2024a07fc35722aa0d5201fc0fb0846101c19e83b9043e00fc1c382e50cea332c3148738807f087c07d833d008a00fc1ef83fb080e088439187fd178e03fc21d421f81f607fe3bd83fa81ff42c423a40ef89d61482022c0b301fe087c02283fd07f60cf427f808501de0e1c04e81f7047903be05980ff008a101c27f833d1bde0fec1fe80210956193418c82e5013a253c5a0826b0d25011602280eb13b1011617284ab0c9a2e5c61889db13ba03bc4de8b4103fe28e404e8a890f361e74292826304be0114113889084d72a243cd82e10a4a06dc43d421f81fe03ec27f83b903af15c408340ff81fe03bc075802081ff03fc10f81d704d60e1c1fe82e986120942135c5131475087e172821f00422e5c077421f816603fc6f782e51f86075c2c7838d0956087c20383fd010e2d4410a84991136130438682e110ae36c210fcfc3043e2e5c4ec421f87be293c3f281cd1cd907fe33b8a4e83af277407583fa81ff03fc0eb84ff0772388c1c341d78b4e27ec7cc89f681ff0b9407d840700420ff41fd833d0772253c21d80ff15e203642f6862f03fd03fe5e182e51cba0f7c6fd833306f2078207dc65b01d70b945cb408987be2ef430785b501f6022406281e08167075c10f840701661d441748085080a03ac1c3830b075a0e4412e871f210609aa075c21f080e0ba404284050166075c07f838105ce0ee43a882af03e615cc6a3847121060bb46a485ed177a163407584c885db1d4438f825d010a0eac080839085d3087c0eb840701660b9c1dc875104420e1c1748ad70ea22ef440082f285d31d446a487791e3609ac17484c884d747f46a3422187be0bda059c2ef043e0cf425c82ed07f60efc203842303ae0c7c1c380b30c1e18e42f281151f1202141788220816719d43bd85730fb62a5c059830f063a07643d8858c8443183c110826b0c7217941f784f307c209d409a8013019a0e841689144863f087c19e867507f60bbc25c81d7063e258c39182af064315cc083431f87be0bc417bcaf1177a0bce13a87e085e31c8c4b142ef843e0d82174d08308fe1c648b490b91c52039c01c853f0b410abe307822109d6141a140c63d002509de00981350bc909c652582e884d718e4307828109d613cc78d806d04ee04bc5f742538ea20d4430781eb06a613ac78d42338c72183c11085e509d604bc78d82ea83af075c2f341eb8c1e20320ebc1eb03ae08cc10f8021020209466b88c79047b133c110423399160fea0ebc1eb043e00841fd8def0466075c11e83fd070e09161848d70847b0efc36383df080e2d6c21d86df099108ce10f83fd00420bb425c8c750679088631c828083af18e430781d70bca0e6c0978f22843f10b47af41d795ae183c0eb880d0b8a179478d83e3073a420c09a84e309ce004c13b8d2f07022d920ebcabb0ffe075a0d9c1b301b107ae82f836083c31a740ab8dae8063101c21184a91c0200c4184820f1bee0b320ebc12f0745070e2758145010106ce0978aba834b020464e85e481f709c407d8071003106760ce8af082770ce40f4833903de145a044c01d1b5e04ec0448c1700e106764048ae3080506661aa8d27080d04e633e860f0ae61f6c5de8763102e0eec5de808506162c041c3410782021f6a056cc2b070d01ce382813900d60fec03981a905de206c30b835d077e1b1c33e85190732329c1ec8387010a))) (q (ReplayFast.packedGroup 6 0x1c7c6e88c69039230d43c58175157a0f7c5638c210cf616dc02a83be80cf019c005800f006200641c68bb102e9019e007803100161d2c00c84c71f560dc432b86e91d562bc43f086d30d4608dc13e847d02b602da018c03f0032019c018883b067a15cc8b3406f86b24472033c83b067a11b41c34031807e003c00c80310862021431385ef0ae60f7c2db85d502120efc08a8385158e2fbc58e8acd083a061c02ac3710b4212744c3403f801e00fc005801900ce015403783870006101c04283ad09a21bac1da81cd16e501be00c911d0016003c01f806700aa0064037877d0f2e0294654406f8032195a02ac74b001a05d43748c6909d6420c283848500a900fe018833d080e003c38284a9007e0e1c001830900ce02141d681170cea2dec0ea8df7178a004413940678016003c3a58083001e002c3a5814500ce19248118acc80cf1d2c0a28f1b1d6e01ba01fc0310016003c3a5803f010a029c1a58199015a184c275880d0756019a056c74b1b82141c30a8f8e814f00c4005800f007e021419e8675020212a400c8431080e108c3cb84c70b6e0efc65c8e71197e2414163820f01a210ec3318379008e222c088818f044d020e30981c280df03ec2f280558c2a01b201fc74b028a0f7c57883a70c2a184c7ba400f803202b4218800f07fa16dc33e8055015a0ff4005803f003219f421885b7077e0dc426384070e9a020c1c38309003a08ac1d6806f0109020e0568019086216dc1df803f098e020c4b282ca810700fc00580ad07fa06ec00c8431014e020a056c0ad007e00642638fab16fa16e42b989d7172e19f4366899b0fb625941848ca8815b00645be800b007e131c7d58797015a195c3be85b913ae076c052899b12ca26c2056c00b007e1d6c00c83710b72275c6778b9704da334a053c75b15e21854309806d03ea0a9c6fd406f80de1d6c09f86eb17561bd40c88b1d075620045bd81a519d900fe00c80310862003c1fe84ff007e16dc02ac019086217bc2b98627080e108c0058797197230ac042838700221ebc1ef812d1b16174c08a84d909ae0e9c31a825d0aa61e14386403f80620ff419e84ff0032003c2188407084600242dd85a3095200fc4ab85750aee160434b832d036e0a2433185fb0e3a217444084a3097e380406f887f1b6100fe056833d0016255c21d87db02020cb41ef805504ba0e9c0978157007e04ec0c9405b818a0cda02ac3df06f241347a183330192184c87c40318b7200643f9400b8032100c01880b3080e10c40058751001a20141c385ed00aa0e3403785730c4e07ea02ac0310032100c0058751100a2a9c0b3800d0166112406e83f2801702cc07583fb003210c421180310e0a0cf417280ef018e17bc2b98b91014e02ac02d8bc915c216342e98d0500aa06f4141814108be002a063c0b30032101c0188705080602fc0638085080a0a1a063c0310032100c06381051e3603fc30a82590e26203a082c613049103be17280b3067a03ac1fd80190862101c01884030c4a189c315862d017e0e1c077808501f603fc30a83a881ff3c6c01880190806306a07dc613071103be33a840506160eb43ed85750aee04ac5e483911a0a0ae437f40eb816607fa06ec2ab0495031e3d282710c2a0f8c09782591466203a05fce0d0c2a184c6e08c1a813307040094031816600841fd8019080e37bc20183fd01320c1421d8c79065a16b42c786870cfa10c42118011017e1b1c1df8031010a0404083826504be195443981df0b06131c4b2874d06520e1a018c01908620f3c0378387000600c205fc67d169a021c5bf821517ce079204cc0b307fa19f400c8def00420fec218840708460cf41728105010e0dc42c78c7516821a4c5bf8a5d065a31e43da879d05c206dc22d80991136213c42b88750b160a6c0ee8db108ba02fc1e08152816700642dc89d70cbe2e5a057c3df100d01be78c81cf0c2a2aea01fc01907be067200ec82b0fb5006600c8817003a00fc3a5806f100a02bc307406f96060e1c184833d0cea2a4c059403f803a006440b83fd02722a9400e83fd003213fc01f810103ae0ee46b8806e815f2c0c3a588171c262a9c40280af1776031c5de40af902e026c0a7893c80ff15cc865401d803202bc03f806f007e1df400e8e9b0fca15cc1a086ad0fb5036e74d8fc3152501be40b860f0c7201ba047c6bf136501fe00c8817011e1d2c581807f1c262a9c4028bbb177a183c15080c785562a4438f852b09e902ce40b860f0135023e00c808f015f2c0c001408f803201fc709877d0eb6205c82f85670dd20cac3e982c105aa0b1400985410cb605545ca407f803a01ee00187e5008b169c0d5403f9c26006200ecb03003300641fd8407003a00fc0598045070e000c184828508761bc403d8751076a023c0e683ab064901ee010825107f9011600c8407007e02cc0228751044202140ba89050de210ea022c01907f602cc00e803f00420ff41288cbd020201ec21d4019803201fc022913b00a3000c51d404580fe000c00c80b3007e007402887510de22eac04783b514ca1a8c5dd8801066211f41b5815f008a024602380ae80ff02cc01f801900a205d435d86f118ed014600c877d00fe014400187e50bc628ec4ee8a1f139619f40fb80a480ff06640994051816600fc4b28357008b28ec34f4019807e02cc02887510442) (q (ReplayFast.packedGroup 6 0x3c19e86c30876025423a86c300e610ea047c089001e0cf433a808f0b021f6a047c00b0112003c19e8675070e02d40478b7708760254252801c812b01ec408408f80160224007833d070e02d41c280bd1bae10ec047830d080d023e33a8b71102102260078309070d01ee17e837f047501ce0058387016a016425287f70d1e0c9202cc82310221c8c72387f50c7217b4705400f80b2003c6b4403f825e30740a2400f80b200fc2b380730d7638d403d85c1130a011c2a184cd093a2c7c24480350a3a002c4ec8a1d0002003c0cb89c71e9a031a039c5c100e6261203fc00b212101ce3f285130562302c2a1834f01fa121a033c00b057501660018bb680ab002c0a840538ace382c3398d83007100fe04780a680470f5c02c400f8016276450e80e31489003609a81b51b6a012a005c00b001e23dc01f800b001e206c011800d01120ff4033807f010900fe0078023160600fa011c00b001e2284011803f067a0e1c01f83fb00aa10ec55083fc8047002c00788a1004601ca021c37d002606842284023801e384c06d400f8136008c007800b0086014c1f48d490ea205c40f681f5098e0dc41ba8fed097a144428d80c28087026c02a843b07fa010c03987828087026c2b984310bde010c04283fd00aa10ec2118627012a0fec04e8cb90242047c34186850ba615b426b82bd0a010256007800b1572008a021c09b001e10c401183cf012a010c08a809d01be03ea04ec5ef0e49010e00583e9158e1a2421b8af6801f026c19e800f008604045c8800b00a6015418383fb08761f543bd8b6c8087003c01180550016010c05f80ad01ba1ff43b9861506ea36840f480ef1611010e011809b0016003c21880550086131c23083e71b42292c2f48f7301dd010e00586270bde010c08a8d8a801f026c27f83fd00420cf421880550876108c011800f07f60c1c6f780a9015e040465a809d0a9215343498865002207440c440af80aa0c1c00583e90d2607346d083330672055c5638437180a078405740a98136003c1fd843100aa10ec005802307d217bc313919512be0b7c23b8eb3038d003e04d802300e6003c190409b8016008c02fc0e1098d003e00580cb1032003a011c37100be002c011805f01520154059809b089102ce02f8387061208b403940a986e2017c00580a90047014c01140a980be0cf402a843b1d4e0ff204dc0550efe025600588190eb602a202fc00b007e206404a875b0152026c02a8ca916fa017c0ed899a812b16e44d88309141a01544cd81d90db223a4001800b08421fc433a8ce7012a0e3434a84770299026e005881900aa2a9c04d8c49155902a65fe800a812b0ac402f8a0d1336137c041c1d90b1234e202fcc5d0cad0156041800b00be0154054840d20bd01ce005881900e5020e005805f103201541dc80a90b520e140d4811d04fd017e02f8055001623dc1b8405f80aa0dc401f80550772020c19e83fb07fa1ddc74f83bf012a017a041c05501060dc2054c05506e1017e23a80558016015440c80b3047e017c0548fab0166002c02a8819047e017c054820c8167131c054c0550152002c0d4823f02c502a602a800b081a1322039c5270ec62b8c3b98b1480b30df42294055807e002c02a8059086201cc01e84c680e700fc2944059801623dc02a803f0016206c006833d01120ff4033810118c1015602a800b114200fc02a83fd00420e1c17483fa80ab015401f80231bde0ff4010843107f6002c2db83bf0de2131c1bf80730db601b40d180ba80ab00fc1fd833d00460ff427f8021070e0c24172844d03a630aa011c0b30ea200fc011843b0b1e10c41c383fb0846000c184844900aa110c31385b70ae617bc02c86bb0ef6082c3ed83410cfe104c5b186b71b160a5414180a90dcd02ce01f802308760cf47df83fa804700fc21883870016000c05987510b6e0efc37886a3175616ec23e838501ce008a059c03f07f61dec184843108460cf41728675089a02cc042840b0682083c3ed812b1a22195416140eb86ea068c064811281bf002c1ba87ed0eca0b6201fc0df001603ac01f40ff80a22ed202ac751001602b43b9861301e900fe2dc800300aa00fa07dc00b07d20f3c3b384370746055c0978be915761dcc22140f5848e13c431040ef912603140fc806b0e3e17a427940eb806e01547d540e1806e3eaa063c6f5018d037e02a84c681bb002c1ec80bf015a1854309806d04ea3cdc1d3843701c1031e1f78276818705f423740b3815a002c30a8613149601b413a83fe815b002c1ec880d05d60964278871506fa37b204ac00b056e228407a4055801623dc17280a700aa0b94005881b012a44aa02ac2e500aa029e00187e480ab002c1f4837303de015204ac3750352207a033c00b1036019c57540898016183c04a40839142002a033c6190016228440d8089015d015604a800a807f28ec508403197b20b5c3ed40198ace0d92007cf2b07be02bc57190d502b61a22006c15d0c323832005c03f00320034001800b0846101c21883870c4e17bc2b983090b76171c61585a316d206fc2e98d8b08ca02a40b9863710c2037a005c00f0062002c3a58019098e3eac1b886e90ee21a8c23e85b91ad6266c5d5824d018602440af81611a9100360078031007e002c3a5801915fa003403384310c4e17bc2b985d50ba6042408a84cf070a) (ReplayFast.packedGroup 6 0x35c411802b05fa010409581a714a601ea000c10d01de04b4077800100b201e42e08089018619040cf80e50fca1b3405780470832042c5fb818c81df000400e90091bf1000602c80790002169c4d68ddb015b068441185670159000602c807901de000403f80010342208c2b380ad00cd03be0d088230bd6159c51680ad8c8219c202cc10d00b201fc02c813100b204e2048c6cb137d016602c806700b217fc09d805980f2003c3748117003a016406580ad0206036c07783ad084e10942e0818f05aa030c3f286cd015e150c023849f093a0a8c009812b02ca024410981e70cc1040e2b9830b0dd201cc5d980e080b301e408b85ed003a040c89787e50d9a01644c741038002040a09ac6e915f5040e08187e50b821b344bc899106fe01d2096c12d0175045e08b8ddb022e01fc09c8117822e17fc0a4811700f20074007813b026a02b20a4c11700f200d423a411780f2003c00e80d7022e032c4d385af1351045e007807901ae00740818117026b0c2c374856701b603bc1d685731552109c16a818f0cd62ecc0708749186a0a7a08bc079003a003c06b8001020702b446a89bd01eb15cc39040d78ace208c7038669034e00e43b582f5087d003620b800c8137208c30883d7020605da047c82300563c7413f401d803a02d4211838701ae101c04783b90ae21c82047c01d016a035c2038387013601e4007808f0042291206bc01d013601e4007815107720b9c0a880f4814319f4046c7f50e1617b40bd401d803a17fc00e80cb013601e40078639011a26a404787e50b7a170411c86bb135625dc4c7856700ae150c023842919c61dac24f82a3174e0524036857f075607c409a80d70025023603c800f019e376a00ec079001e00740a9847520be159c37480190a86011c31d853f0546015c092806c803b023400e807f01b601e431c800f0ace1ba42e08239018602bc02b8047022e0a8c184806d029e0d0200ec0a1011a05542de89d113d60f0c33e83090039055600780790136023405087e50b821b340ae83c30ace18e40aa415d8dd2159c31c897b1326015c2a180470852127c24e82a3174e01b42bf81f1026a0fe40664155881205260a487f8814301e4007809b011a023c82f80a102a71f942d386cd132d02861a8801908e9023e3a4803f0c7217942f6860d0c22012c13a87e107561fe41268104811b003c03c809b011e02340a980a1013601e40a980f588ea208c60581a9006a18ec31e804b049e004a047c74906a20df40478c35036a183407a804a82a7026c03c800f02a3033c0a884c8811b00ac375808d1e3a18443b580d282a318e441181a91da219b42b2855f00963c741be8d8c829f07c417c82010cc1026e04d810d821a02d209fc0010169026e04d80670bfe04ee0008a2c81371e5c09d809b027e376c3cb813b013604fc09c409b8136032a09fc0790ace04ec31c9009027e26a44d38405029b2b040a4c4270bda066a0a2c239131d04fe09d813f000205064de8239132104fe00780790c7200042b385c10ee225e402b824c827701e400780cf1bb6003c03c80cf00fe003c03c80cf027300042f540cf904618e470580cf0c221daa098c9ab025b1b2c3f240cf904618e4705843f05f6012a05ec6cd0d962652050c7e5019e16c4050408d85fa00ac4118f1d051a1dac0d38103004501ce3a4807280f3003c03c8195017a02d41c384310c0202345998406811b02142188423016a0dc42db8309077e1ba4046812180422ada046c7050c021a1c3cb87f9075602342b9862704690236046813105ea1bd205ec0790b722d0a03cc0bd016a10c43008079080e047c07cc0210fe901e603c800e811b1d2404683ab1e3a0c940e181cd0a361a9a046c03f02622fbc32186f503020df43c682d280f30bf421886eb06e216dc26383bf06fe0d3c20d8047038a086c0468079090206c205ec0f90b7226c44eb88e9017a043e087872081f30dc409682fd001e1bac2dc87e50cca131c090841501f1048617e86eb1f56131c1bf80f9062e09bc04681210ac601e2047c03f1fa61c6c38c830302d209ec27883d7011d04c601f857f09e20a72096c5b9136202f400089c48017002c0d7412b80161872090c00b0a61047e00582a4823b002c118411980160b72058c00b0161045e0058ed48227002c27741098016134a083c00b04810416005836e81fb002c25040fb8016120a077c00b218903860058a2281bf002c1fa40dd80160fc205ac00b0169036e00589e08197002c4dd40c38016263205fc00b144d02f60058a148177002c4f840b38016188a057c00b134902b600589ce81532d2c6d8870c814f1d0c1bb40a5807e0e8c58e837d0dea0276278857e80e7208c61a87c90f96157c039409b801627844e790c50149025638d89390f960afc17f408f8262004a041c823222600e203dc1a7004501ce17a8012801f002c0078073094100c62b9803080e7003c17280a6801f000c03d800b00e6101c0078431016a0e1c3008b3280f701cc00784310a52002c0398387001e131c18480b50862180419e808308760bf418b807b008e0dfc1a4871b009d0226005904280e7000c0078bb72041003e001800f067a0e1c03984b901120c2404a4089899219d41c3882306122ddc21d827f07560072039c00f0112023c039809580160e1c05a8407094a0c9c2c38b3280e7)))) (q (q (ReplayFast.packedGroup 6 0x246030805f00ae040c07f821d172e03640484103800226f418885731ad62ecc4c98afd13b503fe02f814080af000402b80d780c228ec3f2842d0d9a26844b290cc80af0e0c02f80d70c72015c3f286cb0d9a03fc2f585e713a22b0418890fe81ff017c3be80610ace036407f83b3029903fe00089930b8225944bd40d9800226442e0896512f1015e00080d70c72018457e87e50d761b3409b85c10da6159c018897500ae01b206bc05f0efa1f9436680d7222200040308965098d035e02f86cb13a226fc4f383b3055102fe000808b9e762ac203ed12d000101ae306806900d613ac03e8dc9217101f6045863b00fa167202fc05f20be000402f803708e9017e00087e501b2000402f87e50d76018420780bd006e012401280d70ace01cc15184cd017e04ac350816520f9017e00087e500be0366216803701971b1434f405f80021f94030840f017a033c02f40bf90461ba42b3843f0656132c17a882680e71ba40568072811f000403680b30da612142f284b3221501ae0358dc909d63bc203ac33300010186030838280cf00041b986391c1620442ae804a80c32edc51d87e514321aec71a83e50b72283400085c1130a00bc2a14051800218e441181a906ea00b4336402580be000200bc72301c630d43e7400f86320002001c60108610006001801700a2000c289800f00ce000447a810f13b9005e05a8423070e101c2528721002e16143fc400f800201c2001c003000201d41fd8387084602d401283b90ae2003c526862f0bee0ff472381090e461cf439f83cb0ba615f4267889f21720c242918bd909b9003e03a802507720b9c03a8387004a003c1fe82030771003e03a838700020fec012813f010a0ee42b8877b01fa003c211806108760acc184820b0dba1f6c3408b6302da1ada018c60d0061018605f804b00623c74036812f163a01e2018c75301b1009603a800107f603f40078387011e00c421d8025077e032c05a830904161b740308341082602d42fb84230212391c1e4873d0afa12442d94025800201d41fd808f01fa1a1c00783870956032c2b980b5061201843ed867f0d0202d42fb85730846042472383c90e7a00942c8889702f1032e000807507f61dec05a8639019603d607780f50526188207ac0ef07aa3062018c08f00ea00041fd80fd001e0e1c05a80f50dde0ff433e877b016a00c431c808c81eb02fc0778031843a0c2401840ef8c721542065c6ef01420ff2018c0b50bee15cc03084230212391c1e4873d0fb616440dc828f006102fe3aa839e811f01d4086400f801e131a044c77b0afa164444b817917ce1952007c075086214a403a8431016a180400083fb001e1cf43fa400f80ea02d4211838700020fec218800f06120224078842100c218041178ab70afa1e6404786fd0ca618ac2d9821108220d02047c62d02de194a044c4ab00c218043bd8687045e1f042be8591112e2f9c32a87db02f219fc0124075800601d203dc07904ea012a03aca3b00e901e60da8397002501d600089b700ea0ac40994075800235f403a800f00021a7c1bf81a919161bc4164833e80eb000407f4071947602fa033c001147626da000c003000100d63b58be500d9007624e8c268003007403383870002101c21180f5016900060338001003a01e4007807107720b9c23a86e90ace208c1c38035181606a40478075082e061404483fd00420024160867d0f92141403d4089882e1ba43a48fd303961a9c240847d076101d660586e90ace0ee42bc80730b9a0ff4010853d098611c403a407b9d660e9203ac0b50bee35c42c6831b0ff501c603c8067070e000400e800f005613241848d7107fa1d246ef8225082e0222033c07100ea00742ff8067032e196a038c0711bb6032c038c079001e1ba42b3807b00ea0074038810502160152038c079001e1ba42b3807b00ea000400e80ef020601c43c74103821637a2077c079001e1ba42b3807b00ea000400e810301de01c43f280e18b82045a038c6e90ace19040cf80e50cd61684005811901c201c425a89090d5103be3748567021615cc2e080ee821719040cf80e5008e19ac00580e0820719042e0897b033e0394335800b01c2011c383899281c30a8c648810a80f701ec6ed807b019701d400e812d0ae616f446e872113a101ee03a807b1352051403c800f00f601d407089b51bd219f400e8079001e15cc06585f7135223442b385430852338c246847117661fe40a587f5062a0c4c1e287570bf60b34233407b80ea007403d8102822f1b344ba410380aa15cc2e0897b01df232439040e18dd2159c3a48135186a3d3438c87cd002614dc12184ca80f7003c03c801d00ea01ec082800f00f2007403a807b0ae61f943668993119a1c8203dc6e90ace150c24f801300f603bc12280e081df17dc0778b3311b103be2b987210ae6334203dc7491e9901d603a905f00ea000400e807900f6105c26480898c82068441180e51da219b40c6856502b604aa03dc075000201e400784c9104606a411282f5101641c4572407580f2000400e800f00ea019c015c0ad005501d603c800f0002007403a8079015a003c200815280eb00ac2fb815311be2042015c6e91046035c015807b009201d402c8f1d087a476a03dc0d70dd2159c41184cb0546127c095801305ea01ea02cc823181606a46b380388057) (q (ReplayFast.packedGroup 6 0x382a016c00d004a0cf433a8085020200b421d84b7001a0cf43618033006b2e8c1fe4033801a102c0288cab070900b60068101067a19d425b800d005a0084012833d0cea00cc1df84b9055900ce31c88230082382c306810e805b0034012802d077211d4006803d05cd00b6411807b005a042431c85e50712030c82880eb017d009e013804a804b003400a8431004a18042d183b900ce013a012c00d08620cf433a8085020200d4255803308761b0c10585a30fb62db435a8575004a1e1c3804035801a14a2019c03d098d00960068015067a44540068015002e0cf434583af0af9005e0068422802b02d4006c03300aa003400b803301950036006801700660382006c033099200340378081002e1aec00a80c10d5202e423880250ae61632012c5f7001b01bc04080170d7600cc0128037001a00d430681071c5a1aa201ac0810066009401a80c102ae01c201ac0250102005c35d80af151d00360378037004a0534040800d002e1aec0198567002a03043548157163a0e8c0d286fb00961e540924015802e1aec01280b7015e00d2006c033002e01bc01280c9017a005401b800d005611d2006c025014a005c35d8033001a026c3b580d701fe034c06680708137069c04d406f802e1afc03740178fca005c0198357006600940648c8880f303d407780b704ea23ac57a405f89d61d4c0a38e290afe1384066403f8e92377c0a6803f00ae01e406386f50afe144407440178066005c02a405780ae02dc02f4071963a04442f2406f8066450a00bc0170066322433340378066131a00bc017006640aa00bc03308ea00cc01b84c70992170400b80b0806f00dc3f2803300de038c3fa802500f6029401985ed0c02040c41181270c7201fc0da8e7d034e1794009815709c604b201bc0371c8e0094019806700de1f92022c41504f6050201bc0330e46170445f84c710221322019c033006e01140858070806700cc02280c5085a051400a40c5806e31dc062803317d6052a062c045018a036400ac6c50029036601b8c77018b009402280330e46018c040814502720434355847f2106031471480d8806701141728037172e0472003c007017500060198000805b00b4000401b803600020a6cafd0001052e36f800082930dec000414592ca000200fc01f000105066f28000827f2ac4000413b86c6000209cc7ed000104de0ac8000826b103c0004133897a0002098c6d3000103160628000807b00f4000412d8dae0002013c55d0001003e007802682572af40004129801e0f32093caf9000104665f48000821b39a40004107a15a0002075cf3b000103a6712800081bb394400040db9c4e0002064cbcd0001030619c8000817f0cd400040bb801e030205bc3db000102be1ee8000814b0f4c000409583ea0002040c1f3000101ee1b9800080c70de4000406186ea0002022c063008a018405780370472036a03cc0dd007e377c04a87e10dea1c5c2bf406380c6011403080bd008a018401b8c7680c70004022896500c600dc693815280c7000403c806300f6159c0228965006e00946938b0d0ae617dc04081fd1c8e2514727872301161b34012838d065e267a045c0010dd22594369821701161dc407f8abd186a01b409380b6811700043a48ddf0da62a62040c4091619018e03d8025008a1ba405d806300af012c02b407b800201e402289650b72334a03cc001008a00dc4b28c7680c70004374877118de3894036812f0192398c074405780ae000202fc03f163a01ec1d34057807e018a022c037008a349c333404580be01141f2803700ae1f92022c05f008a00dc0178e8280c7020403c84eb00c501fe31c85c4808b00bc022405f907600de000802507a601fc36f805f006e1964845407f8002017c01b810680bf01fc02f804d000200941e98fab20be06a4411807d1ace0394112407f800200941ba83d3007a08a47d5406780020f4c0524057821a22b2012c057004a019c1ac811c804b015c03f8025191101fe000802500ae00dc8424065800206a43698ce501d609a46e48c7e804b046408b807f0992046408b905f00ae009408c81170696016c0338c8b00ca179a02dc00103e606a405f87530d56145428d847f0cd6016c01c8279201d01ae000806b01150466000806700ae01bc01e81078b7a041a08bc0010de22a8a037c35f0161019e033806f115a015a037c05700de04361ab8d27005e0d647a8402f8002150c37b802e82170d6406d406f80de015a04ac7190e36025427584f112223dea033c06700aa019c02f807e80cf000402b80670216043464441118c760a02085c067021611d2087c0011e76449457c8ff505a21762086c03720bd042e0008067007a417a033c001004a208c02b834b00ce322401b81a9009a0444072822505ea115c1d58f3b0646363a033c001004a015c1a5840f00ce04247b4801785fa208c2b380ad002e391a084c0010352121c11481090316107c79d85650896363a033c02500ae0d2c31c81090992208c033410980020a5c114410591760002081c35f130503fe3748be081f73fb400040d999161c9c2f340d7840e0002061c0010bca17140ab812909d61b5a05dcc6f00010246561800080c30004375836680bf00dc00040578002015c02f80db00c203ec5cb86cb017617044b280c280af000406b805f00ae018404885af0205) (ReplayFast.packedGroup 6 0x1cfc105877b010a04043fc87db077a19fc2c586b711360a52007c001001a03f40028383001a18e4007801307fa000c00a867d0ef60232009c0150006003400786390ef601e40188085020203ac205813f0fea10ec15985ed0f3632ac2a28cff0709003e0008015001a1c8c377807900620244075843b041600441a5835b00ea0e1404a80fa800b00040018015001a1dec07e84210862001431385f117da1c8c39f873d012210ec15987f91ac6002600b85731b16050c09486d5071e19fc3ed4005801a10c4004800506e100260008015001a1bbc0074005802a003421886010fea0054001800d000203f421884ab0e461cfc39e809108760acc1058005070a0d6c00880450dea031c02f808f02b60024149857e80230034042810122fd0016006800101fa03c40308005008a04e437a805e800b003400a8003002e1804370808502021fe41de80890b22216c76080a30175000e000800d07f500060068015000a000c00080130772004400682e7001a005400b87050c5e101c2fb85730d0e1e5c3748771026201b409e8df91c8e0f143dc85030ba5004e0068015000617dc07c800d002e004c0008027000a1d240a68ddf0876086425481990256082c00c83bf0d9e006c38c8775186a0d040b587d7062a046a00dc09f2106132401c85a101ca02640734019800a009c3a4814d0026000437485670ee203fc098808b01d201b41c581368027003400a8001080e000c08f80118042391a000c00d00220ee41738011000a00043ae875f0051000600a800d000600040108bed086200140088823065610fc16082f50026150460584748023003400a8003000200845f6843107fa001409a843b004e00ac0084001804e029400280191046000461a81a10f6630843384001904601143a480a50e3205fc00d80ed06fa10e4219855f09ca0002013c00d002a000c04285f7004e2b042034027801a000c167800d004e0ee41738005004e1ba43b88131005303ec23a4027801a000c2b98393001a001409a843b010a0064039804d0416009c2644019801a0062013c07d01a23b0200cc4310a521ba43b8813101f6131a005c00d002a005c33e8407071a1fd45d986090c160c4c3fb870d07560f1412e857d04ce060a004c0e9074604bc0ab811900d9000e1c18015001a0014004800b007e0ff4010867d0fea00dc001400b801a00242038085004a00340048407010a00140a6829880130054006800b00ce0ff40108009001e10c431c80a08017003400281350876002c1fe8021001e10c40678011877e1b3c5d1400f956e0052005c00d002a005c0428005026a10ec34387970e0a0404105840b06820d6c1c2868b1a8601442188ab70f7213ec0308104800b003400a8017067a19d40058407000a0ee400785790c5e17dc0138705002210ec36189030412337c0148e47128a362c2e980a700ba1744453817309ba12542cb4011802a005c006800b080e0cf400283b9001e18bc2fb8027023e16941df8567005a0e3433a86f71bf2391c1d583c5078e1c8c3a0859f096e3d344348d8b022a02ac16d83a2801f003400a802d071a002c203833d0cea003c1fe80210012004421d86c31206337c0138015002e182c2cc8885015100460028475001a002c203802d001e00141dc833d00123a7c1df8371003218ec019400f801a015c08f4005801a005400b800b080e0cf433a800f070a00d4002843b0d86240c104836d0ae617dc66f80290812082c008858b0ba203541a340298f0e0a0c3584005806a003c016800b0f2e003400a821d070a0e34203833d0cea15cc2fb83570952001431986310052025c10887f50d1a03ca014c02f002900467f88014800b005400b85f70ae61fd43a187410fb600441898005128a362c44780290b3e163443480f7024601dc113400f801a005c00a800b080e0cf433a800f08761b0c481820919be00d44ab877500121e1c02086330ba225142c540418d7a005201ac00d006a00b419e8675006d003e0068035005a002c203833d0cea003c01b402f8ba2391c00b8015128a029a007c015001a17dc2b9821d0cea1fd43a187410fb600441898945005e003c01483bf0d821a5201bc00d002a18e402b83fd004200240464035801a0054218800b080e047c090402d801a087c0068015005a002c2038085076637e431c800d002a101c04283b3158217b412d40338ace1bdc2a18047099a11a41fb8b1f0b8900b6006800b080e021408f8025801a00540108e608017003419e8025006600b401b843b0d8600d400583fd001a00f65d1843a801700341dc85a5077e11d40228567014a208c0308c451816010c00585410a72320c034813a806b0034012833d006600b401b843b006a0efc01e83fd0042088a01ec4c9014a020c022882300c23b442af8042806b003419e843b0d86029402c8049006a02b42b380a5104601140418053002619c4005849f034e01b428d8646806f00340528823024e09fc0a481a7070a0df426482610c7e01ec41188110882382c28f80dc8067005400b800d004a108419e84310be2189c016838d156e44546fc87430252050c6c5402d801a00942b98092804f003400a8b9f07f90096006833d004a00b402b83fd004e3a9c21d4027801a015c1fe80a5104601ec73e8111001a005419e8027077e12e43608b2c804f01ec4118811004e))) (q (q (ReplayFast.packedGroup 4 0x1dec5c18b68802300240488723001f00540068009000a101c3fa8e610c0217dc042843100f20e0a004c001001a03f2002c001001a000c00a80fd000a0efc3638009001e1bbc1fe8011019200f2008c00d0006005433e877b02022ecc3fa85cf0e15003e0008003001a00141df86c70ef603f4007843b0416004483383b88023000400680fd000a0efc0078381009a16dc21884c900c20192007c00d00f616dc2d284310772016c2354009801a000c00283bf0d8e1dec00483fd0cfa003c5b6843a801f00040068003002a005c00283bf00120ff437786c7010e19f43bd80fd0192021465a854b042a1c2c26d8c0908c600ea004c383001a0004004843b01fa00141c08131009a003c07a804501be1bd4063830100be02cc0b0815b013a008a007c001001a082c00283bf01fa00441a5835b070a019415a4009801a000407e80c9000a0efc2db806b0861001600780050002003400a86ef1c8d0016000800d002a000c007877b01fa10842fb811708760acc00283b90c5e391c5b687f90e7e1cf43408008800b00540078e47002a000c0068001000a163c07e8117056610ec00785f70ae612ac3bd8013008a00e400c838506b6000c006843b04160acc5b686b7091a08141a24019814a018400f8139026613a400e4013801a000c00a80170e7a) (ReplayFast.packedGroup 2 0x6000800d002a004400487230dde020435590830e3242e42a084c90022420c004808100c6171400680050bda146c06d811280230044005c0010006005400683fd0eee19f43778005080e00943fa870b010a17b430085f7099e10c403f800b0fb212da008c01100270034001843b041600140cc82b3080e)) (q (ReplayFast.packedGroup 1 0x3c009800d0006005c00a80090e46020435584710e7a1cfc3938011077e1b1c00284070ef62f9c4a2857d0b22227c32a885b000217dc2df80070b19) (ReplayFast.packedGroup 0 0x16)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2466228 : (runProg 6 (evenMask 217) (s2466228,get4 s2466228 0) p2466228).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H3_R1.H3 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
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
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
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
  have Z368 := (m.sepC 8 (by decide))
  have Z370 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z376 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z385 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z386 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z442 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z448 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z450 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z453 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z473 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z486 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z531 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z534 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z540 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z559 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z561 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z570 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z583 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z584 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z592 := (m.upC 12 0 [14, 8, 28] (by decide))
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
  have Z697 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z700 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z701 := (m.upC 14 0 [12, 6, 46] (by decide))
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
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z769 := (m.upC 15 1 [14, 13, 47] (by decide))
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
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z847 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z849 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z866 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z868 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z870 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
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
  have Z911 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z925 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z953 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z955 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z956 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z962 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z964 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z966 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z985 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z987 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z989 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z993 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z994 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z995 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z996 := (m.upC 19 1 [23, 3, 51] (by decide))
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
  have Z1055 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1065 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1071 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1073 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1074 := (m.upC 21 0 [17, 29, 5] (by decide))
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
  have Z1122 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1124 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1132 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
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
  have Z1164 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1168 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1170 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1190 := (m.upC 23 1 [22, 21, 19] (by decide))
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
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1214 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1215 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1220 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1229 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1231 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1232 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1234 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1280 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1281 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1283 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1309 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1324 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1336 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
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
  have Z1422 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1425 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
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
  have Z1502 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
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
  have Z1529 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1530 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1531 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1532 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1533 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1535 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1537 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1539 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1541 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1552 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1562 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1563 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1582 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1583 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1598 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1619 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1624 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1625 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1630 := (m.upC 31 1 [27, 23, 15] (by decide))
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
  have Z1655 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1720 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1722 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1725 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1731 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1741 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1743 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1745 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1749 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1773 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1774 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1783 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1804 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1807 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1844 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1853 := (m.upC 36 0 [37, 38, 32] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1864 := (m.upC 36 0 [38, 32, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1876 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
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
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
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
  have Z1958 := (m.sepC 38 (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1976 := (m.upC 38 0 [34, 46, 6] (by decide))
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
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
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
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2072 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2081 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2118 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2121 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2213 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2215 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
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
  have Z2248 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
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
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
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
  have Z2505 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2506 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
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
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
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
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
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
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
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
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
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
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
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
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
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
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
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
  have Z3335 := (m.conC 9 (by decide))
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
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3623 := (m.bitC 32 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 1 0 2 1 (by decide))
  have Z3901 := (m.pairC 1 1 7 0 (by decide))
  have Z3902 := (m.pairC 1 1 7 1 (by decide))
  have Z3903 := (m.pairC 1 0 11 0 (by decide))
  have Z3904 := (m.pairC 1 1 11 0 (by decide))
  have Z3905 := (m.pairC 1 0 19 0 (by decide))
  have Z3906 := (m.pairC 1 1 19 0 (by decide))
  have Z3907 := (m.pairC 1 0 25 0 (by decide))
  have Z3908 := (m.pairC 1 1 25 0 (by decide))
  have Z3911 := (m.pairC 1 0 28 0 (by decide))
  have Z3912 := (m.pairC 1 1 28 0 (by decide))
  have Z3913 := (m.pairC 1 0 31 0 (by decide))
  have Z3914 := (m.pairC 1 1 31 0 (by decide))
  have Z3915 := (m.pairC 1 0 35 0 (by decide))
  have Z3916 := (m.pairC 1 1 35 0 (by decide))
  have Z3919 := (m.pairC 1 0 42 0 (by decide))
  have Z3920 := (m.pairC 1 1 42 0 (by decide))
  have Z3921 := (m.pairC 1 0 44 0 (by decide))
  have Z3922 := (m.pairC 1 1 44 0 (by decide))
  have Z3923 := (m.pairC 1 0 47 0 (by decide))
  have Z3924 := (m.pairC 1 1 47 0 (by decide))
  have Z3925 := (m.pairC 1 0 49 0 (by decide))
  have Z3926 := (m.pairC 1 1 49 0 (by decide))
  have Z3929 := (m.pairC 1 0 52 0 (by decide))
  have Z3930 := (m.pairC 1 1 52 0 (by decide))
  have Z3931 := (m.pairC 1 0 55 0 (by decide))
  have Z3932 := (m.pairC 1 1 55 0 (by decide))
  have Z3933 := (m.pairC 1 0 59 0 (by decide))
  have Z3934 := (m.pairC 1 1 59 0 (by decide))
  have Z3935 := (m.pairC 1 0 61 0 (by decide))
  have Z3936 := (m.pairC 1 1 61 0 (by decide))
  have Z3939 := (m.pairC 2 0 7 0 (by decide))
  have Z3941 := (m.pairC 2 1 7 0 (by decide))
  have Z3942 := (m.pairC 2 1 7 1 (by decide))
  have Z3943 := (m.pairC 2 0 11 0 (by decide))
  have Z3944 := (m.pairC 2 1 11 0 (by decide))
  have Z3945 := (m.pairC 2 0 19 0 (by decide))
  have Z3946 := (m.pairC 2 1 19 0 (by decide))
  have Z3947 := (m.pairC 2 0 25 0 (by decide))
  have Z3948 := (m.pairC 2 1 25 0 (by decide))
  have Z3951 := (m.pairC 2 0 28 0 (by decide))
  have Z3952 := (m.pairC 2 1 28 0 (by decide))
  have Z3953 := (m.pairC 2 0 31 0 (by decide))
  have Z3954 := (m.pairC 2 1 31 0 (by decide))
  have Z3955 := (m.pairC 2 0 35 0 (by decide))
  have Z3956 := (m.pairC 2 1 35 0 (by decide))
  have Z3959 := (m.pairC 2 0 42 0 (by decide))
  have Z3960 := (m.pairC 2 1 42 0 (by decide))
  have Z3961 := (m.pairC 2 0 44 0 (by decide))
  have Z3962 := (m.pairC 2 1 44 0 (by decide))
  have Z3963 := (m.pairC 2 0 47 0 (by decide))
  have Z3964 := (m.pairC 2 1 47 0 (by decide))
  have Z3965 := (m.pairC 2 0 49 0 (by decide))
  have Z3966 := (m.pairC 2 1 49 0 (by decide))
  have Z3969 := (m.pairC 2 0 52 0 (by decide))
  have Z3970 := (m.pairC 2 1 52 0 (by decide))
  have Z3971 := (m.pairC 2 0 55 0 (by decide))
  have Z3972 := (m.pairC 2 1 55 0 (by decide))
  have Z3973 := (m.pairC 2 0 59 0 (by decide))
  have Z3974 := (m.pairC 2 1 59 0 (by decide))
  have Z3975 := (m.pairC 2 0 61 0 (by decide))
  have Z3976 := (m.pairC 2 1 61 0 (by decide))
  have Z3979 := (m.pairC 7 0 11 0 (by decide))
  have Z3980 := (m.pairC 7 1 11 0 (by decide))
  have Z3981 := (m.pairC 7 0 19 0 (by decide))
  have Z3982 := (m.pairC 7 1 19 0 (by decide))
  have Z3983 := (m.pairC 7 0 25 0 (by decide))
  have Z3984 := (m.pairC 7 1 25 0 (by decide))
  have Z3987 := (m.pairC 7 0 28 0 (by decide))
  have Z3989 := (m.pairC 7 0 31 0 (by decide))
  have Z3990 := (m.pairC 7 1 31 0 (by decide))
  have Z3991 := (m.pairC 7 0 35 0 (by decide))
  have Z3992 := (m.pairC 7 1 35 0 (by decide))
  have Z3995 := (m.pairC 7 0 42 0 (by decide))
  have Z3996 := (m.pairC 7 1 42 0 (by decide))
  have Z3997 := (m.pairC 7 0 44 0 (by decide))
  have Z3998 := (m.pairC 7 1 44 0 (by decide))
  have Z3999 := (m.pairC 7 0 47 0 (by decide))
  have Z4000 := (m.pairC 7 1 47 0 (by decide))
  have Z4001 := (m.pairC 7 0 49 0 (by decide))
  have Z4002 := (m.pairC 7 1 49 0 (by decide))
  have Z4005 := (m.pairC 7 0 52 0 (by decide))
  have Z4006 := (m.pairC 7 1 52 0 (by decide))
  have Z4007 := (m.pairC 7 0 55 0 (by decide))
  have Z4008 := (m.pairC 7 1 55 0 (by decide))
  have Z4009 := (m.pairC 7 0 59 0 (by decide))
  have Z4010 := (m.pairC 7 1 59 0 (by decide))
  have Z4011 := (m.pairC 7 0 61 0 (by decide))
  have Z4012 := (m.pairC 7 1 61 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4019 := (m.pairC 11 0 31 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4024 := (m.pairC 11 0 47 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4035 := (m.pairC 19 0 31 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4038 := (m.pairC 19 0 42 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4040 := (m.pairC 19 0 47 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4050 := (m.pairC 25 0 31 0 (by decide))
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
  have Z4053 := (m.pairC 25 0 42 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4055 := (m.pairC 25 0 47 0 (by decide))
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4077 := (m.pairC 28 0 31 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4090 := (m.pairC 31 0 35 0 (by decide))
  have Z4092 := (m.pairC 31 0 42 0 (by decide))
  have Z4093 := (m.pairC 31 0 44 0 (by decide))
  have Z4094 := (m.pairC 31 0 47 0 (by decide))
  have Z4095 := (m.pairC 31 0 49 0 (by decide))
  have Z4097 := (m.pairC 31 0 52 0 (by decide))
  have Z4098 := (m.pairC 31 0 55 0 (by decide))
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 49 0 (by decide))
  have Z4142 := (m.pairC 47 0 52 0 (by decide))
  have Z4143 := (m.pairC 47 0 55 0 (by decide))
  have Z4144 := (m.pairC 47 0 59 0 (by decide))
  have Z4145 := (m.pairC 47 0 61 0 (by decide))
  have Z4148 := (m.pairC 49 0 52 0 (by decide))
  have Z4149 := (m.pairC 49 0 55 0 (by decide))
  have Z4150 := (m.pairC 49 0 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4159 := (m.pairC 52 0 59 0 (by decide))
  have Z4160 := (m.pairC 52 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  intro h27 h42 h44 h51 h58 h61 h63 h64 h106 h123 h191
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u51 := posOk (f:=f) (i:=51) ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mpr h51)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u191 := posOk (f:=f) (i:=191) ((endpointIff z 62 (by decide)).mpr h191)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u91 := (R u27 Z1322 27)
  have u108 := (R u44 Z2223 44)
  have u115 := (R u51 Z2594 51)
  have u57 := Z2912
  have u121 := Z2913
  have u122 := (R u123 (R u121 Z2930 121) 123)
  have u125 := (R u123 (R u121 Z2935 121) 123)
  have u113 := (R u123 (R u121 Z2936 121) 123)
  have u105 := (R u123 (R u121 Z2937 121) 123)
  have u89 := (R u123 (R u121 Z2938 121) 123)
  have u59 := (R u123 Z2999 123)
  have u127 := (R u63 Z3211 63)
  have u205 := (R u191 Z3880 191)
  have u206 := (R u205 Z3881 205)
  have u208 := (R u191 Z3882 191)
  have u210 := (R u191 Z3883 191)
  have u212 := (R u191 Z3884 191)
  have u5 := Z3893
  have u69 := Z3894
  have u207 := (R u208 Z3331 208)
  have u209 := (R u210 Z3333 210)
  have u211 := (R u212 Z3335 212)
  have u137 := (R Z3403 u207 207)
  have u142 := (R Z3451 u206 206)
  have u145 := (R Z3479 u207 207)
  have u148 := (R Z3508 u206 206)
  have u150 := (R Z3527 u206 206)
  have u151 := (R Z3540 u211 211)
  have u154 := (R Z3563 u206 206)
  have u155 := (R Z3575 u209 209)
  have u157 := (R Z3591 u207 207)
  have u160 := (R Z3614 u206 206)
  have u161 := (R Z3623 u207 207)
  have u166 := (R Z3671 u206 206)
  have u170 := (R Z3707 u206 206)
  have u171 := (R Z3719 u209 209)
  have u173 := (R Z3735 u207 207)
  have u176 := (R Z3758 u206 206)
  have u178 := (R Z3775 u206 206)
  have u179 := (R Z3787 u209 209)
  have u181 := (R Z3803 u207 207)
  have u184 := (R Z3826 u206 206)
  have u185 := (R Z3835 u207 207)
  have u188 := (R Z3858 u206 206)
  have u190 := (R Z3873 u206 206)
  have good : Claims4 f s2466228 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),Z3200,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z898,Z4132,Z898,Z898⟩,(R u27 Z1535 27),(R u42 Z2341 42)⟩,⟨⟨(R u71 Z303 71),Z3521,(R u71 Z303 71),(R u71 Z303 71)⟩,(R Z1053 u69 69),Z1731,(R u57 (R u51 Z2503 51) 57)⟩,⟨⟨Z564,Z3939,Z564,Z564⟩,Z1212,(R u6 Z1914 6),(R Z2697 u115 115)⟩,⟨⟨(R u71 Z723 71),Z4023,(R u71 Z723 71),(R u71 Z723 71)⟩,Z1419,(R u44 (R u42 Z2119 42) 44),(R u63 Z2815 63)⟩⟩,⟨⟨⟨Z35,Z3309,Z35,Z35⟩,⟨Z953,Z4159,Z953,Z953⟩,Z1587,(R Z2380 u106 106)⟩,⟨⟨Z368,Z3663,Z368,Z368⟩,(R u70 Z1091 70),Z1783,Z2586⟩,⟨⟨Z599,Z3960,Z599,Z599⟩,Z1281,Z1952,(R (R Z2752 u113 113) u125 125)⟩,⟨⟨Z775,Z4044,Z775,Z775⟩,(R (R Z1476 u89 89) u125 125),(R (R Z2218 u105 105) u108 108),(R (R Z2884 u64 64) u184 184)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3352,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z988,Z1626,Z2415⟩,⟨⟨Z442,Z3868,Z442,Z442⟩,(R u71 Z1142 71),Z1844,(R u51 Z2650 51)⟩,⟨⟨(R u6 Z638 6),Z3980,(R u6 Z638 6),(R u6 Z638 6)⟩,(R (R (R u27 Z1344 27) u59 59) u155 155),(R u71 Z2004 71),Z2770⟩,⟨⟨(R u1 Z811 1),Z4080,(R u1 Z811 1),(R u1 Z811 1)⟩,Z1493,(R u44 (R u42 Z2239 42) 44),Z2902⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3427,(R u70 Z272 70),(R u70 Z272 70)⟩,Z1017,(R u1 Z1655 1),Z2475⟩,⟨⟨Z501,Z3919,Z501,Z501⟩,Z1178,Z1879,Z2666⟩,⟨⟨(R u70 Z674 70),Z4001,(R u70 Z674 70),(R u70 Z674 70)⟩,Z1386,Z2048,Z2793⟩,⟨⟨Z870,Z4100,Z870,Z870⟩,Z1516,(R (R Z2323 u105 105) u125 125),Z3052⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R Z3207 u122 122) u125 125),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u51 Z905 51),Z4137,(R u51 Z905 51),(R u51 Z905 51)⟩,(R u63 (R u27 Z1541 27) 63),(R u42 Z2346 42)⟩,⟨⟨(R u71 Z311 71),Z3545,(R u71 Z311 71),(R u71 Z311 71)⟩,(R u6 Z1063 6),(R Z1744 u106 106),Z2548⟩,⟨⟨Z574,Z3944,Z574,Z574⟩,(R u57 (R u27 Z1220 27) 57),(R u6 Z1925 6),Z2707⟩,⟨⟨(R u71 Z730 71),Z4028,(R u71 Z730 71),(R u71 Z730 71)⟩,(R Z1425 u91 91),(R u44 (R u42 Z2132 42) 44),(R u63 (R u51 Z2824 51) 63)⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),(R Z3313 u127 127),(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z964,Z4165,Z964,Z964⟩,(R (R Z1611 u64 64) u160 160),(R u63 Z2388 63)⟩,⟨⟨(R u1 Z379 1),Z3689,(R u1 Z379 1),(R u1 Z379 1)⟩,(R u70 Z1099 70),(R Z1798 u115 115),(R (R Z2591 u113 113) u122 122)⟩,⟨⟨Z610,Z3964,Z610,Z610⟩,(R (R Z1293 u58 58) u154 154),(R u7 Z1971 7),Z2756⟩,⟨⟨Z784,Z4050,Z784,Z784⟩,(R (R Z1480 u89 89) u125 125),(R u44 (R u42 Z2227 42) 44),Z2889⟩⟩,⟨⟨⟨Z188,Z3375,Z188,Z188⟩,Z993,Z1630,(R Z2433 u127 127)⟩,⟨⟨Z459,Z3903,Z459,Z459⟩,(R u71 Z1150 71),(R Z1849 u108 108),(R u51 Z2654 51)⟩,⟨⟨(R u6 Z647 6),Z3984,(R u6 Z647 6),(R u6 Z647 6)⟩,(R (R (R u27 Z1348 27) u59 59) u155 155),Z2019,Z2780⟩,⟨⟨(R u65 Z830 65),Z4085,(R u65 Z830 65),(R u65 Z830 65)⟩,Z1499,(R u44 Z2243 44),Z2906⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3446,(R u70 Z278 70),(R u70 Z278 70)⟩,(R Z1027 u5 5),(R u65 Z1670 65),(R Z2482 u108 108)⟩,⟨⟨Z522,Z3923,Z522,Z522⟩,Z1187,Z1884,Z2685⟩,⟨⟨Z682,Z4007,Z682,Z682⟩,Z1390,Z2059,Z2800⟩,⟨⟨Z876,Z4106,Z876,Z876⟩,Z1520,(R (R Z2327 u105 105) u125 125),(R u123 Z3085 123)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3301,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u51 (R u27 Z916 27) 51),Z4143,(R u51 (R u27 Z916 27) 51),(R u51 (R u27 Z916 27) 51)⟩,(R u63 (R u27 Z1552 27) 63),Z2359⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3551,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,(R u6 Z1071 6),(R u51 Z1752 51),(R (R Z2562 u58 58) u178 178)⟩,⟨⟨(R Z578 u108 108),Z3948,(R Z578 u108 108),(R Z578 u108 108)⟩,(R u57 (R u27 Z1229 27) 57),(R u70 Z1940 70),(R (R Z2726 u61 61) u181 181)⟩,⟨⟨Z749,Z4034,Z749,Z749⟩,(R (R Z1450 u61 61) u157 157),(R u44 Z2174 44),(R (R Z2854 u115 115) u127 127)⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3318,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,(R Z975 u148 148),Z1617,(R u63 Z2396 63)⟩,⟨⟨(R u65 Z396 65),Z3756,(R u65 Z396 65),(R u65 Z396 65)⟩,Z1105,(R u44 Z1810 44),(R (R (R u51 Z2615 51) u59 59) u179 179)⟩,⟨⟨Z618,Z3970,Z618,Z618⟩,Z1312,(R u71 Z1991 71),Z2760⟩,⟨⟨Z790,Z4055,Z790,Z790⟩,Z1484,(R u44 Z2231 44),Z2893⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3382,(R u6 Z256 6),(R u6 Z256 6)⟩,Z998,Z1636,(R u44 Z2448 44)⟩,⟨⟨Z474,Z3907,Z474,Z474⟩,(R u71 Z1156 71),Z1853,Z2658⟩,⟨⟨(R u6 Z653 6),Z3991,(R u6 Z653 6),(R u6 Z653 6)⟩,(R u27 Z1378 27),Z2033,Z2784⟩,⟨⟨Z849,Z4090,Z849,Z849⟩,Z1506,Z2283,Z2910⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3473,(R u7 Z286 7),(R u7 Z286 7)⟩,Z1035,Z1693,(R Z2486 u108 108)⟩,⟨⟨Z527,Z3929,Z527,Z527⟩,Z1194,Z1892,Z2689⟩,⟨⟨(R u7 Z694 7),Z4011,(R u7 Z694 7),(R u7 Z694 7)⟩,Z1394,(R u57 (R u42 Z2067 42) 57),Z2804⟩,⟨⟨Z884,Z4111,Z884,Z884⟩,Z1526,Z2332,Z3158⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3305,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R (R Z949 u91 91) u115 115),Z4149,(R (R Z949 u91 91) u115 115),(R (R Z949 u91 91) u115 115)⟩,(R (R Z1582 u91 91) u127 127),Z2371⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3642,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,(R u6 Z1077 6),Z1768,(R (R Z2567 u58 58) u178 178)⟩,⟨⟨Z584,Z3954,Z584,Z584⟩,Z1269,(R u70 Z1947 70),(R (R Z2747 u113 113) u125 125)⟩,⟨⟨Z761,Z4039,Z761,Z761⟩,Z1456,(R u123 Z2213 123),Z2871⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3323,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z981,Z1621,Z2409⟩,⟨⟨Z421,Z3817,Z421,Z421⟩,(R u7 Z1122 7),Z1832,(R (R (R u51 Z2620 51) u59 59) u179 179)⟩,⟨⟨(R Z627 u69 69),Z3974,(R Z627 u69 69),(R Z627 u69 69)⟩,(R (R Z1320 u89 89) u122 122),(R u71 Z1999 71),Z2765⟩,⟨⟨(R u1 Z802 1),Z4060,(R u1 Z802 1),(R u1 Z802 1)⟩,Z1488,(R u44 (R u42 Z2235 42) 44),Z2898⟩⟩,⟨⟨⟨(R u6 Z262 6),Z3390,(R u6 Z262 6),(R u6 Z262 6)⟩,Z1002,Z1640,Z2465⟩,⟨⟨(R u27 Z486 27),Z3913,(R u27 Z486 27),(R u27 Z486 27)⟩,Z1168,Z1869,Z2662⟩,⟨⟨(R u70 Z667 70),Z3997,(R u70 Z667 70),(R u70 Z667 70)⟩,(R u27 Z1382 27),Z2040,Z2788⟩,⟨⟨Z860,Z4095,Z860,Z860⟩,Z1511,Z2304,(R u57 Z2928 57)⟩⟩,⟨⟨⟨(R u7 Z297 7),Z3495,(R u7 Z297 7),(R u7 Z297 7)⟩,Z1043,Z1716,(R u57 Z2496 57)⟩,⟨⟨Z554,Z3933,Z554,Z554⟩,Z1202,(R Z1902 u69 69),Z2693⟩,⟨⟨(R u71 Z714 71),Z4018,(R u71 Z714 71),(R u71 Z714 71)⟩,Z1415,(R u57 Z2076 57),(R u63 Z2808 63)⟩,⟨⟨Z894,Z4127,Z894,Z894⟩,Z1531,(R u42 Z2336 42),(R (R (R (R Z3181 u58 58) u61 61) u64 64) u190 190)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3204,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u27 Z900 27),Z4133,(R u27 Z900 27),(R u27 Z900 27)⟩,Z1537,(R u42 Z2342 42)⟩,⟨⟨(R u71 Z308 71),Z3522,(R u71 Z308 71),(R u71 Z308 71)⟩,(R Z1055 u69 69),(R Z1741 u106 106),(R u57 Z2505 57)⟩,⟨⟨Z565,Z3941,Z565,Z565⟩,Z1213,(R u6 Z1915 6),(R Z2698 u115 115)⟩,⟨⟨(R u71 Z726 71),Z4024,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1420,(R u44 (R u42 Z2121 42) 44),(R u63 (R u51 Z2817 51) 63)⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3310,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z955,Z4160,Z955,Z955⟩,Z1598,(R Z2381 u106 106)⟩,⟨⟨(R u1 Z370 1),Z3665,(R u1 Z370 1),(R u1 Z370 1)⟩,(R u70 Z1093 70),(R Z1795 u115 115),(R (R Z2588 u113 113) u122 122)⟩,⟨⟨(R Z601 u5 5),Z3961,(R Z601 u5 5),(R Z601 u5 5)⟩,Z1283,Z1958,Z2753⟩,⟨⟨Z777,Z4045,Z777,Z777⟩,(R (R Z1477 u89 89) u125 125),(R u44 (R u42 Z2224 42) 44),Z2886⟩⟩,⟨⟨⟨Z141,Z3353,Z141,Z141⟩,Z989,Z1627,Z2419⟩,⟨⟨Z448,Z3896,Z448,Z448⟩,(R u71 Z1144 71),(R Z1846 u108 108),(R u51 Z2651 51)⟩,⟨⟨(R u6 Z641 6),Z3981,(R u6 Z641 6),(R u6 Z641 6)⟩,(R (R (R u27 Z1345 27) u59 59) u155 155),Z2005,Z2771⟩,⟨⟨(R Z814 u145 145),Z4081,(R Z814 u145 145),(R Z814 u145 145)⟩,Z1494,(R u44 Z2240 44),Z2903⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3441,(R u70 Z273 70),(R u70 Z273 70)⟩,Z1019,(R u1 Z1656 1),Z2476⟩,⟨⟨Z504,Z3920,Z504,Z504⟩,Z1181,Z1880,Z2667⟩,⟨⟨(R u70 Z676 70),Z4002,(R u70 Z676 70),(R u70 Z676 70)⟩,Z1387,Z2049,Z2794⟩,⟨⟨Z872,Z4103,Z872,Z872⟩,Z1517,(R Z2324 u105 105),(R u44 Z3072 44)⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R Z3208 u125 125),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨(R u51 (R u27 Z907 27) 51),Z4138,(R u51 (R u27 Z907 27) 51),(R u51 (R u27 Z907 27) 51)⟩,(R u63 (R u27 Z1547 27) 63),(R u42 Z2348 42)⟩,⟨⟨(R u71 Z312 71),Z3546,(R u71 Z312 71),(R u71 Z312 71)⟩,(R u6 Z1065 6),(R Z1745 u106 106),Z2551⟩,⟨⟨(R Z575 u108 108),Z3945,(R Z575 u108 108),(R Z575 u108 108)⟩,(R u57 Z1223 57),(R Z1926 u166 166),(R (R Z2721 u61 61) u181 181)⟩,⟨⟨(R u71 Z732 71),Z4029,(R u71 Z732 71),(R u71 Z732 71)⟩,(R Z1426 u91 91),(R u42 Z2135 42),Z2835⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),(R Z3314 u127 127),(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,Z966,(R (R Z1612 u64 64) u160 160),(R u63 Z2390 63)⟩,⟨⟨(R u1 Z385 1),Z3690,(R u1 Z385 1),(R u1 Z385 1)⟩,(R u70 Z1100 70),Z1799,(R (R Z2592 u113 113) u122 122)⟩,⟨⟨Z612,Z3965,Z612,Z612⟩,(R (R Z1294 u58 58) u154 154),(R u7 Z1973 7),Z2757⟩,⟨⟨Z786,Z4051,Z786,Z786⟩,Z1481,(R u44 Z2228 44),Z2890⟩⟩,⟨⟨⟨Z189,Z3376,Z189,Z189⟩,Z994,Z1633,(R Z2434 u127 127)⟩,⟨⟨(R Z469 u106 106),Z3904,(R Z469 u106 106),(R Z469 u106 106)⟩,(R u71 Z1152 71),(R Z1850 u108 108),(R u51 Z2655 51)⟩,⟨⟨(R u6 Z648 6),Z3987,(R u6 Z648 6),(R u6 Z648 6)⟩,Z1375,Z2023,Z2781⟩,⟨⟨(R (R Z840 u89 89) u113 113),Z4086,(R (R Z840 u89 89) u113 113),(R (R Z840 u89 89) u113 113)⟩,Z1500,(R u44 Z2248 44),Z2907⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3469,(R u70 Z279 70),(R u70 Z279 70)⟩,(R Z1028 u5 5),(R u65 Z1673 65),(R Z2483 u108 108)⟩,⟨⟨(R Z524 u91 91),Z3924,(R Z524 u91 91),(R Z524 u91 91)⟩,Z1190,Z1886,Z2686⟩,⟨⟨Z686,Z4008,Z686,Z686⟩,Z1391,Z2060,Z2801⟩,⟨⟨Z878,Z4108,Z878,Z878⟩,Z1522,(R (R Z2328 u105 105) u125 125),(R u123 Z3087 123)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3302,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z925,Z4144,Z925,Z925⟩,(R u63 (R u27 Z1553 27) 63),Z2363⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3602,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,(R u6 Z1073 6),(R u51 Z1754 51),(R (R Z2563 u58 58) u178 178)⟩,⟨⟨(R Z579 u108 108),Z3951,(R Z579 u108 108),(R Z579 u108 108)⟩,(R u57 (R u27 Z1231 27) 57),(R u70 Z1941 70),Z2729⟩,⟨⟨Z755,Z4035,Z755,Z755⟩,(R (R Z1451 u61 61) u157 157),(R u44 Z2179 44),(R (R Z2857 u115 115) u127 127)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3319,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R Z976 u148 148),Z1618,(R u63 Z2398 63)⟩,⟨⟨(R u65 Z399 65),Z3795,(R u65 Z399 65),(R u65 Z399 65)⟩,Z1110,Z1828,(R (R (R u51 Z2616 51) u59 59) u179 179)⟩,⟨⟨Z619,Z3971,Z619,Z619⟩,(R (R Z1317 u89 89) u122 122),(R u71 Z1993 71),Z2761⟩,⟨⟨Z792,Z4056,Z792,Z792⟩,Z1485,(R u44 Z2232 44),Z2895⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3384,(R u6 Z257 6),(R u6 Z257 6)⟩,Z999,Z1637,(R (R Z2459 u64 64) u176 176)⟩,⟨⟨(R u27 Z477 27),Z3908,(R u27 Z477 27),(R u27 Z477 27)⟩,Z1158,Z1860,Z2659⟩,⟨⟨(R Z656 u142 142),Z3992,(R Z656 u142 142),(R Z656 u142 142)⟩,(R u27 Z1379 27),Z2034,Z2785⟩,⟨⟨Z854,Z4092,Z854,Z854⟩,Z1508,(R (R Z2297 u61 61) u173 173),Z2911⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3488,(R u7 Z287 7),(R u7 Z287 7)⟩,Z1037,(R u42 Z1701 42),(R Z2487 u108 108)⟩,⟨⟨(R u44 Z531 44),Z3930,(R u44 Z531 44),(R u44 Z531 44)⟩,Z1196,Z1895,Z2690⟩,⟨⟨(R u7 Z697 7),Z4012,(R u7 Z697 7),(R u7 Z697 7)⟩,Z1412,(R u57 (R u42 Z2070 42) 57),Z2805⟩,⟨⟨Z886,Z4123,Z886,Z886⟩,Z1528,Z2333,Z3178⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3306,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R (R Z950 u91 91) u115 115),Z4150,(R (R Z950 u91 91) u115 115),(R (R Z950 u91 91) u115 115)⟩,(R (R Z1583 u91 91) u127 127),(R Z2376 u106 106)⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3644,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,(R Z1079 u150 150),Z1773,Z2579⟩,⟨⟨Z590,Z3955,Z590,Z590⟩,Z1275,(R u70 Z1949 70),(R (R Z2748 u113 113) u125 125)⟩,⟨⟨Z769,Z4040,Z769,Z769⟩,Z1457,Z2214,(R (R Z2880 u64 64) u184 184)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3325,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z985,Z1622,Z2410⟩,⟨⟨(R u42 Z431 42),Z3823,(R u42 Z431 42),(R u42 Z431 42)⟩,(R u7 Z1124 7),Z1837,Z2647⟩,⟨⟨(R Z628 u69 69),Z3975,(R Z628 u69 69),(R Z628 u69 69)⟩,(R Z1321 u122 122),(R u71 Z2000 71),Z2766⟩,⟨⟨(R u1 Z804 1),Z4061,(R u1 Z804 1),(R u1 Z804 1)⟩,Z1490,(R u44 (R u42 Z2236 42) 44),Z2899⟩⟩,⟨⟨⟨(R u6 Z263 6),Z3415,(R u6 Z263 6),(R u6 Z263 6)⟩,Z1003,(R u1 Z1644 1),Z2469⟩,⟨⟨(R u27 Z490 27),Z3914,(R u27 Z490 27),(R u27 Z490 27)⟩,Z1170,(R Z1874 u5 5),Z2663⟩,⟨⟨(R u70 Z668 70),Z3998,(R u70 Z668 70),(R u70 Z668 70)⟩,(R u27 Z1383 27),Z2042,Z2790⟩,⟨⟨Z863,Z4097,Z863,Z863⟩,Z1512,Z2306,(R (R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61) u185 185)⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z3496,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,Z1045,Z1720,(R u57 Z2497 57)⟩,⟨⟨Z556,Z3934,Z556,Z556⟩,Z1204,Z1905,(R Z2694 u115 115)⟩,⟨⟨(R u71 Z717 71),Z4019,(R u71 Z717 71),(R u71 Z717 71)⟩,Z1416,(R u57 Z2081 57),(R u63 (R u51 Z2811 51) 63)⟩,⟨⟨Z895,Z4128,Z895,Z895⟩,Z1532,Z2337,(R (R (R Z3183 u58 58) u61 61) u190 190)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),(R (R Z3205 u122 122) u125 125),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u51 Z902 51),Z4135,(R u51 Z902 51),(R u51 Z902 51)⟩,(R u63 Z1538 63),Z2343⟩,⟨⟨(R u71 Z309 71),Z3524,(R u71 Z309 71),(R u71 Z309 71)⟩,Z1057,Z1742,(R u57 Z2506 57)⟩,⟨⟨Z567,Z3942,Z567,Z567⟩,Z1214,(R u6 Z1918 6),Z2700⟩,⟨⟨(R u71 Z727 71),Z4025,(R u71 Z727 71),(R u71 Z727 71)⟩,Z1421,(R u42 Z2124 42),(R u63 Z2821 63)⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),(R Z3311 u127 127),(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z956,Z4162,Z956,Z956⟩,(R (R Z1609 u64 64) u160 160),Z2382⟩,⟨⟨(R u1 Z373 1),Z3668,(R u1 Z373 1),(R u1 Z373 1)⟩,(R u70 Z1095 70),(R Z1796 u115 115),(R (R Z2589 u113 113) u122 122)⟩,⟨⟨(R Z602 u5 5),Z3962,(R Z602 u5 5),(R Z602 u5 5)⟩,(R (R Z1291 u58 58) u154 154),(R u7 Z1962 7),Z2754⟩,⟨⟨Z778,Z4046,Z778,Z778⟩,(R Z1478 u125 125),(R u44 (R u42 Z2225 42) 44),Z2887⟩⟩,⟨⟨⟨Z163,Z3372,Z163,Z163⟩,Z990,Z1628,Z2421⟩,⟨⟨Z450,Z3901,Z450,Z450⟩,(R u71 Z1146 71),(R Z1847 u108 108),(R u51 Z2652 51)⟩,⟨⟨(R u6 Z642 6),Z3982,(R u6 Z642 6),(R u6 Z642 6)⟩,(R (R (R u27 Z1346 27) u59 59) u155 155),Z2011,Z2776⟩,⟨⟨(R u65 Z821 65),Z4082,(R u65 Z821 65),(R u65 Z821 65)⟩,Z1496,(R u44 Z2241 44),Z2904⟩⟩,⟨⟨⟨(R u70 Z274 70),Z3443,(R u70 Z274 70),(R u70 Z274 70)⟩,Z1022,(R u1 Z1659 1),Z2477⟩,⟨⟨Z507,Z3921,Z507,Z507⟩,Z1184,Z1881,Z2673⟩,⟨⟨(R u70 Z677 70),Z4005,(R u70 Z677 70),(R u70 Z677 70)⟩,Z1388,Z2051,Z2796⟩,⟨⟨Z873,Z4104,Z873,Z873⟩,Z1518,(R (R Z2325 u105 105) u125 125),(R (R (R (R Z3074 u58 58) u59 59) u64 64) u188 188)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z3209 u122 122) u125 125),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u51 Z911 51),Z4140,(R u51 Z911 51),(R u51 Z911 51)⟩,(R u63 Z1549 63),Z2357⟩,⟨⟨(R u71 Z313 71),Z3548,(R u71 Z313 71),(R u71 Z313 71)⟩,(R u6 Z1067 6),Z1746,Z2553⟩,⟨⟨(R Z576 u108 108),Z3946,(R Z576 u108 108),(R Z576 u108 108)⟩,(R u57 Z1225 57),(R u70 Z1935 70),(R (R Z2722 u61 61) u181 181)⟩,⟨⟨Z735,Z4030,Z735,Z735⟩,Z1428,(R (R (R u42 Z2142 42) u58 58) u170 170),Z2836⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),(R Z3315 u127 127),(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,(R Z972 u148 148),Z1614,(R u63 Z2392 63)⟩,⟨⟨(R u1 Z386 1),Z3696,(R u1 Z386 1),(R u1 Z386 1)⟩,(R u70 Z1102 70),(R u44 Z1804 44),(R u51 Z2598 51)⟩,⟨⟨Z613,Z3966,Z613,Z613⟩,(R (R Z1295 u58 58) u154 154),(R u7 Z1976 7),Z2758⟩,⟨⟨Z787,Z4053,Z787,Z787⟩,Z1482,(R u44 Z2229 44),Z2891⟩⟩,⟨⟨⟨Z190,Z3378,Z190,Z190⟩,Z995,Z1634,Z2435⟩,⟨⟨(R Z472 u106 106),Z3905,(R Z472 u106 106),(R Z472 u106 106)⟩,(R u71 Z1153 71),(R Z1851 u108 108),(R u51 Z2656 51)⟩,⟨⟨(R u6 Z650 6),Z3989,(R u6 Z650 6),(R u6 Z650 6)⟩,(R u27 Z1376 27),Z2025,Z2782⟩,⟨⟨Z845,Z4087,Z845,Z845⟩,Z1502,Z2276,Z2908⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3470,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,Z1032,(R u65 Z1679 65),(R Z2484 u108 108)⟩,⟨⟨(R Z525 u91 91),Z3925,(R Z525 u91 91),(R Z525 u91 91)⟩,Z1191,Z1889,Z2687⟩,⟨⟨(R u7 Z688 7),Z4009,(R u7 Z688 7),(R u7 Z688 7)⟩,Z1392,Z2061,Z2802⟩,⟨⟨Z880,Z4109,Z880,Z880⟩,Z1523,Z2329,Z3096⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3303,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z945 u91 91),Z4145,(R Z945 u91 91),(R Z945 u91 91)⟩,Z1562,Z2365⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3613,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,(R u6 Z1074 6),(R u51 Z1760 51),(R (R Z2565 u58 58) u178 178)⟩,⟨⟨Z580,Z3952,Z580,Z580⟩,(R u57 (R u27 Z1232 27) 57),(R u70 Z1944 70),Z2736⟩,⟨⟨Z758,Z4036,Z758,Z758⟩,(R (R Z1453 u61 61) u157 157),Z2181,(R (R Z2858 u115 115) u127 127)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3320,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R Z977 u148 148),Z1619,(R u63 Z2399 63)⟩,⟨⟨(R u65 Z405 65),Z3810,(R u65 Z405 65),(R u65 Z405 65)⟩,(R u7 Z1113 7),Z1829,(R (R (R u51 Z2618 51) u59 59) u179 179)⟩,⟨⟨Z622,Z3972,Z622,Z622⟩,(R (R Z1318 u89 89) u122 122),(R u71 Z1994 71),Z2762⟩,⟨⟨(R u1 Z795 1),Z4058,(R u1 Z795 1),(R u1 Z795 1)⟩,Z1486,(R u44 Z2233 44),Z2896⟩⟩,⟨⟨⟨(R u6 Z259 6),Z3385,(R u6 Z259 6),(R u6 Z259 6)⟩,Z1000,Z1638,Z2463⟩,⟨⟨(R u27 Z480 27),Z3911,(R u27 Z480 27),(R u27 Z480 27)⟩,Z1163,Z1864,Z2660⟩,⟨⟨(R u70 Z661 70),Z3995,(R u70 Z661 70),(R u70 Z661 70)⟩,(R u27 Z1380 27),Z2038,Z2786⟩,⟨⟨Z856,Z4093,Z856,Z856⟩,Z1509,(R (R Z2299 u61 61) u173 173),(R u57 Z2926 57)⟩⟩,⟨⟨⟨(R u7 Z292 7),Z3489,(R u7 Z292 7),(R u7 Z292 7)⟩,Z1039,(R u42 Z1707 42),(R u57 (R u51 Z2490 51) 57)⟩,⟨⟨(R u44 Z534 44),Z3931,(R u44 Z534 44),(R u44 Z534 44)⟩,Z1198,(R Z1900 u69 69),Z2691⟩,⟨⟨(R u7 Z700 7),Z4015,(R u7 Z700 7),(R u7 Z700 7)⟩,Z1413,(R u57 (R u42 Z2072 42) 57),Z2806⟩,⟨⟨Z889,Z4124,Z889,Z889⟩,Z1529,(R u42 Z2334 42),(R (R (R (R Z3179 u58 58) u61 61) u64 64) u190 190)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3307,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z951,Z4151,Z951,Z951⟩,(R (R Z1585 u91 91) u127 127),(R Z2377 u106 106)⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3651,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,(R u70 Z1086 70),Z1774,Z2580⟩,⟨⟨Z592,Z3956,Z592,Z592⟩,Z1277,(R u70 Z1950 70),(R Z2750 u125 125)⟩,⟨⟨Z771,Z4041,Z771,Z771⟩,Z1462,(R u123 Z2215 123),(R (R Z2881 u64 64) u184 184)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3327,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z986,Z1624,Z2412⟩,⟨⟨(R u42 Z437 42),Z3854,(R u42 Z437 42),(R u42 Z437 42)⟩,(R Z1132 u151 151),Z1838,(R u51 Z2648 51)⟩,⟨⟨Z633,Z3976,Z633,Z633⟩,(R u27 Z1324 27),(R u71 Z2002 71),Z2767⟩,⟨⟨(R u1 Z806 1),Z4077,(R u1 Z806 1),(R u1 Z806 1)⟩,Z1491,(R u44 (R u42 Z2237 42) 44),Z2900⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3424,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,Z1004,(R u1 Z1647 1),Z2470⟩,⟨⟨(R u27 Z493 27),Z3915,(R u27 Z493 27),(R u27 Z493 27)⟩,Z1172,(R Z1875 u5 5),Z2664⟩,⟨⟨(R u70 Z670 70),Z3999,(R u70 Z670 70),(R u70 Z670 70)⟩,(R u27 Z1384 27),Z2043,Z2791⟩,⟨⟨Z866,Z4098,Z866,Z866⟩,Z1513,Z2311,(R u123 (R u121 Z3028 121) 123)⟩⟩,⟨⟨⟨(R u71 Z301 71),Z3517,(R u71 Z301 71),(R u71 Z301 71)⟩,Z1048,Z1722,(R u57 (R u51 Z2499 51) 57)⟩,⟨⟨Z559,Z3935,Z559,Z559⟩,Z1207,(R u6 Z1909 6),(R Z2695 u115 115)⟩,⟨⟨(R u71 Z720 71),Z4020,(R u71 Z720 71),(R u71 Z720 71)⟩,Z1417,(R u57 Z2083 57),(R u51 Z2812 51)⟩,⟨⟨Z896,Z4129,Z896,Z896⟩,Z1533,Z2339,Z3198⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),(R (R Z3206 u122 122) u125 125),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u27 Z903 27),Z4136,(R u27 Z903 27),(R u27 Z903 27)⟩,(R u27 Z1539 27),Z2345⟩,⟨⟨(R u71 Z310 71),Z3525,(R u71 Z310 71),(R u71 Z310 71)⟩,(R u6 Z1060 6),(R Z1743 u106 106),Z2541⟩,⟨⟨Z570,Z3943,Z570,Z570⟩,Z1215,(R u6 Z1923 6),Z2706⟩,⟨⟨(R u71 Z729 71),Z4027,(R u71 Z729 71),(R u71 Z729 71)⟩,(R Z1422 u91 91),(R u44 (R u42 Z2130 42) 44),(R u63 (R u51 Z2823 51) 63)⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),(R Z3312 u127 127),(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z962,Z4163,Z962,Z962⟩,(R (R Z1610 u64 64) u160 160),(R u63 Z2385 63)⟩,⟨⟨(R u1 Z376 1),Z3670,(R u1 Z376 1),(R u1 Z376 1)⟩,(R u70 Z1097 70),(R Z1797 u115 115),(R Z2590 u113 113)⟩,⟨⟨Z609,Z3963,Z609,Z609⟩,(R (R Z1292 u58 58) u154 154),(R u7 Z1965 7),Z2755⟩,⟨⟨Z781,Z4049,Z781,Z781⟩,(R (R Z1479 u89 89) u125 125),(R u44 (R u42 Z2226 42) 44),Z2888⟩⟩,⟨⟨⟨Z187,Z3373,Z187,Z187⟩,Z992,Z1629,(R Z2432 u127 127)⟩,⟨⟨Z453,Z3902,Z453,Z453⟩,(R u71 Z1148 71),Z1848,(R u51 Z2653 51)⟩,⟨⟨(R u6 Z644 6),Z3983,(R u6 Z644 6),(R u6 Z644 6)⟩,(R (R (R u27 Z1347 27) u59 59) u155 155),Z2017,Z2779⟩,⟨⟨(R u65 Z824 65),Z4083,(R u65 Z824 65),(R u65 Z824 65)⟩,Z1497,(R u44 Z2242 44),Z2905⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3445,(R u70 Z277 70),(R u70 Z277 70)⟩,(R Z1025 u5 5),(R Z1661 u161 161),Z2481⟩,⟨⟨(R Z521 u91 91),Z3922,(R Z521 u91 91),(R Z521 u91 91)⟩,Z1186,Z1883,Z2684⟩,⟨⟨(R u70 Z679 70),Z4006,(R u70 Z679 70),(R u70 Z679 70)⟩,Z1389,Z2054,Z2797⟩,⟨⟨Z875,Z4105,Z875,Z875⟩,Z1519,(R Z2326 u125 125),(R u123 Z3083 123)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z3210 u122 122),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u51 (R u27 Z913 27) 51),Z4142,(R u51 (R u27 Z913 27) 51),(R u51 (R u27 Z913 27) 51)⟩,(R u63 Z1550 63),Z2358⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3550,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,(R u6 Z1069 6),(R u51 Z1749 51),Z2554⟩,⟨⟨(R Z577 u108 108),Z3947,(R Z577 u108 108),(R Z577 u108 108)⟩,(R u57 Z1226 57),(R u70 Z1938 70),(R (R Z2724 u61 61) u181 181)⟩,⟨⟨Z739,Z4032,Z739,Z739⟩,Z1434,Z2170,(R (R Z2853 u115 115) u127 127)⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3317,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,(R Z974 u148 148),Z1616,(R u63 Z2394 63)⟩,⟨⟨(R Z391 u137 137),Z3729,(R Z391 u137 137),(R Z391 u137 137)⟩,(R u70 Z1103 70),(R u44 Z1807 44),(R u51 Z2610 51)⟩,⟨⟨Z616,Z3969,Z616,Z616⟩,Z1309,(R u71 Z1988 71),Z2759⟩,⟨⟨Z789,Z4054,Z789,Z789⟩,Z1483,(R u44 Z2230 44),Z2892⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3380,(R u6 Z255 6),(R u6 Z255 6)⟩,Z996,Z1635,(R u44 Z2446 44)⟩,⟨⟨(R Z473 u106 106),Z3906,(R Z473 u106 106),(R Z473 u106 106)⟩,(R u71 Z1155 71),Z1852,(R u51 Z2657 51)⟩,⟨⟨(R u6 Z651 6),Z3990,(R u6 Z651 6),(R u6 Z651 6)⟩,(R u27 Z1377 27),Z2028,Z2783⟩,⟨⟨Z847,Z4088,Z847,Z847⟩,Z1505,Z2281,Z2909⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3472,(R u7 Z285 7),(R u7 Z285 7)⟩,Z1034,(R (R Z1687 u105 105) u113 113),Z2485⟩,⟨⟨(R Z526 u91 91),Z3926,(R Z526 u91 91),(R Z526 u91 91)⟩,Z1193,Z1890,Z2688⟩,⟨⟨(R u7 Z691 7),Z4010,(R u7 Z691 7),(R u7 Z691 7)⟩,Z1393,Z2063,Z2803⟩,⟨⟨Z882,Z4110,Z882,Z882⟩,Z1525,(R u42 Z2330 42),(R (R Z3104 u108 108) u122 122)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3304,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R (R Z948 u91 91) u115 115),Z4148,(R (R Z948 u91 91) u115 115),(R (R Z948 u91 91) u115 115)⟩,Z1563,Z2369⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3635,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,(R u6 Z1076 6),(R u51 Z1763 51),(R (R Z2566 u58 58) u178 178)⟩,⟨⟨Z583,Z3953,Z583,Z583⟩,(R u57 Z1234 57),(R u70 Z1946 70),Z2742⟩,⟨⟨Z760,Z4038,Z760,Z760⟩,(R (R Z1454 u61 61) u157 157),(R (R Z2196 u59 59) u171 171),Z2859⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3321,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z978,Z1620,(R u63 Z2401 63)⟩,⟨⟨(R (R Z417 u89 89) u105 105),Z3816,(R (R Z417 u89 89) u105 105),(R (R Z417 u89 89) u105 105)⟩,(R u7 Z1116 7),Z1831,(R (R (R u51 Z2619 51) u59 59) u179 179)⟩,⟨⟨Z625,Z3973,Z625,Z625⟩,(R (R Z1319 u89 89) u122 122),(R u71 Z1997 71),Z2764⟩,⟨⟨(R u1 Z798 1),Z4059,(R u1 Z798 1),(R u1 Z798 1)⟩,Z1487,(R u44 (R u42 Z2234 42) 44),Z2897⟩⟩,⟨⟨⟨(R u6 Z261 6),Z3386,(R u6 Z261 6),(R u6 Z261 6)⟩,Z1001,Z1639,Z2464⟩,⟨⟨(R u27 Z484 27),Z3912,(R u27 Z484 27),(R u27 Z484 27)⟩,Z1164,Z1866,Z2661⟩,⟨⟨(R u70 Z664 70),Z3996,(R u70 Z664 70),(R u70 Z664 70)⟩,(R u27 Z1381 27),Z2039,Z2787⟩,⟨⟨Z858,Z4094,Z858,Z858⟩,Z1510,(R (R Z2301 u61 61) u173 173),(R u57 Z2927 57)⟩⟩,⟨⟨⟨(R u7 Z295 7),Z3491,(R u7 Z295 7),(R u7 Z295 7)⟩,Z1041,(R u42 Z1710 42),(R u57 Z2493 57)⟩,⟨⟨(R u44 Z540 44),Z3932,(R u44 Z540 44),(R u44 Z540 44)⟩,Z1200,(R Z1901 u69 69),Z2692⟩,⟨⟨(R u7 Z701 7),Z4016,(R u7 Z701 7),(R u7 Z701 7)⟩,Z1414,(R u57 (R u42 Z2074 42) 57),(R u51 Z2807 51)⟩,⟨⟨Z892,Z4125,Z892,Z892⟩,Z1530,(R u42 Z2335 42),(R (R (R (R Z3180 u58 58) u61 61) u64 64) u190 190)⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3308,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z952,Z4158,Z952,Z952⟩,(R (R Z1586 u91 91) u127 127),(R Z2378 u106 106)⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3661,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,(R u70 Z1089 70),Z1777,Z2583⟩,⟨⟨Z596,Z3959,Z596,Z596⟩,Z1280,(R u70 Z1951 70),(R (R Z2751 u113 113) u125 125)⟩,⟨⟨Z772,Z4043,Z772,Z772⟩,Z1468,(R u123 Z2216 123),(R (R Z2883 u64 64) u184 184)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3328,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z987,Z1625,Z2413⟩,⟨⟨(R u42 Z440 42),Z3866,(R u42 Z440 42),(R u42 Z440 42)⟩,(R u71 Z1139 71),Z1841,(R u51 Z2649 51)⟩,⟨⟨(R u6 Z635 6),Z3979,(R u6 Z635 6),(R u6 Z635 6)⟩,(R u27 Z1336 27),(R u71 Z2003 71),Z2768⟩,⟨⟨(R u1 Z808 1),Z4078,(R u1 Z808 1),(R u1 Z808 1)⟩,Z1492,(R u44 (R u42 Z2238 42) 44),Z2901⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3425,(R u70 Z271 70),(R u70 Z271 70)⟩,Z1013,(R u1 Z1653 1),Z2471⟩,⟨⟨Z496,Z3916,Z496,Z496⟩,Z1176,(R Z1876 u5 5),Z2665⟩,⟨⟨(R u70 Z673 70),Z4000,(R u70 Z673 70),(R u70 Z673 70)⟩,(R u27 Z1385 27),Z2045,Z2792⟩,⟨⟨Z868,Z4099,Z868,Z868⟩,Z1514,Z2317,(R (R u123 (R (R Z3050 u91 91) u115 115) 123) u127 127)⟩⟩,⟨⟨⟨(R u71 Z302 71),Z3519,(R u71 Z302 71),(R u71 Z302 71)⟩,(R Z1051 u69 69),Z1725,(R u57 (R u51 Z2502 51) 57)⟩,⟨⟨Z561,Z3936,Z561,Z561⟩,Z1210,(R u6 Z1912 6),(R Z2696 u115 115)⟩,⟨⟨(R u71 Z721 71),Z4022,(R u71 Z721 71),(R u71 Z721 71)⟩,Z1418,(R u44 (R u42 Z2118 42) 44),(R u51 Z2813 51)⟩,⟨⟨Z897,Z4130,Z897,Z897⟩,Z1534,(R u42 Z2340 42),Z3199⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2466228 ok2466228)
