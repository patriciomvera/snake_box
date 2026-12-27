import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1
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
private def s2176902 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 98967321215016) (lf 286725) (lf 286725)) (lf 11879686309) (lf 13893198023) (lf 8389369917)) (node (node (lf 139273) (lf 14227865684) (lf 139273) (lf 139273)) (lf 66524816023593) (lf 68725987057755) (lf 3522857)) (node (lf 828750302635262088) (lf 9298023808193998979228) (lf 1071984270166769830) (lf 3408249)) (node (lf 55528894308389) (lf 15369609413) (lf 9298240007368016167116) (lf 14228185172))) (node (node (node (lf 303109) (lf 102266661453876) (lf 303109) (lf 303109)) (lf 8781505959783715651750) (lf 1745091) (lf 17114800369)) (node (node (lf 1237139) (lf 139652339056726) (lf 1237139) (lf 1237139)) (lf 136901614280857) (lf 1826911) (lf 3277119)) (node (lf 1946378261) (lf 140200686117051) (lf 128108608659625) (lf 3473791)) (node (lf 1368103) (lf 127008023044291) (lf 132507192090855) (lf 16912449543))) (node (node (node (lf 9739988966106397196292) (lf 119858981978166) (lf 9739988966106397196292) (lf 9739988966106397196292)) (lf 103916265447573) (lf 1540282755446259734) (lf 3350935)) (node (node (lf 7822122132367603810436) (lf 126459138850916) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 104466155389082) (lf 1144036915261587614) (lf 3391829)) (node (lf 4228112407) (lf 35738221944865) (lf 9150666052579048063144) (lf 14630469637)) (node (lf 127005875364007) (lf 120410416455883) (lf 8855513644349823500462) (lf 14227767313))) (node (node (node (lf 918828892453732484) (lf 131953878499386) (lf 918828892453732484) (lf 918828892453732484)) (lf 35737953558581) (lf 6376104027) (lf 3211535)) (node (node (lf 118208171532435) (lf 138554572243056) (lf 118208171532435) (lf 118208171532435)) (lf 103916399665325) (lf 130307497435301) (lf 3539301)) (node (lf 53330676293657) (lf 5033746499) (lf 62129722662957) (lf 1187847)) (node (lf 8560118009301034107016) (lf 15906480331) (lf 8892402629997261095088) (lf 16644186232)))) (node (node (node (node (lf 1335429) (lf 116559507521576) (lf 1335429) (lf 1335429)) (lf 8707709976289488486564) (lf 16040714439) (lf 16980353213)) (node (node (lf 1187977) (lf 131955623329876) (lf 1187977) (lf 1187977)) (lf 101717107974313) (lf 68725987057741) (lf 3473717)) (node (lf 10404224882845128286226) (lf 35738356244511) (lf 66527500755045) (lf 3506553)) (node (lf 99517413499043) (lf 1630279) (lf 9298240007367613317292) (lf 14630838362))) (node (node (node (lf 1351813) (lf 119858847760436) (lf 1351813) (lf 1351813)) (lf 62126769446957) (lf 1761427) (lf 16980517057)) (node (node (lf 46732801155093) (lf 128657491050586) (lf 46732801155093) (lf 46732801155093)) (lf 136901614182553) (lf 69825498701911) (lf 3440961)) (node (lf 10805813403) (lf 140200551866551) (lf 16712016103) (lf 1089553)) (node (lf 56628003266595) (lf 13356277897) (lf 140203907735783) (lf 10200743953))) (node (node (node (lf 368657) (lf 131953610063926) (lf 368657) (lf 368657)) (lf 103366241058964) (lf 122060220711062) (lf 3514795)) (node (node (lf 47832447000599) (lf 138553766936676) (lf 47832447000599) (lf 47832447000599)) (lf 68723570860085) (lf 53332555735073) (lf 3359067)) (node (lf 12819112095) (lf 11806208975238511067168) (lf 130307900137643) (lf 15301640197)) (node (lf 8486322024707362447494) (lf 129206509461699) (lf 62129856716849) (lf 14630469649))) (node (node (node (lf 9961593105864873607174) (lf 116561118134336) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 35737953558569) (lf 12765570287955624935450) (lf 3358995)) (node (node (lf 7895918115861830975622) (lf 139654889193596) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 139100906021021) (lf 129757741613220) (lf 3457383)) (node (lf 864779649745617040) (lf 13624729795) (lf 132507057873101) (lf 10201653272)) (node (lf 102816082649251) (lf 14832738501) (lf 16712007864) (lf 17046839422)))) (node (node (node (node (lf 1597575) (lf 125355600674856) (lf 1597575) (lf 1597575)) (lf 12819243183) (lf 62128917192783) (lf 17114718431)) (node (node (lf 1204243) (lf 119861129461846) (lf 1204243) (lf 1204243)) (lf 101717107875993) (lf 139103053766813) (lf 3408183)) (node (lf 102815008776339) (lf 69823350956087) (lf 66527500754985) (lf 3391869)) (node (lf 125905692598437) (lf 12027664488512300269574) (lf 69826572574823) (lf 15301927012))) (node (node (node (lf 188423) (lf 131953475846196) (lf 188423) (lf 188423)) (lf 132504104607913) (lf 1744981) (lf 139654890127552)) (node (node (lf 99516071190675) (lf 139652607492186) (lf 99516071190675) (lf 99516071190675)) (lf 105016045559979) (lf 140202699612375) (lf 3178821)) (node (lf 10805813397) (lf 140200551833759) (lf 16175145189) (lf 12080685108)) (node (lf 100616656707747) (lf 127557309087940) (lf 131407411994831) (lf 12080021521))) (node (node (node (lf 1417361) (lf 105565599039546) (lf 1417361) (lf 1417361)) (lf 1396149973103861782) (lf 8120967255) (lf 3211529)) (node (node (lf 84023517438318590189256710) (lf 136354877866086) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 68723839311917) (lf 59930162274341) (lf 3490145)) (node (lf 14966579355) (lf 12953575601) (lf 129758144315562) (lf 15704563818)) (node (lf 89464347826477860678582308) (lf 1053955576194228418) (lf 111225344864161882050265136) (lf 15301640209))) (node (node (node (lf 1302663) (lf 126456722931776) (lf 1302663) (lf 1302663)) (lf 66524279136281) (lf 121510733373595) (lf 3162395)) (node (lf 2214797335) (lf 139101174472877) (lf 13208364209916567142438) (lf 3375473)) (node (lf 11476967587) (lf 55530505150531) (lf 130307900350637) (lf 12080701492)) (node (lf 837765199746654370) (lf 1695823) (lf 1024059) (lf 105563317338136)))) (node (node (node (node (lf 873787397950718084) (lf 136350717116456) (lf 873787397950718084) (lf 873787397950718084)) (lf 16040452267) (lf 16174948557) (lf 140203706269886)) (node (node (lf 10134659219) (lf 128657222615126) (lf 10134659219) (lf 10134659219)) (lf 106115288703129) (lf 995415378645057692) (lf 3522871)) (node (lf 981871590655615122) (lf 96114251527134608856825886) (lf 66528037642281) (lf 3539325)) (node (lf 8412490009117514285188) (lf 14430101703) (lf 69826438324327) (lf 16107044871))) (node (node (node (lf 1237127) (lf 102266795671606) (lf 1237127) (lf 1237127)) (lf 1387141674337476644) (lf 14832803989) (lf 3187075)) (node (node (lf 117108525703317) (lf 16107044960) (lf 117108525703317) (lf 117108525703317)) (lf 104466222637226) (lf 140202699579599) (lf 3227975)) (node (lf 14832607389) (lf 9371806279240076607646) (lf 16712081641) (lf 14227767301)) (node (lf 127005875314855) (lf 127557309087880) (lf 140203773452495) (lf 12482723857))) (node (node (node (lf 1679493) (lf 12483035194) (lf 1679493) (lf 1679493)) (lf 104465954168982) (lf 6510256153) (lf 3244301)) (node (node (lf 100615985504407) (lf 136355146301546) (lf 100615985504407) (lf 100615985504407)) (lf 106115557187765) (lf 13134568226422339960868) (lf 3391845)) (node (lf 8191210140627843104918) (lf 12953460897) (lf 68727060930667) (lf 16912449541)) (node (lf 101716168335525) (lf 100344827939109294114947140) (lf 132507192107217) (lf 15704662122))) (node (node (node (lf 1695903) (lf 138551351017536) (lf 1695903) (lf 1695903)) (lf 31339638497305) (lf 14698504347) (lf 3375401)) (node (lf 6789122479188201341064) (lf 7084401006900703232156) (lf 131407143297191) (lf 3482023)) (node (lf 55528088969251) (lf 13758931139) (lf 132507057823949) (lf 12483354682)) (node (lf 7315365933) (lf 14027448523) (lf 876635) (lf 10201333784))))) (node (node (node (node (node (lf 286739) (lf 100066832859176) (lf 286739) (lf 286739)) (lf 12684992677) (lf 14966972619) (lf 1711436585126035516)) (node (node (lf 270353) (lf 125358553464916) (lf 270353) (lf 270353)) (lf 66524816023577) (lf 53332555816989) (lf 3375413)) (node (lf 1269787) (lf 1564735) (lf 130857387475110) (lf 3424633)) (node (lf 55528894341157) (lf 15369674949) (lf 9298240007368016167084) (lf 14362001415))) (node (node (node (lf 565253) (lf 105565196386356) (lf 565253) (lf 565253)) (lf 1450033) (lf 1745043) (lf 17114800321)) (node (node (lf 1269907) (lf 14630518874) (lf 1269907) (lf 1269907)) (lf 106115288604825) (lf 53332690034767) (lf 3350935)) (node (lf 4093911069) (lf 140200686117023) (lf 136905372803303) (lf 3539327)) (node (lf 30239724216359) (lf 127008023109831) (lf 140203907735787) (lf 16912539772))) (node (node (node (lf 11342651529) (lf 12214599734) (lf 11342651529) (lf 11342651529)) (lf 103366442524836) (lf 14967038103) (lf 3416479)) (node (node (lf 7822230218758660702340) (lf 128658162139236) (lf 7822230218758660702340) (lf 7822230218758660702340)) (lf 1548349) (lf 53332689952801) (lf 3490133)) (node (lf 86441664369572614550798358) (lf 11806208975238779568176) (lf 1925227) (lf 14630821978)) (node (lf 6715398561535624495238) (lf 129206509478091) (lf 9372026984762365821102) (lf 14228267092))) (node (node (node (lf 253969) (lf 136351925076026) (lf 253969) (lf 253969)) (lf 31339772813353) (lf 6241869899) (lf 3244303)) (node (node (lf 118209782145171) (lf 139654083887216) (lf 118209782145171) (lf 118209782145171)) (lf 103916399665309) (lf 129757943210180) (lf 3359079)) (node (lf 106113677910169) (lf 13356277955) (lf 68726792429613) (lf 1105937)) (node (lf 102815948431523) (lf 14027432133) (lf 2039929) (lf 16912449553)))) (node (node (node (node (lf 1597573) (lf 117659019165736) (lf 1597573) (lf 1597573)) (lf 7449485359) (lf 16040845519) (lf 139104060407996)) (node (node (lf 1319057) (lf 136353669906516) (lf 1319057) (lf 1319057)) (lf 101717107974297) (lf 68725987057693) (lf 3506485)) (node (lf 102815008792731) (lf 69823350956091) (lf 57731273498665) (lf 3539321)) (node (lf 125905692565667) (lf 56630151012419) (lf 1957999) (lf 786439))) (node (node (node (lf 1613957) (lf 12080382004) (lf 1613957) (lf 1613957)) (lf 62126769446953) (lf 1794243) (lf 16712081601)) (node (node (lf 46732801187861) (lf 131956025983066) (lf 46732801187861) (lf 46732801187861)) (lf 7084382990303170461848) (lf 69825498701903) (lf 3473729)) (node (lf 10537361557) (lf 140200551866543) (lf 136904835915945) (lf 1187973)) (node (lf 56628540137507) (lf 14027382921) (lf 132507192058063) (lf 10201735192))) (node (node (node (lf 630801) (lf 136351656640566) (lf 630801) (lf 630801)) (lf 846777897163456660) (lf 6510272597) (lf 3547567)) (node (node (lf 30238650327059) (lf 139653278580836) (lf 30238650327059) (lf 30238650327059)) (lf 35738221977645) (lf 6510223393) (lf 3391835)) (node (lf 14966595743) (lf 11806208974138999439392) (lf 130857723322570) (lf 15301910628)) (node (lf 8486322024707295297670) (lf 129207314800843) (lf 62129722499121) (lf 14630920282))) (node (node (node (lf 1302673) (lf 117660629778496) (lf 1302673) (lf 1302673)) (lf 35737953558553) (lf 122610379350171) (lf 3391763)) (node (lf 7896026202252887867526) (lf 106115557138605) (lf 1892455) (lf 3539303)) (node (lf 864779649611399312) (lf 1630403) (lf 132507057873069) (lf 11274616839)) (node (lf 129204361715875) (lf 15906480325) (lf 1040509) (lf 92369177608216)))) (node (node (node (node (lf 1335443) (lf 126455112319016) (lf 1335443) (lf 1335443)) (lf 16040468655) (lf 62128917192781) (lf 17114718399)) (node (node (lf 1543675923) (lf 14362083414) (lf 1543675923) (lf 1543675923)) (lf 136901614297257) (lf 139103053717709) (lf 3424567)) (node (lf 120409073901723) (lf 69823350956079) (lf 66528037642341) (lf 3416479)) (node (lf 125906229469349) (lf 13893165251) (lf 62129856897103) (lf 15435874311))) (node (node (node (lf 319495) (lf 136351522422836) (lf 319495) (lf 319495)) (lf 8855301943827497320592) (lf 5704818709) (lf 139654621692096)) (node (node (lf 99516339626131) (lf 15301640288) (lf 99516339626131) (lf 99516339626131)) (lf 105016045559963) (lf 122610245099679) (lf 3227973)) (node (lf 12684894365) (lf 7084410014100092207262) (lf 16712016101) (lf 12214902838)) (node (lf 127004935774371) (lf 114362498449544) (lf 131407411994799) (lf 12080783412))) (node (node (node (lf 1679505) (lf 116560715481146) (lf 1679505) (lf 1679505)) (lf 1396146674501730326) (lf 6510272537) (lf 3227913)) (node (node (lf 87421443301523) (lf 138553901154406) (lf 87421443301523) (lf 87421443301523)) (lf 68723839311901) (lf 1603340847951945796) (lf 3514795)) (node (lf 12819095703) (lf 12953559225) (lf 130857655943338) (lf 16107217008)) (node (lf 89464347826474012186542088) (lf 1679437) (lf 13577312605488242360368) (lf 15302008932))) (node (node (node (lf 1433735) (lf 128655746220096) (lf 1433735) (lf 1433735)) (lf 35737953542185) (lf 14967070923) (lf 3440925)) (node (lf 88520954929301) (lf 139101174472861) (lf 1612345848116068390) (lf 3408241)) (node (lf 11476983971) (lf 55531042021443) (lf 139104127639757) (lf 12214255623)) (node (lf 1053937981860438178) (lf 5436465223) (lf 1040491) (lf 116558433779736)))) (node (node (node (node (lf 1089541) (lf 138549740404776) (lf 1089541) (lf 1089541)) (lf 12819226791) (lf 1080978823360118928) (lf 17114833145)) (node (node (lf 10403094675) (lf 131955757547606) (lf 10403094675) (lf 10403094675)) (lf 136902151184565) (lf 1135028616763703452) (lf 3178813)) (node (lf 981886983818403986) (lf 106115691405495) (lf 132506789404901) (lf 3359103)) (node (lf 8412526037914533249156) (lf 15503843527) (lf 69826438291535) (lf 16107233392))) (node (node (node (lf 1368199) (lf 105565330604086) (lf 1368199) (lf 1368199)) (lf 1387141674337476628) (lf 121510330671253) (lf 3195139)) (node (node (lf 117110136316053) (lf 16643981408) (lf 117110136316053) (lf 117110136316053)) (lf 104466222637210) (lf 140202699579551) (lf 3440973)) (node (lf 8117414157133615939732) (lf 1581121) (lf 136905372803241) (lf 14228168788)) (node (lf 100617059360931) (lf 127557309071496) (lf 140203773452463) (lf 12483436602))) (node (node (node (lf 1417373) (lf 125356808634426) (lf 1417373) (lf 1417373)) (lf 101167352037526) (lf 8120868889) (lf 3293453)) (node (node (lf 118208171548823) (lf 138554169589866) (lf 118208171548823) (lf 118208171548823)) (lf 106115557187757) (lf 130307766132933) (lf 3424613)) (node (lf 1318945) (lf 7121298999747529801888) (lf 68726792478821) (lf 16912523388)) (node (lf 6789194545579406164104) (lf 14027432139) (lf 16175194321) (lf 16107044881))) (node (node (node (lf 1695919) (lf 139650862661696) (lf 1695919) (lf 1695919)) (lf 66524279119913) (lf 999920078253801626) (lf 3408169)) (node (lf 720660063086346376) (lf 9298023808194401697964) (lf 130857454854342) (lf 3539313)) (node (lf 55528894275619) (lf 14295802051) (lf 132507057823917) (lf 12885426183)) (node (lf 11611234469) (lf 14027448519) (lf 876603) (lf 136349643374616))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 102265856147496) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 15906218149) (lf 16040714443) (lf 16980484317)) (node (node (lf 401425) (lf 126458065109076) (lf 401425) (lf 401425)) (lf 66524279021593) (lf 68725718605909) (lf 3391797)) (node (lf 50029725442067) (lf 35738356244535) (lf 1908841) (lf 3449251)) (node (lf 99517145063587) (lf 125908377247941) (lf 8855504637150434525356) (lf 14362402902))) (node (node (node (lf 1122437) (lf 116560312827956) (lf 1122437) (lf 1122437)) (lf 62126769446959) (lf 1794263) (lf 16980582641)) (node (node (lf 1220629) (lf 125358956118106) (lf 1220629) (lf 1220629)) (lf 136902151184553) (lf 69825498701915) (lf 3375425)) (node (lf 4093878293) (lf 105015911309487) (lf 16175145191) (lf 1089543)) (node (lf 56628003282983) (lf 8486466157489704943750) (lf 132507192090831) (lf 17046683655))) (node (node (node (lf 6198790635083801870468) (lf 125356540198966) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 103366442524820) (lf 14430036119) (lf 3449251)) (node (node (lf 7822230220957683957892) (lf 131956697071716) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 35738222026805) (lf 6510321745) (lf 3473751)) (node (lf 10805829787) (lf 11806208975238779568160) (lf 131407546245323) (lf 786437)) (node (lf 8486285992611741450374) (lf 129206375243971) (lf 9372026984762097385646) (lf 14362001425))) (node (node (node (lf 385041) (lf 138550948364346) (lf 385041) (lf 385041)) (lf 31339772813337) (lf 6241869851) (lf 3260687)) (node (node (lf 118209782210711) (lf 138555109113976) (lf 118209782210711) (lf 118209782210711)) (lf 139100906021045) (lf 129757943210148) (lf 3408231)) (node (lf 106113677893785) (lf 13624713411) (lf 132507057873125) (lf 1187975)) (node (lf 129204227498147) (lf 14832771277) (lf 206716307046456) (lf 16912621692)))) (node (node (node (node (lf 1204359) (lf 119858042454056) (lf 1204359) (lf 1204359)) (lf 7449468967) (lf 8781650092566125297862) (lf 2089087)) (node (node (lf 1450129) (lf 138552693194836) (lf 1450129) (lf 1450129)) (lf 136901614297269) (lf 139103053766869) (lf 3522869)) (node (lf 102814874558611) (lf 35738356211759) (lf 66528037642343) (lf 3187075)) (node (lf 125906229436579) (lf 56630687883331) (lf 62129856929895) (lf 1106016))) (node (node (node (lf 1105927) (lf 126455917625396) (lf 1105927) (lf 1105927)) (lf 106114751783081) (lf 1794195) (lf 139654890193136)) (node (node (lf 83418980732527781374738436) (lf 136354072559706) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 9150449853405299277976) (lf 69825364418591) (lf 3522881)) (node (lf 12684861595) (lf 140200551866527) (lf 15638257833) (lf 10201636888)) (node (lf 56628540203047) (lf 15637995657) (lf 132507192058031) (lf 11274616849))) (node (node (node (lf 9887797121271134814212) (lf 138550679928886) (lf 9887797121271134814212) (lf 9887797121271134814212)) (lf 1499191) (lf 8120885333) (lf 3383707)) (node (node (lf 47832446984211) (lf 128658296356966) (lf 47832446984211) (lf 47832446984211)) (lf 35738221977629) (lf 12986944728738600452128) (lf 3318163)) (node (lf 10671579287) (lf 12953575613) (lf 130857723322538) (lf 15435874309)) (node (lf 1384489) (lf 129207314768067) (lf 13577312605488510992464) (lf 786449))) (node (node (node (lf 1433745) (lf 119859653066816) (lf 1433745) (lf 1433745)) (lf 66524816023607) (lf 14832853195) (lf 3227925)) (node (lf 7896026205551422750854) (lf 106115557138589) (lf 1612349146718330950) (lf 3285391)) (node (lf 2617548835) (lf 1663171) (lf 139104127639781) (lf 11275395112)) (node (lf 129205167055019) (lf 15906611405) (lf 1024107) (lf 98966247473176)))) (node (node (node (node (lf 1597587) (lf 128654135607336) (lf 1597587) (lf 1597587)) (lf 11745452199) (lf 14027448525) (lf 17114587327)) (node (node (lf 1812111379) (lf 125358687682646) (lf 1812111379) (lf 1812111379)) (lf 136901614297241) (lf 139103053717661) (lf 3473719)) (node (lf 120409073868947) (lf 69823350956063) (lf 62129454227497) (lf 3441021)) (node (lf 125906229502117) (lf 14430036163) (lf 62129856897071) (lf 15436144742))) (node (node (node (lf 581639) (lf 138550545711156) (lf 581639) (lf 581639)) (lf 8855301943827497287824) (lf 1531274456545656852) (lf 138555110064320)) (node (node (lf 117110136283283) (lf 15435874400) (lf 117110136283283) (lf 117110136283283)) (lf 103916399583387) (lf 140202699612367) (lf 3342661)) (node (lf 12684861589) (lf 9371810785588751483038) (lf 136904835899561) (lf 12483338298)) (node (lf 100617059377319) (lf 1044949476048404616) (lf 140203773485263) (lf 12214255633))) (node (node (node (lf 1286277) (lf 117660227125306) (lf 1286277) (lf 1286277)) (lf 105015642742935) (lf 8120885273) (lf 3178765)) (node (node (lf 100615582834835) (lf 139653412798566) (lf 100615582834835) (lf 100615582834835)) (lf 95509714830349899919622172) (lf 1603340847951945764) (lf 3539297)) (node (lf 14966579351) (lf 12953559201) (lf 1941613) (lf 16643981317)) (node (lf 89464347826477860678582280) (lf 6241755205) (lf 13577312604388730732592) (lf 15435874321))) (node (node (node (lf 1695879) (lf 131954281152576) (lf 1695879) (lf 1695879)) (lf 35737953542169) (lf 14967070875) (lf 3490077)) (node (lf 101715094462613) (lf 139100905971885) (lf 13208364209916567142438) (lf 3441009)) (node (lf 93469629776035) (lf 55531042086981) (lf 139104127639725) (lf 12214919222)) (node (lf 3288703013) (lf 7449731143) (lf 1040475) (lf 117657945423896)))) (node (node (node (node (lf 73733) (lf 139649252048936) (lf 73733) (lf 73733)) (lf 16040452263) (lf 1761493) (lf 17114833137)) (node (node (lf 1220755) (lf 136353804124246) (lf 1220755) (lf 1220755)) (lf 101716973658265) (lf 1135028616763637916) (lf 3195197)) (node (lf 981886983952621714) (lf 106115691405487) (lf 136904835916005) (lf 3383707)) (node (lf 8412526040113556504708) (lf 15503909063) (lf 69826438291503) (lf 16643981319))) (node (node (node (lf 1630343) (lf 116560447045686) (lf 1630343) (lf 1630343)) (lf 1387139475112755220) (lf 120960574849172) (lf 3219847)) (node (node (lf 117110136348821) (lf 16912449632) (lf 117110136348821) (lf 117110136348821)) (lf 855787295844155546) (lf 1004422578034032798) (lf 3359055)) (node (lf 1302559) (lf 35738356260913) (lf 16175145129) (lf 14362001413)) (node (lf 127005338427555) (lf 50032947060803) (lf 9372026984762366017742) (lf 12885426193))) (node (node (node (lf 1679517) (lf 126456320278586) (lf 1679517) (lf 1679517)) (lf 104465886920854) (lf 8120967193) (lf 3326221)) (node (node (lf 118209782161559) (lf 139653681234026) (lf 118209782161559) (lf 118209782161559)) (lf 106115557187741) (lf 130307766132901) (lf 3457381)) (node (lf 53330676293663) (lf 1597507) (lf 68727060930661) (lf 17046683653)) (node (lf 8560118005452542083208) (lf 13758980293) (lf 16175177961) (lf 16107315312))) (node (node (node (lf 927837191354318982) (lf 117661971955796) (lf 927837191354318982) (lf 927837191354318982)) (lf 66524279119897) (lf 1810525) (lf 3424553)) (node (lf 828746454143238280) (lf 9298023808194401697948) (lf 130857454854310) (lf 3252619)) (node (lf 29140078370853) (lf 15369543875) (lf 139104127590605) (lf 12886007872)) (node (lf 12684992683) (lf 14966989007) (lf 745531) (lf 138548666662936))))) (node (node (node (node (node (lf 1204357) (lf 105564391079976) (lf 1204357) (lf 1204357)) (lf 15906349229) (lf 14966972615) (lf 16980484285)) (node (node (lf 663569) (lf 128657088397396) (lf 663569) (lf 663569)) (lf 106115288719541) (lf 68725987057749) (lf 3424565)) (node (lf 50029859659795) (lf 35738356244527) (lf 62129454243941) (lf 3473785)) (node (lf 125905424130211) (lf 8412670172895966150788) (lf 9298240007368015970476) (lf 14630469639))) (node (node (node (lf 1220741) (lf 117659824472116) (lf 1220741) (lf 1220741)) (lf 35737416605737) (lf 1761475) (lf 16980582593)) (node (node (lf 46732801122323) (lf 126458467762266) (lf 46732801122323) (lf 46732801122323)) (lf 136902151184537) (lf 53332690034719) (lf 3408193)) (node (lf 85837127663781805736280084) (lf 105015911309471) (lf 132506789404841) (lf 1106053)) (node (lf 56628540153895) (lf 15637995717) (lf 132507192090799) (lf 17046757502))) (node (node (node (lf 237585) (lf 128655075131446) (lf 237585) (lf 237585)) (lf 101167217803412) (lf 122609976533143) (lf 3482023)) (node (node (lf 1237015) (lf 136354743648356) (lf 1237015) (lf 1237015)) (lf 68723839311931) (lf 6510321697) (lf 3490135)) (node (lf 10805829783) (lf 11806208975238779502624) (lf 131407546245291) (lf 1089632)) (node (lf 8486322021408760414342) (lf 129207314784459) (lf 1974385) (lf 14362484822))) (node (node (node (lf 647185) (lf 139650460008506) (lf 647185) (lf 647185)) (lf 66524279136309) (lf 6376087579) (lf 3326223)) (node (node (lf 6715326495144419672198) (lf 139654620758136) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 139100906021037) (lf 127558718357668) (lf 3424615)) (node (lf 864779649745649808) (lf 1614019) (lf 139104396091627) (lf 10200743943)) (node (lf 129205167038635) (lf 15906513101) (lf 16712016057) (lf 17046683665)))) (node (node (node (node (lf 1335431) (lf 11275075624) (lf 1335431) (lf 1335431)) (lf 7449600047) (lf 1712209) (lf 1720444884026638398)) (node (node (lf 1712273) (lf 139652204838996) (lf 1712273) (lf 1712273)) (lf 136902151184567) (lf 139103053766861) (lf 3359031)) (node (lf 120409073885339) (lf 35738356211743) (lf 62129454243881) (lf 3219847)) (node (lf 99517413531813) (lf 56630687948871) (lf 69826572574827) (lf 15301640199))) (node (node (node (lf 73735) (lf 128654940913716) (lf 73735) (lf 73735)) (lf 106114751766697) (lf 981902380739608722) (lf 139654890193088)) (node (node (lf 86321931657363) (lf 138553095848026) (lf 86321931657363) (lf 86321931657363)) (lf 1531963) (lf 122610245099727) (lf 3547567)) (node (lf 14832345243) (lf 140200551833775) (lf 136905372803301) (lf 11275378728)) (node (lf 96218610196643) (lf 15637979273) (lf 140203773485287) (lf 11275477032))) (node (node (node (lf 1286289) (lf 139650191573046) (lf 1286289) (lf 1286289)) (lf 1396149973103861798) (lf 5839167513) (lf 3178761)) (node (node (lf 47832447049751) (lf 131956831289446) (lf 47832447049751) (lf 47832447049751)) (lf 68723839311925) (lf 1876069) (lf 3408225)) (node (lf 12819095707) (lf 12953575609) (lf 1071986469458493610) (lf 15436128358)) (node (lf 89462576903014139050622984) (lf 981897982156300482) (lf 13577312605488510992432) (lf 1187936))) (node (node (node (lf 1695889) (lf 12885688384) (lf 1695889) (lf 1695889)) (lf 66524279136297) (lf 14832853147) (lf 3227927)) (node (lf 1253401) (lf 139101174472885) (lf 1612349146718330918) (lf 3342703)) (node (lf 11208532131) (lf 1613893) (lf 130307900350669) (lf 12080021511)) (node (lf 129205167022243) (lf 8707854109071898132676) (lf 1024091) (lf 100065759117336)))) (node (node (node (node (lf 1597603) (lf 131952670539816) (lf 1597603) (lf 1597603)) (lf 12819226795) (lf 16174948559) (lf 140203773386943)) (node (node (lf 1234000593027235859) (lf 126458199326806) (lf 1234000593027235859) (lf 1234000593027235859)) (lf 106115288703145) (lf 1135028616763703500) (lf 3506487)) (node (lf 837756402579759250) (lf 69823216705591) (lf 66527500738601) (lf 3473789)) (node (lf 6641602578041397330052) (lf 15503777987) (lf 69826572574799) (lf 15704580202))) (node (node (node (lf 1122439) (lf 139650057355316) (lf 1122439) (lf 1122439)) (lf 1482805) (lf 14832804037) (lf 3162371)) (node (node (lf 99516339658901) (lf 15704342624) (lf 99516339658901) (lf 99516339658901)) (lf 105015911211163) (lf 140202699612319) (lf 3211591)) (node (lf 14832345237) (lf 9371810785588483047582) (lf 15638241449) (lf 12885991488)) (node (lf 127005338443943) (lf 127556637982856) (lf 140203773485231) (lf 12215001142))) (node (node (node (lf 1417349) (lf 119859250413626) (lf 1417349) (lf 1417349)) (lf 104465954168998) (lf 8120967253) (lf 3195149)) (node (node (lf 118207768879251) (lf 131957099724906) (lf 118207768879251) (lf 118207768879251)) (lf 95509714816837451367415836) (lf 1603338648727093284) (lf 3375461)) (node (lf 14966841503) (lf 12953526433) (lf 62129722712165) (lf 16644087928)) (node (lf 89464347826477860678565896) (lf 7315628109) (lf 16175194349) (lf 15436226662))) (node (node (node (lf 1433759) (lf 136352327729216) (lf 1433759) (lf 1433759)) (lf 66524816023605) (lf 122610245001371) (lf 3490079)) (node (lf 101715094462601) (lf 139100905971869) (lf 1612349146650951718) (lf 3457393)) (node (lf 1351717) (lf 11953868503918561476612) (lf 139104396091621) (lf 12482723847)) (node (lf 4094042157) (lf 100949364644900102929465414) (lf 1040443) (lf 119856968712216)))) (node (node (node (node (lf 172037) (lf 100067638165556) (lf 172037) (lf 172037)) (lf 16040583343) (lf 1794261) (lf 17114833089)) (node (node (lf 10403111059) (lf 138552827412566) (lf 10403111059) (lf 10403111059)) (lf 136901614280873) (lf 1135028616360984732) (lf 3309885)) (node (lf 1286173) (lf 106115691405471) (lf 15638257893) (lf 3441023)) (node (lf 8412526040113757855876) (lf 127007486173379) (lf 110621361574202983892762670) (lf 16644104312))) (node (node (node (lf 1122313) (lf 117659958689846) (lf 1122313) (lf 1122313)) (lf 11363464596172608667668) (lf 1761367) (lf 3227907)) (node (node (lf 6641530511650192507012) (lf 17046683744) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 103366643761306) (lf 1144036915530023070) (lf 3375445)) (node (lf 2080595991) (lf 35738356162593) (lf 16712016041) (lf 14362386518)) (node (lf 127005875298467) (lf 50033081278531) (lf 9372026984762366017710) (lf 12886089792))) (node (node (node (lf 1679533) (lf 128655343566906) (lf 1679533) (lf 1679533)) (lf 1515577) (lf 1794139) (lf 3162383)) (node (node (lf 100615985488019) (lf 136355548954736) (lf 100615985488019) (lf 100615985488019)) (lf 139101174472891) (lf 128108474179749) (lf 3506533)) (node (lf 53330676293661) (lf 4765294659) (lf 62129722662989) (lf 17046741118)) (node (lf 8560118009301034123400) (lf 14832738507) (lf 16175177937) (lf 16643981329))) (node (node (node (lf 1187857) (lf 119860995244116) (lf 1187857) (lf 1187857)) (lf 35737953443865) (lf 53332555817045) (lf 3457321)) (node (lf 828750302635278472) (lf 9298023808194401632412) (lf 127558852591782) (lf 3375481)) (node (lf 55528357437477) (lf 14295867589) (lf 139104127590573) (lf 14227767303)) (node (lf 15906218155) (lf 16040730831) (lf 2072701) (lf 139648178307096))))))
set_option maxRecDepth 524288 in
private def p2176902 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xd1232ac277058a08e231cc655009918de31c8636931702a411d42fd86ca0f741c342fb85fa016c17d49898372077a178c2f305e1261e1f383e309c526162d68983837a13f24c0c3e9070d25fe273874a923b124448e497d85de0912376c39b09f51a16376868492f706bc0ee49798362096a4bbc1bf04b525d60d0824e92e7097c2f446ed8e2619ea350c2a10bd114ee29d86308ccb199437686a08d3b1c3c34e466785b2090a320c0690c82199a4b8c28d0bd125be2bc80608d03192c340467d8e0a19f24b6c15704360cd24b5c29312d314fc2f444ab8956183a4b3c38309c5243e487868692cb164427649638b22141c2774961863609624afc1b909f925761ce84fa92b7086c03e495992ae1a9a34dc69b05a9255e38986848db31c4c36c4703924619e2347c68f0e3a1a92322c6450e0519c63868670929714fc4a5495585ca0aea4a9c707014613ba33fc28d04b1191e323867e92a315fc03047118e261c4248cc321123125064a0867e929f162c27e468d8c961a32178c2f100c12536389868504791b0e144825a8c93192436146c18e261b024a5c29f0bd125261ae86888e371c7438d4947923e1bfa4a0c6f90e0d24fe1c183ba926f0e7427f46b98dfa1ae21b3c3670d0924d6146825a925f0e7429484fe85930b2411c491f8e3a1b8a36ec4090db9242e2dd840900f923ee0f785528e8b06cc29584fe8dbb087c03e464d8b1a22d2321c1d10c7b1b8c38e86788a93107c212891e8143028445b85f3117e17b445e861b0bf224ac45143d3884a23aa1e4c6d906cf1c4c380416d8d2a028e37c86e88143028c45e80a1129222fc1e4891f03de1e343a3890a8143028c45e80a10792079c3e7874702da0f7c24a806082db028c45e83c9014215240f7878d0e8e182c49b84230031028e1e481ef0f1a1d1c1b340a1879207b40f787cf0f1a1d1c050890b127e228c2fa85ef117e22f431e854b0aaa246c2b68567116622e405182bb065a0ca4190807d108621bc0b68019084617bc45e85f5123e22fa1aec6470db905b608f889306ba10841b5888106061f343c587450c2a186c20688bb081e144c13688fb0dfe1c04381864d0c86191434786d90dea094412784d309aa1754066816d06ea08a449740a38e8e1e341e481ef127e242c051801912820f4a31ec7470f1a0f240f7893f114617bc45e85f5117e242c05087cf126a0cb430d82bb014600641e9c42111d502861e481ef0f1a1d1c05088bd06cf17bc4a340a1929222fc1e482b1058607bc0f387cf0e8e0ba416f82e5127a018443783d310561f3c3c6854b0b1624d42d185af027a22e445a87470f1a242c44987cd0f161d1430d88bb11f6143413b86ff0e02193432186e30d0a13bc2768239047606841c7838d02da0d9c00c80910142001412e863b108618f40d6891086cf05dc3e6878b0e8a10841b3888109d202ac05388b3125b00140c1892c92930f240f7878d0e8e17d44a3c8a3127f10b42158018923b123c03043c987920afc3c687cf123a22fc49f89350aa615341e48747127a22f42f788a3079601f44a1c32b058124fe48e88bf07920cb4160493d85d2246a49bc7cf0e8e0f341e288a30bde22f417482e700c124761e487cf0e8e17ac45e891d057e17ac45e82e9126d24762a8891b05d20afa1e4c7cf0f1a1d1c1e4812d123a044c4998935117e17ac49b88bd12361542499c54d0aa6081c1f08060923b0f2409687cf0e8e228c48e85ef12650f2605187cf0f1a1d1c1e48113021e0ae449e854d0aa6246c1e588bd00fa17ac49f43c9928622ec3a3878d114617d42f788bf117a0f2400c82b9060624f419483210a9a210c43785550ace15b413688b91166144c48086ff0e021934321868f0db2093c49d84d48793251c15c893d0792154a4a3c8a30bea22fc4a2c32d0571250e3a3878d0f9e0ae40a7893d0a9a154c1f083c90032250408783cb00c201f4102821b02e9250645185f50bde22fc30d88bc87931f3c3c683cd0792228c03e85f5127f0cac45f493d829e1f3c3c68747043e01f42da8405117e15442f585f5117a228c087891a923b228c2f788bd0bea22fc2a887cf0f1a1d1c161812d05be0b9c172886f00c220ac1e28939022200642a6858b0b4616bc45c88b5123a09dc28685e50dfe1c0432686430dc61a142778239127706840bb81749273028c08c49378f9e1d1c2f585f5117a228c17383c700c124d62db85b500f919863308657809a18f432b4933923622f2498c58d09dd18de31b8004925f0014496c04d0c6e1c3432a492b884a24a620f88ea924f093c492c6ff12471c7434749218a26135248fc61b11d5247630d88ba923715d42b9806092330b6415d4917897223aa48ac1ab035a244e00280690c761c3c33049118cc201a2487c6450e2924361b2854a9217109c2148018921306cc27f49078a1a1792482c39d120706e427f49018a26179247dc78d0e8e10fc47d88eb0842108c00c85e50a261464459880f030e23fe28288fd8706139a47dc78d0e8e097c140828304ee203c3fc882b11d6108421180bb0032061412348f98176091a47bc277107523d641d88f38502200a478c8ef107609dc40f48ef84ce09b441148ed91da231c468850711bd23b647688c10a1a2312476c5090a26233a475c8eb11da21f4228888091db115c226889291d7222c44e844b1175) (ReplayFast.packedGroup 6 0x91a527c07500e21302526c5f10bd6219a4b2c37f07651e9e4b287a68c9b193445b4a318a2a146446348458ab2157446142c9908a0b2440f496592ca224c22a87f8938b17bc2f8885692cb114422e87f4922b1c942288764913b1a8c24087248f23004c3c847a79176227422987fa8f4720ac413845110651e7e02e81168f3700f401d85028f2f152c3c085888ef305c43bc47958a321792164c18105911e4605a878d848e091410181988f1309cc0c082388f0b0c1413483428f03152c0ff85528efb058413f834a8ef307ec0cb4775860a09a40d3824f0ee31a3c1a1476d84d2069c0ea845300391c36285870c8ed3141c4b240198ea600623b2c73f0ee91d8e39d87708eb71cdc3b647438e661da2395c75b0ec91c963a387628e3b1d5c38e47138ebe1c4a37ec7510df91b4e39886d28d971cb436546c98e9e1b22363c74b0d8d1af639786bc8d771cd435d46a38e861a8a03ec72b00f919de39586768ceb1ca433a4037804a00da016c72500591c9e0148a30808b0094022401d810200bc00e407d8e4e01f2008c01100f9003e007807c801b003403e40198f3600623bac78500311dc63c080188edb1df400c47698eea00623b2c7a300311d8e3c680188e3b1e7c00c47138f4e006237ec79700311b4e3b880188d971da400c46c98f2a0062363c79100311af63b680188d771de400c46a38f12006233bc765003119d63b1801880e701cc00c407180e2006201ec03d003100ee01d8018806f00dc00c402d805a006203ac075003100e601c8018809b1a8c02640058dfa0012337c6fd0cdd19b637e866c8ca71bf432940978e26025a339c7130d950fde38e83f68cb31c7432c466b8e3a1b220a1c6d30285049e36981268cd31b4c36343f78d7a0fda1ecc6bb07b1050e33b8142824f19d4093465d8ce6049a04bc66b012d19663348096809b1974026463f8cb20132002c63f00090c662c88318921700cc48a43918a1627121bbc03d1215034601880d0815b007c0564041806a0e42011c02306ed007600e8040949714cc2f44a3183f628c24d2c52b134926060158980874b00f41d2441b811e106a05fc027017d030e01380c28183009c06040c5804e031211ac08d046905a60458168808b00dc022416b811605aa36ec03d0db9039e01c80e681d300e407440eb807203aa0e4c03b0391070e01d81c281db00e40764233811a08ca0cfc029033d059e0458166838f00ec0e341cb8076072a0e2c03b03890e1e0158386833b00a40ce4199805206620cdc0290335065e0148196940f0f7450342fd80560bf2524c16104ea0d12523c139093e291602f830087470e8c2814a438796152a520c5f3110d28fe1e585b10a9528f62f5888c8e0b010c08046878e0a1a1a51dc2a5145515ae2b4856b00c1197e0f382b880d3197c0344a3983fe07ca107c20f041a093a366c1710571196e02686cd0cb528de2aa84e8946b120443f463b8c760012359c6fd0d6528ce0f682b8946305c40ce40f9808603e2517c173057128b602180fe945714dc2f44a298a7e23aa513c58b0c31199629685e8835706ac27743198b2616540348665063128960f782b89447109408c49cd86fa138a207c36f0712103c1d946e3939a1b8a510c4531101287e3f9845d110128761c084e292df0b0415c812d1265160e2aa85d48af715ec4b745818b02017c2c14a1b8372095a50cc515134d285e0df825c942b017402d85848df30e6c27f46e989ea1ba437c8695049d24e615c82bf064e24e21b3c3670471284e24a849300c10be602e805f05f125b614a80dd142603fc1d6896c942704c40b3814904b125b6224825904b618544b64a11848e090c09a80c0941f09a4506c305049d282e0c384e492b700ec4ad470d830228244e243d188f60db41e8465f8e1a197a504c9490471281e1b283d0940b0c8431a4a0386520972500c53906f527fe11585d493db141c26949d793ae1abe35789ed091a27f63e7844b0f851b6e38286da93f717a429c863093f3279c3e946af8f8e10944f646998d5e1a624fbc7ab01ba1eda4fac45d0f9d27ce151835a93db013c029849913b627b44e7437b811e02243b2806f07720eec1bd83a493e31bdc35549ed93da1f2c30d85f50fd127be29485e893db013c029849c93d71eac4e587b293d3147427e49e78a6624fa4f2c5910fb9274e20e89d28def1be437b49e38a62259a4f0c55709a9277e0098017085d198e331806893bb146c27146d18da61b424edc41d0f8d276622b87c293af014c027849f13ab107c24e49d388a21f1a4e5c08b01120a844e549d188a21f3a4e7c7cf08a21f8249fc08f011224fa4e6c71d0de1272e05d8100939317a41478630938f022c04480dd052a03fa4e2c18109a9270e22b87e093831f5c4dfc08f01120e7429483b8937b0a844ddc4590f5526e6054823c936f069c27746938e0a1a4a4dac71f0dcf1c1437349b3814a10d24d8c7c7135f112c3e749ad8116022412f828301fe1eaa4d5c22b03a926a6035804f1271269e11585ce934b023404482931311268e31087dc934310b408b43c9879213524cfc61b0fc126760df85028d5b06fc27f464b8c961ab24cdc28d048526660468089052607824cbc30504a126562aa860a9327069c27949918c4a1f72387c6250fc918ee387863a8cc31984034498f82ba0c3c1a4498d858a)) (q (ReplayFast.packedGroup 6 0x2c6e22b871c920f241c38e4443804e009422180fa92ff25fc58d841d164d2c6e30d875692ff006c02a8167046e015c0058009000e1cac180897f00361d1c34f872d004e00940058009000e2c7407d80c716361c74597c457165310743b14b1b80361cdc167869f0e5a1ccc130800b0012001c15486bd04a21a4c31086a9150600624bfc01b0e6e1ccc02b800b0012001c18183050d760ae44bf8618962f08542a64aeb85761aea554c21f066d250e0f689429523098418780cf04a127561668a90931b0984182898c92ff086403e85b503e51d4631087528d3f1d1c003800b00121a7c3b2841d16351ca600d87370e660c4458b469f88a61d1a32dc55d0c05006e0058009000e006c3ab8b351665016602a805913aa2baa16ac73f08961d1a00dcb31004e00a400d873105b2092200dcb310e662ca43af800b0012001c4bf801b0bd61caa0fcc02b00521414273401b8016002400386bd00361d2c0fc874b0ada17cc3a841f9805600a4274401b855e17ac0c0851704ce17943808957163e08f411c8125000e0024005872b06761ca400d81f905aa1a7c32d855f155122760058009000e1d1c597889c92ff25fc59acb290bd61d7a4bfc00b0012001c395897f14472cd4365497f8e66099c0058009000e18a400c8a2312fe1792511c2a3004e009407e86ff12462cc416f873304ce015400380c704a20c0c15d814d144603b259ac45d0e8d2cce313872a96632ca43af85f70e692cbe0058009000e121c20f8762965b1c7414c8b2b88ba1b2a594c00b0012001c59487650c3e1cac21285ef0d4528de51b874a92ff141401580290a2625fa594c00b0012001c311871d087e002c004800712292c9e592873a92a7069c13789530f29165e19082df057112ae2cb84aa81e303c41a241238692048c1a14b2588ae1d1a107c225041e173a591c1ed0a9903c60ad80c7004e009407880fb0e592c86188824e963f145c0c083c98792179258ec055004e009408080fd01b6059a58dc4590e752a66013802515312b7e0c0851504562b7c3548342828f040407e814702cd2c661db8ab907752c5e30d875e962b112c39d4563829e0cca0a5c14b02cd0b462b182d10c052c4e2b8856f00c12c4605d824487f70dac1fd83a492270e341c78912961f0bd417b8060961b0d8c1d24b0b857607f416043198a0e0e4438681a70dae0b3c48f892309de094c127814106312c261638a7494730aec15f821714712c1e0c984e4960b060456f4b038a2a163c2698b0194321b643794aff86520ae257ec0a10bfa216257dc5f115f3028442c4af78f9e003c0068724925b05ec4964af5851a095a579c2990ccd2bc628b85e495df003c008803895db168427e4aeb804e00ac21e49dd870a2772574c51310212b9e2ae85d493c314540c089e095cb06040e94ae3810e02142e949518afa2542570c20d03021f4256fc6db09a92b760348adb8c9e0072545c3750abe2a2a56cc27b04e621da56ac5230bd11d763ae85f7106d2ade2258826931709fc0b083488f0b15b428f8ab70a991dd628f89668ebb0abc52685f7117e23a456a881d0c4e21ec31288e3045609cc16287e70eba1dd446581810f12145434489570dee191c35381d70efa0d2c0af84cb0baa00742af85610ca618fa3bac81d0c4e21ec31288e304560b143c28adb111e2074313887b0c4a238c1158273058a262c3ff844b15b222843548a4b0d260a544278305049e1dd40d0892f11a91e164ab86a70f092b6e20f8a7295b320743c2c78514951b5632586d495ab17dc45f88e715aa115c4474ad7883a2282068c09301a12b562fb88e70bee22fc20e8aa295a714cc272498b84f2262a487c90f04752b4622c87c0959f14e42f44acd883a1f12209c08708252b2e28e85e8959303f407f813102cd2b1e14a85e8958b0a9c4f74ac38896227a560c52912b92afe14a89ee8d6f1adc0204abd87062aee1dd84e3076e0f9c55cc3fb083519b62b284e2815b19b40564ab78ef2139255ac41f115d265616189949567114444f40bf8256026c05f4ab18a22069c49385e4955f147c4ae4aad8ada182a555c56d09d12aa63148752954f05841a24aa58f660034008800f0da52a8e22888a0946b121c51a4aa1883a224254fc50b09ad2a7600786bc9537003c38e4a7794ee02b254cc0dd01f91496292895c952f05cc0f84a9590f60c14427420d810202140eb420b841608340e849c78f6e1eac4e387c6952716444384a91815608ea547c011001a00ea546c5650a37146c2724a8b83021362544c39d0a4a168427d47d58faa1e4c3304a878a72238a3c2c77d0f0a1ffc14a884e950b139c2718205032d2a0e11583429503037412c4a7f82fa08e253ec22b0ef929ee28e84fa94f302e421e4a778cda18fa3e5c7cb0022003400786a294eb08ac3ba4a738bee17f44584a71913216bc44b4a6f94de0a0413b880094df201c13d882294db29b4137827b103d29b6400826710051e26162878894d717dc2fa885694d312e425d801094cf0ff420383b892df07bc4b74413882610443304a65817a0bb41224a6382a20462530c57b00c2297e1c284e894bb086410e817494b706f42814a5980f6100c2a9878103e1295e2f885ed10bd29562f785ed11510c5e18583171075294e26986c6908b211446b855b1189264e40e88d51326213a528c029004e) (ReplayFast.packedGroup 6 0x19da292c7cf0bca142422887d70a4a1f1a54cc7b70f9e023c0448a990fc209b4577871f0c8a1794282850908a21f5c1dc839d0f8d2bbe3db831115d701b403587cf00de2a9e30785f509521f2c21287c6953329fc3ee870f8bd61c3a4edc9db0f8529fe2e3833b0c1a18cc53f8a990f560aa44a5804e953329fc3e18a8f88b21f3a53fc7cf0a7e17a415487ab08a6276a027c08b0112013c08080ff01320312532c2a113dd1d46112875094c30cdc0b982c094a3063412449038a42240a4fbc22b069526b613689ad050627dc3e34a4f848e02643974a3789920d2a511c115057d284e22b87ce93b324fc4ec4a11945e070a4c6c10101fe0264076497f87722c341dd496f874a0da42a542f385e61b0a4a8c2e5057100ae12d802b04b124f60f785508ddf091c12181350ddd24ce12182e185c20b8c030492f848e090c27284e7026a0fac377c20700c1190632086ee925b0a7c1508044923b10b4215874292370fb409c8060920f06dc27e489d8f6e003c00680110e8520c643c8865141a2132416c4fd09f60e5c0df803c8f3702d405e81188d971eac0078011001a1b2a3afc261049d1d5e12b825b02a603a21fdc3bb07f60eda3a9c801105a207c418882314ea20823a8c2290cc1001e0038b0e8e9f001c577474b800e25423a3c00716251cfe0038a8e8e77001c5304737800e25ba039c00700e51cd60038a4e80e3001c0384039800e00e203ac00700e900ee003803a807b001c01e4733800e1e6a398c007142515ee003857a8ad7001c2b5472f800e2842178c00705e11cb6003891c80c3001c0304729800e24ca361c00712351aee003893c8d4704e409782bc8633098c18c454f87ba0f3a256c55d09a903c6256862705de03c430587250e3a091421c854e8d3f07ec0f840f18c3e1c4c02c80f08a9f115c3b144ad8e4a189c5964367825e0462119c26706ce1792078c5f30df90166003856d0d8e03c438e867712360bdc2b380190aea155402c875b095a2404003870b0c9615b42b380190cee246c2ba855500b21d6c392854f04661d0a2a7c007007600e4361825d04b61af4181828b0456262c36544ad84be0a0c12280b70d95016630f80588467001c078871d0ace00642b686c70cee246c2aa826d12021c0436c82f70a261c9426a8177049202dc59540f18c3603c2105c24504920a7c0cc40f1800e00ec33b891b05ee159c00c85730aea15b42aa8073006e0164119820b048603c40cc420b800e0bdc01e803700ea0a7c0cc8249017a0e1c20d83b2834b112c3b140f18a7e077a02cc71300b2189c38e40598d8e144c07880590e4903c636385130e021b6407885f70d7503c617b80f1052e0664124812b069e2552078c6c70cce05dc26a40598bca115c12f8a650ec5015e25683150c1d0096167860280370dd41b9892c8017069410584ee801305ec11e400780160024003802500ae00943a3801b00160024003845908961cb43b2829501e100960058009000e1d8c0058009000e107448a873f00b200943ab405980160024003891500b21d5a012c01b0e8e114c3968295004911de2d98b22888705340744227829a0462108c515160907e6312872a8297089c0bf81d0828f179c1dd405581ca0972013c1c5043a2c5a012c055004e00940a340598c4e0162078ca99003503262da84b50c3101f6108823280af2c9438e402b84360712014c2e50491006e02b873100361cdc399802b004e002c004800700520324181830506221aec3af824905860b94395889d01e2180c03e8a3681e3015c398800700160024399801b0e6e0324013802904921d1c161824706221d7c0a587150e32191432580f10eae0a7c15086bd0d961df4115875080fb0b0c0058009000e180c32d85ed0bde15543a986fd0d46168c30c84b7096a01f44a181ed08ee153a064c0c90297015c398825f14a1032602b873100361cdc013800b0012001c01480c90d261a64354870b029603c6013802900ae1cc4123800b0012001c2f281f90e5e0a7451140c98e66002c004800704a203c4354864508861c7402b8731004e002c00480070052091c064872d053a1af42f281f98a2e07e43a540c98e66002c00480070192116c594876488871ccc12781a104a2015c3988027001600240038029048e0a7c15086bd0d96069c064874f125e1d920a5c757048e09243a382a105862a9c36540f18e66094402b873100361cdc013802904920b0c078405780ae1cfc3a3814b0ebe002c00480070bea1a8c20f8b1485ab0b2c53f41f5859608e40fa83428297001c005800902961d8c02b873f0e8e0b54228871c85ab186c02c414b85aa015e00d869f0e5a110c06d80770e6e1ccc130823700ae01540158027004a002c0048007005203ec0ad814b02920514224838912fe1d7c30c858b0e6a263457586bb05820aec48381f30a8e0c0438385a30b5e13a439480a30d9223b4276473588861a7c39680db004a009c07d814900aa006c0a5897f0ebe186420e873b0e8e001c0058009028a01dc39b873304c208dc3548645120e1cd42f8872b0c362c6a483c05700aa002c004800705820aec0f983010b4616bc30d8019120e1b22575c01b0e6e1ccc130800b0012001c1a2898d05862baa221c4430ebe25fe0058009000e17d44bf4b1d8a4e13f24bfc4250d45110e34f872d003601540b3844312fd))) (q (q (ReplayFast.packedGroup 6 0x1f0a4b7c05112ce1f4a4a7c0510fa61f3c38787e113ce1f0c22c87ab120b0a84525472f802606343974641859e0db6130823885130db41e742418652095a045c0dd0516096a029c72f149e004c015404f80a61f0c3e789c300a21f4c02780530116063412086410f8d090602989fc81171f0c3e7808b048226f4123424180a21f4c1208a4a81171f0c3e789bd0485013e029806d00d601bc552808b04be0a243df8275009d0a264828288809f013c3d5408b8e1e1f84037806d00d62a9402987c30f9e121c22c844b0f561f1c027808b054e1c5401287be920b188c2f587e8811710fc34986870e1e1f84037806d00d62a94029808b01121eac4e3804f05520a9c3d787bf059e08ec05280fb018e094c0d389c08fb31eac3e7808b0112112c07d81010f8e271c06382a9137e094c3d781a70fad1f2e29a86f08f7702ec14e82468de30aa42f444ad86221d7a029c0530fc2274c3e742118a3e13f203fc1a1129d014e4fc805180da01ac037807f0fd212b43d582890f7618843ee805113962a94029871504220a2425687ab09030aa44b4405380de01b403584ad0f560a2402889cb154a01fc3f486230f7e186c3f287bb0901014614484ad0f56241415085e900a214fc3d74051895a1eac1448905054201fc3f4861b0fca1f3c3e184870c461efc267805100a618842c487dd0f7601b4035806f0de20d7436c87170de6196c2f68a190bde0b0c3ec858b0f96090c2a68171161d1bc6144890500fe1fa430d87e50c421f7425687ab054217a428287cf0f86121c3dd896f0de61c44378865a92df0a2403f87e90c461efc31087dd0c3612b43d582a10bd21414045808901fe133c02880530b121eec047806f1432162c29487d70b1a134c3ec836f076611144b7490580fe1fa4144861b0fca1f3c3e184870c421f7431187bf0f7612b43d5806d00d601bc552804f004a0aa438a821184221eba3ddc28900fe1fa430d87e50aba268a3d9c17103311d86172860a8e4707bc2a647218176092233bc1b104ad18d600980c48a4b0a7405d8704895b01fc3f487cf095a186c3b044ad895a0d7438b807f0fd2133c3e7805100a61f9422e87e10c421f742c4855d0a49120624080248a4b188c3df85f10f7601b4035806f090217b430187d90bde1f2c58781ef14fe184c2a644818f9e01b4035806f090e120429287c2895b12b43ee807f0fd21f3c3108760895b1f3c39187d70a0e19dc3f2855d095a134c2e389050c6a1c841b7817701de023c044841d0776179c29f87af03021ecc214872e920b1f3c03f87e90c461d8233bc07f0fd227d44cf46418852109c33b459f8c82167a3b0c45d0fc11c8e3e789f50fc226fc390c4530f8d01fe03f82888e1f1f3c046c45708a2276a03fc07f011a1efa1bdc9b50c1d02362f586270fc901fe03f808d05121f3c1bd843f08a6112c3d587c3052a27bc3eb8a0113c90dee126876085131f844e787c70f9e115c20e87c2811b023438787c2811b01fc1bd89b10a0a133c028808d05121f8439087d70a161ebc1498999161a0672390c289137e1f82144c5050a2e14243d789050fad0236282808d01121c843f085170a121ebc3eb828913111c86282897086f70dec3f089d10e410dee3e7837b06161eec03f8303049a1c8c3e1844b0ec11c8639087c69323067c0ba47618ec21f1a391c41d00fe01ac20f8423084226a433b82c102e6095c12e829501d11c3e036806b00de17d4292c41f0f950dee3e785250fae1c3c3f089910f8e12a4307871f0e461b6c373864b09da0e243e387cf011e02244d787c314021f741bd83b30a7e0dbc3d784d7045606044c589ea93231c3c3f0807f049a10fc3b0c9c70f9e107422c87c28e4301b4035806f0bea10943e5470f8f9e01b4035806f0e1d149603f87cf00da01ac03785250f5e26943f0870f8e1e1bfc38d8aa68e1f1f3c2f28451135914962928b128de31354161817704851496575871f0c8a1abc3f087230c961c8437b89d700da01ac03785250f761bc416182e5154a18941398a830fb91bc630586250aaa28643ee46af85022bc2292c07f0c1a07343ae828d13dd01fe3db870f0f5e09a429282d70fae01fc3f08af10dfe1c6c577469d8ac218e216bc2690a1605fe0d384ef0dd61a64590407f96261c3c3d7807f0a2a264203fcb130c4a1f7429287b706221f3c03f86a50e36183c25489bf0f8d01fe38787af0456149458986af0bfe1edc13483110f9e1d8403f812306920d0c0ae82c30c1615542e786f50de217dc36d86930e36135459084ab02fe06040d182d70d3a24422c7c5911321149629287d700d601b403785f50f962c4c2c5860d06760cdc4ca86250fba163c3ec8a110bee1eec58b895094232c4c387806d0c1a01ac19d83370eba1eec508854d162f07bc5874a1180da181c5088b158a5213f24cac33b0c1a1f8431987b70e1e1ebc134851716261abc036806b00de2c545528181163e26541194b158bee17cc3dd87d905ca159c30545258f6e2c4c2c5870f0f5e09a41888591034e1f7431287e1124e149254cc923049d29fe16182c7144a1eea387ca7f0fba2a6438787e0962717ac3f24b0f885a10ac33b4b0d811a02240f0816f03bd2a663e7845114fe1f7454c858b0bc60cec30687c7161a1f5c2cc87d90a7a023c04685e10ace18ba586c52709fa13ec0d983a10852) (ReplayFast.packedGroup 6 0xcb408c4271883e107413889d1113d0b7616e82db00c109c6322841d1136040c44a86670e16192c38386f70e02255c138842308421d9420f89d70b2e21ac449838502ee05bc0c3818b031a202c39888270a3208ac47f860b05860ba41a1877d06da0c0c3fa883f0582097406c811891ff15542b684dd0b9e22642c5858d09fa225a1c2c41d13ae165c43588ff070a15542b6874b13a62264174858b0b1a0afc15c8897029e0cac21bc51f08850e162748385086e277630589db85d20b9c03049d7883a108c210876503de05c40f1817311321cc432e82e90c16155430f886b11fe274c2c5858d0422225a4e9c41d0b9e08ac405853711f9270e2f988988cbb01843a58a5e8c8b1074450841f0bea2242081c41d083e224408189c684530f842c44103883a274c44f861d083a274c44f89c30cce1c1c051842308421d9444d8513020615542ab88990a9a162c2db85b514e2003c277861303420ae4160895102ea0b0c0a6882702ee0974119883e8207107444d85131386274c44f859710d6199c38386f70c8a107c44887830e7a108c4eb82b905820b0c17482e70206018453181190e62186409e858b112617342e78229044a104c1bf815f090619744ecc0a50879275e4e186670dfe248c20e842308421d94194883f0606226c13883c91276093a4e9c41d083e27462f78890939f17bc44f49cb83de17e444c49c3883a108c210876503de226420f85f91121199e138841d083e224433385050a22225c4e184fd13962254480889b0b52271a4e5c6670a0a10742888897138610844e5827108461d941c1877509ce05c40c382b90582202c09687950af6226a4e1c41d0a22225c282842308421d940b781b31016145c4e149cb883a199c28888970a0a107c44884fd09fe1b7419689c78bea22824e1c8fd11291446282841d084610843b285110a12202c44a818711f9199e2f28271883a199c41f826704e2209a333c25f083a108c21087650cce209c13d8277101621ac0d8831b04ad199e12f841d084610843b2866704b6095c3ab831b017621ac4df82811015199e12f816f0362199c405828110d509c612f826d04e221ac3fa82d91621230608c8061029e0b9c0f182b89023117c4e242f385e6204428888c085e7142428b8812809f013c179491b809e246a496c04f12591bbe02786ee9267013c499492f809e24ba003c04f000d1d2e027874a8e8f013c3a3473b809e1cea39bc04f0e6d003e027800e801b013c0064011809e00424b6c04f12d91cc602787308af7013c2bd456b809e15aa178c04f05e11cb6027872c86ef013c1bb4045809e011236ec04f0db9018602780608e53013c39446c3809e1b0a35dc04f0d750d9e15f82b9029e0d9a280c04f00da0034008800f007a14024e0c50909a526fe2108423137b091c0c280389377081412449b5809e004454d49b1809e1cc42c349af809e064c58384e707d61bba073c42901cd0b8602782e0935b14a41d8469b809e1b0c2a643f5809e0ba417382b300c21cb41e3847a867b013c0088a9c83ef0cac15c82190c31050613181a70a16060426b86d70dc2247c49186810d1a13bc279824f04a6002c0e88239047a0fd40a081f7067a0494034869a935308740e149a58456262c3fe82a10a2a0d0c16181a7048605dc0e88a990cf1268e30789b509dd0dee2c8837b12c5267e188860e932b265447489998bde22c24cac5eb0bea22ba4b7c8e10bd6238a1e4c513079107c62a8854b043207c21b4c40106d20f3a49bc52d126d038e071825c92b716ec30c4953821e0afa4a7c53d0fa924fe138881e81c30384038491381a601c23a9c75310491fa60ae84128fcb06cc0ee4753889620aa3a7cab710490b261648802858f208c41082c70ea5121602d849e87f3013c006874e875728d4440848511450ea61d483ab07dd0f6e1fc83db08351f8622c87fc86470c8c1968879058a21923eec04f001e0044006872a8fb30edc1dc83e3070d1f5e02181e08fab010c0ef47d3843a01b23e7c4590fe901b6027806c8f8f013c25d8a69001e003444e803b0072097218cc55d063116fe2ab8b028b7b013c0958060893716f403d85be892f125c02e849a8f8709cc56f401b8042006a3dbc51112a51ebe01a89128f5709ec58f474d8e9a1f5216ac27305a915e62bc89dc8e7f1454545470f88162962376c5af0a051ba610a8a968d3f05c434f4683809e003c00680110d91163e027800f001a00443ad44438dda0232047c09f08850236027800d0022003c3994089903206e4468406f809e256a036c00f0e7d0146561888c809f1f3c02887d3009e14cc04687e0809f013c02887d30f9e01b43f089e7132a26ec3e1406b8456255c035406d80a224fc3e9406b8d4e1df2027c7cf009e1f8402889d90fa5013e3db87cf0e1e01443e9804f0fca18943ee89e70f8601bc036806b129e2a94130808f0112112c22c83b90f8e1eac1c4839d14961f5c154861b0f5e1fa428781a70622163c374404f8e1e01bc036806b129e2a9402887d30f9e013c167855512de139427187c302ee0dbc2438a8f13321edc130836d0d061a2c491864908ae1f8421a80a50fb12666027855512de1f0c54787ab0f9e270c4cac0510fa61efe14a8a4a8e1f01443e9870f0fc2279c3e187bf0f9e265415389ba932b1c3c3f0805114961f4a49fca13127e)) (q (ReplayFast.packedGroup 6 0x11ec15b85508e1f2a941c182b3154a233c1588aef0e1e14cc0ab800d0022109454d4aef954a2bae158842b074e14cc216803915bf112454d4ab7885a01c2552c2b10566107c5524aa791ce17ac4724aa585fa204c5528a8f05fa00441c3805f03e12a9610f854a9547182c54ec2e705d20e040304a9b8e3a1d8c226876485670acc1c182b30a660f4a54cc5c301192a5e3b1872508961d92543c75d10cd294e03d83328567107c159485f940e0d9403a455b909e099c41b4339853a0912159c2b105fa0ce42ad82b30c2a10ac212842d0e69156e42f83390562156c3894931801a006247bc03900551c4e216842b0e5617ac38948ef8e3a11344e7455b85fa204c1b7850506522a3c44e8011001a1f743b186fd0d8e10942ad89cf14a61b5c48f844d136a14e4294853f00320cf4341879f834e24c2257c4af1096098443b44af91de23da19cc2b110be0bf440984af06720cd4215842d007200ec54344af85fa2a3c3cf84ae951f10ac2168074895f12bc008800d084a1d8c3b2844b15ed1e7e008800d0f3e0e1a545c75d10a52a1e1a7825a90bf0ac454145fb8bf617dc2f9885e8bf7219c2fd88dc94af295c43285fb11b52a0e215842d00e52116446845711791f0e446844d113d18be02e805f05fd0ac620f82b08aaf21142ab88c885630ac43e1862f09be27744fe800f0226055c23d8a0703de153428f85310b8927f610d89e583d205d24eec32b065a003a317c7c30562005c1c382fd00be24f44ee8157001e01bc0f4832b0c5e14fc43887611321155e46d855711c118be0ab800f06560c740f4806f0c5e1d840ba819f0a7a18ca4eec93d056611ec089800f065621c65418a868f870ac41d3887109be14cc3e18a07119e003c0ab88cf001e054c22488ea934729342fb8864919f087c10b854c90e30ac400b838705fa204c02e8013022e11ec4388425098123364fe888e90e3004c08b861508f51f0e3e1881382ae053c23d47c3801e01bc10b81748f6f0cc4197800e8b33062403042b1883e0ac2098c0fd01fe04c406244a18b1a1eda158c2b109be109456988ea85630ac403d8079002e004c1c382fd00ba045c2578335094211ec205854b0c4e293454344a1856201e417e8013002e0e1c02e8117094112be25a847a894312bc23d42b1883e0ac429c83d28563107c158449b853e1442206c8c90f421f8c469881b109a050441a437b834e268a158c92b0a660ac2080c101089d0ac649589dd002e0c0c1b78505070e0bf402f83e3127a0ebc1d385290a7e126c20684a115062a1c31387610c16067c16182b102ea06843e1859906f616fe2f988c286f70dec43888130b7e23322ccc8cf11ae16644d147c391c6207446589e5106e1f0c43d4a8791d217cc46d4a7194e22282541c5eb0bda237253fca21111129c645f844b111d103649e849b081929a645f8aa311cd298e30582df0c6512be25788ea94bf090c124829d0181288644d8a05889622e24eec4b513ba2814299841f002e12d417e861314bd113e531844f14421fca227c44b089e1fe2531c8930f9e21f24eec2b307822772159c47b0566182a52fc41f070e0f8c1d3840c94b30ba40304a4f9216093a2b5c54d0ad215ac4a9c2e112a528d60a9814d0581289e10d83369427053404f80ec83a7060413981d2942314242778a01928e17924fec457117d275e00789d68a4f08c429381de93cb155446582fd070e152c1f188dd0772155c54342ed80c20bac17647e5830a1f924f0c5af0c3127460d989e48fd313ec28185210385092e0c7824a8f8f1fa41a444478a4213f20e0c9e10aae2c02071c9d10972185430887c703820974071844714b5274621489d10c320e8450b8427007609724e8c32f0662184c4e8808d084e01d24fcc2cd069527d611681da8b5316a458e43a181ca24ea071c05504ba038c49d83a100710156198805493d70b3c1a249e78fa613fa4f2c52109fd0e861d0850286370c6c15d49d7801a004438949d38816055c10f800e93a306fc00785b90745273e008800d001e1d924e5c3f9065e1f4c30c49c78b6a18624acc18d048d24ee2dc85bb07f123fe1cc84488e770ca430c42ed816e0912175c2ed05d60182333c5530f021ba232fc42b085a1b221a1c34312b208e232ec2e70cbd191614985e88b2f1d5c0d8803a8af3061c273451b858614460c2824283d707ac007438583120bd41244103883a107c44881030bfa2152138c27105ea0bdc32e42718492146c21c874b0c15040e20e841f1122040c4e34227857e053c08c4103883a108c2108765083e22441c2810313960ae2081c41d020622541388227083e108c2108765070a165c03086670e02255c37f830306520c8441f886b0a2205dc0c688270c3a0db4167889e8a23248c20e842308421d9420f88911396144228dc0bd0491144615f8175025606843224385883a040c44a8271044e199c37f89230e02255c21184210eca0b0c1708827070a0c0c19482b1064220fc435836d12761d7a1c2c41d0206225413882270cce1c1c05184230842107c448838505d2273a1c2c7650af601840c581fd09ca146c0ba82c10a0a225c0d08a63144e13ba113c41d084610843b2841f00ba017c2bc873b112e05dc0b78171031a14441c28827058608cc41f832904ba089c160464584921d7c413459780b6078c1c2c2b9057e) (q (ReplayFast.packedGroup 6 0x29c218bc44b107906ee43d886b1076201c43a831709520dea02cc6270c4a10b421581bb00b215cc36186070dde09140b780b70ead2d5e22588b4969710944428b27969622d23b8c7710ebd23be477886490c317c44304ac387da162249ac535051a24d2498c00f126124d626d84dd09d210b4215818d11ed233e01c8934866b02643c641bb837624d457a8153119e0cd23dbcac311791b1e14687b70cfe2bd4593816f01b2014a028c0511179196e00686c685a7112c42c42d184d208ac35486f50e2a263c50c89ff0cb60b442ca82d308252d56459844b11292d4e0b7803a96a3098c4194b4f8e5a11b42ba8b28803702ac00d418b8afe062c2744a5380f2294a1ebc32f0c310f561ea83d6948716d4521479787961e5a5a6c72903fa0bfa5a4c14902a603fa5a3c85908ae214a591c22f06b5268602e83ed13411b1e00780110d8d2c7e195873700e5287e19689dd002200343b1401b814e006a269c4d50036134a22dca1f08b62c7a22ec45d08b6220258fc4570ff12c4e10a8173039527d6254899e8b2f10942cb472785ca1d8419c80b70d8506be0d789f48b2f10ac216859683b71c9c0ed4b0784ce0942581c1ef02e92be62f5889e8ad315a45694953833205c44a94a118342284257bc4d712920db210bc21705750fbe01683ee9343268423d4adf80222bda14bc297031e076a569c3c71279254e2cd83c70aa1166e4a98060871f166c1c784ec921b0b744864a97810602141a4433d801a0cf21f9c3f309d92966486865d14b1281e003860a93cb1f0422687c4921b0aec15c810f121926d62fb8af887af0f5c269490d83ce018247ac035006613ca3d9c1fb0f65230e05582cd047d217e1ca803c8e8721a422b886e83e307c40ca872d155907c6101856d031a001c1e381f089bb13742b786ee8377009c3a181bb160d1f86412826710791d0e0b9802689b7136c016431b85ba0c6a38ec7790a991a8e1938325001d0bb63b081950e590a6614c82ec893f00344da44858d46127a15bc05f090900b620f8b03056e00b2369c00715a519d618b8a948a6311bc58544df85c22cfa235c809034e20f21d7c6870c810c6601e803908910ad616e82bc805b10ac01642b1852a2d220aac88d0fc222f20a0c82503022022098c8f504da09bc4034117856a1542080c847062221ca07ac11305810316203840b0a0500b608b82af01ea0ac41b7841f085a24ac2948b0305fa14e429f80c5127a2cdc369803b00721b1c016867500ea01c432f80190d7a097444e831902810316581841f070e03d449583af00ba0bf4216842508d6189c2f380c502aa04c422740c5818a0402250c7e70f4a232c40e88370282213a235c8711256107c58183af070e017408b80f505621c7420f842d018a10942f386230203059c08043d39646206a1d3c07300ea01c454c42f983de0b0207ac41f022e0ac417c83e913020b8426f83a70a660ae415d824904862acc08a846b0b7a030407a81e315bd0d7600781af0a610be608b82b105f210b43b0836f0a0a12841c3805d07a614e429f852906ba109454b435d927a230c16182d90aae1d0c269835d0db21c5c379885f1036234c47088db10f2163450c48c3857205c459f485f8bda180c0508487110d1d0e46485ed11851c7608984b7140d1b2623a82c0894314cc28f84a08a63279400744a18a62045c158842d09be14dc1c082e1121a0ae415d810f0b7a2b4c0f381e30e3a1af437e86c9003212843a142f987ba0bf417084df05720aec48681150b7a079c0f1885e822f24ac5818b45163e182c313811705f22c4a08bcb4516062c7c495860b05ee001c1ee82f5168e045c2fd4b4b8896225a5a4c15501d10b5e2c882d696132c244744117966e152c0f88551085a2a6c03c81169347268c52688e89613219c46a88e3103a21ec584884e968f15245a2c41f16812d0e18282690d261aa44d24b41884a2d0442c8853089621525a0cb410be222325a0cb410be22b0a5a0c5f1117923be4778878967f092412182a10181283e0d38a0e813f027c01c4a95952a219a549c86510b2121c429415582aa053423d4875952621d2503c619140e11ea59ec7f3101229f443449f79016226c4fb886a967706ec12e4b3994ba2a0a52dc08d14b61cca04cc0990071045e08b81eb081611ea59bc54b0432154259ac26704fa1fba599c7dd0bd6275a598c18f04852cb641e84571085281e2028a06965721441888838965307942a84b2784b2095c01c81bb07f12c9645d87fb08b2222a591c18110692c7e246898088e711cc4724b1d910e115c45b4b1785360912589c41f070d2c3e0f38550961b233c0f38b078a9a15441e585c485630ac4581c53312550b1e1638834956309bc5584aef917e223c575c4590ffd2b4e124824305160302559c13702720922552c28b048d23be162870f90ca213443c88d311c229d440d42b1883e0ac2239cab311790ac615882b788562602159c88d113e113447242b1856e0e0c15982b7119e0ac438788ef085a147c298837d00ea171423948ef95d60ada239c4730a951c3e387832d05660adc46784df056210ac216876300ea109456988ee921b0b8412442b7883e0ada30bc26d0bc90ade38782b305620bf4409842d056e24342a58617081600443b18075153626d422b8af6953714e429485c4921b087c4868072856f) (ReplayFast.packedGroup 6 0xbb4014824305420692176c0cf05da06641028b0d0cb90bb6172829f031e09143968727034b026c4aa842b15062adc19b40cf885a10ac01d88ce805b0bb4310887500b2002c17681a5005a209c21680cf031a14cc27284e707d6137c02d8586819f10b421580190dfa247439586bd0cbe1d6c2c68559019d069608a8827062a07240d2838f831a2c0a0d2c42d085606943924315851a24d4497831485db113c176800b0a5e1a8218ac28d104e10b4015842b0071033e28780cf0dc6269a176c00b00b200b431840c985420b844998245032a02dc030402d85ca186c00e802d0192181424882ed085a2cfa064c2e50ec21d2c2be857f021e166c4aa8a3903d20cdc0ab807907a100b600e82e5051a136c497824305da1d2c0878a38803b15b417684e9005a1392005c059003a002c02bc61b113e015c2f6889880af045402b832d16ca273a02bc11501921fd44e7400b803a228457c801d1142002c02c8625138615b402b86090e5a079c5878b0d057b11c415e40578ada2ab4215805713b50c4e03683f914062272112cb0b03e506ee1678a7c81430c341128348803b016400e844b014103361498a2a809b14bc336401d80160164442888110d2209400e804d0d521bd438a871f019a164c2c8888f0c3606ec44682cf004a122c24483150a1e0c4c40443159102122424582cf06262024139822b146e27fa189c7cb0efe1f0439c87f3062a09d40b08a49107a0d2c1878750819b21a4440801d019a202428789a7089e1efc41e81bb13ea223a0ddc61b037503364408825090e223c30d888d059e17b444381150f961fcc524830301920332026c00b110a0074412867d0d260c4c1c788850b261654434804d101208ac22780ef101209cc3bf87c10f7e20f42358a9115ba0752243c4a90ced0c4e0058059110a0c4c447869310d2209444a8875101209cc41e846b16410c4e00e831310490f362e789f106950c4e189838f8a1e013440443158526165a189c61b037621a444682cf0dce22040268809134e1bec32584ef167a1efc23541bb911a15542ac8887022a290c50f80cd8fea293a026c7cb089d00764448625111a18845ae400b8ea6002c5aa800b03762d8c026889b112e121c45085910a0e224c00583cd00b2007435486f50e3e0334397880b04e608ac32285d30aaa10ac18983030986183a189ca5900af2b4c02b40cd912612043e74057885a1d9200ec89b112e141c3e2873d0db619f434389a5112a202c139818104561cfc0eb88c30cae19444dc801c809b0164050844b00172d8c243887d110a1ce43e0877f110221a4441888f1112141c2548591019a20240a08273045619142b0800b0d521bd438f85d300ae0c4c209815f13f1002e2c886450ac2157c11582730a0e1b6c33e86e709ae002c3b4838f06be008c35886b500d2013418a82cd068519165808390819b22242c884a90a0e21a43e087390a7e19dc38f86930dce1da41c7838d019a191441e40cd862209840664677933e183c41e8303052610ac12c8677085a00e2243c61b079b1d4c5b1863100a22da42438b54822b0f3408a89428feb044c17c8b6a890f2d8c5b48059164e28842ae87f50e2a2bec2f684870c060094161887316ca21ac5128b6b0b1e07b451183cc96d710ac55b486b86560cb42c741bb837621aa3fac0a10aba1b6c1c884590896202c24087f496d301642f6888716ca287c21683cd149e044c2158b68879b16dc0f6897d079a154a5b2c3cb0b6a2d925b4c2f90ec5225629f8894943f0cac50f4ac3856e2b0a5b1c62516c52d9e1e585a5085623ec03a4b6591f62a3a5b1c0510c4220125b0ca4f16bf2b7c22589ce96bb17ac4474a3d947a223a5adc905089d209e14f8a2a8ea71d4c4134b598a0e286437189b6949f00340088a4e963f112c45e4a4f801e1d8a4e5c3e7083526c611781910fad016602c88ea934b15840c184d4918309a44d242d18aba0b42408c2af10211e7e07289ca8237004c08d40cf8a1e1e7a066c251019e033452742d18a2a0b423b8c2610ee1046e460811a92fb16dc58f4297845e0a5a33ac3ed1361153e157867484d70cec13544af846e12ba143c28712f90d961b2854e9237081c48d41a98cae18e448881a90c6d1f5e15187d68987130c1a44b41810602141a548f78ada13920d4c595035213ba2cec59312210c4e189859d0c1d0b4e0d684ee80b3109402c88f71682016422786f105a52d2e2b681f109c92d0630d8b4083c324bc0c981e103ba08b40e54a0f909a283c40d4b379086283c4074a8b87c2138a53fc29b0bd124be0c6892e84d7217413587ec92b32cdc34f855091ef1a8422748958de2113a43aca4b052a113a42ec26104ca1fc242dc425089d21562f88852907f22f42f588be900b17ac538409b813604ac060475790ba17c44694059883e24ac5a2861b00b11cbe44a882710d6202c0e0889880b324ac299805889b714d426d828d085a10ac47b818d0e5e256427480b70e950166495853f00b21a5621282d395161d74169885480b324ac29f8b4b00b217ea1bdc44b11650c5e43588690377112c437405992562d1431284250c4e179c53f80590376219c42d880510720b5c42841bb837622cc45f880f10860b5c43741bb8a0a06ec18b85f710390c5e1bd831711420b5c41f437b8bee232a18bc317034e283c34a80a312c6))))) (q (q (q (ReplayFast.packedGroup 6 0x10b40b541e994ca113a07ac00f13ba16ec07a416b80ae031425a800b02b2184428041598b7601cc1cb84fa818b015c0058117085a14a406241178656256a062c0c5001e002c02b85b90885031602b800b022e031409c895b002103162dc839f09f5015e062862b00ad040603b822480af015c080800b018a12cc0b5410180ae002c0ac842b085a109439a810109810566005852900ae002c0f48a990272086436440c580ae002c06285230c4a07a40ac8985001e044c0ab82f910e105660058159018907a6203840b09f5031602b800b018a0ac423a81e900ee055c17c85c30a5203d2158c42d00ae10ac212873483d3003c0f482c10a5204e2112c2250581086610a821909f9031602b800b018a01ec03c8a8f08ea06fc530421f89f21782109ca4707a2078e02e8a4480af015c3128425038329c451e85eb0f6d0566291815880af015c005842502d72b142274101879616c447d405780ae05ac005810100f601e419b81bf042506f62028401133906460f182be82d72a3c080c00b0a52015c080800b02720c7c3184159885610b408b4139862601bc36e84fc8203002c2948057001604e40ac816b09fa01bc18f8113020105ae10f85c28203002c02b813902b21a8c18181a1036605cc15f82c305ca0404471887b106e213c298881c820317cc080884682b30fd45a781ef0c160afc08786c2827310b40c8842b150600e401d80710c4e0cdc2f3825a80af109402b800b0a4604e403c807b0b56110a09cc62b0c4a10b40058523037a261407a800f0b42044c58582bb058205cc0ac805d02720f420acc30115ea2b3c15080eb81d605ac0ac41bd885a002c29181918856045e01d803d09fd015e212800b022e189c2168057032206f454781c1042714a437c41c1802e260451782dd07ca0e6c4d641bd80f60adc28e86f9037a121c27284e302de0fa40f98484837b16c439b8a7b073e1cca0c8c0570016045c2168191038214a40058627056e121c0de847b01ea13e42e1821314ba086415c82d9086e067a0e0c191001610b41d38529072e11ea0dec51d09ca138c23d836307d200f416e86cc8323015c00581170c4e0644561852909bd064628e84df0ade243202bc1170016189c02b852b10e1015e08b8627085a002c2158191074e015c2c0852908f603d427c85c304262ce410c852f057211e416c82dd05b60ea40cf82a503bd015e08b8057089d0646216800b0fea0cf4215800b150600f43998a9b0379045e212811700f601e40c8800b0a520e6c22183ff03822a3c00b89811359070608b800b00f601e4294844307fe16c42c586f903420e6c0c8842d085601d41588a2f0e8a0b0c4d6838707d607043b0863083830c5447181c110f50c562df83150be60406417887311ae040440a853184561dc2158c1bf133a285c12b84050561070641b88dd103a0704465452b885a16c4215873700e9137e21687f508ee0044007803d0379045e08b863088f713fc27d821d0b850cf639b85b3001d06f64f38a5a822f0cf423d8191001610b408b852908560e9c07a85c309be2ce415c82e712a2067a07ac4fd037a05cc07a850088f70cf4005852b085a045c21583a7036613f42e18213086f15a4227411794b215cc1e3860b022e11ea1aec5750c150c4e27f87d309f50646318800b0a3a064403c807b0df20e6c21b83ff135a0e0454789db145d0af6202840109f50646005851d03220c4c00e82bc86271474189833d8a621cb2189c313021e1d2c55184e2857b15b447b833d0c121de415e85508323064419e831302260d7454c433d8ada2ab454e84e2862711ec1e883dd15150066196832b13ba21ac18980110cb6003434187dd067a00642ae8b588ad314fc15487d486bb01dc03d8a83030e0d722acc8d31192238443c88350c8a206a297c2c109bf10b40f4842b00e5136e43385eb10c9130e273820509c5122e02e805b0b1112263a4878f0fa21982243c3ed0b0d11be0e581de88d706d40ef43ef90b22cdc43743c190ca283c43c4217842e0afa1bdc3b9076e0f8c20d433584c209a44004315903e211c41d88490382200a176c26104a10646248872d0e960644272400b884a002a08ac203033d033e2ff863080b3081c180402d81ba25e2005c00b0c4600b400588a10c4e2be2016c00b0c46002c3138a3d005a112c57d4057854e292a016c00b0c4e2c7a005c059005a015c01688a1138600b4450800b00b22be4312801d019e007431282ec805b04540168315110e18842f9888e862b00b4310811508960c5445f402d822a0cd430d802d110e17b4446402d805a28120d2c87911b6213440d858d16b100b60d2846b022a00b419a861b0aae0dec5ab844b10de19344218b59101d06962358115005a016400583350c361604146832904820694009801702e605bc36382c1126612d41e0846f0e7617a41ff83ee834b002c235802d034911ae4a5800a866b045419a8a41111d0cd62258a71062b17cc45b41a5851a00ac2158334822b01640058115034a07bc18a856b0b4a003c08982bf0ad20b820d2c42d00b2069408a43158b4e07b42b541a588562d9c039807116c1045602c81a5022a2d9418a8b6b15be112c5274315822a003c4ee87f4834b00b402c800b034a18c4176c1ef00260b944a8849b057e043c3618b3f161a254a0d2c05900161c4c067c0cf05ca) (ReplayFast.packedGroup 6 0x17cc2fa88a8833b114c450418f8abe1a720b1c57713c503f61dd841d0846176c41683fa81f30e0c2998aba81e3189c47440ed884e2d4c12140d7875622bc45e847f111903562f788e081a7001c057c37f087901b602182a3036e0d440ef8b4900d90266030874b143900ee02182a3036e08c429387d700da058c01d820503f6080c5a481d88077010c01d82310546149c3eb81b3013201840ce80af16a60e5c1be83b50bbe0cca057c2a3015e03e204cc05d00be10640ce83810af6087c1da406f8546010c25a81de807701bc1d48043054603f405880bb01ae00ec04c816301e2035422483950631026601d806f11fe026406980430a5a0e6c1dc841500c2063c11787d6813301ec03783a902c60a8c02180990a7e25ac19e8359093611ba04cc06f00860a8c07e80bb11d500ee06b806f00860a8c07e80bb0076299c29f8917013100ee03783a902c6010c15180fd0162072c078885f00860a8c03783a902c603c40e580ed007503c60c281af001d00ee02182a300de03f405880bb0ec61c9401d8937011603c429f8b1a81e307843ec40ed884e072a06bc06f0752058c02182a301fa02c405d80d305de03b407881b5045a035c030818f045e1f5c369852d0a7e0704495861f097d08b61ca8393039712f404684c0836b06d40378043054603f405880bb01a603b407883950c4e23aa0dac043054601bc07e80b10176034c07680f105de112406b8061031e08bc51487d681af0de41db83b30a7a10544e583e50c1501be0da841d01ae034c03780ed084e00e20e0c07b07fa072c1d9829706f20182037c06f036a035c1518427069a144401c40d3854602dc0b2870480df06d406d80d70546010c037842701a503ce42288e481a700e40c281af07f20e641d9841505d6090a037c1b501b6037406b80d30546010c03780f302ca07041fc824b06f200e40c281ae838301ec4de801706f2072c14b8060813328f45538457107d01be0da806f0a7e036c29e82a300861c1405b825506f202640c281af07f218b425c89c715e6295a0dac2a3036a02ec4df41b5945201ba076c18505de297a06ac8eb0c460702037c06f02c6036c292894b11d501be06982a3008601bc38283d701da0fe41cc8393078e004c06a81cb06b2077a076c3d701a60a8c021822d0fae077c0c281b5088a0cd2037c0d30546010c05d80b1016e03cc1ad809900de0edc1c9839507f203b4116846a86b7005c0c2892f12f6003c1e383990fb101be04c837905d60184117806e81a70a8c021852d036e034c1fc839b07ae0ee405883ff12be257407640d38a5a0a8c02187e501a6054c0b180710e0a0e5c05b83b9076e0f8c12ac2eb164601820dbc1b7045a077a037c06f03be0d6c12a81ca80df01ec03b822d03be01bc1ad43d78546010c38283b9076e05941f1824b85d6092c0304335839601ec03b8334878f00e407681850362077219ac3a5002a03b207cc0d302c603e2199c51f09c50c8e13481a70c8626da16ec2a915dd0b261228933017a081403042b7968e218a103c19509c905660088930829316dc1eb41139366091a075c4ed128e185a046c41f02b212c4495800b0a5e16bc0758a7b0292023421281128293107c1cd800a8227107c4958623062e24ac075841f16b624ac075841f0016147429785af018a05644f084fd0962081c0e1816f09ce0dbc0b9854d0e8e199c2368623066605242b181a1060618842a482fb0276029415b8113066a10d442a42b786062384426881b106a08ac1918770840f107c495800b0a5e16bc07580c502b2278421584b10c460ccc28e84fd03662ada089c6bf124617c428040eb883e24ac06284b102b2002c29789e10b5e188c2a4862101d60ccc21583030a5213f40d082b710262adc1e3842d036605cc0b7854d0aaa162402d8207167e0314005852305920b7408983358be22a4a164c8790be22142089c2dd13de097c164871502250b2634386930a020cd416442b7856e2b0c374854c81d727840468331079628fc4d080ea875f0ebc38a452b9256107c295452f9256107c2a4852b818a295a291c86111c10cd619a824e8a0320e43af882089bf2acc59f43ef836616a2126c3ef1169038e12680e285a7165416944b782e6070a046c9e10b5e0cc404644b58fae05bc0e544b382461f1a223c1b9088d0c5606c831488f312cc46f8479118912ce5188ae9103112c60ac841f1256002c4ad821b083e002c2dd8b14873f09b44794159883e12c425a84b716c2107c1cf800b0a5210b42dd898302b1121e02180fa890b0cbc59d447b8f622b843d644798a2e205a23ac4ed11a510de25788f11065102e29b8578880f2cd449f87ec87eb147c26143d187b60ec21d4c2a314590e9e41a823310990e7e258892886ab281c00389ba867b0d4c1aa898c862b0a2c12c4313853a26ba180c8c9106a1eac40d41d9845e0d6c0ec820885c7058c4f942dd909a0cd41604219843220aa16dc15f068908661678218858321e440d88c910ca20d41158181058a0d0a158c2730fd5089622987fc8433243c0124213917a1ff40b5c453113d044e2f8802510410406128868f13d503d62d9890681d716c43cb40c58016015c0628079096e0cb4089862313c2186c21680f505760b04212821302e60b8c57a8a6501d503d6089832d02010316005852900ae031425a800b01ea)) (q (ReplayFast.packedGroup 6 0x7ea21dc56d0856265221cc4dd0bd110be14d8aca885b0684281442b8ada10b45a240f581ea10aa1bdc5b106f510b61f3808d0ada1594316442b801a16c422141478f02051a20ac9d10fd10ffe05b828683cb108424987310aea2ca40f28385079d0fae47085ef12de0234455433381762a92067c333019e0b5445540d5834e098c2858ae4819f033c31380d4819f0ffc1f580cf07ff238430d88e30666105416ac41f0015052e13982d50d0a052a199c333113622e422583fe88331dd41c1840b8c0a29e43a542f7958a18c2122c2f704890ffe1ff88890816238a20ac5f51155102e2fa841f11550ffe04688ab0c360352199c33313de0a8415383ff074314a44ae861b07410ffe21288ab0bea238a0abc29501ba25dc1a7413982ae04e21fcc39d0d5a0d3a1f5c08d0bde22aa0c3c1870fde207c13a883a80af0fac20f800b011a015c53284810d290fce02e8a15140d0fae20f885a8117022c04685fb07cf107c062408b8116186c135ca5504d6236a1f2c21b03910f8e1888342856307bc19a427984f21fc415887ec84f30f8c13c8275100d0f8e411827f10010d9e3fb82dd88b221fa135c5f9115d07ae1a781eb06cd07062da85b7001906be0e088bc81bf109c06f418784d6217441140df883a037c0058535085201c40c388f712d2186c0d782dc81bf0e743a2834e8073037c01c4387870e0ec21d0c529073a18c430885e908920e8449d80db055508b611684fa87af011400840e78e6e0d3a008c01106f6112403c80e6857b256415e8364863f08ac19141e983d2182a059c0b300e1081e2bf8206813b027406289db079e2ab4202831f0e3902762a889590ef2276c18f8aac80a714fc005828d048e014c04e896d085d0f1e27184e512b21de41e2c365080a15321dcc41f13310ed60f784e3070a0d9449e43ab944a04b417c43a984e606044a643a38a0e164c1f985cc8727125c09d43858a9a10142a843798b620e8a1b3c427084a0d6e2a6855307c20f3a1a7c429084e01c205fc34f05360d4c15380bf05750d66115851503a10d4615385e8867b14fc2f4833d111e1074154819d8ffe067445f434d8c4e21ea19ec43105ba25a218fc0c5063e0cde57e88a2863f0cdc0628481063e031424b83370902186c2fa8aea866f031443f84970c3617d44474335857e0ae40a7833686670aa4332433187be0da218fc8a3063311643fb4313865a0cac00642c9885225f403881c916050a7e0f782be852f108c21080710706102a11cc423084201c40c688fc844f116c59241478b5e051c37641f387c20da40f94217840a1622105c31f001907fe216842b00e107ee210807083e7151427d41998b5a16ac0064169913e11543fe4159914a145440641259106144c444400985162a02001c17b0006002411c812514ed051e3748552823b14dc18940c1897612e400640b1806200cc129877280eb14dc4b340738662003202dc73108720e1201ec11d02d204ea01bc037085200dc0398423089d00de312807305ca01d43b08037016200f4122805b018100f60588037018a01d43b086250c36189c03982e5053e0a3401e8249167e016e04d8a15057e07bc02d403d85ca08143d9819912a20afc0da803d002e053c02e8a15066e154c03d83ce816301d43b0856d006e031430d808b835e22c42fc88dc80b701c4213844e806f01d43b080370e9602f401484e1087900de02d80750ec21894172808b006e01842c280bd03de082a01bc07307d60f9c20f8037008a051c0ac408b80ea1d84312861b0c4e0b944a882bf029e022c122841f0f35022e15f814f051a24b42f381b5066e289c03d89cb083a13f44bf405b80ea1d8402d81ff083e00f203ac61b00e60b94302808b06ce01d439881fb0872092203ac4df02e207ec03880b1026e01d412285e7139902c60608061048a082c1f485e709c5022e246805680eb016c09b820a80e70b941508245016e2c4406280b1007a090c0b881fb0c4e186c045807300ee07cc361807100c201e431283c50a9617143328acb0f6501ce08c8217066e0aea038c07500e601c4006403d85ca00f2045c61b05ca0a8412280b11622022c53889b505420b9458880c5048a02c404585f503f321fc076c44b1121022e15080ed011505661728243048a1e443d980bd007b089c4a8403785ca0a7c24d8b31048a0b2405a80bd0ae628e408c8077029e07cc4a8401194ce0dea007c6c30c15003601b8159052e003431089d6801b17ac01b8159052e0044007800d03f100de2e38297001e0044006803d006e0cd414b83190b1e188c3138b3286330ccc3658319083a2b7c22989ce86670cec008800f001a00dc1fc8ac88633003c008800d0ec62d7c1998159002200340078297084a0c6431084be86670044006800f052e00f401b85c706660cd62f3837a86670044006800f052e109418c803707f22b7c25f84590c462b243654297893e003c008800d15be2cbc48a425580b6079c34d416b82aa05ac45e424b8a7617a2116c9a909fd064e0c984e1043f01141dd41e987d20924559843b093107863e4808d0fcd07662f581d90c4222fa0ecc5eb0bfe07843108ad703b107862f58ad50542114c31087fe82d71ff420e816a83b3265421281e88383116444641b5857e0ae40a78aa883672a542a78b2a82cf2104188886c828b04cc0a28166835f) (q (ReplayFast.packedGroup 6 0x72c2b68966809b1894474804d007f207446581a9106e01ac46a813901e221ec0ce86250a7223a401f8ac7008a14e441b887b0c4a23a41678273030203f41b78a09153d00fe16788cb11aa20742858181109e190457b868906de191c05180d5132600fc1c483b6833b03c409c88cb00d6235440e850b035220dc0458317083e067437086eb0722155411081530432213c4db858b0e4607ea10cc2190c16045417481fb03de1ca41c2821a844306a43ae419d903a232c0d4883700d6235409c80f110f6022c18b88e3083e09cc0c086810d1a0d643c481a1034e054c427819d04331254398860903ce24e20cec19d0586276c11f837f13b106763058575033e2c0c0fd40f181e20ee409cc06b001622fc44788d5103a06a441b813911d21894471808b036a29cc5438aeb0c4e21ec10c82950339086640e822b1196142c41b8181109e12840d381d10cf6076621983a8836b09cc1a6419d805629c209cc5ff03c501ae035862511d2078c0358625083e2652035c13903b2022c0ce88e310f614a40d48837119622fc40e81fb036a2afc0df87ff0df208640a982c500d61e2210cc1ef037a1aec10c41b5827207ec04581a9033a0764294875d02a607bc0da860713b6045449e854d06fe05d41ed84f9135904e604588e3035220dc40e819d10f609cc29488cb030229c41ce822112ba13fc11685b115de06843e9835901b619ec2248957027205443c482f902a50766318819d8a5206741ce862b0c4e0bdc12583d6833b14a41a8819c83530a9416a8a65035218940ec88e885ab0a94532819c854b0a9420e8326854b0a9416a8aee864f0a940ce82d585aa0c9c01b8a7302a50c9e15089fa854b189c47485ef05aa22c20f1c2a5149902ce0598b16829f10840fd81ef05ea0e140f14013829e004a192c1fb03de1ca414f4317903a21ec13988e3119623a42ae82cf0e190bd62a68551080a0f3a0f1c1e30431086e52e85c4836b0ae40da8335043613f210cc2b9064e0c94006404d8c421894045804d070617c410c82a5818a26520e5c1cb149618c415282a7808a03e20e5c533054d070e4ef81c2822f0bd4108407780f601dc0e5811685f7186c45742f5870607ec0b784e685a7139c0b78a84854f17a4153863080570374540802b03de1a8c47f89d30806154a164c5a10a990b1e296898883d31cc417a8731091a18140ca81e909d10ade3ae80c502a50ac6158834e855716542ce428d914e22ac5ac886c837b11dc0fd893d03de06f4351800d146a285a145c28b162109e63ae8152833324241a7409f8332178200ac015029a004a00ac09f029a0052138c153056d092e29489c8844314a40ab839d158201141bd4011873a0044110804482a7079430d824a81d3054c074424b80ae219a110c2a513dd015e02b8a6a832f05bc0cb417f8b22143c0bf42198c4a07920f5c293049505fe139817e83cb21944d1808d138906a64a580450a520e744b88010832709c40c681fa830f15840c1892082471454115898f024612cc034818f13fd05f647a81a882e309841f141478b5e051a0a4c507134904ce05a81e48233141c16940b5969e07fa038c0b500e104360868070822304440384091812201c200ac0150231004e009811881d3004c07440f3889212ec25c81ea8153033420e856d015203ca066c56d015211ca061c07b00ee072c0a440a98252008429a856d0de20554066856d085604a406b80210a6a1bc40c985650aaa04cc31180c3030e02a422c85ef0fed030e2b6842b0252030a099ca3b0c6104a614b8020823f17dc42b40cf826604a414f40218ada10ac0108994816328941a7403d94960d5c1a983928043064c215856d0aca00f40108623058e271447740a990561fe443780a904310086299803d02e2064c2158747023e15b42b285550bd2097c31182ab019e09e4273837d05920c5c11080d700a20cdc01080250bde20a2010c74f0e2e1bdc38a869300420b3c058828d08962214404883d0a1e05f42218a91041e104a146c7190c961c5c37b8897101627dc26584428443035c11085ef00a109e621585710e8e1594270819713be09e42da839907a223ea13cc013002e25f400689dd06d1088641488af108221b41d78024818722342f7887e80ab07b4110403d82e221d43118171032610ac3a3856f0ada15941a787bf007a0ca41d5403d8852030c24b855505f600f403c80550512199c2c58279138a22f443c81610ff909e613c89c511c220d4469881b10f22194115850f058a0f320b8c41d051a05c21b4c10b05f10a363df8533070601141fd4171832610ac3a3856f0aca188c2998a4b07060aac54284e7083a108405c8171087a246c097829f07fa0ec41b483a50812154a0c9c43b0ade209c146843903260b8420d83c1031a0e3c39b89fd0391106e2db85b50a8e251400641938326179c26e43c1869e108a0c9c5e90536209c21c828d087610ac2b7856d0aca0ff420d8a53008a25fc0c983bb083a0dbc06b83c1088a10d40528249058627143874445911a21fc408885287831afc4918757138a0f0220dc5650ade10ec14685e905360ff44138439008a106c533861112fe12ec0f5441b904e10e4022828d0876271c30c85b70a8e25fc0c981c902ea0d3a1fec41b07fa294c4e34439854210e2146c28d09ba25c2221c50f13fd108e22781fb8846) (ReplayFast.packedGroup 6 0x1894315878b0ef61e843d28033005e00d402584f30dd61a0434c81d3095a1dac0f58772809700c4282850b0ed617a424082930ece1dcc0b08311009504363b780fd0f4a17ac3d08037022d040639481ef169902d605a87a501fb023430d810d0f0d02d607e81010ede02d43b58033005e00d431286270f321dec2c8850f04e613d431e89aa820304043d0861b006e1e9408bc5f70eed040605a876b006600bc2f587a50c42188c3cc877b0a1e24143b3827f135619e448f88f4816b02143c185350de21d9c3c58459083a1dfa042c0b50f0e04043d280850c3604362f787a0820302d42fa878681931e1c30d85f50f4902d605a8085810a1e7205ac08d0f4a02d436280a3019204043cc410b88a61d9a080c62501fb17ac3d040c9806600d42c884f6816b02343d2878b095200c401a8440810f1e0c042c4510f15020628f839d09fe139c0b7834e80ff27142fe88ae80d70cb415d82b9144a042c361861b03ce182c398834f11d5019e28284e311d9019645586251159018e44f84531179004603187a902721f7c00884810f59018e03187c508a61f32031c1390fbe00443d6806305521ea420e8ad10f99018e09c87df002225a43d6404b84c20402024c2310546253a023c7bb030a07ea008c07f010a1f8c04080850fc618940e6860d00221f4401e806b0115004603180650092019c023804b00221d3404287e30c4a1f6c2c8850f15c61bd433e81cd099e021c3d8819508f5021e01b85f70f71021604285eb0fcd021630685ef03c1020e28f81170bae1dd2040c61b0fcd004609c87df0022022a00ec0b7040e0262008c10d0022007453f807f82721f7a00ec10d0f7a020c3ef8281003a1f4403f87db0aca2a244f189e480ff0214043851900fe1e540bb870709ca1bdc2c1401d81061f7c3de801d0fc6021404386af0a2e1c1c37b808115ce1f6a040c0850f7a020c3ef82810102145c086819d0d5d020e00e87e30be217bc3dc83e70f91004600e87e3010a019c03280630096011c0438049016a1f6c00884890aba14542ea801d0fc61ec405a87db0092012c031806500ce011c00884890a2a15740414011802200743f1810d09ca10ac2f787c8816b004405a8a8d0fa102d63d8801d0fc6043457681a1019202d43de82cf035102d60868aed03420324323870701fa02d20d4c6470d5609cc5a040fd84f62bc2064c181010a02040e7827304f61ef405ac62b0fbd00463d881cd00ce0194031804b008e01243bc80110912066c0cf816f040a02d416487da816b00743f1810d010a021c2ae851509fa162c2e88083960a1bd2008c1cd0ef21ec40868011010619b43ed40838f6207343bc801102ee00743f1810d01061f7c16984fd0b5e17ac005401182ee138416487db01061f7c0e680b5011a107c00840b58a9a15442d88364810709ec03fc519016a1e5200ec10d00fe1f4447b8177003a1ef431386290fbe1f6c28c80830f6209ec2f280b592820832041c7cd05de2ab40f484570f81007603f87d1021a15b427188f7039a0cec04187df016a007401f82e50ec207a41f487c10932113409b80b30f8900fe47b803f003b00740f840b5839a043403f87d1010615b447b80c90ef202342a685a10c65020e312861b0106032420f809c810715b427188f7006e2d2c15e407f821a02d43ef8973016a1f7c31387bd03521f6c28a8085010606cc01b87b90f9a01fc1a48b4106160b0c07e81e080ff043404280810d521aac33e86f700fd03f601b87b9010a020c04381b50aaa175437a86fb0cfa192c106834902ee0c1407e41b5806e1ee404180870c1611f430d800b094a0c2c26686d5152d06ce08680b50fbe189c3de81a90fb6145426781cd010a021c3d8847b0cf6191c33e89570d561bd43c48b410baa2b8c3dc82c30aaa162c12a860b09f6152c3968330816b06d43de84cf039a06cc12f828504de09ec3d487b50f620ffc14382ef0d86003c05d8243016a1ecc24c83df0aa106ce0d487db0a2a04340428081036617920dac1a90fb61454086808501020a0448081b38e0e1bdc323807f95c601fc0ea41a98c4a1f7c28b86290f7a0a040868085010217940cec7070c8e07540d08aec832b09cc31387bc821b043409cc7cd08ae114456687c0821b14a43ef40fd93361ed2078ca6900170cf400540bf884201c2059ca51069d023e00b82f4809b265406289a2807b022c008c09d007a0adc04e8011007b14cc14d892f085e008427284e3032a0e041be82eb01660182008c09d0a6603c45628011051e0fe413c896100ae023c2b7831a80230274562804d0a6600443ae815300ae277c3a38a8506fa043456580bf007903c629980d58042015a04ec04d0c61015e04e84e4809b14cc02680570116032647b856d013b1de427183c50aa1015e15b804d806e015c005403f91ee15b44ac84e306ca0e041be807b0d3e0bd2005c8bf007e0134045806b111e002c4828aea8017207402688e3007e14cc04580c90c4e21ec11580d509ca05dc271837d070201ac41b809d036a054c1e382c50686002c0d98abf15dd032601f8533009a022c06a84e509c60df41c0806b11d203243bc85f102a6031417a40c9807e013429980d509c60e04272819501e21efc53280c905322c22078c03f009a022c0358aee81ab00fc026808b00d6223c45f80210ada0bdc575406b8a66)))) (q (q (ReplayFast.packedGroup 6 0x69c46488bd0eb220d41e988ef06460d64157814b0b2619ec33c8647081a1b644ab891f12461aac1c8836d047a13cc129898f0abe0b341af809302f900ae45e87fd08b2107444640158c46022c294802b011a179c29f85330a72030c00a8033018602341948241038a277c51782f9029e04b402c4015811a02744cd824700a604d419482410cfe071400a82f8813b1ecc04d8af50c26154c2a683e1042d026e0b781c480a702344cd8247026a18bc5a682ff0dde16d40fe82890aa100ae04585e700560d3c213841d00a6184430985b5039a0962029c53f0a5214cc29c808700a61ecc0c4855304521532043c3290e6d00ae29c88e10a52234c29f85330a0a22f4015858b0b26165404388650652039a043c879103620d413988c907a608ac15782c50f120b0434489570612191c353806903ae29f456d402b90f214fc40d883504e614cc46483d30bce14e4470822b0a52234c28288bd0eb215642b0802b02a60b04162878906120c1c34489570dee1a9c2e9834b02be045a015c22b0056090402281a106b219ec33c867d0db2247c37a84d709e2103c2e9406580ca17bc00c4071814e02ac05a406587ce17c40a9405d89261cc424689db0236064201ec3a512c900de2f188eb006e114420f8336806f178c08188ea804b077410081de804321fc22b88a2803300dc17d80370c46022c03285ff1156228c01e880d004221b4115803300321fdc01281bb0efa262c41482c306060aec15c8a250f66092405f809a804b00643fb88a305ba0194455803d101a21b44518087004222942ae86ab0dee27fc4d3858b0d521b6c58288290d4e1c442ff8033011601c42628602803301743548087007a2034436806511560084452855d00ba1bd44ff88a3045600942648601134e162c00c85ff0066022c1a383030e6e07ea02ec01900ca22ac01088a50aba021c01e880d0db62c1426a882902ee0a8447c40198bfe00cc03288ab007a20340458021114a1574043803701ae009402e8b050b1616dc2d785b510520a3400c800d062a210202ec5ff01ae0174012c5ff006621b403288ab004222942ae8037114600f440687410e2a0094301882905860a845328243114e1ecc0c28aff108101762ff8033011601944558021114a157404388a3007a203436d8b0509aa20a40bb82a11266090c02e81f902020d3a038c421058613540bb8249017a01c419280131449021e010803d02b222ac032c621006f228c005803d101a008445285e3013a21fc045899514d6189c0328625006e21b44148087114e0b5c2c888410c8a155410c408794d600dc312808b0c4e00f401080ed01be1cc4302860903ce11dc0438235033606ca076c037037a07ec2ba81bf03de264206fc5e300ca008401e815910822034452874114d600dc313882910da059c0c08263045605c416182cb0c16155426a86d70dc21b6438d89230c961bcc255820f0245027600585e301be0194010803d013a2104452880d011629ac01b8627105221b40c0822b05ae05c445382c30896224456085b30561037e457843103c502760768319001600f40ab8295023e17cc01588a880ef194c07a403d80ee21fc20e88a31122114c01e407781be00f624087f6804300844368a3b00ee0084436862b0c4600f203bc02110da189c311862b0395008604e800b0c4200844148533120a01dc0228abd01f104a626184e3077604a44c385868253138c1dd83b70ade2ae207cc8a3004220a4482836680ef00844a588288043228c07c887f06321f2c04e800b0c360cec45180f910fe0c640458033046e188429987bf00ae00841d085af00ee070c4f440f981160274005861b006614cc0fd8421076a07bc09481f3036a16bc1ad409d8c1a02744ca40df88b2228a04ec09d006e29aa04ec60d067603e406f8625083a027207cc891039e05fc453860d0c4a0cec04e80f9083201120bfc60d105218942f180650676074c406817f108202743df82a683a722440e7c8a308a61f2c3fb41cd8f3e2bd202dc05b03f506d62d885528367182c1048730831710f4398818b03f501ce1978072827702e409d41a991b220bc1338846833b29b440c8b51109504e60d5813909d9042e16682da816b042c05a402f80d202d2008c02f00220aaa091c011005e048a0c7c011031d000e008800283330044017859e82fb00440be4195805e00443a84185805e0b4200dc011005e006a0b0c011005e134a09cc0110f5d045e0178412821b00bc31d4005805e0012085c02f0c6d03f60178011122103d601780110cc501a6008802f00d103a6008863e8193004432b40b5802218e2047c0111215021e49e83df011d021612d80e904ad01fe491824c8097239c2fb8862806b14b407a403380fe0792017c02f0f3a021c20e877f005e012a018c52d016900be018877b010a1e0c3c5802f0f2614a41a8810a806302143c1802f0f2600cc018803501921dcc3c584530ece29943b7826104a61a5c33480fd0f4a12a422040c9805e1e4c29480850f062b1c3b384530f1502d61ce8198810b02143d084250191021621285ef0f0d00b6148802c80971e7422b878a805f1e2c017879d010a012c081877e809700bc22b879c805f00cc01780b50f1e03f43d2810d00961e642f5850712c61e8437586270d021a643bd81d3095a1dac4b587728097043407e80b50f1e) (ReplayFast.packedGroup 6 0x2c46f40fb8016239207cc00b111503b6005883281cf002c3fd40e580162342070c00b118d037e005854081af002c47640d58016011c3d340cd801600b411340c5873201cc12e40c38732109c1c340bf8182185451940a98c3a004a046c5550e460d3a028c00b11d500ce00582268027004c295826a8027002c04680190bde004c00b88e508420d3c3e14013811a2654009803303820cb402882f9069e030a028c08d0066265400981c1029a0444005808d132a004c2da8033003217bc2d781c1065a014446480a9127a0d9451282c311a623942d183eb0a1a13a40bb816f031a09741d3405180a2002c04680190bde265400985af11a6239401981c1065a02fc06680c5029a0352066c00b011a00642f78995002616bc46988e50b460fac286858b0712033205fc08d132a00cc00981c1065a289415d836b0221014604689950066004c0e0832d017e035c512805081af002c05f80e1011a00cc00c85ef132a004c2d788d303820cb447280d701ab0354426826d04ce21e416c883481af02fc070808d132a004c0e080d701be054422480c281bf023401989950026070419682f901220d3c005808d003217bc4ca80130b5e234c47285a307d614340e0813d0b161d6444f8a0101bd0386005808d006600642f78995002623940e08a3503de244c070816881bf046409c40bf811a00642f78017069e02fa06bc08d003217bc4ca80130b5e234c01981c1065a213406a800b011a265400c85ef109a004c47280d703810316005808d003217bc4ca801311ca00cc0e0832d04be0314426825901af03640728168818b002c06288e481ab002c2c588e504b2097412f8a10819b280423a40c584da099c43c89191069004e0618013069d030e005808d003217bc23940bf801611ca05bc26d124e185a009c00b011a00642f788e5006626540f7808711f61c8c39b884d0aaa0f84181832110f209b4009829f05861ca41708835016e2324245830107de234c284861704661bfc0bb892312ea2c0a05bc08d002e00cc0f7835b11f6265439b832100260a7c00c85ef0e460f841708835058621e4200832b0606021c426856501520fac20a86ed1036068429840138016023400c85ef00662654043884d11ca1cdc190887904da23ec00b81ef06b6100419583030e46004c2b280a907d61054376881b0342249c3ca4013801602344ca80330642004c00c85ef11ca21e413683030aaa232424585dd03e6234c28486170e021bfc36c892309aa093c0bb81a11605023620f800b011a109440282b28143023400c4065816e091200ac08d0bfa0062005c0a102a600542fb800a802b019400a40bd8bea107c00c40b3884a006200ac61b00290286059841f0142186c00c85ef002902d6581811506ba067a050c0a1003102ce0598015018a17bc00c40b3818a006430d80a18bea002a017c19504c20d2c05082cb005d02b60a98862814b002c4734095875a03ea004c00900e6037425c88fe803b147c00e80b2811f023c1294093869e07bc1c2405d892a0172041c41d006d00a6095802880430c741054019803222b40418aa10041020e00c88ad08a2228a022c38307ea147c2738967052e08e420f81970ef208440228083031610f433a83ed093a16bc48d812f0eba0afc26d4045852e0e0c1fa851f09ce08e40cb821112ce01141c1857b0bb202e410f4045852e0e0c28f89670126102c2be80451631024e14b851f0706107c4b38129008a02e43a3826a811706b4186824e80ef09b4380895704761c2c32586ff124607d45838a4901d2024c056406386b21c0c3af402d805a0d3a02bc1c703920f9410e8736809b03cc3088448805702540908108802b0054015804c80a7076454f405182220aea015c01511d217d455a4015917a00ac028889f002a1f2c1124015811a01dc0158051002a084c482808b019a015a028c41d00a212040aa4051805601dc00a808d02aa241406a808a80571884464807711a623842838015005601443fe84810bd2188c150805280a30144031402b802a22f4015889f158e0892015c0150bd20a54015409d8a0e1b9437984ed03560e8c08686b680ef05ac00a8abf0902022c04685af09fa13ec1cd839706b6016610a84b680a310740d740158a6614e402885570a52234c464853f11c2005431181a480a30164109808d0032016444f85e70a7e206c00a884d0c4621e4134853911c208ac29488d3034e14cc4648505117a1d6402980b50b26165403b84f3071a014435486a50cfa0d643b6817702f2193c3288247021a01a405280cb020e1962028c52911a614e447088bd0a0a14cc464853f10360054426862310f2016402980bd013a179c46083030e6e1e3405d805080ef09a437586810c961db44c78076816b09a411589b70dd61b9c340864b0dea1db4460898f016902f602c889f0a7e206c29c88e10c4621e41158015109a14a446985331192141445e858b0b6e16d44db800d0dd61b9c09e86810c961bd43b688c1016b174c327830d082201a202cc5e70a7e206c29c88e10c4621e41158015109a14a446985331192141445e808d00a6027420e805901ae22342c589b716b20c8c37284d102ee1b04089409d909a21e413481a702a62d0c4184059811a0d3c00b81ef0e6e23ec1ad854d07ca0f0c245859902e9014e40d884d10f209a4470822b11a6)) (q (ReplayFast.packedGroup 6 0x1b640c3870b0c961c1c05187090dfe02841ea846508c6118426384c5090603240748001000a04f4187898f0286070405b8223018e068407983990626015400640058d6600bc00883f709de0e2c0d08023000a135c0bb8b03084e024201fc5af073a05f40794037867e0d04024402980ba028200ec18305960db2004c5fd10a5001e02580a1002a001c0048051003a15b402b8036801300540258029006600240284029800e012c0508029006f17f40564029805200540258037003900a600a804b003a014401980a9005216bc1ce8031008a051c079805907b60bf434d83b301ee019200ec0070312012a00bc4a3009d001e0258015000e016c0048032800f012c00a8063006601443a18b2d002e0474003856d00ae09c401f83050a0a007430b845700fe1bfa00bc01500961d0c596826d01520144019801701ae185c37f870b1246192c0238271060a265c0638043049a115c00e4043853a010c07f815b069e146c1a24047802e012c00a8063006f014401980a905ca01ac0e080bf03ee0d3c006829f11f60f0c02385bd07b60ce406f80c2802f012c03180a9002a2cb43a180510b5e00a4022803704e2068430b8925002d00764428ab11011001e0408381000e0072031c04b0142005402ec5f91639016e00a805080af0b940bc402985ca01ac05f81f7001a00a4361817880530b941bc834f02de00a414f40538db2220441588b3101e00f445a404b8096014c2fa80a480a7005446685f5009700540594045873a140a01ec18100a500de282895d01ad00960888275025a04a401280e6806b03f403480c9031e0dd44f64025804a046a00bc26d1419005601b80150106044400b861d070601140c5856d155605d403a854d0b1607042db8613013600d4081825704ba036408f4035808a019a00bc01502c6043200ac04b0106005c00a80ac802f00dc025861d083a07ec00b805d00da07bc041811101c2040401a806f00ae0484021805b0d86003c49e838513b60f6c01e405b80ba0ba406780b90276284c2434035824613ac2d7805b010e1cdc47d810306060c4c1968401006a1bb408d81a10302018a037c1ef002e1874194808715fe0be40e085b513b61aec0a683a506fe24f412e83db0362037c1d8405780ba015c05a406d80960284041818480bf04640b6808a80b7048c050825f00da09cc04482408097107405e80f0804b0a44012404780d6070412a4037883a00dc02d804702fe02ec069828a808f012c02f8193022201bc086817f026602ec06980bb0c1a0454080854301c2040c3058555008e1c8421e811b025e05dc1b7822b09b21b8436c86810c961bcc1ac898f13fe28640d181a708220662025c05f0c3a159c05280ef009601da02fc05b0296029430e819307e605fc05d80af00be018203bc0bb015e281a037c083022201bc03b811b04fe039c19980bb0516080c0038731015d01de12f806f083a07ec02381b1010901be037841d01a901be0b581310221013e25380fc809309dc385864b021601da01dc5f70159002e087806d0142053c005804f013e04d409c803b00de012458985f30a9a0422036c1390016043c2f780fa8017004c09c804f019a0bc430581390016187c0a7804b8bea055a005c1390c3e053c09c80cd026a027c12f812b027204d4066801900c208bc306813705e2027c0278043021e097c005806d009603b4010c385004101b6021852d036e01e4006806d05c504ae0b48165025504de09c80cd05e204d404f804f04be054c03081650c1604ae09b8704819b043c0668139009e187c095804a81db2c4c0ed40cd8272187c0a785f502a900860f38b0f0042056415a407b83da16dc2a640798b62033201dc03b00f201ea04fc09f080e05c4076404f8272054409c810f029e004c2f985f70bea042405686c3009e000a087c09f04ce048a001c10f053e000a0a8c61f0025002e2f9800a819b03342a5409f82a21074081809f1085054601b8102813f115c0a8406f809214f4118821d00de16ac01d407b8a7a08c403d8417013e01ba0b8c26501cd019e1c1810101ca01d42748067023605dc18f407381ba05c406e834f11fe12142e080730c3103be07780e6831704240a580a50bf202820c4c0a1030b17e408440398a42282c22381b91206138c2dc836306ee01cc01c825c81f718a407d40b381660142077c0ef02ff1074090417d818e036c129893b085905e61a78093062628920bac4e309d214dc3bc4171869e1214060412381da20ac0918457083a20920b5c39f020609a408d405f80be0d520b4c45f0931059e22f83ce8033124400c415988e20062087c10f0031055e246801882ab123c00c40cd87960062001c1ff00310006000800280db14b40364071819a014200fc01f00e100ee296803a82a714dc4d840d581aa0142099c13303f5049609280f882a31f8407c414f8ab60292012c0430a5a009203ec14f04ee09f43f88a6f027200b401b402583720b1c012807d1435053e41182830fda29bc09c802d0245052e2f981088017002c0d44139801610da09ac00b033904be00584788097002c02540678016019a096c00b095d04ae0058a628113002c044412980162b62091c00b0f45048600587a6823f002c156411b8016206208ac00b1175044e00587548223002c43b410d801618ca084c00b11b1040e005884a8203) (q (ReplayFast.packedGroup 5 0x1605e85f50165000e002800105be000c0074005800200640aa86c300c2079c01040018096187400280010096028400a80070ada0024019805100e203740268395018a0e64013817302de154455583dd02cd001e0258005002a00cc02880e300e50016000804b000e048c00a800d022204040818051001602b416281890ada00140728a75023614dc505834e8017005402580510066001c00080a100160612006c04b0142005400685fd04e1003600380010096005401980510052002e2b6807b01820d3c391809302f2070418982e705d2036c17c80990c6a11240a2809480130004003804b0ada16bc01c8784800b000402585af155d00060258007002a000430e811501f2112c22c80510066038408881230202002406b800d0cf6001401680dd023604a40c0822b03a2062c0d080c50099001636786a701ca028423f81130246040c005800502be02ac16689d506961a2c3248127086a119c0828373099a172c2e4809c800b001402f86f30dca1b3c34880a108fe044c00b81170022128c2c984cd09da174c0c5833f07120944063804c802f1b9436786a70d2211fc253815d061e263c26682510b92172c09f80cb09da02740b083610dae19ac234401188fe00d408b80fd00d203d436f86db0192063c337864906ea0f6421a83bd014e0344047400d81ca045407c80510066044409186d9001a00b401e811a801b039407c80a10226040c00585f9021217f405680a1024617f44ab89d500be1b640a4867308fe003401a83f109460c4c00b823b014e05842af818f0ce2004200bc2c3016100461b6823b02f600ac00f83bf08d100364ab89d5014204f40e0808d0db213544f681610036032c0838096801304040708111004a00c41ce811b025e060411580090cf607440d086ed031500260c086d912ae08f421984d6800b05244a4801c8003012c0038123002a01f4000803300a21d0c038861d01ba038c17985e50e021c1c4ab864700a6115c44181411012222432a835904e206845014001800e012c050801500c62cb4000845715f900063a180a9024a185c37f892300fa048c0198051007e2214045870112ae222444187090da2220439c845d014200240008011000a057c1668233047605dc00684a308221332006c43f01ea19bc068800d04a5004630b870b0c961c2436886ff1246028409e84a702ba0c3c4c781c1099a0bb42e480c701d60e2407940058c2e1bfc491808b0e02222436c81870e0e028c37b88810e7210fc002855f07920e8c4e0817701ea0dc435c804109e600360d08b03069d001608b87090da21c1c37b80c9002e004426680370ba5000630b870112ae) (ReplayFast.packedGroup 1 0x26000430f8005014a052c00280a50bea000c01d40058002187c00280831199))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2176902 : (runProg 6 (evenMask 217) (s2176902,get4 s2176902 0) p2176902).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1.H4 := by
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
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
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
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z403 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z409 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z412 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z448 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z450 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z453 := (m.upC 9 1 [8, 13, 25] (by decide))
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
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z486 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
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
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z534 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z561 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z587 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z593 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z609 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z612 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z616 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z618 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z622 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z625 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z631 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z632 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z647 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z650 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z656 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z661 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z664 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z667 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z668 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z670 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z673 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z676 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z677 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z679 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z682 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z686 := (m.sepC 14 (by decide))
  have Z697 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z703 := (m.upC 14 0 [10, 6, 30] (by decide))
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
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z849 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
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
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z911 := (m.upC 18 0 [16, 22, 50] (by decide))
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
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1035 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1037 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1039 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1041 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1043 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1045 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1048 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1051 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1053 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1071 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1077 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1089 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1091 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1093 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1095 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1100 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1102 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1105 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1120 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1129 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1130 := (m.upC 22 0 [30, 6, 54] (by decide))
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
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1194 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1207 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1214 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1374 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
  have Z1376 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1377 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1378 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1379 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1380 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1381 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1382 := (m.upC 27 0 [26, 31, 59] (by decide))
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
  have Z1404 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1405 := (m.upC 27 1 [26, 25, 59] (by decide))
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
  have Z1422 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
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
  have Z1485 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1488 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1492 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1493 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1494 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1496 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1497 := (m.upC 29 0 [31, 13, 61] (by decide))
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
  have Z1558 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1561 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1562 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1563 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1564 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1570 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1571 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1572 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1573 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1575 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1576 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1578 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1579 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1581 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1601 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1632 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1675 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1681 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1684 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1699 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1720 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1721 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1722 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1730 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1731 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1733 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1736 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1758 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1773 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1774 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1775 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1835 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1857 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1863 := (m.upC 36 0 [38, 32, 44] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1884 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1890 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1895 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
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
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1977 := (m.upC 38 0 [34, 54, 6] (by decide))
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
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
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
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2279 := (m.upC 44 0 [45, 46, 60] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2286 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2292 := (m.upC 44 0 [46, 60, 12] (by decide))
  have Z2298 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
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
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2617 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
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
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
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
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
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
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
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
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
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
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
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
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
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
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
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
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3897 := (m.pairC 1 1 2 0 (by decide))
  have Z3898 := (m.pairC 1 1 2 1 (by decide))
  have Z3901 := (m.pairC 1 1 7 0 (by decide))
  have Z3902 := (m.pairC 1 1 7 1 (by decide))
  have Z3904 := (m.pairC 1 1 11 0 (by decide))
  have Z3906 := (m.pairC 1 1 19 0 (by decide))
  have Z3908 := (m.pairC 1 1 25 0 (by decide))
  have Z3910 := (m.pairC 1 1 26 0 (by decide))
  have Z3912 := (m.pairC 1 1 28 0 (by decide))
  have Z3914 := (m.pairC 1 1 31 0 (by decide))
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
  have Z3930 := (m.pairC 1 1 52 0 (by decide))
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
  have Z3963 := (m.pairC 2 0 47 0 (by decide))
  have Z3964 := (m.pairC 2 1 47 0 (by decide))
  have Z3965 := (m.pairC 2 0 49 0 (by decide))
  have Z3966 := (m.pairC 2 1 49 0 (by decide))
  have Z3967 := (m.pairC 2 0 50 0 (by decide))
  have Z3968 := (m.pairC 2 1 50 0 (by decide))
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
  have Z3989 := (m.pairC 7 0 31 0 (by decide))
  have Z3990 := (m.pairC 7 1 31 0 (by decide))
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
  have Z4019 := (m.pairC 11 0 31 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4024 := (m.pairC 11 0 47 0 (by decide))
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
  have Z4050 := (m.pairC 25 0 31 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4053 := (m.pairC 25 0 42 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4055 := (m.pairC 25 0 47 0 (by decide))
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
  have Z4069 := (m.pairC 26 0 47 0 (by decide))
  have Z4070 := (m.pairC 26 0 49 0 (by decide))
  have Z4072 := (m.pairC 26 0 52 0 (by decide))
  have Z4073 := (m.pairC 26 0 55 0 (by decide))
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
  have Z4077 := (m.pairC 28 0 31 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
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
  have Z4094 := (m.pairC 31 0 47 0 (by decide))
  have Z4096 := (m.pairC 31 0 50 0 (by decide))
  have Z4097 := (m.pairC 31 0 52 0 (by decide))
  have Z4098 := (m.pairC 31 0 55 0 (by decide))
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4101 := (m.pairC 31 0 62 0 (by decide))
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
  intro h44 h58 h59 h61 h100 h105 h112 h122 h123 h125 h128
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := posOk (f:=f) (i:=61) ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mpr h61)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u105 := posOk (f:=f) (i:=105) ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mpr h105)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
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
  have u36 := (R u100 Z1799 100)
  have u41 := (R u105 Z2064 105)
  have u108 := (R u44 Z2223 44)
  have u57 := Z2912
  have u121 := Z2913
  have u49 := (R u61 (R u57 Z2923 57) 61)
  have u25 := (R u61 (R u57 Z2925 57) 61)
  have u113 := (R u121 (R u105 Z2942 105) 121)
  have u89 := (R u121 (R u105 Z2944 105) 121)
  have u64 := (R u128 Z3264 128)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2176902 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),Z4032,(R u1 Z6 1),(R u1 Z6 1)⟩,(R u70 Z1095 70),(R u71 Z1997 71),(R u61 Z3168 61)⟩,⟨⟨(R u7 (R u6 Z316 6) 7),(R Z4115 u112 112),(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,Z1393,Z2332,Z3515⟩,⟨(R Z579 u108 108),Z1533,(R Z2645 u123 123),Z3859⟩,⟨Z860,(R u100 Z1731 100),Z2800,Z3958⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z4049,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,Z1158,(R u121 (R u105 Z2098 105) 121),(R u128 Z3295 128)⟩,⟨⟨(R u105 (R u65 Z409 65) 105),Z4131,(R u105 (R u65 Z409 65) 105),(R u105 (R u65 Z409 65) 105)⟩,Z1417,Z2382,Z3610⟩,⟨(R u6 Z638 6),Z1564,Z2677,Z3884⟩,⟨Z898,Z1786,Z2833,Z3975⟩⟩,⟨⟨⟨(R Z163 u36 36),Z4068,(R Z163 u36 36),(R Z163 u36 36)⟩,Z1307,(R (R Z2196 u41 41) u59 59),Z3328⟩,⟨⟨Z469,Z4147,Z469,Z469⟩,(R (R Z1480 u89 89) u125 125),(R Z2433 u112 112),Z3708⟩,⟨(R u7 Z703 7),Z1601,Z2695,Z3921⟩,⟨Z942,Z1880,Z2855,Z3993⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z4086,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,Z1376,(R u61 Z2279 61),Z3384⟩,⟨⟨Z513,Z4163,Z513,Z513⟩,Z1512,Z2586,Z3783⟩,⟨Z758,(R u1 Z1653 1),Z2766,Z3940⟩,⟨Z1003,(R u70 Z1941 70),Z2908,Z4010⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4037,(R u65 Z22 65),(R u65 Z22 65)⟩,Z1105,(R u71 Z2003 71),(R u128 Z3200 128)⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z4119,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,Z1403,Z2343,Z3568⟩,⟨(R Z601 u5 5),Z1537,Z2649,Z3863⟩,⟨Z876,Z1746,Z2805,Z3962⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z4054,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,Z1178,(R u121 (R u105 Z2106 105) 121),(R u128 Z3305 128)⟩,⟨⟨Z437,Z4135,Z437,Z437⟩,Z1421,Z2388,Z3616⟩,⟨(R u70 Z661 70),Z1573,(R u100 Z2681 100),Z3901⟩,⟨Z911,(R u100 Z1829 100),Z2837,Z3979⟩⟩,⟨⟨⟨(R u6 Z256 6),Z4073,(R u6 Z256 6),(R u6 Z256 6)⟩,(R (R Z1320 u89 89) u122 122),(R (R Z2221 u108 108) u123 123),Z3337⟩,⟨⟨Z484,Z4151,Z484,Z484⟩,Z1488,Z2450,Z3733⟩,⟨(R u71 Z720 71),(R Z1612 u64 64),Z2736,Z3925⟩,⟨Z949,Z1890,Z2869,Z3997⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z4091,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,Z1380,(R Z2298 u41 41),Z3401⟩,⟨⟨Z522,Z4167,Z522,Z522⟩,Z1517,(R (R Z2592 u113 113) u122 122),Z3789⟩,⟨(R Z790 u112 112),(R u65 Z1679 65),Z2782,Z3944⟩,⟨Z1041,(R u70 Z1949 70),(R (R (R Z3102 u108 108) u122 122) u123 123),Z4014⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4041,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u71 Z1144 71),Z2019,(R u128 Z3245 128)⟩,⟨⟨Z368,Z4123,Z368,Z368⟩,Z1409,Z2365,Z3574⟩,⟨Z618,Z1541,Z2656,Z3874⟩,⟨Z884,(R Z1768 u36 36),Z2811,Z3966⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4059,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z1207,Z2117,(R u128 (R Z3314 u112 112) 128)⟩,⟨⟨Z450,Z4139,Z450,Z450⟩,Z1456,Z2420,Z3632⟩,⟨(R u70 Z670 70),Z1579,(R u100 Z2685 100),Z3908⟩,⟨Z926,(R (R u100 Z1846 100) u108 108),Z2844,Z3983⟩⟩,⟨⟨⟨(R u70 Z272 70),Z4077,(R u70 Z272 70),(R u70 Z272 70)⟩,(R (R Z1345 u25 25) u59 59),(R u44 Z2229 44),Z3352⟩,⟨⟨Z496,Z4155,Z496,Z496⟩,Z1496,Z2560,Z3762⟩,⟨(R u71 Z727 71),(R u128 Z1622 128),(R (R Z2751 u113 113) u125 125),Z3930⟩,⟨Z973,(R Z1901 u69 69),Z2882,Z4001⟩⟩,⟨⟨⟨(R u71 Z308 71),Z4096,(R u71 Z308 71),(R u71 Z308 71)⟩,Z1385,Z2311,Z3441⟩,⟨(R u44 Z534 44),Z1522,(R Z2617 u49 49),Z3826⟩,⟨(R u65 Z824 65),Z1699,Z2786,Z3948⟩,⟨(R Z1051 u69 69),Z1958,(R u61 (R u57 Z3112 57) 61),Z4019⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4045,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u71 Z1152 71),(R u100 Z2049 100),(R (R Z3263 u123 123) u125 125)⟩,⟨⟨(R u65 Z396 65),Z4127,(R u65 Z396 65),(R u65 Z396 65)⟩,Z1413,(R Z2377 u112 112),Z3579⟩,⟨(R Z628 u69 69),Z1558,Z2665,Z3879⟩,⟨Z894,(R u100 Z1777 100),Z2817,Z3971⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4063,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R (R Z1291 u25 25) u58 58),(R u105 Z2150 105),Z3318⟩,⟨⟨Z460,(R Z4143 u112 112),Z460,Z460⟩,(R (R Z1476 u89 89) u125 125),Z2425,Z3645⟩,⟨(R u70 Z679 70),Z1586,(R u100 Z2690 100),Z3917⟩,⟨Z933,(R (R u100 Z1850 100) u108 108),Z2849,Z3987⟩⟩,⟨⟨⟨(R u70 Z276 70),(R Z4082 u112 112),(R u70 Z276 70),(R u70 Z276 70)⟩,(R (R Z1371 u89 89) u123 123),(R u44 Z2236 44),Z3375⟩,⟨⟨Z506,Z4159,Z506,Z506⟩,Z1508,(R Z2567 u58 58),Z3776⟩,⟨Z735,(R u128 Z1633 128),Z2755,Z3935⟩,⟨Z979,Z1926,Z2888,Z4006⟩⟩,⟨⟨⟨(R u71 Z312 71),Z4100,(R u71 Z312 71),(R u71 Z312 71)⟩,Z1389,(R u105 Z2320 105),Z3508⟩,⟨Z574,Z1528,Z2639,Z3830⟩,⟨Z849,(R u100 Z1720 100),Z2791,Z3952⟩,⟨(R u6 Z1077 6),(R u71 Z1988 71),(R u61 (R u57 Z3122 57) 61),(R Z4024 u112 112)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z4033,(R u1 Z15 1),(R u1 Z15 1)⟩,(R u70 Z1100 70),(R u71 Z1999 71),(R (R Z3184 u58 58) u64 64)⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z4116,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,Z1394,Z2333,Z3563⟩,⟨Z580,Z1534,(R (R Z2646 u113 113) u123 123),Z3860⟩,⟨Z863,(R u100 Z1733 100),Z2801,Z3959⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z4050,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,Z1163,(R u121 (R u105 Z2100 105) 121),(R u128 Z3297 128)⟩,⟨⟨(R u105 (R u65 Z412 65) 105),(R Z4132 u112 112),(R u105 (R u65 Z412 65) 105),(R u105 (R u65 Z412 65) 105)⟩,Z1418,Z2384,Z3613⟩,⟨(R u6 Z647 6),Z1570,Z2678,Z3886⟩,⟨Z903,Z1789,Z2834,Z3976⟩⟩,⟨⟨⟨(R u100 Z187 100),(R Z4069 u112 112),(R u100 Z187 100),(R u100 Z187 100)⟩,(R (R Z1317 u89 89) u122 122),(R u105 Z2209 105),Z3331⟩,⟨⟨Z471,Z4148,Z471,Z471⟩,Z1481,Z2444,Z3713⟩,⟨Z709,(R Z1609 u64 64),Z2700,Z3922⟩,⟨Z945,Z1881,Z2856,Z3994⟩⟩,⟨⟨⟨(R u7 Z285 7),Z4087,(R u7 Z285 7),(R u7 Z285 7)⟩,Z1377,(R u61 Z2284 61),Z3385⟩,⟨⟨Z516,Z4164,Z516,Z516⟩,Z1513,(R (R Z2588 u113 113) u122 122),Z3784⟩,⟨Z771,(R u65 Z1670 65),Z2771,Z3941⟩,⟨Z1035,(R u70 Z1944 70),Z3052,Z4011⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4038,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u7 Z1120 7),(R u71 Z2004 71),(R (R Z3209 u122 122) u125 125)⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z4120,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,Z1404,Z2345,Z3569⟩,⟨Z609,Z1538,Z2651,Z3864⟩,⟨Z878,Z1758,Z2806,(R Z3963 u112 112)⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),(R Z4055 u112 112),(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,Z1181,(R u121 (R u105 Z2107 105) 121),(R u128 Z3308 128)⟩,⟨⟨Z440,Z4136,Z440,Z440⟩,Z1422,Z2390,Z3617⟩,⟨(R u70 Z664 70),Z1575,Z2682,Z3902⟩,⟨Z913,(R u100 Z1832 100),Z2838,Z3980⟩⟩,⟨⟨⟨(R u6 Z257 6),Z4074,(R u6 Z257 6),(R u6 Z257 6)⟩,(R Z1321 u122 122),(R u44 Z2224 44),Z3339⟩,⟨⟨Z486,Z4152,Z486,Z486⟩,Z1492,(R u44 Z2453 44),Z3735⟩,⟨(R u71 Z721 71),(R Z1613 u64 64),(R (R Z2747 u113 113) u125 125),Z3926⟩,⟨Z950,Z1892,Z2875,Z3998⟩⟩,⟨⟨⟨(R u71 Z301 71),Z4092,(R u71 Z301 71),(R u71 Z301 71)⟩,Z1381,Z2306,Z3403⟩,⟨Z524,Z1518,Z2594,Z3792⟩,⟨(R Z791 u112 112),(R u105 (R u65 Z1681 65) 105),Z2783,Z3945⟩,⟨Z1043,(R u70 Z1950 70),(R u61 (R u57 Z3106 57) 61),Z4015⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4042,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u71 Z1146 71),Z2025,(R u128 Z3246 128)⟩,⟨⟨(R u1 Z370 1),(R Z4124 u112 112),(R u1 Z370 1),(R u1 Z370 1)⟩,Z1410,Z2372,Z3575⟩,⟨Z622,Z1543,Z2658,Z3875⟩,⟨Z886,(R u100 Z1773 100),Z2812,Z3967⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4060,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z1213,(R u44 Z2132 44),(R u128 (R Z3315 u112 112) 128)⟩,⟨⟨Z453,(R Z4140 u112 112),Z453,Z453⟩,Z1457,Z2421,Z3635⟩,⟨(R u70 Z673 70),Z1581,(R u100 Z2687 100),Z3910⟩,⟨Z928,(R (R u100 Z1847 100) u108 108),Z2845,Z3984⟩⟩,⟨⟨⟨(R u70 Z273 70),Z4079,(R u70 Z273 70),(R u70 Z273 70)⟩,(R (R Z1346 u25 25) u59 59),(R u44 Z2230 44),Z3353⟩,⟨⟨Z501,Z4156,Z501,Z501⟩,Z1497,(R (R Z2562 u49 49) u58 58),Z3763⟩,⟨(R u71 Z729 71),(R u128 Z1626 128),(R (R Z2752 u113 113) u125 125),Z3932⟩,⟨Z975,Z1905,(R Z2884 u64 64),Z4002⟩⟩,⟨⟨⟨(R u71 Z309 71),Z4097,(R u71 Z309 71),(R u71 Z309 71)⟩,Z1386,(R u105 Z2313 105),Z3454⟩,⟨Z554,Z1523,(R (R Z2618 u49 49) u59 59),Z3827⟩,⟨(R u65 Z830 65),Z1701,Z2787,Z3949⟩,⟨(R Z1053 u69 69),(R u7 Z1965 7),(R u61 (R u57 Z3116 57) 61),Z4021⟩⟩⟩,⟨⟨⟨⟨Z35,Z4046,Z35,Z35⟩,(R u71 Z1153 71),(R Z2061 u112 112),(R u128 Z3291 128)⟩,⟨⟨(R u65 Z399 65),Z4128,(R u65 Z399 65),(R u65 Z399 65)⟩,Z1414,(R Z2378 u112 112),Z3598⟩,⟨(R Z631 u69 69),Z1561,Z2674,Z3880⟩,⟨Z895,(R u100 Z1778 100),Z2823,Z3972⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4064,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R (R Z1292 u25 25) u58 58),Z2161,Z3319⟩,⟨⟨Z463,(R Z4144 u112 112),Z463,Z463⟩,(R (R Z1477 u89 89) u125 125),Z2427,Z3674⟩,⟨Z682,Z1587,Z2691,Z3918⟩,⟨Z935,(R (R u100 Z1851 100) u108 108),Z2850,Z3988⟩⟩,⟨⟨⟨(R u70 Z277 70),Z4083,(R u70 Z277 70),(R u70 Z277 70)⟩,(R (R Z1372 u89 89) u123 123),(R u44 Z2239 44),Z3378⟩,⟨⟨Z507,Z4160,Z507,Z507⟩,Z1509,Z2579,Z3778⟩,⟨Z739,Z1634,Z2758,Z3936⟩,⟨Z998,(R u70 Z1935 70),(R u128 Z2893 128),Z4007⟩⟩,⟨⟨⟨(R u71 Z313 71),Z4101,(R u71 Z313 71),(R u71 Z313 71)⟩,Z1390,(R Z2326 u125 125),Z3509⟩,⟨(R Z575 u108 108),Z1529,(R (R Z2641 u113 113) u123 123),Z3832⟩,⟨Z854,(R u100 Z1721 100),Z2792,Z3953⟩,⟨(R u70 Z1089 70),(R u71 Z1991 71),(R u61 (R u57 Z3123 57) 61),Z4029⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4034,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u70 Z1102 70),(R u71 Z2000 71),(R u128 Z3198 128)⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z4117,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,Z1395,Z2335,Z3564⟩,⟨Z587,Z1535,Z2647,Z3861⟩,⟨Z873,Z1736,Z2802,Z3960⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z4052,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,Z1172,(R u121 (R u105 Z2102 105) 121),(R u128 Z3301 128)⟩,⟨⟨Z421,Z4133,Z421,Z421⟩,Z1419,Z2385,Z3614⟩,⟨(R u6 Z650 6),Z1571,(R u100 Z2679 100),Z3897⟩,⟨Z905,Z1798,Z2835,Z3977⟩⟩,⟨⟨⟨Z188,Z4070,Z188,Z188⟩,(R (R Z1318 u89 89) u122 122),(R u105 Z2211 105),Z3333⟩,⟨⟨Z472,Z4149,Z472,Z472⟩,Z1482,(R u44 Z2446 44),Z3721⟩,⟨(R u71 Z714 71),(R Z1610 u64 64),Z2729,(R Z3923 u112 112)⟩,⟨Z947,Z1884,Z2857,Z3995⟩⟩,⟨⟨⟨(R u7 Z286 7),Z4088,(R u7 Z286 7),(R u7 Z286 7)⟩,Z1378,(R u61 Z2286 61),Z3386⟩,⟨⟨Z519,Z4165,Z519,Z519⟩,Z1514,(R (R Z2589 u113 113) u122 122),Z3786⟩,⟨Z777,(R u65 Z1673 65),Z2780,Z3942⟩,⟨Z1037,(R u70 Z1946 70),(R (R (R Z3074 u58 58) u59 59) u64 64),Z4012⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4039,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u7 Z1129 7),Z2005,Z3211⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z4121,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,Z1405,Z2361,Z3570⟩,⟨Z612,Z1539,Z2652,Z3866⟩,⟨Z880,Z1760,Z2807,(R Z3964 u112 112)⟩⟩,⟨⟨⟨Z88,Z4057,Z88,Z88⟩,Z1194,(R u121 (R u105 Z2109 105) 121),(R u128 (R Z3311 u112 112) 128)⟩,⟨⟨Z443,Z4137,Z443,Z443⟩,Z1427,Z2401,Z3619⟩,⟨(R u70 Z667 70),Z1576,(R u100 Z2683 100),Z3904⟩,⟨Z916,(R u100 Z1835 100),Z2839,Z3981⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z4075,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,Z1322,(R u44 Z2226 44),Z3341⟩,⟨⟨Z490,Z4153,Z490,Z490⟩,Z1493,(R Z2459 u64 64),Z3756⟩,⟨(R u71 Z723 71),(R u128 Z1617 128),(R (R Z2748 u113 113) u125 125),Z3927⟩,⟨Z951,Z1895,(R Z2880 u64 64),(R Z3999 u112 112)⟩⟩,⟨⟨⟨(R u71 Z302 71),Z4093,(R u71 Z302 71),(R u71 Z302 71)⟩,Z1382,(R u105 Z2307 105),Z3415⟩,⟨Z526,Z1519,(R (R Z2615 u49 49) u59 59),Z3823⟩,⟨(R u1 Z795 1),(R u105 (R u65 Z1684 65) 105),Z2784,Z3946⟩,⟨Z1045,(R u70 Z1951 70),(R u61 (R u57 Z3110 57) 61),Z4016⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4043,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u71 Z1148 71),(R u100 Z2038 100),(R u128 Z3247 128)⟩,⟨⟨(R u1 Z373 1),Z4125,(R u1 Z373 1),(R u1 Z373 1)⟩,Z1411,Z2374,Z3577⟩,⟨Z625,Z1544,Z2660,Z3876⟩,⟨Z889,(R u100 Z1774 100),Z2813,Z3968⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4061,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z1214,(R (R Z2142 u41 41) u58 58),(R u128 (R Z3316 u112 112) 128)⟩,⟨⟨Z457,(R Z4141 u112 112),Z457,Z457⟩,Z1462,Z2422,Z3641⟩,⟨(R u70 Z676 70),Z1584,Z2688,Z3912⟩,⟨Z929,(R u100 Z1848 100),Z2846,Z3985⟩⟩,⟨⟨⟨(R u70 Z274 70),Z4080,(R u70 Z274 70),(R u70 Z274 70)⟩,Z1365,(R u44 Z2233 44),Z3372⟩,⟨⟨Z503,Z4157,Z503,Z503⟩,Z1505,(R (R Z2563 u49 49) u58 58),Z3764⟩,⟨(R u71 Z730 71),(R u128 Z1629 128),Z2753,Z3933⟩,⟨Z976,(R u6 Z1923 6),(R Z2885 u64 64),Z4003⟩⟩,⟨⟨⟨(R u71 Z310 71),Z4098,(R u71 Z310 71),(R u71 Z310 71)⟩,Z1387,(R u105 Z2315 105),Z3456⟩,⟨Z556,Z1525,(R Z2619 u59 59),Z3828⟩,⟨(R (R Z840 u89 89) u113 113),Z1710,Z2788,Z3950⟩,⟨(R u6 Z1069 6),(R u7 Z1977 7),(R u61 (R u57 Z3117 57) 61),Z4022⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z4047,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,(R u71 Z1155 71),(R u121 (R u105 Z2093 105) 121),(R u128 Z3292 128)⟩,⟨⟨(R u105 (R u65 Z403 65) 105),Z4129,(R u105 (R u65 Z403 65) 105),(R u105 (R u65 Z403 65) 105)⟩,Z1415,(R Z2379 u112 112),Z3599⟩,⟨(R Z632 u69 69),Z1562,Z2675,Z3881⟩,⟨Z896,(R u100 Z1780 100),Z2824,Z3973⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4066,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R (R Z1293 u25 25) u58 58),(R (R Z2169 u108 108) u122 122),Z3320⟩,⟨⟨Z466,(R Z4145 u112 112),Z466,Z466⟩,(R Z1478 u125 125),(R Z2430 u112 112),Z3680⟩,⟨Z686,Z1589,(R u100 Z2692 100),Z3919⟩,⟨Z937,Z1857,Z2853,Z3989⟩⟩,⟨⟨⟨(R u70 Z278 70),Z4084,(R u70 Z278 70),(R u70 Z278 70)⟩,(R (R Z1374 u89 89) u123 123),(R u44 Z2242 44),Z3380⟩,⟨⟨Z510,Z4161,Z510,Z510⟩,Z1510,Z2580,Z3780⟩,⟨Z749,Z1640,Z2764,Z3937⟩,⟨Z1001,(R u70 Z1938 70),(R u128 Z2896 128),Z4008⟩⟩,⟨⟨⟨(R u71 (R Z314 u69 69) 71),Z4113,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,Z1391,Z2329,Z3510⟩,⟨(R Z577 u108 108),Z1530,(R (R Z2642 u113 113) u123 123),Z3854⟩,⟨Z856,(R u100 Z1722 100),Z2796,Z3954⟩,⟨(R u70 Z1091 70),(R u71 Z1993 71),(R u61 (R u57 Z3124 57) 61),Z4030⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z4035,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u70 Z1103 70),(R u71 Z2002 71),(R u128 Z3199 128)⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z4118,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,Z1402,Z2341,Z3566⟩,⟨Z593,Z1536,Z2648,Z3862⟩,⟨Z875,Z1744,Z2803,Z3961⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z4053,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,Z1174,(R u121 (R u105 Z2104 105) 121),(R u128 Z3303 128)⟩,⟨⟨Z431,Z4134,Z431,Z431⟩,Z1420,Z2386,Z3615⟩,⟨Z656,Z1572,Z2680,Z3898⟩,⟨Z907,(R u100 Z1828 100),Z2836,Z3978⟩⟩,⟨⟨⟨(R u6 Z255 6),Z4072,(R u6 Z255 6),(R u6 Z255 6)⟩,(R (R Z1319 u89 89) u122 122),Z2214,Z3335⟩,⟨⟨Z474,Z4150,Z474,Z474⟩,Z1485,(R u44 Z2448 44),Z3722⟩,⟨(R u71 Z717 71),(R Z1611 u64 64),Z2730,(R Z3924 u112 112)⟩,⟨Z948,Z1886,Z2859,Z3996⟩⟩,⟨⟨⟨(R u7 Z287 7),Z4089,(R u7 Z287 7),(R u7 Z287 7)⟩,Z1379,(R u61 Z2292 61),Z3390⟩,⟨⟨Z521,Z4166,Z521,Z521⟩,Z1516,(R (R Z2591 u113 113) u122 122),Z3787⟩,⟨(R Z789 u112 112),(R u105 (R u65 Z1675 65) 105),Z2781,Z3943⟩,⟨Z1039,(R u70 Z1947 70),(R u128 Z3096 128),Z4013⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4040 u112 112),(R u65 Z26 65),(R u65 Z26 65)⟩,(R u7 Z1130 7),Z2011,(R (R Z3236 u59 59) u64 64)⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z4122,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,Z1408,Z2363,Z3572⟩,⟨Z616,Z1540,Z2654,Z3868⟩,⟨Z882,Z1763,Z2808,Z3965⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4058,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z1200,(R u105 Z2112 105),(R u128 (R Z3313 u112 112) 128)⟩,⟨⟨Z448,Z4138,Z448,Z448⟩,Z1428,Z2419,Z3620⟩,⟨(R u70 Z668 70),Z1578,Z2684,Z3906⟩,⟨Z925,(R u100 Z1841 100),Z2843,Z3982⟩⟩,⟨⟨⟨(R u70 Z271 70),Z4076,(R u70 Z271 70),(R u70 Z271 70)⟩,(R (R Z1344 u25 25) u59 59),(R u44 Z2227 44),Z3351⟩,⟨⟨Z493,Z4154,Z493,Z493⟩,Z1494,Z2541,Z3759⟩,⟨(R u71 Z726 71),(R u128 Z1620 128),(R Z2750 u125 125),Z3928⟩,⟨Z972,(R Z1900 u69 69),(R Z2881 u64 64),(R Z4000 u112 112)⟩⟩,⟨⟨⟨(R u71 Z303 71),(R Z4094 u112 112),(R u71 Z303 71),(R u71 Z303 71)⟩,Z1384,(R u105 Z2309 105),Z3425⟩,⟨Z527,Z1520,(R (R Z2616 u49 49) u59 59),Z3825⟩,⟨(R u65 Z821 65),Z1693,Z2785,Z3947⟩,⟨Z1048,Z1952,(R u61 (R u57 Z3111 57) 61),Z4017⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z4044,(R u65 Z33 65),(R u65 Z33 65)⟩,(R u71 Z1150 71),(R u100 Z2043 100),Z3257⟩,⟨⟨(R (R Z391 u25 25) u41 41),Z4126,(R (R Z391 u25 25) u41 41),(R (R Z391 u25 25) u41 41)⟩,Z1412,(R Z2376 u112 112),Z3578⟩,⟨(R Z627 u69 69),Z1547,Z2662,Z3877⟩,⟨Z892,(R u100 Z1775 100),Z2814,Z3970⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4062,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z1269,(R u105 Z2148 105),Z3317⟩,⟨⟨Z459,(R Z4142 u112 112),Z459,Z459⟩,Z1468,Z2424,Z3644⟩,⟨(R u70 Z677 70),Z1585,(R u100 Z2689 100),Z3914⟩,⟨Z931,(R (R u100 Z1849 100) u108 108),Z2847,Z3986⟩⟩,⟨⟨⟨(R u70 Z275 70),Z4081,(R u70 Z275 70),(R u70 Z275 70)⟩,(R (R Z1370 u89 89) u123 123),(R u44 Z2235 44),Z3373⟩,⟨⟨Z504,Z4158,Z504,Z504⟩,Z1506,(R (R Z2565 u49 49) u58 58),Z3775⟩,⟨(R u71 Z732 71),(R u128 Z1632 128),Z2754,Z3934⟩,⟨Z977,(R u6 Z1925 6),(R u128 Z2887 128),Z4004⟩⟩,⟨⟨⟨(R u71 Z311 71),Z4099,(R u71 Z311 71),(R u71 Z311 71)⟩,Z1388,Z2317,Z3465⟩,⟨Z561,Z1526,(R (R Z2620 u49 49) u59 59),Z3829⟩,⟨Z845,(R Z1715 u36 36),Z2790,Z3951⟩,⟨(R u6 Z1071 6),Z1979,(R u61 (R u57 Z3118 57) 61),Z4023⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z4048,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,(R u71 Z1156 71),(R u121 (R u105 Z2096 105) 121),(R u128 Z3294 128)⟩,⟨⟨(R u65 Z405 65),Z4130,(R u65 Z405 65),(R u65 Z405 65)⟩,Z1416,(R Z2381 u112 112),Z3603⟩,⟨Z633,Z1563,(R u100 Z2676 100),Z3883⟩,⟨Z897,Z1784,Z2832,Z3974⟩⟩,⟨⟨⟨Z141,Z4067,Z141,Z141⟩,(R Z1295 u58 58),Z2170,Z3321⟩,⟨⟨Z468,(R Z4146 u112 112),Z468,Z468⟩,(R (R Z1479 u89 89) u125 125),(R Z2432 u112 112),Z3707⟩,⟨(R u7 Z697 7),Z1595,(R u100 Z2693 100),Z3920⟩,⟨Z939,Z1863,Z2854,Z3990⟩⟩,⟨⟨⟨(R u70 Z279 70),Z4085,(R u70 Z279 70),(R u70 Z279 70)⟩,Z1375,Z2276,Z3382⟩,⟨⟨Z512,Z4162,Z512,Z512⟩,Z1511,Z2583,Z3782⟩,⟨Z755,(R u1 Z1644 1),Z2765,Z3938⟩,⟨Z1002,(R u70 Z1940 70),(R u128 Z2899 128),Z4009⟩⟩,⟨⟨⟨Z315,Z4114,Z315,Z315⟩,Z1392,Z2330,Z3512⟩,⟨(R Z578 u108 108),Z1531,(R (R Z2644 u113 113) u123 123),Z3858⟩,⟨Z858,(R u100 Z1730 100),Z2797,Z3957⟩,⟨(R u70 Z1093 70),(R u71 Z1994 71),Z3158,Z4031⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2176902 ok2176902)
