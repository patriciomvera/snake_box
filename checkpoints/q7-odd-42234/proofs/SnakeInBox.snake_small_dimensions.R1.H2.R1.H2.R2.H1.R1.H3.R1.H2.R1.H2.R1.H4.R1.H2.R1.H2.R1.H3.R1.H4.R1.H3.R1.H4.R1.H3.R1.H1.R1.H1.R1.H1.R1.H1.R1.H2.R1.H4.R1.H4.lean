import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1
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
private def s2466228 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 132507192107185) (lf 286739) (lf 286739)) (node (lf 88255274378863047984037892) (lf 128653061865496) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 106115557138605) (lf 16711868629)) (node (node (lf 1695903) (lf 3326211) (lf 1695903) (lf 1695903)) (node (lf 58827831894059) (lf 116561655005256) (lf 58827831894059) (lf 58827831894059)) (lf 9445602264933595480224) (lf 139103322218709)) (node (node (lf 118209782161559) (lf 3342673) (lf 118209782161559) (lf 118209782161559)) (lf 91882494649641645491191824) (lf 43985364631620) (lf 6778806339)) (node (node (lf 8117414157133615939732) (lf 12886007872) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 35737953443865) (lf 16040730831) (lf 68726792478821))) (node (node (node (lf 172037) (lf 679987) (lf 172037) (lf 172037)) (node (lf 2751782947) (lf 16644374568) (lf 2751782947) (lf 2751782947)) (lf 35738356211743) (lf 16711950489)) (node (node (lf 5570207763) (lf 3227925) (lf 5570207763) (lf 5570207763)) (node (lf 3288703013) (lf 138552693194836) (lf 3288703013) (lf 3288703013)) (lf 111063963566275) (lf 53332690001951)) (node (node (lf 252215324504653832) (lf 1187973) (lf 252215324504653832) (lf 252215324504653832)) (lf 3959873587) (lf 50033081278531) (lf 130307766132901)) (node (node (lf 14966579355) (lf 16107233392) (lf 14966579355) (lf 14966579355)) (lf 106115288703129) (lf 114912858317001) (lf 132507057873125))) (node (node (node (lf 1122313) (lf 8389492828) (lf 1122313) (lf 1122313)) (node (lf 26940786663461) (lf 105565330604086) (lf 26940786663461) (lf 26940786663461)) (lf 105015911309487) (lf 414381199000682522)) (node (node (lf 46731190542357) (lf 3309861) (lf 46731190542357) (lf 46731190542357)) (node (lf 1433647) (lf 131956428636256) (lf 1433647) (lf 1433647)) (lf 117111747289283) (lf 122610245099679)) (node (node (lf 50031738740763) (lf 14228168788) (lf 50031738740763) (lf 50031738740763)) (lf 270245118056103956) (lf 5436448843) (lf 132506789388489)) (node (node (lf 106113677910173) (lf 12886089792) (lf 106113677910173) (lf 106113677910173)) (lf 279256166205571098) (lf 5704933395) (lf 1957999))) (node (node (node (lf 1417373) (lf 141303956250849) (lf 1417373) (lf 1417373)) (node (lf 128105521160359) (lf 123157785346106) (lf 128105521160359) (lf 128105521160359)) (lf 141300197744829) (lf 68725987057749)) (node (node (lf 7822230218758660702340) (lf 3277117) (lf 7822230218758660702340) (lf 7822230218758660702340)) (lf 16040452267) (lf 47834058006599) (lf 141302345490653)) (node (node (lf 2214830101) (lf 16912523388) (lf 2214830101) (lf 2214830101)) (lf 105015642742935) (lf 14832738501) (lf 59930565173323)) (node (node (lf 3422904355) (lf 16107315312) (lf 3422904355) (lf 3422904355)) (lf 35738221977629) (lf 14295802005) (lf 909359)))) (node (node (node (node (lf 1204357) (lf 132507057660081) (lf 1204357) (lf 1204357)) (node (lf 99517413499043) (lf 98967321215016) (lf 99517413499043) (lf 99517413499043)) (lf 139101174472861) (lf 15101255833)) (node (node (lf 139273) (lf 3178765) (lf 139273) (lf 139273)) (node (lf 102816082665643) (lf 125357748158536) (lf 102816082665643) (lf 102816082665643)) (lf 4765294659) (lf 139103053717709)) (node (node (lf 6715326495144419672198) (lf 3342685) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 132504104607919) (lf 43985364631560) (lf 811043)) (node (node (lf 2080595991) (lf 14228185172) (lf 2080595991) (lf 2080595991)) (lf 11511056563710483300376) (lf 16040845519) (lf 68726792478765))) (node (node (node (lf 1220741) (lf 17249018041) (lf 1220741) (lf 1220741)) (node (lf 30239724199971) (lf 105565196386356) (lf 30239724199971) (lf 30239724199971)) (lf 34638576148527) (lf 1117010369560772760)) (node (node (lf 3422773267) (lf 3211543) (lf 3422773267) (lf 3422773267)) (node (lf 7315234853) (lf 128657222615126) (lf 7315234853) (lf 7315234853)) (lf 46734412128323) (lf 6376087639)) (node (node (lf 10268893333) (lf 11275378728) (lf 10268893333) (lf 10268893333)) (lf 3959840787) (lf 12175256455500821782594) (lf 129757943210148)) (node (node (lf 8191210140627843104918) (lf 16912539772) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 136901614280857) (lf 123709085556937) (lf 139104127639781))) (node (node (node (lf 79791760605864921497911300) (lf 68726725247036) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 26940786647049) (lf 119858981978166) (lf 26940786647049) (lf 26940786647049)) (lf 864796144299262110) (lf 999920078253801626)) (node (node (lf 83418980732527781374738436) (lf 3244331) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 7449485359) (lf 131956697071716) (lf 7449485359) (lf 7449485359)) (lf 125907840344261) (lf 1004422578034032798)) (node (node (lf 102815008792731) (lf 14630821978) (lf 102815008792731) (lf 102815008792731)) (lf 103366442524820) (lf 6241787981) (lf 128108474212521)) (node (node (lf 106113677893785) (lf 14228267092) (lf 106113677893785) (lf 106113677893785)) (lf 855787295844155546) (lf 6107586627) (lf 62129856929839))) (node (node (node (lf 385031) (lf 1157563659344281824) (lf 385031) (lf 385031)) (node (lf 128105521160357) (lf 16644522042) (lf 128105521160357) (lf 128105521160357)) (lf 106115691323553) (lf 68725718556749)) (node (node (lf 30238650343447) (lf 3227973) (lf 30238650343447) (lf 30238650343447)) (lf 8781505959783715651750) (lf 5839118407) (lf 15101321377)) (node (node (lf 6241361941) (lf 1187975) (lf 6241361941) (lf 6241361941)) (lf 855785096552431766) (lf 1695823) (lf 495455339820105802)) (node (node (lf 11476967587) (lf 16912621692) (lf 11476967587) (lf 11476967587)) (lf 68723570810925) (lf 47834326425623) (lf 131957436268718)))) (node (node (node (node (lf 1335431) (lf 9445818464107210014928) (lf 1335431) (lf 1335431)) (node (lf 125905692598437) (lf 109962437656616) (lf 125905692598437) (lf 125905692598437)) (lf 9298023808194401697964) (lf 15101239497)) (node (node (lf 1187977) (lf 3293453) (lf 1187977) (lf 1187977)) (node (lf 1053937981860438178) (lf 138551887888456) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 5033746499) (lf 9298167940976408625308)) (node (node (lf 18143619768341) (lf 3285391) (lf 18143619768341) (lf 18143619768341)) (lf 132504104607913) (lf 14027399365) (lf 59930162520133)) (node (node (lf 6375858207) (lf 14630838362) (lf 6375858207) (lf 6375858207)) (lf 136901614297269) (lf 62127843434569) (lf 68727060930637))) (node (node (node (lf 73735) (lf 2072795) (lf 73735) (lf 73735)) (node (lf 88858040197222780681601030) (lf 119858847760436) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 4228341791) (lf 52233044189211)) (node (node (lf 10403094675) (lf 3195163) (lf 10403094675) (lf 10403094675)) (node (lf 11611234469) (lf 123159932829786) (lf 11611234469) (lf 11611234469)) (lf 55531042054213) (lf 6376054863)) (node (node (lf 10805780629) (lf 12214902838) (lf 10805780629) (lf 10805780629)) (lf 31339638579221) (lf 129206509478091) (lf 6644359207)) (node (node (lf 53330676293663) (lf 11275477032) (lf 53330676293663) (lf 53330676293663)) (lf 136901614182553) (lf 8265082710607389065360) (lf 132507057823949))) (node (node (node (lf 7379454313395251101828) (lf 141304224653501) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 252227970163589128) (lf 131953610063926) (lf 252227970163589128) (lf 252227970163589128)) (lf 292768064666533936) (lf 68725987057755)) (node (node (lf 117108525670547) (lf 3244337) (lf 117108525670547) (lf 117108525670547)) (node (lf 7449468967) (lf 16644915306) (lf 7449468967) (lf 7449468967)) (lf 8412634141899923931268) (lf 53332555735073)) (node (node (lf 837756402579759250) (lf 15301910628) (lf 837756402579759250) (lf 837756402579759250)) (lf 1499191) (lf 7315628109) (lf 136904835670185)) (node (node (lf 8264866511433774596240) (lf 14630920282) (lf 8264866511433774596240) (lf 8264866511433774596240)) (lf 35738222026781) (lf 51132995624981) (lf 7584211023))) (node (node (node (lf 9961593105864873607174) (lf 1157561459784024256) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 8560081976655523119240) (lf 117660629778496) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 141300197728441) (lf 123709890978005)) (node (node (lf 47832446984211) (lf 3211591) (lf 47832446984211) (lf 47832446984211)) (lf 62125695688745) (lf 118211393167559) (lf 17248821469)) (node (node (lf 12684861595) (lf 11275395112) (lf 12684861595) (lf 12684861595)) (lf 31339772813353) (lf 5302214727) (lf 495454789460115498)) (node (node (lf 29139809902627) (lf 102264782405656) (lf 29139809902627) (lf 29139809902627)) (lf 106115557187757) (lf 51682885550102) (lf 62129722499121)))) (node (node (node (node (lf 1597603) (lf 9445818464106941382832) (lf 1597603) (lf 1597603)) (node (lf 8412490009117514285188) (lf 123156577386536) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 1564735) (lf 14295834777)) (node (node (lf 1204243) (lf 3244303) (lf 1204243) (lf 1204243)) (node (lf 3288703019) (lf 125358553464916) (lf 3288703019) (lf 3288703019)) (lf 3615931174303144902723) (lf 6510338139)) (node (node (lf 31337759301641) (lf 1105925) (lf 31337759301641) (lf 31337759301641)) (lf 3691421747) (lf 15638077641) (lf 59380406698020)) (node (node (lf 12819112095) (lf 15301927012) (lf 12819112095) (lf 12819112095)) (lf 101717107875993) (lf 62128917192781) (lf 110016382146554406048989228))) (node (node (node (lf 1122439) (lf 1794235) (lf 1122439) (lf 1122439)) (node (lf 100617059360931) (lf 131953475846196) (lf 100617059360931) (lf 100617059360931)) (lf 106115691405487) (lf 50033349713947)) (node (node (lf 29138736029715) (lf 3211553) (lf 29138736029715) (lf 29138736029715)) (node (lf 12684992677) (lf 16644784218) (lf 12684992677) (lf 12684992677)) (lf 97926681115943859833552900) (lf 123710025195679)) (node (node (lf 6789122479188201341064) (lf 12885991488) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 33538930286613) (lf 120410416439491) (lf 6577242150)) (node (node (lf 53330676293657) (lf 12215001142) (lf 53330676293657) (lf 53330676293657)) (lf 33539064422427) (lf 8855446076609772716176) (lf 139104127590605))) (node (node (node (lf 1417361) (lf 141304224751809) (lf 1417361) (lf 1417361)) (node (lf 128104447402149) (lf 109963645616186) (lf 128104447402149) (lf 128104447402149)) (lf 292766964886405152) (lf 51133398294557)) (node (node (lf 117110136316053) (lf 3211577) (lf 117110136316053) (lf 117110136316053)) (node (lf 12819243183) (lf 16913465468) (lf 12819243183) (lf 12819243183)) (lf 1630279) (lf 53332622835744)) (node (node (lf 2214830107) (lf 16107217008) (lf 2214830107) (lf 2214830107)) (lf 252231819058266134) (lf 15906480331) (lf 1117024664621220008)) (node (node (lf 3422855203) (lf 15302008932) (lf 3422855203) (lf 3422855203)) (lf 68723570860085) (lf 414377900465750036) (lf 7449960495))) (node (node (node (lf 1302663) (lf 3219847) (lf 1302663) (lf 1302663)) (node (lf 1400875) (lf 128655746220096) (lf 1400875) (lf 1400875)) (lf 106115288670369) (lf 121510733455565)) (node (node (lf 100615582834835) (lf 3260747) (lf 100615582834835) (lf 100615582834835)) (lf 62126769446957) (lf 963883583378350214) (lf 15101206689)) (node (node (lf 14832378013) (lf 12214919222) (lf 14832378013) (lf 14832378013)) (lf 31339772715033) (lf 4058707078566841499718) (lf 62129722712165)) (node (node (lf 55528357437477) (lf 117657945423896) (lf 55528357437477) (lf 55528357437477)) (lf 103916399665309) (lf 122609976533143) (lf 62129655382064))))) (node (node (node (node (node (lf 548883) (lf 132507192074417) (lf 548883) (lf 548883)) (node (lf 88255274414894044026257412) (lf 131951596797976) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (lf 106115557138589) (lf 14430150809)) (node (node (lf 1695919) (lf 3178761) (lf 1695919) (lf 1695919)) (node (lf 58827831861283) (lf 117661166649416) (lf 58827831861283) (lf 58827831861283)) (lf 9445602264933327044768) (lf 123709890928797)) (node (node (lf 100615985488019) (lf 3162451) (lf 100615985488019) (lf 100615985488019)) (lf 106114751783085) (lf 360328107062231048) (lf 6778806307)) (node (node (lf 1302559) (lf 13422362631) (lf 1302559) (lf 1302559)) (lf 11511056563710617616408) (lf 13893198023) (lf 59930565189709))) (node (node (node (lf 303109) (lf 6577340466) (lf 303109) (lf 303109)) (node (lf 30239724216359) (lf 138549740404776) (lf 30239724216359) (lf 30239724216359)) (lf 4362592311) (lf 16711753881)) (node (node (lf 1812127763) (lf 3277077) (lf 1812127763) (lf 1812127763)) (node (lf 4094042157) (lf 119861129461846) (lf 4094042157) (lf 4094042157)) (lf 1613893) (lf 6510338127)) (node (node (lf 252219172996694024) (lf 10200743941) (lf 252219172996694024) (lf 252219172996694024)) (lf 3691405347) (lf 58829174300739) (lf 128108474179749)) (node (node (lf 12819095703) (lf 2031623) (lf 12819095703) (lf 12819095703)) (lf 136902151184565) (lf 123709085573325) (lf 139104396091627))) (node (node (node (lf 40134926082057) (lf 8389492796) (lf 40134926082057) (lf 40134926082057)) (node (lf 22542605918217) (lf 109963377180726) (lf 22542605918217) (lf 22542605918217)) (lf 105015911309471) (lf 423388398255423514)) (node (node (lf 46732801155093) (lf 3326245) (lf 46732801155093) (lf 46732801155093)) (node (lf 3288719403) (lf 16644833376) (lf 3288719403) (lf 3288719403)) (lf 125907840311491) (lf 1008928926708973774)) (node (node (lf 50031738707987) (lf 14362001413) (lf 50031738707987) (lf 50031738707987)) (lf 270246767524872212) (lf 5167996997) (lf 132506789388457)) (node (node (lf 123705863954589) (lf 13422362641) (lf 123705863954589) (lf 123705863954589)) (lf 270248416591036442) (lf 6107619411) (lf 7584211051))) (node (node (node (lf 1679517) (lf 141303956250817) (lf 1679517) (lf 1679517)) (node (lf 101716705222821) (lf 125356808634426) (lf 101716705222821) (lf 101716705222821)) (lf 106115691389105) (lf 53332555767837)) (node (node (lf 1237015) (lf 3309885) (lf 1237015) (lf 1237015)) (lf 12819226791) (lf 5302198343) (lf 123710025212065)) (node (node (lf 4093911069) (lf 139271) (lf 4093911069) (lf 4093911069)) (lf 104465954168998) (lf 15906480325) (lf 59930565173291)) (node (node (lf 6644129827) (lf 2031633) (lf 6644129827) (lf 6644129827)) (lf 68723839311925) (lf 121510330671253) (lf 132507192090831)))) (node (node (node (node (lf 1335429) (lf 141303419314385) (lf 1335429) (lf 1335429)) (node (lf 125905692565667) (lf 100066832859176) (lf 125905692565667) (lf 125905692565667)) (lf 139100905971885) (lf 16711868617)) (node (node (lf 270353) (lf 3195149) (lf 270353) (lf 270353)) (node (lf 102815948431523) (lf 128656283091016) (lf 102815948431523) (lf 102815948431523)) (lf 5033730115) (lf 139103053717661)) (node (node (lf 7895918115861830975622) (lf 3318163) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 106114751766697) (lf 43985364615176) (lf 7181459523)) (node (node (lf 4228112411) (lf 14362001415) (lf 4228112411) (lf 4228112411)) (lf 106115288719541) (lf 8781650092566125297862) (lf 68727060930661))) (node (node (node (lf 1351813) (lf 16712016057) (lf 1351813) (lf 1351813)) (node (lf 3154436131) (lf 109963242962996) (lf 3154436131) (lf 3154436131)) (lf 34638576148511) (lf 1117015867253129368)) (node (node (lf 5570256915) (lf 3227927) (lf 5570256915) (lf 5570256915)) (node (lf 7315365933) (lf 131955757547606) (lf 7315365933) (lf 7315365933)) (lf 55531042021443) (lf 52232909938719)) (node (node (lf 10805780631) (lf 12080021509) (lf 10805780631) (lf 10805780631)) (lf 92484965266054652776169490) (lf 12175328513094859710530) (lf 127558718357668)) (node (node (lf 1318945) (lf 10200743953) (lf 1318945) (lf 1318945)) (lf 106115288604825) (lf 132505178579145) (lf 130307900350669))) (node (node (node (lf 110512261243017) (lf 17249050861) (lf 110512261243017) (lf 110512261243017)) (node (lf 2066251531580122365960) (lf 123157516910646) (lf 2066251531580122365960) (lf 2066251531580122365960)) (lf 860289795624386718) (lf 1810525)) (node (node (lf 83418980840616371454885892) (lf 3260715) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 3154468903) (lf 16644866148) (lf 3154468903) (lf 3154468903)) (lf 125908377215173) (lf 1843297)) (node (node (lf 120407194837147) (lf 15033171973) (lf 120407194837147) (lf 120407194837147)) (lf 101167217803412) (lf 7315529805) (lf 136905372803273)) (node (node (lf 123708011454621) (lf 14362001425) (lf 123708011454621) (lf 123708011454621)) (lf 1548349) (lf 6107586579) (lf 925807))) (node (node (node (lf 385055) (lf 1157563659344281792) (lf 385055) (lf 385055)) (node (lf 128105521225897) (lf 138550948364346) (lf 128105521225897) (lf 128105521225897)) (lf 141300197744817) (lf 68725718556701)) (node (node (lf 47830836387863) (lf 3293509) (lf 47830836387863) (lf 47830836387863)) (lf 1450033) (lf 98530627489893313900199942) (lf 123710025113761)) (node (node (lf 6241624093) (lf 10200743943) (lf 6241624093) (lf 6241624093)) (lf 104465886920854) (lf 5436465227) (lf 495455339820105770)) (node (node (lf 11476983971) (lf 92369177608216) (lf 11476983971) (lf 11476983971)) (lf 68723570810909) (lf 51682885648454) (lf 131957436039342)))) (node (node (node (node (lf 1597575) (lf 9445818464107210014896) (lf 1597575) (lf 1597575)) (node (lf 125906229469349) (lf 116559507521576) (lf 125906229469349) (lf 125906229469349)) (lf 9298023808194401697948) (lf 16711950549)) (node (node (lf 1319057) (lf 3326221) (lf 1319057) (lf 1319057)) (node (lf 1053944579064430763) (lf 117661971955796) (lf 1053944579064430763) (lf 1053944579064430763)) (lf 5570617411) (lf 1826911)) (node (node (lf 13745439023113) (lf 3252619) (lf 13745439023113) (lf 13745439023113)) (lf 7084346957107568115856) (lf 128107132035269) (lf 59930162520101)) (node (node (lf 3468267126628559306774) (lf 15033171975) (lf 3468267126628559306774) (lf 3468267126628559306774)) (lf 106115288719529) (lf 62128917192783) (lf 68727060930605))) (node (node (node (lf 188423) (lf 2072763) (lf 188423) (lf 188423)) (node (lf 96218610196643) (lf 123157382692916) (lf 96218610196643) (lf 96218610196643)) (lf 4228309039) (lf 51133398278219)) (node (node (lf 10403111059) (lf 3244315) (lf 10403111059) (lf 10403111059)) (node (lf 12684992683) (lf 125358956118106) (lf 12684992683) (lf 12684992683)) (lf 55531042086981) (lf 6376054815)) (node (node (lf 10268876937) (lf 12482723845) (lf 10268876937) (lf 10268876937)) (lf 33538661834789) (lf 120410282221763) (lf 7382777926)) (node (node (lf 35736342732825) (lf 12080021521) (lf 35736342732825) (lf 35736342732825)) (lf 1531963) (lf 8855378520966094717072) (lf 132507057823917))) (node (node (node (lf 630829) (lf 1153060608667254972) (lf 630829) (lf 630829)) (node (lf 252227970163572744) (lf 16644489270) (lf 252227970163572744) (lf 252227970163572744)) (lf 292768064666533920) (lf 53332555816989)) (node (node (lf 117110136283283) (lf 3309873) (lf 117110136283283) (lf 117110136283283)) (node (lf 4058562945784431853606) (lf 138554169589866) (lf 4058562945784431853606) (lf 4058562945784431853606)) (lf 8412670170696942895236) (lf 53332622934096)) (node (node (lf 981871590655615122) (lf 15704342533) (lf 981871590655615122) (lf 981871590655615122)) (lf 31339772698647) (lf 14027432139) (lf 1117024664621449416)) (node (node (lf 1335331) (lf 15033171985) (lf 1335331) (lf 1335331)) (lf 68723839311931) (lf 50583239802948) (lf 7584210991))) (node (node (node (lf 1302673) (lf 3162371) (lf 1302673) (lf 1302673)) (node (lf 8560118005452542083208) (lf 119859653066816) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 106115557105825) (lf 123709890977997)) (node (node (lf 47832447049751) (lf 3342663) (lf 47832447049751) (lf 47832447049751)) (lf 62126769446959) (lf 118211393151171) (lf 15101304993)) (node (node (lf 14832345243) (lf 12080021511) (lf 14832345243) (lf 14832345243)) (lf 31339772813337) (lf 6375989323) (lf 15906726091)) (node (node (lf 55528088969251) (lf 105563317338136) (lf 55528088969251) (lf 55528088969251)) (lf 106115557187741) (lf 423386199232135190) (lf 62129789829200)))) (node (node (node (node (lf 873787397950718084) (lf 9445818463007429755056) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 8412526040113556504708) (lf 125355600674856) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 35738356244535) (lf 16711852185)) (node (node (lf 1543675923) (lf 3260687) (lf 1543675923) (lf 1543675923)) (node (lf 3020251173) (lf 128657088397396) (lf 3020251173) (lf 3020251173)) (lf 13356277955) (lf 53332690034719)) (node (node (lf 18143619751945) (lf 1089543) (lf 18143619751945) (lf 18143619751945)) (lf 3959857203) (lf 8560226109437932765320) (lf 55531914428452)) (node (node (lf 14966595743) (lf 15704342535) (lf 14966595743) (lf 14966595743)) (lf 136901614297257) (lf 62128917192777) (lf 110016824881924623630434348))) (node (node (node (lf 1237127) (lf 138554170359994) (lf 1237127) (lf 1237127)) (node (lf 783718705347707014) (lf 16644472884) (lf 783718705347707014) (lf 783718705347707014)) (lf 106115691405471) (lf 423388948615282762)) (node (node (lf 46730922074131) (lf 3277089) (lf 46730922074131) (lf 46730922074131)) (node (lf 15906218149) (lf 138553095848026) (lf 15906218149) (lf 15906218149)) (lf 112713432342723) (lf 123710025162959)) (node (node (lf 1269787) (lf 13422362629) (lf 1269787) (lf 1269787)) (lf 270246767524986916) (lf 129206509461699) (lf 7382548518)) (node (node (lf 87045020344130017658339344) (lf 12482723857) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (lf 32439015923739) (lf 5839167571) (lf 139104127590573))) (node (node (node (lf 1679505) (lf 141304224686305) (lf 1679505) (lf 1679505)) (node (lf 101716705222823) (lf 116560715481146) (lf 101716705222823) (lf 101716705222823)) (lf 106115691421881) (lf 68725718605901)) (node (node (lf 117110136348821) (lf 3227961) (lf 117110136348821) (lf 117110136348821)) (lf 16040468655) (lf 43435608825923) (lf 53332488618016)) (node (node (lf 1946378261) (lf 2031621) (lf 1946378261) (lf 1946378261)) (lf 279253416822489110) (lf 14027432133) (lf 1925227)) (node (node (lf 6644080675) (lf 15704342545) (lf 6644080675) (lf 6644080675)) (lf 68723570860077) (lf 50583239688212) (lf 7449960527))) (node (node (node (lf 1433735) (lf 3227907) (lf 1433735) (lf 1433735)) (node (lf 32438747504683) (lf 131954281152576) (lf 32438747504683) (lf 32438747504683)) (lf 7121298999747529801888) (lf 139103053766869)) (node (node (lf 118207768879251) (lf 3342667) (lf 118207768879251) (lf 118207768879251)) (lf 62126769446953) (lf 963883583311200390) (lf 9445746397716005126304)) (node (node (lf 12684861589) (lf 12482723847) (lf 12684861589) (lf 12684861589)) (lf 35737953542185) (lf 14027448523) (lf 68727060930667)) (node (node (lf 55528894308389) (lf 119856968712216) (lf 55528894308389) (lf 55528894308389)) (lf 139100906021045) (lf 122060220711062) (lf 132507192107241))))) (node (node (node (node (node (lf 548899) (lf 132507057856721) (lf 548899) (lf 548899)) (node (lf 99517145063587) (lf 16644243480) (lf 99517145063587) (lf 99517145063587)) (lf 139101174472885) (lf 15101255881)) (node (node (lf 927837191354318982) (lf 3211529) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 10994520702001000833058) (lf 119860189937736) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 9445602263833815416992) (lf 139103322218701)) (node (node (lf 118209782145171) (lf 3277139) (lf 118209782145171) (lf 118209782145171)) (lf 106114751783081) (lf 360328107062231048) (lf 876643)) (node (node (lf 2214846491) (lf 13422878792) (lf 2214846491) (lf 2214846491)) (lf 11511025036863824265240) (lf 16040714443) (lf 59930565189677))) (node (node (node (lf 565253) (lf 17249018089) (lf 565253) (lf 565253)) (node (lf 3154452519) (lf 100067638165556) (lf 3154452519) (lf 3154452519)) (lf 4362592303) (lf 1117015867253227720)) (node (node (lf 3422740499) (lf 3326229) (lf 3422740499) (lf 3422740499)) (node (lf 7315267629) (lf 123159664394326) (lf 7315267629) (lf 7315267629)) (lf 46734143692867) (lf 6510338079)) (node (node (lf 252219172996677640) (lf 10201636888) (lf 252219172996677640) (lf 252219172996677640)) (lf 3691405331) (lf 58829979639883) (lf 130307497435301)) (node (node (lf 14966579351) (lf 2031751) (lf 14966579351) (lf 14966579351)) (lf 101716973658265) (lf 132505178595533) (lf 132507057873101))) (node (node (node (lf 79790579942186610048679940) (lf 8389361724) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 31339370061863) (lf 116560447045686) (lf 31339370061863) (lf 31339370061863)) (lf 864796144299327662) (lf 14967087323)) (node (node (lf 46732801187861) (lf 3227943) (lf 46732801187861) (lf 46732801187861)) (node (lf 3288719399) (lf 138553498501216) (lf 3288719399) (lf 3288719399)) (lf 125908377182403) (lf 1008928926708973726)) (node (node (lf 10404224882845128286226) (lf 14362386518) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 103915996881045) (lf 7315497035) (lf 136904835899593)) (node (node (lf 106113677910169) (lf 13422960712) (lf 106113677910169) (lf 106113677910169)) (lf 279255615845777434) (lf 5839151171) (lf 7584211051))) (node (node (node (lf 1679533) (lf 141303956119745) (lf 1679533) (lf 1679533)) (node (lf 97318121808009) (lf 128655343566906) (lf 97318121808009) (lf 97318121808009)) (lf 106115691389089) (lf 68725987057741)) (node (node (lf 30238247673875) (lf 3350935) (lf 30238247673875) (lf 30238247673875)) (lf 16040452263) (lf 5839069255) (lf 15101321425)) (node (node (lf 6241394717) (lf 1187847) (lf 6241394717) (lf 6241394717)) (lf 104465954168982) (lf 15906611405) (lf 59930564976683)) (node (node (lf 3615787041520735256611) (lf 2031761) (lf 3615787041520735256611) (lf 3615787041520735256611)) (lf 68723839311917) (lf 120960574849172) (lf 132507192090799)))) (node (node (node (node (lf 1597573) (lf 141303419314353) (lf 1597573) (lf 1597573)) (node (lf 125906229436579) (lf 102265856147496) (lf 125906229436579) (lf 125906229436579)) (lf 139100905971869) (lf 14430052505)) (node (node (lf 401425) (lf 3244301) (lf 401425) (lf 401425)) (node (lf 102816082649251) (lf 131954818023496) (lf 102816082649251) (lf 102816082649251)) (lf 5570601027) (lf 8265136760400524181660)) (node (node (lf 7896026205551422750854) (lf 3309933) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 132503030833321) (lf 128106595147973) (lf 7181459491)) (node (node (lf 6375596059) (lf 14362402902) (lf 6375596059) (lf 6375596059)) (lf 101717107974313) (lf 1712209) (lf 62129722662989))) (node (node (node (lf 1613957) (lf 140754200363192) (lf 1613957) (lf 1613957)) (node (lf 3691307043) (lf 116560312827956) (lf 3691307043) (lf 3691307043)) (lf 4228341815) (lf 1117015867118911640)) (node (node (lf 3025491222364862709779) (lf 3277079) (lf 3025491222364862709779) (lf 3025491222364862709779)) (node (lf 3984766962290204688420) (lf 16644751446) (lf 3984766962290204688420) (lf 3984766962290204688420)) (lf 46734412161093) (lf 6376087631)) (node (node (lf 10268893321) (lf 12080685108) (lf 10268893321) (lf 10268893321)) (lf 1482805) (lf 113813212455107) (lf 129757741613220)) (node (node (lf 35736342749209) (lf 10201735192) (lf 35736342749209) (lf 35736342749209)) (lf 136902151184553) (lf 132506252353741) (lf 130307900350637))) (node (node (node (lf 6198790635083801870468) (lf 16980484285) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 252227970163589156) (lf 125356540198966) (lf 252227970163589156) (lf 252227970163589156)) (lf 1581121) (lf 53332555817045)) (node (node (lf 99516071190675) (lf 3309867) (lf 99516071190675) (lf 99516071190675)) (node (lf 4228243499) (lf 138553766936676) (lf 4228243499) (lf 4228243499)) (lf 125908377247941) (lf 53332690051105)) (node (node (lf 120407060603027) (lf 15033475168) (lf 120407060603027) (lf 120407060603027)) (lf 103366241058964) (lf 6241755205) (lf 136905372803241)) (node (node (lf 123708011454617) (lf 14362484822) (lf 123708011454617) (lf 123708011454617)) (lf 35738222026805) (lf 102157552558725185994768402) (lf 7584211023))) (node (node (node (lf 647199) (lf 1157563659344150720) (lf 647199) (lf 647199)) (node (lf 6789194545579406164104) (lf 109964048269376) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 106115557171377) (lf 105180088500219139439820828)) (node (node (lf 47832447000599) (lf 3342661) (lf 47832447000599) (lf 47832447000599)) (lf 26941189365801) (lf 113812943986883) (lf 141302345490593)) (node (node (lf 10805813403) (lf 10201653272) (lf 10805813403) (lf 10805813403)) (lf 1515577) (lf 5436465223) (lf 495455339819909162)) (node (node (lf 93469629776035) (lf 98966247473176) (lf 93469629776035) (lf 93469629776035)) (lf 95507501207548606221221916) (lf 51682885648406) (lf 131407344681134)))) (node (node (node (node (lf 1335443) (lf 8892402629997261095088) (lf 1335443) (lf 1335443)) (node (lf 125906229502117) (lf 117659019165736) (lf 125906229502117) (lf 125906229502117)) (lf 9298023808194401632412) (lf 15101239449)) (node (node (lf 1450129) (lf 3162383) (lf 1450129) (lf 1450129)) (node (lf 1053944579064422562) (lf 119860995244116) (lf 1053944579064422562) (lf 1053944579064422562)) (lf 6644359235) (lf 53332690034775)) (node (node (lf 31337759301653) (lf 3187075) (lf 31337759301653) (lf 31337759301653)) (lf 8855234388183685070992) (lf 15638012101) (lf 59930162274341)) (node (node (lf 10805829787) (lf 15033491552) (lf 10805829787) (lf 10805829787)) (lf 106115288719513) (lf 53331750395977) (lf 68726792429645))) (node (node (node (lf 319495) (lf 1925339) (lf 319495) (lf 319495)) (node (lf 100616656707747) (lf 125356405981236) (lf 100616656707747) (lf 100616656707747)) (lf 4228309023) (lf 51133398278171)) (node (node (lf 84672462880915) (lf 3277083) (lf 84672462880915) (lf 84672462880915)) (node (lf 11879686309) (lf 128657491050586) (lf 11879686309) (lf 11879686309)) (lf 97926090784102505085681668) (lf 123710025195735)) (node (node (lf 12416393365) (lf 12483338298) (lf 12416393365) (lf 12416393365)) (lf 33538661834773) (lf 129206375243971) (lf 7382777894)) (node (node (lf 53328528777241) (lf 12080783412) (lf 53328528777241) (lf 53328528777241)) (lf 33539064487979) (lf 8855446076609906966672) (lf 139104396091597))) (node (node (node (lf 9887797121271134814212) (lf 141304224751857) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 97318121824421) (lf 138550679928886) (lf 97318121824421) (lf 97318121824421)) (lf 292768064666468384) (lf 51133398294605)) (node (node (lf 99516339658901) (lf 3162419) (lf 99516339658901) (lf 99516339658901)) (node (lf 11879702699) (lf 16644964464) (lf 11879702699) (lf 11879702699)) (lf 8412670172895966150788) (lf 53332622934048)) (node (node (lf 981886983952629915) (lf 15704563818) (lf 981886983952629915) (lf 981886983952629915)) (lf 279253966913945638) (lf 13758980293) (lf 1080992018976014504)) (node (node (lf 2617548835) (lf 15033573472) (lf 2617548835) (lf 2617548835)) (lf 33539064504365) (lf 50583239802900) (lf 909419))) (node (node (node (lf 1433745) (lf 3187075) (lf 1433745) (lf 1433745)) (node (lf 8560118009301034123400) (lf 123158187999296) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 141300197728433) (lf 139103322218715)) (node (node (lf 84022336846697872777953286) (lf 3162443) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 35737416605737) (lf 927851487757353094) (lf 123709890896033)) (node (node (lf 10805813397) (lf 12080701492) (lf 10805813397) (lf 10805813397)) (lf 35737953558569) (lf 6375989319) (lf 1071986469458493610)) (node (node (lf 55528894275619) (lf 109961363914776) (lf 55528894275619) (lf 55528894275619)) (lf 139101174472891) (lf 14967038103) (lf 62129789829168)))) (node (node (node (node (lf 1089541) (lf 811091) (lf 1089541) (lf 1089541)) (node (lf 1368103) (lf 128654135607336) (lf 1368103) (lf 1368103)) (lf 4362592315) (lf 16711950537)) (node (node (lf 1812111379) (lf 3178773) (lf 1812111379) (lf 1812111379)) (node (lf 4094009387) (lf 131955623329876) (lf 4094009387) (lf 4094009387)) (lf 13624713411) (lf 53332690001999)) (node (node (lf 144128933447761928) (lf 1187845) (lf 144128933447761928) (lf 144128933447761928)) (lf 3557187619) (lf 1663051) (lf 59380406452260)) (node (node (lf 10671579287) (lf 15704580202) (lf 10671579287) (lf 10671579287)) (lf 136901614297241) (lf 101553310987325458780586000) (lf 110016824868412175078228012))) (node (node (node (lf 1368199) (lf 2072701) (lf 1368199) (lf 1368199)) (node (lf 819750800901554310) (lf 138550545711156) (lf 819750800901554310) (lf 819750800901554310)) (lf 106115691372719) (lf 423388948615282714)) (node (node (lf 46732801122323) (lf 3178789) (lf 46732801122323) (lf 46732801122323)) (node (lf 15906349229) (lf 125359358771296) (lf 15906349229) (lf 15906349229)) (lf 117111478853827) (lf 123710025162911)) (node (node (lf 50031738724379) (lf 13422862408) (lf 50031738724379) (lf 50031738724379)) (lf 270246767524986900) (lf 1053955576194228418) (lf 60479716769830)) (node (node (lf 87046200935750735069642768) (lf 12483436602) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (lf 279256166205636650) (lf 6107603027) (lf 9298240007368015970476))) (node (node (node (lf 1417349) (lf 141304224686273) (lf 1417349) (lf 1417349)) (node (lf 97318121824393) (lf 117660227125306) (lf 97318121824393) (lf 97318121824393)) (lf 106115691421873) (lf 68725718605853)) (node (node (lf 6641530511650192507012) (lf 3277113) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 11745452199) (lf 47833655337027) (lf 15101321437)) (node (node (lf 4093878299) (lf 2031749) (lf 4093878299) (lf 4093878299)) (lf 105015777091735) (lf 14832771277) (lf 61030211084363)) (node (node (lf 2886000675) (lf 15704662122) (lf 2886000675) (lf 2886000675)) (lf 68723570860061) (lf 14832804037) (lf 7449960495))) (node (node (node (lf 1695879) (lf 3260675) (lf 1695879) (lf 1695879)) (node (lf 58827831877675) (lf 16644571200) (lf 58827831877675) (lf 58827831877675)) (lf 9445602264933595545776) (lf 121510733455517)) (node (node (lf 100615985504407) (lf 3178833) (lf 100615985504407) (lf 100615985504407)) (lf 91880723694654925561987088) (lf 1646665) (lf 827491)) (node (node (lf 14832345237) (lf 12483354682) (lf 14832345237) (lf 14832345237)) (lf 35737953542169) (lf 14027448519) (lf 62129722712141)) (node (node (lf 55528894341157) (lf 123155503644696) (lf 55528894341157) (lf 55528894341157)) (lf 139100906021037) (lf 15101255893) (lf 141303419363565))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 132507057856689) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 125905424130211) (lf 138548666662936) (lf 125905424130211) (lf 125905424130211)) (lf 139101174472877) (lf 16711950551)) (node (node (lf 1187857) (lf 3326217) (lf 1187857) (lf 1187857)) (node (lf 10994736874783114616866) (lf 123158724870216) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 1597507) (lf 139103322218653)) (node (node (lf 118209782210711) (lf 3277149) (lf 118209782210711) (lf 118209782210711)) (lf 132503030849705) (lf 40136872591368) (lf 811075)) (node (node (lf 2214846487) (lf 14227767303) (lf 2214846487) (lf 2214846487)) (lf 11511056563710617518104) (lf 16040714439) (lf 68726792478797))) (node (node (node (lf 1122437) (lf 141303956185273) (lf 1122437) (lf 1122437)) (node (lf 3691323431) (lf 102266661453876) (lf 3691323431) (lf 3691323431)) (lf 4362592287) (lf 1008923978503880856)) (node (node (lf 5570224147) (lf 3162391) (lf 5570224147) (lf 5570224147)) (node (lf 4094009381) (lf 125358687682646) (lf 4094009381) (lf 4094009381)) (lf 55530236715075) (lf 52232909938767)) (node (node (lf 101715094462613) (lf 11274616837) (lf 101715094462613) (lf 101715094462613)) (lf 3959840803) (lf 58829979607107) (lf 129757943210180)) (node (node (lf 14966841503) (lf 16912449543) (lf 14966841503) (lf 14966841503)) (lf 136901614280873) (lf 132506252353743) (lf 132507057873069))) (node (node (node (lf 79791760533807327459983364) (lf 68726725247036) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 26940786663433) (lf 117659958689846) (lf 26940786663433) (lf 26940786663433)) (lf 864796144299327646) (lf 14967070875)) (node (node (lf 83417800140907063963435012) (lf 3162411) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 4228259887) (lf 128658162139236) (lf 4228259887) (lf 4228259887)) (lf 117111747322053) (lf 1008928926440472734)) (node (node (lf 10404368998033204142098) (lf 14630469637) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 103366442524836) (lf 5436448837) (lf 136904835899561)) (node (node (lf 123708011454623) (lf 14227767313) (lf 123708011454623) (lf 123708011454623)) (lf 12819341499) (lf 5839151123) (lf 62129856929871))) (node (node (node (lf 918828892453732484) (lf 141303419248833) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 128104984289445) (lf 131953878499386) (lf 128104984289445) (lf 128104984289445)) (lf 141300197744825) (lf 68725987057693)) (node (node (lf 47830433718291) (lf 3178821) (lf 47830433718291) (lf 47830433718291)) (lf 16040583343) (lf 5839052867) (lf 17248821471)) (node (node (lf 4093878293) (lf 1105937) (lf 4093878293) (lf 4093878293)) (lf 101167352037526) (lf 8707854109071898132676) (lf 58830516477995)) (node (node (lf 11208532131) (lf 16912449553) (lf 11208532131) (lf 11208532131)) (lf 68723839311901) (lf 1761367) (lf 131957436268750)))) (node (node (node (node (lf 1204359) (lf 132506789224625) (lf 1204359) (lf 1204359)) (node (lf 99517413531813) (lf 105564391079976) (lf 99517413531813) (lf 99517413531813)) (lf 7084401006900703232156) (lf 16711868569)) (node (node (lf 663569) (lf 3260685) (lf 663569) (lf 663569)) (node (lf 837765199746654370) (lf 16644636744) (lf 837765199746654370) (lf 837765199746654370)) (lf 6644342851) (lf 9298154428528259072156)) (node (node (lf 1253401) (lf 3342701) (lf 1253401) (lf 1253401)) (lf 132504104607917) (lf 14027399367) (lf 1876069)) (node (node (lf 6375596055) (lf 14630469639) (lf 6375596055) (lf 6375596055)) (lf 101717107974297) (lf 53331750412361) (lf 62129722662957))) (node (node (node (lf 1105927) (lf 2072811) (lf 1105927) (lf 1105927)) (node (lf 3691372583) (lf 117659824472116) (lf 3691372583) (lf 3691372583)) (lf 4228341807) (lf 1794139)) (node (node (lf 10134659219) (lf 3162395) (lf 10134659219) (lf 10134659219)) (node (lf 11879686315) (lf 138552827412566) (lf 11879686315) (lf 11879686315)) (lf 55530505183301) (lf 6376087583)) (node (node (lf 12416393367) (lf 12214255621) (lf 12416393367) (lf 12416393367)) (lf 31339638579237) (lf 120410416455883) (lf 1062977070777794724)) (node (node (lf 53328528793625) (lf 11274616849) (lf 53328528793625) (lf 53328528793625)) (lf 136902151184537) (lf 132506252353737) (lf 139104396091621))) (node (node (node (lf 7379382255801213173892) (lf 16980353213) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 252224121671548936) (lf 128655075131446) (lf 252224121671548936) (lf 252224121671548936)) (lf 35737953509409) (lf 53332555817037)) (node (node (lf 99516339626131) (lf 3211569) (lf 99516339626131) (lf 99516339626131)) (node (lf 4228243495) (lf 131957099724906) (lf 4228243495) (lf 4228243495)) (lf 7822338331541218279556) (lf 53332689952801)) (node (node (lf 120409073885339) (lf 15301640197) (lf 120409073885339) (lf 120409073885339)) (lf 846777897163456660) (lf 7315497029) (lf 132506789159081)) (node (node (lf 7084274890716363292816) (lf 14630469649) (lf 7084274890716363292816) (lf 7084274890716363292816)) (lf 35738222026797) (lf 1744981) (lf 7584210991))) (node (node (node (lf 647215) (lf 1157563658807279808) (lf 647215) (lf 647215)) (node (lf 8560118009301034123428) (lf 116561118134336) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 106115557171361) (lf 105181121517887267174711324)) (node (node (lf 47830836371475) (lf 3162439) (lf 47830836371475) (lf 47830836371475)) (lf 35737416622121) (lf 118210990497987) (lf 15101305041)) (node (node (lf 10537361557) (lf 11274616839) (lf 10537361557) (lf 10537361557)) (lf 35737953558581) (lf 6376005711) (lf 486447590205374506)) (node (node (lf 1351717) (lf 100065759117336) (lf 1351717) (lf 1351717)) (lf 106115557187765) (lf 47834259308566) (lf 1974385)))) (node (node (node (node (lf 1597587) (lf 9445818464107209818288) (lf 1597587) (lf 1597587)) (node (lf 6641602578041397330052) (lf 119858042454056) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 9298010295745849426076) (lf 16711852233)) (node (node (lf 1712273) (lf 3211535) (lf 1712273) (lf 1712273)) (node (lf 1417261) (lf 123159530176596) (lf 1417261) (lf 1417261)) (lf 6644392003) (lf 53332690034767)) (node (node (lf 31338296188951) (lf 3219847) (lf 31338296188951) (lf 31338296188951)) (lf 8855301943827497320592) (lf 13490495625) (lf 59380406698052)) (node (node (lf 10805829783) (lf 15301640199) (lf 10805829783) (lf 10805829783)) (lf 136902151184567) (lf 62127843418185) (lf 68726792429613))) (node (node (node (lf 581639) (lf 1925307) (lf 581639) (lf 581639)) (node (lf 100617059377319) (lf 128654940913716) (lf 100617059377319) (lf 100617059377319)) (lf 106115691405495) (lf 51133398212635)) (node (node (lf 1220629) (lf 3178785) (lf 1220629) (lf 1220629)) (node (lf 12685025453) (lf 131956025983066) (lf 12685025453) (lf 12685025453)) (lf 97926681079912863791333380) (lf 123710025195727)) (node (node (lf 12416458905) (lf 12885426181) (lf 12416458905) (lf 12416458905)) (lf 33538930286629) (lf 129207314784459) (lf 60479716769830)) (node (node (lf 53330676293661) (lf 12214255633) (lf 53330676293661) (lf 53330676293661)) (lf 33539064487963) (lf 8855446076609906933904) (lf 139104396091565))) (node (node (node (lf 1286289) (lf 141304224751841) (lf 1286289) (lf 1286289)) (node (lf 92919941079177) (lf 105565599039546) (lf 92919941079177) (lf 92919941079177)) (lf 292768064398032928) (lf 68725718605909)) (node (node (lf 117108525703317) (lf 3178809) (lf 117108525703317) (lf 117108525703317)) (node (lf 11879702695) (lf 138554572243056) (lf 11879702695) (lf 11879702695)) (lf 8412670172896167501956) (lf 436900847076114464)) (node (node (lf 1286173) (lf 16107044869) (lf 1286173) (lf 1286173)) (lf 279253966913945622) (lf 14832738507) (lf 1117020815994978472)) (node (node (lf 2885984291) (lf 15301640209) (lf 2885984291) (lf 2885984291)) (lf 33539064504349) (lf 46734747664404) (lf 7449960527))) (node (node (node (lf 1695889) (lf 3195139) (lf 1695889) (lf 1695889)) (node (lf 8560118009301034107016) (lf 125357211287616) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 141300197728417) (lf 123709890977949)) (node (node (lf 84023517546408279781031942) (lf 3244363) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (lf 62125695672361) (lf 963880284776317062) (lf 17248821457)) (node (node (lf 12684894365) (lf 12214255623) (lf 12684894365) (lf 12684894365)) (lf 35737953558553) (lf 7449862223) (lf 1941613)) (node (node (lf 29140078370853) (lf 116558433779736) (lf 29140078370853) (lf 29140078370853)) (lf 103916399665325) (lf 14430036119) (lf 62129789599792)))) (node (node (node (node (lf 73733) (lf 811059) (lf 73733) (lf 73733)) (node (lf 30239321546787) (lf 131952670539816) (lf 30239321546787) (lf 30239321546787)) (lf 35738356211759) (lf 15101141145)) (node (node (lf 3422724115) (lf 3195157) (lf 3422724115) (lf 3422724115)) (node (lf 7315234859) (lf 16644735060) (lf 7315234859) (lf 7315234859)) (lf 13624729795) (lf 6510338135)) (node (node (lf 252219172996694036) (lf 1089553) (lf 252219172996694036) (lf 252219172996694036)) (lf 3557187603) (lf 58829979623499) (lf 130307766132933)) (node (node (lf 12819095707) (lf 16107044871) (lf 12819095707) (lf 12819095707)) (lf 106115288703145) (lf 101553901283135817486237712) (lf 110016824881924623227781164))) (node (node (node (lf 1630343) (lf 68726792364093) (lf 1630343) (lf 1630343)) (node (lf 1384489) (lf 102266795671606) (lf 1384489) (lf 1384489)) (lf 106115691372703) (lf 423388948615217178)) (node (node (lf 29139004497941) (lf 3227941) (lf 29139004497941) (lf 29139004497941)) (node (lf 8707709976289488486564) (lf 128657893703776) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 125907571876035) (lf 122610245099727)) (node (node (lf 32437673615379) (lf 14227767301) (lf 32437673615379) (lf 32437673615379)) (lf 252230719546621972) (lf 1679437) (lf 136905372803301)) (node (node (lf 87046201075363972919820304) (lf 12885426193) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (lf 279256166205636634) (lf 5704933443) (lf 9298226494919463764140))) (node (node (node (lf 1679493) (lf 141304224555201) (lf 1679493) (lf 1679493)) (node (lf 128104984289447) (lf 119859250413626) (lf 128104984289447) (lf 128104984289447)) (lf 106115691421857) (lf 53332555767885)) (node (node (lf 7822122132367603810436) (lf 3309881) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 12819226795) (lf 4899528771) (lf 123710025212113)) (node (node (lf 6241361947) (lf 16912449541) (lf 6241361947) (lf 6241361947)) (lf 101717107859607) (lf 15906513101) (lf 61030211084331)) (node (node (lf 3422871587) (lf 16107044881) (lf 3422871587) (lf 3422871587)) (lf 35738221977645) (lf 14832803989) (lf 909391))) (node (node (node (lf 1433759) (lf 3293443) (lf 1433759) (lf 1433759)) (node (lf 58827026554915) (lf 138551351017536) (lf 58827026554915) (lf 58827026554915)) (lf 9445602264933595545760) (lf 123709890928845)) (node (node (lf 118208171548823) (lf 3211601) (lf 118208171548823) (lf 118208171548823)) (lf 91882494582086001678942224) (lf 44535120453701) (lf 7181475939)) (node (node (lf 14832607389) (lf 12885426183) (lf 14832607389) (lf 14832607389)) (lf 31339638497305) (lf 14966989007) (lf 62129722712109)) (node (node (lf 88253503491431971867082756) (lf 125354526933016) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 139100906021021) (lf 14430150857) (lf 132507192107217))))))
set_option maxRecDepth 524288 in
private def p2466228 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1dc03a8777174a20945fe4c67872e26e25d2c781174a21544f44c65874e20b2631c5bb0ba931862cd8c5f8f861fca62ec5bd18b719342ea4c5983722e8262bc6ff0e3131562728b4498a70c8457b4c5188460d52627c32106ad313612087f498970f2c624c391068d311e2cd87f8988b0254048839b04ed310e20c842d09020fd44de4c418716121261fc5c317e530f625787169877129c26e8506987317145774c37906627a261ac781108d30ce0768c3188360d5a617c8310d9121ce43989e4985b2754615c661108130a642d8852984f192c25185e4983f089c39c4c1d8b7e17045764c018dfe1e0c259871690e7277437f88730e2e1ddc3c0877913d2307c4f04bef816e0d2a5d2c097012a1ddc3bc8bee911313942f748758f02210a439cc01136207ec4da81f303f207bc4ee86ff12ca24740438057124230744e68ba5138a185c30e8623139227544d684b3095616ec61185d50cc60154444887510e6001c04c80df06960e444dc83251045308e4b2891d010e02ec0608aec984306e40914c1f812e025403b807510aa2ff25d2cc01136212c44e4861b135a010c30989d5094e12bc60e89cd0e2a07ec4da81f303f207bc4ee86ff1842308c4dc8c1f174a0d1c4f483fb137a30961908822983f0e8c60f81b913812e965d288429847186c039896907220d2c1a380d30796042c5b48c23108627a2611c07500e60fec20284489843186c4d6861313aa27340f78965123a021c2e385c3000e27444398875111201540da8c1f068e0f2c421883113d1307e1b68391137203b40914c1d8c1618044e284b11391306e37f8c198ef21c5a60bc1b3017e047a43bc91710ed2bd657a8070980703b42f74c0193ba1bfc60189e10ef21f0c0f7871713ca128c60089c50962272430989d5182b166c3f94c01812e0254048807700ea25a4305875104e209dc28d839b1801304618c8356980707bc6018c1110522792609c7710ed615142944c11812a024413b882513c9303e1d382769807025c04a807700ea300c3bb8bfc981b02fc19e4c0581862daa601c1ef13ba1bfc38b84a31806271425889c9180a2792605c7d513b930263ea8734980f0f342294c05812e025404886010e9a273440c827109ca1f0410e87369807025c04a80910e9e2064138851b0f82087426c8736980308f400c84fa97ff087439a4bfd8fda205a5fdc88900a92fe62dd8bf781861752577c87515dd2fd620c83cb09012fce27285ea97e31e044204bef903627825f6c3e310892fae061833c97d31bfc5f3c78117cb12c438b4be384fa0a0c31e863b027a050c293851f15d923d606181fb06fe0cfa26ac91511e9104e24e855509a91046209806108212e4e2d68b92969f10245a74be18abe156c3934bdf87260d8a5eec56500ce1a1c3df4bdb8ac2133a5eccabd0c0e2a9a5ebcbd5150e181c5414bd58c1618745524bd3939a181c4ea4bd186fe2f3e0218124979b20c45e5c69915712f2628785fa978f16142bd8818978b10141a44bc3862211f25e0c81b05b620425dfc205046609ca5dec7770e4d2eee34a86d49773254c3c0894e976f1f2c5d54bb5875220b25d9c21d06cd2d2e39f8b4a96532ca44ad4bb184262ebe3a18728975b1c145d5c4e50e652ea610987430f421ca25d3c3d3077d2d4e1cf8b5296c300940108b60974b0f2c1a34b5987de0d1a594cb2916b12e8e1ec83be9743166c36c4b29804a007c5b78b28973f170c34a863c96b3250c303894b0c0224fc012802116b12e760dc81249737126c27a4b998f62019a5cbc4cb0e4d2e563da881a97271ec440d4b858f6a2e125c8c7cb171f1bf43994b8d8dfa1f2c39a4b8b886e0d925c4c2fb04a52e1e1718084970b1edc0334b838faa1cf2457c915115d2e06010801f024922c648b88b0965324fc30b8b2896ff13145bec52d09412dee202838b08fd2de6188848296ef0d143964b758f8a2dce3bd87f496e31bf439c4b6f804a00845b54b6d84261d243944b6b8b76175a5b4c39106c92d9e1e9884496cb1eec0334b63875a20b25b0c6610bb52d7e0f4829096bb00940108b2496b70e8c4164b598bb6193433089471062257a5abc38b06c92d5636085fa96a70c442424b51875a0c4413a4b4f880e019a5a6c38d06cd2d2e4a78b498dfa0094011871a968f1c145a2c7d50e652d0e1cf8b4187de2cfe1098346967b19444224b3b89c61cca59cc6fd0e35231648988c4966f216459ac39710592cce18d833e9663008c010833e8aef13a42f585770e652cbe1d18b2d90c620b2595c70510452ca649d84e50a0d2c9e2e186a709d217aa592c5bd0bad2c8e202848496430e441b348cb9222232a58fc31b07b20cea58ec7070b8a208a58dc31906e20cfa58cc4b10e352c5e37e8718962b13342f0834d08062c4e2008066962316f44114b0f86320cf4229811106ad2c361618284961723d448a88e696131cac39485630f66019a583c72b0e52158c2674b058dfe1de43b54b038dfe1e043b44b0181e603c45704aff93fa030c5194afd816e175257dc4ab0e2d2be6076835695ef089c1aa4aeb800e07f45754af5912e2bce02a887990f2222a578c7c30e692bbe439800695db001c575c05510e624544444ae9922a21ca573c78b15cb0f8c4214ae389622a1a570c22d045e2b7e003807110ee245c44b4add912e01c256dc2130e55) (q (ReplayFast.packedGroup 6 0x225c48b888b1ae21e243c380549afb13243974d7b8b5a1bea3d3c7a50f4e019a132c265153d225644a80709af31f2c3fb4d2f89ca34ba6bbc5090a16122425c4d758cce35ce1f588449ae3210c42083eb07d2199402a4d6f817e0fac19e4d6d82d20cf2448c055121622426b5c6a91ad3170c2f54d678ca22a526b2c6f91035157e409855f103134ee175827684cb099469d8b629a8b066c24142659a8a2a4c1328a810e8e1d3454c8a9d1ac713945c84d55863203b46aa4d45875a34ec6a282651502358c69d83ad10662a846a08a991aca181c54b4d658b36359269dc26510c621644328a9d15422a5c69d8a809acb1e2c3f94d63875a27244a087c11ac61f2c54e874d0622204c23e881907e60fc42af80669ac7218c3e58a9c84cb09946b0c3ad153d357e0e584809abb1bf454c48eb891223aa43bc877000d23ae3fa87f305fa151c46984b5121623aa6adc6511979356617e887980aa21e44674d5780aa12d444688e9922623a26a3c82118e509961328a9f1a7f1d444164d378ef22a6a468c04b0271099669b8a451a8e34fc4688a99153e2d04516874910ca188c54b89f71aae356413285170e5535663a489c7127e261c13981ef06e603b434f8319067e0d641ab85f1163a02e421a84e915c1234669f8d37148a2a7c1888a9d09fa08fc4684d5781da087412a8b59145a0c646aac37306b1354e32888409a7f34dc5228d471a7e2d045168d5307962a7c18c87490c4627dc07683731aaa08741ac4d55863209bc0f7833a9aa734dc5228d3f168228b46a3847b03562a7c18c87490c4627dc076837306b2087413a80410245354607689f69a9f1dec4214d3f9a7e2a744318a9e9a7f2a6469b8a4509fa08fc54f88d18f9611344e3893f10b22a843c58d3f11d2244c58b8b8d10861fd4468822f054e0bf26a6c22d0e121cd26a5c5590f7934b63bc8d2c9a931dec54d4d47953e182c5494d3f8f961bf438b8b910fe6151c24484b49a7b06540b681d09a5f34bc3994d379a6e2a4c1c98b8b153e0d8c10e80e31a7a350469f8d45953a350e3a6882c9a831d1c4164d3f87260d8c10e8b8d153134f64318865153a2a5c3e5869f0bda207439a4d3793920e4c5c5810106c62a7c083860b1502181c54b8d37105a218c42c8a9d154234ee41b8d399a2e2a6a69bc82504be120c23e817703a134d629d84a09a671c1454d4d318b862a52697c81d0bdd34b641b8a9a9a57219c2d788189a5313243934b998f662e62477c91511dd349e4178a9a888f0c8421683be888b111c03f84449a4b207c3994d2394322b0453082fb083a1142690c68b0d12019a68fc6850d0e019a68ec69d0db215b42f5447188e211841b14d1b80c601942074d19834e112268bc59b0f8634563bd87f29a270d2c1a3817b01bd344621f80fd06c9343e53283d314f12c1e5838d0d805a1caa685c6fd17c934263a68c649a0f13fc3694b87807a2e1a682c5bd18dd340e39f872e9a030c6c18c8a3e912b245444a4cff893a14f267ecab90c2e2a1267dc029005a179267cc31b06750a765e98831053933c60f78b1699bf1e3c38c4ca98222318a14eccf113c22f4c14e867113aa337c325861b135a32a439f89d9106a2e92654c9e90d3e32a44318c77138133de10e873899eb128c38b4cf1853a185c4e28cdf17a61394678429d93d2337c5e9805700b6192c4e4869119ea188430e89ad138a139414e89e119e333dc678873299ef1f0c671429d8b7631bc4ec8097012a1cfc40d88190eee1e843e089dd0e0a174c2ea88470ed6208c25684a503c20a746114cf590c227845e9864b19c9337e66f89e5139a015c02d86010c0e1a42679c839089133c63828ce299df1c143ea8c9299db20e44de4ceb842609b2674c6fd0f162f92673c0431361339665e8ce3906a2772670c3ab08f5337e4188bd299bb166c66dc1b90db5319e0fd833e9887025404984191886319c2414c0b812e02543e088170f46302a621c0950126310a66cc6fd1045335e43089e499ab13942cd8500998b33144f24cd38e822e5a662c7af012e025442a8c758e7e206a5e9ccc50d9631d45e989e499a320bc3f64ccf8d523202666c4e5171d31d64f2805b00ae3314309868f0c4226b44e489d10b86192c3548bf9136a31d463989b898eb26b4325839118c6213c63a4b23812a024c1d18b2299971d0440d4cc9903e0d52663c35716020d5244cc89900e133164e8805700b61a344ea89e50c2e18044e289cd19871a5461f4cc18b8617b265fc7c1102d313e2168c4e997b1dec4204cbb83de1c6265cc5c318e532de3bb8728996b0f644224cb383de3122574c00715d222da654c097012a32a2658c2270e7532be3c58840995b207c39a4cab8b361f2c3f94ca99036329e3bb8840994b10dc4de4ca38f861c143994ca186320cea64fc0d3069932760fd8b1699371fb440a4c998bea0daa64bc0c3067d325637e8c93844e1cd2648c59b0da5323e25885da991b0c644114c8b83f60cea644c8331379321e02b89210202041406f4c85879a0efa641c227136132062dd8bf298ff0f2c4224c7d83f62ce263dc73f13c2089c63cc2fb04a131de0dc86d498eb02dc0618349136931ce07685ec98e30bec3fa4c6f8962174a636c5bb0ba531ae34a86d2974b277443986ff18d227845d2871898d31bfc5fec7790e312e964ee8097012a) (ReplayFast.packedGroup 6 0x151c6ed4de586e22bda6f1c31b104537862e18dd29bbf16ec6e94dd19b7e37445308a5b126625ec5318a2714be297432685bd0ba6318c31e84ab018a02f42f686fd0312208c0a2831d10f622ca6eec785055937661ce882c9ba336fc6e88a2d141228cc51a892b12e626cc5188a2f0c9a16f42e9863d0c7612cc255813d028617ac2b886fd10460c9c43d88f7111a14ac3c289709ba30c6c6e88a9915262a542e18cd89ba30c6c6df8dd1129e265c55e8aa7156619342e188230ba6318c31d848f017a150c6ec8ddb896e239c3848aee9bb3341c2f54dd1863637442de8cd89baf06ec6eac8811175231e0dd852b118e22ea6e9c31b19b1374618d8abb154616ec4118dcf8dfe37364178ab49b970c6c411833f19f21c0438180c5017a0f545778bfb1b93197c6e3c4b30ba53716295887b11ed370e54b8a950d2a2a4a458c8b115b937061e689849b7f36f455886a9154936f634c869f154536ee5e68ac29b730c841aa4db79586194455c4db592b62b0c4d189e315aa281436a86d3036a06bc6d9c5990b262bd26d8c0db08060d226d7c0ed0be136b65278781149936ae0cd81d09b532e640338da7899a1cb26d2ca031a2e27d2604c7051811368e20e842d1481368650e8abf140229e40dc838108a5367e3e187689b3b1bf43c087169b371bfc38b4d8f9b1e2b3c3c08ac89a1b00ac6864d998b36010c2844d9780fe1b1a362c02b00520d2a361c6c501021b0a6cac1a50215364e3e18abe80a302440284d919b22282c1bb89ea9b230e041ba89ee9b1f1dec3c58ac69b1b27ec0768a4893532a8c3288aa492eb25d44d488409b0b04141b249a990860f6451986511461264600a8990934b32d4420878b14692686031815092fb07a44be499d93da0e74512499983f62c7a4caca4d073a27fa4c8c0d3131b0d2c1a482b9043126262cd8c9109ca199433385f10db22fec0c3889492eb25d4420498586360dec645498183720e0422c497d8562085a4bcc32108360dd457b497594c2194452f497183f22c5a4b6c3191b09006e4ac801a92d325144bc4967928225d24b0c93912e12556498896c924325844b44919929a259a48bc95d123124564aa8916922724f448a4911925a244a485c925122124164a8890a920724a448248f9926a240a472c94911f1236e49088e491ab247c46d4039804e00e2017c91b005d021600e88d480a3009c028404d804e0132027c027009d011e0448046808b0224022404981120122023c031008d01160188044809300c4024401380260212008c0110109003e00780848037268400d4979931a006a4bac989003525c64c0801a92db25e400d49699352006a4b3c995003524664d2801a922f267400d4915930a006a489c975003524464b6801a9217266400d490592e2006a481c97d003523e64c8801a91cb25a400d48db92ce006a03dc07b003501e603c801a807b00f400d40398072006a017c02f0035235648c801a80fb01f400d403b8076006a02ac8e500a9001e472800691872394461488791ca221a452c8e5114921fe485887e80e3244403848819222220243ec91110f9231e48888f890f7244c43d48bf9226236a455c913117d229e48988aa9143244c450489f922e227a447c915111d0cae48a832a913724544634893922a229a2e6c9050b99223e48185cc865723541954071913601c202ac89300a9223644680549103223c02a40079102001a43fc87f000d21f643e800690f721ec0034d8b8dfe2c4258ac02d16292c3e1b98b0e98f70dd463d4b0180662c02570c03515c1305e1be8c169b131f0c5d64b838e0a2e0a6c3c74716c534461ca8d108603023418042ff811a0bfa0ddc08b037506fe04581be837b022c0de40c980420322065c02101950bf604682fc8407008c10141ff804607fa100c023040103de01980f681eb00cc07a4231806a08c2275c03709d512de01284b6896b009425a44b9804a12e22cec08f0b39011e00f8046808b007c022459f811e167a024c01f0091031e01080c697370e8c5ac4b2390b22c8a01fc03f17352f6e0168bda8b6f025c2db44fb807e13ea27bc03f09ed13e601f84f889eb00fc27a44d3805a134a028c03900a116e604b85b88b63025c2d845b5812e16d22d9c0970b65037601480dc81c300a407040df8052037a18ac09506290c4e04a8312839f024c0e7404d80720132027c039009d2c3614c8b0c83a3024c0e8410980760422085c03b0215043601d810c899f00b42674317812a0c5a11ec03d047908ee01e823a89a300b426844d7805a135a10dc02b043508660158218842f00ac10b4d3d812634f267fc55519fd104e01684129b0b207c19181ff0e31360e0dc837d08a5358637d81cd0c5134b60e58484808335840208a9e91d70724242404191d601046a14b418b1215fc40c45819026160440d48eb953a2a7c02083ad11d634fc54048eb80820eb46a08a991a5a1bf43e58717172213fc3f9426598e627da020ca9f04ca119c2358437148a10e420c844d047e26244e3893f10c621644328a9d15422a5c3e588eb15321d1c5a08a2d1b062a042cd87f30eee1c9c39484a3040e142c11e804104e9360e18c860b0c462a4c4fb8d8186e62be2475c7cb171a1bf43c58b17172208bc3f9871710860a9c2cd88ea9aff084413b4d718d522a5244bc16d08fd222e6ba87db00e2))) (q (ReplayFast.packedGroup 6 0x2fdc737c60f140d37e60f881f71839150618d8541153e256c4d189e3157216f43268699104618f431d813d15d3050c0a0830105db125c5f1870d0a3e14943b0887715de2fec56e83d503ee0bb415645418636150434c86a50d462a545748ab31cde37e46e64e6f939e263c4a3831b105a183c305836d13f62a14061833f067a2f440f881f707ae1b345fb85db1b9e12b45fd4df9939e263c4a38745150a1c145a28c091046137c2e08e5a8a83150454a8dcd139e263c4a3831b0c1e182c4fd8a8506fe030c19f833d03e207dc1eb8d2717f62cac6e7c5bf0b822bba693c65f0b292ba66e781fb0c162c6454245418a822ba469385bd0c9a2fdc3078df89cab1cfc5014ae99caa183c3058ae906da0dfc41689f713fe27d439f864d1c2b32445014ae9863639745988e150b7a1934411863d17ee1b54386813d028605044b58ae90375385618d8b3115022cac4c38e149cd316f45954e55883a0f341bd8e548a8315047344e6d8b7a39ae3268c6e9cd30c6c37e88230b7a349a2a0cdc103f60c6c37f88230b7a24fc4e3860f0c1627dc2a08a809c2f0c6c5118a13142e16f470b4e6786362caa732c82f157d398e2e5887a8f371e6c02a890e9cc318045104e5f8ef2318272cc28303c938566f98e149843010c6104e3f9c7e2b0c72c8e3f1795397638585c91045396e112822115bd396671f8ac31c7e0b4c56c8a3b14422ae44f189a312b60c6c1808b2b0bfe2a3c70ac5c90b961c143ea831b18121ccc112822109c621ec70a8aef113210c41df83d707aa2fec72bc64f0b2939562288cf9048230222cac5950da5394e4178a1c9ca320bc53c4e4f83de1ca2726c72b0e4e0aec10b4e4b8f5e2042724cbe10b61391e17d84509c8b0e54721c10106c939061ea81f7067538fe30082d293030bec4c04e158b9617240a08ade9c2329b41cb8a429be32b3c2cd8a8a9bd713545fd48a58faa3842169cdbf05a61c3c6f888a515422aec5628a3d134e257c557864d0636376e2dd8deb104522964528aad1b7e229451d8ab915860c6c38785c3104617ac01b8b29153e19346ed48a5914a2a4c5518a2f0b7a0c6c4178da196562aa2452c70f1b7e38544178da1146e28b45198a310b7619342ea85d30bd617b431d863d0da61b5404d84890a3e04f427f8111096e031c45288ec9c5f170c5954da1905e368418d8a95156a38ae2dd8b2a9b430c6c4178dbf0b862cac61f8a1d151638bc5278b3514f2188c20e83cd1b41385670a8a2d1c5638f62dd85ea9c2b1d1470a8e3b952a32045424e158e8a170c70a8e3997e62a1a70ac5c306361d1438785eb1652385271bc0c318b538562e1803709ca2a043268ddb104537c61698dbf1be2385455d8ac5147a2abc51185c31c6738b47198e359c5e2952719cb3514fe186c20e8e31879a360c5034e2f885a0dc46294e2d8e8a389e5f98a909c2b36fc70a8a09146628c451785c31c4e28a420e85eb0bda38ac4d98973125620b430d861706da27b451581b901d6138436a845708a6194c32782a305de2bd2715c74509ca28aa713c82f146e389c59a8a251c530c845954e278e8a2fcc5154e15863638545588aa50b8638964178e2396562afa70ec2fb06f6114270acdbf1c2a28545518e1d14e210741e68d831c43186c4fc4e1d8636173c4178aa91656172c2e4831b1c3a2cd4523842d1bc938763ea898b12861c3c39f874518122aac54182210b36001c36987f711da193c1238d769c2b0c6c70a8e1c9c3f0f3419e83bf1b06114c0ac809d030a051c06488a1116538764178ab5165620743ea873309ca33f270dc73309ca2a1270bc82f1656287270ace171c2938666398a509c2f1c146ee4e158b8617ac27286171c2720bc5454e118f96383e4178ace9c1b1cfc3944df195b228ec6f88aac9c131f545544df19c1237c2705c89b15de1c2c1434e098e0a0c02703c4c509410b4e1698acd146a2a9c559831b0b86208c4178e058e0a2b1a6ffc59b1bfb0bc43fb4dd18faa2b1a169c3b31ba20b4c5568a3b0dfa37c66ee8ab89bc310c42178af49bbb0c6c4cec5c310450c064178ad085a736fc1698aaf142a28bc6e0882f06022aa243cc1110da90c0637f81fb1396250c30d89f90c2e0dfc1808a8285a70b4c50b8a31157637044178ab50dfe07ec4e789470c3627ec67e854186fe0c060218c690e3233e412782530f061e141eb82c510f20c02169c5c31be226741698dd314790b4e20c85c31bc228244958973136637fc41185eb0bda0c9c1908329144a139c43d88f71bfa18ec369863d0ae2150409e82d3111a14ac6ee8a289bfb24ac4b984e710f626cc329864f05a622345148dfd1bbb07e41e782f504fa3772169c0e3136625cc495882f072e186c51b836713da185c10e80eb14561374270887b1132223417687dd05020b4a701c7770e3126762e18de1141224ac4b989b3147a37fc70188230bda0c840718a2506ca0db41cb899d145203ac0dc86d91a3a114c22b83cf05de225436a854902d62fea701c42d083a289451483970bda380607183649bff1bfc6fec82f146d37ee0a18aec9bf320bc5004df7914222326fac59b0a1137ce047808b0db137c65628a33063620bc55f8def8dfe208a6f6cabd154e1a5455949d193a2004c007801111c937ae2f58ddb9bb61b4a6f4c4b71bcf001c4764ddb892a17542e980bd09fe) (q (ReplayFast.packedGroup 6 0x24fc777842f08620f6465a8d751086199477d8af31dfb22a445c8add03761b6468e856d0b8e03d42f84efb8f2e1e4c54c8a9d1df31cfc59a4ef78faa2b4277ac11b1cea090c774c37f153e281439b841d085e10c418d83d9196a35d4332837f140a278c4d1895b153e18645478ef3113e2bcc77481f706813bce45c8add037625de2c786d89117163c56e47378d3e1b463018aac8487140c12189c70c02272c34f8df28487107421684190c5e3bcc07b8033006200d44bf897702460e5c0d5848305d6094207bc3d906360cf405c8d6f1c8233e4598842f085a10c465a88430cca3b7c77383c3166235bc3328bfb112a1a8c44d8881115a07c477882871046222c3b285c5092603dc2bc86d10246090c39b4ef38c5e3bca710c6011c413bce1ec8cf903e20c6c19e8e41166210bc2188cb51aea210c3328edf17f6220444d88a30192028441183c31de31d8c1434eef930e3bb630d896a9dd7132c3974503996a35d4325866513c60c6c5988e411102228c1ec833d016e2bcc4cc842f08622a7c4d18acb15ba1a8c2f284a309962a3c2c78ee90172010c77384db0a053ba654f80c9140a028404d86030bda2ab2773ccf91c823b960f88aec9dc3171c05185ec9dbf0c6c720833d1102027445a81469dbb20d456845cd800200142e64e758636046c1ec8e750952252c4e98a1915863b7c0358edd06360f64770833d196a0efc06185d1031227f42f68ee38c1e2a92770c31b07b206341df4edf95862864317831b07b23b7c1bf89fd0c1e2a942dd882310860ef43b18ed89dbf274c4a58eda9dbb0dfc4fe860f154a16ec4118cb510860ef4334866b0ec6078c14f8891119a0a1a76dc31b07b23a247208cb5077e19a476a88af17f53b6641a8abe9daf03141a04ed586363a2419e80bd028d3b462e080bd0ba939d608d8431085a10bc20e8eb5095228645258ed106fe27f43078aa50b7627f453a8a4b07b239d455e8cb50cd219ac55289d31296264c421879717f622544fe8623150e3b4e2708eca9da329d418d83d91da22fac4fe4ed1943239d44cc8abc9ceb274c4a589930c46183c59a8a87154a39d439f85bb1582139465a86690cd63b2c44a8bfb1d9f1e4c766c2f70fe93b2e35885ea9d931e5c3ca8aec9d6b2b0c254c66119690b4e44a84a915b9046e169811b1d693b1e37f8a369d8b03040924ec38f9628e275ac831147912a65fd84a910ed3a3e34f8e9082370b4c08d88311589232e3ea8abe82370b4c08d8eb51446232c5038e8f14fe3b0620e8eb29d1f2b64061837f06363a3c19e4ebf9ce22fdc75bc5bf0b8221da747c0c306fe0f2c59981fb159a3adc7478c5314a93af634f8ebb8b7631ca75cc4a30e553a3e1cb8b350e8a1cfc5488ad70b361f2c5e88e8f0fed3ade20c842d14aa0e5c59a847f0e8a06ac5e88a9096670dfc0618b329d1f06ac17584849b9707ac14748cb9446232c1b8837b15b2372c53f4e3590f6062445981469b97295418d860f166a2abc34f85bb1c5a336456648cb944618bc56c8dcb14fe107474788ca9b97288c56c8dcb03f62b343078aaf0d3e16ec7168e349b9733e45118ad907aa0f5c4af89e7134e0c6c3078aaf0d3e16ec75b88231b9617b42f58acd1bb61254716865f166a2fec52a8355043e03c45774eb78c1e2abc2dd869f12be279c4d3842d14aa2cd47168dcb15993ad641882d29d670f346c14eb18dfa2c62757c4b10bad3ab625885d31d57207458c4ea985920b441264ea7891e208a254c5bf0952174a752c9ad0c1e2732751c4ff0db13a86554860f14013a7e3e58a7a9d3b1bfc5544e9b875e0e5c4f74e99928a183c4924e0b8cbe17445fd8e0b10453a5e6f98dd70da9232e744831b166210741e68dc11b06114467c833d077e0ef417d82ef05ea09040f880bd028e36e445988b511960a1c74a887b12ee25ac4cb899f073a1cfc4164e958b7e3a4e38588229d2316ec2f64e8f879a06c42294e8d81da27aa745c5bb10453a2618d83d7018a0cf2458c31b083a0f341df83bd067a114404e8147058622c208dc2d302363a1e4188ad89d0b066c2404e838026003c01e4e818ed615143b84e7f906a2b4a73ec0430a1538fe3c685990fe5387e0fd871c82370b4c31788311542046c34f866f8c022aba08dcaa1144619bc08d8e1f159938ce3e58ad69c3f2a843008aaf1c2e29fc719881d1c3e38d659a8e349c3f1cfc3a28ad7176e2a4270bc31b083a387a08dcaa11446046c337c37f1b89046e5118aa11b8229fc0fd831b19f20cfc1e583d707aa19bc0d5811b083210b423f839714a9046e511811b1b8b186c503466f92be279c36a86d90a92150602a89090cdd046e18d81ab023604441ab8a55072e1214175825285a70b4c71f8541141228f451d8a2d146628c432685bd0d32371451a85d3094639ec393860b0f5e385a73dc7450e7e385e5158c911471371634c89b312e624ac6e28329064e19342de85d30c7a18ec36984ab096612c41dd813d076e15ac57788fd17f6167c0fc878f05ee0ab26e2c69912e624ac32685bd1046174c38087030dfe18f431d86d30966050c2b58dc48a8338fc2a08a97156216f470b4e7994ea25e45254e7785020f1273ac73f1ce71f2c5604e17958a0c6c7124dcb83f6372a2a0ce3f05a6150470b4e718cc6197c5794e41863639022a0c54115422aec56c864d0b7a) (ReplayFast.packedGroup 6 0xe0c79686650cce151c08e8a25064210b47988af317f622bc44d8f1d06f20d5c6dc80e901ca3c5c10f8223077e0f145778add107e0a1c38587db0a461da2798c3db10860a7c1de41938fbe353208eca2d136625cc495861b13da3cc441686010c2e28bc51580431e223ccc579888d11423cd479b8add01d606bc0c9811d1dc2032a79bcf371472166c6fec7d31bf93cde39f8a3509ca1f845c74f35886210bc56e4f3387b6210c3cb8793146a1cfc51c4f3186da0e5c24b8a289e5b26cc495884510822d9c1e583db07ba28a42a38f1d0c0228bc36a86d3035606bc2a58af31e5a3cc4512832106f22be2798c9b312e62cd430b8a2b1922163c51c8add0e7e28d437e84e51e5f089439c4f2d883210b423f839714493c7630d89ec9bff28bc30789ec8a8f1a7c3008a2e892f107473d438381ee28ea169ca330cc228241698a3b07060de45128845108237fc1e583db07ba125a1c1ca3b05a628cc33089b3125628244f68383144a0dd4422884107b60f743078a2f0d3e16ec63685ed0daa153c0798dd6870728ec33089b312560d44422884116ce0f6c1ee8a290706151c57988d89cf70f4c463c1b908a50b4e5198a091476231c33089b312e624ac422884107960f6c1ee8f1d05a61b54369854b17f6125c512832106ae36e4088821f1b9e175224bc92b13661984369854b15e623fc36a81ab16ce28a44b9839708fe10f421f8f2b0ad239ec51a89a5092e167a795c9b5001e004c008891085a728cc5048a3b1e3a198442283dd07b6231c4d9897312561a943518dff144a0c841ab8db901ca087c11182d29e4720d451b4dff94661a7c51786a30d4a19845b38a29108221141ee83db136625cc495854715e62b743f08f230c162cd4515873f1bfe28e2791c9b312e624ac51a84970c1628aa78ec9ed0cc221141ee83db16ce21044d9892b0c1e28bc34f85bb18da17b436a854f110222ec0c381ba9cf739ec59a4c1d83f21e5c58b48c7883a28a42168a25072e10bc21884190cc226cc4b9892b108a21041e583db07ba11fc0d5854715e62b7435186d48a8f1e543c88a351df228e224bcead09621e540f98c1d0ba5044e0a084970daa1b4c0dd856b116e151c3868aee81ef044c08d8f2301ee0dfc089811b118e2ac456189fd0c363c8454b48c781ee0dfc089811b1e3a231c78d8f298c3627ea463c11b02263c9a2a3c5d30daa1b4c2a388c69acf19846b34f279b6e32d207bc113023603dc791ca191e36285a07bc113023603dc7914f259562274c4a5899306360f641d98975196a154432e888d0c022a942e18823077e050c383887a9e472ac45618f21152e180430b8dbf154a30fc5434f218cae32d207bc113023603dc78d8ab91e363c742e78efa81ef3c7478f8f1b131e273c30d80f713f53c7e78d8ab89e3b12a454a8f1b8ca232d24b1c52b11f601544b180069e3312a454f4f178312028c0a34f1589ca1422789cadd1e23163c782c4e10a1106460c8869d15b939d60c58ede822739d4317811b02263c1450c4f0f86360f6465a88430aa23904786c11902be0efa782ca971e0a0dfc5618f0b8c3627f2782ca9713a6252c561861b13fa398618d83d9196a210c2a88e411ade04663368881120d044e73a862f0636046c1ec81130232284c4d789271cc232d46ba8843077e0ef4332829f110222d451086010c2e28545088ee1028e06247814eef8022240a730c69f1cc2285208cc31b07b20464782837f1e0e0efc1de862f06360f6465a8d751086199414f84931dde37de30d8e211be6248c6fb44938c5e256c4d189e3140a223444088a1116a180c2498aac9e13004448b4f078d3e388439bc73714093c1608c862f1aea3bfc77dcd7506360f6465a88430cca39041218b3119f20cf41df83bd03e202746f98af3111a224477d424386361a7c59882431e0318044e542439aea090a77fc62f06360f6465a88430cca39044f18f011dfd3bee76f88ff1142233477d4f0192b6090a77fcb3119f20cf41df83bd15e62fec44081f1013a3b7c47f889b11463bee035806d0312061406482870ef61b6409180430b3d0466317831b07b224fc4e38987153e04641b8837b06fe291453789f70c1e2a4c34f8cb51aea210c1df86651df637de5fd8881111a22bc45184939dc203240a38341031207c42f885ed092621ea08cc119148a35d44e3893f0c5e0c6c1ec8357196a0efc0c486651dbd04664e3893f0c5e0c6c1ec81191aea385c5378999196a0efc1cb8a990cca3b7c4168189030a048c3a280431501090e352831b07b232d43328edf077d04664e3893f06360f6408c869f1c820cf465a8d751e0219946fb80c8823327dc3078a92822739d408d8431085a10bc20e82431426282c5078a21166a186c300861713d6285450881131aea25bc4d781191dfe2b72781c4e50be11656332859482331a7c270858f0a1204642f8411392de26bc18d83d902262b746b78eff924e26bc1ec8cb51086199477f8af282271a7c270858f067a142408985f09dff1e4c3cb8a1f0e7e286a77ac835143939562f885eb014e03d2121ce750236090c77a8eff06fe0db4777882d0c36185c71089f50d3e248c4d5841d085e10c41ec8cb51aea210c3328e5515e63bca72ac7970f2639544ff4eff84860dfc4fb860f1dfe2a4a780c09b0b8e17b277fc69f083a29bc2168a45138e)))) (q (q (ReplayFast.packedGroup 6 0x173c07b811303122b0456283d91432274c4a58993196a210c3c887930c2e2a1c785842f08620f6418d837f1dd235bc58f833d1e6a046444681f10172164443d84db0a41062650c83b310b2215453a83cd06f6348a089c11303120bb42548a1285db0624089811101ee3c6c6d98a1f10c6283c2e78e1706fa0bb26d9cf1b142e0f64421877b1de90626089811101ee06246d9886309523c6c79f8a6e9b670f6465a88430cc2359c54e877b106a2a6a693c7290e5a1d14267438386fe2faa121cb1f1cea0e0a0c4c113022206242e782431e363cfc75a4b3b8fbe2cea121c5cf06fe090c78d8efa848710744bf89bf126e185c3008a6d048629c25e6c5c50bd5090e65a8665008610bc2188ee91e2506260888113048606225e5c6011b7d090e121869f1c412e0641a8aa89353008401183408a8f1e443f942438d320dfc121854719691cde04687f68a8f0dfc34f86a30cca1b345c08f010a8e1b46300898a8a8f3ba479a4189889a044c1ec811106360ecc0c487370da232d46ba89750cca19443c98947139e27ec5fd88af0a8e0efc78b86510c2e2a143018f031351151e3328651139e251c57988b9131e10c421785468da303dc08881130312218c368473787b20c6c1bf8d75067a2cc465a80b90cca1944300898f139e26a477385c51e5a208a368cf1b156d062608880f710c6113408981890da23bb41ec88430f2632d43328d750c5e173c18d87371bee0efa39bc3d910861e4c65a86651aea3884217842d08621cda458c08f1b651cde30d8df31dfa248c57946d18c36280a1c1c3c303e20a1a0c4c62f022203dc43185cf02260f6418d837f1aea2c7c598833d1c8232d477d884303e202e43328431085e18046f98edf17f60f0c44d8ef1050e208c3bd899f155617147734113822203dc0898a2310b2283c20e83831426062434f8a151d66183c4f5418990b2283c1e6841d12de249c4d7831b077a062450b85bd0c9a2f8c7294189941e107476089eb06360f341de83bf12de249c31781890c1e28520c4c3cd063616ec2f58ee11d22208c24a818903c621dc43d88a9116603d41b78ed48707044c07b8111144621645078ec105db186c4f54113822203dc1c182ed134e279c55086d114fe0dec08986990d4a1a8c74488b082270dec20e8eb3140e0f344af89e7134e0c6c6e08e411d1233e419e83bf077a11440f8809d05de382c6ed81128da3218c56b895f13ce269c368869f155e182c548859b17961cdc5034bcb86360dfc06182d31cfa2f4419f84ad0d9a37e45fb46d1889a257c4f389a70da2281c3e586231522166c6488d270fee1b6433182f105ee2bcc77981871d22044a368c95f13ce269c18d837f01860b4c19f81ef03f61b4456684a30e5a1cac3bb874519562a42176c85910aa20c45e58eff063629bc5398937137e25fc34c85bd0c9a208c3e8863b0c7a050c0a082ed1ca12f2e18d8a9d156e267c4ab89df14f61a642de864d083a0f341de8be31c1d15062cd87f687070c6c2e785411796269c4af8abb070629fc20e83cd06f633e419e8e41077a0efc760845103e204f40a182ef17990e0e2a08bcb1576044407b8dc510c62b5c34c895f13ce0c6c1bf82d31c82185c1c18a909e3313945574ee986fe0b4c6dace4115e52f2e2e7811101ee216442a8bcb1b6a3ba477fc41d1c3b0f3470e4ee990b23ad630d89f29bab302453c4db586362adc4cf895714f610741e6837b08a6114419e8cf9077e0ef472081b705de02740f88bcd8192227444d8aef1cba0a1a5e5c0f70222215442c8ec114e61a6453d89bf06fe3904169831b1662185c1c18a6c95d306bc57a45418222173c07b862f10623cfc53f88631b8a18bc1bf82d31c8238cc56b895f13ce173c3008617155e2a4434f859b192215043f947378d3e044a281cb391599044e3078aae822304440898eb5153d044e08881131e4d124e3d0872682272884088811315860dfc39b85cf07b20c6c65a8d750cca140c7988493077d140e0888a2102262b0c2e78ee882272b0c78c8ac314423c7c6ba85cf0a063bfa088cac30222288456c8ae906f60dfc5e68a9f1346256c18d8831157216f432688230fa218ec31e8ed102252ba60888a9f13c6268c4ad8ad914420c6c7448e8717962ae42de864d104618ec574863c9adb3c5c1df46d18bb6175c32f8df8822335b47438ad91572044418d8a0515b21b4459583008da3170c36847d18ca63ce2290caf317f62b7457787d10a4215e20ddc6d50da6061c0dd85991ba9044655c8a2101ee3b0453e885d06360dfc1698e4115aa1f2c08889e312b60e0c2ff8a8e82232b544f189a312b62ab42e185ed1046039c07587090e0e044457782f117f616643fb438386fe173c021859b1cae39f4369888d0946192c47485e51aee02dc633411195aa0dfc08789e31346256c6da8db30c9e1b645fd811107062bba79fc37b1c2d3cf62cd8c9102ca1b622a0c5510a813cee2cb877d0fe53ce609e863c9e6f1f545694f338086141a45dc1bb00e301c445d45498db2152436a4f2d892a17aa11cc23906c535b66dd8ad8981b0c6c1eb8d6c8a8f06ec6d986d8893f127c2c184f4870707c419f42d386360f5c606411d811e022c36d411b90622a8207bc11b01ee282451982d3145a047451886511e5a28ea08ec0f702360b4c51689b312e624ac5198a090c5e) (q (ReplayFast.packedGroup 6 0x22a60df89e312b60f6418d86cb1e1e0e0c76d8a050d66182455641bf93c6268c4ad81bf11520dfc50286090c2a2ab454f88b78d623d0a0dfc41d085e10c44f189a30d961ab43548895155a22dc30286090bfa2a3c50281bf153d22a64f189a312b60f6418d88a91e861ac4556860907062812454c9e312b61b2c54f86151cc22812318c3d90c6117ce15683d9063603dc3658ad512b6268c4f18ee9196a210c77883bd077e1e443bd815f15e62fec45488af1e8a0dfc1b88a050c1218545568a9f0be63cfe78b8e909dd3278c4d1895b1dd20dfc502861f0c1218545478aad153e3c162dd85eb09c23d0a774cf3f0c2217f430a8a8f155a28140218ee90b223c12774c9e313463cd44f1895b07b218545028ee90f22210a7a2c15f06360f644d48b1f067a07c44f18af317f6220447f889b11460a1c035806f05e237f41658edf0b3a094432b8043097117ce2e181410286208c07a81e30be612545774f43996a3bc433586691bc13cfe79f8cb51e83195c54f4f3f885e390418d8b3107b232d442189e3153e19ac334877b04853cb641a8ab89e3f1c1c41144b9828604f406442ad81ee0ab425c8f1f14453c961be8bea9e3f0c6c4178a1d0c26181c5098e2b14291d9e2dd8a1289730ab407b8767097138b65958a789c1f18843098b4594060e0c54e47678ece2d126bcc50d093613425a2c95f13ce269c31086130c0e18745038aa1091f2abc2478a90837f030c1bf8e89037e2f423b3cd79105e181c309831b168a187435487670f8a20c45d68a849af3181c6bc8aaa89730ab407b84b91c1e2b5c77f8a7e9c1f383c77f8937137e25fc31086130c0e18744f98a6f14e229b4247c0430b76030c1bf831b1046175c090833f05a63904256848f01ce3b92707ca7b083a0f341bd8cf908a209046048e0e89730ab407b84b91c5a2b3431086130c0e18745038aa1155e39dc5484e2d90ca18843098607140e2a8455785bb1c5a31cc59a8a549dfb2b1c50088f5153531a60fd8c689cef030c2588b6a985f181c61744b9905e0c6c25c86130c0e2d165498f1f1cd22aa225cc82f0c3a0c6c30984b916561c145a285bb09ca2a0225cca8b187e1d9a156c2ad14410f5e05b85d6855b12e477e8ad515b203dc1eb8a8f1e4a2ab42fe8a9f155a3cb44f189a312b60c6c417883115a22ae43e286ad0d5e16f474a8823055a3a243868f3b1bc22bcc446887b15ba050c73b4737811e1cda5b2c7b916c93cf62588c1a9e7307341ca847e8ecf20bc4188ab487af03dc54783d70ece2ab2796c37f0c1228123b3c9e312b61134365882f15a21f1479d86090bfa281454f837f05a6010c0618ee917a2048445c8187037d15e6386882287af2a3c4f189a312b60c6c417883115a22ae43e285c310463974156870d1e7615e41eb8de117f62bbc0a1876707890f5e18d83d7027a0f0c3b3c7670c8515e62c884e10a4a15e2793c4d9168d3c9635488311571252641889489e3f20c45514d798d5235e277ecefd15b10f5602a8900855b0f540fb82f704fa1dfc1564f1d8dfa2b2a76bc31b07ae3b5a789c4b30f1a387a77ec31b1dfa2ab42ff8f01953e20c44178ab91cd22b4277ec301106239567178ab89af320c455b44b99af22b5453e841d097135e61bd8a7c89730f3472340f781ee04446bc8e550972218c5148a3314122d9c3308a2d092e3c7277dc4e50e6620742f544978702125a25cce551af204444d98973125628cc5048a3909721a94351869f145e182c515859b1bfa3bce44a8ee39de237fc5fd86650f2221026ffc66713130f7442244b981ee35e441e886f089a044451c8e55136624ac5198a091dc6166c7788ec30fee1fcc3c8878b097237fc49589b30f221e2c25c82f112e63cf45798ef300da2622574c59b1922165436c866715d112e62cd80431cfa324428484890cce198425c88e911193bc61ed8eed8f26210a771ca2b0c2e188c51689ed0cc21b54654860b145d32a66548e90989b2e343c58c4d162d21e663188791d2135e608880f7147a395442c88551472282451482fb146635e45148a33083a0bec76a89ed0c4628aa6bcc59b1af13b561c081b908ad3ad638482210e6939d624e855509a139560888a3a9ca720c45184e51883a231a70bc4dd0bd5382e27285009bef16642a787f29b8b16f42e94db58e1621ea290c4dd17990bb60db81690da9062605b85e4822303dc08881131296274c50c8189158a0bb44318a75083a14846da8a9680e301c40de4db586f60f6418d8e89196a0efc22986570cd2061476f45218b9e0dec20e89d312962c7c7208f0f03e218bc79242ed822603dc0888189158a2b041768521152e0f6465a88430cae1dec76c8ab09b67078c7784631996a0c6c31883be8a43173c1ec89d31296264c18d8cb510863cc41df83bd0f22057c08c8bfb028618d441181e30e0e2bba176c0f70222044c0c48ac1158a28641768a970a42348c4fe83d913a6252c4c98cb5108619a433587931bc2183c3588aa49a470f64453c31b07051486089811101ee0624562831b07b2286454b89931296274c1c189fd085a10c465a88430cd219ac3c9888d1bc2229c3118a871dc6138472a4243912223341ec831b04850bb607b8111022606245628a1905da32d478589d31296264c1bf85210d5a197432d8db51e6914861bf85cf13a6252c73042ed8222) (ReplayFast.packedGroup 6 0x24f4640894092930024005800d1f0225244904fa38b763e8634f8bf29f3f24d47cec42d06422be27cbc93506423e5c411800b001200343828f9b905e2452780c00d0016002430386210c3a2514780890a9f2f3e242de89489f13003400580090c26259a7c0c93512623e047cb8f8912593e6633488409f2f00340058009122e3e5c2168321001a002c00486070c42251457c890a9f2f0dcc7cac9250c4225727c0c935001a002c004894d1f1224447c08cb49f13003400580091f12245a22dc34b08b60d327c9c48b0a513e4607985ec9f1f192c67d48e1910223841f64f8d81863cfa7c4c02900563e227c5c029005610141a64f8987460d2a7c3c45702c611420b2cf8508a605940b08c629f0b05ac0b38c629f0708dc21e83689f03003400580090c96198467d89669eff19ec2f24f7d9082208c38885d29ef7009c015831104ed3de66e788bd03fd3db60fd891f123600747898f6d16313dde380870315dd3dd602e8027005609cc13b82d7062d3dce006800b00121d3463e89029ee30bec7b7c7cb0fe93db6380870315d93dae41286fa9ed331344a84f67896612ac5764f658d3e16ec48d801d0c9a33646ed4f6381fa04e2424c79707ca212262bc1fd18ad3d863d687ab00cd3d7e06c83489ebb139439c4f5b89ca300a7acc4e709d22b7a7abc40b081a019a71bc5bd1c6d3d5606185d69ea70b2c0ee82849ea3084c3944f4f87ce06cc22c44b58a8612d27a6c2130f5a1eac1a3834b02f6019a7a5c9d50022003c48c4aeb83ea2baa7a4c3e91e8f1e5c4214f458e060c744114f4387220d8a626c7cb0dfa1e2c58b871716922e34626884110861cdc3fa82a703aa1534162816b15e6224446788c105fa2b940ff4f3f87b20cf279cc19d02113bf61ab82cf06b13be62e284dd0bdd3bd605c831f06793ba61f1837d06860cec05f80b9103e0c7438c871b0f2a1e5c2538aec9887218c77c4b139b622c4a578c70515e126a639087230acd0ab615681e301ee26a41d9883d0822219c216841912ba27945298c43140a187c3048615039a0e540288a9f09060adc184841702fe05ec09c80fd01f232d432b8ab91dce169c35b8d609dcf0044009803a98870f6418d838318853b6e2e1848e93531074216841903c603dc76d8a7d10ce26a276dcedb1a460ab276dc2ad03c603dc20e8a7d085a106443389a918872a7c30885fd151e2ab41bf83d906360b4c19e80b9196a0f6436588431c82278c4d1895b0aa204647738de10b86136c76549a994a63ce4502448f8d522fca156c1e3063603dc77489a90c262a8415683cb0c420e0c50342ad935210b420e86131542257c4f389a708320ab4303861d091d26a620e831b13520f2c76d862118860e0c4f94c438c420f2c4308c431dea0e0c4924ef58c3a18841e58b4f105e3bd42e783831dfa27fc787c9f50dfe3c160fd8b189deb218439f882d08da2e4a76dc31b1de926a620e842d06363bd431086070c3a26a449c89c113e629c453680c30b763b6c7578a769db721843d7873f10a61bbc68f881b056a1ca24d4c61d0c0e18844308419188626a476d8951124a2514780ce7712793b6e4308f011db6214a780c861105e20c44d48b85039611fc1cb8a4d1492362c52749a98e7e26a277ac6130c0e2a4c418882f152a38bc54d4ee981ee2b6418d8f01063617f418088311cab39545564edf8d021a1433a8bd312822d3c5374edb8de612041878d1e9c1f128c0c44b458d522a9a4d4c85b0f5e214c6868d1f061e120437a881a916f0c3c24046318b7a18f225cc0af01b90ab652a8a7f140e219c79c4243861e205a0f1c0f7055a01a450f824303c60f6465a88430cae1dec77a8a1683c7249c4d786cb144218c40f1449583ae0a6c14341e3942625bc49389af07b20c6c65a88431de20ef41df815f0f221e2c08c88811122223431a81431146230441181e3040221ec58f8341092a12e430081150be22852121ca1f12de249c4d78a210c26181c30e8a13142a284445b8f0483b713842f541bf83b60802034c2ad063603dc36581bf00d2090c70786210c26181c30e89a912460dfc59849a986360f645a289a906fe27dc4fc89f50d523c3a4d4c31b07b22d144d483d9063632d432b838313f21acc76d463187b20c6c65a88431de218c41df879102be0462730c1ef196d385e3e587369c1f090c03483d906361b2c31086130c0e2d1470b837f13ee25ac4918e0f1e85385e18d83d9168a2cc44d48e0f07b20c6c1c1896b1e85383e358838313f126a618d83d9168a27dc54986a91cc122a641a8a7884870f6418d8e0e80d30f6418d86210c26181c30e88a9168a090c4d48cb510863bc41de83bf0f221dec0af8881116a01a41bf89f713f2195c79f406986360f644d4815f112223344468b1f067a07c404e828700d601a476f887b0cae18d45498e171501090e18d83d9168a090c1bf896b124627dc4fc8f0513e9090e18d83d9168a2cc41214b4593560e0c4e3424387b2210c3c88ef1196a26646068b45196a195c1214b4593ee261c49f8a81111a378402188e90b2235da454c3d906362d122f9c5c91e3d090e1ec8cb510863bc43bd8c0d0f2210bc12141bf855a03dc2f98ad512b6278c0df8ee911520dfc502861f0c1218545478aad153e3c3e2dd83d9063632d4778866b0cd2220445a83bf1e2e2222774c1bf0c61))) (q (q (ReplayFast.packedGroup 6 0x3eb4756801a9c3f002c004800d0d8a24447b2890300522544258800d001600247b98c671c3e006c06280bd0f1e3db27b2c02912a212c40058009001a3eb47b24fcd927a0034004800b0d8a24443098941005225442588f731ecb006c37e8ce91ec9319e0fd8c67103e2c62492c95912ba2cb4004800b001a256400d892510593f2e48d801d063e0c745774bb381c62eca7cdc21d04e53e3e35485ec92b30034005800912b2245a780c4df0a0d25667c7894112b225340058009001a1b1448880291e02254267dc66119f525660058009001a1b1448880271f1e250449c8f9b12423f2c4858fcd06ca1064004800d001625627e6c1b90186044c7e34fcb9f1e25043078623128a3e8c49e4fc981c63a3a7e3c0e3023d3e6e0058009001a1b144888f8f12823edc49c4cfb99f620845fb4f8f92723a6400680090016186c48586130c0225144a6869f03723e3c36a4f7f8dfa1cd27bdc6990da924a62e186950bd9044e006800b0012044c4b3891706da003400580090d8a244430d890b06fe0df449489611f5a006c3098ead8c0225140058009001a253430b893d09ca3ab47bac9211efe23947b4c5c30d2a17aa756c0291ed124960148951001a002c0048859189a2482089c00b001200341b6895d0d8a244401489511eea240c1bf81fb124a18844a6811311f23e04310894d0052254431186611d5a24f27bac95d06da00a44a8800d001600247cd8f7b00363dd462689211f8b21644164f7b86da3dec49c800d00160024362882d1222218442a894d1f6e24827cdc02912a20034004800b0dfa1d343a8801b127a33a42588f6592421c5c3bc8f9a9a1b16ec2f7405d872a04045c5402d847601fc085402b85c608ea014c00b001200344ae8029122200b40158f651a1a1d1c481806911f201743964f659eca257202fc2e5047500a6013802900560e441a5405d80ba017c41b88330f793f0e1ca81cd08f53efe1c6834a859f0b3c7df4fc183be075419d4fbf858a1142013c00d0016002401389169f2b0c942e0882292931bf438b456f8db615bc2cf493181362bb2463c4a515d9009e4a489391262108c00680090016009c496802900560d2c1d4890b069a0f2c7ca8fbf12d2181c463894c9f7f3f04498800d0012002c013892d005200ac1a583a912161a7c7df4fc1929224e44988423001a00240058027125a00a4015834b0752242c1a683cb1f2a114c0dc894d0c0e184c4a28ebb12813efe4a686130c3a250449e8fb58b763d6a7cac027125a0db43624f65805a00ac39f872a980f195c42241918b7a195c2ea402780120034005893106323ed44a28f95129a0644492894912723efc4ae861b12823d94472842306de00a4013835701c604e40d58c07107223e27dfc00d0016002448b8949127224c42118191124a0c641b7800d001600241d88af712053ef617d85409f770f7c19d8fb9854211427dac00d001600240c88fb512493ede3308bec9f6b183c48b4fb387c6108c18c836f06760d541208fa69f5f195c5f64f9583223e527d3c3e308a13e2611783549dcb07dc7724c0786de106c6034f11895621ea0c8c00d001600240c889169dfb19c42f2419192620c644a4893906de003400580091dfa248467d819112cd33ee1f18bea832324c44a489391e22108420f80090016003477e892107c633ec4a6836f0c02185c4a2819112791a7634e8976832303b418c891f1236007477a833b06b23be40ea887703222b742708dae9e23252449c80090016003477e892107c633ec4a681b912620dbc2294efd801200340058efd19f625344a4893912b33acc4ac4efd929224e4498800d0016002420d89589d93170c34a8c7299f724c418c894912720dbc7c480c3067a252449c800d001600241f183cd1242256641988f8929300340058009129225647c04bf58186319a4acc00b001200344a4895d126225644b38cfb00160024006802b17362444309861b12160dcc4a68601128a1a7c30b893d0632192c5fa890300861a7c076891f123600740908f9f06b23bf478885ed1df2028410f8ade97eb00340058009075a3eb4648801a92b3002c004800d005625244ae8b9b122224c476489511f5e242c0618959129a21947d38bf512793ec61138d5497eb003400580091b0e240c02183730632089c5e88251067a0d540d582eb17e93e9e016802b0e8a1caa4acc00b001200344ae8faf121624c476489511d7a25a47d389590c16244a7d3c949001a002c00486991f4d2566330802d0056210464887771a0625627d7cec900160024006802b129225745cd891112620c6448d801d0c422534330860f128a1a7c6ed4ec980160024006802b129225745cd891112623ebc49283af0c4624f476489291f5a006c65786610c422532764c4b10632247c48d801d06e207ec58c8c671c3e1c0c38080c5017a3b227d7c93100160024006802b129225745cd8911189a256458d8929075a3eb63a68f7a9637030c0fd8b1a9f571f6c44a4fa9813a05127d3c83911c93bb61f48eec9f3f10d407483569f2f0b9411e4f81906624827bfc02d00523dfa5e1c85d178525264a48e99801a002c004891692930024005800d1f0224844988f8b12223e5c4a689491d320dcc7cf89691c6e18044b34fa58b7a2fda74cc9310012002c0068f8112423e5c4a689490d32249474c86230c36) (ReplayFast.packedGroup 6 0x19ac42250138cd212b42e94ce392ca021c48e8bcd85e62f3266bcf7d096d2f4e4f2901317a616ec04b8093053a187437d89c50d262fca5e9d013135a2f4c4f4807500e601dc66b865713a2279443288611382278467189b9202e26d480c842306ee210c3bb878b13b220947a88e471361405e1bb8319185d338e5e989e913ca21944e0886113c201cc03a807719ae195c4e887cb189a276480b89b105f6338c3fa501987a633b2671cce313d1405e809809501220e6c3a382750c3a08744e2900989ca1cea672c20d0699335e6728cd713c13396039807500ee40244e88bd319ca27a25c4c04307022e22804d0130d5240244f2501589461c9a804d0130b7618748045013939a181c4f250118ba621045dec4a31779338e3bd8ce2a01f20e44e8500d906a2742805c3d310852f4e5e9885713c930be2118af897a7025c0498bd30df601cc03b8c2f13c940265f989c4a00f1c143b54bd38cea2f4a227c44f188d40161a580af1709400e0d786d4a0030a94228426186d609841b24fff835a114a7fec7810e313fee3ca88409ff3088443d43d587aa167a47fc8ff0b3d3fde32b8cbc97fb195c420487393ba21cc5fe4ff58cc232f27f9c0950122087411389b1075a1d3413a4ca586320c6c65289b89fe3198432689e9106227427f7c9e9189a27825afc437071601847f6816f02ea0f2423d883705aa2d7c1a34fed87160d227f5c31110253fa63a68fe7873620b27f2c7790ed13f8e51f8cef14c90f7e1ef83669fc305f45ed8fdf802e037a7edc34b068e05ec7ed43f7868e0fdc1fc80669fbb0d2c1a387290e5605ec2b18fdb857a019a7ecc841108a1e441ee8bfa9faf0e9c1d4804c8acb15940bf80669cc71724731416d8c9220e40ca816d02a13f564298fd38bca1c941a64c3d8f2a30f20e0c8631fa211fc0e080669fa3218c7e7c30f08f93f362ca86d30daa163c0b18af49f9726e4008800f002625527d6c85d0622206a7c7c923135622427c5c055121e1e627c0c1a30211242e4d680110026003c4854f7586320dbc1aa4f738b32197c48d4f6d836e198c36a4f618346042a7abc17b01b93d365158ee797e628ba75fcc5314b93aa628a8bda9d3302540488271105609b25e6c2f915e92c4e2448bcc801300245894e8380123d5a6d4c0091dcd2d960048b649aaf00247b04d2180123d3268fc0091d05344e0048da880f7002403d4079801201e201dc009007501f6004807c807b002401e4ceb801234825ccc00917312f760048d1e8f4f00243d34b858012344a5a7c00917b92c260048b8495d700245a7497180122c22033c00900cd0f864b28087123a044e06181b907c2044c0928ebf110a01224aec823108235d424686650cc2355a4acc56309a1254615b8316929b05c40a8493985620a3a46dc8db10b2245a46dc939129a236c202800900f60d1c15a831504ce20b448b494d801200f401d895106ce00244a6807900f625124a8c009129a01e403d838b128924f6202846512792536202893908f92516419844a82f305e40e848db91b624e61d1891691b7002446d883111ca21742028079007a00ec03d894506220c3c4a688531066348441788f91272259c1b589150b7a38a44aa494d8f5e08641a3494590ba1014419893908f924f60ba834892730d9c225492d873e33aa492c349069a0e9c10c491b8d3e1b4a488c4b309562baa0f9c6fd0d8a07cc488891a83e72c5c4b881f2923f03ac35985ec9237396c56e824d054a2bca488c2251d521cd2362c1f903e707cc57643e183ea0c7419f411f81da047a1efc02b06c9009e0618c66803b041c1b2400d833a042a005c7ff0df500263628027001a002c004801d0736245a089c3df03fa0d0a014c21d01c60daa00ec00d0016002448b801d001a002c0048903124a24e43628113004e0e441ce891107c2242a00ec959129a24b44a2802912a2003400580091206249449c86c5004e259c74c8391122207ec30b893d09ca3dd400680090016009c362839d12160e44488802912a2247c48d801d1dd12566006800b001225644b38613122d25660068009001625744ac4f6581d61aac748495d801a002c00486c5004e0e7448b49598d8a009c4ae89589e030bd40fc824c92b30034004800b1216240c4928939022624441f0c0c307c1250627284b11e650f86014895103f6327459c8343067e0aac1f08958925b0034005800912062504496493580863c02496c935124a24e47b68f6512593db60148dc112a13d9601386c5001a002c004895c92830024006800b0d8a009c4a0892d12bb0e4448b4941801a002c0048903124a24e436281130052254401381fb1d320e74300890b1282030c1a183e31f0125660148951123e00742a784ab1f962fea492c6c5004e00340058009072e245a362c925001a002c00486c50c46245a362c00d001600244858959124a0034005800912ba1b1448886170c3a182c4a0894d128a19845fc495992b20034005800912423d947e289169ecb25640058009001a3e2c4888925004e25743a587511206182c31180691eca23e47b68b8a9d5b0b5c2414925801a002c0048925122d387e2e18f8e924b249449e89590226009c006800b00121b144888fcd1c3e259c300861b1d5a3d947b68b8b022224d27b6c00b001200b27b2c02700120d8c1b3843f02153ab6006800b0012)) (q (ReplayFast.packedGroup 6 0x13945e989d50b361f2c3fb8509048e1cea611c05713b21ddc3d48fee90e7038c3f8c69f0be103a602b89d901d2278439f89e48fa7207c628447182020e3c1b340dd802a037217bc05713b21ddc3d78fee81d32794300805713b21d1c4d880e905ee11c41bc87f088e30db44e489b100ae27642f38bd313aa01d44dc8ea50c1e0e045e889c1041a2c8c11d83df13d2321c330834908e21f4a17bc9e500ae27643a385e70c0203a45e989d5139226c42cd887313723a941c8860f008639f425684a517a207bc1068253049e0f7c17b822101c6308c0904bd1970a401400a83de90e7015c4ec87471362089c30789ad008631ec12789c103de2c8c39689e90eee0a72074c9c91362179c03a807300ee3cac4398bd101d21fc25e8c9b100ee01d40398f2b10e62f4c4ea89b91d4a030c5e88043037204844e080e3072e2e2c08889bc9fdf0a744f44c2d8e7e2cba14ec29d13922f4c6164f4781860dcc19e4f0581c617c274cc3e31963108c587429d80ee01d4039829d13ca303c79588411bea32c44de4c0f80ae27643a380950122303a707c3a50695303e1098c0e9beb0f644214cf784260e7c1a34cb197a6275403a807300ee3296328900e9907108c7ba429d93ca26c430089cd17a6275430b89c50c3626b402184e5053a37d44f0429d80ae276430b89c50c0227342728097012a1cfc14e89c110c6310c40c89b90f8232c214ec617138a186c4d6829d17a627541c081b91c1d03a6113831917a627542cd804304a2093c1ac8e7d0a120bc40f8848909c603a25fac12301da25b25d2c0d90bc91c0e11a8362858f114c22c82c705fd0f8600a81e7170907ce1f2884281d32594043891d01d2039456f41658e06075438c409387b63d1a02bc9e507c207cc4e4829d02ca27043878095012601d4039805900ae01dc02d86fd17ea18044e6861b174a26b46528015002e13442f280d31e56086c41b882f1906105c1cb8484994b18044e689c509ca186c039810b194a0254049807500e60e8c241848507de112c67b8b20994b186c3008073021627345e989ad00ee1b1c14e8095012601d402c805700b63cac06e85e509a2006424e821b19060e5c5c5848302a2329432488230b862742641c075137208f46aa8e991905302e18c8d8097eb05944e0885910c63fba1f0c1f307c121ce1bf8ea483e707cc4f08bf513d21bf4417887283e701dc03a807302ca27045fa89e916463cac42c81f30dfa02540498c0b090612141fa844b105a3fa43a589b11e0a2712605c39713723fcc7bf4bf582ca27045e989d500ea01cc03b8c4d0cc2278443187d306da0e8c1cb83ad075e3cac4dc89b1135a0c645fa47d3812a024c63f848483e71bf40b289c1012e02543e087cb13c2218c40b88190eee1d2c5f289c482cb27940b289cd0c0205944e689e513921f4c4f281f30f96278437e87c1012e02545f28777102e209440a4165a05a26b460589c502ca26c48178941139105964f281f30f82059404b80950f961bf44f0874d188a20540f78e02a05f279460589c517a6275481689ad03720a744d883811c1f010c27281251c1e141a605c9e50c2e2f4c4ea902d135a06e434f81f313ca27245e989d5181627a433086d4a05b27945e989d50d3e186c4e48c812057188c4e25029854a0aac22c50198aa2152c36d49778d4625da67dc37d19f507ce5e989d50dfa279480c89cd0d3e3bec399873509d2139c10e89c5139a07cc1f0c617139107ce4e28bd313aa1a7c0b28965010e01d4039891d00ee16ec74780e31eda2c843118f2b135a2fe41be891f01ce197c0f983e0a033279437e81650bce3a9439a821d205220cc80c89e8a0532f4c4ea844d00ea01cc4de84491d823d0c4da50278c9a1b52812c7810dfe21d438c83cb03de0d1a80ccbd313aa01d40398077106e20e44ee89d10ca22fc23dfc1e7043105964dc816513621efc64a4ce38f1e2fea3dfc7bf13ca302e3e589e110aa302a3dfc9b902ca26c45e9844d012e02544f487bf20321e2c4f08ce3102a408e40b882510d940664f4807500e62f4c4ea80771aa6274480c884299db1f1463847bf93d21c3c02c805b19da1efa806c2ef112933b63bb8bd313aa01cc03a80771aa64032671c7c11929220e13a823d012a024413b81e704e9113e13b827503ce086a0b2c9e502ca27843a689b9084602540488075089e26d41d3827704ea081411e444f889e220c4e4896d8c022732441c09501220dbc18c8f7515f208744d683b104e9113e04a809106de0c647ba821d04e209d40f783b1192e26b20b2c9e502ca113c3f8c60f1359113e0b29023139226e42118bd313aa01d40398077089e1a4c34c89d113720ddc5e989d50fa6166c258850109b217ec0718357064233b23e9c60b1389113e1bb8bd313aa06e411f8423010e24747b686d908a6115c2cc859305461fc4671888d1f3e22ac4b64165a04627244dc8bd313aa273434f85bb02ca31cc4d64165a04627245e989d5139a16ec34f823f1372108c043891d021e188c4e2859b096205942e986d90a16113c022878f1ce222120b2cbd313aa166c34f8965010e059436c8f730a1614040d8804509c2220c67188950fa61fda811cbd313aa185c4e2859b0c022734810869f03721b62810c61b1359407e1f1831906792f4e5e989c90c2627925e9cbd30c42279280ec3e72037) (ReplayFast.packedGroup 6 0x138c2c785089fe7179430884d08d07015c33f868300cd3fc600a8b21072202bc4c64fef80ae0044007801311f13f96082836a9f53005c08549d9833a27627c1c175039d3d663bd8a369e7f3cfc51c49bd8e9e26f279fca35189a28f2617c1a7185d3ce61e98c069d4b190431d818d1f51396e3a7881a9bf30c3c2424dcb834e1bea6d9c0571026204418785ad17ba2bac4294da98eee163440843d58cc21a7c64085bb18da318c2f58841108a246c259816709d21e5c1ea4d1f885a0c841ad4ce781ee289a662c0570dd6072c3d3881697bf08dc5ef4c898152051262bc15b12c531162728c378faa2e3a618c7d5146d30be35b8f2a981f1f5464a4bd3944e0c845124b8786de30c2591ca6303f628324f4c0610d212796533878b14c52766059815093ab28a451289ed144e27361bb841b1cf516d602b800f1b5115ee6b38a970cae2ac22a9c57b0aa616d24e4c23706c5271602b80110026003c49049c1809609da4dec04b04e926e6172807580ae01d2156c32d055901a611f806882230cb408849b186ee30ba3f4c78518ad1f9e3f380830fd106ee6f981ba855b08fc15646c580461b12488c023122126b601b8f5892cb0c6c79f41e3865a078a4b0c0231bf124e601a8e5a923b0c6c7c648bb811622ea441c6ff1fc91fae1c98f82896b122c25a42f7853e36ca14ec2dd1b95025e0f48938812302cc79c408780ae0044007801312c10036059800c80ef015c5c340758022347a039caa11d1e2aba02cc2170e59015e02b89d900b227143f5809100ee01d403980971e56021c1be8882810f01644e289e50c2e272403b807500e6025c7958965135a030c0438343012201dc03a8073012e3cac1e689bd053a30da043c2f700ae276402c89c503de1cac26589c90946279403b807500e6025c79581ef12ca31144d689b10186021a17bc9e500b2271417b862313590bde02b89d913720bdc0f7872b094601dc03a8073012e3cac02c89c50c2e2724061860b16d6273217bc29d13d201dc03a8073012e3cac048896d079a322214ec29d0eee24744e4805713b21ca40f782f71107220c4d6496580b240aa17bc09100ee01d403980971e560f8c1be80c30685024603b807500e6025c7958059138a015c4ec89c113ca1d140488883135a0dcc4dc8b3505ee21644f442f785ee2792441c059138a188c4f2409180ee01d403980971e56015c4ec8059138a279430b89c90e8a27044418397075e26e44d68319012227a414e87770e5207bc64b4091812220cc4de809717a603da441c05713b201644e289e50e8a270417b8fc513d10bde02b89d900b2271430582f71399024602b89d900b227144f2861713921d144e08bd313aa182c4e685bb01222cd442c89e90cc24042048c9e513820eb4048409583de128c397409180ae276402c89c50e92025404880751105247602c89c500ae2e5c4ec408780ee01d403980971e562f4c4ea8965010e24742eb85db1042197c3318df9067d025e02b89d900b227144f280971382182c4e68b2313d20bde3a282f693bb10b46dc49b5820a0f7a04bc09713c91fae3a289e485ef0a743bb8059138a015c4ec872705ee132c4e4409780b227145e989d50c2e27243058623139a26b40dc809685ef015c4ec8bd313aa0a743308777202a31b2147c015041a2e1204bcbd313aa01d40398077012e3fc436a409797a61a7c4ea405980ae27645e989d500b2270414782f713ca1cfc39481ef012e26e44ee89b5181e0e444d887eb194b06e4650c381008631d60918bb3049d1fae02b89d913ca0a3c39f87eb13d22f4c63a89d493bb27943f589e9051e015c4ec873f17a6275402c89c113ba0df463ac9ad1d4a186c4e48bf58cc227862dd901093bb01644e087eb13d20f8c4f2828f05ee015c4ec873f0e5207bc5e989d500ea01cc03b8cf917da32944de409793ca0a3c17b805713b21cfc39481ef0fd627a402c89c100ea01cc03b80971e5603a61f1896c812f27844e489dd13ca303c4d8828f05ee025404b805713b21cfc40a87c101d2128c2e9881d1925278602c89c113ca303c4d8837517a6275430d89ad0372010c5fa49dd80b227044f28c0f13620dd42118bd313aa1fac4f4829d107e198422989c9037240824b6c36f19411fae02b89d9198a0a3e5e989d500ea01cc03b89e1051e27943e587eb13d220c44e886991df625b23f5c9e117a6275403a807300ee1fac4ee883513a2308e34c865119210a3e5e989d513c2166c4e48bd313aa01d40398077184627a43f589dd106a0a3a611cbd313aa01d4039807710620a3e4e8805b8d321934369405997a6275461189e500ae276404b809500b21cfc431881a80b303a402d84fd00b2133c4f284a300ae27645e989d513c2166c14789dd0fd627a442c8d870c3626c473e89ac8fd71dec14e428f80ee01d44f08bd313aa166c0398835105e274463d89e880b301645e98c2313a9016607489e500ea01dc63a886310b227844f4829d0ef627743f5849d003201d402c828f0ee931d65e989d513ca31d44f0859b00ae276407484a30a02142c27289cd0c1e361c67389ac98eb015c4ec8097012a31d2643c2270e0a3d7263dc6990ca21b4a074cbd313aa015c4ec80e90e4e308e17b89e10b36308c4ee877718be2782074c05713b203a44e689e50e7e1d1c4f08c7b13610a3e41b828e98f7))))) (q (q (q (ReplayFast.packedGroup 6 0x289c67d89f0a227313456a50b1a16209b2888c8312219268626984d7002e2682887c5130ab6135a886c4a3216d442e16c82e7209211842ad8816a203018c0328414a18b363c38b884314ee0f8c51a4293852643cc00882df00ee431439181eca1ef287c5288a031f622aaa879c1a7033e440432450c5906a0b7c17184a3218a07b40f790f30ea21d2c4188e050e362b346e88ac91436440c6c787f5087a0bec53b50f385c60b7c0f684a3216143161498cff21ee128c87990c503de180486151099c0a1c6a882cd8f220a2b32883ce0522061c5c6c7910595a61de456b510394362b1c6778a4ca20320d467f50ff80d228ea87bc2930a2a43da87dce05087a43ea858c1ef216143f64338816a1f71c6c5318ac7159a29dc56490f98ef6402a87bc01909a6133c391855521e743cc87ac1a7033e1922879c01100ee0b7c0f642938a2a0a4a875c0f721cf298c6268a6687ff05bc0a84293810220e4041844b08920a4c8738723099a436c87586bf0d6e20d41ff90f18e7e1d1c87943ff87fe1d0c87450eb906a0204041844b0892005487590f107fe1d1c30990f381ee296452e8a651b12299a834d0e114710ffe3ac83ff20d20e4c1b3812d009d43c6041808108921d0c39f90e90b4e219c37d816d08d243be2c28816a1db03dc53550eb8102020c22584490c06013c875860120d31d641ff839303da41a413650eb8e861cfc2fe90e981ee29a2873c0811072020c22482930032005425184d100c615542ad81510c9220d441886bf0d6e162485b90af0946118c3a68863102e11742f090e58692438e07b8a271646430a5d1c31b174543865178a371b1228aa149c019052614bc86850d5944229f45688ad916eb0bec5ba50cf8e0a1cd2859ca6714f628e45608eb31405416654e85bb155540c68188a188527433c39188390106020400c84a308961124859873f1a4e0e5c03290d50d261afc35b8835052607b410e88310e8a1d1c39f9059068e03dc86fca5914ba435c5f95059a13e0f2c2159059016e426486e85d71a9e16ec55450dd98122a6a859c8392166435435b88351062424a86dd04921b30e2c1a350d794ba16ec52d50d58102006400a88350c921f9c0a88063099e1434289858aa1a7006400a864902a2018c868c515099d42ce41c90cf0e4600643a084cf00ca020c41a829303da087441a90b2a19f0064866c51509a5432e60c8d8f21931c5c4209089a1122a62863c4a3106a431641890b6a187381438d90bca18342f485fce0508cd42f65638aa7151242ee2728b4688cf1c6c6ce8a3703f62872231c46708c6205a85cc3a11ebd42de5688acb1b3a2b62858ce05216142d633085d2a167302456850b18e362b2a857d0af213f2a4484f8ad6a15f381461bcd8f186e1c5c56390ad954e362454450ab874e0d1a61bcacf15922aac84b8c36a1532abc34f8ac4a14f3134845d08b154d4296555869f1581428e39d8a8b21431394554509f955e3624569509d9556426e84b85eaa13330245674da59b4a280284bc4e51519306656b8ad318322b32702c6fd1c0942566048ad2a1272b6456a8ad1153e3fd456150918fce162a847caad0d3e2b0a846c30b057d422e34f8abca113198455e5087868e0d341d280dea10b2b5c5698c1b1599420e5218a51149e345c525508195ca2104537866114e941fe288907d8ab6133a215c06300ca105a214c42908562b7283dc213073e0d3a3ecc2250fb21cd283cc43d090541de23e8481072a074216ac81710220b541578743062541d663685d30b7a2a8a826c06720924132839c207160d2ef63f98bbd0a0141c6107834e9bf704f46fd506f8ef631c2836c3d91a9d3ee61f1845285eb0b6440b42539f720bd41294ec583663b12835c1050bf541a61858292a0cf10fc03b838b087a41962da8366a0c702ec36250619156223282fc177039d25a6009800f002225a218bc27504e60ad418b49c9871a272282ecb8501be018410c505b856a0c5282cc20d0695415e1a58349131a26a48245055842a3f6c396505395662a6455385bd0bd5414616b83149f571f747d5504f872a2e2a826c0d50691412e32b8640a093100c20080669263108c3838930998f208c3838cc69f830e347ed493187c60dbc18c835506ae2fb45728fbb067a3f040b4855112610ace1598292a08f1de460a504585f63b5275fca471d7e2852821c20d0e590ed641183b50ed50ffe11a875887e70fcc1f8806687fb0ffc1fe8066a083147c57a4da796ca369a81fc43706c5400615590009f730a9c7dc503d86ea0c8c10f8c5083832b0c3268ab880af015c0e0456580ae15927ebc0571fad3f6e02b8fda87ef015c1fb4fdd80ae3f72004c05700113a0e02b8e8296cb015c5b24d5780ae355a690c0571a41344e02b8d128023015c008400f80ae003a009c057002533ae02b8cea9733015c5cc4bdd80ae2f723d3c0570f4d2d3e02b8b4e9613015c5844aeb80ae2baa58ac057162925c602b8970809b015c026404f80ae013a033c05700cd40ee15588e0a073015c33e867900cd40be1c780d9205d3ff637f8ffca06f0ae410d50358732390a784c05700263c22819c05704263d4439585631fb540c61138a4aa05f015c7af834b001240b615c902b82fe10523fec66117e1002e3fe800a9ddf015c0098eeea043015c74187af1a51403e109834a8b1f) (q (ReplayFast.packedGroup 6 0x33fc32483ff08b60244231c92d08c628ba496cd0103c621b653290d71655118e5138a25146e33ec51640918bf6183c048412f89a60344209812f08c624b443690e90e9244d2496c74321d221b635a912888c70a4c20980d109a604bc87a844b08c6145416c82e30e461d641cf892d068e013c82484c300f6033422d4463a1ea134c225808305ce034420987230e82442c1a38463220e16e635a91328a1b2b445478a2114a6321c556412fa1ea112c0418cff05b20b8c391864907fe116c43691490e4614343a4803f0bf60244097812d04d914363ac850d0b7121b667f86490e821d0c01f85b922651b967f18a0c8b7317ec048860921d1134e068843d21ea104c391829309a61cfc3a38745047615542dc86e510da30bc878486d872e2c845e8812906951b9621e86b50d7e271483391188b731d1c11d873f0fce0e5c3a287230c920ffc1a585b921e2188488d45b98c9221b430383df13b217dc03185b90b15134e068843d21ea104c39186e52272450c2699147212630be35b8c2f03c63fba83eca6921fe2882269c4130e4603443728293228610f43a08743047643d421e90e90d6e004c83e84d2a287419c1c583470d6e16242bf845d08c2205c8495139887a1afc89146e581a210f487a84130e461b9489c9143229345148a3c7492265451628a8758a2871d043a190e910ce35842ad85a70026133a89cc4130e4643d406886e5204644da2aac555093a133a89bcad914d22b4456a906d147544d689c8ad8a1a30404316502388261c8c87a80d105261b9421e87410e8621b487485a710ce1bec23481cb08ca43f41ef858513b21922436c5b5007e17ea372d0db071615541a583ff0c91191e5608abf1496438c50c42dfa0920d32068c831204643d4224808305260b6416f82e305ce1114209872310da131426584cd00f6034432380b506ba17d407c86c7009e1b9413686130eb1034606980d108220afc033486da0461a4c87a844905c611142098723094621b439f87470e8a434489a9137228329ac0f18a3ca26f44dc89f85bb213617ac87084e503c6296289fca5d03c628ba89acb210722038c1a58347016e0f2c89a8aa1227b2abc89dcc81152144d689a91379536296c53790f9153944d62eb8e911086416488ac77b1551434617184450d6a4454590911e90db434489490d1204643d422482d905ce020c20986b5220e21b440b85150d6a43d422482d905c611143919135226e04041b3513995a22a3c5618d1715a944de027826d21d144d635a84450c5a0e643ac50d1a04643d422482d905c60b9c04184130e46434428a9132a25f139479950d1888a1ad4238910710da205c868911da00a0d9a868c44508320e348975023a1ea11240418cff05260b6416f82e305ce111420987230832192441890d1098a132c266911d00f602cc0a6836700ce0afc2088b4d071e408c899cad1151e42ec55650238bfa408c897513194ca1dec533512f94fa2b0c5108ad5208a2812896d0d714ba28fc52c8f5b13e144ae54d8a931502362454e512594e229b46c48a7aa1eb020467f90f4a1a3111420982930892020c1718cff0c920ffc892801701660d9c895882b0e4644a41a6910121a1321618d8c84a25717ec28684f4a24b11240418cff0c920ffc16c82e30e4601ec0b68151093612fc2618171069a4494894873f21e216cc7b55129953e29a45688aad1476449e18d8e2aa24b11142fd835d0202013c13686e70e7e4486303911fa1da446661b81e314ca29645338d1714c130de51c8a2b1466345c51b46e795b22a7c5348a051476348c5104413907220c420986e7186d42c65918a26986f128c70290b10a2a30dc84f50f38e2e42f2872c0af07bd42c628a911e8dcf104c373861322191b9e373841321e6128c872844b01060b9c17182d92232441c3638463102e218c28a8603009e42c43ab50e58dce104c87982930946448428a85e1224a1b1c2c4857f08c642dc3a68863102e11748725125887a1afc3009123801e3c22890d0f3221a1d2c3a68e750056447432446e7882643cc22491190dce448c3099120a247020c36385ff223f18043a946e7a1e6112488c82d905ce020c81186e58dca1b9c40b50f3810243ca88cc413010601fc17182d919fe192428a9119223e448c3098752a24733fc32483ff0a2a128c89086010c3620944158d3d090a05c40a8801709a210ac1a581ef2185448628a8752a23f14542228753223b180430d882b22370d9c059810aa233104c16c82e70106128c88c84a3220e205c41290b6a233184c85b5023a046441e289855b0b61104e41c8412a1c7089c5784cb394a60dbc53e44139062104c0cf85151341134e2da87ed08c60d9a209c5151966104c32481a70892112c149910d221e128c26984d70026019435f86b70b12432c1cb88630e9a205c10c845d068e438a87dc31b1d15431642e881687ff02c41ff4cfb864238aa659c2d900fe20c48888cfb196610f425190c5220e1d441d690cb10ca1ad43748485213e0f2c88b50cb9c0a432a862c413094619244d08751220d32ce2228e051062128c60c90c5222e43ec1e58cb2a22f363c421511580fe020c2fa86c699f7444441882e305ce0b6403f8083221e104c149874b0e9a205c26b89a110c62184413806522021924222836704321b1c1a3810101ee296c52b8a6b14c2) (ReplayFast.packedGroup 6 0xe8c1a3834b0796471c67d8607185d33ee05b8cfaa38f0e8c8e38bd0a39344044158346a38f0e8c1a5812916d1471687b8a38a38732448e0ca8b21c628428c7d18f155d41ee56b866115810b7e1a683470752037a0cac831032a158432590c70e4641ec3a0874317b6178c3388a6915b203dc16f90f596ce29f283dc1950ac2192c86390f517b6178c3ac8ad914d2192c5b38a7d20f646fe41a9136a1eb2b6453487230e9241f45b38a7d2092436c529842d21ea0db41a351bd955e2b5c5628cd51521467e4229177a216467c513462d908a2104687877b14ce2d9c53d41959062431c0ca862d0e8620d467fcad1144233bc529462da18e06543a1874119fe1c8c01f91770c5a17f487490c7106a33fc8bb803f0e4606543a087430c5a17f426690db14d22b445108ad9158629f46048497043a11c450250d394ca2b4c55f8a79143a125c500462da1a61ad487491b1071e18b28d8ce4317a1434e26780630aaa434c32489d90bf60dac27a80830475049e1b1812706d5461652c841d14d945de86381950e82435641a9132832b33fc41a90c721aa45dc8d8819522a617f45688a8f15b22b545618d158b3634520cad1b122ee1c8c2aa84cf032a1d6489a86b50c920ffc8c29136832b156c0318555226a1ad43248609032946c689991778e923e0286ac835218e00fc86a875922ee44da86ac7230e9213248d890d515a946ee53381e3147146de53281e3146d02ce059803a9eb33d6451c4fe381ee298267fd0c71fc620d43a0808119fe46cc8db51b994d629843308a5a9fc720d40408cff2366431c7f184cb236f13d48dacb55226546ce0d291b2a28b1a7c52350938846295a7f1c08119fe45143a49093010213d435c8649033a3f8a8d9c19d0c9146c686d907ca35f0e341a350a1856e105a280ca8b1be2428428051ad877a062c0a351ab91360a1a8d4cbab150d469e55491a598e628028d1c7f7054a1fca143c3c3077e0b3414351a194ba463c65a519f87c6295a8ccca431496291c2cd9198912f05c444b519d89ca307a75fca5d148e29c420d8ebea3372fcc52151999c16290a8cbca9317e62a028cacaf1157d464e5348a2114fa46464bc8a52a31f2a943308a92a31b41840ff5187a30e29128c5c32114a54626057803aa30f106c5375185873e0d2a8c1ca9922f345e45505181955e2a8451e8c05140d45fe5338cb5147121ae3c58df4839f083c1a3419590d61bec0ca81cea2fb29346268a50a2f7313453d5179989a2a728bbc261071a0d8c12c8235007a02bc7df5175957a313456051738b0a33fa8b8ca57084628fa8b7c3d9078545b61ff834c97a734045e9516b844e294a8b4c42d1489459e2da8364a2cb2a445d58aaea2c729ac2168a54a2c3298c53290b10dfe1c6a8afca6b083a29fa8aec0150431456e883884517e2343a8acca7f1c6228f24eac9d5146500fe41c803ea2af455c8a9c7cb22a5455e3fb9155951a2aac5d68acea2a71f54567515187460d228a7c6b70b15453639f874b09a1452e554869f157d3a7674e8aa6a2632b4456a8cbd15b13e065688a2115aa438c5294ea9949e1dec528403f906a00fa322c0f7147e28345138a5d1f6227c2084ca69196a28ea01fc03f0c8a0422269c67700cd1116784913110810d7655085bb155d04262698723007e158432584a31d52005c24e849b097e13144188f8102121d1c1ae9121223631b489f435d8c9644648a684450722452c5e883cb0c1e04b6422909e82131c8c3ac91330bf60d740d18445218a04242258077025a0eac868c2d904d93c2665a8a39197a28da1aec7e70bf6068c868835d06c20404377804f0b1609b416c8f08a2970d341a3838f01bd3e06754803f002e20c426984c5097e126c39185610e861cfc8a1914b226617ec3048f80a29b116c82480df07420d1a8a5d1430cee019c32586f30dde1bc489982f50bf6068c1ae8449061e12148a4c3cb228f211456c51438d2243a488cc17d22313aa601f85dd1d51431604090c4a273297407689f0a0f7412483d4ea99d5200fa897d049068d446e52d81e3145944660bf834ca22b0e3c1a544d3906a134a889c1a3033e02d403c510b87b20f4c514510794c643fe5b38a76a1eb29a45108c5314a50bd617382f489a700fc2ee84d2a18b020c2254fef94d6295453f8c9f92f2288a269c83109a5306618790c48827381420944d3807e158426b84a30c963814886874b082730648828840807f20d401f42939596444c56c403f907200fa068c955122a006c8718902807f20c406890f508261c8c149803f098a132c26684d31fde112c03d8c9f0a19408e30086130d8d3fbe004850d8c26180487844d3882600fc26684c501a243d4391829309a61434225807b193e44da286c723099a002489b44d3882600fc26684cb098a034487a872305261d0c269844b010601ec27a8fef193e43a435a850c993f412464f4fefa1ea112c0418cff0c9202cc7f1c5fb2265134e209803f0996034487a84d3227244ca004c38b00120d1a269c413007e132c8119132825f2a2c50e8aa9225e280201fc0d108261c8c269812f0e7e1d1c3a2803f1fc6447c35a84629fc7128c1d183470796116c05b8c2f0d6a33ee895909f0bae210c643d0590b764452617c647012224b65698a5519de288a048c8450cc22a6c6a78a9c807f43d42258083007e))) (q (ReplayFast.packedGroup 6 0x6562088463032a20ac1b14195832a08ea45bc6070d2220ac0be817f069e20d48a641359062052c3258835226216e441c850d0e46052c01f87430ac2005c09a864b218e452445b50c78ac2450a45bc6770de61bc445b8066826b2b64325919f18fe44641a6813501bd426650a8aa9148e089c8675085a1ea29a25aaca970b362a024d0c6f509012536509822714891b9e2d3914e8b7317740a544d78e7e1d2c26b45139426291411390dc8a03287c5288227213112f652c8c8114b5127652c8a11148625e4536449b958a119e5308b6714e9065616e91f2829700fc0ca8017003212742dc88351062119c3248839029612f428990cb0936127400b8723097e1d1c8a690c700fe46cc5aa85008a2720e4324816d1ed6181c289855b0b66443c04080830e461d1c863823b08c60dac1b1839d1a7912f625e814b893a006441c8649002e05b424d84a30e7e1d2c3a6894d1342135c03f814b2366019411d8b5504320dac373910105be474a373c73f0e961d34431908507460d2c05b86e6a24b29ac5578a55154243ae1908e8a8dcf1b9c4965085885620ac23f5023a24a28f24a6c74d0e7e127400c88390c92005c0b684a30982184c811894d00fe46cc11d836b0c3647324a6c74d0e7e19240a883ff129a0184492861b10564762811c8631056225c23f8483056e019a617c091157e18b46a7907a88cf20e42338195106a16e401f9085010601fc81190eb0d8e30bc865c4a32195430688290c115ad30be39184bf0e8e130c8a6912f185e0e448d84c2f925a191c3728c2f1a1e0f4c53d8d1714d945363a3911ea1d71ad48758515220a128c6d550eba046005c39184bf09861d1c35a90eb2332427c83481e3236d43ae35a8693225e1d1c89f90692236078c857c5bb17e62962811d08500fe020c81150858946453425e9161215e432a280c4a3215e421400c850104763d0c87551618d7e1b0400950af80321d1c11d84bf0a023d0c87844bd8946131425e8601215d453635b86b9002544965508a23159a23d450350f3a24a29e2864ca4b0cc22912860cad3152231845625057a29a2afa280c4a3125a14048828e052191140625184bf0a0136ae70290f296d72a2c50e8a371536009c50044679062119a322c3090901119e0ca849d106a20e423385b90e961d3439f8019002e00fc251864516d6135c03180652202086416f80f722c12dae01f8195002e006424e85b9106a119c41c86450e9a1d2c39f84a30c3618046ca91cd16d2430486a46458e9a1d2c39f84a310c6191488784d710562dac1b28363236617d411d80830d8d2dae4158065043224b46d59057170a02dc30786e7a2061b9c6ce8b6b155136ae031842b218211fc3078daa8c8b186c300882b0bc236544c683650c8945ae1d19111906a4752233c831032a20d401f85b91072119a86acad30ea72a4485d8aae88cf006400b86b50e9a1d2c39f84a30c26135c032882b0c4208646ca8b8506ca24b45e984668dcf47b454d44679c0a119c54c8e8b154d16e60ca85b90dce14543a9849d106a20e400b849b0e4620c432490d5236646d286ad0c7226d1b9e0ca85b9007e1b9c41a90d5222144d63c0900aa2530e341a450e986220e4c23d50d5893a006441a88390c92005c391874321d244a4863c94d22d91b9e863803f032a005c00c849d093616e441a88390e4613143a188310c9243542fd91b30c1225341ff834d0dcd435632490d5225301fc8d9823b23f543564a683ff069a44a22dcc831032a16e486a50b7906a42da86ad0d5094620d48f850d5906a12fc89a84bf0d6a4352886ca9f0b762ab22dcc195107220d42dc8835221916e639184bf098a130c3a185b922d629a456c8a9f14fa47e4561516b94d22b4451080f71812436c8b551fb86d633fa8fcc66116cd47de51681fb142547c65688acb15aa1de48f851f587c6322a8f9c2d7057d47c65688d9b159547be529842314f947b65498c45150147ae2bf8589102d47a65458aa922a62eaa8f3ca4f15523aec50051e599de25528f1ca4f084629e27fccff9111947863e287f4a3bf2a2c7d08abe9b6b36d444c4d6190ce358283dd07b153947761f18d4e832b20e40ca51db87de42e28e8ca770f0229e28ccc82b0c422e1209ac34d026a0d1a8a6c6611535433650a8aa9181e291a861ca131536303c52241959062065269ed1b3021506568cc8195219a143401f84a323a21d2c3a6914d1cea018c2b090c30856209430d882b23b234f423f51d9906a473407b836314ca475e10e8c08a3ab03dc37251d3a18224b26cbc0831b2d430e3a5914d0946474c1d185e10c020d2c0f788352185474e88085e110560d228e8c195219a143425185150c0220d485750a7a14e429269ecdab1a7a19228e7cacd15ae288c52a87cb1929473649690d31b3a440a8e5c1e3146946660ca8613219b4334286c8310a1914063238501168e30248cc91c1a12e2aaa8ccd1992382089c2728a14a2c72f4c5118a3d14aa458c6f251c983c628244f68a25238f089c1bc8d27885a0d5267dc62d213d14366938cfb032a20d43a2850ca36f28345338a5716ea2992897c3a3225d448653c8a4f12f22872693c1950e4633ec2f0882b069533ee0ca8723007e349c41a8cfb0e8a1d1c39f91b72242118a8dbc73f0e8e20ac1b1821d181246da67dc7450e8e1cfc39184a32392) (q (ReplayFast.packedGroup 6 0x38049254fd195a62a4479b8bac9c030e5c7008a8b150229642dd8b2b06360d941b18a2b0c4240143df84011fa138061cb8e051756139492385bb1c0217ba8b4d16914b52f9e702924f15062abc5548a9317ce2a9a927ce05249610f421f89c50022003c0098967122624145f38914a49738149258bab249b28445458cef1485492e92487d509ca287460f8a4ea36f38145d550bf815a431430985a70e7e1d343a592470b76374492484b118de192c37d86210396117c03391b7217d49263ea8a8aa48f1f5454d524597561272921ca6f148a25e45095241856a0ae4240523f96022dc291ec371147548ee076837906b13f061938fc0a4733a2c5565237842a1cb291aca67141a31c452b523394f629444bc8a1ea4632aa457c8a00a45f2afc0dc8a00a45b084c7df52278816489a915c22d1ef1220e3e1888282e30ae40b88066a45329145128bf713dd2c0e2a68b02a44f083c8d7522594f60f3451c5223a34228ba910d07b1e32463c6c4920aa1bb0e7c86e4d9f8e0a367a4f2d107108221144f2878b07a629ea90fd059184a294290ecaa1155e2fe451e521b94b6253490ccdb91489485e3308844a42b02244e1521395262a943fe8aaea42300440098904a41f4824544520d89ce21ea905d05715a5482654c8c81154d481e5498ccd150148168ad91b92112415c3c0900b14de1ff453a520394ee25e4526520183961bea2dcc0610b7141be5488f1920dd119e36a8466a3ff2abc8c78a7116ce29728fec7cf1efe0b143fa51fb84563dfa0ddc1bb1d21244637e8b1712221c5a443c88711d933c63bc8c0923c208741758cf104d92576421833312b947ce41a8d8ea3e305d40bb8348a3db27c44f98b67140d47665558c4d155d475605080c897bf10f45ef51d390ba214c24281c916113a160d38e84a39b16ec37e88231b3615dc48f8c09065212ac49c4cc586121f9466251b7871601941a490db01be02bc10483dea36b1edc20388529e97004c7a551b387e610e42405199802a037a8b6ca5d063628ba8b0ca61063628ca8a7ca830d3e2a1a13ccaa91286272c13c4f159276270c54582798faa09e45a34089811e022478a89caa29b13946d745378b5a14da8a4cf4917f544ce1d581cd090941be52c8b6714d924664b38661123102b641880ac826b0e0472840ad815a2b2c3178ad9106a2b443ea89e312b609e409a501b8fbe13a43994ffb843a110e1c583628883110c22091229f830ca44d64f858116023422b4f8181ee298a777c00f1ddd3bf62b687329bd70adc18949898cd6262229bc7a5007e14da0f9c79703e5367635186a515ba2bcc33383e7108933fe11287e11efd2c0e2a887168a6f1e9429b86730acd245e01b80350e7117e61f5901a8a1b19947fd44d38cd63e1442243b589661e5438b427997e23ff46ce887516061534153816b0ae237ac7c9425387ea214a09fc1fb1ff902b64188839106a1c7c56c8ad114d21f540568ad50ef604fc3a48a211f02078c51d906f14fa0e2c82a82530c3240e450285e5016e47846048245048e087409080e306cd094e56c8ad115aa1dec54f8c2b04a61814561425395a22b543bd87d50e0a2ab42dd81b3876a353a09fc83115b220d456880ad15aa1dec41c871f0c5e1d6489b850d04261cb409f838d235e3efc8988fc120aa100c2b285590c9227641ff843f04c104fe5478ad10faa1c144d1895b2266294c3f985910b2e04d48678d4d0ed61da426c84df043a09e428e85290bf607b425088fb0076026400340ad907229a441888350e3e1d0c3a08a2119fe3bf40d9838b20aa02b46d89039223217940338d1301b208341ef891713b214cc70386490bf234f2056c71f106a20c441c8a690e861d0467f8efd144206cc1c58a8f15a21f543828ad913c6268c4ad8a9f04a62b0c3308eb50fb204d48678845185637fc26f84e3043a0f2c1ed8787111a0d9c1a48af317f621ec07180b715ba373c194813f0159094e418871f106a20e453487430e8233fc77e8a2103660e2c82a8867229244cc269838b0c121ad414786fb07be072c0828067122e14cc0b641b3951e20d456887d50e0a20e4534883115b2278c4d1895b14fa44cc1e9841d0fb204d486784e3043a11c450280430702094c22981ad03662b74579878710853bf65108ad9147603dc1ec831b1dfa44ca8a4c867071616b440785a72092419c23e5143a0ce0d9282ac06520a944c67e09101235d44be3ea8a64a233034c2f2510f959e2afc6f887f2a1eb19ac3348bfaa1bb084c690872c8e431c843d58fdaa1971c1c39945b981b616e277ec609140a0dfc1c1833d153e02dc77e50c787b20c6c1de50b783662bd238fc71f007d3c6645b8a9093d313945f987390b76253245bca810cc22a1a322cf19152116e681c85e48a1b2a3c56a8ad915a2362468b8aad0d6a2b0a119c23300e9135e1d0904c89a719cc269446388721912209c3e9108910462f280d90c550b7e03289e8832b286455f8cef1495052e1b88319192d04d65a38ad0807f20c42dc814b0ac200fc09a84d7094620d43258412826b128c01f90b6825b29f41f18a3a807f20c409a8747029615842dc84d71072143425f8019002e1c8c01f88b7106a0654348812d0822118c82482de88c71d1c231441190ca0e5c1b186f31d5a08ea0cac67722324532096c64b00ce065416f83cb0259) (ReplayFast.packedGroup 6 0x19c8aa820d0e5a1564004515587220f7c73c810a917702b4284812f0c2e22ea73cc07f087e364e11d8f42917720d445d8601213d22ee300925b217922de73c8a188a1302b48bc8747106a142449688350a122b4c382812f15ae1f2c05691790e8e288c8aa871f0722183c9288a07051e08541ef81051242181c562873309b2487c53f915f208914268aa8835015a45e43a38745025e14240c7c6070a0222dc8a98501031e345c323418f8a0229944cd8a1d24162afc5278b67108a37c42168321044e0f741ad8db90e761fdc64886db031e0de427182f11175142605691550c0e04bc41a9153015a45e43a383910e8a47a428488b7951622dc65e4509825e02b48bc87450e8e20d41c8915522a647a4307828f07be041401d9251042a1c7c284877b108621041e5864b0692037c0b78649093e487c68b8d928a13183c5328a1d24162afc5008b671be2010c53c921f09b2142290fc3910942209429c853320ce019c82491f108fd47a65338acf12ae267c4ef8a9d143e41ec7508ac0a2ab20d405691790e8a04bc84f8835015a45e43a387450e3e04bc3179155213649348a991e9213213946c48a9b149e16ec3108c03140147a65338acf0e0a487a84dd09b23d21c143bd926b1a2e14ba8aad15322aa49c45408a5915062a2c2dd92758e0a49ce3bd81b2a4e348848aa9153072249c49398a5d1286262c5498a1515521c140d985c10b7e2d1c75a8d9f1e7621ec27188f70a5149ce272927301c636246868a9aa4e70e441ef8621051d49c63bb877b0e5a2a6c554820d190e1394931d26307bd45568a99154a4df0a3c1ef5221a13648848f4526d964208745785221a44232f28f4d1e9155220748ef509b95564164852909aa4d722dc4205269952e2a4c8dec69f1df545e609780ad237a45e49348751106a181c8605269825e49a48de5251872249428bcd1bd015a179c0979179159249ac3a88a89106a2b1c68b8bd8a4d704bc934c0ad0c161d5292ed189131945e609780ad24ba1d4441a9105189a45e46858a8ca4bb04bc41a925d24cf3134280525d825e20d492d80aca37b46f492e8aaf159a04bc56b80ad0f963334932c61d152149768de812f015a20d492e92650ea242f2932c61d0ea9497609790e7106a381492e80ad025e496a931c0e30bdd49865098c7114dd4976626921ea37b04bc056925d159a2a848de875124c2288a8deca91096246f2930c6fd158a2b5c3e58073171a324c92fc0e3043a2c8452a4d93943229d46c98c70a423003c9084bef83de2fba92ec12f106a497289ad25f151244d454c525fa3b245e46268a8d214a320292ed25924b9496e1c8925aa4bb2b2456390891979496e6269025159d49668ec9179189a255c4ef83d5158104be41a812e9ff31394021837f193a093c72082d30a12152c7fc4985942a29c44c28a2ea4af284c5168dc114dd49564a089f312f227ba929c37f1915493e5098a2d23ee27dc1ec921386fe33e28e6d24f068d46de0f3803ca2cb29b445b8b6693d329bc7d18a708ffb29743b3ca5b14b23e8c53041878e961fbc0c3893b13862a1c54083d51505061e3a686fd030e14be50c8aa5233a292a0c3c7fd169630f42978187231e467486441879bfe024c0c3452f8ece28520c3c6fd0a5e1a9436a89e9030e291c1138d1e8a5f1bf448b8cff0a5e139427189cb15e91ff64118321148a4324637452f922e307c39989b70fbe2bd2097c0ad104a1ff4056873f1c0a1d2c0978f370c024592097c0ad0e961cfc3a6852f0ffa4734702862f0c023c548db8a65157e2cec30d8aa90d3e139450e89db1336254c500812f095e30746ff8bfb0be233fc0758894a36f18bc056874b0e7e1ff48e68e050c023c543c087d5242646dc8058bab14e146de3ea80ad0e961cfc3a6852f0ffa47347028601236e484a004c61b001219e43248d3d02a2067c5b45213975629728e6c60121791ff6056873f0a5e38143a6874b0ffa38048e68ad315222b3479b892d21da0e4458c8ccd242607bc928c60f17a14736056873f24091ff629780ad0e7e38143a6874b0ffa29ac5508a91239a42a46408aaea39b288c8e68a55249639ba8e6cacd15222a84307839724a203da3fec0ad0e7e14bc3a691cd0ffa253c4cb89d7158e298c50d8abd2112374488180f7072e3a86615884507960d2405b878718561e246ff8bfb0baa3ad46e747fd815a1cfc3a6852f0e9647347508a8b0ffa2a1a750c0ad0e7e1d34297874b217e473470285e717d2299450e80f70746183c750924b149e49465e8924f83de2c62925c42d06f2314a8e6ca5b15362a648dbc0f70746409285fcfd1217e2a2c54488b717e142fe85f9135954e422c64050bf896242fc5548fa3157d42fe3c08daa9fa32a4c5409247236d14be0568613015a1cfc297874d0e96181c7e88aaf15222b342728f37171d3f467e88a8b14da296489a8a889fa342f470084b11fa218840974fd18f023114538900b14b938065508a6f14b62a6c89a8a9897cf2a6c54c8a13027e28b2297c52f015a1cfc30986cb0c0e2f5c5ec8aaf15522fa4549452f815a184c2f380ad0e9a1cfc3a58e0117ce3f4405686210e7e1d343a5852f217e284449d89c315162a0452c8a8913ea1e048e650bf8e7e46da373ca631bc628d2297c5a70bce02b43a587c1217e19cc2978f6b02da1b9c00b84f69c03)))) (q (q (ReplayFast.packedGroup 6 0x3e6a6b6c257001235b26efc36f06e627ca6b6c8611059339e53789f7230e2914549832106ee2be2629cf311e19126e53f8a6b0936281c1d8839d1fdd126e1e6831b06da2faa12bc257093616de8ba8ac48937126c2db8acd147a1bf4550825714d6269430588352181269687d8aae8b6f126c12b91830cc2439c4d285b68937095c629849b14d62a845668aaf15ae1bf42dd882300e62e34190925e98a7095c607c60b0b71126e12b91830936303c3308aa713fe422c43c4c0fa3b231344ab89df07a9126e12b86232269095e24d825718a62b1454b8a6114ea0f4c6078a3322c203dc79283b113f9303e1c883a7106a303a629c2570936339c5358a7f22be314c51e90ed1d660ec45034c5387220e9c94349e98cc22d9c6d1849f9482314c50743c1a4e2296a13dcc251495095e12b8ac5093620d4902425784f6095c24d83c114d629fc8af8a3d1d6639ba1e0c257093649fc171c661233d09ee12b827b14d62a845668aaf1bbe28f213dc25709361fbc317827b0cc227a4311921d24b509ee52d8a9914de499c1e986670cca402c3cb806e84af126c12b827b0c16183c41a8e0502e2192424f85fb200a07bc7009205159a2c64548417185be0d241a5910102e109ee24d862f19ce29ac4af89a713ce2a845668aaf215229fc8af86fd0b76208c6e480730bd60c8419383291eda038c27384e914aa2da4590887d10f60b8c45a888d08923c5c1e78183078209ec44c4ce78936339c330927e80df24fc4e38055120222444698bfb115e29bc8c7869f083a35b427e8623246627dc11f81b90db211542cf806f05fd35b68c78f19232e13944108d6d0be1339e24d883522b527a64f487fc974f19848648a6f230e0c845d3449b893638c41b683ad072e0ebc6738ac5157a298451989991431339e5e98e0b2232182c811866119cd382e88c91790cc2472a6d4c6fd0962333470587170f8236a2718c0091659126e0048b2e85bf02c40b780de84af4564431864b0936095c305927904ae183c8ac88630c960b7c718869085bf4564431864b05be441c56642dfa2b2218c16f902b04ae20a4305860f20d64a04196864b0dfa4a0c4af89a714fe2a445038a5509620c841bb85d3250e08fc38b8b1918a20aa49155287906a24b2941d15910c6095c30592810c962d9c941528590422bf2941ca6d17d222a2835c34902fa037c00b906b020a361427a8b2105c602042245281a2b2218c93fc8351c01496e92d9266935b26b42f542578fde45644318256a1ff006410d42578c96499c004882924fe496c313864b24ce43fc12b921da43a1a4651e8b671451095e16f902b06920d1c0be80df0d22005400b80af0ac2157410c8b2116d2095c171851b0892020427d527f8c461ff4311864b13d13e8e7d18a2aa4fb192c57ecafd0691499e9338a5a9c6338c4922d19f14d538c68cf8a7f22be38c290ed19f155e2fe450349e9a4ce27a489dcaaf215244ea8acc009243a192c3f7882d248a182c307915924f3296c5358a6314b22fa4935c83514c9456624d926b24f20e9c6d1919f22b149e693c927b94aa288c9258a06a4f32d9c5208a0f24ef492c4f95271a30e486a935c3910736339a922d271248a49aa938cdd907220e6c8e5526b926626ec52e8a5b14d6298c1ea8a60a48b126c87fd26724d6188c87f8a55155e42a475d8a06a1ff43fc5b3924514e149ae93389e9159a1bf489249e9a2ca47e44f45267954249865b38a6ea4b724cc4dd925b14b9303e55e8a19157e303c525525b94d649361ea8a62a48b24dc4df83d4a4672a8450989f7092e29ba90fca431f46291a90ec64b243a0e8c1d683af2396182c673521d801220b2645c3d91915472e88c80f721ae289c8bfcbf713e145e65578bd3159a455637e8e8aa23303dc52d452f957a2a1c37e852ea1e348cc533400990620022870ca5921f62a0a673cf8101ee339c52d8a0d14b227c425888f51042174a6a4c77919d934f61ba8c508e3f0dc41bf89ee8a13352493040098e3e02b43038009015a14243a38745025e20d488f471f815a14243a280090e3e184c41a90f08e3f02b42848747001204bc38f914099f7089c804471f825e002405685090e8a1d1c38f8621106a33ec870911b227e16ec69e81e31656299267dccfb147142b63a381e29a7b0c6c52c8d238f9613946924cfb94ce2a7450f8d2314051c7e07b8767227d1426056871f0c02142238fc0ad0a12181c38f4509815a14243a8812f106a05b445dd15311762b1c8568ac8917747646269097171d1c7e09780ad0a121d442dcc835082b105483d90c1189a42222dbd07b22fd14260978009237645048738c4d2395105688288412181067e5358ac5140e29fc51e915f1d6505b656b8acd1522358c5574151a43a281a068d24521310026056850911761c7c30985b90e8e1d14004812f106a33ec88c882b104a415403380d10c9205b40a8841501020d1c2db89a881a31564396820d0a6603420b6c16d0c92054403f819f062a120a67dc0ad117604bc284871f106a1d14325903920aa0e8c3008cfa917702b445d87510a1204bc41a86011c0a18bc85e909f22a63c545d591d8917704bc00488352206499c8e740098a1202b41c888bb0e3e1d1c2dc90552072019c30091190c36002420a8347041a0f7c01d85331a7900261c890552072186c88c86010b72) (q (ReplayFast.packedGroup 6 0x2a5c048c835012121b6051816d11761884436902394d62abc51e8a55140e3ed61b98f9c90db18845e9883510da2a4c52e8a47145e27e46c0c3d91e8d21b65e9886d0c42388c2dd8bd31b022cac51b4d818c4221941ec8d8113de0e0c6c38a0a9b0316ec310842d1b02265271acaf713d522ee5e988bb15422abc687c5bb165639fa45dc8bb106a2f4c4368d0f1c6a28b454e906d153538d62dd8b2b24163c2245dc8351175388e5168a4522d2302c4fb48bb97a622ec4364d0fa31e321e65a8a2e917705b4051850781ee218c6c340a38012028c2838aa1155e16ec45d8c870c3a20d484f4c87955e218430e8e0b0c422a4452a8f5b140d22ee0518507147a2a8453f8a6b079a3db43108a068a0f028c0b680090a0e22ec64383911c1618840b8861d0de219242aa883520aa352c3934c8782da028c28388bb190e296c52e90d7147e20d46874d25844e0dd4664ccc91925343e52b8a670f9640744bd89bb126618b453286690ef6353c59587050ed60f94192832311222fec4668aef1ea6139c5c14c87990e29bc5388a410b760c8459588a8990f00240b680a30a0e22ec41a87fd190e402c3bb8ea906423d4481148bb8012218430e8e0b106a188489680d19c1603445378a71148227cc7da8a6c81a3382c5f58d911d7e22ec2dd80d097d7084c1d38fdc81a3408c890881f0faa034245dcd092485141e051816d001218845f5850713e2296c52b8a2706fa0f8c0618c0511760d0a617c3e30679141e051862117d6141c6178a7b0c3a29b42728ca3115130be0518507106a442c3fe8c2f1a1e321e643900a9a1f0c6c3108b2b1e4a2802617ca3921f228da3feca9d21f22a6a283c0a302da0024430861d0ffa37647f4882d06da20d42838beb952629745388a2f1ada27e2283c50714ae29bc514912714f1141e2838a5921762992283d10b0a0e16ec8858beb1eda28ac51b8c3109ca1c14692882297d727b418d89948a0f2a0451689f7142613940218507117633e23fec0090ffa2f4c5498a5d14e228bc8858f250c4227e25d3cddf06ee27b23fecbd310c220b41b68621106a1ff452b8a6f13e628a48858bea8ffb2f4c3fe8a27147e405c4f847fda2161ff45d38a251e4a27ba5d3c5bb186626565958a008ffb28b452289f701da2652051c7fd15422b1455785bb21523e8454880a3115a2952051c7fd158a2abc03980e3154216ec7d08a91014605b400483910c462da4590828f206600aa456c5bb18e6188c50340a38ffa2a8455785bb14fe2b144d3895f14d605b4387862f147a0c6c854915f1bb6208c33180730e0e1c2464280a31c691ff668787fd001230bc456886f1c162e9c63288b6974f00240b68d0f185e22b44378e0b174e20d483548ad9a1e1ff4004816d1a1e20d43f7862f226a0d44313810f00de45544a589d3154a29d45438abf0b761394711900b16ce0ca43c387890cd632042f788810d6622b407a51558cc245548accb6714e145560048bf480df2a5c5498a6f15020f4c20e869f1f4220849338dff0b2a3cc40375135906a2e9c4f08aa5149616ec1908e22985f44d47c68835185d44d67c687ef0c5e44641718aa522c216ec41a8e22a233442c54b8a6f145a499c20e86670cca01bc805829f218d2e9e54b8a6f24ce192c5d3900b02761ddc883c6490aaa1c9a860c2131c1d41ae330862c985f442c617502390461c148904e6f876220b2687c16d001239bc8118d0f237240de86b90109a1f188c004816d1cde408c6878391051e20d481989e1157e0f7c4a5899313a62a9453a870501c616ec8058b6710461e243c3866b064e0ca4446920d0bdd278633091f913c140ae33089e193c229c2687c00902da39bc8118d0f154a292c2dd8c250e0a3b62687c8350cc247fc4228b670b76343c7148a40a047188c54b8a5b04ae48cc7cdc391206539be7378f8da372467a737c6231c6239bc1718eb9a2c2442c53a8f25146539be4fe91f913e538c654b8a6f145a322e76089f6917707bc75c4257a30e291453789f706ee2a5c5378e7b13ed05b612b860711762a8412b8009191618740b64c8b955e2b34430861d1b522a425c3d1f3201522ee45d860704ad26561908b869177322c4ca88351175382e1c8882c9adb0f4c7b64c3386420ddc6194c8b8c3a095a5f3cc4d20b1265612b8d6d06da2f9c4ca83970c3a0e8c1d683af0c0e2f4c6458a63146a3e344ff4c8b97a6322c5138a0d13e23c6452c4c8ba2aa28bc6458a14932b095c30382571ada2f9c705839107360e744ca8a63144e28344f88f191cdd26566b68e0b0722442c1a8825717ce38c453b8995146a3db618d8f249c6335b4705839122160e6c4c28d6d1c160e6c12b861d07220e745f3836d10c2002471889ed145625045044e0b84ae35b41b68e0b14c6435c52b8a3f1eda0ea41d88a2717a647d45064f6d94ba27c47ad8e6f8c3a2962705cd6d1c1629dc526841b064239bc1d88979143539be1b68aa715f227fa705c2571ada2f9c43080090c3a18847058f6d14e2291c1e983211cde3c941d38a2e9edb1874310915517a60c841d38a4324aa282a5f3cf6d07460eb441a8be69edb296c54c86070c42339c1c8839b24ad3c661bf80269e1b494c50a4d65862209d413b81e7206e086c24282bb1ac939be523924b142938c6885831b17d6382e4fa8da913f138067748b7103de) (ReplayFast.packedGroup 6 0x2a4c54b8e310c463e8454050e7940e3aec52a411ba2aa0cb408d90e7244620c455750e7a26a1a4c8ad916b106212f62dd8a6b2372439c25e8745202145ae87d915ba26a296c54b883101230244550513590621a4c89a90d714b646e45fb89f10c46437a89ac32d22b60ebc43180f706221d345a086c7034e44d28adc32d106245ac8ad516f8e962cd28b5d0fb22bf4684557515b90c62a4c71191199fd203da7c6c00f00263e32489c00f002600444894fe7876235027c6c01112cd26963e18a9a82e31d447f3411b82e2046c4188a6a8237046c0b88831134926161e689849cdf0f3418d8f251b8227aa08dc17102351ff642a874d1cdd05c641e81711f1a456487d8a6f106a1ff27c6c83d065a44647c65159907a463c8ac51198fde20f48ff90fb107a0cb43179118a2ab028c76e9154812b030c6028095068145560518a9f14d20c6c91c4edd8e0a3b725cac5ab1729031606286630ba944d60e284829ce337248968af31ce203142ea512d8f1e07f458b495d804625727eccef11fb126d600a89b4a20f1b2c08850218e824082825c5bd20953f363f7915296bf0fe45af411386fa044a367c08b0d9d3de66f98fcc9acb219c6b24931806a24c223ac38b08e93b2e2748eca998b008c7bc4069865a01a2376c6ed19891f6638287d898d719346354db390ce36ca60cc7b7183142ce18d916e974f11345d3506d90ba46d282cc38b17893e4e2a18f929fc3178c7f04565857a1592115caf317f62b741158aee93830eac4e04df79bee12da4d6c7a90e511b3e0d886cf13593ae635081b10da908ae3e7822b0e690b3e3e782cf0e693a863e68adc85ff0bfc22a4e89813a0a1a051c831014538668c28a8714da28ac75989f49aa32a1c5368a2b1d8227d24b6c3cd12d91ef63de8a66990b10746424d4b9c0a208a428c8511afa3a0a69cd0591556280c8528e188f7b29ec20e90b28937206c2c085b088d712c452c43c1944a292c75989ee82df22bc0a3416d9aa22a4a051c0a30c0e05bc0b68397075a45aa0b6c16f1d720e9c1c88835125a00240b68eb902de0e4441a906d074e0db41e0912d14e90f061e086611d11063e550849b147905c68dc8bed14ad05be051816d0012182c416860f009e11ac7ee817110c620d40c78ad715a61ef423a926d24a226d42fb803b042a05bc68ac7271a9612823decca11259063e0b680a30c160024416817110c620d42358fdd0c1e013c68a818f15822afc23a9251136a085465e8d4f0c960f2c1a482df01be192403185550f7a1c9a68ac0a302da0024416817110c611ac7ee860f0c16013c8a9818f08ea49441ef89b5042a00ec8f48d150cc221043bb872702df1554261904900ce0d240b7817d0c91345669c8a8088eb084c8d7847504ed063e41688630c1e182c027818f19433f74109827704e60c1411e4c9f95022a7468a8a9a82e311ac051816d0012183c305817114d62b1453f8a07152206e464f903324a232845114c9f97d6327c52a4171801205b4051860b08d6183c7508a6114ea2d9c805864b0eee05c4883512d97d643b6525897914313a86004816d0146183c305846b106a3a8452b89f114b206e4836903324a23284506506d97d61b92750c00902da028c307860b009e11ac41a8d3b2066434c33087d516ce24dc4df897f1d42283a744cbeb22421c143ea8b671482324c5074ca183de328269dca5b152e29bc4fb83d3083a06e42298381142611541098d3a88d7028c004882d0c1e182c0278eb910c620d48a9906d15422b1451e8ad7140e2a448768ad30b363a24867821d04ea11ac1b14e8995a61c14535831b13ce269c4af8a5506e61fcc3be877f1d2a3e547448d4d15d941b60518009105a3ae4431860b106a44b461b844514c22b048368abe888b1984222512d80123ae4416886314b62a5c516809187b2024275cc0a30c1e44b40cf82e385c6298475c89fca25b028c3078aa12217296c54b8a6f145a27dc885876783720df4230c41d08a5028e00480a30ece118487cc86516b521b652d8a9313ee29144a680ed1a3d1186004816d0ece028c1d18fdd10da2a845628aaf215216ec5f98a9100e6038c87c8a55166a11845b450f9915a2a82436c86d21f2449e8c78aab197a2e0287cc00902da21b483d8623106a488283dc1b30b7620d48a9907b17ea2afc93a8a60a1c331fc942507b958241ec8528879140511861ef846120af084c8d7426584ca2a4a0d9ca9d0f962a4c54b8987138e24fc52d8ee3106a2a6c699877b0ed60a0c0d98c398b8e30e27eec20d1fb906ee77886610d3e2d846ff81baa0ab16ec82a8a61147e27c434f8c72a0ab415419089ef1496432487c50558b76208c8088bf5219227f421680ed0bde1cc41ad4fa39176343e3118a8091771f2c934486d8012028c59787678ece29ac5508aaf147a0c6c6874767814600244368b3510ca488c051800910da2cd443290570c461d9c5168fa314651d9e051800902da21b459a88651886415c311876711761c3c41a831b0b76477c82a87051b12438245dc8bb14b5415e051800910da2cd44329057145a28cc4f6866121f31a7c43c5057814600244368b3510ca415c52d91b921ae45fa82bc0a3001205b44368b3510ca310c38788bb106a415a835c46b04e9415e18d905507b232d46a79056a0ab2b044ab899f20f642946ed48bb87b2))) (q (q (ReplayFast.packedGroup 6 0x22b630e881d232d15fe051869301a218742bf8691190229c45578aab07a6353c5c04691951a2a4453683d31a9e20d4545457f95262a745db8a8081a3218439f86210c3a20d406844bd874e09ee3a390328377061c41881bb14e22abc553900b0f022e020ddc1bb04f6028c34984bd190249945c3852fa2f629da28bc835222d12f613d80a30d6e1ae4349862f10c212f41c88e0b0c423fa43a5883517a207bc78690d516323c5225ec5bb184a29047e58a55201632043bb8bc1148509ee418927e830f061c05186b90d6e3cac1608a2f0d2628b42dd89b312563204515862313da208c2f5891f1f8106ce6408a2a80df01bc54f8aad158602b40d986fd159620c45fa8ad8836701bc5568a69023628ec0d98ac310622a7c2dd8ad9184a1984529838b17cd095e3a49032836701bc5348a7d153e2b0c8fc8e868337084c7ee807384ee09cc16b823c80df01bc08d807310621c1473f811b00de01cc0cd8705103a06ec5c081b31db2095c41a91de84af1d145fa419b823601bc039819b188606ee41a8e048337046c037807303761bf440e80a30d2630b45538a4d157a3e84544862318e627fa0c3c7051e4501ce0518693037620c40c3807314ba12f452d40739062061c0cd8257158a38cc03980e317fe2c8212bc831224e20c412b8edd1062188c3a2907a84af06cc41885b7106a4414615419b9062061c051869303362abc5508ac512be279c7198a550b763b2c0398e230bd5066e0c38831224e028c0c388310d26066c0d982570e8a1d1c41a909a84af16ec12b8bf304cb309452142578c4641520cdd259230643ac52641879062061c6168a5d14b6298453589bb12661fbc926418790c620c4051869304ae061c6218b350e9620d485f913c830f028c0cd86c70b1215fc12b8863106230b41328aa5155e2a9c0c388110eee30aa132cc2d04ae16ec597874d0e9614bc612921e8337095c43188310746028c0d381a503362da423f83cb04ca2abc8c7884484cb44942dd921704f5095e431883104ae310c59a874b106a3f4212bc0a30d26291412b91970c46099212bc0a322d229141908a9304ae2a6439f88351a8a2a6c4a68b830bd20d6a12bcaa122d229141908a93030e35144a6835b0bd21ce20ddc44d01461a4c5138a2f1466095c51c8831145a28f40dd866110f1095e07b874d1a8901be12b870524d6095c08d89e10a2e20c405186fd103a1a4c437806f198e1a447d188ad14ea29fc7d08bf50e8a45927d1ce0b0e8a3b7641a9221213d22b63828ed923f229544568e2693c31bf40518d971a32145c418806f0d221cfc66389e107223d0c7ee90330475331e8ac8aae93c31bf4348873f13c229d48158a7e93c31bf4348873f0e0a207c40e8edd1ea243b46d1873f13c2257c4f389a714aa288c7658375198d3b763bb87a120162b4a348cacd14ee47e455e4517945a20c428b42578146046c12b8a270d22297452d8a611b2e34647e48b688d23297452d8a61137624cc86b80a30d2628fc3488a670f963a3c2f584e91c47139c58087348d23297452d8a61137624cc3f7883114d646e41ea8a630e7e40da12bc11b0d22095a69fca0f21c6290269dc3a71a7d340e4ff8c7314992f9e87088228d23028c4188d971a321a4c28b869116d2038c5f3807315892f9e5b480e31d22456245dc5bb17cd1a4634988bb0c461a4489d48bb8d22439c5574691a2b216ec6128a4121922d9a28bca33147a19843484257823628b4418806f954201bc4378a9d230622ec54087451c163e8c12b406f8c5e388c54c873f0fde2a8454b8edd072201bc31192331a76084c28b91311a053b763f78aa104ae188c0374e238e1e49fa5f3c0e30bd9046e0488a69153e2ab42dd8edd1bc502468aa809117ce046c382926a82371a4c08d8831065a1bf43828e230c3a456c89a88651b0e078a89ac6fd103a44d4553515b8c423c34621883523cd046e418811aa26b2fcc544411b8c5e1a4c365811b0e0a187441a8aa9215f32045454f0d954e38c66408a88926324c46284be7a2aa02443498be71c622972745cd01104538c652d8de78c3a42ba6b2c77715c92f9e418831b22aa02441968de71c462f9c7458aae97cf0cb435c86b71bce388c6b28e3117ce078c3a390fb154d38c6432862103c60eb4374861d009e43ec4b48305090601dc13a4be786362f9c4114d6587b20cb46f38e23063618846b28e8b063627e45538c431e8e291a6b2c3d9063635943a690fb1e1a27e26b2c70f07b20c6c19690fb13f218740278d651e19388e5508a9310ca38c48c1911b0e8e2cd47114e31952638c454c8c431c4718847114e318c3a1884387804f249e1d346b2c3ad1ac9379e18d86cb0c5e046c87d89cb1286262c5388aaf16ce10741e686690cd6208c2e085bf0ba23cc41de8341111a075c43d4bc190c21d2c2d78bc098a729dc79289fe82370c6c53789c7127e2a841e68b67083a402c2a88c528123455408d8705106249ac8af881d1c621bf43829135065a03dc04887090e0e207c3498de70c46483c3a38e2717ea38e2713c81d1c4d379e76c832d0952257c4d38a0717e6376c32f91811d1e12dc0738de68123024454b5135865a456c3a59134a2b71a4c196920f0e7e44d607b8d4590c60eb41888b410d8e069c6a24e318e0a49ac382881d10620cb4718883515a612a455f4e3194b6) (ReplayFast.packedGroup 6 0x1ca2038c18502b201c285fc7870f1222327ccc7911f3114262848aa0a15f2be453850a1954a292c53a8c3313f93f6677890f51fb1427e4e081e70479426e0a383c285630ac414843a584260e941a342f985f21dfc3fa5093845e3dfa686c037006634344c54ecd8efe3b32841c1b913e9420654784b115952b8e54b8ae3157941ee4b88f918422019a7c2c6a11f212f367c28bcd15e60f3c228506f879e2bca0bbc47d09060fcc82482bd02ee105a4c2c985145d41ae4f58c73141541966128a5291df23bc275505d96aa2a7282aca97150e32045525037952e318c552502b82f212027f1cb8f159932ce6598a3a9fa3013428d4b9d949627bc5ce8a409f8329645318ccd14b93e365528ccd15793d1e61c88229df320841df4d2f843a2dc2570c4e501da300c77c8d2f103a20842e387cd0e722be42108ae09aff0c2c6bf420b84161ca278ac3a520653c3623f90a1090533860e28ce09dbb2b44565878115b1273656b89cd14f539361bd89ea9c471bf48ce49cd9406294456089cd14cd311e3c58c469b034674272881d1805350e5838e4d042e01942674cc5a0ba263264fc0d114dd30de3bb87272209105620a8a3497d3218c59a49a5934a2a7220aca9918a628d418c8a4c814701bc04886b51072028a048c06f0c3a024213cc415140d06ce56b8a2314aa438c569418786322bda068ca7114823aec4f9409180de09e441c8091014603440c38693185a06cc86f4b6b96d62b1a360cf8d12d23204489427980de20e404880a301a21adc35c818704f21b040d9883114c6299c6268a6a8d8301bc048818701461a4c310804f1c3221b441a9153213216ec360919b18e633bc4f54303860646ca3f5c34900ce1ef60ba84848d8342bc54d4501809e09da233c2e30e4e1564033444586323d1a20aca03189a27fa171c72b05761c9a119c2150699063e03a906480df01bc305883500de20e40c7862f046620c4183860f05c61054496851322063c343de8f1517d229949258a1c882b063c119806f10c6183c41c80a30d821afc1cb89030bea01d41b342e3831e08cc1838839188630b48884233906a08cc4188414846720e441a806f01461b0435f8693031e20c41718501075a1d1c307804f1c32119c22281ef04e608cc0394467a2a62a5c64f8aa0888b2f4c2338c37210611145308d8113f90b8e0c78831106a01bc41c80a30d821afc3f582e3223d1fae1cb8d870e8e183c2fa804f0fd6459c03a906a925b49ec535491581860d02481c309087a388a323c90323ca2452280c647125a420c280851292a7254c4cd89db15e927a64a7899713ae2bd2233ca3d14aa0c6451e8a55140e0dcc64b4307875a218c6a1419f860e08dc13a418f9072028c349806f10623f040c7860f033e45a4756921a833f3fbc0cf8a5714ea29044f98a0f06f227a20cfcfef08ce19840cf91ec88cf43b4530419f8372119a0c7cfc1031e067c418832d00de20e411f874d0c1e0e9c305804f033620d4702920520de2a845358a7f134e3cdc52a8edd1fa230941e78d4d19893f467588acc9f83067c037883901461b0435f82e38bea39c20cfc06f107220c4307819f05c6442a7d1d0c315313c8e40d881105b60c4a64aca892492284464a8a429e271e0451b4f11820e16d276ecac5140e29fc52a81b906ee3b72786ca4d148636b46854edd8846114a3dec9f514022fa44ff46e587c62c3a0c7c18f0f7a01bc41c90f10c161b9245bd2350fe6166c45b46e590721ef40c7849d106220d449686470dca345c890418f80de182c0c74e6186ae313c84949d594c22a5c53a89fd146616e61e68f24831f20c403788390f7a183c02785b910de1d1c70c8d4106da063c8cf89d523722c7c73090809d5b29bc4fb8377148938663a383a7033537c670c8a58981f37c453c47bd80de182c60788311072028c037860f0bea20d420a87bd072249ba607c83110de01bc7188c0e9cff06e41e684609ce339fc59047bd9ce23f8c3de915301ee3a1e52c8fbd141939fe03b8b689ce303dc52b45018a0224b433091c29c630e6c6a04df1957e48bc6f886d898230dbc608403d807600f41b3406f907201ba711c48308fa05dc0e84de78dfa47326ccc86322dd35163308c62998f208c2e9832506463c425fac7b11a512f06030821512e12ede396803f0e512e1e18e8de885e7107c179845692632fe460280e71261221e27390ca8093012444384b6970313946cc49e18e7e124a498c65f1bd122b663b89ec81df0c641b789311919031634f85bb0bd6139c274912d1e2639c40628e8f19fe3ad44468add01de21ea376c6630dd306d436a41b183621b62367c037006617ba29bc6cf0da906ce05186b90d6e09e434981b3106214dc348d1d9154d14de0dd91830b76187489a8c24837745f452a41b381461ae435b8279037606ca13cc3a310ca419c1b186e91d5a459a0ddc0a30d6e20c41d188650d7218bc0dd8aaf154e25a413c83090fca1bb424290490a6e157a0ddc0a30c3a1a4c0dd457fa09212120ddc1bb0dfa38c20ddc5bb184a320452141b38c3a0e8c4328f8d061206cc83386e9090506ce54c8a8115261a4c52284e50dfa24fc4e38c25167617145b88b010be1061e0518693145a28bc30e81b281a303440518a5b0d26379c52e40d1830e06ec41880a30d2615fc38280d10c3a22b43488c811701)) (q (ReplayFast.packedGroup 6 0x63e0088013001e028c4e8873f12ce00e4196818f0c96195c49088550f5e20cc4298d1b099e1c9a0c7c0110026003c4b380a313a216f439f818f12421ebc80a85d2831f00e45f68086807301d40098011001e00e43608eef007a3f2c0c78f2b07462d443a5873f1226241471189690c1e18046624b5180ea004c008800f00721b040c78b2f1e551b063a68b50831f063c05189d117de319c4b486a90d81319e5f789130022004c007818f12ce3bbc1968c67120a3c64307890a98cf00440098d4297df063c05189d10022004c00789670c3a188c7a5890b0c9a2fe43058968831f186c485860112d23bbc01e8fb11f9500f60098011001e063c1cb803c831f063c309904b1216021c7a581b9001e004400985b500ea2c84795837d18ce24845f7836a98cf0dac20c8fb8831f0044009800f12ce063c1cd85b500ea2c84795904b1216030c043837d224a25a430580110026003c4b38eef0b6a01d45908f2b1226319c9088d438e7e350a892d04b121616d403a8b211e56179c0088013001e259c05189d10d522fe405189d10022004c00789670c9a3d2c30e86c0a0970e740c7501f86de407a749c5c51d25351e0518ac50ac6449266bcd47155d1f5e2ad85610df5154e06085d48a232aec2b18cae894b14943eb8768800716f460388410ba60aac0b3854f17f6220402a88a311da243c2528003018e0cd428885531045000e001809f19ad12962de85d30a9e12c425287990a22031c04f809d10461d8482545118ba6153c768851115dd15ce001809d209618c42b9852aa2ab1a64369513d8f9646f289dc281077941be1e8906ea26b1a6455d4d479a8e281a898ca75149627f46198a609a8f29fc6a38a54a24f2a945578651154502be4c680af1989351e8548c219a8e26c2492ca4913f629cc1bb8c2089a3215442987b716121ed406d85e5124a00642684c2199fa2a8c4fd8a73142e363461050a194de27dc7288a5a9d6f4284530488b9b4644844c7894714922acc4e78a5f142e2a1419084b10ba636e481e8f9f1cfa3adc111888aa01b2d8480e88410daa1b6c08e84570a9640a434c86a30d4a2fec4c7900d142d44965038a7f157644860dc8f7a95c72a5c57185d2a23f31cc5255027837231cc8138a48a2272a942dd8a96a2231aa471e4d31948a2a4c0b68e1f1529168669885a11525368e6d19170a21736b452a50f595662aec3c08ab4a1e3363455150ed952212c456650b78b5a3c8a84fc0df02fa214a843c6ff17c941c6524842314e534c62d08d30a0cb27e45528c7714e13e5e53f865714dd3c062f091129cc32104422854502ba40ea694ca4b0d322922678c6991921338e5e98ce11cc228944f78a411d8228fa670ca3314ea292c2118c10839f073c0334bef906611223c6c78d19c52f1610a806697771c9c412885296fb1ebc66949c189be138c56f46e98ca61ba2120cf8501e221ec44c841f04460bbc7808f871119059658b87f502ca0a84120918c8383070454f46c795322acc3268abc8ac715ec55d8ac50c9a2a822afca35156638dc55e45539eee1c2c3cc45119e8a0c742bc87988a1f0f2c60344fb97de175a278c45108a60bbc85b44bb834a1b1a1a7c06716ca34a207fca9f038216842ea40fb8c46012c07d834f01fe1d241d5882f15a22b546788aca847b2df400940ff81f60d3c832860d0c32187c31183ab009603fc185806709f603342b188db09e212ec28d84d915b620c46df8f9681ff03ec1d58bc520ca27041078067040a0eac025827501f610140668131236e01dc11e80fe89e3101430f85110a1e154c1a484a1019a236a1a7c40520ca186430f83ab06221d3c4188b0923a63eb42ae868c81f7188c30f83ab0096338405b84f1069e157c18880fb1379157e02583ab19c202dc278862305250d3e3a780ad069d11de5508aaf157619345dd434f95862b5455c8ad9159604363c58d5281ff12ec00984ed069d03ee1a48ce1016e043412a80fb0756234483280ff009613c4311845f08ee2d5c82982e50abe0a4a670c60d0c32187c3118aad153e2b646a28ac2847b0954670823ca0cb03ec1d580d503922342670c43f19c1414e1d5804b213e09d27cbd05317222b52650d06514d12efe56a8af115a113be2d084ef0ba916862de85bb1545158e1028405210d0d3e2d0851a821b0eac1a540fb80960eac09484f10c4603ec086834f080a0a4a278d22d0e923282086c3ab0c4604a407d8213178a0a4a07dc12b0756012c188874f137a27040f3810d2092081410981290c4613c401d8563097603ec1494563825213ee1d58bc481f7012c3a785ab01f6146a278c2130252188c1d5804b01f22f14149874f0b5603ec10282130a36158c5e28293062220547cb827489df15ec3268aba821b01dc13a847b06c208f203bc08300fe0c1413a807708f503fe824907100cd03ee1d5804b021a03ec27884ef01fe00ec5df85b4821b0eac02590ed04ea27040f384fb1a2203e411b85b509da043227dc23d010601fc27d50ed8c460c441d58bc51e2a0a4a086c03b021a43ae102823504e513ee27d80170219439e04f816715d943561d18db085b7435c393808305b6435440850d78e4e160440d90d58a223922865c5cf0145432630080a2918716740ff88c31201430e8408a9ea15f29044f98321215d14262848a9c830b0ddc5024159842a) (ReplayFast.packedGroup 6 0x5411d4407880e37e2614c85308ba47aa5e6c30920f1021e04389f6805b00b41ef441b9e863d84590424b8d0230a2111c41d1da9011e1ba841b05f631ac75c85930b322f344428add008e088c12551a186f22bda8c7c405230f217c429518581c649b28c0cfcd0ea945fe34f8a2e9ca71aa4729517d8d2a32028bdc82d0c0e21ba8bccaf7142d427e1a2909ea107420c5365171942e1a54835516f8e8a42728b5c74718c9459e63b8a7aa2cb101458488070f7a0d2216dc2db056a0c4a8afc9670f5e30b442a873f1782459486b82db0625035606a915ea2cb216c5ee8f2310a616b4741515f871e0d223ddc0cf00f105663dd81589a7b284c522894d1a79456e4038484a2b318743038a811db62a4a895c8591b0d449653789f701462a5454b905d03721a6436c4e0d978a0d1a1a7c7a11c190c5623f848505b20c52065c745069d026e09181250136032a3f2c7e30fca003a891c199032e0daa77ec61d10dd1f363e68efd0fe523165018a51120a2aaa3c7ca3117fa28b239bc1a7001d0cce040808308910cbe0518dbe859f1bf425584b3004a16f45c687cb1722208c48b81df0c6218ec39b80a90ae221ec46488f70a561de48f08b0517c62c32118c1df0dfa195432c8165111a3d9c462871b231a0ccc1184165a25a1e3c0b2423183be463418c832f059e08c27e6c74d0e8e44944178fcd15922a246c48ac69f9b381430980a322463f342f3912a9f9b333c55b8fcd1999448e2f385a12246290a892c613014618843a383a706a24564802825922b6449454451598bce1d1c3098351014616843a683a706ce09641a580b7105e454c8ac920f240e3abc89251598d52454c8ac8a84a2b7179c05185a10e9a1d1c59080e3105e17b4354915322b3333455951258e9a2a345428a43171a387c10e80e31641448e4198c2514b142165468a91189a2a22288cab70a222aca825c60b009d40565468d051591157e2af89fe9f972a9463989fc9f6328e44f68a33145233745154f4b945632045174ef38d4a3bca277c5a120aa13bc8cb4e79952e2a5482e8c7a8ee71c9c3bb83911fba084c6c983df1c16042c03c86070c0217dc05184a1109614743b98e791e9630ac69992470ed22a6a7a5cf3715a61c143b44e79952e2ac45fe8ac49b270e441ef807f0346364a415cfdd06960f7c0949189200a131439547eb847e20ac307860113fa010c3f58a7507022e2463c81ef17a240c23f5c60f13fa08fc3f7852d149640c41bc824f03de2e6c4ee8a608a5b183c4158601051e028c41289b517a239e41ef8079042a1c8c2fb84a10a7614b47a19051090514ee8f881d08a5b10dc833843d0a7614b482d883b1d061faa3e9c3750fa6324a463c5bd0322174c80980c10176231a795c86724013bbe22f905e9d17421456c4dcb8e521c9c10a84cd00cd371615d82189b5327ec70f89f89a871a6454b4d378d322a1a695cabd0d322aca21dc43b001d340e5568e1f15713406524864d1495073e42c8b5a80f7217c0e38dcb08fd01e603c807a80fb0e7c6d89049039d01ee03e807b001d332654f86571571331637e85a11d1516e66808a45148227bc2dc8a3e96f3030c1e6833c831f16846df818f1a023362580c9f9142a2a0c5498f19154d27461c8818e938b0e3c721496981b6019a4b3c7af17612556328881d10821d8431d493187562de2490c749172d236e5218a450146292402d8a4b1db6236a48cc0c30321016e2cd805a921720c44858a48922723542728a42921718743038a430c26291c6678a4491b7181c52348d58d5217aa323c32d079a0cec2da8e6f23ed16d66298a98831f340c5534087896227d2042c391069101d60b68e1e80732a243bc8a8a805f34dc54c400f801e448a00dc3110e9e34aa009c3750f9600461138cc8801f021c4b480110026003c00d8f4b0c26259c2dd861d1226028c24789d08037004400780130072006c3e5818f122600bc04389690022004c00785bb0c2e259a017c08712d2221c34f818f12260044007801311aa021476585ed005e1cd458089550b6a01d45908f2b0022004c00786231216185c4b380a31c6e2742017c913010e25a40088013001e021401785b500ea1bf438486230c2e242c4b38c73126225545908f2a831f021c4b48011001e004c01c913d0035021e3038f4b0022004c007860112ce028c4e8864d0c1e242c30589130072006c66e8087031e248446d8e371e55063e00986070022003c30080390c16006c7a589130b36028c63d89d0807b193436d4039831e00e44898617007a3f2c4b480110026003c01c89130c3a3d2c4b386231d7a242a0c7c0390c16244a01cc18f0c0225a43238039121524162e188f98d5231ca01cc18f0072021c01e8fcb11ca184c7a548e58d3e3082323c61b031f0044009800f12ce239405189d1031e241401e8fcb0e9a3bbc01c80870c8e2484419897911f1191e2de864691cb0044009800f12ce063c48284b1198a215443089c5123237144724cc5814627440098011001e063c4828967096216f42e98da90c9a25a43038f4a91cb028c4724c678c9a174a323c4b1099f195c2e9418f89fa1cfc0c78f2b17d6133c4f0803d002600440078646899f0044009800f12ce028c4e88039031e3cac39f8beb099e271432b8bef8b7a2d4625185d2899f1cfc42a87af0e4e133c2ad80651e45)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2c6e4198831031e1d345ed839d0b862acc50b8a3114be37045394af981d624e2492c60114e2291c50a897914b923e61d18405069213462ef84d08ffb186c41788310c021ff452385c314911ff6418818f0e961d343fe888b942a33bc55447fd8b862a1450b8d8113f516e65088bf31429157e50d920314c511ae4178e04873b2a9c52e8a2f14e2370450a4357951228ac52c8a111b8229b2120ccc51531087e5128a0b148a27bc78c8a42831f2f6c42a8831106620bc416836d031e1804309861b1b7e087c5b18fe91a12157c5e98241073a293c1ab8a48873b36fc1208da30abe2f4c67192311b1a0d5e37f899c8483368c52e8aa513f228bc7598a70843f20c442a818f0c02184c6df861b0c2e20b41b6882f10662f6c10f83910746157c1ce90cd0b86090488f89fc8483170c8b885c31b4609047d08a428483090476489f08483170c1908c73124625ac4d589f513e60d5c81e8ed30a42395c120439d924a2ac210fc83110aa063c30086131b7e186c4168bdb043e0e5c235839d0abf2a9c52689ff19722aca235ca31145e289465c89ec873b2f6c4178855031e180430d88310c2636fc416821f072e0e7440e8e9d0dfe46921cecbdb10aa063c300861b1062184c416821f072e20cc5e9861706da0e74523899d14910e765e9839d164611aa1cecbd3073a28540fd846b8e361c6419f84a30eee02dc2f28ceb0d120c3c24d439d97a62be44fd85c313a1087e0c7861b0c26185c3008bdb105e20cc4188dbf073a087c7c0439d81ee29742e18a5e843f03dc8db8a2714ae2c8c52e8a6113e229640dc871b1d4617aa0c7c855105a20bc419883117b6063c31083a90c1e0e743fe8f810b4203dc51388f9147d063e42a882d06da20bc419883117b6063c2dc8607043e0e4468483a31f4610561e0841514c6157c52644158782105444589ee882b157c235841491172904525864d111510562af841514c1157e2de83211a950f0650b89fb14be492c524421f90aa16e4303818f105a20bc419883117b60f042af88211602087c5598a1713f623d454a421f86da2084598881d0b7a271c4c38a991536284c52d8a8113ee47dc6628043072e33443f4871b049e0b4c257821f1cc622322afc55f072e2f4c6688b1b15322de66f78a9a96372de458d89ff13fa021c6334b1b96362af471b8a34963737c458d8a331cd628aa6f8ca191cd628425bccab3142e28c44fd8b1b1529157e2af8cc516f22a1450b8a3113f63a6c47a4cc5945a29bc5098dc114b52de65bc8a19150e27f478c8a3296f339ac6f843c1905a0db45b18fe90abe0f044fb89fb13fa021c20ac5bd18cd0f066d183c1082a2c045b585bd156229cc7598a5e96d729bc54b8a5b079a4282580ca310b7a28b220ac55f082a289c7638c24882b105453a8a6f130b38dc539441597a623e41e68415104523e653286ff191916e675b88310b422154416836d10662f6c4c28b631fd22f4c6d188f920f22c042dc8a9316f229722dcc5a116d61aa463985b896d7292457c8a5e960320cc4188cc513fd261675b818f10aa20b41b6882f17b62dac4c289ed13ee27fc78789ea930b2f6c0c788310b423adc5808855105a0db44178b6b1066009c4c2844d072e2f4c7088af91ca62932580cb01145d394e5128a0b1e32291257cc42d15f138465448e110dfe30924c2cbdb10662154416836d031e3adc0138985151228ac5408e6f14d926165ed883310aa20b41b6818f1d6e009c4c28a3514ee0c6c32349859d6e46cc42a882d06da3adc5ed818f1066009c8af89851b8228b24c2cbdb10662154416836d031e3adc013915f1e3226147298c80804f289c52d8a63141a009c52c4eb7906216840c788550c4e20b4417883317b60e44684890b1c0a309452e8a63141a388c52c49d1984a27c20c7c855105a0db4417883310622f6c305861d0b4236fc0c783911a120e8c4e88da31f4641e475b902713e227bc1908994a04f168481390cc831f215430e860b106620c45ed91bd0c3a182c7f4818ea3872a9c5268ebb13fd46968d28a4ea37b03dc5138a5b14ba298452f89f10c9a2fe28dcc08100fe1fb28dbcec70dfe044453251b5941a0c6c50451b393d6284c50a8e771411457e4f98a291e3229ba86bca73083a297a857ca1d142242ec50a40b5816a01e220acec7082a1bfc53c8a011e4a2a6a1e0ca41078228fa83cd0af14ad3b1e7638a34831f16840c788f89b172afc5588d8b152d157e2af8a989d370c6c52d8f1913e100ee081803a99a328945268a0b1d3623d45224b45968a2aca5edd07919a21cfc3d78729056a1c9c2518855106220bc419915f105a098c10b82db00320e5c23688530c9617745ed860b0b42174c83fca5b148a34cc612507999a21cfc3d78729056a1c9c42a861317ba214c8af882d04c611b410b8f23003241fa668c7af0e7e215440d881319a201fc17382e510621c9c39481ef1066457c416836d21ae181c30986210dde168483f8853002e0f2c085836b17a60cec47cc9ed146228bc47c8a2499a31ebc42a873f0b02334440942dba1ae0b6c394505198ee28a2827ca2b1e7a28b27b0c1cd10ce1212481c07f12052fd63a08bf49dab0d945bd81970a753ae6422863d079604ec1e442af943a1e0450d40f988f63ae403082af079220e4688904f01f2054a75cd05106c537e62038bdc98d7) (q (ReplayFast.packedGroup 6 0x63c3a58bdb11f1155e70288051c0a155c2728c2514b9155e7028c1e8a6f180427bc833004e00b45ed8a99148a296c09cc6fd1849014641980510dfa2f4c016882281bf46745174051804e063c3a5874d17b6286c5448a99149a27fc3008d81154d009e0138051005a2f6c419882f17a6352a013c18f004e00b442a83a3080a459493e885280a3009c2e78831031e1d345ed8397100e101c0288139080a41641a391f10262457406f4139905e20cc0168bdb02721a3429b413980a2201c0c78bdb105e3814419802710aa0e5c2e7802d10621d2c3a6860f027208741b1912308be05e437388530d8e13dc3bb871711aa362a29bc051100e063c5ed882f1c0a009c1cb85cf0e96189c0958bff06cd01464038bdb105e38144198027072e00b44188051080a14dc3078dbf0aae087439a868d9c0a30c46f1912e8aaf1e6c1b345379062173c0138807031e1d345ed8051080a20cc4178e05005a1d2c29b86e68273173c70281390a6f1b1c41184f78b9e46d48b0864d126904e67028b1b0e69014642a818f004e0e5c5808bcd100e173c418874b0e9a214c23f8485087e203c401800f00a205f434685570272189c4da80de8273201c01383971062063c3a5874d0c1e04a436183df0b16006427b4051804e0e5c42a818f1602214c3258807105e20cc01688310e961d340288bdb20b21b9c30781391b7e038c29b8d4a8dcf38143734b1ba49231bc6e84b01909a456a403c027072e063c42a8b01161221344038d2c96032154013839713a2181c3108831031e1d344298aeb0b5a2c045e68f6b163210fc61486c896330d941b18c6b1b292c06239845f038e43f41b2836302160b9463549d18de637e24d9c68515d524d65428e9b14611b9e41191610ba61b9c46ac5cf0962021c5428e3714551e6e07188230a6f3a448b6441582560da2013c831031e1d2c0138a6d150a10544fa8537150e34dc2afc64d18ed14de0c7874d0e96009c508841513ea20c45428bdb1512270c49d8983005a1b2c4198a5917ae1bf446a882309d2139c194832710f6247c67f8898882b18840c7874b1062009c5428bdb0e9a00b45438d370c9a20cc5368a8715121bf4508893b14b2183c54188230da633fc19483270a6d009e2e7802d1062009c2af84150f36183c47ac62115463e84558479b906220cc0c7874d0962173c1e083910c8f2f440f78b38882b173c013855f0962063c3a68bdb0f3610541c88bd103de20bc88444158c8e181c20a4805984a283220ac79b1066063c3a68415141e290493b8a56882b20cc418879b031e1d2c3a68bdb1b2220bc20a46478f36173c013855f005a2f6c402864708d620cc016890b13a230947ad8a5c900b173c0c7874d17b60e445e8882f1c0a473420587bf1fe2106a3cdc5cf004e157c016860f0c42191e735848f1549157e419802d031e1d345ed8a770abe191c310860f157a3e84553464797b620c40c7874d143627fc0218647168a4822323c5e7143627fc1c0839117a22f640f788f4804f173c0c7874b0e9a2f6c3cd860f100a28d450d8a7713fe0dec4198647004d20160c7802d0e9a1e6c30784b1100a28247aa89ea900b173c3cd860f22be20144f6802d1d6225cc4d9882f146e30041c080430962175c762893520c5201678c8dc1106627c23cdc831031e1d345ed88051566285c3cd8a30900b20cc0c7802d0e9a2f6c1cec48f0739191e18d837d0c8d1e6e2588c7c8ab7089c628402d906200b42d0860f0ab616f43cd818f10621d3441983c08ab71e6c0c78831005a2f6c3de874d100a29bc2ad81ef23ee0e8c2028346900b208469e455b805a063c3a688310f362534522874b0ff6156c2d0860f09a20de4021824e8f37063c418802d0e961fec5ed87bd0e9a156c2d0860f09a2010c3cd880516020e445e8860703de3aac5378a97070223d60dc8c74900b20c4016818f0e961fec5ed87bd0e9a156c40e81fb1632063c3a68831005a156c2d0860f09a20dfc3cd8bdb104229bc419864714b51e6e418802d10aa168430784d1031e1d342ad8bdb0f7a20841cb89b5026a2c041bf8b31100a20c40168a95130e271c0c7874d0ab62f6c3de81fb06fe1d2c3fd8821103a1fbc41e8c9d0e360cec19f84af055602fc4198a5b104220743cd888d1cc6088472c4805904223d23fecd4315291fee54285bd15011ef655985bd1531156e50b85bd142513464fb85bd13f5101e03280610d1a41b209ad05922ca427c5c2402d831e1d2c5ed87fd005a04d482c840509a104d6418802d0ffa180441783970c3620cc0c7874b0e9a2f6c2ad8aa91c1204d421f8363043a433a09ac02d0ffa0e5c30988550c36063c3a681350ff62bac203906d0bca214c03388070f79101e6758179080d1fee3da868910a617947ab801521c9156e2e185c50b8e2acc5428a17128e28c44fd898f139e297c0fd8ff8826b1ff4016861310aa186c1cb8903001e20c430086c3105e20cc410881d031e1d2c3a68bdb0946177473a813510a60f2c2048aeb03a214fc260855b09ee162c3e08803090610646d58b4b242a42f438d90b105520efc1de81d70ff6170c70d47fb9546262c2e48dfa826b20143da87fb1af2162a016c6010ffa186c4198831031e1d345ed8b1b072226444178613083608740168dd503ce31241e58b230b86285c4fd8a5f026a2ac2591cc091551) (ReplayFast.packedGroup 6 0x33c3bb85371466292c6078a188a6f354c55b8cab150909063d48835019e1e844ba8b85048220dc29b4241904a25d406788350f521e84303883722d2090449648258f422e144ba841917fe033c41a87ad1aae1eac3d48777132207241d78c67104a31ac0bb82eb1edd31ae43285378ac603dc29b8a60904b0ebc1f988250629319e4ba87a9106a033c3d086210c1e158c2d0883722d240448a04b858c4620dc4ba88350f521ddc30e8b8484832f4c8e48241227e289c52f8c318cae2fe24bac7a9106a033c3bb8613106e25d48b14c0f863237925ffc7a9019e1ddc41b8fef22ee210a5edca730b7a29ba5decbf315092e9e518896514bd27368cd85ed17e603b44fa494d9b2227cc5078379148122de7e58a4a83db08340f6472194e227cc5208f5b14d912765118a1317fa285a067c8371aae033c86a80cf0f521e8424e83910e42184c437882c893b1ddc309886f22d6185c30d89cd0f9622dc24e486d94321a6450b477393fa1a644fd40cf8f5220d43d68d570f561e843bb84bd129a1c847ed882d0e4a21b482484d710ca0d240678773170b2c6c496486d897a2534416917b10de18744368b6b955e2aec76d8a9090db12f44a6882d10de18848bd886d0ee6033c1a48b638796210a576cab7142e27ec5398b89150921b64368aed108125361b683a307223fbc420894d15db195c5b1494d929a2bb25b1cab7142e3dc453949b5890a26d423f4b1b8ac62102462c8c5156d2c366c2870300f12c1e8548e33155e2a447138baa96032964530913d14b905360a6807895e33f743dd834895db296c8b4921893a31b2c85249b585b2416a4c8c623151a186c0518ab70c1e18845558cc3158126163008aaa92db036488a490b97e2242a4aec835156d24d60a08af4924b18f431d815b09162bb2485c837159d23e6206834891cf0f8c19d469b91ce23b444d889515de0154586869b0b961f4246ac69310ab20e400448078146180430b8e09020749244188dd11e6e381405187d50fbe1f840818c31100e106e30d8a008207492427287d50f361d3470280a3074e186c0278a01060e29e44728a4f033e1ce410e841b16423d0c0818cf2900f139434f8d751e9230f42f880eb12a520163c08e051756270c5158dab1e9225747fe480395162eac554479b9062028c36185b70c021a4430b86e7a10a1b9c89e8ac88dcf454c66646c38c26028a346c9fd06e6292a203c40713de28941be8a408c4f45145254179890a11f40cc8178881f05ec15c8345081d157e3038aa28aaf345c55a45378d9603dc8dd8a5919e2297a297c74720e513de2bd8bec89a314bc53f43578f263dba18bc31713e639344f64317862e0dfc1be8a0e862f28a41c08a08848327b40f189f0826b04d455f414b93f62a545188a490296285a0c7ca39209e28d209ac135153501465958a9a807b182c4178601004e44ac3078607224a009c30087470c0e183c89580a3007a12f4243818f00a213442de87fb156e251c4c789cf14e62ac42cd8cdd0cbe198c3e185bd0e0a2ef417c8af109c62fec26a8dcf03ba304a028c7470c1e1804303912b004e028c25e818f00a20d5c18b824113f50d5e518864d1f610c5e71b80c3156e2a142eb87c30b36128c39387770fe501463a386070c1e44ac25e89fd14ea28cc061837d0bae128c39581ef1466325c4199160807b0c5c3008027014644ac3078051007a2adc5018a9d0d32157a01ec03d105e087430080a306ae2bc455a4357807a20bc3058317043a44ac3078607004e1a645788c0e862f00f410e80270c0e2b044179194807b180489587470c1e181c4198317073a00f45e989d4862f183c013839b0c16013c13a831705b208e47f28078807b20cc30080a30c1e0e741ab803d149227bc71b8a24807b1d1c307912b073a101c41983570c02009c051860b007a07bc5834407974e377c514403d807a27cc4c28a28807b00f455b8a03025338dc51c403d97a604a464b803d14550e76307904b1c310d5e307860122563ab43038b6b14590906013864d1c6e280c34c8c910c1627d20c7cabf026b280455a8e37146d04a64f789ed12da27c201ec59b17a606e464b803d1461014601386070c1629b453780a314e629d43268cf114f500b62929040804f20c401386010c2636fc0c78833105e2f6c7028051005a1d2c0948a2b1bc62962094cee70252374c5f98aa682532fcc52e4027804e20cc52d805117b62a64516802d1ba501460288241072e2154418818f0e9a2f6c82c8627080a45944298c4913a2101c3df8b211fe204a409a424180a2009c0c7874b0e9a0d5c3078241072226d43008607170a2a045098a6f13ee2a5c0f78ca4848320cc1ab8027031e1d345ed860104810d5e419802d10620d5c1ce8a5f091e29721cec357004e00b4418839d152a123c549439d86ae20c40c7874d17b613dc1ce8ab3142e29cc6e08a30873b2f6c0c7874d005a0d5c1ce84f780a2186c0168831031e1d345ed83911322184c417841b1b7e08745f98b2286af0144013818f0e961d345ed8a810c360d5c1c88991105e106c8eb8a8a80a30144013818f0e961d345ed860f0c362a645408a13148a388c549405180a220cc0168831031e1d2c3a684f70c4e14dc521890b1a522fcc492453780a213dc313818f10661d2c3a6849d1066063c5ed882f005a1d3429b85568c4f))) (q (ReplayFast.packedGroup 6 0x26ec15789d506f236b44988edc93ab28043c089fe9377288c50383791dba442c498cf430f7e31220f5c867209211fc23e81cb061e019a0cec3ef16be0e2c21b8b8b06c606741e482dd03d60ac45ac419d926206744ba49318166067400b4889839a219c498484987220d8c59081a31f510ec60d1810a83631a940d841678762296c0518a5f02ce2124326861d14c121260b3861d0762296c58d89f114c2059c051860b14ba36fc43c416794b20ec40518a5f14b6059c326884914c1059e0b38a6713aa295c52c83b10146297c52d888914c245f452e860f19ba27c2444ca590762028c52f88499db62e9a0b3c8890762028c52f8a5b1092009c39f8a6b0cae059c53088610c0e18847058a5d13e22fe451341678762028c52f8a5b13761a640b349bb8762296c0518a5f004e29ac32b89d5233d22264ea83b114b6028c52f888914c2193450689bb14ce009c92249bb911229844dd8a58947f1ddc16d4a0d9112298452c83b114b6028c52f869900b6059c53348898c42181c51f8a590762296c0518a5f0b7a22224eaca590762296c0518a5f0b7a21244ea8a67188628fc50686070c42222652e91391111283642489d514ce0ec40518a5f14b6009c53586570b7a298459289f1185a2d3a4eaca5913aa297427283b114b6028c8888a5e93ab29644dd860714c126ee1d88a5b0146016c52f43b190922b841d886131886298430b8af8926707bc5c443b18c262b8430b83b1072229921d8ca57076224cc533861714c21f2c7434933944e185c52c8a61076228340138a6b22ee186c30089f114ba295c0dc837b126626ec4bd869f0daa199c332869d08a6109c4ea4af994ce18045804ae18762283451f860114ba186c4f88d8116590ec61d8860114b90ec657c8ae1074e2f4c1d889f1075a295c4d88a3e95c32be451f861714b22e143008a5d1766218c4308a5714c223947d089f10b862b8452f4bb38c0229745c2861714b22be451f89331376299c5d98a6110ca188452b87cd13e12ece30b85e71602299a5c2cd4110912be61cd861714cb184c530860114ba1a7c52c84e514c6299441a8cc314bd298e2f88bb3170527561be8ae51f7240a42128af4909321244ea861314c127564248b2d170a297434f89d5147e298c37e89331376139459d85f10a4248fa4eacb8514ba298c4ea88490dfa24cc4dd8c670c260c1c30d861714c228344f88a590d3e010c2728b3b1876029e2f585f116e2029c57c4c67970a29744ea802714d6212453186fd126626ec4bd8a570c26186c30b8a6113e22964027869f09ca2cec2f585f10a422dc405380e301d6087449c8b21141a289c3a6839b1c01303e6cb8d1916312e163008848965b185c52c49d594ce1f2c42486010c2e3f02424ca5b0146297c4ea89f1170a298432686991092028c52f8b8514c2296c3268b2d147e16f45318397181e31bc52c4c0f94c62ffc53388630e9620b25ffc6990c9a16f416785d2970b028c52f8b8514b52e9e3038a5c965b028c52f89d514c6296c4f88b2d170b181c52e861d199e29625a7cbf7144d2cb653086fd126625ec34c864d0b7a331c7ca88b30c621bb444c814493ab183c0518a5b14be297466789d4964b0ebc592873f16592c96533861b14b6028c52f864d0d3232444ea4b018d962c0258dcae114be188453086230c1e29646618a5c95c3186c0514731903e1cc41ac49d58c4629624d2c0c3164924960e683950905059e2e785bd0c9a174c0b38a590962298c39f90df0c1e2cbc4f8884998ee295a0b3c6cb004e1d2c0b38a6314d616f453086512021059e0138a6b0b7a298432885d30322173c49989bb02ce37242558a5717e240744248bfb115e13542de863d0c7615cc0a2806d0a55059e52d80a314be113432b85bd065a24cc4dd884510821e5481d81670ba91e8e18885af0e9e006c40d87a30f5e1edc5848b4f1e56072c2c48e8509020b9c00748998d4a400a001c00303211f266ab8dca8f8f1db43b787c90f8e36d2370c1c70df510a6190887b10ee2264214913a860719fc34186e10dc60c0a115c917045513c6010892482cb0e04278405380a60592296c6070a591f361bb8ae087ab31341ea452f8dfa1f32252c02121cd054e8b089d4820b006429740d38e0a129203cc0d300f103860828078819b033403c40b1816201e204cc09900f1005e00b8152802b00540704975802a054a085c015021514264d28508925b27dc4fd8c07140d236e50b8657142520967cb8a728f5b456454a469595762b1434a8aae819f1eb406788350f52183c3038825147a2aec5508ac51c6e281a412c7770f5220d43d6860716351eb630086130c2e20d43d487a10eee2dac3d68d530ee51eb6558878f950e3b6c5524773956e2a1489e8aa2893b28c40f18a5e830f1e840c380cf0c26185c41b860101ee2c048dd41878f52033c3d08187106e45020c3c835019e1ddc3c78187106a033c3d68d570f561e843bb849d153a446c54a8a130f9631c46a98a6f152e0e5c43281cb07e60c5224ec7a9106a1ddc58d849d17fa14da38fc991140514de31089fa893b1ddc41a80cf01862ff450b837f106e2e9a120c9f513fa1dcc70a4187970a09043d48835019e1e843bb8537104a184c3c78613093a181c31088c50e3e061c46d453784821ea40678537104b28f452a8c0f144514de3d08241106a) (q (ReplayFast.packedGroup 6 0x2dc2878084895b283430786070c1609044b28a17156e2a142cd8e7d12ca283430786070c16090455b8a850b361b6c0da8cdd14e620f43008511131e285c08e84a3095a2874518883717ee0dfc4b08b1f02cd2876506852d194e1c9a295cb0b0a5525963038601143a181c5608a270ef62afc50c860f13fa180454b8a3514662bfc41b837f12ca059a51ac6010c0e2a5c2de8ac1144e1dec55f85e70f162f64506883702ce2d9c53a852d2021289e5068840943b01bc5584a0d8c02181c037857a93e30f2c04249d5880a26d41a347f986f60bbc2128fa685931fcc3fc82a105923562000c0c900023a22414c6170145209e41385e399d6102c2f14827904e2d9406d840d1fa5209e41488270e5a0d145dd8a7c904f20a406d84cd1d06019c429821502b20d1c4138a7c905317942668e830692214c4148a7c8bc733ac10a834d19d608543458b650bc61cb2209c6510825016603287b900b104a655b81290e3d26ee1f18d4f07c62a6c6038ab491b7454c4a988db104a0bec4dd86570a2526ee5b98ab492a7254c5208a0b149e3aa4676495392a6108c69f91e292a7454c420877b14f2349450e47cf8f9e3a82498c4d91945231e5398a4114e229e42e18e2881bf289451580df1411201e0e3800e900b0e0472348038cae231a3c0c9fb01862a52353c1e3145104fe30b83070c02381485e813f143a284462a8a14827f1694702845b027e1c6464e884303de312c51b413f8b4a18043098617072e1a9c6229025027e28ba353c7d5150e2a0c81288048bdf185c52145a5949a293c37f86010c2e291c5218c55149d116e41e8edd08b6275435386230b49116e35385a5107a3b7422d86170bdd116e35385a5107a3b74305845b23a220f476e85cf014643d432b8d8f12621aa43c0886118ee26ea3c0c93108b6474441e8edd0b9e028c35385a51b1e1d2c30e89bb09ee3af45068e0b22151aae2e186ab01d617b2360c5870fd90b4639c82d10e651a9e41e80571db9040e1c78f5e80af20f408190f500ae24c422d91d10c02183c30389d5137615ec89042af81ee20e40b3410380ae4324498405788b64744702883d09ca015c885810321ea307c15786c31376239440389d5199a289a081ccc31376170c41e8057221613943108c0313a9015e272883d00ae26ec0818f6921e9040e02b89bb0d3e040c506839109ca38145dc80a30c36275453189db158e2eac59d8807055e029c0218c3a80af139422d91d11c0a296c6c7883d10c218847f489d5055e015c30980430bde028c87a8ec519021a9c3558f2f12a5040e36084e50bce13f4702883d14c21e0451a89bb100627c40818d6921e928d63608d8f10c23fa2360c2af0d8200d451a89d514ae29867028dd11755295e22d91d117721e040fd89db1dd128d62f38a270c3620f42f780a30b4231bc32b90f48d831394702873888b720f476e8a6114ca116c5068a570b4a180430989311376139451a81670d82442c1cb84371e0a0d92360ca570b4a20f476e8a650c0224c430d804f13aa116c5068d8f1b023554157821d0d81295e41e8edd0c2e299222dca65107a3b7422d86170b49116e41e8edd14ca295c41e8edd14ca180449884e514c2043c22d8daf2215116e41e8edd074629945308d8f10c61ddc7f4845b06ca18040718f031261299641e8edd14ca0e8c2f780a321ea16f432b8e0517cd2996506883d1dba028c87a85ef1c0a16f432b884510460cd40c84a61907a3b7453080a321ea1a6435489bb0c0e24c2530c83d1dba298430989ba94c320f476e869f0c0224c252fc867062216bc72d4a5d8cba35ca52dc7950f0e2b1a52cc8130b021fb251aca35220d295e30d89d4946b32d433085ef1b1e186c18389d51d824742513c10f13ae253c4cb8d8f0fde20f4310861b0bde028c844800321e927a632b80028af30c8c2bc455d8aba16c24ddc9bb1579254e4f48ac70f2e254a4f4c7890f0227a24f8c5e70d3e422c4ddc781157d24c65548781154d1a562478aa68bdf2a6c3c08a988b4b2a2c3c08a88825f10f421f800e80af015c0978edd0c460826548861b01462a843078621155e1a54640412f80ae04bc76e86231512186c05187bd0c1e18845538ded17e504be02b87811dba188c545812f0c362a6a097c7810b9e028c87a860f0c422aa48be8abe80af169415789d5070247444f8910b0b4a2754157837f141a3b741b691050eee218c59a874b08b63d0c5b480e300ae26ec49887bf025e240c1f78bd10f02180455485ef1515015e032840100ae0822097c5a5055e275476e910506fe27c48858863166a1d2c544836d141a1ddc22d8b6901c63d0c4dd89310f7e240c1f78bd10c022c640978aa6941b3c4c51a445b887a10fc007843710c6116a2d2c9f122160db488287771446281c1bf8381147a29fc76e8863141a419c21f843708b708245138c4908b6436c5e8845d0b4a177c2f090ef0acd289e10c87bf1642042c30080a310750826431806508020c3c86d8c41041214ec1ef8613015d28365038a23070229fc8828edd10c60dfc51e836d141a10047e74a0d93e2442c5118a071dba0dfc51e8b6901c63d0c882838114fe218c705874b15220db44dd89310f7e240c1f790050c022abc2f7cb19025f139409785ef0b8643d24f8c9f114460de450349f1855e0de44ea49bb8c263d0c3df8bd09263) (ReplayFast.packedGroup 6 0xb4405186fd13762a52168cae501221c3c22d88350c02184c18d8bed15ca10740488ba302be1544798844d011a20f41968dbf224e186c30b8d5109ca3b6c37e82d10be22cec5a4898f13f603ac57a450387b20c6c2e784a91e4a301c05183d9107a2ac4310892c8123140c3f78bed083a2e8c0af8ae50aa20c6c798808d07b20244598833d112224343cc854d0ba22caa2a6cae50a061fbc18d841d1e622fb42a8808d1746057c0488b31112224343cc8b1f218e1d8c46081d7040208fc02a890906f72fb420e8ba302be2b942a8831b0222208c36586350cd902465f68ae50a060dec1be87ef083a2e8c0af8551218e0c6c798808d107a1534310860f0c3602442b1454d9f1e25ac4fb8923121a2fec710879905061d8c7a3437b86fa0dbc22683d9107a0c6c2e784a906f615344f78c5313fa2184718454d8c42028c2b1437b86f6113419683170c422862281cbed083a2e8c0af8ae50aa2431c18d8f31011a0f642818021013a22444468bfb1182233445088af0a9a26bc57389ab19f20df40648f390ba2051c03582f7104526ae0eb89ab040126be54e8f250e3d26ae20e832d076608fc70e91ba8a9b2b945f68551083a2e8c0af831b1e6202341ec90c70a06008444688a1112223045fd809d0b9e1804064837d163e075c0348201037e1e2c4cf8f471555140e19e834106f60df401181d70e3e22445738502811b15344df808d01160f6420e84548a9b15344e389e3139e27c458f81ef0a0226bc0fd89d71886180430d89b713963e744d545018e9a0eb4188861b0c2e14024e7c9e30a9a271c4ef83d90c26274c59e8d4f139e20d44ed49f190c6184c0888fe9136e186c1b989aa937718d4411454d996a173c32b89cf0146278a0dfc713037d12362468ea688e3153c2a68846805711c40158e428d2f20d43cd45938b261a5c36949958bc62e92485c8531faa036c5b245758996178c2f280db16ca2ddc42944eb89d614462b885750c75140e460820089a3220444688b510f6122c752449f825e3f0a0fcc60b03f10ea60dc900c83f318740518563033a061c6df83a9230616dc24f85030a221d6c05b89f103f10ea6051861d0ac606740c384d10b6e1a4428191cf037614444728845016e09e41e583a90691212e5a291c28a07460c26880a3156e2b5c32b8ad716ce059c4858ac8833b18741d181870146236c8c185b70ac6212c0ce875b03f2140c5648ab70b7a1ef637e8be68a07028c226832d189a275c5598a1b132e253c3de87cb108a0f2c8a880b71d6a3e6431e863b1d9e1764730848b1bf507e64af8a23159a2b5c55d8e330b7a1bf441182cf0a063f8c75a85d90c7a18ec71f81f9092215c404f8c56833b061c05188db0339212e2db8d2b1096313489a48db874621643118a61118f10144ea83470a7601fc82d45118ac616842ea903715422a540868a98893f028c0ced105230616dc2b18841159a2b5c5ff8aba830f1d1402381b3030e188c24f83a30c163f7405185a10c3a158c6df88c71b2606741ef8fa901c646242f68511155d231e6df85630b42231c69c8cbd234e293a463caa1140e2aec5578a55104b1aa475d449f8146127a353ca9d197a2a6a24fc0470c46127c3058824893f011c0d9849f10ca158c0c386230d4e2a7454d8a951ab62a5a425cab70d322b02353c135197a04a4560449f808e061c31181b30e8a2cd430588251096127c52289ef149230c4523449f8b420c644ca8da1063203b470f8b2b1569061e0d9849f0e8a0e8c7ee81870e521c9c10a84c9097e41245928066893f06cc41b862302ce127c5e991c8893f1d145708b348367182c31181b3008e127c05188250d4e212e5168a311eb22ff2412c1510c3a158a353c6a7104a2a7455b8faf14f520964dd882514de2fe44f946a7955626ec538449f814606cc023883702ce4504353911b03c63ce451841b38146127c3a280471096236c46381b314d62ada46dc1b311b62a72463c1b30b7a195c808449f8e8a011c425849e918b35c4549484b9dfa382a24fc8370c46253402380a302ce3fbc6d1849f16ce18742bd40479066011a395c7d91d9a2bd20accc6d16de3dcc5898ed1170e376a023c0470197059c30e80f6808f20c43a2883302ce188c0ac80cb081a011c624872b09460d341a380b70746182c2d085d719cd011e3a28047097e1c9c3bb8745106620bc8a981670c46212c0e7861d1c16182c84c88c50b4236fc4638c7120d5011e419874502b20834065840d0c461eec8a880850c3a07bc0ab816709fa182c46285a11b7e22dc5948ce7193e3434023864d1546292463989fa808f36fc6f986d520ca06e483589ef008e27ea5b4c73f169f2e646e54b2d906a36fa592c7bb22a12c6e6038a1d03212c2e05b8084960306e41c0812293e327c44224af9906e059a570c86501ed2b1e6268a1a94d7028c46d4a6790ca361a532c0eb01ce2b7a530c8590746101423e8485033224f40e84a5b9066059a52bc0b7184d28d653c8a8b157e337450044fb89f61c6a513c64d2029259638f8ab715822aac7648a5092c33b544ea843f0a7518b6539865114fd11161ec84448a23059c422862d0796454478444ad8a222adc3008a95141a32f42568ab48a2318044b28961153a0644288812892c31804305860f12ca308c540896113e9287605b89f092c338dc0c88a2b0a23)))) (q (q (ReplayFast.packedGroup 6 0x1ddc4238cc90c0a046a010c03f140a169c433800103de02341ec831b0076294c223842d06e604ec86381d7053602740108acb133228841888bc7103620643bb87e3108e2b4432586490851027650286930d6e1aec55c8cb9155900ee2d3886703de00ec51081fb1596008435b85890d762ae44088aad0b861a32010c5a710ce00842c0872f061e13343418f2b00cd00ee188839304ee184402740218f662e643418f2a800b07340028f6080170c44097848302ee071c52f800f009e067a002c5a70b0220645a085650015000618d8005011a01a41ec88451bea15441a0802100021c3c0b488a906360f641a0884502d237d467c803f053e3cc41e1818b013a00ec32b8915028e22cc45f842d083a028205cc867124900ee18d83d9068237d414f83c3013a3cc4422816919f200fc54f842d083a00ec064889f11b202861568386807706fc6fa8777000200fc669831b1e62107453e842d14a610bc1ec8341053e0f0c04e813b0316001405b8cf906da0234087837f009e28842038743040e1c9c0cf84c510461c24383862d016a15a401d800e800b000418d83d9068221146fa81bf19f201a401f808d000a1e2414f83c30c6a3cb456840058142174438781690c9615443bb80b700420db44408f8b11461d6c064810f06e60df41bf8a9f14a629f451083110e86179426284cd0996013c0cf827714b20844103886700ce36dc315814d01c202d2000c31b07b20d0442281691bea15440108cf9007e023422d875b0002174405080b9019204544d18acb153e3d2444888cd017a0efc85982871bc200140ee82cd0c5e36dc2fe8d02859b1f7c5fd881d111e13a439e40bd8c6a3cb205cc3d9108a37d42a8808d0636227445188af11020a7c79883c3086218d40a3400186360f641a0884502d237d42a88021007e023441180010172268c5658f772291000618d88231bea116c3ad83d9068221140b48551004201a40468001132e3e2c14f8f3107860274384870710fa21fc45a88a3119a0bdc60380c880030f6442281691bea1544010808d06363d247a28881112222d445188cd00020a1c32b80bc837f01a401f8ad480d300fc04683d9063637d44228d4f1dda154428185cf0bf218bc32e806919f20d0401088811122228c4668001022a36dc4848e1f155901a62fc83d90fde353c77688451bea1544046865d0046224446682cd0c6a230418d882300d206fa496c6cb023117e61d9832d107a00fc3f791bf1571140e046803f12b61fbc54f8fd9113622bc2fc892d07b221146fa831b00d2140c49a83408a07008c6fa878b07b221142a88eed1a9e023418d88811122024445a88c1119a208c10082cd0156075c8d640bd8bf20f644228df50636174405e8823028e062c28149358ba202f4411850305ef10bc21882f72135140e8638ba30a060bda496c3d9007e3d0442242d187b2211432e8df50aa2023418d82d11259125624a90c6859b0f6418d83bf21660b3424a492d8122208a484c5fd1991044604683d91bea211432e90bf0aa202341ec831b02220b4441148a996563e2a088c70d0f1204420bbc47d085605da435c6fd154d1a3672a8ad110461e8478e462d9346256c56f44299346256c55c8a531cba05040a18dfb08521e1c06945018e863faa222c03f12b6268c04690c717460a0409e8934880f1d0c188839304ed044672e876302210b4631a8e6303ae42ca088cdfb078502461549061037d00fe01f861305a100fe168809107b2111401f8a7510c6044455e840719f2140450c8fe90c361a32280c37f1e15101e0f781fb0a022862088c445012200fc53a82d11886186c3008a4b13fa3ed4552403f888a37d43bb803f0e7e393c222803f07b221143258df50eee0b44048831b19f20d0405b862d06da180430b832d0bca133430d8111080e29c4536869f0cdb139453141118e7e218c24d8311022118b6222803f07b20c6c1a080210e1e21146fa85511aea2cf43f78091011a3e2c798842d0a9a20d453c8c43149d15365398c43149100fe1ec88450c9637d42a887771aea2cf422287ef05a20244046831b08b61d6c2a68a771566253c4318f8b05523cc41a0842d016e29342f2803f166915366fa845b0eb60f6442285511aea2cf422282d1012202347a4854d128e29cc448888110c62334451862d03de07ec2808a168c5b173c1ec831b19f20d04000837306fe29247f48a168a9b37d441a845a8a2f0dcc627444587b21114387886b222e2b0459e895c8a0701ac0a34445907a0f644228091088a29d453d862d1a9e22a2222c3d9108a37d42a8877705a2173c046831b088a252c55e8ac10c2e3bb40888a870e8e18043948aa503de0d040b48edb023111161ec82d1167a111430b86010ee620d416883d90c2e140c08887471bea1ddc30d8ea90e5207bc67c83731b49140e168861707b22cf41cb8503156e18048528aab212e20d45318ace8a070f6459e82d11a9e185c3008773106a2a2c89e8aa8888b0f6459e851715650b46051809107b20c6c1688503152a2acc539854d10ca18844fd8445070629247188a168a9b20f42b18cb48a070b4404883d906360cb41d98f2114de2a642818c43148a3c6c54b86210c0e27dc2d0837316562c7c54d81ef069d140e41e88452236299c2b142d186361bf44118cb5141a1682048c31b083a2fb45d180910a06) (q (ReplayFast.packedGroup 6 0xcc48847b1811223823d1c089006636723ccc033011237ea389c03301123eaa1eac08907a91c06044903a8da300cc73146cf80663de2362c03301121b12361c0891dc51a36019808915d11a0e0198dce8c5700cc0448f348bf302240198de08233022408c45dd806622c22e8c03310fd001e01980068adf00cc43b4569806621ea28bc03315dd1416019808915b9140e0448033112912a60448880892b0224448405581120152248c089111911c60448af2888b02245fd44318066376a217c089127110a6019808917c5101e47289ec876329d434f8a70870f03dc0b3437b94da23944fa43418c3e3f4217bc36707620d8a16dc68312d23fca14dcb211e8618841d84263a31629a209cca69159604e452940cfa3323f7c8c440cd819a0d2201dc6bb007500de10a85dd0e5900d61878bdc806700cc4c589a3053600d401b89170e0a1bf44cd8997019e1cec3e087cb133e1cfc1a78607102620b413182db185a182c30087270e5215544be877485a30e7c59f87430426100c4b842cd8f6235f214dc9a30536265c01a803716e10a6e01a8037059a269c013829a859b00d401b82cd05ee19841688986859b00d401b82cd05ef264c430829a859b00cc4c582cd2192263a168c0330da10b3634c80331316183c4b582cd12de00d43058983192230244cf899b10c620dc4bf849712f50b363a382cd17d625ca166c033131600f44d38601130e028c4c78657059a25fc30388631326267c30586991922260a166c03d17da269a156c0890ca2354c422863b0c7a0aac2a2815d1f1500ce019898f0b861b3a019c9a30d8600ca14dc29b133d00ce4c9869f006600dc2f8429b8f961cea143c7d5168e12443b4425794ea2b0450c903118f107f68bf8a3283ef1d3c7f541f1956e009c55c41518ac616840f8922902a2010418c8f7d10950436086884a83e3059c01f9022837f0434544418b8cd2371a018c6172109007e044801f00622bd20bbc7af15d6092a0b4c2e520a505362f185e5099a3a0c1a6411d862204720a3ca5f0f461ed4575411d875626f208dc38d04ad0456109808e82231ee48c740c98e862e4a044c08913c5023e20290d8811722943fb40898112279c0138e1713bd0226044808b011e187430589d313961a7c36c4089938602243038a0d023a274a05ec391105502b635886ad154502ae55b8d6b155502862b786d4813b027432e865b11210276422884107ce1e54448408d90ae20b2034c719108607bc1e590aa804311d40cd4001807e002c6fa83d9108a154400082a9004601a4046831b134629f420e90c71746075c0af889111022fec4868907013a208c31a8dcf004208fc1bd409d85521c4c3b1879881231854304910c80771af4007400b807e01a44d1800b0002008c04683d91bea211415485510076027486381d7012208fc0fd8f8b0ec600040118df507b221142a882a9011a2fec18d832d0222208c07b8dcf125902466fa83d9108a154400082a900460234446803f13460c6c04882d10042208a04ec001004637d41ec88450aa20aa4046800b0076220446e88a3007e043c226831b085a0ab40488387067a208c2e891d4807700fc0348ad507b220f418d832d0766055c333815f181a2b0c1df836d10ce073420c8f0c804300046fa82a907b221142a8808d00462244466888d1156220445a831b040221d414380ab028e01ac0c58494801701a401f8ad5007e20f40058df507b221142a8800105521ddc01181ef011a0c6c5028db7158618bc05684a91aea2a7c44888cd004228840488311104600ec529839304ee013c7758acb1dba07d443a80bd050d00ee00080231bea0f6442285510552023444088b5088e3c5c28b4021865a08fc07b400b800201a401f808d07b20c6c01d800b140a07bc0fd8acb07062a7c1bf8611151e3bd46b78021196e211c32d85fd15722ab404e90bb15a102763d08bb680432a7c0fd81f713461b2c0118ee50be604642fe8847155a3a4c7c5400b807e281401d8021107a0cb41d98a210016294c1b9809c8017219c1c9800a813b00fc50283d906360cf40618ef51ade268c01d80210d960004011808d14a6111c21690c703ae0a6c04e88470142223408c88ab10f618d41008701104502861ec831b011a00fc0008021007628146b78ef5067a030c54f8a53088e10b486381d705360274423864b016e14fc32d80a111663e7c0a340a19346008c455887b0402121c3878ff2813b288418889a310ce07bc3bb8feb14be013c13889b9030602743ca8729159502760118881111a024445a887b104617240a3403b8002008c01f808d07b20c6c4d18a05015a2ae401d8a210e861d3c5658a8f03fa07d42f986fd104630f47318dfb11922234143865d186900ee01f8001015a2ae404683d9063607ec1bf8acb1ade3bd43a0803b151e11c432d8043108e152c04e84e30a09027601f8001015a0c6c1ec81fb15962ae4046837f1ade3bd401d865b108e1e1c0fb8023134607c42f9887b11920a1c0a088770e822a3c0218f35127218b486382c304a100ee4d180230be63b92010c8670b4e008401f89a30ad20204000802300d202341ec8df5108a1ddc2a882a9015a2ae432e8de1088a2b447c587e503f6205c1888a208043169c433800103de00fc1ec831b076628140108a9f01860e0c19e8a2106da0c4413b881b009e) (ReplayFast.packedGroup 6 0x27ec1bb84230c02181c5068a9507522ac23fcc9fb202e407c55186010f0100460a58a73157602b42a689fb06ee108c3e58011142e45ac3728a308a9b188c7f38a17029629cc0568423044e3dd45188bb50c1e186c39f8013156d076e5398a1706ea269c52d40ad83b62a8c5248e31015a2aec01388f5150a13945a38dcc83b7292471880ad1576009c47a8a8503e2285c0a58a730c1e27ec0ed83910c0224cc5e841db946202b455d8a491c62052c53981f1142e076c77f816683b702b44198aba815b292471880ad095a292471880ad11ea052c0ed83910ee62ac4310861317a207bc57641db949238c40568ab7029629cc518849d23ba0d3a056c14b14e638c439f8dd91c1627ec518854d156218743098607150a2a542d08aa3123e35b40b38aa30b422a54518814b14e6285c4a38ae5203a0d3c3fc816303b602b428141db8ff2058c0ed85028a9b1cfc0a58a730d9628fc57243af8a2e058a0a5c44d13462adc2a6814b0c3a267a0a5c9a3156e1cfc41683af13f611342a68d87142e2a140a58d81135f180455149a39b0e285c3f788f5150a052c30d89fb0c2618045588b81154523d630b818682972a1455c8d87142e23d44fd814b16b630b44d186070a5a29241bc89af134e059a4d7cab1157230b455b8833135720dc2abc5571575269e190842d22f1268e1d1828f13f6168455184e51eb6498c52448f58c1e168447a414b950a2ae46c38a17089a27ec0a58aa309ca3604524854d072e2adc3e5849d207e087439d414b9572361c0a581670c0e03da0a5cab90c0e052a1a7c8371569052e55c8d87156220cc2b18abb0296310c256414b950a285c5248a3106e2089c4fd878102963604021812103de2a8c071834f0d2617ec26c8837168e2ad21a7cc0919222ad41a78ab6933f185c311860b152a27ec5518dbf1d75266e419849c91f305f447c4999a19e428a06ed0dd099a01f202fc29d00be1dd202cc063099a016406e85e4932f2bac8c3499395d64232016c28104fa00b24c7c2830a2d25867d48078832f3e0c0cc819706c9099e0138391011e2164530826712c1262e07689b11c3e29ca4c3c0e107bd260e03c8d931f5125fe33386d4921b009c300861723811e7624a890d0f3925f61028fbe92f727e45388c591505101e2038a2892e71e6431e4345868a17924b7c5e5099a41224b5c2830f31101e5128407145d25a64fe8aa5149603b4670495d9612214c675830f02f124e606c90c088eb186c30b804f1b0e11d470c49359c3224b63a18917871a40ca479cbc521b51b9e3ac872e8c57036c91b80668bf3103c3964571899a159a06bc0d7030115be1408283113914be15d801904310fde38287cb0e6615c46cf42cd84260e3416683f689e3185c278452588b62102278c5b70dce1a42214c367043a3dfa0e0c8411bfe058e3c487870889001e0e0883314d21b2c6dd8ab912b6001c3b58e810ee22a3c3bf85270a4a058c1938c910ca618dc2fc83c483831b2c6dd870b0e1a001c0b18a8e800f1b2c6dd800682c72ae4561859b03822b648d18f3b02c507063bd8db71081058e4ad883314d21e6407f85250382194c3e888210b961b5c2b781630c560efa0e0c4450bf2145c19483c481ff190c31f86d10ca61242003cca3181213f400387ef01fe0a4c4198a6918121f145658b0503ba2ae444185270ef214bc8fe895b155a24b42e184290c32070207fcac31946302410e8ab911e62ab407f8a2109e228147648d0314a6038c1b3836b169a0db41c98419147629f40dc891689e31d2438784fd1e2a28ec30c8ac3153e07040ac40ff95861f1455688870e0a406c55c85c31d6a1f64766892d0c322a7c0e080ff18da3dcc3188ee109e124b6556895b140a227468148f389fa001e2f385ff1572256c54f81c10c6216f431d8b2b0a4e02a40ef84eb000e23ca491c8fb07ba015248bc45307c63b0456c883314d12456510923d14a505be0b7844492232ac44728a7292130dcc18c8f9f0826211436784331f11241e30b861b13ea27f449186510b863e146ba84131cae3a5a470ca850c3613946d789fa91bb0dec54148c9945e170c51842a1847e23248e24251844e010c1bc824f04a23534150880291931f2c04e48bf8a2e111245ac9f715263d6c54048b39592009c56648b18a0611123e9c9910f961f4c21180128fa729c45078cfb14d9004e3e58013142a089c3e940138026285c5088ccf142522a650a8a09181627aa398ca2f14623b6c51540e59422285476d8a16813b089c39a8d4d0e76207440f89cd12862a0c4fc837906aa3e7c398843301ca2232044c089013918b6044862c914b02247c544d18112375a019c03301121342395c03301121caa0acc03302b1227e019808913d12276019808914c90b2604482c88f9f00cc04487ce8d3700cc044869a8f8f022401987c6805b0224019802c814f022405344f18066022427840038066022400140538112014a44ac08920dd08c6019808904611e36044878c912300cc0448ef2911f02240198ee4911b00cc04489c0900700cc0448802894b00cc04484a4910300cc0448f6682cb00cc04481648f9b02243e6407180660224038487f8112463243ec0891fb121ee04490be90ef00cc61c422b811208aa415c0331bd120660448d58822700cc0448112818b00cc04480c481df022407747b38112))) (q (q (ReplayFast.packedGroup 6 0x2834551411f820a01242b1891f020a2a540248563157600445598c4d156e18844fd88610e9a319473b8a30820b3ca40ed813303b604147f483a8820b00445188ab30c2e2a1437e81050092192c11f894714920d5c55b859b0c022a8c20f8b0319aa128c0c483730632047c19f81b50e2a0b2220fc1b90b3629241b986fd021e36348968b030d3a1b641798c1702461a8400f435794920dcc0088ab30c2e2a14082810f0092009c1838abb0c0229cc3328667154643c40dc8c11083e10840f9869d003e048a0edc35703b628c4024864b00222acc37e849d1f7e07bc2f284a30e3512760ed8a31021e185c02783a719fa0d5c3008aa309ca004455983a90e9a43ac03c8d2f10910d5e4d78a49020a185c2f386cb1b7e23820edc6011546076c1ab8ab683b718045518011156604140138863157629cc80b83e31492360c1cd841919fa0d8c2728d2e820b184c5584049820a2a5430b8a8500222acc0248ab70c02358c5514049820a2a54024861b13f60c1c7f4860114922a8c30989108093076c518849d004e218c0248aba893b041454a83a980222acc55b86011546358c67e41db820a2a5430081db020a2a541d4861310c6186c5588a731b7e31dc4fd43a995462adc0828a9506af185c54280110457358c55941db820a2a54099c617150a18046848aa300222acc6b18ab6820b04cc08289fb03b62a143078aa31b7e32020edc1050c4627ea099c537020b041451883a703b62aec0998ab110ae023469d8fcd0abd04ce0ed8abb03e2004455981331546182c54282039cbe3732099c1330d96179c6df413383b62aec0f880111566041451883a704062a8c30581331509080e37e89470b7631b46318e911b9215dc25580b701760304075834b045607bc66f41db820a28c40ed8a850c16173c2d083a700221ef455941db820a28c40088ab3128e076c55b83071a1229cc4308ab11a161e5c37e83b5037212c444c89770bb6174c05d80c10b7e111428b85030fc247ea0edc01119d22aca0a5c0c314e60df41f185d510420cf2082c0c300222acc0828c8f150904ce79e8dcc820b2fe43058aa2809321141f18a72802300440248a7310b221940828a950ac604cc0a58b431462076c311860b13f62fe455141db826620dc0248a730022218c55b886515622a1442c8556829700440248a7310c604140c38a85026621945588ab710b226aa099c011009229cc099814b03b600861d1860b0e8e183c027802083b700440248a7310ca2ac40ed86a30266052c3058a8510c62adc2cd816710b22aec4a38a171bfa22420edc105002201245398865156204cc0a5860b150a21642b1886319222ada0a5c011009229cc42c8865020a158c55d88630296067463f8cf6829700440248a7310ca2ac443187728267059c008804914e6216443281050ac62aec65a8a30820b00440248a7310c6219430b8ab10c021dca056c105042601cc02781331c1d01260a580ad0c1e0122056c61b02950126008814b00922adc4308aa31b7e16843118bbc8093052c0568a1700922aec2268011128e1fbc17d886f0f96187454286070c362a8c54a85a106ae3b4c5f986b309ca404c269873b088a0894281414b802201240568a1713f60e040a58861156e1f2c17d8abb128e3ad46388ecf16e63d3c3c88ab5092a23040ed832d106e12720edc01110c22adc38782031712247a0a5c14b13f601240ed8abb14623594008804903b602b422680f702ce20dc55a87050faa21bc6698a85175626ba0edc44d00220124437873f156206e40568a170702076c5248911135d076e50b83911fba0f7c67e81b381c6010c091414b889a0044024886f13f62ac40dc80ad142e0e0455d8a950ac63edc51881b303b608340a583910c160f7c5518dbf1175076e0568a1713f60e04558844d0022012443781b9152a158c55d8fb7146206cc0f78a850086052c1c88c748297012455d80ad142e0e040dc844d029506ce39f80ad00922aec22680bd029741c480640ad815a12f4518407384261d1c1d3827304ee0b5c4a88c4900e502b60a58049157602b4310856317d902b60a58a95015a2a143a380491576113400889fb0f020df47db901f15622924430839b156e45ec5518d23185d052e0568a850e8e012455d844d0c3627ec0a5839b122e18043098a3115462ac46df83e31b06435c41b866d1569052e056861b009e052c70c8a30829727ec5249017135d02b631189fb0092185c30e860b1562158c6df8c768093004402480ad02961d1c1d382130366214459f41b38e8e084c4d68ab5154607c46c48a8482970044226883321ae215c55881f1142e41144fd8623150a052c7de40ad889a004442b81f1007a285c0568a8502963ef455840498022215c55881f1089a012401e8a17029602b47de8a84815b00f401380ac82971f2c0f840498022215c5188ab1004e07c422687cb0092285c17d8541150a02b630b81b2809307c43e58aa30022215c6df8ab10e1e08fc05689fb06fa06e477d8cfd152a1e045fc8c05024a197c5898048815b2a8c00888571b7e188c30d8e3a8023052c53980ad06a2108c2a6801103b600f48b590f1182228c2008c54d13f602b40a58a731576004455b873f105a1fe451883a7142e0ea455189111b02247e30e8a848753004455b873f105a052c53980ad0a9a2aec3fc8a31074e) (ReplayFast.packedGroup 6 0x2a6454d8a931a923f3450942738c0e20bc1398aa71e7a2aa2139c8571c16009c8c0401390ae20bc418801102ce113431086070b420b8c1908823002609cc4c58e9c8027059c20e916b00250b8e4898a4684e728044fb8f3d13fd0236038861d00ae215c0138a39151a20bc3098a9d0c0e009c38f8831002216f45678aab0d5231cc52883911c1645bc56484b10dfe13ea038c24f031e015c30e82731062059c1e6831b083a113431088570d96009c30982e30b4242b4417808d06da32140f18e3119ce3c941de845313ea28044fc82811da601c2171c167004e00f40f14273831e093c02b82730c26059c1e6831b089a18842da8167105e20c40088e0505930c6c64288230b7a18e44418a9a856b20c413acedb002109ce12781670636015c4178027159220c456780110dfe181c4ce8aaa849f20cc02b418f80ae20cc303818e8413438c54e418f80ae20c40c786130b41063e02b861d02ce08240c7824f106220bc1398aa922da2caa139c0110d523d3418d848f16562a2a127c8310022184c30385a1049e1a54544424f8746215c0138a6713aa1bcc0e58b65231d063e0c786130c0e43e420283a30e1e20bc01391810e1e2a0c74e91cd1525063e309883102ce063c516831b049e181c2d0424f905e2de20c7c82f0c42009c0c78a011406021c60d418f90620044417818f14562a2c18d8e68831f20c400885bd004e20bc2588f550e1e063c51b42099062082210dc5270a3e09f445f420994da00443098bdb0c0e123c5384057856a015a0adc6590baa056c31e40578412015c550824f002216f416490ed140e086c7aa8a3c8437086c1c880571542093c00885bd059243b456686fd09f5093e02b80a2843708245488a5500ae281c10d8607155e0d747ad421b80ae028c1648acd1522015c55080110ac6341202bc6171522180402b8a5505922b3437e8aaf04364674511421b80ae0cbc30d83070c26335a02bc0570c262b1202bc66f05922b3437e832f0c36281c4af85e70d3e185c54886451676086c53f83071446010c02b421b85922b3430b8a910dfa2cec2f386450c36013c1978a0712be093c511874d0266087413a41338736179c17b813304e6086c4398b2084eb185c548869f212a2fcc2e182e2849f06e434f83810086152413a81251876039c07582ed085e1b14127434f8b3a0154480432f859200c41648acd1c6613f419785b70c0e19145c7432f89fa1b2c3008b0685930ad4164832f106a2daa197cad3056a1d4c164c60f05910b8e41a8aba85930b2439f8607158a281c1718b2f0c0228f455080a30ac63e9402942e38c0e18046a342c9856a2a4456b86010c0e2b140518563226a3242091c3810242048c63c80bb035a10ba15ac60b155e188c503861d0c2e2b1485480a315420ad46548476856b185c2b142af83ce08ea13ac043160105f6033904902fa0d22005c00b065d08ae6c380f680172cb48a581f1001609d44318d09185a08ac677813e84eb002c59681f1107a1a4c6df90a70c2e080e41c83a310aa3f7486a8dcb040601e42ef85e105c6119c68a864907fe020427c4203874645441a585650e4a1792005cdbf03fa07c441c800b02cd06f61c081bc83e336fc41c816703e200fc0fe41f18406028c30d81f11072059c1d88617009e386441a845b2015080e41c816703e2189c1d88979045507c60f88835229507c60f8822b076220e40b383d30d260024051861b0e0a1f54000887503fa422c1c886171fba453c1ef8d9317563ea45a38eb50fb2250c55280990d4a22320f8c1f1107a21bc1d8883902ce0f4c41a874d2296000443a81fd1f36422a0f8c2750406189c0f88cef0455080e0f882031c160abc6df41f19b7e07c468480a30c363fa431383b1084625a434f917f0dca27e2115ca190d3e28520f8c3b103e2059c115900a84eb2cb48a5422b84562b043bd8b2d157d08ae4e8877b0d3e2cb4554420391aa36fa0f8c8391b7d076e7c68a86836b165c40c418989e634d20a5c7c31b3e401c71f87f50d3612d2099c273056a09d2024cab90023004455980c51562184c54a861d150a181c551862113f601244a08a1682270e44309862117a103160298a951e5200445598049142e1bf40298a950d96251c30b8601150a2a8c6df804309ca029e59d80579876029a029c05300ae20bc0f880270d96012450b801115662ad48a98d49208e29cc46d8a8480af0314029c05315462aec0088ab3128e0f52029c053157601240088ab30c162a1430783c11a1620dc02b40538b9e014c30789fb00222acc0248a1702260e5c3058a8509623c643238a30823f287442241138d96173c02981131576183c4fd856314e6052c5b38a3102ce0e440088ab3204a0d3a089c053018a183c4198167072207c4365811314e6099c7e2411393f6012450b8105883a4112062c0270092266a029caa300222acc4a3805307aa2aea029c1f10f96012450b80111566251c0298a3107223f2421440538f960312024c11f03e20044024861d0c0e06d454240499562062408f81f10f962ac40828a95150a188c4fd813314e60124331801115661bf411f8947022628c41d388330c16059c2d08b8d10460c9c19484fb00a622020dac22b1545062608f80111566080c0f84133823e07c40828a9500222acc1d68fc5105e1d4455a8f3d1509047e0248abb023e)) (q (ReplayFast.packedGroup 6 0x2ec0fc8b5b0746181c04388610c423424139811283f302ec001815110c2188468485cf0c0e07e4089839104e70abc590829b015d07e600181510c0e173c05180110cae16f443086211a1204d40fc426580ca42da043c08717f902ee2e780a30022195c03f80bb0fca149205dc5cf02a2000c051801110c202ec1d1830904ca205c3bb8bfc84cb1be42d6857e8177000c303807f0106000c0a888610c4234242e7826501760e44738810b015d02ee2e780a300222ff400185cf01461884043c0110cae16f409a85cf169617542e9884b010e1c442588797017603044118a4306462202132c5cf02a2000c05180110cae16f443086211a1204d470581f983f220dc0b38b670e4107e622d8c951a16440a0dfc54f0ba505468658011026a06fc0a88003037e432c008813503f218844fc8edb13e907e648c8010837f181c001415184e628aa09ac61d000504a601f8166823f290c7148a8a821b01347eb900e81a327e4019c623150500868b3871e8007008404680330cc2000c621830701a203dc086816681a300cc2e78021011a000c5f480a300221a642de874b18860e5c330815b17ce174c42088450c7625542a1871105560342001c0210fde00cc00190cb00221a643308b6104c9014e39f9010800700cc2e78053006616f40468661108a0f2c0018a2907222bf2001c0330cc224dc01087ef1c6e000a010c0330b9e1984010800b023e028c0df870f02a204a47fa81f90c4620dc09a41bf8b9e028c008883d1e7e1a440df84fd0b9e028c3308129189a05620fccc911506056451541518b9e008405185a1023e00cc330816701ee1d1c808411f804220f42e7815103f2173c051800b011a00cc41e8661023e13ba0a8c08d072209ec2e780a30022008400580330cc220f434881bf0c4621e413c4021811a00cc2e781510146004434c82e30c1606fc718802101590b8e05184ac82a300cc2e7860b0c1e028c0088151145638dc4fa41518066173c05180110d3219846488128811b00cc2e780530066198442086990b7a18ec2a28845055618f40ae808d0e1e0544012848b00aa23b425b8c911a0e2d1c1564151806616f485a408d811a00cc33081512196004417180330d3216f4226866110821494422863b0c7a15143ad815d05560344682893b092a1bf44718823184a0c641f642e39486341452641bf8cc2289c64881be82a3023401990cb00221984292875b108a210415585bd0d3218ec31e854502ba03446828a6d16ce05440b340d19512253c64888a4811b00cc330860b05c602340688b6714e224dc1ea8a7681a3059c17181510065023617185cf0146182c019808d01a21d2c3f78011089a2cbc31180f70d3216f4330815b16ba17544258841180e143417642e38c1600cc04680d10e961fbc2e780a300221a642de866105c61134597850702b641d45ae85d51082301c2a782ed8e02030c44f42e38c1600cc04680d10fde173c05180110d32188c33085cf16ba327c132c6d50372227a0ddcc7714810546330810d906e1492068c5cf0146004434c883d0cc2061c0fc81bb1e7e0c64068810f13222b1c1b88c4d044e156c420894f108a0d543c9879107d610cc21a84d10bba1b5a068c83d0b7a19845fb8278811b034430585cf01460434196808d107a188c0a840d18c16043431180d080a7028c029410d8b9e028c311808d0066004413283070c16173c0868d3884cb004431180330cc2099434c905113d9099601980110c4602341d3860b0b7a19845f386fd10950346019866100162fb4068408d8ea200cc2e786610c16028c2d09010806700cc1328ac105c60d5c519862315fe0bb4525901f011a29d2176c2e3006609942e781870c4620f456082ed1c610d5e17180330c46099456085cf107a07e48b582ed811a21ba171d17504cb00cc3058264856b2d9c57c42658b9e028c889800b00661d2c31189fd04ca218c59a88b684cb173c2bd8011154a29d427b88451c3e28cc1e580ed14962c2c81b418f80de0042019c033056a2a1a019c60f0b9e0994019818f158100ce01982ed1466173c61682e285db173c132891913f909960518010806700cc5198a750b9e028c2e784f680670bb42e780a30022063c2de857b14ea2a1c4a5826513fa0d5c1c88be7202606442e98841203a21145b3870901760aac019435784ca013c2e789fd014600442bd870f150e252c5258e1906ee2864197c0431d8a16f480981910ba621044228b6701760aac0198579114909962e7860f04c90bb62e782e3814600442bd85bd0b9e2b8a15acaa500163202132c00b20a9063e0c78a3304ca195c5f68a74831f063c3f782650cae2a1c4a585cf13fa32bc55e80ad143239cc03842658cae21043c58abd011a063e307878e811b27f42e780a30022195c3f7808d030e2f545fc884514660f2c67b408d8b9e028c5588a870b7a195c6578abd13fa252c31787ef1ce63b6c552808d0baa2bfc0108a1904a212b4525408d9b0e28643058a870c1e27f432b85bd04a217545258aff0a5a382a038ceb51d9e200a009c0570c3a063c1278071011a184c0b386cb002628ac4178831151600443fd870504ca2f5c8c28e1e8027004c30382b5145d09ce76d8a2e8027188442b88310022004c1c8860704e645ac14783df17a2038c0f78e1f1b522e2450a427390ae20bc3038e0b04e6) (ReplayFast.packedGroup 6 0xc25e40718c1e1804062803d073a015c0018a2d14de0f8c038452588ce18ea023c027008d147e0248b45154e32e44ff44f3906e015c005804909e62aa45559127197913ce06284f30021141e36986d50b36420a27dca2f14e23a644fc44f992f62aaa03ac0130006181c3108075152513de537864d14e913ce70f861301da241c4f644ef9aa616da062c839018912c650a8a831f7a2aaa062c0c5049d076e55f8aa50e0a46a2062c0c5072e12c45c5903f106e0874024860101c6387c59140c5818a13bc25888370c02076a245c45b1aa5076e22d80491aa6232c30b81da818b20dc41e84ef0962031430b886f1c620fe602483f90ca2186c2458a35159d122e3008b4701ca43cc5ba848a87f32b0453a8abf16ea2862062c4ef009212c430b80c5150e18040f88c3f15490316024865109620fe4496860101890fe6258860109621cfc30d84f307223f741ef898306920fe45b444f380921944062c73117da0312277c6130961123e51788c9091d12c641b8833014612c4277860700ae000c2b187fd00062a5c3078c7713ed13be419805700062a6c537839709a7475c81f44b1814612c4419805709a6000c549861d15022a6c9238bac89a7015c00188c50b422a6c2b186a709a62fb4516839117e2211454c83cb0e7e3f7404291971b260f7c8c486231f51134e0018a6f1886149225eca6f153a2a5c5408cdd13ed12de2de8699192228ac5fb89f4896320cc25844b58c9a324470f8a828963015c001804105362a5c051856314de1ff436a81b913ee183c31184ad8b42465a255c64d0d32188c30586d520ca32a45ff89fe893b000c127448ba12e261223bc16714d1119e293851f117d0afe18682be88770a8c21a43e186ce0f841ef443588e223fa219c549088903561c78e8301aa3832217c0530a51109e0fa8568884316642a342b390ee22f20f6c20d03da0d1c5ac82b2883f0e2c4e28b5708f6041c29d43ff899a0d1439641a78ffe200443387b516122bac34381cb09021bec17381a70b12003a1f6c8671af6265a064c31101910f062d7874110210ec6059836a875b219c1d68aeb0d0a16b43da86fb08e6205a1d6c867075a0ec458488091abd0ec62d688671b66265c40789a0875b219c0fc88531e562c221d4c43908750d76188839f08f90d5e3ca84708223019c5ee8110866f13b45bf432f8e320cdc42142ed86223d8210fc00300ad06ee21e848083370e7c81940bb829a029e2f0872c802302ec0dd85ef1496066c0dd8a4d0022282c1ae89ef125e029c3008a46814f010c37e84e50d3e029a0cdc1bb0022282c1ae89ef0c2e290c1768a4709ca066c51280bb149644f487b8f330946278485d8a4e8177087c05d8a5483370d7400881bb0c2e290c4f782ed148e139450580430336294439f8613165e292c3138a41129a06e436a8b9d14ae3cca0cdc1bb0c2e290c1768a47227a066a176c6010375087e0dd8617004e29443e581bb1486087c300881d1756291a10fc83d0026290c0dd8601148e189c5f941bb802229140018a55004e06ec0c3835683772914001801301460bb4313821f0376290210fca4500062954013801306ba028c524821f1a0216f400888db24510bb6305821f949a29140018a55004e294405180131a02292c008835d13de290c3aa821f19ba073c52041bb94960d744f78d0118ed004619780110337184c5254011865e004418383a90c2e2944523913d14850046197861706ba27bc1d486cb0c4e29040dc8a430022009c5d08a5080230ea45238a4306ba013c0dd832f14aa1944008913d14a21d341d683a703360bb21d6ca5506ba27bc5208a2507c6360c41c8da283771b2c19781bb060e185c5288a430752189c64843a98c020cba1bbc601001506ee1ae89ef065e1804365862703750cbe52280a31492000c0098d01065e2904525835d224227ba197ca45000629541d68fc50ea2290c3a68a510e8e29341bb832e86bb186c1ae43778c02358c523435d8c460d5e521832f948a000c52a802714a2004c52580a31a0234a464842ed906a1692069cd9f01a6149c0a542e3899a265215ace69153d03e60e6838f07de10dc23f886701f10a6e05d801284f3297c444862884eb147c32a863a84e70eac4754251871616b42d3812f03d507e660c8bdc836f0c448994151836e1b52038c07113ed04d630b8a6e8227000c5378617018b04a405d8a75022620e406241138176000c537860114e229b46618a748177184c04340ad835a109c22940878006028c3d6407199622912029c56911ed000e2e780870006219405680a30022361c310860700a604d40728c0701762aac541894313f21f2c03840bb8796173c0a880030c0e028c2d08011026a1884354819116162732056c5cf015a028c0018607154e04d413a8a88815b054404381350746014c8658011180e2ff41e5878b1bce2a32043c0870b9e028c008865700a6149441b89e4810f02ec0a881350b9e014c05680030146004404386070fa6290c76d8a468177173c051801116360542043c5cf014600440a8813500a602b40438a0f13e629b452089371d3e0942043c13500a605442e780ad014600444a686570e1e021c50f8a03151a255c1978a50810f173c05180110cae054409a8053015a0ad44a940538b9e028c00885bd0cae014c2e781510006028c00888610c42))))) (q (q (q (ReplayFast.packedGroup 6 0x3fc327863e82e329bc5408fbd142500b63b5802d0ed104d636c86d50c9a2d52089c113053629d409a8a190062059c07b839112f20042089c29b02e2076c552811303d22b02089c13504120a6c53a8a190062059c17d8abd03b62a9420e81130702043c6e0913108a228cc1e58085189207bc126821d1642212417b918884130a6c0ed8aa50062059c53a841d022604d450c838112961c3c1048ac11ce60bec63887f708a2115c7c390010a960f4c0d6879d0e0a406c39542098536076c552817103d3009c02b800300162a5c30b8e3883b70a6c09a8a190226076c3058a87008629d41c0803102ce03bc5608eff171228cc0f787eb017a095a0edc03102ce0a6c53a841d022604d450c838112962af467f80ef158239cc17d8b9118e21fdc22b8f870f1a15b40d68502832b26344c183de82e30a6c40e811314ea04d450c8381129600c40b3817115820bec20e8e730e661cd463887f708a2115c112856d0a9622540d6850482e30a6c013805700062a5c30b8a8701de2a942e184e500922d1c76c4135853629d411f813502e218043058a970006015c0138ac10062059c55e894b014639cc37e80490b7a208c5718b8d065208c20b8c135053600f402b800302a7180454b41358226043c14d803102ce04d4013805700062a5c30b8153009e24d40008a3282a70a6c55e8135004e015c0018a97001600c40b38a7507a62a944a58617150e139420e884316ce35ac3ca87970232057c77c8bf2826b04d41cd829b02a616dc4378d4082a7054c0b2c8310091054e018829b026a0e6c5608aa50226043c76d8a870ea2185c0b881531c3e038c590821d171a2af459f821310a104d614d8aa50226043c018913082270a6c09a8aa5022627f43118a8709ca2d1c73241358536183c4fe411380ae0a6c4fe80030c362a5a086c60f062d01a61c880ef0062059c0868a1f14f601a438f8a8d0372010c72883cb189207bc63a410d821a29b43008a6f0146016c024410d8536183c0868a1113d6166c0dc86d910da1804037410d8c1e04144fa87cb1f790416018810502cd03be013805700060a6c01881670c0229bc54b80a31ace2d9a072c8990d9d03160188386810f021c009409d8062059c008832115ee313c7468ebe80e320f476d908480d31c7c1c08a1e80a33ffc0b24031818a004441b80710062222c038829b1066015c00580030062031400880511426185c30d8a11229a27aa028c069018a0044419805700060c64038883700a220dc30b861b013a280485d89f4813b0314008822700d20dc418c80ed06b10106328808c806303140088069063200c40388837013a028c2d08e2d013a1274020409d853601a4196803100e2186c419805702260c1c41c84f280a3028c2d0805080d301a4310809c81bf184c516409d8026000c06280710022184c05185a10c3a22d2034c069004e015c00180c500e220dc04e830701ca28dc51687050c2e037a072c02700ae01c441b8b9b185a2cbc0f78e0508b61d2c38c90bc813b01c4034802700ae002c0018031018a00445388a6f013a20a430d8a6d229a27ca04ec03114ea01c45388069009202746618a6c813b009c02b8003006204d2034c03100e220dc034883300ae000c537861721e501a6419883700d22e6c04e82130411027602b800300e220dc04e84f12305027647a8839106e01c402b800b0006454c06280111cf2186c04e80e481d307a41584075826214ea034c057000601c441b8407145900c624e8833106e03a402b80311536028c02480c500222fc403a8562806303a40388837018a03bc86680ef00e200c430d802700ae20dc074870f08b61bf422680c5002201a427d40ef8c2620dc06280110c3603bc2728b47157e239450040ef8c3601c4309844d018a004430b841a806303a43878071106e454c4198691199a00c2074c24f018a004421183e5021a065418c836f07c63ecc7ba8b3101d23eec587822d01de08041598e20832b031422680710c260dea086c3e50c2e1134062801103b60f9441b845b0c3601c40278e19129a04348a986132132002c10f410d818a20dc0ed845b089a00441f2861b009e38640388613083620e40ed83e5106e116c0248613018a20dc0ca807119863824086441b91ba2a1a1f2c00300e2028c2d088c5232e028c03880c50c4634c20edc0c50022000c0388837097a076c0518a95127e2a6c5498d331082210c4ce8d4d0ed219741f2832508cd076e41b807103b6185c85e41db8c26076a203c61720d1076e22680c5002220dc57284bd107a01c4203861b021a185c437910f03b623748b58bad0961101e062844d00e20dee519861b080d043622680c500e220dc008861b073a043470c86172132076c472837b175a106a25ec003106e491c30988cb0917354c046439d81b62da210fc423139a30844108e3481a7353406942098f36012441b805708b613ba038c60100e1023641c804880e3181c24e80710146012454b808d106e2a740178a97014601246a9824e811b01c441b80270916015a038c60100e20234020803d043d02363008837018a0e74046849d0c0220dc062801115360824509439d8c0220dc06284bd002101c63008837018a0044038839d097b004c0018d331426491c649439d80e2182c3078601106e03141ce808d804e015c0468512873b028c41980570ac6) (q (ReplayFast.packedGroup 6 0x34606580d101be004e01881670002004a068c03102ce28cc417803c8197000c0098057019600c48b080490b7a3892065c0490c9a0024001805710b2004c01881670d32032c11580bc819739b401940bd800600cc64888b2806700240188167006602f4540800300ae004c41887fb019628ac07b8de32256087a065c009006602f4540800300ae10141d18013150e009c5468831009234dc32687fb0f96174c942863b0b260b3c24685431bee2cac29540bd806600240188167017a1874065801101a2061c61680f681a3002430e86232256182c02b8003152605b470f818e819700243a2803102ce0e5c6218b37030e015c0019033000228b205ec033017a03440758031019503ae00480d11b320672068c0090ea20c1c59b809c817b00cc008860b017a027423580a30b420ac205ec60b014616840188167004e015c0018d5d1849027602b8003230500ce30b80330c022a0a042c6930d32215402440478d46224201ec00100ad00ce01986170c262a1a019c617001200cc365803102ce00f4418861b1c262cdc02482670b86399c515403d8c3600f42f38057001200cc1cb83510d9600c40b38047210a04fc07b8195106a0bdc0f38049189201ce3288c7e808f015c004803318862a3401e8a110bce24ec1cb86cb0062059c3e581e3145636c44438eb508423b3c4798065099a011c0249039106a17941018a8b1332365c936821d03da260a023c69f0062059c2e1865112e500f602b800900660e5c0188167060e421413d8001145500ce30d8617002200cc50889f501da0de40188c4f02cd00ce01881670d3e0024183861713ea2a3449d80ed1252012441880571a3e17b4361822d10ed00864188edb00910026019860b00e6044c2e780a30092193401980090c1e12dc0398033007a00240868021006202140b3403d8066183c039800300ae00cc01e8021008d021638f8a39244a030c18d833c80e700cc00481130062059c3008a2d14de3b0430789f680df0b4c016403380de02140198a931a1e028c0248cc3022500ce03780a30092044c3268021010a264414d8073006636fc648403380660212039c06f014601240898021010a2644039869f22fa19345ff8158810b01bc14d803102ce028c02485a100e60c6c0898dbf010a19344118b290dfa10c48324085991629ba039c29b001207f40378a2d1452044c0518f4b0092188c32688ac80df0084004829b0c2e01bc51781fd14563b0c77d406f80420024089803102ce01bc53d871f244a1d9a037c61b0c2e01bc0b2803102ce044c34c820913ea3b0453640718f3203fa010c0270042186c037c29b001200c402b917702ce044c30b8601001600e4514892b13da28ac517841d1f42139466188210b8e1fc40758dff1e620efc2ca816e807300c40944021804e015c001829b0062076c0b34009853600c40b38009004e015c010800303b5002600486230012044c14d80210146012401c864d0c1e2a042d08a931b862fca01cc0210146012403880091322043c089803102ce00e45408a8b0ff6047c30780d10d3e49b407184b48073008405180490012264467881128043186c004c021001200e403980478c0204d201cc0ef00130024010804f00e200c40b3806f0072009c3a68057126a116c805813314e100e6038800900de0084089915321e602140248073026a02745468a83210a00e4023409d9db613e2039c009074e008402787471fba01ca042c3a704f61e6a037c113053607c46de80699062015a023ce05047e0cb401881670d3e170c2f5890d09ca139c49d8a8b1512267419383290ba2230438c82f903fd00260388021008e015c00480ef0536089404e803121a601a43ea823100de2664812821d217a2c847a18849073a02f40068333010a12ec81691010a7a1922034c73f204a42f2004c04700ae000c03885090c020a6c023886f0062015c00180710042142404e839107f2382c6078008808f011c03888310042009c8a981710c020272023c11300e220c40248699008e0084013915304ae209c03490af0962170c661909d020a27d2023c071004e454c41881710043008412086170146011c0f4424180421d141d386171a762cfc10980a310a207a2010c829009209040018057004e0124089864d0536182c6df84ab00410ac60188167184a004212bc07122a60e447028735043a2c847a181a30c02042c0ca4241848218bc03886170c162a6c0f48a93004e387c8c28a9c848318bc03880310c2e182c2d0907e826b028c02481130536090434c864d09ee27dc54e81b90269090608980a300921a6414d82410a0e289a120ca9d16aa1b4a038c071014620bc0f4c29b006207a40b340718c2e20bc03842098f963bec4bd407180ae1804104824122d634243488071049d082614d886f01de082412b8a708413015c14d800b10de08240278241126a1d3409982578062059c02b83d302262cf4127c835009104ce027811313e629b453b914d09ca004469781328483082441a823180ae044c024803102ce0a6c005865120ca170c66185b913ea125c536409d8062368c4a6809c844b00c41b683a7072203bc6d1809c843f1bf454441e983d2015a104c835105e0a6c018816700ae186c0f4c563000649820edc0a314de158c5b341718226012434c829b02e21934120850722cd05c60b88a9c81ff) (ReplayFast.packedGroup 6 0x30a2158c74320f509d62de8274854301944c9429b8e820b32015c38f00550a4e594889c84f71a644aa40238046223a13cc85f1bf1099e011887e804b009441542638716450a0a3c85f028d095e0cc8eee8483192402442318bf615f45e484f4845704041cc8366844b454c0758105160a01a210fc0eb023e1504065400380063bda104c00304f1080e00182b483ff000c65941fd800624520f8c003211d07b600186e6800f000c00341e98006098a0f3c0030c59024600180908273000c09c41e380063a2a0edc003228d073e00190c2833b000c840419580063b720c7c003088106360019190830f000c91c4185800647ba096c003025905c6001841082df000c6b0416d80060a4a0b3c003226d0426001810882a7000c8c9413f800641f209ac0031b7504ce00183008263000c31241298006288208fc0031585044e0018a7c821b000c438410580062b42077c00314a503ae0018ad481bf000c43440d180062b62065c003151d03160018aac817b000c31440ab80062a7a051c003147502760018a04810b000c3ac406980062b2a02bc0030ead00fe41b8476807b18ec320818d191100e62e18ee10c7900ce2f285ff12b100c60018a53030a29f2013c0031941004e44383ae8023000c5df400b8b52146a004c00312b629a45688143027a119a001c0110026000c309803309fa009c11f803d0eaa002402b8031001602143f58ac08063000c3008011006613f4013823f007a1d5400480030c2600fc02b8031008600e201fc033002213f4013823f007a1d54004805700d244f400186130bce002c272803e8013000c009800910b2022e20280878bc6242a034c0030c26004473985e70066002c77d403d8066004400480130006184c0e7860100ae002c01e80691ce63bea034c033007a44f4019803d09ca002400980030c26073c02b86010016004401fcefb015620d48a9403d8012004c0018613039e015c300800b004e00cc0188043002200e65558943154a1f2c2cd8dfd0b1e3b3c3464031802200cc38f80030c2600c44fe913d007227e2018c61b0005009e00180270062388201cc601000500c601380110e3e000c30980330c3644f44fe40278066000c30980311432004450f859b124e009c40e810f00721f2c59d8efb0e6a00fc3fb91a300ae0b143464031804e207408780110012004c0018613006601a401c8087007e015c2db808b0092172c2e48651192200440098009000601a4024865100662cec4ab8ac9187a00c40b380931bfe00f422287e123f6145a045c0090026000c00880690d2d021e0098009000601a400885c30d2e0122013c003004e043c01f86010022000c0098009142a1a44034c74708e900fe00880090026000c309803309fa20bc530860105d62aac552859b22ad00e60018613007220c45e540398006184c1bb8056804f00cc2f380030c263b6c5f98049001601a2008c011004e000c019861b0c02184c4fe8fa113f1004600880270066004c0048c2d000600c430081671eb621ac6124027800600cc00880090026186c4318d090c02184c0138a1513d6286427280ed0fe1009e40e80030066004430d8601004e46744fc4027904200c40b391c70023004401380570012004c6168003106a04fa008c0090026000c309802700ae18044318d09185a00cc0248011103a170c4a18aa7154a449c710803f142900460048003002618041d180490c26009c02b800b0066186c4318d09185a00c40b3803912862a9c5528a1510d630943e880111046065460e8c3d064e0ca417b8445043a145c26f8b708073012476d8032800700cc27e80870072022c01380570c1e028c001800b0959022e0048013074600cc04e8405018a379c04e8087106200e43078dbf018a022c36380bd1579031601c860f011626440198a991ac62a4a04ec09d011700e4045808700ae000c54b80390066183c54980a319860122045c00900260e8c42c84052256275409883488073021c0048013074600e40018057004e2164530808b2256231a045c0870072000c02b883101161b1c55e8d2b0179022e00980090072000c02b8033080a0e8c6f340398066021c0048013127e2a5c4fb8039004e218c6168d0900ae357454c8a13014615ec01fcb3b187a307467f803d8062059c6ff84711132141201cc03309fa021c82e8a9d0026002401c805714c20bac0454039810e00cc27e80a31cf100be0bc88528027002400980a3005e0c1c01881670c2603da017c013106a004c4188057006613f40188167005e00fc834402fa192004e0658013007a031401780cb007a28b401c8056805f20bc0138a9d0066454c0178c14818b032c01e8009018a015c013912b019600f4018911a818b00e4516403d8c02004c02480330062059c01e80571e3628bc4648fa0807b00c40b3803d002210b4300804900261a64365803309fa0024013882f0c3625948a9859b05423b6c4548aa90fe644ac3bc851e807b002401e803309fa004c0138601105e41a48a980490062059c062912b217a38146f185c31556411c55440c580261b2c062403d8012180400986cb0062059c02b803d10c6446201ec01300921944019803102ce00f489e8c86807b00c40b380011471004e06580130c0e054a009c049006600f4009848e807b03440198a33154a2afc2728ca30062059c56080270079))) (q (q (ReplayFast.packedGroup 6 0x32a066c2e301a900de08f803701a203343268164819b002401b80d1019a00640898069020a06fc19182a50552093441085d30946175405b877720020db419880a320864a141a583fb042600ac0f4424d88320614721903502020db4094836b043a09320dfc821037d0c8e068881f047b20cc038847682630c6c14040378032044c004811f020a1e243c3866117da047c3308069020a028c01b8131108a04a41e583a4826303bc19182270479033606683350146002408280d11066047c062841f01a2173c40f806908ee07a406a81310efe01c2098c06901d62fd4098441f8a96154448d44078efe1df4222433586360c9623b827f906603420a8c055121e1e7a066c1f1018a0064089811f020a2ca43c4878702a212a44518fb70cc2054408780a3019a03bc19280c718c503363308037871e0cd200cc00900d200dc13f840708ee07a400c80d10156047c330831b01460e54870401983d211dc18d80a3072a02ac08f840520b2023c1d280b7041a033400c80c502ca19346314407880e023219ac821103e2f9c2ea8845066a028a203c83304fe02ac01b810f020a2ca4068877b113d09fe01b8821001201a408f81051652101c210841f23b6028c18c831d063e03bc02e81f1106603443c4865104fd1086203800900d200dc046841f88ee07a418d839501463d7c06c896e880f00dc2038377070e023423b81e9205e0c6c0514407801201a420384770636028c2f18398880f192c01b8821020a2ca48ed80a306320c7418f80ef00ba07c441980d10f1209fa01bc03701de0c6405181e9001201a45a183bd825233bc082423d904217542e98b83108a1224252417d9db6032a01bc105077a03443c48821023e2ca411e864b006e028c18d831d063e11dc203808c806f08f41de800900d204143bb838b083e00dc0be838709a60e6220fc64b01a2208440f8be7015508f61de80d1057e0024034811f083e028c11e83cb080241242018345242e02aa1a2c4cd068a344a20fc10501a21e24410811f16520c6c18e831f08ee023432884078d3209fe2928a5d01a108f61de80d1057e0024034810507163fb41a3820d04fe240c203841f231208f45af8398847b23cc5fa84c31fbe05c408385f70479107e1c58b8b0731101e3bb8bb107162ca4046847706520c9c20388f307f2462403c83e087f32fd42618fdf06e205c425085f707bd09fe004806907160d1c1068fed077a034415f810516521ddc1fc839908ee0ca4193827f080f055c3dd8163090e145a13fc38b068e08345d88fed11e609fc10680791b960dc440589a887f33fb41c5843717162d7c8c488f309863f7c5fa872702e2203420f43bd90420024034811f020a1ddc41984770636028c202813502ca0ef4429885d01d6454c0038765080d0ef60478213041a41641c585e311f209fe7ef918907c1094e41086990c790026387819500120a02114ccef01dd079642e825283a31bfc13f81f504520792004c1050f061e1438781950012074437f82a1962205920e8c1050dfe01c207fc6630aa501c6410811f165204d40b2864d075d00263878195061a02ac004883308ee059409a81050dfe047c3bb800303a20f2c20280a30636208c3c287830dfe2ca407f86390c6a01c207fc3c30eca0a0c07f4269904617241df896b0779074642e810510a633ac344830f03a2020403f91b914b2090c28c85b083a321744298ceb061e1a2c419847702ca1bfc38782690106160415083f903a200bc62083930146015c18d85ff0837208c2e180c487f342e430180a30757377406242a181de2514677848108fa04a41d581d084d321744298ceb061e1a24345883302ca1bfc387800f04d217fc06285c3004e04bc83b4269861e217424d85b100ae205c17a8bc305c209a415040098e1e065400481648777032c1dcc00319990bfe1fd810280131c3c0ca80ab00120a0641984768013044c20e811f020a1e143c18b2900121a643ed87dd0ebe1d7420d865308e214140a0864310420f12004c113083a047c34c81050f0a1e0c3bc86ff165200243b8807105020a0c32980ff092a0eec1dc88d307f2032c30c809d1ca206e41c082fe8013044c20e811f0d3204143c286ff16521d9421087d1001218dc1e28329064e119a004c11f0d32044c20e8421076618f400488228843208431c83c480e31dc431d82830b9201c220dc7db0fba1d7431f8141027a22c2208c7d1027a3be2203c3bb0c850fe63c18785092211c437f83bd077e1d94140828302821e643688505094e136c24c400988ee0c9c00443af875e149c31d43e589ce38f21d7c8230c620c9c3cc430d820a03ac3bc8068857f04143bd80ea852b208440f876f07761902105c743061a082c409829504220afa14ac2e1052900f62bc8b2b064a119c01e43a787260c445ef880709050dd6077837502510e8e5958104873b1fd42a587f680330064015403d904200f20a8c66702a10e6e31786c8873318bc41d43978c5e1a3a1c8c62f12e9005e317801682ab18bc0aa40498a7201221c3c67900910dee33e8048829f053c02443778cf601221b8c53300910dbe35c804886b31adc024433d8d6a0122190c67700910c5e33a8048860f19cc02443018ce20122167c6bf0091001e4188006859b195c2b942c58ca22d9a0adc5bd02b50ad6594856e800b219c00242b390ba) (ReplayFast.packedGroup 6 0x14743b8420186e602720eac47702762e8a0c6c5bd1d2a208c38687630f320f1204dc09b014611dc056816180020342056c16503d2008c0c2409b83d2008c055809b032a3814150409b88ee1ddc084809b015904260f48023020a0afc0e080d081370634089402380460c8c084809b019603bc0048777176204a430a809d1b020922011c105001203bc08480230142034408980a3025a07fc07783190f121c3c59484231906407c47381d508a62bdc0b08201115621ea050c0a102c90c8e011811301de002415f80d10bfa1854062809d18660a02011c09b0196002401182bf01a20bbe0b282a58bfa0a7e76d80c480471ddc08482a50136032c0778009020a17f430a80c5013a0a7c12580d10f0e3d6c191824b01a220842e185c50b8e0c042f280b7004618ac051402386e635bc19f81ef00460bba14fc5fd018a0c942e1816501a20a7c191c81d0bfa0314433919d06450c9630a809d0bfa3d6c0624323819204a218fc0d1063b03fc23b42ef84e204a2152c1090012026c3bb82a501de041417782a904e3219c0db8743062214040278a5905ca09c2177c4cd10ce1c8c16383110a020ac452c82e71abd0b1e1de80ee855333bc09442a580120424266817701a20a7e82480a3050b0fcc126c00108ed04260048109032909262fe80c48213059407780a18bfa185406289050139026e3088008806f2fd45e0904c805716047244019871e3f740154009803200dc0c2808d001201a400c8037013602ac08f8105049202840844249823e0284108423d87960f3482b80a28423034433081e28213034415f866105a204220e0c0a1015506161018104813700dc05581050032026c23b8e69011903de71580c48137041400c80370156026c050ce6902c9026e0948003006e02ac00c811f020a0344594866103822cac75a8682806f00640048069020a1ddc01b809b01a20afc05084770006334c0c280cb0e862eb409480f7018a33bc077860307160e646d881df91e613341c390430bca0fe44c3418581a2061409480f71b9636c41b681bf071603ba0dfc42d15ed061616880ff8002028a050c09b01a20afc01b80090032041400180a1011902fe113923a81431c14068811f16521a6459585f30b86172c06280a10252324c75a80ef0a2e01740b186e9013902863288845079601a416880a3017e0284301809c817f17fc06540a18ca21a6459489090daa03bc0d5843721d1026e419816508ee002400c811f020a026c04e86990faa1c1441e8b291656170c2e485cb018a1ba42ff80cb1cae02840a882ab053e1dc431c83c281432ca4003898f080d026e59585c300e100de08f803701a2026c04e81650142186406540a1998601c204fcbab0189026e01b80d1001201a408f8777017e028c41985e3014211dc0868069013e044c20e81b908a60f4480c809a817f02fc23b803704fd02fe089837d1cfe047a04dc7ef1652026c15581508143021c1ff8e828137044c034809f1ca100de089800900d2173c08f810516521ddc15f8037107e194433380bf037203fc051809f08a6061449681290136028207fc113023e06e41be8453083a03060468476817f02fc0344037857e00240348777006e02fe04e8cd3019604140018705175601c630180c4806f041415f8113001201a42e7811f16521ddc0dc8037065a027c03883e70142026c056cbb10251028666980ca81371e243c384911142010c04d409f821e044c0188381125a04a2038c113023e06e42298113023e06e436a8113083a11dc07f811e806f04b442240198012041400c8037013a01c4094809f015a02fc089811f03722ca4050841d084a11dc41980c101a21e243d186d481430cb42e781130702047c0dc8b29037e11dc41980c101a21dec3c4884507ce124402a88a11202026c02180a0837f047c0dc8b29203206fa05fc037013a006408980710252002408f8b290aa202fc23b841d037f0e040dc9029208a39ec22983d102a102fe08f883300820342056c07102520064089811f006e02740dc881f020a2ca405180f7063a0c7c23b80c1017e02b207fc699011902fe1f1827e815b0e043ea8453015a1094814845901fe02fc24884450ad2226c28182850a461dc207fc12504920d0a060c78704fd027e00c80710156027c05180f7023e044c7db8324813f02ac40f8105013e0afc07580d10efe1df411e409f8fde00dc055809d0032044c03881290702047c0dc882100122ca404f84530556406422b82ef018203fc0a840c18cc21e8c63b409f865a00dc05580190226047c04e81051652107423b883301a2108c20e88210cc21754060809f02c60cac05dc1df181101c600c811310420024034811f0eee01c415f8743017602ac7db86610146084c5a8872e817700240348071057e1ddc5d8800900d201c415f8743003208fc0898037013a04143bb80a3025a0df45d782110176019c266872681771e1c3c4877b023e02740dc8b2902ae125446982c680e30024034877701a201c441984770636028c10980ba80e303440388131014501c601b80ab0012034400c8113023e02740dc881f00d20414109883308ee07a420e91af07963a0c22a853f054a01c201bc0370156093430181be849b00dc0558019001201a43bb8cd3057e04340688833124215d409f41bf818a043c08f803701563c1c41080d597e6)) (q (ReplayFast.packedGroup 6 0x117452c40b383a6008c07e800910ce1ddc05988111026169c184846d003b007400740b38eee002401185cf01fa03a409483cb237207e418482e5017202cc04e88a708ed07e607e8017004600243bb800f1c8a00340fc41d383a603f41e585cf002e002401187770e8604a4304809d001a11dc0fc812f114e03a643380a3071609448d8844301d20aba0fcc477013a04a41e588670b4e3cac37d825708de11cc1b290fd13b2161412088a7014610141cc41d381fa005c0048777032a01a420283ed0146073404e86050186032c75781818b7a059207ec5cf002e00244338777012a169c07e818102de1bec0ca861f04ae11cc5758b95075a06ce28a85850acd03f63bb8009012a03f4062817f0006074c0d989b30329074e2d388670b022044188830f0b0e019c18385610d520d0464080ca83671d040d2cbab019503f63828104812b031407e85bb012903f600480ab01fa101482484030802065433f834481fb02ac0d284770012028c07e868102c103f605180ab034a11dc3bb80090046005c07e899702c103f607e842a834b00241f9867f0c2a003207ec12f10ce11341d68aeb1dbe1fb42d683ed01d211bc1b140958b9e031400b802300121ddc04a80a3080a0944824819501fa060643386fb02de11cc66540fd90ce0c1c35480b11726204418487ec812b031400b8009012a11dc1f980fd013a00343258bf881fb16b443381cd0c3e1bec0658ccf060d025619680c50796008c09780170012219c3bb83b3063606040ca8095013a07341ca8925179a0c3c007841701fa225c0d44095812a0e0c3a181288303173c1e5886715d616b434286fb039a082404e83830251005e00480230eee005c0ca8867030200ec21e830917be074c4cb85ad1036181402b418183020274419847702ca01a443381b3025e0e9c1cd8129038e06945bd836501460db418d81fb0676325c1e5824b015506ce04e883308ee219c2d391eb0b120c440fc8129231e214c05183cb03f6484a0c0c1650d26219c0e683951a2209e45e6803b001e0314159836501c6330200bc00900461ddc0c081b310ce00ec21e830903a6265c42985f5002d074e371884f090100d643385af0e822fd440d8035132d06ce4338165018a170c34980b11b6606848dc839a8303002406881810e82085c011843d061202e443387770366074c07441b3804603440c08741042e08ec004833d087a0c2405c809d0886028c0d9864b05123e940554289867a0c0c1cc423b8006032c08282318e0a027a10bc0cb001200ec0628217001e3b6c1ac42179db60dba0c0c0230eee002443381a1025e03440c0800f061202e440d81d384a21b7c0d9c0a3001a09320d0c5a70b1220420c0c86706de1af48dc80c5078205f2064c86710a6034423b80c9030204ba064c47710ce214c06880c9001e06062d38f2b11e603fa064c867038e11fc1c580fe801b003404640178b5a219c1b2836b08da11bc07480170df5005643380c8801b1ddc0f28023032a002400a800c821705f4062401590ce00543a1831117be296200ac1e50136028c068809d002a17f448c80aa81d30c24172881681670fcc2d6843710ce40fc1b5846f0bea1bea00ac3f310ce03142e186a9002a0c245c980b18e82035200ac09b01460274094837f07e616b443380b10df606ac0e3846f08e600540858b8a81630fcc21b8867002e11b458c40178b5a205c8f587ec801b0024011877703ca065404d80a3086e219c04e8105001a12040e581c7002e0e441e4828b051a0b7a00bc43710ce11f41c9836d0902071c0e581ab002a02c487e85ad00ce0a241e482e9002e08741af86eb10261d0406587051eba08c406240b1810626e4170836b0792005c0594015825210dc433800f0b0208ec3a0836b0366032a006c00900461ddc0f281950136034421b810516520c4418783090162055c43d8015042e0a4439483c9101e08ec795836b0076003200ac0b103960c2404d84371652074c36881a1001e05241e4818101d2029c00a41a190ce169c79586930076162406283c101a902c604d80a306220c24187843710ce019c2d680b105be0f241c881a10dc10b7e04e80e91a261cb405584a3134902c610b82910e5a0f2411d84c30761026e21b886707160fbc5af8b5908fe11f41a48215041a071c18482910792023400b80b08047026c011808c858f0ea423f42a18b4e0d6437d42718146219c07781fd06e61d0c188809d0b020ea44444023813609fc01182c683ab200c04e40ad8b5e332a01ec5d50155008e15f845b0e86008c05586570b7a026c1d98009020a1ddc01e88670622297c5c98a5907e6118c13881cb1f2100f63c480ef1652044c42283e702c622bc01e409b820a02b406887870f1207a423b8023015603bc594842d031a026c082810983d22caa04dc0ad01a2065404d80090212219c0f48023015603bc08287770b760314150832305be1d041e0917303a90c8e3bb87270e860aa216fc1e908ee03bc2aa81d50e8604a40dfc1bf06f20ac6304809c83ab0cf423b842d10ce1ca419181cd013a0ac41838b93048211cc23c82df03aa0d2405142b1885a0ac48d081288647219c3eb8067061e490440982e714b10a860048023015616ec062833d103a02b406881e908ee041459481570642058c3418105050603bc21680030542090409d83c48543) (ReplayFast.packedGroup 6 0xbd464c40578eee0024011800d002e065404880570146216c42983cb020a01a43c287830e0a044c594883302ca11dc20e831b04d1015e2d3808310b6214c4198e8308160ccc05882650626015c0d988168163169c041838d06c60d9406a8a5923d6096405840d5871a169c12f8255034202c67df86fb0256065a048c777002e0654004885b10a6008c00680b1001e1fb40488e83081616b440b8811062609ac12f8b4d03460d8a048c777001200340ca885b002e214c05887ed01aa041438280a3012220cc2fe84770756059206ac5af102e204415b874f062502460118009032a02c40078777002e216c0828853001a044c074809101aa20cc68d40d5856e0f2c1fe806701fa049c0e1817b013a096c12e8f6281231ddc004800d032a005c42d8853014602c43f6810507961c1408988170b5a0ff423b80fd0636027404888228163008c00481950eee005c42d8853001a041406a80b101d204dc11b885b1d060e342d682f506c504de11b877710b6214c1e581131066049e05180ab0e0a11dc18d80fd013a08ac0c340fd814611dc18d8f25015503a642d8069022604a402b826507fa3a0c23b8dc1014502c603f885b10a616bc17a80e9102e0b9405840e990b616bc17a807f10a60b5c058c0b102ca18141cd40d5801217f40048195002a0592064c5c30d52184406a40bb8f7e0bdc10c40b18df6417c09b8414802f002400b83170d0202ac2de8bdd020a1c1441984770162102c6f180a281631ddc0048017020a0c5c00681130c962f7434080ab01621aa4062885b0c0a20cc06585bd052e20f43f78b29017201a410581290c1202741c080431d8a05442a5854f0a1502e60658c6f015502c6382829716520a0404dc5bd04ea0eba04ac5bd165202e200bc00d032a02540118009020a000c378870501a2169c3258777002e078c05880c51756032c3a0808d01362114791829b025902c6325801703c61814065808d165203443c480ab0fde227c057c5bd0e0a208c05d8802812b002436e80948153031408280031759026e0328061072d025604a80af019202c406280ab0c96008c0068113020a034404d85bb16521aa45b38477031e2fb4051884507960f9c0b188af1d7218f431d8761104602a40a281831eca003c04e82dd071e049c1a440b181560314006811300120414594831717ba1a1c419829708ee1aa420e80b101460c6c13a818c816302ac06285bb042a02c44b840c9812a02ac05780c50b76192c0048105165206540348e05062e1e0c3c286a9017320cc1d78476815f025400480af032a02ac18b85bd00d2192c3028c6f019502be04a80af00120414382868517ba0c5c325883308ee02ac2de80b38156378c2ea80a3016e3a0c11940af80460254055864b001a044c00481050eee0344057817f0166003c16081e3031e02e417086f10dde0b5205ccb290b7a3ae435686af0a0640740b140b380121ddc011800d012a02bc0bf80d10c96044c03f810701660e5c2b080d103c6063c1b58365108a04b41c682af0e5902ce32581c302e606a40c78b6708ed02be325806500c20e5c04dc08d03c5025600b8008807b17f400ac6110215003600480150156003400bc61101960a94180400d802a02ac00b800900461ddc30a800d007a025421e812f08be11a42d3824b21fa06542c285710191025600480150156184406582ef0012005405585fd012a002401e81c7002a02ac4338615001a11dc011809b001e0c2423e81610716028a04dc0950012065401e81c7002a02ac4338615001a11dc011808302c2028c1c590d906ba3fb4157820d12c20da204ac1050eee002401e8705002a02ac30880cb08e6025487e85fd0f82027a04ac0090df200f600a80ab002e00244338615001a008c3bb86fb07da169c2fe8195012a219c37d85a7025e16b424083090191005600b800910ce008c3bb8015007a214c068809b0df609442d380a3025e11fc1b68395013a003448e8476813700543bb800910ce00f44298195002e008c0e581cd001a11dc04d843d025e11a42328a590b4e43f42c2816101460d1c4d488f28137072c2e788670136028c128835d11e603a45fa816e8137219c4298160807b00542e7800910ce008c325809b062e2f7434286870b7a0c3c05981cd013a02bc23e838b0146030c01e40af839a02742e7843d08ca3e940519059011e083c4799199055e02bc1b340b38012026c5ee830f062e16f4011864b002a219c620848501460e545fb809c8137065400a800910ce008c3bb80b3019602e407e809b1036296437a81ba81370c3c0bf86090136027207ec609013a03f4187817f0137067c051809b0731067e48c80d081fb1d0c09480cb0c120274021886701fa030c1bf816108ee10dc24081ab024903f605186f3188102e60828705018a02e407e886704863b6c0bfc3070642019a05cc8670b5a169c37a812f09020c3c05c806681fb1f045d540b99db60c82059c1950012219c3bb85af0e820f0440d83090c0a03143f6877714be16bc32585870682128c63640158012008c3bb80fd016626cc0ca89b301a200541f88401063900560bf89b30c96019c18385bd002a02e421b83988173182404e85cf17ee03a200ac60907261d0c52f8015009e35fc03340b383a603f4004886700461ddc05c80b30c120e4c1888a5f009e067c52c40b9887a)))) (q (q (ReplayFast.packedGroup 6 0x2c2442e80568103012c3a7844f057609da029c0ef0402028a012c081105e009406580eb00a6182408f877722a63052040c00502d9014e06280eb0f9600140348025199a032a012c61f09fa03ac0518b29000a01a43bb80ef023e009408291531c0a323402985bd1836478411291fd0532034a029c77700a618640554053965217042df83f712921c6444181f50093014c7c94025800a20bc0b64005800a03bc0fe81ff06da028c1b980250f5e2e64068809d00920724188877716c611ea012c0ef01460dcc04e80050eee07f40ff836d004a020406f8091038a07240078d57060a0344421816707960ea423e4091804a020406f80d1014600143bb81ff06da0004421847707960b1a040c02501a203bc0518373013a00143bb81fd03fe0db40e68081001e0c14000884308ee0f2c21c847a81030094068877716c603bc0518373013a009406887770102355c0b3808d17fa020e30a80aa81030094068877701de028c1b9809d03fe0734000884108ee192c0a4808d01ae01ee5fe80aa80930ea4126402581de028c1b9809d000a07f40ff836d16ca1ee4204802510be1a1c8998305001e01ec30f85b2804b1ea48a980eb0eee047c0128c150195009607780a306e6027418c81fd002602ac30680c50b760e8a002c0050e1e03bc0fe81ff06da012436580eb01460c641b9809d0102032c30c80ab01061ea45b281050392183406281f10b763a3c0ac857901c603c432f8e9511a200941eb40838eee30ac0684081800a03ac02487771955012600280ef03fa07fc1b680eb0146047c1b9809d039a01245b28d5701a204143f386150156024404080670b461564498858a8103020c040877706160af423d88410896027e32b808c81233fdc1ac4049823e001402482eb01d61ddc7b7404981de028c1b9809d03fa07fc024885f00af1024139404983fe03bc0518373013a055c00280eb16521ddc0fe823f089a0344024874901961f2c77687f50fe6165c40c822f0e76139430480c4809307fc07780a306e602740ab8b29010607f411f844d0c12031482980cb0f96139439d8eed0fea1fcc11781b4800b1ddc07781fd03fe0db418887430f5e2e643d080490146047c1b980050139012608281ff01de028c0688373013a07246a98041059e000c38288410ed2192c000851d0482053c23b4041818a210c1e5833907b2351423b88410156053c32580d68053219c575840907ea2c244d985ad218a0bd439b83ec804704743a7831102d1005e1238121110e0a4a009c5ff002e1d242658adb014620cc23b801302c9005e00b86110e92132c61b80d11082047c0208166802f1d242658ada80270c6c0828e2f018900260048013057e034400b80ab0c22007617780ca803304bc23b87050052378c08a80a2802f004c15f80d1050204140098017018a0afc06887050b7603ac3bf8b2902ca1aa404d8b2b168e1964194832709ce145c20340178b9e004c18682bf01a2008c00481050eee005c35d8f270032182404e8605106617ec23b801d0aaa1cb410982070146038418d82030091007600982bf01a200243bb87e70b161bdc2d186ef10a6265c1e58e8301fa044a00cc0090c0a0414004802300260c3415f80d1002e3c9c075877d0eee007402b84a303020064051809102023d5404e40918d7617ea00cd153020a463c4198113003211da02bc777010a1c9a00ec12917ba00740f681ef042a028c3048833013a2ccc23b401d8d76173c2aa86ef2121005e00b801c805304fc7fd8c08803b015c009800900460afc068830d020a1ddc065801d0252024408982b10046004c0758057020a2ca40218b4709c6137c0088029024500661d9841d0031024642f86091066027423b812902ca16f404287290e4e07bc04882631666028a048c4a3020e003c048838b0bae030c051409184720d8c4c382d709862bac23e401d8c120244089839317be0072048c09d0b9e302410e805101460a0411e8f6c80af004c004802322a6173c08280eb0efa0c3420c818f025e11dc089801700323024304823d043a0274058805184260e3488e4019819603ac5a384e3165204a417d8085027e006404e838108ae3e1c0d6872a802f181400440138012004c2fe80ab0eee0024011800d002e015c03f8013020a03443c48609013a1e1c0898091013e2ca406083d3083a35b40518bb102520e04028409f820a00240098b4709c61814065409181a21e24304809d1652181405780ca802704143bb80090046003400b805700fe034408980030122004c04f80d50155027e23b80c50c22027a06ac0c50e0a0694068801308ee03142d78741168e13641a084a30b76133c0464013818a1c145948bab019618440558187203a0ca41938012812303443bb80910c2202ac07480d508ed03a614d812d01d1024606880d5012211da074cc07011902460658091018903563a180011ea2028a04fc0cb012313946b5808c80ff0414382885b10a620cc23b800302ca027c05585bd00fe0314411831b0146333c81080ca80ff216c082870510a620cc0018091013e02ac23b83cb0226182404e807f0df616b474180b19eda028a03fc85b0df2417c12b807f2372041c725881704c237aa048c7050122027e30880cb0bfa027a048c85b02ca20cc23b88530156080c18d80a31d0640842d680cb199e3024062821d0076) (q (ReplayFast.packedGroup 6 0x1b642c685670a3a031404e808100f220bc0b28487020a002459382b50edd0086089804500ee01a40278021019501de066809d070204a4916821320ae036c6d38e82809701dc2ff804b0189026e1a485e5098e3a0a040c23505ed01de034804b009f0314027816480a70dc403c404f808a044c02980d9009e20cc1b68077068e20bc0f78009162d01de089804500a6036404e838102520db420785e100ee01e40408367043a302409940818252041c0408363139208740078c0903120412040c36121a2112203bc2350e060d9c13681a305b21122029c36d06960d2415c83fb1d06103467586030bca02742608381025225f458680e11e02055405a40458062180c06280450097387c0b2404581c60db4018804500760364077847706920f2c74184470d1204ec2f284c10696081405a404587f63d7a01dc375022500d63ad800916521da410d876a8053026c13e900680472f7434080ab062e192c382802310660a5c594847701361aa430280c4804b2c4405540238e0a0c5c34080ab0b7a208c5ee87b71066032c38283170d0202ac5ee82970c961d6c0048b2908ee026c18d86a90146031420586091a1601a410a872d1fc20d3200ec75b00121c1401280cb003a192c18b86810d0a2f7405585bd1a1601a441980b308ed007642d906d003a00a458487b50812072c09880a3106607a4620825107160c247958db10076008a014d18f03ca028c18d8476803b2cac00e81810155009601286110c0a02ac06285bb16561d6c0048029006a18440558605018a16ec3d787b520da051c382883308ee009c18d80a3071602ec86d4035828e04a48c780350146327403440258052216c382864b062e1a045ee89b3052e0c3c37980ab0b7a1d6c0048b290902181406280250d5211dc4118329064e056c2338294805300a430f80ca8053216c382802915d606dc0948615015607340228853016220242d3849f0451011630a80ab039a0c5c13c85bd072a0e840778c8d014500a630a80ab0f6a1a148c781e50c12028c23b90fb01890096062809d086e2414077402389ae02f2002c26d04de1d3c0274001810200a40f8811f03fa07fc022831101460014029836d004a012c3a7802320a6010440a885d0b1a16ac068800108ee0fcc36c81ab00ed009606580d5010200a40f880c501de009400184e501d217c2012c0290049035606a80ef01460c6440e8b2b049e0412014c1ff008a0db40fe805305da073406a88890052034405180d7050903a61a9873c81af219c183842b05420ea206ac08101aa034441781050e0a03bc05183190835035604081ff008a1fbc07780a300a6043c22680ff08ee035406b811f0ca2031435485c316523e1413d8d531aea104c15687951d2d035e022805303fa07fc1b682ed078e222206ac0a301de0c6420d808180a61824012808081a71f848494025823e20bc06880250145020606980a301aa11dc0008045000a014c0fe81ff01a2035c0e680810052222206bc04503fe034442e847703fa0c44002805306da03a4242847d038a035a074c11f008a07fc0688105000600340778b290796059421687050d32104422381410059035e42e845f218a112c429855d05e9035613f804503fe003408280a3000a0354034848b04e2047a06ac705065d034e30680528183354c048c0010181009641b8024808b02440b680d3020a024406880eb00a607f40228013015632f4330861f023d034e04880d103fa011400280d301aa1d245cb80ab0cae093a06ac09102d9034e04880d1014632d401f409180a6011405180ef0c320c644178055830a0592022c045019603bc02981ff01220f2c57583f508ee015407580cb0c1203142728ca3026502c637d86930c12320406240558a7e03ac3e58b29023e166c22391a300aa0592048c0eb0f96032c022800500a607f40ff8081023e166c3f9882f0011020e6c480c480ab050409e814308e212443e78d4d0ad21c1c26f8732808b03ac3e58091008a034406580eb01463bb406880a3000211dc02a806b0fe5015606880a3000211dc02985910b2e02c402a865701050156594805511f61b2c06880ef01460c640fe823f03fe113441b8119020a002474a8b730a522064161876c81630fac0358842815f03ac65e81048123028c0688cb508ee2104035c8370011011606880cb01d6028c02981ff03fa047c2cd806b018a011436d86610c0602aa022c11f01a235d408f80d101d62ca4087844d008a1b3435288410f221e4c268404581a203ac2268eed01d6032c08f859b1652043c11f80450da501ae075913d019501162ca8471092219842688885119e23a4035804505fa311c6bb408190be44cc429830b17b9010601181f6804b11dc78d824e800b001403480250eee2522012c36d03fa014c002802503fe0c4404081cf0c2a0db40ff81fd00a6001401283110102073c30181f1018a0db40ff81fd00a6001401280ef01460c641888081023e032c03484a7095e015c0688b290eee01040d581c912fe1e9c0828e050fd2208c24885c7084e1c62020c1ff00a60014034802503fa015c051836d0622020406580d1023e03bc18c81f10122031425384af16521ddc087844d108635ac3f883e907d6010407980f1092211143d384d10ad204144bb81d10a0502463bb84ff18f61b640d580410f4e381419740578622) (ReplayFast.packedGroup 6 0x2ac2dd882f00120414011806900961bf4419847702ca000406280ab0b7600441c98069004a0c6c03f80a2809701a400080c50dfa012c0b240339066009a011c11f17fe008a000c01100aa0c4401980010f5e1d0c4178fad00de00ac30680ba8057004442e87af005501be008885d0e8620bc3d780a50a0100ce008885d080a0e7c1ae8b53127a0664584834910a60d1c1078bdd00e9000605986030022015405880b310ba20bc0018001072600340348e05062210a4037802f090a2f0c0bc87b7161205d41b0803321fe0012037c0110812213c25c8cf50bc9000604e80a3106611dc18d800101de3e7c03740b3905e02d400880550c1a02ca05ac0b502c902ee00883110e9e21745ca8aeb03ee296442991b905ce40aa05ac0b1014602ac08f8e37013902ce7028069019602ac0068be481630154417801c814b0044188885d034e29647d682e70b5a2bac4d08996803b004400e8104810f071c21f848280df00040b2883300222ca4051800d020a381404e806f08ed015602a8087014a20bc08280b1105e004402a91530012029408f80eb047e11340558c15019603ec04e8135016902960088055080a17f467b882f00d20024302809b804202aa02ac0a300aa20bc4198165020a11dc18d85fd0405015641780a300aa026c41781050012047c075808b0149026e0758069105e454c082811f016602ac82380cb0012028c306809d106611dc18d8cd90b8216fc04d87b2816b01a4082800901d62ca41128c1b23c20b0c14c84b30dda2062059c82f020a02c62ff8069023e03ac72f80ca814b318406540a1906604fa04dc0c30cc63b5c37685db113207d4351871523fa079a04ccfdf130d022e417801281030204043c011080a33da041c51708ce101c3e340818022217c202808f071608544da81cb022101fe008840510464a141a3864b03de380c8c7402981160042010cd0b01950046417801100420594055811f0d32000c0148280808b31dc04e4023823e2ca406281f101ee3a4476580a51b9238f4803876909ce07842174011905e04140088023001200840558045106611dc001816500521aa406286050196342c03487af00fd00a62de81050e0a00245948029104619641938329006901461b88566802300840088051022603ac022882f0102028c02ac28106360152040c0090f96046c0274045905e008408280450381010e1ce804280a320bc0108833022603ac0348e0508ee014405182c902c901460108011022638140349153015603ac082800909fa1b2c19688831a92300438c8b050fe60be42b581d711850046417801080870d3c3fb402d84260212008c105008620cc01680eb0f8a00840898477001231c409480770022070410e831b0c120144051407783d20702021c0eb0106032a016c021001202ac0ce8d9b00d1008641780210146044c0048105106611dc18d80030e0a32143b488230c720592010c82f005a0084325868106ee33ac2058103023e044c890809c8043010c30a80430c22044c0168043004201dc0408069019617f41dc80c481033a0c1fd87b9099a17e42f240778102381403480eb001204146a480768103454c075800920ae013e6388128804302740218009020a00b4089802110b620cc0b28477083a013c1e58e830816103442685ad0c220d142fe80cb1c0a031470f8d6b09c2137415a84510ed60bac65f404f90b6092c04387b716121ed406d82db069a44a42974043805a010c0668603018a186406583b900d1010e0108113023e027402183fb009d010e02180eb001200b4089810d22a6021c0348e0518e201de0948cbb235d013e23b83cb1ca1010e02184fd0fde047c089809d03722ca4010883308ee059409a841d0bfe03142e187d10a92347436c8e510876115a021c11f022602740dc802100860f2c1fd846108ed010e0218069005a032c08f8113013a06e4010804f016e01dc5e7812880ef02dc082838d23ae3f1c1b3404f801217941a684a303de1c72021c0cb023e044c04e81b9005a0084419892d08ee04a4021804f016e0492027c41d02ca24b409487af023e02740dc8009020a2ca40a685e519ca1c8c2628dcb0132055c001870508a6088c3b482a318120884233402d905e03bc050802c80972674022c83303d100b608f804500d203bc089802d018a2394025809c805b047c08280ef0226108c0228e0500122ca40108603013a06e44198165026a07a423b8f9f08a60f3c1e8802d0e2610ca025c619077501164178105008a03ac0258611019617f4041404b8226008408f8833021a11dc04383cb1d063944171809c808b03bc0898021106607a44b38c51044e04a2010c045022601dc1b6804b01c600844b681030572013c3df8366809f008406c8045020625b415c8ceb081a3a0c17f810f022601dc02580e306a20cb411f8205070a179446b84c11126026405a80f5030605540b24021822601141b6809d070204a491380211d06019c06d834880430db40228113013a0e04094922719d6013c04d8020809f0db40228113013a0e04094922719d601dc02580e3009e0d1c41780210c220204419885306ca0d9c0868333046e096412a85ab19350206031882f020a01a458480eb0f8610a2027c84d0bc20fec23b836d008a044c04e8381025201dc034804b0dfa489c6758117004217fc308811f03e2))) (q (q (ReplayFast.packedGroup 6 0x642824011908605ac38c80111606016425485cd03b2208a07cc2cd0159001e82b800681ef2ea400340f586ba001a079cadb000d03c6128800681d303e400340e79272001a071c8f3000d03867f6800681bf0b4400340dda1b2001a06dc103000d03663e4800680fb01f400340d781f6001a02cc05904cd0356916800681a301643d840cda04a001a063c28f000d030e5af80068183348400340bd9b62001a05dcb43000d02d61c58006816701641c440b18692001a056c059018d029e1f78006814b084c00340a3873e001a050c38d000d01fe00387490335012603f86b115f6012203fc6fd0bd613a4273804990461c5c3b48329064e012202ec00701b20d2c10a805d000e01fc1a484030141001614e80048117001c788826280ff001c2f28723162901e632e80788047197432d844500fe008a040cb6d000d01e61ee884680c7001c10980a72459014e08d800680a30214045402d800e0e2c6d8802d11e5003e0298081001d00b626687ab0c22001c6e5802d0e59013600384cd070e17945cb90430a32014403c4037800e09441c582d10e8200dc02680a300c6100c57881eb097e04bc276851a8147001c1688037009a1d041288867173223cc1e080ad09920c2428d84930d81002e04a800a81432d3c0034095800e219c1c5806303960c840f582a1025d002e00382d1006e0134127874104a2219c5cc88f3015a0f0418384c90612002c2b385830fd9014e0038251071636c41808b9911e61334821856700a6179201bc00707161d0401b400f800e0e2c6d88b9911e613341c38cd302e1003600382d107160944304828f07c22f444c3810700aa1e8400787e50e4643f40c4800c8123001c168833d0716182412883e117a20a3c4c3821502fe3cac47989d906e20902030c0070716018420191f120ae0c52047c08300a9017e00382d1071636c44798b9900ca1334821898700aa14d40c4805f025e110a045c007071636c47ee88f3130e0f7c1b885f71c0d020e06e80068103001c1688603071636c45cc81de80ff0ca428b40778aa2229203ac69302dd01be003825110ce0e2c043877708b61f9440b4059865a001a011c65b0cba11143cc91aa803b093c15f40158faa1c1474a8c13050615a2003c01d0146001c089883700de00ba003c0590046001c062801502fa02ac051861f00ed005602c8007002a008a003c0a3003a016403a80ab000e01de04e80c3032200ba003c007040620dc08240758bfa008a007c7a1001d01be0048ae480cf31ec127405d86f60e1c0334059805e0244051405780da06bc21a86d680030004108405580020e62025c00103c5010600081da806b00040b640338002037a017c00101a1008e000811f014603440118009018100a66048f530ed5008e41b801d80020c7a00cc79706ad00463cb8843054e1c62007c8670fca204440985a7001b0c24007400786360c6423b805d01dd000600c8011000e217c0008029001a20bc0828833010201da000c011000e00640b28833105e000401186110d02185400e8177132e03ac2fe8b65165204a4051810508ee032c04e80c502ae170c769837f06362674385870d1c82387c35580e7056a020a012c2931c3d0076003801900461854340800100b100660038001003220bc0948105001a03ac00e80250057438c077402580221014340918f217200042fe808f07160aec012401d905e05940828833015611dc2de801d1c5203ba00ec00700320034008885f000241641c589d50396073400e40259b8a1efc17b401da3323f7c92e83de803320bc0068069014603ac082800118d204a2006c82f003a001e4178105000e03bc00082a8800f0044003800d02ca41641c580b7003202ac62e811e80330044202885d217236c44ae400d800e00640b2800d018a008c5be817c801b0044003883308ee028c0008129105e041400681650046000c301809d06fe1c1401285cb1bc5009638282d30ed60a0c01a402382ca028c4198477063620bc0c24019814601a40038011105e00340008c9d0251001e075811f105e454c004810502ca1a6463080cb003220cc003847704fa1fcc2cc85ff0156193438280948033047c011882f020a03ac004816518c2032c0128011011e083482c80b7071603142e1802b1b6201e44798833066e0062015c0c50b86047c62d80aa804b01a40088023011e07bc41780091c0a1c62011c0a10003008c000806f005e004401180010f5e1d0c7d6882f062200ac01280ba805f004401180010f5e1d0c7d6885d062216041c9812f08fa2f8457540258022217402b8040800320bc7028025005e000406280ab0b7600ca017c025015620bc702806900220e4c00080c50b76008c4178105062221743ea8ccd01961d3c5ca8aeb1786121421b812f104611dc2c0831b161224f40514025905e3814419802f03d20092017c011004620cc23b882f1c0a0e4c00e802f01460c6c012402f80220c4442e8405217201f43da802e804b0004062899d02c9008e00080c5009602ac2dd882f020a008c3828032804700440118115014620bc082804b0e0a0594419847706360092025c02300020314417808b020a032c6c480ea804720bc01185cf000203140b280c9020a002407580691652047c6b18c09044a328c60d83f723c20774165829909ce052a011c0eb0f9601a437e8001018a) (ReplayFast.packedGroup 6 0xbc001801b0016008415f861100f50086001802f0012006c00587cb006a11340168053015604a432b8605018a1aa45fe88450f261e4475a8016803b02ec154401b811a00bc004800b0c22093c08287050156181406285bb0f9649cc23b401980060074017400b800600240178b290f9600d4226811f00161a643288d530eee1dec3c98791010204a44228eb5002e02ac30c85ff013a03142e18b27110e2e7c374863b1dc2258a00bcb290b7a18c40ae80d10f320edc78f400b823e002c1278003005e0afc014400f81de11dc0f48d268017000c00580ef006a186404e85ff018a07c407685ed104202fc09480830025002e0018033006a0184071800b000600bc08f80ab0cc2093c057400b8006002401a84c90f961864029804d0bfe0e1c04e81290eee1eac06285e50fea041405b82f107ee30241108245002d002600180ea800b07c4022811e800700bc00580050156000c0048bfc801b029c05a80c301d20262002c02f0016000c0048d53007a047a001c837005e002c00180ab0cae012c01780030016001400680c5001e00240c28d5303d2047c01b817c801f00140058003001a003c085400d805e002c00180ab0b7a001400c810500121c146a9811f001a009a00cc00501be04a4005800308ee00640178b290eb602ac32b870f0fde047c34c8d53001e010415580cb07ba395c4524019801a03bc0f481be801f00bc05586570e822fbc249400388ee0014001801902261074008800f018a044c00280f7004204a200cc02f0016006400d80c50012354c064811e8007002c00280030f42334c065829f0006006c089800501ee04a423b80218bfa00bc08f8603092e027200dc0050f42334c005810b003311dc005800500be180c07780250139002e046847700160064089400f805e2ca41e9870f0fde1d6c3d08cd301962eac40f8b6720163cc41df815f00ed002e00d80c5001e02ac2dd824f020a0024014811f0212006c06280ab0b76001404a800b01e2038c065830700ea2fca007c00501be04a423b800f01de07a4216822706aa0db41bc805d0139006e0468021011a006c00280df0252093c08280090052047c0488228805300bc61580aa8037180c00d809c804b001406f924b0251006e002800f011a001406f812901de0de411389dd08ed00160178b29004a006c1d98005022601a437e8837020a002400181f3011223340144039805e2ca4334866b08e10096046801b800a006c010802f0156008e0898f3908ed006e594802f00360014089847700221d6c1e980690dfa009401c80c50d5226748058b67064e1e5c30880230a42032a01cc5fd0035009600280218226006423b401b800a044c0178477023e0b1400cc24f002300bc004900a800b01a40088005003600840948019106e04140128229014e02d406180b1019e2e2a012c12901d208a2010c0a710ce20dc0db80f50012027421b80ef007a02ac04d8605104a031200dc005002211dc00c80ab003604a401080c50d523204065861f018a1aa403480ab0b7a02741f280250bd613a467f8e1f1d6a0a4a012c0c50d5201a41f286fd0fbe1f840c38327004900860088019000a00bc03480ab0b7a195c30280b880372ca40178011003202ac2de865708ee0014433806901460c4401080c50d52320401c80cb00de021c00d87e507ca061419483270ad2062c423807907b61242010c0ab004200e62de8138804300bc18880ab00d201bc30280208033004401e8005805e0044034811f0ca2012441b8011000a00bc05585bd08ee047c32880690dfa211441183b704a5001623b80110fde0014094801901de07a409c91c70b8601c404e4019805e04a408f8019013a01cc06d4019805e2ca403484770d32194437e80391aa621143cb879507960f7406e849119fe3ad439981ef0da2144459c8d07003100e6594802f08ee1a6432880690fbe1f8401c87970032039459e40399aa600ba00cc02f165201a43cb87951bfe015c02c4005805e2ca423b80690022047c3288049089a08fc00280ef03d204e421685cb0b92354c2868dff0126006422288d90a2e08b46dc835b0166045c7bd400588ee1fbc002807d0a7e00e2024c02f17e2041201cc02f1652047c34c865100d21bf406285c31d96208c6b4803917e60c9c273851711fa167c8aa400580fa1e9403280a30622180c5ef808b0fc614c43ba8097000900460468b2908ee02b4055801100d21bf412781050012000c06380c50b760122063c0690156181484380ca815b00442fe80c500d21844065824f07710046046802f1652047c03486fd08ee031c07781e9002202ac05684fd01ae04a411383d51046324c39c85bf019a1f7c47740ad805e2ca4055866100d21bf406581cf1a162cec2868c6f242e034c3cb85c107ba11c424885051142176c44c80ac81af047c05580d701c20272066c02f00d2143406640e1805e2ca433080690dfa034c1da8823019a226434181930a0503360178b2900d2262404984448023031c0f480ef08ee01a40088129044e471c04e8603018a04e468f85e916e100460178b29018e07a40778477023e1134034823f0022031458e81390b8e14340498dff088a125428b88df045a277468f80ed016500460178b29047e173c03486fd0bce093c00480111081031e0178069016a093c066810481330384063809880b3)) (q (ReplayFast.packedGroup 5 0x2c002800f906e054a002c777001a039c040800516520024065809d000f0004077800b02261f341244005801a1ddc052872d09460204065800b0002039c018809d023e0024017800b022606e42cd87910f260004077850b19b606c44bb82f30cce007a000c003005e003400082bf000a04a45b18006800b00bc001800900020afc3e5800b18e2044a000c837005e002c0898001015611dc007900a800300bc00480010196001423b8837020a345c08f82a501190016017800d0016044c1e9841d0022001430a809d002a04a405080c100c50056004880502250016004802f0016044c00880010196047c2cd806680030024006800b02261f2c0008053009d0006001802f0012001405580010d961f2c27e800d00160afc3c98053025220dc0178b290012044c17d847700960f4c20e866b007222e4021845108aa01b40de400f800600bc15f824f106e008a002c61100030014017811f001602ac000806b1855001600487cb001a002c089805302520bec3fa8009005e186404e8129023e044c2ff8005107e2602006c0030069002e001802f006a005400680ef00160afc082801d001200bc38287cb03d22cac42086330ed1002e0018009001a03bc00a800b01961f2c01a80170252089c00790090189003e00180350016032c00a800d002e04a400d80ab106e003a00dc02f001217f4611811e802f00240178b2901de1f2c05d808308ee02ac32b805b199e211408f80c507b6353430481d4801b002400580cb0f96005c0828231005e000c01a8015002e0afc6a9811f003601542fe800c803700bc05d80d5016e023c0c880aa802f000c00a800b006a005c042801b000600bc05586570b7a0214808401b816a02f406c4017805e020c003850f0155005600487cb049e041438280170252005464980ee802b093c00580cb0152000c0178009165200d400580170196093c0828d17023e0afc1fb87050f96014400680ab08ee49cc2e0898910fa3e64778882109aa00542484017800600240178b290016032c1278105057e0fdc38287cb006a02ec23b8c5f0b2e0a1c3b485291a9e3bc4491400f800600240178b2901de089c00580cb0f9611dc0078379013a182410f811f05e219840238c908017000c01a801b004203bc00581050552000c01782bf002601ea005c003005e002401080ef0036002c3e58035089a1844055865700fe04a401280c50d522ff464988450f261e443848016804b00bc00d800b0c2202ac5fe802f0006002c2f3803500fe04a400d86110156195c2de802109fa20dc004802f16521e443c980ef044e1f2c23b81e9108a208c1ee870708e21cec47884ea8043) (ReplayFast.packedGroup 3 0x3000e00540048b29005e00343bb80a50e5a128c3c887930ef6003c065800501560004077800b02261f2c6a6901d088a124426a86831142006432b880301f21762007c00f0007000c01782bf000a02ac00581130022210404f8476801f004c000800b001d0056004800101de04a4113800b0076044c3e58cad18a1004e00680810eee001e017800b0226402c01f4005801200bc0018005020a003400381290026032c68b811f168e1394124400780120414000802a800b0004005800f00122ca4002800d01ce027400a8017000e032a00bc0cb023e32ac00440158e92132c07940058002)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1.H4 := by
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
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z263 := (m.upC 5 0 [21, 37] (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z271 := (m.upC 5 1 [7, 13] (by decide))
  have Z272 := (m.upC 5 1 [7, 21] (by decide))
  have Z273 := (m.upC 5 1 [7, 37] (by decide))
  have Z275 := (m.upC 5 1 [1, 21] (by decide))
  have Z276 := (m.upC 5 1 [1, 37] (by decide))
  have Z277 := (m.upC 5 1 [13, 21] (by decide))
  have Z278 := (m.upC 5 1 [13, 37] (by decide))
  have Z279 := (m.upC 5 1 [21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [4, 7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.pinC 6 0 (by decide))
  have Z282 := (m.pinC 6 1 (by decide))
  have Z293 := (m.upC 6 0 [2, 22] (by decide))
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
  have Z376 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z377 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z382 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z383 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z385 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z386 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z425 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z442 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z446 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z450 := (m.upC 9 1 [8, 11, 25] (by decide))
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
  have Z474 := (m.sepC 10 (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z487 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z500 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z510 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z512 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z529 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z530 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z533 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z535 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z538 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z549 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z562 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z568 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z572 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z592 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z609 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z610 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z613 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z616 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z630 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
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
  have Z697 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z700 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z701 := (m.upC 14 0 [12, 6, 46] (by decide))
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
  have Z745 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z763 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z768 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z769 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z775 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z781 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z784 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z800 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z809 := (m.upC 16 0 [20, 24, 0] (by decide))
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
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z909 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z911 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z925 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z926 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z929 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z935 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z954 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z956 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z957 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z963 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z983 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z989 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z995 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1006 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1017 := (m.upC 20 0 [22, 16, 52] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1032 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1035 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1041 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1051 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1053 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1054 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1056 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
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
  have Z1127 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1129 := (m.upC 22 0 [18, 6, 54] (by decide))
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
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1191 := (m.upC 23 1 [22, 21, 31] (by decide))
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
  have Z1272 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1280 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1281 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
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
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1356 := (m.upC 26 1 [27, 18, 10] (by decide))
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
  have Z1380 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1381 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1383 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1386 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1387 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1389 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1392 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1398 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1399 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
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
  have Z1428 := (m.sepC 28 (by decide))
  have Z1433 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1436 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1445 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1458 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1475 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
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
  have Z1534 := (m.sepC 30 (by decide))
  have Z1535 := (m.upC 30 0 [31, 28, 26] (by decide))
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
  have Z1561 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1562 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1563 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1565 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1566 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1571 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1572 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1582 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1583 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1604 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1615 := (m.upC 31 1 [30, 29, 23] (by decide))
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
  have Z1773 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1774 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1783 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1821 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1822 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1842 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1863 := (m.upC 36 0 [38, 32, 44] (by decide))
  have Z1864 := (m.upC 36 0 [38, 32, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1879 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1883 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1884 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1889 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1890 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1920 := (m.upC 37 0 [39, 45, 5] (by decide))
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
  have Z1947 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1952 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1976 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1978 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1993 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z1994 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2003 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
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
  have Z2081 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2305 := (m.upC 44 1 [45, 46, 60] (by decide))
  have Z2318 := (m.upC 44 1 [46, 60, 12] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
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
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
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
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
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
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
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
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2617 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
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
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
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
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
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
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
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
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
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
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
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
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3623 := (m.bitC 32 1 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 1 0 2 1 (by decide))
  have Z3897 := (m.pairC 1 1 2 0 (by decide))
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
  have Z3913 := (m.pairC 1 0 31 0 (by decide))
  have Z3914 := (m.pairC 1 1 31 0 (by decide))
  have Z3915 := (m.pairC 1 0 35 0 (by decide))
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
  have Z3929 := (m.pairC 1 0 52 0 (by decide))
  have Z3930 := (m.pairC 1 1 52 0 (by decide))
  have Z3931 := (m.pairC 1 0 55 0 (by decide))
  have Z3932 := (m.pairC 1 1 55 0 (by decide))
  have Z3933 := (m.pairC 1 0 59 0 (by decide))
  have Z3934 := (m.pairC 1 1 59 0 (by decide))
  have Z3935 := (m.pairC 1 0 61 0 (by decide))
  have Z3936 := (m.pairC 1 1 61 0 (by decide))
  have Z3939 := (m.pairC 2 0 7 0 (by decide))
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
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4019 := (m.pairC 11 0 31 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4024 := (m.pairC 11 0 47 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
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
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4048 := (m.pairC 25 0 26 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4050 := (m.pairC 25 0 31 0 (by decide))
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4053 := (m.pairC 25 0 42 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4055 := (m.pairC 25 0 47 0 (by decide))
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4064 := (m.pairC 26 0 31 0 (by decide))
  have Z4065 := (m.pairC 26 0 35 0 (by decide))
  have Z4066 := (m.pairC 26 0 41 0 (by decide))
  have Z4067 := (m.pairC 26 0 42 0 (by decide))
  have Z4068 := (m.pairC 26 0 44 0 (by decide))
  have Z4069 := (m.pairC 26 0 47 0 (by decide))
  have Z4070 := (m.pairC 26 0 49 0 (by decide))
  have Z4072 := (m.pairC 26 0 52 0 (by decide))
  have Z4073 := (m.pairC 26 0 55 0 (by decide))
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4077 := (m.pairC 28 0 31 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4090 := (m.pairC 31 0 35 0 (by decide))
  have Z4091 := (m.pairC 31 0 41 0 (by decide))
  have Z4092 := (m.pairC 31 0 42 0 (by decide))
  have Z4093 := (m.pairC 31 0 44 0 (by decide))
  have Z4094 := (m.pairC 31 0 47 0 (by decide))
  have Z4095 := (m.pairC 31 0 49 0 (by decide))
  have Z4097 := (m.pairC 31 0 52 0 (by decide))
  have Z4098 := (m.pairC 31 0 55 0 (by decide))
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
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
  intro h44 h51 h52 h58 h59 h61 h63 h64 h108 h115 h122 h125 h191
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := posOk (f:=f) (i:=51) ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mpr h51)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
  have u191 := posOk (f:=f) (i:=191) ((endpointIff z 62 (by decide)).mpr h191)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u125 (R u121 Z2935 121) 125)
  have u113 := (R u125 (R u121 Z2939 121) 125)
  have u105 := (R u125 (R u121 Z2940 121) 125)
  have u89 := (R u125 (R u121 Z2941 121) 125)
  have u127 := (R u63 Z3211 63)
  have u205 := (R u191 Z3880 191)
  have u206 := (R u205 Z3881 205)
  have u208 := (R u191 Z3882 191)
  have u210 := (R u191 Z3883 191)
  have u212 := (R u191 Z3884 191)
  have u214 := (R u191 Z3885 191)
  have u5 := Z3893
  have u69 := Z3894
  have u207 := (R u208 Z3331 208)
  have u209 := (R u210 Z3333 210)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u137 := (R Z3403 u207 207)
  have u140 := (R Z3432 u206 206)
  have u143 := (R Z3465 u213 213)
  have u145 := (R Z3479 u207 207)
  have u148 := (R Z3508 u206 206)
  have u150 := (R Z3527 u206 206)
  have u151 := (R Z3540 u211 211)
  have u154 := (R Z3563 u206 206)
  have u155 := (R Z3575 u209 209)
  have u157 := (R Z3591 u207 207)
  have u160 := (R Z3614 u206 206)
  have u161 := (R Z3623 u207 207)
  have u164 := (R Z3652 u206 206)
  have u167 := (R Z3684 u211 211)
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
  have u60 := (R (R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64) u188 188)
  have good : Claims4 f s2466228 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),Z2889,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z868,Z4027,Z868,Z868⟩,Z1518,(R u108 Z2252 108)⟩,⟨⟨(R u71 Z312 71),Z3327,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨Z1019,Z4102,Z1019,Z1019⟩,Z1637,Z2367⟩,⟨⟨Z510,Z3696,Z510,Z510⟩,Z1187,(R (R (R Z1820 u44 44) u52 52) u164 164),(R u57 Z2496 57)⟩,⟨⟨Z682,Z3954,Z682,Z682⟩,Z1392,(R u71 Z1994 71),Z2758⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),(R u57 Z2928 57),(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨(R u51 Z902 51),(R Z4045 u60 60),(R u51 Z902 51),(R u51 Z902 51)⟩,Z1540,(R u108 Z2268 108)⟩,⟨⟨(R u1 Z377 1),Z3415,(R u1 Z377 1),(R u1 Z377 1)⟩,⟨(R u6 Z1069 6),Z4121,(R u6 Z1069 6),(R u6 Z1069 6)⟩,(R (R Z1687 u105 105) u113 113),Z2389⟩,⟨⟨(R (R Z551 u44 44) u140 140),Z3902,(R (R Z551 u44 44) u140 140),(R (R Z551 u44 44) u140 140)⟩,(R u57 Z1229 57),Z1863,Z2580⟩,⟨⟨(R u71 Z727 71),Z3972,(R u71 Z727 71),(R u71 Z727 71)⟩,Z1413,Z2038,Z2780⟩⟩,⟨⟨⟨Z141,(R (R (R (R Z3179 u58 58) u61 61) u64 64) u190 190),Z141,Z141⟩,⟨Z952,Z4064,Z952,Z952⟩,Z1571,(R (R Z2301 u61 61) u173 173)⟩,⟨⟨Z434,Z3495,Z434,Z434⟩,⟨Z1110,Z4143,Z1110,Z1110⟩,Z1724,Z2421⟩,⟨⟨Z596,Z3918,Z596,Z596⟩,(R (R Z1294 u58 58) u154 154),(R u6 Z1909 6),Z2685⟩,⟨⟨Z768,Z3990,Z768,Z768⟩,(R (R Z1452 u61 61) u157 157),(R u57 Z2074 57),Z2806⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3307,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z986,Z4082,Z986,Z986⟩,Z1617,Z2341⟩,⟨⟨Z471,Z3602,Z471,Z471⟩,(R u71 Z1152 71),Z1751,Z2464⟩,⟨⟨(R u6 Z644 6),Z3936,(R u6 Z644 6),(R u6 Z644 6)⟩,Z1365,(R u70 Z1949 70),Z2706⟩,⟨⟨(R u1 Z809 1),Z4008,(R u1 Z809 1),(R u1 Z809 1)⟩,Z1493,(R u108 Z2158 108),(R u63 (R u51 Z2824 51) 63)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z2901,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z876,Z4032,Z876,Z876⟩,Z1523,(R u108 Z2256 108)⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3372,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨Z1032,Z4106,Z1032,Z1032⟩,(R u1 Z1644 1),Z2372⟩,⟨⟨Z521,Z3749,Z521,Z521⟩,Z1198,(R (R (R Z1824 u44 44) u52 52) u164 164),(R u57 (R u51 Z2503 51) 57)⟩,⟨⟨(R u7 Z697 7),Z3958,(R u7 Z697 7),(R u7 Z697 7)⟩,(R Z1401 u60 60),(R u71 Z2004 71),Z2762⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),(R u108 Z3097 108),(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z909,Z4050,Z909,Z909⟩,Z1545,(R u108 Z2273 108)⟩,⟨⟨(R u1 Z385 1),Z3424,(R u1 Z385 1),(R u1 Z385 1)⟩,⟨(R u6 Z1076 6),Z4127,(R u6 Z1076 6),(R u6 Z1076 6)⟩,Z1698,(R u63 Z2394 63)⟩,⟨⟨(R u108 Z557 108),Z3906,(R u108 Z557 108),(R u108 Z557 108)⟩,(R u57 Z1235 57),(R Z1874 u5 5),(R (R Z2589 u113 113) u122 122)⟩,⟨⟨Z735,Z3976,Z735,Z735⟩,Z1417,Z2048,Z2784⟩⟩,⟨⟨⟨Z164,(R (R (R Z3184 u58 58) u64 64) u190 190),Z164,Z164⟩,⟨Z963,Z4068,Z963,Z963⟩,(R Z1584 u127 127),(R Z2324 u105 105)⟩,⟨⟨Z443,Z3521,Z443,Z443⟩,⟨(R u7 Z1120 7),Z4149,(R u7 Z1120 7),(R u7 Z1120 7)⟩,Z1731,(R Z2434 u127 127)⟩,⟨⟨Z609,Z3922,Z609,Z609⟩,(R (R Z1318 u89 89) u122 122),(R u6 Z1920 6),Z2689⟩,⟨⟨Z777,Z3994,Z777,Z777⟩,(R Z1475 u89 89),(R u57 Z2081 57),Z2810⟩⟩,⟨⟨⟨(R u7 Z293 7),(R Z3311 u127 127),(R u7 Z293 7),(R u7 Z293 7)⟩,⟨Z992,(R Z4087 u60 60),Z992,Z992⟩,Z1621,Z2346⟩,⟨⟨Z480,Z3635,Z480,Z480⟩,Z1158,(R u51 Z1763 51),(R u108 Z2468 108)⟩,⟨⟨(R u6 Z651 6),Z3942,(R u6 Z651 6),(R u6 Z651 6)⟩,(R Z1373 u123 123),Z1958,(R (R Z2721 u61 61) u181 181)⟩,⟨⟨(R u65 Z824 65),Z4012,(R u65 Z824 65),(R u65 Z824 65)⟩,Z1499,Z2185,(R (R Z2854 u115 115) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z2906,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z884,Z4036,Z884,Z884⟩,Z1529,(R u108 Z2260 108)⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3378,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨(R Z1053 u69 69),Z4111,(R Z1053 u69 69),(R Z1053 u69 69)⟩,(R u1 Z1653 1),Z2381⟩,⟨⟨Z528,Z3823,Z528,Z528⟩,Z1207,(R u108 Z1836 108),Z2547⟩,⟨⟨(R u7 Z706 7),Z3962,(R u7 Z706 7),(R u7 Z706 7)⟩,Z1405,Z2017,Z2767⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R u125 (R u121 Z3137 121) 125),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z919,Z4054,Z919,Z919⟩,(R u63 Z1550 63),Z2280⟩,⟨⟨(R u65 Z399 65),Z3443,(R u65 Z399 65),(R u65 Z399 65)⟩,⟨(R u70 Z1089 70),Z4132,(R u70 Z1089 70),(R u70 Z1089 70)⟩,Z1707,(R u63 Z2399 63)⟩,⟨⟨(R u108 Z566 108),Z3910,(R u108 Z566 108),(R u108 Z566 108)⟩,Z1272,Z1881,(R u51 Z2610 51)⟩,⟨⟨Z749,Z3982,Z749,Z749⟩,Z1421,Z2059,Z2791⟩⟩,⟨⟨⟨Z190,Z3199,Z190,Z190⟩,⟨(R (R Z976 u52 52) u148 148),Z4073,(R (R Z976 u52 52) u148 148),(R (R Z976 u52 52) u148 148)⟩,(R (R Z1609 u64 64) u160 160),Z2332⟩,⟨⟨Z454,Z3547,Z454,Z454⟩,⟨(R u7 Z1129 7),(R Z4159 u60 60),(R u7 Z1129 7),(R u7 Z1129 7)⟩,Z1742,Z2450⟩,⟨⟨(R Z627 u69 69),Z3926,(R Z627 u69 69),(R Z627 u69 69)⟩,Z1322,(R u6 Z1925 6),Z2693⟩,⟨⟨Z787,Z3998,Z787,Z787⟩,Z1484,Z2124,(R u63 Z2814 63)⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),(R Z3315 u127 127),(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨Z1000,Z4092,Z1000,Z1000⟩,Z1626,Z2356⟩,⟨⟨Z490,Z3644,Z490,Z490⟩,Z1170,Z1777,(R u108 Z2473 108)⟩,⟨⟨(R u70 Z667 70),Z3946,(R u70 Z667 70),(R u70 Z667 70)⟩,Z1377,(R u7 Z1971 7),(R (R Z2726 u61 61) u181 181)⟩,⟨⟨Z847,Z4018,Z847,Z847⟩,Z1509,(R (R (R Z2195 u44 44) u59 59) u171 171),Z2875⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z2910,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z894,Z4040,Z894,Z894⟩,Z1534,(R u108 Z2264 108)⟩,⟨⟨Z368,Z3385,Z368,Z368⟩,⟨(R u6 Z1060 6),Z4116,(R u6 Z1060 6),(R u6 Z1060 6)⟩,(R Z1661 u161 161),(R u63 Z2385 63)⟩,⟨⟨Z535,Z3896,Z535,Z535⟩,(R u57 Z1220 57),(R u108 Z1842 108),(R (R (R Z2563 u52 52) u58 58) u178 178)⟩,⟨⟨(R u71 Z720 71),Z3966,(R u71 Z720 71),(R u71 Z720 71)⟩,Z1409,Z2025,Z2776⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R u125 (R u121 Z3150 121) 125),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z935,Z4059,Z935,Z935⟩,Z1562,Z2294⟩,⟨⟨Z424,Z3470,Z424,Z424⟩,⟨(R u70 Z1100 70),(R Z4137 u60 60),(R u70 Z1100 70),(R u70 Z1100 70)⟩,Z1718,Z2412⟩,⟨⟨Z574,Z3914,Z574,Z574⟩,Z1281,Z1889,(R (R (R (R u51 Z2618 51) u52 52) u59 59) u179 179)⟩,⟨⟨Z758,Z3986,Z758,Z758⟩,Z1436,Z2063,Z2796⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3303,(R u70 Z272 70),(R u70 Z272 70)⟩,⟨Z981,Z4078,Z981,Z981⟩,(R (R Z1613 u64 64) u160 160),Z2336⟩,⟨⟨Z463,Z3582,Z463,Z463⟩,⟨(R u71 Z1144 71),(R Z4165 u60 60),(R u71 Z1144 71),(R u71 Z1144 71)⟩,Z1746,(R (R (R Z2460 u44 44) u64 64) u176 176)⟩,⟨⟨(R u6 Z635 6),Z3932,(R u6 Z635 6),(R u6 Z635 6)⟩,(R (R Z1346 u59 59) u155 155),(R u70 Z1941 70),(R Z2698 u115 115)⟩,⟨⟨(R u1 Z800 1),Z4002,(R u1 Z800 1),(R u1 Z800 1)⟩,Z1488,(R (R Z2142 u58 58) u170 170),(R u51 Z2819 51)⟩⟩,⟨⟨⟨(R u71 Z308 71),Z3320,(R u71 Z308 71),(R u71 Z308 71)⟩,⟨Z1004,Z4097,Z1004,Z1004⟩,Z1630,Z2360⟩,⟨⟨Z503,Z3666,Z503,Z503⟩,Z1178,(R Z1797 u115 115),(R u108 Z2479 108)⟩,⟨⟨(R u70 Z674 70),Z3950,(R u70 Z674 70),(R u70 Z674 70)⟩,Z1383,(R Z1979 u167 167),Z2754⟩,⟨⟨Z858,Z4022,Z858,Z858⟩,Z1513,Z2214,(R (R (R Z2885 u52 52) u64 64) u184 184)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z2892,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z870,Z4028,Z870,Z870⟩,Z1519,(R u108 Z2253 108)⟩,⟨⟨(R u71 Z313 71),Z3351,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨Z1022,Z4103,Z1022,Z1022⟩,Z1638,Z2368⟩,⟨⟨Z512,Z3697,Z512,Z512⟩,Z1191,(R (R Z1821 u44 44) u164 164),(R u57 Z2497 57)⟩,⟨⟨Z686,Z3955,Z686,Z686⟩,(R Z1398 u60 60),(R u71 Z1997 71),Z2759⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),(R (R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61) u185 185),(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z903,Z4046,Z903,Z903⟩,(R u63 Z1541 63),(R u108 Z2269 108)⟩,⟨⟨(R u1 Z379 1),Z3417,(R u1 Z379 1),(R u1 Z379 1)⟩,⟨(R u6 Z1071 6),Z4123,(R u6 Z1071 6),(R u6 Z1071 6)⟩,Z1693,(R u63 Z2390 63)⟩,⟨⟨(R (R Z552 u44 44) u140 140),Z3903,(R (R Z552 u44 44) u140 140),(R (R Z552 u44 44) u140 140)⟩,(R u57 Z1231 57),Z1864,Z2583⟩,⟨⟨(R u71 Z729 71),(R Z3973 u60 60),(R u71 Z729 71),(R u71 Z729 71)⟩,Z1414,Z2039,Z2781⟩⟩,⟨⟨⟨Z161,(R (R (R (R Z3180 u58 58) u61 61) u64 64) u190 190),Z161,Z161⟩,⟨Z954,Z4065,Z954,Z954⟩,Z1572,(R (R Z2302 u61 61) u173 173)⟩,⟨⟨Z437,Z3496,Z437,Z437⟩,⟨(R u7 Z1113 7),(R Z4144 u60 60),(R u7 Z1113 7),(R u7 Z1113 7)⟩,Z1725,(R Z2429 u127 127)⟩,⟨⟨Z599,Z3919,Z599,Z599⟩,(R (R Z1295 u58 58) u154 154),(R u6 Z1912 6),Z2686⟩,⟨⟨Z769,Z3991,Z769,Z769⟩,(R (R Z1453 u61 61) u157 157),(R u57 Z2076 57),(R u51 Z2807 51)⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3308,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨Z988,Z4083,Z988,Z988⟩,Z1618,Z2342⟩,⟨⟨Z474,Z3603,Z474,Z474⟩,(R u71 Z1153 71),(R u51 Z1752 51),Z2465⟩,⟨⟨(R u6 Z647 6),Z3939,(R u6 Z647 6),(R u6 Z647 6)⟩,(R (R Z1370 u89 89) u123 123),(R u70 Z1950 70),Z2707⟩,⟨⟨(R u1 Z811 1),(R Z4009 u60 60),(R u1 Z811 1),(R u1 Z811 1)⟩,Z1494,Z2161,Z2835⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z2902,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z878,Z4033,Z878,Z878⟩,Z1525,(R u108 Z2257 108)⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3373,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨Z1035,Z4108,Z1035,Z1035⟩,(R u1 Z1647 1),Z2374⟩,⟨⟨Z522,Z3756,Z522,Z522⟩,Z1200,(R (R (R Z1825 u44 44) u52 52) u164 164),(R u57 Z2505 57)⟩,⟨⟨(R u7 Z700 7),Z3959,(R u7 Z700 7),(R u7 Z700 7)⟩,Z1402,Z2005,Z2764⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),(R u108 Z3098 108),(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨(R u51 Z911 51),Z4051,(R u51 Z911 51),(R u51 Z911 51)⟩,Z1546,(R u108 Z2274 108)⟩,⟨⟨(R u1 Z386 1),Z3425,(R u1 Z386 1),(R u1 Z386 1)⟩,⟨(R u6 Z1077 6),Z4128,(R u6 Z1077 6),(R u6 Z1077 6)⟩,Z1701,Z2395⟩,⟨⟨(R u108 Z560 108),Z3907,(R u108 Z560 108),(R u108 Z560 108)⟩,Z1237,(R Z1875 u5 5),(R (R Z2591 u113 113) u122 122)⟩,⟨⟨Z739,Z3979,Z739,Z739⟩,Z1418,Z2049,Z2785⟩⟩,⟨⟨⟨Z187,(R u125 Z3186 125),Z187,Z187⟩,⟨(R Z972 u148 148),Z4069,(R Z972 u148 148),(R Z972 u148 148)⟩,(R Z1586 u127 127),Z2329⟩,⟨⟨Z446,Z3522,Z446,Z446⟩,⟨(R u7 Z1122 7),(R Z4150 u60 60),(R u7 Z1122 7),(R u7 Z1122 7)⟩,Z1733,Z2435⟩,⟨⟨Z610,Z3923,Z610,Z610⟩,(R (R Z1319 u89 89) u122 122),(R u6 Z1921 6),Z2690⟩,⟨⟨Z781,Z3995,Z781,Z781⟩,Z1481,(R u57 Z2083 57),(R u63 (R u51 Z2811 51) 63)⟩⟩,⟨⟨⟨(R u7 Z295 7),(R Z3312 u127 127),(R u7 Z295 7),(R u7 Z295 7)⟩,⟨Z995,Z4088,Z995,Z995⟩,Z1622,Z2348⟩,⟨⟨Z481,Z3639,Z481,Z481⟩,Z1163,Z1768,Z2470⟩,⟨⟨(R u6 Z653 6),Z3943,(R u6 Z653 6),(R u6 Z653 6)⟩,(R (R Z1374 u89 89) u123 123),(R u7 Z1962 7),(R (R Z2722 u61 61) u181 181)⟩,⟨⟨(R u65 Z830 65),Z4015,(R u65 Z830 65),(R u65 Z830 65)⟩,Z1500,(R (R (R Z2191 u44 44) u59 59) u171 171),(R (R Z2857 u115 115) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z2907,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z886,Z4037,Z886,Z886⟩,Z1530,(R u108 Z2261 108)⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3380,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨(R Z1054 u69 69),Z4113,(R Z1054 u69 69),(R Z1054 u69 69)⟩,(R u1 Z1655 1),Z2382⟩,⟨⟨Z529,Z3854,Z529,Z529⟩,Z1210,Z1837,Z2548⟩,⟨⟨(R Z709 u143 143),Z3963,(R Z709 u143 143),(R Z709 u143 143)⟩,Z1406,Z2019,Z2768⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R u125 (R u121 Z3138 121) 125),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z925,Z4055,Z925,Z925⟩,(R u63 Z1552 63),Z2281⟩,⟨⟨(R u65 Z405 65),Z3445,(R u65 Z405 65),(R u65 Z405 65)⟩,⟨(R u70 Z1091 70),Z4133,(R u70 Z1091 70),(R u70 Z1091 70)⟩,Z1710,(R u63 Z2401 63)⟩,⟨⟨(R u108 Z568 108),Z3911,(R u108 Z568 108),(R u108 Z568 108)⟩,Z1274,Z1883,(R (R (R (R u51 Z2615 51) u52 52) u59 59) u179 179)⟩,⟨⟨Z751,Z3983,Z751,Z751⟩,Z1428,Z2060,Z2792⟩⟩,⟨⟨⟨(R u6 Z263 6),(R Z3210 u122 122),(R u6 Z263 6),(R u6 Z263 6)⟩,⟨(R (R Z977 u52 52) u148 148),(R Z4074 u60 60),(R (R Z977 u52 52) u148 148),(R (R Z977 u52 52) u148 148)⟩,(R (R Z1610 u64 64) u160 160),Z2333⟩,⟨⟨Z457,Z3550,Z457,Z457⟩,⟨(R Z1132 u151 151),Z4160,(R Z1132 u151 151),(R Z1132 u151 151)⟩,Z1743,(R (R (R Z2456 u44 44) u64 64) u176 176)⟩,⟨⟨(R Z628 u69 69),Z3929,(R Z628 u69 69),(R Z628 u69 69)⟩,Z1330,(R u70 Z1935 70),(R Z2694 u115 115)⟩,⟨⟨Z792,Z3999,Z792,Z792⟩,Z1485,(R (R (R Z2138 u44 44) u58 58) u170 170),(R u63 Z2815 63)⟩⟩,⟨⟨⟨(R u71 Z301 71),Z3317,(R u71 Z301 71),(R u71 Z301 71)⟩,⟨Z1001,Z4093,Z1001,Z1001⟩,Z1627,Z2357⟩,⟨⟨Z493,Z3651,Z493,Z493⟩,Z1172,Z1783,(R u108 Z2474 108)⟩,⟨⟨(R u70 Z668 70),Z3947,(R u70 Z668 70),(R u70 Z668 70)⟩,Z1378,(R u7 Z1973 7),(R u125 Z2734 125)⟩,⟨⟨Z849,Z4019,Z849,Z849⟩,Z1510,(R (R Z2196 u59 59) u171 171),(R (R (R Z2880 u52 52) u64 64) u184 184)⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z2911,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z896,Z4041,Z896,Z896⟩,Z1535,(R u108 Z2265 108)⟩,⟨⟨(R u1 Z370 1),Z3386,(R u1 Z370 1),(R u1 Z370 1)⟩,⟨(R u6 Z1063 6),Z4118,(R u6 Z1063 6),(R u6 Z1063 6)⟩,(R u65 Z1670 65),Z2386⟩,⟨⟨Z538,Z3897,Z538,Z538⟩,(R u57 Z1223 57),Z1848,(R (R (R Z2565 u52 52) u58 58) u178 178)⟩,⟨⟨(R u71 Z721 71),Z3969,(R u71 Z721 71),(R u71 Z721 71)⟩,Z1410,Z2028,Z2777⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R u125 Z3155 125) u127 127),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R Z947 u115 115),(R Z4060 u60 60),(R Z947 u115 115),(R Z947 u115 115)⟩,Z1563,(R (R Z2297 u61 61) u173 173)⟩,⟨⟨Z425,Z3472,Z425,Z425⟩,⟨(R u70 Z1102 70),Z4138,(R u70 Z1102 70),(R u70 Z1102 70)⟩,Z1720,Z2413⟩,⟨⟨Z580,Z3915,Z580,Z580⟩,(R (R Z1291 u58 58) u154 154),Z1890,(R (R (R (R u51 Z2619 51) u52 52) u59 59) u179 179)⟩,⟨⟨Z760,Z3987,Z760,Z760⟩,Z1445,(R u57 Z2067 57),Z2797⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3304,(R u70 Z273 70),(R u70 Z273 70)⟩,⟨Z982,Z4079,Z982,Z982⟩,Z1614,Z2337⟩,⟨⟨Z466,Z3583,Z466,Z466⟩,(R u71 Z1146 71),Z1747,(R (R (R Z2461 u44 44) u64 64) u176 176)⟩,⟨⟨(R u6 Z638 6),(R Z3933 u60 60),(R u6 Z638 6),(R u6 Z638 6)⟩,(R (R Z1348 u59 59) u155 155),(R u70 Z1944 70),Z2700⟩,⟨⟨(R u1 Z802 1),Z4005,(R u1 Z802 1),(R u1 Z802 1)⟩,Z1490,(R (R (R Z2143 u44 44) u58 58) u170 170),(R u63 Z2820 63)⟩⟩,⟨⟨⟨(R u71 Z309 71),Z3321,(R u71 Z309 71),(R u71 Z309 71)⟩,⟨Z1006,Z4098,Z1006,Z1006⟩,Z1634,Z2361⟩,⟨⟨Z504,Z3670,Z504,Z504⟩,Z1181,(R Z1798 u115 115),Z2485⟩,⟨⟨(R u70 Z676 70),Z3951,(R u70 Z676 70),(R u70 Z676 70)⟩,Z1386,(R u71 Z1988 71),Z2755⟩,⟨⟨Z860,Z4023,Z860,Z860⟩,Z1514,(R (R Z2222 u105 105) u123 123),Z2886⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),Z2897,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z873,(R Z4029 u60 60),Z873,Z873⟩,Z1520,(R u108 Z2254 108)⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3352,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨(R Z1025 u5 5),Z4104,(R Z1025 u5 5),(R Z1025 u5 5)⟩,Z1639,Z2369⟩,⟨⟨Z516,Z3703,Z516,Z516⟩,Z1194,(R (R Z1822 u52 52) u164 164),(R u57 (R u51 Z2499 51) 57)⟩,⟨⟨(R u7 Z688 7),Z3956,(R u7 Z688 7),(R u7 Z688 7)⟩,(R Z1399 u60 60),(R u71 Z2000 71),Z2760⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),(R u108 Z3095 108),(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨(R u51 Z905 51),Z4048,(R u51 Z905 51),(R u51 Z905 51)⟩,(R u63 Z1543 63),(R u108 Z2270 108)⟩,⟨⟨(R u1 Z382 1),Z3420,(R u1 Z382 1),(R u1 Z382 1)⟩,⟨(R u6 Z1073 6),Z4124,(R u6 Z1073 6),(R u6 Z1073 6)⟩,Z1695,(R u63 Z2392 63)⟩,⟨⟨(R (R Z553 u44 44) u140 140),Z3904,(R (R Z553 u44 44) u140 140),(R (R Z553 u44 44) u140 140)⟩,(R u57 Z1232 57),Z1866,Z2586⟩,⟨⟨(R u71 Z730 71),(R Z3974 u60 60),(R u71 Z730 71),(R u71 Z730 71)⟩,Z1415,Z2040,Z2782⟩⟩,⟨⟨⟨Z162,(R (R (R (R Z3181 u58 58) u61 61) u64 64) u190 190),Z162,Z162⟩,⟨Z956,Z4066,Z956,Z956⟩,(R Z1582 u127 127),(R u125 Z2305 125)⟩,⟨⟨Z440,Z3501,Z440,Z440⟩,⟨(R u7 Z1116 7),Z4145,(R u7 Z1116 7),(R u7 Z1116 7)⟩,Z1727,(R Z2431 u127 127)⟩,⟨⟨(R Z601 u5 5),Z3920,(R Z601 u5 5),(R Z601 u5 5)⟩,Z1312,(R u6 Z1915 6),Z2687⟩,⟨⟨Z771,Z3992,Z771,Z771⟩,(R (R Z1454 u61 61) u157 157),(R u57 Z2078 57),(R u63 Z2808 63)⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3309,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨Z989,Z4085,Z989,Z989⟩,Z1619,Z2343⟩,⟨⟨Z477,Z3613,Z477,Z477⟩,(R u71 Z1155 71),(R u51 Z1754 51),(R u108 Z2466 108)⟩,⟨⟨(R u6 Z648 6),Z3940,(R u6 Z648 6),(R u6 Z648 6)⟩,(R (R Z1371 u89 89) u123 123),(R u70 Z1951 70),Z2710⟩,⟨⟨(R Z814 u145 145),(R Z4010 u60 60),(R Z814 u145 145),(R Z814 u145 145)⟩,Z1496,(R (R Z2168 u105 105) u122 122),Z2836⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z2903,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z880,Z4034,Z880,Z880⟩,Z1526,(R u108 Z2258 108)⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3375,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨Z1041,Z4109,Z1041,Z1041⟩,(R u1 Z1649 1),Z2377⟩,⟨⟨Z526,Z3816,Z526,Z526⟩,Z1202,Z1828,(R u57 Z2506 57)⟩,⟨⟨(R u7 Z701 7),Z3960,(R u7 Z701 7),(R u7 Z701 7)⟩,Z1403,Z2011,Z2765⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),(R (R Z3100 u122 122) u123 123),(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨(R u51 Z913 51),Z4052,(R u51 Z913 51),(R u51 Z913 51)⟩,(R u63 Z1547 63),(R u108 Z2275 108)⟩,⟨⟨(R Z391 u137 137),Z3427,(R Z391 u137 137),(R Z391 u137 137)⟩,⟨(R Z1079 u150 150),(R Z4129 u60 60),(R Z1079 u150 150),(R Z1079 u150 150)⟩,Z1704,(R u63 Z2396 63)⟩,⟨⟨(R u108 Z562 108),Z3908,(R u108 Z562 108),(R u108 Z562 108)⟩,Z1269,Z1879,(R (R Z2592 u113 113) u122 122)⟩,⟨⟨Z745,Z3980,Z745,Z745⟩,Z1419,Z2051,Z2786⟩⟩,⟨⟨⟨Z188,(R u125 Z3193 125),Z188,Z188⟩,⟨(R (R Z973 u52 52) u148 148),Z4070,(R (R Z973 u52 52) u148 148),(R (R Z973 u52 52) u148 148)⟩,Z1587,Z2330⟩,⟨⟨Z450,Z3524,Z450,Z450⟩,⟨(R u7 Z1124 7),Z4151,(R u7 Z1124 7),(R u7 Z1124 7)⟩,Z1736,Z2439⟩,⟨⟨Z613,Z3924,Z613,Z613⟩,(R (R Z1320 u89 89) u122 122),(R u6 Z1923 6),Z2691⟩,⟨⟨Z784,Z3996,Z784,Z784⟩,Z1482,Z2086,(R u51 Z2812 51)⟩⟩,⟨⟨⟨(R u7 Z296 7),(R Z3313 u127 127),(R u7 Z296 7),(R u7 Z296 7)⟩,⟨Z998,Z4090,Z998,Z998⟩,Z1624,Z2351⟩,⟨⟨Z484,Z3641,Z484,Z484⟩,Z1164,Z1773,Z2471⟩,⟨⟨(R u70 Z661 70),Z3944,(R u70 Z661 70),(R u70 Z661 70)⟩,Z1375,(R u7 Z1965 7),(R (R Z2724 u61 61) u181 181)⟩,⟨⟨(R (R Z840 u89 89) u113 113),Z4016,(R (R Z840 u89 89) u113 113),(R (R Z840 u89 89) u113 113)⟩,Z1502,(R (R (R Z2193 u44 44) u59 59) u171 171),(R (R Z2858 u115 115) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z2908,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z889,Z4038,Z889,Z889⟩,Z1531,(R u108 Z2262 108)⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3382,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨(R Z1056 u69 69),Z4114,(R Z1056 u69 69),(R Z1056 u69 69)⟩,(R u1 Z1656 1),Z2383⟩,⟨⟨Z530,Z3866,Z530,Z530⟩,Z1212,(R u108 Z1839 108),Z2560⟩,⟨⟨(R u71 Z714 71),Z3964,(R u71 Z714 71),(R u71 Z714 71)⟩,Z1407,Z2022,Z2770⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R u125 (R u121 Z3148 121) 125),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z926,Z4056,Z926,Z926⟩,(R u63 Z1553 63),Z2283⟩,⟨⟨(R (R Z417 u89 89) u105 105),Z3446,(R (R Z417 u89 89) u105 105),(R (R Z417 u89 89) u105 105)⟩,⟨(R u70 Z1095 70),Z4135,(R u70 Z1095 70),(R u70 Z1095 70)⟩,Z1715,Z2409⟩,⟨⟨(R u108 Z569 108),Z3912,(R u108 Z569 108),(R u108 Z569 108)⟩,Z1275,Z1884,(R (R (R (R u51 Z2616 51) u52 52) u59 59) u179 179)⟩,⟨⟨Z752,Z3984,Z752,Z752⟩,Z1433,Z2061,Z2793⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3301,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨Z978,Z4075,Z978,Z978⟩,(R (R Z1611 u64 64) u160 160),Z2334⟩,⟨⟨Z459,Z3553,Z459,Z459⟩,⟨(R u71 Z1139 71),(R Z4162 u60 60),(R u71 Z1139 71),(R u71 Z1139 71)⟩,Z1744,(R (R (R Z2458 u44 44) u64 64) u176 176)⟩,⟨⟨(R Z630 u69 69),Z3930,(R Z630 u69 69),(R Z630 u69 69)⟩,(R (R Z1344 u59 59) u155 155),(R u70 Z1938 70),(R Z2696 u115 115)⟩,⟨⟨(R u1 Z795 1),Z4000,(R u1 Z795 1),(R u1 Z795 1)⟩,Z1486,(R (R (R Z2140 u44 44) u58 58) u170 170),(R u63 (R u51 Z2817 51) 63)⟩⟩,⟨⟨⟨(R u71 Z302 71),Z3318,(R u71 Z302 71),(R u71 Z302 71)⟩,⟨Z1002,Z4094,Z1002,Z1002⟩,Z1628,Z2358⟩,⟨⟨Z495,Z3661,Z495,Z495⟩,Z1174,(R Z1795 u115 115),Z2476⟩,⟨⟨(R u70 Z670 70),Z3948,(R u70 Z670 70),(R u70 Z670 70)⟩,Z1380,(R u7 Z1976 7),(R Z2749 u113 113)⟩,⟨⟨Z854,Z4020,Z854,Z854⟩,Z1511,(R u108 Z2203 108),(R (R (R Z2881 u52 52) u64 64) u184 184)⟩⟩⟩,⟨⟨⟨⟨Z35,(R u57 Z2926 57),Z35,Z35⟩,⟨Z898,Z4043,Z898,Z898⟩,(R u63 Z1538 63),(R u108 Z2266 108)⟩,⟨⟨(R u1 Z373 1),Z3412,(R u1 Z373 1),(R u1 Z373 1)⟩,⟨(R u6 Z1065 6),Z4119,(R u6 Z1065 6),(R u6 Z1065 6)⟩,(R u65 Z1673 65),Z2387⟩,⟨⟨(R (R Z549 u44 44) u140 140),Z3900,(R (R Z549 u44 44) u140 140),(R (R Z549 u44 44) u140 140)⟩,(R u57 Z1225 57),Z1852,(R (R (R Z2567 u52 52) u58 58) u178 178)⟩,⟨⟨(R u71 Z723 71),Z3970,(R u71 Z723 71),(R u71 Z723 71)⟩,Z1411,Z2033,Z2778⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3158,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R Z950 u115 115),Z4061,(R Z950 u115 115),(R Z950 u115 115)⟩,Z1565,(R (R Z2299 u61 61) u173 173)⟩,⟨⟨Z431,Z3488,Z431,Z431⟩,⟨(R u70 Z1103 70),Z4140,(R u70 Z1103 70),(R u70 Z1103 70)⟩,Z1721,Z2415⟩,⟨⟨Z590,Z3916,Z590,Z590⟩,(R (R Z1292 u58 58) u154 154),(R Z1901 u69 69),(R (R (R u51 Z2620 51) u59 59) u179 179)⟩,⟨⟨Z761,Z3988,Z761,Z761⟩,(R (R Z1450 u61 61) u157 157),(R u57 Z2070 57),Z2803⟩⟩,⟨⟨⟨(R u70 Z275 70),Z3305,(R u70 Z275 70),(R u70 Z275 70)⟩,⟨Z983,Z4080,Z983,Z983⟩,Z1615,Z2339⟩,⟨⟨Z468,Z3585,Z468,Z468⟩,(R u71 Z1148 71),Z1748,(R u108 Z2462 108)⟩,⟨⟨(R u6 Z641 6),(R Z3934 u60 60),(R u6 Z641 6),(R u6 Z641 6)⟩,Z1354,(R u70 Z1946 70),Z2703⟩,⟨⟨(R u1 Z804 1),Z4006,(R u1 Z804 1),(R u1 Z804 1)⟩,Z1491,(R u108 Z2154 108),(R u63 Z2821 63)⟩⟩,⟨⟨⟨(R u71 Z310 71),Z3323,(R u71 Z310 71),(R u71 Z310 71)⟩,⟨Z1013,(R Z4099 u60 60),Z1013,Z1013⟩,Z1635,Z2362⟩,⟨⟨Z506,Z3689,Z506,Z506⟩,Z1184,Z1799,(R u57 (R u51 Z2490 51) 57)⟩,⟨⟨(R u70 Z677 70),Z3952,(R u70 Z677 70),(R u70 Z677 70)⟩,Z1387,(R u71 Z1991 71),Z2756⟩,⟨⟨Z863,Z4024,Z863,Z863⟩,Z1516,(R u108 Z2250 108),Z2887⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z2898,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z875,Z4030,Z875,Z875⟩,Z1522,(R u108 Z2255 108)⟩,⟨⟨Z315,Z3359,Z315,Z315⟩,⟨(R Z1027 u5 5),Z4105,(R Z1027 u5 5),(R Z1027 u5 5)⟩,Z1640,Z2371⟩,⟨⟨Z519,Z3746,Z519,Z519⟩,Z1196,(R (R (R Z1823 u44 44) u52 52) u164 164),(R u57 (R u51 Z2502 51) 57)⟩,⟨⟨(R u7 Z691 7),Z3957,(R u7 Z691 7),(R u7 Z691 7)⟩,(R Z1400 u60 60),(R u71 Z2003 71),Z2761⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3096,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨(R u51 Z907 51),Z4049,(R u51 Z907 51),(R u51 Z907 51)⟩,(R u63 Z1544 63),(R u108 Z2271 108)⟩,⟨⟨(R u1 Z383 1),Z3422,(R u1 Z383 1),(R u1 Z383 1)⟩,⟨(R u6 Z1074 6),Z4125,(R u6 Z1074 6),(R u6 Z1074 6)⟩,Z1696,Z2393⟩,⟨⟨Z556,Z3905,Z556,Z556⟩,(R u57 Z1234 57),Z1869,(R (R Z2588 u113 113) u122 122)⟩,⟨⟨(R u71 Z732 71),Z3975,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1416,Z2045,Z2783⟩⟩,⟨⟨⟨Z163,(R (R (R Z3183 u58 58) u61 61) u190 190),Z163,Z163⟩,⟨Z957,Z4067,Z957,Z957⟩,(R Z1583 u127 127),(R u125 Z2318 125)⟩,⟨⟨Z442,Z3517,Z442,Z442⟩,⟨(R u7 Z1118 7),Z4148,(R u7 Z1118 7),(R u7 Z1118 7)⟩,Z1730,(R Z2433 u127 127)⟩,⟨⟨(R Z602 u5 5),Z3921,(R Z602 u5 5),(R Z602 u5 5)⟩,(R (R Z1317 u89 89) u122 122),(R u6 Z1918 6),Z2688⟩,⟨⟨Z775,Z3993,Z775,Z775⟩,(R u125 Z1458 125),(R u57 Z2080 57),Z2809⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3310,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨Z990,Z4086,Z990,Z990⟩,Z1620,Z2345⟩,⟨⟨Z478,Z3632,Z478,Z478⟩,(R u71 Z1156 71),(R u51 Z1760 51),(R u108 Z2467 108)⟩,⟨⟨(R u6 Z650 6),Z3941,(R u6 Z650 6),(R u6 Z650 6)⟩,(R (R Z1372 u89 89) u123 123),Z1952,Z2719⟩,⟨⟨(R u65 Z821 65),Z4011,(R u65 Z821 65),(R u65 Z821 65)⟩,Z1497,Z2170,(R (R Z2853 u115 115) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z2904,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z882,Z4035,Z882,Z882⟩,Z1528,(R u108 Z2259 108)⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3376,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨(R Z1051 u69 69),(R Z4110 u60 60),(R Z1051 u69 69),(R Z1051 u69 69)⟩,(R u1 Z1650 1),Z2380⟩,⟨⟨Z527,Z3817,Z527,Z527⟩,Z1204,(R u108 Z1830 108),Z2541⟩,⟨⟨(R u7 Z704 7),Z3961,(R u7 Z704 7),(R u7 Z704 7)⟩,Z1404,Z2016,Z2766⟩⟩,⟨⟨⟨Z88,(R u125 (R u121 Z3136 121) 125),Z88,Z88⟩,⟨(R u51 Z916 51),Z4053,(R u51 Z916 51),(R u51 Z916 51)⟩,(R u63 Z1549 63),Z2276⟩,⟨⟨(R u65 Z396 65),Z3441,(R u65 Z396 65),(R u65 Z396 65)⟩,⟨(R u70 Z1086 70),Z4130,(R u70 Z1086 70),(R u70 Z1086 70)⟩,Z1705,(R u63 Z2398 63)⟩,⟨⟨(R u108 Z563 108),Z3909,(R u108 Z563 108),(R u108 Z563 108)⟩,Z1271,Z1880,(R Z2593 u122 122)⟩,⟨⟨Z746,Z3981,Z746,Z746⟩,Z1420,Z2054,Z2790⟩⟩,⟨⟨⟨Z189,(R u125 Z3194 125),Z189,Z189⟩,⟨(R (R Z975 u52 52) u148 148),Z4072,(R (R Z975 u52 52) u148 148),(R (R Z975 u52 52) u148 148)⟩,Z1604,Z2331⟩,⟨⟨Z453,Z3546,Z453,Z453⟩,⟨(R u7 Z1127 7),Z4158,(R u7 Z1127 7),(R u7 Z1127 7)⟩,Z1741,Z2444⟩,⟨⟨Z616,Z3925,Z616,Z616⟩,(R Z1321 u122 122),(R u6 Z1924 6),Z2692⟩,⟨⟨Z786,Z3997,Z786,Z786⟩,Z1483,Z2117,(R u51 Z2813 51)⟩⟩,⟨⟨⟨(R u7 Z297 7),(R Z3314 u127 127),(R u7 Z297 7),(R u7 Z297 7)⟩,⟨Z999,Z4091,Z999,Z999⟩,Z1625,Z2354⟩,⟨⟨Z487,Z3642,Z487,Z487⟩,Z1168,Z1774,(R u108 Z2472 108)⟩,⟨⟨(R u70 Z664 70),Z3945,(R u70 Z664 70),(R u70 Z664 70)⟩,Z1376,(R u7 Z1967 7),(R (R Z2725 u61 61) u181 181)⟩,⟨⟨Z845,Z4017,Z845,Z845⟩,Z1508,(R (R (R Z2194 u44 44) u59 59) u171 171),Z2859⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z2909,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z892,Z4039,Z892,Z892⟩,Z1532,(R u108 Z2263 108)⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3384,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨Z1057,Z4115,Z1057,Z1057⟩,(R u1 Z1659 1),Z2384⟩,⟨⟨Z533,Z3868,Z533,Z533⟩,Z1213,(R u108 Z1840 108),(R (R (R Z2562 u52 52) u58 58) u178 178)⟩,⟨⟨(R u71 Z717 71),Z3965,(R u71 Z717 71),(R u71 Z717 71)⟩,Z1408,Z2023,Z2771⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R u125 (R u121 Z3149 121) 125),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z929,Z4058,Z929,Z929⟩,Z1561,Z2285⟩,⟨⟨Z421,Z3469,Z421,Z421⟩,⟨(R u70 Z1097 70),Z4136,(R u70 Z1097 70),(R u70 Z1097 70)⟩,Z1716,Z2410⟩,⟨⟨(R u108 Z572 108),Z3913,(R u108 Z572 108),(R u108 Z572 108)⟩,Z1280,Z1886,(R (R (R u51 Z2617 51) u52 52) u179 179)⟩,⟨⟨Z755,Z3985,Z755,Z755⟩,Z1434,Z2062,Z2794⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3302,(R u70 Z271 70),(R u70 Z271 70)⟩,⟨Z980,Z4077,Z980,Z980⟩,(R (R Z1612 u64 64) u160 160),Z2335⟩,⟨⟨Z460,Z3581,Z460,Z460⟩,⟨(R u71 Z1142 71),Z4163,(R u71 Z1142 71),(R u71 Z1142 71)⟩,Z1745,(R (R Z2459 u64 64) u176 176)⟩,⟨⟨Z633,Z3931,Z633,Z633⟩,(R (R Z1345 u59 59) u155 155),(R u70 Z1940 70),(R Z2697 u115 115)⟩,⟨⟨(R u1 Z798 1),Z4001,(R u1 Z798 1),(R u1 Z798 1)⟩,Z1487,(R (R (R Z2141 u44 44) u58 58) u170 170),(R u51 Z2818 51)⟩⟩,⟨⟨⟨(R u71 Z303 71),Z3319,(R u71 Z303 71),(R u71 Z303 71)⟩,⟨Z1003,Z4095,Z1003,Z1003⟩,Z1629,Z2359⟩,⟨⟨Z500,Z3665,Z500,Z500⟩,Z1176,(R Z1796 u115 115),(R u108 Z2478 108)⟩,⟨⟨(R u70 Z673 70),Z3949,(R u70 Z673 70),(R u70 Z673 70)⟩,Z1381,(R u7 Z1978 7),Z2753⟩,⟨⟨Z856,Z4021,Z856,Z856⟩,Z1512,(R u108 Z2205 108),(R (R (R Z2884 u52 52) u64 64) u184 184)⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),(R u57 Z2927 57),(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z900,Z4044,Z900,Z900⟩,Z1539,(R u108 Z2267 108)⟩,⟨⟨(R u1 Z376 1),Z3413,(R u1 Z376 1),(R u1 Z376 1)⟩,⟨(R u6 Z1067 6),(R Z4120 u60 60),(R u6 Z1067 6),(R u6 Z1067 6)⟩,(R u65 Z1679 65),(R u63 Z2388 63)⟩,⟨⟨(R (R Z550 u44 44) u140 140),Z3901,(R (R Z550 u44 44) u140 140),(R (R Z550 u44 44) u140 140)⟩,(R u57 Z1226 57),Z1860,Z2579⟩,⟨⟨(R u71 Z726 71),Z3971,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1412,Z2034,Z2779⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3178,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z951,Z4063,Z951,Z951⟩,Z1566,(R (R Z2300 u61 61) u173 173)⟩,⟨⟨Z433,Z3491,Z433,Z433⟩,⟨Z1105,Z4142,Z1105,Z1105⟩,Z1722,Z2419⟩,⟨⟨Z592,Z3917,Z592,Z592⟩,(R (R Z1293 u58 58) u154 154),Z1905,Z2684⟩,⟨⟨Z763,Z3989,Z763,Z763⟩,(R (R Z1451 u61 61) u157 157),(R u57 Z2072 57),Z2804⟩⟩,⟨⟨⟨(R u70 Z276 70),Z3306,(R u70 Z276 70),(R u70 Z276 70)⟩,⟨Z984,Z4081,Z984,Z984⟩,Z1616,Z2340⟩,⟨⟨Z469,Z3586,Z469,Z469⟩,(R u71 Z1150 71),(R u51 Z1749 51),Z2463⟩,⟨⟨(R u6 Z642 6),Z3935,(R u6 Z642 6),(R u6 Z642 6)⟩,Z1356,(R u70 Z1947 70),Z2704⟩,⟨⟨(R u1 Z806 1),Z4007,(R u1 Z806 1),(R u1 Z806 1)⟩,Z1492,(R u108 Z2156 108),(R u63 (R u51 Z2823 51) 63)⟩⟩,⟨⟨⟨(R u71 Z311 71),Z3325,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨Z1017,Z4100,Z1017,Z1017⟩,Z1636,Z2366⟩,⟨⟨Z507,Z3690,Z507,Z507⟩,Z1186,Z1800,(R u57 Z2493 57)⟩,⟨⟨(R u70 Z679 70),Z3953,(R u70 Z679 70),(R u70 Z679 70)⟩,Z1389,(R u71 Z1993 71),Z2757⟩,⟨⟨Z866,Z4025,Z866,Z866⟩,Z1517,(R u108 Z2251 108),Z2888⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2466228 ok2466228)
