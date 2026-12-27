import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1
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
private def s2444153 : Store4 := (node (node (node (node (node (node (lf 548883) (lf 3506485) (lf 548883) (lf 548883)) (lf 129205167022243) (lf 5570601027) (lf 53332690018385)) (node (node (lf 10256777044239291965458) (lf 3482023) (lf 10256777044239291965458) (lf 10256777044239291965458)) (lf 3557187603) (lf 129206375243971) (lf 129758144315562)) (node (node (lf 10478020867438799962132) (lf 123157382692916) (lf 10478020867438799962132) (lf 10478020867438799962132)) (lf 136901614297241) (lf 132506252353737) (lf 132507057660081)) (node (node (lf 11476967587) (lf 131956025983066) (lf 11476967587) (lf 11476967587)) (lf 1564735) (lf 1117015867454570696) (lf 141303419248833))) (node (node (node (lf 630829) (lf 3408193) (lf 630829) (lf 630829)) (lf 12684992677) (lf 11953940561512800755778) (lf 9445746397716005191840)) (node (node (lf 48930482233367) (lf 3375485) (lf 48930482233367) (lf 48930482233367)) (lf 11363464596172608667668) (lf 7315497029) (lf 139104396091627)) (node (node (lf 6375612447) (lf 131953610063926) (lf 6375612447) (lf 6375612447)) (lf 34638576115739) (lf 186922882973716) (lf 138555109966004)) (node (node (lf 125906229469349) (lf 139653278580836) (lf 125906229469349) (lf 125906229469349)) (lf 140200686117051) (lf 123709890977997) (lf 3514795))) (node (node (node (lf 1812127763) (lf 3375445) (lf 1812127763) (lf 1812127763)) (lf 12819243183) (lf 117661167575234) (lf 6778560549)) (node (node (lf 6789122479188201341064) (lf 102264782405656) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 855785096552431766) (lf 7449747535) (lf 9298226494919463764140)) (node (node (lf 8191210140627843104918) (lf 117660629778496) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 35738222026805) (lf 122060220711062) (lf 16980353213)) (node (lf 26940786663461) (lf 9371806279240076607646) (lf 53332690001999) (lf 3293455))) (node (node (node (lf 10182836931263069331474) (lf 3375457) (lf 10182836931263069331474) (lf 10182836931263069331474)) (lf 106114751783085) (lf 7969930299079227113608) (lf 1621357445216010280)) (node (node (lf 120409073885339) (lf 105564391079976) (lf 120409073885339) (lf 120409073885339)) (lf 31339638497305) (lf 8781650092566125297862) (lf 1144046262788374734)) (node (node (lf 123705863938201) (lf 136352864600136) (lf 123705863938201) (lf 123705863938201)) (lf 106115557187757) (lf 5973286937) (lf 140203706269886)) (node (lf 828759099802173604) (lf 141300197744817) (lf 140202833862871) (lf 3178785)))) (node (node (node (node (lf 1597603) (lf 3424567) (lf 1597603) (lf 1597603)) (lf 1417261) (lf 6644392003) (lf 12986944728738332016672)) (node (node (lf 118208171548823) (lf 3506547) (lf 118208171548823) (lf 118208171548823)) (lf 3959840803) (lf 129207314800843) (lf 68727060930667)) (node (node (lf 14832345243) (lf 131953475846196) (lf 14832345243) (lf 14832345243)) (lf 136901614280873) (lf 1080987069898670280) (lf 9445818464107209818288)) (node (node (lf 29139809902627) (lf 125359358771296) (lf 29139809902627) (lf 29139809902627)) (lf 69823350956079) (lf 1558297154224275530) (lf 9482761497348356702400))) (node (node (node (lf 1679533) (lf 3178821) (lf 1679533) (lf 1679533)) (lf 1433647) (lf 112163609419970) (lf 7181475939)) (node (node (lf 84628054252200188107194376) (lf 3473789) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (lf 12148056213) (lf 15906480331) (lf 130307900350669)) (node (node (lf 6375596055) (lf 105565599039546) (lf 6375596055) (lf 6375596055)) (lf 11584825526706189451290) (lf 1761367) (lf 17249018073)) (node (node (lf 1026919682631049378) (lf 2064508) (lf 1026919682631049378) (lf 1026919682631049378)) (lf 140200686117039) (lf 139103053766813) (lf 3211529))) (node (node (node (lf 10134659219) (lf 3539285) (lf 10134659219) (lf 10134659219)) (lf 16040452267) (lf 44535120453701) (lf 15369543845)) (node (node (lf 7969822190145161576584) (lf 119856968712216) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 31339772813353) (lf 7449731143) (lf 69826572574799)) (node (node (lf 35736342732825) (lf 1572928) (lf 35736342732825) (lf 35736342732825)) (lf 68723570860085) (lf 8120901719) (lf 210015244632158)) (node (lf 2751766537) (lf 35738356228129) (lf 69825498701855) (lf 3162391))) (node (node (node (lf 99516339658901) (lf 3514795) (lf 99516339658901) (lf 99516339658901)) (lf 106114751766697) (lf 972891882211803272) (lf 61030076801099)) (node (node (lf 120409073868947) (lf 123156577386536) (lf 120409073868947) (lf 120409073868947)) (lf 66524816023577) (lf 62127843418185) (lf 1144045712696787118)) (node (node (lf 1008894837821505688) (lf 123159664394326) (lf 1008894837821505688) (lf 1008894837821505688)) (lf 103916399665309) (lf 66526963769369) (lf 141304358969585)) (node (lf 828759099802157192) (lf 106115557105825) (lf 122610245099727) (lf 3522851)))) (node (node (node (node (lf 145140366901257) (lf 3440955) (lf 145140366901257) (lf 145140366901257)) (lf 7315365933) (lf 111063963566275) (lf 141302345490593)) (node (node (lf 118209782145171) (lf 3408249) (lf 118209782145171) (lf 118209782145171)) (lf 31339638579221) (lf 1053962173398221003) (lf 68726792478765)) (node (node (lf 12684861589) (lf 102266795671606) (lf 12684861589) (lf 12684861589)) (lf 136902151184537) (lf 679955) (lf 679987)) (node (node (lf 55528894341157) (lf 136354475212896) (lf 55528894341157) (lf 55528894341157)) (lf 69823216705567) (lf 122610379350171) (lf 3219847))) (node (node (node (lf 148439304618014) (lf 3342663) (lf 148439304618014) (lf 148439304618014)) (lf 7449485359) (lf 1630279) (lf 7181459491)) (node (node (lf 119307817394327) (lf 3383707) (lf 119307817394327) (lf 119307817394327)) (lf 11437260579666835947558) (lf 14832738501) (lf 139104396091621)) (node (node (lf 12819112095) (lf 125356808634426) (lf 12819112095) (lf 12819112095)) (lf 103916399583387) (lf 12617969311018801217558) (lf 2072701)) (node (node (lf 96218610196643) (lf 138554169589866) (lf 96218610196643) (lf 96218610196643)) (lf 140200551866551) (lf 1135030266232520860) (lf 3244301))) (node (node (node (lf 1220629) (lf 3490135) (lf 1220629) (lf 1220629)) (lf 8781505959783715651750) (lf 5436416071) (lf 7584129065)) (node (node (lf 50031738740763) (lf 128653061865496) (lf 50031738740763) (lf 50031738740763)) (lf 35737953558553) (lf 14966989007) (lf 13503521126143666798638)) (node (node (lf 10625612834976808796184) (lf 138551351017536) (lf 10625612834976808796184) (lf 10625612834976808796184)) (lf 35738221977629) (lf 53332287348761) (lf 1720444884026638398)) (node (lf 101716168335525) (lf 11806208975238779502624) (lf 69825364418639) (lf 3375385))) (node (node (node (lf 98966516727957) (lf 3359083) (lf 98966516727957) (lf 98966516727957)) (lf 864788446912544936) (lf 58829979623499) (lf 13355938164155175485482)) (node (node (lf 981886983952621714) (lf 136350717116456) (lf 981886983952621714) (lf 981886983952621714)) (lf 101717107974313) (lf 12396716465226540220488) (lf 62129856716849)) (node (node (lf 2617548835) (lf 131955757547606) (lf 2617548835) (lf 2617548835)) (lf 106115557138589) (lf 123709622509721) (lf 141304358904001)) (node (lf 10994736874783114616866) (lf 9445602264933595545776) (lf 140202699612319) (lf 3457321)))) (node (node (node (node (lf 13423018121) (lf 3277119) (lf 13423018121) (lf 13423018121)) (lf 15906218155) (lf 6778560579) (lf 141302345474209)) (node (node (lf 963870386419851410) (lf 3506553) (lf 963870386419851410) (lf 963870386419851410)) (lf 11363464596172608782372) (lf 5167996997) (lf 68726792429645)) (node (node (lf 1302559) (lf 119858981978166) (lf 1302559) (lf 1302559)) (lf 1531963) (lf 6107586627) (lf 2039989)) (node (node (lf 125905424130211) (lf 128658162139236) (lf 125905424130211) (lf 125905424130211)) (lf 96114251527134608588390430) (lf 999920078253801626) (lf 3350935))) (node (node (node (lf 13825851550) (lf 3342667) (lf 13825851550) (lf 13825851550)) (lf 7449468967) (lf 118210990497987) (lf 6778806309)) (node (node (lf 119307817394325) (lf 3539327) (lf 119307817394325) (lf 119307817394325)) (lf 105015642742935) (lf 1695823) (lf 139104396091565)) (node (node (lf 14966579355) (lf 136351925076026) (lf 14966579355) (lf 14966579355)) (lf 855787295844155546) (lf 122060287959238) (lf 208915598770236)) (node (node (lf 95668787273890) (lf 138555109113976) (lf 95668787273890) (lf 95668787273890)) (lf 140200551833759) (lf 53332690034775) (lf 3162383))) (node (node (node (lf 29139004497941) (lf 3440987) (lf 29139004497941) (lf 29139004497941)) (lf 62126769446957) (lf 119311039013063) (lf 8121098313)) (node (node (lf 102815008792731) (lf 139648178307096) (lf 102815008792731) (lf 102815008792731)) (lf 66524279136281) (lf 16040714443) (lf 140203907735759)) (node (node (lf 106113677910169) (lf 123158724870216) (lf 106113677910169) (lf 106113677910169)) (lf 68723570810925) (lf 6510288969) (lf 140754603065566)) (node (lf 97318121808009) (lf 141300197744829) (lf 123710025195727) (lf 3195163))) (node (node (node (lf 47832446984211) (lf 3162479) (lf 47832446984211) (lf 47832446984211)) (lf 1080969475564863656) (lf 113813212455107) (lf 131407411765419)) (node (node (lf 4093878299) (lf 102266661453876) (lf 4093878299) (lf 4093878299)) (lf 106115288719513) (lf 132506252353743) (lf 132507192107217)) (node (node (lf 3422871587) (lf 123159932829786) (lf 3422871587) (lf 3422871587)) (lf 9298023808194401697948) (lf 136904298930377) (lf 141304224555201)) (node (lf 129205167038635) (lf 9445602263833815416992) (lf 9371954918371161129118) (lf 3178801))))) (node (node (node (node (node (lf 141841429446674) (lf 3522869) (lf 141841429446674) (lf 141841429446674)) (lf 837765199746654370) (lf 6644342851) (lf 1585320401457315920)) (node (node (lf 100615582834835) (lf 3359091) (lf 100615582834835) (lf 100615582834835)) (lf 3959873587) (lf 129207314784459) (lf 130857655943338)) (node (node (lf 10805813403) (lf 125356405981236) (lf 10805813403) (lf 10805813403)) (lf 106115288703145) (lf 1008921229322191048) (lf 1153054011731837136)) (node (node (lf 11476983971) (lf 136354072559706) (lf 11476983971) (lf 11476983971)) (lf 35738356244535) (lf 1117015867454570648) (lf 9482770506747171700960))) (node (node (node (lf 147339658756124) (lf 3440961) (lf 147339658756124) (lf 147339658756124)) (lf 15906218149) (lf 112713432342723) (lf 9445746397716005126304)) (node (node (lf 84628054252200188107210772) (lf 3391869) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (lf 103916265447589) (lf 14027432139) (lf 132507057873101)) (node (node (lf 4228112411) (lf 136351656640566) (lf 4228112411) (lf 4228112411)) (lf 11584834534455804051498) (lf 1531272257321074708) (lf 2039929)) (node (node (lf 810742502202319010) (lf 1917034) (lf 810742502202319010) (lf 810742502202319010)) (lf 106115691372719) (lf 139103322218715) (lf 3547567))) (node (node (node (lf 3422740499) (lf 3391829) (lf 3422740499) (lf 3422740499)) (lf 16040468655) (lf 117661570236615) (lf 59930162274341)) (node (node (lf 7969714099905612644488) (lf 105563317338136) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 104465886920854) (lf 5302214727) (lf 9298240007367613317292)) (node (node (lf 1318945) (lf 119859653066816) (lf 1318945) (lf 1318945)) (lf 68723839311931) (lf 1777753) (lf 1153060608667254972)) (node (lf 2751782949) (lf 1581121) (lf 69825498701911) (lf 3326223))) (node (node (node (lf 86321931657363) (lf 3408225) (lf 86321931657363) (lf 86321931657363)) (lf 106114751783081) (lf 936859236700815496) (lf 1925227)) (node (node (lf 102815008776339) (lf 109962437656616) (lf 102815008776339) (lf 102815008776339)) (lf 66524279119913) (lf 1712209) (lf 1144046262788374702)) (node (node (lf 123708011454621) (lf 138551887888456) (lf 123708011454621) (lf 123708011454621)) (lf 106115557187741) (lf 8120901657) (lf 141304359002353)) (node (lf 792726454291169416) (lf 141300197744801) (lf 123710025162911) (lf 3211553)))) (node (node (node (node (lf 13020446866) (lf 3178809) (lf 13020446866) (lf 13020446866)) (lf 7315234859) (lf 13356277955) (lf 1585320401054597152)) (node (node (lf 118209782161559) (lf 3539315) (lf 118209782161559) (lf 118209782161559)) (lf 3959840787) (lf 129207314768067) (lf 68726792478821)) (node (node (lf 10805813397) (lf 136351522422836) (lf 10805813397) (lf 10805813397)) (lf 136901614280857) (lf 712787) (lf 1153054011731607728)) (node (node (lf 55528894275619) (lf 1835104) (lf 55528894275619) (lf 55528894275619)) (lf 69823350956063) (lf 1558297154224275482) (lf 3162371))) (node (node (node (lf 13691617436) (lf 3342661) (lf 13691617436) (lf 13691617436)) (lf 3288719403) (lf 125357748953282) (lf 6778806339)) (node (node (lf 88520954929301) (lf 3506557) (lf 88520954929301) (lf 88520954929301)) (lf 846777897163456660) (lf 14027432133) (lf 130307900350637)) (node (node (lf 6375858207) (lf 109963645616186) (lf 6375858207) (lf 6375858207)) (lf 11584834533905444192282) (lf 52232775720983) (lf 17249018041)) (node (node (lf 1026919682631073957) (lf 2080894) (lf 1026919682631073957) (lf 1026919682631073957)) (lf 140200686117023) (lf 139103322218701) (lf 3227913))) (node (node (node (lf 10403094675) (lf 3359063) (lf 10403094675) (lf 10403094675)) (lf 12819226791) (lf 48933166964805) (lf 129757741613220)) (node (node (lf 7969822190145161560200) (lf 123155503644696) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 31339772813337) (lf 7449862223) (lf 69826572574767)) (node (node (lf 53328528777241) (lf 128655746220096) (lf 53328528777241) (lf 53328528777241)) (lf 68723570860077) (lf 5973401625) (lf 210015244632126)) (node (lf 3825606697) (lf 35738222010401) (lf 69825364451415) (lf 3211543))) (node (node (node (lf 85772108734610) (lf 3195235) (lf 85772108734610) (lf 85772108734610)) (lf 132503030833321) (lf 1663051) (lf 61030076801067)) (node (node (lf 837756402579759250) (lf 125355600674856) (lf 837756402579759250) (lf 837756402579759250)) (lf 66524279021593) (lf 62128917192781) (lf 1974385)) (node (node (lf 1008911880453079196) (lf 125358687682646) (lf 1008911880453079196) (lf 1008911880453079196)) (lf 139100906021037) (lf 103972048137830297584074776) (lf 141304358969569)) (node (lf 1400875) (lf 141300197728417) (lf 140202699612375) (lf 3178789)))) (node (node (node (node (lf 145140367032329) (lf 3522875) (lf 145140367032329) (lf 145140367032329)) (lf 11879686315) (lf 1613893) (lf 141302345474265)) (node (node (lf 118209782210711) (lf 3424633) (lf 118209782210711) (lf 118209782210711)) (lf 33538661834773) (lf 1053962173398212802) (lf 68727060930661)) (node (node (lf 14832345237) (lf 105565330604086) (lf 14832345237) (lf 14832345237)) (lf 136901614182553) (lf 6107619411) (lf 203416228479026)) (node (node (lf 10773348923201055662114) (lf 138553498501216) (lf 10773348923201055662114) (lf 10773348923201055662114)) (lf 69823216672815) (lf 121510733373595) (lf 3227907))) (node (node (node (lf 1433759) (lf 3162443) (lf 1433759) (lf 1433759)) (lf 4228243499) (lf 47833655337027) (lf 13060772240729089523746)) (node (node (lf 101715094462601) (lf 3408255) (lf 101715094462601) (lf 101715094462601)) (lf 11437260579666835947542) (lf 15906480325) (lf 132507057823949)) (node (node (lf 14966595743) (lf 1523770) (lf 14966595743) (lf 14966595743)) (lf 105015911211163) (lf 12617996333166656798742) (lf 25502392428)) (node (node (lf 100616656707747) (lf 136355548954736) (lf 100616656707747) (lf 100616656707747)) (lf 140200551866543) (lf 1135028616763637916) (lf 3260685))) (node (node (node (lf 29138736029715) (lf 3178841) (lf 29138736029715) (lf 29138736029715)) (lf 1450033) (lf 114912455614661) (lf 8121000009)) (node (node (lf 50031738707987) (lf 131951596797976) (lf 50031738707987) (lf 50031738707987)) (lf 66524816023607) (lf 16040730831) (lf 140203907735787)) (node (node (lf 10625756950164884652056) (lf 139650862661696) (lf 10625756950164884652056) (lf 10625756950164884652056)) (lf 68723839311925) (lf 66526426882121) (lf 141304358887615)) (node (lf 92919941079177) (lf 11806208975238511067168) (lf 69825364418591) (lf 3424537))) (node (node (node (lf 1237015) (lf 3391851) (lf 1237015) (lf 1237015)) (lf 1080961229026328744) (lf 58829979607107) (lf 131407546245323)) (node (node (lf 1286173) (lf 138549740404776) (lf 1286173) (lf 1286173)) (lf 101717107974297) (lf 114912858317001) (lf 7583965233)) (node (node (lf 2885984291) (lf 136353804124246) (lf 2885984291) (lf 2885984291)) (lf 139101174472877) (lf 136903762043081) (lf 141304358772929)) (node (lf 102816082665643) (lf 9445602264933595545760) (lf 140202699579599) (lf 3195179)))) (node (node (node (node (lf 13423149193) (lf 3309887) (lf 13423149193) (lf 13423149193)) (lf 11879686309) (lf 5167980613) (lf 123709622460577)) (node (node (lf 1253401) (lf 3539321) (lf 1253401) (lf 1253401)) (lf 11363464596172608782356) (lf 7315497035) (lf 68726792429613)) (node (node (lf 2214846491) (lf 123157516910646) (lf 2214846491) (lf 2214846491)) (lf 34638710399003) (lf 6107586579) (lf 2072805)) (node (node (lf 99517413499043) (lf 131956697071716) (lf 99517413499043) (lf 99517413499043)) (lf 106115691405495) (lf 122060556427418) (lf 3416479))) (node (node (node (lf 1543675923) (lf 3178833) (lf 1543675923) (lf 1543675923)) (lf 7449600047) (lf 118211393167559) (lf 59930162520133)) (node (node (lf 101715094446217) (lf 92369177608216) (lf 101715094446217) (lf 101715094446217)) (lf 104465954168998) (lf 5436465227) (lf 9298240007368016167116)) (node (node (lf 12819095703) (lf 138550948364346) (lf 12819095703) (lf 12819095703)) (lf 103366643761306) (lf 122060287959190) (lf 17249050861)) (node (node (lf 100067236446375) (lf 139654620758136) (lf 100067236446375) (lf 100067236446375)) (lf 7084410014100092207262) (lf 53332690034767) (lf 3211535))) (node (node (node (lf 1946361877) (lf 3490139) (lf 1946361877) (lf 1946361877)) (lf 62126769446953) (lf 114912455614601) (lf 8121098281)) (node (node (lf 120407194837147) (lf 98967321215016) (lf 120407194837147) (lf 120407194837147)) (lf 35737953542185) (lf 14966972615) (lf 140203907735727)) (node (node (lf 123705863954585) (lf 125357748158536) (lf 123705863954585) (lf 123705863954585)) (lf 68723570810909) (lf 8120967257) (lf 140754603065534)) (node (lf 101716168319113) (lf 106115691389089) (lf 140202833862875) (lf 3244315))) (node (node (node (lf 47832447049751) (lf 3285391) (lf 47832447049751) (lf 47832447049751)) (lf 3691421747) (lf 120410416455883) (lf 130857723322570)) (node (node (lf 2214830101) (lf 105565196386356) (lf 2214830101) (lf 2214830101)) (lf 136902151184567) (lf 123709085556937) (lf 132507192107185)) (node (node (lf 6644129827) (lf 125358956118106) (lf 6644129827) (lf 6644129827)) (lf 9298023808194401632412) (lf 123709622395033) (lf 141303956250849)) (node (lf 102816082649251) (lf 1597507) (lf 9371954918370892693662) (lf 3375413))))) (node (node (node (node (node (lf 1335443) (lf 3359031) (lf 1335443) (lf 1335443)) (lf 1053937981860438178) (lf 5033746499) (lf 1585320401457315872)) (node (node (lf 118207768879251) (lf 3391859) (lf 118207768879251) (lf 118207768879251)) (lf 3691405347) (lf 120410416439491) (lf 1941613)) (node (node (lf 10537361557) (lf 1474612) (lf 10537361557) (lf 10537361557)) (lf 136902151184565) (lf 1080978823360118984) (lf 1153054011731837104)) (node (node (lf 93469629776035) (lf 138553095848026) (lf 93469629776035) (lf 93469629776035)) (lf 69823350956091) (lf 1117015867454455960) (lf 9482770506747171569856))) (node (node (node (lf 1417373) (lf 3522881) (lf 1417373) (lf 1417373)) (lf 15906349229) (lf 125907571876035) (lf 9445746397715736690848)) (node (node (lf 84628054252196339615170568) (lf 3416479) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (lf 12685090997) (lf 13758980293) (lf 132507057873069)) (node (node (lf 6375596059) (lf 138550679928886) (lf 6375596059) (lf 6375596059)) (lf 11584834534455804051482) (lf 186922480205844) (lf 8120901689)) (node (node (lf 1026915284316102818) (lf 1966192) (lf 1026915284316102818) (lf 1026915284316102818)) (lf 106115691372703) (lf 123709890977949) (lf 3383707))) (node (node (node (lf 5570224147) (lf 3424597) (lf 5570224147) (lf 5570224147)) (lf 11745452199) (lf 117661570228418) (lf 13134568224772871192612)) (node (node (lf 7969822190145161576596) (lf 109961363914776) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 1515577) (lf 7449731147) (lf 1957999)) (node (node (lf 53328528793625) (lf 123158187999296) (lf 53328528793625) (lf 53328528793625)) (lf 33539064504365) (lf 6510288983) (lf 2089087)) (node (lf 3288670245) (lf 35738356260921) (lf 53332690001951) (lf 3178773))) (node (node (node (lf 99516071190675) (lf 3440993) (lf 99516071190675) (lf 99516071190675)) (lf 132503030849705) (lf 972888033719779464) (lf 61030211084387)) (node (node (lf 120407194820755) (lf 117659019165736) (lf 120407194820755) (lf 120407194820755)) (lf 66524279119897) (lf 62128917192783) (lf 1080995317913600174)) (node (node (lf 123708011454617) (lf 139651399532616) (lf 123708011454617) (lf 123708011454617)) (lf 139101174472891) (lf 66526963769417) (lf 141304359002337)) (node (lf 828755251310133384) (lf 106115557171377) (lf 140202833862863) (lf 3277089)))) (node (node (node (node (lf 1122313) (lf 3359035) (lf 1122313) (lf 1122313)) (lf 3288703013) (lf 13624713411) (lf 141302345490641)) (node (node (lf 100615985488019) (lf 3252619) (lf 100615985488019) (lf 100615985488019)) (lf 1482805) (lf 981897982156300482) (lf 59930565189677)) (node (node (lf 12684894365) (lf 138550545711156) (lf 12684894365) (lf 12684894365)) (lf 106115288604825) (lf 745555) (lf 1153054011597390000)) (node (node (lf 29140078370853) (lf 128657893703776) (lf 29140078370853) (lf 29140078370853)) (lf 69823216705591) (lf 1558295504352788506) (lf 3187075))) (node (node (node (lf 647199) (lf 3162439) (lf 647199) (lf 647199)) (lf 3288719399) (lf 125358017388738) (lf 6778806307)) (node (node (lf 119307280507029) (lf 3539325) (lf 119307280507029) (lf 119307280507029)) (lf 1499191) (lf 14832771277) (lf 139104127639757)) (node (node (lf 10805829787) (lf 117660227125306) (lf 10805829787) (lf 10805829787)) (lf 105016045559979) (lf 12617996333166656897094) (lf 16711884985)) (node (node (lf 1368103) (lf 131957099724906) (lf 1368103) (lf 1368103)) (lf 105015911309487) (lf 139103322218653) (lf 3178765))) (node (node (node (lf 10403111059) (lf 3408215) (lf 10403111059) (lf 10403111059)) (lf 16040452263) (lf 4899528773) (lf 8121098341)) (node (node (lf 1269787) (lf 125354526933016) (lf 1269787) (lf 1269787)) (lf 66524279136309) (lf 14027448523) (lf 69826438324303)) (node (node (lf 53330676293661) (lf 131954281152576) (lf 53330676293661) (lf 53330676293661)) (lf 68723570860061) (lf 53332287348809) (lf 210015244501054)) (node (lf 89462576903014139050622984) (lf 11806208975238779568176) (lf 69825364451407) (lf 3227927))) (node (node (node (lf 98966248267922) (lf 3391845) (lf 98966248267922) (lf 98966248267922)) (lf 132504104607917) (lf 50032947060803) (lf 13355938164705535475786)) (node (node (lf 981871590655615122) (lf 1376296) (lf 981871590655615122) (lf 981871590655615122)) (lf 94300641436780481776779288) (lf 62128917192777) (lf 7584211053)) (node (node (lf 1008911880453079192) (lf 1753174) (lf 1008911880453079192) (lf 1008911880453079192)) (lf 139100906021021) (lf 123709622509769) (lf 141304358969537)) (node (lf 32438613270563) (lf 141300197695649) (lf 122610245099679) (lf 3227941)))) (node (node (node (node (lf 110512261243017) (lf 3277117) (lf 110512261243017) (lf 110512261243017)) (lf 11611234469) (lf 4899512387) (lf 141302345474257)) (node (node (lf 819742003801809042) (lf 3449251) (lf 819742003801809042) (lf 819742003801809042)) (lf 29140480991253) (lf 1679437) (lf 68727060930637)) (node (node (lf 14832607389) (lf 109963377180726) (lf 14832607389) (lf 14832607389)) (lf 7084382990303170461848) (lf 5839151171) (lf 2072825)) (node (node (lf 95119098552483) (lf 139653010145376) (lf 95119098552483) (lf 95119098552483)) (lf 69823216672799) (lf 122610245001371) (lf 3260675))) (node (node (node (lf 1695903) (lf 3195211) (lf 1695903) (lf 1695903)) (lf 7449468971) (lf 1468216364308684866) (lf 1876069)) (node (node (lf 119307280507017) (lf 3441023) (lf 119307280507017) (lf 119307280507017)) (lf 11437233557518980268054) (lf 15906611405) (lf 132507057823917)) (node (node (lf 10671579287) (lf 128655343566906) (lf 10671579287) (lf 10671579287)) (lf 104466222637226) (lf 12617996332616565440534) (lf 208915598770236)) (node (node (lf 100617059377319) (lf 138554572243056) (lf 100617059377319) (lf 100617059377319)) (lf 140200551866527) (lf 1135030266232406172) (lf 3293453))) (node (node (node (lf 1677893651) (lf 3359067) (lf 1677893651) (lf 1677893651)) (lf 35737416622121) (lf 119310502125765) (lf 8120999977)) (node (node (lf 10404224882845128286226) (lf 136349643374616) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 31339772715033) (lf 13893198023) (lf 132507192090831)) (node (node (lf 10625756967207516225564) (lf 117661166649416) (lf 10625756967207516225564) (lf 10625756967207516225564)) (lf 68723839311917) (lf 48934106505241) (lf 141304358756543)) (node (lf 101716168335497) (lf 11806208974138999439392) (lf 105784551419033653416149022) (lf 3490073))) (node (node (node (lf 47830433718291) (lf 3457387) (lf 47830433718291) (lf 47830433718291)) (lf 1080969475564880044) (lf 12175256455500821782594) (lf 131407546245291)) (node (node (lf 2214830107) (lf 139649252048936) (lf 2214830107) (lf 2214830107)) (lf 136901614297269) (lf 123709085573321) (lf 13577312605488510795824)) (node (node (lf 6644080675) (lf 138552827412566) (lf 6644080675) (lf 6644080675)) (lf 139101174472861) (lf 119311441666201) (lf 141304224686305)) (node (lf 129204361732267) (lf 9445602264933595480224) (lf 140202699579551) (lf 3260715)))) (node (node (node (node (lf 368669) (lf 3350935) (lf 368669) (lf 368669)) (lf 12685025453) (lf 6778593349) (lf 9445746397716005191888)) (node (node (lf 18143619768341) (lf 3187075) (lf 18143619768341) (lf 18143619768341)) (lf 11363446580124630417428) (lf 5436448837) (lf 110016382146554406048989228)) (node (node (lf 2214846487) (lf 125356540198966) (lf 2214846487) (lf 2214846487)) (lf 33539064487963) (lf 5973368853) (lf 2072757)) (node (node (lf 99517413531813) (lf 136354743648356) (lf 99517413531813) (lf 99517413531813)) (lf 106115691405487) (lf 120960977551514) (lf 3449251))) (node (node (node (lf 1812111379) (lf 3211601) (lf 1812111379) (lf 1812111379)) (lf 11879702699) (lf 118211393151171) (lf 7315693637)) (node (node (lf 101715631349897) (lf 98966247473176) (lf 101715631349897) (lf 101715631349897)) (lf 104465954168982) (lf 5436465223) (lf 9298240007368016167084)) (node (node (lf 14966579351) (lf 139650460008506) (lf 14966579351) (lf 14966579351)) (lf 104466155389082) (lf 118761685827734) (lf 16980484317)) (node (node (lf 100067236438178) (lf 139654889193596) (lf 100067236438178) (lf 100067236438178)) (lf 9371810785588751483038) (lf 69825498701915) (lf 3244303))) (node (node (node (lf 3556974613) (lf 3318163) (lf 3556974613) (lf 3556974613)) (lf 11216124826914795126824) (lf 119311039013061) (lf 7583899689)) (node (node (lf 102814874558611) (lf 100066832859176) (lf 102814874558611) (lf 102814874558611)) (lf 35737953542169) (lf 16040714439) (lf 140203773485263)) (node (node (lf 123708011454623) (lf 1638472) (lf 123708011454623) (lf 123708011454623)) (lf 95507501207548606221221916) (lf 6510288921) (lf 140754602934462)) (node (lf 101716705222793) (lf 141300197744825) (lf 123710025195679) (lf 3277083))) (node (node (node (lf 10256632915856673923090) (lf 3309935) (lf 10256632915856673923090) (lf 10256632915856673923090)) (lf 3959857203) (lf 129206509478091) (lf 130857723322538)) (node (node (lf 4093911069) (lf 109963242962996) (lf 4093911069) (lf 4093911069)) (lf 101717107875993) (lf 132505178579145) (lf 141303419347153)) (node (node (lf 87650737709102135901454371) (lf 1785946) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (lf 9298010295745849426076) (lf 136904298930329) (lf 141303956250817)) (node (lf 129204361715875) (lf 4765294659) (lf 9371950412022486253726) (lf 3391797))))) (node (node (node (node (node (lf 1597587) (lf 3408183) (lf 1597587) (lf 1597587)) (lf 1053944579064430763) (lf 6644359235) (lf 1585320401457250336)) (node (node (lf 100615985504407) (lf 3424627) (lf 100615985504407) (lf 100615985504407)) (lf 3691405331) (lf 129206509461699) (lf 62129722712165)) (node (node (lf 12684861595) (lf 128654940913716) (lf 12684861595) (lf 12684861595)) (lf 101716973658265) (lf 1080987069898670284) (lf 1085498367919390896)) (node (node (lf 1351717) (lf 139652607492186) (lf 1351717) (lf 1351717)) (lf 69823350956087) (lf 1794139) (lf 9482770506746634698944))) (node (node (node (lf 1679517) (lf 3547567) (lf 1679517) (lf 1679517)) (lf 8707709976289488486564) (lf 125907840344261) (lf 9445746396616225063072)) (node (node (lf 84628054252200188107210760) (lf 3441021) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (lf 103915996881045) (lf 14832738507) (lf 139104127639781)) (node (node (lf 4228112407) (lf 139650191573046) (lf 4228112407) (lf 4228112407)) (lf 11584834534455803985946) (lf 186922882859028) (lf 206716306915384)) (node (node (lf 1026919682362613922) (lf 2031736) (lf 1026919682362613922) (lf 1026919682362613922)) (lf 140200686117047) (lf 139103053766861) (lf 3178761))) (node (node (node (lf 3422773267) (lf 3490133) (lf 3422773267) (lf 3422773267)) (lf 12819226795) (lf 1646665) (lf 15906676933)) (node (node (lf 7969822186296669536392) (lf 117657945423896) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 35737953558581) (lf 6375989319) (lf 69826572574827)) (node (node (lf 53330676293663) (lf 125357211287616) (lf 53330676293663) (lf 53330676293663)) (lf 33539064504349) (lf 5973401673) (lf 69826438225983)) (node (lf 3825541157) (lf 35738356260897) (lf 69825498701903) (lf 3277077))) (node (node (node (lf 99516339626131) (lf 3490145) (lf 99516339626131) (lf 99516339626131)) (lf 132504104607919) (lf 972891882211819656) (lf 59930565173323)) (node (node (lf 120409073901723) (lf 119858042454056) (lf 120409073901723) (lf 120409073901723)) (lf 66524816023593) (lf 53331750395977) (lf 1144046262788145326)) (node (node (lf 864779649745649816) (lf 119861129461846) (lf 864779649745649816) (lf 864779649745649816)) (lf 103916399665325) (lf 53332287234073) (lf 141304359002305)) (node (lf 828759099802173576) (lf 141300197728441) (lf 140202833862815) (lf 3293473)))) (node (node (node (node (lf 40134926082057) (lf 3391803) (lf 40134926082057) (lf 40134926082057)) (lf 4094042157) (lf 13624729795) (lf 123710025113761)) (node (node (lf 118208171532435) (lf 3375481) (lf 118208171532435) (lf 118208171532435)) (lf 33538930286643) (lf 1053955576194228418) (lf 68726792478797)) (node (node (lf 14832378013) (lf 139650057355316) (lf 14832378013) (lf 14832378013)) (lf 136902151184553) (lf 680003) (lf 811091)) (node (node (lf 55528894308389) (lf 131956428636256) (lf 55528894308389) (lf 55528894308389)) (lf 69823216705583) (lf 122610379350219) (lf 3195139))) (node (node (node (lf 647215) (lf 3227975) (lf 647215) (lf 647215)) (lf 4228259887) (lf 125358017413317) (lf 7181459523)) (node (node (lf 101715631349911) (lf 3359103) (lf 101715631349911) (lf 101715631349911)) (lf 34638441930775) (lf 15906513101) (lf 139104127639725)) (node (node (lf 10805829783) (lf 123157785346106) (lf 10805829783) (lf 10805829783)) (lf 105016045559963) (lf 12617996333166656897046) (lf 140754200232120)) (node (node (lf 1324083581899038754) (lf 136355146301546) (lf 1324083581899038754) (lf 1324083581899038754)) (lf 105015911309471) (lf 1135030266232520908) (lf 3195149))) (node (node (node (lf 84672462880915) (lf 3424599) (lf 84672462880915) (lf 84672462880915)) (lf 16040583343) (lf 40136939708425) (lf 7584129097)) (node (node (lf 50031738724379) (lf 1245208) (lf 50031738724379) (lf 50031738724379)) (lf 35737953558569) (lf 14027448519) (lf 69826438324271)) (node (node (lf 53330676293657) (lf 136352327729216) (lf 53330676293657) (lf 53330676293657)) (lf 35738221977645) (lf 66526963769431) (lf 1720444884026638398)) (node (lf 97318121824421) (lf 11806208975238779568160) (lf 69825364451359) (lf 3277079))) (node (node (node (lf 98966516703378) (lf 3178857) (lf 98966516703378) (lf 98966516703378)) (lf 132504104607913) (lf 58829040083011) (lf 13355938164705535475754)) (node (node (lf 981886983952629915) (lf 131952670539816) (lf 981886983952629915) (lf 981886983952629915)) (lf 106115288719541) (lf 12396644407632502292552) (lf 7584211025)) (node (node (lf 1335331) (lf 128657222615126) (lf 1335331) (lf 1335331)) (lf 106115557138605) (lf 136904298930391) (lf 141304358904033)) (node (lf 58827831861283) (lf 7121298999747529801888) (lf 140202699612367) (lf 3162407)))) (node (node (node (node (lf 11275534473) (lf 3162431) (lf 11275534473) (lf 11275534473)) (lf 12684992683) (lf 5167947843) (lf 123709890896033)) (node (node (lf 963857191877664914) (lf 3473785) (lf 963857191877664914) (lf 963857191877664914)) (lf 33538930286613) (lf 5436448843) (lf 68727060930605)) (node (node (lf 8117414157133615939732) (lf 117659958689846) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 9150449853405299277976) (lf 5839151123) (lf 2040037)) (node (node (lf 99517145063587) (lf 1867876) (lf 99517145063587) (lf 99517145063587)) (lf 96111964126363120197550110) (lf 122060556427466) (lf 3326211))) (node (node (node (lf 1695919) (lf 3260747) (lf 1695919) (lf 1695919)) (lf 4228243495) (lf 113812943986883) (lf 7315693667)) (node (node (lf 119309428007063) (lf 3506559) (lf 119309428007063) (lf 119309428007063)) (lf 105015777091735) (lf 8707854109071898132676) (lf 139104396091597)) (node (node (lf 12819095707) (lf 131953878499386) (lf 12819095707) (lf 12819095707)) (lf 104466222637210) (lf 122609976533143) (lf 25502392380)) (node (node (lf 100617059360931) (lf 139654083887216) (lf 100617059360931) (lf 100617059360931)) (lf 140200551833775) (lf 1826911) (lf 3326221))) (node (node (node (lf 3556941843) (lf 3391835) (lf 3556941843) (lf 3556941843)) (lf 62125695672361) (lf 110514274869385) (lf 6778593321)) (node (node (lf 10404368998033204142098) (lf 138548666662936) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 66524279136297) (lf 14966972619) (lf 132507192090799)) (node (node (lf 88521357631641) (lf 119860189937736) (lf 88521357631641) (lf 88521357631641)) (lf 68723839311901) (lf 66526426882073) (lf 140203773386943)) (node (lf 101716705222821) (lf 106115691421857) (lf 123710025195735) (lf 3162395))) (node (node (node (lf 47832447000599) (lf 3342701) (lf 47832447000599) (lf 47832447000599)) (lf 1080969475564880040) (lf 12175328513094859710530) (lf 130307900137643)) (node (node (lf 1946378261) (lf 100067638165556) (lf 1946378261) (lf 1946378261)) (lf 106115288719529) (lf 132505178595529) (lf 141303419363565)) (node (node (lf 2886000675) (lf 139652339056726) (lf 2886000675) (lf 2886000675)) (lf 9298023808194401697964) (lf 136903762043033) (lf 141304224686273)) (node (lf 102815948431523) (lf 9445602264933327044768) (lf 8265145767599913156766) (lf 3309867)))) (node (node (node (node (lf 630813) (lf 3375425) (lf 630813) (lf 630813)) (lf 15906250925) (lf 6778626117) (lf 8302034753247350751392)) (node (node (lf 31337759301653) (lf 3219847) (lf 31337759301653) (lf 31337759301653)) (lf 11363464594523139899412) (lf 7315529805) (lf 132507057873125)) (node (node (lf 4228128799) (lf 1490998) (lf 4228128799) (lf 4228128799)) (lf 34638576115755) (lf 186922882973764) (lf 1876149)) (node (node (lf 125905692598437) (lf 138553766936676) (lf 125905692598437) (lf 125905692598437)) (lf 106115691405471) (lf 122060489179290) (lf 3482023))) (node (node (node (lf 3422724115) (lf 3342673) (lf 3422724115) (lf 3422724115)) (lf 11879702695) (lf 113263121064130) (lf 7315693605)) (node (node (lf 119309428007049) (lf 100065759117336) (lf 119309428007049) (lf 119309428007049)) (lf 101167352037526) (lf 6376005711) (lf 9298240007368015970476)) (node (node (lf 14966841503) (lf 109964048269376) (lf 14966841503) (lf 14966841503)) (lf 1548349) (lf 999917878962077846) (lf 16980484285)) (node (lf 1384489) (lf 9371810785588483047582) (lf 53332690034719) (lf 3260687))) (node (node (node (lf 3557007381) (lf 3342687) (lf 3557007381) (lf 3557007381)) (lf 11216124835161333678124) (lf 972891882211819716) (lf 8120770601)) (node (node (lf 120407060603027) (lf 102265856147496) (lf 120407060603027) (lf 120407060603027)) (lf 66524816023605) (lf 16040845519) (lf 140203773485231)) (node (node (lf 106113677893785) (lf 131954818023496) (lf 106113677893785) (lf 106113677893785)) (lf 106115557187765) (lf 8120901705) (lf 1153061708313116862)) (node (lf 6789194545579406164104) (lf 106115691323553) (lf 123710025162959) (lf 3490077))) (node (node (node (lf 10256777031044749778962) (lf 3457393) (lf 10256777031044749778962) (lf 10256777031044749778962)) (lf 3557187619) (lf 120410282221763) (lf 1071986469458493610)) (node (node (lf 4093878293) (lf 117659824472116) (lf 4093878293) (lf 4093878293)) (lf 136901614297257) (lf 132506252353741) (lf 141303419347121)) (node (node (lf 11208532131) (lf 128657491050586) (lf 11208532131) (lf 11208532131)) (lf 9298023808193998979228) (lf 136903761928345) (lf 141303956119745)) (node (lf 129205167055019) (lf 5033730115) (lf 1843297) (lf 3424565))))))
set_option maxRecDepth 524288 in
private def p2444153 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x20b644e882c96d3279c3a58b67870a244a5b2c8a710ca1cdc07e86048b5b0e542e9874c8aab01dc2aa85308b5716ac2d6802a83b7076c23445c18b82182425e852c87b30f9c1ec82ba96c7151457f4b61874a021c15e4b5f926a0d0c4a54b5d895e140a5adc28316b30e0c1584885910a1c4a225c44b0892180a5abcac9132d2d5636d83b30eb52d4e13286db0e152c0e2ac850d16052d461dc875c969f09f413d8910969b0ee42fa875c961318a44d14a05940a2c2442547b9913a1ee25a5c40d091d2d263898b090a592d1e3b0875907421e2243cc89d10f12d16018807d0f7e21ec3e74b4384fa0a625a0c8a70e712cfe349841d167b1ccc59dca8d0a3d211644a88448fa722543e94b3984f62a8c16388a710120aca412c007009a209259bc30d07dd2c5e2a68b16955f1b143a5487f910221fa51fcaaf0a3d211e4238a3f05352cd61c2874a8f7b1ef40184a85950a1812433c86910cd2cce344873296631a143834b2f86921cda596c3b10eb52cae554873696531ccc593caa90e912c9630287371647297c4314b2184f60a621e3c3c70c091e762b4879c963f1b143a44b1d8dce19ea417c82f00612c1e2ae8b069637017414e4b198ab22c5e2768602962b22d4404c89510112c4e2b18b1180ba210e4218520961f022c17c80c8961b022c0644b0b8ac60ba43934b09909a2294442479d85d2053c39386050f3a224a583c14f0c092c1653e888e909701dc29747a5908201dc3d2884b0a5d2bee57d829a9607107428f4b018d8a1c1a57fc50b0a3d2bf62dc860295f729f43fd4af98d8e1d2257bc50b0a412096247859e8f471e8c4124af58b861d22579c50b0a422a3439c4af185de0fe2577c077100b0e0c15947d1900a22c43e84aed8d161cd2502c2830e25113e298844f01491e3e44f878e8f231e4420c8a0493f327e40184aeb84f60aca23ac6710cde126c23a405980b20a6a574c2df04fa0d0414c47ad8f5a008a573c5b70c452b961a982df15c71cdc570ca610e4d2b7e2858add80ba14823c6c2e50e4d1e2e3c6878a95b71a2c39949d793ae211243ec05d053511ce01886d10f82217443e447188e611c44f94833913a20ca1bcc40d094a10b21bbc379004a0dda548c4ff152129261ba8a4895b30bdc15d4ad78eb21d741d58a2e95ab12d401585ad0d812b4e258842895a32b444ac856f12a92b462b9857912d12b3e258842c959b23b44ae865d13492b2e170800f01512b264ae865711d92b1e29d84590a812b16097813b07e928062d48a0095871364266870a95830e9c3ae4abf8af6189255ec26f07e12aee16f872695731c341218702956f065c55ac1b103c92ace0d982be9563177c21d853e955f28f44484aad8e9a2aae3998aa9915e2282553c6d3144d2a962e18aa095470d4c39b4aa1870e1d3254fc895109d29f6458884a903300c41cb87bf10f6206225fc4bf14f92a761818a6694a30c0c5284a9b860609bc1f747c390be1e6601887990f852a661a4832495032a042934a97881610fa54ac0e906791ace359802a9527275439b46b78d6e1c32548c6b30e1929de35b8a76951f0e9c52a49d593aa1ffa546c9d510892a2e1cd82bc95130ec419b4a878b861d32542c8af10c12a0e125803895032114305879d8f3a21923d0c8470e6e1e844554a7f8ffa208253ec4c10e911ff645287fc94f715b429d4a798bae14ea436c8a510d929de35c802a8fab21a43ea4a758f3a224a539c7f90faf22743eb4a71912622544114a6f827e0efa536c74d09961d2a535c03101ae1eec3ecc89f0fb129a629684c90e91299e13783f68fe30d0c39b479f8f3e1fc2532c5e90912167a531c365066d29864488a5f914a228a52ec8910f371e6c451873694b70e844f44a598b7a1d3252bc5b70a75295617782bc94a715b4280862494a309bc1fc4a4f85fe0afa525c3410645200e3d188029087292c4214a4d8ffa292e3cd88910e4d29261b9802a948f28dc3934a458f42211a521c29d1483211c51fc869100128f6452884294770c0c0d081e094731d2c51bc88f115f22c44574a358bd61502406c7a5101920be3de888d105d286e50d87fc8feb1f7443d87f4946709f41a4829894630ffc24c8475084220cc44e8828945f13745144a2d84021a0a515c6290d1619b2438c8b110e128a61278038944f1da43ac4a258c9a263a511c4a90b39288636c8a1f8ec61d6250ec71b0e2a270a50dc8a511212866465805d1201285e1da85f50ec12856074859a942701dc1594a118a42280e501884a941f12d433d4a0d8a8614e44df4a0b8f361ff414d4a098ec6281e369875a940b1e3c0014a038f4a21024f8c003032227c2500c5a7005527fe1d9833c93fb19f43418225095200aa4fdc24b030927e63dd89f780461e443d7478b8f16000a4fac48b0d0127ce00189f180461e2c44e87ac93df22c440246af8f72227441d46ad8d5e1ab401549ed891227ae2f7859693d30d7c19b49e7871a1d2a4f2c69313c70d4c39a49e1883a25624efc43713bb121420849db800600c43c7889f0f7527663dd803093af1ccc4eac79d114d274e206867a93a3022c29e49cf85a61c9a4e6c2d3123d272e16f8912939327244b4856512a927262a7855312b1271e4e2891305be23da4e2c2cd05a623ea4e1c9a7132e19344d249bf937e27062ad854912d126fe4b985451321) (q (ReplayFast.packedGroup 6 0x195438d899684bf156c0e6cc4302a21812008c27d0ab61c9c44887fd053a017402b884918562264433888f115e225c3cf880f0e961d342e485c718b2312c3dc89d90f4e1f843fc87ad0fb2054406b860b0656139c27581770022097c0e64c59846208d411c81cd0656035c32f87db0f56004262bc0cd0b35312e2ad8727112228f46254c518ab61c9c44788af0e9a171c2e4874b11221ff4615880f147a062413e8c4918a2143c28f8c5588062152628c7950f261f743de80d718a1314e38d899c98a308d41954c4f867e03341924c4d8ab61c9c44887fd1856223c4578a3d0e921d2c2e485c7071e312e3dc87bd0f5a105c624879296d3156c39388910ffa2124615889910ce28f413e874b16d20e3c3dc87bd0fc21eb420b8c490f26062414e805d11860544045860b0a76139c2ba893e9893144402b8842882f143c20b851e97eb0acc5cf8bf500fd311e60d8922988b23543938891101e0c94535832298871f843dc8c41897e180a61fc55b0e4d30f661781f0987719444d247f581ae1fd40f84c398c5225ba61bc31105f622fa61ac41d0a4d30ce0e286f4986315cc2344c2f8a1e18bc3df4a7f80ba2f0453f829a985b142c2974c2b84fa0d1c614c05f0535309e09983f48cdf19bc24d8670984b1f643f981f1065200f406b4c2382a2181a535c23514d53046171884984fa304218dc50d04fa0b8402e8add1082212441388030b160c6c14d4c2185c2290e02e8a4315b9307e25d8476983b143c288878a95bb157456e4c1b811614ea28cc62f0a32215260cc1510c15305e2738602982b096c1e64c1381160af2608c345031a0a6228dc51b0a3203444ed4c018a8a142c45a88b7108a2a7c60087be981f0b8c3934c0d8f4622e2605c38d056530263628702980f0e441c789f8980b01cc15e4c0381a627ca417c38f0e92132441784349803219c296882d0c052ffe32a88ec905b101c25e851f089212744164bfd8e2a23ca5fdc27d10a92fe63168bf0905b1084414882d08692fde1c78b4497eb1f343de4bef8c5a18ac28f8af7083a015c5f74bf382a21e5c3f2483782a211dc41b87e497e3130c5f7c435000620c25f6c41f0a3d2f963158be497d71f840a84be98a1a180c30284bf0f661f940a880f501f6162c290884510b12f9e1ba8a7697cb18b44ed4be38a2614ba5f0cbe105ce0b7c46d4be191c20b8c47d4bdf97be0b5c17188f697bf236c16688dc90f70d0443d4bdd97ba2f7c4bc85cb12d12f7e2de85c312cd2f764ca89770b72261a5edc28305612f662f985f50071134626884db08cd2f5e1c1834307992f5647086511299052e10086bc828b26444d988d50c0a180c0a5814517a713ac27289f888bb11743834bd1849209340c24bcf924624e445289ba979b08045d3867c97972e9c33d4bc9806e135c341885d04052d9e26d844494c7025429e48b194c622c2579c385071a244a531c74d114a2d9a458c9291542244244ac895135a1a2c4cd48a5871a1d3244fc0330dcd227601985fa911304f404b45519112154244ac6890d262662446c9890ad22332444c88912d2155c465488b81220af2444c54f0ad2231a443c693120515464c889730aa22352442c67b10ba1b0a42dc18110b5220e0c78a3290f709f416d818f053121ae1c182cf079921a6245841090bb19ec10c868290b708540d148578a8a2bca40ec39b14c5008e40e802280072074001403190ba00c23f3c85d0fcd1ece43d87b28f2f21ec3cb479590f61e5241bc87b106d1e4e44687928fdb22343f647cd911a1f323d5c88d0f5518ce44f8632906b227c41a47f3913e1fca40bc89d102d1fbe44e87ee8f9322743e447bf912a1efa42ac8a5110921464528856901f229440747b791621eda413c8b110a905f6413817c9027209c409410190d204023f4c86910b51f7e43488508e27222c38947c191121c4a3dfc8870e251ede44187128c6721ac319417d8fd205f2080c7df020100c63e080308f671efc01840238f6e008a3d8c7b100451e5e3d9802280071e5c00147958f2a000a3c9c79300052f1e1898b8896ff0c4c5bf4b6185f22d825e2c65b134d2aee2a78aba970b08545c24b4b894a2d2a5e1c197033a08125e0c14f05ba0f3a5dfc1150b6a2ef6014837e977700540644bb9891219ea5dbc15f07f12ed626f84d10e152ece38284d30e19220600a846690eb220443a48a391461c9a5d8c01501952ebe14c87ff912a1ffa439c8a510e51eee08183f28f5f2e8436680310f76227c3d787330d221a3c0114bad884a10425d5c4270c95228e4518890975304e419b4ba78d461a9401547b98f7200c25d2c21904092e8e2f0875c97430d6c39b4b9f847608e41584b9d872a2e6e2e4874c8f6b008c42e87b49733172c289852c972f044c30f4b958d121cd230dc61b0e192e4e38284af0e152e4609983f6971f297c4264b8d95522cca3c7c78f00052e2e0ff8334909f2254427852e971315fc3974b87809604140374b85830206a25c1c01501812e060c1833496ff00542bf80c896fb0ad40c381ad03c1228e45288a30e692dee2b9872e8d5f1abc0184b7984020cd25bbc4390a792dd62f5876096e704b4081816896e3040c19b4b6f8efe1cba5b6c4f508cd2dae243841093fb1e04280870a9127224c44a88b50e911af619e8335020e27f2359c6b50d651aee35d80290d79) (ReplayFast.packedGroup 6 0xb8c17084971192246c4c88979119523266488919130623244bccb431909125e3d382e105c60b24095827d06560e441c7849712f2246c4c888cb1686143459788a711421efc41388af0b12162c3a484c501a627646338c70892f1e9c17082db05c60b24162812b06560e3c1c8838106321cc424b8b2f114e22844558827115e219c5f585bd0e9216f4422839104fa14343df85890b1613143348409019e316c41bc51f0c0a180c24e883697d724644a188c9168631b42a28c1312cd2d0e2db8c4717b9125e1c7839104fa260c28685bd165e229c45088ab0f7e209c45788670b12162c3a484c50cd2102406787990f6620e43f2847702a2125c30347a7825609f419583490f4e23a447385bd19222cbc1c8838f114e22843ff8827115e2d0c14d874913b7143402b87bf0b1205d44ed47a7931604ac3d3832a9177310430287b901f62faa3d3c27d069222ec6488b2f1142203445783230e961d3453682350b921e9a648c5bd1909323e554874c917722ec1c2838f072209f41a48b2f114e228445587ff104e22bc4338c2b10920a6c441805d191216f428687490b121efc26286690812323c23b80231071323e24b8607191b0544645c7b90fc1322638b897a91770e3c1c8827d069222ec597855b114e22844c187ff104e22bc2de850d16860a6c3a485890f7e062402b89db898a10244ed47cd82461f32643c5690f193176455853390ce1812022c5330a5a011403e4c1193ee31044ec481b831a0a7a3f3c1c7053d11be1c7839104fa0d242e387470f7a27643c989f7184a11bc347862f0cd905ce1c2838f072205ca3edc18913e5145e28b80410a5d05ce39388910ffa21244fb89d90b8e05ca3e6c27d10920a6c3cb803d0fba035a0b9c8b510ca1f8c0b989d8873329346084173897e0544304412b8b0e09f4195834902e6265447a8b2f114e22844558845153e2034433879f05920b8c16d82e1124e26ec4a988d918ba25dc2a2850b16c62bdc63487bf0806017c0958325064605ec3c987db01ae171408d8604825715141cc812b0b83047c30243998a8a2bdc02f8b63080631a4285827d073208cc19480d70fb61f5c3e687930fc201f431681510a6220b430543998732206c3f3803102a217023cfcb2f114e29d43ff8c3f110626ec38b89a082e70cac3cf81731315321663f874c990709f445388a10ffe1efc4068325064605ec33581f1003a063406b8057053d32063d38a6d18ff31ac45947a786921ecc3ee8b2f04fa229c45087ff101a31ec19241738b0e09f41a48b2f114e22843ff880d115e0c94191874b0e9a08d42e485c70f4e05cc2a187b30fba31ec162872e98fb311c4a04173965e2284457874d0b8e17243a5834904fa20341918235064a229c3ff88450b0e31a43d989d90fba035c02f829f0a4205cc2874c7980be0a7a623c57718351e9e2e385c90b6e2cbc4538a750ffe21142c3827d0692311c47887b913b2156c61f87eb0fb231a45ef80d70f4e007402f8635053e05cc0c94c47965e229c3ff8587069231e42a189bf0ab6157446a89d90fb231ec1648c4698f709f4615829b00ae035a63ccb2f114e1ffc422827d069227643ec8c6901ae017c63bc29f0a4206242874c698a22015c29048bb965e229c42288ab10ce228445787ff04fa0d245a18c2b10920a6c0c4805718d11e7e195879f1176262a63ac05d17120a6a638c71713112e2640188ad165d29a62e88a688993132429648bb870a0e3c1c6839106922cbc45388a1115621143ff8a9f115e219c5c488dd11c231c463a85450aba239462e88ba98eb1c8c13e8c410f72276440582ed00ba2b7414f850f03161c5c4754c71870a23841c688dd05f60e3c1c8827d168630ac14d805700ba22ec638854518ba2392638c8af18e2062c0c88c68971331d41628b8918b7150c3974b8998ea0b841628b2f1156219c45088af114e1ffc1c2838f072209f41a48c4117121ee43f08717119a063c32b829f118a017c0a886050b862dec4634b89914222bc45588671882229c54f87ff108a0e3413e8c71031e195c14f80571712170c2858bf70a5d2e2662d8b8912a931c663885c30a16180c296882d0f6d31d659788ab10ce228445788a70ffe21141c2838f071a0e4413e834911062d0c61588490536062402b805d18d2150c2a28c7318b21c5c4a34c738e2e233262ccc370e2e25ac62c891c98e31c5c397857712d51e7e476879f131531be4488c6b94be2cba3cfc79f18d531b630287490c06050c26083f307ee1ee410e87e106fa03cc0a84c6b965e22ac43388a1115e229c53a87ff108a0e141c7838d07220e0413e8349168630ac424829b0312015c02e8c3f12462354634894f09cf0be42734c6998c231062e38c40882f156c3dc89d9082e143c421441780b601543d684170f1d319e316862b0f1d31962e18c2c86570cac4d44c6395ba143e28785110f1d31863dc87bd0f26105c3d64c5f8306080a5fbc39117ed295e40388b305661d340398a5698bb0c442bb8c5898b715dc3974c5996c2022c29d82bd0bd231361d18038989731445744c438ab61c9c44887fd109230ac44c8867111e22bc0c48c51189a0e441c7874704bd29fe1a08a7e91c7142c4bb489792a60e0c49347a791d60b9445d85b70b862394045853b0aea194c471479f85c6269a273cc13137d0cae38a88ed134e))) (q (q (ReplayFast.packedGroup 6 0x100c28f434584fa2cbc450880d06920e4402f85c709761f642de805701ae0ca41c787b30fca229c4558867115221d41c2846f12f205ec28e87be863724844698c4712e1073613e83490b7a28cc14d88491856062402b846e82a3275414d401d9686220c59788ab10ce22844578749114e1ffc1c2838f0722054400e8021068a22ec2ac81cd0f32323441f86070dde13c20e6c6c91349054659788ab10ce2284457827d0692229c3ff815100be1f9a0a8c74904fa0d243ff8385071e0e440e6831b031e0a7c02b851d0f7e319c3f184bb02a21304303431b97b60c6c5e74883965e2284457874904fa0d2445387ff104e20341c78391110628cc14d88490312276c1a4827d0ffe0a6c02f874904fa0d241c7839100ae2f6c25d8c25185e1e3a5edc6c9179f1c5c4cd4b43869209f41708c748f9b28cc3e68b428a2b1454296482f8e9a0e44452882f17ee14d25e0cb2f1646180a5b4c01d04fa03ec07a829f16870ca40c481f0906f0b7441b4b11802229ae38a89a893cf142c296431b8f661f9418d481b870a1d321a2c27d068a206a4c3c4d5091d105e20b8596802300444d348e18f1e12ea008c98b0022208e17188ec80230044405cc6f187d00464c58011134e22d453a88ed0ab6303a3f0c9af0c5226723cfc341178113ae067858a882f04e42ce431b97a6308a12fc1b7057505ce32d8970802300444c5414584fa0a6c192832300ae0494535401184fa03440b980110e9a1d241c8838f070a051447988e711e22384286855b0eee23bc57c86c9097620d420b82e51621051612f874d0636051212fc25f134d105e2868be910ca218c42287bf10a2147c2c48403093211da12fc55b04bd00462de85c90b8e239c4c289830ab6105c1cc8c0f1192004444c838f070a219c3d989430fca1ddc0a8898117a6182a273c7f303e1063620784d5087d05ce2c380d1063206340b988a5179e23742ad814504bd05ce13e85c90b8e170c0b988f111ba156c5ef8727071a279c6248891111e28f43fe89ef17ea2f6c5cf805d15ba276414e81710a1d05ce0b98587082e248c1c68822882f171c2e48417071e202a0b9c587134e156c464817300230b8c2ad8c0f11221ff4625801082e70b8c607889910ce29d42e385c9071a0e3c1c28af3124a1ddc3dc817312421f842758c18831b161c13e80d109ce1e7c3a68391071e0e140a288f311e22384172855b0f1a01743bb8891113223bc3fe886718560a6c301834517a50516170874d070a0e3c1c8874904fa261c4dc894f0eee26cc36484bb0fb205141a2818d109230843fd85110a1e20340f68329003a035a0a2c2e10aba017404d814510ca21143ff8c6314ff062414e49878aba1e3420b889910ce31023cfc79f11d9016613e834700b11e7e3cf8822906f09f453f48238b0e269c405c05d0aba0b8413e878d11221ff4628829c8f3f0e141c785c70b92208c20bc05d0aba0b8413e878d0732224451e87fd053a062420b44e791da1e7c3a683850702139c12f89a68f4f07ac33e425f8e9a0e141c783911192303c44c886704bd1e7e2db80d10f4e1e7c405874a8f4f150c2ad87a7137d202e4058a75181e26e43ff883710f6314a41bc80b14ea303c411c9b9129e1ddc5e289b29017170c2db827d1022202c1a388c9064a23544b980cd0116167c29d8541081e13542ba843e9017171c2e4858704fa202c46a82e3189200441a08c449017219441188110b8e17242c3827d10160d0416d83cd064a09544ec87d901ae31ec5208c689017170c2c3880b002225ca405c5c70b9216dc2c3808b0a7615d400889b9129e25843bb89b30d9613b43dc883680230b8c62180108f3f0e041c284e7130e202c3cf498794ea23a660789a689cf156c4a784e711a9202e2e188c911aa202c4b948c985c61c9c50d8c2a90170e0460982c505f2202a3cfc8650b861e7c01088c912e627041718172919316dc47485b707322354045853b0aea23221ccc2e3073123264328385071e171c2e487b90fc2054430588c905c626e44b084ed13661ddc4a748c9804205cc4d3479f870a0e3c2e185c70b921e7c4ba8973138225043bb87b9119225c24bccbd318311e7e2db879f11d3150c2ad87a78a76022c46a479f870a0e3c2e385c90f4e0b1440582f90f3e1ee4464cbd3106f1f8460c480b8e8e0e142e385c90b6e2da44a747a7870a0e3c1c085c70b921ee43f081510c162f4c609879f91ae230c3bb88d289770e441c789d881a3034448244978506302a195c5690e4d0bb63a6838f07221cdc399860318820d2c24f89f881a7229c45088270b1616240698321098a2f943df42c98946140a095c343029e0f3a068c32b069209f409582ed11ea261c59788a1101a12ec19280cf01a60344164446d88da1622164cb2f1156219c4508827114e21144c3899504fa1e7c28682c505920b8c16d82e10f7e249c4dd88d91686162462d8496897723d41c08b2f1156219c4508827114e21144c3899504fa1e7c28682c505920b8c16d82e10f7e249c4dd88d9168616242c580cf01a6034424b8545182625da24bc4090c0a180c0a884bb0fc220dc318878a85db04ac18c832b0e621e9c24b88e911ce3244597838107220e341c78385114e228445588e1108a209c45788670b7a1d24162850d15ba162463684c50ab61ee440582ec892f1e9c095832b0592) (ReplayFast.packedGroup 6 0xb8c6078891111e1ff453e829905360624028802f00ae235c2bd857102ca0be400d896312ea03042858073185a14c42e8843311c101164d38775067e150c1c2838d072209f41718c0f07321954448888f0ffa29f414c829b0312232402e80570e36251c4668373149215ec2b881650b56125427f895b12d6188c3d685b70089071e2e68748806326a44d387750a860e141c68391070209f42ff82e3181e224444c8a3d0ffa1f5446486550e36034c02e803080eb003c00889a7070a0e341c0827d06320b8c03a833f005e071c492895111ae1e040e5c16505f20fdc10e837d022a044431380cb0a02006a0e3c27d05c60cfc0178655070a1c6c3ba8947119a0dcc52481650b56034627f862680eb0b8c1c2838d070209f403a8655005e03443ba871b01a7251c48e88bb119901d61718385071a0e441c0827d0bfe0d1c03a80d10ac601746078891113228f43fe87d500630a740c4805d0ac6312456f88430a1e00c203ac3850caa0e043ba871b128e01d439e80d280eb1dd43a18a7702c601d2080c50d0b15034e2d5826d07ea185c38640d1924a254446b878111750206136870880eb0fd4380862680631f2c3f1808102aa028a007c00f11d900be2b1805d0f1a286c14d402d8a9230b2010c5490a1614bc5828726801f276c00887e701a6003c0108651005a0b84391834904fa17fc59788a71142211440688af06460c944bc874b14da049436381ed13b21ee42e5850d10a61efc0bd86330806147c32e856a805b0d2413e802d00622cba016c02d005e17346404031914e22843ff880d115e28cc4248323064a25e43a58189024a0342010c00f01a617fc010857d0af200c4170865d118900c62a1803117120e3c1c8834904fa30ac519829b1092062402b8b2f151a3182018c5d100e90086069800f0ca20d2459788a70ffe2284457880d115221fc4558031071e1c8c2ff80210d2a1a5c34481c70b9a12ec60387f300be2da40678100838f17fc3918031165e229c454887f1142203445780210d2e1a543ff82e10b6e072c2e881c683970e341c28c7303962bcc60d8940839731cc62c8c88804321141708747071e0e440e584bf0f7220ec42980210b9614340f8849d09d215ac28f402187220e3c3cc885f0f7a09f41a484bb108a175428587bf04ae12740108525185e18c402b879284af0e3c1c887b9107607c632e84ee8043008437a40318e8e0e3c391834904fa17fc59788a7115222843ff887f101a22bc0e68c2b14660a6c424818900ae00c461986950d12301c2e68256806321141c78391097e12ec3dc8c0718c21e3c42984e9185e15ac2e58c24801f034c00781f10afa234c170803083e300c416d82e1129a1f0c4694031869209f459788a711421ffc40688af14660a6c4248323064a1d2c536818900ae049411a87bd00621e4c3fb8c3c801f20fc2a1857d0ade15e4469897112be003c4538b2e81a7034c2a1857d0ade15e40f88c8504fa0d2459788a711421ffc45781cd105e231a0f8c34904fa234c4b8895f039a017428587fb100229f4522852d089a148a069cc85109e2cbc45088af0e921b2457c873103e21434450827d0f6e209c2c4840908d622bc3a486c5071e0e444ec80d3106a11dc38b8495110a26620f8c651165e228445788a70ffe07c417082c5071a1f3438b8947119a25ec0b2840718b107c61c78391069209f459788a711421ffc4068827115e28cc14d88490e922be40c486c913b21fcc0f8832901ee00f44fb8c250f1e146c236484f990a20fe1c683851242253417d8b6e838f301c0e3883e8deb1f6413e801f093a149402b8c2501ae05ec19441cb83961bd2417cb890a160e343a48af90d922c445978057114e2fdc427453598de303a203c50b04fa1d2457c86c91622014402b80cb17ee006c2238b2f114e2a7c3df8535080e20ba588c4bb069209f414f8189031e2cbc45388450f7e1494201863295a3228441385889027204c45649db93b62c445fe487d948a1f023edc2dd10f91f0e3bf841b86221cba03ac65d15a101663e185d4801f003c285805d05c209f442287d30ffe1efc29180a5053a0164424841b080601d43ed47cd85b61f32588c9db0e2a2c4438b8651133d2f16318879296231c544da49db8fce23b24eac5e30bbe00e24bcc38f0d961d2a45dc16505f20fca441c6290f6d20fe13e834718f11f361c287cd181a1d323f3cbc513491f361a08c148f9321ec4bd47b580ba148a3d5ca5f0fe11bbe1a687368c030d2c28ec6970e69139e2ba8c1a8023241400889aa89833174597446f8f561ec21a2c50d0a3d01fe2198514808b1f243c58433008900ee01d807e8637322c0a940118022262a12bc7b50fee0d2413e87cc81a3276436384e680230044476401d94be201a008cb110022034400e8c91069232142e485c7165e2284457874b03db09f4450880d064608d419288a70ffe00c43d989d90fee1f7464185110a1e035c0c48c78803b0d2413e838107220e3c1c2801d15e62cbc45388a1115621143ff88af10ce073446181ed188212ec63b88bb0b6e170c63e41ed860215146098940839b0b8443e401d8efa00745a1838d0b6e16f42e1831b04fa0d2459788a70ffe228440688a910ea21fc42287470b8e0e3c1c884bb0f7a1f640e687e700ae017c06b8329068a1a5c12b81ed0dea143c3c986010f7e)) (q (ReplayFast.packedGroup 6 0x33661c0833f19af2cac3a54b2396461cca66ac5c30a1614b45c78732841f083c12e4c7d85ba31f2632c54518c9334e0bf81a4824f1d34093852e8ddb210442288af114e1d24376873286af0d5c39b4cd18b121ccc664c46b1991333e31d8420999b060c19e46cb8d960e4c3a54ccb80ba0a82264c4cb099129a653e88af14d13326342867a998f2a8c662ca8d10d5330e1a187349983122c2cb425b84b60f5265fc0e906752cf63448b3c997b31441e74cbb81d2167253fc27f14fd32e606580c900920262203c467080e11a265bc39b196e04144f44cb78e3e00941cd82ef05560aec19a83370306040c0d281cf07dd32d613787048cdb1a1c3364cb384021a024fdc36706d200aa339c673044627ec35e434d8e661cdc34a834d0f5930de1828c37073223da633c5ed01ca166a40bc4b5022a00aa3d9c8510b1204043a684c5024600f407b823b0f661ef44ec87dd0f26319c06a828910a90e5e1a48359072e205c3d64cb18bea32be1d5875c995b0ea43ad4cab8eee32a6137870c994f1d2c536812104622762652c5010f02189a651c02310ee1a72650c27b058e0ac228ac14d0c090ff61fe8514992f01740a78c970152318c3d48012993f172c3a444a5894a123264ec10701d5326e10a82029933043c0b4441f8b86180a0e6c41f08320732263c531098e14ba64bc18b04fe0a7264ac7630eb5324e09a80968df31be43114191869e06441504c8f81260b0a610c1b9049a3082644c5131911322e12987069913172c2974c858d8a19f2641c143170532062bc872e98fb2f3c3888adc98f7172c3a64c798ec61d7263bc5130b7214ba63ac4890daa19ea639c59709be19ea638c6dd0bde1d82637c2a104fe06fc0c94121823e04843a64c6d848209d2630c05d10d5317617c808b1515316e045857114f131661d8876098a7092c0dc4c5194be2082625c073151508de3b8822d874e1d6a0bcc237045905c60bc8171053108b611683cc850f0a1c2888854988b1c9c621cc3d11212b9e0a18ae6987b297c3994c358a96212a106c34f053208341e64c338da61e22617c1ff06793096612889098532084612ca5f1545308e2af87269843091433e4c1983fe1a0a60ac24f077d27fe0ff89fe981f0d4c3cd880698170d4c1c3827b058e22d445c8c098ffe20243d18299056207045fb4bfd8b96323c5514bf786a60f325f5c351185129c63938a71079d2fa63a68a6d00b100be1a9802e97cb0dfc19b4bdf94c2273a5edc27b058e2f3e1a98adf80ba0a6c3ff8801914e2a8a227c50b0a960174236829b0ff6200453e87d5089d29161a9805d0a960a6c4008a4515bd1f462b08c348f4b14342a58adf0b961e92052c0a50fa20ad25c4c77d0e5d2dbe0a8873496d31b343dc4395872a0acc094874c968700f406a451d86b21472401c24d03791c4e3e08713148a200c291864105392c462de874d0b160e040668336957b1ddc55e4b058a921c9a57dc6990e652b860b2830d019528ce3df8b4094171b043814a0395c22cba4f8c8a714ea30fa0c4c50d031117062e285c0902b0b34405435d8f2e20541ae48e981ce23a42cf49db81ce166a474c6790679062602e818891c31edc44748c986be0cd245dc391173521fe172802e90d71434290485f8a922bda429c7650eb1213e07f8af6909315d429d48478d92171c3a4483f8bb61d72417c34911451fde0da83a305811fce0c8834f05311f9e1c98b9f0e9518ee52f8733147a215431d851e8f9b140423447c38bca28823dac62b0c5a1e2a39ec25b10d51bd6285854b00ba2bec425465d87421db43ae4633883e10644f945d58f6e22822e6c5450a16212c5018adc8ad70304099816a8a6b1aac354802a8a37009c01286c089df143456e44e98a16152c3da446d8a16152c02e88470a4510ce2808466880f102c22244038a02189a1ccc54b15bd0dce5058806868f0cdc10b833c865304cc0b3425787620cd20f8c59b0b3e0454253802a83db18b413f87be839b062c4f841cb8c5a09fc42a418986920a6c520852081a704d404a4075856608dc15a405380a60a0414d4045802a1192018c031008a034c4d34045801e004418c80310e6201d41bb8781071a0e0402281cb0caa062449141cb808a003c008831900621cc403a83770f020e341c0891d031306240e581f083132d0c0184045801e004418c80310e6201d41bb8781071a0e0402281891246072c46a4189808a003c008831900621cc403a83770f020e341c081cd0036197c48a818911890736007801106321cc41bb87810a022cbc45088af119e05943138625022a16dc1be87490d6a30220c4c2f902ca0fdc065821d02220df203ac031001e004403a8b43070a0e341c0818901a7150c29a407580620e141c68381001e004403a8b4301a619540c440d3928e1e040694075870a0e341c0800f0022011403a8189929e1e040c44075870a0e341c0800f0022073432f893f0f0201d20e6c385129200c41c68381001e00443c081cd1176247a0e6c01703d901160188349070a003c13e801101360b8401781cd129e005c0f689610ac201120f8c8d50caa23320f6c7810a0211a432384270e061c34362826d0056058c31285b7164e2cba0c4c9231176235203ac91511762312022c803113623a2018ca6b070a0e34007827d002201d42a18031067e011449289511372) (ReplayFast.packedGroup 6 0x273a6c5c6ad0cf9362629c85410aea025237cc6f70df1361e2a186eb0e4625243938d8585be360e4828d818e3e270a6bfc4d91afb167c51a85971af704242494d79809202525d4c13f175135de340867b0492080a6bac247040535ce1878b889ae31354207848c9adf002424382049adb120c01585a501b6166a6b5c091058535a60cc8bd0892704d42494d678c421bf430f4d65827604dc6b285408fd704fc3f54d65831a167a6b1c0e10675358613789fc8fdf0b6447b47eb826e166a1aac7ef0fd509661aa82590799357e0b286249abb1eac4484b43887600e2092c58d0b1204945a14d5b8db21d626acc8a7108a2bfa6abc13b009d2c8e385870509c61a1459186029aab101c6a9c1dd002d35461898bb0859313341644b3f8a16151c59f4d4f85f6353609e813f057914ce2ae814f0a65352e3078163174e1c2256cc1b515b1352639681e69a8f15cc0c64d458ade14e26a1cb2715b535062b9800c9a7f088419a4d3b8916120c07080e9005619cc0054d339552206a68ac8af104e1d343a48589047613142394d098a0215e45c4861d06220c3c00b8cff88d2119c2058ace99db23e414188f699d7129c24748db8ca2236a57ec54515f92fbe38c890496fb142c443c5d50e6512de16382db11b910ae2cf8597021203aa006c7170e2a1c6429c853b08ae10ac6978d311a6613540c6840f08d200343b0813b150633f401c8247048212dc0428015001606140d580290446345424744b78a72103c26a853b08ae1cac38b87150e3212dc00b80d3000a07842cd81a9094e029e01285b4801b1c5438b85390a76115c2158d2f1a6234cc0c68469001a103c26a872b0eda01cc2948a6b0e321d4c67f80330126022409a86e5002e166c24186790b6a0cf40128275014e2df4443890896fb1c5c6758719169e2fbc59788a7108a2df469d8693129933ae49b86931261029e67687d3131633ac47d88f7117a15740a782d1014d33ae5a78bef16fa230c49482cb00ba33aa5bec8090ffe0d4c1638b7d164133fe01c86df0492123c0138029094e0dfc2cd83350927013407544578eba33fc3ac442b94d614e438b87150e321db43958675114e124c2158d0909ba115a249c675115a1e8c453853b00e614e429484d5081e124c2468027005212a41bf8d150ea619e436f898b066a00e404980891a8223ec47b88bd11f20b441c1812a9a2b1d8433e813b048e00e233ac7330cea31b634989031546251a33ac9091546253222bc53b14d61c5c44a8d3f0072022422b442b94d634cc395876d0e2e1c5438c8733114e211421586bb18da34fc33a80391a2a341233ac53b00e614a409d8093011204d43b0867513160cf44828d418ffe21145a78bef1a82230c27789429a830d4c59c82c707060a6c02e88c09a7f1b7c3b08cfb848e1a0a636c53b00e61db438b87191206251c69d8c1b0112247459c83810ec233ec284c6df007110ae38b8997085629ac39988a70e2e341421d84390a0e10b4234871914d61db468287ff08ae306c00a89051292247c4768353031e2c8222bc84514d61db438c8d38885729ac69987150b5e14ec3b687170e3210ac284843908ae31b404487331a7b229c4228d3898db009c38c876d005214ec395871702d6116c25b8005007206a46364d39920a262c4a48c7d119d31b6535872b0eda34f46368a8303be1ccc45388451a7234ee38b87191a76262269eca6b0e561db438b87190ec2090c12681df0e66229c422898b1a7234ee481894718fa233269cc82d134912de01c800b1a72025222dc08500de032a22bc45708b612da69cccfd04bd14262848a97096d10ae68a84cf087a10ac25b4d338a761db438a87190b3e165c09a804d02122efc0758d37087610e469980389a6f1c5c69acd05132d34ce00583b303f60cd2698cd310b3e165c08484ad0b6934c626684a30a0d34be1bc859f0b2e042425885b49a5b022429d4d2b836a0aea694c16b02da042c00a80c69a4f07fc35e4d2585fe0cf40c181b89a4707ac3414d21827a33d268fc3b71a3134762f98d1b8dba1d6268cc6df0eb5345e12786e49a2b17cc689c43b0a7134462bc845e9a1f09ec285805d0a960b2c5098807147a14821b9c373142534362228d0b88ca119c255842c9a031dac6808ba29a131a1433d88949a0f15dc4674d0592ba193c4d24d038482079a680c56f0bc214ec3ac853919ff04ec5174cfd87720edc01c4cfb8be61d743b0872909ba14e267cc01503d133de00a81e699eb093401c4bf1812614ea5f7cbef0a76024c04488f712262f3c45f4bef922e23fc4a082bd010e2f3c463482d8ca223b237ac70f10591b8e2858bee872f0d4c1cb4031851a00c2007c745001d1b8613d86f48b631b8401b86e28b5f16bc01385b0872f0d6c1cb4031837e00c2007c28d001d062613e8188805f0ba401746f585961bd2336c6290cd92f3e16e8bce880b10145f84bf988122fe25e4c4df17911fde17b87f698bf091462f4c9b8302326a069c04d01a5324e0268c9299e71d341c08a5496430b1c5904af98b862be2678c3b1057533be04582f3057d33b6453873293e327c43994ceb86922dba674c05d05960a6a39ec3430e79339e1a48734834b06040d24ce5840219f2671c1b305753386002806e845f0f3c1ea822f04b9337e369877119bb0e843ad42b584f60ad266dc3a715b1)))) (q (q (q (ReplayFast.packedGroup 6 0xdfa768c59f01d207dc0f9800b087a3ace01c80e70b3d37de6fb8eb29d9f253c1a9890a9d6b3ad40dc4ecd95e6225a765cba30c2638fa764c61707e93b1e4838aa31295274e36989d29d8b369c19c4eb5848a3ad2761c55f12b923ce32888f29d7b3af44da4ec18bd217b401c4ebf92c623cc32b899e9d7b258c327899e9d770cd411e83f09d73099c1fa4eb784de0bdc1f74eb5847e089a737c36103e639ba759c94715422472758c1b504a13abe2af895898e7105c6398e6100713aa61318ea89d5b1da45aa4eab9966165474b4ea983620942753c6c70e91392e36d87711c953a960fb81849d47248432888dc9d431b1c5934e9f92920e1c48f4e9d9292269474dc35317293a660a788ce9d2f080419e4e95807206dc7074e9381ce17742cc4e918a9225b2747c9a5167a268a707ce0f0071154e4ae855312d93a36659800a9d1719ec73086e69d1331944b6489d806e2272743c9331d0b003c4824b1d9cc231cc58e487b932e23b44a4887b1209007600e87f09d0725241c1891e907f1dac41f4d339a661fc2740c7f115522cd273fc7371c4a23e455189289cd7389473588f89cfb24dc3f8894c9cf7175c2cb4e799036252273bc037037139d66fc874c9ce701340054e71802224ba44bc897127937e64998385129126ee6fc89ba98e712246394e6f84c2089a0fec1fd030939b624485d90b2d38b633e8cf51c59212e4b6884b119d152e71589730a96235212dc94904b623b2735c353125139a6369875e8f77041c3dd4e678d1220ba732c1b70585398e1f883f5061a2dca024c0490015398633d82490d01397e16682e5117d397649988a5123d396e0fa800b0362061272cc1950309395e49b8b2f1211395601c89cb836a0aec16182fd139533b63b08ced0b2d394e13183f099db13645a5491192520e1c4884b4f969e33b2728c2bb001606dc01c4e4f9322157446a4e4d92760e144a84e4b84ce1c22724cdc50e6e2b6c5af46c7934a1b1c4d148ef916e219c4778b19127d391e2ec84e09c8b1a244a64e4383f21a0261ccc3912d539062f58e3f145e1d6271fc5eb0a7138f670381f91c7719f434084890dcd163e2c7867b09be1b9a713ce251c4e2cba71cc5a5005538de5978e3592122ccc4834e3384fa21fa718cb33126938be127875887b70f6c1ee86249c5b06140054e2b8ac615244634d5f8ee6357a714c975124a243468788d69c4f204c1914e2586920d0c47d4dc592621fc44a34c3b849e3712605c8ed1876265a477c92111de253460589089c47093c33d417182e205e2673c27d19cd38862a085390aee034a70dc53b1c3614e270fc27d06820c9270ec0370775386e0488e19887a002a4e5c04d012d27164e28923058e253a4e2c9c51395385e4d089650c9e26da700c04b1c01225644a87349c2b251c1a989029c2706541134687912a1a1c4cf4e118496383e0fd81849c1b0ecc705c3b500711a1e4d88687136938266ff874c9c0f093c123867c9c0b1e043844e03802224ca700c10501d52726008893a8a9b27244b089730a9a264254cc27d1531042e06380c9021601ba6d7c3a71b5d37de6fb896a9bff262c2e1896c9bfb2c244cb4dfb93662cf44d74df992e6170c4c84df78b8626226facdf50a8a152c4654df592d215744634df38056120c5e54df18cfa1a8c5d38def93f6358a6f6c13b026a0cf26f5c24b077d37a609a804d0131379e3c08d5e81a31e040684de587460fda6f1c6d50dae00e26f0caff0a3e14344b34ddf806600d43724abf8a022afa6eec5130b72153c296408f811e1502601c19d0555033e0678c029bb7017445f4dd98ee21d6a10bc139067a2ea410b820499cf0d246738dd790260c926eac08b0ae214fc5d18759077228ba6e9c7d701a90b0604582f90581325636d8c949ba306d41614dc3877200e20efc26303bd364e6e185f51b25373e0d98c8e9b27364c6e14dcd8ac6157c4624c8f8772323a6e5c353079d372634987329b8f0e6c19b4dc584821c226e1c0910a8131361d28c4c9b831c2c381821f04e136fe271870a9b7b1acc3834dbb891635da6dcc10d02cd11e623c84e1095610426dbc37102d136d632d88ec9b670d0c095879b1041086e0f381e5043609d26d8c2f11a5536be3c487588b03006c2c080c69adb17746b64b698dae09943834b498a162d221e4c6cf16d10f1e17c8a8a878b2d543ad86d900710dbe2a785c306de1cdc1e28b05111e22644578867078e2a1a1e2c5c3078a0f2c5428a8686df170c45388a1115629d44578867160a2a1c1e4860486ab158c3c641c186e20dbc01541af8b36165c0708483005505e61a98179079a0a6410681c1035e0d540c94dad86020bfc00b4dab8eca2e8a6d4cda911860b4c45f4da985d20b6448943298c4e0ca430e41c79122223c52f88af12f236a46d586c9038d36ae1c8834d8c020d326d4c88f115e25e44488a5f0c021d3453685cf069b1ee41a641fd83fa00e26d3c36306c200aa1b5c36d06d600aa44fc035113d369632989549b470ec4678876105860bf44444da187360aea6cfc74b14da11ca5ffcbff132d0d76108835c91c3142c4708b049b3b0cd419b81f901c200aa586c2fd1619366e11081a89b330bf4609405385ba014a6cbc76f174536562f880389b2717cc01c4d918eb633d416145058c42189425685049b1f04541bd4d8d9aba) (ReplayFast.packedGroup 6 0x1ac3bd872f0afa041638c8bef1c4a09f44a48105119d22a63bd883f1dea33f214fc2c70596230a035c9a9126601ac14f8bef069222a454cc8a10e6d22a63b68bef0eba0e043ac880d153203342cf84d91f290a7e4d48719053e01ac4548d411f4e15dc513c9331292241468388ce941717544f248a9853e24cc4d2899712923e44482896d114e09f45e78fb90ffe233c4ae88f510f521d62b98d6500710a7e0358a270db61b145538dfd0ed23bd43ae871914d600e409b813b07560ee42cf859b169e11ac2538fa1081e28d472488a711521efc43a850b12d628ac4b7406b80d6262a0c5c3051f9101ae03589a9132e26943498f91114e211454f88a1115e22ac4338719120a24cc13e8adf06921ffc4d58e03117625e450588cf0aba0174620829f13b2062c6314adf935625b46ff85450a162df42968c410dc5282e2bb8fa711eb15fc00a8d2f1a6211a2082c2dd15bd01ae0358719020a24cc4d489ab129237e479a890504fa2f3c52f88cf188e15dc48f812b858e295a082cfc700d71c647e4898b025601ac3be872f0a861c6449989a91356265c4828e0312da37fc13e850b04de18ec59188b30d8a2bd2035c77d0e5e15cc2cd85971f6e06342a080930926009c01287bb074600e424484d9099a282a025c04b020a01aa095c12b0efa26a44d589491bf23f1c79a88a7108a1c643948bef1a7214ec62380731672247a46ec8f5092e2372683c27d179d04ae7e087191a0e1cbc1628e03062604aa683cbef126626ac4c589491bf23f1c41b8d0698fb2a3463e4fc18e323f047e4c30f1c053f0638c8fc104de380a095c933135226ac4c589491bf2233c79a8c5102553f1e49989a9135637fc69989489f8b0a0c2ea4fc384de3f067df8fc10b693efe25a8fbe9f83045408783f89f7f12b438648db91b6240a7dec9650cae23d2540c90f12ca254c4ca88d9083a13b402e814f1501194632888f49f7721f428f4fb9967e26a27dbc59b0b2e06347104fb58efe0fc27d9c93b137a264c46b8951121a393441b4f879f0e235a7d8c4b50d853ebe14189129f5b1db456042e185c211b27d5c17f00153e9e7d3853a9f5315bc53c8fa78a7206346bd4fa38eb23e8c3ae4fa5944200e27b6cddf1ed93e8e4128d169aff39ec6bf8d7b8b2e35ec2cf4f6980be3da26ebc2830686330c1c18dd69f4313642474f9f90a6168c3b2859709b2345c3ae4e1d806a38727cec2e911791fd61e683cf0456046c3fa4f9b85e6025a7ccc4dd09b23bda7cbc77315813c262b880949caf1dcc6574d7f8c2629e25dcc6dd177135b671c8d6d0b2d209626e8d7e809b0134412859f094e166a6ddc0a7091633047848dba9c6f10ec71f4e319c6e38c472b485d891221726d7cdaf0ec13e561278f8c9f2712244424f91934a3e3e6e48996941f120c5074f8d875600e27c5c26907dd3e2625a85969f0f25d41cc890c9f0b1b6c1d4875e9f070ed4773800a9f0316441a34f0789123dec78389ec9eff1a847034f7d8ec63dc27bdcba718e93de61a18a5f101e330c19186850f4d0f161d883c49eef0edc3ad4f75928e330c4984f7382c6188a539c30d07ed09761d9814b0015035e06b8a7304b93dc6369875898e7122c6394f6f8bd61d627b6c3ab0be21d7a7b5c08500153da602b81cc97d71c445f54f67920215a445e4f6583f232fa7b1c0e900152f4e1c48bd29ec3252416f890488ff11ec23f844483bf06c40ef4f5f859a2baa7aec20103093d6e34a87329eb3230446187f111ad3d5e60a88849eab168427d861c9ea70d941ce8e63066d3d463518f32984f04fc6134f4f9ac603847a6c247066d352e13386d71a9507ce0f983349e97369c1ce83f49e9300140354f4786d61d0a7a2c2f71e87338c445800a9e830d0416f83cc9e7f24bc13e89009e7b369c6ce4295852a148a793c34b1e4d3cee13783030f0207041f84f298d4a3ca21a5c69b06961cd26ddc0091b753ce6186816507f13cde245885c9e6b24cc3f889489e67120c6594d579dce355c01c4f31891631d47708eb29e5f03842cf4def9bde00aa794c36704d607e40ce8226907b20f47944f2d81d23b9c532833d0bda07fc01c4f2b99662de42418da69e53276427881470c0d3ba62458ee89e4f1bbc6034f25907613c2791c1f900553c864488a5f06ad069610a81a49e3f213c39b4f1d8f02059455f4f1b8af63c660968f178206059a78ac5010ada1872789c27b10a93c460488f0f8872002a786cc4d0579286e50d8ae89e1717742cd4f098b3e042429a4f058106002a71dcc211e0a06dc71d4f078212167a642c685102222d4191874b03d63212782c18318413c0e1a4827d06450bae17182eb11793c066d38dc69dff3a7c3a64efd8d8e1d2a77dc36104320cd277cc48f19752e3e5c78aa29def10440054ef58bde356a779c3af075a00e2778c33d04a2039c01c4eef8916104433d84dd1d153bb66598201030a122433e824d0dcd3bae555874a9daf03a476b8a149dd310e42084ee781d228541a383370b3e38e408a84a70b693b961a38ee49d4b0d845c08ea49dcb07c419b49df93be002a5c5ce07171538e62d08e389dc715c46f34ee19c0e3b7269fcd3f03453b7e0c685409dbb1b5c6934eb9873a3ae276dc3590e6d3b662428038814f00a40534eaf8ab63aba76bc59f094e27ec76ac3370676091c1024ed38442)) (q (ReplayFast.packedGroup 6 0x26942a2835315462cfc3498857114e22ac02b805d108a1ffc54f81ed10ce2d8c2e284191ed2000c3ca8b2110621f3c03e8531098e10d23c8c0a71f61195e15e8d25058511463a6874907021b140a5441f92da1c545f78d9508a2195c4d584d70b6e12e437587231efe107c7bd8c7501c21a142ce8bbf066e0e0455689a8883f26a46fe898b1292265c4d1850b083d11464b687151b2a195c3918f7f107a26ac37589a91bfa12e45f7850b1bfe262c4a489971346107e6a1854515461a2c36788a711562df466a81ed10ce0a0420f84510f2120f62448f2f1ef5195e6ca87150e463dfc32b85fb113a2ea409c813d027e2efc19e83470b3a0dfc0138111009e3e8232bc7151b2a2fbc37587231efe3f046fb89ab007208a41d68ec71dca39544d4896d1bfa142c6ff898b1292265c4d188ed1546350c34588a70d9a2df40f682810cae1e462e185450a162a8c45388ab108a219c5f68b630f2220f26fbc7231efe1c547e08bef1f9200e476389a912da142c6fb8fcb84f6247a763cee10d4a2e9c0d78bbf1e9d37de6fe87b710aa228445987331bee1a2c7634fc99b2a26aa7e3c16b021a3d3a7e0c03301ce166c2cf84a7177e029c2da833b0226355c7d0cfa1091e00241024fa1891608040054d958e463dfc75687691dea36543b48ead1c17382c3ae4f7f9efe269a7cac1e903ca08fc0de4f7f9e0e2fba7a9c3b71ea53c1e22489a69a671a1439c46119efe3252224cf0708923e5449985db0bb217742db8d330e2a25b401c89ab13520d247d0895d0a8e18444d2800f1f821cd43498fa89f83229c4508a9f115e30b472e80730fed184601c896d0efe16dc20d8267119e1b8448f82fb0e2e0e8c6fe861107ed3e864d5877f0af23e840078fbd861e1cba699c7150bb616dc4d589491a6626a27d4c717132d2a663db8a98880715e42014fa1883615e42808d7316ff005c203461b861e186c6b94ab98ef6140455c48df928e1f6c46646e384ca1c12224cf071f2a1c544b6898b0a8a24cc38785b7051a26a43718fa11c06237c5e08b2f16fe229c4ae8845153e2d8c224852c9f4317bc2f8876d1f5200e2371c9a913161514499870f12922a8c4538bc11f42211454f852d097a1b8a7dcc77d061e09bc5da85fb027e2e427d4c3a90eb61b7c38b8dfc9f431c3c14685451cfe2f044538845153e1bd42964b5d8e162d743824f9592da24cc28585d514d5275e4eb83989a330ea468c4311862215fc5c44f8587523d4e3b486db0eb52dfe2bf801509a217ec09e813316fd3c5e16e88be9e231a7c7034f0780d6269a0cfc269033e33e2766c57b0a02220235bc4fd0d6d389e3758d46996f017c29047b38a1a1eca3d7c6cf0f5d325e1468e2686e709ec1b94217827e085a2c6c50d0b190da61b48cb689970b7464b41458996051230dc7810c35355e0748d569d77098c7a94e2784fa389a018c7450061352e1ce8eba939700cc4e542178066085a69dc6771a7534263be8d08801b34040064673840219ca61bc2fb186d18463088d4a9caf17bc7834d419a0235026bec5eb1af9097636f825c9c4b179c72b4dd5876632526b7c5e11ba934462808d1094ff0b8c53f4d6586323b32182c3c3060904162eb81049aab1dc47c248538bb6214a4e2c28d1389129601b8d6e881b10342524817844a205a2eac27d0baa2cba67cc30d19f117162e28d51828e18126a3c71b138534e65108cfd18f133fe34f8c74990b175473f406b8e2a01aa640cdfd10a9318e29d8d470a81212e425891e98af15cc29d8f110a712f3e327893e95032a044db4b3991b2243c41b895296473ef44d0406b8e2e01aa58ac7590eba3bd436d887495df254c48789bd127a341c46c4ac999ea079a46fc8cf11532cbc54683988f9b2c543a54615861e32021b9c05d05960dca2ccc57f1aa1113e2be844e88db188c78b8598889f0c4c3974305853e0b4445e406b80d626a2170c77b0af21cbc5e78b38820b15bc29d8d450ed6115a035c99700d60b8408283051a09106e3bf857d08350c163bf8579089e1cbc4d58305061e3a1a227c77f0af21cbc41f8e5707520f6c27a8038820b265c49982e11a0a0b840358579020a26944a486930686330c45388a10ffe203430a844f0ed61c645f789ab10f609f46fc8015064a11b462b46158d26330c45687a30af2247c6eb873d019a23b418980150e5e166c236c61519fd113e397871905fe21ea184c28305a22bba17ac43109c6117a170c06b0ef62c8c16282e105f63424182830f06223ea45a78ac9126224744b58903119a256c03b8349089d0b86591806b0ef60b842b7853b1f5214045e786250c3a043c097816685c301ac591830905fe0c04170893111be195c495857911522ce2170cb23061236b418082ff05ea01ac712899712da241447688cf04fa195c170895d082615e43e64309926601ac59182c5132e252448f896d06860e0c141850b061211b450988cf06262f3c564446d8686201c4048a5f10aa2c2455389ab190a1cd2184c96d058a15e42be895d119e1074236890506122b225e7c77b0a022afc30e80bd19fd2ce63bd85010c4a18740878e3902ce00d40198d550e1a1c2c35286e8964724cc035877b0e5e15bc591857d0af2006438c8bef04fa0d2430d88ed132e233c4b6895d083a0b8230dc26f03ce07a40bf8d9b03520fe4111861a9647) (ReplayFast.packedGroup 6 0x167c1d78a8301d23862513c83d132b3f0401c48f385fe1944760483785fe2b7a3e9c05d0151163e29c853b08e610ec2c7455d8ab2157446247878a7214ec0c681da8a0f091412583348617249455188f6843b119c23284ab0a0d023e10e808f0e32380a10ec30b011e01ac2db8d370e322d3c3c388371cba22d43ff821d0fa520de49e8897167226523e9c92f128a232c48083410fb51e1e5e387150f0d1f367c889a8843b08744a4430b811e0abc38a878706161f3438c89c9144e15cc180872e8f9b2b34185c7150f0e0abc38b834f1a6909e60088928843b37e44678905106e24ca047c2af011e15cc69b408f8e2a1e1c04782af043a1c5c3438d3504f226a462585390a7610ec21c830b0b1f034c265c59f19d6166a185c99706161cba13cc08f0e2a1c5c69a821d0f0e0abc5e38719099616dc13c44cb8a76344c0268f32843b023c38a87870b620abc38b8d35069e08742db8df10d0e1b1c479421d8a7214ec62b843b01263bcc01c81fb036e0cd410e8250869f0bfc5bd4279935606fc2c788b5116e22e442287d30ffe219c3d1871904f23414223898b1292233c482855d099509e64a389891336240c466855d069d087610e82788ca30eb4695430b861619447518bd5070e14ec03987cd0e9e24123e6c6c70f99288e4a68bcf128d1d3e1638aea8b1f3a7c3a744738a7214ec20781db81a6167a047c71903b61c5c5358731055e023c2b98a2308e6002c2c789ab14c616dc2f485ed188e00e43428f5094c7288c29d8d131e66022401c88ef0f22165c69d859a91df3bb45c582210355163e157857316fa1e447b6853b1a26165c2cd809314c5023e0ed871714d61cc41578b9f0b1e023c005872d11de17a42f680391ea21a143c88c651de63942477c2af15023bb447781ab014e3eda540c7910b36165c073848914c734ec01c48ef840238ec659867d0576122412786e6811f0abc38b8a6b0b1e076c398898b1e5a03a45328bef087e3bcc4d5808f0b6e298c77f835311dd023e15780e914ca3edc0478a80973f1c5c0ed8a6b0e620abc2398b9f17861a143c88c65095e3db62f485ed1d2a088c0d544af8a7206342cb44738e2e29ac2c782ae83b729ac39887870e2e0abc2398573178e2dec17f858f1446002c1008f330bd217b401c81b11cb206147a886c3095e12cc0ed4f519c0e3aaa799c53b1a263f0404a4a239e5a03a45328a2301d2299450a8fc115032efc3c88b8b0071298e5958efe88e729ac38b8731055e11cc00c858f1e66298c2a1872d1ea23db434287911f6e16dc6238a8113413db610080051dda32cc33e8fab09121b9c12181e69ea33d0c0d983ad0435298e00282af17861e447a88fb70bd217b421f8a629ea3080417f8f4303663bcc72c85e9035d3cce0058b9f1e5a03a4532872d1de63e545c28d9b197d163e398848b0b1e1e44660859d1d8203840ff8683049e37ce19a8c75844a0dfa5cfc00b1e5a03a4532843f0a72288e2f6803903fe381c65f8225144511ce53587310e2e0abc2bb8313173e11cc5598bc30d0a1e44632cfb7189716dc4d58c478e6630de4508bd3915e3bfa5e1c201196619f4244818d0dce093c75585389567022c5594b9f8916163c3c88cc10b3a105c7608b871f8e031429b8869096610ba239c47300152b7e56f8c4696fb0abc2c78b7d04023bb4659867d03561224373822117152df60058c571d820eb47964af9988e0c0456fcc130bd23bca474ca83057d11ce04280e90a7a299421f42af855e25b20a8c1510e6d0d4643e8adc855f1c6415741a597860692157c35115be1df43918f7f055e3e145e942af8e2e0d4438a83c30e463dfc18c82af1bfa262c48289971356268c4d4868b0e662df4453827b108a247c2398c37189511ce2a2850b18ca3d444268a3d17d90abe56f87170dd61c5433188e9131624144cb89ab1352247c285854504f618ec403884d10c622cc6328c4115ea2e7454382af173e11ca474c3510e463dfc1cd82fb05763cf401380290d463ccc6f98c211bc63ee44744adf8e321c5c1a887231efe2b7c57c876d07421d747b6875b0bde33d45c687150d0e37f448289a9123e09ec5be4af995be1c5457c4adf8e2e1c8c7bf871518ea1c5c1a88715131626a43918f7f1f06142c2a28905132e269448f827b0d2618ec399884d10c622cc453884515bd3e0e4c583c306320ab41cd82fb15163cf4039849513563d462a285c318ca213454f8a5f10ca22d45b287330e6e181457a8a8706ba048411d8396971b0bec6784af9931626944d589a313522e3457c4df19342194632889b691e71d244598a5f0e66267c47989b48e9f1b1c3a74b1d84022c746f886d50072039c19d8f5113f52c7636b81ff1be1288e3618fb11445163e2458b1d1dde39842c78d2e86a31c641a84f7b848a07827b4c027004a1afa76ac9fb0056038476a4f2f84ba31c44f580389bef3bd401c4d95868e08126a1c0e106792f4e77a80390de717c41da875c883f09ec3df43518e2e107a1a7c2dd029e182437983d507a60d3c1a8838b17a5107e38a841f120934961da89ea98eb19fc59fce0d13d600e412ec25d01d227fa4f5c0e71d2e00cc2f88f8310af122c759425d8dbe07fc12e848b0d0519fe2f78c7109121b744f5859f014e3ec4199867e883f107c4d4482d978e20b220fc99712da107c285898b1292))) (q (q (ReplayFast.packedGroup 6 0xe41ce81fb1d5122c675e85a11c72369c42b839f073a00e4445c3811c7a3e4c34286c510eb3bac4d548579c723d945bc86e68ce709ec6744221942a165c73681af0dce00e43398b8b04423bb22c7c58f129120de71c81ae8f9b122c6608e39102e390a373c00b091633042d0842f110a21a47cc84428d7f1b1c3a588b314be25244d4858f93c62412157c121079d09e671e81f9102e0cea12fc27b058e05420c5c18b01ce3b9c74b800a831700cc01a885680e3039c1d783471c723c2a006c2af00e217ac035865d0e2a1c64006818b0ed22c54720875c811f0e843ae400d8bd61c54006825f0e523dbc3ae83b3076228bc047887484bf00d450b83b513d6377a0c5c0351f81023e26c8aea80e30abc047807100d617a42f6871904be15cc0c58d731c05062e38b87150b6e062c01c827913561f345548e5c84f315cc47483a3057a0aec29b81b5002e087212fc719055e01c403585ed0bd2023c69b8e030efa0c3c6b9826f0aee2d7400c8ac8837709343414071811e0abc12f888b0e2a09e40dd85730b1e16dc2f485ed0e321c5c35f877d0622005c0388b77007207ec1ce8267066a369c1b088f3172501c62f685e9000e03a401c8d0b16fa14dc03846bf8d0e26a44d58ea10e65163e15781bb0ae609e4445825f011e163c18884a78e2e302a0ddc7151116023c15781bb0b6e17a4566877d13523b041ce826716ba1b141248335067e26ac0f8cb2b0e9106ee38a888b04be023c1578fb7014e1c6438b81ab03e20014253839f073a06ec0c283330b3e318c0c680950aee14e2253c1f10012097c38a808f1a6e1df41578fb71dca038471085b5087e137426786be83e31c54157825f1f6e029c13c808f094e0e7c1ce8039040a07c40058ed9087a2baa0f8c0e903e232fa253c27904be1c540478d370efa0abc7db80a71dce129c772800b01c238842da843d0072099c7df46bf896a1c0a239c4b50d7d09e638a825f011e0abc13c8573106e0c44458853b1a2611cc06986e71dca00141cf8094906f0abc13c87151116023c47785e90bda20dc38c871700720e740ff8d271e7a33d4014848303561a0470784b31dd2002a477c5730a7214ec21d84390dce08046f687190e2e00e41ce88ef1a4e3bec479c1ab17a11b9e00580491e5a0e746ab42798e2a222c12f808f055e1c5c3738279116317a42f68039073a3b7241bc5ed0bd21e447964279855e3edc053883704f200241008b1d107a06ac21f81851c4206ec0f88b7c84f309e43518f3100151b9e38a8717011e0abc45887150dcd09e615782791f6d222e38c82af011e0c3c12f8717111617a42f688f314ae15cc5c485b100720e7413188f5150207ec0d88ef095032ddc0748347067a06a47bd48f5802a33e40f38b8502fe23d252bc30f1a6a35cc13785770032079c0f48a83007209140d888f59b360cd2479c2af111617b42f485b7011e1c5418788f30ae62e2401c839d1a4e3cf436284831d161a144d48b29135523ce157888b0bda17a438b808f0e2a0c3c4588d7304de295c2bb801903ce07a45418f2d1f5522c62f685e90b6e00e4479839d1a4e22c4755488b8e2e0abc0478715061e097c47a888b1f6d23d638b82af011e1c54187825f0ae6344c5c4853b11ea034c77289c9873e1e461ce80388dcf1c5c0478791150208046598f2b0cfa12241ce86e680e3013c1b1807085972434492827b121a249446b82cb163523ce01c839d03fe3cb4005848b13ea1a0c458c6850d8a3af45948e16911734d43be8fc2894f00d401980e71d6608142538ec48f230abc697825f011e3edc3c88eef001620de79680e9073e0e74532803884f316d4070859f0916002a12fc08f07360abc17d8a8b0126222c15d8c130e2e097c2f485370072394411f8245066a0cf46d3859516e610441fb84230efa34d212fc279011e0e6c38b82fb055e2a2c0498b570ae6315c689825f007109e6157808f05f62a2c049839b111623cc3288ce30072002c242843d0b3e165c07087150b6a12b425884b509c221a42d8877d1951023e047806b0b6e1c5413c8995114222bc45889aa84f31c5438c8bef055e023c03585ed0bd22ab44e488e904f220dc73848e981160c044744aad8e2a1c5c38c82af011e01ac2f685e90b6e0bfc01c81b505762ab415f808b1f6634f47244aad870200e457c8aef1f662ab47034bdb84ca2f560da81e695f3022c474c8e91825265679a89a8906f004451388c0811f023c38a8bef055e20dc2b9879b935226ac4a4879b123d023e38a87170e322fbc0478837055e15cc57c8995135234f439b835312962b6c4a3499597863b044ca4b7d9e9a0cea52bc48b1d821b5c60c4837855e1c545f78719106e26a44c589ab14ae15dc5be4837906e0abc57c89490e321c5c38a8ebf17de0d4c5e7cd3d0e6d2f0e1d68edc973f1c34381824304e12df64a48905144e233a4cacec71a262652531c57305fe23cc53186511a262dee049803896ef002c04a8b76967323dc51388be906f26ac38c883695d738842cf4837906e1c541578aeb0aee2fbc52bc949123e26a43cdc27b06a60e1c163879b14ad2bae4a4891f119e24145ed89a8955b1a145564adf83523e52513cc7d154520de38b808f055e0bfc32888370e2a2fbc38c88f3144e262c4a48997119e26a44d18c7d15b5298e47982ff149e150463182bd0366) (ReplayFast.packedGroup 6 0x16dc2ec85dd03ba183c01c41dd8f221c5c5f7877f123e00e420d896d119e1b8419f88ef16ad0656038800d0efe1c5c38c8715032a15e46848f55035e0e7c1ce83db007106be6d38ee51dce06bc19a80e701c216c435d8c62835f06bc79e41958e2e2d5c038814b0e2e1c645f78715001a186c48f827b032a0e041cf81dd1bfa385c4b6850b0f7e11e20eec8b10441065600680710e2a1c5c38c861b061e052c3bf8ee51dce039c070841b032a369c01582691f6906562d081af032a165a0a5c00d0efe0e6c17d8a8b057607740a585d90bba00e20eec245047e0cf41fb81651925052e17d839b001a106c2c840718e2e1c6438a800d02961dec03885d90bba0b8411185790a021cbc20388f503ba0c5405e84031f0238e20eec8f50dae0772111c71716ae0b8400680710bba17642db814b0ef61c5c38c8715089e006401c826506e6166447a8deb182a13fc0f186e304461b022ccc2650e2e1c6438a89eb0b32146c37143739dba3b840ff83810d0a2e9c71483731552358a170c00d00e217640a5877b05c215e4280872f1b5a101a170c00d00e217642ee821904f31c5c5ab4219888200e2038c14b0e2e00341708b5700e2003438b814b05c21c5413c877b0e322fbc2278019135218641c083730cea169471c826b15be1b14382822318ea08640f1833b01ce37aa33ac44f0ef6166c0738f19077e37ac31082651a911866227877b0e2e1c6438a8ee501ce038478c8599007213e447986251c721cb413581e904462eca2ccc26513d61c145c98a570d8101c6006871702960b845ab800d00e2052c3bd87170882113c170803909f216640748f191926188c52785a11c7206cc217826b1f321c2a2ccc59b0b3e38e41358ac28b233b9464982bc84f3052c38b87190e2a003441e8279106e07e43528e4313ea3b8433e8379088a1b146888591089e26a4591803901ce062c66c833a889f1dec2274591907a00e4073818b1ada0e040fc86a51c520cec33e8373067e1b1466b4279801a2f0c038803882971c5c5f78715001a052c2db85d90bba00e413c85910882247c13d86191355164634389a91be23a9c4598a5f13c62522220c2ff0ca109e638b85dd0e2a176401c8719088207fc13c8c4b121e30542cc4279866a0cf407085910b2a31d44ed414b8e2a1c5c5f782791bfa052c48f827b0c32238c4db89531342282c4de46199bfa25b428587bf1d3e11e645a8efc829709e42d8814b0e2a1c5c38c800d00e211e41c083ad1de62f4446d800d0e2e3bcc27a85790cea03a41998619001613540d985971cb238e233ac59b0b3e2b3c26a845e88f3003438a807104f216c40a58ee51dce11e4253461989ea15e438b8e4706f2117a23cc2ff1caa272c6718bd1001509e638b87190e2a003423c81af0b1e09e4487824f0b331b0c11288851a762df22c7c1af1dca3b9c0708d9d0f9a31d47698eed001506be01485a1035d042e00a8313021511e6006814b0af21c5438b871917de01c4535847907023bcc27a8e6d0912168471c88851c7a1b1451786851832119c00a89d688f3003438a807102961c6477280e1170e11e42c78e6d0912168471c8d9d18ea390a2c7c03903fe349c19a8cf5162911e62bc82ff1caa1cbc15e8e6d0c321664649414b8e2a1c5c38c800d1d7a052c2db85d90bba26ac01c867508821a1c2c74441875a349c0ff8cf5152a0b0c15d83011111052e38a87171d7a1c645f7814b0b62385c343896d0d7e142c4a48381070e278c7728ee7123e229c0738a9f159a0bfc22082bd086201cc298854712b9110638b82ff1caa338c005848508f210bc208414b801a1c5438b8ebd0e32215c0a584410886222c660414b98ca052c6258279121e10bc0ff86c3044608944348e11197e002a0a5cee7163a1b9c1108b790296222c67a8af898cb31946258279121e10bc0ff86c3044608944348cbf1cb531967738b1d0dce0884100814b1c72222c67a8e5890af003438a87171d7a1c6403882210b4a38e40fc888b1de6215c7738c751da61f34716488b9c7207e42d285a11116122442b8c750d01311e4d48e171d3e311a1edc4f507b61cba307c60f16ff1dfc2bc8fbd08362dfa307c4fb0c1e369c1308f4f0055318e5c2802b1d4a39bc0058bd10071275e4b689d7119d07760ee80390e161c34124851b1be523d660a88f5077d1b5e0ee80390dae1c2a625c5a109063a4c60a8cfb077d276e65d8c731d1909e61df85dd01ce276c13c8d6c921f381c71e83bf1c7217740d7437392ee254c493890f11b20d4c1b94c479dfa22cc52f8b76986b1ccc71a8aa31c89236e4d586870d8e236c4d44c199356236e3a588b314be1cd44a4835311b624225e8c4f5086e3b647234b899282244c461850b18692dde4828e9d13452cae7b48c74963b17740c54b159dce00dc3e6800b15f3383c577c85b1a863b4a1efc4f90bb21c2c13683df1c72188a128c1eb04a1186e3bd861b089e0062554c33f0e9a2aa439a4aeb99260cf2479c8f30afa187256fccd715930d4c4a44aad844606a2540c1f30055295e63a81f293d700cc01b824919ea0cf419a81e301c23b4a47ac2410e1523ce3118f190b3509861308f4a91df0c3c72948e983f214d434046759dfe22cc52f86748b1f3a9c4598a5f0b1d065600c85b111d2369c0158d4b04d23b640f48195001523a6014847b15be)) (q (ReplayFast.packedGroup 6 0x43411b825d0bd626fc2db850b131608944e186350e3e24144998b2f0baa2f044538845153e1bd44f34225813a088c11289a8821b17ac4b6809d04ba17ac7bf8223044a0ea44df86df0b6e262c2c0877104ce2e4c382870b021a138c16289b11132219c3014581878608a44d4802d0e4e247c4e184bd859a0df638f8904805b2244447889914ea28f453e886716ca2bdc4f3802d0c06181425e879e844b1d9c68c4223929217ac4b685eb137e088c2db85ef0be2027412e8f7f044a183c1db89bf131626544d488a70f3a2b944228a9f14ea233c4828af7005a1c9c47782f31b620144039858085c32f7c48f4225937e1e243914223813a18446a3409d801a269c2f5896d04460ea404e86db1bb104361f883f71b4e0704112810d06f902762f589bf0b6e19b46a389a51346196c4c589a911da2ccc45388ab108a2a7c53a886715ee00b4582860500a2027403982c502862e0c4674223801a17ac4b685eb05c23dfc11189c50d5e1b0c4778b0493af297c38f8e4891df252458582d305ce233c48f88bd11d91e7e08e809d19191b0e4488a5f13291abe2f582e11efe27144df86db0ec61c747bb89c70e4e0b8438e850b0ad72244482893304fa1c6c64042e1934e17ac4b689c51baa0ecc11185eb137e1b6c2f882e113ae1c7c3578b05058a2ffc13289db095e026400a8cf7033a07a412281b11daa0cd401382a70ad51abe4488a5f0b2b1aec4d442e1938a17ac4df85f10b2a23bc58282c5138e0b841e245958b6e271437585eb137e088c22382291122223c44c8a3d14fa219c4f3802d13162d8c3018605093a12f4278811d0d5d088e4d3822308871c7c30c42238bd626fc1118f7f0d86271436d85ef0ec62d741208c948447269c4e285eb0bde25b411189c50bd626fc36d844311de2c144ed89c6888727146ea88911316297c51e83b30bd617bc22189a916c61cdc2098595067e1e7a4edc1b51b45275e36d83b301d22a5419b823d13f613f43838817095232ea111c007076603a464a822316f924c650288d4925724c4329892a938b00344e1871f134e17ac4e1890512da262c4a48abb1122297c5bb871b135109461298250936f257c329899a93632704393499f8dfe08f433e495399320fd249dc4f70e0d243e448889b14be1e8c7ac8e49096d20fe41f859e91e700540f148ef97c21c9a46fc3b71cc9236e5ff89a6917b0bf400a8bda916309947584895802a101a445c6931211222601a848908551126224876090f727144e3890a90d326a4482882f905e24ca42bc3b71ba11fbe72f87ef117920fe26a840f099520f61868bba8b231644499449d893a180a3e6c01708c51e7e7a78a808f3733042cd843f026a28d2307c9330c1e247a3c8c71f132d1e1e4a489a91266375c48f42598c02314412c4723926600e43078d1f123d1b9e17982bc8b3316644d246e39292269446783430d120ba445146e19bbe04dc3b0426b8f123e8a0cec26b033a07a236bc4e316011b0e4d48e7f114e29d435fcf610e4d1aee4d18adb132d19d63b8875c8837106c486466d8b1e269232ec3d904ad18664cb865312b9165608285ef0be218641d98b7d01d20cdc2ca8ef68c3300e40fd8e0d0669183e4a48d8d135116c64d18599920a26a41668e668b2324141a489a88b1f19644ae44b7932624ec4a8879f121912be6d4872688f319644ad446d8c9e2672224c75907521e22217c68714be21cc217889516be28ac7ba442f936a26c4336899e883724ec70f895087b7056459b43d18a061c1a1b9c9af133a1a2c4dc432f9af6123c265802709250c5664982c286170edc3b042e18bde17c43aa8d2b0071097e1a9825e84ef38741dd8a831a05089e43d893283bb039c1da81dc8297052c4814223820a2efc77c422194022efa0eec033035f365419e419b833637ba0d3c41b0efe15e42338fbd002d052e03588de821707e4352867c820b009c5de40718616244a035c90304f62472006c00d00e21dac2ed883f00d60ecc1da8df700e21c5c38c8715001a176c035883f076a1dac3ac8a2f07620ecc32e8105029615e47aa8e0d09ea1b7426c861d0c4a1aec2cf8e3901d20ccc6f4832f1e32042c13b8227034e00240cac42d08bd052e0388a6b0e2e1c645f78715001a176c3b5875900d620fc1d883810cba38340a586dd09b2134c2be86870d76165c2cf86251292168471c80e906660cbc0a18353085e3e644f188ad0f46372c1e884b704a6384a0a5c3b10bb61d641da8e0d0dba136426986870d7611b44a489a91c7224141a989e3114e22b43ff87a3032a167c1c08333065e052a0cac3051e2d052e1e68253044e061c5908ddb054101c6006872317de01c422485d700d501c638b87190e2a003403885d70ade351429d81dd02961dfc0ca8d131a123d5401c839d035d06562eb853b03ba12bc0c685a11c72369c768833507360e743c3803902ca133c312414b80e200342b785d70296344c29d819517de1c543cd41dd81ce04ec77241958e321c5462b8a6301263bcc74a885b15de0cd20a5c071001a175c6a2856f0e2e1c6438a84af031a16840a58787032a113c5ab41958b3e039c6238f570b1d052e00680710bae35140c6856f095e38e4768853b0e2e052c77982b91c3639645ab414b8bae35140c6859f01ce1c5c5ab82ff043210f47a14071801a01c43bf814b032a) (ReplayFast.packedGroup 6 0x14e451a80db1a5e02fc01a82250e4227740f08005012a362405b80ad033611ec2cb84ad09c21b64224419b93f60aac0d2819a8443036c05f8003087613747578b7507421c8a0f0c225013a002c50a80a7040a3b5c1108cbe81b71c6c06d40e5904a38745ba40db817e027451089c2817f000c112809d0072039405f8d2503c20ee4049875d0f9e28d429d82c10996105c22a82bd05860bdc1f681b9028205fc06d85350c950b061dc82c116e9078605f80e5013a0894001803903c2132c25e86e68597235c165890d030e017432586f78826149a373c2250072039405f8d2503c21c7c2c0889114be24cc33ac9a9165e2412265cd250112077451a879b1b7610fa25bc8911136297c3d18f591cfe12da25ec5630ab6232a0f0c0e5013a089401c81e107561e7a20bc5851f4d0b0636989c283c302fc001809d044a00e407287cf1a4a04ec29d85430c1d02fe38d809d017e03920eec0891091068e18381e081cb02741128003007219745ba875d097a1b9437b82c1012628d429d81dd082e029c0d1843908aa132c32580e51f560b0a0d1ca97087e161438f864b001236640d14417812628d432e8c6719da105c325840f1f56323a0eec003013a089401c82c1012628d429d865d0eba2dd43728771097a077433a8439099603940058dcf17fd19d6495858508f2262c4d48f6110162412160c003013a089401c865d16ea1d74372877103ba12f41604449889226da32ec13b026e20fc51a41dd844a027401c80e703ba002426544bd8006089404e865d16e9000e25e80031efd14c67b0886886fb122436e88890b3e037c5e54003813a000c25e837d0dba31c4244803510ba1a0c6ba8005085511b63b889c286fb11b425e8003044a027433a8531102a0e9c373896d137e142c4d48933007226941be88910e4e1964162865b12ba23b438f8591120a1cdc45488a7119e211404381590a4201445c1437d94be2cbc1be4815813a089400188150a6312f42368675131614c44d446758006027433a88ef074e1e7a477c09d044a000c33a881588da370c3e7c76118661d7233ac46d097a089433a8f8d000612f42368675013a1e7e4e186e78ee239a233ac9bf0c1d17167bc88908b2b25244998f61120a286c393418b876231c40c58038897b11b4001809d097a1b7472b8b46897b12f41da8225007115ae50785b4897b11b4797800288db1c6c04e8003017f3df44e14003934e000c2b58225013a11b41d38ac10ec21dc437284dd09a625b44df850b13523a3c4d284130b1e117c2318583017e02d415e446d92da11b42b5850b1352165425e45b199ee33e40bf81bc8b2b262c298c91f126620541be44bd9bfa247c4998fc50b2911b64b6809d137e15ac00183a1135212f433a8d81135a248448482cd08d912f64df856b097a1c7c29885818e4e271448f45318dd6131e4488a5f0b0111b628587271086224452f8b331c6a1ccc490827b1892017c347869111c21ec43178bc4851718a403ec2cd098d01e63d887ad0f2611b403c80748007269c4b6879f0b621b9c2b589bf044a23bc4ed86bf0972142c156898b1292265449989d71616229c450884d10c621142e28aff0e3e37f44cb87b70ca61064145828900061e5441887cf086a01f429849db937e1afc4d8c94900722c2c1dc8479119d23be2d8856b0d851e7e2b589a88b631b9c2b58225013a31641d8875d0f121b642d880388ecf0bc45ff46e7937e15ac4a4872313522b941be45b181ce3b922b5c225013a15ac3b3871b13861d741d58fa48ad7389c2d8856a8cbb31e437245b1813a34e44d24215842a08122b5c225013a15ac7bf8e270b6226ca2b5c96d0cba247c28589490e3a0b4c2b58b048cbb02741128e27134a16c63b186f31f49131e13d88e0897b1bac4e14479810e1b9a236c7b90f1601e4263444988f211b44b042d793c22622112c00d044a269a135c0071361089611282378ab6262a112c23704d61b7c25e8225013a23ba135c09d046e1b7c1128448846f09ac25e809d0db608dc112896d1aaa00dc32e879e85831974307426b813a00dc25e8237044a25b4019844904d6345c67a82d7058235ac2158b4b0b620cbe01b832f11be002a2d8cd31021a14e42c2846319b6005a16bc9a5097a089404e8933046e25b41358449048600dc0198cf50cba160448f85b10c9a229c4cb8a7514761c9c16b88ec8c23270c16f86108bd717ac4e1465d8a863abc71f853b08720cba23cc64d08f112f61d9809d044a097411b8033006e25b44c58b750ab61d7436d8cf504921e244d285810cba1934453891f132e29d425e8726938b0b3448249b18872362211bc9a70a5208944df809d046e26c404e822513b627124f1ca5f1665276e29489db0dbe11224edc9a5137e00cc01b85810b1e229c53a87270cb60b14476844919ea090c0f081e7034200544828355119d271604e82370a5208944df89c313631b6c477cd550f3f0c2c30745ef85a6251a11bc09d076608dc2f747238b2a0b8617089488bdf089412e8529137e17bc4e146af95ca184638f89088bdf26942c0865b114e23b453a8727058a1c7c48282cd0ca2247a2f5c71f1ec116064d289a91666268a11bc6db0ec1089604e82231a8d0136112804d0585089615d8f9b0585088e36d8a1e821b103c215409d8be217bc01c800d0bd625b4111809d0dbe))))) (q (q (q (q (ReplayFast.packedGroup 6 0x242a047c11b01ea0c6a026c9a70006176c05f808f009a0394412875881cb268c4b680030bb602fc02680e503ae1b641ef875e83af03940eb808f0006176c7cb87311266247c4d285490b32081e326879081cb023c00185db017e01340eb87591dea134c26e8949126626942a483430d121b8c5ca88a3114e0b9c53a88ed0cb2361c440895c809b02fc02680030bb603945d1865d0071039602680e5000625240edce25007103960eb808f017e01340728095812a00e2072c0030bb603940ed892d122e0d0c1c187ab05a6208444883cf1616273c0a188c70abe2afc4aa41db923e15241e189cf0333224452f8f3481cb1b943ac408f817e013400185db0de607840478ba30eb200e45178e4109b228d42b881da811f268c02681d7017e023c37980391dea2692047c0030bb60394047894881cb000c2ed81e101ca06620f0c3b10eb906664e6810d960a25b2072c9e3112102fe0f0804d017e043400187730ede176c3708039104a03945ba8c5b033215b430980191cf6135451a82b70572086c56641998006176c71b8fa6817f078408680030ee61dbc02680e901ce00e40cc80bf0876081c49f86591299081e0f08003009a0434073803901d2066405f843b03ae1dbc110895f0abe081a0ccc0030bb60662110c0bf0876163a0f0c9a31d22000c3b9894900061dbc0f081d7040f1abc4e141e180061dbc6c281d70d12228c1a980030ede360a0ecc54912dd075e05689a903ae013400185db1f3e1f0c01c41d78006176c3ae81a58b461faa0ccc3b118b2136426e8ecb1cf5036e00185db10a6093c3ae404d8006176c0268199030a036c4d34199876e1d720c2ce2f1745036e02680030bb60664398818501b60ea43ae41999352000c2ed82231f3d061602680030bb60ecc3ae410d8006176c2cd883f0c2614e2026c9a7009a000c3b287730ede00cc2ed818518b60edc18586c5049a35ac0cc832f0856043423589a9034a24dc4a688d313860d0c38f8e33121106964d480030bb614e46c3889114be10bc38f8b768333061402680030bb60c2c126824918b61d943b9876f04ae33c419f82c5135206644d6894d11a62c2c2b18c451122270c345868f0d22297c3fe83570e3e1ec448483170fda06920ccc0030ede1d9402681850bb60edc185824d19e20b144d48d6b18b606644d141a590fe017463741998d1231142a18dcd1c7e10e432d800b138635a44764185809a000c3b287730ede06144d4819b0332268a0cdc003126e2534490828305a6066c4038891100a273c039854314f1066e52f8e7c83331a2400185db0c1e1e1c2a180cd107e38fa0c2c9a300061dbc4d280030ede1dcc3b2804d076626a43448b75049a090c48f8d8112920b4c4828b7706a609ec43f88a71146233c3ff855f1642196c4ae818711e623b205fc0030bb628d47848538809b000c3b287730ede02fc0c2804d03323c1c4854199935226944d1868912da1524298404d8006176c185824d076e00cc01b804c830b000c2ed80bf06160934124876504ae33c419f82c5134e26a4075c96d14ba2c1205fc0bf134d036e4b685490c1d02fe4b680030ede1dcc2a489c30e3e271c393889114be2ddc056c0030eca26a204ec15914e502562f88b5080e31b6c7bb4003801a269c0018225013a02fc06d8071104a2dd404a8daf06fa02b40758a351afa364c04582b9099a121400584170332061410382130d6a1c1a0ccc64903321f32075c09d104a2dd41d38035044a10ec26a843d099e10ac2cb859f1af6029c56980df0d661c1c325827103ae073c15f40ad80e2027400180bf104a2dd404a83a701b636bc1be8381006a089469780ad146a14e46be8d9301160adc2a1847b099a105c231801701d6166c0538d8f0b6a1b04089870703b20aac48786be81d7005c0668e01193a03ac28d870703b20aac35f889114be203c724841a815b20945ba83a7006a10ec26a84170856165c2cf8d7b000a029c6c78e0101be1c840b58cef05e60aac06081d318a5025604e80bf000601c441280db012a29944f6888901be15aa04ac095013a000c05f8071104a1d64072877101b602b451a85390a86066c2ba80d30b36029c239871f0b02224451e8a5f0ffa38c4165419b813a000c05f8071104a1d640728771015a35f42428539146a02545ba83e107ba105c05a808500162b340cc81e8815b01c406d8095013a000c05f88250eb203943b88b7507c20f8c1ee8035044a10ec26a8eaf082e10ac2cf8d7b000a38040de80c1003628ec0cd4095813a000c05f8071104a1d6423680e480e3036c05f8003013a01c41d88c591dce1b6426c84dd0b2e167c51a853901c2022c2a185b50b0a12c44e1871f13be02741d882250316131c39382c505d6338c476407181b602fc04e809500e21b7467f8b4680e302540568003017e027406d807107422dd436c85390a861c7c0cdc4c70b0101c6001809d012a02b429c8543146a01cc06d80bf00e22dd43ae86d90f1101c61c0871f120a271c3938891111e297c4f78f5f00e102b606d80bf0006089404e843b09ba135421e84cf16ea2d1c2cb859f0742029c56980e103c21acc3258707033209c204ac0db017e000c04a86dd09122994638867f145a0384074833300162e9c4fa409581b602fc01a8003013a088404a83a116ea3b9c36c8d8908910256001809d0442) (ReplayFast.packedGroup 6 0x2642ba821b0af6150c041830d002a02e4028871f03362e0c0a18159017e036c1378cf701ea054c02789a901d203bc545850703ad03a627e8007092a03a40cb85b71a5e118c222847f09ba3e243834197932e262c4b689ab1266076c285886310c2297c4578a691e4e2a1a06dc0990afe360205fc30d0172014400a871f013215fc06d8197034602fa0d0c423034200e20d1c083061a02e40288b8302b2086c0cd80150016108c0d18a83034310dc0d041a3801602642bf857b01060c3405c80511706056406d81cf01ea054c0a1821b033615d42a18a5507e2075c3c1824d113a068c27e8707081e1a1425a859717ba26a439988ab10ce076e302898a82a702642ba857b01062a3c0eb8037049a092c058876081eb02e402880db039e020c1868b830436066c38f80990afe0f5c1f58a5503ae093407a40db81060c345c182ab07d233e205cc0990aea15ec2bf8543010602e421884590e3e270c13780db151e1dc45a981d681b725b44c5850b1422279c2e189aa81731c7c04c80db0172019410d81df02a600dc2bd857f01060c3400a81db03ce075c67c817f151e0a9c0d1878315e1036e10d81df02a600dc04c857f01060c3400a871f03362e0c0ed84f303ae118c52a83e301b5086e041830d00d2057c5c141df8e3e020c00a830d02b2030401980990afe076c67c81d7054e0e941ed41d7861a16c20a9c0990afe0c3400a815300ca00e438f819b04c6079c67a89c309fa1c1c259846282a700541868153013215fc6c081a3861a00540ce802b002a13f4231842300150266041883d002a0c3406381a302b2054c01c87f70131068e1468bef0106005418680c700ca3604186801504de13dc0f38cf908ce05fc21b800a82a7065c0ef8038816317dc00185fa815714342858966810702c400a8083006a022438f80ab00123432055c0b1061a020c0ac8bb1010e005404cc2a91f29020e058830d002a02640d1871f0e3202ac01c843b086e054c0028083037a02fe0ed81e6815702c40d1830d002a098c67c81e7032e06d405f80851e1d0266058830d002a019403480ab040e01240eb8465086e10e401c809904c62f52103c009032e1c7c55a803902a610ec68541d78092108c0e0802b04d2075a0d0c4f308c505de4c0898f18ee25c2058c71f0afe270c058830d002a09bc67b8cf902fe075c0e08197034215fc103800b0846270c00a84fd02ee118a103c1a10afe0c3400a8083138613f40bb81970342118c25989c304de1c1c40181e683b709bc4e141d7834a079c1f782b90379069601b803304c6079c54183ee83470c3400a8bb108ce11940af84ab03370704601802a82ef0c3400a8177010a10ec21c80890016062e55b803882ef0c3400a817703ce33e40bf80bf16c2020c0da8039086e054a05fc1bd006e00cc05f41778e3209bc6c041538016026408fc1970366079207acb931385036e259870d138502fe2228007013102d626984df0c4902b60e68522812b0d4c1c38aa310023024456404d85ba2912020c11f023a0aca00ec5491281000e00680030bb6013400e80410dba12240a987590ede062c0564041803a010400185db009a05dc3ac875d0dbe1b4c01c83b50159010600e80030eca01043b7804d012a075c0564095803a000c3b289b9008224e43b9894f009a248c1418095007202d407a87ab00e60224403880505a2235205ac0030ede00743b28041015b3c1c05f4095803a000c3b280411272248c1418773129e26e43b789b3009a176c01986df0ec21eac5418241100e208439e88f1012a03d40398805058a0b4413b88d5002a02d47d34095924624e44a789731e0e0c2448588d5034606844e14041967e013200ec04d0006176c00e8d1b009a007402080030bb63dc44d24041809a00742c3800301b602b40bb8095008234640ed41778006176c5d18185007204ec09b8176812b347c04a417794f228d42cf856d0319036e59f80ad8006176c06d875d00720694001401d809a000c3b787730eca00742448153031602b449b89b5129a25c40bb88a714ea184458240ad809a007424481530006062c3b980ad1291062e00185db1afd05de6618685177102b6026801d02a602b4499896d02ee09f4103890482ef013400e81531266000c3b986dd18e20e043b785eb0b8a2c120a9c4890dba000c2ed8a2d106e167c79b8f62803b000c3b287730ede01342ed801d0316066c0eb815312e224dc4da894d1b8600e40bb82df05d2242423c88d282a7013400e81d700061dcc0a9894883af000c2ed819b16f603d20a9c003009a00743b2818b0ee624cc05680030bb6066c2ff803912da142c2a481d71122054c52f827d19862414349879083af2c144d88f6082a704641a188911136297c42a87a3198618047ad83570d2627dc3d889970fc61fb438f89050b2a3d8401781750326054c0df825a83371b7c185418b8006176c12e818a803b000c3b287730ede013459f801d126e26d4490894d05a6066c4b881779aba2c1200ec91f00061dcc4a4858700061dcc3b28b3f008203d403982d3135205dc141801d100905de0018765167e24ca07ac0030bb629e451a856d0c26330421f40418cc626a448f894900820a0c499404185a6043444d87a3111e27bc448880f12660d0c1c1825916b220147908323064a05dc02087f481cb224458240bf9b02)) (q (ReplayFast.packedGroup 6 0x22420c5c43b08cd031e0668100810b0e2c5cd4065887210ec00a8543010a031c064806502b6062a401c015023e14042bd8ecd08d2102c0328f05018d1fd62f18bf0855f0e2c15747eb997a1cda2a7c02709fe12c4194452f8aea005445e8b0f02b2306c268803881fb16e4448888f1132297c53e88670e6e0844428854f0a2614bc07e82d110aa162c08e80430f5a0c746e947cf8f0209bc3e6c5010e1909667c285b104b11f263b78b550f8f10dc3ac47c38e560af2296c513171e14b23e0cacf0c391ed63828bb30dd11a2e4cb868b13450a166fe8c8481d30a1407447b38af63292093c5d3024d1e7e3c081c107e60fc40b1826d00551d7e21b875e8f3713dc381479986d20bbc1cd8a8b13d21e463c8813500091e46739813501d9141e0ae85068f0f379c72584368eff04840aa42cd859a09ec1ca4751946e31ea2e7c5cf07161d3216bc1650f020b5a22cc4d708b11cf609d80968e470b2c30845238a621b4c3508a091c0e148c1dd412f84de1dc41d38a8f0e462a740978db68e470e9c17b83f08d6309bc2808d610e1a1a8435886b914ee2b541f5816309be309c51483f48de7016c42146e7960a224452f85fb09421cca371c76d1f5a0e9c3ad8d4f089117e618085770116304c006853d1836136c09f85f88dc317240908604800328f4000886a86370bf42ba831a8d6b10dc3ae46af90263c0a353c5711835051661581448d3b14a4425442f82721b82121c2dd085d038e121899e81bb151466a400b81ba002a048c0e3001501b6048800a80c7018c005406580ca002a003c00700d901be003806e81db001c07640f1800e03c2002c00501d9025e00280968cbf197c4ae467f87722a0a29fc43b0aea14fa32ec5e10f11196e35389a888db1dcc68f846c8c63172c5944615930a264c2dc89748597347c1dc82ca8c271dac30883b507660b2a308c76b0eba1d6c36f84368c1f262c64388ce81bf037c00546018a16152453445fb8a92142c51f8b048bef05942bd861e8be315b455845eb8e22156c290421f896a0fcc1f8810f043e00aa016c54f111e00b445782e681fb03f416841538116054a2d6cc0f19410b3e167827b0b59170667883b10ed61d743ad85e70bca33d21cbc5470b862d8c4208a3d108a22bc43188a70e9a0b9c60b87370b820e5a2d6c18f0bd508862e18841147a21144578a6910c62d942d682e704410a6654982988bd720041a98bae8bb729041cc441f883e248214fc29f117e23dc16e891284bb097448a45cd8bc21d6204ac27b05b602522e2c27b14850cbe197858a8abb157456e851f04ea2332282c1310a0916c62f98d5a8b33235c56e89928b2b251456e88c2849726d44a888d71326092c4b1458d8b1a2632284c6dd0a110c16277850d10f90a7e182829f11f51636468897f09de241a2c0c8cf13162b74482456b84fa1f022b3c50d12f9155e01a80330dd114c63e1853100e2370a027c04f001514c664a843718f1148e3ad813f0eb1141e1d583f489e7042419b408d811a002a276c96d0b9625f2113c7ff044d132e3b68cdc898f05943c083f8897b01c4236433994be214439b858b067e033419c44ad88921d6a23fc6d918b111e61338de488db2b04712846c88e715ec313446d8bca00e2232cd1d1a3e2d3401c4459827e02c2033c067001510de2f284368893137c05844378bce00e221ac4db027a00e2153c035054d10ce33e84d90d0110be1a98cca88570bdc5454423875a30ba13bc50d04ed04de19d8335026e0efa20dc94111f6244c2e688c2849713b4125435184f60d4220bc3650669105666287328813080419d43ed95a21cca1f5c7811ee50fa625e8e4e87c7373446a856112c10f8609e8cb8864b236416c89268417369c1cf83f482f705942bd883c819f204442c88a7064a0c8c2c4873902f6102424d820b019d0c264998949123e0c2446743df8a022d4a139c21304e50f7652388a487b70bcc60941cf839e251a1ebc653127d0df62868886810b10e4042432f904e228218dc0151836022c58681331a510c2e333858885cf1d2411d874c85af0c3453342d18a9e1812165c0390bca346a160c5570e4d0ae64a187c911cd0aa670e875b09be1d72153c037077d09de4c0897b0c9e255a13ac41d118909a6268821c84c722bc4138b1084bb193c48e425b8eda346468e8259996200e2125c14f0ace182a0c2c5e10309090634883590e6908be3478732844b29540084223843e09d20a4c7f9029208ba110cc8d0c09086e4488a3d09dd081e3a58c0d17ed07962bc843283bf00940fc8d8a83b704542d940858aea00541838089010a081c005416785a630fa07fc7b30e9103d645a875081df1874312810f02cd00fe3bf86148003297c51e850d0e6e1ccc28f821101fe12843d6879700461f1c415887703b60004030829301de03d442a4001800200fc66741db947a143428f84a110a2107420a869d01de018401f803d10aa199c2c640ef947a147c2508c6901de1e2a0e7c6291295065e16b81970a3d02ae4718003015506ee44b8d65122106a627f8b9e82af021c0ab80690181068e0da8cda832f15744ac85611195054e60d82bf057a178c2ef8a8281eb1ed4317869c81df072c13f869d01d318c442a40db98be06ea05fc13d016102e63cc88310a1630b42968b45000210d204cc1e703ca09a40d440838e3a) (ReplayFast.packedGroup 6 0x23b415089a88d130afc39e82ba85971b4c68f82cb0ebd1a1e72e89aa8c0f05942ba8607194917063b885b10b8109ce11e82728c2f152430b467389be1c0a0b9cb0502e6239230bc84f06b9184e286855b108518463b985e10c41181e2808de705ea27522fbc71f01062ffa2f2c1650f6517066aa80388b7f1d6c3ac8e0717b116ee17e8ab28afb156c572456f8a92245a240c20103f2024406c8481005509de16182bd05fa30820cbc2770aba065a2b5cc6d0e65159e5c28aad0cf911be237801283af09340eb45078a022d4c21b8d610f9e09bc36c803902ba141c40b8622818f1dbc3e48b550db2031a2a7c26f0a9d15563e78be70d61153e1868cf68017002c015450582ca0bdc2bd817b002a2ec40cf8087044e00ac0888113034a00e427a84d10bed139602e8561159512d63dd879085830b94160446182ba185c6f18e04886b07e419d442d8ca62592213c4f917661c2c5da88170df102360468038883f1d6c1d487c688031b4c33e43d59c4a378c68c87c68767100462a42f584ce1e040b284c707ee205c61d42db805200942d94293852617aa167c4e50b76180a15cc5bf1aa10a2631682890f6d06ae4a081ab171109a64c585bd12f9089e27d842708d1082e5b185450826180c17a89e683fb057410541e58cfa1a0426c848c8357172c4a140f58176129a06dcef3066902f62bc846908ce102c13440bb8ef6140405d80bd005212cc5cf40bd81760ae42bc877b0e5e140406d84030c3a02f40ad816109a2079401c840b15721acc21640db817615e43bd872f05720c0438c85010e2a013438b8acf081600340f281db016602f429e862501ea00dc05a8dc081771dec28085790e5e0ae423480bd0c4e089c38b8d110c4a136c05980bb06021c6438a804d001a35c40ed85b3004a04245cf81ab0a3603d421c85e3009e00e447a8e9701b607f207ac5b70bfa00cc5d48dc113561b1407a4227805212d45cf40f58376089c07a42b98a021dec2bc801703ca11a4205854f04d31c5c216424b947a211443188a70e66092a116ca6b0d8e26ac36287310572132c38c822d126624142c8891f0cea229c3ff82690ce6233a15cc2b904d326944d186890d8e26ac02680030d8a2fbc25383130ace0b3c4ae857f0e2e00546fe85d5110e24cc13d891f0762110462c82bd086a09a2167c9a50c9e3ea215cc8cf0d8e26ac026898b0e3224144d282cf166622ac45688670f46252416e82b8859f241c4a58aa305ba22ac45688670f460ae63628353029e372c1ea83810de21d842db8606845b1db411642a192920b3c48f429f89ae1a0a12ac067009d06c601b81b11c1d081e16d825507121b3c103425d949a0a82067c7590eb60ecc5ec40c7886e382a026c7170e3201345f78a6b019e10dc3ab86df0db609246fe868b050a2d043a28d010156031c3df827d04f624cc2b7825d083d033e3a28d01015629ac5f780c7009a15543b5875d049e033c14f80390dba37f4345888704fa09ec49983b1123d0a7e01a8504819f013412786d9154e15f401c8dfd0d160ee41da8b4f0571031e02680cf086e1b7c6fe82490db61d5c2db8d0100061d1438a8bef14d602ac34382850e6a229c45087bf104e09f413d89330ade0cf40638918850b0cfc1a483351265033e02680cf0ed615547de80030e2a1d747128ad7049e00e427a80b50c3a357c0b180170b6612c423040cf809a15543b58003019e093c38a8285076a28bc01c84f5016a187408785b30962117a142c29f17de24cc13e87451a0202ac38c828514d50ae67358a32853f2fbc4998719009a265c3b587230da629ac73582b9178e0a7c2b588a70e6d15ae13e87ff0536151e02e88ce857339ac4d282270d262d02067c76b0eb9013638c876b0c2224cc00187450bca170438a8bef1a0229ac3ad875901560d241c085b7086e0ea42a382b912fa25b44a480cf009a2f1c11342b98752000c49983490e8a02ac4cb87bf0ad61edc42c88a70fbe1fec30982b90b121ce423586851c461a2a309c76b178e2e244f283df1349151e001893306921d14055899712fa25744b6841d0a8e3eec57f8845019d17063b585c08bcb1dac30885e5169d18463ad8759076610da2f2c56f126609f45f745c18eb23ddc21b457d87520eac01c84370ed6356a2b7c76b076217040f0875b17460c042f384370bca092441f45558ade25b438a86110afa1dac39183a70aaa15e42a189330e2e25244d48343102a25722bec717132e15bc2aa85790afa150c35a89330e8a02ac001895d123e10741418fbb0c2637f44268aa70b6e1a7235ac5791a09184e51e8de08aab155430883b1070215bc2be87150e3238a22aac611076a0ecc01c876b086e1d6436c83b1070215f42b7855512e2234c4908d0f17dd15562b7896d0ade1844309857d0e8a02ac1d885430d6a268c5998b3d119e247c4538a9f089a155235ac5790c220ec41c0857d118a2454687871911f918462b7857d0a861dac308881310621d6c35a875d086e093438c875d0b6e29ac3a280ab106d20fe5758d90906f269448289a3119e0e64420884514fa229c34e8e9b171a2522418c8130c2215e42a18a6b0e621c644ae85910e2e2052412c90512fa06260c488ce902b265c345841d1ab21ce2026c9a9009a233a409c56f12d91ad63b58ead0d691abe3578b2e9023094c38448058002))) (q (q (ReplayFast.packedGroup 6 0x2c0c20e8841108a3eec41388a7161216243698cdf08d619ec2c88d3282072574188894881f325b45f7898b0a8a204c008800312fa14345518353109e14b445388a111562c944228a9f104e219c0a38b630b12162c57e844b093a130c08184f10baa20ec3eb80f681e72fbc4678df501aa204c008800312fa14344c584ef108229f442540d581f21ca406a872d01f1035600880f301aa1b8c10583b10e3239ac5e7420b802203cc0cb40d581f215fc4ae8fa90022000c4be898b160621144538dc9134a0354499873706922fba0dec54513ce1bd457e410392da15144f38afd0a2e2fe437a40f9802203cc3718813000625f4286898b0e2e2fbc07c810315921cdc450880d104e162423581bd07020ec43a989330baa3c0c6918dfc837b0af403981bd0a8a25b20dec737114e2a7c63b896c820703e40798011037a065a07cc7170e32004407986e302060c0407c41bd80222fbc38b810301e61b8c001897d0a1a0e041d88cfd076e24cc2ea8c971bfa07ac38a83bd053d065e3ae8d4d0959040e00880d512661da438c80f300061cbc16283011bea209207cc9490022000c4be850d10d21ccc39b8aa311163852079c0f30e2e0044001897d0a1a262c3988bef01f21ca42b984650aba37f434588410f6e09f449984cb01aa092a07ccbef0022000c07c81031f5a14e422b87691a82065c42288a71546288a081c103002203e45f780030be62f6429b8cfd1ea60aec0da8245002e0a1439b821d114e21140cb4103802203e45f780030e621cac17d8dad056e11943ae868b0be62f6429b8f53043a092c0cb40f98a7617cc2fa8cfd0f863642079c011060215dc0458c1b18260afc2f9867e81ab1da41e240998a1a229c45088ab108a209c43385210b162c1c28a803d00c1004604c8011131626ac38c8bef01f224cc006897d0b7a040c4a485bd0a1a1cc45518353114e22840f88845115e209c3a682e70b9e16242c58b110702131406681050f7227641a388290fb220d401580f701e6331c29280d50ab20ffc24c82810842220c23b4103926600344be850d055a0f0c3be84b5067e1cdc0f888a1115e209c3a682e70b12162c09184c5103103e65f780990dd6262c6358b2f1166228407c8bef04fa1c5c4d588bb0f6e00346fe897d0cc616f468a4099813203e628688528133262c5f780110132229c4228add134a040c49983491142209c4d587190e2e03e44bc88bb001a09a4467897d0e92206c27585f90d9232344b685451649040e4c580110132228441389ab0e621c6438b8bef01f20ab418c800d12fa269428685bd0b12162c2358103031e1d343a482e702461b14364888510320f0c082410393560034588897c813326ac4d28bef165e24cc006897d0b7a1c5c35d86630e6e0d6419f8ba10e661c642b58dc91eb60bec545839b1b8e12d414280cd170e1e4439481010206216442883ef108a218c13984ef01322ec446640f99166297c4288c6b0e6e24cc19f800d12fa269428685bd0b1615ac0668dc680231c5c00840f7807a03dc06a4011802200344be898b135616f428681bd116a22cc45b884514be214443387330d761cdc2c4858b0936198c07c8211041602620dec98b135616f428687490d8a06f44208845104e229c2c4873319921aea0dec1bd1315082e581895c837b25745818996831f08b459386ba8133256c58c8ca280d7017400040118e2e262c04c800d12fa14344d581bd031e247447588cd05aa1c64008806b120624cc02e8add02a2210419f8262831f262c04c81bd001a25f428688ed123e233c5f782d5031e17120dec4a70e620c4438c82a0813302644c589ab001a25f42de850d17de1c5c0de83c3123e25b413d85450f4a088446789970afe03fc31d8863041506f604c898b13561d5c006897d0b7a2fbc1468717083615fc1898015037a30dc35d41bd8a1a06f400484510402342c4598445054e0ce20decf951b362ab45c2869c8133262c4d58757001a25f42de850d17de0a3438b830f116a22cc4228a5f10a213bc55187330d761cdc2c48685067e11ac65988cf12920c4c00a8099171606f2187c573131626ac3ab800d12fa16f42868bef051a1c5c3a486c510ba11443c58eff061e26942b38f95132e00546e48869951a16023c5c9ab0b7a15cc3c5485d9d4e1e2e6b98efe8eaf2fbc4c589ab126631ac45986870b7a214a20dc28d1356262c409841b1546289c59c88a10eae231a0a4c78b0291132e265876d05f607846d08a8b09be3482429c00d12f9213e663897c878b0f140f048498bbe344a07fc84d153e28f445a8aff0a42106407f4837916a1ad445b409181220cda25fc4bf0f723c92418c1070f21205602b805f13e5204e4c5896d0b8616e43fdc9ab0fbf000c4be409d875602723ddc94d05a624823d9c43d16d51e562a48ae48ed7041c21141fd9c0a13e427f81fd007112d617d8a8b073612d46e346b5908a2a7c35a4757915e2a9239ecd4d08911c8e42d8d3e8caf053c59243c587623d4c1e2813d0272195a38ac1e1154e1c5222cc75b08b219ea38acd1f0eb20ef43ae46dd806e00cc05843bd877a1b7467e43bd913e0ef218ac3b1062a2a2237cc9fb16f91bc6348868f0f591b7e4c88973137616e400189828d6b219c1054309861225b2358c7950fb90a8615089968d3b2e2c09b40f5889e0c4407a42a1920a) (ReplayFast.packedGroup 6 0x224452f8b33134905be00689a6808f26a40598c590446000c1d8827919e20b140b78073008e1c9c448888f14be29f4142817712dd0a16039800312fa31dc4c6817780e6000c39b8b33067e05dc54486d9026a00e2023c00d000625f44d789730dbe26442898be3109a2a7c4288c3d0b161624348866710aa2d940238470844700344df40b3801a000c1d8827919e20b14039897d0b6e04f45ec8039012e0be417980b3016e088c4b9894f12162a8c4538a9f17c613442a64223800625f44e08727111e29f45f1894115ca23fa080c003020225f208ac33504460cf2002c285022a13cc0028a88801719f4005867a809f018c027411b801a1d6c08d8760853f07fc1d688b085371b6c01c410f802a000c280857b086e189430e8469021e12c42d9405b8ac6147c290805b0c65085649984b7042a1c9c14d8f9d11f50a6e16f878d118508560068991129e235448589b905ba36ca0cbc3a7032e1d7410a82bb049a2f6210ac7591eee2f620c0c18104290a1626f84d30c3d045608a837e84f3060c10b8b80826f3a244c540db97161a0433e813709b2036a13ac2df0fe509a62ad88430bd614445fa426387b633f404585f30a7d051e3b1814684b70a043c942598eee0d941d08c790eb62ea422442518cf60b24383424b84d63daa116c771045a2f6436d8cac845b1dc465785c08457095c62c81ff17b1088e083800481df14042b680ee843b226c3d1888f13de2244407838304390886382860d0e0d0876141834316b62f5c19181ad04a1086606d821790620cf20b8c3530b5a09ec0b841e59e460792106c26f1521082e2808702801707fc0fc8481007211f4252800a83db29fc60e41e984de0c0c1f841db8d3227da0e6c979069907165b98eb6835709bc263411b886e1e2207dc8310669035e3fe880f028900f61a0827d05be22d445988b90ffe203c3d18ae905360c8c70f83cf041a0f340e280fb0456046c01e80d682930ec436c8449017e04e40a441a98e4e223c53486e713f1069e44c8867017a310440c40fd9122214452f8733061603f2006c00d14d5064643288a7116a2d9430187330e6e0bb424f835c831f1c3c0a9ca5f10a233420a5c4ad1581051e07c81468293085c66682c2828f1a8436984590eb104ce5d38de30e0504ae2b881650c2104764c5856913821594081c8cf0636257207bc5b905a103d63b782670df61d7a079c3a9075600e43b786d9083d01d613d807481ab0c345db40bd9132219c44788af0dc102ee17784ff09f231343cf406f84de3ce2026c3ef0dfe0fca006c719001900fe01481a8802300e427c85df1dc5003e0378f6a801b003c13c8011001a003c2278d36801b1c5c4cb803f001a25f4007804d017602f420a856112b902f638b800d12fa14345f7800f00221a4c05e88a7108a1ffc3e8852512be190c30d8243127d02f638b869317de003c0088aa3134a186c4a440bb809a1c5c01f800d12fa14345f7800f002209d42928845114e2a8c39988c30d26186c469404d8a8e2fba01fc71716ae003e38b80110af201344d580d51266003c07a877b0e5e2fbc635884d007e02ec17f8af3017a00344be81ab17fa341c46340bd8022003c01f800d01e625f201fc50101ea00fc68480f7002e177c2f180bd1861003e06a8933002201344d58719001e00fc742400f8022013406a893313562fbc00780d512662fbc13e8011020601342bc87191cd626ac39b88a70ffe297c4a487db119e033c1898153123d040e38c89050022013406a8103135624cc63588b3001a13b473c41038022013438c80d5007e2414499800f1355035600880d5007e047206ac7310022013406a81030e3200344be850d135604ac4d2856b114e228442288af104e24140998313002a13b477f818f08a21624220846b163e159c33d822303d104ce4b68399119d04ae008811d8e6203546058103801a15e407a85010ef61c6407b81030c3a189407782db1e32043c0988be4820715e407a877b0e5e040c38c800d009a17f45d48133020a076c20141038a0200d40778bb51aa6134207bc5011a12069c26d8b7e81ab00344be80110af2035407a85010ef621240798fbd1a12005c2f18469017b02f401c84b3157103ce008877b009a03cc2bc872f058a2fbc07a86eb0e3226ac05d81bf129214345518353114e22b452f88450ffe1e8c067814b117e07b402e824300a614940c881cd08320522079c5790ef61cbc1a782fb0175035600887190af201344d58c0b007e24144a48aa314be2124067891f0fea0862067c27b070e04aa008c7190e2e004406a8bef019e03cc3b68997123e252413d8ac9058e03dc31c829881ef0044001897d0a1a221c34989a481e7033c008800312fa14344cb89a51b92193c453895d108a20b42c040cf97de03cc06a8011000625f428680cf1f9603da07ccb550b622f6470540cf8ed2000c4be8dfd04b62a9c36985b717b2033c2df875b048e39ac34286830e7211ac56840f78022000c4be850d0f7e229c551876904b22522079c011000625f44c588130e2e03cc4b689050a8a14347c788a7114222ac4228a9f104e219c2908b6318d231dc2c4858b162e18141fe80f9023a1efc2ea80f704fe1ac207cc54513ce31a45fc81bc81e725b407c80f3134a1c5c06a88130022000c4be898b0a8a2fbc081850d0e62247c4cb894904f6)) (q (ReplayFast.packedGroup 6 0x1143698a1f0b7e1162036c94919be01144c58949126608b4001897d00da144c4b6406d845a000c4be89a900da01e62dc896c80db011411689c10da61dc4003800312fa01b44318bff0c0609bc6df406d90a2162c52f818f0e6e0c7442a40458da6001c036876f0b9a011405b8079018e00343b7875f134e26a448f894912660b4c10e8bff139e0f7c2a940b7808a1dbc063852280f3031c0228949001a000c4be86d30ede1734022806d1c3a25b42898933123e0a0c4d38007132e26a41a182d3016e10dc01c8119026202fc4e788a31122223c790869b0d3227bc53e88550c5618b403c40bf801a269c7158abf0aa502de369876f016e16dc3ac40b7848e000c4be86d30ede17344b685131352381c341868508d60fb204bc00d124625cc4988938808b1dbc1ea4007800e1dbc36980451e221f1a022c0070ede281a003c6d30d3e19ec235800312fa1d14375816f000e2704022814719ca337c04b809b0e3e02ac05b87610b6e135c05f858910b229d413b89c70e4d02de0018745015627044be83b1138e1c9c4488851000218542c440978da61a7c0228147000e05bc33d89c108d6000c4be87450e3e02ac04b85b709ae02c45d48589067e21643f4884511561cdc7c3409798b212bc4828891147a297c2cc8aa30b290116022816f000e025c0f5869f0da61c7c38d89330ec21d641c08f11120a1dc464d8c970c9625d44a8841305be17ea022c0070da61a7c33d80970006135c36e840d1936192a003c6d30d3e19ec04b85bf000e011416480b70da61a7c04b867b008a2f643b080ed007204ec76f40ed8da61d8434f80970cf602cc11684d51c3a022c2a040b3942e33940ff803917b202ca003c69f0da616fc3b1822d0cf6025c00180070ec23c4407683b1076a0ccc196803902da121c26a847d0a8216bc0f28d79022d03b636980070ec20e0434f85bf0ec608b4006871f07d20852003c69f0da616fc3b1822d0cf6025c00185f517b217cc0b681ff01c607d438385af09461c7c246802b06ee001c0788116808b000c116857501da128c2668d71081a0114325871f10b503b62ba8707047a084c138801508ce11a421d840c816f038c38340b3890e13547b58540812f1a7c200406d8ede0b2a023c00d000a270c006806d000a0ec400180c7012e1e6402380370db6086462c82450b6e1b74678808b0ece26e41b98991129e235461e8863160d011e1d88003008e09e467882f3054a2a2418a813517b211fc01c4097801a0014390406d801a0ec4161800500da06cc46d406d801a025c00283b1058606e403689c2812f003400283b1057a0b0c1228335054a1c82023c1af008e03ea036c42b018e0ec415e82c5000a26a43458733114e29d40b7811d0e4d0016006809704ae0ec400282c3048a06045c08ba5057a0b144d487450e3e02cc06381b905fa10ac32583e9082601b405b80ab1d9e28fc39340b3801a1c7c04b8257076200141618b81048a0814012802903022e9454482bd058a26a4001842f1d6a03b401c842b03aa192c08d89a70852137426984670a8602ca04bc3b1000a0b0c04b8183048a0cc40d74097812e04141d8833d000a0af4161842f0e3e2cac21583e7078e04e408a883e812f04141d8833d067e001415e82c5058626a404b885705fa10ac0e8842f0236192c01c84df09ba104c2a0800d0e8a02ac2a58ae3001a37ea04bc10507620cf4066833f000a0af41618139022a10bc67a8d9118b20f9c2db83b1000a0af416289a90e8a1c7c0558173012d04561d88003006a00dc08a81b882730ec419e82c3000610bc08a8e77001a0ec415e82c319ea364462c83e70cb904161d8833d020e0cfc00282c31352000c3598105027205dc0dc8bd9001205fc08a864b006a150429d8455087d05de4d48005020a041c35980c707620af4161803711be093411f81e10e0e192c25581770a06114c29e41e185461c8a0bbc4ab08ba140a09cc0c707620b0c09c81b9049a1b7462c4139801a031c1d8833d0586000c004817f022a00d409c84450c96104c50680b6820b003408386b3018e0cfc1d882bd0586215c17e81d10c96104c0368551016f1d140558b3b0e6d01b65ec853b18b2150422a86d9152d00161d88003000a085c19a4005800a0ec40018047006e0924122823d18b22cb405b833707b205dc3e486dd00da1c7c29b810509221044212864707a105de0068003076200140238249165a091405b833707b20cfc67882c518b226a43c485e102ee0bf44d3854b15c505de00682c5134e05ce52e8172816f000c1d88005008e092462c823d048a00dc7398791004e124405b86dd0a6e022c2088649084a191c28180190e0e078c56640b7800a000c06683b1008e091467882c504922cb462c85b7135225f43a280c70bc21dcc4e58c9301560bcc04b8173112221442c54097801a000c4be89af13663b3c1978b94808f06bc10280250f2100161d88003008e07ec00240479bda0452002c71f008e10dc7cb8c5903ee000c1d8827919e2025c04380af016e001401c4097808e031c21b8f9718b2000c1d8827919e20b144d4800d1bbe1b944d3809709ba02cc2a1853881671c9c44880b312962b9448340b394be30d2023c00d00060ec413c8cf1058a26a40598c5903c2011c049808b00721b643c4879902de00341f480030e4e224451e858d0e4e) (ReplayFast.packedGroup 6 0xef64e683d7128d0c8638883210b150ede13e8932876b0964164437584c20cf40e0826d0d4a11841fc429b847a1a020acc0e102562f3415b409d84de1dc404e829a8257091433d411382b20eda064c7df002a05942bd8773176204ac0648cb902260b442f384fb1abd04ae2bd8165176204ac0898374875710cc15143758aea005422d83b4854707e472189c905463b121b0c16503ae27241ba83611f150dd60b2833d06ea08f46d3806300550dd67308039050a0b220ebc25905b20eaa0d2c5b70591057e0af867a82f719ec085815f847a00aa065c1d71969003e0b2857b176205ec00783750195045e3a486d70c0503561378a770eee0352031c0e10812045c031824505950446359815f06c60132065c575002a0ed41db80cb0072003c08881a4876f02241dac57510790dd600a84f50af62ec42688b9681ab0dd406a43b1923e27140b7429b8ee209bc65a8bb305350eae19e83a984b209e416443a3847a0b22064c0c907c21882007cce1001d075e2a7826f03ad0e0e07082ca86ff0b944674377920a1e34467437393920cda1aecc0519110d3e13582c8869b21ac13542bb856e0b1a081c6a70fea36e431040af8eea1f343ba85011876099411f85010eea1c7416182bb020602bc239434780520094168433d84c209c4015433988ce1374203433389f219ca198c247059108363c0820c865b0984138802b04da1e045d9870d13923b22195c0e7050a0b1a193c26715223d2a191c4f904f2188a18ec3930f710c5e2a18d2d028d0c560e084ff1dc50c4e2078986820f09dc16482c7020e124c53d8ede8623313c163430f915e1edc332874886031ed4382824f0493092419a405f80be0d6c0a841eb892a07ac337424b854a0c020eecc1b0a76077412541eb83d60dac19a41498ec634e40a48b2c861716f40c84301854200aa036c06d0a710a7e14f825700710bfe19f832685f71dbc3af40718ec634e40388bd882a714340a942f3874e1dc436c875a81fb144c44880fd0d1e30f2176c50d15310b7e0f0803885bb0584138861e85b7275435341bd8b7206f207fc5cb01fd00b62e1802c82af0bcc0ab4215845a085216cc02511d10b562c385fc85a3161c2d942cb8b3a25f2164c59712f90b1e2cd897c856f3d8c4be40df81be25f2153c48512f90a962d4897c8547164c4be40e181c225f2073c0e712f90a862d3897c853f17b44be42858bba25f213cc5d912f909de2eb897c84e316944be426b8b4625f2130c5a112f90966244897c84af17a44be424788f625f2122c48b12f908f6241897c84571bac00540ff8a2603fa032c30700c9089657d8f2682970e9c0a5421f8ac61bca10ec2f310050866307816e825f07d4097421787462b6210ac0c704b106c63b88506806700cc0d8421385de3c3208fc2f1023d07ee40b821e83ef1de42aa41f58ee212f20cdc30303350796014826083c315b442440b78f7602da0eac56f017d03c63b18530803b007407841d19ec205ba0dcc55302dd01164468044832b167c4be418f8d4e27540da818e821f22f43b7810e831f022c17e82be809f3dac02741838e4e183c7b341818e4e05fe48f82d9119d05de63f88a4801b003443d4173801a1b7a0b6c00d0fc1051e00683e2827300341f44115801a152a018c00d0061040e0068316820300344c840f1801a253a076c00d0b0502fe0068922816f00344d940b3801a1e0a04cc00d0f0901e6006897280db00342c24069801a242a033c00d11a90116006899c801700344e140078fee0e8c1124003801a198c02280b700da001c4d387450156000c4be86eb135200344df898b00f22b943ce800110c6224430286030e4e0f2c39b88a71142026442288270f8a37842c48833093a0ffc60f40078da601a400380ed02de01b402280670016274c3d94067942e383401c876113fe16dc066810102062162005c6d3008a01b41e18069000e03c405f8f29000602dc2d785f30ec2285c672867d0cf6002c196847d016600ac0b68067022d03c6006800701da05bc05b804500da0f0c43d89a901e2297c551890481e3224411b8726800f001c02280b700da02fc0b780f107861b0c07b410582ce247a081ca7501ef08dc07d40f19352265c1e180f701e22244393865305d2040a07bc00d07d20c6c75740f194be1fc449940ed817e1b4c62c829f17b102fe0038bff02dd01a605f8685016e011403680f100d226a44c580f70e66229c53a80ec81ef00342a889b91272235436f83430cad01a6006800312fa001c02280b700da1a140788ba7134e27044d48733114e22ac54f8a7510ce1c9c4b68bff13820f0c162898b132e3d843298c7700d203dc4ae8073190503c600680bf0d4a1a8c34280b7008a01b400386d301e2269c11b8115020a04d60068720820b022c232800307b633bc3aa8c5f0d0635c42a040f1816e26a4006804500da1a144c58733114e29d44d380ed919e0ba419540bf8d462e9c342806d008a001c369816f01e203e405f86fd01da041409a8a170be6150c757843b04d6065209ac6d3142e3834693803881e305bc02289c10d0a02dc03680f1022b26a4082cc4301f7273c48f40f182de01144e086850da6000c4be8c59076216dc0768733114e2a7c53a8727058a0af40398be312d903b605b89a8817f3164115876b17b101b600680b700da269a05bc6a10ec6)))) (q (q (q (ReplayFast.packedGroup 6 0x6ec4a480611315021601f8a1d0e3a3d84393888f115e3a7c350874b0e9a1b142db812b19ca0aec152817a80c3247c499810505a60a0c1ee888f0b92010e45789ef02d500fe38d816f13562524004803f1316156c38e86be807f265c004803f1316287437580ad1bfa268c44c8867111e22bc44882ad0e9a0e04021806117fe36644674043915e1d24366808505ce156c53e8a3d12da04dc2858042815b03dc5e9888e80c314cc44c404390aa2fb40218b450ca6053c25f8608807f25244cb8009143a1bac067871d1ec2171c2e480db1bfa01844d18c3f111e22bc3a583890f7a0e0461f889110e61ff451e855b1bf2241405681eb007e27e2030cf6100c217243a389a30d9e0f240814061932e37f40308e9f14720412081c7f9187e226c3d18bff0c32195418d8e99041d01864d187470b92171c2e186cf0792247c3e287f905a6059c448888f113627bc3d18655041e05340a7828700c209ec5fa40db801237fa01fc2750d1a1c4412d8419007d018651e828700c209a2067c009131502be15083a2815b2fac65b40538ab62512004c00902dd00fe4368a3d10aa0a5432240099356252450e80cf001200fc2b1871b0e3a1a843ba805317fe06fc7b083d30491014e50e80cf001200fc2a180af00a61c7433186eb111e226c45787a30159014e38d871d0d421dd4135874300a63d8412482770205014e448888f101e22bc02940af943a002435080af0b561d040fc80da815f1a8477085430eea02ba01fc949143a033c004803f0e3a198c37586bf1122223c44d880f115e1e8c02980ad8b9e01fe6fc8933120a367c3a582311e81014e350877512660e1440d8b350b6e1b143d3815a807f252438e871b0d7e223c53e88910ffa28f415f850d0d421dd44cb81d1120a072c03d810b020e01fc1c08743067e0dac029818d007d014e02e8053015a09720c6c1bf07a6233c4b682fd06b9056e13582c70e86033417f40af8e860dac1b684ff0652189c30e815b13aa378c1058552801326ac38d80af0012033c50e871d17fe241430c818d0a92158c0e9c96d119e06d645e82da831b14346fe86bf112205165fd8932815f033c50e81450c3215b43fa87750a02078401c83ad031a189c0578a770e7e2dc20c6c5ab0e8207ca0a2c0090e3a18642238e91120a14346fe86bf1122223c428885514fa09fc140896d0b962e642028588820f143465b407f8b560d3428f820908322052004c0cf143a1dd438e826b00fe09dc1f082c71e2a1a9c0c680191e3215041918623012600e427f848f001205140838743155a1c040da8bfe828b09ac3ba81451e8d01fe4a4807f0e3a074c74886be83a709ac38e8891111e203c4578e750b6e0b1c49980cd070a387c482407f84d6287438e80cf0eea05140e9874306d600fc4a4833f09fe091c7b084ff0492223c44d88af14fa1e8c03f42478f9a0a2c381826504f21ba203fcdfd0aa60acc1c0838b0712091c2db89a30e9225b4482807f11c1091e16382c9048e395203fc6cd0e8e25743de896d00fe096a159c74d15ce0f3a0a2c1d304d629dc39f80e116fa0fa416340cf819e05ba069c6cd17e9033e4d58949143a051406980cf0e3a0ec435086630eea1bac15981bb169e0d3c188891e869f0ec440f888f184624144998f4104a61f344ae42b3923e1a8477089d50e3a0ec41c3810b0e4e308c58589050a8609ec29d80730566202445a874b0d8a33944ae81dd119d042e3508775111e226c45787a30e961b1408585ab080d0c4645789ef0b9e05ae3f38d9e819f26ac50e871d0e3605140698949123e37f41d8816b0e4e150c286890504f62154067416b91221434789890481a71dd4135827707c20b1c78a818d07fe15042b880d2828b1c6c50e81450e3a0ec43508775049205ac4d58a1d0e3a22445a781bb111e22bc407874d0b6e0c4463d896c86231a843ba826b0e860c44499416b82d626aa15fc6a10eea09ac1ec8f4682d728740a286a10eea1c741d88249111e22bc74f816a84931c9c5ff8543022a154c280801506721c0a0b5ca1d028a1a843ba874d0e9616dc362810b069e31ec10582be828b1c6c4d58a1d028a14043ba871d07620434447816b115e09ac1248e750b6e0a2a124c71d076204340b5814504922ffa0b5c88f115e05ac77f4249943a14043ba826b03a623d414582790072099435b870b06d60922145c61d0c463c6c16341d384d60caa0a2c3cb0e3a0ec42a98727111e22bc448880f0ffa0a2c77f8e9f0e961034482893303a60d040a2440d943a1c741d8828b0aa61c9c44d87a3111e22bc3a5874d0d8a16dc2068c7b057d10363ba826b058e038453b84078e860cfc1b583cd09fe2042145c94b128e2504489828b11f5100e482887f119d10066cc83ad05b50f4e1e988ce87ff09dc29c43d3831e23b2107c3d3041e0f3a1fec75116090fa613c803887cf051459a43e385a62d6a03dc50d17d900862e9807b0041057e356815e869f09ac1a7823d048a0dac01582bb01c210221f0c277069d0c26403830884b709fc12d43df8006002a1edc9451542246a1ecc23d059605660ac80e71bc50ee630c816e836b06d40f142bf9b4a25aa0e9c727111e22bc73a816b8b9625b2060c2bd057e0ee4669816b03a603021ebcc9f0e9216f44b443d58b7216f44bb43d194b231ec4b443cb885a26821e2c1b30d11) (ReplayFast.packedGroup 6 0x224452f888f115e060a06dc39b18ba036a0e5c0cb032a09641b941c593162414499880b029d060e5d089a3123e090411781830f59069e44788af0b7a296417381a6806f00dc36a81fc831b2abc3824185873631746e3833516e609cc1fa4183973a1ebc3a4874b0b8e0c720b9c42b042e2dea091c8271a2a048c2c5400980120d1a064c0090191043e004810e82e3002416840478012011a002c0090009046e004811a82db00242c8416b801219d2053c009014d059e0048e4c82bf002428d40b3801202ca04cc0090131056e004892482b300244a8414f801226a20a6c0091379052e0048974829300242da414580120dea09ac0090d8104a634d81da81ff16f407f410b81960cdc5be89c9053e09640ca40e98f02378c381870509f203a2083c27d14950416457838715421d2c53681290a562fd2080c38702e103fe44c8867111e22bc4488a5f0e661a1408b4091812200e2078c16300f103a6133803881c301ac44840db838a371a06cc1390a5e088a06ac291051e1e842f540cf8f02059423c82da819703845d38158815b09dc2b685011e2a187c16387811e3102760048134812f1c9c4478a7d115e049c0d4407d900a1c9a03dc2770a7501e61b1807a80e3176c58d4069939200e40ae83f280cf0be43034025827217dc75740098e3605bc5ff871b143a00240678025001228743bb806700e21c74034807912ee25a44b5891711fe1f7c001827b18720c1432988c7013a2552034c0970c322874012807100fa02b44828513019637f403440cb80121ddc04ec0d50195025e50e802500e201f4056851300ce00244d5817302da0854111809701aa0272056c003135501f601287fa80e300940338a1d001209bc17b89ab00121ddc69c83a71722052a012c06712da05bc05680250e3a37f448f807d12090096056816f0012287438e83b1123e01c40338a1d12da152433186eb131637fc1ee8b051266036c01240ad82de002450e8071143a02b400482f702de1d14137877700ce270406c8997131625b46ff865301fe257409b86b700e629243fb8abd0f6a0e0406a8a5901da20da06cc7450c32002410b82f704de1ddc35b87b51492035455e83f9189a2dcc5da8ac3032902b60b78a1d0d42002417b826f0eee2ecc6558c4d07e2292427e861880e307dc30c40678e3a1c6c0048a1d0eee019c06a83b9006a032a033ca1d01d226ac50e80e901b20ee407880710d72002413787770d6e292409c8067049604040b789970762060c4488905123e02b4467410185ee085c1fc829f16e60b1a056c27b00ba28f43fe829d0c82149a038c00904de1ddc35b8a49196a1ed43a18557049e254a033ca1d077203c4004826f0eee1adc52480d90272019c6fe80d9143a002413787770a1a02b417b807107f22af40a18381020216f45428a58820326244808f3f119628641728712815b14346fe890500d3262c48f8351119d019e50e83b901e237f406c80690202019c056830500e20eda078c00904de1ddc35b8a490d4232d46558de3158a309c56340e9845a002206cca1d0012033e0fb83b8817f05741d283f6815b01a40b680bf0202019c13d830480f727241fa40758e3e002a038c00905ee0d941cd881d0ca2338c20b8b731f16081200fcc410c06181425f801f191900fe151825905b100d6045803502261fdc5a140358aea2742012c00906ca01c401a8b8b007e0a7c5d48449004a077c0af403f876a0b1c0738038804b00241b2802501c20e0c0568259007d00d603880090e761ab475d80350706096401c407180120a9415086ad005607e41d5406185d623b201dc65912ba14141bb403580120d941cf8743066e036435640098e3605bc01a803b00c2265c01a871d1ec21c9c448803b0016002438e89050fbe14340018071161205240a2403b80120f7c00487df0a1a1c7448280350076021413d80531bfa215444880ae807700243ef87450e3a241401a80750a1a14a47b08727112237f442a803b019e2d3a03ac0ab1ec21c9c4488dfd1f96215201dc50d1ec21c9c4488fcb10aa073c393889910ce223c4f78891147a143403d8989133224744cd861309de0ae428c80e9059e31243c9878f0f7a1f2c01d807480f71c9c448850d10aa1ff451e862d0c56289403d8275102a184a01ac16f001200d4078800a806b00241ef80090eca00d42f08dab0b9a061408282a90776345c0988a530c3104160048035019e002a01acdfd0e3a00243b287450156002c0638b4f10aa0c245ff8619002a15ec2808b530672225417d80350775033e3b180f88163377c50b403f975202c2004c16f019e002401f871b00c304745ff403f935600fc0048a1d00c21c747b087270cc61bac4c580db8b7a143406d888e819f018450e803f00121c740674103810a0b4c02940cf82de26ac1d886630dd6033c07b808500a62a8445a8a75015d03de393888f115e0f6c28680db817a3452067c3b10cc61bac2de89451236240413d80af070e0c4444740af82ce262a030c16f129226ac50e803f00c202bc06783851265033e067855b143a00fc03080af0e3a3d843938891111e1ff440788af120a24cc1a083e7103502be3508159015e0a841ec40af88460dac19b833b075e07e401c802b04b20a941c140ad815e0b1c152802a810b156c48d4061801208dc4d5803f0cc628743758009010a)) (q (ReplayFast.packedGroup 6 0x3cc476865f02ca1dc4280857b0bca1e1c40b80f507e901e6033801d002224143ef81b1018e154c03c8189126501e607982d680cf053c37580110fbe241400e850d1382038200bc16f00220074482814f03ea005a00ec22d0021006621c8bac802f000c02387df13821c9c4488c6b125e24d449685b901f900460b7801700220064482814f0dd600743ca896c803b00740c14017920a019c00b801101fe241403c804080ff024c1d782bc80f3178c0448a7a802f26ac482801700cf004400c8041029e1bac04d8ec300f9005e4828011002e01060a78949119e158c57240318a1a2c4a00bc0ff0ada027400880310032005c0a7894911da143455180951142247c413808b0be200e41d6853d0586306c21c824d036e08fc2db82210b161acc066804e802f026c2808529036a3b3421d8039002e268c0a789491d3e247c1a9880104f6097c3f58cd71012015c02080d2802f1a7c5b44011920a006400b8011029e1bac2a98727112207144b64011802e00c400c80ff00220e7c033814f028e1bac0c1406b947a01ac43540678bc605743c0857101123b8c310814109fe04240b84011802e00c400c80ff013a00440a38727112228f463088ce80231e040b283270021005e00b814e807f224c582401781fe027401880190dd6005c047803e802f1bac00b803f80ce25b200bc781007e01e404880170c0e01fc6d383e51f7d024601f856d0a021e042338227087605c401c826701e101fe3c08f1d02ca3ae44ea4079807e15b43c0820d04de35840b88163016a03c2018c16f1356053c482893300f200c408c80190dd631ac459882104fa39ac4a48df900fe0bb459a866b0d5d01e64d580791209023e0ae87810a0200f203cc03101fe24cc0a78a031d86150c1a4827d02ba1e04280803d0c4a04542db813d02a205dc02881d505f20312033c54903962c1201ec5e30ada1892018c16f029e241400d814f120a019c047806701fe140400c85ff006202b42b1803c80631e0403c8f1d0b6e0b5419984df0d0a358439988a1115e1d3447680311265019e4d5814f01fe0064482809d126609f41a48b2f114220340338091134625246fc82ed1d0219ac08340918a021a7c6f1820b0e0e0784071803880cf31ac459834904fa100c78e80670b6e3972047c14d127a25dc040cc6b01c900f604e80ad03da24cc735801d104200f41c28bf70d3e378c6454079822a24cc501814e807f15b42808781194a18740b189d50d66099c3e6403d807a31ac410889111661c9c00e81d9070a3d041e78b350d9e29b4129808f0d8a2cc4673403d925a00fc494401982de26ac4828019007a053c4a4896d007f3094582403d803203fc04e8635029e252401e895d0abe2b9201ec949029e09dc01e8355119e139c48f88010ffe30a4080403d984a053a00cc01901fe027431a803f007a053c4d188ed010225b428586e70a922c14448888f147a297c43988af14fa18045d08241024e1eb401181a9079220ac3a582330cbe111c03c88cf09d228c4210862f0ce102060fe865e80f31e0478e81650bca09e4142833d03ca00e201fc69f03ae27240488de30656098401f833c807b083403c8da704e21acc1964019935605bc00c803d010102b639380ad112102060a789050aa607da01ec01901fe1bac280808101d224140ac814b1266059c5828341007a224440d80d7166903a64828e6b013a24cc6358821112222cc3938543022a00741c2881b166a0f342db86c504a60b746de4081829e027404080ad83da2412040c7810a0222444598727022a3c742f285b704e20cf43a486b30d8a020200cc905029e006400dc93318d62244611895c8033241400c8e6b01fe14a42ff80e9015a24cc63588211166268c47689491bf2081c00d40ad81d2006407f85290bfe24cc63588b31cea02b463588b3100e09f40dd891f14da1f9c1668058815b15b413b81b5015a0ffc29d826104e20c4c249819481d3006473586eb0cc624cc635882111662524157807e80370abc5f44019920a053c04e80ff03fa03a43c082770032006c0f987270a86051c4998c1b02ca09f463583490c42201c4598271067a05441368051018601cc46e80310d66063200cc0ff013a006434286b304e2058c6b38543105d006613780ff0f0232d43da824f049a0b5c0a380190e4e079c0f1889105ee061c3fe8c6b169e2c6c46041fd8f0209dc78a81fd04e21aca074c905029e027407f869f03fa09dc0748933062e280a0fec78104ee3c543e6826d067907de0f9872680f309bc10687811b4e0c043598163064601e20f9c89103db31ac49941eb8f020c8c62683f681d31a7c07441df8cd20fb20e5c1c51121060e28680e18e4e038442140ff82de262c0ed89ab1316053c07f855b0e4e02744f88e03120a224452f8737067e08441e1802d0ab628f444c8867111e22bc3fe86351742072c4b689a311da060c62e86f1119e01740f68adc81ff05bc07f89aa83971bac3318ca3093e1284301851f0b6e14340e540ff931603fc0edc55b029e1c9c48281cf9122297c551894881ff03fc4c541c5947a0e6400040ff81fe088c39383c3029e04ae016896c81ff071407f898a8123032c74b867d0cf605ec09581ff04b20d8c04840ff8ab61c9c0a7889910ce223c457889114be156c13780ff0e661a1439b8117067e16dc0e580db120a) (ReplayFast.packedGroup 6 0x3c0868905000a073a007c01b1b6a003c00280191292063c58588ce803306fc00d809d0c6a003c002889114be1ff4635851d129224cc1a98f5b06ae100420187b1119e09fc3f681930485004e0028948801f05bc4c580051ec2076a002c00502dd00261c08eea800b053c00480050762241441182e5119e001c00c4005920a006c6da8009013a00f400789ab000a004c00d858f0062233c18680c8801f004c007896d0b9600fc007801312da172c36280070d8e04340a988908027006c6da80090036027400f891f04f6017c3fd800f12da00f40038013007e174c2e8801d0dce27e434b835911462dbc2a181b9022a014400a8ae0803b1b2c1c988b5101229d47af852b0e4d004e13d87fb12da1b1c00e88cf0582223c4f78a130702004a00fc01b1b6a001c004809d007a1fec1cd8013001e25b400d803f0ba61b9c027803b1122297c28e8ba1037e25b42ff83c30f2e1f940aa858f0cb2141423788cf022a0b0444c87d50fa5004e36286c71a4e1af401181f90679003e00d8db50012006c009858f001e00c44674013803636d400f891f04f61f7c4d5801b001217fc1e181bf00c6233c201856300ba0d6c1aa8891111e226452f88af0faa01843d487e30efe02a432c801280c7006c004800f0b1d007e01e809d0036002462e88cf006231744678005135617fc1e183550ac60174448888f113228f452f88af0faa007c5d0806111da1f8c3bf84e501462574039856d00f5018628e8f5b174227da01ec905007a24cc040896c809f06e42828114807b006c6da801b001200f45a7816d0b1e003c201403d813a006c004893302da09f42c785050805008e19583a90071006600c809c803f0bdc1cd8f4302e60a9c21e86f7082100162368004803b0c340b283610d5614d419e836300c5003e186800e8033141433640178ba60e443a64009829e262c00c87df120a002400b87ef0ab61c9c10d88ce803324144c589ab0012005c3f7855b0e4e22444478a5f115e2e8400d851d108e247c3658b9d1eb627e200bc98b002e24143ef8009119e086c10c4017920a26ac00b801d131600240308018803b262c00b800900c2001c05989ab1d0e233c2b48185067e2b8a00bc00906fe26ac00b898b001200666fa8727078604aa00bc9ab1316027415680090786233c10c85691406069c499839b02e63d1412b82a7087a00640364009801236d400d4009829e262c00b8319003a24143ef80090762007c2ad87271122226452f886717421ccc76d873716660b3c34a80230f2e20e43ee87271122214451e850d0c260a4c28f8125076611da00fc01d0fbe00241d8809b0ab601f200bc0091316005c482401d829e24144c583c3001226ac1d8855b0e4e2244447889914be22bc4338ba1003a00b4399801b122e1a5405e851d0d96304200ec0070cda0ec42ad87271122297c5d0889910ce223c457809b078600542ba811315c602f41ac801b1eb630445f982290c1600e4271818a8037001c4d240178762156c0fb4009861a00243a287df120a0e9c67180170036011c32883c716c23c1428480390ec2121c2db867b0d0a027405586a91e02033432d832f0e65006e0a780070016262c31a80ab126631ac59785d5109a218c4538845037a25b200bc3a7061a304a004c9051316053c00b8c5d013a00244d582ad13820c6431a8007078603544d2896d1bfe30043768e09108e0b9c42f8819052e0484592401793560ab404d8017131627044998c6b165e213443188b3114e310445d8e09108a0e3c6348b45026d005e01a80070cd900264d5814f001231744e08727078604ac4c54009800e19b401a822303ed001e00481d1002e001c00481f50761005e00481d1000e00241d882c50ee2065a003c16f120a001c00482e510463d84467878104de00241d882d700de05942138c4c800f05bc482800905ca233c04e86350012001c1d88017003626ac156898b029e270406a896d12ba37fc4d183971802113457a80dd0cca2d2200dc09d0d3e005c00483b11ec2208c137801d04a1005e4d5814f0012208c1d888bd1ec2153c0d9809d033e001c00f8205002a111c13789c1058a1bac00b839b022200f403588631166006c4c5403d866a06bc6d380e703420ada00bc09d0c6a00241728f610786001c4e086eb131625b46ff893301aa30041738016803f26ac0a7869f0cc6111c411863504de0b8c4e086eb131625b46ff80d51802198457a811705ce21bc43088790c021b4200ecb611bc5006e1ea8116800f05bc4828009058a001c7b083b1019e0dfa003c16f120a0024003837e802310e421d8c4d1e89001e482800907623d8462e808b000e027416288230022262c0a786eb135624cc0b6816b192216f40f8827d0a1a0bb44508123061e077a00bcc6b1166218c2608121003d00462dd826f01160a7c2a08c13189a137421e84cf0e0e1acc06f804e800f3d841d887f7000e208c47c400982de053c0088067018e002400b8e6b01d500260a7801100ce1dbc07c85e1002e241400481f7028e1404077803d0262365a004c01100ce1dbc07c80171cd6178448287df013a35bc5a7801b1e2a2afc00481610532061c00e4067829e005c482898b0afa252200ec6b3175600aa00bc16f029e019c00e80170022241403c8089022a25b448f88cf11da09ec02e807700e2070c0e480a48113))) (q (q (ReplayFast.packedGroup 6 0x844e087df0a1a000c0168e49114e211428f8413153e005445e8157007213dc23184311bba25b2016c01717fe001438f802d001e00d40bf402d800a1c7c0028009005a04bc005402d800a0024041866d03462d841798038803302dc48f864d0bdd0026002871f0012002a009c255000900260048013003100a60198004803f0564169815a8033003c4e689488027004c004800f0022001400c821d007d0066009814f001200644d5898b12da00761b7894880330024007801100120c6c01f401192920ba44674009829e004c007802d003a004400489ab000a1c7c137801f0c3227f4362863112d9002600889ab000a003c162871f04de007c30c87811ac21f3c3628019001207ea00cc0051ac21b143e7803b0f020064254802903d2313413c802e80530cfc39a88a1115e06943a44019800a006479d802904f2313201dc00504de05940d581eb04c2070200ec013000a004400782c50e3e00ec01e83250c3209bc3c085011ac2023c3e7801d0d8a2ca477585b7070207ec78a403d800a15c40b282d7035600f409f83c1038213fc17a80d0807f110c002403d800a0c540d5403b800a1c7c0188010805f00641988029800a066c02582c6802300bc00989ab000a001c00880290e3e00d44e083c3001e262c1ea819112da233c4228a9f1912027c4354029802e2ffc4c589ab000a1c7c30c800500221c7c01a800f058a03b401d896d007a08f4014403d8b861aec45386b5115500a601486a3078a35da01dc00500221c7c01a800f058a03b413789c1038200f435d88a1115622bc433803f06260de422f84e309ee313401d83ee807f09bc01f80a70292042409a81950b6e045a01fc00505960b2464985b719e500f601e824504b2001410b83c5011a084a01ec005078a00f416582c919262f24109403d842e029c0a481090406065439e86828077050c3054035800a020c30c4011802200be007802d82fe009e002871f0bee1862008c0110027005c5ff4011800a009c499800f0e3e18640028217005e1c7c13782c50022262c0098dfd0d161aec45088af104e26ac52c85bd06420df2009c02d0d0a2aac009402f800a2dec109402d89ee1b543834013800a1a145d3873306e222ac43389ab14b216f41c0860502860132008c005006a004438f8217058a0a7c2a08093007212e427b8013005a1b1401788a10d7500be6fe89ab10e222bc3a5838109763d0c41a83fb134611d418f81ef0a1e1eda016c005002609bc38384e102be12a4153819b1e920122009c6d50025009e392800f800a003c03a40258ede14042bd8ecd002a2d4c234840b086e1f02010c2630009003e0a780050e3e001400780030d160084012876f17fe18642808b53086e24cc4a48cc3068622b445187a30a8618940a183cf1d06087408a80ef0ada1fd2012c68b126625244c583430ab6228a010c005001e000c6fe868b0fbe2ffc30c8083025e24cc48f828306f9006e2b188ce803300143c082ef004e058c138879f06463132007c00f002f1c7c002400f829e26ac00b800f003225ac582889114be371200cc017001e24cc4a48df912da0d0c2a48b0514e2228c447889b1e4204a445787a3194e0f3200bc14f132e26ac00b800f1266247c01e896d00420a0c1c6872711c2193444786290085005e4cb800505de0f0c0078933135625b458286e7005a15242858891111e262c52f88af14d20d2c3778017180e025c0e683fd0e9a1d2c36789a50b6e268c3c080bb06ea188c1f5815d0265003e4cb89ab000a00640a78025037624cc48f89490686002c5ff822b0c32006c017800f15c600ce0328ecc805f17fc294802f11423cd200dc98b0ab6006a012c025132d00be1c68283115e27bc01988a4804b26ac01285ff003214a4499803d0e4e22444478a3d14be00ec1a5802f038e000201ec0051d86158c2fb88ce807724cc48f838d050622bc4f7868700671f9c5368032804b00140128997003626aa019c39500b100660a78033003214a449989490686002c5ff861903a6158c5714033803200c60058bff0c32085c04782de805f158c286886b0512015402d401f800a02ec3c082ef017e0076342868b1bc61c2200cc14f17fe006408e81990e4d006600283c3042e002c30c826f01b2004404189ab0e4e224452f8a750c32002c00d8989001a27c435d829f0d0a1504049801880371c9c44c8867111e22bc4488a5f147a226c499898b069627c437788bb18822bec4fb87ad0c7a18fc31b89d9044a147c3a58711183a08d411c817c8033378c49d803880270964270400f8686247c4678283001e1c9c3d588071042125c05083ce801f22444478a5f15da0c42006c00713422624022830a800f0a34002c16f029e004c002800f001a0064482800706a6269448f8041154609ec453825f15ca0a644048a750b1e01442a1855b030e36d4086898b002a17840ee801d126600cc00d80b1007210ec5b6401b8032241413d800f000a00347ae81ad05620ad41c0807300363a5c061812d0a110076002800f001a0064482891f04f6004c1a987df05320bb40ba8aa3115a1e8c45388090ffe027431a8e8302f20f8a007c00f02dd006e00280071a4e046a00cc16f1356004c0078005001a053c482809d0c6a247c74f827b1002097c01787ff101229d402b81010e9e1c9c082881e801f053c0028f61120a) (ReplayFast.packedGroup 5 0x1e00d80050022053c393889114be28f411586bb15c61ccc3318007042225b43738aff1e3e18f4651400793560014008814f17fe08ac30c800b002a026409c87271122297c3998685000e00bc00940078012007c03f86511bc61e6c01c40058c322ffc0058009000a06c400c400597fe002c13780090046053c30c80070d16003400780210f0227f400286c5070221d2006c00717fe00240118619001600340108781000a07844e44021829e005409c86bb14c20602006cbff00420024011800b002a00cc1cd807f006205a401640078786053c5ff800b002a002418c8029027200344b6800f0302224451e8a5f15fe1cdc39984a1000d003e0048023002a0e6c6e38c93004d003600a814f00122ffc00580290272008c1e1800f01b606044488a75147a297c1a287330c7a0032008c01500210096286821e803b0074012803680531e0401a8023004200a201bc0cb086a007200dc015003500a6014826f00d2058c5d38036806b0e740ff8034802b005400b800a802b005c00a400583d2001201ac8c90009001e003861680670da4002402d95360012014ca510009009e52a8004804b0d9c002402386be0012010c3030009007e1788004802b2ffc00a801f004a186200fc14f002a000c0138009008e1a2c39988a714ea008402980af0109007619e801c802b005c00a401d800a032c011401597fe053c30c802d003a0014280857b002a11a4209821d004e00a41a28a3d1122007a016c619003a00b44d580270dd600be11b898b1292247c01085bd05a6198c07b402d803a009c22386eb01360ab408e831b000225b442688b3135614341e883d70b96049c264823b017100760a7801d0c31008e1658023047a1be200ec005003a0c1c00a857b0a023b340ce846908160cf41bc802d16ce0b22016c277059100a60148e9080571c9c53086ba803b18644d5801d004e026411b801300430b8435d401f81f62522009c0050012032c01080090196007c19d8b7d066e29bc1df8195027619e41228677002605ea010c201081227ec351829a803b009c18d896d0ff600744c5401f800a002419f89fb09fa002406586a3047a1c0c0ca86c50b6e07c200cc00504de0d7c52d83a10ee2398a007c00506be042a004c00f001200b40084009800a1c7c5ff802d001e00841de800f005a008400c80210012000c012802d00121f7c007801f0d161ccc4538a75020637f407d837d1f5e24a2010c61900420024087800a80431864005814f000a005400782c5033a047c0048021000622f44e0802d0fbe3924453884510d60144015802f131500ae002814500560aac060808703423c12017c0050012)) (q (ReplayFast.packedGroup 1 0x6c00080030055000600d80050022053c115800b0e4e224452f80070d761c9c4488a5f147a0024331801d00020d1439b8733004a128431e82111945) (ReplayFast.packedGroup 0 0x16f002e002c0a780050022))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2444153 : (runProg 6 (evenMask 217) (s2444153,get4 s2444153 0) p2444153).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z261 := (m.upC 5 0 [13, 21] (by decide))
  have Z262 := (m.upC 5 0 [13, 37] (by decide))
  have Z263 := (m.upC 5 0 [21, 37] (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z277 := (m.upC 5 1 [13, 21] (by decide))
  have Z278 := (m.upC 5 1 [13, 37] (by decide))
  have Z279 := (m.upC 5 1 [21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [4, 7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.pinC 6 0 (by decide))
  have Z282 := (m.pinC 6 1 (by decide))
  have Z296 := (m.upC 6 0 [14, 38] (by decide))
  have Z297 := (m.upC 6 0 [22, 38] (by decide))
  have Z298 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z311 := (m.upC 6 1 [14, 22] (by decide))
  have Z312 := (m.upC 6 1 [14, 38] (by decide))
  have Z313 := (m.upC 6 1 [22, 38] (by decide))
  have Z314 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z370 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z376 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z382 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z383 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z385 := (m.upC 8 0 [12, 0, 24] (by decide))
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
  have Z448 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z450 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z453 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z471 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z473 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z500 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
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
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z530 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z534 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z559 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z561 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z562 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z570 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z573 := (m.upC 11 1 [3, 27, 43] (by decide))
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
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z641 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z647 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z650 := (m.upC 13 0 [9, 5, 29] (by decide))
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
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z763 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z766 := (m.upC 15 1 [14, 13, 11] (by decide))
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
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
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
  have Z882 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z884 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z886 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z892 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z895 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z925 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z926 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z929 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z935 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z955 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z964 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z966 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z967 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z969 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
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
  have Z1009 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1032 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1034 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1035 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1039 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1041 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1043 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1045 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1048 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1051 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1053 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1054 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1071 := (m.upC 21 0 [23, 29, 5] (by decide))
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
  have Z1118 := (m.upC 22 0 [23, 30, 6] (by decide))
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
  have Z1168 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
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
  have Z1235 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1270 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1272 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1281 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1306 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1308 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1315 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1316 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1328 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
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
  have Z1393 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1394 := (m.upC 27 0 [31, 11, 59] (by decide))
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
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1439 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1440 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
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
  have Z1516 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1517 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1518 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1519 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1522 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1523 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1529 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1530 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1531 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1532 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1533 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1535 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1541 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1543 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1544 := (m.upC 30 0 [31, 14, 62] (by decide))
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
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1588 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1590 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1593 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1599 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1619 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1624 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1632 := (m.upC 31 1 [27, 15, 63] (by decide))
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
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1695 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1720 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1722 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1731 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1741 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1743 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1745 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1748 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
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
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1805 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1857 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1858 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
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
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1895 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1902 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1921 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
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
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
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
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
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
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2072 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2078 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2081 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2121 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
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
  have Z2248 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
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
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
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
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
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
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2496 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2505 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2506 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2584 := (m.upC 49 1 [53, 57, 33] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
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
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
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
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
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
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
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
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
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
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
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
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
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
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3927 := (m.pairC 1 0 50 0 (by decide))
  have Z3928 := (m.pairC 1 1 50 0 (by decide))
  have Z3967 := (m.pairC 2 0 50 0 (by decide))
  have Z3968 := (m.pairC 2 1 50 0 (by decide))
  have Z4003 := (m.pairC 7 0 50 0 (by decide))
  have Z4004 := (m.pairC 7 1 50 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4019 := (m.pairC 11 0 31 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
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
  have Z4035 := (m.pairC 19 0 31 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4038 := (m.pairC 19 0 42 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4040 := (m.pairC 19 0 47 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4048 := (m.pairC 25 0 26 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4050 := (m.pairC 25 0 31 0 (by decide))
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
  have Z4053 := (m.pairC 25 0 42 0 (by decide))
  have Z4055 := (m.pairC 25 0 47 0 (by decide))
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4064 := (m.pairC 26 0 31 0 (by decide))
  have Z4065 := (m.pairC 26 0 35 0 (by decide))
  have Z4067 := (m.pairC 26 0 42 0 (by decide))
  have Z4068 := (m.pairC 26 0 44 0 (by decide))
  have Z4069 := (m.pairC 26 0 47 0 (by decide))
  have Z4070 := (m.pairC 26 0 49 0 (by decide))
  have Z4071 := (m.pairC 26 0 50 0 (by decide))
  have Z4073 := (m.pairC 26 0 55 0 (by decide))
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
  have Z4077 := (m.pairC 28 0 31 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4090 := (m.pairC 31 0 35 0 (by decide))
  have Z4092 := (m.pairC 31 0 42 0 (by decide))
  have Z4093 := (m.pairC 31 0 44 0 (by decide))
  have Z4094 := (m.pairC 31 0 47 0 (by decide))
  have Z4095 := (m.pairC 31 0 49 0 (by decide))
  have Z4096 := (m.pairC 31 0 50 0 (by decide))
  have Z4097 := (m.pairC 31 0 52 0 (by decide))
  have Z4098 := (m.pairC 31 0 55 0 (by decide))
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4101 := (m.pairC 31 0 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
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
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h42 h46 h51 h52 h58 h59 h61 h64 h115 h122
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u106 := (R u42 Z2117 42)
  have u116 := (R u52 Z2647 52)
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u122 (R u121 Z2930 121) 122)
  have u125 := (R u122 (R u121 Z2931 121) 122)
  have u113 := (R u122 (R u121 Z2932 121) 122)
  have u105 := (R u122 (R u121 Z2933 121) 122)
  have u89 := (R u122 (R u121 Z2934 121) 122)
  have u5 := Z3893
  have u69 := Z3894
  have u2 := (R (R Z3927 u51 51) u115 115)
  have u66 := (R (R Z3928 u51 51) u115 115)
  have u3 := (R (R Z3967 u51 51) u115 115)
  have u67 := (R (R Z3968 u51 51) u115 115)
  have u8 := (R (R Z4003 u51 51) u115 115)
  have u72 := (R (R Z4004 u51 51) u115 115)
  have good : Claims4 f s2444153 := ⟨⟨⟨⟨⟨⟨(R u1 Z16 1),Z3569,(R u1 Z16 1),(R u1 Z16 1)⟩,Z1048,(R u1 Z1649 1),Z2440⟩,⟨⟨(R Z500 u3 3),Z3830,(R Z500 u3 3),(R Z500 u3 3)⟩,(R u57 Z1226 57),Z1884,(R (R Z2751 u113 113) u125 125)⟩,⟨⟨(R Z656 u46 46),Z4055,(R Z656 u46 46),(R Z656 u46 46)⟩,Z1411,Z2054,Z2901⟩,⟨⟨(R u65 Z824 65),Z4136,(R u65 Z824 65),(R u65 Z824 65)⟩,Z1534,(R Z2270 u106 106),Z3310⟩⟩,⟨⟨⟨(R u6 Z263 6),Z3615,(R u6 Z263 6),(R u6 Z263 6)⟩,(R u70 Z1100 70),(R Z1716 u2 2),Z2484⟩,⟨⟨Z534,Z3873,Z534,Z534⟩,(R Z1295 u58 58),(R u6 Z1924 6),Z2781⟩,⟨⟨(R u7 Z695 7),Z4073,(R u7 Z695 7),(R u7 Z695 7)⟩,Z1440,(R (R (R u42 Z2140 42) u46 46) u58 58),(R u122 (R Z2998 u106 106) 122)⟩,⟨⟨Z886,Z4152,Z886,Z886⟩,Z1564,Z2357,Z3337⟩⟩,⟨⟨⟨(R u1 Z379 1),Z3707,(R u1 Z379 1),(R u1 Z379 1)⟩,(R u71 Z1144 71),(R (R Z1796 u67 67) u115 115),(R u52 Z2557 52)⟩,⟨⟨Z574,Z4018,Z574,Z574⟩,(R Z1373 u123 123),(R u7 Z1968 7),Z2804⟩,⟨⟨Z735,Z4092,Z735,Z735⟩,Z1482,(R (R Z2222 u105 105) u123 123),(R u122 Z3203 122)⟩,⟨Z952,Z1586,Z2387,Z3388⟩⟩,⟨⟨⟨(R Z442 u2 2),Z3758,(R Z442 u2 2),(R Z442 u2 2)⟩,Z1191,Z1847,(R u52 (R Z2670 u51 51) 52)⟩,⟨⟨Z616,Z4035,Z616,Z616⟩,Z1389,Z2005,(R Z2853 u115 115)⟩,⟨⟨Z778,Z4110,Z778,Z778⟩,Z1509,(R u42 Z2238 42),(R (R Z3263 u123 123) u125 125)⟩,⟨(R Z999 u116 116),Z1622,Z2414,Z3469⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3575,(R u65 Z33 65),(R u65 Z33 65)⟩,Z1057,(R u1 Z1659 1),(R Z2460 u64 64)⟩,⟨⟨Z507,Z3840,Z507,Z507⟩,(R u57 Z1234 57),Z1892,Z2755⟩,⟨⟨(R u70 Z668 70),Z4059,(R u70 Z668 70),(R u70 Z668 70)⟩,Z1416,(R Z2062 u72 72),Z2909⟩,⟨⟨Z847,Z4140,Z847,Z847⟩,Z1543,(R (R Z2297 u46 46) u61 61),Z3316⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3632,(R u70 Z279 70),(R u70 Z279 70)⟩,Z1110,(R (R Z1741 u66 66) u106 106),(R u57 Z2493 57)⟩,⟨⟨Z553,Z3877,Z553,Z553⟩,(R u122 Z1315 122),(R u70 Z1941 70),Z2785⟩,⟨⟨(R u7 Z704 7),Z4077,(R u7 Z704 7),(R u7 Z704 7)⟩,(R Z1453 u61 61),Z2170,(R u122 Z3090 122)⟩,⟨⟨(R Z896 u66 66),(R (R Z4156 u51 51) u115 115),(R Z896 u66 66),(R Z896 u66 66)⟩,Z1569,Z2365,Z3352⟩⟩,⟨⟨⟨(R u65 Z396 65),Z3715,(R u65 Z396 65),(R u65 Z396 65)⟩,(R u71 Z1152 71),Z1800,(R u122 Z2587 122)⟩,⟨⟨Z578,Z4023,Z578,Z578⟩,Z1377,(R u7 Z1977 7),Z2814⟩,⟨⟨Z751,(R (R Z4096 u51 51) u115 115),Z751,Z751⟩,Z1488,(R u42 Z2226 42),(R (R (R Z3232 u59 59) u61 61) u64 64)⟩,⟨(R u52 Z967 52),Z1593,Z2392,Z3422⟩⟩,⟨⟨⟨Z459,Z3763,Z459,Z459⟩,Z1200,(R Z1851 u116 116),Z2712⟩,⟨⟨Z625,Z4040,Z625,Z625⟩,Z1394,Z2023,(R Z2858 u115 115)⟩,⟨⟨(R Z787 u72 72),Z4124,(R Z787 u72 72),(R Z787 u72 72)⟩,Z1513,Z2242,Z3295⟩,⟨(R Z1003 u116 116),Z1627,Z2419,Z3486⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z163 u2 2) u3 3) u8 8),Z3593,(R (R (R Z163 u2 2) u3 3) u8 8),(R (R (R Z163 u2 2) u3 3) u8 8)⟩,(R u6 Z1077 6),(R (R Z1687 u105 105) u113 113),Z2471⟩,⟨⟨Z516,Z3859,Z516,Z516⟩,Z1272,(R Z1902 u69 69),Z2762⟩,⟨⟨(R u70 Z676 70),Z4063,(R u70 Z676 70),(R u70 Z676 70)⟩,Z1420,(R u57 (R u42 Z2074 42) 57),(R u57 Z2928 57)⟩,⟨⟨Z863,Z4144,Z863,Z863⟩,Z1550,Z2306,Z3320⟩⟩,⟨⟨⟨(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),Z3651,(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8)⟩,(R u7 Z1120 7),Z1746,(R u57 Z2506 57)⟩,⟨⟨Z560,Z3881,Z560,Z560⟩,(R Z1344 u59 59),(R u70 Z1949 70),Z2790⟩,⟨⟨(R u71 Z720 71),Z4083,(R u71 Z720 71),(R u71 Z720 71)⟩,Z1462,(R Z2194 u59 59),Z3158⟩,⟨⟨Z925,Z4160,Z925,Z925⟩,Z1573,(R Z2378 u106 106),Z3375⟩⟩,⟨⟨⟨Z421,Z3722,Z421,Z421⟩,Z1158,(R u52 Z1805 52),(R u52 Z2660 52)⟩,⟨⟨Z596,Z4027,Z596,Z596⟩,Z1381,(R u71 Z1993 71),(R Z2829 u51 51)⟩,⟨⟨(R Z760 u8 8),Z4100,(R Z760 u8 8),(R Z760 u8 8)⟩,Z1493,Z2230,(R (R Z3237 u59 59) u61 61)⟩,⟨Z979,(R Z1611 u64 64),Z2399,Z3432⟩⟩,⟨⟨⟨(R (R Z473 u66 66) u106 106),Z3801,(R (R Z473 u66 66) u106 106),(R (R Z473 u66 66) u106 106)⟩,(R Z1210 u72 72),Z1860,(R Z2726 u61 61)⟩,⟨⟨(R Z632 u69 69),Z4045,(R Z632 u69 69),(R Z632 u69 69)⟩,Z1403,(R Z2034 u8 8),Z2869⟩,⟨⟨(R u1 Z795 1),Z4128,(R u1 Z795 1),(R u1 Z795 1)⟩,Z1519,Z2256,Z3299⟩,⟨(R Z1027 u5 5),Z1635,Z2424,Z3512⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z189 u66 66) u67 67) u72 72),Z3610,(R (R (R Z189 u66 66) u67 67) u72 72),(R (R (R Z189 u66 66) u67 67) u72 72)⟩,(R u70 Z1093 70),(R u42 Z1701 42),Z2477⟩,⟨⟨(R Z526 u67 67),Z3863,(R Z526 u67 67),(R Z526 u67 67)⟩,(R Z1291 u58 58),(R u6 Z1912 6),Z2770⟩,⟨⟨Z686,Z4068,Z686,Z686⟩,Z1428,(R u57 Z2081 57),(R u122 (R u121 Z2976 121) 122)⟩,⟨⟨Z875,Z4148,Z875,Z875⟩,Z1559,(R Z2324 u105 105),Z3328⟩⟩,⟨⟨⟨(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),Z3670,(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72)⟩,(R u7 Z1129 7),Z1774,(R u52 Z2545 52)⟩,⟨⟨Z566,Z3886,Z566,Z566⟩,Z1365,Z1958,Z2794⟩,⟨⟨(R u71 Z727 71),Z4087,(R u71 Z727 71),(R u71 Z727 71)⟩,(R Z1478 u125 125),(R (R Z2217 u105 105) u123 123),(R (R (R Z3183 u46 46) u58 58) u61 61)⟩,⟨⟨(R (R Z947 u67 67) u115 115),Z4165,(R (R Z947 u67 67) u115 115),(R (R Z947 u67 67) u115 115)⟩,Z1579,Z2383,Z3382⟩⟩,⟨⟨⟨Z433,Z3737,Z433,Z433⟩,Z1178,Z1830,(R u52 Z2664 52)⟩,⟨⟨Z609,Z4031,Z609,Z609⟩,Z1385,(R u71 Z2000 71),Z2840⟩,⟨⟨Z771,Z4105,Z771,Z771⟩,Z1499,(R u42 Z2234 42),(R (R Z3258 u123 123) u125 125)⟩,⟨Z989,Z1617,Z2410,Z3443⟩⟩,⟨⟨⟨Z490,Z3818,Z490,Z490⟩,(R Z1215 u72 72),Z1879,Z2742⟩,⟨⟨(R u6 Z641 6),Z4049,(R u6 Z641 6),(R u6 Z641 6)⟩,Z1407,Z2045,Z2888⟩,⟨⟨(R u1 Z806 1),Z4132,(R u1 Z806 1),(R u1 Z806 1)⟩,Z1530,Z2266,Z3306⟩,⟨Z1039,Z1639,Z2432,Z3545⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),Z3570,(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5)⟩,(R Z1051 u69 69),(R u1 Z1650 1),(R (R Z2456 u46 46) u64 64)⟩,⟨⟨Z503,Z3833,Z503,Z503⟩,(R u57 Z1229 57),Z1886,(R (R Z2752 u113 113) u125 125)⟩,⟨⟨(R u70 Z661 70),Z4056,(R u70 Z661 70),(R u70 Z661 70)⟩,Z1412,(R Z2059 u72 72),(R Z2906 u116 116)⟩,⟨⟨(R u65 Z830 65),Z4137,(R u65 Z830 65),(R u65 Z830 65)⟩,Z1535,(R Z2272 u106 106),Z3311⟩⟩,⟨⟨⟨(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),Z3616,(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8)⟩,(R u70 Z1102 70),Z1720,Z2485⟩,⟨⟨Z550,Z3874,Z550,Z550⟩,Z1306,(R u70 Z1935 70),Z2782⟩,⟨⟨(R u7 Z700 7),Z4074,(R u7 Z700 7),(R u7 Z700 7)⟩,(R Z1450 u61 61),(R (R u42 Z2141 42) u58 58),Z3052⟩,⟨⟨(R Z892 u66 66),(R (R Z4153 u51 51) u115 115),(R Z892 u66 66),(R Z892 u66 66)⟩,Z1565,Z2358,Z3339⟩⟩,⟨⟨⟨(R u1 Z382 1),Z3708,(R u1 Z382 1),(R u1 Z382 1)⟩,(R u71 Z1146 71),(R (R Z1797 u67 67) u115 115),Z2560⟩,⟨⟨Z575,Z4019,Z575,Z575⟩,(R (R Z1374 u89 89) u123 123),(R u7 Z1971 7),Z2805⟩,⟨⟨Z739,Z4093,Z739,Z739⟩,Z1485,Z2223,(R Z3208 u125 125)⟩,⟨(R u52 Z955 52),Z1587,Z2388,Z3390⟩⟩,⟨⟨⟨Z448,Z3759,Z448,Z448⟩,Z1194,(R Z1848 u116 116),Z2700⟩,⟨⟨Z618,Z4036,Z618,Z618⟩,Z1390,Z2011,(R Z2854 u115 115)⟩,⟨⟨Z781,Z4111,Z781,Z781⟩,Z1510,(R u42 Z2239 42),Z3292⟩,⟨(R Z1000 u116 116),Z1623,Z2415,Z3470⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),Z3581,(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69)⟩,(R u6 Z1067 6),(R u65 Z1670 65),(R (R Z2461 u46 46) u64 64)⟩,⟨⟨Z510,Z3841,Z510,Z510⟩,(R u57 Z1235 57),Z1895,Z2758⟩,⟨⟨(R u70 Z670 70),Z4060,(R u70 Z670 70),(R u70 Z670 70)⟩,Z1417,(R u57 (R u42 Z2067 42) 57),(R Z2910 u116 116)⟩,⟨⟨Z854,(R (R Z4141 u51 51) u115 115),Z854,Z854⟩,Z1544,(R (R Z2299 u46 46) u61 61),Z3317⟩⟩,⟨⟨⟨(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),Z3641,(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72)⟩,(R u7 Z1113 7),(R (R Z1743 u66 66) u106 106),(R u57 Z2496 57)⟩,⟨⟨Z554,Z3878,Z554,Z554⟩,(R Z1316 u89 89),(R u70 Z1944 70),Z2786⟩,⟨⟨(R u7 Z706 7),Z4078,(R u7 Z706 7),(R u7 Z706 7)⟩,(R Z1454 u61 61),Z2177,(R u122 Z3091 122)⟩,⟨⟨(R Z897 u66 66),(R (R Z4157 u51 51) u115 115),(R Z897 u66 66),(R Z897 u66 66)⟩,Z1570,Z2369,Z3353⟩⟩,⟨⟨⟨(R u65 Z399 65),Z3716,(R u65 Z399 65),(R u65 Z399 65)⟩,(R u71 Z1153 71),Z1801,(R (R Z2590 u113 113) u116 116)⟩,⟨⟨Z579,Z4024,Z579,Z579⟩,Z1378,(R u7 Z1978 7),Z2815⟩,⟨⟨Z752,Z4097,Z752,Z752⟩,Z1490,(R u42 Z2227 42),(R (R (R Z3233 u59 59) u61 61) u64 64)⟩,⟨(R u52 Z969 52),Z1599,Z2394,Z3424⟩⟩,⟨⟨⟨(R (R Z469 u66 66) u106 106),Z3767,(R (R Z469 u66 66) u106 106),(R (R Z469 u66 66) u106 106)⟩,Z1202,Z1852,Z2713⟩,⟨⟨(R Z627 u69 69),Z4041,(R Z627 u69 69),(R Z627 u69 69)⟩,Z1395,Z2025,Z2859⟩,⟨⟨(R Z789 u72 72),Z4125,(R Z789 u72 72),(R Z789 u72 72)⟩,Z1516,Z2248,Z3296⟩,⟨Z1004,Z1629,Z2420,Z3488⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z164 u2 2) u3 3) u8 8),Z3596,(R (R (R Z164 u2 2) u3 3) u8 8),(R (R (R Z164 u2 2) u3 3) u8 8)⟩,(R u70 Z1086 70),Z1693,Z2473⟩,⟨⟨Z519,Z3860,Z519,Z519⟩,Z1275,(R Z1904 u69 69),Z2764⟩,⟨⟨(R u70 Z677 70),Z4064,(R u70 Z677 70),(R u70 Z677 70)⟩,Z1421,(R u57 Z2076 57),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61)⟩,⟨⟨(R Z868 u2 2),Z4145,(R Z868 u2 2),(R Z868 u2 2)⟩,Z1552,Z2311,Z3321⟩⟩,⟨⟨⟨(R u71 Z311 71),Z3661,(R u71 Z311 71),(R u71 Z311 71)⟩,(R u7 Z1124 7),Z1748,(R Z2511 u51 51)⟩,⟨⟨Z561,Z3882,Z561,Z561⟩,(R Z1345 u59 59),(R u70 Z1950 70),Z2791⟩,⟨⟨(R u71 Z721 71),(R (R Z4084 u51 51) u115 115),(R u71 Z721 71),(R u71 Z721 71)⟩,Z1468,(R Z2195 u59 59),(R (R (R (R Z3179 u46 46) u58 58) u61 61) u64 64)⟩,⟨⟨Z926,Z4162,Z926,Z926⟩,Z1575,(R Z2380 u106 106),Z3376⟩⟩,⟨⟨⟨Z424,Z3725,Z424,Z424⟩,Z1163,Z1826,(R u52 Z2661 52)⟩,⟨⟨Z599,Z4028,Z599,Z599⟩,Z1382,(R u71 Z1994 71),Z2834⟩,⟨⟨(R Z761 u8 8),Z4101,(R Z761 u8 8),(R Z761 u8 8)⟩,Z1494,Z2231,Z3246⟩,⟨Z980,(R Z1612 u64 64),Z2401,Z3434⟩⟩,⟨⟨⟨Z474,Z3803,Z474,Z474⟩,(R Z1212 u72 72),Z1869,Z2729⟩,⟨⟨Z633,Z4046,Z633,Z633⟩,Z1404,Z2038,(R u52 Z2878 52)⟩,⟨⟨(R u1 Z798 1),Z4129,(R u1 Z798 1),(R u1 Z798 1)⟩,Z1522,Z2257,Z3300⟩,⟨Z1032,Z1636,Z2425,Z3519⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z190 u66 66) u67 67) u72 72),Z3611,(R (R (R Z190 u66 66) u67 67) u72 72),(R (R (R Z190 u66 66) u67 67) u72 72)⟩,(R u70 Z1095 70),(R u42 Z1704 42),Z2479⟩,⟨⟨Z527,Z3864,Z527,Z527⟩,(R Z1292 u58 58),(R u6 Z1915 6),Z2771⟩,⟨⟨(R u7 Z688 7),Z4069,(R u7 Z688 7),(R u7 Z688 7)⟩,Z1431,(R u57 Z2083 57),(R u122 (R u121 Z2977 121) 122)⟩,⟨⟨Z876,Z4149,Z876,Z876⟩,Z1561,(R (R Z2325 u105 105) u125 125),Z3331⟩⟩,⟨⟨⟨(R u1 Z370 1),Z3689,(R u1 Z370 1),(R u1 Z370 1)⟩,(R u7 Z1130 7),Z1777,Z2547⟩,⟨⟨Z567,Z4015,Z567,Z567⟩,(R (R Z1370 u89 89) u123 123),(R u7 Z1962 7),Z2800⟩,⟨⟨(R u71 Z729 71),Z4088,(R u71 Z729 71),(R u71 Z729 71)⟩,(R (R Z1479 u89 89) u125 125),(R (R Z2219 u105 105) u123 123),(R u122 Z3195 122)⟩,⟨⟨(R (R Z949 u67 67) u115 115),Z4166,(R (R Z949 u67 67) u115 115),(R (R Z949 u67 67) u115 115)⟩,Z1581,Z2384,Z3384⟩⟩,⟨⟨⟨(R u42 Z434 42),Z3739,(R u42 Z434 42),(R u42 Z434 42)⟩,Z1181,Z1832,(R u52 Z2665 52)⟩,⟨⟨Z610,Z4032,Z610,Z610⟩,Z1386,(R u71 Z2002 71),Z2841⟩,⟨⟨Z772,Z4106,Z772,Z772⟩,Z1500,(R u42 Z2235 42),(R (R Z3259 u123 123) u125 125)⟩,⟨Z991,Z1619,Z2411,Z3445⟩⟩,⟨⟨⟨Z493,Z3823,Z493,Z493⟩,(R u57 Z1220 57),Z1880,(R (R Z2747 u113 113) u125 125)⟩,⟨⟨(R u6 Z644 6),Z4050,(R u6 Z644 6),(R u6 Z644 6)⟩,Z1408,Z2048,Z2889⟩,⟨⟨(R u1 Z811 1),Z4133,(R u1 Z811 1),(R u1 Z811 1)⟩,Z1531,Z2267,Z3307⟩,⟨Z1041,Z1640,Z2433,Z3563⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z31 65),Z3572,(R u65 Z31 65),(R u65 Z31 65)⟩,(R Z1053 u69 69),(R u1 Z1653 1),(R (R Z2458 u46 46) u64 64)⟩,⟨⟨Z504,Z3835,Z504,Z504⟩,(R u57 Z1231 57),Z1889,Z2753⟩,⟨⟨(R u70 Z664 70),(R (R Z4057 u51 51) u115 115),(R u70 Z664 70),(R u70 Z664 70)⟩,Z1414,(R Z2060 u72 72),(R Z2907 u116 116)⟩,⟨⟨(R (R Z840 u89 89) u113 113),Z4138,(R (R Z840 u89 89) u113 113),(R (R Z840 u89 89) u113 113)⟩,Z1538,(R Z2275 u106 106),Z3313⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3619,(R u70 Z277 70),(R u70 Z277 70)⟩,(R u70 Z1103 70),Z1722,Z2486⟩,⟨⟨Z551,Z3875,Z551,Z551⟩,(R u122 Z1308 122),(R u70 Z1938 70),Z2783⟩,⟨⟨(R u7 Z701 7),Z4075,(R u7 Z701 7),(R u7 Z701 7)⟩,(R Z1451 u61 61),(R (R (R u42 Z2142 42) u46 46) u58 58),(R u52 Z3072 52)⟩,⟨⟨(R Z894 u66 66),(R (R Z4154 u51 51) u115 115),(R Z894 u66 66),(R Z894 u66 66)⟩,Z1566,Z2359,Z3341⟩⟩,⟨⟨⟨(R u1 Z383 1),Z3710,(R u1 Z383 1),(R u1 Z383 1)⟩,(R u71 Z1148 71),(R (R Z1798 u67 67) u115 115),(R Z2566 u58 58)⟩,⟨⟨Z576,Z4020,Z576,Z576⟩,Z1375,(R u7 Z1974 7),Z2806⟩,⟨⟨Z746,Z4094,Z746,Z746⟩,Z1486,(R u42 Z2224 42),Z3211⟩,⟨(R u52 Z964 52),Z1588,Z2389,Z3412⟩⟩,⟨⟨⟨Z450,Z3760,Z450,Z450⟩,Z1196,(R Z1849 u116 116),Z2701⟩,⟨⟨Z619,Z4038,Z619,Z619⟩,Z1391,Z2019,(R Z2855 u115 115)⟩,⟨⟨Z784,Z4112,Z784,Z784⟩,Z1511,Z2240,Z3293⟩,⟨(R Z1001 u116 116),Z1624,Z2416,Z3472⟩⟩⟩,⟨⟨⟨⟨Z141,Z3589,Z141,Z141⟩,(R u6 Z1069 6),(R u65 Z1673 65),Z2469⟩,⟨⟨Z512,Z3854,Z512,Z512⟩,Z1269,(R Z1900 u69 69),Z2760⟩,⟨⟨(R u70 Z673 70),Z4061,(R u70 Z673 70),(R u70 Z673 70)⟩,Z1418,(R u57 (R u42 Z2070 42) 57),(R Z2911 u116 116)⟩,⟨⟨Z856,Z4142,Z856,Z856⟩,Z1547,(R (R Z2301 u46 46) u61 61),Z3318⟩⟩,⟨⟨⟨(R u7 Z296 7),Z3642,(R u7 Z296 7),(R u7 Z296 7)⟩,(R u7 Z1116 7),(R (R Z1744 u66 66) u106 106),(R u57 Z2497 57)⟩,⟨⟨Z557,Z3879,Z557,Z557⟩,Z1322,(R u70 Z1946 70),Z2787⟩,⟨⟨(R u71 Z714 71),Z4080,(R u71 Z714 71),(R u71 Z714 71)⟩,Z1456,(R Z2191 u59 59),(R u122 Z3094 122)⟩,⟨⟨Z898,Z4158,Z898,Z898⟩,Z1571,Z2371,Z3372⟩⟩,⟨⟨⟨(R u65 Z405 65),Z3718,(R u65 Z405 65),(R u65 Z405 65)⟩,(R u71 Z1155 71),(R u52 Z1802 52),(R u52 Z2658 52)⟩,⟨⟨Z580,Z4025,Z580,Z580⟩,Z1379,(R u71 Z1988 71),Z2820⟩,⟨⟨Z755,Z4098,Z755,Z755⟩,Z1491,Z2228,(R (R (R Z3234 u59 59) u61 61) u64 64)⟩,⟨Z972,(R Z1609 u64 64),Z2396,Z3425⟩⟩,⟨⟨⟨(R (R Z471 u66 66) u106 106),Z3776,(R (R Z471 u66 66) u106 106),(R (R Z471 u66 66) u106 106)⟩,Z1204,Z1857,(R Z2721 u61 61)⟩,⟨⟨(R Z628 u69 69),(R (R Z4042 u51 51) u115 115),(R Z628 u69 69),(R Z628 u69 69)⟩,Z1400,Z2028,(R u52 Z2860 52)⟩,⟨⟨(R Z790 u72 72),(R (R Z4126 u51 51) u115 115),(R Z790 u72 72),(R Z790 u72 72)⟩,Z1517,Z2254,Z3297⟩,⟨Z1009,Z1632,Z2421,Z3491⟩⟩⟩,⟨⟨⟨⟨Z187,Z3602,Z187,Z187⟩,(R u70 Z1089 70),(R u42 Z1695 42),Z2475⟩,⟨⟨(R Z521 u67 67),Z3861,(R Z521 u67 67),(R Z521 u67 67)⟩,Z1277,Z1905,Z2767⟩,⟨⟨(R u70 Z679 70),Z4065,(R u70 Z679 70),(R u70 Z679 70)⟩,Z1422,(R u57 Z2078 57),(R u122 (R u121 Z2973 121) 122)⟩,⟨⟨Z872,Z4146,Z872,Z872⟩,Z1553,Z2317,Z3323⟩⟩,⟨⟨⟨(R u71 Z312 71),Z3663,(R u71 Z312 71),(R u71 Z312 71)⟩,(R u7 Z1126 7),(R (R Z1769 u3 3) u51 51),Z2541⟩,⟨⟨Z562,Z3883,Z562,Z562⟩,(R Z1346 u59 59),(R u70 Z1951 70),Z2792⟩,⟨⟨(R u71 Z723 71),Z4085,(R u71 Z723 71),(R u71 Z723 71)⟩,(R (R Z1476 u89 89) u125 125),(R Z2196 u59 59),(R (R (R Z3180 u58 58) u61 61) u64 64)⟩,⟨⟨Z929,Z4163,Z929,Z929⟩,Z1576,(R Z2381 u106 106),Z3378⟩⟩,⟨⟨⟨(R u42 Z425 42),Z3733,(R u42 Z425 42),(R u42 Z425 42)⟩,Z1168,Z1827,(R u52 Z2662 52)⟩,⟨⟨(R Z601 u5 5),Z4029,(R Z601 u5 5),(R Z601 u5 5)⟩,Z1383,(R u71 Z1997 71),Z2835⟩,⟨⟨(R Z763 u8 8),Z4103,(R Z763 u8 8),(R Z763 u8 8)⟩,Z1496,Z2232,Z3247⟩,⟨Z985,(R Z1613 u64 64),Z2404,Z3437⟩⟩,⟨⟨⟨Z478,Z3806,Z478,Z478⟩,(R Z1213 u72 72),(R Z1874 u5 5),Z2730⟩,⟨⟨(R u6 Z635 6),Z4047,(R u6 Z635 6),(R u6 Z635 6)⟩,Z1405,Z2042,(R Z2883 u64 64)⟩,⟨⟨(R u1 Z802 1),Z4130,(R u1 Z802 1),(R u1 Z802 1)⟩,Z1523,Z2258,Z3304⟩,⟨Z1034,Z1637,Z2427,Z3522⟩⟩⟩,⟨⟨⟨⟨(R u6 Z261 6),Z3613,(R u6 Z261 6),(R u6 Z261 6)⟩,(R u70 Z1097 70),(R u42 Z1707 42),Z2482⟩,⟨⟨Z528,Z3866,Z528,Z528⟩,(R Z1293 u58 58),(R u6 Z1918 6),Z2776⟩,⟨⟨(R u7 Z691 7),Z4070,(R u7 Z691 7),(R u7 Z691 7)⟩,Z1434,(R u42 Z2121 42),(R u122 (R u121 Z2979 121) 122)⟩,⟨⟨Z882,Z4150,Z882,Z882⟩,Z1562,(R (R Z2327 u105 105) u125 125),Z3333⟩⟩,⟨⟨⟨(R u1 Z373 1),Z3690,(R u1 Z373 1),(R u1 Z373 1)⟩,(R u71 Z1139 71),Z1783,(R u52 Z2553 52)⟩,⟨⟨Z570,Z4016,Z570,Z570⟩,(R (R Z1371 u89 89) u123 123),(R u7 Z1965 7),Z2801⟩,⟨⟨(R u71 Z730 71),Z4089,(R u71 Z730 71),(R u71 Z730 71)⟩,(R (R Z1480 u89 89) u125 125),(R (R Z2220 u105 105) u123 123),(R u122 Z3201 122)⟩,⟨⟨(R (R Z950 u67 67) u115 115),Z4167,(R (R Z950 u67 67) u115 115),(R (R Z950 u67 67) u115 115)⟩,Z1584,Z2385,Z3385⟩⟩,⟨⟨⟨(R u42 Z437 42),Z3756,(R u42 Z437 42),(R u42 Z437 42)⟩,(R Z1186 u8 8),Z1836,(R u52 Z2666 52)⟩,⟨⟨Z612,Z4033,Z612,Z612⟩,Z1387,(R u71 Z2003 71),Z2846⟩,⟨⟨Z775,(R (R Z4107 u51 51) u115 115),Z775,Z775⟩,Z1502,(R u42 Z2236 42),(R (R Z3260 u123 123) u125 125)⟩,⟨Z994,Z1620,Z2412,Z3446⟩⟩,⟨⟨⟨(R Z495 u3 3),Z3824,(R Z495 u3 3),(R Z495 u3 3)⟩,(R u57 Z1223 57),Z1881,(R (R Z2748 u113 113) u125 125)⟩,⟨⟨(R u6 Z647 6),Z4051,(R u6 Z647 6),(R u6 Z647 6)⟩,Z1409,Z2049,Z2899⟩,⟨⟨Z814,(R (R Z4134 u51 51) u115 115),Z814,Z814⟩,Z1532,Z2268,Z3308⟩,⟨Z1043,(R u1 Z1644 1),Z2434,Z3564⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z32 65),Z3574,(R u65 Z32 65),(R u65 Z32 65)⟩,(R Z1054 u69 69),(R u1 Z1656 1),(R (R Z2459 u46 46) u64 64)⟩,⟨⟨Z506,Z3837,Z506,Z506⟩,(R u57 Z1232 57),Z1890,Z2754⟩,⟨⟨(R u70 Z667 70),Z4058,(R u70 Z667 70),(R u70 Z667 70)⟩,Z1415,(R Z2061 u72 72),(R Z2908 u116 116)⟩,⟨⟨Z845,Z4139,Z845,Z845⟩,Z1541,Z2276,Z3314⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3620,(R u70 Z278 70),(R u70 Z278 70)⟩,Z1105,Z1731,Z2487⟩,⟨⟨Z552,Z3876,Z552,Z552⟩,Z1312,(R u70 Z1940 70),Z2784⟩,⟨⟨(R u7 Z703 7),Z4076,(R u7 Z703 7),(R u7 Z703 7)⟩,(R Z1452 u61 61),(R (R (R u42 Z2143 42) u46 46) u58 58),(R (R (R Z3075 u58 58) u59 59) u64 64)⟩,⟨⟨(R Z895 u66 66),(R (R Z4155 u51 51) u115 115),(R Z895 u66 66),(R Z895 u66 66)⟩,Z1567,Z2363,Z3351⟩⟩,⟨⟨⟨(R u1 Z385 1),Z3713,(R u1 Z385 1),(R u1 Z385 1)⟩,(R u71 Z1150 71),Z1799,(R u122 Z2584 122)⟩,⟨⟨Z577,Z4022,Z577,Z577⟩,Z1376,(R u7 Z1976 7),Z2808⟩,⟨⟨Z749,Z4095,Z749,Z749⟩,Z1487,(R u42 Z2225 42),Z3231⟩,⟨(R u52 Z966 52),Z1590,Z2390,Z3417⟩⟩,⟨⟨⟨Z453,Z3762,Z453,Z453⟩,Z1198,(R Z1850 u116 116),Z2706⟩,⟨⟨Z622,Z4039,Z622,Z622⟩,Z1393,Z2022,(R Z2857 u115 115)⟩,⟨⟨(R Z786 u72 72),Z4123,(R Z786 u72 72),(R Z786 u72 72)⟩,Z1512,Z2241,Z3294⟩,⟨(R Z1002 u116 116),Z1626,Z2418,Z3473⟩⟩⟩,⟨⟨⟨⟨Z161,Z3591,Z161,Z161⟩,(R u6 Z1071 6),(R u65 Z1679 65),Z2470⟩,⟨⟨Z513,Z3858,Z513,Z513⟩,Z1270,(R Z1901 u69 69),Z2761⟩,⟨⟨(R u70 Z674 70),Z4062,(R u70 Z674 70),(R u70 Z674 70)⟩,Z1419,(R u57 (R u42 Z2072 42) 57),(R u57 Z2926 57)⟩,⟨⟨Z860,Z4143,Z860,Z860⟩,Z1549,Z2304,Z3319⟩⟩,⟨⟨⟨(R u7 Z297 7),Z3645,(R u7 Z297 7),(R u7 Z297 7)⟩,(R u7 Z1118 7),(R (R Z1745 u66 66) u106 106),(R u57 Z2505 57)⟩,⟨⟨Z559,Z3880,Z559,Z559⟩,Z1328,(R u70 Z1947 70),Z2788⟩,⟨⟨(R u71 Z717 71),Z4082,(R u71 Z717 71),(R u71 Z717 71)⟩,Z1457,(R Z2193 u59 59),(R (R Z3103 u116 116) u123 123)⟩,⟨⟨(R (R Z921 u3 3) u51 51),Z4159,(R (R Z921 u3 3) u51 51),(R (R Z921 u3 3) u51 51)⟩,Z1572,(R Z2376 u106 106),Z3373⟩⟩,⟨⟨⟨(R (R Z417 u89 89) u105 105),Z3719,(R (R Z417 u89 89) u105 105),(R (R Z417 u89 89) u105 105)⟩,(R u71 Z1156 71),Z1803,(R u52 Z2659 52)⟩,⟨⟨Z590,(R (R Z4026 u51 51) u115 115),Z590,Z590⟩,Z1380,(R u71 Z1991 71),Z2821⟩,⟨⟨Z758,Z4099,Z758,Z758⟩,Z1492,Z2229,(R (R Z3236 u59 59) u64 64)⟩,⟨Z978,(R Z1610 u64 64),Z2398,Z3427⟩⟩,⟨⟨⟨(R (R Z472 u66 66) u106 106),Z3793,(R (R Z472 u66 66) u106 106),(R (R Z472 u66 66) u106 106)⟩,Z1207,Z1858,(R Z2722 u61 61)⟩,⟨⟨(R Z630 u69 69),Z4044,(R Z630 u69 69),(R Z630 u69 69)⟩,Z1402,(R Z2033 u8 8),(R u52 Z2865 52)⟩,⟨⟨Z792,Z4127,Z792,Z792⟩,Z1518,Z2255,Z3298⟩,⟨Z1022,Z1634,Z2422,Z3498⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z188 u66 66) u67 67) u72 72),Z3606,(R (R (R Z188 u66 66) u67 67) u72 72),(R (R (R Z188 u66 66) u67 67) u72 72)⟩,(R u70 Z1091 70),(R u42 Z1698 42),Z2476⟩,⟨⟨(R Z522 u67 67),Z3862,(R Z522 u67 67),(R Z522 u67 67)⟩,Z1281,(R u6 Z1909 6),Z2768⟩,⟨⟨Z682,Z4067,Z682,Z682⟩,Z1427,(R u57 Z2080 57),(R u122 (R u121 Z2974 121) 122)⟩,⟨⟨Z873,(R (R Z4147 u51 51) u115 115),Z873,Z873⟩,Z1555,(R (R Z2323 u105 105) u125 125),Z3327⟩⟩,⟨⟨⟨(R u71 Z313 71),Z3666,(R u71 Z313 71),(R u71 Z313 71)⟩,(R u7 Z1127 7),Z1773,(R u52 Z2542 52)⟩,⟨⟨Z563,Z3885,Z563,Z563⟩,Z1354,Z1952,Z2793⟩,⟨⟨(R u71 Z726 71),Z4086,(R u71 Z726 71),(R u71 Z726 71)⟩,(R (R Z1477 u89 89) u125 125),Z2214,(R (R (R (R Z3181 u46 46) u58 58) u61 61) u64 64)⟩,⟨⟨Z935,Z4164,Z935,Z935⟩,Z1578,Z2382,Z3380⟩⟩,⟨⟨⟨(R u42 Z431 42),Z3735,(R u42 Z431 42),(R u42 Z431 42)⟩,Z1176,Z1829,(R u52 Z2663 52)⟩,⟨⟨(R Z602 u5 5),Z4030,(R Z602 u5 5),(R Z602 u5 5)⟩,Z1384,(R u71 Z1999 71),Z2836⟩,⟨⟨Z766,Z4104,Z766,Z766⟩,Z1497,Z2233,Z3257⟩,⟨Z988,Z1616,Z2409,Z3441⟩⟩,⟨⟨⟨Z484,Z3817,Z484,Z484⟩,(R Z1214 u72 72),(R Z1875 u5 5),Z2736⟩,⟨⟨(R u6 Z638 6),Z4048,(R u6 Z638 6),(R u6 Z638 6)⟩,Z1406,Z2043,Z2887⟩,⟨⟨(R u1 Z804 1),Z4131,(R u1 Z804 1),(R u1 Z804 1)⟩,Z1529,Z2259,Z3305⟩,⟨Z1035,Z1638,Z2430,Z3524⟩⟩⟩,⟨⟨⟨⟨(R u6 Z262 6),Z3614,(R u6 Z262 6),(R u6 Z262 6)⟩,(R u70 Z1099 70),(R u42 Z1710 42),Z2483⟩,⟨⟨Z530,Z3868,Z530,Z530⟩,(R Z1294 u58 58),(R u6 Z1921 6),Z2780⟩,⟨⟨(R u7 Z694 7),(R (R Z4071 u51 51) u115 115),(R u7 Z694 7),(R u7 Z694 7)⟩,Z1439,(R (R (R u42 Z2138 42) u46 46) u58 58),(R u122 (R u121 Z2981 121) 122)⟩,⟨⟨Z884,Z4151,Z884,Z884⟩,Z1563,(R (R Z2328 u105 105) u125 125),Z3335⟩⟩,⟨⟨⟨(R u1 Z376 1),Z3696,(R u1 Z376 1),(R u1 Z376 1)⟩,(R u71 Z1142 71),(R (R Z1795 u67 67) u115 115),(R u52 Z2554 52)⟩,⟨⟨Z573,Z4017,Z573,Z573⟩,(R (R Z1372 u89 89) u123 123),(R u7 Z1967 7),Z2803⟩,⟨⟨(R u71 Z732 71),Z4090,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1481,(R Z2221 u123 123),(R u122 Z3202 122)⟩,⟨Z951,Z1585,Z2386,Z3386⟩⟩,⟨⟨⟨(R u42 Z440 42),Z3757,(R u42 Z440 42),(R u42 Z440 42)⟩,(R Z1187 u8 8),(R Z1846 u116 116),(R u52 Z2667 52)⟩,⟨⟨Z613,Z4034,Z613,Z613⟩,Z1388,(R u71 Z2004 71),Z2847⟩,⟨⟨Z777,Z4109,Z777,Z777⟩,Z1508,(R u42 Z2237 42),(R Z3261 u125 125)⟩,⟨Z998,Z1621,Z2413,Z3456⟩⟩,⟨⟨⟨(R Z496 u3 3),Z3829,(R Z496 u3 3),(R Z496 u3 3)⟩,(R u57 Z1225 57),Z1883,(R Z2750 u125 125)⟩,⟨⟨(R u6 Z650 6),Z4053,(R u6 Z650 6),(R u6 Z650 6)⟩,Z1410,Z2051,Z2900⟩,⟨⟨(R u65 Z821 65),Z4135,(R u65 Z821 65),(R u65 Z821 65)⟩,Z1533,Z2269,Z3309⟩,⟨Z1045,(R u1 Z1647 1),Z2435,Z3566⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2444153 ok2444153)
