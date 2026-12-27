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
private def s2458822 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 3375457) (lf 286739) (lf 286739)) (lf 101716705222821) (lf 4899512387) (lf 15906676933)) (node (node (lf 1450129) (lf 15033475168) (lf 1450129) (lf 1450129)) (lf 16040452267) (lf 13758980293) (lf 9298240007368015970476)) (node (node (lf 7969714099905612644488) (lf 138548666662936) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 106115288703145) (lf 122609976533143) (lf 210015244632158)) (node (node (lf 35736342749209) (lf 123159664394326) (lf 35736342749209) (lf 35736342749209)) (lf 69823216705567) (lf 69825498701911) (lf 3162395))) (node (node (node (lf 303109) (lf 3178861) (lf 303109) (lf 303109)) (lf 10994736874783114616866) (lf 5839052867) (lf 991305)) (node (node (lf 1946361877) (lf 12214919222) (lf 1946361877) (lf 1946361877)) (lf 7084346957107568115856) (lf 7449731147) (lf 132507192090831)) (node (node (lf 120407194820755) (lf 13423247432) (lf 120407194820755) (lf 120407194820755)) (lf 94902964506261946789871642) (lf 8120967257) (lf 141304358969569)) (node (node (lf 123708011454617) (lf 131956428636256) (lf 123708011454617) (lf 123708011454617)) (lf 140200551866543) (lf 140202833862875) (lf 3309873))) (node (node (node (lf 79791760605864921497911300) (lf 3506553) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 7315234859) (lf 119311039013061) (lf 13355938164155175485482)) (node (node (lf 84022336846697872777953286) (lf 16643981319) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 11437260579666835947542) (lf 53331750412361) (lf 1153054011731837104)) (node (node (lf 10537361557) (lf 131953610063926) (lf 10537361557) (lf 10537361557)) (lf 68723839311931) (lf 1008925627905540248) (lf 3219847)) (node (node (lf 55528357437477) (lf 139654620758136) (lf 55528357437477) (lf 55528357437477)) (lf 11806208975238779568160) (lf 9371954918370892693662) (lf 3547567))) (node (node (node (lf 1302673) (lf 3539327) (lf 1302673) (lf 1302673)) (lf 8707709976289488486564) (lf 129207314784459) (lf 68727060930605)) (node (node (lf 31337759301653) (lf 15302008932) (lf 31337759301653) (lf 31337759301653)) (lf 66524279136297) (lf 679955) (lf 8120901689)) (node (node (lf 6375596059) (lf 123158187999296) (lf 6375596059) (lf 6375596059)) (lf 139101174472861) (lf 123709890977997) (lf 3293453)) (node (lf 3154436131) (lf 9445602264933595545760) (lf 9445746397716005126304) (lf 3244369)))) (node (node (node (node (lf 1335429) (lf 3514795) (lf 1335429) (lf 1335429)) (lf 828759099802173604) (lf 6778593349) (lf 909411)) (node (node (lf 1812111379) (lf 15704563818) (lf 1812111379) (lf 1812111379)) (lf 8781505959783715651750) (lf 14832771277) (lf 7584211051)) (node (node (lf 1269787) (lf 105564391079976) (lf 1269787) (lf 1269787)) (lf 106115288604825) (lf 999917878962077846) (lf 141304358887615)) (node (node (lf 53328528777241) (lf 136353804124246) (lf 53328528777241) (lf 53328528777241)) (lf 106115691405495) (lf 52232909938767) (lf 3522845))) (node (node (node (lf 1351813) (lf 3359091) (lf 1351813) (lf 1351813)) (lf 129204227498147) (lf 118210990497987) (lf 7584129097)) (node (node (lf 99516339658901) (lf 12886007872) (lf 99516339658901) (lf 99516339658901)) (lf 3959840803) (lf 14027448523) (lf 140203773485263)) (node (node (lf 981871590655615122) (lf 15302295652) (lf 981871590655615122) (lf 981871590655615122)) (lf 11584834533905444192282) (lf 8120901657) (lf 141304224751857)) (node (node (lf 8265006124671624741008) (lf 128658162139236) (lf 8265006124671624741008) (lf 8265006124671624741008)) (lf 7084410014100092207262) (lf 123710025162911) (lf 3522871))) (node (node (node (lf 630813) (lf 3375485) (lf 630813) (lf 630813)) (lf 4094009381) (lf 972891882211819656) (lf 130857723322570)) (node (node (lf 100615985504407) (lf 17046757502) (lf 100615985504407) (lf 100615985504407)) (lf 105015777091735) (lf 123709085573321) (lf 1153054011597390000)) (node (node (lf 12684894365) (lf 105565599039546) (lf 12684894365) (lf 12684894365)) (lf 68723839311901) (lf 1794139) (lf 3350935)) (node (lf 99517413499043) (lf 106115691421857) (lf 1585320401457315872) (lf 3227973))) (node (node (node (lf 1433735) (lf 11275378728) (lf 1433735) (lf 1433735)) (lf 3154468903) (lf 129207314768067) (lf 132507057873125)) (node (node (lf 48930482233365) (lf 16644186232) (lf 48930482233365) (lf 48930482233365)) (lf 66524816023577) (lf 6107586627) (lf 140754200232120)) (node (node (lf 10805829787) (lf 136352327729216) (lf 10805829787) (lf 10805829787)) (lf 9298010295745849426076) (lf 139103053766813) (lf 3244303)) (node (lf 96218610196643) (lf 1597507) (lf 7181475939) (lf 3424597)))) (node (node (node (node (lf 1597575) (lf 3359079) (lf 1597575) (lf 1597575)) (lf 828759099802157192) (lf 125907571876035) (lf 1612349146315407398)) (node (node (lf 5570224147) (lf 16644087928) (lf 5570224147) (lf 5570224147)) (lf 132503030849709) (lf 15906611405) (lf 8523735147)) (node (node (lf 10404224882845128286226) (lf 125355600674856) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 9150449853405433594008) (lf 5973401673) (lf 140754603065534)) (node (node (lf 88521357631641) (lf 125358956118106) (lf 88521357631641) (lf 88521357631641)) (lf 106115691372719) (lf 69825364451359) (lf 3195173))) (node (node (node (lf 188423) (lf 3506547) (lf 188423) (lf 188423)) (lf 129205167055019) (lf 963883583378350214) (lf 8121098313)) (node (node (lf 810733705035423876) (lf 14630838362) (lf 810733705035423876) (lf 810733705035423876)) (lf 103915996881045) (lf 13893198023) (lf 1974385)) (node (node (lf 2214830107) (lf 16912908412) (lf 2214830107) (lf 2214830107)) (lf 104466222637226) (lf 136904298930391) (lf 141303956119745)) (node (node (lf 3422904355) (lf 139653278580836) (lf 3422904355) (lf 3422904355)) (lf 9371810785588483047582) (lf 140202699612375) (lf 3440955))) (node (node (node (lf 1417373) (lf 3473789) (lf 1417373) (lf 1417373)) (lf 11611234469) (lf 58829979639883) (lf 130857655943338)) (node (node (lf 118208171532435) (lf 12215001142) (lf 118208171532435) (lf 118208171532435)) (lf 101167352037526) (lf 132505178579145) (lf 203416228479026)) (node (node (lf 14832607389) (lf 125356808634426) (lf 14832607389) (lf 14832607389)) (lf 106115557187741) (lf 1558295504352788506) (lf 3547567)) (node (lf 6641602578041397330052) (lf 141300197744801) (lf 123710025113761) (lf 3342663))) (node (node (node (lf 1695919) (lf 12482723845) (lf 1695919) (lf 1695919)) (lf 7449468967) (lf 1679437) (lf 139104127639781)) (node (node (lf 88520954929301) (lf 102264782405656) (lf 88520954929301) (lf 88520954929301)) (lf 101717107974313) (lf 1531272257321074708) (lf 25502392380)) (node (node (lf 10671579287) (lf 123158724870216) (lf 10671579287) (lf 10671579287)) (lf 69823350956091) (lf 1135028616763637916) (lf 3178773)) (node (lf 783718705347707014) (lf 5033746499) (lf 811075) (lf 3424599)))) (node (node (node (node (lf 873787397950718084) (lf 3359083) (lf 873787397950718084) (lf 873787397950718084)) (lf 58827831877675) (lf 1026930679425286276) (lf 827433)) (node (node (lf 10403111059) (lf 1105937) (lf 10403111059) (lf 10403111059)) (lf 106114751766697) (lf 5436465223) (lf 69826438324271)) (node (node (lf 102814874558611) (lf 138549740404776) (lf 102814874558611) (lf 102814874558611)) (lf 33539064487979) (lf 66526963769431) (lf 141304359002353)) (node (node (lf 123708011454623) (lf 138553095848026) (lf 123708011454623) (lf 123708011454623)) (lf 140200686117023) (lf 105785658228184424664121374) (lf 3195179))) (node (node (node (lf 1237127) (lf 3408249) (lf 1237127) (lf 1237127)) (lf 1053944579064430763) (lf 114912455614661) (lf 59930565173323)) (node (node (lf 47830836387863) (lf 15704342535) (lf 47830836387863) (lf 47830836387863)) (lf 34638307680295) (lf 16040714439) (lf 141303419363505)) (node (node (lf 4093911069) (lf 117659958689846) (lf 4093911069) (lf 4093911069)) (lf 104466155389082) (lf 136903762043033) (lf 9482761497348356702400)) (node (node (lf 11476983971) (lf 139653681234026) (lf 11476983971) (lf 11476983971)) (lf 35738356260897) (lf 140202699579599) (lf 3277119))) (node (node (node (lf 385041) (lf 3383707) (lf 385041) (lf 385041)) (lf 15906250925) (lf 120410416455883) (lf 68726792478797)) (node (node (lf 7895918115861830975622) (lf 14630920282) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 35737953558569) (lf 8855446076609906966672) (lf 2072805)) (node (node (lf 4228128799) (lf 138550948364346) (lf 4228128799) (lf 4228128799)) (lf 139100906021045) (lf 999920078253801626) (lf 3178765)) (node (lf 1368103) (lf 141300197728417) (lf 141302345441441) (lf 3260747))) (node (node (node (lf 401425) (lf 13422862408) (lf 401425) (lf 401425)) (lf 12819243183) (lf 5436448837) (lf 132507057823949)) (node (node (lf 119307280507017) (lf 123155503644696) (lf 119307280507017) (lf 119307280507017)) (lf 136902151184567) (lf 52232641372183) (lf 17249050845)) (node (node (lf 14966579351) (lf 136352864600136) (lf 14966579351) (lf 14966579351)) (lf 69823350956079) (lf 53332690034767) (lf 3227927)) (node (lf 101716168335525) (lf 13624713411) (lf 1876069) (lf 3440987))))) (node (node (node (node (node (lf 548883) (lf 3408225) (lf 548883) (lf 548883)) (lf 97318121808009) (lf 5167947843) (lf 130307497435301)) (node (node (lf 1712273) (lf 15301640197) (lf 1712273) (lf 1712273)) (lf 12819226791) (lf 14832738507) (lf 9298226494919463764140)) (node (node (lf 7969822186296669536392) (lf 139648178307096) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 106115288703129) (lf 122060287959238) (lf 210015244632126)) (node (node (lf 53328528793625) (lf 125358687682646) (lf 53328528793625) (lf 53328528793625)) (lf 69823216672815) (lf 53332690001951) (lf 3195163))) (node (node (node (lf 565253) (lf 3342701) (lf 565253) (lf 565253)) (lf 102816082665643) (lf 5839118407) (lf 991273)) (node (node (lf 10182728842672787832836) (lf 12482723847) (lf 10182728842672787832836) (lf 10182728842672787832836)) (lf 3959873587) (lf 6375989319) (lf 132507192090799)) (node (node (lf 120409073901723) (lf 14362771542) (lf 120409073901723) (lf 120409073901723)) (lf 11584834534455804051498) (lf 6510288921) (lf 141304358904033)) (node (node (lf 7084274890716363292816) (lf 136354475212896) (lf 7084274890716363292816) (lf 7084274890716363292816)) (lf 140200551866527) (lf 123710025195679) (lf 3359031))) (node (node (node (lf 110512261243017) (lf 3539321) (lf 110512261243017) (lf 110512261243017)) (lf 3288703013) (lf 972891882211819716) (lf 131407546245323)) (node (node (lf 84023517438318590189256710) (lf 16644104312) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 11437233557518980268054) (lf 53331750395977) (lf 1085498367919390896)) (node (node (lf 12684861595) (lf 136351656640566) (lf 12684861595) (lf 12684861595)) (lf 68723570860077) (lf 1117015867454570648) (lf 3227907)) (node (node (lf 10773096719422698307588) (lf 139654889193596) (lf 10773096719422698307588) (lf 10773096719422698307588)) (lf 11806208975238779502624) (lf 1843297) (lf 3424579))) (node (node (node (lf 1433745) (lf 1105925) (lf 1433745) (lf 1433745)) (lf 1433647) (lf 120410416439491) (lf 68726792429645)) (node (node (lf 48929945346069) (lf 15704342545) (lf 48929945346069) (lf 48929945346069)) (lf 66524279136281) (lf 6107619411) (lf 206716306915384)) (node (node (lf 4228112407) (lf 125357211287616) (lf 4228112407) (lf 4228112407)) (lf 9298023808194401697964) (lf 139103322218715) (lf 3326221)) (node (lf 3691307043) (lf 9445602264933595480224) (lf 9445746397715736690848) (lf 3342673)))) (node (node (node (node (lf 1597573) (lf 3375461) (lf 1597573) (lf 1597573)) (lf 792726454291169416) (lf 6778626117) (lf 811079)) (node (node (lf 3422724115) (lf 16107044869) (lf 3422724115) (lf 3422724115)) (lf 1450033) (lf 15906513101) (lf 69826572574827)) (node (node (lf 50031738724379) (lf 109962437656616) (lf 50031738724379) (lf 50031738724379)) (lf 136902151184553) (lf 122060220711062) (lf 141304358756543)) (node (node (lf 53330676293661) (lf 138552827412566) (lf 53330676293661) (lf 53330676293661)) (lf 106115691405487) (lf 69825364451415) (lf 3178785))) (node (node (node (lf 1613957) (lf 3391859) (lf 1613957) (lf 1613957)) (lf 129205167038635) (lf 118211393167559) (lf 7584129065)) (node (node (lf 702645114753925252) (lf 13422878792) (lf 702645114753925252) (lf 702645114753925252)) (lf 3959840787) (lf 14027448519) (lf 140203773485231)) (node (node (lf 981886983952629915) (lf 15704948842) (lf 981886983952629915) (lf 981886983952629915)) (lf 105016045559979) (lf 66526963769417) (lf 141304224686273)) (node (node (lf 1335331) (lf 131956697071716) (lf 1335331) (lf 1335331)) (lf 9371810785588751548590) (lf 140202833862863) (lf 3211577))) (node (node (node (lf 630829) (lf 3391869) (lf 630829) (lf 630829)) (lf 7315365933) (lf 972891882211803272) (lf 130857723322538)) (node (node (lf 118208171548823) (lf 11275477032) (lf 118208171548823) (lf 118208171548823)) (lf 105015642742935) (lf 132505178595529) (lf 811091)) (node (node (lf 14832378013) (lf 109963645616186) (lf 14832378013) (lf 14832378013)) (lf 11658630518499585654812) (lf 1558297154224275530) (lf 3416479)) (node (lf 99517413531813) (lf 141300197744829) (lf 1585320401457250336) (lf 3342661))) (node (node (node (lf 1695879) (lf 1474565) (lf 1695879) (lf 1695879)) (lf 4228243499) (lf 981897982156300482) (lf 139104396091627)) (node (node (lf 48932092846101) (lf 16912449553) (lf 48932092846101) (lf 48932092846101)) (lf 66524279021593) (lf 6107586579) (lf 2072701)) (node (node (lf 10805829783) (lf 138551351017536) (lf 10805829783) (lf 10805829783)) (lf 9298023808193998979228) (lf 139103322218653) (lf 3260687)) (node (lf 100616656707747) (lf 4765294659) (lf 6778806339) (lf 3490133)))) (node (node (node (node (lf 1335443) (lf 3408231) (lf 1335443) (lf 1335443)) (lf 1400875) (lf 125907840311491) (lf 925797)) (node (node (lf 3422773267) (lf 16912449541) (lf 3422773267) (lf 3422773267)) (lf 106114751783081) (lf 8707854109071898132676) (lf 7449960527)) (node (node (lf 10404368998033204142098) (lf 128654135607336) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 1531963) (lf 8120901719) (lf 140754602934462)) (node (node (lf 123705863954589) (lf 128657491050586) (lf 123705863954589) (lf 123705863954589)) (lf 106115691372703) (lf 69825364418639) (lf 3227941))) (node (node (node (lf 319495) (lf 3539315) (lf 319495) (lf 319495)) (lf 129205167022243) (lf 963883583311200390) (lf 8121098281)) (node (node (lf 1237015) (lf 15033491552) (lf 1237015) (lf 1237015)) (lf 12148056213) (lf 14966972619) (lf 141303419363565)) (node (node (lf 1946378261) (lf 17047126142) (lf 1946378261) (lf 1946378261)) (lf 104466222637210) (lf 123709622509721) (lf 141303419248833)) (node (node (lf 87650737709102135901454371) (lf 131957099724906) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (lf 9371806279240076607646) (lf 122610245099679) (lf 3522875))) (node (node (node (lf 1679517) (lf 3506557) (lf 1679517) (lf 1679517)) (lf 12684992683) (lf 58829979607107) (lf 1941613)) (node (node (lf 118209782145171) (lf 12482723857) (lf 118209782145171) (lf 118209782145171)) (lf 855785096552431766) (lf 132506252353741) (lf 2072825)) (node (node (lf 8117414157133615939732) (lf 128655343566906) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 139101174472891) (lf 121510733373595) (lf 3383707)) (node (lf 8412490009117514285188) (lf 106115557171377) (lf 141302345474265) (lf 3162443))) (node (node (node (lf 927837191354318982) (lf 12483338298) (lf 927837191354318982) (lf 927837191354318982)) (lf 7449600047) (lf 5436448843) (lf 130307900350669)) (node (node (lf 119307280507029) (lf 105563317338136) (lf 119307280507029) (lf 119307280507029)) (lf 101717107974297) (lf 186922480205844) (lf 208915598770236)) (node (node (lf 12819095707) (lf 125357748158536) (lf 12819095707) (lf 12819095707)) (lf 35738356211759) (lf 1135030266232406172) (lf 3195157)) (node (lf 819750800901554310) (lf 6644392003) (lf 811043) (lf 3490135)))) (node (node (node (node (lf 1089541) (lf 3391851) (lf 1089541) (lf 1089541)) (lf 58827831894059) (lf 1026932878448541828) (lf 991345)) (node (node (lf 84672462880915) (lf 11275395112) (lf 84672462880915) (lf 84672462880915)) (lf 132503030833321) (lf 6376005711) (lf 8523735119)) (node (node (lf 120407060603027) (lf 12215287862) (lf 120407060603027) (lf 120407060603027)) (lf 33539064487963) (lf 53332287348761) (lf 141304359002337)) (node (node (lf 106113677893785) (lf 139652607492186) (lf 106113677893785) (lf 106113677893785)) (lf 105015911309487) (lf 105785658223678075989245982) (lf 3309867))) (node (node (node (lf 1368199) (lf 3424633) (lf 1368199) (lf 1368199)) (lf 1417261) (lf 119310502125765) (lf 61030076801067)) (node (node (lf 47832447000599) (lf 15704580202) (lf 47832447000599) (lf 47832447000599)) (lf 34638307680279) (lf 16040845519) (lf 141303419347153)) (node (node (lf 4093878293) (lf 123157516910646) (lf 4093878293) (lf 4093878293)) (lf 1548349) (lf 136904298930377) (lf 3162371)) (node (node (lf 93469629776035) (lf 136355548954736) (lf 93469629776035) (lf 93469629776035)) (lf 35738356228129) (lf 140202699579551) (lf 3350935))) (node (node (node (lf 385055) (lf 3408255) (lf 385055) (lf 385055)) (lf 12684992677) (lf 129206509478091) (lf 68726792478765)) (node (node (lf 7896026205551422750854) (lf 15033171985) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 35737953558553) (lf 712787) (lf 2072757)) (node (node (lf 6375612447) (lf 139650460008506) (lf 6375612447) (lf 6375612447)) (lf 106115557138605) (lf 122060556427418) (lf 3195149)) (node (lf 30239321546787) (lf 141300197695649) (lf 9445746397716005191888) (lf 3342667))) (node (node (node (lf 663569) (lf 14362001413) (lf 663569) (lf 663569)) (lf 16040468655) (lf 7315529805) (lf 132507057823917)) (node (node (lf 119309428007063) (lf 125354526933016) (lf 119309428007063) (lf 119309428007063)) (lf 101717107875993) (lf 12617996333166656897094) (lf 141304224653533)) (node (node (lf 14966841503) (lf 138551887888456) (lf 14966841503) (lf 14966841503)) (lf 69823350956063) (lf 69825498701915) (lf 3277079)) (node (lf 92919941079177) (lf 13624729795) (lf 59930162520133) (lf 3490139))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 3440993) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 101716705222793) (lf 6778560579) (lf 15369543845)) (node (node (lf 1204243) (lf 15301910628) (lf 1204243) (lf 1204243)) (lf 16040452263) (lf 15906480331) (lf 9298240007367613317292)) (node (node (lf 7969822190145161576584) (lf 12080971816) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 101716973658265) (lf 122060287959190) (lf 210015244501054)) (node (node (lf 53330676293663) (lf 128657222615126) (lf 53330676293663) (lf 53330676293663)) (lf 69823216672799) (lf 69825498701903) (lf 3244315))) (node (node (node (lf 1122437) (lf 3285391) (lf 1122437) (lf 1122437)) (lf 129204361732267) (lf 98530627489893313900199942) (lf 598057)) (node (node (lf 99516071190675) (lf 12483354682) (lf 99516071190675) (lf 99516071190675)) (lf 3691405347) (lf 7449731143) (lf 140203907735759)) (node (node (lf 120409073868947) (lf 14631207002) (lf 120409073868947) (lf 120409073868947)) (lf 11584834534455804051482) (lf 8120901705) (lf 141304358904001)) (node (node (lf 8264866511433774596240) (lf 138553498501216) (lf 8264866511433774596240) (lf 8264866511433774596240)) (lf 140200551833775) (lf 123710025162959) (lf 3408183))) (node (node (node (lf 6198790635083801870468) (lf 3187075) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 4094042157) (lf 936859236700815496) (lf 130307900137643)) (node (node (lf 100615582834835) (lf 16912449543) (lf 100615582834835) (lf 100615582834835)) (lf 11437260579666835849238) (lf 101553901283135817486237712) (lf 9445818464107209818288)) (node (node (lf 14832345243) (lf 138550679928886) (lf 14832345243) (lf 14832345243)) (lf 68723570860061) (lf 1117012018962432152) (lf 3260675)) (node (lf 99517145063587) (lf 11806208975238511067168) (lf 53332690018337) (lf 3178821))) (node (node (node (lf 1695889) (lf 1089543) (lf 1695889) (lf 1695889)) (lf 3288719403) (lf 129206509461699) (lf 68726792429613)) (node (node (lf 31338296188951) (lf 16107044881) (lf 31338296188951) (lf 31338296188951)) (lf 35737953443865) (lf 5839151171) (lf 17249018041)) (node (node (lf 6375596055) (lf 128655746220096) (lf 6375596055) (lf 6375596055)) (lf 9298023808194401697948) (lf 123709890977949) (lf 3162383)) (node (lf 3691372583) (lf 9445602264933327044768) (lf 9445746396616225063072) (lf 3375445)))) (node (node (node (node (lf 1204359) (lf 3391845) (lf 1204359) (lf 1204359)) (lf 828755251310133384) (lf 97926681079912863791333380) (lf 909383)) (node (node (lf 1812127763) (lf 16107217008) (lf 1812127763) (lf 1812127763)) (lf 35737416622125) (lf 14832738501) (lf 8523751535)) (node (node (lf 50031738740763) (lf 117659019165736) (lf 50031738740763) (lf 50031738740763)) (lf 136902151184537) (lf 1777753) (lf 140203773386943)) (node (node (lf 53330676293657) (lf 139652339056726) (lf 53330676293657) (lf 53330676293657)) (lf 106115691405471) (lf 52232909938719) (lf 3277089))) (node (node (node (lf 1105927) (lf 3424627) (lf 1105927) (lf 1105927)) (lf 102816082649251) (lf 118211393151171) (lf 8121000009)) (node (node (lf 810731505810817156) (lf 14362001415) (lf 810731505810817156) (lf 810731505810817156)) (lf 103916265447589) (lf 14966989007) (lf 1080995317913600174)) (node (node (lf 981886983952621714) (lf 16107602032) (lf 981886983952621714) (lf 981886983952621714)) (lf 103916399583387) (lf 66526963769369) (lf 141303956250849)) (node (node (lf 2886000675) (lf 136354743648356) (lf 2886000675) (lf 2886000675)) (lf 9371810785588751548574) (lf 140202833862815) (lf 3359035))) (node (node (node (lf 9887797121271134814212) (lf 3416479) (lf 9887797121271134814212) (lf 9887797121271134814212)) (lf 90673421238059478307651620) (lf 1663051) (lf 1071986469458493610)) (node (node (lf 118209782161559) (lf 1474577) (lf 118209782161559) (lf 118209782161559)) (lf 104465954168998) (lf 132506252353743) (lf 811059)) (node (node (lf 12684861589) (lf 117660227125306) (lf 12684861589) (lf 12684861589)) (lf 106115557187765) (lf 1558297154224275482) (lf 3449251)) (node (lf 125905692598437) (lf 106115691389105) (lf 12986944728738332016672) (lf 3211591))) (node (node (node (lf 1433759) (lf 1474693) (lf 1433759) (lf 1433759)) (lf 7449468971) (lf 1053955576194228418) (lf 132507057873101)) (node (node (lf 84628054144109948558278664) (lf 12080840728) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (lf 11511308769138242404376) (lf 186922882973764) (lf 25502392428)) (node (node (lf 12819112095) (lf 139650862661696) (lf 12819112095) (lf 12819112095)) (lf 1564735) (lf 1135030266232520908) (lf 3293455)) (node (lf 100617059377319) (lf 5033730115) (lf 6778806307) (lf 3359063)))) (node (node (node (node (lf 1597587) (lf 3424615) (lf 1597587) (lf 1597587)) (lf 32438747504683) (lf 125907840344261) (lf 991333)) (node (node (lf 10134659219) (lf 16912523388) (lf 10134659219) (lf 10134659219)) (lf 132503030849705) (lf 1695823) (lf 7449960495)) (node (node (lf 102815008792731) (lf 131952670539816) (lf 102815008792731) (lf 102815008792731)) (lf 34638710399027) (lf 5973401625) (lf 1153061708313116862)) (node (node (lf 106113677910169) (lf 131956025983066) (lf 106113677910169) (lf 106113677910169)) (lf 140200686117047) (lf 69825364418591) (lf 3227943))) (node (node (node (lf 581639) (lf 3252619) (lf 581639) (lf 581639)) (lf 837765199746654370) (lf 1646665) (lf 1925227)) (node (node (lf 30238247673875) (lf 15301640199) (lf 30238247673875) (lf 30238247673875)) (lf 846777897163456660) (lf 16040714443) (lf 132507192107217)) (node (node (lf 4093878299) (lf 102266795671606) (lf 4093878299) (lf 4093878299)) (lf 855787295844155546) (lf 136903762043081) (lf 9482770506747171700960)) (node (node (lf 11208532131) (lf 136355146301546) (lf 11208532131) (lf 11208532131)) (lf 1581121) (lf 140202699612367) (lf 3178813))) (node (node (node (lf 1679533) (lf 3539325) (lf 1679533) (lf 1679533)) (lf 15906218155) (lf 12175256455500821782594) (lf 68727060930667)) (node (node (lf 118209782210711) (lf 12885426193) (lf 118209782210711) (lf 118209782210711)) (lf 104465886920854) (lf 132506252353737) (lf 2040037)) (node (node (lf 1302559) (lf 131953878499386) (lf 1302559) (lf 1302559)) (lf 103916399665325) (lf 122610245001371) (lf 3178761)) (node (lf 8412526040113556504708) (lf 141300197728441) (lf 123709890961569) (lf 3195211))) (node (node (node (lf 139273) (lf 12885426181) (lf 139273) (lf 139273)) (lf 11879702699) (lf 5167996997) (lf 130307900350637)) (node (node (lf 101715631349911) (lf 109961363914776) (lf 101715631349911) (lf 101715631349911)) (lf 106115288719529) (lf 186922882859028) (lf 208915598770236)) (node (node (lf 14966579355) (lf 128656283091016) (lf 14966579355) (lf 14966579355)) (lf 35738356211743) (lf 1826911) (lf 3227925)) (node (lf 1384489) (lf 97322144410151951708749891) (lf 7181459523) (lf 3359067)))) (node (node (node (node (lf 73733) (lf 3441003) (lf 73733) (lf 73733)) (lf 58827831861283) (lf 1630279) (lf 925769)) (node (node (lf 1220629) (lf 1474567) (lf 1220629) (lf 1220629)) (lf 132504104607917) (lf 7449747535) (lf 8523735087)) (node (node (lf 120409073885339) (lf 12483723322) (lf 120409073885339) (lf 120409073885339)) (lf 34638576115755) (lf 66526426882073) (lf 141304359002305)) (node (node (lf 123705863938201) (lf 125359358771296) (lf 123705863938201) (lf 123705863938201)) (lf 105015911309471) (lf 123710025195735) (lf 3457325))) (node (node (node (lf 1630343) (lf 3449251) (lf 1630343) (lf 1630343)) (lf 3288703019) (lf 119311039013063) (lf 13355938164705535475786)) (node (node (lf 47832446984211) (lf 16107044871) (lf 47832446984211) (lf 47832446984211)) (lf 30239992635415) (lf 8781650092566125297862) (lf 141303419347121)) (node (node (lf 10478020867438799962132) (lf 125356540198966) (lf 10478020867438799962132) (lf 10478020867438799962132)) (lf 35738222026797) (lf 123709622395033) (lf 3187075)) (node (node (lf 55528088969251) (lf 138554572243056) (lf 55528088969251) (lf 55528088969251)) (lf 35738222010401) (lf 8265145767599913156766) (lf 3408193))) (node (node (node (lf 647215) (lf 3441023) (lf 647215) (lf 647215)) (lf 15906218149) (lf 120410282221763) (lf 68727060930661)) (node (node (lf 1253401) (lf 15033573472) (lf 1253401) (lf 1253401)) (lf 66524816023607) (lf 745555) (lf 1876149)) (node (node (lf 2080595991) (lf 109964048269376) (lf 2080595991) (lf 2080595991)) (lf 106115557138589) (lf 120960977551514) (lf 3244301)) (node (lf 30239724216359) (lf 7121298999747529801888) (lf 8302034753247350751392) (lf 3178833))) (node (node (node (lf 1187977) (lf 14362386518) (lf 1187977) (lf 1187977)) (lf 11745452199) (lf 7315497029) (lf 139104396091597)) (node (node (lf 119307817394325) (lf 128653061865496) (lf 119307817394325) (lf 119307817394325)) (lf 136901614297257) (lf 12617996333166656897046) (lf 16980484317)) (node (node (lf 8191210140627843104918) (lf 139651399532616) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 69823216705591) (lf 53332690034719) (lf 3424537)) (node (lf 97318121824393) (lf 111063963566275) (lf 7315693637) (lf 3318163))))) (node (node (node (node (node (lf 1204357) (lf 3490145) (lf 1204357) (lf 1204357)) (lf 6789194545579406164104) (lf 5167980613) (lf 129757741613220)) (node (node (lf 1543675923) (lf 15704342533) (lf 1543675923) (lf 1543675923)) (lf 16040583343) (lf 14027432133) (lf 1957999)) (node (node (lf 7969822190145161560200) (lf 102265856147496) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 136901614280873) (lf 118761685827734) (lf 1720444884026638398)) (node (node (lf 35736342732825) (lf 131955757547606) (lf 35736342732825) (lf 35736342732825)) (lf 96111964126363120197550110) (lf 69825498701855) (lf 3277083))) (node (node (node (lf 1220741) (lf 3482023) (lf 1220741) (lf 1220741)) (lf 102815948431523) (lf 113812943986883) (lf 8121098341)) (node (node (lf 99516339626131) (lf 12885426183) (lf 99516339626131) (lf 99516339626131)) (lf 3691405331) (lf 7449862223) (lf 140203907735727)) (node (node (lf 837756402579759250) (lf 15033860192) (lf 837756402579759250) (lf 837756402579759250)) (lf 11584834534455803985946) (lf 5973286937) (lf 141304358772929)) (node (node (lf 8265006124671624773776) (lf 139653010145376) (lf 8265006124671624773776) (lf 8265006124671624773776)) (lf 140200551833759) (lf 140202833862871) (lf 3424567))) (node (node (node (lf 7379382255801213173892) (lf 3219847) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 7315267629) (lf 972888033719779464) (lf 131407411765419)) (node (node (lf 118207768879251) (lf 16912539772) (lf 118207768879251) (lf 118207768879251)) (lf 11437260579116744491030) (lf 114912858317001) (lf 1153054011731607728)) (node (node (lf 10805813397) (lf 139650191573046) (lf 10805813397) (lf 10805813397)) (lf 68723839311917) (lf 1117015867454455960) (lf 3326211)) (node (lf 125905424130211) (lf 11806208974138999439392) (lf 1585320401457315920) (lf 3195205))) (node (node (node (lf 1302663) (lf 1089553) (lf 1302663) (lf 1302663)) (lf 7449485359) (lf 129207314800843) (lf 110016382146554406048989228)) (node (node (lf 31338296188949) (lf 16643981329) (lf 31338296188949) (lf 31338296188949)) (lf 66524816023593) (lf 5839151123) (lf 16711884985)) (node (node (lf 6375858207) (lf 131954281152576) (lf 6375858207) (lf 6375858207)) (lf 9298023808194401632412) (lf 139103053766861) (lf 3211535)) (node (lf 88858040197222780681601030) (lf 9445602263833815416992) (lf 827491) (lf 3391829)))) (node (node (node (node (lf 1335431) (lf 3424613) (lf 1335431) (lf 1335431)) (lf 828759099802173576) (lf 112713432342723) (lf 909351)) (node (node (lf 3422740499) (lf 16643981317) (lf 3422740499) (lf 3422740499)) (lf 91882494582086001678942224) (lf 15906480325) (lf 69826572574767)) (node (node (lf 50031738707987) (lf 123156577386536) (lf 50031738707987) (lf 50031738707987)) (lf 136901614182553) (lf 6510288983) (lf 140754603065566)) (node (node (lf 87045020344130017658339344) (lf 123159932829786) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (lf 140200686117051) (lf 69825364451407) (lf 3359011))) (node (node (node (lf 73735) (lf 3473779) (lf 73735) (lf 73735)) (lf 129204361715875) (lf 927851487757353094) (lf 6778593321)) (node (node (lf 810733704834072708) (lf 14362402902) (lf 810733704834072708) (lf 810733704834072708)) (lf 12685090997) (lf 16040730831) (lf 1144045712696787118)) (node (node (lf 1286173) (lf 16644472952) (lf 1286173) (lf 1286173)) (lf 105015911211163) (lf 123709622509769) (lf 141303956250817)) (node (node (lf 6644097059) (lf 138553766936676) (lf 6644097059) (lf 6644097059)) (lf 9371810785588751483038) (lf 122610245099727) (lf 3391803))) (node (node (node (lf 1417361) (lf 3441021) (lf 1417361) (lf 1417361)) (lf 11879686315) (lf 58829979623499) (lf 129758144315562)) (node (node (lf 100615985488019) (lf 1474705) (lf 100615985488019) (lf 100615985488019)) (lf 104465954168982) (lf 123709085556937) (lf 679987)) (node (node (lf 14832345237) (lf 123157785346106) (lf 14832345237) (lf 14832345237)) (lf 106115557187757) (lf 1558297154224209946) (lf 3514795)) (node (lf 125906229469349) (lf 141300197744817) (lf 1585320401054597152) (lf 3227975))) (node (node (node (lf 1695903) (lf 12214902838) (lf 1695903) (lf 1695903)) (lf 4228243495) (lf 1053962173398221003) (lf 132507057873069)) (node (node (lf 84628054252200188107210760) (lf 100065759117336) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (lf 106115288719541) (lf 186922882973716) (lf 208915598770236)) (node (node (lf 14966595743) (lf 117661166649416) (lf 14966595743) (lf 14966595743)) (lf 35738356244535) (lf 1135030266232520860) (lf 3326223)) (node (lf 100617059360931) (lf 6644342851) (lf 876643) (lf 3408215)))) (node (node (node (node (lf 1597603) (lf 3457383) (lf 1597603) (lf 1597603)) (lf 32438613270563) (lf 918844288368394372) (lf 827465)) (node (node (lf 10403094675) (lf 17046741118) (lf 10403094675) (lf 10403094675)) (lf 132504104607919) (lf 5436465227) (lf 69826438324303)) (node (node (lf 120407194837147) (lf 136350717116456) (lf 120407194837147) (lf 120407194837147)) (lf 34638710399003) (lf 53332287348809) (lf 140203706269886)) (node (node (lf 123705863954585) (lf 136354072559706) (lf 123705863954585) (lf 123705863954585)) (lf 140200686117039) (lf 105784551419033653416149022) (lf 3162411))) (node (node (node (lf 1122439) (lf 3375481) (lf 1122439) (lf 1122439)) (lf 1053937981860438178) (lf 44535120453701) (lf 61030211084387)) (node (node (lf 30238650343447) (lf 15301927012) (lf 30238650343447) (lf 30238650343447)) (lf 1499191) (lf 14966972615) (lf 141303419363537)) (node (node (lf 2214830101) (lf 105565330604086) (lf 2214830101) (lf 2214830101)) (lf 103366643761306) (lf 119311441666201) (lf 9482770506747171569856)) (node (node (lf 11476967587) (lf 138554169589866) (lf 11476967587) (lf 11476967587)) (lf 35738356260921) (lf 140202699612319) (lf 3277117))) (node (node (node (lf 918828892453732484) (lf 3359103) (lf 918828892453732484) (lf 918828892453732484)) (lf 12685025453) (lf 12175328513094859710530) (lf 68726792478821)) (node (node (lf 6715326495144419672198) (lf 14362001425) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 1515577) (lf 8265082710607389065360) (lf 2039989)) (node (node (lf 2214846487) (lf 136351925076026) (lf 2214846487) (lf 2214846487)) (lf 103916399665309) (lf 122060556427466) (lf 3326217)) (node (lf 8412526040113757855876) (lf 106115557105825) (lf 123709890896033) (lf 3244363))) (node (node (node (lf 270353) (lf 12885991488) (lf 270353) (lf 270353)) (lf 11879702695) (lf 7315497035) (lf 139104396091621)) (node (node (lf 119307817394327) (lf 117657945423896) (lf 119307817394327) (lf 119307817394327)) (lf 106115288719513) (lf 1761367) (lf 17249050861)) (node (node (lf 12819095703) (lf 131954818023496) (lf 12819095703) (lf 12819095703)) (lf 69823350956087) (lf 53332690034775) (lf 3277077)) (node (lf 97318121824421) (lf 13356277955) (lf 7181459491) (lf 3391835)))) (node (node (node (node (lf 172037) (lf 3457387) (lf 172037) (lf 172037)) (lf 10994520702001000833058) (lf 5839069255) (lf 925737)) (node (node (lf 1677893651) (lf 1474695) (lf 1677893651) (lf 1677893651)) (lf 132504104607913) (lf 6375989323) (lf 140203907735787)) (node (node (lf 102815008776339) (lf 12886376512) (lf 102815008776339) (lf 102815008776339)) (lf 34638576115739) (lf 6510288969) (lf 141304358969585)) (node (node (lf 123708011454621) (lf 128657893703776) (lf 123708011454621) (lf 123708011454621)) (lf 140200551866551) (lf 123710025195727) (lf 3178801))) (node (node (node (lf 1122313) (lf 3473785) (lf 1122313) (lf 1122313)) (lf 4094009387) (lf 119310502125705) (lf 13355938164705535475754)) (node (node (lf 47832447049751) (lf 16107233392) (lf 47832447049751) (lf 47832447049751)) (lf 11437260579666835947558) (lf 1712209) (lf 1153054011731837136)) (node (node (lf 10805813403) (lf 128655075131446) (lf 10805813403) (lf 10805813403)) (lf 35738222026781) (lf 136903761928345) (lf 3195139)) (node (node (lf 55528357404707) (lf 138555109113976) (lf 55528357404707) (lf 55528357404707)) (lf 11806208975238779568176) (lf 9371954918371161129118) (lf 3522881))) (node (node (node (lf 9961593105864873607174) (lf 3506559) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 15906349229) (lf 129206375243971) (lf 68727060930637)) (node (node (lf 18143619768341) (lf 15301640209) (lf 18143619768341) (lf 18143619768341)) (lf 31339772715033) (lf 680003) (lf 138555109966004)) (node (node (lf 4228112411) (lf 117660629778496) (lf 4228112411) (lf 4228112411)) (lf 139101174472877) (lf 122060489179290) (lf 3260685)) (node (lf 3691323431) (lf 9445602264933595545776) (lf 9445746397716005191840) (lf 3211601))) (node (node (node (lf 1319057) (lf 14630821978) (lf 1319057) (lf 1319057)) (lf 12819226795) (lf 14027432139) (lf 139104396091565)) (node (node (lf 6789122479188201341064) (lf 136349643374616) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 136901614297241) (lf 12617969311018801217558) (lf 2089087)) (node (node (lf 1318945) (lf 119861129461846) (lf 1318945) (lf 1318945)) (lf 69823216705583) (lf 53332690001999) (lf 3490073)) (node (lf 101716168335497) (lf 1613893) (lf 13134568224772871192612) (lf 3342687))))))
set_option maxRecDepth 524288 in
private def p2458822 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x20d43e44b7384620cc25b8c7df0f8f211c3e34b6f8a7e1ba25b6c097028202ba5b5c1b703a92da602180fe96cf06e41984b65808614fc0824b638086112a425c84d10961bba5b0c5350dd12d7e348870096bb13144f9c9f300bd2d6e119833096b316c438b4b5782d204fc0d24b5588ca0ff25a9c73316a313543634b4f86720cc40a189fc8cf319ec33c4b4d85460df41924b4b93d61c0c1d6c371126d0eae1d6806d07552d2642788050de204e42e44b478b2a1c125a2c57b0e990f2e1ea83cb05992d0e2878ae296830e4c06482ce967f254c1a08964967b0b6459dc2a316730dbc15f4b3790561b4253ec03b14f92cd635383a10e212cce14a86a70d8d2b9e28f84dd15cd2cc61d38712965f0e9c2dd8712965b230c0394a0382ee142a500ca0314022ba23b2c8450ec92cae1fc846c96531b4450084fa964f1c5c387838f0e712c9602f80c10ed620943bd4b23873e0b52590c0df15bd2c7e42786f2963b194c3764b1b8dda2c6654484ec8fd320f43f4480f907a203a3bec83d0ef91ea63e087a88f7f005404c87be962f073c1034b1585ea0f9a589c30907b92c463438702955b2ab42764b0f86e21c0a50cc2c114320afa3b4c76900bd2c3653f85c896171c7456048079012201a584c6550dd92c1e00a81250f7d2c16511863e960702cc27e4b01873e1c4257fcaa50de12bf63768afb954a1c0257cc5c90de229744014af7877217223a6c52d0e992bd62918aec8f4f20f43d34815907a20523f3c7e709dd2bce06682f702092bc6066810495df14a417486e294031fbc426882a9077136c20f840909f62804276474d85d2063437185c90e9a20ea54dca9b15bd2bb60c685c891c31b744704aeb8f7220da574c0bb09f92b9e20484ec95cb1a1c3614ae389b613b2570c5770b8d2b7e26d84ee8f7f11b42af47518ea21efa56ec5810e0127764ee880e95b7020403e82fd04212b6617783e695af02ec1b782c095ab137c27089f695a7195c3774a0385461b4239fc8470e7d1d063a0840514051d9e3b3805e95a302ec27f4aab8d222aaa567c18506ea0f123acc759009923a630a88e88e7b1bc452f86e28e771cf439d4acd883e13ea546c6570dd9277e4ef87e890af086410e854d0a96042c0878453089e27da3e9c8450fa50d961fc848108350d8e1b2805106c51d4e37888490ea6215c4f5436189a62a321afc36106bd2b2e17a82cc8ad7124402b856b0d052b262468416958f123420d490b958e245430e890a958f189430f89768ad3141421e850a8acf15a42b34ac5896a12a43634ac38d4a132c3634ac1872a1c4a55fc3090342041255ec53d0bc52aee14f83de9573144c5334ab79072275255ac1c5156707a41064ab183d60b42557c8870cae220a556ca3f10712aae1bb87028fdb1d4c3f684fa95531c14553c6ed154b28d44244aa38d3e287a550c581153f0ddc3824a9d945e13ea3f8c83d0fe12a6e50084fa8f7321643f6438780be0e1c3b588250f7129ee24d8a7a95330c045344a4b8602292a54bc301053e0f723b7c7ff0e93017c3a4876e952b0db45414a9387ee10ba548c125067119e633c8056951f1a6c380467d8cfa1b22546c6790d9119fe33e867e95170e545294a8993ba1fa2543c389059d2a161cf8332950716043824a818e0229fe51a880094fb0a0c039474d8e9a201253dc49d0e0129e62ce8504901b2134406467f8cfe015a3bfc8090efd29de19d833294eb1a443084a738c2a220a538c74d10751e06422878094df05ec1d84a6d8e0a129c3814783908e1e0a535c4fb094a1c02534c29f07c90d661ac833294cf008c00f84db09e129961a086f094c716bc233855e94c3008c00f84f494bf20e452ec84d1095296e41c874b8e96212c3784a4d949a291252cc38f13d9295e2bd870494ab15d42824a5385de0b3a528c4d50bc5293e2d9850a949b21ac30a86dd1105292e14f83e6949311a42af4a45948a223a523c29f041d291636b886a8fcf1f9c3a58a4390721b8a1afc35f00ad290651b86e28fd70bc4168474f8e9e1faa51fc84d0fcd28f61808a3b839e082251cc703146f20dc51ac85910ad28ce2d8850a94630db416a4795906a1e523d6c7530f5928be3f8883d10b91f3e41a87ce945b17bc3684a2b89c6162421184fa902321644084a2987da11d422a840d0fa621143e24a2189722882513c2330ca128962f486570c79288e424881990b22062510c28700e5287e38f870e943b1a9450dc7190e1d286605f80bd13c9205e4138816942f0e8c2dd8716942b04942ad4a1393ce268a508c0bb0581283e2778a0194021fb2506c4910c91282e1d183329413143428189c4940f1c64502c69f0e21280e39f800494031d4c3f245678ace015a4ffc3a1067127f6325865104be121402b49fb850606ea3b3c7670eb701343a0875a8e771cec00249f988d2193a4fbc005009a1cec422875893eb20dc3d1c8590f4527ce3b288450fb927c623389ef8b6a155a4f6c34d066527ae1be870293d3118c1fe49e78c2a26724f2c1e303ca278e002805f0e7e211c3b349e18ece017a4efc6ed13bb1d3442749db87f219224ecc6e30c360b744b349d7819a141a4eac2dd0dc5274e30d892c93a3246c4e7c2dd123d272e4e589cd935a184c4dd49cb8c2a186c4d549c9930614644ce49c5938a271e2908513130127164c4850f1345) (q (ReplayFast.packedGroup 6 0x2fc629c8bb894d7164c5354a9d8b262a74547449d8a1a1ba212bc5c90e02171c0bf849d07c20f943b282570f160da4097818e97ab16145ea4bef8d1a24b25f6c6d912512fae050809f0eb2100c39f45eb8bda17ac39f4be98b022f325f3c4df09c21cfa5f2c7650ed21d0c201875897c706e411a48c98702232252ac7a510b60b0438280b314a92f7e186853917bd2f8629c86e897bf0a3c0668505059e0b442d78391001e07c25eec4db13192f6e4b6836f128d2f663b28759081613d2201c4df080613b2463c2c11706231c0614bd79772250a5eaca7b0b8d2f4e29086e297a3137c2fa876c979f08a43254bcd89b613f25e5c60b09f52f2626d876c978f0044006803a978b18fc23b86409787241449886d3175d2f062f885f313c52efe24b8456977b137c270873a977713ac3a14bb9819a14125dbc5f5176b13a43f94bb39232188c4df4bb1920a2ebe311892e8987130c2e34bad82fe0f8a5d5c0cd059d2ea627584e9021a278a3f6c7ed106d2e9e3ba878496df0df41604b6b8bde1a443f9885b0e012d962f789a896831a444d44b3787020dfc3b34ac98e8a1dda563c2a3117d279608789f693731dd43ae49a780f601dc2e6499b933a260c2bb899091b32364008800d001e011a002c40d000a1f2a40cc7c11032215c31f498f82620442464c37f1649231e3bc87689187219c45fc7f310b522ee0c787470f1922de20584ec9167245c30c89ac916324942bb8922915f17ac2f689e2915727843b980a29153138c27e48a5923e0b9c48248a1920a0b8448d489f913e22844c7858b130122862bd858112fd227e4d3898d0aee266a44dc2a3057d226625684b70891225e1b78341077d22561198b4e88831104361488d927e195c49e488985020a140dd488184662e2c325487f9716192243ec0710966194412a823490f300f401c850690ef06342e54873896e10c2437c37106fa24da1d6c70510ce0eb2436c9b90cae26c2434c6890c79218e43189b30cae26aa433c37d0e09219603685c0908f05e406c483d908e20f2431c6550cba26a242cc99d0a5a23ea423c8471302147447c484d81a60b3a423c5190a5a23da422c6ed0cba24a241ec9a31312146c47f483b924e248c28c892e906306dc418483591da0bfe17f891a84ab192412a86509067063417283c6906309440e8482f8a2220ea00cc88d003120b643e8844905321dc41e482790de20d2412c8951065202644088308ffb224441747fb912e20b23fbc88910511fd643c88268f7721b441244d9910a202203ac8690ff901ce43987fa808f21fc3fb403790ce1fd2012c025006d00b6432802c8037006c3dd402980521362022c025008900be0128046803b01d4017801c80230044039400f801e01ca006c00d00e5006645f8018908b22bc00c483d9152006241ac8a1003120ce4638018906322cc00c482f91860062416c8c9003120a645d8018904f22ac00c4825913e0062404c8b700311ff644d80188ff7229400c47f7916200623fac899003101a6034801880cf019c00c403d807a006201dc03b003100de01b8018805b00b400c47bb90c60062035c06b003100e601c8018809b1eec02640058f7600123abc7bb0ead017e3fe805e8ebf20943af4747904a1d1a3a2c8250e891f6641287d88e8720d43a14793906a1e4a3bcc8350ef11dd641a87748fab211c3ea4799908e1e623c8c8470f211dce42387728f2f21143cb476d907a1db21fac83d07e91fce4268b368f8721343fb47af909a1eba3b5c8590ed506ce42c81b28f8321643fa413d8f8204f23d9c7c10f651e7640487fa8f1f20243f9424d904e0932368c8330da11e2641886d08edb20b4368476b90521b423b1c82f0da10fd63e183f4849b1e7412641b38f1e06ca09ec7890279017e3b6805e8ebf1dac02f404d8ec601323aec75d00991d1e3af804c800b1d1c00247458e8a00123a1c743000900ce01989e494eb17bc53a4a93861e2dba514c30f16c90a3e17b8b40818700c406141c380f20a3a0c7c077031d008601081c2818300c406041e78066079a212c03508491036011840c898b008c514404180f6131200ec01d0081028e00f80a289b309445b544d7807a2a4a015c02b159110ce0158ac6886300f4219442f807a10c220cc03d085d0a8601584188107020c26b40ad81061362013c027015902ae01380aa815f009c05741a381020a8203fc07f034506a603f81a8808b00dc0224047806e011a0d2c07f0349288601e8a2081af00e406b40d98072036206dc03901b5105e01584168163009c05841d78052075a0d3c07f034d07ce01d81f283e300ec0f8441b8056106a0eac02903a9074e01481d283a300a40e84b5780fe2d5a5b6c02716d92cae2408b2a86cb00ac1b24ba5838a072c11b4ba38a3a2ba25d0c1510ae62e7e02a836a973b010c0824a2d8bc2176c0d08544905721344158a2c973712ec25686c697331b0425786c8972f010c224481f904e207a425c84b0dc52e560218106972707341084b9194822b7240dc84d10352e3e20883fc9097212c41c4b8d82ea0cca5c5c66d0cde015a3b2c76500bd2e2622d8648970f095411b4b858b4e1c4a5c1c27304e20afa5c0c38516ff161c3824761809a1ff43b04b7d8b162dee27184fa96f3053c2ee4b778caa1bba245c6c109161b1a5bac19f07c51cfe39f80048f93) (ReplayFast.packedGroup 6 0x1dac4244c2f82fe1722616c17307511bd607f816f034d19d633283470de919ce33a867300ad30ae02980510d0530a6210842313c5309e26a8448984b0fdc2184c238fe61e92129c33304a60ce2134c269035a087a610c333066e09fc5c34c1f82de01fa46ec39f0661202646e800f001a202260ec55b0abe05442418056982f00d43ad8c1698371e8c3b582c1057e17c405a80b7006530660b880d6982f128c0b389e0982b0b0413782c29827010c2234c11801e004401c4c0f8b1e2a3a606c593151d302e26985e4981313742a64bf1853a1b125f0c51317991ece42487c10a951dbe3d988548e9f1d3c3c445978ede165a5d8c5a90b4a2f1a394c37f0d1e1c0a24ec035006213fa16cc04d0fc5085e19d83e08097012c4998905124e1ca45d88be10e5e247c1b88c090aea16044918a6510aa29743a8821711da2fc424e82d912353026397891f06e23024382421785ca085a604c72f123e216c601ca5d14c92fae1a286f08cc30d0c33086ee96431fc43f48b2117991ca6025893117621ca45f0c92d0c3e24125efc18d078906f61c981bc97b314dc5dc4bc38af624925b7c4dd0a952d8626e84ec91931a3438148bb94ba1e92272c4e509f522be0818105028e069a422c4db09f5203e3e088008f570dc4382478d896211b2317c62f0aad18ce085854c8c5f05d42ae4539831e1d7c3c644a5889a1922200c633130d0fce1fd84b108310c5e109864a85db143429089c50a0a033447f424186861bbc120832284af0e041bf89e080972f0c0258932849b0a8c5b7421786e2301a0e0c52d0dc506f61c88c04821f1c141bf83810de21bb42e38bd5068611ec3b3410d8c422482025c8cd10d6249c482804b124a15ec26e8623125e043c42e885b10be29743e188070dda1bc4532854d0a96092c23b8345021a0c6c02687470eda1f6c3c683f30c72115c24b85c70b96148c0c7410f924a1374493857b119a227443588670e0a1c0448d836d07020dfc1b8891f0daa24a408786ed0de206f41258c03068a0c5c476875b0a9a148c4f087c110022f52087c84f10921f042a6854b021e0c7c25088af0ed906f617c88cd113a21ac37686f1108a092c601833b068a24b41f083df0eb60a5c0ca89e1092a3012025c927120a012c0ee892f04ae148c16f891b037a216c42f8a5d100e1bc437688c906760d0c1a2862e837b077449789050096095c49382d705da213c4288853100e06f45418b61124506f62918bd50fd2203c172891f05ae233444e886b06da0e041bf89e1080206f436a85c9068624a40bf80e7038219941f284ef05162f9c10b824c88030b7c48d82e517be247a176c9050096095c16f891b124e077449784a511921c1212bc1dd125e012c16b8927119a21ac48288ed04ae246c16c82ed10ba216c42f87e90fe2297440386f10dda0d0c1a28be11246160428784db168613f42e4847d017e22ea176c04b120a249c0ee825712360df415188ed125e2a0c3818705124615d429c850501660bb442787a703be0b1a176c6f10dda0d0c1a28bea84af23b449788cd10d60adc12b840110b6297437886ed14ca0d0c1a282ed18061d6c3d5440195061c14491857517e1095e375831306da0e041bf8371094a21244298a35100e095a0eec6231209076e23f80828097249c466889d10d62414311892f00960774427884910aa29743f487a7146a1d4454187030e0a29b449185750b0e12744768523180e247c5ec891b05460b0444d8a55170602d40ed853513c21da45f38743124210042764bd992462f644824c07868206341e0449d97e214e448d82a314a9077649389050c4624bc02588cd113a21ac37886ed06760d0c1a2849d0a460774382885d10be1fa43d388070b92171c23d87590c5e246c15182c11136037c0ed8bbd09dd18be43588cd0b8e11ec3ad87df0b9205fc532891f05f20f841c88393180a125436a8929108a18bc0204c05919e0034008800f0f75077649389050c4624bc24e85230de20d141a186ed0096233444e886b0b0e1614464891b05462fac381885d0fd21e9c160889b016a076c0ee8be497d7249c2c28587119a2274435869d13c2300c3ad48c9924e16044918a6517b2247a24eca65123e23b4186849d11da1bc41a2834314ca1bb402588cd10d62324491858109b62a0c42e885f0fd21fc44038b4309fa172423e87470f1a055c0c748c994ca247c1868be08097233444e89050dd60c4c1b6838106fa0dfc1b8891b094a213c4248853101e1fa451a880704ae148c5ea87650fba2fac2e381bd1192012c317862b008106f629185c9031222744668bd513c221ac3ad8c03037a23225f5c371123e0df448d8bdf8b02248c5ecc2f916c323243178b61124106f64f0875b0eca148c5ec840b013e2fac2f581bd0bfd095e48f82f9119a227446788ed17be248c2c0850f04ad12961b8891f06fa246c17c837f07020db4466889d10d61bc4376833b06860d141f0817f094a148c601875b13c216142e48801146a2a3a601c66311931b5449444a586e2247c1be891b119a227446788ed17be248c2c0850f09b6172440288010fd21fc451a8adf09fa13ec56e84e7094a2322600c15d011a044a5ffc00f00e92ff600787fc97f7214c5fcc8070b9127764ee86ee89cf021c27384fc97ef1a444da4bf589ce023427e4bf382b2172231dc63b0441))) (q (q (ReplayFast.packedGroup 6 0x14ec63485db061a0c2c022844b08920fdc2194d55850e1b5c36989310daa24a455186a50bce24ac602865707320e8c1d3891f123a246c58fc2a306822c7a6a9c6171241354648e8d4f854635026a6cd331251352e6a08d49923a0a8c48d4d47890611b2570c50f15c1351636a86d70c2624a26a1c4db1a8330c43764d3f8abe155c0a281269a7b01442b94d3b8132049a69cc91f123623b448e8d3785b60dbc6034c11809e00346084d358dae1b5449486d71a67184c4964c1d983a24b2698c3650abe155c0a2848d0ae52d3e0f682cc828f069c0d481470086040a594c04f04622d3a3d4c14d06d51b4626d850f16521b4421184210f522862697c3a51a5134b62dc8d2b8d521c3a694c6ab0e21349e14386ac9a4b10ac2814d23809e003c008800d104934862188d1f888e1124243841a9a371c8468d8b849a3b09e41074d1b809e14c42d385050e1e140c68cc17714411b9e02783a7074a01940078011001a21e460886e705a1345e02182109a2b010c1074ceb850a018a664c0d50a09018e02780629977042419c456f85b633aa2b6c56d00a615ba366c6cd199130a601a8c289643145459042ed8a460bb229cc0770a7132a628a8ca890fb12ec43e4c3985ea30e25f1c27d17c532be0db8cba9833026460c4bc7809e003c0068011105129f604c8cae80cb013c53e4063801e2f1a030c9c317d2262a027c06500c2018c0278c049a2715fc27d4d118e0a0db452942c385460b0a687c2a3105534361be889a91c320e45e9404f809e2382685c39f0599342606682f305a1341e29b844a98b7316c3764ba781462e9c0884d058b0a2a3a0e9c1b703a5340e119864a95b707ac16648e9802602ba465c69f0e4a0e3c3884247872a2b2a122caff0e050756123824b078d020623d85ce80fb09140e1404f91d202042fc804f0c32232c17e8adb00fa1b5c0ea4be98a1e2fa2680c1b503a50c1e42e87f1179902061838619119501f6040807d042206d41074cff8422083c0da81d4919f15ec54f430791d2020403e8063119e0c1c108820f038a07ca67ec70502c613f267dc3490de1101e20384ec99df152c376844d19dd33e62fd840c99ef0db45884cf58172165427e4a6b8f7228d45354cf386f233c634e870299df194c3244ced86821bba675c377142133a6234855699cf091c1df4ce5824a0cda16cc2d90081338e3ef804099c3039c2e44b1b8caa2c6a66fcc8b07813376092855c984b1124612844a99b70e2466d814113d9336e36e805107120bbc15a82cd06620ccc0dc813f03a607dc1ee4cd9853e1b0266bc01501553356119864e93f70d541ab80568c87190c12e89fb169d197e37686f10cbe0d143ac45418a8201142224bbb8b6604842ad45eb8922054402b44c389d22eea250c7c30a96302438284a102be022409982730ebe1da44f087870e8617ac08882a90fe5130626185c70b92130409c876699a70e643894cd1872e1c42468c8d1001e00340088826999f0a7c3644ccd8de2213c42a8a710ea21b8c2e283c09997135439985e49993321c1528742998f0134662c8230ccd1f6622b87d90f0d330e0c585c8983b1a2449544e587d61392003c00718392ec60038bb09823001c6084673800e19ca5e3c007178d22060038880912b001c44a4069800e01a243fc00710fd019e00380668073001c01c406b800e01aa01dc007007521e60038878807b001c01e4679800e19e25a7c007169d2e2e0038b8a8ad7001c2b5467f800e19fa1afc00706bd159e003856680af001c02b49fd800e27f2660c58b0e0132fe240846a997b050c0934cbb84a208d265cc14b03492c5e1808b16996f16042e34cb589fe128c27e4cb385ea0b4a658c7190e2132be0b880d88d6b1ad42f04cad89c615dc27d4cab883a327a654c0b90b1a2f3209ec187014204f2653c0d505a932762718c9c994b1a443814ca3897e328614586c2993f12fc2224c9d8b1613f264dc17f16d122461bd8766910b162c382400b8e321c4a004c4e30aee13f2003c009000e002c4428890991f119c3508648910b323c4424c9989b613fa64bc6a90b6a1c5a0adc15902b61c1264ac2f7019a2a1a649c0cd0a6629e2648c39f0e2d323e003800900161b743dd4c8d850607c2645ca5d0f79322639283950e21321e15384e10fe5126e2e7849b008132163718c8398fe20e2640c653109531fe52e86ec98fb1454574424384860efa63dc69f0e7131e6118833898ef08c432849ff846227fa63ac37303ca0afa639c3c503b20a2c1054c71880a1d0a637c70514da165a636ca5f13a931ae258850a98d31cbc37446978d2e1d921c2c385058205943824c678112044205bc385016e0b02575c6e315d613fa632c28503e5318e2bd87050a9a0db4630c10906652aee3958aba98bf144c3714c518cc61bb258fc76d163d2246628889098bb0fb422a4c5b909e31665388bd297e7160c5f94c57817e13f23dbc7470f6e0d2a62ac61b0031314e091855f0c8e0ce2628c6d70f75313e3b58836989b0d341984c4b87022dfa624c4dd09dd311e2898ade988b1c6c3874c4388f22b8a620cc3f078204dc56f4c3f82762b7a61ec5370a0930ee1498288987307b41c882d297070e0c5c18702910b185444245fb94ba1bb451f87f30bf613b261bc0410312173a61ac5ab143930ce309801893ef102c20289f69863) (ReplayFast.packedGroup 6 0x9cc0b3892b119a22740ad89e10f060eb460284b30b5e226443f8925008604bc604804b079b024c08843ad82fe15d40bc85b3145224940258c090126263a185c6d70e0a0db40b3892b165227f448e86e50e5e2eac1d641638dae087c49985750e021c1413988cd0daa24a444e85c717aa1724276847902b610243b287dd0c26010209bc6d70da624c410f89330aea233444e84db0616249c376850f109e212442987e90fe228d4535880715be2fa456e8a830b92139c0b180df04e604dc455421f8dae059c49586d312621b544948d350e3e1c440bd85e7061a24842b586530cde19b4373821f12460f3429886d71a36249c36989310a1e1c7c2ba807117361bb40d1884f10a62a4c40388ed164217221e6c04f02f61c7c68d86d702ce24ac36a838f072e301425b84ad173621f41e6829f002e1ba420d853f0a81087e36b821f0dcf136c26e89230b6224922b5c17b0dae059c49586490c9612cc13f8c04861b1b5c36a82ff8c2e24a210fc17b0dae1b4c49885b90dce301448d83a11aa1059e36b86d312621b54494865705fe1bb436b821f02ce12ec6a2892d0d4e30142db89250e1a1a1c36989310daa24a432b85e910a2212440f8ae9042618fa17fc6d705fe248c26d8167043e3514496871f0da624c436a89290cae17a4388817b061a14c66028b35074a352a186c04f0dae059c10f8d1b124e143c2ba8d45125a1c7c31a86d312621b5449484b7095a20bc36389210d7e09646158057091e110c222853f008a23b414f891f031a2fec54642ff8dae059c10f8d45125a1c7c36989310daa24a432b85e90b6216e42dd8925180a13743538b350e2224743738d4f1235087e36b8d45125a059c38f8a1f0e261a943538c051aaa05dc0b984db09ba248c49285050a16157c29a83f282cf1b5c36989310daa24a431a89331ad6059c491821f124e160457d86870f31087e36b893302ce248c6a2892d1aa635ac36989310daa24a439684d50a760c3410f86e90bb6178c48f8687029614c45468925109215ac51a81690e0601fc1bb82fe82cf354c0b38d6b0dae351449685350a0a140c2158c0502d62f0c4938a518e5a29425e1cd6b1aa614d428286d702ce140c2158c0502e224cc34886d312621b544948afb0ad62f0a6a9c6d70daa354c4944643961e2a94676456b8abe11345128a23151914c62c58afa85230344090809a82cf1b5c36a89291aa61b5c36989310daa24a432b89330522249c3768849146a1a440b38add0a6a248a0b3c6d71266059c36989310daa24a432b8291124e1bb44248a3510a2207c0368d6b0d2232945128add15f60db422689230af6140c28289250852155c2af8145013215cc69f803d00aa190a0b3c6d70da624c436a89290cae24cc14889270dda212451a8851103e213c40a82631ad617a4466886b113a1a1c31f8add1246185c6528afb1242059c2c2853513c21da42818795083a29d430c81ad03ce2f9c15c8d4085231b5c36a892905221a1c13d8281050e354c02786d71a8a24b43968d6b126618d436989310daa24a426a853b061a176c364891f0ad6097c54683311092247451a8b0e85231b5c6a2892d0e5a35ac36a89290c6a087c49185310c2e248426a85db009e1b1c35f82910ad535ae36b89330d2235aa6b2c6d70616359449185a5180935ae2ba86d70da624c436a8afb125135a61be8d678fe6216c3834ae98dae13742ba86d312621b5449486570bd22334435889d0f8220645748c0895f72bec5464d658dae0c2c2d489229a371b5c68d830b124530ee25b80648f331b5c4958691183a287c4994643845a1b5436b89290da60cc41b58643037607a46b04643836a30ec0eb431d809e049408e812308ce11842348c0500ae1eec11786430c960a1c444825b84b60cc210fc6d70da624c436a89290cae2a9c02786d70da624c436a89290cae17a4185870f1266136c466889d151a3504428881f063a1c043818a250c7e164c2c58595089a09ac49289e10aae1e642b28561043e08ec02b4d63997624ca18ec6d706161c3c3488932843f18fc38181b1063a087a321c04f08d2118408e812500ae190c03449fd809e1b5c594891d10ce1eac48d891f05f20b3413e827707be0f940a489fc99771a4449547218dae1b4c49886d512521bb454686530cba24ac496864b04ea1b02185c6d709b61b4c49886d5125215d41858cbb12661c842d585ad0b421c446028925074209fc1d28397123a246c48f8a650546213c424876d0f8217a42a5892b1abf11343284d578b3e301265dc57506161b5c36a89290c2624b43968cbb0d8e355c35f8d63180a05ec6af4d638aea184c4968cbb0e5a12dc41789210a76112437482051ac318644824d5f809e1b5c36a89290aea0c2c36989310c2624b43968cbb0d8e096432985e709b605bc2d18175124a20bc3768d411242212429d8a350f821794382854d0bd60c7c6aec3331239355e36b86d312621b544948613125a0a5c13c82750522247c35f86531aae2ca448e8d5b99da356655287aa9aaf194c36b891f0da624c436a892b18561a441b587010662216c48e8a5d19d932ee26a8d5286171b5c36a830b12512ba665d891c861715d426d86170c261864490892d120a14ec3968a930dd223b417e830b0a2a246c48f8ae90fe221746ab8a9f1265355e25d85ad0d4e3012186c04f09aa)) (q (ReplayFast.packedGroup 6 0x1284329833b062a2494324891d063a0cca0ebc581105e143c26d885d10b6217c3f487f114ba201c5718adf09f61bb43788cb7081604ec211866505b1021602780290dae3514496813702ce24ac36a8929124e1cb418689210a76135437485db0bc6052c5c586bf0d920eb43508c05032e30940278205008900a636b8167125604dc6a2892d154624cc36a89290bce1b4c49888cd10d622746a985350a0a140c059842b085218ac0148085180a055406a817101a205dc48d833910f224740d58270810b013c29a86d71a8a24b409b8503085610a4315802902ce24ac351864b0ca219bc336846b010a247418e8007066d021602786d702ce24ac29a8d45125a04dc281842b085218ac01486a30ca2192c336846b1716098c2828aa312661b5449485e70da624c4466886b113a0b1c47681d70ab615943768927109e212442985230fd228d44038c4b17aa278417e81ab05521eec069891b06fa021217ecbe71a8213b4155874083af013c36b81371a8a24b40b3892b154614d4351864b17161944281842b085219b423582c711da19bc13185050da624c449988cd113a1b540848099183221e40f781bb03ae07d417e8c690dd20b3448f872d06da33b41a08d5b124e212442a85870b0a06343d6875100be0c9c1e187a1038708f40e142c78dae0c3c2ad8b6d027e0b1c528804a861f15940a5814f00960b1e1878b94810b02cc36b8167125604dc6a2892d154624cc36a89290bce1b4c49888cd10d6021404c855b0aca1bb46a08927109e212426f87a7146a0b1c5368b81006500a609b85050dae059c4958d45125a2a8c36a80290cba1c7c6028231045e09f413a891d0f76034c04c891b054615ac32286c10dca1cb4397471f826e141405986d702ce24ac6a2892d154624cc36a89290bce1b4c49888cd10d622740aa80d501a2246c43c81ab04662474138c37d05461bb46a0884f1092138426f87a7146a1d0c163870314da09c43b4456b8dae04dc36a89290bce1b4c498855f0ad6350232ec1370a0a1b5c0b3892b1a8a24b455189330da624c436a89290d0e0eb460280d501a21bb448d8879109208cc51a89eb123918ae09b85350a0610a421585050dae059c4958d45125a2a8c49986d51252179c329862b0c92193c34383ad180a03540b880d11236157c43c89250466137448e8ac713d518ae32981370a6a140c214842b0dae3514496816712562a8c36a871f0c9618ac014865d18d21ba439689270e423014118827d04ea2474397c20900951c8636b86d31262247c09b850502ce24ac06a80d110f208cc48e8d391916299238fc1370a6a140c215850501661b5c0b3892b1a8a24b455189330daa24a434383ad0c8e301406580d502e205dc476891b067224741be82a313d621743d382c105ae0b6c634891e8cbb04dc29a8503085210ac28286d702ce24ac06580c7180a08bc43c462b809e1b5c0b3892b0ca6192c36a89290da624c43328663026e14d42818429085614146a2892d154624cc2f388cd10d6227416b86e50d7e1b042688275049e11ac02b8c05025e045c06a80d102ee1d64003891b10f20ccc0d5891d177a0df415187f314a9174625481da8ad71374492421f86fa0a8c16341378dae1b544948d33043e1b5c09b84bb0daa24a4369893102ce24ac1d68c0502ea05bc0bd8d650d0e15d434f872f12661c0442d8a5d0de20cec1f18333053e14c6025891c843f1b5c09b84bb0daa24a4369893102ce24ac1d68c0502ea05ec2ba891f043e246c6a2892d0d3e14c449945418dda2a9454f43ad8d4634ca10fc6d7123e04dc25d86d51252087c496862b120a0bf417c8ceb180a0a1c16642f982f205ec167421f856e04dc25d86870aea1b5c0b3892b0d461a7c6b28c051266249c0bc817b059e1c0441a885f0a4606345fc41378dae059c49586d312621b5449481370ca61974324864b0ad624b425983ad180a05e42a0821f12360b3c17c82fd0d82093c0d1421f8a820eb46b286d70da624c436a8929026e19744968653043e24cc2ba85d1123a012c433885b19b22974532891e8ba3013c36b8167125604dc329864909660eb46028175089a15ac32586d31262087c4998575066608ac19d86f1109228d43e08a9f123e0d4402b846116de24922a0c6d702ce24ac09b86530c9212cc1d68c0502ea05e436989310daa24a432e892d0ad6087c49985750dca1cbc167891f123614c654f885b14ba1bc4532833b1ab90eb636b86d502ce24ac09b86530c9600a4369893112521974496821f04fa09d4118891d075a012c36086e504110eb636b86d312621b5449481370cba24b4329856b043e24cc2ba816712561cb44fe885b14ba1c820b1c04f0ba2067c5c586c4826f1b5c3698931043e24cc2ba816712561bb44248a350e0a0db409b89271aca2ca44fe891d0e620dc448f41378dae1b4c498821f126615d43768849146a1c141b681371246059c49585c302c6137449285af0b663014594891d06e2219c025891f12360c2e0f68aca82c7170c36b821f126615d436989310dda212451a87010e0a09cc42988070f82213c3f481371246233436a8929113a058c28685230a3e23b449085e70d1a2a3c6a0892d06160eb42e58531180a05542d98765124a1f742a58473008114c644c80431ac10eb602785750dae087c49987010d1a24b41858a8f0e0a) (ReplayFast.packedGroup 6 0xa4497816712660db4143827f194a24ac325865d0633059c49981bd106e28d41b68ca5125619a4464892c837b00a449781bd063214a44764319805224bc0868319005224bc0de850d079e274c3118615120a24a40218521124e13542258601026e0a1c13c86c2826f301409b870982ee14121e7c029125e0f3c0de4319805224bc0de850d0c42248418c8d25079f144c4914319805224bc0de86211242143444c804303b906f6014892f13a6013c0de82870d0e0f3c4918029125e059c49986e306da233443586b10e12288460284bb0d4212d42858503125618543108ca51252248442e885b0db214dc52e881b126223b417482e30632247c48d84dd0712034c69f89248e1300a4497817b02ee141418e88ed0a6e043218ec2e905c6247c1c9891a837b1c841e78923005224bc37189d30c42188c3848921120a0c74265872f11da0ba4171891f037a246a397c2d70a6e010c39789cf12362ee4066817b028e0412397ccd9053e0f44107810502ee0192390c029125e1b8c1e789230e4214d449686150c42188c4948921120a1354297831d0c02112c02188ed05d2247c396c29f16a51c860278029125e0a1c09b8621124214bc2818d190a091c7e171891a8e1b05cc2ad43cf879e1a1c014892f02ce24cc1b688cd10d6185430d862112521b6449884db0e06217442d8a5d10360c6640a87e90dda13bc27686f108fa092c09d87590eba01343cb87c91046103433385f517a20fac1f686410c220c6413446e982f6355a1e7c029125e059c499836d0ad60f3c32986e88e13194c0b3893306da00a449786e98c2a24a436c8669126224ac373caa719490f3e014892f02ce24cc2b5836d063a12fc1e789270b02171c53f8a82879f1354086431d809e00a449781670dc60b5c35f86c3079e247c4e788a505d2246c14d88ed0c2a188449489210db2010c39b853d089610543028057041a0674165810482cf00a4497831d0e1a1c2c37384ad02ce1afc4e941678dd224ac18e86e70b72248c2da892509c600a449785ab1076249c2ba886b113a194c384891b073e0e5448e891f02ce20e451f8a5d0f861c7c376863305520aac49886d912522d0c277874d080a2b2405141678ca61c2448d8395123e00a4497831d0dce16e42d5883b095a12dc3718167114a0ba449488ed0c021884490804308891c26374892b063a1b9c2dc89230b6a24942718029125e16ac41d870b056e1c241c7891d05461c7c41c86e31142274c14f8b9a8e3f29743f986ed0bd22fb44984709856e0c7437385b5124a16e449184e3005224bc2d5883b124e01c40bd8575123e273c1d486e3062620e441b8841147e1f0c3dc880709fa2e8c05e80bf198613bc5d38c088dd30c7437384b30e1a192432982550ca216e449185b5124a138c014892f0b5620ec2ba870912360e7c1ca891d17c6247c38f86e912611c7e1a08ced1096213c16b87f116060b42384c31d0dce12cc38686490ca616e449185b5124a138c014892f0b5620ec2ba8709139e0e3c48e82a30dd224c43768d41109e1fc45e546e980521ba2384c653005224bc371883914ba1bb449886e98db219ac4e546e7863a1c340bd8029125e301413f86e71256192c0b389290cd2274a373c6e7058f0b1c49846e78a6a24b418e817b180a0e8448e862b12360a8c13c82fd123e1c2c38686c10ca617bc676884f0dce1db218ec029125e0c74372c6d90cbb1854494462b874e0e94602456b925a14d6014861b125d0eb60d085e2863b00a449789d3126200a4497831d050e1a943848c0507320e8c0b683a7123e247448d89cf075a249c29d89d50a1a18842f184d512410eb6014892f0b86300c29a8a42863b24c4014892f0e1e1c8c392891f075a14d418e83a3074e247448d89cf0dc614ee6018838863b24c438787230e4a0eb418e8c048a6b249c014892f0a1a14b441d852b0a0a23b42818921019610ac60243ad923e0db4014892f074a0e8448d891d139e0a8c60187a510720b0437180b30a1a141441d431d8e1e1c9448f872312620db4014892f00e20c7448d83a9075a043402784b1083a249c014892f0856109c41d89230c2a188c4ea8929120a20e441b8a3f0f72136c5a184fb07fe15dc492855f023a049433c806b038e181a1d6c029125e1c3c392891b139e247c39189270c42188c4908905099614845e98839106e21044218a3f0f461dfc3a883ad0a06142c29b80b3062223b4162818d01de07641e2803f0516083a1d6c9270052248c5a183ff088611140218542863b1c3c392891f0e46249c014892f073e2474310862312422414265852114ca213c3f487f114e21b8c57782d711da010c18e8449088a14dc1ff8ae312450c76014892f124e148420e842b0962248c26d8c4709f613fc04e857701662da449281a70296155a187c5510a960584633430d8d4a1c3a17ec399072e3012163c6d904e324a40b3c0290c2a24ba09bc5a50b523012068c0d100cd02160bb809a80531b5c369893102ce24ac09b8d45125a2a8c49988cd10d61b54494889d0052248c04285810a1e20bc0eb8a8315ba303434e8271100632dc5f987490fc6010433189df188509c636b80291246059c49581371a8a24b45518933010a1b4c49886d5125221ac46681d715ba1a1c541836d0a1e160426d85e7113a28fc52e87f315c62b7c37686f1080a)))) (q (q (ReplayFast.packedGroup 6 0xe9c6534bc387120cca5d8c2790d891fee00680110ff52e9e069850a97470e4c03282ef072230441684b8d897e1b1a5c5c4690d1d20b6008800d001e20b25b7c35d03492d161a08c070e961ef2596c2f1169d2c7639c870e8bb3040c07f813f034e17643874b0d8d460a543614a819502172a34bc6990d2d2bde17b8a8687772cd438886a518210ede28c858107761bc41db8c5f106e210451a880715ee2a0a1dbc581076e0ef45868a8287771604427884910a629c451a880718be2a0c1dd85c886b70d741ad80569623156c2ab811d08c2015a581cb0311e60b744774b0385d20b8c49b45e58bca307c2ed422f845e003a578c61b130d2ba63568716869f0d441a7805695a7113c3b34847873e342c38b82d505f6211a564c5e915a6195c5824ac78496339a121c249048517ae30a86231221013e02785ea800f013c0034aa3809e2ec2339c04f0ce522060278880912b013c44a487f809e21fa007c04f001d0036027800c8023013c0084679809e19e2549c04f17150d7e027835e8acf013c2b34045809e0112017c04f005d28860278a2080af013c02b4a8f84961eda52ac029125e294636e89ac9487136c6278c5e89bf137c27080329453013c19883330456047402b4a1f85f62bc250cc2fb175527f63918b8493f7013c0088bfc93bf013c2da85b71659273e3888ceb05a9263e02789fa919305441b348ab991633b2444c53b13a921e6281850b0a6e035a35ac6b30d6920ee027801117fd20d64e987bb8dba272a3ccc4b50e83157c51985570e6305140b3472f8c362502390c09501ad1bf61d0833105021c5a37bc17b1719145e28b8acc8dd326b44b1899113622d1447d468f8c9e192414082348d17013c007800d002201ca33fc36f05ba2862203c27f04690c7625883fb08d50c6600b8465046d08a606982d4837b071c444416782e234ea058c029125e0db40b38933037a20dc51a80b1063a1b644948407096612c411489230a060c644958467124a1c142bd868a845302c420381bd106e28d40b3893306da221449284670451101e20381bd106e28d40b3893306da1c0c34386490451101e18e86d9125206f441b8a35005224bc0b3893306da101c33f8925110a1c1449185750af6140c345c9270a5e0f3a33fc31d0dfa06f441b8a3502ce24cc1b6868b0aad101e18e86fd0db224a405881bd106e28d40b3893306da00a449784b70aae2494442892308560f3e3168920863b24c40de883914ba2c740148167126606f441b8a3506da24c438285750e061a1c05884951072297451f88cd10d6227418c892b0c92119c2588925110a15ec2c88923124e140c286852f0a66248436f88ed09ba1bb4378867f189217e4050840704962784026868f19890c660b38933037a20dc51a836d194902c6374865301621cc209bc655125502c60b38933026e06f441b8a3506da1c142bd89250aea0f3c49180b102ee05cc37b850a826f00a418e86df063204da18ec0b1063a2482386c17b0e1904de0b38933037a20dc51a836d0e0a15d409b8925124e02c4398817702e61c842ad850b0e5e248a398c16712660db40de8837146a1c0c3438c0504fe1cc2390c1730def0fcc2af4137924e00a449780b1124214940de8837146a20e452e8a3f02ce24cc1b688cd10d6227444284dd14da1c0c38289230b221bdc09b853311da1ba418e89310dbe312437884070cfe17e4050824b13c20134390431d80520c7449746e9805224bc0de80b1124220e452e86ed0dd11bde0b38933005224bc0de8837146a0db4382859114da02c449085251072297451f88cd10d6227413189e10cfe1ba6498831d8db20c7233fc4dd18921bc420386ed049604ec3ad431d8c5a24a2058c0b1063a248c33f83cf124e06f441b8a3502ce24cc1b68885124a00a4497872f0dd205cc602827f0e8224a436f87990dee1a2c2ed84d50c4e24b23ccc1bd106e28d40b3893306da1cc23a0c1bd106e28d40b3893306da0c64398c64b04511ba6374855a8e5f013c014892f0a2606f441b8a3502ce24cc1b68885124a20e452e8a3f119a21ac44e85650ac61584571805712621b7c11d87030dda17e453687050de211f42ca8c3f0eb201343b2872190461a3c34c86668dd306f441b8a3502ce24cc1b6868b8aea1c12058c0b10cff06f441b8a3502ce33dc49940b1805219fc36f831902ce24cc0de8837146a0db43828575063a248c1e789270a7a02c4114cca5125502c602783cf124e06f441b8a3502ce24cc1b68885124a192c324827f08d21184602817702e6156c2b280b100ae026c11487ba8cff0c7449183cf124e06f441b8a3502ce24cc1b68885124a158c33f8ca51256192c13f8c050dd21c3233fc04f037a20dc51a816712660db418e8923110a24941e789270ac61bdc390892b0e061c143458575125a156c26a867f027e1782390c66b125a06f441b8a3502ce24cc1b688c88e13047419b43cf837a20dc51a8167152a24ca18ec709079e14dc47687090a5e06f441b8a3502ce24cc1b68c0502f605dc285856908762c440b38933037a20dc51a836d194a24ac014892f063a249c39086d90632181c3258caf0c360e3449687370d7d1c860b38933037a20dc51a836d194a24ac4218751005224a436f8613125a19ac35f86c30e560a2c5ef891e8e130f3c602817b0e110f3e0de8837146a) (q (ReplayFast.packedGroup 6 0x136c151876a9ce712442ab4e718d4e0e5c38a4e6f874637cc0334e6d8906157a701c4671cce380c4f84e6b8cd63552734c7191ca1399e5498c8e9ccb2cf44a14317868229743d78ced0646194c18b4e63874a27ea730c2a30fe5397e546898a87770e7c1dd89ce9cbb003c00884d89cb70e943884e59874e348a72bc19f0bc1395618483e49ca70e8444a80689c4b00340088e249ca31a7c3874e25905220924bdce2512f5393e2d8870e9c9b0e642db87149c97262c4af8a65129920a60398a651051392606380389c8f2584532894e8eaf1d5c3e54e45924e14b4476445d88b211742184e438a7a0c14054819d172939060e580569c7f14a447d4bed83d22fb2479c8f111e629944804e3d9b6e0cca71dc4e10145322e5de8c8b0e75388e3368e229c2f1d643ad87650fbe061470b47098e12047413fc27f0665088e1118330901300444044e39802602aa659c18d014501ee17a8adb109a32ca03bc07b00ee173a71bc91d0f56247a70cce331c3138d614f83010e660d6c1ef42618cde0982719c66506861bba718c06b08d938be6478e2d9c5a003a5c5c017171538b6351822e9c571ccc5254e29861206841f34e2788d20952712c94b14ca2572711c46119a938862308e1f829e015a042cdf3010a003270ec11d0abd34ce699805684c30d5414d822b039609822e5c7df0b9522461bc88908b97278402081850b9537d62348df49c37263c514407980ee01e41e2483b801a20ea70ccbeb166d36e63ee804091b736e429088da82c71a8c14b838b02c60f8a61bc7dd186d385e02085ce9c2b0bbc2158429174621346ce4e138b0a161c4f08cfb0eb5384611580569c1f20e452e8cfa9c1b159c58841d384a2074a448ccfb11212f1661f86f087e32f141f8842508aa1f543e64e0b8e66068455e416982d204fc03f4e0989aa14bc2ed426984d21902703c429007938165d182ce9b1b157c0a286729227031401c42e19b1a0b8448a86551225380e0a2855e85d70bac4764e018b2a1c1a6ffc34f178537566ea89c09bfb11b466e4dfb87fa01a26fcc5b5061937de55387029bd304946f48a149beb10a41fe4df3824a285412983330abe361c0a884830ae5001e1298007066527ee00689fa9b0f15846c34df18a660eb26f6cd551bd9096e12d81d09bdf0fcc2854ded8d462ca26f5c38b11e934f602a8d3c9ba314846e84de98abe120c4c78de786660cdc13f82369bcb0044091855e9baf375c0f8486f90de256a6f1c9c112ae2a944b44de18bae0f8a4edc69f13b5377e01e80390a110cd61a783349baf09f46eb4ddd8b5e16cc0084ddb866209d41ef48f5852e0f8a28ac5110a2a23d26ecc29f05ea0f726cccd9912a1375e13b82609bab250c1bb89689ba7258c54f893c9ba314944b84acd89b62b326e7c2dd05c224225b5c4db16d5366e35387251b352c1632a8b0516ed28b63998a2c9b9b08cc19c4dcb92c6195c4b2486580e2219245dc8bb14c9372651f8ae29ab335645324aa594ca2a945874b3d83be2cf26e3c6f11b8b35f448e4dc3819230426e0c0bb049936fe03881f09b7b018c60882d297b7026401c4137826e24b24adcbdb12b534ee69d89c09b1325a432a8cec92db25b45878d89129d32ce01c803b19651a3634680189aff35fc4c4851511fd36ee34f871483df07bc16a4db9934e236a6dbc3df07c60c245ab4db592ce0dbc4a04db38546250a6d8c0bd1851025604a80389b5f25444f5893c986700340078c329b5b0034007861509b136ae09080669b5318544d74d6b83da0b3416a82fb1ad5369e38b8da30aad369649e86131281368e25a8b2a9b4325241bb8934845f08bc3254bcf822e04845e7805692db25b44af8add12c12f3e5e780669b3f262c566897a9b3b0b3c166803903de3042291c9a30a4623fa6cdc2970d8936661b789629b2f35ec3788a8d167d365613f827904c1364e115864e9b2316c46c78a210e1d363e2d885029b1b24fc32a89409b17005c6bb887d02f600426c4cadd129935de00a84691aed361e2b280569b0b24b4584892a9b07246c65d89ea9af301bc6bc4d81850e1c3a6bfc5290a2623da6bec341123d35ee4a88a6512c52ec61438bb09af301c41d94d778abe05140b981269aeb24f417188fa9ae70a1c3244d718c3626f245fc5ef117e32926b7c071075135b660880d3085a00f26b5c09901b1359600680189a9f025c6a74d5d938a26fc4c484db1635356e4dd861d12f1355e1d083a3001d3556143827f0c95354e39986c49aa30e9c1d2800e9a9f05040934d4b89b6261a58ec395163935164e1898b0b02269260dcc1b13052d962f38b64963726ec58d89b49a7726242c089a2939327244d64c1b8b0226725e0cc1b0ed60e0c5e04ad195a2028a619cc3309b134e602b846110fd34d6325866d152634ce4c787089a3705dc0b88338875b1ccc1d64d19839e0c0415a47fb801e1fea605c733181533de1c883e499cf2b8c27684dd12fd3316207844508fe0ff2658c06d00de1ab255ec4d51579329e27185770a3213ea645c2ab0ed531a60e582b493cb042c4f24c678e4a1c42627c3a70b5a1c5a3b7c76f0649307e06685330a122e1438783a7144130363c0811097ff1a9c6584bfd83da0b525fcc3a5074e00425f6c293040d2e9e5d385bb17d92fce0f58bca97db2e9c2dc800c97d314a429288f49797) (ReplayFast.packedGroup 6 0xf2c46e4f1f8c2a3c7631089729bf7185c4bc4d578c2e26b22aac055173e16d42db8d57074209fc0928333066215546fd82369e370a6c108825d0d85355e007822d1aae0cc278cc62112ed3c5e58186e29e2b18c44b94f138c5226b2788c70f072e1ce2589c19516253c3e04186c288db26d44d68657137d059e398846d1a8e014c0b34f0d94fa0b526dec3a50e2d2d3e2da85b70e162d3c6de4f0b8b6a16dc0084f09801a00440124d1d9ade0ea40328d1c9e0f11a469f4dfd82460e8c7834ba1973e2e846fe45678ace2e82783c06d1da93c164c38d4b09f53b5676a83388393072469945158a2a2b8a736c22b0cde192a583c125160e28525cfc053173d2c1e7368b069e0700440078ef29e03260c4d88c1b10893bfe20d84429dbb17bc31f4c7d89b631f2340c6811db90a2610982889dfb29f419c4efb8446015a6f6c6691bd93be611586730c9d3bde6c38b109bcb238c0918df31b9a019a471c06d00de379245cc38f0e25221e57f87008ecf221c45c88e30ecd3bd644188b511be1d9a779c03d0072142a778c2951ddf07b41074eed90b6377652e8dc684ff09fc19b4c7788d237743518c769beb34c42828df51c913bae06a8c109dd31f8c0204ee79256195c4944ee584fa0a0c19840ad8892111c24380ac9a8f157c6a3855a9dc70e6c5a74ee18b9a29fc5af4edf9832157a76ec25f06d52ac60668ab0974b00e401d82d083a72e940e94307860e2d7a737cec91cde20b2638c7e90eda13b415382a518e13b663068adc9c470a9c3a14d3584663b6469a86a1001e048c19b8e23131d3b6e0d186c29537136c54d4ed98d4608c469a4ec99ca6003c6ab8ec89daf283402b468180a601443404de7931e015c08e8de69647018c6088b2311a13b5612982368eaf00743ab840c9da716dc768c3a30e253b3e0c485c89d9b0e8c7644ecb9d2e3b2472e8e539ca604944ff4ec9824637347374e978742355c1d180111d2d39be03685b71bca39ba763c3a107462f1a6f2c4691bc9394e35582311ca611a432846858b6a325c23386a913de157c69e8685065e1932762c4c510d1399e382870106da1a1c44a4e1d88ce38747334e1988d208cc0334db1817e36c25e6c029179a27044ab892f1a761b744e289ad1c321b6c4df4e199312136c54e89a31182239c447861303ae1c043828e190fde3b0e30684fa9c3328fc52e88b71c31230e15188c2979b2f34014892f0dba398c4e54ebb8c32245a731c7251d8637e44ef8e631d753b0e39287131bf2398a5e6cbcd0bce29525e6c02912ae27145e64c438422083413b81f2979b25a44c484db134624bc460888f0db629544df8ec114ca15fc42788530fd22f244038b43116e2b7c15582a90812101439f87450fbe1ddc30980410b9e06340c580a2810f143c2f985f10bce1b2c1a086f1109e214c3f487f1100e2d0c5338adf0a2212745e685c7010e310c0024ec18a1e136c532884f10a61fa43f8876d100e299c5a18adf093a139415582a91986172439d818d0ee2028a5fdc18d17f53afe3558725052e19a43604e6b9cd62ffa74ec76b1d393af60068011001e1b5426c4d29872e34a275dc6a70e211fd60068011001e1fd275cc6691aa93ade14c81cd1a2d3ad640f87629c0714f40cb85de972f14f426a8b968cfb134433e4cdb832a0f92330c6b11d5d128626e84a08cbf198432f49a789ba15421abc35719b5043e4d3810e8943007c25044c1934e13026d6c0111b590216092808492db1bfc4b64a9d88462a725d1c2ef1745376e1c58dda9ad701b46b54c33802230ca566c5b51c051d062d8874085db170c17645118a222b32729c6ab1ca51efe2d687be9ce30e845ff4d779aee33a260fc5a7183d21be189886e997f1c947384c458b42311218cc0710631317623a8c5c87f30fe465f404f84be013a68bc3091a2d3ace2c18eb1830a1722757c6d913953ab630d89549d5718544b14ea98c2a26c2753c58116bd3a9650e862b00153a8e30a86d913053a8630a86d91351323e3348c8e986330c46e345d9888a107425884ff016603fc2ec81a7029615626e1c717059e1a9c3528dc29cff39fc4b44ad785460b6c56b4e9f883a12fc221414189b6050274ec8490de13a1642a87511a6d2cf626d892291df0a8c6118b3c8adf0a8c49b8c0711dd120e00680111a7e3a140298483024e156a0a0c2a30fe61e942b740ab8fc2010204bc097028202aa74dc5e708121d3a74cc49109121b223a7c74f09d93a5e00684d88d0b12443424daf9b5e26c274ac00f1ac93a4e2b085569cbb003472e4e91854624da6cec1b500752e8e5d18d9c9d1f141428183f30e613a3649e82a312a125f64ba869112f93a2e5a089b09d13158422c85569a4f1c3c69387129d0f28744fd4e4d99623932693c7991a4d1cc62ab87310abd313e6278db30ed9398e1cb839913f51dbe151834119da0dbc3b74c4f963a313c731871697932f244c44e85896a11b2741cc450ac61c6c2ab84b51a4e1c4a740c96505ba24fa73fca4312bd35be0378d6e9cfb0ba44764e7b85e603626c6c7271581252e310894a8f7f1c9c669479989721e6204cc0990f7e157c241855a971734f42348ce91b1a2e2a434c5ef10d109562338254963b2c7438b4e598e260a1c72c467f854619fa73cc16d02ee041273bcd4b1cc22502506c461141939d64ac898b128a))) (q (q (ReplayFast.packedGroup 6 0x122c36086c7029212fc16b8f4b1082201c2e348f18dba274a46dc4db107220dc4208a71147e1ee44038b4915be21145f0849d0b8e172424c8a908da302e472985b1179a021c30d861513423afc4ce455589b620e441b87f30f7217cc4228db117c1097e38e8d28810f16c44e280b91ca6098c2ba8bcd04be1b44043855511b6247a2aac96b12c2229c4af8839106e21045388cdd147e1ee44038b490846155456f40878b62271412f85750172394c5e686d10c160e9404389230c462cb448640878b62271412f85750172394c5e686d10c160adc4838ba10c42188c0438f331241021e577890f1202021c4784ba18b6202e47298bcd04be241c41c8a5d0c2a29945a7c9af12131b7449849078c2a254436e891c8c17182c33fc95f1c9631b449c460b89b619fc4a489370546247c46d883919ba182c3f948db8c2a1b8c3118f3305ae241a33fc6b104c624244f980350846108433f86e30c46182c4e888f11e6519fe41c8837108228fc52e87a3100e299c46d867e93e7337442286e315de1fbc310862305ba29744bd8a65120124264a788a311a624d44ea88391082337451f88070846107c5a18eb30b8e1d2479d8ee88da31ce4697861b11ca22f444589a1130e259c4aa89411b6a26f404382dd05461b4233fc67f108f29944a2425f817239ac75741e985ba226a05cc029017216c42ba854904be2f340f48e63098b26d44df8989138a26ec6ae86551612187442788510fe2207c42288690c26108c262425f8b62271405c83970aea097c4c0884717fe1a9c39282971316122c36086c70ca6052425f82d712121b8a423c5b115e2097e05c8397108e1a9c633414987be0f941a7835b04be05241b449099072210452e88070dde173419d8bac908f16c44e280b9076a098c2ba8f19086a3abc30d88e5117a26844de89cb0c46245442387ef100620e45f088450b92171c62f842302ae03943a485390fc601240204847947e297456f86f1013a0cec68c89d28aab2f8454885c8885f39dc4aa41e98e3a0e5c1a9833105021c4205cc0291eb216c42ba89c5085e07a45e680b91302257c2aa8e4b0e9a213c47b8a710dc6275417389391e8e24322aac6db124502e62d881e9179a10bc7ac89c50aea155442380b918be0b5c30a8623120e2bbc16e88f1121e24042f7808712a5241e4b18909052a073c1088209008607b478b48f198be2bbc16e890f12023b0448388f11e8e24d248cca5d0dba365a480c91912023d1c4a2490f921e23e47a3893a817320e441b884114e233743dc880717c2236c05c899f12ca254c4db8971810e3b0205cc423147e299c01a8a5d09b6098c2f787f312e202e45a185c90de23cec4f98b4915be2a460ab80df0a7127ce6618eb30eca0d1c3ac40b9811e02cc13189591cea0aa41d28c29059e02e4179890092e3391c4d248478aaa16c40f48bcd1eb2271435387091e92317c16b89d1169e396a384c83914ba1bd66e389308aab16c40f48bcd1eb2271435387190db6396c4e886e30aea3d642d889c503d22f3438c86db0b6e16d441c88371082201c46d891f0f722114210842317c202cc26d849d147e299c3d1891d0cfe246c1d289ce83d310bc21a85b11eb2271435882630aea39c40f488c111ce26d44d1898912d226fc26d892f0dba26b4546884f10a61fa43f88807116e21142e38eb308462d720f4c5b103d2130649186dd077718544c141e99eb239c41d0842f0b62271435385b70aea0eec54886dd0982317c16b85eb052a211c78b80db00863454794821104fa07a46f3833100a60ac437a44c184c620e441b88410f72201c4228da90846297451f861512c6267467d8b430de23acc79d83471de90eee7ac85b1138a16dc2da84c11e92317c16b89d1169e0eea260c5751eb21ac42d889c509b610bc21a8263107220dc4208a3f0f72201c4228be1093a236c4938b430b8e172479d84990082055c4f9442f885e1b6c2d889c504c615d42aa888f1182268c4c4896912f226fc28887ef0fe2297440286f11d660d1c26045559e6610be2d8842f021a2f32217c92f1eb216c42da855517423d642d889c50d4e10bc7a48c5f108e2742217cf591ce215d42d889c5107220dc3dc842f12e11556310896e885f297451f83a10b6216d4217857509b6367c5a186f107fe155419d8708908f07b44234cdd907220dc52e87b9108a392a548c6a707420494548833304ea263c26886c3009e121466e4e5f94be397a5d0c015074204945ff8ba104fd280650088fe9eb300a44e586dd1eaf274c497428985160a224bbc9770c5a26aa4b8c9710a2226027a5cf4b0dc53d5630a89509ea71af413a864a9ea3132c3614f4f9e7e157a7a6c3a30e2d3d2e30a89c89e93229437141ef874a07ba459c5eb11653d1e17d80431de13d1603784671a7d3c4678887169e8727444974bfd874a2ff238fc71f11d93d060068c549e7f12c41fd8d46973b0c245ce4f3d8caa214440f88689e7711e42e345e9936e17a44d74efb808a1112384c7091df53ce61cb86ab0e293cde76689fa979f33a42ab855b08c2045c5498bce9e6b33a42ad841902e228ca799c6dd1e3d3cc617982ce9e5f186c4d94f2d996205cc38b46258c4a245a693c7391a4d2e4e14c8b929e572d6435987129e530a6c0e582109e4f12fc5724f258e620b3a791c7250e253c6630d8f189e43) (ReplayFast.packedGroup 6 0x317c41c883f106e28fc52e88170f461ee453380311b52188430a89a9133a237c378840319f61bb41a3866094231a9438b471d8246001a2c1c8e5117a222c4d0898712ce26cc4a089bd0bde276416e825f148620e441f88370afe160c15382a5147e297440b87a30de233ec376834717ca198632c875d03ca0dcc34a86aa8c6f297451f84db116e19d420287470eba1ddc36682c1142202f4051426590861d4441c881b190e1904051826517bd099e16e863704ce0a9c65983c48b9b021c00c86610e3a1b642e689cb0e1e1c4c1cc8a1d0905173638e88b88a2320dc3dc85830b9a144402046618cc228ec00c8cdd143a3aba66ec019010e234c36d8ea491a7234c5744cb599220e7c64fc00b0d59094612882369477021c00c8a3b179a19844dd8c998e323b4c7434c678db624ba58bc6ad1e9a27ea51dcea11d4628ec58b4ba193a22e8258bcb170bde1b6c5d0cd491485253e4a78961164b17bc15182dd14852c5e36d89d09477006430a8eaf0db2002c50e8e968d57184415f84210d99108e21186aa8c1717bc30546378c6e290a469c3a71aa22fe46b245cd9082201c41b87b90b062f840ab85cc806b03247984031806a00c464c88ac90e31d9439d80bd19691aae2bf88448c1726044a7893b09b639822dacd9912790cf65928f1312f10c464bc84091359021e014808681f325ac49b82a31a86257a043c06d00e2006419e8087131216d44df80f9072e398c389871713761aac6758281136a356c584865510a2207c434844d06223c841148d3e8623398c4dd83970e2e1aac4da86551612214440f8869089a09ec038806d19d6187c48b81bd0e821cc4282843f125e2c5c4e541bd80da076c0388b0700d206f44e540f98b6a006418883a5010e25a42da89a3137e006419e83110742255c53288550ea221243d6884f0f4e0d041438f1113121c3c1b6806d12860a8c1928d37021223fc2ad80f91aee3ae42198e65135a245c30b89790a6e010c6fa844b0d7638ba07cc55f0742255c4b4806d1e7e28cc2818e6501f203ec68e891686231c4c38b86a70e71076e00a860a810f0cf400c8ba10b6a021c3558dbd062232fc33f8b591d72076c2b4c52113cd076e04383110d560cf45d085b5003236f465f867f16b23ae45d688430ea220dc3d1883914ba00645d085b5010e1aac6de8311197e0cf433f8b5906da09e403680711eaa36a437686531c5e35cc3618c6703b615a405980c71606391c532856f058224da33fc9c50cfd0c4600c80870d5616d478840878b6a2e8419e80710032327c62b8cdd0d4e32fc6de8d0f13e633745d080190d4e0cf42da8c9f16b209e465f807118ae36f41b6826310e220e452e82831a1e20dc3d18a3b00da01c44a2896b17660a8c16e82c1016628cc2828087083210fc29b820f0416073c18848719082201c41b87a31072206c52e894f10e2228c469895912a6252449a8cfb0dda17bc16e8c870ca6196432d86c30e8e1d843ac84bf0ef61e6c2e785c7030a06343b280c30d26127c13482c49a1f00640388c57175a20e452e8d971b5133765d085b500320cf464f8f1104f601c40368ceb1a4e186c51ec9cb125a28f448ac6231229327e4e28af10d4e32fc6de867e98cf01b47838068810f00540434c578a1a37446c785050852059a592c6271e29243e59289ca8c1710a443c433d84c600642a484f70b6a0cf45e68e530742243c26245b1937e26d42f784db11ce230444789ad08da2a346a1884f054e0a943f88c7112021da46148d12898b26fc4da89a311ce230427b89bb098a357458486550afe160c4288749103e1f6c62e8868867b13dc2da89c500322e84305833d0d4e32fc6de85b113e620e452e8a3b8dba371a4f9c6e3118b1b744e8489394ba29944b28d0f126d16c626d84f704c623ac44988c5134a25644a2896b05460b741b78c5f107220dc4218a3f0f461ee43a88ad716720b044808c4103c602f461489f30afe16c211ecc0104790cf600c85b518ae00642da8ba10c1613dc4e2806d00e23c44675827b0c36255419e86e30c460b5c4968a3b1229315e3558f108c1700645d084f70b6a27144e586a7197e36f43058da90c2a25444ce893d12c60d0416e836f199917a62f48bad8c2a1b8c49e8ba385ba258a5d0c0190742243c41a440393aa2104403883914ba28fc16e825f148615fc2c182a7054a278439f86f119f6100c1a38e16964b1b7449649df8cb22a3a487c6a70e2d24062c18c568bd320e441b8a5d1b2e17a473a45b580320c84757433d936617bc0368071107239dc4968dbd074a33ac04cc33d01320b5219ec2cd1cf60b52190c6a7143508f619e83bf047a0c822d8c75f0eee028c3f3408787f634fa00cc0290b6e16d40438f0b001a20242d8882d0aea277c4808d2300322344591868b12e22f1c5d18c048033003c0068063121e2f1c30d80190c2a3974311883b180a0a7c51e4a918dba30124dcc2a51e760012487c50f001e003401e802513aa20e441b8841147e1ee44038b430a22171c1ff8c9f0fe92406043890113bd1fae60287eb107524062da85b70da31b646d6425f8a1e136c16e874d13aa1f9c41c8837108229c451f8a5d0f72201c5a48b430de2139c2e380a308f20d1c4dc40878052021a05cc0311649021e05c8e530b622f34043825f072e271435585750da220d439282971d7e)) (q (ReplayFast.packedGroup 6 0x20e4420803f14ba1dfc47980ef0b9a1b7437a45cd9d56365c0c689a482cf00640038087080e166c12a871316b21ab4392826518ae1acc2e685d90852059c6a38505024210ec29b803d0c0e3c5c36e81c7107237745d945d98b9a1b744e886e310722974310897a8b9b3aac30a89af127a31b46bd433d867a25da2cdc17702e63d3c5194407801a3c0a132c007010e00645838f03024637f400b8d4684ab001c0438019193e2d62003c265000e2f32018c4670d523d142af811b10fd001e00c800704ca00c43548c9708ce01bc12a8651080e004c69f425f8e4a272a018c25f0062166c36e82fc8b37001c018825f0032108e21188f084bf001c018825f003213e42c1c6dd016100c600380190062160c1ca84c48b07006404380070062097c27c83a71b5913e638b8c7b0e2500c612f8265010e152401884f9073236b227cc549000e099412f8031003213164e584238e4a36ea018c9c50cfe279c7558f55006208f616e86608063136c3718839106e210c51f8a5d0f5e1e8c3dc875114ce211c018842312020a8c1b78b3900f2310416081e503c6278405e8783047a2f920f4c839106e29743d181e9108d0c5e4d2893b13aa0a8c18b883884cb001c043801904ca01742628f3680bb01744fd83a318a63d32132c007010e006412f84c104ca39bc262c6a908ce27bc2af8d3d023a3b5a260c2b7073e325c6f28b2284cb097c003801904ca1aa45668b2684cb09941d1825f010e001c4e288d110120e8c691838f1d8e275441c8a3f16860b741b688430ea2310441b87a309b61f9c006800f002200dc016801b180a18dc36e8eca880728342b9426584be00646f980071bca021c64b87170022003c34f8c5480bb1aa402e870e84bf1b6400c8007018739a44e5405d88ce27bc70686fb04561932003c0c3000e17342a48e63137e26d44c489bb1aba1314584805d10a2207c30985828187001c2e689c5010e0064061839515821c5c39286ad096a097c4e582650dc60b5c792426580322b04392883914ba099436e8d8484cb006456087251ae1030e00385cd138a021c061898515e2248c36e826485c3188c48642659306397c20140c384be173400389c5010e152406184db0afe0b8413284c10dc6188427c86dd05c60b5c450892111da0a7c288cd151a2e06d40f944c18d620ed441c8837108228fc52e881b0c161ee44038a67168601dc0188c470dda1bc432c865b02761d6c02687df0fb617bc211851118ba2784547821b0d2a1902170cb65080620e43f982e1127e0a8c4a944038e4a1b8c16b85eb053e185478f893d15860b8c72e88fb0732336a170ca5d0fe62a3474640c3938a3ab426d8d710c3625044e588e5134226cc45e888b0bde0a8c49680c31a821d3c329840305c1097e00c8007071e186c791890e81870a8c3718a43107220dc2fa85f714ba1e8c3dc86f10dda2fac48083430cb21d743ac874310e202f460a40078b9a00640618bcd04be250c648839f0e261ce4352800684bf271406185cd1346262412f87ef0846152449786dd0981160e30e86551d8913064da85ef137e136c460888f135a16c45468695109e21443f48c71103e2b8c3eb8c5d1449001e0438019000e27ea12fc9bf136a29745468a54818713042c1825f0032030c4e280870b361b8c16b862b0e3a18542ec8aef0dba258a2ecc6dd00de136c00c89cb1b2e17ac78f88fb12321a9442784cb00861fbc3f485d88e3b186c310891f1e9201bc37182d709b6006457788ed125a247449080430d4a35f426586f1109e1fa43f885d9988e2b8c04e83ff0bb118ae4e2871d0dba18aa3bcc3a717f200345d2462b8dc6186c469891f0c560b5c5778dc311d91c7632e8eab0c2a2bbc72e88fb0bd30e9c01a459b8b06097c2e6883912321c222c1c5cd0aff18545a7425f81860adc2e68087003232441cf87130e721a9438e8b2281f30bc42f540c38b9a27142a480c30cfe099c26d80f912ca24fc4a98893156d03e633f89c509b617a413385ef04be24dc4a480f90546194c73f874f1862373c201c3ff039e181a12fc4f909b6253c4ea825f1072224c451426792b226dc4b58b251289030e4e285cd0c36160c04386ff0a92099c43d88d7115a26044c5893912be26144ea82dd0bde20e441b88411086297464387a3100e1d443788cfb0dda0cec1a386530cb21d7402687590ef21ffc201882d092a1a942bf87650b360dcc0f2874d01860b122bfc185159e328c2e744038246282a133c9c50b9a186c201826709f31b7448d4267938a173430d84030626099c4b58965118a235443a8c5f107228fc52e86f10dda30fc4ef42678806160c2a482dd18be20dc3dc803109f223ac12f82658dba24aa12fc2dd18be2104403807709b61f9c41b87b9120220e451f8b4314ce210c3a88a5d0de233ec37683470cb2097c3ae804d0eb615fc3ba87db13c231741b982670bde0992475c6dd124d13e616e8c5f106e1ee401885f9003223ac4d289b714761884508836d0bde0b7462f8839147e299c4208807106e1e8c41f881709b61f9c5718ad103ca1a5430882c5057e108427c80bd13712b4616e8c5f107228fc4218751188220dc3dc84db1202108c4f0877318be20e451f8a67106e1ee426d8a43190e0a946148ad09477021c00c8d23000f048c1d1800688073aac20186618c2a24f2201cb6505ba) (ReplayFast.packedGroup 6 0x45e444896481e7276441c85ef0c3610ba06bc0070e462bc400387230e4e272c36e80870a262744061c1371909021e003871b0e4635c202ec1951ca900c62db8b3080571a9c72d40078052001a00cc78f09fd001e01880f3000e0064061802b010e00c402e811713f6035c51981770521045e35481d281af00ac01880c3000e021c00c89fb01ae03541d384f9151624ba06bc087006227ec01589a3018626fc02e8957000e00644a180d71396398c34f8bcf12d213e46c58a650832215412a87511a6e23fa079c6dd125d00ae01889a3018626fc02e8957000e021c00c89b501e61e645ac836d005628cc3a0844d08c6045c4dd8e6312d207a45328341174e033416482cb10aa1ff447f892f0ea2063460383c305ca0a2c48b81c50411045e79e8b088057001c00c805d01e61e645ac80310186021c21584b11ab625e42af8e630c2e30b401589ac81e700c44da80c31346001c043801913f6166c5ac868701e6250c17680d51466141435686b11cc63cac4b48117135a17d469e860b085210ec6a386070242176208bc0c30062268c4df805d12ae2994429880710a2207c1a0815511ce230400380190c2e2b2451289790436113412a85570abe23fc69e8117031a015c2e78471092e2d72079c0070032021c01889fb0b362d644d180c3137e01744ab80f31466032c47f86ad1cc625a47428a6481e700c402e89570546001c00c808713f6166c5ac80c3137e1ab4731896914ca0d041b788490f5a0c940848f4e818700c4633405d8062021c00c80c3073e3244389868700ba26fc26089b501e61a944dd8739161219542f78851103e18fc10988dd069a24ba079c019010e030c018805d0982099202ec39f0e26324402e8cb5096a1be42ab40c38186035e2fc803114a9030e0618031000e021c06b8f370d52119c5318c970d0a289c08e8125065e03cc3fe40d7806226b40618007003226d406b8e6304ca01bc093861712f2076c43c801307b5049e4d6842b1bf5035e01880c3137e2a34428881f000e021c00c89bb164e18a43438979144a11342af8123024a27ec25c8878818700c400380870032326436c89ad1376030c519850301ae27ec31489790a6e059a06bc3a302460d6449740c39376017458b8629085625e2018c007010e0064061817d01ae1e645ac81c9163a00c4093802b14661d045d380cd0596116425484631c620c5c10081bb0472093c33d86c2840318140e38efa805700643cc8b59072a01bc043842b096210b42558d3f0aae157c3988d3d0056046c33c86c30c0e068c10081f705a1049e06b8019000e030c3cc8b5903920e540be8b1d006201bc0438d3104be28cc3a08ba7019a0b2422c84a9062e111402281270ab634f446485730d06053c1014127808a353c65e81271856080e3618203056a197212fc79916b20e54037842b09620c5c69f85570abe1cc40098d3d1192353c08d86df034e342417982b501fe07ec64641d394c627c47a2811b080507260e48019000e030c06b87990e1e07a439288f08393006400380c301ae1e64387825f03d1035e061801901ae3244352883481af05f4061801901ae07243548c8f164d072606b81c9000e030c037801902fa074c1c78df310f22d643528f1883a7001c00c80d702fa030c2c18b590e261a9439c41c982fa030c0038087003210ac25c84b1085a12ac5ac8b270aae157c1c78d3d005604741ed86790c0e1b0c0e381a281af05f4061800701ae1aa42338a63192e1a14513811d024a0cbc03580f3952627e206bc17d018601bc00380190846035c1c78b591be61a9443c833c81af001c00c84230a0628cc0be8d31018601bc04386df13d20f6c00980d710f203ec07981c908b2155c24484bd0d4a0cf20e4c98f056a074c0e444238186001c2158f1e87b7021c00c806b142a34f411b8de90ace33920bec6d902f907a63cc8d6f16b105f60618019143a272a0b3c879183228542af86f9096a393a061c007010e0064203816701863b340f483a701aa1c4c27c8a330a0a108c2b7831708760b3c16a82f507b607c40be81b5022e19cc3034423874e0a461488b5883d3001c00c8087080e059c0f484c50732108a2b7cecd019609545198f3517161062262c16703d200640438007080e030c76684f91aee05dc519850508321b7428682550e123c5a21fc5290a4223e20f4c00702ce0064043840703d20e6426243178a8e3a3a0f4c16703d20a4634f89ca83d3030c0038019010e101c0b38ecd1eaa001c00c8087080e059c06184f902ee14142868ecd1aee28cc20c825516063c5c4208a4d02e6156c41c8a5d11e6157c2308573029e210c3a88807025e0db421f831700ee0a440d5856f14ca2ecc0f481c5126115be52e88a712d6258c376856f0bce1fcc332866315a907a6421875103d2063463942919aee0a447794317862e2582061c6d90032030c0b34255819630f20b3c019010e001c203859b16b21c4c12a86ad0d66059c06a8a330a0a17342fa8d3d0c1610a421d8d470c0e04846ce82d48c17135c20c85470dba181c00b8a1903a117d606a8a330b362eec6d3862f0c0e0fec2eccd9d179517360038019010e101c0b380d514663c7c2148d47024200f45f985ea82cf001c00c8087080e166c5ac87130d5a1adc392826504aa315c0b38741149e140c6d180b30196151c5818f17088a))))) (q (q (q (ReplayFast.packedGroup 6 0x15c14c825e8583131c2224291932a2684004898684cf26bc100c615137d03ce2bb80f281ef1b7429f89cb01ee0c24021829f1a2a345c0da825f06b607140e7853f04ce00e420789cb00861344100844484cf073c29f8309008603144e584d1040207140e78445091e272c14f86c318ca083a132c29f1395097e11c820f07ba0b2c0f9423980e201b4149820f00ca0f72114c30900862e5422484470336121c101c35b18d2015a100c30900860804063842b0852032c01c8ab51821080618480430402083c68b81b502b20a3c06281ed1822109c0f4415983e601c4036815884031b5c14f87ba83d300e406d81c9838a07ac10641678916272a0b2c48f0d92272a0acc431002a036a090c943131216c44d140f38a2620e441b8841147e1ee44038b43194e171c1ff8caa813312bc25d85e2810f1414065840680f305640ab82c08063217416e8c58800f00a40188087000e168403c870f0d3e026206bc2db11fd021e0038723013200c603c80070b42035c695807901ae186c00385a10062394400385a11e721efc08b403180f2035c30d8031010e03ca018c0070b4234bc018870f0d3e045a043c0070b42021c0908e5112ce261c4aa89410a2614ec4ec40f3800e168403c80d701e6186c72889bc810f03cc00385a11ca2021a090c0070b422e140b3840702ee05cc53c8a330abe14bc1f940f3800e168473480f30e26048430d811682430484003413789922d8a08bc0111d2902fe60880630fd5021e7298ec91d9a00447a0407980f202fc08b89bb1bf2021a093ca231db9045e03c892f0c26294205fc079000e1c8c04cc7bb125d021e03c8099000e16844fd8087017e166c5c240bf80f202fc08b8e6312d1045e05f8079013227ec0438ed312ae00c44a182a31312136c4da882b0f4a001c2d08ad711fe065c55e89790c2e295205fc079013227ec0438ed312ae00c44a182a3026e262426d89b50bde1db442789bf137639346c44087813201e44fd80070b421c8c0438f2d024d021e03c89b5000e1c6c4df8723137619543938969013216844c484db010e255c676884f0d5a17bc6274087813201e44fd83a3000e1c8c2d08ae880f3035c03c8df9106901e606b8099000e168403c8b850b36101a03cc087017e035c04c8079130a05f44a98031022e05f43df8006822f24fc289811680f30264003807902ca02fc04c80d700f2001c2d081c90e1e1ab438981e90f7e1a2c031800f11a20a8c78485ef1486188c16b8a47107507a65e38949126e05b415185ef14862c0c55e862112b9072600385a11b1a00c45e34165905a1efc4af4079810e02fc06b8099000e168403c803109061c3a03cc0070b42059403c894d12720d041b78c0305ba1ef441c83c115de27540bf88f70a4a2af44b74079800e168438983b506da30b403c85ef1742185436e893c80f3144c26d82dd13aa20e441b8843147e29743dc87511572127403c81e9000e16846a383e90d9a20aa0b2c6ad0e1d02fe06b8099000e168476981bb017e2e1438784071442364425a8a330a663b7a05fc0bf01ae0264769817d1bf23cba05fc0bf01ae186c00385a102ca37e445c896682cb035c00385a1017e026476988b9178d02fe04c808701ae186c00385a103763b4c2e186ff0a92080424a8df9130e250428989d5107220fc41b88170f461ee452e88e5117a222c4c38d4b1282144c41585ef05ba07a4366842102ca2bac3ff80bf05761d2434a81c8840320b45918011001a003c2f784db0a260b7401b801b005a27545218839054e28fc52e8cfb03d21dd4366842115d602ec0518ade83d333ec37681d38cb2196c3ae41c98a26136c36686ab08420af457541bb873e1c4a0bec011001a003c3fb41659e0a2bac0b28598810f021c2bf81370132001c2d08e83186a1b4209bc0070b421c4c090c5630e1903ce00385a1188a0a1c3894099800e168404c817d02ce04dc09080f3136a26244a1895709b617bc49782a30ed621240dd89bb197e29944b441bb8caa187c5bb8ced122e0cec4b4829306020e5c1ef417d874a1c4a0b3cd81170903ce09b8121000e168404c816701e626cc4c286a7197e144c38a8e81167e09e40be40f3800e168404c81370242059c0798397197e1c5413d8285147903ce37580f30d4e1c5413c86c10d8e194c26a81bb037b1494289896e837706ec4af8939129a0b741a0884a837706f441c81bb14ba24dc6768934837b27cc78f41bb89b620e441582a3129505f664086c082cf026400385a1026e1bac09086b101e60e5c3894137800e168404c8121026e26fc0b38d710d4e32fc72782671315059e0388e591b7904de00385a106423a0a090c099000e16841d08712813301b400385a10e461c9c38d809901ae26d44df89bb12d2195409381090242255c676876f10a2250c40f83a51b7a0a141148869089a34fa090c00701ae1c8c4dd83a10242187c48b8b2d125d049e00385a10ab63d3c2e985028243035c0038723137602642d083a116b2187c48b861d037a25e206bc0070e4620d204cc0070e46035c7ab80070b4236f414283a500da01c404c40d7800e1c6c393872301ae26d44c48943137e26ec4b484db0bde19540908b1f12ad048606b89b5000e1c8c4dd86890e3626fc32a85ef0b422c2437e8851103e18f4497844d1d26263a079caf11ae21cbc28980f312a6) (q (ReplayFast.packedGroup 6 0x1b8c41c8837147e29743e187f30f4613b4712854d0a960fbc44d844d08ea06bc2f385ef13ca39740be823b0ce21a3a00ec025178e045c4fd82dd00c6011c3fd800711b213740fa803d0022003c006801b005a0c4c05f82a7054a1f9c3718839108228fc3e1877f09da2a442a6854b09b204cc1f684090d9a1d1439d87850eee1d5408880a3003a06040ae80ee817f00446028025178e045c4fd82dd008e1fec00388d9007a003c00686e310722a4426c80bf0db6209205fc4dd0bf501d605f882680c7003c008800d00c6011c3fd800711b2137408b89fb004a2f1c01e8011001e003401b801b005a01d441c8a3f14ba1f0c62484ed19f620a453286ed0de22c8c125847d0eb21d743c087d3061e0fb424f86cd08ae18e43f941cf808e1fec00388d9004a2f1c08b89fb007a0044007800d006e006c016836d05b6348c03a8839147e29743e184dd0de233ec41486ed09da0cec1a38b2308fa0ccc3ac837306ea04243b28c09093e269a031c2db1049011e0128bc70022003c0068c1100c60b240078011001a0a643468025178e0b6c69182cb10722974008800f001a011c5328072808f0b2c008800f001a301441b8a350e0a15d4173817d041a202413081cf110a3bdc02341cf8596073c41b42e7859620dc51a8ca5004a2f1c008800f001a304403182c885b71b6c60242cb822e27ec01e8074841b045c4fd803d00ea20dc51a8025178e0834008800f001a30440318a9f0e0a28c441342c986da0ddc16a88268533045c4fd803d147201d2012c011001e003460286dd060200940318a47186508362ba8581080e20b20e7c82d146a1c142ba8406822f1b5c602403d8a1a003c008800d007a00940e789fb0c42186c08b41cf839e1fd4286800f0022003401e80250daa347a0e7c6171d79045e08b87f508921354290880880eb0044007800d004a018c37182d705322f1c1738075180a185410681cf1cb90a6616b8011001e003401280630c36188c08b8a4700e9031e29b8043060a032c063829900790b0616e8bd28567028427742b189421c02149c8ab112d0a0e29684dd0dc63384277407f8bb6178c0a5807e84cb12e4224408b88a21a4c31e400394ba28fc26e86f10dda13b4125813b08fa1d1c02687770f96208c13280a30006022c67c4265947e1374276847d0f86102433380a3011602243f98639134d097e0c8800702cd094e4b188fb17f635ea114c581150628bc42240f197ba001c078420f92b621bc6d041f7911a25120c8c86d1385059e4c889990cae264a0b2c0c9032202a407f415983da091a095c2530f520cca090cb4b1b421c0a07ec0bb0a36002207bc3eb0849036e2fb87f2818b05e40f440ad8db600ee056853704be14f428680c50612010c07b809d0dba080c5b4817f032a00ec06d829f1a2a05940b3809b01fa04ac5438ee503e503f62688015024a2f3407e85751a621114218845d097239cc36140fd8c2a26744c189b10b92201440087f1146a3b6478040db815a14fc3dd403b861203dc04e80430dba02b429f80fd038a00ec0ac4065881e0484008403b818a0c2407b809d16d2065412f8203008600ec20780db00ca048621382c081b700ec056853f0a7a031418480f7013a2da40ca80fd03ee05940b3817f04be080c36e85370a1a294c1ef81f30e6a098c142886501b6134436183fb0ca619b424885570242227c13386ed10a6201c2e489e682cf02b429b853d018a2a2c0f98071050a0a0c0f4871682cb03dc04e80fd03ee03141848b6904be080c36e80ad0a7e0f241ec8a5303e60a140b340fd818a0c245b482b507ae345a07bc0ad0a6e14f429f850d018a03dc20e843d0dba272c14f80fd15161c9459981f281fb03f41dd898881fb03f469d8a9a81fb136c50786151e0103de36e80ad02ca03f4052825f045203dc038853d0a7e0314184804304ca083c0f98d17036a2a2c15880db0e6a2b620b2c25f045203dc03880ad0a7e031418480430dba080c5b48265098e07cc2228a5307a2059212fc0c5061202a40cd8b6884531b7406280430612065407f806d015a14fc1328d1703e60ac41c98b1283e70c2428840f7815a14fc184804301ee029400686dd04060a4c1078ceb13961344361848f088903de021830904be02b429f87bb01b70c240218f2900ae0c24021829f09a23454222840f007502b606283090086040c55f80f7173a02940ca81f30452097c15980db184a111c05684871e52015a06dc0c5173a010c1848103014a08a40ca825f007a004461c80da856714242148dde845300a406280430612040c05287bb0612010c14f84cb041e345c22481b5084e00ea0f9c043113203145ce819500860c2408180a5157e07a412f8e0700860c240628b9d032a03dc0f9822884bf07145f6800e8453010c36e8d1e83e7005c0088c391886331472041e98b7a001c2e040f7861202a40cd8b9481e3137426d897e818b03dc02180c500de032c36e80f1002e3482078c0f7061203140ca8b950192010c06dc2b31885031607b83090086036c11486dd0dae03c4608842b084e07a400980c503e60566132820e81e303dc114830900860a4c68b820f038a07b40ac80c70852140477940db81ee0c2402180a5015203c414c809504be111c21384291822036c1498eee8533005c0e286dd1566003c0f4842b1a3d097e04a840f06b6) (ReplayFast.packedGroup 6 0x3b9a076c6150bd61bac34282170bd612b430e886305ea13fc37185191dce03b43058e05165a3baa076cee70bee18544d4865b11be218c2f5829f0c4612b430e81570dd6064421a86850c562abc35186b10ca601bc038849509961b0c25d84b50846060c0c480a10c5e1fa43be8c490a3613d40b38bd10eae19fc05980ec8c5f218c427885d0de2329419d836d152d060e34286151352196c46f88b502ae1bac0c884350c560ed455786a303a61d643e4867301ce060c3b28697109e217431746978fd2146c27a8bd1081919ce21a86a310c61ac455786151352196c46f875b0fbe01043ac868502ae3a2c45a86eb032218ac1da8a810b9e161c40188010eca297451a862f8de20d64547442382fe2d5c65c81a50ab204bc0b3875b19c6108a28cc53700863d1c57981951772226400644ff8d0a148431542b985721fca256c6850dd6055c0c8862f0c56146421a8aaf0d46218c35885eb0c2a0a7c4d488df1d16196c5af869710ba217c16b8a71100e085c256833b09fe32dc031875b02fe1f7c1ee8041092a182a256c6eb0d0a18540ab81910c5e26a457f8b5e842f01a401d892880ef15dc03b415790c61c94329867310c6055c39284cb061e1c4a0abc6850c56218c392865302ae12fc256830f042e187435b80be842f15d427b851903d2171c0b78805100629c452e86e30de20b5c10b415790c61c943664077907220dc4208a5d0f72201c378824b0f86146427184fd09fe018c03b87f30a9a055c04787590636303236bc733053e1b4626a86c88d9b194c339468590c61ccc329867310c6135434246b7852e1a9c36046b38e462cd4357c40f0e1d1aae1a482448d53372c4ea8837146a20e43e18a5d0dd62a840c8800702ce15dc2718d970de215341d1833b18c1195e4a9865712a11a8e331865913511a5e28c8b908d27011c51b8cc08d1b10cc2ed468b8b6616bc00646858c5a184a33fc0070d5e12e42d7850a8cf71b045cc86ae8ce7333c2f546718dae3b9a06dc2a501b518b63168f1c8c5718ac4ce46378c6e26a433287668c6f196c32b8ef48c5f13dc2c08c1b0c57195c4cf46298a7a332a30fc59519f918764c286571305184e4ba865712e5182e1c88393001917ee014846c8bef23f432b88fa8beb1ccc1ad83e107be067c14e80568be3103c38a45df89961afa2ecc35705de0e2454389ed0ba7174c0b880128ba72f6c0b88128893b066424e45cd875a366c20745c1946e22122dec59106f61c12039c1a10e6601ca21ec4b3087912860bb80d8805700ac34f866b140e355425083a88b6f34242aa81ed154516c62068b71008116b614f8725072a2a2c2d68a9902d62dba2d6c39505ea0f7a2d0c0a10fcd166e62f883914ba148c23e86ec8b3333ec00d875911221a5c381458386f62d1a2bfc9070052255a0adc58702b61722001ca3f000631222b7c2fb026714dc09945558a662ee213dc5130aa9075e30981d68453143c114412582ea3cb2045c5ef0115046613d8f5280cf0464033411f823e019a069c0d300cd02960528066804f04940334015802a009a057c015015d04a600a8128825b00540964013802604a206cc01301b1142621585370a11071e0e382088acf05fc2ee45638b4e1ce22a2c58b15f90dde1bb891a878f05fc1e3404b9a5e0e9c025453f909a2b6c033411b8236019a29dc5050a1614bc20c452789b6144c3f68c5e8a4b136c2898a6a8a47144c26d8aad18bd146e367852109dd096624883e107be052c12c80568a23146441b88db146a01d227fc13900c50dde48f8377126513e61d1800c89b3169c387430d8b720c32263c57b16bd11462288ad2898b35443bc44c180de01b4357402b986a1304015802c8137026c03344c197fe103c00544ab9ac224a2250c71102f61c3a24ec39907c5033e0a283328073033c01c449783421ccc1f3445d80561172247c6a51921122614b8cf688bb2b043df845c8907322435280c5059d11762d5800c888f34b46978b2f001910fe49188b10b02001c499443d82f607a2053c0a700cd103e2d5840e885f12ec0f444238af63b82207c5ad0019006600c8788880f1a84351800c880718544e043ef8c9612d432743eb8c961944242846a87b70bd454343d7873631e21e8ceb30b8e044424b87d887930e8c1d0800c872f33a450a806682572db4095414f84660cda042cc8f0cd237b473686490c96003469c8e19142a38340a7808486b31a741bf8702867b1ecc37643218e66395a18bc5f117690c3e1cc839700190bb66f189be85cf10fc29142db97d223fc293897885970e3400642c992060b8c4a3406990b201a2035c17b140501a66ba86e280cf019c035806900190a661a7838d07c509ce2f085df09aa1512129c2571c022782106c99d135e266c12941cf89aa2cca0d7c01700aa123c34741819482219a0bec2f31755057626e8d40818f10a406341478f822122099c0431772033450f816f028d045e31c854a817f16ec2dc800c80eb1c04139870480e70c2453440638a321722025c00d0b5634aa023c51d0dc500de14d86c8805b0e9c0064025946a1f04631401d8af61eaa00dc6590dd9004679d84ec801f294c025400d801a20ec08b862313f500360fa8011001e003403a8011001a003c00e80730546011c3fd800711b200945e3811713f60b7403184dd039e00f401b801b005a))) (q (q (ReplayFast.packedGroup 6 0x2ea2351c5890e851a5e2c4873a8d0b162427c89e08cff162427c87688ce713e42c487648ce3162427c87488caf162427c875e80bf162427c805e8c7713e43a3404d89f2013231bc4f90eb918be27c875a8c5b13e43ac462b8b1213e442b403389f200ca314c4f90b12162c660860d153621140ab87ef080a0ac2250c2d109420b32025c69f1a5e012c2f8461d92ae25a448b88ef1285184e6d989568bcb27044ab89ad1286179c46143eb8ca212cc1f543ad834214dc1d68cca847f1c9418685e4812314dc281408d89f216243d782a313d6219c1be824d17060e1425388c700be0244046879b0fe62d34194823f0c7517de27c8513157217da09ac323065204d4600440198be100448645f7987e2a3a1d6c4d5075a0b64211c5a5084517b636e80ad0bd517a60d086288bcb32fc00645d78e221c3c6aa80be8b1b0bec558447789f21bb4378854b0a9a092c23b8135198d162601488c10c2a22d436e889c8b070a94711452d8236026a22fc43f124d0456119822b023e045422f80568a371b4c633450f8fb6115a27cc4f90052239a27fc28503e5127626a8b33081e1cb436b829f0d4a00340cc849d009e1782077c7230d662cd435280ee86130a7c1848d1480cf019c02b44f9919a185436e88de899f1b74754449b89361722262c1990bae101c6a943038606125a201c403136112d61158336880700a420144ad8de21bb41a486630ec1108e2d4800c87e313345cc86c71736013c35a4039807200321e3c8c1111e278a1d0c69f0c950e6e3df84071a521aba16cc2970e66068424b83e5009e2ec215ec02f172509be724809a84d715f475842058bda07f6154876a81c70b1407184f283ef133c20a844a83ab2d0c28783ff0b8e3a7c422419383320a620c8c64b0c9e12d423541898b16221a0b5c331073a0e6c00641678f8e10320abc8451b921fba099c583145e33d2079c0a70135037e2c4858d0ed1018e29685770012037c03140ed920a03b45d740ef881e00da076c6d5095501663878e5b081d00fe0cc800c80773bf44e7403789f21c4a01ac6eb0bf617ac01b862b0a421bac0998191000e059c01b862b04d600ec6e581890c262abc35188630d623b9c01f85f701da03cc01a80ef03ee15f42bc89d50c6e20e402c800281e703b401d86eb026606440038167006e18ac773803f0bee0c140c486130086218c0798f47073e13146cb84cb109e11243f8841d0856329c30e40f38076372c37581330322001c0b380370c563b9c01f85f7060a03b40c48613008639e44318b65155e1a8c0fb8d1d13aa0e8403b800d0c3a132c215844881df03b401d8dcb0dd604cc0c8800702ce00dc3158ee7007e17dc0c4861310c600d40fb89d5107229743e186f11b2e0cec1998109181100d618280431e8e072401a800d059e132c4898427089103b601d8dcb0dd604cc0c8800702ce00dc3158ee7007e17dc18281890c26010c4318aaf0d62194c077853701da18740f48575085e03cc26586bf13aa185438581f711be0b3c00180b30fde2f8201fc6eb0266064400381670076372c3a6857d007d03b601d8dcb0dd604cc0c8800702ce00dc3158ee710c606243098b6500860c1429b861d01e603b44ea8ec103ee195c1cf8dc281df00ec375813303223b9c0c4861302aa00fc2fb85370c3a1aa42f481f6807f1bac0998191000e059c135803b1b96062455786a310c61ac4174818d0e9a1b8c2bc8841108618dc403875100b2173c0ea82d8806f218c0c486130dd604cc0c8803b1b96194c26a872316661afc20786a5001a00dc29e85f715de20e452e8ed11b2d00de37581330322218c0c486130e461354599840f0ca61afc352800d006e09bc003816709ba1a1c368803b1b962d942f1817f0326065c0b6816b00ae17dc0ab82e915de112c2218839107e210401f81fd040a10743f988170efe03bc1698611057a07da137c6eb0266064443187230312184c26a850d0a52178c0cb85f684d71bac09981910076372c0c4861310c6194c1a486f1109e215453887510bd609ac371850d04de13543918b330da2103c14583c70bc509be01d8dcb06921bc44278a7104d62f4c315426b8c2a218c0c486130dd600ec6e581330322001c1a486f10bd6214c40382d705ba0ba437081f70bee3d1c135862b031617242ba899b1432033428484c484d30dec5bf41338076372c0998837146a33cc41f88171072206c5b28aaf0d4618544d488df1682196c6528b5f161e0dec13787590c6e305c3cb849f04d229d2137c03b1b96383c099c5eb0076372c57785f702660c1477341338312184c43181330a4218ac01d8dcb15de17dc289861d172e3b9c01ec4290856010c28680c7020604140528197038a2acc01e426b8312184c01d8dcb10c61bac16b82dd03ee097c77341338076372c57785f70312184c43186eb0dc627542f582d703ee3b9c12f862b076e04cc30e425f8086072426a853d172e112c1fb80a51226040a10bc5a91991062637584350ce218b4236418399be1bc20abc05309a612342f240ed8b0215dc12f403b8dd600ec338846c80773c7c342862b16ca1bac21a8157032212b430a89a9116a237c74580ed107220fc41b88411036205c51a88071a0a2d7c652857b0b0e00ec2fb8859030609bc1358a7507e219020c1c6a310c61ac431b8765186d00ee37585eb0076) (ReplayFast.packedGroup 6 0x10443008f0e824f00a4003839f002603641408b0104fa03d419983cb0676342c16b8c910426242439c85a7024e0bec3448d7f0e79049e01482d70d1203ee52d840081eb001c1cf801301b20a04648827504fa01c45ed85d300a611bc07a806d0a0203341fe860508221804041802f0d86082c48540f58026001c084839f01b209f468582d7050232442ba808d0dfe03bc2d38d6b14fa03c417986cd080220e43e1854c81b33b5411b80510ba5004e1cf800701b208b400940d99a36033a009c6dd0426049c2078d8d1922089c003839f0d96342c06c80c901ea03ec009800c81b3084c09380ef081e3244003839f0d96342c16b8909005232c4356892f01b212e4061850d0a05049e0148007073e1b2c68582d7121205e464881bb0d0e0a4406a80cd001a1a9439c82470bb2049c01482e712561b8c41c8a5d16122452093c029136a26ec5848655024d0a46484817919220dac003839f0d96342c16b81ab016618e43718839106e29743dc87150522261238ac0b3000e0234004899f052302cc00386f116120cec1488a850d4a05c400646398052001c046888f136a26243a189a309c622a43f787f10f8631fc2a6854b0cb618e43f98b490126113a1b5c029138905e60148007073e1b2c68582d7016615d40bc80bf01b20bcc4978007011a271c37188370f7222a449140cf86621c5419c401386d6054406780131509019e32580670c911cee01487110ece1c5a08ac725071e0d4414f81151c791a2e7138ed6813705ec0bb855f1c42026a100c9af00520802246c68b1c39052e021800709aa14f420785e30bb6112c0a5848d0ae11c2638486cd0dc61bee73e891e8d9b00a44974451800e0232128c63f08a218f20dbc1b704a10dae25d84af0bb905460a8836a8d9706e41cc8b668b132e2402b4509981e1dd222ac0291381113e229844f0e7510be3178ce2811b1624492400194da0a8c04680010d9910260be802d019a16e4284416782ce1a12124c42b0019028e51f880d09da13d436584e101461ddc31d8249049617fa1c1c79508a90d4e38c87bc80171cac1a9838f00161c4437b842e8697076c72440b5816a1bea09cc38319e1012612587b50fba20841a58049027604e433384f50812126a3f3c65b0686212a11fc725047e02fc3538cd0847f1c94669823e8fbf0bbc16647db91ba324411880be8e2b050c009407f89aa14bc03f428985460d0459d889706460764144416b82d60e661cc8338832338440c84319853e0d8205bc24d016e02d4019416389aa1afa08ac7330e2a058c2f84067846208ac08a800d08b60c6403342cb87160b2a3ecc29f06020f7a394c6630c5d197e39486730cbd1f2e5ab8dd88f930a7c24b4767881e1ce237cc399066116263b380290c2a265a08bc6e3106e29ac2cd858880ef20e43e18a5d0dda045c03b410f900a213c42e8b490b8e1bb4378810f08f61be23e3c6cb14ba1f0c67747bd806e1ef23dfcae712f11ef6335869f087a1c3a3ddc305172a2da42868537016600244c447b78dda1bc467d824b08fa1cd203cc8430ea220dc3d1837500f20f023d9cb9b00191eae69a83968f53113c2a5415b9082201c41b8a3502b51e6617784d3099a182c2fa4797853e38a235ec3dd0d7a0f82141c7f90f861fa45388803050516f62de8c0f0ce51e5635187d6820b065c0648104815f02bc724430d81461adc3bb401f8046007c2794037966a0c3405f80368f1f217442d885f0fd2201c530878e870f1374427884910a61fa43e0880709de153457a8cc30112028a0afc57b146a1f0438280751a0a15340af83868f1f17240c680028f0b28bc63e477f868a1b4a2d2c5a51a490ac63f787f1147e217457184ef080a0ac23bec85d03aa217a08fc11f06651de62058ae28eeb16f403a86848ed729ec3398db88d1326fc4da89bb0bde1a2458243998286174a02ec39900b91da64b382dd128105be2168b54818b226406281e902de04123b3c6dd13211d960a183d68327354c26684d3032600320eac7e90fe2075217cc2f9085d096e418825a8ec3063457c443d8e2210f4324406d80e201b40f441e78f2a079a3afc633101e3b3a228c21b043211423aec17b18750e961d284568eb701c43528eda8eb30e7c7868a848447365411143a58faa1a12016c3a500591d5e71b89328eab267447d885915d9147647d851d13051d3e4c7827e80d318540344749806a1bb23a3c6130ed51d1632d86590c591d0e4d189891a7615dc00389968e83228449741d5900e0752132c4af04c9143e026850e8e7f248c27189248e771a5c31645898ce618b22c1c34f07bd13e62c48582895b13e425643c789f20f1a39ac4f9198d037e2c484f901bd1cc62c484f918dd114627c858908a10e1e2c484f9070d000e27c80028b33162427c859884a713e42c482528563162427c82b08e5f162427c89f684f713e413d465f89f2197a0e9c4f903a502e627c80b8800b162400247278b1231c238ec58919151c6e27c87b68b97162427c85ca8b2f13e42c485968e1b13e42c48e128dfb162427c89e48df7162427c8bc083af13e40eb46f989f22a3a26fc4f909bd1bd62c484f91031130e2c484c28dd716245f346d58b122ef212bc58909f2095a369c4f90b122cda29cc5890a71043e2c4810e8d9b162427c88c68d6f16243a246b58b121cfa354c58909f2)) (q (ReplayFast.packedGroup 6 0x36a2037c029002a26b409685e700dd04b600384dd011901be01480f5137e001c04680150ca600ac4d186ed10921f0442787e9135a19b434f806f006e1aec497898f022a1c5c1e4812d0c8a12f421587be825b0cdc0848d5f0aa1045605f870b16e502a664887db0eca02fa037c02901ea26fc00a86530056012c0038d41011a268c3768853100e21243e0884f0fe226b41898a93025e1a7c31a89890e8603e42a680930152324428b861912f2245c03785c709f611cc21083d080df00a4286806f107902a601480f5137e0054329802b000e02344d186ed1312214c403884f0fe226b4549894301fa23fc49780a9005226244d1894301fa23fc3a1851712f2186448b87bb138a30ba025c029002a03d434f8007011a012c4b489bf135a322411f898909c6179c09686531526050c08a8eba828700a43098d40825b04b401480f50096232c4b4412d8052005407a804b135a25a42f38007011a08fc4c484e30d3e322401586130f121e7425280f881eb19ac38c802b0d3e286c2eb843c8097012c46580150056279c02580151eaa08fc00a8007011a03d427183ba81eb00ac11f8015000e36a407a81258c2a266a07ac02b047e271c34f8725002a001c04680f5100617ac2e3829f171903d63e1854d14ba1f1c378831b0fe5012e00a8eaa80570494014869f002a012c39184d901ea00ac07785f1000e02344c489ad09c6179c07d81cf0c39049634f801500561c8c2f885eb052a2d4478f402b805203d434f872309b2012c00a8007011a04941e480fb09aa00ac4a18613131225a44ab89ad09c6179c3f9861d0f4a2b5c09488fe80571a7c00a804b0e4603d409283c9005603ec26a86150d7e1b1c4d78951127a258c329828b05ba0a4a094c0430a7a309206bc0291606250c06b8968824f00a44a189891402255a092c69f0e4616ac38740fb9e3e033a07ac7230735033e0148d5712f1005600a87230d3e033c75c86ae819f00543918a04802b1a7c33480cf06a60054324844d000e023437f86dd01e203d42ba84b303d21bdc2a5833b0f3a214c3788930819f033c34f86dd01eb02c438b40cf802a1a7c3348649019e001c259806d07f232bc30340158d3e19a432480cf0bae005407d85d101ea1a7c33480cf0c9203ec05f8717024a00340bb8dee824b1a7c38b8669019e192406c823f096235bc066850a81b3285c6818231001a02fc06c40158cd21a7c2eb8719047e19240678007002a1c5c75c8125073e0e8c197832b001a06a423284b108b6142c2b681910e42054a092c69f0cd2175c38c823f00521b741738708802b19a434f85d70e3208fc32480cf000e16ec05f85b9035208c408c82250d8615b423f86dd08d6015c1b18015025a054a07dc007047e14dc07d847f09520c741fc8c130c0e1b7441840fb8a6e1b0c13a824f0346010c224844b08560fe207cc029000e02344c484e30e86152a07ac1190d85036623284b11c92142a067c66907410316014823f12d21a7c003808d019a111c38c89bf018a1c5c648802d12ae0d0437884dd109e1fa427683110cd231ac32440c58052111c38580c382fa24ba041c0290096268c041851f12f1020e286869f000e020c0668507085610a4016871705aa02fc13e83ea810700a402589c480df0bec02180c480971c8c025403b8052004c4e580290076004c1cf800701de020c2ec806f00e21a9c0b58c9104fa15d40368d0b019a03e44df846d134625a447f8c7f10062bd2037c39f000e01bc3658d0b05e60abc542875902e202fc247800c810700a400986de807700a41cf82d5002600ec0f588b2807700a40418013073e0b540f8803b1395020e0148013073e0b3c16a827d06620abc36f406f9daa036437c403b805203bc1cf82cf05f60bc416b8013040200d4376884f14e224bc371861510b1004e014803b11ba0e7c00982d504fa06dc5b38b87059e0b5c37f86dd00de03bc0f882fb0c0e0b9c1ff80f501e224bc55686e280df00a436e803b11ba0e7c00982d516ce09f411b805100aa06dc5c38a85059e0b5c4848007024a375c094800d07b607fc303873b125e105c25c84af08921434061403b873e004c16a803b037209f41968ed48077033c041839f0672004c16782d5024a1b7434083db07aa2bdc093806f0075033e041839f06720cec00982cf05ae0b5448480cf17fa0bec1ed81f9024a1cec303800d097612e41ff850b00521bfc0788d7f0e7a00a458d40cf81060cec0098127073e004c16782d712121b7407d86cc80df0e7c003806f00e2033c0f84127873e0ce416a8007024a033c6df8029073e0b3c16a8ceb139e32441ea856281070e7c19c81430676004c16a8909000e19e40bc8127010607c405f8017036a033c303806f0a16141421d8418810724240098179028619e4077839f059e0b5403881ef050a09dc0dd86c30c0e121c0ba80830872141a0ddc2ad04b505d624384410105049e077839f05aa049c0f8828500da3242093c02901de0e7c19c82d5000e005c0da80cf00de05d4218860707fe282409341798052050c33c80ef06760e7c16782d517fa0bec0fc860707fe03d441e81278dfe03c458c86f081eb02fc2828c910a1610ec35284d680270e7c003801307320cc2009c013073e001c06c8071050209f413a8c91160203d419983cb024e1acc03680d30dba14045cf846f07fa) (ReplayFast.packedGroup 6 0x118470d898f0109024608e868b004d0216531827f1492026c006406b8052268c00a84550af602342ba802b137e223c53286f1125e15fc1a387ab1a6a021469e89ad18a21c34131848d001a019e6f2812311c6026a025c029002a11541da86b11ab215fc0258a9f0e0a250c1b68d0500d6019c2388091067624bc514817d0dba023437484dd010502460148af9031a030c47f406780522a7c4a1870506da01d41348091111e18b41a386f115f2214c0c6880711fe171c50c86250ed5012e0148091111e18d4358885b10be297440386ed0de22bd42e3834708f61cd42fe80a2805700a44d189bf002a115444786350d6227144c4874309b602446ac857f005602340338347009611c43168a9d00d6217442d81d70fd229743db8b4280d709a403a867280cf136c3788af9109e21240c681850fd21fc451a8a6b09de13f42738a9f00ea02e2025c029111e24bc1a38e1b06da1c14114885d10be1fa44038b431e76171c21b8499085d00ae014801508aa35642bf86b10f1e1c141b68cc10d0e399c28486290ee626b41c386690de2019c53b4015805218d435886ff000e023400a802b01ea012c03580f1138a02fc06c888f134626fc4d689890e860314417809101060ffc0608ae281b31bfc0788007011a1ac45398da9005227144f381250e9a000c40188390b92171c37183bd0de2213c42483870fd21f043b88ce70a961f4c79d83ed177d031601489c50dfe03c4003808d0d62223c4d189bf135a26243a18083012220bc4bc80c119ce1014062880510061fc452e87c3145619d428780f8818b00a444785c715ea12fc47f800300861fbc222841d195903063f28a3f0fd21ee4401884f1456171c33a842e817f00a445940a98a9615440b083cc806700cc1b982c481230d240c58af88107198c63f833d100611cc2e3406f9152138c0478bf50f121e742a6406b8d3e01bc0548037012203d400a808300d6276c0b7408387921c5c2ba80831b5101ae34f802b00960ed403780a9017e01ac130800701ea15b42dc8717142e340c325864900ce0cac22d80d900ae06a40538152817f024400a865c8153005401580f5009601ac04880a90c2a26bc4a88a65109e29c42b4816a81530ed46d48615133a35ec4278a711e3e05c42b788fa814300a4173856f1ba102463668029000e00ac07a89bf002a26b44d1806b00960234358809112ae299442787e90f7e00a44df8029086a268c4ab8a6510a6201c42787e91092179c44783b509ba1d1c2b782e711fe09ac45b84ed1892063457a84050142027c24d85cf0af21f7421786730d2e085415481bf03c206ca048c02900d601bc02583b501ea00ac34f80071a06285c13080a90aea1c5c64883c9017e25e421584cb03b60244285856d097a06a404a8bdb08b6015c4c78152817f00a400a8d56815300a434f80f5002a00ac025806f137e001c01b80831922250c38b83c9135a023435880a90de21bb433a83490cc600a44478637092a179c4d184dd0c2e25e4217842b1412171c3938804815300a400389a3011a213c42987e9100e2b9c57a897911fe024621580908107001c04680bf022a08c44ff833b0c9a0424378844d028e153a035c69f00d6020c594802900560054060802901061a7c00a80f500961c5c2ba80a9095605f403785eb137e255c48b88ff14ca0d044298855100e1d4443b8ca3106503062f589a2815300a45d985eb0052255c48b88bb1cc9020e035806f1aa901ae34f806b00de012c1da800701060c7402a847f1db5020e34f806f0c9101ae34f80bf0e2e01ac1e4806f00960ed434f86491cda02a2035c69f017e1c5c02583b5010601ac1d440838d3e1c5c07a802b00960054041850a815312a43ad408386da03342f58029122e23fc17280a880df01bc07a802b0096005400380c5010600a40a180c1107a0ed430a820c818300a441e89bf12ae23fc3a183410ec1020e0148007011a005401580f50096194c03780c5025a0adc06e8175111e268c4df89ad12ae26243a186ed01060d042f384e318fe2be442788490eda08143f7818505562dec45480c108421adc3bd41759b520eec30a89510c2a266c4b8899c825b04b44e38174825b00a44df89ad1312184c2f384e31a810316014806f0cde19b432980f50056012c00a869f000e02340968191137e26b437685e71092031426e8746818b00a400a89ad00960ed40158083018a18642b78916832315a40ba819100521b7a0c8c0cd088e001c0be8d090e162f8c328831d0a1504b601480f5002a099c0148007011a0054015804b0ca601bc0a1812d152604bc35886ed109e214c42a87e914e2201c3a88191111e26b44ab88ff068206341e182e70b92173c26e861704d622dc2bc849b085e1f741468672832305c40bcc61511f505c617481c0828700a4509412d80520db400a80f50ca6099c34f87170aea00ac025801518fe200c09686150ea904b6014804b15ea23fa054c029134626fc4ab8b4511fd01be3368a930ca6012c01580150d3e01bc0a1803701521aec096817102f2285c2dc850d1ba210ac0ed8efe82f31a7c50b83c9165200320a1c06f0056271c32980f5009600540a181759b5205c6641816b93aa19820a1c06f0056271c32980150d3e001c0468c91073e15d409686ed109e1fc453886e305ae0b3c05988a9077504b607a806f002a)))) (q (q (ReplayFast.packedGroup 6 0x1b429a892d0d9a018c13b89c70dc6017429a81c1125909de29a823f1259018e228806d0a6a24b400a892b00c624c411f8077924e1b34435892308be01da031c841100e20dc3dc8839147e01b429a892d124e1b342288b0b047e0dac491827715be0bdc03188ec80db1b342b5806d120a06fc086427d8e3e01cc0be406d8c461b3202ec6cd000e01b416b872504ee1c7c0be829f00ba1eca13bc395090509d61ca87250d4a1c4203bc4e3107201dc32c8c7e84e7137474e426f83520032134c19d044a1772133c4230aa907e62c581f881531b3c05442658b0214420b2c2f302c9002e11f800a84c7014477c42618a9215c2046c55d0119097e2ab808c84b7156c04642599b560232013c0270119046e08d808c849f118c04642478aa6023208ec11d0119048e091808c846f16cc046422d8b460232114c59f0119089e2ce808c844b159404642158ac20232106c4670119082e2d7808c840b1164046420388d20232100c461011907fe358804a83f3138c158403d860a00f207ac0f51e0107c61a1877e83df14a42d041e994e62912050c0a106d5078623c85b083b713743d441cf85e6097a0e4c1b30b59008e011872e800b008c00241c387220c2a005c0ef001507063928ac0837f1c9424e41bb85de38120dcc2f1039106de0278258836b16342db41af890206ba0d9c72508b906ae1808202835314bc2d241a38a3a019a053c769014d064672286cc826f2164033412b95722912003c10d123e0ba4476800713a504162af808c803b07ac16940078dca247c498813f002a24cc003853d0a6e06a2003c12b027e0054499891f030a041448e80070eae0dc40468575110a00744918555124d04ae09f80151266247c4988185114a3d1c09b812a820b04fc00a8933123e24c44528185020a04ae493856f076e248a082c13f002a24cc0c288a51e8e010c16b818b020a13545cb81911246301478d8427096e04ac1b688851dee0232003c13f000e06144528f4700860b5c0d187570aea2ee422f810509aa2e5c602844b084e3a24647841a83473bb4498413783220614452891f05d223b416b885d10b61fa452e86211242010c29e8105180a132448f82e911da14f44528043030a04fc0c5892312620b5c09b844907fe109c2588dc7144e244c081809d09b6144c278412b830a0b5c44a89130256040a0c8c185114a247c17488ed05ae188449080430a7a04141328c04827f247c17488ed114a061409f81a30317155421181ed031504fe09f808d123e24c417488ed114a06140c88621124215bc0d58922832304fc04689271256247c49882e911da22940c281911266131c2bd81a910be221c2b78807077a248429585c8832324ac01d8ddd0fde06446e388490f822474493808d0bde21ac491873f08be329c61886f50a9a108415486590cb61bf20d5c9271ac600ec6ee87ef0c1a329a0d1c13f123e0ba447688a5030a068c6b18c1d0296043209fc13f13a5068e491891f114a061404682e911da068c49986211242274c0a5cf470e46052a0d1ccc110ba18843f88921008614f40d1841d184e274a0d1c58b0dc22dea09fc91f12620ba447688a5030a0b5c0038933034606a40868043172e135429e8c250896167c25884b91e36361c2ac85dd027e015c20a865c8353248c1db89268347324c0c8c56f0219062e06682fb05a100a60148bf6830b00a47a1417d80521d020bac0290e8505c6014874682df00a4309416180520f1a0a9c0290bc9054601482ec828f00a4139414380520b6a097c02905cd04b60148310824b00a45e441158052375207cc029145903d601489c881e300a44e640d9805235fa068c029122d031601489a2818700a44b440c18052150a05fc029136902e60148942814f00a44dd40a380521cda04dc029137d02460148978811300a44c440858052151a035c02911fd019e01489ac809700a44e5400f98720e44007402b80520ed400a86b1134626fc22a802b00961434173806712ae0bb46ac837106822994253869d0aea17142c3884f109221543398bb90f4e1eb43a8879f0c2639941e181c30645019e014802b1346012c00a82e70a1a26fc22a83b50d62019c04684dd0af601ac042885b14ba1f0c378854d0676042419986f704fe16fc1d884b713ad021601489a3011a15ec467870512860db4061406b8052115403588cf17ad01ae01484550af61374189888f076a18d442e885b14ba1f0c3788cfb08ee153419d834718a2179c08483330c5a1db413f878101262ee408881550761019e014892f1a6a019c63b8027014a09ba033cd35010a1eac2038d3d00cd012e014802b134626fc00a8455076a012c2ba857b011a01ac343840705da048c2af855b08c2191c69e8d33125d01ae0148015076a268c4df802b009611542bd808d0b0e16142ba888f00d6213c42488550fd21e9c3d68751010a255c176837106821b3404d81090abe156c04884611a7a06ac02b812f01121a7434240898f061bac089808909dd026e0148957064a0c9c36782ab055209b427686dd078e10144d64091805211544ab8371137e0ed4531855f1492156c2308d3d00ae029c29680d11c92034c006894301ae0eac14440858136028c1cb8091010a34f40a883328147340c44082331cda047419b804f162102161cb80911a7a0544042409b8f5634d469e80910abe) (q (ReplayFast.packedGroup 6 0xe561768c2a87270bb44db40a385da028a1c8c2ed1289026e176809a870f0bb44b5438385da262a1bac2ed0ae50da6176836886cf0bb41b3437385da1a0a1b1c6650e510d4e2bd835286c315d4082435f804e0ccc13f82cb017a0834082432f8e66101c35f86c1099a0cba1a9c841100e20dc51a883914ba1bb4329825c8697047c006433986da2dd219ac19f06190cbe14b800c865b1094308432b8f962f0a193c12f0a320daa133c7330342122413342f585da026c4ee85fe84130a7c396873305ea0c6410481ed19d6108c692411d8dae194c6a04027823a2a4c0134169844e14bc26a8e090bba096c3998168864b1b8c41b87b9146a187c08b431f844e1412186c35106190c76165800d03320f8218dc12f0bda37420cdc0bf005217bc0cd423989d213ac35a86a9089e08e42a74311862224f218cc19907260f92186c2cb07c5098e36e804a8493039c686417d8a5e0c320a6c14d041a098a066c0cd063205f461c8248863314dc4eb4311938e306c0c0402589ba0092186c21704dd0bae175890486173ad431f42398af208e2008c57b09ba20e441b884102b628fc3e18a35100e0044276854b00ea303c1f683a4860f070416e82fe85830b044f341c18a4224ea0d8c9611d4e257a047c0c5148a02240ba81c1060e3a9c54e808f10ba216c3f487f1103622dc4228edd0c7a10840d8838286131f8424d40319ba600c449e42b989be0ae2095c12b10f50bfe290896085fb3d1c13342f78a260eea176c2ed0a350bce343816312f90bb636d86e485cf089c2aa42e58df6062c45242db844e140a03ec3c500fa0f020fdc08909b603640fd42d58b82317a169c3d700190abe116800c83f733d403541a79c72025c6104027804e048c20340ff859e0b441d38d01034e07ec07f429999821c042bd8980852b171c13ec5770af62632123c1c5048d09e60f584a0848f07ac56d82d1040e05dc13c83ae847315f434241f38d9e0c7c2a6419b89ba18d40548a450ec61db440f87f90c5618fa03bc0b900ee15fa0cac215051a0d6c14e866f098a0f9a0c7c2010c9d009e08e81851102009a0c2c2030c9102be05786cc82fb065416a414d8456364c1658247066904c61068263055d041e2ba825e815f15ac057833b020e0b4c0be818505ae0a7c3108615124224a402182991d6e07cc11c86c30336134402b40498ce2208c33986ed049601243338beb0a720202058c6491cda080402b40878846021a057c56b02fa246c0048933020e0b4c06e8185076a0b5c14f80af092e249c29080b112621bc44248853146a201c5ea8131123a05341ee817f0b9e12fc3618299021905360be818505a60b2c14a810c82631bc44248a351702214c40387ad06fa0a8c3a98b4d06461a1c13686c30ce612fc3c585cf0262063a058c0b1157502be0c280af12620d7c0c2872b02fa0a7c33e810c815f0534493852102fa00244998185053e041c16982d70de221244298a35100e097422f862112420a640f98cd900e20f64057425d8e023c9c2e3414d84fa0432083c2d302fa061416b81071252053414f825d079e0b5c0c2817d05a6041c0a6829f04ba0bfc048425d808633fc12e821085a71c7c366414d9a9a041e0048933020e05343348bee829b041c0048d62820f041c169814d12410b4e366891b001224cc16b81850e3e0db41be891d05a619e40cd83510d790b4e318892c829b246c366817d001224cc1be891d0e3e061416b89d300860a7c33c81f303360d4411c41078d9a0b6c4e940af8a6e010c16982d5020e0034057814d04710b6e00489330ca619dc6fb893085ab032c169c53717390b160218d06857f010c264853d172a22645bc42b1805237da157c28d055b0834114825e815f23a4057429986120a7c27f4295853e01c40f9427d8e3e05f40c2827d1c162e5c3ae830885272974376893080b30b2c199402d8e260164352802c8523018c03341fd83fa1c72028c05500a20982146c215044a015a102c20504bd0a2e3998318851308541128057053a1ccc5cc86c905963782142c123045a096a140c4cd0452178213bc733053e06641b0829884ab0d6c2698df0846f0fec3c6420b8cf61b04143828106610706044817516d5055e5dc850504aa0d2a09fc57b021d02a60548a5481fb17f427940db8ade01b205ec23704160032054c5f90a3617ea03bc16f1ad101b630b809080c71864068405d884210140ab4013813e008a004c6cd0cba15ac009805d0db200244988dc50d9a247c00a892b0bde114413986f11a92213c311862114e224144908aef029623b202ec6d90d9a002449380071262377447040138ad600544958009123e1b34435845106261b64498813f0026017448d86590cb603bc493800b13aa20e441b884114ba1e8c40386f106921d140e9862f0f02018c36784c318ea078c15f837507721a142bc85c880c71f0c06d882b054e113c054405d8ad6005400486cd126204fc376884f14e22f4c0778926801315ac366865d00c6002402e806d0d9a002c371871f02fa01dc14f86a703e501de392805d05ae05f414f8cd91586122c33b82fd0291018e08686cc801309dc004400b924e148436640098ad6017448d892300da249c36689c708a220dc3dc8009017a03f4271845f10721f0c51f886b002a24ac03b80db1262002c48e8d4915be18cc5db830c80bb) (ReplayFast.packedGroup 6 0x4340ee8059001609c426e8011123e0b1c43580791ac624ac02288ed03de2bbc41c883714ba28d43768cf30b7a1d12022c5ef00b2002c26e82c7123e21ac26a82fd172e0b1448d8377083a0ffc55588bf048a1aac6fb885d054e0a941a381d30d46113c1fa40119266018402c800b04e20b1c31089210022002c08e838d04e209dc0cc8733025620e452e86f10dda0cec32983e302c60a742608b5b023e074420886068023011400884350e66021c0958839106e297451a86ed0ca60bcc66082e0810f1ccc14586d7053e1cb41a786530cf21a1c19c8df6808b1ccc0438099026201141d68123069e0f4c74c4131810e14bc26a8733089207dc2158261001a0a5c19a41238e66382c0d08deb08450266043852f0e660a2c14f872d04c2067c04c833480c31b3449982c7123a01840058dc5123e04341b8827109aa1bc455288550d0e32ec3a8866919420efa030c93300c20164005886b058e247408c8923021a04760cc873309aa045a08cc4dd0a26166c62f82d5153a20e40f8874a822f16a429785e280c31b3408682c700b209c403084dd086a17e4499891d1246162c2cd82d50a26148c293837f0702044e54e842102cd018649982c70016018402c891d09ba044c48f8dc7154a213c311860914e21db44828aef1a920bf4476411384e213743998011125617bc311890505160a7c36b811d04c2013c6a4819f162901e626a8669080e058c36181a902320032030c10d04e217e43588079022624cc163891d123e3714030411380f2002c1388059002217a449989231ac61a4c4764079801609c426a852f010e24cc163891d123e37141b88d5900f2060a043c52f09aa1ccc66585db033e108c33c82970da101e62ba856680c30dc449182c710d6166c2898c5f109620e441b88431c1e28fc52e875100c22b1c39a40618f7228d416387e7124621ac59e859b0a4a2f1430f81170da61a6438140598d9a24cc03c800b04e221ac163806112462cf42898c5f107220dc4218a3f14ba28d43dc8751178a187c02c891f19e6045c11d8347051a212c32d8ac71256064c1bb4059810e01640ee4061858e01e40058271044e018448f8113197624ac09886210dc62bbc31189210a1a23b448284d517b209a45cb8043058a0ddc33c842b03ee2cac1228057020a0cec0e6812304460032098c5ef123e13dc163886b0b8620e441f883714ba206c40b8a3519f633cc381870115560dec2cb8623093e128c31e864114ea074c0d681e68257317c170412989aa04a2089c6690262009c113825b020a08941468203016208ac2038d1b0a75021e3348131059604e42038285042a05341464059851601641a782250cf20a2203cc93300f21b32040c733053e0c640084079821a01e40058081058e3714435891f123a248c59e83710a26317c707884b106e210c51a875106b22b1c1924081858e1ccc13884d5010228fc52e886b123a248c59e8c5f0a262f1441b8a350f72187c1ac811704761f9c146892b0022066411685e081031ccc26a883910b61b8c06c8e0b0bd215d4112828d0e0219e43438bf080f30b1c08680611b8a247c48e807919762a9203cc00b03ba09c4334891d0a5e135427b85c3161a02046a4891b00f22bbc4768b970856021a03cc371106e01e451a83590e61020626a8669161a05f2030c00b04e2043439982271c120184112867880eb089c156825f07e6080c28580d51c5a034a030c733044e3824368829d0519016614f828b0e660d3c1058679033e0a04186401b8e660a0430583e4802319a4197400b8d9a07743668933124e002c29082c70dc621044038837146a20e452e8a3f04e217e43588c5b14c2056c3788bd50496247c67d8cf30b3219cc39a877108fa020427684f5031a38ea005c92700360dac3718837146a002c14f83b504e20884089836b0dc620e451f812b1082201c41b87b9146a297431a8669002201641c1839700c20e445418075057609ea02cc6f104ba0cec2ba80588443002c00d836b0dc620dc51a83b504e20904089c113044109061c48837146a18d433480110272009c3438dff0e0208041b0401b8016006c4934139804e3734325864901620614118820d06a20d2a00dc5210dc6006c16340f785da04d403d834f049e10b420983fc803721044038837146a20fc40b883914ba28fc29084f706260a7c1da83530dda2984329815b0de22f5412e833b049615d402c81351256246c2f78ca5003604e415c871b0ce229d409d87d10c4203dc27a4135871232541954059804e041410680588017002c493411384ca248a005c3b5001621ac163891d12562f4c2908c5b107220dc538810f0fce196452e8a350b0a2fac3698ca480170a7c13885f90d6218d4334886b058e24740058bd318b60d4c41c88371082056c51f8a5d0f5e28d43d1880717d61bc4682835906760d0c02f86570e6a1e6c3c3847d010204d4276817f0d9e13846ec811306da182c194821307dd08861cb8b5f072506c60d88964826b246c163891d1a92360c1be8d0d049a18d4120813503c60882169ce6d0b11064e1428027055a0b4a038c0710d42064a1cfc5910e090bb61ed81c31dd50146176805085270bb4149414b85da052a130c2ed04c100ae176802a87370bb46d4403b85da00ea0a8c2ed02a10526176814887330bb469e439785da3512030c2ed00c1))) (q (q (ReplayFast.packedGroup 6 0x214a02ac0550cda09e43474039800a025436e80f700020b5c060829f138e0d6c01c87491092214c51a8807020208dc1b28443097e132c30580f907b9040614f810107320dd40a28373020a15d412e4101800a023412f8a7d0aea344201cc1010406083400281c304f200e40dd4101800a09e4080808d04be29f443e81ba8203070c1cc8375028a08d408282f90ca103e60bf85ce81ef00140568f1e812b001404a80ed80021b74073c0cd01a705e41718660819b001436e85ed1e3d025604a80b7800e17aa04ac005016e15fc00086dd1e3e00140e180d50dba0a7c16b809513ce03345b280350e92212451a87c11d52295c2bd81f302b903360698653154e033206ac0051dd606ea069c4cb0d421b0a066c0050ca62a4c376835d10a6201c7548a570af60db42e4817f0d79025600280cd00f610d436e81c305ae02f428580d5001a1254265800b012a1a1c06988490e91034e4f38b651d5200144088a3509ee312c381836d06fe14fc3ef80cb8cfe0fa40ec87cf06590256002800b053e1b0c25e8395090a093c0d58e390129002e350800a816f1b8400040b58e66066411681468167042c19f813c800300140008262815f1c8c26a853d172e010c599844b07ee103c346405388120012000c001000a012636e839a8003001436e8001002a012402987230bd63c7c26a8b33081e185400284d50e46005401a895112c633b41a0885510961d4428685e302fe0f042da81cf00fe068a02cc5a70e46016203fc07f0a5e085a029c0350c2a25444ce89630682148442540498bd6000478f81bf0c2a0124470899c8093005401a8c7e808f0d143794045800a1ccc1778053033e08942fa82810c15000600080078dba0012000c39b000e000430a898318be20e452e8d7a800f0e6c0028001000e18544d889511306220c49e83110c46186c48889ab053e1ccc02288fb0bda38a40de835b0232060410a84d30aea03e2022c04713ea3702003c005076a00041778615136225444c1888318be099408c851309b620e441b899d153a297451a8beb06b2001c192865f04760d0c3f389ab051a1bbc4d487990ca601142fa80570c1608a419040458e660a3410086490926101c0d782a1045a06647018146800301141cd8001041e18544d8896312a2186c1a089ab0bd63c7c024899d14b600143718aef007a23ea024c963199a00c201ec03d172d000602284f70092170c30a89b112a2220c49e80b3107220dc51a87a3000202ba059c0050dc614a478f85ed11f502be1be82a3146a1e8c4338b8314da02ba024c005076a011418d86e3107220dc4208a3f14ba28d43d188070c2a26c44ce8951110624f46d783591702186c68282a31a1a093434886f10092137c05a40af870a165a022c0450735027e17380af02d208945494045800a011404f861512c625441a085eb036a23ec294873c815f14bc10b82db063e101c2158429045e034a04fc0450133012c2f58f1f038604741374087800a1e6439982ef063202163298035080e1b12040c0050a5e085c70a82da808b0e6c2f5804501421b8c41c8a5d00f318546bd4045800a0ed40e1804b1e3e0a7c193807b015a1b8c526883914ba29c478f804b0c2a26740088c5b0e9202f4329850b01aa101c7a8800c8017083425e400180161854607893d1b5e0a8c1be8d0d00020c5c05b40119362267409b813e801f0db46fb4005800a1b32005c381073d002614282ad0019001e2ca83810e0900164e980090d9a001c00580af05ae24cc00282eb0df60a7c399865d01020a2c4958011001e32941b683e507be05240cf83690dae0af2007c00b0df60bac42d862112421b5c3298292800b0014003800b015e003c452865d008a0432007c007001e0772008c3890b05003e399829f001602bc039879703420fc430540078d9a04340058005001e24cc4918927087e0b1c4358007076a271c59e80c1021e1df43f88ec315b9003e08689330c2a249c0058007076a271c21a8923087e0b1c435800b05ae1ac459e8a9d021e188c3f487f1120a2d0c62384fd09f613940f0809d0166183464d8a80800b1b34002800b015e0b5c007826705d6197408684d50a5e1b5c03d82090c06110a007c2e5015d0016366800b015e0adc00383b504e217e403c800f10d624cc163892711da06442bd810f0c421fa414184dd1892152c27680e7013e11d41f680050b9210342f988010f8a07f40af400f80160b5c057827100f20bac003829f0132003c01780851de202f4281850501aa35b2007c00b015e001c175808705ae0a7c04c807b001e03540698011049e070c006409983d6071a007c00f017a142a043c38901ed01ee214842b0c1601ea03cc00b000e02bc64a85310a320432007c007015e003c48e405989aa01fc08b816d13f9002e004800a80a3068439284d50a7a17a470585cd009e16ac207830f11e900462148b8e80171b34086800b0022016413885f9086a137449982c7123e248c2c5859b05aa144c291852706f20dec089404589aa14f40948b9700860bec25c81f71e36015c0ce82be801724cc08682c7001609c426a804500220164358891f01da1374435852f0bf2014410b88ed12362bbc29481ef107220dc51f8a5d146a13b437886ed155611f41a3873480c303541ce82ce80a314bc2d481970196010c2ee805103ee387c08040459266) (ReplayFast.packedGroup 6 0x15fc033806d0002293400880c5076a019c2f38455015a0c9c035800b011205d426d81d7021e1db43828b21062a2be2005c001002210d406980c500ce179c22a84f700f6070c05e80d5092a132c00580bf015200a43a48afb1bee213c2c3836d06fe205429f80cb1595004604d8001800e012c1cd8011010a00c40008015013900060188011010a0e6c0ff804b0dc620e452e801f0e921b8c526883914ba28fc00086350012000c5b086f10dda033423e85fd04961cd200fc031002202141cd86e3149a20e452e8a3f03fe1d2439e86ed0c6a007c12583bb0b362b8c5e285fd0e6900c630a80ec803f3aa40088085073617ac78f804b00ca028c09786e3107229743768653003e00c4024401f800202840308ee3080e177c00640119e3e17ac0258001002206fc02c40118bd6012c14f800101920e6c78f8011006a026400f80690e662d4c08b868706da37dc7544099802217ac00080c91e3e012c04c80690e66045c0d482ca80d30e6c032874914be01a204cc5eb014e0004064804b00ca03d41c48061013206940794011876a0e6c2f5804b00ca00041898071025e00441dd801f00d220e451f8a5d15c61bc4376847d0bed007e00080c900ca0e245e18a7d01cd0046032839b000217ac0258071025e03241da8057026a1374034883914e228fc52e801f16c21bb42fe8010810b019404240cd89ba07ba004c009019a047a038c733021a03240538070823f009c25a8008823b317431e40ed80ca38fa038c0ed053e0c740cf8a9300e104361c58231021901960328f58814b33540524065800e0192002c195000904661238004822f1f6400241138f320012086cc4d0009041e4f68004820b073c00240a5814a0012080c1c9000902b6056800481ff06ac00240c7818e001207cce43000903de715800481eb0d5c00240f3952e0012076ca4b0009039e529800481a70bbc00240cd86aa0012064c34d000903060e58004816f071400240a786020012050c2f1000901e6182800480cb17ac03c8065015e3c7a032c39b00f200540668001007600d4376884f14e2019417f82c103810026146800880f3001c03c4009800a009c00440798bd60e6c78f80a100f2001426a853d0086112c1ff81cf019a029c5b08a3f10722eb2050cf1f00f2028420180cd006318544b1899d0af600c2050c079019a1ac406e80a10ade07a400187ef10b63aa4073829880f30e6c03c8f1e8013023400482010e9d01e60028079060a010c29e84d5172e3ca422583f7051a0d94058887304bd02c6113825e814f00f417b409d8dc6297c3a440799e3e100c03c80cd014615a402480658e92213c5388bac809300140008027013a00040138065066e09fc1998a6f076204140bb86470406191402480b0813b08cc0a7898f0cda063a03cc0cd0ade3d1c1dd8ea9014601e43a48849146a279c1db81b080f30004013806506660db41ce800d080e132c10686bf020a194c2ba8aa880cb0014000833b131e134400080270cda080435f81050d0e15d44434059800a0a7c1a68a59071e1c946db4057800a0d341af4001800a1b74000400f825e050c02c80d8800300040538085000a1b742f58f1f0002029c02b807900ae003c00a80af014e003c2288001016e00d4376884f14e20c1c5b2816b02ba3a444a440579e3e015c007814b0095015e78f804b07360014021800105ae3ca40dc800f00a600547a389c7014e11446cb884f0fd2312404e80570182279a02bc00506ce015c15a80ff0192019448940c1800a003c02989c708a2137400a80a71b2e213c3f484ed07fe1fc40218f4702ca00342658445083a329c1dd40a7800e17ac00286dd014e000407b80d2814f001436e8005001e029c0e4804a814f001400780ad1e3205641478275001901e60538da50c4e2e8a007c0050dba003c025404981e60012007c005001e012436e8078807b00f400240b7870e0b741c84079800208f47554049816e0014007800100f2001402481cf01f101e636e8084809302dc0028049000a003c06086dd00f2213c42487f1146a3aa44b680e78c2a183407a40c1801e0004060800701090306007856f01f1021675582e902f1003e0028049001e02da01fc0050f321ccc0d084890072178410a828d06b60a74181403984520aba007c00500021b7400780e6803700141ad8e351c5635e4143803e801f001436e80850072003c75480050dba0a7c0438f1f16a61a1c30a85451305003e0028039099e001400082d70dba0a7c0438f1f0e661cb436b86870036003c0db401b800a1cb434386d700361ccc04a848501821f643058229012d030619d86ef109228d40838700812b00140228e35012a08a4305401b800a0a7c0d087c9003608541ad4085816e001401c800105ae1b74060807305923c7c14f873309aa1cb408e86d7010a1a1c57e8df70aea0db40db8e0880e7001429981a100e61f24076817b07660d6c26982d9181503e6799800481db001412a87c88183001436e80990071025e0228205012b00140d5809704b501560028733032a0ab201cc00501da02dc00286dd1d52001404a80390dba03dc4e383b50002279c13e81e9021e0eec0bc87e90fe232740708c488073001c2f580050dba279c00286dd1d52001436e8f1f000a025436e80f700020b5c0608039077603e4100805481f316043a4884f03aa)) (q (ReplayFast.packedGroup 6 0x179c1b5808e80130004004802a80070004033806300260034001800b000a1ac40008011149a07d403583130186019c2f3845509ba03ec00e80b901ae045401085910b1e007c011869d03ca37dc38186650cc617f442e86370fd21e9c071872680470044526801f09ba19fc02f86850f420d8c0ae86ed09f2213c42a84050fd21c9c3a884f301d201f200fc0110692007a010c011149a137454f854110ba216c43086650cc61fa43b68a5d0f86321c3a882a5095a33ec60487a1004618ec5b084f30f0e03a4088805b00f9007629780a1042e3b8c13740138022000400685c309ee002c00280c300ce11540048013017e02a41b6811506f60de463f881310b62d7c2cb84a314ea18640ec80d101420b32006c00100220014061800300d603140c680670bce1154358802b025e02fc05480290e92006430b8df718fe21442c383791006216c40f85cf0c7a11cc3b540038002019c0318011149a000400680dd0016001422a86b10316045400980fb007a007400180bf10b6329200ec0790a6613545cb804301f2112c063842915260d94052810280270004008800900250036000806700c6000400880050186019c22a800d022a00ac009c0a90561003600080da801700040338063000215fc00280c300ce179c22a802700d6003405c800b02820222005c001000a009c061857f0016019c0fa806b0042004c036800109aa00740b4400d80020044033800503ea009c03580210026030c2bf800b005e02240188575001a04b45328a890a29003600084d5001a007614681510cde0a6c572400d81420ab412f825b040629f400e800d03da0b4200ec0a102e6007412c403180220004018402f800202840138067000a07d403580210026170c061857f0016115427b809f005e046401a8039051a054433780c105361a1c34d869d040e06142cb81ed0a7e05541d74039813e089c058807504b6080c08d8a92806b00040088005018615fc018cd5908a900860088a4d00021154061857f06e20d042f3827309ba1bc415582a902a2356442788550d361a742c887e90ea202cc33f868502c21e4c1b1840505ea13b4279802101d6090a013c001002229340098455000a030c2bf83710682019c2f380270112136c018816f02e2054c09288490b2a164c3d8885d19da33ec191812106c609b434240318002019c082806c804f00040088013000a030c2bf834100ce179c0c5853302de09cc113806d004b13545cb804308960fdc1b2843304bd007e0c381828027000400280c30afe00ac005c0010022115405480290c8500160008067000a002c009806300020324399845500e21e5c08b802900d60db41c482cb0172006c0d480890b161e14383401b800201b2009c00100ce018c0008a4d0022001426e857f00161ccc03385e708aa029c14f80130112162c417801f0122021c18c81050e5a0364343840700ba02fc0cd86f505560aa43f288490d4622dc3798047068618da009c001014e1374399806708aa004c0b78073003e15d4012872d0dae3824248801a804b000404881431d35007e00084dd00ce179c03b86870e5a01b2009c001053e029c39980670632070c137806c801700445268001000a0ed40338455018a002c18980c909ba00943f288490dda314437886650e3604ec07e400b8002019c00280c508aa15ec00c86350afe13740a98291000229340088455076a031400f809109ba15ec03385e70d620c9c056813f010601ac3f4876d00161d7c6248b6105560aa420280130d46070c33287d701aa0cf424a8456803f00040088a4d00ce2b9c28f87e9027d0066000801108aa02fc0148afa801700040088a4d08aa03142bd80670bce02241b584e3027e2a743f8876d16f601bc28b82a908421a5c35a87dd04ae01045418a7f052900160008067001600140318001001203243998067014e0a7c07b8797022e376c0cf82cb0072185c04886d7158a069c12f821501fd0016000806700c6000422a857f003e02e41be816f00ce179c0fa8005017e02a401480190112049426d881d10ba05c41858d670c7a202c10c821d0436164c12987910faa008462e85fe8033000400f800b00ce01b411387330e5a382410a801a800b0004053801f02de02e4005873300ce179c00280270112136c018806b01b202d405d840700321cb420f809080630004056806c804f1ccc053800500e6089c058805504b6080c60c853a803f0004005806700c60004069803f00ce007c30b80910dae009c04a8485006230e453e808c80631ccc069829f063200fc01c80970019009e36b872d0e66034c14f8319007e044c0228215036e013c07f8a2101ee335c21985d50885007e0008067010201b2005ca4d000200440338455018a002c00f885b03ae297404480570e91007e00080c9003e009c02b8107152a022200fc001002202fc05480290e923294428836d103e0cc41098edc8017000403384550d6215fc00580b902de03ec03180010022293406280670bce10d4056806b025e00c442e885b10be1fa43d3876d14ba201c5f586ed18a238cc00f804d0bfa1b543f184f503c6092424d403180020df40338c4b1a0a1c0c34e860f0ce219cc3f1801f109e214c3f487a7100e343410f80e101ca13d4205849a803f0004008806718a200040088a4d00ce2fac719862c8017000403380630002) (ReplayFast.packedGroup 5 0x4001800701e1000e0038001149a000c228800b0112138c00480050186005405f85ef0152019c067800d015e01ac06c800f0172035c05d8013054e004442787e90f4e1fc439384ed18fa32a451580df080a00ca008c6ed0021004e0ae8010801f000400180090e46033c033800d09aa2ccc207802c801b0004031400b800e004400080050186000c0048723006e15fc1a085a7002a02fc2f780a908a2019c37784dd109205c460f807f003500260038011000229340018451018a005405f85ef01521ac403386ed109e214442987e9103e201c04584dd0c2e002c05c800901120dac3bc8ae10e4e02aa004c001001a019c0048062801b00040088a4d001602e400180150152019c06280050c2e114426e86ed10a6201c42787e9018602fc2f786b100d6003c0c688b70e4e0c22004c001000600540548067018a001430b80910d62114405f80c3001602e427b800d0aea002401b853700f2010c0ab8017016e347c10880c70d72285c457400d802229342f7815d054e0a9426e86ed10a2207c0458853100e21243e0884f102a0cf40ed84530d6a1f342e584250d2a0794308400b80020044001801500ce031400286170122030c05f85ef007615fc0058053011205d4760400b800200445268003002a02a403380c5000a185c22884dd017e1bb4428881f0116214c403884f0fd2030c2f786b100d6003c0c682b3116e09ac24d82510fba1a5433940098002004452680b90dda214440f808b10921f043d685ef0afe05bc0b8834106de1dbc191810b0432087410d8238800b001c0008003002a02fc2f78451000a02242718009036602e40678051037e01ac06880bb03be0b7c0778001017215fc0b78c2305850026000806700c600040018451000a0054067836b02ea022427180bf0bde01640568101024d001611f8003800e000403380630022293400080050186019c001808908aa00242c58019005620bc04884d500160c4c2f3800d0312330457e833b068e0d2442e885b0ca6198c31d87f1024a1f0c5868787181204240498333022205540fd81050761003600080670006022422a80090d0e003406c81f90c1a2df2006c0010006022422a80090b16019c4178091000a030c00c802b001604a407c8a9305a50026000806700c6000422a80050006030c0058009017e02a4014808909b6003403580d902662a7400e80130d090076000801109b62a7405480bf00ce179c3ea8749109e21443f4881f023a2b8a009c01106f21b9a006c001000a030c00580090152000c03384550052185c04880bf001a04a429e822900490036000808909b6))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2458822 : (runProg 6 (evenMask 217) (s2458822,get4 s2458822 0) p2458822).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.H2 := by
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
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z262 := (m.upC 5 0 [13, 37] (by decide))
  have Z263 := (m.upC 5 0 [21, 37] (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z272 := (m.upC 5 1 [7, 21] (by decide))
  have Z277 := (m.upC 5 1 [13, 21] (by decide))
  have Z278 := (m.upC 5 1 [13, 37] (by decide))
  have Z279 := (m.upC 5 1 [21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [4, 7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.pinC 6 0 (by decide))
  have Z282 := (m.pinC 6 1 (by decide))
  have Z286 := (m.upC 6 0 [7, 22] (by decide))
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
  have Z382 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z383 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z385 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z425 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z442 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z450 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z453 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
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
  have Z531 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z533 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z539 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z540 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z543 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z549 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z559 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z562 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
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
  have Z739 := (m.sepC 15 (by decide))
  have Z745 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z766 := (m.upC 15 1 [14, 13, 11] (by decide))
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
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z808 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z809 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z849 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z852 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z866 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z873 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z875 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z876 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z882 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z884 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z886 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z892 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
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
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z983 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z985 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z989 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z994 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1006 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1009 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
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
  have Z1057 := (m.sepC 21 (by decide))
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1065 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1071 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1073 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1074 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1077 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1079 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1086 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1089 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1091 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1093 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1097 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1099 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1100 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1102 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1105 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1110 := (m.sepC 22 (by decide))
  have Z1113 := (m.upC 22 0 [23, 20, 6] (by decide))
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
  have Z1165 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1193 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1194 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1198 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1204 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1207 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1229 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1231 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1232 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1234 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1235 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1306 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1308 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1315 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1316 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1333 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1334 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1336 := (m.upC 26 0 [24, 18, 10] (by decide))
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
  have Z1383 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1384 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1385 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1392 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1393 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1394 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1395 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1398 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1402 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1403 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1404 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1406 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1407 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1408 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1409 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1410 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1411 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1412 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1413 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1415 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1416 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1418 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1419 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1420 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1424 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1429 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1433 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1439 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1440 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1449 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1456 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1462 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1468 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1476 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1477 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1478 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1479 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1480 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1481 := (m.sepC 29 (by decide))
  have Z1483 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1484 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1485 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1490 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1491 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1496 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1497 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1502 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1508 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1509 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1510 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1511 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1512 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1513 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1514 := (m.upC 29 1 [28, 25, 61] (by decide))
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
  have Z1539 := (m.upC 30 0 [31, 26, 22] (by decide))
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
  have Z1582 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1583 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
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
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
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
  have Z1650 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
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
  have Z1725 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1731 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1741 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1743 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1773 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1774 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1783 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1834 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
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
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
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
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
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
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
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
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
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
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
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
  have Z2435 := (m.sepC 47 (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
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
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2584 := (m.upC 49 1 [53, 57, 33] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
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
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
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
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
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
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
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
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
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
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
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
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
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
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3625 := (m.bitC 32 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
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
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 1 0 2 1 (by decide))
  have Z3897 := (m.pairC 1 1 2 0 (by decide))
  have Z3901 := (m.pairC 1 1 7 0 (by decide))
  have Z3906 := (m.pairC 1 1 19 0 (by decide))
  have Z3907 := (m.pairC 1 0 25 0 (by decide))
  have Z3908 := (m.pairC 1 1 25 0 (by decide))
  have Z3910 := (m.pairC 1 1 26 0 (by decide))
  have Z3911 := (m.pairC 1 0 28 0 (by decide))
  have Z3912 := (m.pairC 1 1 28 0 (by decide))
  have Z3913 := (m.pairC 1 0 31 0 (by decide))
  have Z3914 := (m.pairC 1 1 31 0 (by decide))
  have Z3916 := (m.pairC 1 1 35 0 (by decide))
  have Z3919 := (m.pairC 1 0 42 0 (by decide))
  have Z3920 := (m.pairC 1 1 42 0 (by decide))
  have Z3922 := (m.pairC 1 1 44 0 (by decide))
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
  have Z3938 := (m.pairC 1 1 62 0 (by decide))
  have Z3941 := (m.pairC 2 1 7 0 (by decide))
  have Z3946 := (m.pairC 2 1 19 0 (by decide))
  have Z3947 := (m.pairC 2 0 25 0 (by decide))
  have Z3948 := (m.pairC 2 1 25 0 (by decide))
  have Z3950 := (m.pairC 2 1 26 0 (by decide))
  have Z3951 := (m.pairC 2 0 28 0 (by decide))
  have Z3952 := (m.pairC 2 1 28 0 (by decide))
  have Z3953 := (m.pairC 2 0 31 0 (by decide))
  have Z3954 := (m.pairC 2 1 31 0 (by decide))
  have Z3956 := (m.pairC 2 1 35 0 (by decide))
  have Z3959 := (m.pairC 2 0 42 0 (by decide))
  have Z3960 := (m.pairC 2 1 42 0 (by decide))
  have Z3962 := (m.pairC 2 1 44 0 (by decide))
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
  have Z3978 := (m.pairC 2 1 62 0 (by decide))
  have Z3982 := (m.pairC 7 1 19 0 (by decide))
  have Z3983 := (m.pairC 7 0 25 0 (by decide))
  have Z3984 := (m.pairC 7 1 25 0 (by decide))
  have Z3986 := (m.pairC 7 1 26 0 (by decide))
  have Z3987 := (m.pairC 7 0 28 0 (by decide))
  have Z3989 := (m.pairC 7 0 31 0 (by decide))
  have Z3995 := (m.pairC 7 0 42 0 (by decide))
  have Z3998 := (m.pairC 7 1 44 0 (by decide))
  have Z3999 := (m.pairC 7 0 47 0 (by decide))
  have Z4000 := (m.pairC 7 1 47 0 (by decide))
  have Z4001 := (m.pairC 7 0 49 0 (by decide))
  have Z4002 := (m.pairC 7 1 49 0 (by decide))
  have Z4005 := (m.pairC 7 0 52 0 (by decide))
  have Z4007 := (m.pairC 7 0 55 0 (by decide))
  have Z4009 := (m.pairC 7 0 59 0 (by decide))
  have Z4010 := (m.pairC 7 1 59 0 (by decide))
  have Z4011 := (m.pairC 7 0 61 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4019 := (m.pairC 11 0 31 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4024 := (m.pairC 11 0 47 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4035 := (m.pairC 19 0 31 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4038 := (m.pairC 19 0 42 0 (by decide))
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
  have Z4053 := (m.pairC 25 0 42 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4055 := (m.pairC 25 0 47 0 (by decide))
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4064 := (m.pairC 26 0 31 0 (by decide))
  have Z4067 := (m.pairC 26 0 42 0 (by decide))
  have Z4069 := (m.pairC 26 0 47 0 (by decide))
  have Z4070 := (m.pairC 26 0 49 0 (by decide))
  have Z4072 := (m.pairC 26 0 52 0 (by decide))
  have Z4073 := (m.pairC 26 0 55 0 (by decide))
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
  have Z4077 := (m.pairC 28 0 31 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4090 := (m.pairC 31 0 35 0 (by decide))
  have Z4092 := (m.pairC 31 0 42 0 (by decide))
  have Z4094 := (m.pairC 31 0 47 0 (by decide))
  have Z4095 := (m.pairC 31 0 49 0 (by decide))
  have Z4097 := (m.pairC 31 0 52 0 (by decide))
  have Z4098 := (m.pairC 31 0 55 0 (by decide))
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4101 := (m.pairC 31 0 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4140 := (m.pairC 47 0 49 0 (by decide))
  have Z4142 := (m.pairC 47 0 52 0 (by decide))
  have Z4143 := (m.pairC 47 0 55 0 (by decide))
  have Z4144 := (m.pairC 47 0 59 0 (by decide))
  have Z4145 := (m.pairC 47 0 61 0 (by decide))
  have Z4146 := (m.pairC 47 0 62 0 (by decide))
  have Z4148 := (m.pairC 49 0 52 0 (by decide))
  have Z4149 := (m.pairC 49 0 55 0 (by decide))
  have Z4150 := (m.pairC 49 0 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 0 62 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4159 := (m.pairC 52 0 59 0 (by decide))
  have Z4160 := (m.pairC 52 0 61 0 (by decide))
  have Z4161 := (m.pairC 52 0 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h26 h42 h46 h51 h52 h58 h59 h61 h64 h115 h122
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := posOk (f:=f) (i:=51) ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mpr h51)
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
  have good : Claims4 f s2458822 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),Z3758,(R u1 Z15 1),(R u1 Z15 1)⟩,Z988,(R u42 Z1695 42),(R u122 Z2584 122)⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3924,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,(R u71 Z1152 71),(R u70 Z1938 70),Z2803⟩,⟨⟨Z575,Z4030,Z575,Z575⟩,Z1412,Z2214,(R (R (R Z3232 u59 59) u61 61) u64 64)⟩,⟨⟨Z745,Z4124,Z745,Z745⟩,Z1550,Z2388,Z3441⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3810,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,(R Z1027 u5 5),(R u51 Z1760 51),(R u52 (R u51 Z2655 51) 52)⟩,⟨⟨(R u42 Z434 42),Z3950,(R u42 Z434 42),(R u42 Z434 42)⟩,Z1210,(R u7 Z1974 7),Z2835⟩,⟨⟨Z619,(R Z4051 u26 26),Z619,Z619⟩,Z1449,(R u42 Z2235 42),Z3296⟩,⟨⟨Z784,Z4143,Z784,Z784⟩,Z1575,Z2411,Z3550⟩⟩,⟨⟨⟨Z164,Z3863,Z164,Z164⟩,(R u6 Z1067 6),Z1836,(R Z2726 u61 61)⟩,⟨⟨Z495,Z3973,Z495,Z495⟩,(R Z1345 u59 59),Z2016,(R Z2907 u116 116)⟩,⟨⟨(R u70 Z664 70),Z4073,(R u70 Z664 70),(R u70 Z664 70)⟩,Z1485,(R Z2271 u106 106),Z3320⟩,⟨⟨Z858,Z4166,Z858,Z858⟩,(R Z1610 u64 64),Z2433,Z3620⟩⟩,⟨⟨⟨(R u71 Z301 71),Z3886,(R u71 Z301 71),(R u71 Z301 71)⟩,Z1105,Z1886,Z2768⟩,⟨⟨Z530,Z4002,Z530,Z530⟩,Z1384,(R u57 (R u42 Z2074 42) 57),(R u52 Z3072 52)⟩,⟨⟨(R u7 Z701 7),Z4094,(R u7 Z701 7),(R u7 Z701 7)⟩,Z1523,Z2357,Z3378⟩,⟨(R u51 Z911 51),Z1636,Z2485,Z3691⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3763,(R u65 Z22 65),(R u65 Z22 65)⟩,(R Z999 u116 116),(R u42 Z1707 42),(R u52 (R u51 Z2595 51) 52)⟩,⟨⟨(R u1 Z373 1),Z3930,(R u1 Z373 1),(R u1 Z373 1)⟩,Z1158,(R u70 Z1946 70),(R u51 Z2807 51)⟩,⟨⟨Z580,Z4035,Z580,Z580⟩,Z1418,(R Z2221 u123 123),Z3246⟩,⟨⟨Z752,Z4129,Z752,Z752⟩,Z1561,Z2393,Z3458⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3833,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,Z1037,Z1774,(R u52 Z2659 52)⟩,⟨⟨Z459,Z3954,Z459,Z459⟩,(R u57 Z1234 57),(R u71 Z1988 71),Z2846⟩,⟨⟨(R Z628 u69 69),(R Z4056 u26 26),(R Z628 u69 69),(R Z628 u69 69)⟩,(R Z1454 u61 61),(R u42 Z2239 42),Z3301⟩,⟨⟨Z790,Z4148,Z790,Z790⟩,Z1581,Z2415,Z3579⟩⟩,⟨⟨⟨(R u6 Z262 6),Z3873,(R u6 Z262 6),(R u6 Z262 6)⟩,(R u6 Z1074 6),(R Z1850 u116 116),(R (R Z2747 u113 113) u125 125)⟩,⟨⟨Z506,Z3978,Z506,Z506⟩,Z1354,Z2042,(R Z2911 u116 116)⟩,⟨⟨(R u70 Z673 70),Z4077,(R u70 Z673 70),(R u70 Z673 70)⟩,Z1497,Z2276,Z3328⟩,⟨Z876,Z1616,(R (R Z2458 u46 46) u64 64),Z3635⟩⟩,⟨⟨⟨(R u71 Z309 71),Z3906,(R u71 Z309 71),(R u71 Z309 71)⟩,(R u7 Z1122 7),Z1895,Z2780⟩,⟨⟨Z540,Z4010,Z540,Z540⟩,Z1394,(R u57 Z2081 57),(R (R Z3103 u116 116) u123 123)⟩,⟨⟨(R u71 Z714 71),Z4099,(R u71 Z714 71),(R u71 Z714 71)⟩,Z1532,Z2365,Z3385⟩,⟨Z925,Z1640,(R u57 Z2493 57),Z3710⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3784,(R u65 Z27 65),(R u65 Z27 65)⟩,(R Z1003 u116 116),Z1722,(R (R u51 Z2620 51) u59 59)⟩,⟨⟨(R u1 Z383 1),Z3934,(R u1 Z383 1),(R u1 Z383 1)⟩,Z1193,(R u70 Z1951 70),(R u51 Z2817 51)⟩,⟨⟨(R Z601 u5 5),Z4041,(R Z601 u5 5),(R Z601 u5 5)⟩,Z1424,(R u42 Z2225 42),(R (R Z3259 u123 123) u125 125)⟩,⟨⟨Z766,Z4133,Z766,Z766⟩,Z1565,Z2398,Z3489⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3840,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z1045,(R Z1797 u115 115),(R u52 Z2664 52)⟩,⟨⟨(R Z473 u106 106),Z3962,(R Z473 u106 106),(R Z473 u106 106)⟩,Z1312,(R u71 Z1997 71),Z2859⟩,⟨⟨(R u6 Z635 6),(R Z4061 u26 26),(R u6 Z635 6),(R u6 Z635 6)⟩,(R (R Z1476 u89 89) u125 125),Z2255,Z3309⟩,⟨⟨(R u1 Z809 1),Z4152,(R u1 Z809 1),(R u1 Z809 1)⟩,Z1585,Z2420,Z3593⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3877,(R u70 Z277 70),(R u70 Z277 70)⟩,(R u70 Z1089 70),Z1866,(R (R Z2752 u113 113) u125 125)⟩,⟨⟨Z513,Z3986,Z513,Z513⟩,(R (R Z1372 u89 89) u123 123),Z2049,(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61)⟩,⟨⟨(R u70 Z679 70),Z4083,(R u70 Z679 70),(R u70 Z679 70)⟩,Z1510,(R (R Z2301 u46 46) u61 61),Z3339⟩,⟨Z892,Z1623,Z2470,Z3651⟩⟩,⟨⟨⟨(R u71 Z313 71),Z3911,(R u71 Z313 71),(R u71 Z313 71)⟩,(R u7 Z1129 7),Z1905,Z2784⟩,⟨⟨Z554,Z4018,Z554,Z554⟩,Z1403,(R (R u42 Z2141 42) u58 58),(R (R (R (R Z3181 u46 46) u58 58) u61 61) u64 64)⟩,⟨⟨(R u71 Z723 71),Z4105,(R u71 Z723 71),(R u71 Z723 71)⟩,Z1538,(R Z2380 u106 106),Z3412⟩,⟨(R Z947 u115 115),(R u1 Z1653 1),(R u57 (R u51 Z2502 51) 57),Z3719⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3801,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z1013,(R Z1743 u106 106),(R u52 (R u51 Z2651 51) 52)⟩,⟨⟨(R u65 Z405 65),Z3941,(R u65 Z405 65),(R u65 Z405 65)⟩,Z1200,(R u7 Z1965 7),Z2821⟩,⟨⟨Z612,Z4046,Z612,Z612⟩,Z1433,Z2229,Z3292⟩,⟨⟨Z775,Z4138,Z775,Z775⟩,Z1570,Z2406,Z3519⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3859,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R Z1054 u69 69),Z1826,Z2706⟩,⟨⟨Z481,Z3969,Z481,Z481⟩,Z1333,(R u71 Z2003 71),Z2894⟩,⟨⟨(R u6 Z647 6),Z4067,(R u6 Z647 6),(R u6 Z647 6)⟩,(R (R Z1480 u89 89) u125 125),Z2259,Z3316⟩,⟨⟨(R u65 Z830 65),Z4161,(R u65 Z830 65),(R u65 Z830 65)⟩,Z1590,Z2425,Z3610⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3881,(R u7 Z286 7),(R u7 Z286 7)⟩,(R u70 Z1099 70),Z1880,Z2761⟩,⟨⟨Z522,Z3998,Z522,Z522⟩,Z1380,Z2061,(R u122 (R u121 Z2977 121) 122)⟩,⟨⟨(R u7 Z694 7),Z4088,(R u7 Z694 7),(R u7 Z694 7)⟩,Z1514,(R Z2324 u105 105),Z3372⟩,⟨Z898,Z1629,Z2480,Z3666⟩⟩,⟨⟨⟨(R u7 (R u6 Z318 6) 7),Z3916,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,(R u71 Z1144 71),(R u6 Z1918 6),Z2791⟩,⟨⟨Z562,Z4024,Z562,Z562⟩,Z1408,Z2188,(R u122 Z3196 122)⟩,⟨⟨(R u71 Z730 71),Z4110,(R u71 Z730 71),(R u71 Z730 71)⟩,Z1543,Z2384,Z3425⟩,⟨Z979,(R u65 Z1673 65),Z2541,Z3737⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z3759,(R u1 Z16 1),(R u1 Z16 1)⟩,Z989,(R u42 Z1698 42),Z2586⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3925,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,(R u71 Z1153 71),(R u70 Z1940 70),Z2804⟩,⟨⟨Z577,Z4031,Z577,Z577⟩,Z1413,(R (R Z2217 u105 105) u123 123),(R (R (R Z3233 u59 59) u61 61) u64 64)⟩,⟨⟨Z746,Z4125,Z746,Z746⟩,Z1552,Z2389,Z3443⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3817,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,Z1032,(R u51 Z1763 51),(R u52 (R u51 Z2656 51) 52)⟩,⟨⟨(R Z442 u26 26),Z3951,(R Z442 u26 26),(R Z442 u26 26)⟩,(R u57 Z1229 57),(R u7 Z1976 7),Z2836⟩,⟨⟨Z622,(R Z4053 u26 26),Z622,Z622⟩,(R Z1450 u61 61),(R u42 Z2236 42),Z3298⟩,⟨⟨Z786,Z4144,Z786,Z786⟩,Z1576,Z2412,Z3572⟩⟩,⟨⟨⟨Z187,Z3864,Z187,Z187⟩,(R u6 Z1069 6),(R Z1846 u116 116),Z2729⟩,⟨⟨Z496,Z3974,Z496,Z496⟩,(R Z1346 u59 59),Z2022,(R Z2908 u116 116)⟩,⟨⟨(R u70 Z667 70),Z4074,(R u70 Z667 70),(R u70 Z667 70)⟩,Z1490,(R Z2272 u106 106),Z3321⟩,⟨⟨(R Z866 u26 26),Z4167,(R Z866 u26 26),(R Z866 u26 26)⟩,(R Z1611 u64 64),Z2435,Z3625⟩⟩,⟨⟨⟨(R u71 Z302 71),Z3896,(R u71 Z302 71),(R u71 Z302 71)⟩,Z1110,Z1889,Z2770⟩,⟨⟨Z531,Z4005,Z531,Z531⟩,Z1385,(R u57 Z2076 57),(R (R (R Z3075 u58 58) u59 59) u64 64)⟩,⟨⟨(R u7 Z703 7),Z4095,(R u7 Z703 7),(R u7 Z703 7)⟩,Z1529,Z2358,Z3380⟩,⟨(R u51 Z913 51),Z1637,Z2486,Z3696⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3775,(R u65 Z23 65),(R u65 Z23 65)⟩,(R Z1000 u116 116),(R u42 Z1710 42),(R u52 (R u51 Z2597 51) 52)⟩,⟨⟨(R u1 Z376 1),Z3931,(R u1 Z376 1),(R u1 Z376 1)⟩,Z1163,(R u70 Z1947 70),Z2808⟩,⟨⟨Z590,Z4036,Z590,Z590⟩,Z1419,(R (R Z2222 u105 105) u123 123),Z3247⟩,⟨⟨Z755,Z4130,Z755,Z755⟩,Z1562,Z2394,Z3469⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3835,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,Z1039,Z1777,(R u52 Z2660 52)⟩,⟨⟨(R Z469 u106 106),Z3956,(R Z469 u106 106),(R Z469 u106 106)⟩,(R u57 Z1235 57),(R u71 Z1991 71),Z2847⟩,⟨⟨(R Z630 u69 69),(R Z4058 u26 26),(R Z630 u69 69),(R Z630 u69 69)⟩,Z1456,Z2240,Z3305⟩,⟨⟨Z792,Z4149,Z792,Z792⟩,Z1582,Z2416,Z3582⟩⟩,⟨⟨⟨(R u6 Z263 6),Z3874,(R u6 Z263 6),(R u6 Z263 6)⟩,(R u6 Z1077 6),(R Z1851 u116 116),(R (R Z2748 u113 113) u125 125)⟩,⟨⟨Z507,Z3982,Z507,Z507⟩,Z1365,Z2043,(R u57 Z2926 57)⟩,⟨⟨(R u70 Z674 70),Z4078,(R u70 Z674 70),(R u70 Z674 70)⟩,(R Z1502 u26 26),(R (R Z2297 u46 46) u61 61),Z3331⟩,⟨Z882,Z1617,(R (R Z2459 u46 46) u64 64),Z3641⟩⟩,⟨⟨⟨(R u71 Z310 71),(R Z3907 u26 26),(R u71 Z310 71),(R u71 Z310 71)⟩,(R u7 Z1124 7),(R Z1900 u69 69),Z2781⟩,⟨⟨Z543,Z4011,Z543,Z543⟩,Z1395,(R u57 Z2083 57),Z3158⟩,⟨⟨(R u71 Z717 71),Z4100,(R u71 Z717 71),(R u71 Z717 71)⟩,Z1533,Z2371,Z3386⟩,⟨Z926,(R u1 Z1644 1),(R u57 Z2496 57),Z3713⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3786,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1004,Z1725,(R u52 (R u51 Z2648 51) 52)⟩,⟨⟨(R u1 Z385 1),Z3935,(R u1 Z385 1),(R u1 Z385 1)⟩,Z1194,Z1952,(R u51 Z2818 51)⟩,⟨⟨(R Z602 u5 5),Z4043,(R Z602 u5 5),(R Z602 u5 5)⟩,Z1428,(R u42 Z2226 42),(R (R Z3260 u123 123) u125 125)⟩,⟨⟨Z769,Z4135,Z769,Z769⟩,Z1566,Z2399,Z3491⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3841,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z1048,(R Z1798 u115 115),(R u52 Z2665 52)⟩,⟨⟨Z474,Z3964,Z474,Z474⟩,(R u122 Z1315 122),(R u71 Z1999 71),Z2887⟩,⟨⟨(R u6 Z638 6),(R Z4062 u26 26),(R u6 Z638 6),(R u6 Z638 6)⟩,(R (R Z1477 u89 89) u125 125),Z2256,Z3310⟩,⟨⟨Z814,Z4158,Z814,Z814⟩,Z1586,Z2421,Z3596⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3878,(R u70 Z278 70),(R u70 Z278 70)⟩,(R u70 Z1091 70),Z1869,Z2753⟩,⟨⟨Z516,Z3987,Z516,Z516⟩,(R Z1373 u123 123),Z2051,(R u122 (R u121 Z2973 121) 122)⟩,⟨⟨Z682,Z4085,Z682,Z682⟩,Z1511,Z2311,Z3341⟩,⟨Z894,Z1624,Z2473,Z3661⟩⟩,⟨⟨⟨(R u71 (R Z314 u69 69) 71),Z3912,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,(R u7 Z1130 7),(R u6 Z1909 6),Z2785⟩,⟨⟨Z557,Z4019,Z557,Z557⟩,Z1404,(R (R (R u42 Z2142 42) u46 46) u58 58),(R (R (R Z3183 u46 46) u58 58) u61 61)⟩,⟨⟨(R u71 Z726 71),Z4106,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1539,(R Z2381 u106 106),Z3413⟩,⟨(R Z950 u115 115),(R u1 Z1659 1),(R u57 (R u51 Z2503 51) 57),Z3722⟩⟩⟩,⟨⟨⟨⟨Z35,Z3803,Z35,Z35⟩,Z1019,(R Z1744 u106 106),(R u52 (R u51 Z2652 51) 52)⟩,⟨⟨(R (R Z417 u89 89) u105 105),Z3946,(R (R Z417 u89 89) u105 105),(R (R Z417 u89 89) u105 105)⟩,Z1202,(R u7 Z1967 7),(R u51 Z2823 51)⟩,⟨⟨Z613,(R Z4048 u26 26),Z613,Z613⟩,Z1434,Z2230,Z3293⟩,⟨⟨Z777,Z4139,Z777,Z777⟩,Z1571,Z2408,Z3524⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3860,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z1057,Z1827,Z2713⟩,⟨⟨Z484,Z3970,Z484,Z484⟩,Z1334,(R u71 Z2004 71),Z2899⟩,⟨⟨(R u6 Z650 6),Z4069,(R u6 Z650 6),(R u6 Z650 6)⟩,Z1481,Z2266,Z3317⟩,⟨⟨(R (R Z840 u89 89) u113 113),Z4162,(R (R Z840 u89 89) u113 113),(R (R Z840 u89 89) u113 113)⟩,Z1593,Z2427,Z3613⟩⟩,⟨⟨⟨(R u7 Z295 7),Z3882,(R u7 Z295 7),(R u7 Z295 7)⟩,(R u70 Z1100 70),Z1881,Z2762⟩,⟨⟨Z526,Z3999,Z526,Z526⟩,Z1381,(R u57 (R u42 Z2067 42) 57),(R u122 (R u121 Z2979 121) 122)⟩,⟨⟨(R u7 Z695 7),Z4089,(R u7 Z695 7),(R u7 Z695 7)⟩,Z1518,(R (R Z2325 u105 105) u125 125),Z3373⟩,⟨Z900,Z1632,Z2482,Z3670⟩⟩,⟨⟨⟨(R u7 (R u6 Z319 6) 7),Z3919,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,(R u71 Z1146 71),(R u6 Z1921 6),Z2792⟩,⟨⟨Z563,Z4025,Z563,Z563⟩,Z1409,(R Z2191 u59 59),Z3198⟩,⟨⟨(R u71 Z732 71),Z4111,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1544,Z2385,Z3427⟩,⟨Z980,(R u65 Z1679 65),Z2547,Z3739⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3760,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z994,(R u42 Z1701 42),(R u122 Z2587 122)⟩,⟨⟨Z368,Z3926,Z368,Z368⟩,(R u71 Z1155 71),(R u70 Z1941 70),Z2805⟩,⟨⟨Z578,(R Z4032 u26 26),Z578,Z578⟩,Z1415,(R (R Z2219 u105 105) u123 123),(R (R (R Z3234 u59 59) u61 61) u64 64)⟩,⟨⟨Z749,Z4127,Z749,Z749⟩,Z1553,Z2390,Z3445⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3823,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,Z1034,Z1768,(R u52 (R u51 Z2657 51) 52)⟩,⟨⟨Z450,Z3952,Z450,Z450⟩,(R u57 Z1231 57),(R u7 Z1977 7),Z2840⟩,⟨⟨Z625,(R Z4054 u26 26),Z625,Z625⟩,(R Z1451 u61 61),(R u42 Z2237 42),Z3299⟩,⟨⟨Z787,Z4145,Z787,Z787⟩,Z1578,Z2413,Z3574⟩⟩,⟨⟨⟨Z188,Z3866,Z188,Z188⟩,(R u6 Z1071 6),(R Z1848 u116 116),Z2736⟩,⟨⟨Z503,Z3975,Z503,Z503⟩,(R Z1347 u59 59),Z2034,Z2909⟩,⟨⟨(R u70 Z668 70),Z4075,(R u70 Z668 70),(R u70 Z668 70)⟩,Z1491,(R Z2273 u106 106),Z3323⟩,⟨Z873,(R Z1612 u64 64),Z2442,Z3632⟩⟩,⟨⟨⟨(R u71 Z303 71),Z3897,(R u71 Z303 71),(R u71 Z303 71)⟩,(R u7 Z1113 7),Z1890,Z2771⟩,⟨⟨Z533,Z4007,Z533,Z533⟩,Z1392,(R u57 Z2078 57),(R u122 Z3091 122)⟩,⟨⟨(R u7 Z704 7),Z4097,(R u7 Z704 7),(R u7 Z704 7)⟩,Z1530,Z2359,Z3382⟩,⟨(R u51 Z916 51),Z1638,Z2487,Z3707⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3776,(R u65 Z25 65),(R u65 Z25 65)⟩,(R Z1001 u116 116),Z1716,(R u52 (R u51 Z2600 51) 52)⟩,⟨⟨(R u1 Z379 1),Z3932,(R u1 Z379 1),(R u1 Z379 1)⟩,Z1165,(R u70 Z1949 70),(R u51 Z2811 51)⟩,⟨⟨Z596,Z4038,Z596,Z596⟩,Z1420,Z2223,Z3257⟩,⟨⟨Z758,Z4131,Z758,Z758⟩,Z1563,Z2395,Z3472⟩⟩,⟨⟨⟨Z88,Z3837,Z88,Z88⟩,Z1041,Z1783,(R u52 Z2661 52)⟩,⟨⟨(R Z471 u106 106),Z3959,(R Z471 u106 106),(R Z471 u106 106)⟩,Z1306,(R u71 Z1993 71),(R Z2855 u115 115)⟩,⟨⟨(R Z632 u69 69),(R Z4059 u26 26),(R Z632 u69 69),(R Z632 u69 69)⟩,Z1462,Z2242,Z3307⟩,⟨⟨(R u1 Z804 1),Z4150,(R u1 Z804 1),(R u1 Z804 1)⟩,Z1583,Z2418,Z3589⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3875,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,Z1079,Z1852,(R Z2750 u125 125)⟩,⟨⟨Z510,(R Z3983 u26 26),Z510,Z510⟩,(R (R Z1370 u89 89) u123 123),Z2045,(R u57 Z2927 57)⟩,⟨⟨(R u70 Z676 70),Z4080,(R u70 Z676 70),(R u70 Z676 70)⟩,Z1508,(R (R Z2299 u46 46) u61 61),Z3333⟩,⟨Z884,Z1618,(R Z2460 u64 64),Z3644⟩⟩,⟨⟨⟨(R u71 Z311 71),(R Z3908 u26 26),(R u71 Z311 71),(R u71 Z311 71)⟩,(R u7 Z1126 7),(R Z1901 u69 69),Z2782⟩,⟨⟨Z549,(R Z4016 u26 26),Z549,Z549⟩,(R Z1398 u26 26),(R (R (R u42 Z2138 42) u46 46) u58 58),(R (R (R (R Z3179 u46 46) u58 58) u61 61) u64 64)⟩,⟨⟨(R u71 Z720 71),Z4101,(R u71 Z720 71),(R u71 Z720 71)⟩,Z1534,(R Z2376 u106 106),Z3388⟩,⟨Z929,(R u1 Z1647 1),(R u57 Z2497 57),Z3716⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3787,(R u65 Z32 65),(R u65 Z32 65)⟩,Z1006,Z1731,(R u52 (R u51 Z2649 51) 52)⟩,⟨⟨(R u65 Z396 65),Z3936,(R u65 Z396 65),(R u65 Z396 65)⟩,Z1196,Z1958,(R u51 Z2819 51)⟩,⟨⟨Z609,Z4044,Z609,Z609⟩,Z1429,(R u42 Z2227 42),(R Z3261 u125 125)⟩,⟨⟨Z771,Z4136,Z771,Z771⟩,Z1567,Z2401,Z3501⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3854,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R Z1051 u69 69),Z1799,Z2700⟩,⟨⟨Z477,Z3965,Z477,Z477⟩,(R Z1316 u89 89),(R u71 Z2000 71),Z2888⟩,⟨⟨(R u6 Z641 6),Z4063,(R u6 Z641 6),(R u6 Z641 6)⟩,(R Z1478 u125 125),Z2257,Z3311⟩,⟨⟨(R u65 Z821 65),Z4159,(R u65 Z821 65),(R u65 Z821 65)⟩,Z1587,Z2422,Z3598⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3879,(R u70 Z279 70),(R u70 Z279 70)⟩,(R u70 Z1093 70),(R Z1874 u5 5),Z2755⟩,⟨⟨Z519,Z3989,Z519,Z519⟩,(R (R Z1374 u89 89) u123 123),Z2054,(R u122 (R u121 Z2974 121) 122)⟩,⟨⟨Z686,Z4086,Z686,Z686⟩,Z1512,Z2317,Z3351⟩,⟨Z896,Z1626,Z2474,Z3663⟩⟩,⟨⟨⟨(R u7 (R u6 Z316 6) 7),Z3913,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,(R u71 Z1139 71),(R u6 Z1912 6),Z2786⟩,⟨⟨Z559,Z4020,Z559,Z559⟩,Z1406,(R (R (R u42 Z2143 42) u46 46) u58 58),(R (R (R Z3184 u46 46) u58 58) u64 64)⟩,⟨⟨(R u71 Z727 71),Z4108,(R u71 Z727 71),(R u71 Z727 71)⟩,Z1540,Z2382,Z3415⟩,⟨Z951,Z1661,(R u57 Z2505 57),Z3733⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3805,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,Z1022,Z1746,(R u52 (R u51 Z2653 51) 52)⟩,⟨⟨Z421,(R Z3947 u26 26),Z421,Z421⟩,Z1204,(R u7 Z1968 7),(R u51 Z2824 51)⟩,⟨⟨Z616,(R Z4049 u26 26),Z616,Z616⟩,Z1439,Z2233,Z3294⟩,⟨⟨Z778,Z4140,Z778,Z778⟩,Z1572,Z2409,Z3531⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3861,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R u6 Z1060 6),Z1830,(R Z2721 u61 61)⟩,⟨⟨Z490,Z3971,Z490,Z490⟩,Z1336,Z2005,Z2900⟩,⟨⟨(R Z656 u46 46),Z4070,(R Z656 u46 46),(R Z656 u46 46)⟩,Z1483,Z2267,Z3318⟩,⟨⟨Z849,Z4163,Z849,Z849⟩,Z1599,Z2430,Z3615⟩⟩,⟨⟨⟨(R u7 Z297 7),Z3883,(R u7 Z297 7),(R u7 Z297 7)⟩,(R u70 Z1102 70),Z1883,Z2764⟩,⟨⟨Z527,Z4000,Z527,Z527⟩,Z1382,(R u57 (R u42 Z2070 42) 57),(R u122 (R u121 Z2981 121) 122)⟩,⟨⟨(R u7 Z697 7),Z4090,(R u7 Z697 7),(R u7 Z697 7)⟩,Z1519,(R (R Z2327 u105 105) u125 125),Z3375⟩,⟨Z903,Z1634,Z2483,Z3689⟩⟩,⟨⟨⟨(R u71 (R u70 Z342 70) 71),Z3920,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,(R u71 Z1148 71),(R u6 Z1924 6),Z2793⟩,⟨⟨Z566,Z4027,Z566,Z566⟩,Z1410,(R Z2193 u59 59),(R u122 Z3201 122)⟩,⟨⟨Z735,Z4112,Z735,Z735⟩,Z1547,Z2386,Z3434⟩,⟨Z983,(R (R Z1687 u105 105) u113 113),(R u52 Z2553 52),Z3756⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3762,(R u65 Z21 65),(R u65 Z21 65)⟩,Z998,(R u42 Z1704 42),(R (R Z2590 u113 113) u116 116)⟩,⟨⟨(R u1 Z370 1),Z3929,(R u1 Z370 1),(R u1 Z370 1)⟩,(R u71 Z1156 71),(R u70 Z1944 70),Z2806⟩,⟨⟨Z579,Z4034,Z579,Z579⟩,Z1416,(R (R Z2220 u105 105) u123 123),(R (R Z3237 u59 59) u61 61)⟩,⟨⟨Z751,Z4128,Z751,Z751⟩,Z1555,Z2392,Z3446⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3830,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,Z1035,Z1773,(R u52 Z2658 52)⟩,⟨⟨Z453,Z3953,Z453,Z453⟩,(R u57 Z1232 57),(R u7 Z1978 7),Z2841⟩,⟨⟨(R Z627 u69 69),(R Z4055 u26 26),(R Z627 u69 69),(R Z627 u69 69)⟩,(R Z1452 u61 61),(R u42 Z2238 42),Z3300⟩,⟨⟨Z789,Z4146,Z789,Z789⟩,Z1579,Z2414,Z3575⟩⟩,⟨⟨⟨Z189,Z3868,Z189,Z189⟩,(R u6 Z1073 6),(R Z1849 u116 116),Z2742⟩,⟨⟨Z504,Z3976,Z504,Z504⟩,(R Z1348 u59 59),Z2038,(R Z2910 u116 116)⟩,⟨⟨(R u70 Z670 70),Z4076,(R u70 Z670 70),(R u70 Z670 70)⟩,Z1496,(R Z2275 u106 106),Z3327⟩,⟨Z875,(R Z1613 u64 64),(R (R Z2456 u46 46) u64 64),Z3633⟩⟩,⟨⟨⟨(R u71 Z308 71),Z3901,(R u71 Z308 71),(R u71 Z308 71)⟩,(R u7 Z1120 7),Z1892,Z2776⟩,⟨⟨Z539,Z4009,Z539,Z539⟩,Z1393,(R u57 Z2080 57),(R u122 Z3094 122)⟩,⟨⟨(R u7 Z706 7),Z4098,(R u7 Z706 7),(R u7 Z706 7)⟩,Z1531,Z2363,Z3384⟩,⟨Z919,Z1639,(R u57 (R u51 Z2490 51) 57),Z3708⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3778,(R u65 Z26 65),(R u65 Z26 65)⟩,(R Z1002 u116 116),Z1720,(R u52 (R u51 Z2601 51) 52)⟩,⟨⟨(R u1 Z382 1),Z3933,(R u1 Z382 1),(R u1 Z382 1)⟩,Z1186,(R u70 Z1950 70),Z2815⟩,⟨⟨Z599,Z4040,Z599,Z599⟩,Z1421,(R u42 Z2224 42),(R (R Z3258 u123 123) u125 125)⟩,⟨⟨Z760,Z4132,Z760,Z760⟩,Z1564,Z2396,Z3477⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3839,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z1043,(R Z1795 u115 115),(R u52 Z2663 52)⟩,⟨⟨(R Z472 u106 106),Z3960,(R Z472 u106 106),(R Z472 u106 106)⟩,(R u122 Z1308 122),(R u71 Z1994 71),(R Z2858 u115 115)⟩,⟨⟨Z633,(R Z4060 u26 26),Z633,Z633⟩,Z1468,Z2254,Z3308⟩,⟨⟨(R u1 Z808 1),Z4151,(R u1 Z808 1),(R u1 Z808 1)⟩,Z1584,Z2419,Z3591⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3876,(R u70 Z272 70),(R u70 Z272 70)⟩,(R u70 Z1086 70),Z1860,(R (R Z2751 u113 113) u125 125)⟩,⟨⟨Z512,(R Z3984 u26 26),Z512,Z512⟩,(R (R Z1371 u89 89) u123 123),Z2048,(R u57 Z2928 57)⟩,⟨⟨(R u70 Z677 70),Z4082,(R u70 Z677 70),(R u70 Z677 70)⟩,Z1509,(R (R Z2300 u46 46) u61 61),Z3337⟩,⟨Z886,Z1622,(R (R Z2461 u46 46) u64 64),Z3645⟩⟩,⟨⟨⟨(R u71 Z312 71),Z3910,(R u71 Z312 71),(R u71 Z312 71)⟩,(R u7 Z1127 7),(R Z1902 u69 69),Z2783⟩,⟨⟨Z552,Z4017,Z552,Z552⟩,Z1402,(R (R (R u42 Z2140 42) u46 46) u58 58),(R (R (R Z3180 u58 58) u61 61) u64 64)⟩,⟨⟨(R u71 Z721 71),Z4103,(R u71 Z721 71),(R u71 Z721 71)⟩,Z1535,(R Z2378 u106 106),Z3390⟩,⟨Z935,(R u1 Z1650 1),(R u57 (R u51 Z2499 51) 57),Z3718⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3789,(R u65 Z33 65),(R u65 Z33 65)⟩,Z1009,(R Z1741 u106 106),(R u52 (R u51 Z2650 51) 52)⟩,⟨⟨(R u65 Z399 65),Z3938,(R u65 Z399 65),(R u65 Z399 65)⟩,Z1198,(R u7 Z1962 7),Z2820⟩,⟨⟨Z610,Z4045,Z610,Z610⟩,Z1431,Z2228,(R (R Z3263 u123 123) u125 125)⟩,⟨⟨Z772,Z4137,Z772,Z772⟩,Z1569,Z2404,Z3517⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3858,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R Z1053 u69 69),Z1800,Z2701⟩,⟨⟨Z480,Z3966,Z480,Z480⟩,Z1322,(R u71 Z2002 71),Z2893⟩,⟨⟨(R u6 Z644 6),Z4064,(R u6 Z644 6),(R u6 Z644 6)⟩,(R (R Z1479 u89 89) u125 125),Z2258,Z3313⟩,⟨⟨(R u65 Z824 65),Z4160,(R u65 Z824 65),(R u65 Z824 65)⟩,Z1588,Z2424,Z3602⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3880,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,(R u70 Z1097 70),(R Z1875 u5 5),Z2758⟩,⟨⟨Z521,Z3995,Z521,Z521⟩,Z1375,Z2059,(R u122 (R u121 Z2976 121) 122)⟩,⟨⟨(R u7 Z691 7),Z4087,(R u7 Z691 7),(R u7 Z691 7)⟩,Z1513,(R (R Z2323 u105 105) u125 125),Z3359⟩,⟨Z897,Z1627,Z2476,Z3665⟩⟩,⟨⟨⟨(R u7 (R u6 Z317 6) 7),Z3914,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,(R u71 Z1142 71),(R u6 Z1915 6),Z2790⟩,⟨⟨Z560,Z4022,Z560,Z560⟩,Z1407,Z2170,(R u122 Z3195 122)⟩,⟨⟨(R u71 Z729 71),Z4109,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1541,Z2383,Z3417⟩,⟨Z978,(R u65 Z1670 65),(R u57 Z2506 57),Z3735⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3806,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,(R Z1025 u5 5),(R u51 Z1754 51),(R u52 (R u51 Z2654 51) 52)⟩,⟨⟨(R u42 Z425 42),(R Z3948 u26 26),(R u42 Z425 42),(R u42 Z425 42)⟩,Z1207,(R u7 Z1973 7),Z2834⟩,⟨⟨Z618,(R Z4050 u26 26),Z618,Z618⟩,Z1440,(R u42 Z2234 42),Z3295⟩,⟨⟨Z781,Z4142,Z781,Z781⟩,Z1573,Z2410,Z3545⟩⟩,⟨⟨⟨Z141,Z3862,Z141,Z141⟩,(R u6 Z1065 6),Z1834,(R Z2722 u61 61)⟩,⟨⟨Z493,Z3972,Z493,Z493⟩,(R Z1344 u59 59),Z2011,(R Z2906 u116 116)⟩,⟨⟨(R u70 Z661 70),Z4072,(R u70 Z661 70),(R u70 Z661 70)⟩,Z1484,Z2269,Z3319⟩,⟨⟨Z852,Z4165,Z852,Z852⟩,(R Z1609 u64 64),Z2432,Z3619⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z3885,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,(R u70 Z1103 70),Z1884,Z2767⟩,⟨⟨Z528,Z4001,Z528,Z528⟩,Z1383,(R u57 (R u42 Z2072 42) 57),(R u122 (R Z2998 u106 106) 122)⟩,⟨⟨(R u7 Z700 7),Z4092,(R u7 Z700 7),(R u7 Z700 7)⟩,Z1522,(R (R Z2328 u105 105) u125 125),Z3376⟩,⟨(R u51 Z907 51),Z1635,Z2484,Z3690⟩⟩,⟨⟨⟨(R u71 (R u70 Z343 70) 71),Z3922,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,(R u71 Z1150 71),(R u70 Z1935 70),Z2794⟩,⟨⟨Z574,Z4029,Z574,Z574⟩,Z1411,(R Z2194 u59 59),Z3211⟩,⟨⟨Z739,Z4123,Z739,Z739⟩,Z1549,Z2387,Z3437⟩,⟨Z985,Z1693,(R Z2566 u58 58),Z3757⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2458822 ok2458822)
