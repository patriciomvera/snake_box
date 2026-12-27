import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1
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
private def s2438960 : Store4 := (node (node (node (node (node (node (lf 141841429446674) (lf 1917034) (lf 141841429446674) (lf 141841429446674)) (lf 11363446580124630417428) (lf 14430134467) (lf 132507192107185)) (node (lf 50031738707987) (lf 34638576115755) (lf 51133398294557) (lf 14093884496544365527102)) (node (lf 125905692565667) (lf 106115691372719) (lf 6778806307) (lf 3359035)) (node (lf 11879686315) (lf 1663051) (lf 129207851638955) (lf 98967321215016))) (node (node (node (lf 13825851550) (lf 131955757547606) (lf 13825851550) (lf 13825851550)) (lf 11437260579666835947542) (lf 990910679573217476) (lf 811059)) (node (lf 10537361557) (lf 846779546229620890) (lf 16980353237) (lf 8389599345)) (node (lf 3691372583) (lf 9371810785588483047582) (lf 128108474425541) (lf 3473751)) (node (lf 11879702699) (lf 1053962173398221003) (lf 68726792429645) (lf 105565196386356))) (node (node (node (lf 5704425491) (lf 136355146301546) (lf 5704425491) (lf 5704425491)) (lf 66524279136309) (lf 9076798002144061571222) (lf 1144050661371592886)) (node (lf 10671579287) (lf 103916399665325) (lf 17114587355) (lf 3383707)) (node (lf 101716705222821) (lf 869298094524989600) (lf 1612345847780524070) (lf 3424615)) (node (lf 132504104607919) (lf 6375989319) (lf 139104127590605) (lf 119858981978166))) (node (node (lf 5838725143) (lf 8120639529) (lf 52232909905995) (lf 8523833435)) (node (lf 11208532131) (lf 9298023808193998979228) (lf 14967054545) (lf 3408169)) (node (lf 102816082665643) (lf 117111747289283) (lf 136904835899561) (lf 3375481)) (node (lf 3959840787) (lf 16174948557) (lf 110621361578709332567638062) (lf 138550948364346)))) (node (node (node (node (lf 13020446866) (lf 2080894) (lf 13020446866) (lf 13020446866)) (lf 103916265447573) (lf 8043744303020015894674) (lf 132507057856721)) (node (lf 120407060603027) (lf 94905178124557991190806554) (lf 68725718556701) (lf 140203773386943)) (node (lf 125906229469349) (lf 140200686117023) (lf 7181459491) (lf 3350935)) (node (lf 11879686309) (lf 12175328513094859710530) (lf 1062978719843958954) (lf 1376296))) (node (node (node (lf 10134659219) (lf 125358956118106) (lf 10134659219) (lf 10134659219)) (lf 105015777091735) (lf 990910679573102740) (lf 2023635)) (node (lf 12684894365) (lf 68723839311931) (lf 139103053717709) (lf 3162371)) (node (lf 100617059360931) (lf 106115691421881) (lf 130307766132901) (lf 3391835)) (node (lf 11745452199) (lf 14027432139) (lf 132507057873101) (lf 119858847760436))) (node (node (node (lf 5704687637) (lf 138554572243056) (lf 5704687637) (lf 5704687637)) (lf 3825655849) (lf 1777753) (lf 136905775456441)) (node (lf 14966579351) (lf 139100906021021) (lf 14967038111) (lf 3244301)) (node (lf 8560118009301034123428) (lf 13624713411) (lf 7584161893) (lf 3391851)) (node (lf 132504104607913) (lf 14027448519) (lf 8855504637150434525356) (lf 136351656640566))) (node (node (lf 118209782145171) (lf 106115288719529) (lf 122610379350219) (lf 8255135803)) (node (lf 12013854883) (lf 69823350956087) (lf 14832836769) (lf 3375413)) (node (lf 129205167038635) (lf 116561924366530) (lf 136355080077480) (lf 3506553)) (node (lf 12148170899) (lf 6107603027) (lf 140203907735759) (lf 117660629778496)))) (node (node (node (node (lf 1417373) (lf 128657088397396) (lf 1417373) (lf 1417373)) (lf 846777897163571348) (lf 12544200349672429731908) (lf 1085498367919587536)) (node (lf 120409073901723) (lf 103916399583387) (lf 16980353243) (lf 140203706269886)) (node (lf 1026919682362613922) (lf 140200551866543) (lf 15772442819) (lf 3375445)) (node (lf 15906218149) (lf 129206375243971) (lf 68727060930667) (lf 125355600674856))) (node (node (node (lf 10403111059) (lf 138553095848026) (lf 10403111059) (lf 10403111059)) (lf 9076653869361651925142) (lf 12617996333166656897046) (lf 1728691)) (node (lf 14832607389) (lf 68723570860077) (lf 52232909938767) (lf 3227907)) (node (lf 100067236438178) (lf 106115557171377) (lf 1044961022799544484) (lf 3375461)) (node (lf 16040452263) (lf 14027432133) (lf 130307900350637) (lf 136351522422836))) (node (node (node (lf 117110136348821) (lf 139654889193596) (lf 117110136348821) (lf 117110136348821)) (lf 4362543157) (lf 8120901717) (lf 136905708339384)) (node (lf 10805829789) (lf 139101174472877) (lf 140202699612367) (lf 3326223)) (node (lf 1044936280432255140) (lf 15235342531) (lf 7584161833) (lf 3482023)) (node (lf 3691421747) (lf 14966972619) (lf 7584211051) (lf 1523770))) (node (node (lf 117659959222418) (lf 136902151184565) (lf 8191345281055680184474) (lf 14020088513050138345532)) (node (lf 55528894275619) (lf 69823216705583) (lf 999920078052524192) (lf 3506485)) (node (lf 129205167022243) (lf 125358554316997) (lf 109412288176133265261609002) (lf 3391869)) (node (lf 12550824099) (lf 5839151123) (lf 1144046262788374734) (lf 131954281152576)))) (node (node (node (node (lf 148439304618014) (lf 139652204838996) (lf 148439304618014) (lf 148439304618014)) (lf 1499191) (lf 121510330785941) (lf 1085497268139327664)) (node (lf 1286173) (lf 102816351084699) (lf 121510733455517) (lf 8523849793)) (node (lf 2751782947) (lf 7084410014100092207262) (lf 57731139018789) (lf 3490133)) (node (lf 3154468903) (lf 129207314800843) (lf 68726792478797) (lf 138549740404776))) (node (node (node (lf 14161240211) (lf 136354743648356) (lf 14161240211) (lf 14161240211)) (lf 1515577) (lf 122609976631447) (lf 16712130743)) (node (lf 10805829787) (lf 106115557187765) (lf 69825364418639) (lf 3449251)) (node (lf 97318121824421) (lf 869299194305118384) (lf 7047012391) (lf 3506533)) (node (lf 106114751783085) (lf 15906480325) (lf 132507057823949) (lf 105565330604086))) (node (node (lf 116560313417877) (lf 8120639541) (lf 16711885013) (lf 8389615723)) (node (lf 1335331) (lf 7084401006900703232156) (lf 9371950412022486253726) (lf 3522851)) (node (lf 58827831861283) (lf 1613893) (lf 66527500738601) (lf 3473779)) (node (lf 3959873587) (lf 16040845519) (lf 7449960527) (lf 125356808634426))) (node (node (lf 10330573028832359645192) (lf 1116994424628740264) (lf 999919527894007962) (lf 139104060407996)) (node (lf 55528894341157) (lf 106115691405495) (lf 120960776274080) (lf 3424567)) (node (lf 1053944579064422562) (lf 118211393151171) (lf 130307900334251) (lf 3359103)) (node (lf 33538661834789) (lf 14698586323) (lf 1144045712696787118) (lf 1736788))))) (node (node (node (node (node (lf 1335443) (lf 1966192) (lf 1335443) (lf 1335443)) (lf 11363464594523139899412) (lf 14430134419) (lf 132507192074449)) (node (lf 102815008792731) (lf 94905178124558541550665770) (lf 68725718605901) (lf 140204310388959)) (node (lf 125906229436579) (lf 106115691372703) (lf 876643) (lf 3391803)) (node (lf 11611234469) (lf 58829979623499) (lf 1071986469458690250) (lf 100066832859176))) (node (node (node (lf 1812111379) (lf 136353804124246) (lf 1812111379) (lf 1812111379)) (lf 11437233557518980268054) (lf 990910679573217428) (lf 679987)) (node (lf 12684861595) (lf 855786745484361882) (lf 14832803997) (lf 8389599297)) (node (lf 96218610196643) (lf 9371806279240076607646) (lf 128108474425509) (lf 3490135)) (node (lf 11879702695) (lf 1679437) (lf 68726792429613) (lf 1474612))) (node (node (node (lf 46731190509587) (lf 138554169589866) (lf 46731190509587) (lf 46731190509587)) (lf 35737953558569) (lf 9076770979996205891734) (lf 2039929)) (node (lf 12819095707) (lf 103916399665309) (lf 14967070879) (lf 3178761)) (node (lf 128104984289445) (lf 1597507) (lf 1612349146718060582) (lf 3457383)) (node (lf 106114751766697) (lf 7449731143) (lf 139104127590573) (lf 125356540198966))) (node (node (lf 5838921751) (lf 106115288719541) (lf 52232909905947) (lf 8523833403)) (node (lf 11476967587) (lf 1564735) (lf 14967054497) (lf 3522857)) (node (lf 129204361732267) (lf 125907840311491) (lf 136905372803241) (lf 3408249)) (node (lf 12282405043) (lf 131955422773452) (lf 140203907735787) (lf 139650460008506)))) (node (node (node (node (lf 17717067785) (lf 117661971955796) (lf 17717067785) (lf 17717067785)) (lf 101716973625493) (lf 1744981) (lf 132507057856689)) (node (lf 120409073885339) (lf 105016045559979) (lf 12839492372788972978204) (lf 140204243271902)) (node (lf 125906229502117) (lf 105015911309487) (lf 15772459235) (lf 3547567)) (node (lf 12685025453) (lf 120410416455883) (lf 1071985919098699946) (lf 116559507521576))) (node (node (node (lf 10403094675) (lf 128657491050586) (lf 10403094675) (lf 10403094675)) (lf 135802505322663) (lf 1761367) (lf 2023603)) (node (lf 14832378013) (lf 33539064504365) (lf 139103053717661) (lf 3187075)) (node (lf 95668787273890) (lf 106115691421857) (lf 128108474179749) (lf 3440987)) (node (lf 12819226795) (lf 13758980293) (lf 132507057873069) (lf 125356405981236))) (node (node (node (lf 46732801187861) (lf 139654083887216) (lf 46732801187861) (lf 46732801187861)) (lf 66524279136297) (lf 66526426882133) (lf 136905775325369)) (node (lf 14966841503) (lf 106115557138605) (lf 17114587343) (lf 3326221)) (node (lf 1044931881915957412) (lf 15235326147) (lf 8121032805) (lf 3441003)) (node (lf 864788446912544936) (lf 14966989007) (lf 9298226494919463764140) (lf 138550679928886))) (node (node (lf 118209782210711) (lf 136902151184567) (lf 122610379350171) (lf 2072701)) (node (lf 8338730055520019054755) (lf 34638576148527) (lf 14832771233) (lf 3391797)) (node (lf 102816082649251) (lf 125358017388738) (lf 136355549880488) (lf 3187075)) (node (lf 12550856883) (lf 5704933395) (lf 140203907735727) (lf 119859653066816)))) (node (node (node (node (lf 1679517) (lf 131955623329876) (lf 1679517) (lf 1679517)) (lf 828761849185206420) (lf 12544200349672429731860) (lf 1085498367919587504)) (node (lf 120409073868947) (lf 105015911276715) (lf 14832853149) (lf 1148553160883421374)) (node (lf 1026919682631049378) (lf 140200551866527) (lf 15772442787) (lf 3391829)) (node (lf 15906349229) (lf 129207314784459) (lf 68726792478821) (lf 128654135607336))) (node (node (node (lf 12013723795) (lf 139652607492186) (lf 12013723795) (lf 12013723795)) (lf 9076626847213796245654) (lf 12617969311018801217558) (lf 135255098540210)) (node (lf 8117414157133615939732) (lf 35738221977645) (lf 69825364451415) (lf 3326211)) (node (lf 1384489) (lf 106115557171361) (lf 1062975421309026468) (lf 3391845)) (node (lf 16040583343) (lf 14832771277) (lf 139104127639757) (lf 138550545711156))) (node (node (lf 98966516703378) (lf 66524816023605) (lf 14564384981) (lf 136905708208312)) (node (lf 12953329823) (lf 139101174472861) (lf 140202699612319) (lf 3522835)) (node (lf 1400875) (lf 14161633475) (lf 8121032745) (lf 3359091)) (node (lf 3959857203) (lf 16040714443) (lf 8523751535) (lf 116560715481146))) (node (node (lf 117659959279767) (lf 136901614280873) (lf 999920078253867162) (lf 16980476124)) (node (lf 29140078370853) (lf 69823216705567) (lf 122060556402848) (lf 3522869)) (node (lf 837765199746654370) (lf 1630279) (lf 109412288176132714901618730) (lf 3416479)) (node (lf 12550824083) (lf 6107586627) (lf 1144046262788374702) (lf 136352327729216)))) (node (node (node (node (lf 1433759) (lf 119861129461846) (lf 1433759) (lf 1433759)) (lf 34638307680279) (lf 121510599237829) (lf 1007699)) (node (lf 1946378261) (lf 855787295844221098) (lf 139103053766861) (lf 8523817073)) (node (lf 3154452519) (lf 9371810785588751548590) (lf 13134568226422340206660) (lf 3359063)) (node (lf 7449468971) (lf 129207314768067) (lf 68727060930661) (lf 139649252048936))) (node (node (node (lf 7748434236364146507923) (lf 138553766936676) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 35737953558581) (lf 122609976533143) (lf 17114783959)) (node (lf 10805829783) (lf 106115557187757) (lf 69825364418591) (lf 3482023)) (node (lf 128104447402149) (lf 869299194305118368) (lf 6644359207) (lf 3539301)) (node (lf 132503030849709) (lf 15906611405) (lf 132507057823917) (lf 1490998))) (node (node (lf 1237015) (lf 4362543145) (lf 136354006221012) (lf 8389615707)) (node (lf 2885984291) (lf 9298023808194401697964) (lf 14967087321) (lf 3178789)) (node (lf 10994520702001000833058) (lf 55531042021443) (lf 66528037642281) (lf 3506547)) (node (lf 3691405347) (lf 8781650092566125297862) (lf 7449960495) (lf 128655343566906))) (node (node (lf 1269787) (lf 1116998273120764072) (lf 1810525) (lf 139104060407996)) (node (lf 10773348923201055662114) (lf 106115691405487) (lf 1859683) (lf 3473719)) (node (lf 1417261) (lf 13826056386) (lf 130307900137643) (lf 3383707)) (node (lf 33538661834773) (lf 14295916739) (lf 1974385) (lf 1753174))))) (node (node (node (node (node (lf 1597587) (lf 2031736) (lf 1597587) (lf 1597587)) (lf 101716973740197) (lf 14698569923) (lf 132507192074417)) (node (lf 120407194837147) (lf 94905178124558541550665754) (lf 68725718605853) (lf 140204310388927)) (node (lf 99517413531813) (lf 140200686117047) (lf 811075) (lf 3440955)) (node (lf 12684992683) (lf 58829979639883) (lf 1071986469458690218) (lf 102265856147496))) (node (node (node (lf 1812127763) (lf 138552827412566) (lf 1812127763) (lf 1812127763)) (lf 11437260579666835849238) (lf 972894631594852500) (lf 1666398938913718322)) (node (lf 14832345243) (lf 1548349) (lf 16980353229) (lf 8389533761)) (node (lf 100616656707747) (lf 1581121) (lf 130307497681093) (lf 3539287)) (node (lf 12819243183) (lf 5167996997) (lf 132507057873125) (lf 116560312827956))) (node (node (node (lf 3557007381) (lf 139653681234026) (lf 3557007381) (lf 3557007381)) (lf 4362543159) (lf 9076798002144061472918) (lf 1693419987324829752)) (node (lf 14966579355) (lf 139100906021045) (lf 14967038159) (lf 3178765)) (node (lf 128105521160357) (lf 5033730115) (lf 1612349146315407398) (lf 3539303)) (node (lf 132503030833321) (lf 7449862223) (lf 9298240007368016167116) (lf 128655075131446))) (node (node (lf 47832446984211) (lf 101717107974313) (lf 104576584825608357357961290) (lf 8255266907)) (node (lf 15235063971) (lf 35738356244535) (lf 14966988961) (lf 3162411)) (node (lf 102815948431523) (lf 125908377182403) (lf 136355549880548) (lf 3449251)) (node (lf 12550840499) (lf 1728595) (lf 132507192090831) (lf 1572928)))) (node (node (node (node (lf 368669) (lf 119860995244116) (lf 368669) (lf 368669)) (lf 103915996881045) (lf 46734814781461) (lf 132507057660081)) (node (lf 102815008776339) (lf 105016045559963) (lf 14832853205) (lf 140204243271870)) (node (lf 810742502202319010) (lf 105015911309471) (lf 15369789635) (lf 3342661)) (node (lf 15906250925) (lf 129206509478091) (lf 1941613) (lf 117659019165736))) (node (node (node (lf 12013707411) (lf 131956025983066) (lf 12013707411) (lf 12013707411)) (lf 7010591510958326464662) (lf 52232641372183) (lf 1859795)) (node (lf 12684861589) (lf 33539064504349) (lf 9298154428528259072156) (lf 3195139)) (node (lf 100066833784994) (lf 106115691389089) (lf 1062977070778040516) (lf 3342685)) (node (lf 16040452267) (lf 14832738507) (lf 139104127639781) (lf 128654940913716))) (node (node (node (lf 117108525670547) (lf 138555109113976) (lf 117108525670547) (lf 117108525670547)) (lf 8120639543) (lf 5973401685) (lf 136904835801273)) (node (lf 8191210140627843104918) (lf 106115557138589) (lf 17114587295) (lf 3162383)) (node (lf 1044936279962468516) (lf 13624729795) (lf 7047258153) (lf 3457387)) (node (lf 1080961229026328744) (lf 16040730831) (lf 9298240007367613317292) (lf 139650191573046))) (node (node (lf 100066162565266) (lf 136901614297257) (lf 122610245001371) (lf 8389501021)) (node (lf 1351717) (lf 34638576148511) (lf 14564335777) (lf 3424565)) (node (lf 129204361715875) (lf 125358554259650) (lf 1925227) (lf 3219847)) (node (lf 12282388643) (lf 6107619411) (lf 140203773485263) (lf 125357211287616)))) (node (node (node (node (lf 1679533) (lf 136353669906516) (lf 1679533) (lf 1679533)) (lf 846776247694688404) (lf 12544182333624451366932) (lf 1085498367919390896)) (node (lf 837756402579759250) (lf 105015911276699) (lf 121510733455565) (lf 8523849849)) (node (lf 1026919682631073957) (lf 140200551833775) (lf 1053967672365564066) (lf 3424597)) (node (lf 8707709976289488486564) (lf 120410416439491) (lf 59930565189709) (lf 131952670539816))) (node (node (node (lf 14161207443) (lf 128658162139236) (lf 14161207443) (lf 14161207443)) (lf 9076653869361651826838) (lf 12617996333166656798742) (lf 17114800375)) (node (lf 1302559) (lf 68723839311925) (lf 52232909938719) (lf 3350935)) (node (lf 89464347826477860678582308) (lf 106115557105825) (lf 1062977070777794724) (lf 3424613)) (node (lf 8781505959783715651750) (lf 15906513101) (lf 139104127639725) (lf 139650057355316))) (node (node (lf 116558702747794) (lf 3825639465) (lf 136903762043093) (lf 136904768684216)) (node (lf 12953329821) (lf 139100905971885) (lf 140202699579599) (lf 3408153)) (node (lf 58827831877675) (lf 15235375299) (lf 66528037642341) (lf 3391859)) (node (lf 3557187619) (lf 14966972615) (lf 7584210991) (lf 117660227125306))) (node (node (lf 1543675913) (lf 136902151184553) (lf 999920078253801626) (lf 16980476092)) (node (lf 55528357437477) (lf 69823216672815) (lf 122060556337312) (lf 3359031)) (node (lf 1053937981860438178) (lf 5839052867) (lf 131407546245323) (lf 3441021)) (node (lf 6863008549520194945170) (lf 6107586579) (lf 1080995317913600174) (lf 138551351017536)))) (node (node (node (node (lf 1695903) (lf 125358687682646) (lf 1695903) (lf 1695903)) (lf 30239992635415) (lf 119311307415701) (lf 1007667)) (node (lf 4093878293) (lf 855787295844221082) (lf 139103053766813) (lf 8523817025)) (node (lf 3691323431) (lf 9371810785588751548574) (lf 13134568226422340206628) (lf 3408215)) (node (lf 4228243495) (lf 981897982156300482) (lf 62129722662989) (lf 100067638165556))) (node (node (node (lf 1220629) (lf 139653278580836) (lf 1220629) (lf 1220629)) (lf 31339772813353) (lf 9076798002144061571270) (lf 17114783927)) (node (lf 12819112095) (lf 106115557187741) (lf 14967070935) (lf 3514795)) (node (lf 128104984289447) (lf 869299194305052832) (lf 1612349146718289990) (lf 3359079)) (node (lf 106114751783081) (lf 8707854109071898132676) (lf 139104396091597) (lf 116560447045686))) (node (node (lf 3691175955) (lf 66524816023593) (lf 1794139) (lf 8389615675)) (node (lf 2886000675) (lf 9298023808194401697948) (lf 14967087313) (lf 3227941)) (node (lf 10994736874783114616866) (lf 55531042086981) (lf 136905372803301) (lf 3539315)) (node (lf 3691405331) (lf 132505178595533) (lf 8523735119) (lf 131953878499386))) (node (node (lf 32437539397651) (lf 1531963) (lf 51133398294605) (lf 2089087)) (node (lf 99517145063587) (lf 106115691405471) (lf 827491) (lf 3506487)) (node (lf 3020251173) (lf 14362927298) (lf 131407411962027) (lf 3408255)) (node (lf 11363464596172608782372) (lf 14295916691) (lf 132507192107241) (lf 1785946))))) (node (node (node (node (node (lf 1597603) (lf 2064508) (lf 1597603) (lf 1597603)) (lf 99517816152213) (lf 14698569875) (lf 132507191877809)) (node (lf 102814874558611) (lf 94905178115550791936065562) (lf 68725718556749) (lf 140204310257855)) (node (lf 125905692598437) (lf 140200686117039) (lf 811043) (lf 3178813)) (node (lf 15906218155) (lf 58829979607107) (lf 1071986469458493610) (lf 105564391079976))) (node (node (node (lf 82814444134824463330082835) (lf 139652339056726) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 11437260579116744491030) (lf 990909030104334484) (lf 2023651)) (node (lf 10805813397) (lf 35738222026805) (lf 16980353181) (lf 8121098305)) (node (lf 100617059377319) (lf 35738356260913) (lf 130307766132933) (lf 3359067)) (node (lf 16040468655) (lf 6241755205) (lf 139104396091627) (lf 117659824472116))) (node (node (node (lf 5704491029) (lf 136355548954736) (lf 5704491029) (lf 5704491029)) (lf 66524816023607) (lf 9076798001593970114710) (lf 136905775456473)) (node (lf 12819095703) (lf 139100906021037) (lf 17114587351) (lf 3195149)) (node (lf 828759099802173604) (lf 13356277955) (lf 1908841) (lf 3359083)) (node (lf 132504104607917) (lf 14027448523) (lf 9298240007368016167084) (lf 131953610063926))) (node (node (lf 47832447049751) (lf 136901614297269) (lf 104576584825608357357961242) (lf 8255266875)) (node (lf 11476983971) (lf 69823350956091) (lf 14832836817) (lf 3244331)) (node (lf 129204227498147) (lf 125908377247941) (lf 131957033566376) (lf 3473785)) (node (lf 12148170915) (lf 5839167571) (lf 132507192090799) (lf 116561118134336)))) (node (node (node (node (lf 147339658756124) (lf 125358553464916) (lf 147339658756124) (lf 147339658756124)) (lf 846777897163571364) (lf 48933972254741) (lf 132506789224625)) (node (lf 120407194820755) (lf 103916399648923) (lf 14832853197) (lf 140204243140798)) (node (lf 1026915284316102818) (lf 140200551866551) (lf 15369789603) (lf 3195211)) (node (lf 12684992677) (lf 120410282221763) (lf 62129722712165) (lf 119858042454056))) (node (node (node (lf 14161191059) (lf 136354072559706) (lf 14161191059) (lf 14161191059)) (lf 9076653869361651925158) (lf 12617996333166656897094) (lf 1859763)) (node (lf 14832345237) (lf 68723570860085) (lf 1826911) (lf 3219847)) (node (lf 100067236446375) (lf 106115691323553) (lf 1062977070778040484) (lf 3514795)) (node (lf 12819226791) (lf 15906480331) (lf 130307900350669) (lf 131953475846196))) (node (node (node (lf 117110136283283) (lf 139654620758136) (lf 117110136283283) (lf 117110136283283)) (lf 35737953542185) (lf 8120901719) (lf 136905708339416)) (node (lf 1318945) (lf 139101174472885) (lf 140202699612375) (lf 3211535)) (node (lf 1044936280432255142) (lf 14161600707) (lf 8121098345) (lf 3342703)) (node (lf 1466419) (lf 13893198023) (lf 1957999) (lf 105565599039546))) (node (node (lf 117658348609682) (lf 106115288703145) (lf 999920078253867210) (lf 8389500989)) (node (lf 29139809902627) (lf 69823216705591) (lf 122060556402896) (lf 3473717)) (node (lf 129205167055019) (lf 1026937276964839618) (lf 109412288176133265261609034) (lf 3375485)) (node (lf 12282388627) (lf 5839151171) (lf 140203773485231) (lf 128655746220096)))) (node (node (node (node (lf 13691617436) (lf 138552693194836) (lf 13691617436) (lf 13691617436)) (lf 846777897163456660) (lf 119311307530437) (lf 1085498367650955440)) (node (lf 981871590655615122) (lf 105015911211163) (lf 139103053766869) (lf 8523849841)) (node (lf 1368103) (lf 140200551833759) (lf 1876069) (lf 3473749)) (node (lf 7449485359) (lf 129206509461699) (lf 59930565189677) (lf 136350717116456))) (node (node (node (lf 12013756563) (lf 131956697071716) (lf 12013756563) (lf 12013756563)) (lf 9076653868811560468630) (lf 122610110882003) (lf 16712130775)) (node (lf 4228112407) (lf 95509714830349899919622172) (lf 69825364451359) (lf 3416479)) (node (lf 89464347826474012186542088) (lf 106115288670369) (lf 7449944103) (lf 3457381)) (node (lf 1450033) (lf 14832738501) (lf 139104396091621) (lf 102266795671606))) (node (node (lf 116560313360530) (lf 66524279119913) (lf 16711885015) (lf 8523849851)) (node (lf 105563922088092) (lf 139100905971869) (lf 140202699579551) (lf 3490073)) (node (lf 58827831894059) (lf 8338874188302428700867) (lf 62129454227497) (lf 3424627)) (node (lf 3557187603) (lf 16040714439) (lf 8523735147) (lf 119859250413626))) (node (node (lf 10330573028833030750228) (lf 864792845495992488) (lf 990912328639266970) (lf 16980345020)) (node (lf 55528894308389) (lf 69823216672799) (lf 122060287901856) (lf 3408183)) (node (lf 1053944579064430763) (lf 5839118407) (lf 131407546245291) (lf 3473789)) (node (lf 1482805) (lf 14430150867) (lf 1144046262788145326) (lf 139650862661696)))) (node (node (node (node (lf 1695919) (lf 128657222615126) (lf 1695919) (lf 1695919)) (lf 11437260579666835947558) (lf 121510330671253) (lf 811091)) (node (lf 10805813403) (lf 855787295844155546) (lf 14832804045) (lf 8523751489)) (node (lf 3691307043) (lf 9371810785588751483038) (lf 13134550210374361710628) (lf 3424599)) (node (lf 7449468967) (lf 1053955576194228418) (lf 62129722662957) (lf 102266661453876))) (node (node (node (lf 3556941843) (lf 131957099724906) (lf 3556941843) (lf 3556941843)) (lf 3825655861) (lf 8191327264458147414166) (lf 16577650871)) (node (lf 14966595743) (lf 139101174472891) (lf 14967070927) (lf 3547567)) (node (lf 128105521160359) (lf 869299194036617376) (lf 1612349146718289958) (lf 3408231)) (node (lf 132503030849705) (lf 1695823) (lf 139104396091565) (lf 117659958689846))) (node (node (lf 3691241495) (lf 8120705081) (lf 51133398278171) (lf 8523833451)) (node (lf 87650737709102135901454371) (lf 9298010295745849426076) (lf 14967087265) (lf 3375401)) (node (lf 96218878664867) (lf 1459221259950268482) (lf 132506789388457) (lf 3252619)) (node (lf 3959840803) (lf 16174948559) (lf 8523735087) (lf 136351925076026))) (node (node (lf 50031738724379) (lf 33539064487979) (lf 68725718605909) (lf 8523735103)) (node (lf 125905424130211) (lf 140200686117051) (lf 7181475939) (lf 3522871)) (node (lf 4094042157) (lf 14362984647) (lf 131407411765419) (lf 3441023)) (node (lf 11363464596172608782356) (lf 14698602707) (lf 132507192107217) (lf 1867876))))))
set_option maxRecDepth 524288 in
private def p2438960 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xffc23949f1898e22524f7c1d303a21eda4f6c3f708aa108a4f2c0f713ca26b24f5c0c7088d27a6239847506a60e7a4f3c0a308ed1b3e36788ba8d9b1dac36649e591ba07f24f1c349073d24f629e893d0a352786056892493bf074c0fe49dd855e1dd433849db8a92146a4ecc63903d608da38ac7650e29275e0f586328e6b1d9439a49d58a06175c4d346ff8e161bfa4c6c005006226324e9c7430e4107d60fa863293a3142c31949cf8a4618ca4e6c63b0879272e1ce85888e330fdc21e46f18e321bc40ff48958c761a2a389c8950e2527262c789c68813000c0038408938f13fc28e49c58442224c10f49c3800a024c4c649c18c7611024dfc3ed134126f6135833e93770c3c34649b988b2194a47ec63711f9260e27e8982936f079414e49b583a207f2233c07b08cd26ce171868c93370dcc4cd49b1807a0d6421249af934618ca4d6c0f7117526ae2be82a29353012410049a7823a14fa35bc11d0c4a14fc35b87548e831dfc37cc7650df11b063b28740881f18943a986c10dd21cc4100840f0a3d1da622880490ed219124d2c7230e5e1bf24d1c003000a145247dc63911f5268603184308e371c4403186c10e3610c24ccc99903fd267e23d84f4933b0f9c208499b8b9e14f24ccc93f0dd1265e2038094932b09cc328499387ce104a4c8c7630c892176312885d0c89263e2488676931b0e7c23c48d38c76234a35cc6b90ce1262e0ec88869313076411049878bae14fa4c2c06305ca08824c1c11d0a811ab63b686ac8d8f1b1c00c498180c6088a4bfc1d10441011602281fe921f012448746c58d8a003a4bec4af09e925ee2a5864492f30f9c02484128d570b8c14d46a98d561aa23b4c7690d7a104a4bbc04903fd25d61c3838310e50b761a483ab06dd0b6e16e801105b525ce1fc8472920725c447185bd120525c633b867509562492477c201040608e4477492b87c224aa4b7c03300d9238e16988e292db0ed41d8852c92d709a4117496992d212942e0867292d324144b3c6730cea129c4714965913a0e724b1c68b0d1e0c2445749618776005c25385ca92bf0edc1b4495d88ae20724adc4570ff525661db836e92af1e242a8880292a7253c2e085c312a525564a785bf0b7a254e3a3801712a30b4c33b494f8ce619d41688746929b15343c448838176031c19e4747893a220a230c6710ede1b043a387530ade1184312494b860a1a3a4a4c2cf0421225644a8644928f1314277491981560eec48c494583920ce24a1c18f002d25062f1886c8e3f1d9438f493f8ef61c6a49ec73d0e6124ee2df82d50ce924e61f2844691e709bc47948f184de23c2368c1e50572083a35ac0190d6a1b4249bc6390ca524d61578284926718bc2c2491b87fe246a498c34706f524be15f8676925b16e400b46e3859e19da35fc6bf0dc524ae2dc8618925316dc33a492785f20a72492c5bd123123de31e830511ed1ae635c8714924713f429e492189fa150248fc4fd0ba6152429f491585f22452383c1af00410ade38382b6923b09c432946eb8ee61baa48dc4bd08811cce3b98732923316fc00b46d78e5e1b5a45ac6371169245e2cd8549117524560f58230922717a41ef861492230d9c00b490f87ce1052486c63903c6099c118490b8c4a1ba43bd8752921318ec263868e920f0d8421049058b86005a47ac63b11e9240e25486728ee31dcc3b8490188ae193a47fc6810ef21ba247ec4550ca523ee133865291f30bfc43246b78d6e1cfa47bc1e304c608c247ac3f708a6131c22048f383920cfa478c1c9068123a61fc88e891df0a941a048ed873611e2475c4a7002d23a624684728de71afc37948e784ea07240a748e584ea1942471c2d1002d1af635e871891c31c64378c72f0de1237e3b9871291bb1aec37748db88ae236631b864e91af09bc08481488ef31dec3bc48d58e7a1d82469c4cf088d233e31c88ce91a3116432748cf84d61942380c6c10e0123362d6867491970ddc21783c50a7923261388650918f140c31244b187da12c41bb842e918b225437548c383c618e4133823291830b3c33a48bf83a60abc0fe473d8ef61cf245ec3b7002d22ee27e851c9173013c21148b7859a0b2c00b489d875a227245ac3f708aa1102459c5310a5e0ee42dd8016916314c429783b906d122be1eb88a4915b05c42c548ab89fe163c2b848a989fe164c2b748a78ef61d1a452c1b3004115ce27f857291470ebc0c38016914311bc44fc6290d1d22761d786729137058414f48998a1e18ca44bc5e90d1522563b987629127019c03288629123087c29f888f8df61d0e3a88742911b0f4c345488b853a032c2394737812611ca35dc6bb0e6d22260318220910f047410f48858d6e1bac0ff4871800203e443848838936005a440c2c910d121fe2c2858b03260ebc00b487d90d219d243dc1af01d521e631a868e8d9f03b407546c78d9e1abe00786af0d8d21de2e8853e8d531aa400048758a220e6c2c44873800221c600786a90ed61b1237ac77b0de921be2aa851c90db18d4345486b8c6a1a32434c5b50b66005a433c39909a211ba432c1e505720a72431c11f0242218600080190d5a1db4367485f8d9e006235cc6b90ee921763a9877b0ec1216e1a583490b05216612987b890af1ee412e878290ab090412387a090a7214c41c8549108d214e2a5854f106d) (q (ReplayFast.packedGroup 6 0x304036419d844206741114b29807e075c0ff4b2788461094058891090ef140c43b494787be251a592c44307aa24c2591c459126d2c8610088dd15b12c7e30484f8963b12cc40e4b1b87c213e258cc02900a52c5e0e38614962b112c55e415d81b605f40ae4b138aaa1e42588c6bd0db125de1288976961f128421484f909e60f2c1d883e2961b064c16c4b0b93da2c26212849f160f0d1c1b54b0587f212342114b03894e19da57dc4f309f20f2c1f149c981ee272254fca9f094e2bea580c6bb0d9124162e0890495ff128457ec3f708452bee54f887d15f30b444754af785a625a223ec47d08212bd629e861f085d2b7e0f68ade95e70d24578c3ab06d52bbe01e842695db0da42994aaf84aa25da022c255008a2abc3574ae195c211ba575c5a50a592ba62998ae78e5e1622572c84109fe20e2571c5130c652b86062847695bf04a41174add814200ac0294adb8142109a2d1c34d079e0dea179c5ad0a6501160e982ad00890bc617982f110bd03d62d180f4954b07645524ad989fa153428f4ad78aba233a49bc26b126d2b564ef8aaf15a703bc4394ad186ca1082567c7430d912b3627f87ac959719dc33a85c30e8d2b260738172958f2afc434894e958b0f9c4134ac38fee0b943e6419f8d961cc428e4197832e067c09a4ac1882213ec1ac8532957f12744a841678a26059c2c24abd87ce10c255dc1d3055a012c0ff4a0f8a1616c42994a0d8cee19cc506847293cf125c33b867303260fe450789e70b5a170400b80a3015a11dc2138ab987a2278a4f3c4970cee19cc0c983f9141e279c0568017113a11dc0158a7093cf064c1fc8497084e0ee41b580170692279a557c1d3155d2ade100840d8c3e103428f4ab587ea1ac246cc45511b126c607b87330dd6147c4d8820095670fcc3944119823604644304ab18a6214b40c8810c955f0aac07981fc92cb16b44b28aad941219ca555c7e504d61eea4b2c5c30a1619d40c781850a6616142c4836507a62592554c55d0a5d2a9e1778886954b0bbc1104aa387f60d941ab49678a0620d2386c5d710690206040887286bf2a7c25584a910d2259a000c35f00021c32550c1d30e512a7e339867705a621a254ec7290ef92a6e44e835707720edc3394a9986ba104254bc4fd0e511d661538758952b198c33087d69527076410f4a9182c6161a547c4d509ae0082546c17112592a2e02882cd04212a260318434950f09341308782950b18a420f834908ed2a0e2e3801715030d9c2994a7f835a06c40754a7d947e160a53dc01f07a2162c3a9817294f3197432c87da94ef196c32c882a930f140c4c34a7585ce0bbc3dc4a6f94de21142c9883c94e717442b74a71818a0252537c84514d620f2536c4fd0b26146a535c4ff0a35297652e883f0b2620da4c1c83d0f36260c3e64a69803617da533c51303ce18ca532c65d0cae1f8a531c3fb0a2218ca530c0c900dd156e2ab855b1071297e108821703ce043a52ec5910b3620d252dc7c30ebe1e7252cc0630f81295e21280af084127f60f483fd0c65279603482308ef7196c32e87d68ee706042c2476b86920d843b5476d802602523b5c5830ea617323b2c5330e5f038c397475f81ee22fa3aec2130422063c087475b87f20e6c1c9846906d610823acc1d3049e03dc0fe475787360d5a3a9c583030e162a397c183021903d607a88ba8e1315344f2400f8e12003a000c70900011ac63af86b08dbb1d7c36e470f8eda1c3a372c76b0dc91b4e3b286d28e531dcc4fe47278ee61ca2381c7730e051b2e3bd86ca8e171dec39340df8e16037a013c70b004d1c8e39787228c4b1d7431246d98eb61892369c7570c491b2e3a986248d931d6431240df8db2037a013c6d3004d003e365800e8d671b2400740018d660002358c6b1000129562a78802915b144c45644618cb2118249ec4fd127926be01b89ae931b101c4c6476984b21da24e1c407138523962b088e4935b15344d648a98cb222a2529c2710da1288e1378a22929718f44a549e38756278a528c01505c1293e1cc846e918f116c27747558ee61d544634a1f84ea287a526c613079a1862525c18d06811d4611f88888e9b1d443a646ed8eca1bb2524c4b310191d263b98748948f027c19d4a4582c206d2521c3ed101529062f385e50041246633a89190ced28fe2d485ab002d1b360b4829a80331b3400c4a3d830e05d2512ca250a6928ee27686189473184c1da8616946f18d43284a3581aa0cf2519c4fd101d1ab63568000926724cc14d4a3191d619da517c2bf0ce928b607480e7053528ae317850b0a1e05d414d4a2983060a6a283c11f0a0e14fa513c171053510fe314843e944b03b40fe4a2382121b42510c0d30122033250fc5630ca128762b0865094371a5c40b4a1989aa1a3a50bc39706ad28561f6880c925b0a8c14d80a310fd10b621682228b8f16ec49645c58b8a00542e349af807226ba509c1d905de0a12508c01300221722507c3f9092e19dc4b98a0d88de064c18ec0a30637227400b4235863a006c18d422d846a18ac1164a0b835a05d2504c4ab0952005a475c4a511d5281e009801505b1281631a864e9407084c10780ad00a9090e12181d905ca087a500c563132927fe3b983e913fb1d543124891823a22424fdc5eb06221a324fcc1bf0bd6185a4fbc55d0a6927d618b868e93e7) (ReplayFast.packedGroup 6 0x13ba643c6970f5d321634c87b49907139406a8a3f0c2925ae093896a9903115c21e4c7f8e521df43404c7d98f61ed243dc39b0726022c049801710f6002263dc5d70f5931e63d786970f6931de3cf81d90f3931d61d6839e98e71f6407b878494b7296c3c14c71818e0c62637c47908de029404a4c6d8062025262ec68f18ba1a2a635c5491005276e27e89da98d3049c1174c678546039c0954c65862a3182631c4d5173d31862f7868c98bf06cc2fa407783a20f9c0318049089a08fc44486f70dfa237c36b8723082611ec03b4885910a222262ec0c7115d245e0768916943318d450c4c5b8362008260dc06b088123861f488e0938f0fdc60d499983a226622cbc597138d27960f789e48be7028400b45f18be2007c2f948e183a623825bcc1d316f1266611f89988ed70d2c3b54ba5849e2e9253dc3d914f503d62a680f493cb18fc4f24a138cc6284a5fac51317e9316631a89b896d309a45b44aff88a62bfa59bc1eb166d315e31a8808954714345514ac983522b22602c52518092ee60718bb8965700c45954ba980622ea262ac1d90445314e1318305045d314631c82670ca1313e0018103140526d611d89b4989b07c43194c4b8c760fdc319435386a60e72624c00300a5311e0f18a031822000c5c94c458aba2322621c049047e07fa620c0e3021d30fe1628678987b05c42c248d387fe234a61dc125045d2626172898898730bfc34640e9800603a40708a02986f0744111405d8d8a01743544c35860a25aa619c42908460fec1b54c318dd207f23a8c1d10ea130be48e8052985b00140294c2b926e01b2614c4fd0a7d2cbe0f18b2e98430ffc6104c2781c2043a612c59f0d89308e2d38672984318fc4eb476b86ca1daa60ac24500920ad40e888851829307e03084bb08611cde2038736983b040c10a4c1b8c62100c60cc0550429305e07688ba982b0ba44444c13873611ba608c2130052280a1a8c35106f5303e2c9851c981b0d2c1b74c0b812611da604c34b06d5301e11e8708980b0d2c5e14acf83b22b3a601c72918031bdc4444bff84c608425fec1c90c252fee31c856304da19425fcc2c503ca0a6a578c85b15e12fde3db87e313aa1f6a5c9cb9304652fd60b8858897db084c10780ad17d92fce0f2820f17e30b04161801697df079c2878213041e14bc29880ad07722fb60c9801690f7144c2ba819110f624b25f5c1f116b707cc0044af58c4e161221ac62b053a0a8c0588185002d10be39e893f15ea10bc21a85dd0c3e0fbc1f88b5a95eb1cf449f8af497d30fdc22a842097cf101c5f2c40500112f8e1dd80b1002d2ad61f98ab497c32f7425388eb124a2f7e163867497bb19dc33982c912492f6e43482d70ced2f660e3833896c718dc5b14bd7839218625eacbd30fea1a744284bd38d2a1a8c3fb4bd1809e014404b4b5787f22d5c4b94bcf806a29825e6c6310c5208bc11980c700dd2f2e0178056979302b4029498b93161f525e3c6690e512f1605880a5053d2f0e1dc836a97830eac1ce4bbf814602525dec367084d2eee25086729773060c0b94bb78bea1a425dac0a706792ece0528096946316d4518497d84220854139810e90e30d741ad8870878310cc1e08430832f046c0cb853e80ef10c44be8076976316dc3394baf84d208b25d6c06300ed2e4e5c982309757158c32a4ba9818201ba5d3c5ff09e92e9615381d30e112e8e0d1833e97430c0c0374b9f8bda1a2a5cec46f07b2160a5cdc30512112e660248b8c972f01bc11b4b9581ae13da5c9c1af02550bce28582f287d707741f5872892fb033c4be4b918cb21d525c7c44d13412e361f4847f08252e2e0b782a28dbb1acc36e80fa971306cc1904ad382de0c4415140f381e62b4a4bcc56304ed1bc6024844d0de225e25c3c6530c9e158413b471b87d211344bc84b30e352e1617b805f044114662af8534882b1b6431287290d7a1bcc3b18415040214643224b83894219da5c0c3f9084d2de61f48b7896ff18a43454b7d89a611ba5bdc3090c6a2726266868e8aaf155c4e44b79809223825bbc3090d1d2dce2a88b7296eb0ae414d4b738ba2140c35b4b71834e07324c9c44b13252dbe0de81b496db18ac17f8b6b89821a3a5b4c127060208b25b3c0cb018a0a7a5b2c4cb112d2d8e22b891c96c3131c3454b5f88ae24da596c62b0c62131c596499987ce1134024899913412d7617f868e96b71504030811896b30d741ad887296af0f4423b4b5581ae138c05e868e95fb114c57e49c781f2271a5a9c5b10b5e005a5a8c0130022172a4e9c43313a615025a7c37506ee21825a6c2d505ae005a45ec6750ce60b5416b88bc928719d4339852f0162250a5a4c2c705922d225a5c6ff0c492d265048017077219ca5a3c9e7092e19dc33982c705922d161dc801696870f9c22680490de210525a0c6750ce60b1c4754b3f889a25e2442c8850ded0b86315829d05460614170415b853a061415140dd833203740ad4b3d936e0a840d58a3c9603042429749c989fe2c044e44b3b8c4207f23adc3f9160a123456e84730eb611da587c4a10ce619dc0c98b0f002e0ed427784f906662ce605f80d6961f02a40568b0e966f0c3c14d4b359602146a599c5b10b5e083c10980ad002d21c60788870966314040ea8728965f099c1174b2d92c610f2470c2af08fe07fc47084129657))) (q (q (ReplayFast.packedGroup 6 0x11d268dc00300421c1c04a81ab08ee18c40754b578456108a49ac7e308e31a5c3ee422b8142025209ec22b027a3584238852b097e24d20bbc01102ed24d61fc8a4f07f2007400f83230a1e0c7c5ab8b2312692d5e00f801d063e0f7c27a846f065e0f4c30a493583da15ac540826901d6346c0a34471803a08ac6b083f9000e000c1b5801307560254238413d9ac20fe4115801f003a000c268886708de2d5c1c583d3012a0044051809f02ee04f209fc1d3126904f61fc800706d6143c2958d7f10da15ac6be863301d618f409f813d06820c626bfc50f0abe35bc6bec62b0d1535be31980eb0c7a04ba6b0c0071ac235ba6bdc3ff0c7e10f26bcc5030a7d35de40983e7104135be11584bf1add35d645b8d7384c6083a6b8c7d507ce1f4a6b7c01d000e000c5eac475012a004c1b4488d89a211d2238c4bf08e108ae00f81f1111a2f545ab83f9052e35bc287852b0abe08aa6b7cbd507f2001c1b583ab1abd35b64b387350a3e1ffa6b2c7350ffe358e4b38a6d8a3e29b43d680f70f25355632b865f108533a658b8bd297ab22340038bd50aba0db25eac4bf111a356c6aa800706d20eac2af852b0a1e07c400f8ce908ea0a5c075812f05f22f4e5e98bd49aab13442f48d631aa935462688d509abb21045368838911b07c400f888d1aca2d5c1fc82971aba143c29585611ada18ca04ec83b0f321f2c3d981d1013935b631c8d6b825e03aa4b3c4fd12cd08ae075812f045618ca6b4c84b0d321fc26a2c6570cb22112446c88d03e200746ae850f0a5635945ab8367052e0a3404580eb002e2a046a28195038615aa6b2c4bf1ac9359e5fa85f107b535966b1888d000e0da46aa83ab17ea17c26b1c00707fe11bc6b0c38b06d135760038d5d07160daa6aecd5d07f2357e25f846e9abb12fc16e80071aa122360f8801f000e0c3c2688ce91ab218d4446850f0a561584319812f07f203ac1b48297075611d2446c4d119d2356431a8d5b07f222342374d5b800e0db2674cd5b071633a26adc475051a19e26acc2ff1aaf355c42487f50d4e21326abc19710093556003836907560ec46a9c37d07b535462378d4f87f20db26a6c3b106d1352e04580ad0541352600b839314f9351e06380c1054535160d783209a87004c00a82de9a8307cc1514c13880a304a175c2eb05da217a581c10904de085a4b4cb0312d134fe26484c5004134f61d883b709f134ee180833e9a730fe45ab89e308ed34de24b83f9159619cc2d68905014602b45ab847713c6109a69ac6a70d421fdc4a988509a67185430881a10302157c0e54bd397a61fcc34c884e9a63267420883e9103534be00d801d0be9235646a864483d307a4004408181fe22c203fc07f010134b62f5868c9a570c5c0104d29884a295c0294d2789961a2a470c0490f9e23843fa4d2589f213141f14d2387c613e2690c6a11095347e0d286149a3b0f6406588a49a37070c0bb4d1986060c040104c698fee1a9c42546c38152035a005c6c3001509960f1826518d1345e00b83670841345650180550022043a689c1890399344618a822e8087130c0214d0f83d2079c00444458a960904322443f887e11125a2c9ed17d202b45a24d0b9a1611ca686c3f912e6342e237808b0726005a684c63708aa1c62366c2c70d99341e12f824d0f712ce627c8b3909dd1f5e33386650fad04965e68125001133f64b88cfd0cea19cc682c4a916990a260c2817680bb076438086f5051208840aa805c9a07054c2c24d0181fa083a67fc6770ce633f62de8b4c8eb31d6427e890a93171efc4c5878c99f718a467685eb0bd233e601089c98612272267bc82519eb1a8c3f44cf382da0082678c5a7177533b63148b7f0d1a323e06584cb191d2a06092856a8833106416a82d715011066318821519da1064482867899df13340104ced8c62014410a4ceb857a0aec00b4ce98cf2339e1648ce5858e005a671c6770ce60b244824a818c5a005c4828a8094d300745344ce197ba25c41638a0899bf17444104c318d9630c266ec2f9045d336e25987fc99b30f640104cd78a96154c3c84bb385420a6c0618bb299ab13f42a5851a99a7126424a8016981f13fc6074cd1831e044a667c0a3012d33365a686751997064410a4cc98d1a316c11b4cc78c5a0ee41dd842696030424580853107722fb2662c4f309ee0ecc1f14cc3898e242444a8313115e33064e68445080601b265fc1930322085a65ec8690b090f0e1e9832787fe11e4469846f056f029463641978d421a8c3f8417f816e11041fb840300a902de014806c813b08f408e854d09fa03dc28f87310e761cf437a86bf0de630a42a0821f0446065c09a81fd04020f0c05b817f064e027400c82b699770dac2134cb9893e128c00b4cb78d3e1fd265accb510a2196c4194cb58cae19844184cb38b12160c0d6817299572f6c6558cb185aa23aa657c5830b0e144c656c1ab02e532ae5ed8ca9894e21f2653c7dd0cd220b25edcbdb0ce52f565ea884c994b1f3c34e87de994709d43294ca18c6a194a5d5c275175501f6003839702e9010e1c980170926021423940278d5e1ab4021807d004d327e002806e98db03046364c9d814e035a64dc09f09e93266126879c992f0c5c18a8020992b076433489fe992713fc42e4c918612323e1838020991b238c33d4c8b85de07641134c8987c6) (ReplayFast.packedGroup 6 0x373e6e38dc5006e124469080cb1b9b12fc26e8d1f0041372e34e869b0fe1372624980169b8f13046e2c0371b7a00142028349149d370e19584f69b8302bc05882149b6700746d94dbf80c61f526dec037091a257c01b4dbb865a13da6bac1e31ae92676389899c9b73205c41287cb00ee1eca6dbc6a1102635dc3b487ae832f065c3fa86a7109136960f18da489330abc15487a0827b0edc1b88af306d60fe424c8479000a04f26cbc037091a365a68fc1b31a3d36d613685669b47368c2b34db3803e0c8a6d8c2730acd268e4d18a4e9b37007406189e308f1365e01b8d63876e0dc25f2c0bd09ed293e527847895e313dc1968652949f029409ec0c3012900de09e8037149e2f942908d8115e20d946aa8d97195f1cdc0044af195e2032c01b8be50a4236046cb4af1949e00dc6c98af0981b2fc410a4be5949e366c01b8af31a3a160c2c3862d052e11da578c46f08ea18b414b8588949f2bc45f28365027a355401b85211b02365c6c08a4f00112f9601b8af10a42360409e8be51817032c53d802097cb00dc5788521027a304c5f24a4f880e293c0104be59b26302c1b44af1827a00dc6068d9915e204f401b8c0d1aaa365a578c03703662bc45f24c0d85ba35845f2802117ce11bc53d83d9181a00546574c0b802a32ca5f2c1b3152232ba02ec021097e35b201bc13d00ba14ac01b8c0b1ac6365c39b8be51adb1cdc477846e9817007c0d581a517ce278c5ea847700120a3404583631ad92f562038c0a806f19cc01b805d17aa36be2ae8dad900e369e4048d8b8d2e200a6c4cd8b10061a5c3f088430f96205c41287991b121eca6c5c7e3108a2064425879b0f6a209c3e68d8983a636225fbc7a70f5e1e7c3ce87ad0f4a362c3c04bd5806e36aa537c69510111a165fb8784806f29bc02e852b027a0c1c0bc8bd507f20d9c69c80370d0a18d4343846f13c60f1c4778089002e2c5c2b581c3032a0cac27a403780ba148409e803697ab358c2908bd5006e1a1c6cfc46f1b270eac1a4836897ab101420388ef09822f5201bc4c1006d29be3398a6e9adb065400b4a6f94de01746b6855d196d35b65378bd298f7078c608823294df0174290813d14de0fe42608c7b0c7a00da537c4c114dd358e00e89e31ac135761f184f494df04f45378be718f711cc23780c313c630ce00f831894df0174290813d062e18f401b8405080e23bc5ea40378c6611cc237803711dd017609e8d9307f2355402e8d39012623bc2378a6f05f6365a537cd9307f2017409e8d39012623bc23784af051a19e404582971aaa0b8c1ac8c3318f60c840d2800906c2005c0ca80ed1a8a151c40488071ada1a643bf8a6e98f70fe4260846e98670c2c6cb48ef8692002202ec6731b2635541fc8d9f00ba348422c8d5c8e83078c109470d8e6a0c7e28d87fe80bb0c7c6cf8d8d1b26355417183590a8e369c19181b3034a017430a8343095e12f41d884e506d636b42b18c33007a08ac542891d0ca6202411c87411aca1dfc340870d1ac61cec3798c7b13de23bc0ff82af18e536b66cf8dab901236a64028695100d1d0642187cb0f6620942eb87510e821a026d3c31f1b2635541808d971b353696131875c863f367c18f8cb69b4709b4329431f9b2635546cf831f00ba06940d983f906863576211822b1a7129be34085958bae1fba1a1c4e10c2901766c983f9003e006c4f184750456108c02e84590ac901766c983f9003608ac211844900f606940d98d9f1b1a0b8c1ac85471b460c0422c8615076213b41b580050686025404c80a312ce15a41a088f1047236945378d5d0fc220ec42187cb0f66213428d851f01e219142ca805d0ec1357634a8d5c9b4b1aec3b386451009368e6c983f9003608ac2118d9f08b22f4a6d0c5d71085367e2608d9a9b3b1a943d04d9b9b2636661fc8af308dd0446088819493af18e44eb4d939b260b746b0836d080a357c0104877823a21da6c9cd9305ba04f40d982fb062206945f38477051a19ec6cc485990b21f2411d87f290b3215442c4d999a36185465b4d93827a364c6cc494983c625226ccc2dd1ac200845f38d5e9b2f12fc0104d959b2a198c32f87da9b2b1f8c33388449b27006c16e813d17ce1db63b68476845700ac1154d918d4a1f9a6c7c6a50fd1363653c87e10cce210a6c5c1d91b130f9c5b94d7f880e00226adc653065a13e2537ca6f10a11db61b68371000a1db268dc3b106e12d5e1d88614827b04f46ad8d5500422d5c6bf8d8b1a3535fe287852b1b11346e5ab813d1ab6355401083111a720a3433c82fb034a06cc0038d1b196f35f465b88509afb35a46bf4d1b8c2a0ec41b54b57827a356c6aa8021035606cc1fc8d7d0a1e14ac2c28b5713c634e42378d1b014619e422c80210366069426084e10c2a34864028d8d0d2a34826c6c8510d3621226aac0cb018625ca114c2290ca52d5e1fc800316ae34e252eca5d1aaa20ea6becd7d1b17144c6c04d7d8036356c00380031a720254009836a9ab704f40038d7d1ab6143c2958d8900420244065847513c60e4c1b44d8983e206bc6c3c16b01d536161888313004132de65b88489ad31a5c6b44d559086163c4244d459a8a35526bec13d1af9360e53286630fc136060d981ab0b0935fe3fb86a5109535566aa88509afb001c1b683690a1e14ac00983ab1a37346c6b0c0cb0186)) (q (ReplayFast.packedGroup 6 0x27ea593c7c51332207a4afc9d71ad5014e029846d88b2108a170c03706de359c4778af3006e0dbc6b382dd10b201742908d4f1b262d6c1d5846d0546274467581690c8e0b840568b2691430a642c442dd90b20dbc01b895f05ba30fc6578d0b11420aec6ab4caf8ce637d261fc67b1a42361c5b5869108de18ac2bf829a85bb257c42c836f006e32bc16e84731a16228414882bb187e2f4a16ec03706de257c6578d671bfa23bc1d582dd169233ac2608bd29bfb00dc1b7885912be32bc29086730982353c5e983ab19d532be5138caf1b0f289c4778a271aff11b45ad829c9acf2fd423681be944f07c45134d4f88ee0a442c441bf83e206fa61fc5e315ea1a4a4afc67312be36aa5f9c3cb07b21852514c46f08e60eac045801692bf216401b8e0291df2f5400448a190b20dbc68582c70cf121661fc836d07f2101c1b78d931c3e19cc316885907f214ac57683b107fe0df46c985610aba18c41f2836f00ba00dc6bf88a10be238146ee8129100e23bc41f8697108923be63c8d451bce231e425879b0f9a07445b948a18aba14ac31886290c5a1a3c43584d114fe17d242ccd4f080e00241b7852b07f235346c983ff1c4a18c4316885907f2364c1b783ff06fa18a401b856b0c9212fc3478d6690b3389c46346498c6218b46c341bf82e20a8a02ec36f006e079442c805d076e107c6698bf11452303202ec85900ba1164582804f00a200dc1fc836f037e2bcc1b58d5115c20ec425f800903ca00840b5829b05722ce20dfc1e50a4214ac1b386330c922fca02ec03710b20dbc02e841d037e07945798bd5187e15a4450800901fa37f45e941bf8a560d9c606405d90b20dbc01b83f90846017402788ef15e615a46a88ae1097e00240f280fd004205ac09181bf053608240a348ef8aca017602883f903ca0d9c5f88017053626dc0b081650122017242cc95f11de0db4295836f006e21645ea81e51c4219345014e21806e0dbc42c8bd506da0da4009852b1c4230fc4508bd29c4f12fc71348a1898222826c3c0210246361a477c8ef06d9389e0108d8714fe068c30a4129804204a46c34e258122130c23a48ef86de00dc29588ef0aba294c61f8e15196d361e6c3802091df0dbc01b8859187e14ac1b4801311de2f547108bd29c471d0c4ea4e2183ca0ae460c4d498bc6352270fcbf5001138762c18dfb0bed23be1b483b1098213ba42cc1e507560b745f8852b053626dc60680930be60594477436f90b2387422c8b050e820dbc1fc8af31bb538761b687418e8234dc3a0895f0ce51d0642c855d0e8236b270dc781134e1e7270cc3f91bb634e44f1801d0455385e1578aae8e8300dc70a885881cb078c13387410c6603943ae4e158c6a2daa6c4c37b087d090e08e824290b3362433988589c27007c0954e11889e1fea42cc8591b55383e1ea837a8427084c19882149c1b00c40044ac395861f8a705c62915c12b1656288189c13139419e4e05898611d405c84f4973b0e645ce4d5f837206525bec3991abd227e0108e050011216601b885909a6227c5be4d9f9936208c226881499371144227880a850f19741434b7d90b2134c64d801d16fa11cc1d580b91ab9326e269801d006e1a3c3148b7d08e60eac4f185e31b99216642c8521006e367c1fc8367098225cc2378e091c06219c1f18df7193602526fbc021011237dc00b4e038982380c2374e098982380c703c5e30d21291e0518a469b3f00dc260889f0982367a702c6310c5204a411b4bb5815a2ed2701c9e31bde13443484e0183b21f226ffc25908a219126fec26f042537ee2c181ad0b1137e64128817121e1eca6fbc5ef02c61612047c08f001137d62608d2090b321642b24df3820a083a6f8c6970f8d28be6cc8d39145e108a6f7c3d313c537b63e782e90f6d37ae5798ae0850f0abc1434de9805200226efc51319e616126e6c085011e373400b404d809a00226edc46f145e11da6e6c167001131de4f78c769b7b18c43148bcf046d256617787bc90b321644ac8672945f03141154859945e36aa42ac85510b21e726cbc7e105de1f2a6a8caf306d60edc2374a2f806e28bc3148b6a92b3125c4ac4d1f8bd6070430a4a2f95e60dac2b483b1076e35445be80210bd606fc30a42db85ca1fb201bc037076e0b6c68f8dbd080a0d241a58ddf1b36365c295855d13ae376c6e48dcd064228bc6d64de79006379634b88069bc7174c2eb883e9b9b0bec6e682c7196d378613882109bbb12fc1ed4ddb880a377431a8dda86df0edc246836e9ab315741b54d1f85b600dc6cb8dc705b6347c6ac8d209b9b06ac0d281949a3f365c29582db1b7a10146ef8d9b068e0d2401b83b70926005c6e6840508f20a5c14681950c1e347a6efc34b069210142c48d8110b60a5c66cc479019633626eec31109a200826edc479052a18ca6ecc1690b11375e5ef87469bab20644138dd388a2267268fc1951a3e18141ed80209b37032c6cd4dd1904a1ecc3a887ca981b07946064dcf818e00826e3c74718170b1c56542db806e365c29082db1b0236f40038c0b149d371620d895e9b1312344af4a4f880a293a12ec25d133907a63198a6703d1293e002839b149d0b6e6cb852b006e0edc6e280cb1b7a0d946e38d951b9e15742b084bd097e124c24884db0042005c0d581a5032a374416d83011b11374647d88b70469) (ReplayFast.packedGroup 6 0x1f12522c5b714892cce2948b329ad7141429e4d65814a11e26b1c2af03a60a0a68dc527006d33a668584750c6215ec1504c6d8576061c14d492783d6249a606ccd312e52ede1ab8008965707443d14a6d89a2225a522c4910ce5275e186830b00410e3e202847308de022c1c78016936f024c39b815b13390b8639782e1021926762478dc8918f168c223476d873217942c1474185f629b21cac395004119e64db82a1035605d2295c6991085148634a87b285c3063c14f4053880a00840488478806f0b8401b8d6300a505e62f58690812b2cac23c403780a612440bc80371c2a02520dac01d01763312096c76d0255025602983b7036a0b840968741080a0d240bc8a29000a00dc23c80a5012a005c00e80b9196e3314326833b03160cfa193c1850ce905e6029849102f1097653a8ac282f304b43a08349080a00140da8053076e00dc23c80a5012a005c00e801b017205e412e8bb710ea06140c0833d1aad09760968741069206d41a38179064e101423c800500a6029404a80b905c211ec01b83590a8e157c33c868f0d2218f42e786030c0a13dc224825d067e08e440286450ece1d0c1b6899d0ff10db63c6881f0f7e04746bc425d900a0db435188170f320974412436d8fce1fa43dc836d133905e6690812d0e820d2420281b508f2001402980a5012a02e417083b7002e0d1c003852b006e151c0bc885b10ea18140c2833d17a505e623c80a5012a02e400d801d076e005c1ac81790bf214845e981c7067e065411c88b7101220146cf86450ec6237c34a8df88a430edc052801718da10fc2738ce8825b06d401b852110f204b46e38052825b1484096852b05c206d402983b708f600dc2a38d9306d200142028479014a242460688071b6e2012290c12d0a56148417081b500a60edc522856115da364c0028405068e275c23c80a5002e376460684911a8a302c40188070d2e21143da8ac5118d302e31b8c80948b014c248812d1a4106f6275833c825b0b840da8053076e00dc2ae855f037a0da434780070c7a10d4234812d014a024401080170bd606ec52241bd85c206d402983b71b260da4002840508f2029400b8d1b181606f268dc52b181b015460641bd85c2014c1db8d93036a0da42028479014a148400b855f08f600dc1ac854717a6071c6758d1b0672308411c8d9f037a201434a8817133a20926afc78b023a1ef26a7c6990fdd346e0e38ceb04f20ce2597cd7910012b861ef8ddc90b330340f2818310b128be31e868e8cf3178c42d44698bd21a420dac679006e385402983b705c20dc433c8053076e0b8451480370a4214ac2b08aed000e11a424884db092612fc26f8a61196e005c70e85f1036928a62ae837092bf33ac14f41b5837224dc19e812d030a06d244dc7d10f121eec12187e48edb06a44af467980a612445144363858e226a170c48d00a506f66ea884e80a7014c20283490ce606f4237421b88b213ca0dec679006e38540de821b00a619e401b82e114c20d24202836300361db2386c9670e190d8e530801f06921014002836307c632dc517847694e309c41074a2f94e228bc04f864d09f10b86530801f06c20f8c00d845905c213e2542c639165d298625f84c30041215e0f28632837b014c1a4840508ee022c570821b095e19e400280371c2a12fc25e8021196e2a14617885704ea06f44048339054a1e8c5308b691bca346a42bccb710ae159a68dc813104226643e34c2f83ca0ae41388b578536068419c48578a560d8c6758857002d2a16002845906c2108c6af8161002d29b60e0833c945f291c538421b8ce6014c1a4834b098612fc0108dfb0cf21574202821b0eda15742028459145d0b8620280050846029c1158a85185e035a10dc05306920d2c26184bf004237ec25e80370cf238542b1855d080a001c00283590a8e11dc0458b5709c60b841b88015021e086c4ecc8091ace201a10dc4e504fa351425781c114a6185453085cf18b620244ec8967013a35943bf86811a9e1ffc53687f90e621cf449f821b089a1fea10dc8010436346a6a7c9670ffe29b4398873d0d9620043fc83e71a371e344ea87be85c30b8400283610846357c06b4b578692101423b808b04fa130c25f80211c2a158c2ae834b06b2353c68d84f90c8e275c319880903ca0a3c04e8b571acf1a643f2421b957a086c3dd4d5f99d630bc6acc62b0535353e2b1834b000e11641b089d709f2005c096860f0c06291233cc0530692101423780530692101400286791a9e11dc5708bbf0cf5353e6fa867900a60d242028005006e11dc5708a71177e130404f8b5717a533964c087bc85b70b6c3ec4b57897e0cf40e080208cf3014c1a4840508ee022c514867916ad32be423869f0fe531a66e58c68973b1a743f24b5797ba159255cc7a501ee1e2a33cc36319ca19e2514c4c11b55257e0d1819490b32fc414d485782c2357a1b7c85706db091c125878685c306840b081ad16ae005a16ec40515c22e746fd802080a700dc1b7885905ba19cc029873708de28a443c82e11ada278c57981f102ca007c295895e85c30dbc1d58d59006e32dc00482bb144d014e16e80371c2a19cc0298dac80bb1a5c404405386de216416e805d0ce60b8455c8bd508ee022c2ae805306d90b8601b836f1ace0b846bf88ee92bf14842b0895e987f14843194b5b8c6a)))) (q (q (ReplayFast.packedGroup 6 0x20622b2c01d0026123c1c58996899f059c31a868b0bfa00dc73081670c6a29b426788791922390c2ae89671b1a158c3fd85650fa2213e0ec87ba8acb0c9c1f387f8864f189437f889a82cf213c7198167064e12442b2856b8b5a19ca1adc5ed1921059e719816706b62e042b243778312063c19e435b86b6346c0b38d571c66213c2b5837710aa32445b54855941e27ca1bbce33109e17b41cc8e9516fe11ba1adc1670ac9009e0ec84fd07ce1b243128b350e860d741ad853d0a7e141c1bb81211126009c42f46098c4e1a2a0b3ce33109e178c34586910c7a059c7288d1b1cf9059e4278e330bc61a440b38609006e395c2b44713933a39920b3c805109e133c71985e316fe1a2c3138d6506fe157c31e862b0d22151c3ab860906e216146c085df1772324418c8c71173a3734021847b030a059c004803b007a3a0442a8cf708961c4c4c948558472083c42a4e81902e1a8c3f34a0d87f2125c5064e339d02213c7198e8a9d37170424d86729c67213c7198e819d36213c7408e431d4615a468d8e619cc23a72751ce9b1d02157c4278e5187f212342378af31ca2392474e85eb0c06399274ece7d0d21394624683f91cd6394430185e91cc93a6e40087d1100e3a044278e43100a3a043dd884f099e07643fd85470ff20f9c2258b911d353a064028d8d109e355c7408e8312963a7c74e8ea18fba1a843f04e9f907e1a844214e9d8a8e140c74e86a11c9e1f2c737ce6f0ec23a6274ec8210f8e39c4409844b1d371d8c74cc24d0c893a5e6978dda9cc3180c7304e839d062252740c84f0aca346c73e8e811a5e1a4215bc46f056e11e274ac50b0ea62672749c5c3020214ca6fbcd77107e37dc3d74e9187a60e7a121c7f10f8e090c3ca4e8f9112207a0fac0070a1a07d2745c4911d0e34bc7468629080e263c3478bbf1d16317a746c49114193a2e1e98474986700746194e898aea19ca743c49116fe2832742c7f1054e1eba741c3c318be24225dbc3d707a62eda740c48d1c7139f6246897295ab1bac56a449396a615d42498e7c9cff26742394043933a010c23749f3933a18a4237839307c627cc00b4e7d810a11d25c0cd1b170215aa6fbc5030e3d0f0e1eb83c2931b00c44c68c0d88f20eb42394b8187f2283c6698c0d170211bc1c985f2941f041c50745238c5e148c1074ddf9bbe37dc0044e7b8c7618ca73cc103001129ce2818a728ea70e643a94e7789fa1b2a73ac1b31a5539ce13780fd042d39c66bb8e530f8d36666cc8e389cdf1f8440b88250f960f9c0ec86ca9cdb004c1dd89969cd717ac18386909cd318f418a868e9ccf0c4c4db80089ccb11cc27a8e6381720082730c48d11d22e0427a822b817208aa72fc38b002d39761d684789cb7262c3c6824b0f7d33966af8ce49cb3178c2d28e569ac719746b1497392e62e04061822a9caf142c6c08585177214ca6b2c3990eda3594433448b8732122a193c5e30b4e0c9c3454c0783b20abc603413d827a36623b6ca3f0ed9395631e8317062a29b4010471f8cce1c7a729c1d90e5139466ed8e389c9f205c2258824945f0c3c517421d8a8208743654e33892238ca726c8970c7a3922725c7f90ff61e8c1f3871e9c93007400f85e906321a42719ce330c522832719c68b0bfa19ca267c3ff099e18ec7198a6d0d1e17ac723c8c70041390e31e8a6d1c85391618a868c9c8718f4345868f0bd634aa463c4cf018e030c46384789c831e443f682430f85231e31d88c69c7f13042498e3d81aa13d271dc311151a0022632c63d18c938e61fc84730456109a193c3270e8e19ca16ec51107360b7271bc5850c5e0a8a193c0110bc6189c1938cbc9c6b18ac1084e33899e22526edc30909a61a422efc4050bbd373631486870c7a2e7423946098c1228fc2d589f2973b373414b8318909f213c5ce856490e3125c1fc86770ce60b145a683b9075e376c5c0451b89fa22ec438851a9c632b7469c4aa181260022396c6631541122e3a98d0c801f003c396848a824b101420381249c5f09044bf4e2d814e02a41084a1b9436204a715c8210d2e20925cecb9d101138a60f882a09bcb18246f289249c4f074432f84fd01ee08f44ea8a6b956e1cfa39ac1ab05391c7e0e986ca82330f9c27e87350e3e1b043698a6b1196307c4c381e106b604626d4c38b1b520ef2710c1d30de1387e3888b3e990707042f38c82932f11bc4cb84749b5317f41ed4b9d973a20124b8c49712e2308c339892513c2028c69c8b80973b36a44aa8b9c952328fc2f38a909c0733ac17d833c956f1ccc3758ab70e5130ee1378105028d279661d89e5001130ee0f68c3a9b9333ac6e44dfd839209bc45b83388eaf0f843ab41c58b560712160c2c1020a079410749f3933a13bc27a809f13e6116a6fac51107361d4a674c08b133a33a46f2c0a909e937760458478838b0b040e28169020a06526eacb4d0ced372e3a588a8951b144c0f88a8c936f07cc4db45dd8bba0ddc29e4d0d99a634326e4c29d0536022c6e547578b5200dc6e445df8a221d5a08dc11b0bbe30a26e5c169002d37262d48393091e0ef2620c1831881371e1ae85a10a3536de2488cfe9b5702e46c3c09f01ad34d656e8b80995f03dc6074c6988a21fe2522cd190461213e6d58c69109e34d4522884a98d336ac4a98a4518d232ba6bfc01d098627a26b6c793134e) (q (ReplayFast.packedGroup 6 0x22cc0bb80ea840b030c6cd847308f20eb41cf850d0c66081429841f588e611e41d6839f129e07d202ec05d100d223e22b844118ba3202175c0e50c9d01763ff87d1179a03944678bcd05d6039444786551006017431a8e150d160c1c6dd83cd1739223e07288030d2e166c40486351c2a1a2c1838b9d07a60f3471f888f08f6232463b87f913ba256a5e6c2eb181d26160ec824513092b3e6c7882094eb18d465b4a03940a32da175c0e5179a08e43fc8a0304d609c413a88db0ffe31dc3e880458ff613f432e894d07ce113436587290e621ba438e873f1b66371c52d88cb05d61e2402287a29407039446d87d1179a29d413384990cba09b43fc8a030fda20743d5879107ce074c55786e9159e1b2a501cbcd14ea099c3fc82391b96280c64287a09b97395470a4a758fa229d43ff4acf8d32259c4a0883c94eb2f3456787fb0ff2197411c80e5140a202453a8dca959f2f343fc895b0cba08e46e6880914ea36cc63b8273159d373611c8e1505c6372e4278db387ce13f439486f711121eea5e6cbcd0fa1366634c87e2979b03945e68d1b119e33426c1c2af03a619743fc895b09fa35ee1f386cb0dd22abc3c44cd18caa06bc567c7ff0cba13f440487f912b61eec5678788829f07240a7815101c233440898341032228ea0d7c1c9029e05440708131036206bc30b84ed067d346e31a8e15197f29b46484bcd81ca28dc48d4a0389321f9427e81d30cba01240ff86e90d961a6456244cf83c6101c2028bcd099e280a02ac02b01420152127c2cd015e38d20f4c7950fba1ebc3f88e85049e074c0f4494f800a101c748847881cb03944a78491131e3a6c33985ad120a313e05180a913d211d41e384f496232b2c74d8b4c929f03944a78491131e19cc6f28193132e281c16c85c9157f028c054847509ea0e641f14997931e124455f88e3113a0ed4702899693472c44208494f81ca231e248898f0ce62d341d783b51c0a39b2447cd61132d059e4a78271157e0b3c3718747005b064465f802d041d049668d84e8805b00b402a40e582ce360c68d84e9100e03940b38d831346231c09285611af631dc70a86350d1606cc2e782e30a8e313c6c689cf0bea34bc3c483d3079a38fc4cb847b17ee09544478d99055e1f42447c36d111e262a6ccc2551b231bc43fc4c4f82ce200c70a86350d1617b40d98c4f17b1360e6c1816707f212342748deb1b31360e07289a31b06231e1ff81670c6a231a6c1c8070ffe039460787d101ca04944d181670c6a1a2c401859b10f20c241838d8318ee2e741e983cd1c7e265c23d87f90ff6277632e84fd07ce1b4c4ee87a29b07268c0728d7b9296322e607880698f736444094a4b835e04c22e9c8490ba62142291c1ed03de00220f4c8210de2204a092c12503d2346c29149cf8c6a21e43458c3318bd15966f185d11089148e0b384e987f2123415bc459084107a64d181670c6a049468d80e5139e07a470a868b18be34bc1e683d31866159471f8271123a22dc00b89970a46042c2748a4b0a6507a64e789a302ce18d40928d1b0a160adc70a868b0bde17b41bf85df189e0c6424981e90a66101c73c4c4f8c6a2e724e7c9a302ce18d4092856104ce078c6238c4f17ce273a5b5c8b71c5a0cea4d1cb6b100d049609289a307fe059c31b80e5118f21e47418895118e318c4524c2798ba27324d1c12501ca059c5b18cb6824b201c0728c2716d6059c31a8e150d1634bc62f8565079a0f4c2b382730ca6049461988b71c7e005c4cb81c309d20d02092c1e3024a18cc4d1846e984f059c0728b6b0c6a1a2c2f785ed173a303e4018bd98d4a1f925cecb7700412dae0728da68457004c00a8393091e010c4cb41198c6a21e41ad868a81cb059c08c89411012201c0b3822b02ce04644a08d830d321f940b3855d0ffe059c15b87d109fa1d5c2b1855d16d603943c487f91c961e8c37481d31c2d2dae27e856316d52e0639186d896d71e243fc87fb0f762b3e03183e703b204745a58c8a81cb09c431c80e51aea101c2028bcd099f038400440e584ce299c0f180e50c662e4c2888de88233046426789d893271fa434c882692e7205c3f389598d32206248dcd6710111dde34c87ec84ff00140364119899e059c2b1855d0a8e0adc08c822b04fe1fea115c3f9091a23a422c821b0456108a13fcd8d141e201c135863912ce1e2440088090ff21f443ff83e704fe073c0e98231045e1e8c6088c2705962f6213fc59304d618e43658b910e621cfc60789ad130e03b43d1811718f504f64ac87d28233059c15b87fb0a8e059c2ae8563099e0adc09e891b1326173c2b283df1b6600746c6880702ce15744b385630a8e1ffc3c4880110121fe43e8859307ce046423d89730e621aec45386cb0eee15c413f867092e7164c60789ad01da35d43d1491b92e61fea15bc63708ae0ffc48d843d0b460ada4b9cd19141d04f62ae848d027a25ca507c9671b1a20243c488010ff21f443dd83e7159e27524c9c4cf02ce36cc4c987fb0c72115c1ff891b1af60f3c15b49f3904e175c40f4993899e363440381671b660f7c00e855d12ce158c2a388930ffe10ac1358b230c721e2440088090ff21f4408c899d038e2c5c0c9834109d224743d18e4b0e2211ec59f41198b261f4427784f5089203544cb81190702372a449c8010bae202242ac8110bae) (ReplayFast.packedGroup 6 0x1a643e7412f892215aa02ec4c1095e017457b84fd0a061fe44048de703ee1ffc56b855d025e2c3a02ec4c10eee1244339805d09fa140c48f8b3d09fa2b1a02ec05d1846259a59ec5ad107e1a7c3f74ac78fda1a7c41b491f907a16b44224777898207dc27e8503196e2b1c3bb855d025e247a563c83d108a25562ae812e923f353c42148ab89fa1dde3bb883a808b01143e845f18d3e1f722b2c7cf05cf1a643f040459522130425f84c3095e074c02282e712a62b1c4aa8d950be21fe43fd83e710061b2439485650e861d343be8801101200843ff855711561a0448f878902a60b8c08b8b6e85cf0b9c47f4abd8fd21a7c41048ff90061f9434f880890ab1a7c40942e7892219cc2c681d300ba169c6ca885505ce1fea386c6810e1a1dfa173c3e70e521df43f2880911260b9c340485583a61f9c4058819101e21545d282e70f161a045fd877f0f7a1be411d8888808b2a4440384c1095e01146d3414f904e1a5c4104045967a1fe402285630cba0abc0e98d7b0ff5011632e82af03a607dc022814f104e207456b812f0f7e27cc17788ff1885053e1f3844d0db21c8c3ff8abd15ae018c3dd404583a607dc28b814f1b06195411c826b00892e162b1814f84ea053c5d54b3d92e62cf44138b578fd22d1634c8824967b201c1f381d3055e197436586e91ace25dc3fb4b2992ee1fb2587c843055e2c9a57bc953158e259a567c30718c126be23b89af177d2b2e31a8abf860e34b236ec50b0b4a360202ec55d00b919b60e4815089130abc32e81d300922cfc55782030cda121c244857102fa056436e4a9180162012527c5a50bc61a442c18d931cad27a60e982a712ed012e025841290ef167c07c88ba899f0ffc26745518aa221da2b2c5fb0ac914ae08c852a939f18ec63149659a6e259249dc93b11d633fa4b4caf712d1267e0088ce8932f18f4664499388b22c3a4c5c2fb16ad19e60f2867890f715ec43d4959802a33324a7c63b198525260f28b3c926b13446b241979922065a487c2fb185d046e2a6811a90b3005442c48c7883e3862094c1ed025122160088a9090c317bc71d4747838630ea143c1d3050d1b565278c12827f197409f452b83262d1225dc63d1869097613e825c8973143c749449989823a1a249c263129110e633e8d6880fb007c03e43a788722f3a156c349178104660c98be28103176c0908d788017002c0408119158e1244463898f0ce6281c55f8868840b142c2d6852d040a14ba155c80b0fce26143de41e99696261208cc00b0922231c4c786730326265c5038c4f05b1020600580810922308a040c00b12aa36dc248898f0ce6281c49280a9014613d41ef89e880bb2b2c2db805d0ce614343a3818f031627dc6a6861880f707fc38f86e880f30a9c38f86e912ed017674d85b71285002e07288db00ba0394040800b04e2232431386290c5601e445b848f08de364c1d7852c80f3083c108810b00aa39fa007c10317dd002e04080e5119e020402e845d18ee002c3f08817104a1ecc3e583e7089a08fc031807910a2365c55284930dee0aac15688df167e37e41d3800e80f307a408c8848801731dc005807910161f5441087bf0f4e0abc024823f03fe1ba437a807b0d2e209a03dc6351c2a2394171898a80f3002c03c893518f20d6c63b82af00f620221adc819027b1a5c409407b8d2e12643e340798016039431a8e150d161944472832d04720d6c3e8865d18ee317c5fb83cd133e0abc6c8400b81ca31dc68d8a65025e002c40587d50f7e1e9c41382ef055e012411f81ff0dd21bd4380898b027e239403d8c148017346c63b8809027a1f4c6b8879f0f6e1f6c5c8844d009208fc03186d50dee1c7403c8b85033a30dc1e08019023a002a09ecd1b101204f45328c770f460f9c07282af09721f1422680490a06189436586f30e222abc101890f0f0603b41ac88e50c4e14c225cc2af09330bbc249c049047e221209eca6518ee1e943de813d102221541578751047e1bdc37c86eb0e062e443bf8b29117e358c1f7868101b6055c25c84bb10c1046631a811911ca36344218b730f3107a631a8cbf10f102060408806825f253c5ce408180ba0204097891a82ef1a64404412f81ca18d470a868b18a206cc0bb812f0631020604081e9196d07d607689b483d31f9402e80e50c6a1944040817704da385411c81f503d22b3a0fac6a50fb907a618b868b03d217b464b41e98932317c1e683d318f607d423d81e91c4236720fac4f51b0e11d20bbc0e50c6a385434581b3139e0c6428584930a5a14bc6c9817681030174072808103ea2fec5ce89930fca36642958958973b142c2d2852d0a5e364c573452b87ce12645328c8503a625dc37486cb0a0614ac42241f581ca02044c98b9d179a07d260ac6290c4e11cc23c899d1b2616ec2964bcd8c52189c2d2894f045614b429783690e5e21d25cec65104ee253c0fac7e518ee07d43e987e30f3e30543db41f5893225640fa86990f9907d61f389850dee1bac5c889770f59020607286351c2a2504436865114da17ac64b831904ee030c0fa862d080e1014040800893bb142c2d2852d0a5e364c08581031965253e28585a50a5a14bc6c9810701fe32ca458c103116108166c98dfb02ef2ee42c4412f90f218d4072865110da17a42f58941140204bc102862d0c62101c20280090206))) (q (q (ReplayFast.packedGroup 6 0xfe424684e90982278c23745cb87f2125c4388677168e2f2421345bb8f9e1f7435287e08b4734543ae44ed8faa1f4c6b88b8f0f6d01c603887e686a30d443d544eb913a2f52267c18102e9110655e82a2871f1384327438b903a1d443e1437d904e1ed43a887cc86e32cfc3fd4351901e06bc594432382d216ac2c2409381260c8c39b434b80262942191ce5d138506be3d581d10f85002e0d784c1001625cc0d784c10016255431a8b5d19150b9e3528802837333ac19d41af808a18dc25e8457035e24dc22041af808a12f40058955196e18dc25e8457088212f41ff8c0b0b4611e422b8c2106a236ac1ef84f682cf074454e40718fd21ee4029c3e7171d0116321816700a6011417387a30646133c3e8405382ce2f8c02981e514a60ae4138821100e20be40dc8055054231042b181ae83730ae45298c450206042c3148055133a19e423b8d93141d01c602a886480a72f8c0b3805305fa0be417d8071170a008453087f907be0e3c2f2899f06fa0162038c55d00420f7c25f805907a601c452685bb0b8e267406a8ba680b30f7c25f8617038e0cbc4ce84f480a7059c5f18053003e006c02c8b8506961fe40dc85e7071d07c64a687fe8373059c5f1805300b22e1400f801b06961fe41bf81f10a8e0dc40dc434b8c7209ac5368915136e01ba0f8c1c11472185c6758e0309da1394275864f0696356202cc1c10aba016449581ad19d6380c14d80d50c56171c51d864e837307c4404405382ce014c5f181b9170a0e2c5308bc1004217943fc838f90121ffc4a681f1871e1e8a0dccad70aba06bc5ce85f907be12fc1e980711256293467580b3946a171a038c1c7133a13d423783371601014e0b38be117c601645c280b30a8e0e2c02989671a8a29844db8071144200841be8b51114606e4675829b03e200241ca8ae10f460dcc3fc8983071f1eec40087ff1c4e1e220dcc015091e06e21bec3df162e00dc4ce838f09ea0df406a8da9002d014e3ab8dc90c5e18c4530876d00a600821c5c63903d609ac48a822f1752319a059c05917c2233c53089b7016601c4510802107be185c30881c7133a172c0dcc38f07162fba059ca6100a600841ef899f0c21016656b855d035e2e7402c83e119d602cc30981b9038e1cbc08681f1053502ce1f08ceb0b76171c306899d01aa022c5da80b2837315744fb81b90a5d016630b8611038e16e42e3899d19d6035404580b309ea35fc02b80b7179612fc02c41af84ea06bc5d545df9b5613d22d4c62b0c4e05bc496437182de1d5c1b88a291c6e024c2ef43718b5228fc1b8808b1a82177a5fbcba90545177e54685df0011228e51e88a3000e00845f7c37d15c1267e4cf8a3e97c7059c5f089d89783007402985f892a706440894435933a0e3a1b4c629086a11ca1a5c73702d605841c7800883730d2c1b441678c8606e402282e70f46254c26781670fc61f7434b87e092a7190c02282e712a636b20dccbc1097e130c47f8be309be123c4ce80210372380a5f1c8ff125e36b25e7c0a7068129b649b82f904d6138c19f8a6d034600825e6c8030d3e1f9232fc65f10012f064aa8dac977f07446214ba385fa0bec0104b6f933a342a029c053012226dc0df800880a7006c00e805292ab12444c78955125e0b2467383b5113a13d471280d68b37212c2cd883c96d71ed464387b294d7004c00885cc83e706c42c5405983e6024c010803b0e6a02b402c49838f361f3441e8983047a03dc0e88a6a967b1ecc3e581d10f661f2c11f89a89623143c62647358e6a0a820e5c6190c22069c0e54ae383e22b8a0a6c113029911061ff843d0882168c04a424384861f72007c56104e6003a50ec26d143925fe23c8c7508e508ee11d897e961f1f0c3e2858f0f8d2c06314865095ef0e645f3847695d718d45004ad38ac209cc5804ac78a6600dc2974abd82b605d2536c63903d608ba50dc3751ad5283e2ae891e93bb134c4d7c3130d1d25ce31a8b5b14da361401084d310f125566eb867290c30c4c43047778eee07cc0498ad290c302440df801b09a6399c029c39b00a51dde2f7816f10c214441cd858a8edb0e646ee876c8647002c26184bf0be209c4260855d0caa277427184e10646070419f81b30c2d0c8e2fc83230eed133e00584c3097e17c426084af099e059c4aa8e2b12e60bbc0ec885515220f9c6d3883b0ba613f463f49739be21f2a4aac16710aa2a444138ac5107a1f3427e895490ab286c40c44cf8016130c25f84cf0be309c431c893703c6346411784e317460082267c7fb02ce09c400584c1097e130c403802119a207042a38563141e320c3ab88b706810b9e267879f0f9e002c26087e305ce36dc2f842e785ce1f8a267c7a3099e2c444b944cf8f46002c26084af10aa25cc6db849117b6259c6ca88091bc6133c5638abc899f124433b8b4d113a2f6c00584c30c72099c26789ae958f0f9c12e86810efa39c412e86810efe1b4c0ec869f0f712a4632e866310a125ce00584c113b12556226812e90ab002c26087e7103225546db885492ab002c2608972801f0424007814d82a205340d18130923f142c57547778aba09c446486110c5616e45b585c684cb0c541324471934226944c241ef83de01ba097c1d91702268202ec805008b2a440fb84c1008a01743f184fd0a061f643ed812f0fc22554238456b8fc6) (ReplayFast.packedGroup 6 0x2205ac5e3098202d21e0c8491922381a1b4c5ab0ee6184a05ac32316dd0256260805905d6021404985fb012a05943508d57032e3a8440b88251c9e1f2c2ef868f0d22153c1f381d90042189c314862b0b9e02d40698043045605ec06687b3048219143b187670ec21ccc37587430dea24fc55d8a1b0a0e0f041098377131a20ec2ce835d19a9084e0c6819306790336260804301a6177c04288b7067a070c0c48181031a084c6b788751bd20154066416598ca0592175c4c107fe24244fa8e46812b1ddc46b40938982267c175868f0042124424c8e891ac101761cc85ed098222b45f38b6f08f237d45504059900a130404a805d00b20f0c44a4059812a130402e80e501260da41e780590cd63a7a1e7c3690306024a1b4c0950982017407283cf00b20da404984898d4220821e7c36919ea024a1b4c09509820174072893506d201662f480590d210da6260893512960254049866b1b1a02143508ea11aee1f1c2818e7103b21bdc38e8763049a0214409844b0982252c3e386450293018c11185390865017602e84c1029224241e780208293052440041838d461fba0a4c7fb012a130402e88a302ca024c3358d8d010a052431480210cb21f9418480d31bb60da40c187bb0896278c322897b0aa61e2428183e71bb6173c069830903920cf419f82a504de31dc36586d30e221ba43a584d309121e8a269cbbf0f3d0da604287f8830708e419f8607038e1c4a0a4c66b1b1a1a3c0a483e719f20b8c3e787b90a06076439486f71a0e22220b2c4d30041052601089c90fcd025602e84c1029228bc0b283ff1212225401088af07a602544694165810a024c02e84c10d42235c49a82ff16da1a3c34889b70c4e18a42f483d306d2204c410846f18da0aec23d829b02ca060c0c08bb7131a0ce41ac88530472374a49ac8a30fc90da62608368922f341c4bd48d782920082451c6a301252236408844b103d024e04988068cb33a5c6ab4369933a11bc49a847282931304189809113ba0da43148c0c8127024c4cf805d09820524745839f96ca00820a4c491093205245ee85f4829313044cf868f092212641e9888d051a263a049c4c1133e1a3c24880c31ac222746bf405d898202144fa8e690126205442088230f920f9c175884d00ba211c2f58e6b0d221fcc18887df03b22e4437b88a280bb0bac4268659010a205426089f510460f9c2818e690f9217ec2c88d57060e1a3c34886290c5606b40d381b1073e039402e87df0f6207643648b730d761e5c13788d70292245c41c439f8a06130414d8ceb0572123c3d8846f03a20e04369874b14e50bae2608499133e06cc34740938982283435180931cd61f92049c4c1141a19ac350809314f202140728e6913ea007c3ee8e9f0f8e204c4108d771aae065c0ec839f0a06112c34886cb034e06c437482eb1d32214c2a988d70f290bae1758bbf0f5d28360498a0d144217ac24c8806944313047458848941b024c2608e6913ea02142fd8e8b1d3e36343e58e4f0a06153c7374093898239a44fa801f010a0c4434786910c4e18a4315899f0bd606b4049829b1aae3a7c15282b90576140c21a800914fe03b450686a10cb21f1c6bb87af03a209046184a0d902e21243d98b3d0a9e23146ff49f5921206cc44a49e387ce1d8c5c889c383b21f424cfc62909823a324c6c627158d134e31e84d313e9260e2f588e88d27370460c45d58e4610ca1e7c3ff018e030c1e788d282e70e6431386290ea6162c349800302e504862ea812092ff210c424854f1af125ce27d872892ab1efc12087a687831acc36286b1078201940ce49358116397a333c18302e904860908c288783006435480650781156e2ad8b130f2d0e7e41f86670a06006c00f80850ec61d847388df70c7a0e7c18a81e318b624d411b8407131924d60f18b9685bf0ce419f8ceb116e064c05482de91d318f472248658cee219433948a98dee30da1e7c3cf08f1226672087d890cf05e43d547378232332a349c01d073231ba245c25919310f3e1e7834d12fd0e2e69780c30d250bae42487af055e1f720bcc7c305b60e2a042c3f9010a130424581790982021417583f904561234506886707c6355c73285df860e17bc3484179810a1ddc0bc88610041122e2f186910d16189c49a848b04563a7436a848d11d235446aa85a51bbd122e1918d0c873f18f439b41798bda0e64456848a810b13041758179010a0e7c402408587f2123423788e91cd6177c07280848bbf39ac47482ff01221a442f48020873f13045068807072b1a84401417987f21304246846f070223a450682eb1aae177c0bc83e107be03941cf89e306aa3a742e785eb0bfe398c1ca84f301861124347863d0a5a201468388710c8a1d8c3a48801100e22a43ff408592aa17a46f78e631cca38e41f08607010a0c2400b833d059622624aac3f9091a11bc74e869100b2278a0bcc8e901220fe4246846f0bbe0f841ef839f072a0c440bc45df91d212342ef48a3930a1f2244cc3f91a6a11ca080c50f020214ba438c54b0ffd134631e84d090cb2844586476d969219da39bc3150d2513460f6889889170fe426885ed0732122c23c851115410bae31a873705d638543b684c10d151db62f68d8485d718d422c84c105d51d5e579858715e630142c547378e6e134431a83f90d160f4c246846e8e6f)) (q (ReplayFast.packedGroup 6 0x1e6a2bac341046a0a8431586ec8ad7178c2d38a3f0b5616942ba85e70bca00845c5830d018618042fe85770ad608d455982a1026218ac0f289530cae1bb63288bd28caf052c13b456b8cae02f406580c30c02173c2c682e305fa0d0411c8b9318ee2e542b587750ede1bb437c87790e021a0434a874509fa1b4c1f28479173a09d43d88b97105d2e7652d88870f021e3c5cbc463027d1d1611c87c31072221c13a87908ad7195c2c687450ad61eaa3a2c2390cae17fc2c686950e8a09d43d882af0ce211ec71e47458b9e16345cb854d0e892e5e32b858d0f0215ae157856a8e8b13f43a28e1b055e1c223a2c73f0e8a1bac37f888714b52e5611c87d90f6e1e7c34a87df04ea31cc3c2854d135a047403a4b938c0202f41a0823905fa195c06585ff05c623c413886950f2e1f2471e811d1972267440a882f107213f41f487df171f07645a58a928ad719c423d8ba6861b16342fe8303061a2e3c2b58b95172620f22b5c30d060615aa5c9c30d0b1a17f41818b8f172a2e4c3fb87b5174a1e6c5fd8bd2972b0c0c6b34b9398a22f4a5c7c83b0fc21fd45e98c510f662e945fd8798971702f40658119174d2dfe316858507a61622249c62d08020ffc1d7c5850b160ebc1ce442b88061004004430b84d224520a1c30b171500a62b1856104e600a4655896708b2002c224842b0d9e1ff409787ba8053158422c8b7f0432158c21587bb10122f340f18273059e124c107814302760ce401488c296ff191c2b182730b92099626584cd04ca00822e4c0e50c8e252c345868f1cea17b41e68a1116aa13d408c85c8825f1a4c3e8866903b204bc39484b30dee20244c287e501ca1b8c56082cf0b9312942e44a1d8c7228725b7ca110ce92db614e8c6d014a005a5a8c459164a108c568804c969318e40f182671726006c063812b150923b620288ec956705c471445058a0a2aca5a3c62916c92cf62278820965338444024b259972345a488c52f0a5a042c4884b2180a22c5e2518422962711444094b0d8322043a580cc6910091ae6424882d1026329c5c6847f0d712ba612687cc805300a45d049eb819627aa2e4ca11005a172229cc26f151622dc29c4ae199d60bf419e4acf902a11fc41749ef91c60cea276c4fd152a1b3c4f786250e521bcc38e84ed054e29b20c0c181039926fe22789be95931f540ec87be958f196447a84c7094601ac5ca4ac58eaa1d8a561c4c70d2124d649a84ee958318d44e48acf157b00842658b9e957703dc2508a15084200f41ac8b20953b2d0448284a7059219da53cc50b0b5a29ce339852d076e250a530ca9f14b20a9451489ef14da1ba420589ef00162982536c977177e1ee2530c7d10ffa0fa43348e7694b332a433b43558b0e21fc30a835507be0e7244cc6f90da613f444c4a518ce616142c384a50a220e72527cc330d1a0f643474a3b877210824acc01f064125262108423077217ca349c2c50cee25243498497892e002a4a4c2c50cea19dc1dd867903ca000c51d887d002e2524015895894770044057897c8d270b1433a8677077619e40f28bb3030e282400b8693015e038c4be467983ca0b1433a8677119a24142e180a51b82040c33c498f8fa21fec3fc898f0f7527d626389f48b1f1ffc2c788008eab19943aa4a358b5a142c57449818ec21bd408e824b0ece1d0c2a9853f0c422602518c8df15821ca2514cb41110228c2510c723086108162b085ad168208123acc1d30eb1239e2b188e694372e0c25081930ce528562508422941b2b744f1c2710ca922e621283b713d90326064806f074e22e24eec0b1095926de1d883b709e9267e0238412931f1134238498d89de13dc49ac0ab01ad19ee2508aff179219ea46bc1190162144429983b70692005c0c28588858309bc16048d3884219cc33b83b911c5228e22c8b0490c303842d1c75d0052168a3bbcac500b21b3a3b9c4ff0f891d2e150829b01862e223a3c2e305360972367c6cf0456202a12ecac304ba37b239dca931b7e0892389ca5910351b565c688068d9f08ac50a46bf8fea11fc3f34659898e13ba2cec5091262007405b4127824e12ea283c507016d130622a84990982142229ccdf3002d142622a83f70c6e2c9445a44c188aa0fdc2608507803a03244988d08898302dc0368423000a12a41b5449987ee18dc2128d29005200141f3c8b51c1e110a100c59d184904de08e8c3680eb0744398873b0dea1afc3798c37026e01d410043cf8a121ca20f9cac903e50f06317863106ad0dde26a89cc85d71d1c00b422b87d20f9c40d41ab9c56209a0cbc307067d05ce33983b509f105961e683d909ed039633a8cb10ce50336205800a816b18ac31884c7111d025612882b508fe1bc2049c50b16a614cc0858103196602261d68016810b2e0c33980ad120901763f4844b0fcd0166042800b100a01642608089003e17b402e81730d1502262608059012a02242ef80930bc6376c01040938982024c1e085df02ca0bac042881310421f1c0108197089621844e480d30fba189c314862b0cba010c115821306ee03344c687af106e111427e8e710ec5022602c816509820bac04280931aae178c3458b7f0d22189c31580b501ca1b545278369008626746a48473011206ac1e1c6a30fc906ae3838e4f0fea1f2c123883b0a9625ec010876303563604399858d0d9e) (ReplayFast.packedGroup 6 0x134e3f387a111c21faa21bc4d3073e10ac318862d0c6e10dc26b80210d1a193c3298a7f028a09da249c42b19e6124a269c403080221e426b84d5074e227a260c5ed0bde00821cfc4030c6e27244848457098e33b461588908347068c2e189050b82009447586770152349427941a38c5a0fdc20086730cea1294475818f15d9024e04985d4829b18dc2b089008283091411f87a080d3009422c89930ca5009632584d3029a009467087f8804b05343fc839f00d2068c012856302821e0c3e087b709da1e720a0c0250ac61e240a084c1073e13f463b8069034604743fe87fb0fa21e8c0318669047a2d2c11144ed8cd21d6448187e4873f05043ff414d80d2068c01285630a8e0504276839f0c96134c5f08a9f18ee0c9c37b873f0d0a20243fe814d0c6e115c32982390f760bbc4438788829b1fec3c4844d096605344ea87ba89a7009427685630282134a325c4ed04d60094325867515f219ca325c5bd0c16238c48c8340873f13b431a8acb073e2dec276453785ca2e3a276cbe1004a068c3fe80690ac605043e8866912760a12269c271059e256433a4069834601a43fe847187d21fe21bec78f07d21e2a034c06916460df21c7cb0707b501a61be8025071e115447d84990a1201a403584a115fe19ec64e8b1e871f0df41c7846d88b223ea1c7c45906fa18e431183e5034600942b181410ca608e41c783ed10521e3c55d87a8871f188c1f2881d0f1a2aec3d3437d8282068c1aa87fb19fa13021aac3ed0ff90d463df83ed0f810cc65208614864f259c0e58728831706140c5835485a709dc32942858ffe1e8c3e887890eb21f920d1c971001505363e287db134a1e4a04cc01d003617e2012c0990ca200940d18925113219dc1698cff029a09dc404821996ca250c4c18d2a829b026432784570132194444c867719fe00940d185a70282053432f892505a62f7440082850ffe1b3c13b821909fe1e8c3fc87d1155627a40e9890a85571e140e98780850b002c0a6c8d1013300940d18925113219dc4f082d319fe2f742d381410c5211b431c8c7712ce18d46ca8637008a1b3c19340258346169c44c8bdd004a18d46ca8cff17f631dc0a085bf0cee278404c89670c6e011436786250dfe1bcc49282d304ba02a4152835109a60df4155814d0892113427987a70fd212bc276414d8d9e31dc5368470813318a421184270c962f0c003814c807700ec0044025804a193c22b845900161b3a012c1a3124a226433b82d317ba2fec1c7825d0b4e36543278651047233fc63b80a9054a02640a0845708b2009437486f50d960cc43b98866804b365412e8c7706a2134c3eb86d30c4a1c1437f828306fa0aac4b680ed01b605f40128a6d0f3900963698705050a189437f858d171e088408b80250296183427a84af16b231fc29b8b34866331dc37a86cb0662219a3ebc7d706a213fc3f78977102125b64ef87a2871f22640d189250cee02a41c78ba710d90e3e457838f13f1250e69688f7915e1a3a269c7b709a61f4a44cc1a30b7e169c0a089608faf2b343d540cb8d1a032c34544e786120cf2198c4ff1d1d072e3eb87db0cd220aa0d1c673094a072c31b86390c6a0cc433986750162050400b8b4d11c6339c0c2818f0316097463b8613149a173c25084910d9e315c54a81a30296139c3bf86810c3213f41934619963a20a2273cc771131068e0d181310bf2001c4e541cb8ce619d405881ca866319cc33a80b10c4e072e32784a5002e062c2738618828315742db88f71286189c32886730cea02c40c58331002e0edc1d989f70282072a4a1c5b70aba29ca238c7b50f421ea43cf87a70f3a12cc23848f78b6e157430c88f70c4e193c273867291ef16dc2ae861912da250a0d1c1b10346184a303c6351871137e662801301563222064cb9d01921e6c34a869b0f3224ec3ca40c984be1e1c5438b9d04720c1406487950d421e641678b95067103260f183050c7a08bc06488af0d2217a462d812b01a6038419f8d75188e181c24f84f4819318f418288f703c607047358b9715be0ce426384e509c602a426f8d1f0192171c5868c10973f260c5c941978382065a5b6c3bb02322db25cec2590f012e5e0e08d3a972718f44a589c917252e5631e83051296272434684cb034e00825b7c2d716dd00a601485669727132c01049a580c609244d089a5154917562ea86ec9717115c50248b1800e143c4584a5f8ac2265251ac4711041256616789250b7e182c5e78a5e917b254c16a82d7120a19e64758672812719e42d68bdb119a22f4058809292a719d433b85c311d522be2658cee913b18e41338c5101ca311c2948566912322bc21f47f789661a023bcc6270c562b4a3a2c50b0b4a2aa2384c0a70e030cec1a081a503991bb628585ad119a19cc0588017031e235c57645d58b6619cc44e83b7146915d62ea86d88ad7180c27c80bf09dd0c3600e8958846b169c11a8806856b079415042358bc6169c51f85ab0b4a179c2f2802117160c3405e80cb018617fc30085fd0aee173c171856b107a1f3427e857504720ad411a87e303b21bb4478879b0a9a2242376c7e3046a08e43da8e3d1b7632e44ce844910322de441942b58b4e16942f385770bfa18042f185e50042030c05e8b8b061a15d411c883d0b1a0bf455982a10fee04c40e781e512a61ed415a87090296))))) (q (q (q (ReplayFast.packedGroup 6 0x1404b40038006025a036c00300d901be001806e87c71e3c23f878a86b71afc3f542e78f9e1a9c3ee423d90261a9c3f342179a4206e66328b92829b12d40338b14801f16942d68b530b96003c05a823d029a16bc50e81b915821c1430782e318661f941f182e71b7106e665b827501aa150c0dc85b106b506e6428821705c606e46cb45b1829e11fc40486970f5e1c6c3e34543905a20c434b8832829b053405a44a397d6274211ec0b50ac22d4c2d785ad0b4a128c22c8a02839b02a404f8ab2816b16942d685af16a602d40e684a3196d073611e81cd016a003c2e585b116a616bc2d685a50b1a32dc49b80d504d6112438082a519d6201c34b87af1026012435c423d8b5a02d42d28758842f1b3c41887cb102e374441286fd00c611342598a20839b073405a85ad0b9632d400785a512ae369c42887b30f961e642e981d1047a047444386fb0df21d0c3bf85430d020dcc66d84af104a02ec60541cd8ee61a141718217016a003c5a985ad0b4a035438485b10b5e16942858ceb144e0cf455881cd16e206846c9858a8ee70b8c10b80b50b622d4c2d785ad0b4a1c2467580d50e020cf432681cd0342007c5e28d228e131c243accda710a11c266c58d968d0b085c5a985af0b4a128e251845901aa2bea10bc5ad016a085a294c7eb07d21f9a26fc63509a32a3c204c9af00410aa620484d0848726843dd40b58c6a003c5608705034a02d413b8c58834b319418b8abc816b003c3078705158218d42e58b530b5e16b42d2858d170e115c12184e301a21a2c2f78318801f172c2d88b530b5e16b42d2858d034a19f431a85290c62078c0f281e7001e2b0438280b50b761ddc26f80d1063217bc154868a8cbf263c3f245bb89462d4226fc635149e19f43bb824309be0aa63f284af131d090e33e87770c6a293c22483e30fca201c15487750df21a9412142a9900e1dec32f84af09ea11ec33882a90b75197e40386a50b7628d43e34529834a14a4307c6350e0a0c4c1888abc8a5306945a985af0b4a183c2948b330c9a370424b80a9014e0852307c65f04e2183c28581a50c6a18cc56985cb0b622d4c2d785ad0b4a16345028a4f08b20f8c45883530e0a32b4342858b08f617bc34484f501a20082382c63510f21a342f788ae8d0b09c43f288070ef61f4433dc2a90ce21dd437c889a8cbf28dc0d2464993fa298c004460f84ce2ccc62842178b4a32da0d2c5ad0b4a32dc2d788b704e206942d88b530b4a23242b085290e12085a0d2c62b16a616bc2d685a50c1e2fb43158e2d0ef232dc45b8341034a0cea307c5ad0b4a09c465b45f58c7e27922e5c5ad00b2169402b8d20880f2a4453287e080af16c44ce80570006101c5a8800a80af2d4c02b800b00a2228a02bc05707f2002a02bc00b11462d4c05385b1133a2df42d785a500ae116469145c5837e347445644eb87760cec19c80ab031a005a26bc5591925131637183bb0ce906960d28d12892f13cc27c84cb07c5124e579876b1786160a215c1d109fa08f42a689b08807100416388811559100633b84ab10f9067e0e880f7033d0e7e17f833a866f0cdc2b1800b08b21954005827305a6228a19bc00b0592171402c8cb708b213a413a80370ca905060a0879d04a21ee2169c4e9091a38c2164c00b0452279a142c0ad031e083416c4115822a01646a28d950453125c005867719ce13ac2e541b594ee135c42141a38c6a01a208ac1a3022a20aa0d1c6651001057e18888ae8247338c50485c317bd045633287fc806307ac1878a2f0d1a0f6469785f5132e06b459b82a3059200c404b40bb84520ffc2018401085618c41f2863708ae048c46d89370a8e194c11c8275034600942ae8cb51012201c0da837b017612bc264802102be31dc14280ed022a00541ce888512ce0c9c31286f70e7e1bcc34288bf14b62a9c3c0428598ee00841ff842b0c620f943168a7f09260c9c4b3873f0efa1b4c31286850e0a1bcc52d82ef171e1a0408b8c7d01d6054c6b140bb804a236c22b83f707fe100c21f8c2b017613cc27b83e10c1e277444141b587ee0ffc201801d098a0f7c036843f09ee13bc1eb833701aa12b41dd86148347048c22b86370ca609d446d81a312d2159a0d1c2291b59057e0b582fb0546333c14d41238c6e24040da84c50992008422b842b0c6218b431b81a30ac2158c091865f0ca60514075864919e6057c4758864834706d426284c9074e115c11483ff080610041f28637034600942ae8cb50baa227c4eb82848347115c2b381a30cbd06d622b863700d60b4c46d806b08ae100c2008563073e10fc0da806c8cbf08a465b464b886e0ece0b283cd1269096e21b80bd198904a6094825504a21e1a094c7a104b61e02035c457080218dc329826d073e10fc03583b3086e00941f2822907ee115c31b865304da193c200839f087e01ac1d984370aba0ffc215862d196a192c008811502520a12325c0d709e613dc1f084ac886f331426f80d68767115c11483b309de13cc1ef86c30cee32da1d9c4570c6e193c11483f707fe10dc06b84f707be0ecc2b381a3095910de25380ab09ee0f7c65b439f86f60f2400e898c845310041cf843708ae131c4fa88950c96325c1eb82288c97131c4a78c7118663622114c637045210fa2eac64f12f2194a276c4d50bd2225226bc665106110de50c843710f1) (q (ReplayFast.packedGroup 6 0x322a049c0770fa2009c1718635025e024c37b87bb0552239409d42a98f121f44102c1d9021b092444340938f7604bc03b87d1004e19f422b84590eee112431a80590552003c2858ac11b021f9445782451282200c0498a5f040a043440340938d4a024c40342a983b20454394822d8a06200209dc9850fc904be3ff845700ee1f4401382e30cfa11643bb8059025e13f409d82278ffa1eec3348e52827718d437b87bb130a07643f28889143e09243c4412f80b2115c22c867d0eee01dc3e884fd0f76076409787290cd21ff2097c0770fa20164224845708b219f43bb8c6b02761eec0ec824309fa009c17186f70e7e232c3fc87fd0cd212d4031875111121b642ba82270f4608e435e8375025e218c02086d4827713f43dd87250dfe1c7403b87d10cfa115c22c877700b2076439483270cd22b044c287ea80ef04ec01383130622008431a88af0d160f3418782e308b2256c40386930f461fe403b87ba8277009c1898311004218d4457868b0bd2200c01382ff17b1009e22b8459089218d4382895b004e1a343bc88791a5e22bc26584db035a00cc0998693121e322a099c879095e1fe409987a3100e19dc15289990f7504ce33e877704861c7446f87f900b21e8c59f809588fe1ff2019c1eb17ee265a013c7050cfa115c22c8777089201643e880950066009c3d187fd0cd604540e982af10021fe4281859108fe012436585ae82530954124879c821b1ff43d18b790ff1009e01980950fa2256c38281150cfa115c22c8777089218d402c810d0266090c25786910b9e2004281859102521cfc3fc87fd0f7611fc030855103b21e242308a5f132a0ac43ff8547004d04ce38e88010253213c5c8410d8066025422c8a8518a2099c0f1890d182204ec0708b490256007c0d886910be22f62019c80712b6025438281150cfa115c22c8777089221ac43c84af115e132c26d84e3034e06c433b82a50066090c3fc871d021a1b8c32f410d98ee1e8c3948503164d00ce33b867303260a941bf8879095e17ec4358d2f0fa2045433e8777089218d402c8a85137a219450382a9143a0e840868129006619343d1813303a6265c02d83a7086218cc4b9871c826718bc0e7853106b22d0c3fc40338ca208bc1168527078200ca04ac8030e0a200401287d112b61c1408a867d08ae11643bb844900b2140c21681330472099c13584d30f46074c38f82a70dd207fc2a28095100d1516024880c812b02543fc413392b6140c22b84590e0a04542168545026600943e8867d0eee18d451b85470aba1c8c3d18a8503c624344308c468e47140c38f88070e6232bc3ff4545804a1f444ad867d08ae11643bb84490c6a01642a28bfb004a1e643c583e30e461c7c70f47238f0219446238a8503c624342ae88608a8b08e4133826b04da134c3c0879905561e3c04a878a885b140c01287d10cfa1ddc224863500b210b439186250a8a1bfc11c864d0f3e1e2401287d1143e26544c284d28f3f1f2c3e087bd0f062de44ca879c8e471f4463b81d915d61e0a2a2c6350ca2158c3c4442d8a0600943e8867d0eee18d421687bb023a076436c86c90e461d0c12184af0d22173c32885471af110b609985030fa219f43bb805904721e7c1388c770d961b6436486250e221c8c3a186ff0486339425786910b9e10b43e5879d17321f02216c11d085a15123cfc7e50a061eec29bc11d0a6d1de65ad88af10f11dce5648b730f7d1dbe3998cae80c30fb425a806108611d6631f84c918351c261db8c0889bf2d6c27684de8e03004c1f083b716711bbe4578a2e8cff18dc22a891c83fb15340e880f703fa1bbc37487430dea269c33f88868dfb07444858bbe8df727ec457868a8bf3184c52685f88ddb127c4f643cf83b60f3a2c9c8010b261ffa35fc1e314890cee45b833b067203540e380168d7322bc34840c18d72030400146b99c1a030400242b78c520ada273c0d309cd1a1635187ce820714bc488810b02060ff230dc0c700dd174e53380088b9718e40d287048b77157432745b588b219522d9c50d001110062008d0517b5169e1ef89308acb128422c862911a514ee310853b0445129607885bb16610b9e25282e70397172c0e544a58fc2101c02c877a85cf169c2b287e30b6232ac3cf82e70fbe19cc25284a10dda1f4c53087d885cf15943f18a9f03160b9a2b2ca9f0aca1f3a2d3ca9f0f9e169c2d885650fc516c631e85b08b4f1f3c2da88eb0b4e1f742d988690d3e1a9c3f187df0c6a1c1452c85d3149e1a240548d5c8ba701643bd87e103161f74655879f0f9e174c2d687d90c3616c435387df00d229843e9461b8fba1f3c31a86a70fbd174e52c80590ce619e4253818514a232f43138d26831701642d385e31846129c47584a5031629622cfc0ad10d1106620c8103009d086631e82188567167c15980f9167621ba2e5c0591b2916ee30d861f0c462ada2d8c1a518ca23da2b2c3250aca329434f80250fb916be388876f082619c440b4549809e18ca018c059006101d612480748a87013c5a8438b818a0e2a1fec04f0b750fee2a488768087130c021408589420212090c5490241011602c8044828707ac0a1409787f62b42027c3fb012d00260278008810f021c004408d811a002201cc039001100ce0198008805f00bc004409787fa0022015c02b001100d601a8008800b) (ReplayFast.packedGroup 6 0x8fc3c1415f80161bac15781d30406057c4068829045a2abc3e08a1d0f1d057e10186990dd6074c0af87e7101e04f42ae8ad70f7a236c367823f0eaa22fc40880ed0e89057e34c867d0dd6237c23f83e90d2e1cb427d837d02be08b459f87c716be053a1bec2af07d211fc0e9837d0fda1bac0fb8b85155e1e421bec771055e1974338858d0dd6237c2ae852d0a5e0d64076841113be112411c865484071a6432e82af03a61a5c27e87290d9e14a425c880d105a080c1be84571755080e375873301ee1534206820289731b3c37582af03ee0fa4409845717562ae43c5825513bd12d60f18bfe894730b4212449994c600221abc3570075118628081df0d950dae0038513074101c63f4836b00e110de0d584b30d2e20c2218c7f10f8e2614410442d905611fc408441f9492202a204cbb9003e0ab21facbeb0c650fce1b284a287a7115433f8498876710ac39f43b18186000a1d3c1e50c9205c443f8ab2874316142c483d307390dae25987ea86c7002c65a42b78942159415b876d10c90cb625082b7170603941dc8b4c8623002410842d587ee11544f6870908490aa61f6823f03a2300a13fc459123909b66f1826d004e212a136cde30ba2009c422425b90921744421422d855e2efa0d3c1a70e6a11cc23b83d10041069e048888a8347154c3aa899082bf19ac019410b94120b5408541458a1e16ca085c4ab141224140858145042a18bc68783650a650516504810b0956241420f8533097216ca09dc63b112a1a341888a8e826722bc204407787ee115c31b80771816110c264813300d602dc37641338c6e115c6d188d880ef18dc22b865311b202546da8076812b0fdc22b8b0a80ef167422b849908ae18dc46c8db10ca501ae1fb84570c6e302c22184c9016e09fc1b58424807302b414f4033996e009e0198635004e194c02c89c9027622bc09983110c0e06b401c80d506660a6c18a829e807300cc09d88af0266181c0d681a70b9e0c440138077126e131c31a891d0b7628142b0880312d22b0440389c9022a151c02c833d054a0aec15e88010b22025403581cf0ce20a8c3ba8003000a1c5436080390f460db45978b25167e357a04ac027006604ec45781330c0e069c7018d3d06220cf415e82bb00ee25a4403805908f6051404a87f8828b009c31a8033123a01dc2a18c49085104ee5608635004e01dc32985bb0d1621e462f832d02c904ce0138077006624dc31a891d158225a43298a050ac2151c2dd84c7115e201c40183070d1a173c63b87d1022a0c9411c805910021e8c157806b0266206c3c6836d090a120c3b9873f07e60fd456a413386aa1e245b98aaa80d7140c2c886710eea1b04369835506d900ce03b80270c6a16ec019860f0e0a172c007850b18663604457825a806701dc01386350b7604cc263803300d60aa4697864a80d7131c03b80270c6a194c2dd826700d61d64605843707922632019c0270066253a099c7e500ee009c50285610f121fec116811500ee009c31a85bb00b21ff440183ed0d4a201c54e88bd03461f443d187f903a60a9c31286f3155d02ee00b8cb909de0ec42104077817618d4013865304e6281447d891d00ee159c01285eb0bd2178c30188af0042045427784f708f602f43bc87d1100e164c33d87e4817701dc0138a05017621e40d981330bd2180c5f28020826718d40138653140a01dc2b3827504b600741d940bb8c6a009c3298a05017601dc26688af0d1217bc2f581b1035a159c13a813b06c61e8c31a80270ca628142b3826d017605143fc87fb089a04ca0a2c635004e194c5028567028a09b44b381150a8e1ffc0d18a5d07420d64210862d0c62057a1d0c2b116690d8e02c83e50d9e108c2108c9d1a7a125a09dc077115e17ac2668635004e194c502856704da09d434484af0276322a158c1d10f7504ee03b81ad0176016433581a3094e23ac158813b0fa20b1c1b1829b062b00145f5413b84fa197a097c1b31b9d02ee0138077171604bc31a8653098e159c13980bb111d04be26385eb0bd2180c01084f7017a242203bc63516c2009c03b88fb0f7601dc31a80270ca609cc11c8a05123a04ec3ff8059025d0ac602c86cf034620941f68830825f1f440ec84fd0ace1f9401282e5100e1dec097877b09fa14dc13bc3550ff5057e075804e825f1e3c3c6807987da300a03bc635004e194c11c8a05025e057c09d87d10ffe016403b82750ace009403c8705158604543d187bb04ee1e344128593180d09de27e83550d961ba43c4875f100d01de3ff8635004e2814097815f0276016413b85630552131c03b86cf03460ac441087e90d4a2092158c3ed106220b435287ea80ef1f443dd84fd0fca18d401386530472016417287fb0ffa01dc60142a98d2230cc12d42778c6a009c329812f04ed057e31a813b025e31da09dc68d02be1a2a097c6350197349c06588e90041024e069802080f30c1c1848021115e009c1ef8dbb194100ce31a830f145e1a3448484cd115e132c0d6803280ef0454334860f05cd009e22b87fb00ee1f4401384590c6a024c18285cb062a22bc097802500f2287413686510b9221943fc847b0fca1e8c0e982a704a21bc203cc027012604bc01285cb060a01dc3e8867d08ae11643bb889d0ff21f9440087a30a06074c03c412f804e024c18a8317004222bc1828635112e))) (q (q (ReplayFast.packedGroup 6 0x1234022438197ea0eb41b540c984c203221bec2330c3608ba0d2c63d0bc631940d286b886b732e457e43519186186c54243279c021f7a18fc58b07a20eba182c4ed060906860608442830306840c0431985720e7a097c6430c8a156c3ca812f106d02de05b896f04290c16735802085bf0b145c142af89aa11a2084c26f0abe042433642878a16003c507861107be0ab42c1408d82e205a404680830722005a141c487153109de24f8b1a82671bec4fd85e9026505160a2842681271a0c5b680928483021c00b42138c560afc5a08b6d0ced080e167891911e1070e2af892a833707ac66e419983c60b3c6b941838c7a078c629413f859e29c2097c5590c89041e52380c0811f023c261847281f709bc36840ef8386005a068c52d0a5e0d9c07f810707fa005a04ac40313cd00fe01f88090d2a025203fc4c70bbe01fa01fc03f012b008c402407f8c76273c67c403f872a016401187710cba0abc01f858d0ce211ec03f809501f6060c1f680d101de066a07dc09500fe1dc4157865d007e1634338847b0cd6074c0fb827d01f622bc2f58307038204bc30b8199047204fa0ccc3391a860b7a09fc5470c3e0f942c686eb0e6607fc01e842706b2149c18f40fb812a01fc1f28771055e197401f858d0ce211ec02c80230e061bac0e9827d1cd6024c34882e306120c1409f845f01f620ba049ce6b0125025603f8771055e197401f858d0ce211ec02c867d004619ac3bb8acf098e1a8c1ad8e6b012a024e2f48093174d025633e807f13e21dda03fc771055e197401f858d0ce211ec02c81d30e5201fc068809480ff19740e9803f0e521dc4157858d0ce2016403f80958a0613f421685a5101e11fc414407f8cba074c01f80950e521a8c13e80230ee20abc2c6867100fe11ec375819919f6080c735869106120c1407d420399f6016433581f7095e22bc183812f0382185c2a3820309f20cf410981970892350c00b8239176a19143b0893f084e149c1938c65045b090c10fc4fd1039080e64180d50b8e259a097c8af060e0ed430684e109ca04ba0ccc50309fa026c2d287ec825f084c00b8bb519f6108a07dc02107be0c6412c8e3d03fe171c01e842715e60ee41c7409583a6008c3b882af0cba1634338847b00b22b3c068809510821ca42d284fd10710346263845307ee19644e685a7084101fe23d80590bc617a42f585ff115e008427a80d10b8e0c9a01fc0590046074c01f807f01f602545c88059105e17a41f4881511ea04bc48440fb80fe17a42f58021007e016401181d30d4603ec097830903322e4447a819a81f703ec484820281f703ec01f420380b209da0cdc18307da1fa20ccc5291721060e41786a30fd503be351882280ff00fc33e80230dd60abc0e981f713e2032c07780f90c5201fc4118955172207fc0c1877680ff008c02c81d3033201fc417419981f218a406589f100b219f437582af03a603ec3bb8351048207fc0c1c03d02be22bc68f84dd09c2108a0afc6911922244c1ef81c7065e32e427a40fb83a62e4207cc68d191e1a2a077c05901de1a8c3f5807f0fd103be02c809581de20ba01fc05900460abc0e9803f0136178c4f88095105e208c3f983ed01f2032e31e80ca81f3008c381865d03a61f2439482e509f6340c6b140958bc627c432e8703012a0e0402c87270cd61a8c3f587e907da1ca427d858502a60a0c171868d0d221ae431484af0996068423282ad068611ec210835a8137060c420403f80b2008c38186eb0ee2197415781d304fa00fc07d8593105620d40af8671117e120c24280f90d66026c19340fb80b219f439387030dd6197415781d30bc602541c081990d1a242470386b901f618a425784cb1a3e08e415684dd09c207fc21087770a8a1ca423284fd08fe203a0ccc2e3060e358c457815315ea1a2a07dc5e31c0e1ae46418196807f008c37582af03ee00fc07689df01f6057a0bec50b0bc616120afc259108100fe01f8309060e0084457891307be17a40e3832f09ea13dc65c815f0c1214ca0afcdc51b2605761a383da807f19ac01f8e6b0d2217a4010815f02fa0574297417d81a626dc02c86050c06139c27a84f7083627720afc53302bb189c347403f8cfa1bac32e82af03a6131c26588af0bd6347c0e084dd09c2139419f823903fe00f40ae8533085213ec01f415d80b21c0c32e82af03a60ab404a880081f7142c2f185850e5e03ce2af8bfc81df01fc41140db87a20ab4299409b88be2ad406d8286812b161c2c181530c4e26cc141407f87da2e4201fc7770e51008e01180271011008e6c5815f08b21a6437582af03a6008c01f87ed0aba195411c88bf03fe03b401e807e807f057c34c80230dd6197415781d309fa1ca401f878704aa1d7a01fc45903ee158c5fd88d902821fa40ff83ed007a2c143f5402382be116438186eb0cba0abc0e981f716462eac09488bf03fe03b401e8b05007e1d7c03f88290a0a296c50982ef0046358a03fc4590aba16ec3138629162e22ca011c6eb164611645d5812903fe008c04d80ef007a03b43b880f30d620e8c24186e70ce216342cc815d0332066c10f86f90efe1a04231872909f62aa422c8b051646186404a806a807f1bac15781d3025207fc45f87030ee219743c1878f14260bbc01f85051ac605f406d807f0d52120c36d86710b4203ea094c1f70252) (ReplayFast.packedGroup 6 0x1d0c104420b81c204aa104c3731245079e0f38c1c83fb028c06041ed81022d3a0edc7630ec2141437a89c48377154c4c08644836f1fc412387c682e70de450b40bf894202b40c9801702e60ed427780bf0772108402786c30dc631220d8c7e50d3a20220cac62d08450626027842282cb16a435c41618ebe2374657411184ce00042368c46802b00540e3816906d60442083c00104d6245417c8107124d04de09b8be882a30f045f5414183ca2dd201bc059006e257c14d838b062904fe05782d70421008e311861d0e7a24fc011413793da141c284413587aa05fa094c1ed06f904961db8b0700d5040e00081e502e2152205ac0b507110406000806881a3002421140b58e1e217a04ec453158d026608b8182812f0a1429940958ce619d425488e2811f144c2c4407581fa03ea02bc44f103900de17f821280470874219400180ea00044b48a9f12ce045431b803700461b3c1d1862b00ae11ec47582d10cea064409f87a303a21b6435e83710ff1015e03a800112d22a7c4b3802504da045431b803700461b3c1d18635101218e433b892f0dc60a943e88c7705de189463f86f3083e2efc3d140018c6e00dc1d186351012000404788070f461fec3fe847f0e35000631a8023012a023c04e844d0c6e00dc36780970c72090c38e88df0e4a1bfc3938cb50746015c4a68099023a1ff4403847f171a11940318249082201041118345074a076c0004099804601d404a81f10a8e023c04e844d0c6e00dc36780970c72090c38e88df013218ac313878f0f320f8c5c68411007a0d641cf4057812a1e2431a8023011e02742268637006e1b3c04b863904861c9437f83a310120474031824900ae088c17b82f50c42076c0ee8b4f13a5027631b87fa812f18d401b86371012336c3fd40958c6a01d440480951756379a04ac63500ea202431c86471bce09c40e488e702a2038452581311bfa06c451c408f80461fe203ac7e50c6a202434c869f100600944034023812e02743d186370c6a0e8c01b8075012a11645d58025100e02d43c4855d0b6a08e465a880903a2221c37b86f900461dfc3e8808f0ff61ff444987f6816b18dc31a8809074600dc04e809508b22eac17787d1011e2cac0128cb5016a1fec40083550a06189205ac09d0f461bfc22c8095175601d42ae85b504720e8c31b87fb0f12018c09b408f813a025403a855d006e0a1c05a87450e5e023a04ec075012a1164314862716420f6a03ac09500ea027431a8037004a32d422c83a30c6e18ac04b89e304e2151c080811d01a2378410780ed18821fec3ff835509fa09240818135036e0ce41a082e3017a2e3c5e882a10fa1040e31b87fb006e0e8c31c862b0dc21b7c11386f50fa21aac02b40d188b218a45908095006e18d431b88b7059609dc05d80d101a60cd45f984d88203025403a8789013b158c13985b4812f025431a802513b101d604a80250c6a00dc65a8459074618e403a809d064a2eac04b83ed0f4604a40e880630ffe13f431286ff044604743c4409d88b2025403a80250c6a202445586390282040465c847b012a009431a8037196a0e8c404862b013a025c3d084b307da074460186d305c60974395846702b501d60128635101218dc40e87a716ae0e8c11f84fd0c6e0094412863510122eac3c6811d01ee153403a81fd0cde26b2080c095004a18d401b8cb508b20e8c40486370c5210841ac8101020620743f487a717561e3408e80f70a9a01d456c41038c7218dc31a8809074600dc04a8025196a11643148423007a040404b83ed15ba04943d087ed0282074427e806302061892092c62908b2108c56e86370c6a20241d18037012a009465a803d0202025c5d587a307da18e409483a300c60e8c0e88635006e009465a81030c4a13f43ff41038746074431a88090c561bcc37f81ff04422a9415282e3053a1f4204bc09508b200dc1d186370c7218a441487eb0f522eac09487130f1e047404b4101804a2d1404ec2e9004a018c34c883b10621ecc27e83ed03a22d2c11d40958c6a025404e8cb681a318a465c8a3b002d027604e84590c52285419684a10ce619dc2cf82b6813b1164314809d010a285204eca75012b159404c4045835612cc21b882c80871e5434b8798806f00dc0218637008a025404cc6351b59025e21588a8806f18dc1c7803680af018c1248224806f0b2408a8637008a18d440486390c5618a402b8097196e228c2748459066e231c1ac8d3904fa024457981f108de12bc25f802101321c042f98161037600dc5f887470b1a1c346d086990b2900de01b8655041608240ca40999ace027204bc637008a18a404b8421084634e404c80371419026631b80450c52025c2108423118e34e44a4819114a62b7204bc63708b2011202bc2c90c6e011431a88a309d211640928d39141a015c05085c7196d015e0508629012e2c94080802a808718dc022845909d20e3c313809900ae049404b83670e8a0344081872f0085026631b804509d20e3c31484590c4e1d6c5798b211c16290453e408f8c4e14b41b38365008614bc22c86350c6e18ac3148099011e32e459284231a96029c0b2408f8c6a18e4315818f03121d2c14d82fb0bf1010e31b86290c4e0e842c2838f1482023c080804287b715742e38910874718e43dd439f9bc214b42dc88b682cb059426c84f2871f)) (q (ReplayFast.packedGroup 6 0x3a017c00104d600bc01d8ae30a2605c4559814306d609246c08b7f174636141a580250bed050e135803b1566040c0b8851302860af4675832b10fe0ed40e1400f801e29aa0a1c03b04d605c4289800704ba009c18683af04e608d4534410382e204641c0403b880600ec133404d88b2050a01dc001009a00ec19489b8809b2e8c0008a630a220e5c149858b1a3a0f3422c8af0807709743dd82ff04d60d7c17e8ba3009e00bc0008beb07ea0a8427d81690af216042be804d00760d6c03940bd88aa22e2026ccb50ffa0b8c0268de9002e02f41e58cb900020ef420e8d5a817b22d405e80c796d60aa40d540bd87ba354a017c00103ca298c05e82b91bc22acc01785d2817b09ac349800104ba031c316804f02062acc5f882c3074e347413980bd04560e045fa83a904e31164278422b947e00ca063c00103ca298c12e8ae310ae08ac2e9803b018e09c4139827702d20a2c4be4277856a161c6638bf084e713045c442718b020ad45f883ad0756109a135c00107f22b8c13583f917462bdc1cc849519a611e467581691a3a0a84317875284d7100c133c22f100d09760148255164608ba12ac155100e002c3fc42498a2630f2120c3e51cf61b3a0a2c62d02160d9c0a2423b8a7610ca118c7610dea1d8c0e88e2f0e52016c49c403792060afc1af82ff125e19d450484a90956061c01b422b83ca2742087c2b903ca0854108826f021d08a631d8229157e2a3a114c63b16ee0c12113c0b90679031651381bf018a088e051800283fb07f4151420d8bfe18042de892511c6129c06a833d0387347427a408d8392070a03ec16f02d20234010838d00fa0902077c8e313de0ce406a80ee84170f7c1f08021116e39ac18381c11c1107ee0e4826f067107e602a892683232a7c46086e3032225820f8c04f120e03420c4c0fd041a0622032c065169d067e31e85b1006105de31e868f1c9a325a068c04f01a1055e332872903c2088a09bc6a30f710496092813682ab19ac014411b8c7613b44fd84d082230f7c1f08dfd116e23c405e80d50e0e0baa083c7c90fbe205441787b1047e2de2029c053005103662f78a8e819b18ac07c40b584c60f841ef8d19067502ce2af81c901662ff2038c0010ac6193a029c02702ed002e01388090d321f9406c802710121a5c005820b02ad002e005819f004e202400080cd0ffa01c43d188c90a8e02d43c4895b0f7612cc0298e230e4102d606c80b480e3002c3d1826b02360364205800103c6089c088801f06022b7c2d186be8017102c0aa840b0236067c06c8027089201c42c9866b06c607c43ba867100161ff408381d103f207ec3dd86d5119e1c5c2a386bb11761ffa083c40b0cd6009c1b1807101b2164c00587fd12ce041a0f8c71506e1067e03880d90b26009c335840b06c6000448e80cd0ffa259c0f887a3126e067a08dc40b00162d8c3d1807101b2164c01388090d2e19ac08d419f8ffe0fa43dd819f0f11046e5b1811b02af2e14401411b92ce1ff4205802706c6041c0e88b5f0f75041e1f486cb0e621ffc4d6878881b301c401388090d2e102c000866b01b2115c2dd86530c9e10e46f1883f04d609c413a85470016140c3e387af00861ff44d381d107d21d5439f40d9804e202434c87e5004e2024205800100161ff411385bb188a2b5c22487fb045612cc121871d11be055c5c64071804e202434b800101b201c41178c45100501c606c802710121a5c038855d100501c606c800f0816002c3fe847f0a16009c40486990002193c296852f0892115c1ac8d931a621c4449f8ae7004e202400088e5143a01c206cc56d0452041c05ac7ff0816002c3fe847f045e2d8c1158027000223242a3891d089209c4335836310121e244ad80d90e621ce405a86bd0505036625984fd08fe19ac07a8dc7016a1c4436a8411007a01040238b5901b236943ae8243039e2e0205ac4b309fa1cf449f870b085e046c2ee8c1f08ca0dd405a422f804e246a083c7a3004e2024114866b08161a641b187ff0816002c3fe83e909fa1f943c4825501ee041c48589a8820f002c0e781d303a21f4408387ba8453082c01388090d32089c5c287e4844f009c6d3420b804e202434b80011402200a088c001140204440f1820b11860d442d1415588fe05520a1c0010ba904ae0138b6a820f000413582f9020e08c411782bd018206fc0a1812a844b325c4cb415780921e8a0aac00b0ff900a60138807005220240128325179900a6403802902aa1f9411482bf020d055634987bb165608a43fe800100d211c434987a3000201a451481150ff2009c40482290ffa00940aa880310021f942ab892f0f1211ec13a871b12b6194a0aac02704521ff454e880900021fb40ab881d12ba328c0aa41578fda24bc23d871a82ab009454e800102ad00a640387e5005225a43ff402982aa00045b188c9123a145c01280290ff5055600080690fa21fe401382c90ffa0fa428b8025153e09b4404866310061e8c400858f03a613fc0aa85570f1105561f48663000209d432984490eaa1b243be874d02a9055e2b3890082ab198c2b78571070a0e1c1c1815702b2055411286cb0e22089c3578481133d089e33182f110be12dc63f42258cc6078414086ad0d0212dc42f4223914e1b2c2b7857103be0e1c1c1815510e5049609283d2843b13f41d989a68427) (ReplayFast.packedGroup 6 0xa84559816917ce26740d3406980020164203806917a633ac1c988ad091e23ba034c00100b2101c5f58069073215fc1518ba317a501a602c840700d211e423a8be702e2023c08c8ab280d301642038beb00d217144ce88ee80d305a40ad82a10366064c2c4862d19b1014e6fa83d90a2205a46ec8193053e2d9c452404781222904690403b8f9600ec18b890880771f2c0228c970bd200ea022cac3055e010e2f580208077032c3e5403988a21044209804716b100be00087f31a0e00a6227897a804f042c33b400b8f5e058441f400184aa009c40480010ff600bc00587d100522c8c5b187bb18ee1e8c47e82ef007e09d437b810d0f110006017800b0fa200040138029164609fc22c88090f76194c63b87a305de08e401f8c00806701643fe4015840e1262007c4fd00f1002e0008029045e002c00787f904ea26e2007c03303ee003c12a8459002a0b4c58240158ffa0004014803304aa23442a38459004e0054007825d0f7600e41f283ed0f1a27cc10e881d0aba053a01cc001006609544688547004e202412e87bb03a2003c08a803912ce1b243a1880113aa1e2201cc00100520954468866b004e36ba019c02f0f4600a4005800104fe1fe2017c0530fc900960718666802b00cc0128807001600bc00a80390f16203c2a68033004a201c26f88090d32002c017800f04ba1eec01c88110f161f9c4ea8b630e7e1dbc3d240398066009440384df1012359c00a825d024900ce01980271afa00a2019c45702aa201c0058033004e2152019c015001e201c136802f04ba1eec00083f7004e234413f88090256151c0218697043a20da017c01504aa11540388076802b005400080270052115c404800b0b7604f200ac455002a0fdc1b2842514ae14340008c2d0d260f6c13f8032802b0fdc0008b1107ee00546f48455084a2fac0008c3f11b1005622a83f700020f9a007c02900161fe40078015009e06fc1fc8a270146000c05c8103018a086a00ac015001e000401d8beb07ea15f414d802f00d232e415d8266805f0004571803b005e00ac01c83f4807700bc007800114c6144414c803b0b120d240228bc515b50116017800114c60a64288803b0b120d240f28459094500ee017800114c60a3c14c800f00762f141dd8869147e005c0c680450066228c1138004808b003c017800114c60a6401d8bc5008900ee0008a6303ca00bc01d8427014230b201dc36106ca00ec22c8423000201aa01dc015005e00440418a4108061732017c00115c60054007825d01a2298c0f2802f0aee0a7c0c98119110200ec1b0836512be173408985e70c0217f409886570ca100ee21380ad185900be000800f002a0344531803b010e00bc1b080a5002d021e000800f002a034401d806b94c601160f28c2c80770004007801501a2144402280ad015e029c14f816f0afe00ec20e802700d6008470e80010ad62342035c3d9079a13c201dc001001e00540688a63007605441eb837e808b116458b403b802a003c12e800107ee2b8c01d8045010e0342022c3f708aa295c0098365068e01aa01dc03b00020fdc5718015001e011400b80bd0186031c068cbeb13560fd2063c045002e0d8465c8be8818700ac531851107222282052c62f17d60d246ec40458002003c1fb84550076011415d82c704cd01160b4829b053e18bc5f58dd910ea0d340d0403b87ee115400a800f0aee14ac14f803b147e2d4c03b403b80222f144a44015801e0004546804f002a05a40b7803b0c5e2fac0228455009a022400b8a57068e34fc21e4089877628ea026c58310b60e4452b8016808b005401d8beb0c5e003c5468169009e01142c1885b0722005c22c8a56808b01341bf8089008a00ec5f5801502d2003c546804f009a0d1c2138a0904cd013600a857b008a00ec5f581e50c5e097455183c1005219ac02684928113100c00a857b008a00ec5f581e504ba00cc3178a7d015e029c0448001078210742ea408987aa0f241384045802a00ec5f581e5001e2a340b4804f06be000422c8cb911a210842118c2d0ed6216c3058bb4807700040078a8d009e298c2a489d100760a74044845901a2108460481010696011469e4089802a05a465c404580020ccc329403b802a05a465c8001001e2a342a48a63005600e622c8194802b003c5468001002a00e4531802b054500e600a800f03ca2fac6168add0071005601d801507760eb42c34015801e00ec5e28a8d009e00541af8ceb053624cc22c8beb147e1dac212403b801e2a340278001084e0fcc3ab4015801e2a340278001002e00541fa8cbd06461dac017c4590849005600780170c5e1b34133400f8806005412e802f052e000414a8a63001e013c550802b010e030c1398033147e161c01d839d055a0eb4213403b861a0f444364015800200bc14a800f0a9213ec5318aa10ffa013c4e880871c1a00ac14b828d05c609743dd835f17460bfc6f08cb500760b540638a1f147e1d5c00a85870112109a01dc35f196a20243fe82e30b9e34742f288b5008a06ac5b5868107da059a007c001005e0a54531829715c6144c1fc83b100260e8401d835f014a08d400740a580022b8c01d83f9005e0ec414a8ba3014a07342898a63052e22b418f83c704e100ee017829700022b8c1fc829514c6144c1d880130742030c12e8273075e0c7c18689410806)))) (q (q (q (ReplayFast.packedGroup 6 0x38c0a1803319fa0b7c0728dd516de1f441da8b3908a61eec0ec8079015a03640af40798fca1a9c1728078804f128404b802680df18f40f18b4d09520b5c07280cb07720ed404e8b3916aa13d426584cd192e089462d8dbd193e01bc6f4842680f3072c41b87dd107e1f1c41081d909fe01e20a2c4310fb9025e5a682c5083217041b38145012e109a0b0c1f1002d057e05e82e50cca2ce422980790145057661389c081c72e0c5a684a905ae02440f18239127623fc31e8bbb01960ed459c8b5509ea132c26688af18b6038a0a1c93b11fd04d610c8844803b007409a413d8ce619dc0c98143063a04f20adcd0f1a0200220acc62f0a26144418840ab8a421ed2047c0ab091608fc04740ab891602aa021c1c917fa2934021415783ee095c06041558c7a18ca0a8c7cb00d61f82098c43f069e0dea094c1c1035a1852015c005005503fe2af81c901a624ac57040e188f61042061c131025100d607080ff018600d2096c2f90536066c4c58339145a133a094c12d002d03c633a8673025a238a06fc4ff02b203c408f80de81d70a240754035825200d4119414f8ec6055c3b0407b83a601ea05fc2590f4100c605f8bba80471884011402d8c7a00c2008c0110059000e22e8002800b1174002414b88ba0e720a1c46f0ff904f623987fc826312743fe412d89361ff2095c4bd0ff9049624887fc82330ffc3fe40bf817e2e0a033c24b037501960338064822b094c159402d832600b2052c97f0149044e72d80a280b30164120410d860225aa085cbe1033d041e288817282070b3c2624101823213aa04dc94b0135015e02b8052814f06dc05340f9836201f206bc0d71915039e58980a680bb017405e40c1973a0302071c63d1a21036e009806a813728bc0bb40018002026a06cc00115c9035e000821681a3000459440cd80022c02063c0011b3d03160008a808187000413d40c180021e5a05ec0010fe502b60008840815700043e440a78002211a052c0011099028e0008822811f00043d8408b80021902029c001107101360008852802701cc3f285e3009a0694039818b0026014c04787e101161f2a047c6a30002178c02681a500e6062c00980530f921f7c045c2e5011d004e00080730bc627c40d2804d00b21ff40098d850316011c04587c9064e208c3f987df10720fb427e81e881431a8c3f6408b80e6004c6c2818b01161a143f0408b8bc601cc0c589f119ee01340d2807305c6062c02c87fd07da011c04581d901421fb427e87290ec600ba050c1d9008e091c351883b09fa300a047c9f100b21ff404780918002341c3e482450fe5023e04780470f76021c3ff408f80020fb467b8822810f000459484fd010e1d8448b83271806208a043c9c30d95004e00080730bc627c4026801d09962d1c1ef808709de13d406b845b193a004c2138cbb15e60572043c5e300e606942658e490d16189c1918be107be27c465c8087015613dc000845a811704dc3e540878bc6016425683ad14f901de3ec87c3040a1e42039c001010e01cc64883df0bc603e4343804d0c4e27c42b486110c2e0da451f832f00ed021e000807319220f7c2f180f90d0e27c40e48913147e16ac06a80779c7a13dc65c845a80e700040268a9f0bc603e43148627019a27c40d28e0700a61ae464184cb099a07040cb833d047201dc442858b0b0629f40f9816d0b1a0b345da80a3022601cc1ac82791652052c2a3807d0c8a1d8c3998cd510761f6401f87aa80fb0004402407380e60dfc1ab40778002178c35c8e071906065c11c81c1067a132c2578053009a2a7c02380f90c5227c40d280590cfa0ab40438a3f02320b345da8c77084e1ddc594807710e201f2043c0010472070426684af008e016433e8d1f0c260d0c10584dd0a8e31dc2108777165201dc03ec6450ec61d84394893f045901de0008107109901362f180590a16169403b8583009a03cc03e8e070d720f442668d1f055a082c3b2407d8bc6013407c807d0a1616942c18e590d0e057c6c9404d8a16178c2d2858300ee016469983df055a013436e802106263962026c0010bc6169403b8d3307be142c2c1805907c20d4c1ce89f1034a014c34886b909c2058c043804d0a8e157c4028c9b06de19143b086f5113501f603b85e30b4a0924285858300fa016417f80f311f2381c17080da810f1694285852f0812247a03bc5a502f901ae31e8133000201dc59b81eb061e18f40358237145a06a40ba8025147a021c096407783d60c3c31e806b046e01dc07381a90522110203bc001010618f40358077010f0c2c6ab4077810607ac18782a30c7a01ac11b8059011601dc7098086811718f41c5408783d60c3c4cb40838c7a04ca035c30f03d6016403581fd053501ae041830f03d6016404381ad00d5021e220817500220302041c30f03d60164041816b0ddd020e6a380778536088c1514047808e06d402c8d4480e303643474047808e1ff432d880680d718f44dd40698bc21ad43a7405382ca04ca023c059080e014c048806917d62a840b88513008e162c496824910f60e645d189d70641011e0008059080e011c029406980b2101c029809100d2000428880591a4210d4520832280d3000402c840700a6022c23582dd147e3482029c059080e01a403588ed0736014a035c069080a0e6c4ce847680d301642038beb00d2) (ReplayFast.packedGroup 6 0x2e6c3e881d300961ddc06387290ec604ba025c0190f4600dc003800f005a1f440e980311736072c4b38157012a2e0c25082a511c60ee4054876301a204ba01bc007003206e40074031800e0064007863d17262e6c4e4812703de2da2007c0190f4600cc047800f106e1f1c0e8804d09fa017441f86650062204c07383e910b9003e00380190062003c22480c7121218ec263830912c63302007c01900ba259c026808f0f4600cc33e86450ec61d9c3b0873311be1d0c49f80370eee1fe402580d90e52199441a87c5103e003c258814d07f6048436340378ec6017400387a30066242431d84c705c60bfc4b180dd18ee072c4ff4031811e006400387a3012a0d7c01b804d12ce31dc0e58b8309420a9447183b901521d8c3228449006210a2054c6eb0e5207fc1f28aee814f18fc00382691a7e0c040868b690bea03bc317863108762a6a04ec261018101ee3e387af03a22a5a02eca9f000d00d61f48a428033200c34d8808801b12843718007815201f400c80f9001a1e8c0198007012e00d40098929176216dc152847b00f601743dc87e70fde07441f486650a06068c4d186250f0e0d64379855f1449017601a805d00f7086407c405d803203e401a8bb108f616dc4948013001a1e8c04b803300ba0fa403d809d0f8a23ac33285030346063c4d1878306b2146204ec03500f6017400c80f9176211ec49482a50b6e004c00687a3012e00cc04e87630c8a151c40083e90cca140c4d1862506b21bcc0fa8534813b00d403d805d01f200cc1f48019176211ec49482a50b6e00343d186eb136a03b454e806f146101ee0068be118ed017600387f8806b003407c87a3012e00640198007006a1f9c3f883e9153a254c2a7806f0f9e0a9432281d30ec61ca43aa88df0dd62cec3f780ed014d00d607c8035001a1e8c04b801900662a744a985b1054a1f4402e83e90d4e20fc281804900f500d600680f90f4600640198a9d12a601bc1528a0700ba1a9c3e380ad107e16b4285809d0ce619e42f68185006902b61f485030df9029e2d682f30ce60d64070405d800e08f200cc07d01f200343d1809700320864026805d0152191202ec0f9001a1e8c00c85b102161f440e989670432072c01980070ec61ca41f4823c8033006422480f900ba029c31d84c7121227d4527815d18e204c2053c019000e031a02ec44901f2001c5f0894f00ba029c11e4019801a03e43d18097006619f400380190026013432287630ece1d0c5148c7700de02b431d890913e209cc2e780c50e520f941f489eb0412203a062c4fd018902b602686450eee1d8449f87630e52087c27e87c305b612c40ed405f94662f1c3e94019801a03e43d180970066001c4b380ad0c76131c48489f105c6173c00c8c770396017c1f480e38e521d8c438864480bf259c3de880f0a9611143b3821301b9006607c80ad12120b8c4f884c70c76259c00687a3012e00cc003811b1b0a01341df83d70c8a1d8c3b387610e66237c37587430dea03741f4804b01b21ca433287ef107e1f1441a81150442048402f801881bb20443de8665046102b64b3800d01f21e8c04b80330cfa001c3bb80dd17c231dc0e58729015903764b38097009a19143b187610e66237c11e804b01b21b2c332883f0d4e1fba06cc04d035e07440eb8b0f0a3502fe49d8b6f017d0036006807c819718f4132400d801a02a600380cc814f112c3538820801b22f400640878a0602a2006c08701f224ec65580c5014e01344b380cb0b9e001c11e8b6f017e1f440e580e50b1a00cc3f8883f001a097c322400d87d21d8c3b0814f11be1ca4230800d0902078401c40c58fda1a9c41b40a781f200cc003893b195608f41f48b6f017e1f440e580a70d4e15543f787b909fe0764394876301221912053c0f90066001c49d8cab047a0fa45b780bf0fa2072c05380c50ec6013432240c5907e1f1c27f8e52817f039401982c503ca19dc47581870e6e2fe415a83130163000c0154069878a01a2054c7630e521d9c3a1876100460fac1e781ec813b16b433988cd0162142c2c28583030a0c6a042c0f70cca0fa427f864509ae1d8c0ea81d70e66237c2cb851f00962d62029c5d70a960fa433086450ec61d9c39988df0e921ca425287430b2e012c02981d7130e25d437280dd0ae5014e025800f0b2e1b12025c3e90902012a01ac5890296063c46b4027824a0464095813c8033217c00c86af04020d744ed400f87d20d7423e4007800e100c0138085002616c463b808f00f200cc4b287bb006a02f402987d101460b94334800e806b0344026808f0069021e35387e4810b001c67888fe800f021c091802701f212845c18a1b00f22ec450382d90152125c2248007011e01f452a8035813a1912003c0f91706021c091802714360b6405484a1176201e404286730196001c01a409d8ec21bd43f286a70289021e03e802701f21e8c04b803300f2259c04e821917c231dc0e580d1015a1ca41f680870fd102b637b876312f605e2043c0f900f202745f081cb0fa2009c10c87a3012e00cc3dd82e50ffe1fec1f68086813b1f943538802806b170c504809c800f013c00386310c5a281c31e8497082e00d42988a7f018a03aa04ec42706ca14942918154812f094c05f407987ee18ec22984c702b901be33482e6804f009c0a1806f1705009e01384a10802)) (q (ReplayFast.packedGroup 6 0x47c4318b4f0a7a2a242ec8068807311441f4847f171a01cc0208038806f002c05a8263006e163419885928093002c08280fd19720582021c00b039209bc22983f71bfa07ec47983e1093e02240c480d3128e185462d8146801701f4010800b0729006617f89088017002c3d18019012e012200cc01900162e7c047401980fa006412c800b80fa00841e1807d012a021c03887a3002600cc005880101a2021432287630ff60fb415887548017002c04a808700e2004c019880100be02342af82ff026603fc675862b0086024c059405f98ee017c06887550dee1c743b186450ff605243dd4095845201c2043cb9f00e102162a9878880e3009c03e400b801601f2035c63b139e04ec6c28070801b00340434007800e01aa03dc00d079d01ce006846080df001c12d4065800e035a02ec0070149015e0038c8a80a7001c6d6404d801a1b2a025c00d0e51011e0038842807f001c3e5403b800e205a018c007109100be0038824805b00342b84029800e1f82005c007001620ec0258007001620ec050800b0052004c4b38047005a21c40068033103a0fb4394876300ae1912016c2290053001c016800b800e00a464580290062009c3d1854b005e002c01d863b098e0fdc22988f5165a27345ae805b06e600fc37b873f1242248c08b85cf0d4212ec34887c705c638ba01fc03f0d421f7201dc02f0052014c0178027005200cc350882107da01342d880070f4600fc026806b0fa1002e01780270052152c01d863b098e01fc5ae87d10d42002c3ca403b805e00a401d80538ec625ec3508b3c807700bc01380290f4600cc399803b0b6201341f68488809b0034350807a8077001c52e89ad0d421e52017c007004e00a401887a30a9600bc01d863b098e0fdc03f845311ea1c6452e825b06e624f41ac842514ae2c6201dc00d000e13f4019882507da1ca4029402f800e074c0e887e10f9616c403540298062009c02e802900f2001c00987a3006600ec035804d0ec61a8c01787e8809b003427e804d0e520fb467a404d83a204da01dc03b0ec625ec351844f0fd100ee01f86848053001c02e802700621e8c3fa80290c76131c22988f502361c6402d87e103a60a9c02686f7131200ea026c45307ee1bac0ff803d16122bf2014c007002613f4019882507da0134014405d804e1e8c010822900ba1d8c068897a80bb003427e8033007e0174394805f87da1fea02ec00703a21f4406d87ba80a71d8c014404d801a001c42187630ec21ca438f81d102a1003e06a800e80971a8441b4031806201f2024c251017900c601887f8808f001c3d181af03a601ac3ec4031804e1e8c01983e910e2008423f8768805b20ec34a883c804f29bc010c007100d006600380aa801f0af4016400d808e001e003896900fa003c49d800c801f01f400c80071206003a00cc021000e2a7c03e8031003201243d18157009a012c3cd87930f16009c5f0866507d21e341558052809b006402487a302ae20d4407883d0cca0fa40138be10432207463b80528097006402487a302ae01740e8804b102221141f4802717c22234037804c809707442ac801902ae199427f804b1032009c5f0877710161f4402f8625023a037c35b86f70e7e30dc2a085db00c9017600c87a302ae01cc02e81350f8901ce0038819173e1ef202ec5590f461144042405388960132024c6610032027402e87910f261e043c584ff07d21144024841503a6014a02ec019013a2f8402e883510221eb43ed855908a203dc0e98645118a26a202ecbe100320274330805d0f56203c3ec83e908a2074c026405d8032027406687a30ab202143fc404d99ae259c42e404b87d203dc2ac84ff081e021200cc00712d2008400c80070096017449d808f012a028c41387bf0f4e2f84039890303a2072c3bb804c812b0174010800700960064047809507da029c5f08903039631dc03e804d99360132053c00700e6202204ac04b0066202202ec02100960864404404d92ce038a025c02117c2008449d80190ff6013425983ed00ba072c00c804b01a231dc4b38b810485013601880208097012c03e805d004200c404a87d112761fe43d181d3009900c60188006812b001c13482bf05f22512025c0071206008200cc021004e025400c80070abe29e42db804b01e5025610180068033001c01089030042009c00c8808804f08a40034019804e029c04a812500310256013863f00ba1fe403e804d000e09a40e780950fa2074c3d14095800e0afc096404d87d219844388967019a1ca43b1864504b21e8a013c05d00fa21c44b380cd004e023c33086450ec61fe41f4872916561eea025c007039208342fc8bd703660f8447181bd191900de0698303067d00c607885bf124a030c4a8402d97460cf2010c00d00f9006608c813c801b001c00c867d0066003c371847b001a25a40c88cab017e1284475806f12ce06643e8817b00421ddc0638a87025e1d8c46f872903b207840ef87c300721ef2010c007001e0b3c00c88c10dc623ac0c684e712d206440cc84a70c76131c4b189c7016e111a008c81f19be0db2006c007001e040c460826f001a008400880168043001c00c800f0dc623041378101060e0c2401082ff059e093c09f80af0c5e2c0c7398a1114f61304345400f800e25a400c80070f4619f40188157001e00dc4b3802d0396) (ReplayFast.packedGroup 5 0x17c0238036802b164c35080150026200a00ac04d0d2a03e400a859a809b1a542c9804d01f2016c2cd404d80d60072024c05100ed00de2298048802b164c00e804d039201cc02f8077002a00dc045405b87ee00740268031005e00a4039805b00ee01fc1b08107174601e2005c159001501fe0ad800a802b0054005407983f6002a03bc10f001501d6105800a80e701d400540718282002a037c4b5001501b60f3800a80d30c64005405f81f6002a02ec8f900150026004800a80b714e400540518582002a026c1c50015012e42c800a808f2a2c00540439446002a020c8f1001500fe028800a8077085400540398422002a018c1e5001500be15c800a805309bc005401d8052015c013801d0052024401c80c8805300a43dd824d003900a60108027173e0e5200ec043007600bc013801d0052015c227803307da00c42a78041007e018c0ec80458c8a1d8c3b080450095010600580310a9e060c0dc811700de235402e403b80860074014802700ae002c018854f006601fc037804700f200ec228864500821d9c0ec8743007e026402e40458dea24fc11d4043803a0e52020c03b0c8a0fa4562401d80420f0c005801d0212021401380130bf619f45cf805b1002140c02087d0803b00741e140398016032c04d401d90e2007401380390c8a08a40634039804e004c2c9801d008a2e7c4b380330ec61d8439988df0086016c01a80c7009a2b2402f81d90f7a1e0c07a803880bf1d8449f87b70fb61f4c006c14d0019016e1148026808b009c0668645001607241378b9f0026259c01987630ece1d843998743008622ec0768147022e14fc2e780e914962b0c01a805f0fa1010e3ec87c3192a203a00ec0270086335c00e8645089203440058cfb16422e7c31d84c711ea2cb405d82cb038e139c105804502fe01b46dd875c803b010c66b80270026259c2c980330ec61d9c3b087330e861bd449f8b9f00b601a403b8cd506b2007408983ed00bf213c026401d80162e7c67d863b098e114c02f89cd1642109400e8c9080d32e7c67d8cd70026259c2fd867d05c6010402fc4c708a62b0c4cd89cc80b72e7c67d87b70f0a269c08e85cf0a820dcc02d82e319221cec229837680b700cc56186910faa12bc4df404390e2009c021805b0c89010e005826f089233ec59080d10092010c2638b2d0222370c107405b8016009c5cf81c904de004c4b3859300661d8c3b087330dea1f4402f87bb03b22a4c110804b022e016c1f6814711ea305c40e405f804e004c4b387d1173e17ec33e82e3008601063dd87fb03b2113c03186450ec61d9c3b0804b0e861bd449f83f107de222462a819d05da))) (q (q (ReplayFast.packedGroup 4 0xbc02e82ff00aa01c4620803a802b1a8c3f2800b14de00344b38593003a00cc018802f00ba0bfc0388c41007600fc00a818109ce02c200ac03f003a0bfc038815300ba00340038a8700660054322801b0b9e1a4435c84cd02d600aa00dc7670e861d8c3a4802d1ad9005600e811b01a10036350801d0026303c032879505fe005400c87c70d722cf441085cf00cd002e0058a6f0036015c0058a6f003600740118007012200cc0188133019a189c31d864500b21d8449f86a3000300043f387b9001a1fa2011c00b14de006c009805680370074018802f0052017402a8038802b0bec0b78070801700740058015003600cc35180570fd2004c041844f07da341c00087b90c8a018c3b187670ec2011403d8743127e0774011808100c22d3a00dc0f9002b0074018802f005201cc02f8047009201fc01b80150066017417f800500e2006c0124015806e259c00e8073009200f402f80ed005e002c00a869500a601e4020883d104e0be4067851d089e1f3457487390dae2eb201bc01d006200bc0148073009201fc023800b14c600dc045803300ba001405c8068806f0074014805f005e0be44938ba9175e04e419c400b803a00dc005811b00ad002e31d8031189600cc017802900e608a4023805d001614541c58004806f007401880f90052) (ReplayFast.packedGroup 3 0x1d9c3b08743127e090c008400580020074021800d004d000e000801d0086009c17f8071001e060402e802f0066139c19e809f000600140278009009632e45de8016801f007401382ff00e2017401780010062004c00a805500da00ec0258a0b004a1a4400f81c10e82139400785c71a3d00560138013003a0bfc038805d0066000400a809f0172171c001800500ea04a40ba8009009500560178031067a1d040e38a2b004a00ec01f8a82801700740218a87000f007401781f900dd0006010800b14de0054000801b181d000600a800b003a29bc0068007150e1a8c019811b006a031c3228761127e000400dc01d0062)) (q (ReplayFast.packedGroup 1 0x7402183c2800721c4000c021078600740138033000200bc02e82ff008601c400780030016001c02a806d009600145058019006a031c3488645095e) (ReplayFast.packedGroup 0 0x3e80210006021400040038006))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2438960 : (runProg 6 (evenMask 217) (s2438960,get4 s2438960 0) p2438960).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1.H1 := by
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
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z261 := (m.upC 5 0 [13, 21] (by decide))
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
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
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
  have Z428 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z454 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z457 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z466 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z471 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z473 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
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
  have Z529 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z586 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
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
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z650 := (m.upC 13 0 [9, 5, 29] (by decide))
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
  have Z703 := (m.upC 14 0 [10, 6, 30] (by decide))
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
  have Z769 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z775 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z781 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z828 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z832 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z847 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z868 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z873 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z875 := (m.upC 17 1 [16, 19, 49] (by decide))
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
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z925 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z926 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z929 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z935 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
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
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1071 := (m.upC 21 0 [23, 29, 5] (by decide))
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
  have Z1120 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1122 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1126 := (m.upC 22 0 [20, 6, 54] (by decide))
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
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1297 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1303 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1309 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1334 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1336 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1366 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1369 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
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
  have Z1425 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1433 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1439 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1456 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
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
  have Z1490 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1492 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1494 := (m.upC 29 0 [31, 25, 61] (by decide))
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
  have Z1529 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1530 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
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
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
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
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1676 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1681 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1682 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1684 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1685 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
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
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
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
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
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
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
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
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2289 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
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
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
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
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2502 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2506 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2522 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2531 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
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
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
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
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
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
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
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
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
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
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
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
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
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
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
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
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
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
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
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
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3915 := (m.pairC 1 0 35 0 (by decide))
  have Z3916 := (m.pairC 1 1 35 0 (by decide))
  have Z3955 := (m.pairC 2 0 35 0 (by decide))
  have Z3956 := (m.pairC 2 1 35 0 (by decide))
  have Z3991 := (m.pairC 7 0 35 0 (by decide))
  have Z3992 := (m.pairC 7 1 35 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4035 := (m.pairC 19 0 31 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4038 := (m.pairC 19 0 42 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4048 := (m.pairC 25 0 26 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4050 := (m.pairC 25 0 31 0 (by decide))
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4053 := (m.pairC 25 0 42 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4064 := (m.pairC 26 0 31 0 (by decide))
  have Z4065 := (m.pairC 26 0 35 0 (by decide))
  have Z4066 := (m.pairC 26 0 41 0 (by decide))
  have Z4067 := (m.pairC 26 0 42 0 (by decide))
  have Z4068 := (m.pairC 26 0 44 0 (by decide))
  have Z4070 := (m.pairC 26 0 49 0 (by decide))
  have Z4072 := (m.pairC 26 0 52 0 (by decide))
  have Z4073 := (m.pairC 26 0 55 0 (by decide))
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
  have Z4077 := (m.pairC 28 0 31 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4090 := (m.pairC 31 0 35 0 (by decide))
  have Z4091 := (m.pairC 31 0 41 0 (by decide))
  have Z4092 := (m.pairC 31 0 42 0 (by decide))
  have Z4093 := (m.pairC 31 0 44 0 (by decide))
  have Z4095 := (m.pairC 31 0 49 0 (by decide))
  have Z4097 := (m.pairC 31 0 52 0 (by decide))
  have Z4098 := (m.pairC 31 0 55 0 (by decide))
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4101 := (m.pairC 31 0 62 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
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
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h36 h51 h58 h59 h64 h76 h100 h112 h115 h122 h125
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := posOk (f:=f) (i:=51) ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mpr h51)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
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
  have u2 := (R (R Z3915 u36 36) u100 100)
  have u66 := (R (R Z3916 u36 36) u100 100)
  have u3 := (R (R Z3955 u36 36) u100 100)
  have u67 := (R (R Z3956 u36 36) u100 100)
  have u8 := (R (R Z3991 u36 36) u100 100)
  have u72 := (R (R Z3992 u36 36) u100 100)
  have u12 := (R (R (R Z4020 u36 36) u76 76) u100 100)
  have u68 := (R (R (R (R (R Z189 u66 66) u67 67) u72 72) u76 76) u100 100)
  have good : Claims4 f s2438960 := ⟨⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),(R (R Z4108 u36 36) u100 100),(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5)⟩,(R Z1293 u58 58),(R u121 Z2104 121),Z2889⟩,⟨Z599,Z1439,Z2336,(R Z3237 u59 59)⟩,⟨Z878,Z1565,(R u57 Z2497 57),Z3589⟩,⟨(R u70 Z1086 70),Z1852,Z2745,Z4032⟩⟩,⟨⟨⟨(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),Z4128,(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72)⟩,(R Z1345 u59 59),(R Z2164 u122 122),(R u57 Z2927 57)⟩,⟨(R u70 Z664 70),(R Z1479 u125 125),(R u112 Z2367 112),(R u64 Z3275 64)⟩,⟨(R u51 Z916 51),Z1585,Z2570,Z3721⟩,⟨(R u71 Z1139 71),(R Z1902 u69 69),Z2770,Z4050⟩⟩,⟨⟨⟨(R u12 Z425 12),Z4159,(R u12 Z425 12),(R u12 Z425 12)⟩,Z1379,Z2219,(R Z3050 u115 115)⟩,⟨(R u71 Z723 71),Z1512,(R u112 Z2411 112),Z3341⟩,⟨Z988,(R Z1639 u128 128),(R (R u51 Z2618 51) u59 59),Z3787⟩,⟨Z1198,(R u7 Z1976 7),Z2796,Z4068⟩⟩,⟨⟨(R u12 Z481 12),(R u12 Z1395 12),Z2287,(R u57 Z3117 57)⟩,⟨(R u65 Z821 65),Z1533,(R u112 Z2466 112),Z3509⟩,⟨Z1032,Z1724,Z2688,Z3858⟩,⟨(R u57 Z1235 57),(R u112 Z2051 112),Z2830,Z4088⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),(R (R Z4112 u36 36) u100 100),(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69)⟩,Z1307,Z2112,Z2897⟩,⟨Z613,Z1454,Z2348,Z3257⟩,⟨Z886,Z1570,(R u57 Z2506 57),Z3613⟩,⟨(R u70 Z1095 70),(R Z1875 u5 5),(R Z2751 u125 125),(R (R Z4036 u36 36) u100 100)⟩⟩,⟨⟨⟨(R u65 Z396 65),Z4133,(R u65 Z396 65),(R u65 Z396 65)⟩,Z1354,(R Z2169 u122 122),(R u121 Z2937 121)⟩,⟨(R u70 Z673 70),Z1485,Z2372,Z3317⟩,⟨Z935,Z1614,Z2580,Z3735⟩,⟨(R u71 Z1148 71),(R u70 Z1935 70),Z2782,Z4054⟩⟩,⟨⟨⟨(R u12 Z437 12),Z4163,(R u12 Z437 12),(R u12 Z437 12)⟩,(R u12 Z1383 12),Z2223,Z3087⟩,⟨(R u71 Z730 71),Z1517,(R u112 Z2415 112),Z3375⟩,⟨Z999,(R u65 Z1673 65),(R u51 Z2648 51),Z3803⟩,⟨Z1207,(R u71 Z1991 71),Z2802,Z4074⟩⟩,⟨⟨Z516,Z1406,Z2304,(R u57 Z3124 57)⟩,⟨(R u65 Z832 65),Z1541,(R u112 Z2474 112),Z3563⟩,⟨Z1039,(R (R Z1741 u66 66) u100 100),(R (R Z2697 u100 100) u115 115),Z3863⟩,⟨(R u121 Z1252 121),(R u57 Z2070 57),Z2840,Z4092⟩⟩⟩,⟨⟨⟨⟨(R u70 Z277 70),Z4118,(R u70 Z277 70),(R u70 Z277 70)⟩,(R Z1318 u122 122),(R Z2138 u58 58),(R Z2906 u128 128)⟩,⟨Z622,Z1462,(R u112 Z2358 112),(R (R Z3261 u125 125) u128 128)⟩,⟨(R Z895 u66 66),Z1575,(R u121 Z2531 121),Z3707⟩,⟨(R u70 Z1102 70),Z1884,Z2755,Z4041⟩⟩,⟨⟨⟨(R u65 Z405 65),Z4138,(R u65 Z405 65),(R u65 Z405 65)⟩,Z1371,(R Z2193 u59 59),(R u121 Z2944 121)⟩,⟨(R u70 Z679 70),Z1490,Z2393,Z3321⟩,⟨(R (R Z950 u67 67) u115 115),Z1624,(R Z2591 u122 122),Z3775⟩,⟨(R u71 Z1155 71),(R u70 Z1944 70),Z2786,Z4060⟩⟩,⟨⟨⟨Z466,Z4167,Z466,Z466⟩,(R u12 Z1387 12),(R u12 Z2239 12),(R (R Z3100 u122 122) u128 128)⟩,⟨(R u112 Z769 112),Z1522,Z2422,Z3390⟩,⟨(R Z1003 u68 68),(R u65 Z1682 65),(R u51 Z2654 51),Z3830⟩,⟨(R u57 Z1220 57),(R u71 Z1999 71),(R u51 Z2807 51),(R (R Z4078 u36 36) u100 100)⟩⟩,⟨⟨(R (R Z524 u67 67) u76 76),Z1414,Z2324,(R Z3183 u58 58)⟩,⟨Z854,Z1549,(R u112 Z2483 112),Z3569⟩,⟨Z1048,(R (R Z1745 u66 66) u100 100),Z2722,Z3874⟩,⟨(R u121 Z1260 121),(R u57 Z2080 57),(R Z2853 u115 115),Z4098⟩⟩⟩,⟨⟨⟨⟨(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),Z4122,(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8)⟩,Z1322,Z2150,(R Z2911 u128 128)⟩,⟨Z633,Z1471,Z2362,(R u64 Z3268 64)⟩,⟨(R u51 Z902 51),Z1581,Z2557,Z3713⟩,⟨(R u7 Z1122 7),Z1892,Z2761,Z4046⟩⟩,⟨⟨⟨(R u65 Z412 65),Z4150,(R u65 Z412 65),(R u65 Z412 65)⟩,Z1375,Z2209,(R u121 Z3029 121)⟩,⟨(R u71 Z714 71),Z1508,Z2399,Z3333⟩,⟨Z978,(R Z1635 u128 128),(R u51 Z2604 51),Z3782⟩,⟨Z1191,(R u70 Z1950 70),Z2791,Z4064⟩⟩,⟨⟨(R (R Z473 u66 66) u76 76),(R u12 Z1391 12),(R u112 Z2261 112),(R u57 Z3110 57)⟩,⟨Z792,Z1528,Z2434,Z3486⟩,⟨Z1022,Z1693,Z2662,Z3839⟩,⟨(R u57 Z1229 57),(R u71 Z2004 71),(R u51 Z2818 51),Z4083⟩⟩,⟨⟨(R u12 Z551 12),(R Z1425 u76 76),(R Z2328 u125 125),(R (R Z3209 u122 122) u125 125)⟩,⟨Z863,Z1561,(R (R u112 Z2487 112) u128 128),Z3575⟩,⟨(R Z1056 u69 69),Z1783,Z2733,Z3880⟩,⟨Z1274,(R u121 Z2096 121),(R Z2858 u115 115),(R (R Z4102 u36 36) u100 100)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z31 65),(R (R Z4109 u36 36) u100 100),(R u65 Z31 65),(R u65 Z31 65)⟩,(R Z1294 u58 58),(R u121 Z2106 121),Z2891⟩,⟨Z609,Z1450,Z2337,Z3254⟩,⟨Z880,Z1566,(R u57 (R u51 Z2499 51) 57),Z3591⟩,⟨(R u70 Z1089 70),Z1860,(R Z2747 u125 125),Z4033⟩⟩,⟨⟨⟨(R u1 Z373 1),Z4129,(R u1 Z373 1),(R u1 Z373 1)⟩,(R Z1346 u59 59),(R Z2166 u122 122),(R u57 Z2928 57)⟩,⟨(R u70 Z667 70),(R Z1480 u125 125),(R u112 Z2368 112),(R u64 Z3277 64)⟩,⟨Z925,Z1586,Z2571,Z3722⟩,⟨(R u71 Z1142 71),Z1905,Z2771,(R (R Z4051 u36 36) u100 100)⟩⟩,⟨⟨⟨Z428,Z4160,Z428,Z428⟩,Z1380,Z2220,Z3052⟩,⟨(R u71 Z726 71),Z1513,(R u112 Z2412 112),Z3351⟩,⟨Z990,Z1640,(R (R u51 Z2619 51) u59 59),Z3789⟩,⟨Z1200,(R u7 Z1977 7),Z2797,Z4070⟩⟩,⟨⟨(R u12 Z484 12),Z1402,Z2289,(R u57 Z3118 57)⟩,⟨(R u65 Z824 65),Z1534,(R u112 Z2468 112),Z3515⟩,⟨Z1034,Z1725,Z2691,Z3859⟩,⟨(R u121 Z1246 121),(R (R Z2060 u72 72) u100 100),Z2834,Z4089⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R Z164 u2 2) u3 3) u8 8) u36 36),Z4113,(R (R (R (R Z164 u2 2) u3 3) u8 8) u36 36),(R (R (R (R Z164 u2 2) u3 3) u8 8) u36 36)⟩,Z1309,Z2117,Z2898⟩,⟨Z616,Z1456,(R Z2353 u48 48),(R (R Z3258 u125 125) u128 128)⟩,⟨Z889,Z1571,(R u121 Z2519 121),Z3620⟩,⟨(R u70 Z1097 70),Z1880,(R Z2752 u125 125),Z4037⟩⟩,⟨⟨⟨(R u65 Z399 65),Z4135,(R u65 Z399 65),(R u65 Z399 65)⟩,Z1366,Z2170,(R u121 Z2938 121)⟩,⟨(R u70 Z674 70),Z1486,Z2374,Z3318⟩,⟨(R (R Z947 u67 67) u115 115),Z1616,Z2583,Z3737⟩,⟨(R u71 Z1150 71),(R u70 Z1938 70),Z2783,Z4056⟩⟩,⟨⟨⟨Z440,Z4164,Z440,Z440⟩,Z1384,Z2226,Z3088⟩,⟨(R u71 Z732 71),Z1518,(R u112 Z2416 112),Z3380⟩,⟨(R Z1000 u68 68),(R u65 Z1676 65),(R u51 Z2649 51),Z3805⟩,⟨(R Z1210 u72 72),(R u71 Z1993 71),Z2804,Z4075⟩⟩,⟨⟨Z519,Z1408,Z2306,Z3158⟩,⟨Z840,Z1545,(R u112 Z2476 112),Z3564⟩,⟨Z1041,(R (R Z1742 u66 66) u100 100),(R (R Z2698 u100 100) u115 115),Z3866⟩,⟨(R u121 Z1255 121),(R u57 Z2074 57),Z2841,Z4093⟩⟩⟩,⟨⟨⟨⟨(R u70 Z278 70),Z4119,(R u70 Z278 70),(R u70 Z278 70)⟩,(R Z1319 u122 122),(R Z2140 u58 58),(R Z2907 u128 128)⟩,⟨Z625,Z1465,(R u112 Z2359 112),(R Z3263 u125 125)⟩,⟨(R Z896 u66 66),Z1576,(R u121 Z2532 121),Z3708⟩,⟨(R u70 Z1103 70),Z1886,Z2758,Z4043⟩⟩,⟨⟨⟨(R u65 Z408 65),Z4139,(R u65 Z408 65),(R u65 Z408 65)⟩,Z1372,(R Z2194 u59 59),(R (R (R u121 Z2945 121) u122 122) u125 125)⟩,⟨Z682,Z1492,Z2394,Z3327⟩,⟨Z951,Z1625,(R Z2592 u122 122),Z3776⟩,⟨(R u71 Z1156 71),(R u70 Z1946 70),Z2787,Z4061⟩⟩,⟨⟨(R (R Z468 u66 66) u76 76),Z1388,(R u112 Z2250 112),(R (R Z3101 u122 122) u128 128)⟩,⟨(R u112 Z775 112),Z1523,Z2424,Z3410⟩,⟨Z1004,(R u65 Z1684 65),(R u51 Z2656 51),Z3833⟩,⟨(R u57 Z1223 57),(R u71 Z2000 71),(R u51 Z2811 51),Z4079⟩⟩,⟨⟨(R (R Z525 u67 67) u76 76),Z1416,(R Z2325 u125 125),(R (R (R Z3205 u122 122) u125 125) u128 128)⟩,⟨Z856,Z1550,(R (R u112 Z2484 112) u128 128),Z3570⟩,⟨(R Z1051 u69 69),Z1746,Z2726,Z3875⟩,⟨(R u121 Z1261 121),(R u57 Z2081 57),(R Z2854 u115 115),Z4099⟩⟩⟩,⟨⟨⟨⟨(R u71 Z311 71),Z4123,(R u71 Z311 71),(R u71 Z311 71)⟩,Z1334,Z2154,(R u57 Z2924 57)⟩,⟨(R u6 Z638 6),(R Z1476 u125 125),Z2363,(R u64 Z3269 64)⟩,⟨(R u51 Z905 51),Z1582,(R Z2562 u58 58),Z3716⟩,⟨(R u7 Z1126 7),Z1895,Z2764,Z4047⟩⟩,⟨⟨⟨Z417,Z4151,Z417,Z417⟩,Z1376,Z2214,(R u121 Z3037 121)⟩,⟨(R u71 Z717 71),Z1509,Z2401,Z3335⟩,⟨Z981,(R Z1636 u128 128),(R u51 Z2610 51),Z3783⟩,⟨Z1193,(R u70 Z1951 70),Z2792,(R (R Z4065 u36 36) u100 100)⟩⟩,⟨⟨Z474,(R u12 Z1392 12),(R (R Z2273 u76 76) u100 100),(R u57 Z3111 57)⟩,⟨(R u1 Z798 1),Z1529,(R u112 Z2462 112),Z3488⟩,⟨(R Z1025 u5 5),Z1701,Z2665,Z3840⟩,⟨(R u57 Z1231 57),Z2005,(R u51 Z2819 51),Z4085⟩⟩,⟨⟨Z580,(R Z1427 u76 76),Z2329,(R (R Z3210 u122 122) u128 128)⟩,⟨(R Z868 u2 2),Z1562,Z2488,Z3577⟩,⟨Z1057,(R (R (R Z1795 u67 67) u100 100) u115 115),Z2736,Z3881⟩,⟨Z1275,(R u121 Z2098 121),Z2859,(R (R Z4103 u36 36) u100 100)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z32 65),(R (R Z4110 u36 36) u100 100),(R u65 Z32 65),(R u65 Z32 65)⟩,Z1297,(R u121 Z2107 121),Z2892⟩,⟨Z610,Z1451,Z2339,Z3255⟩,⟨Z882,Z1567,(R u57 (R u51 Z2502 51) 57),Z3593⟩,⟨(R u70 Z1091 70),Z1866,(R Z2748 u125 125),Z4034⟩⟩,⟨⟨⟨(R u1 Z379 1),Z4130,(R u1 Z379 1),(R u1 Z379 1)⟩,(R Z1347 u59 59),(R Z2167 u122 122),(R (R (R u57 Z2929 57) u58 58) u59 59)⟩,⟨(R u70 Z668 70),Z1481,(R u112 Z2369 112),(R u64 Z3279 64)⟩,⟨Z926,Z1587,Z2573,Z3724⟩,⟨(R u71 Z1144 71),(R u6 Z1912 6),Z2780,Z4052⟩⟩,⟨⟨⟨(R u12 Z433 12),Z4161,(R u12 Z433 12),(R u12 Z433 12)⟩,(R u12 Z1381 12),Z2221,(R (R Z3076 u58 58) u59 59)⟩,⟨(R u71 Z727 71),Z1514,(R u112 Z2413 112),Z3372⟩,⟨Z992,(R u1 Z1647 1),(R (R u51 Z2620 51) u59 59),Z3792⟩,⟨Z1202,(R u7 Z1978 7),Z2800,Z4072⟩⟩,⟨⟨Z490,Z1403,Z2297,(R u57 Z3122 57)⟩,⟨(R u65 Z828 65),Z1535,(R u112 Z2470 112),Z3517⟩,⟨Z1035,Z1727,(R (R Z2694 u100 100) u115 115),Z3861⟩,⟨(R u121 Z1249 121),Z2064,Z2835,(R (R Z4090 u36 36) u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u6 Z261 6),Z4114,(R u6 Z261 6),(R u6 Z261 6)⟩,Z1312,Z2126,Z2901⟩,⟨Z618,Z1457,(R u112 Z2356 112),(R (R Z3259 u125 125) u128 128)⟩,⟨(R Z892 u66 66),Z1572,(R u121 Z2522 121),Z3641⟩,⟨(R u70 Z1099 70),Z1881,Z2753,Z4038⟩⟩,⟨⟨⟨(R u65 Z402 65),Z4136,(R u65 Z402 65),(R u65 Z402 65)⟩,Z1369,Z2188,(R u121 Z2942 121)⟩,⟨(R u70 Z676 70),Z1487,Z2380,Z3319⟩,⟨(R (R Z948 u67 67) u115 115),Z1619,(R Z2588 u122 122),Z3749⟩,⟨(R u71 Z1152 71),(R u70 Z1940 70),Z2784,Z4058⟩⟩,⟨⟨⟨Z454,Z4165,Z454,Z454⟩,(R u12 Z1385 12),(R u12 Z2227 12),Z3098⟩,⟨Z735,Z1519,(R u112 Z2418 112),Z3382⟩,⟨(R Z1001 u68 68),(R u65 Z1679 65),(R u51 Z2651 51),Z3806⟩,⟨(R Z1212 u72 72),(R u71 Z1994 71),Z2805,Z4076⟩⟩,⟨⟨(R (R Z521 u67 67) u76 76),Z1410,Z2317,(R u64 Z3172 64)⟩,⟨Z845,Z1546,(R u112 Z2479 112),Z3566⟩,⟨Z1043,(R (R Z1743 u66 66) u100 100),Z2700,Z3868⟩,⟨(R u121 Z1257 121),(R u57 Z2076 57),Z2846,Z4095⟩⟩⟩,⟨⟨⟨⟨(R u70 Z279 70),Z4120,(R u70 Z279 70),(R u70 Z279 70)⟩,(R Z1320 u122 122),(R Z2141 u58 58),(R Z2909 u128 128)⟩,⟨(R Z627 u69 69),Z1466,Z2360,(R u64 Z3265 64)⟩,⟨(R Z897 u66 66),Z1578,(R Z2537 u115 115),Z3710⟩,⟨Z1105,Z1889,Z2759,Z4044⟩⟩,⟨⟨⟨(R u65 Z409 65),Z4148,(R u65 Z409 65),(R u65 Z409 65)⟩,Z1373,(R Z2195 u59 59),(R u121 Z3026 121)⟩,⟨Z686,Z1494,Z2395,Z3328⟩,⟨Z973,Z1627,(R Z2593 u122 122),Z3778⟩,⟨Z1158,(R u70 Z1947 70),Z2788,Z4062⟩⟩,⟨⟨(R (R Z469 u66 66) u76 76),(R u12 Z1389 12),Z2252,(R (R Z3104 u122 122) u128 128)⟩,⟨(R u112 Z781 112),Z1525,Z2425,Z3433⟩,⟨Z1013,(R u65 Z1685 65),Z2658,Z3835⟩,⟨(R u57 Z1225 57),(R u71 Z2002 71),(R u51 Z2813 51),Z4080⟩⟩,⟨⟨(R u12 Z529 12),Z1419,(R Z2326 u125 125),(R (R (R Z3206 u122 122) u125 125) u128 128)⟩,⟨Z858,Z1552,(R (R u112 Z2485 112) u128 128),Z3572⟩,⟨(R Z1053 u69 69),(R u51 Z1760 51),Z2729,Z3876⟩,⟨Z1263,(R u57 Z2083 57),(R Z2855 u115 115),Z4100⟩⟩⟩,⟨⟨⟨⟨(R u71 Z312 71),Z4125,(R u71 Z312 71),(R u71 Z312 71)⟩,Z1336,Z2158,(R u57 Z2925 57)⟩,⟨(R u6 Z650 6),(R Z1477 u125 125),Z2365,(R u64 Z3271 64)⟩,⟨(R u51 Z907 51),Z1583,(R Z2563 u58 58),Z3718⟩,⟨(R u7 Z1127 7),(R Z1900 u69 69),Z2765,Z4048⟩⟩,⟨⟨⟨Z421,Z4152,Z421,Z421⟩,Z1377,Z2217,(R u121 Z3038 121)⟩,⟨(R u71 Z720 71),Z1510,(R u112 Z2409 112),Z3337⟩,⟨Z984,(R Z1637 u128 128),(R (R u51 Z2615 51) u59 59),Z3784⟩,⟨Z1194,Z1952,Z2793,Z4066⟩⟩,⟨⟨(R u12 Z477 12),Z1393,Z2276,(R u57 Z3112 57)⟩,⟨(R u1 Z804 1),Z1530,(R u112 Z2463 112),Z3491⟩,⟨(R Z1027 u5 5),Z1710,Z2684,Z3841⟩,⟨(R u57 Z1232 57),Z2040,(R u51 Z2823 51),Z4086⟩⟩,⟨⟨Z586,Z1428,Z2334,Z3211⟩,⟨Z873,Z1563,(R u57 (R u51 Z2490 51) 57),Z3578⟩,⟨(R u6 Z1063 6),(R (R (R Z1796 u67 67) u100 100) u115 115),Z2739,Z3882⟩,⟨(R Z1291 u58 58),(R u121 Z2100 121),Z2886,(R (R Z4104 u36 36) u100 100)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z33 65),(R (R Z4111 u36 36) u100 100),(R u65 Z33 65),(R u65 Z33 65)⟩,Z1303,(R u121 Z2109 121),Z2895⟩,⟨Z612,Z1453,Z2346,Z3256⟩,⟨Z884,Z1569,(R u57 (R u51 Z2503 51) 57),Z3598⟩,⟨(R u70 Z1093 70),Z1869,(R Z2750 u125 125),Z4035⟩⟩,⟨⟨⟨Z391,Z4131,Z391,Z391⟩,(R Z1348 u59 59),(R Z2168 u122 122),(R u121 Z2936 121)⟩,⟨(R u70 Z670 70),Z1482,(R u112 Z2371 112),(R u64 Z3282 64)⟩,⟨Z929,Z1589,Z2579,Z3733⟩,⟨(R u71 Z1146 71),(R u6 Z1923 6),Z2781,Z4053⟩⟩,⟨⟨⟨(R u12 Z434 12),Z4162,(R u12 Z434 12),(R u12 Z434 12)⟩,Z1382,Z2222,Z3086⟩,⟨(R u71 Z729 71),Z1516,(R u112 Z2414 112),Z3373⟩,⟨(R Z998 u68 68),(R u65 Z1670 65),Z2647,Z3801⟩,⟨Z1204,(R u71 Z1988 71),Z2801,Z4073⟩⟩,⟨⟨Z493,Z1405,Z2299,(R u57 Z3123 57)⟩,⟨(R u65 Z830 65),Z1538,(R u112 Z2472 112),Z3521⟩,⟨Z1037,Z1736,(R (R Z2696 u100 100) u115 115),Z3862⟩,⟨(R u121 Z1251 121),(R u57 Z2067 57),Z2836,Z4091⟩⟩⟩,⟨⟨⟨⟨(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),Z4116,(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8)⟩,(R Z1317 u122 122),Z2132,Z2904⟩,⟨Z619,Z1460,(R u112 Z2357 112),(R (R Z3260 u125 125) u128 128)⟩,⟨(R Z894 u66 66),Z1573,(R u121 Z2523 121),Z3663⟩,⟨(R u70 Z1100 70),Z1883,Z2754,Z4039⟩⟩,⟨⟨⟨(R u65 Z403 65),Z4137,(R u65 Z403 65),(R u65 Z403 65)⟩,Z1370,(R Z2191 u59 59),(R u121 Z2943 121)⟩,⟨(R u70 Z677 70),Z1488,Z2382,Z3320⟩,⟨(R (R Z949 u67 67) u115 115),Z1621,(R Z2589 u122 122),Z3763⟩,⟨(R u71 Z1153 71),(R u70 Z1941 70),Z2785,Z4059⟩⟩,⟨⟨⟨Z457,Z4166,Z457,Z457⟩,Z1386,(R u12 Z2233 12),(R (R Z3099 u122 122) u128 128)⟩,⟨Z739,Z1520,Z2420,Z3384⟩,⟨(R Z1002 u68 68),(R u65 Z1681 65),(R u51 Z2652 51),Z3825⟩,⟨Z1216,(R u71 Z1997 71),Z2806,Z4077⟩⟩,⟨⟨(R (R Z522 u67 67) u76 76),Z1412,(R Z2323 u125 125),(R u64 Z3173 64)⟩,⟨Z847,Z1547,(R (R u112 Z2482 112) u128 128),Z3568⟩,⟨Z1045,(R Z1744 u66 66),Z2721,Z3873⟩,⟨(R u121 Z1258 121),(R u57 Z2078 57),Z2847,Z4097⟩⟩⟩,⟨⟨⟨⟨(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),Z4121,(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72)⟩,(R Z1321 u122 122),Z2145,(R Z2910 u128 128)⟩,⟨(R Z628 u69 69),Z1468,Z2361,(R u64 Z3266 64)⟩,⟨Z898,Z1579,Z2541,Z3712⟩,⟨(R u7 Z1120 7),Z1890,Z2760,Z4045⟩⟩,⟨⟨⟨(R u65 Z411 65),Z4149,(R u65 Z411 65),(R u65 Z411 65)⟩,Z1374,Z2197,(R u121 Z3028 121)⟩,⟨(R u7 Z703 7),Z1505,Z2398,Z3331⟩,⟨Z975,Z1630,(R u51 Z2601 51),Z3780⟩,⟨Z1163,(R u70 Z1949 70),Z2790,Z4063⟩⟩,⟨⟨(R (R Z471 u66 66) u76 76),Z1390,(R u112 Z2255 112),(R u57 Z3106 57)⟩,⟨(R (R Z786 u72 72) u76 76),Z1526,Z2427,Z3437⟩,⟨Z1019,Z1687,Z2660,Z3837⟩,⟨(R u57 Z1226 57),(R u71 Z2003 71),(R u51 Z2817 51),Z4081⟩⟩,⟨⟨(R u12 Z550 12),(R Z1422 u76 76),(R Z2327 u125 125),(R (R (R Z3207 u122 122) u125 125) u128 128)⟩,⟨Z860,Z1553,(R (R u112 Z2486 112) u128 128),Z3574⟩,⟨(R Z1054 u69 69),(R u51 Z1763 51),Z2730,Z3877⟩,⟨Z1269,(R u121 Z2093 121),(R Z2857 u115 115),Z4101⟩⟩⟩,⟨⟨⟨⟨(R u71 Z313 71),Z4127,(R u71 Z313 71),(R u71 Z313 71)⟩,(R Z1344 u59 59),Z2161,(R u57 Z2926 57)⟩,⟨(R u70 Z661 70),(R Z1478 u125 125),(R u112 Z2366 112),(R u64 Z3273 64)⟩,⟨(R u51 Z913 51),Z1584,(R Z2565 u58 58),Z3719⟩,⟨(R u7 Z1129 7),(R Z1901 u69 69),Z2766,Z4049⟩⟩,⟨⟨⟨(R u12 Z424 12),Z4158,(R u12 Z424 12),(R u12 Z424 12)⟩,(R u12 Z1378 12),Z2218,(R u121 Z3041 121)⟩,⟨(R u71 Z721 71),Z1511,(R u112 Z2410 112),Z3339⟩,⟨Z986,(R Z1638 u128 128),(R (R u51 Z2616 51) u59 59),Z3786⟩,⟨Z1196,Z1958,Z2794,Z4067⟩⟩,⟨⟨(R u12 Z480 12),(R u12 Z1394 12),Z2283,(R u57 Z3116 57)⟩,⟨Z814,Z1532,(R u112 Z2465 112),Z3508⟩,⟨Z1031,(R (R Z1716 u2 2) u36 36),Z2686,Z3854⟩,⟨(R u57 Z1234 57),(R u112 Z2045 112),(R u51 Z2824 51),Z4087⟩⟩,⟨⟨Z590,Z1433,Z2335,(R u64 Z3220 64)⟩,⟨Z875,Z1564,(R u57 Z2493 57),Z3579⟩,⟨(R u6 Z1071 6),(R (R (R Z1797 u67 67) u100 100) u115 115),Z2742,Z3883⟩,⟨(R Z1292 u58 58),(R u121 Z2102 121),Z2888,(R (R Z4106 u36 36) u100 100)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2438960 ok2438960)
